-- Self-contained Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Peanis
-- The default constructor .injEq helpers use propositional extensionality.
set_option genInjectivity false

inductive Term where
  | var (i : Nat)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Form)
  | allN (body : Form)
  | allS (body : Form)
  deriving DecidableEq, Repr

def push {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (t.sub σ)
  | .add t u => .add (t.sub σ) (u.sub σ)
  | .mul t u => .mul (t.sub σ) (u.sub σ)

def Term.up (t : Term) := t.sub (fun i => .var (i+1))

structure Sub where
  num : Nat → Term := Term.var
  set : Nat → Nat := id

def Sub.liftN (σ : Sub) : Sub :=
  { σ with num := push (.var 0) (fun i => (σ.num i).up) }

def Sub.liftS (σ : Sub) : Sub :=
  { σ with set := push 0 (fun i => σ.set i + 1) }

def Form.sub (σ : Sub) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub σ.num) (b.sub σ.num)
  | .mem a i => .mem (a.sub σ.num) (σ.set i)
  | .imp a b => .imp (a.sub σ) (b.sub σ)
  | .allN p => .allN (p.sub σ.liftN)
  | .allS p => .allS (p.sub σ.liftS)

namespace Form
def upN (p : Form) := p.sub { num := fun i => .var (i+1) }
def upS (p : Form) := p.sub { set := Nat.succ }
def atN (p : Form) (t : Term) := p.sub { num := push t Term.var }
def atS (p : Form) (i : Nat) := p.sub { set := push i id }
def step (p : Form) := p.sub { num := push (.succ (.var 0)) (fun i => .var (i+1)) }

def neg (a : Form) := imp a bot
def conj (a b : Form) := (imp a b.neg).neg
def iff (a b : Form) := conj (imp a b) (imp b a)
def exN (p : Form) := (allN p.neg).neg
def exS (p : Form) := (allS p.neg).neg

/-- Set parameters are legal. Bound set variables are not. -/
def arith : Form → Bool
  | .imp a b => a.arith && b.arith
  | .allN p => p.arith
  | .allS _ => false
  | .eq .. | .bot | .mem .. => true

/-- The smaller signature of first-order PA also excludes membership. -/
def firstOrder : Form → Bool
  | .imp a b => a.firstOrder && b.firstOrder
  | .allN p => p.firstOrder
  | .allS _ | .mem .. => false
  | .eq .. | .bot => true

def inductionAx (p : Form) :=
  imp (p.atN .zero) (imp (allN (imp p p.step)) (allN p))

/-- The new set cannot occur in its defining formula. -/
def comprehension (p : Form) :=
  exS (allN (iff (mem (.var 0) 0) p.upS))
end Form

def Term.scoped (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .zero => true
  | .succ a => a.scoped n
  | .add a b | .mul a b => a.scoped n && b.scoped n

def Form.scoped (n s : Nat) : Form → Bool
  | .bot => true
  | .eq a b => a.scoped n && b.scoped n
  | .mem a i => a.scoped n && decide (i < s)
  | .imp a b => a.scoped n s && b.scoped n s
  | .allN p => p.scoped (n+1) s
  | .allS p => p.scoped n (s+1)

end Peanis



namespace Peanis
set_option genInjectivity false

inductive Theory where
  | pa
  | aca0
  deriving DecidableEq, Repr

def Theory.permits (m : Theory) (p : Form) : Bool :=
  match m with
  | .pa => p.firstOrder
  | .aca0 => true

inductive Law where
  | refl (t : Term)
  | injective (a b : Term)
  | nonzero (a : Term)
  | addZero (a : Term)
  | addSucc (a b : Term)
  | mulZero (a : Term)
  | mulSucc (a b : Term)
  deriving Repr

def Law.claim : Law → Form
  | .refl a => .eq a a
  | .injective a b => .imp (.eq a.succ b.succ) (.eq a b)
  | .nonzero a => .neg (.eq a.succ .zero)
  | .addZero a => .eq (.add a .zero) a
  | .addSucc a b => .eq (.add a b.succ) (.succ (.add a b))
  | .mulZero a => .eq (.mul a .zero) .zero
  | .mulSucc a b => .eq (.mul a b.succ) (.add (.mul a b) a)

/-- Declarative calculus. A fresh variable is introduced by shifting all
    hypotheses. The extra slot in a rewrite motive is a number variable. -/
inductive Derives (m : Theory) : List Form → Form → Prop where
  | hyp : p ∈ Γ → Derives m Γ p
  | law (l : Law) : Derives m Γ l.claim
  | intro : m.permits a → Derives m (a :: Γ) b → Derives m Γ (.imp a b)
  | app : m.permits a → Derives m Γ (.imp a b) → Derives m Γ a → Derives m Γ b
  | dne : Derives m Γ p.neg.neg → Derives m Γ p
  | genN : Derives m (Γ.map Form.upN) p → Derives m Γ (.allN p)
  | genS : m = .aca0 → Derives m (Γ.map Form.upS) p → Derives m Γ (.allS p)
  | specN (t : Term) : m.permits p → Derives m Γ (.allN p) → Derives m Γ (p.atN t)
  | specS (i : Nat) : m = .aca0 → Derives m Γ (.allS p) → Derives m Γ (p.atS i)
  | subst (p : Form) : m.permits p → Derives m Γ (.eq a b) →
      Derives m Γ (p.atN a) → Derives m Γ (p.atN b)
  | ind (p : Form) : m.permits p → p.arith → Derives m Γ p.inductionAx
  | comp (p : Form) : m = .aca0 → p.arith → Derives m Γ p.comprehension

/-- Finite certificates with no embedded Lean proofs, functions or oracles. -/
inductive Proof where
  | hole
  | hyp
  | law (l : Law)
  | intro (body : Proof)
  | app (a : Form) (f x : Proof)
  | dne (d : Proof)
  | genN (d : Proof)
  | genS (d : Proof)
  | specN (p : Form) (t : Term) (d : Proof)
  | specS (p : Form) (i : Nat) (d : Proof)
  | subst (p : Form) (a b : Term) (e d : Proof)
  | ind (p : Form)
  | comp (p : Form)
  deriving Repr

/-- Keep membership computational without the axioms of the generic instance. -/
def decHyp (p : Form) : (l : List Form) → Decidable (p ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | q :: qs =>
    if e : p = q then isTrue (e.symm ▸ List.Mem.head _)
    else match decHyp p qs with
      | isTrue h => isTrue (.tail _ h)
      | isFalse h => isFalse (fun mem => by
          cases mem with
          | head => exact e rfl
          | tail _ ht => exact h ht)

def check (m : Theory) (Γ : List Form) (goal : Form) : Proof → Bool
  | .hole => false
  | .hyp => @decide _ (decHyp goal Γ)
  | .law l => decide (goal = l.claim)
  | .intro d => match goal with
    | .imp a b => m.permits a && check m (a :: Γ) b d
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => m.permits a && check m Γ (.imp a goal) f && check m Γ a x
  | .dne d => check m Γ goal.neg.neg d
  | .genN d => match goal with
    | .allN p => check m (Γ.map Form.upN) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS d => match goal with
    | .allS p => decide (m = .aca0) && check m (Γ.map Form.upS) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allN .. => false
  | .specN p t d => m.permits p && decide (goal = p.atN t) && check m Γ (.allN p) d
  | .specS p i d => decide (m = .aca0) && decide (goal = p.atS i) && check m Γ (.allS p) d
  | .subst p a b e d => m.permits p && decide (goal = p.atN b) &&
      check m Γ (.eq a b) e && check m Γ (p.atN a) d
  | .ind p => m.permits p && p.arith && decide (goal = p.inductionAx)
  | .comp p => decide (m = .aca0) && p.arith && decide (goal = p.comprehension)

/-- Only closed sentences with no outstanding hypotheses are theorems. -/
def accept (m : Theory) (goal : Form) (d : Proof) : Bool :=
  goal.scoped 0 0 && m.permits goal && check m [] goal d

end Peanis



namespace Peanis
set_option genInjectivity false

structure Env where
  num : Nat → Nat
  set : Nat → Nat → Prop

def Env.withN (ρ : Env) (n : Nat) : Env := { ρ with num := push n ρ.num }
def Env.withS (ρ : Env) (X : Nat → Prop) : Env := { ρ with set := push X ρ.set }

def Term.eval (ρ : Env) : Term → Nat
  | .var i => ρ.num i
  | .zero => 0
  | .succ a => (a.eval ρ).succ
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Negative interpretation of classical logic. Equality on naturals is
    decidable. Membership in an arbitrary Lean predicate need not be. -/
def Holds (ρ : Env) : Form → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem a i => ¬¬ρ.set i (a.eval ρ)
  | .imp a b => Holds ρ a → Holds ρ b
  | .allN p => ∀ n, Holds (ρ.withN n) p
  | .allS p => ∀ X, Holds (ρ.withS X) p

theorem stable (ρ : Env) (p : Form) : (¬¬Holds ρ p) → Holds ρ p := by
  induction p generalizing ρ with
  | bot => exact fun h => h id
  | eq a b => unfold Holds; exact fun h => Decidable.byContradiction h
  | mem a i => exact fun h k => h (fun m => m k)
  | imp a b _ ih => exact fun h x => ih ρ (fun k => h (fun f => k (f x)))
  | allN a ih => exact fun h n => ih _ (fun k => h (fun f => k (f n)))
  | allS a ih => exact fun h X => ih _ (fun k => h (fun f => k (f X)))

theorem Term.eval_sub (t : Term) (σ : Nat → Term) (ρ δ : Env)
    (h : ∀ i, (σ i).eval ρ = δ.num i) : (t.sub σ).eval ρ = t.eval δ := by
  induction t with
  | var i => exact h i
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

theorem Term.eval_withS (t : Term) (ρ : Env) (X : Nat → Prop) :
    t.eval (ρ.withS X) = t.eval ρ := by
  induction t with
  | var | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

/-- Pointwise agreement avoids any need to identify environments as functions. -/
theorem holds_sub (p : Form) (σ : Sub) (ρ δ : Env)
    (hn : ∀ i, (σ.num i).eval ρ = δ.num i)
    (hs : ∀ i, ρ.set (σ.set i) = δ.set i) :
    Holds ρ (p.sub σ) ↔ Holds δ p := by
  induction p generalizing σ ρ δ with
  | bot => exact Iff.rfl
  | eq a b =>
    change ((a.sub _).eval _ = (b.sub _).eval _) ↔ (a.eval _ = b.eval _)
    rw [a.eval_sub σ.num ρ δ hn, b.eval_sub σ.num ρ δ hn]
  | mem a i =>
    change (¬¬ρ.set _ ((a.sub _).eval _)) ↔ (¬¬δ.set _ (a.eval _))
    rw [a.eval_sub σ.num ρ δ hn, hs i]
  | imp a b ia ib =>
    exact imp_congr (ia σ ρ δ hn hs) (ib σ ρ δ hn hs)
  | allN p ih =>
    apply forall_congr'
    intro n
    apply ih σ.liftN (ρ.withN n) (δ.withN n) _ hs
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      exact ((σ.num j).eval_sub (fun k => .var (k+1)) (ρ.withN n) ρ
        (fun _ => rfl)).trans (hn j)
  | allS p ih =>
    apply forall_congr'
    intro X
    apply ih σ.liftS (ρ.withS X) (δ.withS X)
    · exact fun i => ((σ.num i).eval_withS ρ X).trans (hn i)
    · intro i
      cases i with
      | zero => rfl
      | succ j => exact hs j

theorem holds_upN (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.upN ↔ Holds ρ p :=
  holds_sub p { num := fun i => .var (i+1) } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_upS (ρ : Env) (X : Nat → Prop) (p : Form) :
    Holds (ρ.withS X) p.upS ↔ Holds ρ p :=
  holds_sub p { set := Nat.succ } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_atN (ρ : Env) (t : Term) (p : Form) :
    Holds ρ (p.atN t) ↔ Holds (ρ.withN (t.eval ρ)) p := by
  apply holds_sub p { num := push t Term.var } ρ (ρ.withN (t.eval ρ)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_atS (ρ : Env) (j : Nat) (p : Form) :
    Holds ρ (p.atS j) ↔ Holds (ρ.withS (ρ.set j)) p := by
  apply holds_sub p { set := push j id } ρ (ρ.withS (ρ.set j)) (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_step (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.step ↔ Holds (ρ.withN (n+1)) p := by
  apply holds_sub p { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
    (ρ.withN n) (ρ.withN (n+1)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem induction_valid (ρ : Env) (p : Form) : Holds ρ p.inductionAx := by
  intro base step n
  induction n with
  | zero => exact (holds_atN ρ .zero p).mp base
  | succ n ih => exact (holds_step ρ n p).mp (step n ih)

theorem comprehension_valid (ρ : Env) (p : Form) : Holds ρ p.comprehension := by
  let X := fun n => Holds (ρ.withN n) p
  intro reject
  apply reject X
  intro n k
  have h := holds_upS (ρ.withN n) X p
  exact k (fun m => h.mpr (stable _ _ m)) (fun b c => c (h.mp b))

end Peanis



namespace Peanis

variable {m : Theory} {Γ : List Form} {p : Form} {d : Proof}

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem joinAnd {a b : Bool} (ha : a) (hb : b) : (a && b) = true :=
  ha.symm ▸ hb.symm ▸ (show (true && true) = true from rfl)

theorem check_correct (h : check m Γ p d) : Derives m Γ p := by
  induction d generalizing Γ p with
  | hole => exact nomatch h
  | hyp => exact .hyp (@of_decide_eq_true _ (decHyp p Γ) h)
  | law l =>
    have e : p = l.claim := of_decide_eq_true h
    exact e.symm ▸ Derives.law l
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ha, hb⟩ := splitAnd h
    exact .intro ha (ih hb)
  | app a f x ih ik =>
    obtain ⟨hfx, hx⟩ := splitAnd h
    obtain ⟨ha, hf⟩ := splitAnd hfx
    exact .app ha (ih hf) (ik hx)
  | dne d ih => exact .dne (ih h)
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    exact .genN (ih h)
  | genS d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ok, hd⟩ := splitAnd h
    exact .genS (of_decide_eq_true ok) (ih hd)
  | specN a t d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specN t ok (ih hd)
  | specS a i d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specS i (of_decide_eq_true ok) (ih hd)
  | subst a t u e d ih ik =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨okEq, he⟩ := splitAnd guard
    obtain ⟨ok, eq⟩ := splitAnd okEq
    rw [of_decide_eq_true eq]
    exact .subst a ok (ih he) (ik hd)
  | ind a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .ind a ok ar
  | comp a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .comp a (of_decide_eq_true ok) ar

theorem check_complete (h : Derives m Γ p) : ∃ d, check m Γ p d := by
  induction h with
  | hyp h => exact ⟨.hyp, @decide_eq_true _ (decHyp _ _) h⟩
  | law l => exact ⟨.law l, decide_eq_true rfl⟩
  | intro ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.intro d, joinAnd ok h⟩
  | @app a b Γ ok _ _ ih ik =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := ik
    exact ⟨.app a f x, joinAnd (joinAnd ok hf) hx⟩
  | dne _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.dne d, h⟩
  | genN _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genN d, h⟩
  | genS ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genS d, joinAnd (decide_eq_true ok) h⟩
  | @specN a Γ t ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specN a t d, joinAnd (joinAnd ok (decide_eq_true rfl)) h⟩
  | @specS Γ a i ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specS a i d, joinAnd (joinAnd (decide_eq_true ok) (decide_eq_true rfl)) h⟩
  | @subst Γ t u a ok _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨.subst a t u e d, joinAnd (joinAnd (joinAnd ok (decide_eq_true rfl)) he) hd⟩
  | ind a ok ar => exact ⟨.ind a, joinAnd (joinAnd ok ar) (decide_eq_true rfl)⟩
  | comp a ok ar => exact ⟨.comp a, joinAnd (joinAnd (decide_eq_true ok) ar) (decide_eq_true rfl)⟩

theorem accept_iff :
    (∃ d, accept m p d) ↔ p.scoped 0 0 ∧ m.permits p ∧ Derives m [] p := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨sc, ok⟩ := splitAnd guard
    exact ⟨sc, ok, check_correct hd⟩
  · rintro ⟨sc, ok, der⟩
    obtain ⟨d, h⟩ := check_complete der
    exact ⟨d, joinAnd (joinAnd sc ok) h⟩

theorem Law.valid (ρ : Env) (l : Law) : Holds ρ l.claim := by
  cases l with
  | injective a b => exact fun e => Nat.succ.inj e
  | nonzero a => exact fun e => nomatch e
  | _ => rfl

private theorem mapOrigin {a : Form} {f : Form → Form} (h : a ∈ Γ.map f) :
    ∃ b ∈ Γ, f b = a := by
  induction Γ with
  | nil => exact nomatch h
  | cons x xs ih =>
    change a ∈ f x :: xs.map f at h
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨b, hb, eq⟩ := ih ht
      exact ⟨b, .tail _ hb, eq⟩

theorem sound (h : Derives m Γ p) (ρ : Env)
    (ctx : ∀ a ∈ Γ, Holds ρ a) : Holds ρ p := by
  induction h generalizing ρ with
  | hyp h => exact ctx _ h
  | law l => exact l.valid ρ
  | intro _ _ ih =>
    intro ha
    apply ih
    intro c hc
    cases hc with
    | head => exact ha
    | tail _ mem => exact ctx _ mem
  | app _ _ _ ih ik => exact ih ρ ctx (ik ρ ctx)
  | dne _ ih => exact stable _ _ (ih ρ ctx)
  | genN _ ih =>
    intro n
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upN ρ n a).mpr (ctx _ ha)
  | genS _ _ ih =>
    intro X
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upS ρ X a).mpr (ctx _ ha)
  | specN t _ _ ih => exact (holds_atN ρ t _).mpr (ih ρ ctx (t.eval ρ))
  | specS i _ _ ih => exact (holds_atS ρ i _).mpr (ih ρ ctx (ρ.set i))
  | @subst Γ a b q _ _ _ ih ik =>
    have eq : a.eval ρ = b.eval ρ := ih ρ ctx
    apply (holds_atN ρ b q).mpr
    rw [← eq]
    exact (holds_atN ρ a q).mp (ik ρ ctx)
  | ind a _ _ => exact induction_valid ρ a
  | comp a _ _ => exact comprehension_valid ρ a

theorem accept_sound (h : accept m p d) (ρ : Env) : Holds ρ p :=
  sound (accept_iff.mp ⟨d, h⟩).2.2 ρ (fun _ mem => nomatch mem)

def emptyEnv : Env := ⟨fun _ => 0, fun _ _ => False⟩

theorem consistent (m : Theory) : ¬ Derives m [] .bot :=
  fun h => sound h emptyEnv (fun _ mem => nomatch mem)

theorem rejectsFalse (m : Theory) (d : Proof) : ¬ accept m .bot d :=
  fun h => accept_sound h emptyEnv

end Peanis



namespace Peanis
set_option genInjectivity false

-- Avoid axiom dependencies introduced by optimized sparse matchers.
set_option backward.match.sparseCases false

/-- Readable connectives for Lean. The core stores conjunction and existence
    via negation, so a proof of the recovered statement uses classical logic. -/
inductive Surface where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Surface)
  | allN (p : Surface)
  | allS (p : Surface)
  | conj (a b : Surface)
  | exN (p : Surface)
  | exS (p : Surface)

def Surface.lower : Surface → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .imp a.lower b.lower
  | .allN p => .allN p.lower
  | .allS p => .allS p.lower
  | .conj a b => .conj a.lower b.lower
  | .exN p => .exN p.lower
  | .exS p => .exS p.lower

/-- Recover connectives only when they encode exactly the same core syntax. -/
def Surface.arrow : Surface → Surface → Surface
  | .allN (.imp a .bot), .bot => .exN a
  | .allS (.imp a .bot), .bot => .exS a
  | .imp a (.imp b .bot), .bot => .conj a b
  | a, b => .imp a b

def translate : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .arrow (translate a) (translate b)
  | .allN p => .allN (translate p)
  | .allS p => .allS (translate p)

theorem roundtrip (p : Form) : (translate p).lower = p := by
  induction p with
  | bot | eq | mem => rfl
  | imp a b ha hb =>
    have arrow (x y : Surface) : (x.arrow y).lower = .imp x.lower y.lower := by
      unfold Surface.arrow
      split <;> rfl
    exact (arrow (translate a) (translate b)).trans
      (congr (congrArg Form.imp ha) hb)
  | allN p h => exact congrArg Form.allN h
  | allS p h => exact congrArg Form.allS h

def Surface.denote (ρ : Env) : Surface → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem t i => ρ.set i (t.eval ρ)
  | .imp a b => a.denote ρ → b.denote ρ
  | .allN p => ∀ n, p.denote (ρ.withN n)
  | .allS p => ∀ X, p.denote (ρ.withS X)
  | .conj a b => a.denote ρ ∧ b.denote ρ
  | .exN p => ∃ n, p.denote (ρ.withN n)
  | .exS p => ∃ X, p.denote (ρ.withS X)

/-- The unconditional export preserves the negative interpretation of
    membership. This translation is also used by the standalone printer. -/
def negative : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .imp (.imp (.mem t i) .bot) .bot
  | .imp a b => .imp (negative a) (negative b)
  | .allN p => .allN (negative p)
  | .allS p => .allS (negative p)

theorem negative_iff (p : Form) (ρ : Env) :
    Holds ρ p ↔ (negative p).denote ρ := by
  induction p generalizing ρ with
  | bot | eq | mem => exact Iff.rfl
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))

theorem export_negative {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) : (negative p).denote ρ :=
  (negative_iff p ρ).mp (accept_sound accepted ρ)

private theorem recover {P : Prop} (em : ∀ Q : Prop, Q ∨ ¬Q) (h : ¬¬P) : P :=
  (em P).elim id (fun no => False.elim (h no))

theorem Surface.equivalent (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Surface) (ρ : Env) :
    Holds ρ p.lower ↔ p.denote ρ := by
  induction p generalizing ρ with
  | bot | eq => exact Iff.rfl
  | mem t i => exact ⟨recover em, fun h k => k h⟩
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))
  | conj a b ha hb =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun x y => k ⟨(ha ρ).mp x, (hb ρ).mp y⟩))
    · intro h k
      exact k ((ha ρ).mpr h.1) ((hb ρ).mpr h.2)
  | exN p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun n hn => k ⟨n, (h _).mp hn⟩))
    · rintro ⟨n, hn⟩ k
      exact k n ((h _).mpr hn)
  | exS p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun X hx => k ⟨X, (h _).mp hx⟩))
    · rintro ⟨X, hx⟩ k
      exact k X ((h _).mpr hx)

theorem translation_iff (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Form) (ρ : Env) :
    Holds ρ p ↔ (translate p).denote ρ := by
  have h := (translate p).equivalent em ρ
  rw [roundtrip] at h
  exact h

theorem export_correct {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) (em : ∀ Q : Prop, Q ∨ ¬Q) :
    (translate p).denote ρ :=
  (translation_iff em p ρ).mp (accept_sound accepted ρ)

end Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Peanis.Term.var
  | "z" => some ``Peanis.Term.zero
  | "s" => some ``Peanis.Term.succ
  | "+" => some ``Peanis.Term.add
  | "*" => some ``Peanis.Term.mul
  | "bot" => some ``Peanis.Form.bot
  | "=" => some ``Peanis.Form.eq
  | "in" => some ``Peanis.Form.mem
  | "imp" => some ``Peanis.Form.imp
  | "all" => some ``Peanis.Form.allN
  | "allS" => some ``Peanis.Form.allS
  | "refl" => some ``Peanis.Law.refl
  | "inj" => some ``Peanis.Law.injective
  | "nz" => some ``Peanis.Law.nonzero
  | "add0" => some ``Peanis.Law.addZero
  | "addS" => some ``Peanis.Law.addSucc
  | "mul0" => some ``Peanis.Law.mulZero
  | "mulS" => some ``Peanis.Law.mulSucc
  | "?" => some ``Peanis.Proof.hole
  | "hyp" => some ``Peanis.Proof.hyp
  | "law" => some ``Peanis.Proof.law
  | "intro" => some ``Peanis.Proof.intro
  | "mp" => some ``Peanis.Proof.app
  | "dne" => some ``Peanis.Proof.dne
  | "gen" => some ``Peanis.Proof.genN
  | "genS" => some ``Peanis.Proof.genS
  | "spec" => some ``Peanis.Proof.specN
  | "specS" => some ``Peanis.Proof.specS
  | "subst" => some ``Peanis.Proof.subst
  | "ind" => some ``Peanis.Proof.ind
  | "comp" => some ``Peanis.Proof.comp
  | _ => none

def readTable (resolve : String → Option Name) (table : String) : Elab.Term.TermElabM Expr := do
  let mut nodes : Array Expr := #[]
  for line in table.splitOn "\n" do
    let op :: args := line.splitOn " " | throwError "missing constructor"
    let some name := resolve op | throwError "unknown constructor {op}"
    let mut e := mkConst name
    for arg in args do
      if arg.startsWith "n" then
        let some n := (arg.drop 1).toString.toNat? | throwError "bad index literal"
        e := mkApp e (mkRawNatLit n)
      else
        let some i := arg.toNat? | throwError "bad reference"
        let some a := nodes[i]? | throwError "forward reference"
        e := mkApp e a
    nodes := nodes.push e
  let some result := nodes.back? | throwError "empty table"
  return result

elab "peanis_table% " table:str : term => readTable constructorName table.getString

end Peanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end Peanis.ReplayBlock


namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n7
v n0
+ 0 1
v n6
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n8
s 0
= 9 10
s 3
+ 12 1
v n9
= 13 14
imp 15 5
all 16
imp 17 5
= 13 9
imp 19 5
all 20
imp 21 5
v n5
v n4
+ 23 24
= 25 9
v n3
+ 23 27
= 28 0
z
= 9 30
v n1
+ 24 3
= 32 33
imp 31 34
s 30
+ 36 1
= 37 14
imp 38 5
all 39
imp 40 5
v n2
s 42
+ 43 1
= 44 14
imp 45 5
all 46
imp 47 5
* 14 1
+ 49 42
+ 23 0
= 50 51
imp 52 5
all 53
imp 54 5
imp 55 5
imp 48 56
imp 57 5
imp 41 58
imp 59 5
imp 35 60
imp 61 5
= 0 30
+ 27 3
= 1 64
imp 63 65
= 37 9
imp 67 5
all 68
imp 69 5
s 32
+ 71 1
= 72 9
imp 73 5
all 74
imp 75 5
* 9 1
+ 77 32
+ 24 0
= 78 79
imp 80 5
all 81
imp 82 5
imp 83 5
imp 76 84
imp 85 5
imp 70 86
imp 87 5
imp 66 88
imp 89 5
+ 14 1
+ 42 9
= 91 92
imp 93 5
all 94
imp 95 5
+ 9 42
+ 32 0
= 97 98
imp 96 99
+ 92 1
= 101 14
imp 102 5
all 103
imp 104 5
= 42 30
imp 105 106
imp 107 5
imp 100 108
imp 109 5
= 1 42
imp 110 111
imp 90 112
imp 62 113
imp 29 114
imp 26 115
imp 22 116
imp 18 117
imp 11 118
imp 8 119
all 120
all 121
all 122
all 123
all 124
all 125
all 126
all 127
all 128"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 1 0
= 51 1
all 52
s 1
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
= 11 8
bot
imp 85 86
all 87
imp 88 86
all 89
= 5 8
imp 91 86
all 92
imp 93 86
all 94
= 8 0
= 28 8
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 0
= 105 20
imp 106 86
all 107
imp 108 86
= 105 8
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 0
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 20
+ 125 0
+ 104 8
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 20
+ 138 0
* 104 8
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
s 20
+ 151 0
= 152 9
imp 153 86
all 154
imp 155 86
imp 100 156
all 157
all 158
= 10 8
imp 160 86
all 161
imp 162 86
imp 163 86
all 164
= 152 8
imp 166 86
all 167
imp 168 86
imp 96 86
imp 169 170
all 171
all 172
= 0 1
imp 174 86
s 0
= 8 176
imp 177 86
all 178
imp 179 86
imp 175 180
all 181
imp 100 86
= 11 20
imp 184 86
all 185
imp 186 86
imp 183 187
all 188
all 189
imp 170 169
imp 100 191
all 192
all 193
imp 187 96
imp 100 195
all 196
all 197
= 10 20
imp 199 86
all 200
imp 201 86
imp 183 202
all 203
all 204
imp 169 86
imp 206 187
all 207
all 208
= 104 8
= 20 0
+ 104 20
= 212 11
imp 211 213
imp 210 214
all 215
all 216
all 217
all 218
+ 54 0
= 176 220
all 221
* 1 20
+ 223 0
= 8 224
imp 96 225
all 226
all 227
all 228
v n6
v n5
+ 230 231
= 232 20
+ 119 104
= 234 8
* 230 0
+ 236 119
* 231 0
+ 238 104
+ 237 239
+ 73 8
= 240 241
imp 235 242
imp 233 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
= 220 8
imp 252 86
all 253
imp 254 86
imp 255 180
all 256
s 119
+ 258 0
s 231
= 259 260
imp 261 86
all 262
imp 263 86
* 258 8
+ 265 104
= 266 231
* 258 0
+ 268 20
= 269 231
imp 270 187
imp 267 271
imp 264 272
all 273
all 274
all 275
all 276
all 277
all 278
s 104
+ 280 0
= 281 231
imp 282 86
all 283
imp 284 86
* 119 104
+ 286 20
= 287 231
imp 288 86
imp 285 289
imp 290 86
= 10 231
imp 292 86
all 293
imp 294 86
* 119 8
+ 296 0
= 297 231
imp 298 86
imp 295 299
imp 300 86
imp 211 86
imp 210 302
imp 303 86
imp 301 304
imp 291 305
all 306
all 307
all 308
all 309
all 310
all 311
= 20 1
= 8 104
imp 313 314
= 220 104
imp 316 86
all 317
imp 318 86
= 152 104
imp 320 86
all 321
imp 322 86
* 104 0
+ 324 20
= 325 119
imp 326 86
all 327
imp 328 86
imp 329 86
imp 323 330
imp 331 86
imp 319 332
imp 333 86
imp 315 334
imp 335 86
= 0 104
imp 313 337
= 10 104
imp 339 86
all 340
imp 341 86
+ 324 8
= 343 119
imp 344 86
all 345
imp 346 86
imp 347 86
imp 342 348
imp 349 86
imp 319 350
imp 351 86
imp 338 352
imp 353 86
imp 354 96
imp 336 355
all 356
all 357
all 358
all 359
v n7
s 361
+ 362 0
= 363 230
imp 364 86
all 365
imp 366 86
imp 367 86
= 0 20
hyp
+ 230 0
= 371 361
imp 372 86
all 373
imp 374 86
= 230 231
= 8 1
v n8
+ 20 378
+ 379 0
v n9
= 380 381
imp 382 86
all 383
imp 384 86
= 11 104
imp 386 86
all 387
imp 388 86
spec 197 0 370
spec 196 20 390
= 281 8
imp 392 86
all 393
imp 394 86
imp 395 86
= 259 8
imp 397 86
all 398
imp 399 86
imp 400 86
= 11 119
imp 402 86
all 403
imp 404 86
imp 401 405
spec 208 20 370
spec 406 0 407
+ 1 8
s 409
+ 410 0
= 411 409
imp 412 86
all 413
imp 414 86
spec 164 5 370
+ 8 280
+ 417 0
= 418 409
imp 419 86
all 420
imp 421 86
= 411 417
imp 423 86
all 424
imp 425 86
+ 1 20
s 427
+ 428 0
+ 20 258
= 429 430
imp 431 86
all 432
imp 433 86
+ 430 0
= 435 8
imp 436 86
all 437
imp 438 86
= 429 8
imp 440 86
all 441
imp 442 86
imp 439 443
imp 434 444
+ 1 104
s 446
+ 447 0
= 448 20
imp 449 86
all 450
imp 451 86
= 448 8
imp 453 86
all 454
imp 455 86
imp 100 456
imp 452 457
all 458
+ 0 151
s 5
spec 117 461 370
spec 459 460 462
spec 445 5 463
+ 461 20
= 465 460
spec 424 20 370
+ 410 104
= 468 0
* 1 8
* 54 20
* 1 104
* 1 119
* 1 231
* 1 230
* 1 361
* 1 378
+ 477 54
+ 476 478
+ 475 479
+ 474 480
+ 473 481
+ 472 482
+ 471 483
+ 470 484
+ 58 485
= 0 417
= 417 0
+ 477 1
+ 476 489
+ 475 490
+ 474 491
+ 473 492
+ 472 493
+ 223 494
+ 470 495
+ 58 496
+ 51 485
+ 497 498
+ 496 485
= 500 485
+ 54 1
= 502 54
* 1 381
+ 504 1
+ 477 505
+ 476 506
+ 475 507
+ 474 508
+ 473 509
+ 472 510
+ 223 511
* 54 104
+ 504 54
+ 477 514
+ 476 515
+ 475 516
+ 474 517
+ 473 518
+ 513 519
+ 223 520
+ 512 521
= 522 521
+ 58 512
+ 51 521
+ 524 525
+ 58 521
= 526 527
imp 523 528
imp 503 529
v n10
* 1 531
+ 532 1
+ 504 533
+ 477 534
+ 476 535
+ 475 536
+ 474 537
+ 473 538
+ 472 539
* 54 119
+ 532 54
+ 504 542
+ 477 543
+ 476 544
+ 475 545
+ 474 546
+ 541 547
+ 472 548
+ 540 549
= 550 8
+ 58 540
+ 51 549
+ 552 553
+ 58 8
= 554 555
imp 551 556
imp 503 557
all 558
= 502 20
v n11
* 1 561
+ 562 1
+ 532 563
+ 504 564
+ 477 565
+ 476 566
+ 475 567
+ 474 568
+ 473 569
* 54 231
+ 562 54
+ 532 572
+ 504 573
+ 477 574
+ 476 575
+ 475 576
+ 571 577
+ 473 578
+ 570 579
= 580 8
+ 58 570
+ 51 579
+ 582 583
= 584 241
imp 581 585
imp 560 586
all 587
all 588
v n12
* 1 590
+ 591 1
+ 562 592
+ 532 593
+ 504 594
+ 477 595
+ 476 596
+ 475 597
+ 474 598
+ 599 104
= 600 8
+ 58 599
+ 51 104
+ 602 603
= 604 241
imp 601 605
imp 560 606
all 607
all 608
all 609
+ 58 119
+ 611 603
= 612 241
imp 235 613
imp 560 614
all 615
all 616
all 617
all 618
+ 54 231
= 620 20
+ 611 239
= 622 241
imp 235 623
imp 621 624
all 625
all 626
all 627
all 628
all 629
spec 250 54 370
spec 630 1 631
spec 619 496 632
spec 610 485 633
spec 589 54 634
spec 559 485 635
spec 530 0 636
spec 3 54 370
mp 503 637 638
+ 495 484
= 640 484
+ 1 1
= 642 1
+ 511 520
= 644 520
+ 51 511
+ 51 520
+ 646 647
= 648 647
imp 645 649
imp 643 650
+ 539 548
= 652 8
+ 51 539
+ 51 548
+ 654 655
+ 51 8
= 656 657
imp 653 658
imp 643 659
all 660
= 642 20
+ 569 578
= 663 8
+ 51 569
+ 51 578
+ 665 666
= 667 241
imp 664 668
imp 662 669
all 670
all 671
+ 598 104
= 673 8
+ 51 598
+ 675 603
= 676 241
imp 674 677
imp 662 678
all 679
all 680
all 681
+ 51 119
+ 683 603
= 684 241
imp 235 685
imp 662 686
all 687
all 688
all 689
all 690
+ 1 231
= 692 20
+ 683 239
= 694 241
imp 235 695
imp 693 696
all 697
all 698
all 699
all 700
all 701
spec 250 1 370
spec 702 1 703
spec 691 495 704
spec 682 484 705
spec 672 1 706
spec 661 484 707
spec 651 8 708
spec 3 1 370
mp 643 709 710
+ 494 483
= 712 483
+ 1 54
= 714 54
+ 510 519
= 716 519
+ 51 510
+ 58 519
+ 718 719
= 720 719
imp 717 721
imp 715 722
+ 538 547
= 724 8
+ 51 538
+ 58 547
+ 726 727
= 728 555
imp 725 729
imp 715 730
all 731
= 714 20
+ 568 577
= 734 8
+ 51 568
+ 58 577
+ 736 737
= 738 241
imp 735 739
imp 733 740
all 741
all 742
+ 597 104
= 744 8
+ 51 597
+ 58 104
+ 746 747
= 748 241
imp 745 749
imp 733 750
all 751
all 752
all 753
+ 683 747
= 755 241
imp 235 756
imp 733 757
all 758
all 759
all 760
all 761
spec 702 54 703
spec 762 494 763
spec 754 483 764
spec 743 54 765
spec 732 483 766
spec 723 20 767
spec 6 54 370
mp 715 768 769
+ 493 482
= 771 482
+ 509 518
= 773 518
+ 51 509
+ 51 518
+ 775 776
= 777 776
imp 774 778
imp 643 779
+ 537 546
= 781 8
+ 51 537
+ 51 546
+ 783 784
= 785 657
imp 782 786
imp 643 787
all 788
+ 567 576
= 790 8
+ 51 567
+ 51 576
+ 792 793
= 794 241
imp 791 795
imp 662 796
all 797
all 798
+ 596 104
= 800 8
+ 51 596
+ 802 603
= 803 241
imp 801 804
imp 662 805
all 806
all 807
all 808
spec 691 493 704
spec 809 482 810
spec 799 1 811
spec 789 482 812
spec 780 104 813
mp 643 814 710
+ 492 481
= 816 481
+ 508 517
= 818 517
+ 51 508
+ 51 517
+ 820 821
= 822 821
imp 819 823
imp 643 824
+ 536 545
= 826 8
+ 51 536
+ 51 545
+ 828 829
= 830 657
imp 827 831
imp 643 832
all 833
+ 566 575
= 835 8
+ 51 566
+ 51 575
+ 837 838
= 839 241
imp 836 840
imp 662 841
all 842
all 843
+ 595 104
= 845 8
+ 51 595
+ 847 603
= 848 241
imp 846 849
imp 662 850
all 851
all 852
all 853
spec 691 492 704
spec 854 481 855
spec 844 1 856
spec 834 481 857
spec 825 119 858
mp 643 859 710
+ 491 480
= 861 480
+ 507 516
= 863 516
+ 51 507
+ 51 516
+ 865 866
= 867 866
imp 864 868
imp 643 869
+ 535 544
= 871 8
+ 51 535
+ 51 544
+ 873 874
= 875 657
imp 872 876
imp 643 877
all 878
+ 565 574
= 880 8
+ 51 565
+ 51 574
+ 882 883
= 884 241
imp 881 885
imp 662 886
all 887
all 888
+ 594 104
= 890 8
+ 51 594
+ 892 603
= 893 241
imp 891 894
imp 662 895
all 896
all 897
all 898
spec 691 491 704
spec 899 480 900
spec 889 1 901
spec 879 480 902
spec 870 231 903
mp 643 904 710
+ 490 479
= 906 479
+ 506 515
= 908 515
+ 51 506
+ 51 515
+ 910 911
= 912 911
imp 909 913
imp 643 914
+ 534 543
= 916 8
+ 51 534
+ 51 543
+ 918 919
= 920 657
imp 917 921
imp 643 922
all 923
+ 564 573
= 925 8
+ 51 564
+ 51 573
+ 927 928
= 929 241
imp 926 930
imp 662 931
all 932
all 933
+ 593 104
= 935 8
+ 51 593
+ 937 603
= 938 241
imp 936 939
imp 662 940
all 941
all 942
all 943
spec 691 490 704
spec 944 479 945
spec 934 1 946
spec 924 479 947
spec 915 230 948
mp 643 949 710
+ 489 478
= 951 478
+ 505 514
= 953 514
+ 51 505
+ 51 514
+ 955 956
= 957 956
imp 954 958
imp 643 959
+ 533 542
= 961 8
+ 51 533
+ 51 542
+ 963 964
= 965 657
imp 962 966
imp 643 967
all 968
+ 563 572
= 970 8
+ 51 563
+ 51 572
+ 972 973
= 974 241
imp 971 975
imp 662 976
all 977
all 978
+ 592 104
= 980 8
+ 51 592
+ 982 603
= 983 241
imp 981 984
imp 662 985
all 986
all 987
all 988
spec 691 489 704
spec 989 478 990
spec 979 1 991
spec 969 478 992
spec 960 361 993
mp 643 994 710
+ 51 1
+ 51 54
+ 996 997
= 998 997
imp 715 999
imp 643 1000
= 714 8
= 998 657
imp 1002 1003
imp 643 1004
all 1005
= 998 241
imp 1002 1007
imp 662 1008
all 1009
all 1010
= 446 8
+ 996 603
= 1013 241
imp 1012 1014
imp 662 1015
all 1016
all 1017
all 1018
spec 691 1 704
spec 1019 54 1020
spec 1011 1 1021
spec 1006 54 1022
spec 1001 378 1023
mp 643 1024 710
mp 715 1025 769
mp 952 995 1026
mp 907 950 1027
mp 862 905 1028
mp 817 860 1029
mp 772 815 1030
mp 713 770 1031
mp 641 711 1032
mp 501 639 1033
= 151 498
= 0 497
* 54 8
+ 1037 512
= 8 1038
= 280 0
+ 1038 0
= 417 1041
imp 1040 1042
imp 1039 1043
= 258 0
= 430 11
imp 1045 1046
imp 40 1047
all 1048
spec 218 0 370
spec 217 151 1050
spec 1049 497 1051
spec 1044 498 1052
= 0 1038
= 1038 0
add0 0
law 1056
+ 0 496
+ 8 512
= 1059 11
= 512 0
add0 1
law 1062
+ 1 495
+ 1 511
= 1065 5
= 511 0
+ 1 494
+ 1 510
= 1069 5
= 510 0
+ 1 493
+ 1 509
= 1073 5
= 509 0
+ 1 492
+ 1 508
= 1077 5
= 508 0
+ 1 491
+ 1 507
= 1081 5
= 507 0
+ 1 490
+ 1 506
= 1085 5
= 506 0
+ 1 489
+ 1 505
= 1089 5
= 505 0
= 505 2
spec 52 378 370
refl 489
law 1094
subst 1092 477 1 1093 1095
subst 1091 642 1 1063 1096
refl 1088
law 1098
subst 1090 489 1 1097 1099
+ 0 505
= 506 1101
spec 52 361 370
refl 490
law 1104
subst 1102 476 1 1103 1105
subst 1087 1088 642 1100 1106
subst 1087 642 1 1063 1107
refl 1084
law 1109
subst 1086 490 1 1108 1110
+ 0 506
= 507 1112
spec 52 230 370
refl 491
law 1115
subst 1113 475 1 1114 1116
subst 1083 1084 642 1111 1117
subst 1083 642 1 1063 1118
refl 1080
law 1120
subst 1082 491 1 1119 1121
+ 0 507
= 508 1123
spec 52 231 370
refl 492
law 1126
subst 1124 474 1 1125 1127
subst 1079 1080 642 1122 1128
subst 1079 642 1 1063 1129
refl 1076
law 1131
subst 1078 492 1 1130 1132
+ 0 508
= 509 1134
spec 52 119 370
refl 493
law 1137
subst 1135 473 1 1136 1138
subst 1075 1076 642 1133 1139
subst 1075 642 1 1063 1140
refl 1072
law 1142
subst 1074 493 1 1141 1143
+ 0 509
= 510 1145
spec 52 104 370
refl 494
law 1148
subst 1146 472 1 1147 1149
subst 1071 1072 642 1144 1150
subst 1071 642 1 1063 1151
refl 1068
law 1153
subst 1070 494 1 1152 1154
+ 0 510
= 511 1156
spec 52 20 370
refl 495
law 1159
subst 1157 223 1 1158 1160
subst 1067 1068 642 1155 1161
subst 1067 642 1 1063 1162
refl 1064
law 1164
subst 1066 495 1 1163 1165
+ 0 511
= 512 1167
spec 52 8 370
refl 496
law 1170
subst 1168 470 1 1169 1171
subst 1061 1064 642 1166 1172
subst 1061 642 1 1063 1173
refl 1058
law 1175
subst 1060 496 1 1174 1176
+ 0 512
= 1038 1178
spec 59 0 370
refl 497
law 1181
subst 1179 58 0 1180 1182
subst 1055 1058 2 1177 1183
subst 1055 2 0 1057 1184
subst 1054 497 0 1185 1182
mp 1036 1053 1186
+ 54 20
+ 54 104
= 1189 0
+ 223 483
+ 470 1191
+ 51 1192
+ 471 494
+ 470 1194
+ 51 1195
+ 1193 1196
+ 1192 1195
= 1198 485
+ 472 519
+ 223 1200
+ 513 510
+ 223 1202
+ 1201 1203
= 1204 521
+ 51 1201
+ 51 1203
+ 1206 1207
= 1208 525
imp 1205 1209
imp 643 1210
+ 473 547
+ 472 1212
+ 541 538
+ 472 1214
+ 1213 1215
= 1216 8
+ 51 1213
+ 51 1215
+ 1218 1219
= 1220 657
imp 1217 1221
imp 643 1222
all 1223
+ 474 577
+ 473 1225
+ 571 568
+ 473 1227
+ 1226 1228
= 1229 8
+ 51 1226
+ 51 1228
+ 1231 1232
= 1233 241
imp 1230 1234
imp 662 1235
all 1236
all 1237
+ 591 54
+ 562 1239
+ 532 1240
+ 504 1241
+ 477 1242
+ 476 1243
+ 475 1244
+ 474 1245
+ 1246 104
= 1247 8
+ 51 1246
+ 1249 603
= 1250 241
imp 1248 1251
imp 662 1252
all 1253
all 1254
all 1255
spec 691 1192 704
spec 1256 1195 1257
spec 1238 1 1258
spec 1224 485 1259
spec 1211 0 1260
mp 643 1261 710
+ 1191 1194
= 1263 484
+ 1200 1202
= 1265 520
+ 51 1200
+ 51 1202
+ 1267 1268
= 1269 647
imp 1266 1270
imp 643 1271
+ 1212 1214
= 1273 8
+ 51 1212
+ 51 1214
+ 1275 1276
= 1277 657
imp 1274 1278
imp 643 1279
all 1280
+ 1225 1227
= 1282 8
+ 51 1225
+ 51 1227
+ 1284 1285
= 1286 241
imp 1283 1287
imp 662 1288
all 1289
all 1290
+ 1245 104
= 1292 8
+ 51 1245
+ 1294 603
= 1295 241
imp 1293 1296
imp 662 1297
all 1298
all 1299
all 1300
spec 691 1191 704
spec 1301 1194 1302
spec 1291 1 1303
spec 1281 484 1304
spec 1272 8 1305
mp 643 1306 710
+ 483 494
= 1308 483
+ 519 510
= 1310 519
+ 51 519
+ 58 510
+ 1312 1313
= 1314 719
imp 1311 1315
imp 715 1316
+ 547 538
= 1318 8
+ 51 547
+ 58 538
+ 1320 1321
= 1322 555
imp 1319 1323
imp 715 1324
all 1325
+ 577 568
= 1327 8
+ 51 577
+ 58 568
+ 1329 1330
= 1331 241
imp 1328 1332
imp 733 1333
all 1334
all 1335
+ 1244 104
= 1337 8
+ 51 1244
+ 1339 747
= 1340 241
imp 1338 1341
imp 733 1342
all 1343
all 1344
all 1345
spec 762 483 763
spec 1346 494 1347
spec 1336 54 1348
spec 1326 483 1349
spec 1317 20 1350
mp 715 1351 769
+ 482 493
= 1353 482
+ 518 509
= 1355 518
+ 776 775
= 1357 776
imp 1356 1358
imp 643 1359
+ 546 537
= 1361 8
+ 784 783
= 1363 657
imp 1362 1364
imp 643 1365
all 1366
+ 576 567
= 1368 8
+ 793 792
= 1370 241
imp 1369 1371
imp 662 1372
all 1373
all 1374
+ 1243 104
= 1376 8
+ 51 1243
+ 1378 603
= 1379 241
imp 1377 1380
imp 662 1381
all 1382
all 1383
all 1384
spec 691 482 704
spec 1385 493 1386
spec 1375 1 1387
spec 1367 482 1388
spec 1360 104 1389
mp 643 1390 710
+ 481 492
= 1392 481
+ 517 508
= 1394 517
+ 821 820
= 1396 821
imp 1395 1397
imp 643 1398
+ 545 536
= 1400 8
+ 829 828
= 1402 657
imp 1401 1403
imp 643 1404
all 1405
+ 575 566
= 1407 8
+ 838 837
= 1409 241
imp 1408 1410
imp 662 1411
all 1412
all 1413
+ 1242 104
= 1415 8
+ 51 1242
+ 1417 603
= 1418 241
imp 1416 1419
imp 662 1420
all 1421
all 1422
all 1423
spec 691 481 704
spec 1424 492 1425
spec 1414 1 1426
spec 1406 481 1427
spec 1399 119 1428
mp 643 1429 710
+ 480 491
= 1431 480
+ 516 507
= 1433 516
+ 866 865
= 1435 866
imp 1434 1436
imp 643 1437
+ 544 535
= 1439 8
+ 874 873
= 1441 657
imp 1440 1442
imp 643 1443
all 1444
+ 574 565
= 1446 8
+ 883 882
= 1448 241
imp 1447 1449
imp 662 1450
all 1451
all 1452
+ 1241 104
= 1454 8
+ 51 1241
+ 1456 603
= 1457 241
imp 1455 1458
imp 662 1459
all 1460
all 1461
all 1462
spec 691 480 704
spec 1463 491 1464
spec 1453 1 1465
spec 1445 480 1466
spec 1438 231 1467
mp 643 1468 710
+ 479 490
= 1470 479
+ 515 506
= 1472 515
+ 911 910
= 1474 911
imp 1473 1475
imp 643 1476
+ 543 534
= 1478 8
+ 919 918
= 1480 657
imp 1479 1481
imp 643 1482
all 1483
+ 573 564
= 1485 8
+ 928 927
= 1487 241
imp 1486 1488
imp 662 1489
all 1490
all 1491
+ 1240 104
= 1493 8
+ 51 1240
+ 1495 603
= 1496 241
imp 1494 1497
imp 662 1498
all 1499
all 1500
all 1501
spec 691 479 704
spec 1502 490 1503
spec 1492 1 1504
spec 1484 479 1505
spec 1477 230 1506
mp 643 1507 710
+ 478 489
= 1509 478
+ 514 505
= 1511 514
+ 956 955
= 1513 956
imp 1512 1514
imp 643 1515
+ 542 533
= 1517 8
+ 964 963
= 1519 657
imp 1518 1520
imp 643 1521
all 1522
+ 572 563
= 1524 8
+ 973 972
= 1526 241
imp 1525 1527
imp 662 1528
all 1529
all 1530
+ 1239 104
= 1532 8
+ 51 1239
+ 1534 603
= 1535 241
imp 1533 1536
imp 662 1537
all 1538
all 1539
all 1540
spec 691 478 704
spec 1541 489 1542
spec 1531 1 1543
spec 1523 478 1544
spec 1516 361 1545
mp 643 1546 710
+ 997 996
= 1548 997
imp 503 1549
imp 643 1550
= 502 8
= 1548 657
imp 1552 1553
imp 643 1554
all 1555
= 1548 241
imp 1552 1557
imp 662 1558
all 1559
all 1560
= 1189 8
+ 997 603
= 1563 241
imp 1562 1564
imp 662 1565
all 1566
all 1567
all 1568
spec 691 54 704
spec 1569 1 1570
spec 1561 1 1571
spec 1556 54 1572
spec 1551 378 1573
mp 643 1574 710
mp 503 1575 638
mp 1510 1547 1576
mp 1471 1508 1577
mp 1432 1469 1578
mp 1393 1430 1579
mp 1354 1391 1580
mp 1309 1352 1581
mp 1264 1307 1582
mp 1199 1262 1583
= 20 1196
= 54 1193
+ 470 1201
= 54 1587
= 104 0
+ 1587 0
= 1189 1590
imp 1589 1591
imp 1588 1592
= 54 8
= 119 0
+ 54 119
= 1596 11
imp 1595 1597
imp 1594 1598
all 1599
= 1188 11
imp 211 1601
imp 1594 1602
all 1603
all 1604
spec 218 54 370
spec 1605 20 1606
spec 1600 1193 1607
spec 1593 1196 1608
= 54 1192
= 54 0
+ 470 0
= 54 1612
imp 1611 1613
spec 228 0 370
spec 227 54 1615
spec 1614 1192 1616
= 54 1191
= 54 224
imp 1611 1619
+ 472 0
= 8 1621
imp 96 1622
all 1623
spec 228 8 370
spec 1624 54 1625
spec 1620 1191 1626
= 54 483
= 54 1621
imp 1611 1629
+ 473 0
= 8 1631
imp 96 1632
all 1633
spec 228 20 370
spec 1634 54 1635
spec 1630 483 1636
= 54 482
= 54 1631
imp 1611 1639
+ 474 0
= 8 1641
imp 96 1642
all 1643
spec 228 104 370
spec 1644 54 1645
spec 1640 482 1646
= 54 481
= 54 1641
imp 1611 1649
+ 475 0
= 8 1651
imp 96 1652
all 1653
spec 228 119 370
spec 1654 54 1655
spec 1650 481 1656
= 54 480
= 54 1651
imp 1611 1659
+ 476 0
= 8 1661
imp 96 1662
all 1663
spec 228 231 370
spec 1664 54 1665
spec 1660 480 1666
= 54 479
= 54 1661
imp 1611 1669
+ 477 0
= 8 1671
imp 96 1672
all 1673
spec 228 230 370
spec 1674 54 1675
spec 1670 479 1676
= 54 478
= 54 1671
imp 1611 1679
+ 504 0
= 8 1681
imp 96 1682
all 1683
spec 228 361 370
spec 1684 54 1685
spec 1680 478 1686
= 54 54
= 54 1681
imp 1611 1689
+ 532 0
= 8 1691
imp 96 1692
all 1693
spec 228 378 370
spec 1694 54 1695
spec 1690 54 1696
refl 54
law 1698
mp 1688 1697 1699
mp 1678 1687 1700
mp 1668 1677 1701
mp 1658 1667 1702
mp 1648 1657 1703
mp 1638 1647 1704
mp 1628 1637 1705
mp 1618 1627 1706
mp 1610 1617 1707
mp 1586 1609 1708
+ 470 1203
= 0 1710
= 1710 0
spec 6 20 370
+ 1 1195
+ 1 1203
= 1715 5
= 1203 0
+ 1 1194
+ 1 1202
= 1719 5
= 1202 0
+ 20 1
add0 20
law 1723
+ 20 494
+ 104 510
= 1726 105
refl 1725
law 1728
subst 1727 494 1 1152 1729
= 1202 1156
spec 59 20 370
refl 1194
law 1733
subst 1731 471 20 1732 1734
subst 1721 1725 1722 1730 1735
subst 1721 1722 20 1724 1736
refl 1718
law 1738
subst 1720 1194 20 1737 1739
+ 0 1202
= 1203 1741
refl 1195
law 1743
subst 1742 470 1 1169 1744
subst 1717 1718 427 1740 1745
subst 1717 427 20 1713 1746
refl 1714
law 1748
subst 1716 1195 20 1747 1749
+ 0 1203
= 1710 1751
spec 52 0 370
refl 1196
law 1754
subst 1752 51 1 1753 1755
subst 1712 1714 427 1750 1756
subst 1712 427 20 1713 1757
subst 1711 1196 20 1758 1755
mp 1585 1709 1759
subst 1190 1197 498 1584 1760
spec 221 20 370
subst 1040 1188 498 1761 1762
mp 1035 1187 1763
subst 488 499 486 1034 1764
refl 460
law 1766
subst 487 460 486 1765 1767
+ 58 1192
+ 1769 1196
+ 58 1201
+ 1771 1207
= 1772 527
imp 1205 1773
imp 503 1774
+ 58 1213
+ 1776 1219
= 1777 555
imp 1217 1778
imp 503 1779
all 1780
+ 58 1226
+ 1782 1232
= 1783 241
imp 1230 1784
imp 560 1785
all 1786
all 1787
+ 58 1246
+ 1789 603
= 1790 241
imp 1248 1791
imp 560 1792
all 1793
all 1794
all 1795
spec 619 1192 632
spec 1796 1195 1797
spec 1788 54 1798
spec 1781 485 1799
spec 1775 0 1800
mp 503 1801 638
mp 1199 1802 1583
= 461 1769
+ 1037 1201
= 410 1805
+ 1805 0
= 468 1807
imp 1589 1808
imp 1806 1809
= 428 8
+ 428 119
= 1812 11
imp 1595 1813
imp 1811 1814
all 1815
= 447 8
+ 447 20
= 1818 11
imp 211 1819
imp 1817 1820
all 1821
all 1822
spec 218 461 370
spec 1823 20 1824
spec 1816 1769 1825
spec 1810 1196 1826
= 410 0
+ 54 5
+ 54 409
= 1830 0
+ 1193 497
+ 1192 496
= 1833 1192
+ 1201 512
= 1835 1201
+ 1206 524
= 1837 1771
imp 1836 1838
imp 715 1839
+ 1213 540
= 1841 8
+ 1218 552
= 1843 555
imp 1842 1844
imp 715 1845
all 1846
+ 1226 570
= 1848 8
+ 1231 582
= 1850 241
imp 1849 1851
imp 733 1852
all 1853
all 1854
+ 1249 747
= 1856 241
imp 1248 1857
imp 733 1858
all 1859
all 1860
all 1861
spec 762 1192 763
spec 1862 496 1863
spec 1855 54 1864
spec 1847 1192 1865
spec 1840 0 1866
mp 715 1867 769
+ 1191 495
= 1869 1191
+ 1200 511
= 1871 1200
+ 1267 646
= 1873 1267
imp 1872 1874
imp 643 1875
+ 1212 539
= 1877 8
+ 1275 654
= 1879 657
imp 1878 1880
imp 643 1881
all 1882
+ 1225 569
= 1884 8
+ 1284 665
= 1886 241
imp 1885 1887
imp 662 1888
all 1889
all 1890
spec 1301 495 1302
spec 1891 1 1892
spec 1883 1191 1893
spec 1876 8 1894
mp 643 1895 710
+ 1312 718
= 1897 1312
imp 1311 1898
imp 643 1899
+ 1320 726
= 1901 657
imp 1319 1902
imp 643 1903
all 1904
+ 1329 736
= 1906 241
imp 1328 1907
imp 662 1908
all 1909
all 1910
+ 1339 603
= 1912 241
imp 1338 1913
imp 662 1914
all 1915
all 1916
all 1917
spec 691 483 704
spec 1918 494 1919
spec 1911 1 1920
spec 1905 483 1921
spec 1900 20 1922
mp 643 1923 710
mp 1309 1924 1581
mp 1870 1896 1925
mp 1834 1868 1926
= 5 497
= 409 0
= 1830 1590
imp 1929 1930
imp 1588 1931
= 427 0
+ 54 427
= 1934 11
imp 1933 1935
imp 1594 1936
all 1937
spec 1605 5 1606
spec 1938 1193 1939
spec 1932 497 1940
mp 1586 1941 1708
+ 51 496
+ 1943 497
+ 496 496
= 1945 496
+ 512 512
= 1947 512
+ 51 512
+ 1949 524
= 1950 524
imp 1948 1951
imp 715 1952
+ 540 540
= 1954 8
+ 51 540
+ 1956 552
= 1957 555
imp 1955 1958
imp 715 1959
all 1960
+ 570 570
= 1962 8
+ 51 570
+ 1964 582
= 1965 241
imp 1963 1966
imp 733 1967
all 1968
all 1969
+ 51 599
+ 1971 747
= 1972 241
imp 601 1973
imp 733 1974
all 1975
all 1976
all 1977
spec 762 496 763
spec 1978 496 1979
spec 1970 54 1980
spec 1961 496 1981
spec 1953 0 1982
mp 715 1983 769
+ 495 495
= 1985 495
+ 511 511
= 1987 511
+ 646 646
= 1989 646
imp 1988 1990
imp 643 1991
+ 539 539
= 1993 8
+ 654 654
= 1995 657
imp 1994 1996
imp 643 1997
all 1998
+ 569 569
= 2000 8
+ 665 665
= 2002 241
imp 2001 2003
imp 662 2004
all 2005
all 2006
spec 682 495 705
spec 2007 1 2008
spec 1999 495 2009
spec 1992 8 2010
mp 643 2011 710
+ 494 494
= 2013 494
+ 510 510
= 2015 510
+ 718 718
= 2017 718
imp 2016 2018
imp 643 2019
+ 538 538
= 2021 8
+ 726 726
= 2023 657
imp 2022 2024
imp 643 2025
all 2026
+ 568 568
= 2028 8
+ 736 736
= 2030 241
imp 2029 2031
imp 662 2032
all 2033
all 2034
+ 746 603
= 2036 241
imp 745 2037
imp 662 2038
all 2039
all 2040
all 2041
spec 691 494 704
spec 2042 494 2043
spec 2035 1 2044
spec 2027 494 2045
spec 2020 20 2046
mp 643 2047 710
+ 493 493
= 2049 493
+ 509 509
= 2051 509
+ 775 775
= 2053 775
imp 2052 2054
imp 643 2055
+ 537 537
= 2057 8
+ 783 783
= 2059 657
imp 2058 2060
imp 643 2061
all 2062
+ 567 567
= 2064 8
+ 792 792
= 2066 241
imp 2065 2067
imp 662 2068
all 2069
all 2070
spec 809 493 810
spec 2071 1 2072
spec 2063 493 2073
spec 2056 104 2074
mp 643 2075 710
+ 492 492
= 2077 492
+ 508 508
= 2079 508
+ 820 820
= 2081 820
imp 2080 2082
imp 643 2083
+ 536 536
= 2085 8
+ 828 828
= 2087 657
imp 2086 2088
imp 643 2089
all 2090
+ 566 566
= 2092 8
+ 837 837
= 2094 241
imp 2093 2095
imp 662 2096
all 2097
all 2098
spec 854 492 855
spec 2099 1 2100
spec 2091 492 2101
spec 2084 119 2102
mp 643 2103 710
+ 491 491
= 2105 491
+ 507 507
= 2107 507
+ 865 865
= 2109 865
imp 2108 2110
imp 643 2111
+ 535 535
= 2113 8
+ 873 873
= 2115 657
imp 2114 2116
imp 643 2117
all 2118
+ 565 565
= 2120 8
+ 882 882
= 2122 241
imp 2121 2123
imp 662 2124
all 2125
all 2126
spec 899 491 900
spec 2127 1 2128
spec 2119 491 2129
spec 2112 231 2130
mp 643 2131 710
+ 490 490
= 2133 490
+ 506 506
= 2135 506
+ 910 910
= 2137 910
imp 2136 2138
imp 643 2139
+ 534 534
= 2141 8
+ 918 918
= 2143 657
imp 2142 2144
imp 643 2145
all 2146
+ 564 564
= 2148 8
+ 927 927
= 2150 241
imp 2149 2151
imp 662 2152
all 2153
all 2154
spec 944 490 945
spec 2155 1 2156
spec 2147 490 2157
spec 2140 230 2158
mp 643 2159 710
+ 489 489
= 2161 489
+ 505 505
= 2163 505
+ 955 955
= 2165 955
imp 2164 2166
imp 643 2167
+ 533 533
= 2169 8
+ 963 963
= 2171 657
imp 2170 2172
imp 643 2173
all 2174
+ 563 563
= 2176 8
+ 972 972
= 2178 241
imp 2177 2179
imp 662 2180
all 2181
all 2182
spec 989 489 990
spec 2183 1 2184
spec 2175 489 2185
spec 2168 361 2186
mp 643 2187 710
+ 996 996
= 2189 996
imp 643 2190
imp 643 2191
= 642 8
= 2189 657
imp 2193 2194
imp 643 2195
all 2196
= 2189 241
imp 2193 2198
imp 662 2199
all 2200
all 2201
spec 1019 1 1020
spec 2202 1 2203
spec 2197 1 2204
spec 2192 378 2205
mp 643 2206 710
mp 643 2207 710
mp 2162 2188 2208
mp 2134 2160 2209
mp 2106 2132 2210
mp 2078 2104 2211
mp 2050 2076 2212
mp 2014 2048 2213
mp 1986 2012 2214
mp 1946 1984 2215
= 1 1943
+ 470 512
= 1 2218
+ 2218 0
= 409 2220
imp 96 2221
imp 2219 2222
= 1 8
= 427 11
imp 211 2225
imp 2224 2226
all 2227
all 2228
spec 218 1 370
spec 2229 0 2230
spec 2228 1943 2231
spec 2223 497 2232
= 1 496
= 1 0
= 1 1612
imp 2235 2236
spec 227 1 1615
spec 2237 496 2238
= 1 495
= 1 224
imp 2235 2241
spec 1624 1 1625
spec 2242 495 2243
= 1 494
= 1 1621
imp 2235 2246
spec 1634 1 1635
spec 2247 494 2248
= 1 493
= 1 1631
imp 2235 2251
spec 1644 1 1645
spec 2252 493 2253
= 1 492
= 1 1641
imp 2235 2256
spec 1654 1 1655
spec 2257 492 2258
= 1 491
= 1 1651
imp 2235 2261
spec 1664 1 1665
spec 2262 491 2263
= 1 490
= 1 1661
imp 2235 2266
spec 1674 1 1675
spec 2267 490 2268
= 1 489
= 1 1671
imp 2235 2271
spec 1684 1 1685
spec 2272 489 2273
= 1 1
= 1 1681
imp 2235 2276
spec 1694 1 1695
spec 2277 1 2278
refl 1
law 2280
mp 2275 2279 2281
mp 2270 2274 2282
mp 2265 2269 2283
mp 2260 2264 2284
mp 2255 2259 2285
mp 2250 2254 2286
mp 2245 2249 2287
mp 2240 2244 2288
mp 2234 2239 2289
mp 2217 2233 2290
mp 1036 2291 1186
subst 1929 1944 497 2216 2292
mp 1928 1942 2293
subst 1831 1832 1769 1927 2294
spec 221 5 370
subst 1828 1829 1769 2295 2296
mp 1804 1827 2297
mp 1585 2298 1759
subst 469 1770 486 1803 2299
subst 469 486 460 1768 2300
mp 466 467 2301
intro 2302
mp 426 464 2303
= 11 1
imp 2305 86
all 2306
imp 2307 86
= 28 1
imp 2309 86
all 2310
imp 2311 86
= 435 409
imp 2313 86
all 2314
imp 2315 86
imp 400 2316
imp 2312 2317
= 105 1
imp 2319 86
all 2320
imp 2321 86
+ 212 0
= 2323 409
imp 2324 86
all 2325
imp 2326 86
imp 100 2327
imp 2322 2328
all 2329
spec 136 0 370
spec 135 1 2331
spec 2330 151 2332
spec 2318 0 2333
spec 102 0 370
spec 101 1 2335
mp 174 2336 370
mp 2308 2334 2337
mp 395 2338 370
mp 422 2304 2339
mp 415 416 2340
intro 2341
mp 396 408 2342
mp 389 391 2343
imp 342 86
spec 208 0 370
spec 207 20 2346
= 448 446
imp 2348 86
all 2349
imp 2350 86
spec 164 427 370
+ 104 9
+ 2353 0
= 2354 446
imp 2355 86
all 2356
imp 2357 86
= 448 2353
imp 2359 86
all 2360
imp 2361 86
+ 1 119
s 2363
+ 2364 0
+ 119 151
= 2365 2366
imp 2367 86
all 2368
imp 2369 86
+ 2366 0
= 2371 8
imp 2372 86
all 2373
imp 2374 86
= 2365 8
imp 2376 86
all 2377
imp 2378 86
imp 2375 2379
imp 2370 2380
s 692
+ 2382 0
= 2383 20
imp 2384 86
all 2385
imp 2386 86
= 2383 8
imp 2388 86
all 2389
imp 2390 86
imp 100 2391
imp 2387 2392
all 2393
+ 20 176
spec 117 428 370
spec 2394 2395 2396
spec 2381 427 2397
= 429 2395
spec 2360 0 370
+ 447 8
= 2401 0
= 0 2353
= 2353 0
+ 1196 1769
+ 1195 1192
= 2406 485
+ 1203 1201
= 2408 521
+ 1207 1771
= 2410 527
imp 2409 2411
imp 715 2412
+ 1215 1213
= 2414 8
+ 1219 1776
= 2416 555
imp 2415 2417
imp 715 2418
all 2419
+ 1228 1226
= 2421 8
+ 1232 1782
= 2423 241
imp 2422 2424
imp 733 2425
all 2426
all 2427
* 54 230
+ 2429 597
+ 474 2430
+ 2431 104
= 2432 8
+ 51 2431
+ 2434 747
= 2435 241
imp 2433 2436
imp 733 2437
all 2438
all 2439
all 2440
spec 762 1195 763
spec 2441 1192 2442
spec 2428 54 2443
spec 2420 485 2444
spec 2413 0 2445
mp 715 2446 769
+ 1194 1191
= 2448 484
+ 1202 1200
= 2450 520
+ 1268 1267
= 2452 647
imp 2451 2453
imp 643 2454
+ 1214 1212
= 2456 8
+ 1276 1275
= 2458 657
imp 2457 2459
imp 643 2460
all 2461
+ 1227 1225
= 2463 8
+ 1285 1284
= 2465 241
imp 2464 2466
imp 662 2467
all 2468
all 2469
+ 2430 104
= 2471 8
+ 51 2430
+ 2473 603
= 2474 241
imp 2472 2475
imp 662 2476
all 2477
all 2478
all 2479
spec 691 1194 704
spec 2480 1191 2481
spec 2470 1 2482
spec 2462 484 2483
spec 2455 8 2484
mp 643 2485 710
+ 1313 1312
= 2487 719
imp 717 2488
imp 503 2489
+ 1321 1320
= 2491 555
imp 725 2492
imp 503 2493
all 2494
+ 1330 1329
= 2496 241
imp 735 2497
imp 560 2498
all 2499
all 2500
+ 58 597
+ 2502 603
= 2503 241
imp 745 2504
imp 560 2505
all 2506
all 2507
all 2508
spec 619 494 632
spec 2509 483 2510
spec 2501 54 2511
spec 2495 483 2512
spec 2490 20 2513
mp 503 2514 638
mp 713 2515 1031
mp 2449 2486 2516
mp 2407 2447 2517
= 176 1769
= 104 1710
= 9 0
+ 1710 0
= 2353 2522
imp 2521 2523
imp 2520 2524
= 119 8
= 151 0
= 2366 11
imp 2527 2528
imp 2526 2529
all 2530
= 231 8
+ 231 20
= 2533 11
imp 211 2534
imp 2532 2535
all 2536
all 2537
spec 218 20 370
spec 2538 176 2539
spec 2531 1196 2540
spec 2525 1769 2541
mp 1585 2542 1759
+ 54 8
= 2544 0
= 2544 1590
imp 96 2546
imp 1588 2547
spec 1605 0 1606
spec 1604 1193 2549
spec 2548 497 2550
mp 1586 2551 1708
mp 1036 2552 1186
subst 2545 1832 1769 1927 2553
spec 221 0 370
subst 2521 220 1769 2554 2555
mp 2519 2543 2556
subst 2404 2405 486 2518 2557
refl 2395
law 2559
subst 2403 2395 486 2558 2560
+ 498 497
+ 485 496
= 2563 485
+ 521 512
= 2565 521
+ 525 524
= 2567 527
imp 2566 2568
imp 715 2569
+ 549 540
= 2571 8
+ 553 552
= 2573 555
imp 2572 2574
imp 715 2575
all 2576
+ 579 570
= 2578 8
+ 583 582
= 2580 241
imp 2579 2581
imp 733 2582
all 2583
all 2584
+ 2429 1244
+ 474 2586
+ 2587 104
= 2588 8
+ 51 2587
+ 2590 747
= 2591 241
imp 2589 2592
imp 733 2593
all 2594
all 2595
all 2596
spec 762 485 763
spec 2597 496 2598
spec 2585 54 2599
spec 2577 485 2600
spec 2570 0 2601
mp 715 2602 769
+ 484 495
= 2604 484
+ 520 511
= 2606 520
+ 647 646
= 2608 647
imp 2607 2609
imp 643 2610
+ 548 539
= 2612 8
+ 655 654
= 2614 657
imp 2613 2615
imp 643 2616
all 2617
+ 578 569
= 2619 8
+ 666 665
= 2621 241
imp 2620 2622
imp 662 2623
all 2624
all 2625
+ 2586 104
= 2627 8
+ 51 2586
+ 2629 603
= 2630 241
imp 2628 2631
imp 662 2632
all 2633
all 2634
all 2635
spec 691 484 704
spec 2636 495 2637
spec 2626 1 2638
spec 2618 484 2639
spec 2611 8 2640
mp 643 2641 710
+ 719 718
= 2643 719
imp 1311 2644
imp 503 2645
+ 727 726
= 2647 555
imp 1319 2648
imp 503 2649
all 2650
+ 737 736
= 2652 241
imp 1328 2653
imp 560 2654
all 2655
all 2656
+ 58 1244
+ 2658 603
= 2659 241
imp 1338 2660
imp 560 2661
all 2662
all 2663
all 2664
spec 619 483 632
spec 2665 494 2666
spec 2657 54 2667
spec 2651 483 2668
spec 2646 20 2669
mp 503 2670 638
mp 1309 2671 1581
mp 2605 2642 2672
mp 2564 2603 2673
= 428 498
+ 470 521
= 447 2676
+ 2676 0
= 2401 2678
imp 96 2679
imp 2677 2680
= 2364 8
+ 2364 20
= 2683 11
imp 211 2684
imp 2682 2685
all 2686
= 2382 8
+ 2382 20
= 2689 11
imp 211 2690
imp 2688 2691
all 2692
all 2693
spec 218 428 370
spec 2694 0 2695
spec 2687 498 2696
spec 2681 497 2697
= 447 0
+ 54 446
= 2700 0
= 427 1196
= 446 0
= 2700 1590
imp 2703 2704
imp 1588 2705
= 2363 0
+ 54 2363
= 2708 11
imp 2707 2709
imp 1594 2710
all 2711
spec 1605 427 1606
spec 2712 1193 2713
spec 2706 1196 2714
mp 1586 2715 1708
+ 1943 1196
+ 496 1195
= 2718 1195
+ 512 1203
= 2720 1203
+ 1949 1207
= 2722 1207
imp 2721 2723
imp 643 2724
+ 540 1215
= 2726 8
+ 1956 1219
= 2728 657
imp 2727 2729
imp 643 2730
all 2731
+ 570 1228
= 2733 8
+ 1964 1232
= 2735 241
imp 2734 2736
imp 662 2737
all 2738
all 2739
+ 1971 603
= 2741 241
imp 601 2742
imp 662 2743
all 2744
all 2745
all 2746
spec 691 496 704
spec 2747 1195 2748
spec 2740 1 2749
spec 2732 1195 2750
spec 2725 0 2751
mp 643 2752 710
+ 495 1194
= 2754 1194
+ 511 1202
= 2756 1202
+ 646 1268
= 2758 1268
imp 2757 2759
imp 643 2760
+ 539 1214
= 2762 8
+ 654 1276
= 2764 657
imp 2763 2765
imp 643 2766
all 2767
+ 569 1227
= 2769 8
+ 665 1285
= 2771 241
imp 2770 2772
imp 662 2773
all 2774
all 2775
spec 682 1194 705
spec 2776 1 2777
spec 2768 1194 2778
spec 2761 8 2779
mp 643 2780 710
+ 718 1313
= 2782 1313
imp 2016 2783
imp 715 2784
+ 726 1321
= 2786 555
imp 2022 2787
imp 715 2788
all 2789
+ 736 1330
= 2791 241
imp 2029 2792
imp 733 2793
all 2794
all 2795
spec 754 494 764
spec 2796 54 2797
spec 2790 494 2798
spec 2785 20 2799
mp 715 2800 769
mp 2014 2801 2213
mp 2755 2781 2802
mp 2719 2753 2803
= 446 2220
imp 1589 2805
imp 2219 2806
= 2363 11
imp 1595 2808
imp 2224 2809
all 2810
spec 2229 20 2230
spec 2811 1943 2812
spec 2807 1196 2813
mp 2217 2814 2290
mp 1585 2815 1759
subst 2703 2717 1196 2804 2816
mp 2702 2716 2817
subst 2701 1197 498 1584 2818
spec 221 427 370
subst 2699 1934 498 2819 2820
mp 2675 2698 2821
mp 1036 2822 1186
subst 2402 2562 486 2674 2823
subst 2402 486 2395 2561 2824
mp 2399 2400 2825
intro 2826
mp 2362 2398 2827
= 120 1
imp 2829 86
all 2830
imp 2831 86
= 2371 409
imp 2833 86
all 2834
imp 2835 86
imp 169 2836
imp 2832 2837
+ 231 0
= 2839 1
imp 2840 86
all 2841
imp 2842 86
+ 2533 0
= 2844 409
imp 2845 86
all 2846
imp 2847 86
imp 100 2848
imp 2843 2849
all 2850
= 371 104
imp 2852 86
all 2853
imp 2854 86
+ 230 20
+ 2856 0
= 2857 127
imp 2858 86
all 2859
imp 2860 86
imp 100 2861
imp 2855 2862
all 2863
all 2864
spec 136 20 370
spec 2865 1 2866
spec 2851 176 2867
spec 2838 20 2868
= 120 8
imp 2870 86
all 2871
imp 2872 86
imp 1589 2873
spec 102 20 370
spec 2874 1 2875
mp 313 2876 370
mp 2322 2869 2877
mp 342 2878 370
mp 2358 2828 2879
mp 2351 2352 2880
intro 2881
mp 2345 2347 2882
mp 113 2344 2883
intro 2884
+ 381 0
= 2886 379
imp 2887 86
all 2888
imp 2889 86
+ 378 20
+ 8 361
= 2891 2892
imp 2890 2893
imp 385 313
imp 2895 86
imp 2894 2896
mp 2895 370 370
intro 2898
intro 2899
mp 2897 370 2900
intro 2901
dne 2902
mp 385 2903 370
mp 313 2885 2904
intro 2905
s 381
+ 2907 0
= 2908 379
imp 2909 86
all 2910
imp 2911 86
imp 2912 86
s 531
+ 2914 0
= 2915 8
imp 2916 86
all 2917
imp 2918 86
imp 2919 86
= 11 531
imp 2921 86
all 2922
imp 2923 86
imp 2920 2924
spec 208 378 370
spec 2925 2892 2926
+ 1 381
+ 2928 379
s 2929
+ 2930 0
= 2931 2929
imp 2932 86
all 2933
imp 2934 86
+ 1 378
+ 2936 2892
spec 164 2937 370
s 378
+ 20 2939
+ 2940 2907
+ 2941 0
= 2942 2929
imp 2943 86
all 2944
imp 2945 86
= 2931 2941
imp 2947 86
all 2948
imp 2949 86
+ 1 531
+ 104 381
+ 2951 2952
s 2953
+ 2954 0
+ 104 2907
+ 2956 2914
= 2955 2957
imp 2958 86
all 2959
imp 2960 86
+ 2957 0
= 2962 8
imp 2963 86
all 2964
imp 2965 86
= 2955 8
imp 2967 86
all 2968
imp 2969 86
imp 2966 2970
imp 2961 2971
+ 1 561
+ 119 531
+ 2973 2974
s 2975
+ 2976 0
= 2977 20
imp 2978 86
all 2979
imp 2980 86
= 2977 8
imp 2982 86
all 2983
imp 2984 86
imp 100 2985
imp 2981 2986
all 2987
+ 8 362
+ 2989 2939
s 2937
spec 117 2991 370
spec 2988 2990 2992
spec 2972 2937 2993
+ 2991 54
= 2995 2990
spec 2948 54 370
+ 2930 54
= 2998 0
* 54 361
* 54 378
s 54
+ 3001 3002
+ 3000 3003
+ 475 3004
+ 474 3005
+ 473 3006
+ 472 3007
+ 223 3008
+ 1037 3009
+ 51 3010
= 0 2941
= 2941 0
+ 3000 478
+ 475 3014
+ 474 3015
+ 473 3016
+ 472 3017
+ 223 3018
+ 1037 3019
+ 51 3020
+ 3001 54
+ 476 3022
+ 475 3023
+ 474 3024
+ 473 3025
+ 472 3026
+ 223 3027
+ 470 3028
+ 51 3029
+ 3021 3030
+ 3020 3029
= 3032 3010
+ 3001 514
+ 476 3034
+ 475 3035
+ 474 3036
+ 473 3037
+ 472 3038
+ 471 3039
* 54 381
+ 3041 54
+ 477 3042
+ 476 3043
+ 475 3044
+ 474 3045
+ 473 3046
+ 472 3047
+ 223 3048
+ 3040 3049
+ 3041 3002
+ 3001 3051
+ 476 3052
+ 475 3053
+ 474 3054
+ 473 3055
+ 472 3056
+ 471 3057
= 3050 3058
+ 51 3040
+ 51 3049
+ 3060 3061
+ 51 3058
= 3062 3063
imp 3059 3064
imp 643 3065
+ 3041 542
+ 477 3067
+ 476 3068
+ 475 3069
+ 474 3070
+ 473 3071
+ 513 3072
* 54 531
+ 3074 54
+ 504 3075
+ 477 3076
+ 476 3077
+ 475 3078
+ 474 3079
+ 473 3080
+ 472 3081
+ 3073 3082
= 3083 8
+ 51 3073
+ 51 3082
+ 3085 3086
= 3087 657
imp 3084 3088
imp 643 3089
all 3090
+ 3074 572
+ 504 3092
+ 477 3093
+ 476 3094
+ 475 3095
+ 474 3096
+ 541 3097
* 54 561
+ 3099 54
+ 532 3100
+ 504 3101
+ 477 3102
+ 476 3103
+ 475 3104
+ 474 3105
+ 473 3106
+ 3098 3107
= 3108 8
+ 51 3098
+ 51 3107
+ 3110 3111
= 3112 241
imp 3109 3113
imp 662 3114
all 3115
all 3116
+ 3099 1239
+ 532 3118
+ 504 3119
+ 477 3120
+ 476 3121
+ 475 3122
+ 571 3123
+ 3124 104
= 3125 8
+ 51 3124
+ 3127 603
= 3128 241
imp 3126 3129
imp 662 3130
all 3131
all 3132
all 3133
spec 691 3020 704
spec 3134 3029 3135
spec 3117 1 3136
spec 3091 3010 3137
spec 3066 0 3138
mp 643 3139 710
+ 3019 3028
= 3141 3009
+ 3039 3048
= 3143 3057
+ 58 3039
+ 51 3048
+ 3145 3146
+ 58 3057
= 3147 3148
imp 3144 3149
imp 503 3150
+ 3072 3081
= 3152 8
+ 58 3072
+ 51 3081
+ 3154 3155
= 3156 555
imp 3153 3157
imp 503 3158
all 3159
+ 3097 3106
= 3161 8
+ 58 3097
+ 51 3106
+ 3163 3164
= 3165 241
imp 3162 3166
imp 560 3167
all 3168
all 3169
+ 3123 104
= 3171 8
+ 58 3123
+ 3173 603
= 3174 241
imp 3172 3175
imp 560 3176
all 3177
all 3178
all 3179
spec 619 3019 632
spec 3180 3028 3181
spec 3170 54 3182
spec 3160 3009 3183
spec 3151 8 3184
mp 503 3185 638
+ 3018 3027
= 3187 3008
+ 3038 3047
= 3189 3056
+ 51 3038
+ 51 3047
+ 3191 3192
+ 51 3056
= 3193 3194
imp 3190 3195
imp 643 3196
+ 3071 3080
= 3198 8
+ 51 3071
+ 51 3080
+ 3200 3201
= 3202 657
imp 3199 3203
imp 643 3204
all 3205
+ 3096 3105
= 3207 8
+ 51 3096
+ 51 3105
+ 3209 3210
= 3211 241
imp 3208 3212
imp 662 3213
all 3214
all 3215
+ 3122 104
= 3217 8
+ 51 3122
+ 3219 603
= 3220 241
imp 3218 3221
imp 662 3222
all 3223
all 3224
all 3225
spec 691 3018 704
spec 3226 3027 3227
spec 3216 1 3228
spec 3206 3008 3229
spec 3197 20 3230
mp 643 3231 710
+ 3017 3026
= 3233 3007
+ 3037 3046
= 3235 3055
+ 51 3037
+ 51 3046
+ 3237 3238
+ 51 3055
= 3239 3240
imp 3236 3241
imp 643 3242
+ 3070 3079
= 3244 8
+ 51 3070
+ 51 3079
+ 3246 3247
= 3248 657
imp 3245 3249
imp 643 3250
all 3251
+ 3095 3104
= 3253 8
+ 51 3095
+ 51 3104
+ 3255 3256
= 3257 241
imp 3254 3258
imp 662 3259
all 3260
all 3261
+ 3121 104
= 3263 8
+ 51 3121
+ 3265 603
= 3266 241
imp 3264 3267
imp 662 3268
all 3269
all 3270
all 3271
spec 691 3017 704
spec 3272 3026 3273
spec 3262 1 3274
spec 3252 3007 3275
spec 3243 104 3276
mp 643 3277 710
+ 3016 3025
= 3279 3006
+ 3036 3045
= 3281 3054
+ 51 3036
+ 51 3045
+ 3283 3284
+ 51 3054
= 3285 3286
imp 3282 3287
imp 643 3288
+ 3069 3078
= 3290 8
+ 51 3069
+ 51 3078
+ 3292 3293
= 3294 657
imp 3291 3295
imp 643 3296
all 3297
+ 3094 3103
= 3299 8
+ 51 3094
+ 51 3103
+ 3301 3302
= 3303 241
imp 3300 3304
imp 662 3305
all 3306
all 3307
+ 3120 104
= 3309 8
+ 51 3120
+ 3311 603
= 3312 241
imp 3310 3313
imp 662 3314
all 3315
all 3316
all 3317
spec 691 3016 704
spec 3318 3025 3319
spec 3308 1 3320
spec 3298 3006 3321
spec 3289 119 3322
mp 643 3323 710
+ 3015 3024
= 3325 3005
+ 3035 3044
= 3327 3053
+ 51 3035
+ 51 3044
+ 3329 3330
+ 51 3053
= 3331 3332
imp 3328 3333
imp 643 3334
+ 3068 3077
= 3336 8
+ 51 3068
+ 51 3077
+ 3338 3339
= 3340 657
imp 3337 3341
imp 643 3342
all 3343
+ 3093 3102
= 3345 8
+ 51 3093
+ 51 3102
+ 3347 3348
= 3349 241
imp 3346 3350
imp 662 3351
all 3352
all 3353
+ 3119 104
= 3355 8
+ 51 3119
+ 3357 603
= 3358 241
imp 3356 3359
imp 662 3360
all 3361
all 3362
all 3363
spec 691 3015 704
spec 3364 3024 3365
spec 3354 1 3366
spec 3344 3005 3367
spec 3335 231 3368
mp 643 3369 710
+ 3014 3023
= 3371 3004
+ 3034 3043
= 3373 3052
+ 51 3034
+ 51 3043
+ 3375 3376
+ 51 3052
= 3377 3378
imp 3374 3379
imp 643 3380
+ 3067 3076
= 3382 8
+ 51 3067
+ 51 3076
+ 3384 3385
= 3386 657
imp 3383 3387
imp 643 3388
all 3389
+ 3092 3101
= 3391 8
+ 51 3092
+ 51 3101
+ 3393 3394
= 3395 241
imp 3392 3396
imp 662 3397
all 3398
all 3399
+ 3118 104
= 3401 8
+ 51 3118
+ 3403 603
= 3404 241
imp 3402 3405
imp 662 3406
all 3407
all 3408
all 3409
spec 691 3014 704
spec 3410 3023 3411
spec 3400 1 3412
spec 3390 3004 3413
spec 3381 230 3414
mp 643 3415 710
+ 478 3022
= 3417 3003
+ 514 3042
= 3419 3051
+ 58 514
+ 51 3042
+ 3421 3422
+ 58 3051
= 3423 3424
imp 3420 3425
imp 503 3426
+ 542 3075
= 3428 8
+ 58 542
+ 51 3075
+ 3430 3431
= 3432 555
imp 3429 3433
imp 503 3434
all 3435
+ 572 3100
= 3437 8
+ 58 572
+ 51 3100
+ 3439 3440
= 3441 241
imp 3438 3442
imp 560 3443
all 3444
all 3445
+ 58 1239
+ 3447 603
= 3448 241
imp 1533 3449
imp 560 3450
all 3451
all 3452
all 3453
spec 619 478 632
spec 3454 3022 3455
spec 3446 54 3456
spec 3436 3003 3457
spec 3427 361 3458
mp 503 3459 638
+ 54 54
= 3461 3002
+ 58 54
+ 997 3463
+ 58 3002
= 3464 3465
imp 3462 3466
imp 715 3467
= 3461 8
= 3464 555
imp 3469 3470
imp 715 3471
all 3472
= 3464 241
imp 3469 3474
imp 733 3475
all 3476
all 3477
+ 997 747
= 3479 241
imp 1562 3480
imp 733 3481
all 3482
all 3483
all 3484
spec 762 54 763
spec 3485 54 3486
spec 3478 54 3487
spec 3473 3002 3488
spec 3468 378 3489
mp 715 3490 769
= 3461 0
s 502
= 3493 176
refl 3493
law 3495
subst 3494 502 54 638 3496
addS 54 1
law 3498
subst 3492 3493 3002 3497 3499
mp 3462 3491 3500
mp 3418 3460 3501
mp 3372 3416 3502
mp 3326 3370 3503
mp 3280 3324 3504
mp 3234 3278 3505
mp 3188 3232 3506
mp 3142 3186 3507
mp 3033 3140 3508
= 2939 3030
= 2989 3021
+ 470 3040
= 2940 3512
= 2907 0
+ 3512 0
= 2941 3515
imp 3514 3516
imp 3513 3517
= 2956 8
= 2914 0
= 2957 11
imp 3520 3521
imp 3519 3522
all 3523
+ 119 2914
= 3525 8
+ 3525 20
= 3527 11
imp 211 3528
imp 3526 3529
all 3530
all 3531
spec 218 2989 370
spec 3532 2939 3533
spec 3524 3021 3534
spec 3518 3030 3535
= 2940 0
+ 1037 495
+ 51 3538
+ 470 3019
+ 51 3540
+ 3539 3541
+ 3538 3540
= 3543 3020
+ 471 511
+ 223 3039
+ 3545 3546
= 3547 3040
+ 51 3545
+ 51 3546
+ 3549 3550
= 3551 3060
imp 3548 3552
imp 643 3553
+ 513 539
+ 472 3072
+ 3555 3556
= 3557 8
+ 51 3555
+ 51 3556
+ 3559 3560
= 3561 657
imp 3558 3562
imp 643 3563
all 3564
+ 541 569
+ 473 3097
+ 3566 3567
= 3568 8
+ 51 3566
+ 51 3567
+ 3570 3571
= 3572 241
imp 3569 3573
imp 662 3574
all 3575
all 3576
+ 571 598
+ 3578 104
= 3579 8
+ 51 3578
+ 3581 603
= 3582 241
imp 3580 3583
imp 662 3584
all 3585
all 3586
all 3587
spec 691 3538 704
spec 3588 3540 3589
spec 3577 1 3590
spec 3565 3020 3591
spec 3554 0 3592
mp 643 3593 710
+ 495 3019
= 3595 3019
+ 511 3039
= 3597 3039
+ 58 511
+ 51 3039
+ 3599 3600
= 3601 3145
imp 3598 3602
imp 503 3603
+ 539 3072
= 3605 8
+ 58 539
+ 51 3072
+ 3607 3608
= 3609 555
imp 3606 3610
imp 503 3611
all 3612
+ 569 3097
= 3614 8
+ 58 569
+ 51 3097
+ 3616 3617
= 3618 241
imp 3615 3619
imp 560 3620
all 3621
all 3622
+ 58 598
+ 3624 603
= 3625 241
imp 674 3626
imp 560 3627
all 3628
all 3629
all 3630
spec 619 495 632
spec 3631 3019 3632
spec 3623 54 3633
spec 3613 3019 3634
spec 3604 8 3635
mp 503 3636 638
+ 494 3018
= 3638 3018
+ 510 3038
= 3640 3038
+ 718 3191
= 3642 3191
imp 3641 3643
imp 643 3644
+ 538 3071
= 3646 8
+ 726 3200
= 3648 657
imp 3647 3649
imp 643 3650
all 3651
+ 568 3096
= 3653 8
+ 736 3209
= 3655 241
imp 3654 3656
imp 662 3657
all 3658
all 3659
spec 2042 3018 2043
spec 3660 1 3661
spec 3652 3018 3662
spec 3645 20 3663
mp 643 3664 710
+ 493 3017
= 3666 3017
+ 509 3037
= 3668 3037
+ 775 3237
= 3670 3237
imp 3669 3671
imp 643 3672
+ 537 3070
= 3674 8
+ 783 3246
= 3676 657
imp 3675 3677
imp 643 3678
all 3679
+ 567 3095
= 3681 8
+ 792 3255
= 3683 241
imp 3682 3684
imp 662 3685
all 3686
all 3687
spec 809 3017 810
spec 3688 1 3689
spec 3680 3017 3690
spec 3673 104 3691
mp 643 3692 710
+ 492 3016
= 3694 3016
+ 508 3036
= 3696 3036
+ 820 3283
= 3698 3283
imp 3697 3699
imp 643 3700
+ 536 3069
= 3702 8
+ 828 3292
= 3704 657
imp 3703 3705
imp 643 3706
all 3707
+ 566 3094
= 3709 8
+ 837 3301
= 3711 241
imp 3710 3712
imp 662 3713
all 3714
all 3715
spec 854 3016 855
spec 3716 1 3717
spec 3708 3016 3718
spec 3701 119 3719
mp 643 3720 710
+ 491 3015
= 3722 3015
+ 507 3035
= 3724 3035
+ 865 3329
= 3726 3329
imp 3725 3727
imp 643 3728
+ 535 3068
= 3730 8
+ 873 3338
= 3732 657
imp 3731 3733
imp 643 3734
all 3735
+ 565 3093
= 3737 8
+ 882 3347
= 3739 241
imp 3738 3740
imp 662 3741
all 3742
all 3743
spec 899 3015 900
spec 3744 1 3745
spec 3736 3015 3746
spec 3729 231 3747
mp 643 3748 710
+ 490 3014
= 3750 3014
+ 506 3034
= 3752 3034
+ 910 3375
= 3754 3375
imp 3753 3755
imp 643 3756
+ 534 3067
= 3758 8
+ 918 3384
= 3760 657
imp 3759 3761
imp 643 3762
all 3763
+ 564 3092
= 3765 8
+ 927 3393
= 3767 241
imp 3766 3768
imp 662 3769
all 3770
all 3771
spec 944 3014 945
spec 3772 1 3773
spec 3764 3014 3774
spec 3757 230 3775
mp 643 3776 710
+ 955 3421
= 3778 3421
imp 954 3779
imp 715 3780
+ 963 3430
= 3782 555
imp 962 3783
imp 715 3784
all 3785
+ 972 3439
= 3787 241
imp 971 3788
imp 733 3789
all 3790
all 3791
+ 982 747
= 3793 241
imp 981 3794
imp 733 3795
all 3796
all 3797
all 3798
spec 762 489 763
spec 3799 478 3800
spec 3792 54 3801
spec 3786 478 3802
spec 3781 361 3803
mp 715 3804 769
mp 952 3805 1026
mp 3751 3777 3806
mp 3723 3749 3807
mp 3695 3721 3808
mp 3667 3693 3809
mp 3639 3665 3810
mp 3596 3637 3811
mp 3544 3594 3812
= 362 3541
= 8 3539
+ 470 3545
= 20 3816
= 2939 0
+ 3816 0
= 2940 3819
imp 3818 3820
imp 3817 3821
= 2956 11
imp 3514 3823
imp 210 3824
all 3825
= 125 11
imp 211 3827
imp 2526 3828
all 3829
all 3830
spec 218 8 370
spec 3831 362 3832
spec 3826 3539 3833
spec 3822 3541 3834
= 0 3816
= 3816 0
spec 6 8 370
+ 1 3538
+ 1 3545
= 3840 5
= 3545 0
+ 8 1
add0 8
law 3844
+ 8 495
+ 20 511
= 3847 28
refl 3846
law 3849
subst 3848 495 1 1163 3850
= 3545 1167
spec 59 8 370
refl 3538
law 3854
subst 3852 1037 8 3853 3855
subst 3842 3846 3843 3851 3856
subst 3842 3843 8 3845 3857
refl 3839
law 3859
subst 3841 3538 8 3858 3860
+ 0 3545
= 3816 3862
refl 3539
law 3864
subst 3863 51 1 1753 3865
subst 3837 3839 409 3861 3866
subst 3837 409 8 3838 3867
subst 3836 3539 8 3868 3865
mp 3815 3835 3869
+ 54 361
+ 54 378
= 3872 0
+ 3000 489
+ 475 3874
+ 474 3875
+ 473 3876
+ 472 3877
+ 223 3878
+ 470 3879
+ 51 3880
+ 1193 3881
+ 1192 3880
= 3883 3540
+ 3001 505
+ 476 3885
+ 475 3886
+ 474 3887
+ 473 3888
+ 472 3889
+ 223 3890
+ 1201 3891
= 3892 3546
+ 51 3891
+ 1206 3894
= 3895 3550
imp 3893 3896
imp 643 3897
+ 3041 533
+ 477 3899
+ 476 3900
+ 475 3901
+ 474 3902
+ 473 3903
+ 472 3904
+ 1213 3905
= 3906 8
+ 51 3905
+ 1218 3908
= 3909 657
imp 3907 3910
imp 643 3911
all 3912
+ 3074 563
+ 504 3914
+ 477 3915
+ 476 3916
+ 475 3917
+ 474 3918
+ 473 3919
+ 1226 3920
= 3921 8
+ 51 3920
+ 1231 3923
= 3924 241
imp 3922 3925
imp 662 3926
all 3927
all 3928
spec 1256 3880 1257
spec 3929 1 3930
spec 3913 3540 3931
spec 3898 0 3932
mp 643 3933 710
+ 1191 3879
= 3935 3019
+ 1200 3890
= 3937 3039
+ 51 3890
+ 1267 3939
= 3940 3600
imp 3938 3941
imp 643 3942
+ 1212 3904
= 3944 8
+ 51 3904
+ 1275 3946
= 3947 657
imp 3945 3948
imp 643 3949
all 3950
+ 1225 3919
= 3952 8
+ 51 3919
+ 1284 3954
= 3955 241
imp 3953 3956
imp 662 3957
all 3958
all 3959
spec 1301 3879 1302
spec 3960 1 3961
spec 3951 3019 3962
spec 3943 8 3963
mp 643 3964 710
+ 483 3878
= 3966 3018
+ 519 3889
= 3968 3038
+ 51 3889
+ 1312 3970
= 3971 3191
imp 3969 3972
imp 643 3973
+ 547 3903
= 3975 8
+ 51 3903
+ 1320 3977
= 3978 657
imp 3976 3979
imp 643 3980
all 3981
+ 577 3918
= 3983 8
+ 51 3918
+ 1329 3985
= 3986 241
imp 3984 3987
imp 662 3988
all 3989
all 3990
spec 1918 3878 1919
spec 3991 1 3992
spec 3982 3018 3993
spec 3974 20 3994
mp 643 3995 710
+ 482 3877
= 3997 3017
+ 518 3888
= 3999 3037
+ 51 3888
+ 776 4001
= 4002 3237
imp 4000 4003
imp 643 4004
+ 546 3902
= 4006 8
+ 51 3902
+ 784 4008
= 4009 657
imp 4007 4010
imp 643 4011
all 4012
+ 576 3917
= 4014 8
+ 51 3917
+ 793 4016
= 4017 241
imp 4015 4018
imp 662 4019
all 4020
all 4021
spec 1385 3877 1386
spec 4022 1 4023
spec 4013 3017 4024
spec 4005 104 4025
mp 643 4026 710
+ 481 3876
= 4028 3016
+ 517 3887
= 4030 3036
+ 51 3887
+ 821 4032
= 4033 3283
imp 4031 4034
imp 643 4035
+ 545 3901
= 4037 8
+ 51 3901
+ 829 4039
= 4040 657
imp 4038 4041
imp 643 4042
all 4043
+ 575 3916
= 4045 8
+ 51 3916
+ 838 4047
= 4048 241
imp 4046 4049
imp 662 4050
all 4051
all 4052
spec 1424 3876 1425
spec 4053 1 4054
spec 4044 3016 4055
spec 4036 119 4056
mp 643 4057 710
+ 480 3875
= 4059 3015
+ 516 3886
= 4061 3035
+ 51 3886
+ 866 4063
= 4064 3329
imp 4062 4065
imp 643 4066
+ 544 3900
= 4068 8
+ 51 3900
+ 874 4070
= 4071 657
imp 4069 4072
imp 643 4073
all 4074
+ 574 3915
= 4076 8
+ 51 3915
+ 883 4078
= 4079 241
imp 4077 4080
imp 662 4081
all 4082
all 4083
spec 1463 3875 1464
spec 4084 1 4085
spec 4075 3015 4086
spec 4067 231 4087
mp 643 4088 710
+ 479 3874
= 4090 3014
+ 515 3885
= 4092 3034
+ 51 3885
+ 911 4094
= 4095 3375
imp 4093 4096
imp 643 4097
+ 543 3899
= 4099 8
+ 51 3899
+ 919 4101
= 4102 657
imp 4100 4103
imp 643 4104
all 4105
+ 573 3914
= 4107 8
+ 51 3914
+ 928 4109
= 4110 241
imp 4108 4111
imp 662 4112
all 4113
all 4114
spec 1502 3874 1503
spec 4115 1 4116
spec 4106 3014 4117
spec 4098 230 4118
mp 643 4119 710
+ 58 505
+ 956 4121
= 4122 3421
imp 1512 4123
imp 715 4124
+ 58 533
+ 964 4126
= 4127 555
imp 1518 4128
imp 715 4129
all 4130
+ 58 563
+ 973 4132
= 4133 241
imp 1525 4134
imp 733 4135
all 4136
all 4137
+ 1534 747
= 4139 241
imp 1533 4140
imp 733 4141
all 4142
all 4143
all 4144
spec 762 478 763
spec 4145 489 4146
spec 4138 54 4147
spec 4131 478 4148
spec 4125 361 4149
mp 715 4150 769
mp 1510 4151 1576
mp 4091 4120 4152
mp 4060 4089 4153
mp 4029 4058 4154
mp 3998 4027 4155
mp 3967 3996 4156
mp 3936 3965 4157
mp 3884 3934 4158
= 361 3881
= 378 0
= 3872 1590
imp 4161 4162
imp 1588 4163
= 381 0
+ 54 381
= 4166 11
imp 4165 4167
imp 1594 4168
all 4169
spec 1605 361 1606
spec 4170 1193 4171
spec 4164 3881 4172
mp 1586 4173 1708
+ 470 3891
= 0 4175
= 4175 0
+ 1 361
spec 6 361 370
+ 1 3880
+ 1 3891
= 4181 5
= 3891 0
+ 1 3879
+ 1 3890
= 4185 5
= 3890 0
+ 1 3878
+ 1 3889
= 4189 5
= 3889 0
+ 1 3877
+ 1 3888
= 4193 5
= 3888 0
+ 1 3876
+ 1 3887
= 4197 5
= 3887 0
+ 1 3875
+ 1 3886
= 4201 5
= 3886 0
+ 1 3874
+ 1 3885
= 4205 5
= 3885 0
+ 361 1
add0 361
law 4209
+ 361 489
+ 378 505
+ 378 0
= 4212 4213
refl 4211
law 4215
subst 4214 489 1 1097 4216
= 3885 1101
spec 59 361 370
refl 3874
law 4220
subst 4218 3000 361 4219 4221
subst 4207 4211 4208 4217 4222
subst 4207 4208 361 4210 4223
refl 4204
law 4225
subst 4206 3874 361 4224 4226
+ 0 3885
= 3886 4228
refl 3875
law 4230
subst 4229 475 1 1114 4231
subst 4203 4204 4178 4227 4232
subst 4203 4178 361 4179 4233
refl 4200
law 4235
subst 4202 3875 361 4234 4236
+ 0 3886
= 3887 4238
refl 3876
law 4240
subst 4239 474 1 1125 4241
subst 4199 4200 4178 4237 4242
subst 4199 4178 361 4179 4243
refl 4196
law 4245
subst 4198 3876 361 4244 4246
+ 0 3887
= 3888 4248
refl 3877
law 4250
subst 4249 473 1 1136 4251
subst 4195 4196 4178 4247 4252
subst 4195 4178 361 4179 4253
refl 4192
law 4255
subst 4194 3877 361 4254 4256
+ 0 3888
= 3889 4258
refl 3878
law 4260
subst 4259 472 1 1147 4261
subst 4191 4192 4178 4257 4262
subst 4191 4178 361 4179 4263
refl 4188
law 4265
subst 4190 3878 361 4264 4266
+ 0 3889
= 3890 4268
refl 3879
law 4270
subst 4269 223 1 1158 4271
subst 4187 4188 4178 4267 4272
subst 4187 4178 361 4179 4273
refl 4184
law 4275
subst 4186 3879 361 4274 4276
+ 0 3890
= 3891 4278
refl 3880
law 4280
subst 4279 470 1 1169 4281
subst 4183 4184 4178 4277 4282
subst 4183 4178 361 4179 4283
refl 4180
law 4285
subst 4182 3880 361 4284 4286
+ 0 3891
= 4175 4288
refl 3881
law 4290
subst 4289 51 1 1753 4291
subst 4177 4180 4178 4287 4292
subst 4177 4178 361 4179 4293
subst 4176 3881 361 4294 4291
mp 4160 4174 4295
subst 3873 3882 3541 4159 4296
spec 221 361 370
subst 3818 3871 3541 4297 4298
mp 3814 3870 4299
subst 3537 3542 3021 3813 4300
mp 3511 3536 4301
= 4166 0
+ 3001 1
+ 476 4304
+ 475 4305
+ 474 4306
+ 473 4307
+ 472 4308
+ 223 4309
+ 470 4310
+ 51 4311
+ 1193 4312
+ 1192 4311
= 4314 3029
+ 3041 1
+ 477 4316
+ 476 4317
+ 475 4318
+ 474 4319
+ 473 4320
+ 472 4321
+ 223 4322
+ 1201 4323
= 4324 3049
+ 51 4323
+ 1206 4326
= 4327 3061
imp 4325 4328
imp 643 4329
+ 3074 1
+ 504 4331
+ 477 4332
+ 476 4333
+ 475 4334
+ 474 4335
+ 473 4336
+ 472 4337
+ 1213 4338
= 4339 8
+ 51 4338
+ 1218 4341
= 4342 657
imp 4340 4343
imp 643 4344
all 4345
+ 3099 1
+ 532 4347
+ 504 4348
+ 477 4349
+ 476 4350
+ 475 4351
+ 474 4352
+ 473 4353
+ 1226 4354
= 4355 8
+ 51 4354
+ 1231 4357
= 4358 241
imp 4356 4359
imp 662 4360
all 4361
all 4362
spec 1256 4311 1257
spec 4363 1 4364
spec 4346 3029 4365
spec 4330 0 4366
mp 643 4367 710
+ 1191 4310
= 4369 3028
+ 1200 4322
= 4371 3048
+ 51 4322
+ 1267 4373
= 4374 3146
imp 4372 4375
imp 643 4376
+ 1212 4337
= 4378 8
+ 51 4337
+ 1275 4380
= 4381 657
imp 4379 4382
imp 643 4383
all 4384
+ 1225 4353
= 4386 8
+ 51 4353
+ 1284 4388
= 4389 241
imp 4387 4390
imp 662 4391
all 4392
all 4393
spec 1301 4310 1302
spec 4394 1 4395
spec 4385 3028 4396
spec 4377 8 4397
mp 643 4398 710
+ 483 4309
= 4400 3027
+ 519 4321
= 4402 3047
+ 51 4321
+ 1312 4404
= 4405 3192
imp 4403 4406
imp 643 4407
+ 547 4336
= 4409 8
+ 51 4336
+ 1320 4411
= 4412 657
imp 4410 4413
imp 643 4414
all 4415
+ 577 4352
= 4417 8
+ 51 4352
+ 1329 4419
= 4420 241
imp 4418 4421
imp 662 4422
all 4423
all 4424
spec 1918 4309 1919
spec 4425 1 4426
spec 4416 3027 4427
spec 4408 20 4428
mp 643 4429 710
+ 482 4308
= 4431 3026
+ 518 4320
= 4433 3046
+ 51 4320
+ 776 4435
= 4436 3238
imp 4434 4437
imp 643 4438
+ 546 4335
= 4440 8
+ 51 4335
+ 784 4442
= 4443 657
imp 4441 4444
imp 643 4445
all 4446
+ 576 4351
= 4448 8
+ 51 4351
+ 793 4450
= 4451 241
imp 4449 4452
imp 662 4453
all 4454
all 4455
spec 1385 4308 1386
spec 4456 1 4457
spec 4447 3026 4458
spec 4439 104 4459
mp 643 4460 710
+ 481 4307
= 4462 3025
+ 517 4319
= 4464 3045
+ 51 4319
+ 821 4466
= 4467 3284
imp 4465 4468
imp 643 4469
+ 545 4334
= 4471 8
+ 51 4334
+ 829 4473
= 4474 657
imp 4472 4475
imp 643 4476
all 4477
+ 575 4350
= 4479 8
+ 51 4350
+ 838 4481
= 4482 241
imp 4480 4483
imp 662 4484
all 4485
all 4486
spec 1424 4307 1425
spec 4487 1 4488
spec 4478 3025 4489
spec 4470 119 4490
mp 643 4491 710
+ 480 4306
= 4493 3024
+ 516 4318
= 4495 3044
+ 51 4318
+ 866 4497
= 4498 3330
imp 4496 4499
imp 643 4500
+ 544 4333
= 4502 8
+ 51 4333
+ 874 4504
= 4505 657
imp 4503 4506
imp 643 4507
all 4508
+ 574 4349
= 4510 8
+ 51 4349
+ 883 4512
= 4513 241
imp 4511 4514
imp 662 4515
all 4516
all 4517
spec 1463 4306 1464
spec 4518 1 4519
spec 4509 3024 4520
spec 4501 231 4521
mp 643 4522 710
+ 479 4305
= 4524 3023
+ 515 4317
= 4526 3043
+ 51 4317
+ 911 4528
= 4529 3376
imp 4527 4530
imp 643 4531
+ 543 4332
= 4533 8
+ 51 4332
+ 919 4535
= 4536 657
imp 4534 4537
imp 643 4538
all 4539
+ 573 4348
= 4541 8
+ 51 4348
+ 928 4543
= 4544 241
imp 4542 4545
imp 662 4546
all 4547
all 4548
spec 1502 4305 1503
spec 4549 1 4550
spec 4540 3023 4551
spec 4532 230 4552
mp 643 4553 710
+ 478 4304
= 4555 3022
+ 514 4316
= 4557 3042
+ 51 4316
+ 956 4559
= 4560 3422
imp 4558 4561
imp 643 4562
+ 542 4331
= 4564 8
+ 51 4331
+ 964 4566
= 4567 657
imp 4565 4568
imp 643 4569
all 4570
+ 572 4347
= 4572 8
+ 51 4347
+ 973 4574
= 4575 241
imp 4573 4576
imp 662 4577
all 4578
all 4579
spec 1541 4304 1542
spec 4580 1 4581
spec 4571 3022 4582
spec 4563 361 4583
mp 643 4584 710
+ 58 1
+ 997 4586
= 4587 3463
imp 503 4588
imp 715 4589
= 4587 555
imp 1552 4591
imp 715 4592
all 4593
= 4587 241
imp 1552 4595
imp 733 4596
all 4597
all 4598
spec 3485 1 3486
spec 4599 54 4600
spec 4594 54 4601
spec 4590 378 4602
mp 715 4603 769
mp 503 4604 638
mp 4556 4585 4605
mp 4525 4554 4606
mp 4494 4523 4607
mp 4463 4492 4608
mp 4432 4461 4609
mp 4401 4430 4610
mp 4370 4399 4611
mp 4315 4368 4612
= 378 4312
= 4166 1590
imp 4165 4615
imp 1588 4616
= 531 0
+ 54 531
= 4619 11
imp 4618 4620
imp 1594 4621
all 4622
spec 1605 378 1606
spec 4623 1193 4624
spec 4617 4312 4625
mp 1586 4626 1708
+ 470 4323
= 0 4628
= 4628 0
spec 6 378 370
+ 1 4311
+ 1 4323
= 4633 5
= 4323 0
+ 1 4310
+ 1 4322
= 4637 5
= 4322 0
+ 1 4309
+ 1 4321
= 4641 5
= 4321 0
+ 1 4308
+ 1 4320
= 4645 5
= 4320 0
+ 1 4307
+ 1 4319
= 4649 5
= 4319 0
+ 1 4306
+ 1 4318
= 4653 5
= 4318 0
+ 1 4305
+ 1 4317
= 4657 5
= 4317 0
+ 1 4304
+ 1 4316
= 4661 5
= 4316 0
+ 378 1
add0 378
law 4665
= 4316 2
spec 59 378 370
refl 4304
law 4669
subst 4667 3001 378 4668 4670
subst 4663 4664 378 4666 4671
refl 4660
law 4673
subst 4662 4304 378 4672 4674
+ 0 4316
= 4317 4676
refl 4305
law 4678
subst 4677 476 1 1103 4679
subst 4659 4660 2936 4675 4680
subst 4659 2936 378 4631 4681
refl 4656
law 4683
subst 4658 4305 378 4682 4684
+ 0 4317
= 4318 4686
refl 4306
law 4688
subst 4687 475 1 1114 4689
subst 4655 4656 2936 4685 4690
subst 4655 2936 378 4631 4691
refl 4652
law 4693
subst 4654 4306 378 4692 4694
+ 0 4318
= 4319 4696
refl 4307
law 4698
subst 4697 474 1 1125 4699
subst 4651 4652 2936 4695 4700
subst 4651 2936 378 4631 4701
refl 4648
law 4703
subst 4650 4307 378 4702 4704
+ 0 4319
= 4320 4706
refl 4308
law 4708
subst 4707 473 1 1136 4709
subst 4647 4648 2936 4705 4710
subst 4647 2936 378 4631 4711
refl 4644
law 4713
subst 4646 4308 378 4712 4714
+ 0 4320
= 4321 4716
refl 4309
law 4718
subst 4717 472 1 1147 4719
subst 4643 4644 2936 4715 4720
subst 4643 2936 378 4631 4721
refl 4640
law 4723
subst 4642 4309 378 4722 4724
+ 0 4321
= 4322 4726
refl 4310
law 4728
subst 4727 223 1 1158 4729
subst 4639 4640 2936 4725 4730
subst 4639 2936 378 4631 4731
refl 4636
law 4733
subst 4638 4310 378 4732 4734
+ 0 4322
= 4323 4736
refl 4311
law 4738
subst 4737 470 1 1169 4739
subst 4635 4636 2936 4735 4740
subst 4635 2936 378 4631 4741
refl 4632
law 4743
subst 4634 4311 378 4742 4744
+ 0 4323
= 4628 4746
refl 4312
law 4748
subst 4747 51 1 1753 4749
subst 4630 4632 2936 4745 4750
subst 4630 2936 378 4631 4751
subst 4629 4312 378 4752 4749
mp 4614 4627 4753
subst 4303 4313 3030 4613 4754
spec 221 378 370
subst 3514 3872 3030 4755 4756
mp 3510 4302 4757
subst 3013 3031 3011 3509 4758
refl 2990
law 4760
subst 3012 2990 3011 4759 4761
+ 3000 3022
+ 475 4763
+ 474 4764
+ 473 4765
+ 472 4766
+ 223 4767
+ 1037 4768
+ 51 4769
+ 4770 1193
+ 4769 1192
= 4772 3010
+ 3001 3042
+ 476 4774
+ 475 4775
+ 474 4776
+ 473 4777
+ 472 4778
+ 471 4779
+ 4780 1201
= 4781 3058
+ 51 4780
+ 4783 1206
= 4784 3063
imp 4782 4785
imp 643 4786
+ 3041 3075
+ 477 4788
+ 476 4789
+ 475 4790
+ 474 4791
+ 473 4792
+ 513 4793
+ 4794 1213
= 4795 8
+ 51 4794
+ 4797 1218
= 4798 657
imp 4796 4799
imp 643 4800
all 4801
+ 3074 3100
+ 504 4803
+ 477 4804
+ 476 4805
+ 475 4806
+ 474 4807
+ 541 4808
+ 4809 1226
= 4810 8
+ 51 4809
+ 4812 1231
= 4813 241
imp 4811 4814
imp 662 4815
all 4816
all 4817
* 54 590
+ 4819 54
+ 3099 4820
+ 532 4821
+ 504 4822
+ 477 4823
+ 476 4824
+ 475 4825
+ 571 4826
+ 4827 104
= 4828 8
+ 51 4827
+ 4830 603
= 4831 241
imp 4829 4832
imp 662 4833
all 4834
all 4835
all 4836
spec 691 4769 704
spec 4837 1192 4838
spec 4818 1 4839
spec 4802 3010 4840
spec 4787 0 4841
mp 643 4842 710
+ 4768 1191
= 4844 3009
+ 4779 1200
= 4846 3057
+ 58 4779
+ 4848 1267
= 4849 3148
imp 4847 4850
imp 503 4851
+ 4793 1212
= 4853 8
+ 58 4793
+ 4855 1275
= 4856 555
imp 4854 4857
imp 503 4858
all 4859
+ 4808 1225
= 4861 8
+ 58 4808
+ 4863 1284
= 4864 241
imp 4862 4865
imp 560 4866
all 4867
all 4868
+ 4826 104
= 4870 8
+ 58 4826
+ 4872 603
= 4873 241
imp 4871 4874
imp 560 4875
all 4876
all 4877
all 4878
spec 619 4768 632
spec 4879 1191 4880
spec 4869 54 4881
spec 4860 3009 4882
spec 4852 8 4883
mp 503 4884 638
+ 4767 483
= 4886 3008
+ 4778 519
= 4888 3056
+ 51 4778
+ 4890 1312
= 4891 3194
imp 4889 4892
imp 643 4893
+ 4792 547
= 4895 8
+ 51 4792
+ 4897 1320
= 4898 657
imp 4896 4899
imp 643 4900
all 4901
+ 4807 577
= 4903 8
+ 51 4807
+ 4905 1329
= 4906 241
imp 4904 4907
imp 662 4908
all 4909
all 4910
+ 4825 104
= 4912 8
+ 51 4825
+ 4914 603
= 4915 241
imp 4913 4916
imp 662 4917
all 4918
all 4919
all 4920
spec 691 4767 704
spec 4921 483 4922
spec 4911 1 4923
spec 4902 3008 4924
spec 4894 20 4925
mp 643 4926 710
+ 4766 482
= 4928 3007
+ 4777 518
= 4930 3055
+ 51 4777
+ 4932 776
= 4933 3240
imp 4931 4934
imp 643 4935
+ 4791 546
= 4937 8
+ 51 4791
+ 4939 784
= 4940 657
imp 4938 4941
imp 643 4942
all 4943
+ 4806 576
= 4945 8
+ 51 4806
+ 4947 793
= 4948 241
imp 4946 4949
imp 662 4950
all 4951
all 4952
+ 4824 104
= 4954 8
+ 51 4824
+ 4956 603
= 4957 241
imp 4955 4958
imp 662 4959
all 4960
all 4961
all 4962
spec 691 4766 704
spec 4963 482 4964
spec 4953 1 4965
spec 4944 3007 4966
spec 4936 104 4967
mp 643 4968 710
+ 4765 481
= 4970 3006
+ 4776 517
= 4972 3054
+ 51 4776
+ 4974 821
= 4975 3286
imp 4973 4976
imp 643 4977
+ 4790 545
= 4979 8
+ 51 4790
+ 4981 829
= 4982 657
imp 4980 4983
imp 643 4984
all 4985
+ 4805 575
= 4987 8
+ 51 4805
+ 4989 838
= 4990 241
imp 4988 4991
imp 662 4992
all 4993
all 4994
+ 4823 104
= 4996 8
+ 51 4823
+ 4998 603
= 4999 241
imp 4997 5000
imp 662 5001
all 5002
all 5003
all 5004
spec 691 4765 704
spec 5005 481 5006
spec 4995 1 5007
spec 4986 3006 5008
spec 4978 119 5009
mp 643 5010 710
+ 4764 480
= 5012 3005
+ 4775 516
= 5014 3053
+ 51 4775
+ 5016 866
= 5017 3332
imp 5015 5018
imp 643 5019
+ 4789 544
= 5021 8
+ 51 4789
+ 5023 874
= 5024 657
imp 5022 5025
imp 643 5026
all 5027
+ 4804 574
= 5029 8
+ 51 4804
+ 5031 883
= 5032 241
imp 5030 5033
imp 662 5034
all 5035
all 5036
+ 4822 104
= 5038 8
+ 51 4822
+ 5040 603
= 5041 241
imp 5039 5042
imp 662 5043
all 5044
all 5045
all 5046
spec 691 4764 704
spec 5047 480 5048
spec 5037 1 5049
spec 5028 3005 5050
spec 5020 231 5051
mp 643 5052 710
+ 4763 479
= 5054 3004
+ 4774 515
= 5056 3052
+ 51 4774
+ 5058 911
= 5059 3378
imp 5057 5060
imp 643 5061
+ 4788 543
= 5063 8
+ 51 4788
+ 5065 919
= 5066 657
imp 5064 5067
imp 643 5068
all 5069
+ 4803 573
= 5071 8
+ 51 4803
+ 5073 928
= 5074 241
imp 5072 5075
imp 662 5076
all 5077
all 5078
+ 4821 104
= 5080 8
+ 51 4821
+ 5082 603
= 5083 241
imp 5081 5084
imp 662 5085
all 5086
all 5087
all 5088
spec 691 4763 704
spec 5089 479 5090
spec 5079 1 5091
spec 5070 3004 5092
spec 5062 230 5093
mp 643 5094 710
+ 3022 478
= 5096 3003
+ 3042 514
= 5098 3051
+ 58 3042
+ 5100 956
= 5101 3424
imp 5099 5102
imp 503 5103
+ 3075 542
= 5105 8
+ 58 3075
+ 5107 964
= 5108 555
imp 5106 5109
imp 503 5110
all 5111
+ 3100 572
= 5113 8
+ 58 3100
+ 5115 973
= 5116 241
imp 5114 5117
imp 560 5118
all 5119
all 5120
+ 4820 104
= 5122 8
+ 58 4820
+ 5124 603
= 5125 241
imp 5123 5126
imp 560 5127
all 5128
all 5129
all 5130
spec 619 3022 632
spec 5131 478 5132
spec 5121 54 5133
spec 5112 3003 5134
spec 5104 361 5135
mp 503 5136 638
+ 3463 997
= 5138 3465
imp 3462 5139
imp 503 5140
= 5138 555
imp 3469 5142
imp 503 5143
all 5144
= 5138 241
imp 3469 5146
imp 560 5147
all 5148
all 5149
+ 3463 603
= 5151 241
imp 1562 5152
imp 560 5153
all 5154
all 5155
all 5156
spec 619 54 632
spec 5157 54 5158
spec 5150 54 5159
spec 5145 3002 5160
spec 5141 378 5161
mp 503 5162 638
mp 3462 5163 3500
mp 5097 5137 5164
mp 5055 5095 5165
mp 5013 5053 5166
mp 4971 5011 5167
mp 4929 4969 5168
mp 4887 4927 5169
mp 4845 4885 5170
mp 4773 4843 5171
= 2991 4770
+ 470 4780
= 2930 5174
+ 5174 0
= 2998 5176
imp 1611 5177
imp 5175 5178
= 2954 8
+ 2954 54
= 5181 11
imp 1611 5182
imp 5180 5183
all 5184
= 2976 8
+ 2976 20
= 5187 11
imp 211 5188
imp 5186 5189
all 5190
all 5191
spec 218 2991 370
spec 5192 54 5193
spec 5185 4770 5194
spec 5179 1193 5195
= 2930 0
+ 54 2937
+ 54 2929
= 5199 0
+ 3000 4304
+ 475 5201
+ 474 5202
+ 473 5203
+ 472 5204
+ 223 5205
+ 1037 5206
+ 51 5207
+ 1193 5208
+ 1192 5207
= 5210 4769
+ 3001 4316
+ 476 5212
+ 475 5213
+ 474 5214
+ 473 5215
+ 472 5216
+ 471 5217
+ 1201 5218
= 5219 4780
+ 51 5218
+ 1206 5221
= 5222 4783
imp 5220 5223
imp 643 5224
+ 3041 4331
+ 477 5226
+ 476 5227
+ 475 5228
+ 474 5229
+ 473 5230
+ 513 5231
+ 1213 5232
= 5233 8
+ 51 5232
+ 1218 5235
= 5236 657
imp 5234 5237
imp 643 5238
all 5239
+ 3074 4347
+ 504 5241
+ 477 5242
+ 476 5243
+ 475 5244
+ 474 5245
+ 541 5246
+ 1226 5247
= 5248 8
+ 51 5247
+ 1231 5250
= 5251 241
imp 5249 5252
imp 662 5253
all 5254
all 5255
spec 1256 5207 1257
spec 5256 1 5257
spec 5240 4769 5258
spec 5225 0 5259
mp 643 5260 710
+ 1191 5206
= 5262 4768
+ 1200 5217
= 5264 4779
+ 58 5217
+ 1267 5266
= 5267 4848
imp 5265 5268
imp 715 5269
+ 1212 5231
= 5271 8
+ 58 5231
+ 1275 5273
= 5274 555
imp 5272 5275
imp 715 5276
all 5277
+ 1225 5246
= 5279 8
+ 58 5246
+ 1284 5281
= 5282 241
imp 5280 5283
imp 733 5284
all 5285
all 5286
+ 1294 747
= 5288 241
imp 1293 5289
imp 733 5290
all 5291
all 5292
all 5293
spec 762 1191 763
spec 5294 5206 5295
spec 5287 54 5296
spec 5278 4768 5297
spec 5270 8 5298
mp 715 5299 769
+ 483 5205
= 5301 4767
+ 519 5216
= 5303 4778
+ 51 5216
+ 1312 5305
= 5306 4890
imp 5304 5307
imp 643 5308
+ 547 5230
= 5310 8
+ 51 5230
+ 1320 5312
= 5313 657
imp 5311 5314
imp 643 5315
all 5316
+ 577 5245
= 5318 8
+ 51 5245
+ 1329 5320
= 5321 241
imp 5319 5322
imp 662 5323
all 5324
all 5325
spec 1918 5205 1919
spec 5326 1 5327
spec 5317 4767 5328
spec 5309 20 5329
mp 643 5330 710
+ 482 5204
= 5332 4766
+ 518 5215
= 5334 4777
+ 51 5215
+ 776 5336
= 5337 4932
imp 5335 5338
imp 643 5339
+ 546 5229
= 5341 8
+ 51 5229
+ 784 5343
= 5344 657
imp 5342 5345
imp 643 5346
all 5347
+ 576 5244
= 5349 8
+ 51 5244
+ 793 5351
= 5352 241
imp 5350 5353
imp 662 5354
all 5355
all 5356
spec 1385 5204 1386
spec 5357 1 5358
spec 5348 4766 5359
spec 5340 104 5360
mp 643 5361 710
+ 481 5203
= 5363 4765
+ 517 5214
= 5365 4776
+ 51 5214
+ 821 5367
= 5368 4974
imp 5366 5369
imp 643 5370
+ 545 5228
= 5372 8
+ 51 5228
+ 829 5374
= 5375 657
imp 5373 5376
imp 643 5377
all 5378
+ 575 5243
= 5380 8
+ 51 5243
+ 838 5382
= 5383 241
imp 5381 5384
imp 662 5385
all 5386
all 5387
spec 1424 5203 1425
spec 5388 1 5389
spec 5379 4765 5390
spec 5371 119 5391
mp 643 5392 710
+ 480 5202
= 5394 4764
+ 516 5213
= 5396 4775
+ 51 5213
+ 866 5398
= 5399 5016
imp 5397 5400
imp 643 5401
+ 544 5227
= 5403 8
+ 51 5227
+ 874 5405
= 5406 657
imp 5404 5407
imp 643 5408
all 5409
+ 574 5242
= 5411 8
+ 51 5242
+ 883 5413
= 5414 241
imp 5412 5415
imp 662 5416
all 5417
all 5418
spec 1463 5202 1464
spec 5419 1 5420
spec 5410 4764 5421
spec 5402 231 5422
mp 643 5423 710
+ 479 5201
= 5425 4763
+ 515 5212
= 5427 4774
+ 51 5212
+ 911 5429
= 5430 5058
imp 5428 5431
imp 643 5432
+ 543 5226
= 5434 8
+ 51 5226
+ 919 5436
= 5437 657
imp 5435 5438
imp 643 5439
all 5440
+ 573 5241
= 5442 8
+ 51 5241
+ 928 5444
= 5445 241
imp 5443 5446
imp 662 5447
all 5448
all 5449
spec 1502 5201 1503
spec 5450 1 5451
spec 5441 4763 5452
spec 5433 230 5453
mp 643 5454 710
+ 58 4316
+ 956 5456
= 5457 5100
imp 4558 5458
imp 715 5459
+ 58 4331
+ 964 5461
= 5462 555
imp 4565 5463
imp 715 5464
all 5465
+ 58 4347
+ 973 5467
= 5468 241
imp 4573 5469
imp 733 5470
all 5471
all 5472
spec 4145 4304 4146
spec 5473 54 5474
spec 5466 3022 5475
spec 5460 361 5476
mp 715 5477 769
mp 4556 5478 4605
mp 5426 5455 5479
mp 5395 5424 5480
mp 5364 5393 5481
mp 5333 5362 5482
mp 5302 5331 5483
mp 5263 5300 5484
mp 5211 5261 5485
= 2937 5208
= 2929 0
= 5199 1590
imp 5488 5489
imp 1588 5490
= 2953 0
+ 54 2953
= 5493 11
imp 5492 5494
imp 1594 5495
all 5496
spec 1605 2937 1606
spec 5497 1193 5498
spec 5491 5208 5499
mp 1586 5500 1708
+ 1037 3879
+ 51 5502
+ 4312 5503
+ 4311 5502
= 5505 5207
+ 471 3890
+ 4323 5507
= 5508 5218
+ 51 5507
+ 4326 5510
= 5511 5221
imp 5509 5512
imp 643 5513
+ 513 3904
+ 4338 5515
= 5516 8
+ 51 5515
+ 4341 5518
= 5519 657
imp 5517 5520
imp 643 5521
all 5522
+ 541 3919
+ 4354 5524
= 5525 8
+ 51 5524
+ 4357 5527
= 5528 241
imp 5526 5529
imp 662 5530
all 5531
all 5532
+ 4819 1
+ 562 5534
+ 532 5535
+ 504 5536
+ 477 5537
+ 476 5538
+ 475 5539
+ 474 5540
+ 5541 104
= 5542 8
+ 51 5541
+ 5544 603
= 5545 241
imp 5543 5546
imp 662 5547
all 5548
all 5549
all 5550
spec 691 4311 704
spec 5551 5502 5552
spec 5533 1 5553
spec 5523 5207 5554
spec 5514 0 5555
mp 643 5556 710
+ 4310 3879
= 5558 5206
+ 4322 3890
= 5560 5217
+ 58 3890
+ 4373 5562
= 5563 5266
imp 5561 5564
imp 715 5565
+ 4337 3904
= 5567 8
+ 58 3904
+ 4380 5569
= 5570 555
imp 5568 5571
imp 715 5572
all 5573
+ 4353 3919
= 5575 8
+ 58 3919
+ 4388 5577
= 5578 241
imp 5576 5579
imp 733 5580
all 5581
all 5582
+ 5540 104
= 5584 8
+ 51 5540
+ 5586 747
= 5587 241
imp 5585 5588
imp 733 5589
all 5590
all 5591
all 5592
spec 762 4310 763
spec 5593 3879 5594
spec 5583 54 5595
spec 5574 5206 5596
spec 5566 8 5597
mp 715 5598 769
+ 4309 3878
= 5600 5205
+ 4321 3889
= 5602 5216
+ 4404 3970
= 5604 5305
imp 5603 5605
imp 643 5606
+ 4336 3903
= 5608 8
+ 4411 3977
= 5610 657
imp 5609 5611
imp 643 5612
all 5613
+ 4352 3918
= 5615 8
+ 4419 3985
= 5617 241
imp 5616 5618
imp 662 5619
all 5620
all 5621
+ 5539 104
= 5623 8
+ 51 5539
+ 5625 603
= 5626 241
imp 5624 5627
imp 662 5628
all 5629
all 5630
all 5631
spec 691 4309 704
spec 5632 3878 5633
spec 5622 1 5634
spec 5614 5205 5635
spec 5607 20 5636
mp 643 5637 710
+ 4308 3877
= 5639 5204
+ 4320 3888
= 5641 5215
+ 4435 4001
= 5643 5336
imp 5642 5644
imp 643 5645
+ 4335 3902
= 5647 8
+ 4442 4008
= 5649 657
imp 5648 5650
imp 643 5651
all 5652
+ 4351 3917
= 5654 8
+ 4450 4016
= 5656 241
imp 5655 5657
imp 662 5658
all 5659
all 5660
+ 5538 104
= 5662 8
+ 51 5538
+ 5664 603
= 5665 241
imp 5663 5666
imp 662 5667
all 5668
all 5669
all 5670
spec 691 4308 704
spec 5671 3877 5672
spec 5661 1 5673
spec 5653 5204 5674
spec 5646 104 5675
mp 643 5676 710
+ 4307 3876
= 5678 5203
+ 4319 3887
= 5680 5214
+ 4466 4032
= 5682 5367
imp 5681 5683
imp 643 5684
+ 4334 3901
= 5686 8
+ 4473 4039
= 5688 657
imp 5687 5689
imp 643 5690
all 5691
+ 4350 3916
= 5693 8
+ 4481 4047
= 5695 241
imp 5694 5696
imp 662 5697
all 5698
all 5699
+ 5537 104
= 5701 8
+ 51 5537
+ 5703 603
= 5704 241
imp 5702 5705
imp 662 5706
all 5707
all 5708
all 5709
spec 691 4307 704
spec 5710 3876 5711
spec 5700 1 5712
spec 5692 5203 5713
spec 5685 119 5714
mp 643 5715 710
+ 4306 3875
= 5717 5202
+ 4318 3886
= 5719 5213
+ 4497 4063
= 5721 5398
imp 5720 5722
imp 643 5723
+ 4333 3900
= 5725 8
+ 4504 4070
= 5727 657
imp 5726 5728
imp 643 5729
all 5730
+ 4349 3915
= 5732 8
+ 4512 4078
= 5734 241
imp 5733 5735
imp 662 5736
all 5737
all 5738
+ 5536 104
= 5740 8
+ 51 5536
+ 5742 603
= 5743 241
imp 5741 5744
imp 662 5745
all 5746
all 5747
all 5748
spec 691 4306 704
spec 5749 3875 5750
spec 5739 1 5751
spec 5731 5202 5752
spec 5724 231 5753
mp 643 5754 710
+ 4305 3874
= 5756 5201
+ 4317 3885
= 5758 5212
+ 4528 4094
= 5760 5429
imp 5759 5761
imp 643 5762
+ 4332 3899
= 5764 8
+ 4535 4101
= 5766 657
imp 5765 5767
imp 643 5768
all 5769
+ 4348 3914
= 5771 8
+ 4543 4109
= 5773 241
imp 5772 5774
imp 662 5775
all 5776
all 5777
+ 5535 104
= 5779 8
+ 51 5535
+ 5781 603
= 5782 241
imp 5780 5783
imp 662 5784
all 5785
all 5786
all 5787
spec 691 4305 704
spec 5788 3874 5789
spec 5778 1 5790
spec 5770 5201 5791
spec 5763 230 5792
mp 643 5793 710
+ 4304 489
= 5795 4304
+ 4316 505
= 5797 4316
+ 4559 4121
= 5799 5456
imp 5798 5800
imp 715 5801
+ 4331 533
= 5803 8
+ 4566 4126
= 5805 555
imp 5804 5806
imp 715 5807
all 5808
+ 4347 563
= 5810 8
+ 4574 4132
= 5812 241
imp 5811 5813
imp 733 5814
all 5815
all 5816
+ 5534 104
= 5818 8
+ 51 5534
+ 5820 747
= 5821 241
imp 5819 5822
imp 733 5823
all 5824
all 5825
all 5826
spec 762 4304 763
spec 5827 489 5828
spec 5817 54 5829
spec 5809 4304 5830
spec 5802 361 5831
mp 715 5832 769
+ 4586 996
= 5834 4586
imp 643 5835
imp 503 5836
= 5834 555
imp 2193 5838
imp 503 5839
all 5840
= 5834 241
imp 2193 5842
imp 560 5843
all 5844
all 5845
+ 4586 603
= 5847 241
imp 1012 5848
imp 560 5849
all 5850
all 5851
all 5852
spec 619 1 632
spec 5853 1 5854
spec 5846 54 5855
spec 5841 1 5856
spec 5837 378 5857
mp 503 5858 638
mp 643 5859 710
mp 5796 5833 5860
mp 5757 5794 5861
mp 5718 5755 5862
mp 5679 5716 5863
mp 5640 5677 5864
mp 5601 5638 5865
mp 5559 5599 5866
mp 5506 5557 5867
= 2892 5503
= 2936 4312
= 2928 4628
= 379 0
+ 4628 0
= 2929 5873
imp 5872 5874
imp 5871 5875
= 2951 8
= 2952 0
= 2953 11
imp 5878 5879
imp 5877 5880
all 5881
= 2973 8
+ 2973 20
= 5884 11
imp 211 5885
imp 5883 5886
all 5887
all 5888
spec 218 2936 370
spec 5889 2892 5890
spec 5882 4312 5891
spec 5876 5503 5892
= 2928 0
+ 1943 4312
+ 496 4311
= 5896 4311
+ 512 4323
= 5898 4323
+ 1949 4326
= 5900 4326
imp 5899 5901
imp 643 5902
+ 540 4338
= 5904 8
+ 1956 4341
= 5906 657
imp 5905 5907
imp 643 5908
all 5909
+ 570 4354
= 5911 8
+ 1964 4357
= 5913 241
imp 5912 5914
imp 662 5915
all 5916
all 5917
spec 2747 4311 2748
spec 5918 1 5919
spec 5910 4311 5920
spec 5903 0 5921
mp 643 5922 710
+ 495 4310
= 5924 4310
+ 511 4322
= 5926 4322
+ 646 4373
= 5928 4373
imp 5927 5929
imp 643 5930
+ 539 4337
= 5932 8
+ 654 4380
= 5934 657
imp 5933 5935
imp 643 5936
all 5937
+ 569 4353
= 5939 8
+ 665 4388
= 5941 241
imp 5940 5942
imp 662 5943
all 5944
all 5945
spec 682 4310 705
spec 5946 1 5947
spec 5938 4310 5948
spec 5931 8 5949
mp 643 5950 710
+ 494 4309
= 5952 4309
+ 510 4321
= 5954 4321
+ 718 4404
= 5956 4404
imp 5955 5957
imp 643 5958
+ 538 4336
= 5960 8
+ 726 4411
= 5962 657
imp 5961 5963
imp 643 5964
all 5965
+ 568 4352
= 5967 8
+ 736 4419
= 5969 241
imp 5968 5970
imp 662 5971
all 5972
all 5973
spec 2042 4309 2043
spec 5974 1 5975
spec 5966 4309 5976
spec 5959 20 5977
mp 643 5978 710
+ 493 4308
= 5980 4308
+ 509 4320
= 5982 4320
+ 775 4435
= 5984 4435
imp 5983 5985
imp 643 5986
+ 537 4335
= 5988 8
+ 783 4442
= 5990 657
imp 5989 5991
imp 643 5992
all 5993
+ 567 4351
= 5995 8
+ 792 4450
= 5997 241
imp 5996 5998
imp 662 5999
all 6000
all 6001
spec 809 4308 810
spec 6002 1 6003
spec 5994 4308 6004
spec 5987 104 6005
mp 643 6006 710
+ 492 4307
= 6008 4307
+ 508 4319
= 6010 4319
+ 820 4466
= 6012 4466
imp 6011 6013
imp 643 6014
+ 536 4334
= 6016 8
+ 828 4473
= 6018 657
imp 6017 6019
imp 643 6020
all 6021
+ 566 4350
= 6023 8
+ 837 4481
= 6025 241
imp 6024 6026
imp 662 6027
all 6028
all 6029
spec 854 4307 855
spec 6030 1 6031
spec 6022 4307 6032
spec 6015 119 6033
mp 643 6034 710
+ 491 4306
= 6036 4306
+ 507 4318
= 6038 4318
+ 865 4497
= 6040 4497
imp 6039 6041
imp 643 6042
+ 535 4333
= 6044 8
+ 873 4504
= 6046 657
imp 6045 6047
imp 643 6048
all 6049
+ 565 4349
= 6051 8
+ 882 4512
= 6053 241
imp 6052 6054
imp 662 6055
all 6056
all 6057
spec 899 4306 900
spec 6058 1 6059
spec 6050 4306 6060
spec 6043 231 6061
mp 643 6062 710
+ 490 4305
= 6064 4305
+ 506 4317
= 6066 4317
+ 910 4528
= 6068 4528
imp 6067 6069
imp 643 6070
+ 534 4332
= 6072 8
+ 918 4535
= 6074 657
imp 6073 6075
imp 643 6076
all 6077
+ 564 4348
= 6079 8
+ 927 4543
= 6081 241
imp 6080 6082
imp 662 6083
all 6084
all 6085
spec 944 4305 945
spec 6086 1 6087
spec 6078 4305 6088
spec 6071 230 6089
mp 643 6090 710
+ 489 4304
= 6092 4304
+ 505 4316
= 6094 4316
+ 955 4559
= 6096 4559
imp 6095 6097
imp 643 6098
+ 533 4331
= 6100 8
+ 963 4566
= 6102 657
imp 6101 6103
imp 643 6104
all 6105
+ 563 4347
= 6107 8
+ 972 4574
= 6109 241
imp 6108 6110
imp 662 6111
all 6112
all 6113
spec 989 4304 990
spec 6114 1 6115
spec 6106 4304 6116
spec 6099 361 6117
mp 643 6118 710
+ 996 4586
= 6120 4586
imp 643 6121
imp 715 6122
= 6120 555
imp 2193 6124
imp 715 6125
all 6126
= 6120 241
imp 2193 6128
imp 733 6129
all 6130
all 6131
+ 996 747
= 6133 241
imp 1012 6134
imp 733 6135
all 6136
all 6137
all 6138
spec 762 1 763
spec 6139 1 6140
spec 6132 54 6141
spec 6127 1 6142
spec 6123 378 6143
mp 715 6144 769
mp 643 6145 710
mp 6093 6119 6146
mp 6065 6091 6147
mp 6037 6063 6148
mp 6009 6035 6149
mp 5981 6007 6150
mp 5953 5979 6151
mp 5925 5951 6152
mp 5897 5923 6153
= 2928 2220
imp 4165 6155
imp 2219 6156
= 2951 11
imp 4618 6158
imp 2224 6159
all 6160
spec 2229 378 2230
spec 6161 1943 6162
spec 6157 4312 6163
mp 2217 6164 2290
mp 4614 6165 4753
subst 5894 5895 4312 6154 6166
mp 5870 5893 6167
+ 3539 3881
+ 3538 3880
= 6170 5502
+ 3545 3891
= 6172 5507
+ 3549 3894
= 6174 5510
imp 6173 6175
imp 643 6176
+ 3555 3905
= 6178 8
+ 3559 3908
= 6180 657
imp 6179 6181
imp 643 6182
all 6183
+ 3566 3920
= 6185 8
+ 3570 3923
= 6187 241
imp 6186 6188
imp 662 6189
all 6190
all 6191
spec 3588 3880 3589
spec 6192 1 6193
spec 6184 5502 6194
spec 6177 0 6195
mp 643 6196 710
+ 495 3879
= 6198 3879
+ 511 3890
= 6200 3890
+ 3599 3939
= 6202 5562
imp 6201 6203
imp 503 6204
+ 539 3904
= 6206 8
+ 3607 3946
= 6208 555
imp 6207 6209
imp 503 6210
all 6211
+ 569 3919
= 6213 8
+ 3616 3954
= 6215 241
imp 6214 6216
imp 560 6217
all 6218
all 6219
spec 3631 3879 3632
spec 6220 54 6221
spec 6212 3879 6222
spec 6205 8 6223
mp 503 6224 638
+ 494 3878
= 6226 3878
+ 510 3889
= 6228 3889
+ 718 3970
= 6230 3970
imp 6229 6231
imp 643 6232
+ 538 3903
= 6234 8
+ 726 3977
= 6236 657
imp 6235 6237
imp 643 6238
all 6239
+ 568 3918
= 6241 8
+ 736 3985
= 6243 241
imp 6242 6244
imp 662 6245
all 6246
all 6247
spec 2042 3878 2043
spec 6248 1 6249
spec 6240 3878 6250
spec 6233 20 6251
mp 643 6252 710
+ 493 3877
= 6254 3877
+ 509 3888
= 6256 3888
+ 775 4001
= 6258 4001
imp 6257 6259
imp 643 6260
+ 537 3902
= 6262 8
+ 783 4008
= 6264 657
imp 6263 6265
imp 643 6266
all 6267
+ 567 3917
= 6269 8
+ 792 4016
= 6271 241
imp 6270 6272
imp 662 6273
all 6274
all 6275
spec 809 3877 810
spec 6276 1 6277
spec 6268 3877 6278
spec 6261 104 6279
mp 643 6280 710
+ 492 3876
= 6282 3876
+ 508 3887
= 6284 3887
+ 820 4032
= 6286 4032
imp 6285 6287
imp 643 6288
+ 536 3901
= 6290 8
+ 828 4039
= 6292 657
imp 6291 6293
imp 643 6294
all 6295
+ 566 3916
= 6297 8
+ 837 4047
= 6299 241
imp 6298 6300
imp 662 6301
all 6302
all 6303
spec 854 3876 855
spec 6304 1 6305
spec 6296 3876 6306
spec 6289 119 6307
mp 643 6308 710
+ 491 3875
= 6310 3875
+ 507 3886
= 6312 3886
+ 865 4063
= 6314 4063
imp 6313 6315
imp 643 6316
+ 535 3900
= 6318 8
+ 873 4070
= 6320 657
imp 6319 6321
imp 643 6322
all 6323
+ 565 3915
= 6325 8
+ 882 4078
= 6327 241
imp 6326 6328
imp 662 6329
all 6330
all 6331
spec 899 3875 900
spec 6332 1 6333
spec 6324 3875 6334
spec 6317 231 6335
mp 643 6336 710
+ 490 3874
= 6338 3874
+ 506 3885
= 6340 3885
+ 910 4094
= 6342 4094
imp 6341 6343
imp 643 6344
+ 534 3899
= 6346 8
+ 918 4101
= 6348 657
imp 6347 6349
imp 643 6350
all 6351
+ 564 3914
= 6353 8
+ 927 4109
= 6355 241
imp 6354 6356
imp 662 6357
all 6358
all 6359
spec 944 3874 945
spec 6360 1 6361
spec 6352 3874 6362
spec 6345 230 6363
mp 643 6364 710
+ 955 4121
= 6366 4121
imp 2164 6367
imp 715 6368
+ 963 4126
= 6370 555
imp 2170 6371
imp 715 6372
all 6373
+ 972 4132
= 6375 241
imp 2177 6376
imp 733 6377
all 6378
all 6379
spec 3799 489 3800
spec 6380 54 6381
spec 6374 489 6382
spec 6369 361 6383
mp 715 6384 769
mp 2162 6385 2208
mp 6339 6365 6386
mp 6311 6337 6387
mp 6283 6309 6388
mp 6255 6281 6389
mp 6227 6253 6390
mp 6199 6225 6391
mp 6171 6197 6392
= 379 3819
imp 4161 6394
imp 3817 6395
= 2952 11
imp 4165 6397
imp 210 6398
all 6399
spec 3831 361 3832
spec 6400 3539 6401
spec 6396 3881 6402
mp 3815 6403 3869
mp 4160 6404 4295
subst 5872 6169 5503 6393 6405
mp 5869 6168 6406
subst 5488 5504 5208 5868 6407
mp 5487 5501 6408
subst 5200 5209 4770 5486 6409
spec 221 2937 370
subst 5197 5198 4770 6410 6411
mp 5173 5196 6412
mp 1586 6413 1708
subst 2999 4771 3011 5172 6414
subst 2999 3011 2990 4762 6415
mp 2996 2997 6416
intro 6417
mp 2950 2994 6418
+ 2940 0
= 6420 2928
imp 6421 86
all 6422
imp 6423 86
+ 2956 0
= 6425 2951
imp 6426 86
all 6427
imp 6428 86
+ 2951 8
= 2962 6430
imp 6431 86
all 6432
imp 6433 86
imp 2919 6434
imp 6429 6435
+ 3525 0
= 6437 2973
imp 6438 86
all 6439
imp 6440 86
+ 3527 0
+ 2973 8
= 6442 6443
imp 6444 86
all 6445
imp 6446 86
imp 100 6447
imp 6441 6448
all 6449
s 561
+ 231 6451
+ 6452 0
= 6453 104
imp 6454 86
all 6455
imp 6456 86
+ 6452 20
+ 6458 0
= 6459 127
imp 6460 86
all 6461
imp 6462 86
imp 100 6463
imp 6457 6464
all 6465
all 6466
spec 136 2989 370
spec 6467 2936 6468
spec 6450 2939 6469
spec 6436 2892 6470
+ 2939 0
= 6472 381
imp 6473 86
all 6474
imp 6475 86
= 2908 8
imp 6477 86
all 6478
imp 6479 86
= 6425 409
imp 6481 86
all 6482
imp 6483 86
imp 6480 6484
imp 2322 6485
= 126 409
imp 6487 86
all 6488
imp 6489 86
imp 100 6490
imp 2832 6491
all 6492
= 2839 104
imp 6494 86
all 6495
imp 6496 86
= 2844 127
imp 6498 86
all 6499
imp 6500 86
imp 100 6501
imp 6497 6502
all 6503
all 6504
spec 136 8 370
spec 6505 1 6506
spec 6493 362 6507
spec 6486 378 6508
imp 211 113
spec 102 8 370
spec 6510 1 6511
mp 377 6512 370
mp 2312 6509 6513
= 362 378
imp 3818 6480
spec 102 362 370
spec 6516 378 6517
= 0 381
refl 378
law 6520
subst 6519 378 362 370 6521
mp 6515 6518 6522
mp 6476 6514 6523
mp 6424 6471 6524
mp 2912 6525 370
mp 2946 6419 6526
mp 2935 2938 6527
intro 6528
mp 2913 2927 6529
mp 385 2906 6530
intro 6531
+ 104 230
= 6533 361
= 361 1
= 1 6533
imp 6535 6536
= 220 378
imp 6538 86
all 6539
imp 6540 86
* 378 0
+ 6542 1
+ 119 361
= 6543 6544
imp 6545 86
all 6546
imp 6547 86
imp 6548 86
imp 6541 6549
imp 6550 86
imp 6541 6551
imp 6552 86
imp 6537 6553
imp 6554 86
= 0 6533
imp 6535 6556
= 10 378
imp 6558 86
all 6559
imp 6560 86
+ 6542 8
= 6562 6544
imp 6563 86
all 6564
imp 6565 86
imp 6566 86
imp 6561 6567
imp 6568 86
imp 6541 6569
imp 6570 86
imp 6557 6571
imp 6572 86
= 378 1
= 8 6544
imp 6574 6575
= 220 381
imp 6577 86
all 6578
imp 6579 86
= 152 381
imp 6581 86
all 6582
imp 6583 86
* 381 0
+ 6585 20
+ 231 378
= 6586 6587
imp 6588 86
all 6589
imp 6590 86
imp 6591 86
imp 6584 6592
imp 6593 86
imp 6580 6594
imp 6595 86
imp 6576 6596
imp 6597 86
= 0 6544
imp 6574 6599
= 10 381
imp 6601 86
all 6602
imp 6603 86
+ 6585 8
= 6605 6587
imp 6606 86
all 6607
imp 6608 86
imp 6609 86
imp 6604 6610
imp 6611 86
imp 6580 6612
imp 6613 86
imp 6600 6614
imp 6615 86
imp 6616 96
imp 6598 6617
= 381 1
= 8 6587
imp 6619 6620
= 220 531
imp 6622 86
all 6623
imp 6624 86
= 152 531
imp 6626 86
all 6627
imp 6628 86
* 531 0
+ 6630 20
+ 230 381
= 6631 6632
imp 6633 86
all 6634
imp 6635 86
imp 6636 86
imp 6629 6637
imp 6638 86
imp 6625 6639
imp 6640 86
imp 6621 6641
imp 6642 86
= 0 6587
imp 6619 6644
= 10 531
imp 6646 86
all 6647
imp 6648 86
+ 6630 8
= 6650 6632
imp 6651 86
all 6652
imp 6653 86
imp 6654 86
imp 6649 6655
imp 6656 86
imp 6625 6657
imp 6658 86
imp 6645 6659
imp 6660 86
imp 6661 96
imp 6643 6662
all 6663
= 8 6632
imp 313 6665
+ 361 531
= 325 6667
imp 6668 86
all 6669
imp 6670 86
imp 6671 86
imp 323 6672
imp 6673 86
imp 319 6674
imp 6675 86
imp 6666 6676
imp 6677 86
= 0 6632
imp 313 6679
= 343 6667
imp 6681 86
all 6682
imp 6683 86
imp 6684 86
imp 342 6685
imp 6686 86
imp 319 6687
imp 6688 86
imp 6680 6689
imp 6690 86
imp 6691 96
imp 6678 6692
all 6693
all 6694
spec 359 6533 370
spec 6695 361 6696
spec 6664 0 6697
spec 6618 1 6698
mp 6573 6699 370
mp 6555 6700 370
intro 6701
+ 6544 0
= 6703 1
imp 6704 86
all 6705
imp 6706 86
= 5 6544
imp 6708 86
all 6709
imp 6710 86
imp 2308 2235
imp 94 6712
spec 197 1 370
spec 6713 6533 6714
s 6544
+ 6716 0
= 6717 1
imp 6718 86
all 6719
imp 6720 86
imp 6721 86
s 6587
+ 6723 0
= 6724 8
imp 6725 86
all 6726
imp 6727 86
imp 6728 86
= 11 6587
imp 6730 86
all 6731
imp 6732 86
imp 6729 6733
spec 208 6533 370
spec 6734 1 6735
= 220 1
imp 6737 86
all 6738
imp 6739 86
spec 164 1 370
= 220 6716
imp 6742 86
all 6743
imp 6744 86
= 220 6723
imp 6746 86
all 6747
imp 6748 86
imp 6728 255
imp 6749 6750
= 220 20
imp 6752 86
all 6753
imp 6754 86
imp 100 255
imp 6755 6756
all 6757
s 6533
spec 117 54 370
spec 6758 6759 6760
spec 6751 1 6761
+ 54 6533
= 6763 6759
spec 6743 6533 370
+ 54 6544
= 6766 0
+ 2429 479
+ 474 6768
+ 473 6769
+ 513 6770
+ 223 6771
+ 470 6772
+ 51 6773
= 0 6716
= 6716 0
+ 2429 490
+ 474 6777
+ 473 6778
+ 513 6779
+ 223 6780
+ 470 6781
+ 51 6782
+ 1193 6783
+ 1192 6782
= 6785 6773
+ 3000 506
+ 475 6787
+ 474 6788
+ 541 6789
+ 472 6790
+ 223 6791
+ 1201 6792
+ 3000 515
+ 475 6794
+ 474 6795
+ 541 6796
+ 472 6797
+ 223 6798
= 6793 6799
+ 51 6792
+ 1206 6801
+ 51 6799
= 6802 6803
imp 6800 6804
imp 643 6805
+ 3001 534
+ 476 6807
+ 475 6808
+ 571 6809
+ 473 6810
+ 472 6811
+ 1213 6812
= 6813 8
+ 51 6812
+ 1218 6815
= 6816 657
imp 6814 6817
imp 643 6818
all 6819
+ 3041 564
+ 477 6821
+ 476 6822
+ 2429 6823
+ 474 6824
+ 473 6825
+ 1226 6826
= 6827 8
+ 51 6826
+ 1231 6829
= 6830 241
imp 6828 6831
imp 662 6832
all 6833
all 6834
spec 1256 6782 1257
spec 6835 1 6836
spec 6820 6773 6837
spec 6806 0 6838
mp 643 6839 710
+ 1191 6781
= 6841 6772
+ 1200 6791
= 6843 6798
+ 51 6791
+ 1267 6845
+ 51 6798
= 6846 6847
imp 6844 6848
imp 643 6849
+ 1212 6811
= 6851 8
+ 51 6811
+ 1275 6853
= 6854 657
imp 6852 6855
imp 643 6856
all 6857
+ 1225 6825
= 6859 8
+ 51 6825
+ 1284 6861
= 6862 241
imp 6860 6863
imp 662 6864
all 6865
all 6866
spec 1301 6781 1302
spec 6867 1 6868
spec 6858 6772 6869
spec 6850 8 6870
mp 643 6871 710
+ 483 6780
= 6873 6771
+ 519 6790
= 6875 6797
+ 51 6790
+ 1312 6877
+ 51 6797
= 6878 6879
imp 6876 6880
imp 643 6881
+ 547 6810
= 6883 8
+ 51 6810
+ 1320 6885
= 6886 657
imp 6884 6887
imp 643 6888
all 6889
+ 577 6824
= 6891 8
+ 51 6824
+ 1329 6893
= 6894 241
imp 6892 6895
imp 662 6896
all 6897
all 6898
spec 1918 6780 1919
spec 6899 1 6900
spec 6890 6771 6901
spec 6882 20 6902
mp 643 6903 710
+ 482 6779
= 6905 6770
+ 518 6789
= 6907 6796
+ 58 6789
+ 776 6909
+ 58 6796
= 6910 6911
imp 6908 6912
imp 715 6913
+ 546 6809
= 6915 8
+ 58 6809
+ 784 6917
= 6918 555
imp 6916 6919
imp 715 6920
all 6921
+ 576 6823
= 6923 8
+ 58 6823
+ 793 6925
= 6926 241
imp 6924 6927
imp 733 6928
all 6929
all 6930
+ 1378 747
= 6932 241
imp 1377 6933
imp 733 6934
all 6935
all 6936
all 6937
spec 762 482 763
spec 6938 6779 6939
spec 6931 54 6940
spec 6922 6770 6941
spec 6914 104 6942
mp 715 6943 769
+ 481 6778
= 6945 6769
+ 517 6788
= 6947 6795
+ 51 6788
+ 821 6949
+ 51 6795
= 6950 6951
imp 6948 6952
imp 643 6953
+ 545 6808
= 6955 8
+ 51 6808
+ 829 6957
= 6958 657
imp 6956 6959
imp 643 6960
all 6961
+ 575 6822
= 6963 8
+ 51 6822
+ 838 6965
= 6966 241
imp 6964 6967
imp 662 6968
all 6969
all 6970
spec 1424 6778 1425
spec 6971 1 6972
spec 6962 6769 6973
spec 6954 119 6974
mp 643 6975 710
+ 480 6777
= 6977 6768
+ 516 6787
= 6979 6794
+ 51 6787
+ 866 6981
+ 51 6794
= 6982 6983
imp 6980 6984
imp 643 6985
+ 544 6807
= 6987 8
+ 51 6807
+ 874 6989
= 6990 657
imp 6988 6991
imp 643 6992
all 6993
+ 574 6821
= 6995 8
+ 51 6821
+ 883 6997
= 6998 241
imp 6996 6999
imp 662 7000
all 7001
all 7002
spec 1463 6777 1464
spec 7003 1 7004
spec 6994 6768 7005
spec 6986 231 7006
mp 643 7007 710
+ 58 506
+ 911 7009
+ 58 515
= 7010 7011
imp 1473 7012
imp 715 7013
+ 58 534
+ 919 7015
= 7016 555
imp 1479 7017
imp 715 7018
all 7019
+ 58 564
+ 928 7021
= 7022 241
imp 1486 7023
imp 733 7024
all 7025
all 7026
+ 1495 747
= 7028 241
imp 1494 7029
imp 733 7030
all 7031
all 7032
all 7033
spec 762 479 763
spec 7034 490 7035
spec 7027 54 7036
spec 7020 479 7037
spec 7014 230 7038
mp 715 7039 769
mp 1471 7040 1577
mp 6978 7008 7041
mp 6946 6976 7042
mp 6906 6944 7043
mp 6874 6904 7044
mp 6842 6872 7045
mp 6786 6840 7046
= 6533 6783
= 6544 0
= 6766 1590
imp 7049 7050
imp 1588 7051
= 6587 0
+ 54 6587
= 7054 11
imp 7053 7055
imp 1594 7056
all 7057
spec 1605 6533 1606
spec 7058 1193 7059
spec 7052 6783 7060
mp 1586 7061 1708
+ 513 493
+ 223 7063
+ 470 7064
+ 51 7065
+ 472 6779
+ 223 7067
+ 470 7068
+ 51 7069
+ 7066 7070
+ 7065 7069
= 7072 6782
+ 541 509
+ 472 7074
+ 223 7075
+ 473 6789
+ 472 7077
+ 223 7078
+ 7076 7079
= 7080 6792
+ 51 7076
+ 51 7079
+ 7082 7083
= 7084 6801
imp 7081 7085
imp 643 7086
+ 571 537
+ 473 7088
+ 472 7089
+ 474 6809
+ 473 7091
+ 472 7092
+ 7090 7093
= 7094 8
+ 51 7090
+ 51 7093
+ 7096 7097
= 7098 657
imp 7095 7099
imp 643 7100
all 7101
+ 2429 567
+ 474 7103
+ 473 7104
+ 475 6823
+ 474 7106
+ 473 7107
+ 7105 7108
= 7109 8
+ 51 7105
+ 51 7108
+ 7111 7112
= 7113 241
imp 7110 7114
imp 662 7115
all 7116
all 7117
+ 3000 596
+ 475 7119
+ 474 7120
+ 7121 104
= 7122 8
+ 51 7121
+ 7124 603
= 7125 241
imp 7123 7126
imp 662 7127
all 7128
all 7129
all 7130
spec 691 7065 704
spec 7131 7069 7132
spec 7118 1 7133
spec 7102 6782 7134
spec 7087 0 7135
mp 643 7136 710
+ 7064 7068
= 7138 6781
+ 7075 7078
= 7140 6791
+ 51 7075
+ 51 7078
+ 7142 7143
= 7144 6845
imp 7141 7145
imp 643 7146
+ 7089 7092
= 7148 8
+ 51 7089
+ 51 7092
+ 7150 7151
= 7152 657
imp 7149 7153
imp 643 7154
all 7155
+ 7104 7107
= 7157 8
+ 51 7104
+ 51 7107
+ 7159 7160
= 7161 241
imp 7158 7162
imp 662 7163
all 7164
all 7165
+ 7120 104
= 7167 8
+ 51 7120
+ 7169 603
= 7170 241
imp 7168 7171
imp 662 7172
all 7173
all 7174
all 7175
spec 691 7064 704
spec 7176 7068 7177
spec 7166 1 7178
spec 7156 6781 7179
spec 7147 8 7180
mp 643 7181 710
+ 7063 7067
= 7183 6780
+ 7074 7077
= 7185 6790
+ 51 7074
+ 51 7077
+ 7187 7188
= 7189 6877
imp 7186 7190
imp 643 7191
+ 7088 7091
= 7193 8
+ 51 7088
+ 51 7091
+ 7195 7196
= 7197 657
imp 7194 7198
imp 643 7199
all 7200
+ 7103 7106
= 7202 8
+ 51 7103
+ 51 7106
+ 7204 7205
= 7206 241
imp 7203 7207
imp 662 7208
all 7209
all 7210
+ 7119 104
= 7212 8
+ 51 7119
+ 7214 603
= 7215 241
imp 7213 7216
imp 662 7217
all 7218
all 7219
all 7220
spec 691 7063 704
spec 7221 7067 7222
spec 7211 1 7223
spec 7201 6780 7224
spec 7192 20 7225
mp 643 7226 710
+ 493 6779
= 7228 6779
+ 509 6789
= 7230 6789
+ 58 509
+ 51 6789
+ 7232 7233
= 7234 6909
imp 7231 7235
imp 503 7236
+ 537 6809
= 7238 8
+ 58 537
+ 51 6809
+ 7240 7241
= 7242 555
imp 7239 7243
imp 503 7244
all 7245
+ 567 6823
= 7247 8
+ 58 567
+ 51 6823
+ 7249 7250
= 7251 241
imp 7248 7252
imp 560 7253
all 7254
all 7255
+ 58 596
+ 7257 603
= 7258 241
imp 801 7259
imp 560 7260
all 7261
all 7262
all 7263
spec 619 493 632
spec 7264 6779 7265
spec 7256 54 7266
spec 7246 6779 7267
spec 7237 104 7268
mp 503 7269 638
+ 492 6778
= 7271 6778
+ 508 6788
= 7273 6788
+ 820 6949
= 7275 6949
imp 7274 7276
imp 643 7277
+ 536 6808
= 7279 8
+ 828 6957
= 7281 657
imp 7280 7282
imp 643 7283
all 7284
+ 566 6822
= 7286 8
+ 837 6965
= 7288 241
imp 7287 7289
imp 662 7290
all 7291
all 7292
spec 854 6778 855
spec 7293 1 7294
spec 7285 6778 7295
spec 7278 119 7296
mp 643 7297 710
+ 491 6777
= 7299 6777
+ 507 6787
= 7301 6787
+ 865 6981
= 7303 6981
imp 7302 7304
imp 643 7305
+ 535 6807
= 7307 8
+ 873 6989
= 7309 657
imp 7308 7310
imp 643 7311
all 7312
+ 565 6821
= 7314 8
+ 882 6997
= 7316 241
imp 7315 7317
imp 662 7318
all 7319
all 7320
spec 899 6777 900
spec 7321 1 7322
spec 7313 6777 7323
spec 7306 231 7324
mp 643 7325 710
+ 910 7009
= 7327 7009
imp 2136 7328
imp 715 7329
+ 918 7015
= 7331 555
imp 2142 7332
imp 715 7333
all 7334
+ 927 7021
= 7336 241
imp 2149 7337
imp 733 7338
all 7339
all 7340
+ 937 747
= 7342 241
imp 936 7343
imp 733 7344
all 7345
all 7346
all 7347
spec 762 490 763
spec 7348 490 7349
spec 7341 54 7350
spec 7335 490 7351
spec 7330 230 7352
mp 715 7353 769
mp 2134 7354 2209
mp 7300 7326 7355
mp 7272 7298 7356
mp 7229 7270 7357
mp 7184 7227 7358
mp 7139 7182 7359
mp 7073 7137 7360
= 230 7070
= 104 7066
+ 470 7076
= 119 7364
= 361 0
+ 7364 0
= 6544 7367
imp 7366 7368
imp 7365 7369
= 6587 11
imp 4161 7371
imp 2532 7372
all 7373
= 230 8
= 2856 11
imp 211 7376
imp 7375 7377
all 7378
all 7379
spec 218 104 370
spec 7380 230 7381
spec 7374 7066 7382
spec 7370 7070 7383
= 0 7364
= 7364 0
spec 6 104 370
+ 1 7065
+ 1 7076
= 7389 5
= 7076 0
+ 1 7064
+ 1 7075
= 7393 5
= 7075 0
+ 1 7063
+ 1 7074
= 7397 5
= 7074 0
+ 104 1
add0 104
law 7401
+ 104 493
+ 119 509
= 7404 120
refl 7403
law 7406
subst 7405 493 1 1141 7407
= 7074 1145
spec 59 104 370
refl 7063
law 7411
subst 7409 513 104 7410 7412
subst 7399 7403 7400 7408 7413
subst 7399 7400 104 7402 7414
refl 7396
law 7416
subst 7398 7063 104 7415 7417
+ 0 7074
= 7075 7419
refl 7064
law 7421
subst 7420 223 1 1158 7422
subst 7395 7396 446 7418 7423
subst 7395 446 104 7387 7424
refl 7392
law 7426
subst 7394 7064 104 7425 7427
+ 0 7075
= 7076 7429
refl 7065
law 7431
subst 7430 470 1 1169 7432
subst 7391 7392 446 7428 7433
subst 7391 446 104 7387 7434
refl 7388
law 7436
subst 7390 7065 104 7435 7437
+ 0 7076
= 7364 7439
refl 7066
law 7441
subst 7440 51 1 1753 7442
subst 7386 7388 446 7438 7443
subst 7386 446 104 7387 7444
subst 7385 7066 104 7445 7442
mp 7363 7384 7446
+ 470 7079
= 0 7448
= 7448 0
+ 1 230
spec 6 230 370
+ 1 7069
+ 1 7079
= 7454 5
= 7079 0
+ 1 7068
+ 1 7078
= 7458 5
= 7078 0
+ 1 7067
+ 1 7077
= 7462 5
= 7077 0
+ 1 6779
+ 1 6789
= 7466 5
= 6789 0
+ 1 6778
+ 1 6788
= 7470 5
= 6788 0
+ 1 6777
+ 1 6787
= 7474 5
= 6787 0
+ 230 1
add0 230
law 7478
+ 230 490
+ 361 506
+ 361 0
= 7481 7482
refl 7480
law 7484
subst 7483 490 1 1108 7485
= 6787 1112
spec 59 230 370
refl 6777
law 7489
subst 7487 2429 230 7488 7490
subst 7476 7480 7477 7486 7491
subst 7476 7477 230 7479 7492
refl 7473
law 7494
subst 7475 6777 230 7493 7495
+ 0 6787
= 6788 7497
refl 6778
law 7499
subst 7498 474 1 1125 7500
subst 7472 7473 7451 7496 7501
subst 7472 7451 230 7452 7502
refl 7469
law 7504
subst 7471 6778 230 7503 7505
+ 0 6788
= 6789 7507
refl 6779
law 7509
subst 7508 473 1 1136 7510
subst 7468 7469 7451 7506 7511
subst 7468 7451 230 7452 7512
refl 7465
law 7514
subst 7467 6779 230 7513 7515
+ 0 6789
= 7077 7517
refl 7067
law 7519
subst 7518 472 1 1147 7520
subst 7464 7465 7451 7516 7521
subst 7464 7451 230 7452 7522
refl 7461
law 7524
subst 7463 7067 230 7523 7525
+ 0 7077
= 7078 7527
refl 7068
law 7529
subst 7528 223 1 1158 7530
subst 7460 7461 7451 7526 7531
subst 7460 7451 230 7452 7532
refl 7457
law 7534
subst 7459 7068 230 7533 7535
+ 0 7078
= 7079 7537
refl 7069
law 7539
subst 7538 470 1 1169 7540
subst 7456 7457 7451 7536 7541
subst 7456 7451 230 7452 7542
refl 7453
law 7544
subst 7455 7069 230 7543 7545
+ 0 7079
= 7448 7547
refl 7070
law 7549
subst 7548 51 1 1753 7550
subst 7450 7453 7451 7546 7551
subst 7450 7451 230 7452 7552
subst 7449 7070 230 7553 7550
mp 7362 7447 7554
subst 7049 7071 6783 7361 7555
mp 7048 7062 7556
subst 6767 6784 6774 7047 7557
spec 221 6533 370
subst 6776 6763 6774 7558 7559
refl 6759
law 7561
subst 6775 6759 6774 7560 7562
= 502 0
+ 1193 1943
+ 1206 1949
= 7566 1206
imp 1836 7567
imp 643 7568
+ 1218 1956
= 7570 657
imp 1842 7571
imp 643 7572
all 7573
+ 1231 1964
= 7575 241
imp 1849 7576
imp 662 7577
all 7578
all 7579
spec 1256 496 1257
spec 7580 1 7581
spec 7574 1192 7582
spec 7569 0 7583
mp 643 7584 710
mp 1834 7585 1926
= 502 1590
imp 2235 7587
imp 1588 7588
= 502 11
imp 2235 7590
imp 1594 7591
all 7592
spec 1605 1 1606
spec 7593 1193 7594
spec 7589 1943 7595
mp 1586 7596 1708
mp 2217 7597 2290
subst 7564 7565 1193 7586 7598
spec 221 1 370
subst 1611 502 1193 7599 7600
mp 1586 7061 7601
mp 7048 7602 7556
subst 6767 6784 6774 7047 7603
subst 6767 6774 6759 7563 7604
mp 6764 6765 7605
intro 7606
mp 6745 6762 7607
mp 6721 7608 370
mp 6740 6741 7609
intro 7610
mp 6722 6736 7611
mp 6711 6715 7612
= 220 6544
imp 7614 86
all 7615
imp 7616 86
imp 7617 86
imp 255 86
imp 7619 2308
spec 208 1 370
spec 7620 6533 7621
+ 4664 6544
s 7623
+ 7624 0
= 7625 7623
imp 7626 86
all 7627
imp 7628 86
+ 4208 6533
spec 164 7630 370
+ 6544 378
+ 7632 54
+ 7633 0
= 7634 7623
imp 7635 86
all 7636
imp 7637 86
= 7625 7633
imp 7639 86
all 7640
imp 7641 86
+ 381 1
+ 7643 6587
s 7644
+ 7645 0
+ 6587 381
+ 7647 54
= 7646 7648
imp 7649 86
all 7650
imp 7651 86
+ 7648 0
= 7653 8
imp 7654 86
all 7655
imp 7656 86
= 7646 8
imp 7658 86
all 7659
imp 7660 86
imp 7657 7661
imp 7652 7662
+ 531 1
+ 7664 6632
s 7665
+ 7666 0
= 7667 20
imp 7668 86
all 7669
imp 7670 86
= 7667 8
imp 7672 86
all 7673
imp 7674 86
imp 100 7675
imp 7671 7676
all 7677
+ 6533 361
+ 7679 54
s 7630
spec 117 7681 370
spec 7678 7680 7682
spec 7663 7630 7683
+ 7681 1
= 7685 7680
spec 7640 1 370
+ 7624 1
= 7688 0
+ 2429 3014
+ 474 7690
+ 473 7691
+ 513 7692
+ 223 7693
+ 470 7694
+ 51 7695
= 0 7633
= 7633 0
+ 2429 3874
+ 474 7699
+ 473 7700
+ 513 7701
+ 223 7702
+ 470 7703
+ 51 7704
+ 7705 1193
+ 7704 1192
= 7707 7695
+ 3000 3885
+ 475 7709
+ 474 7710
+ 541 7711
+ 472 7712
+ 223 7713
+ 7714 1201
+ 3000 3034
+ 475 7716
+ 474 7717
+ 541 7718
+ 472 7719
+ 223 7720
= 7715 7721
+ 51 7714
+ 7723 1206
+ 51 7721
= 7724 7725
imp 7722 7726
imp 643 7727
+ 3001 3899
+ 476 7729
+ 475 7730
+ 571 7731
+ 473 7732
+ 472 7733
+ 7734 1213
= 7735 8
+ 51 7734
+ 7737 1218
= 7738 657
imp 7736 7739
imp 643 7740
all 7741
+ 3041 3914
+ 477 7743
+ 476 7744
+ 2429 7745
+ 474 7746
+ 473 7747
+ 7748 1226
= 7749 8
+ 51 7748
+ 7751 1231
= 7752 241
imp 7750 7753
imp 662 7754
all 7755
all 7756
+ 3099 592
+ 3074 7758
+ 504 7759
+ 477 7760
+ 3000 7761
+ 475 7762
+ 474 7763
+ 7764 104
= 7765 8
+ 51 7764
+ 7767 603
= 7768 241
imp 7766 7769
imp 662 7770
all 7771
all 7772
all 7773
spec 691 7704 704
spec 7774 1192 7775
spec 7757 1 7776
spec 7742 7695 7777
spec 7728 0 7778
mp 643 7779 710
+ 7703 1191
= 7781 7694
+ 7713 1200
= 7783 7720
+ 51 7713
+ 7785 1267
+ 51 7720
= 7786 7787
imp 7784 7788
imp 643 7789
+ 7733 1212
= 7791 8
+ 51 7733
+ 7793 1275
= 7794 657
imp 7792 7795
imp 643 7796
all 7797
+ 7747 1225
= 7799 8
+ 51 7747
+ 7801 1284
= 7802 241
imp 7800 7803
imp 662 7804
all 7805
all 7806
+ 7763 104
= 7808 8
+ 51 7763
+ 7810 603
= 7811 241
imp 7809 7812
imp 662 7813
all 7814
all 7815
all 7816
spec 691 7703 704
spec 7817 1191 7818
spec 7807 1 7819
spec 7798 7694 7820
spec 7790 8 7821
mp 643 7822 710
+ 7702 483
= 7824 7693
+ 7712 519
= 7826 7719
+ 51 7712
+ 7828 1312
+ 51 7719
= 7829 7830
imp 7827 7831
imp 643 7832
+ 7732 547
= 7834 8
+ 51 7732
+ 7836 1320
= 7837 657
imp 7835 7838
imp 643 7839
all 7840
+ 7746 577
= 7842 8
+ 51 7746
+ 7844 1329
= 7845 241
imp 7843 7846
imp 662 7847
all 7848
all 7849
+ 7762 104
= 7851 8
+ 51 7762
+ 7853 603
= 7854 241
imp 7852 7855
imp 662 7856
all 7857
all 7858
all 7859
spec 691 7702 704
spec 7860 483 7861
spec 7850 1 7862
spec 7841 7693 7863
spec 7833 20 7864
mp 643 7865 710
+ 7701 482
= 7867 7692
+ 7711 518
= 7869 7718
+ 58 7711
+ 7871 776
+ 58 7718
= 7872 7873
imp 7870 7874
imp 503 7875
+ 7731 546
= 7877 8
+ 58 7731
+ 7879 784
= 7880 555
imp 7878 7881
imp 503 7882
all 7883
+ 7745 576
= 7885 8
+ 58 7745
+ 7887 793
= 7888 241
imp 7886 7889
imp 560 7890
all 7891
all 7892
+ 7761 104
= 7894 8
+ 58 7761
+ 7896 603
= 7897 241
imp 7895 7898
imp 560 7899
all 7900
all 7901
all 7902
spec 619 7701 632
spec 7903 482 7904
spec 7893 54 7905
spec 7884 7692 7906
spec 7876 104 7907
mp 503 7908 638
+ 7700 481
= 7910 7691
+ 7710 517
= 7912 7717
+ 51 7710
+ 7914 821
+ 51 7717
= 7915 7916
imp 7913 7917
imp 643 7918
+ 7730 545
= 7920 8
+ 51 7730
+ 7922 829
= 7923 657
imp 7921 7924
imp 643 7925
all 7926
+ 7744 575
= 7928 8
+ 51 7744
+ 7930 838
= 7931 241
imp 7929 7932
imp 662 7933
all 7934
all 7935
+ 7760 104
= 7937 8
+ 51 7760
+ 7939 603
= 7940 241
imp 7938 7941
imp 662 7942
all 7943
all 7944
all 7945
spec 691 7700 704
spec 7946 481 7947
spec 7936 1 7948
spec 7927 7691 7949
spec 7919 119 7950
mp 643 7951 710
+ 7699 480
= 7953 7690
+ 7709 516
= 7955 7716
+ 51 7709
+ 7957 866
+ 51 7716
= 7958 7959
imp 7956 7960
imp 643 7961
+ 7729 544
= 7963 8
+ 51 7729
+ 7965 874
= 7966 657
imp 7964 7967
imp 643 7968
all 7969
+ 7743 574
= 7971 8
+ 51 7743
+ 7973 883
= 7974 241
imp 7972 7975
imp 662 7976
all 7977
all 7978
+ 7759 104
= 7980 8
+ 51 7759
+ 7982 603
= 7983 241
imp 7981 7984
imp 662 7985
all 7986
all 7987
all 7988
spec 691 7699 704
spec 7989 480 7990
spec 7979 1 7991
spec 7970 7690 7992
spec 7962 231 7993
mp 643 7994 710
+ 3874 479
= 7996 3014
+ 3885 515
= 7998 3034
+ 58 3885
+ 8000 911
+ 58 3034
= 8001 8002
imp 7999 8003
imp 503 8004
+ 3899 543
= 8006 8
+ 58 3899
+ 8008 919
= 8009 555
imp 8007 8010
imp 503 8011
all 8012
+ 3914 573
= 8014 8
+ 58 3914
+ 8016 928
= 8017 241
imp 8015 8018
imp 560 8019
all 8020
all 8021
+ 7758 104
= 8023 8
+ 58 7758
+ 8025 603
= 8026 241
imp 8024 8027
imp 560 8028
all 8029
all 8030
all 8031
spec 619 3874 632
spec 8032 479 8033
spec 8022 54 8034
spec 8013 3014 8035
spec 8005 230 8036
mp 503 8037 638
+ 4121 956
= 8039 3421
imp 954 8040
imp 503 8041
+ 4126 964
= 8043 555
imp 962 8044
imp 503 8045
all 8046
+ 4132 973
= 8048 241
imp 971 8049
imp 560 8050
all 8051
all 8052
+ 58 592
+ 8054 603
= 8055 241
imp 981 8056
imp 560 8057
all 8058
all 8059
all 8060
spec 619 489 632
spec 8061 478 8062
spec 8053 54 8063
spec 8047 478 8064
spec 8042 361 8065
mp 503 8066 638
mp 952 8067 1026
mp 7997 8038 8068
mp 7954 7995 8069
mp 7911 7952 8070
mp 7868 7909 8071
mp 7825 7866 8072
mp 7782 7823 8073
mp 7708 7780 8074
= 7679 7705
+ 470 7714
= 7632 8077
+ 8077 0
= 7633 8079
imp 1611 8080
imp 8078 8081
= 7647 8
= 7648 11
imp 1611 8084
imp 8083 8085
all 8086
+ 6632 531
= 8088 8
+ 8088 20
= 8090 11
imp 211 8091
imp 8089 8092
all 8093
all 8094
spec 218 7679 370
spec 8095 54 8096
spec 8087 7705 8097
spec 8082 1193 8098
= 7632 0
+ 6783 3881
+ 6782 3880
= 8102 7704
+ 6792 3891
= 8104 7714
+ 6801 3894
= 8106 7723
imp 8105 8107
imp 643 8108
+ 6812 3905
= 8110 8
+ 6815 3908
= 8112 657
imp 8111 8113
imp 643 8114
all 8115
+ 6826 3920
= 8117 8
+ 6829 3923
= 8119 241
imp 8118 8120
imp 662 8121
all 8122
all 8123
+ 3074 593
+ 504 8125
+ 477 8126
+ 3000 8127
+ 475 8128
+ 474 8129
+ 8130 104
= 8131 8
+ 51 8130
+ 8133 603
= 8134 241
imp 8132 8135
imp 662 8136
all 8137
all 8138
all 8139
spec 691 6782 704
spec 8140 3880 8141
spec 8124 1 8142
spec 8116 7704 8143
spec 8109 0 8144
mp 643 8145 710
+ 6781 3879
= 8147 7703
+ 6791 3890
= 8149 7713
+ 6845 3939
= 8151 7785
imp 8150 8152
imp 643 8153
+ 6811 3904
= 8155 8
+ 6853 3946
= 8157 657
imp 8156 8158
imp 643 8159
all 8160
+ 6825 3919
= 8162 8
+ 6861 3954
= 8164 241
imp 8163 8165
imp 662 8166
all 8167
all 8168
+ 8129 104
= 8170 8
+ 51 8129
+ 8172 603
= 8173 241
imp 8171 8174
imp 662 8175
all 8176
all 8177
all 8178
spec 691 6781 704
spec 8179 3879 8180
spec 8169 1 8181
spec 8161 7703 8182
spec 8154 8 8183
mp 643 8184 710
+ 6780 3878
= 8186 7702
+ 6790 3889
= 8188 7712
+ 6877 3970
= 8190 7828
imp 8189 8191
imp 643 8192
+ 6810 3903
= 8194 8
+ 6885 3977
= 8196 657
imp 8195 8197
imp 643 8198
all 8199
+ 6824 3918
= 8201 8
+ 6893 3985
= 8203 241
imp 8202 8204
imp 662 8205
all 8206
all 8207
+ 8128 104
= 8209 8
+ 51 8128
+ 8211 603
= 8212 241
imp 8210 8213
imp 662 8214
all 8215
all 8216
all 8217
spec 691 6780 704
spec 8218 3878 8219
spec 8208 1 8220
spec 8200 7702 8221
spec 8193 20 8222
mp 643 8223 710
+ 6779 3877
= 8225 7701
+ 6789 3888
= 8227 7711
+ 6909 4001
= 8229 7871
imp 8228 8230
imp 503 8231
+ 6809 3902
= 8233 8
+ 6917 4008
= 8235 555
imp 8234 8236
imp 503 8237
all 8238
+ 6823 3917
= 8240 8
+ 6925 4016
= 8242 241
imp 8241 8243
imp 560 8244
all 8245
all 8246
+ 8127 104
= 8248 8
+ 58 8127
+ 8250 603
= 8251 241
imp 8249 8252
imp 560 8253
all 8254
all 8255
all 8256
spec 619 6779 632
spec 8257 3877 8258
spec 8247 54 8259
spec 8239 7701 8260
spec 8232 104 8261
mp 503 8262 638
+ 6778 3876
= 8264 7700
+ 6788 3887
= 8266 7710
+ 6949 4032
= 8268 7914
imp 8267 8269
imp 643 8270
+ 6808 3901
= 8272 8
+ 6957 4039
= 8274 657
imp 8273 8275
imp 643 8276
all 8277
+ 6822 3916
= 8279 8
+ 6965 4047
= 8281 241
imp 8280 8282
imp 662 8283
all 8284
all 8285
+ 8126 104
= 8287 8
+ 51 8126
+ 8289 603
= 8290 241
imp 8288 8291
imp 662 8292
all 8293
all 8294
all 8295
spec 691 6778 704
spec 8296 3876 8297
spec 8286 1 8298
spec 8278 7700 8299
spec 8271 119 8300
mp 643 8301 710
+ 6777 3875
= 8303 7699
+ 6787 3886
= 8305 7709
+ 6981 4063
= 8307 7957
imp 8306 8308
imp 643 8309
+ 6807 3900
= 8311 8
+ 6989 4070
= 8313 657
imp 8312 8314
imp 643 8315
all 8316
+ 6821 3915
= 8318 8
+ 6997 4078
= 8320 241
imp 8319 8321
imp 662 8322
all 8323
all 8324
+ 8125 104
= 8326 8
+ 51 8125
+ 8328 603
= 8329 241
imp 8327 8330
imp 662 8331
all 8332
all 8333
all 8334
spec 691 6777 704
spec 8335 3875 8336
spec 8325 1 8337
spec 8317 7699 8338
spec 8310 231 8339
mp 643 8340 710
+ 7009 4094
= 8342 8000
imp 6341 8343
imp 503 8344
+ 7015 4101
= 8346 555
imp 6347 8347
imp 503 8348
all 8349
+ 7021 4109
= 8351 241
imp 6354 8352
imp 560 8353
all 8354
all 8355
+ 58 593
+ 8357 603
= 8358 241
imp 936 8359
imp 560 8360
all 8361
all 8362
all 8363
spec 619 490 632
spec 8364 3874 8365
spec 8356 54 8366
spec 8350 3874 8367
spec 8345 230 8368
mp 503 8369 638
mp 6339 8370 6386
mp 8304 8341 8371
mp 8265 8302 8372
mp 8226 8263 8373
mp 8187 8224 8374
mp 8148 8185 8375
mp 8103 8146 8376
+ 470 6792
= 6544 8378
+ 8378 0
= 7632 8380
imp 4161 8381
imp 8379 8382
= 6587 8
= 7647 11
imp 4165 8385
imp 8384 8386
all 8387
= 6632 8
+ 6632 20
= 8390 11
imp 211 8391
imp 8389 8392
all 8393
all 8394
spec 218 6533 370
spec 8395 361 8396
spec 8388 6783 8397
spec 8383 3881 8398
mp 7048 8399 7556
mp 4160 8400 4295
subst 8100 8101 7705 8377 8401
mp 8076 8099 8402
mp 1586 8403 7601
subst 7698 7706 7696 8075 8404
refl 7680
law 8406
subst 7697 7680 7696 8405 8407
+ 7696 1943
+ 7695 496
= 8410 7695
+ 7721 512
= 8412 7721
+ 7725 1949
= 8414 7725
imp 8413 8415
imp 643 8416
+ 3001 3067
+ 476 8418
+ 475 8419
+ 571 8420
+ 473 8421
+ 472 8422
+ 8423 540
= 8424 8
+ 51 8423
+ 8426 1956
= 8427 657
imp 8425 8428
imp 643 8429
all 8430
+ 3041 3092
+ 477 8432
+ 476 8433
+ 2429 8434
+ 474 8435
+ 473 8436
+ 8437 570
= 8438 8
+ 51 8437
+ 8440 1964
= 8441 241
imp 8439 8442
imp 662 8443
all 8444
all 8445
+ 3074 3118
+ 504 8447
+ 477 8448
+ 3000 8449
+ 475 8450
+ 474 8451
+ 8452 104
= 8453 8
+ 51 8452
+ 8455 603
= 8456 241
imp 8454 8457
imp 662 8458
all 8459
all 8460
all 8461
spec 691 7695 704
spec 8462 496 8463
spec 8446 1 8464
spec 8431 7695 8465
spec 8417 0 8466
mp 643 8467 710
+ 7694 495
= 8469 7694
+ 7720 511
= 8471 7720
+ 7787 646
= 8473 7787
imp 8472 8474
imp 643 8475
+ 8422 539
= 8477 8
+ 51 8422
+ 8479 654
= 8480 657
imp 8478 8481
imp 643 8482
all 8483
+ 8436 569
= 8485 8
+ 51 8436
+ 8487 665
= 8488 241
imp 8486 8489
imp 662 8490
all 8491
all 8492
+ 8451 104
= 8494 8
+ 51 8451
+ 8496 603
= 8497 241
imp 8495 8498
imp 662 8499
all 8500
all 8501
all 8502
spec 691 7694 704
spec 8503 495 8504
spec 8493 1 8505
spec 8484 7694 8506
spec 8476 8 8507
mp 643 8508 710
+ 7693 494
= 8510 7693
+ 7719 510
= 8512 7719
+ 7830 718
= 8514 7830
imp 8513 8515
imp 643 8516
+ 8421 538
= 8518 8
+ 51 8421
+ 8520 726
= 8521 657
imp 8519 8522
imp 643 8523
all 8524
+ 8435 568
= 8526 8
+ 51 8435
+ 8528 736
= 8529 241
imp 8527 8530
imp 662 8531
all 8532
all 8533
+ 8450 104
= 8535 8
+ 51 8450
+ 8537 603
= 8538 241
imp 8536 8539
imp 662 8540
all 8541
all 8542
all 8543
spec 691 7693 704
spec 8544 494 8545
spec 8534 1 8546
spec 8525 7693 8547
spec 8517 20 8548
mp 643 8549 710
+ 7692 493
= 8551 7692
+ 7718 509
= 8553 7718
+ 7873 775
= 8555 7873
imp 8554 8556
imp 503 8557
+ 8420 537
= 8559 8
+ 58 8420
+ 8561 783
= 8562 555
imp 8560 8563
imp 503 8564
all 8565
+ 8434 567
= 8567 8
+ 58 8434
+ 8569 792
= 8570 241
imp 8568 8571
imp 560 8572
all 8573
all 8574
+ 8449 104
= 8576 8
+ 58 8449
+ 8578 603
= 8579 241
imp 8577 8580
imp 560 8581
all 8582
all 8583
all 8584
spec 619 7692 632
spec 8585 493 8586
spec 8575 54 8587
spec 8566 7692 8588
spec 8558 104 8589
mp 503 8590 638
+ 7691 492
= 8592 7691
+ 7717 508
= 8594 7717
+ 7916 820
= 8596 7916
imp 8595 8597
imp 643 8598
+ 8419 536
= 8600 8
+ 51 8419
+ 8602 828
= 8603 657
imp 8601 8604
imp 643 8605
all 8606
+ 8433 566
= 8608 8
+ 51 8433
+ 8610 837
= 8611 241
imp 8609 8612
imp 662 8613
all 8614
all 8615
+ 8448 104
= 8617 8
+ 51 8448
+ 8619 603
= 8620 241
imp 8618 8621
imp 662 8622
all 8623
all 8624
all 8625
spec 691 7691 704
spec 8626 492 8627
spec 8616 1 8628
spec 8607 7691 8629
spec 8599 119 8630
mp 643 8631 710
+ 7690 491
= 8633 7690
+ 7716 507
= 8635 7716
+ 7959 865
= 8637 7959
imp 8636 8638
imp 643 8639
+ 8418 535
= 8641 8
+ 51 8418
+ 8643 873
= 8644 657
imp 8642 8645
imp 643 8646
all 8647
+ 8432 565
= 8649 8
+ 51 8432
+ 8651 882
= 8652 241
imp 8650 8653
imp 662 8654
all 8655
all 8656
+ 8447 104
= 8658 8
+ 51 8447
+ 8660 603
= 8661 241
imp 8659 8662
imp 662 8663
all 8664
all 8665
all 8666
spec 691 7690 704
spec 8667 491 8668
spec 8657 1 8669
spec 8648 7690 8670
spec 8640 231 8671
mp 643 8672 710
+ 3014 490
= 8674 3014
+ 3034 506
= 8676 3034
+ 8002 910
= 8678 8002
imp 8677 8679
imp 503 8680
+ 3067 534
= 8682 8
+ 58 3067
+ 8684 918
= 8685 555
imp 8683 8686
imp 503 8687
all 8688
+ 3092 564
= 8690 8
+ 58 3092
+ 8692 927
= 8693 241
imp 8691 8694
imp 560 8695
all 8696
all 8697
+ 58 3118
+ 8699 603
= 8700 241
imp 3402 8701
imp 560 8702
all 8703
all 8704
all 8705
spec 619 3014 632
spec 8706 490 8707
spec 8698 54 8708
spec 8689 3014 8709
spec 8681 230 8710
mp 503 8711 638
+ 3421 955
= 8713 3421
imp 1512 8714
imp 503 8715
+ 3430 963
= 8717 555
imp 1518 8718
imp 503 8719
all 8720
+ 3439 972
= 8722 241
imp 1525 8723
imp 560 8724
all 8725
all 8726
spec 3454 489 3455
spec 8727 54 8728
spec 8721 478 8729
spec 8716 361 8730
mp 503 8731 638
mp 1510 8732 1576
mp 8675 8712 8733
mp 8634 8673 8734
mp 8593 8632 8735
mp 8552 8591 8736
mp 8511 8550 8737
mp 8470 8509 8738
mp 8411 8468 8739
= 7681 7696
+ 470 7721
= 7624 8742
+ 8742 0
= 7688 8744
imp 2235 8745
imp 8743 8746
= 7645 8
+ 7645 1
= 8749 11
imp 2235 8750
imp 8748 8751
all 8752
= 7666 8
+ 7666 20
= 8755 11
imp 211 8756
imp 8754 8757
all 8758
all 8759
spec 218 7681 370
spec 8760 1 8761
spec 8753 7696 8762
spec 8747 1943 8763
= 7624 0
+ 54 7630
+ 54 7623
= 8767 0
+ 1193 7705
+ 1192 7704
= 8770 7695
+ 1201 7714
= 8772 7721
+ 1206 7723
= 8774 7725
imp 8773 8775
imp 643 8776
+ 1213 7734
= 8778 8
+ 1218 7737
= 8780 657
imp 8779 8781
imp 643 8782
all 8783
+ 1226 7748
= 8785 8
+ 1231 7751
= 8787 241
imp 8786 8788
imp 662 8789
all 8790
all 8791
spec 1256 7704 1257
spec 8792 1 8793
spec 8784 7695 8794
spec 8777 0 8795
mp 643 8796 710
+ 1191 7703
= 8798 7694
+ 1200 7713
= 8800 7720
+ 1267 7785
= 8802 7787
imp 8801 8803
imp 643 8804
+ 1212 7733
= 8806 8
+ 1275 7793
= 8808 657
imp 8807 8809
imp 643 8810
all 8811
+ 1225 7747
= 8813 8
+ 1284 7801
= 8815 241
imp 8814 8816
imp 662 8817
all 8818
all 8819
spec 1301 7703 1302
spec 8820 1 8821
spec 8812 7694 8822
spec 8805 8 8823
mp 643 8824 710
+ 483 7702
= 8826 7693
+ 519 7712
= 8828 7719
+ 1312 7828
= 8830 7830
imp 8829 8831
imp 643 8832
+ 547 7732
= 8834 8
+ 1320 7836
= 8836 657
imp 8835 8837
imp 643 8838
all 8839
+ 577 7746
= 8841 8
+ 1329 7844
= 8843 241
imp 8842 8844
imp 662 8845
all 8846
all 8847
spec 1918 7702 1919
spec 8848 1 8849
spec 8840 7693 8850
spec 8833 20 8851
mp 643 8852 710
+ 482 7701
= 8854 7692
+ 518 7711
= 8856 7718
+ 776 7871
= 8858 7873
imp 8857 8859
imp 715 8860
+ 546 7731
= 8862 8
+ 784 7879
= 8864 555
imp 8863 8865
imp 715 8866
all 8867
+ 576 7745
= 8869 8
+ 793 7887
= 8871 241
imp 8870 8872
imp 733 8873
all 8874
all 8875
spec 6938 7701 6939
spec 8876 54 8877
spec 8868 7692 8878
spec 8861 104 8879
mp 715 8880 769
+ 481 7700
= 8882 7691
+ 517 7710
= 8884 7717
+ 821 7914
= 8886 7916
imp 8885 8887
imp 643 8888
+ 545 7730
= 8890 8
+ 829 7922
= 8892 657
imp 8891 8893
imp 643 8894
all 8895
+ 575 7744
= 8897 8
+ 838 7930
= 8899 241
imp 8898 8900
imp 662 8901
all 8902
all 8903
spec 1424 7700 1425
spec 8904 1 8905
spec 8896 7691 8906
spec 8889 119 8907
mp 643 8908 710
+ 480 7699
= 8910 7690
+ 516 7709
= 8912 7716
+ 866 7957
= 8914 7959
imp 8913 8915
imp 643 8916
+ 544 7729
= 8918 8
+ 874 7965
= 8920 657
imp 8919 8921
imp 643 8922
all 8923
+ 574 7743
= 8925 8
+ 883 7973
= 8927 241
imp 8926 8928
imp 662 8929
all 8930
all 8931
spec 1463 7699 1464
spec 8932 1 8933
spec 8924 7690 8934
spec 8917 231 8935
mp 643 8936 710
+ 911 8000
= 8938 8002
imp 4093 8939
imp 715 8940
+ 919 8008
= 8942 555
imp 4100 8943
imp 715 8944
all 8945
+ 928 8016
= 8947 241
imp 4108 8948
imp 733 8949
all 8950
all 8951
spec 7034 3874 7035
spec 8952 54 8953
spec 8946 3014 8954
spec 8941 230 8955
mp 715 8956 769
mp 4091 8957 4152
mp 8911 8937 8958
mp 8883 8909 8959
mp 8855 8881 8960
mp 8827 8853 8961
mp 8799 8825 8962
mp 8771 8797 8963
= 7630 7705
= 7623 0
= 8767 1590
imp 8966 8967
imp 1588 8968
= 7644 0
+ 54 7644
= 8971 11
imp 8970 8972
imp 1594 8973
all 8974
spec 1605 7630 1606
spec 8975 1193 8976
spec 8969 7705 8977
mp 1586 8978 1708
+ 3881 6783
+ 3880 6782
= 8981 7704
+ 3891 6792
= 8983 7714
+ 3894 6801
= 8985 7723
imp 8984 8986
imp 643 8987
+ 3905 6812
= 8989 8
+ 3908 6815
= 8991 657
imp 8990 8992
imp 643 8993
all 8994
+ 3920 6826
= 8996 8
+ 3923 6829
= 8998 241
imp 8997 8999
imp 662 9000
all 9001
all 9002
+ 532 7758
+ 504 9004
+ 477 9005
+ 476 9006
+ 475 9007
+ 474 9008
+ 9009 104
= 9010 8
+ 51 9009
+ 9012 603
= 9013 241
imp 9011 9014
imp 662 9015
all 9016
all 9017
all 9018
spec 691 3880 704
spec 9019 6782 9020
spec 9003 1 9021
spec 8995 7704 9022
spec 8988 0 9023
mp 643 9024 710
+ 3879 6781
= 9026 7703
+ 3890 6791
= 9028 7713
+ 3939 6845
= 9030 7785
imp 9029 9031
imp 643 9032
+ 3904 6811
= 9034 8
+ 3946 6853
= 9036 657
imp 9035 9037
imp 643 9038
all 9039
+ 3919 6825
= 9041 8
+ 3954 6861
= 9043 241
imp 9042 9044
imp 662 9045
all 9046
all 9047
+ 9008 104
= 9049 8
+ 51 9008
+ 9051 603
= 9052 241
imp 9050 9053
imp 662 9054
all 9055
all 9056
all 9057
spec 691 3879 704
spec 9058 6781 9059
spec 9048 1 9060
spec 9040 7703 9061
spec 9033 8 9062
mp 643 9063 710
+ 3878 6780
= 9065 7702
+ 3889 6790
= 9067 7712
+ 3970 6877
= 9069 7828
imp 9068 9070
imp 643 9071
+ 3903 6810
= 9073 8
+ 3977 6885
= 9075 657
imp 9074 9076
imp 643 9077
all 9078
+ 3918 6824
= 9080 8
+ 3985 6893
= 9082 241
imp 9081 9083
imp 662 9084
all 9085
all 9086
+ 9007 104
= 9088 8
+ 51 9007
+ 9090 603
= 9091 241
imp 9089 9092
imp 662 9093
all 9094
all 9095
all 9096
spec 691 3878 704
spec 9097 6780 9098
spec 9087 1 9099
spec 9079 7702 9100
spec 9072 20 9101
mp 643 9102 710
+ 3877 6779
= 9104 7701
+ 3888 6789
= 9106 7711
+ 4001 6909
= 9108 7871
imp 9107 9109
imp 715 9110
+ 3902 6809
= 9112 8
+ 4008 6917
= 9114 555
imp 9113 9115
imp 715 9116
all 9117
+ 3917 6823
= 9119 8
+ 4016 6925
= 9121 241
imp 9120 9122
imp 733 9123
all 9124
all 9125
+ 9006 104
= 9127 8
+ 51 9006
+ 9129 747
= 9130 241
imp 9128 9131
imp 733 9132
all 9133
all 9134
all 9135
spec 762 3877 763
spec 9136 6779 9137
spec 9126 54 9138
spec 9118 7701 9139
spec 9111 104 9140
mp 715 9141 769
+ 3876 6778
= 9143 7700
+ 3887 6788
= 9145 7710
+ 4032 6949
= 9147 7914
imp 9146 9148
imp 643 9149
+ 3901 6808
= 9151 8
+ 4039 6957
= 9153 657
imp 9152 9154
imp 643 9155
all 9156
+ 3916 6822
= 9158 8
+ 4047 6965
= 9160 241
imp 9159 9161
imp 662 9162
all 9163
all 9164
+ 9005 104
= 9166 8
+ 51 9005
+ 9168 603
= 9169 241
imp 9167 9170
imp 662 9171
all 9172
all 9173
all 9174
spec 691 3876 704
spec 9175 6778 9176
spec 9165 1 9177
spec 9157 7700 9178
spec 9150 119 9179
mp 643 9180 710
+ 3875 6777
= 9182 7699
+ 3886 6787
= 9184 7709
+ 4063 6981
= 9186 7957
imp 9185 9187
imp 643 9188
+ 3900 6807
= 9190 8
+ 4070 6989
= 9192 657
imp 9191 9193
imp 643 9194
all 9195
+ 3915 6821
= 9197 8
+ 4078 6997
= 9199 241
imp 9198 9200
imp 662 9201
all 9202
all 9203
+ 9004 104
= 9205 8
+ 51 9004
+ 9207 603
= 9208 241
imp 9206 9209
imp 662 9210
all 9211
all 9212
all 9213
spec 691 3875 704
spec 9214 6777 9215
spec 9204 1 9216
spec 9196 7699 9217
spec 9189 231 9218
mp 643 9219 710
+ 3874 490
= 9221 3874
+ 3885 506
= 9223 3885
+ 4094 7009
= 9225 8000
imp 9224 9226
imp 715 9227
+ 3899 534
= 9229 8
+ 4101 7015
= 9231 555
imp 9230 9232
imp 715 9233
all 9234
+ 3914 564
= 9236 8
+ 4109 7021
= 9238 241
imp 9237 9239
imp 733 9240
all 9241
all 9242
+ 51 7758
+ 9244 747
= 9245 241
imp 8024 9246
imp 733 9247
all 9248
all 9249
all 9250
spec 762 3874 763
spec 9251 490 9252
spec 9243 54 9253
spec 9235 3874 9254
spec 9228 230 9255
mp 715 9256 769
+ 4121 955
= 9258 4121
imp 2164 9259
imp 503 9260
+ 4126 963
= 9262 555
imp 2170 9263
imp 503 9264
all 9265
+ 4132 972
= 9267 241
imp 2177 9268
imp 560 9269
all 9270
all 9271
spec 8061 489 8062
spec 9272 54 9273
spec 9266 489 9274
spec 9261 361 9275
mp 503 9276 638
mp 2162 9277 2208
mp 9222 9257 9278
mp 9183 9220 9279
mp 9144 9181 9280
mp 9105 9142 9281
mp 9066 9103 9282
mp 9027 9064 9283
mp 8982 9025 9284
= 4208 3881
= 4664 4175
+ 4175 0
= 7623 9288
imp 7049 9289
imp 9287 9290
= 7643 8
= 7644 11
imp 7053 9293
imp 9292 9294
all 9295
= 7664 8
+ 7664 20
= 9298 11
imp 211 9299
imp 9297 9300
all 9301
all 9302
spec 218 4208 370
spec 9303 6533 9304
spec 9296 3881 9305
spec 9291 6783 9306
= 4664 0
+ 3881 1943
+ 3880 496
= 9310 3880
+ 3891 512
= 9312 3891
+ 3894 1949
= 9314 3894
imp 9313 9315
imp 643 9316
+ 3905 540
= 9318 8
+ 3908 1956
= 9320 657
imp 9319 9321
imp 643 9322
all 9323
+ 3920 570
= 9325 8
+ 3923 1964
= 9327 241
imp 9326 9328
imp 662 9329
all 9330
all 9331
spec 9019 496 9020
spec 9332 1 9333
spec 9324 3880 9334
spec 9317 0 9335
mp 643 9336 710
+ 3879 495
= 9338 3879
+ 3890 511
= 9340 3890
+ 3939 646
= 9342 3939
imp 9341 9343
imp 643 9344
+ 3904 539
= 9346 8
+ 3946 654
= 9348 657
imp 9347 9349
imp 643 9350
all 9351
+ 3919 569
= 9353 8
+ 3954 665
= 9355 241
imp 9354 9356
imp 662 9357
all 9358
all 9359
spec 9058 495 9059
spec 9360 1 9361
spec 9352 3879 9362
spec 9345 8 9363
mp 643 9364 710
+ 3878 494
= 9366 3878
+ 3889 510
= 9368 3889
+ 3970 718
= 9370 3970
imp 9369 9371
imp 643 9372
+ 3903 538
= 9374 8
+ 3977 726
= 9376 657
imp 9375 9377
imp 643 9378
all 9379
+ 3918 568
= 9381 8
+ 3985 736
= 9383 241
imp 9382 9384
imp 662 9385
all 9386
all 9387
spec 9097 494 9098
spec 9388 1 9389
spec 9380 3878 9390
spec 9373 20 9391
mp 643 9392 710
+ 3877 493
= 9394 3877
+ 3888 509
= 9396 3888
+ 4001 775
= 9398 4001
imp 9397 9399
imp 643 9400
+ 3902 537
= 9402 8
+ 4008 783
= 9404 657
imp 9403 9405
imp 643 9406
all 9407
+ 3917 567
= 9409 8
+ 4016 792
= 9411 241
imp 9410 9412
imp 662 9413
all 9414
all 9415
+ 9129 603
= 9417 241
imp 9128 9418
imp 662 9419
all 9420
all 9421
all 9422
spec 691 3877 704
spec 9423 493 9424
spec 9416 1 9425
spec 9408 3877 9426
spec 9401 104 9427
mp 643 9428 710
+ 3876 492
= 9430 3876
+ 3887 508
= 9432 3887
+ 4032 820
= 9434 4032
imp 9433 9435
imp 643 9436
+ 3901 536
= 9438 8
+ 4039 828
= 9440 657
imp 9439 9441
imp 643 9442
all 9443
+ 3916 566
= 9445 8
+ 4047 837
= 9447 241
imp 9446 9448
imp 662 9449
all 9450
all 9451
spec 9175 492 9176
spec 9452 1 9453
spec 9444 3876 9454
spec 9437 119 9455
mp 643 9456 710
+ 3875 491
= 9458 3875
+ 3886 507
= 9460 3886
+ 4063 865
= 9462 4063
imp 9461 9463
imp 643 9464
+ 3900 535
= 9466 8
+ 4070 873
= 9468 657
imp 9467 9469
imp 643 9470
all 9471
+ 3915 565
= 9473 8
+ 4078 882
= 9475 241
imp 9474 9476
imp 662 9477
all 9478
all 9479
spec 9214 491 9215
spec 9480 1 9481
spec 9472 3875 9482
spec 9465 231 9483
mp 643 9484 710
+ 4094 910
= 9486 4094
imp 9224 9487
imp 643 9488
+ 4101 918
= 9490 657
imp 9230 9491
imp 643 9492
all 9493
+ 4109 927
= 9495 241
imp 9237 9496
imp 662 9497
all 9498
all 9499
+ 9244 603
= 9501 241
imp 8024 9502
imp 662 9503
all 9504
all 9505
all 9506
spec 691 3874 704
spec 9507 490 9508
spec 9500 1 9509
spec 9494 3874 9510
spec 9489 230 9511
mp 643 9512 710
mp 9222 9513 9278
mp 9459 9485 9514
mp 9431 9457 9515
mp 9395 9429 9516
mp 9367 9393 9517
mp 9339 9365 9518
mp 9311 9337 9519
= 378 4175
= 4664 9288
imp 2235 9522
imp 9521 9523
= 381 8
= 7643 11
imp 2235 9526
imp 9525 9527
all 9528
= 531 8
+ 531 20
= 9531 11
imp 211 9532
imp 9530 9533
all 9534
all 9535
spec 218 361 370
spec 9536 1 9537
spec 9529 3881 9538
spec 9524 1943 9539
mp 4160 9540 4295
mp 2217 9541 2290
subst 9308 9309 3881 9520 9542
mp 9286 9307 9543
mp 7048 9544 7556
subst 8966 8980 7705 9285 9545
mp 8965 8979 9546
subst 8768 8769 7696 8964 9547
spec 221 7630 370
subst 8765 8766 7696 9548 9549
mp 8741 8764 9550
mp 2217 9551 2290
subst 7689 8409 7696 8740 9552
subst 7689 7696 7680 8408 9553
mp 7686 7687 9554
intro 9555
mp 7642 7684 9556
+ 7632 0
= 9558 4664
imp 9559 86
all 9560
imp 9561 86
+ 7647 0
= 9563 7643
imp 9564 86
all 9565
imp 9566 86
+ 7643 8
= 7653 9568
imp 9569 86
all 9570
imp 9571 86
imp 255 9572
imp 9567 9573
+ 8088 0
= 9575 7664
imp 9576 86
all 9577
imp 9578 86
+ 8090 0
+ 7664 8
= 9580 9581
imp 9582 86
all 9583
imp 9584 86
imp 100 9585
imp 9579 9586
all 9587
+ 6667 561
+ 9589 0
= 9590 104
imp 9591 86
all 9592
imp 9593 86
+ 9589 20
+ 9595 0
= 9596 127
imp 9597 86
all 9598
imp 9599 86
imp 100 9600
imp 9594 9601
all 9602
all 9603
spec 136 7679 370
spec 9604 4208 9605
spec 9588 54 9606
spec 9574 6533 9607
= 4213 1
imp 9609 86
all 9610
imp 9611 86
= 6703 378
imp 9613 86
all 9614
imp 9615 86
+ 6587 0
= 9617 381
imp 9618 86
all 9619
imp 9620 86
= 2886 8
imp 9622 86
all 9623
imp 9624 86
+ 381 8
= 9563 9626
imp 9627 86
all 9628
imp 9629 86
imp 9625 9630
imp 9621 9631
+ 6632 0
= 9633 531
imp 9634 86
all 9635
imp 9636 86
+ 8390 0
+ 531 8
= 9638 9639
imp 9640 86
all 9641
imp 9642 86
imp 100 9643
imp 9637 9644
all 9645
+ 6667 0
= 9647 104
imp 9648 86
all 9649
imp 9650 86
+ 6667 20
+ 9652 0
= 9653 127
imp 9654 86
all 9655
imp 9656 86
imp 100 9657
imp 9651 9658
all 9659
all 9660
spec 136 6533 370
spec 9661 361 9662
spec 9646 361 9663
spec 9632 1 9664
= 9617 8
imp 9666 86
all 9667
imp 9668 86
imp 7049 9669
spec 102 6533 370
spec 9670 361 9671
mp 6534 9672 370
mp 9616 9665 9673
imp 4161 9625
spec 102 361 370
spec 9675 1 9676
mp 6535 9677 370
mp 9612 9674 9678
mp 9562 9608 9679
mp 7617 9680 370
mp 7638 9557 9681
mp 7629 7631 9682
intro 9683
mp 7618 7622 9684
mp 6707 7613 9685
intro 9686
mp 6537 370 9687
mp 6541 370 370
* 361 54
+ 9690 1
= 9691 6533
spec 6546 54 370
* 378 54
+ 9694 1
= 9695 0
refl 6533
law 9697
subst 6599 6533 361 370 9698
= 9695 2
spec 56 361 370
refl 9691
law 9702
subst 9700 9690 361 9701 9703
subst 9696 4208 361 4210 9704
subst 9696 361 6533 9699 9705
mp 9692 9693 9706
intro 9707
mp 6548 9689 9708
intro 9709
intro 9710
mp 6552 9688 9711
intro 9712
mp 6555 6702 9713
intro 9714
= 4213 6544
imp 9716 86
all 9717
imp 9718 86
imp 6733 7049
imp 9669 9720
spec 197 6533 370
spec 9721 361 9722
= 6472 6544
imp 9724 86
all 9725
imp 9726 86
imp 9727 86
imp 6480 86
= 11 381
imp 9730 86
all 9731
imp 9732 86
imp 9729 9733
spec 208 361 370
spec 9734 6533 9735
+ 378 230
+ 9737 6544
s 9738
+ 9739 0
= 9740 9738
imp 9741 86
all 9742
imp 9743 86
+ 361 231
+ 9745 6533
spec 164 9746 370
+ 230 119
+ 9748 361
+ 9749 2939
+ 9750 0
= 9751 9738
imp 9752 86
all 9753
imp 9754 86
= 9740 9750
imp 9756 86
all 9757
imp 9758 86
+ 381 361
+ 9760 6587
s 9761
+ 9762 0
+ 9745 378
+ 9764 2907
= 9763 9765
imp 9766 86
all 9767
imp 9768 86
+ 9765 0
= 9770 8
imp 9771 86
all 9772
imp 9773 86
= 9763 8
imp 9775 86
all 9776
imp 9777 86
imp 9774 9778
imp 9769 9779
+ 531 378
+ 9781 6632
s 9782
+ 9783 0
= 9784 20
imp 9785 86
all 9786
imp 9787 86
= 9784 8
imp 9789 86
all 9790
imp 9791 86
imp 100 9792
imp 9788 9793
all 9794
+ 231 104
+ 9796 230
+ 9797 362
s 9746
spec 117 9799 370
spec 9795 9798 9800
spec 9780 9746 9801
+ 9799 1
= 9803 9798
spec 9757 1 370
+ 9739 1
= 9806 0
+ 571 7690
+ 473 9808
+ 513 9809
+ 223 9810
+ 470 9811
+ 51 9812
= 0 9750
= 9750 0
+ 571 6777
+ 473 9816
+ 513 9817
+ 223 9818
+ 470 9819
+ 51 9820
+ 9821 3541
+ 9820 3540
= 9823 9812
+ 2429 6787
+ 474 9825
+ 541 9826
+ 472 9827
+ 223 9828
+ 9829 3546
+ 2429 7716
+ 474 9831
+ 541 9832
+ 472 9833
+ 223 9834
= 9830 9835
+ 51 9829
+ 9837 3550
+ 51 9835
= 9838 9839
imp 9836 9840
imp 643 9841
+ 3000 6807
+ 475 9843
+ 571 9844
+ 473 9845
+ 472 9846
+ 9847 3556
= 9848 8
+ 51 9847
+ 9850 3560
= 9851 657
imp 9849 9852
imp 643 9853
all 9854
+ 3001 6821
+ 476 9856
+ 2429 9857
+ 474 9858
+ 473 9859
+ 9860 3567
= 9861 8
+ 51 9860
+ 9863 3571
= 9864 241
imp 9862 9865
imp 662 9866
all 9867
all 9868
+ 3041 8125
+ 477 9870
+ 3000 9871
+ 475 9872
+ 474 9873
+ 9874 104
= 9875 8
+ 51 9874
+ 9877 603
= 9878 241
imp 9876 9879
imp 662 9880
all 9881
all 9882
all 9883
spec 691 9820 704
spec 9884 3540 9885
spec 9869 1 9886
spec 9855 9812 9887
spec 9842 0 9888
mp 643 9889 710
+ 9819 3019
= 9891 9811
+ 9828 3039
= 9893 9834
+ 51 9828
+ 9895 3600
+ 51 9834
= 9896 9897
imp 9894 9898
imp 643 9899
+ 9846 3072
= 9901 8
+ 51 9846
+ 9903 3608
= 9904 657
imp 9902 9905
imp 643 9906
all 9907
+ 9859 3097
= 9909 8
+ 51 9859
+ 9911 3617
= 9912 241
imp 9910 9913
imp 662 9914
all 9915
all 9916
+ 9873 104
= 9918 8
+ 51 9873
+ 9920 603
= 9921 241
imp 9919 9922
imp 662 9923
all 9924
all 9925
all 9926
spec 691 9819 704
spec 9927 3019 9928
spec 9917 1 9929
spec 9908 9811 9930
spec 9900 8 9931
mp 643 9932 710
+ 9818 3018
= 9934 9810
+ 9827 3038
= 9936 9833
+ 51 9827
+ 9938 3191
+ 51 9833
= 9939 9940
imp 9937 9941
imp 643 9942
+ 9845 3071
= 9944 8
+ 51 9845
+ 9946 3200
= 9947 657
imp 9945 9948
imp 643 9949
all 9950
+ 9858 3096
= 9952 8
+ 51 9858
+ 9954 3209
= 9955 241
imp 9953 9956
imp 662 9957
all 9958
all 9959
+ 9872 104
= 9961 8
+ 51 9872
+ 9963 603
= 9964 241
imp 9962 9965
imp 662 9966
all 9967
all 9968
all 9969
spec 691 9818 704
spec 9970 3018 9971
spec 9960 1 9972
spec 9951 9810 9973
spec 9943 20 9974
mp 643 9975 710
+ 9817 3017
= 9977 9809
+ 9826 3037
= 9979 9832
+ 58 9826
+ 9981 3237
+ 58 9832
= 9982 9983
imp 9980 9984
imp 503 9985
+ 9844 3070
= 9987 8
+ 58 9844
+ 9989 3246
= 9990 555
imp 9988 9991
imp 503 9992
all 9993
+ 9857 3095
= 9995 8
+ 58 9857
+ 9997 3255
= 9998 241
imp 9996 9999
imp 560 10000
all 10001
all 10002
+ 9871 104
= 10004 8
+ 58 9871
+ 10006 603
= 10007 241
imp 10005 10008
imp 560 10009
all 10010
all 10011
all 10012
spec 619 9817 632
spec 10013 3017 10014
spec 10003 54 10015
spec 9994 9809 10016
spec 9986 104 10017
mp 503 10018 638
+ 9816 3016
= 10020 9808
+ 9825 3036
= 10022 9831
+ 51 9825
+ 10024 3283
+ 51 9831
= 10025 10026
imp 10023 10027
imp 643 10028
+ 9843 3069
= 10030 8
+ 51 9843
+ 10032 3292
= 10033 657
imp 10031 10034
imp 643 10035
all 10036
+ 9856 3094
= 10038 8
+ 51 9856
+ 10040 3301
= 10041 241
imp 10039 10042
imp 662 10043
all 10044
all 10045
+ 9870 104
= 10047 8
+ 51 9870
+ 10049 603
= 10050 241
imp 10048 10051
imp 662 10052
all 10053
all 10054
all 10055
spec 691 9816 704
spec 10056 3016 10057
spec 10046 1 10058
spec 10037 9808 10059
spec 10029 119 10060
mp 643 10061 710
+ 6777 3015
= 10063 7690
+ 6787 3035
= 10065 7716
+ 58 6787
+ 10067 3329
+ 58 7716
= 10068 10069
imp 10066 10070
imp 503 10071
+ 6807 3068
= 10073 8
+ 58 6807
+ 10075 3338
= 10076 555
imp 10074 10077
imp 503 10078
all 10079
+ 6821 3093
= 10081 8
+ 58 6821
+ 10083 3347
= 10084 241
imp 10082 10085
imp 560 10086
all 10087
all 10088
+ 58 8125
+ 10090 603
= 10091 241
imp 8327 10092
imp 560 10093
all 10094
all 10095
all 10096
spec 619 6777 632
spec 10097 3015 10098
spec 10089 54 10099
spec 10080 7690 10100
spec 10072 231 10101
mp 503 10102 638
+ 7009 3375
= 10104 8002
imp 3753 10105
imp 503 10106
+ 7015 3384
= 10108 555
imp 3759 10109
imp 503 10110
all 10111
+ 7021 3393
= 10113 241
imp 3766 10114
imp 560 10115
all 10116
all 10117
spec 8364 3014 8365
spec 10118 54 10119
spec 10112 3014 10120
spec 10107 230 10121
mp 503 10122 638
mp 3751 10123 3806
mp 10064 10103 10124
mp 10021 10062 10125
mp 9978 10019 10126
mp 9935 9976 10127
mp 9892 9933 10128
mp 9824 9890 10129
= 9797 9821
+ 470 9829
= 9749 10132
+ 10132 0
= 9750 10134
imp 3818 10135
imp 10133 10136
= 9764 8
= 9765 11
imp 3514 10139
imp 10138 10140
all 10141
+ 9737 381
= 10143 8
+ 10143 20
= 10145 11
imp 211 10146
imp 10144 10147
all 10148
all 10149
spec 218 9797 370
spec 10150 362 10151
spec 10142 9821 10152
spec 10137 3541 10153
= 9749 0
+ 571 491
+ 473 10156
+ 513 10157
+ 223 10158
+ 470 10159
+ 51 10160
+ 10161 7070
+ 10160 7069
= 10163 9820
+ 2429 507
+ 474 10165
+ 541 10166
+ 472 10167
+ 223 10168
+ 10169 7079
= 10170 9829
+ 51 10169
+ 10172 7083
= 10173 9837
imp 10171 10174
imp 643 10175
+ 3000 535
+ 475 10177
+ 571 10178
+ 473 10179
+ 472 10180
+ 10181 7093
= 10182 8
+ 51 10181
+ 10184 7097
= 10185 657
imp 10183 10186
imp 643 10187
all 10188
+ 3001 565
+ 476 10190
+ 2429 10191
+ 474 10192
+ 473 10193
+ 10194 7108
= 10195 8
+ 51 10194
+ 10197 7112
= 10198 241
imp 10196 10199
imp 662 10200
all 10201
all 10202
+ 3041 594
+ 477 10204
+ 3000 10205
+ 475 10206
+ 474 10207
+ 10208 104
= 10209 8
+ 51 10208
+ 10211 603
= 10212 241
imp 10210 10213
imp 662 10214
all 10215
all 10216
all 10217
spec 691 10160 704
spec 10218 7069 10219
spec 10203 1 10220
spec 10189 9820 10221
spec 10176 0 10222
mp 643 10223 710
+ 10159 7068
= 10225 9819
+ 10168 7078
= 10227 9828
+ 51 10168
+ 10229 7143
= 10230 9895
imp 10228 10231
imp 643 10232
+ 10180 7092
= 10234 8
+ 51 10180
+ 10236 7151
= 10237 657
imp 10235 10238
imp 643 10239
all 10240
+ 10193 7107
= 10242 8
+ 51 10193
+ 10244 7160
= 10245 241
imp 10243 10246
imp 662 10247
all 10248
all 10249
+ 10207 104
= 10251 8
+ 51 10207
+ 10253 603
= 10254 241
imp 10252 10255
imp 662 10256
all 10257
all 10258
all 10259
spec 691 10159 704
spec 10260 7068 10261
spec 10250 1 10262
spec 10241 9819 10263
spec 10233 8 10264
mp 643 10265 710
+ 10158 7067
= 10267 9818
+ 10167 7077
= 10269 9827
+ 51 10167
+ 10271 7188
= 10272 9938
imp 10270 10273
imp 643 10274
+ 10179 7091
= 10276 8
+ 51 10179
+ 10278 7196
= 10279 657
imp 10277 10280
imp 643 10281
all 10282
+ 10192 7106
= 10284 8
+ 51 10192
+ 10286 7205
= 10287 241
imp 10285 10288
imp 662 10289
all 10290
all 10291
+ 10206 104
= 10293 8
+ 51 10206
+ 10295 603
= 10296 241
imp 10294 10297
imp 662 10298
all 10299
all 10300
all 10301
spec 691 10158 704
spec 10302 7067 10303
spec 10292 1 10304
spec 10283 9818 10305
spec 10275 20 10306
mp 643 10307 710
+ 10157 6779
= 10309 9817
+ 10166 6789
= 10311 9826
+ 58 10166
+ 10313 7233
= 10314 9981
imp 10312 10315
imp 503 10316
+ 10178 6809
= 10318 8
+ 58 10178
+ 10320 7241
= 10321 555
imp 10319 10322
imp 503 10323
all 10324
+ 10191 6823
= 10326 8
+ 58 10191
+ 10328 7250
= 10329 241
imp 10327 10330
imp 560 10331
all 10332
all 10333
+ 10205 104
= 10335 8
+ 58 10205
+ 10337 603
= 10338 241
imp 10336 10339
imp 560 10340
all 10341
all 10342
all 10343
spec 619 10157 632
spec 10344 6779 10345
spec 10334 54 10346
spec 10325 9817 10347
spec 10317 104 10348
mp 503 10349 638
+ 10156 6778
= 10351 9816
+ 10165 6788
= 10353 9825
+ 51 10165
+ 10355 6949
= 10356 10024
imp 10354 10357
imp 643 10358
+ 10177 6808
= 10360 8
+ 51 10177
+ 10362 6957
= 10363 657
imp 10361 10364
imp 643 10365
all 10366
+ 10190 6822
= 10368 8
+ 51 10190
+ 10370 6965
= 10371 241
imp 10369 10372
imp 662 10373
all 10374
all 10375
+ 10204 104
= 10377 8
+ 51 10204
+ 10379 603
= 10380 241
imp 10378 10381
imp 662 10382
all 10383
all 10384
all 10385
spec 691 10156 704
spec 10386 6778 10387
spec 10376 1 10388
spec 10367 9816 10389
spec 10359 119 10390
mp 643 10391 710
+ 58 507
+ 10393 6981
= 10394 10067
imp 7302 10395
imp 503 10396
+ 58 535
+ 10398 6989
= 10399 555
imp 7308 10400
imp 503 10401
all 10402
+ 58 565
+ 10404 6997
= 10405 241
imp 7315 10406
imp 560 10407
all 10408
all 10409
+ 58 594
+ 10411 603
= 10412 241
imp 891 10413
imp 560 10414
all 10415
all 10416
all 10417
spec 619 491 632
spec 10418 6777 10419
spec 10410 54 10420
spec 10403 6777 10421
spec 10397 231 10422
mp 503 10423 638
mp 7300 10424 7355
mp 10352 10392 10425
mp 10310 10350 10426
mp 10268 10308 10427
mp 10226 10266 10428
mp 10164 10224 10429
= 9796 10161
+ 470 10169
= 9748 10432
+ 10432 0
= 9749 10434
imp 7366 10435
imp 10433 10436
= 9745 8
= 9764 11
imp 4161 10439
imp 10438 10440
all 10441
= 9737 8
+ 9737 20
= 10444 11
imp 211 10445
imp 10443 10446
all 10447
all 10448
spec 218 9796 370
spec 10449 230 10450
spec 10442 10161 10451
spec 10437 7070 10452
= 9748 0
+ 472 10157
+ 223 10455
+ 470 10456
+ 51 10457
+ 10458 7066
+ 10457 7065
= 10460 10160
+ 473 10166
+ 472 10462
+ 223 10463
+ 10464 7076
= 10465 10169
+ 51 10464
+ 10467 7082
= 10468 10172
imp 10466 10469
imp 643 10470
+ 474 10178
+ 473 10472
+ 472 10473
+ 10474 7090
= 10475 8
+ 51 10474
+ 10477 7096
= 10478 657
imp 10476 10479
imp 643 10480
all 10481
+ 475 10191
+ 474 10483
+ 473 10484
+ 10485 7105
= 10486 8
+ 51 10485
+ 10488 7111
= 10489 241
imp 10487 10490
imp 662 10491
all 10492
all 10493
+ 476 10205
+ 475 10495
+ 474 10496
+ 10497 104
= 10498 8
+ 51 10497
+ 10500 603
= 10501 241
imp 10499 10502
imp 662 10503
all 10504
all 10505
all 10506
spec 691 10457 704
spec 10507 7065 10508
spec 10494 1 10509
spec 10482 10160 10510
spec 10471 0 10511
mp 643 10512 710
+ 10456 7064
= 10514 10159
+ 10463 7075
= 10516 10168
+ 51 10463
+ 10518 7142
= 10519 10229
imp 10517 10520
imp 643 10521
+ 10473 7089
= 10523 8
+ 51 10473
+ 10525 7150
= 10526 657
imp 10524 10527
imp 643 10528
all 10529
+ 10484 7104
= 10531 8
+ 51 10484
+ 10533 7159
= 10534 241
imp 10532 10535
imp 662 10536
all 10537
all 10538
+ 10496 104
= 10540 8
+ 51 10496
+ 10542 603
= 10543 241
imp 10541 10544
imp 662 10545
all 10546
all 10547
all 10548
spec 691 10456 704
spec 10549 7064 10550
spec 10539 1 10551
spec 10530 10159 10552
spec 10522 8 10553
mp 643 10554 710
+ 10455 7063
= 10556 10158
+ 10462 7074
= 10558 10167
+ 51 10462
+ 10560 7187
= 10561 10271
imp 10559 10562
imp 643 10563
+ 10472 7088
= 10565 8
+ 51 10472
+ 10567 7195
= 10568 657
imp 10566 10569
imp 643 10570
all 10571
+ 10483 7103
= 10573 8
+ 51 10483
+ 10575 7204
= 10576 241
imp 10574 10577
imp 662 10578
all 10579
all 10580
+ 10495 104
= 10582 8
+ 51 10495
+ 10584 603
= 10585 241
imp 10583 10586
imp 662 10587
all 10588
all 10589
all 10590
spec 691 10455 704
spec 10591 7063 10592
spec 10581 1 10593
spec 10572 10158 10594
spec 10564 20 10595
mp 643 10596 710
+ 10157 493
= 10598 10157
+ 10166 509
= 10600 10166
+ 51 10166
+ 10602 7232
= 10603 10313
imp 10601 10604
imp 715 10605
+ 10178 537
= 10607 8
+ 51 10178
+ 10609 7240
= 10610 555
imp 10608 10611
imp 715 10612
all 10613
+ 10191 567
= 10615 8
+ 51 10191
+ 10617 7249
= 10618 241
imp 10616 10619
imp 733 10620
all 10621
all 10622
+ 51 10205
+ 10624 747
= 10625 241
imp 10336 10626
imp 733 10627
all 10628
all 10629
all 10630
spec 762 10157 763
spec 10631 493 10632
spec 10623 54 10633
spec 10614 10157 10634
spec 10606 104 10635
mp 715 10636 769
+ 10156 492
= 10638 10156
+ 10165 508
= 10640 10165
+ 10355 820
= 10642 10355
imp 10641 10643
imp 643 10644
+ 10177 536
= 10646 8
+ 10362 828
= 10648 657
imp 10647 10649
imp 643 10650
all 10651
+ 10190 566
= 10653 8
+ 10370 837
= 10655 241
imp 10654 10656
imp 662 10657
all 10658
all 10659
spec 10386 492 10387
spec 10660 1 10661
spec 10652 10156 10662
spec 10645 119 10663
mp 643 10664 710
+ 10393 865
= 10666 10393
imp 2108 10667
imp 503 10668
+ 10398 873
= 10670 555
imp 2114 10671
imp 503 10672
all 10673
+ 10404 882
= 10675 241
imp 2121 10676
imp 560 10677
all 10678
all 10679
spec 10418 491 10419
spec 10680 54 10681
spec 10674 491 10682
spec 10669 231 10683
mp 503 10684 638
mp 2106 10685 2210
mp 10639 10665 10686
mp 10599 10637 10687
mp 10557 10597 10688
mp 10515 10555 10689
mp 10461 10513 10690
= 231 10458
+ 470 10464
= 230 10693
+ 10693 0
= 9748 10695
imp 1595 10696
imp 10694 10697
= 361 8
= 231 0
= 9745 11
imp 10700 10701
imp 10699 10702
all 10703
= 378 8
= 2891 11
imp 211 10706
imp 10705 10707
all 10708
all 10709
spec 218 231 370
spec 10710 104 10711
spec 10704 10458 10712
spec 10698 7066 10713
= 0 10693
= 10693 0
spec 6 231 370
+ 1 10457
+ 1 10464
= 10719 5
= 10464 0
+ 1 10456
+ 1 10463
= 10723 5
= 10463 0
+ 1 10455
+ 1 10462
= 10727 5
= 10462 0
+ 1 10157
+ 1 10166
= 10731 5
= 10166 0
+ 1 10156
+ 1 10165
= 10735 5
= 10165 0
+ 231 1
add0 231
law 10739
+ 231 491
+ 230 507
= 10742 371
refl 10741
law 10744
subst 10743 491 1 1119 10745
= 10165 1123
spec 59 231 370
refl 10156
law 10749
subst 10747 571 231 10748 10750
subst 10737 10741 10738 10746 10751
subst 10737 10738 231 10740 10752
refl 10734
law 10754
subst 10736 10156 231 10753 10755
+ 0 10165
= 10166 10757
refl 10157
law 10759
subst 10758 473 1 1136 10760
subst 10733 10734 692 10756 10761
subst 10733 692 231 10717 10762
refl 10730
law 10764
subst 10732 10157 231 10763 10765
+ 0 10166
= 10462 10767
refl 10455
law 10769
subst 10768 472 1 1147 10770
subst 10729 10730 692 10766 10771
subst 10729 692 231 10717 10772
refl 10726
law 10774
subst 10728 10455 231 10773 10775
+ 0 10462
= 10463 10777
refl 10456
law 10779
subst 10778 223 1 1158 10780
subst 10725 10726 692 10776 10781
subst 10725 692 231 10717 10782
refl 10722
law 10784
subst 10724 10456 231 10783 10785
+ 0 10463
= 10464 10787
refl 10457
law 10789
subst 10788 470 1 1169 10790
subst 10721 10722 692 10786 10791
subst 10721 692 231 10717 10792
refl 10718
law 10794
subst 10720 10457 231 10793 10795
+ 0 10464
= 10693 10797
refl 10458
law 10799
subst 10798 51 1 1753 10800
subst 10716 10718 692 10796 10801
subst 10716 692 231 10717 10802
subst 10715 10458 231 10803 10800
mp 10692 10714 10804
mp 7363 10805 7446
subst 10454 10459 10161 10691 10806
mp 10431 10453 10807
mp 7362 10808 7554
subst 10155 10162 9821 10430 10809
mp 10131 10154 10810
mp 3814 10811 4299
subst 9815 9822 9813 10130 10812
refl 9798
law 10814
subst 9814 9798 9813 10813 10815
+ 9813 1943
+ 9812 496
= 10818 9812
+ 9835 512
= 10820 9835
+ 9839 1949
= 10822 9839
imp 10821 10823
imp 643 10824
+ 3000 8418
+ 475 10826
+ 571 10827
+ 473 10828
+ 472 10829
+ 10830 540
= 10831 8
+ 51 10830
+ 10833 1956
= 10834 657
imp 10832 10835
imp 643 10836
all 10837
+ 3001 8432
+ 476 10839
+ 2429 10840
+ 474 10841
+ 473 10842
+ 10843 570
= 10844 8
+ 51 10843
+ 10846 1964
= 10847 241
imp 10845 10848
imp 662 10849
all 10850
all 10851
+ 3041 8447
+ 477 10853
+ 3000 10854
+ 475 10855
+ 474 10856
+ 10857 104
= 10858 8
+ 51 10857
+ 10860 603
= 10861 241
imp 10859 10862
imp 662 10863
all 10864
all 10865
all 10866
spec 691 9812 704
spec 10867 496 10868
spec 10852 1 10869
spec 10838 9812 10870
spec 10825 0 10871
mp 643 10872 710
+ 9811 495
= 10874 9811
+ 9834 511
= 10876 9834
+ 9897 646
= 10878 9897
imp 10877 10879
imp 643 10880
+ 10829 539
= 10882 8
+ 51 10829
+ 10884 654
= 10885 657
imp 10883 10886
imp 643 10887
all 10888
+ 10842 569
= 10890 8
+ 51 10842
+ 10892 665
= 10893 241
imp 10891 10894
imp 662 10895
all 10896
all 10897
+ 10856 104
= 10899 8
+ 51 10856
+ 10901 603
= 10902 241
imp 10900 10903
imp 662 10904
all 10905
all 10906
all 10907
spec 691 9811 704
spec 10908 495 10909
spec 10898 1 10910
spec 10889 9811 10911
spec 10881 8 10912
mp 643 10913 710
+ 9810 494
= 10915 9810
+ 9833 510
= 10917 9833
+ 9940 718
= 10919 9940
imp 10918 10920
imp 643 10921
+ 10828 538
= 10923 8
+ 51 10828
+ 10925 726
= 10926 657
imp 10924 10927
imp 643 10928
all 10929
+ 10841 568
= 10931 8
+ 51 10841
+ 10933 736
= 10934 241
imp 10932 10935
imp 662 10936
all 10937
all 10938
+ 10855 104
= 10940 8
+ 51 10855
+ 10942 603
= 10943 241
imp 10941 10944
imp 662 10945
all 10946
all 10947
all 10948
spec 691 9810 704
spec 10949 494 10950
spec 10939 1 10951
spec 10930 9810 10952
spec 10922 20 10953
mp 643 10954 710
+ 9809 493
= 10956 9809
+ 9832 509
= 10958 9832
+ 9983 775
= 10960 9983
imp 10959 10961
imp 503 10962
+ 10827 537
= 10964 8
+ 58 10827
+ 10966 783
= 10967 555
imp 10965 10968
imp 503 10969
all 10970
+ 10840 567
= 10972 8
+ 58 10840
+ 10974 792
= 10975 241
imp 10973 10976
imp 560 10977
all 10978
all 10979
+ 10854 104
= 10981 8
+ 58 10854
+ 10983 603
= 10984 241
imp 10982 10985
imp 560 10986
all 10987
all 10988
all 10989
spec 619 9809 632
spec 10990 493 10991
spec 10980 54 10992
spec 10971 9809 10993
spec 10963 104 10994
mp 503 10995 638
+ 9808 492
= 10997 9808
+ 9831 508
= 10999 9831
+ 10026 820
= 11001 10026
imp 11000 11002
imp 643 11003
+ 10826 536
= 11005 8
+ 51 10826
+ 11007 828
= 11008 657
imp 11006 11009
imp 643 11010
all 11011
+ 10839 566
= 11013 8
+ 51 10839
+ 11015 837
= 11016 241
imp 11014 11017
imp 662 11018
all 11019
all 11020
+ 10853 104
= 11022 8
+ 51 10853
+ 11024 603
= 11025 241
imp 11023 11026
imp 662 11027
all 11028
all 11029
all 11030
spec 691 9808 704
spec 11031 492 11032
spec 11021 1 11033
spec 11012 9808 11034
spec 11004 119 11035
mp 643 11036 710
+ 10069 865
= 11038 10069
imp 8636 11039
imp 503 11040
+ 58 8418
+ 11042 873
= 11043 555
imp 8642 11044
imp 503 11045
all 11046
+ 58 8432
+ 11048 882
= 11049 241
imp 8650 11050
imp 560 11051
all 11052
all 11053
+ 58 8447
+ 11055 603
= 11056 241
imp 8659 11057
imp 560 11058
all 11059
all 11060
all 11061
spec 619 7690 632
spec 11062 491 11063
spec 11054 54 11064
spec 11047 7690 11065
spec 11041 231 11066
mp 503 11067 638
mp 8634 11068 8734
mp 10998 11037 11069
mp 10957 10996 11070
mp 10916 10955 11071
mp 10875 10914 11072
mp 10819 10873 11073
= 9799 9813
+ 470 9835
= 9739 11076
+ 11076 0
= 9806 11078
imp 2235 11079
imp 11077 11080
= 9762 8
+ 9762 1
= 11083 11
imp 2235 11084
imp 11082 11085
all 11086
= 9783 8
+ 9783 20
= 11089 11
imp 211 11090
imp 11088 11091
all 11092
all 11093
spec 218 9799 370
spec 11094 1 11095
spec 11087 9813 11096
spec 11081 1943 11097
= 9739 0
+ 54 9746
+ 54 9738
= 11101 0
+ 571 7699
+ 473 11103
+ 513 11104
+ 223 11105
+ 470 11106
+ 51 11107
+ 1193 11108
+ 1192 11107
= 11110 9812
+ 2429 7709
+ 474 11112
+ 541 11113
+ 472 11114
+ 223 11115
+ 1201 11116
= 11117 9835
+ 51 11116
+ 1206 11119
= 11120 9839
imp 11118 11121
imp 643 11122
+ 3000 7729
+ 475 11124
+ 571 11125
+ 473 11126
+ 472 11127
+ 1213 11128
= 11129 8
+ 51 11128
+ 1218 11131
= 11132 657
imp 11130 11133
imp 643 11134
all 11135
+ 3001 7743
+ 476 11137
+ 2429 11138
+ 474 11139
+ 473 11140
+ 1226 11141
= 11142 8
+ 51 11141
+ 1231 11144
= 11145 241
imp 11143 11146
imp 662 11147
all 11148
all 11149
spec 1256 11107 1257
spec 11150 1 11151
spec 11136 9812 11152
spec 11123 0 11153
mp 643 11154 710
+ 1191 11106
= 11156 9811
+ 1200 11115
= 11158 9834
+ 51 11115
+ 1267 11160
= 11161 9897
imp 11159 11162
imp 643 11163
+ 1212 11127
= 11165 8
+ 51 11127
+ 1275 11167
= 11168 657
imp 11166 11169
imp 643 11170
all 11171
+ 1225 11140
= 11173 8
+ 51 11140
+ 1284 11175
= 11176 241
imp 11174 11177
imp 662 11178
all 11179
all 11180
spec 1301 11106 1302
spec 11181 1 11182
spec 11172 9811 11183
spec 11164 8 11184
mp 643 11185 710
+ 483 11105
= 11187 9810
+ 519 11114
= 11189 9833
+ 51 11114
+ 1312 11191
= 11192 9940
imp 11190 11193
imp 643 11194
+ 547 11126
= 11196 8
+ 51 11126
+ 1320 11198
= 11199 657
imp 11197 11200
imp 643 11201
all 11202
+ 577 11139
= 11204 8
+ 51 11139
+ 1329 11206
= 11207 241
imp 11205 11208
imp 662 11209
all 11210
all 11211
spec 1918 11105 1919
spec 11212 1 11213
spec 11203 9810 11214
spec 11195 20 11215
mp 643 11216 710
+ 482 11104
= 11218 9809
+ 518 11113
= 11220 9832
+ 58 11113
+ 776 11222
= 11223 9983
imp 11221 11224
imp 715 11225
+ 546 11125
= 11227 8
+ 58 11125
+ 784 11229
= 11230 555
imp 11228 11231
imp 715 11232
all 11233
+ 576 11138
= 11235 8
+ 58 11138
+ 793 11237
= 11238 241
imp 11236 11239
imp 733 11240
all 11241
all 11242
spec 6938 11104 6939
spec 11243 54 11244
spec 11234 9809 11245
spec 11226 104 11246
mp 715 11247 769
+ 481 11103
= 11249 9808
+ 517 11112
= 11251 9831
+ 51 11112
+ 821 11253
= 11254 10026
imp 11252 11255
imp 643 11256
+ 545 11124
= 11258 8
+ 51 11124
+ 829 11260
= 11261 657
imp 11259 11262
imp 643 11263
all 11264
+ 575 11137
= 11266 8
+ 51 11137
+ 838 11268
= 11269 241
imp 11267 11270
imp 662 11271
all 11272
all 11273
spec 1424 11103 1425
spec 11274 1 11275
spec 11265 9808 11276
spec 11257 119 11277
mp 643 11278 710
+ 58 7709
+ 866 11280
= 11281 10069
imp 8913 11282
imp 715 11283
+ 58 7729
+ 874 11285
= 11286 555
imp 8919 11287
imp 715 11288
all 11289
+ 58 7743
+ 883 11291
= 11292 241
imp 8926 11293
imp 733 11294
all 11295
all 11296
+ 1456 747
= 11298 241
imp 1455 11299
imp 733 11300
all 11301
all 11302
all 11303
spec 762 480 763
spec 11304 7699 11305
spec 11297 54 11306
spec 11290 7690 11307
spec 11284 231 11308
mp 715 11309 769
mp 8911 11310 8958
mp 11250 11279 11311
mp 11219 11248 11312
mp 11188 11217 11313
mp 11157 11186 11314
mp 11111 11155 11315
= 9746 11108
= 9738 0
= 11101 1590
imp 11318 11319
imp 1588 11320
= 9761 0
+ 54 9761
= 11323 11
imp 11322 11324
imp 1594 11325
all 11326
spec 1605 9746 1606
spec 11327 1193 11328
spec 11321 11108 11329
mp 1586 11330 1708
+ 571 3875
+ 473 11332
+ 472 11333
+ 223 11334
+ 470 11335
+ 51 11336
+ 11337 6783
+ 11336 6782
= 11339 11107
+ 2429 3886
+ 474 11341
+ 473 11342
+ 472 11343
+ 223 11344
+ 11345 6792
= 11346 11116
+ 51 11345
+ 11348 6801
= 11349 11119
imp 11347 11350
imp 643 11351
+ 3000 3900
+ 475 11353
+ 474 11354
+ 473 11355
+ 472 11356
+ 11357 6812
= 11358 8
+ 51 11357
+ 11360 6815
= 11361 657
imp 11359 11362
imp 643 11363
all 11364
+ 3001 3915
+ 476 11366
+ 475 11367
+ 474 11368
+ 473 11369
+ 11370 6826
= 11371 8
+ 51 11370
+ 11373 6829
= 11374 241
imp 11372 11375
imp 662 11376
all 11377
all 11378
+ 3041 9004
+ 477 11380
+ 476 11381
+ 475 11382
+ 474 11383
+ 11384 104
= 11385 8
+ 51 11384
+ 11387 603
= 11388 241
imp 11386 11389
imp 662 11390
all 11391
all 11392
all 11393
spec 691 11336 704
spec 11394 6782 11395
spec 11379 1 11396
spec 11365 11107 11397
spec 11352 0 11398
mp 643 11399 710
+ 11335 6781
= 11401 11106
+ 11344 6791
= 11403 11115
+ 51 11344
+ 11405 6845
= 11406 11160
imp 11404 11407
imp 643 11408
+ 11356 6811
= 11410 8
+ 51 11356
+ 11412 6853
= 11413 657
imp 11411 11414
imp 643 11415
all 11416
+ 11369 6825
= 11418 8
+ 51 11369
+ 11420 6861
= 11421 241
imp 11419 11422
imp 662 11423
all 11424
all 11425
+ 11383 104
= 11427 8
+ 51 11383
+ 11429 603
= 11430 241
imp 11428 11431
imp 662 11432
all 11433
all 11434
all 11435
spec 691 11335 704
spec 11436 6781 11437
spec 11426 1 11438
spec 11417 11106 11439
spec 11409 8 11440
mp 643 11441 710
+ 11334 6780
= 11443 11105
+ 11343 6790
= 11445 11114
+ 51 11343
+ 11447 6877
= 11448 11191
imp 11446 11449
imp 643 11450
+ 11355 6810
= 11452 8
+ 51 11355
+ 11454 6885
= 11455 657
imp 11453 11456
imp 643 11457
all 11458
+ 11368 6824
= 11460 8
+ 51 11368
+ 11462 6893
= 11463 241
imp 11461 11464
imp 662 11465
all 11466
all 11467
+ 11382 104
= 11469 8
+ 51 11382
+ 11471 603
= 11472 241
imp 11470 11473
imp 662 11474
all 11475
all 11476
all 11477
spec 691 11334 704
spec 11478 6780 11479
spec 11468 1 11480
spec 11459 11105 11481
spec 11451 20 11482
mp 643 11483 710
+ 11333 6779
= 11485 11104
+ 11342 6789
= 11487 11113
+ 51 11342
+ 11489 6909
= 11490 11222
imp 11488 11491
imp 715 11492
+ 11354 6809
= 11494 8
+ 51 11354
+ 11496 6917
= 11497 555
imp 11495 11498
imp 715 11499
all 11500
+ 11367 6823
= 11502 8
+ 51 11367
+ 11504 6925
= 11505 241
imp 11503 11506
imp 733 11507
all 11508
all 11509
+ 11381 104
= 11511 8
+ 51 11381
+ 11513 747
= 11514 241
imp 11512 11515
imp 733 11516
all 11517
all 11518
all 11519
spec 762 11333 763
spec 11520 6779 11521
spec 11510 54 11522
spec 11501 11104 11523
spec 11493 104 11524
mp 715 11525 769
+ 11332 6778
= 11527 11103
+ 11341 6788
= 11529 11112
+ 51 11341
+ 11531 6949
= 11532 11253
imp 11530 11533
imp 643 11534
+ 11353 6808
= 11536 8
+ 51 11353
+ 11538 6957
= 11539 657
imp 11537 11540
imp 643 11541
all 11542
+ 11366 6822
= 11544 8
+ 51 11366
+ 11546 6965
= 11547 241
imp 11545 11548
imp 662 11549
all 11550
all 11551
+ 11380 104
= 11553 8
+ 51 11380
+ 11555 603
= 11556 241
imp 11554 11557
imp 662 11558
all 11559
all 11560
all 11561
spec 691 11332 704
spec 11562 6778 11563
spec 11552 1 11564
spec 11543 11103 11565
spec 11535 119 11566
mp 643 11567 710
+ 58 3886
+ 11569 6981
= 11570 11280
imp 9185 11571
imp 503 11572
+ 58 3900
+ 11574 6989
= 11575 555
imp 9191 11576
imp 503 11577
all 11578
+ 58 3915
+ 11580 6997
= 11581 241
imp 9198 11582
imp 560 11583
all 11584
all 11585
+ 58 9004
+ 11587 603
= 11588 241
imp 9206 11589
imp 560 11590
all 11591
all 11592
all 11593
spec 619 3875 632
spec 11594 6777 11595
spec 11586 54 11596
spec 11579 7699 11597
spec 11573 231 11598
mp 503 11599 638
mp 9183 11600 9279
mp 11528 11568 11601
mp 11486 11526 11602
mp 11444 11484 11603
mp 11402 11442 11604
mp 11340 11400 11605
= 9745 11337
+ 470 11345
= 9737 11608
+ 11608 0
= 9738 11610
imp 7049 11611
imp 11609 11612
= 9760 8
= 9761 11
imp 7053 11615
imp 11614 11616
all 11617
= 9781 8
+ 9781 20
= 11620 11
imp 211 11621
imp 11619 11622
all 11623
all 11624
spec 218 9745 370
spec 11625 6533 11626
spec 11618 11337 11627
spec 11613 6783 11628
= 9737 0
+ 3881 10458
+ 3880 10457
= 11632 11336
+ 3891 10464
= 11634 11345
+ 3894 10467
= 11636 11348
imp 11635 11637
imp 643 11638
+ 3905 10474
= 11640 8
+ 3908 10477
= 11642 657
imp 11641 11643
imp 643 11644
all 11645
+ 3920 10485
= 11647 8
+ 3923 10488
= 11649 241
imp 11648 11650
imp 662 11651
all 11652
all 11653
spec 9019 10457 9020
spec 11654 1 11655
spec 11646 11336 11656
spec 11639 0 11657
mp 643 11658 710
+ 3879 10456
= 11660 11335
+ 3890 10463
= 11662 11344
+ 3939 10518
= 11664 11405
imp 11663 11665
imp 643 11666
+ 3904 10473
= 11668 8
+ 3946 10525
= 11670 657
imp 11669 11671
imp 643 11672
all 11673
+ 3919 10484
= 11675 8
+ 3954 10533
= 11677 241
imp 11676 11678
imp 662 11679
all 11680
all 11681
spec 9058 10456 9059
spec 11682 1 11683
spec 11674 11335 11684
spec 11667 8 11685
mp 643 11686 710
+ 3878 10455
= 11688 11334
+ 3889 10462
= 11690 11343
+ 3970 10560
= 11692 11447
imp 11691 11693
imp 643 11694
+ 3903 10472
= 11696 8
+ 3977 10567
= 11698 657
imp 11697 11699
imp 643 11700
all 11701
+ 3918 10483
= 11703 8
+ 3985 10575
= 11705 241
imp 11704 11706
imp 662 11707
all 11708
all 11709
spec 9097 10455 9098
spec 11710 1 11711
spec 11702 11334 11712
spec 11695 20 11713
mp 643 11714 710
+ 3877 10157
= 11716 11333
+ 3888 10166
= 11718 11342
+ 4001 10602
= 11720 11489
imp 11719 11721
imp 643 11722
+ 3902 10178
= 11724 8
+ 4008 10609
= 11726 657
imp 11725 11727
imp 643 11728
all 11729
+ 3917 10191
= 11731 8
+ 4016 10617
= 11733 241
imp 11732 11734
imp 662 11735
all 11736
all 11737
spec 9423 10157 9424
spec 11738 1 11739
spec 11730 11333 11740
spec 11723 104 11741
mp 643 11742 710
+ 3876 10156
= 11744 11332
+ 3887 10165
= 11746 11341
+ 4032 10355
= 11748 11531
imp 11747 11749
imp 643 11750
+ 3901 10177
= 11752 8
+ 4039 10362
= 11754 657
imp 11753 11755
imp 643 11756
all 11757
+ 3916 10190
= 11759 8
+ 4047 10370
= 11761 241
imp 11760 11762
imp 662 11763
all 11764
all 11765
spec 9175 10156 9176
spec 11766 1 11767
spec 11758 11332 11768
spec 11751 119 11769
mp 643 11770 710
+ 4063 10393
= 11772 11569
imp 9461 11773
imp 715 11774
+ 4070 10398
= 11776 555
imp 9467 11777
imp 715 11778
all 11779
+ 4078 10404
= 11781 241
imp 9474 11782
imp 733 11783
all 11784
all 11785
+ 9207 747
= 11787 241
imp 9206 11788
imp 733 11789
all 11790
all 11791
all 11792
spec 762 3875 763
spec 11793 491 11794
spec 11786 54 11795
spec 11780 3875 11796
spec 11775 231 11797
mp 715 11798 769
mp 9459 11799 9514
mp 11745 11771 11800
mp 11717 11743 11801
mp 11689 11715 11802
mp 11661 11687 11803
mp 11633 11659 11804
= 230 0
= 9737 9288
imp 11806 11807
imp 9521 11808
= 9760 11
imp 7366 11810
imp 9525 11811
all 11812
spec 9536 231 9537
spec 11813 3881 11814
spec 11809 10458 11815
mp 4160 11816 4295
mp 10692 11817 10804
subst 11630 11631 11337 11805 11818
mp 11607 11629 11819
mp 7048 11820 7556
subst 11318 11338 11108 11606 11821
mp 11317 11331 11822
subst 11102 11109 9813 11316 11823
spec 221 9746 370
subst 11099 11100 9813 11824 11825
mp 11075 11098 11826
mp 2217 11827 2290
subst 9807 10817 9813 11074 11828
subst 9807 9813 9798 10816 11829
mp 9804 9805 11830
intro 11831
mp 9759 9802 11832
+ 9749 0
= 11834 9737
imp 11835 86
all 11836
imp 11837 86
+ 9764 0
= 11839 9760
imp 11840 86
all 11841
imp 11842 86
+ 9760 8
= 9770 11844
imp 11845 86
all 11846
imp 11847 86
imp 6480 11848
imp 11843 11849
+ 10143 0
= 11851 9781
imp 11852 86
all 11853
imp 11854 86
+ 10145 0
+ 9781 8
= 11856 11857
imp 11858 86
all 11859
imp 11860 86
imp 100 11861
imp 11855 11862
all 11863
+ 9760 531
+ 11865 0
= 11866 104
imp 11867 86
all 11868
imp 11869 86
+ 11865 20
+ 11871 0
= 11872 127
imp 11873 86
all 11874
imp 11875 86
imp 100 11876
imp 11870 11877
all 11878
all 11879
spec 136 9797 370
spec 11880 9745 11881
spec 11864 362 11882
spec 11850 6533 11883
= 7482 230
imp 11885 86
all 11886
imp 11887 86
+ 9748 0
= 11889 378
imp 11890 86
all 11891
imp 11892 86
+ 9745 0
= 11894 381
imp 11895 86
all 11896
imp 11897 86
= 4213 8
imp 11899 86
all 11900
imp 11901 86
= 11839 9626
imp 11903 86
all 11904
imp 11905 86
imp 11902 11906
imp 11898 11907
+ 9737 0
= 11909 531
imp 11910 86
all 11911
imp 11912 86
+ 10444 0
= 11914 9639
imp 11915 86
all 11916
imp 11917 86
imp 100 11918
imp 11913 11919
all 11920
+ 9760 0
= 11922 104
imp 11923 86
all 11924
imp 11925 86
+ 9760 20
+ 11927 0
= 11928 127
imp 11929 86
all 11930
imp 11931 86
imp 100 11932
imp 11926 11933
all 11934
all 11935
spec 136 9796 370
spec 11936 361 11937
spec 11921 230 11938
spec 11908 231 11939
= 9796 361
= 11894 8
imp 11942 86
all 11943
imp 11944 86
imp 10454 11945
spec 102 9796 370
spec 11946 361 11947
mp 11941 11948 370
mp 11893 11940 11949
imp 7366 11902
spec 102 230 370
spec 11951 231 11952
mp 376 11953 370
mp 11888 11950 11954
mp 11838 11884 11955
mp 9727 11956 370
mp 9755 11833 11957
mp 9744 9747 11958
intro 11959
mp 9728 9736 11960
mp 9616 9723 11961
= 6717 378
imp 11963 86
all 11964
imp 11965 86
imp 11966 86
spec 6734 361 6735
+ 9749 378
s 11969
+ 11970 0
= 11971 11969
imp 11972 86
all 11973
imp 11974 86
+ 9797 361
spec 164 11976 370
+ 9737 6716
+ 11978 0
= 11979 11969
imp 11980 86
all 11981
imp 11982 86
= 11971 11978
imp 11984 86
all 11985
imp 11986 86
+ 9764 381
s 11988
+ 11989 0
+ 9760 6723
= 11990 11991
imp 11992 86
all 11993
imp 11994 86
+ 11991 0
= 11996 8
imp 11997 86
all 11998
imp 11999 86
= 11990 8
imp 12001 86
all 12002
imp 12003 86
imp 12000 12004
imp 11995 12005
+ 10143 531
s 12007
+ 12008 0
= 12009 20
imp 12010 86
all 12011
imp 12012 86
= 12009 8
imp 12014 86
all 12015
imp 12016 86
imp 100 12017
imp 12013 12018
all 12019
+ 9745 6759
s 11976
spec 117 12022 370
spec 12020 12021 12023
spec 12006 11976 12024
+ 12022 1
= 12026 12021
spec 11985 1 370
+ 11970 1
= 12029 0
= 0 11978
= 11978 0
+ 11337 6774
+ 11336 6773
= 12034 9812
+ 11345 6799
= 12036 9835
+ 11348 6803
= 12038 9839
imp 12037 12039
imp 643 12040
+ 3001 543
+ 476 12042
+ 475 12043
+ 571 12044
+ 473 12045
+ 472 12046
+ 11357 12047
= 12048 8
+ 51 12047
+ 11360 12050
= 12051 657
imp 12049 12052
imp 643 12053
all 12054
+ 3041 573
+ 477 12056
+ 476 12057
+ 2429 12058
+ 474 12059
+ 473 12060
+ 11370 12061
= 12062 8
+ 51 12061
+ 11373 12064
= 12065 241
imp 12063 12066
imp 662 12067
all 12068
all 12069
spec 11394 6773 11395
spec 12070 1 12071
spec 12055 9812 12072
spec 12041 0 12073
mp 643 12074 710
+ 11335 6772
= 12076 9811
+ 11344 6798
= 12078 9834
+ 11405 6847
= 12080 9897
imp 12079 12081
imp 643 12082
+ 11356 12046
= 12084 8
+ 51 12046
+ 11412 12086
= 12087 657
imp 12085 12088
imp 643 12089
all 12090
+ 11369 12060
= 12092 8
+ 51 12060
+ 11420 12094
= 12095 241
imp 12093 12096
imp 662 12097
all 12098
all 12099
spec 11436 6772 11437
spec 12100 1 12101
spec 12091 9811 12102
spec 12083 8 12103
mp 643 12104 710
+ 11334 6771
= 12106 9810
+ 11343 6797
= 12108 9833
+ 11447 6879
= 12110 9940
imp 12109 12111
imp 643 12112
+ 11355 12045
= 12114 8
+ 51 12045
+ 11454 12116
= 12117 657
imp 12115 12118
imp 643 12119
all 12120
+ 11368 12059
= 12122 8
+ 51 12059
+ 11462 12124
= 12125 241
imp 12123 12126
imp 662 12127
all 12128
all 12129
spec 11478 6771 11479
spec 12130 1 12131
spec 12121 9810 12132
spec 12113 20 12133
mp 643 12134 710
+ 11333 6770
= 12136 9809
+ 11342 6796
= 12138 9832
+ 11489 6911
= 12140 9983
imp 12139 12141
imp 715 12142
+ 11354 12044
= 12144 8
+ 58 12044
+ 11496 12146
= 12147 555
imp 12145 12148
imp 715 12149
all 12150
+ 11367 12058
= 12152 8
+ 58 12058
+ 11504 12154
= 12155 241
imp 12153 12156
imp 733 12157
all 12158
all 12159
spec 11520 6770 11521
spec 12160 54 12161
spec 12151 9809 12162
spec 12143 104 12163
mp 715 12164 769
+ 11332 6769
= 12166 9808
+ 11341 6795
= 12168 9831
+ 11531 6951
= 12170 10026
imp 12169 12171
imp 643 12172
+ 11353 12043
= 12174 8
+ 51 12043
+ 11538 12176
= 12177 657
imp 12175 12178
imp 643 12179
all 12180
+ 11366 12057
= 12182 8
+ 51 12057
+ 11546 12184
= 12185 241
imp 12183 12186
imp 662 12187
all 12188
all 12189
spec 11562 6769 11563
spec 12190 1 12191
spec 12181 9808 12192
spec 12173 119 12193
mp 643 12194 710
+ 3875 6768
= 12196 7690
+ 3886 6794
= 12198 7716
+ 11569 6983
= 12200 10069
imp 12199 12201
imp 503 12202
+ 3900 12042
= 12204 8
+ 51 12042
+ 11574 12206
= 12207 555
imp 12205 12208
imp 503 12209
all 12210
+ 3915 12056
= 12212 8
+ 51 12056
+ 11580 12214
= 12215 241
imp 12213 12216
imp 560 12217
all 12218
all 12219
spec 11594 6768 11595
spec 12220 54 12221
spec 12211 7690 12222
spec 12203 231 12223
mp 503 12224 638
+ 4094 7011
= 12226 8002
imp 7999 12227
imp 715 12228
+ 58 543
+ 4101 12230
= 12231 555
imp 8007 12232
imp 715 12233
all 12234
+ 58 573
+ 4109 12236
= 12237 241
imp 8015 12238
imp 733 12239
all 12240
all 12241
spec 9251 479 9252
spec 12242 54 12243
spec 12235 3014 12244
spec 12229 230 12245
mp 715 12246 769
mp 7997 12247 8068
mp 12197 12225 12248
mp 12167 12195 12249
mp 12137 12165 12250
mp 12107 12135 12251
mp 12077 12105 12252
mp 12035 12075 12253
= 6759 6774
= 11978 11610
imp 6776 12256
imp 11609 12257
= 6723 0
= 11991 11
imp 12259 12260
imp 11614 12261
all 12262
spec 11625 6759 11626
spec 12263 11337 12264
spec 12258 6774 12265
mp 11607 12266 11819
mp 12255 12267 7560
subst 12032 12033 9813 12254 12268
refl 12021
law 12270
subst 12031 12021 9813 12269 12271
= 12022 9813
= 11970 11076
= 12029 11078
imp 2235 12275
imp 12274 12276
= 11989 8
+ 11989 1
= 12279 11
imp 2235 12280
imp 12278 12281
all 12282
= 12008 8
+ 12008 20
= 12285 11
imp 211 12286
imp 12284 12287
all 12288
all 12289
spec 218 12022 370
spec 12290 1 12291
spec 12283 9813 12292
spec 12277 1943 12293
= 11970 0
+ 54 11976
+ 54 11969
= 12297 0
= 11976 11108
= 11969 0
= 12297 1590
imp 12300 12301
imp 1588 12302
= 11988 0
+ 54 11988
= 12305 11
imp 12304 12306
imp 1594 12307
all 12308
spec 1605 11976 1606
spec 12309 1193 12310
spec 12303 11108 12311
mp 1586 12312 1708
+ 9821 3881
+ 9820 3880
= 12315 11107
+ 9829 3891
= 12317 11116
+ 9837 3894
= 12319 11119
imp 12318 12320
imp 643 12321
+ 9847 3905
= 12323 8
+ 9850 3908
= 12325 657
imp 12324 12326
imp 643 12327
all 12328
+ 9860 3920
= 12330 8
+ 9863 3923
= 12332 241
imp 12331 12333
imp 662 12334
all 12335
all 12336
spec 9884 3880 9885
spec 12337 1 12338
spec 12329 11107 12339
spec 12322 0 12340
mp 643 12341 710
+ 9819 3879
= 12343 11106
+ 9828 3890
= 12345 11115
+ 9895 3939
= 12347 11160
imp 12346 12348
imp 643 12349
+ 9846 3904
= 12351 8
+ 9903 3946
= 12353 657
imp 12352 12354
imp 643 12355
all 12356
+ 9859 3919
= 12358 8
+ 9911 3954
= 12360 241
imp 12359 12361
imp 662 12362
all 12363
all 12364
spec 9927 3879 9928
spec 12365 1 12366
spec 12357 11106 12367
spec 12350 8 12368
mp 643 12369 710
+ 9818 3878
= 12371 11105
+ 9827 3889
= 12373 11114
+ 9938 3970
= 12375 11191
imp 12374 12376
imp 643 12377
+ 9845 3903
= 12379 8
+ 9946 3977
= 12381 657
imp 12380 12382
imp 643 12383
all 12384
+ 9858 3918
= 12386 8
+ 9954 3985
= 12388 241
imp 12387 12389
imp 662 12390
all 12391
all 12392
spec 9970 3878 9971
spec 12393 1 12394
spec 12385 11105 12395
spec 12378 20 12396
mp 643 12397 710
+ 9817 3877
= 12399 11104
+ 9826 3888
= 12401 11113
+ 9981 4001
= 12403 11222
imp 12402 12404
imp 503 12405
+ 9844 3902
= 12407 8
+ 9989 4008
= 12409 555
imp 12408 12410
imp 503 12411
all 12412
+ 9857 3917
= 12414 8
+ 9997 4016
= 12416 241
imp 12415 12417
imp 560 12418
all 12419
all 12420
spec 10013 3877 10014
spec 12421 54 12422
spec 12413 11104 12423
spec 12406 104 12424
mp 503 12425 638
+ 9816 3876
= 12427 11103
+ 9825 3887
= 12429 11112
+ 10024 4032
= 12431 11253
imp 12430 12432
imp 643 12433
+ 9843 3901
= 12435 8
+ 10032 4039
= 12437 657
imp 12436 12438
imp 643 12439
all 12440
+ 9856 3916
= 12442 8
+ 10040 4047
= 12444 241
imp 12443 12445
imp 662 12446
all 12447
all 12448
spec 10056 3876 10057
spec 12449 1 12450
spec 12441 11103 12451
spec 12434 119 12452
mp 643 12453 710
+ 10067 4063
= 12455 11280
imp 8306 12456
imp 503 12457
+ 10075 4070
= 12459 555
imp 8312 12460
imp 503 12461
all 12462
+ 10083 4078
= 12464 241
imp 8319 12465
imp 560 12466
all 12467
all 12468
spec 10097 3875 10098
spec 12469 54 12470
spec 12463 7699 12471
spec 12458 231 12472
mp 503 12473 638
mp 8304 12474 8371
mp 12428 12454 12475
mp 12400 12426 12476
mp 12372 12398 12477
mp 12344 12370 12478
mp 12316 12342 12479
= 11969 10134
imp 4161 12481
imp 10133 12482
= 11988 11
imp 4165 12484
imp 10138 12485
all 12486
spec 10150 361 10151
spec 12487 9821 12488
spec 12483 3881 12489
mp 10131 12490 10810
mp 4160 12491 4295
subst 12300 12314 11108 12480 12492
mp 12299 12313 12493
subst 12298 11109 9813 11316 12494
spec 221 11976 370
subst 12295 12296 9813 12495 12496
mp 12273 12294 12497
mp 2217 12498 2290
subst 12030 10817 9813 11074 12499
subst 12030 9813 12021 12272 12500
mp 12027 12028 12501
intro 12502
mp 11987 12025 12503
= 11909 9749
imp 12505 86
all 12506
imp 12507 86
= 11922 9764
imp 12509 86
all 12510
imp 12511 86
+ 9764 8
= 11996 12513
imp 12514 86
all 12515
imp 12516 86
imp 6728 12517
imp 12512 12518
+ 9781 0
= 12520 10143
imp 12521 86
all 12522
imp 12523 86
+ 11620 0
+ 10143 8
= 12525 12526
imp 12527 86
all 12528
imp 12529 86
imp 100 12530
imp 12524 12531
all 12532
+ 561 381
+ 12534 0
= 12535 104
imp 12536 86
all 12537
imp 12538 86
+ 12534 20
+ 12540 0
= 12541 127
imp 12542 86
all 12543
imp 12544 86
imp 100 12545
imp 12539 12546
all 12547
all 12548
spec 136 9745 370
spec 12549 9797 12550
spec 12533 6759 12551
spec 12519 361 12552
= 4213 9748
imp 12554 86
all 12555
imp 12556 86
= 2886 9745
imp 12558 86
all 12559
imp 12560 86
= 7482 8
imp 12562 86
all 12563
imp 12564 86
+ 9745 8
= 11922 12566
imp 12567 86
all 12568
imp 12569 86
imp 12565 12570
imp 12561 12571
+ 531 0
= 12573 9737
imp 12574 86
all 12575
imp 12576 86
+ 9531 0
+ 9737 8
= 12578 12579
imp 12580 86
all 12581
imp 12582 86
imp 100 12583
imp 12577 12584
all 12585
+ 561 0
= 12587 104
imp 12588 86
all 12589
imp 12590 86
+ 561 20
+ 12592 0
= 12593 127
imp 12594 86
all 12595
imp 12596 86
imp 100 12597
imp 12591 12598
all 12599
all 12600
spec 136 361 370
spec 12601 9796 12602
spec 12586 231 12603
spec 12572 230 12604
= 361 9796
spec 9675 9796 9676
= 0 9748
refl 9796
law 12609
subst 12608 9796 361 370 12610
mp 12606 12607 12611
mp 12557 12605 12612
= 231 230
imp 11806 12565
spec 102 231 370
spec 12615 230 12616
= 0 361
refl 230
law 12619
subst 12618 230 231 370 12620
mp 12614 12617 12621
mp 375 12613 12622
mp 12508 12553 12623
mp 11966 12624 370
mp 11983 12504 12625
mp 11975 11977 12626
intro 12627
mp 11967 11968 12628
mp 9719 11962 12629
mp 6534 9715 12630
mp 174 6532 12631
intro 12632
+ 119 230
= 12634 378
= 1 12634
imp 6574 12636
+ 6585 1
+ 231 361
= 12638 12639
imp 12640 86
all 12641
imp 12642 86
imp 12643 86
imp 6580 12644
imp 12645 86
imp 6580 12646
imp 12647 86
imp 12637 12648
imp 12649 86
= 8 12634
imp 6574 12651
= 6586 12639
imp 12653 86
all 12654
imp 12655 86
imp 12656 86
imp 6584 12657
imp 12658 86
imp 6580 12659
imp 12660 86
imp 12652 12661
imp 12662 86
= 20 12639
imp 6619 12664
= 281 531
imp 12666 86
all 12667
imp 12668 86
+ 6630 104
+ 230 378
= 12670 12671
imp 12672 86
all 12673
imp 12674 86
imp 12675 86
imp 12669 12676
imp 12677 86
imp 6625 12678
imp 12679 86
imp 12665 12680
imp 12681 86
= 0 12639
imp 6619 12683
= 6650 12671
imp 12685 86
all 12686
imp 12687 86
imp 12688 86
imp 6649 12689
imp 12690 86
imp 6625 12691
imp 12692 86
imp 12684 12693
imp 12694 86
imp 12695 211
imp 12682 12696
= 531 1
= 8 12671
imp 12698 12699
= 220 561
imp 12701 86
all 12702
imp 12703 86
= 152 561
imp 12705 86
all 12706
imp 12707 86
* 561 0
+ 12709 20
+ 361 381
= 12710 12711
imp 12712 86
all 12713
imp 12714 86
imp 12715 86
imp 12708 12716
imp 12717 86
imp 12704 12718
imp 12719 86
imp 12700 12720
imp 12721 86
= 0 12671
imp 12698 12723
= 10 561
imp 12725 86
all 12726
imp 12727 86
+ 12709 8
= 12729 12711
imp 12730 86
all 12731
imp 12732 86
imp 12733 86
imp 12728 12734
imp 12735 86
imp 12704 12736
imp 12737 86
imp 12724 12738
imp 12739 86
imp 12740 96
imp 12722 12741
all 12742
= 8 12711
imp 313 12744
+ 378 531
= 325 12746
imp 12747 86
all 12748
imp 12749 86
imp 12750 86
imp 323 12751
imp 12752 86
imp 319 12753
imp 12754 86
imp 12745 12755
imp 12756 86
= 0 12711
imp 313 12758
= 343 12746
imp 12760 86
all 12761
imp 12762 86
imp 12763 86
imp 342 12764
imp 12765 86
imp 319 12766
imp 12767 86
imp 12759 12768
imp 12769 86
imp 12770 96
imp 12757 12771
all 12772
all 12773
spec 359 12634 370
spec 12774 378 12775
spec 12743 8 12776
spec 12697 1 12777
mp 12663 12778 370
mp 12650 12779 370
intro 12780
+ 12639 0
= 12782 1
imp 12783 86
all 12784
imp 12785 86
= 5 12639
imp 12787 86
all 12788
imp 12789 86
spec 6713 12634 6714
s 12639
+ 12792 0
= 12793 1
imp 12794 86
all 12795
imp 12796 86
imp 12797 86
s 12671
+ 12799 0
= 12800 8
imp 12801 86
all 12802
imp 12803 86
imp 12804 86
= 11 12671
imp 12806 86
all 12807
imp 12808 86
imp 12805 12809
spec 208 12634 370
spec 12810 1 12811
= 220 12792
imp 12813 86
all 12814
imp 12815 86
= 220 12799
imp 12817 86
all 12818
imp 12819 86
imp 12804 255
imp 12820 12821
s 12634
spec 6758 12823 6760
spec 12822 1 12824
+ 54 12634
= 12826 12823
spec 12814 12634 370
+ 54 12639
= 12829 0
+ 541 6769
+ 472 12831
+ 223 12832
+ 470 12833
+ 51 12834
= 0 12792
= 12792 0
+ 541 6778
+ 472 12838
+ 223 12839
+ 470 12840
+ 51 12841
+ 1193 12842
+ 1192 12841
= 12844 12834
+ 571 6788
+ 473 12846
+ 472 12847
+ 223 12848
+ 1201 12849
+ 571 6795
+ 473 12851
+ 472 12852
+ 223 12853
= 12850 12854
+ 51 12849
+ 1206 12856
+ 51 12854
= 12857 12858
imp 12855 12859
imp 643 12860
+ 2429 6808
+ 474 12862
+ 473 12863
+ 472 12864
+ 1213 12865
= 12866 8
+ 51 12865
+ 1218 12868
= 12869 657
imp 12867 12870
imp 643 12871
all 12872
+ 3000 6822
+ 475 12874
+ 474 12875
+ 473 12876
+ 1226 12877
= 12878 8
+ 51 12877
+ 1231 12880
= 12881 241
imp 12879 12882
imp 662 12883
all 12884
all 12885
spec 1256 12841 1257
spec 12886 1 12887
spec 12873 12834 12888
spec 12861 0 12889
mp 643 12890 710
+ 1191 12840
= 12892 12833
+ 1200 12848
= 12894 12853
+ 51 12848
+ 1267 12896
+ 51 12853
= 12897 12898
imp 12895 12899
imp 643 12900
+ 1212 12864
= 12902 8
+ 51 12864
+ 1275 12904
= 12905 657
imp 12903 12906
imp 643 12907
all 12908
+ 1225 12876
= 12910 8
+ 51 12876
+ 1284 12912
= 12913 241
imp 12911 12914
imp 662 12915
all 12916
all 12917
spec 1301 12840 1302
spec 12918 1 12919
spec 12909 12833 12920
spec 12901 8 12921
mp 643 12922 710
+ 483 12839
= 12924 12832
+ 519 12847
= 12926 12852
+ 51 12847
+ 1312 12928
+ 51 12852
= 12929 12930
imp 12927 12931
imp 643 12932
+ 547 12863
= 12934 8
+ 51 12863
+ 1320 12936
= 12937 657
imp 12935 12938
imp 643 12939
all 12940
+ 577 12875
= 12942 8
+ 51 12875
+ 1329 12944
= 12945 241
imp 12943 12946
imp 662 12947
all 12948
all 12949
spec 1918 12839 1919
spec 12950 1 12951
spec 12941 12832 12952
spec 12933 20 12953
mp 643 12954 710
+ 482 12838
= 12956 12831
+ 518 12846
= 12958 12851
+ 51 12846
+ 776 12960
+ 51 12851
= 12961 12962
imp 12959 12963
imp 643 12964
+ 546 12862
= 12966 8
+ 51 12862
+ 784 12968
= 12969 657
imp 12967 12970
imp 643 12971
all 12972
+ 576 12874
= 12974 8
+ 51 12874
+ 793 12976
= 12977 241
imp 12975 12978
imp 662 12979
all 12980
all 12981
spec 1385 12838 1386
spec 12982 1 12983
spec 12973 12831 12984
spec 12965 104 12985
mp 643 12986 710
+ 58 6788
+ 821 12988
+ 58 6795
= 12989 12990
imp 6948 12991
imp 715 12992
+ 58 6808
+ 829 12994
= 12995 555
imp 6956 12996
imp 715 12997
all 12998
+ 58 6822
+ 838 13000
= 13001 241
imp 6964 13002
imp 733 13003
all 13004
all 13005
+ 1417 747
= 13007 241
imp 1416 13008
imp 733 13009
all 13010
all 13011
all 13012
spec 762 481 763
spec 13013 6778 13014
spec 13006 54 13015
spec 12999 6769 13016
spec 12993 119 13017
mp 715 13018 769
mp 6946 13019 7042
mp 12957 12987 13020
mp 12925 12955 13021
mp 12893 12923 13022
mp 12845 12891 13023
= 12634 12842
= 12639 0
= 12829 1590
imp 13026 13027
imp 1588 13028
= 12671 0
+ 54 12671
= 13031 11
imp 13030 13032
imp 1594 13033
all 13034
spec 1605 12634 1606
spec 13035 1193 13036
spec 13029 12842 13037
mp 1586 13038 1708
+ 541 492
+ 472 13040
+ 223 13041
+ 470 13042
+ 51 13043
+ 13044 7070
+ 13043 7069
= 13046 12841
+ 571 508
+ 473 13048
+ 472 13049
+ 223 13050
+ 13051 7079
= 13052 12849
+ 51 13051
+ 13054 7083
= 13055 12856
imp 13053 13056
imp 643 13057
+ 2429 536
+ 474 13059
+ 473 13060
+ 472 13061
+ 13062 7093
= 13063 8
+ 51 13062
+ 13065 7097
= 13066 657
imp 13064 13067
imp 643 13068
all 13069
+ 3000 566
+ 475 13071
+ 474 13072
+ 473 13073
+ 13074 7108
= 13075 8
+ 51 13074
+ 13077 7112
= 13078 241
imp 13076 13079
imp 662 13080
all 13081
all 13082
+ 3001 595
+ 476 13084
+ 475 13085
+ 474 13086
+ 13087 104
= 13088 8
+ 51 13087
+ 13090 603
= 13091 241
imp 13089 13092
imp 662 13093
all 13094
all 13095
all 13096
spec 691 13043 704
spec 13097 7069 13098
spec 13083 1 13099
spec 13070 12841 13100
spec 13058 0 13101
mp 643 13102 710
+ 13042 7068
= 13104 12840
+ 13050 7078
= 13106 12848
+ 51 13050
+ 13108 7143
= 13109 12896
imp 13107 13110
imp 643 13111
+ 13061 7092
= 13113 8
+ 51 13061
+ 13115 7151
= 13116 657
imp 13114 13117
imp 643 13118
all 13119
+ 13073 7107
= 13121 8
+ 51 13073
+ 13123 7160
= 13124 241
imp 13122 13125
imp 662 13126
all 13127
all 13128
+ 13086 104
= 13130 8
+ 51 13086
+ 13132 603
= 13133 241
imp 13131 13134
imp 662 13135
all 13136
all 13137
all 13138
spec 691 13042 704
spec 13139 7068 13140
spec 13129 1 13141
spec 13120 12840 13142
spec 13112 8 13143
mp 643 13144 710
+ 13041 7067
= 13146 12839
+ 13049 7077
= 13148 12847
+ 51 13049
+ 13150 7188
= 13151 12928
imp 13149 13152
imp 643 13153
+ 13060 7091
= 13155 8
+ 51 13060
+ 13157 7196
= 13158 657
imp 13156 13159
imp 643 13160
all 13161
+ 13072 7106
= 13163 8
+ 51 13072
+ 13165 7205
= 13166 241
imp 13164 13167
imp 662 13168
all 13169
all 13170
+ 13085 104
= 13172 8
+ 51 13085
+ 13174 603
= 13175 241
imp 13173 13176
imp 662 13177
all 13178
all 13179
all 13180
spec 691 13041 704
spec 13181 7067 13182
spec 13171 1 13183
spec 13162 12839 13184
spec 13154 20 13185
mp 643 13186 710
+ 13040 6779
= 13188 12838
+ 13048 6789
= 13190 12846
+ 51 13048
+ 13192 7233
= 13193 12960
imp 13191 13194
imp 643 13195
+ 13059 6809
= 13197 8
+ 51 13059
+ 13199 7241
= 13200 657
imp 13198 13201
imp 643 13202
all 13203
+ 13071 6823
= 13205 8
+ 51 13071
+ 13207 7250
= 13208 241
imp 13206 13209
imp 662 13210
all 13211
all 13212
+ 13084 104
= 13214 8
+ 51 13084
+ 13216 603
= 13217 241
imp 13215 13218
imp 662 13219
all 13220
all 13221
all 13222
spec 691 13040 704
spec 13223 6779 13224
spec 13213 1 13225
spec 13204 12838 13226
spec 13196 104 13227
mp 643 13228 710
+ 58 508
+ 13230 6949
= 13231 12988
imp 7274 13232
imp 503 13233
+ 58 536
+ 13235 6957
= 13236 555
imp 7280 13237
imp 503 13238
all 13239
+ 58 566
+ 13241 6965
= 13242 241
imp 7287 13243
imp 560 13244
all 13245
all 13246
+ 58 595
+ 13248 603
= 13249 241
imp 846 13250
imp 560 13251
all 13252
all 13253
all 13254
spec 619 492 632
spec 13255 6778 13256
spec 13247 54 13257
spec 13240 6778 13258
spec 13234 119 13259
mp 503 13260 638
mp 7272 13261 7356
mp 13189 13229 13262
mp 13147 13187 13263
mp 13105 13145 13264
mp 13047 13103 13265
= 119 13044
+ 470 13051
= 231 13268
+ 13268 0
= 12639 13270
imp 7366 13271
imp 13269 13272
= 12671 11
imp 4161 13274
imp 7375 13275
all 13276
+ 361 20
= 13278 11
imp 211 13279
imp 10699 13280
all 13281
all 13282
spec 218 119 370
spec 13283 230 13284
spec 13277 13044 13285
spec 13273 7070 13286
= 0 13268
= 13268 0
spec 6 119 370
+ 1 13043
+ 1 13051
= 13292 5
= 13051 0
+ 1 13042
+ 1 13050
= 13296 5
= 13050 0
+ 1 13041
+ 1 13049
= 13300 5
= 13049 0
+ 1 13040
+ 1 13048
= 13304 5
= 13048 0
+ 119 1
add0 119
law 13308
+ 119 492
+ 231 508
= 13311 2839
refl 13310
law 13313
subst 13312 492 1 1130 13314
= 13048 1134
spec 59 119 370
refl 13040
law 13318
subst 13316 541 119 13317 13319
subst 13306 13310 13307 13315 13320
subst 13306 13307 119 13309 13321
refl 13303
law 13323
subst 13305 13040 119 13322 13324
+ 0 13048
= 13049 13326
refl 13041
law 13328
subst 13327 472 1 1147 13329
subst 13302 13303 2363 13325 13330
subst 13302 2363 119 13290 13331
refl 13299
law 13333
subst 13301 13041 119 13332 13334
+ 0 13049
= 13050 13336
refl 13042
law 13338
subst 13337 223 1 1158 13339
subst 13298 13299 2363 13335 13340
subst 13298 2363 119 13290 13341
refl 13295
law 13343
subst 13297 13042 119 13342 13344
+ 0 13050
= 13051 13346
refl 13043
law 13348
subst 13347 470 1 1169 13349
subst 13294 13295 2363 13345 13350
subst 13294 2363 119 13290 13351
refl 13291
law 13353
subst 13293 13043 119 13352 13354
+ 0 13051
= 13268 13356
refl 13044
law 13358
subst 13357 51 1 1753 13359
subst 13289 13291 2363 13355 13360
subst 13289 2363 119 13290 13361
subst 13288 13044 119 13362 13359
mp 13267 13287 13363
mp 7362 13364 7554
subst 13026 13045 12842 13266 13365
mp 13025 13039 13366
subst 12830 12843 12835 13024 13367
spec 221 12634 370
subst 12837 12826 12835 13368 13369
refl 12823
law 13371
subst 12836 12823 12835 13370 13372
mp 1586 13038 7601
mp 13025 13374 13366
subst 12830 12843 12835 13024 13375
subst 12830 12835 12823 13373 13376
mp 12827 12828 13377
intro 13378
mp 12816 12825 13379
mp 12797 13380 370
mp 6740 6741 13381
intro 13382
mp 12798 12812 13383
mp 12790 12791 13384
= 220 12639
imp 13386 86
all 13387
imp 13388 86
imp 13389 86
spec 7620 12634 7621
+ 7643 12639
s 13392
+ 13393 0
= 13394 13392
imp 13395 86
all 13396
imp 13397 86
+ 4664 12634
spec 164 13399 370
+ 12639 381
+ 13401 54
+ 13402 0
= 13403 13392
imp 13404 86
all 13405
imp 13406 86
= 13394 13402
imp 13408 86
all 13409
imp 13410 86
+ 7664 12671
s 13412
+ 13413 0
+ 12671 531
+ 13415 54
= 13414 13416
imp 13417 86
all 13418
imp 13419 86
+ 13416 0
= 13421 8
imp 13422 86
all 13423
imp 13424 86
= 13414 8
imp 13426 86
all 13427
imp 13428 86
imp 13425 13429
imp 13420 13430
+ 561 1
+ 13432 12711
s 13433
+ 13434 0
= 13435 20
imp 13436 86
all 13437
imp 13438 86
= 13435 8
imp 13440 86
all 13441
imp 13442 86
imp 100 13443
imp 13439 13444
all 13445
+ 12634 378
+ 13447 54
s 13399
spec 117 13449 370
spec 13446 13448 13450
spec 13431 13399 13451
+ 13449 1
= 13453 13448
spec 13409 1 370
+ 13393 1
= 13456 0
+ 2429 3023
+ 474 13458
+ 541 13459
+ 472 13460
+ 223 13461
+ 470 13462
+ 51 13463
= 0 13402
= 13402 0
+ 2429 4305
+ 474 13467
+ 541 13468
+ 472 13469
+ 223 13470
+ 470 13471
+ 51 13472
+ 13473 1193
+ 13472 1192
= 13475 13463
+ 3000 4317
+ 475 13477
+ 571 13478
+ 473 13479
+ 472 13480
+ 223 13481
+ 13482 1201
+ 3000 3043
+ 475 13484
+ 571 13485
+ 473 13486
+ 472 13487
+ 223 13488
= 13483 13489
+ 51 13482
+ 13491 1206
+ 51 13489
= 13492 13493
imp 13490 13494
imp 643 13495
+ 3001 4332
+ 476 13497
+ 2429 13498
+ 474 13499
+ 473 13500
+ 472 13501
+ 13502 1213
= 13503 8
+ 51 13502
+ 13505 1218
= 13506 657
imp 13504 13507
imp 643 13508
all 13509
+ 3041 4348
+ 477 13511
+ 3000 13512
+ 475 13513
+ 474 13514
+ 473 13515
+ 13516 1226
= 13517 8
+ 51 13516
+ 13519 1231
= 13520 241
imp 13518 13521
imp 662 13522
all 13523
all 13524
+ 3074 5535
+ 504 13526
+ 3001 13527
+ 476 13528
+ 475 13529
+ 474 13530
+ 13531 104
= 13532 8
+ 51 13531
+ 13534 603
= 13535 241
imp 13533 13536
imp 662 13537
all 13538
all 13539
all 13540
spec 691 13472 704
spec 13541 1192 13542
spec 13525 1 13543
spec 13510 13463 13544
spec 13496 0 13545
mp 643 13546 710
+ 13471 1191
= 13548 13462
+ 13481 1200
= 13550 13488
+ 51 13481
+ 13552 1267
+ 51 13488
= 13553 13554
imp 13551 13555
imp 643 13556
+ 13501 1212
= 13558 8
+ 51 13501
+ 13560 1275
= 13561 657
imp 13559 13562
imp 643 13563
all 13564
+ 13515 1225
= 13566 8
+ 51 13515
+ 13568 1284
= 13569 241
imp 13567 13570
imp 662 13571
all 13572
all 13573
+ 13530 104
= 13575 8
+ 51 13530
+ 13577 603
= 13578 241
imp 13576 13579
imp 662 13580
all 13581
all 13582
all 13583
spec 691 13471 704
spec 13584 1191 13585
spec 13574 1 13586
spec 13565 13462 13587
spec 13557 8 13588
mp 643 13589 710
+ 13470 483
= 13591 13461
+ 13480 519
= 13593 13487
+ 51 13480
+ 13595 1312
+ 51 13487
= 13596 13597
imp 13594 13598
imp 643 13599
+ 13500 547
= 13601 8
+ 51 13500
+ 13603 1320
= 13604 657
imp 13602 13605
imp 643 13606
all 13607
+ 13514 577
= 13609 8
+ 51 13514
+ 13611 1329
= 13612 241
imp 13610 13613
imp 662 13614
all 13615
all 13616
+ 13529 104
= 13618 8
+ 51 13529
+ 13620 603
= 13621 241
imp 13619 13622
imp 662 13623
all 13624
all 13625
all 13626
spec 691 13470 704
spec 13627 483 13628
spec 13617 1 13629
spec 13608 13461 13630
spec 13600 20 13631
mp 643 13632 710
+ 13469 482
= 13634 13460
+ 13479 518
= 13636 13486
+ 51 13479
+ 13638 776
+ 51 13486
= 13639 13640
imp 13637 13641
imp 643 13642
+ 13499 546
= 13644 8
+ 51 13499
+ 13646 784
= 13647 657
imp 13645 13648
imp 643 13649
all 13650
+ 13513 576
= 13652 8
+ 51 13513
+ 13654 793
= 13655 241
imp 13653 13656
imp 662 13657
all 13658
all 13659
+ 13528 104
= 13661 8
+ 51 13528
+ 13663 603
= 13664 241
imp 13662 13665
imp 662 13666
all 13667
all 13668
all 13669
spec 691 13469 704
spec 13670 482 13671
spec 13660 1 13672
spec 13651 13460 13673
spec 13643 104 13674
mp 643 13675 710
+ 13468 481
= 13677 13459
+ 13478 517
= 13679 13485
+ 58 13478
+ 13681 821
+ 58 13485
= 13682 13683
imp 13680 13684
imp 503 13685
+ 13498 545
= 13687 8
+ 58 13498
+ 13689 829
= 13690 555
imp 13688 13691
imp 503 13692
all 13693
+ 13512 575
= 13695 8
+ 58 13512
+ 13697 838
= 13698 241
imp 13696 13699
imp 560 13700
all 13701
all 13702
+ 13527 104
= 13704 8
+ 58 13527
+ 13706 603
= 13707 241
imp 13705 13708
imp 560 13709
all 13710
all 13711
all 13712
spec 619 13468 632
spec 13713 481 13714
spec 13703 54 13715
spec 13694 13459 13716
spec 13686 119 13717
mp 503 13718 638
+ 13467 480
= 13720 13458
+ 13477 516
= 13722 13484
+ 51 13477
+ 13724 866
+ 51 13484
= 13725 13726
imp 13723 13727
imp 643 13728
+ 13497 544
= 13730 8
+ 51 13497
+ 13732 874
= 13733 657
imp 13731 13734
imp 643 13735
all 13736
+ 13511 574
= 13738 8
+ 51 13511
+ 13740 883
= 13741 241
imp 13739 13742
imp 662 13743
all 13744
all 13745
+ 13526 104
= 13747 8
+ 51 13526
+ 13749 603
= 13750 241
imp 13748 13751
imp 662 13752
all 13753
all 13754
all 13755
spec 691 13467 704
spec 13756 480 13757
spec 13746 1 13758
spec 13737 13458 13759
spec 13729 231 13760
mp 643 13761 710
+ 4305 479
= 13763 3023
+ 4317 515
= 13765 3043
+ 58 4317
+ 13767 911
+ 58 3043
= 13768 13769
imp 13766 13770
imp 503 13771
+ 4332 543
= 13773 8
+ 58 4332
+ 13775 919
= 13776 555
imp 13774 13777
imp 503 13778
all 13779
+ 4348 573
= 13781 8
+ 58 4348
+ 13783 928
= 13784 241
imp 13782 13785
imp 560 13786
all 13787
all 13788
+ 58 5535
+ 13790 603
= 13791 241
imp 5780 13792
imp 560 13793
all 13794
all 13795
all 13796
spec 619 4305 632
spec 13797 479 13798
spec 13789 54 13799
spec 13780 3023 13800
spec 13772 230 13801
mp 503 13802 638
+ 4304 478
= 13804 3022
+ 4316 514
= 13806 3042
+ 4559 956
= 13808 3422
imp 13807 13809
imp 643 13810
+ 4331 542
= 13812 8
+ 4566 964
= 13814 657
imp 13813 13815
imp 643 13816
all 13817
+ 4347 572
= 13819 8
+ 4574 973
= 13821 241
imp 13820 13822
imp 662 13823
all 13824
all 13825
+ 5820 603
= 13827 241
imp 5819 13828
imp 662 13829
all 13830
all 13831
all 13832
spec 691 4304 704
spec 13833 478 13834
spec 13826 1 13835
spec 13818 3022 13836
spec 13811 361 13837
mp 643 13838 710
+ 4586 997
= 13840 3463
imp 715 13841
imp 503 13842
= 13840 555
imp 1002 13844
imp 503 13845
all 13846
= 13840 241
imp 1002 13848
imp 560 13849
all 13850
all 13851
spec 5853 54 5854
spec 13852 54 13853
spec 13847 54 13854
spec 13843 378 13855
mp 503 13856 638
mp 715 13857 769
mp 13805 13839 13858
mp 13764 13803 13859
mp 13721 13762 13860
mp 13678 13719 13861
mp 13635 13676 13862
mp 13592 13633 13863
mp 13549 13590 13864
mp 13476 13547 13865
= 13447 13473
+ 470 13482
= 13401 13868
+ 13868 0
= 13402 13870
imp 1611 13871
imp 13869 13872
= 13415 8
= 13416 11
imp 1611 13875
imp 13874 13876
all 13877
+ 12711 561
= 13879 8
+ 13879 20
= 13881 11
imp 211 13882
imp 13880 13883
all 13884
all 13885
spec 218 13447 370
spec 13886 54 13887
spec 13878 13473 13888
spec 13873 1193 13889
= 13401 0
+ 12842 4312
+ 12841 4311
= 13893 13472
+ 12849 4323
= 13895 13482
+ 12856 4326
= 13897 13491
imp 13896 13898
imp 643 13899
+ 12865 4338
= 13901 8
+ 12868 4341
= 13903 657
imp 13902 13904
imp 643 13905
all 13906
+ 12877 4354
= 13908 8
+ 12880 4357
= 13910 241
imp 13909 13911
imp 662 13912
all 13913
all 13914
+ 3001 8126
+ 476 13916
+ 475 13917
+ 474 13918
+ 13919 104
= 13920 8
+ 51 13919
+ 13922 603
= 13923 241
imp 13921 13924
imp 662 13925
all 13926
all 13927
all 13928
spec 691 12841 704
spec 13929 4311 13930
spec 13915 1 13931
spec 13907 13472 13932
spec 13900 0 13933
mp 643 13934 710
+ 12840 4310
= 13936 13471
+ 12848 4322
= 13938 13481
+ 12896 4373
= 13940 13552
imp 13939 13941
imp 643 13942
+ 12864 4337
= 13944 8
+ 12904 4380
= 13946 657
imp 13945 13947
imp 643 13948
all 13949
+ 12876 4353
= 13951 8
+ 12912 4388
= 13953 241
imp 13952 13954
imp 662 13955
all 13956
all 13957
+ 13918 104
= 13959 8
+ 51 13918
+ 13961 603
= 13962 241
imp 13960 13963
imp 662 13964
all 13965
all 13966
all 13967
spec 691 12840 704
spec 13968 4310 13969
spec 13958 1 13970
spec 13950 13471 13971
spec 13943 8 13972
mp 643 13973 710
+ 12839 4309
= 13975 13470
+ 12847 4321
= 13977 13480
+ 12928 4404
= 13979 13595
imp 13978 13980
imp 643 13981
+ 12863 4336
= 13983 8
+ 12936 4411
= 13985 657
imp 13984 13986
imp 643 13987
all 13988
+ 12875 4352
= 13990 8
+ 12944 4419
= 13992 241
imp 13991 13993
imp 662 13994
all 13995
all 13996
+ 13917 104
= 13998 8
+ 51 13917
+ 14000 603
= 14001 241
imp 13999 14002
imp 662 14003
all 14004
all 14005
all 14006
spec 691 12839 704
spec 14007 4309 14008
spec 13997 1 14009
spec 13989 13470 14010
spec 13982 20 14011
mp 643 14012 710
+ 12838 4308
= 14014 13469
+ 12846 4320
= 14016 13479
+ 12960 4435
= 14018 13638
imp 14017 14019
imp 643 14020
+ 12862 4335
= 14022 8
+ 12968 4442
= 14024 657
imp 14023 14025
imp 643 14026
all 14027
+ 12874 4351
= 14029 8
+ 12976 4450
= 14031 241
imp 14030 14032
imp 662 14033
all 14034
all 14035
+ 13916 104
= 14037 8
+ 51 13916
+ 14039 603
= 14040 241
imp 14038 14041
imp 662 14042
all 14043
all 14044
all 14045
spec 691 12838 704
spec 14046 4308 14047
spec 14036 1 14048
spec 14028 13469 14049
spec 14021 104 14050
mp 643 14051 710
+ 6778 4307
= 14053 13468
+ 6788 4319
= 14055 13478
+ 12988 4466
= 14057 13681
imp 14056 14058
imp 503 14059
+ 6808 4334
= 14061 8
+ 12994 4473
= 14063 555
imp 14062 14064
imp 503 14065
all 14066
+ 6822 4350
= 14068 8
+ 13000 4481
= 14070 241
imp 14069 14071
imp 560 14072
all 14073
all 14074
+ 58 8126
+ 14076 603
= 14077 241
imp 8288 14078
imp 560 14079
all 14080
all 14081
all 14082
spec 619 6778 632
spec 14083 4307 14084
spec 14075 54 14085
spec 14067 13468 14086
spec 14060 119 14087
mp 503 14088 638
+ 6777 4306
= 14090 13467
+ 6787 4318
= 14092 13477
+ 6981 4497
= 14094 13724
imp 14093 14095
imp 643 14096
+ 6807 4333
= 14098 8
+ 6989 4504
= 14100 657
imp 14099 14101
imp 643 14102
all 14103
+ 6821 4349
= 14105 8
+ 6997 4512
= 14107 241
imp 14106 14108
imp 662 14109
all 14110
all 14111
spec 8335 4306 8336
spec 14112 1 14113
spec 14104 13467 14114
spec 14097 231 14115
mp 643 14116 710
+ 7009 4528
= 14118 13767
imp 6067 14119
imp 503 14120
+ 7015 4535
= 14122 555
imp 6073 14123
imp 503 14124
all 14125
+ 7021 4543
= 14127 241
imp 6080 14128
imp 560 14129
all 14130
all 14131
spec 8364 4305 8365
spec 14132 54 14133
spec 14126 4305 14134
spec 14121 230 14135
mp 503 14136 638
mp 6065 14137 6147
mp 14091 14117 14138
mp 14054 14089 14139
mp 14015 14052 14140
mp 13976 14013 14141
mp 13937 13974 14142
mp 13894 13935 14143
+ 470 12849
= 12639 14145
+ 14145 0
= 13401 14147
imp 4165 14148
imp 14146 14149
= 12671 8
= 13415 11
imp 4618 14152
imp 14151 14153
all 14154
= 12711 8
+ 12711 20
= 14157 11
imp 211 14158
imp 14156 14159
all 14160
all 14161
spec 218 12634 370
spec 14162 378 14163
spec 14155 12842 14164
spec 14150 4312 14165
mp 13025 14166 13366
mp 4614 14167 4753
subst 13891 13892 13473 14144 14168
mp 13867 13890 14169
mp 1586 14170 7601
subst 13466 13474 13464 13866 14171
refl 13448
law 14173
subst 13465 13448 13464 14172 14174
+ 13464 1943
+ 13463 496
= 14177 13463
+ 13489 512
= 14179 13489
+ 13493 1949
= 14181 13493
imp 14180 14182
imp 643 14183
+ 3001 3076
+ 476 14185
+ 2429 14186
+ 474 14187
+ 473 14188
+ 472 14189
+ 14190 540
= 14191 8
+ 51 14190
+ 14193 1956
= 14194 657
imp 14192 14195
imp 643 14196
all 14197
+ 3041 3101
+ 477 14199
+ 3000 14200
+ 475 14201
+ 474 14202
+ 473 14203
+ 14204 570
= 14205 8
+ 51 14204
+ 14207 1964
= 14208 241
imp 14206 14209
imp 662 14210
all 14211
all 14212
+ 562 4820
+ 3074 14214
+ 504 14215
+ 3001 14216
+ 476 14217
+ 475 14218
+ 474 14219
+ 14220 104
= 14221 8
+ 51 14220
+ 14223 603
= 14224 241
imp 14222 14225
imp 662 14226
all 14227
all 14228
all 14229
spec 691 13463 704
spec 14230 496 14231
spec 14213 1 14232
spec 14198 13463 14233
spec 14184 0 14234
mp 643 14235 710
+ 13462 495
= 14237 13462
+ 13488 511
= 14239 13488
+ 13554 646
= 14241 13554
imp 14240 14242
imp 643 14243
+ 14189 539
= 14245 8
+ 51 14189
+ 14247 654
= 14248 657
imp 14246 14249
imp 643 14250
all 14251
+ 14203 569
= 14253 8
+ 51 14203
+ 14255 665
= 14256 241
imp 14254 14257
imp 662 14258
all 14259
all 14260
+ 14219 104
= 14262 8
+ 51 14219
+ 14264 603
= 14265 241
imp 14263 14266
imp 662 14267
all 14268
all 14269
all 14270
spec 691 13462 704
spec 14271 495 14272
spec 14261 1 14273
spec 14252 13462 14274
spec 14244 8 14275
mp 643 14276 710
+ 13461 494
= 14278 13461
+ 13487 510
= 14280 13487
+ 13597 718
= 14282 13597
imp 14281 14283
imp 643 14284
+ 14188 538
= 14286 8
+ 51 14188
+ 14288 726
= 14289 657
imp 14287 14290
imp 643 14291
all 14292
+ 14202 568
= 14294 8
+ 51 14202
+ 14296 736
= 14297 241
imp 14295 14298
imp 662 14299
all 14300
all 14301
+ 14218 104
= 14303 8
+ 51 14218
+ 14305 603
= 14306 241
imp 14304 14307
imp 662 14308
all 14309
all 14310
all 14311
spec 691 13461 704
spec 14312 494 14313
spec 14302 1 14314
spec 14293 13461 14315
spec 14285 20 14316
mp 643 14317 710
+ 13460 493
= 14319 13460
+ 13486 509
= 14321 13486
+ 13640 775
= 14323 13640
imp 14322 14324
imp 643 14325
+ 14187 537
= 14327 8
+ 51 14187
+ 14329 783
= 14330 657
imp 14328 14331
imp 643 14332
all 14333
+ 14201 567
= 14335 8
+ 51 14201
+ 14337 792
= 14338 241
imp 14336 14339
imp 662 14340
all 14341
all 14342
+ 14217 104
= 14344 8
+ 51 14217
+ 14346 603
= 14347 241
imp 14345 14348
imp 662 14349
all 14350
all 14351
all 14352
spec 691 13460 704
spec 14353 493 14354
spec 14343 1 14355
spec 14334 13460 14356
spec 14326 104 14357
mp 643 14358 710
+ 13459 492
= 14360 13459
+ 13485 508
= 14362 13485
+ 13683 820
= 14364 13683
imp 14363 14365
imp 503 14366
+ 14186 536
= 14368 8
+ 58 14186
+ 14370 828
= 14371 555
imp 14369 14372
imp 503 14373
all 14374
+ 14200 566
= 14376 8
+ 58 14200
+ 14378 837
= 14379 241
imp 14377 14380
imp 560 14381
all 14382
all 14383
+ 14216 104
= 14385 8
+ 58 14216
+ 14387 603
= 14388 241
imp 14386 14389
imp 560 14390
all 14391
all 14392
all 14393
spec 619 13459 632
spec 14394 492 14395
spec 14384 54 14396
spec 14375 13459 14397
spec 14367 119 14398
mp 503 14399 638
+ 13458 491
= 14401 13458
+ 13484 507
= 14403 13484
+ 13726 865
= 14405 13726
imp 14404 14406
imp 643 14407
+ 14185 535
= 14409 8
+ 51 14185
+ 14411 873
= 14412 657
imp 14410 14413
imp 643 14414
all 14415
+ 14199 565
= 14417 8
+ 51 14199
+ 14419 882
= 14420 241
imp 14418 14421
imp 662 14422
all 14423
all 14424
+ 14215 104
= 14426 8
+ 51 14215
+ 14428 603
= 14429 241
imp 14427 14430
imp 662 14431
all 14432
all 14433
all 14434
spec 691 13458 704
spec 14435 491 14436
spec 14425 1 14437
spec 14416 13458 14438
spec 14408 231 14439
mp 643 14440 710
+ 3023 490
= 14442 3023
+ 3043 506
= 14444 3043
+ 13769 910
= 14446 13769
imp 14445 14447
imp 503 14448
+ 3076 534
= 14450 8
+ 58 3076
+ 14452 918
= 14453 555
imp 14451 14454
imp 503 14455
all 14456
+ 3101 564
= 14458 8
+ 58 3101
+ 14460 927
= 14461 241
imp 14459 14462
imp 560 14463
all 14464
all 14465
+ 14214 104
= 14467 8
+ 58 14214
+ 14469 603
= 14470 241
imp 14468 14471
imp 560 14472
all 14473
all 14474
all 14475
spec 619 3023 632
spec 14476 490 14477
spec 14466 54 14478
spec 14457 3023 14479
spec 14449 230 14480
mp 503 14481 638
+ 3022 489
= 14483 3022
+ 3042 505
= 14485 3042
+ 3422 955
= 14487 3422
imp 14486 14488
imp 643 14489
+ 3075 533
= 14491 8
+ 3431 963
= 14493 657
imp 14492 14494
imp 643 14495
all 14496
+ 3100 563
= 14498 8
+ 3440 972
= 14500 241
imp 14499 14501
imp 662 14502
all 14503
all 14504
+ 51 4820
+ 14506 603
= 14507 241
imp 5123 14508
imp 662 14509
all 14510
all 14511
all 14512
spec 691 3022 704
spec 14513 489 14514
spec 14505 1 14515
spec 14497 3022 14516
spec 14490 361 14517
mp 643 14518 710
+ 3463 996
= 14520 3463
imp 503 14521
imp 503 14522
= 14520 555
imp 1552 14524
imp 503 14525
all 14526
= 14520 241
imp 1552 14528
imp 560 14529
all 14530
all 14531
spec 5157 1 5158
spec 14532 54 14533
spec 14527 54 14534
spec 14523 378 14535
mp 503 14536 638
mp 503 14537 638
mp 14484 14519 14538
mp 14443 14482 14539
mp 14402 14441 14540
mp 14361 14400 14541
mp 14320 14359 14542
mp 14279 14318 14543
mp 14238 14277 14544
mp 14178 14236 14545
= 13449 13464
+ 470 13489
= 13393 14548
+ 14548 0
= 13456 14550
imp 2235 14551
imp 14549 14552
= 13413 8
+ 13413 1
= 14555 11
imp 2235 14556
imp 14554 14557
all 14558
= 13434 8
+ 13434 20
= 14561 11
imp 211 14562
imp 14560 14563
all 14564
all 14565
spec 218 13449 370
spec 14566 1 14567
spec 14559 13464 14568
spec 14553 1943 14569
= 13393 0
+ 54 13399
+ 54 13392
= 14573 0
+ 1193 13473
+ 1192 13472
= 14576 13463
+ 1201 13482
= 14578 13489
+ 1206 13491
= 14580 13493
imp 14579 14581
imp 643 14582
+ 1213 13502
= 14584 8
+ 1218 13505
= 14586 657
imp 14585 14587
imp 643 14588
all 14589
+ 1226 13516
= 14591 8
+ 1231 13519
= 14593 241
imp 14592 14594
imp 662 14595
all 14596
all 14597
spec 1256 13472 1257
spec 14598 1 14599
spec 14590 13463 14600
spec 14583 0 14601
mp 643 14602 710
+ 1191 13471
= 14604 13462
+ 1200 13481
= 14606 13488
+ 1267 13552
= 14608 13554
imp 14607 14609
imp 643 14610
+ 1212 13501
= 14612 8
+ 1275 13560
= 14614 657
imp 14613 14615
imp 643 14616
all 14617
+ 1225 13515
= 14619 8
+ 1284 13568
= 14621 241
imp 14620 14622
imp 662 14623
all 14624
all 14625
spec 1301 13471 1302
spec 14626 1 14627
spec 14618 13462 14628
spec 14611 8 14629
mp 643 14630 710
+ 483 13470
= 14632 13461
+ 519 13480
= 14634 13487
+ 1312 13595
= 14636 13597
imp 14635 14637
imp 643 14638
+ 547 13500
= 14640 8
+ 1320 13603
= 14642 657
imp 14641 14643
imp 643 14644
all 14645
+ 577 13514
= 14647 8
+ 1329 13611
= 14649 241
imp 14648 14650
imp 662 14651
all 14652
all 14653
spec 1918 13470 1919
spec 14654 1 14655
spec 14646 13461 14656
spec 14639 20 14657
mp 643 14658 710
+ 482 13469
= 14660 13460
+ 518 13479
= 14662 13486
+ 776 13638
= 14664 13640
imp 14663 14665
imp 643 14666
+ 546 13499
= 14668 8
+ 784 13646
= 14670 657
imp 14669 14671
imp 643 14672
all 14673
+ 576 13513
= 14675 8
+ 793 13654
= 14677 241
imp 14676 14678
imp 662 14679
all 14680
all 14681
spec 1385 13469 1386
spec 14682 1 14683
spec 14674 13460 14684
spec 14667 104 14685
mp 643 14686 710
+ 481 13468
= 14688 13459
+ 517 13478
= 14690 13485
+ 821 13681
= 14692 13683
imp 14691 14693
imp 715 14694
+ 545 13498
= 14696 8
+ 829 13689
= 14698 555
imp 14697 14699
imp 715 14700
all 14701
+ 575 13512
= 14703 8
+ 838 13697
= 14705 241
imp 14704 14706
imp 733 14707
all 14708
all 14709
spec 13013 13468 13014
spec 14710 54 14711
spec 14702 13459 14712
spec 14695 119 14713
mp 715 14714 769
+ 480 13467
= 14716 13458
+ 516 13477
= 14718 13484
+ 866 13724
= 14720 13726
imp 14719 14721
imp 643 14722
+ 544 13497
= 14724 8
+ 874 13732
= 14726 657
imp 14725 14727
imp 643 14728
all 14729
+ 574 13511
= 14731 8
+ 883 13740
= 14733 241
imp 14732 14734
imp 662 14735
all 14736
all 14737
spec 1463 13467 1464
spec 14738 1 14739
spec 14730 13458 14740
spec 14723 231 14741
mp 643 14742 710
+ 911 13767
= 14744 13769
imp 4527 14745
imp 715 14746
+ 919 13775
= 14748 555
imp 4534 14749
imp 715 14750
all 14751
+ 928 13783
= 14753 241
imp 4542 14754
imp 733 14755
all 14756
all 14757
spec 7034 4305 7035
spec 14758 54 14759
spec 14752 3023 14760
spec 14747 230 14761
mp 715 14762 769
mp 4525 14763 4606
mp 14717 14743 14764
mp 14689 14715 14765
mp 14661 14687 14766
mp 14633 14659 14767
mp 14605 14631 14768
mp 14577 14603 14769
= 13399 13473
= 13392 0
= 14573 1590
imp 14772 14773
imp 1588 14774
= 13412 0
+ 54 13412
= 14777 11
imp 14776 14778
imp 1594 14779
all 14780
spec 1605 13399 1606
spec 14781 1193 14782
spec 14775 13473 14783
mp 1586 14784 1708
+ 4312 12842
+ 4311 12841
= 14787 13472
+ 4323 12849
= 14789 13482
+ 4326 12856
= 14791 13491
imp 14790 14792
imp 643 14793
+ 4338 12865
= 14795 8
+ 4341 12868
= 14797 657
imp 14796 14798
imp 643 14799
all 14800
+ 4354 12877
= 14802 8
+ 4357 12880
= 14804 241
imp 14803 14805
imp 662 14806
all 14807
all 14808
spec 5551 12841 5552
spec 14809 1 14810
spec 14801 13472 14811
spec 14794 0 14812
mp 643 14813 710
+ 4310 12840
= 14815 13471
+ 4322 12848
= 14817 13481
+ 4373 12896
= 14819 13552
imp 14818 14820
imp 643 14821
+ 4337 12864
= 14823 8
+ 4380 12904
= 14825 657
imp 14824 14826
imp 643 14827
all 14828
+ 4353 12876
= 14830 8
+ 4388 12912
= 14832 241
imp 14831 14833
imp 662 14834
all 14835
all 14836
+ 5586 603
= 14838 241
imp 5585 14839
imp 662 14840
all 14841
all 14842
all 14843
spec 691 4310 704
spec 14844 12840 14845
spec 14837 1 14846
spec 14829 13471 14847
spec 14822 8 14848
mp 643 14849 710
+ 4309 12839
= 14851 13470
+ 4321 12847
= 14853 13480
+ 4404 12928
= 14855 13595
imp 14854 14856
imp 643 14857
+ 4336 12863
= 14859 8
+ 4411 12936
= 14861 657
imp 14860 14862
imp 643 14863
all 14864
+ 4352 12875
= 14866 8
+ 4419 12944
= 14868 241
imp 14867 14869
imp 662 14870
all 14871
all 14872
spec 5632 12839 5633
spec 14873 1 14874
spec 14865 13470 14875
spec 14858 20 14876
mp 643 14877 710
+ 4308 12838
= 14879 13469
+ 4320 12846
= 14881 13479
+ 4435 12960
= 14883 13638
imp 14882 14884
imp 643 14885
+ 4335 12862
= 14887 8
+ 4442 12968
= 14889 657
imp 14888 14890
imp 643 14891
all 14892
+ 4351 12874
= 14894 8
+ 4450 12976
= 14896 241
imp 14895 14897
imp 662 14898
all 14899
all 14900
spec 5671 12838 5672
spec 14901 1 14902
spec 14893 13469 14903
spec 14886 104 14904
mp 643 14905 710
+ 4307 6778
= 14907 13468
+ 4319 6788
= 14909 13478
+ 4466 12988
= 14911 13681
imp 14910 14912
imp 715 14913
+ 4334 6808
= 14915 8
+ 4473 12994
= 14917 555
imp 14916 14918
imp 715 14919
all 14920
+ 4350 6822
= 14922 8
+ 4481 13000
= 14924 241
imp 14923 14925
imp 733 14926
all 14927
all 14928
+ 5703 747
= 14930 241
imp 5702 14931
imp 733 14932
all 14933
all 14934
all 14935
spec 762 4307 763
spec 14936 6778 14937
spec 14929 54 14938
spec 14921 13468 14939
spec 14914 119 14940
mp 715 14941 769
+ 4306 6777
= 14943 13467
+ 4318 6787
= 14945 13477
+ 4497 6981
= 14947 13724
imp 14946 14948
imp 643 14949
+ 4333 6807
= 14951 8
+ 4504 6989
= 14953 657
imp 14952 14954
imp 643 14955
all 14956
+ 4349 6821
= 14958 8
+ 4512 6997
= 14960 241
imp 14959 14961
imp 662 14962
all 14963
all 14964
spec 5749 6777 5750
spec 14965 1 14966
spec 14957 13467 14967
spec 14950 231 14968
mp 643 14969 710
+ 4305 490
= 14971 4305
+ 4317 506
= 14973 4317
+ 4528 7009
= 14975 13767
imp 14974 14976
imp 715 14977
+ 4332 534
= 14979 8
+ 4535 7015
= 14981 555
imp 14980 14982
imp 715 14983
all 14984
+ 4348 564
= 14986 8
+ 4543 7021
= 14988 241
imp 14987 14989
imp 733 14990
all 14991
all 14992
+ 5781 747
= 14994 241
imp 5780 14995
imp 733 14996
all 14997
all 14998
all 14999
spec 762 4305 763
spec 15000 490 15001
spec 14993 54 15002
spec 14985 4305 15003
spec 14978 230 15004
mp 715 15005 769
+ 4559 955
= 15007 4559
imp 5798 15008
imp 643 15009
+ 4566 963
= 15011 657
imp 5804 15012
imp 643 15013
all 15014
+ 4574 972
= 15016 241
imp 5811 15017
imp 662 15018
all 15019
all 15020
spec 13833 489 13834
spec 15021 1 15022
spec 15015 4304 15023
spec 15010 361 15024
mp 643 15025 710
mp 5796 15026 5860
mp 14972 15006 15027
mp 14944 14970 15028
mp 14908 14942 15029
mp 14880 14906 15030
mp 14852 14878 15031
mp 14816 14850 15032
mp 14788 14814 15033
= 4664 4312
= 7643 4628
= 13392 5873
imp 13026 15037
imp 15036 15038
= 13412 11
imp 13030 15040
imp 9297 15041
all 15042
= 13432 8
+ 13432 20
= 15045 11
imp 211 15046
imp 15044 15047
all 15048
all 15049
spec 218 4664 370
spec 15050 12634 15051
spec 15043 4312 15052
spec 15039 12842 15053
= 7643 0
+ 4312 1943
+ 4311 496
= 15057 4311
+ 4323 512
= 15059 4323
+ 4326 1949
= 15061 4326
imp 15060 15062
imp 643 15063
+ 4338 540
= 15065 8
+ 4341 1956
= 15067 657
imp 15066 15068
imp 643 15069
all 15070
+ 4354 570
= 15072 8
+ 4357 1964
= 15074 241
imp 15073 15075
imp 662 15076
all 15077
all 15078
spec 5551 496 5552
spec 15079 1 15080
spec 15071 4311 15081
spec 15064 0 15082
mp 643 15083 710
+ 4310 495
= 15085 4310
+ 4322 511
= 15087 4322
+ 4373 646
= 15089 4373
imp 15088 15090
imp 643 15091
+ 4337 539
= 15093 8
+ 4380 654
= 15095 657
imp 15094 15096
imp 643 15097
all 15098
+ 4353 569
= 15100 8
+ 4388 665
= 15102 241
imp 15101 15103
imp 662 15104
all 15105
all 15106
spec 14844 495 14845
spec 15107 1 15108
spec 15099 4310 15109
spec 15092 8 15110
mp 643 15111 710
+ 4309 494
= 15113 4309
+ 4321 510
= 15115 4321
+ 4404 718
= 15117 4404
imp 15116 15118
imp 643 15119
+ 4336 538
= 15121 8
+ 4411 726
= 15123 657
imp 15122 15124
imp 643 15125
all 15126
+ 4352 568
= 15128 8
+ 4419 736
= 15130 241
imp 15129 15131
imp 662 15132
all 15133
all 15134
spec 5632 494 5633
spec 15135 1 15136
spec 15127 4309 15137
spec 15120 20 15138
mp 643 15139 710
+ 4308 493
= 15141 4308
+ 4320 509
= 15143 4320
+ 4435 775
= 15145 4435
imp 15144 15146
imp 643 15147
+ 4335 537
= 15149 8
+ 4442 783
= 15151 657
imp 15150 15152
imp 643 15153
all 15154
+ 4351 567
= 15156 8
+ 4450 792
= 15158 241
imp 15157 15159
imp 662 15160
all 15161
all 15162
spec 5671 493 5672
spec 15163 1 15164
spec 15155 4308 15165
spec 15148 104 15166
mp 643 15167 710
+ 4307 492
= 15169 4307
+ 4319 508
= 15171 4319
+ 4466 820
= 15173 4466
imp 15172 15174
imp 643 15175
+ 4334 536
= 15177 8
+ 4473 828
= 15179 657
imp 15178 15180
imp 643 15181
all 15182
+ 4350 566
= 15184 8
+ 4481 837
= 15186 241
imp 15185 15187
imp 662 15188
all 15189
all 15190
spec 5710 492 5711
spec 15191 1 15192
spec 15183 4307 15193
spec 15176 119 15194
mp 643 15195 710
+ 4306 491
= 15197 4306
+ 4318 507
= 15199 4318
+ 4497 865
= 15201 4497
imp 15200 15202
imp 643 15203
+ 4333 535
= 15205 8
+ 4504 873
= 15207 657
imp 15206 15208
imp 643 15209
all 15210
+ 4349 565
= 15212 8
+ 4512 882
= 15214 241
imp 15213 15215
imp 662 15216
all 15217
all 15218
spec 5749 491 5750
spec 15219 1 15220
spec 15211 4306 15221
spec 15204 231 15222
mp 643 15223 710
+ 4528 910
= 15225 4528
imp 14974 15226
imp 643 15227
+ 4535 918
= 15229 657
imp 14980 15230
imp 643 15231
all 15232
+ 4543 927
= 15234 241
imp 14987 15235
imp 662 15236
all 15237
all 15238
spec 5788 490 5789
spec 15239 1 15240
spec 15233 4305 15241
spec 15228 230 15242
mp 643 15243 710
mp 14972 15244 15027
mp 15198 15224 15245
mp 15170 15196 15246
mp 15142 15168 15247
mp 15114 15140 15248
mp 15086 15112 15249
mp 15058 15084 15250
= 381 4628
= 7643 5873
imp 2235 15253
imp 15252 15254
= 7664 11
imp 2235 15256
imp 9530 15257
all 15258
= 561 8
= 12592 11
imp 211 15261
imp 15260 15262
all 15263
all 15264
spec 218 378 370
spec 15265 1 15266
spec 15259 4312 15267
spec 15255 1943 15268
mp 4614 15269 4753
mp 2217 15270 2290
subst 15055 15056 4312 15251 15271
mp 15035 15054 15272
mp 13025 15273 13366
subst 14772 14786 13473 15034 15274
mp 14771 14785 15275
subst 14574 14575 13464 14770 15276
spec 221 13399 370
subst 14571 14572 13464 15277 15278
mp 14547 14570 15279
mp 2217 15280 2290
subst 13457 14176 13464 14546 15281
subst 13457 13464 13448 14175 15282
mp 13454 13455 15283
intro 15284
mp 13411 13452 15285
+ 13401 0
= 15287 7643
imp 15288 86
all 15289
imp 15290 86
+ 13415 0
= 15292 7664
imp 15293 86
all 15294
imp 15295 86
= 13421 9581
imp 15297 86
all 15298
imp 15299 86
imp 255 15300
imp 15296 15301
+ 13879 0
= 15303 13432
imp 15304 86
all 15305
imp 15306 86
+ 13881 0
+ 13432 8
= 15308 15309
imp 15310 86
all 15311
imp 15312 86
imp 100 15313
imp 15307 15314
all 15315
+ 12746 590
+ 15317 0
= 15318 104
imp 15319 86
all 15320
imp 15321 86
+ 15317 20
+ 15323 0
= 15324 127
imp 15325 86
all 15326
imp 15327 86
imp 100 15328
imp 15322 15329
all 15330
all 15331
spec 136 13447 370
spec 15332 4664 15333
spec 15316 54 15334
spec 15302 12634 15335
= 2886 1
imp 15337 86
all 15338
imp 15339 86
= 12782 381
imp 15341 86
all 15342
imp 15343 86
+ 12671 0
= 15345 531
imp 15346 86
all 15347
imp 15348 86
= 12573 8
imp 15350 86
all 15351
imp 15352 86
= 15292 9639
imp 15354 86
all 15355
imp 15356 86
imp 15353 15357
imp 15349 15358
+ 12711 0
= 15360 561
imp 15361 86
all 15362
imp 15363 86
+ 14157 0
+ 561 8
= 15365 15366
imp 15367 86
all 15368
imp 15369 86
imp 100 15370
imp 15364 15371
all 15372
+ 12746 0
= 15374 104
imp 15375 86
all 15376
imp 15377 86
+ 12746 20
+ 15379 0
= 15380 127
imp 15381 86
all 15382
imp 15383 86
imp 100 15384
imp 15378 15385
all 15386
all 15387
spec 136 12634 370
spec 15388 378 15389
spec 15373 378 15390
spec 15359 1 15391
= 15345 8
imp 15393 86
all 15394
imp 15395 86
imp 13026 15396
spec 102 12634 370
spec 15397 378 15398
mp 12635 15399 370
mp 15344 15392 15400
imp 4165 15353
spec 102 378 370
spec 15402 1 15403
mp 6574 15404 370
mp 15340 15401 15405
mp 15291 15336 15406
mp 13389 15407 370
mp 13407 15286 15408
mp 13398 13400 15409
intro 15410
mp 13390 13391 15411
mp 12786 13385 15412
intro 15413
mp 12637 370 15414
mp 6580 370 370
= 9695 12634
spec 12641 54 370
* 381 54
+ 15419 1
= 15420 0
refl 12634
law 15422
subst 12683 12634 378 370 15423
= 15420 2
spec 56 378 370
refl 9695
law 15427
subst 15425 9694 378 15426 15428
subst 15421 4664 378 4666 15429
subst 15421 378 12634 15424 15430
mp 15417 15418 15431
intro 15432
mp 12643 15416 15433
intro 15434
intro 15435
mp 12647 15415 15436
intro 15437
mp 12650 12781 15438
intro 15439
= 2886 12639
imp 15441 86
all 15442
imp 15443 86
imp 12809 13026
imp 15396 15445
spec 197 12634 370
spec 15446 378 15447
= 2908 12639
imp 15449 86
all 15450
imp 15451 86
imp 15452 86
spec 2925 12634 2926
+ 381 230
+ 15455 12639
s 15456
+ 15457 0
= 15458 15456
imp 15459 86
all 15460
imp 15461 86
+ 378 231
+ 15463 12634
spec 164 15464 370
+ 232 361
+ 15466 2907
+ 15467 0
= 15468 15456
imp 15469 86
all 15470
imp 15471 86
= 15458 15467
imp 15473 86
all 15474
imp 15475 86
+ 531 361
+ 15477 12671
s 15478
+ 15479 0
+ 361 230
+ 15481 378
+ 15482 2914
= 15480 15483
imp 15484 86
all 15485
imp 15486 86
+ 15483 0
= 15488 8
imp 15489 86
all 15490
imp 15491 86
= 15480 8
imp 15493 86
all 15494
imp 15495 86
imp 15492 15496
imp 15487 15497
+ 561 378
+ 15499 12711
s 15500
+ 15501 0
= 15502 20
imp 15503 86
all 15504
imp 15505 86
= 15502 8
imp 15507 86
all 15508
imp 15509 86
imp 100 15510
imp 15506 15511
all 15512
+ 231 119
+ 15514 230
+ 15515 2939
s 15464
spec 117 15517 370
spec 15513 15516 15518
spec 15498 15464 15519
+ 15517 1
= 15521 15516
spec 15474 1 370
+ 15457 1
= 15524 0
+ 571 13458
+ 541 15526
+ 472 15527
+ 223 15528
+ 470 15529
+ 51 15530
= 0 15467
= 15467 0
+ 541 9816
+ 472 15534
+ 223 15535
+ 470 15536
+ 51 15537
+ 15538 3030
+ 15537 3029
= 15540 15530
+ 571 9825
+ 473 15542
+ 472 15543
+ 223 15544
+ 15545 3049
+ 2429 13484
+ 571 15547
+ 473 15548
+ 472 15549
+ 223 15550
= 15546 15551
+ 51 15545
+ 15553 3061
+ 51 15551
= 15554 15555
imp 15552 15556
imp 643 15557
+ 2429 9843
+ 474 15559
+ 473 15560
+ 472 15561
+ 15562 3082
= 15563 8
+ 51 15562
+ 15565 3086
= 15566 657
imp 15564 15567
imp 643 15568
all 15569
+ 3000 9856
+ 475 15571
+ 474 15572
+ 473 15573
+ 15574 3107
= 15575 8
+ 51 15574
+ 15577 3111
= 15578 241
imp 15576 15579
imp 662 15580
all 15581
all 15582
+ 3001 9870
+ 476 15584
+ 475 15585
+ 474 15586
+ 15587 104
= 15588 8
+ 51 15587
+ 15590 603
= 15591 241
imp 15589 15592
imp 662 15593
all 15594
all 15595
all 15596
spec 691 15537 704
spec 15597 3029 15598
spec 15583 1 15599
spec 15570 15530 15600
spec 15558 0 15601
mp 643 15602 710
+ 15536 3028
= 15604 15529
+ 15544 3048
= 15606 15550
+ 51 15544
+ 15608 3146
+ 51 15550
= 15609 15610
imp 15607 15611
imp 643 15612
+ 15561 3081
= 15614 8
+ 51 15561
+ 15616 3155
= 15617 657
imp 15615 15618
imp 643 15619
all 15620
+ 15573 3106
= 15622 8
+ 51 15573
+ 15624 3164
= 15625 241
imp 15623 15626
imp 662 15627
all 15628
all 15629
+ 15586 104
= 15631 8
+ 51 15586
+ 15633 603
= 15634 241
imp 15632 15635
imp 662 15636
all 15637
all 15638
all 15639
spec 691 15536 704
spec 15640 3028 15641
spec 15630 1 15642
spec 15621 15529 15643
spec 15613 8 15644
mp 643 15645 710
+ 15535 3027
= 15647 15528
+ 15543 3047
= 15649 15549
+ 51 15543
+ 15651 3192
+ 51 15549
= 15652 15653
imp 15650 15654
imp 643 15655
+ 15560 3080
= 15657 8
+ 51 15560
+ 15659 3201
= 15660 657
imp 15658 15661
imp 643 15662
all 15663
+ 15572 3105
= 15665 8
+ 51 15572
+ 15667 3210
= 15668 241
imp 15666 15669
imp 662 15670
all 15671
all 15672
+ 15585 104
= 15674 8
+ 51 15585
+ 15676 603
= 15677 241
imp 15675 15678
imp 662 15679
all 15680
all 15681
all 15682
spec 691 15535 704
spec 15683 3027 15684
spec 15673 1 15685
spec 15664 15528 15686
spec 15656 20 15687
mp 643 15688 710
+ 15534 3026
= 15690 15527
+ 15542 3046
= 15692 15548
+ 51 15542
+ 15694 3238
+ 51 15548
= 15695 15696
imp 15693 15697
imp 643 15698
+ 15559 3079
= 15700 8
+ 51 15559
+ 15702 3247
= 15703 657
imp 15701 15704
imp 643 15705
all 15706
+ 15571 3104
= 15708 8
+ 51 15571
+ 15710 3256
= 15711 241
imp 15709 15712
imp 662 15713
all 15714
all 15715
+ 15584 104
= 15717 8
+ 51 15584
+ 15719 603
= 15720 241
imp 15718 15721
imp 662 15722
all 15723
all 15724
all 15725
spec 691 15534 704
spec 15726 3026 15727
spec 15716 1 15728
spec 15707 15527 15729
spec 15699 104 15730
mp 643 15731 710
+ 9816 3025
= 15733 15526
+ 9825 3045
= 15735 15547
+ 58 9825
+ 15737 3284
+ 58 15547
= 15738 15739
imp 15736 15740
imp 503 15741
+ 9843 3078
= 15743 8
+ 58 9843
+ 15745 3293
= 15746 555
imp 15744 15747
imp 503 15748
all 15749
+ 9856 3103
= 15751 8
+ 58 9856
+ 15753 3302
= 15754 241
imp 15752 15755
imp 560 15756
all 15757
all 15758
+ 58 9870
+ 15760 603
= 15761 241
imp 10048 15762
imp 560 15763
all 15764
all 15765
all 15766
spec 619 9816 632
spec 15767 3025 15768
spec 15759 54 15769
spec 15750 15526 15770
spec 15742 119 15771
mp 503 15772 638
+ 6777 3024
= 15774 13458
+ 6787 3044
= 15776 13484
+ 10067 3330
+ 58 13484
= 15778 15779
imp 15777 15780
imp 503 15781
+ 6807 3077
= 15783 8
+ 10075 3339
= 15785 555
imp 15784 15786
imp 503 15787
all 15788
+ 6821 3102
= 15790 8
+ 10083 3348
= 15792 241
imp 15791 15793
imp 560 15794
all 15795
all 15796
spec 10097 3024 10098
spec 15797 54 15798
spec 15789 13458 15799
spec 15782 231 15800
mp 503 15801 638
+ 490 3023
= 15803 3023
+ 506 3043
= 15805 3043
+ 7009 3376
= 15807 13769
imp 15806 15808
imp 503 15809
+ 534 3076
= 15811 8
+ 7015 3385
= 15813 555
imp 15812 15814
imp 503 15815
all 15816
+ 564 3101
= 15818 8
+ 7021 3394
= 15820 241
imp 15819 15821
imp 560 15822
all 15823
all 15824
spec 8364 3023 8365
spec 15825 54 15826
spec 15817 3023 15827
spec 15810 230 15828
mp 503 15829 638
+ 489 3022
= 15831 3022
+ 505 3042
= 15833 3042
+ 955 3422
= 15835 3422
imp 15834 15836
imp 643 15837
+ 533 3075
= 15839 8
+ 963 3431
= 15841 657
imp 15840 15842
imp 643 15843
all 15844
+ 563 3100
= 15846 8
+ 972 3440
= 15848 241
imp 15847 15849
imp 662 15850
all 15851
all 15852
spec 989 3022 990
spec 15853 1 15854
spec 15845 3022 15855
spec 15838 361 15856
mp 643 15857 710
+ 996 3463
= 15859 3463
imp 715 15860
imp 715 15861
= 15859 555
imp 1002 15863
imp 715 15864
all 15865
= 15859 241
imp 1002 15867
imp 733 15868
all 15869
all 15870
spec 6139 54 6140
spec 15871 54 15872
spec 15866 54 15873
spec 15862 378 15874
mp 715 15875 769
mp 715 15876 769
mp 15832 15858 15877
mp 15804 15830 15878
mp 15775 15802 15879
mp 15734 15773 15880
mp 15691 15732 15881
mp 15648 15689 15882
mp 15605 15646 15883
mp 15541 15603 15884
= 15515 15538
+ 470 15545
= 15466 15887
+ 15887 0
= 15467 15889
imp 3514 15890
imp 15888 15891
= 15482 8
= 15483 11
imp 3520 15894
imp 15893 15895
all 15896
+ 378 361
+ 15898 381
= 15899 8
+ 15899 20
= 15901 11
imp 211 15902
imp 15900 15903
all 15904
all 15905
spec 218 15515 370
spec 15906 2939 15907
spec 15897 15538 15908
spec 15892 3030 15909
= 15466 0
+ 541 10156
+ 472 15912
+ 223 15913
+ 470 15914
+ 51 15915
+ 15916 7070
+ 15915 7069
= 15918 15537
+ 571 10165
+ 473 15920
+ 472 15921
+ 223 15922
+ 15923 7079
= 15924 15545
+ 51 15923
+ 15926 7083
= 15927 15553
imp 15925 15928
imp 643 15929
+ 2429 10177
+ 474 15931
+ 473 15932
+ 472 15933
+ 15934 7093
= 15935 8
+ 51 15934
+ 15937 7097
= 15938 657
imp 15936 15939
imp 643 15940
all 15941
+ 3000 10190
+ 475 15943
+ 474 15944
+ 473 15945
+ 15946 7108
= 15947 8
+ 51 15946
+ 15949 7112
= 15950 241
imp 15948 15951
imp 662 15952
all 15953
all 15954
+ 3001 10204
+ 476 15956
+ 475 15957
+ 474 15958
+ 15959 104
= 15960 8
+ 51 15959
+ 15962 603
= 15963 241
imp 15961 15964
imp 662 15965
all 15966
all 15967
all 15968
spec 691 15915 704
spec 15969 7069 15970
spec 15955 1 15971
spec 15942 15537 15972
spec 15930 0 15973
mp 643 15974 710
+ 15914 7068
= 15976 15536
+ 15922 7078
= 15978 15544
+ 51 15922
+ 15980 7143
= 15981 15608
imp 15979 15982
imp 643 15983
+ 15933 7092
= 15985 8
+ 51 15933
+ 15987 7151
= 15988 657
imp 15986 15989
imp 643 15990
all 15991
+ 15945 7107
= 15993 8
+ 51 15945
+ 15995 7160
= 15996 241
imp 15994 15997
imp 662 15998
all 15999
all 16000
+ 15958 104
= 16002 8
+ 51 15958
+ 16004 603
= 16005 241
imp 16003 16006
imp 662 16007
all 16008
all 16009
all 16010
spec 691 15914 704
spec 16011 7068 16012
spec 16001 1 16013
spec 15992 15536 16014
spec 15984 8 16015
mp 643 16016 710
+ 15913 7067
= 16018 15535
+ 15921 7077
= 16020 15543
+ 51 15921
+ 16022 7188
= 16023 15651
imp 16021 16024
imp 643 16025
+ 15932 7091
= 16027 8
+ 51 15932
+ 16029 7196
= 16030 657
imp 16028 16031
imp 643 16032
all 16033
+ 15944 7106
= 16035 8
+ 51 15944
+ 16037 7205
= 16038 241
imp 16036 16039
imp 662 16040
all 16041
all 16042
+ 15957 104
= 16044 8
+ 51 15957
+ 16046 603
= 16047 241
imp 16045 16048
imp 662 16049
all 16050
all 16051
all 16052
spec 691 15913 704
spec 16053 7067 16054
spec 16043 1 16055
spec 16034 15535 16056
spec 16026 20 16057
mp 643 16058 710
+ 15912 6779
= 16060 15534
+ 15920 6789
= 16062 15542
+ 51 15920
+ 16064 7233
= 16065 15694
imp 16063 16066
imp 643 16067
+ 15931 6809
= 16069 8
+ 51 15931
+ 16071 7241
= 16072 657
imp 16070 16073
imp 643 16074
all 16075
+ 15943 6823
= 16077 8
+ 51 15943
+ 16079 7250
= 16080 241
imp 16078 16081
imp 662 16082
all 16083
all 16084
+ 15956 104
= 16086 8
+ 51 15956
+ 16088 603
= 16089 241
imp 16087 16090
imp 662 16091
all 16092
all 16093
all 16094
spec 691 15912 704
spec 16095 6779 16096
spec 16085 1 16097
spec 16076 15534 16098
spec 16068 104 16099
mp 643 16100 710
+ 58 10165
+ 16102 6949
= 16103 15737
imp 10354 16104
imp 503 16105
+ 58 10177
+ 16107 6957
= 16108 555
imp 10361 16109
imp 503 16110
all 16111
+ 58 10190
+ 16113 6965
= 16114 241
imp 10369 16115
imp 560 16116
all 16117
all 16118
+ 58 10204
+ 16120 603
= 16121 241
imp 10378 16122
imp 560 16123
all 16124
all 16125
all 16126
spec 619 10156 632
spec 16127 6778 16128
spec 16119 54 16129
spec 16112 9816 16130
spec 16106 119 16131
mp 503 16132 638
mp 10352 16133 10425
mp 16061 16101 16134
mp 16019 16059 16135
mp 15977 16017 16136
mp 15919 15975 16137
= 15514 15916
+ 470 15923
= 232 16140
+ 16140 0
= 15466 16142
imp 7366 16143
imp 16141 16144
= 15481 8
= 15482 11
imp 4161 16147
imp 16146 16148
all 16149
= 15898 8
+ 15898 20
= 16152 11
imp 211 16153
imp 16151 16154
all 16155
all 16156
spec 218 15514 370
spec 16157 230 16158
spec 16150 15916 16159
spec 16145 7070 16160
= 232 0
+ 10458 13044
+ 10457 13043
= 16164 15915
+ 10464 13051
= 16166 15923
+ 10467 13054
= 16168 15926
imp 16167 16169
imp 643 16170
+ 10474 13062
= 16172 8
+ 10477 13065
= 16174 657
imp 16173 16175
imp 643 16176
all 16177
+ 10485 13074
= 16179 8
+ 10488 13077
= 16181 241
imp 16180 16182
imp 662 16183
all 16184
all 16185
spec 10507 13043 10508
spec 16186 1 16187
spec 16178 15915 16188
spec 16171 0 16189
mp 643 16190 710
+ 10456 13042
= 16192 15914
+ 10463 13050
= 16194 15922
+ 10518 13108
= 16196 15980
imp 16195 16197
imp 643 16198
+ 10473 13061
= 16200 8
+ 10525 13115
= 16202 657
imp 16201 16203
imp 643 16204
all 16205
+ 10484 13073
= 16207 8
+ 10533 13123
= 16209 241
imp 16208 16210
imp 662 16211
all 16212
all 16213
spec 10549 13042 10550
spec 16214 1 16215
spec 16206 15914 16216
spec 16199 8 16217
mp 643 16218 710
+ 10455 13041
= 16220 15913
+ 10462 13049
= 16222 15921
+ 10560 13150
= 16224 16022
imp 16223 16225
imp 643 16226
+ 10472 13060
= 16228 8
+ 10567 13157
= 16230 657
imp 16229 16231
imp 643 16232
all 16233
+ 10483 13072
= 16235 8
+ 10575 13165
= 16237 241
imp 16236 16238
imp 662 16239
all 16240
all 16241
spec 10591 13041 10592
spec 16242 1 16243
spec 16234 15913 16244
spec 16227 20 16245
mp 643 16246 710
+ 10157 13040
= 16248 15912
+ 10166 13048
= 16250 15920
+ 10602 13192
= 16252 16064
imp 16251 16253
imp 643 16254
+ 10178 13059
= 16256 8
+ 10609 13199
= 16258 657
imp 16257 16259
imp 643 16260
all 16261
+ 10191 13071
= 16263 8
+ 10617 13207
= 16265 241
imp 16264 16266
imp 662 16267
all 16268
all 16269
+ 10624 603
= 16271 241
imp 10336 16272
imp 662 16273
all 16274
all 16275
all 16276
spec 691 10157 704
spec 16277 13040 16278
spec 16270 1 16279
spec 16262 15912 16280
spec 16255 104 16281
mp 643 16282 710
+ 10355 13230
= 16284 16102
imp 10641 16285
imp 715 16286
+ 10362 13235
= 16288 555
imp 10647 16289
imp 715 16290
all 16291
+ 10370 13241
= 16293 241
imp 10654 16294
imp 733 16295
all 16296
all 16297
+ 10379 747
= 16299 241
imp 10378 16300
imp 733 16301
all 16302
all 16303
all 16304
spec 762 10156 763
spec 16305 492 16306
spec 16298 54 16307
spec 16292 10156 16308
spec 16287 119 16309
mp 715 16310 769
mp 10639 16311 10686
mp 16249 16283 16312
mp 16221 16247 16313
mp 16193 16219 16314
mp 16165 16191 16315
= 232 10695
imp 10700 16317
imp 10694 16318
= 15481 11
imp 11806 16320
imp 10699 16321
all 16322
spec 10710 119 10711
spec 16323 10458 16324
spec 16319 13044 16325
mp 10692 16326 10804
mp 13267 16327 13363
subst 16162 16163 15916 16316 16328
mp 16139 16161 16329
mp 7362 16330 7554
subst 15911 15917 15538 16138 16331
mp 15886 15910 16332
mp 3510 16333 4757
subst 15533 15539 15531 15885 16334
refl 15516
law 16336
subst 15532 15516 15531 16335 16337
+ 15531 1943
+ 15530 496
= 16340 15530
+ 15551 512
= 16342 15551
+ 15555 1949
= 16344 15555
imp 16343 16345
imp 643 16346
+ 3000 14185
+ 2429 16348
+ 474 16349
+ 473 16350
+ 472 16351
+ 16352 540
= 16353 8
+ 51 16352
+ 16355 1956
= 16356 657
imp 16354 16357
imp 643 16358
all 16359
+ 3001 14199
+ 3000 16361
+ 475 16362
+ 474 16363
+ 473 16364
+ 16365 570
= 16366 8
+ 51 16365
+ 16368 1964
= 16369 241
imp 16367 16370
imp 662 16371
all 16372
all 16373
+ 3041 14215
+ 3001 16375
+ 476 16376
+ 475 16377
+ 474 16378
+ 16379 104
= 16380 8
+ 51 16379
+ 16382 603
= 16383 241
imp 16381 16384
imp 662 16385
all 16386
all 16387
all 16388
spec 691 15530 704
spec 16389 496 16390
spec 16374 1 16391
spec 16360 15530 16392
spec 16347 0 16393
mp 643 16394 710
+ 15529 495
= 16396 15529
+ 15550 511
= 16398 15550
+ 15610 646
= 16400 15610
imp 16399 16401
imp 643 16402
+ 16351 539
= 16404 8
+ 51 16351
+ 16406 654
= 16407 657
imp 16405 16408
imp 643 16409
all 16410
+ 16364 569
= 16412 8
+ 51 16364
+ 16414 665
= 16415 241
imp 16413 16416
imp 662 16417
all 16418
all 16419
+ 16378 104
= 16421 8
+ 51 16378
+ 16423 603
= 16424 241
imp 16422 16425
imp 662 16426
all 16427
all 16428
all 16429
spec 691 15529 704
spec 16430 495 16431
spec 16420 1 16432
spec 16411 15529 16433
spec 16403 8 16434
mp 643 16435 710
+ 15528 494
= 16437 15528
+ 15549 510
= 16439 15549
+ 15653 718
= 16441 15653
imp 16440 16442
imp 643 16443
+ 16350 538
= 16445 8
+ 51 16350
+ 16447 726
= 16448 657
imp 16446 16449
imp 643 16450
all 16451
+ 16363 568
= 16453 8
+ 51 16363
+ 16455 736
= 16456 241
imp 16454 16457
imp 662 16458
all 16459
all 16460
+ 16377 104
= 16462 8
+ 51 16377
+ 16464 603
= 16465 241
imp 16463 16466
imp 662 16467
all 16468
all 16469
all 16470
spec 691 15528 704
spec 16471 494 16472
spec 16461 1 16473
spec 16452 15528 16474
spec 16444 20 16475
mp 643 16476 710
+ 15527 493
= 16478 15527
+ 15548 509
= 16480 15548
+ 15696 775
= 16482 15696
imp 16481 16483
imp 643 16484
+ 16349 537
= 16486 8
+ 51 16349
+ 16488 783
= 16489 657
imp 16487 16490
imp 643 16491
all 16492
+ 16362 567
= 16494 8
+ 51 16362
+ 16496 792
= 16497 241
imp 16495 16498
imp 662 16499
all 16500
all 16501
+ 16376 104
= 16503 8
+ 51 16376
+ 16505 603
= 16506 241
imp 16504 16507
imp 662 16508
all 16509
all 16510
all 16511
spec 691 15527 704
spec 16512 493 16513
spec 16502 1 16514
spec 16493 15527 16515
spec 16485 104 16516
mp 643 16517 710
+ 15526 492
= 16519 15526
+ 15547 508
= 16521 15547
+ 15739 820
= 16523 15739
imp 16522 16524
imp 503 16525
+ 16348 536
= 16527 8
+ 58 16348
+ 16529 828
= 16530 555
imp 16528 16531
imp 503 16532
all 16533
+ 16361 566
= 16535 8
+ 58 16361
+ 16537 837
= 16538 241
imp 16536 16539
imp 560 16540
all 16541
all 16542
+ 16375 104
= 16544 8
+ 58 16375
+ 16546 603
= 16547 241
imp 16545 16548
imp 560 16549
all 16550
all 16551
all 16552
spec 619 15526 632
spec 16553 492 16554
spec 16543 54 16555
spec 16534 15526 16556
spec 16526 119 16557
mp 503 16558 638
+ 15779 865
= 16560 15779
imp 14404 16561
imp 503 16562
+ 58 14185
+ 16564 873
= 16565 555
imp 14410 16566
imp 503 16567
all 16568
+ 58 14199
+ 16570 882
= 16571 241
imp 14418 16572
imp 560 16573
all 16574
all 16575
+ 58 14215
+ 16577 603
= 16578 241
imp 14427 16579
imp 560 16580
all 16581
all 16582
all 16583
spec 619 13458 632
spec 16584 491 16585
spec 16576 54 16586
spec 16569 13458 16587
spec 16563 231 16588
mp 503 16589 638
mp 14402 16590 14540
mp 16520 16559 16591
mp 16479 16518 16592
mp 16438 16477 16593
mp 16397 16436 16594
mp 16341 16395 16595
= 15517 15531
+ 470 15551
= 15457 16598
+ 16598 0
= 15524 16600
imp 2235 16601
imp 16599 16602
= 15479 8
+ 15479 1
= 16605 11
imp 2235 16606
imp 16604 16607
all 16608
= 15501 8
+ 15501 20
= 16611 11
imp 211 16612
imp 16610 16613
all 16614
all 16615
spec 218 15517 370
spec 16616 1 16617
spec 16609 15531 16618
spec 16603 1943 16619
= 15457 0
+ 54 15464
+ 54 15456
= 16623 0
+ 571 13467
+ 541 16625
+ 472 16626
+ 223 16627
+ 470 16628
+ 51 16629
+ 1193 16630
+ 1192 16629
= 16632 15530
+ 2429 13477
+ 571 16634
+ 473 16635
+ 472 16636
+ 223 16637
+ 1201 16638
= 16639 15551
+ 51 16638
+ 1206 16641
= 16642 15555
imp 16640 16643
imp 643 16644
+ 3000 13497
+ 2429 16646
+ 474 16647
+ 473 16648
+ 472 16649
+ 1213 16650
= 16651 8
+ 51 16650
+ 1218 16653
= 16654 657
imp 16652 16655
imp 643 16656
all 16657
+ 3001 13511
+ 3000 16659
+ 475 16660
+ 474 16661
+ 473 16662
+ 1226 16663
= 16664 8
+ 51 16663
+ 1231 16666
= 16667 241
imp 16665 16668
imp 662 16669
all 16670
all 16671
spec 1256 16629 1257
spec 16672 1 16673
spec 16658 15530 16674
spec 16645 0 16675
mp 643 16676 710
+ 1191 16628
= 16678 15529
+ 1200 16637
= 16680 15550
+ 51 16637
+ 1267 16682
= 16683 15610
imp 16681 16684
imp 643 16685
+ 1212 16649
= 16687 8
+ 51 16649
+ 1275 16689
= 16690 657
imp 16688 16691
imp 643 16692
all 16693
+ 1225 16662
= 16695 8
+ 51 16662
+ 1284 16697
= 16698 241
imp 16696 16699
imp 662 16700
all 16701
all 16702
spec 1301 16628 1302
spec 16703 1 16704
spec 16694 15529 16705
spec 16686 8 16706
mp 643 16707 710
+ 483 16627
= 16709 15528
+ 519 16636
= 16711 15549
+ 51 16636
+ 1312 16713
= 16714 15653
imp 16712 16715
imp 643 16716
+ 547 16648
= 16718 8
+ 51 16648
+ 1320 16720
= 16721 657
imp 16719 16722
imp 643 16723
all 16724
+ 577 16661
= 16726 8
+ 51 16661
+ 1329 16728
= 16729 241
imp 16727 16730
imp 662 16731
all 16732
all 16733
spec 1918 16627 1919
spec 16734 1 16735
spec 16725 15528 16736
spec 16717 20 16737
mp 643 16738 710
+ 482 16626
= 16740 15527
+ 518 16635
= 16742 15548
+ 51 16635
+ 776 16744
= 16745 15696
imp 16743 16746
imp 643 16747
+ 546 16647
= 16749 8
+ 51 16647
+ 784 16751
= 16752 657
imp 16750 16753
imp 643 16754
all 16755
+ 576 16660
= 16757 8
+ 51 16660
+ 793 16759
= 16760 241
imp 16758 16761
imp 662 16762
all 16763
all 16764
spec 1385 16626 1386
spec 16765 1 16766
spec 16756 15527 16767
spec 16748 104 16768
mp 643 16769 710
+ 481 16625
= 16771 15526
+ 517 16634
= 16773 15547
+ 58 16634
+ 821 16775
= 16776 15739
imp 16774 16777
imp 715 16778
+ 545 16646
= 16780 8
+ 58 16646
+ 829 16782
= 16783 555
imp 16781 16784
imp 715 16785
all 16786
+ 575 16659
= 16788 8
+ 58 16659
+ 838 16790
= 16791 241
imp 16789 16792
imp 733 16793
all 16794
all 16795
spec 13013 16625 13014
spec 16796 54 16797
spec 16787 15526 16798
spec 16779 119 16799
mp 715 16800 769
+ 58 13477
+ 866 16802
= 16803 15779
imp 14719 16804
imp 715 16805
+ 58 13497
+ 874 16807
= 16808 555
imp 14725 16809
imp 715 16810
all 16811
+ 58 13511
+ 883 16813
= 16814 241
imp 14732 16815
imp 733 16816
all 16817
all 16818
spec 11304 13467 11305
spec 16819 54 16820
spec 16812 13458 16821
spec 16806 231 16822
mp 715 16823 769
mp 14717 16824 14764
mp 16772 16801 16825
mp 16741 16770 16826
mp 16710 16739 16827
mp 16679 16708 16828
mp 16633 16677 16829
= 15464 16630
= 15456 0
= 16623 1590
imp 16832 16833
imp 1588 16834
= 15478 0
+ 54 15478
= 16837 11
imp 16836 16838
imp 1594 16839
all 16840
spec 1605 15464 1606
spec 16841 1193 16842
spec 16835 16630 16843
mp 1586 16844 1708
+ 571 4306
+ 473 16846
+ 472 16847
+ 223 16848
+ 470 16849
+ 51 16850
+ 16851 12842
+ 16850 12841
= 16853 16629
+ 2429 4318
+ 474 16855
+ 473 16856
+ 472 16857
+ 223 16858
+ 16859 12849
= 16860 16638
+ 51 16859
+ 16862 12856
= 16863 16641
imp 16861 16864
imp 643 16865
+ 3000 4333
+ 475 16867
+ 474 16868
+ 473 16869
+ 472 16870
+ 16871 12865
= 16872 8
+ 51 16871
+ 16874 12868
= 16875 657
imp 16873 16876
imp 643 16877
all 16878
+ 3001 4349
+ 476 16880
+ 475 16881
+ 474 16882
+ 473 16883
+ 16884 12877
= 16885 8
+ 51 16884
+ 16887 12880
= 16888 241
imp 16886 16889
imp 662 16890
all 16891
all 16892
+ 3041 5536
+ 477 16894
+ 476 16895
+ 475 16896
+ 474 16897
+ 16898 104
= 16899 8
+ 51 16898
+ 16901 603
= 16902 241
imp 16900 16903
imp 662 16904
all 16905
all 16906
all 16907
spec 691 16850 704
spec 16908 12841 16909
spec 16893 1 16910
spec 16879 16629 16911
spec 16866 0 16912
mp 643 16913 710
+ 16849 12840
= 16915 16628
+ 16858 12848
= 16917 16637
+ 51 16858
+ 16919 12896
= 16920 16682
imp 16918 16921
imp 643 16922
+ 16870 12864
= 16924 8
+ 51 16870
+ 16926 12904
= 16927 657
imp 16925 16928
imp 643 16929
all 16930
+ 16883 12876
= 16932 8
+ 51 16883
+ 16934 12912
= 16935 241
imp 16933 16936
imp 662 16937
all 16938
all 16939
+ 16897 104
= 16941 8
+ 51 16897
+ 16943 603
= 16944 241
imp 16942 16945
imp 662 16946
all 16947
all 16948
all 16949
spec 691 16849 704
spec 16950 12840 16951
spec 16940 1 16952
spec 16931 16628 16953
spec 16923 8 16954
mp 643 16955 710
+ 16848 12839
= 16957 16627
+ 16857 12847
= 16959 16636
+ 51 16857
+ 16961 12928
= 16962 16713
imp 16960 16963
imp 643 16964
+ 16869 12863
= 16966 8
+ 51 16869
+ 16968 12936
= 16969 657
imp 16967 16970
imp 643 16971
all 16972
+ 16882 12875
= 16974 8
+ 51 16882
+ 16976 12944
= 16977 241
imp 16975 16978
imp 662 16979
all 16980
all 16981
+ 16896 104
= 16983 8
+ 51 16896
+ 16985 603
= 16986 241
imp 16984 16987
imp 662 16988
all 16989
all 16990
all 16991
spec 691 16848 704
spec 16992 12839 16993
spec 16982 1 16994
spec 16973 16627 16995
spec 16965 20 16996
mp 643 16997 710
+ 16847 12838
= 16999 16626
+ 16856 12846
= 17001 16635
+ 51 16856
+ 17003 12960
= 17004 16744
imp 17002 17005
imp 643 17006
+ 16868 12862
= 17008 8
+ 51 16868
+ 17010 12968
= 17011 657
imp 17009 17012
imp 643 17013
all 17014
+ 16881 12874
= 17016 8
+ 51 16881
+ 17018 12976
= 17019 241
imp 17017 17020
imp 662 17021
all 17022
all 17023
+ 16895 104
= 17025 8
+ 51 16895
+ 17027 603
= 17028 241
imp 17026 17029
imp 662 17030
all 17031
all 17032
all 17033
spec 691 16847 704
spec 17034 12838 17035
spec 17024 1 17036
spec 17015 16626 17037
spec 17007 104 17038
mp 643 17039 710
+ 16846 6778
= 17041 16625
+ 16855 6788
= 17043 16634
+ 51 16855
+ 17045 12988
= 17046 16775
imp 17044 17047
imp 715 17048
+ 16867 6808
= 17050 8
+ 51 16867
+ 17052 12994
= 17053 555
imp 17051 17054
imp 715 17055
all 17056
+ 16880 6822
= 17058 8
+ 51 16880
+ 17060 13000
= 17061 241
imp 17059 17062
imp 733 17063
all 17064
all 17065
+ 16894 104
= 17067 8
+ 51 16894
+ 17069 747
= 17070 241
imp 17068 17071
imp 733 17072
all 17073
all 17074
all 17075
spec 762 16846 763
spec 17076 6778 17077
spec 17066 54 17078
spec 17057 16625 17079
spec 17049 119 17080
mp 715 17081 769
+ 58 4318
+ 17083 6981
= 17084 16802
imp 14946 17085
imp 503 17086
+ 58 4333
+ 17088 6989
= 17089 555
imp 14952 17090
imp 503 17091
all 17092
+ 58 4349
+ 17094 6997
= 17095 241
imp 14959 17096
imp 560 17097
all 17098
all 17099
+ 58 5536
+ 17101 603
= 17102 241
imp 5741 17103
imp 560 17104
all 17105
all 17106
all 17107
spec 619 4306 632
spec 17108 6777 17109
spec 17100 54 17110
spec 17093 13467 17111
spec 17087 231 17112
mp 503 17113 638
mp 14944 17114 15028
mp 17042 17082 17115
mp 17000 17040 17116
mp 16958 16998 17117
mp 16916 16956 17118
mp 16854 16914 17119
= 15463 16851
+ 470 16859
= 15455 17122
+ 17122 0
= 15456 17124
imp 13026 17125
imp 17123 17126
= 15477 8
= 15478 11
imp 13030 17129
imp 17128 17130
all 17131
= 15499 8
+ 15499 20
= 17134 11
imp 211 17135
imp 17133 17136
all 17137
all 17138
spec 218 15463 370
spec 17139 12634 17140
spec 17132 16851 17141
spec 17127 12842 17142
= 15455 0
+ 4312 10458
+ 4311 10457
= 17146 16850
+ 4323 10464
= 17148 16859
+ 4326 10467
= 17150 16862
imp 17149 17151
imp 643 17152
+ 4338 10474
= 17154 8
+ 4341 10477
= 17156 657
imp 17155 17157
imp 643 17158
all 17159
+ 4354 10485
= 17161 8
+ 4357 10488
= 17163 241
imp 17162 17164
imp 662 17165
all 17166
all 17167
spec 5551 10457 5552
spec 17168 1 17169
spec 17160 16850 17170
spec 17153 0 17171
mp 643 17172 710
+ 4310 10456
= 17174 16849
+ 4322 10463
= 17176 16858
+ 4373 10518
= 17178 16919
imp 17177 17179
imp 643 17180
+ 4337 10473
= 17182 8
+ 4380 10525
= 17184 657
imp 17183 17185
imp 643 17186
all 17187
+ 4353 10484
= 17189 8
+ 4388 10533
= 17191 241
imp 17190 17192
imp 662 17193
all 17194
all 17195
spec 14844 10456 14845
spec 17196 1 17197
spec 17188 16849 17198
spec 17181 8 17199
mp 643 17200 710
+ 4309 10455
= 17202 16848
+ 4321 10462
= 17204 16857
+ 4404 10560
= 17206 16961
imp 17205 17207
imp 643 17208
+ 4336 10472
= 17210 8
+ 4411 10567
= 17212 657
imp 17211 17213
imp 643 17214
all 17215
+ 4352 10483
= 17217 8
+ 4419 10575
= 17219 241
imp 17218 17220
imp 662 17221
all 17222
all 17223
spec 5632 10455 5633
spec 17224 1 17225
spec 17216 16848 17226
spec 17209 20 17227
mp 643 17228 710
+ 4308 10157
= 17230 16847
+ 4320 10166
= 17232 16856
+ 4435 10602
= 17234 17003
imp 17233 17235
imp 643 17236
+ 4335 10178
= 17238 8
+ 4442 10609
= 17240 657
imp 17239 17241
imp 643 17242
all 17243
+ 4351 10191
= 17245 8
+ 4450 10617
= 17247 241
imp 17246 17248
imp 662 17249
all 17250
all 17251
spec 5671 10157 5672
spec 17252 1 17253
spec 17244 16847 17254
spec 17237 104 17255
mp 643 17256 710
+ 4307 10156
= 17258 16846
+ 4319 10165
= 17260 16855
+ 4466 10355
= 17262 17045
imp 17261 17263
imp 643 17264
+ 4334 10177
= 17266 8
+ 4473 10362
= 17268 657
imp 17267 17269
imp 643 17270
all 17271
+ 4350 10190
= 17273 8
+ 4481 10370
= 17275 241
imp 17274 17276
imp 662 17277
all 17278
all 17279
spec 5710 10156 5711
spec 17280 1 17281
spec 17272 16846 17282
spec 17265 119 17283
mp 643 17284 710
+ 4497 10393
= 17286 17083
imp 15200 17287
imp 715 17288
+ 4504 10398
= 17290 555
imp 15206 17291
imp 715 17292
all 17293
+ 4512 10404
= 17295 241
imp 15213 17296
imp 733 17297
all 17298
all 17299
+ 5742 747
= 17301 241
imp 5741 17302
imp 733 17303
all 17304
all 17305
all 17306
spec 762 4306 763
spec 17307 491 17308
spec 17300 54 17309
spec 17294 4306 17310
spec 17289 231 17311
mp 715 17312 769
mp 15198 17313 15245
mp 17259 17285 17314
mp 17231 17257 17315
mp 17203 17229 17316
mp 17175 17201 17317
mp 17147 17173 17318
= 15455 5873
imp 11806 17320
imp 15252 17321
= 15477 11
imp 7366 17323
imp 9530 17324
all 17325
spec 15265 231 15266
spec 17326 4312 17327
spec 17322 10458 17328
mp 4614 17329 4753
mp 10692 17330 10804
subst 17144 17145 16851 17319 17331
mp 17121 17143 17332
mp 13025 17333 13366
subst 16832 16852 16630 17120 17334
mp 16831 16845 17335
subst 16624 16631 15531 16830 17336
spec 221 15464 370
subst 16621 16622 15531 17337 17338
mp 16597 16620 17339
mp 2217 17340 2290
subst 15525 16339 15531 16596 17341
subst 15525 15531 15516 16338 17342
mp 15522 15523 17343
intro 17344
mp 15476 15520 17345
+ 15466 0
= 17347 15455
imp 17348 86
all 17349
imp 17350 86
+ 15482 0
= 17352 15477
imp 17353 86
all 17354
imp 17355 86
+ 15477 8
= 15488 17357
imp 17358 86
all 17359
imp 17360 86
imp 2919 17361
imp 17356 17362
+ 15899 0
= 17364 15499
imp 17365 86
all 17366
imp 17367 86
+ 15901 0
+ 15499 8
= 17369 17370
imp 17371 86
all 17372
imp 17373 86
imp 100 17374
imp 17368 17375
all 17376
+ 381 378
+ 17378 531
+ 17379 0
= 17380 104
imp 17381 86
all 17382
imp 17383 86
+ 17379 20
+ 17385 0
= 17386 127
imp 17387 86
all 17388
imp 17389 86
imp 100 17390
imp 17384 17391
all 17392
all 17393
spec 136 15515 370
spec 17394 15463 17395
spec 17377 2939 17396
spec 17363 12634 17397
+ 232 0
= 17399 381
imp 17400 86
all 17401
imp 17402 86
+ 15481 0
= 17404 531
imp 17405 86
all 17406
imp 17407 86
= 17352 9639
imp 17409 86
all 17410
imp 17411 86
imp 11902 17412
imp 17408 17413
+ 15898 0
= 17415 561
imp 17416 86
all 17417
imp 17418 86
+ 16152 0
= 17420 15366
imp 17421 86
all 17422
imp 17423 86
imp 100 17424
imp 17419 17425
all 17426
+ 17378 0
= 17428 104
imp 17429 86
all 17430
imp 17431 86
+ 17378 20
+ 17433 0
= 17434 127
imp 17435 86
all 17436
imp 17437 86
imp 100 17438
imp 17432 17439
all 17440
all 17441
spec 136 15514 370
spec 17442 378 17443
spec 17427 230 17444
spec 17414 231 17445
= 15514 378
= 17404 8
imp 17448 86
all 17449
imp 17450 86
imp 16162 17451
spec 102 15514 370
spec 17452 378 17453
mp 17447 17454 370
mp 17403 17446 17455
mp 11888 17456 11954
mp 17351 17398 17457
mp 15452 17458 370
mp 15472 17346 17459
mp 15462 15465 17460
intro 17461
mp 15453 15454 17462
mp 15344 15448 17463
= 12793 381
imp 17465 86
all 17466
imp 17467 86
imp 17468 86
spec 12810 378 12811
+ 15466 381
s 17471
+ 17472 0
= 17473 17471
imp 17474 86
all 17475
imp 17476 86
+ 15515 378
spec 164 17478 370
+ 15455 12792
+ 17480 0
= 17481 17471
imp 17482 86
all 17483
imp 17484 86
= 17473 17480
imp 17486 86
all 17487
imp 17488 86
+ 15482 531
s 17490
+ 17491 0
+ 15477 12799
= 17492 17493
imp 17494 86
all 17495
imp 17496 86
+ 17493 0
= 17498 8
imp 17499 86
all 17500
imp 17501 86
= 17492 8
imp 17503 86
all 17504
imp 17505 86
imp 17502 17506
imp 17497 17507
+ 15899 561
s 17509
+ 17510 0
= 17511 20
imp 17512 86
all 17513
imp 17514 86
= 17511 8
imp 17516 86
all 17517
imp 17518 86
imp 100 17519
imp 17515 17520
all 17521
+ 15463 12823
s 17478
spec 117 17524 370
spec 17522 17523 17525
spec 17508 17478 17526
+ 17524 1
= 17528 17523
spec 17487 1 370
+ 17472 1
= 17531 0
= 0 17480
= 17480 0
+ 16851 12835
+ 16850 12834
= 17536 15530
+ 16859 12854
= 17538 15551
+ 16862 12858
= 17540 15555
imp 17539 17541
imp 643 17542
+ 2429 12043
+ 474 17544
+ 473 17545
+ 472 17546
+ 16871 17547
= 17548 8
+ 51 17547
+ 16874 17550
= 17551 657
imp 17549 17552
imp 643 17553
all 17554
+ 3000 12057
+ 475 17556
+ 474 17557
+ 473 17558
+ 16884 17559
= 17560 8
+ 51 17559
+ 16887 17562
= 17563 241
imp 17561 17564
imp 662 17565
all 17566
all 17567
spec 16908 12834 16909
spec 17568 1 17569
spec 17555 15530 17570
spec 17543 0 17571
mp 643 17572 710
+ 16849 12833
= 17574 15529
+ 16858 12853
= 17576 15550
+ 16919 12898
= 17578 15610
imp 17577 17579
imp 643 17580
+ 16870 17546
= 17582 8
+ 51 17546
+ 16926 17584
= 17585 657
imp 17583 17586
imp 643 17587
all 17588
+ 16883 17558
= 17590 8
+ 51 17558
+ 16934 17592
= 17593 241
imp 17591 17594
imp 662 17595
all 17596
all 17597
spec 16950 12833 16951
spec 17598 1 17599
spec 17589 15529 17600
spec 17581 8 17601
mp 643 17602 710
+ 16848 12832
= 17604 15528
+ 16857 12852
= 17606 15549
+ 16961 12930
= 17608 15653
imp 17607 17609
imp 643 17610
+ 16869 17545
= 17612 8
+ 51 17545
+ 16968 17614
= 17615 657
imp 17613 17616
imp 643 17617
all 17618
+ 16882 17557
= 17620 8
+ 51 17557
+ 16976 17622
= 17623 241
imp 17621 17624
imp 662 17625
all 17626
all 17627
spec 16992 12832 16993
spec 17628 1 17629
spec 17619 15528 17630
spec 17611 20 17631
mp 643 17632 710
+ 16847 12831
= 17634 15527
+ 16856 12851
= 17636 15548
+ 17003 12962
= 17638 15696
imp 17637 17639
imp 643 17640
+ 16868 17544
= 17642 8
+ 51 17544
+ 17010 17644
= 17645 657
imp 17643 17646
imp 643 17647
all 17648
+ 16881 17556
= 17650 8
+ 51 17556
+ 17018 17652
= 17653 241
imp 17651 17654
imp 662 17655
all 17656
all 17657
spec 17034 12831 17035
spec 17658 1 17659
spec 17649 15527 17660
spec 17641 104 17661
mp 643 17662 710
+ 16846 6769
= 17664 15526
+ 16855 6795
= 17666 15547
+ 17045 12990
= 17668 15739
imp 17667 17669
imp 715 17670
+ 16867 12043
= 17672 8
+ 58 12043
+ 17052 17674
= 17675 555
imp 17673 17676
imp 715 17677
all 17678
+ 16880 12057
= 17680 8
+ 58 12057
+ 17060 17682
= 17683 241
imp 17681 17684
imp 733 17685
all 17686
all 17687
spec 17076 6769 17077
spec 17688 54 17689
spec 17679 15526 17690
spec 17671 119 17691
mp 715 17692 769
+ 4306 6768
= 17694 13458
+ 4318 6794
= 17696 13484
+ 17083 6983
= 17698 15779
imp 17697 17699
imp 503 17700
+ 4333 12042
= 17702 8
+ 17088 12206
= 17704 555
imp 17703 17705
imp 503 17706
all 17707
+ 4349 12056
= 17709 8
+ 17094 12214
= 17711 241
imp 17710 17712
imp 560 17713
all 17714
all 17715
spec 17108 6768 17109
spec 17716 54 17717
spec 17708 13458 17718
spec 17701 231 17719
mp 503 17720 638
+ 4528 7011
= 17722 13769
imp 13766 17723
imp 715 17724
+ 4535 12230
= 17726 555
imp 13774 17727
imp 715 17728
all 17729
+ 4543 12236
= 17731 241
imp 13782 17732
imp 733 17733
all 17734
all 17735
spec 15000 479 15001
spec 17736 54 17737
spec 17730 3023 17738
spec 17725 230 17739
mp 715 17740 769
mp 13764 17741 13859
mp 17695 17721 17742
mp 17665 17693 17743
mp 17635 17663 17744
mp 17605 17633 17745
mp 17575 17603 17746
mp 17537 17573 17747
= 12823 12835
= 17480 17124
imp 12837 17750
imp 17123 17751
= 12799 0
= 17493 11
imp 17753 17754
imp 17128 17755
all 17756
spec 17139 12823 17140
spec 17757 16851 17758
spec 17752 12835 17759
mp 17121 17760 17332
mp 17749 17761 13370
subst 17534 17535 15531 17748 17762
refl 17523
law 17764
subst 17533 17523 15531 17763 17765
= 17524 15531
= 17472 16598
= 17531 16600
imp 2235 17769
imp 17768 17770
= 17491 8
+ 17491 1
= 17773 11
imp 2235 17774
imp 17772 17775
all 17776
= 17510 8
+ 17510 20
= 17779 11
imp 211 17780
imp 17778 17781
all 17782
all 17783
spec 218 17524 370
spec 17784 1 17785
spec 17777 15531 17786
spec 17771 1943 17787
= 17472 0
+ 54 17478
+ 54 17471
= 17791 0
= 17478 16630
= 17471 0
= 17791 1590
imp 17794 17795
imp 1588 17796
= 17490 0
+ 54 17490
= 17799 11
imp 17798 17800
imp 1594 17801
all 17802
spec 1605 17478 1606
spec 17803 1193 17804
spec 17797 16630 17805
mp 1586 17806 1708
+ 15538 4312
+ 15537 4311
= 17809 16629
+ 15545 4323
= 17811 16638
+ 15553 4326
= 17813 16641
imp 17812 17814
imp 643 17815
+ 15562 4338
= 17817 8
+ 15565 4341
= 17819 657
imp 17818 17820
imp 643 17821
all 17822
+ 15574 4354
= 17824 8
+ 15577 4357
= 17826 241
imp 17825 17827
imp 662 17828
all 17829
all 17830
spec 15597 4311 15598
spec 17831 1 17832
spec 17823 16629 17833
spec 17816 0 17834
mp 643 17835 710
+ 15536 4310
= 17837 16628
+ 15544 4322
= 17839 16637
+ 15608 4373
= 17841 16682
imp 17840 17842
imp 643 17843
+ 15561 4337
= 17845 8
+ 15616 4380
= 17847 657
imp 17846 17848
imp 643 17849
all 17850
+ 15573 4353
= 17852 8
+ 15624 4388
= 17854 241
imp 17853 17855
imp 662 17856
all 17857
all 17858
spec 15640 4310 15641
spec 17859 1 17860
spec 17851 16628 17861
spec 17844 8 17862
mp 643 17863 710
+ 15535 4309
= 17865 16627
+ 15543 4321
= 17867 16636
+ 15651 4404
= 17869 16713
imp 17868 17870
imp 643 17871
+ 15560 4336
= 17873 8
+ 15659 4411
= 17875 657
imp 17874 17876
imp 643 17877
all 17878
+ 15572 4352
= 17880 8
+ 15667 4419
= 17882 241
imp 17881 17883
imp 662 17884
all 17885
all 17886
spec 15683 4309 15684
spec 17887 1 17888
spec 17879 16627 17889
spec 17872 20 17890
mp 643 17891 710
+ 15534 4308
= 17893 16626
+ 15542 4320
= 17895 16635
+ 15694 4435
= 17897 16744
imp 17896 17898
imp 643 17899
+ 15559 4335
= 17901 8
+ 15702 4442
= 17903 657
imp 17902 17904
imp 643 17905
all 17906
+ 15571 4351
= 17908 8
+ 15710 4450
= 17910 241
imp 17909 17911
imp 662 17912
all 17913
all 17914
spec 15726 4308 15727
spec 17915 1 17916
spec 17907 16626 17917
spec 17900 104 17918
mp 643 17919 710
+ 9816 4307
= 17921 16625
+ 9825 4319
= 17923 16634
+ 15737 4466
= 17925 16775
imp 17924 17926
imp 503 17927
+ 9843 4334
= 17929 8
+ 15745 4473
= 17931 555
imp 17930 17932
imp 503 17933
all 17934
+ 9856 4350
= 17936 8
+ 15753 4481
= 17938 241
imp 17937 17939
imp 560 17940
all 17941
all 17942
spec 15767 4307 15768
spec 17943 54 17944
spec 17935 16625 17945
spec 17928 119 17946
mp 503 17947 638
+ 10067 4497
= 17949 16802
imp 14093 17950
imp 503 17951
+ 10075 4504
= 17953 555
imp 14099 17954
imp 503 17955
all 17956
+ 10083 4512
= 17958 241
imp 14106 17959
imp 560 17960
all 17961
all 17962
spec 10097 4306 10098
spec 17963 54 17964
spec 17957 13467 17965
spec 17952 231 17966
mp 503 17967 638
mp 14091 17968 14138
mp 17922 17948 17969
mp 17894 17920 17970
mp 17866 17892 17971
mp 17838 17864 17972
mp 17810 17836 17973
= 17471 15889
imp 4165 17975
imp 15888 17976
= 17490 11
imp 4618 17978
imp 15893 17979
all 17980
spec 15906 378 15907
spec 17981 15538 17982
spec 17977 4312 17983
mp 15886 17984 16332
mp 4614 17985 4753
subst 17794 17808 16630 17974 17986
mp 17793 17807 17987
subst 17792 16631 15531 16830 17988
spec 221 17478 370
subst 17789 17790 15531 17989 17990
mp 17767 17788 17991
mp 2217 17992 2290
subst 17532 16339 15531 16596 17993
subst 17532 15531 17523 17766 17994
mp 17529 17530 17995
intro 17996
mp 17489 17527 17997
+ 15455 0
= 17999 15466
imp 18000 86
all 18001
imp 18002 86
+ 15477 0
= 18004 15482
imp 18005 86
all 18006
imp 18007 86
+ 15482 8
= 17498 18009
imp 18010 86
all 18011
imp 18012 86
imp 12804 18013
imp 18008 18014
+ 15499 0
= 18016 15899
imp 18017 86
all 18018
imp 18019 86
+ 17134 0
+ 15899 8
= 18021 18022
imp 18023 86
all 18024
imp 18025 86
imp 100 18026
imp 18020 18027
all 18028
+ 590 381
+ 18030 0
= 18031 104
imp 18032 86
all 18033
imp 18034 86
+ 18030 20
+ 18036 0
= 18037 127
imp 18038 86
all 18039
imp 18040 86
imp 100 18041
imp 18035 18042
all 18043
all 18044
spec 136 15463 370
spec 18045 15515 18046
spec 18029 12823 18047
spec 18015 378 18048
= 2886 232
imp 18050 86
all 18051
imp 18052 86
= 12573 15481
imp 18054 86
all 18055
imp 18056 86
+ 15481 8
= 18004 18058
imp 18059 86
all 18060
imp 18061 86
imp 12565 18062
imp 18057 18063
= 12587 15898
imp 18065 86
all 18066
imp 18067 86
+ 15898 8
= 12593 18069
imp 18070 86
all 18071
imp 18072 86
imp 100 18073
imp 18068 18074
all 18075
+ 590 0
= 18077 104
imp 18078 86
all 18079
imp 18080 86
+ 590 20
+ 18082 0
= 18083 127
imp 18084 86
all 18085
imp 18086 86
imp 100 18087
imp 18081 18088
all 18089
all 18090
spec 136 378 370
spec 18091 15514 18092
spec 18076 231 18093
spec 18064 230 18094
= 378 15514
spec 15402 15514 15403
= 0 232
refl 15514
law 18099
subst 18098 15514 378 370 18100
mp 18096 18097 18101
mp 18053 18095 18102
mp 375 18103 12622
mp 18003 18049 18104
mp 17468 18105 370
mp 17485 17998 18106
mp 17477 17479 18107
intro 18108
mp 17469 17470 18109
mp 15444 17464 18110
mp 12635 15440 18111
mp 377 12633 18112
intro 18113
= 11 378
imp 18115 86
all 18116
imp 18117 86
imp 18118 7366
imp 11902 18119
spec 197 230 370
spec 18120 231 18121
s 230
+ 18123 0
= 18124 361
imp 18125 86
all 18126
imp 18127 86
imp 18128 86
= 363 8
imp 18130 86
all 18131
imp 18132 86
imp 18133 86
= 11 361
imp 18135 86
all 18136
imp 18137 86
imp 18134 18138
spec 208 231 370
spec 18139 230 18140
+ 230 361
s 18142
+ 18143 0
= 18144 18142
imp 18145 86
all 18146
imp 18147 86
+ 231 230
spec 164 18149 370
+ 361 18123
+ 18151 0
= 18152 18142
imp 18153 86
all 18154
imp 18155 86
= 18144 18151
imp 18157 86
all 18158
imp 18159 86
+ 361 378
s 18161
+ 18162 0
+ 378 362
= 18163 18164
imp 18165 86
all 18166
imp 18167 86
+ 18164 0
= 18169 8
imp 18170 86
all 18171
imp 18172 86
= 18163 8
imp 18174 86
all 18175
imp 18176 86
imp 18173 18177
imp 18168 18178
+ 378 381
s 18180
+ 18181 0
= 18182 20
imp 18183 86
all 18184
imp 18185 86
= 18182 8
imp 18187 86
all 18188
imp 18189 86
imp 100 18190
imp 18186 18191
all 18192
+ 230 260
s 18149
spec 117 18195 370
spec 18193 18194 18196
spec 18179 18149 18197
+ 18195 1
= 18199 18194
spec 18158 1 370
+ 18143 1
= 18202 0
+ 571 6768
+ 473 18204
+ 472 18205
+ 223 18206
+ 470 18207
+ 51 18208
= 0 18151
= 18151 0
+ 571 480
+ 473 18212
+ 472 18213
+ 223 18214
+ 470 18215
+ 51 18216
+ 7070 18217
+ 7069 18216
= 18219 18208
+ 2429 516
+ 474 18221
+ 473 18222
+ 472 18223
+ 223 18224
+ 7079 18225
+ 2429 6794
+ 474 18227
+ 473 18228
+ 472 18229
+ 223 18230
= 18226 18231
+ 51 18225
+ 7083 18233
+ 51 18231
= 18234 18235
imp 18232 18236
imp 643 18237
+ 3000 544
+ 475 18239
+ 474 18240
+ 473 18241
+ 472 18242
+ 7093 18243
= 18244 8
+ 51 18243
+ 7097 18246
= 18247 657
imp 18245 18248
imp 643 18249
all 18250
+ 3001 574
+ 476 18252
+ 475 18253
+ 474 18254
+ 473 18255
+ 7108 18256
= 18257 8
+ 51 18256
+ 7112 18259
= 18260 241
imp 18258 18261
imp 662 18262
all 18263
all 18264
+ 476 8127
+ 475 18266
+ 474 18267
+ 18268 104
= 18269 8
+ 51 18268
+ 18271 603
= 18272 241
imp 18270 18273
imp 662 18274
all 18275
all 18276
all 18277
spec 691 7069 704
spec 18278 18216 18279
spec 18265 1 18280
spec 18251 18208 18281
spec 18238 0 18282
mp 643 18283 710
+ 7068 18215
= 18285 18207
+ 7078 18224
= 18287 18230
+ 51 18224
+ 7143 18289
+ 51 18230
= 18290 18291
imp 18288 18292
imp 643 18293
+ 7092 18242
= 18295 8
+ 51 18242
+ 7151 18297
= 18298 657
imp 18296 18299
imp 643 18300
all 18301
+ 7107 18255
= 18303 8
+ 51 18255
+ 7160 18305
= 18306 241
imp 18304 18307
imp 662 18308
all 18309
all 18310
+ 18267 104
= 18312 8
+ 51 18267
+ 18314 603
= 18315 241
imp 18313 18316
imp 662 18317
all 18318
all 18319
all 18320
spec 691 7068 704
spec 18321 18215 18322
spec 18311 1 18323
spec 18302 18207 18324
spec 18294 8 18325
mp 643 18326 710
+ 7067 18214
= 18328 18206
+ 7077 18223
= 18330 18229
+ 51 18223
+ 7188 18332
+ 51 18229
= 18333 18334
imp 18331 18335
imp 643 18336
+ 7091 18241
= 18338 8
+ 51 18241
+ 7196 18340
= 18341 657
imp 18339 18342
imp 643 18343
all 18344
+ 7106 18254
= 18346 8
+ 51 18254
+ 7205 18348
= 18349 241
imp 18347 18350
imp 662 18351
all 18352
all 18353
+ 18266 104
= 18355 8
+ 51 18266
+ 18357 603
= 18358 241
imp 18356 18359
imp 662 18360
all 18361
all 18362
all 18363
spec 691 7067 704
spec 18364 18214 18365
spec 18354 1 18366
spec 18345 18206 18367
spec 18337 20 18368
mp 643 18369 710
+ 6779 18213
= 18371 18205
+ 6789 18222
= 18373 18228
+ 51 18222
+ 7233 18375
+ 51 18228
= 18376 18377
imp 18374 18378
imp 643 18379
+ 6809 18240
= 18381 8
+ 51 18240
+ 7241 18383
= 18384 657
imp 18382 18385
imp 643 18386
all 18387
+ 6823 18253
= 18389 8
+ 51 18253
+ 7250 18391
= 18392 241
imp 18390 18393
imp 662 18394
all 18395
all 18396
+ 51 8127
+ 18398 603
= 18399 241
imp 8249 18400
imp 662 18401
all 18402
all 18403
all 18404
spec 691 6779 704
spec 18405 18213 18406
spec 18397 1 18407
spec 18388 18205 18408
spec 18380 104 18409
mp 643 18410 710
+ 6778 18212
= 18412 18204
+ 6788 18221
= 18414 18227
+ 51 18221
+ 6949 18416
+ 51 18227
= 18417 18418
imp 18415 18419
imp 643 18420
+ 6808 18239
= 18422 8
+ 51 18239
+ 6957 18424
= 18425 657
imp 18423 18426
imp 643 18427
all 18428
+ 6822 18252
= 18430 8
+ 51 18252
+ 6965 18432
= 18433 241
imp 18431 18434
imp 662 18435
all 18436
all 18437
spec 8296 18212 8297
spec 18438 1 18439
spec 18429 18204 18440
spec 18421 119 18441
mp 643 18442 710
+ 6777 480
= 18444 6768
+ 6787 516
= 18446 6794
+ 58 516
+ 6981 18448
+ 58 6794
= 18449 18450
imp 18447 18451
imp 715 18452
+ 6807 544
= 18454 8
+ 58 544
+ 6989 18456
= 18457 555
imp 18455 18458
imp 715 18459
all 18460
+ 6821 574
= 18462 8
+ 58 574
+ 6997 18464
= 18465 241
imp 18463 18466
imp 733 18467
all 18468
all 18469
+ 8328 747
= 18471 241
imp 8327 18472
imp 733 18473
all 18474
all 18475
all 18476
spec 762 6777 763
spec 18477 480 18478
spec 18470 54 18479
spec 18461 6768 18480
spec 18453 231 18481
mp 715 18482 769
+ 7009 911
= 18484 7011
imp 909 18485
imp 503 18486
+ 7015 919
= 18488 555
imp 917 18489
imp 503 18490
all 18491
+ 7021 928
= 18493 241
imp 926 18494
imp 560 18495
all 18496
all 18497
spec 8364 479 8365
spec 18498 54 18499
spec 18492 479 18500
spec 18487 230 18501
mp 503 18502 638
mp 907 18503 1027
mp 18445 18483 18504
mp 18413 18443 18505
mp 18372 18411 18506
mp 18329 18370 18507
mp 18286 18327 18508
mp 18220 18284 18509
= 260 18217
= 361 7448
= 18123 0
+ 7448 0
= 18151 18514
imp 18513 18515
imp 18512 18516
= 362 0
= 18164 11
imp 18518 18519
imp 10705 18520
all 18521
+ 381 20
= 18523 11
imp 211 18524
imp 9525 18525
all 18526
all 18527
spec 218 230 370
spec 18528 260 18529
spec 18522 7070 18530
spec 18517 18217 18531
mp 7362 18532 7554
+ 54 230
= 18534 0
+ 1193 10458
+ 1192 10457
= 18537 18216
+ 1201 10464
= 18539 18225
+ 1206 10467
= 18541 18233
imp 18540 18542
imp 643 18543
+ 1213 10474
= 18545 8
+ 1218 10477
= 18547 657
imp 18546 18548
imp 643 18549
all 18550
+ 1226 10485
= 18552 8
+ 1231 10488
= 18554 241
imp 18553 18555
imp 662 18556
all 18557
all 18558
spec 1256 10457 1257
spec 18559 1 18560
spec 18551 18216 18561
spec 18544 0 18562
mp 643 18563 710
+ 1191 10456
= 18565 18215
+ 1200 10463
= 18567 18224
+ 1267 10518
= 18569 18289
imp 18568 18570
imp 643 18571
+ 1212 10473
= 18573 8
+ 1275 10525
= 18575 657
imp 18574 18576
imp 643 18577
all 18578
+ 1225 10484
= 18580 8
+ 1284 10533
= 18582 241
imp 18581 18583
imp 662 18584
all 18585
all 18586
spec 1301 10456 1302
spec 18587 1 18588
spec 18579 18215 18589
spec 18572 8 18590
mp 643 18591 710
+ 483 10455
= 18593 18214
+ 519 10462
= 18595 18223
+ 1312 10560
= 18597 18332
imp 18596 18598
imp 643 18599
+ 547 10472
= 18601 8
+ 1320 10567
= 18603 657
imp 18602 18604
imp 643 18605
all 18606
+ 577 10483
= 18608 8
+ 1329 10575
= 18610 241
imp 18609 18611
imp 662 18612
all 18613
all 18614
spec 1918 10455 1919
spec 18615 1 18616
spec 18607 18214 18617
spec 18600 20 18618
mp 643 18619 710
+ 482 10157
= 18621 18213
+ 518 10166
= 18623 18222
+ 776 10602
= 18625 18375
imp 18624 18626
imp 643 18627
+ 546 10178
= 18629 8
+ 784 10609
= 18631 657
imp 18630 18632
imp 643 18633
all 18634
+ 576 10191
= 18636 8
+ 793 10617
= 18638 241
imp 18637 18639
imp 662 18640
all 18641
all 18642
spec 1385 10157 1386
spec 18643 1 18644
spec 18635 18213 18645
spec 18628 104 18646
mp 643 18647 710
+ 481 10156
= 18649 18212
+ 517 10165
= 18651 18221
+ 821 10355
= 18653 18416
imp 18652 18654
imp 643 18655
+ 545 10177
= 18657 8
+ 829 10362
= 18659 657
imp 18658 18660
imp 643 18661
all 18662
+ 575 10190
= 18664 8
+ 838 10370
= 18666 241
imp 18665 18667
imp 662 18668
all 18669
all 18670
spec 1424 10156 1425
spec 18671 1 18672
spec 18663 18212 18673
spec 18656 119 18674
mp 643 18675 710
+ 866 10393
= 18677 18448
imp 1434 18678
imp 715 18679
+ 874 10398
= 18681 555
imp 1440 18682
imp 715 18683
all 18684
+ 883 10404
= 18686 241
imp 1447 18687
imp 733 18688
all 18689
all 18690
spec 11304 491 11305
spec 18691 54 18692
spec 18685 480 18693
spec 18680 231 18694
mp 715 18695 769
mp 1432 18696 1578
mp 18650 18676 18697
mp 18622 18648 18698
mp 18594 18620 18699
mp 18566 18592 18700
mp 18538 18564 18701
= 18534 1590
imp 11806 18703
imp 1588 18704
= 3871 11
imp 7366 18706
imp 1594 18707
all 18708
spec 1605 231 1606
spec 18709 1193 18710
spec 18705 10458 18711
mp 1586 18712 1708
mp 10692 18713 10804
subst 18535 18536 18217 18702 18714
spec 221 231 370
subst 18513 620 18217 18715 18716
mp 18511 18533 18717
subst 18211 18218 18209 18510 18718
refl 18194
law 18720
subst 18210 18194 18209 18719 18721
+ 18209 1943
+ 18208 496
= 18724 18208
+ 18231 512
= 18726 18231
+ 18235 1949
= 18728 18235
imp 18727 18729
imp 643 18730
+ 3000 12042
+ 475 18732
+ 474 18733
+ 473 18734
+ 472 18735
+ 18736 540
= 18737 8
+ 51 18736
+ 18739 1956
= 18740 657
imp 18738 18741
imp 643 18742
all 18743
+ 3001 12056
+ 476 18745
+ 475 18746
+ 474 18747
+ 473 18748
+ 18749 570
= 18750 8
+ 51 18749
+ 18752 1964
= 18753 241
imp 18751 18754
imp 662 18755
all 18756
all 18757
+ 3074 1240
+ 3041 18759
+ 477 18760
+ 476 18761
+ 475 18762
+ 474 18763
+ 18764 104
= 18765 8
+ 51 18764
+ 18767 603
= 18768 241
imp 18766 18769
imp 662 18770
all 18771
all 18772
all 18773
spec 691 18208 704
spec 18774 496 18775
spec 18758 1 18776
spec 18744 18208 18777
spec 18731 0 18778
mp 643 18779 710
+ 18207 495
= 18781 18207
+ 18230 511
= 18783 18230
+ 18291 646
= 18785 18291
imp 18784 18786
imp 643 18787
+ 18735 539
= 18789 8
+ 51 18735
+ 18791 654
= 18792 657
imp 18790 18793
imp 643 18794
all 18795
+ 18748 569
= 18797 8
+ 51 18748
+ 18799 665
= 18800 241
imp 18798 18801
imp 662 18802
all 18803
all 18804
+ 18763 104
= 18806 8
+ 51 18763
+ 18808 603
= 18809 241
imp 18807 18810
imp 662 18811
all 18812
all 18813
all 18814
spec 691 18207 704
spec 18815 495 18816
spec 18805 1 18817
spec 18796 18207 18818
spec 18788 8 18819
mp 643 18820 710
+ 18206 494
= 18822 18206
+ 18229 510
= 18824 18229
+ 18334 718
= 18826 18334
imp 18825 18827
imp 643 18828
+ 18734 538
= 18830 8
+ 51 18734
+ 18832 726
= 18833 657
imp 18831 18834
imp 643 18835
all 18836
+ 18747 568
= 18838 8
+ 51 18747
+ 18840 736
= 18841 241
imp 18839 18842
imp 662 18843
all 18844
all 18845
+ 18762 104
= 18847 8
+ 51 18762
+ 18849 603
= 18850 241
imp 18848 18851
imp 662 18852
all 18853
all 18854
all 18855
spec 691 18206 704
spec 18856 494 18857
spec 18846 1 18858
spec 18837 18206 18859
spec 18829 20 18860
mp 643 18861 710
+ 18205 493
= 18863 18205
+ 18228 509
= 18865 18228
+ 18377 775
= 18867 18377
imp 18866 18868
imp 643 18869
+ 18733 537
= 18871 8
+ 51 18733
+ 18873 783
= 18874 657
imp 18872 18875
imp 643 18876
all 18877
+ 18746 567
= 18879 8
+ 51 18746
+ 18881 792
= 18882 241
imp 18880 18883
imp 662 18884
all 18885
all 18886
+ 18761 104
= 18888 8
+ 51 18761
+ 18890 603
= 18891 241
imp 18889 18892
imp 662 18893
all 18894
all 18895
all 18896
spec 691 18205 704
spec 18897 493 18898
spec 18887 1 18899
spec 18878 18205 18900
spec 18870 104 18901
mp 643 18902 710
+ 18204 492
= 18904 18204
+ 18227 508
= 18906 18227
+ 18418 820
= 18908 18418
imp 18907 18909
imp 643 18910
+ 18732 536
= 18912 8
+ 51 18732
+ 18914 828
= 18915 657
imp 18913 18916
imp 643 18917
all 18918
+ 18745 566
= 18920 8
+ 51 18745
+ 18922 837
= 18923 241
imp 18921 18924
imp 662 18925
all 18926
all 18927
+ 18760 104
= 18929 8
+ 51 18760
+ 18931 603
= 18932 241
imp 18930 18933
imp 662 18934
all 18935
all 18936
all 18937
spec 691 18204 704
spec 18938 492 18939
spec 18928 1 18940
spec 18919 18204 18941
spec 18911 119 18942
mp 643 18943 710
+ 6768 491
= 18945 6768
+ 6794 507
= 18947 6794
+ 18450 865
= 18949 18450
imp 18948 18950
imp 503 18951
+ 12042 535
= 18953 8
+ 58 12042
+ 18955 873
= 18956 555
imp 18954 18957
imp 503 18958
all 18959
+ 12056 565
= 18961 8
+ 58 12056
+ 18963 882
= 18964 241
imp 18962 18965
imp 560 18966
all 18967
all 18968
+ 18759 104
= 18970 8
+ 58 18759
+ 18972 603
= 18973 241
imp 18971 18974
imp 560 18975
all 18976
all 18977
all 18978
spec 619 6768 632
spec 18979 491 18980
spec 18969 54 18981
spec 18960 6768 18982
spec 18952 231 18983
mp 503 18984 638
+ 7011 910
= 18986 7011
imp 1473 18987
imp 503 18988
+ 12230 918
= 18990 555
imp 1479 18991
imp 503 18992
all 18993
+ 12236 927
= 18995 241
imp 1486 18996
imp 560 18997
all 18998
all 18999
+ 58 1240
+ 19001 603
= 19002 241
imp 1494 19003
imp 560 19004
all 19005
all 19006
all 19007
spec 619 479 632
spec 19008 490 19009
spec 19000 54 19010
spec 18994 479 19011
spec 18989 230 19012
mp 503 19013 638
mp 1471 19014 1577
mp 18946 18985 19015
mp 18905 18944 19016
mp 18864 18903 19017
mp 18823 18862 19018
mp 18782 18821 19019
mp 18725 18780 19020
= 18195 18209
+ 470 18231
= 18143 19023
+ 19023 0
= 18202 19025
imp 2235 19026
imp 19024 19027
= 18162 8
+ 18162 1
= 19030 11
imp 2235 19031
imp 19029 19032
all 19033
= 18181 8
+ 18181 20
= 19036 11
imp 211 19037
imp 19035 19038
all 19039
all 19040
spec 218 18195 370
spec 19041 1 19042
spec 19034 18209 19043
spec 19028 1943 19044
= 18143 0
+ 54 18149
+ 54 18142
= 19048 0
+ 472 9817
+ 223 19050
+ 470 19051
+ 51 19052
+ 1193 19053
+ 1192 19052
= 19055 18208
+ 473 9826
+ 472 19057
+ 223 19058
+ 1201 19059
= 19060 18231
+ 51 19059
+ 1206 19062
= 19063 18235
imp 19061 19064
imp 643 19065
+ 474 9844
+ 473 19067
+ 472 19068
+ 1213 19069
= 19070 8
+ 51 19069
+ 1218 19072
= 19073 657
imp 19071 19074
imp 643 19075
all 19076
+ 475 9857
+ 474 19078
+ 473 19079
+ 1226 19080
= 19081 8
+ 51 19080
+ 1231 19083
= 19084 241
imp 19082 19085
imp 662 19086
all 19087
all 19088
spec 1256 19052 1257
spec 19089 1 19090
spec 19077 18208 19091
spec 19066 0 19092
mp 643 19093 710
+ 1191 19051
= 19095 18207
+ 1200 19058
= 19097 18230
+ 51 19058
+ 1267 19099
= 19100 18291
imp 19098 19101
imp 643 19102
+ 1212 19068
= 19104 8
+ 51 19068
+ 1275 19106
= 19107 657
imp 19105 19108
imp 643 19109
all 19110
+ 1225 19079
= 19112 8
+ 51 19079
+ 1284 19114
= 19115 241
imp 19113 19116
imp 662 19117
all 19118
all 19119
spec 1301 19051 1302
spec 19120 1 19121
spec 19111 18207 19122
spec 19103 8 19123
mp 643 19124 710
+ 483 19050
= 19126 18206
+ 519 19057
= 19128 18229
+ 51 19057
+ 1312 19130
= 19131 18334
imp 19129 19132
imp 643 19133
+ 547 19067
= 19135 8
+ 51 19067
+ 1320 19137
= 19138 657
imp 19136 19139
imp 643 19140
all 19141
+ 577 19078
= 19143 8
+ 51 19078
+ 1329 19145
= 19146 241
imp 19144 19147
imp 662 19148
all 19149
all 19150
spec 1918 19050 1919
spec 19151 1 19152
spec 19142 18206 19153
spec 19134 20 19154
mp 643 19155 710
+ 482 9817
= 19157 18205
+ 518 9826
= 19159 18228
+ 51 9826
+ 776 19161
= 19162 18377
imp 19160 19163
imp 643 19164
+ 546 9844
= 19166 8
+ 51 9844
+ 784 19168
= 19169 657
imp 19167 19170
imp 643 19171
all 19172
+ 576 9857
= 19174 8
+ 51 9857
+ 793 19176
= 19177 241
imp 19175 19178
imp 662 19179
all 19180
all 19181
spec 1385 9817 1386
spec 19182 1 19183
spec 19173 18205 19184
spec 19165 104 19185
mp 643 19186 710
+ 481 9816
= 19188 18204
+ 517 9825
= 19190 18227
+ 821 10024
= 19192 18418
imp 19191 19193
imp 643 19194
+ 545 9843
= 19196 8
+ 829 10032
= 19198 657
imp 19197 19199
imp 643 19200
all 19201
+ 575 9856
= 19203 8
+ 838 10040
= 19205 241
imp 19204 19206
imp 662 19207
all 19208
all 19209
spec 1424 9816 1425
spec 19210 1 19211
spec 19202 18204 19212
spec 19195 119 19213
mp 643 19214 710
+ 866 10067
= 19216 18450
imp 6980 19217
imp 715 19218
+ 874 10075
= 19220 555
imp 6988 19221
imp 715 19222
all 19223
+ 883 10083
= 19225 241
imp 6996 19226
imp 733 19227
all 19228
all 19229
spec 11304 6777 11305
spec 19230 54 19231
spec 19224 6768 19232
spec 19219 231 19233
mp 715 19234 769
mp 6978 19235 7041
mp 19189 19215 19236
mp 19158 19187 19237
mp 19127 19156 19238
mp 19096 19125 19239
mp 19056 19094 19240
= 18149 19053
= 18142 0
= 19048 1590
imp 19243 19244
imp 1588 19245
= 18161 0
+ 54 18161
= 19248 11
imp 19247 19249
imp 1594 19250
all 19251
spec 1605 18149 1606
spec 19252 1193 19253
spec 19246 19053 19254
mp 1586 19255 1708
+ 10458 7070
+ 10457 7069
= 19258 19052
+ 10464 7079
= 19260 19059
+ 10467 7083
= 19262 19062
imp 19261 19263
imp 643 19264
+ 10474 7093
= 19266 8
+ 10477 7097
= 19268 657
imp 19267 19269
imp 643 19270
all 19271
+ 10485 7108
= 19273 8
+ 10488 7112
= 19275 241
imp 19274 19276
imp 662 19277
all 19278
all 19279
spec 10507 7069 10508
spec 19280 1 19281
spec 19272 19052 19282
spec 19265 0 19283
mp 643 19284 710
+ 10456 7068
= 19286 19051
+ 10463 7078
= 19288 19058
+ 10518 7143
= 19290 19099
imp 19289 19291
imp 643 19292
+ 10473 7092
= 19294 8
+ 10525 7151
= 19296 657
imp 19295 19297
imp 643 19298
all 19299
+ 10484 7107
= 19301 8
+ 10533 7160
= 19303 241
imp 19302 19304
imp 662 19305
all 19306
all 19307
spec 10549 7068 10550
spec 19308 1 19309
spec 19300 19051 19310
spec 19293 8 19311
mp 643 19312 710
+ 10455 7067
= 19314 19050
+ 10462 7077
= 19316 19057
+ 10560 7188
= 19318 19130
imp 19317 19319
imp 643 19320
+ 10472 7091
= 19322 8
+ 10567 7196
= 19324 657
imp 19323 19325
imp 643 19326
all 19327
+ 10483 7106
= 19329 8
+ 10575 7205
= 19331 241
imp 19330 19332
imp 662 19333
all 19334
all 19335
spec 10591 7067 10592
spec 19336 1 19337
spec 19328 19050 19338
spec 19321 20 19339
mp 643 19340 710
+ 10602 7233
= 19342 19161
imp 10312 19343
imp 643 19344
+ 10609 7241
= 19346 657
imp 10319 19347
imp 643 19348
all 19349
+ 10617 7250
= 19351 241
imp 10327 19352
imp 662 19353
all 19354
all 19355
spec 16277 6779 16278
spec 19356 1 19357
spec 19350 9817 19358
spec 19345 104 19359
mp 643 19360 710
mp 10310 19361 10426
mp 19315 19341 19362
mp 19287 19313 19363
mp 19259 19285 19364
= 18142 10695
imp 7366 19366
imp 10694 19367
= 18161 11
imp 4161 19369
imp 10699 19370
all 19371
spec 10710 230 10711
spec 19372 10458 19373
spec 19368 7070 19374
mp 10692 19375 10804
mp 7362 19376 7554
subst 19243 19257 19053 19365 19377
mp 19242 19256 19378
subst 19049 19054 18209 19241 19379
spec 221 18149 370
subst 19046 19047 18209 19380 19381
mp 19022 19045 19382
mp 2217 19383 2290
subst 18203 18723 18209 19021 19384
subst 18203 18209 18194 18722 19385
mp 18200 18201 19386
intro 19387
mp 18160 18198 19388
= 4213 361
imp 19390 86
all 19391
imp 19392 86
+ 361 8
= 18169 19394
imp 19395 86
all 19396
imp 19397 86
imp 18133 19398
imp 19393 19399
= 2886 378
imp 19401 86
all 19402
imp 19403 86
+ 18523 0
+ 378 8
= 19405 19406
imp 19407 86
all 19408
imp 19409 86
imp 100 19410
imp 19404 19411
all 19412
= 12573 104
imp 19414 86
all 19415
imp 19416 86
= 12578 127
imp 19418 86
all 19419
imp 19420 86
imp 100 19421
imp 19417 19422
all 19423
all 19424
spec 136 230 370
spec 19425 231 19426
spec 19413 260 19427
spec 19400 230 19428
mp 11888 19429 370
mp 18128 19430 370
mp 18156 19389 19431
mp 18148 18150 19432
intro 19433
mp 18129 18141 19434
mp 11888 18122 19435
= 6472 8
imp 19437 86
all 19438
imp 19439 86
imp 19440 86
imp 19441 18118
spec 208 230 370
spec 19442 231 19443
s 15481
+ 19445 0
= 19446 15481
imp 19447 86
all 19448
imp 19449 86
spec 164 232 370
+ 230 362
+ 19452 0
= 19453 15481
imp 19454 86
all 19455
imp 19456 86
= 19446 19452
imp 19458 86
all 19459
imp 19460 86
s 15898
+ 19462 0
+ 361 2939
= 19463 19464
imp 19465 86
all 19466
imp 19467 86
+ 19464 0
= 19469 8
imp 19470 86
all 19471
imp 19472 86
= 19463 8
imp 19474 86
all 19475
imp 19476 86
imp 19473 19477
imp 19468 19478
s 17378
+ 19480 0
= 19481 20
imp 19482 86
all 19483
imp 19484 86
= 19481 8
imp 19486 86
all 19487
imp 19488 86
imp 100 19489
imp 19485 19490
all 19491
+ 231 18123
s 232
spec 117 19494 370
spec 19492 19493 19495
spec 19479 232 19496
+ 19494 1
= 19498 19493
spec 19459 1 370
+ 19445 1
= 19501 0
= 0 19452
= 19452 0
+ 472 6770
+ 223 19505
+ 470 19506
+ 51 19507
+ 10458 19508
+ 10457 19507
= 19510 18208
+ 473 6796
+ 472 19512
+ 223 19513
+ 10464 19514
= 19515 18231
+ 51 19514
+ 10467 19517
= 19518 18235
imp 19516 19519
imp 643 19520
+ 474 12044
+ 473 19522
+ 472 19523
+ 10474 19524
= 19525 8
+ 51 19524
+ 10477 19527
= 19528 657
imp 19526 19529
imp 643 19530
all 19531
+ 475 12058
+ 474 19533
+ 473 19534
+ 10485 19535
= 19536 8
+ 51 19535
+ 10488 19538
= 19539 241
imp 19537 19540
imp 662 19541
all 19542
all 19543
spec 10507 19507 10508
spec 19544 1 19545
spec 19532 18208 19546
spec 19521 0 19547
mp 643 19548 710
+ 10456 19506
= 19550 18207
+ 10463 19513
= 19552 18230
+ 51 19513
+ 10518 19554
= 19555 18291
imp 19553 19556
imp 643 19557
+ 10473 19523
= 19559 8
+ 51 19523
+ 10525 19561
= 19562 657
imp 19560 19563
imp 643 19564
all 19565
+ 10484 19534
= 19567 8
+ 51 19534
+ 10533 19569
= 19570 241
imp 19568 19571
imp 662 19572
all 19573
all 19574
spec 10549 19506 10550
spec 19575 1 19576
spec 19566 18207 19577
spec 19558 8 19578
mp 643 19579 710
+ 10455 19505
= 19581 18206
+ 10462 19512
= 19583 18229
+ 51 19512
+ 10560 19585
= 19586 18334
imp 19584 19587
imp 643 19588
+ 10472 19522
= 19590 8
+ 51 19522
+ 10567 19592
= 19593 657
imp 19591 19594
imp 643 19595
all 19596
+ 10483 19533
= 19598 8
+ 51 19533
+ 10575 19600
= 19601 241
imp 19599 19602
imp 662 19603
all 19604
all 19605
spec 10591 19505 10592
spec 19606 1 19607
spec 19597 18206 19608
spec 19589 20 19609
mp 643 19610 710
+ 10157 6770
= 19612 18205
+ 10166 6796
= 19614 18228
+ 51 6796
+ 10602 19616
= 19617 18377
imp 19615 19618
imp 643 19619
+ 10178 12044
= 19621 8
+ 51 12044
+ 10609 19623
= 19624 657
imp 19622 19625
imp 643 19626
all 19627
+ 10191 12058
= 19629 8
+ 51 12058
+ 10617 19631
= 19632 241
imp 19630 19633
imp 662 19634
all 19635
all 19636
spec 16277 6770 16278
spec 19637 1 19638
spec 19628 18205 19639
spec 19620 104 19640
mp 643 19641 710
+ 10156 6769
= 19643 18204
+ 10165 6795
= 19645 18227
+ 10355 6951
= 19647 18418
imp 19646 19648
imp 643 19649
+ 10177 12043
= 19651 8
+ 10362 12176
= 19653 657
imp 19652 19654
imp 643 19655
all 19656
+ 10190 12057
= 19658 8
+ 10370 12184
= 19660 241
imp 19659 19661
imp 662 19662
all 19663
all 19664
spec 10386 6769 10387
spec 19665 1 19666
spec 19657 18204 19667
spec 19650 119 19668
mp 643 19669 710
+ 491 6768
= 19671 6768
+ 507 6794
= 19673 6794
+ 10393 6983
= 19675 18450
imp 19674 19676
imp 503 19677
+ 535 12042
= 19679 8
+ 10398 12206
= 19681 555
imp 19680 19682
imp 503 19683
all 19684
+ 565 12056
= 19686 8
+ 10404 12214
= 19688 241
imp 19687 19689
imp 560 19690
all 19691
all 19692
spec 10418 6768 10419
spec 19693 54 19694
spec 19685 6768 19695
spec 19678 231 19696
mp 503 19697 638
+ 910 7011
= 19699 7011
imp 909 19700
imp 715 19701
+ 918 12230
= 19703 555
imp 917 19704
imp 715 19705
all 19706
+ 927 12236
= 19708 241
imp 926 19709
imp 733 19710
all 19711
all 19712
spec 7348 479 7349
spec 19713 54 19714
spec 19707 479 19715
spec 19702 230 19716
mp 715 19717 769
mp 907 19718 1027
mp 19672 19698 19719
mp 19644 19670 19720
mp 19613 19642 19721
mp 19582 19611 19722
mp 19551 19580 19723
mp 19511 19549 19724
= 18123 19508
= 19452 10695
imp 18518 19727
imp 10694 19728
= 19464 11
imp 3818 19730
imp 10699 19731
all 19732
spec 10710 18123 10711
spec 19733 10458 19734
spec 19729 19508 19735
mp 10692 19736 10804
= 3871 0
+ 1193 7070
+ 1192 7069
= 19740 19507
+ 1201 7079
= 19742 19514
+ 1206 7083
= 19744 19517
imp 19743 19745
imp 643 19746
+ 1213 7093
= 19748 8
+ 1218 7097
= 19750 657
imp 19749 19751
imp 643 19752
all 19753
+ 1226 7108
= 19755 8
+ 1231 7112
= 19757 241
imp 19756 19758
imp 662 19759
all 19760
all 19761
spec 1256 7069 1257
spec 19762 1 19763
spec 19754 19507 19764
spec 19747 0 19765
mp 643 19766 710
+ 1191 7068
= 19768 19506
+ 1200 7078
= 19770 19513
+ 1267 7143
= 19772 19554
imp 19771 19773
imp 643 19774
+ 1212 7092
= 19776 8
+ 1275 7151
= 19778 657
imp 19777 19779
imp 643 19780
all 19781
+ 1225 7107
= 19783 8
+ 1284 7160
= 19785 241
imp 19784 19786
imp 662 19787
all 19788
all 19789
spec 1301 7068 1302
spec 19790 1 19791
spec 19782 19506 19792
spec 19775 8 19793
mp 643 19794 710
+ 483 7067
= 19796 19505
+ 519 7077
= 19798 19512
+ 1312 7188
= 19800 19585
imp 19799 19801
imp 643 19802
+ 547 7091
= 19804 8
+ 1320 7196
= 19806 657
imp 19805 19807
imp 643 19808
all 19809
+ 577 7106
= 19811 8
+ 1329 7205
= 19813 241
imp 19812 19814
imp 662 19815
all 19816
all 19817
spec 1918 7067 1919
spec 19818 1 19819
spec 19810 19505 19820
spec 19803 20 19821
mp 643 19822 710
+ 776 7233
= 19824 19616
imp 6908 19825
imp 643 19826
+ 784 7241
= 19828 657
imp 6916 19829
imp 643 19830
all 19831
+ 793 7250
= 19833 241
imp 6924 19834
imp 662 19835
all 19836
all 19837
spec 1385 6779 1386
spec 19838 1 19839
spec 19832 6770 19840
spec 19827 104 19841
mp 643 19842 710
mp 6906 19843 7043
mp 19797 19823 19844
mp 19769 19795 19845
mp 19741 19767 19846
= 3871 1590
imp 7366 19848
imp 1588 19849
= 3872 11
imp 4161 19851
imp 1594 19852
all 19853
spec 1605 230 1606
spec 19854 1193 19855
spec 19850 7070 19856
mp 1586 19857 1708
mp 7362 19858 7554
subst 19738 19739 19508 19847 19859
spec 221 230 370
subst 18518 18534 19508 19860 19861
mp 19726 19737 19862
subst 19504 19509 18209 19725 19863
refl 19493
law 19865
subst 19503 19493 18209 19864 19866
= 19494 18209
= 19445 19023
= 19501 19025
imp 2235 19870
imp 19869 19871
= 19462 8
+ 19462 1
= 19874 11
imp 2235 19875
imp 19873 19876
all 19877
= 19480 8
+ 19480 20
= 19880 11
imp 211 19881
imp 19879 19882
all 19883
all 19884
spec 218 19494 370
spec 19885 1 19886
spec 19878 18209 19887
spec 19872 1943 19888
= 19445 0
+ 54 232
+ 54 15481
= 19892 0
= 232 19053
= 15481 0
= 19892 1590
imp 19895 19896
imp 1588 19897
= 15898 0
+ 54 15898
= 19900 11
imp 19899 19901
imp 1594 19902
all 19903
spec 1605 232 1606
spec 19904 1193 19905
spec 19898 19053 19906
mp 1586 19907 1708
+ 7070 10458
+ 7069 10457
= 19910 19052
+ 7079 10464
= 19912 19059
+ 7083 10467
= 19914 19062
imp 19913 19915
imp 643 19916
+ 7093 10474
= 19918 8
+ 7097 10477
= 19920 657
imp 19919 19921
imp 643 19922
all 19923
+ 7108 10485
= 19925 8
+ 7112 10488
= 19927 241
imp 19926 19928
imp 662 19929
all 19930
all 19931
spec 18278 10457 18279
spec 19932 1 19933
spec 19924 19052 19934
spec 19917 0 19935
mp 643 19936 710
+ 7068 10456
= 19938 19051
+ 7078 10463
= 19940 19058
+ 7143 10518
= 19942 19099
imp 19941 19943
imp 643 19944
+ 7092 10473
= 19946 8
+ 7151 10525
= 19948 657
imp 19947 19949
imp 643 19950
all 19951
+ 7107 10484
= 19953 8
+ 7160 10533
= 19955 241
imp 19954 19956
imp 662 19957
all 19958
all 19959
spec 18321 10456 18322
spec 19960 1 19961
spec 19952 19051 19962
spec 19945 8 19963
mp 643 19964 710
+ 7067 10455
= 19966 19050
+ 7077 10462
= 19968 19057
+ 7188 10560
= 19970 19130
imp 19969 19971
imp 643 19972
+ 7091 10472
= 19974 8
+ 7196 10567
= 19976 657
imp 19975 19977
imp 643 19978
all 19979
+ 7106 10483
= 19981 8
+ 7205 10575
= 19983 241
imp 19982 19984
imp 662 19985
all 19986
all 19987
spec 18364 10455 18365
spec 19988 1 19989
spec 19980 19050 19990
spec 19973 20 19991
mp 643 19992 710
+ 6779 10157
= 19994 9817
+ 6789 10166
= 19996 9826
+ 7233 10602
= 19998 19161
imp 19997 19999
imp 643 20000
+ 6809 10178
= 20002 8
+ 7241 10609
= 20004 657
imp 20003 20005
imp 643 20006
all 20007
+ 6823 10191
= 20009 8
+ 7250 10617
= 20011 241
imp 20010 20012
imp 662 20013
all 20014
all 20015
spec 18405 10157 18406
spec 20016 1 20017
spec 20008 9817 20018
spec 20001 104 20019
mp 643 20020 710
+ 6778 10156
= 20022 9816
+ 6788 10165
= 20024 9825
+ 6949 10355
= 20026 10024
imp 20025 20027
imp 643 20028
+ 6808 10177
= 20030 8
+ 6957 10362
= 20032 657
imp 20031 20033
imp 643 20034
all 20035
+ 6822 10190
= 20037 8
+ 6965 10370
= 20039 241
imp 20038 20040
imp 662 20041
all 20042
all 20043
spec 8296 10156 8297
spec 20044 1 20045
spec 20036 9816 20046
spec 20029 119 20047
mp 643 20048 710
+ 6777 491
= 20050 6777
+ 6787 507
= 20052 6787
+ 6981 10393
= 20054 10067
imp 20053 20055
imp 715 20056
+ 6807 535
= 20058 8
+ 6989 10398
= 20060 555
imp 20059 20061
imp 715 20062
all 20063
+ 6821 565
= 20065 8
+ 6997 10404
= 20067 241
imp 20066 20068
imp 733 20069
all 20070
all 20071
spec 18477 491 18478
spec 20072 54 20073
spec 20064 6777 20074
spec 20057 231 20075
mp 715 20076 769
+ 7009 910
= 20078 7009
imp 2136 20079
imp 503 20080
+ 7015 918
= 20082 555
imp 2142 20083
imp 503 20084
all 20085
+ 7021 927
= 20087 241
imp 2149 20088
imp 560 20089
all 20090
all 20091
spec 8364 490 8365
spec 20092 54 20093
spec 20086 490 20094
spec 20081 230 20095
mp 503 20096 638
mp 2134 20097 2209
mp 20051 20077 20098
mp 20023 20049 20099
mp 19995 20021 20100
mp 19967 19993 20101
mp 19939 19965 20102
mp 19911 19937 20103
= 15481 18514
imp 11806 20105
imp 18512 20106
= 15898 11
imp 7366 20108
imp 10705 20109
all 20110
spec 18528 231 18529
spec 20111 7070 20112
spec 20107 10458 20113
mp 7362 20114 7554
mp 10692 20115 10804
subst 19895 19909 19053 20104 20116
mp 19894 19908 20117
subst 19893 19054 18209 19241 20118
spec 221 232 370
subst 19890 19891 18209 20119 20120
mp 19868 19889 20121
mp 2217 20122 2290
subst 19502 18723 18209 19021 20123
subst 19502 18209 19493 19867 20124
mp 19499 19500 20125
intro 20126
mp 19461 19497 20127
= 7482 378
imp 20129 86
all 20130
imp 20131 86
= 19469 19406
imp 20133 86
all 20134
imp 20135 86
imp 19440 20136
imp 20132 20137
= 4213 381
imp 20139 86
all 20140
imp 20141 86
+ 2891 0
= 20143 9626
imp 20144 86
all 20145
imp 20146 86
imp 100 20147
imp 20142 20148
all 20149
= 2886 104
imp 20151 86
all 20152
imp 20153 86
= 19405 127
imp 20155 86
all 20156
imp 20157 86
imp 100 20158
imp 20154 20159
all 20160
all 20161
spec 136 231 370
spec 20162 230 20163
spec 20150 18123 20164
spec 20138 231 20165
mp 375 20166 370
mp 367 20167 370
mp 19457 20128 20168
mp 19450 19451 20169
intro 20170
mp 368 19444 20171
mp 375 19436 20172
mp 376 18114 20173
intro 20174
mp 368 19444 370
mp 375 20175 20176
mp 369 370 20177
intro 20178
+ 20 6544
+ 20180 232
+ 20181 378
+ 381 104
+ 20182 20183
+ 20184 8
s 20185
+ 20186 0
= 20187 20185
imp 20188 86
all 20189
imp 20190 86
+ 8 6533
+ 20192 15514
+ 20193 361
+ 20194 2891
+ 20195 0
spec 164 20196 370
+ 12639 8
+ 20198 381
+ 20199 9748
+ 20200 379
+ 20201 280
+ 20202 0
= 20203 20185
imp 20204 86
all 20205
imp 20206 86
= 20187 20202
imp 20208 86
all 20209
imp 20210 86
+ 104 6587
+ 20212 15481
+ 20213 381
+ 531 119
+ 20214 20215
+ 20216 20
s 20217
+ 20218 0
+ 12671 20
+ 20220 531
+ 20221 9745
+ 20222 2952
+ 20223 258
= 20219 20224
imp 20225 86
all 20226
imp 20227 86
+ 20224 0
= 20229 8
imp 20230 86
all 20231
imp 20232 86
= 20219 8
imp 20234 86
all 20235
imp 20236 86
imp 20233 20237
imp 20228 20238
+ 119 6632
+ 20240 15898
+ 20241 531
+ 561 231
+ 20242 20243
+ 20244 104
s 20245
+ 20246 0
= 20247 20
imp 20248 86
all 20249
imp 20250 86
= 20247 8
imp 20252 86
all 20253
imp 20254 86
imp 100 20255
imp 20251 20256
all 20257
+ 12634 0
+ 20259 378
+ 20260 9796
+ 20261 2892
+ 20262 151
s 20196
spec 117 20264 370
spec 20258 20263 20265
spec 20239 20196 20266
+ 20264 1
= 20268 20263
spec 20209 1 370
+ 20186 1
= 20271 0
+ 2429 4763
+ 571 20273
+ 541 20274
+ 513 20275
+ 471 20276
+ 1037 20277
+ 58 20278
= 0 20202
= 20202 0
+ 2429 5201
+ 571 20282
+ 541 20283
+ 513 20284
+ 223 20285
+ 1037 20286
+ 58 20287
+ 20288 498
+ 20287 485
= 20290 20278
+ 3000 5212
+ 2429 20292
+ 571 20293
+ 541 20294
+ 472 20295
+ 471 20296
+ 20297 521
+ 3000 4774
+ 2429 20299
+ 571 20300
+ 541 20301
+ 513 20302
+ 471 20303
= 20298 20304
+ 58 20297
+ 20306 525
+ 58 20304
= 20307 20308
imp 20305 20309
imp 503 20310
+ 3001 5226
+ 3000 20312
+ 2429 20313
+ 571 20314
+ 473 20315
+ 513 20316
+ 20317 549
= 20318 8
+ 58 20317
+ 20320 553
= 20321 555
imp 20319 20322
imp 503 20323
all 20324
+ 3041 5241
+ 3001 20326
+ 3000 20327
+ 2429 20328
+ 474 20329
+ 541 20330
+ 20331 579
= 20332 8
+ 58 20331
+ 20334 583
= 20335 241
imp 20333 20336
imp 560 20337
all 20338
all 20339
+ 3099 5534
+ 3074 20341
+ 3041 20342
+ 3001 20343
+ 3000 20344
+ 475 20345
+ 571 20346
+ 20347 104
= 20348 8
+ 58 20347
+ 20350 603
= 20351 241
imp 20349 20352
imp 560 20353
all 20354
all 20355
all 20356
spec 619 20287 632
spec 20357 485 20358
spec 20340 54 20359
spec 20325 20278 20360
spec 20311 0 20361
mp 503 20362 638
+ 20286 484
= 20364 20277
+ 20296 520
= 20366 20303
+ 58 20296
+ 20368 647
+ 58 20303
= 20369 20370
imp 20367 20371
imp 503 20372
+ 20316 548
= 20374 8
+ 58 20316
+ 20376 655
= 20377 555
imp 20375 20378
imp 503 20379
all 20380
+ 20330 578
= 20382 8
+ 58 20330
+ 20384 666
= 20385 241
imp 20383 20386
imp 560 20387
all 20388
all 20389
+ 20346 104
= 20391 8
+ 58 20346
+ 20393 603
= 20394 241
imp 20392 20395
imp 560 20396
all 20397
all 20398
all 20399
spec 619 20286 632
spec 20400 484 20401
spec 20390 54 20402
spec 20381 20277 20403
spec 20373 8 20404
mp 503 20405 638
+ 20285 483
= 20407 20276
+ 20295 519
= 20409 20302
+ 51 20295
+ 20411 719
+ 58 20302
= 20412 20413
imp 20410 20414
imp 715 20415
+ 20315 547
= 20417 8
+ 51 20315
+ 20419 727
= 20420 555
imp 20418 20421
imp 715 20422
all 20423
+ 20329 577
= 20425 8
+ 51 20329
+ 20427 737
= 20428 241
imp 20426 20429
imp 733 20430
all 20431
all 20432
+ 20345 104
= 20434 8
+ 51 20345
+ 20436 747
= 20437 241
imp 20435 20438
imp 733 20439
all 20440
all 20441
all 20442
spec 762 20285 763
spec 20443 483 20444
spec 20433 54 20445
spec 20424 20276 20446
spec 20416 20 20447
mp 715 20448 769
+ 20284 482
= 20450 20275
+ 20294 518
= 20452 20301
+ 58 20294
+ 20454 776
+ 58 20301
= 20455 20456
imp 20453 20457
imp 503 20458
+ 20314 546
= 20460 8
+ 58 20314
+ 20462 784
= 20463 555
imp 20461 20464
imp 503 20465
all 20466
+ 20328 576
= 20468 8
+ 58 20328
+ 20470 793
= 20471 241
imp 20469 20472
imp 560 20473
all 20474
all 20475
+ 20344 104
= 20477 8
+ 58 20344
+ 20479 603
= 20480 241
imp 20478 20481
imp 560 20482
all 20483
all 20484
all 20485
spec 619 20284 632
spec 20486 482 20487
spec 20476 54 20488
spec 20467 20275 20489
spec 20459 104 20490
mp 503 20491 638
+ 20283 481
= 20493 20274
+ 20293 517
= 20495 20300
+ 58 20293
+ 20497 821
+ 58 20300
= 20498 20499
imp 20496 20500
imp 503 20501
+ 20313 545
= 20503 8
+ 58 20313
+ 20505 829
= 20506 555
imp 20504 20507
imp 503 20508
all 20509
+ 20327 575
= 20511 8
+ 58 20327
+ 20513 838
= 20514 241
imp 20512 20515
imp 560 20516
all 20517
all 20518
+ 20343 104
= 20520 8
+ 58 20343
+ 20522 603
= 20523 241
imp 20521 20524
imp 560 20525
all 20526
all 20527
all 20528
spec 619 20283 632
spec 20529 481 20530
spec 20519 54 20531
spec 20510 20274 20532
spec 20502 119 20533
mp 503 20534 638
+ 20282 480
= 20536 20273
+ 20292 516
= 20538 20299
+ 58 20292
+ 20540 866
+ 58 20299
= 20541 20542
imp 20539 20543
imp 503 20544
+ 20312 544
= 20546 8
+ 58 20312
+ 20548 874
= 20549 555
imp 20547 20550
imp 503 20551
all 20552
+ 20326 574
= 20554 8
+ 58 20326
+ 20556 883
= 20557 241
imp 20555 20558
imp 560 20559
all 20560
all 20561
+ 20342 104
= 20563 8
+ 58 20342
+ 20565 603
= 20566 241
imp 20564 20567
imp 560 20568
all 20569
all 20570
all 20571
spec 619 20282 632
spec 20572 480 20573
spec 20562 54 20574
spec 20553 20273 20575
spec 20545 231 20576
mp 503 20577 638
+ 5201 479
= 20579 4763
+ 5212 515
= 20581 4774
+ 58 5212
+ 20583 911
+ 58 4774
= 20584 20585
imp 20582 20586
imp 503 20587
+ 5226 543
= 20589 8
+ 58 5226
+ 20591 919
= 20592 555
imp 20590 20593
imp 503 20594
all 20595
+ 5241 573
= 20597 8
+ 58 5241
+ 20599 928
= 20600 241
imp 20598 20601
imp 560 20602
all 20603
all 20604
+ 20341 104
= 20606 8
+ 58 20341
+ 20608 603
= 20609 241
imp 20607 20610
imp 560 20611
all 20612
all 20613
all 20614
spec 619 5201 632
spec 20615 479 20616
spec 20605 54 20617
spec 20596 4763 20618
spec 20588 230 20619
mp 503 20620 638
+ 5456 956
= 20622 5100
imp 13807 20623
imp 503 20624
+ 5461 964
= 20626 555
imp 13813 20627
imp 503 20628
all 20629
+ 5467 973
= 20631 241
imp 13820 20632
imp 560 20633
all 20634
all 20635
+ 58 5534
+ 20637 603
= 20638 241
imp 5819 20639
imp 560 20640
all 20641
all 20642
all 20643
spec 619 4304 632
spec 20644 478 20645
spec 20636 54 20646
spec 20630 3022 20647
spec 20625 361 20648
mp 503 20649 638
mp 13805 20650 13858
mp 20580 20621 20651
mp 20537 20578 20652
mp 20494 20535 20653
mp 20451 20492 20654
mp 20408 20449 20655
mp 20365 20406 20656
mp 20291 20363 20657
= 20262 20288
+ 1037 20297
= 20201 20660
+ 20660 0
= 20202 20662
imp 1040 20663
imp 20661 20664
= 20223 8
= 20224 11
imp 1045 20667
imp 20666 20668
all 20669
+ 12711 104
+ 20671 561
+ 20672 9737
+ 20673 2974
= 20674 8
+ 20674 20
= 20676 11
imp 211 20677
imp 20675 20678
all 20679
all 20680
spec 218 20262 370
spec 20681 151 20682
spec 20670 20288 20683
spec 20665 498 20684
= 20201 0
+ 513 16626
+ 223 20687
+ 470 20688
+ 58 20689
+ 20690 5503
+ 20689 5502
= 20692 20287
+ 541 16635
+ 472 20694
+ 223 20695
+ 20696 5507
= 20697 20297
+ 58 20696
+ 20699 5510
= 20700 20306
imp 20698 20701
imp 503 20702
+ 571 16647
+ 473 20704
+ 472 20705
+ 20706 5515
= 20707 8
+ 58 20706
+ 20709 5518
= 20710 555
imp 20708 20711
imp 503 20712
all 20713
+ 2429 16660
+ 474 20715
+ 473 20716
+ 20717 5524
= 20718 8
+ 58 20717
+ 20720 5527
= 20721 241
imp 20719 20722
imp 560 20723
all 20724
all 20725
+ 3041 13526
+ 3001 20727
+ 3000 20728
+ 475 20729
+ 474 20730
+ 20731 104
= 20732 8
+ 58 20731
+ 20734 603
= 20735 241
imp 20733 20736
imp 560 20737
all 20738
all 20739
all 20740
spec 619 20689 632
spec 20741 5502 20742
spec 20726 54 20743
spec 20714 20287 20744
spec 20703 0 20745
mp 503 20746 638
+ 20688 3879
= 20748 20286
+ 20695 3890
= 20750 20296
+ 51 20695
+ 20752 5562
= 20753 20368
imp 20751 20754
imp 715 20755
+ 20705 3904
= 20757 8
+ 51 20705
+ 20759 5569
= 20760 555
imp 20758 20761
imp 715 20762
all 20763
+ 20716 3919
= 20765 8
+ 51 20716
+ 20767 5577
= 20768 241
imp 20766 20769
imp 733 20770
all 20771
all 20772
+ 20730 104
= 20774 8
+ 51 20730
+ 20776 747
= 20777 241
imp 20775 20778
imp 733 20779
all 20780
all 20781
all 20782
spec 762 20688 763
spec 20783 3879 20784
spec 20773 54 20785
spec 20764 20286 20786
spec 20756 8 20787
mp 715 20788 769
+ 20687 3878
= 20790 20285
+ 20694 3889
= 20792 20295
+ 51 20694
+ 20794 3970
= 20795 20411
imp 20793 20796
imp 643 20797
+ 20704 3903
= 20799 8
+ 51 20704
+ 20801 3977
= 20802 657
imp 20800 20803
imp 643 20804
all 20805
+ 20715 3918
= 20807 8
+ 51 20715
+ 20809 3985
= 20810 241
imp 20808 20811
imp 662 20812
all 20813
all 20814
+ 20729 104
= 20816 8
+ 51 20729
+ 20818 603
= 20819 241
imp 20817 20820
imp 662 20821
all 20822
all 20823
all 20824
spec 691 20687 704
spec 20825 3878 20826
spec 20815 1 20827
spec 20806 20285 20828
spec 20798 20 20829
mp 643 20830 710
+ 16626 3877
= 20832 20284
+ 16635 3888
= 20834 20294
+ 58 16635
+ 20836 4001
= 20837 20454
imp 20835 20838
imp 503 20839
+ 16647 3902
= 20841 8
+ 58 16647
+ 20843 4008
= 20844 555
imp 20842 20845
imp 503 20846
all 20847
+ 16660 3917
= 20849 8
+ 58 16660
+ 20851 4016
= 20852 241
imp 20850 20853
imp 560 20854
all 20855
all 20856
+ 20728 104
= 20858 8
+ 58 20728
+ 20860 603
= 20861 241
imp 20859 20862
imp 560 20863
all 20864
all 20865
all 20866
spec 619 16626 632
spec 20867 3877 20868
spec 20857 54 20869
spec 20848 20284 20870
spec 20840 104 20871
mp 503 20872 638
+ 16625 3876
= 20874 20283
+ 16634 3887
= 20876 20293
+ 16775 4032
= 20878 20497
imp 20877 20879
imp 503 20880
+ 16646 3901
= 20882 8
+ 16782 4039
= 20884 555
imp 20883 20885
imp 503 20886
all 20887
+ 16659 3916
= 20889 8
+ 16790 4047
= 20891 241
imp 20890 20892
imp 560 20893
all 20894
all 20895
+ 20727 104
= 20897 8
+ 58 20727
+ 20899 603
= 20900 241
imp 20898 20901
imp 560 20902
all 20903
all 20904
all 20905
spec 619 16625 632
spec 20906 3876 20907
spec 20896 54 20908
spec 20888 20283 20909
spec 20881 119 20910
mp 503 20911 638
+ 13467 3875
= 20913 20282
+ 13477 3886
= 20915 20292
+ 16802 4063
= 20917 20540
imp 20916 20918
imp 503 20919
+ 13497 3900
= 20921 8
+ 16807 4070
= 20923 555
imp 20922 20924
imp 503 20925
all 20926
+ 13511 3915
= 20928 8
+ 16813 4078
= 20930 241
imp 20929 20931
imp 560 20932
all 20933
all 20934
+ 58 13526
+ 20936 603
= 20937 241
imp 13748 20938
imp 560 20939
all 20940
all 20941
all 20942
spec 619 13467 632
spec 20943 3875 20944
spec 20935 54 20945
spec 20927 20282 20946
spec 20920 231 20947
mp 503 20948 638
+ 13767 4094
= 20950 20583
imp 5759 20951
imp 503 20952
+ 13775 4101
= 20954 555
imp 5765 20955
imp 503 20956
all 20957
+ 13783 4109
= 20959 241
imp 5772 20960
imp 560 20961
all 20962
all 20963
spec 13797 3874 13798
spec 20964 54 20965
spec 20958 5201 20966
spec 20953 230 20967
mp 503 20968 638
mp 5757 20969 5861
mp 20914 20949 20970
mp 20875 20912 20971
mp 20833 20873 20972
mp 20791 20831 20973
mp 20749 20789 20974
mp 20693 20747 20975
= 20261 20690
+ 1037 20696
= 20200 20978
+ 20978 0
= 20201 20980
imp 5872 20981
imp 20979 20982
= 20222 8
= 20223 11
imp 5878 20985
imp 20984 20986
all 20987
= 20673 8
+ 20673 20
= 20990 11
imp 211 20991
imp 20989 20992
all 20993
all 20994
spec 218 20261 370
spec 20995 2892 20996
spec 20988 20690 20997
spec 20983 5503 20998
= 20200 0
+ 58 13472
+ 21001 10161
+ 13472 10160
= 21003 20689
+ 13482 10169
= 21005 20696
+ 58 13482
+ 21007 10172
= 21008 20699
imp 21006 21009
imp 503 21010
+ 13502 10181
= 21012 8
+ 58 13502
+ 21014 10184
= 21015 555
imp 21013 21016
imp 503 21017
all 21018
+ 13516 10194
= 21020 8
+ 58 13516
+ 21022 10197
= 21023 241
imp 21021 21024
imp 560 21025
all 21026
all 21027
+ 58 13531
+ 21029 603
= 21030 241
imp 13533 21031
imp 560 21032
all 21033
all 21034
all 21035
spec 619 13472 632
spec 21036 10160 21037
spec 21028 54 21038
spec 21019 20689 21039
spec 21011 0 21040
mp 503 21041 638
+ 13471 10159
= 21043 20688
+ 13481 10168
= 21045 20695
+ 13552 10229
= 21047 20752
imp 21046 21048
imp 643 21049
+ 13501 10180
= 21051 8
+ 13560 10236
= 21053 657
imp 21052 21054
imp 643 21055
all 21056
+ 13515 10193
= 21058 8
+ 13568 10244
= 21060 241
imp 21059 21061
imp 662 21062
all 21063
all 21064
spec 13584 10159 13585
spec 21065 1 21066
spec 21057 20688 21067
spec 21050 8 21068
mp 643 21069 710
+ 13470 10158
= 21071 20687
+ 13480 10167
= 21073 20694
+ 13595 10271
= 21075 20794
imp 21074 21076
imp 643 21077
+ 13500 10179
= 21079 8
+ 13603 10278
= 21081 657
imp 21080 21082
imp 643 21083
all 21084
+ 13514 10192
= 21086 8
+ 13611 10286
= 21088 241
imp 21087 21089
imp 662 21090
all 21091
all 21092
spec 13627 10158 13628
spec 21093 1 21094
spec 21085 20687 21095
spec 21078 20 21096
mp 643 21097 710
+ 13469 10157
= 21099 16626
+ 13479 10166
= 21101 16635
+ 13638 10313
= 21103 20836
imp 21102 21104
imp 715 21105
+ 13499 10178
= 21107 8
+ 13646 10320
= 21109 555
imp 21108 21110
imp 715 21111
all 21112
+ 13513 10191
= 21114 8
+ 13654 10328
= 21116 241
imp 21115 21117
imp 733 21118
all 21119
all 21120
+ 13663 747
= 21122 241
imp 13662 21123
imp 733 21124
all 21125
all 21126
all 21127
spec 762 13469 763
spec 21128 10157 21129
spec 21121 54 21130
spec 21113 16626 21131
spec 21106 104 21132
mp 715 21133 769
+ 13468 10156
= 21135 16625
+ 13478 10165
= 21137 16634
+ 13681 10355
= 21139 16775
imp 21138 21140
imp 503 21141
+ 13498 10177
= 21143 8
+ 13689 10362
= 21145 555
imp 21144 21146
imp 503 21147
all 21148
+ 13512 10190
= 21150 8
+ 13697 10370
= 21152 241
imp 21151 21153
imp 560 21154
all 21155
all 21156
spec 13713 10156 13714
spec 21157 54 21158
spec 21149 16625 21159
spec 21142 119 21160
mp 503 21161 638
+ 13467 491
= 21163 13467
+ 13477 507
= 21165 13477
+ 13724 10393
= 21167 16802
imp 21166 21168
imp 715 21169
+ 13497 535
= 21171 8
+ 13732 10398
= 21173 555
imp 21172 21174
imp 715 21175
all 21176
+ 13511 565
= 21178 8
+ 13740 10404
= 21180 241
imp 21179 21181
imp 733 21182
all 21183
all 21184
+ 13749 747
= 21186 241
imp 13748 21187
imp 733 21188
all 21189
all 21190
all 21191
spec 762 13467 763
spec 21192 491 21193
spec 21185 54 21194
spec 21177 13467 21195
spec 21170 231 21196
mp 715 21197 769
+ 13767 910
= 21199 13767
imp 14974 21200
imp 503 21201
+ 13775 918
= 21203 555
imp 14980 21204
imp 503 21205
all 21206
+ 13783 927
= 21208 241
imp 14987 21209
imp 560 21210
all 21211
all 21212
spec 13797 490 13798
spec 21213 54 21214
spec 21207 4305 21215
spec 21202 230 21216
mp 503 21217 638
mp 14972 21218 15027
mp 21164 21198 21219
mp 21136 21162 21220
mp 21100 21134 21221
mp 21072 21098 21222
mp 21044 21070 21223
mp 21004 21042 21224
= 20260 21001
+ 1037 13482
= 20199 21227
+ 21227 0
= 20200 21229
imp 10454 21230
imp 21228 21231
= 20221 8
= 9745 0
= 20222 11
imp 21234 21235
imp 21233 21236
all 21237
= 20672 8
+ 20672 20
= 21240 11
imp 211 21241
imp 21239 21242
all 21243
all 21244
spec 218 20260 370
spec 21245 9796 21246
spec 21238 21001 21247
spec 21232 10161 21248
= 20199 0
+ 58 12841
+ 21251 4312
+ 58 12849
+ 21253 4326
= 21254 21007
imp 13896 21255
imp 503 21256
+ 58 12865
+ 21258 4341
= 21259 555
imp 13902 21260
imp 503 21261
all 21262
+ 58 12877
+ 21264 4357
= 21265 241
imp 13909 21266
imp 560 21267
all 21268
all 21269
+ 58 13919
+ 21271 603
= 21272 241
imp 13921 21273
imp 560 21274
all 21275
all 21276
all 21277
spec 619 12841 632
spec 21278 4311 21279
spec 21270 54 21280
spec 21263 13472 21281
spec 21257 0 21282
mp 503 21283 638
mp 13894 21284 14143
= 20259 21251
+ 1037 12849
= 20198 21287
+ 21287 0
= 20199 21289
imp 4165 21290
imp 21288 21291
= 20220 8
= 20221 11
imp 4618 21294
imp 21293 21295
all 21296
= 20671 8
+ 20671 20
= 21299 11
imp 211 21300
imp 21298 21301
all 21302
all 21303
spec 218 20259 370
spec 21304 378 21305
spec 21297 21251 21306
spec 21292 4312 21307
= 20198 0
+ 12842 497
+ 12841 496
= 21311 12841
+ 12849 512
= 21313 12849
+ 12856 524
= 21315 21253
imp 21314 21316
imp 715 21317
+ 12865 540
= 21319 8
+ 12868 552
= 21321 555
imp 21320 21322
imp 715 21323
all 21324
+ 12877 570
= 21326 8
+ 12880 582
= 21328 241
imp 21327 21329
imp 733 21330
all 21331
all 21332
+ 13922 747
= 21334 241
imp 13921 21335
imp 733 21336
all 21337
all 21338
all 21339
spec 762 12841 763
spec 21340 496 21341
spec 21333 54 21342
spec 21325 12841 21343
spec 21318 0 21344
mp 715 21345 769
+ 12840 495
= 21347 12840
+ 12848 511
= 21349 12848
+ 12896 646
= 21351 12896
imp 21350 21352
imp 643 21353
+ 12864 539
= 21355 8
+ 12904 654
= 21357 657
imp 21356 21358
imp 643 21359
all 21360
+ 12876 569
= 21362 8
+ 12912 665
= 21364 241
imp 21363 21365
imp 662 21366
all 21367
all 21368
spec 13968 495 13969
spec 21369 1 21370
spec 21361 12840 21371
spec 21354 8 21372
mp 643 21373 710
+ 12839 494
= 21375 12839
+ 12847 510
= 21377 12847
+ 12928 718
= 21379 12928
imp 21378 21380
imp 643 21381
+ 12863 538
= 21383 8
+ 12936 726
= 21385 657
imp 21384 21386
imp 643 21387
all 21388
+ 12875 568
= 21390 8
+ 12944 736
= 21392 241
imp 21391 21393
imp 662 21394
all 21395
all 21396
spec 14007 494 14008
spec 21397 1 21398
spec 21389 12839 21399
spec 21382 20 21400
mp 643 21401 710
+ 12838 493
= 21403 12838
+ 12846 509
= 21405 12846
+ 12960 775
= 21407 12960
imp 21406 21408
imp 643 21409
+ 12862 537
= 21411 8
+ 12968 783
= 21413 657
imp 21412 21414
imp 643 21415
all 21416
+ 12874 567
= 21418 8
+ 12976 792
= 21420 241
imp 21419 21421
imp 662 21422
all 21423
all 21424
spec 14046 493 14047
spec 21425 1 21426
spec 21417 12838 21427
spec 21410 104 21428
mp 643 21429 710
+ 6778 492
= 21431 6778
+ 6788 508
= 21433 6788
+ 12988 820
= 21435 12988
imp 21434 21436
imp 503 21437
+ 6808 536
= 21439 8
+ 12994 828
= 21441 555
imp 21440 21442
imp 503 21443
all 21444
+ 6822 566
= 21446 8
+ 13000 837
= 21448 241
imp 21447 21449
imp 560 21450
all 21451
all 21452
spec 14083 492 14084
spec 21453 54 21454
spec 21445 6778 21455
spec 21438 119 21456
mp 503 21457 638
+ 6981 865
= 21459 6981
imp 20053 21460
imp 643 21461
+ 6989 873
= 21463 657
imp 20059 21464
imp 643 21465
all 21466
+ 6997 882
= 21468 241
imp 20066 21469
imp 662 21470
all 21471
all 21472
spec 8335 491 8336
spec 21473 1 21474
spec 21467 6777 21475
spec 21462 231 21476
mp 643 21477 710
mp 20051 21478 20098
mp 21432 21458 21479
mp 21404 21430 21480
mp 21376 21402 21481
mp 21348 21374 21482
mp 21312 21346 21483
= 20198 14147
imp 96 21485
imp 14146 21486
= 20220 11
imp 211 21488
imp 14151 21489
all 21490
spec 14162 0 14163
spec 21491 12842 21492
spec 21487 497 21493
mp 13025 21494 13366
mp 1036 21495 1186
subst 21309 21310 21251 21484 21496
mp 21286 21308 21497
mp 4614 21498 4753
subst 21250 21252 21001 21285 21499
mp 21226 21249 21500
mp 10431 21501 10807
subst 21000 21002 20690 21225 21502
mp 20977 20999 21503
mp 5869 21504 6406
subst 20686 20691 20288 20976 21505
mp 20659 20685 21506
mp 1035 21507 1763
subst 20281 20289 20279 20658 21508
refl 20263
law 21510
subst 20280 20263 20279 21509 21511
+ 20279 1943
+ 20278 496
= 21514 20278
+ 20304 512
= 21516 20304
+ 20308 1949
= 21518 20308
imp 21517 21519
imp 503 21520
+ 3001 4788
+ 3000 21522
+ 2429 21523
+ 571 21524
+ 541 21525
+ 513 21526
+ 21527 540
= 21528 8
+ 58 21527
+ 21530 1956
= 21531 555
imp 21529 21532
imp 503 21533
all 21534
+ 3041 4803
+ 3001 21536
+ 3000 21537
+ 2429 21538
+ 571 21539
+ 541 21540
+ 21541 570
= 21542 8
+ 58 21541
+ 21544 1964
= 21545 241
imp 21543 21546
imp 560 21547
all 21548
all 21549
+ 3074 4821
+ 3041 21551
+ 3001 21552
+ 3000 21553
+ 2429 21554
+ 571 21555
+ 21556 104
= 21557 8
+ 58 21556
+ 21559 603
= 21560 241
imp 21558 21561
imp 560 21562
all 21563
all 21564
all 21565
spec 619 20278 632
spec 21566 496 21567
spec 21550 54 21568
spec 21535 20278 21569
spec 21521 0 21570
mp 503 21571 638
+ 20277 495
= 21573 20277
+ 20303 511
= 21575 20303
+ 20370 646
= 21577 20370
imp 21576 21578
imp 503 21579
+ 21526 539
= 21581 8
+ 58 21526
+ 21583 654
= 21584 555
imp 21582 21585
imp 503 21586
all 21587
+ 21540 569
= 21589 8
+ 58 21540
+ 21591 665
= 21592 241
imp 21590 21593
imp 560 21594
all 21595
all 21596
+ 21555 104
= 21598 8
+ 58 21555
+ 21600 603
= 21601 241
imp 21599 21602
imp 560 21603
all 21604
all 21605
all 21606
spec 619 20277 632
spec 21607 495 21608
spec 21597 54 21609
spec 21588 20277 21610
spec 21580 8 21611
mp 503 21612 638
+ 20276 494
= 21614 20276
+ 20302 510
= 21616 20302
+ 20413 718
= 21618 20413
imp 21617 21619
imp 503 21620
+ 21525 538
= 21622 8
+ 58 21525
+ 21624 726
= 21625 555
imp 21623 21626
imp 503 21627
all 21628
+ 21539 568
= 21630 8
+ 58 21539
+ 21632 736
= 21633 241
imp 21631 21634
imp 560 21635
all 21636
all 21637
+ 21554 104
= 21639 8
+ 58 21554
+ 21641 603
= 21642 241
imp 21640 21643
imp 560 21644
all 21645
all 21646
all 21647
spec 619 20276 632
spec 21648 494 21649
spec 21638 54 21650
spec 21629 20276 21651
spec 21621 20 21652
mp 503 21653 638
+ 20275 493
= 21655 20275
+ 20301 509
= 21657 20301
+ 20456 775
= 21659 20456
imp 21658 21660
imp 503 21661
+ 21524 537
= 21663 8
+ 58 21524
+ 21665 783
= 21666 555
imp 21664 21667
imp 503 21668
all 21669
+ 21538 567
= 21671 8
+ 58 21538
+ 21673 792
= 21674 241
imp 21672 21675
imp 560 21676
all 21677
all 21678
+ 21553 104
= 21680 8
+ 58 21553
+ 21682 603
= 21683 241
imp 21681 21684
imp 560 21685
all 21686
all 21687
all 21688
spec 619 20275 632
spec 21689 493 21690
spec 21679 54 21691
spec 21670 20275 21692
spec 21662 104 21693
mp 503 21694 638
+ 20274 492
= 21696 20274
+ 20300 508
= 21698 20300
+ 20499 820
= 21700 20499
imp 21699 21701
imp 503 21702
+ 21523 536
= 21704 8
+ 58 21523
+ 21706 828
= 21707 555
imp 21705 21708
imp 503 21709
all 21710
+ 21537 566
= 21712 8
+ 58 21537
+ 21714 837
= 21715 241
imp 21713 21716
imp 560 21717
all 21718
all 21719
+ 21552 104
= 21721 8
+ 58 21552
+ 21723 603
= 21724 241
imp 21722 21725
imp 560 21726
all 21727
all 21728
all 21729
spec 619 20274 632
spec 21730 492 21731
spec 21720 54 21732
spec 21711 20274 21733
spec 21703 119 21734
mp 503 21735 638
+ 20273 491
= 21737 20273
+ 20299 507
= 21739 20299
+ 20542 865
= 21741 20542
imp 21740 21742
imp 503 21743
+ 21522 535
= 21745 8
+ 58 21522
+ 21747 873
= 21748 555
imp 21746 21749
imp 503 21750
all 21751
+ 21536 565
= 21753 8
+ 58 21536
+ 21755 882
= 21756 241
imp 21754 21757
imp 560 21758
all 21759
all 21760
+ 21551 104
= 21762 8
+ 58 21551
+ 21764 603
= 21765 241
imp 21763 21766
imp 560 21767
all 21768
all 21769
all 21770
spec 619 20273 632
spec 21771 491 21772
spec 21761 54 21773
spec 21752 20273 21774
spec 21744 231 21775
mp 503 21776 638
+ 4763 490
= 21778 4763
+ 4774 506
= 21780 4774
+ 20585 910
= 21782 20585
imp 21781 21783
imp 503 21784
+ 4788 534
= 21786 8
+ 58 4788
+ 21788 918
= 21789 555
imp 21787 21790
imp 503 21791
all 21792
+ 4803 564
= 21794 8
+ 58 4803
+ 21796 927
= 21797 241
imp 21795 21798
imp 560 21799
all 21800
all 21801
+ 58 4821
+ 21803 603
= 21804 241
imp 5081 21805
imp 560 21806
all 21807
all 21808
all 21809
spec 619 4763 632
spec 21810 490 21811
spec 21802 54 21812
spec 21793 4763 21813
spec 21785 230 21814
mp 503 21815 638
+ 5100 955
= 21817 5100
imp 14486 21818
imp 503 21819
+ 5107 963
= 21821 555
imp 14492 21822
imp 503 21823
all 21824
+ 5115 972
= 21826 241
imp 14499 21827
imp 560 21828
all 21829
all 21830
spec 5131 489 5132
spec 21831 54 21832
spec 21825 3022 21833
spec 21820 361 21834
mp 503 21835 638
mp 14484 21836 14538
mp 21779 21816 21837
mp 21738 21777 21838
mp 21697 21736 21839
mp 21656 21695 21840
mp 21615 21654 21841
mp 21574 21613 21842
mp 21515 21572 21843
= 20264 20279
+ 1037 20304
= 20186 21846
+ 21846 0
= 20271 21848
imp 2235 21849
imp 21847 21850
= 20218 8
+ 20218 1
= 21853 11
imp 2235 21854
imp 21852 21855
all 21856
= 20246 8
+ 20246 20
= 21859 11
imp 211 21860
imp 21858 21861
all 21862
all 21863
spec 218 20264 370
spec 21864 1 21865
spec 21857 20279 21866
spec 21851 1943 21867
= 20186 0
+ 54 20196
+ 54 20185
= 21871 0
+ 471 20285
+ 1037 21873
+ 58 21874
+ 1193 21875
+ 1192 21874
= 21877 20278
+ 513 20295
+ 471 21879
+ 1201 21880
= 21881 20304
+ 58 21880
+ 1206 21883
= 21884 20308
imp 21882 21885
imp 715 21886
+ 541 20315
+ 513 21888
+ 1213 21889
= 21890 8
+ 58 21889
+ 1218 21892
= 21893 555
imp 21891 21894
imp 715 21895
all 21896
+ 571 20329
+ 541 21898
+ 1226 21899
= 21900 8
+ 58 21899
+ 1231 21902
= 21903 241
imp 21901 21904
imp 733 21905
all 21906
all 21907
spec 1862 21874 1863
spec 21908 54 21909
spec 21897 20278 21910
spec 21887 0 21911
mp 715 21912 769
+ 1191 21873
= 21914 20277
+ 1200 21879
= 21916 20303
+ 58 21879
+ 1267 21918
= 21919 20370
imp 21917 21920
imp 715 21921
+ 1212 21888
= 21923 8
+ 58 21888
+ 1275 21925
= 21926 555
imp 21924 21927
imp 715 21928
all 21929
+ 1225 21898
= 21931 8
+ 58 21898
+ 1284 21933
= 21934 241
imp 21932 21935
imp 733 21936
all 21937
all 21938
spec 5294 21873 5295
spec 21939 54 21940
spec 21930 20277 21941
spec 21922 8 21942
mp 715 21943 769
+ 483 20285
= 21945 20276
+ 519 20295
= 21947 20302
+ 58 20295
+ 1312 21949
= 21950 20413
imp 21948 21951
imp 715 21952
+ 547 20315
= 21954 8
+ 58 20315
+ 1320 21956
= 21957 555
imp 21955 21958
imp 715 21959
all 21960
+ 577 20329
= 21962 8
+ 58 20329
+ 1329 21964
= 21965 241
imp 21963 21966
imp 733 21967
all 21968
all 21969
spec 1346 20285 1347
spec 21970 54 21971
spec 21961 20276 21972
spec 21953 20 21973
mp 715 21974 769
+ 482 20284
= 21976 20275
+ 518 20294
= 21978 20301
+ 776 20454
= 21980 20456
imp 21979 21981
imp 715 21982
+ 546 20314
= 21984 8
+ 784 20462
= 21986 555
imp 21985 21987
imp 715 21988
all 21989
+ 576 20328
= 21991 8
+ 793 20470
= 21993 241
imp 21992 21994
imp 733 21995
all 21996
all 21997
spec 6938 20284 6939
spec 21998 54 21999
spec 21990 20275 22000
spec 21983 104 22001
mp 715 22002 769
+ 481 20283
= 22004 20274
+ 517 20293
= 22006 20300
+ 821 20497
= 22008 20499
imp 22007 22009
imp 715 22010
+ 545 20313
= 22012 8
+ 829 20505
= 22014 555
imp 22013 22015
imp 715 22016
all 22017
+ 575 20327
= 22019 8
+ 838 20513
= 22021 241
imp 22020 22022
imp 733 22023
all 22024
all 22025
spec 13013 20283 13014
spec 22026 54 22027
spec 22018 20274 22028
spec 22011 119 22029
mp 715 22030 769
+ 480 20282
= 22032 20273
+ 516 20292
= 22034 20299
+ 866 20540
= 22036 20542
imp 22035 22037
imp 715 22038
+ 544 20312
= 22040 8
+ 874 20548
= 22042 555
imp 22041 22043
imp 715 22044
all 22045
+ 574 20326
= 22047 8
+ 883 20556
= 22049 241
imp 22048 22050
imp 733 22051
all 22052
all 22053
spec 11304 20282 11305
spec 22054 54 22055
spec 22046 20273 22056
spec 22039 231 22057
mp 715 22058 769
+ 911 20583
= 22060 20585
imp 5428 22061
imp 715 22062
+ 919 20591
= 22064 555
imp 5435 22065
imp 715 22066
all 22067
+ 928 20599
= 22069 241
imp 5443 22070
imp 733 22071
all 22072
all 22073
spec 7034 5201 7035
spec 22074 54 22075
spec 22068 4763 22076
spec 22063 230 22077
mp 715 22078 769
mp 5426 22079 5479
mp 22033 22059 22080
mp 22005 22031 22081
mp 21977 22003 22082
mp 21946 21975 22083
mp 21915 21944 22084
mp 21878 21913 22085
= 20196 21875
= 20185 0
= 21871 1590
imp 22088 22089
imp 1588 22090
= 20217 0
+ 54 20217
= 22093 11
imp 22092 22094
imp 1594 22095
all 22096
spec 1605 20196 1606
spec 22097 1193 22098
spec 22091 21875 22099
mp 1586 22100 1708
+ 51 21874
+ 22102 497
+ 21874 496
= 22104 21874
+ 21880 512
= 22106 21880
+ 51 21880
+ 22108 524
= 22109 21883
imp 22107 22110
imp 715 22111
+ 21889 540
= 22113 8
+ 51 21889
+ 22115 552
= 22116 555
imp 22114 22117
imp 715 22118
all 22119
+ 21899 570
= 22121 8
+ 51 21899
+ 22123 582
= 22124 241
imp 22122 22125
imp 733 22126
all 22127
all 22128
+ 2429 20345
+ 571 22130
+ 22131 104
= 22132 8
+ 51 22131
+ 22134 747
= 22135 241
imp 22133 22136
imp 733 22137
all 22138
all 22139
all 22140
spec 762 21874 763
spec 22141 496 22142
spec 22129 54 22143
spec 22120 21874 22144
spec 22112 0 22145
mp 715 22146 769
+ 21873 495
= 22148 21873
+ 21879 511
= 22150 21879
+ 21918 646
= 22152 21918
imp 22151 22153
imp 503 22154
+ 21888 539
= 22156 8
+ 21925 654
= 22158 555
imp 22157 22159
imp 503 22160
all 22161
+ 21898 569
= 22163 8
+ 21933 665
= 22165 241
imp 22164 22166
imp 560 22167
all 22168
all 22169
+ 22130 104
= 22171 8
+ 58 22130
+ 22173 603
= 22174 241
imp 22172 22175
imp 560 22176
all 22177
all 22178
all 22179
spec 619 21873 632
spec 22180 495 22181
spec 22170 54 22182
spec 22162 21873 22183
spec 22155 8 22184
mp 503 22185 638
+ 20285 494
= 22187 20285
+ 20295 510
= 22189 20295
+ 21949 718
= 22191 21949
imp 22190 22192
imp 503 22193
+ 20315 538
= 22195 8
+ 21956 726
= 22197 555
imp 22196 22198
imp 503 22199
all 22200
+ 20329 568
= 22202 8
+ 21964 736
= 22204 241
imp 22203 22205
imp 560 22206
all 22207
all 22208
+ 58 20345
+ 22210 603
= 22211 241
imp 20435 22212
imp 560 22213
all 22214
all 22215
all 22216
spec 619 20285 632
spec 22217 494 22218
spec 22209 54 22219
spec 22201 20285 22220
spec 22194 20 22221
mp 503 22222 638
+ 20284 493
= 22224 20284
+ 20294 509
= 22226 20294
+ 20454 775
= 22228 20454
imp 22227 22229
imp 503 22230
+ 20314 537
= 22232 8
+ 20462 783
= 22234 555
imp 22233 22235
imp 503 22236
all 22237
+ 20328 567
= 22239 8
+ 20470 792
= 22241 241
imp 22240 22242
imp 560 22243
all 22244
all 22245
spec 20486 493 20487
spec 22246 54 22247
spec 22238 20284 22248
spec 22231 104 22249
mp 503 22250 638
+ 20283 492
= 22252 20283
+ 20293 508
= 22254 20293
+ 20497 820
= 22256 20497
imp 22255 22257
imp 503 22258
+ 20313 536
= 22260 8
+ 20505 828
= 22262 555
imp 22261 22263
imp 503 22264
all 22265
+ 20327 566
= 22267 8
+ 20513 837
= 22269 241
imp 22268 22270
imp 560 22271
all 22272
all 22273
spec 20529 492 20530
spec 22274 54 22275
spec 22266 20283 22276
spec 22259 119 22277
mp 503 22278 638
+ 20282 491
= 22280 20282
+ 20292 507
= 22282 20292
+ 20540 865
= 22284 20540
imp 22283 22285
imp 503 22286
+ 20312 535
= 22288 8
+ 20548 873
= 22290 555
imp 22289 22291
imp 503 22292
all 22293
+ 20326 565
= 22295 8
+ 20556 882
= 22297 241
imp 22296 22298
imp 560 22299
all 22300
all 22301
spec 20572 491 20573
spec 22302 54 22303
spec 22294 20282 22304
spec 22287 231 22305
mp 503 22306 638
+ 5201 490
= 22308 5201
+ 5212 506
= 22310 5212
+ 20583 910
= 22312 20583
imp 22311 22313
imp 503 22314
+ 5226 534
= 22316 8
+ 20591 918
= 22318 555
imp 22317 22319
imp 503 22320
all 22321
+ 5241 564
= 22323 8
+ 20599 927
= 22325 241
imp 22324 22326
imp 560 22327
all 22328
all 22329
spec 20615 490 20616
spec 22330 54 22331
spec 22322 5201 22332
spec 22315 230 22333
mp 503 22334 638
+ 5456 955
= 22336 5456
imp 5798 22337
imp 503 22338
+ 5461 963
= 22340 555
imp 5804 22341
imp 503 22342
all 22343
+ 5467 972
= 22345 241
imp 5811 22346
imp 560 22347
all 22348
all 22349
spec 20644 489 20645
spec 22350 54 22351
spec 22344 4304 22352
spec 22339 361 22353
mp 503 22354 638
mp 5796 22355 5860
mp 22309 22335 22356
mp 22281 22307 22357
mp 22253 22279 22358
mp 22225 22251 22359
mp 22188 22223 22360
mp 22149 22186 22361
mp 22105 22147 22362
= 20195 22102
+ 470 21880
= 20184 22365
+ 22365 0
= 20185 22367
imp 96 22368
imp 22366 22369
= 20216 8
= 20217 11
imp 211 22372
imp 22371 22373
all 22374
= 20244 8
+ 20244 20
= 22377 11
imp 211 22378
imp 22376 22379
all 22380
all 22381
spec 218 20195 370
spec 22382 0 22383
spec 22375 22102 22384
spec 22370 497 22385
= 20184 0
+ 541 11103
+ 513 22388
+ 223 22389
+ 1037 22390
+ 51 22391
+ 471 4309
+ 470 22393
+ 51 22394
+ 22392 22395
+ 22391 22394
= 22397 21874
+ 571 11112
+ 541 22399
+ 472 22400
+ 471 22401
+ 513 4321
+ 223 22403
+ 22402 22404
= 22405 21880
+ 51 22402
+ 51 22404
+ 22407 22408
= 22409 22108
imp 22406 22410
imp 643 22411
+ 2429 11124
+ 571 22413
+ 473 22414
+ 513 22415
+ 541 4336
+ 472 22417
+ 22416 22418
= 22419 8
+ 51 22416
+ 51 22418
+ 22421 22422
= 22423 657
imp 22420 22424
imp 643 22425
all 22426
+ 3000 11137
+ 2429 22428
+ 474 22429
+ 541 22430
+ 571 4352
+ 473 22432
+ 22431 22433
= 22434 8
+ 51 22431
+ 51 22433
+ 22436 22437
= 22438 241
imp 22435 22439
imp 662 22440
all 22441
all 22442
+ 3041 7759
+ 3001 22444
+ 3000 22445
+ 475 22446
+ 571 22447
+ 22448 104
= 22449 8
+ 51 22448
+ 22451 603
= 22452 241
imp 22450 22453
imp 662 22454
all 22455
all 22456
all 22457
spec 691 22391 704
spec 22458 22394 22459
spec 22443 1 22460
spec 22427 21874 22461
spec 22412 0 22462
mp 643 22463 710
+ 22390 22393
= 22465 21873
+ 22401 22403
= 22467 21879
+ 58 22401
+ 51 22403
+ 22469 22470
= 22471 21918
imp 22468 22472
imp 503 22473
+ 22415 22417
= 22475 8
+ 58 22415
+ 51 22417
+ 22477 22478
= 22479 555
imp 22476 22480
imp 503 22481
all 22482
+ 22430 22432
= 22484 8
+ 58 22430
+ 51 22432
+ 22486 22487
= 22488 241
imp 22485 22489
imp 560 22490
all 22491
all 22492
+ 22447 104
= 22494 8
+ 58 22447
+ 22496 603
= 22497 241
imp 22495 22498
imp 560 22499
all 22500
all 22501
all 22502
spec 619 22390 632
spec 22503 22393 22504
spec 22493 54 22505
spec 22483 21873 22506
spec 22474 8 22507
mp 503 22508 638
+ 22389 4309
= 22510 20285
+ 22400 4321
= 22512 20295
+ 51 22400
+ 58 4321
+ 22514 22515
= 22516 21949
imp 22513 22517
imp 715 22518
+ 22414 4336
= 22520 8
+ 51 22414
+ 58 4336
+ 22522 22523
= 22524 555
imp 22521 22525
imp 715 22526
all 22527
+ 22429 4352
= 22529 8
+ 51 22429
+ 58 4352
+ 22531 22532
= 22533 241
imp 22530 22534
imp 733 22535
all 22536
all 22537
+ 22446 104
= 22539 8
+ 51 22446
+ 22541 747
= 22542 241
imp 22540 22543
imp 733 22544
all 22545
all 22546
all 22547
spec 762 22389 763
spec 22548 4309 22549
spec 22538 54 22550
spec 22528 20285 22551
spec 22519 20 22552
mp 715 22553 769
+ 22388 4308
= 22555 20284
+ 22399 4320
= 22557 20294
+ 58 22399
+ 22559 4435
= 22560 20454
imp 22558 22561
imp 503 22562
+ 22413 4335
= 22564 8
+ 58 22413
+ 22566 4442
= 22567 555
imp 22565 22568
imp 503 22569
all 22570
+ 22428 4351
= 22572 8
+ 58 22428
+ 22574 4450
= 22575 241
imp 22573 22576
imp 560 22577
all 22578
all 22579
+ 22445 104
= 22581 8
+ 58 22445
+ 22583 603
= 22584 241
imp 22582 22585
imp 560 22586
all 22587
all 22588
all 22589
spec 619 22388 632
spec 22590 4308 22591
spec 22580 54 22592
spec 22571 20284 22593
spec 22563 104 22594
mp 503 22595 638
+ 11103 4307
= 22597 20283
+ 11112 4319
= 22599 20293
+ 58 11112
+ 22601 4466
= 22602 20497
imp 22600 22603
imp 503 22604
+ 11124 4334
= 22606 8
+ 58 11124
+ 22608 4473
= 22609 555
imp 22607 22610
imp 503 22611
all 22612
+ 11137 4350
= 22614 8
+ 58 11137
+ 22616 4481
= 22617 241
imp 22615 22618
imp 560 22619
all 22620
all 22621
+ 22444 104
= 22623 8
+ 58 22444
+ 22625 603
= 22626 241
imp 22624 22627
imp 560 22628
all 22629
all 22630
all 22631
spec 619 11103 632
spec 22632 4307 22633
spec 22622 54 22634
spec 22613 20283 22635
spec 22605 119 22636
mp 503 22637 638
+ 7699 4306
= 22639 20282
+ 7709 4318
= 22641 20292
+ 11280 4497
= 22643 20540
imp 22642 22644
imp 503 22645
+ 7729 4333
= 22647 8
+ 11285 4504
= 22649 555
imp 22648 22650
imp 503 22651
all 22652
+ 7743 4349
= 22654 8
+ 11291 4512
= 22656 241
imp 22655 22657
imp 560 22658
all 22659
all 22660
+ 58 7759
+ 22662 603
= 22663 241
imp 7981 22664
imp 560 22665
all 22666
all 22667
all 22668
spec 619 7699 632
spec 22669 4306 22670
spec 22661 54 22671
spec 22653 20282 22672
spec 22646 231 22673
mp 503 22674 638
+ 3874 4305
= 22676 5201
+ 3885 4317
= 22678 5212
+ 8000 4528
= 22680 20583
imp 22679 22681
imp 503 22682
+ 3899 4332
= 22684 8
+ 8008 4535
= 22686 555
imp 22685 22687
imp 503 22688
all 22689
+ 3914 4348
= 22691 8
+ 8016 4543
= 22693 241
imp 22692 22694
imp 560 22695
all 22696
all 22697
spec 8032 4305 8033
spec 22698 54 22699
spec 22690 5201 22700
spec 22683 230 22701
mp 503 22702 638
+ 4121 4559
= 22704 5456
imp 6095 22705
imp 503 22706
+ 4126 4566
= 22708 555
imp 6101 22709
imp 503 22710
all 22711
+ 4132 4574
= 22713 241
imp 6108 22714
imp 560 22715
all 22716
all 22717
spec 8061 4304 8062
spec 22718 54 22719
spec 22712 4304 22720
spec 22707 361 22721
mp 503 22722 638
mp 6093 22723 6146
mp 22677 22703 22724
mp 22640 22675 22725
mp 22598 22638 22726
mp 22556 22596 22727
mp 22511 22554 22728
mp 22466 22509 22729
mp 22398 22464 22730
= 2891 22395
= 20194 22392
+ 470 22402
= 20182 22734
= 20183 0
+ 22734 0
= 20184 22737
imp 22736 22738
imp 22735 22739
= 20214 8
= 20215 0
= 20216 11
imp 22742 22743
imp 22741 22744
all 22745
= 20242 8
+ 20242 20
= 22748 11
imp 211 22749
imp 22747 22750
all 22751
all 22752
spec 218 20194 370
spec 22753 2891 22754
spec 22746 22392 22755
spec 22740 22395 22756
= 20182 0
+ 513 15534
+ 223 22759
+ 1037 22760
+ 51 22761
+ 22762 3881
+ 22761 3880
= 22764 22391
+ 541 15542
+ 472 22766
+ 471 22767
+ 22768 3891
= 22769 22402
+ 51 22768
+ 22771 3894
= 22772 22407
imp 22770 22773
imp 643 22774
+ 571 15559
+ 473 22776
+ 513 22777
+ 22778 3905
= 22779 8
+ 51 22778
+ 22781 3908
= 22782 657
imp 22780 22783
imp 643 22784
all 22785
+ 2429 15571
+ 474 22787
+ 541 22788
+ 22789 3920
= 22790 8
+ 51 22789
+ 22792 3923
= 22793 241
imp 22791 22794
imp 662 22795
all 22796
all 22797
+ 3000 15584
+ 475 22799
+ 571 22800
+ 22801 104
= 22802 8
+ 51 22801
+ 22804 603
= 22805 241
imp 22803 22806
imp 662 22807
all 22808
all 22809
all 22810
spec 691 22761 704
spec 22811 3880 22812
spec 22798 1 22813
spec 22786 22391 22814
spec 22775 0 22815
mp 643 22816 710
+ 22760 3879
= 22818 22390
+ 22767 3890
= 22820 22401
+ 58 22767
+ 22822 3939
= 22823 22469
imp 22821 22824
imp 503 22825
+ 22777 3904
= 22827 8
+ 58 22777
+ 22829 3946
= 22830 555
imp 22828 22831
imp 503 22832
all 22833
+ 22788 3919
= 22835 8
+ 58 22788
+ 22837 3954
= 22838 241
imp 22836 22839
imp 560 22840
all 22841
all 22842
+ 22800 104
= 22844 8
+ 58 22800
+ 22846 603
= 22847 241
imp 22845 22848
imp 560 22849
all 22850
all 22851
all 22852
spec 619 22760 632
spec 22853 3879 22854
spec 22843 54 22855
spec 22834 22390 22856
spec 22826 8 22857
mp 503 22858 638
+ 22759 3878
= 22860 22389
+ 22766 3889
= 22862 22400
+ 51 22766
+ 22864 3970
= 22865 22514
imp 22863 22866
imp 643 22867
+ 22776 3903
= 22869 8
+ 51 22776
+ 22871 3977
= 22872 657
imp 22870 22873
imp 643 22874
all 22875
+ 22787 3918
= 22877 8
+ 51 22787
+ 22879 3985
= 22880 241
imp 22878 22881
imp 662 22882
all 22883
all 22884
+ 22799 104
= 22886 8
+ 51 22799
+ 22888 603
= 22889 241
imp 22887 22890
imp 662 22891
all 22892
all 22893
all 22894
spec 691 22759 704
spec 22895 3878 22896
spec 22885 1 22897
spec 22876 22389 22898
spec 22868 20 22899
mp 643 22900 710
+ 15534 3877
= 22902 22388
+ 15542 3888
= 22904 22399
+ 58 15542
+ 22906 4001
= 22907 22559
imp 22905 22908
imp 503 22909
+ 15559 3902
= 22911 8
+ 58 15559
+ 22913 4008
= 22914 555
imp 22912 22915
imp 503 22916
all 22917
+ 15571 3917
= 22919 8
+ 58 15571
+ 22921 4016
= 22922 241
imp 22920 22923
imp 560 22924
all 22925
all 22926
+ 58 15584
+ 22928 603
= 22929 241
imp 15718 22930
imp 560 22931
all 22932
all 22933
all 22934
spec 619 15534 632
spec 22935 3877 22936
spec 22927 54 22937
spec 22918 22388 22938
spec 22910 104 22939
mp 503 22940 638
+ 15737 4032
= 22942 22601
imp 12430 22943
imp 503 22944
+ 15745 4039
= 22946 555
imp 12436 22947
imp 503 22948
all 22949
+ 15753 4047
= 22951 241
imp 12443 22952
imp 560 22953
all 22954
all 22955
spec 15767 3876 15768
spec 22956 54 22957
spec 22950 11103 22958
spec 22945 119 22959
mp 503 22960 638
mp 12428 22961 12475
mp 22903 22941 22962
mp 22861 22901 22963
mp 22819 22859 22964
mp 22765 22817 22965
= 20193 22762
+ 470 22768
= 20181 22968
+ 22968 0
= 20182 22970
imp 4161 22971
imp 22969 22972
= 20213 8
= 20214 11
imp 4165 22975
imp 22974 22976
all 22977
= 20241 8
+ 20241 20
= 22980 11
imp 211 22981
imp 22979 22982
all 22983
all 22984
spec 218 20193 370
spec 22985 361 22986
spec 22978 22762 22987
spec 22973 3881 22988
= 20181 0
+ 1037 6781
+ 51 22991
+ 22992 15916
+ 22991 15915
= 22994 22761
+ 471 6791
+ 22996 15923
= 22997 22768
+ 51 22996
+ 22999 15926
= 23000 22771
imp 22998 23001
imp 643 23002
+ 513 6811
+ 23004 15934
= 23005 8
+ 51 23004
+ 23007 15937
= 23008 657
imp 23006 23009
imp 643 23010
all 23011
+ 541 6825
+ 23013 15946
= 23014 8
+ 51 23013
+ 23016 15949
= 23017 241
imp 23015 23018
imp 662 23019
all 23020
all 23021
+ 571 8129
+ 23023 104
= 23024 8
+ 51 23023
+ 23026 603
= 23027 241
imp 23025 23028
imp 662 23029
all 23030
all 23031
all 23032
spec 691 22991 704
spec 23033 15915 23034
spec 23022 1 23035
spec 23012 22761 23036
spec 23003 0 23037
mp 643 23038 710
+ 6781 15914
= 23040 22760
+ 6791 15922
= 23042 22767
+ 58 6791
+ 23044 15980
= 23045 22822
imp 23043 23046
imp 503 23047
+ 6811 15933
= 23049 8
+ 58 6811
+ 23051 15987
= 23052 555
imp 23050 23053
imp 503 23054
all 23055
+ 6825 15945
= 23057 8
+ 58 6825
+ 23059 15995
= 23060 241
imp 23058 23061
imp 560 23062
all 23063
all 23064
+ 58 8129
+ 23066 603
= 23067 241
imp 8171 23068
imp 560 23069
all 23070
all 23071
all 23072
spec 619 6781 632
spec 23073 15914 23074
spec 23065 54 23075
spec 23056 22760 23076
spec 23048 8 23077
mp 503 23078 638
+ 6780 15913
= 23080 22759
+ 6790 15921
= 23082 22766
+ 6877 16022
= 23084 22864
imp 23083 23085
imp 643 23086
+ 6810 15932
= 23088 8
+ 6885 16029
= 23090 657
imp 23089 23091
imp 643 23092
all 23093
+ 6824 15944
= 23095 8
+ 6893 16037
= 23097 241
imp 23096 23098
imp 662 23099
all 23100
all 23101
spec 8218 15913 8219
spec 23102 1 23103
spec 23094 22759 23104
spec 23087 20 23105
mp 643 23106 710
+ 6779 15912
= 23108 15534
+ 6789 15920
= 23110 15542
+ 6909 16064
= 23112 22906
imp 23111 23113
imp 503 23114
+ 6809 15931
= 23116 8
+ 6917 16071
= 23118 555
imp 23117 23119
imp 503 23120
all 23121
+ 6823 15943
= 23123 8
+ 6925 16079
= 23125 241
imp 23124 23126
imp 560 23127
all 23128
all 23129
spec 8257 15912 8258
spec 23130 54 23131
spec 23122 15534 23132
spec 23115 104 23133
mp 503 23134 638
+ 6949 16102
= 23136 15737
imp 20025 23137
imp 715 23138
+ 6957 16107
= 23140 555
imp 20031 23141
imp 715 23142
all 23143
+ 6965 16113
= 23145 241
imp 20038 23146
imp 733 23147
all 23148
all 23149
+ 8289 747
= 23151 241
imp 8288 23152
imp 733 23153
all 23154
all 23155
all 23156
spec 762 6778 763
spec 23157 10156 23158
spec 23150 54 23159
spec 23144 9816 23160
spec 23139 119 23161
mp 715 23162 769
mp 20023 23163 20099
mp 23109 23135 23164
mp 23081 23107 23165
mp 23041 23079 23166
mp 22995 23039 23167
= 20192 22992
+ 470 22996
= 20180 23170
+ 23170 0
= 20181 23172
imp 16162 23173
imp 23171 23174
= 20212 8
= 20213 11
imp 19895 23177
imp 23176 23178
all 23179
= 20240 8
+ 20240 20
= 23182 11
imp 211 23183
imp 23181 23184
all 23185
all 23186
spec 218 20192 370
spec 23187 15514 23188
spec 23180 22992 23189
spec 23175 15916 23190
= 20180 0
+ 3539 6783
+ 3538 6782
= 23194 22991
+ 3545 6792
= 23196 22996
+ 3549 6801
= 23198 22999
imp 23197 23199
imp 643 23200
+ 3555 6812
= 23202 8
+ 3559 6815
= 23204 657
imp 23203 23205
imp 643 23206
all 23207
+ 3566 6826
= 23209 8
+ 3570 6829
= 23211 241
imp 23210 23212
imp 662 23213
all 23214
all 23215
spec 3588 6782 3589
spec 23216 1 23217
spec 23208 22991 23218
spec 23201 0 23219
mp 643 23220 710
+ 495 6781
= 23222 6781
+ 511 6791
= 23224 6791
+ 3599 6845
= 23226 23044
imp 23225 23227
imp 503 23228
+ 539 6811
= 23230 8
+ 3607 6853
= 23232 555
imp 23231 23233
imp 503 23234
all 23235
+ 569 6825
= 23237 8
+ 3616 6861
= 23239 241
imp 23238 23240
imp 560 23241
all 23242
all 23243
spec 3631 6781 3632
spec 23244 54 23245
spec 23236 6781 23246
spec 23229 8 23247
mp 503 23248 638
+ 494 6780
= 23250 6780
+ 510 6790
= 23252 6790
+ 718 6877
= 23254 6877
imp 23253 23255
imp 643 23256
+ 538 6810
= 23258 8
+ 726 6885
= 23260 657
imp 23259 23261
imp 643 23262
all 23263
+ 568 6824
= 23265 8
+ 736 6893
= 23267 241
imp 23266 23268
imp 662 23269
all 23270
all 23271
spec 2042 6780 2043
spec 23272 1 23273
spec 23264 6780 23274
spec 23257 20 23275
mp 643 23276 710
+ 775 6909
= 23278 6909
imp 7231 23279
imp 715 23280
+ 783 6917
= 23282 555
imp 7239 23283
imp 715 23284
all 23285
+ 792 6925
= 23287 241
imp 7248 23288
imp 733 23289
all 23290
all 23291
+ 802 747
= 23293 241
imp 801 23294
imp 733 23295
all 23296
all 23297
all 23298
spec 762 493 763
spec 23299 6779 23300
spec 23292 54 23301
spec 23286 6779 23302
spec 23281 104 23303
mp 715 23304 769
mp 7229 23305 7357
mp 23251 23277 23306
mp 23223 23249 23307
mp 23195 23221 23308
= 20180 3819
imp 7049 23310
imp 3817 23311
= 20212 11
imp 7053 23313
imp 210 23314
all 23315
spec 3831 6533 3832
spec 23316 3539 23317
spec 23312 6783 23318
mp 3815 23319 3869
mp 7048 23320 7556
subst 23192 23193 22992 23309 23321
mp 23169 23191 23322
mp 16139 23323 16329
subst 22990 22993 22762 23168 23324
mp 22967 22989 23325
mp 4160 23326 4295
subst 22758 22763 22392 22966 23327
mp 22733 22757 23328
+ 4312 1196
+ 4311 1195
= 23331 22394
+ 4323 1203
= 23333 22404
+ 4326 1207
= 23335 22408
imp 23334 23336
imp 643 23337
+ 4338 1215
= 23339 8
+ 4341 1219
= 23341 657
imp 23340 23342
imp 643 23343
all 23344
+ 4354 1228
= 23346 8
+ 4357 1232
= 23348 241
imp 23347 23349
imp 662 23350
all 23351
all 23352
spec 5551 1195 5552
spec 23353 1 23354
spec 23345 22394 23355
spec 23338 0 23356
mp 643 23357 710
+ 4310 1194
= 23359 22393
+ 4322 1202
= 23361 22403
+ 4373 1268
= 23363 22470
imp 23362 23364
imp 643 23365
+ 4337 1214
= 23367 8
+ 4380 1276
= 23369 657
imp 23368 23370
imp 643 23371
all 23372
+ 4353 1227
= 23374 8
+ 4388 1285
= 23376 241
imp 23375 23377
imp 662 23378
all 23379
all 23380
spec 14844 1194 14845
spec 23381 1 23382
spec 23373 22393 23383
spec 23366 8 23384
mp 643 23385 710
+ 4404 1313
= 23387 22515
imp 15116 23388
imp 715 23389
+ 4411 1321
= 23391 555
imp 15122 23392
imp 715 23393
all 23394
+ 4419 1330
= 23396 241
imp 15129 23397
imp 733 23398
all 23399
all 23400
+ 5625 747
= 23402 241
imp 5624 23403
imp 733 23404
all 23405
all 23406
all 23407
spec 762 4309 763
spec 23408 494 23409
spec 23401 54 23410
spec 23395 4309 23411
spec 23390 20 23412
mp 715 23413 769
mp 15114 23414 15248
mp 23360 23386 23415
mp 23332 23358 23416
= 20183 5873
imp 1589 23418
imp 15252 23419
= 20215 11
imp 1595 23421
imp 9530 23422
all 23423
spec 15265 20 15266
spec 23424 4312 23425
spec 23420 1196 23426
mp 4614 23427 4753
mp 1585 23428 1759
subst 22736 23330 22395 23417 23429
mp 22732 23329 23430
subst 22387 22396 22102 22731 23431
mp 22364 22386 23432
mp 1036 23433 1186
subst 22088 22103 21875 22363 23434
mp 22087 22101 23435
subst 21872 21876 20279 22086 23436
spec 221 20196 370
subst 21869 21870 20279 23437 23438
mp 21845 21868 23439
mp 2217 23440 2290
subst 20272 21513 20279 21844 23441
subst 20272 20279 20263 21512 23442
mp 20269 20270 23443
intro 23444
mp 20211 20267 23445
+ 20201 0
= 23447 20184
imp 23448 86
all 23449
imp 23450 86
+ 20223 0
= 23452 20216
imp 23453 86
all 23454
imp 23455 86
+ 20216 8
= 20229 23457
imp 23458 86
all 23459
imp 23460 86
imp 400 23461
imp 23456 23462
+ 20674 0
= 23464 20244
imp 23465 86
all 23466
imp 23467 86
+ 20676 0
+ 20244 8
= 23469 23470
imp 23471 86
all 23472
imp 23473 86
imp 100 23474
imp 23468 23475
all 23476
+ 12746 119
+ 23478 590
+ 23479 9760
+ 231 561
+ 23480 23481
+ 23482 0
= 23483 104
imp 23484 86
all 23485
imp 23486 86
+ 23482 20
+ 23488 0
= 23489 127
imp 23490 86
all 23491
imp 23492 86
imp 100 23493
imp 23487 23494
all 23495
all 23496
spec 136 20262 370
spec 23497 20195 23498
spec 23477 151 23499
spec 23463 0 23500
= 380 20183
imp 23502 86
all 23503
imp 23504 86
+ 20200 0
= 23506 20182
imp 23507 86
all 23508
imp 23509 86
+ 20222 0
= 23511 20214
imp 23512 86
all 23513
imp 23514 86
+ 2952 0
= 23516 8
imp 23517 86
all 23518
imp 23519 86
+ 20214 8
= 23452 23521
imp 23522 86
all 23523
imp 23524 86
imp 23520 23525
imp 23515 23526
+ 20673 0
= 23528 20242
imp 23529 86
all 23530
imp 23531 86
+ 20990 0
+ 20242 8
= 23533 23534
imp 23535 86
all 23536
imp 23537 86
imp 100 23538
imp 23532 23539
all 23540
+ 23480 0
= 23542 104
imp 23543 86
all 23544
imp 23545 86
+ 23480 20
+ 23547 0
= 23548 127
imp 23549 86
all 23550
imp 23551 86
imp 100 23552
imp 23546 23553
all 23554
all 23555
spec 136 20261 370
spec 23556 20194 23557
spec 23541 2892 23558
spec 23527 2891 23559
+ 20199 0
= 23561 20181
imp 23562 86
all 23563
imp 23564 86
+ 20221 0
= 23566 20213
imp 23567 86
all 23568
imp 23569 86
+ 20213 8
= 23511 23571
imp 23572 86
all 23573
imp 23574 86
imp 11945 23575
imp 23570 23576
+ 20672 0
= 23578 20241
imp 23579 86
all 23580
imp 23581 86
+ 21240 0
+ 20241 8
= 23583 23584
imp 23585 86
all 23586
imp 23587 86
imp 100 23588
imp 23582 23589
all 23590
+ 23479 0
= 23592 104
imp 23593 86
all 23594
imp 23595 86
+ 23479 20
+ 23597 0
= 23598 127
imp 23599 86
all 23600
imp 23601 86
imp 100 23602
imp 23596 23603
all 23604
all 23605
spec 136 20260 370
spec 23606 20193 23607
spec 23591 9796 23608
spec 23577 361 23609
+ 20198 0
= 23611 20180
imp 23612 86
all 23613
imp 23614 86
+ 20220 0
= 23616 20212
imp 23617 86
all 23618
imp 23619 86
+ 20212 8
= 23566 23621
imp 23622 86
all 23623
imp 23624 86
imp 15353 23625
imp 23620 23626
+ 20671 0
= 23628 20240
imp 23629 86
all 23630
imp 23631 86
+ 21299 0
+ 20240 8
= 23633 23634
imp 23635 86
all 23636
imp 23637 86
imp 100 23638
imp 23632 23639
all 23640
+ 23478 0
= 23642 104
imp 23643 86
all 23644
imp 23645 86
+ 23478 20
+ 23647 0
= 23648 127
imp 23649 86
all 23650
imp 23651 86
imp 100 23652
imp 23646 23653
all 23654
all 23655
spec 136 20259 370
spec 23656 20192 23657
spec 23641 378 23658
spec 23627 15514 23659
= 11 6544
imp 23661 86
all 23662
imp 23663 86
= 12782 20
imp 23665 86
all 23666
imp 23667 86
= 15345 104
imp 23669 86
all 23670
imp 23671 86
= 23616 127
imp 23673 86
all 23674
imp 23675 86
imp 100 23676
imp 23672 23677
= 15360 119
imp 23679 86
all 23680
imp 23681 86
+ 119 8
= 15365 23683
imp 23684 86
all 23685
imp 23686 86
imp 100 23687
imp 23682 23688
all 23689
spec 15388 8 15389
spec 23690 0 23691
spec 23678 6533 23692
= 12634 8
spec 15397 8 15398
refl 8
law 23696
subst 369 8 12634 370 23697
mp 23694 23695 23698
mp 23668 23693 23699
spec 101 6533 2335
mp 6556 23701 370
mp 23664 23700 23702
mp 23615 23660 23703
mp 18053 23704 18102
mp 23565 23610 23705
mp 11893 23706 11949
mp 23510 23560 23707
= 2892 2891
imp 5872 23520
spec 102 2892 370
spec 23710 2891 23711
= 0 20183
refl 2891
law 23714
subst 23713 2891 2892 370 23715
mp 23709 23712 23716
mp 23505 23708 23717
mp 23451 23501 23718
mp 395 23719 370
mp 20207 23446 23720
mp 20191 20197 23721
intro 23722
mp 396 408 23723
mp 389 391 23724
+ 20201 104
s 23726
+ 23727 0
= 23728 23726
imp 23729 86
all 23730
imp 23731 86
+ 20262 20
spec 164 23733 370
+ 20184 9
+ 23735 0
= 23736 23726
imp 23737 86
all 23738
imp 23739 86
= 23728 23735
imp 23741 86
all 23742
imp 23743 86
+ 20223 119
s 23745
+ 23746 0
+ 20216 151
= 23747 23748
imp 23749 86
all 23750
imp 23751 86
+ 23748 0
= 23753 8
imp 23754 86
all 23755
imp 23756 86
= 23747 8
imp 23758 86
all 23759
imp 23760 86
imp 23757 23761
imp 23752 23762
+ 20674 231
s 23764
+ 23765 0
= 23766 20
imp 23767 86
all 23768
imp 23769 86
= 23766 8
imp 23771 86
all 23772
imp 23773 86
imp 100 23774
imp 23770 23775
all 23776
+ 20195 176
s 23733
spec 117 23779 370
spec 23777 23778 23780
spec 23763 23733 23781
+ 23779 1
= 23783 23778
spec 23742 1 370
+ 23727 1
= 23786 0
= 0 23735
= 23735 0
+ 22102 1769
+ 21874 1192
= 23791 20278
+ 21880 1201
= 23793 20304
+ 22108 1771
= 23795 20308
imp 23794 23796
imp 715 23797
+ 21889 1213
= 23799 8
+ 22115 1776
= 23801 555
imp 23800 23802
imp 715 23803
all 23804
+ 21899 1226
= 23806 8
+ 22123 1782
= 23808 241
imp 23807 23809
imp 733 23810
all 23811
all 23812
spec 22141 1192 22142
spec 23813 54 23814
spec 23805 20278 23815
spec 23798 0 23816
mp 715 23817 769
+ 21873 1191
= 23819 20277
+ 21879 1200
= 23821 20303
+ 21918 1267
= 23823 20370
imp 23822 23824
imp 503 23825
+ 21888 1212
= 23827 8
+ 21925 1275
= 23829 555
imp 23828 23830
imp 503 23831
all 23832
+ 21898 1225
= 23834 8
+ 21933 1284
= 23836 241
imp 23835 23837
imp 560 23838
all 23839
all 23840
spec 22180 1191 22181
spec 23841 54 23842
spec 23833 20277 23843
spec 23826 8 23844
mp 503 23845 638
+ 21949 1312
= 23847 20413
imp 20410 23848
imp 503 23849
+ 21956 1320
= 23851 555
imp 20418 23852
imp 503 23853
all 23854
+ 21964 1329
= 23856 241
imp 20426 23857
imp 560 23858
all 23859
all 23860
spec 22217 483 22218
spec 23861 54 23862
spec 23855 20276 23863
spec 23850 20 23864
mp 503 23865 638
mp 20408 23866 20655
mp 23820 23846 23867
mp 23792 23818 23868
= 23735 22367
imp 2521 23870
imp 22366 23871
= 23748 11
imp 2527 23873
imp 22371 23874
all 23875
spec 22382 176 22383
spec 23876 22102 23877
spec 23872 1769 23878
mp 22364 23879 23432
mp 2519 23880 2556
subst 23789 23790 20279 23869 23881
refl 23778
law 23883
subst 23788 23778 20279 23882 23884
= 23779 20279
= 23727 21846
= 23786 21848
imp 2235 23888
imp 23887 23889
= 23746 8
+ 23746 1
= 23892 11
imp 2235 23893
imp 23891 23894
all 23895
= 23765 8
+ 23765 20
= 23898 11
imp 211 23899
imp 23897 23900
all 23901
all 23902
spec 218 23779 370
spec 23903 1 23904
spec 23896 20279 23905
spec 23890 1943 23906
= 23727 0
+ 54 23733
+ 54 23726
= 23910 0
= 23733 21875
= 23726 0
= 23910 1590
imp 23913 23914
imp 1588 23915
= 23745 0
+ 54 23745
= 23918 11
imp 23917 23919
imp 1594 23920
all 23921
spec 1605 23733 1606
spec 23922 1193 23923
spec 23916 21875 23924
mp 1586 23925 1708
+ 20288 1196
+ 20287 1195
= 23928 21874
+ 20297 1203
= 23930 21880
+ 20306 1207
= 23932 21883
imp 23931 23933
imp 503 23934
+ 20317 1215
= 23936 8
+ 20320 1219
= 23938 555
imp 23937 23939
imp 503 23940
all 23941
+ 20331 1228
= 23943 8
+ 20334 1232
= 23945 241
imp 23944 23946
imp 560 23947
all 23948
all 23949
spec 20357 1195 20358
spec 23950 54 23951
spec 23942 21874 23952
spec 23935 0 23953
mp 503 23954 638
+ 20286 1194
= 23956 21873
+ 20296 1202
= 23958 21879
+ 20368 1268
= 23960 21918
imp 23959 23961
imp 503 23962
+ 20316 1214
= 23964 8
+ 20376 1276
= 23966 555
imp 23965 23967
imp 503 23968
all 23969
+ 20330 1227
= 23971 8
+ 20384 1285
= 23973 241
imp 23972 23974
imp 560 23975
all 23976
all 23977
spec 20400 1194 20401
spec 23978 54 23979
spec 23970 21873 23980
spec 23963 8 23981
mp 503 23982 638
+ 20411 1313
= 23984 21949
imp 22190 23985
imp 715 23986
+ 20419 1321
= 23988 555
imp 22196 23989
imp 715 23990
all 23991
+ 20427 1330
= 23993 241
imp 22203 23994
imp 733 23995
all 23996
all 23997
spec 20443 494 20444
spec 23998 54 23999
spec 23992 20285 24000
spec 23987 20 24001
mp 715 24002 769
mp 22188 24003 22360
mp 23957 23983 24004
mp 23929 23955 24005
= 23726 20662
imp 1589 24007
imp 20661 24008
= 23745 11
imp 1595 24010
imp 20666 24011
all 24012
spec 20681 20 20682
spec 24013 20288 24014
spec 24009 1196 24015
mp 20659 24016 21506
mp 1585 24017 1759
subst 23913 23927 21875 24006 24018
mp 23912 23926 24019
subst 23911 21876 20279 22086 24020
spec 221 23733 370
subst 23908 23909 20279 24021 24022
mp 23886 23907 24023
mp 2217 24024 2290
subst 23787 21513 20279 21844 24025
subst 23787 20279 23778 23885 24026
mp 23784 23785 24027
intro 24028
mp 23744 23782 24029
+ 20184 0
= 24031 20201
imp 24032 86
all 24033
imp 24034 86
+ 20216 0
= 24036 20223
imp 24037 86
all 24038
imp 24039 86
+ 20223 8
= 23753 24041
imp 24042 86
all 24043
imp 24044 86
imp 169 24045
imp 24040 24046
+ 20244 0
= 24048 20674
imp 24049 86
all 24050
imp 24051 86
+ 22377 0
+ 20674 8
= 24053 24054
imp 24055 86
all 24056
imp 24057 86
imp 100 24058
imp 24052 24059
all 24060
+ 231 6667
+ 24062 17378
+ 24063 561
+ 590 230
+ 24064 24065
+ 24066 0
= 24067 104
imp 24068 86
all 24069
imp 24070 86
+ 24066 20
+ 24072 0
= 24073 127
imp 24074 86
all 24075
imp 24076 86
imp 100 24077
imp 24071 24078
all 24079
all 24080
spec 136 20195 370
spec 24081 20262 24082
spec 24061 176 24083
spec 24047 20 24084
+ 20183 0
= 24086 379
imp 24087 86
all 24088
imp 24089 86
+ 20182 0
= 24091 20200
imp 24092 86
all 24093
imp 24094 86
+ 20214 0
= 24096 20222
imp 24097 86
all 24098
imp 24099 86
+ 20215 0
= 24101 8
imp 24102 86
all 24103
imp 24104 86
+ 20222 8
= 24036 24106
imp 24107 86
all 24108
imp 24109 86
imp 24105 24110
imp 24100 24111
+ 20242 0
= 24113 20673
imp 24114 86
all 24115
imp 24116 86
+ 22748 0
+ 20673 8
= 24118 24119
imp 24120 86
all 24121
imp 24122 86
imp 100 24123
imp 24117 24124
all 24125
+ 24064 0
= 24127 104
imp 24128 86
all 24129
imp 24130 86
+ 24064 20
+ 24132 0
= 24133 127
imp 24134 86
all 24135
imp 24136 86
imp 100 24137
imp 24131 24138
all 24139
all 24140
spec 136 20194 370
spec 24141 20261 24142
spec 24126 2891 24143
spec 24112 2892 24144
+ 20181 0
= 24146 20199
imp 24147 86
all 24148
imp 24149 86
+ 20213 0
= 24151 20221
imp 24152 86
all 24153
imp 24154 86
+ 20221 8
= 24096 24156
imp 24157 86
all 24158
imp 24159 86
imp 9625 24160
imp 24155 24161
+ 20241 0
= 24163 20672
imp 24164 86
all 24165
imp 24166 86
+ 22980 0
+ 20672 8
= 24168 24169
imp 24170 86
all 24171
imp 24172 86
imp 100 24173
imp 24167 24174
all 24175
+ 24063 0
= 24177 104
imp 24178 86
all 24179
imp 24180 86
+ 24063 20
+ 24182 0
= 24183 127
imp 24184 86
all 24185
imp 24186 86
imp 100 24187
imp 24181 24188
all 24189
all 24190
spec 136 20193 370
spec 24191 20260 24192
spec 24176 361 24193
spec 24162 9796 24194
+ 20180 0
= 24196 20198
imp 24197 86
all 24198
imp 24199 86
+ 20212 0
= 24201 20220
imp 24202 86
all 24203
imp 24204 86
+ 20220 8
= 24151 24206
imp 24207 86
all 24208
imp 24209 86
imp 17451 24210
imp 24205 24211
+ 20240 0
= 24213 20671
imp 24214 86
all 24215
imp 24216 86
+ 23182 0
+ 20671 8
= 24218 24219
imp 24220 86
all 24221
imp 24222 86
imp 100 24223
imp 24217 24224
all 24225
+ 24062 0
= 24227 104
imp 24228 86
all 24229
imp 24230 86
+ 24062 20
+ 24232 0
= 24233 127
imp 24234 86
all 24235
imp 24236 86
imp 100 24237
imp 24231 24238
all 24239
all 24240
spec 136 20192 370
spec 24241 20259 24242
spec 24226 15514 24243
spec 24212 378 24244
= 6703 8
imp 24246 86
all 24247
imp 24248 86
= 28 12639
imp 24250 86
all 24251
imp 24252 86
= 105 12671
imp 24254 86
all 24255
imp 24256 86
+ 12671 8
= 24201 24258
imp 24259 86
all 24260
imp 24261 86
imp 9669 24262
imp 24257 24263
= 120 12711
imp 24265 86
all 24266
imp 24267 86
+ 12711 8
= 126 24269
imp 24270 86
all 24271
imp 24272 86
imp 100 24273
imp 24268 24274
all 24275
spec 6505 12634 6506
spec 24276 6533 24277
spec 24264 0 24278
spec 6510 12634 6511
mp 12651 24280 370
mp 24253 24279 24281
= 6533 0
spec 9670 0 9671
= 0 8
refl 0
law 24286
subst 24285 0 6533 370 24287
mp 24283 24284 24288
mp 24249 24282 24289
mp 24200 24245 24290
mp 17403 24291 17455
mp 24150 24195 24292
mp 12557 24293 12612
mp 24095 24145 24294
imp 22736 24105
spec 102 2891 370
spec 24296 2892 24297
mp 2893 24298 370
mp 24090 24295 24299
mp 24035 24085 24300
mp 342 24301 370
mp 23740 24030 24302
mp 23732 23734 24303
intro 24304
mp 2345 2347 24305
mp 113 23725 24306
intro 24307
mp 2894 370 370
intro 24309
intro 24310
mp 2897 370 24311
intro 24312
dne 24313
mp 2890 24314 370
mp 2893 24308 24315
intro 24316
s 379
+ 24318 0
= 24319 381
imp 24320 86
all 24321
imp 24322 86
imp 24323 86
s 2952
+ 24325 0
= 24326 8
imp 24327 86
all 24328
imp 24329 86
imp 24330 86
= 11 2952
imp 24332 86
all 24333
imp 24334 86
imp 24331 24335
spec 208 2892 370
spec 24336 378 24337
+ 20 232
+ 24339 378
+ 24340 381
s 24341
+ 24342 0
= 24343 24341
imp 24344 86
all 24345
imp 24346 86
+ 8 15514
+ 24348 361
+ 24349 378
spec 164 24350 370
+ 13401 9748
+ 24352 24318
+ 24353 0
= 24354 24341
imp 24355 86
all 24356
imp 24357 86
= 24343 24353
imp 24359 86
all 24360
imp 24361 86
+ 104 15481
+ 24363 381
+ 24364 531
s 24365
+ 24366 0
+ 13415 9745
+ 24368 24325
= 24367 24369
imp 24370 86
all 24371
imp 24372 86
+ 24369 0
= 24374 8
imp 24375 86
all 24376
imp 24377 86
= 24367 8
imp 24379 86
all 24380
imp 24381 86
imp 24378 24382
imp 24373 24383
+ 119 15898
+ 24385 531
+ 24386 561
s 24387
+ 24388 0
= 24389 20
imp 24390 86
all 24391
imp 24392 86
= 24389 8
imp 24394 86
all 24395
imp 24396 86
imp 100 24397
imp 24393 24398
all 24399
+ 13447 9796
s 2892
+ 24401 24402
s 24350
spec 117 24404 370
spec 24400 24403 24405
spec 24384 24350 24406
+ 24404 6533
= 24408 24403
spec 24360 6533 370
+ 24342 6544
= 24411 0
+ 223 20276
+ 1037 24413
+ 51 24414
= 0 24353
= 24353 0
+ 51 20689
+ 24418 3021
+ 20689 3020
= 24420 24414
+ 20696 3040
+ 472 20302
+ 471 24423
= 24422 24424
+ 51 20696
+ 24426 3060
+ 51 24424
= 24427 24428
imp 24425 24429
imp 643 24430
+ 20706 3073
= 24432 8
+ 51 20706
+ 24434 3085
= 24435 657
imp 24433 24436
imp 643 24437
all 24438
+ 20717 3098
= 24440 8
+ 51 20717
+ 24442 3110
= 24443 241
imp 24441 24444
imp 662 24445
all 24446
all 24447
+ 51 20731
+ 24449 603
= 24450 241
imp 20733 24451
imp 662 24452
all 24453
all 24454
all 24455
spec 691 20689 704
spec 24456 3020 24457
spec 24448 1 24458
spec 24439 24414 24459
spec 24431 0 24460
mp 643 24461 710
+ 20688 3019
= 24463 24413
+ 20695 3039
= 24465 24423
+ 20752 3145
+ 58 24423
= 24467 24468
imp 24466 24469
imp 715 24470
+ 20705 3072
= 24472 8
+ 20759 3154
= 24474 555
imp 24473 24475
imp 715 24476
all 24477
+ 20716 3097
= 24479 8
+ 20767 3163
= 24481 241
imp 24480 24482
imp 733 24483
all 24484
all 24485
spec 20783 3019 20784
spec 24486 54 24487
spec 24478 24413 24488
spec 24471 8 24489
mp 715 24490 769
+ 20687 3018
= 24492 20276
+ 20694 3038
= 24494 20302
+ 20794 3191
+ 51 20302
= 24496 24497
imp 24495 24498
imp 643 24499
+ 20704 3071
= 24501 8
+ 20801 3200
= 24503 657
imp 24502 24504
imp 643 24505
all 24506
+ 20715 3096
= 24508 8
+ 20809 3209
= 24510 241
imp 24509 24511
imp 662 24512
all 24513
all 24514
spec 20825 3018 20826
spec 24515 1 24516
spec 24507 20276 24517
spec 24500 20 24518
mp 643 24519 710
+ 16626 3017
= 24521 20275
+ 16635 3037
= 24523 20301
+ 20836 3237
= 24525 20456
imp 24524 24526
imp 503 24527
+ 16647 3070
= 24529 8
+ 20843 3246
= 24531 555
imp 24530 24532
imp 503 24533
all 24534
+ 16660 3095
= 24536 8
+ 20851 3255
= 24538 241
imp 24537 24539
imp 560 24540
all 24541
all 24542
spec 20867 3017 20868
spec 24543 54 24544
spec 24535 20275 24545
spec 24528 104 24546
mp 503 24547 638
+ 16625 3016
= 24549 20274
+ 16634 3036
= 24551 20300
+ 16775 3283
= 24553 20499
imp 24552 24554
imp 503 24555
+ 16646 3069
= 24557 8
+ 16782 3292
= 24559 555
imp 24558 24560
imp 503 24561
all 24562
+ 16659 3094
= 24564 8
+ 16790 3301
= 24566 241
imp 24565 24567
imp 560 24568
all 24569
all 24570
spec 20906 3016 20907
spec 24571 54 24572
spec 24563 20274 24573
spec 24556 119 24574
mp 503 24575 638
+ 13467 3015
= 24577 20273
+ 13477 3035
= 24579 20299
+ 16802 3329
= 24581 20542
imp 24580 24582
imp 503 24583
+ 13497 3068
= 24585 8
+ 16807 3338
= 24587 555
imp 24586 24588
imp 503 24589
all 24590
+ 13511 3093
= 24592 8
+ 16813 3347
= 24594 241
imp 24593 24595
imp 560 24596
all 24597
all 24598
spec 20943 3015 20944
spec 24599 54 24600
spec 24591 20273 24601
spec 24584 231 24602
mp 503 24603 638
+ 4305 3014
= 24605 4763
+ 4317 3034
= 24607 4774
+ 13767 3375
= 24609 20585
imp 24608 24610
imp 503 24611
+ 4332 3067
= 24613 8
+ 13775 3384
= 24615 555
imp 24614 24616
imp 503 24617
all 24618
+ 4348 3092
= 24620 8
+ 13783 3393
= 24622 241
imp 24621 24623
imp 560 24624
all 24625
all 24626
spec 13797 3014 13798
spec 24627 54 24628
spec 24619 4763 24629
spec 24612 230 24630
mp 503 24631 638
+ 4559 3421
= 24633 5100
imp 13807 24634
imp 715 24635
+ 4566 3430
= 24637 555
imp 13813 24638
imp 715 24639
all 24640
+ 4574 3439
= 24642 241
imp 13820 24643
imp 733 24644
all 24645
all 24646
spec 5827 478 5828
spec 24647 54 24648
spec 24641 3022 24649
spec 24636 361 24650
mp 715 24651 769
mp 13805 24652 13858
mp 24606 24632 24653
mp 24578 24604 24654
mp 24550 24576 24655
mp 24522 24548 24656
mp 24493 24520 24657
mp 24464 24491 24658
mp 24421 24462 24659
= 24402 3021
= 24401 24418
+ 470 20696
= 24352 24663
= 24318 0
+ 24663 0
= 24353 24666
imp 24665 24667
imp 24664 24668
= 24368 8
= 24325 0
= 24369 11
imp 24671 24672
imp 24670 24673
all 24674
+ 13879 9737
= 24676 8
+ 24676 20
= 24678 11
imp 211 24679
imp 24677 24680
all 24681
all 24682
spec 218 24401 370
spec 24683 24402 24684
spec 24675 24418 24685
spec 24669 3021 24686
= 24352 0
+ 13473 10161
+ 13491 10172
= 24690 24426
imp 21006 24691
imp 643 24692
+ 13505 10184
= 24694 657
imp 21013 24695
imp 643 24696
all 24697
+ 13519 10197
= 24699 241
imp 21021 24700
imp 662 24701
all 24702
all 24703
spec 13541 10160 13542
spec 24704 1 24705
spec 24698 20689 24706
spec 24693 0 24707
mp 643 24708 710
mp 21004 24709 21224
= 24352 13870
imp 10454 24711
imp 13869 24712
= 24368 11
imp 21234 24714
imp 13874 24715
all 24716
spec 13886 9796 13887
spec 24717 13473 24718
spec 24713 10161 24719
mp 13867 24720 14169
mp 10431 24721 10807
subst 24688 24689 24418 24710 24722
mp 24662 24687 24723
+ 54 2892
+ 54 379
= 24726 0
+ 1193 5503
+ 1192 5502
= 24729 3020
+ 1201 5507
= 24731 3040
+ 1206 5510
= 24733 3060
imp 24732 24734
imp 643 24735
+ 1213 5515
= 24737 8
+ 1218 5518
= 24739 657
imp 24738 24740
imp 643 24741
all 24742
+ 1226 5524
= 24744 8
+ 1231 5527
= 24746 241
imp 24745 24747
imp 662 24748
all 24749
all 24750
spec 1256 5502 1257
spec 24751 1 24752
spec 24743 3020 24753
spec 24736 0 24754
mp 643 24755 710
+ 1267 5562
= 24757 3145
imp 3938 24758
imp 715 24759
+ 1275 5569
= 24761 555
imp 3945 24762
imp 715 24763
all 24764
+ 1284 5577
= 24766 241
imp 3953 24767
imp 733 24768
all 24769
all 24770
spec 5294 3879 5295
spec 24771 54 24772
spec 24765 3019 24773
spec 24760 8 24774
mp 715 24775 769
mp 3936 24776 4157
mp 24730 24756 24777
= 24726 1590
imp 5872 24779
imp 1588 24780
+ 54 2952
= 24782 11
imp 5878 24783
imp 1594 24784
all 24785
spec 1605 2892 1606
spec 24786 1193 24787
spec 24781 5503 24788
mp 1586 24789 1708
mp 5869 24790 6406
subst 24727 24728 3021 24778 24791
spec 221 2892 370
subst 24665 24725 3021 24792 24793
mp 24661 24724 24794
subst 24417 24419 24415 24660 24795
refl 24403
law 24797
subst 24416 24403 24415 24796 24798
+ 571 4764
+ 541 24800
+ 472 24801
+ 223 24802
+ 1037 24803
+ 51 24804
+ 24805 6783
+ 24804 6782
= 24807 24414
+ 2429 4775
+ 571 24809
+ 473 24810
+ 472 24811
+ 471 24812
+ 24813 6792
= 24814 24424
+ 51 24813
+ 24816 6801
= 24817 24428
imp 24815 24818
imp 643 24819
+ 3000 4789
+ 2429 24821
+ 474 24822
+ 473 24823
+ 513 24824
+ 24825 6812
= 24826 8
+ 51 24825
+ 24828 6815
= 24829 657
imp 24827 24830
imp 643 24831
all 24832
+ 3001 4804
+ 3000 24834
+ 475 24835
+ 474 24836
+ 541 24837
+ 24838 6826
= 24839 8
+ 51 24838
+ 24841 6829
= 24842 241
imp 24840 24843
imp 662 24844
all 24845
all 24846
+ 3041 4822
+ 3001 24848
+ 476 24849
+ 475 24850
+ 571 24851
+ 24852 104
= 24853 8
+ 51 24852
+ 24855 603
= 24856 241
imp 24854 24857
imp 662 24858
all 24859
all 24860
all 24861
spec 691 24804 704
spec 24862 6782 24863
spec 24847 1 24864
spec 24833 24414 24865
spec 24820 0 24866
mp 643 24867 710
+ 24803 6781
= 24869 24413
+ 24812 6791
= 24871 24423
+ 58 24812
+ 24873 6845
= 24874 24468
imp 24872 24875
imp 503 24876
+ 24824 6811
= 24878 8
+ 58 24824
+ 24880 6853
= 24881 555
imp 24879 24882
imp 503 24883
all 24884
+ 24837 6825
= 24886 8
+ 58 24837
+ 24888 6861
= 24889 241
imp 24887 24890
imp 560 24891
all 24892
all 24893
+ 24851 104
= 24895 8
+ 58 24851
+ 24897 603
= 24898 241
imp 24896 24899
imp 560 24900
all 24901
all 24902
all 24903
spec 619 24803 632
spec 24904 6781 24905
spec 24894 54 24906
spec 24885 24413 24907
spec 24877 8 24908
mp 503 24909 638
+ 24802 6780
= 24911 20276
+ 24811 6790
= 24913 20302
+ 51 24811
+ 24915 6877
= 24916 24497
imp 24914 24917
imp 643 24918
+ 24823 6810
= 24920 8
+ 51 24823
+ 24922 6885
= 24923 657
imp 24921 24924
imp 643 24925
all 24926
+ 24836 6824
= 24928 8
+ 51 24836
+ 24930 6893
= 24931 241
imp 24929 24932
imp 662 24933
all 24934
all 24935
+ 24850 104
= 24937 8
+ 51 24850
+ 24939 603
= 24940 241
imp 24938 24941
imp 662 24942
all 24943
all 24944
all 24945
spec 691 24802 704
spec 24946 6780 24947
spec 24936 1 24948
spec 24927 20276 24949
spec 24919 20 24950
mp 643 24951 710
+ 24801 6779
= 24953 20275
+ 24810 6789
= 24955 20301
+ 51 24810
+ 24957 6909
= 24958 20456
imp 24956 24959
imp 715 24960
+ 24822 6809
= 24962 8
+ 51 24822
+ 24964 6917
= 24965 555
imp 24963 24966
imp 715 24967
all 24968
+ 24835 6823
= 24970 8
+ 51 24835
+ 24972 6925
= 24973 241
imp 24971 24974
imp 733 24975
all 24976
all 24977
+ 24849 104
= 24979 8
+ 51 24849
+ 24981 747
= 24982 241
imp 24980 24983
imp 733 24984
all 24985
all 24986
all 24987
spec 762 24801 763
spec 24988 6779 24989
spec 24978 54 24990
spec 24969 20275 24991
spec 24961 104 24992
mp 715 24993 769
+ 24800 6778
= 24995 20274
+ 24809 6788
= 24997 20300
+ 58 24809
+ 24999 6949
= 25000 20499
imp 24998 25001
imp 503 25002
+ 24821 6808
= 25004 8
+ 58 24821
+ 25006 6957
= 25007 555
imp 25005 25008
imp 503 25009
all 25010
+ 24834 6822
= 25012 8
+ 58 24834
+ 25014 6965
= 25015 241
imp 25013 25016
imp 560 25017
all 25018
all 25019
+ 24848 104
= 25021 8
+ 58 24848
+ 25023 603
= 25024 241
imp 25022 25025
imp 560 25026
all 25027
all 25028
all 25029
spec 619 24800 632
spec 25030 6778 25031
spec 25020 54 25032
spec 25011 20274 25033
spec 25003 119 25034
mp 503 25035 638
+ 4764 6777
= 25037 20273
+ 4775 6787
= 25039 20299
+ 58 4775
+ 25041 6981
= 25042 20542
imp 25040 25043
imp 503 25044
+ 4789 6807
= 25046 8
+ 58 4789
+ 25048 6989
= 25049 555
imp 25047 25050
imp 503 25051
all 25052
+ 4804 6821
= 25054 8
+ 58 4804
+ 25056 6997
= 25057 241
imp 25055 25058
imp 560 25059
all 25060
all 25061
+ 58 4822
+ 25063 603
= 25064 241
imp 5039 25065
imp 560 25066
all 25067
all 25068
all 25069
spec 619 4764 632
spec 25070 6777 25071
spec 25062 54 25072
spec 25053 20273 25073
spec 25045 231 25074
mp 503 25075 638
+ 5058 7009
= 25077 20585
imp 21781 25078
imp 715 25079
+ 5065 7015
= 25081 555
imp 21787 25082
imp 715 25083
all 25084
+ 5073 7021
= 25086 241
imp 21795 25087
imp 733 25088
all 25089
all 25090
+ 5082 747
= 25092 241
imp 5081 25093
imp 733 25094
all 25095
all 25096
all 25097
spec 762 4763 763
spec 25098 490 25099
spec 25091 54 25100
spec 25085 4763 25101
spec 25080 230 25102
mp 715 25103 769
mp 21779 25104 21837
mp 25038 25076 25105
mp 24996 25036 25106
mp 24954 24994 25107
mp 24912 24952 25108
mp 24870 24910 25109
mp 24808 24868 25110
= 24404 24805
+ 470 24813
= 24342 25113
+ 25113 0
= 24411 25115
imp 7049 25116
imp 25114 25117
= 24366 8
+ 24366 6587
= 25120 11
imp 7053 25121
imp 25119 25122
all 25123
= 24388 8
+ 24388 20
= 25126 11
imp 211 25127
imp 25125 25128
all 25129
all 25130
spec 218 24404 370
spec 25131 6533 25132
spec 25124 24805 25133
spec 25118 6783 25134
= 24342 0
+ 54 24350
+ 54 24341
= 25138 0
+ 571 5202
+ 541 25140
+ 472 25141
+ 223 25142
+ 1037 25143
+ 51 25144
+ 1193 25145
+ 1192 25144
= 25147 24804
+ 2429 5213
+ 571 25149
+ 473 25150
+ 472 25151
+ 471 25152
+ 1201 25153
= 25154 24813
+ 51 25153
+ 1206 25156
= 25157 24816
imp 25155 25158
imp 643 25159
+ 3000 5227
+ 2429 25161
+ 474 25162
+ 473 25163
+ 513 25164
+ 1213 25165
= 25166 8
+ 51 25165
+ 1218 25168
= 25169 657
imp 25167 25170
imp 643 25171
all 25172
+ 3001 5242
+ 3000 25174
+ 475 25175
+ 474 25176
+ 541 25177
+ 1226 25178
= 25179 8
+ 51 25178
+ 1231 25181
= 25182 241
imp 25180 25183
imp 662 25184
all 25185
all 25186
spec 1256 25144 1257
spec 25187 1 25188
spec 25173 24804 25189
spec 25160 0 25190
mp 643 25191 710
+ 1191 25143
= 25193 24803
+ 1200 25152
= 25195 24812
+ 58 25152
+ 1267 25197
= 25198 24873
imp 25196 25199
imp 715 25200
+ 1212 25164
= 25202 8
+ 58 25164
+ 1275 25204
= 25205 555
imp 25203 25206
imp 715 25207
all 25208
+ 1225 25177
= 25210 8
+ 58 25177
+ 1284 25212
= 25213 241
imp 25211 25214
imp 733 25215
all 25216
all 25217
spec 5294 25143 5295
spec 25218 54 25219
spec 25209 24803 25220
spec 25201 8 25221
mp 715 25222 769
+ 483 25142
= 25224 24802
+ 519 25151
= 25226 24811
+ 51 25151
+ 1312 25228
= 25229 24915
imp 25227 25230
imp 643 25231
+ 547 25163
= 25233 8
+ 51 25163
+ 1320 25235
= 25236 657
imp 25234 25237
imp 643 25238
all 25239
+ 577 25176
= 25241 8
+ 51 25176
+ 1329 25243
= 25244 241
imp 25242 25245
imp 662 25246
all 25247
all 25248
spec 1918 25142 1919
spec 25249 1 25250
spec 25240 24802 25251
spec 25232 20 25252
mp 643 25253 710
+ 482 25141
= 25255 24801
+ 518 25150
= 25257 24810
+ 51 25150
+ 776 25259
= 25260 24957
imp 25258 25261
imp 643 25262
+ 546 25162
= 25264 8
+ 51 25162
+ 784 25266
= 25267 657
imp 25265 25268
imp 643 25269
all 25270
+ 576 25175
= 25272 8
+ 51 25175
+ 793 25274
= 25275 241
imp 25273 25276
imp 662 25277
all 25278
all 25279
spec 1385 25141 1386
spec 25280 1 25281
spec 25271 24801 25282
spec 25263 104 25283
mp 643 25284 710
+ 481 25140
= 25286 24800
+ 517 25149
= 25288 24809
+ 58 25149
+ 821 25290
= 25291 24999
imp 25289 25292
imp 715 25293
+ 545 25161
= 25295 8
+ 58 25161
+ 829 25297
= 25298 555
imp 25296 25299
imp 715 25300
all 25301
+ 575 25174
= 25303 8
+ 58 25174
+ 838 25305
= 25306 241
imp 25304 25307
imp 733 25308
all 25309
all 25310
spec 13013 25140 13014
spec 25311 54 25312
spec 25302 24800 25313
spec 25294 119 25314
mp 715 25315 769
+ 58 5213
+ 866 25317
= 25318 25041
imp 5397 25319
imp 715 25320
+ 58 5227
+ 874 25322
= 25323 555
imp 5404 25324
imp 715 25325
all 25326
+ 58 5242
+ 883 25328
= 25329 241
imp 5412 25330
imp 733 25331
all 25332
all 25333
spec 11304 5202 11305
spec 25334 54 25335
spec 25327 4764 25336
spec 25321 231 25337
mp 715 25338 769
mp 5395 25339 5480
mp 25287 25316 25340
mp 25256 25285 25341
mp 25225 25254 25342
mp 25194 25223 25343
mp 25148 25192 25344
= 24350 25145
= 24341 0
= 25138 1590
imp 25347 25348
imp 1588 25349
= 24365 0
+ 54 24365
= 25352 11
imp 25351 25353
imp 1594 25354
all 25355
spec 1605 24350 1606
spec 25356 1193 25357
spec 25350 25145 25358
mp 1586 25359 1708
+ 541 11332
+ 472 25361
+ 223 25362
+ 1037 25363
+ 51 25364
+ 25365 4312
+ 25364 4311
= 25367 25144
+ 571 11341
+ 473 25369
+ 472 25370
+ 471 25371
+ 25372 4323
= 25373 25153
+ 51 25372
+ 25375 4326
= 25376 25156
imp 25374 25377
imp 643 25378
+ 2429 11353
+ 474 25380
+ 473 25381
+ 513 25382
+ 25383 4338
= 25384 8
+ 51 25383
+ 25386 4341
= 25387 657
imp 25385 25388
imp 643 25389
all 25390
+ 3000 11366
+ 475 25392
+ 474 25393
+ 541 25394
+ 25395 4354
= 25396 8
+ 51 25395
+ 25398 4357
= 25399 241
imp 25397 25400
imp 662 25401
all 25402
all 25403
+ 3001 11380
+ 476 25405
+ 475 25406
+ 571 25407
+ 25408 104
= 25409 8
+ 51 25408
+ 25411 603
= 25412 241
imp 25410 25413
imp 662 25414
all 25415
all 25416
all 25417
spec 691 25364 704
spec 25418 4311 25419
spec 25404 1 25420
spec 25391 25144 25421
spec 25379 0 25422
mp 643 25423 710
+ 25363 4310
= 25425 25143
+ 25371 4322
= 25427 25152
+ 58 25371
+ 25429 4373
= 25430 25197
imp 25428 25431
imp 503 25432
+ 25382 4337
= 25434 8
+ 58 25382
+ 25436 4380
= 25437 555
imp 25435 25438
imp 503 25439
all 25440
+ 25394 4353
= 25442 8
+ 58 25394
+ 25444 4388
= 25445 241
imp 25443 25446
imp 560 25447
all 25448
all 25449
+ 25407 104
= 25451 8
+ 58 25407
+ 25453 603
= 25454 241
imp 25452 25455
imp 560 25456
all 25457
all 25458
all 25459
spec 619 25363 632
spec 25460 4310 25461
spec 25450 54 25462
spec 25441 25143 25463
spec 25433 8 25464
mp 503 25465 638
+ 25362 4309
= 25467 25142
+ 25370 4321
= 25469 25151
+ 51 25370
+ 25471 4404
= 25472 25228
imp 25470 25473
imp 643 25474
+ 25381 4336
= 25476 8
+ 51 25381
+ 25478 4411
= 25479 657
imp 25477 25480
imp 643 25481
all 25482
+ 25393 4352
= 25484 8
+ 51 25393
+ 25486 4419
= 25487 241
imp 25485 25488
imp 662 25489
all 25490
all 25491
+ 25406 104
= 25493 8
+ 51 25406
+ 25495 603
= 25496 241
imp 25494 25497
imp 662 25498
all 25499
all 25500
all 25501
spec 691 25362 704
spec 25502 4309 25503
spec 25492 1 25504
spec 25483 25142 25505
spec 25475 20 25506
mp 643 25507 710
+ 25361 4308
= 25509 25141
+ 25369 4320
= 25511 25150
+ 51 25369
+ 25513 4435
= 25514 25259
imp 25512 25515
imp 643 25516
+ 25380 4335
= 25518 8
+ 51 25380
+ 25520 4442
= 25521 657
imp 25519 25522
imp 643 25523
all 25524
+ 25392 4351
= 25526 8
+ 51 25392
+ 25528 4450
= 25529 241
imp 25527 25530
imp 662 25531
all 25532
all 25533
+ 25405 104
= 25535 8
+ 51 25405
+ 25537 603
= 25538 241
imp 25536 25539
imp 662 25540
all 25541
all 25542
all 25543
spec 691 25361 704
spec 25544 4308 25545
spec 25534 1 25546
spec 25525 25141 25547
spec 25517 104 25548
mp 643 25549 710
+ 11332 4307
= 25551 25140
+ 11341 4319
= 25553 25149
+ 58 11341
+ 25555 4466
= 25556 25290
imp 25554 25557
imp 503 25558
+ 11353 4334
= 25560 8
+ 58 11353
+ 25562 4473
= 25563 555
imp 25561 25564
imp 503 25565
all 25566
+ 11366 4350
= 25568 8
+ 58 11366
+ 25570 4481
= 25571 241
imp 25569 25572
imp 560 25573
all 25574
all 25575
+ 58 11380
+ 25577 603
= 25578 241
imp 11554 25579
imp 560 25580
all 25581
all 25582
all 25583
spec 619 11332 632
spec 25584 4307 25585
spec 25576 54 25586
spec 25567 25140 25587
spec 25559 119 25588
mp 503 25589 638
+ 3875 4306
= 25591 5202
+ 3886 4318
= 25593 5213
+ 11569 4497
= 25595 25317
imp 25594 25596
imp 503 25597
+ 3900 4333
= 25599 8
+ 11574 4504
= 25601 555
imp 25600 25602
imp 503 25603
all 25604
+ 3915 4349
= 25606 8
+ 11580 4512
= 25608 241
imp 25607 25609
imp 560 25610
all 25611
all 25612
spec 11594 4306 11595
spec 25613 54 25614
spec 25605 5202 25615
spec 25598 231 25616
mp 503 25617 638
+ 4094 4528
= 25619 5429
imp 22679 25620
imp 643 25621
+ 4101 4535
= 25623 657
imp 22685 25624
imp 643 25625
all 25626
+ 4109 4543
= 25628 241
imp 22692 25629
imp 662 25630
all 25631
all 25632
spec 9507 4305 9508
spec 25633 1 25634
spec 25627 5201 25635
spec 25622 230 25636
mp 643 25637 710
mp 22677 25638 22724
mp 25592 25618 25639
mp 25552 25590 25640
mp 25510 25550 25641
mp 25468 25508 25642
mp 25426 25466 25643
mp 25368 25424 25644
= 24349 25365
+ 470 25372
= 24340 25647
+ 25647 0
= 24341 25649
imp 4165 25650
imp 25648 25651
= 24364 8
= 24365 11
imp 4618 25654
imp 25653 25655
all 25656
= 24386 8
+ 24386 20
= 25659 11
imp 211 25660
imp 25658 25661
all 25662
all 25663
spec 218 24349 370
spec 25664 378 25665
spec 25657 25365 25666
spec 25652 4312 25667
= 24340 0
+ 1037 15914
+ 51 25670
+ 25671 3881
+ 25670 3880
= 25673 25364
+ 471 15922
+ 25675 3891
= 25676 25372
+ 51 25675
+ 25678 3894
= 25679 25375
imp 25677 25680
imp 643 25681
+ 513 15933
+ 25683 3905
= 25684 8
+ 51 25683
+ 25686 3908
= 25687 657
imp 25685 25688
imp 643 25689
all 25690
+ 541 15945
+ 25692 3920
= 25693 8
+ 51 25692
+ 25695 3923
= 25696 241
imp 25694 25697
imp 662 25698
all 25699
all 25700
+ 571 15958
+ 25702 104
= 25703 8
+ 51 25702
+ 25705 603
= 25706 241
imp 25704 25707
imp 662 25708
all 25709
all 25710
all 25711
spec 691 25670 704
spec 25712 3880 25713
spec 25701 1 25714
spec 25691 25364 25715
spec 25682 0 25716
mp 643 25717 710
+ 15914 3879
= 25719 25363
+ 15922 3890
= 25721 25371
+ 58 15922
+ 25723 3939
= 25724 25429
imp 25722 25725
imp 503 25726
+ 15933 3904
= 25728 8
+ 58 15933
+ 25730 3946
= 25731 555
imp 25729 25732
imp 503 25733
all 25734
+ 15945 3919
= 25736 8
+ 58 15945
+ 25738 3954
= 25739 241
imp 25737 25740
imp 560 25741
all 25742
all 25743
+ 58 15958
+ 25745 603
= 25746 241
imp 16003 25747
imp 560 25748
all 25749
all 25750
all 25751
spec 619 15914 632
spec 25752 3879 25753
spec 25744 54 25754
spec 25735 25363 25755
spec 25727 8 25756
mp 503 25757 638
+ 15913 3878
= 25759 25362
+ 15921 3889
= 25761 25370
+ 16022 3970
= 25763 25471
imp 25762 25764
imp 643 25765
+ 15932 3903
= 25767 8
+ 16029 3977
= 25769 657
imp 25768 25770
imp 643 25771
all 25772
+ 15944 3918
= 25774 8
+ 16037 3985
= 25776 241
imp 25775 25777
imp 662 25778
all 25779
all 25780
spec 16053 3878 16054
spec 25781 1 25782
spec 25773 25362 25783
spec 25766 20 25784
mp 643 25785 710
+ 15912 3877
= 25787 25361
+ 15920 3888
= 25789 25369
+ 16064 4001
= 25791 25513
imp 25790 25792
imp 643 25793
+ 15931 3902
= 25795 8
+ 16071 4008
= 25797 657
imp 25796 25798
imp 643 25799
all 25800
+ 15943 3917
= 25802 8
+ 16079 4016
= 25804 241
imp 25803 25805
imp 662 25806
all 25807
all 25808
spec 16095 3877 16096
spec 25809 1 25810
spec 25801 25361 25811
spec 25794 104 25812
mp 643 25813 710
+ 10156 3876
= 25815 11332
+ 10165 3887
= 25817 11341
+ 16102 4032
= 25819 25555
imp 25818 25820
imp 503 25821
+ 10177 3901
= 25823 8
+ 16107 4039
= 25825 555
imp 25824 25826
imp 503 25827
all 25828
+ 10190 3916
= 25830 8
+ 16113 4047
= 25832 241
imp 25831 25833
imp 560 25834
all 25835
all 25836
spec 16127 3876 16128
spec 25837 54 25838
spec 25829 11332 25839
spec 25822 119 25840
mp 503 25841 638
+ 10393 4063
= 25843 11569
imp 6313 25844
imp 503 25845
+ 10398 4070
= 25847 555
imp 6319 25848
imp 503 25849
all 25850
+ 10404 4078
= 25852 241
imp 6326 25853
imp 560 25854
all 25855
all 25856
spec 10418 3875 10419
spec 25857 54 25858
spec 25851 3875 25859
spec 25846 231 25860
mp 503 25861 638
mp 6311 25862 6387
mp 25816 25842 25863
mp 25788 25814 25864
mp 25760 25786 25865
mp 25720 25758 25866
mp 25674 25718 25867
= 24348 25671
+ 470 25675
= 24339 25870
+ 25870 0
= 24340 25872
imp 4161 25873
imp 25871 25874
= 24363 8
= 24364 11
imp 4165 25877
imp 25876 25878
all 25879
= 24385 8
+ 24385 20
= 25882 11
imp 211 25883
imp 25881 25884
all 25885
all 25886
spec 218 24348 370
spec 25887 361 25888
spec 25880 25671 25889
spec 25875 3881 25890
= 24339 0
+ 3539 15916
+ 3538 15915
= 25894 25670
+ 3545 15923
= 25896 25675
+ 3549 15926
= 25898 25678
imp 25897 25899
imp 643 25900
+ 3555 15934
= 25902 8
+ 3559 15937
= 25904 657
imp 25903 25905
imp 643 25906
all 25907
+ 3566 15946
= 25909 8
+ 3570 15949
= 25911 241
imp 25910 25912
imp 662 25913
all 25914
all 25915
spec 3588 15915 3589
spec 25916 1 25917
spec 25908 25670 25918
spec 25901 0 25919
mp 643 25920 710
+ 495 15914
= 25922 15914
+ 511 15922
= 25924 15922
+ 3599 15980
= 25926 25723
imp 25925 25927
imp 503 25928
+ 539 15933
= 25930 8
+ 3607 15987
= 25932 555
imp 25931 25933
imp 503 25934
all 25935
+ 569 15945
= 25937 8
+ 3616 15995
= 25939 241
imp 25938 25940
imp 560 25941
all 25942
all 25943
spec 3631 15914 3632
spec 25944 54 25945
spec 25936 15914 25946
spec 25929 8 25947
mp 503 25948 638
+ 494 15913
= 25950 15913
+ 510 15921
= 25952 15921
+ 718 16022
= 25954 16022
imp 25953 25955
imp 643 25956
+ 538 15932
= 25958 8
+ 726 16029
= 25960 657
imp 25959 25961
imp 643 25962
all 25963
+ 568 15944
= 25965 8
+ 736 16037
= 25967 241
imp 25966 25968
imp 662 25969
all 25970
all 25971
spec 2042 15913 2043
spec 25972 1 25973
spec 25964 15913 25974
spec 25957 20 25975
mp 643 25976 710
+ 493 15912
= 25978 15912
+ 509 15920
= 25980 15920
+ 775 16064
= 25982 16064
imp 25981 25983
imp 643 25984
+ 537 15931
= 25986 8
+ 783 16071
= 25988 657
imp 25987 25989
imp 643 25990
all 25991
+ 567 15943
= 25993 8
+ 792 16079
= 25995 241
imp 25994 25996
imp 662 25997
all 25998
all 25999
spec 809 15912 810
spec 26000 1 26001
spec 25992 15912 26002
spec 25985 104 26003
mp 643 26004 710
+ 492 10156
= 26006 10156
+ 508 10165
= 26008 10165
+ 820 16102
= 26010 16102
imp 26009 26011
imp 715 26012
+ 536 10177
= 26014 8
+ 828 16107
= 26016 555
imp 26015 26017
imp 715 26018
all 26019
+ 566 10190
= 26021 8
+ 837 16113
= 26023 241
imp 26022 26024
imp 733 26025
all 26026
all 26027
+ 847 747
= 26029 241
imp 846 26030
imp 733 26031
all 26032
all 26033
all 26034
spec 762 492 763
spec 26035 10156 26036
spec 26028 54 26037
spec 26020 10156 26038
spec 26013 119 26039
mp 715 26040 769
+ 865 10393
= 26042 10393
imp 2108 26043
imp 715 26044
+ 873 10398
= 26046 555
imp 2114 26047
imp 715 26048
all 26049
+ 882 10404
= 26051 241
imp 2121 26052
imp 733 26053
all 26054
all 26055
+ 892 747
= 26057 241
imp 891 26058
imp 733 26059
all 26060
all 26061
all 26062
spec 762 491 763
spec 26063 491 26064
spec 26056 54 26065
spec 26050 491 26066
spec 26045 231 26067
mp 715 26068 769
mp 2106 26069 2210
mp 26007 26041 26070
mp 25979 26005 26071
mp 25951 25977 26072
mp 25923 25949 26073
mp 25895 25921 26074
= 24339 3819
imp 16162 26076
imp 3817 26077
= 24363 11
imp 19895 26079
imp 210 26080
all 26081
spec 3831 15514 3832
spec 26082 3539 26083
spec 26078 15916 26084
mp 3815 26085 3869
mp 16139 26086 16329
subst 25892 25893 25671 26075 26087
mp 25869 25891 26088
mp 4160 26089 4295
subst 25669 25672 25365 25868 26090
mp 25646 25668 26091
mp 4614 26092 4753
subst 25347 25366 25145 25645 26093
mp 25346 25360 26094
subst 25139 25146 24805 25345 26095
spec 221 24350 370
subst 25136 25137 24805 26096 26097
mp 25112 25135 26098
mp 7048 26099 7556
subst 24412 24806 24415 25111 26100
subst 24412 24415 24403 24799 26101
mp 24409 24410 26102
intro 26103
mp 24362 24407 26104
+ 24352 0
= 26106 24340
imp 26107 86
all 26108
imp 26109 86
+ 24368 0
= 26111 24364
imp 26112 86
all 26113
imp 26114 86
+ 24364 8
= 24374 26116
imp 26117 86
all 26118
imp 26119 86
imp 24330 26120
imp 26115 26121
+ 24676 0
= 26123 24386
imp 26124 86
all 26125
imp 26126 86
+ 24678 0
+ 24386 8
= 26128 26129
imp 26130 86
all 26131
imp 26132 86
imp 100 26133
imp 26127 26134
all 26135
+ 15317 9760
+ 26137 0
= 26138 104
imp 26139 86
all 26140
imp 26141 86
+ 26137 20
+ 26143 0
= 26144 127
imp 26145 86
all 26146
imp 26147 86
imp 100 26148
imp 26142 26149
all 26150
all 26151
spec 136 24401 370
spec 26152 24349 26153
spec 26136 24402 26154
spec 26122 378 26155
= 15287 24339
imp 26157 86
all 26158
imp 26159 86
= 15292 24363
imp 26161 86
all 26162
imp 26163 86
+ 24363 8
= 26111 26165
imp 26166 86
all 26167
imp 26168 86
imp 11945 26169
imp 26164 26170
= 15303 24385
imp 26172 86
all 26173
imp 26174 86
+ 24385 8
= 15308 26176
imp 26177 86
all 26178
imp 26179 86
imp 100 26180
imp 26175 26181
all 26182
spec 15332 24348 15333
spec 26183 9796 26184
spec 26171 361 26185
= 15292 127
imp 26187 86
all 26188
imp 26189 86
imp 15353 26190
imp 23672 26191
spec 23690 378 23691
spec 26192 15514 26193
mp 23668 26194 23699
mp 18053 26195 18102
mp 26160 26186 26196
mp 11893 26197 11949
mp 26110 26156 26198
mp 24323 26199 370
mp 24358 26105 26200
mp 24347 24351 26201
intro 26202
mp 24324 24338 26203
mp 2890 24317 26204
intro 26205
= 6533 6533
imp 6535 26207
+ 6542 6544
= 26209 6544
imp 26210 86
all 26211
imp 26212 86
imp 26213 86
imp 11966 26214
imp 26215 86
imp 6541 26216
imp 26217 86
imp 26208 26218
imp 26219 86
spec 6618 6533 6698
mp 6573 26221 370
mp 26220 26222 370
intro 26223
intro 9698
mp 26208 370 26225
mp 11966 370 370
* 361 1
+ 26228 6533
= 26229 6533
spec 26211 1 370
* 378 1
+ 26232 6544
= 26233 0
+ 1 6533
spec 6 6533 370
+ 0 6544
= 26233 26237
mul0 361
law 26239
refl 26229
law 26241
subst 26238 26228 1 26240 26242
subst 26234 26235 6533 26236 26243
mp 26230 26231 26244
intro 26245
mp 26213 26227 26246
intro 26247
intro 26248
mp 26217 26226 26249
intro 26250
mp 26220 26224 26251
intro 26252
imp 9719 86
imp 9625 86
imp 26255 6604
spec 204 361 370
spec 26256 6533 26257
+ 12671 6544
s 26259
+ 26260 0
= 26261 26259
imp 26262 86
all 26263
imp 26264 86
+ 12639 6533
spec 164 26266 370
+ 362 9748
+ 26268 378
+ 26269 0
= 26270 26259
imp 26271 86
all 26272
imp 26273 86
= 26261 26269
imp 26275 86
all 26276
imp 26277 86
+ 12711 6587
s 26279
+ 26280 0
+ 2939 9745
+ 26282 381
= 26281 26283
imp 26284 86
all 26285
imp 26286 86
+ 26283 0
= 26288 8
imp 26289 86
all 26290
imp 26291 86
= 26281 8
imp 26293 86
all 26294
imp 26295 86
imp 26292 26296
imp 26287 26297
+ 12746 6632
s 26299
+ 26300 0
= 26301 20
imp 26302 86
all 26303
imp 26304 86
= 26301 8
imp 26306 86
all 26307
imp 26308 86
imp 100 26309
imp 26305 26310
all 26311
+ 18123 9796
+ 26313 361
s 26266
spec 117 26315 370
spec 26312 26314 26316
spec 26298 26266 26317
+ 26315 1
= 26319 26314
spec 26276 1 370
+ 26260 1
= 26322 0
= 0 26269
= 26269 0
+ 513 18205
+ 223 26326
+ 470 26327
+ 51 26328
+ 26329 3881
+ 26328 3880
= 26331 9812
+ 541 18228
+ 472 26333
+ 223 26334
+ 26335 3891
= 26336 9835
+ 51 26335
+ 26338 3894
= 26339 9839
imp 26337 26340
imp 643 26341
+ 571 18733
+ 473 26343
+ 472 26344
+ 26345 3905
= 26346 8
+ 51 26345
+ 26348 3908
= 26349 657
imp 26347 26350
imp 643 26351
all 26352
+ 2429 18746
+ 474 26354
+ 473 26355
+ 26356 3920
= 26357 8
+ 51 26356
+ 26359 3923
= 26360 241
imp 26358 26361
imp 662 26362
all 26363
all 26364
+ 3000 18761
+ 475 26366
+ 474 26367
+ 26368 104
= 26369 8
+ 51 26368
+ 26371 603
= 26372 241
imp 26370 26373
imp 662 26374
all 26375
all 26376
all 26377
spec 691 26328 704
spec 26378 3880 26379
spec 26365 1 26380
spec 26353 9812 26381
spec 26342 0 26382
mp 643 26383 710
+ 26327 3879
= 26385 9811
+ 26334 3890
= 26387 9834
+ 51 26334
+ 26389 3939
= 26390 9897
imp 26388 26391
imp 643 26392
+ 26344 3904
= 26394 8
+ 51 26344
+ 26396 3946
= 26397 657
imp 26395 26398
imp 643 26399
all 26400
+ 26355 3919
= 26402 8
+ 51 26355
+ 26404 3954
= 26405 241
imp 26403 26406
imp 662 26407
all 26408
all 26409
+ 26367 104
= 26411 8
+ 51 26367
+ 26413 603
= 26414 241
imp 26412 26415
imp 662 26416
all 26417
all 26418
all 26419
spec 691 26327 704
spec 26420 3879 26421
spec 26410 1 26422
spec 26401 9811 26423
spec 26393 8 26424
mp 643 26425 710
+ 26326 3878
= 26427 9810
+ 26333 3889
= 26429 9833
+ 51 26333
+ 26431 3970
= 26432 9940
imp 26430 26433
imp 643 26434
+ 26343 3903
= 26436 8
+ 51 26343
+ 26438 3977
= 26439 657
imp 26437 26440
imp 643 26441
all 26442
+ 26354 3918
= 26444 8
+ 51 26354
+ 26446 3985
= 26447 241
imp 26445 26448
imp 662 26449
all 26450
all 26451
+ 26366 104
= 26453 8
+ 51 26366
+ 26455 603
= 26456 241
imp 26454 26457
imp 662 26458
all 26459
all 26460
all 26461
spec 691 26326 704
spec 26462 3878 26463
spec 26452 1 26464
spec 26443 9810 26465
spec 26435 20 26466
mp 643 26467 710
+ 18205 3877
= 26469 9809
+ 18228 3888
= 26471 9832
+ 58 18228
+ 26473 4001
= 26474 9983
imp 26472 26475
imp 503 26476
+ 18733 3902
= 26478 8
+ 58 18733
+ 26480 4008
= 26481 555
imp 26479 26482
imp 503 26483
all 26484
+ 18746 3917
= 26486 8
+ 58 18746
+ 26488 4016
= 26489 241
imp 26487 26490
imp 560 26491
all 26492
all 26493
+ 58 18761
+ 26495 603
= 26496 241
imp 18889 26497
imp 560 26498
all 26499
all 26500
all 26501
spec 619 18205 632
spec 26502 3877 26503
spec 26494 54 26504
spec 26485 9809 26505
spec 26477 104 26506
mp 503 26507 638
+ 18204 3876
= 26509 9808
+ 18227 3887
= 26511 9831
+ 18418 4032
= 26513 10026
imp 26512 26514
imp 643 26515
+ 18732 3901
= 26517 8
+ 18914 4039
= 26519 657
imp 26518 26520
imp 643 26521
all 26522
+ 18745 3916
= 26524 8
+ 18922 4047
= 26526 241
imp 26525 26527
imp 662 26528
all 26529
all 26530
spec 18938 3876 18939
spec 26531 1 26532
spec 26523 9808 26533
spec 26516 119 26534
mp 643 26535 710
+ 6768 3875
= 26537 7690
+ 6794 3886
= 26539 7716
+ 18450 4063
= 26541 10069
imp 26540 26542
imp 503 26543
+ 12042 3900
= 26545 8
+ 18955 4070
= 26547 555
imp 26546 26548
imp 503 26549
all 26550
+ 12056 3915
= 26552 8
+ 18963 4078
= 26554 241
imp 26553 26555
imp 560 26556
all 26557
all 26558
spec 18979 3875 18980
spec 26559 54 26560
spec 26551 7690 26561
spec 26544 231 26562
mp 503 26563 638
+ 7011 4094
= 26565 8002
imp 4093 26566
imp 503 26567
+ 12230 4101
= 26569 555
imp 4100 26570
imp 503 26571
all 26572
+ 12236 4109
= 26574 241
imp 4108 26575
imp 560 26576
all 26577
all 26578
spec 19008 3874 19009
spec 26579 54 26580
spec 26573 3014 26581
spec 26568 230 26582
mp 503 26583 638
mp 4091 26584 4152
mp 26538 26564 26585
mp 26510 26536 26586
mp 26470 26508 26587
mp 26428 26468 26588
mp 26386 26426 26589
mp 26332 26384 26590
= 26313 26329
+ 470 26335
= 26268 26593
+ 26593 0
= 26269 26595
imp 4161 26596
imp 26594 26597
= 26282 8
= 26283 11
imp 4165 26600
imp 26599 26601
all 26602
+ 2907 9737
= 26604 8
+ 26604 20
= 26606 11
imp 211 26607
imp 26605 26608
all 26609
all 26610
spec 218 26313 370
spec 26611 361 26612
spec 26603 26329 26613
spec 26598 3881 26614
= 26268 0
+ 19508 10161
+ 19507 10160
= 26618 26328
+ 19514 10169
= 26620 26335
+ 19517 10172
= 26622 26338
imp 26621 26623
imp 643 26624
+ 19524 10181
= 26626 8
+ 19527 10184
= 26628 657
imp 26627 26629
imp 643 26630
all 26631
+ 19535 10194
= 26633 8
+ 19538 10197
= 26635 241
imp 26634 26636
imp 662 26637
all 26638
all 26639
+ 504 18759
+ 477 26641
+ 476 26642
+ 475 26643
+ 474 26644
+ 26645 104
= 26646 8
+ 51 26645
+ 26648 603
= 26649 241
imp 26647 26650
imp 662 26651
all 26652
all 26653
all 26654
spec 691 19507 704
spec 26655 10160 26656
spec 26640 1 26657
spec 26632 26328 26658
spec 26625 0 26659
mp 643 26660 710
+ 19506 10159
= 26662 26327
+ 19513 10168
= 26664 26334
+ 19554 10229
= 26666 26389
imp 26665 26667
imp 643 26668
+ 19523 10180
= 26670 8
+ 19561 10236
= 26672 657
imp 26671 26673
imp 643 26674
all 26675
+ 19534 10193
= 26677 8
+ 19569 10244
= 26679 241
imp 26678 26680
imp 662 26681
all 26682
all 26683
+ 26644 104
= 26685 8
+ 51 26644
+ 26687 603
= 26688 241
imp 26686 26689
imp 662 26690
all 26691
all 26692
all 26693
spec 691 19506 704
spec 26694 10159 26695
spec 26684 1 26696
spec 26676 26327 26697
spec 26669 8 26698
mp 643 26699 710
+ 19505 10158
= 26701 26326
+ 19512 10167
= 26703 26333
+ 19585 10271
= 26705 26431
imp 26704 26706
imp 643 26707
+ 19522 10179
= 26709 8
+ 19592 10278
= 26711 657
imp 26710 26712
imp 643 26713
all 26714
+ 19533 10192
= 26716 8
+ 19600 10286
= 26718 241
imp 26717 26719
imp 662 26720
all 26721
all 26722
+ 26643 104
= 26724 8
+ 51 26643
+ 26726 603
= 26727 241
imp 26725 26728
imp 662 26729
all 26730
all 26731
all 26732
spec 691 19505 704
spec 26733 10158 26734
spec 26723 1 26735
spec 26715 26326 26736
spec 26708 20 26737
mp 643 26738 710
+ 6770 10157
= 26740 18205
+ 6796 10166
= 26742 18228
+ 19616 10313
= 26744 26473
imp 26743 26745
imp 715 26746
+ 12044 10178
= 26748 8
+ 19623 10320
= 26750 555
imp 26749 26751
imp 715 26752
all 26753
+ 12058 10191
= 26755 8
+ 19631 10328
= 26757 241
imp 26756 26758
imp 733 26759
all 26760
all 26761
+ 26642 104
= 26763 8
+ 51 26642
+ 26765 747
= 26766 241
imp 26764 26767
imp 733 26768
all 26769
all 26770
all 26771
spec 762 6770 763
spec 26772 10157 26773
spec 26762 54 26774
spec 26754 18205 26775
spec 26747 104 26776
mp 715 26777 769
+ 6769 10156
= 26779 18204
+ 6795 10165
= 26781 18227
+ 6951 10355
= 26783 18418
imp 26782 26784
imp 643 26785
+ 12043 10177
= 26787 8
+ 12176 10362
= 26789 657
imp 26788 26790
imp 643 26791
all 26792
+ 12057 10190
= 26794 8
+ 12184 10370
= 26796 241
imp 26795 26797
imp 662 26798
all 26799
all 26800
+ 26641 104
= 26802 8
+ 51 26641
+ 26804 603
= 26805 241
imp 26803 26806
imp 662 26807
all 26808
all 26809
all 26810
spec 691 6769 704
spec 26811 10156 26812
spec 26801 1 26813
spec 26793 18204 26814
spec 26786 119 26815
mp 643 26816 710
+ 6983 10393
= 26818 18450
imp 18948 26819
imp 715 26820
+ 12206 10398
= 26822 555
imp 18954 26823
imp 715 26824
all 26825
+ 12214 10404
= 26827 241
imp 18962 26828
imp 733 26829
all 26830
all 26831
+ 51 18759
+ 26833 747
= 26834 241
imp 18971 26835
imp 733 26836
all 26837
all 26838
all 26839
spec 762 6768 763
spec 26840 491 26841
spec 26832 54 26842
spec 26826 6768 26843
spec 26821 231 26844
mp 715 26845 769
mp 18946 26846 19015
mp 26780 26817 26847
mp 26741 26778 26848
mp 26702 26739 26849
mp 26663 26700 26850
mp 26619 26661 26851
+ 470 19514
= 362 26853
+ 26853 0
= 26268 26855
imp 10454 26856
imp 26854 26857
= 2939 8
= 26282 11
imp 21234 26860
imp 26859 26861
all 26862
= 2907 8
+ 2907 20
= 26865 11
imp 211 26866
imp 26864 26867
all 26868
all 26869
spec 218 18123 370
spec 26870 9796 26871
spec 26863 19508 26872
spec 26858 10161 26873
mp 19726 26874 19862
mp 10431 26875 10807
subst 26616 26617 26329 26852 26876
mp 26592 26615 26877
mp 4160 26878 4295
subst 26325 26330 9813 26591 26879
refl 26314
law 26881
subst 26324 26314 9813 26880 26882
= 26315 9813
= 26260 11076
= 26322 11078
imp 2235 26886
imp 26885 26887
= 26280 8
+ 26280 1
= 26890 11
imp 2235 26891
imp 26889 26892
all 26893
= 26300 8
+ 26300 20
= 26896 11
imp 211 26897
imp 26895 26898
all 26899
all 26900
spec 218 26315 370
spec 26901 1 26902
spec 26894 9813 26903
spec 26888 1943 26904
= 26260 0
+ 54 26266
+ 54 26259
= 26908 0
= 26266 11108
= 26259 0
= 26908 1590
imp 26911 26912
imp 1588 26913
= 26279 0
+ 54 26279
= 26916 11
imp 26915 26917
imp 1594 26918
all 26919
spec 1605 26266 1606
spec 26920 1193 26921
spec 26914 11108 26922
mp 1586 26923 1708
= 12639 11337
= 12671 11608
= 26259 11610
imp 7049 26927
imp 26926 26928
= 26279 11
imp 7053 26930
imp 14156 26931
all 26932
= 12746 8
= 15379 11
imp 211 26935
imp 26934 26936
all 26937
all 26938
spec 218 12639 370
spec 26939 6533 26940
spec 26933 11337 26941
spec 26929 6783 26942
+ 10458 3881
+ 10457 3880
= 26945 11336
+ 10464 3891
= 26947 11345
+ 10467 3894
= 26949 11348
imp 26948 26950
imp 643 26951
+ 10474 3905
= 26953 8
+ 10477 3908
= 26955 657
imp 26954 26956
imp 643 26957
all 26958
+ 10485 3920
= 26960 8
+ 10488 3923
= 26962 241
imp 26961 26963
imp 662 26964
all 26965
all 26966
spec 10507 3880 10508
spec 26967 1 26968
spec 26959 11336 26969
spec 26952 0 26970
mp 643 26971 710
+ 10456 3879
= 26973 11335
+ 10463 3890
= 26975 11344
+ 10518 3939
= 26977 11405
imp 26976 26978
imp 643 26979
+ 10473 3904
= 26981 8
+ 10525 3946
= 26983 657
imp 26982 26984
imp 643 26985
all 26986
+ 10484 3919
= 26988 8
+ 10533 3954
= 26990 241
imp 26989 26991
imp 662 26992
all 26993
all 26994
spec 10549 3879 10550
spec 26995 1 26996
spec 26987 11335 26997
spec 26980 8 26998
mp 643 26999 710
+ 10455 3878
= 27001 11334
+ 10462 3889
= 27003 11343
+ 10560 3970
= 27005 11447
imp 27004 27006
imp 643 27007
+ 10472 3903
= 27009 8
+ 10567 3977
= 27011 657
imp 27010 27012
imp 643 27013
all 27014
+ 10483 3918
= 27016 8
+ 10575 3985
= 27018 241
imp 27017 27019
imp 662 27020
all 27021
all 27022
spec 10591 3878 10592
spec 27023 1 27024
spec 27015 11334 27025
spec 27008 20 27026
mp 643 27027 710
+ 10157 3877
= 27029 11333
+ 10166 3888
= 27031 11342
+ 10602 4001
= 27033 11489
imp 27032 27034
imp 643 27035
+ 10178 3902
= 27037 8
+ 10609 4008
= 27039 657
imp 27038 27040
imp 643 27041
all 27042
+ 10191 3917
= 27044 8
+ 10617 4016
= 27046 241
imp 27045 27047
imp 662 27048
all 27049
all 27050
spec 16277 3877 16278
spec 27051 1 27052
spec 27043 11333 27053
spec 27036 104 27054
mp 643 27055 710
+ 10355 4032
= 27057 11531
imp 25818 27058
imp 643 27059
+ 10362 4039
= 27061 657
imp 25824 27062
imp 643 27063
all 27064
+ 10370 4047
= 27066 241
imp 25831 27067
imp 662 27068
all 27069
all 27070
spec 10386 3876 10387
spec 27071 1 27072
spec 27065 11332 27073
spec 27060 119 27074
mp 643 27075 710
mp 25816 27076 25863
mp 27030 27056 27077
mp 27002 27028 27078
mp 26974 27000 27079
mp 26946 26972 27080
= 12671 10695
imp 4161 27082
imp 10694 27083
= 12711 11
imp 4165 27085
imp 10699 27086
all 27087
spec 10710 361 10711
spec 27088 10458 27089
spec 27084 3881 27090
mp 10692 27091 10804
mp 4160 27092 4295
subst 13030 26944 11337 27081 27093
mp 26925 26943 27094
mp 7048 27095 7556
subst 26911 11338 11108 11606 27096
mp 26910 26924 27097
subst 26909 11109 9813 11316 27098
spec 221 26266 370
subst 26906 26907 9813 27099 27100
mp 26884 26905 27101
mp 2217 27102 2290
subst 26323 10817 9813 11074 27103
subst 26323 9813 26314 26883 27104
mp 26320 26321 27105
intro 27106
mp 26278 26318 27107
+ 26268 0
= 27109 12671
imp 27110 86
all 27111
imp 27112 86
+ 26282 0
= 27114 12711
imp 27115 86
all 27116
imp 27117 86
= 26288 24269
imp 27119 86
all 27120
imp 27121 86
imp 9625 27122
imp 27118 27123
+ 26604 0
= 27125 12746
imp 27126 86
all 27127
imp 27128 86
+ 26606 0
+ 12746 8
= 27130 27131
imp 27132 86
all 27133
imp 27134 86
imp 100 27135
imp 27129 27136
all 27137
+ 2914 9760
+ 27139 0
= 27140 104
imp 27141 86
all 27142
imp 27143 86
+ 27139 20
+ 27145 0
= 27146 127
imp 27147 86
all 27148
imp 27149 86
imp 100 27150
imp 27144 27151
all 27152
all 27153
spec 136 26313 370
spec 27154 12639 27155
spec 27138 361 27156
spec 27124 6533 27157
= 6472 361
imp 27159 86
all 27160
imp 27161 86
= 27114 19394
imp 27163 86
all 27164
imp 27165 86
imp 11945 27166
imp 27162 27167
= 2908 378
imp 27169 86
all 27170
imp 27171 86
+ 26865 0
= 27173 19406
imp 27174 86
all 27175
imp 27176 86
imp 100 27177
imp 27172 27178
all 27179
= 2915 104
imp 27181 86
all 27182
imp 27183 86
+ 2914 20
+ 27185 0
= 27186 127
imp 27187 86
all 27188
imp 27189 86
imp 100 27190
imp 27184 27191
all 27192
all 27193
spec 136 18123 370
spec 27194 231 27195
spec 27180 9796 27196
spec 27168 361 27197
mp 367 27198 370
mp 11893 27199 11949
mp 27113 27158 27200
mp 9719 27201 370
mp 26274 27108 27202
mp 26265 26267 27203
intro 27204
mp 26254 26258 27205
mp 11966 26253 27206
mp 6556 26206 27207
intro 27208
= 12634 12634
imp 6574 27210
+ 6585 12639
= 27212 12639
imp 27213 86
all 27214
imp 27215 86
imp 27216 86
imp 17468 27217
imp 27218 86
imp 6580 27219
imp 27220 86
imp 27211 27221
imp 27222 86
spec 12697 12634 12777
mp 12663 27224 370
mp 27223 27225 370
intro 27226
intro 15423
mp 27211 370 27228
mp 17468 370 370
+ 26232 12634
= 27231 12634
spec 27214 1 370
* 381 1
+ 27234 12639
= 27235 0
+ 1 12634
spec 6 12634 370
+ 0 12639
= 27235 27239
mul0 378
law 27241
refl 27231
law 27243
subst 27240 26232 1 27242 27244
subst 27236 27237 12634 27238 27245
mp 27232 27233 27246
intro 27247
mp 27216 27230 27248
intro 27249
intro 27250
mp 27220 27229 27251
intro 27252
mp 27223 27227 27253
intro 27254
imp 15444 86
imp 15353 86
imp 27257 6649
spec 204 378 370
spec 27258 12634 27259
+ 6632 12639
s 27261
+ 27262 0
= 27263 27261
imp 27264 86
all 27265
imp 27266 86
+ 6587 12634
spec 164 27268 370
+ 362 232
+ 27270 381
+ 27271 0
= 27272 27261
imp 27273 86
all 27274
imp 27275 86
= 27263 27271
imp 27277 86
all 27278
imp 27279 86
+ 6667 12671
s 27281
+ 27282 0
+ 2939 15481
+ 27284 531
= 27283 27285
imp 27286 86
all 27287
imp 27288 86
+ 27285 0
= 27290 8
imp 27291 86
all 27292
imp 27293 86
= 27283 8
imp 27295 86
all 27296
imp 27297 86
imp 27294 27298
imp 27289 27299
+ 378 561
+ 27301 12711
s 27302
+ 27303 0
= 27304 20
imp 27305 86
all 27306
imp 27307 86
= 27304 8
imp 27309 86
all 27310
imp 27311 86
imp 100 27312
imp 27308 27313
all 27314
+ 18123 15514
+ 27316 378
s 27268
spec 117 27318 370
spec 27315 27317 27319
spec 27300 27268 27320
+ 27318 1
= 27322 27317
spec 27278 1 370
+ 27262 1
= 27325 0
= 0 27271
= 27271 0
+ 541 18204
+ 472 27329
+ 223 27330
+ 470 27331
+ 51 27332
+ 27333 4312
+ 27332 4311
= 27335 15530
+ 571 18227
+ 473 27337
+ 472 27338
+ 223 27339
+ 27340 4323
= 27341 15551
+ 51 27340
+ 27343 4326
= 27344 15555
imp 27342 27345
imp 643 27346
+ 2429 18732
+ 474 27348
+ 473 27349
+ 472 27350
+ 27351 4338
= 27352 8
+ 51 27351
+ 27354 4341
= 27355 657
imp 27353 27356
imp 643 27357
all 27358
+ 3000 18745
+ 475 27360
+ 474 27361
+ 473 27362
+ 27363 4354
= 27364 8
+ 51 27363
+ 27366 4357
= 27367 241
imp 27365 27368
imp 662 27369
all 27370
all 27371
+ 3001 18760
+ 476 27373
+ 475 27374
+ 474 27375
+ 27376 104
= 27377 8
+ 51 27376
+ 27379 603
= 27380 241
imp 27378 27381
imp 662 27382
all 27383
all 27384
all 27385
spec 691 27332 704
spec 27386 4311 27387
spec 27372 1 27388
spec 27359 15530 27389
spec 27347 0 27390
mp 643 27391 710
+ 27331 4310
= 27393 15529
+ 27339 4322
= 27395 15550
+ 51 27339
+ 27397 4373
= 27398 15610
imp 27396 27399
imp 643 27400
+ 27350 4337
= 27402 8
+ 51 27350
+ 27404 4380
= 27405 657
imp 27403 27406
imp 643 27407
all 27408
+ 27362 4353
= 27410 8
+ 51 27362
+ 27412 4388
= 27413 241
imp 27411 27414
imp 662 27415
all 27416
all 27417
+ 27375 104
= 27419 8
+ 51 27375
+ 27421 603
= 27422 241
imp 27420 27423
imp 662 27424
all 27425
all 27426
all 27427
spec 691 27331 704
spec 27428 4310 27429
spec 27418 1 27430
spec 27409 15529 27431
spec 27401 8 27432
mp 643 27433 710
+ 27330 4309
= 27435 15528
+ 27338 4321
= 27437 15549
+ 51 27338
+ 27439 4404
= 27440 15653
imp 27438 27441
imp 643 27442
+ 27349 4336
= 27444 8
+ 51 27349
+ 27446 4411
= 27447 657
imp 27445 27448
imp 643 27449
all 27450
+ 27361 4352
= 27452 8
+ 51 27361
+ 27454 4419
= 27455 241
imp 27453 27456
imp 662 27457
all 27458
all 27459
+ 27374 104
= 27461 8
+ 51 27374
+ 27463 603
= 27464 241
imp 27462 27465
imp 662 27466
all 27467
all 27468
all 27469
spec 691 27330 704
spec 27470 4309 27471
spec 27460 1 27472
spec 27451 15528 27473
spec 27443 20 27474
mp 643 27475 710
+ 27329 4308
= 27477 15527
+ 27337 4320
= 27479 15548
+ 51 27337
+ 27481 4435
= 27482 15696
imp 27480 27483
imp 643 27484
+ 27348 4335
= 27486 8
+ 51 27348
+ 27488 4442
= 27489 657
imp 27487 27490
imp 643 27491
all 27492
+ 27360 4351
= 27494 8
+ 51 27360
+ 27496 4450
= 27497 241
imp 27495 27498
imp 662 27499
all 27500
all 27501
+ 27373 104
= 27503 8
+ 51 27373
+ 27505 603
= 27506 241
imp 27504 27507
imp 662 27508
all 27509
all 27510
all 27511
spec 691 27329 704
spec 27512 4308 27513
spec 27502 1 27514
spec 27493 15527 27515
spec 27485 104 27516
mp 643 27517 710
+ 18204 4307
= 27519 15526
+ 18227 4319
= 27521 15547
+ 58 18227
+ 27523 4466
= 27524 15739
imp 27522 27525
imp 503 27526
+ 18732 4334
= 27528 8
+ 58 18732
+ 27530 4473
= 27531 555
imp 27529 27532
imp 503 27533
all 27534
+ 18745 4350
= 27536 8
+ 58 18745
+ 27538 4481
= 27539 241
imp 27537 27540
imp 560 27541
all 27542
all 27543
+ 58 18760
+ 27545 603
= 27546 241
imp 18930 27547
imp 560 27548
all 27549
all 27550
all 27551
spec 619 18204 632
spec 27552 4307 27553
spec 27544 54 27554
spec 27535 15526 27555
spec 27527 119 27556
mp 503 27557 638
+ 6768 4306
= 27559 13458
+ 6794 4318
= 27561 13484
+ 18450 4497
= 27563 15779
imp 27562 27564
imp 503 27565
+ 12042 4333
= 27567 8
+ 18955 4504
= 27569 555
imp 27568 27570
imp 503 27571
all 27572
+ 12056 4349
= 27574 8
+ 18963 4512
= 27576 241
imp 27575 27577
imp 560 27578
all 27579
all 27580
spec 18979 4306 18980
spec 27581 54 27582
spec 27573 13458 27583
spec 27566 231 27584
mp 503 27585 638
+ 7011 4528
= 27587 13769
imp 4527 27588
imp 503 27589
+ 12230 4535
= 27591 555
imp 4534 27592
imp 503 27593
all 27594
+ 12236 4543
= 27596 241
imp 4542 27597
imp 560 27598
all 27599
all 27600
spec 19008 4305 19009
spec 27601 54 27602
spec 27595 3023 27603
spec 27590 230 27604
mp 503 27605 638
mp 4525 27606 4606
mp 27560 27586 27607
mp 27520 27558 27608
mp 27478 27518 27609
mp 27436 27476 27610
mp 27394 27434 27611
mp 27336 27392 27612
= 27316 27333
+ 470 27340
= 27270 27615
+ 27615 0
= 27271 27617
imp 4165 27618
imp 27616 27619
= 27284 8
= 27285 11
imp 4618 27622
imp 27621 27623
all 27624
+ 2907 15898
= 27626 8
+ 27626 20
= 27628 11
imp 211 27629
imp 27627 27630
all 27631
all 27632
spec 218 27316 370
spec 27633 378 27634
spec 27625 27333 27635
spec 27620 4312 27636
= 27270 0
+ 19508 15916
+ 19507 15915
= 27640 27332
+ 19514 15923
= 27642 27340
+ 19517 15926
= 27644 27343
imp 27643 27645
imp 643 27646
+ 19524 15934
= 27648 8
+ 19527 15937
= 27650 657
imp 27649 27651
imp 643 27652
all 27653
+ 19535 15946
= 27655 8
+ 19538 15949
= 27657 241
imp 27656 27658
imp 662 27659
all 27660
all 27661
spec 26655 15915 26656
spec 27662 1 27663
spec 27654 27332 27664
spec 27647 0 27665
mp 643 27666 710
+ 19506 15914
= 27668 27331
+ 19513 15922
= 27670 27339
+ 19554 15980
= 27672 27397
imp 27671 27673
imp 643 27674
+ 19523 15933
= 27676 8
+ 19561 15987
= 27678 657
imp 27677 27679
imp 643 27680
all 27681
+ 19534 15945
= 27683 8
+ 19569 15995
= 27685 241
imp 27684 27686
imp 662 27687
all 27688
all 27689
spec 26694 15914 26695
spec 27690 1 27691
spec 27682 27331 27692
spec 27675 8 27693
mp 643 27694 710
+ 19505 15913
= 27696 27330
+ 19512 15921
= 27698 27338
+ 19585 16022
= 27700 27439
imp 27699 27701
imp 643 27702
+ 19522 15932
= 27704 8
+ 19592 16029
= 27706 657
imp 27705 27707
imp 643 27708
all 27709
+ 19533 15944
= 27711 8
+ 19600 16037
= 27713 241
imp 27712 27714
imp 662 27715
all 27716
all 27717
spec 26733 15913 26734
spec 27718 1 27719
spec 27710 27330 27720
spec 27703 20 27721
mp 643 27722 710
+ 6770 15912
= 27724 27329
+ 6796 15920
= 27726 27337
+ 19616 16064
= 27728 27481
imp 27727 27729
imp 643 27730
+ 12044 15931
= 27732 8
+ 19623 16071
= 27734 657
imp 27733 27735
imp 643 27736
all 27737
+ 12058 15943
= 27739 8
+ 19631 16079
= 27741 241
imp 27740 27742
imp 662 27743
all 27744
all 27745
+ 26765 603
= 27747 241
imp 26764 27748
imp 662 27749
all 27750
all 27751
all 27752
spec 691 6770 704
spec 27753 15912 27754
spec 27746 1 27755
spec 27738 27329 27756
spec 27731 104 27757
mp 643 27758 710
+ 6951 16102
= 27760 27523
imp 26782 27761
imp 715 27762
+ 12176 16107
= 27764 555
imp 26788 27765
imp 715 27766
all 27767
+ 12184 16113
= 27769 241
imp 26795 27770
imp 733 27771
all 27772
all 27773
+ 26804 747
= 27775 241
imp 26803 27776
imp 733 27777
all 27778
all 27779
all 27780
spec 762 6769 763
spec 27781 10156 27782
spec 27774 54 27783
spec 27768 18204 27784
spec 27763 119 27785
mp 715 27786 769
mp 26780 27787 26847
mp 27725 27759 27788
mp 27697 27723 27789
mp 27669 27695 27790
mp 27641 27667 27791
= 27270 26855
imp 16162 27793
imp 26854 27794
= 27284 11
imp 19895 27796
imp 26859 27797
all 27798
spec 26870 15514 26871
spec 27799 19508 27800
spec 27795 15916 27801
mp 19726 27802 19862
mp 16139 27803 16329
subst 27638 27639 27333 27792 27804
mp 27614 27637 27805
mp 4614 27806 4753
subst 27328 27334 15531 27613 27807
refl 27317
law 27809
subst 27327 27317 15531 27808 27810
= 27318 15531
= 27262 16598
= 27325 16600
imp 2235 27814
imp 27813 27815
= 27282 8
+ 27282 1
= 27818 11
imp 2235 27819
imp 27817 27820
all 27821
= 27303 8
+ 27303 20
= 27824 11
imp 211 27825
imp 27823 27826
all 27827
all 27828
spec 218 27318 370
spec 27829 1 27830
spec 27822 15531 27831
spec 27816 1943 27832
= 27262 0
+ 54 27268
+ 54 27261
= 27836 0
= 27268 16630
= 27261 0
= 27836 1590
imp 27839 27840
imp 1588 27841
= 27281 0
+ 54 27281
= 27844 11
imp 27843 27845
imp 1594 27846
all 27847
spec 1605 27268 1606
spec 27848 1193 27849
spec 27842 16630 27850
mp 1586 27851 1708
= 6587 16851
= 6632 17122
= 27261 17124
imp 13026 27855
imp 27854 27856
= 6667 8
= 27281 11
imp 13030 27859
imp 27858 27860
all 27861
= 27301 8
+ 27301 20
= 27864 11
imp 211 27865
imp 27863 27866
all 27867
all 27868
spec 218 6587 370
spec 27869 12634 27870
spec 27862 16851 27871
spec 27857 12842 27872
= 6632 0
+ 10458 4312
+ 10457 4311
= 27876 16850
+ 10464 4323
= 27878 16859
+ 10467 4326
= 27880 16862
imp 27879 27881
imp 643 27882
+ 10474 4338
= 27884 8
+ 10477 4341
= 27886 657
imp 27885 27887
imp 643 27888
all 27889
+ 10485 4354
= 27891 8
+ 10488 4357
= 27893 241
imp 27892 27894
imp 662 27895
all 27896
all 27897
spec 10507 4311 10508
spec 27898 1 27899
spec 27890 16850 27900
spec 27883 0 27901
mp 643 27902 710
+ 10456 4310
= 27904 16849
+ 10463 4322
= 27906 16858
+ 10518 4373
= 27908 16919
imp 27907 27909
imp 643 27910
+ 10473 4337
= 27912 8
+ 10525 4380
= 27914 657
imp 27913 27915
imp 643 27916
all 27917
+ 10484 4353
= 27919 8
+ 10533 4388
= 27921 241
imp 27920 27922
imp 662 27923
all 27924
all 27925
spec 10549 4310 10550
spec 27926 1 27927
spec 27918 16849 27928
spec 27911 8 27929
mp 643 27930 710
+ 10455 4309
= 27932 16848
+ 10462 4321
= 27934 16857
+ 10560 4404
= 27936 16961
imp 27935 27937
imp 643 27938
+ 10472 4336
= 27940 8
+ 10567 4411
= 27942 657
imp 27941 27943
imp 643 27944
all 27945
+ 10483 4352
= 27947 8
+ 10575 4419
= 27949 241
imp 27948 27950
imp 662 27951
all 27952
all 27953
spec 10591 4309 10592
spec 27954 1 27955
spec 27946 16848 27956
spec 27939 20 27957
mp 643 27958 710
+ 10157 4308
= 27960 16847
+ 10166 4320
= 27962 16856
+ 10602 4435
= 27964 17003
imp 27963 27965
imp 643 27966
+ 10178 4335
= 27968 8
+ 10609 4442
= 27970 657
imp 27969 27971
imp 643 27972
all 27973
+ 10191 4351
= 27975 8
+ 10617 4450
= 27977 241
imp 27976 27978
imp 662 27979
all 27980
all 27981
spec 16277 4308 16278
spec 27982 1 27983
spec 27974 16847 27984
spec 27967 104 27985
mp 643 27986 710
+ 10156 4307
= 27988 16846
+ 10165 4319
= 27990 16855
+ 10355 4466
= 27992 17045
imp 27991 27993
imp 643 27994
+ 10177 4334
= 27996 8
+ 10362 4473
= 27998 657
imp 27997 27999
imp 643 28000
all 28001
+ 10190 4350
= 28003 8
+ 10370 4481
= 28005 241
imp 28004 28006
imp 662 28007
all 28008
all 28009
spec 10386 4307 10387
spec 28010 1 28011
spec 28002 16846 28012
spec 27995 119 28013
mp 643 28014 710
+ 10393 4497
= 28016 17083
imp 6039 28017
imp 503 28018
+ 10398 4504
= 28020 555
imp 6045 28021
imp 503 28022
all 28023
+ 10404 4512
= 28025 241
imp 6052 28026
imp 560 28027
all 28028
all 28029
spec 10418 4306 10419
spec 28030 54 28031
spec 28024 4306 28032
spec 28019 231 28033
mp 503 28034 638
mp 6037 28035 6148
mp 27989 28015 28036
mp 27961 27987 28037
mp 27933 27959 28038
mp 27905 27931 28039
mp 27877 27903 28040
= 6632 10695
imp 4165 28042
imp 10694 28043
= 6667 11
imp 4618 28045
imp 10699 28046
all 28047
spec 10710 378 10711
spec 28048 10458 28049
spec 28044 4312 28050
mp 10692 28051 10804
mp 4614 28052 4753
subst 27874 27875 16851 28041 28053
mp 27853 27873 28054
mp 13025 28055 13366
subst 27839 16852 16630 17120 28056
mp 27838 27852 28057
subst 27837 16631 15531 16830 28058
spec 221 27268 370
subst 27834 27835 15531 28059 28060
mp 27812 27833 28061
mp 2217 28062 2290
subst 27326 16339 15531 16596 28063
subst 27326 15531 27317 27811 28064
mp 27323 27324 28065
intro 28066
mp 27280 27321 28067
+ 27270 0
= 28069 6632
imp 28070 86
all 28071
imp 28072 86
+ 27284 0
= 28074 6667
imp 28075 86
all 28076
imp 28077 86
+ 6667 8
= 27290 28079
imp 28080 86
all 28081
imp 28082 86
imp 15353 28083
imp 28078 28084
+ 27626 0
= 28086 27301
imp 28087 86
all 28088
imp 28089 86
+ 27628 0
+ 27301 8
= 28091 28092
imp 28093 86
all 28094
imp 28095 86
imp 100 28096
imp 28090 28097
all 28098
+ 2914 17378
+ 28100 0
= 28101 104
imp 28102 86
all 28103
imp 28104 86
+ 28100 20
+ 28106 0
= 28107 127
imp 28108 86
all 28109
imp 28110 86
imp 100 28111
imp 28105 28112
all 28113
all 28114
spec 136 27316 370
spec 28115 6587 28116
spec 28099 378 28117
spec 28085 12634 28118
= 28074 19394
imp 28120 86
all 28121
imp 28122 86
imp 17451 28123
imp 27162 28124
spec 27180 15514 27196
spec 28125 378 28126
mp 367 28127 370
mp 17403 28128 17455
mp 28073 28119 28129
mp 15444 28130 370
mp 27276 28068 28131
mp 27267 27269 28132
intro 28133
mp 27256 27260 28134
mp 17468 27255 28135
mp 12651 27209 28136
mp 369 370 28137
intro 28138
mp 368 20179 28139
intro 28140
dne 28141
intro 28142
intro 28143
intro 28144
intro 28145
intro 28146
intro 28147
intro 28148
intro 28149
intro 28150
gen 28151
gen 28152
gen 28153
gen 28154
gen 28155
gen 28156
gen 28157
gen 28158
gen 28159
intro 28160
imp 313 86
= 281 119
imp 28163 86
all 28164
imp 28165 86
imp 28166 327
imp 28167 86
= 152 119
imp 28169 86
all 28170
imp 28171 86
* 119 0
+ 28173 20
= 28174 231
imp 28175 86
all 28176
imp 28177 86
imp 28178 86
imp 28172 28179
imp 28180 86
= 104 20
imp 285 28176
imp 28183 86
imp 28182 86
imp 96 28185
= 259 231
imp 28187 86
all 28188
imp 28189 86
+ 296 104
= 28191 231
imp 28192 86
imp 28190 28193
imp 28194 86
+ 260 0
= 28196 230
imp 28197 86
all 28198
imp 28199 86
* 231 20
+ 28201 119
= 28202 230
imp 28203 86
imp 28200 28204
imp 28205 86
= 10 230
imp 28207 86
all 28208
imp 28209 86
* 231 8
+ 28211 0
= 28212 230
imp 28213 86
imp 28210 28214
imp 28215 86
imp 1595 86
imp 40 28217
imp 28218 86
imp 28216 28219
imp 28206 28220
* 230 104
+ 28222 231
= 28223 361
imp 28224 86
imp 18128 28225
imp 28226 86
= 10 361
imp 28228 86
all 28229
imp 28230 86
* 230 8
+ 28232 0
= 28233 361
imp 28234 86
imp 28231 28235
imp 28236 86
imp 10700 86
imp 210 28238
imp 28239 86
imp 28237 28240
imp 28227 28241
all 28242
= 281 378
imp 28244 86
all 28245
imp 28246 86
* 361 119
+ 28248 20
= 28249 378
imp 28250 86
imp 28247 28251
imp 28252 86
* 361 8
+ 28254 0
= 28255 378
imp 28256 86
imp 6561 28257
imp 28258 86
imp 2526 302
imp 28260 86
imp 28259 28261
imp 28253 28262
all 28263
all 28264
= 281 381
imp 28266 86
all 28267
imp 28268 86
* 378 104
+ 28270 20
= 28271 381
imp 28272 86
imp 28269 28273
imp 28274 86
* 378 8
+ 28276 0
= 28277 381
imp 28278 86
imp 6604 28279
imp 28280 86
imp 28281 304
imp 28275 28282
all 28283
all 28284
all 28285
= 287 531
imp 28287 86
imp 285 28288
imp 28289 86
= 297 531
imp 28291 86
imp 295 28292
imp 28293 86
imp 28294 304
imp 28290 28295
all 28296
all 28297
all 28298
all 28299
spec 311 231 370
spec 28300 119 28301
spec 28286 8 28302
spec 28265 104 28303
spec 28243 0 28304
spec 28221 20 28305
mp 28195 28306 370
mp 28184 28307 370
mp 28182 370 370
intro 28309
intro 28310
mp 28186 28308 28311
intro 28312
dne 28313
intro 28314
mp 285 370 370
mp 28175 28316 370
intro 28317
mp 28184 28315 28318
mp 28182 370 28319
intro 28320
gen 28321
mp 28177 370 28322
intro 28323
dne 28324
intro 28325
mp 28178 370 370
intro 28327
intro 28328
mp 28180 370 28329
intro 28330
dne 28331
mp 28178 28326 28332
intro 28333
mp 28172 370 370
intro 28335
intro 28336
mp 28180 370 28337
intro 28338
dne 28339
mp 28172 28334 28340
intro 28341
= 220 119
imp 28343 86
all 28344
imp 28345 86
= 104 1
= 8 119
imp 28347 28348
imp 28346 28181
imp 28350 86
imp 28349 28351
mp 28350 370 370
intro 28353
intro 28354
mp 28352 370 28355
intro 28356
dne 28357
= 1 104
imp 28359 86
= 5 119
imp 28361 86
all 28362
imp 28363 86
imp 2235 86
imp 28365 255
imp 94 28366
spec 193 1 370
spec 28367 104 28368
spec 94 104 370
mp 28364 28369 28370
subst 174 1 104 370 2281
mp 28347 370 28372
intro 28373
mp 28360 28371 28374
mp 28346 28358 28375
mp 28181 28342 28376
intro 28377
mp 28166 370 370
mp 326 28379 370
intro 28380
mp 28168 28378 28381
mp 40 370 28382
intro 28383
gen 28384
mp 328 370 28385
intro 28386
dne 28387
intro 28388
mp 329 370 370
intro 28390
intro 28391
mp 331 370 28392
intro 28393
dne 28394
mp 329 28389 28395
intro 28396
mp 323 370 370
intro 28398
intro 28399
mp 331 370 28400
intro 28401
dne 28402
mp 323 28397 28403
intro 28404
mp 333 370 370
intro 28406
intro 28407
mp 335 370 28408
intro 28409
dne 28410
= 1 20
imp 28412 86
= 5 104
imp 28414 86
all 28415
imp 28416 86
spec 28367 20 28368
spec 94 20 370
mp 28417 28418 28419
subst 174 1 20 370 2281
mp 313 370 28421
intro 28422
mp 28413 28420 28423
mp 319 28411 28424
mp 332 28405 28425
mp 96 370 28426
intro 28427
mp 338 370 370
intro 28429
intro 28430
mp 353 370 28431
intro 28432
dne 28433
mp 313 28434 370
subst 24285 0 104 28435 24287
mp 315 370 370
intro 28437
intro 28438
mp 335 370 28439
intro 28440
dne 28441
mp 313 28442 370
subst 211 104 0 28436 28443
mp 96 370 28444
intro 28445
mp 28162 28428 28446
intro 28447
dne 28448
intro 28449
intro 28450
gen 28451
gen 28452
gen 28453
gen 28454
mp 360 28161 28455
intro 28456
= 231 176
imp 28458 86
all 28459
= 220 231
imp 28461 86
all 28462
imp 28463 86
spec 256 119 370
= 220 280
imp 28466 86
all 28467
imp 28468 86
= 220 258
imp 28470 86
all 28471
imp 28472 86
imp 400 255
imp 28473 28474
spec 6758 151 6760
spec 28475 119 28476
= 220 9
imp 28478 86
all 28479
imp 28480 86
imp 94 28481
spec 158 1 370
spec 28482 20 28483
mp 28417 28484 28419
mp 28469 28477 28485
intro 28316
intro 28487
mp 290 370 28488
intro 28489
dne 28490
mp 285 28486 28491
mp 28464 28465 28492
= 119 20
imp 210 86
imp 28494 28495
imp 28496 86
= 259 9
imp 28498 86
all 28499
imp 28500 86
* 176 119
+ 28502 104
= 28503 230
imp 28504 86
imp 28501 28505
imp 28506 86
* 176 20
+ 28508 8
= 28509 230
imp 28510 86
imp 156 28511
imp 28512 86
= 105 231
imp 28514 86
all 28515
imp 28516 86
= 371 8
imp 28518 86
all 28519
imp 28520 86
= 11 230
imp 28522 86
all 28523
imp 28524 86
imp 28525 10700
imp 28521 28526
spec 197 119 370
spec 28527 20 28528
= 281 151
imp 28530 86
all 28531
imp 28532 86
* 9 104
+ 28534 20
= 28535 361
+ 61 119
= 28537 361
imp 28538 405
imp 28536 28539
imp 28533 28540
= 259 280
imp 28542 86
all 28543
imp 28544 86
* 151 8
+ 28546 104
= 28547 378
* 151 0
+ 28549 231
= 28550 378
imp 28551 187
imp 28548 28552
imp 28545 28553
all 28554
= 28196 258
imp 28556 86
all 28557
imp 28558 86
* 280 8
+ 28560 119
= 28561 381
* 280 0
+ 28563 20
= 28564 381
imp 28565 187
imp 28562 28566
imp 28559 28567
all 28568
all 28569
= 266 531
= 269 531
imp 28572 187
imp 28571 28573
imp 264 28574
all 28575
all 28576
all 28577
= 266 561
= 269 561
imp 28580 187
imp 28579 28581
imp 264 28582
all 28583
all 28584
all 28585
all 28586
spec 278 230 370
spec 28587 0 28588
spec 28578 8 28589
spec 28570 104 28590
spec 28555 20 28591
spec 28541 119 28592
mp 156 28593 370
mp 28510 28594 370
mp 28504 28595 370
mp 6497 28529 28596
= 28196 151
imp 28598 86
all 28599
imp 28600 86
* 9 231
+ 28602 119
= 28603 361
+ 61 20
= 28605 361
imp 28606 28525
imp 28604 28607
imp 28601 28608
= 18124 280
imp 28610 86
all 28611
imp 28612 86
+ 28546 231
= 28614 378
+ 28549 104
= 28616 378
imp 28617 187
imp 28615 28618
imp 28613 28619
all 28620
= 363 258
imp 28622 86
all 28623
imp 28624 86
+ 28560 230
= 28626 381
imp 28627 28566
imp 28625 28628
all 28629
all 28630
spec 28578 104 28589
spec 28631 8 28632
spec 28621 119 28633
spec 28609 20 28634
mp 28501 28635 370
mp 28504 28636 370
mp 28510 28637 370
mp 28517 28597 28638
mp 28494 370 28639
+ 28502 8
= 28503 28641
+ 0 119
= 28643 45
imp 28644 28494
+ 0 231
= 28646 16
imp 28647 2532
all 28648
spec 49 104 370
spec 28649 8 28650
spec 28645 28502 28651
= 28603 0
= 28535 28605
= 0 231
refl 119
law 28656
subst 28655 119 20 28639 28657
refl 28509
law 28659
subst 28654 20 119 28658 28660
= 0 28535
subst 28662 28509 230 370 28660
subst 7366 28509 28641 28661 28663
subst 28653 230 28641 28664 370
mp 28642 28652 28665
mp 210 28640 28666
intro 28667
intro 28668
mp 28510 370 370
intro 28670
intro 28671
mp 28512 370 28672
intro 28673
dne 28674
mp 28510 28669 28675
intro 28676
mp 156 370 370
intro 28678
intro 28679
mp 28512 370 28680
intro 28681
dne 28682
mp 156 28677 28683
intro 28684
* 0 104
+ 28686 20
= 28687 361
imp 28688 86
imp 395 28689
imp 28690 86
subst 28691 231 176 370 370
mp 28513 28685 28692
intro 28693
mp 28504 370 370
intro 28695
intro 28696
mp 28506 370 28697
intro 28698
dne 28699
mp 28504 28694 28700
intro 28701
mp 28501 370 370
intro 28703
intro 28704
mp 28506 370 28705
intro 28706
dne 28707
mp 28501 28702 28708
intro 28709
= 28196 8
imp 28711 86
all 28712
imp 28713 86
* 0 231
+ 28715 119
= 28716 361
imp 28717 86
imp 28714 28718
imp 28719 86
subst 28720 231 176 370 370
mp 28507 28710 28721
mp 28497 370 28722
intro 28723
gen 28724
mp 28460 28493 28725
intro 28726
dne 28727
intro 28728
intro 28729
gen 28730
gen 28731
gen 28732
gen 28733
gen 28734
gen 28735
mp 312 28457 28736
intro 28737
* 260 20
+ 28739 119
s 28740
+ 28741 0
= 28742 28740
imp 28743 86
all 28744
imp 28745 86
spec 164 266 370
* 260 8
+ 28748 104
+ 28749 0
= 28750 28740
imp 28751 86
all 28752
imp 28753 86
= 28742 28749
imp 28755 86
all 28756
imp 28757 86
* 18123 104
+ 28759 231
s 28760
+ 28761 0
* 18123 20
+ 28763 119
= 28762 28764
imp 28765 86
all 28766
imp 28767 86
+ 28764 0
= 28769 8
imp 28770 86
all 28771
imp 28772 86
= 28762 8
imp 28774 86
all 28775
imp 28776 86
imp 28773 28777
imp 28768 28778
* 362 119
+ 28780 230
s 28781
+ 28782 0
= 28783 20
imp 28784 86
all 28785
imp 28786 86
= 28783 8
imp 28788 86
all 28789
imp 28790 86
imp 100 28791
imp 28787 28792
all 28793
s 266
spec 117 28795 370
spec 28794 269 28796
spec 28779 266 28797
+ 28739 260
+ 28799 0
= 28800 28749
imp 28801 86
all 28802
imp 28803 86
= 28742 28799
imp 28805 86
all 28806
imp 28807 86
+ 28759 18123
= 28762 28809
imp 28810 86
all 28811
imp 28812 86
+ 28809 0
= 28814 8
imp 28815 86
all 28816
imp 28817 86
imp 28818 28777
imp 28813 28819
+ 265 258
spec 28794 28821 28796
spec 28820 269 28822
+ 28739 258
+ 28824 0
= 28825 28799
imp 28826 86
all 28827
imp 28828 86
= 28742 28824
imp 28830 86
all 28831
imp 28832 86
+ 28759 260
= 28762 28834
imp 28835 86
all 28836
imp 28837 86
+ 28834 0
= 28839 8
imp 28840 86
all 28841
imp 28842 86
imp 28843 28777
imp 28838 28844
+ 265 280
spec 28794 28846 28796
spec 28845 28821 28847
= 28795 28846
= 28741 0
imp 28850 28777
spec 102 28795 370
spec 28851 28846 28852
= 0 28824
addS 265 104
law 28855
refl 28846
law 28857
subst 28854 28846 28795 28856 28858
mp 28849 28853 28859
mp 28833 28848 28860
+ 28739 0
= 28862 28739
imp 28863 86
all 28864
imp 28865 86
+ 28759 0
= 28867 28759
imp 28868 86
all 28869
imp 28870 86
+ 28759 8
= 28839 28872
imp 28873 86
all 28874
imp 28875 86
imp 28714 28876
imp 28871 28877
+ 28780 0
= 28879 28780
imp 28880 86
all 28881
imp 28882 86
+ 28780 20
+ 28884 0
+ 28780 8
= 28885 28886
imp 28887 86
all 28888
imp 28889 86
imp 100 28890
imp 28883 28891
all 28892
* 2939 231
+ 28894 0
= 28895 104
imp 28896 86
all 28897
imp 28898 86
+ 28894 20
+ 28900 0
= 28901 127
imp 28902 86
all 28903
imp 28904 86
imp 100 28905
imp 28899 28906
all 28907
all 28908
spec 136 265 370
spec 28909 265 28910
spec 28893 280 28911
spec 28878 258 28912
spec 89 265 370
mp 28866 28913 28914
mp 264 28915 370
mp 28829 28861 28916
mp 28808 28823 28917
+ 28748 0
= 28919 28749
imp 28920 86
all 28921
imp 28922 86
= 28800 28748
imp 28924 86
all 28925
imp 28926 86
= 28814 28763
imp 28928 86
all 28929
imp 28930 86
+ 28763 0
= 28932 8
imp 28933 86
all 28934
imp 28935 86
imp 28936 28818
imp 28931 28937
+ 28780 362
+ 28939 0
= 28940 20
imp 28941 86
all 28942
imp 28943 86
= 28940 8
imp 28945 86
all 28946
imp 28947 86
imp 100 28948
imp 28944 28949
all 28950
spec 117 28821 370
spec 28951 268 28952
spec 28938 269 28953
* 260 151
+ 28955 0
= 28956 28748
imp 28957 86
all 28958
imp 28959 86
= 28800 28955
imp 28961 86
all 28962
imp 28963 86
* 18123 280
= 28814 28965
imp 28966 86
all 28967
imp 28968 86
+ 28965 0
= 28970 8
imp 28971 86
all 28972
imp 28973 86
imp 28974 28818
imp 28969 28975
* 258 9
spec 28951 28977 28952
spec 28976 268 28978
= 28821 28977
= 28799 0
imp 28981 28818
spec 102 28821 370
spec 28982 28977 28983
= 0 28955
mulS 258 8
law 28986
refl 28977
law 28988
subst 28985 28977 28821 28987 28989
mp 28980 28984 28990
mp 28964 28979 28991
= 28196 260
imp 28993 86
all 28994
imp 28995 86
= 18124 18123
imp 28997 86
all 28998
imp 28999 86
* 18123 8
= 28970 29001
imp 29002 86
all 29003
imp 29004 86
imp 395 29005
imp 29000 29006
= 363 362
imp 29008 86
all 29009
imp 29010 86
* 362 20
+ 29012 0
* 362 8
= 29013 29014
imp 29015 86
all 29016
imp 29017 86
imp 100 29018
imp 29011 29019
all 29020
= 6472 104
imp 29022 86
all 29023
imp 29024 86
* 2939 20
+ 29026 0
= 29027 140
imp 29028 86
all 29029
imp 29030 86
imp 100 29031
imp 29025 29032
all 29033
all 29034
spec 149 258 370
spec 29035 258 29036
spec 29021 9 29037
spec 29007 0 29038
spec 89 258 370
mp 28996 29039 29040
mp 169 29041 370
mp 28960 28992 29042
mp 28927 28954 29043
= 269 269
spec 28921 20 370
refl 269
law 29047
mp 29045 29046 29048
intro 29049
mp 28923 29044 29050
mp 28804 28918 29051
mp 28758 28798 29052
= 269 266
= 28749 0
imp 29055 28773
spec 102 269 370
spec 29056 266 29057
= 0 28740
refl 266
law 29060
subst 29059 266 231 370 29061
subst 29055 231 266 29062 370
mp 29054 29058 29063
mp 28754 29053 29064
mp 28746 28747 29065
intro 29066
imp 187 86
spec 204 0 370
spec 203 8 29069
mp 29068 29070 370
mp 169 29067 29071
intro 29072
dne 29073
intro 29074
intro 29075
intro 29076
gen 29077
gen 29078
gen 29079
gen 29080
gen 29081
gen 29082
mp 279 28738 29083
intro 29084
spec 181 0 370
imp 255 28365
spec 172 1 370
spec 29087 0 29088
mp 255 29089 370
subst 24285 0 1 370 24287
mp 2235 29090 29091
intro 29092
mp 175 29086 29093
intro 29094
gen 29095
mp 257 29085 29096
intro 29097
+ 28254 231
+ 28232 119
+ 29099 29100
= 29101 0
* 232 0
+ 29103 234
* 15481 8
+ 29105 15514
= 29106 0
+ 73 234
+ 140 15514
+ 140 0
= 29109 29110
refl 29108
law 29112
subst 29111 234 8 370 29113
+ 67 15514
= 29106 29115
refl 29104
law 29117
subst 29116 232 20 370 29118
subst 29107 29108 241 29114 29119
* 0 230
+ 104 119
+ 29121 29122
+ 28715 29123
= 0 29106
+ 28715 29121
+ 29126 29122
* 8 230
* 8 361
+ 29128 29129
+ 29130 0
+ 29129 0
+ 29128 29132
= 29131 29133
* 20 361
+ 29135 8
+ 29136 0
+ 29135 11
= 29137 29138
all 29139
spec 26 28715 370
spec 29140 29121 29141
spec 29134 29122 29142
+ 29126 234
+ 29130 15514
= 29145 29131
= 2839 28646
spec 18 119 370
spec 29147 104 29148
refl 29144
law 29150
subst 29146 234 29122 29149 29151
+ 0 15514
= 29106 29153
= 29105 0
* 18149 0
* 18142 8
= 29157 0
+ 238 236
+ 28232 28254
= 29160 0
+ 28715 236
+ 29128 28254
+ 29128 0
= 29163 29164
* 361 0
* 0 361
= 29166 29167
spec 69 230 370
spec 29168 0 29169
refl 29162
law 29171
subst 29165 236 29121 29170 29172
+ 0 28254
= 29160 29174
= 236 29121
spec 69 231 370
spec 29176 0 29177
refl 29159
law 29179
subst 29175 238 28715 29178 29180
subst 29161 29162 29126 29173 29181
* 18142 0
+ 236 29166
= 29183 29184
* 19394 0
+ 29166 62
= 29186 29187
all 29188
spec 83 231 370
spec 29189 230 29190
spec 29185 0 29191
subst 29158 29159 29126 29182 29192
= 29105 67
+ 0 361
= 7482 29195
spec 18 230 370
spec 29196 231 29197
refl 29103
law 29199
subst 29194 232 18149 29198 29200
subst 29155 29156 29126 29193 29201
subst 29154 29103 29126 29202 29118
subst 29107 29144 29127 29152 29203
subst 29107 29127 29124 29143 29204
subst 29125 29104 29124 29205 29118
+ 29121 119
+ 28715 104
+ 29207 29208
+ 29129 231
+ 29128 119
+ 29210 29211
= 29212 0
+ 28715 29122
+ 29121 29214
+ 29129 29164
= 29216 29133
* 20 378
+ 29218 11
+ 29218 0
+ 8 29220
= 29219 29221
all 29222
spec 37 29121 370
spec 29223 28715 29224
spec 29217 29122 29225
+ 119 29208
+ 29121 29227
+ 231 29211
+ 29129 29229
= 29230 29132
= 29229 0
+ 28715 234
+ 29128 15514
= 29234 29164
refl 29233
law 29236
subst 29235 234 29122 29149 29237
+ 231 29164
+ 29128 2839
= 29239 29240
+ 230 11
+ 8 371
= 29242 29243
all 29244
spec 37 119 370
spec 29245 28715 29246
spec 29241 104 29247
subst 29232 29233 29214 29238 29248
refl 29228
law 29250
subst 29231 29227 29214 29249 29251
+ 29210 0
+ 29129 2839
= 29253 29254
+ 29218 8
+ 29256 0
= 29257 29219
all 29258
spec 26 29121 370
spec 29259 119 29260
spec 29255 29208 29261
subst 29213 29228 29215 29252 29262
subst 29213 29215 29124 29226 29263
+ 29207 239
+ 29210 29100
= 29266 29253
= 29100 28643
refl 239
law 29269
subst 29268 238 28715 29178 29270
refl 29265
law 29272
subst 29267 239 29208 29271 29273
+ 0 29100
= 29101 29275
= 29099 28646
refl 237
law 29278
subst 29277 236 29121 29170 29279
refl 240
law 29281
subst 29276 237 29207 29280 29282
subst 29102 29265 29209 29274 29283
subst 29102 29209 29124 29264 29284
subst 29102 29124 29104 29206 29285
subst 29102 29104 241 29120 29286
intro 29287
intro 29288
gen 29289
gen 29290
gen 29291
gen 29292
gen 29293
gen 29294
gen 29295
mp 251 29098 29296
intro 29297
+ 472 8
= 0 29299
= 29299 0
spec 6 0 370
= 29299 16
refl 224
law 29304
subst 29303 223 1 1158 29305
subst 29301 5 0 29302 29306
subst 29300 224 0 29307 29305
subst 211 0 224 29308 370
intro 29309
gen 29310
gen 29311
gen 29312
mp 229 29298 29313
intro 29314
+ 0 54
spec 18 0 370
spec 17 54 29317
+ 8 54
= 0 29319
= 29319 0
s 2
s 3843
= 29323 176
refl 29322
law 29325
subst 29324 2 0 1057 29326
addS 0 1
law 29328
subst 29321 29322 176 29327 29329
refl 29316
law 29331
subst 29320 29316 176 29330 29332
subst 2521 29316 220 29318 29333
gen 29334
mp 222 29315 29335
intro 29336
= 234 0
+ 8 20
+ 20 104
= 29340 28
refl 29339
law 29342
subst 29341 20 0 370 29343
+ 0 104
= 234 29345
refl 212
law 29347
subst 29346 104 8 370 29348
subst 29338 29339 11 29344 29349
intro 29350
intro 29351
gen 29352
gen 29353
gen 29354
gen 29355
mp 219 29337 29356
intro 29357
mp 169 370 29071
intro 29359
dne 29360
intro 29361
gen 29362
gen 29363
mp 209 29358 29364
intro 29365
imp 24285 86
spec 193 0 370
spec 192 8 29368
imp 113 86
imp 29370 389
spec 189 8 370
spec 29371 0 29372
mp 183 29373 370
mp 187 29369 29374
spec 6510 0 6511
subst 24285 0 8 370 24287
mp 96 29376 29377
mp 100 370 29378
intro 29379
mp 29367 29375 29380
intro 29381
gen 29382
gen 29383
mp 205 29366 29384
intro 29385
= 152 20
imp 29387 86
all 29388
imp 29389 86
spec 164 8 370
= 281 20
imp 29392 86
all 29393
imp 29394 86
imp 100 395
imp 29395 29396
= 259 20
imp 29398 86
all 29399
imp 29400 86
imp 100 400
imp 29401 29402
all 29403
spec 117 9 370
spec 29404 0 29405
spec 29397 8 29406
imp 302 395
imp 113 29408
spec 193 8 370
spec 29409 0 29410
mp 100 29411 370
mp 170 29412 370
mp 169 29407 29413
mp 187 29414 370
mp 29390 29391 29415
intro 29416
dne 29417
intro 29418
intro 29419
gen 29420
gen 29421
mp 198 29386 29422
intro 29423
mp 175 29086 370
= 259 104
imp 29426 86
all 29427
imp 29428 86
spec 29427 0 370
+ 258 8
= 29431 0
= 0 125
refl 127
law 29434
subst 29433 127 20 370 29435
refl 20
law 29437
subst 337 20 127 29436 29438
= 29431 120
subst 369 8 176 370 23697
+ 54 29345
+ 104 176
+ 119 9
= 0 29444
= 29444 0
+ 104 220
+ 119 2544
= 29448 0
+ 54 105
+ 54 23683
= 29451 220
= 120 28643
spec 18 104 370
spec 29453 0 29454
refl 29450
law 29456
subst 29452 105 29345 29455 29457
+ 119 220
+ 54 120
= 29459 29460
+ 231 11
+ 8 2839
= 29462 29463
all 29464
spec 37 104 370
spec 29465 54 29466
spec 29461 0 29467
subst 29449 29450 29442 29458 29468
= 29444 120
refl 29443
law 29471
subst 29470 176 220 29334 29472
subst 29446 29447 29442 29469 29473
subst 29445 29443 29442 29474 29472
+ 1189 0
+ 1596 8
= 29477 0
+ 1596 0
= 29479 29460
+ 2544 0
+ 54 11
= 29481 29482
all 29483
spec 26 54 370
spec 29484 104 29485
spec 29480 0 29486
subst 29478 29450 29442 29458 29487
= 29431 16
+ 104 54
spec 29453 54 29454
+ 119 54
= 0 29492
= 29492 0
s 7400
s 13307
= 29496 176
refl 29495
law 29498
subst 29497 7400 104 7402 29499
addS 104 1
law 29501
subst 29494 29495 280 29500 29502
refl 29490
law 29504
subst 29493 29490 280 29503 29505
subst 1045 29490 1189 29491 29506
refl 281
law 29508
subst 29489 280 1189 29507 29509
subst 29432 29476 29442 29488 29510
subst 29432 29442 29443 29475 29511
subst 29440 176 8 29441 29512
subst 29432 127 20 29439 29513
mp 29392 29430 29514
intro 29515
mp 29429 370 29516
intro 29517
gen 29518
mp 179 29425 29519
intro 29520
dne 29521
mp 29395 370 29522
intro 29523
= 104 105
= 0 7400
refl 1722
law 29527
subst 29526 1722 20 1724 29528
subst 29525 1 0 29091 29529
subst 1589 28 8 370 29530
mp 40 370 29531
intro 29532
dne 29533
mp 29395 370 29534
intro 29535
mp 175 29524 29536
intro 29537
dne 29538
mp 29395 370 29539
intro 29540
gen 29541
mp 99 370 29542
intro 29543
dne 29544
intro 29545
intro 29546
gen 29547
gen 29548
mp 194 29424 29549
intro 29550
= 11 151
imp 29552 86
all 29553
imp 29554 86
imp 206 29555
all 29556
imp 189 29557
all 29558
imp 94 86
imp 29560 2308
all 29561
ind 189
spec 94 0 370
mp 94 370 29564
intro 29565
dne 29566
intro 29567
gen 29568
mp 29562 29563 29569
= 28 280
imp 29571 86
all 29572
imp 29573 86
= 11 258
imp 29575 86
all 29576
imp 29577 86
spec 158 0 370
spec 157 20 29579
imp 2873 86
imp 29581 405
spec 29582 0 370
imp 2873 28501
spec 158 20 370
spec 29584 0 29585
mp 113 29586 370
subst 400 176 8 29441 29587
mp 29395 370 29588
intro 29589
mp 29370 29583 29590
mp 389 29580 29591
subst 29578 176 8 29441 29592
mp 29574 370 29593
intro 29594
gen 29595
mp 179 29425 29596
intro 29597
dne 29598
mp 29555 370 29599
intro 29600
= 11 280
imp 29602 86
all 29603
imp 29604 86
spec 94 9 370
subst 29605 1 0 29091 29606
mp 29555 370 29607
intro 29608
mp 175 29601 29609
intro 29610
dne 29611
intro 29612
gen 29613
intro 29614
gen 29615
mp 29559 29570 29616
mp 190 29551 29617
intro 29618
= 176 1
imp 29620 86
= 9 176
imp 29622 86
all 29623
imp 29624 86
imp 29621 29625
imp 181 29626
all 29627
imp 2275 86
= 1 176
imp 29630 86
all 29631
imp 29632 86
imp 29629 29633
ind 181
mp 2275 370 2281
intro 29636
dne 29637
intro 29638
mp 29634 29635 29639
= 176 176
spec 29623 0 370
refl 176
law 29643
mp 29641 29642 29644
intro 29645
intro 29646
intro 29647
gen 29648
mp 29628 29640 29649
mp 182 29619 29650
intro 29651
mp 169 29407 370
spec 101 8 2335
subst 369 8 0 370 23697
mp 24285 29654 29655
mp 187 29653 29656
mp 29390 29391 29657
intro 29658
intro 29659
gen 29660
gen 29661
mp 173 29652 29662
intro 29663
nz 0
law 29665
+ 8 176
= 29667 3843
+ 0 9
= 29669 2
= 9 1
imp 29670 29671
= 460 16
= 151 8
imp 29673 29674
all 29675
spec 49 176 370
spec 29676 1 29677
spec 29672 8 29678
+ 20 9
= 29680 0
+ 151 8
= 29682 0
= 0 1722
refl 3843
law 29685
subst 29684 3843 8 3845 29686
subst 29683 8 3843 29687 370
+ 54 16
= 0 29682
+ 1188 8
= 29691 0
+ 54 21
= 29693 220
= 28 45
spec 18 8 370
spec 29695 0 29696
refl 29482
law 29698
subst 29694 11 16 29697 29699
+ 1188 0
+ 54 28
= 29701 29702
spec 29484 8 29485
spec 29703 0 29704
subst 29692 29482 29689 29700 29705
= 29682 16
spec 29695 54 29696
+ 20 54
= 0 29709
= 29709 0
s 1722
= 29712 176
refl 29323
law 29714
subst 29713 3843 8 3845 29715
addS 8 1
law 29717
subst 29711 29323 9 29716 29718
refl 29319
law 29720
subst 29710 29319 9 29719 29721
subst 2527 29319 2544 29708 29722
refl 10
law 29724
subst 29707 9 2544 29723 29725
subst 29683 29481 29689 29706 29726
subst 29690 10 29689 29727 29725
+ 8 220
+ 20 2544
= 29730 0
+ 20 220
= 29732 29702
+ 104 11
+ 8 105
= 29734 29735
all 29736
spec 37 8 370
spec 29737 54 29738
spec 29733 0 29739
subst 29731 29482 29689 29700 29740
= 29680 28
refl 29667
law 29743
subst 29742 176 220 29334 29744
subst 29681 29729 29689 29741 29745
subst 29681 29689 10 29728 29746
subst 29681 10 3843 29688 29747
mp 29668 29679 29748
mp 29620 29666 29749
mp 86 370 29750
intro 29751
gen 29752
mp 162 370 29753
intro 29754
dne 29755
intro 29756
gen 29757
mp 165 29664 29758
intro 29759
spec 28531 0 370
+ 280 8
= 29762 176
= 0 127
refl 28
law 29765
subst 29764 28 8 370 29766
subst 369 8 28 29767 23697
= 29762 0
+ 54 45
s 28
s 127
= 0 29772
= 29772 0
+ 45 54
+ 8 104
+ 29776 54
= 29777 0
+ 0 1188
= 29729 29482
spec 37 0 370
spec 36 54 29781
spec 29780 20 29782
+ 0 29709
+ 8 29490
= 29785 11
= 105 29345
spec 18 20 370
spec 29787 54 29788
refl 29784
law 29790
subst 29786 29709 1188 29789 29791
+ 29776 0
= 29793 29735
spec 26 0 370
spec 25 20 29795
spec 29794 54 29796
subst 29778 29784 29779 29792 29797
subst 29778 29779 29770 29783 29798
s 45
= 0 29777
+ 45 1
s 29802
+ 29776 1
s 29804
= 29805 176
add0 45
law 29807
refl 29803
law 29809
subst 29806 29802 45 29808 29810
addS 45 1
law 29812
subst 29778 29803 29800 29811 29813
refl 29775
law 29815
subst 29801 29775 29800 29814 29816
= 29772 176
spec 29787 0 29788
refl 29771
law 29820
subst 29818 28 45 29819 29821
subst 29774 29800 29775 29817 29822
subst 29774 29775 29770 29799 29823
subst 29773 29771 29770 29824 29821
+ 1189 8
= 29826 0
+ 54 127
= 29828 220
refl 29702
law 29830
subst 29829 28 45 29819 29831
= 29476 29450
spec 29484 20 29485
spec 29833 0 29834
subst 29827 29702 29770 29832 29835
= 29762 16
= 0 29490
= 29490 0
= 29495 176
refl 29712
law 29841
subst 29840 1722 20 1724 29842
addS 20 1
law 29844
subst 29839 29712 151 29843 29845
refl 29709
law 29847
subst 29838 29709 151 29846 29848
subst 1040 29709 1188 29789 29849
refl 152
law 29851
subst 29837 151 1188 29850 29852
subst 29769 29701 29770 29836 29853
subst 29769 29770 29771 29825 29854
subst 29763 28 8 29768 29855
mp 153 29761 29856
intro 29857
mp 28533 370 29858
intro 29859
gen 29860
mp 99 370 29861
intro 29862
dne 29863
intro 29864
gen 29865
gen 29866
mp 159 29760 29867
intro 29868
* 231 104
+ 29870 0
= 29871 138
imp 29872 86
all 29873
imp 29874 86
* 230 119
+ 29876 0
= 29877 29870
imp 29878 86
all 29879
imp 29880 86
* 8 104
+ 29882 28173
+ 29870 29883
= 29884 138
spec 29879 29883 370
* 20 119
+ 29887 67
+ 29876 29888
= 29889 28686
+ 231 8
= 0 2856
refl 29891
law 29893
subst 29892 29891 119 370 29894
subst 28655 119 29891 29895 28657
* 2856 8
+ 29887 29897
+ 29876 29898
* 2856 0
= 29899 29900
= 0 23683
refl 105
law 29903
subst 29902 105 20 370 29904
subst 337 20 105 29905 29438
= 29899 0
* 104 231
+ 29882 29908
+ 28715 29909
+ 67 29910
* 29891 105
* 2856 23683
= 0 29913
= 29913 0
+ 8 231
* 29916 29345
+ 20 230
+ 8 119
* 29918 29919
= 29920 0
+ 67 29882
+ 28715 29908
+ 29922 29923
* 8 20
+ 29925 29887
* 119 230
+ 29128 29927
+ 29926 29928
= 29929 0
+ 29882 29923
+ 67 29931
+ 29887 29928
+ 29925 29933
+ 29925 0
= 29934 29935
+ 29887 29164
+ 29887 0
+ 29128 29938
= 29937 29939
+ 29908 11
+ 29908 0
+ 8 29942
= 29941 29943
all 29944
spec 37 29882 370
spec 29945 28715 29946
spec 29940 29908 29947
refl 29932
law 29949
subst 29936 29931 29910 29948 29950
+ 29926 0
+ 29925 29938
= 29952 29953
* 20 104
+ 29955 8
+ 29956 0
+ 29955 11
= 29957 29958
all 29959
spec 26 67 370
spec 29960 29882 29961
spec 29954 29923 29962
subst 29930 29932 29911 29951 29963
* 8 29345
* 231 29345
+ 29965 29966
* 20 29919
* 230 29919
+ 29968 29969
= 29970 0
+ 29922 29966
+ 29926 29969
= 29973 29952
= 29969 0
+ 238 29870
+ 28232 29876
= 29977 0
+ 28715 29870
+ 29128 29876
= 29980 29164
spec 29176 104 29177
refl 29979
law 29983
subst 29981 29870 29908 29982 29984
+ 0 29876
= 29977 29986
refl 29976
law 29988
subst 29987 238 28715 29178 29989
subst 29978 29979 29923 29985 29990
* 230 11
+ 28232 236
= 29992 29993
* 361 11
+ 28254 29166
= 29995 29996
all 29997
spec 77 231 370
spec 29998 0 29999
spec 29994 104 30000
subst 29975 29976 29923 29991 30001
refl 29972
law 30003
subst 29974 29966 29923 30002 30004
+ 0 29969
= 29970 30006
= 29968 0
+ 62 29882
+ 72 29887
+ 0 29887
= 30010 30011
* 0 20
= 73 30013
spec 69 8 370
spec 30014 0 30015
refl 30009
law 30017
subst 30012 62 67 30016 30018
* 104 11
+ 140 324
= 30020 30021
all 30022
spec 77 8 370
spec 30023 0 30024
spec 75 104 30025
subst 30008 30009 29922 30019 30026
refl 29967
law 30028
subst 30007 29965 29922 30027 30029
subst 29971 29972 29924 30005 30030
* 29918 0
+ 73 236
= 30032 30033
* 127 0
+ 324 62
= 30035 30036
all 30037
spec 83 8 370
spec 30038 231 30039
spec 30034 29345 30040
subst 29921 29967 29924 30031 30041
subst 29921 29924 29911 29964 30042
* 29916 105
* 29918 23683
= 30045 30032
refl 30044
law 30047
subst 30046 105 29345 29455 30048
* 0 23683
= 29913 30050
+ 0 230
= 371 30052
spec 18 231 370
spec 30053 8 30054
refl 29912
law 30056
subst 30051 29891 29916 30055 30057
subst 29915 30044 29917 30049 30058
subst 29915 29917 29911 30043 30059
subst 29914 29912 29911 30060 30057
+ 28715 29882
+ 67 30062
+ 29908 30063
+ 29128 29887
+ 29925 30065
+ 29927 30066
= 30067 0
+ 29908 30062
+ 67 30069
+ 29927 30065
+ 29925 30071
= 30072 29935
= 30071 0
+ 29908 29882
+ 28715 30075
+ 29927 29887
+ 29128 30077
= 30078 29164
+ 29927 0
+ 0 29927
= 30080 30081
spec 18 29908 370
spec 30082 29882 30083
refl 30076
law 30085
subst 30079 30075 29909 30084 30086
+ 29927 29164
+ 29128 30080
= 30088 30089
* 231 361
+ 30091 11
+ 30091 0
+ 8 30093
= 30092 30094
all 30095
spec 37 29908 370
spec 30096 28715 30097
spec 30090 29882 30098
subst 30074 30076 29910 30087 30099
refl 30070
law 30101
subst 30073 30069 29910 30100 30102
+ 29927 29935
+ 29925 30080
= 30104 30105
spec 30096 67 30097
spec 30106 30062 30107
subst 30068 30070 29911 30103 30108
* 29891 0
+ 29882 30110
+ 29908 30111
+ 29927 29898
= 30113 30080
= 29898 0
+ 67 28715
+ 29882 30116
+ 29925 29128
+ 29887 30118
= 30119 0
+ 29882 28715
+ 67 30121
+ 29887 29128
+ 29925 30123
= 30124 29935
= 29938 30011
spec 18 29882 370
spec 30126 28715 30127
refl 30122
law 30129
subst 30125 30121 30062 30128 30130
+ 29887 29935
= 30132 29953
spec 29945 67 29946
spec 30133 28715 30134
subst 30120 30122 30063 30131 30135
= 29898 29938
= 29897 0
* 29916 0
* 29918 8
= 30140 0
+ 62 238
+ 72 28232
= 30143 0
+ 67 238
+ 29925 28232
= 30146 29935
refl 30145
law 30148
subst 30147 238 28715 29178 30149
+ 0 28232
= 30143 30151
refl 30142
law 30153
subst 30152 62 67 30016 30154
subst 30144 30145 30116 30150 30155
spec 30034 0 30040
subst 30141 30142 30116 30156 30157
= 29897 67
refl 30110
law 30160
subst 30159 29891 29916 30055 30161
subst 30138 30139 30116 30158 30162
refl 30111
law 30164
subst 30137 30110 30116 30163 30165
subst 30115 30117 30063 30136 30166
refl 30112
law 30168
subst 30114 30111 30063 30167 30169
+ 0 29898
= 29899 30171
+ 29870 30111
refl 30173
law 30174
subst 30172 29870 29908 29982 30175
subst 29907 30112 30064 30170 30176
subst 29907 30064 29911 30109 30177
subst 29907 29911 29912 30061 30178
subst 29901 105 20 29906 30179
subst 29890 29891 119 29896 30180
mp 29885 29886 30181
intro 30182
mp 29881 370 30183
intro 30184
gen 30185
mp 108 370 30186
intro 30187
dne 30188
mp 29875 370 30189
intro 30190
gen 30191
mp 123 370 30192
intro 30193
dne 30194
intro 30195
intro 30196
gen 30197
gen 30198
gen 30199
gen 30200
mp 150 29869 30201
intro 30202
+ 9796 0
= 30204 125
imp 30205 86
all 30206
imp 30207 86
= 11889 9796
imp 30209 86
all 30210
imp 30211 86
+ 9796 11
= 30213 125
spec 30210 11 370
+ 9748 21
= 30216 29345
= 30216 2857
= 30216 0
+ 104 231
+ 8 30220
+ 0 30221
+ 29891 105
+ 2856 23683
= 0 30224
= 30224 0
+ 29916 29345
+ 29918 29919
= 30228 0
+ 0 30220
+ 8 30230
spec 29737 0 29738
spec 35 30220 30232
+ 231 29345
+ 8 30234
+ 230 29919
+ 20 30236
= 30237 28
= 30236 0
+ 0 9796
+ 8 9748
= 30241 11
spec 30053 104 30054
refl 30240
law 30244
subst 30242 9796 30220 30243 30245
+ 361 11
+ 8 7482
= 30247 30248
all 30249
spec 37 231 370
spec 30250 0 30251
spec 29244 104 30252
subst 30239 30240 30230 30246 30253
refl 30235
law 30255
subst 30238 30234 30230 30254 30256
+ 29918 0
+ 20 371
= 30258 30259
+ 127 0
= 30261 29734
all 30262
spec 26 8 370
spec 30263 231 30264
spec 30260 29345 30265
subst 30229 30235 30231 30257 30266
subst 30229 30231 30222 30233 30267
+ 29916 105
+ 29918 23683
= 30270 30258
refl 30269
law 30272
subst 30271 105 29345 29455 30273
+ 0 23683
= 30224 30275
refl 30223
law 30277
subst 30276 29891 29916 30055 30278
subst 30226 30269 30227 30274 30279
subst 30226 30227 30222 30268 30280
subst 30225 30223 30222 30281 30278
+ 30220 16
+ 12634 29339
= 30284 0
+ 0 29916
+ 104 30286
+ 8 29918
+ 119 30288
= 30289 0
+ 104 29916
+ 0 30291
+ 119 29918
+ 8 30293
= 30294 11
+ 119 28
+ 20 120
= 30296 30297
spec 29465 8 29466
spec 30298 231 30299
refl 30292
law 30301
subst 30295 30291 30221 30300 30302
+ 119 11
+ 8 120
= 30304 30305
spec 29465 0 29466
spec 30306 29916 30307
subst 30290 30292 30222 30303 30308
+ 231 16
+ 104 30310
+ 230 29339
+ 119 30312
= 30313 120
= 30312 0
+ 0 29891
+ 8 2856
= 30317 11
refl 30316
law 30319
subst 30318 29891 29916 30055 30320
spec 29244 8 30252
subst 30315 30316 30286 30321 30322
refl 30311
law 30324
subst 30314 30310 30286 30323 30325
+ 119 371
= 20259 30327
+ 29891 0
= 30329 29462
all 30330
spec 26 104 370
spec 30331 231 30332
spec 30328 16 30333
subst 30285 30311 30287 30326 30334
subst 30285 30287 30222 30309 30335
+ 30220 11
+ 12634 21
= 30338 20259
refl 30337
law 30340
subst 30339 11 16 29697 30341
+ 0 21
= 30216 30343
refl 30213
law 30345
subst 30344 9796 30220 30243 30346
subst 30219 30337 30283 30342 30347
subst 30219 30283 30222 30336 30348
subst 30219 30222 30223 30282 30349
subst 30218 105 20 29906 30350
subst 30217 29891 119 29896 30351
mp 30214 30215 30352
intro 30353
mp 30212 370 30354
intro 30355
gen 30356
mp 108 370 30357
intro 30358
dne 30359
mp 30208 370 30360
intro 30361
gen 30362
mp 123 370 30363
intro 30364
dne 30365
intro 30366
intro 30367
gen 30368
gen 30369
gen 30370
gen 30371
mp 137 30203 30372
intro 30373
= 120 20
imp 30375 86
all 30376
imp 30377 86
= 30304 20
spec 6495 11 370
+ 231 21
= 30381 0
= 30381 16
= 0 119
= 0 2533
refl 23683
law 30386
subst 30385 23683 104 370 30387
refl 104
law 30389
subst 30384 104 23683 30388 30390
+ 0 29919
+ 23683 0
+ 2533 8
= 0 30394
= 30394 0
+ 29919 0
+ 20 231
+ 30398 8
= 30399 0
+ 8 28643
spec 35 119 30232
+ 20 29891
= 30403 28
spec 29147 0 29148
refl 30305
law 30406
subst 30404 120 28643 30405 30407
+ 30398 0
+ 20 2839
= 30409 30410
spec 30263 119 30264
spec 30411 0 30412
subst 30400 30305 30401 30408 30413
subst 30400 30401 30392 30402 30414
= 30394 16
spec 29147 8 29148
refl 30393
law 30418
subst 30416 23683 29919 30417 30419
subst 30396 30397 30392 30415 30420
subst 30395 30393 30392 30421 30419
+ 119 16
+ 231 29339
= 30424 0
+ 8 2533
= 30426 11
refl 30275
law 30428
subst 30427 23683 29919 30417 30429
spec 29245 0 29246
spec 29464 8 30431
subst 30425 30275 30392 30430 30432
= 30381 2839
refl 30304
law 30435
subst 30434 11 16 29697 30436
subst 30382 30423 30392 30433 30437
subst 30382 30392 30393 30422 30438
subst 30383 23683 104 30391 30439
subst 30382 105 20 29906 30440
mp 30379 30380 30441
intro 30442
mp 6497 370 30443
intro 30444
gen 30445
mp 108 370 30446
intro 30447
dne 30448
mp 30378 370 30449
intro 30450
gen 30451
mp 108 370 30452
intro 30453
dne 30454
intro 30455
intro 30456
gen 30457
gen 30458
gen 30459
mp 118 30374 30460
intro 30461
= 3843 0
spec 98 1 370
= 1722 0
subst 30465 8 0 370 3845
mp 30463 30464 30466
intro 30467
intro 30468
gen 30469
gen 30470
mp 103 30462 30471
intro 30472
spec 92 0 370
mp 6 30474 29302
intro 30475
gen 30476
mp 95 30473 30477
intro 30478
spec 87 1 370
mp 3 30480 1057
intro 30481
gen 30482
mp 90 30479 30483
intro 30484
* 212 8
= 30486 0
* 0 21
* 8 212
= 30489 0
+ 30013 67
+ 29882 29925
= 30492 0
+ 73 67
+ 140 29925
= 30495 29110
spec 69 0 370
spec 68 8 30497
refl 30494
law 30499
subst 30496 67 62 30498 30500
+ 0 29925
= 30492 30502
spec 68 20 30497
refl 30491
law 30505
subst 30503 30013 73 30504 30506
subst 30493 30494 80 30501 30507
* 8 105
+ 29882 62
= 30509 30510
spec 77 0 370
spec 76 20 30512
spec 30511 8 30513
subst 30490 30491 80 30508 30514
* 212 0
* 0 212
= 30516 30517
spec 69 21 370
spec 30518 0 30519
subst 30487 30488 80 30515 30520
gen 30521
gen 30522
gen 30523
mp 84 30485 30524
intro 30525
* 20 29667
* 20 176
+ 72 30528
= 30527 30529
imp 75 30530
all 30531
* 8 2
* 8 1
+ 62 30534
= 30533 30535
ind 75
* 20 3843
= 30538 0
= 72 0
+ 62 1
+ 72 1
+ 72 0
= 30542 30543
* 20 1
= 0 30545
mul0 8
law 30547
refl 30534
law 30549
subst 30546 30534 1 30548 30550
refl 30541
law 30552
subst 30544 1 30534 30551 30553
= 0 30542
add0 62
law 30556
subst 30555 30541 62 30557 30553
subst 30540 30541 30535 30554 30558
= 30538 73
refl 30533
law 30561
subst 30560 2 0 1057 30562
subst 30539 62 30535 30559 30563
mp 30536 30537 30564
* 104 29680
= 30566 0
* 20 12
s 21
* 104 30569
= 30570 0
+ 71 20
* 104 21
+ 30573 104
= 30574 0
+ 74 20
* 104 20
+ 30577 140
+ 30578 104
= 30579 0
+ 73 20
+ 72 30581
+ 140 104
+ 30577 30583
+ 30577 0
= 30584 30585
* 104 9
= 0 30587
mulS 20 0
law 30589
refl 30528
law 30591
subst 30588 30528 30581 30590 30592
refl 30582
law 30594
subst 30586 30581 30528 30593 30595
+ 30578 0
+ 30577 29110
= 30597 30598
+ 286 8
+ 30600 0
+ 286 11
= 30601 30602
all 30603
spec 26 72 370
spec 30604 73 30605
spec 30599 20 30606
subst 30580 30582 30529 30596 30607
= 30574 29345
refl 30572
law 30610
subst 30609 71 74 370 30611
subst 30575 30576 30529 30608 30612
mulS 20 11
law 30614
subst 30571 30572 30529 30613 30615
= 30566 324
addS 8 0
law 30618
refl 30527
law 30620
subst 30617 29667 12 30619 30621
subst 30567 30568 30529 30616 30622
intro 30623
gen 30624
mp 30532 30565 30625
gen 30626
gen 30627
mp 78 30526 30628
intro 30629
* 8 176
* 176 8
= 30631 30632
imp 68 30633
all 30634
* 0 1
= 30636 51
ind 68
= 30534 0
= 0 470
refl 51
law 30641
subst 30640 51 1 1753 30642
mul0 0
law 30644
subst 30639 1 51 30643 30645
mp 30637 30638 30646
* 20 9
= 30648 0
+ 62 8
+ 72 20
= 30651 0
+ 67 8
* 9 20
= 0 30654
spec 65 0 370
spec 64 8 30656
refl 30632
law 30658
subst 30655 30632 30653 30657 30659
= 30651 45
refl 30650
law 30662
subst 30661 62 67 370 30663
subst 30652 30653 30632 30660 30664
mulS 8 0
law 30666
subst 30649 30650 30632 30665 30667
intro 30668
gen 30669
mp 30635 30647 30670
gen 30671
mp 70 30630 30672
intro 30673
* 9 176
+ 30631 176
= 30675 30676
imp 64 30677
all 30678
* 176 1
+ 30636 1
= 30680 30681
ind 64
* 9 1
= 30684 0
+ 30534 1
= 0 30686
add0 30636
law 30688
refl 30681
law 30690
subst 30687 30681 30636 30689 30691
= 0 30534
refl 30636
law 30694
subst 30693 30636 1 30645 30695
subst 2235 30636 30681 30692 30696
mul0 176
law 30698
subst 30685 1 30681 30697 30699
mp 30682 30683 30700
* 151 9
= 30702 0
+ 61 9
+ 28546 151
= 30705 0
+ 63 9
+ 72 8
+ 30708 151
= 30709 0
+ 63 8
s 30711
+ 30708 20
s 30713
= 30714 0
+ 30650 0
s 30716
+ 30651 8
s 30718
= 30719 0
+ 30650 176
+ 30651 9
= 30722 29669
= 0 30648
refl 30631
law 30725
subst 30724 30631 30650 30667 30726
refl 30721
law 30728
subst 30723 30650 30631 30727 30729
= 0 30722
addS 30650 0
law 30732
subst 30731 30721 30717 30733 30729
subst 30720 30721 30676 30730 30734
= 30714 176
+ 30708 0
+ 30543 8
= 30737 30738
+ 30577 8
+ 30740 0
+ 30585 8
= 30741 30742
all 30743
spec 32 62 370
spec 30744 0 30745
spec 30739 8 30746
refl 30712
law 30748
subst 30736 30711 30716 30747 30749
subst 30715 30717 30676 30735 30750
addS 63 8
law 30752
subst 30710 30712 30676 30751 30753
= 30705 460
refl 30704
law 30756
subst 30755 61 63 370 30757
subst 30706 30707 30676 30754 30758
mulS 9 0
law 30760
subst 30703 30704 30676 30759 30761
intro 30762
gen 30763
mp 30679 30701 30764
gen 30765
mp 66 30674 30766
intro 30767
* 54 176
= 30769 176
imp 59 30770
all 30771
* 54 1
= 30773 1
ind 59
mul0 54
law 30776
mp 30774 30775 30777
* 54 9
= 30779 0
+ 1037 54
= 30781 0
s 4586
+ 1037 1
s 30784
= 30785 0
s 58
s 1037
= 30788 176
refl 30787
law 30790
subst 30789 58 0 370 30791
= 30785 176
add0 58
law 30794
refl 30783
law 30796
subst 30793 4586 58 30795 30797
subst 30786 30787 176 30792 30798
addS 58 1
law 30800
subst 30782 30783 176 30799 30801
mulS 54 0
law 30803
subst 30780 3463 176 30802 30804
intro 30805
gen 30806
mp 30772 30778 30807
mp 60 30768 30808
intro 30809
* 8 54
= 30811 0
+ 30636 0
+ 30534 8
= 30814 0
= 30814 16
refl 30813
law 30817
subst 30816 30636 1 30645 30818
subst 30815 5 0 29302 30819
mulS 0 1
law 30821
subst 30812 30813 0 30820 30822
gen 30823
mp 57 30810 30824
intro 30825
* 1 176
= 30827 1
imp 52 30828
all 30829
* 1 1
= 30831 1
ind 52
mul0 1
law 30834
mp 30832 30833 30835
* 1 9
= 30837 0
+ 470 1
= 30839 0
add0 51
law 30841
subst 30840 51 1 370 30842
mulS 1 0
law 30844
subst 30838 996 1 30843 30845
intro 30846
gen 30847
mp 30830 30836 30848
mp 53 30826 30849
intro 30850
= 105 28
imp 30852 28182
= 120 11
imp 30854 2526
all 30855
spec 43 20 370
spec 30856 8 30857
spec 30853 0 30858
= 127 0
= 29776 0
spec 17 8 29317
subst 30861 16 11 30862 370
subst 30860 45 11 30863 29819
mp 39 30859 30864
intro 30865
gen 30866
gen 30867
gen 30868
mp 50 30851 30869
intro 30870
= 2395 29667
imp 30872 40
imp 41 30873
all 30874
= 3843 2
imp 30876 96
ind 41
subst 30465 2 0 1057 370
subst 211 3843 0 30879 29687
intro 30880
mp 30877 30878 30881
= 29771 12
inj 28 11
law 30884
subst 2404 29667 12 30619 370
addS 20 0
law 30887
subst 2403 2395 29771 30888 2560
subst 29774 2395 12 30886 30889
mp 30883 30885 30890
mp 39 370 30891
intro 30892
intro 30893
gen 30894
mp 30875 30882 30895
gen 30896
gen 30897
mp 44 30871 30898
intro 30899
+ 104 21
= 30901 0
+ 212 8
= 30903 0
+ 29339 0
+ 29340 0
+ 20 105
= 30906 30907
spec 30263 20 30264
spec 30908 0 30909
= 30903 16
spec 29787 8 29788
refl 22
law 30913
subst 30911 21 29339 30912 30914
subst 30904 30905 34 30910 30915
= 0 30903
+ 104 28
= 2323 30918
= 30393 30304
all 30920
spec 26 20 370
spec 30921 8 30922
spec 30919 0 30923
subst 30917 22 23 30924 30914
subst 30902 22 34 30916 30925
gen 30926
gen 30927
gen 30928
mp 38 30900 30929
intro 30930
+ 20 16
+ 127 20
= 0 30933
spec 30921 0 30922
spec 30262 8 30935
refl 29
law 30937
subst 30934 29 30932 30936 30938
= 30901 105
refl 23
law 30941
subst 30940 11 16 29697 30942
subst 30902 30932 29 30939 30943
subst 30904 23 29 30944 30924
gen 30945
gen 30946
gen 30947
mp 33 30931 30948
intro 30949
+ 21 176
+ 20 29667
= 30951 30952
imp 24 30953
all 30954
+ 11 1
+ 8 2
= 30956 30957
ind 24
+ 21 1
= 30960 0
= 21 28
= 0 3843
refl 2
law 30964
subst 30963 2 0 1057 30965
refl 11
law 30967
subst 30962 0 2 30966 30968
add0 11
law 30970
subst 30961 11 30957 30969 30971
mp 30958 30959 30972
+ 212 9
= 30974 0
s 22
s 30903
= 30977 0
s 23
s 30901
= 30980 0
+ 20 12
+ 104 30569
= 30983 105
= 0 29680
subst 30985 29667 12 30619 29744
refl 30982
law 30987
subst 30984 12 29667 30986 30988
= 0 30983
addS 20 11
law 30991
subst 30990 30982 30979 30992 30988
subst 30981 30982 30952 30989 30993
= 30977 176
refl 30976
law 30996
subst 30995 22 23 370 30997
subst 30978 30979 30952 30994 30998
addS 21 0
law 31000
subst 30975 30976 30952 30999 31001
intro 31002
gen 31003
mp 30955 30973 31004
gen 31005
gen 31006
mp 27 30950 31007
intro 31008
+ 176 8
= 29667 31010
imp 17 31011
all 31012
= 2 5
ind 17
= 0 409
refl 5
law 31017
subst 31016 5 0 29302 31018
subst 30463 0 5 31019 1057
mp 31014 31015 31020
= 30569 0
s 16
+ 9 20
= 0 31024
spec 14 0 370
spec 13 8 31026
refl 31010
law 31028
subst 31025 31010 31023 31027 31029
= 30569 176
refl 12
law 31032
subst 31031 11 16 370 31033
subst 31022 31023 31010 31030 31034
subst 29681 12 31010 31035 30619
intro 31036
gen 31037
mp 31013 31021 31038
gen 31039
mp 19 31009 31040
intro 31041
+ 9 176
s 29667
= 31043 31044
imp 13 31045
all 31046
+ 176 1
= 31048 29322
ind 13
+ 9 1
= 31051 0
subst 29622 0 2 30966 29644
add0 176
law 31054
subst 31052 176 29322 31053 31055
mp 31049 31050 31056
+ 151 9
= 31058 0
s 10
s 29682
= 31061 0
s 12
s 30569
= 31064 176
refl 31063
law 31066
subst 31065 12 29667 30986 31067
= 31061 176
refl 31060
law 31070
subst 31069 10 12 370 31071
subst 31062 31063 31044 31068 31072
addS 9 0
law 31074
subst 31059 31060 31044 31073 31075
intro 31076
gen 31077
mp 31047 31057 31078
gen 31079
mp 15 31042 31080
intro 31081
+ 1 176
= 31083 176
imp 6 31084
all 31085
ind 6
mp 643 31087 1063
+ 1 9
= 31089 0
= 410 176
refl 461
law 31092
subst 31091 5 0 370 31093
addS 1 0
law 31095
subst 31090 461 176 31094 31096
intro 31097
gen 31098
mp 31086 31088 31099
mp 7 31082 31100
intro 31101
gen 1057
mp 4 31102 31103"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((n2 + n9) = n3) → False)) → False) → ((n0 = (Nat.succ n1)) → (((∀ n9 : Nat, ((((Nat.succ n3) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n3) + n9) = n1) → False)) → False) → (((n3 + n4) = n0) → (((n3 + n5) = n1) → (((((n0 = 0) → (n7 = (n4 + n2))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n7) = (n4 + n2)) → False)) → False) → False)) → False)) → False)) → False) → (((((n1 = 0) → (n8 = (n5 + n2))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n1) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → (((∀ n9 : Nat, ((((n1 * n9) + n8) = (n5 + n2)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, (((n0 + n9) = (n7 + n1)) → False)) → False) → ((n0 + n6) = (n7 + n1))) → ((((∀ n9 : Nat, ((((n7 + n1) + n9) = n0) → False)) → False) → (n6 = 0)) → False)) → False) → (n8 = n6))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, ((n2 + n9) = n3)) → ((n0 = (Nat.succ n1)) → ((∃ n9 : Nat, (((Nat.succ n3) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n3) + n9) = n1)) → (((n3 + n4) = n0) → (((n3 + n5) = n1) → ((((n0 = 0) → (n7 = (n4 + n2))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n7) = (n4 + n2)))))) → ((((n1 = 0) → (n8 = (n5 + n2))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n1)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) ∧ (∃ n9 : Nat, (((n1 * n9) + n8) = (n5 + n2)))))) → ((((∃ n9 : Nat, ((n0 + n9) = (n7 + n1))) → ((n0 + n6) = (n7 + n1))) ∧ ((∃ n9 : Nat, (((n7 + n1) + n9) = n0)) → (n6 = 0))) → (n8 = n6))))))))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace Replay
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Replay
