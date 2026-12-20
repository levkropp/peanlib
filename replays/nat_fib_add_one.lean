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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
s 1
+ 5 0
v n1
* 5 7
s 8
= 6 9
imp 10 3
all 11
imp 12 3
v n2
* 0 9
+ 15 1
= 14 16
imp 17 3
all 18
imp 19 3
imp 20 3
imp 13 21
imp 22 3
s 5
+ 24 0
* 24 7
s 26
= 25 27
imp 28 3
all 29
imp 30 3
* 0 27
+ 32 5
= 14 33
imp 34 3
all 35
imp 36 3
imp 37 3
imp 31 38
imp 39 3
v n3
s 41
s 42
+ 43 0
v n10
+ 45 5
= 44 46
imp 47 3
all 48
imp 49 3
s 14
+ 51 0
v n4
* 42 53
s 54
= 52 55
imp 56 3
all 57
imp 58 3
v n5
* 0 55
+ 61 14
= 60 62
imp 63 3
all 64
imp 65 3
imp 66 3
imp 59 67
imp 68 3
s 7
+ 70 0
* 43 53
s 72
= 71 73
imp 74 3
all 75
imp 76 3
* 0 73
+ 78 7
= 60 79
imp 80 3
all 81
imp 82 3
imp 83 3
imp 77 84
imp 85 3
+ 14 7
s 87
+ 88 0
s 43
* 90 53
s 91
= 89 92
imp 93 3
all 94
imp 95 3
* 0 92
+ 97 87
= 60 98
imp 99 3
all 100
imp 101 3
imp 102 3
imp 96 103
imp 104 3
imp 86 105
imp 69 106
imp 50 107
all 108
all 109
all 110
v n6
s 112
+ 113 0
v n7
+ 115 5
s 116
* 117 7
s 118
= 114 119
imp 120 3
all 121
imp 122 3
* 0 119
+ 124 112
= 14 125
imp 126 3
all 127
imp 128 3
imp 129 3
imp 123 130
imp 131 3
imp 132 3
imp 111 133
imp 134 3
imp 135 3
imp 40 136
imp 137 3
imp 138 3
imp 23 139
imp 140 3
imp 141 3
all 142
imp 143 3
imp 144 3
all 145
imp 146 3
= 6 60
imp 148 3
all 149
imp 150 3
+ 5 14
= 152 53
imp 151 153
+ 60 0
= 155 5
imp 156 3
all 157
imp 158 3
= 14 1
imp 159 160
imp 161 3
imp 154 162
imp 163 3
v n8
= 44 165
imp 166 3
all 167
imp 168 3
imp 169 107
all 170
all 171
all 172
s 53
+ 174 0
s 60
* 176 7
s 177
= 175 178
imp 179 3
all 180
imp 181 3
* 0 178
+ 183 53
= 14 184
imp 185 3
all 186
imp 187 3
imp 188 3
imp 182 189
imp 190 3
imp 191 3
imp 173 192
imp 193 3
imp 194 3
imp 40 195
imp 196 3
imp 197 3
imp 23 198
imp 199 3
imp 200 3
all 201
imp 202 3
imp 203 3
all 204
imp 205 3
= 44 45
imp 207 3
all 208
imp 209 3
imp 210 107
all 211
all 212
all 213
+ 42 0
s 115
* 216 7
s 217
= 215 218
imp 219 3
all 220
imp 221 3
* 0 218
+ 223 41
= 14 224
imp 225 3
all 226
imp 227 3
imp 228 3
imp 222 229
imp 230 3
imp 231 3
imp 214 232
imp 233 3
imp 234 3
imp 40 235
imp 236 3
imp 237 3
imp 23 238
imp 239 3
imp 240 3
all 241
imp 242 3
imp 243 3
all 244
imp 245 3
+ 7 0
= 41 247
imp 246 248
imp 206 249
imp 164 250
imp 147 251
all 252
all 253
all 254
all 255
imp 4 256
all 257"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
s 127
+ 223 1
v n5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 223 5
+ 231 112
= 232 225
* 223 1
+ 234 17
= 235 225
imp 236 204
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 112
= 169 246
imp 247 89
all 248
imp 249 89
* 246 1
+ 251 17
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 250 257
imp 258 89
= 7 246
imp 260 89
all 261
imp 262 89
+ 251 5
= 264 127
imp 265 89
all 266
imp 267 89
imp 268 89
imp 263 269
imp 270 89
imp 271 104
imp 259 272
all 273
all 274
all 275
all 276
* 168 112
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 127 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
* 279 1
+ 293 5
= 294 127
imp 295 89
all 296
imp 297 89
imp 298 89
imp 283 299
imp 300 89
imp 292 301
all 302
all 303
all 304
all 305
* 246 127
s 307
= 169 308
imp 309 89
all 310
imp 311 89
* 1 308
+ 313 17
= 225 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 312 319
imp 320 89
= 7 308
imp 322 89
all 323
imp 324 89
+ 313 5
= 225 326
imp 327 89
all 328
imp 329 89
imp 330 89
imp 325 331
imp 332 89
imp 333 104
imp 321 334
all 335
all 336
all 337
all 338
all 339
+ 51 1
* 51 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 0
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
s 51
+ 357 1
* 357 5
s 359
= 358 360
imp 361 89
all 362
imp 363 89
* 1 360
+ 365 51
= 17 366
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
s 246
+ 374 1
= 375 0
imp 376 89
all 377
imp 378 89
* 374 127
s 380
= 7 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 5
= 225 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
s 18
+ 395 1
s 374
* 397 127
s 398
= 396 399
imp 400 89
all 401
imp 402 89
* 1 399
+ 404 18
= 225 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 403 410
imp 411 89
imp 394 412
imp 321 413
imp 379 414
all 415
all 416
all 417
+ 246 1
= 419 343
imp 420 89
all 421
imp 422 89
+ 348 112
= 17 424
imp 425 89
all 426
imp 427 89
imp 428 89
imp 423 429
imp 430 89
imp 431 89
imp 418 432
imp 433 89
imp 434 89
imp 373 435
imp 436 89
imp 437 89
imp 356 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
imp 446 191
all 447
= 375 51
imp 449 89
all 450
imp 451 89
imp 452 414
all 453
all 454
all 455
= 419 360
imp 457 89
all 458
imp 459 89
+ 365 112
= 17 461
imp 462 89
all 463
imp 464 89
imp 465 89
imp 460 466
imp 467 89
imp 468 89
imp 456 469
imp 470 89
imp 471 89
imp 373 472
imp 473 89
imp 474 89
imp 356 475
imp 476 89
imp 477 89
all 478
imp 479 89
imp 480 89
all 481
imp 482 89
= 1 51
imp 483 484
all 485
= 341 6
imp 487 89
all 488
imp 489 89
all 490
= 264 17
imp 492 89
all 493
imp 494 89
imp 495 89
imp 263 496
imp 497 89
imp 498 89
all 499
imp 500 89
all 501
all 502
imp 301 292
all 504
all 505
all 506
all 507
imp 292 89
all 509
imp 510 89
all 511
all 512
all 513
v n7
s 515
s 516
= 375 517
imp 518 89
all 519
imp 520 89
imp 521 414
all 522
all 523
all 524
s 223
s 526
* 527 5
s 528
= 419 529
imp 530 89
all 531
imp 532 89
* 1 529
+ 534 112
= 17 535
imp 536 89
all 537
imp 538 89
imp 539 89
imp 533 540
imp 541 89
imp 542 89
imp 525 543
imp 544 89
imp 545 89
imp 373 546
imp 547 89
imp 548 89
imp 356 549
imp 550 89
imp 551 89
all 552
imp 553 89
imp 554 89
all 555
imp 556 89
v n9
= 375 558
imp 559 89
all 560
imp 561 89
imp 562 414
all 563
all 564
all 565
v n6
s 567
* 568 5
s 569
= 224 570
imp 571 89
all 572
imp 573 89
* 1 570
+ 575 127
= 17 576
imp 577 89
all 578
imp 579 89
imp 580 89
imp 574 581
imp 582 89
imp 583 89
imp 566 584
imp 585 89
imp 586 89
imp 373 587
imp 588 89
imp 589 89
imp 356 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
s 558
= 375 599
imp 600 89
all 601
imp 602 89
imp 603 414
all 604
all 605
all 606
s 568
* 608 5
s 609
= 419 610
imp 611 89
all 612
imp 613 89
* 1 610
+ 615 112
= 17 616
imp 617 89
all 618
imp 619 89
imp 620 89
imp 614 621
imp 622 89
imp 623 89
imp 607 624
imp 625 89
imp 626 89
imp 373 627
imp 628 89
imp 629 89
imp 356 630
imp 631 89
imp 632 89
all 633
imp 634 89
imp 635 89
all 636
imp 637 89
= 17 8
imp 639 89
imp 638 640
imp 641 89
imp 642 89
imp 598 643
imp 644 89
imp 645 89
all 646
imp 647 89
imp 648 89
all 649
imp 650 89
imp 557 651
all 652
all 653
v n8
= 375 655
imp 656 89
all 657
imp 658 89
imp 659 414
all 660
all 661
all 662
* 226 5
s 664
= 224 665
imp 666 89
all 667
imp 668 89
* 1 665
+ 670 127
= 17 671
imp 672 89
all 673
imp 674 89
imp 675 89
imp 669 676
imp 677 89
imp 678 89
imp 663 679
imp 680 89
imp 681 89
imp 373 682
imp 683 89
imp 684 89
imp 356 685
imp 686 89
imp 687 89
all 688
imp 689 89
imp 690 89
all 691
imp 692 89
= 419 665
imp 694 89
all 695
imp 696 89
+ 670 112
= 17 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 697 703
imp 704 89
imp 705 89
imp 663 706
imp 707 89
imp 708 89
imp 373 709
imp 710 89
imp 711 89
imp 356 712
imp 713 89
imp 714 89
all 715
imp 716 89
imp 717 89
all 718
imp 719 89
imp 720 104
imp 693 721
all 722
all 723
s 655
= 375 725
imp 726 89
all 727
imp 728 89
imp 729 414
all 730
all 731
all 732
s 226
* 734 5
s 735
= 224 736
imp 737 89
all 738
imp 739 89
* 1 736
+ 741 127
= 17 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 740 747
imp 748 89
imp 749 89
imp 733 750
imp 751 89
imp 752 89
imp 373 753
imp 754 89
imp 755 89
imp 356 756
imp 757 89
imp 758 89
all 759
imp 760 89
imp 761 89
all 762
imp 763 89
= 419 736
imp 765 89
all 766
imp 767 89
+ 741 112
= 17 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 768 774
imp 775 89
imp 776 89
imp 733 777
imp 778 89
imp 779 89
imp 373 780
imp 781 89
imp 782 89
imp 356 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 788 89
all 789
imp 790 89
imp 791 104
imp 764 792
all 793
all 794
imp 795 89
imp 724 796
imp 797 89
all 798
all 724
= 341 17
imp 801 89
all 802
imp 803 89
= 341 5
imp 805 89
all 806
imp 807 89
= 341 69
imp 809 89
all 810
imp 811 89
imp 808 812
imp 804 813
all 814
all 815
* 112 1
= 817 17
imp 818 89
all 819
imp 820 89
= 817 69
imp 822 89
all 823
imp 824 89
imp 821 825
all 826
all 827
all 828
imp 173 108
all 830
all 831
= 25 69
imp 833 89
all 834
imp 835 89
imp 808 836
all 837
all 838
= 8 112
imp 840 89
all 841
imp 842 89
= 59 17
imp 844 89
all 845
imp 846 89
imp 843 847
imp 808 848
all 849
imp 121 89
imp 850 851
imp 852 89
imp 853 89
imp 808 854
imp 855 89
imp 856 89
all 857
imp 858 89
all 859
all 860
imp 808 197
all 862
* 5 5
* 5 864
s 865
= 58 866
imp 867 89
all 868
imp 869 89
imp 808 870
all 871
* 112 17
* 873 59
* 148 70
= 874 875
all 876
all 877
all 878
all 879
= 341 127
imp 881 89
all 882
imp 883 89
= 8 127
imp 885 89
all 886
imp 887 89
= 59 225
imp 889 89
all 890
imp 891 89
imp 888 892
imp 808 893
all 894
= 25 112
imp 896 89
all 897
imp 898 89
* 168 225
s 900
* 901 5
* 246 225
s 903
* 904 1
s 905
= 902 906
imp 907 89
all 908
imp 909 89
imp 910 89
all 911
imp 912 89
imp 219 913
imp 899 914
imp 895 915
imp 884 916
all 917
all 918
all 919
all 920
s 70
* 5 922
+ 923 1
* 17 924
s 925
s 69
* 927 922
= 926 928
all 929
all 930
all 931
= 59 112
imp 933 89
all 934
imp 935 89
imp 204 936
imp 808 937
all 938
= 7 112
imp 940 89
all 941
imp 942 89
* 6 127
s 944
* 945 1
* 308 17
s 947
= 946 948
imp 949 89
all 950
imp 951 89
imp 943 952
all 953
imp 954 89
all 955
imp 956 89
imp 939 957
imp 804 958
all 959
all 960
s 251
+ 873 5
* 962 963
+ 17 964
* 1 963
+ 966 17
* 967 246
+ 968 5
= 965 969
all 970
all 971
all 972
all 973
* 308 1
= 975 5
imp 976 89
all 977
imp 978 89
+ 225 5
= 980 314
imp 981 89
all 982
imp 983 89
imp 984 89
imp 312 985
imp 986 89
imp 979 987
imp 321 988
all 989
all 990
all 991
all 992
all 993
= 341 112
imp 995 89
all 996
imp 997 89
= 59 127
imp 999 89
all 1000
imp 1001 89
imp 843 1002
imp 808 1003
all 1004
= 5 314
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 312 1010
imp 1011 89
= 169 225
imp 1013 89
all 1014
imp 1015 89
* 168 567
s 1017
= 7 1018
imp 1019 89
all 1020
imp 1021 89
* 1 1018
+ 1023 5
= 515 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
imp 1022 1029
imp 1030 89
= 112 1024
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
imp 1022 1036
imp 1037 89
imp 1031 1038
imp 1016 1039
all 1040
all 1041
imp 1042 89
imp 1012 1043
imp 1044 89
imp 1045 89
all 1046
imp 1047 89
imp 843 1048
imp 1005 1049
imp 998 1050
all 1051
all 1052
all 1053
all 1054
imp 292 888
all 1056
all 1057
all 1058
all 1059
= 128 5
imp 1061 89
all 1062
imp 1063 89
* 168 127
s 1065
= 7 1066
imp 1067 89
all 1068
imp 1069 89
* 1 1066
+ 1071 5
= 112 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1070 1077
imp 1078 89
imp 1031 1079
imp 1016 1080
all 1081
all 1082
imp 1083 89
all 1084
imp 1085 89
imp 1064 1086
imp 850 1087
imp 808 1088
all 1089
all 1090
all 1091
all 1092
s 231
= 419 1094
imp 1095 89
all 1096
imp 1097 89
* 1 1094
+ 1099 112
= 17 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1098 1105
imp 1106 89
= 169 567
imp 1108 89
all 1109
imp 1110 89
* 168 515
s 1112
= 7 1113
imp 1114 89
all 1115
imp 1116 89
* 1 1113
+ 1118 5
= 655 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
imp 1117 1124
imp 1125 89
imp 1126 292
imp 1111 1127
all 1128
all 1129
imp 1130 89
imp 1107 1131
imp 1132 89
imp 1133 89
all 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
all 1139
all 1140
all 1141
all 1142
* 168 655
s 1144
= 7 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 5
= 558 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 1031
imp 1016 1159
all 1160
all 1161
= 169 112
imp 1163 89
all 1164
imp 1165 89
= 225 1072
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1070 1171
imp 1172 89
imp 1173 1031
imp 1166 1174
imp 1162 1175
all 1176
all 1177
all 1178
all 1179
all 1180
all 1181
all 1182
= 375 516
imp 1184 89
all 1185
imp 1186 89
imp 1187 414
all 1188
all 1189
all 1190
* 526 5
s 1192
= 419 1193
imp 1194 89
all 1195
imp 1196 89
* 1 1193
+ 1198 112
= 17 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
imp 1197 1204
imp 1205 89
imp 1206 89
imp 1191 1207
imp 1208 89
imp 1209 89
imp 373 1210
imp 1211 89
imp 1212 89
imp 356 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
s 725
= 375 1222
imp 1223 89
all 1224
imp 1225 89
imp 1226 414
all 1227
all 1228
all 1229
+ 112 127
s 1231
+ 1232 1
s 734
* 1234 5
s 1235
= 1233 1236
imp 1237 89
all 1238
imp 1239 89
* 1 1236
+ 1241 1231
= 17 1242
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
imp 1240 1247
imp 1248 89
imp 1249 89
imp 1230 1250
imp 1251 89
imp 1252 89
imp 373 1253
imp 1254 89
imp 1255 89
imp 356 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 720 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1221 1270
all 1271
all 1272
+ 127 112
s 1274
+ 1275 1
= 1276 1236
imp 1277 89
all 1278
imp 1279 89
+ 1241 1274
= 17 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 1230 1289
imp 1290 89
imp 1291 89
imp 373 1292
imp 1293 89
imp 1294 89
imp 356 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
imp 1300 89
all 1301
imp 1302 89
imp 791 1303
imp 693 1304
all 1305
all 1306
all 1307
+ 226 1
= 1309 570
imp 1310 89
all 1311
imp 1312 89
+ 575 225
= 17 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 1321 89
imp 566 1322
imp 1323 89
imp 1324 89
imp 373 1325
imp 1326 89
imp 1327 89
imp 356 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
= 224 610
imp 1337 89
all 1338
imp 1339 89
+ 615 127
= 17 1341
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 607 1349
imp 1350 89
imp 1351 89
imp 373 1352
imp 1353 89
imp 1354 89
imp 356 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
s 599
= 375 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 414
all 1369
all 1370
all 1371
s 608
* 1373 5
s 1374
= 419 1375
imp 1376 89
all 1377
imp 1378 89
* 1 1375
+ 1380 112
= 17 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1379 1386
imp 1387 89
imp 1388 89
imp 1372 1389
imp 1390 89
imp 1391 89
imp 373 1392
imp 1393 89
imp 1394 89
imp 356 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
all 1401
imp 1402 89
= 1 18
imp 1403 1404
imp 1363 1405
imp 1336 1406
all 1407
all 1408
all 1409
all 1410
+ 568 1
= 1412 1236
imp 1413 89
all 1414
imp 1415 89
+ 1241 567
= 17 1417
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
imp 1416 1422
imp 1423 89
imp 1424 89
imp 1230 1425
imp 1426 89
imp 1427 89
imp 373 1428
imp 1429 89
imp 1430 89
imp 356 1431
imp 1432 89
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
v n10
= 375 1440
imp 1441 89
all 1442
imp 1443 89
imp 1444 414
all 1445
all 1446
all 1447
* 516 5
s 1449
= 1412 1450
imp 1451 89
all 1452
imp 1453 89
* 1 1450
+ 1455 567
= 17 1456
imp 1457 89
all 1458
imp 1459 89
imp 1460 89
imp 1454 1461
imp 1462 89
imp 1463 89
imp 1448 1464
imp 1465 89
imp 1466 89
imp 373 1467
imp 1468 89
imp 1469 89
imp 356 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
s 1440
= 375 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 414
all 1484
all 1485
all 1486
* 517 5
s 1488
= 224 1489
imp 1490 89
all 1491
imp 1492 89
* 1 1489
+ 1494 127
= 17 1495
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
imp 1493 1500
imp 1501 89
imp 1502 89
imp 1487 1503
imp 1504 89
imp 1505 89
imp 373 1506
imp 1507 89
imp 1508 89
imp 356 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
s 1479
= 375 1518
imp 1519 89
all 1520
imp 1521 89
imp 1522 414
all 1523
all 1524
all 1525
s 517
* 1527 5
s 1528
= 419 1529
imp 1530 89
all 1531
imp 1532 89
* 1 1529
+ 1534 112
= 17 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1533 1540
imp 1541 89
imp 1542 89
imp 1526 1543
imp 1544 89
imp 1545 89
imp 373 1546
imp 1547 89
imp 1548 89
imp 356 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
= 1 135
imp 1557 1558
imp 1517 1559
imp 1478 1560
all 1561
v n11
= 375 1563
imp 1564 89
all 1565
imp 1566 89
imp 1567 414
all 1568
all 1569
all 1570
* 725 5
s 1572
= 1309 1573
imp 1574 89
all 1575
imp 1576 89
* 1 1573
+ 1578 225
= 17 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1577 1584
imp 1585 89
imp 1586 89
imp 1571 1587
imp 1588 89
imp 1589 89
imp 373 1590
imp 1591 89
imp 1592 89
imp 356 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
s 1563
= 375 1602
imp 1603 89
all 1604
imp 1605 89
imp 1606 414
all 1607
all 1608
all 1609
* 1222 5
s 1611
= 224 1612
imp 1613 89
all 1614
imp 1615 89
* 1 1612
+ 1617 127
= 17 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1616 1623
imp 1624 89
imp 1625 89
imp 1610 1626
imp 1627 89
imp 1628 89
imp 373 1629
imp 1630 89
imp 1631 89
imp 356 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
s 1602
= 375 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 414
all 1646
all 1647
all 1648
s 1222
* 1650 5
s 1651
= 419 1652
imp 1653 89
all 1654
imp 1655 89
* 1 1652
+ 1657 112
= 17 1658
imp 1659 89
all 1660
imp 1661 89
imp 1662 89
imp 1656 1663
imp 1664 89
imp 1665 89
imp 1649 1666
imp 1667 89
imp 1668 89
imp 373 1669
imp 1670 89
imp 1671 89
imp 356 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 1404
imp 1640 1681
imp 1601 1682
all 1683
all 1684
hyp
spec 1410 17 1686
spec 1685 5 1687
spec 1562 1 1688
spec 1407 112 1689
mp 693 1690 1686
= 375 567
imp 1692 89
all 1693
imp 1694 89
imp 1695 414
all 1696
all 1697
all 1698
* 246 5
s 1700
= 224 1701
imp 1702 89
all 1703
imp 1704 89
* 1 1701
+ 1706 127
= 17 1707
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
imp 1705 1712
imp 1713 89
imp 1714 89
imp 1699 1715
imp 1716 89
imp 1717 89
imp 373 1718
imp 1719 89
imp 1720 89
imp 356 1721
imp 1722 89
imp 1723 89
all 1724
imp 1725 89
imp 1726 89
all 1727
imp 1728 89
= 1 246
= 246 1
+ 51 17
= 341 225
imp 1733 89
all 1734
imp 1735 89
= 1732 127
imp 1736 1737
+ 225 1
= 1739 51
imp 1740 89
all 1741
imp 1742 89
= 17 0
imp 1743 1744
imp 1745 89
imp 1738 1746
mp 1738 1686 1686
intro 1748
intro 1749
mp 1747 1686 1750
intro 1751
dne 1752
= 0 127
imp 1754 89
= 2 225
imp 1756 89
all 1757
imp 1758 89
= 0 1
imp 1760 89
imp 1761 808
imp 97 1762
spec 210 0 1686
spec 1763 127 1764
spec 97 127 1686
mp 1759 1765 1766
= 127 0
refl 0
law 1769
subst 191 0 127 1686 1770
mp 1768 1686 1771
intro 1772
mp 1755 1767 1773
mp 1736 1753 1774
+ 17 51
+ 1 112
= 113 1777
spec 15 17 1686
spec 1778 51 1779
+ 112 51
= 1 1781
= 1781 1
+ 17 0
s 1784
+ 112 0
s 1786
= 1787 193
add0 17
law 1789
refl 1785
law 1791
subst 1788 1784 17 1790 1792
addS 17 0
law 1794
subst 1783 1785 168 1793 1795
refl 1776
law 1797
subst 1782 1776 168 1796 1798
subst 1731 1776 1732 1780 1799
subst 1731 1732 127 1775 1800
refl 168
law 1802
subst 1730 168 127 1801 1803
subst 1729 127 168 1804 1686
mp 791 1691 1805
+ 516 1
= 1807 1701
imp 1808 89
all 1809
imp 1810 89
+ 1706 515
= 17 1812
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
imp 1811 1817
imp 1818 89
imp 1819 89
imp 1699 1820
imp 1821 89
imp 1822 89
imp 373 1823
imp 1824 89
imp 1825 89
imp 356 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
+ 127 51
s 168
+ 225 51
= 1837 1
= 226 193
refl 223
law 1840
subst 1839 127 168 1804 1841
+ 51 127
= 1 226
= 226 1
+ 1 225
= 1739 1846
spec 15 127 1686
spec 1847 51 1848
= 1 1837
+ 127 0
s 1851
+ 225 0
s 1853
= 1854 193
add0 127
law 1856
refl 1852
law 1858
subst 1855 1851 127 1857 1859
addS 127 0
law 1861
subst 1838 1852 223 1860 1862
refl 1835
law 1864
subst 1850 1835 223 1863 1865
subst 1845 1835 1843 1849 1866
subst 1844 223 1843 1867 1841
subst 1838 1843 223 1868 1849
subst 1838 223 1836 1842 1869
subst 1834 1835 1836 1870 1686
mp 1439 1806 1871
intro 1872
intro 1873
intro 1874
intro 1875
gen 1876
gen 1877
gen 1878
gen 1879
intro 1880
gen 1881
intro 1882
+ 225 127
s 1884
+ 1885 1
= 1886 1375
imp 1887 89
all 1888
imp 1889 89
+ 1380 1884
= 17 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1890 1896
imp 1897 89
imp 1898 89
imp 1372 1899
imp 1900 89
imp 1901 89
imp 373 1902
imp 1903 89
imp 1904 89
imp 356 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
= 224 1529
imp 1914 89
all 1915
imp 1916 89
+ 1534 127
= 17 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1917 1923
imp 1924 89
imp 1925 89
imp 1526 1926
imp 1927 89
imp 1928 89
imp 373 1929
imp 1930 89
imp 1931 89
imp 356 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1557 104
imp 1940 1941
= 224 1652
imp 1943 89
all 1944
imp 1945 89
+ 1657 127
= 17 1947
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
imp 1946 1952
imp 1953 89
imp 1954 89
imp 1649 1955
imp 1956 89
imp 1957 89
imp 373 1958
imp 1959 89
imp 1960 89
imp 356 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1680 104
imp 1969 1970
all 1971
spec 724 374 1686
spec 1972 1 1973
spec 1942 18 1974
mp 1403 1975 1686
= 419 1489
imp 1977 89
all 1978
imp 1979 89
+ 1494 112
= 17 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1980 1986
imp 1987 89
imp 1988 89
imp 1487 1989
imp 1990 89
imp 1991 89
imp 373 1992
imp 1993 89
imp 1994 89
imp 356 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
+ 567 112
s 2004
+ 2005 1
= 2006 1529
imp 2007 89
all 2008
imp 2009 89
+ 1534 2004
= 17 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2010 2016
imp 2017 89
imp 2018 89
imp 1526 2019
imp 2020 89
imp 2021 89
imp 373 2022
imp 2023 89
imp 2024 89
imp 356 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2003 2033
imp 1478 2034
= 224 1573
imp 2036 89
all 2037
imp 2038 89
+ 1578 127
= 17 2040
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
imp 2039 2045
imp 2046 89
imp 2047 89
imp 1571 2048
imp 2049 89
imp 2050 89
imp 373 2051
imp 2052 89
imp 2053 89
imp 356 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
= 419 1612
imp 2063 89
all 2064
imp 2065 89
+ 1617 112
= 17 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2066 2072
imp 2073 89
imp 2074 89
imp 1610 2075
imp 2076 89
imp 2077 89
imp 373 2078
imp 2079 89
imp 2080 89
imp 356 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
= 1276 1652
imp 2090 89
all 2091
imp 2092 89
+ 1657 1274
= 17 2094
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
imp 2093 2099
imp 2100 89
imp 2101 89
imp 1649 2102
imp 2103 89
imp 2104 89
imp 373 2105
imp 2106 89
imp 2107 89
imp 356 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2089 2116
imp 2062 2117
all 2118
spec 1307 112 1686
spec 2119 17 2120
spec 2035 5 2121
mp 1336 2122 1686
mp 1363 2123 1686
mp 1913 1976 2124
intro 2125
intro 2126
intro 2127
gen 2128
gen 2129
gen 2130
gen 2131
mp 1411 1883 2132
intro 2133
= 419 570
imp 2135 89
all 2136
imp 2137 89
+ 575 112
= 17 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 89
imp 566 2147
imp 2148 89
imp 2149 89
imp 373 2150
imp 2151 89
imp 2152 89
imp 356 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
= 1233 1375
imp 2162 89
all 2163
imp 2164 89
+ 1380 1231
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2165 2171
imp 2172 89
imp 2173 89
imp 1372 2174
imp 2175 89
imp 2176 89
imp 373 2177
imp 2178 89
imp 2179 89
imp 356 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
imp 2161 2189
imp 2190 89
imp 2191 89
all 2192
= 419 1450
imp 2194 89
all 2195
imp 2196 89
+ 1455 112
= 17 2198
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
imp 2197 2203
imp 2204 89
imp 2205 89
imp 1448 2206
imp 2207 89
imp 2208 89
imp 373 2209
imp 2210 89
imp 2211 89
imp 356 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
= 1233 1529
imp 2221 89
all 2222
imp 2223 89
+ 1534 1231
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2224 2230
imp 2231 89
imp 2232 89
imp 1526 2233
imp 2234 89
imp 2235 89
imp 373 2236
imp 2237 89
imp 2238 89
imp 356 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2220 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 638 2253
spec 1272 17 1686
spec 2254 1 2255
mp 791 2256 1686
+ 112 225
s 2258
+ 2259 1
= 2260 1529
imp 2261 89
all 2262
imp 2263 89
+ 1534 2258
= 17 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2264 2270
imp 2271 89
imp 2272 89
imp 1526 2273
imp 2274 89
imp 2275 89
imp 373 2276
imp 2277 89
imp 2278 89
imp 356 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
= 224 1450
imp 2288 89
all 2289
imp 2290 89
+ 1455 127
= 17 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2298 89
imp 2299 89
imp 1448 2300
imp 2301 89
imp 2302 89
imp 373 2303
imp 2304 89
imp 2305 89
imp 356 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2220 104
imp 2314 2315
= 419 1573
imp 2317 89
all 2318
imp 2319 89
+ 1578 112
= 17 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2320 2326
imp 2327 89
imp 2328 89
imp 1571 2329
imp 2330 89
imp 2331 89
imp 373 2332
imp 2333 89
imp 2334 89
imp 356 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
all 2341
imp 2342 89
imp 2343 104
imp 2062 2344
all 2345
spec 724 112 1686
spec 2346 1 2347
spec 2316 17 2348
mp 2161 1686 1686
intro 2350
intro 2351
mp 2190 1686 2352
intro 2353
dne 2354
mp 2161 2349 2355
mp 1336 2356 1686
mp 2188 1686 1686
intro 2358
intro 2359
mp 2190 1686 2360
intro 2361
dne 2362
subst 2287 1 17 2357 2363
mp 1913 1686 2364
intro 2365
gen 2366
mp 2193 2257 2367
intro 2368
dne 2369
intro 2370
intro 2371
gen 2372
gen 2373
gen 2374
mp 1308 2134 2375
intro 2376
= 2260 1375
imp 2378 89
all 2379
imp 2380 89
+ 1380 2258
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2381 2387
imp 2388 89
imp 2389 89
imp 1372 2390
imp 2391 89
imp 2392 89
imp 373 2393
imp 2394 89
imp 2395 89
imp 356 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
imp 2161 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
+ 112 567
s 2411
+ 2412 1
= 2413 1529
imp 2414 89
all 2415
imp 2416 89
+ 1534 2411
= 17 2418
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
imp 2417 2423
imp 2424 89
imp 2425 89
imp 1526 2426
imp 2427 89
imp 2428 89
imp 373 2429
imp 2430 89
imp 2431 89
imp 356 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2220 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
* 226 17
s 2447
= 7 2448
imp 2449 89
all 2450
imp 2451 89
* 1 2448
+ 2453 5
= 112 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
imp 2452 2459
imp 2460 89
imp 2461 89
all 2462
= 225 285
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 283 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
all 2473
spec 513 5 1686
spec 2474 1 2475
spec 511 112 2476
+ 112 515
s 2478
+ 2479 1
= 2480 1652
imp 2481 89
all 2482
imp 2483 89
+ 1657 2478
= 17 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2484 2490
imp 2491 89
imp 2492 89
imp 1649 2493
imp 2494 89
imp 2495 89
imp 373 2496
imp 2497 89
imp 2498 89
imp 356 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2343 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
spec 2511 1 1686
= 127 349
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 347 2519
imp 2520 89
= 127 366
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
imp 364 2526
imp 2527 89
= 515 314
imp 2529 89
all 2530
imp 2531 89
imp 2532 89
imp 312 2533
imp 2534 89
= 515 387
imp 2536 89
all 2537
imp 2538 89
imp 2539 89
imp 385 2540
imp 2541 89
= 515 405
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 403 2547
imp 2548 89
imp 2542 2549
imp 2535 2550
imp 562 2551
all 2552
all 2553
all 2554
= 169 570
imp 2556 89
all 2557
imp 2558 89
+ 575 17
= 127 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2559 2565
imp 2566 89
imp 2567 89
imp 2555 2568
imp 2569 89
imp 2570 89
imp 2528 2571
imp 2572 89
imp 2573 89
imp 2521 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
spec 2218 17 1686
* 51 17
s 2581
= 341 2582
imp 2583 89
all 2584
imp 2585 89
* 1 2582
+ 2587 0
= 112 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2586 2593
imp 2594 89
* 357 17
s 2596
= 358 2597
imp 2598 89
all 2599
imp 2600 89
* 1 2597
+ 2602 51
= 112 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2601 2608
imp 2609 89
= 169 904
imp 2611 89
all 2612
imp 2613 89
* 1 904
+ 2615 17
= 567 2616
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
imp 2614 2621
imp 2622 89
* 374 225
s 2624
= 7 2625
imp 2626 89
all 2627
imp 2628 89
* 1 2625
+ 2630 5
= 567 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2629 2636
imp 2637 89
* 397 225
s 2639
= 396 2640
imp 2641 89
all 2642
imp 2643 89
* 1 2640
+ 2645 18
= 567 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2644 2651
imp 2652 89
imp 2638 2653
imp 2623 2654
imp 659 2655
all 2656
all 2657
all 2658
imp 2659 2462
imp 2660 89
imp 2661 89
imp 2610 2662
imp 2663 89
imp 2664 89
imp 2595 2665
imp 2666 89
spec 2577 5 1686
mp 2595 1686 1686
mp 2610 1686 1686
+ 526 1
= 2671 599
imp 2672 89
all 2673
imp 2674 89
* 223 567
s 2676
= 419 2677
imp 2678 89
all 2679
imp 2680 89
* 1 2677
+ 2682 112
= 515 2683
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 2681 2688
imp 2689 89
* 526 567
s 2691
= 7 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 5
= 515 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
s 135
+ 2706 1
* 527 567
s 2708
= 2707 2709
imp 2710 89
all 2711
imp 2712 89
* 1 2709
+ 2714 135
= 515 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2713 2720
imp 2721 89
imp 2705 2722
imp 2690 2723
imp 2675 2724
+ 734 1
= 2726 1479
imp 2727 89
all 2728
imp 2729 89
* 226 515
s 2731
= 169 2732
imp 2733 89
all 2734
imp 2735 89
* 1 2732
+ 2737 17
= 655 2738
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
imp 2736 2743
imp 2744 89
* 734 515
s 2746
= 7 2747
imp 2748 89
all 2749
imp 2750 89
* 1 2747
+ 2752 5
= 655 2753
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 2751 2758
imp 2759 89
* 1234 515
s 2761
= 396 2762
imp 2763 89
all 2764
imp 2765 89
* 1 2762
+ 2767 18
= 655 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2766 2773
imp 2774 89
imp 2760 2775
imp 2745 2776
imp 2730 2777
all 2778
* 246 655
s 2780
= 169 2781
imp 2782 89
all 2783
imp 2784 89
* 1 2781
+ 2786 17
= 558 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2785 2792
imp 2793 89
* 374 655
s 2795
= 7 2796
imp 2797 89
all 2798
imp 2799 89
* 1 2796
+ 2801 5
= 558 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2800 2807
imp 2808 89
* 397 655
s 2810
= 396 2811
imp 2812 89
all 2813
imp 2814 89
* 1 2811
+ 2816 18
= 558 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2815 2822
imp 2823 89
imp 2809 2824
imp 2794 2825
imp 1606 2826
all 2827
all 2828
spec 2829 17 1686
spec 2779 5 2830
spec 2725 1 2831
+ 655 1
= 2833 725
imp 2834 89
all 2835
imp 2836 89
= 2671 558
imp 2838 89
all 2839
imp 2840 89
+ 558 1
= 2842 5
imp 2843 89
all 2844
imp 2845 89
= 2671 5
imp 2847 89
all 2848
imp 2849 89
imp 2846 2850
imp 2841 2851
= 2726 17
imp 2853 89
all 2854
imp 2855 89
= 2726 5
imp 2857 89
all 2858
imp 2859 89
imp 108 2860
imp 2856 2861
all 2862
spec 125 1836 1686
spec 2863 515 2864
spec 2852 516 2865
mp 659 2866 1686
spec 102 515 1686
mp 2837 2867 2868
mp 729 2832 2869
mp 2623 2870 1686
mp 2638 2871 1686
intro 2872
intro 2873
intro 2874
gen 2875
gen 2876
gen 2877
mp 2659 1686 2878
mp 2461 2879 1686
intro 2880
mp 2661 2670 2881
intro 2882
mp 2664 2669 2883
intro 2884
mp 2667 2668 2885
intro 2886
mp 2579 2580 2887
intro 2888
mp 2220 1686 2889
= 169 1364
imp 2891 89
all 2892
imp 2893 89
imp 1031 292
imp 2894 2895
all 2896
all 2897
imp 2898 89
imp 2425 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
= 169 1518
imp 2907 89
all 2908
imp 2909 89
imp 2910 1127
all 2911
all 2912
imp 2913 89
imp 1665 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 1158 292
imp 1111 2923
all 2924
all 2925
imp 2926 89
imp 1107 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
all 2933
imp 2934 89
all 2935
= 1440 1119
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 1117 2941
imp 2942 89
imp 2943 292
imp 1111 2944
all 2945
all 2946
imp 2947 89
imp 1107 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
all 2956
all 2957
spec 1142 17 1686
spec 2958 5 2959
spec 2936 526 2960
spec 2922 1777 2961
+ 127 515
s 2963
+ 2964 1
= 2965 1652
imp 2966 89
all 2967
imp 2968 89
+ 1657 2963
= 17 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2969 2975
imp 2976 89
imp 2977 89
imp 1649 2978
imp 2979 89
imp 2980 89
imp 373 2981
imp 2982 89
imp 2983 89
imp 356 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
v n12
s 2993
s 2994
= 375 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 414
all 3000
all 3001
all 3002
+ 225 655
s 3004
+ 3005 1
s 1364
* 3007 5
s 3008
= 3006 3009
imp 3010 89
all 3011
imp 3012 89
* 1 3009
+ 3014 3004
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3013 3020
imp 3021 89
imp 3022 89
imp 3003 3023
imp 3024 89
imp 3025 89
imp 373 3026
imp 3027 89
imp 3028 89
imp 356 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
= 112 349
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
imp 347 3042
imp 3043 89
= 112 366
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 364 3049
imp 3050 89
= 567 314
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
imp 312 3056
imp 3057 89
= 567 387
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 385 3063
imp 3064 89
= 567 405
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
imp 403 3070
imp 3071 89
imp 3065 3072
imp 3058 3073
imp 1645 3074
all 3075
all 3076
all 3077
= 112 2970
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 2969 3083
imp 3084 89
imp 3085 89
imp 3078 3086
imp 3087 89
imp 3088 89
imp 3051 3089
imp 3090 89
imp 3091 89
imp 3044 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
spec 3035 5 1686
spec 3095 1 1686
* 51 127
s 3100
= 341 3101
imp 3102 89
all 3103
imp 3104 89
* 1 3101
+ 3106 0
= 225 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3105 3112
imp 3113 89
= 341 517
imp 3115 89
all 3116
imp 3117 89
= 341 1222
imp 3119 89
all 3120
imp 3121 89
* 51 225
s 3123
= 7 3124
imp 3125 89
all 3126
imp 3127 89
* 1 3124
+ 3129 5
= 567 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
imp 3128 3135
imp 3136 89
= 7 2582
imp 3138 89
all 3139
imp 3140 89
+ 2587 5
= 112 3142
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
imp 3141 3147
imp 3148 89
imp 3137 3149
imp 3122 3150
spec 2897 0 1686
spec 3151 0 3152
spec 490 568 1686
mp 3118 3153 3154
mp 3114 3155 1686
mp 356 1686 3156
* 357 127
s 3158
= 358 3159
imp 3160 89
all 3161
imp 3162 89
* 1 3159
+ 3164 51
= 225 3165
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
imp 3163 3170
imp 3171 89
= 358 517
imp 3173 89
all 3174
imp 3175 89
= 358 1222
imp 3177 89
all 3178
imp 3179 89
* 357 225
s 3181
= 7 3182
imp 3183 89
all 3184
imp 3185 89
* 1 3182
+ 3187 5
= 567 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3186 3193
imp 3194 89
= 7 2597
imp 3196 89
all 3197
imp 3198 89
+ 2602 5
= 112 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3199 3205
imp 3206 89
imp 3195 3207
imp 3180 3208
spec 2897 51 1686
spec 3209 51 3210
= 341 516
imp 3212 89
all 3213
imp 3214 89
= 358 6
imp 3216 89
all 3217
imp 3218 89
imp 808 3219
spec 175 51 1686
spec 3220 568 3221
spec 490 567 1686
mp 3215 3222 3223
mp 3176 3211 3224
mp 3172 3225 1686
mp 373 1686 3226
= 17 558
imp 3228 89
* 397 515
s 3230
= 396 3231
imp 3232 89
all 3233
imp 3234 89
* 1 3231
+ 3236 18
= 655 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
imp 3235 3242
imp 3243 89
+ 397 1
= 3245 1518
imp 3246 89
all 3247
imp 3248 89
+ 527 1
= 3250 1641
imp 3251 89
all 3252
imp 3253 89
* 527 655
s 3255
= 7 3256
imp 3257 89
all 3258
imp 3259 89
* 1 3256
+ 3261 5
= 558 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3260 3267
imp 3268 89
* 527 225
s 3270
= 7 3271
imp 3272 89
all 3273
imp 3274 89
* 1 3271
+ 3276 5
= 567 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3275 3282
imp 3283 89
imp 3269 3284
imp 3254 3285
= 169 2995
imp 3287 89
all 3288
imp 3289 89
* 168 558
s 3291
= 7 3292
imp 3293 89
all 3294
imp 3295 89
* 1 3292
+ 3297 5
= 1440 3298
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
imp 3296 3303
imp 3304 89
imp 3305 1031
imp 3290 3306
all 3307
spec 3308 1836 1686
spec 3286 8 3309
= 3250 6
imp 3311 89
all 3312
imp 3313 89
imp 2850 3314
spec 175 1836 1686
spec 3315 599 3316
mp 1483 3317 1686
mp 3249 3310 3318
* 374 515
s 3320
= 7 3321
imp 3322 89
all 3323
imp 3324 89
* 1 3321
+ 3326 5
= 655 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3325 3332
imp 3333 89
* 246 515
s 3335
= 169 3336
imp 3337 89
all 3338
imp 3339 89
* 1 3336
+ 3341 17
= 655 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3340 3347
imp 3348 89
= 2671 1602
imp 3350 89
all 3351
imp 3352 89
* 223 655
s 3354
= 419 3355
imp 3356 89
all 3357
imp 3358 89
* 1 3355
+ 3360 112
= 558 3361
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
imp 3359 3366
imp 3367 89
* 526 655
s 3369
= 7 3370
imp 3371 89
all 3372
imp 3373 89
* 1 3370
+ 3375 5
= 558 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3374 3381
imp 3382 89
= 2707 3256
imp 3384 89
all 3385
imp 3386 89
+ 3261 135
= 558 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
imp 3387 3393
imp 3394 89
imp 3383 3395
imp 3368 3396
imp 3353 3397
= 2726 2994
imp 3399 89
all 3400
imp 3401 89
* 226 558
s 3403
= 169 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 17
= 1440 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
* 734 558
s 3418
= 7 3419
imp 3420 89
all 3421
imp 3422 89
* 1 3419
+ 3424 5
= 1440 3425
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
imp 3423 3430
imp 3431 89
* 1234 558
s 3433
= 396 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 18
= 1440 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
imp 3432 3447
imp 3417 3448
imp 3402 3449
all 3450
v n13
s 3452
= 375 3453
imp 3454 89
all 3455
imp 3456 89
* 246 1440
s 3458
= 169 3459
imp 3460 89
all 3461
imp 3462 89
* 1 3459
+ 3464 17
= 1563 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3463 3470
imp 3471 89
* 374 1440
s 3473
= 7 3474
imp 3475 89
all 3476
imp 3477 89
* 1 3474
+ 3479 5
= 1563 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
imp 3478 3485
imp 3486 89
* 397 1440
s 3488
= 396 3489
imp 3490 89
all 3491
imp 3492 89
* 1 3489
+ 3494 18
= 1563 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
imp 3487 3502
imp 3472 3503
imp 3457 3504
all 3505
all 3506
spec 3507 17 1686
spec 3451 5 3508
spec 3398 1 3509
mp 1483 3510 1686
= 419 1518
imp 3512 89
all 3513
imp 3514 89
all 3308
s 3453
= 169 3517
imp 3518 89
all 3519
imp 3520 89
* 168 1440
s 3522
= 7 3523
imp 3524 89
all 3525
imp 3526 89
* 1 3523
+ 3528 5
= 1563 3529
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
imp 3527 3534
imp 3535 89
imp 3536 1126
imp 3521 3537
all 3538
all 3539
= 224 1641
imp 3541 89
all 3542
imp 3543 89
* 223 225
s 3545
= 7 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 5
= 567 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
= 7 3355
imp 3560 89
all 3561
imp 3562 89
+ 3360 5
= 558 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
imp 3563 3569
imp 3570 89
imp 3559 3571
imp 3544 3572
imp 3540 3573
v n14
s 3575
s 3576
= 169 3577
imp 3578 89
all 3579
imp 3580 89
* 168 1563
s 3582
= 7 3583
imp 3584 89
all 3585
imp 3586 89
* 1 3583
+ 3588 5
= 2993 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3587 3594
imp 3595 89
imp 3596 1158
imp 3581 3597
all 3598
all 3599
imp 1031 3305
imp 3290 3601
imp 3600 3602
all 3603
* 168 2993
s 3605
= 7 3606
imp 3607 89
all 3608
imp 3609 89
* 1 3606
+ 3611 5
= 3452 3612
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
imp 3610 3617
imp 3618 89
imp 3619 3305
imp 1016 3620
all 3621
all 3622
imp 1126 3536
imp 1166 3624
imp 3623 3625
all 3626
all 3627
* 168 3452
s 3629
= 7 3630
imp 3631 89
all 3632
imp 3633 89
* 1 3630
+ 3635 5
= 3575 3636
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
imp 3634 3641
imp 3642 89
= 1563 1024
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 1022 3648
imp 3649 89
imp 3643 3650
imp 1016 3651
all 3652
all 3653
= 558 1072
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 1070 3659
imp 3660 89
imp 3661 3596
imp 1166 3662
imp 3654 3663
all 3664
all 3665
all 3666
* 168 3575
s 3668
= 7 3669
imp 3670 89
all 3671
imp 3672 89
v n15
* 1 3669
+ 3675 5
= 3674 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3673 3681
imp 3682 89
imp 3683 1031
imp 1016 3684
all 3685
all 3686
imp 1173 3619
imp 1166 3688
imp 3687 3689
all 3690
all 3691
all 3692
all 3693
v n16
= 3695 1151
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
imp 1149 3700
imp 3701 89
imp 3702 1031
imp 1016 3703
all 3704
all 3705
= 3575 1024
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 1022 3711
imp 3712 89
imp 1173 3713
imp 1166 3714
imp 3706 3715
all 3716
all 3717
all 3718
all 3719
all 3720
spec 1182 515 1686
spec 3721 567 3722
spec 3694 127 3723
spec 3667 112 3724
spec 3628 1364 3725
spec 3604 17 3726
spec 3574 5 3727
mp 3516 3728 1686
= 419 374
imp 3730 89
all 3731
imp 3732 89
= 224 526
imp 3734 89
all 3735
imp 3736 89
= 224 5
imp 3738 89
all 3739
imp 3740 89
imp 2850 3741
imp 3737 3742
= 1309 17
imp 3744 89
all 3745
imp 3746 89
= 1309 5
imp 3748 89
all 3749
imp 3750 89
imp 108 3751
imp 3747 3752
all 3753
spec 125 168 1686
spec 3754 1836 3755
spec 3743 1364 3756
spec 102 168 1686
mp 3733 3757 3758
mp 1522 3759 1686
mp 3515 3729 3760
mp 321 3761 1686
mp 3349 3511 3762
= 2671 1641
imp 3764 89
all 3765
imp 3766 89
* 526 225
s 3768
= 7 3769
imp 3770 89
all 3771
imp 3772 89
* 1 3769
+ 3774 5
= 567 3775
imp 3776 89
all 3777
imp 3778 89
imp 3779 89
imp 3773 3780
imp 3781 89
imp 3782 3383
imp 3767 3783
imp 3540 3784
spec 3604 168 3726
spec 3785 1 3786
mp 3516 3787 1686
mp 1522 3788 1686
mp 394 3789 1686
mp 3334 3763 3790
mp 3244 3319 3791
intro 3792
= 419 1440
imp 3794 89
all 3795
imp 3796 89
= 2671 6
imp 3798 89
all 3799
imp 3800 89
imp 3741 3801
spec 175 168 1686
spec 3802 558 3803
= 113 1440
imp 3805 89
all 3806
imp 3807 89
= 112 1
imp 3809 89
imp 3810 3741
imp 1064 3811
spec 210 17 1686
spec 3812 558 3813
= 419 1479
imp 3815 89
all 3816
imp 3817 89
= 224 6
imp 3819 89
all 3820
imp 3821 89
imp 3822 1064
spec 831 17 1686
spec 3823 558 3824
imp 3801 3741
spec 831 168 1686
spec 3826 599 3827
mp 1522 3828 1686
mp 3818 3825 3829
mp 3808 3814 3830
mp 3229 3831 1686
mp 3797 3804 3832
mp 1483 3793 3833
mp 412 1686 3834
intro 3835
+ 112 17
s 3837
+ 3838 1
s 6
s 3840
* 3841 225
s 3842
= 3839 3843
imp 3844 89
all 3845
imp 3846 89
* 1 3843
+ 3848 3837
= 567 3849
imp 3850 89
all 3851
imp 3852 89
imp 3853 89
imp 3847 3854
imp 3855 89
= 1 112
refl 17
law 3858
subst 3857 17 558 1686 3859
+ 5 17
s 3861
+ 3862 1
s 1641
* 3864 225
s 3865
= 3863 3866
imp 3867 89
all 3868
imp 3869 89
* 1 3866
+ 3871 3861
= 567 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3870 3877
imp 3878 89
* 1479 127
s 3880
= 169 3881
imp 3882 89
all 3883
imp 3884 89
* 1 3881
+ 3886 17
= 225 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3885 3892
imp 3893 89
= 1412 3881
imp 3895 89
all 3896
imp 3897 89
+ 3886 567
= 225 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
imp 3898 3904
imp 3905 89
* 1602 225
s 3907
= 1807 3908
imp 3909 89
all 3910
imp 3911 89
* 1 3908
+ 3913 515
= 567 3914
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 3912 3919
imp 3920 89
= 7 3908
imp 3922 89
all 3923
imp 3924 89
+ 3913 5
= 567 3926
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3925 3931
imp 3932 89
= 567 1
imp 3933 3934
imp 3921 3935
* 2994 567
s 3937
= 169 3938
imp 3939 89
all 3940
imp 3941 89
* 1 3938
+ 3943 17
= 515 3944
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
imp 3942 3949
imp 3950 89
= 7 3938
imp 3952 89
all 3953
imp 3954 89
+ 3943 5
= 515 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
imp 3955 3961
imp 3962 89
imp 3963 104
imp 3951 3964
all 3965
= 7 3336
imp 3967 89
all 3968
imp 3969 89
+ 3341 5
= 655 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3970 3976
imp 3977 89
imp 3978 104
imp 3349 3979
all 3980
all 3981
= 558 314
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
imp 312 3987
imp 3988 89
= 558 326
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
imp 325 3994
imp 3995 89
imp 3996 104
imp 3989 3997
all 3998
all 3999
all 4000
spec 339 127 1686
spec 4001 112 4002
spec 3982 558 4003
spec 3966 225 4004
spec 3936 5 4005
* 1479 515
s 4007
= 1412 4008
imp 4009 89
all 4010
imp 4011 89
* 1 4008
+ 4013 567
= 655 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4012 4019
imp 4020 89
+ 1479 1
= 4022 1518
imp 4023 89
all 4024
imp 4025 89
+ 1602 1
= 4027 1641
imp 4028 89
all 4029
imp 4030 89
* 1602 655
s 4032
= 7 4033
imp 4034 89
all 4035
imp 4036 89
* 1 4033
+ 4038 5
= 558 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 89
imp 4037 4044
imp 4045 89
imp 4046 3933
imp 4031 4047
spec 3308 558 1686
spec 4048 225 4049
= 4022 1479
imp 4051 89
all 4052
imp 4053 89
= 4027 1602
imp 4055 89
all 4056
imp 4057 89
= 4027 5
imp 4059 89
all 4060
imp 4061 89
imp 4062 4062
imp 4058 4063
+ 2994 1
= 4065 17
imp 4066 89
all 4067
imp 4068 89
= 4065 5
imp 4070 89
all 4071
imp 4072 89
imp 108 4073
imp 4069 4074
all 4075
spec 125 599 1686
spec 4076 599 4077
spec 4064 1364 4078
spec 92 599 1686
mp 4054 4079 4080
spec 102 599 1686
mp 4026 4081 4082
mp 4026 4050 4083
mp 4021 4084 1686
mp 3906 4006 4085
* 6 225
s 4087
= 419 4088
imp 4089 89
all 4090
imp 4091 89
* 1 4088
+ 4093 112
= 567 4094
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
imp 4092 4099
imp 4100 89
subst 4101 17 558 1686 1686
mp 3894 4086 4102
+ 515 5
s 4104
+ 4105 1
= 4106 3866
imp 4107 89
all 4108
imp 4109 89
+ 3871 4104
= 567 4111
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
imp 4110 4116
imp 4117 89
* 1518 127
s 4119
= 7 4120
imp 4121 89
all 4122
imp 4123 89
* 1 4120
+ 4125 5
= 225 4126
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
imp 4124 4131
imp 4132 89
+ 599 1
= 4134 4120
imp 4135 89
all 4136
imp 4137 89
+ 4125 558
= 225 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4138 4144
imp 4145 89
* 1641 225
s 4147
= 4022 4148
imp 4149 89
all 4150
imp 4151 89
* 1 4148
+ 4153 1440
= 567 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
imp 4152 4159
imp 4160 89
= 7 4148
imp 4162 89
all 4163
imp 4164 89
+ 4153 5
= 567 4166
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
imp 4165 4171
imp 4172 89
= 558 1
imp 4173 4174
imp 4161 4175
* 2995 567
s 4177
= 169 4178
imp 4179 89
all 4180
imp 4181 89
* 1 4178
+ 4183 17
= 515 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4182 4189
imp 4190 89
= 7 4178
imp 4192 89
all 4193
imp 4194 89
+ 4183 5
= 515 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4195 4201
imp 4202 89
imp 4203 104
imp 4191 4204
all 4205
spec 3982 599 4003
spec 4206 655 4207
spec 4176 1 4208
* 1518 515
s 4210
= 4134 4211
imp 4212 89
all 4213
imp 4214 89
* 1 4211
+ 4216 558
= 655 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4215 4222
imp 4223 89
+ 1518 1
= 4225 1518
imp 4226 89
all 4227
imp 4228 89
+ 1641 1
= 4230 1641
imp 4231 89
all 4232
imp 4233 89
* 1641 655
s 4235
= 7 4236
imp 4237 89
all 4238
imp 4239 89
* 1 4236
+ 4241 5
= 558 4242
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
imp 4240 4247
imp 4248 89
imp 4249 4173
imp 4234 4250
spec 3308 599 1686
spec 4251 655 4252
spec 92 1364 1686
mp 4229 4253 4254
mp 4224 4255 1686
mp 4146 4209 4256
* 3840 225
s 4258
= 169 4259
imp 4260 89
all 4261
imp 4262 89
* 1 4259
+ 4264 17
= 567 4265
imp 4266 89
all 4267
imp 4268 89
imp 4269 89
imp 4263 4270
imp 4271 89
subst 4272 17 558 1686 1686
mp 4133 4257 4273
subst 4118 655 1 4274 1686
subst 3879 225 5 4103 4275
subst 3856 558 17 3860 4276
mp 412 1686 4277
intro 4278
mp 3229 3836 4279
intro 4280
dne 4281
intro 4282
intro 4283
intro 4284
gen 4285
gen 4286
gen 4287
mp 1526 1686 4288
mp 2425 4289 1686
intro 4290
mp 2428 3227 4291
intro 4292
mp 2431 3157 4293
intro 4294
mp 2434 3099 4295
intro 4296
mp 3097 3098 4297
intro 4298
intro 4299
mp 2898 1686 1686
intro 4301
intro 4302
mp 2900 1686 4303
intro 4304
dne 4305
mp 2898 4300 4306
intro 4307
mp 2425 1686 1686
intro 4309
intro 4310
mp 2900 1686 4311
intro 4312
dne 4313
mp 2425 4308 4314
intro 4315
mp 2901 4316 1686
mp 3037 1686 4317
intro 4318
gen 4319
mp 2903 1686 4320
intro 4321
dne 4322
mp 2992 1686 4323
intro 4324
gen 4325
mp 2906 2962 4326
intro 4327
dne 4328
mp 2440 2890 4329
intro 4330
mp 2443 2514 4331
intro 4332
mp 2513 1686 4333
intro 4334
gen 4335
mp 2463 2477 4336
intro 4337
dne 4338
intro 4339
mp 1206 1686 1686
intro 4341
intro 4342
mp 1208 1686 4343
intro 4344
dne 4345
mp 1206 4340 4346
intro 4347
mp 1191 1686 1686
intro 4349
intro 4350
mp 1208 1686 4351
intro 4352
dne 4353
mp 1191 4348 4354
intro 4355
mp 1209 1686 1686
intro 4357
intro 4358
mp 1211 1686 4359
intro 4360
dne 4361
mp 1209 4356 4362
intro 4363
mp 373 1686 1686
intro 4365
intro 4366
mp 1211 1686 4367
intro 4368
dne 4369
mp 373 4364 4370
intro 4371
mp 1212 1686 1686
intro 4373
intro 4374
mp 1214 1686 4375
intro 4376
dne 4377
mp 1212 4372 4378
intro 4379
mp 356 1686 1686
intro 4381
intro 4382
mp 1214 1686 4383
intro 4384
dne 4385
mp 356 4380 4386
intro 4387
mp 1215 4388 1686
mp 2446 1686 4389
intro 4390
gen 4391
mp 1217 1686 4392
intro 4393
dne 4394
mp 2410 1686 4395
intro 4396
gen 4397
mp 1220 1686 4398
intro 4399
dne 4400
intro 4401
gen 4402
gen 4403
mp 1273 2377 4404
intro 4405
imp 3978 89
all 4407
imp 1158 89
all 4409
imp 4410 89
= 1440 285
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 283 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
all 4421
spec 513 567 1686
spec 4422 225 4423
spec 4411 5 4424
= 7 904
imp 4426 89
all 4427
imp 4428 89
+ 2615 5
= 567 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4429 4435
imp 4436 89
= 169 2677
imp 4438 89
all 4439
imp 4440 89
+ 2682 17
= 515 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4441 4447
imp 4448 89
= 7 2677
imp 4450 89
all 4451
imp 4452 89
+ 2682 5
= 515 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4453 4459
imp 4460 89
imp 4461 104
imp 4449 4462
= 7 2732
imp 4464 89
all 4465
imp 4466 89
+ 2737 5
= 655 4468
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
imp 4467 4473
imp 4474 89
imp 4475 104
imp 2745 4476
all 4477
= 7 2781
imp 4479 89
all 4480
imp 4481 89
+ 2786 5
= 558 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4482 4488
imp 4489 89
imp 4490 104
imp 2794 4491
all 4492
all 4493
= 1440 314
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 312 4499
imp 4500 89
= 1440 326
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 325 4506
imp 4507 89
imp 4508 104
imp 4501 4509
all 4510
all 4511
all 4512
spec 339 225 1686
spec 4513 127 4514
spec 4494 17 4515
spec 4478 1 4516
spec 4463 5 4517
= 419 127
imp 4519 89
all 4520
imp 4521 89
= 224 225
imp 4523 89
all 4524
imp 4525 89
imp 3571 4461
imp 4526 4527
imp 3305 1126
imp 1111 4529
all 4530
spec 4531 17 1686
spec 4528 1 4532
mp 4522 4533 1686
mp 3978 4534 1686
mp 4437 4518 4535
mp 2623 4536 1686
subst 3571 1 5 4537 1686
mp 3349 1686 4538
intro 4539
gen 4540
mp 4408 4425 4541
intro 4542
dne 4543
intro 4544
intro 4545
intro 4546
gen 4547
gen 4548
gen 4549
gen 4550
gen 4551
gen 4552
gen 4553
mp 1183 4406 4554
intro 4555
imp 888 847
imp 808 4557
all 4558
+ 225 17
+ 4560 1
= 4561 5
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
imp 4568 89
imp 808 4569
imp 4570 89
imp 4571 89
all 4572
+ 2004 1
= 4574 5
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 850 4579
imp 4580 89
imp 4581 89
imp 808 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
spec 860 113 1686
spec 4587 5 4588
= 169 515
imp 4590 89
all 4591
imp 4592 89
imp 4593 2923
all 4594
all 4595
imp 4596 89
imp 678 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 1126 1079
imp 1111 4606
all 4607
all 4608
imp 4609 89
all 4610
= 1739 5
imp 4612 89
all 4613
imp 4614 89
= 8 225
imp 4616 89
all 4617
imp 4618 89
imp 4619 847
imp 808 4620
all 4621
+ 567 1
= 4623 5
imp 4624 89
all 4625
imp 4626 89
imp 1158 1079
imp 4593 4628
all 4629
all 4630
imp 4631 89
all 4632
imp 4633 89
imp 4627 4634
imp 4622 4635
imp 808 4636
+ 515 1
= 4638 5
imp 4639 89
all 4640
imp 4641 89
imp 3305 1079
imp 1016 4643
all 4644
all 4645
imp 4646 89
all 4647
imp 4648 89
imp 4642 4649
imp 850 4650
imp 808 4651
all 4652
= 2833 5
imp 4654 89
all 4655
imp 4656 89
imp 3650 1079
imp 1016 4658
all 4659
all 4660
imp 4661 89
all 4662
imp 4663 89
imp 4657 4664
imp 850 4665
imp 808 4666
all 4667
all 4668
spec 1092 127 1686
spec 4669 112 4670
spec 4653 17 4671
spec 4637 1 4672
mp 808 4673 1686
mp 4559 4674 1686
= 1739 4560
imp 4676 89
all 4677
imp 4678 89
= 4623 2004
imp 4680 89
all 4681
imp 4682 89
imp 4578 4627
imp 4683 4684
= 4638 17
imp 4686 89
all 4687
imp 4688 89
imp 108 4642
imp 4689 4690
all 4691
+ 127 5
spec 125 127 1686
spec 4692 4693 4694
spec 4685 1 4695
= 4693 4693
spec 4677 5 1686
refl 4693
law 4699
mp 4697 4698 4700
intro 4701
mp 4679 4696 4702
mp 4565 4703 1686
mp 4615 4675 4704
= 169 655
imp 4706 89
all 4707
imp 4708 89
imp 3305 292
imp 4709 4710
all 4711
all 4712
imp 4713 89
imp 1321 4714
imp 4715 89
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
* 226 112
s 4723
= 224 4724
imp 4725 89
all 4726
imp 4727 89
* 1 4724
+ 4729 127
= 5 4730
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 4728 4735
imp 4736 89
= 7 901
imp 4738 89
all 4739
imp 4740 89
* 1 901
+ 4742 5
= 127 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4741 4748
imp 4749 89
= 112 4743
imp 4751 89
all 4752
imp 4753 89
imp 4754 89
imp 4741 4755
imp 4756 89
imp 4750 4757
imp 4593 4758
all 4759
all 4760
imp 4761 89
imp 4737 4762
imp 4763 89
imp 4764 89
all 4765
imp 4619 936
imp 808 4767
all 4768
= 8 567
imp 4770 89
all 4771
imp 4772 89
imp 4773 1002
imp 808 4774
all 4775
* 568 127
s 4777
= 169 4778
imp 4779 89
all 4780
imp 4781 89
* 1 4778
+ 4783 17
= 5 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4782 4789
imp 4790 89
= 225 1024
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 1022 4796
imp 4797 89
imp 4798 1038
imp 4709 4799
all 4800
all 4801
imp 4802 89
imp 4791 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 843 4808
imp 4776 4809
imp 998 4810
imp 843 892
imp 808 4812
all 4813
= 5 2616
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
imp 2614 4819
imp 4820 89
= 567 1119
imp 4822 89
all 4823
imp 4824 89
imp 4825 89
imp 1117 4826
imp 4827 89
= 112 1119
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 1117 4833
imp 4834 89
imp 4828 4835
imp 1016 4836
all 4837
all 4838
imp 4839 89
imp 4821 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 888 4845
imp 4814 4846
imp 884 4847
all 4848
spec 1054 1 1686
spec 1053 5 4850
spec 4849 112 4851
spec 4811 17 4852
mp 804 4853 1686
mp 4769 4854 1686
= 4574 17
imp 4856 89
all 4857
imp 4858 89
= 113 2004
imp 4860 89
all 4861
imp 4862 89
+ 515 127
= 128 4864
imp 4865 89
all 4866
imp 4867 89
+ 4864 1
= 4869 5
imp 4870 89
all 4871
imp 4872 89
imp 4873 1064
imp 4868 4874
= 1739 17
imp 4876 89
all 4877
imp 4878 89
imp 108 4615
imp 4879 4880
all 4881
spec 125 17 1686
spec 4882 4560 4883
spec 4875 5 4884
+ 17 225
= 4886 4560
spec 4861 225 1686
spec 1778 225 1779
mp 4887 4888 4889
intro 4890
mp 4863 4885 4891
mp 4859 4892 1686
mp 117 4855 4893
= 169 558
imp 4895 89
all 4896
imp 4897 89
imp 3536 292
imp 4898 4899
all 4900
all 4901
imp 4902 89
imp 1463 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
spec 4909 1 1686
imp 1158 4757
imp 4593 4913
all 4914
all 4915
imp 4916 89
imp 4737 4917
imp 4918 89
spec 4717 17 1686
mp 4737 1686 1686
= 419 655
imp 4922 89
all 4923
imp 4924 89
* 246 567
s 4926
= 7 4927
imp 4928 89
all 4929
imp 4930 89
* 1 4927
+ 4932 5
= 225 4933
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
imp 4931 4938
imp 4939 89
= 127 4933
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4931 4945
imp 4946 89
imp 4940 4947
imp 4925 4948
= 225 1119
imp 4950 89
all 4951
imp 4952 89
imp 4953 89
imp 1117 4954
imp 4955 89
imp 4828 4956
imp 4898 4957
all 4958
spec 4959 5 1686
spec 4949 1 4960
mp 4593 4961 1686
* 246 558
s 4963
= 7 4964
imp 4965 89
all 4966
imp 4967 89
* 1 4964
+ 4969 5
= 1440 4970
imp 4971 89
all 4972
imp 4973 89
imp 4974 89
imp 4968 4975
imp 4976 89
imp 4977 4940
imp 4925 4978
imp 3536 4828
imp 4898 4980
all 4981
spec 4982 5 1686
spec 4979 1 4983
mp 4593 4984 1686
mp 1158 4985 1686
mp 4750 4962 4986
intro 4987
intro 4988
gen 4989
gen 4990
mp 4916 4921 4991
intro 4992
mp 4919 4920 4993
intro 4994
mp 4719 4912 4995
intro 4996
intro 4997
mp 4761 1686 1686
intro 4999
intro 5000
mp 4763 1686 5001
intro 5002
dne 5003
mp 4761 4998 5004
intro 5005
intro 4921
intro 5007
mp 4763 1686 5008
intro 5009
dne 5010
mp 4737 5006 5011
intro 5012
mp 4764 5013 1686
mp 4911 1686 5014
intro 5015
gen 5016
mp 4766 4894 5017
intro 5018
dne 5019
mp 4722 1686 5020
intro 5021
gen 5022
mp 4611 4705 5023
intro 5024
dne 5025
intro 5026
mp 4565 1686 1686
intro 5028
intro 5029
mp 4567 1686 5030
intro 5031
dne 5032
mp 4565 5027 5033
intro 5034
mp 4559 1686 1686
intro 5036
intro 5037
mp 4567 1686 5038
intro 5039
dne 5040
mp 4559 5035 5041
intro 5042
mp 4568 1686 1686
intro 5044
intro 5045
mp 4570 1686 5046
intro 5047
dne 5048
mp 4568 5043 5049
intro 5050
mp 808 1686 1686
intro 5052
intro 5053
mp 4570 1686 5054
intro 5055
dne 5056
mp 808 5051 5057
intro 5058
mp 4571 5059 1686
mp 4605 1686 5060
intro 5061
gen 5062
mp 4573 4589 5063
intro 5064
dne 5065
gen 5066
gen 5067
gen 5068
gen 5069
mp 1143 4556 5070
intro 5071
= 169 127
imp 5073 89
all 5074
imp 5075 89
imp 1126 4757
imp 5076 5077
all 5078
all 5079
imp 5080 89
all 5081
imp 5082 89
imp 843 5083
all 5084
= 25 17
imp 5086 89
all 5087
imp 5088 89
spec 5084 5 1686
spec 92 5 1686
mp 5089 5090 5091
intro 5092
= 169 223
imp 5094 89
all 5095
imp 5096 89
imp 5097 5077
all 5098
all 5099
imp 5100 89
all 5101
imp 5102 89
imp 943 5103
imp 5084 5104
all 5105
= 2 17
imp 5107 89
all 5108
imp 5109 89
= 169 0
imp 5111 89
all 5112
imp 5113 89
imp 5114 1080
all 5115
all 5116
imp 5117 89
all 5118
imp 5119 89
imp 5110 5120
ind 5084
= 567 4743
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 4741 5127
imp 5128 89
= 0 285
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 283 5134
imp 5135 89
imp 5129 5136
imp 5114 5137
all 5138
all 5139
spec 5118 0 1686
= 169 17
imp 5142 89
all 5143
imp 5144 89
spec 181 5 1686
= 419 0
imp 5147 89
all 5148
imp 5149 89
= 419 5
imp 5151 89
all 5152
imp 5153 89
imp 97 5154
imp 5150 5155
= 224 17
imp 5157 89
all 5158
imp 5159 89
imp 108 3741
imp 5160 5161
all 5162
spec 125 6 1686
spec 5163 0 5164
spec 5156 5 5165
mp 5114 5166 1686
spec 97 5 1686
mp 5110 5167 5168
mp 5145 5146 5169
intro 5170
dne 5171
intro 5172
intro 5173
gen 5174
gen 5175
mp 5140 5141 5176
intro 5177
intro 5178
mp 5121 5122 5179
mp 843 1686 1686
= 169 226
imp 5182 89
all 5183
imp 5184 89
imp 1158 1038
imp 5185 5186
all 5187
all 5188
imp 5189 89
all 5190
imp 5191 89
= 515 4933
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
imp 4931 5197
imp 5198 89
imp 5199 89
all 5200
imp 1126 89
all 5202
imp 5203 89
= 558 285
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 283 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
all 5214
spec 513 225 1686
spec 5215 127 5216
spec 5204 5 5217
= 169 568
imp 5219 89
all 5220
imp 5221 89
imp 3305 4835
imp 5222 5223
all 5224
all 5225
imp 5226 89
all 5227
imp 5228 89
= 169 3546
imp 5230 89
all 5231
imp 5232 89
+ 3551 17
= 5 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5233 5239
imp 5240 89
imp 4956 4835
imp 1111 5242
all 5243
all 5244
imp 5245 89
imp 5241 5246
imp 5247 89
imp 5248 89
all 5249
= 59 567
imp 5251 89
all 5252
imp 5253 89
imp 4619 5254
imp 808 5255
all 5256
* 226 567
s 5258
= 169 5259
imp 5260 89
all 5261
imp 5262 89
* 1 5259
+ 5264 17
= 5 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5263 5270
imp 5271 89
= 567 1151
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 1149 5277
imp 5278 89
= 112 1151
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
imp 1149 5284
imp 5285 89
imp 5279 5286
imp 4593 5287
all 5288
all 5289
imp 5290 89
imp 5272 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 4619 5296
imp 5257 5297
imp 1736 5298
= 341 567
imp 5300 89
all 5301
imp 5302 89
= 59 515
imp 5304 89
all 5305
imp 5306 89
imp 843 5307
imp 808 5308
all 5309
= 5 3342
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 3340 5315
imp 5316 89
= 515 3298
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 3296 5322
imp 5323 89
= 112 3298
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 3296 5329
imp 5330 89
imp 5324 5331
imp 1016 5332
all 5333
all 5334
imp 5335 89
imp 5317 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 4773 5341
imp 5310 5342
imp 5303 5343
all 5344
= 655 1024
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 1022 5350
imp 5351 89
imp 5352 1038
imp 1016 5353
all 5354
all 5355
imp 5356 89
imp 1012 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 843 5362
imp 1005 5363
imp 998 5364
all 5365
all 5366
spec 1054 5 1686
spec 5367 112 5368
spec 5345 17 5369
spec 5299 1 5370
mp 884 5371 1686
= 8 515
imp 5373 89
all 5374
imp 5375 89
imp 5376 5254
imp 808 5377
spec 5378 1 1686
mp 808 5379 1686
= 128 567
imp 5381 89
all 5382
imp 5383 89
= 25 225
imp 5385 89
all 5386
imp 5387 89
imp 4615 108
imp 5388 5389
spec 125 1 1686
spec 124 112 5391
spec 5390 225 5392
mp 888 5393 1686
mp 5384 5394 1686
mp 4773 5380 5395
intro 5396
intro 5397
gen 5398
mp 895 5372 5399
= 4638 127
imp 5401 89
all 5402
imp 5403 89
= 25 655
imp 5405 89
all 5406
imp 5407 89
imp 4657 108
imp 5408 5409
spec 124 567 5391
spec 5410 112 5411
* 223 515
s 5413
= 7 5414
imp 5415 89
all 5416
imp 5417 89
* 1 5414
+ 5419 5
= 655 5420
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
imp 5418 5425
imp 5426 89
= 8 655
imp 5428 89
all 5429
imp 5430 89
imp 5427 5431
= 8 558
imp 5433 89
all 5434
imp 5435 89
imp 1158 5436
all 5437
= 8 1440
imp 5439 89
all 5440
imp 5441 89
imp 4418 5442
all 5443
all 5444
spec 1059 567 1686
spec 5445 225 5446
spec 5438 17 5447
spec 5432 1 5448
mp 5199 5449 1686
mp 5376 5412 5450
mp 5404 5451 1686
mp 888 5400 5452
= 169 516
imp 5454 89
all 5455
imp 5456 89
imp 3536 5286
imp 5457 5458
all 5459
all 5460
imp 5461 89
all 5462
imp 5463 89
spec 5462 1 1686
= 5 225
imp 5466 89
= 419 515
imp 5468 89
all 5469
imp 5470 89
= 567 4483
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 4482 5476
imp 5477 89
= 127 4483
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 4482 5483
imp 5484 89
imp 5478 5485
imp 5471 5486
= 225 3298
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 3296 5492
imp 5493 89
imp 5324 5494
imp 4709 5495
all 5496
spec 5497 5 1686
spec 5487 1 5498
mp 1111 5499 1686
= 7 3459
imp 5501 89
all 5502
imp 5503 89
+ 3464 5
= 1563 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5504 5510
imp 5511 89
imp 5512 5478
imp 5471 5513
imp 3596 5324
imp 4709 5515
all 5516
spec 5517 5 1686
spec 5514 1 5518
mp 1111 5519 1686
mp 3305 5520 1686
mp 4956 5500 5521
intro 5522
= 25 567
imp 5524 89
all 5525
imp 5526 89
= 17 1
imp 5528 89
imp 5529 5154
imp 121 5530
spec 210 5 1686
spec 5531 225 5532
= 419 6
imp 5534 89
all 5535
imp 5536 89
imp 5537 121
spec 831 5 1686
spec 5538 225 5539
mp 5222 5540 1686
mp 5527 5533 5541
mp 5467 5542 1686
mp 1111 5523 5543
mp 4835 1686 5544
intro 5545
* 6 655
s 5547
= 169 5548
imp 5549 89
all 5550
imp 5551 89
* 1 5548
+ 5553 17
= 127 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5552 5559
imp 5560 89
= 1 17
refl 5
law 5563
subst 5562 5 225 1686 5564
* 568 558
s 5566
= 7 5567
imp 5568 89
all 5569
imp 5570 89
* 1 5567
+ 5572 5
= 1440 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5571 5578
imp 5579 89
* 516 655
s 5581
= 7 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 5
= 127 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
= 224 5567
imp 5596 89
all 5597
imp 5598 89
+ 5572 127
= 1440 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
* 516 1440
s 5608
= 1309 5609
imp 5610 89
all 5611
imp 5612 89
* 1 5609
+ 5614 225
= 1563 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5613 5620
imp 5621 89
= 7 5609
imp 5623 89
all 5624
imp 5625 89
+ 5614 5
= 1563 5627
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 5626 5632
imp 5633 89
= 127 1
imp 5634 5635
imp 5622 5636
* 725 1563
s 5638
= 169 5639
imp 5640 89
all 5641
imp 5642 89
* 1 5639
+ 5644 17
= 2993 5645
imp 5646 89
all 5647
imp 5648 89
imp 5649 89
imp 5643 5650
imp 5651 89
= 7 5639
imp 5653 89
all 5654
imp 5655 89
+ 5644 5
= 2993 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5656 5662
imp 5663 89
imp 5664 104
imp 5652 5665
all 5666
* 246 2993
s 5668
= 169 5669
imp 5670 89
all 5671
imp 5672 89
* 1 5669
+ 5674 17
= 3452 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5673 5680
imp 5681 89
= 7 5669
imp 5683 89
all 5684
imp 5685 89
+ 5674 5
= 3452 5687
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 5686 5692
imp 5693 89
imp 5694 104
imp 5682 5695
all 5696
all 5697
= 3575 314
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 312 5703
imp 5704 89
= 3575 326
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 325 5710
imp 5711 89
imp 5712 104
imp 5705 5713
all 5714
all 5715
all 5716
spec 339 558 1686
spec 5717 655 5718
spec 5698 225 5719
spec 5667 112 5720
spec 5637 1 5721
mp 5607 5722 1686
mp 5580 5723 1686
subst 5595 112 1 5724 1686
intro 5725
* 6 1440
s 5727
= 169 5728
imp 5729 89
all 5730
imp 5731 89
* 1 5728
+ 5733 17
= 1563 5734
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
imp 5732 5739
imp 5740 89
= 1 567
refl 225
law 5743
subst 5742 225 5 5565 5744
subst 5741 5 225 5745 1686
mp 5580 5726 5746
subst 5561 225 5 5565 5747
mp 4835 1686 5748
intro 5749
mp 5467 5546 5750
intro 5751
dne 5752
intro 5753
intro 5754
gen 5755
gen 5756
mp 5226 5465 5757
intro 5758
intro 5759
mp 5245 1686 1686
intro 5761
intro 5762
mp 5247 1686 5763
intro 5764
dne 5765
mp 5245 5760 5766
intro 5767
mp 5241 1686 1686
intro 5769
intro 5770
mp 5247 1686 5771
intro 5772
dne 5773
mp 5241 5768 5774
intro 5775
mp 5248 5776 1686
mp 5464 1686 5777
intro 5778
gen 5779
mp 5250 5453 5780
intro 5781
dne 5782
mp 5229 1686 5783
intro 5784
gen 5785
mp 5201 5218 5786
intro 5787
dne 5788
mp 5192 1686 5789
intro 5790
gen 5791
mp 5082 5181 5792
intro 5793
dne 5794
intro 5795
= 25 168
imp 5797 89
all 5798
imp 5799 89
imp 186 108
imp 5800 5801
spec 124 193 5391
spec 5802 17 5803
spec 102 1 1686
mp 102 5804 5805
mp 943 5806 1686
mp 843 5796 5807
intro 5808
intro 5809
gen 5810
mp 5106 5180 5811
mp 5085 5093 5812
intro 5813
intro 5814
intro 5815
gen 5816
gen 5817
gen 5818
gen 5819
mp 1093 5072 5820
intro 5821
mp 289 1686 1686
intro 5823
intro 5824
mp 291 1686 5825
intro 5826
dne 5827
+ 5 284
= 5829 127
spec 5386 284 1686
* 5 308
+ 17 5832
= 5833 1
= 1 225
refl 127
law 5836
subst 5835 127 285 1686 5837
= 25 42
spec 15 5 1686
spec 5839 284 5840
subst 5834 285 127 5838 5841
mp 5830 5831 5842
intro 5843
mp 5388 1686 5844
intro 5845
gen 5846
mp 288 5828 5847
intro 5848
dne 5849
intro 5850
gen 5851
gen 5852
gen 5853
gen 5854
mp 1060 5822 5855
intro 5856
= 7 127
imp 5858 89
all 5859
imp 5860 89
* 4088 1
* 3546 17
s 5863
= 5862 5864
imp 5865 89
all 5866
imp 5867 89
imp 5861 5868
all 5869
imp 5870 89
all 5871
imp 204 892
imp 808 5873
all 5874
* 6 567
s 5876
* 5877 1
* 4927 17
s 5879
= 5878 5880
imp 5881 89
all 5882
imp 5883 89
imp 943 5884
all 5885
imp 5886 89
all 5887
imp 5888 89
imp 5875 5889
imp 884 5890
spec 960 17 1686
spec 5891 5 5892
mp 998 5893 1686
mp 1005 5894 1686
= 419 3546
imp 5896 89
all 5897
imp 5898 89
+ 3551 112
= 5 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
imp 1126 4835
imp 1111 5908
all 5909
all 5910
imp 5911 89
imp 5907 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
* 308 5
s 5918
* 307 225
+ 5920 17
* 5919 5921
+ 225 5922
= 5923 314
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
imp 312 5928
imp 5929 89
* 5259 112
s 5931
* 5258 515
+ 5933 127
* 5932 5934
+ 515 5935
= 5936 1024
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
imp 1022 5941
imp 5942 89
imp 1031 5943
imp 1016 5944
all 5945
all 5946
imp 5947 89
imp 5930 5948
imp 5949 89
s 293
* 278 127
+ 5952 5
* 5951 5953
+ 127 5954
spec 5915 5955 1686
= 25 307
imp 5957 89
all 5958
imp 5959 89
imp 121 5537
spec 175 5 1686
spec 5961 278 5962
= 128 307
imp 5964 89
all 5965
imp 5966 89
= 25 127
imp 5968 89
all 5969
imp 5970 89
= 113 225
imp 5972 89
all 5973
imp 5974 89
imp 4615 121
imp 5975 5976
= 128 17
imp 5978 89
all 5979
imp 5980 89
imp 108 1064
imp 5981 5982
all 5983
spec 125 5 1686
spec 5984 112 5985
spec 5977 278 5986
mp 5971 5987 1686
+ 3100 1
= 5989 307
imp 5990 89
all 5991
imp 5992 89
= 128 3100
imp 5994 89
all 5995
imp 5996 89
= 1739 3123
imp 5998 89
all 5999
imp 6000 89
+ 3123 1
= 6002 5
imp 6003 89
all 6004
imp 6005 89
imp 6006 4615
imp 6001 6007
= 4623 17
imp 6009 89
all 6010
imp 6011 89
imp 108 4627
imp 6012 6013
all 6014
* 51 112
spec 125 112 1686
spec 6015 6016 6017
spec 6008 278 6018
= 112 6016
imp 5635 4615
spec 110 112 1686
spec 6021 6016 6022
= 1 3100
spec 56 112 1686
refl 6016
law 6026
subst 6024 6016 112 6025 6027
mp 6020 6023 6028
mp 5997 6019 6029
= 128 127
imp 6031 89
all 6032
imp 6033 89
= 341 246
imp 6035 89
all 6036
imp 6037 89
= 341 223
imp 6039 89
all 6040
imp 6041 89
= 6002 231
imp 6043 89
all 6044
imp 6045 89
imp 4615 6046
imp 6042 6047
= 341 226
imp 6049 89
all 6050
imp 6051 89
+ 2581 1
= 6053 664
imp 6054 89
all 6055
imp 6056 89
imp 108 6057
imp 6052 6058
all 6059
= 6053 148
imp 6061 89
all 6062
imp 6063 89
imp 108 6064
imp 998 6065
all 6066
all 6067
spec 157 51 1686
spec 6068 168 6069
spec 6060 112 6070
spec 6048 112 6071
spec 490 17 1686
mp 6038 6072 6073
spec 92 112 1686
mp 6034 6074 6075
mp 5993 6030 6076
mp 5967 5988 6077
mp 5960 5963 6078
mp 312 1686 6079
* 1 5953
+ 6081 127
* 6082 279
+ 6083 5
= 5955 6084
spec 5925 6082 1686
s 975
* 6087 5921
+ 225 6088
* 1 5921
+ 6090 225
* 6091 308
+ 6092 17
= 6089 6093
* 3546 1
s 6095
* 3545 567
+ 6097 5
* 6096 6098
+ 567 6099
* 1 6098
+ 6101 567
* 6102 3546
+ 6103 5
= 6100 6104
all 6105
* 5259 1
s 6107
* 5258 17
+ 6109 5
* 6108 6110
+ 17 6111
* 1 6110
+ 6113 17
* 6114 5259
+ 6115 5
= 6112 6116
all 6117
all 6118
spec 973 278 1686
spec 6119 127 6120
spec 6106 5 6121
spec 6094 1 6122
mp 6085 6086 6123
intro 6124
mp 5927 6080 6125
intro 6126
mp 5930 1686 6127
* 1018 1
= 6129 5935
imp 6130 89
all 6131
imp 6132 89
* 3336 1
= 6134 5
imp 6135 89
all 6136
imp 6137 89
+ 655 5
= 6139 3342
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 3340 6144
imp 6145 89
imp 6138 6146
imp 3349 6147
+ 6097 112
* 5864 6149
= 169 3355
imp 6151 89
all 6152
imp 6153 89
+ 3360 17
= 558 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6154 6160
imp 6161 89
* 3355 1
= 6163 5
imp 6164 89
all 6165
imp 6166 89
+ 558 5
= 6168 6155
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6154 6173
imp 6174 89
imp 6167 6175
imp 6162 6176
all 6177
= 169 4964
imp 6179 89
all 6180
imp 6181 89
+ 4969 17
= 1440 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
* 4964 1
= 6191 5
imp 6192 89
all 6193
imp 6194 89
+ 1440 5
= 6196 6183
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6182 6201
imp 6202 89
imp 6195 6203
imp 6190 6204
all 6205
all 6206
= 1563 314
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 312 6212
imp 6213 89
+ 1563 5
= 6215 314
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
imp 312 6220
imp 6221 89
imp 979 6222
imp 6214 6223
all 6224
all 6225
all 6226
spec 993 567 1686
spec 6227 225 6228
spec 6207 5 6229
spec 6178 1 6230
spec 6148 6150 6231
mp 1031 6232 1686
= 6129 5932
imp 6234 89
all 6235
imp 6236 89
* 568 515
s 6238
* 6239 127
s 6240
= 6134 6241
imp 6242 89
all 6243
imp 6244 89
* 6241 5
= 6134 6246
imp 6247 89
all 6248
imp 6249 89
imp 6245 6250
= 6163 17
imp 6252 89
all 6253
imp 6254 89
= 6163 69
imp 6256 89
all 6257
imp 6258 89
imp 6255 6259
all 6260
spec 828 4088 1686
spec 6261 5864 6262
spec 6251 6149 6263
= 7 567
imp 6265 89
all 6266
imp 6267 89
* 6 515
s 6269
* 6270 1
= 6271 6241
imp 6272 89
all 6273
imp 6274 89
imp 6268 6275
spec 6276 5 1686
mp 1016 6277 1686
mp 6237 6264 6278
mp 6133 6233 6279
intro 6280
intro 6281
gen 6282
gen 6283
mp 5947 6128 6284
intro 6285
mp 5950 5956 6286
intro 6287
mp 5917 1686 6288
intro 6289
gen 6290
mp 5872 5895 6291
intro 6292
dne 6293
intro 6294
intro 6295
intro 6296
gen 6297
gen 6298
gen 6299
gen 6300
mp 1055 5857 6301
intro 6302
mp 312 1686 1686
intro 6304
intro 6305
mp 320 1686 6306
intro 6307
dne 6308
mp 312 1686 6309
mp 318 1686 1686
intro 6311
intro 6312
mp 320 1686 6313
intro 6314
dne 6315
+ 567 17
= 6317 5900
imp 6318 89
all 6319
imp 6320 89
= 6095 17
imp 6322 89
all 6323
+ 515 112
+ 5264 127
= 6325 6326
imp 6327 89
all 6328
imp 6329 89
* 8 3546
+ 6331 112
= 6317 6332
spec 6328 8 1686
* 18 5259
+ 6335 127
= 1777 6336
* 5 3546
+ 6338 112
= 1 515
refl 567
law 6341
subst 6340 567 6339 1686 6342
* 17 5259
+ 6344 127
+ 6345 1
= 6346 6336
* 5259 5
= 1 6348
refl 6095
law 6350
subst 6349 6095 17 1686 6351
subst 3857 17 6095 6352 3859
+ 6345 6348
= 6354 1
* 127 225
* 1 6356
* 1 225
* 5 6356
* 5 225
+ 6360 112
+ 6359 6361
+ 5 6362
+ 6358 6363
+ 6357 6364
+ 1 6365
= 1 6336
= 6336 1
+ 6359 6360
+ 5 6369
+ 6358 6370
+ 6357 6371
+ 1 6372
+ 6373 112
* 225 567
* 5 6375
* 5 567
* 17 6375
* 17 567
+ 6378 6379
+ 17 6380
+ 6377 6381
+ 6376 6382
+ 5 6383
+ 6384 127
= 6385 1
+ 6372 112
+ 1 6387
+ 6383 127
+ 5 6389
= 6390 8
= 6389 1
+ 6371 112
+ 6357 6393
+ 6382 127
+ 6376 6395
+ 6376 1
= 6396 6397
= 6395 1
+ 6370 112
+ 6358 6400
+ 6381 127
+ 6377 6402
+ 6377 1
= 6403 6404
= 6402 1
+ 6369 112
+ 5 6407
+ 6380 127
+ 17 6409
= 6410 25
+ 6380 1
+ 6379 1
+ 6378 6413
= 6412 6414
* 567 515
* 112 6416
+ 6417 5
+ 6418 1
+ 6417 8
= 6419 6420
all 6421
spec 23 6359 1686
spec 6422 6360 6423
spec 6415 112 6424
refl 6408
law 6426
subst 6411 6407 6362 6425 6427
+ 6381 1
+ 17 6412
= 6429 6430
+ 112 8
= 159 6432
all 6433
spec 23 5 1686
spec 6434 6369 6435
spec 6431 112 6436
subst 6406 6408 6363 6428 6437
refl 6401
law 6439
subst 6405 6400 6363 6438 6440
+ 6382 1
+ 6377 6429
= 6442 6443
* 17 515
+ 6445 5
+ 6446 1
+ 6445 8
= 6447 6448
all 6449
spec 23 6358 1686
spec 6450 6370 6451
spec 6444 112 6452
subst 6399 6401 6364 6441 6453
refl 6394
law 6455
subst 6398 6393 6364 6454 6456
+ 6383 1
+ 6376 6442
= 6458 6459
* 17 6416
+ 6461 5
+ 6462 1
+ 6461 8
= 6463 6464
all 6465
spec 23 6357 1686
spec 6466 6371 6467
spec 6460 112 6468
subst 6392 6394 6365 6457 6469
refl 6388
law 6471
subst 6391 6387 6365 6470 6472
+ 6384 1
+ 5 6458
= 6474 6475
spec 23 1 1686
spec 22 6372 6477
spec 6476 112 6478
subst 6386 6388 6366 6473 6479
+ 1 127
= 6336 6481
= 6335 1
+ 6356 225
+ 51 6484
* 13 6485
+ 6375 567
+ 51 6487
* 3861 6488
= 6489 1
+ 6357 6358
+ 1 6491
+ 6492 6370
+ 6376 6377
+ 5 6494
+ 6495 6381
= 6496 1
+ 6491 6370
+ 1 6498
+ 6494 6381
+ 5 6500
= 6501 8
+ 6494 1
+ 6376 6404
= 6503 6504
spec 6466 6358 6467
spec 6505 6370 6506
refl 6499
law 6508
subst 6502 6498 6372 6507 6509
+ 6495 1
+ 5 6503
= 6511 6512
spec 22 6491 6477
spec 6513 6370 6514
subst 6497 6499 6373 6510 6515
* 1 6485
* 5 6485
+ 6517 6518
* 5 6488
* 17 6488
+ 6520 6521
= 6522 1
+ 6492 6518
+ 6495 6521
= 6525 6511
= 6521 1
* 5 51
* 5 6484
+ 6528 6529
* 17 51
* 17 6487
+ 6531 6532
= 6533 1
+ 5 6529
+ 17 6532
= 6536 25
+ 6375 1
* 17 6538
+ 6378 70
= 6539 6540
* 112 8
+ 148 817
= 6542 6543
all 6544
spec 74 5 1686
spec 6545 6356 6546
spec 6541 225 6547
refl 6535
law 6549
subst 6537 6529 6369 6548 6550
+ 1 6532
= 6533 6552
spec 53 5 1686
refl 6530
law 6555
subst 6553 6528 5 6554 6556
subst 6534 6535 6370 6551 6557
* 17 341
+ 6531 70
= 6559 6560
spec 6545 51 6546
spec 6561 6484 6562
subst 6527 6530 6370 6558 6563
refl 6524
law 6565
subst 6526 6518 6370 6564 6566
+ 1 6521
= 6522 6568
= 6520 1
* 1 6484
+ 52 6571
* 5 6487
+ 6528 6573
= 6574 1
+ 1 6571
+ 5 6573
= 6577 8
* 5 6538
+ 6376 59
= 6579 6580
spec 74 1 1686
spec 73 6356 6582
spec 6581 225 6583
refl 6576
law 6585
subst 6578 6571 6491 6584 6586
+ 1 6573
= 6574 6588
spec 53 1 1686
refl 6572
law 6591
subst 6589 52 1 6590 6592
subst 6575 6576 6492 6587 6593
* 5 341
+ 6528 59
= 6595 6596
spec 73 51 6582
spec 6597 6484 6598
subst 6570 6572 6492 6594 6599
refl 6519
law 6601
subst 6569 6517 6492 6600 6602
subst 6523 6524 6493 6567 6603
* 3861 1
+ 59 70
= 6605 6606
spec 80 1 1686
spec 79 5 6608
spec 6607 6485 6609
subst 6490 6519 6493 6604 6610
subst 6490 6493 6373 6516 6611
* 13 3546
* 3861 5259
= 6614 6605
= 5259 1
+ 6484 51
+ 6487 51
= 6618 1
+ 51 225
+ 6356 6620
+ 6375 341
+ 51 6538
= 6622 6623
+ 6416 8
+ 6416 1
+ 5 6626
= 6625 6627
all 6628
spec 34 6356 1686
spec 6629 51 6630
spec 6624 225 6631
+ 6356 1837
+ 567 51
+ 6375 6634
= 6635 6538
+ 1 567
= 4623 6637
spec 15 225 1686
spec 6638 51 6639
refl 6633
law 6641
subst 6636 1837 6620 6640 6642
+ 6487 1
+ 6375 4623
= 6644 6645
+ 6416 5
+ 6647 1
= 6648 6625
all 6649
spec 23 6356 1686
spec 6650 225 6651
spec 6646 51 6652
subst 6619 6633 6621 6643 6653
subst 6619 6621 6485 6632 6654
s 6484
= 1 6618
+ 6484 0
s 6658
+ 6487 0
s 6660
= 6661 193
add0 6484
law 6663
refl 6659
law 6665
subst 6662 6658 6484 6664 6666
addS 6484 0
law 6668
subst 6619 6659 6656 6667 6669
refl 6617
law 6671
subst 6657 6617 6656 6670 6672
= 5259 193
= 5258 1
* 1843 225
* 6620 567
= 6677 1
+ 225 6356
spec 6638 6356 6639
+ 3123 6356
* 51 567
+ 6682 6375
+ 1 6375
= 6683 6684
spec 56 225 1686
refl 6681
law 6687
subst 6685 3123 225 6686 6688
* 6620 1
* 225 1
+ 55 6691
= 6690 6692
+ 51 5
* 6694 1
+ 55 59
= 6695 6696
all 6697
spec 80 51 1686
spec 6698 127 6699
spec 6693 225 6700
subst 6678 6681 6679 6689 6701
subst 6678 6679 6484 6680 6702
* 1 567
= 5258 6704
refl 3545
law 6706
subst 6705 223 1843 1867 6707
subst 6675 6676 6484 6703 6708
refl 3546
law 6710
subst 6674 3545 6484 6709 6711
subst 6616 6656 6617 6673 6712
subst 6616 6617 6485 6655 6713
refl 6613
law 6715
subst 6615 3546 6485 6714 6716
= 6335 5264
spec 5839 1 5840
refl 6331
law 6720
subst 6718 8 13 6719 6721
subst 6483 6613 6486 6717 6722
subst 6483 6486 6373 6612 6723
refl 6332
law 6725
subst 6482 6331 6373 6724 6726
subst 6368 6374 6366 6480 6727
subst 6367 6332 6366 6728 6726
+ 6363 6492
+ 6379 127
+ 6378 6731
+ 17 6732
+ 6733 6495
= 6734 1
+ 6358 6362
+ 6357 6736
+ 1 6737
+ 5 6738
+ 6377 6732
+ 6376 6740
+ 5 6741
+ 17 6742
= 6743 1
+ 5 6737
+ 1 6745
+ 17 6741
+ 5 6747
= 6748 8
= 6747 1
+ 5 6736
+ 6357 6751
+ 17 6740
+ 6376 6753
= 6754 6397
+ 17 6404
+ 6377 25
= 6756 6757
+ 5 113
= 6432 6759
all 6760
spec 34 5 1686
spec 6761 6358 6762
spec 6758 6362 6763
refl 6752
law 6765
subst 6755 6751 6364 6764 6766
+ 17 6397
+ 6376 25
= 6768 6769
spec 6761 6357 6762
spec 6770 6736 6771
subst 6750 6752 6365 6767 6772
refl 6746
law 6774
subst 6749 6745 6365 6773 6775
spec 6761 1 6762
spec 32 6737 6777
subst 6744 6746 6366 6776 6778
+ 6362 6492
+ 5 6780
+ 6732 6495
+ 17 6782
= 6783 25
= 6782 1
+ 6358 6361
+ 6357 6786
+ 1 6787
+ 6359 6788
+ 6377 6731
+ 6376 6790
+ 5 6791
+ 6378 6792
= 6793 1
+ 6359 6787
+ 1 6795
+ 6378 6791
+ 5 6797
= 6798 8
= 6797 1
+ 6359 6786
+ 6357 6801
+ 6378 6790
+ 6376 6803
= 6804 6397
+ 6378 6404
+ 6378 1
+ 6377 6807
= 6806 6808
+ 6417 1
+ 5 6810
= 6420 6811
all 6812
spec 34 6359 1686
spec 6813 6358 6814
spec 6809 6361 6815
refl 6802
law 6817
subst 6805 6801 6736 6816 6818
+ 6378 6397
+ 6376 6807
= 6820 6821
spec 6813 6357 6814
spec 6822 6786 6823
subst 6800 6802 6737 6819 6824
refl 6796
law 6826
subst 6799 6795 6737 6825 6827
+ 6378 8
+ 5 6807
= 6829 6830
spec 6813 1 6814
spec 6831 6787 6832
subst 6794 6796 6738 6828 6833
+ 6361 6492
+ 6359 6835
+ 6731 6495
+ 6378 6837
= 6838 6807
= 6837 1
+ 6358 112
+ 6357 6841
+ 1 6842
+ 6360 6843
+ 6377 127
+ 6376 6845
+ 5 6846
+ 6379 6847
= 6848 1
+ 6360 6842
+ 1 6850
+ 6379 6846
+ 5 6852
= 6853 8
= 6852 1
+ 6360 6841
+ 6357 6856
+ 6379 6845
+ 6376 6858
= 6859 6397
+ 6379 6404
+ 6377 6413
= 6861 6862
* 112 515
+ 6864 8
+ 6864 1
+ 5 6866
= 6865 6867
all 6868
spec 34 6360 1686
spec 6869 6358 6870
spec 6863 112 6871
refl 6857
law 6873
subst 6860 6856 6786 6872 6874
+ 6379 6397
+ 6376 6413
= 6876 6877
spec 6869 6357 6870
spec 6878 6841 6879
subst 6855 6857 6787 6875 6880
refl 6851
law 6882
subst 6854 6850 6787 6881 6883
+ 6379 8
+ 5 6413
= 6885 6886
spec 6869 1 6870
spec 6887 6842 6888
subst 6849 6851 6788 6884 6889
+ 112 6492
+ 6360 6891
+ 127 6495
+ 6379 6893
= 6894 6413
= 6893 1
+ 112 6491
+ 1 6897
+ 127 6494
+ 5 6899
= 6900 8
= 6899 1
+ 112 6358
+ 6357 6903
+ 127 6377
+ 6376 6905
= 6906 6397
= 128 6481
spec 15 112 1686
spec 6908 6358 6909
refl 6904
law 6911
subst 6907 6903 6841 6910 6912
+ 127 6397
+ 6376 128
= 6914 6915
+ 225 8
+ 5 1739
= 6917 6918
all 6919
spec 34 112 1686
spec 6920 6357 6921
spec 6916 6358 6922
subst 6902 6904 6842 6913 6923
refl 6898
law 6925
subst 6901 6897 6842 6924 6926
+ 127 8
+ 5 128
= 6928 6929
spec 6920 1 6921
spec 6930 6491 6931
subst 6896 6898 6843 6927 6932
refl 6892
law 6934
subst 6895 6891 6843 6933 6935
+ 6731 1
+ 6379 128
= 6937 6938
+ 6864 5
+ 6940 1
= 6941 6865
all 6942
spec 23 6360 1686
spec 6943 112 6944
spec 6939 6492 6945
subst 6840 6892 6844 6936 6946
subst 6840 6844 6788 6890 6947
refl 6836
law 6949
subst 6839 6835 6788 6948 6950
+ 6732 1
+ 6378 6937
= 6952 6953
spec 6422 6361 6423
spec 6954 6492 6955
subst 6785 6836 6789 6951 6956
subst 6785 6789 6738 6834 6957
refl 6781
law 6959
subst 6784 6780 6738 6958 6960
+ 6733 1
+ 17 6952
= 6962 6963
spec 6434 6362 6435
spec 6964 6492 6965
subst 6735 6781 6739 6961 6966
subst 6735 6739 6366 6779 6967
+ 6363 6095
+ 6733 6348
= 6970 6962
= 6348 1
* 6485 1
* 6488 5
= 6974 1
* 6484 1
+ 55 6976
* 6487 5
+ 342 6978
= 6979 1
+ 1 6976
+ 5 6978
= 6982 8
= 6978 1
* 6356 1
+ 6985 6691
* 6375 5
* 567 5
+ 6987 6988
= 6989 1
+ 6357 6691
+ 6376 6988
= 6992 6397
* 567 1
= 6994 6704
spec 66 225 1686
spec 6995 1 6996
refl 6991
law 6998
subst 6993 6691 6358 6997 6999
+ 1 6988
= 6989 7001
= 6987 1
* 127 6358
* 225 6377
= 7005 1
* 1 127
* 7007 225
* 6360 1
* 5 6691
= 7009 7010
spec 86 1 1686
spec 85 127 7012
spec 7011 225 7013
* 127 1
* 7015 225
* 225 5
* 7017 567
= 7018 6704
= 6691 6358
spec 66 127 1686
spec 7020 1 7021
refl 7016
law 7023
subst 7019 7015 7007 7022 7024
= 1 7018
* 7017 1
* 225 59
= 7027 7028
* 6988 1
* 567 59
= 7030 7031
all 7032
spec 86 127 1686
spec 7033 1 7034
spec 7029 225 7035
subst 7026 7016 7004 7036 7024
subst 7006 7016 7008 7025 7037
subst 7006 7008 6357 7014 7038
* 127 6691
* 225 6988
= 7041 6691
refl 7040
law 7043
subst 7042 6691 6358 6997 7044
* 6375 1
* 225 6994
= 7046 7047
spec 7033 225 7034
spec 7048 1 7049
subst 7003 7040 7004 7045 7050
subst 7003 7004 6357 7039 7051
refl 6986
law 7053
subst 7002 6985 6357 7052 7054
subst 6990 6991 6491 7000 7055
* 6487 1
+ 7046 6994
= 7057 7058
* 6647 1
* 6416 1
+ 7061 59
= 7060 7062
all 7063
spec 80 6356 1686
spec 7064 225 7065
spec 7059 1 7066
subst 6984 6986 6491 7056 7067
refl 6981
law 7069
subst 6983 6976 6491 7068 7070
+ 1 6978
= 6979 7072
spec 56 1 1686
refl 6977
law 7075
subst 7073 55 1 7074 7076
subst 6980 6981 6492 7071 7077
* 6488 1
+ 55 7057
= 7079 7080
spec 6698 6484 6699
spec 7081 1 7082
subst 6975 6977 6492 7078 7083
= 6348 64
subst 7085 3546 6485 6714 6351
subst 6972 6973 6492 7084 7086
refl 6969
law 7088
subst 6971 6095 6492 7087 7089
+ 1 6348
= 6354 7091
= 6345 1
= 6345 6481
= 6344 1
= 6344 70
refl 6338
law 7097
subst 7096 3546 6485 6714 7098
subst 7095 6518 6370 6564 7099
refl 6339
law 7101
subst 7094 6338 6370 7100 7102
subst 7093 6400 6363 6438 7103
+ 6339 6095
refl 7105
law 7106
subst 7092 6339 6363 7104 7107
subst 6355 6969 6730 7090 7108
subst 6355 6730 6366 6968 7109
subst 6355 6366 6332 6729 7110
subst 6347 6095 17 6353 7111
subst 6337 6339 567 6343 7112
mp 6333 6334 7113
intro 7114
mp 6330 1686 7115
intro 7116
gen 7117
mp 6324 1686 7118
intro 7119
dne 7120
mp 6321 1686 7121
intro 7122
gen 7123
mp 317 6316 7124
intro 7125
dne 7126
mp 984 6310 7127
intro 7128
intro 7129
intro 7130
gen 7131
gen 7132
gen 7133
gen 7134
gen 7135
mp 994 6303 7136
intro 7137
* 127 112
+ 7139 17
* 1094 7140
+ 112 7141
= 7142 1
* 5 112
* 1 7144
* 17 112
* 1 7146
* 112 112
* 17 7148
* 1 7149
+ 17 7146
+ 5 7151
+ 7150 7152
+ 7147 7153
+ 7145 7154
+ 64 7155
* 5 7140
+ 7157 112
* 7158 223
+ 7159 17
= 1 7160
= 7160 1
+ 7150 7151
+ 7147 7163
+ 7145 7164
+ 64 7165
+ 7166 5
* 5 17
* 17 127
* 5 7169
* 112 127
* 5 7171
* 127 127
* 112 7173
* 5 7174
+ 112 7171
+ 7175 7176
+ 7172 7177
+ 7170 7178
+ 7168 7179
+ 7180 17
= 7181 1
+ 7165 5
+ 64 7183
+ 7179 17
+ 7168 7185
+ 7168 1
= 7186 7187
= 7185 1
+ 7164 5
+ 7145 7190
+ 7178 17
+ 7170 7192
+ 7170 1
= 7193 7194
= 7192 1
+ 7163 5
+ 7147 7197
+ 7177 17
+ 7172 7199
+ 7172 1
= 7200 7201
= 7199 1
+ 7151 5
+ 7150 7204
+ 7176 17
+ 7175 7206
+ 7175 1
= 7207 7208
= 7206 1
+ 5 7146
+ 17 7211
+ 112 25
+ 17 113
= 7213 7214
all 6930
spec 34 17 1686
spec 7216 5 7217
spec 7215 7146 7218
+ 7146 5
+ 17 7220
+ 7171 17
+ 112 7222
= 7223 113
+ 7171 1
+ 1 7171
= 7225 7226
spec 15 7146 1686
spec 7227 5 7228
refl 7221
law 7230
subst 7224 7220 7211 7229 7231
+ 7176 1
+ 112 7225
= 7233 7234
+ 4693 1
= 7236 6928
all 7237
spec 23 17 1686
spec 7238 7146 7239
spec 7235 5 7240
subst 7210 7221 7212 7232 7241
subst 7210 7212 7152 7219 7242
refl 7205
law 7244
subst 7209 7204 7152 7243 7245
+ 7177 1
+ 7175 7233
= 7247 7248
* 225 225
* 127 7250
* 17 7251
+ 7252 5
+ 7253 1
+ 7252 8
= 7254 7255
all 7256
spec 23 7150 1686
spec 7257 7151 7258
spec 7249 5 7259
subst 7203 7205 7153 7246 7260
refl 7198
law 7262
subst 7202 7197 7153 7261 7263
+ 7178 1
+ 7172 7247
= 7265 7266
* 17 6356
+ 7268 5
+ 7269 1
+ 7268 8
= 7270 7271
all 7272
spec 23 7147 1686
spec 7273 7163 7274
spec 7267 5 7275
subst 7196 7198 7154 7264 7276
refl 7191
law 7278
subst 7195 7190 7154 7277 7279
+ 7179 1
+ 7170 7265
= 7281 7282
* 112 225
* 17 7284
+ 7285 5
+ 7286 1
+ 7285 8
= 7287 7288
all 7289
spec 23 7145 1686
spec 7290 7164 7291
spec 7283 5 7292
subst 7189 7191 7155 7280 7293
refl 7184
law 7295
subst 7188 7183 7155 7294 7296
+ 7180 1
+ 7168 7281
= 7298 7299
+ 7220 1
+ 7146 8
= 7301 7302
all 7303
spec 23 64 1686
spec 7304 7165 7305
spec 7300 5 7306
subst 7182 7184 7156 7297 7307
= 7160 42
= 7159 1
+ 7147 17
+ 64 7311
+ 51 112
* 7312 7313
+ 7172 112
+ 7168 7315
* 7316 1843
= 7317 1
+ 64 7145
+ 7319 7164
+ 7168 7170
+ 7321 1
+ 7168 7194
= 7322 7323
spec 7304 7145 7305
spec 7324 7164 7325
* 64 7313
* 7311 7313
+ 7327 7328
* 7168 1843
* 7315 1843
+ 7330 7331
= 7332 1
+ 7319 7328
+ 7321 7331
= 7335 7322
= 7331 1
+ 7147 7150
+ 7338 7151
+ 7172 7175
+ 7340 1
+ 7172 7208
= 7341 7342
spec 7273 7150 7274
spec 7343 7151 7344
* 7147 7313
* 17 7313
+ 7346 7347
* 7172 1843
* 112 1843
+ 7349 7350
= 7351 1
+ 7338 7347
+ 7340 7350
= 7354 7341
= 7350 1
+ 6531 7146
* 112 51
+ 7358 7171
= 7359 7226
spec 53 17 1686
refl 7357
law 7362
subst 7360 6531 17 7361 7363
* 112 341
+ 7358 817
= 7365 7366
* 127 8
* 127 5
+ 7369 7015
= 7368 7370
all 7371
spec 74 17 1686
spec 7372 51 7373
spec 7367 112 7374
subst 7356 7357 7151 7364 7375
refl 7353
law 7377
subst 7355 7347 7151 7376 7378
+ 1 7350
= 7351 7380
= 7349 1
* 7147 51
* 7147 112
+ 7383 7384
* 7172 51
* 7172 127
+ 7386 7387
= 7388 1
+ 7147 7384
+ 7172 7387
= 7391 7201
= 7387 1
* 7146 112
* 1 7394
* 7171 127
* 5 7396
= 7397 59
* 7171 1
* 112 7015
= 7399 7400
* 7369 1
* 127 59
= 7402 7403
all 7404
spec 86 17 1686
spec 7405 112 7406
spec 7401 112 7407
refl 7395
law 7409
subst 7398 7394 7149 7408 7410
* 7172 1
* 5 7399
= 7412 7413
spec 85 7146 7012
spec 7414 112 7415
subst 7393 7395 7150 7411 7416
refl 7390
law 7418
subst 7392 7384 7150 7417 7419
+ 1 7387
= 7388 7421
spec 53 7147 1686
refl 7385
law 7424
subst 7422 7383 7147 7423 7425
subst 7389 7390 7338 7420 7426
* 7172 341
+ 7386 7412
= 7428 7429
* 7268 8
* 7268 5
* 7268 1
+ 7432 7433
= 7431 7434
all 7435
spec 74 7147 1686
spec 7436 51 7437
spec 7430 112 7438
subst 7382 7385 7338 7427 7439
refl 7348
law 7441
subst 7381 7346 7338 7440 7442
subst 7352 7353 7339 7379 7443
* 7315 1
+ 7412 817
= 7445 7446
* 7269 1
+ 7433 59
= 7448 7449
all 7450
spec 80 7147 1686
spec 7451 17 7452
spec 7447 7313 7453
subst 7337 7348 7339 7444 7454
subst 7337 7339 7164 7345 7455
refl 7334
law 7457
subst 7336 7328 7164 7456 7458
+ 1 7331
= 7332 7460
= 7330 1
* 64 51
* 64 112
+ 7463 7464
* 7168 51
* 7168 127
+ 7466 7467
= 7468 1
+ 64 7464
+ 7168 7467
= 7471 7187
* 7168 1
* 5 70
= 7473 7474
spec 85 5 7012
spec 7475 112 7476
refl 7470
law 7478
subst 7472 7464 7145 7477 7479
+ 1 7467
= 7468 7481
spec 53 64 1686
refl 7465
law 7484
subst 7482 7463 64 7483 7485
subst 7469 7470 7319 7480 7486
* 7168 341
+ 7466 7473
= 7488 7489
* 7146 8
* 7146 5
* 7146 1
+ 7492 7493
= 7491 7494
all 7495
spec 74 64 1686
spec 7496 51 7497
spec 7490 112 7498
subst 7462 7465 7319 7487 7499
refl 7329
law 7501
subst 7461 7327 7319 7500 7502
subst 7333 7334 7320 7459 7503
* 7316 1
+ 7473 7445
= 7505 7506
* 7220 1
+ 7493 59
= 7508 7509
all 7510
spec 80 64 1686
spec 7511 7311 7512
spec 7507 7313 7513
subst 7318 7329 7320 7504 7514
subst 7318 7320 7166 7326 7515
* 7312 246
* 7316 223
= 7518 7505
= 223 1
spec 6908 51 6909
= 1 1835
= 1835 1
= 1852 193
add0 112
law 7525
refl 1787
law 7527
subst 7524 1786 112 7526 7528
addS 112 0
law 7530
subst 7523 1787 246 7529 7531
refl 1781
law 7533
subst 7522 1781 246 7532 7534
subst 7520 1781 7313 7521 7535
refl 7517
law 7537
subst 7519 246 7313 7536 7538
* 1 223
= 7159 7540
= 7158 1
+ 64 7147
+ 7543 17
+ 7168 7172
+ 7545 1
+ 7168 7201
= 7546 7547
spec 7304 7147 7305
spec 7548 17 7549
= 7158 1777
= 7157 1
* 1 7211
* 5 25
+ 7168 59
= 7554 7555
spec 73 5 6582
spec 7556 7146 7557
= 7157 59
= 7140 1
= 7140 42
= 7015 7007
spec 66 112 1686
spec 7562 17 7563
refl 963
law 7565
subst 7561 873 7146 7564 7566
subst 7560 7220 7211 7229 7567
refl 966
law 7569
subst 7559 963 7211 7568 7570
subst 7552 7553 7543 7558 7571
refl 967
law 7573
subst 7551 966 7543 7572 7574
subst 7542 7544 7312 7550 7575
refl 968
law 7577
subst 7541 967 7312 7576 7578
subst 7310 7517 7314 7539 7579
subst 7310 7314 7166 7516 7580
refl 969
law 7582
subst 7309 968 7166 7581 7583
subst 7162 7167 7156 7308 7584
subst 7161 969 7156 7585 7583
+ 7150 7211
+ 7147 7587
+ 7145 7588
+ 64 7589
+ 17 7590
+ 17 7171
+ 7175 7592
+ 7172 7593
+ 7170 7594
+ 7168 7595
+ 112 7596
= 7597 1
+ 17 7589
+ 64 7599
+ 112 7595
+ 7168 7601
= 7602 7187
= 7601 1
+ 17 7588
+ 7145 7605
+ 112 7594
+ 7170 7607
= 7608 7194
= 7607 1
+ 17 7587
+ 7147 7611
+ 112 7593
+ 7172 7613
= 7614 7201
= 7613 1
+ 7150 7212
+ 112 7592
+ 7175 7618
= 7619 7208
refl 7617
law 7621
subst 7620 7212 7152 7219 7622
+ 112 7208
+ 7175 113
= 7624 7625
spec 7216 7150 7217
spec 7626 7211 7627
subst 7616 7617 7153 7623 7628
refl 7612
law 7630
subst 7615 7611 7153 7629 7631
+ 112 7201
+ 7172 113
= 7633 7634
spec 7216 7147 7217
spec 7635 7587 7636
subst 7610 7612 7154 7632 7637
refl 7606
law 7639
subst 7609 7605 7154 7638 7640
+ 112 7194
+ 7170 113
= 7642 7643
spec 7216 7145 7217
spec 7644 7588 7645
subst 7604 7606 7155 7641 7646
refl 7600
law 7648
subst 7603 7599 7155 7647 7649
+ 112 7187
+ 7168 113
= 7651 7652
spec 7216 64 7217
spec 7653 7589 7654
subst 7598 7600 7156 7650 7655
= 7142 113
= 7141 1
* 1 112
+ 1 7659
+ 51 7660
* 7661 7211
* 5 127
+ 5 7663
+ 51 7664
* 7665 7592
= 7666 1
+ 7145 7338
+ 64 7668
+ 7211 7669
+ 7170 7340
+ 7168 7671
+ 7592 7672
= 7673 1
+ 7150 7146
+ 7147 7675
+ 7145 7676
+ 64 7677
+ 5 7678
+ 7175 7171
+ 7172 7680
+ 7170 7681
+ 7168 7682
+ 17 7683
= 7684 1
+ 5 7677
+ 64 7686
+ 17 7682
+ 7168 7688
= 7689 7187
= 7688 1
+ 5 7676
+ 7145 7692
+ 17 7681
+ 7170 7694
= 7695 7194
= 7694 1
+ 5 7675
+ 7147 7698
+ 17 7680
+ 7172 7700
= 7701 7201
+ 17 7208
+ 7175 25
= 7703 7704
spec 6761 7150 6762
spec 7705 7146 7706
refl 7699
law 7708
subst 7702 7698 7587 7707 7709
+ 17 7201
+ 7172 25
= 7711 7712
spec 6761 7147 6762
spec 7713 7675 7714
subst 7697 7699 7588 7710 7715
refl 7693
law 7717
subst 7696 7692 7588 7716 7718
+ 17 7194
+ 7170 25
= 7720 7721
spec 6761 7145 6762
spec 7722 7676 7723
subst 7691 7693 7589 7719 7724
refl 7687
law 7726
subst 7690 7686 7589 7725 7727
+ 17 7187
+ 7168 25
= 7729 7730
spec 6761 64 6762
spec 7731 7677 7732
subst 7685 7687 7590 7728 7733
+ 7146 7669
+ 5 7735
+ 7171 7672
+ 17 7737
= 7738 25
= 7737 1
+ 7146 7668
+ 64 7741
+ 7171 7671
+ 7168 7743
= 7744 7187
= 7743 1
+ 7146 7338
+ 7145 7747
+ 7171 7340
+ 7170 7749
= 7750 7194
= 7749 1
+ 7146 7150
+ 7147 7753
+ 7171 7175
+ 7172 7755
= 7756 7201
spec 7227 7150 7228
refl 7754
law 7759
subst 7757 7753 7675 7758 7760
+ 7171 7201
+ 7172 7225
= 7762 7763
+ 6356 8
+ 6356 1
+ 5 7766
= 7765 7767
all 7768
spec 34 7146 1686
spec 7769 7147 7770
spec 7764 7150 7771
subst 7752 7754 7676 7761 7772
refl 7748
law 7774
subst 7751 7747 7676 7773 7775
+ 7171 7194
+ 7170 7225
= 7777 7778
spec 7769 7145 7770
spec 7779 7338 7780
subst 7746 7748 7677 7776 7781
refl 7742
law 7783
subst 7745 7741 7677 7782 7784
+ 7171 7187
+ 7168 7225
= 7786 7787
spec 7769 64 7770
spec 7788 7668 7789
subst 7740 7742 7678 7785 7790
refl 7736
law 7792
subst 7739 7735 7678 7791 7793
+ 7592 1
+ 17 7225
= 7795 7796
spec 6434 7146 6435
spec 7797 7669 7798
subst 7674 7736 7679 7794 7799
subst 7674 7679 7590 7734 7800
* 51 7211
* 7660 7211
+ 7802 7803
* 51 7592
* 7664 7592
+ 7805 7806
= 7807 1
+ 7211 7803
+ 7592 7806
= 7810 7795
= 7806 1
+ 7145 7150
+ 7543 7813
+ 7170 7175
+ 7545 7815
= 7816 1
+ 7147 7813
+ 64 7818
+ 7172 7815
+ 7168 7820
= 7821 7187
+ 7172 7194
+ 7170 7201
= 7823 7824
+ 7268 1
+ 5 7826
= 7271 7827
all 7828
spec 34 7147 1686
spec 7829 7145 7830
spec 7825 7150 7831
refl 7819
law 7833
subst 7822 7818 7668 7832 7834
spec 7548 7813 7549
subst 7817 7819 7669 7835 7836
* 7659 7211
+ 7553 7838
* 5 7592
* 7663 7592
+ 7840 7841
= 7842 1
+ 7543 7838
+ 7545 7841
= 7845 7546
= 7841 1
* 7659 5
* 7659 7146
+ 7848 7849
* 7663 17
* 7663 7171
+ 7851 7852
= 7853 1
+ 7145 7849
+ 7170 7852
= 7856 7194
= 7852 1
* 112 7146
* 1 7859
* 127 7171
* 5 7861
= 7862 59
= 7861 1
* 873 112
* 7139 127
= 7866 7007
refl 7865
law 7868
subst 7867 873 7146 7564 7869
= 1 7866
* 7139 1
* 127 817
= 7872 7873
all 7029
spec 86 112 1686
spec 7875 17 7876
spec 7874 112 7877
subst 7871 7865 7859 7878 7869
subst 7864 7865 7394 7870 7879
subst 7864 7394 7149 7408 7880
refl 7860
law 7882
subst 7863 7859 7149 7881 7883
* 7663 1
* 5 7015
= 7885 7886
spec 85 112 7012
spec 7887 7146 7888
subst 7858 7860 7150 7884 7889
refl 7855
law 7891
subst 7857 7849 7150 7890 7892
+ 1 7852
= 7853 7894
= 7851 1
* 1 148
* 5 146
= 7898 59
spec 7562 5 7563
refl 7897
law 7901
subst 7899 148 7144 7900 7902
spec 7887 5 7888
subst 7896 7897 7145 7903 7904
refl 7850
law 7906
subst 7895 7848 7145 7905 7907
subst 7854 7855 7813 7893 7908
* 7663 25
+ 7851 7885
= 7910 7911
* 17 225
* 7913 8
* 7913 5
* 7913 1
+ 7915 7916
= 7914 7917
all 7918
spec 74 7659 1686
spec 7919 5 7920
spec 7912 7146 7921
subst 7847 7850 7813 7909 7922
refl 7844
law 7924
subst 7846 7838 7813 7923 7925
+ 1 7841
= 7842 7927
refl 7839
law 7929
subst 7928 7553 7543 7558 7930
subst 7843 7844 7814 7926 7931
* 7664 1
+ 59 7885
= 7933 7934
spec 79 7659 6608
spec 7935 7211 7936
subst 7812 7839 7814 7932 7937
subst 7812 7814 7669 7837 7938
refl 7809
law 7940
subst 7811 7803 7669 7939 7941
+ 1 7806
= 7807 7943
= 7805 1
* 51 7146
+ 342 7946
* 51 7171
+ 2581 7948
= 7949 1
+ 5 7946
+ 17 7948
= 7952 25
spec 56 7146 1686
refl 7951
law 7955
subst 7953 7946 7146 7954 7956
+ 1 7948
= 7949 7958
spec 56 5 1686
refl 7947
law 7961
subst 7959 342 5 7960 7962
subst 7950 7951 7211 7957 7963
* 51 25
+ 2581 55
= 7965 7966
* 51 8
+ 342 55
= 7968 7969
all 7970
spec 74 51 1686
spec 7971 5 7972
spec 7967 7146 7973
subst 7945 7947 7211 7964 7974
refl 7804
law 7976
subst 7944 7802 7211 7975 7977
subst 7808 7809 7670 7942 7978
* 7665 1
+ 55 7933
= 7980 7981
spec 6698 7660 6699
spec 7982 7211 7983
subst 7667 7804 7670 7979 7984
subst 7667 7670 7590 7801 7985
* 7661 963
* 7665 7140
= 7988 7980
refl 7987
law 7990
subst 7989 963 7211 7568 7991
* 1 7140
= 7141 7993
= 1094 1
+ 7660 51
+ 7664 51
= 7997 1
+ 51 7659
+ 1 7999
+ 5 341
+ 51 8
= 8001 8002
spec 34 1 1686
spec 33 51 8004
spec 8003 7659 8005
+ 7659 51
+ 1 8007
+ 7663 51
+ 5 8009
= 8010 8
+ 7663 1
+ 1 7663
= 8012 8013
spec 15 7659 1686
spec 8014 51 8015
refl 8008
law 8017
subst 8011 8007 7999 8016 8018
+ 7664 1
+ 5 8012
= 8020 8021
spec 22 7659 6477
spec 8022 51 8023
subst 7998 8008 8000 8019 8024
subst 7998 8000 7661 8006 8025
s 7660
= 1 7997
+ 7660 0
s 8029
+ 7664 0
s 8031
= 8032 193
add0 7660
law 8034
refl 8030
law 8036
subst 8033 8029 7660 8035 8037
addS 7660 0
law 8039
subst 7998 8030 8027 8038 8040
refl 7996
law 8042
subst 8028 7996 8027 8041 8043
= 1094 193
= 231 1
* 7313 1
* 1843 5
= 8048 1
+ 55 817
+ 342 7369
= 8051 1
+ 1 817
+ 5 7369
= 8054 8
spec 7562 1 7563
refl 8053
law 8057
subst 8055 817 7659 8056 8058
+ 1 7369
= 8051 8060
refl 8050
law 8062
subst 8061 55 1 7074 8063
subst 8052 8053 7660 8059 8064
* 1843 1
+ 55 7015
= 8066 8067
spec 6698 112 6699
spec 8068 1 8069
subst 8049 8050 7660 8065 8070
= 231 64
refl 251
law 8073
subst 8072 246 7313 7536 8074
subst 8046 8047 7660 8071 8075
refl 962
law 8077
subst 8045 251 7660 8076 8078
subst 7995 8027 7996 8044 8079
subst 7995 7996 7661 8026 8080
refl 964
law 8082
subst 7994 962 7661 8081 8083
subst 7658 7987 7662 7992 8084
subst 7658 7662 7590 7986 8085
refl 965
law 8087
subst 7657 964 7590 8086 8088
subst 7143 7591 7156 7656 8089
subst 7143 7156 969 7586 8090
gen 8091
gen 8092
gen 8093
gen 8094
mp 974 7138 8095
intro 8096
imp 943 5868
all 8098
imp 8099 89
all 8100
imp 8101 89
imp 204 8102
all 8103
spec 8103 1 1686
spec 92 1 1686
mp 92 8105 8106
intro 8107
imp 263 5868
all 8109
imp 8110 89
all 8111
imp 8112 89
imp 219 8113
imp 8103 8114
all 8115
= 7 0
imp 8117 89
all 8118
imp 8119 89
imp 8120 952
all 8121
imp 8122 89
all 8123
imp 8124 89
imp 97 8125
ind 8103
* 6 112
s 8128
* 8129 1
* 279 0
s 8131
= 8130 8132
imp 8133 89
all 8134
imp 8135 89
imp 8120 8136
all 8137
spec 8123 0 1686
spec 181 1 1686
imp 97 186
imp 5114 8141
= 419 17
imp 8143 89
all 8144
imp 8145 89
imp 108 5154
imp 8146 8147
all 8148
spec 125 193 1686
spec 8149 0 8150
spec 8142 1 8151
mp 8120 8152 1686
spec 97 1 1686
mp 97 8153 8154
mp 180 8140 8155
intro 8156
dne 8157
intro 8158
gen 8159
mp 8138 8139 8160
intro 8161
intro 8162
mp 8126 8127 8163
spec 5802 5 5803
mp 102 8165 5805
mp 219 8166 1686
mp 204 1686 8167
= 7 223
imp 8169 89
all 8170
imp 8171 89
* 5259 17
s 8173
= 5878 8174
imp 8175 89
all 8176
imp 8177 89
imp 8172 8178
all 8179
imp 8180 89
all 8181
imp 8182 89
* 904 5
= 8184 6096
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
all 8189
= 113 112
imp 8191 89
all 8192
imp 8193 89
* 1018 5
= 8195 6108
imp 8196 89
all 8197
imp 8198 89
imp 8199 89
all 8200
imp 8201 89
imp 5861 8202
imp 6034 8203
imp 5257 8204
imp 1736 8205
imp 4773 5307
imp 808 8207
all 8208
* 1113 5
s 6134
= 8210 8211
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 219 8218
imp 5388 8219
imp 8209 8220
imp 5303 8221
all 8222
= 341 515
imp 8224 89
all 8225
imp 8226 89
= 59 655
imp 8228 89
all 8229
imp 8230 89
imp 888 8231
imp 808 8232
all 8233
* 1145 5
* 2781 1
s 8236
= 8235 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 219 8244
imp 899 8245
imp 8234 8246
imp 8227 8247
all 8248
all 8249
spec 920 112 1686
spec 8250 17 8251
spec 8223 17 8252
spec 8206 5 8253
mp 884 8254 1686
mp 895 8255 1686
spec 92 17 1686
mp 8194 8256 8257
mp 1166 8258 1686
= 7 226
imp 8260 89
all 8261
imp 8262 89
* 6239 17
s 8264
= 6271 8265
imp 8266 89
all 8267
imp 8268 89
imp 8263 8269
all 8270
imp 8271 89
all 8272
imp 8273 89
= 7 568
imp 8275 89
all 8276
imp 8277 89
* 5548 1
* 5582 17
s 8280
= 8279 8281
imp 8282 89
all 8283
imp 8284 89
imp 8278 8285
all 8286
imp 8287 89
all 8288
imp 8289 89
* 127 8265
+ 8291 17
* 6239 8292
s 8293
= 6271 8294
imp 8295 89
all 8296
imp 8297 89
imp 8263 8298
all 8299
* 17 6096
+ 8301 1
spec 8288 8302 1686
* 1145 1
= 8304 5
imp 8305 89
all 8306
imp 8307 89
s 6348
* 5932 8309
* 112 8309
+ 8311 5
* 5259 8312
s 8313
= 1 8294
* 6239 1
s 8316
* 127 8317
+ 8318 1
* 6239 8319
s 8320
* 6241 8317
= 8321 8322
* 5582 1
s 8324
* 5 8325
+ 8326 1
* 5582 8327
s 8328
* 5582 5
s 8330
* 8331 8325
= 8329 8332
all 8333
spec 931 5259 1686
spec 8334 112 8335
spec 8323 5 8336
refl 8314
law 8338
subst 8315 8314 8310 8337 8339
= 1 127
imp 8341 89
* 6241 8265
= 6271 8343
imp 8344 89
all 8345
imp 8346 89
* 5582 225
s 8348
= 8304 8349
imp 8350 89
all 8351
imp 8352 89
* 8349 5
= 8304 8354
imp 8355 89
all 8356
imp 8357 89
imp 8353 8358
= 6191 17
imp 8360 89
all 8361
imp 8362 89
= 6191 69
imp 8364 89
all 8365
imp 8366 89
imp 8363 8367
all 8368
* 193 567
s 8370
spec 828 8371 1686
spec 8369 5932 8372
spec 8359 8309 8373
= 7 225
imp 8375 89
all 8376
imp 8377 89
= 8279 8349
imp 8379 89
all 8380
imp 8381 89
imp 6268 8382
spec 8383 1 1686
spec 210 1 1686
spec 209 127 8385
spec 831 1 1686
spec 830 127 8387
mp 8263 8388 1686
mp 4619 8386 8389
mp 8342 8390 1686
mp 8378 8384 8391
mp 6275 8374 8392
mp 8347 1686 8393
intro 8394
* 5582 112
s 8396
* 8349 8397
= 8279 8398
imp 8399 89
all 8400
imp 8401 89
= 1 5
refl 1
law 8404
subst 8403 1 127 1686 8405
* 568 655
s 8407
* 8408 1
= 8409 5
imp 8410 89
all 8411
imp 8412 89
* 8309 5932
= 1 8343
* 6241 1
* 1 6241
= 8416 8417
spec 66 5932 1686
spec 8418 8309 8419
refl 8310
law 8421
subst 8415 8310 8414 8420 8422
* 2732 1
= 8424 8265
imp 8425 89
all 8426
imp 8427 89
= 8409 8397
imp 8429 89
all 8430
imp 8431 89
* 8397 5
= 8409 8433
imp 8434 89
all 8435
imp 8436 89
imp 8432 8437
* 516 558
s 8439
* 8440 1
= 8441 17
imp 8442 89
all 8443
imp 8444 89
= 8441 69
imp 8446 89
all 8447
imp 8448 89
imp 8445 8449
all 8450
spec 828 2677 1686
spec 8451 8309 8452
spec 8438 5932 8453
* 2677 17
= 8455 8309
spec 8426 17 1686
mp 8456 8457 1686
intro 8458
mp 8428 8454 8459
subst 8413 8414 8310 8423 8460
subst 8402 127 1 8406 8461
mp 8347 1686 8462
intro 8463
mp 8342 8395 8464
intro 8465
dne 8466
subst 8308 8310 8314 8340 8467
intro 8468
gen 8469
mp 8300 8303 8470
intro 8471
mp 8290 1686 8472
intro 8473
gen 8474
mp 8187 1686 8475
intro 8476
dne 8477
mp 8274 1686 8478
intro 8479
gen 8480
mp 8190 8259 8481
intro 8482
dne 8483
mp 8183 1686 8484
intro 8485
gen 8486
mp 8101 8168 8487
intro 8488
dne 8489
intro 8490
intro 8491
gen 8492
mp 8116 8164 8493
mp 8104 8108 8494
intro 8495
intro 8496
gen 8497
gen 8498
mp 961 8097 8499
intro 8500
s 148
* 17 8502
+ 8503 5
* 112 8504
s 8505
= 8506 1
* 17 17
* 5 8508
* 1 8509
* 1 17
+ 8511 7168
+ 8510 8512
+ 51 8513
s 873
* 8515 8502
= 1 8516
= 8516 1
+ 51 7168
+ 51 8511
* 8519 8520
+ 51 7146
+ 51 7144
* 8522 8523
= 8524 1
+ 8510 7168
+ 8520 8526
* 5 7149
+ 8528 7146
+ 8523 8529
= 8530 1
+ 8511 8526
+ 51 8532
+ 7144 8529
+ 51 8534
= 8535 341
+ 8528 1
+ 7144 8537
+ 7144 1
+ 8528 8539
= 8538 8540
+ 7169 8
+ 7169 1
+ 5 8543
= 8542 8544
all 8545
spec 34 8511 1686
spec 8546 8510 8547
spec 8541 7168 8548
refl 8533
law 8550
subst 8536 8532 8513 8549 8551
+ 8523 1
+ 51 8539
= 8553 8554
+ 6694 1
= 8556 8002
all 8557
spec 23 51 1686
spec 8558 8511 8559
spec 8555 8526 8560
subst 8531 8533 8514 8552 8561
* 51 8520
* 7168 8520
+ 8563 8564
* 51 8523
* 7146 8523
+ 8566 8567
= 8568 1
+ 8520 8564
+ 8523 8567
= 8571 8553
= 8567 1
+ 7168 8510
+ 7146 1
+ 1 7146
= 8575 8576
spec 15 7168 1686
spec 8577 8510 8578
* 7168 8511
+ 7466 8580
* 7146 51
* 7146 7144
+ 8582 8583
= 8584 1
+ 7168 8580
+ 7146 8583
= 8587 8575
= 8583 1
* 1 8508
* 5 8590
* 5 7148
* 17 8592
= 8593 1
* 64 8508
spec 7475 8508 7476
* 59 8508
* 69 7148
* 1 7148
= 8598 8599
= 70 8511
spec 66 5 1686
spec 8601 1 8602
refl 8597
law 8604
subst 8600 59 64 8603 8605
= 1 8598
* 148 1
* 112 59
= 8608 8609
all 8610
spec 86 5 1686
spec 8611 1 8612
spec 84 8508 8613
subst 8607 8597 8591 8614 8605
subst 8594 8597 8595 8606 8615
subst 8594 8595 8510 8596 8616
* 17 8511
* 5 8618
* 112 7144
* 17 8620
= 8621 70
= 8620 1
* 8511 17
* 7144 1
* 5 817
= 8625 8626
spec 85 17 7012
spec 8627 17 8628
* 70 17
* 148 112
= 8631 7659
= 817 7659
spec 66 17 1686
spec 8633 1 8634
refl 8630
law 8636
subst 8632 70 8511 8635 8637
= 1 8631
spec 7405 1 7406
spec 8610 17 8640
subst 8639 8630 8618 8641 8637
subst 8623 8630 8624 8638 8642
subst 8623 8624 8590 8629 8643
refl 8619
law 8645
subst 8622 8618 8590 8644 8646
* 17 817
= 7493 8648
spec 8611 17 8612
spec 8649 8511 8650
subst 8589 8619 8591 8647 8651
subst 8589 8591 8510 8617 8652
refl 8586
law 8654
subst 8588 8580 8510 8653 8655
+ 1 8583
= 8584 8657
spec 53 7168 1686
refl 8581
law 8660
subst 8658 7466 7168 8659 8661
subst 8585 8586 8574 8656 8662
* 7146 341
+ 8582 7493
= 8664 8665
* 7171 8
* 7171 5
+ 8668 7399
= 8667 8669
all 8670
spec 74 7168 1686
spec 8671 51 8672
spec 8666 8511 8673
subst 8573 8581 8574 8663 8674
subst 8573 8574 8526 8579 8675
refl 8570
law 8677
subst 8572 8564 8526 8676 8678
+ 1 8567
= 8568 8680
= 8566 1
* 51 51
* 51 8511
+ 8683 8684
* 51 7144
+ 8683 8686
= 8687 1
+ 51 8684
+ 51 8686
= 8690 341
spec 56 8511 1686
refl 8689
law 8693
subst 8691 8684 8511 8692 8694
+ 1 8686
= 8687 8696
spec 56 51 1686
refl 8685
law 8699
subst 8697 8683 51 8698 8700
subst 8688 8689 8520 8695 8701
* 51 341
+ 8683 55
= 8703 8704
spec 7971 51 7972
spec 8705 8511 8706
subst 8682 8685 8520 8702 8707
refl 8565
law 8709
subst 8681 8563 8520 8708 8710
subst 8569 8570 8527 8679 8711
* 8522 1
+ 55 7493
= 8713 8714
spec 6698 7168 6699
spec 8715 8520 8716
subst 8525 8565 8527 8712 8717
subst 8525 8527 8514 8562 8718
* 8519 922
* 8522 8502
= 8721 8713
= 8502 1
+ 8511 51
+ 1 7144
= 8539 8725
spec 15 8511 1686
spec 8726 51 8727
s 8511
+ 7144 51
= 1 8730
= 8730 1
+ 8511 0
s 8733
+ 7144 0
s 8735
= 8736 193
add0 8511
law 8738
refl 8734
law 8740
subst 8737 8733 8511 8739 8741
addS 8511 0
law 8743
subst 8732 8734 8729 8742 8744
refl 8724
law 8746
subst 8731 8724 8729 8745 8747
= 8502 193
refl 922
law 8750
subst 8749 70 8511 8635 8751
subst 8723 8729 8724 8748 8752
subst 8723 8724 8520 8728 8753
refl 8720
law 8755
subst 8722 922 8520 8754 8756
* 1 8502
= 8516 8758
= 8515 1
+ 7168 51
spec 8577 51 8578
s 7168
+ 7146 51
= 1 8764
= 8764 1
+ 7168 0
s 8767
+ 7146 0
s 8769
= 8770 193
add0 7168
law 8772
refl 8768
law 8774
subst 8771 8767 7168 8773 8775
addS 7168 0
law 8777
subst 8766 8768 8763 8776 8778
refl 8761
law 8780
subst 8765 8761 8763 8779 8781
= 8515 193
spec 8633 5 8634
refl 927
law 8785
subst 8783 69 7168 8784 8786
subst 8760 8763 8761 8782 8787
subst 8760 8761 8519 8762 8788
refl 928
law 8790
subst 8759 927 8519 8789 8791
subst 8518 8720 8521 8757 8792
subst 8518 8521 8514 8719 8793
subst 8517 928 8514 8794 8791
+ 8513 51
+ 7144 7146
+ 8528 8797
+ 8798 51
= 8799 1
+ 51 8512
+ 8510 8801
+ 8528 341
+ 51 8537
= 8803 8804
* 17 7174
+ 8806 8
+ 8806 1
+ 5 8808
= 8807 8809
all 8810
spec 34 8510 1686
spec 8811 51 8812
spec 8805 8512 8813
+ 8512 51
+ 8510 8815
+ 8797 51
+ 8528 8817
= 8818 8537
= 8817 1
+ 8511 8519
+ 7144 341
= 8822 8554
spec 8546 51 8547
spec 8823 7168 8824
+ 8511 8761
+ 7144 8764
= 8827 8539
refl 8826
law 8829
subst 8828 8761 8519 8762 8830
+ 8797 1
+ 7144 8575
= 8832 8833
+ 7169 5
+ 8835 1
= 8836 8542
all 8837
spec 23 8511 1686
spec 8838 7168 8839
spec 8834 51 8840
subst 8820 8826 8821 8831 8841
subst 8820 8821 8801 8825 8842
refl 8816
law 8844
subst 8819 8815 8801 8843 8845
+ 8798 1
+ 8528 8832
= 8847 8848
+ 8806 5
+ 8850 1
= 8851 8807
all 8852
spec 23 8510 1686
spec 8853 8512 8854
spec 8849 51 8855
subst 8800 8816 8802 8846 8856
subst 8800 8802 8514 8814 8857
s 8513
= 1 8799
+ 8513 0
s 8861
+ 8798 0
s 8863
= 8864 193
add0 8513
law 8866
refl 8862
law 8868
subst 8865 8861 8513 8867 8869
addS 8513 0
law 8871
subst 8800 8862 8859 8870 8872
refl 8796
law 8874
subst 8860 8796 8859 8873 8875
= 8506 193
= 8505 1
* 1 7168
+ 8879 5
+ 1 8880
* 17 8881
* 5 7146
+ 8883 17
+ 5 8884
* 112 8885
= 8886 1
* 17 8880
+ 70 8888
* 112 8884
+ 148 8890
= 8891 1
+ 8511 8888
+ 7144 8890
= 8894 8539
= 8890 1
* 17 8879
+ 8897 69
* 112 8883
+ 8899 873
= 8900 1
+ 8510 69
+ 8528 873
= 8903 8537
refl 8902
law 8905
subst 8904 69 7168 8784 8906
+ 1 873
= 8900 8908
= 8899 1
* 17 7168
* 1 8911
* 5 7859
= 8913 59
= 7859 1
* 7168 17
spec 8649 17 8650
* 69 17
= 7865 7659
refl 8918
law 8920
subst 8919 69 7168 8784 8921
= 1 7865
* 873 1
* 112 70
= 8924 8925
spec 7405 5 7406
spec 8926 17 8927
subst 8923 8918 8911 8928 8921
subst 8915 8918 8916 8922 8929
subst 8915 8916 8509 8917 8930
refl 8912
law 8932
subst 8914 8911 8509 8931 8933
* 8511 7168
spec 8627 7168 8628
* 70 7168
* 148 7146
= 8938 7147
refl 8937
law 8940
subst 8939 70 8511 8635 8941
= 1 8938
spec 8610 7168 8640
subst 8943 8937 8897 8944 8941
subst 8910 8937 8935 8942 8945
subst 8910 8935 8912 8936 8946
subst 8910 8912 8510 8934 8947
refl 8898
law 8949
subst 8909 8897 8510 8948 8950
subst 8901 8902 8526 8907 8951
+ 8883 1
* 112 8953
+ 8899 817
= 8954 8955
spec 7372 8879 7373
spec 8956 5 8957
subst 8896 8898 8526 8952 8958
refl 8893
law 8960
subst 8895 8888 8526 8959 8961
+ 1 8890
= 8891 8963
refl 8889
law 8965
subst 8964 70 8511 8635 8966
subst 8892 8893 8532 8962 8967
spec 7372 1 7373
spec 6544 8880 8969
subst 8887 8889 8532 8968 8970
subst 8887 8532 8513 8549 8971
= 8505 817
= 8504 1
+ 8880 1
+ 8884 5
= 8976 1
+ 8879 13
+ 8883 8
+ 5 8953
= 8979 8980
* 17 7171
+ 8982 8
+ 8982 1
+ 5 8984
= 8983 8985
all 8986
spec 34 8879 1686
spec 8987 1 8988
spec 8981 5 8989
+ 8879 8
+ 8883 18
= 8992 8953
refl 8991
law 8994
subst 8993 8 13 6719 8995
+ 8884 1
+ 8883 25
= 8997 8998
+ 8982 5
+ 9000 1
= 9001 8983
all 9002
spec 23 8879 1686
spec 9003 5 9004
spec 8999 1 9005
subst 8977 8991 8978 8996 9006
subst 8977 8978 8881 8990 9007
= 8504 13
= 8503 1
* 5 8520
* 17 8523
= 9012 1
+ 5 8879
spec 5839 8879 5840
* 5 8511
+ 6528 9016
* 17 7144
+ 6531 9018
= 9019 1
+ 5 9016
+ 17 9018
= 9022 25
= 9018 1
* 64 17
spec 7475 17 7476
* 59 17
* 69 112
= 9028 7659
refl 9027
law 9030
subst 9029 59 64 8603 9031
= 1 9028
spec 84 17 8613
subst 9033 9027 9016 9034 9031
subst 9024 9027 9025 9032 9035
subst 9024 9025 8879 9026 9036
refl 9021
law 9038
subst 9023 9016 8879 9037 9039
+ 1 9018
= 9019 9041
refl 9017
law 9043
subst 9042 6528 5 6554 9044
subst 9020 9021 9014 9040 9045
spec 6561 8511 6562
subst 9013 9017 9014 9046 9047
subst 9013 9014 8880 9015 9048
= 8503 70
refl 923
law 9051
subst 9050 922 8520 8754 9052
subst 9010 9011 8880 9049 9053
refl 924
law 9055
subst 9009 923 8880 9054 9056
subst 8974 8975 8881 9008 9057
refl 925
law 9059
subst 8973 924 8881 9058 9060
subst 8878 8882 8513 8972 9061
refl 926
law 9063
subst 8877 925 8513 9062 9064
subst 8507 8859 8796 8876 9065
subst 8507 8796 8514 8858 9066
subst 8507 8514 928 8795 9067
gen 9068
gen 9069
gen 9070
mp 932 8501 9071
intro 9072
* 4927 5
* 2677 1
s 9075
= 9074 9076
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
= 58 225
imp 9084 89
all 9085
spec 5256 193 1686
spec 490 1 1686
mp 490 9087 9088
= 113 127
imp 9090 89
all 9091
imp 9092 89
imp 1064 186
imp 5076 9094
spec 8149 17 8150
spec 9095 112 9096
+ 193 5
= 9098 17
spec 941 5 1686
+ 6 17
= 9101 1
+ 51 13
+ 168 5
= 1 9104
= 9104 1
+ 1732 5
= 9107 1
+ 51 18
= 9109 341
refl 8002
law 9111
subst 9110 8 13 6719 9112
+ 1732 1
+ 51 25
= 9114 9115
spec 8558 5 8559
spec 9116 1 9117
subst 9108 8002 9103 9113 9118
= 9104 13
= 168 1
+ 5 51
spec 5839 51 5840
= 1 1776
= 1776 1
+ 5 0
s 9126
= 1785 193
add0 5
law 9129
refl 9127
law 9131
subst 9128 9126 5 9130 9132
addS 5 0
law 9134
subst 9125 9127 6 9133 9135
refl 9122
law 9137
subst 9124 9122 6 9136 9138
subst 9121 9122 6694 9123 9139
refl 7
law 9141
subst 9120 6 6694 9140 9142
subst 9106 8556 9103 9119 9143
subst 9105 7 9103 9144 9142
+ 341 5
spec 8558 1 8559
spec 8557 5 9147
= 9101 42
= 6 1
+ 1 51
spec 15 1 1686
spec 14 51 9152
= 1 9122
= 9122 1
+ 1 0
s 9156
= 9127 193
add0 1
law 9159
refl 9157
law 9161
subst 9158 9156 1 9160 9162
addS 1 0
law 9164
subst 9155 9157 193 9163 9165
refl 9151
law 9167
subst 9154 9151 193 9166 9168
subst 9150 9151 341 9153 9169
refl 9098
law 9171
subst 9149 193 341 9170 9172
subst 9102 9146 9103 9148 9173
subst 9102 9103 7 9145 9174
subst 9102 7 17 1686 9175
mp 9099 9100 9176
intro 9177
mp 943 9097 9178
mp 9093 9179 1686
mp 5861 9089 9180
* 5414 5
s 8424
= 9182 9183
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
all 9188
imp 9189 89
* 4927 1
* 4926 4926
* 4926 9192
s 9193
= 9191 9194
imp 9195 89
all 9196
= 341 4926
imp 9198 89
all 9199
imp 9200 89
spec 871 900 1686
= 341 231
imp 9203 89
all 9204
imp 9205 89
imp 808 9206
imp 6042 9207
spec 815 168 1686
spec 9208 225 9209
mp 6038 9210 6073
mp 5303 9211 1686
mp 9201 9202 9212
* 226 655
s 9214
* 9215 5
s 8409
= 9216 9217
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
* 223 17
* 223 5413
* 9225 9226
+ 9227 5
* 5414 9228
= 9229 9183
imp 9230 89
all 9231
imp 9232 89
* 246 4926
* 1700 9234
+ 9235 1
spec 9222 9236 1686
* 4927 9236
* 2677 9235
s 9239
= 9238 9240
spec 9231 9235 1686
= 9229 1
* 4927 9235
+ 9244 9191
* 5414 9227
+ 9246 9182
= 9247 1
+ 9244 9194
* 5413 5413
* 5413 9250
s 9251
+ 9246 9252
= 9253 1
* 1017 9235
s 9255
+ 9244 9256
* 3335 9227
s 9258
+ 9246 9259
= 9260 1
+ 4927 1017
* 9262 9235
s 9263
+ 5414 3335
* 9265 9227
s 9266
* 1 9227
s 9268
= 9267 9269
= 1 2732
= 2732 1
+ 246 168
* 9273 567
s 9274
+ 223 246
* 9276 515
s 9277
= 9278 1
+ 4926 1017
s 9280
= 1 9265
+ 5414 1
+ 5413 1
s 9284
= 9283 9285
spec 11 4926 1686
spec 9286 1017 9287
refl 9262
law 9289
subst 9282 9262 9281 9288 9290
= 9278 193
* 9276 1
+ 234 251
= 9293 9294
+ 226 5
* 9296 1
* 226 1
+ 9298 59
= 9297 9299
all 9300
spec 80 246 1686
spec 9301 168 9302
spec 9295 567 9303
refl 9275
law 9305
subst 9292 9274 9280 9304 9306
subst 9279 9281 9262 9291 9307
* 1 515
s 9309
= 2732 9310
+ 246 17
s 9312
= 1 9276
addS 246 17
law 9315
refl 9273
law 9317
subst 9314 9273 9313 9316 9318
+ 223 112
= 1 9320
refl 9312
law 9322
subst 9321 9312 127 1686 9323
subst 1839 127 9312 9324 1841
subst 1845 9313 9273 9319 9325
refl 2677
law 9327
subst 9311 223 9273 9326 9328
subst 9272 9275 9262 9308 9329
subst 9271 2677 9262 9330 9328
refl 9264
law 9332
subst 9270 9262 2677 9331 9333
+ 9244 9255
s 9335
+ 9246 9258
s 9337
= 9338 193
= 1 9266
* 9265 1
* 5414 1
* 3335 1
+ 9342 9343
= 9341 9344
+ 9215 5
* 9346 1
* 9215 1
+ 9348 59
= 9347 9349
all 9350
spec 80 4927 1686
spec 9351 1017 9352
spec 9345 9235 9353
refl 9263
law 9355
subst 9340 9263 9335 9354 9356
refl 9336
law 9358
subst 9339 9335 9263 9357 9359
addS 9244 9255
law 9361
subst 9261 9336 9264 9360 9362
subst 9261 9264 9240 9334 9363
+ 9246 193
= 9253 9365
= 1 9258
= 9258 1
* 168 1700
* 567 9234
* 9369 9370
* 515 9226
* 1 9372
= 9373 9251
* 246 9225
= 1 9375
= 9375 1
* 168 5
* 246 9378
* 246 17
* 223 9380
= 9381 234
refl 9379
law 9383
subst 9382 9378 567 1686 9384
+ 8883 7144
+ 7168 9386
+ 5 9387
= 1 9381
= 9381 1
+ 5 7168
* 7313 9391
* 1843 7151
= 9393 1
+ 9391 9386
+ 7151 1
+ 17 8575
= 9396 9397
spec 6434 7168 6435
spec 9398 9386 9399
* 51 9391
* 112 9391
+ 9401 9402
* 51 7151
* 127 7151
+ 9404 9405
= 9406 1
+ 9391 9402
+ 7151 9405
= 9409 9396
= 9405 1
+ 7144 8883
+ 1 7169
= 8543 9413
spec 15 7144 1686
spec 9414 8883 9415
* 112 7168
+ 148 9417
* 127 7146
+ 146 9419
= 9420 1
+ 7144 9417
+ 7169 9419
= 9423 8543
= 9419 1
* 5 873
* 17 7139
= 9427 70
refl 9426
law 9429
subst 9428 873 7146 7564 9430
* 7144 17
* 7169 1
* 17 7015
= 9433 9434
spec 8611 112 8612
spec 9435 17 9436
* 148 17
* 146 112
= 9439 7659
refl 9438
law 9441
subst 9440 148 7144 7900 9442
= 1 9439
* 146 1
* 127 70
= 9445 9446
spec 7875 5 7876
spec 9447 17 9448
subst 9444 9438 9417 9449 9442
subst 9425 9438 9432 9443 9450
subst 9425 9432 9426 9437 9451
subst 9425 9426 8883 9431 9452
refl 9422
law 9454
subst 9424 9417 8883 9453 9455
+ 1 9419
= 9420 9457
refl 9418
law 9459
subst 9458 148 7144 7900 9460
subst 9421 9422 9412 9456 9461
* 127 25
+ 146 7015
= 9463 9464
* 225 8
+ 7017 6691
= 9466 9467
all 9468
spec 74 112 1686
spec 9469 5 9470
spec 9465 7168 9471
subst 9411 9418 9412 9462 9472
subst 9411 9412 9386 9416 9473
refl 9408
law 9475
subst 9410 9402 9386 9474 9476
+ 1 9405
= 9406 9478
= 9404 1
* 51 7168
+ 342 9481
+ 2581 7946
= 9483 1
+ 5 9481
+ 17 7946
= 9486 25
spec 56 7168 1686
refl 9485
law 9489
subst 9487 9481 7168 9488 9490
+ 1 7946
= 9483 9492
refl 9482
law 9494
subst 9493 342 5 7960 9495
subst 9484 9485 9391 9491 9496
spec 7967 7168 7973
subst 9480 9482 9391 9497 9498
refl 9403
law 9500
subst 9479 9401 9391 9499 9501
subst 9407 9408 9395 9477 9502
spec 8068 9391 8069
subst 9394 9403 9395 9503 9504
subst 9394 9395 9388 9400 9505
* 7313 9378
* 1843 9380
= 9508 8066
= 9380 1
* 1732 5
* 7313 17
= 9512 1
+ 342 69
+ 2581 873
= 9515 1
+ 5 69
+ 17 873
= 9518 25
refl 9517
law 9520
subst 9519 69 7168 8784 9521
= 9515 8908
refl 9514
law 9524
subst 9523 342 5 7960 9525
subst 9516 9517 9391 9522 9526
= 8047 8050
spec 6698 17 6699
spec 9528 5 9529
subst 9513 9514 9391 9527 9530
= 9380 8511
refl 9378
law 9533
subst 9532 168 1732 1800 9534
subst 9510 9511 9391 9531 9535
refl 9507
law 9537
subst 9509 9378 9391 9536 9538
* 1 9380
= 9381 9540
subst 9541 246 7313 7536 9384
subst 9390 9507 9392 9539 9542
subst 9390 9392 9388 9506 9543
subst 9389 9379 9388 9544 9384
+ 5 7144
* 1732 9546
+ 17 7169
* 7313 9548
= 9549 1
+ 7168 8883
+ 9546 9551
+ 7146 8982
+ 9548 9553
= 9554 1
+ 7144 9551
+ 5 9556
+ 7169 9553
+ 17 9558
= 9559 25
= 9558 1
+ 7168 9412
+ 7169 8982
+ 7146 9563
= 9564 8575
refl 9562
law 9566
subst 9565 9412 9386 9416 9567
+ 7169 8575
+ 7146 8543
= 9569 9570
+ 7284 8
+ 7284 1
+ 5 9573
= 9572 9574
all 9575
spec 34 7144 1686
spec 9576 7168 9577
spec 9571 8883 9578
subst 9561 9562 9387 9568 9579
refl 9557
law 9581
subst 9560 9556 9387 9580 9582
+ 9548 1
+ 17 8543
= 9584 9585
spec 6434 7144 6435
spec 9586 9551 9587
subst 9555 9557 9388 9583 9588
* 51 9546
* 17 9546
+ 9590 9591
* 51 9548
* 112 9548
+ 9593 9594
= 9595 1
+ 9546 9591
+ 9548 9594
= 9598 9584
= 9594 1
+ 69 9018
* 112 7169
+ 873 9602
= 9603 1
+ 7168 9018
+ 7146 9602
= 9606 8575
= 9602 1
* 7168 112
spec 8649 112 8650
* 873 127
= 9611 7007
refl 9028
law 9613
subst 9612 69 7168 8784 9614
= 1 9611
spec 8926 112 8927
subst 9616 9028 9018 9617 9614
subst 9608 9028 9609 9615 9618
subst 9608 9609 8883 9610 9619
refl 9605
law 9621
subst 9607 9018 8883 9620 9622
+ 1 9602
= 9603 9624
refl 9601
law 9626
subst 9625 69 7168 8784 9627
subst 9604 9605 9551 9623 9628
* 112 25
+ 873 817
= 9630 9631
spec 7372 5 7373
spec 9632 7144 9633
subst 9600 9601 9551 9629 9634
refl 9597
law 9636
subst 9599 9591 9551 9635 9637
+ 1 9594
= 9595 9639
= 9593 1
+ 342 8686
* 51 7169
+ 2581 9643
= 9644 1
+ 5 8686
+ 17 9643
= 9647 25
spec 56 7144 1686
refl 9646
law 9650
subst 9648 8686 7144 9649 9651
+ 1 9643
= 9644 9653
refl 9642
law 9655
subst 9654 342 5 7960 9656
subst 9645 9646 9546 9652 9657
spec 7967 7144 7973
subst 9641 9642 9546 9658 9659
refl 9592
law 9661
subst 9640 9590 9546 9660 9662
subst 9596 9597 9552 9638 9663
spec 9528 9546 9529
subst 9550 9592 9552 9664 9665
subst 9550 9552 9388 9589 9666
* 1732 1700
* 7313 9225
= 9669 8047
= 9225 1
* 7313 5
* 1843 17
= 9673 1
+ 342 148
+ 2581 146
= 9676 1
+ 5 148
+ 17 146
= 9679 25
refl 9678
law 9681
subst 9680 148 7144 7900 9682
+ 1 146
= 9676 9684
refl 9675
law 9686
subst 9685 342 5 7960 9687
subst 9677 9678 9546 9683 9688
spec 8068 5 8069
subst 9674 9675 9546 9689 9690
= 9225 8511
refl 1700
law 9693
subst 9692 246 7313 7536 9694
subst 9671 9672 9546 9691 9695
refl 9668
law 9697
subst 9670 1700 9546 9696 9698
* 1 9225
= 9375 9700
refl 9369
law 9702
subst 9701 168 1732 1800 9703
subst 9377 9668 9547 9699 9704
subst 9377 9547 9388 9667 9705
subst 9377 9388 9379 9545 9706
subst 9377 9379 4926 9385 9707
subst 9376 9369 4926 9708 9703
* 5413 1
= 9710 9251
= 1 9372
= 9372 1
* 567 246
* 9714 4926
* 515 223
* 9716 5413
* 1 5413
= 9717 9718
* 515 1
= 9720 9309
spec 66 567 1686
spec 9721 246 9722
refl 9715
law 9724
subst 9719 9714 4926 9723 9725
= 1 9717
* 9716 1
* 515 234
= 9728 9729
* 655 5
* 9731 1
* 655 59
= 9732 9733
all 9734
spec 86 567 1686
spec 9735 246 9736
spec 9730 4926 9737
subst 9727 9715 9370 9738 9725
subst 9713 9715 9192 9726 9739
refl 9370
law 9741
subst 9712 9370 9192 9740 9742
refl 9193
law 9744
subst 9711 9192 9370 9743 9745
subst 9374 4926 9369 9709 9746
* 9225 1
* 3335 9748
* 9375 9720
= 9749 9750
* 3354 59
* 655 1
* 231 9753
= 9752 9754
all 9755
* 2447 59
* 664 70
= 9757 9758
all 9759
all 9760
spec 879 168 1686
spec 9761 567 9762
spec 9756 1700 9763
spec 9751 9234 9764
subst 9368 9371 9193 9747 9765
refl 9255
law 9767
subst 9367 9255 9193 9766 9768
refl 9249
law 9770
subst 9366 9193 9255 9769 9771
subst 9254 9257 9240 9364 9772
+ 9246 1
= 9247 9774
refl 9245
law 9776
subst 9775 9191 9194 1686 9777
subst 9248 9249 9240 9773 9778
+ 9227 1
* 5414 9780
+ 9246 9342
= 9781 9782
* 9215 8
+ 9216 9348
= 9784 9785
all 9786
spec 74 4927 1686
spec 9787 9235 9788
spec 9783 1 9789
subst 9243 9245 9240 9779 9790
mp 9241 9242 9791
intro 9792
mp 9233 9237 9793
intro 9794
mp 9224 1686 9795
intro 9796
gen 9797
mp 9197 9213 9798
intro 9799
dne 9800
mp 9190 1686 9801
intro 9802
gen 9803
mp 9086 9181 9804
intro 9805
dne 9806
mp 9083 1686 9807
intro 9808
gen 9809
mp 218 1686 9810
intro 9811
dne 9812
intro 9813
intro 9814
intro 9815
intro 9816
gen 9817
gen 9818
gen 9819
gen 9820
mp 921 9073 9821
intro 9822
* 7139 69
= 9824 1
* 112 83
* 112 69
* 127 9827
= 9828 1
* 112 7474
* 146 148
= 1 9831
spec 9447 70 9448
refl 875
law 9834
subst 9832 875 9830 9833 9835
= 9828 7015
= 9827 1
* 17 148
= 1 9839
= 9839 1
= 9839 70
refl 7474
law 9843
subst 9842 70 8511 8635 9844
subst 9841 9016 8879 9037 9845
subst 9840 7474 8879 9846 9844
* 17 64
= 9417 1
* 1 69
= 9426 59
refl 9850
law 9852
subst 9851 69 7168 8784 9853
* 8511 5
spec 8627 5 8628
* 70 5
= 9438 8511
refl 9857
law 9859
subst 9858 70 8511 8635 9860
= 1 9438
spec 8610 5 8640
subst 9862 9857 9848 9863 9860
subst 9849 9857 9855 9861 9864
subst 9849 9855 9850 9856 9865
subst 9849 9850 8879 9854 9866
= 9827 817
refl 83
law 9869
subst 9868 59 64 8603 9870
subst 9838 9848 8879 9867 9871
subst 9838 8879 7474 9847 9872
refl 9826
law 9874
subst 9837 83 7474 9873 9875
subst 9829 9830 875 9836 9876
spec 7874 59 7877
subst 9825 9826 875 9877 9878
gen 9879
gen 9880
gen 9881
gen 9882
mp 880 9823 9883
intro 9884
spec 862 1 1686
mp 808 9886 1686
* 168 1
* 17 8508
s 9889
= 9888 9890
imp 9891 89
all 9892
imp 9893 89
s 59
* 6 9895
= 9896 866
spec 9892 9895 1686
s 64
* 193 9899
* 1 1
* 1 9901
s 9902
= 9900 9903
subst 5562 5 193 1686 5564
* 6 5
s 9906
* 3840 9907
= 9908 1
+ 9901 9902
+ 9901 9910
+ 9901 9911
+ 1 9912
+ 1 9913
+ 1 9914
+ 51 9915
+ 51 9916
* 193 193
* 193 9918
s 9919
* 6 6
* 6 9921
s 9922
= 1 9923
= 9923 1
+ 9916 51
+ 864 865
+ 864 9927
+ 864 9928
+ 5 9929
+ 5 9930
+ 5 9931
+ 51 9932
+ 9933 51
= 9934 1
+ 9915 51
+ 51 9936
+ 9932 51
+ 51 9938
= 9939 341
= 9938 1
+ 51 9914
+ 1 9942
spec 8003 9914 8005
+ 9914 51
+ 1 9945
+ 9931 51
+ 5 9947
= 9948 8
= 9947 1
+ 51 9913
+ 1 9951
spec 8003 9913 8005
+ 9913 51
+ 1 9954
+ 9930 51
+ 5 9956
= 9957 8
= 9956 1
+ 51 9912
+ 1 9960
spec 8003 9912 8005
+ 9912 51
+ 1 9963
+ 9929 51
+ 5 9965
= 9966 8
= 9965 1
+ 51 9911
+ 9901 9969
+ 864 341
+ 864 1
+ 51 9972
= 9971 9973
+ 8508 8
+ 8508 1
+ 5 9976
= 9975 9977
all 9978
spec 34 9901 1686
spec 9979 51 9980
spec 9974 9911 9981
+ 9911 51
+ 9901 9983
+ 9928 51
+ 864 9985
= 9986 9972
= 9985 1
+ 51 9910
+ 9901 9989
spec 9974 9910 9981
+ 9910 51
+ 9901 9992
+ 9927 51
+ 864 9994
= 9995 9972
= 9994 1
+ 51 9902
+ 9901 9998
spec 9974 9902 9981
+ 9902 51
+ 9901 10001
+ 865 51
+ 864 10003
= 10004 9972
+ 865 1
+ 1 865
= 10006 10007
spec 15 9902 1686
spec 10008 51 10009
refl 10002
law 10011
subst 10005 10001 9998 10010 10012
+ 9927 1
+ 864 10006
= 10014 10015
+ 8508 5
+ 10017 1
= 10018 9975
all 10019
spec 23 9901 1686
spec 10020 9902 10021
spec 10016 51 10022
subst 9997 10002 9999 10013 10023
subst 9997 9999 9989 10000 10024
refl 9993
law 10026
subst 9996 9992 9989 10025 10027
+ 9928 1
+ 864 10014
= 10029 10030
spec 10020 9910 10021
spec 10031 51 10032
subst 9988 9993 9990 10028 10033
subst 9988 9990 9969 9991 10034
refl 9984
law 10036
subst 9987 9983 9969 10035 10037
+ 9929 1
+ 864 10029
= 10039 10040
spec 10020 9911 10021
spec 10041 51 10042
subst 9968 9984 9970 10038 10043
subst 9968 9970 9960 9982 10044
refl 9964
law 10046
subst 9967 9963 9960 10045 10047
+ 9930 1
+ 5 10039
= 10049 10050
spec 22 9912 6477
spec 10051 51 10052
subst 9959 9964 9961 10048 10053
subst 9959 9961 9951 9962 10054
refl 9955
law 10056
subst 9958 9954 9951 10055 10057
+ 9931 1
+ 5 10049
= 10059 10060
spec 22 9913 6477
spec 10061 51 10062
subst 9950 9955 9952 10058 10063
subst 9950 9952 9942 9953 10064
refl 9946
law 10066
subst 9949 9945 9942 10065 10067
+ 9932 1
+ 5 10059
= 10069 10070
spec 22 9914 6477
spec 10071 51 10072
subst 9941 9946 9943 10068 10073
subst 9941 9943 9916 9944 10074
refl 9937
law 10076
subst 9940 9936 9916 10075 10077
+ 9933 1
+ 51 10069
= 10079 10080
spec 8558 9915 8559
spec 10081 51 10082
subst 9935 9937 9917 10078 10083
s 9916
= 1 9934
+ 9916 0
s 10087
+ 9933 0
s 10089
= 10090 193
add0 9916
law 10092
refl 10088
law 10094
subst 10091 10087 9916 10093 10095
addS 9916 0
law 10097
subst 9935 10088 10085 10096 10098
refl 9926
law 10100
subst 10086 9926 10085 10099 10101
= 9923 193
= 9922 1
+ 1 9901
+ 1 10105
+ 51 10106
* 341 10107
+ 5 864
+ 5 10109
+ 51 10110
* 6694 10111
= 10112 1
+ 1 9911
+ 10107 10114
+ 5 9928
+ 10111 10116
= 10117 1
+ 10106 10114
+ 51 10119
+ 10110 10116
+ 51 10121
= 10122 341
= 10121 1
+ 10105 10114
+ 1 10125
+ 10109 10116
+ 5 10127
= 10128 8
= 10127 1
+ 9901 10114
+ 1 10131
+ 864 10116
+ 5 10133
= 10134 8
+ 864 8
+ 5 9972
= 10136 10137
spec 9979 1 9980
spec 10138 9911 10139
refl 10132
law 10141
subst 10135 10131 9913 10140 10142
+ 10109 1
= 10144 10137
spec 22 9901 6477
spec 10145 10114 10146
subst 10130 10132 9914 10143 10147
refl 10126
law 10149
subst 10129 10125 9914 10148 10150
+ 10110 1
+ 5 10144
= 10152 10153
spec 22 10105 6477
spec 10154 10114 10155
subst 10124 10126 9915 10151 10156
refl 10120
law 10158
subst 10123 10119 9915 10157 10159
+ 10111 1
+ 51 10152
= 10161 10162
spec 8558 10106 8559
spec 10163 10114 10164
subst 10118 10120 9916 10160 10165
* 51 10107
* 1 10107
+ 10167 10168
* 51 10111
* 5 10111
+ 10170 10171
= 10172 1
+ 10107 10168
+ 10111 10171
= 10175 10161
= 10171 1
* 1 10106
+ 52 10178
* 5 10110
+ 6528 10180
= 10181 1
+ 1 10178
+ 5 10180
= 10184 8
= 10180 1
* 1 10105
+ 9901 10187
* 5 10109
+ 864 10189
= 10190 9972
* 5 8
+ 864 59
= 10192 10193
spec 73 1 6582
spec 10194 9901 10195
refl 10188
law 10197
subst 10191 10187 9910 10196 10198
spec 10194 10105 10195
subst 10186 10188 9911 10199 10200
refl 10183
law 10202
subst 10185 10178 9911 10201 10203
+ 1 10180
= 10181 10205
refl 10179
law 10207
subst 10206 52 1 6590 10208
subst 10182 10183 10114 10204 10209
spec 6597 10106 6598
subst 10177 10179 10114 10210 10211
refl 10174
law 10213
subst 10176 10168 10114 10212 10214
+ 1 10171
= 10172 10216
= 10170 1
* 51 10106
+ 8683 10219
* 51 10110
+ 8683 10221
= 10222 1
+ 51 10219
+ 51 10221
= 10225 341
= 10221 1
* 51 10105
+ 55 10228
* 51 10109
+ 342 10230
= 10231 1
+ 1 10228
+ 5 10230
= 10234 8
= 10230 1
* 51 9901
+ 55 10237
* 51 864
+ 342 10239
= 10240 1
+ 1 10237
+ 5 10239
= 10243 8
spec 56 9901 1686
refl 10242
law 10246
subst 10244 10237 9901 10245 10247
+ 1 10239
= 10240 10249
refl 10238
law 10251
subst 10250 55 1 7074 10252
subst 10241 10242 10105 10248 10253
spec 7971 1 7972
spec 7970 9901 10255
subst 10236 10238 10105 10254 10256
refl 10233
law 10258
subst 10235 10228 10105 10257 10259
+ 1 10230
= 10231 10261
refl 10229
law 10263
subst 10262 55 1 7074 10264
subst 10232 10233 10106 10260 10265
spec 7970 10105 10255
subst 10227 10229 10106 10266 10267
refl 10224
law 10269
subst 10226 10219 10106 10268 10270
+ 1 10221
= 10222 10272
refl 10220
law 10274
subst 10273 8683 51 8698 10275
subst 10223 10224 10107 10271 10276
spec 8705 10106 8706
subst 10218 10220 10107 10277 10278
refl 10169
law 10280
subst 10217 10167 10107 10279 10281
subst 10173 10174 10115 10215 10282
spec 6698 1 6699
spec 6697 10107 10284
subst 10113 10169 10115 10283 10285
subst 10113 10115 9916 10166 10286
* 341 9918
* 6694 9921
= 10289 6695
= 9921 1
* 341 341
* 6694 6694
= 10293 1
+ 341 10105
spec 8557 10105 9147
* 1 341
+ 8703 10297
* 51 6694
* 5 6694
+ 10299 10300
= 10301 1
+ 341 10297
+ 6694 10300
= 10304 8556
= 10300 1
+ 52 9901
+ 6528 864
+ 1 864
= 10308 10309
refl 10307
law 10311
subst 10310 52 1 6590 10312
spec 6597 1 6598
subst 10306 10307 10105 10313 10314
refl 10303
law 10316
subst 10305 10297 10105 10315 10317
+ 1 10300
= 10301 10319
= 10299 1
+ 8683 342
= 10322 1
+ 51 55
+ 51 342
= 10325 341
refl 10324
law 10327
subst 10326 55 1 7074 10328
+ 1 342
= 10322 10330
refl 8704
law 10332
subst 10331 8683 51 8698 10333
subst 10323 10324 341 10329 10334
spec 8705 1 8706
subst 10321 8704 341 10335 10336
refl 10298
law 10338
subst 10320 8703 341 10337 10339
subst 10302 10303 10295 10318 10340
spec 6697 341 10284
subst 10294 10298 10295 10341 10342
subst 10294 10295 10107 10296 10343
* 341 193
* 6694 6
= 10346 6695
refl 10345
law 10348
subst 10347 193 341 9170 10349
* 1 6
= 9921 10351
refl 9918
law 10353
subst 10352 193 341 9170 10354
subst 10291 10345 10292 10350 10355
subst 10291 10292 10107 10344 10356
refl 10288
law 10358
subst 10290 9918 10107 10357 10359
* 1 9921
= 9922 10361
refl 9919
law 10363
subst 10362 193 341 9170 10364
subst 10104 10288 10108 10360 10365
subst 10104 10108 9916 10287 10366
refl 9920
law 10368
subst 10103 9919 9916 10367 10369
subst 9925 10085 9926 10102 10370
subst 9925 9926 9917 10084 10371
subst 9924 9920 9917 10372 10369
+ 51 341
+ 51 10105
* 10374 10375
+ 51 6694
+ 51 10109
* 10377 10378
= 10379 1
+ 1 10114
+ 51 10381
+ 10375 10382
+ 5 10116
+ 51 10384
+ 10378 10385
= 10386 1
+ 10105 10382
+ 51 10388
+ 10109 10385
+ 51 10390
= 10391 341
= 10390 1
+ 9901 10382
+ 1 10394
+ 864 10385
+ 5 10396
= 10397 8
= 10396 1
+ 9901 10381
+ 51 10400
+ 864 10384
+ 51 10402
= 10403 341
= 10402 1
spec 10138 10114 10139
subst 10405 10132 9914 10143 10406
refl 10401
law 10408
subst 10404 10400 9914 10407 10409
spec 9974 10381 9981
subst 10399 10401 9942 10410 10411
refl 10395
law 10413
subst 10398 10394 9942 10412 10414
spec 10145 10382 10146
subst 10393 10395 9943 10415 10416
subst 10393 9943 9916 9944 10417
refl 10389
law 10419
subst 10392 10388 9916 10418 10420
+ 10378 1
+ 51 10144
= 10422 10423
spec 8558 10105 8559
spec 10424 10382 10425
subst 10387 10389 9917 10421 10426
* 51 10375
* 341 10375
+ 10428 10429
* 51 10378
* 6694 10378
+ 10431 10432
= 10433 1
+ 10375 10429
+ 10378 10432
= 10436 10422
= 10432 1
+ 1 9910
+ 10375 10439
+ 5 9927
+ 10378 10441
= 10442 1
+ 10105 10439
+ 51 10444
+ 10109 10441
+ 51 10446
= 10447 341
= 10446 1
+ 9901 10439
+ 1 10450
+ 864 10441
+ 5 10452
= 10453 8
spec 10138 9910 10139
refl 10451
law 10456
subst 10454 10450 10114 10455 10457
spec 10145 10439 10146
subst 10449 10451 10381 10458 10459
refl 10445
law 10461
subst 10448 10444 10381 10460 10462
spec 10424 10439 10425
subst 10443 10445 10382 10463 10464
* 1 10375
+ 10428 10466
* 5 10378
+ 10431 10468
= 10469 1
+ 10375 10466
+ 10378 10468
= 10472 10422
= 10468 1
+ 52 10187
+ 6528 10189
= 10476 1
+ 1 10187
+ 5 10189
= 10479 8
refl 10478
law 10481
subst 10480 10187 9910 10196 10482
+ 1 10189
= 10476 10484
refl 10475
law 10486
subst 10485 52 1 6590 10487
subst 10477 10478 10439 10483 10488
spec 6597 10105 6598
subst 10474 10475 10439 10489 10490
refl 10471
law 10492
subst 10473 10466 10439 10491 10493
+ 1 10468
= 10469 10495
= 10431 1
+ 8683 10228
+ 8683 10230
= 10499 1
+ 51 10228
+ 51 10230
= 10502 341
refl 10501
law 10504
subst 10503 10228 10105 10257 10505
= 10499 10261
refl 10498
law 10508
subst 10507 8683 51 8698 10509
subst 10500 10501 10375 10506 10510
spec 8705 10105 8706
subst 10497 10498 10375 10511 10512
refl 10467
law 10514
subst 10496 10428 10375 10513 10515
subst 10470 10471 10440 10494 10516
spec 6697 10375 10284
subst 10438 10467 10440 10517 10518
subst 10438 10440 10382 10465 10519
refl 10435
law 10521
subst 10437 10429 10382 10520 10522
+ 1 10432
= 10433 10524
refl 10430
law 10526
subst 10525 10428 10375 10513 10527
subst 10434 10435 10383 10523 10528
* 10377 1
+ 55 6695
= 10530 10531
spec 6698 341 6699
spec 10532 10375 10533
subst 10380 10430 10383 10529 10534
subst 10380 10383 9917 10427 10535
* 193 1
s 10537
* 10374 10538
* 10377 9907
= 10540 10530
= 9907 1
+ 10105 51
+ 10109 51
= 10544 1
+ 51 9901
+ 1 10546
spec 8003 9901 8005
+ 9901 51
+ 1 10549
+ 864 51
+ 5 10551
= 10552 8
= 9972 10309
spec 15 9901 1686
spec 10554 51 10555
refl 10550
law 10557
subst 10553 10549 10546 10556 10558
spec 10145 51 10146
subst 10545 10550 10547 10559 10560
subst 10545 10547 10375 10548 10561
s 10105
= 1 10544
+ 10105 0
s 10565
+ 10109 0
s 10567
= 10568 193
add0 10105
law 10570
refl 10566
law 10572
subst 10569 10565 10105 10571 10573
addS 10105 0
law 10575
subst 10545 10566 10563 10574 10576
refl 10543
law 10578
subst 10564 10543 10563 10577 10579
= 9907 193
= 9906 1
* 341 1
* 6694 5
= 10584 1
+ 55 9901
+ 342 864
= 10587 10309
refl 10586
law 10589
subst 10588 55 1 7074 10590
spec 6697 1 10284
subst 10585 10586 10105 10591 10592
= 9906 64
refl 10537
law 10595
subst 10594 193 341 9170 10596
subst 10582 10583 10105 10593 10597
refl 10538
law 10599
subst 10581 10537 10105 10598 10600
subst 10542 10563 10543 10580 10601
subst 10542 10543 10375 10562 10602
refl 10539
law 10604
subst 10541 10538 10375 10603 10605
* 1 9907
= 9908 10607
s 193
= 3840 1
+ 341 51
+ 6694 51
= 10612 1
+ 51 9151
+ 51 9122
= 10615 341
refl 10614
law 10617
subst 10616 9151 341 9153 10618
spec 8557 51 9147
subst 10613 10614 10374 10619 10620
s 341
= 1 10612
+ 341 0
s 10624
+ 6694 0
s 10626
= 10627 193
add0 341
law 10629
refl 10625
law 10631
subst 10628 10624 341 10630 10632
addS 341 0
law 10634
subst 10613 10625 10622 10633 10635
refl 10611
law 10637
subst 10623 10611 10622 10636 10638
= 3840 193
refl 10609
law 10641
subst 10640 193 341 9170 10642
subst 10610 10622 10611 10639 10643
subst 10610 10611 10374 10621 10644
* 10609 10538
refl 10646
law 10647
subst 10608 10609 10374 10645 10648
subst 9909 10539 10376 10606 10649
subst 9909 10376 9917 10536 10650
subst 9909 9917 9920 10373 10651
subst 9904 193 5 9905 10652
mp 9897 9898 10653
intro 10654
mp 9894 1686 10655
intro 10656
gen 10657
mp 196 9887 10658
intro 10659
dne 10660
intro 10661
gen 10662
mp 872 9885 10663
intro 10664
spec 198 1 1686
imp 808 1761
spec 189 0 1686
spec 10667 1 10668
mp 808 10669 1686
subst 8403 1 0 1686 8405
mp 1760 10670 10671
intro 10672
mp 192 10666 10673
intro 10674
gen 10675
mp 863 10665 10676
intro 10677
= 8 246
imp 10679 89
all 10680
imp 10681 89
imp 10682 847
imp 808 10683
all 10684
imp 10685 851
imp 10686 89
imp 10687 89
imp 808 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
imp 859 10693
all 10694
= 8 0
imp 10696 89
all 10697
imp 10698 89
imp 10699 847
imp 808 10700
all 10701
imp 10702 200
imp 10703 89
imp 10704 89
imp 808 10705
imp 10706 89
imp 10707 89
all 10708
imp 10709 89
ind 859
= 59 168
imp 10712 89
all 10713
imp 10714 89
imp 10699 10715
imp 808 10716
all 10717
imp 102 89
imp 10718 10719
imp 10720 89
imp 10721 89
imp 490 10722
imp 10723 89
spec 10708 193 1686
mp 490 1686 9088
= 341 0
imp 10727 89
all 10728
imp 10729 89
spec 181 0 1686
imp 108 808
imp 804 10732
all 10733
spec 125 51 1686
spec 10734 1 10735
spec 10733 0 10736
mp 808 10737 1686
mp 10699 10738 1686
mp 10730 10731 10739
intro 10740
dne 10741
intro 10742
intro 10743
gen 10744
mp 10718 1686 10745
mp 102 10746 5805
intro 10747
mp 10721 10726 10748
intro 10749
mp 10724 10725 10750
intro 10751
mp 10710 10711 10752
= 8 223
imp 10754 89
all 10755
imp 10756 89
imp 10757 847
imp 808 10758
all 10759
imp 1064 89
imp 10760 10761
imp 10762 89
imp 10763 89
imp 808 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
* 5 168
= 341 10770
imp 10771 89
all 10772
imp 10773 89
* 17 246
= 59 10775
imp 10776 89
all 10777
imp 10778 89
imp 10682 10779
imp 808 10780
all 10781
= 113 10770
imp 10783 89
all 10784
imp 10785 89
imp 10786 89
imp 10782 10787
imp 10788 89
imp 10789 89
imp 10774 10790
imp 10791 89
spec 10767 10351 1686
= 341 168
imp 10794 89
all 10795
imp 10796 89
spec 815 1 1686
spec 814 6 10798
mp 808 10799 1686
spec 490 5 1686
mp 10797 10800 10801
mp 10774 1686 10802
= 1 168
imp 10804 89
= 70 112
imp 10806 89
all 10807
imp 10808 89
= 70 148
imp 10810 89
all 10811
imp 10812 89
imp 10809 10813
spec 828 1 1686
spec 827 5 10815
spec 10814 168 10816
imp 888 936
imp 808 10818
spec 10819 1 1686
mp 808 10820 1686
spec 830 17 8387
spec 209 168 8385
mp 10682 10823 1686
mp 10805 10824 1686
mp 263 10822 10825
mp 843 10821 10826
mp 847 10817 10827
mp 10779 1686 10828
intro 10829
= 64 10770
spec 10777 5 1686
= 8511 10775
subst 8403 1 168 1686 8405
* 1 246
= 251 10835
spec 66 168 1686
spec 10836 5 10837
subst 10833 168 1 10834 10838
mp 10831 10832 10839
intro 10840
mp 10779 1686 10841
intro 10842
mp 10805 10830 10843
intro 10844
dne 10845
intro 10846
intro 10847
gen 10848
mp 10782 1686 10849
= 8 10770
imp 10851 89
all 10852
imp 10853 89
spec 4882 1 4883
spec 5983 10351 10855
mp 121 10856 1686
spec 838 1 1686
spec 837 6 10858
mp 10797 10859 10801
mp 10854 10857 10860
mp 10786 10850 10861
intro 10862
mp 10789 10803 10863
intro 10864
mp 10792 10793 10865
intro 10866
intro 10867
mp 121 1686 1686
intro 10869
intro 10870
mp 852 1686 10871
intro 10872
dne 10873
mp 121 10868 10874
intro 10875
mp 850 1686 1686
intro 10877
intro 10878
mp 852 1686 10879
intro 10880
dne 10881
mp 850 10876 10882
intro 10883
mp 853 1686 1686
intro 10885
intro 10886
mp 855 1686 10887
intro 10888
dne 10889
mp 853 10884 10890
intro 10891
mp 855 1686 5054
intro 10893
dne 10894
mp 808 10892 10895
intro 10896
mp 856 10897 1686
mp 10769 1686 10898
intro 10899
gen 10900
mp 858 1686 10901
intro 10902
dne 10903
intro 10904
gen 10905
mp 10695 10753 10906
gen 10907
mp 861 10678 10908
intro 10909
+ 6531 1
= 10911 69
imp 10912 89
all 10913
imp 10914 89
= 25 6531
imp 10916 89
all 10917
imp 10918 89
= 113 7358
imp 10920 89
all 10921
imp 10922 89
+ 7358 1
= 10924 5
imp 10925 89
all 10926
imp 10927 89
imp 10928 121
imp 10923 10929
spec 5984 6528 5985
spec 10930 59 10931
= 5 6528
imp 5528 121
spec 110 5 1686
spec 10934 6528 10935
= 1 6531
refl 6528
law 10938
subst 10937 6528 5 6554 10939
mp 10933 10936 10940
mp 10919 10932 10941
= 10924 148
imp 10943 89
all 10944
imp 10945 89
imp 808 10946
imp 8194 10947
= 147 7369
imp 10949 89
all 10950
imp 10951 89
imp 108 10952
imp 6034 10953
all 10954
= 1739 112
imp 10956 89
all 10957
imp 10958 89
* 225 17
+ 10960 1
= 10961 148
imp 10962 89
all 10963
imp 10964 89
imp 108 10965
imp 10959 10966
all 10967
all 10968
spec 157 5 1686
spec 10969 5 10970
spec 10955 51 10971
spec 10948 1 10972
mp 5089 10973 5091
mp 808 10974 1686
mp 10915 10942 10975
intro 10976
gen 10977
gen 10978
mp 839 10910 10979
intro 10980
+ 1776 1
= 10982 9122
imp 10983 89
all 10984
imp 10985 89
= 7236 18
imp 10987 89
all 10988
imp 10989 89
imp 10990 5981
all 10991
spec 166 5 1686
spec 10992 1 10993
spec 164 51 10994
= 169 9122
imp 10996 89
all 10997
imp 10998 89
= 10982 168
imp 11000 89
all 11001
imp 11002 89
+ 1781 1
= 11004 246
imp 11005 89
all 11006
imp 11007 89
= 11004 5
imp 11009 89
all 11010
imp 11011 89
imp 5154 11012
imp 11008 11013
+ 1835 1
= 11015 17
imp 11016 89
all 11017
imp 11018 89
= 11015 5
imp 11020 89
all 11021
imp 11022 89
imp 108 11023
imp 11019 11024
all 11025
spec 125 9122 1686
spec 11026 6 11027
spec 11014 9151 11028
= 9122 6
imp 9125 11012
spec 110 9122 1686
spec 11031 6 11032
refl 6
law 11034
subst 10804 6 6694 9140 11035
subst 9125 6694 6 11036 9123
mp 11030 11033 11037
mp 11003 11029 11038
= 7 9122
imp 11040 89
all 11041
imp 11042 89
= 419 168
imp 11044 89
all 11045
imp 11046 89
imp 186 5154
imp 11047 11048
spec 5163 193 5164
spec 11049 9151 11050
mp 173 11051 1686
= 193 9151
imp 9150 186
spec 110 193 1686
spec 11054 9151 11055
subst 9154 9151 341 9153 9168
subst 9150 341 9151 11057 9170
mp 11053 11056 11058
mp 11043 11052 11059
mp 10999 11039 11060
mp 10986 10995 11061
intro 11062
gen 11063
gen 11064
mp 832 10981 11065
intro 11066
= 7015 873
imp 11068 89
all 11069
imp 11070 89
* 112 64
= 11072 69
spec 11069 64 1686
* 127 7168
= 11075 1
* 817 5
* 7369 17
= 11078 8511
refl 11077
law 11080
subst 11079 817 17 1686 11081
= 1 11078
spec 7875 1 7876
spec 7404 5 11084
subst 11083 11077 11072 11085 11081
subst 11076 11077 69 11082 11086
mp 11073 11074 11087
intro 11088
mp 11071 1686 11089
intro 11090
gen 11091
mp 820 1686 11092
intro 11093
dne 11094
intro 11095
gen 11096
gen 11097
gen 11098
mp 829 11067 11099
intro 11100
+ 8683 1
= 11102 69
imp 11103 89
all 11104
imp 11105 89
= 341 8683
imp 11107 89
all 11108
imp 11109 89
= 11102 5
imp 11111 89
all 11112
imp 11113 89
imp 11114 808
imp 11110 11115
spec 10734 8683 10735
spec 11116 59 11117
= 51 8683
= 51 1
imp 11120 808
spec 110 51 1686
spec 11121 8683 11122
= 1 8683
refl 8683
law 11125
subst 11124 8683 51 8698 11126
mp 11119 11123 11127
mp 11110 11118 11128
= 11102 148
imp 11130 89
all 11131
imp 11132 89
imp 808 11133
imp 998 11134
= 6053 7369
imp 11136 89
all 11137
imp 11138 89
imp 108 11139
imp 884 11140
all 11141
spec 6068 5 6069
spec 11142 51 11143
spec 11135 1 11144
mp 804 11145 1686
mp 808 11146 1686
mp 11106 11129 11147
intro 11148
intro 11149
gen 11150
gen 11151
mp 816 11101 11152
intro 11153
spec 798 1 1686
mp 724 1686 1686
intro 11156
intro 11157
mp 797 11155 11158
intro 11159
dne 11160
gen 11161
mp 800 11154 11162
intro 11163
= 224 1236
imp 11165 89
all 11166
imp 11167 89
+ 1241 127
= 17 11169
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 11168 11174
imp 11175 89
imp 11176 89
imp 1230 11177
imp 11178 89
imp 11179 89
imp 373 11180
imp 11181 89
imp 11182 89
imp 356 11183
imp 11184 89
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
all 11189
imp 11190 89
= 419 1236
imp 11192 89
all 11193
imp 11194 89
+ 1241 112
= 17 11196
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 11195 11201
imp 11202 89
imp 11203 89
imp 1230 11204
imp 11205 89
imp 11206 89
imp 373 11207
imp 11208 89
imp 11209 89
imp 356 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 11218 104
imp 11191 11219
all 11220
all 11221
imp 11222 89
imp 795 11223
imp 11224 89
imp 798 11225
all 11226
= 224 343
imp 11228 89
all 11229
imp 11230 89
+ 348 127
= 17 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 11231 11237
imp 11238 89
imp 11239 89
imp 418 11240
imp 11241 89
imp 11242 89
imp 373 11243
imp 11244 89
imp 11245 89
imp 356 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 446 104
imp 11254 11255
all 11256
all 11257
= 224 360
imp 11259 89
all 11260
imp 11261 89
+ 365 127
= 17 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 11262 11268
imp 11269 89
imp 11270 89
imp 456 11271
imp 11272 89
imp 11273 89
imp 373 11274
imp 11275 89
imp 11276 89
imp 356 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 483 104
imp 11285 11286
all 11287
all 11288
imp 11289 89
imp 11258 11290
imp 11291 89
ind 798
spec 447 1 1686
mp 446 11294 1686
subst 8403 1 0 11295 8405
spec 447 5 1686
mp 11254 11297 1686
subst 5528 0 1 11296 11298
intro 11299
intro 11300
gen 11301
gen 11302
mp 11258 1686 11303
spec 485 1 1686
mp 483 11305 1686
subst 8403 1 51 11306 8405
spec 485 5 1686
mp 11285 11308 1686
subst 5528 51 1 11307 11309
intro 11310
intro 11311
gen 11312
gen 11313
mp 11289 11304 11314
intro 11315
mp 11292 11293 11316
mp 795 1686 1686
intro 11318
intro 11319
mp 797 1686 11320
intro 11321
dne 11322
mp 795 1686 11323
= 112 8
imp 11325 89
imp 2003 11326
imp 11327 89
imp 11328 89
imp 2314 11329
imp 11330 89
imp 11331 89
all 11332
imp 11333 89
imp 11334 89
all 11335
imp 2089 640
imp 11337 89
imp 11338 89
imp 2062 11339
imp 11340 89
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 1403 11347
spec 653 17 1686
spec 11348 5 11349
mp 11191 11350 1686
= 112 17
= 375 2993
imp 11353 89
all 11354
imp 11355 89
imp 11356 414
all 11357
all 11358
all 11359
* 599 5
s 11361
= 224 11362
imp 11363 89
all 11364
imp 11365 89
* 1 11362
+ 11367 127
= 17 11368
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
imp 11366 11373
imp 11374 89
imp 11375 89
imp 11360 11376
imp 11377 89
imp 11378 89
imp 373 11379
imp 11380 89
imp 11381 89
imp 356 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
= 375 2994
imp 11391 89
all 11392
imp 11393 89
imp 11394 414
all 11395
all 11396
all 11397
* 1364 5
s 11399
= 419 11400
imp 11401 89
all 11402
imp 11403 89
* 1 11400
+ 11405 112
= 17 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
imp 11404 11411
imp 11412 89
imp 11413 89
imp 11398 11414
imp 11415 89
imp 11416 89
imp 373 11417
imp 11418 89
imp 11419 89
imp 356 11420
imp 11421 89
imp 11422 89
all 11423
imp 11424 89
imp 11425 89
all 11426
imp 11427 89
= 127 8
imp 11429 89
imp 11428 11430
imp 11431 89
imp 11432 89
imp 11390 11433
imp 11434 89
imp 11435 89
all 11436
imp 11437 89
imp 11438 89
all 11439
= 1309 1529
imp 11441 89
all 11442
imp 11443 89
+ 1534 225
= 17 11445
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 11444 11450
imp 11451 89
imp 11452 89
imp 1526 11453
imp 11454 89
imp 11455 89
imp 373 11456
imp 11457 89
imp 11458 89
imp 356 11459
imp 11460 89
imp 11461 89
all 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
= 375 3452
imp 11468 89
all 11469
imp 11470 89
imp 11471 414
all 11472
all 11473
all 11474
* 1479 5
s 11476
= 224 11477
imp 11478 89
all 11479
imp 11480 89
* 1 11477
+ 11482 127
= 17 11483
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 11481 11488
imp 11489 89
imp 11490 89
imp 11475 11491
imp 11492 89
imp 11493 89
imp 373 11494
imp 11495 89
imp 11496 89
imp 356 11497
imp 11498 89
imp 11499 89
all 11500
imp 11501 89
imp 11502 89
all 11503
imp 11504 89
imp 3457 414
all 11506
all 11507
all 11508
* 1518 5
s 11510
= 419 11511
imp 11512 89
all 11513
imp 11514 89
* 1 11511
+ 11516 112
= 17 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11515 11522
imp 11523 89
imp 11524 89
imp 11509 11525
imp 11526 89
imp 11527 89
imp 373 11528
imp 11529 89
imp 11530 89
imp 356 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
imp 11538 89
imp 11539 640
imp 11540 89
imp 11541 89
imp 11505 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
imp 1680 11550
spec 653 127 1686
spec 11551 17 11552
mp 11467 11553 1686
= 127 112
= 225 127
= 1274 1
subst 5835 127 8 1686 5837
= 1777 18
= 1412 11362
imp 11560 89
all 11561
imp 11562 89
+ 11367 567
= 17 11564
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
imp 11563 11569
imp 11570 89
imp 11571 89
imp 11360 11572
imp 11573 89
imp 11574 89
imp 373 11575
imp 11576 89
imp 11577 89
imp 356 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11583 89
all 11584
imp 11585 89
= 1807 11477
imp 11587 89
all 11588
imp 11589 89
+ 11482 515
= 17 11591
imp 11592 89
all 11593
imp 11594 89
imp 11595 89
imp 11590 11596
imp 11597 89
imp 11598 89
imp 11475 11599
imp 11600 89
imp 11601 89
imp 373 11602
imp 11603 89
imp 11604 89
imp 356 11605
imp 11606 89
imp 11607 89
all 11608
imp 11609 89
imp 11610 89
all 11611
imp 11612 89
= 419 11477
imp 11614 89
all 11615
imp 11616 89
+ 11482 112
= 17 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11617 11623
imp 11624 89
imp 11625 89
imp 11475 11626
imp 11627 89
imp 11628 89
imp 373 11629
imp 11630 89
imp 11631 89
imp 356 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
all 11638
imp 11639 89
imp 11640 5635
imp 11613 11641
= 375 3575
imp 11643 89
all 11644
imp 11645 89
imp 11646 414
all 11647
all 11648
all 11649
* 1602 5
s 11651
= 224 11652
imp 11653 89
all 11654
imp 11655 89
* 1 11652
+ 11657 127
= 17 11658
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
imp 11656 11663
imp 11664 89
imp 11665 89
imp 11650 11666
imp 11667 89
imp 11668 89
imp 373 11669
imp 11670 89
imp 11671 89
imp 356 11672
imp 11673 89
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
= 419 11652
imp 11681 89
all 11682
imp 11683 89
+ 11657 112
= 17 11685
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 11684 11690
imp 11691 89
imp 11692 89
imp 11650 11693
imp 11694 89
imp 11695 89
imp 373 11696
imp 11697 89
imp 11698 89
imp 356 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11707 104
imp 11680 11708
all 11709
all 11710
= 375 3576
imp 11712 89
all 11713
imp 11714 89
imp 11715 414
all 11716
all 11717
all 11718
* 1641 5
s 11720
= 224 11721
imp 11722 89
all 11723
imp 11724 89
* 1 11721
+ 11726 127
= 17 11727
imp 11728 89
all 11729
imp 11730 89
imp 11731 89
imp 11725 11732
imp 11733 89
imp 11734 89
imp 11719 11735
imp 11736 89
imp 11737 89
imp 373 11738
imp 11739 89
imp 11740 89
imp 356 11741
imp 11742 89
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
= 419 11721
imp 11750 89
all 11751
imp 11752 89
+ 11726 112
= 17 11754
imp 11755 89
all 11756
imp 11757 89
imp 11758 89
imp 11753 11759
imp 11760 89
imp 11761 89
imp 11719 11762
imp 11763 89
imp 11764 89
imp 373 11765
imp 11766 89
imp 11767 89
imp 356 11768
imp 11769 89
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 11776 104
imp 11749 11777
all 11778
all 11779
imp 11780 89
imp 11711 11781
mp 11711 1686 1686
intro 11783
intro 11784
mp 11782 1686 11785
intro 11786
dne 11787
spec 11710 112 11788
spec 11642 5 11789
mp 11586 11790 1686
mp 11390 11791 1686
refl 112
law 11793
subst 8341 112 5 11792 11794
= 25 18
= 1309 11400
imp 11797 89
all 11798
imp 11799 89
+ 11405 225
= 17 11801
imp 11802 89
all 11803
imp 11804 89
imp 11805 89
imp 11800 11806
imp 11807 89
imp 11808 89
imp 11398 11809
imp 11810 89
imp 11811 89
imp 373 11812
imp 11813 89
imp 11814 89
imp 356 11815
imp 11816 89
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
= 1412 11511
imp 11824 89
all 11825
imp 11826 89
+ 11516 567
= 17 11828
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
imp 11827 11833
imp 11834 89
imp 11835 89
imp 11509 11836
imp 11837 89
imp 11838 89
imp 373 11839
imp 11840 89
imp 11841 89
imp 356 11842
imp 11843 89
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
all 11848
imp 11849 89
imp 11539 3809
imp 11850 11851
mp 11780 1686 1686
intro 11853
intro 11854
mp 11782 1686 11855
intro 11856
dne 11857
spec 11779 17 11858
spec 11852 1 11859
mp 11823 11860 1686
mp 11428 11861 1686
subst 3857 17 1 11862 3859
refl 8
law 11864
subst 11796 1 17 11863 11865
subst 11559 5 112 11795 11866
subst 11557 8 127 11558 11867
subst 3934 3837 127 11868 1686
intro 11869
mp 11429 1686 1686
intro 11871
intro 11872
mp 11431 1686 11873
intro 11874
dne 11875
mp 11429 11870 11876
intro 11877
mp 11428 1686 1686
intro 11879
intro 11880
mp 11431 1686 11881
intro 11882
dne 11883
mp 11428 11878 11884
intro 11885
mp 11432 1686 1686
intro 11887
intro 11888
mp 11434 1686 11889
intro 11890
dne 11891
mp 11432 11886 11892
intro 11893
mp 11390 1686 1686
intro 11895
intro 11896
mp 11434 1686 11897
intro 11898
dne 11899
mp 11390 11894 11900
intro 11901
mp 11435 11902 1686
mp 11556 1686 11903
intro 11904
gen 11905
mp 11437 1686 11906
intro 11907
dne 11908
mp 11555 1686 11909
intro 11910
gen 11911
mp 11440 11554 11912
intro 11913
dne 11914
intro 11915
mp 11325 1686 1686
intro 11917
intro 11918
mp 11327 1686 11919
intro 11920
dne 11921
mp 11325 11916 11922
intro 11923
mp 2003 1686 1686
intro 11925
intro 11926
mp 11327 1686 11927
intro 11928
dne 11929
mp 2003 11924 11930
intro 11931
mp 11328 1686 1686
intro 11933
intro 11934
mp 11330 1686 11935
intro 11936
dne 11937
mp 11328 11932 11938
intro 11939
mp 2314 1686 1686
intro 11941
intro 11942
mp 11330 1686 11943
intro 11944
dne 11945
mp 2314 11940 11946
intro 11947
mp 11331 11948 1686
mp 11352 1686 11949
intro 11950
gen 11951
mp 11333 1686 11952
intro 11953
dne 11954
mp 37 1686 11955
intro 11956
gen 11957
mp 11336 11351 11958
intro 11959
dne 11960
intro 11961
intro 11962
gen 11963
gen 11964
mp 11222 11324 11965
intro 11966
intro 11967
gen 11968
mp 11227 11317 11969
mp 799 11164 11970
intro 11971
imp 11336 89
imp 2089 11430
imp 11974 89
imp 11975 89
imp 2062 11976
imp 11977 89
imp 11978 89
all 11979
imp 11980 89
imp 11981 89
all 11982
imp 11983 89
= 225 8
imp 11985 89
imp 11428 11986
imp 11987 89
imp 11988 89
imp 11390 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 89
all 11995
imp 11996 89
* 608 112
s 11998
= 7 11999
imp 12000 89
all 12001
imp 12002 89
* 1 11999
+ 12004 5
= 127 12005
imp 12006 89
all 12007
imp 12008 89
imp 12009 89
imp 12003 12010
imp 12011 89
imp 12012 89
all 12013
imp 1173 89
all 12015
imp 12016 89
= 567 285
imp 12018 89
all 12019
imp 12020 89
imp 12021 89
imp 283 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
all 12027
spec 513 17 1686
spec 12028 5 12029
spec 12017 223 12030
= 567 8
imp 12032 89
imp 11539 12033
imp 12034 89
imp 12035 89
imp 11505 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
= 1309 11362
imp 12045 89
all 12046
imp 12047 89
+ 11367 225
= 17 12049
imp 12050 89
all 12051
imp 12052 89
imp 12053 89
imp 12048 12054
imp 12055 89
imp 12056 89
imp 11360 12057
imp 12058 89
imp 12059 89
imp 373 12060
imp 12061 89
imp 12062 89
imp 356 12063
imp 12064 89
imp 12065 89
all 12066
imp 12067 89
imp 12068 89
all 12069
imp 12070 89
= 225 25
imp 12072 89
imp 11428 12073
imp 12074 89
imp 12075 89
imp 12071 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
spec 12042 5 1686
spec 12079 1 1686
= 225 349
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
imp 347 12088
imp 12089 89
= 225 366
imp 12091 89
all 12092
imp 12093 89
imp 12094 89
imp 364 12095
imp 12096 89
= 655 314
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
imp 312 12102
imp 12103 89
= 655 387
imp 12105 89
all 12106
imp 12107 89
imp 12108 89
imp 385 12109
imp 12110 89
= 655 405
imp 12112 89
all 12113
imp 12114 89
imp 12115 89
imp 403 12116
imp 12117 89
imp 12111 12118
imp 12104 12119
imp 1444 12120
all 12121
all 12122
all 12123
= 225 2198
imp 12125 89
all 12126
imp 12127 89
imp 12128 89
imp 2197 12129
imp 12130 89
imp 12131 89
imp 12124 12132
imp 12133 89
imp 12134 89
imp 12097 12135
imp 12136 89
imp 12137 89
imp 12090 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
spec 2060 112 1686
s 6016
= 341 12145
imp 12146 89
all 12147
imp 12148 89
* 1 12145
+ 12150 0
= 127 12151
imp 12152 89
all 12153
imp 12154 89
imp 12155 89
imp 12149 12156
imp 12157 89
* 357 112
s 12159
= 358 12160
imp 12161 89
all 12162
imp 12163 89
* 1 12160
+ 12165 51
= 127 12166
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 12164 12171
imp 12172 89
= 169 4927
imp 12174 89
all 12175
imp 12176 89
+ 4932 17
= 515 12178
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
imp 12177 12183
imp 12184 89
* 374 567
s 12186
= 7 12187
imp 12188 89
all 12189
imp 12190 89
* 1 12187
+ 12192 5
= 515 12193
imp 12194 89
all 12195
imp 12196 89
imp 12197 89
imp 12191 12198
imp 12199 89
* 397 567
s 12201
= 396 12202
imp 12203 89
all 12204
imp 12205 89
* 1 12202
+ 12207 18
= 515 12208
imp 12209 89
all 12210
imp 12211 89
imp 12212 89
imp 12206 12213
imp 12214 89
imp 12200 12215
imp 12185 12216
imp 562 12217
all 12218
all 12219
all 12220
* 568 112
s 12222
= 169 12223
imp 12224 89
all 12225
imp 12226 89
* 1 12223
+ 12228 17
= 127 12229
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
imp 12227 12234
imp 12235 89
imp 12236 89
imp 12221 12237
imp 12238 89
imp 12239 89
imp 12173 12240
imp 12241 89
imp 12242 89
imp 12158 12243
imp 12244 89
spec 12141 17 1686
mp 12158 1686 1686
mp 12173 1686 1686
= 2671 1518
imp 12249 89
all 12250
imp 12251 89
= 419 5414
imp 12253 89
all 12254
imp 12255 89
+ 5419 112
= 655 12257
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
imp 12256 12262
imp 12263 89
* 526 515
s 12265
= 7 12266
imp 12267 89
all 12268
imp 12269 89
* 1 12266
+ 12271 5
= 655 12272
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 12270 12277
imp 12278 89
* 527 515
s 12280
= 2707 12281
imp 12282 89
all 12283
imp 12284 89
* 1 12281
+ 12286 135
= 655 12287
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
imp 12285 12292
imp 12293 89
imp 12279 12294
imp 12264 12295
imp 12252 12296
= 2726 1641
imp 12298 89
all 12299
imp 12300 89
= 169 9215
imp 12302 89
all 12303
imp 12304 89
* 1 9215
+ 12306 17
= 558 12307
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
imp 12305 12312
imp 12313 89
* 734 655
s 12315
= 7 12316
imp 12317 89
all 12318
imp 12319 89
* 1 12316
+ 12321 5
= 558 12322
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 12320 12327
imp 12328 89
* 1234 655
s 12330
= 396 12331
imp 12332 89
all 12333
imp 12334 89
* 1 12331
+ 12336 18
= 558 12337
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 12335 12342
imp 12343 89
imp 12329 12344
imp 12314 12345
imp 12301 12346
all 12347
* 374 558
s 12349
= 7 12350
imp 12351 89
all 12352
imp 12353 89
* 1 12350
+ 12355 5
= 1440 12356
imp 12357 89
all 12358
imp 12359 89
imp 12360 89
imp 12354 12361
imp 12362 89
* 397 558
s 12364
= 396 12365
imp 12366 89
all 12367
imp 12368 89
* 1 12365
+ 12370 18
= 1440 12371
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 12369 12376
imp 12377 89
imp 12363 12378
imp 6190 12379
imp 2999 12380
all 12381
all 12382
spec 12383 17 1686
spec 12348 5 12384
spec 12297 1 12385
= 2842 1364
imp 12387 89
all 12388
imp 12389 89
= 2671 1440
imp 12391 89
all 12392
imp 12393 89
+ 1440 1
= 12395 5
imp 12396 89
all 12397
imp 12398 89
imp 12399 2850
imp 12394 12400
spec 2863 655 2864
spec 12401 1222 12402
mp 562 12403 1686
= 4134 1364
imp 12405 89
all 12406
imp 12407 89
= 2842 599
imp 12409 89
all 12410
imp 12411 89
= 12395 1479
imp 12413 89
all 12414
imp 12415 89
= 4022 5
imp 12417 89
all 12418
imp 12419 89
imp 12420 12399
imp 12416 12421
+ 1563 1
= 12423 17
imp 12424 89
all 12425
imp 12426 89
= 12423 5
imp 12428 89
all 12429
imp 12430 89
imp 108 12431
imp 12427 12432
all 12433
spec 125 655 1686
spec 12434 725 12435
spec 12422 1222 12436
spec 102 655 1686
mp 12412 12437 12438
= 4134 599
imp 12440 89
all 12441
imp 12442 89
imp 12420 12420
imp 4054 12444
= 4027 17
imp 12446 89
all 12447
imp 12448 89
imp 108 4062
imp 12449 12450
all 12451
spec 125 725 1686
spec 12452 725 12453
spec 12445 1222 12454
spec 92 725 1686
mp 12443 12455 12456
spec 102 725 1686
mp 12408 12457 12458
mp 12408 12439 12459
mp 12390 12404 12460
mp 1368 12386 12461
mp 12185 12462 1686
mp 12200 12463 1686
intro 12464
intro 12465
intro 12466
gen 12467
gen 12468
gen 12469
mp 12221 1686 12470
mp 12236 12471 1686
intro 12472
mp 12239 12248 12473
intro 12474
mp 12242 12247 12475
intro 12476
mp 12245 12246 12477
intro 12478
mp 12143 12144 12479
intro 12480
mp 2062 1686 12481
imp 1483 12120
all 12483
all 12484
all 12485
= 169 1489
imp 12487 89
all 12488
imp 12489 89
+ 1494 17
= 225 12491
imp 12492 89
all 12493
imp 12494 89
imp 12495 89
imp 12490 12496
imp 12497 89
imp 12498 89
imp 12486 12499
imp 12500 89
imp 12501 89
imp 12097 12502
imp 12503 89
imp 12504 89
imp 12090 12505
imp 12506 89
imp 12507 89
all 12508
imp 12509 89
spec 2087 112 1686
imp 603 12217
all 12512
all 12513
all 12514
imp 12515 12013
imp 12516 89
imp 12517 89
imp 12173 12518
imp 12519 89
imp 12520 89
imp 12158 12521
imp 12522 89
spec 12508 17 1686
= 2671 1479
imp 12525 89
all 12526
imp 12527 89
imp 12420 2850
imp 12528 12529
spec 2863 725 2864
spec 12530 1222 12531
mp 603 12532 1686
mp 12408 12533 12458
mp 1368 12386 12534
mp 12185 12535 1686
mp 12200 12536 1686
intro 12537
intro 12538
intro 12539
gen 12540
gen 12541
gen 12542
mp 12515 1686 12543
mp 12012 12544 1686
intro 12545
mp 12517 12248 12546
intro 12547
mp 12520 12247 12548
intro 12549
mp 12523 12524 12550
intro 12551
mp 12510 12511 12552
intro 12553
mp 2089 1686 12554
* 1373 112
s 12556
= 396 12557
imp 12558 89
all 12559
imp 12560 89
* 1 12557
+ 12562 18
= 127 12563
imp 12564 89
all 12565
imp 12566 89
imp 12567 89
imp 12561 12568
imp 12569 89
= 1309 12557
imp 12571 89
all 12572
imp 12573 89
+ 12562 225
= 127 12575
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 12574 12580
imp 12581 89
* 1527 127
s 12583
= 1412 12584
imp 12585 89
all 12586
imp 12587 89
* 1 12584
+ 12589 567
= 225 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 12588 12595
imp 12596 89
= 7 12584
imp 12598 89
all 12599
imp 12600 89
+ 12589 5
= 225 12602
imp 12603 89
all 12604
imp 12605 89
imp 12606 89
imp 12601 12607
imp 12608 89
= 225 1
imp 12609 12610
imp 12597 12611
* 1650 225
s 12613
= 169 12614
imp 12615 89
all 12616
imp 12617 89
* 1 12614
+ 12619 17
= 567 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12618 12625
imp 12626 89
= 7 12614
imp 12628 89
all 12629
imp 12630 89
+ 12619 5
= 567 12632
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
imp 12631 12637
imp 12638 89
imp 12639 104
imp 12627 12640
all 12641
imp 5199 104
imp 12185 12643
all 12644
all 12645
= 655 326
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
imp 325 12651
imp 12652 89
imp 12653 104
imp 12104 12654
all 12655
all 12656
all 12657
spec 339 112 1686
spec 12658 17 12659
spec 12646 734 12660
spec 12642 127 12661
spec 12612 8 12662
mp 12582 12663 1686
+ 608 1
= 12665 608
imp 12666 89
all 12667
imp 12668 89
+ 517 1
= 12670 517
imp 12671 89
all 12672
imp 12673 89
* 516 127
s 12675
= 419 12676
imp 12677 89
all 12678
imp 12679 89
* 1 12676
+ 12681 112
= 225 12682
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 12680 12687
imp 12688 89
* 517 127
s 12690
= 7 12691
imp 12692 89
all 12693
imp 12694 89
* 1 12691
+ 12696 5
= 225 12697
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
imp 12695 12702
imp 12703 89
= 2707 12584
imp 12705 89
all 12706
imp 12707 89
+ 12589 135
= 225 12709
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
imp 12708 12714
imp 12715 89
imp 12704 12716
imp 12689 12717
imp 12674 12718
+ 1222 1
= 12720 1222
imp 12721 89
all 12722
imp 12723 89
* 725 225
s 12725
= 169 12726
imp 12727 89
all 12728
imp 12729 89
* 1 12726
+ 12731 17
= 567 12732
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
imp 12730 12737
imp 12738 89
* 1222 225
s 12740
= 7 12741
imp 12742 89
all 12743
imp 12744 89
* 1 12741
+ 12746 5
= 567 12747
imp 12748 89
all 12749
imp 12750 89
imp 12751 89
imp 12745 12752
imp 12753 89
= 396 12614
imp 12755 89
all 12756
imp 12757 89
+ 12619 18
= 567 12759
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
imp 12758 12764
imp 12765 89
imp 12754 12766
imp 12739 12767
imp 12724 12768
all 12769
imp 1368 12217
all 12771
all 12772
spec 12773 225 1686
spec 12770 5 12774
spec 12719 1 12775
spec 92 734 1686
mp 12669 12776 12777
mp 12236 12778 1686
mp 12012 12779 1686
mp 12570 12664 12780
mp 11429 12555 12781
intro 12782
mp 11975 12482 12783
intro 12784
mp 11978 12083 12785
intro 12786
mp 12081 12082 12787
intro 12788
mp 12044 1686 12789
intro 12790
gen 12791
mp 12014 12031 12792
intro 12793
dne 12794
mp 11997 1686 12795
intro 12796
gen 12797
mp 2463 2477 12798
intro 12799
dne 12800
intro 12801
mp 542 1686 1686
intro 12803
intro 12804
mp 544 1686 12805
intro 12806
dne 12807
mp 542 12802 12808
intro 12809
mp 525 1686 1686
intro 12811
intro 12812
mp 544 1686 12813
intro 12814
dne 12815
mp 525 12810 12816
intro 12817
mp 545 1686 1686
intro 12819
intro 12820
mp 547 1686 12821
intro 12822
dne 12823
mp 545 12818 12824
intro 12825
mp 547 1686 4367
intro 12827
dne 12828
mp 373 12826 12829
intro 12830
mp 548 1686 1686
intro 12832
intro 12833
mp 550 1686 12834
intro 12835
dne 12836
mp 548 12831 12837
intro 12838
mp 550 1686 4383
intro 12840
dne 12841
mp 356 12839 12842
intro 12843
mp 551 12844 1686
mp 11984 1686 12845
intro 12846
gen 12847
mp 553 1686 12848
intro 12849
dne 12850
mp 11973 1686 12851
intro 12852
gen 12853
mp 556 1686 12854
intro 12855
dne 12856
intro 12857
gen 12858
gen 12859
mp 654 11972 12860
intro 12861
imp 301 89
all 12863
+ 975 5
= 12865 17
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 325 12870
imp 12871 89
imp 12872 89
all 12873
imp 12874 89
* 193 5
spec 502 12876 1686
spec 12875 17 12877
imp 333 89
all 12879
imp 12880 89
spec 12879 1 1686
= 12865 225
imp 12883 89
all 12884
imp 12885 89
imp 12886 89
imp 325 12887
imp 12888 89
imp 12889 333
* 901 1
+ 12891 5
= 12892 567
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 4741 12897
imp 12898 89
imp 12899 5129
all 12900
= 294 515
imp 12902 89
all 12903
imp 12904 89
imp 12905 89
imp 283 12906
imp 12907 89
= 515 285
imp 12909 89
all 12910
imp 12911 89
imp 12912 89
imp 283 12913
imp 12914 89
imp 12908 12915
all 12916
all 12917
spec 507 112 1686
spec 12918 17 12919
spec 12901 5 12920
spec 12890 1 12921
mp 301 12922 1686
mp 292 12882 12923
intro 12924
mp 12881 1686 12925
intro 12926
gen 12927
mp 12864 12878 12928
intro 12929
dne 12930
gen 12931
gen 12932
gen 12933
mp 514 12862 12934
intro 12935
mp 283 1686 1686
intro 12937
intro 12938
mp 300 1686 12939
intro 12940
dne 12941
mp 283 1686 12942
mp 298 1686 1686
intro 12944
intro 12945
mp 300 1686 12946
intro 12947
dne 12948
spec 316 1 1686
+ 5918 17
= 12951 42
= 975 313
spec 66 279 1686
spec 12953 1 12954
refl 294
law 12956
subst 12952 293 284 12955 12957
= 1 12951
subst 12959 294 127 1686 12957
subst 12610 294 285 12958 12960
mp 286 12950 12961
intro 12962
mp 318 1686 12963
intro 12964
gen 12965
mp 297 12949 12966
intro 12967
dne 12968
mp 289 12943 12969
intro 12970
intro 12971
gen 12972
gen 12973
gen 12974
gen 12975
mp 508 12936 12976
intro 12977
= 264 168
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 263 12983
imp 12984 89
imp 12985 89
all 12986
imp 12987 89
imp 501 12988
all 12989
= 7 168
imp 12991 89
all 12992
imp 12993 89
+ 9888 5
= 12995 0
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 12994 13000
imp 13001 89
imp 13002 89
all 13003
imp 13004 89
ind 501
+ 58 0
= 13007 0
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
imp 490 13012
imp 13013 89
spec 13003 0 1686
* 193 0
+ 13016 0
= 13017 0
spec 13009 0 1686
* 6 0
+ 13020 0
= 13021 1
mul0 193
law 13023
add0 13016
law 13025
subst 13022 13016 0 13024 13026
mp 13018 13019 13027
intro 13028
mp 13011 10726 13029
intro 13030
mp 13014 13015 13031
intro 13032
mp 13005 13006 13033
+ 234 5
= 13035 246
imp 13036 89
all 13037
imp 13038 89
imp 13039 89
imp 8172 13040
imp 13041 89
imp 13042 89
all 13043
imp 13044 89
mp 495 1686 1686
intro 13046
intro 13047
mp 497 1686 13048
intro 13049
dne 13050
+ 9298 5
= 13052 223
imp 13053 89
all 13054
imp 13055 89
imp 13056 89
imp 8263 13057
imp 13058 89
imp 13059 89
all 13060
imp 13061 89
= 6 246
imp 13063 89
+ 1836 1
= 13065 223
imp 13066 89
all 13067
imp 13068 89
+ 234 168
= 13070 246
imp 13071 89
all 13072
imp 13073 89
imp 13074 89
imp 13069 13075
imp 13076 89
spec 13060 6 1686
imp 9121 89
= 375 5
imp 13080 89
all 13081
imp 13082 89
imp 13079 13083
imp 5154 13084
spec 210 6 1686
spec 13085 246 13086
mp 5097 13087 1686
mp 13064 13088 1686
mp 13069 1686 13089
+ 251 6
= 13091 168
spec 13072 1 1686
+ 231 168
= 13094 1
s 264
+ 231 17
s 13097
= 13098 193
refl 13096
law 13100
subst 13099 264 17 1686 13101
addS 251 5
law 13103
subst 13095 13096 168 13102 13104
mp 13092 13093 13105
intro 13106
mp 13074 13090 13107
intro 13108
mp 13077 13078 13109
intro 13110
mp 13062 1686 13111
intro 13112
+ 234 0
= 13114 246
imp 13115 89
all 13116
imp 13117 89
imp 13118 89
imp 6042 13119
imp 13120 89
spec 13060 0 1686
spec 490 112 1686
mp 6042 1686 13123
* 246 193
+ 13125 0
= 13126 168
spec 13116 193 1686
* 223 6
+ 13129 0
= 13130 1
+ 251 246
+ 231 223
= 13133 1
+ 64 1
+ 64 168
= 13135 13136
= 1 223
subst 10804 6 246 1686 11035
refl 246
law 13140
subst 13138 246 6 13139 13141
+ 58 6
refl 13143
law 13144
subst 13137 6 246 13142 13145
subst 13134 13091 168 13105 13146
mulS 246 1
law 13148
add0 13125
law 13150
subst 13131 13125 13132 13149 13151
subst 13131 13132 168 13147 13152
mp 13127 13128 13153
intro 13154
mp 13118 13124 13155
intro 13156
mp 13121 13122 13157
intro 13158
mp 13062 1686 13159
intro 13160
mp 13064 13113 13161
intro 13162
dne 13163
mp 13062 1686 13164
intro 13165
gen 13166
mp 494 13051 13167
intro 13168
dne 13169
intro 13170
mp 263 1686 1686
intro 13172
intro 13173
mp 497 1686 13174
intro 13175
dne 13176
mp 263 13171 13177
mp 13045 1686 13178
intro 13179
gen 13180
mp 500 1686 13181
intro 13182
dne 13183
intro 13184
gen 13185
mp 12990 13034 13186
gen 13187
mp 503 12978 13188
intro 13189
imp 97 490
spec 175 0 1686
spec 13191 1 13192
mp 97 13193 8154
gen 13194
mp 491 13190 13195
intro 13196
= 5 51
= 17 51
= 224 2597
imp 13200 89
all 13201
imp 13202 89
+ 2602 127
= 112 13204
imp 13205 89
all 13206
imp 13207 89
imp 13208 89
imp 13203 13209
imp 13210 89
imp 3207 3809
imp 13211 13212
= 169 12160
imp 13214 89
all 13215
imp 13216 89
+ 12165 17
= 127 13218
imp 13219 89
all 13220
imp 13221 89
imp 13222 89
imp 13217 13223
imp 13224 89
= 7 12160
imp 13226 89
all 13227
imp 13228 89
+ 12165 5
= 127 13230
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13229 13235
imp 13236 89
imp 13237 104
imp 13225 13238
all 13239
= 567 326
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
imp 325 13245
imp 13246 89
imp 13247 104
imp 3058 13248
all 13249
all 13250
all 13251
spec 339 5 1686
spec 13252 1 13253
spec 337 51 13254
spec 13240 17 13255
spec 13213 51 13256
mp 468 13257 1686
mp 373 13258 1686
intro 13259
mp 468 1686 1686
intro 13261
intro 13262
mp 470 1686 13263
intro 13264
dne 13265
mp 468 13260 13266
intro 13267
mp 456 1686 1686
intro 13269
intro 13270
mp 470 1686 13271
intro 13272
dne 13273
mp 456 13268 13274
intro 13275
mp 471 1686 1686
intro 13277
intro 13278
mp 473 1686 13279
intro 13280
dne 13281
mp 471 13276 13282
intro 13283
mp 473 1686 4367
intro 13285
dne 13286
mp 373 13284 13287
intro 13288
mp 474 1686 1686
intro 13290
intro 13291
mp 476 1686 13292
intro 13293
dne 13294
mp 474 13289 13295
intro 13296
mp 476 1686 4383
intro 13298
dne 13299
mp 356 13297 13300
intro 13301
mp 477 13302 1686
mp 13199 1686 13303
intro 13304
gen 13305
mp 479 1686 13306
intro 13307
dne 13308
mp 13198 1686 13309
intro 13310
gen 13311
mp 482 1686 13312
intro 13313
dne 13314
intro 13315
gen 13316
mp 486 13197 13317
intro 13318
= 5 0
= 224 2582
imp 13321 89
all 13322
imp 13323 89
+ 2587 127
= 112 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13324 13330
imp 13331 89
imp 3149 3809
imp 13332 13333
= 169 12145
imp 13335 89
all 13336
imp 13337 89
+ 12150 17
= 127 13339
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 13338 13344
imp 13345 89
= 7 12145
imp 13347 89
all 13348
imp 13349 89
+ 12150 5
= 127 13351
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
imp 13350 13356
imp 13357 89
imp 13358 104
imp 13346 13359
all 13360
spec 337 0 13254
spec 13361 17 13362
spec 13334 0 13363
mp 431 13364 1686
mp 356 13365 1686
intro 13366
mp 431 1686 1686
intro 13368
intro 13369
mp 433 1686 13370
intro 13371
dne 13372
mp 431 13367 13373
intro 13374
mp 418 1686 1686
intro 13376
intro 13377
mp 433 1686 13378
intro 13379
dne 13380
mp 418 13375 13381
intro 13382
mp 434 1686 1686
intro 13384
intro 13385
mp 436 1686 13386
intro 13387
dne 13388
mp 434 13383 13389
intro 13390
mp 436 1686 4367
intro 13392
dne 13393
mp 373 13391 13394
intro 13395
mp 437 1686 1686
intro 13397
intro 13398
mp 439 1686 13399
intro 13400
dne 13401
mp 437 13396 13402
intro 13403
mp 439 1686 4383
intro 13405
dne 13406
mp 356 13404 13407
intro 13408
mp 440 13409 1686
mp 1744 1686 13410
intro 13411
gen 13412
mp 442 1686 13413
intro 13414
dne 13415
mp 13320 1686 13416
intro 13417
gen 13418
mp 445 1686 13419
intro 13420
dne 13421
intro 13422
gen 13423
mp 448 13319 13424
intro 13425
+ 975 17
= 13427 225
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 312 13432
imp 13433 89
+ 6095 112
= 13435 567
imp 13436 89
all 13437
imp 13438 89
imp 13439 89
imp 5899 13440
imp 13441 89
+ 6095 5
= 13443 567
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
imp 3550 13448
imp 13449 89
imp 13450 5528
imp 13442 13451
+ 6107 17
= 13453 515
imp 13454 89
all 13455
imp 13456 89
imp 13457 89
imp 5263 13458
imp 13459 89
= 7 5259
imp 13461 89
all 13462
imp 13463 89
+ 6107 5
= 13465 515
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 13464 13470
imp 13471 89
imp 13472 104
imp 13460 13473
all 13474
= 252 655
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
imp 250 13480
imp 13481 89
= 264 655
imp 13483 89
all 13484
imp 13485 89
imp 13486 89
imp 263 13487
imp 13488 89
imp 13489 104
imp 13482 13490
all 13491
all 13492
spec 276 127 1686
spec 13493 278 13494
spec 13475 5 13495
spec 13452 1 13496
imp 3559 13450
+ 6129 5
= 13499 515
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 1022 13504
imp 13505 89
imp 1031 13506
all 13507
= 655 285
imp 13509 89
all 13510
imp 13511 89
imp 13512 89
imp 283 13513
imp 13514 89
= 294 655
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 283 13520
imp 13521 89
imp 13515 13522
all 13523
all 13524
spec 305 127 1686
spec 13525 112 13526
spec 13508 17 13527
spec 13498 5 13528
mp 321 13529 1686
mp 13434 13497 13530
spec 13498 1 13528
mp 333 13532 1686
mp 12889 13531 13533
intro 13534
intro 13535
gen 13536
gen 13537
gen 13538
gen 13539
gen 13540
mp 340 13426 13541
intro 13542
mp 291 1686 12939
intro 13544
dne 13545
mp 283 1686 13546
spec 13429 1 1686
= 12951 1
subst 13549 285 127 5838 12958
mp 295 13548 13550
intro 13551
mp 13431 1686 13552
intro 13553
gen 13554
mp 288 5828 13555
intro 13556
dne 13557
mp 298 13547 13558
intro 13559
intro 13560
gen 13561
gen 13562
gen 13563
gen 13564
mp 306 13543 13565
intro 13566
imp 236 89
all 13568
= 232 13097
= 6481 1777
imp 13571 11555
= 1846 13
= 225 5
imp 13573 13574
all 13575
spec 46 112 1686
spec 13576 17 13577
spec 13572 231 13578
+ 2447 127
= 13580 1
+ 9298 112
+ 2447 112
= 13582 13583
imp 843 5528
imp 121 13585
spec 214 5 1686
spec 13586 1 13587
= 419 226
imp 13589 89
all 13590
imp 13591 89
= 224 568
imp 13593 89
all 13594
imp 13595 89
+ 664 112
= 13597 567
+ 9298 127
= 13599 567
imp 13600 204
imp 13598 13601
imp 13596 13602
= 1309 516
imp 13604 89
all 13605
imp 13606 89
+ 569 127
= 13608 515
* 568 1
+ 13610 225
= 13611 515
imp 13612 204
imp 13609 13613
imp 13607 13614
all 13615
= 1412 725
imp 13617 89
all 13618
imp 13619 89
+ 1449 225
= 13621 655
* 516 1
+ 13623 17
= 13624 655
imp 13625 204
imp 13622 13626
imp 13620 13627
all 13628
all 13629
= 224 599
imp 13631 89
all 13632
imp 13633 89
+ 1572 112
= 13635 558
* 725 1
+ 13637 17
= 13638 558
imp 13639 204
imp 13636 13640
imp 13634 13641
all 13642
all 13643
all 13644
= 232 1440
= 235 1440
imp 13647 204
imp 13646 13648
imp 230 13649
all 13650
all 13651
all 13652
all 13653
spec 244 225 1686
spec 13654 127 13655
spec 13645 17 13656
spec 13630 112 13657
spec 13616 1 13658
spec 13603 5 13659
mp 13592 13660 1686
mp 236 13661 1686
mp 233 13662 1686
mp 108 13588 13663
= 1309 568
imp 13665 89
all 13666
imp 13667 89
= 13580 567
= 13582 567
imp 13670 843
imp 13669 13671
imp 13668 13672
= 1412 516
imp 13674 89
all 13675
imp 13676 89
+ 569 225
= 13678 515
+ 13610 127
= 13680 515
imp 13681 204
imp 13679 13682
imp 13677 13683
all 13684
= 1807 725
imp 13686 89
all 13687
imp 13688 89
+ 1449 567
= 13690 655
imp 13691 13626
imp 13689 13692
all 13693
all 13694
spec 13645 112 13656
spec 13695 17 13696
spec 13685 5 13697
spec 13673 1 13698
mp 230 13699 1686
mp 233 13700 1686
mp 236 13701 1686
mp 204 13664 13702
subst 5562 5 1 13703 5564
subst 8403 1 5 13704 8405
refl 13097
law 13706
subst 13584 5 1 13705 13707
= 1 13597
refl 235
law 13710
subst 13709 235 225 1686 13711
subst 3934 235 13097 13708 13712
subst 13581 225 13097 13713 1686
mp 13570 13579 13714
mp 11352 1686 13715
intro 13716
gen 13717
mp 13569 1686 13718
intro 13719
dne 13720
mp 37 1686 13721
intro 13722
gen 13723
mp 255 1686 13724
intro 13725
dne 13726
intro 13727
mp 268 1686 1686
intro 13729
intro 13730
mp 270 1686 13731
intro 13732
dne 13733
mp 268 13728 13734
intro 13735
mp 270 1686 13174
intro 13737
dne 13738
mp 263 13736 13739
intro 13740
mp 271 13741 1686
intro 13742
mp 256 1686 1686
intro 13744
intro 13745
mp 258 1686 13746
intro 13747
dne 13748
mp 256 13743 13749
intro 13750
mp 250 1686 1686
intro 13752
intro 13753
mp 258 1686 13754
intro 13755
dne 13756
mp 250 13751 13757
intro 13758
mp 259 13759 1686
intro 13760
intro 13761
gen 13762
gen 13763
gen 13764
gen 13765
mp 277 13567 13766
intro 13767
s 13580
+ 13769 1
= 13770 13580
imp 13771 89
all 13772
imp 13773 89
spec 181 232 1686
+ 13597 1
= 13776 13580
imp 13777 89
all 13778
imp 13779 89
= 13770 13597
imp 13781 89
all 13782
imp 13783 89
+ 12222 225
s 13785
+ 13786 1
* 568 17
+ 13788 127
= 13787 13789
imp 13790 89
all 13791
imp 13792 89
+ 13789 1
= 13794 5
imp 13795 89
all 13796
imp 13797 89
= 13787 5
imp 13799 89
all 13800
imp 13801 89
imp 13798 13802
imp 13793 13803
+ 12675 567
s 13805
+ 13806 1
= 13807 17
imp 13808 89
all 13809
imp 13810 89
= 13807 5
imp 13812 89
all 13813
imp 13814 89
imp 108 13815
imp 13811 13816
all 13817
s 232
spec 125 13819 1686
spec 13818 235 13820
spec 13804 232 13821
+ 2447 226
+ 13823 1
= 13824 13597
imp 13825 89
all 13826
imp 13827 89
= 13770 13823
imp 13829 89
all 13830
imp 13831 89
+ 12222 568
= 13787 13833
imp 13834 89
all 13835
imp 13836 89
+ 13833 1
= 13838 5
imp 13839 89
all 13840
imp 13841 89
imp 13842 13802
imp 13837 13843
spec 13818 13133 13820
spec 13844 235 13845
+ 2447 223
+ 13847 1
= 13848 13823
imp 13849 89
all 13850
imp 13851 89
= 13770 13847
imp 13853 89
all 13854
imp 13855 89
+ 12222 226
= 13787 13857
imp 13858 89
all 13859
imp 13860 89
+ 13857 1
= 13862 5
imp 13863 89
all 13864
imp 13865 89
imp 13866 13802
imp 13861 13867
+ 231 246
spec 13818 13869 13820
spec 13868 13133 13870
= 13819 13869
= 13769 1
imp 13873 13802
spec 110 13819 1686
spec 13874 13869 13875
= 1 13847
addS 231 112
law 13878
refl 13869
law 13880
subst 13877 13869 13819 13879 13881
mp 13872 13876 13882
mp 13856 13871 13883
+ 2447 1
= 13885 2447
imp 13886 89
all 13887
imp 13888 89
+ 12222 1
= 13890 12222
imp 13891 89
all 13892
imp 13893 89
+ 12222 5
= 13862 13895
imp 13896 89
all 13897
imp 13898 89
imp 3751 13899
imp 13894 13900
+ 12675 1
= 13902 12675
imp 13903 89
all 13904
imp 13905 89
+ 12675 17
+ 13907 1
+ 12675 5
= 13908 13909
imp 13910 89
all 13911
imp 13912 89
imp 108 13913
imp 13906 13914
all 13915
+ 12725 1
= 13917 112
imp 13918 89
all 13919
imp 13920 89
+ 12725 17
+ 13922 1
= 13923 135
imp 13924 89
all 13925
imp 13926 89
imp 108 13927
imp 13921 13928
all 13929
all 13930
spec 144 231 1686
spec 13931 231 13932
spec 13916 246 13933
spec 13901 223 13934
spec 92 231 1686
mp 13889 13935 13936
mp 230 13937 1686
mp 13852 13884 13938
mp 13832 13846 13939
+ 664 1
= 13941 13597
imp 13942 89
all 13943
imp 13944 89
= 13824 664
imp 13946 89
all 13947
imp 13948 89
= 13838 13788
imp 13950 89
all 13951
imp 13952 89
+ 13788 1
= 13954 5
imp 13955 89
all 13956
imp 13957 89
imp 13958 13842
imp 13953 13959
+ 12675 516
+ 13961 1
= 13962 17
imp 13963 89
all 13964
imp 13965 89
= 13962 5
imp 13967 89
all 13968
imp 13969 89
imp 108 13970
imp 13966 13971
all 13972
spec 125 13133 1686
spec 13973 234 13974
spec 13960 235 13975
* 226 168
+ 13977 1
= 13978 664
imp 13979 89
all 13980
imp 13981 89
= 13824 13977
imp 13983 89
all 13984
imp 13985 89
* 568 246
= 13838 13987
imp 13988 89
all 13989
imp 13990 89
+ 13987 1
= 13992 5
imp 13993 89
all 13994
imp 13995 89
imp 13996 13842
imp 13991 13997
spec 13973 13129 13974
spec 13998 234 13999
= 13133 13129
= 13823 1
imp 14002 13842
spec 110 13133 1686
spec 14003 13129 14004
= 1 13977
mulS 223 5
law 14007
refl 13129
law 14009
subst 14006 13129 13133 14008 14010
mp 14001 14005 14011
mp 13986 14000 14012
= 1309 226
imp 14014 89
all 14015
imp 14016 89
= 1412 568
imp 14018 89
all 14019
imp 14020 89
= 13992 569
imp 14022 89
all 14023
imp 14024 89
imp 5154 14025
imp 14021 14026
= 1807 516
imp 14028 89
all 14029
imp 14030 89
* 516 17
+ 14032 1
= 14033 1449
imp 14034 89
all 14035
imp 14036 89
imp 108 14037
imp 14031 14038
all 14039
+ 725 1
= 14041 112
imp 14042 89
all 14043
imp 14044 89
* 725 17
+ 14046 1
= 14047 148
imp 14048 89
all 14049
imp 14050 89
imp 108 14051
imp 14045 14052
all 14053
all 14054
spec 157 223 1686
spec 14055 223 14056
spec 14040 6 14057
spec 14027 1 14058
spec 92 223 1686
mp 14017 14059 14060
mp 186 14061 1686
mp 13982 14013 14062
mp 13949 13976 14063
= 235 235
spec 13943 17 1686
mp 14065 14066 13711
intro 14067
mp 13945 14064 14068
mp 13828 13940 14069
mp 13784 13822 14070
= 235 232
= 13597 1
imp 14073 13798
spec 110 235 1686
spec 14074 232 14075
= 1 13580
refl 232
law 14078
subst 14077 232 225 1686 14079
subst 14073 225 232 14080 1686
mp 14072 14076 14081
mp 13780 14071 14082
mp 13774 13775 14083
intro 14084
imp 204 89
spec 221 1 1686
spec 220 5 14087
mp 14086 14088 1686
mp 186 14085 14089
intro 14090
dne 14091
intro 14092
intro 14093
intro 14094
gen 14095
gen 14096
gen 14097
gen 14098
gen 14099
gen 14100
mp 245 13768 14101
intro 14102
imp 8403 89
spec 209 5 8385
imp 851 843
spec 206 5 1686
spec 14106 1 14107
mp 200 14108 1686
mp 204 14105 14109
spec 10934 1 10935
subst 8403 1 5 1686 8405
mp 104 14111 14112
mp 108 1686 14113
intro 14114
mp 14104 14110 14115
intro 14116
gen 14117
gen 14118
mp 222 14103 14119
intro 14120
spec 5163 1 5164
spec 8148 5 14122
spec 5531 1 5532
mp 108 14124 1686
mp 187 14125 1686
mp 186 14123 14126
mp 204 14127 1686
mp 5145 5146 14128
intro 14129
dne 14130
intro 14131
intro 14132
gen 14133
gen 14134
mp 215 14121 14135
intro 14136
mp 192 10666 1686
= 224 112
imp 14139 89
all 14140
imp 14141 89
spec 14140 1 1686
+ 223 5
= 14144 1
= 1 133
refl 135
law 14147
subst 14146 135 17 1686 14148
subst 3857 17 135 14149 3859
= 14144 128
+ 51 1777
+ 112 193
+ 127 6
= 1 14154
= 14154 1
+ 112 341
+ 127 6694
= 14158 1
+ 51 113
+ 51 4693
= 14161 341
spec 6908 1 6909
refl 14160
law 14164
subst 14162 113 1777 14163 14165
+ 127 341
+ 51 128
= 14167 14168
spec 6920 51 6921
spec 14169 1 14170
subst 14159 14160 14152 14166 14171
= 14154 128
refl 14153
law 14174
subst 14173 193 341 9170 14175
subst 14156 14157 14152 14172 14176
subst 14155 14153 14152 14177 14175
+ 7313 1
+ 1843 5
= 14180 1
+ 1843 1
= 14182 14168
spec 8558 112 8559
spec 14183 1 14184
subst 14181 14160 14152 14166 14185
= 14144 13
refl 419
law 14188
subst 14187 246 7313 7536 14189
subst 14145 14179 14152 14186 14190
subst 14145 14152 14153 14178 14191
subst 14151 193 5 9905 14192
subst 14145 135 17 14150 14193
mp 8143 14143 14194
intro 14195
mp 14142 1686 14196
intro 14197
gen 14198
mp 196 14138 14199
intro 14200
dne 14201
mp 8146 1686 14202
intro 14203
= 112 113
= 1 1786
refl 1784
law 14207
subst 14206 1784 17 1790 14208
subst 14205 0 1 10671 14209
subst 3809 25 5 1686 14210
mp 37 1686 14211
intro 14212
dne 14213
mp 8146 1686 14214
intro 14215
mp 192 14204 14216
intro 14217
dne 14218
mp 8146 1686 14219
intro 14220
gen 14221
mp 107 1686 14222
intro 14223
dne 14224
intro 14225
intro 14226
gen 14227
gen 14228
mp 211 14137 14229
intro 14230
imp 186 89
= 8 168
imp 14233 89
all 14234
imp 14235 89
imp 14232 14236
all 14237
imp 206 14238
all 14239
imp 97 89
imp 14241 10699
all 14242
ind 206
mp 97 1686 8154
intro 14245
dne 14246
intro 14247
gen 14248
mp 14243 14244 14249
= 25 246
imp 14251 89
all 14252
imp 14253 89
spec 175 1 1686
spec 174 17 14255
imp 10761 888
spec 14257 1 1686
imp 1064 3822
spec 175 17 1686
spec 14259 1 14260
mp 121 14261 1686
subst 3741 193 5 9905 14262
mp 8146 1686 14263
intro 14264
mp 851 14258 14265
mp 843 14256 14266
subst 10757 193 5 9905 14267
mp 14254 1686 14268
intro 14269
gen 14270
mp 196 14138 14271
intro 14272
dne 14273
mp 14236 1686 14274
intro 14275
spec 97 6 1686
subst 10682 0 1 10671 14277
mp 14236 1686 14278
intro 14279
mp 192 14276 14280
intro 14281
dne 14282
intro 14283
gen 14284
intro 14285
gen 14286
mp 14240 14250 14287
mp 207 14231 14288
intro 14289
= 193 0
imp 14291 89
= 6 193
imp 14293 89
all 14294
imp 14295 89
imp 14292 14296
imp 198 14297
all 14298
= 0 0
imp 14300 89
= 0 193
imp 14302 89
all 14303
imp 14304 89
imp 14301 14305
ind 198
mp 14300 1686 1770
intro 14308
dne 14309
intro 14310
mp 14306 14307 14311
= 193 193
spec 14294 1 1686
refl 193
law 14315
mp 14313 14314 14316
intro 14317
intro 14318
intro 14319
gen 14320
mp 14299 14312 14321
mp 199 14290 14322
intro 14323
mp 186 14123 1686
spec 110 1 1686
spec 109 5 14326
subst 5562 5 1 1686 5564
mp 8403 14327 14328
mp 204 14325 14329
mp 5145 5146 14330
intro 14331
intro 14332
gen 14333
gen 14334
mp 190 14324 14335
intro 14336
nz 1
law 14338
+ 5 193
= 14340 9126
+ 1 6
= 14342 9156
= 6 0
imp 14343 14344
+ 1 168
= 14346 13
= 168 5
imp 14347 14348
all 14349
spec 46 193 1686
spec 14350 0 14351
spec 14345 5 14352
+ 17 6
= 14354 1
= 1 1784
refl 9126
law 14357
subst 14356 9126 5 9130 14358
subst 9106 5 9126 14359 1686
+ 17 6694
= 14361 1
+ 17 341
= 14363 9115
spec 6761 51 6762
spec 14364 1 14365
subst 14362 8002 9103 9113 14366
= 14354 25
refl 14340
law 14369
subst 14368 193 341 9170 14370
subst 14355 8001 9103 14367 14371
subst 14355 9103 7 9145 14372
subst 14355 7 9126 14360 14373
mp 14341 14353 14374
mp 14291 14339 14375
mp 89 1686 14376
intro 14377
gen 14378
mp 179 1686 14379
intro 14380
dne 14381
intro 14382
gen 14383
mp 182 14337 14384
intro 14385
spec 11045 1 1686
+ 246 5
= 14388 193
refl 25
law 14390
subst 1558 25 5 1686 14391
subst 5562 5 25 14392 5564
= 14388 1
+ 51 42
s 25
= 1 2706
= 2706 1
+ 42 51
+ 5 112
+ 14400 51
= 14401 1
+ 1 1732
spec 8003 17 8005
+ 1 1776
+ 5 1781
= 14406 8
refl 14405
law 14408
subst 14407 1776 1732 1780 14409
+ 14400 1
= 14411 6759
spec 22 17 6477
spec 14412 51 14413
subst 14402 14405 14403 14410 14414
subst 14402 14403 14395 14404 14415
s 42
= 1 14401
+ 42 0
s 14419
+ 14400 0
s 14421
= 14422 193
add0 42
law 14424
refl 14420
law 14426
subst 14423 14419 42 14425 14427
addS 42 0
law 14429
subst 14402 14420 14417 14428 14430
refl 14399
law 14432
subst 14418 14399 14417 14431 14433
= 2706 193
spec 1778 1 1779
refl 14396
law 14437
subst 14435 25 42 14436 14438
subst 14398 14417 14399 14434 14439
subst 14398 14399 14395 14416 14440
subst 14397 14396 14395 14441 14438
+ 7313 5
= 14443 1
+ 51 135
= 14445 341
refl 9115
law 14447
subst 14446 25 42 14436 14448
= 14179 14160
spec 8558 17 8559
spec 14450 1 14451
subst 14444 9115 14395 14449 14452
= 14388 13
refl 169
law 14455
subst 14454 168 1732 1800 14456
subst 14394 9114 14395 14453 14457
subst 14394 14395 14396 14442 14458
subst 14389 25 5 14393 14459
mp 170 14387 14460
intro 14461
mp 11047 1686 14462
intro 14463
gen 14464
mp 107 1686 14465
intro 14466
dne 14467
intro 14468
gen 14469
gen 14470
mp 176 14386 14471
intro 14472
spec 130 1 1686
+ 113 5
= 14475 18
= 7236 113
= 4693 112
imp 14477 14478
= 4561 8
= 4560 5
imp 14480 14481
all 14482
spec 40 113 1686
spec 14483 17 14484
spec 14479 5 14485
+ 4693 17
= 14487 1
+ 1 14400
+ 133 5
= 1 14490
= 14490 1
+ 17 127
+ 14493 5
= 14494 1
+ 5 1777
spec 32 112 6777
+ 17 4693
= 14498 25
refl 6759
law 14500
subst 14499 113 1777 14163 14501
+ 14493 1
+ 17 128
= 14503 14504
spec 6434 112 6435
spec 14505 1 14506
subst 14495 6759 14496 14502 14507
subst 14495 14496 14489 14497 14508
= 14490 13
spec 6908 5 6909
refl 159
law 14512
subst 14510 135 14400 14511 14513
subst 14492 14411 14489 14509 14514
subst 14491 159 14489 14515 14513
+ 1777 5
+ 5 127
+ 14518 17
= 14519 1
+ 1 135
+ 5 133
= 14522 8
refl 14521
law 14524
subst 14523 135 14400 14511 14525
+ 14518 1
= 14527 6929
spec 22 112 6477
spec 14528 5 14529
subst 14520 14521 14489 14526 14530
= 14487 42
refl 14475
law 14533
subst 14532 113 1777 14163 14534
subst 14488 14517 14489 14531 14535
subst 14488 14489 159 14516 14536
subst 14488 159 18 1686 14537
mp 14476 14486 14538
mp 114 14474 14539
intro 14540
mp 132 1686 14541
intro 14542
gen 14543
mp 162 1686 14544
intro 14545
dne 14546
intro 14547
gen 14548
gen 14549
gen 14550
mp 167 14473 14551
intro 14552
* 225 112
+ 14554 1
= 14555 146
imp 14556 89
all 14557
imp 14558 89
* 567 127
+ 14560 1
= 14561 14554
imp 14562 89
all 14563
imp 14564 89
+ 7144 7015
+ 14554 14566
= 14567 146
spec 14563 14566 1686
+ 7169 64
+ 14560 14570
= 14571 7659
= 1 6317
refl 980
law 14574
subst 14573 980 127 1686 14575
subst 5835 127 980 14576 5837
* 6317 5
+ 7169 14578
+ 14560 14579
* 6317 1
= 14580 14581
= 1 4693
refl 113
law 14584
subst 14583 113 17 1686 14585
subst 3857 17 113 14586 3859
= 14580 1
+ 7144 7284
+ 6358 14589
+ 64 14590
* 980 113
* 6317 4693
= 1 14593
= 14593 1
+ 5 225
* 14596 1777
+ 17 567
* 14598 14518
= 14599 1
+ 64 7144
+ 6358 7284
+ 14601 14602
+ 7168 7169
* 127 567
+ 6377 14605
+ 14604 14606
= 14607 1
+ 7144 14602
+ 64 14609
+ 7169 14606
+ 7168 14611
= 14612 7187
+ 7169 6404
+ 6377 8543
= 14614 14615
spec 9576 6358 9577
spec 14616 7284 14617
refl 14610
law 14619
subst 14613 14609 14590 14618 14620
+ 14604 1
+ 7168 8543
= 14622 14623
spec 7304 7144 7305
spec 14624 14602 14625
subst 14608 14610 14591 14621 14626
* 5 1777
* 225 1777
+ 14628 14629
* 17 14518
* 567 14518
+ 14631 14632
= 14633 1
+ 14601 14629
+ 14604 14632
= 14636 14622
= 14632 1
+ 6691 14554
+ 6988 14560
= 14640 1
+ 6358 14554
+ 6377 14560
= 14643 6404
spec 6995 112 6996
refl 14642
law 14646
subst 14644 14554 7284 14645 14647
+ 1 14560
= 14640 14649
refl 14639
law 14651
subst 14650 6691 6358 6997 14652
subst 14641 14642 14602 14648 14653
* 567 8
+ 6988 6994
= 14655 14656
* 515 8
* 515 5
+ 14659 9720
= 14658 14660
all 14661
spec 74 225 1686
spec 14662 1 14663
spec 14657 112 14664
subst 14638 14639 14602 14654 14665
refl 14635
law 14667
subst 14637 14629 14602 14666 14668
+ 1 14632
= 14633 14670
= 14631 1
+ 59 7144
+ 69 7169
= 14674 9413
refl 14673
law 14676
subst 14675 59 64 8603 14677
spec 6545 1 6546
spec 72 112 14679
subst 14672 14673 14601 14678 14680
refl 14630
law 14682
subst 14671 14628 14601 14681 14683
subst 14634 14635 14603 14669 14684
* 14598 1
+ 70 6994
= 14686 14687
* 135 1
+ 817 59
= 14689 14690
all 14691
spec 80 5 1686
spec 14692 225 14693
spec 14688 1777 14694
subst 14600 14630 14603 14685 14695
subst 14600 14603 14591 14627 14696
* 14596 113
* 14598 4693
= 14699 14686
refl 14698
law 14701
subst 14700 113 1777 14163 14702
* 1 4693
= 14593 14704
spec 6638 5 6639
refl 14592
law 14707
subst 14705 980 14596 14706 14708
subst 14595 14698 14597 14703 14709
subst 14595 14597 14591 14697 14710
subst 14594 14592 14591 14711 14708
+ 6358 7144
+ 64 14713
+ 7284 14714
+ 6377 7169
+ 7168 14716
+ 14605 14717
= 14718 1
+ 7284 14713
+ 64 14720
+ 14605 14716
+ 7168 14722
= 14723 7187
= 14722 1
+ 7284 7144
+ 6358 14726
+ 14605 7169
+ 6377 14728
= 14729 6404
+ 14605 1
+ 1 14605
= 14731 14732
spec 15 7284 1686
spec 14733 7144 14734
refl 14727
law 14736
subst 14730 14726 14589 14735 14737
+ 14605 6404
+ 6377 14731
= 14739 14740
* 225 515
+ 14742 8
+ 14742 1
+ 5 14744
= 14743 14745
all 14746
spec 34 7284 1686
spec 14747 6358 14748
spec 14741 7144 14749
subst 14725 14727 14590 14738 14750
refl 14721
law 14752
subst 14724 14720 14590 14751 14753
+ 14605 7187
+ 7168 14731
= 14755 14756
spec 14747 64 14748
spec 14757 14713 14758
subst 14719 14721 14591 14754 14759
* 980 1
+ 7144 14761
+ 7284 14762
+ 14605 14579
= 14764 14731
= 14579 1
+ 64 6358
+ 7144 14767
+ 7168 6377
+ 7169 14769
= 14770 1
+ 7144 6358
+ 64 14772
+ 7169 6377
+ 7168 14774
= 14775 7187
spec 9414 6358 9415
refl 14773
law 14778
subst 14776 14772 14713 14777 14779
+ 7169 7187
= 14781 14623
spec 9576 64 9577
spec 14782 6358 14783
subst 14771 14773 14714 14780 14784
= 14579 8543
= 14578 1
* 14596 1
* 14598 5
= 14789 1
+ 59 6691
+ 69 6988
= 14792 1
+ 64 6691
+ 7168 6988
= 14795 7187
refl 14794
law 14797
subst 14796 6691 6358 6997 14798
= 14792 7001
refl 14791
law 14801
subst 14800 59 64 8603 14802
subst 14793 14794 14767 14799 14803
spec 14688 1 14694
subst 14790 14791 14767 14804 14805
= 14578 64
refl 14761
law 14808
subst 14807 980 14596 14706 14809
subst 14787 14788 14767 14806 14810
refl 14762
law 14812
subst 14786 14761 14767 14811 14813
subst 14766 14768 14714 14785 14814
refl 14763
law 14816
subst 14765 14762 14714 14815 14817
+ 1 14579
= 14580 14819
+ 14554 14762
refl 14821
law 14822
subst 14820 14554 7284 14645 14823
subst 14588 14763 14715 14818 14824
subst 14588 14715 14591 14760 14825
subst 14588 14591 14592 14712 14826
subst 14582 113 17 14587 14827
subst 14572 980 127 14577 14828
mp 14568 14569 14829
intro 14830
mp 14565 1686 14831
intro 14832
gen 14833
mp 116 1686 14834
intro 14835
dne 14836
mp 14559 1686 14837
intro 14838
gen 14839
mp 131 1686 14840
intro 14841
dne 14842
intro 14843
intro 14844
gen 14845
gen 14846
gen 14847
gen 14848
mp 158 14553 14849
intro 14850
+ 225 112
+ 14852 1
= 14853 133
imp 14854 89
all 14855
imp 14856 89
+ 567 127
+ 14858 1
= 14859 14852
imp 14860 89
all 14861
imp 14862 89
+ 14852 8
= 14864 133
spec 14861 8 1686
+ 14858 18
= 14867 1777
+ 6317 1
= 14867 14869
= 14867 1
+ 5 2258
+ 1 14872
+ 980 113
+ 6317 4693
= 1 14875
= 14875 1
+ 14596 1777
+ 14598 14518
= 14879 1
+ 1 2258
+ 5 14881
spec 32 2258 6777
+ 225 1777
+ 5 14884
+ 567 14518
+ 17 14886
= 14887 25
= 14886 1
+ 1 14852
+ 5 14858
= 14891 8
spec 6638 112 6639
refl 14890
law 14894
subst 14892 14852 2258 14893 14895
+ 567 8
+ 5 4623
= 14897 14898
+ 515 8
+ 5 4638
= 14900 14901
all 14902
spec 34 225 1686
spec 14903 1 14904
spec 14899 112 14905
subst 14889 14890 14881 14896 14906
refl 14885
law 14908
subst 14888 14884 14881 14907 14909
+ 14598 1
+ 17 4623
= 14911 14912
spec 6434 225 6435
spec 14913 1777 14914
subst 14880 14885 14882 14910 14915
subst 14880 14882 14873 14883 14916
+ 14596 113
+ 14598 4693
= 14919 14911
refl 14918
law 14921
subst 14920 113 1777 14163 14922
+ 1 4693
= 14875 14924
refl 14874
law 14926
subst 14925 980 14596 14706 14927
subst 14877 14918 14878 14923 14928
subst 14877 14878 14873 14917 14929
subst 14876 14874 14873 14930 14927
+ 2258 13
+ 127 567
+ 14933 3861
= 14934 1
+ 1 14596
+ 112 14936
+ 5 14598
+ 127 14938
= 14939 1
+ 112 14596
+ 1 14941
+ 127 14598
+ 5 14943
= 14944 8
+ 127 25
= 14946 14504
spec 6920 5 6921
spec 14947 225 14948
refl 14942
law 14950
subst 14945 14941 14872 14949 14951
spec 6930 14596 6931
subst 14940 14942 14873 14952 14953
+ 225 13
+ 112 14955
+ 567 3861
+ 127 14957
= 14958 128
= 14957 1
+ 1 980
+ 5 6317
= 14962 8
refl 14961
law 14964
subst 14963 980 14596 14706 14965
spec 14899 5 14905
subst 14960 14961 14936 14966 14967
refl 14956
law 14969
subst 14959 14955 14936 14968 14970
+ 14933 1
+ 127 4623
= 14972 14973
+ 980 1
= 14975 6917
all 14976
spec 23 112 1686
spec 14977 225 14978
spec 14974 13 14979
subst 14935 14956 14937 14971 14980
subst 14935 14937 14873 14954 14981
+ 2258 8
+ 14933 18
= 14984 14972
refl 14983
law 14986
subst 14985 8 13 6719 14987
+ 1 18
= 14867 14989
refl 14864
law 14991
subst 14990 14852 2258 14893 14992
subst 14871 14983 14932 14988 14993
subst 14871 14932 14873 14982 14994
subst 14871 14873 14874 14931 14995
subst 14870 113 17 14587 14996
subst 14868 980 127 14577 14997
mp 14865 14866 14998
intro 14999
mp 14863 1686 15000
intro 15001
gen 15002
mp 116 1686 15003
intro 15004
dne 15005
mp 14857 1686 15006
intro 15007
gen 15008
mp 131 1686 15009
intro 15010
dne 15011
intro 15012
intro 15013
gen 15014
gen 15015
gen 15016
gen 15017
mp 145 14851 15018
intro 15019
= 6928 17
spec 10957 8 1686
+ 225 18
= 15023 1
= 15023 13
= 1 4560
subst 15026 4693 112 1686 4700
subst 8341 112 4693 15027 11794
+ 1 14518
+ 4560 5
= 1 15030
= 15030 1
+ 4886 5
= 15033 1
+ 5 6481
spec 32 127 6777
+ 17 980
= 15037 25
spec 1847 1 1848
refl 6929
law 15040
subst 15038 128 6481 15039 15041
+ 4886 1
+ 17 1739
= 15043 15044
spec 6434 127 6435
spec 15045 1 15046
subst 15034 6929 15035 15042 15047
subst 15034 15035 15029 15036 15048
= 15030 13
spec 1847 5 1848
refl 7236
law 15052
subst 15050 4693 14518 15051 15053
subst 15032 14527 15029 15049 15054
subst 15031 7236 15029 15055 15053
+ 127 13
+ 225 3861
= 15058 1
+ 5 4560
= 15060 8
refl 14924
law 15062
subst 15061 4693 14518 15051 15063
all 14899
spec 34 127 1686
spec 15065 1 15066
spec 6919 5 15067
subst 15059 14924 15029 15064 15068
= 15023 1739
refl 6928
law 15071
subst 15070 8 13 6719 15072
subst 15024 15057 15029 15069 15073
subst 15024 15029 7236 15056 15074
subst 15025 4693 112 15028 15075
subst 15024 113 17 14587 15076
mp 15021 15022 15077
intro 15078
mp 10959 1686 15079
intro 15080
gen 15081
mp 116 1686 15082
intro 15083
dne 15084
mp 5981 1686 15085
intro 15086
gen 15087
mp 116 1686 15088
intro 15089
dne 15090
intro 15091
intro 15092
gen 15093
gen 15094
gen 15095
mp 126 15020 15096
intro 15097
= 9126 1
spec 106 0 1686
= 1784 1
subst 15101 5 1 1686 9130
mp 15099 15100 15102
intro 15103
intro 15104
gen 15105
gen 15106
mp 111 15098 15107
intro 15108
= 9151 193
spec 100 51 1686
= 1 6
subst 15112 193 341 9170 14316
subst 9155 341 193 15113 9153
mp 15110 15111 15114
intro 15115
gen 15116
mp 103 15109 15117
intro 15118
spec 95 1 1686
spec 3 1 1686
mp 3 15120 15121
intro 15122
gen 15123
mp 98 15119 15124
intro 15125
= 9156 1
spec 90 0 1686
mp 15127 15128 9160
intro 15129
gen 15130
mp 93 15126 15131
intro 15132
* 69 193
* 5 193
* 17 15135
= 15134 15136
imp 84 15137
all 15138
* 59 0
* 1 0
* 5 15141
= 15140 15142
ind 84
* 69 0
= 15145 1
* 5 0
* 17 0
= 15148 70
= 1 15147
mul0 1
law 15151
refl 15141
law 15153
subst 15150 15141 0 15152 15154
refl 15147
law 15156
subst 15149 0 15141 15155 15157
= 1 15148
mul0 5
law 15160
subst 15159 15147 0 15161 15157
subst 1760 15147 15142 15158 15162
mul0 59
law 15164
subst 15146 0 15142 15163 15165
mp 15143 15144 15166
* 873 6
= 15168 1
+ 82 69
* 873 5
+ 15171 873
= 15172 1
+ 83 69
+ 9827 873
= 15175 1
+ 59 5
* 17 15177
+ 69 17
* 112 15179
= 15180 817
* 17 6
= 1 15182
mulS 5 1
law 15184
refl 15135
law 15186
subst 15183 15135 15177 15185 15187
refl 15178
law 15189
subst 15181 15177 15135 15188 15190
= 1 15180
+ 69 1
* 112 15193
+ 9827 817
= 15194 15195
spec 7372 59 7373
spec 15196 5 15197
subst 15192 15178 15174 15198 15190
subst 15176 15178 15136 15191 15199
= 15172 8908
refl 15170
law 15202
subst 15201 82 83 1686 15203
subst 15173 15174 15136 15200 15204
mulS 69 1
law 15206
subst 15169 15170 15136 15205 15207
intro 15208
gen 15209
mp 15139 15167 15210
gen 15211
gen 15212
mp 87 15133 15213
intro 15214
* 3837 5
= 15216 1
* 1 18
* 5 3837
= 15219 1
+ 8511 64
+ 7144 7168
= 15222 1
+ 70 64
+ 148 7168
+ 148 1
= 15225 15226
spec 66 1 1686
spec 65 5 15228
refl 15224
law 15230
subst 15227 64 59 15229 15231
+ 1 7168
= 15222 15233
spec 65 17 15228
refl 15221
law 15236
subst 15234 8511 70 15235 15237
subst 15223 15224 77 15232 15238
* 5 113
+ 7144 59
= 15240 15241
spec 73 17 6582
spec 15242 5 15243
subst 15220 15221 77 15239 15244
* 3837 1
* 1 3837
= 15246 15247
spec 66 18 1686
spec 15248 1 15249
subst 15217 15218 77 15245 15250
gen 15251
gen 15252
gen 15253
mp 81 15215 15254
intro 15255
* 17 14340
* 17 193
+ 69 15258
= 15257 15259
imp 72 15260
all 15261
* 5 9156
+ 59 15147
= 15263 15264
ind 72
* 17 9126
= 15267 1
= 69 1
+ 59 0
+ 69 0
= 15271 15193
refl 15270
law 15273
subst 15272 0 15147 15162 15274
= 1 15271
add0 59
law 15277
subst 15276 15270 59 15278 15274
subst 15269 15270 15264 15275 15279
= 15267 70
refl 15263
law 15282
subst 15281 9156 1 9160 15283
subst 15268 59 15264 15280 15284
mp 15265 15266 15285
* 112 14354
= 15287 1
* 17 9
* 112 395
= 15290 1
+ 68 17
* 112 18
+ 15293 112
= 15294 1
+ 71 17
+ 873 148
+ 15297 112
= 15298 1
+ 70 17
+ 69 15300
+ 148 112
+ 873 15302
+ 873 1
= 15303 15304
* 112 6
= 1 15306
mulS 17 1
law 15308
refl 15258
law 15310
subst 15307 15258 15300 15309 15311
refl 15301
law 15313
subst 15305 15300 15258 15312 15314
+ 15297 1
+ 873 15226
= 15316 15317
+ 7139 5
+ 15319 1
+ 7139 8
= 15320 15321
all 15322
spec 23 69 1686
spec 15323 70 15324
spec 15318 17 15325
subst 15299 15301 15259 15315 15326
= 15294 1777
refl 15292
law 15329
subst 15328 68 71 1686 15330
subst 15295 15296 15259 15327 15331
mulS 17 8
law 15333
subst 15291 15292 15259 15332 15334
= 15287 817
addS 5 1
law 15337
refl 15257
law 15339
subst 15336 14340 9 15338 15340
subst 15288 15289 15259 15335 15341
intro 15342
gen 15343
mp 15262 15286 15344
gen 15345
gen 15346
mp 75 15256 15347
intro 15348
= 15135 12876
imp 65 15350
all 15351
= 15141 48
ind 65
= 15147 1
* 0 5
= 1 15356
spec 49 1 1686
refl 48
law 15359
subst 15357 48 0 15358 15360
subst 15355 0 48 15361 15152
mp 15353 15354 15362
= 15182 1
= 15179 1
+ 64 5
* 6 17
= 1 15367
spec 62 1 1686
spec 61 5 15369
refl 12876
law 15371
subst 15368 12876 15366 15370 15372
= 15179 42
refl 15177
law 15375
subst 15374 59 64 1686 15376
subst 15365 15366 12876 15373 15377
subst 15364 15177 12876 15378 15185
intro 15379
gen 15380
mp 15352 15363 15381
gen 15382
mp 67 15349 15383
intro 15384
* 6 193
+ 15135 193
= 15386 15387
imp 61 15388
all 15389
+ 15141 0
= 13016 15391
ind 61
= 13020 1
+ 15147 0
= 1 15395
add0 15141
law 15397
refl 15391
law 15399
subst 15396 15391 15141 15398 15400
subst 1760 15141 15391 15401 15155
subst 15394 0 15391 15402 13024
mp 15392 15393 15403
* 168 6
= 15405 1
+ 9378 168
= 15407 1
+ 60 6
+ 69 5
+ 15410 168
= 15411 1
+ 60 5
s 15413
+ 15410 17
s 15415
= 15416 1
+ 15177 1
s 15418
+ 15179 5
s 15420
= 15421 1
+ 15177 193
+ 15179 6
= 15424 14342
refl 15423
law 15426
subst 15425 15177 15135 15188 15427
= 1 15424
addS 15177 1
law 15430
subst 15429 15423 15419 15431 15427
subst 15422 15423 15387 15428 15432
= 15416 193
+ 15410 1
+ 15193 5
= 15435 15436
+ 963 1
+ 15304 5
= 15438 15439
all 15440
spec 29 59 1686
spec 15441 1 15442
spec 15437 5 15443
refl 15414
law 15445
subst 15434 15413 15418 15444 15446
subst 15417 15419 15387 15433 15447
addS 60 5
law 15449
subst 15412 15414 15387 15448 15450
= 15407 14346
subst 15452 58 60 1686 13145
subst 15408 15409 15387 15451 15453
mulS 6 1
law 15455
subst 15406 13143 15387 15454 15456
intro 15457
gen 15458
mp 15390 15404 15459
gen 15460
mp 63 15385 15461
intro 15462
* 51 193
= 15464 193
imp 56 15465
all 15466
* 51 0
= 15468 0
ind 56
mul0 51
law 15471
mp 15469 15470 15472
* 51 6
= 15474 1
+ 55 51
+ 342 51
= 15477 1
+ 55 0
s 15479
+ 342 0
s 15481
= 15482 1
s 55
= 343 193
refl 15484
law 15486
subst 15485 55 1 1686 15487
= 15482 193
add0 55
law 15490
refl 15480
law 15492
subst 15489 15479 55 15491 15493
subst 15483 15484 193 15488 15494
addS 55 0
law 15496
subst 15478 15480 193 15495 15497
mulS 51 1
law 15499
subst 15475 15476 193 15498 15500
intro 15501
gen 15502
mp 15467 15473 15503
mp 57 15463 15504
intro 15505
= 6528 1
+ 15141 1
+ 15147 5
= 15509 1
= 15509 13
refl 15508
law 15512
subst 15511 15141 0 15152 15513
subst 15510 2 1 15121 15514
mulS 1 0
law 15516
subst 15507 15508 1 15515 15517
gen 15518
mp 54 15506 15519
intro 15520
* 0 193
= 15522 0
imp 49 15523
all 15524
* 0 0
= 15526 0
ind 49
mul0 0
law 15529
mp 15527 15528 15530
* 0 6
= 15532 1
+ 48 0
+ 15356 0
= 15535 1
add0 48
law 15537
subst 15536 48 0 1686 15538
mulS 0 1
law 15540
subst 15533 15534 0 15539 15541
intro 15542
gen 15543
mp 15525 15531 15544
mp 50 15521 15545
intro 15546
= 113 25
imp 15548 11352
= 128 8
= 127 5
imp 15550 15551
all 15552
spec 40 17 1686
spec 15553 5 15554
spec 15549 1 15555
= 135 1
= 14400 1
spec 14 5 9152
subst 15558 13 8 15559 1686
subst 15557 42 8 15560 14436
mp 36 15556 15561
intro 15562
gen 15563
gen 15564
gen 15565
mp 47 15547 15566
intro 15567
+ 17 193
= 15569 14340
imp 15570 37
imp 38 15571
all 15572
= 9126 9156
imp 15574 104
ind 38
subst 15101 9156 1 9160 1686
subst 5528 9126 1 15577 14359
intro 15578
mp 15575 15576 15579
= 14396 9
inj 25 8
law 15582
+ 112 6
= 15584 1
subst 15585 14340 9 15338 1686
= 1 15584
addS 17 1
law 15588
refl 15569
law 15590
subst 15587 15569 14396 15589 15591
subst 14398 15569 9 15586 15592
mp 15581 15583 15593
mp 36 1686 15594
intro 15595
intro 15596
gen 15597
mp 15573 15580 15598
gen 15599
gen 15600
mp 41 15568 15601
intro 15602
+ 112 18
= 15604 1
+ 3837 5
= 15606 1
+ 3861 1
+ 17 112
+ 15609 1
= 15610 7214
spec 6434 17 6435
spec 15611 1 15612
= 15606 13
spec 1778 5 1779
refl 19
law 15616
subst 15614 18 3861 15615 15617
subst 15607 15608 31 15613 15618
= 1 15606
+ 3837 1
= 15621 7213
spec 7238 5 7239
spec 15622 1 15623
subst 15620 19 20 15624 15617
subst 15605 19 31 15619 15625
gen 15626
gen 15627
gen 15628
mp 35 15603 15629
intro 15630
+ 17 13
+ 135 17
= 1 15633
spec 7238 1 7239
spec 6433 5 15635
refl 26
law 15637
subst 15634 26 15632 15636 15638
= 15604 113
refl 20
law 15641
subst 15640 8 13 6719 15642
subst 15605 15632 26 15639 15643
subst 15607 20 26 15644 15624
gen 15645
gen 15646
gen 15647
mp 30 15631 15648
intro 15649
+ 18 193
+ 17 14340
= 15651 15652
imp 21 15653
all 15654
+ 8 0
+ 5 9156
= 15656 15657
ind 21
+ 18 0
= 15660 1
= 18 25
= 1 9126
refl 9156
law 15664
subst 15663 9156 1 9160 15665
subst 15662 1 9156 15666 11865
add0 8
law 15668
subst 15661 8 15657 15667 15669
mp 15658 15659 15670
+ 3837 6
= 15672 1
s 19
s 15606
= 15675 1
s 20
s 15604
= 15678 1
+ 17 9
+ 112 395
= 15681 113
= 1 14354
subst 15683 14340 9 15338 14370
refl 15680
law 15685
subst 15682 9 14340 15684 15686
= 1 15681
addS 17 8
law 15689
subst 15688 15680 15677 15690 15686
subst 15679 15680 15652 15687 15691
= 15675 193
refl 15674
law 15694
subst 15693 19 20 1686 15695
subst 15676 15677 15652 15692 15696
addS 18 1
law 15698
subst 15673 15674 15652 15697 15699
intro 15700
gen 15701
mp 15655 15671 15702
gen 15703
gen 15704
mp 24 15650 15705
intro 15706
= 14340 9098
imp 14 15708
all 15709
= 9156 2
ind 14
+ 0 5
= 1 15713
refl 2
law 15715
subst 15714 2 1 15121 15716
subst 15099 1 2 15717 9160
mp 15711 15712 15718
= 395 1
s 13
= 1 9101
spec 11 1 1686
spec 10 5 15723
subst 15722 9098 15721 15724 9172
= 395 193
refl 9
law 15727
subst 15726 8 13 1686 15728
subst 15720 15721 9098 15725 15729
subst 14355 9 9098 15730 15338
intro 15731
gen 15732
mp 15710 15719 15733
gen 15734
mp 16 15707 15735
intro 15736
+ 6 193
s 14340
= 15738 15739
imp 10 15740
all 15741
+ 193 0
= 15743 9157
ind 10
+ 6 0
= 15746 1
subst 14293 1 9156 15666 14316
add0 193
law 15749
subst 15747 193 9157 15748 15750
mp 15744 15745 15751
+ 168 6
= 15753 1
s 7
s 9104
= 15756 1
s 9
s 395
= 15759 193
refl 15758
law 15761
subst 15760 9 14340 15684 15762
= 15756 193
refl 15755
law 15765
subst 15764 7 9 1686 15766
subst 15757 15758 15739 15763 15767
addS 6 1
law 15769
subst 15754 15755 15739 15768 15770
intro 15771
gen 15772
mp 15742 15752 15773
gen 15774
mp 12 15737 15775
intro 15776
+ 0 193
= 15778 193
imp 3 15779
all 15780
+ 0 0
= 15782 0
ind 3
add0 0
law 15785
mp 15783 15784 15786
+ 0 6
= 15788 1
s 2
s 15713
= 15791 193
refl 15790
law 15793
subst 15792 2 1 1686 15794
addS 0 1
law 15796
subst 15789 15790 193 15795 15797
intro 15798
gen 15799
mp 15781 15787 15800
mp 4 15777 15801"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 3
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (n3 + n4)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((n0 = 0) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = (n0 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) + n1))))))))) → ((((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n2 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4))))))))) → (n1 = (n3 + n4)))))))))))) :=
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
