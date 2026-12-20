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
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
s 1
+ 22 2
* 22 4
s 24
= 23 25
imp 26 8
all 27
imp 28 8
* 2 25
+ 30 1
= 12 31
imp 32 8
all 33
imp 34 8
imp 35 8
imp 29 36
imp 37 8
v n3
s 39
s 40
+ 41 2
v n9
+ 43 22
= 42 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n4
* 40 51
s 52
= 50 53
imp 54 8
all 55
imp 56 8
v n5
* 2 53
+ 59 12
= 58 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 57 65
imp 66 8
s 4
+ 68 2
* 41 51
s 70
= 69 71
imp 72 8
all 73
imp 74 8
* 2 71
+ 76 4
= 58 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 75 82
imp 83 8
+ 12 4
s 85
+ 86 2
s 41
* 88 51
s 89
= 87 90
imp 91 8
all 92
imp 93 8
* 2 90
+ 95 85
= 58 96
imp 97 8
all 98
imp 99 8
imp 100 8
imp 94 101
imp 102 8
imp 84 103
imp 67 104
imp 48 105
all 106
all 107
all 108
s 58
+ 110 2
v n6
+ 112 22
s 113
* 114 4
s 115
= 111 116
imp 117 8
all 118
imp 119 8
* 2 116
+ 121 58
= 12 122
imp 123 8
all 124
imp 125 8
imp 126 8
imp 120 127
imp 128 8
imp 129 8
imp 109 130
imp 131 8
imp 132 8
imp 38 133
imp 134 8
imp 135 8
imp 21 136
imp 137 8
imp 138 8
all 139
imp 140 8
imp 141 8
all 142
imp 143 8
= 42 43
imp 145 8
all 146
imp 147 8
imp 148 105
all 149
all 150
all 151
s 51
+ 153 2
s 112
* 155 4
s 156
= 154 157
imp 158 8
all 159
imp 160 8
* 2 157
+ 162 51
= 12 163
imp 164 8
all 165
imp 166 8
imp 167 8
imp 161 168
imp 169 8
imp 170 8
imp 152 171
imp 172 8
imp 173 8
imp 38 174
imp 175 8
imp 176 8
imp 21 177
imp 178 8
imp 179 8
all 180
imp 181 8
imp 182 8
all 183
imp 184 8
+ 43 1
= 42 186
imp 187 8
all 188
imp 189 8
imp 190 105
all 191
all 192
all 193
+ 40 2
+ 112 1
s 196
* 197 4
s 198
= 195 199
imp 200 8
all 201
imp 202 8
* 2 199
+ 204 39
= 12 205
imp 206 8
all 207
imp 208 8
imp 209 8
imp 203 210
imp 211 8
imp 212 8
imp 194 213
imp 214 8
imp 215 8
imp 38 216
imp 217 8
imp 218 8
imp 21 219
imp 220 8
imp 221 8
all 222
imp 223 8
imp 224 8
all 225
imp 226 8
+ 4 2
= 12 228
imp 227 229
imp 185 230
imp 144 231
all 232
all 233
all 234
all 235"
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
= 1309 1375
imp 1412 89
all 1413
imp 1414 89
+ 1380 225
= 17 1416
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
imp 1415 1421
imp 1422 89
imp 1423 89
imp 1372 1424
imp 1425 89
imp 1426 89
imp 373 1427
imp 1428 89
imp 1429 89
imp 356 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1435 89
all 1436
imp 1437 89
v n10
= 375 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 414
all 1444
all 1445
all 1446
* 516 5
s 1448
= 1309 1449
imp 1450 89
all 1451
imp 1452 89
* 1 1449
+ 1454 225
= 17 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1453 1460
imp 1461 89
imp 1462 89
imp 1447 1463
imp 1464 89
imp 1465 89
imp 373 1466
imp 1467 89
imp 1468 89
imp 356 1469
imp 1470 89
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
s 1439
= 375 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 414
all 1483
all 1484
all 1485
* 517 5
s 1487
= 224 1488
imp 1489 89
all 1490
imp 1491 89
* 1 1488
+ 1493 127
= 17 1494
imp 1495 89
all 1496
imp 1497 89
imp 1498 89
imp 1492 1499
imp 1500 89
imp 1501 89
imp 1486 1502
imp 1503 89
imp 1504 89
imp 373 1505
imp 1506 89
imp 1507 89
imp 356 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
s 1478
= 375 1517
imp 1518 89
all 1519
imp 1520 89
imp 1521 414
all 1522
all 1523
all 1524
s 517
* 1526 5
s 1527
= 419 1528
imp 1529 89
all 1530
imp 1531 89
* 1 1528
+ 1533 112
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1532 1539
imp 1540 89
imp 1541 89
imp 1525 1542
imp 1543 89
imp 1544 89
imp 373 1545
imp 1546 89
imp 1547 89
imp 356 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 1404
imp 1516 1557
imp 1477 1558
v n11
= 375 1560
imp 1561 89
all 1562
imp 1563 89
imp 1564 414
all 1565
all 1566
all 1567
+ 568 1
* 725 5
s 1570
= 1569 1571
imp 1572 89
all 1573
imp 1574 89
* 1 1571
+ 1576 567
= 17 1577
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
imp 1575 1582
imp 1583 89
imp 1584 89
imp 1568 1585
imp 1586 89
imp 1587 89
imp 373 1588
imp 1589 89
imp 1590 89
imp 356 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
s 1560
= 375 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 414
all 1605
all 1606
all 1607
* 1222 5
s 1609
= 224 1610
imp 1611 89
all 1612
imp 1613 89
* 1 1610
+ 1615 127
= 17 1616
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
imp 1614 1621
imp 1622 89
imp 1623 89
imp 1608 1624
imp 1625 89
imp 1626 89
imp 373 1627
imp 1628 89
imp 1629 89
imp 356 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
s 1600
= 375 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 414
all 1644
all 1645
all 1646
s 1222
* 1648 5
s 1649
= 419 1650
imp 1651 89
all 1652
imp 1653 89
* 1 1650
+ 1655 112
= 17 1656
imp 1657 89
all 1658
imp 1659 89
imp 1660 89
imp 1654 1661
imp 1662 89
imp 1663 89
imp 1647 1664
imp 1665 89
imp 1666 89
imp 373 1667
imp 1668 89
imp 1669 89
imp 356 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
= 1 135
imp 1678 1679
imp 1638 1680
imp 1599 1681
all 1682
v n12
= 375 1684
imp 1685 89
all 1686
imp 1687 89
imp 1688 414
all 1689
all 1690
all 1691
* 599 5
s 1693
= 1309 1694
imp 1695 89
all 1696
imp 1697 89
* 1 1694
+ 1699 225
= 17 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1698 1705
imp 1706 89
imp 1707 89
imp 1692 1708
imp 1709 89
imp 1710 89
imp 373 1711
imp 1712 89
imp 1713 89
imp 356 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
s 1684
= 375 1723
imp 1724 89
all 1725
imp 1726 89
imp 1727 414
all 1728
all 1729
all 1730
* 1364 5
s 1732
= 224 1733
imp 1734 89
all 1735
imp 1736 89
* 1 1733
+ 1738 127
= 17 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
imp 1746 89
imp 1731 1747
imp 1748 89
imp 1749 89
imp 373 1750
imp 1751 89
imp 1752 89
imp 356 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
s 1723
= 375 1762
imp 1763 89
all 1764
imp 1765 89
imp 1766 414
all 1767
all 1768
all 1769
s 1364
* 1771 5
s 1772
= 419 1773
imp 1774 89
all 1775
imp 1776 89
* 1 1773
+ 1778 112
= 17 1779
imp 1780 89
all 1781
imp 1782 89
imp 1783 89
imp 1777 1784
imp 1785 89
imp 1786 89
imp 1770 1787
imp 1788 89
imp 1789 89
imp 373 1790
imp 1791 89
imp 1792 89
imp 356 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 1404
imp 1761 1802
imp 1722 1803
all 1804
all 1805
hyp
spec 1410 112 1807
spec 1806 5 1808
spec 1683 1 1809
spec 1559 17 1810
mp 598 1811 1807
= 375 567
imp 1813 89
all 1814
imp 1815 89
imp 1816 414
all 1817
all 1818
all 1819
* 246 5
s 1821
= 224 1822
imp 1823 89
all 1824
imp 1825 89
* 1 1822
+ 1827 127
= 17 1828
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1826 1833
imp 1834 89
imp 1835 89
imp 1820 1836
imp 1837 89
imp 1838 89
imp 373 1839
imp 1840 89
imp 1841 89
imp 356 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
+ 112 51
+ 127 51
= 1852 1
+ 51 112
= 1 223
= 223 1
+ 1 127
= 128 1857
spec 15 112 1807
spec 1858 51 1859
= 1 1852
+ 112 0
s 1862
+ 127 0
s 1864
= 1865 193
add0 112
law 1867
refl 1863
law 1869
subst 1866 1862 112 1868 1870
addS 112 0
law 1872
subst 1853 1863 246 1871 1873
refl 1851
law 1875
subst 1861 1851 246 1874 1876
subst 1856 1851 1854 1860 1877
refl 246
law 1879
subst 1855 246 1854 1878 1880
subst 1853 1854 246 1881 1860
subst 1850 1851 246 1882 1807
mp 638 1812 1883
= 1569 1822
imp 1885 89
all 1886
imp 1887 89
+ 1827 567
= 17 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1888 1894
imp 1895 89
imp 1896 89
imp 1820 1897
imp 1898 89
imp 1899 89
imp 373 1900
imp 1901 89
imp 1902 89
imp 356 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
+ 112 357
+ 127 357
= 1913 1
+ 51 1854
= 1 526
= 526 1
+ 1854 51
+ 51 127
+ 1919 51
= 1920 1
+ 51 1851
+ 51 1852
= 1923 341
refl 1922
law 1925
subst 1924 1851 1854 1860 1926
+ 1919 1
+ 51 128
= 1928 1929
+ 51 5
+ 1931 1
+ 51 8
= 1932 1933
all 1934
spec 23 51 1807
spec 1935 112 1936
spec 1930 51 1937
subst 1921 1922 1915 1927 1938
s 1854
= 1 1920
+ 1854 0
s 1942
+ 1919 0
s 1944
= 1945 193
add0 1854
law 1947
refl 1943
law 1949
subst 1946 1942 1854 1948 1950
addS 1854 0
law 1952
subst 1921 1943 1940 1951 1953
refl 1918
law 1955
subst 1941 1918 1940 1954 1956
= 526 193
refl 374
law 1959
subst 1958 246 1854 1878 1960
subst 1917 1940 1918 1957 1961
subst 1917 1918 1915 1939 1962
subst 1916 374 1915 1963 1960
+ 51 51
+ 112 1965
+ 127 1965
= 1967 1
+ 127 341
= 1969 1929
+ 225 8
+ 225 1
+ 5 1972
= 1971 1973
all 1974
spec 34 112 1807
spec 1975 51 1976
spec 1970 51 1977
subst 1968 1922 1915 1927 1978
= 1913 128
= 1 1965
= 1965 1
+ 51 0
s 1983
= 1984 193
add0 51
law 1986
refl 1984
law 1988
subst 1985 1983 51 1987 1989
addS 51 0
law 1991
subst 1982 1984 357 1990 1992
refl 1965
law 1994
subst 1981 1965 357 1993 1995
refl 1912
law 1997
subst 1980 357 1965 1996 1998
subst 1914 1966 1915 1979 1999
subst 1914 1915 374 1964 2000
subst 1911 1912 374 2001 1807
mp 1438 1884 2002
intro 2003
intro 2004
intro 2005
gen 2006
gen 2007
gen 2008
gen 2009
intro 2010
+ 225 127
s 2012
+ 2013 1
= 2014 1375
imp 2015 89
all 2016
imp 2017 89
+ 1380 2012
= 17 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2018 2024
imp 2025 89
imp 2026 89
imp 1372 2027
imp 2028 89
imp 2029 89
imp 373 2030
imp 2031 89
imp 2032 89
imp 356 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
= 224 1528
imp 2042 89
all 2043
imp 2044 89
+ 1533 127
= 17 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
imp 2045 2051
imp 2052 89
imp 2053 89
imp 1525 2054
imp 2055 89
imp 2056 89
imp 373 2057
imp 2058 89
imp 2059 89
imp 356 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 1556 104
imp 2068 2069
= 224 1650
imp 2071 89
all 2072
imp 2073 89
+ 1655 127
= 17 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
imp 2082 89
imp 1647 2083
imp 2084 89
imp 2085 89
imp 373 2086
imp 2087 89
imp 2088 89
imp 356 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 1678 104
imp 2097 2098
all 2099
spec 724 374 1807
spec 2100 1 2101
spec 2070 18 2102
mp 1403 2103 1807
= 1569 1449
imp 2105 89
all 2106
imp 2107 89
+ 1454 567
= 17 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
imp 2108 2114
imp 2115 89
imp 2116 89
imp 1447 2117
imp 2118 89
imp 2119 89
imp 373 2120
imp 2121 89
imp 2122 89
imp 356 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
= 419 1488
imp 2132 89
all 2133
imp 2134 89
+ 1493 112
= 17 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 2143 89
imp 1486 2144
imp 2145 89
imp 2146 89
imp 373 2147
imp 2148 89
imp 2149 89
imp 356 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
+ 567 112
s 2159
+ 2160 1
= 2161 1528
imp 2162 89
all 2163
imp 2164 89
+ 1533 2159
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2165 2171
imp 2172 89
imp 2173 89
imp 1525 2174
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
imp 2158 2188
imp 2131 2189
= 224 1571
imp 2191 89
all 2192
imp 2193 89
+ 1576 127
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2194 2200
imp 2201 89
imp 2202 89
imp 1568 2203
imp 2204 89
imp 2205 89
imp 373 2206
imp 2207 89
imp 2208 89
imp 356 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
= 419 1610
imp 2218 89
all 2219
imp 2220 89
+ 1615 112
= 17 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
imp 1608 2230
imp 2231 89
imp 2232 89
imp 373 2233
imp 2234 89
imp 2235 89
imp 356 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
= 1276 1650
imp 2245 89
all 2246
imp 2247 89
+ 1655 1274
= 17 2249
imp 2250 89
all 2251
imp 2252 89
imp 2253 89
imp 2248 2254
imp 2255 89
imp 2256 89
imp 1647 2257
imp 2258 89
imp 2259 89
imp 373 2260
imp 2261 89
imp 2262 89
imp 356 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2244 2271
imp 2217 2272
all 2273
spec 1307 112 1807
spec 2274 17 2275
spec 2190 5 2276
mp 1336 2277 1807
mp 1363 2278 1807
mp 2041 2104 2279
intro 2280
intro 2281
intro 2282
gen 2283
gen 2284
gen 2285
gen 2286
mp 1411 2011 2287
intro 2288
= 419 570
imp 2290 89
all 2291
imp 2292 89
+ 575 112
= 17 2294
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2293 2299
imp 2300 89
imp 2301 89
imp 566 2302
imp 2303 89
imp 2304 89
imp 373 2305
imp 2306 89
imp 2307 89
imp 356 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
all 2314
imp 2315 89
= 1233 1375
imp 2317 89
all 2318
imp 2319 89
+ 1380 1231
= 17 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2320 2326
imp 2327 89
imp 2328 89
imp 1372 2329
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
imp 2343 89
imp 2316 2344
imp 2345 89
imp 2346 89
all 2347
= 419 1449
imp 2349 89
all 2350
imp 2351 89
+ 1454 112
= 17 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2352 2358
imp 2359 89
imp 2360 89
imp 1447 2361
imp 2362 89
imp 2363 89
imp 373 2364
imp 2365 89
imp 2366 89
imp 356 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
= 1233 1528
imp 2376 89
all 2377
imp 2378 89
+ 1533 1231
= 17 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
imp 2387 89
imp 1525 2388
imp 2389 89
imp 2390 89
imp 373 2391
imp 2392 89
imp 2393 89
imp 356 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2375 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 638 2408
spec 1272 17 1807
spec 2409 1 2410
mp 791 2411 1807
+ 112 225
s 2413
+ 2414 1
= 2415 1528
imp 2416 89
all 2417
imp 2418 89
+ 1533 2413
= 17 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
imp 2427 89
imp 1525 2428
imp 2429 89
imp 2430 89
imp 373 2431
imp 2432 89
imp 2433 89
imp 356 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
= 224 1449
imp 2443 89
all 2444
imp 2445 89
+ 1454 127
= 17 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 89
imp 2446 2452
imp 2453 89
imp 2454 89
imp 1447 2455
imp 2456 89
imp 2457 89
imp 373 2458
imp 2459 89
imp 2460 89
imp 356 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2375 104
imp 2469 2470
= 419 1571
imp 2472 89
all 2473
imp 2474 89
+ 1576 112
= 17 2476
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
imp 2475 2481
imp 2482 89
imp 2483 89
imp 1568 2484
imp 2485 89
imp 2486 89
imp 373 2487
imp 2488 89
imp 2489 89
imp 356 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 104
imp 2217 2499
all 2500
spec 724 112 1807
spec 2501 1 2502
spec 2471 17 2503
mp 2316 1807 1807
intro 2505
intro 2506
mp 2345 1807 2507
intro 2508
dne 2509
mp 2316 2504 2510
mp 1336 2511 1807
mp 2343 1807 1807
intro 2513
intro 2514
mp 2345 1807 2515
intro 2516
dne 2517
subst 2442 1 17 2512 2518
mp 2041 1807 2519
intro 2520
gen 2521
mp 2348 2412 2522
intro 2523
dne 2524
intro 2525
intro 2526
gen 2527
gen 2528
gen 2529
mp 1308 2289 2530
intro 2531
= 2415 1375
imp 2533 89
all 2534
imp 2535 89
+ 1380 2413
= 17 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2536 2542
imp 2543 89
imp 2544 89
imp 1372 2545
imp 2546 89
imp 2547 89
imp 373 2548
imp 2549 89
imp 2550 89
imp 356 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2316 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
+ 112 567
s 2566
+ 2567 1
= 2568 1528
imp 2569 89
all 2570
imp 2571 89
+ 1533 2566
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 2580 89
imp 1525 2581
imp 2582 89
imp 2583 89
imp 373 2584
imp 2585 89
imp 2586 89
imp 356 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2375 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
* 226 17
s 2602
= 7 2603
imp 2604 89
all 2605
imp 2606 89
* 1 2603
+ 2608 5
= 112 2609
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
imp 2607 2614
imp 2615 89
imp 2616 89
all 2617
= 225 285
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 283 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
all 2628
spec 513 5 1807
spec 2629 1 2630
spec 511 112 2631
+ 112 515
s 2633
+ 2634 1
= 2635 1650
imp 2636 89
all 2637
imp 2638 89
+ 1655 2633
= 17 2640
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
imp 2639 2645
imp 2646 89
imp 2647 89
imp 1647 2648
imp 2649 89
imp 2650 89
imp 373 2651
imp 2652 89
imp 2653 89
imp 356 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2498 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
spec 2666 1 1807
= 127 349
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 347 2674
imp 2675 89
= 127 366
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
imp 364 2681
imp 2682 89
= 515 314
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
imp 312 2688
imp 2689 89
= 515 387
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 385 2695
imp 2696 89
= 515 405
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 403 2702
imp 2703 89
imp 2697 2704
imp 2690 2705
imp 562 2706
all 2707
all 2708
all 2709
= 169 570
imp 2711 89
all 2712
imp 2713 89
+ 575 17
= 127 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
imp 2714 2720
imp 2721 89
imp 2722 89
imp 2710 2723
imp 2724 89
imp 2725 89
imp 2683 2726
imp 2727 89
imp 2728 89
imp 2676 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
spec 2373 17 1807
* 51 17
s 2736
= 341 2737
imp 2738 89
all 2739
imp 2740 89
* 1 2737
+ 2742 0
= 112 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2741 2748
imp 2749 89
* 357 17
s 2751
= 358 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 51
= 112 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
= 169 904
imp 2766 89
all 2767
imp 2768 89
* 1 904
+ 2770 17
= 567 2771
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
imp 2769 2776
imp 2777 89
* 374 225
s 2779
= 7 2780
imp 2781 89
all 2782
imp 2783 89
* 1 2780
+ 2785 5
= 567 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 89
imp 2784 2791
imp 2792 89
* 397 225
s 2794
= 396 2795
imp 2796 89
all 2797
imp 2798 89
* 1 2795
+ 2800 18
= 567 2801
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
imp 2799 2806
imp 2807 89
imp 2793 2808
imp 2778 2809
imp 659 2810
all 2811
all 2812
all 2813
imp 2814 2617
imp 2815 89
imp 2816 89
imp 2765 2817
imp 2818 89
imp 2819 89
imp 2750 2820
imp 2821 89
spec 2732 5 1807
mp 2750 1807 1807
mp 2765 1807 1807
+ 526 1
= 2826 599
imp 2827 89
all 2828
imp 2829 89
* 223 567
s 2831
= 419 2832
imp 2833 89
all 2834
imp 2835 89
* 1 2832
+ 2837 112
= 515 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2836 2843
imp 2844 89
* 526 567
s 2846
= 7 2847
imp 2848 89
all 2849
imp 2850 89
* 1 2847
+ 2852 5
= 515 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2851 2858
imp 2859 89
s 135
+ 2861 1
* 527 567
s 2863
= 2862 2864
imp 2865 89
all 2866
imp 2867 89
* 1 2864
+ 2869 135
= 515 2870
imp 2871 89
all 2872
imp 2873 89
imp 2874 89
imp 2868 2875
imp 2876 89
imp 2860 2877
imp 2845 2878
imp 2830 2879
+ 734 1
= 2881 1478
imp 2882 89
all 2883
imp 2884 89
* 226 515
s 2886
= 169 2887
imp 2888 89
all 2889
imp 2890 89
* 1 2887
+ 2892 17
= 655 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2891 2898
imp 2899 89
* 734 515
s 2901
= 7 2902
imp 2903 89
all 2904
imp 2905 89
* 1 2902
+ 2907 5
= 655 2908
imp 2909 89
all 2910
imp 2911 89
imp 2912 89
imp 2906 2913
imp 2914 89
* 1234 515
s 2916
= 396 2917
imp 2918 89
all 2919
imp 2920 89
* 1 2917
+ 2922 18
= 655 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2921 2928
imp 2929 89
imp 2915 2930
imp 2900 2931
imp 2885 2932
all 2933
* 246 655
s 2935
= 169 2936
imp 2937 89
all 2938
imp 2939 89
* 1 2936
+ 2941 17
= 558 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
imp 2940 2947
imp 2948 89
* 374 655
s 2950
= 7 2951
imp 2952 89
all 2953
imp 2954 89
* 1 2951
+ 2956 5
= 558 2957
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
imp 2955 2962
imp 2963 89
* 397 655
s 2965
= 396 2966
imp 2967 89
all 2968
imp 2969 89
* 1 2966
+ 2971 18
= 558 2972
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
imp 2970 2977
imp 2978 89
imp 2964 2979
imp 2949 2980
imp 1604 2981
all 2982
all 2983
spec 2984 17 1807
spec 2934 5 2985
spec 2880 1 2986
+ 655 1
= 2988 725
imp 2989 89
all 2990
imp 2991 89
= 2826 558
imp 2993 89
all 2994
imp 2995 89
+ 558 1
= 2997 5
imp 2998 89
all 2999
imp 3000 89
= 2826 5
imp 3002 89
all 3003
imp 3004 89
imp 3001 3005
imp 2996 3006
= 2881 17
imp 3008 89
all 3009
imp 3010 89
= 2881 5
imp 3012 89
all 3013
imp 3014 89
imp 108 3015
imp 3011 3016
all 3017
s 168
spec 125 3019 1807
spec 3018 515 3020
spec 3007 516 3021
mp 659 3022 1807
spec 102 515 1807
mp 2992 3023 3024
mp 729 2987 3025
mp 2778 3026 1807
mp 2793 3027 1807
intro 3028
intro 3029
intro 3030
gen 3031
gen 3032
gen 3033
mp 2814 1807 3034
mp 2616 3035 1807
intro 3036
mp 2816 2825 3037
intro 3038
mp 2819 2824 3039
intro 3040
mp 2822 2823 3041
intro 3042
mp 2734 2735 3043
intro 3044
mp 2375 1807 3045
= 169 1364
imp 3047 89
all 3048
imp 3049 89
imp 1031 292
imp 3050 3051
all 3052
all 3053
imp 3054 89
imp 2580 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
= 169 1517
imp 3063 89
all 3064
imp 3065 89
imp 3066 1127
all 3067
all 3068
imp 3069 89
imp 1663 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
+ 1 112
imp 1158 292
imp 1111 3080
all 3081
all 3082
imp 3083 89
imp 1107 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
all 3092
= 1439 1119
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 1117 3098
imp 3099 89
imp 3100 292
imp 1111 3101
all 3102
all 3103
imp 3104 89
imp 1107 3105
imp 3106 89
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
all 3113
all 3114
spec 1142 17 1807
spec 3115 5 3116
spec 3093 526 3117
spec 3078 3079 3118
+ 127 515
s 3120
+ 3121 1
= 3122 1650
imp 3123 89
all 3124
imp 3125 89
+ 1655 3120
= 17 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3126 3132
imp 3133 89
imp 3134 89
imp 1647 3135
imp 3136 89
imp 3137 89
imp 373 3138
imp 3139 89
imp 3140 89
imp 356 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
+ 225 655
s 3150
+ 3151 1
= 3152 1773
imp 3153 89
all 3154
imp 3155 89
+ 1778 3150
= 17 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3156 3162
imp 3163 89
imp 3164 89
imp 1770 3165
imp 3166 89
imp 3167 89
imp 373 3168
imp 3169 89
imp 3170 89
imp 356 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
= 112 349
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 347 3184
imp 3185 89
= 112 366
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 364 3191
imp 3192 89
= 567 314
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 312 3198
imp 3199 89
= 567 387
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 385 3205
imp 3206 89
= 567 405
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 403 3212
imp 3213 89
imp 3207 3214
imp 3200 3215
imp 1643 3216
all 3217
all 3218
all 3219
= 112 3127
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3126 3225
imp 3226 89
imp 3227 89
imp 3220 3228
imp 3229 89
imp 3230 89
imp 3193 3231
imp 3232 89
imp 3233 89
imp 3186 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
spec 3177 5 1807
spec 3237 1 1807
* 51 127
s 3242
= 341 3243
imp 3244 89
all 3245
imp 3246 89
* 1 3243
+ 3248 0
= 225 3249
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
imp 3247 3254
imp 3255 89
= 341 517
imp 3257 89
all 3258
imp 3259 89
= 341 1222
imp 3261 89
all 3262
imp 3263 89
* 51 225
s 3265
= 7 3266
imp 3267 89
all 3268
imp 3269 89
* 1 3266
+ 3271 5
= 567 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
imp 3270 3277
imp 3278 89
= 7 2737
imp 3280 89
all 3281
imp 3282 89
+ 2742 5
= 112 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
imp 3283 3289
imp 3290 89
imp 3279 3291
imp 3264 3292
spec 3053 0 1807
spec 3293 0 3294
spec 490 568 1807
mp 3260 3295 3296
mp 3256 3297 1807
mp 356 1807 3298
* 357 127
s 3300
= 358 3301
imp 3302 89
all 3303
imp 3304 89
* 1 3301
+ 3306 51
= 225 3307
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
imp 3305 3312
imp 3313 89
= 358 517
imp 3315 89
all 3316
imp 3317 89
= 358 1222
imp 3319 89
all 3320
imp 3321 89
* 357 225
s 3323
= 7 3324
imp 3325 89
all 3326
imp 3327 89
* 1 3324
+ 3329 5
= 567 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3328 3335
imp 3336 89
= 7 2752
imp 3338 89
all 3339
imp 3340 89
+ 2757 5
= 112 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3337 3349
imp 3322 3350
spec 3053 51 1807
spec 3351 51 3352
= 341 516
imp 3354 89
all 3355
imp 3356 89
= 358 6
imp 3358 89
all 3359
imp 3360 89
imp 808 3361
spec 175 51 1807
spec 3362 568 3363
spec 490 567 1807
mp 3357 3364 3365
mp 3318 3353 3366
mp 3314 3367 1807
mp 373 1807 3368
= 17 558
imp 3370 89
* 397 515
s 3372
= 396 3373
imp 3374 89
all 3375
imp 3376 89
* 1 3373
+ 3378 18
= 655 3379
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
imp 3377 3384
imp 3385 89
+ 397 1
= 3387 1517
imp 3388 89
all 3389
imp 3390 89
+ 527 1
= 3392 1639
imp 3393 89
all 3394
imp 3395 89
* 527 655
s 3397
= 7 3398
imp 3399 89
all 3400
imp 3401 89
* 1 3398
+ 3403 5
= 558 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3402 3409
imp 3410 89
* 527 225
s 3412
= 7 3413
imp 3414 89
all 3415
imp 3416 89
* 1 3413
+ 3418 5
= 567 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3417 3424
imp 3425 89
imp 3411 3426
imp 3396 3427
= 169 1762
imp 3429 89
all 3430
imp 3431 89
* 168 558
s 3433
= 7 3434
imp 3435 89
all 3436
imp 3437 89
* 1 3434
+ 3439 5
= 1439 3440
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
imp 3438 3445
imp 3446 89
imp 3447 1031
imp 3432 3448
all 3449
spec 3450 3019 1807
spec 3428 8 3451
= 3392 6
imp 3453 89
all 3454
imp 3455 89
imp 3005 3456
spec 175 3019 1807
spec 3457 599 3458
mp 1482 3459 1807
mp 3391 3452 3460
* 374 515
s 3462
= 7 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 5
= 655 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
* 246 515
s 3477
= 169 3478
imp 3479 89
all 3480
imp 3481 89
* 1 3478
+ 3483 17
= 655 3484
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
imp 3482 3489
imp 3490 89
= 2826 1600
imp 3492 89
all 3493
imp 3494 89
* 223 655
s 3496
= 419 3497
imp 3498 89
all 3499
imp 3500 89
* 1 3497
+ 3502 112
= 558 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3501 3508
imp 3509 89
* 526 655
s 3511
= 7 3512
imp 3513 89
all 3514
imp 3515 89
* 1 3512
+ 3517 5
= 558 3518
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
imp 3516 3523
imp 3524 89
= 2862 3398
imp 3526 89
all 3527
imp 3528 89
+ 3403 135
= 558 3530
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
imp 3529 3535
imp 3536 89
imp 3525 3537
imp 3510 3538
imp 3495 3539
= 2881 1723
imp 3541 89
all 3542
imp 3543 89
* 226 558
s 3545
= 169 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 17
= 1439 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
* 734 558
s 3560
= 7 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 5
= 1439 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
* 1234 558
s 3575
= 396 3576
imp 3577 89
all 3578
imp 3579 89
* 1 3576
+ 3581 18
= 1439 3582
imp 3583 89
all 3584
imp 3585 89
imp 3586 89
imp 3580 3587
imp 3588 89
imp 3574 3589
imp 3559 3590
imp 3544 3591
all 3592
v n13
s 3594
= 375 3595
imp 3596 89
all 3597
imp 3598 89
* 246 1439
s 3600
= 169 3601
imp 3602 89
all 3603
imp 3604 89
* 1 3601
+ 3606 17
= 1560 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3605 3612
imp 3613 89
* 374 1439
s 3615
= 7 3616
imp 3617 89
all 3618
imp 3619 89
* 1 3616
+ 3621 5
= 1560 3622
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3620 3627
imp 3628 89
* 397 1439
s 3630
= 396 3631
imp 3632 89
all 3633
imp 3634 89
* 1 3631
+ 3636 18
= 1560 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3635 3642
imp 3643 89
imp 3629 3644
imp 3614 3645
imp 3599 3646
all 3647
all 3648
spec 3649 17 1807
spec 3593 5 3650
spec 3540 1 3651
mp 1482 3652 1807
= 419 1517
imp 3654 89
all 3655
imp 3656 89
all 3450
s 3595
= 169 3659
imp 3660 89
all 3661
imp 3662 89
* 168 1439
s 3664
= 7 3665
imp 3666 89
all 3667
imp 3668 89
* 1 3665
+ 3670 5
= 1560 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3669 3676
imp 3677 89
imp 3678 1126
imp 3663 3679
all 3680
all 3681
= 224 1639
imp 3683 89
all 3684
imp 3685 89
* 223 225
s 3687
= 7 3688
imp 3689 89
all 3690
imp 3691 89
* 1 3688
+ 3693 5
= 567 3694
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
imp 3692 3699
imp 3700 89
= 7 3497
imp 3702 89
all 3703
imp 3704 89
+ 3502 5
= 558 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3705 3711
imp 3712 89
imp 3701 3713
imp 3686 3714
imp 3682 3715
v n14
s 3717
s 3718
= 169 3719
imp 3720 89
all 3721
imp 3722 89
* 168 1560
s 3724
= 7 3725
imp 3726 89
all 3727
imp 3728 89
* 1 3725
+ 3730 5
= 1684 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3729 3736
imp 3737 89
imp 3738 1158
imp 3723 3739
all 3740
all 3741
imp 1031 3447
imp 3432 3743
imp 3742 3744
all 3745
* 168 1684
s 3747
= 7 3748
imp 3749 89
all 3750
imp 3751 89
* 1 3748
+ 3753 5
= 3594 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3752 3759
imp 3760 89
imp 3761 3447
imp 1016 3762
all 3763
all 3764
imp 1126 3678
imp 1166 3766
imp 3765 3767
all 3768
all 3769
* 168 3594
s 3771
= 7 3772
imp 3773 89
all 3774
imp 3775 89
* 1 3772
+ 3777 5
= 3717 3778
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
imp 3776 3783
imp 3784 89
= 1560 1024
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 1022 3790
imp 3791 89
imp 3785 3792
imp 1016 3793
all 3794
all 3795
= 558 1072
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 1070 3801
imp 3802 89
imp 3803 3738
imp 1166 3804
imp 3796 3805
all 3806
all 3807
all 3808
* 168 3717
s 3810
= 7 3811
imp 3812 89
all 3813
imp 3814 89
v n15
* 1 3811
+ 3817 5
= 3816 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3815 3823
imp 3824 89
imp 3825 1031
imp 1016 3826
all 3827
all 3828
imp 1173 3761
imp 1166 3830
imp 3829 3831
all 3832
all 3833
all 3834
all 3835
v n16
= 3837 1151
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 1149 3842
imp 3843 89
imp 3844 1031
imp 1016 3845
all 3846
all 3847
= 3717 1024
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 1022 3853
imp 3854 89
imp 1173 3855
imp 1166 3856
imp 3848 3857
all 3858
all 3859
all 3860
all 3861
all 3862
spec 1182 515 1807
spec 3863 567 3864
spec 3836 127 3865
spec 3809 112 3866
spec 3770 1364 3867
spec 3746 17 3868
spec 3716 5 3869
mp 3658 3870 1807
= 419 374
imp 3872 89
all 3873
imp 3874 89
= 224 526
imp 3876 89
all 3877
imp 3878 89
= 224 5
imp 3880 89
all 3881
imp 3882 89
imp 3005 3883
imp 3879 3884
= 1309 17
imp 3886 89
all 3887
imp 3888 89
= 1309 5
imp 3890 89
all 3891
imp 3892 89
imp 108 3893
imp 3889 3894
all 3895
spec 125 168 1807
spec 3896 3019 3897
spec 3885 1364 3898
spec 102 168 1807
mp 3875 3899 3900
mp 1521 3901 1807
mp 3657 3871 3902
mp 321 3903 1807
mp 3491 3653 3904
= 2826 1639
imp 3906 89
all 3907
imp 3908 89
* 526 225
s 3910
= 7 3911
imp 3912 89
all 3913
imp 3914 89
* 1 3911
+ 3916 5
= 567 3917
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
imp 3915 3922
imp 3923 89
imp 3924 3525
imp 3909 3925
imp 3682 3926
spec 3746 168 3868
spec 3927 1 3928
mp 3658 3929 1807
mp 1521 3930 1807
mp 394 3931 1807
mp 3476 3905 3932
mp 3386 3461 3933
intro 3934
= 419 1439
imp 3936 89
all 3937
imp 3938 89
= 2826 6
imp 3940 89
all 3941
imp 3942 89
imp 3883 3943
spec 175 168 1807
spec 3944 558 3945
= 113 1439
imp 3947 89
all 3948
imp 3949 89
= 112 1
imp 3951 89
imp 3952 3883
imp 1064 3953
spec 210 17 1807
spec 3954 558 3955
= 419 1478
imp 3957 89
all 3958
imp 3959 89
= 224 6
imp 3961 89
all 3962
imp 3963 89
imp 3964 1064
spec 831 17 1807
spec 3965 558 3966
imp 3943 3883
spec 831 168 1807
spec 3968 599 3969
mp 1521 3970 1807
mp 3960 3967 3971
mp 3950 3956 3972
mp 3371 3973 1807
mp 3939 3946 3974
mp 1482 3935 3975
mp 412 1807 3976
intro 3977
+ 112 17
s 3979
+ 3980 1
s 6
s 3982
* 3983 225
s 3984
= 3981 3985
imp 3986 89
all 3987
imp 3988 89
* 1 3985
+ 3990 3979
= 567 3991
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
imp 3989 3996
imp 3997 89
= 1 112
refl 17
law 4000
subst 3999 17 558 1807 4001
+ 5 17
s 4003
+ 4004 1
s 1639
* 4006 225
s 4007
= 4005 4008
imp 4009 89
all 4010
imp 4011 89
* 1 4008
+ 4013 4003
= 567 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4012 4019
imp 4020 89
* 1478 127
s 4022
= 169 4023
imp 4024 89
all 4025
imp 4026 89
* 1 4023
+ 4028 17
= 225 4029
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
imp 4027 4034
imp 4035 89
= 1569 4023
imp 4037 89
all 4038
imp 4039 89
+ 4028 567
= 225 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4040 4046
imp 4047 89
+ 516 1
* 1600 225
s 4050
= 4049 4051
imp 4052 89
all 4053
imp 4054 89
* 1 4051
+ 4056 515
= 567 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4055 4062
imp 4063 89
= 7 4051
imp 4065 89
all 4066
imp 4067 89
+ 4056 5
= 567 4069
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
imp 4068 4074
imp 4075 89
= 567 1
imp 4076 4077
imp 4064 4078
* 1723 567
s 4080
= 169 4081
imp 4082 89
all 4083
imp 4084 89
* 1 4081
+ 4086 17
= 515 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4085 4092
imp 4093 89
= 7 4081
imp 4095 89
all 4096
imp 4097 89
+ 4086 5
= 515 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 89
imp 4098 4104
imp 4105 89
imp 4106 104
imp 4094 4107
all 4108
= 7 3478
imp 4110 89
all 4111
imp 4112 89
+ 3483 5
= 655 4114
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
imp 4113 4119
imp 4120 89
imp 4121 104
imp 3491 4122
all 4123
all 4124
= 558 314
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 312 4130
imp 4131 89
= 558 326
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
imp 325 4137
imp 4138 89
imp 4139 104
imp 4132 4140
all 4141
all 4142
all 4143
spec 339 127 1807
spec 4144 112 4145
spec 4125 558 4146
spec 4109 225 4147
spec 4079 5 4148
* 1478 515
s 4150
= 1569 4151
imp 4152 89
all 4153
imp 4154 89
* 1 4151
+ 4156 567
= 655 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4155 4162
imp 4163 89
+ 1478 1
= 4165 1517
imp 4166 89
all 4167
imp 4168 89
+ 1600 1
= 4170 1639
imp 4171 89
all 4172
imp 4173 89
* 1600 655
s 4175
= 7 4176
imp 4177 89
all 4178
imp 4179 89
* 1 4176
+ 4181 5
= 558 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4180 4187
imp 4188 89
imp 4189 4076
imp 4174 4190
spec 3450 558 1807
spec 4191 225 4192
= 4165 1478
imp 4194 89
all 4195
imp 4196 89
= 4170 1600
imp 4198 89
all 4199
imp 4200 89
= 4170 5
imp 4202 89
all 4203
imp 4204 89
imp 4205 4205
imp 4201 4206
+ 1723 1
= 4208 17
imp 4209 89
all 4210
imp 4211 89
= 4208 5
imp 4213 89
all 4214
imp 4215 89
imp 108 4216
imp 4212 4217
all 4218
spec 125 599 1807
spec 4219 599 4220
spec 4207 1364 4221
spec 92 599 1807
mp 4197 4222 4223
spec 102 599 1807
mp 4169 4224 4225
mp 4169 4193 4226
mp 4164 4227 1807
mp 4048 4149 4228
* 6 225
s 4230
= 419 4231
imp 4232 89
all 4233
imp 4234 89
* 1 4231
+ 4236 112
= 567 4237
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
imp 4235 4242
imp 4243 89
subst 4244 17 558 1807 1807
mp 4036 4229 4245
+ 515 5
s 4247
+ 4248 1
= 4249 4008
imp 4250 89
all 4251
imp 4252 89
+ 4013 4247
= 567 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4253 4259
imp 4260 89
* 1517 127
s 4262
= 7 4263
imp 4264 89
all 4265
imp 4266 89
* 1 4263
+ 4268 5
= 225 4269
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
imp 4267 4274
imp 4275 89
+ 599 1
= 4277 4263
imp 4278 89
all 4279
imp 4280 89
+ 4268 558
= 225 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4281 4287
imp 4288 89
* 1639 225
s 4290
= 4165 4291
imp 4292 89
all 4293
imp 4294 89
* 1 4291
+ 4296 1439
= 567 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4295 4302
imp 4303 89
= 7 4291
imp 4305 89
all 4306
imp 4307 89
+ 4296 5
= 567 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4308 4314
imp 4315 89
= 558 1
imp 4316 4317
imp 4304 4318
* 1762 567
s 4320
= 169 4321
imp 4322 89
all 4323
imp 4324 89
* 1 4321
+ 4326 17
= 515 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4325 4332
imp 4333 89
= 7 4321
imp 4335 89
all 4336
imp 4337 89
+ 4326 5
= 515 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4338 4344
imp 4345 89
imp 4346 104
imp 4334 4347
all 4348
spec 4125 599 4146
spec 4349 655 4350
spec 4319 1 4351
* 1517 515
s 4353
= 4277 4354
imp 4355 89
all 4356
imp 4357 89
* 1 4354
+ 4359 558
= 655 4360
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
imp 4358 4365
imp 4366 89
+ 1517 1
= 4368 1517
imp 4369 89
all 4370
imp 4371 89
+ 1639 1
= 4373 1639
imp 4374 89
all 4375
imp 4376 89
* 1639 655
s 4378
= 7 4379
imp 4380 89
all 4381
imp 4382 89
* 1 4379
+ 4384 5
= 558 4385
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
imp 4383 4390
imp 4391 89
imp 4392 4316
imp 4377 4393
spec 3450 599 1807
spec 4394 655 4395
spec 92 1364 1807
mp 4372 4396 4397
mp 4367 4398 1807
mp 4289 4352 4399
* 3982 225
s 4401
= 169 4402
imp 4403 89
all 4404
imp 4405 89
* 1 4402
+ 4407 17
= 567 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4406 4413
imp 4414 89
subst 4415 17 558 1807 1807
mp 4276 4400 4416
subst 4261 655 1 4417 1807
subst 4021 225 5 4246 4418
subst 3998 558 17 4002 4419
mp 412 1807 4420
intro 4421
mp 3371 3978 4422
intro 4423
dne 4424
intro 4425
intro 4426
intro 4427
gen 4428
gen 4429
gen 4430
mp 1525 1807 4431
mp 2580 4432 1807
intro 4433
mp 2583 3369 4434
intro 4435
mp 2586 3299 4436
intro 4437
mp 2589 3241 4438
intro 4439
mp 3239 3240 4440
intro 4441
intro 4442
mp 3054 1807 1807
intro 4444
intro 4445
mp 3056 1807 4446
intro 4447
dne 4448
mp 3054 4443 4449
intro 4450
mp 2580 1807 1807
intro 4452
intro 4453
mp 3056 1807 4454
intro 4455
dne 4456
mp 2580 4451 4457
intro 4458
mp 3057 4459 1807
mp 3179 1807 4460
intro 4461
gen 4462
mp 3059 1807 4463
intro 4464
dne 4465
mp 3149 1807 4466
intro 4467
gen 4468
mp 3062 3119 4469
intro 4470
dne 4471
mp 2595 3046 4472
intro 4473
mp 2598 2669 4474
intro 4475
mp 2668 1807 4476
intro 4477
gen 4478
mp 2618 2632 4479
intro 4480
dne 4481
intro 4482
mp 1206 1807 1807
intro 4484
intro 4485
mp 1208 1807 4486
intro 4487
dne 4488
mp 1206 4483 4489
intro 4490
mp 1191 1807 1807
intro 4492
intro 4493
mp 1208 1807 4494
intro 4495
dne 4496
mp 1191 4491 4497
intro 4498
mp 1209 1807 1807
intro 4500
intro 4501
mp 1211 1807 4502
intro 4503
dne 4504
mp 1209 4499 4505
intro 4506
mp 373 1807 1807
intro 4508
intro 4509
mp 1211 1807 4510
intro 4511
dne 4512
mp 373 4507 4513
intro 4514
mp 1212 1807 1807
intro 4516
intro 4517
mp 1214 1807 4518
intro 4519
dne 4520
mp 1212 4515 4521
intro 4522
mp 356 1807 1807
intro 4524
intro 4525
mp 1214 1807 4526
intro 4527
dne 4528
mp 356 4523 4529
intro 4530
mp 1215 4531 1807
mp 2601 1807 4532
intro 4533
gen 4534
mp 1217 1807 4535
intro 4536
dne 4537
mp 2565 1807 4538
intro 4539
gen 4540
mp 1220 1807 4541
intro 4542
dne 4543
intro 4544
gen 4545
gen 4546
mp 1273 2532 4547
intro 4548
imp 4121 89
all 4550
imp 1158 89
all 4552
imp 4553 89
= 1439 285
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
imp 283 4559
imp 4560 89
imp 4561 89
all 4562
imp 4563 89
all 4564
spec 513 567 1807
spec 4565 225 4566
spec 4554 5 4567
= 7 904
imp 4569 89
all 4570
imp 4571 89
+ 2770 5
= 567 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4572 4578
imp 4579 89
= 169 2832
imp 4581 89
all 4582
imp 4583 89
+ 2837 17
= 515 4585
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
imp 4584 4590
imp 4591 89
= 7 2832
imp 4593 89
all 4594
imp 4595 89
+ 2837 5
= 515 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4596 4602
imp 4603 89
imp 4604 104
imp 4592 4605
= 7 2887
imp 4607 89
all 4608
imp 4609 89
+ 2892 5
= 655 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
imp 4618 104
imp 2900 4619
all 4620
= 7 2936
imp 4622 89
all 4623
imp 4624 89
+ 2941 5
= 558 4626
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
imp 4625 4631
imp 4632 89
imp 4633 104
imp 2949 4634
all 4635
all 4636
= 1439 314
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 312 4642
imp 4643 89
= 1439 326
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 325 4649
imp 4650 89
imp 4651 104
imp 4644 4652
all 4653
all 4654
all 4655
spec 339 225 1807
spec 4656 127 4657
spec 4637 17 4658
spec 4621 1 4659
spec 4606 5 4660
= 419 127
imp 4662 89
all 4663
imp 4664 89
= 224 225
imp 4666 89
all 4667
imp 4668 89
imp 3713 4604
imp 4669 4670
imp 3447 1126
imp 1111 4672
all 4673
spec 4674 17 1807
spec 4671 1 4675
mp 4665 4676 1807
mp 4121 4677 1807
mp 4580 4661 4678
mp 2778 4679 1807
subst 3713 1 5 4680 1807
mp 3491 1807 4681
intro 4682
gen 4683
mp 4551 4568 4684
intro 4685
dne 4686
intro 4687
intro 4688
intro 4689
gen 4690
gen 4691
gen 4692
gen 4693
gen 4694
gen 4695
gen 4696
mp 1183 4549 4697
intro 4698
imp 888 847
imp 808 4700
all 4701
+ 225 17
+ 4703 1
= 4704 5
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4702 4709
imp 4710 89
imp 4711 89
imp 808 4712
imp 4713 89
imp 4714 89
all 4715
+ 2159 1
= 4717 5
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
imp 850 4722
imp 4723 89
imp 4724 89
imp 808 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
spec 860 113 1807
spec 4730 5 4731
= 169 515
imp 4733 89
all 4734
imp 4735 89
imp 4736 3080
all 4737
all 4738
imp 4739 89
imp 678 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 1126 1079
imp 1111 4749
all 4750
all 4751
imp 4752 89
all 4753
= 1972 5
imp 4755 89
all 4756
imp 4757 89
= 8 225
imp 4759 89
all 4760
imp 4761 89
imp 4762 847
imp 808 4763
all 4764
+ 567 1
= 4766 5
imp 4767 89
all 4768
imp 4769 89
imp 1158 1079
imp 4736 4771
all 4772
all 4773
imp 4774 89
all 4775
imp 4776 89
imp 4770 4777
imp 4765 4778
imp 808 4779
+ 515 1
= 4781 5
imp 4782 89
all 4783
imp 4784 89
imp 3447 1079
imp 1016 4786
all 4787
all 4788
imp 4789 89
all 4790
imp 4791 89
imp 4785 4792
imp 850 4793
imp 808 4794
all 4795
= 2988 5
imp 4797 89
all 4798
imp 4799 89
imp 3792 1079
imp 1016 4801
all 4802
all 4803
imp 4804 89
all 4805
imp 4806 89
imp 4800 4807
imp 850 4808
imp 808 4809
all 4810
all 4811
spec 1092 127 1807
spec 4812 112 4813
spec 4796 17 4814
spec 4780 1 4815
mp 808 4816 1807
mp 4702 4817 1807
= 1972 4703
imp 4819 89
all 4820
imp 4821 89
= 4766 2159
imp 4823 89
all 4824
imp 4825 89
imp 4721 4770
imp 4826 4827
= 4781 17
imp 4829 89
all 4830
imp 4831 89
imp 108 4785
imp 4832 4833
all 4834
+ 127 5
spec 125 127 1807
spec 4835 4836 4837
spec 4828 1 4838
= 4836 4836
spec 4820 5 1807
refl 4836
law 4842
mp 4840 4841 4843
intro 4844
mp 4822 4839 4845
mp 4708 4846 1807
mp 4758 4818 4847
= 169 655
imp 4849 89
all 4850
imp 4851 89
imp 3447 292
imp 4852 4853
all 4854
all 4855
imp 4856 89
imp 1321 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
* 226 112
s 4866
= 224 4867
imp 4868 89
all 4869
imp 4870 89
* 1 4867
+ 4872 127
= 5 4873
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 4871 4878
imp 4879 89
= 7 901
imp 4881 89
all 4882
imp 4883 89
* 1 901
+ 4885 5
= 127 4886
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
imp 4884 4891
imp 4892 89
= 112 4886
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
imp 4884 4898
imp 4899 89
imp 4893 4900
imp 4736 4901
all 4902
all 4903
imp 4904 89
imp 4880 4905
imp 4906 89
imp 4907 89
all 4908
imp 4762 936
imp 808 4910
all 4911
= 8 567
imp 4913 89
all 4914
imp 4915 89
imp 4916 1002
imp 808 4917
all 4918
* 568 127
s 4920
= 169 4921
imp 4922 89
all 4923
imp 4924 89
* 1 4921
+ 4926 17
= 5 4927
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 4925 4932
imp 4933 89
= 225 1024
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 1022 4939
imp 4940 89
imp 4941 1038
imp 4852 4942
all 4943
all 4944
imp 4945 89
imp 4934 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
imp 843 4951
imp 4919 4952
imp 998 4953
imp 843 892
imp 808 4955
all 4956
= 5 2771
imp 4958 89
all 4959
imp 4960 89
imp 4961 89
imp 2769 4962
imp 4963 89
= 567 1119
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
imp 1117 4969
imp 4970 89
= 112 1119
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 1117 4976
imp 4977 89
imp 4971 4978
imp 1016 4979
all 4980
all 4981
imp 4982 89
imp 4964 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 888 4988
imp 4957 4989
imp 884 4990
all 4991
spec 1054 1 1807
spec 1053 5 4993
spec 4992 112 4994
spec 4954 17 4995
mp 804 4996 1807
mp 4912 4997 1807
= 4717 17
imp 4999 89
all 5000
imp 5001 89
= 113 2159
imp 5003 89
all 5004
imp 5005 89
+ 515 127
= 128 5007
imp 5008 89
all 5009
imp 5010 89
+ 5007 1
= 5012 5
imp 5013 89
all 5014
imp 5015 89
imp 5016 1064
imp 5011 5017
= 1972 17
imp 5019 89
all 5020
imp 5021 89
imp 108 4758
imp 5022 5023
all 5024
spec 125 17 1807
spec 5025 4703 5026
spec 5018 5 5027
+ 17 225
= 5029 4703
spec 5004 225 1807
= 113 3079
spec 15 17 1807
spec 5032 225 5033
mp 5030 5031 5034
intro 5035
mp 5006 5028 5036
mp 5002 5037 1807
mp 117 4998 5038
= 169 558
imp 5040 89
all 5041
imp 5042 89
imp 3678 292
imp 5043 5044
all 5045
all 5046
imp 5047 89
imp 2116 5048
imp 5049 89
imp 5050 89
all 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
spec 5054 1 1807
imp 1158 4900
imp 4736 5058
all 5059
all 5060
imp 5061 89
imp 4880 5062
imp 5063 89
spec 4860 17 1807
mp 4880 1807 1807
= 419 655
imp 5067 89
all 5068
imp 5069 89
* 246 567
s 5071
= 7 5072
imp 5073 89
all 5074
imp 5075 89
* 1 5072
+ 5077 5
= 225 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5076 5083
imp 5084 89
= 127 5078
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5076 5090
imp 5091 89
imp 5085 5092
imp 5070 5093
= 225 1119
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 1117 5099
imp 5100 89
imp 4971 5101
imp 5043 5102
all 5103
spec 5104 5 1807
spec 5094 1 5105
mp 4736 5106 1807
* 246 558
s 5108
= 7 5109
imp 5110 89
all 5111
imp 5112 89
* 1 5109
+ 5114 5
= 1439 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5113 5120
imp 5121 89
imp 5122 5085
imp 5070 5123
imp 3678 4971
imp 5043 5125
all 5126
spec 5127 5 1807
spec 5124 1 5128
mp 4736 5129 1807
mp 1158 5130 1807
mp 4893 5107 5131
intro 5132
intro 5133
gen 5134
gen 5135
mp 5061 5066 5136
intro 5137
mp 5064 5065 5138
intro 5139
mp 4862 5057 5140
intro 5141
intro 5142
mp 4904 1807 1807
intro 5144
intro 5145
mp 4906 1807 5146
intro 5147
dne 5148
mp 4904 5143 5149
intro 5150
intro 5066
intro 5152
mp 4906 1807 5153
intro 5154
dne 5155
mp 4880 5151 5156
intro 5157
mp 4907 5158 1807
mp 5056 1807 5159
intro 5160
gen 5161
mp 4909 5039 5162
intro 5163
dne 5164
mp 4865 1807 5165
intro 5166
gen 5167
mp 4754 4848 5168
intro 5169
dne 5170
intro 5171
mp 4708 1807 1807
intro 5173
intro 5174
mp 4710 1807 5175
intro 5176
dne 5177
mp 4708 5172 5178
intro 5179
mp 4702 1807 1807
intro 5181
intro 5182
mp 4710 1807 5183
intro 5184
dne 5185
mp 4702 5180 5186
intro 5187
mp 4711 1807 1807
intro 5189
intro 5190
mp 4713 1807 5191
intro 5192
dne 5193
mp 4711 5188 5194
intro 5195
mp 808 1807 1807
intro 5197
intro 5198
mp 4713 1807 5199
intro 5200
dne 5201
mp 808 5196 5202
intro 5203
mp 4714 5204 1807
mp 4748 1807 5205
intro 5206
gen 5207
mp 4716 4732 5208
intro 5209
dne 5210
gen 5211
gen 5212
gen 5213
gen 5214
mp 1143 4699 5215
intro 5216
= 169 127
imp 5218 89
all 5219
imp 5220 89
imp 1126 4900
imp 5221 5222
all 5223
all 5224
imp 5225 89
all 5226
imp 5227 89
imp 843 5228
all 5229
= 25 17
imp 5231 89
all 5232
imp 5233 89
spec 5229 5 1807
spec 92 5 1807
mp 5234 5235 5236
intro 5237
= 169 223
imp 5239 89
all 5240
imp 5241 89
imp 5242 5222
all 5243
all 5244
imp 5245 89
all 5246
imp 5247 89
imp 943 5248
imp 5229 5249
all 5250
= 2 17
imp 5252 89
all 5253
imp 5254 89
= 169 0
imp 5256 89
all 5257
imp 5258 89
imp 5259 1080
all 5260
all 5261
imp 5262 89
all 5263
imp 5264 89
imp 5255 5265
ind 5229
= 567 4886
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 4884 5272
imp 5273 89
= 0 285
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 283 5279
imp 5280 89
imp 5274 5281
imp 5259 5282
all 5283
all 5284
spec 5263 0 1807
= 169 17
imp 5287 89
all 5288
imp 5289 89
spec 181 5 1807
= 419 0
imp 5292 89
all 5293
imp 5294 89
= 419 5
imp 5296 89
all 5297
imp 5298 89
imp 97 5299
imp 5295 5300
= 224 17
imp 5302 89
all 5303
imp 5304 89
imp 108 3883
imp 5305 5306
all 5307
spec 125 6 1807
spec 5308 0 5309
spec 5301 5 5310
mp 5259 5311 1807
spec 97 5 1807
mp 5255 5312 5313
mp 5290 5291 5314
intro 5315
dne 5316
intro 5317
intro 5318
gen 5319
gen 5320
mp 5285 5286 5321
intro 5322
intro 5323
mp 5266 5267 5324
mp 843 1807 1807
= 169 226
imp 5327 89
all 5328
imp 5329 89
imp 1158 1038
imp 5330 5331
all 5332
all 5333
imp 5334 89
all 5335
imp 5336 89
= 515 5078
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5076 5342
imp 5343 89
imp 5344 89
all 5345
imp 1126 89
all 5347
imp 5348 89
= 558 285
imp 5350 89
all 5351
imp 5352 89
imp 5353 89
imp 283 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
all 5359
spec 513 225 1807
spec 5360 127 5361
spec 5349 5 5362
= 169 568
imp 5364 89
all 5365
imp 5366 89
imp 3447 4978
imp 5367 5368
all 5369
all 5370
imp 5371 89
all 5372
imp 5373 89
= 169 3688
imp 5375 89
all 5376
imp 5377 89
+ 3693 17
= 5 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5378 5384
imp 5385 89
imp 5101 4978
imp 1111 5387
all 5388
all 5389
imp 5390 89
imp 5386 5391
imp 5392 89
imp 5393 89
all 5394
= 341 225
imp 5396 89
all 5397
imp 5398 89
= 59 567
imp 5400 89
all 5401
imp 5402 89
imp 4762 5403
imp 808 5404
all 5405
* 226 567
s 5407
= 169 5408
imp 5409 89
all 5410
imp 5411 89
* 1 5408
+ 5413 17
= 5 5414
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
imp 5412 5419
imp 5420 89
= 567 1151
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 1149 5426
imp 5427 89
= 112 1151
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 1149 5433
imp 5434 89
imp 5428 5435
imp 4736 5436
all 5437
all 5438
imp 5439 89
imp 5421 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 4762 5445
imp 5406 5446
imp 5399 5447
= 341 567
imp 5449 89
all 5450
imp 5451 89
= 59 515
imp 5453 89
all 5454
imp 5455 89
imp 843 5456
imp 808 5457
all 5458
= 5 3484
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 3482 5464
imp 5465 89
= 515 3440
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 3438 5471
imp 5472 89
= 112 3440
imp 5474 89
all 5475
imp 5476 89
imp 5477 89
imp 3438 5478
imp 5479 89
imp 5473 5480
imp 1016 5481
all 5482
all 5483
imp 5484 89
imp 5466 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 4916 5490
imp 5459 5491
imp 5452 5492
all 5493
= 655 1024
imp 5495 89
all 5496
imp 5497 89
imp 5498 89
imp 1022 5499
imp 5500 89
imp 5501 1038
imp 1016 5502
all 5503
all 5504
imp 5505 89
imp 1012 5506
imp 5507 89
imp 5508 89
all 5509
imp 5510 89
imp 843 5511
imp 1005 5512
imp 998 5513
all 5514
all 5515
spec 1054 5 1807
spec 5516 112 5517
spec 5494 17 5518
spec 5448 1 5519
mp 884 5520 1807
= 8 515
imp 5522 89
all 5523
imp 5524 89
imp 5525 5403
imp 808 5526
spec 5527 1 1807
mp 808 5528 1807
= 128 567
imp 5530 89
all 5531
imp 5532 89
= 25 225
imp 5534 89
all 5535
imp 5536 89
imp 4758 108
imp 5537 5538
spec 125 1 1807
spec 124 112 5540
spec 5539 225 5541
mp 888 5542 1807
mp 5533 5543 1807
mp 4916 5529 5544
intro 5545
intro 5546
gen 5547
mp 895 5521 5548
= 4781 127
imp 5550 89
all 5551
imp 5552 89
= 25 655
imp 5554 89
all 5555
imp 5556 89
imp 4800 108
imp 5557 5558
spec 124 567 5540
spec 5559 112 5560
* 223 515
s 5562
= 7 5563
imp 5564 89
all 5565
imp 5566 89
* 1 5563
+ 5568 5
= 655 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5567 5574
imp 5575 89
= 8 655
imp 5577 89
all 5578
imp 5579 89
imp 5576 5580
= 8 558
imp 5582 89
all 5583
imp 5584 89
imp 1158 5585
all 5586
= 8 1439
imp 5588 89
all 5589
imp 5590 89
imp 4561 5591
all 5592
all 5593
spec 1059 567 1807
spec 5594 225 5595
spec 5587 17 5596
spec 5581 1 5597
mp 5344 5598 1807
mp 5525 5561 5599
mp 5553 5600 1807
mp 888 5549 5601
= 169 516
imp 5603 89
all 5604
imp 5605 89
imp 3678 5435
imp 5606 5607
all 5608
all 5609
imp 5610 89
all 5611
imp 5612 89
spec 5611 1 1807
= 5 225
imp 5615 89
= 419 515
imp 5617 89
all 5618
imp 5619 89
= 567 4626
imp 5621 89
all 5622
imp 5623 89
imp 5624 89
imp 4625 5625
imp 5626 89
= 127 4626
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 4625 5632
imp 5633 89
imp 5627 5634
imp 5620 5635
= 225 3440
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 3438 5641
imp 5642 89
imp 5473 5643
imp 4852 5644
all 5645
spec 5646 5 1807
spec 5636 1 5647
mp 1111 5648 1807
= 7 3601
imp 5650 89
all 5651
imp 5652 89
+ 3606 5
= 1560 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5653 5659
imp 5660 89
imp 5661 5627
imp 5620 5662
imp 3738 5473
imp 4852 5664
all 5665
spec 5666 5 1807
spec 5663 1 5667
mp 1111 5668 1807
mp 3447 5669 1807
mp 5101 5649 5670
intro 5671
= 25 567
imp 5673 89
all 5674
imp 5675 89
= 17 1
imp 5677 89
imp 5678 5299
imp 121 5679
spec 210 5 1807
spec 5680 225 5681
= 419 6
imp 5683 89
all 5684
imp 5685 89
imp 5686 121
spec 831 5 1807
spec 5687 225 5688
mp 5367 5689 1807
mp 5676 5682 5690
mp 5616 5691 1807
mp 1111 5672 5692
mp 4978 1807 5693
intro 5694
* 6 655
s 5696
= 169 5697
imp 5698 89
all 5699
imp 5700 89
* 1 5697
+ 5702 17
= 127 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5701 5708
imp 5709 89
= 1 17
refl 5
law 5712
subst 5711 5 225 1807 5713
* 568 558
s 5715
= 7 5716
imp 5717 89
all 5718
imp 5719 89
* 1 5716
+ 5721 5
= 1439 5722
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 5720 5727
imp 5728 89
* 516 655
s 5730
= 7 5731
imp 5732 89
all 5733
imp 5734 89
* 1 5731
+ 5736 5
= 127 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
= 224 5716
imp 5745 89
all 5746
imp 5747 89
+ 5721 127
= 1439 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5748 5754
imp 5755 89
* 516 1439
s 5757
= 1309 5758
imp 5759 89
all 5760
imp 5761 89
* 1 5758
+ 5763 225
= 1560 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5762 5769
imp 5770 89
= 7 5758
imp 5772 89
all 5773
imp 5774 89
+ 5763 5
= 1560 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5775 5781
imp 5782 89
= 127 1
imp 5783 5784
imp 5771 5785
* 725 1560
s 5787
= 169 5788
imp 5789 89
all 5790
imp 5791 89
* 1 5788
+ 5793 17
= 1684 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5792 5799
imp 5800 89
= 7 5788
imp 5802 89
all 5803
imp 5804 89
+ 5793 5
= 1684 5806
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
imp 5805 5811
imp 5812 89
imp 5813 104
imp 5801 5814
all 5815
* 246 1684
s 5817
= 169 5818
imp 5819 89
all 5820
imp 5821 89
* 1 5818
+ 5823 17
= 3594 5824
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
imp 5822 5829
imp 5830 89
= 7 5818
imp 5832 89
all 5833
imp 5834 89
+ 5823 5
= 3594 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5842 89
imp 5843 104
imp 5831 5844
all 5845
all 5846
= 3717 314
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 312 5852
imp 5853 89
= 3717 326
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 325 5859
imp 5860 89
imp 5861 104
imp 5854 5862
all 5863
all 5864
all 5865
spec 339 558 1807
spec 5866 655 5867
spec 5847 225 5868
spec 5816 112 5869
spec 5786 1 5870
mp 5756 5871 1807
mp 5729 5872 1807
subst 5744 112 1 5873 1807
intro 5874
* 6 1439
s 5876
= 169 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 17
= 1560 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
= 1 567
refl 225
law 5892
subst 5891 225 5 5714 5893
subst 5890 5 225 5894 1807
mp 5729 5875 5895
subst 5710 225 5 5714 5896
mp 4978 1807 5897
intro 5898
mp 5616 5695 5899
intro 5900
dne 5901
intro 5902
intro 5903
gen 5904
gen 5905
mp 5371 5614 5906
intro 5907
intro 5908
mp 5390 1807 1807
intro 5910
intro 5911
mp 5392 1807 5912
intro 5913
dne 5914
mp 5390 5909 5915
intro 5916
mp 5386 1807 1807
intro 5918
intro 5919
mp 5392 1807 5920
intro 5921
dne 5922
mp 5386 5917 5923
intro 5924
mp 5393 5925 1807
mp 5613 1807 5926
intro 5927
gen 5928
mp 5395 5602 5929
intro 5930
dne 5931
mp 5374 1807 5932
intro 5933
gen 5934
mp 5346 5363 5935
intro 5936
dne 5937
mp 5337 1807 5938
intro 5939
gen 5940
mp 5227 5326 5941
intro 5942
dne 5943
intro 5944
= 25 168
imp 5946 89
all 5947
imp 5948 89
imp 186 108
imp 5949 5950
spec 124 193 5540
spec 5951 17 5952
spec 102 1 1807
mp 102 5953 5954
mp 943 5955 1807
mp 843 5945 5956
intro 5957
intro 5958
gen 5959
mp 5251 5325 5960
mp 5230 5238 5961
intro 5962
intro 5963
intro 5964
gen 5965
gen 5966
gen 5967
gen 5968
mp 1093 5217 5969
intro 5970
mp 289 1807 1807
intro 5972
intro 5973
mp 291 1807 5974
intro 5975
dne 5976
+ 5 284
= 5978 127
spec 5535 284 1807
* 5 308
+ 17 5981
= 5982 1
= 1 225
refl 127
law 5985
subst 5984 127 285 1807 5986
= 25 42
spec 15 5 1807
spec 5988 284 5989
subst 5983 285 127 5987 5990
mp 5979 5980 5991
intro 5992
mp 5537 1807 5993
intro 5994
gen 5995
mp 288 5977 5996
intro 5997
dne 5998
intro 5999
gen 6000
gen 6001
gen 6002
gen 6003
mp 1060 5971 6004
intro 6005
= 7 127
imp 6007 89
all 6008
imp 6009 89
* 4231 1
* 3688 17
s 6012
= 6011 6013
imp 6014 89
all 6015
imp 6016 89
imp 6010 6017
all 6018
imp 6019 89
all 6020
imp 204 892
imp 808 6022
all 6023
* 6 567
s 6025
* 6026 1
* 5072 17
s 6028
= 6027 6029
imp 6030 89
all 6031
imp 6032 89
imp 943 6033
all 6034
imp 6035 89
all 6036
imp 6037 89
imp 6024 6038
imp 884 6039
spec 960 17 1807
spec 6040 5 6041
mp 998 6042 1807
mp 1005 6043 1807
= 419 3688
imp 6045 89
all 6046
imp 6047 89
+ 3693 112
= 5 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6048 6054
imp 6055 89
imp 1126 4978
imp 1111 6057
all 6058
all 6059
imp 6060 89
imp 6056 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
* 308 5
s 6067
* 307 225
+ 6069 17
* 6068 6070
+ 225 6071
= 6072 314
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 312 6077
imp 6078 89
* 5408 112
s 6080
* 5407 515
+ 6082 127
* 6081 6083
+ 515 6084
= 6085 1024
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 1022 6090
imp 6091 89
imp 1031 6092
imp 1016 6093
all 6094
all 6095
imp 6096 89
imp 6079 6097
imp 6098 89
s 293
* 278 127
+ 6101 5
* 6100 6102
+ 127 6103
spec 6064 6104 1807
= 25 307
imp 6106 89
all 6107
imp 6108 89
imp 121 5686
spec 175 5 1807
spec 6110 278 6111
= 128 307
imp 6113 89
all 6114
imp 6115 89
= 25 127
imp 6117 89
all 6118
imp 6119 89
= 113 225
imp 6121 89
all 6122
imp 6123 89
imp 4758 121
imp 6124 6125
= 128 17
imp 6127 89
all 6128
imp 6129 89
imp 108 1064
imp 6130 6131
all 6132
spec 125 5 1807
spec 6133 112 6134
spec 6126 278 6135
mp 6120 6136 1807
+ 3242 1
= 6138 307
imp 6139 89
all 6140
imp 6141 89
= 128 3242
imp 6143 89
all 6144
imp 6145 89
= 1972 3265
imp 6147 89
all 6148
imp 6149 89
+ 3265 1
= 6151 5
imp 6152 89
all 6153
imp 6154 89
imp 6155 4758
imp 6150 6156
= 4766 17
imp 6158 89
all 6159
imp 6160 89
imp 108 4770
imp 6161 6162
all 6163
* 51 112
spec 125 112 1807
spec 6164 6165 6166
spec 6157 278 6167
= 112 6165
imp 5784 4758
spec 110 112 1807
spec 6170 6165 6171
= 1 3242
spec 56 112 1807
refl 6165
law 6175
subst 6173 6165 112 6174 6176
mp 6169 6172 6177
mp 6146 6168 6178
= 128 127
imp 6180 89
all 6181
imp 6182 89
= 341 246
imp 6184 89
all 6185
imp 6186 89
= 341 223
imp 6188 89
all 6189
imp 6190 89
= 6151 231
imp 6192 89
all 6193
imp 6194 89
imp 4758 6195
imp 6191 6196
= 341 226
imp 6198 89
all 6199
imp 6200 89
+ 2736 1
= 6202 664
imp 6203 89
all 6204
imp 6205 89
imp 108 6206
imp 6201 6207
all 6208
= 6202 148
imp 6210 89
all 6211
imp 6212 89
imp 108 6213
imp 998 6214
all 6215
all 6216
spec 157 51 1807
spec 6217 168 6218
spec 6209 112 6219
spec 6197 112 6220
spec 490 17 1807
mp 6187 6221 6222
spec 92 112 1807
mp 6183 6223 6224
mp 6142 6179 6225
mp 6116 6137 6226
mp 6109 6112 6227
mp 312 1807 6228
* 1 6102
+ 6230 127
* 6231 279
+ 6232 5
= 6104 6233
spec 6074 6231 1807
s 975
* 6236 6070
+ 225 6237
* 1 6070
+ 6239 225
* 6240 308
+ 6241 17
= 6238 6242
* 3688 1
s 6244
* 3687 567
+ 6246 5
* 6245 6247
+ 567 6248
* 1 6247
+ 6250 567
* 6251 3688
+ 6252 5
= 6249 6253
all 6254
* 5408 1
s 6256
* 5407 17
+ 6258 5
* 6257 6259
+ 17 6260
* 1 6259
+ 6262 17
* 6263 5408
+ 6264 5
= 6261 6265
all 6266
all 6267
spec 973 278 1807
spec 6268 127 6269
spec 6255 5 6270
spec 6243 1 6271
mp 6234 6235 6272
intro 6273
mp 6076 6229 6274
intro 6275
mp 6079 1807 6276
* 1018 1
= 6278 6084
imp 6279 89
all 6280
imp 6281 89
* 3478 1
= 6283 5
imp 6284 89
all 6285
imp 6286 89
+ 655 5
= 6288 3484
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
imp 3482 6293
imp 6294 89
imp 6287 6295
imp 3491 6296
+ 6246 112
* 6013 6298
= 169 3497
imp 6300 89
all 6301
imp 6302 89
+ 3502 17
= 558 6304
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 6303 6309
imp 6310 89
* 3497 1
= 6312 5
imp 6313 89
all 6314
imp 6315 89
+ 558 5
= 6317 6304
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
imp 6303 6322
imp 6323 89
imp 6316 6324
imp 6311 6325
all 6326
= 169 5109
imp 6328 89
all 6329
imp 6330 89
+ 5114 17
= 1439 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6331 6337
imp 6338 89
* 5109 1
= 6340 5
imp 6341 89
all 6342
imp 6343 89
+ 1439 5
= 6345 6332
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
imp 6331 6350
imp 6351 89
imp 6344 6352
imp 6339 6353
all 6354
all 6355
= 1560 314
imp 6357 89
all 6358
imp 6359 89
imp 6360 89
imp 312 6361
imp 6362 89
+ 1560 5
= 6364 314
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 312 6369
imp 6370 89
imp 979 6371
imp 6363 6372
all 6373
all 6374
all 6375
spec 993 567 1807
spec 6376 225 6377
spec 6356 5 6378
spec 6327 1 6379
spec 6297 6299 6380
mp 1031 6381 1807
= 6278 6081
imp 6383 89
all 6384
imp 6385 89
* 568 515
s 6387
* 6388 127
s 6389
= 6283 6390
imp 6391 89
all 6392
imp 6393 89
* 6390 5
= 6283 6395
imp 6396 89
all 6397
imp 6398 89
imp 6394 6399
= 6312 17
imp 6401 89
all 6402
imp 6403 89
= 6312 69
imp 6405 89
all 6406
imp 6407 89
imp 6404 6408
all 6409
spec 828 4231 1807
spec 6410 6013 6411
spec 6400 6298 6412
= 7 567
imp 6414 89
all 6415
imp 6416 89
* 6 515
s 6418
* 6419 1
= 6420 6390
imp 6421 89
all 6422
imp 6423 89
imp 6417 6424
spec 6425 5 1807
mp 1016 6426 1807
mp 6386 6413 6427
mp 6282 6382 6428
intro 6429
intro 6430
gen 6431
gen 6432
mp 6096 6277 6433
intro 6434
mp 6099 6105 6435
intro 6436
mp 6066 1807 6437
intro 6438
gen 6439
mp 6021 6044 6440
intro 6441
dne 6442
intro 6443
intro 6444
intro 6445
gen 6446
gen 6447
gen 6448
gen 6449
mp 1055 6006 6450
intro 6451
mp 312 1807 1807
intro 6453
intro 6454
mp 320 1807 6455
intro 6456
dne 6457
mp 312 1807 6458
mp 318 1807 1807
intro 6460
intro 6461
mp 320 1807 6462
intro 6463
dne 6464
+ 567 17
= 6466 6049
imp 6467 89
all 6468
imp 6469 89
= 6244 17
imp 6471 89
all 6472
+ 515 112
+ 5413 127
= 6474 6475
imp 6476 89
all 6477
imp 6478 89
* 8 3688
+ 6480 112
= 6466 6481
spec 6477 8 1807
* 18 5408
+ 6484 127
= 3079 6485
* 5 3688
+ 6487 112
= 1 515
refl 567
law 6490
subst 6489 567 6488 1807 6491
* 17 5408
+ 6493 127
+ 6494 1
= 6495 6485
* 5408 5
= 1 6497
refl 6244
law 6499
subst 6498 6244 17 1807 6500
subst 3999 17 6244 6501 4001
+ 6494 6497
= 6503 1
* 127 225
* 1 6505
* 1 225
* 5 6505
* 5 225
+ 6509 112
+ 6508 6510
+ 5 6511
+ 6507 6512
+ 6506 6513
+ 1 6514
= 1 6485
= 6485 1
+ 6508 6509
+ 5 6518
+ 6507 6519
+ 6506 6520
+ 1 6521
+ 6522 112
* 225 567
* 5 6524
* 5 567
* 17 6524
* 17 567
+ 6527 6528
+ 17 6529
+ 6526 6530
+ 6525 6531
+ 5 6532
+ 6533 127
= 6534 1
+ 6521 112
+ 1 6536
+ 6532 127
+ 5 6538
= 6539 8
= 6538 1
+ 6520 112
+ 6506 6542
+ 6531 127
+ 6525 6544
+ 6525 1
= 6545 6546
= 6544 1
+ 6519 112
+ 6507 6549
+ 6530 127
+ 6526 6551
+ 6526 1
= 6552 6553
= 6551 1
+ 6518 112
+ 5 6556
+ 6529 127
+ 17 6558
= 6559 25
+ 6529 1
+ 6528 1
+ 6527 6562
= 6561 6563
* 567 515
* 112 6565
+ 6566 5
+ 6567 1
+ 6566 8
= 6568 6569
all 6570
spec 23 6508 1807
spec 6571 6509 6572
spec 6564 112 6573
refl 6557
law 6575
subst 6560 6556 6511 6574 6576
+ 6530 1
+ 17 6561
= 6578 6579
+ 112 8
= 159 6581
all 6582
spec 23 5 1807
spec 6583 6518 6584
spec 6580 112 6585
subst 6555 6557 6512 6577 6586
refl 6550
law 6588
subst 6554 6549 6512 6587 6589
+ 6531 1
+ 6526 6578
= 6591 6592
* 17 515
+ 6594 5
+ 6595 1
+ 6594 8
= 6596 6597
all 6598
spec 23 6507 1807
spec 6599 6519 6600
spec 6593 112 6601
subst 6548 6550 6513 6590 6602
refl 6543
law 6604
subst 6547 6542 6513 6603 6605
+ 6532 1
+ 6525 6591
= 6607 6608
* 17 6565
+ 6610 5
+ 6611 1
+ 6610 8
= 6612 6613
all 6614
spec 23 6506 1807
spec 6615 6520 6616
spec 6609 112 6617
subst 6541 6543 6514 6606 6618
refl 6537
law 6620
subst 6540 6536 6514 6619 6621
+ 6533 1
+ 5 6607
= 6623 6624
spec 23 1 1807
spec 22 6521 6626
spec 6625 112 6627
subst 6535 6537 6515 6622 6628
= 6485 1857
= 6484 1
+ 6505 225
+ 51 6632
* 13 6633
+ 6524 567
+ 51 6635
* 4003 6636
= 6637 1
+ 6506 6507
+ 1 6639
+ 6640 6519
+ 6525 6526
+ 5 6642
+ 6643 6530
= 6644 1
+ 6639 6519
+ 1 6646
+ 6642 6530
+ 5 6648
= 6649 8
+ 6642 1
+ 6525 6553
= 6651 6652
spec 6615 6507 6616
spec 6653 6519 6654
refl 6647
law 6656
subst 6650 6646 6521 6655 6657
+ 6643 1
+ 5 6651
= 6659 6660
spec 22 6639 6626
spec 6661 6519 6662
subst 6645 6647 6522 6658 6663
* 1 6633
* 5 6633
+ 6665 6666
* 5 6636
* 17 6636
+ 6668 6669
= 6670 1
+ 6640 6666
+ 6643 6669
= 6673 6659
= 6669 1
* 5 51
* 5 6632
+ 6676 6677
* 17 51
* 17 6635
+ 6679 6680
= 6681 1
+ 5 6677
+ 17 6680
= 6684 25
+ 6524 1
* 17 6686
+ 6527 70
= 6687 6688
* 112 8
+ 148 817
= 6690 6691
all 6692
spec 74 5 1807
spec 6693 6505 6694
spec 6689 225 6695
refl 6683
law 6697
subst 6685 6677 6518 6696 6698
+ 1 6680
= 6681 6700
spec 53 5 1807
refl 6678
law 6703
subst 6701 6676 5 6702 6704
subst 6682 6683 6519 6699 6705
* 17 341
+ 6679 70
= 6707 6708
spec 6693 51 6694
spec 6709 6632 6710
subst 6675 6678 6519 6706 6711
refl 6672
law 6713
subst 6674 6666 6519 6712 6714
+ 1 6669
= 6670 6716
= 6668 1
* 1 6632
+ 52 6719
* 5 6635
+ 6676 6721
= 6722 1
+ 1 6719
+ 5 6721
= 6725 8
* 5 6686
+ 6525 59
= 6727 6728
spec 74 1 1807
spec 73 6505 6730
spec 6729 225 6731
refl 6724
law 6733
subst 6726 6719 6639 6732 6734
+ 1 6721
= 6722 6736
spec 53 1 1807
refl 6720
law 6739
subst 6737 52 1 6738 6740
subst 6723 6724 6640 6735 6741
* 5 341
+ 6676 59
= 6743 6744
spec 73 51 6730
spec 6745 6632 6746
subst 6718 6720 6640 6742 6747
refl 6667
law 6749
subst 6717 6665 6640 6748 6750
subst 6671 6672 6641 6715 6751
* 4003 1
+ 59 70
= 6753 6754
spec 80 1 1807
spec 79 5 6756
spec 6755 6633 6757
subst 6638 6667 6641 6752 6758
subst 6638 6641 6522 6664 6759
* 13 3688
* 4003 5408
= 6762 6753
= 5408 1
+ 6632 51
+ 6635 51
= 6766 1
+ 51 225
+ 6505 6768
+ 6524 341
+ 51 6686
= 6770 6771
+ 6565 8
+ 6565 1
+ 5 6774
= 6773 6775
all 6776
spec 34 6505 1807
spec 6777 51 6778
spec 6772 225 6779
+ 225 51
+ 6505 6781
+ 567 51
+ 6524 6783
= 6784 6686
+ 1 567
= 4766 6786
spec 15 225 1807
spec 6787 51 6788
refl 6782
law 6790
subst 6785 6781 6768 6789 6791
+ 6635 1
+ 6524 4766
= 6793 6794
+ 6565 5
+ 6796 1
= 6797 6773
all 6798
spec 23 6505 1807
spec 6799 225 6800
spec 6795 51 6801
subst 6767 6782 6769 6792 6802
subst 6767 6769 6633 6780 6803
s 6632
= 1 6766
+ 6632 0
s 6807
+ 6635 0
s 6809
= 6810 193
add0 6632
law 6812
refl 6808
law 6814
subst 6811 6807 6632 6813 6815
addS 6632 0
law 6817
subst 6767 6808 6805 6816 6818
refl 6765
law 6820
subst 6806 6765 6805 6819 6821
= 5408 193
= 5407 1
* 1919 225
* 6768 567
= 6826 1
+ 225 6505
spec 6787 6505 6788
+ 3265 6505
* 51 567
+ 6831 6524
+ 1 6524
= 6832 6833
spec 56 225 1807
refl 6830
law 6836
subst 6834 3265 225 6835 6837
* 6768 1
* 225 1
+ 55 6840
= 6839 6841
* 1931 1
+ 55 59
= 6843 6844
all 6845
spec 80 51 1807
spec 6846 127 6847
spec 6842 225 6848
subst 6827 6830 6828 6838 6849
subst 6827 6828 6632 6829 6850
* 1 567
= 5407 6852
= 226 1
+ 1 225
= 1972 6855
spec 15 127 1807
spec 6856 51 6857
= 1 6781
= 6781 1
+ 225 0
s 6861
= 6862 193
add0 127
law 6864
refl 1865
law 6866
subst 6863 1864 127 6865 6867
addS 127 0
law 6869
subst 6860 1865 223 6868 6870
refl 1852
law 6872
subst 6859 1852 223 6871 6873
subst 6854 1852 1919 6858 6874
refl 3687
law 6876
subst 6853 223 1919 6875 6877
subst 6824 6825 6632 6851 6878
refl 3688
law 6880
subst 6823 3687 6632 6879 6881
subst 6764 6805 6765 6822 6882
subst 6764 6765 6633 6804 6883
refl 6761
law 6885
subst 6763 3688 6633 6884 6886
= 6484 5413
spec 5988 1 5989
refl 6480
law 6890
subst 6888 8 13 6889 6891
subst 6631 6761 6634 6887 6892
subst 6631 6634 6522 6760 6893
refl 6481
law 6895
subst 6630 6480 6522 6894 6896
subst 6517 6523 6515 6629 6897
subst 6516 6481 6515 6898 6896
+ 6512 6640
+ 6528 127
+ 6527 6901
+ 17 6902
+ 6903 6643
= 6904 1
+ 6507 6511
+ 6506 6906
+ 1 6907
+ 5 6908
+ 6526 6902
+ 6525 6910
+ 5 6911
+ 17 6912
= 6913 1
+ 5 6907
+ 1 6915
+ 17 6911
+ 5 6917
= 6918 8
= 6917 1
+ 5 6906
+ 6506 6921
+ 17 6910
+ 6525 6923
= 6924 6546
+ 17 6553
+ 6526 25
= 6926 6927
+ 5 113
= 6581 6929
all 6930
spec 34 5 1807
spec 6931 6507 6932
spec 6928 6511 6933
refl 6922
law 6935
subst 6925 6921 6513 6934 6936
+ 17 6546
+ 6525 25
= 6938 6939
spec 6931 6506 6932
spec 6940 6906 6941
subst 6920 6922 6514 6937 6942
refl 6916
law 6944
subst 6919 6915 6514 6943 6945
spec 6931 1 6932
spec 32 6907 6947
subst 6914 6916 6515 6946 6948
+ 6511 6640
+ 5 6950
+ 6902 6643
+ 17 6952
= 6953 25
= 6952 1
+ 6507 6510
+ 6506 6956
+ 1 6957
+ 6508 6958
+ 6526 6901
+ 6525 6960
+ 5 6961
+ 6527 6962
= 6963 1
+ 6508 6957
+ 1 6965
+ 6527 6961
+ 5 6967
= 6968 8
= 6967 1
+ 6508 6956
+ 6506 6971
+ 6527 6960
+ 6525 6973
= 6974 6546
+ 6527 6553
+ 6527 1
+ 6526 6977
= 6976 6978
+ 6566 1
+ 5 6980
= 6569 6981
all 6982
spec 34 6508 1807
spec 6983 6507 6984
spec 6979 6510 6985
refl 6972
law 6987
subst 6975 6971 6906 6986 6988
+ 6527 6546
+ 6525 6977
= 6990 6991
spec 6983 6506 6984
spec 6992 6956 6993
subst 6970 6972 6907 6989 6994
refl 6966
law 6996
subst 6969 6965 6907 6995 6997
+ 6527 8
+ 5 6977
= 6999 7000
spec 6983 1 6984
spec 7001 6957 7002
subst 6964 6966 6908 6998 7003
+ 6510 6640
+ 6508 7005
+ 6901 6643
+ 6527 7007
= 7008 6977
= 7007 1
+ 6507 112
+ 6506 7011
+ 1 7012
+ 6509 7013
+ 6526 127
+ 6525 7015
+ 5 7016
+ 6528 7017
= 7018 1
+ 6509 7012
+ 1 7020
+ 6528 7016
+ 5 7022
= 7023 8
= 7022 1
+ 6509 7011
+ 6506 7026
+ 6528 7015
+ 6525 7028
= 7029 6546
+ 6528 6553
+ 6526 6562
= 7031 7032
* 112 515
+ 7034 8
+ 7034 1
+ 5 7036
= 7035 7037
all 7038
spec 34 6509 1807
spec 7039 6507 7040
spec 7033 112 7041
refl 7027
law 7043
subst 7030 7026 6956 7042 7044
+ 6528 6546
+ 6525 6562
= 7046 7047
spec 7039 6506 7040
spec 7048 7011 7049
subst 7025 7027 6957 7045 7050
refl 7021
law 7052
subst 7024 7020 6957 7051 7053
+ 6528 8
+ 5 6562
= 7055 7056
spec 7039 1 7040
spec 7057 7012 7058
subst 7019 7021 6958 7054 7059
+ 112 6640
+ 6509 7061
+ 127 6643
+ 6528 7063
= 7064 6562
= 7063 1
+ 112 6639
+ 1 7067
+ 127 6642
+ 5 7069
= 7070 8
= 7069 1
+ 112 6507
+ 6506 7073
+ 127 6526
+ 6525 7075
= 7076 6546
spec 1858 6507 1859
refl 7074
law 7079
subst 7077 7073 7011 7078 7080
+ 127 6546
+ 6525 128
= 7082 7083
spec 1975 6506 1976
spec 7084 6507 7085
subst 7072 7074 7012 7081 7086
refl 7068
law 7088
subst 7071 7067 7012 7087 7089
+ 127 8
+ 5 128
= 7091 7092
spec 1975 1 1976
spec 7093 6639 7094
subst 7066 7068 7013 7090 7095
refl 7062
law 7097
subst 7065 7061 7013 7096 7098
+ 6901 1
+ 6528 128
= 7100 7101
+ 7034 5
+ 7103 1
= 7104 7035
all 7105
spec 23 6509 1807
spec 7106 112 7107
spec 7102 6640 7108
subst 7010 7062 7014 7099 7109
subst 7010 7014 6958 7060 7110
refl 7006
law 7112
subst 7009 7005 6958 7111 7113
+ 6902 1
+ 6527 7100
= 7115 7116
spec 6571 6510 6572
spec 7117 6640 7118
subst 6955 7006 6959 7114 7119
subst 6955 6959 6908 7004 7120
refl 6951
law 7122
subst 6954 6950 6908 7121 7123
+ 6903 1
+ 17 7115
= 7125 7126
spec 6583 6511 6584
spec 7127 6640 7128
subst 6905 6951 6909 7124 7129
subst 6905 6909 6515 6949 7130
+ 6512 6244
+ 6903 6497
= 7133 7125
= 6497 1
* 6633 1
* 6636 5
= 7137 1
* 6632 1
+ 55 7139
* 6635 5
+ 342 7141
= 7142 1
+ 1 7139
+ 5 7141
= 7145 8
= 7141 1
* 6505 1
+ 7148 6840
* 6524 5
* 567 5
+ 7150 7151
= 7152 1
+ 6506 6840
+ 6525 7151
= 7155 6546
* 567 1
= 7157 6852
spec 66 225 1807
spec 7158 1 7159
refl 7154
law 7161
subst 7156 6840 6507 7160 7162
+ 1 7151
= 7152 7164
= 7150 1
* 127 6507
* 225 6526
= 7168 1
* 1 127
* 7170 225
* 6509 1
* 5 6840
= 7172 7173
spec 86 1 1807
spec 85 127 7175
spec 7174 225 7176
* 127 1
* 7178 225
* 225 5
* 7180 567
= 7181 6852
= 6840 6507
spec 66 127 1807
spec 7183 1 7184
refl 7179
law 7186
subst 7182 7178 7170 7185 7187
= 1 7181
* 7180 1
* 225 59
= 7190 7191
* 7151 1
* 567 59
= 7193 7194
all 7195
spec 86 127 1807
spec 7196 1 7197
spec 7192 225 7198
subst 7189 7179 7167 7199 7187
subst 7169 7179 7171 7188 7200
subst 7169 7171 6506 7177 7201
* 127 6840
* 225 7151
= 7204 6840
refl 7203
law 7206
subst 7205 6840 6507 7160 7207
* 6524 1
* 225 7157
= 7209 7210
spec 7196 225 7197
spec 7211 1 7212
subst 7166 7203 7167 7208 7213
subst 7166 7167 6506 7202 7214
refl 7149
law 7216
subst 7165 7148 6506 7215 7217
subst 7153 7154 6639 7163 7218
* 6635 1
+ 7209 7157
= 7220 7221
* 6796 1
* 6565 1
+ 7224 59
= 7223 7225
all 7226
spec 80 6505 1807
spec 7227 225 7228
spec 7222 1 7229
subst 7147 7149 6639 7219 7230
refl 7144
law 7232
subst 7146 7139 6639 7231 7233
+ 1 7141
= 7142 7235
spec 56 1 1807
refl 7140
law 7238
subst 7236 55 1 7237 7239
subst 7143 7144 6640 7234 7240
* 6636 1
+ 55 7220
= 7242 7243
spec 6846 6632 6847
spec 7244 1 7245
subst 7138 7140 6640 7241 7246
= 6497 64
subst 7248 3688 6633 6884 6500
subst 7135 7136 6640 7247 7249
refl 7132
law 7251
subst 7134 6244 6640 7250 7252
+ 1 6497
= 6503 7254
= 6494 1
= 6494 1857
= 6493 1
= 6493 70
refl 6487
law 7260
subst 7259 3688 6633 6884 7261
subst 7258 6666 6519 6712 7262
refl 6488
law 7264
subst 7257 6487 6519 7263 7265
subst 7256 6549 6512 6587 7266
+ 6488 6244
refl 7268
law 7269
subst 7255 6488 6512 7267 7270
subst 6504 7132 6900 7253 7271
subst 6504 6900 6515 7131 7272
subst 6504 6515 6481 6899 7273
subst 6496 6244 17 6502 7274
subst 6486 6488 567 6492 7275
mp 6482 6483 7276
intro 7277
mp 6479 1807 7278
intro 7279
gen 7280
mp 6473 1807 7281
intro 7282
dne 7283
mp 6470 1807 7284
intro 7285
gen 7286
mp 317 6465 7287
intro 7288
dne 7289
mp 984 6459 7290
intro 7291
intro 7292
intro 7293
gen 7294
gen 7295
gen 7296
gen 7297
gen 7298
mp 994 6452 7299
intro 7300
* 127 112
+ 7302 17
* 1094 7303
+ 112 7304
= 7305 1
* 5 112
* 1 7307
* 17 112
* 1 7309
* 112 112
* 17 7311
* 1 7312
+ 17 7309
+ 5 7314
+ 7313 7315
+ 7310 7316
+ 7308 7317
+ 64 7318
* 5 7303
+ 7320 112
* 7321 223
+ 7322 17
= 1 7323
= 7323 1
+ 7313 7314
+ 7310 7326
+ 7308 7327
+ 64 7328
+ 7329 5
* 5 17
* 17 127
* 5 7332
* 112 127
* 5 7334
* 127 127
* 112 7336
* 5 7337
+ 112 7334
+ 7338 7339
+ 7335 7340
+ 7333 7341
+ 7331 7342
+ 7343 17
= 7344 1
+ 7328 5
+ 64 7346
+ 7342 17
+ 7331 7348
+ 7331 1
= 7349 7350
= 7348 1
+ 7327 5
+ 7308 7353
+ 7341 17
+ 7333 7355
+ 7333 1
= 7356 7357
= 7355 1
+ 7326 5
+ 7310 7360
+ 7340 17
+ 7335 7362
+ 7335 1
= 7363 7364
= 7362 1
+ 7314 5
+ 7313 7367
+ 7339 17
+ 7338 7369
+ 7338 1
= 7370 7371
= 7369 1
+ 5 7309
+ 17 7374
+ 112 25
+ 17 113
= 7376 7377
all 7093
spec 34 17 1807
spec 7379 5 7380
spec 7378 7309 7381
+ 7309 5
+ 17 7383
+ 7334 17
+ 112 7385
= 7386 113
+ 7334 1
+ 1 7334
= 7388 7389
spec 15 7309 1807
spec 7390 5 7391
refl 7384
law 7393
subst 7387 7383 7374 7392 7394
+ 7339 1
+ 112 7388
= 7396 7397
+ 4836 1
= 7399 7091
all 7400
spec 23 17 1807
spec 7401 7309 7402
spec 7398 5 7403
subst 7373 7384 7375 7395 7404
subst 7373 7375 7315 7382 7405
refl 7368
law 7407
subst 7372 7367 7315 7406 7408
+ 7340 1
+ 7338 7396
= 7410 7411
* 225 225
* 127 7413
* 17 7414
+ 7415 5
+ 7416 1
+ 7415 8
= 7417 7418
all 7419
spec 23 7313 1807
spec 7420 7314 7421
spec 7412 5 7422
subst 7366 7368 7316 7409 7423
refl 7361
law 7425
subst 7365 7360 7316 7424 7426
+ 7341 1
+ 7335 7410
= 7428 7429
* 17 6505
+ 7431 5
+ 7432 1
+ 7431 8
= 7433 7434
all 7435
spec 23 7310 1807
spec 7436 7326 7437
spec 7430 5 7438
subst 7359 7361 7317 7427 7439
refl 7354
law 7441
subst 7358 7353 7317 7440 7442
+ 7342 1
+ 7333 7428
= 7444 7445
* 112 225
* 17 7447
+ 7448 5
+ 7449 1
+ 7448 8
= 7450 7451
all 7452
spec 23 7308 1807
spec 7453 7327 7454
spec 7446 5 7455
subst 7352 7354 7318 7443 7456
refl 7347
law 7458
subst 7351 7346 7318 7457 7459
+ 7343 1
+ 7331 7444
= 7461 7462
+ 7383 1
+ 7309 8
= 7464 7465
all 7466
spec 23 64 1807
spec 7467 7328 7468
spec 7463 5 7469
subst 7345 7347 7319 7460 7470
= 7323 42
= 7322 1
+ 7310 17
+ 64 7474
* 7475 1854
+ 7335 112
+ 7331 7477
* 7478 1919
= 7479 1
+ 64 7308
+ 7481 7327
+ 7331 7333
+ 7483 1
+ 7331 7357
= 7484 7485
spec 7467 7308 7468
spec 7486 7327 7487
* 64 1854
* 7474 1854
+ 7489 7490
* 7331 1919
* 7477 1919
+ 7492 7493
= 7494 1
+ 7481 7490
+ 7483 7493
= 7497 7484
= 7493 1
+ 7310 7313
+ 7500 7314
+ 7335 7338
+ 7502 1
+ 7335 7371
= 7503 7504
spec 7436 7313 7437
spec 7505 7314 7506
* 7310 1854
* 17 1854
+ 7508 7509
* 7335 1919
* 112 1919
+ 7511 7512
= 7513 1
+ 7500 7509
+ 7502 7512
= 7516 7503
= 7512 1
+ 6679 7309
* 112 51
+ 7520 7334
= 7521 7389
spec 53 17 1807
refl 7519
law 7524
subst 7522 6679 17 7523 7525
* 112 341
+ 7520 817
= 7527 7528
* 127 8
* 127 5
+ 7531 7178
= 7530 7532
all 7533
spec 74 17 1807
spec 7534 51 7535
spec 7529 112 7536
subst 7518 7519 7314 7526 7537
refl 7515
law 7539
subst 7517 7509 7314 7538 7540
+ 1 7512
= 7513 7542
= 7511 1
* 7310 51
* 7310 112
+ 7545 7546
* 7335 51
* 7335 127
+ 7548 7549
= 7550 1
+ 7310 7546
+ 7335 7549
= 7553 7364
= 7549 1
* 7309 112
* 1 7556
* 7334 127
* 5 7558
= 7559 59
* 7334 1
* 112 7178
= 7561 7562
* 7531 1
* 127 59
= 7564 7565
all 7566
spec 86 17 1807
spec 7567 112 7568
spec 7563 112 7569
refl 7557
law 7571
subst 7560 7556 7312 7570 7572
* 7335 1
* 5 7561
= 7574 7575
spec 85 7309 7175
spec 7576 112 7577
subst 7555 7557 7313 7573 7578
refl 7552
law 7580
subst 7554 7546 7313 7579 7581
+ 1 7549
= 7550 7583
spec 53 7310 1807
refl 7547
law 7586
subst 7584 7545 7310 7585 7587
subst 7551 7552 7500 7582 7588
* 7335 341
+ 7548 7574
= 7590 7591
* 7431 8
* 7431 5
* 7431 1
+ 7594 7595
= 7593 7596
all 7597
spec 74 7310 1807
spec 7598 51 7599
spec 7592 112 7600
subst 7544 7547 7500 7589 7601
refl 7510
law 7603
subst 7543 7508 7500 7602 7604
subst 7514 7515 7501 7541 7605
* 7477 1
+ 7574 817
= 7607 7608
* 7432 1
+ 7595 59
= 7610 7611
all 7612
spec 80 7310 1807
spec 7613 17 7614
spec 7609 1854 7615
subst 7499 7510 7501 7606 7616
subst 7499 7501 7327 7507 7617
refl 7496
law 7619
subst 7498 7490 7327 7618 7620
+ 1 7493
= 7494 7622
= 7492 1
* 64 51
* 64 112
+ 7625 7626
* 7331 51
* 7331 127
+ 7628 7629
= 7630 1
+ 64 7626
+ 7331 7629
= 7633 7350
* 7331 1
* 5 70
= 7635 7636
spec 85 5 7175
spec 7637 112 7638
refl 7632
law 7640
subst 7634 7626 7308 7639 7641
+ 1 7629
= 7630 7643
spec 53 64 1807
refl 7627
law 7646
subst 7644 7625 64 7645 7647
subst 7631 7632 7481 7642 7648
* 7331 341
+ 7628 7635
= 7650 7651
* 7309 8
* 7309 5
* 7309 1
+ 7654 7655
= 7653 7656
all 7657
spec 74 64 1807
spec 7658 51 7659
spec 7652 112 7660
subst 7624 7627 7481 7649 7661
refl 7491
law 7663
subst 7623 7489 7481 7662 7664
subst 7495 7496 7482 7621 7665
* 7478 1
+ 7635 7607
= 7667 7668
* 7383 1
+ 7655 59
= 7670 7671
all 7672
spec 80 64 1807
spec 7673 7474 7674
spec 7669 1854 7675
subst 7480 7491 7482 7666 7676
subst 7480 7482 7329 7488 7677
* 7475 246
* 7478 223
= 7680 7667
refl 7679
law 7682
subst 7681 246 1854 1878 7683
* 1 223
= 7322 7685
= 7321 1
+ 64 7310
+ 7688 17
+ 7331 7335
+ 7690 1
+ 7331 7364
= 7691 7692
spec 7467 7310 7468
spec 7693 17 7694
= 7321 3079
= 7320 1
* 1 7374
* 5 25
+ 7331 59
= 7699 7700
spec 73 5 6730
spec 7701 7309 7702
= 7320 59
= 7303 1
= 7303 42
= 7178 7170
spec 66 112 1807
spec 7707 17 7708
refl 963
law 7710
subst 7706 873 7309 7709 7711
subst 7705 7383 7374 7392 7712
refl 966
law 7714
subst 7704 963 7374 7713 7715
subst 7697 7698 7688 7703 7716
refl 967
law 7718
subst 7696 966 7688 7717 7719
subst 7687 7689 7475 7695 7720
refl 968
law 7722
subst 7686 967 7475 7721 7723
subst 7473 7679 7476 7684 7724
subst 7473 7476 7329 7678 7725
refl 969
law 7727
subst 7472 968 7329 7726 7728
subst 7325 7330 7319 7471 7729
subst 7324 969 7319 7730 7728
+ 7313 7374
+ 7310 7732
+ 7308 7733
+ 64 7734
+ 17 7735
+ 17 7334
+ 7338 7737
+ 7335 7738
+ 7333 7739
+ 7331 7740
+ 112 7741
= 7742 1
+ 17 7734
+ 64 7744
+ 112 7740
+ 7331 7746
= 7747 7350
= 7746 1
+ 17 7733
+ 7308 7750
+ 112 7739
+ 7333 7752
= 7753 7357
= 7752 1
+ 17 7732
+ 7310 7756
+ 112 7738
+ 7335 7758
= 7759 7364
= 7758 1
+ 7313 7375
+ 112 7737
+ 7338 7763
= 7764 7371
refl 7762
law 7766
subst 7765 7375 7315 7382 7767
+ 112 7371
+ 7338 113
= 7769 7770
spec 7379 7313 7380
spec 7771 7374 7772
subst 7761 7762 7316 7768 7773
refl 7757
law 7775
subst 7760 7756 7316 7774 7776
+ 112 7364
+ 7335 113
= 7778 7779
spec 7379 7310 7380
spec 7780 7732 7781
subst 7755 7757 7317 7777 7782
refl 7751
law 7784
subst 7754 7750 7317 7783 7785
+ 112 7357
+ 7333 113
= 7787 7788
spec 7379 7308 7380
spec 7789 7733 7790
subst 7749 7751 7318 7786 7791
refl 7745
law 7793
subst 7748 7744 7318 7792 7794
+ 112 7350
+ 7331 113
= 7796 7797
spec 7379 64 7380
spec 7798 7734 7799
subst 7743 7745 7319 7795 7800
= 7305 113
= 7304 1
* 1 112
+ 1 7804
+ 51 7805
* 7806 7374
* 5 127
+ 5 7808
+ 51 7809
* 7810 7737
= 7811 1
+ 7308 7500
+ 64 7813
+ 7374 7814
+ 7333 7502
+ 7331 7816
+ 7737 7817
= 7818 1
+ 7313 7309
+ 7310 7820
+ 7308 7821
+ 64 7822
+ 5 7823
+ 7338 7334
+ 7335 7825
+ 7333 7826
+ 7331 7827
+ 17 7828
= 7829 1
+ 5 7822
+ 64 7831
+ 17 7827
+ 7331 7833
= 7834 7350
= 7833 1
+ 5 7821
+ 7308 7837
+ 17 7826
+ 7333 7839
= 7840 7357
= 7839 1
+ 5 7820
+ 7310 7843
+ 17 7825
+ 7335 7845
= 7846 7364
+ 17 7371
+ 7338 25
= 7848 7849
spec 6931 7313 6932
spec 7850 7309 7851
refl 7844
law 7853
subst 7847 7843 7732 7852 7854
+ 17 7364
+ 7335 25
= 7856 7857
spec 6931 7310 6932
spec 7858 7820 7859
subst 7842 7844 7733 7855 7860
refl 7838
law 7862
subst 7841 7837 7733 7861 7863
+ 17 7357
+ 7333 25
= 7865 7866
spec 6931 7308 6932
spec 7867 7821 7868
subst 7836 7838 7734 7864 7869
refl 7832
law 7871
subst 7835 7831 7734 7870 7872
+ 17 7350
+ 7331 25
= 7874 7875
spec 6931 64 6932
spec 7876 7822 7877
subst 7830 7832 7735 7873 7878
+ 7309 7814
+ 5 7880
+ 7334 7817
+ 17 7882
= 7883 25
= 7882 1
+ 7309 7813
+ 64 7886
+ 7334 7816
+ 7331 7888
= 7889 7350
= 7888 1
+ 7309 7500
+ 7308 7892
+ 7334 7502
+ 7333 7894
= 7895 7357
= 7894 1
+ 7309 7313
+ 7310 7898
+ 7334 7338
+ 7335 7900
= 7901 7364
spec 7390 7313 7391
refl 7899
law 7904
subst 7902 7898 7820 7903 7905
+ 7334 7364
+ 7335 7388
= 7907 7908
+ 6505 8
+ 6505 1
+ 5 7911
= 7910 7912
all 7913
spec 34 7309 1807
spec 7914 7310 7915
spec 7909 7313 7916
subst 7897 7899 7821 7906 7917
refl 7893
law 7919
subst 7896 7892 7821 7918 7920
+ 7334 7357
+ 7333 7388
= 7922 7923
spec 7914 7308 7915
spec 7924 7500 7925
subst 7891 7893 7822 7921 7926
refl 7887
law 7928
subst 7890 7886 7822 7927 7929
+ 7334 7350
+ 7331 7388
= 7931 7932
spec 7914 64 7915
spec 7933 7813 7934
subst 7885 7887 7823 7930 7935
refl 7881
law 7937
subst 7884 7880 7823 7936 7938
+ 7737 1
+ 17 7388
= 7940 7941
spec 6583 7309 6584
spec 7942 7814 7943
subst 7819 7881 7824 7939 7944
subst 7819 7824 7735 7879 7945
* 51 7374
* 7805 7374
+ 7947 7948
* 51 7737
* 7809 7737
+ 7950 7951
= 7952 1
+ 7374 7948
+ 7737 7951
= 7955 7940
= 7951 1
+ 7308 7313
+ 7688 7958
+ 7333 7338
+ 7690 7960
= 7961 1
+ 7310 7958
+ 64 7963
+ 7335 7960
+ 7331 7965
= 7966 7350
+ 7335 7357
+ 7333 7364
= 7968 7969
+ 7431 1
+ 5 7971
= 7434 7972
all 7973
spec 34 7310 1807
spec 7974 7308 7975
spec 7970 7313 7976
refl 7964
law 7978
subst 7967 7963 7813 7977 7979
spec 7693 7958 7694
subst 7962 7964 7814 7980 7981
* 7804 7374
+ 7698 7983
* 5 7737
* 7808 7737
+ 7985 7986
= 7987 1
+ 7688 7983
+ 7690 7986
= 7990 7691
= 7986 1
* 7804 5
* 7804 7309
+ 7993 7994
* 7808 17
* 7808 7334
+ 7996 7997
= 7998 1
+ 7308 7994
+ 7333 7997
= 8001 7357
= 7997 1
* 112 7309
* 1 8004
* 127 7334
* 5 8006
= 8007 59
= 8006 1
* 873 112
* 7302 127
= 8011 7170
refl 8010
law 8013
subst 8012 873 7309 7709 8014
= 1 8011
* 7302 1
* 127 817
= 8017 8018
all 7192
spec 86 112 1807
spec 8020 17 8021
spec 8019 112 8022
subst 8016 8010 8004 8023 8014
subst 8009 8010 7556 8015 8024
subst 8009 7556 7312 7570 8025
refl 8005
law 8027
subst 8008 8004 7312 8026 8028
* 7808 1
* 5 7178
= 8030 8031
spec 85 112 7175
spec 8032 7309 8033
subst 8003 8005 7313 8029 8034
refl 8000
law 8036
subst 8002 7994 7313 8035 8037
+ 1 7997
= 7998 8039
= 7996 1
* 1 148
* 5 146
= 8043 59
spec 7707 5 7708
refl 8042
law 8046
subst 8044 148 7307 8045 8047
spec 8032 5 8033
subst 8041 8042 7308 8048 8049
refl 7995
law 8051
subst 8040 7993 7308 8050 8052
subst 7999 8000 7958 8038 8053
* 7808 25
+ 7996 8030
= 8055 8056
* 17 225
* 8058 8
* 8058 5
* 8058 1
+ 8060 8061
= 8059 8062
all 8063
spec 74 7804 1807
spec 8064 5 8065
spec 8057 7309 8066
subst 7992 7995 7958 8054 8067
refl 7989
law 8069
subst 7991 7983 7958 8068 8070
+ 1 7986
= 7987 8072
refl 7984
law 8074
subst 8073 7698 7688 7703 8075
subst 7988 7989 7959 8071 8076
* 7809 1
+ 59 8030
= 8078 8079
spec 79 7804 6756
spec 8080 7374 8081
subst 7957 7984 7959 8077 8082
subst 7957 7959 7814 7982 8083
refl 7954
law 8085
subst 7956 7948 7814 8084 8086
+ 1 7951
= 7952 8088
= 7950 1
* 51 7309
+ 342 8091
* 51 7334
+ 2736 8093
= 8094 1
+ 5 8091
+ 17 8093
= 8097 25
spec 56 7309 1807
refl 8096
law 8100
subst 8098 8091 7309 8099 8101
+ 1 8093
= 8094 8103
spec 56 5 1807
refl 8092
law 8106
subst 8104 342 5 8105 8107
subst 8095 8096 7374 8102 8108
* 51 25
+ 2736 55
= 8110 8111
* 51 8
+ 342 55
= 8113 8114
all 8115
spec 74 51 1807
spec 8116 5 8117
spec 8112 7309 8118
subst 8090 8092 7374 8109 8119
refl 7949
law 8121
subst 8089 7947 7374 8120 8122
subst 7953 7954 7815 8087 8123
* 7810 1
+ 55 8078
= 8125 8126
spec 6846 7805 6847
spec 8127 7374 8128
subst 7812 7949 7815 8124 8129
subst 7812 7815 7735 7946 8130
* 7806 963
* 7810 7303
= 8133 8125
refl 8132
law 8135
subst 8134 963 7374 7713 8136
* 1 7303
= 7304 8138
= 1094 1
+ 7805 51
+ 7809 51
= 8142 1
+ 51 7804
+ 1 8144
+ 5 341
= 8146 1933
spec 34 1 1807
spec 33 51 8148
spec 8147 7804 8149
+ 7804 51
+ 1 8151
+ 7808 51
+ 5 8153
= 8154 8
+ 7808 1
+ 1 7808
= 8156 8157
spec 15 7804 1807
spec 8158 51 8159
refl 8152
law 8161
subst 8155 8151 8144 8160 8162
+ 7809 1
+ 5 8156
= 8164 8165
spec 22 7804 6626
spec 8166 51 8167
subst 8143 8152 8145 8163 8168
subst 8143 8145 7806 8150 8169
s 7805
= 1 8142
+ 7805 0
s 8173
+ 7809 0
s 8175
= 8176 193
add0 7805
law 8178
refl 8174
law 8180
subst 8177 8173 7805 8179 8181
addS 7805 0
law 8183
subst 8143 8174 8171 8182 8184
refl 8141
law 8186
subst 8172 8141 8171 8185 8187
= 1094 193
= 231 1
* 1854 1
* 1919 5
= 8192 1
+ 55 817
+ 342 7531
= 8195 1
+ 1 817
+ 5 7531
= 8198 8
spec 7707 1 7708
refl 8197
law 8201
subst 8199 817 7804 8200 8202
+ 1 7531
= 8195 8204
refl 8194
law 8206
subst 8205 55 1 7237 8207
subst 8196 8197 7805 8203 8208
* 1919 1
+ 55 7178
= 8210 8211
spec 6846 112 6847
spec 8212 1 8213
subst 8193 8194 7805 8209 8214
= 231 64
refl 251
law 8217
subst 8216 246 1854 1878 8218
subst 8190 8191 7805 8215 8219
refl 962
law 8221
subst 8189 251 7805 8220 8222
subst 8140 8171 8141 8188 8223
subst 8140 8141 7806 8170 8224
refl 964
law 8226
subst 8139 962 7806 8225 8227
subst 7803 8132 7807 8137 8228
subst 7803 7807 7735 8131 8229
refl 965
law 8231
subst 7802 964 7735 8230 8232
subst 7306 7736 7319 7801 8233
subst 7306 7319 969 7731 8234
gen 8235
gen 8236
gen 8237
gen 8238
mp 974 7301 8239
intro 8240
imp 943 6017
all 8242
imp 8243 89
all 8244
imp 8245 89
imp 204 8246
all 8247
spec 8247 1 1807
spec 92 1 1807
mp 92 8249 8250
intro 8251
imp 263 6017
all 8253
imp 8254 89
all 8255
imp 8256 89
imp 219 8257
imp 8247 8258
all 8259
= 7 0
imp 8261 89
all 8262
imp 8263 89
imp 8264 952
all 8265
imp 8266 89
all 8267
imp 8268 89
imp 97 8269
ind 8247
* 6 112
s 8272
* 8273 1
* 279 0
s 8275
= 8274 8276
imp 8277 89
all 8278
imp 8279 89
imp 8264 8280
all 8281
spec 8267 0 1807
spec 181 1 1807
imp 97 186
imp 5259 8285
= 419 17
imp 8287 89
all 8288
imp 8289 89
imp 108 5299
imp 8290 8291
all 8292
spec 125 193 1807
spec 8293 0 8294
spec 8286 1 8295
mp 8264 8296 1807
spec 97 1 1807
mp 97 8297 8298
mp 180 8284 8299
intro 8300
dne 8301
intro 8302
gen 8303
mp 8282 8283 8304
intro 8305
intro 8306
mp 8270 8271 8307
spec 5951 5 5952
mp 102 8309 5954
mp 219 8310 1807
mp 204 1807 8311
= 7 223
imp 8313 89
all 8314
imp 8315 89
* 5408 17
s 8317
= 6027 8318
imp 8319 89
all 8320
imp 8321 89
imp 8316 8322
all 8323
imp 8324 89
all 8325
imp 8326 89
* 904 5
= 8328 6245
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
= 113 112
imp 8335 89
all 8336
imp 8337 89
* 1018 5
= 8339 6257
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 6010 8346
imp 6183 8347
imp 5406 8348
imp 5399 8349
imp 4916 5456
imp 808 8351
all 8352
* 1113 5
s 6283
= 8354 8355
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 219 8362
imp 5537 8363
imp 8353 8364
imp 5452 8365
all 8366
= 341 515
imp 8368 89
all 8369
imp 8370 89
= 59 655
imp 8372 89
all 8373
imp 8374 89
imp 888 8375
imp 808 8376
all 8377
* 1145 5
* 2936 1
s 8380
= 8379 8381
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 219 8388
imp 899 8389
imp 8378 8390
imp 8371 8391
all 8392
all 8393
spec 920 112 1807
spec 8394 17 8395
spec 8367 17 8396
spec 8350 5 8397
mp 884 8398 1807
mp 895 8399 1807
spec 92 17 1807
mp 8338 8400 8401
mp 1166 8402 1807
= 7 226
imp 8404 89
all 8405
imp 8406 89
* 6388 17
s 8408
= 6420 8409
imp 8410 89
all 8411
imp 8412 89
imp 8407 8413
all 8414
imp 8415 89
all 8416
imp 8417 89
= 7 568
imp 8419 89
all 8420
imp 8421 89
* 5697 1
* 5731 17
s 8424
= 8423 8425
imp 8426 89
all 8427
imp 8428 89
imp 8422 8429
all 8430
imp 8431 89
all 8432
imp 8433 89
* 127 8409
+ 8435 17
* 6388 8436
s 8437
= 6420 8438
imp 8439 89
all 8440
imp 8441 89
imp 8407 8442
all 8443
* 17 6245
+ 8445 1
spec 8432 8446 1807
* 1145 1
= 8448 5
imp 8449 89
all 8450
imp 8451 89
s 6497
* 6081 8453
* 112 8453
+ 8455 5
* 5408 8456
s 8457
= 1 8438
* 6388 1
s 8460
* 127 8461
+ 8462 1
* 6388 8463
s 8464
* 6390 8461
= 8465 8466
* 5731 1
s 8468
* 5 8469
+ 8470 1
* 5731 8471
s 8472
* 5731 5
s 8474
* 8475 8469
= 8473 8476
all 8477
spec 931 5408 1807
spec 8478 112 8479
spec 8467 5 8480
refl 8458
law 8482
subst 8459 8458 8454 8481 8483
= 1 127
imp 8485 89
* 6390 8409
= 6420 8487
imp 8488 89
all 8489
imp 8490 89
* 5731 225
s 8492
= 8448 8493
imp 8494 89
all 8495
imp 8496 89
* 8493 5
= 8448 8498
imp 8499 89
all 8500
imp 8501 89
imp 8497 8502
= 6340 17
imp 8504 89
all 8505
imp 8506 89
= 6340 69
imp 8508 89
all 8509
imp 8510 89
imp 8507 8511
all 8512
* 193 567
s 8514
spec 828 8515 1807
spec 8513 6081 8516
spec 8503 8453 8517
= 7 225
imp 8519 89
all 8520
imp 8521 89
= 8423 8493
imp 8523 89
all 8524
imp 8525 89
imp 6417 8526
spec 8527 1 1807
spec 210 1 1807
spec 209 127 8529
spec 831 1 1807
spec 830 127 8531
mp 8407 8532 1807
mp 4762 8530 8533
mp 8486 8534 1807
mp 8522 8528 8535
mp 6424 8518 8536
mp 8491 1807 8537
intro 8538
* 5731 112
s 8540
* 8493 8541
= 8423 8542
imp 8543 89
all 8544
imp 8545 89
= 1 5
refl 1
law 8548
subst 8547 1 127 1807 8549
* 568 655
s 8551
* 8552 1
= 8553 5
imp 8554 89
all 8555
imp 8556 89
* 8453 6081
= 1 8487
* 6390 1
* 1 6390
= 8560 8561
spec 66 6081 1807
spec 8562 8453 8563
refl 8454
law 8565
subst 8559 8454 8558 8564 8566
* 2887 1
= 8568 8409
imp 8569 89
all 8570
imp 8571 89
= 8553 8541
imp 8573 89
all 8574
imp 8575 89
* 8541 5
= 8553 8577
imp 8578 89
all 8579
imp 8580 89
imp 8576 8581
* 516 558
s 8583
* 8584 1
= 8585 17
imp 8586 89
all 8587
imp 8588 89
= 8585 69
imp 8590 89
all 8591
imp 8592 89
imp 8589 8593
all 8594
spec 828 2832 1807
spec 8595 8453 8596
spec 8582 6081 8597
* 2832 17
= 8599 8453
spec 8570 17 1807
mp 8600 8601 1807
intro 8602
mp 8572 8598 8603
subst 8557 8558 8454 8567 8604
subst 8546 127 1 8550 8605
mp 8491 1807 8606
intro 8607
mp 8486 8539 8608
intro 8609
dne 8610
subst 8452 8454 8458 8484 8611
intro 8612
gen 8613
mp 8444 8447 8614
intro 8615
mp 8434 1807 8616
intro 8617
gen 8618
mp 8331 1807 8619
intro 8620
dne 8621
mp 8418 1807 8622
intro 8623
gen 8624
mp 8334 8403 8625
intro 8626
dne 8627
mp 8327 1807 8628
intro 8629
gen 8630
mp 8245 8312 8631
intro 8632
dne 8633
intro 8634
intro 8635
gen 8636
mp 8260 8308 8637
mp 8248 8252 8638
intro 8639
intro 8640
gen 8641
gen 8642
mp 961 8241 8643
intro 8644
s 148
* 17 8646
+ 8647 5
* 112 8648
s 8649
= 8650 1
* 17 17
* 5 8652
* 1 8653
* 1 17
+ 8655 7331
+ 8654 8656
+ 51 8657
s 873
* 8659 8646
= 1 8660
= 8660 1
+ 51 7331
+ 51 8655
* 8663 8664
+ 51 7309
+ 51 7307
* 8666 8667
= 8668 1
+ 8654 7331
+ 8664 8670
* 5 7312
+ 8672 7309
+ 8667 8673
= 8674 1
+ 8655 8670
+ 51 8676
+ 7307 8673
+ 51 8678
= 8679 341
+ 8672 1
+ 7307 8681
+ 7307 1
+ 8672 8683
= 8682 8684
+ 7332 8
+ 7332 1
+ 5 8687
= 8686 8688
all 8689
spec 34 8655 1807
spec 8690 8654 8691
spec 8685 7331 8692
refl 8677
law 8694
subst 8680 8676 8657 8693 8695
+ 8667 1
+ 51 8683
= 8697 8698
spec 1935 8655 1936
spec 8699 8670 8700
subst 8675 8677 8658 8696 8701
* 51 8664
* 7331 8664
+ 8703 8704
* 51 8667
* 7309 8667
+ 8706 8707
= 8708 1
+ 8664 8704
+ 8667 8707
= 8711 8697
= 8707 1
+ 7331 8654
+ 7309 1
+ 1 7309
= 8715 8716
spec 15 7331 1807
spec 8717 8654 8718
* 7331 8655
+ 7628 8720
* 7309 51
* 7309 7307
+ 8722 8723
= 8724 1
+ 7331 8720
+ 7309 8723
= 8727 8715
= 8723 1
* 1 8652
* 5 8730
* 5 7311
* 17 8732
= 8733 1
* 64 8652
spec 7637 8652 7638
* 59 8652
* 69 7311
* 1 7311
= 8738 8739
= 70 8655
spec 66 5 1807
spec 8741 1 8742
refl 8737
law 8744
subst 8740 59 64 8743 8745
= 1 8738
* 148 1
* 112 59
= 8748 8749
all 8750
spec 86 5 1807
spec 8751 1 8752
spec 84 8652 8753
subst 8747 8737 8731 8754 8745
subst 8734 8737 8735 8746 8755
subst 8734 8735 8654 8736 8756
* 17 8655
* 5 8758
* 112 7307
* 17 8760
= 8761 70
= 8760 1
* 8655 17
* 7307 1
* 5 817
= 8765 8766
spec 85 17 7175
spec 8767 17 8768
* 70 17
* 148 112
= 8771 7804
= 817 7804
spec 66 17 1807
spec 8773 1 8774
refl 8770
law 8776
subst 8772 70 8655 8775 8777
= 1 8771
spec 7567 1 7568
spec 8750 17 8780
subst 8779 8770 8758 8781 8777
subst 8763 8770 8764 8778 8782
subst 8763 8764 8730 8769 8783
refl 8759
law 8785
subst 8762 8758 8730 8784 8786
* 17 817
= 7655 8788
spec 8751 17 8752
spec 8789 8655 8790
subst 8729 8759 8731 8787 8791
subst 8729 8731 8654 8757 8792
refl 8726
law 8794
subst 8728 8720 8654 8793 8795
+ 1 8723
= 8724 8797
spec 53 7331 1807
refl 8721
law 8800
subst 8798 7628 7331 8799 8801
subst 8725 8726 8714 8796 8802
* 7309 341
+ 8722 7655
= 8804 8805
* 7334 8
* 7334 5
+ 8808 7561
= 8807 8809
all 8810
spec 74 7331 1807
spec 8811 51 8812
spec 8806 8655 8813
subst 8713 8721 8714 8803 8814
subst 8713 8714 8670 8719 8815
refl 8710
law 8817
subst 8712 8704 8670 8816 8818
+ 1 8707
= 8708 8820
= 8706 1
* 51 51
* 51 8655
+ 8823 8824
* 51 7307
+ 8823 8826
= 8827 1
+ 51 8824
+ 51 8826
= 8830 341
spec 56 8655 1807
refl 8829
law 8833
subst 8831 8824 8655 8832 8834
+ 1 8826
= 8827 8836
spec 56 51 1807
refl 8825
law 8839
subst 8837 8823 51 8838 8840
subst 8828 8829 8664 8835 8841
* 51 341
+ 8823 55
= 8843 8844
spec 8116 51 8117
spec 8845 8655 8846
subst 8822 8825 8664 8842 8847
refl 8705
law 8849
subst 8821 8703 8664 8848 8850
subst 8709 8710 8671 8819 8851
* 8666 1
+ 55 7655
= 8853 8854
spec 6846 7331 6847
spec 8855 8664 8856
subst 8669 8705 8671 8852 8857
subst 8669 8671 8658 8702 8858
* 8663 922
* 8666 8646
= 8861 8853
= 8646 1
+ 8655 51
+ 1 7307
= 8683 8865
spec 15 8655 1807
spec 8866 51 8867
s 8655
+ 7307 51
= 1 8870
= 8870 1
+ 8655 0
s 8873
+ 7307 0
s 8875
= 8876 193
add0 8655
law 8878
refl 8874
law 8880
subst 8877 8873 8655 8879 8881
addS 8655 0
law 8883
subst 8872 8874 8869 8882 8884
refl 8864
law 8886
subst 8871 8864 8869 8885 8887
= 8646 193
refl 922
law 8890
subst 8889 70 8655 8775 8891
subst 8863 8869 8864 8888 8892
subst 8863 8864 8664 8868 8893
refl 8860
law 8895
subst 8862 922 8664 8894 8896
* 1 8646
= 8660 8898
= 8659 1
+ 7331 51
spec 8717 51 8718
s 7331
+ 7309 51
= 1 8904
= 8904 1
+ 7331 0
s 8907
+ 7309 0
s 8909
= 8910 193
add0 7331
law 8912
refl 8908
law 8914
subst 8911 8907 7331 8913 8915
addS 7331 0
law 8917
subst 8906 8908 8903 8916 8918
refl 8901
law 8920
subst 8905 8901 8903 8919 8921
= 8659 193
spec 8773 5 8774
refl 927
law 8925
subst 8923 69 7331 8924 8926
subst 8900 8903 8901 8922 8927
subst 8900 8901 8663 8902 8928
refl 928
law 8930
subst 8899 927 8663 8929 8931
subst 8662 8860 8665 8897 8932
subst 8662 8665 8658 8859 8933
subst 8661 928 8658 8934 8931
+ 8657 51
+ 7307 7309
+ 8672 8937
+ 8938 51
= 8939 1
+ 51 8656
+ 8654 8941
+ 8672 341
+ 51 8681
= 8943 8944
* 17 7337
+ 8946 8
+ 8946 1
+ 5 8948
= 8947 8949
all 8950
spec 34 8654 1807
spec 8951 51 8952
spec 8945 8656 8953
+ 8656 51
+ 8654 8955
+ 8937 51
+ 8672 8957
= 8958 8681
= 8957 1
+ 8655 8663
+ 7307 341
= 8962 8698
spec 8690 51 8691
spec 8963 7331 8964
+ 8655 8901
+ 7307 8904
= 8967 8683
refl 8966
law 8969
subst 8968 8901 8663 8902 8970
+ 8937 1
+ 7307 8715
= 8972 8973
+ 7332 5
+ 8975 1
= 8976 8686
all 8977
spec 23 8655 1807
spec 8978 7331 8979
spec 8974 51 8980
subst 8960 8966 8961 8971 8981
subst 8960 8961 8941 8965 8982
refl 8956
law 8984
subst 8959 8955 8941 8983 8985
+ 8938 1
+ 8672 8972
= 8987 8988
+ 8946 5
+ 8990 1
= 8991 8947
all 8992
spec 23 8654 1807
spec 8993 8656 8994
spec 8989 51 8995
subst 8940 8956 8942 8986 8996
subst 8940 8942 8658 8954 8997
s 8657
= 1 8939
+ 8657 0
s 9001
+ 8938 0
s 9003
= 9004 193
add0 8657
law 9006
refl 9002
law 9008
subst 9005 9001 8657 9007 9009
addS 8657 0
law 9011
subst 8940 9002 8999 9010 9012
refl 8936
law 9014
subst 9000 8936 8999 9013 9015
= 8650 193
= 8649 1
* 1 7331
+ 9019 5
+ 1 9020
* 17 9021
* 5 7309
+ 9023 17
+ 5 9024
* 112 9025
= 9026 1
* 17 9020
+ 70 9028
* 112 9024
+ 148 9030
= 9031 1
+ 8655 9028
+ 7307 9030
= 9034 8683
= 9030 1
* 17 9019
+ 9037 69
* 112 9023
+ 9039 873
= 9040 1
+ 8654 69
+ 8672 873
= 9043 8681
refl 9042
law 9045
subst 9044 69 7331 8924 9046
+ 1 873
= 9040 9048
= 9039 1
* 17 7331
* 1 9051
* 5 8004
= 9053 59
= 8004 1
* 7331 17
spec 8789 17 8790
* 69 17
= 8010 7804
refl 9058
law 9060
subst 9059 69 7331 8924 9061
= 1 8010
* 873 1
* 112 70
= 9064 9065
spec 7567 5 7568
spec 9066 17 9067
subst 9063 9058 9051 9068 9061
subst 9055 9058 9056 9062 9069
subst 9055 9056 8653 9057 9070
refl 9052
law 9072
subst 9054 9051 8653 9071 9073
* 8655 7331
spec 8767 7331 8768
* 70 7331
* 148 7309
= 9078 7310
refl 9077
law 9080
subst 9079 70 8655 8775 9081
= 1 9078
spec 8750 7331 8780
subst 9083 9077 9037 9084 9081
subst 9050 9077 9075 9082 9085
subst 9050 9075 9052 9076 9086
subst 9050 9052 8654 9074 9087
refl 9038
law 9089
subst 9049 9037 8654 9088 9090
subst 9041 9042 8670 9047 9091
+ 9023 1
* 112 9093
+ 9039 817
= 9094 9095
spec 7534 9019 7535
spec 9096 5 9097
subst 9036 9038 8670 9092 9098
refl 9033
law 9100
subst 9035 9028 8670 9099 9101
+ 1 9030
= 9031 9103
refl 9029
law 9105
subst 9104 70 8655 8775 9106
subst 9032 9033 8676 9102 9107
spec 7534 1 7535
spec 6692 9020 9109
subst 9027 9029 8676 9108 9110
subst 9027 8676 8657 8693 9111
= 8649 817
= 8648 1
+ 9020 1
+ 9024 5
= 9116 1
+ 9019 13
+ 9023 8
+ 5 9093
= 9119 9120
* 17 7334
+ 9122 8
+ 9122 1
+ 5 9124
= 9123 9125
all 9126
spec 34 9019 1807
spec 9127 1 9128
spec 9121 5 9129
+ 9019 8
+ 9023 18
= 9132 9093
refl 9131
law 9134
subst 9133 8 13 6889 9135
+ 9024 1
+ 9023 25
= 9137 9138
+ 9122 5
+ 9140 1
= 9141 9123
all 9142
spec 23 9019 1807
spec 9143 5 9144
spec 9139 1 9145
subst 9117 9131 9118 9136 9146
subst 9117 9118 9021 9130 9147
= 8648 13
= 8647 1
* 5 8664
* 17 8667
= 9152 1
+ 5 9019
spec 5988 9019 5989
* 5 8655
+ 6676 9156
* 17 7307
+ 6679 9158
= 9159 1
+ 5 9156
+ 17 9158
= 9162 25
= 9158 1
* 64 17
spec 7637 17 7638
* 59 17
* 69 112
= 9168 7804
refl 9167
law 9170
subst 9169 59 64 8743 9171
= 1 9168
spec 84 17 8753
subst 9173 9167 9156 9174 9171
subst 9164 9167 9165 9172 9175
subst 9164 9165 9019 9166 9176
refl 9161
law 9178
subst 9163 9156 9019 9177 9179
+ 1 9158
= 9159 9181
refl 9157
law 9183
subst 9182 6676 5 6702 9184
subst 9160 9161 9154 9180 9185
spec 6709 8655 6710
subst 9153 9157 9154 9186 9187
subst 9153 9154 9020 9155 9188
= 8647 70
refl 923
law 9191
subst 9190 922 8664 8894 9192
subst 9150 9151 9020 9189 9193
refl 924
law 9195
subst 9149 923 9020 9194 9196
subst 9114 9115 9021 9148 9197
refl 925
law 9199
subst 9113 924 9021 9198 9200
subst 9018 9022 8657 9112 9201
refl 926
law 9203
subst 9017 925 8657 9202 9204
subst 8651 8999 8936 9016 9205
subst 8651 8936 8658 8998 9206
subst 8651 8658 928 8935 9207
gen 9208
gen 9209
gen 9210
mp 932 8645 9211
intro 9212
* 5072 5
* 2832 1
s 9215
= 9214 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
all 9221
imp 9222 89
= 58 225
imp 9224 89
all 9225
spec 5405 193 1807
spec 490 1 1807
mp 490 9227 9228
= 113 127
imp 9230 89
all 9231
imp 9232 89
imp 1064 186
imp 5221 9234
spec 8293 17 8294
spec 9235 112 9236
+ 193 5
= 9238 17
spec 941 5 1807
+ 6 17
= 9241 1
+ 51 13
+ 168 5
= 1 9244
= 9244 1
+ 51 17
+ 9247 5
= 9248 1
+ 51 18
= 9250 341
refl 1933
law 9252
subst 9251 8 13 6889 9253
+ 9247 1
+ 51 25
= 9255 9256
spec 1935 5 1936
spec 9257 1 9258
subst 9249 1933 9243 9254 9259
= 9244 13
= 168 1
+ 5 51
spec 5988 51 5989
+ 17 51
= 1 9265
= 9265 1
+ 5 0
s 9268
+ 17 0
s 9270
= 9271 193
add0 5
law 9273
refl 9269
law 9275
subst 9272 9268 5 9274 9276
addS 5 0
law 9278
subst 9267 9269 6 9277 9279
refl 9263
law 9281
subst 9266 9263 6 9280 9282
subst 9262 9263 1931 9264 9283
refl 7
law 9285
subst 9261 6 1931 9284 9286
subst 9246 1932 9243 9260 9287
subst 9245 7 9243 9288 9286
+ 341 5
spec 1935 1 1936
spec 1934 5 9291
= 9241 42
= 6 1
+ 1 51
spec 15 1 1807
spec 14 51 9296
= 1 9263
= 9263 1
+ 1 0
s 9300
= 9269 193
add0 1
law 9303
refl 9301
law 9305
subst 9302 9300 1 9304 9306
addS 1 0
law 9308
subst 9299 9301 193 9307 9309
refl 9295
law 9311
subst 9298 9295 193 9310 9312
subst 9294 9295 341 9297 9313
refl 9238
law 9315
subst 9293 193 341 9314 9316
subst 9242 9290 9243 9292 9317
subst 9242 9243 7 9289 9318
subst 9242 7 17 1807 9319
mp 9239 9240 9320
intro 9321
mp 943 9237 9322
mp 9233 9323 1807
mp 6010 9229 9324
* 5563 5
s 8568
= 9326 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
all 9332
imp 9333 89
* 5072 1
* 5071 5071
* 5071 9336
s 9337
= 9335 9338
imp 9339 89
all 9340
= 341 5071
imp 9342 89
all 9343
imp 9344 89
spec 871 900 1807
= 341 231
imp 9347 89
all 9348
imp 9349 89
imp 808 9350
imp 6191 9351
spec 815 168 1807
spec 9352 225 9353
mp 6187 9354 6222
mp 5452 9355 1807
mp 9345 9346 9356
* 226 655
s 9358
* 9359 5
s 8553
= 9360 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
all 9366
imp 9367 89
* 223 17
* 223 5562
* 9369 9370
+ 9371 5
* 5563 9372
= 9373 9327
imp 9374 89
all 9375
imp 9376 89
* 246 5071
* 1821 9378
+ 9379 1
spec 9366 9380 1807
* 5072 9380
* 2832 9379
s 9383
= 9382 9384
spec 9375 9379 1807
= 9373 1
* 5072 9379
+ 9388 9335
* 5563 9371
+ 9390 9326
= 9391 1
+ 9388 9338
* 5562 5562
* 5562 9394
s 9395
+ 9390 9396
= 9397 1
* 1017 9379
s 9399
+ 9388 9400
* 3477 9371
s 9402
+ 9390 9403
= 9404 1
+ 5072 1017
* 9406 9379
s 9407
+ 5563 3477
* 9409 9371
s 9410
* 1 9371
s 9412
= 9411 9413
= 1 2887
= 2887 1
+ 246 168
* 9417 567
s 9418
+ 223 246
* 9420 515
s 9421
= 9422 1
+ 5071 1017
s 9424
= 1 9409
+ 5563 1
+ 5562 1
s 9428
= 9427 9429
spec 11 5071 1807
spec 9430 1017 9431
refl 9406
law 9433
subst 9426 9406 9425 9432 9434
= 9422 193
* 9420 1
+ 234 251
= 9437 9438
+ 226 5
* 9440 1
* 226 1
+ 9442 59
= 9441 9443
all 9444
spec 80 246 1807
spec 9445 168 9446
spec 9439 567 9447
refl 9419
law 9449
subst 9436 9418 9424 9448 9450
subst 9423 9425 9406 9435 9451
* 1 515
s 9453
= 2887 9454
+ 246 17
s 9456
= 1 9420
addS 246 17
law 9459
refl 9417
law 9461
subst 9458 9417 9457 9460 9462
= 226 193
+ 223 112
= 1 9465
refl 9456
law 9467
subst 9466 9456 127 1807 9468
refl 223
law 9470
subst 9464 127 9456 9469 9471
subst 6854 9457 9417 9463 9472
refl 2832
law 9474
subst 9455 223 9417 9473 9475
subst 9416 9419 9406 9452 9476
subst 9415 2832 9406 9477 9475
refl 9408
law 9479
subst 9414 9406 2832 9478 9480
+ 9388 9399
s 9482
+ 9390 9402
s 9484
= 9485 193
= 1 9410
* 9409 1
* 5563 1
* 3477 1
+ 9489 9490
= 9488 9491
+ 9359 5
* 9493 1
* 9359 1
+ 9495 59
= 9494 9496
all 9497
spec 80 5072 1807
spec 9498 1017 9499
spec 9492 9379 9500
refl 9407
law 9502
subst 9487 9407 9482 9501 9503
refl 9483
law 9505
subst 9486 9482 9407 9504 9506
addS 9388 9399
law 9508
subst 9405 9483 9408 9507 9509
subst 9405 9408 9384 9481 9510
+ 9390 193
= 9397 9512
= 1 9402
= 9402 1
* 168 1821
* 567 9378
* 9516 9517
* 515 9370
* 1 9519
= 9520 9395
* 246 9369
= 1 9522
= 9522 1
* 168 5
* 246 9525
* 246 17
* 223 9527
= 9528 234
refl 9526
law 9530
subst 9529 9525 567 1807 9531
+ 9023 7307
+ 7331 9533
+ 5 9534
= 1 9528
= 9528 1
+ 5 7331
* 1854 9538
* 1919 7314
= 9540 1
+ 9538 9533
+ 7314 1
+ 17 8715
= 9543 9544
spec 6583 7331 6584
spec 9545 9533 9546
* 51 9538
* 112 9538
+ 9548 9549
* 51 7314
* 127 7314
+ 9551 9552
= 9553 1
+ 9538 9549
+ 7314 9552
= 9556 9543
= 9552 1
+ 7307 9023
+ 1 7332
= 8687 9560
spec 15 7307 1807
spec 9561 9023 9562
* 112 7331
+ 148 9564
* 127 7309
+ 146 9566
= 9567 1
+ 7307 9564
+ 7332 9566
= 9570 8687
= 9566 1
* 5 873
* 17 7302
= 9574 70
refl 9573
law 9576
subst 9575 873 7309 7709 9577
* 7307 17
* 7332 1
* 17 7178
= 9580 9581
spec 8751 112 8752
spec 9582 17 9583
* 148 17
* 146 112
= 9586 7804
refl 9585
law 9588
subst 9587 148 7307 8045 9589
= 1 9586
* 146 1
* 127 70
= 9592 9593
spec 8020 5 8021
spec 9594 17 9595
subst 9591 9585 9564 9596 9589
subst 9572 9585 9579 9590 9597
subst 9572 9579 9573 9584 9598
subst 9572 9573 9023 9578 9599
refl 9569
law 9601
subst 9571 9564 9023 9600 9602
+ 1 9566
= 9567 9604
refl 9565
law 9606
subst 9605 148 7307 8045 9607
subst 9568 9569 9559 9603 9608
* 127 25
+ 146 7178
= 9610 9611
* 225 8
+ 7180 6840
= 9613 9614
all 9615
spec 74 112 1807
spec 9616 5 9617
spec 9612 7331 9618
subst 9558 9565 9559 9609 9619
subst 9558 9559 9533 9563 9620
refl 9555
law 9622
subst 9557 9549 9533 9621 9623
+ 1 9552
= 9553 9625
= 9551 1
* 51 7331
+ 342 9628
+ 2736 8091
= 9630 1
+ 5 9628
+ 17 8091
= 9633 25
spec 56 7331 1807
refl 9632
law 9636
subst 9634 9628 7331 9635 9637
+ 1 8091
= 9630 9639
refl 9629
law 9641
subst 9640 342 5 8105 9642
subst 9631 9632 9538 9638 9643
spec 8112 7331 8118
subst 9627 9629 9538 9644 9645
refl 9550
law 9647
subst 9626 9548 9538 9646 9648
subst 9554 9555 9542 9624 9649
spec 8212 9538 8213
subst 9541 9550 9542 9650 9651
subst 9541 9542 9535 9547 9652
* 1854 9525
* 1919 9527
= 9655 8210
= 9527 1
* 9247 5
* 1854 17
= 9659 1
+ 342 69
+ 2736 873
= 9662 1
+ 5 69
+ 17 873
= 9665 25
refl 9664
law 9667
subst 9666 69 7331 8924 9668
= 9662 9048
refl 9661
law 9671
subst 9670 342 5 8105 9672
subst 9663 9664 9538 9669 9673
= 8191 8194
spec 6846 17 6847
spec 9675 5 9676
subst 9660 9661 9538 9674 9677
= 9527 8655
= 246 1
spec 5032 51 5033
= 1 1851
= 1851 1
= 1863 193
add0 17
law 9685
refl 9271
law 9687
subst 9684 9270 17 9686 9688
addS 17 0
law 9690
subst 9683 9271 168 9689 9691
refl 9265
law 9693
subst 9682 9265 168 9692 9694
subst 9680 9265 9247 9681 9695
refl 9525
law 9697
subst 9679 168 9247 9696 9698
subst 9657 9658 9538 9678 9699
refl 9654
law 9701
subst 9656 9525 9538 9700 9702
* 1 9527
= 9528 9704
subst 9705 246 1854 1878 9531
subst 9537 9654 9539 9703 9706
subst 9537 9539 9535 9653 9707
subst 9536 9526 9535 9708 9531
+ 5 7307
* 9247 9710
+ 17 7332
* 1854 9712
= 9713 1
+ 7331 9023
+ 9710 9715
+ 7309 9122
+ 9712 9717
= 9718 1
+ 7307 9715
+ 5 9720
+ 7332 9717
+ 17 9722
= 9723 25
= 9722 1
+ 7331 9559
+ 7332 9122
+ 7309 9727
= 9728 8715
refl 9726
law 9730
subst 9729 9559 9533 9563 9731
+ 7332 8715
+ 7309 8687
= 9733 9734
+ 7447 8
+ 7447 1
+ 5 9737
= 9736 9738
all 9739
spec 34 7307 1807
spec 9740 7331 9741
spec 9735 9023 9742
subst 9725 9726 9534 9732 9743
refl 9721
law 9745
subst 9724 9720 9534 9744 9746
+ 9712 1
+ 17 8687
= 9748 9749
spec 6583 7307 6584
spec 9750 9715 9751
subst 9719 9721 9535 9747 9752
* 51 9710
* 17 9710
+ 9754 9755
* 51 9712
* 112 9712
+ 9757 9758
= 9759 1
+ 9710 9755
+ 9712 9758
= 9762 9748
= 9758 1
+ 69 9158
* 112 7332
+ 873 9766
= 9767 1
+ 7331 9158
+ 7309 9766
= 9770 8715
= 9766 1
* 7331 112
spec 8789 112 8790
* 873 127
= 9775 7170
refl 9168
law 9777
subst 9776 69 7331 8924 9778
= 1 9775
spec 9066 112 9067
subst 9780 9168 9158 9781 9778
subst 9772 9168 9773 9779 9782
subst 9772 9773 9023 9774 9783
refl 9769
law 9785
subst 9771 9158 9023 9784 9786
+ 1 9766
= 9767 9788
refl 9765
law 9790
subst 9789 69 7331 8924 9791
subst 9768 9769 9715 9787 9792
* 112 25
+ 873 817
= 9794 9795
spec 7534 5 7535
spec 9796 7307 9797
subst 9764 9765 9715 9793 9798
refl 9761
law 9800
subst 9763 9755 9715 9799 9801
+ 1 9758
= 9759 9803
= 9757 1
+ 342 8826
* 51 7332
+ 2736 9807
= 9808 1
+ 5 8826
+ 17 9807
= 9811 25
spec 56 7307 1807
refl 9810
law 9814
subst 9812 8826 7307 9813 9815
+ 1 9807
= 9808 9817
refl 9806
law 9819
subst 9818 342 5 8105 9820
subst 9809 9810 9710 9816 9821
spec 8112 7307 8118
subst 9805 9806 9710 9822 9823
refl 9756
law 9825
subst 9804 9754 9710 9824 9826
subst 9760 9761 9716 9802 9827
spec 9675 9710 9676
subst 9714 9756 9716 9828 9829
subst 9714 9716 9535 9753 9830
* 9247 1821
* 1854 9369
= 9833 8191
= 9369 1
* 1854 5
* 1919 17
= 9837 1
+ 342 148
+ 2736 146
= 9840 1
+ 5 148
+ 17 146
= 9843 25
refl 9842
law 9845
subst 9844 148 7307 8045 9846
+ 1 146
= 9840 9848
refl 9839
law 9850
subst 9849 342 5 8105 9851
subst 9841 9842 9710 9847 9852
spec 8212 5 8213
subst 9838 9839 9710 9853 9854
= 9369 8655
refl 1821
law 9857
subst 9856 246 1854 1878 9858
subst 9835 9836 9710 9855 9859
refl 9832
law 9861
subst 9834 1821 9710 9860 9862
* 1 9369
= 9522 9864
refl 9516
law 9866
subst 9865 168 9247 9696 9867
subst 9524 9832 9711 9863 9868
subst 9524 9711 9535 9831 9869
subst 9524 9535 9526 9709 9870
subst 9524 9526 5071 9532 9871
subst 9523 9516 5071 9872 9867
* 5562 1
= 9874 9395
= 1 9519
= 9519 1
* 567 246
* 9878 5071
* 515 223
* 9880 5562
* 1 5562
= 9881 9882
* 515 1
= 9884 9453
spec 66 567 1807
spec 9885 246 9886
refl 9879
law 9888
subst 9883 9878 5071 9887 9889
= 1 9881
* 9880 1
* 515 234
= 9892 9893
* 655 5
* 9895 1
* 655 59
= 9896 9897
all 9898
spec 86 567 1807
spec 9899 246 9900
spec 9894 5071 9901
subst 9891 9879 9517 9902 9889
subst 9877 9879 9336 9890 9903
refl 9517
law 9905
subst 9876 9517 9336 9904 9906
refl 9337
law 9908
subst 9875 9336 9517 9907 9909
subst 9521 5071 9516 9873 9910
* 9369 1
* 3477 9912
* 9522 9884
= 9913 9914
* 3496 59
* 655 1
* 231 9917
= 9916 9918
all 9919
* 2602 59
* 664 70
= 9921 9922
all 9923
all 9924
spec 879 168 1807
spec 9925 567 9926
spec 9920 1821 9927
spec 9915 9378 9928
subst 9515 9518 9337 9911 9929
refl 9399
law 9931
subst 9514 9399 9337 9930 9932
refl 9393
law 9934
subst 9513 9337 9399 9933 9935
subst 9398 9401 9384 9511 9936
+ 9390 1
= 9391 9938
refl 9389
law 9940
subst 9939 9335 9338 1807 9941
subst 9392 9393 9384 9937 9942
+ 9371 1
* 5563 9944
+ 9390 9489
= 9945 9946
* 9359 8
+ 9360 9495
= 9948 9949
all 9950
spec 74 5072 1807
spec 9951 9379 9952
spec 9947 1 9953
subst 9387 9389 9384 9943 9954
mp 9385 9386 9955
intro 9956
mp 9377 9381 9957
intro 9958
mp 9368 1807 9959
intro 9960
gen 9961
mp 9341 9357 9962
intro 9963
dne 9964
mp 9334 1807 9965
intro 9966
gen 9967
mp 9226 9325 9968
intro 9969
dne 9970
mp 9223 1807 9971
intro 9972
gen 9973
mp 218 1807 9974
intro 9975
dne 9976
intro 9977
intro 9978
intro 9979
intro 9980
gen 9981
gen 9982
gen 9983
gen 9984
mp 921 9213 9985
intro 9986
* 7302 69
= 9988 1
* 112 83
* 112 69
* 127 9991
= 9992 1
* 112 7636
* 146 148
= 1 9995
spec 9594 70 9595
refl 875
law 9998
subst 9996 875 9994 9997 9999
= 9992 7178
= 9991 1
* 17 148
= 1 10003
= 10003 1
= 10003 70
refl 7636
law 10007
subst 10006 70 8655 8775 10008
subst 10005 9156 9019 9177 10009
subst 10004 7636 9019 10010 10008
* 17 64
= 9564 1
* 1 69
= 9573 59
refl 10014
law 10016
subst 10015 69 7331 8924 10017
* 8655 5
spec 8767 5 8768
* 70 5
= 9585 8655
refl 10021
law 10023
subst 10022 70 8655 8775 10024
= 1 9585
spec 8750 5 8780
subst 10026 10021 10012 10027 10024
subst 10013 10021 10019 10025 10028
subst 10013 10019 10014 10020 10029
subst 10013 10014 9019 10018 10030
= 9991 817
refl 83
law 10033
subst 10032 59 64 8743 10034
subst 10002 10012 9019 10031 10035
subst 10002 9019 7636 10011 10036
refl 9990
law 10038
subst 10001 83 7636 10037 10039
subst 9993 9994 875 10000 10040
spec 8019 59 8022
subst 9989 9990 875 10041 10042
gen 10043
gen 10044
gen 10045
gen 10046
mp 880 9987 10047
intro 10048
spec 862 1 1807
mp 808 10050 1807
* 168 1
* 17 8652
s 10053
= 10052 10054
imp 10055 89
all 10056
imp 10057 89
s 59
* 6 10059
= 10060 866
spec 10056 10059 1807
s 64
* 193 10063
* 1 1
* 1 10065
s 10066
= 10064 10067
subst 5711 5 193 1807 5713
* 6 5
s 10070
* 3982 10071
= 10072 1
+ 10065 10066
+ 10065 10074
+ 10065 10075
+ 1 10076
+ 1 10077
+ 1 10078
+ 51 10079
+ 51 10080
* 193 193
* 193 10082
s 10083
* 6 6
* 6 10085
s 10086
= 1 10087
= 10087 1
+ 10080 51
+ 864 865
+ 864 10091
+ 864 10092
+ 5 10093
+ 5 10094
+ 5 10095
+ 51 10096
+ 10097 51
= 10098 1
+ 10079 51
+ 51 10100
+ 10096 51
+ 51 10102
= 10103 341
= 10102 1
+ 51 10078
+ 1 10106
spec 8147 10078 8149
+ 10078 51
+ 1 10109
+ 10095 51
+ 5 10111
= 10112 8
= 10111 1
+ 51 10077
+ 1 10115
spec 8147 10077 8149
+ 10077 51
+ 1 10118
+ 10094 51
+ 5 10120
= 10121 8
= 10120 1
+ 51 10076
+ 1 10124
spec 8147 10076 8149
+ 10076 51
+ 1 10127
+ 10093 51
+ 5 10129
= 10130 8
= 10129 1
+ 51 10075
+ 10065 10133
+ 864 341
+ 864 1
+ 51 10136
= 10135 10137
+ 8652 8
+ 8652 1
+ 5 10140
= 10139 10141
all 10142
spec 34 10065 1807
spec 10143 51 10144
spec 10138 10075 10145
+ 10075 51
+ 10065 10147
+ 10092 51
+ 864 10149
= 10150 10136
= 10149 1
+ 51 10074
+ 10065 10153
spec 10138 10074 10145
+ 10074 51
+ 10065 10156
+ 10091 51
+ 864 10158
= 10159 10136
= 10158 1
+ 51 10066
+ 10065 10162
spec 10138 10066 10145
+ 10066 51
+ 10065 10165
+ 865 51
+ 864 10167
= 10168 10136
+ 865 1
+ 1 865
= 10170 10171
spec 15 10066 1807
spec 10172 51 10173
refl 10166
law 10175
subst 10169 10165 10162 10174 10176
+ 10091 1
+ 864 10170
= 10178 10179
+ 8652 5
+ 10181 1
= 10182 10139
all 10183
spec 23 10065 1807
spec 10184 10066 10185
spec 10180 51 10186
subst 10161 10166 10163 10177 10187
subst 10161 10163 10153 10164 10188
refl 10157
law 10190
subst 10160 10156 10153 10189 10191
+ 10092 1
+ 864 10178
= 10193 10194
spec 10184 10074 10185
spec 10195 51 10196
subst 10152 10157 10154 10192 10197
subst 10152 10154 10133 10155 10198
refl 10148
law 10200
subst 10151 10147 10133 10199 10201
+ 10093 1
+ 864 10193
= 10203 10204
spec 10184 10075 10185
spec 10205 51 10206
subst 10132 10148 10134 10202 10207
subst 10132 10134 10124 10146 10208
refl 10128
law 10210
subst 10131 10127 10124 10209 10211
+ 10094 1
+ 5 10203
= 10213 10214
spec 22 10076 6626
spec 10215 51 10216
subst 10123 10128 10125 10212 10217
subst 10123 10125 10115 10126 10218
refl 10119
law 10220
subst 10122 10118 10115 10219 10221
+ 10095 1
+ 5 10213
= 10223 10224
spec 22 10077 6626
spec 10225 51 10226
subst 10114 10119 10116 10222 10227
subst 10114 10116 10106 10117 10228
refl 10110
law 10230
subst 10113 10109 10106 10229 10231
+ 10096 1
+ 5 10223
= 10233 10234
spec 22 10078 6626
spec 10235 51 10236
subst 10105 10110 10107 10232 10237
subst 10105 10107 10080 10108 10238
refl 10101
law 10240
subst 10104 10100 10080 10239 10241
+ 10097 1
+ 51 10233
= 10243 10244
spec 1935 10079 1936
spec 10245 51 10246
subst 10099 10101 10081 10242 10247
s 10080
= 1 10098
+ 10080 0
s 10251
+ 10097 0
s 10253
= 10254 193
add0 10080
law 10256
refl 10252
law 10258
subst 10255 10251 10080 10257 10259
addS 10080 0
law 10261
subst 10099 10252 10249 10260 10262
refl 10090
law 10264
subst 10250 10090 10249 10263 10265
= 10087 193
= 10086 1
+ 1 10065
+ 1 10269
+ 51 10270
* 341 10271
+ 5 864
+ 5 10273
+ 51 10274
* 1931 10275
= 10276 1
+ 1 10075
+ 10271 10278
+ 5 10092
+ 10275 10280
= 10281 1
+ 10270 10278
+ 51 10283
+ 10274 10280
+ 51 10285
= 10286 341
= 10285 1
+ 10269 10278
+ 1 10289
+ 10273 10280
+ 5 10291
= 10292 8
= 10291 1
+ 10065 10278
+ 1 10295
+ 864 10280
+ 5 10297
= 10298 8
+ 864 8
+ 5 10136
= 10300 10301
spec 10143 1 10144
spec 10302 10075 10303
refl 10296
law 10305
subst 10299 10295 10077 10304 10306
+ 10273 1
= 10308 10301
spec 22 10065 6626
spec 10309 10278 10310
subst 10294 10296 10078 10307 10311
refl 10290
law 10313
subst 10293 10289 10078 10312 10314
+ 10274 1
+ 5 10308
= 10316 10317
spec 22 10269 6626
spec 10318 10278 10319
subst 10288 10290 10079 10315 10320
refl 10284
law 10322
subst 10287 10283 10079 10321 10323
+ 10275 1
+ 51 10316
= 10325 10326
spec 1935 10270 1936
spec 10327 10278 10328
subst 10282 10284 10080 10324 10329
* 51 10271
* 1 10271
+ 10331 10332
* 51 10275
* 5 10275
+ 10334 10335
= 10336 1
+ 10271 10332
+ 10275 10335
= 10339 10325
= 10335 1
* 1 10270
+ 52 10342
* 5 10274
+ 6676 10344
= 10345 1
+ 1 10342
+ 5 10344
= 10348 8
= 10344 1
* 1 10269
+ 10065 10351
* 5 10273
+ 864 10353
= 10354 10136
* 5 8
+ 864 59
= 10356 10357
spec 73 1 6730
spec 10358 10065 10359
refl 10352
law 10361
subst 10355 10351 10074 10360 10362
spec 10358 10269 10359
subst 10350 10352 10075 10363 10364
refl 10347
law 10366
subst 10349 10342 10075 10365 10367
+ 1 10344
= 10345 10369
refl 10343
law 10371
subst 10370 52 1 6738 10372
subst 10346 10347 10278 10368 10373
spec 6745 10270 6746
subst 10341 10343 10278 10374 10375
refl 10338
law 10377
subst 10340 10332 10278 10376 10378
+ 1 10335
= 10336 10380
= 10334 1
* 51 10270
+ 8823 10383
* 51 10274
+ 8823 10385
= 10386 1
+ 51 10383
+ 51 10385
= 10389 341
= 10385 1
* 51 10269
+ 55 10392
* 51 10273
+ 342 10394
= 10395 1
+ 1 10392
+ 5 10394
= 10398 8
= 10394 1
* 51 10065
+ 55 10401
* 51 864
+ 342 10403
= 10404 1
+ 1 10401
+ 5 10403
= 10407 8
spec 56 10065 1807
refl 10406
law 10410
subst 10408 10401 10065 10409 10411
+ 1 10403
= 10404 10413
refl 10402
law 10415
subst 10414 55 1 7237 10416
subst 10405 10406 10269 10412 10417
spec 8116 1 8117
spec 8115 10065 10419
subst 10400 10402 10269 10418 10420
refl 10397
law 10422
subst 10399 10392 10269 10421 10423
+ 1 10394
= 10395 10425
refl 10393
law 10427
subst 10426 55 1 7237 10428
subst 10396 10397 10270 10424 10429
spec 8115 10269 10419
subst 10391 10393 10270 10430 10431
refl 10388
law 10433
subst 10390 10383 10270 10432 10434
+ 1 10385
= 10386 10436
refl 10384
law 10438
subst 10437 8823 51 8838 10439
subst 10387 10388 10271 10435 10440
spec 8845 10270 8846
subst 10382 10384 10271 10441 10442
refl 10333
law 10444
subst 10381 10331 10271 10443 10445
subst 10337 10338 10279 10379 10446
spec 6846 1 6847
spec 6845 10271 10448
subst 10277 10333 10279 10447 10449
subst 10277 10279 10080 10330 10450
* 341 10082
* 1931 10085
= 10453 6843
= 10085 1
* 341 341
* 1931 1931
= 10457 1
+ 341 10269
spec 1934 10269 9291
* 1 341
+ 8843 10461
* 51 1931
* 5 1931
+ 10463 10464
= 10465 1
+ 341 10461
+ 1931 10464
= 10468 1932
= 10464 1
+ 52 10065
+ 6676 864
+ 1 864
= 10472 10473
refl 10471
law 10475
subst 10474 52 1 6738 10476
spec 6745 1 6746
subst 10470 10471 10269 10477 10478
refl 10467
law 10480
subst 10469 10461 10269 10479 10481
+ 1 10464
= 10465 10483
= 10463 1
+ 8823 342
= 10486 1
+ 51 55
+ 51 342
= 10489 341
refl 10488
law 10491
subst 10490 55 1 7237 10492
+ 1 342
= 10486 10494
refl 8844
law 10496
subst 10495 8823 51 8838 10497
subst 10487 10488 341 10493 10498
spec 8845 1 8846
subst 10485 8844 341 10499 10500
refl 10462
law 10502
subst 10484 8843 341 10501 10503
subst 10466 10467 10459 10482 10504
spec 6845 341 10448
subst 10458 10462 10459 10505 10506
subst 10458 10459 10271 10460 10507
* 341 193
* 1931 6
= 10510 6843
refl 10509
law 10512
subst 10511 193 341 9314 10513
* 1 6
= 10085 10515
refl 10082
law 10517
subst 10516 193 341 9314 10518
subst 10455 10509 10456 10514 10519
subst 10455 10456 10271 10508 10520
refl 10452
law 10522
subst 10454 10082 10271 10521 10523
* 1 10085
= 10086 10525
refl 10083
law 10527
subst 10526 193 341 9314 10528
subst 10268 10452 10272 10524 10529
subst 10268 10272 10080 10451 10530
refl 10084
law 10532
subst 10267 10083 10080 10531 10533
subst 10089 10249 10090 10266 10534
subst 10089 10090 10081 10248 10535
subst 10088 10084 10081 10536 10533
+ 51 341
+ 51 10269
* 10538 10539
+ 51 1931
+ 51 10273
* 10541 10542
= 10543 1
+ 1 10278
+ 51 10545
+ 10539 10546
+ 5 10280
+ 51 10548
+ 10542 10549
= 10550 1
+ 10269 10546
+ 51 10552
+ 10273 10549
+ 51 10554
= 10555 341
= 10554 1
+ 10065 10546
+ 1 10558
+ 864 10549
+ 5 10560
= 10561 8
= 10560 1
+ 10065 10545
+ 51 10564
+ 864 10548
+ 51 10566
= 10567 341
= 10566 1
spec 10302 10278 10303
subst 10569 10296 10078 10307 10570
refl 10565
law 10572
subst 10568 10564 10078 10571 10573
spec 10138 10545 10145
subst 10563 10565 10106 10574 10575
refl 10559
law 10577
subst 10562 10558 10106 10576 10578
spec 10309 10546 10310
subst 10557 10559 10107 10579 10580
subst 10557 10107 10080 10108 10581
refl 10553
law 10583
subst 10556 10552 10080 10582 10584
+ 10542 1
+ 51 10308
= 10586 10587
spec 1935 10269 1936
spec 10588 10546 10589
subst 10551 10553 10081 10585 10590
* 51 10539
* 341 10539
+ 10592 10593
* 51 10542
* 1931 10542
+ 10595 10596
= 10597 1
+ 10539 10593
+ 10542 10596
= 10600 10586
= 10596 1
+ 1 10074
+ 10539 10603
+ 5 10091
+ 10542 10605
= 10606 1
+ 10269 10603
+ 51 10608
+ 10273 10605
+ 51 10610
= 10611 341
= 10610 1
+ 10065 10603
+ 1 10614
+ 864 10605
+ 5 10616
= 10617 8
spec 10302 10074 10303
refl 10615
law 10620
subst 10618 10614 10278 10619 10621
spec 10309 10603 10310
subst 10613 10615 10545 10622 10623
refl 10609
law 10625
subst 10612 10608 10545 10624 10626
spec 10588 10603 10589
subst 10607 10609 10546 10627 10628
* 1 10539
+ 10592 10630
* 5 10542
+ 10595 10632
= 10633 1
+ 10539 10630
+ 10542 10632
= 10636 10586
= 10632 1
+ 52 10351
+ 6676 10353
= 10640 1
+ 1 10351
+ 5 10353
= 10643 8
refl 10642
law 10645
subst 10644 10351 10074 10360 10646
+ 1 10353
= 10640 10648
refl 10639
law 10650
subst 10649 52 1 6738 10651
subst 10641 10642 10603 10647 10652
spec 6745 10269 6746
subst 10638 10639 10603 10653 10654
refl 10635
law 10656
subst 10637 10630 10603 10655 10657
+ 1 10632
= 10633 10659
= 10595 1
+ 8823 10392
+ 8823 10394
= 10663 1
+ 51 10392
+ 51 10394
= 10666 341
refl 10665
law 10668
subst 10667 10392 10269 10421 10669
= 10663 10425
refl 10662
law 10672
subst 10671 8823 51 8838 10673
subst 10664 10665 10539 10670 10674
spec 8845 10269 8846
subst 10661 10662 10539 10675 10676
refl 10631
law 10678
subst 10660 10592 10539 10677 10679
subst 10634 10635 10604 10658 10680
spec 6845 10539 10448
subst 10602 10631 10604 10681 10682
subst 10602 10604 10546 10629 10683
refl 10599
law 10685
subst 10601 10593 10546 10684 10686
+ 1 10596
= 10597 10688
refl 10594
law 10690
subst 10689 10592 10539 10677 10691
subst 10598 10599 10547 10687 10692
* 10541 1
+ 55 6843
= 10694 10695
spec 6846 341 6847
spec 10696 10539 10697
subst 10544 10594 10547 10693 10698
subst 10544 10547 10081 10591 10699
* 193 1
s 10701
* 10538 10702
* 10541 10071
= 10704 10694
= 10071 1
+ 10269 51
+ 10273 51
= 10708 1
+ 51 10065
+ 1 10710
spec 8147 10065 8149
+ 10065 51
+ 1 10713
+ 864 51
+ 5 10715
= 10716 8
= 10136 10473
spec 15 10065 1807
spec 10718 51 10719
refl 10714
law 10721
subst 10717 10713 10710 10720 10722
spec 10309 51 10310
subst 10709 10714 10711 10723 10724
subst 10709 10711 10539 10712 10725
s 10269
= 1 10708
+ 10269 0
s 10729
+ 10273 0
s 10731
= 10732 193
add0 10269
law 10734
refl 10730
law 10736
subst 10733 10729 10269 10735 10737
addS 10269 0
law 10739
subst 10709 10730 10727 10738 10740
refl 10707
law 10742
subst 10728 10707 10727 10741 10743
= 10071 193
= 10070 1
* 341 1
* 1931 5
= 10748 1
+ 55 10065
+ 342 864
= 10751 10473
refl 10750
law 10753
subst 10752 55 1 7237 10754
spec 6845 1 10448
subst 10749 10750 10269 10755 10756
= 10070 64
refl 10701
law 10759
subst 10758 193 341 9314 10760
subst 10746 10747 10269 10757 10761
refl 10702
law 10763
subst 10745 10701 10269 10762 10764
subst 10706 10727 10707 10744 10765
subst 10706 10707 10539 10726 10766
refl 10703
law 10768
subst 10705 10702 10539 10767 10769
* 1 10071
= 10072 10771
s 193
= 3982 1
+ 341 51
+ 1931 51
= 10776 1
+ 51 9295
+ 51 9263
= 10779 341
refl 10778
law 10781
subst 10780 9295 341 9297 10782
spec 1934 51 9291
subst 10777 10778 10538 10783 10784
s 341
= 1 10776
+ 341 0
s 10788
+ 1931 0
s 10790
= 10791 193
add0 341
law 10793
refl 10789
law 10795
subst 10792 10788 341 10794 10796
addS 341 0
law 10798
subst 10777 10789 10786 10797 10799
refl 10775
law 10801
subst 10787 10775 10786 10800 10802
= 3982 193
refl 10773
law 10805
subst 10804 193 341 9314 10806
subst 10774 10786 10775 10803 10807
subst 10774 10775 10538 10785 10808
* 10773 10702
refl 10810
law 10811
subst 10772 10773 10538 10809 10812
subst 10073 10703 10540 10770 10813
subst 10073 10540 10081 10700 10814
subst 10073 10081 10084 10537 10815
subst 10068 193 5 10069 10816
mp 10061 10062 10817
intro 10818
mp 10058 1807 10819
intro 10820
gen 10821
mp 196 10051 10822
intro 10823
dne 10824
intro 10825
gen 10826
mp 872 10049 10827
intro 10828
spec 198 1 1807
= 0 1
imp 10831 89
imp 808 10832
spec 189 0 1807
spec 10833 1 10834
mp 808 10835 1807
subst 8547 1 0 1807 8549
mp 10831 10836 10837
intro 10838
mp 192 10830 10839
intro 10840
gen 10841
mp 863 10829 10842
intro 10843
= 8 246
imp 10845 89
all 10846
imp 10847 89
imp 10848 847
imp 808 10849
all 10850
imp 10851 851
imp 10852 89
imp 10853 89
imp 808 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
imp 859 10859
all 10860
= 8 0
imp 10862 89
all 10863
imp 10864 89
imp 10865 847
imp 808 10866
all 10867
imp 10868 200
imp 10869 89
imp 10870 89
imp 808 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
ind 859
= 59 168
imp 10878 89
all 10879
imp 10880 89
imp 10865 10881
imp 808 10882
all 10883
imp 102 89
imp 10884 10885
imp 10886 89
imp 10887 89
imp 490 10888
imp 10889 89
spec 10874 193 1807
mp 490 1807 9228
= 341 0
imp 10893 89
all 10894
imp 10895 89
spec 181 0 1807
imp 108 808
imp 804 10898
all 10899
spec 125 51 1807
spec 10900 1 10901
spec 10899 0 10902
mp 808 10903 1807
mp 10865 10904 1807
mp 10896 10897 10905
intro 10906
dne 10907
intro 10908
intro 10909
gen 10910
mp 10884 1807 10911
mp 102 10912 5954
intro 10913
mp 10887 10892 10914
intro 10915
mp 10890 10891 10916
intro 10917
mp 10876 10877 10918
= 8 223
imp 10920 89
all 10921
imp 10922 89
imp 10923 847
imp 808 10924
all 10925
imp 1064 89
imp 10926 10927
imp 10928 89
imp 10929 89
imp 808 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
* 5 168
= 341 10936
imp 10937 89
all 10938
imp 10939 89
* 17 246
= 59 10941
imp 10942 89
all 10943
imp 10944 89
imp 10848 10945
imp 808 10946
all 10947
= 113 10936
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 10948 10953
imp 10954 89
imp 10955 89
imp 10940 10956
imp 10957 89
spec 10933 10515 1807
= 341 168
imp 10960 89
all 10961
imp 10962 89
spec 815 1 1807
spec 814 6 10964
mp 808 10965 1807
spec 490 5 1807
mp 10963 10966 10967
mp 10940 1807 10968
= 1 168
imp 10970 89
= 70 112
imp 10972 89
all 10973
imp 10974 89
= 70 148
imp 10976 89
all 10977
imp 10978 89
imp 10975 10979
spec 828 1 1807
spec 827 5 10981
spec 10980 168 10982
imp 888 936
imp 808 10984
spec 10985 1 1807
mp 808 10986 1807
spec 830 17 8531
spec 209 168 8529
mp 10848 10989 1807
mp 10971 10990 1807
mp 263 10988 10991
mp 843 10987 10992
mp 847 10983 10993
mp 10945 1807 10994
intro 10995
= 64 10936
spec 10943 5 1807
= 8655 10941
subst 8547 1 168 1807 8549
* 1 246
= 251 11001
spec 66 168 1807
spec 11002 5 11003
subst 10999 168 1 11000 11004
mp 10997 10998 11005
intro 11006
mp 10945 1807 11007
intro 11008
mp 10971 10996 11009
intro 11010
dne 11011
intro 11012
intro 11013
gen 11014
mp 10948 1807 11015
= 8 10936
imp 11017 89
all 11018
imp 11019 89
spec 5025 1 5026
spec 6132 10515 11021
mp 121 11022 1807
spec 838 1 1807
spec 837 6 11024
mp 10963 11025 10967
mp 11020 11023 11026
mp 10952 11016 11027
intro 11028
mp 10955 10969 11029
intro 11030
mp 10958 10959 11031
intro 11032
intro 11033
mp 121 1807 1807
intro 11035
intro 11036
mp 852 1807 11037
intro 11038
dne 11039
mp 121 11034 11040
intro 11041
mp 850 1807 1807
intro 11043
intro 11044
mp 852 1807 11045
intro 11046
dne 11047
mp 850 11042 11048
intro 11049
mp 853 1807 1807
intro 11051
intro 11052
mp 855 1807 11053
intro 11054
dne 11055
mp 853 11050 11056
intro 11057
mp 855 1807 5199
intro 11059
dne 11060
mp 808 11058 11061
intro 11062
mp 856 11063 1807
mp 10935 1807 11064
intro 11065
gen 11066
mp 858 1807 11067
intro 11068
dne 11069
intro 11070
gen 11071
mp 10861 10919 11072
gen 11073
mp 861 10844 11074
intro 11075
+ 6679 1
= 11077 69
imp 11078 89
all 11079
imp 11080 89
= 25 6679
imp 11082 89
all 11083
imp 11084 89
= 113 7520
imp 11086 89
all 11087
imp 11088 89
+ 7520 1
= 11090 5
imp 11091 89
all 11092
imp 11093 89
imp 11094 121
imp 11089 11095
spec 6133 6676 6134
spec 11096 59 11097
= 5 6676
imp 5677 121
spec 110 5 1807
spec 11100 6676 11101
= 1 6679
refl 6676
law 11104
subst 11103 6676 5 6702 11105
mp 11099 11102 11106
mp 11085 11098 11107
= 11090 148
imp 11109 89
all 11110
imp 11111 89
imp 808 11112
imp 8338 11113
= 147 7531
imp 11115 89
all 11116
imp 11117 89
imp 108 11118
imp 6183 11119
all 11120
= 1972 112
imp 11122 89
all 11123
imp 11124 89
* 225 17
+ 11126 1
= 11127 148
imp 11128 89
all 11129
imp 11130 89
imp 108 11131
imp 11125 11132
all 11133
all 11134
spec 157 5 1807
spec 11135 5 11136
spec 11121 51 11137
spec 11114 1 11138
mp 5234 11139 5236
mp 808 11140 1807
mp 11081 11108 11141
intro 11142
gen 11143
gen 11144
mp 839 11076 11145
intro 11146
+ 9265 1
= 11148 9263
imp 11149 89
all 11150
imp 11151 89
= 7399 18
imp 11153 89
all 11154
imp 11155 89
imp 11156 6130
all 11157
spec 166 5 1807
spec 11158 1 11159
spec 164 51 11160
= 169 9263
imp 11162 89
all 11163
imp 11164 89
= 11148 168
imp 11166 89
all 11167
imp 11168 89
+ 1851 1
= 11170 246
imp 11171 89
all 11172
imp 11173 89
= 11170 5
imp 11175 89
all 11176
imp 11177 89
imp 5299 11178
imp 11174 11179
+ 1852 1
= 11181 17
imp 11182 89
all 11183
imp 11184 89
= 11181 5
imp 11186 89
all 11187
imp 11188 89
imp 108 11189
imp 11185 11190
all 11191
spec 125 9263 1807
spec 11192 6 11193
spec 11180 9295 11194
= 9263 6
imp 9267 11178
spec 110 9263 1807
spec 11197 6 11198
refl 6
law 11200
subst 10970 6 1931 9284 11201
subst 9267 1931 6 11202 9264
mp 11196 11199 11203
mp 11169 11195 11204
= 7 9263
imp 11206 89
all 11207
imp 11208 89
= 419 168
imp 11210 89
all 11211
imp 11212 89
imp 186 5299
imp 11213 11214
spec 5308 193 5309
spec 11215 9295 11216
mp 173 11217 1807
= 193 9295
imp 9294 186
spec 110 193 1807
spec 11220 9295 11221
subst 9298 9295 341 9297 9312
subst 9294 341 9295 11223 9314
mp 11219 11222 11224
mp 11209 11218 11225
mp 11165 11205 11226
mp 11152 11161 11227
intro 11228
gen 11229
gen 11230
mp 832 11147 11231
intro 11232
= 7178 873
imp 11234 89
all 11235
imp 11236 89
* 112 64
= 11238 69
spec 11235 64 1807
* 127 7331
= 11241 1
* 817 5
* 7531 17
= 11244 8655
refl 11243
law 11246
subst 11245 817 17 1807 11247
= 1 11244
spec 8020 1 8021
spec 7566 5 11250
subst 11249 11243 11238 11251 11247
subst 11242 11243 69 11248 11252
mp 11239 11240 11253
intro 11254
mp 11237 1807 11255
intro 11256
gen 11257
mp 820 1807 11258
intro 11259
dne 11260
intro 11261
gen 11262
gen 11263
gen 11264
mp 829 11233 11265
intro 11266
+ 8823 1
= 11268 69
imp 11269 89
all 11270
imp 11271 89
= 341 8823
imp 11273 89
all 11274
imp 11275 89
= 11268 5
imp 11277 89
all 11278
imp 11279 89
imp 11280 808
imp 11276 11281
spec 10900 8823 10901
spec 11282 59 11283
= 51 8823
= 51 1
imp 11286 808
spec 110 51 1807
spec 11287 8823 11288
= 1 8823
refl 8823
law 11291
subst 11290 8823 51 8838 11292
mp 11285 11289 11293
mp 11276 11284 11294
= 11268 148
imp 11296 89
all 11297
imp 11298 89
imp 808 11299
imp 998 11300
= 6202 7531
imp 11302 89
all 11303
imp 11304 89
imp 108 11305
imp 884 11306
all 11307
spec 6217 5 6218
spec 11308 51 11309
spec 11301 1 11310
mp 804 11311 1807
mp 808 11312 1807
mp 11272 11295 11313
intro 11314
intro 11315
gen 11316
gen 11317
mp 816 11267 11318
intro 11319
spec 798 1 1807
mp 724 1807 1807
intro 11322
intro 11323
mp 797 11321 11324
intro 11325
dne 11326
gen 11327
mp 800 11320 11328
intro 11329
= 224 1236
imp 11331 89
all 11332
imp 11333 89
+ 1241 127
= 17 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 11334 11340
imp 11341 89
imp 11342 89
imp 1230 11343
imp 11344 89
imp 11345 89
imp 373 11346
imp 11347 89
imp 11348 89
imp 356 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
= 419 1236
imp 11358 89
all 11359
imp 11360 89
+ 1241 112
= 17 11362
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
imp 11361 11367
imp 11368 89
imp 11369 89
imp 1230 11370
imp 11371 89
imp 11372 89
imp 373 11373
imp 11374 89
imp 11375 89
imp 356 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 11381 89
all 11382
imp 11383 89
imp 11384 104
imp 11357 11385
all 11386
all 11387
imp 11388 89
imp 795 11389
imp 11390 89
imp 798 11391
all 11392
= 224 343
imp 11394 89
all 11395
imp 11396 89
+ 348 127
= 17 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11397 11403
imp 11404 89
imp 11405 89
imp 418 11406
imp 11407 89
imp 11408 89
imp 373 11409
imp 11410 89
imp 11411 89
imp 356 11412
imp 11413 89
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
all 11418
imp 11419 89
imp 446 104
imp 11420 11421
all 11422
all 11423
= 224 360
imp 11425 89
all 11426
imp 11427 89
+ 365 127
= 17 11429
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
imp 11428 11434
imp 11435 89
imp 11436 89
imp 456 11437
imp 11438 89
imp 11439 89
imp 373 11440
imp 11441 89
imp 11442 89
imp 356 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 11448 89
all 11449
imp 11450 89
imp 483 104
imp 11451 11452
all 11453
all 11454
imp 11455 89
imp 11424 11456
imp 11457 89
ind 798
spec 447 1 1807
mp 446 11460 1807
subst 8547 1 0 11461 8549
spec 447 5 1807
mp 11420 11463 1807
subst 5677 0 1 11462 11464
intro 11465
intro 11466
gen 11467
gen 11468
mp 11424 1807 11469
spec 485 1 1807
mp 483 11471 1807
subst 8547 1 51 11472 8549
spec 485 5 1807
mp 11451 11474 1807
subst 5677 51 1 11473 11475
intro 11476
intro 11477
gen 11478
gen 11479
mp 11455 11470 11480
intro 11481
mp 11458 11459 11482
mp 795 1807 1807
intro 11484
intro 11485
mp 797 1807 11486
intro 11487
dne 11488
mp 795 1807 11489
= 112 8
imp 11491 89
imp 2158 11492
imp 11493 89
imp 11494 89
imp 2469 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
all 11501
imp 2244 640
imp 11503 89
imp 11504 89
imp 2217 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11510 89
all 11511
imp 11512 89
imp 1403 11513
spec 653 17 1807
spec 11514 5 11515
mp 11357 11516 1807
= 112 17
= 224 1694
imp 11519 89
all 11520
imp 11521 89
+ 1699 127
= 17 11523
imp 11524 89
all 11525
imp 11526 89
imp 11527 89
imp 11522 11528
imp 11529 89
imp 11530 89
imp 1692 11531
imp 11532 89
imp 11533 89
imp 373 11534
imp 11535 89
imp 11536 89
imp 356 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
= 419 1733
imp 11546 89
all 11547
imp 11548 89
+ 1738 112
= 17 11550
imp 11551 89
all 11552
imp 11553 89
imp 11554 89
imp 11549 11555
imp 11556 89
imp 11557 89
imp 1731 11558
imp 11559 89
imp 11560 89
imp 373 11561
imp 11562 89
imp 11563 89
imp 356 11564
imp 11565 89
imp 11566 89
all 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
= 127 8
imp 11573 89
imp 11572 11574
imp 11575 89
imp 11576 89
imp 11545 11577
imp 11578 89
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
all 11583
= 1309 1528
imp 11585 89
all 11586
imp 11587 89
+ 1533 225
= 17 11589
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 11588 11594
imp 11595 89
imp 11596 89
imp 1525 11597
imp 11598 89
imp 11599 89
imp 373 11600
imp 11601 89
imp 11602 89
imp 356 11603
imp 11604 89
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
all 11609
imp 11610 89
= 375 3594
imp 11612 89
all 11613
imp 11614 89
imp 11615 414
all 11616
all 11617
all 11618
* 1478 5
s 11620
= 224 11621
imp 11622 89
all 11623
imp 11624 89
* 1 11621
+ 11626 127
= 17 11627
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 11625 11632
imp 11633 89
imp 11634 89
imp 11619 11635
imp 11636 89
imp 11637 89
imp 373 11638
imp 11639 89
imp 11640 89
imp 356 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 3599 414
all 11650
all 11651
all 11652
* 1517 5
s 11654
= 419 11655
imp 11656 89
all 11657
imp 11658 89
* 1 11655
+ 11660 112
= 17 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11659 11666
imp 11667 89
imp 11668 89
imp 11653 11669
imp 11670 89
imp 11671 89
imp 373 11672
imp 11673 89
imp 11674 89
imp 356 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
imp 11683 640
imp 11684 89
imp 11685 89
imp 11649 11686
imp 11687 89
imp 11688 89
all 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 1678 11694
spec 653 127 1807
spec 11695 17 11696
mp 11611 11697 1807
= 127 112
= 225 127
= 1274 1
subst 5984 127 8 1807 5986
= 3079 18
= 1569 1694
imp 11704 89
all 11705
imp 11706 89
+ 1699 567
= 17 11708
imp 11709 89
all 11710
imp 11711 89
imp 11712 89
imp 11707 11713
imp 11714 89
imp 11715 89
imp 1692 11716
imp 11717 89
imp 11718 89
imp 373 11719
imp 11720 89
imp 11721 89
imp 356 11722
imp 11723 89
imp 11724 89
all 11725
imp 11726 89
imp 11727 89
all 11728
imp 11729 89
= 4049 11621
imp 11731 89
all 11732
imp 11733 89
+ 11626 515
= 17 11735
imp 11736 89
all 11737
imp 11738 89
imp 11739 89
imp 11734 11740
imp 11741 89
imp 11742 89
imp 11619 11743
imp 11744 89
imp 11745 89
imp 373 11746
imp 11747 89
imp 11748 89
imp 356 11749
imp 11750 89
imp 11751 89
all 11752
imp 11753 89
imp 11754 89
all 11755
imp 11756 89
= 419 11621
imp 11758 89
all 11759
imp 11760 89
+ 11626 112
= 17 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
imp 11761 11767
imp 11768 89
imp 11769 89
imp 11619 11770
imp 11771 89
imp 11772 89
imp 373 11773
imp 11774 89
imp 11775 89
imp 356 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
imp 11784 5784
imp 11757 11785
= 375 3717
imp 11787 89
all 11788
imp 11789 89
imp 11790 414
all 11791
all 11792
all 11793
* 1600 5
s 11795
= 224 11796
imp 11797 89
all 11798
imp 11799 89
* 1 11796
+ 11801 127
= 17 11802
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11800 11807
imp 11808 89
imp 11809 89
imp 11794 11810
imp 11811 89
imp 11812 89
imp 373 11813
imp 11814 89
imp 11815 89
imp 356 11816
imp 11817 89
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
all 11822
imp 11823 89
= 419 11796
imp 11825 89
all 11826
imp 11827 89
+ 11801 112
= 17 11829
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 11828 11834
imp 11835 89
imp 11836 89
imp 11794 11837
imp 11838 89
imp 11839 89
imp 373 11840
imp 11841 89
imp 11842 89
imp 356 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11851 104
imp 11824 11852
all 11853
all 11854
= 375 3718
imp 11856 89
all 11857
imp 11858 89
imp 11859 414
all 11860
all 11861
all 11862
* 1639 5
s 11864
= 224 11865
imp 11866 89
all 11867
imp 11868 89
* 1 11865
+ 11870 127
= 17 11871
imp 11872 89
all 11873
imp 11874 89
imp 11875 89
imp 11869 11876
imp 11877 89
imp 11878 89
imp 11863 11879
imp 11880 89
imp 11881 89
imp 373 11882
imp 11883 89
imp 11884 89
imp 356 11885
imp 11886 89
imp 11887 89
all 11888
imp 11889 89
imp 11890 89
all 11891
imp 11892 89
= 419 11865
imp 11894 89
all 11895
imp 11896 89
+ 11870 112
= 17 11898
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
imp 11897 11903
imp 11904 89
imp 11905 89
imp 11863 11906
imp 11907 89
imp 11908 89
imp 373 11909
imp 11910 89
imp 11911 89
imp 356 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
all 11918
imp 11919 89
imp 11920 104
imp 11893 11921
all 11922
all 11923
imp 11924 89
imp 11855 11925
mp 11855 1807 1807
intro 11927
intro 11928
mp 11926 1807 11929
intro 11930
dne 11931
spec 11854 112 11932
spec 11786 5 11933
mp 11730 11934 1807
mp 11545 11935 1807
refl 112
law 11937
subst 8485 112 5 11936 11938
= 25 18
= 1309 1733
imp 11941 89
all 11942
imp 11943 89
+ 1738 225
= 17 11945
imp 11946 89
all 11947
imp 11948 89
imp 11949 89
imp 11944 11950
imp 11951 89
imp 11952 89
imp 1731 11953
imp 11954 89
imp 11955 89
imp 373 11956
imp 11957 89
imp 11958 89
imp 356 11959
imp 11960 89
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
= 1569 11655
imp 11968 89
all 11969
imp 11970 89
+ 11660 567
= 17 11972
imp 11973 89
all 11974
imp 11975 89
imp 11976 89
imp 11971 11977
imp 11978 89
imp 11979 89
imp 11653 11980
imp 11981 89
imp 11982 89
imp 373 11983
imp 11984 89
imp 11985 89
imp 356 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11683 3951
imp 11994 11995
mp 11924 1807 1807
intro 11997
intro 11998
mp 11926 1807 11999
intro 12000
dne 12001
spec 11923 17 12002
spec 11996 1 12003
mp 11967 12004 1807
mp 11572 12005 1807
subst 3999 17 1 12006 4001
refl 8
law 12008
subst 11940 1 17 12007 12009
subst 11703 5 112 11939 12010
subst 11701 8 127 11702 12011
subst 4077 3979 127 12012 1807
intro 12013
mp 11573 1807 1807
intro 12015
intro 12016
mp 11575 1807 12017
intro 12018
dne 12019
mp 11573 12014 12020
intro 12021
mp 11572 1807 1807
intro 12023
intro 12024
mp 11575 1807 12025
intro 12026
dne 12027
mp 11572 12022 12028
intro 12029
mp 11576 1807 1807
intro 12031
intro 12032
mp 11578 1807 12033
intro 12034
dne 12035
mp 11576 12030 12036
intro 12037
mp 11545 1807 1807
intro 12039
intro 12040
mp 11578 1807 12041
intro 12042
dne 12043
mp 11545 12038 12044
intro 12045
mp 11579 12046 1807
mp 11700 1807 12047
intro 12048
gen 12049
mp 11581 1807 12050
intro 12051
dne 12052
mp 11699 1807 12053
intro 12054
gen 12055
mp 11584 11698 12056
intro 12057
dne 12058
intro 12059
mp 11491 1807 1807
intro 12061
intro 12062
mp 11493 1807 12063
intro 12064
dne 12065
mp 11491 12060 12066
intro 12067
mp 2158 1807 1807
intro 12069
intro 12070
mp 11493 1807 12071
intro 12072
dne 12073
mp 2158 12068 12074
intro 12075
mp 11494 1807 1807
intro 12077
intro 12078
mp 11496 1807 12079
intro 12080
dne 12081
mp 11494 12076 12082
intro 12083
mp 2469 1807 1807
intro 12085
intro 12086
mp 11496 1807 12087
intro 12088
dne 12089
mp 2469 12084 12090
intro 12091
mp 11497 12092 1807
mp 11518 1807 12093
intro 12094
gen 12095
mp 11499 1807 12096
intro 12097
dne 12098
mp 37 1807 12099
intro 12100
gen 12101
mp 11502 11517 12102
intro 12103
dne 12104
intro 12105
intro 12106
gen 12107
gen 12108
mp 11388 11490 12109
intro 12110
intro 12111
gen 12112
mp 11393 11483 12113
mp 799 11330 12114
intro 12115
imp 11502 89
imp 2244 11574
imp 12118 89
imp 12119 89
imp 2217 12120
imp 12121 89
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
all 12126
imp 12127 89
= 225 8
imp 12129 89
imp 11572 12130
imp 12131 89
imp 12132 89
imp 11545 12133
imp 12134 89
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
all 12139
imp 12140 89
* 608 112
s 12142
= 7 12143
imp 12144 89
all 12145
imp 12146 89
* 1 12143
+ 12148 5
= 127 12149
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
imp 12147 12154
imp 12155 89
imp 12156 89
all 12157
imp 1173 89
all 12159
imp 12160 89
= 567 285
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 283 12166
imp 12167 89
imp 12168 89
all 12169
imp 12170 89
all 12171
spec 513 17 1807
spec 12172 5 12173
spec 12161 223 12174
= 567 8
imp 12176 89
imp 11683 12177
imp 12178 89
imp 12179 89
imp 11649 12180
imp 12181 89
imp 12182 89
all 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
= 225 25
imp 12189 89
imp 11572 12190
imp 12191 89
imp 12192 89
imp 1722 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
spec 12186 5 1807
spec 12196 1 1807
= 225 349
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 347 12205
imp 12206 89
= 225 366
imp 12208 89
all 12209
imp 12210 89
imp 12211 89
imp 364 12212
imp 12213 89
= 655 314
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
imp 312 12219
imp 12220 89
= 655 387
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 385 12226
imp 12227 89
= 655 405
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
imp 403 12233
imp 12234 89
imp 12228 12235
imp 12221 12236
imp 1443 12237
all 12238
all 12239
all 12240
= 225 2353
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 2352 12246
imp 12247 89
imp 12248 89
imp 12241 12249
imp 12250 89
imp 12251 89
imp 12214 12252
imp 12253 89
imp 12254 89
imp 12207 12255
imp 12256 89
imp 12257 89
all 12258
imp 12259 89
spec 2215 112 1807
s 6165
= 341 12262
imp 12263 89
all 12264
imp 12265 89
* 1 12262
+ 12267 0
= 127 12268
imp 12269 89
all 12270
imp 12271 89
imp 12272 89
imp 12266 12273
imp 12274 89
* 357 112
s 12276
= 358 12277
imp 12278 89
all 12279
imp 12280 89
* 1 12277
+ 12282 51
= 127 12283
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 12281 12288
imp 12289 89
= 169 5072
imp 12291 89
all 12292
imp 12293 89
+ 5077 17
= 515 12295
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
imp 12294 12300
imp 12301 89
* 374 567
s 12303
= 7 12304
imp 12305 89
all 12306
imp 12307 89
* 1 12304
+ 12309 5
= 515 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12308 12315
imp 12316 89
* 397 567
s 12318
= 396 12319
imp 12320 89
all 12321
imp 12322 89
* 1 12319
+ 12324 18
= 515 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12323 12330
imp 12331 89
imp 12317 12332
imp 12302 12333
imp 562 12334
all 12335
all 12336
all 12337
* 568 112
s 12339
= 169 12340
imp 12341 89
all 12342
imp 12343 89
* 1 12340
+ 12345 17
= 127 12346
imp 12347 89
all 12348
imp 12349 89
imp 12350 89
imp 12344 12351
imp 12352 89
imp 12353 89
imp 12338 12354
imp 12355 89
imp 12356 89
imp 12290 12357
imp 12358 89
imp 12359 89
imp 12275 12360
imp 12361 89
spec 12258 17 1807
mp 12275 1807 1807
mp 12290 1807 1807
= 2826 1517
imp 12366 89
all 12367
imp 12368 89
= 419 5563
imp 12370 89
all 12371
imp 12372 89
+ 5568 112
= 655 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12373 12379
imp 12380 89
* 526 515
s 12382
= 7 12383
imp 12384 89
all 12385
imp 12386 89
* 1 12383
+ 12388 5
= 655 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12387 12394
imp 12395 89
* 527 515
s 12397
= 2862 12398
imp 12399 89
all 12400
imp 12401 89
* 1 12398
+ 12403 135
= 655 12404
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 12402 12409
imp 12410 89
imp 12396 12411
imp 12381 12412
imp 12369 12413
= 2881 1639
imp 12415 89
all 12416
imp 12417 89
= 169 9359
imp 12419 89
all 12420
imp 12421 89
* 1 9359
+ 12423 17
= 558 12424
imp 12425 89
all 12426
imp 12427 89
imp 12428 89
imp 12422 12429
imp 12430 89
* 734 655
s 12432
= 7 12433
imp 12434 89
all 12435
imp 12436 89
* 1 12433
+ 12438 5
= 558 12439
imp 12440 89
all 12441
imp 12442 89
imp 12443 89
imp 12437 12444
imp 12445 89
* 1234 655
s 12447
= 396 12448
imp 12449 89
all 12450
imp 12451 89
* 1 12448
+ 12453 18
= 558 12454
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
imp 12452 12459
imp 12460 89
imp 12446 12461
imp 12431 12462
imp 12418 12463
all 12464
* 374 558
s 12466
= 7 12467
imp 12468 89
all 12469
imp 12470 89
* 1 12467
+ 12472 5
= 1439 12473
imp 12474 89
all 12475
imp 12476 89
imp 12477 89
imp 12471 12478
imp 12479 89
* 397 558
s 12481
= 396 12482
imp 12483 89
all 12484
imp 12485 89
* 1 12482
+ 12487 18
= 1439 12488
imp 12489 89
all 12490
imp 12491 89
imp 12492 89
imp 12486 12493
imp 12494 89
imp 12480 12495
imp 6339 12496
imp 1766 12497
all 12498
all 12499
spec 12500 17 1807
spec 12465 5 12501
spec 12414 1 12502
= 2997 1364
imp 12504 89
all 12505
imp 12506 89
= 2826 1439
imp 12508 89
all 12509
imp 12510 89
+ 1439 1
= 12512 5
imp 12513 89
all 12514
imp 12515 89
imp 12516 3005
imp 12511 12517
spec 3018 655 3020
spec 12518 1222 12519
mp 562 12520 1807
= 4277 1364
imp 12522 89
all 12523
imp 12524 89
= 2997 599
imp 12526 89
all 12527
imp 12528 89
= 12512 1478
imp 12530 89
all 12531
imp 12532 89
= 4165 5
imp 12534 89
all 12535
imp 12536 89
imp 12537 12516
imp 12533 12538
+ 1560 1
= 12540 17
imp 12541 89
all 12542
imp 12543 89
= 12540 5
imp 12545 89
all 12546
imp 12547 89
imp 108 12548
imp 12544 12549
all 12550
spec 125 655 1807
spec 12551 725 12552
spec 12539 1222 12553
spec 102 655 1807
mp 12529 12554 12555
= 4277 599
imp 12557 89
all 12558
imp 12559 89
imp 12537 12537
imp 4197 12561
= 4170 17
imp 12563 89
all 12564
imp 12565 89
imp 108 4205
imp 12566 12567
all 12568
spec 125 725 1807
spec 12569 725 12570
spec 12562 1222 12571
spec 92 725 1807
mp 12560 12572 12573
spec 102 725 1807
mp 12525 12574 12575
mp 12525 12556 12576
mp 12507 12521 12577
mp 1368 12503 12578
mp 12302 12579 1807
mp 12317 12580 1807
intro 12581
intro 12582
intro 12583
gen 12584
gen 12585
gen 12586
mp 12338 1807 12587
mp 12353 12588 1807
intro 12589
mp 12356 12365 12590
intro 12591
mp 12359 12364 12592
intro 12593
mp 12362 12363 12594
intro 12595
mp 12260 12261 12596
intro 12597
mp 2217 1807 12598
imp 1482 12237
all 12600
all 12601
all 12602
= 169 1488
imp 12604 89
all 12605
imp 12606 89
+ 1493 17
= 225 12608
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
imp 12607 12613
imp 12614 89
imp 12615 89
imp 12603 12616
imp 12617 89
imp 12618 89
imp 12214 12619
imp 12620 89
imp 12621 89
imp 12207 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
spec 2242 112 1807
imp 603 12334
all 12629
all 12630
all 12631
imp 12632 12157
imp 12633 89
imp 12634 89
imp 12290 12635
imp 12636 89
imp 12637 89
imp 12275 12638
imp 12639 89
spec 12625 17 1807
= 2826 1478
imp 12642 89
all 12643
imp 12644 89
imp 12537 3005
imp 12645 12646
spec 3018 725 3020
spec 12647 1222 12648
mp 603 12649 1807
mp 12525 12650 12575
mp 1368 12503 12651
mp 12302 12652 1807
mp 12317 12653 1807
intro 12654
intro 12655
intro 12656
gen 12657
gen 12658
gen 12659
mp 12632 1807 12660
mp 12156 12661 1807
intro 12662
mp 12634 12365 12663
intro 12664
mp 12637 12364 12665
intro 12666
mp 12640 12641 12667
intro 12668
mp 12627 12628 12669
intro 12670
mp 2244 1807 12671
* 1373 112
s 12673
= 396 12674
imp 12675 89
all 12676
imp 12677 89
* 1 12674
+ 12679 18
= 127 12680
imp 12681 89
all 12682
imp 12683 89
imp 12684 89
imp 12678 12685
imp 12686 89
= 1309 12674
imp 12688 89
all 12689
imp 12690 89
+ 12679 225
= 127 12692
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
imp 12691 12697
imp 12698 89
* 1526 127
s 12700
= 1569 12701
imp 12702 89
all 12703
imp 12704 89
* 1 12701
+ 12706 567
= 225 12707
imp 12708 89
all 12709
imp 12710 89
imp 12711 89
imp 12705 12712
imp 12713 89
= 7 12701
imp 12715 89
all 12716
imp 12717 89
+ 12706 5
= 225 12719
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 12718 12724
imp 12725 89
= 225 1
imp 12726 12727
imp 12714 12728
* 1648 225
s 12730
= 169 12731
imp 12732 89
all 12733
imp 12734 89
* 1 12731
+ 12736 17
= 567 12737
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
imp 12735 12742
imp 12743 89
= 7 12731
imp 12745 89
all 12746
imp 12747 89
+ 12736 5
= 567 12749
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 12748 12754
imp 12755 89
imp 12756 104
imp 12744 12757
all 12758
imp 5344 104
imp 12302 12760
all 12761
all 12762
= 655 326
imp 12764 89
all 12765
imp 12766 89
imp 12767 89
imp 325 12768
imp 12769 89
imp 12770 104
imp 12221 12771
all 12772
all 12773
all 12774
spec 339 112 1807
spec 12775 17 12776
spec 12763 734 12777
spec 12759 127 12778
spec 12729 8 12779
mp 12699 12780 1807
+ 608 1
= 12782 608
imp 12783 89
all 12784
imp 12785 89
+ 517 1
= 12787 517
imp 12788 89
all 12789
imp 12790 89
* 516 127
s 12792
= 419 12793
imp 12794 89
all 12795
imp 12796 89
* 1 12793
+ 12798 112
= 225 12799
imp 12800 89
all 12801
imp 12802 89
imp 12803 89
imp 12797 12804
imp 12805 89
* 517 127
s 12807
= 7 12808
imp 12809 89
all 12810
imp 12811 89
* 1 12808
+ 12813 5
= 225 12814
imp 12815 89
all 12816
imp 12817 89
imp 12818 89
imp 12812 12819
imp 12820 89
= 2862 12701
imp 12822 89
all 12823
imp 12824 89
+ 12706 135
= 225 12826
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 12825 12831
imp 12832 89
imp 12821 12833
imp 12806 12834
imp 12791 12835
+ 1222 1
= 12837 1222
imp 12838 89
all 12839
imp 12840 89
* 725 225
s 12842
= 169 12843
imp 12844 89
all 12845
imp 12846 89
* 1 12843
+ 12848 17
= 567 12849
imp 12850 89
all 12851
imp 12852 89
imp 12853 89
imp 12847 12854
imp 12855 89
* 1222 225
s 12857
= 7 12858
imp 12859 89
all 12860
imp 12861 89
* 1 12858
+ 12863 5
= 567 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 12862 12869
imp 12870 89
= 396 12731
imp 12872 89
all 12873
imp 12874 89
+ 12736 18
= 567 12876
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 12875 12881
imp 12882 89
imp 12871 12883
imp 12856 12884
imp 12841 12885
all 12886
imp 1368 12334
all 12888
all 12889
spec 12890 225 1807
spec 12887 5 12891
spec 12836 1 12892
spec 92 734 1807
mp 12786 12893 12894
mp 12353 12895 1807
mp 12156 12896 1807
mp 12687 12781 12897
mp 11573 12672 12898
intro 12899
mp 12119 12599 12900
intro 12901
mp 12122 12200 12902
intro 12903
mp 12198 12199 12904
intro 12905
mp 12188 1807 12906
intro 12907
gen 12908
mp 12158 12175 12909
intro 12910
dne 12911
mp 12141 1807 12912
intro 12913
gen 12914
mp 2618 2632 12915
intro 12916
dne 12917
intro 12918
mp 542 1807 1807
intro 12920
intro 12921
mp 544 1807 12922
intro 12923
dne 12924
mp 542 12919 12925
intro 12926
mp 525 1807 1807
intro 12928
intro 12929
mp 544 1807 12930
intro 12931
dne 12932
mp 525 12927 12933
intro 12934
mp 545 1807 1807
intro 12936
intro 12937
mp 547 1807 12938
intro 12939
dne 12940
mp 545 12935 12941
intro 12942
mp 547 1807 4510
intro 12944
dne 12945
mp 373 12943 12946
intro 12947
mp 548 1807 1807
intro 12949
intro 12950
mp 550 1807 12951
intro 12952
dne 12953
mp 548 12948 12954
intro 12955
mp 550 1807 4526
intro 12957
dne 12958
mp 356 12956 12959
intro 12960
mp 551 12961 1807
mp 12128 1807 12962
intro 12963
gen 12964
mp 553 1807 12965
intro 12966
dne 12967
mp 12117 1807 12968
intro 12969
gen 12970
mp 556 1807 12971
intro 12972
dne 12973
intro 12974
gen 12975
gen 12976
mp 654 12116 12977
intro 12978
imp 301 89
all 12980
+ 975 5
= 12982 17
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 325 12987
imp 12988 89
imp 12989 89
all 12990
imp 12991 89
* 193 5
spec 502 12993 1807
spec 12992 17 12994
imp 333 89
all 12996
imp 12997 89
spec 12996 1 1807
= 12982 225
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 325 13004
imp 13005 89
imp 13006 333
* 901 1
+ 13008 5
= 13009 567
imp 13010 89
all 13011
imp 13012 89
imp 13013 89
imp 4884 13014
imp 13015 89
imp 13016 5274
all 13017
= 294 515
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 283 13023
imp 13024 89
= 515 285
imp 13026 89
all 13027
imp 13028 89
imp 13029 89
imp 283 13030
imp 13031 89
imp 13025 13032
all 13033
all 13034
spec 507 112 1807
spec 13035 17 13036
spec 13018 5 13037
spec 13007 1 13038
mp 301 13039 1807
mp 292 12999 13040
intro 13041
mp 12998 1807 13042
intro 13043
gen 13044
mp 12981 12995 13045
intro 13046
dne 13047
gen 13048
gen 13049
gen 13050
mp 514 12979 13051
intro 13052
mp 283 1807 1807
intro 13054
intro 13055
mp 300 1807 13056
intro 13057
dne 13058
mp 283 1807 13059
mp 298 1807 1807
intro 13061
intro 13062
mp 300 1807 13063
intro 13064
dne 13065
spec 316 1 1807
+ 6067 17
= 13068 42
= 975 313
spec 66 279 1807
spec 13070 1 13071
refl 294
law 13073
subst 13069 293 284 13072 13074
= 1 13068
subst 13076 294 127 1807 13074
subst 12727 294 285 13075 13077
mp 286 13067 13078
intro 13079
mp 318 1807 13080
intro 13081
gen 13082
mp 297 13066 13083
intro 13084
dne 13085
mp 289 13060 13086
intro 13087
intro 13088
gen 13089
gen 13090
gen 13091
gen 13092
mp 508 13053 13093
intro 13094
= 264 168
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 263 13100
imp 13101 89
imp 13102 89
all 13103
imp 13104 89
imp 501 13105
all 13106
= 7 168
imp 13108 89
all 13109
imp 13110 89
+ 10052 5
= 13112 0
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 13111 13117
imp 13118 89
imp 13119 89
all 13120
imp 13121 89
ind 501
+ 58 0
= 13124 0
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
imp 490 13129
imp 13130 89
spec 13120 0 1807
* 193 0
+ 13133 0
= 13134 0
spec 13126 0 1807
* 6 0
+ 13137 0
= 13138 1
mul0 193
law 13140
add0 13133
law 13142
subst 13139 13133 0 13141 13143
mp 13135 13136 13144
intro 13145
mp 13128 10892 13146
intro 13147
mp 13131 13132 13148
intro 13149
mp 13122 13123 13150
+ 234 5
= 13152 246
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 8316 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
mp 495 1807 1807
intro 13163
intro 13164
mp 497 1807 13165
intro 13166
dne 13167
+ 9442 5
= 13169 223
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 8407 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
= 6 246
imp 13180 89
+ 3019 1
= 13182 223
imp 13183 89
all 13184
imp 13185 89
+ 234 168
= 13187 246
imp 13188 89
all 13189
imp 13190 89
imp 13191 89
imp 13186 13192
imp 13193 89
spec 13177 6 1807
imp 9262 89
= 375 5
imp 13197 89
all 13198
imp 13199 89
imp 13196 13200
imp 5299 13201
spec 210 6 1807
spec 13202 246 13203
mp 5242 13204 1807
mp 13181 13205 1807
mp 13186 1807 13206
+ 251 6
= 13208 168
spec 13189 1 1807
+ 231 168
= 13211 1
s 264
+ 231 17
s 13214
= 13215 193
refl 13213
law 13217
subst 13216 264 17 1807 13218
addS 251 5
law 13220
subst 13212 13213 168 13219 13221
mp 13209 13210 13222
intro 13223
mp 13191 13207 13224
intro 13225
mp 13194 13195 13226
intro 13227
mp 13179 1807 13228
intro 13229
+ 234 0
= 13231 246
imp 13232 89
all 13233
imp 13234 89
imp 13235 89
imp 6191 13236
imp 13237 89
spec 13177 0 1807
spec 490 112 1807
mp 6191 1807 13240
* 246 193
+ 13242 0
= 13243 168
spec 13233 193 1807
* 223 6
+ 13246 0
= 13247 1
+ 251 246
+ 231 223
= 13250 1
+ 64 1
+ 64 168
= 13252 13253
subst 10970 6 246 1807 11201
subst 1855 246 6 13255 1880
+ 58 6
refl 13257
law 13258
subst 13254 6 246 13256 13259
subst 13251 13208 168 13222 13260
mulS 246 1
law 13262
add0 13242
law 13264
subst 13248 13242 13249 13263 13265
subst 13248 13249 168 13261 13266
mp 13244 13245 13267
intro 13268
mp 13235 13241 13269
intro 13270
mp 13238 13239 13271
intro 13272
mp 13179 1807 13273
intro 13274
mp 13181 13230 13275
intro 13276
dne 13277
mp 13179 1807 13278
intro 13279
gen 13280
mp 494 13168 13281
intro 13282
dne 13283
intro 13284
mp 263 1807 1807
intro 13286
intro 13287
mp 497 1807 13288
intro 13289
dne 13290
mp 263 13285 13291
mp 13162 1807 13292
intro 13293
gen 13294
mp 500 1807 13295
intro 13296
dne 13297
intro 13298
gen 13299
mp 13107 13151 13300
gen 13301
mp 503 13095 13302
intro 13303
imp 97 490
spec 175 0 1807
spec 13305 1 13306
mp 97 13307 8298
gen 13308
mp 491 13304 13309
intro 13310
= 5 51
= 17 51
= 224 2752
imp 13314 89
all 13315
imp 13316 89
+ 2757 127
= 112 13318
imp 13319 89
all 13320
imp 13321 89
imp 13322 89
imp 13317 13323
imp 13324 89
imp 3349 3951
imp 13325 13326
= 169 12277
imp 13328 89
all 13329
imp 13330 89
+ 12282 17
= 127 13332
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 13331 13337
imp 13338 89
= 7 12277
imp 13340 89
all 13341
imp 13342 89
+ 12282 5
= 127 13344
imp 13345 89
all 13346
imp 13347 89
imp 13348 89
imp 13343 13349
imp 13350 89
imp 13351 104
imp 13339 13352
all 13353
= 567 326
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 325 13359
imp 13360 89
imp 13361 104
imp 3200 13362
all 13363
all 13364
all 13365
spec 339 5 1807
spec 13366 1 13367
spec 337 51 13368
spec 13354 17 13369
spec 13327 51 13370
mp 468 13371 1807
mp 373 13372 1807
intro 13373
mp 468 1807 1807
intro 13375
intro 13376
mp 470 1807 13377
intro 13378
dne 13379
mp 468 13374 13380
intro 13381
mp 456 1807 1807
intro 13383
intro 13384
mp 470 1807 13385
intro 13386
dne 13387
mp 456 13382 13388
intro 13389
mp 471 1807 1807
intro 13391
intro 13392
mp 473 1807 13393
intro 13394
dne 13395
mp 471 13390 13396
intro 13397
mp 473 1807 4510
intro 13399
dne 13400
mp 373 13398 13401
intro 13402
mp 474 1807 1807
intro 13404
intro 13405
mp 476 1807 13406
intro 13407
dne 13408
mp 474 13403 13409
intro 13410
mp 476 1807 4526
intro 13412
dne 13413
mp 356 13411 13414
intro 13415
mp 477 13416 1807
mp 13313 1807 13417
intro 13418
gen 13419
mp 479 1807 13420
intro 13421
dne 13422
mp 13312 1807 13423
intro 13424
gen 13425
mp 482 1807 13426
intro 13427
dne 13428
intro 13429
gen 13430
mp 486 13311 13431
intro 13432
= 5 0
= 17 0
= 224 2737
imp 13436 89
all 13437
imp 13438 89
+ 2742 127
= 112 13440
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 13439 13445
imp 13446 89
imp 3291 3951
imp 13447 13448
= 169 12262
imp 13450 89
all 13451
imp 13452 89
+ 12267 17
= 127 13454
imp 13455 89
all 13456
imp 13457 89
imp 13458 89
imp 13453 13459
imp 13460 89
= 7 12262
imp 13462 89
all 13463
imp 13464 89
+ 12267 5
= 127 13466
imp 13467 89
all 13468
imp 13469 89
imp 13470 89
imp 13465 13471
imp 13472 89
imp 13473 104
imp 13461 13474
all 13475
spec 337 0 13368
spec 13476 17 13477
spec 13449 0 13478
mp 431 13479 1807
mp 356 13480 1807
intro 13481
mp 431 1807 1807
intro 13483
intro 13484
mp 433 1807 13485
intro 13486
dne 13487
mp 431 13482 13488
intro 13489
mp 418 1807 1807
intro 13491
intro 13492
mp 433 1807 13493
intro 13494
dne 13495
mp 418 13490 13496
intro 13497
mp 434 1807 1807
intro 13499
intro 13500
mp 436 1807 13501
intro 13502
dne 13503
mp 434 13498 13504
intro 13505
mp 436 1807 4510
intro 13507
dne 13508
mp 373 13506 13509
intro 13510
mp 437 1807 1807
intro 13512
intro 13513
mp 439 1807 13514
intro 13515
dne 13516
mp 437 13511 13517
intro 13518
mp 439 1807 4526
intro 13520
dne 13521
mp 356 13519 13522
intro 13523
mp 440 13524 1807
mp 13435 1807 13525
intro 13526
gen 13527
mp 442 1807 13528
intro 13529
dne 13530
mp 13434 1807 13531
intro 13532
gen 13533
mp 445 1807 13534
intro 13535
dne 13536
intro 13537
gen 13538
mp 448 13433 13539
intro 13540
+ 975 17
= 13542 225
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 312 13547
imp 13548 89
+ 6244 112
= 13550 567
imp 13551 89
all 13552
imp 13553 89
imp 13554 89
imp 6048 13555
imp 13556 89
+ 6244 5
= 13558 567
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
imp 3692 13563
imp 13564 89
imp 13565 5677
imp 13557 13566
+ 6256 17
= 13568 515
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 5412 13573
imp 13574 89
= 7 5408
imp 13576 89
all 13577
imp 13578 89
+ 6256 5
= 13580 515
imp 13581 89
all 13582
imp 13583 89
imp 13584 89
imp 13579 13585
imp 13586 89
imp 13587 104
imp 13575 13588
all 13589
= 252 655
imp 13591 89
all 13592
imp 13593 89
imp 13594 89
imp 250 13595
imp 13596 89
= 264 655
imp 13598 89
all 13599
imp 13600 89
imp 13601 89
imp 263 13602
imp 13603 89
imp 13604 104
imp 13597 13605
all 13606
all 13607
spec 276 127 1807
spec 13608 278 13609
spec 13590 5 13610
spec 13567 1 13611
imp 3701 13565
+ 6278 5
= 13614 515
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 1022 13619
imp 13620 89
imp 1031 13621
all 13622
= 655 285
imp 13624 89
all 13625
imp 13626 89
imp 13627 89
imp 283 13628
imp 13629 89
= 294 655
imp 13631 89
all 13632
imp 13633 89
imp 13634 89
imp 283 13635
imp 13636 89
imp 13630 13637
all 13638
all 13639
spec 305 127 1807
spec 13640 112 13641
spec 13623 17 13642
spec 13613 5 13643
mp 321 13644 1807
mp 13549 13612 13645
spec 13613 1 13643
mp 333 13647 1807
mp 13006 13646 13648
intro 13649
intro 13650
gen 13651
gen 13652
gen 13653
gen 13654
gen 13655
mp 340 13541 13656
intro 13657
mp 291 1807 13056
intro 13659
dne 13660
mp 283 1807 13661
spec 13544 1 1807
= 13068 1
subst 13664 285 127 5987 13075
mp 295 13663 13665
intro 13666
mp 13546 1807 13667
intro 13668
gen 13669
mp 288 5977 13670
intro 13671
dne 13672
mp 298 13662 13673
intro 13674
intro 13675
gen 13676
gen 13677
gen 13678
gen 13679
mp 306 13658 13680
intro 13681
imp 236 89
all 13683
= 232 13214
= 1857 3079
imp 13686 11699
= 6855 13
= 225 5
imp 13688 13689
all 13690
spec 46 112 1807
spec 13691 17 13692
spec 13687 231 13693
+ 2602 127
= 13695 1
+ 9442 112
+ 2602 112
= 13697 13698
imp 843 5677
imp 121 13700
spec 214 5 1807
spec 13701 1 13702
= 419 226
imp 13704 89
all 13705
imp 13706 89
= 224 568
imp 13708 89
all 13709
imp 13710 89
+ 664 112
= 13712 567
+ 9442 127
= 13714 567
imp 13715 204
imp 13713 13716
imp 13711 13717
= 1309 516
imp 13719 89
all 13720
imp 13721 89
+ 569 127
= 13723 515
* 568 1
+ 13725 225
= 13726 515
imp 13727 204
imp 13724 13728
imp 13722 13729
all 13730
= 1569 725
imp 13732 89
all 13733
imp 13734 89
+ 1448 225
= 13736 655
* 516 1
+ 13738 17
= 13739 655
imp 13740 204
imp 13737 13741
imp 13735 13742
all 13743
all 13744
= 224 599
imp 13746 89
all 13747
imp 13748 89
+ 1570 112
= 13750 558
* 725 1
+ 13752 17
= 13753 558
imp 13754 204
imp 13751 13755
imp 13749 13756
all 13757
all 13758
all 13759
= 232 1439
= 235 1439
imp 13762 204
imp 13761 13763
imp 230 13764
all 13765
all 13766
all 13767
all 13768
spec 244 225 1807
spec 13769 127 13770
spec 13760 17 13771
spec 13745 112 13772
spec 13731 1 13773
spec 13718 5 13774
mp 13707 13775 1807
mp 236 13776 1807
mp 233 13777 1807
mp 108 13703 13778
= 1309 568
imp 13780 89
all 13781
imp 13782 89
= 13695 567
= 13697 567
imp 13785 843
imp 13784 13786
imp 13783 13787
= 1569 516
imp 13789 89
all 13790
imp 13791 89
+ 569 225
= 13793 515
+ 13725 127
= 13795 515
imp 13796 204
imp 13794 13797
imp 13792 13798
all 13799
= 4049 725
imp 13801 89
all 13802
imp 13803 89
+ 1448 567
= 13805 655
imp 13806 13741
imp 13804 13807
all 13808
all 13809
spec 13760 112 13771
spec 13810 17 13811
spec 13800 5 13812
spec 13788 1 13813
mp 230 13814 1807
mp 233 13815 1807
mp 236 13816 1807
mp 204 13779 13817
subst 5711 5 1 13818 5713
subst 8547 1 5 13819 8549
refl 13214
law 13821
subst 13699 5 1 13820 13822
= 1 13712
refl 235
law 13825
subst 13824 235 225 1807 13826
subst 4077 235 13214 13823 13827
subst 13696 225 13214 13828 1807
mp 13685 13694 13829
mp 11518 1807 13830
intro 13831
gen 13832
mp 13684 1807 13833
intro 13834
dne 13835
mp 37 1807 13836
intro 13837
gen 13838
mp 255 1807 13839
intro 13840
dne 13841
intro 13842
mp 268 1807 1807
intro 13844
intro 13845
mp 270 1807 13846
intro 13847
dne 13848
mp 268 13843 13849
intro 13850
mp 270 1807 13288
intro 13852
dne 13853
mp 263 13851 13854
intro 13855
mp 271 13856 1807
intro 13857
mp 256 1807 1807
intro 13859
intro 13860
mp 258 1807 13861
intro 13862
dne 13863
mp 256 13858 13864
intro 13865
mp 250 1807 1807
intro 13867
intro 13868
mp 258 1807 13869
intro 13870
dne 13871
mp 250 13866 13872
intro 13873
mp 259 13874 1807
intro 13875
intro 13876
gen 13877
gen 13878
gen 13879
gen 13880
mp 277 13682 13881
intro 13882
s 13695
+ 13884 1
= 13885 13695
imp 13886 89
all 13887
imp 13888 89
spec 181 232 1807
+ 13712 1
= 13891 13695
imp 13892 89
all 13893
imp 13894 89
= 13885 13712
imp 13896 89
all 13897
imp 13898 89
+ 12339 225
s 13900
+ 13901 1
* 568 17
+ 13903 127
= 13902 13904
imp 13905 89
all 13906
imp 13907 89
+ 13904 1
= 13909 5
imp 13910 89
all 13911
imp 13912 89
= 13902 5
imp 13914 89
all 13915
imp 13916 89
imp 13913 13917
imp 13908 13918
+ 12792 567
s 13920
+ 13921 1
= 13922 17
imp 13923 89
all 13924
imp 13925 89
= 13922 5
imp 13927 89
all 13928
imp 13929 89
imp 108 13930
imp 13926 13931
all 13932
s 232
spec 125 13934 1807
spec 13933 235 13935
spec 13919 232 13936
+ 2602 226
+ 13938 1
= 13939 13712
imp 13940 89
all 13941
imp 13942 89
= 13885 13938
imp 13944 89
all 13945
imp 13946 89
+ 12339 568
= 13902 13948
imp 13949 89
all 13950
imp 13951 89
+ 13948 1
= 13953 5
imp 13954 89
all 13955
imp 13956 89
imp 13957 13917
imp 13952 13958
spec 13933 13250 13935
spec 13959 235 13960
+ 2602 223
+ 13962 1
= 13963 13938
imp 13964 89
all 13965
imp 13966 89
= 13885 13962
imp 13968 89
all 13969
imp 13970 89
+ 12339 226
= 13902 13972
imp 13973 89
all 13974
imp 13975 89
+ 13972 1
= 13977 5
imp 13978 89
all 13979
imp 13980 89
imp 13981 13917
imp 13976 13982
+ 231 246
spec 13933 13984 13935
spec 13983 13250 13985
= 13934 13984
= 13884 1
imp 13988 13917
spec 110 13934 1807
spec 13989 13984 13990
= 1 13962
addS 231 112
law 13993
refl 13984
law 13995
subst 13992 13984 13934 13994 13996
mp 13987 13991 13997
mp 13971 13986 13998
+ 2602 1
= 14000 2602
imp 14001 89
all 14002
imp 14003 89
+ 12339 1
= 14005 12339
imp 14006 89
all 14007
imp 14008 89
+ 12339 5
= 13977 14010
imp 14011 89
all 14012
imp 14013 89
imp 3893 14014
imp 14009 14015
+ 12792 1
= 14017 12792
imp 14018 89
all 14019
imp 14020 89
+ 12792 17
+ 14022 1
+ 12792 5
= 14023 14024
imp 14025 89
all 14026
imp 14027 89
imp 108 14028
imp 14021 14029
all 14030
+ 12842 1
= 14032 112
imp 14033 89
all 14034
imp 14035 89
+ 12842 17
+ 14037 1
= 14038 135
imp 14039 89
all 14040
imp 14041 89
imp 108 14042
imp 14036 14043
all 14044
all 14045
spec 144 231 1807
spec 14046 231 14047
spec 14031 246 14048
spec 14016 223 14049
spec 92 231 1807
mp 14004 14050 14051
mp 230 14052 1807
mp 13967 13999 14053
mp 13947 13961 14054
+ 664 1
= 14056 13712
imp 14057 89
all 14058
imp 14059 89
= 13939 664
imp 14061 89
all 14062
imp 14063 89
= 13953 13903
imp 14065 89
all 14066
imp 14067 89
+ 13903 1
= 14069 5
imp 14070 89
all 14071
imp 14072 89
imp 14073 13957
imp 14068 14074
+ 12792 516
+ 14076 1
= 14077 17
imp 14078 89
all 14079
imp 14080 89
= 14077 5
imp 14082 89
all 14083
imp 14084 89
imp 108 14085
imp 14081 14086
all 14087
spec 125 13250 1807
spec 14088 234 14089
spec 14075 235 14090
* 226 168
+ 14092 1
= 14093 664
imp 14094 89
all 14095
imp 14096 89
= 13939 14092
imp 14098 89
all 14099
imp 14100 89
* 568 246
= 13953 14102
imp 14103 89
all 14104
imp 14105 89
+ 14102 1
= 14107 5
imp 14108 89
all 14109
imp 14110 89
imp 14111 13957
imp 14106 14112
spec 14088 13246 14089
spec 14113 234 14114
= 13250 13246
= 13938 1
imp 14117 13957
spec 110 13250 1807
spec 14118 13246 14119
= 1 14092
mulS 223 5
law 14122
refl 13246
law 14124
subst 14121 13246 13250 14123 14125
mp 14116 14120 14126
mp 14101 14115 14127
= 1309 226
imp 14129 89
all 14130
imp 14131 89
= 1569 568
imp 14133 89
all 14134
imp 14135 89
= 14107 569
imp 14137 89
all 14138
imp 14139 89
imp 5299 14140
imp 14136 14141
= 4049 516
imp 14143 89
all 14144
imp 14145 89
* 516 17
+ 14147 1
= 14148 1448
imp 14149 89
all 14150
imp 14151 89
imp 108 14152
imp 14146 14153
all 14154
+ 725 1
= 14156 112
imp 14157 89
all 14158
imp 14159 89
* 725 17
+ 14161 1
= 14162 148
imp 14163 89
all 14164
imp 14165 89
imp 108 14166
imp 14160 14167
all 14168
all 14169
spec 157 223 1807
spec 14170 223 14171
spec 14155 6 14172
spec 14142 1 14173
spec 92 223 1807
mp 14132 14174 14175
mp 186 14176 1807
mp 14097 14128 14177
mp 14064 14091 14178
= 235 235
spec 14058 17 1807
mp 14180 14181 13826
intro 14182
mp 14060 14179 14183
mp 13943 14055 14184
mp 13899 13937 14185
= 235 232
= 13712 1
imp 14188 13913
spec 110 235 1807
spec 14189 232 14190
= 1 13695
refl 232
law 14193
subst 14192 232 225 1807 14194
subst 14188 225 232 14195 1807
mp 14187 14191 14196
mp 13895 14186 14197
mp 13889 13890 14198
intro 14199
imp 204 89
spec 221 1 1807
spec 220 5 14202
mp 14201 14203 1807
mp 186 14200 14204
intro 14205
dne 14206
intro 14207
intro 14208
intro 14209
gen 14210
gen 14211
gen 14212
gen 14213
gen 14214
gen 14215
mp 245 13883 14216
intro 14217
imp 8547 89
spec 209 5 8529
imp 851 843
spec 206 5 1807
spec 14221 1 14222
mp 200 14223 1807
mp 204 14220 14224
spec 11100 1 11101
subst 8547 1 5 1807 8549
mp 104 14226 14227
mp 108 1807 14228
intro 14229
mp 14219 14225 14230
intro 14231
gen 14232
gen 14233
mp 222 14218 14234
intro 14235
spec 5308 1 5309
spec 8292 5 14237
spec 5680 1 5681
mp 108 14239 1807
mp 187 14240 1807
mp 186 14238 14241
mp 204 14242 1807
mp 5290 5291 14243
intro 14244
dne 14245
intro 14246
intro 14247
gen 14248
gen 14249
mp 215 14236 14250
intro 14251
mp 192 10830 1807
= 224 112
imp 14254 89
all 14255
imp 14256 89
spec 14255 1 1807
+ 223 5
= 14259 1
= 1 133
refl 135
law 14262
subst 14261 135 17 1807 14263
subst 3999 17 135 14264 4001
= 14259 128
+ 51 3079
+ 112 193
+ 127 6
= 1 14269
= 14269 1
+ 112 341
+ 127 1931
= 14273 1
+ 51 113
+ 51 4836
= 14276 341
spec 1858 1 1859
refl 14275
law 14279
subst 14277 113 3079 14278 14280
spec 1970 1 1977
subst 14274 14275 14267 14281 14282
= 14269 128
refl 14268
law 14285
subst 14284 193 341 9314 14286
subst 14271 14272 14267 14283 14287
subst 14270 14268 14267 14288 14286
+ 1854 1
+ 1919 5
= 14291 1
spec 1930 1 1937
subst 14292 14275 14267 14281 14293
= 14259 13
refl 419
law 14296
subst 14295 246 1854 1878 14297
subst 14260 14290 14267 14294 14298
subst 14260 14267 14268 14289 14299
subst 14266 193 5 10069 14300
subst 14260 135 17 14265 14301
mp 8287 14258 14302
intro 14303
mp 14257 1807 14304
intro 14305
gen 14306
mp 196 14253 14307
intro 14308
dne 14309
mp 8290 1807 14310
intro 14311
= 112 113
= 1 1862
refl 9270
law 14315
subst 14314 9270 17 9686 14316
subst 14313 0 1 10837 14317
subst 3951 25 5 1807 14318
mp 37 1807 14319
intro 14320
dne 14321
mp 8290 1807 14322
intro 14323
mp 192 14312 14324
intro 14325
dne 14326
mp 8290 1807 14327
intro 14328
gen 14329
mp 107 1807 14330
intro 14331
dne 14332
intro 14333
intro 14334
gen 14335
gen 14336
mp 211 14252 14337
intro 14338
imp 186 89
= 8 168
imp 14341 89
all 14342
imp 14343 89
imp 14340 14344
all 14345
imp 206 14346
all 14347
imp 97 89
imp 14349 10865
all 14350
ind 206
mp 97 1807 8298
intro 14353
dne 14354
intro 14355
gen 14356
mp 14351 14352 14357
= 25 246
imp 14359 89
all 14360
imp 14361 89
spec 175 1 1807
spec 174 17 14363
imp 10927 888
spec 14365 1 1807
imp 1064 3964
spec 175 17 1807
spec 14367 1 14368
mp 121 14369 1807
subst 3883 193 5 10069 14370
mp 8290 1807 14371
intro 14372
mp 851 14366 14373
mp 843 14364 14374
subst 10923 193 5 10069 14375
mp 14362 1807 14376
intro 14377
gen 14378
mp 196 14253 14379
intro 14380
dne 14381
mp 14344 1807 14382
intro 14383
spec 97 6 1807
subst 10848 0 1 10837 14385
mp 14344 1807 14386
intro 14387
mp 192 14384 14388
intro 14389
dne 14390
intro 14391
gen 14392
intro 14393
gen 14394
mp 14348 14358 14395
mp 207 14339 14396
intro 14397
= 193 0
imp 14399 89
= 6 193
imp 14401 89
all 14402
imp 14403 89
imp 14400 14404
imp 198 14405
all 14406
= 0 0
imp 14408 89
= 0 193
imp 14410 89
all 14411
imp 14412 89
imp 14409 14413
ind 198
refl 0
law 14416
mp 14408 1807 14417
intro 14418
dne 14419
intro 14420
mp 14414 14415 14421
= 193 193
spec 14402 1 1807
refl 193
law 14425
mp 14423 14424 14426
intro 14427
intro 14428
intro 14429
gen 14430
mp 14407 14422 14431
mp 199 14398 14432
intro 14433
mp 186 14238 1807
spec 110 1 1807
spec 109 5 14436
subst 5711 5 1 1807 5713
mp 8547 14437 14438
mp 204 14435 14439
mp 5290 5291 14440
intro 14441
intro 14442
gen 14443
gen 14444
mp 190 14434 14445
intro 14446
nz 1
law 14448
+ 5 193
= 14450 9268
+ 1 6
= 14452 9300
= 6 0
imp 14453 14454
+ 1 168
= 14456 13
= 168 5
imp 14457 14458
all 14459
spec 46 193 1807
spec 14460 0 14461
spec 14455 5 14462
+ 17 6
= 14464 1
= 1 9270
refl 9268
law 14467
subst 14466 9268 5 9274 14468
subst 9246 5 9268 14469 1807
+ 17 1931
= 14471 1
+ 17 341
= 14473 9256
spec 6931 51 6932
spec 14474 1 14475
subst 14472 1933 9243 9254 14476
= 14464 25
refl 14450
law 14479
subst 14478 193 341 9314 14480
subst 14465 8146 9243 14477 14481
subst 14465 9243 7 9289 14482
subst 14465 7 9268 14470 14483
mp 14451 14463 14484
mp 14399 14449 14485
mp 89 1807 14486
intro 14487
gen 14488
mp 179 1807 14489
intro 14490
dne 14491
intro 14492
gen 14493
mp 182 14447 14494
intro 14495
spec 11211 1 1807
+ 246 5
= 14498 193
refl 25
law 14500
subst 1679 25 5 1807 14501
subst 5711 5 25 14502 5713
= 14498 1
+ 51 42
s 25
= 1 2861
= 2861 1
+ 42 51
+ 5 112
+ 14510 51
= 14511 1
+ 1 9247
spec 8147 17 8149
+ 1 9265
+ 5 1851
= 14516 8
refl 14515
law 14518
subst 14517 9265 9247 9681 14519
+ 14510 1
= 14521 6929
spec 22 17 6626
spec 14522 51 14523
subst 14512 14515 14513 14520 14524
subst 14512 14513 14505 14514 14525
s 42
= 1 14511
+ 42 0
s 14529
+ 14510 0
s 14531
= 14532 193
add0 42
law 14534
refl 14530
law 14536
subst 14533 14529 42 14535 14537
addS 42 0
law 14539
subst 14512 14530 14527 14538 14540
refl 14509
law 14542
subst 14528 14509 14527 14541 14543
= 2861 193
spec 5032 1 5033
refl 14506
law 14547
subst 14545 25 42 14546 14548
subst 14508 14527 14509 14544 14549
subst 14508 14509 14505 14526 14550
subst 14507 14506 14505 14551 14548
+ 1854 5
= 14553 1
+ 51 135
= 14555 341
refl 9256
law 14557
subst 14556 25 42 14546 14558
= 14290 14275
spec 1935 17 1936
spec 14560 1 14561
subst 14554 9256 14505 14559 14562
= 14498 13
refl 169
law 14565
subst 14564 168 9247 9696 14566
subst 14504 9255 14505 14563 14567
subst 14504 14505 14506 14552 14568
subst 14499 25 5 14503 14569
mp 170 14497 14570
intro 14571
mp 11213 1807 14572
intro 14573
gen 14574
mp 107 1807 14575
intro 14576
dne 14577
intro 14578
gen 14579
gen 14580
mp 176 14496 14581
intro 14582
spec 130 1 1807
+ 113 5
= 14585 18
= 7399 113
= 4836 112
imp 14587 14588
= 4704 8
= 4703 5
imp 14590 14591
all 14592
spec 40 113 1807
spec 14593 17 14594
spec 14589 5 14595
+ 4836 17
= 14597 1
+ 1 14510
+ 133 5
= 1 14600
= 14600 1
+ 17 127
+ 14603 5
= 14604 1
+ 5 3079
spec 32 112 6947
+ 17 4836
= 14608 25
refl 6929
law 14610
subst 14609 113 3079 14278 14611
+ 14603 1
+ 17 128
= 14613 14614
spec 6583 112 6584
spec 14615 1 14616
subst 14605 6929 14606 14612 14617
subst 14605 14606 14599 14607 14618
= 14600 13
spec 1858 5 1859
refl 159
law 14622
subst 14620 135 14510 14621 14623
subst 14602 14521 14599 14619 14624
subst 14601 159 14599 14625 14623
+ 3079 5
+ 5 127
+ 14628 17
= 14629 1
+ 1 135
+ 5 133
= 14632 8
refl 14631
law 14634
subst 14633 135 14510 14621 14635
+ 14628 1
= 14637 7092
spec 22 112 6626
spec 14638 5 14639
subst 14630 14631 14599 14636 14640
= 14597 42
refl 14585
law 14643
subst 14642 113 3079 14278 14644
subst 14598 14627 14599 14641 14645
subst 14598 14599 159 14626 14646
subst 14598 159 18 1807 14647
mp 14586 14596 14648
mp 114 14584 14649
intro 14650
mp 132 1807 14651
intro 14652
gen 14653
mp 162 1807 14654
intro 14655
dne 14656
intro 14657
gen 14658
gen 14659
gen 14660
mp 167 14583 14661
intro 14662
* 225 112
+ 14664 1
= 14665 146
imp 14666 89
all 14667
imp 14668 89
* 567 127
+ 14670 1
= 14671 14664
imp 14672 89
all 14673
imp 14674 89
+ 7307 7178
+ 14664 14676
= 14677 146
spec 14673 14676 1807
+ 7332 64
+ 14670 14680
= 14681 7804
= 1 6466
refl 980
law 14684
subst 14683 980 127 1807 14685
subst 5984 127 980 14686 5986
* 6466 5
+ 7332 14688
+ 14670 14689
* 6466 1
= 14690 14691
= 1 4836
refl 113
law 14694
subst 14693 113 17 1807 14695
subst 3999 17 113 14696 4001
= 14690 1
+ 7307 7447
+ 6507 14699
+ 64 14700
* 980 113
* 6466 4836
= 1 14703
= 14703 1
+ 5 225
* 14706 3079
+ 17 567
* 14708 14628
= 14709 1
+ 64 7307
+ 6507 7447
+ 14711 14712
+ 7331 7332
* 127 567
+ 6526 14715
+ 14714 14716
= 14717 1
+ 7307 14712
+ 64 14719
+ 7332 14716
+ 7331 14721
= 14722 7350
+ 7332 6553
+ 6526 8687
= 14724 14725
spec 9740 6507 9741
spec 14726 7447 14727
refl 14720
law 14729
subst 14723 14719 14700 14728 14730
+ 14714 1
+ 7331 8687
= 14732 14733
spec 7467 7307 7468
spec 14734 14712 14735
subst 14718 14720 14701 14731 14736
* 5 3079
* 225 3079
+ 14738 14739
* 17 14628
* 567 14628
+ 14741 14742
= 14743 1
+ 14711 14739
+ 14714 14742
= 14746 14732
= 14742 1
+ 6840 14664
+ 7151 14670
= 14750 1
+ 6507 14664
+ 6526 14670
= 14753 6553
spec 7158 112 7159
refl 14752
law 14756
subst 14754 14664 7447 14755 14757
+ 1 14670
= 14750 14759
refl 14749
law 14761
subst 14760 6840 6507 7160 14762
subst 14751 14752 14712 14758 14763
* 567 8
+ 7151 7157
= 14765 14766
* 515 8
* 515 5
+ 14769 9884
= 14768 14770
all 14771
spec 74 225 1807
spec 14772 1 14773
spec 14767 112 14774
subst 14748 14749 14712 14764 14775
refl 14745
law 14777
subst 14747 14739 14712 14776 14778
+ 1 14742
= 14743 14780
= 14741 1
+ 59 7307
+ 69 7332
= 14784 9560
refl 14783
law 14786
subst 14785 59 64 8743 14787
spec 6693 1 6694
spec 72 112 14789
subst 14782 14783 14711 14788 14790
refl 14740
law 14792
subst 14781 14738 14711 14791 14793
subst 14744 14745 14713 14779 14794
* 14708 1
+ 70 7157
= 14796 14797
* 135 1
+ 817 59
= 14799 14800
all 14801
spec 80 5 1807
spec 14802 225 14803
spec 14798 3079 14804
subst 14710 14740 14713 14795 14805
subst 14710 14713 14701 14737 14806
* 14706 113
* 14708 4836
= 14809 14796
refl 14808
law 14811
subst 14810 113 3079 14278 14812
* 1 4836
= 14703 14814
spec 6787 5 6788
refl 14702
law 14817
subst 14815 980 14706 14816 14818
subst 14705 14808 14707 14813 14819
subst 14705 14707 14701 14807 14820
subst 14704 14702 14701 14821 14818
+ 6507 7307
+ 64 14823
+ 7447 14824
+ 6526 7332
+ 7331 14826
+ 14715 14827
= 14828 1
+ 7447 14823
+ 64 14830
+ 14715 14826
+ 7331 14832
= 14833 7350
= 14832 1
+ 7447 7307
+ 6507 14836
+ 14715 7332
+ 6526 14838
= 14839 6553
+ 14715 1
+ 1 14715
= 14841 14842
spec 15 7447 1807
spec 14843 7307 14844
refl 14837
law 14846
subst 14840 14836 14699 14845 14847
+ 14715 6553
+ 6526 14841
= 14849 14850
* 225 515
+ 14852 8
+ 14852 1
+ 5 14854
= 14853 14855
all 14856
spec 34 7447 1807
spec 14857 6507 14858
spec 14851 7307 14859
subst 14835 14837 14700 14848 14860
refl 14831
law 14862
subst 14834 14830 14700 14861 14863
+ 14715 7350
+ 7331 14841
= 14865 14866
spec 14857 64 14858
spec 14867 14823 14868
subst 14829 14831 14701 14864 14869
* 980 1
+ 7307 14871
+ 7447 14872
+ 14715 14689
= 14874 14841
= 14689 1
+ 64 6507
+ 7307 14877
+ 7331 6526
+ 7332 14879
= 14880 1
+ 7307 6507
+ 64 14882
+ 7332 6526
+ 7331 14884
= 14885 7350
spec 9561 6507 9562
refl 14883
law 14888
subst 14886 14882 14823 14887 14889
+ 7332 7350
= 14891 14733
spec 9740 64 9741
spec 14892 6507 14893
subst 14881 14883 14824 14890 14894
= 14689 8687
= 14688 1
* 14706 1
* 14708 5
= 14899 1
+ 59 6840
+ 69 7151
= 14902 1
+ 64 6840
+ 7331 7151
= 14905 7350
refl 14904
law 14907
subst 14906 6840 6507 7160 14908
= 14902 7164
refl 14901
law 14911
subst 14910 59 64 8743 14912
subst 14903 14904 14877 14909 14913
spec 14798 1 14804
subst 14900 14901 14877 14914 14915
= 14688 64
refl 14871
law 14918
subst 14917 980 14706 14816 14919
subst 14897 14898 14877 14916 14920
refl 14872
law 14922
subst 14896 14871 14877 14921 14923
subst 14876 14878 14824 14895 14924
refl 14873
law 14926
subst 14875 14872 14824 14925 14927
+ 1 14689
= 14690 14929
+ 14664 14872
refl 14931
law 14932
subst 14930 14664 7447 14755 14933
subst 14698 14873 14825 14928 14934
subst 14698 14825 14701 14870 14935
subst 14698 14701 14702 14822 14936
subst 14692 113 17 14697 14937
subst 14682 980 127 14687 14938
mp 14678 14679 14939
intro 14940
mp 14675 1807 14941
intro 14942
gen 14943
mp 116 1807 14944
intro 14945
dne 14946
mp 14669 1807 14947
intro 14948
gen 14949
mp 131 1807 14950
intro 14951
dne 14952
intro 14953
intro 14954
gen 14955
gen 14956
gen 14957
gen 14958
mp 158 14663 14959
intro 14960
+ 225 112
+ 14962 1
= 14963 133
imp 14964 89
all 14965
imp 14966 89
+ 567 127
+ 14968 1
= 14969 14962
imp 14970 89
all 14971
imp 14972 89
+ 14962 8
= 14974 133
spec 14971 8 1807
+ 14968 18
= 14977 3079
+ 6466 1
= 14977 14979
= 14977 1
+ 5 2413
+ 1 14982
+ 980 113
+ 6466 4836
= 1 14985
= 14985 1
+ 14706 3079
+ 14708 14628
= 14989 1
+ 1 2413
+ 5 14991
spec 32 2413 6947
+ 225 3079
+ 5 14994
+ 567 14628
+ 17 14996
= 14997 25
= 14996 1
+ 1 14962
+ 5 14968
= 15001 8
spec 6787 112 6788
refl 15000
law 15004
subst 15002 14962 2413 15003 15005
+ 567 8
+ 5 4766
= 15007 15008
+ 515 8
+ 5 4781
= 15010 15011
all 15012
spec 34 225 1807
spec 15013 1 15014
spec 15009 112 15015
subst 14999 15000 14991 15006 15016
refl 14995
law 15018
subst 14998 14994 14991 15017 15019
+ 14708 1
+ 17 4766
= 15021 15022
spec 6583 225 6584
spec 15023 3079 15024
subst 14990 14995 14992 15020 15025
subst 14990 14992 14983 14993 15026
+ 14706 113
+ 14708 4836
= 15029 15021
refl 15028
law 15031
subst 15030 113 3079 14278 15032
+ 1 4836
= 14985 15034
refl 14984
law 15036
subst 15035 980 14706 14816 15037
subst 14987 15028 14988 15033 15038
subst 14987 14988 14983 15027 15039
subst 14986 14984 14983 15040 15037
+ 2413 13
+ 127 567
+ 15043 4003
= 15044 1
+ 1 14706
+ 112 15046
+ 5 14708
+ 127 15048
= 15049 1
+ 112 14706
+ 1 15051
+ 127 14708
+ 5 15053
= 15054 8
+ 127 25
= 15056 14614
spec 1975 5 1976
spec 15057 225 15058
refl 15052
law 15060
subst 15055 15051 14982 15059 15061
spec 7093 14706 7094
subst 15050 15052 14983 15062 15063
+ 225 13
+ 112 15065
+ 567 4003
+ 127 15067
= 15068 128
= 15067 1
+ 1 980
+ 5 6466
= 15072 8
refl 15071
law 15074
subst 15073 980 14706 14816 15075
spec 15009 5 15015
subst 15070 15071 15046 15076 15077
refl 15066
law 15079
subst 15069 15065 15046 15078 15080
+ 15043 1
+ 127 4766
= 15082 15083
+ 980 1
= 15085 1971
all 15086
spec 23 112 1807
spec 15087 225 15088
spec 15084 13 15089
subst 15045 15066 15047 15081 15090
subst 15045 15047 14983 15064 15091
+ 2413 8
+ 15043 18
= 15094 15082
refl 15093
law 15096
subst 15095 8 13 6889 15097
+ 1 18
= 14977 15099
refl 14974
law 15101
subst 15100 14962 2413 15003 15102
subst 14981 15093 15042 15098 15103
subst 14981 15042 14983 15092 15104
subst 14981 14983 14984 15041 15105
subst 14980 113 17 14697 15106
subst 14978 980 127 14687 15107
mp 14975 14976 15108
intro 15109
mp 14973 1807 15110
intro 15111
gen 15112
mp 116 1807 15113
intro 15114
dne 15115
mp 14967 1807 15116
intro 15117
gen 15118
mp 131 1807 15119
intro 15120
dne 15121
intro 15122
intro 15123
gen 15124
gen 15125
gen 15126
gen 15127
mp 145 14961 15128
intro 15129
= 7091 17
spec 11123 8 1807
+ 225 18
= 15133 1
= 15133 13
= 1 4703
subst 15136 4836 112 1807 4843
subst 8485 112 4836 15137 11938
+ 1 14628
+ 4703 5
= 1 15140
= 15140 1
+ 5029 5
= 15143 1
+ 5 1857
spec 32 127 6947
+ 17 980
= 15147 25
spec 6856 1 6857
refl 7092
law 15150
subst 15148 128 1857 15149 15151
+ 5029 1
+ 17 1972
= 15153 15154
spec 6583 127 6584
spec 15155 1 15156
subst 15144 7092 15145 15152 15157
subst 15144 15145 15139 15146 15158
= 15140 13
spec 6856 5 6857
refl 7399
law 15162
subst 15160 4836 14628 15161 15163
subst 15142 14637 15139 15159 15164
subst 15141 7399 15139 15165 15163
+ 127 13
+ 225 4003
= 15168 1
+ 5 4703
= 15170 8
refl 15034
law 15172
subst 15171 4836 14628 15161 15173
all 15009
spec 34 127 1807
spec 15175 1 15176
spec 1974 5 15177
subst 15169 15034 15139 15174 15178
= 15133 1972
refl 7091
law 15181
subst 15180 8 13 6889 15182
subst 15134 15167 15139 15179 15183
subst 15134 15139 7399 15166 15184
subst 15135 4836 112 15138 15185
subst 15134 113 17 14697 15186
mp 15131 15132 15187
intro 15188
mp 11125 1807 15189
intro 15190
gen 15191
mp 116 1807 15192
intro 15193
dne 15194
mp 6130 1807 15195
intro 15196
gen 15197
mp 116 1807 15198
intro 15199
dne 15200
intro 15201
intro 15202
gen 15203
gen 15204
gen 15205
mp 126 15130 15206
intro 15207
= 9268 1
spec 106 0 1807
= 9270 1
subst 15211 5 1 1807 9274
mp 15209 15210 15212
intro 15213
intro 15214
gen 15215
gen 15216
mp 111 15208 15217
intro 15218
= 9295 193
spec 100 51 1807
= 1 6
subst 15222 193 341 9314 14426
subst 9299 341 193 15223 9297
mp 15220 15221 15224
intro 15225
gen 15226
mp 103 15219 15227
intro 15228
spec 95 1 1807
spec 3 1 1807
mp 3 15230 15231
intro 15232
gen 15233
mp 98 15229 15234
intro 15235
= 9300 1
spec 90 0 1807
mp 15237 15238 9304
intro 15239
gen 15240
mp 93 15236 15241
intro 15242
* 69 193
* 5 193
* 17 15245
= 15244 15246
imp 84 15247
all 15248
* 59 0
* 1 0
* 5 15251
= 15250 15252
ind 84
* 69 0
= 15255 1
* 5 0
* 17 0
= 15258 70
= 1 15257
mul0 1
law 15261
refl 15251
law 15263
subst 15260 15251 0 15262 15264
refl 15257
law 15266
subst 15259 0 15251 15265 15267
= 1 15258
mul0 5
law 15270
subst 15269 15257 0 15271 15267
subst 10831 15257 15252 15268 15272
mul0 59
law 15274
subst 15256 0 15252 15273 15275
mp 15253 15254 15276
* 873 6
= 15278 1
+ 82 69
* 873 5
+ 15281 873
= 15282 1
+ 83 69
+ 9991 873
= 15285 1
+ 59 5
* 17 15287
+ 69 17
* 112 15289
= 15290 817
* 17 6
= 1 15292
mulS 5 1
law 15294
refl 15245
law 15296
subst 15293 15245 15287 15295 15297
refl 15288
law 15299
subst 15291 15287 15245 15298 15300
= 1 15290
+ 69 1
* 112 15303
+ 9991 817
= 15304 15305
spec 7534 59 7535
spec 15306 5 15307
subst 15302 15288 15284 15308 15300
subst 15286 15288 15246 15301 15309
= 15282 9048
refl 15280
law 15312
subst 15311 82 83 1807 15313
subst 15283 15284 15246 15310 15314
mulS 69 1
law 15316
subst 15279 15280 15246 15315 15317
intro 15318
gen 15319
mp 15249 15277 15320
gen 15321
gen 15322
mp 87 15243 15323
intro 15324
* 3979 5
= 15326 1
* 1 18
* 5 3979
= 15329 1
+ 8655 64
+ 7307 7331
= 15332 1
+ 70 64
+ 148 7331
+ 148 1
= 15335 15336
spec 66 1 1807
spec 65 5 15338
refl 15334
law 15340
subst 15337 64 59 15339 15341
+ 1 7331
= 15332 15343
spec 65 17 15338
refl 15331
law 15346
subst 15344 8655 70 15345 15347
subst 15333 15334 77 15342 15348
* 5 113
+ 7307 59
= 15350 15351
spec 73 17 6730
spec 15352 5 15353
subst 15330 15331 77 15349 15354
* 3979 1
* 1 3979
= 15356 15357
spec 66 18 1807
spec 15358 1 15359
subst 15327 15328 77 15355 15360
gen 15361
gen 15362
gen 15363
mp 81 15325 15364
intro 15365
* 17 14450
* 17 193
+ 69 15368
= 15367 15369
imp 72 15370
all 15371
* 5 9300
+ 59 15257
= 15373 15374
ind 72
* 17 9268
= 15377 1
= 69 1
+ 59 0
+ 69 0
= 15381 15303
refl 15380
law 15383
subst 15382 0 15257 15272 15384
= 1 15381
add0 59
law 15387
subst 15386 15380 59 15388 15384
subst 15379 15380 15374 15385 15389
= 15377 70
refl 15373
law 15392
subst 15391 9300 1 9304 15393
subst 15378 59 15374 15390 15394
mp 15375 15376 15395
* 112 14464
= 15397 1
* 17 9
* 112 395
= 15400 1
+ 68 17
* 112 18
+ 15403 112
= 15404 1
+ 71 17
+ 873 148
+ 15407 112
= 15408 1
+ 70 17
+ 69 15410
+ 148 112
+ 873 15412
+ 873 1
= 15413 15414
* 112 6
= 1 15416
mulS 17 1
law 15418
refl 15368
law 15420
subst 15417 15368 15410 15419 15421
refl 15411
law 15423
subst 15415 15410 15368 15422 15424
+ 15407 1
+ 873 15336
= 15426 15427
+ 7302 5
+ 15429 1
+ 7302 8
= 15430 15431
all 15432
spec 23 69 1807
spec 15433 70 15434
spec 15428 17 15435
subst 15409 15411 15369 15425 15436
= 15404 3079
refl 15402
law 15439
subst 15438 68 71 1807 15440
subst 15405 15406 15369 15437 15441
mulS 17 8
law 15443
subst 15401 15402 15369 15442 15444
= 15397 817
addS 5 1
law 15447
refl 15367
law 15449
subst 15446 14450 9 15448 15450
subst 15398 15399 15369 15445 15451
intro 15452
gen 15453
mp 15372 15396 15454
gen 15455
gen 15456
mp 75 15366 15457
intro 15458
= 15245 12993
imp 65 15460
all 15461
= 15251 48
ind 65
= 15257 1
* 0 5
= 1 15466
spec 49 1 1807
refl 48
law 15469
subst 15467 48 0 15468 15470
subst 15465 0 48 15471 15262
mp 15463 15464 15472
= 15292 1
= 15289 1
+ 64 5
* 6 17
= 1 15477
spec 62 1 1807
spec 61 5 15479
refl 12993
law 15481
subst 15478 12993 15476 15480 15482
= 15289 42
refl 15287
law 15485
subst 15484 59 64 1807 15486
subst 15475 15476 12993 15483 15487
subst 15474 15287 12993 15488 15295
intro 15489
gen 15490
mp 15462 15473 15491
gen 15492
mp 67 15459 15493
intro 15494
* 6 193
+ 15245 193
= 15496 15497
imp 61 15498
all 15499
+ 15251 0
= 13133 15501
ind 61
= 13137 1
+ 15257 0
= 1 15505
add0 15251
law 15507
refl 15501
law 15509
subst 15506 15501 15251 15508 15510
subst 10831 15251 15501 15511 15265
subst 15504 0 15501 15512 13141
mp 15502 15503 15513
* 168 6
= 15515 1
+ 9525 168
= 15517 1
+ 60 6
+ 69 5
+ 15520 168
= 15521 1
+ 60 5
s 15523
+ 15520 17
s 15525
= 15526 1
+ 15287 1
s 15528
+ 15289 5
s 15530
= 15531 1
+ 15287 193
+ 15289 6
= 15534 14452
refl 15533
law 15536
subst 15535 15287 15245 15298 15537
= 1 15534
addS 15287 1
law 15540
subst 15539 15533 15529 15541 15537
subst 15532 15533 15497 15538 15542
= 15526 193
+ 15520 1
+ 15303 5
= 15545 15546
+ 963 1
+ 15414 5
= 15548 15549
all 15550
spec 29 59 1807
spec 15551 1 15552
spec 15547 5 15553
refl 15524
law 15555
subst 15544 15523 15528 15554 15556
subst 15527 15529 15497 15543 15557
addS 60 5
law 15559
subst 15522 15524 15497 15558 15560
= 15517 14456
subst 15562 58 60 1807 13259
subst 15518 15519 15497 15561 15563
mulS 6 1
law 15565
subst 15516 13257 15497 15564 15566
intro 15567
gen 15568
mp 15500 15514 15569
gen 15570
mp 63 15495 15571
intro 15572
* 51 193
= 15574 193
imp 56 15575
all 15576
* 51 0
= 15578 0
ind 56
mul0 51
law 15581
mp 15579 15580 15582
* 51 6
= 15584 1
+ 55 51
+ 342 51
= 15587 1
+ 55 0
s 15589
+ 342 0
s 15591
= 15592 1
s 55
= 343 193
refl 15594
law 15596
subst 15595 55 1 1807 15597
= 15592 193
add0 55
law 15600
refl 15590
law 15602
subst 15599 15589 55 15601 15603
subst 15593 15594 193 15598 15604
addS 55 0
law 15606
subst 15588 15590 193 15605 15607
mulS 51 1
law 15609
subst 15585 15586 193 15608 15610
intro 15611
gen 15612
mp 15577 15583 15613
mp 57 15573 15614
intro 15615
= 6676 1
+ 15251 1
+ 15257 5
= 15619 1
= 15619 13
refl 15618
law 15622
subst 15621 15251 0 15262 15623
subst 15620 2 1 15231 15624
mulS 1 0
law 15626
subst 15617 15618 1 15625 15627
gen 15628
mp 54 15616 15629
intro 15630
* 0 193
= 15632 0
imp 49 15633
all 15634
* 0 0
= 15636 0
ind 49
mul0 0
law 15639
mp 15637 15638 15640
* 0 6
= 15642 1
+ 48 0
+ 15466 0
= 15645 1
add0 48
law 15647
subst 15646 48 0 1807 15648
mulS 0 1
law 15650
subst 15643 15644 0 15649 15651
intro 15652
gen 15653
mp 15635 15641 15654
mp 50 15631 15655
intro 15656
= 113 25
imp 15658 11518
= 128 8
= 127 5
imp 15660 15661
all 15662
spec 40 17 1807
spec 15663 5 15664
spec 15659 1 15665
= 135 1
= 14510 1
spec 14 5 9296
subst 15668 13 8 15669 1807
subst 15667 42 8 15670 14546
mp 36 15666 15671
intro 15672
gen 15673
gen 15674
gen 15675
mp 47 15657 15676
intro 15677
+ 17 193
= 15679 14450
imp 15680 37
imp 38 15681
all 15682
= 9268 9300
imp 15684 104
ind 38
subst 15211 9300 1 9304 1807
subst 5677 9268 1 15687 14469
intro 15688
mp 15685 15686 15689
= 14506 9
inj 25 8
law 15692
+ 112 6
= 15694 1
subst 15695 14450 9 15448 1807
= 1 15694
addS 17 1
law 15698
refl 15679
law 15700
subst 15697 15679 14506 15699 15701
subst 14508 15679 9 15696 15702
mp 15691 15693 15703
mp 36 1807 15704
intro 15705
intro 15706
gen 15707
mp 15683 15690 15708
gen 15709
gen 15710
mp 41 15678 15711
intro 15712
+ 112 18
= 15714 1
+ 3979 5
= 15716 1
+ 4003 1
+ 17 112
+ 15719 1
= 15720 7377
spec 6583 17 6584
spec 15721 1 15722
= 15716 13
spec 5032 5 5033
refl 19
law 15726
subst 15724 18 4003 15725 15727
subst 15717 15718 31 15723 15728
= 1 15716
+ 3979 1
= 15731 7376
spec 7401 5 7402
spec 15732 1 15733
subst 15730 19 20 15734 15727
subst 15715 19 31 15729 15735
gen 15736
gen 15737
gen 15738
mp 35 15713 15739
intro 15740
+ 17 13
+ 135 17
= 1 15743
spec 7401 1 7402
spec 6582 5 15745
refl 26
law 15747
subst 15744 26 15742 15746 15748
= 15714 113
refl 20
law 15751
subst 15750 8 13 6889 15752
subst 15715 15742 26 15749 15753
subst 15717 20 26 15754 15734
gen 15755
gen 15756
gen 15757
mp 30 15741 15758
intro 15759
+ 18 193
+ 17 14450
= 15761 15762
imp 21 15763
all 15764
+ 8 0
+ 5 9300
= 15766 15767
ind 21
+ 18 0
= 15770 1
= 18 25
= 1 9268
refl 9300
law 15774
subst 15773 9300 1 9304 15775
subst 15772 1 9300 15776 12009
add0 8
law 15778
subst 15771 8 15767 15777 15779
mp 15768 15769 15780
+ 3979 6
= 15782 1
s 19
s 15716
= 15785 1
s 20
s 15714
= 15788 1
+ 17 9
+ 112 395
= 15791 113
= 1 14464
subst 15793 14450 9 15448 14480
refl 15790
law 15795
subst 15792 9 14450 15794 15796
= 1 15791
addS 17 8
law 15799
subst 15798 15790 15787 15800 15796
subst 15789 15790 15762 15797 15801
= 15785 193
refl 15784
law 15804
subst 15803 19 20 1807 15805
subst 15786 15787 15762 15802 15806
addS 18 1
law 15808
subst 15783 15784 15762 15807 15809
intro 15810
gen 15811
mp 15765 15781 15812
gen 15813
gen 15814
mp 24 15760 15815
intro 15816
= 14450 9238
imp 14 15818
all 15819
= 9300 2
ind 14
+ 0 5
= 1 15823
refl 2
law 15825
subst 15824 2 1 15231 15826
subst 15209 1 2 15827 9304
mp 15821 15822 15828
= 395 1
s 13
= 1 9241
spec 11 1 1807
spec 10 5 15833
subst 15832 9238 15831 15834 9316
= 395 193
refl 9
law 15837
subst 15836 8 13 1807 15838
subst 15830 15831 9238 15835 15839
subst 14465 9 9238 15840 15448
intro 15841
gen 15842
mp 15820 15829 15843
gen 15844
mp 16 15817 15845
intro 15846
+ 6 193
s 14450
= 15848 15849
imp 10 15850
all 15851
+ 193 0
= 15853 9301
ind 10
+ 6 0
= 15856 1
subst 14401 1 9300 15776 14426
add0 193
law 15859
subst 15857 193 9301 15858 15860
mp 15854 15855 15861
+ 168 6
= 15863 1
s 7
s 9244
= 15866 1
s 9
s 395
= 15869 193
refl 15868
law 15871
subst 15870 9 14450 15794 15872
= 15866 193
refl 15865
law 15875
subst 15874 7 9 1807 15876
subst 15867 15868 15849 15873 15877
addS 6 1
law 15879
subst 15864 15865 15849 15878 15880
intro 15881
gen 15882
mp 15852 15862 15883
gen 15884
mp 12 15847 15885
intro 15886
+ 0 193
= 15888 193
imp 3 15889
all 15890
+ 0 0
= 15892 0
ind 3
add0 0
law 15895
mp 15893 15894 15896
+ 0 6
= 15898 1
s 2
s 15823
= 15901 193
refl 15900
law 15903
subst 15902 2 1 1807 15904
addS 0 1
law 15906
subst 15899 15900 193 15905 15907
intro 15908
gen 15909
mp 15891 15897 15910
mp 4 15887 15911"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = (n2 + n3))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (n0 + (Nat.succ (Nat.succ 0))))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n5))) + n1))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = (n0 + (Nat.succ 0)))) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n5))) + n3))))))))) → (n1 = (n2 + n3))))))))) :=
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
