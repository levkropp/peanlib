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
v n10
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
v n6
s 110
+ 111 2
v n7
+ 113 22
s 114
* 115 4
s 116
= 112 117
imp 118 8
all 119
imp 120 8
* 2 117
+ 122 110
= 12 123
imp 124 8
all 125
imp 126 8
imp 127 8
imp 121 128
imp 129 8
imp 130 8
imp 109 131
imp 132 8
imp 133 8
imp 38 134
imp 135 8
imp 136 8
imp 21 137
imp 138 8
imp 139 8
all 140
imp 141 8
imp 142 8
all 143
imp 144 8
+ 43 1
= 42 146
imp 147 8
all 148
imp 149 8
imp 150 105
all 151
all 152
all 153
s 58
+ 155 2
+ 113 1
s 157
* 158 4
s 159
= 156 160
imp 161 8
all 162
imp 163 8
* 2 160
+ 165 58
= 12 166
imp 167 8
all 168
imp 169 8
imp 170 8
imp 164 171
imp 172 8
imp 173 8
imp 154 174
imp 175 8
imp 176 8
imp 38 177
imp 178 8
imp 179 8
imp 21 180
imp 181 8
imp 182 8
all 183
imp 184 8
imp 185 8
all 186
imp 187 8
+ 39 2
= 189 51
imp 190 8
all 191
imp 192 8
= 85 39
imp 193 194
+ 51 2
= 196 39
imp 197 8
all 198
imp 199 8
= 4 0
imp 200 201
imp 202 8
imp 195 203
imp 204 8
= 42 43
imp 206 8
all 207
imp 208 8
imp 209 105
all 210
all 211
all 212
+ 40 2
s 113
* 215 4
s 216
= 214 217
imp 218 8
all 219
imp 220 8
* 2 217
+ 222 39
= 12 223
imp 224 8
all 225
imp 226 8
imp 227 8
imp 221 228
imp 229 8
imp 230 8
imp 213 231
imp 232 8
imp 233 8
imp 38 234
imp 235 8
imp 236 8
imp 21 237
imp 238 8
imp 239 8
all 240
imp 241 8
imp 242 8
all 243
imp 244 8
= 4 2
imp 245 246
imp 205 247
imp 188 248
imp 145 249
all 250
all 251
all 252
all 253
all 254"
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
+ 112 17
= 25 216
imp 217 89
all 218
imp 219 89
= 8 18
imp 220 221
+ 216 1
= 223 17
imp 224 89
all 225
imp 226 89
imp 227 191
imp 228 89
imp 222 229
imp 230 89
= 1 17
imp 231 232
all 233
all 234
all 235
= 7 17
imp 237 89
all 238
imp 239 89
imp 200 240
all 241
all 242
s 127
+ 244 1
v n5
s 246
= 245 247
imp 248 89
all 249
imp 250 89
* 244 5
+ 252 112
= 253 246
* 244 1
+ 255 17
= 256 246
imp 257 204
imp 254 258
imp 251 259
all 260
all 261
all 262
all 263
all 264
all 265
s 112
= 169 267
imp 268 89
all 269
imp 270 89
* 267 1
+ 272 17
= 273 127
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
= 7 267
imp 281 89
all 282
imp 283 89
+ 272 5
= 285 127
imp 286 89
all 287
imp 288 89
imp 289 89
imp 284 290
imp 291 89
imp 292 104
imp 280 293
all 294
all 295
all 296
all 297
* 168 112
s 299
= 7 300
imp 301 89
all 302
imp 303 89
* 1 300
+ 305 5
= 127 306
imp 307 89
all 308
imp 309 89
imp 310 89
imp 304 311
imp 312 89
* 300 1
+ 314 5
= 315 127
imp 316 89
all 317
imp 318 89
imp 319 89
imp 304 320
imp 321 89
imp 313 322
all 323
all 324
all 325
all 326
* 267 127
s 328
= 169 329
imp 330 89
all 331
imp 332 89
* 1 329
+ 334 17
= 246 335
imp 336 89
all 337
imp 338 89
imp 339 89
imp 333 340
imp 341 89
= 7 329
imp 343 89
all 344
imp 345 89
+ 334 5
= 246 347
imp 348 89
all 349
imp 350 89
imp 351 89
imp 346 352
imp 353 89
imp 354 104
imp 342 355
all 356
all 357
all 358
all 359
all 360
+ 51 1
* 51 5
s 363
= 362 364
imp 365 89
all 366
imp 367 89
* 1 364
+ 369 0
= 17 370
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
s 51
+ 378 1
* 378 5
s 380
= 379 381
imp 382 89
all 383
imp 384 89
* 1 381
+ 386 51
= 17 387
imp 388 89
all 389
imp 390 89
imp 391 89
imp 385 392
imp 393 89
s 267
+ 395 1
= 396 0
imp 397 89
all 398
imp 399 89
* 395 127
s 401
= 7 402
imp 403 89
all 404
imp 405 89
* 1 402
+ 407 5
= 246 408
imp 409 89
all 410
imp 411 89
imp 412 89
imp 406 413
imp 414 89
s 18
+ 416 1
s 395
* 418 127
s 419
= 417 420
imp 421 89
all 422
imp 423 89
* 1 420
+ 425 18
= 246 426
imp 427 89
all 428
imp 429 89
imp 430 89
imp 424 431
imp 432 89
imp 415 433
imp 342 434
imp 400 435
all 436
all 437
all 438
+ 267 1
= 440 364
imp 441 89
all 442
imp 443 89
+ 369 112
= 17 445
imp 446 89
all 447
imp 448 89
imp 449 89
imp 444 450
imp 451 89
imp 452 89
imp 439 453
imp 454 89
imp 455 89
imp 394 456
imp 457 89
imp 458 89
imp 377 459
imp 460 89
imp 461 89
all 462
imp 463 89
imp 464 89
all 465
imp 466 89
imp 467 191
all 468
= 396 51
imp 470 89
all 471
imp 472 89
imp 473 435
all 474
all 475
all 476
= 440 381
imp 478 89
all 479
imp 480 89
+ 386 112
= 17 482
imp 483 89
all 484
imp 485 89
imp 486 89
imp 481 487
imp 488 89
imp 489 89
imp 477 490
imp 491 89
imp 492 89
imp 394 493
imp 494 89
imp 495 89
imp 377 496
imp 497 89
imp 498 89
all 499
imp 500 89
imp 501 89
all 502
imp 503 89
= 1 51
imp 504 505
all 506
= 362 6
imp 508 89
all 509
imp 510 89
all 511
= 285 17
imp 513 89
all 514
imp 515 89
imp 516 89
imp 284 517
imp 518 89
imp 519 89
all 520
imp 521 89
all 522
all 523
imp 322 313
all 525
all 526
all 527
all 528
imp 313 89
all 530
imp 531 89
all 532
all 533
all 534
v n7
s 536
s 537
= 396 538
imp 539 89
all 540
imp 541 89
imp 542 435
all 543
all 544
all 545
s 244
s 547
* 548 5
s 549
= 440 550
imp 551 89
all 552
imp 553 89
* 1 550
+ 555 112
= 17 556
imp 557 89
all 558
imp 559 89
imp 560 89
imp 554 561
imp 562 89
imp 563 89
imp 546 564
imp 565 89
imp 566 89
imp 394 567
imp 568 89
imp 569 89
imp 377 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 575 89
all 576
imp 577 89
v n9
= 396 579
imp 580 89
all 581
imp 582 89
imp 583 435
all 584
all 585
all 586
v n6
s 588
* 589 5
s 590
= 245 591
imp 592 89
all 593
imp 594 89
* 1 591
+ 596 127
= 17 597
imp 598 89
all 599
imp 600 89
imp 601 89
imp 595 602
imp 603 89
imp 604 89
imp 587 605
imp 606 89
imp 607 89
imp 394 608
imp 609 89
imp 610 89
imp 377 611
imp 612 89
imp 613 89
all 614
imp 615 89
imp 616 89
all 617
imp 618 89
s 579
= 396 620
imp 621 89
all 622
imp 623 89
imp 624 435
all 625
all 626
all 627
s 589
* 629 5
s 630
= 440 631
imp 632 89
all 633
imp 634 89
* 1 631
+ 636 112
= 17 637
imp 638 89
all 639
imp 640 89
imp 641 89
imp 635 642
imp 643 89
imp 644 89
imp 628 645
imp 646 89
imp 647 89
imp 394 648
imp 649 89
imp 650 89
imp 377 651
imp 652 89
imp 653 89
all 654
imp 655 89
imp 656 89
all 657
imp 658 89
= 17 8
imp 660 89
imp 659 661
imp 662 89
imp 663 89
imp 619 664
imp 665 89
imp 666 89
all 667
imp 668 89
imp 669 89
all 670
imp 671 89
imp 578 672
all 673
all 674
v n8
= 396 676
imp 677 89
all 678
imp 679 89
imp 680 435
all 681
all 682
all 683
* 247 5
s 685
= 245 686
imp 687 89
all 688
imp 689 89
* 1 686
+ 691 127
= 17 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 690 697
imp 698 89
imp 699 89
imp 684 700
imp 701 89
imp 702 89
imp 394 703
imp 704 89
imp 705 89
imp 377 706
imp 707 89
imp 708 89
all 709
imp 710 89
imp 711 89
all 712
imp 713 89
= 440 686
imp 715 89
all 716
imp 717 89
+ 691 112
= 17 719
imp 720 89
all 721
imp 722 89
imp 723 89
imp 718 724
imp 725 89
imp 726 89
imp 684 727
imp 728 89
imp 729 89
imp 394 730
imp 731 89
imp 732 89
imp 377 733
imp 734 89
imp 735 89
all 736
imp 737 89
imp 738 89
all 739
imp 740 89
imp 741 104
imp 714 742
all 743
all 744
s 676
= 396 746
imp 747 89
all 748
imp 749 89
imp 750 435
all 751
all 752
all 753
s 247
* 755 5
s 756
= 245 757
imp 758 89
all 759
imp 760 89
* 1 757
+ 762 127
= 17 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 761 768
imp 769 89
imp 770 89
imp 754 771
imp 772 89
imp 773 89
imp 394 774
imp 775 89
imp 776 89
imp 377 777
imp 778 89
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
= 440 757
imp 786 89
all 787
imp 788 89
+ 762 112
= 17 790
imp 791 89
all 792
imp 793 89
imp 794 89
imp 789 795
imp 796 89
imp 797 89
imp 754 798
imp 799 89
imp 800 89
imp 394 801
imp 802 89
imp 803 89
imp 377 804
imp 805 89
imp 806 89
all 807
imp 808 89
imp 809 89
all 810
imp 811 89
imp 812 104
imp 785 813
all 814
all 815
imp 816 89
imp 745 817
imp 818 89
all 819
all 745
= 362 17
imp 822 89
all 823
imp 824 89
= 362 5
imp 826 89
all 827
imp 828 89
= 362 69
imp 830 89
all 831
imp 832 89
imp 829 833
imp 825 834
all 835
all 836
* 112 1
= 838 17
imp 839 89
all 840
imp 841 89
= 838 69
imp 843 89
all 844
imp 845 89
imp 842 846
all 847
all 848
all 849
imp 173 108
all 851
all 852
= 25 69
imp 854 89
all 855
imp 856 89
imp 829 857
all 858
all 859
= 8 112
imp 861 89
all 862
imp 863 89
= 59 17
imp 865 89
all 866
imp 867 89
imp 864 868
imp 829 869
all 870
imp 121 89
imp 871 872
imp 873 89
imp 874 89
imp 829 875
imp 876 89
imp 877 89
all 878
imp 879 89
all 880
all 881
imp 829 197
all 883
* 5 5
* 5 885
s 886
= 58 887
imp 888 89
all 889
imp 890 89
imp 829 891
all 892
* 112 17
* 894 59
* 148 70
= 895 896
all 897
all 898
all 899
all 900
= 362 127
imp 902 89
all 903
imp 904 89
= 8 127
imp 906 89
all 907
imp 908 89
= 59 246
imp 910 89
all 911
imp 912 89
imp 909 913
imp 829 914
all 915
= 25 112
imp 917 89
all 918
imp 919 89
* 168 246
s 921
* 922 5
* 267 246
s 924
* 925 1
s 926
= 923 927
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 240 934
imp 920 935
imp 916 936
imp 905 937
all 938
all 939
all 940
all 941
s 70
* 5 943
+ 944 1
* 17 945
s 946
s 69
* 948 943
= 947 949
all 950
all 951
all 952
= 59 112
imp 954 89
all 955
imp 956 89
imp 204 957
imp 829 958
all 959
= 7 112
imp 961 89
all 962
imp 963 89
* 6 127
s 965
* 966 1
* 329 17
s 968
= 967 969
imp 970 89
all 971
imp 972 89
imp 964 973
all 974
imp 975 89
all 976
imp 977 89
imp 960 978
imp 825 979
all 980
all 981
s 272
+ 894 5
* 983 984
+ 17 985
* 1 984
+ 987 17
* 988 267
+ 989 5
= 986 990
all 991
all 992
all 993
all 994
* 329 1
= 996 5
imp 997 89
all 998
imp 999 89
+ 246 5
= 1001 335
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
imp 333 1006
imp 1007 89
imp 1000 1008
imp 342 1009
all 1010
all 1011
all 1012
all 1013
all 1014
= 362 112
imp 1016 89
all 1017
imp 1018 89
= 59 127
imp 1020 89
all 1021
imp 1022 89
imp 864 1023
imp 829 1024
all 1025
= 5 335
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 333 1031
imp 1032 89
= 169 246
imp 1034 89
all 1035
imp 1036 89
* 168 588
s 1038
= 7 1039
imp 1040 89
all 1041
imp 1042 89
* 1 1039
+ 1044 5
= 536 1045
imp 1046 89
all 1047
imp 1048 89
imp 1049 89
imp 1043 1050
imp 1051 89
= 112 1045
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 1043 1057
imp 1058 89
imp 1052 1059
imp 1037 1060
all 1061
all 1062
imp 1063 89
imp 1033 1064
imp 1065 89
imp 1066 89
all 1067
imp 1068 89
imp 864 1069
imp 1026 1070
imp 1019 1071
all 1072
all 1073
all 1074
all 1075
imp 313 909
all 1077
all 1078
all 1079
all 1080
= 128 5
imp 1082 89
all 1083
imp 1084 89
* 168 127
s 1086
= 7 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 5
= 112 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1052 1100
imp 1037 1101
all 1102
all 1103
imp 1104 89
all 1105
imp 1106 89
imp 1085 1107
imp 871 1108
imp 829 1109
all 1110
all 1111
all 1112
all 1113
s 252
= 440 1115
imp 1116 89
all 1117
imp 1118 89
* 1 1115
+ 1120 112
= 17 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1119 1126
imp 1127 89
= 169 588
imp 1129 89
all 1130
imp 1131 89
* 168 536
s 1133
= 7 1134
imp 1135 89
all 1136
imp 1137 89
* 1 1134
+ 1139 5
= 676 1140
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
imp 1138 1145
imp 1146 89
imp 1147 313
imp 1132 1148
all 1149
all 1150
imp 1151 89
imp 1128 1152
imp 1153 89
imp 1154 89
all 1155
imp 1156 89
imp 1157 89
all 1158
imp 1159 89
all 1160
all 1161
all 1162
all 1163
* 168 676
s 1165
= 7 1166
imp 1167 89
all 1168
imp 1169 89
* 1 1166
+ 1171 5
= 579 1172
imp 1173 89
all 1174
imp 1175 89
imp 1176 89
imp 1170 1177
imp 1178 89
imp 1179 1052
imp 1037 1180
all 1181
all 1182
= 169 112
imp 1184 89
all 1185
imp 1186 89
= 246 1093
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
imp 1091 1192
imp 1193 89
imp 1194 1052
imp 1187 1195
imp 1183 1196
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
all 1203
= 396 537
imp 1205 89
all 1206
imp 1207 89
imp 1208 435
all 1209
all 1210
all 1211
* 547 5
s 1213
= 440 1214
imp 1215 89
all 1216
imp 1217 89
* 1 1214
+ 1219 112
= 17 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1218 1225
imp 1226 89
imp 1227 89
imp 1212 1228
imp 1229 89
imp 1230 89
imp 394 1231
imp 1232 89
imp 1233 89
imp 377 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
s 746
= 396 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 435
all 1248
all 1249
all 1250
+ 112 127
s 1252
+ 1253 1
s 755
* 1255 5
s 1256
= 1254 1257
imp 1258 89
all 1259
imp 1260 89
* 1 1257
+ 1262 1252
= 17 1263
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
imp 1261 1268
imp 1269 89
imp 1270 89
imp 1251 1271
imp 1272 89
imp 1273 89
imp 394 1274
imp 1275 89
imp 1276 89
imp 377 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 741 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1242 1291
all 1292
all 1293
+ 127 112
s 1295
+ 1296 1
= 1297 1257
imp 1298 89
all 1299
imp 1300 89
+ 1262 1295
= 17 1302
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1301 1307
imp 1308 89
imp 1309 89
imp 1251 1310
imp 1311 89
imp 1312 89
imp 394 1313
imp 1314 89
imp 1315 89
imp 377 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
imp 812 1324
imp 714 1325
all 1326
all 1327
all 1328
+ 247 1
= 1330 591
imp 1331 89
all 1332
imp 1333 89
+ 596 246
= 17 1335
imp 1336 89
all 1337
imp 1338 89
imp 1339 89
imp 1334 1340
imp 1341 89
imp 1342 89
imp 587 1343
imp 1344 89
imp 1345 89
imp 394 1346
imp 1347 89
imp 1348 89
imp 377 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
= 245 631
imp 1358 89
all 1359
imp 1360 89
+ 636 127
= 17 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1361 1367
imp 1368 89
imp 1369 89
imp 628 1370
imp 1371 89
imp 1372 89
imp 394 1373
imp 1374 89
imp 1375 89
imp 377 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
imp 1381 89
all 1382
imp 1383 89
s 620
= 396 1385
imp 1386 89
all 1387
imp 1388 89
imp 1389 435
all 1390
all 1391
all 1392
s 629
* 1394 5
s 1395
= 440 1396
imp 1397 89
all 1398
imp 1399 89
* 1 1396
+ 1401 112
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1400 1407
imp 1408 89
imp 1409 89
imp 1393 1410
imp 1411 89
imp 1412 89
imp 394 1413
imp 1414 89
imp 1415 89
imp 377 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
= 1 18
imp 1424 1425
imp 1384 1426
imp 1357 1427
all 1428
all 1429
all 1430
all 1431
+ 5 112
= 113 1433
imp 1434 89
all 1435
imp 1436 89
= 18 42
imp 1437 1438
+ 1433 1
= 1440 112
imp 1441 89
all 1442
imp 1443 89
= 5 0
imp 1444 1445
imp 1446 89
imp 1439 1447
imp 1448 89
+ 17 127
= 128 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 1434
+ 1450 1
= 1456 127
imp 1457 89
all 1458
imp 1459 89
imp 1460 191
imp 1461 89
imp 1455 1462
imp 1463 89
= 1 5
imp 1464 1465
hyp
spec 235 1 1467
spec 234 17 1468
spec 1466 5 1469
= 216 1
imp 1085 1471
= 17 0
imp 909 1473
imp 1474 89
imp 1472 1475
imp 1476 89
v n10
s 1478
s 1479
= 396 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 435
all 1485
all 1486
all 1487
+ 589 1
s 538
* 1490 5
s 1491
= 1489 1492
imp 1493 89
all 1494
imp 1495 89
* 1 1492
+ 1497 588
= 17 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1496 1503
imp 1504 89
imp 1505 89
imp 1488 1506
imp 1507 89
imp 1508 89
imp 394 1509
imp 1510 89
imp 1511 89
imp 377 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
= 396 1479
imp 1521 89
all 1522
imp 1523 89
imp 1524 435
all 1525
all 1526
all 1527
* 538 5
s 1529
= 1330 1530
imp 1531 89
all 1532
imp 1533 89
* 1 1530
+ 1535 246
= 17 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1534 1541
imp 1542 89
imp 1543 89
imp 1528 1544
imp 1545 89
imp 1546 89
imp 394 1547
imp 1548 89
imp 1549 89
imp 377 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
= 396 1478
imp 1559 89
all 1560
imp 1561 89
imp 1562 435
all 1563
all 1564
all 1565
* 537 5
s 1567
= 440 1568
imp 1569 89
all 1570
imp 1571 89
* 1 1568
+ 1573 112
= 17 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1572 1579
imp 1580 89
imp 1581 89
imp 1566 1582
imp 1583 89
imp 1584 89
imp 394 1585
imp 1586 89
imp 1587 89
imp 377 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
v n11
= 396 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 435
all 1602
all 1603
all 1604
* 746 5
s 1606
= 245 1607
imp 1608 89
all 1609
imp 1610 89
* 1 1607
+ 1612 127
= 17 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1611 1618
imp 1619 89
imp 1620 89
imp 1605 1621
imp 1622 89
imp 1623 89
imp 394 1624
imp 1625 89
imp 1626 89
imp 377 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
s 1597
= 396 1636
imp 1637 89
all 1638
imp 1639 89
imp 1640 435
all 1641
all 1642
all 1643
* 1243 5
s 1645
= 1489 1646
imp 1647 89
all 1648
imp 1649 89
* 1 1646
+ 1651 588
= 17 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1650 1657
imp 1658 89
imp 1659 89
imp 1644 1660
imp 1661 89
imp 1662 89
imp 394 1663
imp 1664 89
imp 1665 89
imp 377 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
s 1636
= 396 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 435
all 1680
all 1681
all 1682
s 1243
* 1684 5
s 1685
= 440 1686
imp 1687 89
all 1688
imp 1689 89
* 1 1686
+ 1691 112
= 17 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1690 1697
imp 1698 89
imp 1699 89
imp 1683 1700
imp 1701 89
imp 1702 89
imp 394 1703
imp 1704 89
imp 1705 89
imp 377 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 1 1433
imp 1714 1715
imp 1674 1716
imp 1635 1717
v n12
= 396 1719
imp 1720 89
all 1721
imp 1722 89
imp 1723 435
all 1724
all 1725
all 1726
* 620 5
s 1728
= 1330 1729
imp 1730 89
all 1731
imp 1732 89
* 1 1729
+ 1734 246
= 17 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1733 1740
imp 1741 89
imp 1742 89
imp 1727 1743
imp 1744 89
imp 1745 89
imp 394 1746
imp 1747 89
imp 1748 89
imp 377 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
s 1719
= 396 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 435
all 1763
all 1764
all 1765
* 1385 5
s 1767
= 245 1768
imp 1769 89
all 1770
imp 1771 89
* 1 1768
+ 1773 127
= 17 1774
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
imp 1772 1779
imp 1780 89
imp 1781 89
imp 1766 1782
imp 1783 89
imp 1784 89
imp 394 1785
imp 1786 89
imp 1787 89
imp 377 1788
imp 1789 89
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
s 1758
= 396 1797
imp 1798 89
all 1799
imp 1800 89
imp 1801 435
all 1802
all 1803
all 1804
s 1385
* 1806 5
s 1807
= 440 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 112
= 17 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
imp 1821 89
imp 1805 1822
imp 1823 89
imp 1824 89
imp 394 1825
imp 1826 89
imp 1827 89
imp 377 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 1425
imp 1796 1837
imp 1757 1838
all 1839
v n13
= 396 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 435
all 1846
all 1847
all 1848
* 1479 5
s 1850
= 1330 1851
imp 1852 89
all 1853
imp 1854 89
* 1 1851
+ 1856 246
= 17 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
imp 1855 1862
imp 1863 89
imp 1864 89
imp 1849 1865
imp 1866 89
imp 1867 89
imp 394 1868
imp 1869 89
imp 1870 89
imp 377 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
s 1841
= 396 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 435
all 1885
all 1886
all 1887
* 1480 5
s 1889
= 245 1890
imp 1891 89
all 1892
imp 1893 89
* 1 1890
+ 1895 127
= 17 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1894 1901
imp 1902 89
imp 1903 89
imp 1888 1904
imp 1905 89
imp 1906 89
imp 394 1907
imp 1908 89
imp 1909 89
imp 377 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
s 1880
= 396 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 435
all 1924
all 1925
all 1926
s 1480
* 1928 5
s 1929
= 440 1930
imp 1931 89
all 1932
imp 1933 89
* 1 1930
+ 1935 112
= 17 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1934 1941
imp 1942 89
imp 1943 89
imp 1927 1944
imp 1945 89
imp 1946 89
imp 394 1947
imp 1948 89
imp 1949 89
imp 377 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
all 1956
imp 1957 89
imp 1958 1425
imp 1918 1959
imp 1879 1960
all 1961
all 1962
spec 1431 127 1467
spec 1963 1 1964
spec 1840 17 1965
spec 1718 112 1966
mp 1596 1967 1467
= 396 588
imp 1969 89
all 1970
imp 1971 89
imp 1972 435
all 1973
all 1974
all 1975
* 267 5
s 1977
= 1489 1978
imp 1979 89
all 1980
imp 1981 89
* 1 1978
+ 1983 588
= 17 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1982 1989
imp 1990 89
imp 1991 89
imp 1976 1992
imp 1993 89
imp 1994 89
imp 394 1995
imp 1996 89
imp 1997 89
imp 377 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
+ 127 51
+ 246 51
= 2008 1
+ 51 127
= 1 247
= 247 1
+ 246 1
+ 1 246
= 2013 2014
spec 15 127 1467
spec 2015 51 2016
= 1 2008
+ 127 0
s 2019
+ 246 0
s 2021
= 2022 193
add0 127
law 2024
refl 2020
law 2026
subst 2023 2019 127 2025 2027
addS 127 0
law 2029
subst 2009 2020 244 2028 2030
refl 2007
law 2032
subst 2018 2007 244 2031 2033
subst 2012 2007 2010 2017 2034
refl 244
law 2036
subst 2011 244 2010 2035 2037
subst 2009 2010 244 2038 2017
subst 2006 2007 244 2039 1467
mp 1558 1968 2040
+ 537 1
= 2042 1978
imp 2043 89
all 2044
imp 2045 89
+ 1983 536
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 2054 89
imp 1976 2055
imp 2056 89
imp 2057 89
imp 394 2058
imp 2059 89
imp 2060 89
imp 377 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
+ 127 378
+ 246 378
= 2071 1
+ 51 2010
= 1 755
= 755 1
+ 2010 51
+ 51 246
+ 2077 51
= 2078 1
+ 51 2007
+ 51 2008
= 2081 362
refl 2080
law 2083
subst 2082 2007 2010 2017 2084
+ 2077 1
+ 51 2013
= 2086 2087
+ 51 5
+ 2089 1
+ 51 8
= 2090 2091
all 2092
spec 23 51 1467
spec 2093 127 2094
spec 2088 51 2095
subst 2079 2080 2073 2085 2096
s 2010
= 1 2078
+ 2010 0
s 2100
+ 2077 0
s 2102
= 2103 193
add0 2010
law 2105
refl 2101
law 2107
subst 2104 2100 2010 2106 2108
addS 2010 0
law 2110
subst 2079 2101 2098 2109 2111
refl 2076
law 2113
subst 2099 2076 2098 2112 2114
= 755 193
refl 547
law 2117
subst 2116 244 2010 2035 2118
subst 2075 2098 2076 2115 2119
subst 2075 2076 2073 2097 2120
subst 2074 547 2073 2121 2118
+ 51 51
+ 127 2123
+ 246 2123
= 2125 1
+ 246 362
= 2127 2087
+ 588 8
+ 588 1
+ 5 2130
= 2129 2131
all 2132
spec 34 127 1467
spec 2133 51 2134
spec 2128 51 2135
subst 2126 2080 2073 2085 2136
= 2071 2013
= 1 2123
= 2123 1
+ 51 0
s 2141
= 2142 193
add0 51
law 2144
refl 2142
law 2146
subst 2143 2141 51 2145 2147
addS 51 0
law 2149
subst 2140 2142 378 2148 2150
refl 2123
law 2152
subst 2139 2123 378 2151 2153
refl 2070
law 2155
subst 2138 378 2123 2154 2156
subst 2072 2124 2073 2137 2157
subst 2072 2073 547 2122 2158
subst 2069 2070 547 2159 1467
mp 1520 2041 2160
subst 1477 112 42 2161 1467
mp 1449 1470 2162
intro 2163
intro 2164
intro 2165
intro 2166
gen 2167
gen 2168
gen 2169
gen 2170
gen 2171
intro 2172
+ 246 127
s 2174
+ 2175 1
= 2176 1396
imp 2177 89
all 2178
imp 2179 89
+ 1401 2174
= 17 2181
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
imp 2180 2186
imp 2187 89
imp 2188 89
imp 1393 2189
imp 2190 89
imp 2191 89
imp 394 2192
imp 2193 89
imp 2194 89
imp 377 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
= 245 1492
imp 2204 89
all 2205
imp 2206 89
+ 1497 127
= 17 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
imp 2207 2213
imp 2214 89
imp 2215 89
imp 1488 2216
imp 2217 89
imp 2218 89
imp 394 2219
imp 2220 89
imp 2221 89
imp 377 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
= 440 1492
imp 2231 89
all 2232
imp 2233 89
+ 1497 112
= 17 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2234 2240
imp 2241 89
imp 2242 89
imp 1488 2243
imp 2244 89
imp 2245 89
imp 394 2246
imp 2247 89
imp 2248 89
imp 377 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 104
imp 2230 2258
= 245 1686
imp 2260 89
all 2261
imp 2262 89
+ 1691 127
= 17 2264
imp 2265 89
all 2266
imp 2267 89
imp 2268 89
imp 2263 2269
imp 2270 89
imp 2271 89
imp 1683 2272
imp 2273 89
imp 2274 89
imp 394 2275
imp 2276 89
imp 2277 89
imp 377 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 1714 104
imp 2286 2287
all 2288
spec 745 395 1467
spec 2289 1 2290
spec 2259 18 2291
mp 1424 2292 1467
= 1489 1568
imp 2294 89
all 2295
imp 2296 89
+ 1573 588
= 17 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2297 2303
imp 2304 89
imp 2305 89
imp 1566 2306
imp 2307 89
imp 2308 89
imp 394 2309
imp 2310 89
imp 2311 89
imp 377 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
= 440 1530
imp 2321 89
all 2322
imp 2323 89
+ 1535 112
= 17 2325
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
imp 2324 2330
imp 2331 89
imp 2332 89
imp 1528 2333
imp 2334 89
imp 2335 89
imp 394 2336
imp 2337 89
imp 2338 89
imp 377 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
+ 588 112
s 2348
+ 2349 1
= 2350 1492
imp 2351 89
all 2352
imp 2353 89
+ 1497 2348
= 17 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2354 2360
imp 2361 89
imp 2362 89
imp 1488 2363
imp 2364 89
imp 2365 89
imp 394 2366
imp 2367 89
imp 2368 89
imp 377 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2347 2377
imp 2320 2378
= 440 1646
imp 2380 89
all 2381
imp 2382 89
+ 1651 112
= 17 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2383 2389
imp 2390 89
imp 2391 89
imp 1644 2392
imp 2393 89
imp 2394 89
imp 394 2395
imp 2396 89
imp 2397 89
imp 377 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
= 1297 1686
imp 2407 89
all 2408
imp 2409 89
+ 1691 1295
= 17 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
imp 2410 2416
imp 2417 89
imp 2418 89
imp 1683 2419
imp 2420 89
imp 2421 89
imp 394 2422
imp 2423 89
imp 2424 89
imp 377 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2406 2433
imp 1635 2434
all 2435
spec 1328 112 1467
spec 2436 17 2437
spec 2379 5 2438
mp 1357 2439 1467
mp 1384 2440 1467
mp 2203 2293 2441
intro 2442
intro 2443
intro 2444
gen 2445
gen 2446
gen 2447
gen 2448
mp 1432 2173 2449
intro 2450
= 440 591
imp 2452 89
all 2453
imp 2454 89
+ 596 112
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 2463 89
imp 587 2464
imp 2465 89
imp 2466 89
imp 394 2467
imp 2468 89
imp 2469 89
imp 377 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
= 1254 1396
imp 2479 89
all 2480
imp 2481 89
+ 1401 1252
= 17 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2482 2488
imp 2489 89
imp 2490 89
imp 1393 2491
imp 2492 89
imp 2493 89
imp 394 2494
imp 2495 89
imp 2496 89
imp 377 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2478 2506
imp 2507 89
imp 2508 89
all 2509
= 1254 1492
imp 2511 89
all 2512
imp 2513 89
+ 1497 1252
= 17 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2514 2520
imp 2521 89
imp 2522 89
imp 1488 2523
imp 2524 89
imp 2525 89
imp 394 2526
imp 2527 89
imp 2528 89
imp 377 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 1596 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 659 2543
spec 1293 17 1467
spec 2544 1 2545
mp 812 2546 1467
+ 112 246
s 2548
+ 2549 1
= 2550 1492
imp 2551 89
all 2552
imp 2553 89
+ 1497 2548
= 17 2555
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
imp 2554 2560
imp 2561 89
imp 2562 89
imp 1488 2563
imp 2564 89
imp 2565 89
imp 394 2566
imp 2567 89
imp 2568 89
imp 377 2569
imp 2570 89
imp 2571 89
all 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
= 245 1568
imp 2578 89
all 2579
imp 2580 89
+ 1573 127
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2581 2587
imp 2588 89
imp 2589 89
imp 1566 2590
imp 2591 89
imp 2592 89
imp 394 2593
imp 2594 89
imp 2595 89
imp 377 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 1596 104
imp 2604 2605
= 440 1607
imp 2607 89
all 2608
imp 2609 89
+ 1612 112
= 17 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2610 2616
imp 2617 89
imp 2618 89
imp 1605 2619
imp 2620 89
imp 2621 89
imp 394 2622
imp 2623 89
imp 2624 89
imp 377 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 104
imp 1635 2634
all 2635
spec 745 112 1467
spec 2636 1 2637
spec 2606 17 2638
mp 2478 1467 1467
intro 2640
intro 2641
mp 2507 1467 2642
intro 2643
dne 2644
mp 2478 2639 2645
mp 1357 2646 1467
mp 2505 1467 1467
intro 2648
intro 2649
mp 2507 1467 2650
intro 2651
dne 2652
subst 2577 1 17 2647 2653
mp 2203 1467 2654
intro 2655
gen 2656
mp 2510 2547 2657
intro 2658
dne 2659
intro 2660
intro 2661
gen 2662
gen 2663
gen 2664
mp 1329 2451 2665
intro 2666
= 2550 1396
imp 2668 89
all 2669
imp 2670 89
+ 1401 2548
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
imp 2679 89
imp 1393 2680
imp 2681 89
imp 2682 89
imp 394 2683
imp 2684 89
imp 2685 89
imp 377 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2478 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
+ 112 588
s 2701
+ 2702 1
= 2703 1492
imp 2704 89
all 2705
imp 2706 89
+ 1497 2701
= 17 2708
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
imp 2707 2713
imp 2714 89
imp 2715 89
imp 1488 2716
imp 2717 89
imp 2718 89
imp 394 2719
imp 2720 89
imp 2721 89
imp 377 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 1596 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
* 247 17
s 2737
= 7 2738
imp 2739 89
all 2740
imp 2741 89
* 1 2738
+ 2743 5
= 112 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2742 2749
imp 2750 89
imp 2751 89
all 2752
= 246 306
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
imp 304 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
all 2763
spec 534 5 1467
spec 2764 1 2765
spec 532 112 2766
+ 112 536
s 2768
+ 2769 1
= 2770 1686
imp 2771 89
all 2772
imp 2773 89
+ 1691 2768
= 17 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2774 2780
imp 2781 89
imp 2782 89
imp 1683 2783
imp 2784 89
imp 2785 89
imp 394 2786
imp 2787 89
imp 2788 89
imp 377 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
imp 2633 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
spec 2801 1 1467
= 127 370
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 368 2809
imp 2810 89
= 127 387
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 385 2816
imp 2817 89
= 536 335
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 333 2823
imp 2824 89
= 536 408
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 406 2830
imp 2831 89
= 536 426
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
imp 424 2837
imp 2838 89
imp 2832 2839
imp 2825 2840
imp 583 2841
all 2842
all 2843
all 2844
= 169 591
imp 2846 89
all 2847
imp 2848 89
+ 596 17
= 127 2850
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
imp 2849 2855
imp 2856 89
imp 2857 89
imp 2845 2858
imp 2859 89
imp 2860 89
imp 2818 2861
imp 2862 89
imp 2863 89
imp 2811 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
spec 1594 17 1467
* 51 17
s 2871
= 362 2872
imp 2873 89
all 2874
imp 2875 89
* 1 2872
+ 2877 0
= 112 2878
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2876 2883
imp 2884 89
* 378 17
s 2886
= 379 2887
imp 2888 89
all 2889
imp 2890 89
* 1 2887
+ 2892 51
= 112 2893
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
imp 2891 2898
imp 2899 89
= 169 925
imp 2901 89
all 2902
imp 2903 89
* 1 925
+ 2905 17
= 588 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2904 2911
imp 2912 89
* 395 246
s 2914
= 7 2915
imp 2916 89
all 2917
imp 2918 89
* 1 2915
+ 2920 5
= 588 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2919 2926
imp 2927 89
* 418 246
s 2929
= 417 2930
imp 2931 89
all 2932
imp 2933 89
* 1 2930
+ 2935 18
= 588 2936
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
imp 2934 2941
imp 2942 89
imp 2928 2943
imp 2913 2944
imp 680 2945
all 2946
all 2947
all 2948
imp 2949 2752
imp 2950 89
imp 2951 89
imp 2900 2952
imp 2953 89
imp 2954 89
imp 2885 2955
imp 2956 89
spec 2867 5 1467
mp 2885 1467 1467
mp 2900 1467 1467
+ 547 1
= 2961 620
imp 2962 89
all 2963
imp 2964 89
* 244 588
s 2966
= 440 2967
imp 2968 89
all 2969
imp 2970 89
* 1 2967
+ 2972 112
= 536 2973
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
imp 2971 2978
imp 2979 89
* 547 588
s 2981
= 7 2982
imp 2983 89
all 2984
imp 2985 89
* 1 2982
+ 2987 5
= 536 2988
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
imp 2986 2993
imp 2994 89
s 135
+ 2996 1
* 548 588
s 2998
= 2997 2999
imp 3000 89
all 3001
imp 3002 89
* 1 2999
+ 3004 135
= 536 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3003 3010
imp 3011 89
imp 2995 3012
imp 2980 3013
imp 2965 3014
+ 755 1
= 3016 1479
imp 3017 89
all 3018
imp 3019 89
* 247 536
s 3021
= 169 3022
imp 3023 89
all 3024
imp 3025 89
* 1 3022
+ 3027 17
= 676 3028
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
imp 3026 3033
imp 3034 89
* 755 536
s 3036
= 7 3037
imp 3038 89
all 3039
imp 3040 89
* 1 3037
+ 3042 5
= 676 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3041 3048
imp 3049 89
* 1255 536
s 3051
= 417 3052
imp 3053 89
all 3054
imp 3055 89
* 1 3052
+ 3057 18
= 676 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3056 3063
imp 3064 89
imp 3050 3065
imp 3035 3066
imp 3020 3067
all 3068
* 267 676
s 3070
= 169 3071
imp 3072 89
all 3073
imp 3074 89
* 1 3071
+ 3076 17
= 579 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3075 3082
imp 3083 89
* 395 676
s 3085
= 7 3086
imp 3087 89
all 3088
imp 3089 89
* 1 3086
+ 3091 5
= 579 3092
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
imp 3090 3097
imp 3098 89
* 418 676
s 3100
= 417 3101
imp 3102 89
all 3103
imp 3104 89
* 1 3101
+ 3106 18
= 579 3107
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
imp 3105 3112
imp 3113 89
imp 3099 3114
imp 3084 3115
imp 1640 3116
all 3117
all 3118
spec 3119 17 1467
spec 3069 5 3120
spec 3015 1 3121
+ 676 1
= 3123 746
imp 3124 89
all 3125
imp 3126 89
= 2961 579
imp 3128 89
all 3129
imp 3130 89
+ 579 1
= 3132 5
imp 3133 89
all 3134
imp 3135 89
= 2961 5
imp 3137 89
all 3138
imp 3139 89
imp 3136 3140
imp 3131 3141
= 3016 17
imp 3143 89
all 3144
imp 3145 89
= 3016 5
imp 3147 89
all 3148
imp 3149 89
imp 108 3150
imp 3146 3151
all 3152
s 168
spec 125 3154 1467
spec 3153 536 3155
spec 3142 537 3156
mp 680 3157 1467
spec 102 536 1467
mp 3127 3158 3159
mp 750 3122 3160
mp 2913 3161 1467
mp 2928 3162 1467
intro 3163
intro 3164
intro 3165
gen 3166
gen 3167
gen 3168
mp 2949 1467 3169
mp 2751 3170 1467
intro 3171
mp 2951 2960 3172
intro 3173
mp 2954 2959 3174
intro 3175
mp 2957 2958 3176
intro 3177
mp 2869 2870 3178
intro 3179
mp 1596 1467 3180
= 169 1385
imp 3182 89
all 3183
imp 3184 89
imp 1052 313
imp 3185 3186
all 3187
all 3188
imp 3189 89
imp 2715 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
= 169 1480
imp 3198 89
all 3199
imp 3200 89
imp 3201 1148
all 3202
all 3203
imp 3204 89
imp 1699 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
+ 1 112
imp 1179 313
imp 1132 3215
all 3216
all 3217
imp 3218 89
imp 1128 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
all 3227
= 1478 1140
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 1138 3233
imp 3234 89
imp 3235 313
imp 1132 3236
all 3237
all 3238
imp 3239 89
imp 1128 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3245 89
all 3246
imp 3247 89
all 3248
all 3249
spec 1163 17 1467
spec 3250 5 3251
spec 3228 547 3252
spec 3213 3214 3253
+ 127 536
s 3255
+ 3256 1
= 3257 1686
imp 3258 89
all 3259
imp 3260 89
+ 1691 3255
= 17 3262
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
imp 3261 3267
imp 3268 89
imp 3269 89
imp 1683 3270
imp 3271 89
imp 3272 89
imp 394 3273
imp 3274 89
imp 3275 89
imp 377 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
+ 246 676
s 3285
+ 3286 1
= 3287 1808
imp 3288 89
all 3289
imp 3290 89
+ 1813 3285
= 17 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3291 3297
imp 3298 89
imp 3299 89
imp 1805 3300
imp 3301 89
imp 3302 89
imp 394 3303
imp 3304 89
imp 3305 89
imp 377 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
= 112 370
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 368 3319
imp 3320 89
= 112 387
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
imp 385 3326
imp 3327 89
= 588 335
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
imp 333 3333
imp 3334 89
= 588 408
imp 3336 89
all 3337
imp 3338 89
imp 3339 89
imp 406 3340
imp 3341 89
= 588 426
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 424 3347
imp 3348 89
imp 3342 3349
imp 3335 3350
imp 1679 3351
all 3352
all 3353
all 3354
= 112 3262
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3261 3360
imp 3361 89
imp 3362 89
imp 3355 3363
imp 3364 89
imp 3365 89
imp 3328 3366
imp 3367 89
imp 3368 89
imp 3321 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
spec 3312 5 1467
spec 3372 1 1467
* 51 127
s 3377
= 362 3378
imp 3379 89
all 3380
imp 3381 89
* 1 3378
+ 3383 0
= 246 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3382 3389
imp 3390 89
= 362 538
imp 3392 89
all 3393
imp 3394 89
= 362 1243
imp 3396 89
all 3397
imp 3398 89
* 51 246
s 3400
= 7 3401
imp 3402 89
all 3403
imp 3404 89
* 1 3401
+ 3406 5
= 588 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3405 3412
imp 3413 89
= 7 2872
imp 3415 89
all 3416
imp 3417 89
+ 2877 5
= 112 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3418 3424
imp 3425 89
imp 3414 3426
imp 3399 3427
spec 3188 0 1467
spec 3428 0 3429
spec 511 589 1467
mp 3395 3430 3431
mp 3391 3432 1467
mp 377 1467 3433
* 378 127
s 3435
= 379 3436
imp 3437 89
all 3438
imp 3439 89
* 1 3436
+ 3441 51
= 246 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3440 3447
imp 3448 89
= 379 538
imp 3450 89
all 3451
imp 3452 89
= 379 1243
imp 3454 89
all 3455
imp 3456 89
* 378 246
s 3458
= 7 3459
imp 3460 89
all 3461
imp 3462 89
* 1 3459
+ 3464 5
= 588 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3463 3470
imp 3471 89
= 7 2887
imp 3473 89
all 3474
imp 3475 89
+ 2892 5
= 112 3477
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
imp 3476 3482
imp 3483 89
imp 3472 3484
imp 3457 3485
spec 3188 51 1467
spec 3486 51 3487
= 362 537
imp 3489 89
all 3490
imp 3491 89
= 379 6
imp 3493 89
all 3494
imp 3495 89
imp 829 3496
spec 175 51 1467
spec 3497 589 3498
spec 511 588 1467
mp 3492 3499 3500
mp 3453 3488 3501
mp 3449 3502 1467
mp 394 1467 3503
= 17 579
imp 3505 89
* 418 536
s 3507
= 417 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 18
= 676 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
+ 418 1
= 3522 1480
imp 3523 89
all 3524
imp 3525 89
+ 548 1
= 3527 1675
imp 3528 89
all 3529
imp 3530 89
* 548 676
s 3532
= 7 3533
imp 3534 89
all 3535
imp 3536 89
* 1 3533
+ 3538 5
= 579 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3537 3544
imp 3545 89
* 548 246
s 3547
= 7 3548
imp 3549 89
all 3550
imp 3551 89
* 1 3548
+ 3553 5
= 588 3554
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 3552 3559
imp 3560 89
imp 3546 3561
imp 3531 3562
= 169 1797
imp 3564 89
all 3565
imp 3566 89
* 168 579
s 3568
= 7 3569
imp 3570 89
all 3571
imp 3572 89
* 1 3569
+ 3574 5
= 1478 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3573 3580
imp 3581 89
imp 3582 1052
imp 3567 3583
all 3584
spec 3585 3154 1467
spec 3563 8 3586
= 3527 6
imp 3588 89
all 3589
imp 3590 89
imp 3140 3591
spec 175 3154 1467
spec 3592 620 3593
mp 1524 3594 1467
mp 3526 3587 3595
* 395 536
s 3597
= 7 3598
imp 3599 89
all 3600
imp 3601 89
* 1 3598
+ 3603 5
= 676 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
imp 3602 3609
imp 3610 89
* 267 536
s 3612
= 169 3613
imp 3614 89
all 3615
imp 3616 89
* 1 3613
+ 3618 17
= 676 3619
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
imp 3617 3624
imp 3625 89
= 2961 1636
imp 3627 89
all 3628
imp 3629 89
* 244 676
s 3631
= 440 3632
imp 3633 89
all 3634
imp 3635 89
* 1 3632
+ 3637 112
= 579 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3636 3643
imp 3644 89
* 547 676
s 3646
= 7 3647
imp 3648 89
all 3649
imp 3650 89
* 1 3647
+ 3652 5
= 579 3653
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
imp 3651 3658
imp 3659 89
= 2997 3533
imp 3661 89
all 3662
imp 3663 89
+ 3538 135
= 579 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3664 3670
imp 3671 89
imp 3660 3672
imp 3645 3673
imp 3630 3674
= 3016 1758
imp 3676 89
all 3677
imp 3678 89
* 247 579
s 3680
= 169 3681
imp 3682 89
all 3683
imp 3684 89
* 1 3681
+ 3686 17
= 1478 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
imp 3685 3692
imp 3693 89
* 755 579
s 3695
= 7 3696
imp 3697 89
all 3698
imp 3699 89
* 1 3696
+ 3701 5
= 1478 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3700 3707
imp 3708 89
* 1255 579
s 3710
= 417 3711
imp 3712 89
all 3713
imp 3714 89
* 1 3711
+ 3716 18
= 1478 3717
imp 3718 89
all 3719
imp 3720 89
imp 3721 89
imp 3715 3722
imp 3723 89
imp 3709 3724
imp 3694 3725
imp 3679 3726
all 3727
* 267 1478
s 3729
= 169 3730
imp 3731 89
all 3732
imp 3733 89
* 1 3730
+ 3735 17
= 1597 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
imp 3734 3741
imp 3742 89
* 395 1478
s 3744
= 7 3745
imp 3746 89
all 3747
imp 3748 89
* 1 3745
+ 3750 5
= 1597 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3749 3756
imp 3757 89
* 418 1478
s 3759
= 417 3760
imp 3761 89
all 3762
imp 3763 89
* 1 3760
+ 3765 18
= 1597 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3764 3771
imp 3772 89
imp 3758 3773
imp 3743 3774
imp 1884 3775
all 3776
all 3777
spec 3778 17 1467
spec 3728 5 3779
spec 3675 1 3780
mp 1524 3781 1467
= 440 1480
imp 3783 89
all 3784
imp 3785 89
all 3585
= 169 1919
imp 3788 89
all 3789
imp 3790 89
* 168 1478
s 3792
= 7 3793
imp 3794 89
all 3795
imp 3796 89
* 1 3793
+ 3798 5
= 1597 3799
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
imp 3797 3804
imp 3805 89
imp 3806 1147
imp 3791 3807
all 3808
all 3809
= 245 1675
imp 3811 89
all 3812
imp 3813 89
* 244 246
s 3815
= 7 3816
imp 3817 89
all 3818
imp 3819 89
* 1 3816
+ 3821 5
= 588 3822
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
imp 3820 3827
imp 3828 89
= 7 3632
imp 3830 89
all 3831
imp 3832 89
+ 3637 5
= 579 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3833 3839
imp 3840 89
imp 3829 3841
imp 3814 3842
imp 3810 3843
v n14
s 3845
s 3846
= 169 3847
imp 3848 89
all 3849
imp 3850 89
* 168 1597
s 3852
= 7 3853
imp 3854 89
all 3855
imp 3856 89
* 1 3853
+ 3858 5
= 1719 3859
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
imp 3857 3864
imp 3865 89
imp 3866 1179
imp 3851 3867
all 3868
all 3869
imp 1052 3582
imp 3567 3871
imp 3870 3872
all 3873
* 168 1719
s 3875
= 7 3876
imp 3877 89
all 3878
imp 3879 89
* 1 3876
+ 3881 5
= 1841 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3880 3887
imp 3888 89
imp 3889 3582
imp 1037 3890
all 3891
all 3892
imp 1147 3806
imp 1187 3894
imp 3893 3895
all 3896
all 3897
* 168 1841
s 3899
= 7 3900
imp 3901 89
all 3902
imp 3903 89
* 1 3900
+ 3905 5
= 3845 3906
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
imp 3904 3911
imp 3912 89
= 1597 1045
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
imp 1043 3918
imp 3919 89
imp 3913 3920
imp 1037 3921
all 3922
all 3923
= 579 1093
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 1091 3929
imp 3930 89
imp 3931 3866
imp 1187 3932
imp 3924 3933
all 3934
all 3935
all 3936
* 168 3845
s 3938
= 7 3939
imp 3940 89
all 3941
imp 3942 89
v n15
* 1 3939
+ 3945 5
= 3944 3946
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
imp 3943 3951
imp 3952 89
imp 3953 1052
imp 1037 3954
all 3955
all 3956
imp 1194 3889
imp 1187 3958
imp 3957 3959
all 3960
all 3961
all 3962
all 3963
v n16
= 3965 1172
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 1170 3970
imp 3971 89
imp 3972 1052
imp 1037 3973
all 3974
all 3975
= 3845 1045
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
imp 1043 3981
imp 3982 89
imp 1194 3983
imp 1187 3984
imp 3976 3985
all 3986
all 3987
all 3988
all 3989
all 3990
spec 1203 536 1467
spec 3991 588 3992
spec 3964 127 3993
spec 3937 112 3994
spec 3898 1385 3995
spec 3874 17 3996
spec 3844 5 3997
mp 3787 3998 1467
= 440 395
imp 4000 89
all 4001
imp 4002 89
= 245 547
imp 4004 89
all 4005
imp 4006 89
= 245 5
imp 4008 89
all 4009
imp 4010 89
imp 3140 4011
imp 4007 4012
= 1330 17
imp 4014 89
all 4015
imp 4016 89
= 1330 5
imp 4018 89
all 4019
imp 4020 89
imp 108 4021
imp 4017 4022
all 4023
spec 125 168 1467
spec 4024 3154 4025
spec 4013 1385 4026
spec 102 168 1467
mp 4003 4027 4028
mp 1484 4029 1467
mp 3786 3999 4030
mp 342 4031 1467
mp 3626 3782 4032
= 2961 1675
imp 4034 89
all 4035
imp 4036 89
* 547 246
s 4038
= 7 4039
imp 4040 89
all 4041
imp 4042 89
* 1 4039
+ 4044 5
= 588 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4043 4050
imp 4051 89
imp 4052 3660
imp 4037 4053
imp 3810 4054
spec 3874 168 3996
spec 4055 1 4056
mp 3787 4057 1467
mp 1484 4058 1467
mp 415 4059 1467
mp 3611 4033 4060
mp 3521 3596 4061
intro 4062
= 440 1478
imp 4064 89
all 4065
imp 4066 89
= 2961 6
imp 4068 89
all 4069
imp 4070 89
imp 4011 4071
spec 175 168 1467
spec 4072 579 4073
= 113 1478
imp 4075 89
all 4076
imp 4077 89
= 112 1
imp 4079 89
imp 4080 4011
imp 1085 4081
spec 210 17 1467
spec 4082 579 4083
= 440 1479
imp 4085 89
all 4086
imp 4087 89
= 245 6
imp 4089 89
all 4090
imp 4091 89
imp 4092 1085
spec 852 17 1467
spec 4093 579 4094
imp 4071 4011
spec 852 168 1467
spec 4096 620 4097
mp 1484 4098 1467
mp 4088 4095 4099
mp 4078 4084 4100
mp 3506 4101 1467
mp 4067 4074 4102
mp 1524 4063 4103
mp 433 1467 4104
intro 4105
s 216
+ 4107 1
s 6
s 4109
* 4110 246
s 4111
= 4108 4112
imp 4113 89
all 4114
imp 4115 89
* 1 4112
+ 4117 216
= 588 4118
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
imp 4116 4123
imp 4124 89
= 1 112
refl 17
law 4127
subst 4126 17 579 1467 4128
+ 5 17
s 4130
+ 4131 1
s 1675
* 4133 246
s 4134
= 4132 4135
imp 4136 89
all 4137
imp 4138 89
* 1 4135
+ 4140 4130
= 588 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4139 4146
imp 4147 89
* 1479 127
s 4149
= 169 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 17
= 246 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
= 1489 4150
imp 4164 89
all 4165
imp 4166 89
+ 4155 588
= 246 4168
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
* 1636 246
s 4176
= 2042 4177
imp 4178 89
all 4179
imp 4180 89
* 1 4177
+ 4182 536
= 588 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4181 4188
imp 4189 89
= 7 4177
imp 4191 89
all 4192
imp 4193 89
+ 4182 5
= 588 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4194 4200
imp 4201 89
= 588 1
imp 4202 4203
imp 4190 4204
* 1758 588
s 4206
= 169 4207
imp 4208 89
all 4209
imp 4210 89
* 1 4207
+ 4212 17
= 536 4213
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 4211 4218
imp 4219 89
= 7 4207
imp 4221 89
all 4222
imp 4223 89
+ 4212 5
= 536 4225
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 4224 4230
imp 4231 89
imp 4232 104
imp 4220 4233
all 4234
= 7 3613
imp 4236 89
all 4237
imp 4238 89
+ 3618 5
= 676 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 4239 4245
imp 4246 89
imp 4247 104
imp 3626 4248
all 4249
all 4250
= 579 335
imp 4252 89
all 4253
imp 4254 89
imp 4255 89
imp 333 4256
imp 4257 89
= 579 347
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 346 4263
imp 4264 89
imp 4265 104
imp 4258 4266
all 4267
all 4268
all 4269
spec 360 127 1467
spec 4270 112 4271
spec 4251 579 4272
spec 4235 246 4273
spec 4205 5 4274
* 1479 536
s 4276
= 1489 4277
imp 4278 89
all 4279
imp 4280 89
* 1 4277
+ 4282 588
= 676 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4281 4288
imp 4289 89
+ 1479 1
= 4291 1480
imp 4292 89
all 4293
imp 4294 89
+ 1636 1
= 4296 1675
imp 4297 89
all 4298
imp 4299 89
* 1636 676
s 4301
= 7 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 5
= 579 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
imp 4315 4202
imp 4300 4316
spec 3585 579 1467
spec 4317 246 4318
= 4291 1479
imp 4320 89
all 4321
imp 4322 89
= 4296 1636
imp 4324 89
all 4325
imp 4326 89
= 4296 5
imp 4328 89
all 4329
imp 4330 89
imp 4331 4331
imp 4327 4332
+ 1758 1
= 4334 17
imp 4335 89
all 4336
imp 4337 89
= 4334 5
imp 4339 89
all 4340
imp 4341 89
imp 108 4342
imp 4338 4343
all 4344
spec 125 620 1467
spec 4345 620 4346
spec 4333 1385 4347
spec 92 620 1467
mp 4323 4348 4349
spec 102 620 1467
mp 4295 4350 4351
mp 4295 4319 4352
mp 4290 4353 1467
mp 4175 4275 4354
* 6 246
s 4356
= 440 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 112
= 588 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
subst 4370 17 579 1467 1467
mp 4163 4355 4371
+ 536 5
s 4373
+ 4374 1
= 4375 4135
imp 4376 89
all 4377
imp 4378 89
+ 4140 4373
= 588 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4379 4385
imp 4386 89
* 1480 127
s 4388
= 7 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 5
= 246 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
+ 620 1
= 4403 4389
imp 4404 89
all 4405
imp 4406 89
+ 4394 579
= 246 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4407 4413
imp 4414 89
* 1675 246
s 4416
= 4291 4417
imp 4418 89
all 4419
imp 4420 89
* 1 4417
+ 4422 1478
= 588 4423
imp 4424 89
all 4425
imp 4426 89
imp 4427 89
imp 4421 4428
imp 4429 89
= 7 4417
imp 4431 89
all 4432
imp 4433 89
+ 4422 5
= 588 4435
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 4434 4440
imp 4441 89
= 579 1
imp 4442 4443
imp 4430 4444
* 1797 588
s 4446
= 169 4447
imp 4448 89
all 4449
imp 4450 89
* 1 4447
+ 4452 17
= 536 4453
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
imp 4451 4458
imp 4459 89
= 7 4447
imp 4461 89
all 4462
imp 4463 89
+ 4452 5
= 536 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4464 4470
imp 4471 89
imp 4472 104
imp 4460 4473
all 4474
spec 4251 620 4272
spec 4475 676 4476
spec 4445 1 4477
* 1480 536
s 4479
= 4403 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 579
= 676 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
+ 1480 1
= 4494 1480
imp 4495 89
all 4496
imp 4497 89
+ 1675 1
= 4499 1675
imp 4500 89
all 4501
imp 4502 89
* 1675 676
s 4504
= 7 4505
imp 4506 89
all 4507
imp 4508 89
* 1 4505
+ 4510 5
= 579 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
imp 4509 4516
imp 4517 89
imp 4518 4442
imp 4503 4519
spec 3585 620 1467
spec 4520 676 4521
spec 92 1385 1467
mp 4498 4522 4523
mp 4493 4524 1467
mp 4415 4478 4525
* 4109 246
s 4527
= 169 4528
imp 4529 89
all 4530
imp 4531 89
* 1 4528
+ 4533 17
= 588 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
imp 4532 4539
imp 4540 89
subst 4541 17 579 1467 1467
mp 4402 4526 4542
subst 4387 676 1 4543 1467
subst 4148 246 5 4372 4544
subst 4125 579 17 4129 4545
mp 433 1467 4546
intro 4547
mp 3506 4106 4548
intro 4549
dne 4550
intro 4551
intro 4552
intro 4553
gen 4554
gen 4555
gen 4556
mp 1488 1467 4557
mp 2715 4558 1467
intro 4559
mp 2718 3504 4560
intro 4561
mp 2721 3434 4562
intro 4563
mp 2724 3376 4564
intro 4565
mp 3374 3375 4566
intro 4567
intro 4568
mp 3189 1467 1467
intro 4570
intro 4571
mp 3191 1467 4572
intro 4573
dne 4574
mp 3189 4569 4575
intro 4576
mp 2715 1467 1467
intro 4578
intro 4579
mp 3191 1467 4580
intro 4581
dne 4582
mp 2715 4577 4583
intro 4584
mp 3192 4585 1467
mp 3314 1467 4586
intro 4587
gen 4588
mp 3194 1467 4589
intro 4590
dne 4591
mp 3284 1467 4592
intro 4593
gen 4594
mp 3197 3254 4595
intro 4596
dne 4597
mp 2730 3181 4598
intro 4599
mp 2733 2804 4600
intro 4601
mp 2803 1467 4602
intro 4603
gen 4604
mp 2753 2767 4605
intro 4606
dne 4607
intro 4608
mp 1227 1467 1467
intro 4610
intro 4611
mp 1229 1467 4612
intro 4613
dne 4614
mp 1227 4609 4615
intro 4616
mp 1212 1467 1467
intro 4618
intro 4619
mp 1229 1467 4620
intro 4621
dne 4622
mp 1212 4617 4623
intro 4624
mp 1230 1467 1467
intro 4626
intro 4627
mp 1232 1467 4628
intro 4629
dne 4630
mp 1230 4625 4631
intro 4632
mp 394 1467 1467
intro 4634
intro 4635
mp 1232 1467 4636
intro 4637
dne 4638
mp 394 4633 4639
intro 4640
mp 1233 1467 1467
intro 4642
intro 4643
mp 1235 1467 4644
intro 4645
dne 4646
mp 1233 4641 4647
intro 4648
mp 377 1467 1467
intro 4650
intro 4651
mp 1235 1467 4652
intro 4653
dne 4654
mp 377 4649 4655
intro 4656
mp 1236 4657 1467
mp 2736 1467 4658
intro 4659
gen 4660
mp 1238 1467 4661
intro 4662
dne 4663
mp 2700 1467 4664
intro 4665
gen 4666
mp 1241 1467 4667
intro 4668
dne 4669
intro 4670
gen 4671
gen 4672
mp 1294 2667 4673
intro 4674
imp 4247 89
all 4676
imp 1179 89
all 4678
imp 4679 89
= 1478 306
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 304 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
all 4690
spec 534 588 1467
spec 4691 246 4692
spec 4680 5 4693
= 7 925
imp 4695 89
all 4696
imp 4697 89
+ 2905 5
= 588 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4698 4704
imp 4705 89
= 169 2967
imp 4707 89
all 4708
imp 4709 89
+ 2972 17
= 536 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4710 4716
imp 4717 89
= 7 2967
imp 4719 89
all 4720
imp 4721 89
+ 2972 5
= 536 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4722 4728
imp 4729 89
imp 4730 104
imp 4718 4731
= 7 3022
imp 4733 89
all 4734
imp 4735 89
+ 3027 5
= 676 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 4744 104
imp 3035 4745
all 4746
= 7 3071
imp 4748 89
all 4749
imp 4750 89
+ 3076 5
= 579 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4751 4757
imp 4758 89
imp 4759 104
imp 3084 4760
all 4761
all 4762
= 1478 335
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
imp 333 4768
imp 4769 89
= 1478 347
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 346 4775
imp 4776 89
imp 4777 104
imp 4770 4778
all 4779
all 4780
all 4781
spec 360 246 1467
spec 4782 127 4783
spec 4763 17 4784
spec 4747 1 4785
spec 4732 5 4786
= 440 127
imp 4788 89
all 4789
imp 4790 89
= 245 246
imp 4792 89
all 4793
imp 4794 89
imp 3841 4730
imp 4795 4796
imp 3582 1147
imp 1132 4798
all 4799
spec 4800 17 1467
spec 4797 1 4801
mp 4791 4802 1467
mp 4247 4803 1467
mp 4706 4787 4804
mp 2913 4805 1467
subst 3841 1 5 4806 1467
mp 3626 1467 4807
intro 4808
gen 4809
mp 4677 4694 4810
intro 4811
dne 4812
intro 4813
intro 4814
intro 4815
gen 4816
gen 4817
gen 4818
gen 4819
gen 4820
gen 4821
gen 4822
mp 1204 4675 4823
intro 4824
imp 909 868
imp 829 4826
all 4827
+ 246 17
+ 4829 1
= 4830 5
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
imp 4828 4835
imp 4836 89
imp 4837 89
imp 829 4838
imp 4839 89
imp 4840 89
all 4841
+ 2348 1
= 4843 5
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 871 4848
imp 4849 89
imp 4850 89
imp 829 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
spec 881 113 1467
spec 4856 5 4857
= 169 536
imp 4859 89
all 4860
imp 4861 89
imp 4862 3215
all 4863
all 4864
imp 4865 89
imp 699 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 1147 1100
imp 1132 4875
all 4876
all 4877
imp 4878 89
all 4879
= 2013 5
imp 4881 89
all 4882
imp 4883 89
= 8 246
imp 4885 89
all 4886
imp 4887 89
imp 4888 868
imp 829 4889
all 4890
= 2130 5
imp 4892 89
all 4893
imp 4894 89
imp 1179 1100
imp 4862 4896
all 4897
all 4898
imp 4899 89
all 4900
imp 4901 89
imp 4895 4902
imp 4891 4903
imp 829 4904
+ 536 1
= 4906 5
imp 4907 89
all 4908
imp 4909 89
imp 3582 1100
imp 1037 4911
all 4912
all 4913
imp 4914 89
all 4915
imp 4916 89
imp 4910 4917
imp 871 4918
imp 829 4919
all 4920
= 3123 5
imp 4922 89
all 4923
imp 4924 89
imp 3920 1100
imp 1037 4926
all 4927
all 4928
imp 4929 89
all 4930
imp 4931 89
imp 4925 4932
imp 871 4933
imp 829 4934
all 4935
all 4936
spec 1113 127 1467
spec 4937 112 4938
spec 4921 17 4939
spec 4905 1 4940
mp 829 4941 1467
mp 4828 4942 1467
= 2013 4829
imp 4944 89
all 4945
imp 4946 89
= 2130 2348
imp 4948 89
all 4949
imp 4950 89
imp 4847 4895
imp 4951 4952
= 4906 17
imp 4954 89
all 4955
imp 4956 89
imp 108 4910
imp 4957 4958
all 4959
+ 127 5
spec 125 127 1467
spec 4960 4961 4962
spec 4953 1 4963
= 4961 4961
spec 4945 5 1467
refl 4961
law 4967
mp 4965 4966 4968
intro 4969
mp 4947 4964 4970
mp 4834 4971 1467
mp 4884 4943 4972
= 169 676
imp 4974 89
all 4975
imp 4976 89
imp 3582 313
imp 4977 4978
all 4979
all 4980
imp 4981 89
imp 1342 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
* 247 112
s 4991
= 245 4992
imp 4993 89
all 4994
imp 4995 89
* 1 4992
+ 4997 127
= 5 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4996 5003
imp 5004 89
= 7 922
imp 5006 89
all 5007
imp 5008 89
* 1 922
+ 5010 5
= 127 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5009 5016
imp 5017 89
= 112 5011
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5009 5023
imp 5024 89
imp 5018 5025
imp 4862 5026
all 5027
all 5028
imp 5029 89
imp 5005 5030
imp 5031 89
imp 5032 89
all 5033
imp 4888 957
imp 829 5035
all 5036
= 8 588
imp 5038 89
all 5039
imp 5040 89
imp 5041 1023
imp 829 5042
all 5043
* 589 127
s 5045
= 169 5046
imp 5047 89
all 5048
imp 5049 89
* 1 5046
+ 5051 17
= 5 5052
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
imp 5050 5057
imp 5058 89
= 246 1045
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 1043 5064
imp 5065 89
imp 5066 1059
imp 4977 5067
all 5068
all 5069
imp 5070 89
imp 5059 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 864 5076
imp 5044 5077
imp 1019 5078
imp 864 913
imp 829 5080
all 5081
= 5 2906
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 2904 5087
imp 5088 89
= 588 1140
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
imp 1138 5094
imp 5095 89
= 112 1140
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 1138 5101
imp 5102 89
imp 5096 5103
imp 1037 5104
all 5105
all 5106
imp 5107 89
imp 5089 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 909 5113
imp 5082 5114
imp 905 5115
all 5116
spec 1075 1 1467
spec 1074 5 5118
spec 5117 112 5119
spec 5079 17 5120
mp 825 5121 1467
mp 5037 5122 1467
= 4843 17
imp 5124 89
all 5125
imp 5126 89
= 113 2348
imp 5128 89
all 5129
imp 5130 89
+ 536 127
= 128 5132
imp 5133 89
all 5134
imp 5135 89
+ 5132 1
= 5137 5
imp 5138 89
all 5139
imp 5140 89
imp 5141 1085
imp 5136 5142
= 2013 17
imp 5144 89
all 5145
imp 5146 89
imp 108 4884
imp 5147 5148
all 5149
spec 125 17 1467
spec 5150 4829 5151
spec 5143 5 5152
+ 17 246
= 5154 4829
spec 5129 246 1467
= 113 3214
spec 15 17 1467
spec 5157 246 5158
mp 5155 5156 5159
intro 5160
mp 5131 5153 5161
mp 5127 5162 1467
mp 117 5123 5163
= 169 579
imp 5165 89
all 5166
imp 5167 89
imp 3806 313
imp 5168 5169
all 5170
all 5171
imp 5172 89
imp 2305 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
spec 5179 1 1467
imp 1179 5025
imp 4862 5183
all 5184
all 5185
imp 5186 89
imp 5005 5187
imp 5188 89
spec 4985 17 1467
mp 5005 1467 1467
= 440 676
imp 5192 89
all 5193
imp 5194 89
* 267 588
s 5196
= 7 5197
imp 5198 89
all 5199
imp 5200 89
* 1 5197
+ 5202 5
= 246 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5201 5208
imp 5209 89
= 127 5203
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
imp 5201 5215
imp 5216 89
imp 5210 5217
imp 5195 5218
= 246 1140
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 1138 5224
imp 5225 89
imp 5096 5226
imp 5168 5227
all 5228
spec 5229 5 1467
spec 5219 1 5230
mp 4862 5231 1467
* 267 579
s 5233
= 7 5234
imp 5235 89
all 5236
imp 5237 89
* 1 5234
+ 5239 5
= 1478 5240
imp 5241 89
all 5242
imp 5243 89
imp 5244 89
imp 5238 5245
imp 5246 89
imp 5247 5210
imp 5195 5248
imp 3806 5096
imp 5168 5250
all 5251
spec 5252 5 1467
spec 5249 1 5253
mp 4862 5254 1467
mp 1179 5255 1467
mp 5018 5232 5256
intro 5257
intro 5258
gen 5259
gen 5260
mp 5186 5191 5261
intro 5262
mp 5189 5190 5263
intro 5264
mp 4987 5182 5265
intro 5266
intro 5267
mp 5029 1467 1467
intro 5269
intro 5270
mp 5031 1467 5271
intro 5272
dne 5273
mp 5029 5268 5274
intro 5275
intro 5191
intro 5277
mp 5031 1467 5278
intro 5279
dne 5280
mp 5005 5276 5281
intro 5282
mp 5032 5283 1467
mp 5181 1467 5284
intro 5285
gen 5286
mp 5034 5164 5287
intro 5288
dne 5289
mp 4990 1467 5290
intro 5291
gen 5292
mp 4880 4973 5293
intro 5294
dne 5295
intro 5296
mp 4834 1467 1467
intro 5298
intro 5299
mp 4836 1467 5300
intro 5301
dne 5302
mp 4834 5297 5303
intro 5304
mp 4828 1467 1467
intro 5306
intro 5307
mp 4836 1467 5308
intro 5309
dne 5310
mp 4828 5305 5311
intro 5312
mp 4837 1467 1467
intro 5314
intro 5315
mp 4839 1467 5316
intro 5317
dne 5318
mp 4837 5313 5319
intro 5320
mp 829 1467 1467
intro 5322
intro 5323
mp 4839 1467 5324
intro 5325
dne 5326
mp 829 5321 5327
intro 5328
mp 4840 5329 1467
mp 4874 1467 5330
intro 5331
gen 5332
mp 4842 4858 5333
intro 5334
dne 5335
gen 5336
gen 5337
gen 5338
gen 5339
mp 1164 4825 5340
intro 5341
= 169 127
imp 5343 89
all 5344
imp 5345 89
imp 1147 5025
imp 5346 5347
all 5348
all 5349
imp 5350 89
all 5351
imp 5352 89
imp 864 5353
all 5354
= 25 17
imp 5356 89
all 5357
imp 5358 89
spec 5354 5 1467
spec 92 5 1467
mp 5359 5360 5361
intro 5362
= 169 244
imp 5364 89
all 5365
imp 5366 89
imp 5367 5347
all 5368
all 5369
imp 5370 89
all 5371
imp 5372 89
imp 964 5373
imp 5354 5374
all 5375
= 2 17
imp 5377 89
all 5378
imp 5379 89
= 169 0
imp 5381 89
all 5382
imp 5383 89
imp 5384 1101
all 5385
all 5386
imp 5387 89
all 5388
imp 5389 89
imp 5380 5390
ind 5354
= 588 5011
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5009 5397
imp 5398 89
= 0 306
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 304 5404
imp 5405 89
imp 5399 5406
imp 5384 5407
all 5408
all 5409
spec 5388 0 1467
= 169 17
imp 5412 89
all 5413
imp 5414 89
spec 181 5 1467
= 440 0
imp 5417 89
all 5418
imp 5419 89
= 440 5
imp 5421 89
all 5422
imp 5423 89
imp 97 5424
imp 5420 5425
= 245 17
imp 5427 89
all 5428
imp 5429 89
imp 108 4011
imp 5430 5431
all 5432
spec 125 6 1467
spec 5433 0 5434
spec 5426 5 5435
mp 5384 5436 1467
spec 97 5 1467
mp 5380 5437 5438
mp 5415 5416 5439
intro 5440
dne 5441
intro 5442
intro 5443
gen 5444
gen 5445
mp 5410 5411 5446
intro 5447
intro 5448
mp 5391 5392 5449
mp 864 1467 1467
= 169 247
imp 5452 89
all 5453
imp 5454 89
imp 1179 1059
imp 5455 5456
all 5457
all 5458
imp 5459 89
all 5460
imp 5461 89
= 536 5203
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5201 5467
imp 5468 89
imp 5469 89
all 5470
imp 1147 89
all 5472
imp 5473 89
= 579 306
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 304 5479
imp 5480 89
imp 5481 89
all 5482
imp 5483 89
all 5484
spec 534 246 1467
spec 5485 127 5486
spec 5474 5 5487
= 169 589
imp 5489 89
all 5490
imp 5491 89
imp 3582 5103
imp 5492 5493
all 5494
all 5495
imp 5496 89
all 5497
imp 5498 89
= 169 3816
imp 5500 89
all 5501
imp 5502 89
+ 3821 17
= 5 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5503 5509
imp 5510 89
imp 5226 5103
imp 1132 5512
all 5513
all 5514
imp 5515 89
imp 5511 5516
imp 5517 89
imp 5518 89
all 5519
= 362 246
imp 5521 89
all 5522
imp 5523 89
= 59 588
imp 5525 89
all 5526
imp 5527 89
imp 4888 5528
imp 829 5529
all 5530
* 247 588
s 5532
= 169 5533
imp 5534 89
all 5535
imp 5536 89
* 1 5533
+ 5538 17
= 5 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5537 5544
imp 5545 89
= 588 1172
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 1170 5551
imp 5552 89
= 112 1172
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 1170 5558
imp 5559 89
imp 5553 5560
imp 4862 5561
all 5562
all 5563
imp 5564 89
imp 5546 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 4888 5570
imp 5531 5571
imp 5524 5572
= 362 588
imp 5574 89
all 5575
imp 5576 89
= 59 536
imp 5578 89
all 5579
imp 5580 89
imp 864 5581
imp 829 5582
all 5583
= 5 3619
imp 5585 89
all 5586
imp 5587 89
imp 5588 89
imp 3617 5589
imp 5590 89
= 536 3575
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 3573 5596
imp 5597 89
= 112 3575
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 3573 5603
imp 5604 89
imp 5598 5605
imp 1037 5606
all 5607
all 5608
imp 5609 89
imp 5591 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5041 5615
imp 5584 5616
imp 5577 5617
all 5618
= 676 1045
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
imp 1043 5624
imp 5625 89
imp 5626 1059
imp 1037 5627
all 5628
all 5629
imp 5630 89
imp 1033 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 864 5636
imp 1026 5637
imp 1019 5638
all 5639
all 5640
spec 1075 5 1467
spec 5641 112 5642
spec 5619 17 5643
spec 5573 1 5644
mp 905 5645 1467
= 8 536
imp 5647 89
all 5648
imp 5649 89
imp 5650 5528
imp 829 5651
spec 5652 1 1467
mp 829 5653 1467
= 128 588
imp 5655 89
all 5656
imp 5657 89
= 25 246
imp 5659 89
all 5660
imp 5661 89
imp 4884 108
imp 5662 5663
spec 125 1 1467
spec 124 112 5665
spec 5664 246 5666
mp 909 5667 1467
mp 5658 5668 1467
mp 5041 5654 5669
intro 5670
intro 5671
gen 5672
mp 916 5646 5673
= 4906 127
imp 5675 89
all 5676
imp 5677 89
= 25 676
imp 5679 89
all 5680
imp 5681 89
imp 4925 108
imp 5682 5683
spec 124 588 5665
spec 5684 112 5685
* 244 536
s 5687
= 7 5688
imp 5689 89
all 5690
imp 5691 89
* 1 5688
+ 5693 5
= 676 5694
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
imp 5692 5699
imp 5700 89
= 8 676
imp 5702 89
all 5703
imp 5704 89
imp 5701 5705
= 8 579
imp 5707 89
all 5708
imp 5709 89
imp 1179 5710
all 5711
= 8 1478
imp 5713 89
all 5714
imp 5715 89
imp 4687 5716
all 5717
all 5718
spec 1080 588 1467
spec 5719 246 5720
spec 5712 17 5721
spec 5706 1 5722
mp 5469 5723 1467
mp 5650 5686 5724
mp 5678 5725 1467
mp 909 5674 5726
= 169 537
imp 5728 89
all 5729
imp 5730 89
imp 3806 5560
imp 5731 5732
all 5733
all 5734
imp 5735 89
all 5736
imp 5737 89
spec 5736 1 1467
= 5 246
imp 5740 89
= 440 536
imp 5742 89
all 5743
imp 5744 89
= 588 4752
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 4751 5750
imp 5751 89
= 127 4752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 4751 5757
imp 5758 89
imp 5752 5759
imp 5745 5760
= 246 3575
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 3573 5766
imp 5767 89
imp 5598 5768
imp 4977 5769
all 5770
spec 5771 5 1467
spec 5761 1 5772
mp 1132 5773 1467
= 7 3730
imp 5775 89
all 5776
imp 5777 89
+ 3735 5
= 1597 5779
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
imp 5778 5784
imp 5785 89
imp 5786 5752
imp 5745 5787
imp 3866 5598
imp 4977 5789
all 5790
spec 5791 5 1467
spec 5788 1 5792
mp 1132 5793 1467
mp 3582 5794 1467
mp 5226 5774 5795
intro 5796
= 25 588
imp 5798 89
all 5799
imp 5800 89
= 17 1
imp 5802 89
imp 5803 5424
imp 121 5804
spec 210 5 1467
spec 5805 246 5806
= 440 6
imp 5808 89
all 5809
imp 5810 89
imp 5811 121
spec 852 5 1467
spec 5812 246 5813
mp 5492 5814 1467
mp 5801 5807 5815
mp 5741 5816 1467
mp 1132 5797 5817
mp 5103 1467 5818
intro 5819
* 6 676
s 5821
= 169 5822
imp 5823 89
all 5824
imp 5825 89
* 1 5822
+ 5827 17
= 127 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5826 5833
imp 5834 89
refl 5
law 5836
subst 232 5 246 1467 5837
* 589 579
s 5839
= 7 5840
imp 5841 89
all 5842
imp 5843 89
* 1 5840
+ 5845 5
= 1478 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5844 5851
imp 5852 89
* 537 676
s 5854
= 7 5855
imp 5856 89
all 5857
imp 5858 89
* 1 5855
+ 5860 5
= 127 5861
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 5859 5866
imp 5867 89
= 245 5840
imp 5869 89
all 5870
imp 5871 89
+ 5845 127
= 1478 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5872 5878
imp 5879 89
* 537 1478
s 5881
= 1330 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 246
= 1597 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
= 7 5882
imp 5896 89
all 5897
imp 5898 89
+ 5887 5
= 1597 5900
imp 5901 89
all 5902
imp 5903 89
imp 5904 89
imp 5899 5905
imp 5906 89
= 127 1
imp 5907 5908
imp 5895 5909
* 746 1597
s 5911
= 169 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 17
= 1719 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
= 7 5912
imp 5926 89
all 5927
imp 5928 89
+ 5917 5
= 1719 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5929 5935
imp 5936 89
imp 5937 104
imp 5925 5938
all 5939
* 267 1719
s 5941
= 169 5942
imp 5943 89
all 5944
imp 5945 89
* 1 5942
+ 5947 17
= 1841 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5946 5953
imp 5954 89
= 7 5942
imp 5956 89
all 5957
imp 5958 89
+ 5947 5
= 1841 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 5959 5965
imp 5966 89
imp 5967 104
imp 5955 5968
all 5969
all 5970
= 3845 335
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 333 5976
imp 5977 89
= 3845 347
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 346 5983
imp 5984 89
imp 5985 104
imp 5978 5986
all 5987
all 5988
all 5989
spec 360 579 1467
spec 5990 676 5991
spec 5971 246 5992
spec 5940 112 5993
spec 5910 1 5994
mp 5880 5995 1467
mp 5853 5996 1467
subst 5868 112 1 5997 1467
intro 5998
* 6 1478
s 6000
= 169 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 17
= 1597 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
= 1 588
refl 246
law 6016
subst 6015 246 5 5838 6017
subst 6014 5 246 6018 1467
mp 5853 5999 6019
subst 5835 246 5 5838 6020
mp 5103 1467 6021
intro 6022
mp 5741 5820 6023
intro 6024
dne 6025
intro 6026
intro 6027
gen 6028
gen 6029
mp 5496 5739 6030
intro 6031
intro 6032
mp 5515 1467 1467
intro 6034
intro 6035
mp 5517 1467 6036
intro 6037
dne 6038
mp 5515 6033 6039
intro 6040
mp 5511 1467 1467
intro 6042
intro 6043
mp 5517 1467 6044
intro 6045
dne 6046
mp 5511 6041 6047
intro 6048
mp 5518 6049 1467
mp 5738 1467 6050
intro 6051
gen 6052
mp 5520 5727 6053
intro 6054
dne 6055
mp 5499 1467 6056
intro 6057
gen 6058
mp 5471 5488 6059
intro 6060
dne 6061
mp 5462 1467 6062
intro 6063
gen 6064
mp 5352 5451 6065
intro 6066
dne 6067
intro 6068
= 25 168
imp 6070 89
all 6071
imp 6072 89
imp 186 108
imp 6073 6074
spec 124 193 5665
spec 6075 17 6076
spec 102 1 1467
mp 102 6077 6078
mp 964 6079 1467
mp 864 6069 6080
intro 6081
intro 6082
gen 6083
mp 5376 5450 6084
mp 5355 5363 6085
intro 6086
intro 6087
intro 6088
gen 6089
gen 6090
gen 6091
gen 6092
mp 1114 5342 6093
intro 6094
mp 310 1467 1467
intro 6096
intro 6097
mp 312 1467 6098
intro 6099
dne 6100
+ 5 305
= 6102 127
spec 5660 305 1467
* 5 329
+ 17 6105
= 6106 1
= 1 246
refl 127
law 6109
subst 6108 127 306 1467 6110
= 25 42
spec 15 5 1467
spec 6112 305 6113
subst 6107 306 127 6111 6114
mp 6103 6104 6115
intro 6116
mp 5662 1467 6117
intro 6118
gen 6119
mp 309 6101 6120
intro 6121
dne 6122
intro 6123
gen 6124
gen 6125
gen 6126
gen 6127
mp 1081 6095 6128
intro 6129
= 7 127
imp 6131 89
all 6132
imp 6133 89
* 4357 1
* 3816 17
s 6136
= 6135 6137
imp 6138 89
all 6139
imp 6140 89
imp 6134 6141
all 6142
imp 6143 89
all 6144
imp 204 913
imp 829 6146
all 6147
* 6 588
s 6149
* 6150 1
* 5197 17
s 6152
= 6151 6153
imp 6154 89
all 6155
imp 6156 89
imp 964 6157
all 6158
imp 6159 89
all 6160
imp 6161 89
imp 6148 6162
imp 905 6163
spec 981 17 1467
spec 6164 5 6165
mp 1019 6166 1467
mp 1026 6167 1467
= 440 3816
imp 6169 89
all 6170
imp 6171 89
+ 3821 112
= 5 6173
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 6172 6178
imp 6179 89
imp 1147 5103
imp 1132 6181
all 6182
all 6183
imp 6184 89
imp 6180 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
* 329 5
s 6191
* 328 246
+ 6193 17
* 6192 6194
+ 246 6195
= 6196 335
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 333 6201
imp 6202 89
* 5533 112
s 6204
* 5532 536
+ 6206 127
* 6205 6207
+ 536 6208
= 6209 1045
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 1043 6214
imp 6215 89
imp 1052 6216
imp 1037 6217
all 6218
all 6219
imp 6220 89
imp 6203 6221
imp 6222 89
s 314
* 299 127
+ 6225 5
* 6224 6226
+ 127 6227
spec 6188 6228 1467
= 25 328
imp 6230 89
all 6231
imp 6232 89
imp 121 5811
spec 175 5 1467
spec 6234 299 6235
= 128 328
imp 6237 89
all 6238
imp 6239 89
= 25 127
imp 6241 89
all 6242
imp 6243 89
= 113 246
imp 6245 89
all 6246
imp 6247 89
imp 4884 121
imp 6248 6249
= 128 17
imp 6251 89
all 6252
imp 6253 89
imp 108 1085
imp 6254 6255
all 6256
spec 125 5 1467
spec 6257 112 6258
spec 6250 299 6259
mp 6244 6260 1467
+ 3377 1
= 6262 328
imp 6263 89
all 6264
imp 6265 89
= 128 3377
imp 6267 89
all 6268
imp 6269 89
= 2013 3400
imp 6271 89
all 6272
imp 6273 89
+ 3400 1
= 6275 5
imp 6276 89
all 6277
imp 6278 89
imp 6279 4884
imp 6274 6280
= 2130 17
imp 6282 89
all 6283
imp 6284 89
imp 108 4895
imp 6285 6286
all 6287
* 51 112
spec 125 112 1467
spec 6288 6289 6290
spec 6281 299 6291
= 112 6289
imp 5908 4884
spec 110 112 1467
spec 6294 6289 6295
= 1 3377
spec 56 112 1467
refl 6289
law 6299
subst 6297 6289 112 6298 6300
mp 6293 6296 6301
mp 6270 6292 6302
= 128 127
imp 6304 89
all 6305
imp 6306 89
= 362 267
imp 6308 89
all 6309
imp 6310 89
= 362 244
imp 6312 89
all 6313
imp 6314 89
= 6275 252
imp 6316 89
all 6317
imp 6318 89
imp 4884 6319
imp 6315 6320
= 362 247
imp 6322 89
all 6323
imp 6324 89
+ 2871 1
= 6326 685
imp 6327 89
all 6328
imp 6329 89
imp 108 6330
imp 6325 6331
all 6332
= 6326 148
imp 6334 89
all 6335
imp 6336 89
imp 108 6337
imp 1019 6338
all 6339
all 6340
spec 157 51 1467
spec 6341 168 6342
spec 6333 112 6343
spec 6321 112 6344
spec 511 17 1467
mp 6311 6345 6346
spec 92 112 1467
mp 6307 6347 6348
mp 6266 6303 6349
mp 6240 6261 6350
mp 6233 6236 6351
mp 333 1467 6352
* 1 6226
+ 6354 127
* 6355 300
+ 6356 5
= 6228 6357
spec 6198 6355 1467
s 996
* 6360 6194
+ 246 6361
* 1 6194
+ 6363 246
* 6364 329
+ 6365 17
= 6362 6366
* 3816 1
s 6368
* 3815 588
+ 6370 5
* 6369 6371
+ 588 6372
* 1 6371
+ 6374 588
* 6375 3816
+ 6376 5
= 6373 6377
all 6378
* 5533 1
s 6380
* 5532 17
+ 6382 5
* 6381 6383
+ 17 6384
* 1 6383
+ 6386 17
* 6387 5533
+ 6388 5
= 6385 6389
all 6390
all 6391
spec 994 299 1467
spec 6392 127 6393
spec 6379 5 6394
spec 6367 1 6395
mp 6358 6359 6396
intro 6397
mp 6200 6353 6398
intro 6399
mp 6203 1467 6400
* 1039 1
= 6402 6208
imp 6403 89
all 6404
imp 6405 89
* 3613 1
= 6407 5
imp 6408 89
all 6409
imp 6410 89
+ 676 5
= 6412 3619
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 3617 6417
imp 6418 89
imp 6411 6419
imp 3626 6420
+ 6370 112
* 6137 6422
= 169 3632
imp 6424 89
all 6425
imp 6426 89
+ 3637 17
= 579 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6427 6433
imp 6434 89
* 3632 1
= 6436 5
imp 6437 89
all 6438
imp 6439 89
+ 579 5
= 6441 6428
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6427 6446
imp 6447 89
imp 6440 6448
imp 6435 6449
all 6450
= 169 5234
imp 6452 89
all 6453
imp 6454 89
+ 5239 17
= 1478 6456
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
imp 6455 6461
imp 6462 89
* 5234 1
= 6464 5
imp 6465 89
all 6466
imp 6467 89
+ 1478 5
= 6469 6456
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6455 6474
imp 6475 89
imp 6468 6476
imp 6463 6477
all 6478
all 6479
= 1597 335
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 333 6485
imp 6486 89
+ 1597 5
= 6488 335
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 333 6493
imp 6494 89
imp 1000 6495
imp 6487 6496
all 6497
all 6498
all 6499
spec 1014 588 1467
spec 6500 246 6501
spec 6480 5 6502
spec 6451 1 6503
spec 6421 6423 6504
mp 1052 6505 1467
= 6402 6205
imp 6507 89
all 6508
imp 6509 89
* 589 536
s 6511
* 6512 127
s 6513
= 6407 6514
imp 6515 89
all 6516
imp 6517 89
* 6514 5
= 6407 6519
imp 6520 89
all 6521
imp 6522 89
imp 6518 6523
= 6436 17
imp 6525 89
all 6526
imp 6527 89
= 6436 69
imp 6529 89
all 6530
imp 6531 89
imp 6528 6532
all 6533
spec 849 4357 1467
spec 6534 6137 6535
spec 6524 6422 6536
= 7 588
imp 6538 89
all 6539
imp 6540 89
* 6 536
s 6542
* 6543 1
= 6544 6514
imp 6545 89
all 6546
imp 6547 89
imp 6541 6548
spec 6549 5 1467
mp 1037 6550 1467
mp 6510 6537 6551
mp 6406 6506 6552
intro 6553
intro 6554
gen 6555
gen 6556
mp 6220 6401 6557
intro 6558
mp 6223 6229 6559
intro 6560
mp 6190 1467 6561
intro 6562
gen 6563
mp 6145 6168 6564
intro 6565
dne 6566
intro 6567
intro 6568
intro 6569
gen 6570
gen 6571
gen 6572
gen 6573
mp 1076 6130 6574
intro 6575
mp 333 1467 1467
intro 6577
intro 6578
mp 341 1467 6579
intro 6580
dne 6581
mp 333 1467 6582
mp 339 1467 1467
intro 6584
intro 6585
mp 341 1467 6586
intro 6587
dne 6588
+ 588 17
= 6590 6173
imp 6591 89
all 6592
imp 6593 89
= 6368 17
imp 6595 89
all 6596
+ 536 112
+ 5538 127
= 6598 6599
imp 6600 89
all 6601
imp 6602 89
* 8 3816
+ 6604 112
= 6590 6605
spec 6601 8 1467
* 18 5533
+ 6608 127
= 3214 6609
* 5 3816
+ 6611 112
= 1 536
refl 588
law 6614
subst 6613 588 6612 1467 6615
* 17 5533
+ 6617 127
+ 6618 1
= 6619 6609
* 5533 5
= 1 6621
refl 6368
law 6623
subst 6622 6368 17 1467 6624
subst 4126 17 6368 6625 4128
+ 6618 6621
= 6627 1
* 127 246
* 1 6629
* 1 246
* 5 6629
* 5 246
+ 6633 112
+ 6632 6634
+ 5 6635
+ 6631 6636
+ 6630 6637
+ 1 6638
= 1 6609
= 6609 1
+ 6632 6633
+ 5 6642
+ 6631 6643
+ 6630 6644
+ 1 6645
+ 6646 112
* 246 588
* 5 6648
* 5 588
* 17 6648
* 17 588
+ 6651 6652
+ 17 6653
+ 6650 6654
+ 6649 6655
+ 5 6656
+ 6657 127
= 6658 1
+ 6645 112
+ 1 6660
+ 6656 127
+ 5 6662
= 6663 8
= 6662 1
+ 6644 112
+ 6630 6666
+ 6655 127
+ 6649 6668
+ 6649 1
= 6669 6670
= 6668 1
+ 6643 112
+ 6631 6673
+ 6654 127
+ 6650 6675
+ 6650 1
= 6676 6677
= 6675 1
+ 6642 112
+ 5 6680
+ 6653 127
+ 17 6682
= 6683 25
+ 6653 1
+ 6652 1
+ 6651 6686
= 6685 6687
* 588 536
* 112 6689
+ 6690 5
+ 6691 1
+ 6690 8
= 6692 6693
all 6694
spec 23 6632 1467
spec 6695 6633 6696
spec 6688 112 6697
refl 6681
law 6699
subst 6684 6680 6635 6698 6700
+ 6654 1
+ 17 6685
= 6702 6703
+ 112 8
= 159 6705
all 6706
spec 23 5 1467
spec 6707 6642 6708
spec 6704 112 6709
subst 6679 6681 6636 6701 6710
refl 6674
law 6712
subst 6678 6673 6636 6711 6713
+ 6655 1
+ 6650 6702
= 6715 6716
* 17 536
+ 6718 5
+ 6719 1
+ 6718 8
= 6720 6721
all 6722
spec 23 6631 1467
spec 6723 6643 6724
spec 6717 112 6725
subst 6672 6674 6637 6714 6726
refl 6667
law 6728
subst 6671 6666 6637 6727 6729
+ 6656 1
+ 6649 6715
= 6731 6732
* 17 6689
+ 6734 5
+ 6735 1
+ 6734 8
= 6736 6737
all 6738
spec 23 6630 1467
spec 6739 6644 6740
spec 6733 112 6741
subst 6665 6667 6638 6730 6742
refl 6661
law 6744
subst 6664 6660 6638 6743 6745
+ 6657 1
+ 5 6731
= 6747 6748
spec 23 1 1467
spec 22 6645 6750
spec 6749 112 6751
subst 6659 6661 6639 6746 6752
+ 1 127
= 6609 6754
= 6608 1
+ 6629 246
+ 51 6757
* 13 6758
+ 6648 588
+ 51 6760
* 4130 6761
= 6762 1
+ 6630 6631
+ 1 6764
+ 6765 6643
+ 6649 6650
+ 5 6767
+ 6768 6654
= 6769 1
+ 6764 6643
+ 1 6771
+ 6767 6654
+ 5 6773
= 6774 8
+ 6767 1
+ 6649 6677
= 6776 6777
spec 6739 6631 6740
spec 6778 6643 6779
refl 6772
law 6781
subst 6775 6771 6645 6780 6782
+ 6768 1
+ 5 6776
= 6784 6785
spec 22 6764 6750
spec 6786 6643 6787
subst 6770 6772 6646 6783 6788
* 1 6758
* 5 6758
+ 6790 6791
* 5 6761
* 17 6761
+ 6793 6794
= 6795 1
+ 6765 6791
+ 6768 6794
= 6798 6784
= 6794 1
* 5 51
* 5 6757
+ 6801 6802
* 17 51
* 17 6760
+ 6804 6805
= 6806 1
+ 5 6802
+ 17 6805
= 6809 25
+ 6648 1
* 17 6811
+ 6651 70
= 6812 6813
* 112 8
+ 148 838
= 6815 6816
all 6817
spec 74 5 1467
spec 6818 6629 6819
spec 6814 246 6820
refl 6808
law 6822
subst 6810 6802 6642 6821 6823
+ 1 6805
= 6806 6825
spec 53 5 1467
refl 6803
law 6828
subst 6826 6801 5 6827 6829
subst 6807 6808 6643 6824 6830
* 17 362
+ 6804 70
= 6832 6833
spec 6818 51 6819
spec 6834 6757 6835
subst 6800 6803 6643 6831 6836
refl 6797
law 6838
subst 6799 6791 6643 6837 6839
+ 1 6794
= 6795 6841
= 6793 1
* 1 6757
+ 52 6844
* 5 6760
+ 6801 6846
= 6847 1
+ 1 6844
+ 5 6846
= 6850 8
* 5 6811
+ 6649 59
= 6852 6853
spec 74 1 1467
spec 73 6629 6855
spec 6854 246 6856
refl 6849
law 6858
subst 6851 6844 6764 6857 6859
+ 1 6846
= 6847 6861
spec 53 1 1467
refl 6845
law 6864
subst 6862 52 1 6863 6865
subst 6848 6849 6765 6860 6866
* 5 362
+ 6801 59
= 6868 6869
spec 73 51 6855
spec 6870 6757 6871
subst 6843 6845 6765 6867 6872
refl 6792
law 6874
subst 6842 6790 6765 6873 6875
subst 6796 6797 6766 6840 6876
* 4130 1
+ 59 70
= 6878 6879
spec 80 1 1467
spec 79 5 6881
spec 6880 6758 6882
subst 6763 6792 6766 6877 6883
subst 6763 6766 6646 6789 6884
* 13 3816
* 4130 5533
= 6887 6878
= 5533 1
+ 6757 51
+ 6760 51
= 6891 1
+ 6629 2077
+ 6648 362
+ 51 6811
= 6894 6895
+ 6689 8
+ 6689 1
+ 5 6898
= 6897 6899
all 6900
spec 34 6629 1467
spec 6901 51 6902
spec 6896 246 6903
+ 6629 2008
+ 588 51
+ 6648 6906
= 6907 6811
+ 1 588
= 2130 6909
spec 15 246 1467
spec 6910 51 6911
refl 6905
law 6913
subst 6908 2008 2077 6912 6914
+ 6760 1
+ 6648 2130
= 6916 6917
+ 6689 5
+ 6919 1
= 6920 6897
all 6921
spec 23 6629 1467
spec 6922 246 6923
spec 6918 51 6924
subst 6892 6905 6893 6915 6925
subst 6892 6893 6758 6904 6926
s 6757
= 1 6891
+ 6757 0
s 6930
+ 6760 0
s 6932
= 6933 193
add0 6757
law 6935
refl 6931
law 6937
subst 6934 6930 6757 6936 6938
addS 6757 0
law 6940
subst 6892 6931 6928 6939 6941
refl 6890
law 6943
subst 6929 6890 6928 6942 6944
= 5533 193
= 5532 1
* 2010 246
* 2077 588
= 6949 1
+ 246 6629
spec 6910 6629 6911
+ 3400 6629
* 51 588
+ 6954 6648
+ 1 6648
= 6955 6956
spec 56 246 1467
refl 6953
law 6959
subst 6957 3400 246 6958 6960
* 2077 1
* 246 1
+ 55 6963
= 6962 6964
* 2089 1
+ 55 59
= 6966 6967
all 6968
spec 80 51 1467
spec 6969 127 6970
spec 6965 246 6971
subst 6950 6953 6951 6961 6972
subst 6950 6951 6757 6952 6973
* 1 588
= 5532 6975
refl 3815
law 6977
subst 6976 244 2010 2035 6978
subst 6947 6948 6757 6974 6979
refl 3816
law 6981
subst 6946 3815 6757 6980 6982
subst 6889 6928 6890 6945 6983
subst 6889 6890 6758 6927 6984
refl 6886
law 6986
subst 6888 3816 6758 6985 6987
= 6608 5538
spec 6112 1 6113
refl 6604
law 6991
subst 6989 8 13 6990 6992
subst 6756 6886 6759 6988 6993
subst 6756 6759 6646 6885 6994
refl 6605
law 6996
subst 6755 6604 6646 6995 6997
subst 6641 6647 6639 6753 6998
subst 6640 6605 6639 6999 6997
+ 6636 6765
+ 6652 127
+ 6651 7002
+ 17 7003
+ 7004 6768
= 7005 1
+ 6631 6635
+ 6630 7007
+ 1 7008
+ 5 7009
+ 6650 7003
+ 6649 7011
+ 5 7012
+ 17 7013
= 7014 1
+ 5 7008
+ 1 7016
+ 17 7012
+ 5 7018
= 7019 8
= 7018 1
+ 5 7007
+ 6630 7022
+ 17 7011
+ 6649 7024
= 7025 6670
+ 17 6677
+ 6650 25
= 7027 7028
+ 5 113
= 6705 7030
all 7031
spec 34 5 1467
spec 7032 6631 7033
spec 7029 6635 7034
refl 7023
law 7036
subst 7026 7022 6637 7035 7037
+ 17 6670
+ 6649 25
= 7039 7040
spec 7032 6630 7033
spec 7041 7007 7042
subst 7021 7023 6638 7038 7043
refl 7017
law 7045
subst 7020 7016 6638 7044 7046
spec 7032 1 7033
spec 32 7008 7048
subst 7015 7017 6639 7047 7049
+ 6635 6765
+ 5 7051
+ 7003 6768
+ 17 7053
= 7054 25
= 7053 1
+ 6631 6634
+ 6630 7057
+ 1 7058
+ 6632 7059
+ 6650 7002
+ 6649 7061
+ 5 7062
+ 6651 7063
= 7064 1
+ 6632 7058
+ 1 7066
+ 6651 7062
+ 5 7068
= 7069 8
= 7068 1
+ 6632 7057
+ 6630 7072
+ 6651 7061
+ 6649 7074
= 7075 6670
+ 6651 6677
+ 6651 1
+ 6650 7078
= 7077 7079
+ 6690 1
+ 5 7081
= 6693 7082
all 7083
spec 34 6632 1467
spec 7084 6631 7085
spec 7080 6634 7086
refl 7073
law 7088
subst 7076 7072 7007 7087 7089
+ 6651 6670
+ 6649 7078
= 7091 7092
spec 7084 6630 7085
spec 7093 7057 7094
subst 7071 7073 7008 7090 7095
refl 7067
law 7097
subst 7070 7066 7008 7096 7098
+ 6651 8
+ 5 7078
= 7100 7101
spec 7084 1 7085
spec 7102 7058 7103
subst 7065 7067 7009 7099 7104
+ 6634 6765
+ 6632 7106
+ 7002 6768
+ 6651 7108
= 7109 7078
= 7108 1
+ 6631 112
+ 6630 7112
+ 1 7113
+ 6633 7114
+ 6650 127
+ 6649 7116
+ 5 7117
+ 6652 7118
= 7119 1
+ 6633 7113
+ 1 7121
+ 6652 7117
+ 5 7123
= 7124 8
= 7123 1
+ 6633 7112
+ 6630 7127
+ 6652 7116
+ 6649 7129
= 7130 6670
+ 6652 6677
+ 6650 6686
= 7132 7133
* 112 536
+ 7135 8
+ 7135 1
+ 5 7137
= 7136 7138
all 7139
spec 34 6633 1467
spec 7140 6631 7141
spec 7134 112 7142
refl 7128
law 7144
subst 7131 7127 7057 7143 7145
+ 6652 6670
+ 6649 6686
= 7147 7148
spec 7140 6630 7141
spec 7149 7112 7150
subst 7126 7128 7058 7146 7151
refl 7122
law 7153
subst 7125 7121 7058 7152 7154
+ 6652 8
+ 5 6686
= 7156 7157
spec 7140 1 7141
spec 7158 7113 7159
subst 7120 7122 7059 7155 7160
+ 112 6765
+ 6633 7162
+ 127 6768
+ 6652 7164
= 7165 6686
= 7164 1
+ 112 6764
+ 1 7168
+ 127 6767
+ 5 7170
= 7171 8
= 7170 1
+ 112 6631
+ 6630 7174
+ 127 6650
+ 6649 7176
= 7177 6670
= 128 6754
spec 15 112 1467
spec 7179 6631 7180
refl 7175
law 7182
subst 7178 7174 7112 7181 7183
+ 127 6670
+ 6649 128
= 7185 7186
+ 246 8
+ 5 2013
= 7188 7189
all 7190
spec 34 112 1467
spec 7191 6630 7192
spec 7187 6631 7193
subst 7173 7175 7113 7184 7194
refl 7169
law 7196
subst 7172 7168 7113 7195 7197
+ 127 8
+ 5 128
= 7199 7200
spec 7191 1 7192
spec 7201 6764 7202
subst 7167 7169 7114 7198 7203
refl 7163
law 7205
subst 7166 7162 7114 7204 7206
+ 7002 1
+ 6652 128
= 7208 7209
+ 7135 5
+ 7211 1
= 7212 7136
all 7213
spec 23 6633 1467
spec 7214 112 7215
spec 7210 6765 7216
subst 7111 7163 7115 7207 7217
subst 7111 7115 7059 7161 7218
refl 7107
law 7220
subst 7110 7106 7059 7219 7221
+ 7003 1
+ 6651 7208
= 7223 7224
spec 6695 6634 6696
spec 7225 6765 7226
subst 7056 7107 7060 7222 7227
subst 7056 7060 7009 7105 7228
refl 7052
law 7230
subst 7055 7051 7009 7229 7231
+ 7004 1
+ 17 7223
= 7233 7234
spec 6707 6635 6708
spec 7235 6765 7236
subst 7006 7052 7010 7232 7237
subst 7006 7010 6639 7050 7238
+ 6636 6368
+ 7004 6621
= 7241 7233
= 6621 1
* 6758 1
* 6761 5
= 7245 1
* 6757 1
+ 55 7247
* 6760 5
+ 363 7249
= 7250 1
+ 1 7247
+ 5 7249
= 7253 8
= 7249 1
* 6629 1
+ 7256 6963
* 6648 5
* 588 5
+ 7258 7259
= 7260 1
+ 6630 6963
+ 6649 7259
= 7263 6670
* 588 1
= 7265 6975
spec 66 246 1467
spec 7266 1 7267
refl 7262
law 7269
subst 7264 6963 6631 7268 7270
+ 1 7259
= 7260 7272
= 7258 1
* 127 6631
* 246 6650
= 7276 1
* 1 127
* 7278 246
* 6633 1
* 5 6963
= 7280 7281
spec 86 1 1467
spec 85 127 7283
spec 7282 246 7284
* 127 1
* 7286 246
* 246 5
* 7288 588
= 7289 6975
= 6963 6631
spec 66 127 1467
spec 7291 1 7292
refl 7287
law 7294
subst 7290 7286 7278 7293 7295
= 1 7289
* 7288 1
* 246 59
= 7298 7299
* 7259 1
* 588 59
= 7301 7302
all 7303
spec 86 127 1467
spec 7304 1 7305
spec 7300 246 7306
subst 7297 7287 7275 7307 7295
subst 7277 7287 7279 7296 7308
subst 7277 7279 6630 7285 7309
* 127 6963
* 246 7259
= 7312 6963
refl 7311
law 7314
subst 7313 6963 6631 7268 7315
* 6648 1
* 246 7265
= 7317 7318
spec 7304 246 7305
spec 7319 1 7320
subst 7274 7311 7275 7316 7321
subst 7274 7275 6630 7310 7322
refl 7257
law 7324
subst 7273 7256 6630 7323 7325
subst 7261 7262 6764 7271 7326
* 6760 1
+ 7317 7265
= 7328 7329
* 6919 1
* 6689 1
+ 7332 59
= 7331 7333
all 7334
spec 80 6629 1467
spec 7335 246 7336
spec 7330 1 7337
subst 7255 7257 6764 7327 7338
refl 7252
law 7340
subst 7254 7247 6764 7339 7341
+ 1 7249
= 7250 7343
spec 56 1 1467
refl 7248
law 7346
subst 7344 55 1 7345 7347
subst 7251 7252 6765 7342 7348
* 6761 1
+ 55 7328
= 7350 7351
spec 6969 6757 6970
spec 7352 1 7353
subst 7246 7248 6765 7349 7354
= 6621 64
subst 7356 3816 6758 6985 6624
subst 7243 7244 6765 7355 7357
refl 7240
law 7359
subst 7242 6368 6765 7358 7360
+ 1 6621
= 6627 7362
= 6618 1
= 6618 6754
= 6617 1
= 6617 70
refl 6611
law 7368
subst 7367 3816 6758 6985 7369
subst 7366 6791 6643 6837 7370
refl 6612
law 7372
subst 7365 6611 6643 7371 7373
subst 7364 6673 6636 6711 7374
+ 6612 6368
refl 7376
law 7377
subst 7363 6612 6636 7375 7378
subst 6628 7240 7001 7361 7379
subst 6628 7001 6639 7239 7380
subst 6628 6639 6605 7000 7381
subst 6620 6368 17 6626 7382
subst 6610 6612 588 6616 7383
mp 6606 6607 7384
intro 7385
mp 6603 1467 7386
intro 7387
gen 7388
mp 6597 1467 7389
intro 7390
dne 7391
mp 6594 1467 7392
intro 7393
gen 7394
mp 338 6589 7395
intro 7396
dne 7397
mp 1005 6583 7398
intro 7399
intro 7400
intro 7401
gen 7402
gen 7403
gen 7404
gen 7405
gen 7406
mp 1015 6576 7407
intro 7408
* 127 112
+ 7410 17
* 1115 7411
+ 112 7412
= 7413 1
* 5 112
* 1 7415
* 17 112
* 1 7417
* 112 112
* 17 7419
* 1 7420
+ 17 7417
+ 5 7422
+ 7421 7423
+ 7418 7424
+ 7416 7425
+ 64 7426
* 5 7411
+ 7428 112
* 7429 244
+ 7430 17
= 1 7431
= 7431 1
+ 7421 7422
+ 7418 7434
+ 7416 7435
+ 64 7436
+ 7437 5
* 5 17
* 17 127
* 5 7440
* 112 127
* 5 7442
* 127 127
* 112 7444
* 5 7445
+ 112 7442
+ 7446 7447
+ 7443 7448
+ 7441 7449
+ 7439 7450
+ 7451 17
= 7452 1
+ 7436 5
+ 64 7454
+ 7450 17
+ 7439 7456
+ 7439 1
= 7457 7458
= 7456 1
+ 7435 5
+ 7416 7461
+ 7449 17
+ 7441 7463
+ 7441 1
= 7464 7465
= 7463 1
+ 7434 5
+ 7418 7468
+ 7448 17
+ 7443 7470
+ 7443 1
= 7471 7472
= 7470 1
+ 7422 5
+ 7421 7475
+ 7447 17
+ 7446 7477
+ 7446 1
= 7478 7479
= 7477 1
+ 5 7417
+ 17 7482
+ 112 25
+ 17 113
= 7484 7485
all 7201
spec 34 17 1467
spec 7487 5 7488
spec 7486 7417 7489
+ 7417 5
+ 17 7491
+ 7442 17
+ 112 7493
= 7494 113
+ 7442 1
+ 1 7442
= 7496 7497
spec 15 7417 1467
spec 7498 5 7499
refl 7492
law 7501
subst 7495 7491 7482 7500 7502
+ 7447 1
+ 112 7496
= 7504 7505
+ 4961 1
= 7507 7199
all 7508
spec 23 17 1467
spec 7509 7417 7510
spec 7506 5 7511
subst 7481 7492 7483 7503 7512
subst 7481 7483 7423 7490 7513
refl 7476
law 7515
subst 7480 7475 7423 7514 7516
+ 7448 1
+ 7446 7504
= 7518 7519
* 246 246
* 127 7521
* 17 7522
+ 7523 5
+ 7524 1
+ 7523 8
= 7525 7526
all 7527
spec 23 7421 1467
spec 7528 7422 7529
spec 7520 5 7530
subst 7474 7476 7424 7517 7531
refl 7469
law 7533
subst 7473 7468 7424 7532 7534
+ 7449 1
+ 7443 7518
= 7536 7537
* 17 6629
+ 7539 5
+ 7540 1
+ 7539 8
= 7541 7542
all 7543
spec 23 7418 1467
spec 7544 7434 7545
spec 7538 5 7546
subst 7467 7469 7425 7535 7547
refl 7462
law 7549
subst 7466 7461 7425 7548 7550
+ 7450 1
+ 7441 7536
= 7552 7553
* 112 246
* 17 7555
+ 7556 5
+ 7557 1
+ 7556 8
= 7558 7559
all 7560
spec 23 7416 1467
spec 7561 7435 7562
spec 7554 5 7563
subst 7460 7462 7426 7551 7564
refl 7455
law 7566
subst 7459 7454 7426 7565 7567
+ 7451 1
+ 7439 7552
= 7569 7570
+ 7491 1
+ 7417 8
= 7572 7573
all 7574
spec 23 64 1467
spec 7575 7436 7576
spec 7571 5 7577
subst 7453 7455 7427 7568 7578
= 7431 42
= 7430 1
+ 7418 17
+ 64 7582
+ 51 112
* 7583 7584
+ 7443 112
+ 7439 7586
* 7587 2010
= 7588 1
+ 64 7416
+ 7590 7435
+ 7439 7441
+ 7592 1
+ 7439 7465
= 7593 7594
spec 7575 7416 7576
spec 7595 7435 7596
* 64 7584
* 7582 7584
+ 7598 7599
* 7439 2010
* 7586 2010
+ 7601 7602
= 7603 1
+ 7590 7599
+ 7592 7602
= 7606 7593
= 7602 1
+ 7418 7421
+ 7609 7422
+ 7443 7446
+ 7611 1
+ 7443 7479
= 7612 7613
spec 7544 7421 7545
spec 7614 7422 7615
* 7418 7584
* 17 7584
+ 7617 7618
* 7443 2010
* 112 2010
+ 7620 7621
= 7622 1
+ 7609 7618
+ 7611 7621
= 7625 7612
= 7621 1
+ 6804 7417
* 112 51
+ 7629 7442
= 7630 7497
spec 53 17 1467
refl 7628
law 7633
subst 7631 6804 17 7632 7634
* 112 362
+ 7629 838
= 7636 7637
* 127 8
* 127 5
+ 7640 7286
= 7639 7641
all 7642
spec 74 17 1467
spec 7643 51 7644
spec 7638 112 7645
subst 7627 7628 7422 7635 7646
refl 7624
law 7648
subst 7626 7618 7422 7647 7649
+ 1 7621
= 7622 7651
= 7620 1
* 7418 51
* 7418 112
+ 7654 7655
* 7443 51
* 7443 127
+ 7657 7658
= 7659 1
+ 7418 7655
+ 7443 7658
= 7662 7472
= 7658 1
* 7417 112
* 1 7665
* 7442 127
* 5 7667
= 7668 59
* 7442 1
* 112 7286
= 7670 7671
* 7640 1
* 127 59
= 7673 7674
all 7675
spec 86 17 1467
spec 7676 112 7677
spec 7672 112 7678
refl 7666
law 7680
subst 7669 7665 7420 7679 7681
* 7443 1
* 5 7670
= 7683 7684
spec 85 7417 7283
spec 7685 112 7686
subst 7664 7666 7421 7682 7687
refl 7661
law 7689
subst 7663 7655 7421 7688 7690
+ 1 7658
= 7659 7692
spec 53 7418 1467
refl 7656
law 7695
subst 7693 7654 7418 7694 7696
subst 7660 7661 7609 7691 7697
* 7443 362
+ 7657 7683
= 7699 7700
* 7539 8
* 7539 5
* 7539 1
+ 7703 7704
= 7702 7705
all 7706
spec 74 7418 1467
spec 7707 51 7708
spec 7701 112 7709
subst 7653 7656 7609 7698 7710
refl 7619
law 7712
subst 7652 7617 7609 7711 7713
subst 7623 7624 7610 7650 7714
* 7586 1
+ 7683 838
= 7716 7717
* 7540 1
+ 7704 59
= 7719 7720
all 7721
spec 80 7418 1467
spec 7722 17 7723
spec 7718 7584 7724
subst 7608 7619 7610 7715 7725
subst 7608 7610 7435 7616 7726
refl 7605
law 7728
subst 7607 7599 7435 7727 7729
+ 1 7602
= 7603 7731
= 7601 1
* 64 51
* 64 112
+ 7734 7735
* 7439 51
* 7439 127
+ 7737 7738
= 7739 1
+ 64 7735
+ 7439 7738
= 7742 7458
* 7439 1
* 5 70
= 7744 7745
spec 85 5 7283
spec 7746 112 7747
refl 7741
law 7749
subst 7743 7735 7416 7748 7750
+ 1 7738
= 7739 7752
spec 53 64 1467
refl 7736
law 7755
subst 7753 7734 64 7754 7756
subst 7740 7741 7590 7751 7757
* 7439 362
+ 7737 7744
= 7759 7760
* 7417 8
* 7417 5
* 7417 1
+ 7763 7764
= 7762 7765
all 7766
spec 74 64 1467
spec 7767 51 7768
spec 7761 112 7769
subst 7733 7736 7590 7758 7770
refl 7600
law 7772
subst 7732 7598 7590 7771 7773
subst 7604 7605 7591 7730 7774
* 7587 1
+ 7744 7716
= 7776 7777
* 7491 1
+ 7764 59
= 7779 7780
all 7781
spec 80 64 1467
spec 7782 7582 7783
spec 7778 7584 7784
subst 7589 7600 7591 7775 7785
subst 7589 7591 7437 7597 7786
* 7583 267
* 7587 244
= 7789 7776
= 244 1
+ 112 51
spec 7179 51 7180
= 1 2007
= 2007 1
+ 112 0
s 7796
= 2020 193
add0 112
law 7799
refl 7797
law 7801
subst 7798 7796 112 7800 7802
addS 112 0
law 7804
subst 7795 7797 267 7803 7805
refl 7792
law 7807
subst 7794 7792 267 7806 7808
subst 7791 7792 7584 7793 7809
refl 7788
law 7811
subst 7790 267 7584 7810 7812
* 1 244
= 7430 7814
= 7429 1
+ 64 7418
+ 7817 17
+ 7439 7443
+ 7819 1
+ 7439 7472
= 7820 7821
spec 7575 7418 7576
spec 7822 17 7823
= 7429 3214
= 7428 1
* 1 7482
* 5 25
+ 7439 59
= 7828 7829
spec 73 5 6855
spec 7830 7417 7831
= 7428 59
= 7411 1
= 7411 42
= 7286 7278
spec 66 112 1467
spec 7836 17 7837
refl 984
law 7839
subst 7835 894 7417 7838 7840
subst 7834 7491 7482 7500 7841
refl 987
law 7843
subst 7833 984 7482 7842 7844
subst 7826 7827 7817 7832 7845
refl 988
law 7847
subst 7825 987 7817 7846 7848
subst 7816 7818 7583 7824 7849
refl 989
law 7851
subst 7815 988 7583 7850 7852
subst 7581 7788 7585 7813 7853
subst 7581 7585 7437 7787 7854
refl 990
law 7856
subst 7580 989 7437 7855 7857
subst 7433 7438 7427 7579 7858
subst 7432 990 7427 7859 7857
+ 7421 7482
+ 7418 7861
+ 7416 7862
+ 64 7863
+ 17 7864
+ 17 7442
+ 7446 7866
+ 7443 7867
+ 7441 7868
+ 7439 7869
+ 112 7870
= 7871 1
+ 17 7863
+ 64 7873
+ 112 7869
+ 7439 7875
= 7876 7458
= 7875 1
+ 17 7862
+ 7416 7879
+ 112 7868
+ 7441 7881
= 7882 7465
= 7881 1
+ 17 7861
+ 7418 7885
+ 112 7867
+ 7443 7887
= 7888 7472
= 7887 1
+ 7421 7483
+ 112 7866
+ 7446 7892
= 7893 7479
refl 7891
law 7895
subst 7894 7483 7423 7490 7896
+ 112 7479
+ 7446 113
= 7898 7899
spec 7487 7421 7488
spec 7900 7482 7901
subst 7890 7891 7424 7897 7902
refl 7886
law 7904
subst 7889 7885 7424 7903 7905
+ 112 7472
+ 7443 113
= 7907 7908
spec 7487 7418 7488
spec 7909 7861 7910
subst 7884 7886 7425 7906 7911
refl 7880
law 7913
subst 7883 7879 7425 7912 7914
+ 112 7465
+ 7441 113
= 7916 7917
spec 7487 7416 7488
spec 7918 7862 7919
subst 7878 7880 7426 7915 7920
refl 7874
law 7922
subst 7877 7873 7426 7921 7923
+ 112 7458
+ 7439 113
= 7925 7926
spec 7487 64 7488
spec 7927 7863 7928
subst 7872 7874 7427 7924 7929
= 7413 113
= 7412 1
* 1 112
+ 1 7933
+ 51 7934
* 7935 7482
* 5 127
+ 5 7937
+ 51 7938
* 7939 7866
= 7940 1
+ 7416 7609
+ 64 7942
+ 7482 7943
+ 7441 7611
+ 7439 7945
+ 7866 7946
= 7947 1
+ 7421 7417
+ 7418 7949
+ 7416 7950
+ 64 7951
+ 5 7952
+ 7446 7442
+ 7443 7954
+ 7441 7955
+ 7439 7956
+ 17 7957
= 7958 1
+ 5 7951
+ 64 7960
+ 17 7956
+ 7439 7962
= 7963 7458
= 7962 1
+ 5 7950
+ 7416 7966
+ 17 7955
+ 7441 7968
= 7969 7465
= 7968 1
+ 5 7949
+ 7418 7972
+ 17 7954
+ 7443 7974
= 7975 7472
+ 17 7479
+ 7446 25
= 7977 7978
spec 7032 7421 7033
spec 7979 7417 7980
refl 7973
law 7982
subst 7976 7972 7861 7981 7983
+ 17 7472
+ 7443 25
= 7985 7986
spec 7032 7418 7033
spec 7987 7949 7988
subst 7971 7973 7862 7984 7989
refl 7967
law 7991
subst 7970 7966 7862 7990 7992
+ 17 7465
+ 7441 25
= 7994 7995
spec 7032 7416 7033
spec 7996 7950 7997
subst 7965 7967 7863 7993 7998
refl 7961
law 8000
subst 7964 7960 7863 7999 8001
+ 17 7458
+ 7439 25
= 8003 8004
spec 7032 64 7033
spec 8005 7951 8006
subst 7959 7961 7864 8002 8007
+ 7417 7943
+ 5 8009
+ 7442 7946
+ 17 8011
= 8012 25
= 8011 1
+ 7417 7942
+ 64 8015
+ 7442 7945
+ 7439 8017
= 8018 7458
= 8017 1
+ 7417 7609
+ 7416 8021
+ 7442 7611
+ 7441 8023
= 8024 7465
= 8023 1
+ 7417 7421
+ 7418 8027
+ 7442 7446
+ 7443 8029
= 8030 7472
spec 7498 7421 7499
refl 8028
law 8033
subst 8031 8027 7949 8032 8034
+ 7442 7472
+ 7443 7496
= 8036 8037
+ 6629 8
+ 6629 1
+ 5 8040
= 8039 8041
all 8042
spec 34 7417 1467
spec 8043 7418 8044
spec 8038 7421 8045
subst 8026 8028 7950 8035 8046
refl 8022
law 8048
subst 8025 8021 7950 8047 8049
+ 7442 7465
+ 7441 7496
= 8051 8052
spec 8043 7416 8044
spec 8053 7609 8054
subst 8020 8022 7951 8050 8055
refl 8016
law 8057
subst 8019 8015 7951 8056 8058
+ 7442 7458
+ 7439 7496
= 8060 8061
spec 8043 64 8044
spec 8062 7942 8063
subst 8014 8016 7952 8059 8064
refl 8010
law 8066
subst 8013 8009 7952 8065 8067
+ 7866 1
+ 17 7496
= 8069 8070
spec 6707 7417 6708
spec 8071 7943 8072
subst 7948 8010 7953 8068 8073
subst 7948 7953 7864 8008 8074
* 51 7482
* 7934 7482
+ 8076 8077
* 51 7866
* 7938 7866
+ 8079 8080
= 8081 1
+ 7482 8077
+ 7866 8080
= 8084 8069
= 8080 1
+ 7416 7421
+ 7817 8087
+ 7441 7446
+ 7819 8089
= 8090 1
+ 7418 8087
+ 64 8092
+ 7443 8089
+ 7439 8094
= 8095 7458
+ 7443 7465
+ 7441 7472
= 8097 8098
+ 7539 1
+ 5 8100
= 7542 8101
all 8102
spec 34 7418 1467
spec 8103 7416 8104
spec 8099 7421 8105
refl 8093
law 8107
subst 8096 8092 7942 8106 8108
spec 7822 8087 7823
subst 8091 8093 7943 8109 8110
* 7933 7482
+ 7827 8112
* 5 7866
* 7937 7866
+ 8114 8115
= 8116 1
+ 7817 8112
+ 7819 8115
= 8119 7820
= 8115 1
* 7933 5
* 7933 7417
+ 8122 8123
* 7937 17
* 7937 7442
+ 8125 8126
= 8127 1
+ 7416 8123
+ 7441 8126
= 8130 7465
= 8126 1
* 112 7417
* 1 8133
* 127 7442
* 5 8135
= 8136 59
= 8135 1
* 894 112
* 7410 127
= 8140 7278
refl 8139
law 8142
subst 8141 894 7417 7838 8143
= 1 8140
* 7410 1
* 127 838
= 8146 8147
all 7300
spec 86 112 1467
spec 8149 17 8150
spec 8148 112 8151
subst 8145 8139 8133 8152 8143
subst 8138 8139 7665 8144 8153
subst 8138 7665 7420 7679 8154
refl 8134
law 8156
subst 8137 8133 7420 8155 8157
* 7937 1
* 5 7286
= 8159 8160
spec 85 112 7283
spec 8161 7417 8162
subst 8132 8134 7421 8158 8163
refl 8129
law 8165
subst 8131 8123 7421 8164 8166
+ 1 8126
= 8127 8168
= 8125 1
* 1 148
* 5 146
= 8172 59
spec 7836 5 7837
refl 8171
law 8175
subst 8173 148 7415 8174 8176
spec 8161 5 8162
subst 8170 8171 7416 8177 8178
refl 8124
law 8180
subst 8169 8122 7416 8179 8181
subst 8128 8129 8087 8167 8182
* 7937 25
+ 8125 8159
= 8184 8185
* 17 246
* 8187 8
* 8187 5
* 8187 1
+ 8189 8190
= 8188 8191
all 8192
spec 74 7933 1467
spec 8193 5 8194
spec 8186 7417 8195
subst 8121 8124 8087 8183 8196
refl 8118
law 8198
subst 8120 8112 8087 8197 8199
+ 1 8115
= 8116 8201
refl 8113
law 8203
subst 8202 7827 7817 7832 8204
subst 8117 8118 8088 8200 8205
* 7938 1
+ 59 8159
= 8207 8208
spec 79 7933 6881
spec 8209 7482 8210
subst 8086 8113 8088 8206 8211
subst 8086 8088 7943 8111 8212
refl 8083
law 8214
subst 8085 8077 7943 8213 8215
+ 1 8080
= 8081 8217
= 8079 1
* 51 7417
+ 363 8220
* 51 7442
+ 2871 8222
= 8223 1
+ 5 8220
+ 17 8222
= 8226 25
spec 56 7417 1467
refl 8225
law 8229
subst 8227 8220 7417 8228 8230
+ 1 8222
= 8223 8232
spec 56 5 1467
refl 8221
law 8235
subst 8233 363 5 8234 8236
subst 8224 8225 7482 8231 8237
* 51 25
+ 2871 55
= 8239 8240
* 51 8
+ 363 55
= 8242 8243
all 8244
spec 74 51 1467
spec 8245 5 8246
spec 8241 7417 8247
subst 8219 8221 7482 8238 8248
refl 8078
law 8250
subst 8218 8076 7482 8249 8251
subst 8082 8083 7944 8216 8252
* 7939 1
+ 55 8207
= 8254 8255
spec 6969 7934 6970
spec 8256 7482 8257
subst 7941 8078 7944 8253 8258
subst 7941 7944 7864 8075 8259
* 7935 984
* 7939 7411
= 8262 8254
refl 8261
law 8264
subst 8263 984 7482 7842 8265
* 1 7411
= 7412 8267
= 1115 1
+ 7934 51
+ 7938 51
= 8271 1
+ 51 7933
+ 1 8273
+ 5 362
= 8275 2091
spec 34 1 1467
spec 33 51 8277
spec 8276 7933 8278
+ 7933 51
+ 1 8280
+ 7937 51
+ 5 8282
= 8283 8
+ 7937 1
+ 1 7937
= 8285 8286
spec 15 7933 1467
spec 8287 51 8288
refl 8281
law 8290
subst 8284 8280 8273 8289 8291
+ 7938 1
+ 5 8285
= 8293 8294
spec 22 7933 6750
spec 8295 51 8296
subst 8272 8281 8274 8292 8297
subst 8272 8274 7935 8279 8298
s 7934
= 1 8271
+ 7934 0
s 8302
+ 7938 0
s 8304
= 8305 193
add0 7934
law 8307
refl 8303
law 8309
subst 8306 8302 7934 8308 8310
addS 7934 0
law 8312
subst 8272 8303 8300 8311 8313
refl 8270
law 8315
subst 8301 8270 8300 8314 8316
= 1115 193
= 252 1
* 7584 1
* 2010 5
= 8321 1
+ 55 838
+ 363 7640
= 8324 1
+ 1 838
+ 5 7640
= 8327 8
spec 7836 1 7837
refl 8326
law 8330
subst 8328 838 7933 8329 8331
+ 1 7640
= 8324 8333
refl 8323
law 8335
subst 8334 55 1 7345 8336
subst 8325 8326 7934 8332 8337
* 2010 1
+ 55 7286
= 8339 8340
spec 6969 112 6970
spec 8341 1 8342
subst 8322 8323 7934 8338 8343
= 252 64
refl 272
law 8346
subst 8345 267 7584 7810 8347
subst 8319 8320 7934 8344 8348
refl 983
law 8350
subst 8318 272 7934 8349 8351
subst 8269 8300 8270 8317 8352
subst 8269 8270 7935 8299 8353
refl 985
law 8355
subst 8268 983 7935 8354 8356
subst 7932 8261 7936 8266 8357
subst 7932 7936 7864 8260 8358
refl 986
law 8360
subst 7931 985 7864 8359 8361
subst 7414 7865 7427 7930 8362
subst 7414 7427 990 7860 8363
gen 8364
gen 8365
gen 8366
gen 8367
mp 995 7409 8368
intro 8369
imp 964 6141
all 8371
imp 8372 89
all 8373
imp 8374 89
imp 204 8375
all 8376
spec 8376 1 1467
spec 92 1 1467
mp 92 8378 8379
intro 8380
imp 284 6141
all 8382
imp 8383 89
all 8384
imp 8385 89
imp 240 8386
imp 8376 8387
all 8388
= 7 0
imp 8390 89
all 8391
imp 8392 89
imp 8393 973
all 8394
imp 8395 89
all 8396
imp 8397 89
imp 97 8398
ind 8376
* 6 112
s 8401
* 8402 1
* 300 0
s 8404
= 8403 8405
imp 8406 89
all 8407
imp 8408 89
imp 8393 8409
all 8410
spec 8396 0 1467
spec 181 1 1467
imp 97 186
imp 5384 8414
= 440 17
imp 8416 89
all 8417
imp 8418 89
imp 108 5424
imp 8419 8420
all 8421
spec 125 193 1467
spec 8422 0 8423
spec 8415 1 8424
mp 8393 8425 1467
spec 97 1 1467
mp 97 8426 8427
mp 180 8413 8428
intro 8429
dne 8430
intro 8431
gen 8432
mp 8411 8412 8433
intro 8434
intro 8435
mp 8399 8400 8436
spec 6075 5 6076
mp 102 8438 6078
mp 240 8439 1467
mp 204 1467 8440
= 7 244
imp 8442 89
all 8443
imp 8444 89
* 5533 17
s 8446
= 6151 8447
imp 8448 89
all 8449
imp 8450 89
imp 8445 8451
all 8452
imp 8453 89
all 8454
imp 8455 89
* 925 5
= 8457 6369
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
all 8462
= 113 112
imp 8464 89
all 8465
imp 8466 89
* 1039 5
= 8468 6381
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
all 8473
imp 8474 89
imp 6134 8475
imp 6307 8476
imp 5531 8477
imp 5524 8478
imp 5041 5581
imp 829 8480
all 8481
* 1134 5
s 6407
= 8483 8484
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 240 8491
imp 5662 8492
imp 8482 8493
imp 5577 8494
all 8495
= 362 536
imp 8497 89
all 8498
imp 8499 89
= 59 676
imp 8501 89
all 8502
imp 8503 89
imp 909 8504
imp 829 8505
all 8506
* 1166 5
* 3071 1
s 8509
= 8508 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 240 8517
imp 920 8518
imp 8507 8519
imp 8500 8520
all 8521
all 8522
spec 941 112 1467
spec 8523 17 8524
spec 8496 17 8525
spec 8479 5 8526
mp 905 8527 1467
mp 916 8528 1467
spec 92 17 1467
mp 8467 8529 8530
mp 1187 8531 1467
= 7 247
imp 8533 89
all 8534
imp 8535 89
* 6512 17
s 8537
= 6544 8538
imp 8539 89
all 8540
imp 8541 89
imp 8536 8542
all 8543
imp 8544 89
all 8545
imp 8546 89
= 7 589
imp 8548 89
all 8549
imp 8550 89
* 5822 1
* 5855 17
s 8553
= 8552 8554
imp 8555 89
all 8556
imp 8557 89
imp 8551 8558
all 8559
imp 8560 89
all 8561
imp 8562 89
* 127 8538
+ 8564 17
* 6512 8565
s 8566
= 6544 8567
imp 8568 89
all 8569
imp 8570 89
imp 8536 8571
all 8572
* 17 6369
+ 8574 1
spec 8561 8575 1467
* 1166 1
= 8577 5
imp 8578 89
all 8579
imp 8580 89
s 6621
* 6205 8582
* 112 8582
+ 8584 5
* 5533 8585
s 8586
= 1 8567
* 6512 1
s 8589
* 127 8590
+ 8591 1
* 6512 8592
s 8593
* 6514 8590
= 8594 8595
* 5855 1
s 8597
* 5 8598
+ 8599 1
* 5855 8600
s 8601
* 5855 5
s 8603
* 8604 8598
= 8602 8605
all 8606
spec 952 5533 1467
spec 8607 112 8608
spec 8596 5 8609
refl 8587
law 8611
subst 8588 8587 8583 8610 8612
= 1 127
imp 8614 89
* 6514 8538
= 6544 8616
imp 8617 89
all 8618
imp 8619 89
* 5855 246
s 8621
= 8577 8622
imp 8623 89
all 8624
imp 8625 89
* 8622 5
= 8577 8627
imp 8628 89
all 8629
imp 8630 89
imp 8626 8631
= 6464 17
imp 8633 89
all 8634
imp 8635 89
= 6464 69
imp 8637 89
all 8638
imp 8639 89
imp 8636 8640
all 8641
* 193 588
s 8643
spec 849 8644 1467
spec 8642 6205 8645
spec 8632 8582 8646
= 7 246
imp 8648 89
all 8649
imp 8650 89
= 8552 8622
imp 8652 89
all 8653
imp 8654 89
imp 6541 8655
spec 8656 1 1467
spec 210 1 1467
spec 209 127 8658
spec 852 1 1467
spec 851 127 8660
mp 8536 8661 1467
mp 4888 8659 8662
mp 8615 8663 1467
mp 8651 8657 8664
mp 6548 8647 8665
mp 8620 1467 8666
intro 8667
* 5855 112
s 8669
* 8622 8670
= 8552 8671
imp 8672 89
all 8673
imp 8674 89
refl 1
law 8676
subst 1465 1 127 1467 8677
* 589 676
s 8679
* 8680 1
= 8681 5
imp 8682 89
all 8683
imp 8684 89
* 8582 6205
= 1 8616
* 6514 1
* 1 6514
= 8688 8689
spec 66 6205 1467
spec 8690 8582 8691
refl 8583
law 8693
subst 8687 8583 8686 8692 8694
* 3022 1
= 8696 8538
imp 8697 89
all 8698
imp 8699 89
= 8681 8670
imp 8701 89
all 8702
imp 8703 89
* 8670 5
= 8681 8705
imp 8706 89
all 8707
imp 8708 89
imp 8704 8709
* 537 579
s 8711
* 8712 1
= 8713 17
imp 8714 89
all 8715
imp 8716 89
= 8713 69
imp 8718 89
all 8719
imp 8720 89
imp 8717 8721
all 8722
spec 849 2967 1467
spec 8723 8582 8724
spec 8710 6205 8725
* 2967 17
= 8727 8582
spec 8698 17 1467
mp 8728 8729 1467
intro 8730
mp 8700 8726 8731
subst 8685 8686 8583 8695 8732
subst 8675 127 1 8678 8733
mp 8620 1467 8734
intro 8735
mp 8615 8668 8736
intro 8737
dne 8738
subst 8581 8583 8587 8613 8739
intro 8740
gen 8741
mp 8573 8576 8742
intro 8743
mp 8563 1467 8744
intro 8745
gen 8746
mp 8460 1467 8747
intro 8748
dne 8749
mp 8547 1467 8750
intro 8751
gen 8752
mp 8463 8532 8753
intro 8754
dne 8755
mp 8456 1467 8756
intro 8757
gen 8758
mp 8374 8441 8759
intro 8760
dne 8761
intro 8762
intro 8763
gen 8764
mp 8389 8437 8765
mp 8377 8381 8766
intro 8767
intro 8768
gen 8769
gen 8770
mp 982 8370 8771
intro 8772
s 148
* 17 8774
+ 8775 5
* 112 8776
s 8777
= 8778 1
* 17 17
* 5 8780
* 1 8781
* 1 17
+ 8783 7439
+ 8782 8784
+ 51 8785
s 894
* 8787 8774
= 1 8788
= 8788 1
+ 51 7439
+ 51 8783
* 8791 8792
+ 51 7417
+ 51 7415
* 8794 8795
= 8796 1
+ 8782 7439
+ 8792 8798
* 5 7420
+ 8800 7417
+ 8795 8801
= 8802 1
+ 8783 8798
+ 51 8804
+ 7415 8801
+ 51 8806
= 8807 362
+ 8800 1
+ 7415 8809
+ 7415 1
+ 8800 8811
= 8810 8812
+ 7440 8
+ 7440 1
+ 5 8815
= 8814 8816
all 8817
spec 34 8783 1467
spec 8818 8782 8819
spec 8813 7439 8820
refl 8805
law 8822
subst 8808 8804 8785 8821 8823
+ 8795 1
+ 51 8811
= 8825 8826
spec 2093 8783 2094
spec 8827 8798 8828
subst 8803 8805 8786 8824 8829
* 51 8792
* 7439 8792
+ 8831 8832
* 51 8795
* 7417 8795
+ 8834 8835
= 8836 1
+ 8792 8832
+ 8795 8835
= 8839 8825
= 8835 1
+ 7439 8782
+ 7417 1
+ 1 7417
= 8843 8844
spec 15 7439 1467
spec 8845 8782 8846
* 7439 8783
+ 7737 8848
* 7417 51
* 7417 7415
+ 8850 8851
= 8852 1
+ 7439 8848
+ 7417 8851
= 8855 8843
= 8851 1
* 1 8780
* 5 8858
* 5 7419
* 17 8860
= 8861 1
* 64 8780
spec 7746 8780 7747
* 59 8780
* 69 7419
* 1 7419
= 8866 8867
= 70 8783
spec 66 5 1467
spec 8869 1 8870
refl 8865
law 8872
subst 8868 59 64 8871 8873
= 1 8866
* 148 1
* 112 59
= 8876 8877
all 8878
spec 86 5 1467
spec 8879 1 8880
spec 84 8780 8881
subst 8875 8865 8859 8882 8873
subst 8862 8865 8863 8874 8883
subst 8862 8863 8782 8864 8884
* 17 8783
* 5 8886
* 112 7415
* 17 8888
= 8889 70
= 8888 1
* 8783 17
* 7415 1
* 5 838
= 8893 8894
spec 85 17 7283
spec 8895 17 8896
* 70 17
* 148 112
= 8899 7933
= 838 7933
spec 66 17 1467
spec 8901 1 8902
refl 8898
law 8904
subst 8900 70 8783 8903 8905
= 1 8899
spec 7676 1 7677
spec 8878 17 8908
subst 8907 8898 8886 8909 8905
subst 8891 8898 8892 8906 8910
subst 8891 8892 8858 8897 8911
refl 8887
law 8913
subst 8890 8886 8858 8912 8914
* 17 838
= 7764 8916
spec 8879 17 8880
spec 8917 8783 8918
subst 8857 8887 8859 8915 8919
subst 8857 8859 8782 8885 8920
refl 8854
law 8922
subst 8856 8848 8782 8921 8923
+ 1 8851
= 8852 8925
spec 53 7439 1467
refl 8849
law 8928
subst 8926 7737 7439 8927 8929
subst 8853 8854 8842 8924 8930
* 7417 362
+ 8850 7764
= 8932 8933
* 7442 8
* 7442 5
+ 8936 7670
= 8935 8937
all 8938
spec 74 7439 1467
spec 8939 51 8940
spec 8934 8783 8941
subst 8841 8849 8842 8931 8942
subst 8841 8842 8798 8847 8943
refl 8838
law 8945
subst 8840 8832 8798 8944 8946
+ 1 8835
= 8836 8948
= 8834 1
* 51 51
* 51 8783
+ 8951 8952
* 51 7415
+ 8951 8954
= 8955 1
+ 51 8952
+ 51 8954
= 8958 362
spec 56 8783 1467
refl 8957
law 8961
subst 8959 8952 8783 8960 8962
+ 1 8954
= 8955 8964
spec 56 51 1467
refl 8953
law 8967
subst 8965 8951 51 8966 8968
subst 8956 8957 8792 8963 8969
* 51 362
+ 8951 55
= 8971 8972
spec 8245 51 8246
spec 8973 8783 8974
subst 8950 8953 8792 8970 8975
refl 8833
law 8977
subst 8949 8831 8792 8976 8978
subst 8837 8838 8799 8947 8979
* 8794 1
+ 55 7764
= 8981 8982
spec 6969 7439 6970
spec 8983 8792 8984
subst 8797 8833 8799 8980 8985
subst 8797 8799 8786 8830 8986
* 8791 943
* 8794 8774
= 8989 8981
= 8774 1
+ 8783 51
+ 1 7415
= 8811 8993
spec 15 8783 1467
spec 8994 51 8995
s 8783
+ 7415 51
= 1 8998
= 8998 1
+ 8783 0
s 9001
+ 7415 0
s 9003
= 9004 193
add0 8783
law 9006
refl 9002
law 9008
subst 9005 9001 8783 9007 9009
addS 8783 0
law 9011
subst 9000 9002 8997 9010 9012
refl 8992
law 9014
subst 8999 8992 8997 9013 9015
= 8774 193
refl 943
law 9018
subst 9017 70 8783 8903 9019
subst 8991 8997 8992 9016 9020
subst 8991 8992 8792 8996 9021
refl 8988
law 9023
subst 8990 943 8792 9022 9024
* 1 8774
= 8788 9026
= 8787 1
+ 7439 51
spec 8845 51 8846
s 7439
+ 7417 51
= 1 9032
= 9032 1
+ 7439 0
s 9035
+ 7417 0
s 9037
= 9038 193
add0 7439
law 9040
refl 9036
law 9042
subst 9039 9035 7439 9041 9043
addS 7439 0
law 9045
subst 9034 9036 9031 9044 9046
refl 9029
law 9048
subst 9033 9029 9031 9047 9049
= 8787 193
spec 8901 5 8902
refl 948
law 9053
subst 9051 69 7439 9052 9054
subst 9028 9031 9029 9050 9055
subst 9028 9029 8791 9030 9056
refl 949
law 9058
subst 9027 948 8791 9057 9059
subst 8790 8988 8793 9025 9060
subst 8790 8793 8786 8987 9061
subst 8789 949 8786 9062 9059
+ 8785 51
+ 7415 7417
+ 8800 9065
+ 9066 51
= 9067 1
+ 51 8784
+ 8782 9069
+ 8800 362
+ 51 8809
= 9071 9072
* 17 7445
+ 9074 8
+ 9074 1
+ 5 9076
= 9075 9077
all 9078
spec 34 8782 1467
spec 9079 51 9080
spec 9073 8784 9081
+ 8784 51
+ 8782 9083
+ 9065 51
+ 8800 9085
= 9086 8809
= 9085 1
+ 8783 8791
+ 7415 362
= 9090 8826
spec 8818 51 8819
spec 9091 7439 9092
+ 8783 9029
+ 7415 9032
= 9095 8811
refl 9094
law 9097
subst 9096 9029 8791 9030 9098
+ 9065 1
+ 7415 8843
= 9100 9101
+ 7440 5
+ 9103 1
= 9104 8814
all 9105
spec 23 8783 1467
spec 9106 7439 9107
spec 9102 51 9108
subst 9088 9094 9089 9099 9109
subst 9088 9089 9069 9093 9110
refl 9084
law 9112
subst 9087 9083 9069 9111 9113
+ 9066 1
+ 8800 9100
= 9115 9116
+ 9074 5
+ 9118 1
= 9119 9075
all 9120
spec 23 8782 1467
spec 9121 8784 9122
spec 9117 51 9123
subst 9068 9084 9070 9114 9124
subst 9068 9070 8786 9082 9125
s 8785
= 1 9067
+ 8785 0
s 9129
+ 9066 0
s 9131
= 9132 193
add0 8785
law 9134
refl 9130
law 9136
subst 9133 9129 8785 9135 9137
addS 8785 0
law 9139
subst 9068 9130 9127 9138 9140
refl 9064
law 9142
subst 9128 9064 9127 9141 9143
= 8778 193
= 8777 1
* 1 7439
+ 9147 5
+ 1 9148
* 17 9149
* 5 7417
+ 9151 17
+ 5 9152
* 112 9153
= 9154 1
* 17 9148
+ 70 9156
* 112 9152
+ 148 9158
= 9159 1
+ 8783 9156
+ 7415 9158
= 9162 8811
= 9158 1
* 17 9147
+ 9165 69
* 112 9151
+ 9167 894
= 9168 1
+ 8782 69
+ 8800 894
= 9171 8809
refl 9170
law 9173
subst 9172 69 7439 9052 9174
+ 1 894
= 9168 9176
= 9167 1
* 17 7439
* 1 9179
* 5 8133
= 9181 59
= 8133 1
* 7439 17
spec 8917 17 8918
* 69 17
= 8139 7933
refl 9186
law 9188
subst 9187 69 7439 9052 9189
= 1 8139
* 894 1
* 112 70
= 9192 9193
spec 7676 5 7677
spec 9194 17 9195
subst 9191 9186 9179 9196 9189
subst 9183 9186 9184 9190 9197
subst 9183 9184 8781 9185 9198
refl 9180
law 9200
subst 9182 9179 8781 9199 9201
* 8783 7439
spec 8895 7439 8896
* 70 7439
* 148 7417
= 9206 7418
refl 9205
law 9208
subst 9207 70 8783 8903 9209
= 1 9206
spec 8878 7439 8908
subst 9211 9205 9165 9212 9209
subst 9178 9205 9203 9210 9213
subst 9178 9203 9180 9204 9214
subst 9178 9180 8782 9202 9215
refl 9166
law 9217
subst 9177 9165 8782 9216 9218
subst 9169 9170 8798 9175 9219
+ 9151 1
* 112 9221
+ 9167 838
= 9222 9223
spec 7643 9147 7644
spec 9224 5 9225
subst 9164 9166 8798 9220 9226
refl 9161
law 9228
subst 9163 9156 8798 9227 9229
+ 1 9158
= 9159 9231
refl 9157
law 9233
subst 9232 70 8783 8903 9234
subst 9160 9161 8804 9230 9235
spec 7643 1 7644
spec 6817 9148 9237
subst 9155 9157 8804 9236 9238
subst 9155 8804 8785 8821 9239
= 8777 838
= 8776 1
+ 9148 1
+ 9152 5
= 9244 1
+ 9147 13
+ 9151 8
+ 5 9221
= 9247 9248
* 17 7442
+ 9250 8
+ 9250 1
+ 5 9252
= 9251 9253
all 9254
spec 34 9147 1467
spec 9255 1 9256
spec 9249 5 9257
+ 9147 8
+ 9151 18
= 9260 9221
refl 9259
law 9262
subst 9261 8 13 6990 9263
+ 9152 1
+ 9151 25
= 9265 9266
+ 9250 5
+ 9268 1
= 9269 9251
all 9270
spec 23 9147 1467
spec 9271 5 9272
spec 9267 1 9273
subst 9245 9259 9246 9264 9274
subst 9245 9246 9149 9258 9275
= 8776 13
= 8775 1
* 5 8792
* 17 8795
= 9280 1
+ 5 9147
spec 6112 9147 6113
* 5 8783
+ 6801 9284
* 17 7415
+ 6804 9286
= 9287 1
+ 5 9284
+ 17 9286
= 9290 25
= 9286 1
* 64 17
spec 7746 17 7747
* 59 17
* 69 112
= 9296 7933
refl 9295
law 9298
subst 9297 59 64 8871 9299
= 1 9296
spec 84 17 8881
subst 9301 9295 9284 9302 9299
subst 9292 9295 9293 9300 9303
subst 9292 9293 9147 9294 9304
refl 9289
law 9306
subst 9291 9284 9147 9305 9307
+ 1 9286
= 9287 9309
refl 9285
law 9311
subst 9310 6801 5 6827 9312
subst 9288 9289 9282 9308 9313
spec 6834 8783 6835
subst 9281 9285 9282 9314 9315
subst 9281 9282 9148 9283 9316
= 8775 70
refl 944
law 9319
subst 9318 943 8792 9022 9320
subst 9278 9279 9148 9317 9321
refl 945
law 9323
subst 9277 944 9148 9322 9324
subst 9242 9243 9149 9276 9325
refl 946
law 9327
subst 9241 945 9149 9326 9328
subst 9146 9150 8785 9240 9329
refl 947
law 9331
subst 9145 946 8785 9330 9332
subst 8779 9127 9064 9144 9333
subst 8779 9064 8786 9126 9334
subst 8779 8786 949 9063 9335
gen 9336
gen 9337
gen 9338
mp 953 8773 9339
intro 9340
* 5197 5
* 2967 1
s 9343
= 9342 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
= 58 246
imp 9352 89
all 9353
spec 5530 193 1467
spec 511 1 1467
mp 511 9355 9356
= 113 127
imp 9358 89
all 9359
imp 9360 89
imp 1085 186
imp 5346 9362
spec 8422 17 8423
spec 9363 112 9364
+ 193 5
= 9366 17
spec 962 5 1467
+ 6 17
= 9369 1
+ 51 13
+ 168 5
= 1 9372
= 9372 1
+ 51 17
+ 9375 5
= 9376 1
+ 51 18
= 9378 362
refl 2091
law 9380
subst 9379 8 13 6990 9381
+ 9375 1
+ 51 25
= 9383 9384
spec 2093 5 2094
spec 9385 1 9386
subst 9377 2091 9371 9382 9387
= 9372 13
= 168 1
+ 5 51
spec 6112 51 6113
+ 17 51
= 1 9393
= 9393 1
+ 5 0
s 9396
+ 17 0
s 9398
= 9399 193
add0 5
law 9401
refl 9397
law 9403
subst 9400 9396 5 9402 9404
addS 5 0
law 9406
subst 9395 9397 6 9405 9407
refl 9391
law 9409
subst 9394 9391 6 9408 9410
subst 9390 9391 2089 9392 9411
refl 7
law 9413
subst 9389 6 2089 9412 9414
subst 9374 2090 9371 9388 9415
subst 9373 7 9371 9416 9414
+ 362 5
spec 2093 1 2094
spec 2092 5 9419
= 9369 42
= 6 1
+ 1 51
spec 15 1 1467
spec 14 51 9424
= 1 9391
= 9391 1
+ 1 0
s 9428
= 9397 193
add0 1
law 9431
refl 9429
law 9433
subst 9430 9428 1 9432 9434
addS 1 0
law 9436
subst 9427 9429 193 9435 9437
refl 9423
law 9439
subst 9426 9423 193 9438 9440
subst 9422 9423 362 9425 9441
refl 9366
law 9443
subst 9421 193 362 9442 9444
subst 9370 9418 9371 9420 9445
subst 9370 9371 7 9417 9446
subst 9370 7 17 1467 9447
mp 9367 9368 9448
intro 9449
mp 964 9365 9450
mp 9361 9451 1467
mp 6134 9357 9452
* 5688 5
s 8696
= 9454 9455
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
all 9460
imp 9461 89
* 5197 1
* 5196 5196
* 5196 9464
s 9465
= 9463 9466
imp 9467 89
all 9468
= 362 5196
imp 9470 89
all 9471
imp 9472 89
spec 892 921 1467
= 362 252
imp 9475 89
all 9476
imp 9477 89
imp 829 9478
imp 6315 9479
spec 836 168 1467
spec 9480 246 9481
mp 6311 9482 6346
mp 5577 9483 1467
mp 9473 9474 9484
* 247 676
s 9486
* 9487 5
s 8681
= 9488 9489
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
* 244 17
* 244 5687
* 9497 9498
+ 9499 5
* 5688 9500
= 9501 9455
imp 9502 89
all 9503
imp 9504 89
* 267 5196
* 1977 9506
+ 9507 1
spec 9494 9508 1467
* 5197 9508
* 2967 9507
s 9511
= 9510 9512
spec 9503 9507 1467
= 9501 1
* 5197 9507
+ 9516 9463
* 5688 9499
+ 9518 9454
= 9519 1
+ 9516 9466
* 5687 5687
* 5687 9522
s 9523
+ 9518 9524
= 9525 1
* 1038 9507
s 9527
+ 9516 9528
* 3612 9499
s 9530
+ 9518 9531
= 9532 1
+ 5197 1038
* 9534 9507
s 9535
+ 5688 3612
* 9537 9499
s 9538
* 1 9499
s 9540
= 9539 9541
= 1 3022
= 3022 1
+ 267 168
* 9545 588
s 9546
+ 244 267
* 9548 536
s 9549
= 9550 1
+ 5196 1038
s 9552
= 1 9537
+ 5688 1
+ 5687 1
s 9556
= 9555 9557
spec 11 5196 1467
spec 9558 1038 9559
refl 9534
law 9561
subst 9554 9534 9553 9560 9562
= 9550 193
* 9548 1
+ 255 272
= 9565 9566
+ 247 5
* 9568 1
* 247 1
+ 9570 59
= 9569 9571
all 9572
spec 80 267 1467
spec 9573 168 9574
spec 9567 588 9575
refl 9547
law 9577
subst 9564 9546 9552 9576 9578
subst 9551 9553 9534 9563 9579
* 1 536
s 9581
= 3022 9582
+ 267 17
s 9584
= 1 9548
addS 267 17
law 9587
refl 9545
law 9589
subst 9586 9545 9585 9588 9590
= 247 193
+ 244 112
= 1 9593
refl 9584
law 9595
subst 9594 9584 127 1467 9596
subst 9592 127 9584 9597 2037
subst 2012 9585 9545 9591 9598
refl 2967
law 9600
subst 9583 244 9545 9599 9601
subst 9544 9547 9534 9580 9602
subst 9543 2967 9534 9603 9601
refl 9536
law 9605
subst 9542 9534 2967 9604 9606
+ 9516 9527
s 9608
+ 9518 9530
s 9610
= 9611 193
= 1 9538
* 9537 1
* 5688 1
* 3612 1
+ 9615 9616
= 9614 9617
+ 9487 5
* 9619 1
* 9487 1
+ 9621 59
= 9620 9622
all 9623
spec 80 5197 1467
spec 9624 1038 9625
spec 9618 9507 9626
refl 9535
law 9628
subst 9613 9535 9608 9627 9629
refl 9609
law 9631
subst 9612 9608 9535 9630 9632
addS 9516 9527
law 9634
subst 9533 9609 9536 9633 9635
subst 9533 9536 9512 9607 9636
+ 9518 193
= 9525 9638
= 1 9530
= 9530 1
* 168 1977
* 588 9506
* 9642 9643
* 536 9498
* 1 9645
= 9646 9523
* 267 9497
= 1 9648
= 9648 1
* 168 5
* 267 9651
* 267 17
* 244 9653
= 9654 255
refl 9652
law 9656
subst 9655 9651 588 1467 9657
+ 9151 7415
+ 7439 9659
+ 5 9660
= 1 9654
= 9654 1
+ 5 7439
* 7584 9664
* 2010 7422
= 9666 1
+ 9664 9659
+ 7422 1
+ 17 8843
= 9669 9670
spec 6707 7439 6708
spec 9671 9659 9672
* 51 9664
* 112 9664
+ 9674 9675
* 51 7422
* 127 7422
+ 9677 9678
= 9679 1
+ 9664 9675
+ 7422 9678
= 9682 9669
= 9678 1
+ 7415 9151
+ 1 7440
= 8815 9686
spec 15 7415 1467
spec 9687 9151 9688
* 112 7439
+ 148 9690
* 127 7417
+ 146 9692
= 9693 1
+ 7415 9690
+ 7440 9692
= 9696 8815
= 9692 1
* 5 894
* 17 7410
= 9700 70
refl 9699
law 9702
subst 9701 894 7417 7838 9703
* 7415 17
* 7440 1
* 17 7286
= 9706 9707
spec 8879 112 8880
spec 9708 17 9709
* 148 17
* 146 112
= 9712 7933
refl 9711
law 9714
subst 9713 148 7415 8174 9715
= 1 9712
* 146 1
* 127 70
= 9718 9719
spec 8149 5 8150
spec 9720 17 9721
subst 9717 9711 9690 9722 9715
subst 9698 9711 9705 9716 9723
subst 9698 9705 9699 9710 9724
subst 9698 9699 9151 9704 9725
refl 9695
law 9727
subst 9697 9690 9151 9726 9728
+ 1 9692
= 9693 9730
refl 9691
law 9732
subst 9731 148 7415 8174 9733
subst 9694 9695 9685 9729 9734
* 127 25
+ 146 7286
= 9736 9737
* 246 8
+ 7288 6963
= 9739 9740
all 9741
spec 74 112 1467
spec 9742 5 9743
spec 9738 7439 9744
subst 9684 9691 9685 9735 9745
subst 9684 9685 9659 9689 9746
refl 9681
law 9748
subst 9683 9675 9659 9747 9749
+ 1 9678
= 9679 9751
= 9677 1
* 51 7439
+ 363 9754
+ 2871 8220
= 9756 1
+ 5 9754
+ 17 8220
= 9759 25
spec 56 7439 1467
refl 9758
law 9762
subst 9760 9754 7439 9761 9763
+ 1 8220
= 9756 9765
refl 9755
law 9767
subst 9766 363 5 8234 9768
subst 9757 9758 9664 9764 9769
spec 8241 7439 8247
subst 9753 9755 9664 9770 9771
refl 9676
law 9773
subst 9752 9674 9664 9772 9774
subst 9680 9681 9668 9750 9775
spec 8341 9664 8342
subst 9667 9676 9668 9776 9777
subst 9667 9668 9661 9673 9778
* 7584 9651
* 2010 9653
= 9781 8339
= 9653 1
* 9375 5
* 7584 17
= 9785 1
+ 363 69
+ 2871 894
= 9788 1
+ 5 69
+ 17 894
= 9791 25
refl 9790
law 9793
subst 9792 69 7439 9052 9794
= 9788 9176
refl 9787
law 9797
subst 9796 363 5 8234 9798
subst 9789 9790 9664 9795 9799
= 8320 8323
spec 6969 17 6970
spec 9801 5 9802
subst 9786 9787 9664 9800 9803
= 9653 8783
= 267 1
spec 5157 51 5158
= 1 7792
= 7792 1
= 7797 193
add0 17
law 9811
refl 9399
law 9813
subst 9810 9398 17 9812 9814
addS 17 0
law 9816
subst 9809 9399 168 9815 9817
refl 9393
law 9819
subst 9808 9393 168 9818 9820
subst 9806 9393 9375 9807 9821
refl 9651
law 9823
subst 9805 168 9375 9822 9824
subst 9783 9784 9664 9804 9825
refl 9780
law 9827
subst 9782 9651 9664 9826 9828
* 1 9653
= 9654 9830
subst 9831 267 7584 7810 9657
subst 9663 9780 9665 9829 9832
subst 9663 9665 9661 9779 9833
subst 9662 9652 9661 9834 9657
+ 5 7415
* 9375 9836
+ 17 7440
* 7584 9838
= 9839 1
+ 7439 9151
+ 9836 9841
+ 7417 9250
+ 9838 9843
= 9844 1
+ 7415 9841
+ 5 9846
+ 7440 9843
+ 17 9848
= 9849 25
= 9848 1
+ 7439 9685
+ 7440 9250
+ 7417 9853
= 9854 8843
refl 9852
law 9856
subst 9855 9685 9659 9689 9857
+ 7440 8843
+ 7417 8815
= 9859 9860
+ 7555 8
+ 7555 1
+ 5 9863
= 9862 9864
all 9865
spec 34 7415 1467
spec 9866 7439 9867
spec 9861 9151 9868
subst 9851 9852 9660 9858 9869
refl 9847
law 9871
subst 9850 9846 9660 9870 9872
+ 9838 1
+ 17 8815
= 9874 9875
spec 6707 7415 6708
spec 9876 9841 9877
subst 9845 9847 9661 9873 9878
* 51 9836
* 17 9836
+ 9880 9881
* 51 9838
* 112 9838
+ 9883 9884
= 9885 1
+ 9836 9881
+ 9838 9884
= 9888 9874
= 9884 1
+ 69 9286
* 112 7440
+ 894 9892
= 9893 1
+ 7439 9286
+ 7417 9892
= 9896 8843
= 9892 1
* 7439 112
spec 8917 112 8918
* 894 127
= 9901 7278
refl 9296
law 9903
subst 9902 69 7439 9052 9904
= 1 9901
spec 9194 112 9195
subst 9906 9296 9286 9907 9904
subst 9898 9296 9899 9905 9908
subst 9898 9899 9151 9900 9909
refl 9895
law 9911
subst 9897 9286 9151 9910 9912
+ 1 9892
= 9893 9914
refl 9891
law 9916
subst 9915 69 7439 9052 9917
subst 9894 9895 9841 9913 9918
* 112 25
+ 894 838
= 9920 9921
spec 7643 5 7644
spec 9922 7415 9923
subst 9890 9891 9841 9919 9924
refl 9887
law 9926
subst 9889 9881 9841 9925 9927
+ 1 9884
= 9885 9929
= 9883 1
+ 363 8954
* 51 7440
+ 2871 9933
= 9934 1
+ 5 8954
+ 17 9933
= 9937 25
spec 56 7415 1467
refl 9936
law 9940
subst 9938 8954 7415 9939 9941
+ 1 9933
= 9934 9943
refl 9932
law 9945
subst 9944 363 5 8234 9946
subst 9935 9936 9836 9942 9947
spec 8241 7415 8247
subst 9931 9932 9836 9948 9949
refl 9882
law 9951
subst 9930 9880 9836 9950 9952
subst 9886 9887 9842 9928 9953
spec 9801 9836 9802
subst 9840 9882 9842 9954 9955
subst 9840 9842 9661 9879 9956
* 9375 1977
* 7584 9497
= 9959 8320
= 9497 1
* 7584 5
* 2010 17
= 9963 1
+ 363 148
+ 2871 146
= 9966 1
+ 5 148
+ 17 146
= 9969 25
refl 9968
law 9971
subst 9970 148 7415 8174 9972
+ 1 146
= 9966 9974
refl 9965
law 9976
subst 9975 363 5 8234 9977
subst 9967 9968 9836 9973 9978
spec 8341 5 8342
subst 9964 9965 9836 9979 9980
= 9497 8783
refl 1977
law 9983
subst 9982 267 7584 7810 9984
subst 9961 9962 9836 9981 9985
refl 9958
law 9987
subst 9960 1977 9836 9986 9988
* 1 9497
= 9648 9990
refl 9642
law 9992
subst 9991 168 9375 9822 9993
subst 9650 9958 9837 9989 9994
subst 9650 9837 9661 9957 9995
subst 9650 9661 9652 9835 9996
subst 9650 9652 5196 9658 9997
subst 9649 9642 5196 9998 9993
* 5687 1
= 10000 9523
= 1 9645
= 9645 1
* 588 267
* 10004 5196
* 536 244
* 10006 5687
* 1 5687
= 10007 10008
* 536 1
= 10010 9581
spec 66 588 1467
spec 10011 267 10012
refl 10005
law 10014
subst 10009 10004 5196 10013 10015
= 1 10007
* 10006 1
* 536 255
= 10018 10019
* 676 5
* 10021 1
* 676 59
= 10022 10023
all 10024
spec 86 588 1467
spec 10025 267 10026
spec 10020 5196 10027
subst 10017 10005 9643 10028 10015
subst 10003 10005 9464 10016 10029
refl 9643
law 10031
subst 10002 9643 9464 10030 10032
refl 9465
law 10034
subst 10001 9464 9643 10033 10035
subst 9647 5196 9642 9999 10036
* 9497 1
* 3612 10038
* 9648 10010
= 10039 10040
* 3631 59
* 676 1
* 252 10043
= 10042 10044
all 10045
* 2737 59
* 685 70
= 10047 10048
all 10049
all 10050
spec 900 168 1467
spec 10051 588 10052
spec 10046 1977 10053
spec 10041 9506 10054
subst 9641 9644 9465 10037 10055
refl 9527
law 10057
subst 9640 9527 9465 10056 10058
refl 9521
law 10060
subst 9639 9465 9527 10059 10061
subst 9526 9529 9512 9637 10062
+ 9518 1
= 9519 10064
refl 9517
law 10066
subst 10065 9463 9466 1467 10067
subst 9520 9521 9512 10063 10068
+ 9499 1
* 5688 10070
+ 9518 9615
= 10071 10072
* 9487 8
+ 9488 9621
= 10074 10075
all 10076
spec 74 5197 1467
spec 10077 9507 10078
spec 10073 1 10079
subst 9515 9517 9512 10069 10080
mp 9513 9514 10081
intro 10082
mp 9505 9509 10083
intro 10084
mp 9496 1467 10085
intro 10086
gen 10087
mp 9469 9485 10088
intro 10089
dne 10090
mp 9462 1467 10091
intro 10092
gen 10093
mp 9354 9453 10094
intro 10095
dne 10096
mp 9351 1467 10097
intro 10098
gen 10099
mp 239 1467 10100
intro 10101
dne 10102
intro 10103
intro 10104
intro 10105
intro 10106
gen 10107
gen 10108
gen 10109
gen 10110
mp 942 9341 10111
intro 10112
* 7410 69
= 10114 1
* 112 83
* 112 69
* 127 10117
= 10118 1
* 112 7745
* 146 148
= 1 10121
spec 9720 70 9721
refl 896
law 10124
subst 10122 896 10120 10123 10125
= 10118 7286
= 10117 1
* 17 148
= 1 10129
= 10129 1
= 10129 70
refl 7745
law 10133
subst 10132 70 8783 8903 10134
subst 10131 9284 9147 9305 10135
subst 10130 7745 9147 10136 10134
* 17 64
= 9690 1
* 1 69
= 9699 59
refl 10140
law 10142
subst 10141 69 7439 9052 10143
* 8783 5
spec 8895 5 8896
* 70 5
= 9711 8783
refl 10147
law 10149
subst 10148 70 8783 8903 10150
= 1 9711
spec 8878 5 8908
subst 10152 10147 10138 10153 10150
subst 10139 10147 10145 10151 10154
subst 10139 10145 10140 10146 10155
subst 10139 10140 9147 10144 10156
= 10117 838
refl 83
law 10159
subst 10158 59 64 8871 10160
subst 10128 10138 9147 10157 10161
subst 10128 9147 7745 10137 10162
refl 10116
law 10164
subst 10127 83 7745 10163 10165
subst 10119 10120 896 10126 10166
spec 8148 59 8151
subst 10115 10116 896 10167 10168
gen 10169
gen 10170
gen 10171
gen 10172
mp 901 10113 10173
intro 10174
spec 883 1 1467
mp 829 10176 1467
* 168 1
* 17 8780
s 10179
= 10178 10180
imp 10181 89
all 10182
imp 10183 89
s 59
* 6 10185
= 10186 887
spec 10182 10185 1467
s 64
* 193 10189
* 1 1
* 1 10191
s 10192
= 10190 10193
subst 232 5 193 1467 5837
* 6 5
s 10196
* 4109 10197
= 10198 1
+ 10191 10192
+ 10191 10200
+ 10191 10201
+ 1 10202
+ 1 10203
+ 1 10204
+ 51 10205
+ 51 10206
* 193 193
* 193 10208
s 10209
* 6 6
* 6 10211
s 10212
= 1 10213
= 10213 1
+ 10206 51
+ 885 886
+ 885 10217
+ 885 10218
+ 5 10219
+ 5 10220
+ 5 10221
+ 51 10222
+ 10223 51
= 10224 1
+ 10205 51
+ 51 10226
+ 10222 51
+ 51 10228
= 10229 362
= 10228 1
+ 51 10204
+ 1 10232
spec 8276 10204 8278
+ 10204 51
+ 1 10235
+ 10221 51
+ 5 10237
= 10238 8
= 10237 1
+ 51 10203
+ 1 10241
spec 8276 10203 8278
+ 10203 51
+ 1 10244
+ 10220 51
+ 5 10246
= 10247 8
= 10246 1
+ 51 10202
+ 1 10250
spec 8276 10202 8278
+ 10202 51
+ 1 10253
+ 10219 51
+ 5 10255
= 10256 8
= 10255 1
+ 51 10201
+ 10191 10259
+ 885 362
+ 885 1
+ 51 10262
= 10261 10263
+ 8780 8
+ 8780 1
+ 5 10266
= 10265 10267
all 10268
spec 34 10191 1467
spec 10269 51 10270
spec 10264 10201 10271
+ 10201 51
+ 10191 10273
+ 10218 51
+ 885 10275
= 10276 10262
= 10275 1
+ 51 10200
+ 10191 10279
spec 10264 10200 10271
+ 10200 51
+ 10191 10282
+ 10217 51
+ 885 10284
= 10285 10262
= 10284 1
+ 51 10192
+ 10191 10288
spec 10264 10192 10271
+ 10192 51
+ 10191 10291
+ 886 51
+ 885 10293
= 10294 10262
+ 886 1
+ 1 886
= 10296 10297
spec 15 10192 1467
spec 10298 51 10299
refl 10292
law 10301
subst 10295 10291 10288 10300 10302
+ 10217 1
+ 885 10296
= 10304 10305
+ 8780 5
+ 10307 1
= 10308 10265
all 10309
spec 23 10191 1467
spec 10310 10192 10311
spec 10306 51 10312
subst 10287 10292 10289 10303 10313
subst 10287 10289 10279 10290 10314
refl 10283
law 10316
subst 10286 10282 10279 10315 10317
+ 10218 1
+ 885 10304
= 10319 10320
spec 10310 10200 10311
spec 10321 51 10322
subst 10278 10283 10280 10318 10323
subst 10278 10280 10259 10281 10324
refl 10274
law 10326
subst 10277 10273 10259 10325 10327
+ 10219 1
+ 885 10319
= 10329 10330
spec 10310 10201 10311
spec 10331 51 10332
subst 10258 10274 10260 10328 10333
subst 10258 10260 10250 10272 10334
refl 10254
law 10336
subst 10257 10253 10250 10335 10337
+ 10220 1
+ 5 10329
= 10339 10340
spec 22 10202 6750
spec 10341 51 10342
subst 10249 10254 10251 10338 10343
subst 10249 10251 10241 10252 10344
refl 10245
law 10346
subst 10248 10244 10241 10345 10347
+ 10221 1
+ 5 10339
= 10349 10350
spec 22 10203 6750
spec 10351 51 10352
subst 10240 10245 10242 10348 10353
subst 10240 10242 10232 10243 10354
refl 10236
law 10356
subst 10239 10235 10232 10355 10357
+ 10222 1
+ 5 10349
= 10359 10360
spec 22 10204 6750
spec 10361 51 10362
subst 10231 10236 10233 10358 10363
subst 10231 10233 10206 10234 10364
refl 10227
law 10366
subst 10230 10226 10206 10365 10367
+ 10223 1
+ 51 10359
= 10369 10370
spec 2093 10205 2094
spec 10371 51 10372
subst 10225 10227 10207 10368 10373
s 10206
= 1 10224
+ 10206 0
s 10377
+ 10223 0
s 10379
= 10380 193
add0 10206
law 10382
refl 10378
law 10384
subst 10381 10377 10206 10383 10385
addS 10206 0
law 10387
subst 10225 10378 10375 10386 10388
refl 10216
law 10390
subst 10376 10216 10375 10389 10391
= 10213 193
= 10212 1
+ 1 10191
+ 1 10395
+ 51 10396
* 362 10397
+ 5 885
+ 5 10399
+ 51 10400
* 2089 10401
= 10402 1
+ 1 10201
+ 10397 10404
+ 5 10218
+ 10401 10406
= 10407 1
+ 10396 10404
+ 51 10409
+ 10400 10406
+ 51 10411
= 10412 362
= 10411 1
+ 10395 10404
+ 1 10415
+ 10399 10406
+ 5 10417
= 10418 8
= 10417 1
+ 10191 10404
+ 1 10421
+ 885 10406
+ 5 10423
= 10424 8
+ 885 8
+ 5 10262
= 10426 10427
spec 10269 1 10270
spec 10428 10201 10429
refl 10422
law 10431
subst 10425 10421 10203 10430 10432
+ 10399 1
= 10434 10427
spec 22 10191 6750
spec 10435 10404 10436
subst 10420 10422 10204 10433 10437
refl 10416
law 10439
subst 10419 10415 10204 10438 10440
+ 10400 1
+ 5 10434
= 10442 10443
spec 22 10395 6750
spec 10444 10404 10445
subst 10414 10416 10205 10441 10446
refl 10410
law 10448
subst 10413 10409 10205 10447 10449
+ 10401 1
+ 51 10442
= 10451 10452
spec 2093 10396 2094
spec 10453 10404 10454
subst 10408 10410 10206 10450 10455
* 51 10397
* 1 10397
+ 10457 10458
* 51 10401
* 5 10401
+ 10460 10461
= 10462 1
+ 10397 10458
+ 10401 10461
= 10465 10451
= 10461 1
* 1 10396
+ 52 10468
* 5 10400
+ 6801 10470
= 10471 1
+ 1 10468
+ 5 10470
= 10474 8
= 10470 1
* 1 10395
+ 10191 10477
* 5 10399
+ 885 10479
= 10480 10262
* 5 8
+ 885 59
= 10482 10483
spec 73 1 6855
spec 10484 10191 10485
refl 10478
law 10487
subst 10481 10477 10200 10486 10488
spec 10484 10395 10485
subst 10476 10478 10201 10489 10490
refl 10473
law 10492
subst 10475 10468 10201 10491 10493
+ 1 10470
= 10471 10495
refl 10469
law 10497
subst 10496 52 1 6863 10498
subst 10472 10473 10404 10494 10499
spec 6870 10396 6871
subst 10467 10469 10404 10500 10501
refl 10464
law 10503
subst 10466 10458 10404 10502 10504
+ 1 10461
= 10462 10506
= 10460 1
* 51 10396
+ 8951 10509
* 51 10400
+ 8951 10511
= 10512 1
+ 51 10509
+ 51 10511
= 10515 362
= 10511 1
* 51 10395
+ 55 10518
* 51 10399
+ 363 10520
= 10521 1
+ 1 10518
+ 5 10520
= 10524 8
= 10520 1
* 51 10191
+ 55 10527
* 51 885
+ 363 10529
= 10530 1
+ 1 10527
+ 5 10529
= 10533 8
spec 56 10191 1467
refl 10532
law 10536
subst 10534 10527 10191 10535 10537
+ 1 10529
= 10530 10539
refl 10528
law 10541
subst 10540 55 1 7345 10542
subst 10531 10532 10395 10538 10543
spec 8245 1 8246
spec 8244 10191 10545
subst 10526 10528 10395 10544 10546
refl 10523
law 10548
subst 10525 10518 10395 10547 10549
+ 1 10520
= 10521 10551
refl 10519
law 10553
subst 10552 55 1 7345 10554
subst 10522 10523 10396 10550 10555
spec 8244 10395 10545
subst 10517 10519 10396 10556 10557
refl 10514
law 10559
subst 10516 10509 10396 10558 10560
+ 1 10511
= 10512 10562
refl 10510
law 10564
subst 10563 8951 51 8966 10565
subst 10513 10514 10397 10561 10566
spec 8973 10396 8974
subst 10508 10510 10397 10567 10568
refl 10459
law 10570
subst 10507 10457 10397 10569 10571
subst 10463 10464 10405 10505 10572
spec 6969 1 6970
spec 6968 10397 10574
subst 10403 10459 10405 10573 10575
subst 10403 10405 10206 10456 10576
* 362 10208
* 2089 10211
= 10579 6966
= 10211 1
* 362 362
* 2089 2089
= 10583 1
+ 362 10395
spec 2092 10395 9419
* 1 362
+ 8971 10587
* 51 2089
* 5 2089
+ 10589 10590
= 10591 1
+ 362 10587
+ 2089 10590
= 10594 2090
= 10590 1
+ 52 10191
+ 6801 885
+ 1 885
= 10598 10599
refl 10597
law 10601
subst 10600 52 1 6863 10602
spec 6870 1 6871
subst 10596 10597 10395 10603 10604
refl 10593
law 10606
subst 10595 10587 10395 10605 10607
+ 1 10590
= 10591 10609
= 10589 1
+ 8951 363
= 10612 1
+ 51 55
+ 51 363
= 10615 362
refl 10614
law 10617
subst 10616 55 1 7345 10618
+ 1 363
= 10612 10620
refl 8972
law 10622
subst 10621 8951 51 8966 10623
subst 10613 10614 362 10619 10624
spec 8973 1 8974
subst 10611 8972 362 10625 10626
refl 10588
law 10628
subst 10610 8971 362 10627 10629
subst 10592 10593 10585 10608 10630
spec 6968 362 10574
subst 10584 10588 10585 10631 10632
subst 10584 10585 10397 10586 10633
* 362 193
* 2089 6
= 10636 6966
refl 10635
law 10638
subst 10637 193 362 9442 10639
* 1 6
= 10211 10641
refl 10208
law 10643
subst 10642 193 362 9442 10644
subst 10581 10635 10582 10640 10645
subst 10581 10582 10397 10634 10646
refl 10578
law 10648
subst 10580 10208 10397 10647 10649
* 1 10211
= 10212 10651
refl 10209
law 10653
subst 10652 193 362 9442 10654
subst 10394 10578 10398 10650 10655
subst 10394 10398 10206 10577 10656
refl 10210
law 10658
subst 10393 10209 10206 10657 10659
subst 10215 10375 10216 10392 10660
subst 10215 10216 10207 10374 10661
subst 10214 10210 10207 10662 10659
+ 51 362
+ 51 10395
* 10664 10665
+ 51 2089
+ 51 10399
* 10667 10668
= 10669 1
+ 1 10404
+ 51 10671
+ 10665 10672
+ 5 10406
+ 51 10674
+ 10668 10675
= 10676 1
+ 10395 10672
+ 51 10678
+ 10399 10675
+ 51 10680
= 10681 362
= 10680 1
+ 10191 10672
+ 1 10684
+ 885 10675
+ 5 10686
= 10687 8
= 10686 1
+ 10191 10671
+ 51 10690
+ 885 10674
+ 51 10692
= 10693 362
= 10692 1
spec 10428 10404 10429
subst 10695 10422 10204 10433 10696
refl 10691
law 10698
subst 10694 10690 10204 10697 10699
spec 10264 10671 10271
subst 10689 10691 10232 10700 10701
refl 10685
law 10703
subst 10688 10684 10232 10702 10704
spec 10435 10672 10436
subst 10683 10685 10233 10705 10706
subst 10683 10233 10206 10234 10707
refl 10679
law 10709
subst 10682 10678 10206 10708 10710
+ 10668 1
+ 51 10434
= 10712 10713
spec 2093 10395 2094
spec 10714 10672 10715
subst 10677 10679 10207 10711 10716
* 51 10665
* 362 10665
+ 10718 10719
* 51 10668
* 2089 10668
+ 10721 10722
= 10723 1
+ 10665 10719
+ 10668 10722
= 10726 10712
= 10722 1
+ 1 10200
+ 10665 10729
+ 5 10217
+ 10668 10731
= 10732 1
+ 10395 10729
+ 51 10734
+ 10399 10731
+ 51 10736
= 10737 362
= 10736 1
+ 10191 10729
+ 1 10740
+ 885 10731
+ 5 10742
= 10743 8
spec 10428 10200 10429
refl 10741
law 10746
subst 10744 10740 10404 10745 10747
spec 10435 10729 10436
subst 10739 10741 10671 10748 10749
refl 10735
law 10751
subst 10738 10734 10671 10750 10752
spec 10714 10729 10715
subst 10733 10735 10672 10753 10754
* 1 10665
+ 10718 10756
* 5 10668
+ 10721 10758
= 10759 1
+ 10665 10756
+ 10668 10758
= 10762 10712
= 10758 1
+ 52 10477
+ 6801 10479
= 10766 1
+ 1 10477
+ 5 10479
= 10769 8
refl 10768
law 10771
subst 10770 10477 10200 10486 10772
+ 1 10479
= 10766 10774
refl 10765
law 10776
subst 10775 52 1 6863 10777
subst 10767 10768 10729 10773 10778
spec 6870 10395 6871
subst 10764 10765 10729 10779 10780
refl 10761
law 10782
subst 10763 10756 10729 10781 10783
+ 1 10758
= 10759 10785
= 10721 1
+ 8951 10518
+ 8951 10520
= 10789 1
+ 51 10518
+ 51 10520
= 10792 362
refl 10791
law 10794
subst 10793 10518 10395 10547 10795
= 10789 10551
refl 10788
law 10798
subst 10797 8951 51 8966 10799
subst 10790 10791 10665 10796 10800
spec 8973 10395 8974
subst 10787 10788 10665 10801 10802
refl 10757
law 10804
subst 10786 10718 10665 10803 10805
subst 10760 10761 10730 10784 10806
spec 6968 10665 10574
subst 10728 10757 10730 10807 10808
subst 10728 10730 10672 10755 10809
refl 10725
law 10811
subst 10727 10719 10672 10810 10812
+ 1 10722
= 10723 10814
refl 10720
law 10816
subst 10815 10718 10665 10803 10817
subst 10724 10725 10673 10813 10818
* 10667 1
+ 55 6966
= 10820 10821
spec 6969 362 6970
spec 10822 10665 10823
subst 10670 10720 10673 10819 10824
subst 10670 10673 10207 10717 10825
* 193 1
s 10827
* 10664 10828
* 10667 10197
= 10830 10820
= 10197 1
+ 10395 51
+ 10399 51
= 10834 1
+ 51 10191
+ 1 10836
spec 8276 10191 8278
+ 10191 51
+ 1 10839
+ 885 51
+ 5 10841
= 10842 8
= 10262 10599
spec 15 10191 1467
spec 10844 51 10845
refl 10840
law 10847
subst 10843 10839 10836 10846 10848
spec 10435 51 10436
subst 10835 10840 10837 10849 10850
subst 10835 10837 10665 10838 10851
s 10395
= 1 10834
+ 10395 0
s 10855
+ 10399 0
s 10857
= 10858 193
add0 10395
law 10860
refl 10856
law 10862
subst 10859 10855 10395 10861 10863
addS 10395 0
law 10865
subst 10835 10856 10853 10864 10866
refl 10833
law 10868
subst 10854 10833 10853 10867 10869
= 10197 193
= 10196 1
* 362 1
* 2089 5
= 10874 1
+ 55 10191
+ 363 885
= 10877 10599
refl 10876
law 10879
subst 10878 55 1 7345 10880
spec 6968 1 10574
subst 10875 10876 10395 10881 10882
= 10196 64
refl 10827
law 10885
subst 10884 193 362 9442 10886
subst 10872 10873 10395 10883 10887
refl 10828
law 10889
subst 10871 10827 10395 10888 10890
subst 10832 10853 10833 10870 10891
subst 10832 10833 10665 10852 10892
refl 10829
law 10894
subst 10831 10828 10665 10893 10895
* 1 10197
= 10198 10897
s 193
= 4109 1
+ 362 51
+ 2089 51
= 10902 1
+ 51 9423
+ 51 9391
= 10905 362
refl 10904
law 10907
subst 10906 9423 362 9425 10908
spec 2092 51 9419
subst 10903 10904 10664 10909 10910
s 362
= 1 10902
+ 362 0
s 10914
+ 2089 0
s 10916
= 10917 193
add0 362
law 10919
refl 10915
law 10921
subst 10918 10914 362 10920 10922
addS 362 0
law 10924
subst 10903 10915 10912 10923 10925
refl 10901
law 10927
subst 10913 10901 10912 10926 10928
= 4109 193
refl 10899
law 10931
subst 10930 193 362 9442 10932
subst 10900 10912 10901 10929 10933
subst 10900 10901 10664 10911 10934
* 10899 10828
refl 10936
law 10937
subst 10898 10899 10664 10935 10938
subst 10199 10829 10666 10896 10939
subst 10199 10666 10207 10826 10940
subst 10199 10207 10210 10663 10941
subst 10194 193 5 10195 10942
mp 10187 10188 10943
intro 10944
mp 10184 1467 10945
intro 10946
gen 10947
mp 196 10177 10948
intro 10949
dne 10950
intro 10951
gen 10952
mp 893 10175 10953
intro 10954
spec 198 1 1467
= 0 1
imp 10957 89
imp 829 10958
spec 189 0 1467
spec 10959 1 10960
mp 829 10961 1467
subst 1465 1 0 1467 8677
mp 10957 10962 10963
intro 10964
mp 192 10956 10965
intro 10966
gen 10967
mp 884 10955 10968
intro 10969
= 8 267
imp 10971 89
all 10972
imp 10973 89
imp 10974 868
imp 829 10975
all 10976
imp 10977 872
imp 10978 89
imp 10979 89
imp 829 10980
imp 10981 89
imp 10982 89
all 10983
imp 10984 89
imp 880 10985
all 10986
= 8 0
imp 10988 89
all 10989
imp 10990 89
imp 10991 868
imp 829 10992
all 10993
imp 10994 200
imp 10995 89
imp 10996 89
imp 829 10997
imp 10998 89
imp 10999 89
all 11000
imp 11001 89
ind 880
= 59 168
imp 11004 89
all 11005
imp 11006 89
imp 10991 11007
imp 829 11008
all 11009
imp 102 89
imp 11010 11011
imp 11012 89
imp 11013 89
imp 511 11014
imp 11015 89
spec 11000 193 1467
mp 511 1467 9356
= 362 0
imp 11019 89
all 11020
imp 11021 89
spec 181 0 1467
imp 108 829
imp 825 11024
all 11025
spec 125 51 1467
spec 11026 1 11027
spec 11025 0 11028
mp 829 11029 1467
mp 10991 11030 1467
mp 11022 11023 11031
intro 11032
dne 11033
intro 11034
intro 11035
gen 11036
mp 11010 1467 11037
mp 102 11038 6078
intro 11039
mp 11013 11018 11040
intro 11041
mp 11016 11017 11042
intro 11043
mp 11002 11003 11044
= 8 244
imp 11046 89
all 11047
imp 11048 89
imp 11049 868
imp 829 11050
all 11051
imp 1085 89
imp 11052 11053
imp 11054 89
imp 11055 89
imp 829 11056
imp 11057 89
imp 11058 89
all 11059
imp 11060 89
* 5 168
= 362 11062
imp 11063 89
all 11064
imp 11065 89
* 17 267
= 59 11067
imp 11068 89
all 11069
imp 11070 89
imp 10974 11071
imp 829 11072
all 11073
= 113 11062
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
imp 11074 11079
imp 11080 89
imp 11081 89
imp 11066 11082
imp 11083 89
spec 11059 10641 1467
= 362 168
imp 11086 89
all 11087
imp 11088 89
spec 836 1 1467
spec 835 6 11090
mp 829 11091 1467
spec 511 5 1467
mp 11089 11092 11093
mp 11066 1467 11094
= 1 168
imp 11096 89
= 70 112
imp 11098 89
all 11099
imp 11100 89
= 70 148
imp 11102 89
all 11103
imp 11104 89
imp 11101 11105
spec 849 1 1467
spec 848 5 11107
spec 11106 168 11108
imp 909 957
imp 829 11110
spec 11111 1 1467
mp 829 11112 1467
spec 851 17 8660
spec 209 168 8658
mp 10974 11115 1467
mp 11097 11116 1467
mp 284 11114 11117
mp 864 11113 11118
mp 868 11109 11119
mp 11071 1467 11120
intro 11121
= 64 11062
spec 11069 5 1467
= 8783 11067
subst 1465 1 168 1467 8677
* 1 267
= 272 11127
spec 66 168 1467
spec 11128 5 11129
subst 11125 168 1 11126 11130
mp 11123 11124 11131
intro 11132
mp 11071 1467 11133
intro 11134
mp 11097 11122 11135
intro 11136
dne 11137
intro 11138
intro 11139
gen 11140
mp 11074 1467 11141
= 8 11062
imp 11143 89
all 11144
imp 11145 89
spec 5150 1 5151
spec 6256 10641 11147
mp 121 11148 1467
spec 859 1 1467
spec 858 6 11150
mp 11089 11151 11093
mp 11146 11149 11152
mp 11078 11142 11153
intro 11154
mp 11081 11095 11155
intro 11156
mp 11084 11085 11157
intro 11158
intro 11159
mp 121 1467 1467
intro 11161
intro 11162
mp 873 1467 11163
intro 11164
dne 11165
mp 121 11160 11166
intro 11167
mp 871 1467 1467
intro 11169
intro 11170
mp 873 1467 11171
intro 11172
dne 11173
mp 871 11168 11174
intro 11175
mp 874 1467 1467
intro 11177
intro 11178
mp 876 1467 11179
intro 11180
dne 11181
mp 874 11176 11182
intro 11183
mp 876 1467 5324
intro 11185
dne 11186
mp 829 11184 11187
intro 11188
mp 877 11189 1467
mp 11061 1467 11190
intro 11191
gen 11192
mp 879 1467 11193
intro 11194
dne 11195
intro 11196
gen 11197
mp 10987 11045 11198
gen 11199
mp 882 10970 11200
intro 11201
+ 6804 1
= 11203 69
imp 11204 89
all 11205
imp 11206 89
= 25 6804
imp 11208 89
all 11209
imp 11210 89
= 113 7629
imp 11212 89
all 11213
imp 11214 89
+ 7629 1
= 11216 5
imp 11217 89
all 11218
imp 11219 89
imp 11220 121
imp 11215 11221
spec 6257 6801 6258
spec 11222 59 11223
= 5 6801
imp 5802 121
spec 110 5 1467
spec 11226 6801 11227
= 1 6804
refl 6801
law 11230
subst 11229 6801 5 6827 11231
mp 11225 11228 11232
mp 11211 11224 11233
= 11216 148
imp 11235 89
all 11236
imp 11237 89
imp 829 11238
imp 8467 11239
= 147 7640
imp 11241 89
all 11242
imp 11243 89
imp 108 11244
imp 6307 11245
all 11246
= 2013 112
imp 11248 89
all 11249
imp 11250 89
* 246 17
+ 11252 1
= 11253 148
imp 11254 89
all 11255
imp 11256 89
imp 108 11257
imp 11251 11258
all 11259
all 11260
spec 157 5 1467
spec 11261 5 11262
spec 11247 51 11263
spec 11240 1 11264
mp 5359 11265 5361
mp 829 11266 1467
mp 11207 11234 11267
intro 11268
gen 11269
gen 11270
mp 860 11202 11271
intro 11272
+ 9393 1
= 11274 9391
imp 11275 89
all 11276
imp 11277 89
= 7507 18
imp 11279 89
all 11280
imp 11281 89
imp 11282 6254
all 11283
spec 166 5 1467
spec 11284 1 11285
spec 164 51 11286
= 169 9391
imp 11288 89
all 11289
imp 11290 89
= 11274 168
imp 11292 89
all 11293
imp 11294 89
+ 7792 1
= 11296 267
imp 11297 89
all 11298
imp 11299 89
= 11296 5
imp 11301 89
all 11302
imp 11303 89
imp 5424 11304
imp 11300 11305
+ 2007 1
= 11307 17
imp 11308 89
all 11309
imp 11310 89
= 11307 5
imp 11312 89
all 11313
imp 11314 89
imp 108 11315
imp 11311 11316
all 11317
spec 125 9391 1467
spec 11318 6 11319
spec 11306 9423 11320
= 9391 6
imp 9395 11304
spec 110 9391 1467
spec 11323 6 11324
refl 6
law 11326
subst 11096 6 2089 9412 11327
subst 9395 2089 6 11328 9392
mp 11322 11325 11329
mp 11295 11321 11330
= 7 9391
imp 11332 89
all 11333
imp 11334 89
= 440 168
imp 11336 89
all 11337
imp 11338 89
imp 186 5424
imp 11339 11340
spec 5433 193 5434
spec 11341 9423 11342
mp 173 11343 1467
= 193 9423
imp 9422 186
spec 110 193 1467
spec 11346 9423 11347
subst 9426 9423 362 9425 9440
subst 9422 362 9423 11349 9442
mp 11345 11348 11350
mp 11335 11344 11351
mp 11291 11331 11352
mp 11278 11287 11353
intro 11354
gen 11355
gen 11356
mp 853 11273 11357
intro 11358
= 7286 894
imp 11360 89
all 11361
imp 11362 89
* 112 64
= 11364 69
spec 11361 64 1467
* 127 7439
= 11367 1
* 838 5
* 7640 17
= 11370 8783
refl 11369
law 11372
subst 11371 838 17 1467 11373
= 1 11370
spec 8149 1 8150
spec 7675 5 11376
subst 11375 11369 11364 11377 11373
subst 11368 11369 69 11374 11378
mp 11365 11366 11379
intro 11380
mp 11363 1467 11381
intro 11382
gen 11383
mp 841 1467 11384
intro 11385
dne 11386
intro 11387
gen 11388
gen 11389
gen 11390
mp 850 11359 11391
intro 11392
+ 8951 1
= 11394 69
imp 11395 89
all 11396
imp 11397 89
= 362 8951
imp 11399 89
all 11400
imp 11401 89
= 11394 5
imp 11403 89
all 11404
imp 11405 89
imp 11406 829
imp 11402 11407
spec 11026 8951 11027
spec 11408 59 11409
= 51 8951
= 51 1
imp 11412 829
spec 110 51 1467
spec 11413 8951 11414
= 1 8951
refl 8951
law 11417
subst 11416 8951 51 8966 11418
mp 11411 11415 11419
mp 11402 11410 11420
= 11394 148
imp 11422 89
all 11423
imp 11424 89
imp 829 11425
imp 1019 11426
= 6326 7640
imp 11428 89
all 11429
imp 11430 89
imp 108 11431
imp 905 11432
all 11433
spec 6341 5 6342
spec 11434 51 11435
spec 11427 1 11436
mp 825 11437 1467
mp 829 11438 1467
mp 11398 11421 11439
intro 11440
intro 11441
gen 11442
gen 11443
mp 837 11393 11444
intro 11445
spec 819 1 1467
mp 745 1467 1467
intro 11448
intro 11449
mp 818 11447 11450
intro 11451
dne 11452
gen 11453
mp 821 11446 11454
intro 11455
= 245 1257
imp 11457 89
all 11458
imp 11459 89
+ 1262 127
= 17 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11460 11466
imp 11467 89
imp 11468 89
imp 1251 11469
imp 11470 89
imp 11471 89
imp 394 11472
imp 11473 89
imp 11474 89
imp 377 11475
imp 11476 89
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
all 11481
imp 11482 89
= 440 1257
imp 11484 89
all 11485
imp 11486 89
+ 1262 112
= 17 11488
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 11487 11493
imp 11494 89
imp 11495 89
imp 1251 11496
imp 11497 89
imp 11498 89
imp 394 11499
imp 11500 89
imp 11501 89
imp 377 11502
imp 11503 89
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
imp 11510 104
imp 11483 11511
all 11512
all 11513
imp 11514 89
imp 816 11515
imp 11516 89
imp 819 11517
all 11518
= 245 364
imp 11520 89
all 11521
imp 11522 89
+ 369 127
= 17 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11523 11529
imp 11530 89
imp 11531 89
imp 439 11532
imp 11533 89
imp 11534 89
imp 394 11535
imp 11536 89
imp 11537 89
imp 377 11538
imp 11539 89
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 467 104
imp 11546 11547
all 11548
all 11549
= 245 381
imp 11551 89
all 11552
imp 11553 89
+ 386 127
= 17 11555
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
imp 11554 11560
imp 11561 89
imp 11562 89
imp 477 11563
imp 11564 89
imp 11565 89
imp 394 11566
imp 11567 89
imp 11568 89
imp 377 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 504 104
imp 11577 11578
all 11579
all 11580
imp 11581 89
imp 11550 11582
imp 11583 89
ind 819
spec 468 1 1467
mp 467 11586 1467
subst 1465 1 0 11587 8677
spec 468 5 1467
mp 11546 11589 1467
subst 5802 0 1 11588 11590
intro 11591
intro 11592
gen 11593
gen 11594
mp 11550 1467 11595
spec 506 1 1467
mp 504 11597 1467
subst 1465 1 51 11598 8677
spec 506 5 1467
mp 11577 11600 1467
subst 5802 51 1 11599 11601
intro 11602
intro 11603
gen 11604
gen 11605
mp 11581 11596 11606
intro 11607
mp 11584 11585 11608
mp 816 1467 1467
intro 11610
intro 11611
mp 818 1467 11612
intro 11613
dne 11614
mp 816 1467 11615
= 112 8
imp 11617 89
imp 2347 11618
imp 11619 89
imp 11620 89
imp 2604 11621
imp 11622 89
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
all 11627
imp 2406 661
imp 11629 89
imp 11630 89
imp 1635 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
imp 11636 89
all 11637
imp 11638 89
imp 1424 11639
spec 674 17 1467
spec 11640 5 11641
mp 11483 11642 1467
= 112 17
= 245 1729
imp 11645 89
all 11646
imp 11647 89
+ 1734 127
= 17 11649
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 11648 11654
imp 11655 89
imp 11656 89
imp 1727 11657
imp 11658 89
imp 11659 89
imp 394 11660
imp 11661 89
imp 11662 89
imp 377 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
= 440 1768
imp 11672 89
all 11673
imp 11674 89
+ 1773 112
= 17 11676
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
imp 11675 11681
imp 11682 89
imp 11683 89
imp 1766 11684
imp 11685 89
imp 11686 89
imp 394 11687
imp 11688 89
imp 11689 89
imp 377 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
= 127 8
imp 11699 89
imp 11698 11700
imp 11701 89
imp 11702 89
imp 11671 11703
imp 11704 89
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
all 11709
= 1330 1492
imp 11711 89
all 11712
imp 11713 89
+ 1497 246
= 17 11715
imp 11716 89
all 11717
imp 11718 89
imp 11719 89
imp 11714 11720
imp 11721 89
imp 11722 89
imp 1488 11723
imp 11724 89
imp 11725 89
imp 394 11726
imp 11727 89
imp 11728 89
imp 377 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
= 245 1851
imp 11738 89
all 11739
imp 11740 89
+ 1856 127
= 17 11742
imp 11743 89
all 11744
imp 11745 89
imp 11746 89
imp 11741 11747
imp 11748 89
imp 11749 89
imp 1849 11750
imp 11751 89
imp 11752 89
imp 394 11753
imp 11754 89
imp 11755 89
imp 377 11756
imp 11757 89
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
all 11762
imp 11763 89
= 440 1890
imp 11765 89
all 11766
imp 11767 89
+ 1895 112
= 17 11769
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
imp 11768 11774
imp 11775 89
imp 11776 89
imp 1888 11777
imp 11778 89
imp 11779 89
imp 394 11780
imp 11781 89
imp 11782 89
imp 377 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 11791 661
imp 11792 89
imp 11793 89
imp 11764 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 1714 11802
spec 674 127 1467
spec 11803 17 11804
mp 11737 11805 1467
= 127 112
= 246 127
= 1295 1
subst 6108 127 8 1467 6110
= 3214 18
= 1489 1729
imp 11812 89
all 11813
imp 11814 89
+ 1734 588
= 17 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
imp 11815 11821
imp 11822 89
imp 11823 89
imp 1727 11824
imp 11825 89
imp 11826 89
imp 394 11827
imp 11828 89
imp 11829 89
imp 377 11830
imp 11831 89
imp 11832 89
all 11833
imp 11834 89
imp 11835 89
all 11836
imp 11837 89
= 2042 1851
imp 11839 89
all 11840
imp 11841 89
+ 1856 536
= 17 11843
imp 11844 89
all 11845
imp 11846 89
imp 11847 89
imp 11842 11848
imp 11849 89
imp 11850 89
imp 1849 11851
imp 11852 89
imp 11853 89
imp 394 11854
imp 11855 89
imp 11856 89
imp 377 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
= 440 1851
imp 11866 89
all 11867
imp 11868 89
+ 1856 112
= 17 11870
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 11869 11875
imp 11876 89
imp 11877 89
imp 1849 11878
imp 11879 89
imp 11880 89
imp 394 11881
imp 11882 89
imp 11883 89
imp 377 11884
imp 11885 89
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 11892 5908
imp 11865 11893
= 396 3845
imp 11895 89
all 11896
imp 11897 89
imp 11898 435
all 11899
all 11900
all 11901
* 1636 5
s 11903
= 245 11904
imp 11905 89
all 11906
imp 11907 89
* 1 11904
+ 11909 127
= 17 11910
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 11908 11915
imp 11916 89
imp 11917 89
imp 11902 11918
imp 11919 89
imp 11920 89
imp 394 11921
imp 11922 89
imp 11923 89
imp 377 11924
imp 11925 89
imp 11926 89
all 11927
imp 11928 89
imp 11929 89
all 11930
imp 11931 89
= 440 11904
imp 11933 89
all 11934
imp 11935 89
+ 11909 112
= 17 11937
imp 11938 89
all 11939
imp 11940 89
imp 11941 89
imp 11936 11942
imp 11943 89
imp 11944 89
imp 11902 11945
imp 11946 89
imp 11947 89
imp 394 11948
imp 11949 89
imp 11950 89
imp 377 11951
imp 11952 89
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
all 11957
imp 11958 89
imp 11959 104
imp 11932 11960
all 11961
all 11962
= 396 3846
imp 11964 89
all 11965
imp 11966 89
imp 11967 435
all 11968
all 11969
all 11970
* 1675 5
s 11972
= 245 11973
imp 11974 89
all 11975
imp 11976 89
* 1 11973
+ 11978 127
= 17 11979
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
imp 11977 11984
imp 11985 89
imp 11986 89
imp 11971 11987
imp 11988 89
imp 11989 89
imp 394 11990
imp 11991 89
imp 11992 89
imp 377 11993
imp 11994 89
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
all 11999
imp 12000 89
= 440 11973
imp 12002 89
all 12003
imp 12004 89
+ 11978 112
= 17 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12005 12011
imp 12012 89
imp 12013 89
imp 11971 12014
imp 12015 89
imp 12016 89
imp 394 12017
imp 12018 89
imp 12019 89
imp 377 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 12028 104
imp 12001 12029
all 12030
all 12031
imp 12032 89
imp 11963 12033
mp 11963 1467 1467
intro 12035
intro 12036
mp 12034 1467 12037
intro 12038
dne 12039
spec 11962 112 12040
spec 11894 5 12041
mp 11838 12042 1467
mp 11671 12043 1467
refl 112
law 12045
subst 8614 112 5 12044 12046
= 25 18
= 1330 1768
imp 12049 89
all 12050
imp 12051 89
+ 1773 246
= 17 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 12052 12058
imp 12059 89
imp 12060 89
imp 1766 12061
imp 12062 89
imp 12063 89
imp 394 12064
imp 12065 89
imp 12066 89
imp 377 12067
imp 12068 89
imp 12069 89
all 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
= 1489 1890
imp 12076 89
all 12077
imp 12078 89
+ 1895 588
= 17 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 12079 12085
imp 12086 89
imp 12087 89
imp 1888 12088
imp 12089 89
imp 12090 89
imp 394 12091
imp 12092 89
imp 12093 89
imp 377 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
imp 11791 4079
imp 12102 12103
mp 12032 1467 1467
intro 12105
intro 12106
mp 12034 1467 12107
intro 12108
dne 12109
spec 12031 17 12110
spec 12104 1 12111
mp 12075 12112 1467
mp 11698 12113 1467
subst 4126 17 1 12114 4128
refl 8
law 12116
subst 12048 1 17 12115 12117
subst 11811 5 112 12047 12118
subst 11809 8 127 11810 12119
subst 4203 216 127 12120 1467
intro 12121
mp 11699 1467 1467
intro 12123
intro 12124
mp 11701 1467 12125
intro 12126
dne 12127
mp 11699 12122 12128
intro 12129
mp 11698 1467 1467
intro 12131
intro 12132
mp 11701 1467 12133
intro 12134
dne 12135
mp 11698 12130 12136
intro 12137
mp 11702 1467 1467
intro 12139
intro 12140
mp 11704 1467 12141
intro 12142
dne 12143
mp 11702 12138 12144
intro 12145
mp 11671 1467 1467
intro 12147
intro 12148
mp 11704 1467 12149
intro 12150
dne 12151
mp 11671 12146 12152
intro 12153
mp 11705 12154 1467
mp 11808 1467 12155
intro 12156
gen 12157
mp 11707 1467 12158
intro 12159
dne 12160
mp 11807 1467 12161
intro 12162
gen 12163
mp 11710 11806 12164
intro 12165
dne 12166
intro 12167
mp 11617 1467 1467
intro 12169
intro 12170
mp 11619 1467 12171
intro 12172
dne 12173
mp 11617 12168 12174
intro 12175
mp 2347 1467 1467
intro 12177
intro 12178
mp 11619 1467 12179
intro 12180
dne 12181
mp 2347 12176 12182
intro 12183
mp 11620 1467 1467
intro 12185
intro 12186
mp 11622 1467 12187
intro 12188
dne 12189
mp 11620 12184 12190
intro 12191
mp 2604 1467 1467
intro 12193
intro 12194
mp 11622 1467 12195
intro 12196
dne 12197
mp 2604 12192 12198
intro 12199
mp 11623 12200 1467
mp 11644 1467 12201
intro 12202
gen 12203
mp 11625 1467 12204
intro 12205
dne 12206
mp 37 1467 12207
intro 12208
gen 12209
mp 11628 11643 12210
intro 12211
dne 12212
intro 12213
intro 12214
gen 12215
gen 12216
mp 11514 11616 12217
intro 12218
intro 12219
gen 12220
mp 11519 11609 12221
mp 820 11456 12222
intro 12223
imp 11628 89
imp 2406 11700
imp 12226 89
imp 12227 89
imp 1635 12228
imp 12229 89
imp 12230 89
all 12231
imp 12232 89
imp 12233 89
all 12234
imp 12235 89
= 246 8
imp 12237 89
imp 11698 12238
imp 12239 89
imp 12240 89
imp 11671 12241
imp 12242 89
imp 12243 89
all 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
* 629 112
s 12250
= 7 12251
imp 12252 89
all 12253
imp 12254 89
* 1 12251
+ 12256 5
= 127 12257
imp 12258 89
all 12259
imp 12260 89
imp 12261 89
imp 12255 12262
imp 12263 89
imp 12264 89
all 12265
imp 1194 89
all 12267
imp 12268 89
= 588 306
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 304 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
all 12279
spec 534 17 1467
spec 12280 5 12281
spec 12269 244 12282
= 588 8
imp 12284 89
imp 11791 12285
imp 12286 89
imp 12287 89
imp 11764 12288
imp 12289 89
imp 12290 89
all 12291
imp 12292 89
imp 12293 89
all 12294
imp 12295 89
= 246 25
imp 12297 89
imp 11698 12298
imp 12299 89
imp 12300 89
imp 1757 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
spec 12294 5 1467
spec 12304 1 1467
= 246 370
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 368 12313
imp 12314 89
= 246 387
imp 12316 89
all 12317
imp 12318 89
imp 12319 89
imp 385 12320
imp 12321 89
= 676 335
imp 12323 89
all 12324
imp 12325 89
imp 12326 89
imp 333 12327
imp 12328 89
= 676 408
imp 12330 89
all 12331
imp 12332 89
imp 12333 89
imp 406 12334
imp 12335 89
= 676 426
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
imp 424 12341
imp 12342 89
imp 12336 12343
imp 12329 12344
imp 1562 12345
all 12346
all 12347
all 12348
= 246 1574
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 1572 12354
imp 12355 89
imp 12356 89
imp 12349 12357
imp 12358 89
imp 12359 89
imp 12322 12360
imp 12361 89
imp 12362 89
imp 12315 12363
imp 12364 89
imp 12365 89
all 12366
imp 12367 89
spec 1633 112 1467
s 6289
= 362 12370
imp 12371 89
all 12372
imp 12373 89
* 1 12370
+ 12375 0
= 127 12376
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 12374 12381
imp 12382 89
* 378 112
s 12384
= 379 12385
imp 12386 89
all 12387
imp 12388 89
* 1 12385
+ 12390 51
= 127 12391
imp 12392 89
all 12393
imp 12394 89
imp 12395 89
imp 12389 12396
imp 12397 89
= 169 5197
imp 12399 89
all 12400
imp 12401 89
+ 5202 17
= 536 12403
imp 12404 89
all 12405
imp 12406 89
imp 12407 89
imp 12402 12408
imp 12409 89
* 395 588
s 12411
= 7 12412
imp 12413 89
all 12414
imp 12415 89
* 1 12412
+ 12417 5
= 536 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12416 12423
imp 12424 89
* 418 588
s 12426
= 417 12427
imp 12428 89
all 12429
imp 12430 89
* 1 12427
+ 12432 18
= 536 12433
imp 12434 89
all 12435
imp 12436 89
imp 12437 89
imp 12431 12438
imp 12439 89
imp 12425 12440
imp 12410 12441
imp 583 12442
all 12443
all 12444
all 12445
* 589 112
s 12447
= 169 12448
imp 12449 89
all 12450
imp 12451 89
* 1 12448
+ 12453 17
= 127 12454
imp 12455 89
all 12456
imp 12457 89
imp 12458 89
imp 12452 12459
imp 12460 89
imp 12461 89
imp 12446 12462
imp 12463 89
imp 12464 89
imp 12398 12465
imp 12466 89
imp 12467 89
imp 12383 12468
imp 12469 89
spec 12366 17 1467
mp 12383 1467 1467
mp 12398 1467 1467
= 2961 1480
imp 12474 89
all 12475
imp 12476 89
= 440 5688
imp 12478 89
all 12479
imp 12480 89
+ 5693 112
= 676 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12481 12487
imp 12488 89
* 547 536
s 12490
= 7 12491
imp 12492 89
all 12493
imp 12494 89
* 1 12491
+ 12496 5
= 676 12497
imp 12498 89
all 12499
imp 12500 89
imp 12501 89
imp 12495 12502
imp 12503 89
* 548 536
s 12505
= 2997 12506
imp 12507 89
all 12508
imp 12509 89
* 1 12506
+ 12511 135
= 676 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 12510 12517
imp 12518 89
imp 12504 12519
imp 12489 12520
imp 12477 12521
= 3016 1675
imp 12523 89
all 12524
imp 12525 89
= 169 9487
imp 12527 89
all 12528
imp 12529 89
* 1 9487
+ 12531 17
= 579 12532
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
imp 12530 12537
imp 12538 89
* 755 676
s 12540
= 7 12541
imp 12542 89
all 12543
imp 12544 89
* 1 12541
+ 12546 5
= 579 12547
imp 12548 89
all 12549
imp 12550 89
imp 12551 89
imp 12545 12552
imp 12553 89
* 1255 676
s 12555
= 417 12556
imp 12557 89
all 12558
imp 12559 89
* 1 12556
+ 12561 18
= 579 12562
imp 12563 89
all 12564
imp 12565 89
imp 12566 89
imp 12560 12567
imp 12568 89
imp 12554 12569
imp 12539 12570
imp 12526 12571
all 12572
* 395 579
s 12574
= 7 12575
imp 12576 89
all 12577
imp 12578 89
* 1 12575
+ 12580 5
= 1478 12581
imp 12582 89
all 12583
imp 12584 89
imp 12585 89
imp 12579 12586
imp 12587 89
* 418 579
s 12589
= 417 12590
imp 12591 89
all 12592
imp 12593 89
* 1 12590
+ 12595 18
= 1478 12596
imp 12597 89
all 12598
imp 12599 89
imp 12600 89
imp 12594 12601
imp 12602 89
imp 12588 12603
imp 6463 12604
imp 1801 12605
all 12606
all 12607
spec 12608 17 1467
spec 12573 5 12609
spec 12522 1 12610
= 3132 1385
imp 12612 89
all 12613
imp 12614 89
= 2961 1478
imp 12616 89
all 12617
imp 12618 89
+ 1478 1
= 12620 5
imp 12621 89
all 12622
imp 12623 89
imp 12624 3140
imp 12619 12625
spec 3153 676 3155
spec 12626 1243 12627
mp 583 12628 1467
= 4403 1385
imp 12630 89
all 12631
imp 12632 89
= 3132 620
imp 12634 89
all 12635
imp 12636 89
= 12620 1479
imp 12638 89
all 12639
imp 12640 89
= 4291 5
imp 12642 89
all 12643
imp 12644 89
imp 12645 12624
imp 12641 12646
+ 1597 1
= 12648 17
imp 12649 89
all 12650
imp 12651 89
= 12648 5
imp 12653 89
all 12654
imp 12655 89
imp 108 12656
imp 12652 12657
all 12658
spec 125 676 1467
spec 12659 746 12660
spec 12647 1243 12661
spec 102 676 1467
mp 12637 12662 12663
= 4403 620
imp 12665 89
all 12666
imp 12667 89
imp 12645 12645
imp 4323 12669
= 4296 17
imp 12671 89
all 12672
imp 12673 89
imp 108 4331
imp 12674 12675
all 12676
spec 125 746 1467
spec 12677 746 12678
spec 12670 1243 12679
spec 92 746 1467
mp 12668 12680 12681
spec 102 746 1467
mp 12633 12682 12683
mp 12633 12664 12684
mp 12615 12629 12685
mp 1389 12611 12686
mp 12410 12687 1467
mp 12425 12688 1467
intro 12689
intro 12690
intro 12691
gen 12692
gen 12693
gen 12694
mp 12446 1467 12695
mp 12461 12696 1467
intro 12697
mp 12464 12473 12698
intro 12699
mp 12467 12472 12700
intro 12701
mp 12470 12471 12702
intro 12703
mp 12368 12369 12704
intro 12705
mp 1635 1467 12706
imp 1524 12345
all 12708
all 12709
all 12710
= 169 1530
imp 12712 89
all 12713
imp 12714 89
+ 1535 17
= 246 12716
imp 12717 89
all 12718
imp 12719 89
imp 12720 89
imp 12715 12721
imp 12722 89
imp 12723 89
imp 12711 12724
imp 12725 89
imp 12726 89
imp 12322 12727
imp 12728 89
imp 12729 89
imp 12315 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
spec 2404 112 1467
imp 624 12442
all 12737
all 12738
all 12739
imp 12740 12265
imp 12741 89
imp 12742 89
imp 12398 12743
imp 12744 89
imp 12745 89
imp 12383 12746
imp 12747 89
spec 12733 17 1467
= 2961 1479
imp 12750 89
all 12751
imp 12752 89
imp 12645 3140
imp 12753 12754
spec 3153 746 3155
spec 12755 1243 12756
mp 624 12757 1467
mp 12633 12758 12683
mp 1389 12611 12759
mp 12410 12760 1467
mp 12425 12761 1467
intro 12762
intro 12763
intro 12764
gen 12765
gen 12766
gen 12767
mp 12740 1467 12768
mp 12264 12769 1467
intro 12770
mp 12742 12473 12771
intro 12772
mp 12745 12472 12773
intro 12774
mp 12748 12749 12775
intro 12776
mp 12735 12736 12777
intro 12778
mp 2406 1467 12779
* 1394 112
s 12781
= 417 12782
imp 12783 89
all 12784
imp 12785 89
* 1 12782
+ 12787 18
= 127 12788
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
imp 12786 12793
imp 12794 89
= 1330 12782
imp 12796 89
all 12797
imp 12798 89
+ 12787 246
= 127 12800
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 12799 12805
imp 12806 89
* 1490 127
s 12808
= 1489 12809
imp 12810 89
all 12811
imp 12812 89
* 1 12809
+ 12814 588
= 246 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 12813 12820
imp 12821 89
= 7 12809
imp 12823 89
all 12824
imp 12825 89
+ 12814 5
= 246 12827
imp 12828 89
all 12829
imp 12830 89
imp 12831 89
imp 12826 12832
imp 12833 89
= 246 1
imp 12834 12835
imp 12822 12836
* 1684 246
s 12838
= 169 12839
imp 12840 89
all 12841
imp 12842 89
* 1 12839
+ 12844 17
= 588 12845
imp 12846 89
all 12847
imp 12848 89
imp 12849 89
imp 12843 12850
imp 12851 89
= 7 12839
imp 12853 89
all 12854
imp 12855 89
+ 12844 5
= 588 12857
imp 12858 89
all 12859
imp 12860 89
imp 12861 89
imp 12856 12862
imp 12863 89
imp 12864 104
imp 12852 12865
all 12866
imp 5469 104
imp 12410 12868
all 12869
all 12870
= 676 347
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 346 12876
imp 12877 89
imp 12878 104
imp 12329 12879
all 12880
all 12881
all 12882
spec 360 112 1467
spec 12883 17 12884
spec 12871 755 12885
spec 12867 127 12886
spec 12837 8 12887
mp 12807 12888 1467
+ 629 1
= 12890 629
imp 12891 89
all 12892
imp 12893 89
+ 538 1
= 12895 538
imp 12896 89
all 12897
imp 12898 89
* 537 127
s 12900
= 440 12901
imp 12902 89
all 12903
imp 12904 89
* 1 12901
+ 12906 112
= 246 12907
imp 12908 89
all 12909
imp 12910 89
imp 12911 89
imp 12905 12912
imp 12913 89
* 538 127
s 12915
= 7 12916
imp 12917 89
all 12918
imp 12919 89
* 1 12916
+ 12921 5
= 246 12922
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 12920 12927
imp 12928 89
= 2997 12809
imp 12930 89
all 12931
imp 12932 89
+ 12814 135
= 246 12934
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
imp 12933 12939
imp 12940 89
imp 12929 12941
imp 12914 12942
imp 12899 12943
+ 1243 1
= 12945 1243
imp 12946 89
all 12947
imp 12948 89
* 746 246
s 12950
= 169 12951
imp 12952 89
all 12953
imp 12954 89
* 1 12951
+ 12956 17
= 588 12957
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 12955 12962
imp 12963 89
* 1243 246
s 12965
= 7 12966
imp 12967 89
all 12968
imp 12969 89
* 1 12966
+ 12971 5
= 588 12972
imp 12973 89
all 12974
imp 12975 89
imp 12976 89
imp 12970 12977
imp 12978 89
= 417 12839
imp 12980 89
all 12981
imp 12982 89
+ 12844 18
= 588 12984
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
imp 12983 12989
imp 12990 89
imp 12979 12991
imp 12964 12992
imp 12949 12993
all 12994
imp 1389 12442
all 12996
all 12997
spec 12998 246 1467
spec 12995 5 12999
spec 12944 1 13000
spec 92 755 1467
mp 12894 13001 13002
mp 12461 13003 1467
mp 12264 13004 1467
mp 12795 12889 13005
mp 11699 12780 13006
intro 13007
mp 12227 12707 13008
intro 13009
mp 12230 12308 13010
intro 13011
mp 12306 12307 13012
intro 13013
mp 12296 1467 13014
intro 13015
gen 13016
mp 12266 12283 13017
intro 13018
dne 13019
mp 12249 1467 13020
intro 13021
gen 13022
mp 2753 2767 13023
intro 13024
dne 13025
intro 13026
mp 563 1467 1467
intro 13028
intro 13029
mp 565 1467 13030
intro 13031
dne 13032
mp 563 13027 13033
intro 13034
mp 546 1467 1467
intro 13036
intro 13037
mp 565 1467 13038
intro 13039
dne 13040
mp 546 13035 13041
intro 13042
mp 566 1467 1467
intro 13044
intro 13045
mp 568 1467 13046
intro 13047
dne 13048
mp 566 13043 13049
intro 13050
mp 568 1467 4636
intro 13052
dne 13053
mp 394 13051 13054
intro 13055
mp 569 1467 1467
intro 13057
intro 13058
mp 571 1467 13059
intro 13060
dne 13061
mp 569 13056 13062
intro 13063
mp 571 1467 4652
intro 13065
dne 13066
mp 377 13064 13067
intro 13068
mp 572 13069 1467
mp 12236 1467 13070
intro 13071
gen 13072
mp 574 1467 13073
intro 13074
dne 13075
mp 12225 1467 13076
intro 13077
gen 13078
mp 577 1467 13079
intro 13080
dne 13081
intro 13082
gen 13083
gen 13084
mp 675 12224 13085
intro 13086
imp 322 89
all 13088
+ 996 5
= 13090 17
imp 13091 89
all 13092
imp 13093 89
imp 13094 89
imp 346 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
* 193 5
spec 523 13101 1467
spec 13100 17 13102
imp 354 89
all 13104
imp 13105 89
spec 13104 1 1467
= 13090 246
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
imp 346 13112
imp 13113 89
imp 13114 354
* 922 1
+ 13116 5
= 13117 588
imp 13118 89
all 13119
imp 13120 89
imp 13121 89
imp 5009 13122
imp 13123 89
imp 13124 5399
all 13125
= 315 536
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
imp 304 13131
imp 13132 89
= 536 306
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 304 13138
imp 13139 89
imp 13133 13140
all 13141
all 13142
spec 528 112 1467
spec 13143 17 13144
spec 13126 5 13145
spec 13115 1 13146
mp 322 13147 1467
mp 313 13107 13148
intro 13149
mp 13106 1467 13150
intro 13151
gen 13152
mp 13089 13103 13153
intro 13154
dne 13155
gen 13156
gen 13157
gen 13158
mp 535 13087 13159
intro 13160
mp 304 1467 1467
intro 13162
intro 13163
mp 321 1467 13164
intro 13165
dne 13166
mp 304 1467 13167
mp 319 1467 1467
intro 13169
intro 13170
mp 321 1467 13171
intro 13172
dne 13173
spec 337 1 1467
+ 6191 17
= 13176 42
= 996 334
spec 66 300 1467
spec 13178 1 13179
refl 315
law 13181
subst 13177 314 305 13180 13182
= 1 13176
subst 13184 315 127 1467 13182
subst 12835 315 306 13183 13185
mp 307 13175 13186
intro 13187
mp 339 1467 13188
intro 13189
gen 13190
mp 318 13174 13191
intro 13192
dne 13193
mp 310 13168 13194
intro 13195
intro 13196
gen 13197
gen 13198
gen 13199
gen 13200
mp 529 13161 13201
intro 13202
= 285 168
imp 13204 89
all 13205
imp 13206 89
imp 13207 89
imp 284 13208
imp 13209 89
imp 13210 89
all 13211
imp 13212 89
imp 522 13213
all 13214
= 7 168
imp 13216 89
all 13217
imp 13218 89
+ 10178 5
= 13220 0
imp 13221 89
all 13222
imp 13223 89
imp 13224 89
imp 13219 13225
imp 13226 89
imp 13227 89
all 13228
imp 13229 89
ind 522
+ 58 0
= 13232 0
imp 13233 89
all 13234
imp 13235 89
imp 13236 89
imp 511 13237
imp 13238 89
spec 13228 0 1467
* 193 0
+ 13241 0
= 13242 0
spec 13234 0 1467
* 6 0
+ 13245 0
= 13246 1
mul0 193
law 13248
add0 13241
law 13250
subst 13247 13241 0 13249 13251
mp 13243 13244 13252
intro 13253
mp 13236 11018 13254
intro 13255
mp 13239 13240 13256
intro 13257
mp 13230 13231 13258
+ 255 5
= 13260 267
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 8445 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
mp 516 1467 1467
intro 13271
intro 13272
mp 518 1467 13273
intro 13274
dne 13275
+ 9570 5
= 13277 244
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
imp 8536 13282
imp 13283 89
imp 13284 89
all 13285
imp 13286 89
= 6 267
imp 13288 89
+ 3154 1
= 13290 244
imp 13291 89
all 13292
imp 13293 89
+ 255 168
= 13295 267
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 13294 13300
imp 13301 89
spec 13285 6 1467
imp 9390 89
= 396 5
imp 13305 89
all 13306
imp 13307 89
imp 13304 13308
imp 5424 13309
spec 210 6 1467
spec 13310 267 13311
mp 5367 13312 1467
mp 13289 13313 1467
mp 13294 1467 13314
+ 272 6
= 13316 168
spec 13297 1 1467
+ 252 168
= 13319 1
s 285
+ 252 17
s 13322
= 13323 193
refl 13321
law 13325
subst 13324 285 17 1467 13326
addS 272 5
law 13328
subst 13320 13321 168 13327 13329
mp 13317 13318 13330
intro 13331
mp 13299 13315 13332
intro 13333
mp 13302 13303 13334
intro 13335
mp 13287 1467 13336
intro 13337
+ 255 0
= 13339 267
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 6315 13344
imp 13345 89
spec 13285 0 1467
spec 511 112 1467
mp 6315 1467 13348
* 267 193
+ 13350 0
= 13351 168
spec 13341 193 1467
* 244 6
+ 13354 0
= 13355 1
+ 272 267
+ 252 244
= 13358 1
+ 64 1
+ 64 168
= 13360 13361
= 1 244
subst 11096 6 267 1467 11327
refl 267
law 13365
subst 13363 267 6 13364 13366
+ 58 6
refl 13368
law 13369
subst 13362 6 267 13367 13370
subst 13359 13316 168 13330 13371
mulS 267 1
law 13373
add0 13350
law 13375
subst 13356 13350 13357 13374 13376
subst 13356 13357 168 13372 13377
mp 13352 13353 13378
intro 13379
mp 13343 13349 13380
intro 13381
mp 13346 13347 13382
intro 13383
mp 13287 1467 13384
intro 13385
mp 13289 13338 13386
intro 13387
dne 13388
mp 13287 1467 13389
intro 13390
gen 13391
mp 515 13276 13392
intro 13393
dne 13394
intro 13395
mp 284 1467 1467
intro 13397
intro 13398
mp 518 1467 13399
intro 13400
dne 13401
mp 284 13396 13402
mp 13270 1467 13403
intro 13404
gen 13405
mp 521 1467 13406
intro 13407
dne 13408
intro 13409
gen 13410
mp 13215 13259 13411
gen 13412
mp 524 13203 13413
intro 13414
imp 97 511
spec 175 0 1467
spec 13416 1 13417
mp 97 13418 8427
gen 13419
mp 512 13415 13420
intro 13421
= 5 51
= 17 51
= 245 2887
imp 13425 89
all 13426
imp 13427 89
+ 2892 127
= 112 13429
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 13428 13434
imp 13435 89
imp 3484 4079
imp 13436 13437
= 169 12385
imp 13439 89
all 13440
imp 13441 89
+ 12390 17
= 127 13443
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
imp 13442 13448
imp 13449 89
= 7 12385
imp 13451 89
all 13452
imp 13453 89
+ 12390 5
= 127 13455
imp 13456 89
all 13457
imp 13458 89
imp 13459 89
imp 13454 13460
imp 13461 89
imp 13462 104
imp 13450 13463
all 13464
= 588 347
imp 13466 89
all 13467
imp 13468 89
imp 13469 89
imp 346 13470
imp 13471 89
imp 13472 104
imp 3335 13473
all 13474
all 13475
all 13476
spec 360 5 1467
spec 13477 1 13478
spec 358 51 13479
spec 13465 17 13480
spec 13438 51 13481
mp 489 13482 1467
mp 394 13483 1467
intro 13484
mp 489 1467 1467
intro 13486
intro 13487
mp 491 1467 13488
intro 13489
dne 13490
mp 489 13485 13491
intro 13492
mp 477 1467 1467
intro 13494
intro 13495
mp 491 1467 13496
intro 13497
dne 13498
mp 477 13493 13499
intro 13500
mp 492 1467 1467
intro 13502
intro 13503
mp 494 1467 13504
intro 13505
dne 13506
mp 492 13501 13507
intro 13508
mp 494 1467 4636
intro 13510
dne 13511
mp 394 13509 13512
intro 13513
mp 495 1467 1467
intro 13515
intro 13516
mp 497 1467 13517
intro 13518
dne 13519
mp 495 13514 13520
intro 13521
mp 497 1467 4652
intro 13523
dne 13524
mp 377 13522 13525
intro 13526
mp 498 13527 1467
mp 13424 1467 13528
intro 13529
gen 13530
mp 500 1467 13531
intro 13532
dne 13533
mp 13423 1467 13534
intro 13535
gen 13536
mp 503 1467 13537
intro 13538
dne 13539
intro 13540
gen 13541
mp 507 13422 13542
intro 13543
= 245 2872
imp 13545 89
all 13546
imp 13547 89
+ 2877 127
= 112 13549
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 13548 13554
imp 13555 89
imp 3426 4079
imp 13556 13557
= 169 12370
imp 13559 89
all 13560
imp 13561 89
+ 12375 17
= 127 13563
imp 13564 89
all 13565
imp 13566 89
imp 13567 89
imp 13562 13568
imp 13569 89
= 7 12370
imp 13571 89
all 13572
imp 13573 89
+ 12375 5
= 127 13575
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 13574 13580
imp 13581 89
imp 13582 104
imp 13570 13583
all 13584
spec 358 0 13479
spec 13585 17 13586
spec 13558 0 13587
mp 452 13588 1467
mp 377 13589 1467
intro 13590
mp 452 1467 1467
intro 13592
intro 13593
mp 454 1467 13594
intro 13595
dne 13596
mp 452 13591 13597
intro 13598
mp 439 1467 1467
intro 13600
intro 13601
mp 454 1467 13602
intro 13603
dne 13604
mp 439 13599 13605
intro 13606
mp 455 1467 1467
intro 13608
intro 13609
mp 457 1467 13610
intro 13611
dne 13612
mp 455 13607 13613
intro 13614
mp 457 1467 4636
intro 13616
dne 13617
mp 394 13615 13618
intro 13619
mp 458 1467 1467
intro 13621
intro 13622
mp 460 1467 13623
intro 13624
dne 13625
mp 458 13620 13626
intro 13627
mp 460 1467 4652
intro 13629
dne 13630
mp 377 13628 13631
intro 13632
mp 461 13633 1467
mp 1473 1467 13634
intro 13635
gen 13636
mp 463 1467 13637
intro 13638
dne 13639
mp 1445 1467 13640
intro 13641
gen 13642
mp 466 1467 13643
intro 13644
dne 13645
intro 13646
gen 13647
mp 469 13544 13648
intro 13649
+ 996 17
= 13651 246
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 333 13656
imp 13657 89
+ 6368 112
= 13659 588
imp 13660 89
all 13661
imp 13662 89
imp 13663 89
imp 6172 13664
imp 13665 89
+ 6368 5
= 13667 588
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
imp 3820 13672
imp 13673 89
imp 13674 5802
imp 13666 13675
+ 6380 17
= 13677 536
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 5537 13682
imp 13683 89
= 7 5533
imp 13685 89
all 13686
imp 13687 89
+ 6380 5
= 13689 536
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 13688 13694
imp 13695 89
imp 13696 104
imp 13684 13697
all 13698
= 273 676
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 271 13704
imp 13705 89
= 285 676
imp 13707 89
all 13708
imp 13709 89
imp 13710 89
imp 284 13711
imp 13712 89
imp 13713 104
imp 13706 13714
all 13715
all 13716
spec 297 127 1467
spec 13717 299 13718
spec 13699 5 13719
spec 13676 1 13720
imp 3829 13674
+ 6402 5
= 13723 536
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
imp 1043 13728
imp 13729 89
imp 1052 13730
all 13731
= 676 306
imp 13733 89
all 13734
imp 13735 89
imp 13736 89
imp 304 13737
imp 13738 89
= 315 676
imp 13740 89
all 13741
imp 13742 89
imp 13743 89
imp 304 13744
imp 13745 89
imp 13739 13746
all 13747
all 13748
spec 326 127 1467
spec 13749 112 13750
spec 13732 17 13751
spec 13722 5 13752
mp 342 13753 1467
mp 13658 13721 13754
spec 13722 1 13752
mp 354 13756 1467
mp 13114 13755 13757
intro 13758
intro 13759
gen 13760
gen 13761
gen 13762
gen 13763
gen 13764
mp 361 13650 13765
intro 13766
mp 312 1467 13164
intro 13768
dne 13769
mp 304 1467 13770
spec 13653 1 1467
= 13176 1
subst 13773 306 127 6111 13183
mp 316 13772 13774
intro 13775
mp 13655 1467 13776
intro 13777
gen 13778
mp 309 6101 13779
intro 13780
dne 13781
mp 319 13771 13782
intro 13783
intro 13784
gen 13785
gen 13786
gen 13787
gen 13788
mp 327 13767 13789
intro 13790
imp 257 89
all 13792
= 253 13322
= 6754 3214
imp 13795 11807
= 2014 13
= 246 5
imp 13797 13798
all 13799
spec 46 112 1467
spec 13800 17 13801
spec 13796 252 13802
+ 2737 127
= 13804 1
+ 9570 112
+ 2737 112
= 13806 13807
imp 864 5802
imp 121 13809
spec 214 5 1467
spec 13810 1 13811
= 440 247
imp 13813 89
all 13814
imp 13815 89
= 245 589
imp 13817 89
all 13818
imp 13819 89
+ 685 112
= 13821 588
+ 9570 127
= 13823 588
imp 13824 204
imp 13822 13825
imp 13820 13826
= 1330 537
imp 13828 89
all 13829
imp 13830 89
+ 590 127
= 13832 536
* 589 1
+ 13834 246
= 13835 536
imp 13836 204
imp 13833 13837
imp 13831 13838
all 13839
= 1489 746
imp 13841 89
all 13842
imp 13843 89
+ 1567 246
= 13845 676
* 537 1
+ 13847 17
= 13848 676
imp 13849 204
imp 13846 13850
imp 13844 13851
all 13852
all 13853
= 245 620
imp 13855 89
all 13856
imp 13857 89
+ 1606 112
= 13859 579
* 746 1
+ 13861 17
= 13862 579
imp 13863 204
imp 13860 13864
imp 13858 13865
all 13866
all 13867
all 13868
= 253 1478
= 256 1478
imp 13871 204
imp 13870 13872
imp 251 13873
all 13874
all 13875
all 13876
all 13877
spec 265 246 1467
spec 13878 127 13879
spec 13869 17 13880
spec 13854 112 13881
spec 13840 1 13882
spec 13827 5 13883
mp 13816 13884 1467
mp 257 13885 1467
mp 254 13886 1467
mp 108 13812 13887
= 1330 589
imp 13889 89
all 13890
imp 13891 89
= 13804 588
= 13806 588
imp 13894 864
imp 13893 13895
imp 13892 13896
= 1489 537
imp 13898 89
all 13899
imp 13900 89
+ 590 246
= 13902 536
+ 13834 127
= 13904 536
imp 13905 204
imp 13903 13906
imp 13901 13907
all 13908
= 2042 746
imp 13910 89
all 13911
imp 13912 89
+ 1567 588
= 13914 676
imp 13915 13850
imp 13913 13916
all 13917
all 13918
spec 13869 112 13880
spec 13919 17 13920
spec 13909 5 13921
spec 13897 1 13922
mp 251 13923 1467
mp 254 13924 1467
mp 257 13925 1467
mp 204 13888 13926
subst 232 5 1 13927 5837
subst 1465 1 5 13928 8677
refl 13322
law 13930
subst 13808 5 1 13929 13931
= 1 13821
refl 256
law 13934
subst 13933 256 246 1467 13935
subst 4203 256 13322 13932 13936
subst 13805 246 13322 13937 1467
mp 13794 13803 13938
mp 11644 1467 13939
intro 13940
gen 13941
mp 13793 1467 13942
intro 13943
dne 13944
mp 37 1467 13945
intro 13946
gen 13947
mp 276 1467 13948
intro 13949
dne 13950
intro 13951
mp 289 1467 1467
intro 13953
intro 13954
mp 291 1467 13955
intro 13956
dne 13957
mp 289 13952 13958
intro 13959
mp 291 1467 13399
intro 13961
dne 13962
mp 284 13960 13963
intro 13964
mp 292 13965 1467
intro 13966
mp 277 1467 1467
intro 13968
intro 13969
mp 279 1467 13970
intro 13971
dne 13972
mp 277 13967 13973
intro 13974
mp 271 1467 1467
intro 13976
intro 13977
mp 279 1467 13978
intro 13979
dne 13980
mp 271 13975 13981
intro 13982
mp 280 13983 1467
intro 13984
intro 13985
gen 13986
gen 13987
gen 13988
gen 13989
mp 298 13791 13990
intro 13991
s 13804
+ 13993 1
= 13994 13804
imp 13995 89
all 13996
imp 13997 89
spec 181 253 1467
+ 13821 1
= 14000 13804
imp 14001 89
all 14002
imp 14003 89
= 13994 13821
imp 14005 89
all 14006
imp 14007 89
+ 12447 246
s 14009
+ 14010 1
* 589 17
+ 14012 127
= 14011 14013
imp 14014 89
all 14015
imp 14016 89
+ 14013 1
= 14018 5
imp 14019 89
all 14020
imp 14021 89
= 14011 5
imp 14023 89
all 14024
imp 14025 89
imp 14022 14026
imp 14017 14027
+ 12900 588
s 14029
+ 14030 1
= 14031 17
imp 14032 89
all 14033
imp 14034 89
= 14031 5
imp 14036 89
all 14037
imp 14038 89
imp 108 14039
imp 14035 14040
all 14041
s 253
spec 125 14043 1467
spec 14042 256 14044
spec 14028 253 14045
+ 2737 247
+ 14047 1
= 14048 13821
imp 14049 89
all 14050
imp 14051 89
= 13994 14047
imp 14053 89
all 14054
imp 14055 89
+ 12447 589
= 14011 14057
imp 14058 89
all 14059
imp 14060 89
+ 14057 1
= 14062 5
imp 14063 89
all 14064
imp 14065 89
imp 14066 14026
imp 14061 14067
spec 14042 13358 14044
spec 14068 256 14069
+ 2737 244
+ 14071 1
= 14072 14047
imp 14073 89
all 14074
imp 14075 89
= 13994 14071
imp 14077 89
all 14078
imp 14079 89
+ 12447 247
= 14011 14081
imp 14082 89
all 14083
imp 14084 89
+ 14081 1
= 14086 5
imp 14087 89
all 14088
imp 14089 89
imp 14090 14026
imp 14085 14091
+ 252 267
spec 14042 14093 14044
spec 14092 13358 14094
= 14043 14093
= 13993 1
imp 14097 14026
spec 110 14043 1467
spec 14098 14093 14099
= 1 14071
addS 252 112
law 14102
refl 14093
law 14104
subst 14101 14093 14043 14103 14105
mp 14096 14100 14106
mp 14080 14095 14107
+ 2737 1
= 14109 2737
imp 14110 89
all 14111
imp 14112 89
+ 12447 1
= 14114 12447
imp 14115 89
all 14116
imp 14117 89
+ 12447 5
= 14086 14119
imp 14120 89
all 14121
imp 14122 89
imp 4021 14123
imp 14118 14124
+ 12900 1
= 14126 12900
imp 14127 89
all 14128
imp 14129 89
+ 12900 17
+ 14131 1
+ 12900 5
= 14132 14133
imp 14134 89
all 14135
imp 14136 89
imp 108 14137
imp 14130 14138
all 14139
+ 12950 1
= 14141 112
imp 14142 89
all 14143
imp 14144 89
+ 12950 17
+ 14146 1
= 14147 135
imp 14148 89
all 14149
imp 14150 89
imp 108 14151
imp 14145 14152
all 14153
all 14154
spec 144 252 1467
spec 14155 252 14156
spec 14140 267 14157
spec 14125 244 14158
spec 92 252 1467
mp 14113 14159 14160
mp 251 14161 1467
mp 14076 14108 14162
mp 14056 14070 14163
+ 685 1
= 14165 13821
imp 14166 89
all 14167
imp 14168 89
= 14048 685
imp 14170 89
all 14171
imp 14172 89
= 14062 14012
imp 14174 89
all 14175
imp 14176 89
+ 14012 1
= 14178 5
imp 14179 89
all 14180
imp 14181 89
imp 14182 14066
imp 14177 14183
+ 12900 537
+ 14185 1
= 14186 17
imp 14187 89
all 14188
imp 14189 89
= 14186 5
imp 14191 89
all 14192
imp 14193 89
imp 108 14194
imp 14190 14195
all 14196
spec 125 13358 1467
spec 14197 255 14198
spec 14184 256 14199
* 247 168
+ 14201 1
= 14202 685
imp 14203 89
all 14204
imp 14205 89
= 14048 14201
imp 14207 89
all 14208
imp 14209 89
* 589 267
= 14062 14211
imp 14212 89
all 14213
imp 14214 89
+ 14211 1
= 14216 5
imp 14217 89
all 14218
imp 14219 89
imp 14220 14066
imp 14215 14221
spec 14197 13354 14198
spec 14222 255 14223
= 13358 13354
= 14047 1
imp 14226 14066
spec 110 13358 1467
spec 14227 13354 14228
= 1 14201
mulS 244 5
law 14231
refl 13354
law 14233
subst 14230 13354 13358 14232 14234
mp 14225 14229 14235
mp 14210 14224 14236
= 1330 247
imp 14238 89
all 14239
imp 14240 89
= 1489 589
imp 14242 89
all 14243
imp 14244 89
= 14216 590
imp 14246 89
all 14247
imp 14248 89
imp 5424 14249
imp 14245 14250
= 2042 537
imp 14252 89
all 14253
imp 14254 89
* 537 17
+ 14256 1
= 14257 1567
imp 14258 89
all 14259
imp 14260 89
imp 108 14261
imp 14255 14262
all 14263
+ 746 1
= 14265 112
imp 14266 89
all 14267
imp 14268 89
* 746 17
+ 14270 1
= 14271 148
imp 14272 89
all 14273
imp 14274 89
imp 108 14275
imp 14269 14276
all 14277
all 14278
spec 157 244 1467
spec 14279 244 14280
spec 14264 6 14281
spec 14251 1 14282
spec 92 244 1467
mp 14241 14283 14284
mp 186 14285 1467
mp 14206 14237 14286
mp 14173 14200 14287
= 256 256
spec 14167 17 1467
mp 14289 14290 13935
intro 14291
mp 14169 14288 14292
mp 14052 14164 14293
mp 14008 14046 14294
= 256 253
= 13821 1
imp 14297 14022
spec 110 256 1467
spec 14298 253 14299
= 1 13804
refl 253
law 14302
subst 14301 253 246 1467 14303
subst 14297 246 253 14304 1467
mp 14296 14300 14305
mp 14004 14295 14306
mp 13998 13999 14307
intro 14308
imp 204 89
spec 242 1 1467
spec 241 5 14311
mp 14310 14312 1467
mp 186 14309 14313
intro 14314
dne 14315
intro 14316
intro 14317
intro 14318
gen 14319
gen 14320
gen 14321
gen 14322
gen 14323
gen 14324
mp 266 13992 14325
intro 14326
imp 1465 89
spec 209 5 8658
imp 872 864
spec 206 5 1467
spec 14330 1 14331
mp 200 14332 1467
mp 204 14329 14333
spec 11226 1 11227
subst 1465 1 5 1467 8677
mp 104 14335 14336
mp 108 1467 14337
intro 14338
mp 14328 14334 14339
intro 14340
gen 14341
gen 14342
mp 243 14327 14343
intro 14344
= 8 4130
= 13 3214
= 5 112
imp 14347 14348
spec 46 1 1467
spec 45 17 14350
spec 14349 5 14351
= 18 1
spec 5157 5 5158
mp 222 1467 1467
intro 14355
intro 14356
mp 230 1467 14357
intro 14358
dne 14359
= 4130 18
spec 218 17 1467
= 1 216
refl 18
law 14364
subst 14363 18 4130 14354 14365
mp 14361 14362 14366
intro 14367
mp 220 14360 14368
subst 14353 18 4130 14354 14369
mp 14346 14352 14370
intro 14371
gen 14372
gen 14373
gen 14374
mp 236 14345 14375
intro 14376
spec 5433 1 5434
spec 8421 5 14378
spec 5805 1 5806
mp 108 14380 1467
mp 187 14381 1467
mp 186 14379 14382
mp 204 14383 1467
mp 5415 5416 14384
intro 14385
dne 14386
intro 14387
intro 14388
gen 14389
gen 14390
mp 215 14377 14391
intro 14392
mp 192 10956 1467
= 245 112
imp 14395 89
all 14396
imp 14397 89
spec 14396 1 1467
+ 244 5
= 14400 1
= 1 133
refl 135
law 14403
subst 14402 135 17 1467 14404
subst 4126 17 135 14405 4128
= 14400 128
+ 51 3214
+ 112 193
+ 127 6
= 1 14410
= 14410 1
+ 112 362
+ 127 2089
= 14414 1
+ 51 113
+ 51 4961
= 14417 362
spec 7179 1 7180
refl 14416
law 14420
subst 14418 113 3214 14419 14421
+ 127 362
+ 51 128
= 14423 14424
spec 7191 51 7192
spec 14425 1 14426
subst 14415 14416 14408 14422 14427
= 14410 128
refl 14409
law 14430
subst 14429 193 362 9442 14431
subst 14412 14413 14408 14428 14432
subst 14411 14409 14408 14433 14431
+ 7584 1
+ 2010 5
= 14436 1
+ 2010 1
= 14438 14424
spec 2093 112 2094
spec 14439 1 14440
subst 14437 14416 14408 14422 14441
= 14400 13
refl 440
law 14444
subst 14443 267 7584 7810 14445
subst 14401 14435 14408 14442 14446
subst 14401 14408 14409 14434 14447
subst 14407 193 5 10195 14448
subst 14401 135 17 14406 14449
mp 8416 14399 14450
intro 14451
mp 14398 1467 14452
intro 14453
gen 14454
mp 196 14394 14455
intro 14456
dne 14457
mp 8419 1467 14458
intro 14459
= 112 113
= 1 7796
refl 9398
law 14463
subst 14462 9398 17 9812 14464
subst 14461 0 1 10963 14465
subst 4079 25 5 1467 14466
mp 37 1467 14467
intro 14468
dne 14469
mp 8419 1467 14470
intro 14471
mp 192 14460 14472
intro 14473
dne 14474
mp 8419 1467 14475
intro 14476
gen 14477
mp 107 1467 14478
intro 14479
dne 14480
intro 14481
intro 14482
gen 14483
gen 14484
mp 211 14393 14485
intro 14486
imp 186 89
= 8 168
imp 14489 89
all 14490
imp 14491 89
imp 14488 14492
all 14493
imp 206 14494
all 14495
imp 97 89
imp 14497 10991
all 14498
ind 206
mp 97 1467 8427
intro 14501
dne 14502
intro 14503
gen 14504
mp 14499 14500 14505
= 25 267
imp 14507 89
all 14508
imp 14509 89
spec 175 1 1467
spec 174 17 14511
imp 11053 909
spec 14513 1 1467
imp 1085 4092
spec 175 17 1467
spec 14515 1 14516
mp 121 14517 1467
subst 4011 193 5 10195 14518
mp 8419 1467 14519
intro 14520
mp 872 14514 14521
mp 864 14512 14522
subst 11049 193 5 10195 14523
mp 14510 1467 14524
intro 14525
gen 14526
mp 196 14394 14527
intro 14528
dne 14529
mp 14492 1467 14530
intro 14531
spec 97 6 1467
subst 10974 0 1 10963 14533
mp 14492 1467 14534
intro 14535
mp 192 14532 14536
intro 14537
dne 14538
intro 14539
gen 14540
intro 14541
gen 14542
mp 14496 14506 14543
mp 207 14487 14544
intro 14545
= 193 0
imp 14547 89
= 6 193
imp 14549 89
all 14550
imp 14551 89
imp 14548 14552
imp 198 14553
all 14554
= 0 0
imp 14556 89
= 0 193
imp 14558 89
all 14559
imp 14560 89
imp 14557 14561
ind 198
refl 0
law 14564
mp 14556 1467 14565
intro 14566
dne 14567
intro 14568
mp 14562 14563 14569
= 193 193
spec 14550 1 1467
refl 193
law 14573
mp 14571 14572 14574
intro 14575
intro 14576
intro 14577
gen 14578
mp 14555 14570 14579
mp 199 14546 14580
intro 14581
mp 186 14379 1467
spec 110 1 1467
spec 109 5 14584
subst 232 5 1 1467 5837
mp 1465 14585 14586
mp 204 14583 14587
mp 5415 5416 14588
intro 14589
intro 14590
gen 14591
gen 14592
mp 190 14582 14593
intro 14594
nz 1
law 14596
+ 5 193
= 14598 9396
+ 1 6
= 14600 9428
= 6 0
imp 14601 14602
+ 1 168
= 14604 13
= 168 5
imp 14605 14606
all 14607
spec 46 193 1467
spec 14608 0 14609
spec 14603 5 14610
+ 17 6
= 14612 1
= 1 9398
refl 9396
law 14615
subst 14614 9396 5 9402 14616
subst 9374 5 9396 14617 1467
+ 17 2089
= 14619 1
+ 17 362
= 14621 9384
spec 7032 51 7033
spec 14622 1 14623
subst 14620 2091 9371 9382 14624
= 14612 25
refl 14598
law 14627
subst 14626 193 362 9442 14628
subst 14613 8275 9371 14625 14629
subst 14613 9371 7 9417 14630
subst 14613 7 9396 14618 14631
mp 14599 14611 14632
mp 14547 14597 14633
mp 89 1467 14634
intro 14635
gen 14636
mp 179 1467 14637
intro 14638
dne 14639
intro 14640
gen 14641
mp 182 14595 14642
intro 14643
spec 11337 1 1467
+ 267 5
= 14646 193
= 1 135
refl 25
law 14649
subst 14648 25 5 1467 14650
subst 232 5 25 14651 5837
= 14646 1
+ 51 42
s 25
= 1 2996
= 2996 1
+ 42 51
+ 1433 51
= 14659 1
+ 1 9375
spec 8276 17 8278
+ 1 9393
+ 5 7792
= 14664 8
refl 14663
law 14666
subst 14665 9393 9375 9807 14667
= 1440 7030
spec 22 17 6750
spec 14669 51 14670
subst 14660 14663 14661 14668 14671
subst 14660 14661 14654 14662 14672
s 42
= 1 14659
+ 42 0
s 14676
+ 1433 0
s 14678
= 14679 193
add0 42
law 14681
refl 14677
law 14683
subst 14680 14676 42 14682 14684
addS 42 0
law 14686
subst 14660 14677 14674 14685 14687
refl 14658
law 14689
subst 14675 14658 14674 14688 14690
= 2996 193
spec 5157 1 5158
refl 14655
law 14694
subst 14692 25 42 14693 14695
subst 14657 14674 14658 14691 14696
subst 14657 14658 14654 14673 14697
subst 14656 14655 14654 14698 14695
+ 7584 5
= 14700 1
+ 51 135
= 14702 362
refl 9384
law 14704
subst 14703 25 42 14693 14705
= 14435 14416
spec 2093 17 2094
spec 14707 1 14708
subst 14701 9384 14654 14706 14709
= 14646 13
refl 169
law 14712
subst 14711 168 9375 9822 14713
subst 14653 9383 14654 14710 14714
subst 14653 14654 14655 14699 14715
subst 14647 25 5 14652 14716
mp 170 14645 14717
intro 14718
mp 11339 1467 14719
intro 14720
gen 14721
mp 107 1467 14722
intro 14723
dne 14724
intro 14725
gen 14726
gen 14727
mp 176 14644 14728
intro 14729
spec 130 1 1467
+ 113 5
= 14732 18
= 7507 113
= 4961 112
imp 14734 14735
= 4830 8
= 4829 5
imp 14737 14738
all 14739
spec 40 113 1467
spec 14740 17 14741
spec 14736 5 14742
+ 4961 17
= 14744 1
+ 1 1433
+ 133 5
= 1 14747
= 14747 1
+ 1450 5
= 14750 1
+ 5 3214
spec 32 112 7048
+ 17 4961
= 14754 25
refl 7030
law 14756
subst 14755 113 3214 14419 14757
+ 17 128
= 1456 14759
spec 6707 112 6708
spec 14760 1 14761
subst 14751 7030 14752 14758 14762
subst 14751 14752 14746 14753 14763
= 14747 13
spec 7179 5 7180
refl 159
law 14767
subst 14765 135 1433 14766 14768
subst 14749 1440 14746 14764 14769
subst 14748 159 14746 14770 14768
+ 3214 5
+ 5 127
+ 14773 17
= 14774 1
+ 1 135
+ 5 133
= 14777 8
refl 14776
law 14779
subst 14778 135 1433 14766 14780
+ 14773 1
= 14782 7200
spec 22 112 6750
spec 14783 5 14784
subst 14775 14776 14746 14781 14785
= 14744 42
refl 14732
law 14788
subst 14787 113 3214 14419 14789
subst 14745 14772 14746 14786 14790
subst 14745 14746 159 14771 14791
subst 14745 159 18 1467 14792
mp 14733 14743 14793
mp 114 14731 14794
intro 14795
mp 132 1467 14796
intro 14797
gen 14798
mp 162 1467 14799
intro 14800
dne 14801
intro 14802
gen 14803
gen 14804
gen 14805
mp 167 14730 14806
intro 14807
* 246 112
+ 14809 1
= 14810 146
imp 14811 89
all 14812
imp 14813 89
* 588 127
+ 14815 1
= 14816 14809
imp 14817 89
all 14818
imp 14819 89
+ 7415 7286
+ 14809 14821
= 14822 146
spec 14818 14821 1467
+ 7440 64
+ 14815 14825
= 14826 7933
= 1 6590
refl 1001
law 14829
subst 14828 1001 127 1467 14830
subst 6108 127 1001 14831 6110
* 6590 5
+ 7440 14833
+ 14815 14834
* 6590 1
= 14835 14836
= 1 4961
refl 113
law 14839
subst 14838 113 17 1467 14840
subst 4126 17 113 14841 4128
= 14835 1
+ 7415 7555
+ 6631 14844
+ 64 14845
* 1001 113
* 6590 4961
= 1 14848
= 14848 1
+ 5 246
* 14851 3214
+ 17 588
* 14853 14773
= 14854 1
+ 64 7415
+ 6631 7555
+ 14856 14857
+ 7439 7440
* 127 588
+ 6650 14860
+ 14859 14861
= 14862 1
+ 7415 14857
+ 64 14864
+ 7440 14861
+ 7439 14866
= 14867 7458
+ 7440 6677
+ 6650 8815
= 14869 14870
spec 9866 6631 9867
spec 14871 7555 14872
refl 14865
law 14874
subst 14868 14864 14845 14873 14875
+ 14859 1
+ 7439 8815
= 14877 14878
spec 7575 7415 7576
spec 14879 14857 14880
subst 14863 14865 14846 14876 14881
* 5 3214
* 246 3214
+ 14883 14884
* 17 14773
* 588 14773
+ 14886 14887
= 14888 1
+ 14856 14884
+ 14859 14887
= 14891 14877
= 14887 1
+ 6963 14809
+ 7259 14815
= 14895 1
+ 6631 14809
+ 6650 14815
= 14898 6677
spec 7266 112 7267
refl 14897
law 14901
subst 14899 14809 7555 14900 14902
+ 1 14815
= 14895 14904
refl 14894
law 14906
subst 14905 6963 6631 7268 14907
subst 14896 14897 14857 14903 14908
* 588 8
+ 7259 7265
= 14910 14911
* 536 8
* 536 5
+ 14914 10010
= 14913 14915
all 14916
spec 74 246 1467
spec 14917 1 14918
spec 14912 112 14919
subst 14893 14894 14857 14909 14920
refl 14890
law 14922
subst 14892 14884 14857 14921 14923
+ 1 14887
= 14888 14925
= 14886 1
+ 59 7415
+ 69 7440
= 14929 9686
refl 14928
law 14931
subst 14930 59 64 8871 14932
spec 6818 1 6819
spec 72 112 14934
subst 14927 14928 14856 14933 14935
refl 14885
law 14937
subst 14926 14883 14856 14936 14938
subst 14889 14890 14858 14924 14939
* 14853 1
+ 70 7265
= 14941 14942
* 135 1
+ 838 59
= 14944 14945
all 14946
spec 80 5 1467
spec 14947 246 14948
spec 14943 3214 14949
subst 14855 14885 14858 14940 14950
subst 14855 14858 14846 14882 14951
* 14851 113
* 14853 4961
= 14954 14941
refl 14953
law 14956
subst 14955 113 3214 14419 14957
* 1 4961
= 14848 14959
spec 6910 5 6911
refl 14847
law 14962
subst 14960 1001 14851 14961 14963
subst 14850 14953 14852 14958 14964
subst 14850 14852 14846 14952 14965
subst 14849 14847 14846 14966 14963
+ 6631 7415
+ 64 14968
+ 7555 14969
+ 6650 7440
+ 7439 14971
+ 14860 14972
= 14973 1
+ 7555 14968
+ 64 14975
+ 14860 14971
+ 7439 14977
= 14978 7458
= 14977 1
+ 7555 7415
+ 6631 14981
+ 14860 7440
+ 6650 14983
= 14984 6677
+ 14860 1
+ 1 14860
= 14986 14987
spec 15 7555 1467
spec 14988 7415 14989
refl 14982
law 14991
subst 14985 14981 14844 14990 14992
+ 14860 6677
+ 6650 14986
= 14994 14995
* 246 536
+ 14997 8
+ 14997 1
+ 5 14999
= 14998 15000
all 15001
spec 34 7555 1467
spec 15002 6631 15003
spec 14996 7415 15004
subst 14980 14982 14845 14993 15005
refl 14976
law 15007
subst 14979 14975 14845 15006 15008
+ 14860 7458
+ 7439 14986
= 15010 15011
spec 15002 64 15003
spec 15012 14968 15013
subst 14974 14976 14846 15009 15014
* 1001 1
+ 7415 15016
+ 7555 15017
+ 14860 14834
= 15019 14986
= 14834 1
+ 64 6631
+ 7415 15022
+ 7439 6650
+ 7440 15024
= 15025 1
+ 7415 6631
+ 64 15027
+ 7440 6650
+ 7439 15029
= 15030 7458
spec 9687 6631 9688
refl 15028
law 15033
subst 15031 15027 14968 15032 15034
+ 7440 7458
= 15036 14878
spec 9866 64 9867
spec 15037 6631 15038
subst 15026 15028 14969 15035 15039
= 14834 8815
= 14833 1
* 14851 1
* 14853 5
= 15044 1
+ 59 6963
+ 69 7259
= 15047 1
+ 64 6963
+ 7439 7259
= 15050 7458
refl 15049
law 15052
subst 15051 6963 6631 7268 15053
= 15047 7272
refl 15046
law 15056
subst 15055 59 64 8871 15057
subst 15048 15049 15022 15054 15058
spec 14943 1 14949
subst 15045 15046 15022 15059 15060
= 14833 64
refl 15016
law 15063
subst 15062 1001 14851 14961 15064
subst 15042 15043 15022 15061 15065
refl 15017
law 15067
subst 15041 15016 15022 15066 15068
subst 15021 15023 14969 15040 15069
refl 15018
law 15071
subst 15020 15017 14969 15070 15072
+ 1 14834
= 14835 15074
+ 14809 15017
refl 15076
law 15077
subst 15075 14809 7555 14900 15078
subst 14843 15018 14970 15073 15079
subst 14843 14970 14846 15015 15080
subst 14843 14846 14847 14967 15081
subst 14837 113 17 14842 15082
subst 14827 1001 127 14832 15083
mp 14823 14824 15084
intro 15085
mp 14820 1467 15086
intro 15087
gen 15088
mp 116 1467 15089
intro 15090
dne 15091
mp 14814 1467 15092
intro 15093
gen 15094
mp 131 1467 15095
intro 15096
dne 15097
intro 15098
intro 15099
gen 15100
gen 15101
gen 15102
gen 15103
mp 158 14808 15104
intro 15105
+ 246 112
+ 15107 1
= 15108 133
imp 15109 89
all 15110
imp 15111 89
+ 588 127
+ 15113 1
= 15114 15107
imp 15115 89
all 15116
imp 15117 89
+ 15107 8
= 15119 133
spec 15116 8 1467
+ 15113 18
= 15122 3214
+ 6590 1
= 15122 15124
= 15122 1
+ 5 2548
+ 1 15127
+ 1001 113
+ 6590 4961
= 1 15130
= 15130 1
+ 14851 3214
+ 14853 14773
= 15134 1
+ 1 2548
+ 5 15136
spec 32 2548 7048
+ 246 3214
+ 5 15139
+ 588 14773
+ 17 15141
= 15142 25
= 15141 1
+ 1 15107
+ 5 15113
= 15146 8
spec 6910 112 6911
refl 15145
law 15149
subst 15147 15107 2548 15148 15150
+ 536 8
+ 5 4906
= 15152 15153
all 15154
spec 34 246 1467
spec 15155 1 15156
spec 2132 112 15157
subst 15144 15145 15136 15151 15158
refl 15140
law 15160
subst 15143 15139 15136 15159 15161
+ 14853 1
+ 17 2130
= 15163 15164
spec 6707 246 6708
spec 15165 3214 15166
subst 15135 15140 15137 15162 15167
subst 15135 15137 15128 15138 15168
+ 14851 113
+ 14853 4961
= 15171 15163
refl 15170
law 15173
subst 15172 113 3214 14419 15174
+ 1 4961
= 15130 15176
refl 15129
law 15178
subst 15177 1001 14851 14961 15179
subst 15132 15170 15133 15175 15180
subst 15132 15133 15128 15169 15181
subst 15131 15129 15128 15182 15179
+ 2548 13
+ 127 588
+ 15185 4130
= 15186 1
+ 1 14851
+ 112 15188
+ 5 14853
+ 127 15190
= 15191 1
+ 112 14851
+ 1 15193
+ 127 14853
+ 5 15195
= 15196 8
+ 127 25
= 15198 14759
spec 7191 5 7192
spec 15199 246 15200
refl 15194
law 15202
subst 15197 15193 15127 15201 15203
spec 7201 14851 7202
subst 15192 15194 15128 15204 15205
+ 246 13
+ 112 15207
+ 588 4130
+ 127 15209
= 15210 128
= 15209 1
+ 1 1001
+ 5 6590
= 15214 8
refl 15213
law 15216
subst 15215 1001 14851 14961 15217
spec 2132 5 15157
subst 15212 15213 15188 15218 15219
refl 15208
law 15221
subst 15211 15207 15188 15220 15222
+ 15185 1
+ 127 2130
= 15224 15225
+ 1001 1
= 15227 7188
all 15228
spec 23 112 1467
spec 15229 246 15230
spec 15226 13 15231
subst 15187 15208 15189 15223 15232
subst 15187 15189 15128 15206 15233
+ 2548 8
+ 15185 18
= 15236 15224
refl 15235
law 15238
subst 15237 8 13 6990 15239
+ 1 18
= 15122 15241
refl 15119
law 15243
subst 15242 15107 2548 15148 15244
subst 15126 15235 15184 15240 15245
subst 15126 15184 15128 15234 15246
subst 15126 15128 15129 15183 15247
subst 15125 113 17 14842 15248
subst 15123 1001 127 14832 15249
mp 15120 15121 15250
intro 15251
mp 15118 1467 15252
intro 15253
gen 15254
mp 116 1467 15255
intro 15256
dne 15257
mp 15112 1467 15258
intro 15259
gen 15260
mp 131 1467 15261
intro 15262
dne 15263
intro 15264
intro 15265
gen 15266
gen 15267
gen 15268
gen 15269
mp 145 15106 15270
intro 15271
= 7199 17
spec 11249 8 1467
+ 246 18
= 15275 1
= 15275 13
= 1 4829
subst 15278 4961 112 1467 4968
subst 8614 112 4961 15279 12046
+ 1 14773
+ 4829 5
= 1 15282
= 15282 1
+ 5154 5
= 15285 1
+ 5 6754
spec 32 127 7048
+ 17 1001
= 15289 25
spec 2015 1 2016
refl 7200
law 15292
subst 15290 128 6754 15291 15293
+ 5154 1
+ 17 2013
= 15295 15296
spec 6707 127 6708
spec 15297 1 15298
subst 15286 7200 15287 15294 15299
subst 15286 15287 15281 15288 15300
= 15282 13
spec 2015 5 2016
refl 7507
law 15304
subst 15302 4961 14773 15303 15305
subst 15284 14782 15281 15301 15306
subst 15283 7507 15281 15307 15305
+ 127 13
+ 246 4130
= 15310 1
+ 5 4829
= 15312 8
refl 15176
law 15314
subst 15313 4961 14773 15303 15315
spec 2133 1 2134
spec 7190 5 15317
subst 15311 15176 15281 15316 15318
= 15275 2013
refl 7199
law 15321
subst 15320 8 13 6990 15322
subst 15276 15309 15281 15319 15323
subst 15276 15281 7507 15308 15324
subst 15277 4961 112 15280 15325
subst 15276 113 17 14842 15326
mp 15273 15274 15327
intro 15328
mp 11251 1467 15329
intro 15330
gen 15331
mp 116 1467 15332
intro 15333
dne 15334
mp 6254 1467 15335
intro 15336
gen 15337
mp 116 1467 15338
intro 15339
dne 15340
intro 15341
intro 15342
gen 15343
gen 15344
gen 15345
mp 126 15272 15346
intro 15347
= 9396 1
spec 106 0 1467
= 9398 1
subst 15351 5 1 1467 9402
mp 15349 15350 15352
intro 15353
intro 15354
gen 15355
gen 15356
mp 111 15348 15357
intro 15358
= 9423 193
spec 100 51 1467
= 1 6
subst 15362 193 362 9442 14574
subst 9427 362 193 15363 9425
mp 15360 15361 15364
intro 15365
gen 15366
mp 103 15359 15367
intro 15368
spec 95 1 1467
spec 3 1 1467
mp 3 15370 15371
intro 15372
gen 15373
mp 98 15369 15374
intro 15375
= 9428 1
spec 90 0 1467
mp 15377 15378 9432
intro 15379
gen 15380
mp 93 15376 15381
intro 15382
* 69 193
* 5 193
* 17 15385
= 15384 15386
imp 84 15387
all 15388
* 59 0
* 1 0
* 5 15391
= 15390 15392
ind 84
* 69 0
= 15395 1
* 5 0
* 17 0
= 15398 70
= 1 15397
mul0 1
law 15401
refl 15391
law 15403
subst 15400 15391 0 15402 15404
refl 15397
law 15406
subst 15399 0 15391 15405 15407
= 1 15398
mul0 5
law 15410
subst 15409 15397 0 15411 15407
subst 10957 15397 15392 15408 15412
mul0 59
law 15414
subst 15396 0 15392 15413 15415
mp 15393 15394 15416
* 894 6
= 15418 1
+ 82 69
* 894 5
+ 15421 894
= 15422 1
+ 83 69
+ 10117 894
= 15425 1
+ 59 5
* 17 15427
+ 69 17
* 112 15429
= 15430 838
* 17 6
= 1 15432
mulS 5 1
law 15434
refl 15385
law 15436
subst 15433 15385 15427 15435 15437
refl 15428
law 15439
subst 15431 15427 15385 15438 15440
= 1 15430
+ 69 1
* 112 15443
+ 10117 838
= 15444 15445
spec 7643 59 7644
spec 15446 5 15447
subst 15442 15428 15424 15448 15440
subst 15426 15428 15386 15441 15449
= 15422 9176
refl 15420
law 15452
subst 15451 82 83 1467 15453
subst 15423 15424 15386 15450 15454
mulS 69 1
law 15456
subst 15419 15420 15386 15455 15457
intro 15458
gen 15459
mp 15389 15417 15460
gen 15461
gen 15462
mp 87 15383 15463
intro 15464
* 216 5
= 15466 1
* 1 18
* 5 216
= 15469 1
+ 8783 64
+ 7415 7439
= 15472 1
+ 70 64
+ 148 7439
+ 148 1
= 15475 15476
spec 66 1 1467
spec 65 5 15478
refl 15474
law 15480
subst 15477 64 59 15479 15481
+ 1 7439
= 15472 15483
spec 65 17 15478
refl 15471
law 15486
subst 15484 8783 70 15485 15487
subst 15473 15474 77 15482 15488
* 5 113
+ 7415 59
= 15490 15491
spec 73 17 6855
spec 15492 5 15493
subst 15470 15471 77 15489 15494
* 216 1
* 1 216
= 15496 15497
spec 66 18 1467
spec 15498 1 15499
subst 15467 15468 77 15495 15500
gen 15501
gen 15502
gen 15503
mp 81 15465 15504
intro 15505
* 17 14598
* 17 193
+ 69 15508
= 15507 15509
imp 72 15510
all 15511
* 5 9428
+ 59 15397
= 15513 15514
ind 72
* 17 9396
= 15517 1
= 69 1
+ 59 0
+ 69 0
= 15521 15443
refl 15520
law 15523
subst 15522 0 15397 15412 15524
= 1 15521
add0 59
law 15527
subst 15526 15520 59 15528 15524
subst 15519 15520 15514 15525 15529
= 15517 70
refl 15513
law 15532
subst 15531 9428 1 9432 15533
subst 15518 59 15514 15530 15534
mp 15515 15516 15535
* 112 14612
= 15537 1
* 17 9
* 112 416
= 15540 1
+ 68 17
* 112 18
+ 15543 112
= 15544 1
+ 71 17
+ 894 148
+ 15547 112
= 15548 1
+ 70 17
+ 69 15550
+ 148 112
+ 894 15552
+ 894 1
= 15553 15554
* 112 6
= 1 15556
mulS 17 1
law 15558
refl 15508
law 15560
subst 15557 15508 15550 15559 15561
refl 15551
law 15563
subst 15555 15550 15508 15562 15564
+ 15547 1
+ 894 15476
= 15566 15567
+ 7410 5
+ 15569 1
+ 7410 8
= 15570 15571
all 15572
spec 23 69 1467
spec 15573 70 15574
spec 15568 17 15575
subst 15549 15551 15509 15565 15576
= 15544 3214
refl 15542
law 15579
subst 15578 68 71 1467 15580
subst 15545 15546 15509 15577 15581
mulS 17 8
law 15583
subst 15541 15542 15509 15582 15584
= 15537 838
addS 5 1
law 15587
refl 15507
law 15589
subst 15586 14598 9 15588 15590
subst 15538 15539 15509 15585 15591
intro 15592
gen 15593
mp 15512 15536 15594
gen 15595
gen 15596
mp 75 15506 15597
intro 15598
= 15385 13101
imp 65 15600
all 15601
= 15391 48
ind 65
= 15397 1
* 0 5
= 1 15606
spec 49 1 1467
refl 48
law 15609
subst 15607 48 0 15608 15610
subst 15605 0 48 15611 15402
mp 15603 15604 15612
= 15432 1
= 15429 1
+ 64 5
* 6 17
= 1 15617
spec 62 1 1467
spec 61 5 15619
refl 13101
law 15621
subst 15618 13101 15616 15620 15622
= 15429 42
refl 15427
law 15625
subst 15624 59 64 1467 15626
subst 15615 15616 13101 15623 15627
subst 15614 15427 13101 15628 15435
intro 15629
gen 15630
mp 15602 15613 15631
gen 15632
mp 67 15599 15633
intro 15634
* 6 193
+ 15385 193
= 15636 15637
imp 61 15638
all 15639
+ 15391 0
= 13241 15641
ind 61
= 13245 1
+ 15397 0
= 1 15645
add0 15391
law 15647
refl 15641
law 15649
subst 15646 15641 15391 15648 15650
subst 10957 15391 15641 15651 15405
subst 15644 0 15641 15652 13249
mp 15642 15643 15653
* 168 6
= 15655 1
+ 9651 168
= 15657 1
+ 60 6
+ 69 5
+ 15660 168
= 15661 1
+ 60 5
s 15663
+ 15660 17
s 15665
= 15666 1
+ 15427 1
s 15668
+ 15429 5
s 15670
= 15671 1
+ 15427 193
+ 15429 6
= 15674 14600
refl 15673
law 15676
subst 15675 15427 15385 15438 15677
= 1 15674
addS 15427 1
law 15680
subst 15679 15673 15669 15681 15677
subst 15672 15673 15637 15678 15682
= 15666 193
+ 15660 1
+ 15443 5
= 15685 15686
+ 984 1
+ 15554 5
= 15688 15689
all 15690
spec 29 59 1467
spec 15691 1 15692
spec 15687 5 15693
refl 15664
law 15695
subst 15684 15663 15668 15694 15696
subst 15667 15669 15637 15683 15697
addS 60 5
law 15699
subst 15662 15664 15637 15698 15700
= 15657 14604
subst 15702 58 60 1467 13370
subst 15658 15659 15637 15701 15703
mulS 6 1
law 15705
subst 15656 13368 15637 15704 15706
intro 15707
gen 15708
mp 15640 15654 15709
gen 15710
mp 63 15635 15711
intro 15712
* 51 193
= 15714 193
imp 56 15715
all 15716
* 51 0
= 15718 0
ind 56
mul0 51
law 15721
mp 15719 15720 15722
* 51 6
= 15724 1
+ 55 51
+ 363 51
= 15727 1
+ 55 0
s 15729
+ 363 0
s 15731
= 15732 1
s 55
= 364 193
refl 15734
law 15736
subst 15735 55 1 1467 15737
= 15732 193
add0 55
law 15740
refl 15730
law 15742
subst 15739 15729 55 15741 15743
subst 15733 15734 193 15738 15744
addS 55 0
law 15746
subst 15728 15730 193 15745 15747
mulS 51 1
law 15749
subst 15725 15726 193 15748 15750
intro 15751
gen 15752
mp 15717 15723 15753
mp 57 15713 15754
intro 15755
= 6801 1
+ 15391 1
+ 15397 5
= 15759 1
= 15759 13
refl 15758
law 15762
subst 15761 15391 0 15402 15763
subst 15760 2 1 15371 15764
mulS 1 0
law 15766
subst 15757 15758 1 15765 15767
gen 15768
mp 54 15756 15769
intro 15770
* 0 193
= 15772 0
imp 49 15773
all 15774
* 0 0
= 15776 0
ind 49
mul0 0
law 15779
mp 15777 15778 15780
* 0 6
= 15782 1
+ 48 0
+ 15606 0
= 15785 1
add0 48
law 15787
subst 15786 48 0 1467 15788
mulS 0 1
law 15790
subst 15783 15784 0 15789 15791
intro 15792
gen 15793
mp 15775 15781 15794
mp 50 15771 15795
intro 15796
= 113 25
imp 15798 11644
= 128 8
= 127 5
imp 15800 15801
all 15802
spec 40 17 1467
spec 15803 5 15804
spec 15799 1 15805
= 135 1
= 1433 1
spec 14 5 9424
subst 15808 13 8 15809 1467
subst 15807 42 8 15810 14693
mp 36 15806 15811
intro 15812
gen 15813
gen 15814
gen 15815
mp 47 15797 15816
intro 15817
+ 17 193
= 15819 14598
imp 15820 37
imp 38 15821
all 15822
= 9396 9428
imp 15824 104
ind 38
subst 15351 9428 1 9432 1467
subst 5802 9396 1 15827 14617
intro 15828
mp 15825 15826 15829
= 14655 9
inj 25 8
law 15832
+ 112 6
= 15834 1
subst 15835 14598 9 15588 1467
= 1 15834
addS 17 1
law 15838
refl 15819
law 15840
subst 15837 15819 14655 15839 15841
subst 14657 15819 9 15836 15842
mp 15831 15833 15843
mp 36 1467 15844
intro 15845
intro 15846
gen 15847
mp 15823 15830 15848
gen 15849
gen 15850
mp 41 15818 15851
intro 15852
+ 112 18
= 15854 1
+ 216 5
= 15856 1
+ 4130 1
+ 17 112
+ 15859 1
= 15860 7485
spec 6707 17 6708
spec 15861 1 15862
= 15856 13
refl 19
law 15865
subst 15864 18 4130 14354 15866
subst 15857 15858 31 15863 15867
= 1 15856
= 223 7484
spec 7509 5 7510
spec 15870 1 15871
subst 15869 19 20 15872 15866
subst 15855 19 31 15868 15873
gen 15874
gen 15875
gen 15876
mp 35 15853 15877
intro 15878
+ 17 13
+ 135 17
= 1 15881
spec 7509 1 7510
spec 6706 5 15883
refl 26
law 15885
subst 15882 26 15880 15884 15886
= 15854 113
refl 20
law 15889
subst 15888 8 13 6990 15890
subst 15855 15880 26 15887 15891
subst 15857 20 26 15892 15872
gen 15893
gen 15894
gen 15895
mp 30 15879 15896
intro 15897
+ 18 193
+ 17 14598
= 15899 15900
imp 21 15901
all 15902
+ 8 0
+ 5 9428
= 15904 15905
ind 21
+ 18 0
= 15908 1
= 18 25
= 1 9396
refl 9428
law 15912
subst 15911 9428 1 9432 15913
subst 15910 1 9428 15914 12117
add0 8
law 15916
subst 15909 8 15905 15915 15917
mp 15906 15907 15918
+ 216 6
= 15920 1
s 19
s 15856
= 15923 1
s 20
s 15854
= 15926 1
+ 17 9
+ 112 416
= 15929 113
= 1 14612
subst 15931 14598 9 15588 14628
refl 15928
law 15933
subst 15930 9 14598 15932 15934
= 1 15929
addS 17 8
law 15937
subst 15936 15928 15925 15938 15934
subst 15927 15928 15900 15935 15939
= 15923 193
refl 15922
law 15942
subst 15941 19 20 1467 15943
subst 15924 15925 15900 15940 15944
addS 18 1
law 15946
subst 15921 15922 15900 15945 15947
intro 15948
gen 15949
mp 15903 15919 15950
gen 15951
gen 15952
mp 24 15898 15953
intro 15954
= 14598 9366
imp 14 15956
all 15957
= 9428 2
ind 14
+ 0 5
= 1 15961
refl 2
law 15963
subst 15962 2 1 15371 15964
subst 15349 1 2 15965 9432
mp 15959 15960 15966
= 416 1
s 13
= 1 9369
spec 11 1 1467
spec 10 5 15971
subst 15970 9366 15969 15972 9444
= 416 193
refl 9
law 15975
subst 15974 8 13 1467 15976
subst 15968 15969 9366 15973 15977
subst 14613 9 9366 15978 15588
intro 15979
gen 15980
mp 15958 15967 15981
gen 15982
mp 16 15955 15983
intro 15984
+ 6 193
s 14598
= 15986 15987
imp 10 15988
all 15989
+ 193 0
= 15991 9429
ind 10
+ 6 0
= 15994 1
subst 14549 1 9428 15914 14574
add0 193
law 15997
subst 15995 193 9429 15996 15998
mp 15992 15993 15999
+ 168 6
= 16001 1
s 7
s 9372
= 16004 1
s 9
s 416
= 16007 193
refl 16006
law 16009
subst 16008 9 14598 15932 16010
= 16004 193
refl 16003
law 16013
subst 16012 7 9 1467 16014
subst 16005 16006 15987 16011 16015
addS 6 1
law 16017
subst 16002 16003 15987 16016 16018
intro 16019
gen 16020
mp 15990 16000 16021
gen 16022
mp 12 15985 16023
intro 16024
+ 0 193
= 16026 193
imp 3 16027
all 16028
+ 0 0
= 16030 0
ind 3
add0 0
law 16033
mp 16031 16032 16034
+ 0 6
= 16036 1
s 2
s 15961
= 16039 193
refl 16038
law 16041
subst 16040 2 1 1467 16042
addS 0 1
law 16044
subst 16037 16038 193 16043 16045
intro 16046
gen 16047
mp 16029 16035 16048
mp 4 16025 16049"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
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
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 3 result8
    (link Peanis.Theory.pa target part8.rest 3 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = (n0 + (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n6))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n2 + n5) = n1) → False)) → False) → ((n2 + n3) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ (Nat.succ n7)) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))) → False)) → False) → False)) → False))))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = (n0 + (Nat.succ (Nat.succ 0))))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + (Nat.succ (Nat.succ 0)))) * n6))) + n1))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = (n0 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n6))) + n2))))))))) → ((((∃ n5 : Nat, ((n2 + n5) = n1)) → ((n2 + n3) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n2)) → (n3 = 0))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ (Nat.succ n7)) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n7))) * n6))) + (n8 + n9))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n4))))))))) → (n3 = n4)))))))))) :=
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
