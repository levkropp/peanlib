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
v n8
= 42 43
imp 44 8
all 45
imp 46 8
s 12
+ 48 2
v n4
* 40 50
s 51
= 49 52
imp 53 8
all 54
imp 55 8
v n5
* 2 52
+ 58 12
= 57 59
imp 60 8
all 61
imp 62 8
imp 63 8
imp 56 64
imp 65 8
s 4
+ 67 2
* 41 50
s 69
= 68 70
imp 71 8
all 72
imp 73 8
* 2 70
+ 75 4
= 57 76
imp 77 8
all 78
imp 79 8
imp 80 8
imp 74 81
imp 82 8
+ 12 4
s 84
+ 85 2
s 41
* 87 50
s 88
= 86 89
imp 90 8
all 91
imp 92 8
* 2 89
+ 94 84
= 57 95
imp 96 8
all 97
imp 98 8
imp 99 8
imp 93 100
imp 101 8
imp 83 102
imp 66 103
imp 47 104
all 105
all 106
all 107
s 50
+ 109 2
s 57
* 111 4
s 112
= 110 113
imp 114 8
all 115
imp 116 8
* 2 113
+ 118 50
= 12 119
imp 120 8
all 121
imp 122 8
imp 123 8
imp 117 124
imp 125 8
imp 126 8
imp 108 127
imp 128 8
imp 129 8
imp 38 130
imp 131 8
imp 132 8
imp 21 133
imp 134 8
imp 135 8
all 136
imp 137 8
imp 138 8
all 139
imp 140 8
+ 43 1
= 42 142
imp 143 8
all 144
imp 145 8
imp 146 104
all 147
all 148
all 149
+ 40 2
+ 57 1
s 152
* 153 4
s 154
= 151 155
imp 156 8
all 157
imp 158 8
* 2 155
+ 160 39
= 12 161
imp 162 8
all 163
imp 164 8
imp 165 8
imp 159 166
imp 167 8
imp 168 8
imp 150 169
imp 170 8
imp 171 8
imp 38 172
imp 173 8
imp 174 8
imp 21 175
imp 176 8
imp 177 8
all 178
imp 179 8
imp 180 8
all 181
imp 182 8
* 4 2
= 184 39
imp 185 8
all 186
imp 187 8
= 184 12
imp 189 8
all 190
imp 191 8
= 2 1
imp 192 193
imp 188 194
all 195
imp 183 196
imp 141 197
all 198
all 199
all 200"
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
= 55 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 59 0
imp 94 89
all 95
imp 96 89
all 97
= 8 5
imp 99 89
all 100
imp 101 89
all 102
= 2 5
imp 104 89
all 105
imp 106 89
all 107
= 8 6
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 7 17
imp 226 89
all 227
imp 228 89
imp 210 229
all 230
all 231
s 137
+ 233 1
v n5
s 235
= 234 236
imp 237 89
all 238
imp 239 89
* 233 5
+ 241 122
= 242 235
* 233 1
+ 244 17
= 245 235
imp 246 214
imp 243 247
imp 240 248
all 249
all 250
all 251
all 252
all 253
all 254
s 122
= 179 256
imp 257 89
all 258
imp 259 89
* 256 1
+ 261 17
= 262 137
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
= 7 256
imp 270 89
all 271
imp 272 89
+ 261 5
= 274 137
imp 275 89
all 276
imp 277 89
imp 278 89
imp 273 279
imp 280 89
imp 281 114
imp 269 282
all 283
all 284
all 285
all 286
* 178 122
s 288
= 7 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 5
= 137 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
* 289 1
+ 303 5
= 304 137
imp 305 89
all 306
imp 307 89
imp 308 89
imp 293 309
imp 310 89
imp 302 311
all 312
all 313
all 314
all 315
* 256 137
s 317
= 179 318
imp 319 89
all 320
imp 321 89
* 1 318
+ 323 17
= 235 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
= 7 318
imp 332 89
all 333
imp 334 89
+ 323 5
= 235 336
imp 337 89
all 338
imp 339 89
imp 340 89
imp 335 341
imp 342 89
imp 343 114
imp 331 344
all 345
all 346
all 347
all 348
all 349
+ 51 1
* 51 5
s 352
= 351 353
imp 354 89
all 355
imp 356 89
* 1 353
+ 358 0
= 17 359
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
s 51
+ 367 1
* 367 5
s 369
= 368 370
imp 371 89
all 372
imp 373 89
* 1 370
+ 375 51
= 17 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
s 256
+ 384 1
= 385 51
imp 386 89
all 387
imp 388 89
* 384 137
s 390
= 7 391
imp 392 89
all 393
imp 394 89
* 1 391
+ 396 5
= 235 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 395 402
imp 403 89
s 18
+ 405 1
s 384
* 407 137
s 408
= 406 409
imp 410 89
all 411
imp 412 89
* 1 409
+ 414 18
= 235 415
imp 416 89
all 417
imp 418 89
imp 419 89
imp 413 420
imp 421 89
imp 404 422
imp 331 423
imp 389 424
all 425
all 426
all 427
+ 256 1
= 429 370
imp 430 89
all 431
imp 432 89
+ 375 122
= 17 434
imp 435 89
all 436
imp 437 89
imp 438 89
imp 433 439
imp 440 89
imp 441 89
imp 428 442
imp 443 89
imp 444 89
imp 383 445
imp 446 89
imp 447 89
imp 366 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 453 89
all 454
imp 455 89
= 1 51
imp 456 457
all 458
= 351 5
imp 460 89
all 461
imp 462 89
= 25 69
imp 464 89
all 465
imp 466 89
imp 463 467
all 468
all 469
= 70 5
imp 471 89
all 472
imp 473 89
imp 202 118
imp 474 475
all 476
all 477
= 48 5
imp 479 89
all 480
imp 481 89
imp 482 201
all 483
= 59 17
imp 485 89
all 486
imp 487 89
imp 488 114
imp 474 489
all 490
all 491
= 59 51
imp 493 89
all 494
imp 495 89
imp 496 457
all 497
= 385 0
imp 499 89
all 500
imp 501 89
imp 502 424
all 503
all 504
all 505
imp 366 89
imp 506 507
imp 508 89
imp 509 89
imp 383 510
imp 511 89
imp 512 89
imp 366 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
= 351 6
imp 522 89
all 523
imp 524 89
all 525
imp 383 89
imp 428 527
imp 528 89
imp 529 89
imp 383 530
imp 531 89
imp 532 89
imp 366 533
imp 534 89
imp 535 89
all 536
imp 537 89
imp 538 89
all 539
imp 540 89
= 274 17
imp 542 89
all 543
imp 544 89
imp 545 89
imp 273 546
imp 547 89
imp 548 89
all 549
imp 550 89
all 551
all 552
imp 311 302
all 554
all 555
all 556
all 557
imp 302 89
all 559
imp 560 89
all 561
all 562
all 563
= 351 17
imp 565 89
all 566
imp 567 89
= 351 69
imp 569 89
all 570
imp 571 89
imp 463 572
imp 568 573
all 574
all 575
* 122 1
= 577 17
imp 578 89
all 579
imp 580 89
= 577 69
imp 582 89
all 583
imp 584 89
imp 581 585
all 586
all 587
all 588
imp 183 118
all 590
all 591
= 8 122
imp 593 89
all 594
imp 595 89
imp 596 488
imp 463 597
all 598
imp 131 89
imp 599 600
imp 601 89
imp 602 89
imp 463 603
imp 604 89
imp 605 89
all 606
imp 607 89
all 608
all 609
imp 463 207
all 611
* 5 5
* 5 613
s 614
= 58 615
imp 616 89
all 617
imp 618 89
imp 463 619
all 620
* 122 17
* 622 59
* 158 70
= 623 624
all 625
all 626
all 627
all 628
= 351 137
imp 630 89
all 631
imp 632 89
= 8 137
imp 634 89
all 635
imp 636 89
= 59 235
imp 638 89
all 639
imp 640 89
imp 637 641
imp 463 642
all 643
= 25 122
imp 645 89
all 646
imp 647 89
* 178 235
s 649
* 650 5
* 256 235
s 652
* 653 1
s 654
= 651 655
imp 656 89
all 657
imp 658 89
imp 659 89
all 660
imp 661 89
imp 229 662
imp 648 663
imp 644 664
imp 633 665
all 666
all 667
all 668
all 669
s 70
* 5 671
+ 672 1
* 17 673
s 674
s 69
* 676 671
= 675 677
all 678
all 679
all 680
= 59 122
imp 682 89
all 683
imp 684 89
imp 214 685
imp 463 686
all 687
= 7 122
imp 689 89
all 690
imp 691 89
* 6 137
s 693
* 694 1
* 318 17
s 696
= 695 697
imp 698 89
all 699
imp 700 89
imp 692 701
all 702
imp 703 89
all 704
imp 705 89
imp 688 706
imp 568 707
all 708
all 709
s 261
+ 622 5
* 711 712
+ 17 713
* 1 712
+ 715 17
* 716 256
+ 717 5
= 714 718
all 719
all 720
all 721
all 722
* 318 1
= 724 5
imp 725 89
all 726
imp 727 89
+ 235 5
= 729 324
imp 730 89
all 731
imp 732 89
imp 733 89
imp 322 734
imp 735 89
imp 728 736
imp 331 737
all 738
all 739
all 740
all 741
all 742
= 351 122
imp 744 89
all 745
imp 746 89
= 59 137
imp 748 89
all 749
imp 750 89
imp 596 751
imp 463 752
all 753
= 5 324
imp 755 89
all 756
imp 757 89
imp 758 89
imp 322 759
imp 760 89
= 179 235
imp 762 89
all 763
imp 764 89
v n6
* 178 766
s 767
= 7 768
imp 769 89
all 770
imp 771 89
v n7
* 1 768
+ 774 5
= 773 775
imp 776 89
all 777
imp 778 89
imp 779 89
imp 772 780
imp 781 89
= 122 775
imp 783 89
all 784
imp 785 89
imp 786 89
imp 772 787
imp 788 89
imp 782 789
imp 765 790
all 791
all 792
imp 793 89
imp 761 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 596 799
imp 754 800
imp 747 801
all 802
all 803
all 804
all 805
imp 302 637
all 807
all 808
all 809
all 810
= 138 5
imp 812 89
all 813
imp 814 89
* 178 137
s 816
= 7 817
imp 818 89
all 819
imp 820 89
* 1 817
+ 822 5
= 122 823
imp 824 89
all 825
imp 826 89
imp 827 89
imp 821 828
imp 829 89
imp 782 830
imp 765 831
all 832
all 833
imp 834 89
all 835
imp 836 89
imp 815 837
imp 599 838
imp 463 839
all 840
all 841
all 842
all 843
s 241
= 429 845
imp 846 89
all 847
imp 848 89
* 1 845
+ 850 122
= 17 851
imp 852 89
all 853
imp 854 89
imp 855 89
imp 849 856
imp 857 89
= 179 766
imp 859 89
all 860
imp 861 89
* 178 773
s 863
= 7 864
imp 865 89
all 866
imp 867 89
v n8
* 1 864
+ 870 5
= 869 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 868 876
imp 877 89
imp 878 302
imp 862 879
all 880
all 881
imp 882 89
imp 858 883
imp 884 89
imp 885 89
all 886
imp 887 89
imp 888 89
all 889
imp 890 89
all 891
all 892
all 893
all 894
* 178 869
s 896
= 7 897
imp 898 89
all 899
imp 900 89
v n9
* 1 897
+ 903 5
= 902 904
imp 905 89
all 906
imp 907 89
imp 908 89
imp 901 909
imp 910 89
imp 911 782
imp 765 912
all 913
all 914
= 179 122
imp 916 89
all 917
imp 918 89
= 235 823
imp 920 89
all 921
imp 922 89
imp 923 89
imp 821 924
imp 925 89
imp 926 782
imp 919 927
imp 915 928
all 929
all 930
all 931
all 932
all 933
all 934
all 935
s 773
= 385 937
imp 938 89
all 939
imp 940 89
imp 941 424
all 942
all 943
all 944
s 233
* 946 5
s 947
= 429 948
imp 949 89
all 950
imp 951 89
* 1 948
+ 953 122
= 17 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 952 959
imp 960 89
imp 961 89
imp 945 962
imp 963 89
imp 964 89
imp 383 965
imp 966 89
imp 967 89
imp 366 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 973 89
all 974
imp 975 89
= 385 869
imp 977 89
all 978
imp 979 89
imp 980 424
all 981
all 982
all 983
* 236 5
s 985
= 429 986
imp 987 89
all 988
imp 989 89
* 1 986
+ 991 122
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 990 997
imp 998 89
imp 999 89
imp 984 1000
imp 1001 89
imp 1002 89
imp 383 1003
imp 1004 89
imp 1005 89
imp 366 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
s 869
s 1015
= 385 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 424
all 1021
all 1022
all 1023
+ 122 137
s 1025
+ 1026 1
s 236
s 1028
* 1029 5
s 1030
= 1027 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 1025
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 89
imp 1024 1045
imp 1046 89
imp 1047 89
imp 383 1048
imp 1049 89
imp 1050 89
imp 366 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
imp 1014 1060
imp 1061 89
imp 1062 89
all 1063
imp 1064 89
imp 976 1065
all 1066
all 1067
imp 976 89
all 1069
imp 1070 89
all 1071
= 385 773
imp 1073 89
all 1074
imp 1075 89
imp 1076 424
all 1077
all 1078
all 1079
imp 858 89
imp 1080 1081
imp 1082 89
imp 1083 89
imp 383 1084
imp 1085 89
imp 1086 89
imp 366 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
all 1096
imp 1097 89
all 1098
imp 488 457
imp 685 1100
all 1101
imp 685 457
imp 488 1103
all 1104
imp 1102 1105
all 1106
all 1107
= 8 0
imp 1109 89
all 1110
imp 1111 89
imp 1112 201
all 1113
= 577 18
imp 1115 89
all 1116
imp 1117 89
= 577 5
imp 1119 89
all 1120
imp 1121 89
imp 1118 1122
imp 581 1123
all 1124
all 1125
all 1126
imp 1118 581
imp 1122 1128
all 1129
all 1130
all 1131
+ 17 158
+ 0 577
= 1133 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 474
all 1142
all 1143
* 235 5
+ 137 1145
* 235 1
+ 122 1147
= 1146 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
+ 122 1145
+ 17 1147
= 1156 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
= 1146 1157
imp 1165 89
all 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1164 1171
imp 1155 1172
all 1173
all 1174
all 1175
all 1176
* 137 5
+ 122 1178
* 137 1
+ 17 1180
= 1179 1181
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
all 1186
imp 1187 89
+ 17 1178
+ 122 1180
= 1189 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1188 1197
all 1198
all 1199
all 1200
= 1180 122
imp 1202 89
all 1203
imp 1204 89
imp 1188 1164
imp 1205 1206
all 1207
all 1208
all 1209
all 1210
imp 474 1141
all 1212
all 1213
imp 751 457
imp 685 1215
all 1216
imp 488 1215
all 1218
imp 1217 1219
imp 1188 1220
all 1221
all 1222
all 1223
= 429 353
imp 1225 89
all 1226
imp 1227 89
+ 358 122
= 17 1229
imp 1230 89
all 1231
imp 1232 89
imp 1233 89
imp 1228 1234
imp 1235 89
imp 1236 89
imp 506 1237
imp 1238 89
imp 1239 89
imp 383 1240
imp 1241 89
imp 1242 89
imp 366 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 1251 201
all 1252
s 937
= 385 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 424
all 1259
all 1260
all 1261
s 946
* 1263 5
s 1264
= 429 1265
imp 1266 89
all 1267
imp 1268 89
* 1 1265
+ 1270 122
= 17 1271
imp 1272 89
all 1273
imp 1274 89
imp 1275 89
imp 1269 1276
imp 1277 89
imp 1278 89
imp 1262 1279
imp 1280 89
imp 1281 89
imp 383 1282
imp 1283 89
imp 1284 89
imp 366 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
= 385 902
imp 1294 89
all 1295
imp 1296 89
imp 1297 424
all 1298
all 1299
all 1300
s 766
* 1302 5
s 1303
= 234 1304
imp 1305 89
all 1306
imp 1307 89
* 1 1304
+ 1309 137
= 17 1310
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
imp 1308 1315
imp 1316 89
imp 1317 89
imp 1301 1318
imp 1319 89
imp 1320 89
imp 383 1321
imp 1322 89
imp 1323 89
imp 366 1324
imp 1325 89
imp 1326 89
all 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
s 902
= 385 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 424
all 1338
all 1339
all 1340
s 1302
* 1342 5
s 1343
= 429 1344
imp 1345 89
all 1346
imp 1347 89
* 1 1344
+ 1349 122
= 17 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1348 1355
imp 1356 89
imp 1357 89
imp 1341 1358
imp 1359 89
imp 1360 89
imp 383 1361
imp 1362 89
imp 1363 89
imp 366 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
= 17 8
imp 1373 89
imp 1372 1374
imp 1375 89
imp 1376 89
imp 1332 1377
imp 1378 89
imp 1379 89
all 1380
imp 1381 89
imp 1382 89
all 1383
imp 1384 89
imp 1293 1385
all 1386
all 1387
= 234 986
imp 1389 89
all 1390
imp 1391 89
+ 991 137
= 17 1393
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
imp 1392 1398
imp 1399 89
imp 1400 89
imp 984 1401
imp 1402 89
imp 1403 89
imp 383 1404
imp 1405 89
imp 1406 89
imp 366 1407
imp 1408 89
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1014 114
imp 1415 1416
all 1417
all 1418
= 385 1015
imp 1420 89
all 1421
imp 1422 89
imp 1423 424
all 1424
all 1425
all 1426
* 1028 5
s 1428
= 234 1429
imp 1430 89
all 1431
imp 1432 89
* 1 1429
+ 1434 137
= 17 1435
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
imp 1433 1440
imp 1441 89
imp 1442 89
imp 1427 1443
imp 1444 89
imp 1445 89
imp 383 1446
imp 1447 89
imp 1448 89
imp 366 1449
imp 1450 89
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
all 1455
imp 1456 89
= 429 1429
imp 1458 89
all 1459
imp 1460 89
+ 1434 122
= 17 1462
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
imp 1461 1467
imp 1468 89
imp 1469 89
imp 1427 1470
imp 1471 89
imp 1472 89
imp 383 1473
imp 1474 89
imp 1475 89
imp 366 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 114
imp 1457 1485
all 1486
all 1487
imp 1488 89
imp 1419 1489
imp 1490 89
all 1491
all 1419
+ 137 122
s 1494
+ 1495 1
= 1496 1031
imp 1497 89
all 1498
imp 1499 89
+ 1036 1494
= 17 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
imp 1500 1506
imp 1507 89
imp 1508 89
imp 1024 1509
imp 1510 89
imp 1511 89
imp 383 1512
imp 1513 89
imp 1514 89
imp 366 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1484 1523
imp 1415 1524
all 1525
all 1526
all 1527
+ 236 1
= 1529 1304
imp 1530 89
all 1531
imp 1532 89
+ 1309 235
= 17 1534
imp 1535 89
all 1536
imp 1537 89
imp 1538 89
imp 1533 1539
imp 1540 89
imp 1541 89
imp 1301 1542
imp 1543 89
imp 1544 89
imp 383 1545
imp 1546 89
imp 1547 89
imp 366 1548
imp 1549 89
imp 1550 89
all 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
= 234 1344
imp 1557 89
all 1558
imp 1559 89
+ 1349 137
= 17 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1560 1566
imp 1567 89
imp 1568 89
imp 1341 1569
imp 1570 89
imp 1571 89
imp 383 1572
imp 1573 89
imp 1574 89
imp 366 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
s 1333
= 385 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 424
all 1589
all 1590
all 1591
s 1342
* 1593 5
s 1594
= 429 1595
imp 1596 89
all 1597
imp 1598 89
* 1 1595
+ 1600 122
= 17 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1599 1606
imp 1607 89
imp 1608 89
imp 1592 1609
imp 1610 89
imp 1611 89
imp 383 1612
imp 1613 89
imp 1614 89
imp 366 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
= 1 18
imp 1623 1624
imp 1583 1625
imp 1556 1626
all 1627
all 1628
all 1629
all 1630
imp 1484 1102
imp 1415 1632
all 1633
all 1634
all 1635
imp 751 1100
all 1637
imp 1372 1638
imp 1556 1639
v n10
= 385 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 424
all 1646
all 1647
all 1648
* 937 5
s 1650
= 234 1651
imp 1652 89
all 1653
imp 1654 89
* 1 1651
+ 1656 137
= 17 1657
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
imp 1655 1662
imp 1663 89
imp 1664 89
imp 1649 1665
imp 1666 89
imp 1667 89
imp 383 1668
imp 1669 89
imp 1670 89
imp 366 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
s 1641
= 385 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 424
all 1685
all 1686
all 1687
* 1254 5
s 1689
= 429 1690
imp 1691 89
all 1692
imp 1693 89
* 1 1690
+ 1695 122
= 17 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1694 1701
imp 1702 89
imp 1703 89
imp 1688 1704
imp 1705 89
imp 1706 89
imp 383 1707
imp 1708 89
imp 1709 89
imp 366 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 1102
imp 1679 1719
all 1720
hyp
spec 1635 17 1722
spec 1721 5 1723
spec 1640 1 1724
mp 1415 1725 1722
= 385 766
imp 1727 89
all 1728
imp 1729 89
imp 1730 424
all 1731
all 1732
all 1733
* 256 5
s 1735
= 234 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 137
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
imp 1734 1750
imp 1751 89
imp 1752 89
imp 383 1753
imp 1754 89
imp 1755 89
imp 366 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
+ 17 51
+ 122 51
= 1766 1
+ 51 17
= 1 256
= 256 1
+ 1 122
= 123 1771
spec 15 17 1722
spec 1772 51 1773
= 1 1766
+ 17 0
s 1776
+ 122 0
s 1778
= 1779 203
add0 17
law 1781
refl 1777
law 1783
subst 1780 1776 17 1782 1784
addS 17 0
law 1786
subst 1767 1777 178 1785 1787
refl 1765
law 1789
subst 1775 1765 178 1788 1790
subst 1770 1765 1768 1774 1791
refl 178
law 1793
subst 1769 178 1768 1792 1794
subst 1767 1768 178 1795 1774
subst 1764 1765 178 1796 1722
mp 1484 1726 1797
intro 1798
intro 1799
gen 1800
gen 1801
gen 1802
intro 1803
= 429 1031
imp 1805 89
all 1806
imp 1807 89
+ 1036 122
= 17 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
imp 1808 1814
imp 1815 89
imp 1816 89
imp 1024 1817
imp 1818 89
imp 1819 89
imp 383 1820
imp 1821 89
imp 1822 89
imp 366 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 1102
imp 1457 1832
all 1833
all 1834
imp 1635 1835
all 1836
= 234 353
imp 1838 89
all 1839
imp 1840 89
+ 358 137
= 17 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 1849 89
imp 506 1850
imp 1851 89
imp 1852 89
imp 383 1853
imp 1854 89
imp 1855 89
imp 366 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 456 1102
imp 1864 1865
all 1866
all 1867
ind 1635
= 1 5
spec 458 1 1722
mp 456 1871 1722
refl 1
law 1873
subst 1870 1 51 1872 1874
spec 497 1 1722
mp 496 1876 1722
intro 1877
intro 1878
gen 1879
subst 1638 51 1 1875 1880
intro 1881
intro 1882
gen 1883
gen 1884
mp 1868 1869 1885
= 429 1304
imp 1887 89
all 1888
imp 1889 89
+ 1309 122
= 17 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
imp 1890 1896
imp 1897 89
imp 1898 89
imp 1301 1899
imp 1900 89
imp 1901 89
imp 383 1902
imp 1903 89
imp 1904 89
imp 366 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
spec 1098 17 1722
imp 751 1103
all 1917
imp 1638 1219
spec 1107 5 1722
spec 1919 17 1920
imp 641 457
imp 685 1922
all 1923
imp 488 1922
all 1925
imp 1924 1926
imp 1164 1927
* 766 5
+ 122 1929
* 766 1
+ 17 1931
= 1930 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
= 59 766
imp 1940 89
all 1941
imp 1942 89
imp 1943 457
imp 685 1944
all 1945
imp 488 1944
all 1947
imp 1946 1948
imp 1939 1949
all 1950
spec 1223 17 1722
spec 1951 1 1952
spec 1928 5 1953
* 122 51
+ 5 1955
+ 17 577
= 1956 1957
imp 1958 89
all 1959
imp 1960 89
spec 1195 51 1722
* 17 51
+ 1 1963
* 17 0
+ 5 1965
= 1964 1966
spec 1959 0 1722
= 1956 1
+ 5 122
= 1970 1
* 122 0
+ 17 1972
= 1 1973
= 1973 1
+ 5 0
add0 5
law 1977
= 1973 25
mul0 17
law 1980
refl 1966
law 1982
subst 1979 1965 0 1981 1983
subst 1975 1976 5 1978 1984
subst 1974 1966 5 1985 1983
= 1 17
= 234 1595
imp 1988 89
all 1989
imp 1990 89
+ 1600 137
= 17 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1991 1997
imp 1998 89
imp 1999 89
imp 1592 2000
imp 2001 89
imp 2002 89
imp 383 2003
imp 2004 89
imp 2005 89
imp 366 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
= 1529 1344
imp 2015 89
all 2016
imp 2017 89
+ 1349 235
= 17 2019
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
imp 2018 2024
imp 2025 89
imp 2026 89
imp 1341 2027
imp 2028 89
imp 2029 89
imp 383 2030
imp 2031 89
imp 2032 89
imp 366 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
+ 1302 1
= 2042 1690
imp 2043 89
all 2044
imp 2045 89
+ 1695 766
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2046 2052
imp 2053 89
imp 2054 89
imp 1688 2055
imp 2056 89
imp 2057 89
imp 383 2058
imp 2059 89
imp 2060 89
imp 366 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
s 1680
= 385 2070
imp 2071 89
all 2072
imp 2073 89
imp 2074 424
all 2075
all 2076
all 2077
s 1254
* 2079 5
s 2080
= 429 2081
imp 2082 89
all 2083
imp 2084 89
* 1 2081
+ 2086 122
= 17 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2085 2092
imp 2093 89
imp 2094 89
imp 2078 2095
imp 2096 89
imp 2097 89
imp 383 2098
imp 2099 89
imp 2100 89
imp 366 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
= 1 1970
imp 2109 2110
imp 2069 2111
imp 1679 2112
v n11
= 385 2114
imp 2115 89
all 2116
imp 2117 89
imp 2118 424
all 2119
all 2120
all 2121
* 1015 5
s 2123
= 1529 2124
imp 2125 89
all 2126
imp 2127 89
* 1 2124
+ 2129 235
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2128 2135
imp 2136 89
imp 2137 89
imp 2122 2138
imp 2139 89
imp 2140 89
imp 383 2141
imp 2142 89
imp 2143 89
imp 366 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
s 2114
= 385 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 424
all 2158
all 2159
all 2160
* 1016 5
s 2162
= 234 2163
imp 2164 89
all 2165
imp 2166 89
* 1 2163
+ 2168 137
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2167 2174
imp 2175 89
imp 2176 89
imp 2161 2177
imp 2178 89
imp 2179 89
imp 383 2180
imp 2181 89
imp 2182 89
imp 366 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
s 2153
= 385 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 424
all 2197
all 2198
all 2199
s 1016
* 2201 5
s 2202
= 429 2203
imp 2204 89
all 2205
imp 2206 89
* 1 2203
+ 2208 122
= 17 2209
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2207 2214
imp 2215 89
imp 2216 89
imp 2200 2217
imp 2218 89
imp 2219 89
imp 383 2220
imp 2221 89
imp 2222 89
imp 366 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2231 1624
imp 2191 2232
imp 2152 2233
all 2234
v n12
= 385 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 424
all 2241
all 2242
all 2243
* 1333 5
s 2245
= 1529 2246
imp 2247 89
all 2248
imp 2249 89
* 1 2246
+ 2251 235
= 17 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
imp 2250 2257
imp 2258 89
imp 2259 89
imp 2244 2260
imp 2261 89
imp 2262 89
imp 383 2263
imp 2264 89
imp 2265 89
imp 366 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
s 2236
= 385 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 424
all 2280
all 2281
all 2282
* 1584 5
s 2284
= 234 2285
imp 2286 89
all 2287
imp 2288 89
* 1 2285
+ 2290 137
= 17 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2289 2296
imp 2297 89
imp 2298 89
imp 2283 2299
imp 2300 89
imp 2301 89
imp 383 2302
imp 2303 89
imp 2304 89
imp 366 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
s 2275
= 385 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 424
all 2319
all 2320
all 2321
s 1584
* 2323 5
s 2324
= 429 2325
imp 2326 89
all 2327
imp 2328 89
* 1 2325
+ 2330 122
= 17 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2329 2336
imp 2337 89
imp 2338 89
imp 2322 2339
imp 2340 89
imp 2341 89
imp 383 2342
imp 2343 89
imp 2344 89
imp 366 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 1624
imp 2313 2354
imp 2274 2355
all 2356
all 2357
spec 1630 122 1722
spec 2358 1 2359
spec 2235 17 2360
spec 2113 5 2361
mp 1913 2362 1722
mp 2041 2363 1722
mp 2014 2364 1722
refl 5
law 2366
subst 1987 5 42 2365 2367
subst 1971 5 1966 1986 2368
= 1956 8
spec 53 17 1722
refl 1964
law 2372
subst 2370 1963 17 2371 2373
subst 1969 42 1966 2369 2374
mp 1967 1968 2375
intro 2376
mp 1961 1962 2377
intro 2378
mp 1197 1954 2379
= 234 2124
imp 2381 89
all 2382
imp 2383 89
+ 2129 137
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2384 2390
imp 2391 89
imp 2392 89
imp 2122 2393
imp 2394 89
imp 2395 89
imp 383 2396
imp 2397 89
imp 2398 89
imp 366 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
= 429 2163
imp 2408 89
all 2409
imp 2410 89
+ 2168 122
= 17 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2411 2417
imp 2418 89
imp 2419 89
imp 2161 2420
imp 2421 89
imp 2422 89
imp 383 2423
imp 2424 89
imp 2425 89
imp 366 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 1102
imp 2407 2435
all 2436
spec 2437 1 1722
spec 1720 17 2438
mp 1913 2439 1722
mp 2041 2440 1722
mp 1219 2380 2441
mp 1217 1921 2442
mp 1918 1722 2443
intro 2444
gen 2445
mp 1915 1916 2446
intro 2447
dne 2448
intro 2449
intro 2450
gen 2451
gen 2452
intro 2453
gen 2454
mp 1837 1886 2455
mp 1636 1804 2456
intro 2457
+ 235 137
s 2459
+ 2460 1
= 2461 1595
imp 2462 89
all 2463
imp 2464 89
+ 1600 2459
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2465 2471
imp 2472 89
imp 2473 89
imp 1592 2474
imp 2475 89
imp 2476 89
imp 383 2477
imp 2478 89
imp 2479 89
imp 366 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
= 234 2081
imp 2489 89
all 2490
imp 2491 89
+ 2086 137
= 17 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
imp 2500 89
imp 2078 2501
imp 2502 89
imp 2503 89
imp 383 2504
imp 2505 89
imp 2506 89
imp 366 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2109 114
imp 2515 2516
= 234 2203
imp 2518 89
all 2519
imp 2520 89
+ 2208 137
= 17 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 2529 89
imp 2200 2530
imp 2531 89
imp 2532 89
imp 383 2533
imp 2534 89
imp 2535 89
imp 366 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2231 114
imp 2544 2545
all 2546
spec 1419 384 1722
spec 2547 1 2548
spec 2517 18 2549
mp 1623 2550 1722
= 2042 1651
imp 2552 89
all 2553
imp 2554 89
+ 1656 766
= 17 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2555 2561
imp 2562 89
imp 2563 89
imp 1649 2564
imp 2565 89
imp 2566 89
imp 383 2567
imp 2568 89
imp 2569 89
imp 366 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
+ 766 122
s 2579
+ 2580 1
= 2581 2081
imp 2582 89
all 2583
imp 2584 89
+ 2086 2579
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 2593 89
imp 2078 2594
imp 2595 89
imp 2596 89
imp 383 2597
imp 2598 89
imp 2599 89
imp 366 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 1718 2608
imp 2578 2609
= 1496 2203
imp 2611 89
all 2612
imp 2613 89
+ 2208 1494
= 17 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2614 2620
imp 2621 89
imp 2622 89
imp 2200 2623
imp 2624 89
imp 2625 89
imp 383 2626
imp 2627 89
imp 2628 89
imp 366 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2434 2637
imp 2407 2638
all 2639
spec 1527 122 1722
spec 2640 17 2641
spec 2610 5 2642
mp 1556 2643 1722
mp 1583 2644 1722
mp 2488 2551 2645
intro 2646
intro 2647
intro 2648
gen 2649
gen 2650
gen 2651
gen 2652
mp 1631 2458 2653
intro 2654
= 1027 1595
imp 2656 89
all 2657
imp 2658 89
+ 1600 1025
= 17 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2659 2665
imp 2666 89
imp 2667 89
imp 1592 2668
imp 2669 89
imp 2670 89
imp 383 2671
imp 2672 89
imp 2673 89
imp 366 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 1913 2683
imp 2684 89
imp 2685 89
all 2686
= 429 1651
imp 2688 89
all 2689
imp 2690 89
+ 1656 122
= 17 2692
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
imp 2691 2697
imp 2698 89
imp 2699 89
imp 1649 2700
imp 2701 89
imp 2702 89
imp 383 2703
imp 2704 89
imp 2705 89
imp 366 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
= 1027 2081
imp 2715 89
all 2716
imp 2717 89
+ 2086 1025
= 17 2719
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2725 89
imp 2726 89
imp 2078 2727
imp 2728 89
imp 2729 89
imp 383 2730
imp 2731 89
imp 2732 89
imp 366 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2714 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 1372 2747
spec 1067 17 1722
spec 2748 1 2749
mp 1484 2750 1722
+ 122 235
s 2752
+ 2753 1
= 2754 2081
imp 2755 89
all 2756
imp 2757 89
+ 2086 2752
= 17 2759
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
imp 2758 2764
imp 2765 89
imp 2766 89
imp 2078 2767
imp 2768 89
imp 2769 89
imp 383 2770
imp 2771 89
imp 2772 89
imp 366 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2714 114
imp 1679 2782
= 429 2124
imp 2784 89
all 2785
imp 2786 89
+ 2129 122
= 17 2788
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
imp 2787 2793
imp 2794 89
imp 2795 89
imp 2122 2796
imp 2797 89
imp 2798 89
imp 383 2799
imp 2800 89
imp 2801 89
imp 366 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 114
imp 2407 2811
all 2812
spec 1419 122 1722
spec 2813 1 2814
spec 2783 17 2815
mp 1913 1722 1722
intro 2817
intro 2818
mp 2684 1722 2819
intro 2820
dne 2821
mp 1913 2816 2822
mp 1556 2823 1722
mp 2682 1722 1722
intro 2825
intro 2826
mp 2684 1722 2827
intro 2828
dne 2829
subst 2781 1 17 2824 2830
mp 2488 1722 2831
intro 2832
gen 2833
mp 2687 2751 2834
intro 2835
dne 2836
intro 2837
intro 2838
gen 2839
gen 2840
gen 2841
mp 1528 2655 2842
intro 2843
spec 1491 1 1722
mp 1419 1722 1722
intro 2846
intro 2847
mp 1490 2845 2848
intro 2849
dne 2850
gen 2851
mp 1493 2844 2852
intro 2853
= 234 1031
imp 2855 89
all 2856
imp 2857 89
+ 1036 137
= 17 2859
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
imp 2858 2864
imp 2865 89
imp 2866 89
imp 1024 2867
imp 2868 89
imp 2869 89
imp 383 2870
imp 2871 89
imp 2872 89
imp 366 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 1831 114
imp 2881 2882
all 2883
all 2884
imp 2885 89
imp 1488 2886
imp 2887 89
imp 1491 2888
all 2889
imp 1251 114
imp 1864 2891
all 2892
all 2893
= 234 370
imp 2895 89
all 2896
imp 2897 89
+ 375 137
= 17 2899
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 2898 2904
imp 2905 89
imp 2906 89
imp 428 2907
imp 2908 89
imp 2909 89
imp 383 2910
imp 2911 89
imp 2912 89
imp 366 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 456 114
imp 2921 2922
all 2923
all 2924
imp 2925 89
imp 2894 2926
imp 2927 89
ind 1491
= 17 1
spec 1252 1 1722
mp 1251 2931 1722
subst 1870 1 0 2932 1874
spec 1252 5 1722
mp 1864 2934 1722
subst 2930 0 1 2933 2935
intro 2936
intro 2937
gen 2938
gen 2939
mp 2894 1722 2940
spec 458 5 1722
mp 2921 2942 1722
subst 2930 51 1 1875 2943
intro 2944
intro 2945
gen 2946
gen 2947
mp 2925 2941 2948
intro 2949
mp 2928 2929 2950
mp 1488 1722 1722
intro 2952
intro 2953
mp 1490 1722 2954
intro 2955
dne 2956
mp 1488 1722 2957
= 122 8
imp 2959 89
imp 1718 2960
imp 2961 89
imp 2962 89
imp 1679 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
imp 2968 89
all 2969
imp 2434 1374
imp 2971 89
imp 2972 89
imp 2407 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 1623 2981
spec 1387 17 1722
spec 2982 5 2983
mp 2881 2984 1722
= 122 17
= 234 2246
imp 2987 89
all 2988
imp 2989 89
+ 2251 137
= 17 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2990 2996
imp 2997 89
imp 2998 89
imp 2244 2999
imp 3000 89
imp 3001 89
imp 383 3002
imp 3003 89
imp 3004 89
imp 366 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
= 429 2285
imp 3014 89
all 3015
imp 3016 89
+ 2290 122
= 17 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3017 3023
imp 3024 89
imp 3025 89
imp 2283 3026
imp 3027 89
imp 3028 89
imp 383 3029
imp 3030 89
imp 3031 89
imp 366 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
= 137 8
imp 3041 89
imp 3040 3042
imp 3043 89
imp 3044 89
imp 3013 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
= 1529 2081
imp 3053 89
all 3054
imp 3055 89
+ 2086 235
= 17 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3056 3062
imp 3063 89
imp 3064 89
imp 2078 3065
imp 3066 89
imp 3067 89
imp 383 3068
imp 3069 89
imp 3070 89
imp 366 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
v n13
= 385 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 424
all 3085
all 3086
all 3087
* 1680 5
s 3089
= 234 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 137
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
imp 3103 89
imp 3088 3104
imp 3105 89
imp 3106 89
imp 383 3107
imp 3108 89
imp 3109 89
imp 366 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
s 3080
= 385 3119
imp 3120 89
all 3121
imp 3122 89
imp 3123 424
all 3124
all 3125
all 3126
* 2070 5
s 3128
= 429 3129
imp 3130 89
all 3131
imp 3132 89
* 1 3129
+ 3134 122
= 17 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3133 3140
imp 3141 89
imp 3142 89
imp 3127 3143
imp 3144 89
imp 3145 89
imp 383 3146
imp 3147 89
imp 3148 89
imp 366 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
all 3155
imp 3156 89
imp 3157 1374
imp 3158 89
imp 3159 89
imp 3118 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 2231 3168
spec 1387 137 1722
spec 3169 17 3170
mp 3079 3171 1722
= 137 122
= 235 137
= 766 1
+ 122 17
= 1494 1
= 1 235
refl 137
law 3179
subst 3178 137 8 1722 3180
= 1771 18
= 1 137
= 2042 2246
imp 3184 89
all 3185
imp 3186 89
+ 2251 766
= 17 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3187 3193
imp 3194 89
imp 3195 89
imp 2244 3196
imp 3197 89
imp 3198 89
imp 383 3199
imp 3200 89
imp 3201 89
imp 366 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
+ 937 1
= 3211 3090
imp 3212 89
all 3213
imp 3214 89
+ 3095 773
= 17 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3215 3221
imp 3222 89
imp 3223 89
imp 3088 3224
imp 3225 89
imp 3226 89
imp 383 3227
imp 3228 89
imp 3229 89
imp 366 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
= 429 3090
imp 3239 89
all 3240
imp 3241 89
+ 3095 122
= 17 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3242 3248
imp 3249 89
imp 3250 89
imp 3088 3251
imp 3252 89
imp 3253 89
imp 383 3254
imp 3255 89
imp 3256 89
imp 366 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
= 137 1
imp 3265 3266
imp 3238 3267
v n14
= 385 3269
imp 3270 89
all 3271
imp 3272 89
imp 3273 424
all 3274
all 3275
all 3276
* 2153 5
s 3278
= 234 3279
imp 3280 89
all 3281
imp 3282 89
* 1 3279
+ 3284 137
= 17 3285
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
imp 3283 3290
imp 3291 89
imp 3292 89
imp 3277 3293
imp 3294 89
imp 3295 89
imp 383 3296
imp 3297 89
imp 3298 89
imp 366 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
= 429 3279
imp 3308 89
all 3309
imp 3310 89
+ 3284 122
= 17 3312
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
imp 3311 3317
imp 3318 89
imp 3319 89
imp 3277 3320
imp 3321 89
imp 3322 89
imp 383 3323
imp 3324 89
imp 3325 89
imp 366 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
all 3332
imp 3333 89
imp 3334 114
imp 3307 3335
all 3336
all 3337
s 3269
= 385 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 424
all 3344
all 3345
all 3346
* 2192 5
s 3348
= 234 3349
imp 3350 89
all 3351
imp 3352 89
* 1 3349
+ 3354 137
= 17 3355
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
imp 3353 3360
imp 3361 89
imp 3362 89
imp 3347 3363
imp 3364 89
imp 3365 89
imp 383 3366
imp 3367 89
imp 3368 89
imp 366 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
= 429 3349
imp 3378 89
all 3379
imp 3380 89
+ 3354 122
= 17 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
imp 3381 3387
imp 3388 89
imp 3389 89
imp 3347 3390
imp 3391 89
imp 3392 89
imp 383 3393
imp 3394 89
imp 3395 89
imp 366 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 114
imp 3377 3405
all 3406
all 3407
imp 3408 89
imp 3338 3409
mp 3338 1722 1722
intro 3411
intro 3412
mp 3410 1722 3413
intro 3414
dne 3415
spec 3337 122 3416
spec 3268 5 3417
mp 3210 3418 1722
mp 3013 3419 1722
refl 122
law 3421
subst 3183 122 5 3420 3422
= 25 18
= 1 122
= 1529 2285
imp 3426 89
all 3427
imp 3428 89
+ 2290 235
= 17 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3429 3435
imp 3436 89
imp 3437 89
imp 2283 3438
imp 3439 89
imp 3440 89
imp 383 3441
imp 3442 89
imp 3443 89
imp 366 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
= 2042 3129
imp 3453 89
all 3454
imp 3455 89
+ 3134 766
= 17 3457
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
imp 3456 3462
imp 3463 89
imp 3464 89
imp 3127 3465
imp 3466 89
imp 3467 89
imp 383 3468
imp 3469 89
imp 3470 89
imp 366 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
= 122 1
imp 3157 3480
imp 3479 3481
mp 3408 1722 1722
intro 3483
intro 3484
mp 3410 1722 3485
intro 3486
dne 3487
spec 3407 17 3488
spec 3482 1 3489
mp 3452 3490 1722
mp 3040 3491 1722
refl 17
law 3493
subst 3425 17 1 3492 3494
refl 8
law 3496
subst 3424 1 17 3495 3497
subst 3182 5 122 3423 3498
subst 3177 8 137 3181 3499
subst 3175 3176 137 3500 1722
intro 3501
mp 3041 1722 1722
intro 3503
intro 3504
mp 3043 1722 3505
intro 3506
dne 3507
mp 3041 3502 3508
intro 3509
mp 3040 1722 1722
intro 3511
intro 3512
mp 3043 1722 3513
intro 3514
dne 3515
mp 3040 3510 3516
intro 3517
mp 3044 1722 1722
intro 3519
intro 3520
mp 3046 1722 3521
intro 3522
dne 3523
mp 3044 3518 3524
intro 3525
mp 3013 1722 1722
intro 3527
intro 3528
mp 3046 1722 3529
intro 3530
dne 3531
mp 3013 3526 3532
intro 3533
mp 3047 3534 1722
mp 3174 1722 3535
intro 3536
gen 3537
mp 3049 1722 3538
intro 3539
dne 3540
mp 3173 1722 3541
intro 3542
gen 3543
mp 3052 3172 3544
intro 3545
dne 3546
intro 3547
mp 2959 1722 1722
intro 3549
intro 3550
mp 2961 1722 3551
intro 3552
dne 3553
mp 2959 3548 3554
intro 3555
mp 1718 1722 1722
intro 3557
intro 3558
mp 2961 1722 3559
intro 3560
dne 3561
mp 1718 3556 3562
intro 3563
mp 2962 1722 1722
intro 3565
intro 3566
mp 2964 1722 3567
intro 3568
dne 3569
mp 2962 3564 3570
intro 3571
mp 1679 1722 1722
intro 3573
intro 3574
mp 2964 1722 3575
intro 3576
dne 3577
mp 1679 3572 3578
intro 3579
mp 2965 3580 1722
mp 2986 1722 3581
intro 3582
gen 3583
mp 2967 1722 3584
intro 3585
dne 3586
mp 37 1722 3587
intro 3588
gen 3589
mp 2970 2985 3590
intro 3591
dne 3592
intro 3593
intro 3594
gen 3595
gen 3596
mp 2885 2958 3597
intro 3598
intro 3599
gen 3600
mp 2890 2951 3601
mp 1492 2854 3602
intro 3603
imp 2970 89
imp 2434 3042
imp 3606 89
imp 3607 89
imp 2407 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
* 236 17
s 3617
= 7 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 5
= 122 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
imp 3631 89
all 3632
= 235 295
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
imp 293 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
all 3643
spec 563 5 1722
spec 3644 1 3645
spec 561 122 3646
= 235 8
imp 3648 89
imp 3040 3649
imp 3650 89
imp 3651 89
imp 3013 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
* 1342 122
s 3661
= 7 3662
imp 3663 89
all 3664
imp 3665 89
* 1 3662
+ 3667 5
= 137 3668
imp 3669 89
all 3670
imp 3671 89
imp 3672 89
imp 3666 3673
imp 3674 89
imp 3675 89
all 3676
imp 926 89
all 3678
imp 3679 89
= 766 295
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 293 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
all 3690
spec 563 17 1722
spec 3691 5 3692
spec 3680 233 3693
= 766 8
imp 3695 89
imp 3157 3696
imp 3697 89
imp 3698 89
imp 3118 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
= 235 25
imp 3708 89
imp 3040 3709
imp 3710 89
imp 3711 89
imp 2274 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
spec 3705 5 1722
spec 3715 1 1722
= 235 359
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 357 3724
imp 3725 89
= 235 376
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
imp 374 3731
imp 3732 89
= 869 324
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 322 3738
imp 3739 89
= 869 397
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
imp 395 3745
imp 3746 89
= 869 415
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 413 3752
imp 3753 89
imp 3747 3754
imp 3740 3755
imp 1645 3756
all 3757
all 3758
all 3759
= 235 2692
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 2691 3765
imp 3766 89
imp 3767 89
imp 3760 3768
imp 3769 89
imp 3770 89
imp 3733 3771
imp 3772 89
imp 3773 89
imp 3726 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
spec 2405 122 1722
* 51 122
s 3781
= 351 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 0
= 137 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
* 367 122
s 3796
= 368 3797
imp 3798 89
all 3799
imp 3800 89
* 1 3797
+ 3802 51
= 137 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3801 3808
imp 3809 89
* 256 766
s 3811
= 179 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 17
= 773 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
* 384 766
s 3826
= 7 3827
imp 3828 89
all 3829
imp 3830 89
* 1 3827
+ 3832 5
= 773 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3831 3838
imp 3839 89
* 407 766
s 3841
= 406 3842
imp 3843 89
all 3844
imp 3845 89
* 1 3842
+ 3847 18
= 773 3848
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
imp 3846 3853
imp 3854 89
imp 3840 3855
imp 3825 3856
imp 1297 3857
all 3858
all 3859
all 3860
* 1302 122
s 3862
= 179 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 17
= 137 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
imp 3876 89
imp 3861 3877
imp 3878 89
imp 3879 89
imp 3810 3880
imp 3881 89
imp 3882 89
imp 3795 3883
imp 3884 89
spec 3777 17 1722
mp 3795 1722 1722
mp 3810 1722 1722
+ 946 1
= 3889 2070
imp 3890 89
all 3891
imp 3892 89
* 233 773
s 3894
= 429 3895
imp 3896 89
all 3897
imp 3898 89
* 1 3895
+ 3900 122
= 869 3901
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 3899 3906
imp 3907 89
* 946 773
s 3909
= 7 3910
imp 3911 89
all 3912
imp 3913 89
* 1 3910
+ 3915 5
= 869 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3914 3921
imp 3922 89
s 145
+ 3924 1
* 1263 773
s 3926
= 3925 3927
imp 3928 89
all 3929
imp 3930 89
* 1 3927
+ 3932 145
= 869 3933
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
imp 3931 3938
imp 3939 89
imp 3923 3940
imp 3908 3941
imp 3893 3942
+ 1028 1
= 3944 2192
imp 3945 89
all 3946
imp 3947 89
* 236 869
s 3949
= 179 3950
imp 3951 89
all 3952
imp 3953 89
* 1 3950
+ 3955 17
= 902 3956
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
imp 3954 3961
imp 3962 89
* 1028 869
s 3964
= 7 3965
imp 3966 89
all 3967
imp 3968 89
* 1 3965
+ 3970 5
= 902 3971
imp 3972 89
all 3973
imp 3974 89
imp 3975 89
imp 3969 3976
imp 3977 89
* 1029 869
s 3979
= 406 3980
imp 3981 89
all 3982
imp 3983 89
* 1 3980
+ 3985 18
= 902 3986
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
imp 3984 3991
imp 3992 89
imp 3978 3993
imp 3963 3994
imp 3948 3995
all 3996
* 256 902
s 3998
= 179 3999
imp 4000 89
all 4001
imp 4002 89
* 1 3999
+ 4004 17
= 1641 4005
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
imp 4003 4010
imp 4011 89
* 384 902
s 4013
= 7 4014
imp 4015 89
all 4016
imp 4017 89
* 1 4014
+ 4019 5
= 1641 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 4018 4025
imp 4026 89
* 407 902
s 4028
= 406 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 18
= 1641 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
imp 4027 4042
imp 4012 4043
imp 2318 4044
all 4045
all 4046
spec 4047 17 1722
spec 3997 5 4048
spec 3943 1 4049
+ 902 1
= 4051 1584
imp 4052 89
all 4053
imp 4054 89
= 3889 1641
imp 4056 89
all 4057
imp 4058 89
+ 1641 1
= 4060 5
imp 4061 89
all 4062
imp 4063 89
= 3889 5
imp 4065 89
all 4066
imp 4067 89
imp 4064 4068
imp 4059 4069
= 3944 17
imp 4071 89
all 4072
imp 4073 89
= 3944 5
imp 4075 89
all 4076
imp 4077 89
imp 118 4078
imp 4074 4079
all 4080
s 178
spec 135 4082 1722
spec 4081 869 4083
spec 4070 1016 4084
mp 1297 4085 1722
+ 1333 1
= 4087 1584
imp 4088 89
all 4089
imp 4090 89
= 4051 1333
imp 4092 89
all 4093
imp 4094 89
= 4060 1680
imp 4096 89
all 4097
imp 4098 89
+ 1680 1
= 4100 5
imp 4101 89
all 4102
imp 4103 89
imp 4104 4064
imp 4099 4105
+ 2114 1
= 4107 17
imp 4108 89
all 4109
imp 4110 89
= 4107 5
imp 4112 89
all 4113
imp 4114 89
imp 118 4115
imp 4111 4116
all 4117
spec 135 869 1722
spec 4118 1015 4119
spec 4106 1016 4120
spec 112 869 1722
mp 4095 4121 4122
= 4087 1333
imp 4124 89
all 4125
imp 4126 89
= 4100 1680
imp 4128 89
all 4129
imp 4130 89
imp 4104 4104
imp 4131 4132
+ 2153 1
= 4134 17
imp 4135 89
all 4136
imp 4137 89
= 4134 5
imp 4139 89
all 4140
imp 4141 89
imp 118 4142
imp 4138 4143
all 4144
spec 135 1015 1722
spec 4145 1015 4146
spec 4133 1016 4147
spec 102 1015 1722
mp 4127 4148 4149
spec 112 1015 1722
mp 4091 4150 4151
mp 4091 4123 4152
mp 4055 4086 4153
mp 1588 4050 4154
mp 3825 4155 1722
mp 3840 4156 1722
intro 4157
intro 4158
intro 4159
gen 4160
gen 4161
gen 4162
mp 3861 1722 4163
mp 3876 4164 1722
intro 4165
mp 3879 3888 4166
intro 4167
mp 3882 3887 4168
intro 4169
mp 3885 3886 4170
intro 4171
mp 3779 3780 4172
intro 4173
mp 2407 1722 4174
imp 1684 3756
all 4176
all 4177
all 4178
= 179 1690
imp 4180 89
all 4181
imp 4182 89
+ 1695 17
= 235 4184
imp 4185 89
all 4186
imp 4187 89
imp 4188 89
imp 4183 4189
imp 4190 89
imp 4191 89
imp 4179 4192
imp 4193 89
imp 4194 89
imp 3733 4195
imp 4196 89
imp 4197 89
imp 3726 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
spec 2432 122 1722
imp 1337 3857
all 4205
all 4206
all 4207
imp 4208 3676
imp 4209 89
imp 4210 89
imp 3810 4211
imp 4212 89
imp 4213 89
imp 3795 4214
imp 4215 89
spec 4201 17 1722
= 3889 1680
imp 4218 89
all 4219
imp 4220 89
imp 4104 4068
imp 4221 4222
spec 4081 1015 4083
spec 4223 1016 4224
mp 1337 4225 1722
mp 4091 4226 4151
mp 1588 4050 4227
mp 3825 4228 1722
mp 3840 4229 1722
intro 4230
intro 4231
intro 4232
gen 4233
gen 4234
gen 4235
mp 4208 1722 4236
mp 3675 4237 1722
intro 4238
mp 4210 3888 4239
intro 4240
mp 4213 3887 4241
intro 4242
mp 4216 4217 4243
intro 4244
mp 4203 4204 4245
intro 4246
mp 2434 1722 4247
* 1593 122
s 4249
= 406 4250
imp 4251 89
all 4252
imp 4253 89
* 1 4250
+ 4255 18
= 137 4256
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
imp 4254 4261
imp 4262 89
= 1529 4250
imp 4264 89
all 4265
imp 4266 89
+ 4255 235
= 137 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4267 4273
imp 4274 89
* 2079 137
s 4276
= 2042 4277
imp 4278 89
all 4279
imp 4280 89
* 1 4277
+ 4282 766
= 235 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4281 4288
imp 4289 89
= 7 4277
imp 4291 89
all 4292
imp 4293 89
+ 4282 5
= 235 4295
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
imp 4294 4300
imp 4301 89
= 235 1
imp 4302 4303
imp 4290 4304
* 2201 235
s 4306
= 179 4307
imp 4308 89
all 4309
imp 4310 89
* 1 4307
+ 4312 17
= 766 4313
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
imp 4311 4318
imp 4319 89
= 7 4307
imp 4321 89
all 4322
imp 4323 89
+ 4312 5
= 766 4325
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
imp 4324 4330
imp 4331 89
imp 4332 114
imp 4320 4333
all 4334
= 7 3812
imp 4336 89
all 4337
imp 4338 89
+ 3817 5
= 773 4340
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
imp 4339 4345
imp 4346 89
imp 4347 114
imp 3825 4348
all 4349
all 4350
= 869 336
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
imp 335 4356
imp 4357 89
imp 4358 114
imp 3740 4359
all 4360
all 4361
all 4362
spec 349 122 1722
spec 4363 17 4364
spec 4351 1028 4365
spec 4335 137 4366
spec 4305 8 4367
mp 4275 4368 1722
+ 1342 1
= 4370 1342
imp 4371 89
all 4372
imp 4373 89
+ 1254 1
= 4375 1254
imp 4376 89
all 4377
imp 4378 89
* 937 137
s 4380
= 429 4381
imp 4382 89
all 4383
imp 4384 89
* 1 4381
+ 4386 122
= 235 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4385 4392
imp 4393 89
* 1254 137
s 4395
= 7 4396
imp 4397 89
all 4398
imp 4399 89
* 1 4396
+ 4401 5
= 235 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4400 4407
imp 4408 89
= 3925 4277
imp 4410 89
all 4411
imp 4412 89
+ 4282 145
= 235 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4413 4419
imp 4420 89
imp 4409 4421
imp 4394 4422
imp 4379 4423
+ 1016 1
= 4425 1016
imp 4426 89
all 4427
imp 4428 89
* 1015 235
s 4430
= 179 4431
imp 4432 89
all 4433
imp 4434 89
* 1 4431
+ 4436 17
= 766 4437
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
imp 4435 4442
imp 4443 89
* 1016 235
s 4445
= 7 4446
imp 4447 89
all 4448
imp 4449 89
* 1 4446
+ 4451 5
= 766 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4450 4457
imp 4458 89
= 406 4307
imp 4460 89
all 4461
imp 4462 89
+ 4312 18
= 766 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
imp 4459 4471
imp 4444 4472
imp 4429 4473
all 4474
imp 1588 3857
all 4476
all 4477
spec 4478 235 1722
spec 4475 5 4479
spec 4424 1 4480
spec 102 1028 1722
mp 4374 4481 4482
mp 3876 4483 1722
mp 3675 4484 1722
mp 4263 4369 4485
mp 3041 4248 4486
intro 4487
mp 3607 4175 4488
intro 4489
mp 3610 3719 4490
intro 4491
mp 3717 3718 4492
intro 4493
mp 3707 1722 4494
intro 4495
gen 4496
mp 3677 3694 4497
intro 4498
dne 4499
mp 3660 1722 4500
intro 4501
gen 4502
mp 3633 3647 4503
intro 4504
dne 4505
intro 4506
mp 1278 1722 1722
intro 4508
intro 4509
mp 1280 1722 4510
intro 4511
dne 4512
mp 1278 4507 4513
intro 4514
mp 1262 1722 1722
intro 4516
intro 4517
mp 1280 1722 4518
intro 4519
dne 4520
mp 1262 4515 4521
intro 4522
mp 1281 1722 1722
intro 4524
intro 4525
mp 1283 1722 4526
intro 4527
dne 4528
mp 1281 4523 4529
intro 4530
mp 383 1722 1722
intro 4532
intro 4533
mp 1283 1722 4534
intro 4535
dne 4536
mp 383 4531 4537
intro 4538
mp 1284 1722 1722
intro 4540
intro 4541
mp 1286 1722 4542
intro 4543
dne 4544
mp 1284 4539 4545
intro 4546
mp 366 1722 1722
intro 4548
intro 4549
mp 1286 1722 4550
intro 4551
dne 4552
mp 366 4547 4553
intro 4554
mp 1287 4555 1722
mp 3616 1722 4556
intro 4557
gen 4558
mp 1289 1722 4559
intro 4560
dne 4561
mp 3605 1722 4562
intro 4563
gen 4564
mp 1292 1722 4565
intro 4566
dne 4567
intro 4568
gen 4569
gen 4570
mp 1388 3604 4571
intro 4572
= 5 0
= 17 0
* 51 17
s 4576
= 234 4577
imp 4578 89
all 4579
imp 4580 89
* 1 4577
+ 4582 137
= 122 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4581 4588
imp 4589 89
= 7 4577
imp 4591 89
all 4592
imp 4593 89
+ 4582 5
= 122 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
imp 4602 3480
imp 4590 4603
= 179 3782
imp 4605 89
all 4606
imp 4607 89
+ 3787 17
= 137 4609
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4608 4614
imp 4615 89
= 7 3782
imp 4617 89
all 4618
imp 4619 89
+ 3787 5
= 137 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 4620 4626
imp 4627 89
imp 4628 114
imp 4616 4629
all 4630
= 766 324
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 322 4636
imp 4637 89
= 766 336
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 335 4643
imp 4644 89
imp 4645 114
imp 4638 4646
all 4647
all 4648
all 4649
spec 349 5 1722
spec 4650 1 4651
spec 347 0 4652
spec 4631 17 4653
spec 4604 0 4654
mp 1236 4655 1722
mp 366 4656 1722
intro 4657
mp 1236 1722 1722
intro 4659
intro 4660
mp 1238 1722 4661
intro 4662
dne 4663
mp 1236 4658 4664
intro 4665
mp 506 1722 1722
intro 4667
intro 4668
mp 1238 1722 4669
intro 4670
dne 4671
mp 506 4666 4672
intro 4673
mp 1239 1722 1722
intro 4675
intro 4676
mp 1241 1722 4677
intro 4678
dne 4679
mp 1239 4674 4680
intro 4681
mp 1241 1722 4534
intro 4683
dne 4684
mp 383 4682 4685
intro 4686
mp 1242 1722 1722
intro 4688
intro 4689
mp 1244 1722 4690
intro 4691
dne 4692
mp 1242 4687 4693
intro 4694
mp 1244 1722 4550
intro 4696
dne 4697
mp 366 4695 4698
intro 4699
mp 1245 4700 1722
mp 4575 1722 4701
intro 4702
gen 4703
mp 1247 1722 4704
intro 4705
dne 4706
mp 4574 1722 4707
intro 4708
gen 4709
mp 1250 1722 4710
intro 4711
dne 4712
intro 4713
gen 4714
mp 1253 4573 4715
intro 4716
imp 751 1922
spec 4718 1 1722
+ 137 69
+ 0 70
= 4720 4721
imp 4722 89
all 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
spec 1143 1 1722
spec 1142 17 4729
+ 122 69
= 4731 4721
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
+ 122 70
= 4720 4739
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
+ 235 158
+ 137 577
= 4747 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
all 4753
imp 4754 89
+ 137 158
= 4756 1957
imp 4757 89
all 4758
imp 4759 89
imp 4760 89
all 4761
imp 4762 89
= 4747 1957
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4763 4770
imp 4755 4771
+ 766 1178
= 4773 1190
imp 4774 89
all 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
= 4773 1181
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 1188 4787
imp 4780 4788
all 4789
spec 1176 1 1722
spec 1175 17 4791
spec 4790 5 4792
spec 4772 0 4793
+ 137 70
= 4731 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
= 1133 4748
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4763 4809
spec 1200 1 1722
spec 1199 5 4811
spec 4810 17 4812
+ 137 1147
= 1156 4814
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
= 70 235
imp 4822 89
all 4823
imp 4824 89
+ 137 1929
= 4826 1932
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 4763
imp 4825 4834
= 577 766
imp 4836 89
all 4837
imp 4838 89
* 773 5
+ 122 4840
* 773 1
+ 17 4842
= 4841 4843
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 1188
imp 4839 4851
all 4852
spec 1210 1 1722
spec 1209 122 4854
spec 4853 5 4855
spec 4835 17 4856
mp 751 4857 1722
+ 235 1929
= 4859 1932
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
+ 17 1929
+ 235 1931
= 4867 4868
imp 4869 89
all 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4866 4875
+ 17 4840
+ 122 4842
= 4877 4878
imp 4879 89
all 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4850 4885
all 4886
spec 1200 122 1722
spec 4887 17 4888
spec 4876 5 4889
mp 1155 4890 1722
mp 4821 4858 4891
mp 4802 4813 4892
mp 4746 4794 4893
spec 1213 1 1722
spec 1212 5 4895
mp 488 4896 1722
mp 4738 4894 4897
mp 4728 4730 4898
mp 685 4719 4899
mp 751 4900 1722
intro 4901
intro 4902
gen 4903
intro 4904
intro 4905
gen 4906
gen 4907
gen 4908
mp 1224 4717 4909
intro 4910
+ 0 1180
= 1179 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
= 1973 1134
imp 4920 89
all 4921
imp 4922 89
spec 4917 0 1722
= 1966 4721
spec 4921 1 1722
= 158 1
* 1 17
+ 0 158
= 1 4929
= 4929 1
+ 0 4928
spec 3 4928 1722
= 4929 2
* 1 122
= 577 4935
spec 66 17 1722
spec 4936 1 4937
refl 4721
law 4939
subst 4934 70 4928 4938 4940
subst 4931 4932 4928 4933 4941
subst 4930 4721 4928 4942 4940
subst 4927 4928 4721 4943 4938
= 1 158
refl 70
law 4946
subst 4945 70 5 1722 4947
subst 2930 70 4721 4944 4948
subst 1975 5 4721 4949 1985
mp 4925 4926 4950
intro 4951
mp 4923 4924 4952
intro 4953
mp 4919 1722 4954
intro 4955
gen 4956
mp 473 1722 4957
intro 4958
dne 4959
intro 4960
gen 4961
gen 4962
mp 1214 4911 4963
intro 4964
+ 122 1931
= 4826 4966
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
+ 235 4840
+ 137 4842
= 4974 4975
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
* 869 5
+ 766 4983
* 869 1
+ 235 4985
= 4984 4986
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
* 773 622
+ 235 4994
= 4995 4975
imp 4996 89
all 4997
imp 4998 89
spec 4991 69 1722
* 766 69
+ 137 5001
* 766 70
+ 122 5003
= 5002 5004
spec 4997 70 1722
= 4995 1
* 766 17
* 5008 5
+ 137 5009
* 773 122
* 5011 17
+ 235 5012
= 5013 1
+ 235 5008
= 5015 1
= 4826 1
* 5008 1
+ 122 5018
* 5011 5
+ 137 5020
= 5021 1
* 17 766
* 1 5023
+ 5024 122
* 773 158
+ 137 5026
= 1 5027
= 5027 1
+ 122 5024
+ 1 137
= 138 5031
spec 15 122 1722
spec 5032 5024 5033
= 5027 138
= 5026 1
* 766 4928
* 5 122
* 773 5038
= 5039 1
* 1 5008
* 5 5011
= 5042 59
* 1 773
= 4842 5044
spec 66 766 1722
spec 5045 17 5046
refl 5041
law 5048
subst 5043 5008 5023 5047 5049
* 1 766
* 5051 17
* 5 773
* 5053 1
* 5 4842
= 5054 5055
spec 86 1 1722
spec 85 766 5057
spec 5056 17 5058
* 1931 17
* 4840 122
= 5061 4935
spec 5045 1 5046
refl 5060
law 5064
subst 5062 1931 5051 5063 5065
= 1 5061
* 4840 1
* 773 59
= 5068 5069
* 4983 1
* 869 59
= 5071 5072
all 5073
spec 86 766 1722
spec 5074 1 5075
spec 5070 17 5076
subst 5067 5060 5037 5077 5065
subst 5040 5060 5052 5066 5078
subst 5040 5052 5041 5059 5079
subst 5040 5041 5024 5050 5080
= 5026 4842
refl 5003
law 5083
subst 5082 70 4928 4938 5084
subst 5036 5037 5024 5081 5085
refl 5004
law 5087
subst 5035 5003 5024 5086 5088
subst 5029 5030 5025 5034 5089
subst 5028 5004 5025 5090 5088
= 5021 138
= 5020 1
* 5023 1
* 122 773
* 5095 5
= 5096 1
* 17 5051
* 122 5053
= 5099 1
* 4928 766
* 5038 1
* 5 577
= 5102 5103
spec 85 17 5057
spec 5104 766 5105
* 70 766
* 158 773
= 5108 5044
refl 5107
law 5110
subst 5109 70 4928 4938 5111
= 1 5108
* 158 1
* 122 59
= 5114 5115
* 1178 1
* 137 59
= 5117 5118
all 5119
spec 86 17 1722
spec 5120 1 5121
spec 5116 766 5122
subst 5113 5107 5098 5123 5111
subst 5100 5107 5101 5112 5124
subst 5100 5101 5024 5106 5125
* 17 1931
* 122 4840
= 5128 577
refl 5127
law 5130
subst 5129 1931 5051 5063 5131
* 5095 1
* 122 4842
= 5133 5134
spec 5120 766 5121
spec 5135 1 5136
subst 5097 5127 5098 5132 5137
subst 5097 5098 5024 5126 5138
= 5020 64
refl 5018
law 5141
subst 5140 5008 5023 5047 5142
subst 5093 5094 5024 5139 5143
refl 5019
law 5145
subst 5092 5018 5024 5144 5146
subst 5022 5030 5025 5034 5147
subst 5022 5025 5004 5091 5148
+ 137 64
= 4826 5150
= 1 5011
refl 5008
law 5153
subst 5152 5008 235 1722 5154
refl 1148
law 5156
subst 5151 235 5008 5155 5157
subst 5017 5019 5004 5149 5158
subst 5016 1148 5004 5159 1722
+ 235 4928
= 5013 5161
refl 5010
law 5163
subst 5162 5008 235 1722 5164
subst 5014 1146 5004 5160 5165
* 5 5023
+ 5167 137
= 1 5013
+ 137 5167
+ 235 1
+ 1 235
= 5171 5172
spec 15 137 1722
spec 5173 5167 5174
= 5013 5171
= 5012 1
* 5023 5
* 5095 17
= 5179 1
* 5 766
* 17 5181
* 17 773
* 122 5183
= 5184 1
* 5 17
* 5186 766
* 17 122
* 5188 1
* 17 577
= 5189 5190
all 5116
spec 86 5 1722
spec 5192 17 5193
spec 5191 766 5194
* 69 766
* 622 773
= 5197 5044
spec 4936 5 4937
refl 5196
law 5200
subst 5198 69 5186 5199 5201
= 1 5197
* 622 1
* 122 70
= 5204 5205
spec 5120 5 5121
spec 5206 766 5207
subst 5203 5196 5182 5208 5201
subst 5185 5196 5187 5202 5209
subst 5185 5187 5167 5195 5210
* 17 1929
* 773 17
* 122 5213
= 5214 577
spec 5045 5 5046
refl 5212
law 5217
subst 5215 1929 5181 5216 5218
spec 5135 5 5136
subst 5180 5212 5182 5219 5220
subst 5180 5182 5167 5211 5221
= 5012 4928
refl 5009
law 5224
subst 5223 5008 5023 5047 5225
subst 5177 5178 5167 5222 5226
subst 5176 5009 5167 5227 5164
subst 5014 5170 5168 5175 5228
subst 5169 5010 5168 5229 5164
= 4995 5171
= 4994 1
* 766 5186
* 773 5188
= 5234 1
* 5 5008
* 17 5011
= 5237 70
refl 5236
law 5239
subst 5238 5008 5023 5047 5240
* 5181 17
* 5183 1
* 17 4842
= 5243 5244
spec 5192 766 5193
spec 5245 17 5246
* 1929 17
* 5213 122
= 5249 4935
refl 5248
law 5251
subst 5250 1929 5181 5216 5252
= 1 5249
* 5213 1
* 773 70
= 5255 5256
spec 5074 5 5075
spec 5257 17 5258
subst 5254 5248 5233 5259 5252
subst 5235 5248 5242 5253 5260
subst 5235 5242 5236 5247 5261
subst 5235 5236 5167 5241 5262
= 4994 4842
refl 5001
law 5265
subst 5264 69 5186 5199 5266
subst 5232 5233 5167 5263 5267
refl 5002
law 5269
subst 5231 5001 5167 5268 5270
subst 5007 5170 5168 5175 5271
subst 5007 5168 5010 5230 5272
subst 5007 5010 5004 5166 5273
mp 5005 5006 5274
intro 5275
mp 4999 5000 5276
intro 5277
mp 4993 1722 5278
intro 5279
gen 5280
mp 1151 1722 5281
intro 5282
dne 5283
mp 4982 1722 5284
intro 5285
gen 5286
mp 1154 1722 5287
intro 5288
dne 5289
mp 4973 1722 5290
intro 5291
gen 5292
mp 1204 1722 5293
intro 5294
dne 5295
intro 5296
intro 5297
gen 5298
gen 5299
gen 5300
gen 5301
mp 1211 4965 5302
intro 5303
= 4826 4868
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
spec 5309 1 1722
= 1181 1179
spec 4816 5 1722
* 235 17
+ 137 5315
= 1 5316
refl 1179
law 5318
subst 5317 1179 1181 1722 5319
mp 5313 5314 5320
intro 5321
mp 4818 5312 5322
intro 5323
mp 5311 1722 5324
intro 5325
gen 5326
mp 1184 1722 5327
intro 5328
dne 5329
mp 4821 1722 5330
intro 5331
gen 5332
mp 1187 1722 5333
intro 5334
dne 5335
intro 5336
gen 5337
gen 5338
gen 5339
mp 1201 5304 5340
intro 5341
= 4859 4966
imp 5343 89
all 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
+ 766 4840
= 5350 4975
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
+ 773 4983
= 5358 4986
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
* 902 5
+ 869 5366
* 902 1
+ 766 5368
= 5367 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
* 869 143
+ 773 5377
= 5378 4986
imp 5379 89
all 5380
imp 5381 89
spec 5374 145 1722
* 773 145
+ 766 5384
* 773 25
+ 137 5386
= 5385 5387
spec 5380 25 1722
= 5378 1
+ 766 5011
+ 5391 4840
* 869 137
+ 773 5393
* 869 17
+ 5394 5395
= 5396 1
+ 235 5213
+ 5398 4840
* 869 122
+ 766 5400
+ 5401 5395
= 5402 1
+ 4974 5213
+ 766 5395
+ 5405 5400
= 5406 1
+ 4975 5213
+ 235 4983
+ 5409 5400
= 5410 1
+ 5183 137
+ 5044 5412
* 869 145
+ 235 5414
= 1 5415
= 5415 1
+ 5044 5183
+ 137 5418
* 5 869
* 122 869
+ 5420 5421
+ 235 5422
= 5423 1
+ 137 5183
+ 5044 5425
+ 235 5421
+ 5420 5427
+ 5420 1
= 5428 5429
spec 5173 5183 5174
refl 5426
law 5432
subst 5430 5425 5412 5431 5433
+ 235 5429
+ 5420 5171
= 5435 5436
+ 766 8
+ 766 1
+ 5 5439
= 5438 5440
all 5441
spec 34 137 1722
spec 5442 5044 5443
spec 5437 5183 5444
subst 5424 5426 5413 5434 5445
= 5415 5171
= 5414 1
* 773 42
* 869 1970
= 5450 1
+ 4842 5213
+ 4983 5400
= 5453 1
+ 5044 5213
+ 5420 5400
= 5456 5429
* 1 869
= 4985 5458
spec 66 773 1722
spec 5459 17 5460
refl 5455
law 5462
subst 5457 5213 5183 5461 5463
+ 1 5400
= 5453 5465
spec 5459 1 5460
refl 5452
law 5468
subst 5466 4842 5044 5467 5469
subst 5454 5455 5418 5464 5470
* 869 8
+ 4983 4985
= 5472 5473
* 902 8
+ 5366 5368
= 5475 5476
all 5477
spec 74 773 1722
spec 5478 1 5479
spec 5474 17 5480
subst 5451 5452 5418 5471 5481
= 5414 4985
spec 1772 1 1773
refl 5386
law 5485
subst 5483 25 42 5484 5486
subst 5448 5449 5418 5482 5487
refl 5387
law 5489
subst 5447 5386 5418 5488 5490
subst 5417 5419 5413 5446 5491
subst 5416 5387 5413 5492 5490
+ 5044 137
+ 5494 5183
+ 5420 235
+ 5496 5421
= 5497 1
+ 5496 1
= 5499 5436
* 17 902
+ 5501 5
+ 5502 1
+ 5501 8
= 5503 5504
all 5505
spec 23 5044 1722
spec 5506 137 5507
spec 5500 5183 5508
subst 5498 5426 5413 5434 5509
+ 5494 5213
+ 5496 5400
= 5512 5499
refl 5511
law 5514
subst 5513 5213 5183 5461 5515
= 5410 5465
= 5409 1
+ 137 5044
spec 5173 5044 5174
= 5409 5171
refl 4975
law 5522
subst 5521 4842 5044 5467 5523
subst 5518 5519 5494 5520 5524
refl 5408
law 5526
subst 5517 4975 5494 5525 5527
subst 5411 5511 5495 5516 5528
subst 5411 5495 5413 5510 5529
subst 5411 5413 5387 5493 5530
= 5406 5465
refl 5404
law 5533
subst 5532 4974 4975 1722 5534
subst 5407 5408 5387 5531 5535
+ 5183 235
+ 5053 5537
= 1 5406
+ 5053 235
+ 5540 5183
* 17 869
+ 5542 766
+ 5543 5421
= 5544 1
+ 235 5183
+ 5053 5546
+ 766 5421
+ 5542 5548
+ 5542 1
= 5549 5550
+ 1 766
= 5439 5552
spec 15 235 1722
spec 5553 5183 5554
refl 5547
law 5556
subst 5551 5546 5537 5555 5557
+ 5543 1
+ 5542 5439
= 5559 5560
* 122 902
+ 5562 5
+ 5563 1
+ 5562 8
= 5564 5565
all 5566
spec 23 5053 1722
spec 5567 235 5568
spec 5561 5183 5569
subst 5545 5547 5538 5558 5570
+ 5540 5213
+ 5543 5400
= 5573 5559
refl 5572
law 5575
subst 5574 5213 5183 5461 5576
= 5405 1
+ 235 5053
spec 5553 5053 5554
= 5405 5439
spec 5459 5 5460
refl 4974
law 5583
subst 5581 4840 5053 5582 5584
subst 5578 5579 5540 5580 5585
subst 5532 4974 5540 5586 5534
subst 5407 5572 5541 5577 5587
subst 5407 5541 5538 5571 5588
subst 5539 5404 5538 5589 5534
+ 5537 5053
+ 5421 766
+ 5592 5542
= 5593 1
+ 5183 5540
+ 5421 5550
+ 5421 1
+ 5542 5597
= 5596 5598
* 137 902
+ 5600 8
+ 5600 1
+ 5 5602
= 5601 5603
all 5604
spec 34 5183 1722
spec 5605 5053 5606
spec 5599 235 5607
+ 5183 5579
+ 766 5542
+ 5421 5610
= 5611 5597
refl 5609
law 5613
subst 5612 5579 5540 5580 5614
+ 5592 1
+ 5421 5439
= 5616 5617
+ 5600 5
+ 5619 1
= 5620 5601
all 5621
spec 23 5183 1722
spec 5622 235 5623
spec 5618 5053 5624
subst 5594 5609 5595 5615 5625
subst 5594 5595 5538 5608 5626
+ 5537 4840
+ 5592 5395
= 5629 5616
refl 5628
law 5631
subst 5630 4840 5053 5582 5632
+ 1 5395
= 5402 5634
= 5401 1
= 5401 5439
refl 5398
law 5638
subst 5637 5213 5183 5461 5639
subst 5636 5546 5537 5555 5640
refl 5399
law 5642
subst 5635 5398 5537 5641 5643
subst 5403 5628 5591 5633 5644
subst 5403 5591 5538 5627 5645
subst 5403 5538 5404 5590 5646
subst 5403 5404 5387 5536 5647
= 5396 5634
refl 5392
law 5650
subst 5649 5391 5398 1722 5651
subst 5397 5399 5387 5648 5652
+ 5095 766
+ 5053 5654
= 1 5396
+ 5654 5053
* 137 869
+ 5658 773
+ 5659 5542
= 5660 1
+ 5053 766
+ 5095 5662
+ 5658 5550
+ 5658 1
+ 5542 5665
= 5664 5666
* 235 902
+ 5668 8
+ 5668 1
+ 5 5670
= 5669 5671
all 5672
spec 34 5095 1722
spec 5673 5053 5674
spec 5667 766 5675
+ 766 5053
+ 5095 5677
+ 773 5542
+ 5658 5679
= 5680 5665
+ 773 1
+ 1 773
= 5682 5683
spec 15 766 1722
spec 5684 5053 5685
refl 5678
law 5687
subst 5681 5677 5662 5686 5688
+ 5659 1
+ 5658 5682
= 5690 5691
+ 5668 5
+ 5693 1
= 5694 5669
all 5695
spec 23 5095 1722
spec 5696 766 5697
spec 5692 5053 5698
subst 5661 5678 5663 5689 5699
subst 5661 5663 5655 5676 5700
+ 5654 4840
+ 5659 5395
= 5703 5690
refl 5702
law 5705
subst 5704 4840 5053 5582 5706
= 5394 1
+ 766 5095
spec 5684 5095 5685
= 5394 5682
spec 5459 122 5460
refl 5391
law 5713
subst 5711 5011 5095 5712 5714
subst 5708 5709 5654 5710 5715
subst 5649 5391 5654 5716 5651
subst 5397 5702 5657 5707 5717
subst 5397 5657 5655 5701 5718
subst 5656 5392 5655 5719 5651
+ 5053 5095
+ 766 5721
+ 5542 5658
+ 773 5723
= 5724 1
+ 5053 5709
+ 773 5658
+ 5542 5727
= 5728 5550
refl 5726
law 5730
subst 5729 5709 5654 5710 5731
+ 773 5550
+ 5542 5682
= 5733 5734
+ 869 8
+ 869 1
+ 5 5737
= 5736 5738
all 5739
spec 34 766 1722
spec 5740 5053 5741
spec 5735 5095 5742
subst 5725 5726 5655 5732 5743
= 5378 5682
= 5377 1
* 773 1970
+ 17 137
* 869 5748
= 5749 1
+ 4840 5011
+ 5395 5393
= 5752 1
+ 5053 5011
+ 5542 5393
= 5755 5550
refl 5754
law 5757
subst 5756 5011 5095 5712 5758
+ 1 5393
= 5752 5760
refl 5751
law 5762
subst 5761 4840 5053 5582 5763
subst 5753 5754 5721 5759 5764
* 869 25
+ 5395 4985
= 5766 5767
spec 5478 5 5479
spec 5768 122 5769
subst 5750 5751 5721 5765 5770
= 5377 4985
spec 5032 5 5033
refl 5384
law 5774
subst 5772 145 1970 5773 5775
subst 5746 5747 5721 5771 5776
refl 5385
law 5778
subst 5745 5384 5721 5777 5779
subst 5390 5722 5655 5744 5780
subst 5390 5655 5392 5720 5781
subst 5390 5392 5387 5653 5782
mp 5388 5389 5783
intro 5784
mp 5382 5383 5785
intro 5786
mp 5376 1722 5787
intro 5788
gen 5789
mp 4978 1722 5790
intro 5791
dne 5792
mp 5365 1722 5793
intro 5794
gen 5795
mp 4981 1722 5796
intro 5797
dne 5798
mp 5357 1722 5799
intro 5800
gen 5801
mp 1151 1722 5802
intro 5803
dne 5804
mp 5349 1722 5805
intro 5806
gen 5807
mp 1154 1722 5808
intro 5809
dne 5810
intro 5811
intro 5812
gen 5813
gen 5814
gen 5815
gen 5816
mp 1177 5342 5817
intro 5818
+ 122 156
= 1180 5820
imp 5821 89
all 5822
imp 5823 89
= 1180 156
imp 5825 89
all 5826
imp 5827 89
= 1147 5
imp 5829 89
all 5830
imp 5831 89
+ 137 5
= 1147 5833
imp 5834 89
all 5835
imp 5836 89
= 1147 137
imp 5838 89
all 5839
imp 5840 89
imp 5837 5841
imp 5832 5842
= 1931 5
imp 5844 89
all 5845
imp 5846 89
= 1931 18
imp 5848 89
all 5849
imp 5850 89
= 1931 17
imp 5852 89
all 5853
imp 5854 89
imp 5851 5855
imp 5847 5856
all 5857
spec 1131 122 1722
spec 5858 17 5859
spec 5843 158 5860
= 158 158
spec 5826 5 1722
refl 158
law 5864
mp 5862 5863 5865
intro 5866
mp 5828 5861 5867
= 577 1133
spec 5822 1 1722
= 1178 1
= 1 5820
refl 1133
law 5873
subst 5872 1133 1134 1722 5874
+ 0 1178
= 1 5876
= 5876 1
+ 0 4935
spec 3 4935 1722
= 5876 2
* 1 137
= 1180 5882
spec 66 122 1722
spec 5883 1 5884
refl 1134
law 5886
subst 5881 577 4935 5885 5887
subst 5878 5879 4935 5880 5888
subst 5877 1134 4935 5889 5887
subst 5871 4935 1134 5890 5885
subst 5871 1134 1133 5875 5891
mp 5869 5870 5892
intro 5893
mp 5824 5868 5894
mp 1205 1722 5895
intro 5896
gen 5897
mp 1137 1722 5898
intro 5899
dne 5900
mp 581 1722 5901
intro 5902
gen 5903
mp 1140 1722 5904
intro 5905
dne 5906
intro 5907
gen 5908
gen 5909
mp 1144 5819 5910
intro 5911
+ 5 17
= 577 5913
imp 5914 89
all 5915
imp 5916 89
= 1180 17
imp 5918 89
all 5919
imp 5920 89
= 1180 18
imp 5922 89
all 5923
imp 5924 89
= 1180 5
imp 5926 89
all 5927
imp 5928 89
imp 5925 5929
imp 5921 5930
= 1147 17
imp 5932 89
all 5933
imp 5934 89
= 1147 18
imp 5936 89
all 5937
imp 5938 89
imp 5939 5832
imp 5935 5940
all 5941
spec 1126 17 1722
spec 5942 1 5943
spec 5931 5 5944
mp 1122 5945 1722
= 25 42
spec 15 5 1722
spec 5947 1 5948
subst 5929 8 13 5949 1722
mp 5917 5946 5950
intro 5951
intro 5952
gen 5953
gen 5954
gen 5955
mp 1132 5912 5956
intro 5957
= 1180 3176
imp 5959 89
all 5960
= 1147 122
imp 5962 89
all 5963
imp 5964 89
+ 1494 1
= 5966 137
imp 5967 89
all 5968
imp 5969 89
subst 3425 17 0 1722 3494
spec 97 137 1722
subst 5847 0 17 5971 5972
intro 5973
= 123 0
imp 5975 89
all 5976
imp 5977 89
spec 1113 17 1722
+ 1025 1
+ 0 137
= 5980 5981
imp 5982 89
all 5983
imp 5984 89
+ 5833 1
+ 0 5
= 5986 5987
imp 5988 89
all 5989
imp 5990 89
= 138 0
imp 5992 89
all 5993
imp 5994 89
imp 5991 5995
+ 729 1
= 5997 18
imp 5998 89
all 5999
imp 6000 89
= 5171 17
imp 6002 89
all 6003
imp 6004 89
imp 6001 6005
all 6006
spec 176 17 1722
spec 6007 0 6008
spec 5996 122 6009
= 5966 5981
imp 6011 89
all 6012
imp 6013 89
= 5980 1494
imp 6015 89
all 6016
imp 6017 89
+ 137 235
+ 6019 1
= 6020 2459
imp 6021 89
all 6022
imp 6023 89
+ 2459 1
= 6025 5
imp 6026 89
all 6027
imp 6028 89
= 6020 5
imp 6030 89
all 6031
imp 6032 89
imp 6029 6033
imp 6024 6034
+ 0 122
+ 235 766
+ 6037 1
= 6038 17
imp 6039 89
all 6040
imp 6041 89
= 6038 5
imp 6043 89
all 6044
imp 6045 89
imp 118 6046
imp 6042 6047
all 6048
+ 17 122
spec 135 6050 1722
spec 6049 3176 6051
spec 6035 6036 6052
= 6050 3176
= 1025 1
imp 6055 6033
spec 120 6050 1722
spec 6056 3176 6057
= 1 1494
spec 5032 17 5033
refl 3176
law 6061
subst 6059 3176 6050 6060 6062
mp 6054 6058 6063
mp 6018 6053 6064
= 138 5981
imp 6066 89
all 6067
imp 6068 89
= 6025 235
imp 6070 89
all 6071
imp 6072 89
= 5171 5
imp 6074 89
all 6075
imp 6076 89
imp 6077 6029
imp 6073 6078
+ 766 235
+ 6080 1
= 6081 17
imp 6082 89
all 6083
imp 6084 89
= 6081 5
imp 6086 89
all 6087
imp 6088 89
imp 118 6089
imp 6085 6090
all 6091
spec 135 3176 1722
spec 6092 122 6093
spec 6079 6036 6094
mp 5970 6095 1722
= 122 6036
imp 3266 6077
spec 120 122 1722
spec 6098 6036 6099
= 1 5981
spec 3 122 1722
refl 6036
law 6103
subst 6101 6036 122 6102 6104
mp 6097 6100 6105
mp 6069 6096 6106
mp 6014 6065 6107
mp 5985 6010 6108
mp 5978 5979 6109
mp 4575 5974 6110
intro 6111
+ 1145 1
= 6113 137
imp 6114 89
all 6115
imp 6116 89
= 5966 1145
imp 6118 89
all 6119
imp 6120 89
= 6025 5008
imp 6122 89
all 6123
imp 6124 89
+ 5008 1
= 6126 5
imp 6127 89
all 6128
imp 6129 89
imp 6130 6029
imp 6125 6131
spec 6092 1180 6093
spec 6132 122 6133
= 3176 1180
imp 3177 6029
spec 120 3176 1722
spec 6136 1180 6137
= 1 1145
refl 1180
law 6140
subst 6139 1180 3176 1722 6141
mp 6135 6138 6142
mp 6121 6134 6143
+ 5315 1
= 6145 137
imp 6146 89
all 6147
imp 6148 89
= 6113 5315
imp 6150 89
all 6151
imp 6152 89
* 766 122
= 6126 6154
imp 6155 89
all 6156
imp 6157 89
+ 6154 1
= 6159 5
imp 6160 89
all 6161
imp 6162 89
imp 6163 6130
imp 6158 6164
+ 5011 1
= 6166 17
imp 6167 89
all 6168
imp 6169 89
= 6166 5
imp 6171 89
all 6172
imp 6173 89
imp 118 6174
imp 6170 6175
all 6176
spec 135 1180 1722
spec 6177 1178 6178
spec 6165 122 6179
= 5171 235
imp 6181 89
all 6182
imp 6183 89
= 5439 766
imp 6185 89
all 6186
imp 6187 89
= 6126 1929
imp 6189 89
all 6190
imp 6191 89
imp 118 6192
imp 6188 6193
= 5682 773
imp 6195 89
all 6196
imp 6197 89
+ 5213 1
= 6199 4840
imp 6200 89
all 6201
imp 6202 89
imp 118 6203
imp 6198 6204
all 6205
= 5737 122
imp 6207 89
all 6208
imp 6209 89
+ 5395 1
= 6211 158
imp 6212 89
all 6213
imp 6214 89
imp 118 6215
imp 6210 6216
all 6217
all 6218
spec 167 137 1722
spec 6219 137 6220
spec 6206 1 6221
spec 6194 5 6222
spec 102 137 1722
mp 6184 6223 6224
imp 600 596
spec 216 5 1722
spec 6226 1 6227
mp 210 6228 1722
mp 214 6225 6229
mp 6153 6180 6230
= 1178 122
= 5315 1
imp 6233 6163
spec 120 1178 1722
spec 6234 122 6235
mp 6232 6236 1722
mp 6149 6231 6237
mp 6117 6144 6238
mp 5970 6112 6239
mp 5965 1722 6240
intro 6241
= 1931 137
imp 6243 89
all 6244
imp 6245 89
spec 6244 1 1722
= 4814 1494
+ 1 1929
= 6249 5031
= 1929 137
imp 6250 6251
+ 1 5213
= 6253 13
= 5213 5
imp 6254 6255
all 6256
spec 46 1147 1722
spec 6257 122 6258
spec 6252 137 6259
= 4859 1
+ 5315 1147
+ 6154 1929
= 6263 1
* 235 25
* 766 145
= 6266 1
= 6266 1931
refl 6265
law 6269
subst 6268 25 5 1722 6270
subst 6267 1145 1494 1722 6271
= 1 6266
* 766 123
+ 6154 1931
= 6274 6275
* 773 8
+ 4840 4842
= 6277 6278
all 6279
spec 74 235 1722
spec 6280 17 6281
spec 6276 1 6282
subst 6273 6265 6262 6283 6270
subst 6264 6265 1494 6272 6284
= 4859 6249
= 1 6154
refl 5315
law 6288
subst 6287 5315 137 1722 6289
refl 4814
law 6291
subst 6286 137 5315 6290 6292
subst 6261 6262 1494 6285 6293
mp 6248 6260 6294
mp 5962 6247 6295
intro 6296
mp 6246 1722 6297
intro 6298
gen 6299
mp 117 1722 6300
intro 6301
dne 6302
mp 5965 1722 6303
intro 6304
mp 210 6242 6305
intro 6306
dne 6307
mp 5965 1722 6308
intro 6309
gen 6310
mp 5961 1722 6311
intro 6312
dne 6313
mp 5921 1722 6314
intro 6315
gen 6316
mp 580 1722 6317
intro 6318
dne 6319
intro 6320
intro 6321
gen 6322
gen 6323
gen 6324
mp 1127 5958 6325
intro 6326
spec 224 1 1722
spec 223 0 6328
mp 1112 6329 1722
spec 107 1 1722
mp 107 6330 6331
intro 6332
gen 6333
mp 1114 6327 6334
intro 6335
spec 1917 1 1722
mp 685 6337 1722
mp 488 6338 1722
intro 6339
intro 6340
gen 6341
intro 6342
gen 6343
gen 6344
mp 1108 6336 6345
intro 6346
imp 1098 1071
all 6348
imp 1251 89
all 6350
imp 6351 89
ind 1098
spec 6350 0 1722
mp 521 6354 1722
intro 6355
mp 6352 6353 6356
spec 1071 1 1722
intro 6358
gen 6359
mp 6349 6357 6360
mp 1099 6347 6361
intro 6362
imp 1293 89
all 6364
imp 6365 89
imp 1071 6366
all 6367
imp 456 89
all 6369
imp 6370 89
ind 1071
spec 6369 51 1722
mp 541 6373 1722
intro 6374
mp 6371 6372 6375
imp 1831 89
all 6377
imp 6378 89
imp 2687 89
imp 1484 6380
spec 1067 5 1722
spec 6381 1 6382
mp 976 6383 1722
imp 1623 89
all 6385
imp 6386 89
spec 6385 13 1722
mp 1059 1722 1722
intro 6389
intro 6390
mp 1061 1722 6391
intro 6392
dne 6393
mp 1059 6388 6394
intro 6395
mp 6387 1722 6396
intro 6397
gen 6398
mp 1064 6384 6399
intro 6400
dne 6401
mp 6379 1722 6402
intro 6403
gen 6404
mp 1070 1722 6405
intro 6406
dne 6407
intro 6408
gen 6409
mp 6368 6376 6410
mp 1072 6363 6411
intro 6412
= 2754 1595
imp 6414 89
all 6415
imp 6416 89
+ 1600 2752
= 17 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
imp 6417 6423
imp 6424 89
imp 6425 89
imp 1592 6426
imp 6427 89
imp 6428 89
imp 383 6429
imp 6430 89
imp 6431 89
imp 366 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 1913 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
+ 122 766
s 6447
+ 6448 1
= 6449 2081
imp 6450 89
all 6451
imp 6452 89
+ 2086 6447
= 17 6454
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 6453 6459
imp 6460 89
imp 6461 89
imp 2078 6462
imp 6463 89
imp 6464 89
imp 383 6465
imp 6466 89
imp 6467 89
imp 366 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 2714 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
+ 122 773
s 6483
+ 6484 1
= 6485 2203
imp 6486 89
all 6487
imp 6488 89
+ 2208 6483
= 17 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 6489 6495
imp 6496 89
imp 6497 89
imp 2200 6498
imp 6499 89
imp 6500 89
imp 383 6501
imp 6502 89
imp 6503 89
imp 366 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 2810 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
spec 6516 1 1722
= 137 359
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 357 6524
imp 6525 89
= 137 376
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
imp 374 6531
imp 6532 89
= 773 324
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
imp 322 6538
imp 6539 89
= 773 397
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
imp 395 6545
imp 6546 89
= 773 415
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 413 6552
imp 6553 89
imp 6547 6554
imp 6540 6555
imp 1297 6556
all 6557
all 6558
all 6559
= 179 1304
imp 6561 89
all 6562
imp 6563 89
+ 1309 17
= 137 6565
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 6564 6570
imp 6571 89
imp 6572 89
imp 6560 6573
imp 6574 89
imp 6575 89
imp 6533 6576
imp 6577 89
imp 6578 89
imp 6526 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
spec 2712 17 1722
= 351 4577
imp 6586 89
all 6587
imp 6588 89
+ 4582 0
= 122 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6589 6595
imp 6596 89
* 367 17
s 6598
= 368 6599
imp 6600 89
all 6601
imp 6602 89
* 1 6599
+ 6604 51
= 122 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6603 6610
imp 6611 89
= 179 653
imp 6613 89
all 6614
imp 6615 89
* 1 653
+ 6617 17
= 766 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6616 6623
imp 6624 89
* 384 235
s 6626
= 7 6627
imp 6628 89
all 6629
imp 6630 89
* 1 6627
+ 6632 5
= 766 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6631 6638
imp 6639 89
* 407 235
s 6641
= 406 6642
imp 6643 89
all 6644
imp 6645 89
* 1 6642
+ 6647 18
= 766 6648
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 6646 6653
imp 6654 89
imp 6640 6655
imp 6625 6656
imp 980 6657
all 6658
all 6659
all 6660
imp 6661 3632
imp 6662 89
imp 6663 89
imp 6612 6664
imp 6665 89
imp 6666 89
imp 6597 6667
imp 6668 89
spec 6582 5 1722
mp 6597 1722 1722
mp 6612 1722 1722
= 3889 1333
imp 6673 89
all 6674
imp 6675 89
* 233 766
s 6677
= 429 6678
imp 6679 89
all 6680
imp 6681 89
* 1 6678
+ 6683 122
= 773 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6682 6689
imp 6690 89
* 946 766
s 6692
= 7 6693
imp 6694 89
all 6695
imp 6696 89
* 1 6693
+ 6698 5
= 773 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6697 6704
imp 6705 89
* 1263 766
s 6707
= 3925 6708
imp 6709 89
all 6710
imp 6711 89
* 1 6708
+ 6713 145
= 773 6714
imp 6715 89
all 6716
imp 6717 89
imp 6718 89
imp 6712 6719
imp 6720 89
imp 6706 6721
imp 6691 6722
imp 6676 6723
= 3944 1680
imp 6725 89
all 6726
imp 6727 89
* 236 773
s 6729
= 179 6730
imp 6731 89
all 6732
imp 6733 89
* 1 6730
+ 6735 17
= 869 6736
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
imp 6734 6741
imp 6742 89
* 1028 773
s 6744
= 7 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 5
= 869 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
* 1029 773
s 6759
= 406 6760
imp 6761 89
all 6762
imp 6763 89
* 1 6760
+ 6765 18
= 869 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6764 6771
imp 6772 89
imp 6758 6773
imp 6743 6774
imp 6728 6775
all 6776
* 256 869
s 6778
= 179 6779
imp 6780 89
all 6781
imp 6782 89
* 1 6779
+ 6784 17
= 902 6785
imp 6786 89
all 6787
imp 6788 89
imp 6789 89
imp 6783 6790
imp 6791 89
* 384 869
s 6793
= 7 6794
imp 6795 89
all 6796
imp 6797 89
* 1 6794
+ 6799 5
= 902 6800
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 6798 6805
imp 6806 89
* 407 869
s 6808
= 406 6809
imp 6810 89
all 6811
imp 6812 89
* 1 6809
+ 6814 18
= 902 6815
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
imp 6813 6820
imp 6821 89
imp 6807 6822
imp 6792 6823
imp 2157 6824
all 6825
all 6826
spec 6827 17 1722
spec 6777 5 6828
spec 6724 1 6829
= 5737 1015
imp 6831 89
all 6832
imp 6833 89
= 3889 902
imp 6835 89
all 6836
imp 6837 89
= 4051 5
imp 6839 89
all 6840
imp 6841 89
imp 6842 4068
imp 6838 6843
spec 4081 773 4083
spec 6844 937 6845
mp 980 6846 1722
spec 112 773 1722
mp 6834 6847 6848
mp 1423 6830 6849
mp 6625 6850 1722
mp 6640 6851 1722
intro 6852
intro 6853
intro 6854
gen 6855
gen 6856
gen 6857
mp 6661 1722 6858
mp 3631 6859 1722
intro 6860
mp 6663 6672 6861
intro 6862
mp 6666 6671 6863
intro 6864
mp 6669 6670 6865
intro 6866
mp 6584 6585 6867
intro 6868
mp 2714 1722 6869
= 179 1584
imp 6871 89
all 6872
imp 6873 89
imp 782 302
imp 6874 6875
all 6876
all 6877
imp 6878 89
imp 6461 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
all 6885
= 179 2070
imp 6887 89
all 6888
imp 6889 89
imp 6890 879
all 6891
all 6892
imp 6893 89
imp 2216 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
imp 911 302
imp 862 6903
all 6904
all 6905
imp 6906 89
imp 858 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
all 6915
= 1641 871
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 868 6921
imp 6922 89
imp 6923 302
imp 862 6924
all 6925
all 6926
imp 6927 89
imp 858 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
all 6936
all 6937
spec 894 17 1722
spec 6938 5 6939
spec 6916 946 6940
spec 6902 1771 6941
+ 137 773
s 6943
+ 6944 1
= 6945 2203
imp 6946 89
all 6947
imp 6948 89
+ 2208 6943
= 17 6950
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 6949 6955
imp 6956 89
imp 6957 89
imp 2200 6958
imp 6959 89
imp 6960 89
imp 383 6961
imp 6962 89
imp 6963 89
imp 366 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
+ 235 869
s 6973
+ 6974 1
= 6975 2325
imp 6976 89
all 6977
imp 6978 89
+ 2330 6973
= 17 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6979 6985
imp 6986 89
imp 6987 89
imp 2322 6988
imp 6989 89
imp 6990 89
imp 383 6991
imp 6992 89
imp 6993 89
imp 366 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
= 122 359
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
imp 357 7007
imp 7008 89
= 122 376
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 374 7014
imp 7015 89
= 766 397
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 395 7021
imp 7022 89
= 766 415
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 413 7028
imp 7029 89
imp 7023 7030
imp 4638 7031
imp 2196 7032
all 7033
all 7034
all 7035
= 122 6950
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 6949 7041
imp 7042 89
imp 7043 89
imp 7036 7044
imp 7045 89
imp 7046 89
imp 7016 7047
imp 7048 89
imp 7049 89
imp 7009 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
spec 7000 5 1722
spec 7053 1 1722
* 51 137
s 7058
= 351 7059
imp 7060 89
all 7061
imp 7062 89
* 1 7059
+ 7064 0
= 235 7065
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 7063 7070
imp 7071 89
= 351 1254
imp 7073 89
all 7074
imp 7075 89
= 351 1016
imp 7077 89
all 7078
imp 7079 89
* 51 235
s 7081
= 7 7082
imp 7083 89
all 7084
imp 7085 89
* 1 7082
+ 7087 5
= 766 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
imp 7086 7093
imp 7094 89
imp 7095 4602
imp 7080 7096
spec 6877 0 1722
spec 7097 0 7098
spec 525 1302 1722
mp 7076 7099 7100
mp 7072 7101 1722
mp 366 1722 7102
* 367 137
s 7104
= 368 7105
imp 7106 89
all 7107
imp 7108 89
* 1 7105
+ 7110 51
= 235 7111
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
imp 7109 7116
imp 7117 89
= 368 1254
imp 7119 89
all 7120
imp 7121 89
= 368 1016
imp 7123 89
all 7124
imp 7125 89
* 367 235
s 7127
= 7 7128
imp 7129 89
all 7130
imp 7131 89
* 1 7128
+ 7133 5
= 766 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 7132 7139
imp 7140 89
= 7 6599
imp 7142 89
all 7143
imp 7144 89
+ 6604 5
= 122 7146
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
imp 7145 7151
imp 7152 89
imp 7141 7153
imp 7126 7154
spec 6877 51 1722
spec 7155 51 7156
= 351 937
imp 7158 89
all 7159
imp 7160 89
= 368 6
imp 7162 89
all 7163
imp 7164 89
imp 463 7165
spec 185 51 1722
spec 7166 1302 7167
spec 525 766 1722
mp 7161 7168 7169
mp 7122 7157 7170
mp 7118 7171 1722
mp 383 1722 7172
= 17 902
imp 7174 89
* 407 773
s 7176
= 406 7177
imp 7178 89
all 7179
imp 7180 89
* 1 7177
+ 7182 18
= 869 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7181 7188
imp 7189 89
+ 407 1
= 7191 2070
imp 7192 89
all 7193
imp 7194 89
+ 1263 1
= 7196 2192
imp 7197 89
all 7198
imp 7199 89
* 1263 869
s 7201
= 7 7202
imp 7203 89
all 7204
imp 7205 89
* 1 7202
+ 7207 5
= 902 7208
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 7206 7213
imp 7214 89
* 1263 235
s 7216
= 7 7217
imp 7218 89
all 7219
imp 7220 89
* 1 7217
+ 7222 5
= 766 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7221 7228
imp 7229 89
imp 7215 7230
imp 7200 7231
= 179 2314
imp 7233 89
all 7234
imp 7235 89
* 178 902
s 7237
= 7 7238
imp 7239 89
all 7240
imp 7241 89
* 1 7238
+ 7243 5
= 1641 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7242 7249
imp 7250 89
imp 7251 782
imp 7236 7252
all 7253
spec 7254 4082 1722
spec 7232 8 7255
= 7196 6
imp 7257 89
all 7258
imp 7259 89
imp 4068 7260
spec 185 4082 1722
spec 7261 1333 7262
mp 1684 7263 1722
mp 7195 7256 7264
* 384 773
s 7266
= 7 7267
imp 7268 89
all 7269
imp 7270 89
* 1 7267
+ 7272 5
= 869 7273
imp 7274 89
all 7275
imp 7276 89
imp 7277 89
imp 7271 7278
imp 7279 89
* 256 773
s 7281
= 179 7282
imp 7283 89
all 7284
imp 7285 89
* 1 7282
+ 7287 17
= 869 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7286 7293
imp 7294 89
= 3889 2153
imp 7296 89
all 7297
imp 7298 89
* 233 869
s 7300
= 429 7301
imp 7302 89
all 7303
imp 7304 89
* 1 7301
+ 7306 122
= 902 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 7305 7312
imp 7313 89
* 946 869
s 7315
= 7 7316
imp 7317 89
all 7318
imp 7319 89
* 1 7316
+ 7321 5
= 902 7322
imp 7323 89
all 7324
imp 7325 89
imp 7326 89
imp 7320 7327
imp 7328 89
= 3925 7202
imp 7330 89
all 7331
imp 7332 89
+ 7207 145
= 902 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7333 7339
imp 7340 89
imp 7329 7341
imp 7314 7342
imp 7299 7343
= 3944 2275
imp 7345 89
all 7346
imp 7347 89
* 236 902
s 7349
= 179 7350
imp 7351 89
all 7352
imp 7353 89
* 1 7350
+ 7355 17
= 1641 7356
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
imp 7354 7361
imp 7362 89
* 1028 902
s 7364
= 7 7365
imp 7366 89
all 7367
imp 7368 89
* 1 7365
+ 7370 5
= 1641 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7369 7376
imp 7377 89
* 1029 902
s 7379
= 406 7380
imp 7381 89
all 7382
imp 7383 89
* 1 7380
+ 7385 18
= 1641 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7384 7391
imp 7392 89
imp 7378 7393
imp 7363 7394
imp 7348 7395
all 7396
* 256 1641
s 7398
= 179 7399
imp 7400 89
all 7401
imp 7402 89
* 1 7399
+ 7404 17
= 2114 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7403 7410
imp 7411 89
* 384 1641
s 7413
= 7 7414
imp 7415 89
all 7416
imp 7417 89
* 1 7414
+ 7419 5
= 2114 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7418 7425
imp 7426 89
* 407 1641
s 7428
= 406 7429
imp 7430 89
all 7431
imp 7432 89
* 1 7429
+ 7434 18
= 2114 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7433 7440
imp 7441 89
imp 7427 7442
imp 7412 7443
imp 3123 7444
all 7445
all 7446
spec 7447 17 1722
spec 7397 5 7448
spec 7344 1 7449
mp 1684 7450 1722
= 429 2070
imp 7452 89
all 7453
imp 7454 89
all 7254
s 3119
= 179 7457
imp 7458 89
all 7459
imp 7460 89
* 178 1641
s 7462
= 7 7463
imp 7464 89
all 7465
imp 7466 89
* 1 7463
+ 7468 5
= 2114 7469
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 7467 7474
imp 7475 89
imp 7476 878
imp 7461 7477
all 7478
all 7479
= 234 2192
imp 7481 89
all 7482
imp 7483 89
* 233 235
s 7485
= 7 7486
imp 7487 89
all 7488
imp 7489 89
* 1 7486
+ 7491 5
= 766 7492
imp 7493 89
all 7494
imp 7495 89
imp 7496 89
imp 7490 7497
imp 7498 89
= 7 7301
imp 7500 89
all 7501
imp 7502 89
+ 7306 5
= 902 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 89
imp 7503 7509
imp 7510 89
imp 7499 7511
imp 7484 7512
imp 7480 7513
s 3339
= 179 7515
imp 7516 89
all 7517
imp 7518 89
* 178 2114
s 7520
= 7 7521
imp 7522 89
all 7523
imp 7524 89
* 1 7521
+ 7526 5
= 2236 7527
imp 7528 89
all 7529
imp 7530 89
imp 7531 89
imp 7525 7532
imp 7533 89
imp 7534 911
imp 7519 7535
all 7536
all 7537
imp 782 7251
imp 7236 7539
imp 7538 7540
all 7541
* 178 2236
s 7543
= 7 7544
imp 7545 89
all 7546
imp 7547 89
* 1 7544
+ 7549 5
= 3080 7550
imp 7551 89
all 7552
imp 7553 89
imp 7554 89
imp 7548 7555
imp 7556 89
imp 7557 7251
imp 765 7558
all 7559
all 7560
imp 878 7476
imp 919 7562
imp 7561 7563
all 7564
all 7565
* 178 3080
s 7567
= 7 7568
imp 7569 89
all 7570
imp 7571 89
* 1 7568
+ 7573 5
= 3269 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7572 7579
imp 7580 89
= 2114 775
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 772 7586
imp 7587 89
imp 7581 7588
imp 765 7589
all 7590
all 7591
= 902 823
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 821 7597
imp 7598 89
imp 7599 7534
imp 919 7600
imp 7592 7601
all 7602
all 7603
all 7604
* 178 3269
s 7606
= 7 7607
imp 7608 89
all 7609
imp 7610 89
v n15
* 1 7607
+ 7613 5
= 7612 7614
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 7611 7619
imp 7620 89
imp 7621 782
imp 765 7622
all 7623
all 7624
imp 926 7557
imp 919 7626
imp 7625 7627
all 7628
all 7629
all 7630
all 7631
v n16
= 7633 904
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 901 7638
imp 7639 89
imp 7640 782
imp 765 7641
all 7642
all 7643
= 3269 775
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 772 7649
imp 7650 89
imp 926 7651
imp 919 7652
imp 7644 7653
all 7654
all 7655
all 7656
all 7657
all 7658
spec 935 773 1722
spec 7659 766 7660
spec 7632 137 7661
spec 7605 122 7662
spec 7566 1584 7663
spec 7542 17 7664
spec 7514 5 7665
mp 7456 7666 1722
= 429 384
imp 7668 89
all 7669
imp 7670 89
= 234 946
imp 7672 89
all 7673
imp 7674 89
= 234 5
imp 7676 89
all 7677
imp 7678 89
imp 4068 7679
imp 7675 7680
= 1529 17
imp 7682 89
all 7683
imp 7684 89
= 1529 5
imp 7686 89
all 7687
imp 7688 89
imp 118 7689
imp 7685 7690
all 7691
spec 135 178 1722
spec 7692 4082 7693
spec 7681 1584 7694
spec 112 178 1722
mp 7671 7695 7696
mp 2074 7697 1722
mp 7455 7667 7698
mp 331 7699 1722
mp 7295 7451 7700
= 3889 2192
imp 7702 89
all 7703
imp 7704 89
* 946 235
s 7706
= 7 7707
imp 7708 89
all 7709
imp 7710 89
* 1 7707
+ 7712 5
= 766 7713
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 7711 7718
imp 7719 89
imp 7720 7329
imp 7705 7721
imp 7480 7722
spec 7542 178 7664
spec 7723 1 7724
mp 7456 7725 1722
mp 2074 7726 1722
mp 404 7727 1722
mp 7280 7701 7728
mp 7190 7265 7729
intro 7730
= 429 1641
imp 7732 89
all 7733
imp 7734 89
= 3889 6
imp 7736 89
all 7737
imp 7738 89
imp 7679 7739
spec 185 178 1722
spec 7740 902 7741
= 123 1641
imp 7743 89
all 7744
imp 7745 89
imp 3480 89
imp 7747 7679
imp 815 7748
spec 220 17 1722
spec 7749 902 7750
= 429 1680
imp 7752 89
all 7753
imp 7754 89
= 234 6
imp 7756 89
all 7757
imp 7758 89
imp 7759 815
spec 591 17 1722
spec 7760 902 7761
imp 7739 7679
spec 591 178 1722
spec 7763 1333 7764
mp 2074 7765 1722
mp 7755 7762 7766
mp 7746 7751 7767
mp 7175 7768 1722
mp 7735 7742 7769
mp 1684 7731 7770
mp 422 1722 7771
intro 7772
s 3176
+ 7774 1
s 6
s 7776
* 7777 235
s 7778
= 7775 7779
imp 7780 89
all 7781
imp 7782 89
* 1 7779
+ 7784 3176
= 766 7785
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 7783 7790
imp 7791 89
subst 3425 17 902 1722 3494
s 5913
+ 7794 1
s 2192
* 7796 235
s 7797
= 7795 7798
imp 7799 89
all 7800
imp 7801 89
* 1 7798
+ 7803 5913
= 766 7804
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 7802 7809
imp 7810 89
* 1680 137
s 7812
= 179 7813
imp 7814 89
all 7815
imp 7816 89
* 1 7813
+ 7818 17
= 235 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7817 7824
imp 7825 89
= 2042 7813
imp 7827 89
all 7828
imp 7829 89
+ 7818 766
= 235 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
imp 7830 7836
imp 7837 89
* 2153 235
s 7839
= 3211 7840
imp 7841 89
all 7842
imp 7843 89
* 1 7840
+ 7845 773
= 766 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7844 7851
imp 7852 89
= 7 7840
imp 7854 89
all 7855
imp 7856 89
+ 7845 5
= 766 7858
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 7857 7863
imp 7864 89
imp 7865 3175
imp 7853 7866
* 2275 766
s 7868
= 179 7869
imp 7870 89
all 7871
imp 7872 89
* 1 7869
+ 7874 17
= 773 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7873 7880
imp 7881 89
= 7 7869
imp 7883 89
all 7884
imp 7885 89
+ 7874 5
= 773 7887
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
imp 7886 7892
imp 7893 89
imp 7894 114
imp 7882 7895
all 7896
= 7 7282
imp 7898 89
all 7899
imp 7900 89
+ 7287 5
= 869 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7901 7907
imp 7908 89
imp 7909 114
imp 7295 7910
all 7911
all 7912
= 902 324
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 322 7918
imp 7919 89
= 902 336
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 335 7925
imp 7926 89
imp 7927 114
imp 7920 7928
all 7929
all 7930
all 7931
spec 349 137 1722
spec 7932 122 7933
spec 7913 902 7934
spec 7897 235 7935
spec 7867 5 7936
* 1680 773
s 7938
= 2042 7939
imp 7940 89
all 7941
imp 7942 89
* 1 7939
+ 7944 766
= 869 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7943 7950
imp 7951 89
= 4100 2070
imp 7953 89
all 7954
imp 7955 89
= 4134 2192
imp 7957 89
all 7958
imp 7959 89
* 2153 869
s 7961
= 7 7962
imp 7963 89
all 7964
imp 7965 89
* 1 7962
+ 7967 5
= 902 7968
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7966 7973
imp 7974 89
imp 7975 7865
imp 7960 7976
spec 7254 902 1722
spec 7977 235 7978
= 4134 2153
imp 7980 89
all 7981
imp 7982 89
imp 4142 4142
imp 7983 7984
+ 2275 1
= 7986 17
imp 7987 89
all 7988
imp 7989 89
= 7986 5
imp 7991 89
all 7992
imp 7993 89
imp 118 7994
imp 7990 7995
all 7996
spec 135 1333 1722
spec 7997 1333 7998
spec 7985 1584 7999
spec 102 1333 1722
mp 4131 8000 8001
spec 112 1333 1722
mp 7956 8002 8003
mp 7956 7979 8004
mp 7952 8005 1722
mp 7838 7937 8006
* 6 235
s 8008
= 429 8009
imp 8010 89
all 8011
imp 8012 89
* 1 8009
+ 8014 122
= 766 8015
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 8013 8020
imp 8021 89
subst 8022 17 902 1722 1722
mp 7826 8007 8023
+ 773 5
s 8025
+ 8026 1
= 8027 7798
imp 8028 89
all 8029
imp 8030 89
+ 7803 8025
= 766 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8031 8037
imp 8038 89
* 2070 137
s 8040
= 7 8041
imp 8042 89
all 8043
imp 8044 89
* 1 8041
+ 8046 5
= 235 8047
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
imp 8045 8052
imp 8053 89
= 4087 8041
imp 8055 89
all 8056
imp 8057 89
+ 8046 902
= 235 8059
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 8058 8064
imp 8065 89
* 2192 235
s 8067
= 4100 8068
imp 8069 89
all 8070
imp 8071 89
* 1 8068
+ 8073 1641
= 766 8074
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
imp 8072 8079
imp 8080 89
= 7 8068
imp 8082 89
all 8083
imp 8084 89
+ 8073 5
= 766 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8085 8091
imp 8092 89
= 902 1
imp 8093 8094
imp 8081 8095
* 2314 766
s 8097
= 179 8098
imp 8099 89
all 8100
imp 8101 89
* 1 8098
+ 8103 17
= 773 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8102 8109
imp 8110 89
= 7 8098
imp 8112 89
all 8113
imp 8114 89
+ 8103 5
= 773 8116
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8115 8121
imp 8122 89
imp 8123 114
imp 8111 8124
all 8125
spec 7913 1333 7934
spec 8126 869 8127
spec 8096 1 8128
* 2070 773
s 8130
= 4087 8131
imp 8132 89
all 8133
imp 8134 89
* 1 8131
+ 8136 902
= 869 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8135 8142
imp 8143 89
+ 2070 1
= 8145 2070
imp 8146 89
all 8147
imp 8148 89
+ 2192 1
= 8150 2192
imp 8151 89
all 8152
imp 8153 89
* 2192 869
s 8155
= 7 8156
imp 8157 89
all 8158
imp 8159 89
* 1 8156
+ 8161 5
= 902 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8160 8167
imp 8168 89
imp 8169 8093
imp 8154 8170
spec 7254 1333 1722
spec 8171 869 8172
spec 102 1584 1722
mp 8149 8173 8174
mp 8144 8175 1722
mp 8066 8129 8176
* 7776 235
s 8178
= 179 8179
imp 8180 89
all 8181
imp 8182 89
* 1 8179
+ 8184 17
= 766 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8183 8190
imp 8191 89
subst 8192 17 902 1722 1722
mp 8054 8177 8193
subst 8039 869 1 8194 1722
subst 7811 235 5 8024 8195
subst 7792 902 17 7793 8196
mp 422 1722 8197
intro 8198
mp 7175 7773 8199
intro 8200
dne 8201
intro 8202
intro 8203
intro 8204
gen 8205
gen 8206
gen 8207
mp 2078 1722 8208
mp 6461 8209 1722
intro 8210
mp 6464 7173 8211
intro 8212
mp 6467 7103 8213
intro 8214
mp 6470 7057 8215
intro 8216
mp 7055 7056 8217
intro 8218
intro 8219
mp 6878 1722 1722
intro 8221
intro 8222
mp 6880 1722 8223
intro 8224
dne 8225
mp 6878 8220 8226
intro 8227
mp 6461 1722 1722
intro 8229
intro 8230
mp 6880 1722 8231
intro 8232
dne 8233
mp 6461 8228 8234
intro 8235
mp 6881 8236 1722
mp 7002 1722 8237
intro 8238
gen 8239
mp 6883 1722 8240
intro 8241
dne 8242
mp 6972 1722 8243
intro 8244
gen 8245
mp 6886 6942 8246
intro 8247
dne 8248
mp 6476 6870 8249
intro 8250
mp 6479 6519 8251
intro 8252
mp 6518 1722 8253
intro 8254
gen 8255
mp 3633 3647 8256
intro 8257
dne 8258
intro 8259
mp 961 1722 1722
intro 8261
intro 8262
mp 963 1722 8263
intro 8264
dne 8265
mp 961 8260 8266
intro 8267
mp 945 1722 1722
intro 8269
intro 8270
mp 963 1722 8271
intro 8272
dne 8273
mp 945 8268 8274
intro 8275
mp 964 1722 1722
intro 8277
intro 8278
mp 966 1722 8279
intro 8280
dne 8281
mp 964 8276 8282
intro 8283
mp 966 1722 4534
intro 8285
dne 8286
mp 383 8284 8287
intro 8288
mp 967 1722 1722
intro 8290
intro 8291
mp 969 1722 8292
intro 8293
dne 8294
mp 967 8289 8295
intro 8296
mp 969 1722 4550
intro 8298
dne 8299
mp 366 8297 8300
intro 8301
mp 970 8302 1722
mp 6482 1722 8303
intro 8304
gen 8305
mp 972 1722 8306
intro 8307
dne 8308
mp 6446 1722 8309
intro 8310
gen 8311
mp 975 1722 8312
intro 8313
dne 8314
intro 8315
gen 8316
gen 8317
mp 1068 6413 8318
intro 8319
imp 7909 89
all 8321
imp 911 89
all 8323
imp 8324 89
= 1641 295
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
imp 293 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
all 8335
spec 563 766 1722
spec 8336 235 8337
spec 8325 5 8338
= 7 653
imp 8340 89
all 8341
imp 8342 89
+ 6617 5
= 766 8344
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
imp 8343 8349
imp 8350 89
= 179 6678
imp 8352 89
all 8353
imp 8354 89
+ 6683 17
= 773 8356
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
imp 8355 8361
imp 8362 89
= 7 6678
imp 8364 89
all 8365
imp 8366 89
+ 6683 5
= 773 8368
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 8367 8373
imp 8374 89
imp 8375 114
imp 8363 8376
= 7 6730
imp 8378 89
all 8379
imp 8380 89
+ 6735 5
= 869 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8381 8387
imp 8388 89
imp 8389 114
imp 6743 8390
all 8391
= 7 6779
imp 8393 89
all 8394
imp 8395 89
+ 6784 5
= 902 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8396 8402
imp 8403 89
imp 8404 114
imp 6792 8405
all 8406
all 8407
= 1641 324
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
imp 322 8413
imp 8414 89
= 1641 336
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
imp 335 8420
imp 8421 89
imp 8422 114
imp 8415 8423
all 8424
all 8425
all 8426
spec 349 235 1722
spec 8427 137 8428
spec 8408 17 8429
spec 8392 1 8430
spec 8377 5 8431
= 429 137
imp 8433 89
all 8434
imp 8435 89
= 234 235
imp 8437 89
all 8438
imp 8439 89
imp 7511 8375
imp 8440 8441
imp 7251 878
imp 862 8443
all 8444
spec 8445 17 1722
spec 8442 1 8446
mp 8436 8447 1722
mp 7909 8448 1722
mp 8351 8432 8449
mp 6625 8450 1722
subst 7511 1 5 8451 1722
mp 7295 1722 8452
intro 8453
gen 8454
mp 8322 8339 8455
intro 8456
dne 8457
intro 8458
intro 8459
intro 8460
gen 8461
gen 8462
gen 8463
gen 8464
gen 8465
gen 8466
gen 8467
mp 936 8320 8468
intro 8469
imp 637 488
imp 463 8471
all 8472
+ 235 17
+ 8474 1
= 8475 5
imp 8476 89
all 8477
imp 8478 89
imp 8479 89
imp 8473 8480
imp 8481 89
imp 8482 89
imp 463 8483
imp 8484 89
imp 8485 89
all 8486
+ 2579 1
= 8488 5
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
imp 599 8493
imp 8494 89
imp 8495 89
imp 463 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
spec 609 123 1722
spec 8501 5 8502
= 179 773
imp 8504 89
all 8505
imp 8506 89
imp 8507 6903
all 8508
all 8509
imp 8510 89
imp 1400 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 878 830
imp 862 8520
all 8521
all 8522
imp 8523 89
all 8524
= 8 235
imp 8526 89
all 8527
imp 8528 89
imp 8529 488
imp 463 8530
all 8531
= 5439 5
imp 8533 89
all 8534
imp 8535 89
imp 911 830
imp 8507 8537
all 8538
all 8539
imp 8540 89
all 8541
imp 8542 89
imp 8536 8543
imp 8532 8544
imp 463 8545
= 5682 5
imp 8547 89
all 8548
imp 8549 89
imp 7251 830
imp 765 8551
all 8552
all 8553
imp 8554 89
all 8555
imp 8556 89
imp 8550 8557
imp 599 8558
imp 463 8559
all 8560
= 5737 5
imp 8562 89
all 8563
imp 8564 89
imp 7588 830
imp 765 8566
all 8567
all 8568
imp 8569 89
all 8570
imp 8571 89
imp 8565 8572
imp 599 8573
imp 463 8574
all 8575
all 8576
spec 843 137 1722
spec 8577 122 8578
spec 8561 17 8579
spec 8546 1 8580
mp 463 8581 1722
mp 8473 8582 1722
= 5171 8474
imp 8584 89
all 8585
imp 8586 89
= 5439 2579
imp 8588 89
all 8589
imp 8590 89
imp 8492 8536
imp 8591 8592
= 5682 17
imp 8594 89
all 8595
imp 8596 89
imp 118 8550
imp 8597 8598
all 8599
spec 135 137 1722
spec 8600 5833 8601
spec 8593 1 8602
= 5833 5833
spec 8585 5 1722
refl 5833
law 8606
mp 8604 8605 8607
intro 8608
mp 8587 8603 8609
mp 8479 8610 1722
mp 6077 8583 8611
= 179 869
imp 8613 89
all 8614
imp 8615 89
imp 7251 302
imp 8616 8617
all 8618
all 8619
imp 8620 89
imp 1541 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
all 8627
imp 8628 89
* 236 122
s 8630
= 234 8631
imp 8632 89
all 8633
imp 8634 89
* 1 8631
+ 8636 137
= 5 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8635 8642
imp 8643 89
= 7 650
imp 8645 89
all 8646
imp 8647 89
* 1 650
+ 8649 5
= 137 8650
imp 8651 89
all 8652
imp 8653 89
imp 8654 89
imp 8648 8655
imp 8656 89
= 122 8650
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 8648 8662
imp 8663 89
imp 8657 8664
imp 8507 8665
all 8666
all 8667
imp 8668 89
imp 8644 8669
imp 8670 89
imp 8671 89
all 8672
imp 8529 685
imp 463 8674
all 8675
= 8 766
imp 8677 89
all 8678
imp 8679 89
imp 8680 751
imp 463 8681
all 8682
* 1302 137
s 8684
= 179 8685
imp 8686 89
all 8687
imp 8688 89
* 1 8685
+ 8690 17
= 5 8691
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
imp 8689 8696
imp 8697 89
= 235 775
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 772 8703
imp 8704 89
imp 8705 789
imp 8616 8706
all 8707
all 8708
imp 8709 89
imp 8698 8710
imp 8711 89
imp 8712 89
all 8713
imp 8714 89
imp 596 8715
imp 8683 8716
imp 747 8717
imp 596 641
imp 463 8719
all 8720
= 5 6618
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
imp 6616 8726
imp 8727 89
= 766 871
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
imp 868 8733
imp 8734 89
= 122 871
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
imp 868 8740
imp 8741 89
imp 8735 8742
imp 765 8743
all 8744
all 8745
imp 8746 89
imp 8728 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
imp 637 8752
imp 8721 8753
imp 633 8754
all 8755
spec 805 1 1722
spec 804 5 8757
spec 8756 122 8758
spec 8718 17 8759
mp 568 8760 1722
mp 8676 8761 1722
= 8488 17
imp 8763 89
all 8764
imp 8765 89
= 123 2579
imp 8767 89
all 8768
imp 8769 89
+ 773 137
= 138 8771
imp 8772 89
all 8773
imp 8774 89
+ 8771 1
= 8776 5
imp 8777 89
all 8778
imp 8779 89
imp 8780 815
imp 8775 8781
imp 118 6077
imp 6005 8783
all 8784
spec 135 17 1722
spec 8785 8474 8786
spec 8782 5 8787
+ 17 235
= 8789 8474
spec 8768 235 1722
spec 1772 235 1773
mp 8790 8791 8792
intro 8793
mp 8770 8788 8794
mp 8766 8795 1722
mp 127 8762 8796
= 179 902
imp 8798 89
all 8799
imp 8800 89
imp 7476 302
imp 8801 8802
all 8803
all 8804
imp 8805 89
imp 2563 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
imp 8811 89
all 8812
imp 8813 89
spec 8812 1 1722
imp 911 8664
imp 8507 8816
all 8817
all 8818
imp 8819 89
imp 8644 8820
imp 8821 89
spec 8624 17 1722
mp 8644 1722 1722
= 429 869
imp 8825 89
all 8826
imp 8827 89
= 235 4340
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
imp 4339 8833
imp 8834 89
= 137 4340
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 4339 8840
imp 8841 89
imp 8835 8842
imp 8828 8843
= 235 871
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 868 8849
imp 8850 89
imp 8735 8851
imp 8801 8852
all 8853
spec 8854 5 1722
spec 8844 1 8855
mp 8507 8856 1722
= 7 3999
imp 8858 89
all 8859
imp 8860 89
+ 4004 5
= 1641 8862
imp 8863 89
all 8864
imp 8865 89
imp 8866 89
imp 8861 8867
imp 8868 89
imp 8869 8835
imp 8828 8870
imp 7476 8735
imp 8801 8872
all 8873
spec 8874 5 1722
spec 8871 1 8875
mp 8507 8876 1722
mp 911 8877 1722
mp 8657 8857 8878
intro 8879
intro 8880
gen 8881
gen 8882
mp 8819 8824 8883
intro 8884
mp 8822 8823 8885
intro 8886
mp 8626 8815 8887
intro 8888
intro 8889
mp 8668 1722 1722
intro 8891
intro 8892
mp 8670 1722 8893
intro 8894
dne 8895
mp 8668 8890 8896
intro 8897
intro 8824
intro 8899
mp 8670 1722 8900
intro 8901
dne 8902
mp 8644 8898 8903
intro 8904
mp 8671 8905 1722
mp 8814 1722 8906
intro 8907
gen 8908
mp 8673 8797 8909
intro 8910
dne 8911
mp 8629 1722 8912
intro 8913
gen 8914
mp 8525 8612 8915
intro 8916
dne 8917
intro 8918
mp 8479 1722 1722
intro 8920
intro 8921
mp 8481 1722 8922
intro 8923
dne 8924
mp 8479 8919 8925
intro 8926
mp 8473 1722 1722
intro 8928
intro 8929
mp 8481 1722 8930
intro 8931
dne 8932
mp 8473 8927 8933
intro 8934
mp 8482 1722 1722
intro 8936
intro 8937
mp 8484 1722 8938
intro 8939
dne 8940
mp 8482 8935 8941
intro 8942
mp 463 1722 1722
intro 8944
intro 8945
mp 8484 1722 8946
intro 8947
dne 8948
mp 463 8943 8949
intro 8950
mp 8485 8951 1722
mp 8519 1722 8952
intro 8953
gen 8954
mp 8487 8503 8955
intro 8956
dne 8957
gen 8958
gen 8959
gen 8960
gen 8961
mp 895 8470 8962
intro 8963
= 179 137
imp 8965 89
all 8966
imp 8967 89
imp 878 8664
imp 8968 8969
all 8970
all 8971
imp 8972 89
all 8973
imp 8974 89
imp 596 8975
all 8976
= 25 17
imp 8978 89
all 8979
imp 8980 89
spec 8976 5 1722
spec 102 5 1722
mp 8981 8982 8983
intro 8984
= 179 233
imp 8986 89
all 8987
imp 8988 89
imp 8989 8969
all 8990
all 8991
imp 8992 89
all 8993
imp 8994 89
imp 692 8995
imp 8976 8996
all 8997
= 2 17
imp 8999 89
all 9000
imp 9001 89
= 179 0
imp 9003 89
all 9004
imp 9005 89
imp 9006 831
all 9007
all 9008
imp 9009 89
all 9010
imp 9011 89
imp 9002 9012
ind 8976
= 766 8650
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 8648 9019
imp 9020 89
= 0 295
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 293 9026
imp 9027 89
imp 9021 9028
imp 9006 9029
all 9030
all 9031
spec 9010 0 1722
= 179 17
imp 9034 89
all 9035
imp 9036 89
spec 191 5 1722
= 429 0
imp 9039 89
all 9040
imp 9041 89
= 429 5
imp 9043 89
all 9044
imp 9045 89
imp 107 9046
imp 9042 9047
= 234 17
imp 9049 89
all 9050
imp 9051 89
imp 118 7679
imp 9052 9053
all 9054
spec 135 6 1722
spec 9055 0 9056
spec 9048 5 9057
mp 9006 9058 1722
spec 107 5 1722
mp 9002 9059 9060
mp 9037 9038 9061
intro 9062
dne 9063
intro 9064
intro 9065
gen 9066
gen 9067
mp 9032 9033 9068
intro 9069
intro 9070
mp 9013 9014 9071
mp 596 1722 1722
= 179 236
imp 9074 89
all 9075
imp 9076 89
imp 911 789
imp 9077 9078
all 9079
all 9080
imp 9081 89
all 9082
imp 9083 89
imp 4347 89
all 9085
imp 878 89
all 9087
imp 9088 89
= 902 295
imp 9090 89
all 9091
imp 9092 89
imp 9093 89
imp 293 9094
imp 9095 89
imp 9096 89
all 9097
imp 9098 89
all 9099
spec 563 235 1722
spec 9100 137 9101
spec 9089 5 9102
= 179 1302
imp 9104 89
all 9105
imp 9106 89
imp 7251 8742
imp 9107 9108
all 9109
all 9110
imp 9111 89
all 9112
imp 9113 89
= 179 7486
imp 9115 89
all 9116
imp 9117 89
+ 7491 17
= 5 9119
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
imp 9118 9124
imp 9125 89
imp 8851 8742
imp 862 9127
all 9128
all 9129
imp 9130 89
imp 9126 9131
imp 9132 89
imp 9133 89
all 9134
= 351 235
imp 9136 89
all 9137
imp 9138 89
imp 8529 1943
imp 463 9140
all 9141
* 236 766
s 9143
= 179 9144
imp 9145 89
all 9146
imp 9147 89
* 1 9144
+ 9149 17
= 5 9150
imp 9151 89
all 9152
imp 9153 89
imp 9154 89
imp 9148 9155
imp 9156 89
= 766 904
imp 9158 89
all 9159
imp 9160 89
imp 9161 89
imp 901 9162
imp 9163 89
= 122 904
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 901 9169
imp 9170 89
imp 9164 9171
imp 8507 9172
all 9173
all 9174
imp 9175 89
imp 9157 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 8529 9181
imp 9142 9182
imp 9139 9183
= 351 766
imp 9185 89
all 9186
imp 9187 89
= 59 773
imp 9189 89
all 9190
imp 9191 89
imp 596 9192
imp 463 9193
all 9194
= 5 7288
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
imp 7286 9200
imp 9201 89
= 773 7244
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 7242 9207
imp 9208 89
= 122 7244
imp 9210 89
all 9211
imp 9212 89
imp 9213 89
imp 7242 9214
imp 9215 89
imp 9209 9216
imp 765 9217
all 9218
all 9219
imp 9220 89
imp 9202 9221
imp 9222 89
imp 9223 89
all 9224
imp 9225 89
imp 8680 9226
imp 9195 9227
imp 9188 9228
all 9229
= 869 775
imp 9231 89
all 9232
imp 9233 89
imp 9234 89
imp 772 9235
imp 9236 89
imp 9237 789
imp 765 9238
all 9239
all 9240
imp 9241 89
imp 761 9242
imp 9243 89
imp 9244 89
all 9245
imp 9246 89
imp 596 9247
imp 754 9248
imp 747 9249
all 9250
all 9251
spec 805 5 1722
spec 9252 122 9253
spec 9230 17 9254
spec 9184 1 9255
mp 633 9256 1722
= 8 773
imp 9258 89
all 9259
imp 9260 89
imp 9261 1943
imp 463 9262
spec 9263 1 1722
mp 463 9264 1722
= 138 766
imp 9266 89
all 9267
imp 9268 89
= 25 235
imp 9270 89
all 9271
imp 9272 89
imp 6077 118
imp 9273 9274
spec 135 1 1722
spec 134 122 9276
spec 9275 235 9277
mp 637 9278 1722
mp 9269 9279 1722
mp 8680 9265 9280
intro 9281
intro 9282
gen 9283
mp 644 9257 9284
= 5682 137
imp 9286 89
all 9287
imp 9288 89
= 25 869
imp 9290 89
all 9291
imp 9292 89
imp 8565 118
imp 9293 9294
spec 134 766 9276
spec 9295 122 9296
= 7 3895
imp 9298 89
all 9299
imp 9300 89
+ 3900 5
= 869 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9301 9307
imp 9308 89
= 8 869
imp 9310 89
all 9311
imp 9312 89
imp 9309 9313
= 8 902
imp 9315 89
all 9316
imp 9317 89
imp 911 9318
all 9319
= 8 1641
imp 9321 89
all 9322
imp 9323 89
imp 8332 9324
all 9325
all 9326
spec 810 766 1722
spec 9327 235 9328
spec 9320 17 9329
spec 9314 1 9330
mp 4347 9331 1722
mp 9261 9297 9332
mp 9289 9333 1722
mp 637 9285 9334
= 179 937
imp 9336 89
all 9337
imp 9338 89
imp 7476 9171
imp 9339 9340
all 9341
all 9342
imp 9343 89
all 9344
imp 9345 89
spec 9344 1 1722
= 5 235
imp 9348 89
= 429 773
imp 9350 89
all 9351
imp 9352 89
= 766 8397
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 8396 9358
imp 9359 89
= 137 8397
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 8396 9365
imp 9366 89
imp 9360 9367
imp 9353 9368
= 235 7244
imp 9370 89
all 9371
imp 9372 89
imp 9373 89
imp 7242 9374
imp 9375 89
imp 9209 9376
imp 8616 9377
all 9378
spec 9379 5 1722
spec 9369 1 9380
mp 862 9381 1722
= 7 7399
imp 9383 89
all 9384
imp 9385 89
+ 7404 5
= 2114 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9386 9392
imp 9393 89
imp 9394 9360
imp 9353 9395
imp 7534 9209
imp 8616 9397
all 9398
spec 9399 5 1722
spec 9396 1 9400
mp 862 9401 1722
mp 7251 9402 1722
mp 8851 9382 9403
intro 9404
= 25 766
imp 9406 89
all 9407
imp 9408 89
imp 2930 89
imp 9410 9046
imp 131 9411
spec 220 5 1722
spec 9412 235 9413
= 429 6
imp 9415 89
all 9416
imp 9417 89
imp 9418 131
spec 591 5 1722
spec 9419 235 9420
mp 9107 9421 1722
mp 9409 9414 9422
mp 9349 9423 1722
mp 862 9405 9424
mp 8742 1722 9425
intro 9426
* 6 869
s 9428
= 179 9429
imp 9430 89
all 9431
imp 9432 89
* 1 9429
+ 9434 17
= 137 9435
imp 9436 89
all 9437
imp 9438 89
imp 9439 89
imp 9433 9440
imp 9441 89
subst 1987 5 235 1722 2367
* 1302 902
s 9444
= 7 9445
imp 9446 89
all 9447
imp 9448 89
* 1 9445
+ 9450 5
= 1641 9451
imp 9452 89
all 9453
imp 9454 89
imp 9455 89
imp 9449 9456
imp 9457 89
* 937 869
s 9459
= 7 9460
imp 9461 89
all 9462
imp 9463 89
* 1 9460
+ 9465 5
= 137 9466
imp 9467 89
all 9468
imp 9469 89
imp 9470 89
imp 9464 9471
imp 9472 89
= 234 9445
imp 9474 89
all 9475
imp 9476 89
+ 9450 137
= 1641 9478
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 9477 9483
imp 9484 89
* 937 1641
s 9486
= 1529 9487
imp 9488 89
all 9489
imp 9490 89
* 1 9487
+ 9492 235
= 2114 9493
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
imp 9491 9498
imp 9499 89
= 7 9487
imp 9501 89
all 9502
imp 9503 89
+ 9492 5
= 2114 9505
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 9504 9510
imp 9511 89
imp 9512 3266
imp 9500 9513
* 1015 2114
s 9515
= 179 9516
imp 9517 89
all 9518
imp 9519 89
* 1 9516
+ 9521 17
= 2236 9522
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 9520 9527
imp 9528 89
= 7 9516
imp 9530 89
all 9531
imp 9532 89
+ 9521 5
= 2236 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 9533 9539
imp 9540 89
imp 9541 114
imp 9529 9542
all 9543
* 256 2236
s 9545
= 179 9546
imp 9547 89
all 9548
imp 9549 89
* 1 9546
+ 9551 17
= 3080 9552
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 9550 9557
imp 9558 89
= 7 9546
imp 9560 89
all 9561
imp 9562 89
+ 9551 5
= 3080 9564
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 9563 9569
imp 9570 89
imp 9571 114
imp 9559 9572
all 9573
all 9574
= 3269 324
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 322 9580
imp 9581 89
= 3269 336
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
imp 335 9587
imp 9588 89
imp 9589 114
imp 9582 9590
all 9591
all 9592
all 9593
spec 349 902 1722
spec 9594 869 9595
spec 9575 235 9596
spec 9544 122 9597
spec 9514 1 9598
mp 9485 9599 1722
mp 9458 9600 1722
subst 9473 122 1 9601 1722
intro 9602
* 6 1641
s 9604
= 179 9605
imp 9606 89
all 9607
imp 9608 89
* 1 9605
+ 9610 17
= 2114 9611
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 9609 9616
imp 9617 89
= 1 766
refl 235
law 9620
subst 9619 235 5 9443 9621
subst 9618 5 235 9622 1722
mp 9458 9603 9623
subst 9442 235 5 9443 9624
mp 8742 1722 9625
intro 9626
mp 9349 9427 9627
intro 9628
dne 9629
intro 9630
intro 9631
gen 9632
gen 9633
mp 9111 9347 9634
intro 9635
intro 9636
mp 9130 1722 1722
intro 9638
intro 9639
mp 9132 1722 9640
intro 9641
dne 9642
mp 9130 9637 9643
intro 9644
mp 9126 1722 1722
intro 9646
intro 9647
mp 9132 1722 9648
intro 9649
dne 9650
mp 9126 9645 9651
intro 9652
mp 9133 9653 1722
mp 9346 1722 9654
intro 9655
gen 9656
mp 9135 9335 9657
intro 9658
dne 9659
mp 9114 1722 9660
intro 9661
gen 9662
mp 9086 9103 9663
intro 9664
dne 9665
mp 9084 1722 9666
intro 9667
gen 9668
mp 8974 9073 9669
intro 9670
dne 9671
intro 9672
= 25 178
imp 9674 89
all 9675
imp 9676 89
imp 196 118
imp 9677 9678
spec 134 203 9276
spec 9679 17 9680
spec 112 1 1722
mp 112 9681 9682
mp 692 9683 1722
mp 596 9673 9684
intro 9685
intro 9686
gen 9687
mp 8998 9072 9688
mp 8977 8985 9689
intro 9690
intro 9691
intro 9692
gen 9693
gen 9694
gen 9695
gen 9696
mp 844 8964 9697
intro 9698
mp 299 1722 1722
intro 9700
intro 9701
mp 301 1722 9702
intro 9703
dne 9704
+ 5 294
= 9706 137
spec 9271 294 1722
* 5 318
+ 17 9709
= 9710 1
subst 3178 137 295 1722 3180
spec 5947 294 5948
subst 9711 295 137 9712 9713
mp 9707 9708 9714
intro 9715
mp 9273 1722 9716
intro 9717
gen 9718
mp 298 9705 9719
intro 9720
dne 9721
intro 9722
gen 9723
gen 9724
gen 9725
gen 9726
mp 811 9699 9727
intro 9728
= 7 137
imp 9730 89
all 9731
imp 9732 89
* 8009 1
* 7486 17
s 9735
= 9734 9736
imp 9737 89
all 9738
imp 9739 89
imp 9733 9740
all 9741
imp 9742 89
all 9743
imp 214 641
imp 463 9745
all 9746
* 6 766
s 9748
* 9749 1
* 3812 17
s 9751
= 9750 9752
imp 9753 89
all 9754
imp 9755 89
imp 692 9756
all 9757
imp 9758 89
all 9759
imp 9760 89
imp 9747 9761
imp 633 9762
spec 709 17 1722
spec 9763 5 9764
mp 747 9765 1722
mp 754 9766 1722
= 429 7486
imp 9768 89
all 9769
imp 9770 89
+ 7491 122
= 5 9772
imp 9773 89
all 9774
imp 9775 89
imp 9776 89
imp 9771 9777
imp 9778 89
imp 878 8742
imp 862 9780
all 9781
all 9782
imp 9783 89
imp 9779 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
* 318 5
s 9790
* 317 235
+ 9792 17
* 9791 9793
+ 235 9794
= 9795 324
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 322 9800
imp 9801 89
* 9144 122
s 9803
* 9143 773
+ 9805 137
* 9804 9806
+ 773 9807
= 9808 775
imp 9809 89
all 9810
imp 9811 89
imp 9812 89
imp 772 9813
imp 9814 89
imp 782 9815
imp 765 9816
all 9817
all 9818
imp 9819 89
imp 9802 9820
imp 9821 89
s 303
* 288 137
+ 9824 5
* 9823 9825
+ 137 9826
spec 9787 9827 1722
= 25 317
imp 9829 89
all 9830
imp 9831 89
imp 131 9418
spec 185 5 1722
spec 9833 288 9834
= 138 317
imp 9836 89
all 9837
imp 9838 89
= 25 137
imp 9840 89
all 9841
imp 9842 89
= 123 235
imp 9844 89
all 9845
imp 9846 89
imp 6077 131
imp 9847 9848
= 138 17
imp 9850 89
all 9851
imp 9852 89
imp 118 815
imp 9853 9854
all 9855
spec 135 5 1722
spec 9856 122 9857
spec 9849 288 9858
mp 9843 9859 1722
+ 7058 1
= 9861 317
imp 9862 89
all 9863
imp 9864 89
= 138 7058
imp 9866 89
all 9867
imp 9868 89
= 5171 7081
imp 9870 89
all 9871
imp 9872 89
+ 7081 1
= 9874 5
imp 9875 89
all 9876
imp 9877 89
imp 9878 6077
imp 9873 9879
= 5439 17
imp 9881 89
all 9882
imp 9883 89
imp 118 8536
imp 9884 9885
all 9886
spec 135 122 1722
spec 9887 3781 9888
spec 9880 288 9889
= 122 3781
spec 6098 3781 6099
= 1 7058
spec 56 122 1722
refl 3781
law 9895
subst 9893 3781 122 9894 9896
mp 9891 9892 9897
mp 9869 9890 9898
= 138 137
imp 9900 89
all 9901
imp 9902 89
= 351 256
imp 9904 89
all 9905
imp 9906 89
= 351 233
imp 9908 89
all 9909
imp 9910 89
= 9874 241
imp 9912 89
all 9913
imp 9914 89
imp 6077 9915
imp 9911 9916
= 351 236
imp 9918 89
all 9919
imp 9920 89
+ 4576 1
= 9922 985
imp 9923 89
all 9924
imp 9925 89
imp 118 9926
imp 9921 9927
all 9928
= 9922 158
imp 9930 89
all 9931
imp 9932 89
imp 118 9933
imp 747 9934
all 9935
all 9936
spec 167 51 1722
spec 9937 178 9938
spec 9929 122 9939
spec 9917 122 9940
spec 525 17 1722
mp 9907 9941 9942
spec 102 122 1722
mp 9903 9943 9944
mp 9865 9899 9945
mp 9839 9860 9946
mp 9832 9835 9947
mp 322 1722 9948
* 1 9825
+ 9950 137
* 9951 289
+ 9952 5
= 9827 9953
spec 9797 9951 1722
s 724
* 9956 9793
+ 235 9957
* 1 9793
+ 9959 235
* 9960 318
+ 9961 17
= 9958 9962
* 7486 1
s 9964
* 7485 766
+ 9966 5
* 9965 9967
+ 766 9968
* 1 9967
+ 9970 766
* 9971 7486
+ 9972 5
= 9969 9973
all 9974
* 9144 1
s 9976
* 9143 17
+ 9978 5
* 9977 9979
+ 17 9980
* 1 9979
+ 9982 17
* 9983 9144
+ 9984 5
= 9981 9985
all 9986
all 9987
spec 722 288 1722
spec 9988 137 9989
spec 9975 5 9990
spec 9963 1 9991
mp 9954 9955 9992
intro 9993
mp 9799 9949 9994
intro 9995
mp 9802 1722 9996
* 768 1
= 9998 9807
imp 9999 89
all 10000
imp 10001 89
* 7282 1
= 10003 5
imp 10004 89
all 10005
imp 10006 89
+ 869 5
= 10008 7288
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 7286 10013
imp 10014 89
imp 10007 10015
imp 7295 10016
+ 9966 122
* 9736 10018
= 179 7301
imp 10020 89
all 10021
imp 10022 89
+ 7306 17
= 902 10024
imp 10025 89
all 10026
imp 10027 89
imp 10028 89
imp 10023 10029
imp 10030 89
* 7301 1
= 10032 5
imp 10033 89
all 10034
imp 10035 89
+ 902 5
= 10037 10024
imp 10038 89
all 10039
imp 10040 89
imp 10041 89
imp 10023 10042
imp 10043 89
imp 10036 10044
imp 10031 10045
all 10046
* 3999 1
= 10048 5
imp 10049 89
all 10050
imp 10051 89
+ 1641 5
= 10053 4005
imp 10054 89
all 10055
imp 10056 89
imp 10057 89
imp 4003 10058
imp 10059 89
imp 10052 10060
imp 4012 10061
all 10062
all 10063
= 2114 324
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
imp 322 10069
imp 10070 89
+ 2114 5
= 10072 324
imp 10073 89
all 10074
imp 10075 89
imp 10076 89
imp 322 10077
imp 10078 89
imp 728 10079
imp 10071 10080
all 10081
all 10082
all 10083
spec 742 766 1722
spec 10084 235 10085
spec 10064 5 10086
spec 10047 1 10087
spec 10017 10019 10088
mp 782 10089 1722
= 9998 9804
imp 10091 89
all 10092
imp 10093 89
* 1302 773
s 10095
* 10096 137
s 10097
= 10003 10098
imp 10099 89
all 10100
imp 10101 89
* 10098 5
= 10003 10103
imp 10104 89
all 10105
imp 10106 89
imp 10102 10107
= 10032 17
imp 10109 89
all 10110
imp 10111 89
= 10032 69
imp 10113 89
all 10114
imp 10115 89
imp 10112 10116
all 10117
spec 588 8009 1722
spec 10118 9736 10119
spec 10108 10018 10120
= 7 766
imp 10122 89
all 10123
imp 10124 89
* 6 773
s 10126
* 10127 1
= 10128 10098
imp 10129 89
all 10130
imp 10131 89
imp 10125 10132
spec 10133 5 1722
mp 765 10134 1722
mp 10094 10121 10135
mp 10002 10090 10136
intro 10137
intro 10138
gen 10139
gen 10140
mp 9819 9997 10141
intro 10142
mp 9822 9828 10143
intro 10144
mp 9789 1722 10145
intro 10146
gen 10147
mp 9744 9767 10148
intro 10149
dne 10150
intro 10151
intro 10152
intro 10153
gen 10154
gen 10155
gen 10156
gen 10157
mp 806 9729 10158
intro 10159
mp 322 1722 1722
intro 10161
intro 10162
mp 330 1722 10163
intro 10164
dne 10165
mp 322 1722 10166
mp 328 1722 1722
intro 10168
intro 10169
mp 330 1722 10170
intro 10171
dne 10172
+ 766 17
= 10174 9772
imp 10175 89
all 10176
imp 10177 89
= 9964 17
imp 10179 89
all 10180
+ 773 122
+ 9149 137
= 10182 10183
imp 10184 89
all 10185
imp 10186 89
* 8 7486
+ 10188 122
= 10174 10189
spec 10185 8 1722
* 18 9144
+ 10192 137
= 1771 10193
* 5 7486
+ 10195 122
= 1 773
refl 766
law 10198
subst 10197 766 10196 1722 10199
* 17 9144
+ 10201 137
+ 10202 1
= 10203 10193
* 9144 5
= 1 10205
refl 9964
law 10207
subst 10206 9964 17 1722 10208
subst 3425 17 9964 10209 3494
+ 10202 10205
= 10211 1
* 137 235
* 1 10213
* 1 235
* 5 10213
* 5 235
+ 10217 122
+ 10216 10218
+ 5 10219
+ 10215 10220
+ 10214 10221
+ 1 10222
= 1 10193
= 10193 1
+ 10216 10217
+ 5 10226
+ 10215 10227
+ 10214 10228
+ 1 10229
+ 10230 122
* 235 766
* 5 10232
* 17 10232
+ 10234 5023
+ 17 10235
+ 5181 10236
+ 10233 10237
+ 5 10238
+ 10239 137
= 10240 1
+ 10229 122
+ 1 10242
+ 10238 137
+ 5 10244
= 10245 8
= 10244 1
+ 10228 122
+ 10214 10248
+ 10237 137
+ 10233 10250
+ 10233 1
= 10251 10252
= 10250 1
+ 10227 122
+ 10215 10255
+ 10236 137
+ 5181 10257
+ 5181 1
= 10258 10259
= 10257 1
+ 10226 122
+ 5 10262
+ 10235 137
+ 17 10264
= 10265 25
+ 10235 1
+ 5023 1
+ 10234 10268
= 10267 10269
* 766 773
* 122 10271
+ 10272 5
+ 10273 1
+ 10272 8
= 10274 10275
all 10276
spec 23 10216 1722
spec 10277 10217 10278
spec 10270 122 10279
refl 10263
law 10281
subst 10266 10262 10219 10280 10282
+ 10236 1
+ 17 10267
= 10284 10285
+ 122 8
= 169 10287
all 10288
spec 23 5 1722
spec 10289 10226 10290
spec 10286 122 10291
subst 10261 10263 10220 10283 10292
refl 10256
law 10294
subst 10260 10255 10220 10293 10295
+ 10237 1
+ 5181 10284
= 10297 10298
+ 5183 5
+ 10300 1
+ 5183 8
= 10301 10302
all 10303
spec 23 10215 1722
spec 10304 10227 10305
spec 10299 122 10306
subst 10254 10256 10221 10296 10307
refl 10249
law 10309
subst 10253 10248 10221 10308 10310
+ 10238 1
+ 10233 10297
= 10312 10313
* 17 10271
+ 10315 5
+ 10316 1
+ 10315 8
= 10317 10318
all 10319
spec 23 10214 1722
spec 10320 10228 10321
spec 10314 122 10322
subst 10247 10249 10222 10311 10323
refl 10243
law 10325
subst 10246 10242 10222 10324 10326
+ 10239 1
+ 5 10312
= 10328 10329
spec 23 1 1722
spec 22 10229 10331
spec 10330 122 10332
subst 10241 10243 10223 10327 10333
= 10193 5031
= 10192 1
+ 10213 235
+ 51 10337
* 13 10338
+ 10232 766
+ 51 10340
* 5913 10341
= 10342 1
+ 10214 10215
+ 1 10344
+ 10345 10227
+ 10233 5181
+ 5 10347
+ 10348 10236
= 10349 1
+ 10344 10227
+ 1 10351
+ 10347 10236
+ 5 10353
= 10354 8
+ 10347 1
+ 10233 10259
= 10356 10357
spec 10320 10215 10321
spec 10358 10227 10359
refl 10352
law 10361
subst 10355 10351 10229 10360 10362
+ 10348 1
+ 5 10356
= 10364 10365
spec 22 10344 10331
spec 10366 10227 10367
subst 10350 10352 10230 10363 10368
* 1 10338
* 5 10338
+ 10370 10371
* 5 10341
* 17 10341
+ 10373 10374
= 10375 1
+ 10345 10371
+ 10348 10374
= 10378 10364
= 10374 1
* 5 51
* 5 10337
+ 10381 10382
* 17 10340
+ 1963 10384
= 10385 1
+ 5 10382
+ 17 10384
= 10388 25
+ 10232 1
* 17 10390
+ 10234 70
= 10391 10392
* 122 8
+ 158 577
= 10394 10395
all 10396
spec 74 5 1722
spec 10397 10213 10398
spec 10393 235 10399
refl 10387
law 10401
subst 10389 10382 10226 10400 10402
+ 1 10384
= 10385 10404
spec 53 5 1722
refl 10383
law 10407
subst 10405 10381 5 10406 10408
subst 10386 10387 10227 10403 10409
* 17 351
+ 1963 70
= 10411 10412
spec 10397 51 10398
spec 10413 10337 10414
subst 10380 10383 10227 10410 10415
refl 10377
law 10417
subst 10379 10371 10227 10416 10418
+ 1 10374
= 10375 10420
= 10373 1
* 1 10337
+ 52 10423
* 5 10340
+ 10381 10425
= 10426 1
+ 1 10423
+ 5 10425
= 10429 8
* 5 10390
+ 10233 59
= 10431 10432
spec 74 1 1722
spec 73 10213 10434
spec 10433 235 10435
refl 10428
law 10437
subst 10430 10423 10344 10436 10438
+ 1 10425
= 10426 10440
spec 53 1 1722
refl 10424
law 10443
subst 10441 52 1 10442 10444
subst 10427 10428 10345 10439 10445
* 5 351
+ 10381 59
= 10447 10448
spec 73 51 10434
spec 10449 10337 10450
subst 10422 10424 10345 10446 10451
refl 10372
law 10453
subst 10421 10370 10345 10452 10454
subst 10376 10377 10346 10419 10455
* 5913 1
+ 59 70
= 10457 10458
spec 80 1 1722
spec 79 5 10460
spec 10459 10338 10461
subst 10343 10372 10346 10456 10462
subst 10343 10346 10230 10369 10463
* 13 7486
* 5913 9144
= 10466 10457
= 9144 1
+ 10337 51
+ 10340 51
= 10470 1
+ 51 235
+ 10213 10472
+ 10232 351
+ 51 10390
= 10474 10475
+ 10271 8
+ 10271 1
+ 5 10478
= 10477 10479
all 10480
spec 34 10213 1722
spec 10481 51 10482
spec 10476 235 10483
+ 235 51
+ 10213 10485
+ 766 51
+ 10232 10487
= 10488 10390
spec 5553 51 5554
refl 10486
law 10491
subst 10489 10485 10472 10490 10492
+ 10340 1
+ 10232 5439
= 10494 10495
+ 10271 5
+ 10497 1
= 10498 10477
all 10499
spec 23 10213 1722
spec 10500 235 10501
spec 10496 51 10502
subst 10471 10486 10473 10493 10503
subst 10471 10473 10338 10484 10504
s 10337
= 1 10470
+ 10337 0
s 10508
+ 10340 0
s 10510
= 10511 203
add0 10337
law 10513
refl 10509
law 10515
subst 10512 10508 10337 10514 10516
addS 10337 0
law 10518
subst 10471 10509 10506 10517 10519
refl 10469
law 10521
subst 10507 10469 10506 10520 10522
= 9144 203
= 9143 1
+ 51 137
* 10526 235
* 10472 766
= 10528 1
+ 235 10213
spec 5553 10213 5554
+ 7081 10213
* 51 766
+ 10533 10232
+ 1 10232
= 10534 10535
spec 56 235 1722
refl 10532
law 10538
subst 10536 7081 235 10537 10539
* 10472 1
+ 55 1147
= 10541 10542
+ 51 5
* 10544 1
+ 55 59
= 10545 10546
all 10547
spec 80 51 1722
spec 10548 137 10549
spec 10543 235 10550
subst 10529 10532 10530 10540 10551
subst 10529 10530 10337 10531 10552
= 9143 5051
= 236 1
+ 137 51
spec 5173 51 5174
= 1 10485
= 10485 1
+ 137 0
s 10560
+ 235 0
s 10562
= 10563 203
add0 137
law 10565
refl 10561
law 10567
subst 10564 10560 137 10566 10568
addS 137 0
law 10570
subst 10559 10561 233 10569 10571
refl 10556
law 10573
subst 10558 10556 233 10572 10574
subst 10555 10556 10526 10557 10575
refl 7485
law 10577
subst 10554 233 10526 10576 10578
subst 10525 10527 10337 10553 10579
refl 7486
law 10581
subst 10524 7485 10337 10580 10582
subst 10468 10506 10469 10523 10583
subst 10468 10469 10338 10505 10584
refl 10465
law 10586
subst 10467 7486 10338 10585 10587
= 10192 9149
refl 10188
law 10590
subst 10589 8 13 5949 10591
subst 10336 10465 10339 10588 10592
subst 10336 10339 10230 10464 10593
refl 10189
law 10595
subst 10335 10188 10230 10594 10596
subst 10225 10231 10223 10334 10597
subst 10224 10189 10223 10598 10596
+ 10220 10345
+ 5023 137
+ 10234 10601
+ 17 10602
+ 10603 10348
= 10604 1
+ 10215 10219
+ 10214 10606
+ 1 10607
+ 5 10608
+ 5181 10602
+ 10233 10610
+ 5 10611
+ 17 10612
= 10613 1
+ 5 10607
+ 1 10615
+ 17 10611
+ 5 10617
= 10618 8
= 10617 1
+ 5 10606
+ 10214 10621
+ 17 10610
+ 10233 10623
= 10624 10252
+ 17 10259
+ 5181 25
= 10626 10627
+ 5 123
= 10287 10629
all 10630
spec 34 5 1722
spec 10631 10215 10632
spec 10628 10219 10633
refl 10622
law 10635
subst 10625 10621 10221 10634 10636
+ 17 10252
+ 10233 25
= 10638 10639
spec 10631 10214 10632
spec 10640 10606 10641
subst 10620 10622 10222 10637 10642
refl 10616
law 10644
subst 10619 10615 10222 10643 10645
spec 10631 1 10632
spec 32 10607 10647
subst 10614 10616 10223 10646 10648
+ 10219 10345
+ 5 10650
+ 10602 10348
+ 17 10652
= 10653 25
= 10652 1
+ 10215 10218
+ 10214 10656
+ 1 10657
+ 10216 10658
+ 5181 10601
+ 10233 10660
+ 5 10661
+ 10234 10662
= 10663 1
+ 10216 10657
+ 1 10665
+ 10234 10661
+ 5 10667
= 10668 8
= 10667 1
+ 10216 10656
+ 10214 10671
+ 10234 10660
+ 10233 10673
= 10674 10252
+ 10234 10259
+ 10234 1
+ 5181 10677
= 10676 10678
+ 10272 1
+ 5 10680
= 10275 10681
all 10682
spec 34 10216 1722
spec 10683 10215 10684
spec 10679 10218 10685
refl 10672
law 10687
subst 10675 10671 10606 10686 10688
+ 10234 10252
+ 10233 10677
= 10690 10691
spec 10683 10214 10684
spec 10692 10656 10693
subst 10670 10672 10607 10689 10694
refl 10666
law 10696
subst 10669 10665 10607 10695 10697
+ 10234 8
+ 5 10677
= 10699 10700
spec 10683 1 10684
spec 10701 10657 10702
subst 10664 10666 10608 10698 10703
+ 10218 10345
+ 10216 10705
+ 10601 10348
+ 10234 10707
= 10708 10677
= 10707 1
+ 10215 122
+ 10214 10711
+ 1 10712
+ 10217 10713
+ 5181 137
+ 10233 10715
+ 5 10716
+ 5023 10717
= 10718 1
+ 10217 10712
+ 1 10720
+ 5023 10716
+ 5 10722
= 10723 8
= 10722 1
+ 10217 10711
+ 10214 10726
+ 5023 10715
+ 10233 10728
= 10729 10252
+ 5023 10259
+ 5181 10268
= 10731 10732
+ 5095 8
+ 5095 1
+ 5 10735
= 10734 10736
all 10737
spec 34 10217 1722
spec 10738 10215 10739
spec 10733 122 10740
refl 10727
law 10742
subst 10730 10726 10656 10741 10743
+ 5023 10252
+ 10233 10268
= 10745 10746
spec 10738 10214 10739
spec 10747 10711 10748
subst 10725 10727 10657 10744 10749
refl 10721
law 10751
subst 10724 10720 10657 10750 10752
+ 5023 8
+ 5 10268
= 10754 10755
spec 10738 1 10739
spec 10756 10712 10757
subst 10719 10721 10658 10753 10758
+ 122 10345
+ 10217 10760
+ 137 10348
+ 5023 10762
= 10763 10268
= 10762 1
+ 122 10344
+ 1 10766
+ 137 10347
+ 5 10768
= 10769 8
= 10768 1
+ 122 10215
+ 10214 10772
+ 137 5181
+ 10233 10774
= 10775 10252
spec 5032 10215 5033
refl 10773
law 10778
subst 10776 10772 10711 10777 10779
+ 137 10252
+ 10233 138
= 10781 10782
+ 235 8
+ 5 5171
= 10784 10785
all 10786
spec 34 122 1722
spec 10787 10214 10788
spec 10783 10215 10789
subst 10771 10773 10712 10780 10790
refl 10767
law 10792
subst 10770 10766 10712 10791 10793
+ 137 8
+ 5 138
= 10795 10796
spec 10787 1 10788
spec 10797 10344 10798
subst 10765 10767 10713 10794 10799
refl 10761
law 10801
subst 10764 10760 10713 10800 10802
+ 10601 1
+ 5023 138
= 10804 10805
+ 5095 5
+ 10807 1
= 10808 10734
all 10809
spec 23 10217 1722
spec 10810 122 10811
spec 10806 10345 10812
subst 10710 10761 10714 10803 10813
subst 10710 10714 10658 10759 10814
refl 10706
law 10816
subst 10709 10705 10658 10815 10817
+ 10602 1
+ 10234 10804
= 10819 10820
spec 10277 10218 10278
spec 10821 10345 10822
subst 10655 10706 10659 10818 10823
subst 10655 10659 10608 10704 10824
refl 10651
law 10826
subst 10654 10650 10608 10825 10827
+ 10603 1
+ 17 10819
= 10829 10830
spec 10289 10219 10290
spec 10831 10345 10832
subst 10605 10651 10609 10828 10833
subst 10605 10609 10223 10649 10834
+ 10220 9964
+ 10603 10205
= 10837 10829
= 10205 1
* 10338 1
* 10341 5
= 10841 1
* 10337 1
+ 55 10843
* 10340 5
+ 352 10845
= 10846 1
+ 1 10843
+ 5 10845
= 10849 8
= 10845 1
* 10213 1
+ 10852 1147
* 10232 5
+ 10854 1929
= 10855 1
+ 10214 1147
+ 10233 1929
= 10858 10252
= 1931 5051
spec 66 235 1722
spec 10860 1 10861
refl 10857
law 10863
subst 10859 1147 10215 10862 10864
= 10855 6249
= 10854 1
* 137 10215
* 235 5181
= 10869 1
* 5882 235
* 10217 1
* 5 1147
= 10872 10873
spec 85 137 5057
spec 10874 235 10875
* 1180 235
* 1145 766
= 10878 5051
= 1147 10215
spec 66 137 1722
spec 10880 1 10881
refl 10877
law 10883
subst 10879 1180 5882 10882 10884
= 1 10878
* 1145 1
* 235 59
= 10887 10888
* 1929 1
* 766 59
= 10890 10891
all 10892
spec 86 137 1722
spec 10893 1 10894
spec 10889 235 10895
subst 10886 10877 10868 10896 10884
subst 10870 10877 10871 10885 10897
subst 10870 10871 10214 10876 10898
* 137 1147
* 235 1929
= 10901 1147
refl 10900
law 10903
subst 10902 1147 10215 10862 10904
* 10232 1
* 235 1931
= 10906 10907
spec 10893 235 10894
spec 10908 1 10909
subst 10867 10900 10868 10905 10910
subst 10867 10868 10214 10899 10911
refl 10853
law 10913
subst 10866 10852 10214 10912 10914
subst 10856 10857 10344 10865 10915
* 10340 1
+ 10906 1931
= 10917 10918
* 10497 1
* 10271 1
+ 10921 59
= 10920 10922
all 10923
spec 80 10213 1722
spec 10924 235 10925
spec 10919 1 10926
subst 10851 10853 10344 10916 10927
refl 10848
law 10929
subst 10850 10843 10344 10928 10930
+ 1 10845
= 10846 10932
spec 56 1 1722
refl 10844
law 10935
subst 10933 55 1 10934 10936
subst 10847 10848 10345 10931 10937
* 10341 1
+ 55 10917
= 10939 10940
spec 10548 10337 10549
spec 10941 1 10942
subst 10842 10844 10345 10938 10943
= 10205 64
subst 10945 7486 10338 10585 10208
subst 10839 10840 10345 10944 10946
refl 10836
law 10948
subst 10838 9964 10345 10947 10949
+ 1 10205
= 10211 10951
= 10202 1
= 10202 5031
= 10201 1
= 10201 70
refl 10195
law 10957
subst 10956 7486 10338 10585 10958
subst 10955 10371 10227 10416 10959
refl 10196
law 10961
subst 10954 10195 10227 10960 10962
subst 10953 10255 10220 10293 10963
+ 10196 9964
refl 10965
law 10966
subst 10952 10196 10220 10964 10967
subst 10212 10836 10600 10950 10968
subst 10212 10600 10223 10835 10969
subst 10212 10223 10189 10599 10970
subst 10204 9964 17 10210 10971
subst 10194 10196 766 10200 10972
mp 10190 10191 10973
intro 10974
mp 10187 1722 10975
intro 10976
gen 10977
mp 10181 1722 10978
intro 10979
dne 10980
mp 10178 1722 10981
intro 10982
gen 10983
mp 327 10173 10984
intro 10985
dne 10986
mp 733 10167 10987
intro 10988
intro 10989
intro 10990
gen 10991
gen 10992
gen 10993
gen 10994
gen 10995
mp 743 10160 10996
intro 10997
* 137 122
+ 10999 17
* 845 11000
+ 122 11001
= 11002 1
* 1 5038
* 1 5188
* 122 122
* 17 11006
* 1 11007
+ 17 5188
+ 5 11009
+ 11008 11010
+ 11005 11011
+ 11004 11012
+ 64 11013
* 5 11000
+ 11015 122
* 11016 233
+ 11017 17
= 1 11018
= 11018 1
+ 11008 11009
+ 11005 11021
+ 11004 11022
+ 64 11023
+ 11024 5
* 17 137
* 5 11026
* 122 137
* 5 11028
* 137 137
* 122 11030
* 5 11031
+ 122 11028
+ 11032 11033
+ 11029 11034
+ 11027 11035
+ 5186 11036
+ 11037 17
= 11038 1
+ 11023 5
+ 64 11040
+ 11036 17
+ 5186 11042
+ 5186 1
= 11043 11044
= 11042 1
+ 11022 5
+ 11004 11047
+ 11035 17
+ 11027 11049
+ 11027 1
= 11050 11051
= 11049 1
+ 11021 5
+ 11005 11054
+ 11034 17
+ 11029 11056
+ 11029 1
= 11057 11058
= 11056 1
+ 11009 5
+ 11008 11061
+ 11033 17
+ 11032 11063
+ 11032 1
= 11064 11065
= 11063 1
+ 5 5188
+ 17 11068
+ 122 25
+ 17 123
= 11070 11071
all 10797
spec 34 17 1722
spec 11073 5 11074
spec 11072 5188 11075
+ 5188 5
+ 17 11077
+ 11028 17
+ 122 11079
= 11080 123
+ 11028 1
+ 1 11028
= 11082 11083
spec 15 5188 1722
spec 11084 5 11085
refl 11078
law 11087
subst 11081 11077 11068 11086 11088
+ 11033 1
+ 122 11082
= 11090 11091
= 5986 10795
all 11093
spec 23 17 1722
spec 11094 5188 11095
spec 11092 5 11096
subst 11067 11078 11069 11089 11097
subst 11067 11069 11010 11076 11098
refl 11062
law 11100
subst 11066 11061 11010 11099 11101
+ 11034 1
+ 11032 11090
= 11103 11104
* 235 235
* 137 11106
* 17 11107
+ 11108 5
+ 11109 1
+ 11108 8
= 11110 11111
all 11112
spec 23 11008 1722
spec 11113 11009 11114
spec 11105 5 11115
subst 11060 11062 11011 11102 11116
refl 11055
law 11118
subst 11059 11054 11011 11117 11119
+ 11035 1
+ 11029 11103
= 11121 11122
* 17 10213
+ 11124 5
+ 11125 1
+ 11124 8
= 11126 11127
all 11128
spec 23 11005 1722
spec 11129 11021 11130
spec 11123 5 11131
subst 11053 11055 11012 11120 11132
refl 11048
law 11134
subst 11052 11047 11012 11133 11135
+ 11036 1
+ 11027 11121
= 11137 11138
* 122 235
* 17 11140
+ 11141 5
+ 11142 1
+ 11141 8
= 11143 11144
all 11145
spec 23 11004 1722
spec 11146 11022 11147
spec 11139 5 11148
subst 11046 11048 11013 11136 11149
refl 11041
law 11151
subst 11045 11040 11013 11150 11152
+ 11037 1
+ 5186 11137
= 11154 11155
+ 11077 1
+ 5188 8
= 11157 11158
all 11159
spec 23 64 1722
spec 11160 11023 11161
spec 11156 5 11162
subst 11039 11041 11014 11153 11163
= 11018 42
= 11017 1
+ 11005 17
+ 64 11167
+ 51 122
* 11168 11169
+ 11029 122
+ 5186 11171
* 11172 10526
= 11173 1
+ 64 11004
+ 11175 11022
+ 5186 11027
+ 11177 1
+ 5186 11051
= 11178 11179
spec 11160 11004 11161
spec 11180 11022 11181
* 64 11169
* 11167 11169
+ 11183 11184
* 5186 10526
* 11171 10526
+ 11186 11187
= 11188 1
+ 11175 11184
+ 11177 11187
= 11191 11178
= 11187 1
+ 11005 11008
+ 11194 11009
+ 11029 11032
+ 11196 1
+ 11029 11065
= 11197 11198
spec 11129 11008 11130
spec 11199 11009 11200
* 11005 11169
* 17 11169
+ 11202 11203
* 11029 10526
* 122 10526
+ 11205 11206
= 11207 1
+ 11194 11203
+ 11196 11206
= 11210 11197
= 11206 1
+ 1963 5188
+ 1955 11028
= 11214 11083
refl 11213
law 11216
subst 11215 1963 17 2371 11217
* 122 351
+ 1955 577
= 11219 11220
* 137 8
+ 1178 1180
= 11222 11223
all 11224
spec 74 17 1722
spec 11225 51 11226
spec 11221 122 11227
subst 11212 11213 11009 11218 11228
refl 11209
law 11230
subst 11211 11203 11009 11229 11231
+ 1 11206
= 11207 11233
= 11205 1
* 11005 51
* 11005 122
+ 11236 11237
* 11029 51
* 11029 137
+ 11239 11240
= 11241 1
+ 11005 11237
+ 11029 11240
= 11244 11058
= 11240 1
* 5188 122
* 1 11247
* 11028 137
* 5 11249
= 11250 59
* 11028 1
* 122 1180
= 11252 11253
spec 5120 122 5121
spec 11254 122 11255
refl 11248
law 11257
subst 11251 11247 11007 11256 11258
* 11029 1
* 5 11252
= 11260 11261
spec 85 5188 5057
spec 11262 122 11263
subst 11246 11248 11008 11259 11264
refl 11243
law 11266
subst 11245 11237 11008 11265 11267
+ 1 11240
= 11241 11269
spec 53 11005 1722
refl 11238
law 11272
subst 11270 11236 11005 11271 11273
subst 11242 11243 11194 11268 11274
* 11029 351
+ 11239 11260
= 11276 11277
* 11124 8
* 11124 5
* 11124 1
+ 11280 11281
= 11279 11282
all 11283
spec 74 11005 1722
spec 11284 51 11285
spec 11278 122 11286
subst 11235 11238 11194 11275 11287
refl 11204
law 11289
subst 11234 11202 11194 11288 11290
subst 11208 11209 11195 11232 11291
* 11171 1
+ 11260 577
= 11293 11294
* 11125 1
+ 11281 59
= 11296 11297
all 11298
spec 80 11005 1722
spec 11299 17 11300
spec 11295 11169 11301
subst 11193 11204 11195 11292 11302
subst 11193 11195 11022 11201 11303
refl 11190
law 11305
subst 11192 11184 11022 11304 11306
+ 1 11187
= 11188 11308
= 11186 1
* 64 51
* 64 122
+ 11311 11312
* 5186 51
* 5186 137
+ 11314 11315
= 11316 1
+ 64 11312
+ 5186 11315
= 11319 11044
* 5186 1
* 5 70
= 11321 11322
spec 85 5 5057
spec 11323 122 11324
refl 11318
law 11326
subst 11320 11312 11004 11325 11327
+ 1 11315
= 11316 11329
spec 53 64 1722
refl 11313
law 11332
subst 11330 11311 64 11331 11333
subst 11317 11318 11175 11328 11334
* 5186 351
+ 11314 11321
= 11336 11337
* 5188 8
* 5188 5
+ 11340 5189
= 11339 11341
all 11342
spec 74 64 1722
spec 11343 51 11344
spec 11338 122 11345
subst 11310 11313 11175 11335 11346
refl 11185
law 11348
subst 11309 11183 11175 11347 11349
subst 11189 11190 11176 11307 11350
* 11172 1
+ 11321 11293
= 11352 11353
* 11077 1
+ 5189 59
= 11355 11356
all 11357
spec 80 64 1722
spec 11358 11167 11359
spec 11354 11169 11360
subst 11174 11185 11176 11351 11361
subst 11174 11176 11024 11182 11362
* 11168 256
* 11172 233
= 11365 11352
= 233 1
spec 5032 51 5033
= 1 10556
= 10556 1
= 10561 203
add0 122
law 11372
refl 1779
law 11374
subst 11371 1778 122 11373 11375
addS 122 0
law 11377
subst 11370 1779 256 11376 11378
refl 1766
law 11380
subst 11369 1766 256 11379 11381
subst 11367 1766 11169 11368 11382
refl 11364
law 11384
subst 11366 256 11169 11383 11385
* 1 233
= 11017 11387
= 11016 1
+ 64 11005
+ 11390 17
+ 5186 11029
+ 11392 1
+ 5186 11058
= 11393 11394
spec 11160 11005 11161
spec 11395 17 11396
= 11016 1771
= 11015 1
* 1 11068
* 5 25
+ 5186 59
= 11401 11402
spec 73 5 10434
spec 11403 5188 11404
= 11015 59
= 11000 1
= 11000 42
spec 5883 17 5884
refl 712
law 11410
subst 11408 622 5188 11409 11411
subst 11407 11077 11068 11086 11412
refl 715
law 11414
subst 11406 712 11068 11413 11415
subst 11399 11400 11390 11405 11416
refl 716
law 11418
subst 11398 715 11390 11417 11419
subst 11389 11391 11168 11397 11420
refl 717
law 11422
subst 11388 716 11168 11421 11423
subst 11166 11364 11170 11386 11424
subst 11166 11170 11024 11363 11425
refl 718
law 11427
subst 11165 717 11024 11426 11428
subst 11020 11025 11014 11164 11429
subst 11019 718 11014 11430 11428
+ 11008 11068
+ 11005 11432
+ 11004 11433
+ 64 11434
+ 17 11435
+ 17 11028
+ 11032 11437
+ 11029 11438
+ 11027 11439
+ 5186 11440
+ 122 11441
= 11442 1
+ 17 11434
+ 64 11444
+ 122 11440
+ 5186 11446
= 11447 11044
= 11446 1
+ 17 11433
+ 11004 11450
+ 122 11439
+ 11027 11452
= 11453 11051
= 11452 1
+ 17 11432
+ 11005 11456
+ 122 11438
+ 11029 11458
= 11459 11058
= 11458 1
+ 11008 11069
+ 122 11437
+ 11032 11463
= 11464 11065
refl 11462
law 11466
subst 11465 11069 11010 11076 11467
+ 122 11065
+ 11032 123
= 11469 11470
spec 11073 11008 11074
spec 11471 11068 11472
subst 11461 11462 11011 11468 11473
refl 11457
law 11475
subst 11460 11456 11011 11474 11476
+ 122 11058
+ 11029 123
= 11478 11479
spec 11073 11005 11074
spec 11480 11432 11481
subst 11455 11457 11012 11477 11482
refl 11451
law 11484
subst 11454 11450 11012 11483 11485
+ 122 11051
+ 11027 123
= 11487 11488
spec 11073 11004 11074
spec 11489 11433 11490
subst 11449 11451 11013 11486 11491
refl 11445
law 11493
subst 11448 11444 11013 11492 11494
+ 122 11044
+ 5186 123
= 11496 11497
spec 11073 64 11074
spec 11498 11434 11499
subst 11443 11445 11014 11495 11500
= 11002 123
= 11001 1
+ 1 4935
+ 51 11504
* 11505 11068
* 5 137
+ 5 11507
+ 51 11508
* 11509 11437
= 11510 1
+ 11004 11194
+ 64 11512
+ 11068 11513
+ 11027 11196
+ 5186 11515
+ 11437 11516
= 11517 1
+ 11008 5188
+ 11005 11519
+ 11004 11520
+ 64 11521
+ 5 11522
+ 11032 11028
+ 11029 11524
+ 11027 11525
+ 5186 11526
+ 17 11527
= 11528 1
+ 5 11521
+ 64 11530
+ 17 11526
+ 5186 11532
= 11533 11044
= 11532 1
+ 5 11520
+ 11004 11536
+ 17 11525
+ 11027 11538
= 11539 11051
= 11538 1
+ 5 11519
+ 11005 11542
+ 17 11524
+ 11029 11544
= 11545 11058
+ 17 11065
+ 11032 25
= 11547 11548
spec 10631 11008 10632
spec 11549 5188 11550
refl 11543
law 11552
subst 11546 11542 11432 11551 11553
+ 17 11058
+ 11029 25
= 11555 11556
spec 10631 11005 10632
spec 11557 11519 11558
subst 11541 11543 11433 11554 11559
refl 11537
law 11561
subst 11540 11536 11433 11560 11562
+ 17 11051
+ 11027 25
= 11564 11565
spec 10631 11004 10632
spec 11566 11520 11567
subst 11535 11537 11434 11563 11568
refl 11531
law 11570
subst 11534 11530 11434 11569 11571
+ 17 11044
+ 5186 25
= 11573 11574
spec 10631 64 10632
spec 11575 11521 11576
subst 11529 11531 11435 11572 11577
+ 5188 11513
+ 5 11579
+ 11028 11516
+ 17 11581
= 11582 25
= 11581 1
+ 5188 11512
+ 64 11585
+ 11028 11515
+ 5186 11587
= 11588 11044
= 11587 1
+ 5188 11194
+ 11004 11591
+ 11028 11196
+ 11027 11593
= 11594 11051
= 11593 1
+ 5188 11008
+ 11005 11597
+ 11028 11032
+ 11029 11599
= 11600 11058
spec 11084 11008 11085
refl 11598
law 11603
subst 11601 11597 11519 11602 11604
+ 11028 11058
+ 11029 11082
= 11606 11607
+ 10213 8
+ 10213 1
+ 5 11610
= 11609 11611
all 11612
spec 34 5188 1722
spec 11613 11005 11614
spec 11608 11008 11615
subst 11596 11598 11520 11605 11616
refl 11592
law 11618
subst 11595 11591 11520 11617 11619
+ 11028 11051
+ 11027 11082
= 11621 11622
spec 11613 11004 11614
spec 11623 11194 11624
subst 11590 11592 11521 11620 11625
refl 11586
law 11627
subst 11589 11585 11521 11626 11628
+ 11028 11044
+ 5186 11082
= 11630 11631
spec 11613 64 11614
spec 11632 11512 11633
subst 11584 11586 11522 11629 11634
refl 11580
law 11636
subst 11583 11579 11522 11635 11637
+ 11437 1
+ 17 11082
= 11639 11640
spec 10289 5188 10290
spec 11641 11513 11642
subst 11518 11580 11523 11638 11643
subst 11518 11523 11435 11578 11644
* 51 11068
* 11504 11068
+ 11646 11647
* 51 11437
* 11508 11437
+ 11649 11650
= 11651 1
+ 11068 11647
+ 11437 11650
= 11654 11639
= 11650 1
+ 11004 11008
+ 11390 11657
+ 11027 11032
+ 11392 11659
= 11660 1
+ 11005 11657
+ 64 11662
+ 11029 11659
+ 5186 11664
= 11665 11044
+ 11029 11051
+ 11027 11058
= 11667 11668
+ 11124 1
+ 5 11670
= 11127 11671
all 11672
spec 34 11005 1722
spec 11673 11004 11674
spec 11669 11008 11675
refl 11663
law 11677
subst 11666 11662 11512 11676 11678
spec 11395 11657 11396
subst 11661 11663 11513 11679 11680
* 4935 11068
+ 11400 11682
* 5 11437
* 11507 11437
+ 11684 11685
= 11686 1
+ 11390 11682
+ 11392 11685
= 11689 11393
= 11685 1
* 4935 5
* 4935 5188
+ 11692 11693
* 11507 17
* 11507 11028
+ 11695 11696
= 11697 1
+ 11004 11693
+ 11027 11696
= 11700 11051
= 11696 1
* 122 5188
* 1 11703
* 137 11028
* 5 11705
= 11706 59
= 11705 1
* 622 122
* 10999 137
= 11710 5882
refl 11709
law 11712
subst 11711 622 5188 11409 11713
= 1 11710
* 10999 1
* 137 577
= 11716 11717
all 10889
spec 86 122 1722
spec 11719 17 11720
spec 11718 122 11721
subst 11715 11709 11703 11722 11713
subst 11708 11709 11247 11714 11723
subst 11708 11247 11007 11256 11724
refl 11704
law 11726
subst 11707 11703 11007 11725 11727
* 11507 1
* 5 1180
= 11729 11730
spec 85 122 5057
spec 11731 5188 11732
subst 11702 11704 11008 11728 11733
refl 11699
law 11735
subst 11701 11693 11008 11734 11736
+ 1 11696
= 11697 11738
= 11695 1
* 1 158
* 5 156
= 11742 59
spec 5883 5 5884
refl 11741
law 11745
subst 11743 158 5038 11744 11746
spec 11731 5 11732
subst 11740 11741 11004 11747 11748
refl 11694
law 11750
subst 11739 11692 11004 11749 11751
subst 11698 11699 11657 11737 11752
* 11507 25
+ 11695 11729
= 11754 11755
* 17 235
* 11757 8
* 11757 5
* 11757 1
+ 11759 11760
= 11758 11761
all 11762
spec 74 4935 1722
spec 11763 5 11764
spec 11756 5188 11765
subst 11691 11694 11657 11753 11766
refl 11688
law 11768
subst 11690 11682 11657 11767 11769
+ 1 11685
= 11686 11771
refl 11683
law 11773
subst 11772 11400 11390 11405 11774
subst 11687 11688 11658 11770 11775
* 11508 1
+ 59 11729
= 11777 11778
spec 79 4935 10460
spec 11779 11068 11780
subst 11656 11683 11658 11776 11781
subst 11656 11658 11513 11681 11782
refl 11653
law 11784
subst 11655 11647 11513 11783 11785
+ 1 11650
= 11651 11787
= 11649 1
* 51 5188
+ 352 11790
* 51 11028
+ 4576 11792
= 11793 1
+ 5 11790
+ 17 11792
= 11796 25
spec 56 5188 1722
refl 11795
law 11799
subst 11797 11790 5188 11798 11800
+ 1 11792
= 11793 11802
spec 56 5 1722
refl 11791
law 11805
subst 11803 352 5 11804 11806
subst 11794 11795 11068 11801 11807
* 51 25
+ 4576 55
= 11809 11810
* 51 8
+ 352 55
= 11812 11813
all 11814
spec 74 51 1722
spec 11815 5 11816
spec 11811 5188 11817
subst 11789 11791 11068 11808 11818
refl 11648
law 11820
subst 11788 11646 11068 11819 11821
subst 11652 11653 11514 11786 11822
* 11509 1
+ 55 11777
= 11824 11825
spec 10548 11504 10549
spec 11826 11068 11827
subst 11511 11648 11514 11823 11828
subst 11511 11514 11435 11645 11829
* 11505 712
* 11509 11000
= 11832 11824
refl 11831
law 11834
subst 11833 712 11068 11413 11835
* 1 11000
= 11001 11837
= 845 1
+ 11504 51
+ 11508 51
= 11841 1
+ 51 4935
+ 1 11843
+ 5 351
+ 51 8
= 11845 11846
spec 34 1 1722
spec 33 51 11848
spec 11847 4935 11849
+ 4935 51
+ 1 11851
+ 11507 51
+ 5 11853
= 11854 8
+ 11507 1
+ 1 11507
= 11856 11857
spec 15 4935 1722
spec 11858 51 11859
refl 11852
law 11861
subst 11855 11851 11843 11860 11862
+ 11508 1
+ 5 11856
= 11864 11865
spec 22 4935 10331
spec 11866 51 11867
subst 11842 11852 11844 11863 11868
subst 11842 11844 11505 11850 11869
s 11504
= 1 11841
+ 11504 0
s 11873
+ 11508 0
s 11875
= 11876 203
add0 11504
law 11878
refl 11874
law 11880
subst 11877 11873 11504 11879 11881
addS 11504 0
law 11883
subst 11842 11874 11871 11882 11884
refl 11840
law 11886
subst 11872 11840 11871 11885 11887
= 845 203
= 241 1
* 11169 1
* 10526 5
= 11892 1
+ 55 577
+ 352 1178
= 11895 1
+ 1 577
+ 5 1178
= 11898 8
refl 11897
law 11900
subst 11899 577 4935 5885 11901
+ 1 1178
= 11895 11903
refl 11894
law 11905
subst 11904 55 1 10934 11906
subst 11896 11897 11504 11902 11907
* 10526 1
+ 55 1180
= 11909 11910
spec 10548 122 10549
spec 11911 1 11912
subst 11893 11894 11504 11908 11913
= 241 64
refl 261
law 11916
subst 11915 256 11169 11383 11917
subst 11890 11891 11504 11914 11918
refl 711
law 11920
subst 11889 261 11504 11919 11921
subst 11839 11871 11840 11888 11922
subst 11839 11840 11505 11870 11923
refl 713
law 11925
subst 11838 711 11505 11924 11926
subst 11503 11831 11506 11836 11927
subst 11503 11506 11435 11830 11928
refl 714
law 11930
subst 11502 713 11435 11929 11931
subst 11003 11436 11014 11501 11932
subst 11003 11014 718 11431 11933
gen 11934
gen 11935
gen 11936
gen 11937
mp 723 10998 11938
intro 11939
imp 692 9740
all 11941
imp 11942 89
all 11943
imp 11944 89
imp 214 11945
all 11946
spec 11946 1 1722
spec 102 1 1722
mp 102 11948 11949
intro 11950
imp 273 9740
all 11952
imp 11953 89
all 11954
imp 11955 89
imp 229 11956
imp 11946 11957
all 11958
= 7 0
imp 11960 89
all 11961
imp 11962 89
imp 11963 701
all 11964
imp 11965 89
all 11966
imp 11967 89
imp 107 11968
ind 11946
* 6 122
s 11971
* 11972 1
* 289 0
s 11974
= 11973 11975
imp 11976 89
all 11977
imp 11978 89
imp 11963 11979
all 11980
spec 11966 0 1722
spec 191 1 1722
imp 107 196
imp 9006 11984
= 429 17
imp 11986 89
all 11987
imp 11988 89
imp 118 9046
imp 11989 11990
all 11991
spec 135 203 1722
spec 11992 0 11993
spec 11985 1 11994
mp 11963 11995 1722
mp 107 11996 6331
mp 190 11983 11997
intro 11998
dne 11999
intro 12000
gen 12001
mp 11981 11982 12002
intro 12003
intro 12004
mp 11969 11970 12005
spec 9679 5 9680
mp 112 12007 9682
mp 229 12008 1722
mp 214 1722 12009
= 7 233
imp 12011 89
all 12012
imp 12013 89
* 9144 17
s 12015
= 9750 12016
imp 12017 89
all 12018
imp 12019 89
imp 12014 12020
all 12021
imp 12022 89
all 12023
imp 12024 89
* 653 5
= 12026 9965
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
all 12031
= 123 122
imp 12033 89
all 12034
imp 12035 89
* 768 5
= 12037 9977
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 9733 12044
imp 9903 12045
imp 9142 12046
imp 9139 12047
imp 8680 9192
imp 463 12049
all 12050
* 864 5
s 10003
= 12052 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
imp 229 12060
imp 9273 12061
imp 12051 12062
imp 9188 12063
all 12064
= 351 773
imp 12066 89
all 12067
imp 12068 89
= 59 869
imp 12070 89
all 12071
imp 12072 89
imp 637 12073
imp 463 12074
all 12075
* 897 5
* 6779 1
s 12078
= 12077 12079
imp 12080 89
all 12081
imp 12082 89
imp 12083 89
all 12084
imp 12085 89
imp 229 12086
imp 648 12087
imp 12076 12088
imp 12069 12089
all 12090
all 12091
spec 669 122 1722
spec 12092 17 12093
spec 12065 17 12094
spec 12048 5 12095
mp 633 12096 1722
mp 644 12097 1722
spec 102 17 1722
mp 12036 12098 12099
mp 919 12100 1722
= 7 236
imp 12102 89
all 12103
imp 12104 89
* 10096 17
s 12106
= 10128 12107
imp 12108 89
all 12109
imp 12110 89
imp 12105 12111
all 12112
imp 12113 89
all 12114
imp 12115 89
= 7 1302
imp 12117 89
all 12118
imp 12119 89
* 9429 1
* 9460 17
s 12122
= 12121 12123
imp 12124 89
all 12125
imp 12126 89
imp 12120 12127
all 12128
imp 12129 89
all 12130
imp 12131 89
* 137 12107
+ 12133 17
* 10096 12134
s 12135
= 10128 12136
imp 12137 89
all 12138
imp 12139 89
imp 12105 12140
all 12141
* 17 9965
+ 12143 1
spec 12130 12144 1722
* 897 1
= 12146 5
imp 12147 89
all 12148
imp 12149 89
s 10205
* 9804 12151
* 122 12151
+ 12153 5
* 9144 12154
s 12155
= 1 12136
* 10096 1
s 12158
* 137 12159
+ 12160 1
* 10096 12161
s 12162
* 10098 12159
= 12163 12164
* 9460 1
s 12166
* 5 12167
+ 12168 1
* 9460 12169
s 12170
* 9460 5
s 12172
* 12173 12167
= 12171 12174
all 12175
spec 680 9144 1722
spec 12176 122 12177
spec 12165 5 12178
refl 12156
law 12180
subst 12157 12156 12152 12179 12181
imp 3183 89
* 10098 12107
= 10128 12184
imp 12185 89
all 12186
imp 12187 89
* 9460 235
s 12189
= 12146 12190
imp 12191 89
all 12192
imp 12193 89
* 12190 5
= 12146 12195
imp 12196 89
all 12197
imp 12198 89
imp 12194 12199
= 10048 17
imp 12201 89
all 12202
imp 12203 89
= 10048 69
imp 12205 89
all 12206
imp 12207 89
imp 12204 12208
all 12209
* 203 766
s 12211
spec 588 12212 1722
spec 12210 9804 12213
spec 12200 12151 12214
= 7 235
imp 12216 89
all 12217
imp 12218 89
= 12121 12190
imp 12220 89
all 12221
imp 12222 89
imp 10125 12223
spec 12224 1 1722
spec 220 1 1722
spec 219 137 12226
spec 591 1 1722
spec 590 137 12228
mp 12105 12229 1722
mp 8529 12227 12230
mp 12183 12231 1722
mp 12219 12225 12232
mp 10132 12215 12233
mp 12188 1722 12234
intro 12235
* 9460 122
s 12237
* 12190 12238
= 12121 12239
imp 12240 89
all 12241
imp 12242 89
subst 1870 1 137 1722 1874
* 1302 869
s 12245
* 12246 1
= 12247 5
imp 12248 89
all 12249
imp 12250 89
* 12151 9804
= 1 12184
* 10098 1
* 1 10098
= 12254 12255
spec 66 9804 1722
spec 12256 12151 12257
refl 12152
law 12259
subst 12253 12152 12252 12258 12260
* 6730 1
= 12262 12107
imp 12263 89
all 12264
imp 12265 89
= 12247 12238
imp 12267 89
all 12268
imp 12269 89
* 12238 5
= 12247 12271
imp 12272 89
all 12273
imp 12274 89
imp 12270 12275
* 937 902
s 12277
* 12278 1
= 12279 17
imp 12280 89
all 12281
imp 12282 89
= 12279 69
imp 12284 89
all 12285
imp 12286 89
imp 12283 12287
all 12288
spec 588 6678 1722
spec 12289 12151 12290
spec 12276 9804 12291
* 6678 17
= 12293 12151
spec 12264 17 1722
mp 12294 12295 1722
intro 12296
mp 12266 12292 12297
subst 12251 12252 12152 12261 12298
subst 12243 137 1 12244 12299
mp 12188 1722 12300
intro 12301
mp 12183 12236 12302
intro 12303
dne 12304
subst 12150 12152 12156 12182 12305
intro 12306
gen 12307
mp 12142 12145 12308
intro 12309
mp 12132 1722 12310
intro 12311
gen 12312
mp 12029 1722 12313
intro 12314
dne 12315
mp 12116 1722 12316
intro 12317
gen 12318
mp 12032 12101 12319
intro 12320
dne 12321
mp 12025 1722 12322
intro 12323
gen 12324
mp 11944 12010 12325
intro 12326
dne 12327
intro 12328
intro 12329
gen 12330
mp 11959 12006 12331
mp 11947 11951 12332
intro 12333
intro 12334
gen 12335
gen 12336
mp 710 11940 12337
intro 12338
s 158
* 17 12340
+ 12341 5
* 122 12342
s 12343
= 12344 1
* 17 17
* 5 12346
* 1 12347
+ 4928 5186
+ 12348 12349
+ 51 12350
s 622
* 12352 12340
= 1 12353
= 12353 1
+ 51 5186
+ 51 4928
* 12356 12357
+ 51 5188
+ 51 5038
* 12359 12360
= 12361 1
+ 12348 5186
+ 12357 12363
* 5 11007
+ 12365 5188
+ 12360 12366
= 12367 1
+ 4928 12363
+ 51 12369
+ 5038 12366
+ 51 12371
= 12372 351
+ 12365 1
+ 5038 12374
+ 5038 1
+ 12365 12376
= 12375 12377
+ 11026 8
+ 11026 1
+ 5 12380
= 12379 12381
all 12382
spec 34 4928 1722
spec 12383 12348 12384
spec 12378 5186 12385
refl 12370
law 12387
subst 12373 12369 12350 12386 12388
+ 12360 1
+ 51 12376
= 12390 12391
+ 10544 1
= 12393 11846
all 12394
spec 23 51 1722
spec 12395 4928 12396
spec 12392 12363 12397
subst 12368 12370 12351 12389 12398
* 51 12357
* 5186 12357
+ 12400 12401
* 51 12360
* 5188 12360
+ 12403 12404
= 12405 1
+ 12357 12401
+ 12360 12404
= 12408 12390
= 12404 1
+ 5186 12348
+ 5188 1
+ 1 5188
= 12412 12413
spec 15 5186 1722
spec 12414 12348 12415
* 5186 4928
+ 11314 12417
* 5188 51
* 5188 5038
+ 12419 12420
= 12421 1
+ 5186 12417
+ 5188 12420
= 12424 12412
= 12420 1
* 1 12346
* 5 12427
* 5 11006
* 17 12429
= 12430 1
* 64 12346
spec 11323 12346 11324
* 59 12346
* 69 11006
* 1 11006
= 12435 12436
= 70 4928
spec 66 5 1722
spec 12438 1 12439
refl 12434
law 12441
subst 12437 59 64 12440 12442
= 1 12435
spec 5192 1 5193
spec 84 12346 12445
subst 12444 12434 12428 12446 12442
subst 12431 12434 12432 12443 12447
subst 12431 12432 12348 12433 12448
* 17 4928
* 5 12450
* 122 5038
* 17 12452
= 12453 70
= 12452 1
* 4928 17
spec 5104 17 5105
* 70 17
* 158 122
= 12459 4935
refl 12458
law 12461
subst 12460 70 4928 4938 12462
= 1 12459
spec 5116 17 5122
subst 12464 12458 12450 12465 12462
subst 12455 12458 12456 12463 12466
subst 12455 12456 12427 12457 12467
refl 12451
law 12469
subst 12454 12450 12427 12468 12470
spec 5191 4928 5194
subst 12426 12451 12428 12471 12472
subst 12426 12428 12348 12449 12473
refl 12423
law 12475
subst 12425 12417 12348 12474 12476
+ 1 12420
= 12421 12478
spec 53 5186 1722
refl 12418
law 12481
subst 12479 11314 5186 12480 12482
subst 12422 12423 12411 12477 12483
* 5188 351
+ 12419 5189
= 12485 12486
* 11028 8
* 11028 5
+ 12489 11252
= 12488 12490
all 12491
spec 74 5186 1722
spec 12492 51 12493
spec 12487 4928 12494
subst 12410 12418 12411 12484 12495
subst 12410 12411 12363 12416 12496
refl 12407
law 12498
subst 12409 12401 12363 12497 12499
+ 1 12404
= 12405 12501
= 12403 1
* 51 51
* 51 4928
+ 12504 12505
* 51 5038
+ 12504 12507
= 12508 1
+ 51 12505
+ 51 12507
= 12511 351
spec 56 4928 1722
refl 12510
law 12514
subst 12512 12505 4928 12513 12515
+ 1 12507
= 12508 12517
spec 56 51 1722
refl 12506
law 12520
subst 12518 12504 51 12519 12521
subst 12509 12510 12357 12516 12522
* 51 351
+ 12504 55
= 12524 12525
spec 11815 51 11816
spec 12526 4928 12527
subst 12503 12506 12357 12523 12528
refl 12402
law 12530
subst 12502 12400 12357 12529 12531
subst 12406 12407 12364 12500 12532
* 12359 1
+ 55 5189
= 12534 12535
spec 10548 5186 10549
spec 12536 12357 12537
subst 12362 12402 12364 12533 12538
subst 12362 12364 12351 12399 12539
* 12356 671
* 12359 12340
= 12542 12534
= 12340 1
+ 4928 51
+ 1 5038
= 12376 12546
spec 15 4928 1722
spec 12547 51 12548
s 4928
+ 5038 51
= 1 12551
= 12551 1
+ 4928 0
s 12554
+ 5038 0
s 12556
= 12557 203
add0 4928
law 12559
refl 12555
law 12561
subst 12558 12554 4928 12560 12562
addS 4928 0
law 12564
subst 12553 12555 12550 12563 12565
refl 12545
law 12567
subst 12552 12545 12550 12566 12568
= 12340 203
refl 671
law 12571
subst 12570 70 4928 4938 12572
subst 12544 12550 12545 12569 12573
subst 12544 12545 12357 12549 12574
refl 12541
law 12576
subst 12543 671 12357 12575 12577
* 1 12340
= 12353 12579
= 12352 1
+ 5186 51
spec 12414 51 12415
s 5186
+ 5188 51
= 1 12585
= 12585 1
+ 5186 0
s 12588
+ 5188 0
s 12590
= 12591 203
add0 5186
law 12593
refl 12589
law 12595
subst 12592 12588 5186 12594 12596
addS 5186 0
law 12598
subst 12587 12589 12584 12597 12599
refl 12582
law 12601
subst 12586 12582 12584 12600 12602
= 12352 203
refl 676
law 12605
subst 12604 69 5186 5199 12606
subst 12581 12584 12582 12603 12607
subst 12581 12582 12356 12583 12608
refl 677
law 12610
subst 12580 676 12356 12609 12611
subst 12355 12541 12358 12578 12612
subst 12355 12358 12351 12540 12613
subst 12354 677 12351 12614 12611
+ 12350 51
+ 5038 5188
+ 12365 12617
+ 12618 51
= 12619 1
+ 51 12349
+ 12348 12621
+ 12365 351
+ 51 12374
= 12623 12624
* 17 11031
+ 12626 8
+ 12626 1
+ 5 12628
= 12627 12629
all 12630
spec 34 12348 1722
spec 12631 51 12632
spec 12625 12349 12633
+ 12349 51
+ 12348 12635
+ 12617 51
+ 12365 12637
= 12638 12374
= 12637 1
+ 4928 12356
+ 5038 351
= 12642 12391
spec 12383 51 12384
spec 12643 5186 12644
+ 4928 12582
+ 5038 12585
= 12647 12376
refl 12646
law 12649
subst 12648 12582 12356 12583 12650
+ 12617 1
+ 5038 12412
= 12652 12653
+ 11026 5
+ 12655 1
= 12656 12379
all 12657
spec 23 4928 1722
spec 12658 5186 12659
spec 12654 51 12660
subst 12640 12646 12641 12651 12661
subst 12640 12641 12621 12645 12662
refl 12636
law 12664
subst 12639 12635 12621 12663 12665
+ 12618 1
+ 12365 12652
= 12667 12668
+ 12626 5
+ 12670 1
= 12671 12627
all 12672
spec 23 12348 1722
spec 12673 12349 12674
spec 12669 51 12675
subst 12620 12636 12622 12666 12676
subst 12620 12622 12351 12634 12677
s 12350
= 1 12619
+ 12350 0
s 12681
+ 12618 0
s 12683
= 12684 203
add0 12350
law 12686
refl 12682
law 12688
subst 12685 12681 12350 12687 12689
addS 12350 0
law 12691
subst 12620 12682 12679 12690 12692
refl 12616
law 12694
subst 12680 12616 12679 12693 12695
= 12344 203
= 12343 1
* 1 5186
+ 12699 5
+ 1 12700
* 17 12701
* 5 5188
+ 12703 17
+ 5 12704
* 122 12705
= 12706 1
* 17 12700
+ 70 12708
* 122 12704
+ 158 12710
= 12711 1
+ 4928 12708
+ 5038 12710
= 12714 12376
= 12710 1
* 17 12699
+ 12717 69
* 122 12703
+ 12719 622
= 12720 1
+ 12348 69
+ 12365 622
= 12723 12374
refl 12722
law 12725
subst 12724 69 5186 5199 12726
+ 1 622
= 12720 12728
= 12719 1
* 17 5186
* 1 12731
* 5 11703
= 12733 59
= 11703 1
* 5186 17
spec 5191 17 5194
* 69 17
= 11709 4935
refl 12738
law 12740
subst 12739 69 5186 5199 12741
= 1 11709
spec 5206 17 5207
subst 12743 12738 12731 12744 12741
subst 12735 12738 12736 12742 12745
subst 12735 12736 12347 12737 12746
refl 12732
law 12748
subst 12734 12731 12347 12747 12749
* 4928 5186
spec 5104 5186 5105
* 70 5186
* 158 5188
= 12754 11005
refl 12753
law 12756
subst 12755 70 4928 4938 12757
= 1 12754
spec 5116 5186 5122
subst 12759 12753 12717 12760 12757
subst 12730 12753 12751 12758 12761
subst 12730 12751 12732 12752 12762
subst 12730 12732 12348 12750 12763
refl 12718
law 12765
subst 12729 12717 12348 12764 12766
subst 12721 12722 12363 12727 12767
+ 12703 1
* 122 12769
+ 12719 577
= 12770 12771
spec 11225 12699 11226
spec 12772 5 12773
subst 12716 12718 12363 12768 12774
refl 12713
law 12776
subst 12715 12708 12363 12775 12777
+ 1 12710
= 12711 12779
refl 12709
law 12781
subst 12780 70 4928 4938 12782
subst 12712 12713 12369 12778 12783
spec 11225 1 11226
spec 10396 12700 12785
subst 12707 12709 12369 12784 12786
subst 12707 12369 12350 12386 12787
= 12343 577
= 12342 1
+ 12700 1
+ 12704 5
= 12792 1
+ 12699 13
+ 12703 8
+ 5 12769
= 12795 12796
* 17 11028
+ 12798 8
+ 12798 1
+ 5 12800
= 12799 12801
all 12802
spec 34 12699 1722
spec 12803 1 12804
spec 12797 5 12805
+ 12699 8
+ 12703 18
= 12808 12769
refl 12807
law 12810
subst 12809 8 13 5949 12811
+ 12704 1
+ 12703 25
= 12813 12814
+ 12798 5
+ 12816 1
= 12817 12799
all 12818
spec 23 12699 1722
spec 12819 5 12820
spec 12815 1 12821
subst 12793 12807 12794 12812 12822
subst 12793 12794 12701 12806 12823
= 12342 13
= 12341 1
* 5 12357
* 17 12360
= 12828 1
+ 5 12699
spec 5947 12699 5948
* 5 4928
+ 10381 12832
* 17 5038
+ 1963 12834
= 12835 1
+ 5 12832
+ 17 12834
= 12838 25
= 12834 1
* 64 17
spec 11323 17 11324
* 59 17
* 69 122
= 12844 4935
refl 12843
law 12846
subst 12845 59 64 12440 12847
= 1 12844
spec 84 17 12445
subst 12849 12843 12832 12850 12847
subst 12840 12843 12841 12848 12851
subst 12840 12841 12699 12842 12852
refl 12837
law 12854
subst 12839 12832 12699 12853 12855
+ 1 12834
= 12835 12857
refl 12833
law 12859
subst 12858 10381 5 10406 12860
subst 12836 12837 12830 12856 12861
spec 10413 4928 10414
subst 12829 12833 12830 12862 12863
subst 12829 12830 12700 12831 12864
= 12341 70
refl 672
law 12867
subst 12866 671 12357 12575 12868
subst 12826 12827 12700 12865 12869
refl 673
law 12871
subst 12825 672 12700 12870 12872
subst 12790 12791 12701 12824 12873
refl 674
law 12875
subst 12789 673 12701 12874 12876
subst 12698 12702 12350 12788 12877
refl 675
law 12879
subst 12697 674 12350 12878 12880
subst 12345 12679 12616 12696 12881
subst 12345 12616 12351 12678 12882
subst 12345 12351 677 12615 12883
gen 12884
gen 12885
gen 12886
mp 681 12339 12887
intro 12888
* 3812 5
* 6678 1
s 12891
= 12890 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
all 12897
imp 12898 89
= 58 235
imp 12900 89
all 12901
spec 9141 203 1722
spec 525 1 1722
mp 525 12903 12904
= 123 137
imp 12906 89
all 12907
imp 12908 89
imp 815 196
imp 8968 12910
spec 11992 17 11993
spec 12911 122 12912
+ 203 5
= 12914 17
spec 690 5 1722
+ 6 17
= 12917 1
+ 51 13
+ 178 5
= 1 12920
= 12920 1
+ 1768 5
= 12923 1
+ 51 18
= 12925 351
refl 11846
law 12927
subst 12926 8 13 5949 12928
+ 1768 1
+ 51 25
= 12930 12931
spec 12395 5 12396
spec 12932 1 12933
subst 12924 11846 12919 12929 12934
= 12920 13
= 178 1
+ 5 51
spec 5947 51 5948
= 1 1765
= 1765 1
s 1976
= 1777 203
refl 12942
law 12944
subst 12943 1976 5 1978 12945
addS 5 0
law 12947
subst 12941 12942 6 12946 12948
refl 12938
law 12950
subst 12940 12938 6 12949 12951
subst 12937 12938 10544 12939 12952
refl 7
law 12954
subst 12936 6 10544 12953 12955
subst 12922 12393 12919 12935 12956
subst 12921 7 12919 12957 12955
+ 351 5
spec 12395 1 12396
spec 12394 5 12960
= 12917 42
= 6 1
+ 1 51
spec 15 1 1722
spec 14 51 12965
= 1 12938
= 12938 1
+ 1 0
s 12969
= 12942 203
add0 1
law 12972
refl 12970
law 12974
subst 12971 12969 1 12973 12975
addS 1 0
law 12977
subst 12968 12970 203 12976 12978
refl 12964
law 12980
subst 12967 12964 203 12979 12981
subst 12963 12964 351 12966 12982
refl 12914
law 12984
subst 12962 203 351 12983 12985
subst 12918 12959 12919 12961 12986
subst 12918 12919 7 12958 12987
subst 12918 7 17 1722 12988
mp 12915 12916 12989
intro 12990
mp 692 12913 12991
mp 12909 12992 1722
mp 9733 12905 12993
* 3895 5
s 12262
= 12995 12996
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
* 3812 1
* 3811 3811
* 3811 13005
s 13006
= 13004 13007
imp 13008 89
all 13009
= 351 3811
imp 13011 89
all 13012
imp 13013 89
spec 620 649 1722
= 351 241
imp 13016 89
all 13017
imp 13018 89
imp 463 13019
imp 9911 13020
spec 575 178 1722
spec 13021 235 13022
mp 9907 13023 9942
mp 9188 13024 1722
mp 13014 13015 13025
* 3950 5
s 12247
= 13027 13028
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
* 233 17
* 233 3894
* 13036 13037
+ 13038 5
* 3895 13039
= 13040 12996
imp 13041 89
all 13042
imp 13043 89
* 256 3811
* 1735 13045
+ 13046 1
spec 13033 13047 1722
* 3812 13047
* 6678 13046
s 13050
= 13049 13051
spec 13042 13046 1722
= 13040 1
* 3812 13046
+ 13055 13004
* 3895 13038
+ 13057 12995
= 13058 1
+ 13055 13007
* 3894 3894
* 3894 13061
s 13062
+ 13057 13063
= 13064 1
* 767 13046
s 13066
+ 13055 13067
* 7281 13038
s 13069
+ 13057 13070
= 13071 1
+ 3812 767
* 13073 13046
s 13074
+ 3895 7281
* 13076 13038
s 13077
* 1 13038
s 13079
= 13078 13080
= 1 6730
= 6730 1
+ 256 178
* 13084 766
s 13085
+ 233 256
* 13087 773
s 13088
= 13089 1
+ 3811 767
s 13091
= 1 13076
+ 3895 1
+ 3894 1
s 13095
= 13094 13096
spec 11 3811 1722
spec 13097 767 13098
refl 13073
law 13100
subst 13093 13073 13092 13099 13101
= 13089 203
* 13087 1
+ 244 261
= 13104 13105
+ 236 5
* 13107 1
* 236 1
+ 13109 59
= 13108 13110
all 13111
spec 80 256 1722
spec 13112 178 13113
spec 13106 766 13114
refl 13086
law 13116
subst 13103 13085 13091 13115 13117
subst 13090 13092 13073 13102 13118
s 5044
= 6730 13120
+ 256 17
s 13122
= 1 13087
addS 256 17
law 13125
refl 13084
law 13127
subst 13124 13084 13123 13126 13128
= 236 203
+ 233 122
= 1 13131
refl 13122
law 13133
subst 13132 13122 137 1722 13134
refl 233
law 13136
subst 13130 137 13122 13135 13137
subst 10555 13123 13084 13129 13138
refl 6678
law 13140
subst 13121 233 13084 13139 13141
subst 13083 13086 13073 13119 13142
subst 13082 6678 13073 13143 13141
refl 13075
law 13145
subst 13081 13073 6678 13144 13146
+ 13055 13066
s 13148
+ 13057 13069
s 13150
= 13151 203
= 1 13077
* 13076 1
* 3895 1
* 7281 1
+ 13155 13156
= 13154 13157
+ 3950 5
* 13159 1
* 3950 1
+ 13161 59
= 13160 13162
all 13163
spec 80 3812 1722
spec 13164 767 13165
spec 13158 13046 13166
refl 13074
law 13168
subst 13153 13074 13148 13167 13169
refl 13149
law 13171
subst 13152 13148 13074 13170 13172
addS 13055 13066
law 13174
subst 13072 13149 13075 13173 13175
subst 13072 13075 13051 13147 13176
+ 13057 203
= 13064 13178
= 1 13069
= 13069 1
* 178 1735
* 766 13045
* 13182 13183
* 773 13037
* 1 13185
= 13186 13062
* 256 13036
= 1 13188
= 13188 1
* 178 5
* 256 13191
* 256 17
* 233 13193
= 13194 244
refl 13192
law 13196
subst 13195 13191 766 1722 13197
+ 12703 5038
+ 5186 13199
+ 5 13200
= 1 13194
= 13194 1
+ 5 5186
* 11169 13204
* 10526 11009
= 13206 1
+ 13204 13199
+ 11009 1
+ 17 12412
= 13209 13210
spec 10289 5186 10290
spec 13211 13199 13212
* 51 13204
* 122 13204
+ 13214 13215
* 51 11009
* 137 11009
+ 13217 13218
= 13219 1
+ 13204 13215
+ 11009 13218
= 13222 13209
= 13218 1
+ 5038 12703
+ 1 11026
= 12380 13226
spec 15 5038 1722
spec 13227 12703 13228
* 122 5186
+ 158 13230
* 137 5188
+ 156 13232
= 13233 1
+ 5038 13230
+ 11026 13232
= 13236 12380
= 13232 1
* 5 622
* 17 10999
= 13240 70
refl 13239
law 13242
subst 13241 622 5188 11409 13243
* 5038 17
* 11026 1
* 17 1180
= 13246 13247
spec 5192 122 5193
spec 13248 17 13249
* 158 17
* 156 122
= 13252 4935
refl 13251
law 13254
subst 13253 158 5038 11744 13255
= 1 13252
* 156 1
* 137 70
= 13258 13259
spec 11719 5 11720
spec 13260 17 13261
subst 13257 13251 13230 13262 13255
subst 13238 13251 13245 13256 13263
subst 13238 13245 13239 13250 13264
subst 13238 13239 12703 13244 13265
refl 13235
law 13267
subst 13237 13230 12703 13266 13268
+ 1 13232
= 13233 13270
refl 13231
law 13272
subst 13271 158 5038 11744 13273
subst 13234 13235 13225 13269 13274
* 137 25
+ 156 1180
= 13276 13277
* 235 8
+ 1145 1147
= 13279 13280
all 13281
spec 74 122 1722
spec 13282 5 13283
spec 13278 5186 13284
subst 13224 13231 13225 13275 13285
subst 13224 13225 13199 13229 13286
refl 13221
law 13288
subst 13223 13215 13199 13287 13289
+ 1 13218
= 13219 13291
= 13217 1
* 51 5186
+ 352 13294
+ 4576 11790
= 13296 1
+ 5 13294
+ 17 11790
= 13299 25
spec 56 5186 1722
refl 13298
law 13302
subst 13300 13294 5186 13301 13303
+ 1 11790
= 13296 13305
refl 13295
law 13307
subst 13306 352 5 11804 13308
subst 13297 13298 13204 13304 13309
spec 11811 5186 11817
subst 13293 13295 13204 13310 13311
refl 13216
law 13313
subst 13292 13214 13204 13312 13314
subst 13220 13221 13208 13290 13315
spec 11911 13204 11912
subst 13207 13216 13208 13316 13317
subst 13207 13208 13201 13213 13318
* 11169 13191
* 10526 13193
= 13321 11909
= 13193 1
* 1768 5
* 11169 17
= 13325 1
+ 352 69
+ 4576 622
= 13328 1
+ 5 69
+ 17 622
= 13331 25
refl 13330
law 13333
subst 13332 69 5186 5199 13334
= 13328 12728
refl 13327
law 13337
subst 13336 352 5 11804 13338
subst 13329 13330 13204 13335 13339
= 11891 11894
spec 10548 17 10549
spec 13341 5 13342
subst 13326 13327 13204 13340 13343
= 13193 4928
refl 13191
law 13346
subst 13345 178 1768 1792 13347
subst 13323 13324 13204 13344 13348
refl 13320
law 13350
subst 13322 13191 13204 13349 13351
* 1 13193
= 13194 13353
subst 13354 256 11169 11383 13197
subst 13203 13320 13205 13352 13355
subst 13203 13205 13201 13319 13356
subst 13202 13192 13201 13357 13197
+ 5 5038
* 1768 13359
+ 17 11026
* 11169 13361
= 13362 1
+ 5186 12703
+ 13359 13364
+ 5188 12798
+ 13361 13366
= 13367 1
+ 5038 13364
+ 5 13369
+ 11026 13366
+ 17 13371
= 13372 25
= 13371 1
+ 5186 13225
+ 11026 12798
+ 5188 13376
= 13377 12412
refl 13375
law 13379
subst 13378 13225 13199 13229 13380
+ 11026 12412
+ 5188 12380
= 13382 13383
+ 11140 8
+ 11140 1
+ 5 13386
= 13385 13387
all 13388
spec 34 5038 1722
spec 13389 5186 13390
spec 13384 12703 13391
subst 13374 13375 13200 13381 13392
refl 13370
law 13394
subst 13373 13369 13200 13393 13395
+ 13361 1
+ 17 12380
= 13397 13398
spec 10289 5038 10290
spec 13399 13364 13400
subst 13368 13370 13201 13396 13401
* 51 13359
* 17 13359
+ 13403 13404
* 51 13361
* 122 13361
+ 13406 13407
= 13408 1
+ 13359 13404
+ 13361 13407
= 13411 13397
= 13407 1
+ 69 12834
* 122 11026
+ 622 13415
= 13416 1
+ 5186 12834
+ 5188 13415
= 13419 12412
= 13415 1
* 5186 122
spec 5191 122 5194
* 622 137
= 13424 5882
refl 12844
law 13426
subst 13425 69 5186 5199 13427
= 1 13424
spec 5206 122 5207
subst 13429 12844 12834 13430 13427
subst 13421 12844 13422 13428 13431
subst 13421 13422 12703 13423 13432
refl 13418
law 13434
subst 13420 12834 12703 13433 13435
+ 1 13415
= 13416 13437
refl 13414
law 13439
subst 13438 69 5186 5199 13440
subst 13417 13418 13364 13436 13441
* 122 25
+ 622 577
= 13443 13444
spec 11225 5 11226
spec 13445 5038 13446
subst 13413 13414 13364 13442 13447
refl 13410
law 13449
subst 13412 13404 13364 13448 13450
+ 1 13407
= 13408 13452
= 13406 1
+ 352 12507
* 51 11026
+ 4576 13456
= 13457 1
+ 5 12507
+ 17 13456
= 13460 25
spec 56 5038 1722
refl 13459
law 13463
subst 13461 12507 5038 13462 13464
+ 1 13456
= 13457 13466
refl 13455
law 13468
subst 13467 352 5 11804 13469
subst 13458 13459 13359 13465 13470
spec 11811 5038 11817
subst 13454 13455 13359 13471 13472
refl 13405
law 13474
subst 13453 13403 13359 13473 13475
subst 13409 13410 13365 13451 13476
spec 13341 13359 13342
subst 13363 13405 13365 13477 13478
subst 13363 13365 13201 13402 13479
* 1768 1735
* 11169 13036
= 13482 11891
= 13036 1
* 11169 5
* 10526 17
= 13486 1
+ 352 158
+ 4576 156
= 13489 1
+ 5 158
+ 17 156
= 13492 25
refl 13491
law 13494
subst 13493 158 5038 11744 13495
+ 1 156
= 13489 13497
refl 13488
law 13499
subst 13498 352 5 11804 13500
subst 13490 13491 13359 13496 13501
spec 11911 5 11912
subst 13487 13488 13359 13502 13503
= 13036 4928
refl 1735
law 13506
subst 13505 256 11169 11383 13507
subst 13484 13485 13359 13504 13508
refl 13481
law 13510
subst 13483 1735 13359 13509 13511
* 1 13036
= 13188 13513
refl 13182
law 13515
subst 13514 178 1768 1792 13516
subst 13190 13481 13360 13512 13517
subst 13190 13360 13201 13480 13518
subst 13190 13201 13192 13358 13519
subst 13190 13192 3811 13198 13520
subst 13189 13182 3811 13521 13516
* 3894 1
= 13523 13062
= 1 13185
= 13185 1
* 766 256
* 13527 3811
* 773 233
* 13529 3894
* 1 3894
= 13530 13531
spec 5045 256 5046
refl 13528
law 13534
subst 13532 13527 3811 13533 13535
= 1 13530
* 13529 1
* 773 244
= 13538 13539
spec 5074 256 5075
spec 13540 3811 13541
subst 13537 13528 13183 13542 13535
subst 13526 13528 13005 13536 13543
refl 13183
law 13545
subst 13525 13183 13005 13544 13546
refl 13006
law 13548
subst 13524 13005 13183 13547 13549
subst 13187 3811 13182 13522 13550
* 13036 1
* 7281 13552
* 13188 4842
= 13553 13554
* 7300 59
* 241 4985
= 13556 13557
all 13558
* 3617 59
* 985 70
= 13560 13561
all 13562
all 13563
spec 628 178 1722
spec 13564 766 13565
spec 13559 1735 13566
spec 13555 13045 13567
subst 13181 13184 13006 13551 13568
refl 13066
law 13570
subst 13180 13066 13006 13569 13571
refl 13060
law 13573
subst 13179 13006 13066 13572 13574
subst 13065 13068 13051 13177 13575
+ 13057 1
= 13058 13577
refl 13056
law 13579
subst 13578 13004 13007 1722 13580
subst 13059 13060 13051 13576 13581
+ 13038 1
* 3895 13583
+ 13057 13155
= 13584 13585
* 3950 8
+ 13027 13161
= 13587 13588
all 13589
spec 74 3812 1722
spec 13590 13046 13591
spec 13586 1 13592
subst 13054 13056 13051 13582 13593
mp 13052 13053 13594
intro 13595
mp 13044 13048 13596
intro 13597
mp 13035 1722 13598
intro 13599
gen 13600
mp 13010 13026 13601
intro 13602
dne 13603
mp 13003 1722 13604
intro 13605
gen 13606
mp 12902 12994 13607
intro 13608
dne 13609
mp 12899 1722 13610
intro 13611
gen 13612
mp 228 1722 13613
intro 13614
dne 13615
intro 13616
intro 13617
intro 13618
intro 13619
gen 13620
gen 13621
gen 13622
gen 13623
mp 670 12889 13624
intro 13625
* 10999 69
= 13627 1
* 122 83
* 122 69
* 137 13630
= 13631 1
* 122 11322
* 156 158
= 1 13634
spec 13260 70 13261
refl 624
law 13637
subst 13635 624 13633 13636 13638
= 13631 1180
= 13630 1
* 17 158
= 1 13642
= 13642 1
= 13642 70
refl 11322
law 13646
subst 13645 70 4928 4938 13647
subst 13644 12832 12699 12853 13648
subst 13643 11322 12699 13649 13647
* 17 64
= 13230 1
* 1 69
= 13239 59
refl 13653
law 13655
subst 13654 69 5186 5199 13656
* 4928 5
spec 5104 5 5105
* 70 5
= 13251 4928
refl 13660
law 13662
subst 13661 70 4928 4938 13663
= 1 13251
spec 5116 5 5122
subst 13665 13660 13651 13666 13663
subst 13652 13660 13658 13664 13667
subst 13652 13658 13653 13659 13668
subst 13652 13653 12699 13657 13669
= 13630 577
refl 83
law 13672
subst 13671 59 64 12440 13673
subst 13641 13651 12699 13670 13674
subst 13641 12699 11322 13650 13675
refl 13629
law 13677
subst 13640 83 11322 13676 13678
subst 13632 13633 624 13639 13679
spec 11718 59 11721
subst 13628 13629 624 13680 13681
gen 13682
gen 13683
gen 13684
gen 13685
mp 629 13626 13686
intro 13687
spec 611 1 1722
mp 463 13689 1722
* 178 1
* 17 12346
s 13692
= 13691 13693
imp 13694 89
all 13695
imp 13696 89
s 59
* 6 13698
= 13699 615
spec 13695 13698 1722
s 64
* 203 13702
* 1 1
* 1 13704
s 13705
= 13703 13706
subst 1987 5 203 1722 2367
* 6 5
s 13709
* 7776 13710
= 13711 1
+ 13704 13705
+ 13704 13713
+ 13704 13714
+ 1 13715
+ 1 13716
+ 1 13717
+ 51 13718
+ 51 13719
* 203 203
* 203 13721
s 13722
* 6 6
* 6 13724
s 13725
= 1 13726
= 13726 1
+ 13719 51
+ 613 614
+ 613 13730
+ 613 13731
+ 5 13732
+ 5 13733
+ 5 13734
+ 51 13735
+ 13736 51
= 13737 1
+ 13718 51
+ 51 13739
+ 13735 51
+ 51 13741
= 13742 351
= 13741 1
+ 51 13717
+ 1 13745
spec 11847 13717 11849
+ 13717 51
+ 1 13748
+ 13734 51
+ 5 13750
= 13751 8
= 13750 1
+ 51 13716
+ 1 13754
spec 11847 13716 11849
+ 13716 51
+ 1 13757
+ 13733 51
+ 5 13759
= 13760 8
= 13759 1
+ 51 13715
+ 1 13763
spec 11847 13715 11849
+ 13715 51
+ 1 13766
+ 13732 51
+ 5 13768
= 13769 8
= 13768 1
+ 51 13714
+ 13704 13772
+ 613 351
+ 613 1
+ 51 13775
= 13774 13776
+ 12346 8
+ 12346 1
+ 5 13779
= 13778 13780
all 13781
spec 34 13704 1722
spec 13782 51 13783
spec 13777 13714 13784
+ 13714 51
+ 13704 13786
+ 13731 51
+ 613 13788
= 13789 13775
= 13788 1
+ 51 13713
+ 13704 13792
spec 13777 13713 13784
+ 13713 51
+ 13704 13795
+ 13730 51
+ 613 13797
= 13798 13775
= 13797 1
+ 51 13705
+ 13704 13801
spec 13777 13705 13784
+ 13705 51
+ 13704 13804
+ 614 51
+ 613 13806
= 13807 13775
+ 614 1
+ 1 614
= 13809 13810
spec 15 13705 1722
spec 13811 51 13812
refl 13805
law 13814
subst 13808 13804 13801 13813 13815
+ 13730 1
+ 613 13809
= 13817 13818
+ 12346 5
+ 13820 1
= 13821 13778
all 13822
spec 23 13704 1722
spec 13823 13705 13824
spec 13819 51 13825
subst 13800 13805 13802 13816 13826
subst 13800 13802 13792 13803 13827
refl 13796
law 13829
subst 13799 13795 13792 13828 13830
+ 13731 1
+ 613 13817
= 13832 13833
spec 13823 13713 13824
spec 13834 51 13835
subst 13791 13796 13793 13831 13836
subst 13791 13793 13772 13794 13837
refl 13787
law 13839
subst 13790 13786 13772 13838 13840
+ 13732 1
+ 613 13832
= 13842 13843
spec 13823 13714 13824
spec 13844 51 13845
subst 13771 13787 13773 13841 13846
subst 13771 13773 13763 13785 13847
refl 13767
law 13849
subst 13770 13766 13763 13848 13850
+ 13733 1
+ 5 13842
= 13852 13853
spec 22 13715 10331
spec 13854 51 13855
subst 13762 13767 13764 13851 13856
subst 13762 13764 13754 13765 13857
refl 13758
law 13859
subst 13761 13757 13754 13858 13860
+ 13734 1
+ 5 13852
= 13862 13863
spec 22 13716 10331
spec 13864 51 13865
subst 13753 13758 13755 13861 13866
subst 13753 13755 13745 13756 13867
refl 13749
law 13869
subst 13752 13748 13745 13868 13870
+ 13735 1
+ 5 13862
= 13872 13873
spec 22 13717 10331
spec 13874 51 13875
subst 13744 13749 13746 13871 13876
subst 13744 13746 13719 13747 13877
refl 13740
law 13879
subst 13743 13739 13719 13878 13880
+ 13736 1
+ 51 13872
= 13882 13883
spec 12395 13718 12396
spec 13884 51 13885
subst 13738 13740 13720 13881 13886
s 13719
= 1 13737
+ 13719 0
s 13890
+ 13736 0
s 13892
= 13893 203
add0 13719
law 13895
refl 13891
law 13897
subst 13894 13890 13719 13896 13898
addS 13719 0
law 13900
subst 13738 13891 13888 13899 13901
refl 13729
law 13903
subst 13889 13729 13888 13902 13904
= 13726 203
= 13725 1
+ 1 13704
+ 1 13908
+ 51 13909
* 351 13910
+ 5 613
+ 5 13912
+ 51 13913
* 10544 13914
= 13915 1
+ 1 13714
+ 13910 13917
+ 5 13731
+ 13914 13919
= 13920 1
+ 13909 13917
+ 51 13922
+ 13913 13919
+ 51 13924
= 13925 351
= 13924 1
+ 13908 13917
+ 1 13928
+ 13912 13919
+ 5 13930
= 13931 8
= 13930 1
+ 13704 13917
+ 1 13934
+ 613 13919
+ 5 13936
= 13937 8
+ 613 8
+ 5 13775
= 13939 13940
spec 13782 1 13783
spec 13941 13714 13942
refl 13935
law 13944
subst 13938 13934 13716 13943 13945
+ 13912 1
= 13947 13940
spec 22 13704 10331
spec 13948 13917 13949
subst 13933 13935 13717 13946 13950
refl 13929
law 13952
subst 13932 13928 13717 13951 13953
+ 13913 1
+ 5 13947
= 13955 13956
spec 22 13908 10331
spec 13957 13917 13958
subst 13927 13929 13718 13954 13959
refl 13923
law 13961
subst 13926 13922 13718 13960 13962
+ 13914 1
+ 51 13955
= 13964 13965
spec 12395 13909 12396
spec 13966 13917 13967
subst 13921 13923 13719 13963 13968
* 51 13910
* 1 13910
+ 13970 13971
* 51 13914
* 5 13914
+ 13973 13974
= 13975 1
+ 13910 13971
+ 13914 13974
= 13978 13964
= 13974 1
* 1 13909
+ 52 13981
* 5 13913
+ 10381 13983
= 13984 1
+ 1 13981
+ 5 13983
= 13987 8
= 13983 1
* 1 13908
+ 13704 13990
* 5 13912
+ 613 13992
= 13993 13775
* 5 8
+ 613 59
= 13995 13996
spec 73 1 10434
spec 13997 13704 13998
refl 13991
law 14000
subst 13994 13990 13713 13999 14001
spec 13997 13908 13998
subst 13989 13991 13714 14002 14003
refl 13986
law 14005
subst 13988 13981 13714 14004 14006
+ 1 13983
= 13984 14008
refl 13982
law 14010
subst 14009 52 1 10442 14011
subst 13985 13986 13917 14007 14012
spec 10449 13909 10450
subst 13980 13982 13917 14013 14014
refl 13977
law 14016
subst 13979 13971 13917 14015 14017
+ 1 13974
= 13975 14019
= 13973 1
* 51 13909
+ 12504 14022
* 51 13913
+ 12504 14024
= 14025 1
+ 51 14022
+ 51 14024
= 14028 351
= 14024 1
* 51 13908
+ 55 14031
* 51 13912
+ 352 14033
= 14034 1
+ 1 14031
+ 5 14033
= 14037 8
= 14033 1
* 51 13704
+ 55 14040
* 51 613
+ 352 14042
= 14043 1
+ 1 14040
+ 5 14042
= 14046 8
spec 56 13704 1722
refl 14045
law 14049
subst 14047 14040 13704 14048 14050
+ 1 14042
= 14043 14052
refl 14041
law 14054
subst 14053 55 1 10934 14055
subst 14044 14045 13908 14051 14056
spec 11815 1 11816
spec 11814 13704 14058
subst 14039 14041 13908 14057 14059
refl 14036
law 14061
subst 14038 14031 13908 14060 14062
+ 1 14033
= 14034 14064
refl 14032
law 14066
subst 14065 55 1 10934 14067
subst 14035 14036 13909 14063 14068
spec 11814 13908 14058
subst 14030 14032 13909 14069 14070
refl 14027
law 14072
subst 14029 14022 13909 14071 14073
+ 1 14024
= 14025 14075
refl 14023
law 14077
subst 14076 12504 51 12519 14078
subst 14026 14027 13910 14074 14079
spec 12526 13909 12527
subst 14021 14023 13910 14080 14081
refl 13972
law 14083
subst 14020 13970 13910 14082 14084
subst 13976 13977 13918 14018 14085
spec 10548 1 10549
spec 10547 13910 14087
subst 13916 13972 13918 14086 14088
subst 13916 13918 13719 13969 14089
* 351 13721
* 10544 13724
= 14092 10545
= 13724 1
* 351 351
* 10544 10544
= 14096 1
+ 351 13908
spec 12394 13908 12960
* 1 351
+ 12524 14100
* 51 10544
* 5 10544
+ 14102 14103
= 14104 1
+ 351 14100
+ 10544 14103
= 14107 12393
= 14103 1
+ 52 13704
+ 10381 613
+ 1 613
= 14111 14112
refl 14110
law 14114
subst 14113 52 1 10442 14115
spec 10449 1 10450
subst 14109 14110 13908 14116 14117
refl 14106
law 14119
subst 14108 14100 13908 14118 14120
+ 1 14103
= 14104 14122
= 14102 1
+ 12504 352
= 14125 1
+ 51 55
+ 51 352
= 14128 351
refl 14127
law 14130
subst 14129 55 1 10934 14131
+ 1 352
= 14125 14133
refl 12525
law 14135
subst 14134 12504 51 12519 14136
subst 14126 14127 351 14132 14137
spec 12526 1 12527
subst 14124 12525 351 14138 14139
refl 14101
law 14141
subst 14123 12524 351 14140 14142
subst 14105 14106 14098 14121 14143
spec 10547 351 14087
subst 14097 14101 14098 14144 14145
subst 14097 14098 13910 14099 14146
* 351 203
* 10544 6
= 14149 10545
refl 14148
law 14151
subst 14150 203 351 12983 14152
* 1 6
= 13724 14154
refl 13721
law 14156
subst 14155 203 351 12983 14157
subst 14094 14148 14095 14153 14158
subst 14094 14095 13910 14147 14159
refl 14091
law 14161
subst 14093 13721 13910 14160 14162
* 1 13724
= 13725 14164
refl 13722
law 14166
subst 14165 203 351 12983 14167
subst 13907 14091 13911 14163 14168
subst 13907 13911 13719 14090 14169
refl 13723
law 14171
subst 13906 13722 13719 14170 14172
subst 13728 13888 13729 13905 14173
subst 13728 13729 13720 13887 14174
subst 13727 13723 13720 14175 14172
+ 51 351
+ 51 13908
* 14177 14178
+ 51 10544
+ 51 13912
* 14180 14181
= 14182 1
+ 1 13917
+ 51 14184
+ 14178 14185
+ 5 13919
+ 51 14187
+ 14181 14188
= 14189 1
+ 13908 14185
+ 51 14191
+ 13912 14188
+ 51 14193
= 14194 351
= 14193 1
+ 13704 14185
+ 1 14197
+ 613 14188
+ 5 14199
= 14200 8
= 14199 1
+ 13704 14184
+ 51 14203
+ 613 14187
+ 51 14205
= 14206 351
= 14205 1
spec 13941 13917 13942
subst 14208 13935 13717 13946 14209
refl 14204
law 14211
subst 14207 14203 13717 14210 14212
spec 13777 14184 13784
subst 14202 14204 13745 14213 14214
refl 14198
law 14216
subst 14201 14197 13745 14215 14217
spec 13948 14185 13949
subst 14196 14198 13746 14218 14219
subst 14196 13746 13719 13747 14220
refl 14192
law 14222
subst 14195 14191 13719 14221 14223
+ 14181 1
+ 51 13947
= 14225 14226
spec 12395 13908 12396
spec 14227 14185 14228
subst 14190 14192 13720 14224 14229
* 51 14178
* 351 14178
+ 14231 14232
* 51 14181
* 10544 14181
+ 14234 14235
= 14236 1
+ 14178 14232
+ 14181 14235
= 14239 14225
= 14235 1
+ 1 13713
+ 14178 14242
+ 5 13730
+ 14181 14244
= 14245 1
+ 13908 14242
+ 51 14247
+ 13912 14244
+ 51 14249
= 14250 351
= 14249 1
+ 13704 14242
+ 1 14253
+ 613 14244
+ 5 14255
= 14256 8
spec 13941 13713 13942
refl 14254
law 14259
subst 14257 14253 13917 14258 14260
spec 13948 14242 13949
subst 14252 14254 14184 14261 14262
refl 14248
law 14264
subst 14251 14247 14184 14263 14265
spec 14227 14242 14228
subst 14246 14248 14185 14266 14267
* 1 14178
+ 14231 14269
* 5 14181
+ 14234 14271
= 14272 1
+ 14178 14269
+ 14181 14271
= 14275 14225
= 14271 1
+ 52 13990
+ 10381 13992
= 14279 1
+ 1 13990
+ 5 13992
= 14282 8
refl 14281
law 14284
subst 14283 13990 13713 13999 14285
+ 1 13992
= 14279 14287
refl 14278
law 14289
subst 14288 52 1 10442 14290
subst 14280 14281 14242 14286 14291
spec 10449 13908 10450
subst 14277 14278 14242 14292 14293
refl 14274
law 14295
subst 14276 14269 14242 14294 14296
+ 1 14271
= 14272 14298
= 14234 1
+ 12504 14031
+ 12504 14033
= 14302 1
+ 51 14031
+ 51 14033
= 14305 351
refl 14304
law 14307
subst 14306 14031 13908 14060 14308
= 14302 14064
refl 14301
law 14311
subst 14310 12504 51 12519 14312
subst 14303 14304 14178 14309 14313
spec 12526 13908 12527
subst 14300 14301 14178 14314 14315
refl 14270
law 14317
subst 14299 14231 14178 14316 14318
subst 14273 14274 14243 14297 14319
spec 10547 14178 14087
subst 14241 14270 14243 14320 14321
subst 14241 14243 14185 14268 14322
refl 14238
law 14324
subst 14240 14232 14185 14323 14325
+ 1 14235
= 14236 14327
refl 14233
law 14329
subst 14328 14231 14178 14316 14330
subst 14237 14238 14186 14326 14331
* 14180 1
+ 55 10545
= 14333 14334
spec 10548 351 10549
spec 14335 14178 14336
subst 14183 14233 14186 14332 14337
subst 14183 14186 13720 14230 14338
* 203 1
s 14340
* 14177 14341
* 14180 13710
= 14343 14333
= 13710 1
+ 13908 51
+ 13912 51
= 14347 1
+ 51 13704
+ 1 14349
spec 11847 13704 11849
+ 13704 51
+ 1 14352
+ 613 51
+ 5 14354
= 14355 8
= 13775 14112
spec 15 13704 1722
spec 14357 51 14358
refl 14353
law 14360
subst 14356 14352 14349 14359 14361
spec 13948 51 13949
subst 14348 14353 14350 14362 14363
subst 14348 14350 14178 14351 14364
s 13908
= 1 14347
+ 13908 0
s 14368
+ 13912 0
s 14370
= 14371 203
add0 13908
law 14373
refl 14369
law 14375
subst 14372 14368 13908 14374 14376
addS 13908 0
law 14378
subst 14348 14369 14366 14377 14379
refl 14346
law 14381
subst 14367 14346 14366 14380 14382
= 13710 203
= 13709 1
* 351 1
* 10544 5
= 14387 1
+ 55 13704
+ 352 613
= 14390 14112
refl 14389
law 14392
subst 14391 55 1 10934 14393
spec 10547 1 14087
subst 14388 14389 13908 14394 14395
= 13709 64
refl 14340
law 14398
subst 14397 203 351 12983 14399
subst 14385 14386 13908 14396 14400
refl 14341
law 14402
subst 14384 14340 13908 14401 14403
subst 14345 14366 14346 14383 14404
subst 14345 14346 14178 14365 14405
refl 14342
law 14407
subst 14344 14341 14178 14406 14408
* 1 13710
= 13711 14410
s 203
= 7776 1
+ 351 51
+ 10544 51
= 14415 1
+ 51 12964
+ 51 12938
= 14418 351
refl 14417
law 14420
subst 14419 12964 351 12966 14421
spec 12394 51 12960
subst 14416 14417 14177 14422 14423
s 351
= 1 14415
+ 351 0
s 14427
+ 10544 0
s 14429
= 14430 203
add0 351
law 14432
refl 14428
law 14434
subst 14431 14427 351 14433 14435
addS 351 0
law 14437
subst 14416 14428 14425 14436 14438
refl 14414
law 14440
subst 14426 14414 14425 14439 14441
= 7776 203
refl 14412
law 14444
subst 14443 203 351 12983 14445
subst 14413 14425 14414 14442 14446
subst 14413 14414 14177 14424 14447
* 14412 14341
refl 14449
law 14450
subst 14411 14412 14177 14448 14451
subst 13712 14342 14179 14409 14452
subst 13712 14179 13720 14339 14453
subst 13712 13720 13723 14176 14454
subst 13707 203 5 13708 14455
mp 13700 13701 14456
intro 14457
mp 13697 1722 14458
intro 14459
gen 14460
mp 206 13690 14461
intro 14462
dne 14463
intro 14464
gen 14465
mp 621 13688 14466
intro 14467
spec 208 1 1722
= 0 1
imp 14470 89
imp 463 14471
spec 199 0 1722
spec 14472 1 14473
mp 463 14474 1722
subst 1870 1 0 1722 1874
mp 14470 14475 14476
intro 14477
mp 202 14469 14478
intro 14479
gen 14480
mp 612 14468 14481
intro 14482
= 8 256
imp 14484 89
all 14485
imp 14486 89
imp 14487 488
imp 463 14488
all 14489
imp 14490 600
imp 14491 89
imp 14492 89
imp 463 14493
imp 14494 89
imp 14495 89
all 14496
imp 14497 89
imp 608 14498
all 14499
imp 1112 488
imp 463 14501
all 14502
imp 14503 210
imp 14504 89
imp 14505 89
imp 463 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
ind 608
= 59 178
imp 14513 89
all 14514
imp 14515 89
imp 1112 14516
imp 463 14517
all 14518
imp 112 89
imp 14519 14520
imp 14521 89
imp 14522 89
imp 525 14523
imp 14524 89
spec 14509 203 1722
mp 525 1722 12904
= 351 0
imp 14528 89
all 14529
imp 14530 89
spec 191 0 1722
imp 118 463
imp 568 14533
all 14534
spec 135 51 1722
spec 14535 1 14536
spec 14534 0 14537
mp 463 14538 1722
mp 1112 14539 1722
mp 14531 14532 14540
intro 14541
dne 14542
intro 14543
intro 14544
gen 14545
mp 14519 1722 14546
mp 112 14547 9682
intro 14548
mp 14522 14527 14549
intro 14550
mp 14525 14526 14551
intro 14552
mp 14511 14512 14553
= 8 233
imp 14555 89
all 14556
imp 14557 89
imp 14558 488
imp 463 14559
all 14560
imp 815 89
imp 14561 14562
imp 14563 89
imp 14564 89
imp 463 14565
imp 14566 89
imp 14567 89
all 14568
imp 14569 89
* 5 178
= 351 14571
imp 14572 89
all 14573
imp 14574 89
* 17 256
= 59 14576
imp 14577 89
all 14578
imp 14579 89
imp 14487 14580
imp 463 14581
all 14582
= 123 14571
imp 14584 89
all 14585
imp 14586 89
imp 14587 89
imp 14583 14588
imp 14589 89
imp 14590 89
imp 14575 14591
imp 14592 89
spec 14568 14154 1722
= 351 178
imp 14595 89
all 14596
imp 14597 89
spec 575 1 1722
spec 574 6 14599
mp 463 14600 1722
spec 525 5 1722
mp 14598 14601 14602
mp 14575 1722 14603
= 1 178
imp 14605 89
= 70 122
imp 14607 89
all 14608
imp 14609 89
= 70 158
imp 14611 89
all 14612
imp 14613 89
imp 14610 14614
spec 588 1 1722
spec 587 5 14616
spec 14615 178 14617
imp 637 685
imp 463 14619
spec 14620 1 1722
mp 463 14621 1722
spec 590 17 12228
spec 219 178 12226
mp 14487 14624 1722
mp 14606 14625 1722
mp 273 14623 14626
mp 596 14622 14627
mp 488 14618 14628
mp 14580 1722 14629
intro 14630
= 64 14571
spec 14578 5 1722
= 4928 14576
subst 1870 1 178 1722 1874
* 1 256
= 261 14636
spec 66 178 1722
spec 14637 5 14638
subst 14634 178 1 14635 14639
mp 14632 14633 14640
intro 14641
mp 14580 1722 14642
intro 14643
mp 14606 14631 14644
intro 14645
dne 14646
intro 14647
intro 14648
gen 14649
mp 14583 1722 14650
= 8 14571
imp 14652 89
all 14653
imp 14654 89
spec 8785 1 8786
spec 9855 14154 14656
mp 131 14657 1722
spec 469 1 1722
spec 468 6 14659
mp 14598 14660 14602
mp 14655 14658 14661
mp 14587 14651 14662
intro 14663
mp 14590 14604 14664
intro 14665
mp 14593 14594 14666
intro 14667
intro 14668
mp 131 1722 1722
intro 14670
intro 14671
mp 601 1722 14672
intro 14673
dne 14674
mp 131 14669 14675
intro 14676
mp 599 1722 1722
intro 14678
intro 14679
mp 601 1722 14680
intro 14681
dne 14682
mp 599 14677 14683
intro 14684
mp 602 1722 1722
intro 14686
intro 14687
mp 604 1722 14688
intro 14689
dne 14690
mp 602 14685 14691
intro 14692
mp 604 1722 8946
intro 14694
dne 14695
mp 463 14693 14696
intro 14697
mp 605 14698 1722
mp 14570 1722 14699
intro 14700
gen 14701
mp 607 1722 14702
intro 14703
dne 14704
intro 14705
gen 14706
mp 14500 14554 14707
gen 14708
mp 610 14483 14709
intro 14710
+ 1765 1
= 14712 12938
imp 14713 89
all 14714
imp 14715 89
= 5986 18
imp 14717 89
all 14718
imp 14719 89
imp 14720 9853
all 14721
spec 176 5 1722
spec 14722 1 14723
spec 174 51 14724
= 179 12938
imp 14726 89
all 14727
imp 14728 89
= 14712 178
imp 14730 89
all 14731
imp 14732 89
+ 1766 1
= 14734 256
imp 14735 89
all 14736
imp 14737 89
= 14734 5
imp 14739 89
all 14740
imp 14741 89
imp 9046 14742
imp 14738 14743
+ 10556 1
= 14745 17
imp 14746 89
all 14747
imp 14748 89
= 14745 5
imp 14750 89
all 14751
imp 14752 89
imp 118 14753
imp 14749 14754
all 14755
spec 135 12938 1722
spec 14756 6 14757
spec 14744 12964 14758
= 12938 6
imp 12941 14742
spec 120 12938 1722
spec 14761 6 14762
refl 6
law 14764
subst 14605 6 10544 12953 14765
subst 12941 10544 6 14766 12939
mp 14760 14763 14767
mp 14733 14759 14768
= 7 12938
imp 14770 89
all 14771
imp 14772 89
= 429 178
imp 14774 89
all 14775
imp 14776 89
imp 196 9046
imp 14777 14778
spec 9055 203 9056
spec 14779 12964 14780
mp 183 14781 1722
= 203 12964
imp 12963 196
spec 120 203 1722
spec 14784 12964 14785
subst 12967 12964 351 12966 12981
subst 12963 351 12964 14787 12983
mp 14783 14786 14788
mp 14773 14782 14789
mp 14729 14769 14790
mp 14716 14725 14791
intro 14792
gen 14793
gen 14794
mp 592 14711 14795
intro 14796
= 1180 622
imp 14798 89
all 14799
imp 14800 89
* 122 64
= 14802 69
spec 14799 64 1722
* 137 5186
= 14805 1
* 577 5
* 1178 17
= 14808 4928
refl 14807
law 14810
subst 14809 577 17 1722 14811
= 1 14808
spec 11719 1 11720
spec 5119 5 14814
subst 14813 14807 14802 14815 14811
subst 14806 14807 69 14812 14816
mp 14803 14804 14817
intro 14818
mp 14801 1722 14819
intro 14820
gen 14821
mp 580 1722 14822
intro 14823
dne 14824
intro 14825
gen 14826
gen 14827
gen 14828
mp 589 14797 14829
intro 14830
+ 12504 1
= 14832 69
imp 14833 89
all 14834
imp 14835 89
= 351 12504
imp 14837 89
all 14838
imp 14839 89
= 14832 5
imp 14841 89
all 14842
imp 14843 89
imp 14844 463
imp 14840 14845
spec 14535 12504 14536
spec 14846 59 14847
= 51 12504
= 51 1
imp 14850 463
spec 120 51 1722
spec 14851 12504 14852
= 1 12504
refl 12504
law 14855
subst 14854 12504 51 12519 14856
mp 14849 14853 14857
mp 14840 14848 14858
= 14832 158
imp 14860 89
all 14861
imp 14862 89
imp 463 14863
imp 747 14864
= 9922 1178
imp 14866 89
all 14867
imp 14868 89
imp 118 14869
imp 633 14870
all 14871
spec 9937 5 9938
spec 14872 51 14873
spec 14865 1 14874
mp 568 14875 1722
mp 463 14876 1722
mp 14836 14859 14877
intro 14878
intro 14879
gen 14880
gen 14881
mp 576 14831 14882
intro 14883
imp 311 89
all 14885
+ 724 5
= 14887 17
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 335 14892
imp 14893 89
imp 14894 89
all 14895
imp 14896 89
* 203 5
spec 552 14898 1722
spec 14897 17 14899
imp 343 89
all 14901
imp 14902 89
spec 14901 1 1722
= 14887 235
imp 14905 89
all 14906
imp 14907 89
imp 14908 89
imp 335 14909
imp 14910 89
imp 14911 343
* 650 1
+ 14913 5
= 14914 766
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 8648 14919
imp 14920 89
imp 14921 9021
all 14922
= 304 773
imp 14924 89
all 14925
imp 14926 89
imp 14927 89
imp 293 14928
imp 14929 89
= 773 295
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
imp 293 14935
imp 14936 89
imp 14930 14937
all 14938
all 14939
spec 557 122 1722
spec 14940 17 14941
spec 14923 5 14942
spec 14912 1 14943
mp 311 14944 1722
mp 302 14904 14945
intro 14946
mp 14903 1722 14947
intro 14948
gen 14949
mp 14886 14900 14950
intro 14951
dne 14952
gen 14953
gen 14954
gen 14955
mp 564 14884 14956
intro 14957
mp 293 1722 1722
intro 14959
intro 14960
mp 310 1722 14961
intro 14962
dne 14963
mp 293 1722 14964
mp 308 1722 1722
intro 14966
intro 14967
mp 310 1722 14968
intro 14969
dne 14970
spec 326 1 1722
+ 9790 17
= 14973 42
= 724 323
spec 66 289 1722
spec 14975 1 14976
refl 304
law 14978
subst 14974 303 294 14977 14979
= 1 14973
subst 14981 304 137 1722 14979
subst 4303 304 295 14980 14982
mp 296 14972 14983
intro 14984
mp 328 1722 14985
intro 14986
gen 14987
mp 307 14971 14988
intro 14989
dne 14990
mp 299 14965 14991
intro 14992
intro 14993
gen 14994
gen 14995
gen 14996
gen 14997
mp 558 14958 14998
intro 14999
= 274 178
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 273 15005
imp 15006 89
imp 15007 89
all 15008
imp 15009 89
imp 551 15010
all 15011
= 7 178
imp 15013 89
all 15014
imp 15015 89
+ 13691 5
= 15017 0
imp 15018 89
all 15019
imp 15020 89
imp 15021 89
imp 15016 15022
imp 15023 89
imp 15024 89
all 15025
imp 15026 89
ind 551
+ 58 0
= 15029 0
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 525 15034
imp 15035 89
spec 15025 0 1722
* 203 0
+ 15038 0
= 15039 0
spec 15031 0 1722
* 6 0
+ 15042 0
= 15043 1
mul0 203
law 15045
add0 15038
law 15047
subst 15044 15038 0 15046 15048
mp 15040 15041 15049
intro 15050
mp 15033 14527 15051
intro 15052
mp 15036 15037 15053
intro 15054
mp 15027 15028 15055
+ 244 5
= 15057 256
imp 15058 89
all 15059
imp 15060 89
imp 15061 89
imp 12014 15062
imp 15063 89
imp 15064 89
all 15065
imp 15066 89
mp 545 1722 1722
intro 15068
intro 15069
mp 547 1722 15070
intro 15071
dne 15072
+ 13109 5
= 15074 233
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 12105 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
= 6 256
imp 15085 89
+ 4082 1
= 15087 233
imp 15088 89
all 15089
imp 15090 89
+ 244 178
= 15092 256
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 15091 15097
imp 15098 89
spec 15082 6 1722
imp 12937 89
= 385 5
imp 15102 89
all 15103
imp 15104 89
imp 15101 15105
imp 9046 15106
spec 220 6 1722
spec 15107 256 15108
mp 8989 15109 1722
mp 15086 15110 1722
mp 15091 1722 15111
+ 261 6
= 15113 178
spec 15094 1 1722
+ 241 178
= 15116 1
s 274
+ 241 17
s 15119
= 15120 203
refl 15118
law 15122
subst 15121 274 17 1722 15123
addS 261 5
law 15125
subst 15117 15118 178 15124 15126
mp 15114 15115 15127
intro 15128
mp 15096 15112 15129
intro 15130
mp 15099 15100 15131
intro 15132
mp 15084 1722 15133
intro 15134
+ 244 0
= 15136 256
imp 15137 89
all 15138
imp 15139 89
imp 15140 89
imp 9911 15141
imp 15142 89
spec 15082 0 1722
spec 525 122 1722
mp 9911 1722 15145
* 256 203
+ 15147 0
= 15148 178
spec 15138 203 1722
* 233 6
+ 15151 0
= 15152 1
+ 261 256
+ 241 233
= 15155 1
+ 64 1
+ 64 178
= 15157 15158
= 1 233
subst 14605 6 256 1722 14765
refl 256
law 15162
subst 15160 256 6 15161 15163
+ 58 6
refl 15165
law 15166
subst 15159 6 256 15164 15167
subst 15156 15113 178 15127 15168
mulS 256 1
law 15170
add0 15147
law 15172
subst 15153 15147 15154 15171 15173
subst 15153 15154 178 15169 15174
mp 15149 15150 15175
intro 15176
mp 15140 15146 15177
intro 15178
mp 15143 15144 15179
intro 15180
mp 15084 1722 15181
intro 15182
mp 15086 15135 15183
intro 15184
dne 15185
mp 15084 1722 15186
intro 15187
gen 15188
mp 544 15073 15189
intro 15190
dne 15191
intro 15192
mp 273 1722 1722
intro 15194
intro 15195
mp 547 1722 15196
intro 15197
dne 15198
mp 273 15193 15199
mp 15067 1722 15200
intro 15201
gen 15202
mp 550 1722 15203
intro 15204
dne 15205
intro 15206
gen 15207
mp 15012 15056 15208
gen 15209
mp 553 15000 15210
intro 15211
s 367
s 15213
= 15214 359
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 357 15219
imp 15220 89
= 15214 376
imp 15222 89
all 15223
imp 15224 89
imp 15225 89
imp 374 15226
imp 15227 89
= 15214 324
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
imp 322 15233
imp 15234 89
= 15214 397
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
imp 395 15240
imp 15241 89
= 15214 415
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
imp 413 15247
imp 15248 89
imp 15242 15249
imp 15235 15250
imp 389 15251
all 15252
all 15253
all 15254
imp 15228 89
imp 15255 15256
imp 15257 89
imp 15258 89
imp 15228 15259
imp 15260 89
imp 15261 89
imp 15221 15262
imp 15263 89
imp 15264 89
all 15265
imp 15266 89
spec 539 15214 1722
s 12504
= 351 15269
imp 15270 89
all 15271
imp 15272 89
* 1 15269
+ 15274 0
= 15214 15275
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
imp 15273 15280
imp 15281 89
* 367 51
s 15283
= 368 15284
imp 15285 89
all 15286
imp 15287 89
* 1 15284
+ 15289 51
= 15214 15290
imp 15291 89
all 15292
imp 15293 89
imp 15294 89
imp 15288 15295
imp 15296 89
* 256 51
s 15298
= 179 15299
imp 15300 89
all 15301
imp 15302 89
* 1 15299
+ 15304 17
= 15214 15305
imp 15306 89
all 15307
imp 15308 89
imp 15309 89
imp 15303 15310
imp 15311 89
* 384 51
s 15313
= 7 15314
imp 15315 89
all 15316
imp 15317 89
* 1 15314
+ 15319 5
= 15214 15320
imp 15321 89
all 15322
imp 15323 89
imp 15324 89
imp 15318 15325
imp 15326 89
* 407 51
s 15328
= 406 15329
imp 15330 89
all 15331
imp 15332 89
* 1 15329
+ 15334 18
= 15214 15335
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 15333 15340
imp 15341 89
imp 15327 15342
imp 15312 15343
imp 389 15344
all 15345
all 15346
all 15347
imp 15297 89
imp 15348 15349
imp 15350 89
imp 15351 89
imp 15297 15352
imp 15353 89
imp 15354 89
imp 15282 15355
imp 15356 89
spec 15265 51 1722
+ 51 51
= 15359 15269
spec 15271 51 1722
= 1 15269
= 15269 1
= 1 15359
= 15359 1
+ 51 0
s 15366
= 15367 203
add0 51
law 15369
refl 15367
law 15371
subst 15368 15366 51 15370 15372
addS 51 0
law 15374
subst 15365 15367 367 15373 15375
refl 15359
law 15377
subst 15364 15359 367 15376 15378
= 15269 203
refl 15269
law 15381
subst 15380 12504 51 12519 15382
subst 15363 367 15359 15379 15383
subst 15362 15269 15359 15384 15382
mp 15360 15361 15385
intro 15386
mp 15273 1722 15387
* 367 15269
+ 15389 0
= 15214 15390
spec 15277 367 1722
= 15214 1
+ 51 15359
+ 51 15394
= 1 15390
= 15390 1
+ 15395 0
add0 15395
law 15399
= 15390 12969
= 15389 1
* 15359 15359
= 15403 1
+ 15359 15359
+ 15359 1
= 15406 14177
spec 12395 51 12396
spec 15407 15359 15408
* 51 15359
+ 15410 15410
= 15411 1
+ 15359 15410
= 15413 15406
= 15410 1
+ 12504 12504
= 15416 1
+ 51 12504
= 15418 351
refl 15418
law 15420
subst 15419 12504 51 12519 15421
+ 1 12504
= 15416 15423
refl 15416
law 15425
subst 15424 12504 51 12519 15426
subst 15417 15418 15359 15422 15427
spec 12526 51 12527
subst 15415 15416 15359 15428 15429
refl 15413
law 15431
subst 15414 15410 15359 15430 15432
+ 1 15410
= 15411 15434
refl 15411
law 15436
subst 15435 15410 15359 15430 15437
subst 15412 15413 15405 15433 15438
* 15359 1
+ 55 55
= 15440 15441
spec 10548 51 10549
spec 15442 15359 15443
subst 15404 15411 15405 15439 15444
subst 15404 15405 15395 15409 15445
* 15359 15269
= 15447 15440
refl 15447
law 15449
subst 15448 15269 15359 15384 15450
= 15389 15274
refl 15389
law 15453
subst 15452 367 15359 15379 15454
subst 15402 15447 15403 15451 15455
subst 15402 15403 15395 15446 15456
refl 15390
law 15458
subst 15401 15389 15395 15457 15459
subst 15397 15398 15395 15400 15460
subst 15396 15390 15395 15461 15459
+ 15394 51
= 15463 1
+ 15359 51
+ 51 15465
= 15466 351
spec 15407 51 15408
refl 15466
law 15469
subst 15467 15465 15394 15468 15470
+ 15394 1
+ 51 15406
= 15472 15473
spec 12395 15359 12396
spec 15474 51 15475
subst 15464 15466 15395 15471 15476
s 15394
= 1 15463
+ 15394 0
s 15480
= 15481 203
add0 15394
law 15483
refl 15481
law 15485
subst 15482 15480 15394 15484 15486
addS 15394 0
law 15488
subst 15464 15481 15478 15487 15489
refl 15463
law 15491
subst 15479 15463 15478 15490 15492
= 15214 203
= 15213 1
s 15359
= 1 15465
= 15465 1
+ 15359 0
s 15499
= 15500 203
add0 15359
law 15502
refl 15500
law 15504
subst 15501 15499 15359 15503 15505
addS 15359 0
law 15507
subst 15498 15500 15496 15506 15508
refl 15465
law 15510
subst 15497 15465 15496 15509 15511
= 15213 203
refl 15213
law 15514
subst 15513 367 15359 15379 15515
subst 15495 15496 15465 15512 15516
subst 15495 15465 15394 15468 15517
refl 15214
law 15519
subst 15494 15213 15394 15518 15520
subst 15393 15478 15463 15493 15521
subst 15393 15463 15395 15477 15522
subst 15393 15395 15390 15462 15523
mp 15391 15392 15524
intro 15525
mp 15279 15388 15526
intro 15527
mp 15282 1722 15528
+ 367 51
= 15530 15284
spec 15286 51 1722
= 15530 1
= 1 15284
= 15284 1
= 15284 203
= 15283 1
* 15359 51
= 15538 1
spec 15442 51 15443
subst 15539 15416 15359 15428 15540
= 15283 52
refl 15283
law 15543
subst 15542 367 15359 15379 15544
subst 15537 15538 15359 15541 15545
refl 15284
law 15547
subst 15536 15283 15359 15546 15548
subst 15535 15496 15465 15512 15549
subst 15535 15465 15394 15468 15550
subst 15534 15284 15394 15551 15548
= 15530 12964
refl 15530
law 15554
subst 15553 367 15359 15379 15555
subst 15533 15465 15394 15468 15556
subst 15533 15394 15284 15552 15557
mp 15531 15532 15558
intro 15559
mp 15288 1722 15560
* 51 15284
+ 15562 51
= 15214 15563
spec 15292 51 1722
= 1 15563
= 15563 1
= 15563 12964
= 15562 1
* 51 15394
= 15570 1
+ 12504 15410
= 15572 1
+ 51 15410
= 15574 351
refl 15574
law 15576
subst 15575 15410 15359 15430 15577
= 15572 15434
refl 15572
law 15580
subst 15579 12504 51 12519 15581
subst 15573 15574 15394 15578 15582
spec 12526 15359 12527
subst 15571 15572 15394 15583 15584
= 15562 55
refl 15562
law 15587
subst 15586 15284 15394 15551 15588
subst 15569 15570 15394 15585 15589
refl 15563
law 15591
subst 15568 15562 15394 15590 15592
subst 15567 15463 15395 15477 15593
subst 15566 15563 15395 15594 15592
subst 15393 15395 15563 15595 15523
mp 15564 15565 15596
intro 15597
mp 15294 15561 15598
intro 15599
mp 15297 1722 15600
= 385 256
imp 15602 89
all 15603
imp 15604 89
spec 191 178 1722
= 3889 51
imp 15607 89
all 15608
imp 15609 89
imp 463 4068
imp 15610 15611
spec 4081 51 4083
spec 15612 178 15613
mp 389 15614 1722
mp 9907 15615 9942
mp 15605 15606 15616
intro 15617
dne 15618
intro 15619
intro 15620
intro 15621
gen 15622
gen 15623
gen 15624
mp 15348 1722 15625
mp 15297 15626 15600
intro 15627
mp 15351 15601 15628
intro 15629
mp 15354 15529 15630
intro 15631
mp 15357 15358 15632
intro 15633
mp 15267 15268 15634
intro 15635
mp 541 15212 15636
intro 15637
imp 107 525
spec 185 0 1722
spec 15639 1 15640
mp 107 15641 6331
gen 15642
mp 526 15638 15643
intro 15644
imp 502 15251
all 15646
all 15647
all 15648
imp 15221 89
imp 15649 15650
imp 15651 89
imp 15652 89
imp 15228 15653
imp 15654 89
imp 15655 89
imp 15221 15656
imp 15657 89
imp 15658 89
all 15659
imp 15660 89
spec 519 15214 1722
imp 502 15344
all 15663
all 15664
all 15665
imp 15282 89
imp 15666 15667
imp 15668 89
imp 15669 89
imp 15297 15670
imp 15671 89
imp 15672 89
imp 15282 15673
imp 15674 89
spec 15659 51 1722
= 2 256
imp 15677 89
all 15678
imp 15679 89
= 3889 0
imp 15681 89
all 15682
imp 15683 89
imp 107 4068
imp 15684 15685
spec 4081 0 4083
spec 15686 178 15687
mp 502 15688 1722
spec 107 178 1722
mp 15680 15689 15690
mp 15605 15606 15691
intro 15692
dne 15693
intro 15694
intro 15695
intro 15696
gen 15697
gen 15698
gen 15699
mp 15666 1722 15700
mp 15282 15701 15528
intro 15702
mp 15669 15601 15703
intro 15704
mp 15672 15529 15705
intro 15706
mp 15675 15676 15707
intro 15708
mp 15661 15662 15709
intro 15710
mp 521 15645 15711
intro 15712
spec 491 1 1722
spec 490 51 15714
mp 496 15715 1722
spec 92 1 1722
mp 92 15716 15717
intro 15718
gen 15719
mp 498 15713 15720
intro 15721
imp 4574 89
imp 596 2930
imp 131 15724
spec 224 5 1722
spec 15725 1 15726
imp 202 131
imp 1122 15728
spec 477 5 1722
spec 15729 1 15730
mp 474 15731 1722
mp 202 15732 1722
mp 118 15727 15733
spec 477 1 1722
spec 476 5 15735
mp 488 15736 1722
mp 15723 15737 1722
mp 214 15734 15738
mp 114 1722 15739
intro 15740
subst 1987 5 0 1722 2367
subst 114 0 5 15742 1722
intro 15743
= 48 17
imp 15745 89
all 15746
imp 15747 89
spec 483 5 1722
subst 685 1 0 1722 1722
mp 15748 15749 15750
mp 4574 15744 15751
subst 1870 1 5 15752 1874
mp 114 1722 15753
intro 15754
mp 202 15741 15755
intro 15756
dne 15757
mp 114 1722 15758
intro 15759
subst 2930 0 1 14476 1722
intro 15761
spec 483 1 1722
subst 488 5 0 1722 1722
mp 482 15763 15764
mp 201 15762 15765
mp 114 1722 15766
intro 15767
mp 15723 15760 15768
intro 15769
dne 15770
intro 15771
intro 15772
gen 15773
gen 15774
mp 492 15722 15775
intro 15776
spec 49 1 1722
* 0 5
= 1 15779
refl 48
law 15781
subst 15780 48 5 1722 15782
subst 2930 48 0 15778 15783
mp 4574 1722 15784
intro 15785
gen 15786
mp 481 1722 15787
intro 15788
dne 15789
intro 15790
gen 15791
mp 484 15777 15792
intro 15793
+ 158 1
= 15795 17
imp 15796 89
all 15797
imp 15798 89
= 123 158
imp 15800 89
all 15801
imp 15802 89
= 138 156
imp 15804 89
all 15805
imp 15806 89
= 157 5
imp 15808 89
all 15809
imp 15810 89
imp 15811 815
imp 15807 15812
spec 8785 70 8786
spec 15813 5 15814
= 138 1178
imp 15816 89
all 15817
imp 15818 89
imp 463 15819
spec 469 17 1722
spec 15820 1 15821
imp 14471 463
imp 107 15823
spec 220 0 1722
spec 15824 1 15825
mp 107 15826 6331
refl 0
law 15828
subst 201 0 1 1722 15829
mp 201 1722 15830
intro 15831
mp 14471 15827 15832
mp 463 15822 15833
mp 15803 15815 15834
imp 4927 15811
spec 120 70 1722
spec 15836 5 15837
mp 471 15838 1722
mp 15799 15835 15839
intro 15840
= 158 577
subst 15842 1 0 1722 4947
subst 4927 1965 0 1981 15843
subst 2930 70 0 15844 4948
mp 4574 1722 15845
intro 15846
mp 202 15841 15847
mp 127 1722 15848
intro 15849
gen 15850
mp 473 1722 15851
intro 15852
dne 15853
intro 15854
intro 15855
gen 15856
gen 15857
mp 478 15794 15858
intro 15859
+ 1963 1
= 15861 69
imp 15862 89
all 15863
imp 15864 89
= 25 1963
imp 15866 89
all 15867
imp 15868 89
= 123 1955
imp 15870 89
all 15871
imp 15872 89
+ 1955 1
= 15874 5
imp 15875 89
all 15876
imp 15877 89
imp 15878 131
imp 15873 15879
spec 9856 10381 9857
spec 15880 59 15881
= 5 10381
imp 2930 131
spec 120 5 1722
spec 15884 10381 15885
= 1 1963
refl 10381
law 15888
subst 15887 10381 5 10406 15889
mp 15883 15886 15890
mp 15869 15882 15891
= 15874 158
imp 15893 89
all 15894
imp 15895 89
imp 463 15896
imp 12036 15897
= 157 1178
imp 15899 89
all 15900
imp 15901 89
imp 118 15902
imp 9903 15903
all 15904
= 5171 122
imp 15906 89
all 15907
imp 15908 89
= 6145 158
imp 15910 89
all 15911
imp 15912 89
imp 118 15913
imp 15909 15914
all 15915
all 15916
spec 167 5 1722
spec 15917 5 15918
spec 15905 51 15919
spec 15898 1 15920
mp 8981 15921 8983
mp 463 15922 1722
mp 15865 15892 15923
intro 15924
gen 15925
gen 15926
mp 470 15860 15927
intro 15928
= 5 51
= 17 51
= 234 6599
imp 15932 89
all 15933
imp 15934 89
+ 6604 137
= 122 15936
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 15935 15941
imp 15942 89
imp 7153 3480
imp 15943 15944
= 179 3797
imp 15946 89
all 15947
imp 15948 89
+ 3802 17
= 137 15950
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 15949 15955
imp 15956 89
= 7 3797
imp 15958 89
all 15959
imp 15960 89
+ 3802 5
= 137 15962
imp 15963 89
all 15964
imp 15965 89
imp 15966 89
imp 15961 15967
imp 15968 89
imp 15969 114
imp 15957 15970
all 15971
spec 347 51 4652
spec 15972 17 15973
spec 15945 51 15974
mp 441 15975 1722
mp 383 15976 1722
intro 15977
mp 441 1722 1722
intro 15979
intro 15980
mp 443 1722 15981
intro 15982
dne 15983
mp 441 15978 15984
intro 15985
mp 428 1722 1722
intro 15987
intro 15988
mp 443 1722 15989
intro 15990
dne 15991
mp 428 15986 15992
intro 15993
mp 444 1722 1722
intro 15995
intro 15996
mp 446 1722 15997
intro 15998
dne 15999
mp 444 15994 16000
intro 16001
mp 446 1722 4534
intro 16003
dne 16004
mp 383 16002 16005
intro 16006
mp 447 1722 1722
intro 16008
intro 16009
mp 449 1722 16010
intro 16011
dne 16012
mp 447 16007 16013
intro 16014
mp 449 1722 4550
intro 16016
dne 16017
mp 366 16015 16018
intro 16019
mp 450 16020 1722
mp 15931 1722 16021
intro 16022
gen 16023
mp 452 1722 16024
intro 16025
dne 16026
mp 15930 1722 16027
intro 16028
gen 16029
mp 455 1722 16030
intro 16031
dne 16032
intro 16033
gen 16034
mp 459 15929 16035
intro 16036
+ 724 17
= 16038 235
imp 16039 89
all 16040
imp 16041 89
imp 16042 89
imp 322 16043
imp 16044 89
+ 9964 122
= 16046 766
imp 16047 89
all 16048
imp 16049 89
imp 16050 89
imp 9771 16051
imp 16052 89
+ 9964 5
= 16054 766
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
imp 7490 16059
imp 16060 89
imp 16061 2930
imp 16053 16062
+ 9976 17
= 16064 773
imp 16065 89
all 16066
imp 16067 89
imp 16068 89
imp 9148 16069
imp 16070 89
= 7 9144
imp 16072 89
all 16073
imp 16074 89
+ 9976 5
= 16076 773
imp 16077 89
all 16078
imp 16079 89
imp 16080 89
imp 16075 16081
imp 16082 89
imp 16083 114
imp 16071 16084
all 16085
= 262 869
imp 16087 89
all 16088
imp 16089 89
imp 16090 89
imp 260 16091
imp 16092 89
= 274 869
imp 16094 89
all 16095
imp 16096 89
imp 16097 89
imp 273 16098
imp 16099 89
imp 16100 114
imp 16093 16101
all 16102
all 16103
spec 286 137 1722
spec 16104 288 16105
spec 16086 5 16106
spec 16063 1 16107
imp 7499 16061
+ 9998 5
= 16110 773
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 772 16115
imp 16116 89
imp 782 16117
all 16118
= 869 295
imp 16120 89
all 16121
imp 16122 89
imp 16123 89
imp 293 16124
imp 16125 89
= 304 869
imp 16127 89
all 16128
imp 16129 89
imp 16130 89
imp 293 16131
imp 16132 89
imp 16126 16133
all 16134
all 16135
spec 315 137 1722
spec 16136 122 16137
spec 16119 17 16138
spec 16109 5 16139
mp 331 16140 1722
mp 16045 16108 16141
spec 16109 1 16139
mp 343 16143 1722
mp 14911 16142 16144
intro 16145
intro 16146
gen 16147
gen 16148
gen 16149
gen 16150
gen 16151
mp 350 16037 16152
intro 16153
mp 301 1722 14961
intro 16155
dne 16156
mp 293 1722 16157
spec 16040 1 1722
= 14973 1
subst 16160 295 137 9712 14980
mp 305 16159 16161
intro 16162
mp 16042 1722 16163
intro 16164
gen 16165
mp 298 9705 16166
intro 16167
dne 16168
mp 308 16158 16169
intro 16170
intro 16171
gen 16172
gen 16173
gen 16174
gen 16175
mp 316 16154 16176
intro 16177
imp 246 89
all 16179
= 242 15119
= 5031 1771
imp 16182 3173
= 5172 13
= 235 5
imp 16184 16185
all 16186
spec 46 122 1722
spec 16187 17 16188
spec 16183 241 16189
+ 3617 137
= 16191 1
+ 13109 122
+ 3617 122
= 16193 16194
= 429 236
imp 16196 89
all 16197
imp 16198 89
= 234 1302
imp 16200 89
all 16201
imp 16202 89
+ 985 122
= 16204 766
+ 13109 137
= 16206 766
imp 16207 214
imp 16205 16208
imp 16203 16209
= 1529 937
imp 16211 89
all 16212
imp 16213 89
+ 1303 137
= 16215 773
* 1302 1
+ 16217 235
= 16218 773
imp 16219 214
imp 16216 16220
imp 16214 16221
all 16222
= 2042 1015
imp 16224 89
all 16225
imp 16226 89
+ 1650 235
= 16228 869
* 937 1
+ 16230 17
= 16231 869
imp 16232 214
imp 16229 16233
imp 16227 16234
all 16235
all 16236
= 234 1333
imp 16238 89
all 16239
imp 16240 89
+ 2123 122
= 16242 902
* 1015 1
+ 16244 17
= 16245 902
imp 16246 214
imp 16243 16247
imp 16241 16248
all 16249
all 16250
all 16251
= 242 1641
= 245 1641
imp 16254 214
imp 16253 16255
imp 240 16256
all 16257
all 16258
all 16259
all 16260
spec 254 235 1722
spec 16261 137 16262
spec 16252 17 16263
spec 16237 122 16264
spec 16223 1 16265
spec 16210 5 16266
mp 16199 16267 1722
mp 246 16268 1722
mp 243 16269 1722
mp 118 15727 16270
= 1529 1302
imp 16272 89
all 16273
imp 16274 89
= 16191 766
= 16193 766
imp 16277 596
imp 16276 16278
imp 16275 16279
= 2042 937
imp 16281 89
all 16282
imp 16283 89
+ 1303 235
= 16285 773
+ 16217 137
= 16287 773
imp 16288 214
imp 16286 16289
imp 16284 16290
all 16291
= 3211 1015
imp 16293 89
all 16294
imp 16295 89
+ 1650 766
= 16297 869
imp 16298 16233
imp 16296 16299
all 16300
all 16301
spec 16252 122 16263
spec 16302 17 16303
spec 16292 5 16304
spec 16280 1 16305
mp 240 16306 1722
mp 243 16307 1722
mp 246 16308 1722
mp 214 16271 16309
subst 1987 5 1 16310 2367
subst 1870 1 5 16311 1874
refl 15119
law 16313
subst 16195 5 1 16312 16314
= 1 16204
refl 245
law 16317
subst 16316 245 235 1722 16318
subst 3175 245 15119 16315 16319
subst 16192 235 15119 16320 1722
mp 16181 16190 16321
mp 2986 1722 16322
intro 16323
gen 16324
mp 16180 1722 16325
intro 16326
dne 16327
mp 37 1722 16328
intro 16329
gen 16330
mp 265 1722 16331
intro 16332
dne 16333
intro 16334
mp 278 1722 1722
intro 16336
intro 16337
mp 280 1722 16338
intro 16339
dne 16340
mp 278 16335 16341
intro 16342
mp 280 1722 15196
intro 16344
dne 16345
mp 273 16343 16346
intro 16347
mp 281 16348 1722
intro 16349
mp 266 1722 1722
intro 16351
intro 16352
mp 268 1722 16353
intro 16354
dne 16355
mp 266 16350 16356
intro 16357
mp 260 1722 1722
intro 16359
intro 16360
mp 268 1722 16361
intro 16362
dne 16363
mp 260 16358 16364
intro 16365
mp 269 16366 1722
intro 16367
intro 16368
gen 16369
gen 16370
gen 16371
gen 16372
mp 287 16178 16373
intro 16374
s 16191
+ 16376 1
= 16377 16191
imp 16378 89
all 16379
imp 16380 89
spec 191 242 1722
+ 16204 1
= 16383 16191
imp 16384 89
all 16385
imp 16386 89
= 16377 16204
imp 16388 89
all 16389
imp 16390 89
+ 3862 235
s 16392
+ 16393 1
* 1302 17
+ 16395 137
= 16394 16396
imp 16397 89
all 16398
imp 16399 89
+ 16396 1
= 16401 5
imp 16402 89
all 16403
imp 16404 89
= 16394 5
imp 16406 89
all 16407
imp 16408 89
imp 16405 16409
imp 16400 16410
+ 4380 766
s 16412
+ 16413 1
= 16414 17
imp 16415 89
all 16416
imp 16417 89
= 16414 5
imp 16419 89
all 16420
imp 16421 89
imp 118 16422
imp 16418 16423
all 16424
s 242
spec 135 16426 1722
spec 16425 245 16427
spec 16411 242 16428
+ 3617 236
+ 16430 1
= 16431 16204
imp 16432 89
all 16433
imp 16434 89
= 16377 16430
imp 16436 89
all 16437
imp 16438 89
+ 3862 1302
= 16394 16440
imp 16441 89
all 16442
imp 16443 89
+ 16440 1
= 16445 5
imp 16446 89
all 16447
imp 16448 89
imp 16449 16409
imp 16444 16450
spec 16425 15155 16427
spec 16451 245 16452
+ 3617 233
+ 16454 1
= 16455 16430
imp 16456 89
all 16457
imp 16458 89
= 16377 16454
imp 16460 89
all 16461
imp 16462 89
+ 3862 236
= 16394 16464
imp 16465 89
all 16466
imp 16467 89
+ 16464 1
= 16469 5
imp 16470 89
all 16471
imp 16472 89
imp 16473 16409
imp 16468 16474
+ 241 256
spec 16425 16476 16427
spec 16475 15155 16477
= 16426 16476
= 16376 1
imp 16480 16409
spec 120 16426 1722
spec 16481 16476 16482
= 1 16454
addS 241 122
law 16485
refl 16476
law 16487
subst 16484 16476 16426 16486 16488
mp 16479 16483 16489
mp 16463 16478 16490
+ 3617 1
= 16492 3617
imp 16493 89
all 16494
imp 16495 89
+ 3862 1
= 16497 3862
imp 16498 89
all 16499
imp 16500 89
+ 3862 5
= 16469 16502
imp 16503 89
all 16504
imp 16505 89
imp 7689 16506
imp 16501 16507
+ 4380 1
= 16509 4380
imp 16510 89
all 16511
imp 16512 89
+ 4380 17
+ 16514 1
+ 4380 5
= 16515 16516
imp 16517 89
all 16518
imp 16519 89
imp 118 16520
imp 16513 16521
all 16522
+ 4430 1
= 16524 122
imp 16525 89
all 16526
imp 16527 89
+ 4430 17
+ 16529 1
= 16530 145
imp 16531 89
all 16532
imp 16533 89
imp 118 16534
imp 16528 16535
all 16536
all 16537
spec 154 241 1722
spec 16538 241 16539
spec 16523 256 16540
spec 16508 233 16541
spec 102 241 1722
mp 16496 16542 16543
mp 240 16544 1722
mp 16459 16491 16545
mp 16439 16453 16546
+ 985 1
= 16548 16204
imp 16549 89
all 16550
imp 16551 89
= 16431 985
imp 16553 89
all 16554
imp 16555 89
= 16445 16395
imp 16557 89
all 16558
imp 16559 89
+ 16395 1
= 16561 5
imp 16562 89
all 16563
imp 16564 89
imp 16565 16449
imp 16560 16566
+ 4380 937
+ 16568 1
= 16569 17
imp 16570 89
all 16571
imp 16572 89
= 16569 5
imp 16574 89
all 16575
imp 16576 89
imp 118 16577
imp 16573 16578
all 16579
spec 135 15155 1722
spec 16580 244 16581
spec 16567 245 16582
* 236 178
+ 16584 1
= 16585 985
imp 16586 89
all 16587
imp 16588 89
= 16431 16584
imp 16590 89
all 16591
imp 16592 89
* 1302 256
= 16445 16594
imp 16595 89
all 16596
imp 16597 89
+ 16594 1
= 16599 5
imp 16600 89
all 16601
imp 16602 89
imp 16603 16449
imp 16598 16604
spec 16580 15151 16581
spec 16605 244 16606
= 15155 15151
= 16430 1
imp 16609 16449
spec 120 15155 1722
spec 16610 15151 16611
= 1 16584
mulS 233 5
law 16614
refl 15151
law 16616
subst 16613 15151 15155 16615 16617
mp 16608 16612 16618
mp 16593 16607 16619
= 1529 236
imp 16621 89
all 16622
imp 16623 89
= 2042 1302
imp 16625 89
all 16626
imp 16627 89
= 16599 1303
imp 16629 89
all 16630
imp 16631 89
imp 9046 16632
imp 16628 16633
= 3211 937
imp 16635 89
all 16636
imp 16637 89
* 937 17
+ 16639 1
= 16640 1650
imp 16641 89
all 16642
imp 16643 89
imp 118 16644
imp 16638 16645
all 16646
+ 1015 1
= 16648 122
imp 16649 89
all 16650
imp 16651 89
* 1015 17
+ 16653 1
= 16654 158
imp 16655 89
all 16656
imp 16657 89
imp 118 16658
imp 16652 16659
all 16660
all 16661
spec 167 233 1722
spec 16662 233 16663
spec 16647 6 16664
spec 16634 1 16665
spec 102 233 1722
mp 16624 16666 16667
mp 196 16668 1722
mp 16589 16620 16669
mp 16556 16583 16670
= 245 245
spec 16550 17 1722
mp 16672 16673 16318
intro 16674
mp 16552 16671 16675
mp 16435 16547 16676
mp 16391 16429 16677
= 245 242
= 16204 1
imp 16680 16405
spec 120 245 1722
spec 16681 242 16682
= 1 16191
refl 242
law 16685
subst 16684 242 235 1722 16686
subst 16680 235 242 16687 1722
mp 16679 16683 16688
mp 16387 16678 16689
mp 16381 16382 16690
intro 16691
imp 214 89
spec 231 1 1722
spec 230 5 16694
mp 16693 16695 1722
mp 196 16692 16696
intro 16697
dne 16698
intro 16699
intro 16700
intro 16701
gen 16702
gen 16703
gen 16704
gen 16705
gen 16706
gen 16707
mp 255 16375 16708
intro 16709
imp 1870 89
spec 219 5 12226
mp 214 16712 6229
spec 15884 1 15885
subst 1870 1 5 1722 1874
mp 114 16714 16715
mp 118 1722 16716
intro 16717
mp 16711 16713 16718
intro 16719
gen 16720
gen 16721
mp 232 16710 16722
intro 16723
spec 9055 1 9056
spec 11991 5 16725
spec 9412 1 9413
mp 118 16727 1722
mp 197 16728 1722
mp 196 16726 16729
mp 214 16730 1722
mp 9037 9038 16731
intro 16732
dne 16733
intro 16734
intro 16735
gen 16736
gen 16737
mp 225 16724 16738
intro 16739
mp 202 14469 1722
= 234 122
imp 16742 89
all 16743
imp 16744 89
spec 16743 1 1722
+ 233 5
= 16747 1
= 1 143
refl 145
law 16750
subst 16749 145 17 1722 16751
subst 3425 17 145 16752 3494
= 16747 138
+ 51 1771
+ 122 203
+ 137 6
= 1 16757
= 16757 1
+ 122 351
+ 137 10544
= 16761 1
+ 51 123
+ 51 5833
= 16764 351
spec 5032 1 5033
refl 16763
law 16767
subst 16765 123 1771 16766 16768
+ 137 351
+ 51 138
= 16770 16771
spec 10787 51 10788
spec 16772 1 16773
subst 16762 16763 16755 16769 16774
= 16757 138
refl 16756
law 16777
subst 16776 203 351 12983 16778
subst 16759 16760 16755 16775 16779
subst 16758 16756 16755 16780 16778
+ 11169 1
+ 10526 5
= 16783 1
+ 10526 1
= 16785 16771
spec 12395 122 12396
spec 16786 1 16787
subst 16784 16763 16755 16769 16788
= 16747 13
refl 429
law 16791
subst 16790 256 11169 11383 16792
subst 16748 16782 16755 16789 16793
subst 16748 16755 16756 16781 16794
subst 16754 203 5 13708 16795
subst 16748 145 17 16753 16796
mp 11986 16746 16797
intro 16798
mp 16745 1722 16799
intro 16800
gen 16801
mp 206 16741 16802
intro 16803
dne 16804
mp 11989 1722 16805
intro 16806
= 122 123
= 1 1778
refl 1776
law 16810
subst 16809 1776 17 1782 16811
subst 16808 0 1 14476 16812
subst 3480 25 5 1722 16813
mp 37 1722 16814
intro 16815
dne 16816
mp 11989 1722 16817
intro 16818
mp 202 16807 16819
intro 16820
dne 16821
mp 11989 1722 16822
intro 16823
gen 16824
mp 117 1722 16825
intro 16826
dne 16827
intro 16828
intro 16829
gen 16830
gen 16831
mp 221 16740 16832
intro 16833
imp 196 89
= 8 178
imp 16836 89
all 16837
imp 16838 89
imp 16835 16839
all 16840
imp 216 16841
all 16842
imp 107 89
imp 16844 1112
all 16845
ind 216
mp 107 1722 6331
intro 16848
dne 16849
intro 16850
gen 16851
mp 16846 16847 16852
= 25 256
imp 16854 89
all 16855
imp 16856 89
spec 185 1 1722
spec 184 17 16858
imp 14562 637
spec 16860 1 1722
imp 815 7759
spec 185 17 1722
spec 16862 1 16863
mp 131 16864 1722
subst 7679 203 5 13708 16865
mp 11989 1722 16866
intro 16867
mp 600 16861 16868
mp 596 16859 16869
subst 14558 203 5 13708 16870
mp 16857 1722 16871
intro 16872
gen 16873
mp 206 16741 16874
intro 16875
dne 16876
mp 16839 1722 16877
intro 16878
spec 107 6 1722
subst 14487 0 1 14476 16880
mp 16839 1722 16881
intro 16882
mp 202 16879 16883
intro 16884
dne 16885
intro 16886
gen 16887
intro 16888
gen 16889
mp 16843 16853 16890
mp 217 16834 16891
intro 16892
= 203 0
imp 16894 89
= 6 203
imp 16896 89
all 16897
imp 16898 89
imp 16895 16899
imp 208 16900
all 16901
= 0 0
imp 16903 89
= 0 203
imp 16905 89
all 16906
imp 16907 89
imp 16904 16908
ind 208
mp 16903 1722 15829
intro 16911
dne 16912
intro 16913
mp 16909 16910 16914
= 203 203
spec 16897 1 1722
refl 203
law 16918
mp 16916 16917 16919
intro 16920
intro 16921
intro 16922
gen 16923
mp 16902 16915 16924
mp 209 16893 16925
intro 16926
mp 196 16726 1722
spec 120 1 1722
spec 119 5 16929
subst 1987 5 1 1722 2367
mp 1870 16930 16931
mp 214 16928 16932
mp 9037 9038 16933
intro 16934
intro 16935
gen 16936
gen 16937
mp 200 16927 16938
intro 16939
nz 1
law 16941
+ 5 203
= 16943 1976
+ 1 6
= 16945 12969
= 6 0
imp 16946 16947
+ 1 178
= 16949 13
= 178 5
imp 16950 16951
all 16952
spec 46 203 1722
spec 16953 0 16954
spec 16948 5 16955
+ 17 6
= 16957 1
= 1 1776
refl 1976
law 16960
subst 16959 1976 5 1978 16961
subst 12922 5 1976 16962 1722
+ 17 10544
= 16964 1
+ 17 351
= 16966 12931
spec 10631 51 10632
spec 16967 1 16968
subst 16965 11846 12919 12929 16969
= 16957 25
refl 16943
law 16972
subst 16971 203 351 12983 16973
subst 16958 11845 12919 16970 16974
subst 16958 12919 7 12958 16975
subst 16958 7 1976 16963 16976
mp 16944 16956 16977
mp 16894 16942 16978
mp 89 1722 16979
intro 16980
gen 16981
mp 189 1722 16982
intro 16983
dne 16984
intro 16985
gen 16986
mp 192 16940 16987
intro 16988
spec 14775 1 1722
+ 256 5
= 16991 203
= 1 145
refl 25
law 16994
subst 16993 25 5 1722 16995
subst 1987 5 25 16996 2367
= 16991 1
+ 51 42
s 25
= 1 3924
= 3924 1
+ 42 51
+ 1970 51
= 17004 1
+ 1 1768
spec 11847 17 11849
+ 1 1765
+ 5 1766
= 17009 8
refl 17008
law 17011
subst 17010 1765 1768 1774 17012
+ 1970 1
= 17014 10629
spec 22 17 10331
spec 17015 51 17016
subst 17005 17008 17006 17013 17017
subst 17005 17006 16999 17007 17018
s 42
= 1 17004
+ 42 0
s 17022
+ 1970 0
s 17024
= 17025 203
add0 42
law 17027
refl 17023
law 17029
subst 17026 17022 42 17028 17030
addS 42 0
law 17032
subst 17005 17023 17020 17031 17033
refl 17003
law 17035
subst 17021 17003 17020 17034 17036
= 3924 203
refl 17000
law 17039
subst 17038 25 42 5484 17040
subst 17002 17020 17003 17037 17041
subst 17002 17003 16999 17019 17042
subst 17001 17000 16999 17043 17040
+ 11169 5
= 17045 1
+ 51 145
= 17047 351
refl 12931
law 17049
subst 17048 25 42 5484 17050
= 16782 16763
spec 12395 17 12396
spec 17052 1 17053
subst 17046 12931 16999 17051 17054
= 16991 13
refl 179
law 17057
subst 17056 178 1768 1792 17058
subst 16998 12930 16999 17055 17059
subst 16998 16999 17000 17044 17060
subst 16992 25 5 16997 17061
mp 180 16990 17062
intro 17063
mp 14777 1722 17064
intro 17065
gen 17066
mp 117 1722 17067
intro 17068
dne 17069
intro 17070
gen 17071
gen 17072
mp 186 16989 17073
intro 17074
spec 140 1 1722
+ 123 5
= 17077 18
= 5986 123
= 5833 122
imp 17079 17080
= 8475 8
= 8474 5
imp 17082 17083
all 17084
spec 40 123 1722
spec 17085 17 17086
spec 17081 5 17087
+ 5833 17
= 17089 1
+ 1 1970
+ 143 5
= 1 17092
= 17092 1
+ 5748 5
= 17095 1
+ 5 1771
spec 32 122 10647
+ 17 5833
= 17099 25
refl 10629
law 17101
subst 17100 123 1771 16766 17102
+ 5748 1
+ 17 138
= 17104 17105
spec 10289 122 10290
spec 17106 1 17107
subst 17096 10629 17097 17103 17108
subst 17096 17097 17091 17098 17109
= 17092 13
refl 169
law 17112
subst 17111 145 1970 5773 17113
subst 17094 17014 17091 17110 17114
subst 17093 169 17091 17115 17113
+ 1771 5
+ 5 137
+ 17118 17
= 17119 1
+ 1 145
+ 5 143
= 17122 8
refl 17121
law 17124
subst 17123 145 1970 5773 17125
+ 17118 1
= 17127 10796
spec 22 122 10331
spec 17128 5 17129
subst 17120 17121 17091 17126 17130
= 17089 42
refl 17077
law 17133
subst 17132 123 1771 16766 17134
subst 17090 17117 17091 17131 17135
subst 17090 17091 169 17116 17136
subst 17090 169 18 1722 17137
mp 17078 17088 17138
mp 124 17076 17139
intro 17140
mp 142 1722 17141
intro 17142
gen 17143
mp 172 1722 17144
intro 17145
dne 17146
intro 17147
gen 17148
gen 17149
gen 17150
mp 177 17075 17151
intro 17152
* 235 122
+ 17154 1
= 17155 156
imp 17156 89
all 17157
imp 17158 89
* 766 137
+ 17160 1
= 17161 17154
imp 17162 89
all 17163
imp 17164 89
+ 5038 1180
+ 17154 17166
= 17167 156
spec 17163 17166 1722
+ 11026 64
+ 17160 17170
= 17171 4935
= 1 10174
refl 729
law 17174
subst 17173 729 137 1722 17175
subst 3178 137 729 17176 3180
* 10174 5
+ 11026 17178
+ 17160 17179
* 10174 1
= 17180 17181
= 1 5833
refl 123
law 17184
subst 17183 123 17 1722 17185
subst 3425 17 123 17186 3494
= 17180 1
+ 5038 11140
+ 10215 17189
+ 64 17190
* 729 123
* 10174 5833
= 1 17193
= 17193 1
+ 5 235
* 17196 1771
+ 17 766
* 17198 17118
= 17199 1
+ 64 5038
+ 10215 11140
+ 17201 17202
+ 5186 11026
* 137 766
+ 5181 17205
+ 17204 17206
= 17207 1
+ 5038 17202
+ 64 17209
+ 11026 17206
+ 5186 17211
= 17212 11044
+ 11026 10259
+ 5181 12380
= 17214 17215
spec 13389 10215 13390
spec 17216 11140 17217
refl 17210
law 17219
subst 17213 17209 17190 17218 17220
+ 17204 1
+ 5186 12380
= 17222 17223
spec 11160 5038 11161
spec 17224 17202 17225
subst 17208 17210 17191 17221 17226
* 5 1771
* 235 1771
+ 17228 17229
* 17 17118
* 766 17118
+ 17231 17232
= 17233 1
+ 17201 17229
+ 17204 17232
= 17236 17222
= 17232 1
+ 1147 17154
+ 1929 17160
= 17240 1
+ 10215 17154
+ 5181 17160
= 17243 10259
spec 10860 122 10861
refl 17242
law 17246
subst 17244 17154 11140 17245 17247
+ 1 17160
= 17240 17249
refl 17239
law 17251
subst 17250 1147 10215 10862 17252
subst 17241 17242 17202 17248 17253
* 766 8
+ 1929 1931
= 17255 17256
spec 6280 1 6281
spec 17257 122 17258
subst 17238 17239 17202 17254 17259
refl 17235
law 17261
subst 17237 17229 17202 17260 17262
+ 1 17232
= 17233 17264
= 17231 1
+ 59 5038
+ 69 11026
= 17268 13226
refl 17267
law 17270
subst 17269 59 64 12440 17271
spec 10397 1 10398
spec 72 122 17273
subst 17266 17267 17201 17272 17274
refl 17230
law 17276
subst 17265 17228 17201 17275 17277
subst 17234 17235 17203 17263 17278
* 17198 1
+ 70 1931
= 17280 17281
* 145 1
+ 577 59
= 17283 17284
all 17285
spec 80 5 1722
spec 17286 235 17287
spec 17282 1771 17288
subst 17200 17230 17203 17279 17289
subst 17200 17203 17191 17227 17290
* 17196 123
* 17198 5833
= 17293 17280
refl 17292
law 17295
subst 17294 123 1771 16766 17296
* 1 5833
= 17193 17298
spec 5553 5 5554
refl 17192
law 17301
subst 17299 729 17196 17300 17302
subst 17195 17292 17197 17297 17303
subst 17195 17197 17191 17291 17304
subst 17194 17192 17191 17305 17302
+ 10215 5038
+ 64 17307
+ 11140 17308
+ 5181 11026
+ 5186 17310
+ 17205 17311
= 17312 1
+ 11140 17307
+ 64 17314
+ 17205 17310
+ 5186 17316
= 17317 11044
= 17316 1
+ 11140 5038
+ 10215 17320
+ 17205 11026
+ 5181 17322
= 17323 10259
+ 17205 1
+ 1 17205
= 17325 17326
spec 15 11140 1722
spec 17327 5038 17328
refl 17321
law 17330
subst 17324 17320 17189 17329 17331
+ 17205 10259
+ 5181 17325
= 17333 17334
* 235 773
+ 17336 8
+ 17336 1
+ 5 17338
= 17337 17339
all 17340
spec 34 11140 1722
spec 17341 10215 17342
spec 17335 5038 17343
subst 17319 17321 17190 17332 17344
refl 17315
law 17346
subst 17318 17314 17190 17345 17347
+ 17205 11044
+ 5186 17325
= 17349 17350
spec 17341 64 17342
spec 17351 17307 17352
subst 17313 17315 17191 17348 17353
* 729 1
+ 5038 17355
+ 11140 17356
+ 17205 17179
= 17358 17325
= 17179 1
+ 64 10215
+ 5038 17361
+ 5186 5181
+ 11026 17363
= 17364 1
+ 5038 10215
+ 64 17366
+ 11026 5181
+ 5186 17368
= 17369 11044
spec 13227 10215 13228
refl 17367
law 17372
subst 17370 17366 17307 17371 17373
+ 11026 11044
= 17375 17223
spec 13389 64 13390
spec 17376 10215 17377
subst 17365 17367 17308 17374 17378
= 17179 12380
= 17178 1
* 17196 1
* 17198 5
= 17383 1
+ 59 1147
+ 69 1929
= 17386 1
+ 64 1147
+ 5186 1929
= 17389 11044
refl 17388
law 17391
subst 17390 1147 10215 10862 17392
= 17386 6249
refl 17385
law 17395
subst 17394 59 64 12440 17396
subst 17387 17388 17361 17393 17397
spec 17282 1 17288
subst 17384 17385 17361 17398 17399
= 17178 64
refl 17355
law 17402
subst 17401 729 17196 17300 17403
subst 17381 17382 17361 17400 17404
refl 17356
law 17406
subst 17380 17355 17361 17405 17407
subst 17360 17362 17308 17379 17408
refl 17357
law 17410
subst 17359 17356 17308 17409 17411
+ 1 17179
= 17180 17413
+ 17154 17356
refl 17415
law 17416
subst 17414 17154 11140 17245 17417
subst 17188 17357 17309 17412 17418
subst 17188 17309 17191 17354 17419
subst 17188 17191 17192 17306 17420
subst 17182 123 17 17187 17421
subst 17172 729 137 17177 17422
mp 17168 17169 17423
intro 17424
mp 17165 1722 17425
intro 17426
gen 17427
mp 126 1722 17428
intro 17429
dne 17430
mp 17159 1722 17431
intro 17432
gen 17433
mp 141 1722 17434
intro 17435
dne 17436
intro 17437
intro 17438
gen 17439
gen 17440
gen 17441
gen 17442
mp 168 17153 17443
intro 17444
+ 235 122
+ 17446 1
= 17447 143
imp 17448 89
all 17449
imp 17450 89
+ 766 137
+ 17452 1
= 17453 17446
imp 17454 89
all 17455
imp 17456 89
+ 17446 8
= 17458 143
spec 17455 8 1722
+ 17452 18
= 17461 1771
+ 10174 1
= 17461 17463
= 17461 1
+ 5 2752
+ 1 17466
+ 729 123
+ 10174 5833
= 1 17469
= 17469 1
+ 17196 1771
+ 17198 17118
= 17473 1
+ 1 2752
+ 5 17475
spec 32 2752 10647
+ 235 1771
+ 5 17478
+ 766 17118
+ 17 17480
= 17481 25
= 17480 1
+ 1 17446
+ 5 17452
= 17485 8
spec 5553 122 5554
refl 17484
law 17488
subst 17486 17446 2752 17487 17489
+ 773 8
+ 5 5682
= 17491 17492
all 17493
spec 34 235 1722
spec 17494 1 17495
spec 5441 122 17496
subst 17483 17484 17475 17490 17497
refl 17479
law 17499
subst 17482 17478 17475 17498 17500
+ 17198 1
+ 17 5439
= 17502 17503
spec 10289 235 10290
spec 17504 1771 17505
subst 17474 17479 17476 17501 17506
subst 17474 17476 17467 17477 17507
+ 17196 123
+ 17198 5833
= 17510 17502
refl 17509
law 17512
subst 17511 123 1771 16766 17513
+ 1 5833
= 17469 17515
refl 17468
law 17517
subst 17516 729 17196 17300 17518
subst 17471 17509 17472 17514 17519
subst 17471 17472 17467 17508 17520
subst 17470 17468 17467 17521 17518
+ 2752 13
+ 137 766
+ 17524 5913
= 17525 1
+ 1 17196
+ 122 17527
+ 5 17198
+ 137 17529
= 17530 1
+ 122 17196
+ 1 17532
+ 137 17198
+ 5 17534
= 17535 8
+ 137 25
= 17537 17105
spec 10787 5 10788
spec 17538 235 17539
refl 17533
law 17541
subst 17536 17532 17466 17540 17542
spec 10797 17196 10798
subst 17531 17533 17467 17543 17544
+ 235 13
+ 122 17546
+ 766 5913
+ 137 17548
= 17549 138
= 17548 1
+ 1 729
+ 5 10174
= 17553 8
refl 17552
law 17555
subst 17554 729 17196 17300 17556
spec 5441 5 17496
subst 17551 17552 17527 17557 17558
refl 17547
law 17560
subst 17550 17546 17527 17559 17561
+ 17524 1
+ 137 5439
= 17563 17564
= 5997 10784
all 17566
spec 23 122 1722
spec 17567 235 17568
spec 17565 13 17569
subst 17526 17547 17528 17562 17570
subst 17526 17528 17467 17545 17571
+ 2752 8
+ 17524 18
= 17574 17563
refl 17573
law 17576
subst 17575 8 13 5949 17577
+ 1 18
= 17461 17579
refl 17458
law 17581
subst 17580 17446 2752 17487 17582
subst 17465 17573 17523 17578 17583
subst 17465 17523 17467 17572 17584
subst 17465 17467 17468 17522 17585
subst 17464 123 17 17187 17586
subst 17462 729 137 17177 17587
mp 17459 17460 17588
intro 17589
mp 17457 1722 17590
intro 17591
gen 17592
mp 126 1722 17593
intro 17594
dne 17595
mp 17451 1722 17596
intro 17597
gen 17598
mp 141 1722 17599
intro 17600
dne 17601
intro 17602
intro 17603
gen 17604
gen 17605
gen 17606
gen 17607
mp 155 17445 17608
intro 17609
= 10795 17
spec 15907 8 1722
+ 235 18
= 17613 1
= 17613 13
= 1 8474
subst 17616 5833 122 1722 8607
subst 3183 122 5833 17617 3422
+ 1 17118
+ 8474 5
= 1 17620
= 17620 1
+ 8789 5
= 17623 1
+ 5 5031
spec 32 137 10647
+ 17 729
= 17627 25
spec 5173 1 5174
refl 10796
law 17630
subst 17628 138 5031 17629 17631
+ 8789 1
+ 17 5171
= 17633 17634
spec 10289 137 10290
spec 17635 1 17636
subst 17624 10796 17625 17632 17637
subst 17624 17625 17619 17626 17638
= 17620 13
spec 5173 5 5174
refl 5986
law 17642
subst 17640 5833 17118 17641 17643
subst 17622 17127 17619 17639 17644
subst 17621 5986 17619 17645 17643
+ 137 13
+ 235 5913
= 17648 1
+ 5 8474
= 17650 8
refl 17515
law 17652
subst 17651 5833 17118 17641 17653
spec 5442 1 5443
spec 10786 5 17655
subst 17649 17515 17619 17654 17656
= 17613 5171
refl 10795
law 17659
subst 17658 8 13 5949 17660
subst 17614 17647 17619 17657 17661
subst 17614 17619 5986 17646 17662
subst 17615 5833 122 17618 17663
subst 17614 123 17 17187 17664
mp 17611 17612 17665
intro 17666
mp 15909 1722 17667
intro 17668
gen 17669
mp 126 1722 17670
intro 17671
dne 17672
mp 9853 1722 17673
intro 17674
gen 17675
mp 126 1722 17676
intro 17677
dne 17678
intro 17679
intro 17680
gen 17681
gen 17682
gen 17683
mp 136 17610 17684
intro 17685
= 1976 1
spec 116 0 1722
= 1776 1
subst 17689 5 1 1722 1978
mp 17687 17688 17690
intro 17691
intro 17692
gen 17693
gen 17694
mp 121 17686 17695
intro 17696
= 12964 203
spec 110 51 1722
= 1 6
subst 17700 203 351 12983 16919
subst 12968 351 203 17701 12966
mp 17698 17699 17702
intro 17703
gen 17704
mp 113 17697 17705
intro 17706
spec 105 1 1722
spec 3 1 1722
mp 3 17708 17709
intro 17710
gen 17711
mp 108 17707 17712
intro 17713
= 12969 1
spec 100 0 1722
mp 17715 17716 12973
intro 17717
gen 17718
mp 103 17714 17719
intro 17720
* 1 0
= 17722 0
spec 95 0 1722
mul0 1
law 17725
mp 17723 17724 17726
intro 17727
gen 17728
mp 98 17721 17729
intro 17730
spec 90 1 1722
mp 56 17732 10934
intro 17733
gen 17734
mp 93 17731 17735
intro 17736
* 69 203
* 5 203
* 17 17739
= 17738 17740
imp 84 17741
all 17742
* 59 0
* 5 17722
= 17744 17745
ind 84
* 69 0
= 17748 1
* 5 0
= 1965 70
= 1 17750
refl 17722
law 17753
subst 17752 17722 0 17726 17754
refl 17750
law 17756
subst 17751 0 17722 17755 17757
= 1 1965
mul0 5
law 17760
subst 17759 17750 0 17761 17757
subst 14470 17750 17745 17758 17762
mul0 59
law 17764
subst 17749 0 17745 17763 17765
mp 17746 17747 17766
* 622 6
= 17768 1
+ 82 69
* 622 5
+ 17771 622
= 17772 1
+ 83 69
+ 13630 622
= 17775 1
+ 59 5
* 17 17777
+ 69 17
* 122 17779
= 17780 577
* 17 6
= 1 17782
mulS 5 1
law 17784
refl 17739
law 17786
subst 17783 17739 17777 17785 17787
refl 17778
law 17789
subst 17781 17777 17739 17788 17790
= 1 17780
+ 69 1
* 122 17793
+ 13630 577
= 17794 17795
spec 11225 59 11226
spec 17796 5 17797
subst 17792 17778 17774 17798 17790
subst 17776 17778 17740 17791 17799
= 17772 12728
refl 17770
law 17802
subst 17801 82 83 1722 17803
subst 17773 17774 17740 17800 17804
mulS 69 1
law 17806
subst 17769 17770 17740 17805 17807
intro 17808
gen 17809
mp 17743 17767 17810
gen 17811
gen 17812
mp 87 17737 17813
intro 17814
* 3176 5
= 17816 1
* 1 18
* 5 3176
= 17819 1
+ 4928 64
+ 5038 5186
= 17822 1
+ 70 64
+ 158 5186
= 17825 15795
spec 66 1 1722
spec 65 5 17827
refl 17824
law 17829
subst 17826 64 59 17828 17830
+ 1 5186
= 17822 17832
spec 65 17 17827
refl 17821
law 17835
subst 17833 4928 70 17834 17836
subst 17823 17824 77 17831 17837
* 5 123
+ 5038 59
= 17839 17840
spec 73 17 10434
spec 17841 5 17842
subst 17820 17821 77 17838 17843
* 3176 1
* 1 3176
= 17845 17846
spec 66 18 1722
spec 17847 1 17848
subst 17817 17818 77 17844 17849
gen 17850
gen 17851
gen 17852
mp 81 17815 17853
intro 17854
* 17 16943
* 17 203
+ 69 17857
= 17856 17858
imp 72 17859
all 17860
* 5 12969
+ 59 17750
= 17862 17863
ind 72
* 17 1976
= 17866 1
= 69 1
+ 59 0
+ 69 0
= 17870 17793
refl 17869
law 17872
subst 17871 0 17750 17762 17873
= 1 17870
add0 59
law 17876
subst 17875 17869 59 17877 17873
subst 17868 17869 17863 17874 17878
= 17866 70
refl 17862
law 17881
subst 17880 12969 1 12973 17882
subst 17867 59 17863 17879 17883
mp 17864 17865 17884
* 122 16957
= 17886 1
* 17 9
* 122 405
= 17889 1
+ 68 17
* 122 18
+ 17892 122
= 17893 1
+ 71 17
+ 622 158
+ 17896 122
= 17897 1
+ 70 17
+ 69 17899
+ 158 122
+ 622 17901
+ 622 1
= 17902 17903
* 122 6
= 1 17905
mulS 17 1
law 17907
refl 17857
law 17909
subst 17906 17857 17899 17908 17910
refl 17900
law 17912
subst 17904 17899 17857 17911 17913
+ 17896 1
+ 622 15795
= 17915 17916
+ 10999 5
+ 17918 1
+ 10999 8
= 17919 17920
all 17921
spec 23 69 1722
spec 17922 70 17923
spec 17917 17 17924
subst 17898 17900 17858 17914 17925
= 17893 1771
refl 17891
law 17928
subst 17927 68 71 1722 17929
subst 17894 17895 17858 17926 17930
mulS 17 8
law 17932
subst 17890 17891 17858 17931 17933
= 17886 577
addS 5 1
law 17936
refl 17856
law 17938
subst 17935 16943 9 17937 17939
subst 17887 17888 17858 17934 17940
intro 17941
gen 17942
mp 17861 17885 17943
gen 17944
gen 17945
mp 75 17855 17946
intro 17947
= 17739 14898
imp 65 17949
all 17950
= 17722 48
ind 65
= 17750 1
subst 15780 48 0 15778 15782
subst 17954 0 48 17955 17726
mp 17952 17953 17956
= 17782 1
= 17779 1
+ 64 5
* 6 17
= 1 17961
spec 62 1 1722
spec 61 5 17963
refl 14898
law 17965
subst 17962 14898 17960 17964 17966
= 17779 42
refl 17777
law 17969
subst 17968 59 64 1722 17970
subst 17959 17960 14898 17967 17971
subst 17958 17777 14898 17972 17785
intro 17973
gen 17974
mp 17951 17957 17975
gen 17976
mp 67 17948 17977
intro 17978
* 6 203
+ 17739 203
= 17980 17981
imp 61 17982
all 17983
+ 17722 0
= 15038 17985
ind 61
= 15042 1
+ 17750 0
= 1 17989
add0 17722
law 17991
refl 17985
law 17993
subst 17990 17985 17722 17992 17994
subst 14470 17722 17985 17995 17755
subst 17988 0 17985 17996 15046
mp 17986 17987 17997
* 178 6
= 17999 1
+ 13191 178
= 18001 1
+ 60 6
+ 69 5
+ 18004 178
= 18005 1
+ 60 5
s 18007
+ 18004 17
s 18009
= 18010 1
+ 17777 1
s 18012
+ 17779 5
s 18014
= 18015 1
+ 17777 203
+ 17779 6
= 18018 16945
refl 18017
law 18020
subst 18019 17777 17739 17788 18021
= 1 18018
addS 17777 1
law 18024
subst 18023 18017 18013 18025 18021
subst 18016 18017 17981 18022 18026
= 18010 203
+ 18004 1
+ 17793 5
= 18029 18030
+ 712 1
+ 17903 5
= 18032 18033
all 18034
spec 29 59 1722
spec 18035 1 18036
spec 18031 5 18037
refl 18008
law 18039
subst 18028 18007 18012 18038 18040
subst 18011 18013 17981 18027 18041
addS 60 5
law 18043
subst 18006 18008 17981 18042 18044
= 18001 16949
subst 18046 58 60 1722 15167
subst 18002 18003 17981 18045 18047
mulS 6 1
law 18049
subst 18000 15165 17981 18048 18050
intro 18051
gen 18052
mp 17984 17998 18053
gen 18054
mp 63 17979 18055
intro 18056
* 51 203
= 18058 203
imp 56 18059
all 18060
* 51 0
= 18062 0
ind 56
mul0 51
law 18065
mp 18063 18064 18066
* 51 6
= 18068 1
+ 55 51
+ 352 51
= 18071 1
+ 55 0
s 18073
+ 352 0
s 18075
= 18076 1
s 55
= 353 203
refl 18078
law 18080
subst 18079 55 1 1722 18081
= 18076 203
add0 55
law 18084
refl 18074
law 18086
subst 18083 18073 55 18085 18087
subst 18077 18078 203 18082 18088
addS 55 0
law 18090
subst 18072 18074 203 18089 18091
mulS 51 1
law 18093
subst 18069 18070 203 18092 18094
intro 18095
gen 18096
mp 18061 18067 18097
mp 57 18057 18098
intro 18099
= 10381 1
+ 17722 1
+ 17750 5
= 18103 1
= 18103 13
refl 18102
law 18106
subst 18105 17722 0 17726 18107
subst 18104 2 1 17709 18108
mulS 1 0
law 18110
subst 18101 18102 1 18109 18111
gen 18112
mp 54 18100 18113
intro 18114
* 0 203
= 18116 0
imp 49 18117
all 18118
* 0 0
= 18120 0
ind 49
mul0 0
law 18123
mp 18121 18122 18124
* 0 6
= 18126 1
+ 48 0
+ 15779 0
= 18129 1
add0 48
law 18131
subst 18130 48 0 1722 18132
mulS 0 1
law 18134
subst 18127 18128 0 18133 18135
intro 18136
gen 18137
mp 18119 18125 18138
mp 50 18115 18139
intro 18140
= 123 25
imp 18142 2986
= 138 8
= 137 5
imp 18144 18145
all 18146
spec 40 17 1722
spec 18147 5 18148
spec 18143 1 18149
= 145 1
spec 14 5 12965
subst 1971 13 8 18152 1722
subst 18151 42 8 18153 5484
mp 36 18150 18154
intro 18155
gen 18156
gen 18157
gen 18158
mp 47 18141 18159
intro 18160
+ 17 203
= 18162 16943
imp 18163 37
imp 38 18164
all 18165
= 1976 12969
imp 18167 114
ind 38
subst 17689 12969 1 12973 1722
subst 2930 1976 1 18170 16962
intro 18171
mp 18168 18169 18172
= 17000 9
inj 25 8
law 18175
+ 122 6
= 18177 1
subst 18178 16943 9 17937 1722
= 1 18177
addS 17 1
law 18181
refl 18162
law 18183
subst 18180 18162 17000 18182 18184
subst 17002 18162 9 18179 18185
mp 18174 18176 18186
mp 36 1722 18187
intro 18188
intro 18189
gen 18190
mp 18166 18173 18191
gen 18192
gen 18193
mp 41 18161 18194
intro 18195
+ 122 18
= 18197 1
+ 3176 5
= 18199 1
+ 5913 1
+ 6050 1
= 18202 11071
spec 10289 17 10290
spec 18203 1 18204
= 18199 13
spec 1772 5 1773
refl 19
law 18208
subst 18206 18 5913 18207 18209
subst 18200 18201 31 18205 18210
= 1 18199
+ 3176 1
= 18213 11070
spec 11094 5 11095
spec 18214 1 18215
subst 18212 19 20 18216 18209
subst 18198 19 31 18211 18217
gen 18218
gen 18219
gen 18220
mp 35 18196 18221
intro 18222
+ 17 13
+ 145 17
= 1 18225
spec 11094 1 11095
spec 10288 5 18227
refl 26
law 18229
subst 18226 26 18224 18228 18230
= 18197 123
refl 20
law 18233
subst 18232 8 13 5949 18234
subst 18198 18224 26 18231 18235
subst 18200 20 26 18236 18216
gen 18237
gen 18238
gen 18239
mp 30 18223 18240
intro 18241
+ 18 203
+ 17 16943
= 18243 18244
imp 21 18245
all 18246
+ 8 0
+ 5 12969
= 18248 18249
ind 21
+ 18 0
= 18252 1
= 18 25
= 1 1976
refl 12969
law 18256
subst 18255 12969 1 12973 18257
subst 18254 1 12969 18258 3497
add0 8
law 18260
subst 18253 8 18249 18259 18261
mp 18250 18251 18262
+ 3176 6
= 18264 1
s 19
s 18199
= 18267 1
s 20
s 18197
= 18270 1
+ 17 9
+ 122 405
= 18273 123
= 1 16957
subst 18275 16943 9 17937 16973
refl 18272
law 18277
subst 18274 9 16943 18276 18278
= 1 18273
addS 17 8
law 18281
subst 18280 18272 18269 18282 18278
subst 18271 18272 18244 18279 18283
= 18267 203
refl 18266
law 18286
subst 18285 19 20 1722 18287
subst 18268 18269 18244 18284 18288
addS 18 1
law 18290
subst 18265 18266 18244 18289 18291
intro 18292
gen 18293
mp 18247 18263 18294
gen 18295
gen 18296
mp 24 18242 18297
intro 18298
= 16943 12914
imp 14 18300
all 18301
= 12969 2
ind 14
= 1 5987
refl 2
law 18306
subst 18305 2 1 17709 18307
subst 17687 1 2 18308 12973
mp 18303 18304 18309
= 405 1
s 13
= 1 12917
spec 11 1 1722
spec 10 5 18314
subst 18313 12914 18312 18315 12985
= 405 203
refl 9
law 18318
subst 18317 8 13 1722 18319
subst 18311 18312 12914 18316 18320
subst 16958 9 12914 18321 17937
intro 18322
gen 18323
mp 18302 18310 18324
gen 18325
mp 16 18299 18326
intro 18327
+ 6 203
s 16943
= 18329 18330
imp 10 18331
all 18332
+ 203 0
= 18334 12970
ind 10
+ 6 0
= 18337 1
subst 16896 1 12969 18258 16919
add0 203
law 18340
subst 18338 203 12970 18339 18341
mp 18335 18336 18342
+ 178 6
= 18344 1
s 7
s 12920
= 18347 1
s 9
s 405
= 18350 203
refl 18349
law 18352
subst 18351 9 16943 18276 18353
= 18347 203
refl 18346
law 18356
subst 18355 7 9 1722 18357
subst 18348 18349 18330 18354 18358
addS 6 1
law 18360
subst 18345 18346 18330 18359 18361
intro 18362
gen 18363
mp 18333 18343 18364
gen 18365
mp 12 18328 18366
intro 18367
+ 0 203
= 18369 203
imp 3 18370
all 18371
+ 0 0
= 18373 0
ind 3
add0 0
law 18376
mp 18374 18375 18377
+ 0 6
= 18379 1
s 2
s 5987
= 18382 203
refl 18381
law 18384
subst 18383 2 1 1722 18385
addS 0 1
law 18387
subst 18380 18381 203 18386 18388
intro 18389
gen 18390
mp 18372 18378 18391
mp 4 18368 18392"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 4
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 2
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 3
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 6
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 4 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 2 result8
    (link Peanis.Theory.pa target part8.rest 3 result9
    (link Peanis.Theory.pa target part9.rest 3 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 6 result12
    (link Peanis.Theory.pa target part12.rest 6 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (n0 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) + n2))))))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n1)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))))))) :=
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
