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
v n7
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
+ 40 2
s 50
* 110 4
s 111
= 109 112
imp 113 8
all 114
imp 115 8
* 2 112
+ 117 39
= 12 118
imp 119 8
all 120
imp 121 8
imp 122 8
imp 116 123
imp 124 8
imp 125 8
imp 108 126
imp 127 8
imp 128 8
imp 38 129
imp 130 8
imp 131 8
imp 21 132
imp 133 8
imp 134 8
all 135
imp 136 8
imp 137 8
all 138
imp 139 8
= 2 0
imp 140 141
all 142
imp 143 141
imp 141 143
imp 145 8
imp 144 146
imp 147 8
all 148"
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
+ 51 1
* 51 5
s 217
= 216 218
imp 219 89
all 220
imp 221 89
* 1 218
+ 223 0
= 17 224
imp 225 89
all 226
imp 227 89
imp 228 89
imp 222 229
imp 230 89
s 51
+ 232 1
* 232 5
s 234
= 233 235
imp 236 89
all 237
imp 238 89
* 1 235
+ 240 51
= 17 241
imp 242 89
all 243
imp 244 89
imp 245 89
imp 239 246
imp 247 89
s 112
s 249
+ 250 1
= 251 0
imp 252 89
all 253
imp 254 89
* 249 127
s 256
= 169 257
imp 258 89
all 259
imp 260 89
v n5
* 1 257
+ 263 17
= 262 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 261 269
imp 270 89
* 250 127
s 272
= 7 273
imp 274 89
all 275
imp 276 89
* 1 273
+ 278 5
= 262 279
imp 280 89
all 281
imp 282 89
imp 283 89
imp 277 284
imp 285 89
s 18
+ 287 1
s 250
* 289 127
s 290
= 288 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 18
= 262 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
imp 286 304
imp 271 305
imp 255 306
all 307
all 308
all 309
imp 231 89
imp 310 311
imp 312 89
imp 313 89
imp 248 314
imp 315 89
imp 316 89
imp 231 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 322 89
all 323
imp 324 89
= 216 6
imp 326 89
all 327
imp 328 89
all 329
= 251 51
imp 331 89
all 332
imp 333 89
imp 334 306
all 335
all 336
all 337
imp 248 89
imp 338 339
imp 340 89
imp 341 89
imp 248 342
imp 343 89
imp 344 89
imp 231 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 350 89
all 351
imp 352 89
= 7 249
imp 354 89
all 355
imp 356 89
* 249 1
+ 358 5
= 359 17
imp 360 89
all 361
imp 362 89
imp 363 89
imp 357 364
imp 365 89
imp 366 89
all 367
imp 368 89
all 369
all 370
* 168 112
s 372
= 7 373
imp 374 89
all 375
imp 376 89
* 373 1
+ 378 5
= 379 127
imp 380 89
all 381
imp 382 89
imp 383 89
imp 377 384
imp 385 89
* 1 373
+ 387 5
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 377 393
imp 394 89
imp 386 395
all 396
all 397
all 398
all 399
imp 395 89
all 401
imp 402 89
all 403
all 404
all 405
= 216 17
imp 407 89
all 408
imp 409 89
= 216 5
imp 411 89
all 412
imp 413 89
= 216 69
imp 415 89
all 416
imp 417 89
imp 414 418
imp 410 419
all 420
all 421
* 112 1
= 423 17
imp 424 89
all 425
imp 426 89
= 423 69
imp 428 89
all 429
imp 430 89
imp 427 431
all 432
all 433
all 434
imp 173 108
all 436
all 437
= 25 69
imp 439 89
all 440
imp 441 89
imp 414 442
all 443
all 444
= 8 112
imp 446 89
all 447
imp 448 89
= 59 17
imp 450 89
all 451
imp 452 89
imp 449 453
imp 414 454
all 455
imp 121 89
imp 456 457
imp 458 89
imp 459 89
imp 414 460
imp 461 89
imp 462 89
all 463
imp 464 89
all 465
all 466
imp 414 197
all 468
* 5 5
* 5 470
s 471
= 58 472
imp 473 89
all 474
imp 475 89
imp 414 476
all 477
* 112 17
* 479 59
* 148 70
= 480 481
all 482
all 483
all 484
all 485
= 216 127
imp 487 89
all 488
imp 489 89
= 8 127
imp 491 89
all 492
imp 493 89
= 59 262
imp 495 89
all 496
imp 497 89
imp 494 498
imp 414 499
all 500
= 25 112
imp 502 89
all 503
imp 504 89
= 7 17
imp 506 89
all 507
imp 508 89
* 168 262
s 510
* 511 5
* 249 262
s 513
* 514 1
s 515
= 512 516
imp 517 89
all 518
imp 519 89
imp 520 89
all 521
imp 522 89
imp 509 523
imp 505 524
imp 501 525
imp 490 526
all 527
all 528
all 529
all 530
s 70
* 5 532
+ 533 1
* 17 534
s 535
s 69
* 537 532
= 536 538
all 539
all 540
all 541
= 59 112
imp 543 89
all 544
imp 545 89
imp 204 546
imp 414 547
all 548
= 7 112
imp 550 89
all 551
imp 552 89
* 6 127
s 554
* 555 1
* 257 17
s 557
= 556 558
imp 559 89
all 560
imp 561 89
imp 553 562
all 563
imp 564 89
all 565
imp 566 89
imp 549 567
imp 410 568
all 569
all 570
s 358
+ 479 5
* 572 573
+ 17 574
* 1 573
+ 576 17
* 577 249
+ 578 5
= 575 579
all 580
all 581
all 582
all 583
* 257 1
= 585 5
imp 586 89
all 587
imp 588 89
+ 262 5
= 590 264
imp 591 89
all 592
imp 593 89
imp 594 89
imp 261 595
imp 596 89
imp 589 597
imp 271 598
all 599
all 600
all 601
all 602
all 603
= 216 112
imp 605 89
all 606
imp 607 89
= 59 127
imp 609 89
all 610
imp 611 89
imp 449 612
imp 414 613
all 614
= 5 264
imp 616 89
all 617
imp 618 89
imp 619 89
imp 261 620
imp 621 89
= 169 262
imp 623 89
all 624
imp 625 89
v n6
* 168 627
s 628
= 7 629
imp 630 89
all 631
imp 632 89
v n7
* 1 629
+ 635 5
= 634 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 633 641
imp 642 89
= 112 636
imp 644 89
all 645
imp 646 89
imp 647 89
imp 633 648
imp 649 89
imp 643 650
imp 626 651
all 652
all 653
imp 654 89
imp 622 655
imp 656 89
imp 657 89
all 658
imp 659 89
imp 449 660
imp 615 661
imp 608 662
all 663
all 664
all 665
all 666
imp 395 494
all 668
all 669
all 670
all 671
imp 200 509
all 673
all 674
s 127
+ 676 1
s 262
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 112
= 684 262
* 676 1
+ 686 17
= 687 262
imp 688 204
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 169 249
imp 698 89
all 699
imp 700 89
+ 358 17
= 702 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 359 127
imp 710 89
all 711
imp 712 89
imp 713 89
imp 357 714
imp 715 89
imp 716 104
imp 709 717
all 718
all 719
all 720
all 721
imp 395 386
all 723
all 724
all 725
all 726
= 7 257
imp 728 89
all 729
imp 730 89
+ 263 5
= 262 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 104
imp 271 740
all 741
all 742
all 743
all 744
all 745
= 128 5
imp 747 89
all 748
imp 749 89
* 168 127
s 751
= 7 752
imp 753 89
all 754
imp 755 89
* 1 752
+ 757 5
= 112 758
imp 759 89
all 760
imp 761 89
imp 762 89
imp 756 763
imp 764 89
imp 643 765
imp 626 766
all 767
all 768
imp 769 89
all 770
imp 771 89
imp 750 772
imp 456 773
imp 414 774
all 775
all 776
all 777
all 778
+ 249 1
s 683
= 780 781
imp 782 89
all 783
imp 784 89
* 1 781
+ 786 112
= 17 787
imp 788 89
all 789
imp 790 89
imp 791 89
imp 785 792
imp 793 89
= 169 627
imp 795 89
all 796
imp 797 89
* 168 634
s 799
= 7 800
imp 801 89
all 802
imp 803 89
v n8
* 1 800
+ 806 5
= 805 807
imp 808 89
all 809
imp 810 89
imp 811 89
imp 804 812
imp 813 89
imp 814 395
imp 798 815
all 816
all 817
imp 818 89
imp 794 819
imp 820 89
imp 821 89
all 822
imp 823 89
imp 824 89
all 825
imp 826 89
all 827
all 828
all 829
all 830
* 168 805
s 832
= 7 833
imp 834 89
all 835
imp 836 89
v n9
* 1 833
+ 839 5
= 838 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 837 845
imp 846 89
imp 847 643
imp 626 848
all 849
all 850
= 169 112
imp 852 89
all 853
imp 854 89
= 262 758
imp 856 89
all 857
imp 858 89
imp 859 89
imp 756 860
imp 861 89
imp 862 643
imp 855 863
imp 851 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
s 634
= 251 873
imp 874 89
all 875
imp 876 89
imp 877 306
all 878
all 879
all 880
s 676
* 882 5
s 883
= 780 884
imp 885 89
all 886
imp 887 89
* 1 884
+ 889 112
= 17 890
imp 891 89
all 892
imp 893 89
imp 894 89
imp 888 895
imp 896 89
imp 897 89
imp 881 898
imp 899 89
imp 900 89
imp 248 901
imp 902 89
imp 903 89
imp 231 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 251 805
imp 913 89
all 914
imp 915 89
imp 916 306
all 917
all 918
all 919
* 678 5
s 921
= 780 922
imp 923 89
all 924
imp 925 89
* 1 922
+ 927 112
= 17 928
imp 929 89
all 930
imp 931 89
imp 932 89
imp 926 933
imp 934 89
imp 935 89
imp 920 936
imp 937 89
imp 938 89
imp 248 939
imp 940 89
imp 941 89
imp 231 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 805
s 951
= 251 952
imp 953 89
all 954
imp 955 89
imp 956 306
all 957
all 958
all 959
+ 112 127
s 961
+ 962 1
s 678
s 964
* 965 5
s 966
= 963 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 961
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 960 981
imp 982 89
imp 983 89
imp 248 984
imp 985 89
imp 986 89
imp 231 987
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
imp 950 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 912 1001
all 1002
all 1003
imp 912 89
all 1005
imp 1006 89
all 1007
= 251 634
imp 1009 89
all 1010
imp 1011 89
imp 1012 306
all 1013
all 1014
all 1015
imp 794 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 248 1020
imp 1021 89
imp 1022 89
imp 231 1023
imp 1024 89
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
all 1034
= 780 235
imp 1036 89
all 1037
imp 1038 89
+ 240 112
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 1047 89
imp 338 1048
imp 1049 89
imp 1050 89
imp 248 1051
imp 1052 89
imp 1053 89
imp 231 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
= 1 51
imp 1062 1063
all 1064
= 780 218
imp 1066 89
all 1067
imp 1068 89
+ 223 112
= 17 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 1077 89
imp 310 1078
imp 1079 89
imp 1080 89
imp 248 1081
imp 1082 89
imp 1083 89
imp 231 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
all 1090
imp 1091 89
imp 1092 191
all 1093
s 873
= 251 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 306
all 1100
all 1101
all 1102
s 882
* 1104 5
s 1105
= 780 1106
imp 1107 89
all 1108
imp 1109 89
* 1 1106
+ 1111 112
= 17 1112
imp 1113 89
all 1114
imp 1115 89
imp 1116 89
imp 1110 1117
imp 1118 89
imp 1119 89
imp 1103 1120
imp 1121 89
imp 1122 89
imp 248 1123
imp 1124 89
imp 1125 89
imp 231 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 251 838
imp 1135 89
all 1136
imp 1137 89
imp 1138 306
all 1139
all 1140
all 1141
s 627
* 1143 5
s 1144
= 677 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 127
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1142 1159
imp 1160 89
imp 1161 89
imp 248 1162
imp 1163 89
imp 1164 89
imp 231 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
s 838
= 251 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 306
all 1179
all 1180
all 1181
s 1143
* 1183 5
s 1184
= 780 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 112
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1182 1199
imp 1200 89
imp 1201 89
imp 248 1202
imp 1203 89
imp 1204 89
imp 231 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
= 17 8
imp 1214 89
imp 1213 1215
imp 1216 89
imp 1217 89
imp 1173 1218
imp 1219 89
imp 1220 89
all 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1134 1226
all 1227
all 1228
= 677 922
imp 1230 89
all 1231
imp 1232 89
+ 927 127
= 17 1234
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
imp 1233 1239
imp 1240 89
imp 1241 89
imp 920 1242
imp 1243 89
imp 1244 89
imp 248 1245
imp 1246 89
imp 1247 89
imp 231 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 950 104
imp 1256 1257
all 1258
all 1259
= 251 951
imp 1261 89
all 1262
imp 1263 89
imp 1264 306
all 1265
all 1266
all 1267
* 964 5
s 1269
= 677 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 127
= 17 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 89
imp 1268 1284
imp 1285 89
imp 1286 89
imp 248 1287
imp 1288 89
imp 1289 89
imp 231 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
all 1296
imp 1297 89
= 780 1270
imp 1299 89
all 1300
imp 1301 89
+ 1275 112
= 17 1303
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
imp 1302 1308
imp 1309 89
imp 1310 89
imp 1268 1311
imp 1312 89
imp 1313 89
imp 248 1314
imp 1315 89
imp 1316 89
imp 231 1317
imp 1318 89
imp 1319 89
all 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 104
imp 1298 1326
all 1327
all 1328
imp 1329 89
imp 1260 1330
imp 1331 89
all 1332
all 1260
+ 127 112
s 1335
+ 1336 1
= 1337 967
imp 1338 89
all 1339
imp 1340 89
+ 972 1335
= 17 1342
imp 1343 89
all 1344
imp 1345 89
imp 1346 89
imp 1341 1347
imp 1348 89
imp 1349 89
imp 960 1350
imp 1351 89
imp 1352 89
imp 248 1353
imp 1354 89
imp 1355 89
imp 231 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1325 1364
imp 1256 1365
all 1366
all 1367
all 1368
+ 678 1
= 1370 1145
imp 1371 89
all 1372
imp 1373 89
+ 1150 262
= 17 1375
imp 1376 89
all 1377
imp 1378 89
imp 1379 89
imp 1374 1380
imp 1381 89
imp 1382 89
imp 1142 1383
imp 1384 89
imp 1385 89
imp 248 1386
imp 1387 89
imp 1388 89
imp 231 1389
imp 1390 89
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
= 677 1185
imp 1398 89
all 1399
imp 1400 89
+ 1190 127
= 17 1402
imp 1403 89
all 1404
imp 1405 89
imp 1406 89
imp 1401 1407
imp 1408 89
imp 1409 89
imp 1182 1410
imp 1411 89
imp 1412 89
imp 248 1413
imp 1414 89
imp 1415 89
imp 231 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
s 1174
= 251 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 306
all 1430
all 1431
all 1432
s 1183
* 1434 5
s 1435
= 780 1436
imp 1437 89
all 1438
imp 1439 89
* 1 1436
+ 1441 112
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 1449 89
imp 1433 1450
imp 1451 89
imp 1452 89
imp 248 1453
imp 1454 89
imp 1455 89
imp 231 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
= 1 18
imp 1464 1465
imp 1424 1466
imp 1397 1467
all 1468
all 1469
all 1470
all 1471
imp 1325 108
imp 1256 1473
all 1474
all 1475
all 1476
imp 912 414
all 1478
all 1479
imp 1031 414
imp 410 1481
all 1482
all 1483
imp 1031 191
all 1485
imp 191 1486
imp 1486 191
hyp
spec 1034 1 1489
= 0 1
imp 1491 89
imp 414 1492
spec 189 0 1489
spec 1493 1 1494
imp 950 414
imp 608 1496
spec 1483 5 1489
spec 1497 1 1498
= 0 5
imp 1500 89
= 2 17
imp 1502 89
all 1503
imp 1504 89
imp 1492 414
imp 97 1506
spec 210 0 1489
spec 1507 5 1508
spec 97 5 1489
mp 1505 1509 1510
= 5 0
refl 0
law 1513
subst 191 0 5 1489 1514
mp 1512 1489 1515
intro 1516
mp 1501 1511 1517
mp 410 1499 1518
mp 1031 1519 1489
mp 414 1495 1520
= 1 5
imp 950 191
spec 1523 1 1489
mp 1031 1524 1489
refl 1
law 1526
subst 1522 1 0 1525 1527
mp 1491 1521 1528
mp 89 1489 1529
intro 1530
gen 1531
mp 1033 1490 1532
intro 1533
dne 1534
intro 1535
dne 1536
intro 1537
mp 1488 1489 1538
spec 1093 1 1489
= 251 627
imp 1541 89
all 1542
imp 1543 89
imp 1544 306
all 1545
all 1546
all 1547
* 249 5
s 1549
= 677 1550
imp 1551 89
all 1552
imp 1553 89
* 1 1550
+ 1555 127
= 17 1556
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
imp 1554 1561
imp 1562 89
imp 1563 89
imp 1548 1564
imp 1565 89
imp 1566 89
imp 248 1567
imp 1568 89
imp 1569 89
imp 231 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
subst 1578 5 0 1489 1489
mp 1092 1540 1579
intro 1580
gen 1581
intro 1582
mp 1487 1539 1583
intro 1584
gen 1585
intro 1586
= 17 193
imp 1588 89
all 1589
spec 468 5 1489
mp 410 1591 1489
= 251 1143
imp 1593 89
all 1594
imp 1595 89
imp 1596 306
all 1597
all 1598
all 1599
* 250 5
s 1601
= 677 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 127
= 17 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1615 89
imp 1600 1616
imp 1617 89
imp 1618 89
imp 248 1619
imp 1620 89
imp 1621 89
imp 231 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
spec 1479 1 1489
spec 1478 5 1631
= 1370 1550
imp 1633 89
all 1634
imp 1635 89
+ 1555 262
= 17 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1636 1642
imp 1643 89
imp 1644 89
imp 1548 1645
imp 1646 89
imp 1647 89
imp 248 1648
imp 1649 89
imp 1650 89
imp 231 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
subst 1659 17 193 1489 1489
mp 1630 1632 1660
mp 410 1489 1661
intro 1662
gen 1663
mp 1590 1592 1664
intro 1665
dne 1666
intro 1667
intro 1668
gen 1669
gen 1670
mp 1484 1587 1671
intro 1672
imp 1134 414
all 1674
imp 1479 1675
all 1676
imp 1062 414
all 1678
ind 1479
spec 1064 1 1489
mp 1062 1681 1489
subst 1522 1 51 1682 1527
spec 92 51 1489
subst 414 51 1 1683 1684
intro 1685
gen 1686
mp 1679 1680 1687
imp 1325 89
all 1689
spec 1034 6 1489
imp 108 414
imp 410 1692
all 1693
spec 125 51 1489
spec 1694 1 1695
spec 1693 5 1696
imp 1213 414
spec 1698 1 1489
mp 1325 1699 1489
mp 414 1697 1700
= 677 967
imp 1702 89
all 1703
imp 1704 89
+ 972 127
= 17 1706
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
imp 1705 1711
imp 1712 89
imp 1713 89
imp 960 1714
imp 1715 89
imp 1716 89
imp 248 1717
imp 1718 89
imp 1719 89
imp 231 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1464 108
imp 1424 1729
v n10
s 1731
= 251 1732
imp 1733 89
all 1734
imp 1735 89
imp 1736 306
all 1737
all 1738
all 1739
* 1095 5
s 1741
= 677 1742
imp 1743 89
all 1744
imp 1745 89
* 1 1742
+ 1747 127
= 17 1748
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
imp 1746 1753
imp 1754 89
imp 1755 89
imp 1740 1756
imp 1757 89
imp 1758 89
imp 248 1759
imp 1760 89
imp 1761 89
imp 231 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
s 1732
= 251 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 306
all 1776
all 1777
all 1778
s 1095
* 1780 5
s 1781
= 780 1782
imp 1783 89
all 1784
imp 1785 89
* 1 1782
+ 1787 112
= 17 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1786 1793
imp 1794 89
imp 1795 89
imp 1779 1796
imp 1797 89
imp 1798 89
imp 248 1799
imp 1800 89
imp 1801 89
imp 231 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 108
imp 1770 1811
all 1812
spec 1476 168 1489
spec 1813 1 1814
spec 1730 5 1815
mp 1325 1816 1489
mp 1728 1817 1489
mp 204 1701 1818
mp 410 1489 1819
intro 1820
gen 1821
mp 1690 1691 1822
intro 1823
dne 1824
intro 1825
gen 1826
intro 1827
gen 1828
mp 1677 1688 1829
mp 1480 1673 1830
intro 1831
= 17 0
imp 1833 89
= 112 193
imp 1835 89
all 1836
spec 198 17 1489
mp 1834 1838 1489
spec 130 1 1489
+ 127 5
= 1841 1
+ 1 112
= 1 112
= 1370 1106
imp 1845 89
all 1846
imp 1847 89
+ 1111 262
= 17 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1848 1854
imp 1855 89
imp 1856 89
imp 1103 1857
imp 1858 89
imp 1859 89
imp 248 1860
imp 1861 89
imp 1862 89
imp 231 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
+ 1143 1
= 1872 884
imp 1873 89
all 1874
imp 1875 89
+ 889 627
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 881 1885
imp 1886 89
imp 1887 89
imp 248 1888
imp 1889 89
imp 1890 89
imp 231 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
+ 873 1
= 1900 1270
imp 1901 89
all 1902
imp 1903 89
+ 1275 634
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 1912 89
imp 1268 1913
imp 1914 89
imp 1915 89
imp 248 1916
imp 1917 89
imp 1918 89
imp 231 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
= 780 967
imp 1928 89
all 1929
imp 1930 89
+ 972 112
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 960 1940
imp 1941 89
imp 1942 89
imp 248 1943
imp 1944 89
imp 1945 89
imp 231 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
+ 5 127
= 1 1955
imp 1954 1956
imp 1927 1957
imp 1256 1958
= 251 1731
imp 1960 89
all 1961
imp 1962 89
imp 1963 306
all 1964
all 1965
all 1966
* 873 5
s 1968
= 1370 1969
imp 1970 89
all 1971
imp 1972 89
* 1 1969
+ 1974 262
= 17 1975
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
imp 1973 1980
imp 1981 89
imp 1982 89
imp 1967 1983
imp 1984 89
imp 1985 89
imp 248 1986
imp 1987 89
imp 1988 89
imp 231 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1810 1465
imp 1770 1998
imp 1997 1999
all 2000
all 2001
spec 1471 5 1489
spec 2002 1 2003
spec 1469 112 2004
spec 1959 17 2005
mp 1031 2006 1489
= 1900 1550
imp 2008 89
all 2009
imp 2010 89
+ 1555 634
= 17 2012
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
imp 2011 2017
imp 2018 89
imp 2019 89
imp 1548 2020
imp 2021 89
imp 2022 89
imp 248 2023
imp 2024 89
imp 2025 89
imp 231 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
subst 2034 127 6 1489 1489
mp 1899 2007 2035
= 1872 1550
imp 2037 89
all 2038
imp 2039 89
+ 1555 627
= 17 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2040 2046
imp 2047 89
imp 2048 89
imp 1548 2049
imp 2050 89
imp 2051 89
imp 248 2052
imp 2053 89
imp 2054 89
imp 231 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
s 6
= 678 193
refl 676
law 2066
subst 2065 127 6 1489 2067
subst 2063 676 2064 2068 1489
mp 1871 2036 2069
refl 17
law 2071
subst 1844 17 1843 2070 2072
+ 1 127
= 128 2074
spec 15 112 1489
spec 2075 1 2076
subst 1842 1843 17 2073 2077
mp 114 1840 2078
intro 2079
mp 132 1489 2080
intro 2081
gen 2082
mp 1033 1490 2083
intro 2084
dne 2085
mp 117 1489 2086
intro 2087
gen 2088
mp 1837 1839 2089
intro 2090
dne 2091
mp 108 1489 2092
intro 2093
= 1 17
= 677 218
imp 2096 89
all 2097
imp 2098 89
+ 223 127
= 17 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
imp 2107 89
imp 310 2108
imp 2109 89
imp 2110 89
imp 248 2111
imp 2112 89
imp 2113 89
imp 231 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
spec 1093 5 1489
subst 1659 17 0 1489 1489
mp 2122 2123 2124
refl 5
law 2126
subst 2095 5 0 2125 2127
spec 97 1 1489
subst 204 0 5 2128 2129
mp 108 1489 2130
intro 2131
mp 1834 2094 2132
intro 2133
dne 2134
intro 2135
intro 2136
gen 2137
gen 2138
gen 2139
mp 1477 1832 2140
intro 2141
+ 262 127
s 2143
+ 2144 1
= 2145 1436
imp 2146 89
all 2147
imp 2148 89
+ 1441 2143
= 17 2150
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
imp 2149 2155
imp 2156 89
imp 2157 89
imp 1433 2158
imp 2159 89
imp 2160 89
imp 248 2161
imp 2162 89
imp 2163 89
imp 231 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
= 677 1782
imp 2173 89
all 2174
imp 2175 89
+ 1787 127
= 17 2177
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
imp 2176 2182
imp 2183 89
imp 2184 89
imp 1779 2185
imp 2186 89
imp 2187 89
imp 248 2188
imp 2189 89
imp 2190 89
imp 231 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 1810 104
imp 2199 2200
v n11
s 2202
s 2203
= 251 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 306
all 2209
all 2210
all 2211
s 952
* 2213 5
s 2214
= 677 2215
imp 2216 89
all 2217
imp 2218 89
* 1 2215
+ 2220 127
= 17 2221
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2219 2226
imp 2227 89
imp 2228 89
imp 2212 2229
imp 2230 89
imp 2231 89
imp 248 2232
imp 2233 89
imp 2234 89
imp 231 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
all 2241
imp 2242 89
= 780 2215
imp 2244 89
all 2245
imp 2246 89
+ 2220 112
= 17 2248
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
imp 2247 2253
imp 2254 89
imp 2255 89
imp 2212 2256
imp 2257 89
imp 2258 89
imp 248 2259
imp 2260 89
imp 2261 89
imp 231 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 104
imp 2243 2271
all 2272
spec 1260 250 1489
spec 2273 1 2274
spec 2201 18 2275
mp 1464 2276 1489
= 1872 1969
imp 2278 89
all 2279
imp 2280 89
+ 1974 627
= 17 2282
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
imp 2281 2287
imp 2288 89
imp 2289 89
imp 1967 2290
imp 2291 89
imp 2292 89
imp 248 2293
imp 2294 89
imp 2295 89
imp 231 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
= 780 1742
imp 2305 89
all 2306
imp 2307 89
+ 1747 112
= 17 2309
imp 2310 89
all 2311
imp 2312 89
imp 2313 89
imp 2308 2314
imp 2315 89
imp 2316 89
imp 1740 2317
imp 2318 89
imp 2319 89
imp 248 2320
imp 2321 89
imp 2322 89
imp 231 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
+ 627 112
s 2332
+ 2333 1
= 2334 1782
imp 2335 89
all 2336
imp 2337 89
+ 1787 2332
= 17 2339
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 2338 2344
imp 2345 89
imp 2346 89
imp 1779 2347
imp 2348 89
imp 2349 89
imp 248 2350
imp 2351 89
imp 2352 89
imp 231 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2331 2361
imp 2304 2362
= 251 2202
imp 2364 89
all 2365
imp 2366 89
imp 2367 306
all 2368
all 2369
all 2370
* 951 5
s 2372
= 677 2373
imp 2374 89
all 2375
imp 2376 89
* 1 2373
+ 2378 127
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2377 2384
imp 2385 89
imp 2386 89
imp 2371 2387
imp 2388 89
imp 2389 89
imp 248 2390
imp 2391 89
imp 2392 89
imp 231 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
= 251 2203
imp 2402 89
all 2403
imp 2404 89
imp 2405 306
all 2406
all 2407
all 2408
* 952 5
s 2410
= 780 2411
imp 2412 89
all 2413
imp 2414 89
* 1 2411
+ 2416 112
= 17 2417
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
imp 2415 2422
imp 2423 89
imp 2424 89
imp 2409 2425
imp 2426 89
imp 2427 89
imp 248 2428
imp 2429 89
imp 2430 89
imp 231 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
= 1337 2215
imp 2440 89
all 2441
imp 2442 89
+ 2220 1335
= 17 2444
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
imp 2443 2449
imp 2450 89
imp 2451 89
imp 2212 2452
imp 2453 89
imp 2454 89
imp 248 2455
imp 2456 89
imp 2457 89
imp 231 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2439 2466
imp 2401 2467
all 2468
spec 1368 112 1489
spec 2469 17 2470
spec 2363 5 2471
mp 1397 2472 1489
mp 1424 2473 1489
mp 2172 2277 2474
intro 2475
intro 2476
intro 2477
gen 2478
gen 2479
gen 2480
gen 2481
mp 1472 2142 2482
intro 2483
= 780 1145
imp 2485 89
all 2486
imp 2487 89
+ 1150 112
= 17 2489
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 2488 2494
imp 2495 89
imp 2496 89
imp 1142 2497
imp 2498 89
imp 2499 89
imp 248 2500
imp 2501 89
imp 2502 89
imp 231 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
= 963 1436
imp 2512 89
all 2513
imp 2514 89
+ 1441 961
= 17 2516
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
imp 2515 2521
imp 2522 89
imp 2523 89
imp 1433 2524
imp 2525 89
imp 2526 89
imp 248 2527
imp 2528 89
imp 2529 89
imp 231 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2511 2539
imp 2540 89
imp 2541 89
all 2542
= 780 1969
imp 2544 89
all 2545
imp 2546 89
+ 1974 112
= 17 2548
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
imp 2547 2553
imp 2554 89
imp 2555 89
imp 1967 2556
imp 2557 89
imp 2558 89
imp 248 2559
imp 2560 89
imp 2561 89
imp 231 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
= 963 1782
imp 2571 89
all 2572
imp 2573 89
+ 1787 961
= 17 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 89
imp 2574 2580
imp 2581 89
imp 2582 89
imp 1779 2583
imp 2584 89
imp 2585 89
imp 248 2586
imp 2587 89
imp 2588 89
imp 231 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2570 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
imp 1213 2603
spec 1003 17 1489
spec 2604 1 2605
mp 1325 2606 1489
+ 112 262
s 2608
+ 2609 1
= 2610 1782
imp 2611 89
all 2612
imp 2613 89
+ 1787 2608
= 17 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2614 2620
imp 2621 89
imp 2622 89
imp 1779 2623
imp 2624 89
imp 2625 89
imp 248 2626
imp 2627 89
imp 2628 89
imp 231 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
= 677 1969
imp 2638 89
all 2639
imp 2640 89
+ 1974 127
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2641 2647
imp 2648 89
imp 2649 89
imp 1967 2650
imp 2651 89
imp 2652 89
imp 248 2653
imp 2654 89
imp 2655 89
imp 231 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2570 104
imp 2664 2665
= 780 2373
imp 2667 89
all 2668
imp 2669 89
+ 2378 112
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2670 2676
imp 2677 89
imp 2678 89
imp 2371 2679
imp 2680 89
imp 2681 89
imp 248 2682
imp 2683 89
imp 2684 89
imp 231 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 104
imp 2401 2694
all 2695
spec 1260 112 1489
spec 2696 1 2697
spec 2666 17 2698
mp 2511 1489 1489
intro 2700
intro 2701
mp 2540 1489 2702
intro 2703
dne 2704
mp 2511 2699 2705
mp 1397 2706 1489
mp 2538 1489 1489
intro 2708
intro 2709
mp 2540 1489 2710
intro 2711
dne 2712
subst 2637 1 17 2707 2713
mp 2172 1489 2714
intro 2715
gen 2716
mp 2543 2607 2717
intro 2718
dne 2719
intro 2720
intro 2721
gen 2722
gen 2723
gen 2724
mp 1369 2484 2725
intro 2726
spec 1332 1 1489
mp 1260 1489 1489
intro 2729
intro 2730
mp 1331 2728 2731
intro 2732
dne 2733
gen 2734
mp 1334 2727 2735
intro 2736
imp 1954 104
imp 1728 2738
all 2739
all 2740
imp 2741 89
imp 1329 2742
imp 2743 89
imp 1332 2744
all 2745
imp 1092 104
imp 2122 2747
all 2748
all 2749
= 677 235
imp 2751 89
all 2752
imp 2753 89
+ 240 127
= 17 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2754 2760
imp 2761 89
imp 2762 89
imp 338 2763
imp 2764 89
imp 2765 89
imp 248 2766
imp 2767 89
imp 2768 89
imp 231 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 1062 104
imp 2777 2778
all 2779
all 2780
imp 2781 89
imp 2750 2782
imp 2783 89
ind 1332
= 17 1
mp 1092 1540 1489
subst 1522 1 0 2787 1527
mp 2122 2123 1489
subst 2786 0 1 2788 2789
intro 2790
intro 2791
gen 2792
gen 2793
mp 2750 1489 2794
spec 1064 5 1489
mp 2777 2796 1489
subst 2786 51 1 1683 2797
intro 2798
intro 2799
gen 2800
gen 2801
mp 2781 2795 2802
intro 2803
mp 2784 2785 2804
mp 1329 1489 1489
intro 2806
intro 2807
mp 1331 1489 2808
intro 2809
dne 2810
mp 1329 1489 2811
= 112 8
imp 2813 89
imp 2331 2814
imp 2815 89
imp 2816 89
imp 2664 2817
imp 2818 89
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
all 2823
imp 2439 1215
imp 2825 89
imp 2826 89
imp 2401 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 1464 2835
spec 1228 17 1489
spec 2836 5 2837
mp 1728 2838 1489
= 112 17
v n12
= 251 2841
imp 2842 89
all 2843
imp 2844 89
imp 2845 306
all 2846
all 2847
all 2848
* 1174 5
s 2850
= 677 2851
imp 2852 89
all 2853
imp 2854 89
* 1 2851
+ 2856 127
= 17 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2855 2862
imp 2863 89
imp 2864 89
imp 2849 2865
imp 2866 89
imp 2867 89
imp 248 2868
imp 2869 89
imp 2870 89
imp 231 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
s 2841
= 251 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 306
all 2885
all 2886
all 2887
* 1425 5
s 2889
= 780 2890
imp 2891 89
all 2892
imp 2893 89
* 1 2890
+ 2895 112
= 17 2896
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
imp 2894 2901
imp 2902 89
imp 2903 89
imp 2888 2904
imp 2905 89
imp 2906 89
imp 248 2907
imp 2908 89
imp 2909 89
imp 231 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
= 127 8
imp 2919 89
imp 2918 2920
imp 2921 89
imp 2922 89
imp 2879 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
= 1370 1782
imp 2931 89
all 2932
imp 2933 89
+ 1787 262
= 17 2935
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 2934 2940
imp 2941 89
imp 2942 89
imp 1779 2943
imp 2944 89
imp 2945 89
imp 248 2946
imp 2947 89
imp 2948 89
imp 231 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
v n13
= 251 2958
imp 2959 89
all 2960
imp 2961 89
imp 2962 306
all 2963
all 2964
all 2965
* 1732 5
s 2967
= 677 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 127
= 17 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
imp 2981 89
imp 2966 2982
imp 2983 89
imp 2984 89
imp 248 2985
imp 2986 89
imp 2987 89
imp 231 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
s 2958
= 251 2997
imp 2998 89
all 2999
imp 3000 89
imp 3001 306
all 3002
all 3003
all 3004
* 1771 5
s 3006
= 780 3007
imp 3008 89
all 3009
imp 3010 89
* 1 3007
+ 3012 112
= 17 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3011 3018
imp 3019 89
imp 3020 89
imp 3005 3021
imp 3022 89
imp 3023 89
imp 248 3024
imp 3025 89
imp 3026 89
imp 231 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 1215
imp 3036 89
imp 3037 89
imp 2996 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 2270 3046
spec 1228 127 1489
spec 3047 17 3048
mp 2957 3049 1489
= 127 112
= 262 127
= 627 1
+ 112 17
= 1335 1
= 1 262
refl 127
law 3057
subst 3056 127 8 1489 3058
= 1843 18
= 1 127
= 1872 2851
imp 3062 89
all 3063
imp 3064 89
+ 2856 627
= 17 3066
imp 3067 89
all 3068
imp 3069 89
imp 3070 89
imp 3065 3071
imp 3072 89
imp 3073 89
imp 2849 3074
imp 3075 89
imp 3076 89
imp 248 3077
imp 3078 89
imp 3079 89
imp 231 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
= 1900 2968
imp 3089 89
all 3090
imp 3091 89
+ 2973 634
= 17 3093
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
imp 3092 3098
imp 3099 89
imp 3100 89
imp 2966 3101
imp 3102 89
imp 3103 89
imp 248 3104
imp 3105 89
imp 3106 89
imp 231 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
= 780 2968
imp 3116 89
all 3117
imp 3118 89
+ 2973 112
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
imp 3127 89
imp 2966 3128
imp 3129 89
imp 3130 89
imp 248 3131
imp 3132 89
imp 3133 89
imp 231 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
= 127 1
imp 3142 3143
imp 3115 3144
v n14
= 251 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 306
all 3151
all 3152
all 3153
* 2203 5
s 3155
= 677 3156
imp 3157 89
all 3158
imp 3159 89
* 1 3156
+ 3161 127
= 17 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
imp 3169 89
imp 3154 3170
imp 3171 89
imp 3172 89
imp 248 3173
imp 3174 89
imp 3175 89
imp 231 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
= 780 3156
imp 3185 89
all 3186
imp 3187 89
+ 3161 112
= 17 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3188 3194
imp 3195 89
imp 3196 89
imp 3154 3197
imp 3198 89
imp 3199 89
imp 248 3200
imp 3201 89
imp 3202 89
imp 231 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 3211 104
imp 3184 3212
all 3213
all 3214
s 3146
= 251 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 306
all 3221
all 3222
all 3223
* 2204 5
s 3225
= 677 3226
imp 3227 89
all 3228
imp 3229 89
* 1 3226
+ 3231 127
= 17 3232
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
imp 3230 3237
imp 3238 89
imp 3239 89
imp 3224 3240
imp 3241 89
imp 3242 89
imp 248 3243
imp 3244 89
imp 3245 89
imp 231 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
= 780 3226
imp 3255 89
all 3256
imp 3257 89
+ 3231 112
= 17 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3258 3264
imp 3265 89
imp 3266 89
imp 3224 3267
imp 3268 89
imp 3269 89
imp 248 3270
imp 3271 89
imp 3272 89
imp 231 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 104
imp 3254 3282
all 3283
all 3284
imp 3285 89
imp 3215 3286
mp 3215 1489 1489
intro 3288
intro 3289
mp 3287 1489 3290
intro 3291
dne 3292
spec 3214 112 3293
spec 3145 5 3294
mp 3088 3295 1489
mp 2879 3296 1489
refl 112
law 3298
subst 3061 112 5 3297 3299
= 25 18
= 1370 2890
imp 3302 89
all 3303
imp 3304 89
+ 2895 262
= 17 3306
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
imp 3305 3311
imp 3312 89
imp 3313 89
imp 2888 3314
imp 3315 89
imp 3316 89
imp 248 3317
imp 3318 89
imp 3319 89
imp 231 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
= 1872 3007
imp 3329 89
all 3330
imp 3331 89
+ 3012 627
= 17 3333
imp 3334 89
all 3335
imp 3336 89
imp 3337 89
imp 3332 3338
imp 3339 89
imp 3340 89
imp 3005 3341
imp 3342 89
imp 3343 89
imp 248 3344
imp 3345 89
imp 3346 89
imp 231 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
all 3353
imp 3354 89
= 112 1
imp 3035 3356
imp 3355 3357
mp 3285 1489 1489
intro 3359
intro 3360
mp 3287 1489 3361
intro 3362
dne 3363
spec 3284 17 3364
spec 3358 1 3365
mp 3328 3366 1489
mp 2918 3367 1489
subst 1844 17 1 3368 2072
refl 8
law 3370
subst 3301 1 17 3369 3371
subst 3060 5 112 3300 3372
subst 3055 8 127 3059 3373
subst 3053 3054 127 3374 1489
intro 3375
mp 2919 1489 1489
intro 3377
intro 3378
mp 2921 1489 3379
intro 3380
dne 3381
mp 2919 3376 3382
intro 3383
mp 2918 1489 1489
intro 3385
intro 3386
mp 2921 1489 3387
intro 3388
dne 3389
mp 2918 3384 3390
intro 3391
mp 2922 1489 1489
intro 3393
intro 3394
mp 2924 1489 3395
intro 3396
dne 3397
mp 2922 3392 3398
intro 3399
mp 2879 1489 1489
intro 3401
intro 3402
mp 2924 1489 3403
intro 3404
dne 3405
mp 2879 3400 3406
intro 3407
mp 2925 3408 1489
mp 3052 1489 3409
intro 3410
gen 3411
mp 2927 1489 3412
intro 3413
dne 3414
mp 3051 1489 3415
intro 3416
gen 3417
mp 2930 3050 3418
intro 3419
dne 3420
intro 3421
mp 2813 1489 1489
intro 3423
intro 3424
mp 2815 1489 3425
intro 3426
dne 3427
mp 2813 3422 3428
intro 3429
mp 2331 1489 1489
intro 3431
intro 3432
mp 2815 1489 3433
intro 3434
dne 3435
mp 2331 3430 3436
intro 3437
mp 2816 1489 1489
intro 3439
intro 3440
mp 2818 1489 3441
intro 3442
dne 3443
mp 2816 3438 3444
intro 3445
mp 2664 1489 1489
intro 3447
intro 3448
mp 2818 1489 3449
intro 3450
dne 3451
mp 2664 3446 3452
intro 3453
mp 2819 3454 1489
mp 2840 1489 3455
intro 3456
gen 3457
mp 2821 1489 3458
intro 3459
dne 3460
mp 37 1489 3461
intro 3462
gen 3463
mp 2824 2839 3464
intro 3465
dne 3466
intro 3467
intro 3468
gen 3469
gen 3470
mp 2741 2812 3471
intro 3472
intro 3473
gen 3474
mp 2746 2805 3475
mp 1333 2737 3476
intro 3477
imp 2824 89
imp 2439 2920
imp 3480 89
imp 3481 89
imp 2401 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
* 678 17
s 3491
= 7 3492
imp 3493 89
all 3494
imp 3495 89
* 1 3492
+ 3497 5
= 112 3498
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
imp 3496 3503
imp 3504 89
imp 3505 89
all 3506
= 262 388
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 377 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
all 3517
spec 405 5 1489
spec 3518 1 3519
spec 403 112 3520
= 262 8
imp 3522 89
imp 2918 3523
imp 3524 89
imp 3525 89
imp 2879 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
* 1183 112
s 3535
= 7 3536
imp 3537 89
all 3538
imp 3539 89
* 1 3536
+ 3541 5
= 127 3542
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3540 3547
imp 3548 89
imp 3549 89
all 3550
imp 862 89
all 3552
imp 3553 89
= 627 388
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
imp 377 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
all 3564
spec 405 17 1489
spec 3565 5 3566
spec 3554 676 3567
= 627 8
imp 3569 89
imp 3035 3570
imp 3571 89
imp 3572 89
imp 2996 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
= 1370 2851
imp 3582 89
all 3583
imp 3584 89
+ 2856 262
= 17 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3585 3591
imp 3592 89
imp 3593 89
imp 2849 3594
imp 3595 89
imp 3596 89
imp 248 3597
imp 3598 89
imp 3599 89
imp 231 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
= 262 25
imp 3609 89
imp 2918 3610
imp 3611 89
imp 3612 89
imp 3608 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
spec 3579 5 1489
spec 3616 1 1489
= 262 224
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 222 3625
imp 3626 89
= 262 241
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
imp 239 3632
imp 3633 89
= 805 264
imp 3635 89
all 3636
imp 3637 89
imp 3638 89
imp 261 3639
imp 3640 89
= 805 279
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 277 3646
imp 3647 89
= 805 297
imp 3649 89
all 3650
imp 3651 89
imp 3652 89
imp 295 3653
imp 3654 89
imp 3648 3655
imp 3641 3656
imp 1963 3657
all 3658
all 3659
all 3660
= 262 2548
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
imp 2547 3666
imp 3667 89
imp 3668 89
imp 3661 3669
imp 3670 89
imp 3671 89
imp 3634 3672
imp 3673 89
imp 3674 89
imp 3627 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
spec 2399 112 1489
* 51 112
s 3682
= 216 3683
imp 3684 89
all 3685
imp 3686 89
* 1 3683
+ 3688 0
= 127 3689
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
imp 3687 3694
imp 3695 89
* 232 112
s 3697
= 233 3698
imp 3699 89
all 3700
imp 3701 89
* 1 3698
+ 3703 51
= 127 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3702 3709
imp 3710 89
* 249 627
s 3712
= 169 3713
imp 3714 89
all 3715
imp 3716 89
* 1 3713
+ 3718 17
= 634 3719
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
imp 3717 3724
imp 3725 89
* 250 627
s 3727
= 7 3728
imp 3729 89
all 3730
imp 3731 89
* 1 3728
+ 3733 5
= 634 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3732 3739
imp 3740 89
* 289 627
s 3742
= 288 3743
imp 3744 89
all 3745
imp 3746 89
* 1 3743
+ 3748 18
= 634 3749
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
imp 3747 3754
imp 3755 89
imp 3741 3756
imp 3726 3757
imp 1138 3758
all 3759
all 3760
all 3761
* 1143 112
s 3763
= 169 3764
imp 3765 89
all 3766
imp 3767 89
* 1 3764
+ 3769 17
= 127 3770
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
imp 3768 3775
imp 3776 89
imp 3777 89
imp 3762 3778
imp 3779 89
imp 3780 89
imp 3711 3781
imp 3782 89
imp 3783 89
imp 3696 3784
imp 3785 89
spec 3678 17 1489
mp 3696 1489 1489
mp 3711 1489 1489
+ 882 1
= 3790 1771
imp 3791 89
all 3792
imp 3793 89
* 676 634
s 3795
= 780 3796
imp 3797 89
all 3798
imp 3799 89
* 1 3796
+ 3801 112
= 805 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
imp 3800 3807
imp 3808 89
* 882 634
s 3810
= 7 3811
imp 3812 89
all 3813
imp 3814 89
* 1 3811
+ 3816 5
= 805 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3815 3822
imp 3823 89
s 135
+ 3825 1
* 1104 634
s 3827
= 3826 3828
imp 3829 89
all 3830
imp 3831 89
* 1 3828
+ 3833 135
= 805 3834
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
imp 3832 3839
imp 3840 89
imp 3824 3841
imp 3809 3842
imp 3794 3843
+ 964 1
= 3845 2204
imp 3846 89
all 3847
imp 3848 89
* 678 805
s 3850
= 169 3851
imp 3852 89
all 3853
imp 3854 89
* 1 3851
+ 3856 17
= 838 3857
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
imp 3855 3862
imp 3863 89
* 964 805
s 3865
= 7 3866
imp 3867 89
all 3868
imp 3869 89
* 1 3866
+ 3871 5
= 838 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3870 3877
imp 3878 89
* 965 805
s 3880
= 288 3881
imp 3882 89
all 3883
imp 3884 89
* 1 3881
+ 3886 18
= 838 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3885 3892
imp 3893 89
imp 3879 3894
imp 3864 3895
imp 3849 3896
all 3897
s 2880
= 251 3899
imp 3900 89
all 3901
imp 3902 89
* 249 838
s 3904
= 169 3905
imp 3906 89
all 3907
imp 3908 89
* 1 3905
+ 3910 17
= 1731 3911
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
imp 3909 3916
imp 3917 89
* 250 838
s 3919
= 7 3920
imp 3921 89
all 3922
imp 3923 89
* 1 3920
+ 3925 5
= 1731 3926
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
imp 3924 3931
imp 3932 89
* 289 838
s 3934
= 288 3935
imp 3936 89
all 3937
imp 3938 89
* 1 3935
+ 3940 18
= 1731 3941
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
imp 3939 3946
imp 3947 89
imp 3933 3948
imp 3918 3949
imp 3903 3950
all 3951
all 3952
spec 3953 17 1489
spec 3898 5 3954
spec 3844 1 3955
+ 838 1
= 3957 1425
imp 3958 89
all 3959
imp 3960 89
= 3790 1731
imp 3962 89
all 3963
imp 3964 89
+ 1731 1
= 3966 5
imp 3967 89
all 3968
imp 3969 89
= 3790 5
imp 3971 89
all 3972
imp 3973 89
imp 3970 3974
imp 3965 3975
= 3845 17
imp 3977 89
all 3978
imp 3979 89
= 3845 5
imp 3981 89
all 3982
imp 3983 89
imp 108 3984
imp 3980 3985
all 3986
s 168
spec 125 3988 1489
spec 3987 805 3989
spec 3976 952 3990
mp 1138 3991 1489
+ 1174 1
= 3993 1425
imp 3994 89
all 3995
imp 3996 89
= 3957 1174
imp 3998 89
all 3999
imp 4000 89
= 3966 1732
imp 4002 89
all 4003
imp 4004 89
+ 1732 1
= 4006 5
imp 4007 89
all 4008
imp 4009 89
imp 4010 3970
imp 4005 4011
+ 2202 1
= 4013 17
imp 4014 89
all 4015
imp 4016 89
= 4013 5
imp 4018 89
all 4019
imp 4020 89
imp 108 4021
imp 4017 4022
all 4023
spec 125 805 1489
spec 4024 951 4025
spec 4012 952 4026
spec 102 805 1489
mp 4001 4027 4028
= 3993 1174
imp 4030 89
all 4031
imp 4032 89
= 4006 1732
imp 4034 89
all 4035
imp 4036 89
imp 4010 4010
imp 4037 4038
+ 2203 1
= 4040 17
imp 4041 89
all 4042
imp 4043 89
= 4040 5
imp 4045 89
all 4046
imp 4047 89
imp 108 4048
imp 4044 4049
all 4050
spec 125 951 1489
spec 4051 951 4052
spec 4039 952 4053
spec 92 951 1489
mp 4033 4054 4055
spec 102 951 1489
mp 3997 4056 4057
mp 3997 4029 4058
mp 3961 3992 4059
mp 1429 3956 4060
mp 3726 4061 1489
mp 3741 4062 1489
intro 4063
intro 4064
intro 4065
gen 4066
gen 4067
gen 4068
mp 3762 1489 4069
mp 3777 4070 1489
intro 4071
mp 3780 3789 4072
intro 4073
mp 3783 3788 4074
intro 4075
mp 3786 3787 4076
intro 4077
mp 3680 3681 4078
intro 4079
mp 2401 1489 4080
imp 1736 3657
all 4082
all 4083
all 4084
= 169 1742
imp 4086 89
all 4087
imp 4088 89
+ 1747 17
= 262 4090
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
imp 4089 4095
imp 4096 89
imp 4097 89
imp 4085 4098
imp 4099 89
imp 4100 89
imp 3634 4101
imp 4102 89
imp 4103 89
imp 3627 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
spec 2437 112 1489
imp 1178 3758
all 4111
all 4112
all 4113
imp 4114 3550
imp 4115 89
imp 4116 89
imp 3711 4117
imp 4118 89
imp 4119 89
imp 3696 4120
imp 4121 89
spec 4107 17 1489
= 3790 1732
imp 4124 89
all 4125
imp 4126 89
imp 4010 3974
imp 4127 4128
spec 3987 951 3989
spec 4129 952 4130
mp 1178 4131 1489
mp 3997 4132 4057
mp 1429 3956 4133
mp 3726 4134 1489
mp 3741 4135 1489
intro 4136
intro 4137
intro 4138
gen 4139
gen 4140
gen 4141
mp 4114 1489 4142
mp 3549 4143 1489
intro 4144
mp 4116 3789 4145
intro 4146
mp 4119 3788 4147
intro 4148
mp 4122 4123 4149
intro 4150
mp 4109 4110 4151
intro 4152
mp 2439 1489 4153
* 1434 112
s 4155
= 288 4156
imp 4157 89
all 4158
imp 4159 89
* 1 4156
+ 4161 18
= 127 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
= 1370 4156
imp 4170 89
all 4171
imp 4172 89
+ 4161 262
= 127 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4173 4179
imp 4180 89
* 1780 127
s 4182
= 1872 4183
imp 4184 89
all 4185
imp 4186 89
* 1 4183
+ 4188 627
= 262 4189
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
imp 4187 4194
imp 4195 89
= 7 4183
imp 4197 89
all 4198
imp 4199 89
+ 4188 5
= 262 4201
imp 4202 89
all 4203
imp 4204 89
imp 4205 89
imp 4200 4206
imp 4207 89
= 262 1
imp 4208 4209
imp 4196 4210
* 2213 262
s 4212
= 169 4213
imp 4214 89
all 4215
imp 4216 89
* 1 4213
+ 4218 17
= 627 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4217 4224
imp 4225 89
= 7 4213
imp 4227 89
all 4228
imp 4229 89
+ 4218 5
= 627 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4230 4236
imp 4237 89
imp 4238 104
imp 4226 4239
all 4240
= 7 3713
imp 4242 89
all 4243
imp 4244 89
+ 3718 5
= 634 4246
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 4245 4251
imp 4252 89
imp 4253 104
imp 3726 4254
all 4255
all 4256
= 805 732
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
imp 731 4262
imp 4263 89
imp 4264 104
imp 3641 4265
all 4266
all 4267
all 4268
spec 745 112 1489
spec 4269 17 4270
spec 4257 964 4271
spec 4241 127 4272
spec 4211 8 4273
mp 4181 4274 1489
+ 1183 1
= 4276 1183
imp 4277 89
all 4278
imp 4279 89
+ 1095 1
= 4281 1095
imp 4282 89
all 4283
imp 4284 89
* 873 127
s 4286
= 780 4287
imp 4288 89
all 4289
imp 4290 89
* 1 4287
+ 4292 112
= 262 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4291 4298
imp 4299 89
* 1095 127
s 4301
= 7 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 5
= 262 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
= 3826 4183
imp 4316 89
all 4317
imp 4318 89
+ 4188 135
= 262 4320
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
imp 4319 4325
imp 4326 89
imp 4315 4327
imp 4300 4328
imp 4285 4329
+ 952 1
= 4331 952
imp 4332 89
all 4333
imp 4334 89
* 951 262
s 4336
= 169 4337
imp 4338 89
all 4339
imp 4340 89
* 1 4337
+ 4342 17
= 627 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4341 4348
imp 4349 89
* 952 262
s 4351
= 7 4352
imp 4353 89
all 4354
imp 4355 89
* 1 4352
+ 4357 5
= 627 4358
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
imp 4356 4363
imp 4364 89
= 288 4213
imp 4366 89
all 4367
imp 4368 89
+ 4218 18
= 627 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4369 4375
imp 4376 89
imp 4365 4377
imp 4350 4378
imp 4335 4379
all 4380
imp 1429 3758
all 4382
all 4383
spec 4384 262 1489
spec 4381 5 4385
spec 4330 1 4386
spec 92 964 1489
mp 4280 4387 4388
mp 3777 4389 1489
mp 3549 4390 1489
mp 4169 4275 4391
mp 2919 4154 4392
intro 4393
mp 3481 4081 4394
intro 4395
mp 3484 3620 4396
intro 4397
mp 3618 3619 4398
intro 4399
mp 3581 1489 4400
intro 4401
gen 4402
mp 3551 3568 4403
intro 4404
dne 4405
mp 3534 1489 4406
intro 4407
gen 4408
mp 3507 3521 4409
intro 4410
dne 4411
intro 4412
mp 1119 1489 1489
intro 4414
intro 4415
mp 1121 1489 4416
intro 4417
dne 4418
mp 1119 4413 4419
intro 4420
mp 1103 1489 1489
intro 4422
intro 4423
mp 1121 1489 4424
intro 4425
dne 4426
mp 1103 4421 4427
intro 4428
mp 1122 1489 1489
intro 4430
intro 4431
mp 1124 1489 4432
intro 4433
dne 4434
mp 1122 4429 4435
intro 4436
mp 248 1489 1489
intro 4438
intro 4439
mp 1124 1489 4440
intro 4441
dne 4442
mp 248 4437 4443
intro 4444
mp 1125 1489 1489
intro 4446
intro 4447
mp 1127 1489 4448
intro 4449
dne 4450
mp 1125 4445 4451
intro 4452
mp 231 1489 1489
intro 4454
intro 4455
mp 1127 1489 4456
intro 4457
dne 4458
mp 231 4453 4459
intro 4460
mp 1128 4461 1489
mp 3490 1489 4462
intro 4463
gen 4464
mp 1130 1489 4465
intro 4466
dne 4467
mp 3479 1489 4468
intro 4469
gen 4470
mp 1133 1489 4471
intro 4472
dne 4473
intro 4474
gen 4475
gen 4476
mp 1229 3478 4477
intro 4478
* 51 17
s 4480
= 677 4481
imp 4482 89
all 4483
imp 4484 89
* 1 4481
+ 4486 127
= 112 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4485 4492
imp 4493 89
= 7 4481
imp 4495 89
all 4496
imp 4497 89
+ 4486 5
= 112 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4498 4504
imp 4505 89
imp 4506 3356
imp 4494 4507
= 169 3683
imp 4509 89
all 4510
imp 4511 89
+ 3688 17
= 127 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4512 4518
imp 4519 89
= 7 3683
imp 4521 89
all 4522
imp 4523 89
+ 3688 5
= 127 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4524 4530
imp 4531 89
imp 4532 104
imp 4520 4533
all 4534
= 627 264
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
imp 261 4540
imp 4541 89
= 627 732
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
imp 731 4547
imp 4548 89
imp 4549 104
imp 4542 4550
all 4551
all 4552
all 4553
spec 745 5 1489
spec 4554 1 4555
spec 743 0 4556
spec 4535 17 4557
spec 4508 0 4558
mp 1077 4559 1489
mp 231 4560 1489
intro 4561
mp 1077 1489 1489
intro 4563
intro 4564
mp 1079 1489 4565
intro 4566
dne 4567
mp 1077 4562 4568
intro 4569
mp 310 1489 1489
intro 4571
intro 4572
mp 1079 1489 4573
intro 4574
dne 4575
mp 310 4570 4576
intro 4577
mp 1080 1489 1489
intro 4579
intro 4580
mp 1082 1489 4581
intro 4582
dne 4583
mp 1080 4578 4584
intro 4585
mp 1082 1489 4440
intro 4587
dne 4588
mp 248 4586 4589
intro 4590
mp 1083 1489 1489
intro 4592
intro 4593
mp 1085 1489 4594
intro 4595
dne 4596
mp 1083 4591 4597
intro 4598
mp 1085 1489 4456
intro 4600
dne 4601
mp 231 4599 4602
intro 4603
mp 1086 4604 1489
mp 1833 1489 4605
intro 4606
gen 4607
mp 1088 1489 4608
intro 4609
dne 4610
mp 1512 1489 4611
intro 4612
gen 4613
mp 1091 1489 4614
intro 4615
dne 4616
intro 4617
gen 4618
mp 1094 4479 4619
intro 4620
= 5 51
= 17 51
* 232 17
s 4624
= 677 4625
imp 4626 89
all 4627
imp 4628 89
* 1 4625
+ 4630 127
= 112 4631
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
imp 4629 4636
imp 4637 89
= 7 4625
imp 4639 89
all 4640
imp 4641 89
+ 4630 5
= 112 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4642 4648
imp 4649 89
imp 4650 3356
imp 4638 4651
= 169 3698
imp 4653 89
all 4654
imp 4655 89
+ 3703 17
= 127 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
= 7 3698
imp 4665 89
all 4666
imp 4667 89
+ 3703 5
= 127 4669
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
imp 4668 4674
imp 4675 89
imp 4676 104
imp 4664 4677
all 4678
spec 743 51 4556
spec 4679 17 4680
spec 4652 51 4681
mp 1047 4682 1489
mp 248 4683 1489
intro 4684
mp 1047 1489 1489
intro 4686
intro 4687
mp 1049 1489 4688
intro 4689
dne 4690
mp 1047 4685 4691
intro 4692
mp 338 1489 1489
intro 4694
intro 4695
mp 1049 1489 4696
intro 4697
dne 4698
mp 338 4693 4699
intro 4700
mp 1050 1489 1489
intro 4702
intro 4703
mp 1052 1489 4704
intro 4705
dne 4706
mp 1050 4701 4707
intro 4708
mp 1052 1489 4440
intro 4710
dne 4711
mp 248 4709 4712
intro 4713
mp 1053 1489 1489
intro 4715
intro 4716
mp 1055 1489 4717
intro 4718
dne 4719
mp 1053 4714 4720
intro 4721
mp 1055 1489 4456
intro 4723
dne 4724
mp 231 4722 4725
intro 4726
mp 1056 4727 1489
mp 4623 1489 4728
intro 4729
gen 4730
mp 1058 1489 4731
intro 4732
dne 4733
mp 4622 1489 4734
intro 4735
gen 4736
mp 1061 1489 4737
intro 4738
dne 4739
intro 4740
gen 4741
mp 1065 4621 4742
intro 4743
imp 1034 1007
all 4745
imp 1092 89
all 4747
imp 4748 89
ind 1034
spec 4747 0 1489
mp 325 4751 1489
intro 4752
mp 4749 4750 4753
spec 1007 1 1489
intro 4755
gen 4756
mp 4746 4754 4757
mp 1035 4744 4758
intro 4759
imp 1134 89
all 4761
imp 4762 89
imp 1007 4763
all 4764
imp 1062 89
all 4766
imp 4767 89
ind 1007
spec 4766 51 1489
mp 353 4770 1489
intro 4771
mp 4768 4769 4772
imp 1954 89
all 4774
imp 4775 89
imp 2543 89
imp 1325 4777
spec 1003 5 1489
spec 4778 1 4779
mp 912 4780 1489
imp 1464 89
all 4782
imp 4783 89
spec 4782 13 1489
mp 995 1489 1489
intro 4786
intro 4787
mp 997 1489 4788
intro 4789
dne 4790
mp 995 4785 4791
intro 4792
mp 4784 1489 4793
intro 4794
gen 4795
mp 1000 4781 4796
intro 4797
dne 4798
mp 4776 1489 4799
intro 4800
gen 4801
mp 1006 1489 4802
intro 4803
dne 4804
intro 4805
gen 4806
mp 4765 4773 4807
mp 1008 4760 4808
intro 4809
= 2610 1436
imp 4811 89
all 4812
imp 4813 89
+ 1441 2608
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4814 4820
imp 4821 89
imp 4822 89
imp 1433 4823
imp 4824 89
imp 4825 89
imp 248 4826
imp 4827 89
imp 4828 89
imp 231 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 2511 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
+ 112 627
s 4844
+ 4845 1
= 4846 1782
imp 4847 89
all 4848
imp 4849 89
+ 1787 4844
= 17 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4850 4856
imp 4857 89
imp 4858 89
imp 1779 4859
imp 4860 89
imp 4861 89
imp 248 4862
imp 4863 89
imp 4864 89
imp 231 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 2570 4874
imp 4875 89
imp 4876 89
all 4877
imp 4878 89
+ 112 634
s 4880
+ 4881 1
= 4882 2215
imp 4883 89
all 4884
imp 4885 89
+ 2220 4880
= 17 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4886 4892
imp 4893 89
imp 4894 89
imp 2212 4895
imp 4896 89
imp 4897 89
imp 248 4898
imp 4899 89
imp 4900 89
imp 231 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 2693 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
spec 4913 1 1489
= 127 224
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 222 4921
imp 4922 89
= 127 241
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 239 4928
imp 4929 89
= 634 264
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
imp 261 4935
imp 4936 89
= 634 279
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
imp 277 4942
imp 4943 89
= 634 297
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
imp 295 4949
imp 4950 89
imp 4944 4951
imp 4937 4952
imp 1138 4953
all 4954
all 4955
all 4956
= 169 1145
imp 4958 89
all 4959
imp 4960 89
+ 1150 17
= 127 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4961 4967
imp 4968 89
imp 4969 89
imp 4957 4970
imp 4971 89
imp 4972 89
imp 4930 4973
imp 4974 89
imp 4975 89
imp 4923 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
spec 2568 17 1489
= 216 4481
imp 4983 89
all 4984
imp 4985 89
+ 4486 0
= 112 4987
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
imp 4986 4992
imp 4993 89
= 233 4625
imp 4995 89
all 4996
imp 4997 89
+ 4630 51
= 112 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4998 5004
imp 5005 89
= 169 514
imp 5007 89
all 5008
imp 5009 89
* 1 514
+ 5011 17
= 627 5012
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
imp 5010 5017
imp 5018 89
* 250 262
s 5020
= 7 5021
imp 5022 89
all 5023
imp 5024 89
* 1 5021
+ 5026 5
= 627 5027
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
imp 5025 5032
imp 5033 89
* 289 262
s 5035
= 288 5036
imp 5037 89
all 5038
imp 5039 89
* 1 5036
+ 5041 18
= 627 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 89
imp 5040 5047
imp 5048 89
imp 5034 5049
imp 5019 5050
imp 916 5051
all 5052
all 5053
all 5054
imp 5055 3506
imp 5056 89
imp 5057 89
imp 5006 5058
imp 5059 89
imp 5060 89
imp 4994 5061
imp 5062 89
spec 4979 5 1489
mp 4994 1489 1489
mp 5006 1489 1489
= 3790 1174
imp 5067 89
all 5068
imp 5069 89
* 676 627
s 5071
= 780 5072
imp 5073 89
all 5074
imp 5075 89
* 1 5072
+ 5077 112
= 634 5078
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 5076 5083
imp 5084 89
* 882 627
s 5086
= 7 5087
imp 5088 89
all 5089
imp 5090 89
* 1 5087
+ 5092 5
= 634 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
imp 5091 5098
imp 5099 89
* 1104 627
s 5101
= 3826 5102
imp 5103 89
all 5104
imp 5105 89
* 1 5102
+ 5107 135
= 634 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5106 5113
imp 5114 89
imp 5100 5115
imp 5085 5116
imp 5070 5117
= 3845 1732
imp 5119 89
all 5120
imp 5121 89
* 678 634
s 5123
= 169 5124
imp 5125 89
all 5126
imp 5127 89
* 1 5124
+ 5129 17
= 805 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
imp 5128 5135
imp 5136 89
* 964 634
s 5138
= 7 5139
imp 5140 89
all 5141
imp 5142 89
* 1 5139
+ 5144 5
= 805 5145
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 5143 5150
imp 5151 89
* 965 634
s 5153
= 288 5154
imp 5155 89
all 5156
imp 5157 89
* 1 5154
+ 5159 18
= 805 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5158 5165
imp 5166 89
imp 5152 5167
imp 5137 5168
imp 5122 5169
all 5170
* 249 805
s 5172
= 169 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 17
= 838 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
* 250 805
s 5187
= 7 5188
imp 5189 89
all 5190
imp 5191 89
* 1 5188
+ 5193 5
= 838 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5192 5199
imp 5200 89
* 289 805
s 5202
= 288 5203
imp 5204 89
all 5205
imp 5206 89
* 1 5203
+ 5208 18
= 838 5209
imp 5210 89
all 5211
imp 5212 89
imp 5213 89
imp 5207 5214
imp 5215 89
imp 5201 5216
imp 5186 5217
imp 2405 5218
all 5219
all 5220
spec 5221 17 1489
spec 5171 5 5222
spec 5118 1 5223
+ 805 1
= 5225 951
imp 5226 89
all 5227
imp 5228 89
= 3790 838
imp 5230 89
all 5231
imp 5232 89
= 3957 5
imp 5234 89
all 5235
imp 5236 89
imp 5237 3974
imp 5233 5238
spec 3987 634 3989
spec 5239 873 5240
mp 916 5241 1489
spec 102 634 1489
mp 5229 5242 5243
mp 1264 5224 5244
mp 5019 5245 1489
mp 5034 5246 1489
intro 5247
intro 5248
intro 5249
gen 5250
gen 5251
gen 5252
mp 5055 1489 5253
mp 3505 5254 1489
intro 5255
mp 5057 5066 5256
intro 5257
mp 5060 5065 5258
intro 5259
mp 5063 5064 5260
intro 5261
mp 4981 4982 5262
intro 5263
mp 2570 1489 5264
= 169 1425
imp 5266 89
all 5267
imp 5268 89
imp 643 395
imp 5269 5270
all 5271
all 5272
imp 5273 89
imp 4858 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
= 169 1771
imp 5282 89
all 5283
imp 5284 89
imp 5285 815
all 5286
all 5287
imp 5288 89
imp 2255 5289
imp 5290 89
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 847 395
imp 798 5298
all 5299
all 5300
imp 5301 89
imp 794 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
all 5310
= 1731 807
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 804 5316
imp 5317 89
imp 5318 395
imp 798 5319
all 5320
all 5321
imp 5322 89
imp 794 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
all 5331
all 5332
spec 830 17 1489
spec 5333 5 5334
spec 5311 882 5335
spec 5297 1843 5336
+ 127 634
s 5338
+ 5339 1
= 5340 2215
imp 5341 89
all 5342
imp 5343 89
+ 2220 5338
= 17 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5344 5350
imp 5351 89
imp 5352 89
imp 2212 5353
imp 5354 89
imp 5355 89
imp 248 5356
imp 5357 89
imp 5358 89
imp 231 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 3903 306
all 5368
all 5369
all 5370
+ 262 805
s 5372
+ 5373 1
s 1425
* 5375 5
s 5376
= 5374 5377
imp 5378 89
all 5379
imp 5380 89
* 1 5377
+ 5382 5372
= 17 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5381 5388
imp 5389 89
imp 5390 89
imp 5371 5391
imp 5392 89
imp 5393 89
imp 248 5394
imp 5395 89
imp 5396 89
imp 231 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
= 112 224
imp 5406 89
all 5407
imp 5408 89
imp 5409 89
imp 222 5410
imp 5411 89
= 112 241
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 239 5417
imp 5418 89
= 627 279
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 277 5424
imp 5425 89
= 627 297
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 295 5431
imp 5432 89
imp 5426 5433
imp 4542 5434
imp 2208 5435
all 5436
all 5437
all 5438
= 112 5345
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5344 5444
imp 5445 89
imp 5446 89
imp 5439 5447
imp 5448 89
imp 5449 89
imp 5419 5450
imp 5451 89
imp 5452 89
imp 5412 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
spec 5403 5 1489
spec 5456 1 1489
* 51 127
s 5461
= 216 5462
imp 5463 89
all 5464
imp 5465 89
* 1 5462
+ 5467 0
= 262 5468
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
imp 5466 5473
imp 5474 89
= 216 1095
imp 5476 89
all 5477
imp 5478 89
= 216 952
imp 5480 89
all 5481
imp 5482 89
* 51 262
s 5484
= 7 5485
imp 5486 89
all 5487
imp 5488 89
* 1 5485
+ 5490 5
= 627 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5489 5496
imp 5497 89
imp 5498 4506
imp 5483 5499
spec 5272 0 1489
spec 5500 0 5501
spec 329 1143 1489
mp 5479 5502 5503
mp 5475 5504 1489
mp 231 1489 5505
* 232 127
s 5507
= 233 5508
imp 5509 89
all 5510
imp 5511 89
* 1 5508
+ 5513 51
= 262 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5512 5519
imp 5520 89
= 233 1095
imp 5522 89
all 5523
imp 5524 89
= 233 952
imp 5526 89
all 5527
imp 5528 89
* 232 262
s 5530
= 7 5531
imp 5532 89
all 5533
imp 5534 89
* 1 5531
+ 5536 5
= 627 5537
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
imp 5535 5542
imp 5543 89
imp 5544 4650
imp 5529 5545
spec 5272 51 1489
spec 5546 51 5547
= 216 873
imp 5549 89
all 5550
imp 5551 89
= 233 6
imp 5553 89
all 5554
imp 5555 89
imp 414 5556
spec 175 51 1489
spec 5557 1143 5558
spec 329 627 1489
mp 5552 5559 5560
mp 5525 5548 5561
mp 5521 5562 1489
mp 248 1489 5563
= 17 838
imp 5565 89
* 289 634
s 5567
= 288 5568
imp 5569 89
all 5570
imp 5571 89
* 1 5568
+ 5573 18
= 805 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5572 5579
imp 5580 89
+ 289 1
= 5582 1771
imp 5583 89
all 5584
imp 5585 89
+ 1104 1
= 5587 2204
imp 5588 89
all 5589
imp 5590 89
* 1104 805
s 5592
= 7 5593
imp 5594 89
all 5595
imp 5596 89
* 1 5593
+ 5598 5
= 838 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5597 5604
imp 5605 89
* 1104 262
s 5607
= 7 5608
imp 5609 89
all 5610
imp 5611 89
* 1 5608
+ 5613 5
= 627 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5612 5619
imp 5620 89
imp 5606 5621
imp 5591 5622
= 169 3899
imp 5624 89
all 5625
imp 5626 89
* 168 838
s 5628
= 7 5629
imp 5630 89
all 5631
imp 5632 89
* 1 5629
+ 5634 5
= 1731 5635
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 5633 5640
imp 5641 89
imp 5642 643
imp 5627 5643
all 5644
spec 5645 3988 1489
spec 5623 8 5646
= 5587 6
imp 5648 89
all 5649
imp 5650 89
imp 3974 5651
spec 175 3988 1489
spec 5652 1174 5653
mp 1736 5654 1489
mp 5586 5647 5655
* 250 634
s 5657
= 7 5658
imp 5659 89
all 5660
imp 5661 89
* 1 5658
+ 5663 5
= 805 5664
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 5662 5669
imp 5670 89
* 249 634
s 5672
= 169 5673
imp 5674 89
all 5675
imp 5676 89
* 1 5673
+ 5678 17
= 805 5679
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 5677 5684
imp 5685 89
= 3790 2203
imp 5687 89
all 5688
imp 5689 89
* 676 805
s 5691
= 780 5692
imp 5693 89
all 5694
imp 5695 89
* 1 5692
+ 5697 112
= 838 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
imp 5696 5703
imp 5704 89
* 882 805
s 5706
= 7 5707
imp 5708 89
all 5709
imp 5710 89
* 1 5707
+ 5712 5
= 838 5713
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 5711 5718
imp 5719 89
= 3826 5593
imp 5721 89
all 5722
imp 5723 89
+ 5598 135
= 838 5725
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
imp 5724 5730
imp 5731 89
imp 5720 5732
imp 5705 5733
imp 5690 5734
= 3845 2880
imp 5736 89
all 5737
imp 5738 89
* 678 838
s 5740
= 169 5741
imp 5742 89
all 5743
imp 5744 89
* 1 5741
+ 5746 17
= 1731 5747
imp 5748 89
all 5749
imp 5750 89
imp 5751 89
imp 5745 5752
imp 5753 89
* 964 838
s 5755
= 7 5756
imp 5757 89
all 5758
imp 5759 89
* 1 5756
+ 5761 5
= 1731 5762
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
imp 5760 5767
imp 5768 89
* 965 838
s 5770
= 288 5771
imp 5772 89
all 5773
imp 5774 89
* 1 5771
+ 5776 18
= 1731 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5775 5782
imp 5783 89
imp 5769 5784
imp 5754 5785
imp 5739 5786
all 5787
* 249 1731
s 5789
= 169 5790
imp 5791 89
all 5792
imp 5793 89
* 1 5790
+ 5795 17
= 2202 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5794 5801
imp 5802 89
* 250 1731
s 5804
= 7 5805
imp 5806 89
all 5807
imp 5808 89
* 1 5805
+ 5810 5
= 2202 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5809 5816
imp 5817 89
* 289 1731
s 5819
= 288 5820
imp 5821 89
all 5822
imp 5823 89
* 1 5820
+ 5825 18
= 2202 5826
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 5824 5831
imp 5832 89
imp 5818 5833
imp 5803 5834
imp 3001 5835
all 5836
all 5837
spec 5838 17 1489
spec 5788 5 5839
spec 5735 1 5840
mp 1736 5841 1489
= 780 1771
imp 5843 89
all 5844
imp 5845 89
all 5645
s 2997
= 169 5848
imp 5849 89
all 5850
imp 5851 89
* 168 1731
s 5853
= 7 5854
imp 5855 89
all 5856
imp 5857 89
* 1 5854
+ 5859 5
= 2202 5860
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 5858 5865
imp 5866 89
imp 5867 814
imp 5852 5868
all 5869
all 5870
= 677 2204
imp 5872 89
all 5873
imp 5874 89
* 676 262
s 5876
= 7 5877
imp 5878 89
all 5879
imp 5880 89
* 1 5877
+ 5882 5
= 627 5883
imp 5884 89
all 5885
imp 5886 89
imp 5887 89
imp 5881 5888
imp 5889 89
= 7 5692
imp 5891 89
all 5892
imp 5893 89
+ 5697 5
= 838 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5894 5900
imp 5901 89
imp 5890 5902
imp 5875 5903
imp 5871 5904
s 3216
= 169 5906
imp 5907 89
all 5908
imp 5909 89
* 168 2202
s 5911
= 7 5912
imp 5913 89
all 5914
imp 5915 89
* 1 5912
+ 5917 5
= 2841 5918
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
imp 5916 5923
imp 5924 89
imp 5925 847
imp 5910 5926
all 5927
all 5928
imp 643 5642
imp 5627 5930
imp 5929 5931
all 5932
* 168 2841
s 5934
= 7 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 5
= 2958 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
imp 5948 5642
imp 626 5949
all 5950
all 5951
imp 814 5867
imp 855 5953
imp 5952 5954
all 5955
all 5956
* 168 2958
s 5958
= 7 5959
imp 5960 89
all 5961
imp 5962 89
* 1 5959
+ 5964 5
= 3146 5965
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
imp 5963 5970
imp 5971 89
= 2202 636
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 633 5977
imp 5978 89
imp 5972 5979
imp 626 5980
all 5981
all 5982
= 838 758
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 756 5988
imp 5989 89
imp 5990 5925
imp 855 5991
imp 5983 5992
all 5993
all 5994
all 5995
* 168 3146
s 5997
= 7 5998
imp 5999 89
all 6000
imp 6001 89
v n15
* 1 5998
+ 6004 5
= 6003 6005
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
imp 6002 6010
imp 6011 89
imp 6012 643
imp 626 6013
all 6014
all 6015
imp 862 5948
imp 855 6017
imp 6016 6018
all 6019
all 6020
all 6021
all 6022
v n16
= 6024 840
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 837 6029
imp 6030 89
imp 6031 643
imp 626 6032
all 6033
all 6034
= 3146 636
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
imp 633 6040
imp 6041 89
imp 862 6042
imp 855 6043
imp 6035 6044
all 6045
all 6046
all 6047
all 6048
all 6049
spec 871 634 1489
spec 6050 627 6051
spec 6023 127 6052
spec 5996 112 6053
spec 5957 1425 6054
spec 5933 17 6055
spec 5905 5 6056
mp 5847 6057 1489
= 780 250
imp 6059 89
all 6060
imp 6061 89
= 677 882
imp 6063 89
all 6064
imp 6065 89
= 677 5
imp 6067 89
all 6068
imp 6069 89
imp 3974 6070
imp 6066 6071
= 1370 17
imp 6073 89
all 6074
imp 6075 89
= 1370 5
imp 6077 89
all 6078
imp 6079 89
imp 108 6080
imp 6076 6081
all 6082
spec 125 168 1489
spec 6083 3988 6084
spec 6072 1425 6085
spec 102 168 1489
mp 6062 6086 6087
mp 1775 6088 1489
mp 5846 6058 6089
mp 271 6090 1489
mp 5686 5842 6091
= 3790 2204
imp 6093 89
all 6094
imp 6095 89
* 882 262
s 6097
= 7 6098
imp 6099 89
all 6100
imp 6101 89
* 1 6098
+ 6103 5
= 627 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 89
imp 6102 6109
imp 6110 89
imp 6111 5720
imp 6096 6112
imp 5871 6113
spec 5933 168 6055
spec 6114 1 6115
mp 5847 6116 1489
mp 1775 6117 1489
mp 286 6118 1489
mp 5671 6092 6119
mp 5581 5656 6120
intro 6121
= 780 1731
imp 6123 89
all 6124
imp 6125 89
= 3790 6
imp 6127 89
all 6128
imp 6129 89
imp 6070 6130
spec 175 168 1489
spec 6131 838 6132
= 113 1731
imp 6134 89
all 6135
imp 6136 89
imp 3356 89
imp 6138 6070
imp 750 6139
spec 210 17 1489
spec 6140 838 6141
= 780 1732
imp 6143 89
all 6144
imp 6145 89
= 677 6
imp 6147 89
all 6148
imp 6149 89
imp 6150 750
spec 437 17 1489
spec 6151 838 6152
imp 6130 6070
spec 437 168 1489
spec 6154 1174 6155
mp 1775 6156 1489
mp 6146 6153 6157
mp 6137 6142 6158
mp 5566 6159 1489
mp 6126 6133 6160
mp 1736 6122 6161
mp 304 1489 6162
intro 6163
s 3054
+ 6165 1
s 2064
* 6167 262
s 6168
= 6166 6169
imp 6170 89
all 6171
imp 6172 89
* 1 6169
+ 6174 3054
= 627 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6173 6180
imp 6181 89
subst 1844 17 838 1489 2072
+ 5 17
s 6184
+ 6185 1
s 2204
* 6187 262
s 6188
= 6186 6189
imp 6190 89
all 6191
imp 6192 89
* 1 6189
+ 6194 6184
= 627 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6193 6200
imp 6201 89
* 1732 127
s 6203
= 169 6204
imp 6205 89
all 6206
imp 6207 89
* 1 6204
+ 6209 17
= 262 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
imp 6208 6215
imp 6216 89
= 1872 6204
imp 6218 89
all 6219
imp 6220 89
+ 6209 627
= 262 6222
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
imp 6221 6227
imp 6228 89
* 2203 262
s 6230
= 1900 6231
imp 6232 89
all 6233
imp 6234 89
* 1 6231
+ 6236 634
= 627 6237
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 6235 6242
imp 6243 89
= 7 6231
imp 6245 89
all 6246
imp 6247 89
+ 6236 5
= 627 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6248 6254
imp 6255 89
imp 6256 3053
imp 6244 6257
* 2880 627
s 6259
= 169 6260
imp 6261 89
all 6262
imp 6263 89
* 1 6260
+ 6265 17
= 634 6266
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 6264 6271
imp 6272 89
= 7 6260
imp 6274 89
all 6275
imp 6276 89
+ 6265 5
= 634 6278
imp 6279 89
all 6280
imp 6281 89
imp 6282 89
imp 6277 6283
imp 6284 89
imp 6285 104
imp 6273 6286
all 6287
= 7 5673
imp 6289 89
all 6290
imp 6291 89
+ 5678 5
= 805 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6292 6298
imp 6299 89
imp 6300 104
imp 5686 6301
all 6302
all 6303
= 838 264
imp 6305 89
all 6306
imp 6307 89
imp 6308 89
imp 261 6309
imp 6310 89
= 838 732
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 731 6316
imp 6317 89
imp 6318 104
imp 6311 6319
all 6320
all 6321
all 6322
spec 745 127 1489
spec 6323 112 6324
spec 6304 838 6325
spec 6288 262 6326
spec 6258 5 6327
* 1732 634
s 6329
= 1872 6330
imp 6331 89
all 6332
imp 6333 89
* 1 6330
+ 6335 627
= 805 6336
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 6334 6341
imp 6342 89
= 4006 1771
imp 6344 89
all 6345
imp 6346 89
= 4040 2204
imp 6348 89
all 6349
imp 6350 89
* 2203 805
s 6352
= 7 6353
imp 6354 89
all 6355
imp 6356 89
* 1 6353
+ 6358 5
= 838 6359
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
imp 6357 6364
imp 6365 89
imp 6366 6256
imp 6351 6367
spec 5645 838 1489
spec 6368 262 6369
= 4040 2203
imp 6371 89
all 6372
imp 6373 89
imp 4048 4048
imp 6374 6375
+ 2880 1
= 6377 17
imp 6378 89
all 6379
imp 6380 89
= 6377 5
imp 6382 89
all 6383
imp 6384 89
imp 108 6385
imp 6381 6386
all 6387
spec 125 1174 1489
spec 6388 1174 6389
spec 6376 1425 6390
spec 92 1174 1489
mp 4037 6391 6392
spec 102 1174 1489
mp 6347 6393 6394
mp 6347 6370 6395
mp 6343 6396 1489
mp 6229 6328 6397
* 6 262
s 6399
= 780 6400
imp 6401 89
all 6402
imp 6403 89
* 1 6400
+ 6405 112
= 627 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6404 6411
imp 6412 89
subst 6413 17 838 1489 1489
mp 6217 6398 6414
+ 634 5
s 6416
+ 6417 1
= 6418 6189
imp 6419 89
all 6420
imp 6421 89
+ 6194 6416
= 627 6423
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
imp 6422 6428
imp 6429 89
* 1771 127
s 6431
= 7 6432
imp 6433 89
all 6434
imp 6435 89
* 1 6432
+ 6437 5
= 262 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6436 6443
imp 6444 89
= 3993 6432
imp 6446 89
all 6447
imp 6448 89
+ 6437 838
= 262 6450
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
imp 6449 6455
imp 6456 89
* 2204 262
s 6458
= 4006 6459
imp 6460 89
all 6461
imp 6462 89
* 1 6459
+ 6464 1731
= 627 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6463 6470
imp 6471 89
= 7 6459
imp 6473 89
all 6474
imp 6475 89
+ 6464 5
= 627 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 6476 6482
imp 6483 89
= 838 1
imp 6484 6485
imp 6472 6486
* 3899 627
s 6488
= 169 6489
imp 6490 89
all 6491
imp 6492 89
* 1 6489
+ 6494 17
= 634 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6493 6500
imp 6501 89
= 7 6489
imp 6503 89
all 6504
imp 6505 89
+ 6494 5
= 634 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6506 6512
imp 6513 89
imp 6514 104
imp 6502 6515
all 6516
spec 6304 1174 6325
spec 6517 805 6518
spec 6487 1 6519
* 1771 634
s 6521
= 3993 6522
imp 6523 89
all 6524
imp 6525 89
* 1 6522
+ 6527 838
= 805 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6526 6533
imp 6534 89
+ 1771 1
= 6536 1771
imp 6537 89
all 6538
imp 6539 89
+ 2204 1
= 6541 2204
imp 6542 89
all 6543
imp 6544 89
* 2204 805
s 6546
= 7 6547
imp 6548 89
all 6549
imp 6550 89
* 1 6547
+ 6552 5
= 838 6553
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
imp 6551 6558
imp 6559 89
imp 6560 6484
imp 6545 6561
spec 5645 1174 1489
spec 6562 805 6563
spec 92 1425 1489
mp 6540 6564 6565
mp 6535 6566 1489
mp 6457 6520 6567
* 2064 262
s 6569
= 169 6570
imp 6571 89
all 6572
imp 6573 89
* 1 6570
+ 6575 17
= 627 6576
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
imp 6574 6581
imp 6582 89
subst 6583 17 838 1489 1489
mp 6445 6568 6584
subst 6430 805 1 6585 1489
subst 6202 262 5 6415 6586
subst 6182 838 17 6183 6587
mp 304 1489 6588
intro 6589
mp 5566 6164 6590
intro 6591
dne 6592
intro 6593
intro 6594
intro 6595
gen 6596
gen 6597
gen 6598
mp 1779 1489 6599
mp 4858 6600 1489
intro 6601
mp 4861 5564 6602
intro 6603
mp 4864 5506 6604
intro 6605
mp 4867 5460 6606
intro 6607
mp 5458 5459 6608
intro 6609
intro 6610
mp 5273 1489 1489
intro 6612
intro 6613
mp 5275 1489 6614
intro 6615
dne 6616
mp 5273 6611 6617
intro 6618
mp 4858 1489 1489
intro 6620
intro 6621
mp 5275 1489 6622
intro 6623
dne 6624
mp 4858 6619 6625
intro 6626
mp 5276 6627 1489
mp 5405 1489 6628
intro 6629
gen 6630
mp 5278 1489 6631
intro 6632
dne 6633
mp 5367 1489 6634
intro 6635
gen 6636
mp 5281 5337 6637
intro 6638
dne 6639
mp 4873 5265 6640
intro 6641
mp 4876 4916 6642
intro 6643
mp 4915 1489 6644
intro 6645
gen 6646
mp 3507 3521 6647
intro 6648
dne 6649
intro 6650
mp 897 1489 1489
intro 6652
intro 6653
mp 899 1489 6654
intro 6655
dne 6656
mp 897 6651 6657
intro 6658
mp 881 1489 1489
intro 6660
intro 6661
mp 899 1489 6662
intro 6663
dne 6664
mp 881 6659 6665
intro 6666
mp 900 1489 1489
intro 6668
intro 6669
mp 902 1489 6670
intro 6671
dne 6672
mp 900 6667 6673
intro 6674
mp 902 1489 4440
intro 6676
dne 6677
mp 248 6675 6678
intro 6679
mp 903 1489 1489
intro 6681
intro 6682
mp 905 1489 6683
intro 6684
dne 6685
mp 903 6680 6686
intro 6687
mp 905 1489 4456
intro 6689
dne 6690
mp 231 6688 6691
intro 6692
mp 906 6693 1489
mp 4879 1489 6694
intro 6695
gen 6696
mp 908 1489 6697
intro 6698
dne 6699
mp 4843 1489 6700
intro 6701
gen 6702
mp 911 1489 6703
intro 6704
dne 6705
intro 6706
gen 6707
gen 6708
mp 1004 4810 6709
intro 6710
imp 6300 89
all 6712
imp 847 89
all 6714
imp 6715 89
= 1731 388
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
imp 377 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
all 6726
spec 405 627 1489
spec 6727 262 6728
spec 6716 5 6729
= 7 514
imp 6731 89
all 6732
imp 6733 89
+ 5011 5
= 627 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6734 6740
imp 6741 89
= 169 5072
imp 6743 89
all 6744
imp 6745 89
+ 5077 17
= 634 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6746 6752
imp 6753 89
= 7 5072
imp 6755 89
all 6756
imp 6757 89
+ 5077 5
= 634 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6758 6764
imp 6765 89
imp 6766 104
imp 6754 6767
= 7 5124
imp 6769 89
all 6770
imp 6771 89
+ 5129 5
= 805 6773
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
imp 6772 6778
imp 6779 89
imp 6780 104
imp 5137 6781
all 6782
= 7 5173
imp 6784 89
all 6785
imp 6786 89
+ 5178 5
= 838 6788
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
imp 6787 6793
imp 6794 89
imp 6795 104
imp 5186 6796
all 6797
all 6798
= 1731 264
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
imp 261 6804
imp 6805 89
= 1731 732
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 731 6811
imp 6812 89
imp 6813 104
imp 6806 6814
all 6815
all 6816
all 6817
spec 745 262 1489
spec 6818 127 6819
spec 6799 17 6820
spec 6783 1 6821
spec 6768 5 6822
= 780 127
imp 6824 89
all 6825
imp 6826 89
= 677 262
imp 6828 89
all 6829
imp 6830 89
imp 5902 6766
imp 6831 6832
imp 5642 814
imp 798 6834
all 6835
spec 6836 17 1489
spec 6833 1 6837
mp 6827 6838 1489
mp 6300 6839 1489
mp 6742 6823 6840
mp 5019 6841 1489
subst 5902 1 5 6842 1489
mp 5686 1489 6843
intro 6844
gen 6845
mp 6713 6730 6846
intro 6847
dne 6848
intro 6849
intro 6850
intro 6851
gen 6852
gen 6853
gen 6854
gen 6855
gen 6856
gen 6857
gen 6858
mp 872 6711 6859
intro 6860
imp 494 453
imp 414 6862
all 6863
+ 262 17
+ 6865 1
= 6866 5
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
imp 6873 89
imp 414 6874
imp 6875 89
imp 6876 89
all 6877
+ 2332 1
= 6879 5
imp 6880 89
all 6881
imp 6882 89
imp 6883 89
imp 456 6884
imp 6885 89
imp 6886 89
imp 414 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
spec 466 113 1489
spec 6892 5 6893
= 169 634
imp 6895 89
all 6896
imp 6897 89
imp 6898 5298
all 6899
all 6900
imp 6901 89
imp 1241 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 814 765
imp 798 6911
all 6912
all 6913
imp 6914 89
all 6915
+ 262 1
= 6917 5
imp 6918 89
all 6919
imp 6920 89
= 8 262
imp 6922 89
all 6923
imp 6924 89
imp 6925 453
imp 414 6926
all 6927
+ 627 1
= 6929 5
imp 6930 89
all 6931
imp 6932 89
imp 847 765
imp 6898 6934
all 6935
all 6936
imp 6937 89
all 6938
imp 6939 89
imp 6933 6940
imp 6928 6941
imp 414 6942
+ 634 1
= 6944 5
imp 6945 89
all 6946
imp 6947 89
imp 5642 765
imp 626 6949
all 6950
all 6951
imp 6952 89
all 6953
imp 6954 89
imp 6948 6955
imp 456 6956
imp 414 6957
all 6958
= 5225 5
imp 6960 89
all 6961
imp 6962 89
imp 5979 765
imp 626 6964
all 6965
all 6966
imp 6967 89
all 6968
imp 6969 89
imp 6963 6970
imp 456 6971
imp 414 6972
all 6973
all 6974
spec 778 127 1489
spec 6975 112 6976
spec 6959 17 6977
spec 6943 1 6978
mp 414 6979 1489
mp 6864 6980 1489
= 6917 6865
imp 6982 89
all 6983
imp 6984 89
= 6929 2332
imp 6986 89
all 6987
imp 6988 89
imp 6883 6933
imp 6989 6990
= 6944 17
imp 6992 89
all 6993
imp 6994 89
imp 108 6948
imp 6995 6996
all 6997
spec 125 127 1489
spec 6998 1841 6999
spec 6991 1 7000
= 1841 1841
spec 6983 5 1489
refl 1841
law 7004
mp 7002 7003 7005
intro 7006
mp 6985 7001 7007
mp 6870 7008 1489
mp 6921 6981 7009
= 169 805
imp 7011 89
all 7012
imp 7013 89
imp 5642 395
imp 7014 7015
all 7016
all 7017
imp 7018 89
imp 1382 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
* 678 112
s 7028
= 677 7029
imp 7030 89
all 7031
imp 7032 89
* 1 7029
+ 7034 127
= 5 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7033 7040
imp 7041 89
= 7 511
imp 7043 89
all 7044
imp 7045 89
* 1 511
+ 7047 5
= 127 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
imp 7046 7053
imp 7054 89
= 112 7048
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7046 7060
imp 7061 89
imp 7055 7062
imp 6898 7063
all 7064
all 7065
imp 7066 89
imp 7042 7067
imp 7068 89
imp 7069 89
all 7070
imp 6925 546
imp 414 7072
all 7073
= 8 627
imp 7075 89
all 7076
imp 7077 89
imp 7078 612
imp 414 7079
all 7080
* 1143 127
s 7082
= 169 7083
imp 7084 89
all 7085
imp 7086 89
* 1 7083
+ 7088 17
= 5 7089
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
imp 7087 7094
imp 7095 89
= 262 636
imp 7097 89
all 7098
imp 7099 89
imp 7100 89
imp 633 7101
imp 7102 89
imp 7103 650
imp 7014 7104
all 7105
all 7106
imp 7107 89
imp 7096 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 449 7113
imp 7081 7114
imp 608 7115
imp 449 498
imp 414 7117
all 7118
= 5 5012
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 5010 7124
imp 7125 89
= 627 807
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
imp 804 7131
imp 7132 89
= 112 807
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 804 7138
imp 7139 89
imp 7133 7140
imp 626 7141
all 7142
all 7143
imp 7144 89
imp 7126 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 494 7150
imp 7119 7151
imp 490 7152
all 7153
spec 666 1 1489
spec 665 5 7155
spec 7154 112 7156
spec 7116 17 7157
mp 410 7158 1489
mp 7074 7159 1489
= 6879 17
imp 7161 89
all 7162
imp 7163 89
= 113 2332
imp 7165 89
all 7166
imp 7167 89
+ 634 127
= 128 7169
imp 7170 89
all 7171
imp 7172 89
+ 7169 1
= 7174 5
imp 7175 89
all 7176
imp 7177 89
imp 7178 750
imp 7173 7179
= 6917 17
imp 7181 89
all 7182
imp 7183 89
imp 108 6921
imp 7184 7185
all 7186
spec 125 17 1489
spec 7187 6865 7188
spec 7180 5 7189
+ 17 262
= 7191 6865
spec 7166 262 1489
= 113 1843
spec 15 17 1489
spec 7194 262 7195
mp 7192 7193 7196
intro 7197
mp 7168 7190 7198
mp 7164 7199 1489
mp 117 7160 7200
= 169 838
imp 7202 89
all 7203
imp 7204 89
imp 5867 395
imp 7205 7206
all 7207
all 7208
imp 7209 89
imp 2289 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
spec 7216 1 1489
imp 847 7062
imp 6898 7220
all 7221
all 7222
imp 7223 89
imp 7042 7224
imp 7225 89
spec 7022 17 1489
mp 7042 1489 1489
= 780 805
imp 7229 89
all 7230
imp 7231 89
= 262 4246
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 4245 7237
imp 7238 89
= 127 4246
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 4245 7244
imp 7245 89
imp 7239 7246
imp 7232 7247
= 262 807
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
imp 804 7253
imp 7254 89
imp 7133 7255
imp 7205 7256
all 7257
spec 7258 5 1489
spec 7248 1 7259
mp 6898 7260 1489
= 7 3905
imp 7262 89
all 7263
imp 7264 89
+ 3910 5
= 1731 7266
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
imp 7265 7271
imp 7272 89
imp 7273 7239
imp 7232 7274
imp 5867 7133
imp 7205 7276
all 7277
spec 7278 5 1489
spec 7275 1 7279
mp 6898 7280 1489
mp 847 7281 1489
mp 7055 7261 7282
intro 7283
intro 7284
gen 7285
gen 7286
mp 7223 7228 7287
intro 7288
mp 7226 7227 7289
intro 7290
mp 7024 7219 7291
intro 7292
intro 7293
mp 7066 1489 1489
intro 7295
intro 7296
mp 7068 1489 7297
intro 7298
dne 7299
mp 7066 7294 7300
intro 7301
intro 7228
intro 7303
mp 7068 1489 7304
intro 7305
dne 7306
mp 7042 7302 7307
intro 7308
mp 7069 7309 1489
mp 7218 1489 7310
intro 7311
gen 7312
mp 7071 7201 7313
intro 7314
dne 7315
mp 7027 1489 7316
intro 7317
gen 7318
mp 6916 7010 7319
intro 7320
dne 7321
intro 7322
mp 6870 1489 1489
intro 7324
intro 7325
mp 6872 1489 7326
intro 7327
dne 7328
mp 6870 7323 7329
intro 7330
mp 6864 1489 1489
intro 7332
intro 7333
mp 6872 1489 7334
intro 7335
dne 7336
mp 6864 7331 7337
intro 7338
mp 6873 1489 1489
intro 7340
intro 7341
mp 6875 1489 7342
intro 7343
dne 7344
mp 6873 7339 7345
intro 7346
mp 414 1489 1489
intro 7348
intro 7349
mp 6875 1489 7350
intro 7351
dne 7352
mp 414 7347 7353
intro 7354
mp 6876 7355 1489
mp 6910 1489 7356
intro 7357
gen 7358
mp 6878 6894 7359
intro 7360
dne 7361
gen 7362
gen 7363
gen 7364
gen 7365
mp 831 6861 7366
intro 7367
= 169 127
imp 7369 89
all 7370
imp 7371 89
imp 814 7062
imp 7372 7373
all 7374
all 7375
imp 7376 89
all 7377
imp 7378 89
imp 449 7379
all 7380
= 25 17
imp 7382 89
all 7383
imp 7384 89
spec 7380 5 1489
spec 92 5 1489
mp 7385 7386 7387
intro 7388
= 169 676
imp 7390 89
all 7391
imp 7392 89
imp 7393 7373
all 7394
all 7395
imp 7396 89
all 7397
imp 7398 89
imp 553 7399
imp 7380 7400
all 7401
= 169 0
imp 7403 89
all 7404
imp 7405 89
imp 7406 766
all 7407
all 7408
imp 7409 89
all 7410
imp 7411 89
imp 1505 7412
ind 7380
= 627 7048
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7046 7419
imp 7420 89
= 0 388
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 377 7426
imp 7427 89
imp 7421 7428
imp 7406 7429
all 7430
all 7431
spec 7410 0 1489
= 169 17
imp 7434 89
all 7435
imp 7436 89
spec 181 5 1489
= 780 0
imp 7439 89
all 7440
imp 7441 89
= 780 5
imp 7443 89
all 7444
imp 7445 89
imp 97 7446
imp 7442 7447
= 677 17
imp 7449 89
all 7450
imp 7451 89
imp 108 6070
imp 7452 7453
all 7454
spec 125 6 1489
spec 7455 0 7456
spec 7448 5 7457
mp 7406 7458 1489
mp 1505 7459 1510
mp 7437 7438 7460
intro 7461
dne 7462
intro 7463
intro 7464
gen 7465
gen 7466
mp 7432 7433 7467
intro 7468
intro 7469
mp 7413 7414 7470
mp 449 1489 1489
= 169 678
imp 7473 89
all 7474
imp 7475 89
imp 847 650
imp 7476 7477
all 7478
all 7479
imp 7480 89
all 7481
imp 7482 89
imp 4253 89
all 7484
imp 814 89
all 7486
imp 7487 89
= 838 388
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 377 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
all 7498
spec 405 262 1489
spec 7499 127 7500
spec 7488 5 7501
= 169 1143
imp 7503 89
all 7504
imp 7505 89
imp 5642 7140
imp 7506 7507
all 7508
all 7509
imp 7510 89
all 7511
imp 7512 89
= 169 5877
imp 7514 89
all 7515
imp 7516 89
+ 5882 17
= 5 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7517 7523
imp 7524 89
imp 7255 7140
imp 798 7526
all 7527
all 7528
imp 7529 89
imp 7525 7530
imp 7531 89
imp 7532 89
all 7533
= 216 262
imp 7535 89
all 7536
imp 7537 89
= 59 627
imp 7539 89
all 7540
imp 7541 89
imp 6925 7542
imp 414 7543
all 7544
* 678 627
s 7546
= 169 7547
imp 7548 89
all 7549
imp 7550 89
* 1 7547
+ 7552 17
= 5 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 7551 7558
imp 7559 89
= 627 840
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 837 7565
imp 7566 89
= 112 840
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 837 7572
imp 7573 89
imp 7567 7574
imp 6898 7575
all 7576
all 7577
imp 7578 89
imp 7560 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 6925 7584
imp 7545 7585
imp 7538 7586
= 216 627
imp 7588 89
all 7589
imp 7590 89
= 59 634
imp 7592 89
all 7593
imp 7594 89
imp 449 7595
imp 414 7596
all 7597
= 5 5679
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
imp 5677 7603
imp 7604 89
= 634 5635
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 5633 7610
imp 7611 89
= 112 5635
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 5633 7617
imp 7618 89
imp 7612 7619
imp 626 7620
all 7621
all 7622
imp 7623 89
imp 7605 7624
imp 7625 89
imp 7626 89
all 7627
imp 7628 89
imp 7078 7629
imp 7598 7630
imp 7591 7631
all 7632
= 805 636
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 633 7638
imp 7639 89
imp 7640 650
imp 626 7641
all 7642
all 7643
imp 7644 89
imp 622 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 449 7650
imp 615 7651
imp 608 7652
all 7653
all 7654
spec 666 5 1489
spec 7655 112 7656
spec 7633 17 7657
spec 7587 1 7658
mp 490 7659 1489
= 8 634
imp 7661 89
all 7662
imp 7663 89
imp 7664 7542
imp 414 7665
spec 7666 1 1489
mp 414 7667 1489
= 128 627
imp 7669 89
all 7670
imp 7671 89
= 25 262
imp 7673 89
all 7674
imp 7675 89
imp 6921 108
imp 7676 7677
spec 125 1 1489
spec 124 112 7679
spec 7678 262 7680
mp 494 7681 1489
mp 7672 7682 1489
mp 7078 7668 7683
intro 7684
intro 7685
gen 7686
mp 501 7660 7687
= 6944 127
imp 7689 89
all 7690
imp 7691 89
= 25 805
imp 7693 89
all 7694
imp 7695 89
imp 6963 108
imp 7696 7697
spec 124 627 7679
spec 7698 112 7699
= 7 3796
imp 7701 89
all 7702
imp 7703 89
+ 3801 5
= 805 7705
imp 7706 89
all 7707
imp 7708 89
imp 7709 89
imp 7704 7710
imp 7711 89
= 8 805
imp 7713 89
all 7714
imp 7715 89
imp 7712 7716
= 8 838
imp 7718 89
all 7719
imp 7720 89
imp 847 7721
all 7722
= 8 1731
imp 7724 89
all 7725
imp 7726 89
imp 6723 7727
all 7728
all 7729
spec 671 627 1489
spec 7730 262 7731
spec 7723 17 7732
spec 7717 1 7733
mp 4253 7734 1489
mp 7664 7700 7735
mp 7692 7736 1489
mp 494 7688 7737
= 169 873
imp 7739 89
all 7740
imp 7741 89
imp 5867 7574
imp 7742 7743
all 7744
all 7745
imp 7746 89
all 7747
imp 7748 89
spec 7747 1 1489
= 5 262
imp 7751 89
= 780 634
imp 7753 89
all 7754
imp 7755 89
= 627 6788
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 6787 7761
imp 7762 89
= 127 6788
imp 7764 89
all 7765
imp 7766 89
imp 7767 89
imp 6787 7768
imp 7769 89
imp 7763 7770
imp 7756 7771
= 262 5635
imp 7773 89
all 7774
imp 7775 89
imp 7776 89
imp 5633 7777
imp 7778 89
imp 7612 7779
imp 7014 7780
all 7781
spec 7782 5 1489
spec 7772 1 7783
mp 798 7784 1489
= 7 5790
imp 7786 89
all 7787
imp 7788 89
+ 5795 5
= 2202 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7789 7795
imp 7796 89
imp 7797 7763
imp 7756 7798
imp 5925 7612
imp 7014 7800
all 7801
spec 7802 5 1489
spec 7799 1 7803
mp 798 7804 1489
mp 5642 7805 1489
mp 7255 7785 7806
intro 7807
= 25 627
imp 7809 89
all 7810
imp 7811 89
imp 2786 89
imp 7813 7446
imp 121 7814
spec 210 5 1489
spec 7815 262 7816
= 780 6
imp 7818 89
all 7819
imp 7820 89
imp 7821 121
spec 437 5 1489
spec 7822 262 7823
mp 7506 7824 1489
mp 7812 7817 7825
mp 7752 7826 1489
mp 798 7808 7827
mp 7140 1489 7828
intro 7829
* 6 805
s 7831
= 169 7832
imp 7833 89
all 7834
imp 7835 89
* 1 7832
+ 7837 17
= 127 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 7836 7843
imp 7844 89
subst 2095 5 262 1489 2127
* 1143 838
s 7847
= 7 7848
imp 7849 89
all 7850
imp 7851 89
* 1 7848
+ 7853 5
= 1731 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7852 7859
imp 7860 89
* 873 805
s 7862
= 7 7863
imp 7864 89
all 7865
imp 7866 89
* 1 7863
+ 7868 5
= 127 7869
imp 7870 89
all 7871
imp 7872 89
imp 7873 89
imp 7867 7874
imp 7875 89
= 677 7848
imp 7877 89
all 7878
imp 7879 89
+ 7853 127
= 1731 7881
imp 7882 89
all 7883
imp 7884 89
imp 7885 89
imp 7880 7886
imp 7887 89
* 873 1731
s 7889
= 1370 7890
imp 7891 89
all 7892
imp 7893 89
* 1 7890
+ 7895 262
= 2202 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7894 7901
imp 7902 89
= 7 7890
imp 7904 89
all 7905
imp 7906 89
+ 7895 5
= 2202 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 7907 7913
imp 7914 89
imp 7915 3143
imp 7903 7916
* 951 2202
s 7918
= 169 7919
imp 7920 89
all 7921
imp 7922 89
* 1 7919
+ 7924 17
= 2841 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7923 7930
imp 7931 89
= 7 7919
imp 7933 89
all 7934
imp 7935 89
+ 7924 5
= 2841 7937
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
imp 7936 7942
imp 7943 89
imp 7944 104
imp 7932 7945
all 7946
* 249 2841
s 7948
= 169 7949
imp 7950 89
all 7951
imp 7952 89
* 1 7949
+ 7954 17
= 2958 7955
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7953 7960
imp 7961 89
= 7 7949
imp 7963 89
all 7964
imp 7965 89
+ 7954 5
= 2958 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7966 7972
imp 7973 89
imp 7974 104
imp 7962 7975
all 7976
all 7977
= 3146 264
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 261 7983
imp 7984 89
= 3146 732
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
imp 731 7990
imp 7991 89
imp 7992 104
imp 7985 7993
all 7994
all 7995
all 7996
spec 745 838 1489
spec 7997 805 7998
spec 7978 262 7999
spec 7947 112 8000
spec 7917 1 8001
mp 7888 8002 1489
mp 7861 8003 1489
subst 7876 112 1 8004 1489
intro 8005
* 6 1731
s 8007
= 169 8008
imp 8009 89
all 8010
imp 8011 89
* 1 8008
+ 8013 17
= 2202 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8012 8019
imp 8020 89
= 1 627
refl 262
law 8023
subst 8022 262 5 7846 8024
subst 8021 5 262 8025 1489
mp 7861 8006 8026
subst 7845 262 5 7846 8027
mp 7140 1489 8028
intro 8029
mp 7752 7830 8030
intro 8031
dne 8032
intro 8033
intro 8034
gen 8035
gen 8036
mp 7510 7750 8037
intro 8038
intro 8039
mp 7529 1489 1489
intro 8041
intro 8042
mp 7531 1489 8043
intro 8044
dne 8045
mp 7529 8040 8046
intro 8047
mp 7525 1489 1489
intro 8049
intro 8050
mp 7531 1489 8051
intro 8052
dne 8053
mp 7525 8048 8054
intro 8055
mp 7532 8056 1489
mp 7749 1489 8057
intro 8058
gen 8059
mp 7534 7738 8060
intro 8061
dne 8062
mp 7513 1489 8063
intro 8064
gen 8065
mp 7485 7502 8066
intro 8067
dne 8068
mp 7483 1489 8069
intro 8070
gen 8071
mp 7378 7472 8072
intro 8073
dne 8074
intro 8075
= 25 168
imp 8077 89
all 8078
imp 8079 89
imp 186 108
imp 8080 8081
spec 124 193 7679
spec 8082 17 8083
spec 102 1 1489
mp 102 8084 8085
mp 553 8086 1489
mp 449 8076 8087
intro 8088
intro 8089
gen 8090
mp 7402 7471 8091
mp 7381 7389 8092
intro 8093
intro 8094
intro 8095
gen 8096
gen 8097
gen 8098
gen 8099
mp 779 7368 8100
intro 8101
+ 585 5
= 8103 262
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
imp 731 8108
imp 8109 89
+ 585 17
= 8111 262
imp 8112 89
all 8113
imp 8114 89
imp 8115 89
imp 261 8116
imp 8117 89
= 780 5877
imp 8119 89
all 8120
imp 8121 89
* 5877 1
+ 8123 112
= 8124 627
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8122 8129
imp 8130 89
+ 8123 5
= 8132 627
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 5881 8137
imp 8138 89
imp 8139 2786
imp 8131 8140
* 7547 1
+ 8142 17
= 8143 634
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 7551 8148
imp 8149 89
= 7 7547
imp 8151 89
all 8152
imp 8153 89
+ 8142 5
= 8155 634
imp 8156 89
all 8157
imp 8158 89
imp 8159 89
imp 8154 8160
imp 8161 89
imp 8162 104
imp 8150 8163
all 8164
= 702 805
imp 8166 89
all 8167
imp 8168 89
imp 8169 89
imp 701 8170
imp 8171 89
= 359 805
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 357 8177
imp 8178 89
imp 8179 104
imp 8172 8180
all 8181
all 8182
spec 721 127 1489
spec 8183 372 8184
spec 8165 5 8185
spec 8141 1 8186
imp 5890 8139
* 629 1
+ 8189 5
= 8190 634
imp 8191 89
all 8192
imp 8193 89
imp 8194 89
imp 633 8195
imp 8196 89
imp 643 8197
all 8198
= 805 388
imp 8200 89
all 8201
imp 8202 89
imp 8203 89
imp 377 8204
imp 8205 89
= 379 805
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 377 8211
imp 8212 89
imp 8206 8213
all 8214
all 8215
spec 726 127 1489
spec 8216 112 8217
spec 8199 17 8218
spec 8188 5 8219
mp 271 8220 1489
mp 8118 8187 8221
spec 8188 1 8219
mp 739 8223 1489
mp 8110 8222 8224
intro 8225
intro 8226
gen 8227
gen 8228
gen 8229
gen 8230
gen 8231
mp 746 8102 8232
intro 8233
mp 377 1489 1489
intro 8235
intro 8236
mp 394 1489 8237
intro 8238
dne 8239
mp 377 1489 8240
mp 392 1489 1489
intro 8242
intro 8243
mp 394 1489 8244
intro 8245
dne 8246
spec 8113 1 1489
* 257 5
+ 8249 17
= 8250 1
subst 3056 127 388 1489 3058
= 8250 42
= 585 263
spec 66 373 1489
spec 8254 1 8255
refl 379
law 8257
subst 8253 378 387 8256 8258
subst 8251 388 127 8252 8259
mp 380 8248 8260
intro 8261
mp 8115 1489 8262
intro 8263
gen 8264
mp 391 8247 8265
intro 8266
dne 8267
mp 383 8241 8268
intro 8269
intro 8270
gen 8271
gen 8272
gen 8273
gen 8274
mp 727 8234 8275
intro 8276
imp 688 89
all 8278
+ 683 17
= 684 8280
= 2074 1843
imp 8282 3051
+ 1 262
= 8284 13
= 262 5
imp 8285 8286
all 8287
spec 46 112 1489
spec 8288 17 8289
spec 8283 683 8290
+ 3491 127
= 8292 1
* 678 1
+ 8294 112
+ 3491 112
= 8295 8296
imp 449 2786
imp 121 8298
spec 214 5 1489
spec 8299 1 8300
= 780 678
imp 8302 89
all 8303
imp 8304 89
= 677 1143
imp 8306 89
all 8307
imp 8308 89
+ 921 112
= 8310 627
+ 8294 127
= 8312 627
imp 8313 204
imp 8311 8314
imp 8309 8315
= 1370 873
imp 8317 89
all 8318
imp 8319 89
+ 1144 127
= 8321 634
* 1143 1
+ 8323 262
= 8324 634
imp 8325 204
imp 8322 8326
imp 8320 8327
all 8328
= 1872 951
imp 8330 89
all 8331
imp 8332 89
+ 1968 262
= 8334 805
* 873 1
+ 8336 17
= 8337 805
imp 8338 204
imp 8335 8339
imp 8333 8340
all 8341
all 8342
= 677 1174
imp 8344 89
all 8345
imp 8346 89
+ 2372 112
= 8348 838
* 951 1
+ 8350 17
= 8351 838
imp 8352 204
imp 8349 8353
imp 8347 8354
all 8355
all 8356
all 8357
= 684 1731
= 687 1731
imp 8360 204
imp 8359 8361
imp 682 8362
all 8363
all 8364
all 8365
all 8366
spec 696 262 1489
spec 8367 127 8368
spec 8358 17 8369
spec 8343 112 8370
spec 8329 1 8371
spec 8316 5 8372
mp 8305 8373 1489
mp 688 8374 1489
mp 685 8375 1489
mp 108 8301 8376
= 1370 1143
imp 8378 89
all 8379
imp 8380 89
= 8292 627
= 8295 627
imp 8383 449
imp 8382 8384
imp 8381 8385
= 1872 873
imp 8387 89
all 8388
imp 8389 89
+ 1144 262
= 8391 634
+ 8323 127
= 8393 634
imp 8394 204
imp 8392 8395
imp 8390 8396
all 8397
= 1900 951
imp 8399 89
all 8400
imp 8401 89
+ 1968 627
= 8403 805
imp 8404 8339
imp 8402 8405
all 8406
all 8407
spec 8358 112 8369
spec 8408 17 8409
spec 8398 5 8410
spec 8386 1 8411
mp 682 8412 1489
mp 685 8413 1489
mp 688 8414 1489
mp 204 8377 8415
subst 2095 5 1 8416 2127
subst 1522 1 5 8417 1527
refl 8280
law 8419
subst 8297 5 1 8418 8420
= 1 8310
refl 687
law 8423
subst 8422 687 262 1489 8424
subst 3053 687 8280 8421 8425
subst 8293 262 8280 8426 1489
mp 8281 8291 8427
mp 2840 1489 8428
intro 8429
gen 8430
mp 8279 1489 8431
intro 8432
dne 8433
mp 37 1489 8434
intro 8435
gen 8436
mp 705 1489 8437
intro 8438
dne 8439
intro 8440
mp 713 1489 1489
intro 8442
intro 8443
mp 715 1489 8444
intro 8445
dne 8446
mp 713 8441 8447
intro 8448
mp 357 1489 1489
intro 8450
intro 8451
mp 715 1489 8452
intro 8453
dne 8454
mp 357 8449 8455
intro 8456
mp 716 8457 1489
intro 8458
mp 706 1489 1489
intro 8460
intro 8461
mp 708 1489 8462
intro 8463
dne 8464
mp 706 8459 8465
intro 8466
mp 701 1489 1489
intro 8468
intro 8469
mp 708 1489 8470
intro 8471
dne 8472
mp 701 8467 8473
intro 8474
mp 709 8475 1489
intro 8476
intro 8477
gen 8478
gen 8479
gen 8480
gen 8481
mp 722 8277 8482
intro 8483
s 8292
+ 8485 1
= 8486 8292
imp 8487 89
all 8488
imp 8489 89
spec 181 684 1489
+ 8310 1
= 8492 8292
imp 8493 89
all 8494
imp 8495 89
= 8486 8310
imp 8497 89
all 8498
imp 8499 89
+ 3763 262
s 8501
+ 8502 1
* 1143 17
+ 8504 127
= 8503 8505
imp 8506 89
all 8507
imp 8508 89
+ 8505 1
= 8510 5
imp 8511 89
all 8512
imp 8513 89
= 8503 5
imp 8515 89
all 8516
imp 8517 89
imp 8514 8518
imp 8509 8519
+ 4286 627
s 8521
+ 8522 1
= 8523 17
imp 8524 89
all 8525
imp 8526 89
= 8523 5
imp 8528 89
all 8529
imp 8530 89
imp 108 8531
imp 8527 8532
all 8533
s 684
spec 125 8535 1489
spec 8534 687 8536
spec 8520 684 8537
+ 3491 678
+ 8539 1
= 8540 8310
imp 8541 89
all 8542
imp 8543 89
= 8486 8539
imp 8545 89
all 8546
imp 8547 89
+ 3763 1143
= 8503 8549
imp 8550 89
all 8551
imp 8552 89
+ 8549 1
= 8554 5
imp 8555 89
all 8556
imp 8557 89
imp 8558 8518
imp 8553 8559
+ 683 676
spec 8534 8561 8536
spec 8560 687 8562
+ 3491 676
+ 8564 1
= 8565 8539
imp 8566 89
all 8567
imp 8568 89
= 8486 8564
imp 8570 89
all 8571
imp 8572 89
+ 3763 678
= 8503 8574
imp 8575 89
all 8576
imp 8577 89
+ 8574 1
= 8579 5
imp 8580 89
all 8581
imp 8582 89
imp 8583 8518
imp 8578 8584
+ 683 249
spec 8534 8586 8536
spec 8585 8561 8587
= 8535 8586
= 8485 1
imp 8590 8518
spec 110 8535 1489
spec 8591 8586 8592
= 1 8564
addS 683 112
law 8595
refl 8586
law 8597
subst 8594 8586 8535 8596 8598
mp 8589 8593 8599
mp 8573 8588 8600
+ 3491 1
= 8602 3491
imp 8603 89
all 8604
imp 8605 89
+ 3763 1
= 8607 3763
imp 8608 89
all 8609
imp 8610 89
+ 3763 5
= 8579 8612
imp 8613 89
all 8614
imp 8615 89
imp 6080 8616
imp 8611 8617
+ 4286 1
= 8619 4286
imp 8620 89
all 8621
imp 8622 89
+ 4286 17
+ 8624 1
+ 4286 5
= 8625 8626
imp 8627 89
all 8628
imp 8629 89
imp 108 8630
imp 8623 8631
all 8632
+ 4336 1
= 8634 112
imp 8635 89
all 8636
imp 8637 89
+ 4336 17
+ 8639 1
= 8640 135
imp 8641 89
all 8642
imp 8643 89
imp 108 8644
imp 8638 8645
all 8646
all 8647
spec 144 683 1489
spec 8648 683 8649
spec 8633 249 8650
spec 8618 676 8651
spec 92 683 1489
mp 8606 8652 8653
mp 682 8654 1489
mp 8569 8601 8655
mp 8548 8563 8656
+ 921 1
= 8658 8310
imp 8659 89
all 8660
imp 8661 89
= 8540 921
imp 8663 89
all 8664
imp 8665 89
= 8554 8504
imp 8667 89
all 8668
imp 8669 89
+ 8504 1
= 8671 5
imp 8672 89
all 8673
imp 8674 89
imp 8675 8558
imp 8670 8676
+ 4286 873
+ 8678 1
= 8679 17
imp 8680 89
all 8681
imp 8682 89
= 8679 5
imp 8684 89
all 8685
imp 8686 89
imp 108 8687
imp 8683 8688
all 8689
spec 125 8561 1489
spec 8690 686 8691
spec 8677 687 8692
* 678 168
+ 8694 1
= 8695 921
imp 8696 89
all 8697
imp 8698 89
= 8540 8694
imp 8700 89
all 8701
imp 8702 89
* 1143 249
= 8554 8704
imp 8705 89
all 8706
imp 8707 89
+ 8704 1
= 8709 5
imp 8710 89
all 8711
imp 8712 89
imp 8713 8558
imp 8708 8714
* 676 6
spec 8690 8716 8691
spec 8715 686 8717
= 8561 8716
= 8539 1
imp 8720 8558
spec 110 8561 1489
spec 8721 8716 8722
= 1 8694
mulS 676 5
law 8725
refl 8716
law 8727
subst 8724 8716 8561 8726 8728
mp 8719 8723 8729
mp 8703 8718 8730
= 1370 678
imp 8732 89
all 8733
imp 8734 89
= 1872 1143
imp 8736 89
all 8737
imp 8738 89
= 8709 1144
imp 8740 89
all 8741
imp 8742 89
imp 7446 8743
imp 8739 8744
= 1900 873
imp 8746 89
all 8747
imp 8748 89
* 873 17
+ 8750 1
= 8751 1968
imp 8752 89
all 8753
imp 8754 89
imp 108 8755
imp 8749 8756
all 8757
+ 951 1
= 8759 112
imp 8760 89
all 8761
imp 8762 89
* 951 17
+ 8764 1
= 8765 148
imp 8766 89
all 8767
imp 8768 89
imp 108 8769
imp 8763 8770
all 8771
all 8772
spec 157 676 1489
spec 8773 676 8774
spec 8758 6 8775
spec 8745 1 8776
spec 92 676 1489
mp 8735 8777 8778
mp 186 8779 1489
mp 8699 8731 8780
mp 8666 8693 8781
= 687 687
spec 8660 17 1489
mp 8783 8784 8424
intro 8785
mp 8662 8782 8786
mp 8544 8657 8787
mp 8500 8538 8788
= 687 684
= 8310 1
imp 8791 8514
spec 110 687 1489
spec 8792 684 8793
= 1 8292
refl 684
law 8796
subst 8795 684 262 1489 8797
subst 8791 262 684 8798 1489
mp 8790 8794 8799
mp 8496 8789 8800
mp 8490 8491 8801
intro 8802
imp 204 89
spec 674 1 1489
spec 673 5 8805
mp 8804 8806 1489
mp 186 8803 8807
intro 8808
dne 8809
intro 8810
intro 8811
intro 8812
gen 8813
gen 8814
gen 8815
gen 8816
gen 8817
gen 8818
mp 697 8484 8819
intro 8820
imp 1522 89
spec 210 1 1489
spec 209 5 8823
imp 457 449
spec 206 5 1489
spec 8825 1 8826
mp 200 8827 1489
mp 204 8824 8828
imp 2786 121
spec 110 5 1489
spec 8830 1 8831
subst 1522 1 5 1489 1527
mp 104 8832 8833
mp 108 1489 8834
intro 8835
mp 8822 8829 8836
intro 8837
gen 8838
gen 8839
mp 675 8821 8840
intro 8841
+ 5 387
= 8843 127
spec 7674 387 1489
* 5 257
+ 17 8846
= 8847 1
= 25 42
spec 15 5 1489
spec 8849 387 8850
subst 8848 388 127 8252 8851
mp 8844 8845 8852
intro 8853
mp 7676 1489 8854
intro 8855
gen 8856
mp 391 8247 8857
intro 8858
dne 8859
intro 8860
gen 8861
gen 8862
gen 8863
gen 8864
mp 672 8842 8865
intro 8866
= 7 127
imp 8868 89
all 8869
imp 8870 89
* 6400 1
* 5877 17
s 8873
= 8872 8874
imp 8875 89
all 8876
imp 8877 89
imp 8871 8878
all 8879
imp 8880 89
all 8881
imp 204 498
imp 414 8883
all 8884
* 6 627
s 8886
* 8887 1
* 3713 17
s 8889
= 8888 8890
imp 8891 89
all 8892
imp 8893 89
imp 553 8894
all 8895
imp 8896 89
all 8897
imp 8898 89
imp 8885 8899
imp 490 8900
spec 570 17 1489
spec 8901 5 8902
mp 608 8903 1489
mp 615 8904 1489
+ 5882 112
= 5 8906
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 8122 8911
imp 8912 89
imp 814 7140
imp 798 8914
all 8915
all 8916
imp 8917 89
imp 8913 8918
imp 8919 89
imp 8920 89
all 8921
imp 8922 89
s 8249
* 256 262
+ 8925 17
* 8924 8926
+ 262 8927
= 8928 264
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
imp 261 8933
imp 8934 89
* 7547 112
s 8936
* 7546 634
+ 8938 127
* 8937 8939
+ 634 8940
= 8941 636
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
imp 633 8946
imp 8947 89
imp 643 8948
imp 626 8949
all 8950
all 8951
imp 8952 89
imp 8935 8953
imp 8954 89
s 378
* 372 127
+ 8957 5
* 8956 8958
+ 127 8959
spec 8921 8960 1489
= 25 256
imp 8962 89
all 8963
imp 8964 89
imp 121 7821
spec 175 5 1489
spec 8966 372 8967
= 128 256
imp 8969 89
all 8970
imp 8971 89
= 25 127
imp 8973 89
all 8974
imp 8975 89
= 113 262
imp 8977 89
all 8978
imp 8979 89
imp 6921 121
imp 8980 8981
= 128 17
imp 8983 89
all 8984
imp 8985 89
imp 108 750
imp 8986 8987
all 8988
spec 125 5 1489
spec 8989 112 8990
spec 8982 372 8991
mp 8976 8992 1489
+ 5461 1
= 8994 256
imp 8995 89
all 8996
imp 8997 89
= 128 5461
imp 8999 89
all 9000
imp 9001 89
= 6917 5484
imp 9003 89
all 9004
imp 9005 89
+ 5484 1
= 9007 5
imp 9008 89
all 9009
imp 9010 89
imp 9011 6921
imp 9006 9012
= 6929 17
imp 9014 89
all 9015
imp 9016 89
imp 108 6933
imp 9017 9018
all 9019
spec 125 112 1489
spec 9020 3682 9021
spec 9013 372 9022
= 112 3682
imp 3143 6921
spec 110 112 1489
spec 9025 3682 9026
= 1 5461
spec 56 112 1489
refl 3682
law 9030
subst 9028 3682 112 9029 9031
mp 9024 9027 9032
mp 9002 9023 9033
= 128 127
imp 9035 89
all 9036
imp 9037 89
= 216 249
imp 9039 89
all 9040
imp 9041 89
= 216 676
imp 9043 89
all 9044
imp 9045 89
= 9007 683
imp 9047 89
all 9048
imp 9049 89
imp 6921 9050
imp 9046 9051
= 216 678
imp 9053 89
all 9054
imp 9055 89
+ 4480 1
= 9057 921
imp 9058 89
all 9059
imp 9060 89
imp 108 9061
imp 9056 9062
all 9063
= 9057 148
imp 9065 89
all 9066
imp 9067 89
imp 108 9068
imp 608 9069
all 9070
all 9071
spec 157 51 1489
spec 9072 168 9073
spec 9064 112 9074
spec 9052 112 9075
spec 329 17 1489
mp 9042 9076 9077
spec 92 112 1489
mp 9038 9078 9079
mp 8998 9034 9080
mp 8972 8993 9081
mp 8965 8968 9082
mp 261 1489 9083
* 1 8958
+ 9085 127
* 9086 373
+ 9087 5
= 8960 9088
spec 8930 9086 1489
s 585
* 9091 8926
+ 262 9092
* 1 8926
+ 9094 262
* 9095 257
+ 9096 17
= 9093 9097
s 8123
* 5876 627
+ 9100 5
* 9099 9101
+ 627 9102
* 1 9101
+ 9104 627
* 9105 5877
+ 9106 5
= 9103 9107
all 9108
s 8142
* 7546 17
+ 9111 5
* 9110 9112
+ 17 9113
* 1 9112
+ 9115 17
* 9116 7547
+ 9117 5
= 9114 9118
all 9119
all 9120
spec 583 372 1489
spec 9121 127 9122
spec 9109 5 9123
spec 9098 1 9124
mp 9089 9090 9125
intro 9126
mp 8932 9084 9127
intro 9128
mp 8935 1489 9129
= 8189 8940
imp 9131 89
all 9132
imp 9133 89
* 5673 1
= 9135 5
imp 9136 89
all 9137
imp 9138 89
+ 805 5
= 9140 5679
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 5677 9145
imp 9146 89
imp 9139 9147
imp 5686 9148
+ 9100 112
* 8874 9150
= 169 5692
imp 9152 89
all 9153
imp 9154 89
+ 5697 17
= 838 9156
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 9155 9161
imp 9162 89
* 5692 1
= 9164 5
imp 9165 89
all 9166
imp 9167 89
+ 838 5
= 9169 9156
imp 9170 89
all 9171
imp 9172 89
imp 9173 89
imp 9155 9174
imp 9175 89
imp 9168 9176
imp 9163 9177
all 9178
* 3905 1
= 9180 5
imp 9181 89
all 9182
imp 9183 89
+ 1731 5
= 9185 3911
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 3909 9190
imp 9191 89
imp 9184 9192
imp 3918 9193
all 9194
all 9195
= 2202 264
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 261 9201
imp 9202 89
+ 2202 5
= 9204 264
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
imp 261 9209
imp 9210 89
imp 589 9211
imp 9203 9212
all 9213
all 9214
all 9215
spec 603 627 1489
spec 9216 262 9217
spec 9196 5 9218
spec 9179 1 9219
spec 9149 9151 9220
mp 643 9221 1489
= 8189 8937
imp 9223 89
all 9224
imp 9225 89
* 1143 634
s 9227
* 9228 127
s 9229
= 9135 9230
imp 9231 89
all 9232
imp 9233 89
* 9230 5
= 9135 9235
imp 9236 89
all 9237
imp 9238 89
imp 9234 9239
= 9164 17
imp 9241 89
all 9242
imp 9243 89
= 9164 69
imp 9245 89
all 9246
imp 9247 89
imp 9244 9248
all 9249
spec 434 6400 1489
spec 9250 8874 9251
spec 9240 9150 9252
= 7 627
imp 9254 89
all 9255
imp 9256 89
* 6 634
s 9258
* 9259 1
= 9260 9230
imp 9261 89
all 9262
imp 9263 89
imp 9257 9264
spec 9265 5 1489
mp 626 9266 1489
mp 9226 9253 9267
mp 9134 9222 9268
intro 9269
intro 9270
gen 9271
gen 9272
mp 8952 9130 9273
intro 9274
mp 8955 8961 9275
intro 9276
mp 8923 1489 9277
intro 9278
gen 9279
mp 8882 8905 9280
intro 9281
dne 9282
intro 9283
intro 9284
intro 9285
gen 9286
gen 9287
gen 9288
gen 9289
mp 667 8867 9290
intro 9291
mp 261 1489 1489
intro 9293
intro 9294
mp 270 1489 9295
intro 9296
dne 9297
mp 261 1489 9298
mp 268 1489 1489
intro 9300
intro 9301
mp 270 1489 9302
intro 9303
dne 9304
+ 627 17
= 9306 8906
imp 9307 89
all 9308
imp 9309 89
= 8123 17
imp 9311 89
all 9312
+ 634 112
+ 7552 127
= 9314 9315
imp 9316 89
all 9317
imp 9318 89
* 8 5877
+ 9320 112
= 9306 9321
spec 9317 8 1489
* 18 7547
+ 9324 127
= 1843 9325
* 5 5877
+ 9327 112
= 1 634
refl 627
law 9330
subst 9329 627 9328 1489 9331
* 17 7547
+ 9333 127
+ 9334 1
= 9335 9325
* 7547 5
= 1 9337
refl 8123
law 9339
subst 9338 8123 17 1489 9340
subst 1844 17 8123 9341 2072
+ 9334 9337
= 9343 1
* 127 262
* 1 9345
* 1 262
* 5 9345
* 5 262
+ 9349 112
+ 9348 9350
+ 5 9351
+ 9347 9352
+ 9346 9353
+ 1 9354
= 1 9325
= 9325 1
+ 9348 9349
+ 5 9358
+ 9347 9359
+ 9346 9360
+ 1 9361
+ 9362 112
* 262 627
* 5 9364
* 5 627
* 17 9364
* 17 627
+ 9367 9368
+ 17 9369
+ 9366 9370
+ 9365 9371
+ 5 9372
+ 9373 127
= 9374 1
+ 9361 112
+ 1 9376
+ 9372 127
+ 5 9378
= 9379 8
= 9378 1
+ 9360 112
+ 9346 9382
+ 9371 127
+ 9365 9384
+ 9365 1
= 9385 9386
= 9384 1
+ 9359 112
+ 9347 9389
+ 9370 127
+ 9366 9391
+ 9366 1
= 9392 9393
= 9391 1
+ 9358 112
+ 5 9396
+ 9369 127
+ 17 9398
= 9399 25
+ 9369 1
+ 9368 1
+ 9367 9402
= 9401 9403
* 627 634
* 112 9405
+ 9406 5
+ 9407 1
+ 9406 8
= 9408 9409
all 9410
spec 23 9348 1489
spec 9411 9349 9412
spec 9404 112 9413
refl 9397
law 9415
subst 9400 9396 9351 9414 9416
+ 9370 1
+ 17 9401
= 9418 9419
+ 112 8
= 159 9421
all 9422
spec 23 5 1489
spec 9423 9358 9424
spec 9420 112 9425
subst 9395 9397 9352 9417 9426
refl 9390
law 9428
subst 9394 9389 9352 9427 9429
+ 9371 1
+ 9366 9418
= 9431 9432
* 17 634
+ 9434 5
+ 9435 1
+ 9434 8
= 9436 9437
all 9438
spec 23 9347 1489
spec 9439 9359 9440
spec 9433 112 9441
subst 9388 9390 9353 9430 9442
refl 9383
law 9444
subst 9387 9382 9353 9443 9445
+ 9372 1
+ 9365 9431
= 9447 9448
* 17 9405
+ 9450 5
+ 9451 1
+ 9450 8
= 9452 9453
all 9454
spec 23 9346 1489
spec 9455 9360 9456
spec 9449 112 9457
subst 9381 9383 9354 9446 9458
refl 9377
law 9460
subst 9380 9376 9354 9459 9461
+ 9373 1
+ 5 9447
= 9463 9464
spec 23 1 1489
spec 22 9361 9466
spec 9465 112 9467
subst 9375 9377 9355 9462 9468
= 9325 2074
= 9324 1
+ 9345 262
+ 51 9472
* 13 9473
+ 9364 627
+ 51 9475
* 6184 9476
= 9477 1
+ 9346 9347
+ 1 9479
+ 9480 9359
+ 9365 9366
+ 5 9482
+ 9483 9370
= 9484 1
+ 9479 9359
+ 1 9486
+ 9482 9370
+ 5 9488
= 9489 8
+ 9482 1
+ 9365 9393
= 9491 9492
spec 9455 9347 9456
spec 9493 9359 9494
refl 9487
law 9496
subst 9490 9486 9361 9495 9497
+ 9483 1
+ 5 9491
= 9499 9500
spec 22 9479 9466
spec 9501 9359 9502
subst 9485 9487 9362 9498 9503
* 1 9473
* 5 9473
+ 9505 9506
* 5 9476
* 17 9476
+ 9508 9509
= 9510 1
+ 9480 9506
+ 9483 9509
= 9513 9499
= 9509 1
* 5 51
* 5 9472
+ 9516 9517
* 17 51
* 17 9475
+ 9519 9520
= 9521 1
+ 5 9517
+ 17 9520
= 9524 25
+ 9364 1
* 17 9526
+ 9367 70
= 9527 9528
* 112 8
+ 148 423
= 9530 9531
all 9532
spec 74 5 1489
spec 9533 9345 9534
spec 9529 262 9535
refl 9523
law 9537
subst 9525 9517 9358 9536 9538
+ 1 9520
= 9521 9540
spec 53 5 1489
refl 9518
law 9543
subst 9541 9516 5 9542 9544
subst 9522 9523 9359 9539 9545
* 17 216
+ 9519 70
= 9547 9548
spec 9533 51 9534
spec 9549 9472 9550
subst 9515 9518 9359 9546 9551
refl 9512
law 9553
subst 9514 9506 9359 9552 9554
+ 1 9509
= 9510 9556
= 9508 1
* 1 9472
+ 52 9559
* 5 9475
+ 9516 9561
= 9562 1
+ 1 9559
+ 5 9561
= 9565 8
* 5 9526
+ 9365 59
= 9567 9568
spec 74 1 1489
spec 73 9345 9570
spec 9569 262 9571
refl 9564
law 9573
subst 9566 9559 9479 9572 9574
+ 1 9561
= 9562 9576
spec 53 1 1489
refl 9560
law 9579
subst 9577 52 1 9578 9580
subst 9563 9564 9480 9575 9581
* 5 216
+ 9516 59
= 9583 9584
spec 73 51 9570
spec 9585 9472 9586
subst 9558 9560 9480 9582 9587
refl 9507
law 9589
subst 9557 9505 9480 9588 9590
subst 9511 9512 9481 9555 9591
* 6184 1
+ 59 70
= 9593 9594
spec 80 1 1489
spec 79 5 9596
spec 9595 9473 9597
subst 9478 9507 9481 9592 9598
subst 9478 9481 9362 9504 9599
* 13 5877
* 6184 7547
= 9602 9593
= 7547 1
+ 9472 51
+ 9475 51
= 9606 1
+ 51 262
+ 9345 9608
+ 9364 216
+ 51 9526
= 9610 9611
+ 9405 8
+ 9405 1
+ 5 9614
= 9613 9615
all 9616
spec 34 9345 1489
spec 9617 51 9618
spec 9612 262 9619
+ 262 51
+ 9345 9621
+ 627 51
+ 9364 9623
= 9624 9526
+ 1 627
= 6929 9626
spec 15 262 1489
spec 9627 51 9628
refl 9622
law 9630
subst 9625 9621 9608 9629 9631
+ 9475 1
+ 9364 6929
= 9633 9634
+ 9405 5
+ 9636 1
= 9637 9613
all 9638
spec 23 9345 1489
spec 9639 262 9640
spec 9635 51 9641
subst 9607 9622 9609 9632 9642
subst 9607 9609 9473 9620 9643
s 9472
= 1 9606
+ 9472 0
s 9647
+ 9475 0
s 9649
= 9650 193
add0 9472
law 9652
refl 9648
law 9654
subst 9651 9647 9472 9653 9655
addS 9472 0
law 9657
subst 9607 9648 9645 9656 9658
refl 9605
law 9660
subst 9646 9605 9645 9659 9661
= 7547 193
= 7546 1
+ 51 127
* 9665 262
* 9608 627
= 9667 1
+ 262 9345
spec 9627 9345 9628
+ 5484 9345
* 51 627
+ 9672 9364
+ 1 9364
= 9673 9674
spec 56 262 1489
refl 9671
law 9677
subst 9675 5484 262 9676 9678
* 9608 1
* 262 1
+ 55 9681
= 9680 9682
+ 51 5
* 9684 1
+ 55 59
= 9685 9686
all 9687
spec 80 51 1489
spec 9688 127 9689
spec 9683 262 9690
subst 9668 9671 9669 9679 9691
subst 9668 9669 9472 9670 9692
* 1 627
= 7546 9694
= 678 1
+ 127 51
= 6917 8284
spec 15 127 1489
spec 9698 51 9699
= 1 9621
= 9621 1
+ 127 0
s 9703
+ 262 0
s 9705
= 9706 193
add0 127
law 9708
refl 9704
law 9710
subst 9707 9703 127 9709 9711
addS 127 0
law 9713
subst 9702 9704 676 9712 9714
refl 9697
law 9716
subst 9701 9697 676 9715 9717
subst 9696 9697 9665 9700 9718
refl 5876
law 9720
subst 9695 676 9665 9719 9721
subst 9664 9666 9472 9693 9722
refl 5877
law 9724
subst 9663 5876 9472 9723 9725
subst 9604 9645 9605 9662 9726
subst 9604 9605 9473 9644 9727
refl 9601
law 9729
subst 9603 5877 9473 9728 9730
= 9324 7552
spec 8849 1 8850
refl 9320
law 9734
subst 9732 8 13 9733 9735
subst 9471 9601 9474 9731 9736
subst 9471 9474 9362 9600 9737
refl 9321
law 9739
subst 9470 9320 9362 9738 9740
subst 9357 9363 9355 9469 9741
subst 9356 9321 9355 9742 9740
+ 9352 9480
+ 9368 127
+ 9367 9745
+ 17 9746
+ 9747 9483
= 9748 1
+ 9347 9351
+ 9346 9750
+ 1 9751
+ 5 9752
+ 9366 9746
+ 9365 9754
+ 5 9755
+ 17 9756
= 9757 1
+ 5 9751
+ 1 9759
+ 17 9755
+ 5 9761
= 9762 8
= 9761 1
+ 5 9750
+ 9346 9765
+ 17 9754
+ 9365 9767
= 9768 9386
+ 17 9393
+ 9366 25
= 9770 9771
+ 5 113
= 9421 9773
all 9774
spec 34 5 1489
spec 9775 9347 9776
spec 9772 9351 9777
refl 9766
law 9779
subst 9769 9765 9353 9778 9780
+ 17 9386
+ 9365 25
= 9782 9783
spec 9775 9346 9776
spec 9784 9750 9785
subst 9764 9766 9354 9781 9786
refl 9760
law 9788
subst 9763 9759 9354 9787 9789
spec 9775 1 9776
spec 32 9751 9791
subst 9758 9760 9355 9790 9792
+ 9351 9480
+ 5 9794
+ 9746 9483
+ 17 9796
= 9797 25
= 9796 1
+ 9347 9350
+ 9346 9800
+ 1 9801
+ 9348 9802
+ 9366 9745
+ 9365 9804
+ 5 9805
+ 9367 9806
= 9807 1
+ 9348 9801
+ 1 9809
+ 9367 9805
+ 5 9811
= 9812 8
= 9811 1
+ 9348 9800
+ 9346 9815
+ 9367 9804
+ 9365 9817
= 9818 9386
+ 9367 9393
+ 9367 1
+ 9366 9821
= 9820 9822
+ 9406 1
+ 5 9824
= 9409 9825
all 9826
spec 34 9348 1489
spec 9827 9347 9828
spec 9823 9350 9829
refl 9816
law 9831
subst 9819 9815 9750 9830 9832
+ 9367 9386
+ 9365 9821
= 9834 9835
spec 9827 9346 9828
spec 9836 9800 9837
subst 9814 9816 9751 9833 9838
refl 9810
law 9840
subst 9813 9809 9751 9839 9841
+ 9367 8
+ 5 9821
= 9843 9844
spec 9827 1 9828
spec 9845 9801 9846
subst 9808 9810 9752 9842 9847
+ 9350 9480
+ 9348 9849
+ 9745 9483
+ 9367 9851
= 9852 9821
= 9851 1
+ 9347 112
+ 9346 9855
+ 1 9856
+ 9349 9857
+ 9366 127
+ 9365 9859
+ 5 9860
+ 9368 9861
= 9862 1
+ 9349 9856
+ 1 9864
+ 9368 9860
+ 5 9866
= 9867 8
= 9866 1
+ 9349 9855
+ 9346 9870
+ 9368 9859
+ 9365 9872
= 9873 9386
+ 9368 9393
+ 9366 9402
= 9875 9876
* 112 634
+ 9878 8
+ 9878 1
+ 5 9880
= 9879 9881
all 9882
spec 34 9349 1489
spec 9883 9347 9884
spec 9877 112 9885
refl 9871
law 9887
subst 9874 9870 9800 9886 9888
+ 9368 9386
+ 9365 9402
= 9890 9891
spec 9883 9346 9884
spec 9892 9855 9893
subst 9869 9871 9801 9889 9894
refl 9865
law 9896
subst 9868 9864 9801 9895 9897
+ 9368 8
+ 5 9402
= 9899 9900
spec 9883 1 9884
spec 9901 9856 9902
subst 9863 9865 9802 9898 9903
+ 112 9480
+ 9349 9905
+ 127 9483
+ 9368 9907
= 9908 9402
= 9907 1
+ 112 9479
+ 1 9911
+ 127 9482
+ 5 9913
= 9914 8
= 9913 1
+ 112 9347
+ 9346 9917
+ 127 9366
+ 9365 9919
= 9920 9386
spec 2075 9347 2076
refl 9918
law 9923
subst 9921 9917 9855 9922 9924
+ 127 9386
+ 9365 128
= 9926 9927
+ 262 8
+ 5 6917
= 9929 9930
all 9931
spec 34 112 1489
spec 9932 9346 9933
spec 9928 9347 9934
subst 9916 9918 9856 9925 9935
refl 9912
law 9937
subst 9915 9911 9856 9936 9938
+ 127 8
+ 5 128
= 9940 9941
spec 9932 1 9933
spec 9942 9479 9943
subst 9910 9912 9857 9939 9944
refl 9906
law 9946
subst 9909 9905 9857 9945 9947
+ 9745 1
+ 9368 128
= 9949 9950
+ 9878 5
+ 9952 1
= 9953 9879
all 9954
spec 23 9349 1489
spec 9955 112 9956
spec 9951 9480 9957
subst 9854 9906 9858 9948 9958
subst 9854 9858 9802 9904 9959
refl 9850
law 9961
subst 9853 9849 9802 9960 9962
+ 9746 1
+ 9367 9949
= 9964 9965
spec 9411 9350 9412
spec 9966 9480 9967
subst 9799 9850 9803 9963 9968
subst 9799 9803 9752 9848 9969
refl 9795
law 9971
subst 9798 9794 9752 9970 9972
+ 9747 1
+ 17 9964
= 9974 9975
spec 9423 9351 9424
spec 9976 9480 9977
subst 9749 9795 9753 9973 9978
subst 9749 9753 9355 9793 9979
+ 9352 8123
+ 9747 9337
= 9982 9974
= 9337 1
* 9473 1
* 9476 5
= 9986 1
* 9472 1
+ 55 9988
* 9475 5
+ 217 9990
= 9991 1
+ 1 9988
+ 5 9990
= 9994 8
= 9990 1
* 9345 1
+ 9997 9681
* 9364 5
* 627 5
+ 9999 10000
= 10001 1
+ 9346 9681
+ 9365 10000
= 10004 9386
* 627 1
= 10006 9694
spec 66 262 1489
spec 10007 1 10008
refl 10003
law 10010
subst 10005 9681 9347 10009 10011
+ 1 10000
= 10001 10013
= 9999 1
* 127 9347
* 262 9366
= 10017 1
* 1 127
* 10019 262
* 9349 1
* 5 9681
= 10021 10022
spec 86 1 1489
spec 85 127 10024
spec 10023 262 10025
* 127 1
* 10027 262
* 262 5
* 10029 627
= 10030 9694
= 9681 9347
spec 66 127 1489
spec 10032 1 10033
refl 10028
law 10035
subst 10031 10027 10019 10034 10036
= 1 10030
* 10029 1
* 262 59
= 10039 10040
* 10000 1
* 627 59
= 10042 10043
all 10044
spec 86 127 1489
spec 10045 1 10046
spec 10041 262 10047
subst 10038 10028 10016 10048 10036
subst 10018 10028 10020 10037 10049
subst 10018 10020 9346 10026 10050
* 127 9681
* 262 10000
= 10053 9681
refl 10052
law 10055
subst 10054 9681 9347 10009 10056
* 9364 1
* 262 10006
= 10058 10059
spec 10045 262 10046
spec 10060 1 10061
subst 10015 10052 10016 10057 10062
subst 10015 10016 9346 10051 10063
refl 9998
law 10065
subst 10014 9997 9346 10064 10066
subst 10002 10003 9479 10012 10067
* 9475 1
+ 10058 10006
= 10069 10070
* 9636 1
* 9405 1
+ 10073 59
= 10072 10074
all 10075
spec 80 9345 1489
spec 10076 262 10077
spec 10071 1 10078
subst 9996 9998 9479 10068 10079
refl 9993
law 10081
subst 9995 9988 9479 10080 10082
+ 1 9990
= 9991 10084
spec 56 1 1489
refl 9989
law 10087
subst 10085 55 1 10086 10088
subst 9992 9993 9480 10083 10089
* 9476 1
+ 55 10069
= 10091 10092
spec 9688 9472 9689
spec 10093 1 10094
subst 9987 9989 9480 10090 10095
= 9337 64
subst 10097 5877 9473 9728 9340
subst 9984 9985 9480 10096 10098
refl 9981
law 10100
subst 9983 8123 9480 10099 10101
+ 1 9337
= 9343 10103
= 9334 1
= 9334 2074
= 9333 1
= 9333 70
refl 9327
law 10109
subst 10108 5877 9473 9728 10110
subst 10107 9506 9359 9552 10111
refl 9328
law 10113
subst 10106 9327 9359 10112 10114
subst 10105 9389 9352 9427 10115
+ 9328 8123
refl 10117
law 10118
subst 10104 9328 9352 10116 10119
subst 9344 9981 9744 10102 10120
subst 9344 9744 9355 9980 10121
subst 9344 9355 9321 9743 10122
subst 9336 8123 17 9342 10123
subst 9326 9328 627 9332 10124
mp 9322 9323 10125
intro 10126
mp 9319 1489 10127
intro 10128
gen 10129
mp 9313 1489 10130
intro 10131
dne 10132
mp 9310 1489 10133
intro 10134
gen 10135
mp 267 9305 10136
intro 10137
dne 10138
mp 594 9299 10139
intro 10140
intro 10141
intro 10142
gen 10143
gen 10144
gen 10145
gen 10146
gen 10147
mp 604 9292 10148
intro 10149
* 127 112
+ 10151 17
* 781 10152
+ 112 10153
= 10154 1
* 5 112
* 1 10156
* 17 112
* 1 10158
* 112 112
* 17 10160
* 1 10161
+ 17 10158
+ 5 10163
+ 10162 10164
+ 10159 10165
+ 10157 10166
+ 64 10167
* 5 10152
+ 10169 112
* 10170 676
+ 10171 17
= 1 10172
= 10172 1
+ 10162 10163
+ 10159 10175
+ 10157 10176
+ 64 10177
+ 10178 5
* 5 17
* 17 127
* 5 10181
* 112 127
* 5 10183
* 127 127
* 112 10185
* 5 10186
+ 112 10183
+ 10187 10188
+ 10184 10189
+ 10182 10190
+ 10180 10191
+ 10192 17
= 10193 1
+ 10177 5
+ 64 10195
+ 10191 17
+ 10180 10197
+ 10180 1
= 10198 10199
= 10197 1
+ 10176 5
+ 10157 10202
+ 10190 17
+ 10182 10204
+ 10182 1
= 10205 10206
= 10204 1
+ 10175 5
+ 10159 10209
+ 10189 17
+ 10184 10211
+ 10184 1
= 10212 10213
= 10211 1
+ 10163 5
+ 10162 10216
+ 10188 17
+ 10187 10218
+ 10187 1
= 10219 10220
= 10218 1
+ 5 10158
+ 17 10223
+ 112 25
+ 17 113
= 10225 10226
all 9942
spec 34 17 1489
spec 10228 5 10229
spec 10227 10158 10230
+ 10158 5
+ 17 10232
+ 10183 17
+ 112 10234
= 10235 113
+ 10183 1
+ 1 10183
= 10237 10238
spec 15 10158 1489
spec 10239 5 10240
refl 10233
law 10242
subst 10236 10232 10223 10241 10243
+ 10188 1
+ 112 10237
= 10245 10246
+ 1841 1
= 10248 9940
all 10249
spec 23 17 1489
spec 10250 10158 10251
spec 10247 5 10252
subst 10222 10233 10224 10244 10253
subst 10222 10224 10164 10231 10254
refl 10217
law 10256
subst 10221 10216 10164 10255 10257
+ 10189 1
+ 10187 10245
= 10259 10260
* 262 262
* 127 10262
* 17 10263
+ 10264 5
+ 10265 1
+ 10264 8
= 10266 10267
all 10268
spec 23 10162 1489
spec 10269 10163 10270
spec 10261 5 10271
subst 10215 10217 10165 10258 10272
refl 10210
law 10274
subst 10214 10209 10165 10273 10275
+ 10190 1
+ 10184 10259
= 10277 10278
* 17 9345
+ 10280 5
+ 10281 1
+ 10280 8
= 10282 10283
all 10284
spec 23 10159 1489
spec 10285 10175 10286
spec 10279 5 10287
subst 10208 10210 10166 10276 10288
refl 10203
law 10290
subst 10207 10202 10166 10289 10291
+ 10191 1
+ 10182 10277
= 10293 10294
* 112 262
* 17 10296
+ 10297 5
+ 10298 1
+ 10297 8
= 10299 10300
all 10301
spec 23 10157 1489
spec 10302 10176 10303
spec 10295 5 10304
subst 10201 10203 10167 10292 10305
refl 10196
law 10307
subst 10200 10195 10167 10306 10308
+ 10192 1
+ 10180 10293
= 10310 10311
+ 10232 1
+ 10158 8
= 10313 10314
all 10315
spec 23 64 1489
spec 10316 10177 10317
spec 10312 5 10318
subst 10194 10196 10168 10309 10319
= 10172 42
= 10171 1
+ 10159 17
+ 64 10323
+ 51 112
* 10324 10325
+ 10184 112
+ 10180 10327
* 10328 9665
= 10329 1
+ 64 10157
+ 10331 10176
+ 10180 10182
+ 10333 1
+ 10180 10206
= 10334 10335
spec 10316 10157 10317
spec 10336 10176 10337
* 64 10325
* 10323 10325
+ 10339 10340
* 10180 9665
* 10327 9665
+ 10342 10343
= 10344 1
+ 10331 10340
+ 10333 10343
= 10347 10334
= 10343 1
+ 10159 10162
+ 10350 10163
+ 10184 10187
+ 10352 1
+ 10184 10220
= 10353 10354
spec 10285 10162 10286
spec 10355 10163 10356
* 10159 10325
* 17 10325
+ 10358 10359
* 10184 9665
* 112 9665
+ 10361 10362
= 10363 1
+ 10350 10359
+ 10352 10362
= 10366 10353
= 10362 1
+ 9519 10158
* 112 51
+ 10370 10183
= 10371 10238
spec 53 17 1489
refl 10369
law 10374
subst 10372 9519 17 10373 10375
* 112 216
+ 10370 423
= 10377 10378
* 127 8
* 127 5
+ 10381 10027
= 10380 10382
all 10383
spec 74 17 1489
spec 10384 51 10385
spec 10379 112 10386
subst 10368 10369 10163 10376 10387
refl 10365
law 10389
subst 10367 10359 10163 10388 10390
+ 1 10362
= 10363 10392
= 10361 1
* 10159 51
* 10159 112
+ 10395 10396
* 10184 51
* 10184 127
+ 10398 10399
= 10400 1
+ 10159 10396
+ 10184 10399
= 10403 10213
= 10399 1
* 10158 112
* 1 10406
* 10183 127
* 5 10408
= 10409 59
* 10183 1
* 112 10027
= 10411 10412
* 10381 1
* 127 59
= 10414 10415
all 10416
spec 86 17 1489
spec 10417 112 10418
spec 10413 112 10419
refl 10407
law 10421
subst 10410 10406 10161 10420 10422
* 10184 1
* 5 10411
= 10424 10425
spec 85 10158 10024
spec 10426 112 10427
subst 10405 10407 10162 10423 10428
refl 10402
law 10430
subst 10404 10396 10162 10429 10431
+ 1 10399
= 10400 10433
spec 53 10159 1489
refl 10397
law 10436
subst 10434 10395 10159 10435 10437
subst 10401 10402 10350 10432 10438
* 10184 216
+ 10398 10424
= 10440 10441
* 10280 8
* 10280 5
* 10280 1
+ 10444 10445
= 10443 10446
all 10447
spec 74 10159 1489
spec 10448 51 10449
spec 10442 112 10450
subst 10394 10397 10350 10439 10451
refl 10360
law 10453
subst 10393 10358 10350 10452 10454
subst 10364 10365 10351 10391 10455
* 10327 1
+ 10424 423
= 10457 10458
* 10281 1
+ 10445 59
= 10460 10461
all 10462
spec 80 10159 1489
spec 10463 17 10464
spec 10459 10325 10465
subst 10349 10360 10351 10456 10466
subst 10349 10351 10176 10357 10467
refl 10346
law 10469
subst 10348 10340 10176 10468 10470
+ 1 10343
= 10344 10472
= 10342 1
* 64 51
* 64 112
+ 10475 10476
* 10180 51
* 10180 127
+ 10478 10479
= 10480 1
+ 64 10476
+ 10180 10479
= 10483 10199
* 10180 1
* 5 70
= 10485 10486
spec 85 5 10024
spec 10487 112 10488
refl 10482
law 10490
subst 10484 10476 10157 10489 10491
+ 1 10479
= 10480 10493
spec 53 64 1489
refl 10477
law 10496
subst 10494 10475 64 10495 10497
subst 10481 10482 10331 10492 10498
* 10180 216
+ 10478 10485
= 10500 10501
* 10158 8
* 10158 5
* 10158 1
+ 10504 10505
= 10503 10506
all 10507
spec 74 64 1489
spec 10508 51 10509
spec 10502 112 10510
subst 10474 10477 10331 10499 10511
refl 10341
law 10513
subst 10473 10339 10331 10512 10514
subst 10345 10346 10332 10471 10515
* 10328 1
+ 10485 10457
= 10517 10518
* 10232 1
+ 10505 59
= 10520 10521
all 10522
spec 80 64 1489
spec 10523 10323 10524
spec 10519 10325 10525
subst 10330 10341 10332 10516 10526
subst 10330 10332 10178 10338 10527
* 10324 249
* 10328 676
= 10530 10517
= 676 1
+ 112 51
spec 2075 51 2076
= 1 9697
= 9697 1
+ 112 0
s 10537
= 9704 193
add0 112
law 10540
refl 10538
law 10542
subst 10539 10537 112 10541 10543
addS 112 0
law 10545
subst 10536 10538 249 10544 10546
refl 10533
law 10548
subst 10535 10533 249 10547 10549
subst 10532 10533 10325 10534 10550
refl 10529
law 10552
subst 10531 249 10325 10551 10553
* 1 676
= 10171 10555
= 10170 1
+ 64 10159
+ 10558 17
+ 10180 10184
+ 10560 1
+ 10180 10213
= 10561 10562
spec 10316 10159 10317
spec 10563 17 10564
= 10170 1843
= 10169 1
* 1 10223
* 5 25
+ 10180 59
= 10569 10570
spec 73 5 9570
spec 10571 10158 10572
= 10169 59
= 10152 1
= 10152 42
= 10027 10019
spec 66 112 1489
spec 10577 17 10578
refl 573
law 10580
subst 10576 479 10158 10579 10581
subst 10575 10232 10223 10241 10582
refl 576
law 10584
subst 10574 573 10223 10583 10585
subst 10567 10568 10558 10573 10586
refl 577
law 10588
subst 10566 576 10558 10587 10589
subst 10557 10559 10324 10565 10590
refl 578
law 10592
subst 10556 577 10324 10591 10593
subst 10322 10529 10326 10554 10594
subst 10322 10326 10178 10528 10595
refl 579
law 10597
subst 10321 578 10178 10596 10598
subst 10174 10179 10168 10320 10599
subst 10173 579 10168 10600 10598
+ 10162 10223
+ 10159 10602
+ 10157 10603
+ 64 10604
+ 17 10605
+ 17 10183
+ 10187 10607
+ 10184 10608
+ 10182 10609
+ 10180 10610
+ 112 10611
= 10612 1
+ 17 10604
+ 64 10614
+ 112 10610
+ 10180 10616
= 10617 10199
= 10616 1
+ 17 10603
+ 10157 10620
+ 112 10609
+ 10182 10622
= 10623 10206
= 10622 1
+ 17 10602
+ 10159 10626
+ 112 10608
+ 10184 10628
= 10629 10213
= 10628 1
+ 10162 10224
+ 112 10607
+ 10187 10633
= 10634 10220
refl 10632
law 10636
subst 10635 10224 10164 10231 10637
+ 112 10220
+ 10187 113
= 10639 10640
spec 10228 10162 10229
spec 10641 10223 10642
subst 10631 10632 10165 10638 10643
refl 10627
law 10645
subst 10630 10626 10165 10644 10646
+ 112 10213
+ 10184 113
= 10648 10649
spec 10228 10159 10229
spec 10650 10602 10651
subst 10625 10627 10166 10647 10652
refl 10621
law 10654
subst 10624 10620 10166 10653 10655
+ 112 10206
+ 10182 113
= 10657 10658
spec 10228 10157 10229
spec 10659 10603 10660
subst 10619 10621 10167 10656 10661
refl 10615
law 10663
subst 10618 10614 10167 10662 10664
+ 112 10199
+ 10180 113
= 10666 10667
spec 10228 64 10229
spec 10668 10604 10669
subst 10613 10615 10168 10665 10670
= 10154 113
= 10153 1
* 1 112
+ 1 10674
+ 51 10675
* 10676 10223
* 5 127
+ 5 10678
+ 51 10679
* 10680 10607
= 10681 1
+ 10157 10350
+ 64 10683
+ 10223 10684
+ 10182 10352
+ 10180 10686
+ 10607 10687
= 10688 1
+ 10162 10158
+ 10159 10690
+ 10157 10691
+ 64 10692
+ 5 10693
+ 10187 10183
+ 10184 10695
+ 10182 10696
+ 10180 10697
+ 17 10698
= 10699 1
+ 5 10692
+ 64 10701
+ 17 10697
+ 10180 10703
= 10704 10199
= 10703 1
+ 5 10691
+ 10157 10707
+ 17 10696
+ 10182 10709
= 10710 10206
= 10709 1
+ 5 10690
+ 10159 10713
+ 17 10695
+ 10184 10715
= 10716 10213
+ 17 10220
+ 10187 25
= 10718 10719
spec 9775 10162 9776
spec 10720 10158 10721
refl 10714
law 10723
subst 10717 10713 10602 10722 10724
+ 17 10213
+ 10184 25
= 10726 10727
spec 9775 10159 9776
spec 10728 10690 10729
subst 10712 10714 10603 10725 10730
refl 10708
law 10732
subst 10711 10707 10603 10731 10733
+ 17 10206
+ 10182 25
= 10735 10736
spec 9775 10157 9776
spec 10737 10691 10738
subst 10706 10708 10604 10734 10739
refl 10702
law 10741
subst 10705 10701 10604 10740 10742
+ 17 10199
+ 10180 25
= 10744 10745
spec 9775 64 9776
spec 10746 10692 10747
subst 10700 10702 10605 10743 10748
+ 10158 10684
+ 5 10750
+ 10183 10687
+ 17 10752
= 10753 25
= 10752 1
+ 10158 10683
+ 64 10756
+ 10183 10686
+ 10180 10758
= 10759 10199
= 10758 1
+ 10158 10350
+ 10157 10762
+ 10183 10352
+ 10182 10764
= 10765 10206
= 10764 1
+ 10158 10162
+ 10159 10768
+ 10183 10187
+ 10184 10770
= 10771 10213
spec 10239 10162 10240
refl 10769
law 10774
subst 10772 10768 10690 10773 10775
+ 10183 10213
+ 10184 10237
= 10777 10778
+ 9345 8
+ 9345 1
+ 5 10781
= 10780 10782
all 10783
spec 34 10158 1489
spec 10784 10159 10785
spec 10779 10162 10786
subst 10767 10769 10691 10776 10787
refl 10763
law 10789
subst 10766 10762 10691 10788 10790
+ 10183 10206
+ 10182 10237
= 10792 10793
spec 10784 10157 10785
spec 10794 10350 10795
subst 10761 10763 10692 10791 10796
refl 10757
law 10798
subst 10760 10756 10692 10797 10799
+ 10183 10199
+ 10180 10237
= 10801 10802
spec 10784 64 10785
spec 10803 10683 10804
subst 10755 10757 10693 10800 10805
refl 10751
law 10807
subst 10754 10750 10693 10806 10808
+ 10607 1
+ 17 10237
= 10810 10811
spec 9423 10158 9424
spec 10812 10684 10813
subst 10689 10751 10694 10809 10814
subst 10689 10694 10605 10749 10815
* 51 10223
* 10675 10223
+ 10817 10818
* 51 10607
* 10679 10607
+ 10820 10821
= 10822 1
+ 10223 10818
+ 10607 10821
= 10825 10810
= 10821 1
+ 10157 10162
+ 10558 10828
+ 10182 10187
+ 10560 10830
= 10831 1
+ 10159 10828
+ 64 10833
+ 10184 10830
+ 10180 10835
= 10836 10199
+ 10184 10206
+ 10182 10213
= 10838 10839
+ 10280 1
+ 5 10841
= 10283 10842
all 10843
spec 34 10159 1489
spec 10844 10157 10845
spec 10840 10162 10846
refl 10834
law 10848
subst 10837 10833 10683 10847 10849
spec 10563 10828 10564
subst 10832 10834 10684 10850 10851
* 10674 10223
+ 10568 10853
* 5 10607
* 10678 10607
+ 10855 10856
= 10857 1
+ 10558 10853
+ 10560 10856
= 10860 10561
= 10856 1
* 10674 5
* 10674 10158
+ 10863 10864
* 10678 17
* 10678 10183
+ 10866 10867
= 10868 1
+ 10157 10864
+ 10182 10867
= 10871 10206
= 10867 1
* 112 10158
* 1 10874
* 127 10183
* 5 10876
= 10877 59
= 10876 1
* 479 112
* 10151 127
= 10881 10019
refl 10880
law 10883
subst 10882 479 10158 10579 10884
= 1 10881
* 10151 1
* 127 423
= 10887 10888
all 10041
spec 86 112 1489
spec 10890 17 10891
spec 10889 112 10892
subst 10886 10880 10874 10893 10884
subst 10879 10880 10406 10885 10894
subst 10879 10406 10161 10420 10895
refl 10875
law 10897
subst 10878 10874 10161 10896 10898
* 10678 1
* 5 10027
= 10900 10901
spec 85 112 10024
spec 10902 10158 10903
subst 10873 10875 10162 10899 10904
refl 10870
law 10906
subst 10872 10864 10162 10905 10907
+ 1 10867
= 10868 10909
= 10866 1
* 1 148
* 5 146
= 10913 59
spec 10577 5 10578
refl 10912
law 10916
subst 10914 148 10156 10915 10917
spec 10902 5 10903
subst 10911 10912 10157 10918 10919
refl 10865
law 10921
subst 10910 10863 10157 10920 10922
subst 10869 10870 10828 10908 10923
* 10678 25
+ 10866 10900
= 10925 10926
* 17 262
* 10928 8
* 10928 5
* 10928 1
+ 10930 10931
= 10929 10932
all 10933
spec 74 10674 1489
spec 10934 5 10935
spec 10927 10158 10936
subst 10862 10865 10828 10924 10937
refl 10859
law 10939
subst 10861 10853 10828 10938 10940
+ 1 10856
= 10857 10942
refl 10854
law 10944
subst 10943 10568 10558 10573 10945
subst 10858 10859 10829 10941 10946
* 10679 1
+ 59 10900
= 10948 10949
spec 79 10674 9596
spec 10950 10223 10951
subst 10827 10854 10829 10947 10952
subst 10827 10829 10684 10852 10953
refl 10824
law 10955
subst 10826 10818 10684 10954 10956
+ 1 10821
= 10822 10958
= 10820 1
* 51 10158
+ 217 10961
* 51 10183
+ 4480 10963
= 10964 1
+ 5 10961
+ 17 10963
= 10967 25
spec 56 10158 1489
refl 10966
law 10970
subst 10968 10961 10158 10969 10971
+ 1 10963
= 10964 10973
spec 56 5 1489
refl 10962
law 10976
subst 10974 217 5 10975 10977
subst 10965 10966 10223 10972 10978
* 51 25
+ 4480 55
= 10980 10981
* 51 8
+ 217 55
= 10983 10984
all 10985
spec 74 51 1489
spec 10986 5 10987
spec 10982 10158 10988
subst 10960 10962 10223 10979 10989
refl 10819
law 10991
subst 10959 10817 10223 10990 10992
subst 10823 10824 10685 10957 10993
* 10680 1
+ 55 10948
= 10995 10996
spec 9688 10675 9689
spec 10997 10223 10998
subst 10682 10819 10685 10994 10999
subst 10682 10685 10605 10816 11000
* 10676 573
* 10680 10152
= 11003 10995
refl 11002
law 11005
subst 11004 573 10223 10583 11006
* 1 10152
= 10153 11008
= 781 1
+ 10675 51
+ 10679 51
= 11012 1
+ 51 10674
+ 1 11014
+ 5 216
+ 51 8
= 11016 11017
spec 34 1 1489
spec 33 51 11019
spec 11018 10674 11020
+ 10674 51
+ 1 11022
+ 10678 51
+ 5 11024
= 11025 8
+ 10678 1
+ 1 10678
= 11027 11028
spec 15 10674 1489
spec 11029 51 11030
refl 11023
law 11032
subst 11026 11022 11014 11031 11033
+ 10679 1
+ 5 11027
= 11035 11036
spec 22 10674 9466
spec 11037 51 11038
subst 11013 11023 11015 11034 11039
subst 11013 11015 10676 11021 11040
s 10675
= 1 11012
+ 10675 0
s 11044
+ 10679 0
s 11046
= 11047 193
add0 10675
law 11049
refl 11045
law 11051
subst 11048 11044 10675 11050 11052
addS 10675 0
law 11054
subst 11013 11045 11042 11053 11055
refl 11011
law 11057
subst 11043 11011 11042 11056 11058
= 781 193
= 683 1
* 10325 1
* 9665 5
= 11063 1
+ 55 423
+ 217 10381
= 11066 1
+ 1 423
+ 5 10381
= 11069 8
spec 10577 1 10578
refl 11068
law 11072
subst 11070 423 10674 11071 11073
+ 1 10381
= 11066 11075
refl 11065
law 11077
subst 11076 55 1 10086 11078
subst 11067 11068 10675 11074 11079
* 9665 1
+ 55 10027
= 11081 11082
spec 9688 112 9689
spec 11083 1 11084
subst 11064 11065 10675 11080 11085
= 683 64
refl 358
law 11088
subst 11087 249 10325 10551 11089
subst 11061 11062 10675 11086 11090
refl 572
law 11092
subst 11060 358 10675 11091 11093
subst 11010 11042 11011 11059 11094
subst 11010 11011 10676 11041 11095
refl 574
law 11097
subst 11009 572 10676 11096 11098
subst 10673 11002 10677 11007 11099
subst 10673 10677 10605 11001 11100
refl 575
law 11102
subst 10672 574 10605 11101 11103
subst 10155 10606 10168 10671 11104
subst 10155 10168 579 10601 11105
gen 11106
gen 11107
gen 11108
gen 11109
mp 584 10150 11110
intro 11111
imp 553 8878
all 11113
imp 11114 89
all 11115
imp 11116 89
imp 204 11117
all 11118
spec 11118 1 1489
spec 92 1 1489
mp 92 11120 11121
intro 11122
imp 357 8878
all 11124
imp 11125 89
all 11126
imp 11127 89
imp 509 11128
imp 11118 11129
all 11130
= 7 0
imp 11132 89
all 11133
imp 11134 89
imp 11135 562
all 11136
imp 11137 89
all 11138
imp 11139 89
imp 97 11140
ind 11118
* 6 112
s 11143
* 11144 1
* 373 0
s 11146
= 11145 11147
imp 11148 89
all 11149
imp 11150 89
imp 11135 11151
all 11152
spec 11138 0 1489
spec 181 1 1489
imp 97 186
imp 7406 11156
= 780 17
imp 11158 89
all 11159
imp 11160 89
imp 108 7446
imp 11161 11162
all 11163
spec 125 193 1489
spec 11164 0 11165
spec 11157 1 11166
mp 11135 11167 1489
mp 97 11168 2129
mp 180 11155 11169
intro 11170
dne 11171
intro 11172
gen 11173
mp 11153 11154 11174
intro 11175
intro 11176
mp 11141 11142 11177
spec 8082 5 8083
mp 102 11179 8085
mp 509 11180 1489
mp 204 1489 11181
= 7 676
imp 11183 89
all 11184
imp 11185 89
* 7547 17
s 11187
= 8888 11188
imp 11189 89
all 11190
imp 11191 89
imp 11186 11192
all 11193
imp 11194 89
all 11195
imp 11196 89
* 514 5
= 11198 9099
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
all 11203
= 113 112
imp 11205 89
all 11206
imp 11207 89
* 629 5
= 11209 9110
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
all 11214
imp 11215 89
imp 8871 11216
imp 9038 11217
imp 7545 11218
imp 7538 11219
imp 7078 7595
imp 414 11221
all 11222
* 800 5
s 9135
= 11224 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
all 11230
imp 11231 89
imp 509 11232
imp 7676 11233
imp 11223 11234
imp 7591 11235
all 11236
= 216 634
imp 11238 89
all 11239
imp 11240 89
= 59 805
imp 11242 89
all 11243
imp 11244 89
imp 494 11245
imp 414 11246
all 11247
* 833 5
* 5173 1
s 11250
= 11249 11251
imp 11252 89
all 11253
imp 11254 89
imp 11255 89
all 11256
imp 11257 89
imp 509 11258
imp 505 11259
imp 11248 11260
imp 11241 11261
all 11262
all 11263
spec 530 112 1489
spec 11264 17 11265
spec 11237 17 11266
spec 11220 5 11267
mp 490 11268 1489
mp 501 11269 1489
spec 92 17 1489
mp 11208 11270 11271
mp 855 11272 1489
= 7 678
imp 11274 89
all 11275
imp 11276 89
* 9228 17
s 11278
= 9260 11279
imp 11280 89
all 11281
imp 11282 89
imp 11277 11283
all 11284
imp 11285 89
all 11286
imp 11287 89
= 7 1143
imp 11289 89
all 11290
imp 11291 89
* 7832 1
* 7863 17
s 11294
= 11293 11295
imp 11296 89
all 11297
imp 11298 89
imp 11292 11299
all 11300
imp 11301 89
all 11302
imp 11303 89
* 127 11279
+ 11305 17
* 9228 11306
s 11307
= 9260 11308
imp 11309 89
all 11310
imp 11311 89
imp 11277 11312
all 11313
* 17 9099
+ 11315 1
spec 11302 11316 1489
* 833 1
= 11318 5
imp 11319 89
all 11320
imp 11321 89
s 9337
* 8937 11323
* 112 11323
+ 11325 5
* 7547 11326
s 11327
= 1 11308
* 9228 1
s 11330
* 127 11331
+ 11332 1
* 9228 11333
s 11334
* 9230 11331
= 11335 11336
* 7863 1
s 11338
* 5 11339
+ 11340 1
* 7863 11341
s 11342
* 7863 5
s 11344
* 11345 11339
= 11343 11346
all 11347
spec 541 7547 1489
spec 11348 112 11349
spec 11337 5 11350
refl 11328
law 11352
subst 11329 11328 11324 11351 11353
imp 3061 89
* 9230 11279
= 9260 11356
imp 11357 89
all 11358
imp 11359 89
* 7863 262
s 11361
= 11318 11362
imp 11363 89
all 11364
imp 11365 89
* 11362 5
= 11318 11367
imp 11368 89
all 11369
imp 11370 89
imp 11366 11371
= 9180 17
imp 11373 89
all 11374
imp 11375 89
= 9180 69
imp 11377 89
all 11378
imp 11379 89
imp 11376 11380
all 11381
* 193 627
s 11383
spec 434 11384 1489
spec 11382 8937 11385
spec 11372 11323 11386
= 7 262
imp 11388 89
all 11389
imp 11390 89
= 11293 11362
imp 11392 89
all 11393
imp 11394 89
imp 9257 11395
spec 11396 1 1489
spec 209 127 8823
spec 437 1 1489
spec 436 127 11399
mp 11277 11400 1489
mp 6925 11398 11401
mp 11355 11402 1489
mp 11391 11397 11403
mp 9264 11387 11404
mp 11360 1489 11405
intro 11406
* 7863 112
s 11408
* 11362 11409
= 11293 11410
imp 11411 89
all 11412
imp 11413 89
subst 1522 1 127 1489 1527
* 1143 805
s 11416
* 11417 1
= 11418 5
imp 11419 89
all 11420
imp 11421 89
* 11323 8937
= 1 11356
* 9230 1
* 1 9230
= 11425 11426
spec 66 8937 1489
spec 11427 11323 11428
refl 11324
law 11430
subst 11424 11324 11423 11429 11431
* 5124 1
= 11433 11279
imp 11434 89
all 11435
imp 11436 89
= 11418 11409
imp 11438 89
all 11439
imp 11440 89
* 11409 5
= 11418 11442
imp 11443 89
all 11444
imp 11445 89
imp 11441 11446
* 873 838
s 11448
* 11449 1
= 11450 17
imp 11451 89
all 11452
imp 11453 89
= 11450 69
imp 11455 89
all 11456
imp 11457 89
imp 11454 11458
all 11459
spec 434 5072 1489
spec 11460 11323 11461
spec 11447 8937 11462
* 5072 17
= 11464 11323
spec 11435 17 1489
mp 11465 11466 1489
intro 11467
mp 11437 11463 11468
subst 11422 11423 11324 11432 11469
subst 11414 127 1 11415 11470
mp 11360 1489 11471
intro 11472
mp 11355 11407 11473
intro 11474
dne 11475
subst 11322 11324 11328 11354 11476
intro 11477
gen 11478
mp 11314 11317 11479
intro 11480
mp 11304 1489 11481
intro 11482
gen 11483
mp 11201 1489 11484
intro 11485
dne 11486
mp 11288 1489 11487
intro 11488
gen 11489
mp 11204 11273 11490
intro 11491
dne 11492
mp 11197 1489 11493
intro 11494
gen 11495
mp 11116 11182 11496
intro 11497
dne 11498
intro 11499
intro 11500
gen 11501
mp 11131 11178 11502
mp 11119 11123 11503
intro 11504
intro 11505
gen 11506
gen 11507
mp 571 11112 11508
intro 11509
s 148
* 17 11511
+ 11512 5
* 112 11513
s 11514
= 11515 1
* 17 17
* 5 11517
* 1 11518
* 1 17
+ 11520 10180
+ 11519 11521
+ 51 11522
s 479
* 11524 11511
= 1 11525
= 11525 1
+ 51 10180
+ 51 11520
* 11528 11529
+ 51 10158
+ 51 10156
* 11531 11532
= 11533 1
+ 11519 10180
+ 11529 11535
* 5 10161
+ 11537 10158
+ 11532 11538
= 11539 1
+ 11520 11535
+ 51 11541
+ 10156 11538
+ 51 11543
= 11544 216
+ 11537 1
+ 10156 11546
+ 10156 1
+ 11537 11548
= 11547 11549
+ 10181 8
+ 10181 1
+ 5 11552
= 11551 11553
all 11554
spec 34 11520 1489
spec 11555 11519 11556
spec 11550 10180 11557
refl 11542
law 11559
subst 11545 11541 11522 11558 11560
+ 11532 1
+ 51 11548
= 11562 11563
+ 9684 1
= 11565 11017
all 11566
spec 23 51 1489
spec 11567 11520 11568
spec 11564 11535 11569
subst 11540 11542 11523 11561 11570
* 51 11529
* 10180 11529
+ 11572 11573
* 51 11532
* 10158 11532
+ 11575 11576
= 11577 1
+ 11529 11573
+ 11532 11576
= 11580 11562
= 11576 1
+ 10180 11519
+ 10158 1
+ 1 10158
= 11584 11585
spec 15 10180 1489
spec 11586 11519 11587
* 10180 11520
+ 10478 11589
* 10158 51
* 10158 10156
+ 11591 11592
= 11593 1
+ 10180 11589
+ 10158 11592
= 11596 11584
= 11592 1
* 1 11517
* 5 11599
* 5 10160
* 17 11601
= 11602 1
* 64 11517
spec 10487 11517 10488
* 59 11517
* 69 10160
* 1 10160
= 11607 11608
= 70 11520
spec 66 5 1489
spec 11610 1 11611
refl 11606
law 11613
subst 11609 59 64 11612 11614
= 1 11607
* 148 1
* 112 59
= 11617 11618
all 11619
spec 86 5 1489
spec 11620 1 11621
spec 84 11517 11622
subst 11616 11606 11600 11623 11614
subst 11603 11606 11604 11615 11624
subst 11603 11604 11519 11605 11625
* 17 11520
* 5 11627
* 112 10156
* 17 11629
= 11630 70
= 11629 1
* 11520 17
* 10156 1
* 5 423
= 11634 11635
spec 85 17 10024
spec 11636 17 11637
* 70 17
* 148 112
= 11640 10674
= 423 10674
spec 66 17 1489
spec 11642 1 11643
refl 11639
law 11645
subst 11641 70 11520 11644 11646
= 1 11640
spec 10417 1 10418
spec 11619 17 11649
subst 11648 11639 11627 11650 11646
subst 11632 11639 11633 11647 11651
subst 11632 11633 11599 11638 11652
refl 11628
law 11654
subst 11631 11627 11599 11653 11655
* 17 423
= 10505 11657
spec 11620 17 11621
spec 11658 11520 11659
subst 11598 11628 11600 11656 11660
subst 11598 11600 11519 11626 11661
refl 11595
law 11663
subst 11597 11589 11519 11662 11664
+ 1 11592
= 11593 11666
spec 53 10180 1489
refl 11590
law 11669
subst 11667 10478 10180 11668 11670
subst 11594 11595 11583 11665 11671
* 10158 216
+ 11591 10505
= 11673 11674
* 10183 8
* 10183 5
+ 11677 10411
= 11676 11678
all 11679
spec 74 10180 1489
spec 11680 51 11681
spec 11675 11520 11682
subst 11582 11590 11583 11672 11683
subst 11582 11583 11535 11588 11684
refl 11579
law 11686
subst 11581 11573 11535 11685 11687
+ 1 11576
= 11577 11689
= 11575 1
* 51 51
* 51 11520
+ 11692 11693
* 51 10156
+ 11692 11695
= 11696 1
+ 51 11693
+ 51 11695
= 11699 216
spec 56 11520 1489
refl 11698
law 11702
subst 11700 11693 11520 11701 11703
+ 1 11695
= 11696 11705
spec 56 51 1489
refl 11694
law 11708
subst 11706 11692 51 11707 11709
subst 11697 11698 11529 11704 11710
* 51 216
+ 11692 55
= 11712 11713
spec 10986 51 10987
spec 11714 11520 11715
subst 11691 11694 11529 11711 11716
refl 11574
law 11718
subst 11690 11572 11529 11717 11719
subst 11578 11579 11536 11688 11720
* 11531 1
+ 55 10505
= 11722 11723
spec 9688 10180 9689
spec 11724 11529 11725
subst 11534 11574 11536 11721 11726
subst 11534 11536 11523 11571 11727
* 11528 532
* 11531 11511
= 11730 11722
= 11511 1
+ 11520 51
+ 1 10156
= 11548 11734
spec 15 11520 1489
spec 11735 51 11736
s 11520
+ 10156 51
= 1 11739
= 11739 1
+ 11520 0
s 11742
+ 10156 0
s 11744
= 11745 193
add0 11520
law 11747
refl 11743
law 11749
subst 11746 11742 11520 11748 11750
addS 11520 0
law 11752
subst 11741 11743 11738 11751 11753
refl 11733
law 11755
subst 11740 11733 11738 11754 11756
= 11511 193
refl 532
law 11759
subst 11758 70 11520 11644 11760
subst 11732 11738 11733 11757 11761
subst 11732 11733 11529 11737 11762
refl 11729
law 11764
subst 11731 532 11529 11763 11765
* 1 11511
= 11525 11767
= 11524 1
+ 10180 51
spec 11586 51 11587
s 10180
+ 10158 51
= 1 11773
= 11773 1
+ 10180 0
s 11776
+ 10158 0
s 11778
= 11779 193
add0 10180
law 11781
refl 11777
law 11783
subst 11780 11776 10180 11782 11784
addS 10180 0
law 11786
subst 11775 11777 11772 11785 11787
refl 11770
law 11789
subst 11774 11770 11772 11788 11790
= 11524 193
spec 11642 5 11643
refl 537
law 11794
subst 11792 69 10180 11793 11795
subst 11769 11772 11770 11791 11796
subst 11769 11770 11528 11771 11797
refl 538
law 11799
subst 11768 537 11528 11798 11800
subst 11527 11729 11530 11766 11801
subst 11527 11530 11523 11728 11802
subst 11526 538 11523 11803 11800
+ 11522 51
+ 10156 10158
+ 11537 11806
+ 11807 51
= 11808 1
+ 51 11521
+ 11519 11810
+ 11537 216
+ 51 11546
= 11812 11813
* 17 10186
+ 11815 8
+ 11815 1
+ 5 11817
= 11816 11818
all 11819
spec 34 11519 1489
spec 11820 51 11821
spec 11814 11521 11822
+ 11521 51
+ 11519 11824
+ 11806 51
+ 11537 11826
= 11827 11546
= 11826 1
+ 11520 11528
+ 10156 216
= 11831 11563
spec 11555 51 11556
spec 11832 10180 11833
+ 11520 11770
+ 10156 11773
= 11836 11548
refl 11835
law 11838
subst 11837 11770 11528 11771 11839
+ 11806 1
+ 10156 11584
= 11841 11842
+ 10181 5
+ 11844 1
= 11845 11551
all 11846
spec 23 11520 1489
spec 11847 10180 11848
spec 11843 51 11849
subst 11829 11835 11830 11840 11850
subst 11829 11830 11810 11834 11851
refl 11825
law 11853
subst 11828 11824 11810 11852 11854
+ 11807 1
+ 11537 11841
= 11856 11857
+ 11815 5
+ 11859 1
= 11860 11816
all 11861
spec 23 11519 1489
spec 11862 11521 11863
spec 11858 51 11864
subst 11809 11825 11811 11855 11865
subst 11809 11811 11523 11823 11866
s 11522
= 1 11808
+ 11522 0
s 11870
+ 11807 0
s 11872
= 11873 193
add0 11522
law 11875
refl 11871
law 11877
subst 11874 11870 11522 11876 11878
addS 11522 0
law 11880
subst 11809 11871 11868 11879 11881
refl 11805
law 11883
subst 11869 11805 11868 11882 11884
= 11515 193
= 11514 1
* 1 10180
+ 11888 5
+ 1 11889
* 17 11890
* 5 10158
+ 11892 17
+ 5 11893
* 112 11894
= 11895 1
* 17 11889
+ 70 11897
* 112 11893
+ 148 11899
= 11900 1
+ 11520 11897
+ 10156 11899
= 11903 11548
= 11899 1
* 17 11888
+ 11906 69
* 112 11892
+ 11908 479
= 11909 1
+ 11519 69
+ 11537 479
= 11912 11546
refl 11911
law 11914
subst 11913 69 10180 11793 11915
+ 1 479
= 11909 11917
= 11908 1
* 17 10180
* 1 11920
* 5 10874
= 11922 59
= 10874 1
* 10180 17
spec 11658 17 11659
* 69 17
= 10880 10674
refl 11927
law 11929
subst 11928 69 10180 11793 11930
= 1 10880
* 479 1
* 112 70
= 11933 11934
spec 10417 5 10418
spec 11935 17 11936
subst 11932 11927 11920 11937 11930
subst 11924 11927 11925 11931 11938
subst 11924 11925 11518 11926 11939
refl 11921
law 11941
subst 11923 11920 11518 11940 11942
* 11520 10180
spec 11636 10180 11637
* 70 10180
* 148 10158
= 11947 10159
refl 11946
law 11949
subst 11948 70 11520 11644 11950
= 1 11947
spec 11619 10180 11649
subst 11952 11946 11906 11953 11950
subst 11919 11946 11944 11951 11954
subst 11919 11944 11921 11945 11955
subst 11919 11921 11519 11943 11956
refl 11907
law 11958
subst 11918 11906 11519 11957 11959
subst 11910 11911 11535 11916 11960
+ 11892 1
* 112 11962
+ 11908 423
= 11963 11964
spec 10384 11888 10385
spec 11965 5 11966
subst 11905 11907 11535 11961 11967
refl 11902
law 11969
subst 11904 11897 11535 11968 11970
+ 1 11899
= 11900 11972
refl 11898
law 11974
subst 11973 70 11520 11644 11975
subst 11901 11902 11541 11971 11976
spec 10384 1 10385
spec 9532 11889 11978
subst 11896 11898 11541 11977 11979
subst 11896 11541 11522 11558 11980
= 11514 423
= 11513 1
+ 11889 1
+ 11893 5
= 11985 1
+ 11888 13
+ 11892 8
+ 5 11962
= 11988 11989
* 17 10183
+ 11991 8
+ 11991 1
+ 5 11993
= 11992 11994
all 11995
spec 34 11888 1489
spec 11996 1 11997
spec 11990 5 11998
+ 11888 8
+ 11892 18
= 12001 11962
refl 12000
law 12003
subst 12002 8 13 9733 12004
+ 11893 1
+ 11892 25
= 12006 12007
+ 11991 5
+ 12009 1
= 12010 11992
all 12011
spec 23 11888 1489
spec 12012 5 12013
spec 12008 1 12014
subst 11986 12000 11987 12005 12015
subst 11986 11987 11890 11999 12016
= 11513 13
= 11512 1
* 5 11529
* 17 11532
= 12021 1
+ 5 11888
spec 8849 11888 8850
* 5 11520
+ 9516 12025
* 17 10156
+ 9519 12027
= 12028 1
+ 5 12025
+ 17 12027
= 12031 25
= 12027 1
* 64 17
spec 10487 17 10488
* 59 17
* 69 112
= 12037 10674
refl 12036
law 12039
subst 12038 59 64 11612 12040
= 1 12037
spec 84 17 11622
subst 12042 12036 12025 12043 12040
subst 12033 12036 12034 12041 12044
subst 12033 12034 11888 12035 12045
refl 12030
law 12047
subst 12032 12025 11888 12046 12048
+ 1 12027
= 12028 12050
refl 12026
law 12052
subst 12051 9516 5 9542 12053
subst 12029 12030 12023 12049 12054
spec 9549 11520 9550
subst 12022 12026 12023 12055 12056
subst 12022 12023 11889 12024 12057
= 11512 70
refl 533
law 12060
subst 12059 532 11529 11763 12061
subst 12019 12020 11889 12058 12062
refl 534
law 12064
subst 12018 533 11889 12063 12065
subst 11983 11984 11890 12017 12066
refl 535
law 12068
subst 11982 534 11890 12067 12069
subst 11887 11891 11522 11981 12070
refl 536
law 12072
subst 11886 535 11522 12071 12073
subst 11516 11868 11805 11885 12074
subst 11516 11805 11523 11867 12075
subst 11516 11523 538 11804 12076
gen 12077
gen 12078
gen 12079
mp 542 11510 12080
intro 12081
* 3713 5
* 5072 1
s 12084
= 12083 12085
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
= 58 262
imp 12093 89
all 12094
spec 7544 193 1489
spec 329 1 1489
mp 329 12096 12097
= 113 127
imp 12099 89
all 12100
imp 12101 89
imp 750 186
imp 7372 12103
spec 11164 17 11165
spec 12104 112 12105
+ 193 5
= 12107 17
spec 551 5 1489
+ 6 17
= 12110 1
+ 51 13
+ 168 5
= 1 12113
= 12113 1
+ 51 17
+ 12116 5
= 12117 1
+ 51 18
= 12119 216
refl 11017
law 12121
subst 12120 8 13 9733 12122
+ 12116 1
+ 51 25
= 12124 12125
spec 11567 5 11568
spec 12126 1 12127
subst 12118 11017 12112 12123 12128
= 12113 13
= 168 1
+ 5 51
spec 8849 51 8850
+ 17 51
= 1 12134
= 12134 1
+ 5 0
s 12137
+ 17 0
s 12139
= 12140 193
add0 5
law 12142
refl 12138
law 12144
subst 12141 12137 5 12143 12145
addS 5 0
law 12147
subst 12136 12138 6 12146 12148
refl 12132
law 12150
subst 12135 12132 6 12149 12151
subst 12131 12132 9684 12133 12152
refl 7
law 12154
subst 12130 6 9684 12153 12155
subst 12115 11565 12112 12129 12156
subst 12114 7 12112 12157 12155
+ 216 5
spec 11567 1 11568
spec 11566 5 12160
= 12110 42
= 6 1
+ 1 51
spec 15 1 1489
spec 14 51 12165
= 1 12132
= 12132 1
+ 1 0
s 12169
= 12138 193
add0 1
law 12172
refl 12170
law 12174
subst 12171 12169 1 12173 12175
addS 1 0
law 12177
subst 12168 12170 193 12176 12178
refl 12164
law 12180
subst 12167 12164 193 12179 12181
subst 12163 12164 216 12166 12182
refl 12107
law 12184
subst 12162 193 216 12183 12185
subst 12111 12159 12112 12161 12186
subst 12111 12112 7 12158 12187
subst 12111 7 17 1489 12188
mp 12108 12109 12189
intro 12190
mp 553 12106 12191
mp 12102 12192 1489
mp 8871 12098 12193
* 3796 5
s 11433
= 12195 12196
imp 12197 89
all 12198
imp 12199 89
imp 12200 89
all 12201
imp 12202 89
* 3713 1
* 3712 3712
* 3712 12205
s 12206
= 12204 12207
imp 12208 89
all 12209
= 216 3712
imp 12211 89
all 12212
imp 12213 89
spec 477 510 1489
= 216 683
imp 12216 89
all 12217
imp 12218 89
imp 414 12219
imp 9046 12220
spec 421 168 1489
spec 12221 262 12222
mp 9042 12223 9077
mp 7591 12224 1489
mp 12214 12215 12225
* 3851 5
s 11418
= 12227 12228
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
all 12233
imp 12234 89
* 676 17
* 676 3795
* 12236 12237
+ 12238 5
* 3796 12239
= 12240 12196
imp 12241 89
all 12242
imp 12243 89
* 249 3712
* 1549 12245
+ 12246 1
spec 12233 12247 1489
* 3713 12247
* 5072 12246
s 12250
= 12249 12251
spec 12242 12246 1489
= 12240 1
* 3713 12246
+ 12255 12204
* 3796 12238
+ 12257 12195
= 12258 1
+ 12255 12207
* 3795 3795
* 3795 12261
s 12262
+ 12257 12263
= 12264 1
* 628 12246
s 12266
+ 12255 12267
* 5672 12238
s 12269
+ 12257 12270
= 12271 1
+ 3713 628
* 12273 12246
s 12274
+ 3796 5672
* 12276 12238
s 12277
* 1 12238
s 12279
= 12278 12280
= 1 5124
= 5124 1
+ 249 168
* 12284 627
s 12285
+ 676 249
* 12287 634
s 12288
= 12289 1
+ 3712 628
s 12291
= 1 12276
+ 3796 1
+ 3795 1
s 12295
= 12294 12296
spec 11 3712 1489
spec 12297 628 12298
refl 12273
law 12300
subst 12293 12273 12292 12299 12301
= 12289 193
* 12287 1
+ 686 358
= 12304 12305
+ 678 5
* 12307 1
+ 8294 59
= 12308 12309
all 12310
spec 80 249 1489
spec 12311 168 12312
spec 12306 627 12313
refl 12286
law 12315
subst 12303 12285 12291 12314 12316
subst 12290 12292 12273 12302 12317
* 1 634
s 12319
= 5124 12320
+ 249 17
s 12322
= 1 12287
addS 249 17
law 12325
refl 12284
law 12327
subst 12324 12284 12323 12326 12328
+ 676 112
= 1 12330
refl 12322
law 12332
subst 12331 12322 127 1489 12333
subst 2065 127 12322 12334 2067
subst 9696 12323 12284 12329 12335
refl 5072
law 12337
subst 12321 676 12284 12336 12338
subst 12283 12286 12273 12318 12339
subst 12282 5072 12273 12340 12338
refl 12275
law 12342
subst 12281 12273 5072 12341 12343
+ 12255 12266
s 12345
+ 12257 12269
s 12347
= 12348 193
= 1 12277
* 12276 1
* 3796 1
* 5672 1
+ 12352 12353
= 12351 12354
+ 3851 5
* 12356 1
* 3851 1
+ 12358 59
= 12357 12359
all 12360
spec 80 3713 1489
spec 12361 628 12362
spec 12355 12246 12363
refl 12274
law 12365
subst 12350 12274 12345 12364 12366
refl 12346
law 12368
subst 12349 12345 12274 12367 12369
addS 12255 12266
law 12371
subst 12272 12346 12275 12370 12372
subst 12272 12275 12251 12344 12373
+ 12257 193
= 12264 12375
= 1 12269
= 12269 1
* 168 1549
* 627 12245
* 12379 12380
* 634 12237
* 1 12382
= 12383 12262
* 249 12236
= 1 12385
= 12385 1
* 168 5
* 249 12388
* 249 17
* 676 12390
= 12391 686
refl 12389
law 12393
subst 12392 12388 627 1489 12394
+ 11892 10156
+ 10180 12396
+ 5 12397
= 1 12391
= 12391 1
+ 5 10180
* 10325 12401
* 9665 10163
= 12403 1
+ 12401 12396
+ 10163 1
+ 17 11584
= 12406 12407
spec 9423 10180 9424
spec 12408 12396 12409
* 51 12401
* 112 12401
+ 12411 12412
* 51 10163
* 127 10163
+ 12414 12415
= 12416 1
+ 12401 12412
+ 10163 12415
= 12419 12406
= 12415 1
+ 10156 11892
+ 1 10181
= 11552 12423
spec 15 10156 1489
spec 12424 11892 12425
* 112 10180
+ 148 12427
* 127 10158
+ 146 12429
= 12430 1
+ 10156 12427
+ 10181 12429
= 12433 11552
= 12429 1
* 5 479
* 17 10151
= 12437 70
refl 12436
law 12439
subst 12438 479 10158 10579 12440
* 10156 17
* 10181 1
* 17 10027
= 12443 12444
spec 11620 112 11621
spec 12445 17 12446
* 148 17
* 146 112
= 12449 10674
refl 12448
law 12451
subst 12450 148 10156 10915 12452
= 1 12449
* 146 1
* 127 70
= 12455 12456
spec 10890 5 10891
spec 12457 17 12458
subst 12454 12448 12427 12459 12452
subst 12435 12448 12442 12453 12460
subst 12435 12442 12436 12447 12461
subst 12435 12436 11892 12441 12462
refl 12432
law 12464
subst 12434 12427 11892 12463 12465
+ 1 12429
= 12430 12467
refl 12428
law 12469
subst 12468 148 10156 10915 12470
subst 12431 12432 12422 12466 12471
* 127 25
+ 146 10027
= 12473 12474
* 262 8
+ 10029 9681
= 12476 12477
all 12478
spec 74 112 1489
spec 12479 5 12480
spec 12475 10180 12481
subst 12421 12428 12422 12472 12482
subst 12421 12422 12396 12426 12483
refl 12418
law 12485
subst 12420 12412 12396 12484 12486
+ 1 12415
= 12416 12488
= 12414 1
* 51 10180
+ 217 12491
+ 4480 10961
= 12493 1
+ 5 12491
+ 17 10961
= 12496 25
spec 56 10180 1489
refl 12495
law 12499
subst 12497 12491 10180 12498 12500
+ 1 10961
= 12493 12502
refl 12492
law 12504
subst 12503 217 5 10975 12505
subst 12494 12495 12401 12501 12506
spec 10982 10180 10988
subst 12490 12492 12401 12507 12508
refl 12413
law 12510
subst 12489 12411 12401 12509 12511
subst 12417 12418 12405 12487 12512
spec 11083 12401 11084
subst 12404 12413 12405 12513 12514
subst 12404 12405 12398 12410 12515
* 10325 12388
* 9665 12390
= 12518 11081
= 12390 1
* 12116 5
* 10325 17
= 12522 1
+ 217 69
+ 4480 479
= 12525 1
+ 5 69
+ 17 479
= 12528 25
refl 12527
law 12530
subst 12529 69 10180 11793 12531
= 12525 11917
refl 12524
law 12534
subst 12533 217 5 10975 12535
subst 12526 12527 12401 12532 12536
= 11062 11065
spec 9688 17 9689
spec 12538 5 12539
subst 12523 12524 12401 12537 12540
= 12390 11520
= 249 1
spec 7194 51 7195
= 1 10533
= 10533 1
= 10538 193
add0 17
law 12548
refl 12140
law 12550
subst 12547 12139 17 12549 12551
addS 17 0
law 12553
subst 12546 12140 168 12552 12554
refl 12134
law 12556
subst 12545 12134 168 12555 12557
subst 12543 12134 12116 12544 12558
refl 12388
law 12560
subst 12542 168 12116 12559 12561
subst 12520 12521 12401 12541 12562
refl 12517
law 12564
subst 12519 12388 12401 12563 12565
* 1 12390
= 12391 12567
subst 12568 249 10325 10551 12394
subst 12400 12517 12402 12566 12569
subst 12400 12402 12398 12516 12570
subst 12399 12389 12398 12571 12394
+ 5 10156
* 12116 12573
+ 17 10181
* 10325 12575
= 12576 1
+ 10180 11892
+ 12573 12578
+ 10158 11991
+ 12575 12580
= 12581 1
+ 10156 12578
+ 5 12583
+ 10181 12580
+ 17 12585
= 12586 25
= 12585 1
+ 10180 12422
+ 10181 11991
+ 10158 12590
= 12591 11584
refl 12589
law 12593
subst 12592 12422 12396 12426 12594
+ 10181 11584
+ 10158 11552
= 12596 12597
+ 10296 8
+ 10296 1
+ 5 12600
= 12599 12601
all 12602
spec 34 10156 1489
spec 12603 10180 12604
spec 12598 11892 12605
subst 12588 12589 12397 12595 12606
refl 12584
law 12608
subst 12587 12583 12397 12607 12609
+ 12575 1
+ 17 11552
= 12611 12612
spec 9423 10156 9424
spec 12613 12578 12614
subst 12582 12584 12398 12610 12615
* 51 12573
* 17 12573
+ 12617 12618
* 51 12575
* 112 12575
+ 12620 12621
= 12622 1
+ 12573 12618
+ 12575 12621
= 12625 12611
= 12621 1
+ 69 12027
* 112 10181
+ 479 12629
= 12630 1
+ 10180 12027
+ 10158 12629
= 12633 11584
= 12629 1
* 10180 112
spec 11658 112 11659
* 479 127
= 12638 10019
refl 12037
law 12640
subst 12639 69 10180 11793 12641
= 1 12638
spec 11935 112 11936
subst 12643 12037 12027 12644 12641
subst 12635 12037 12636 12642 12645
subst 12635 12636 11892 12637 12646
refl 12632
law 12648
subst 12634 12027 11892 12647 12649
+ 1 12629
= 12630 12651
refl 12628
law 12653
subst 12652 69 10180 11793 12654
subst 12631 12632 12578 12650 12655
* 112 25
+ 479 423
= 12657 12658
spec 10384 5 10385
spec 12659 10156 12660
subst 12627 12628 12578 12656 12661
refl 12624
law 12663
subst 12626 12618 12578 12662 12664
+ 1 12621
= 12622 12666
= 12620 1
+ 217 11695
* 51 10181
+ 4480 12670
= 12671 1
+ 5 11695
+ 17 12670
= 12674 25
spec 56 10156 1489
refl 12673
law 12677
subst 12675 11695 10156 12676 12678
+ 1 12670
= 12671 12680
refl 12669
law 12682
subst 12681 217 5 10975 12683
subst 12672 12673 12573 12679 12684
spec 10982 10156 10988
subst 12668 12669 12573 12685 12686
refl 12619
law 12688
subst 12667 12617 12573 12687 12689
subst 12623 12624 12579 12665 12690
spec 12538 12573 12539
subst 12577 12619 12579 12691 12692
subst 12577 12579 12398 12616 12693
* 12116 1549
* 10325 12236
= 12696 11062
= 12236 1
* 10325 5
* 9665 17
= 12700 1
+ 217 148
+ 4480 146
= 12703 1
+ 5 148
+ 17 146
= 12706 25
refl 12705
law 12708
subst 12707 148 10156 10915 12709
+ 1 146
= 12703 12711
refl 12702
law 12713
subst 12712 217 5 10975 12714
subst 12704 12705 12573 12710 12715
spec 11083 5 11084
subst 12701 12702 12573 12716 12717
= 12236 11520
refl 1549
law 12720
subst 12719 249 10325 10551 12721
subst 12698 12699 12573 12718 12722
refl 12695
law 12724
subst 12697 1549 12573 12723 12725
* 1 12236
= 12385 12727
refl 12379
law 12729
subst 12728 168 12116 12559 12730
subst 12387 12695 12574 12726 12731
subst 12387 12574 12398 12694 12732
subst 12387 12398 12389 12572 12733
subst 12387 12389 3712 12395 12734
subst 12386 12379 3712 12735 12730
* 3795 1
= 12737 12262
= 1 12382
= 12382 1
* 627 249
* 12741 3712
* 634 676
* 12743 3795
* 1 3795
= 12744 12745
* 634 1
= 12747 12319
spec 66 627 1489
spec 12748 249 12749
refl 12742
law 12751
subst 12746 12741 3712 12750 12752
= 1 12744
* 12743 1
* 634 686
= 12755 12756
* 805 5
* 12758 1
* 805 59
= 12759 12760
all 12761
spec 86 627 1489
spec 12762 249 12763
spec 12757 3712 12764
subst 12754 12742 12380 12765 12752
subst 12740 12742 12205 12753 12766
refl 12380
law 12768
subst 12739 12380 12205 12767 12769
refl 12206
law 12771
subst 12738 12205 12380 12770 12772
subst 12384 3712 12379 12736 12773
* 12236 1
* 5672 12775
* 12385 12747
= 12776 12777
* 5691 59
* 805 1
* 683 12780
= 12779 12781
all 12782
* 3491 59
* 921 70
= 12784 12785
all 12786
all 12787
spec 485 168 1489
spec 12788 627 12789
spec 12783 1549 12790
spec 12778 12245 12791
subst 12378 12381 12206 12774 12792
refl 12266
law 12794
subst 12377 12266 12206 12793 12795
refl 12260
law 12797
subst 12376 12206 12266 12796 12798
subst 12265 12268 12251 12374 12799
+ 12257 1
= 12258 12801
refl 12256
law 12803
subst 12802 12204 12207 1489 12804
subst 12259 12260 12251 12800 12805
+ 12238 1
* 3796 12807
+ 12257 12352
= 12808 12809
* 3851 8
+ 12227 12358
= 12811 12812
all 12813
spec 74 3713 1489
spec 12814 12246 12815
spec 12810 1 12816
subst 12254 12256 12251 12806 12817
mp 12252 12253 12818
intro 12819
mp 12244 12248 12820
intro 12821
mp 12235 1489 12822
intro 12823
gen 12824
mp 12210 12226 12825
intro 12826
dne 12827
mp 12203 1489 12828
intro 12829
gen 12830
mp 12095 12194 12831
intro 12832
dne 12833
mp 12092 1489 12834
intro 12835
gen 12836
mp 508 1489 12837
intro 12838
dne 12839
intro 12840
intro 12841
intro 12842
intro 12843
gen 12844
gen 12845
gen 12846
gen 12847
mp 531 12082 12848
intro 12849
* 10151 69
= 12851 1
* 112 83
* 112 69
* 127 12854
= 12855 1
* 112 10486
* 146 148
= 1 12858
spec 12457 70 12458
refl 481
law 12861
subst 12859 481 12857 12860 12862
= 12855 10027
= 12854 1
* 17 148
= 1 12866
= 12866 1
= 12866 70
refl 10486
law 12870
subst 12869 70 11520 11644 12871
subst 12868 12025 11888 12046 12872
subst 12867 10486 11888 12873 12871
* 17 64
= 12427 1
* 1 69
= 12436 59
refl 12877
law 12879
subst 12878 69 10180 11793 12880
* 11520 5
spec 11636 5 11637
* 70 5
= 12448 11520
refl 12884
law 12886
subst 12885 70 11520 11644 12887
= 1 12448
spec 11619 5 11649
subst 12889 12884 12875 12890 12887
subst 12876 12884 12882 12888 12891
subst 12876 12882 12877 12883 12892
subst 12876 12877 11888 12881 12893
= 12854 423
refl 83
law 12896
subst 12895 59 64 11612 12897
subst 12865 12875 11888 12894 12898
subst 12865 11888 10486 12874 12899
refl 12853
law 12901
subst 12864 83 10486 12900 12902
subst 12856 12857 481 12863 12903
spec 10889 59 10892
subst 12852 12853 481 12904 12905
gen 12906
gen 12907
gen 12908
gen 12909
mp 486 12850 12910
intro 12911
spec 468 1 1489
mp 414 12913 1489
* 168 1
* 17 11517
s 12916
= 12915 12917
imp 12918 89
all 12919
imp 12920 89
s 59
* 6 12922
= 12923 472
spec 12919 12922 1489
s 64
* 193 12926
* 1 1
* 1 12928
s 12929
= 12927 12930
subst 2095 5 193 1489 2127
* 6 5
s 12933
* 2064 12934
= 12935 1
+ 12928 12929
+ 12928 12937
+ 12928 12938
+ 1 12939
+ 1 12940
+ 1 12941
+ 51 12942
+ 51 12943
* 193 193
* 193 12945
s 12946
* 6 6
* 6 12948
s 12949
= 1 12950
= 12950 1
+ 12943 51
+ 470 471
+ 470 12954
+ 470 12955
+ 5 12956
+ 5 12957
+ 5 12958
+ 51 12959
+ 12960 51
= 12961 1
+ 12942 51
+ 51 12963
+ 12959 51
+ 51 12965
= 12966 216
= 12965 1
+ 51 12941
+ 1 12969
spec 11018 12941 11020
+ 12941 51
+ 1 12972
+ 12958 51
+ 5 12974
= 12975 8
= 12974 1
+ 51 12940
+ 1 12978
spec 11018 12940 11020
+ 12940 51
+ 1 12981
+ 12957 51
+ 5 12983
= 12984 8
= 12983 1
+ 51 12939
+ 1 12987
spec 11018 12939 11020
+ 12939 51
+ 1 12990
+ 12956 51
+ 5 12992
= 12993 8
= 12992 1
+ 51 12938
+ 12928 12996
+ 470 216
+ 470 1
+ 51 12999
= 12998 13000
+ 11517 8
+ 11517 1
+ 5 13003
= 13002 13004
all 13005
spec 34 12928 1489
spec 13006 51 13007
spec 13001 12938 13008
+ 12938 51
+ 12928 13010
+ 12955 51
+ 470 13012
= 13013 12999
= 13012 1
+ 51 12937
+ 12928 13016
spec 13001 12937 13008
+ 12937 51
+ 12928 13019
+ 12954 51
+ 470 13021
= 13022 12999
= 13021 1
+ 51 12929
+ 12928 13025
spec 13001 12929 13008
+ 12929 51
+ 12928 13028
+ 471 51
+ 470 13030
= 13031 12999
+ 471 1
+ 1 471
= 13033 13034
spec 15 12929 1489
spec 13035 51 13036
refl 13029
law 13038
subst 13032 13028 13025 13037 13039
+ 12954 1
+ 470 13033
= 13041 13042
+ 11517 5
+ 13044 1
= 13045 13002
all 13046
spec 23 12928 1489
spec 13047 12929 13048
spec 13043 51 13049
subst 13024 13029 13026 13040 13050
subst 13024 13026 13016 13027 13051
refl 13020
law 13053
subst 13023 13019 13016 13052 13054
+ 12955 1
+ 470 13041
= 13056 13057
spec 13047 12937 13048
spec 13058 51 13059
subst 13015 13020 13017 13055 13060
subst 13015 13017 12996 13018 13061
refl 13011
law 13063
subst 13014 13010 12996 13062 13064
+ 12956 1
+ 470 13056
= 13066 13067
spec 13047 12938 13048
spec 13068 51 13069
subst 12995 13011 12997 13065 13070
subst 12995 12997 12987 13009 13071
refl 12991
law 13073
subst 12994 12990 12987 13072 13074
+ 12957 1
+ 5 13066
= 13076 13077
spec 22 12939 9466
spec 13078 51 13079
subst 12986 12991 12988 13075 13080
subst 12986 12988 12978 12989 13081
refl 12982
law 13083
subst 12985 12981 12978 13082 13084
+ 12958 1
+ 5 13076
= 13086 13087
spec 22 12940 9466
spec 13088 51 13089
subst 12977 12982 12979 13085 13090
subst 12977 12979 12969 12980 13091
refl 12973
law 13093
subst 12976 12972 12969 13092 13094
+ 12959 1
+ 5 13086
= 13096 13097
spec 22 12941 9466
spec 13098 51 13099
subst 12968 12973 12970 13095 13100
subst 12968 12970 12943 12971 13101
refl 12964
law 13103
subst 12967 12963 12943 13102 13104
+ 12960 1
+ 51 13096
= 13106 13107
spec 11567 12942 11568
spec 13108 51 13109
subst 12962 12964 12944 13105 13110
s 12943
= 1 12961
+ 12943 0
s 13114
+ 12960 0
s 13116
= 13117 193
add0 12943
law 13119
refl 13115
law 13121
subst 13118 13114 12943 13120 13122
addS 12943 0
law 13124
subst 12962 13115 13112 13123 13125
refl 12953
law 13127
subst 13113 12953 13112 13126 13128
= 12950 193
= 12949 1
+ 1 12928
+ 1 13132
+ 51 13133
* 216 13134
+ 5 470
+ 5 13136
+ 51 13137
* 9684 13138
= 13139 1
+ 1 12938
+ 13134 13141
+ 5 12955
+ 13138 13143
= 13144 1
+ 13133 13141
+ 51 13146
+ 13137 13143
+ 51 13148
= 13149 216
= 13148 1
+ 13132 13141
+ 1 13152
+ 13136 13143
+ 5 13154
= 13155 8
= 13154 1
+ 12928 13141
+ 1 13158
+ 470 13143
+ 5 13160
= 13161 8
+ 470 8
+ 5 12999
= 13163 13164
spec 13006 1 13007
spec 13165 12938 13166
refl 13159
law 13168
subst 13162 13158 12940 13167 13169
+ 13136 1
= 13171 13164
spec 22 12928 9466
spec 13172 13141 13173
subst 13157 13159 12941 13170 13174
refl 13153
law 13176
subst 13156 13152 12941 13175 13177
+ 13137 1
+ 5 13171
= 13179 13180
spec 22 13132 9466
spec 13181 13141 13182
subst 13151 13153 12942 13178 13183
refl 13147
law 13185
subst 13150 13146 12942 13184 13186
+ 13138 1
+ 51 13179
= 13188 13189
spec 11567 13133 11568
spec 13190 13141 13191
subst 13145 13147 12943 13187 13192
* 51 13134
* 1 13134
+ 13194 13195
* 51 13138
* 5 13138
+ 13197 13198
= 13199 1
+ 13134 13195
+ 13138 13198
= 13202 13188
= 13198 1
* 1 13133
+ 52 13205
* 5 13137
+ 9516 13207
= 13208 1
+ 1 13205
+ 5 13207
= 13211 8
= 13207 1
* 1 13132
+ 12928 13214
* 5 13136
+ 470 13216
= 13217 12999
* 5 8
+ 470 59
= 13219 13220
spec 73 1 9570
spec 13221 12928 13222
refl 13215
law 13224
subst 13218 13214 12937 13223 13225
spec 13221 13132 13222
subst 13213 13215 12938 13226 13227
refl 13210
law 13229
subst 13212 13205 12938 13228 13230
+ 1 13207
= 13208 13232
refl 13206
law 13234
subst 13233 52 1 9578 13235
subst 13209 13210 13141 13231 13236
spec 9585 13133 9586
subst 13204 13206 13141 13237 13238
refl 13201
law 13240
subst 13203 13195 13141 13239 13241
+ 1 13198
= 13199 13243
= 13197 1
* 51 13133
+ 11692 13246
* 51 13137
+ 11692 13248
= 13249 1
+ 51 13246
+ 51 13248
= 13252 216
= 13248 1
* 51 13132
+ 55 13255
* 51 13136
+ 217 13257
= 13258 1
+ 1 13255
+ 5 13257
= 13261 8
= 13257 1
* 51 12928
+ 55 13264
* 51 470
+ 217 13266
= 13267 1
+ 1 13264
+ 5 13266
= 13270 8
spec 56 12928 1489
refl 13269
law 13273
subst 13271 13264 12928 13272 13274
+ 1 13266
= 13267 13276
refl 13265
law 13278
subst 13277 55 1 10086 13279
subst 13268 13269 13132 13275 13280
spec 10986 1 10987
spec 10985 12928 13282
subst 13263 13265 13132 13281 13283
refl 13260
law 13285
subst 13262 13255 13132 13284 13286
+ 1 13257
= 13258 13288
refl 13256
law 13290
subst 13289 55 1 10086 13291
subst 13259 13260 13133 13287 13292
spec 10985 13132 13282
subst 13254 13256 13133 13293 13294
refl 13251
law 13296
subst 13253 13246 13133 13295 13297
+ 1 13248
= 13249 13299
refl 13247
law 13301
subst 13300 11692 51 11707 13302
subst 13250 13251 13134 13298 13303
spec 11714 13133 11715
subst 13245 13247 13134 13304 13305
refl 13196
law 13307
subst 13244 13194 13134 13306 13308
subst 13200 13201 13142 13242 13309
spec 9688 1 9689
spec 9687 13134 13311
subst 13140 13196 13142 13310 13312
subst 13140 13142 12943 13193 13313
* 216 12945
* 9684 12948
= 13316 9685
= 12948 1
* 216 216
* 9684 9684
= 13320 1
+ 216 13132
spec 11566 13132 12160
* 1 216
+ 11712 13324
* 51 9684
* 5 9684
+ 13326 13327
= 13328 1
+ 216 13324
+ 9684 13327
= 13331 11565
= 13327 1
+ 52 12928
+ 9516 470
+ 1 470
= 13335 13336
refl 13334
law 13338
subst 13337 52 1 9578 13339
spec 9585 1 9586
subst 13333 13334 13132 13340 13341
refl 13330
law 13343
subst 13332 13324 13132 13342 13344
+ 1 13327
= 13328 13346
= 13326 1
+ 11692 217
= 13349 1
+ 51 55
+ 51 217
= 13352 216
refl 13351
law 13354
subst 13353 55 1 10086 13355
+ 1 217
= 13349 13357
refl 11713
law 13359
subst 13358 11692 51 11707 13360
subst 13350 13351 216 13356 13361
spec 11714 1 11715
subst 13348 11713 216 13362 13363
refl 13325
law 13365
subst 13347 11712 216 13364 13366
subst 13329 13330 13322 13345 13367
spec 9687 216 13311
subst 13321 13325 13322 13368 13369
subst 13321 13322 13134 13323 13370
* 216 193
* 9684 6
= 13373 9685
refl 13372
law 13375
subst 13374 193 216 12183 13376
* 1 6
= 12948 13378
refl 12945
law 13380
subst 13379 193 216 12183 13381
subst 13318 13372 13319 13377 13382
subst 13318 13319 13134 13371 13383
refl 13315
law 13385
subst 13317 12945 13134 13384 13386
* 1 12948
= 12949 13388
refl 12946
law 13390
subst 13389 193 216 12183 13391
subst 13131 13315 13135 13387 13392
subst 13131 13135 12943 13314 13393
refl 12947
law 13395
subst 13130 12946 12943 13394 13396
subst 12952 13112 12953 13129 13397
subst 12952 12953 12944 13111 13398
subst 12951 12947 12944 13399 13396
+ 51 216
+ 51 13132
* 13401 13402
+ 51 9684
+ 51 13136
* 13404 13405
= 13406 1
+ 1 13141
+ 51 13408
+ 13402 13409
+ 5 13143
+ 51 13411
+ 13405 13412
= 13413 1
+ 13132 13409
+ 51 13415
+ 13136 13412
+ 51 13417
= 13418 216
= 13417 1
+ 12928 13409
+ 1 13421
+ 470 13412
+ 5 13423
= 13424 8
= 13423 1
+ 12928 13408
+ 51 13427
+ 470 13411
+ 51 13429
= 13430 216
= 13429 1
spec 13165 13141 13166
subst 13432 13159 12941 13170 13433
refl 13428
law 13435
subst 13431 13427 12941 13434 13436
spec 13001 13408 13008
subst 13426 13428 12969 13437 13438
refl 13422
law 13440
subst 13425 13421 12969 13439 13441
spec 13172 13409 13173
subst 13420 13422 12970 13442 13443
subst 13420 12970 12943 12971 13444
refl 13416
law 13446
subst 13419 13415 12943 13445 13447
+ 13405 1
+ 51 13171
= 13449 13450
spec 11567 13132 11568
spec 13451 13409 13452
subst 13414 13416 12944 13448 13453
* 51 13402
* 216 13402
+ 13455 13456
* 51 13405
* 9684 13405
+ 13458 13459
= 13460 1
+ 13402 13456
+ 13405 13459
= 13463 13449
= 13459 1
+ 1 12937
+ 13402 13466
+ 5 12954
+ 13405 13468
= 13469 1
+ 13132 13466
+ 51 13471
+ 13136 13468
+ 51 13473
= 13474 216
= 13473 1
+ 12928 13466
+ 1 13477
+ 470 13468
+ 5 13479
= 13480 8
spec 13165 12937 13166
refl 13478
law 13483
subst 13481 13477 13141 13482 13484
spec 13172 13466 13173
subst 13476 13478 13408 13485 13486
refl 13472
law 13488
subst 13475 13471 13408 13487 13489
spec 13451 13466 13452
subst 13470 13472 13409 13490 13491
* 1 13402
+ 13455 13493
* 5 13405
+ 13458 13495
= 13496 1
+ 13402 13493
+ 13405 13495
= 13499 13449
= 13495 1
+ 52 13214
+ 9516 13216
= 13503 1
+ 1 13214
+ 5 13216
= 13506 8
refl 13505
law 13508
subst 13507 13214 12937 13223 13509
+ 1 13216
= 13503 13511
refl 13502
law 13513
subst 13512 52 1 9578 13514
subst 13504 13505 13466 13510 13515
spec 9585 13132 9586
subst 13501 13502 13466 13516 13517
refl 13498
law 13519
subst 13500 13493 13466 13518 13520
+ 1 13495
= 13496 13522
= 13458 1
+ 11692 13255
+ 11692 13257
= 13526 1
+ 51 13255
+ 51 13257
= 13529 216
refl 13528
law 13531
subst 13530 13255 13132 13284 13532
= 13526 13288
refl 13525
law 13535
subst 13534 11692 51 11707 13536
subst 13527 13528 13402 13533 13537
spec 11714 13132 11715
subst 13524 13525 13402 13538 13539
refl 13494
law 13541
subst 13523 13455 13402 13540 13542
subst 13497 13498 13467 13521 13543
spec 9687 13402 13311
subst 13465 13494 13467 13544 13545
subst 13465 13467 13409 13492 13546
refl 13462
law 13548
subst 13464 13456 13409 13547 13549
+ 1 13459
= 13460 13551
refl 13457
law 13553
subst 13552 13455 13402 13540 13554
subst 13461 13462 13410 13550 13555
* 13404 1
+ 55 9685
= 13557 13558
spec 9688 216 9689
spec 13559 13402 13560
subst 13407 13457 13410 13556 13561
subst 13407 13410 12944 13454 13562
* 193 1
s 13564
* 13401 13565
* 13404 12934
= 13567 13557
= 12934 1
+ 13132 51
+ 13136 51
= 13571 1
+ 51 12928
+ 1 13573
spec 11018 12928 11020
+ 12928 51
+ 1 13576
+ 470 51
+ 5 13578
= 13579 8
= 12999 13336
spec 15 12928 1489
spec 13581 51 13582
refl 13577
law 13584
subst 13580 13576 13573 13583 13585
spec 13172 51 13173
subst 13572 13577 13574 13586 13587
subst 13572 13574 13402 13575 13588
s 13132
= 1 13571
+ 13132 0
s 13592
+ 13136 0
s 13594
= 13595 193
add0 13132
law 13597
refl 13593
law 13599
subst 13596 13592 13132 13598 13600
addS 13132 0
law 13602
subst 13572 13593 13590 13601 13603
refl 13570
law 13605
subst 13591 13570 13590 13604 13606
= 12934 193
= 12933 1
* 216 1
* 9684 5
= 13611 1
+ 55 12928
+ 217 470
= 13614 13336
refl 13613
law 13616
subst 13615 55 1 10086 13617
spec 9687 1 13311
subst 13612 13613 13132 13618 13619
= 12933 64
refl 13564
law 13622
subst 13621 193 216 12183 13623
subst 13609 13610 13132 13620 13624
refl 13565
law 13626
subst 13608 13564 13132 13625 13627
subst 13569 13590 13570 13607 13628
subst 13569 13570 13402 13589 13629
refl 13566
law 13631
subst 13568 13565 13402 13630 13632
* 1 12934
= 12935 13634
s 193
= 2064 1
+ 216 51
+ 9684 51
= 13639 1
+ 51 12164
+ 51 12132
= 13642 216
refl 13641
law 13644
subst 13643 12164 216 12166 13645
spec 11566 51 12160
subst 13640 13641 13401 13646 13647
s 216
= 1 13639
+ 216 0
s 13651
+ 9684 0
s 13653
= 13654 193
add0 216
law 13656
refl 13652
law 13658
subst 13655 13651 216 13657 13659
addS 216 0
law 13661
subst 13640 13652 13649 13660 13662
refl 13638
law 13664
subst 13650 13638 13649 13663 13665
= 2064 193
refl 13636
law 13668
subst 13667 193 216 12183 13669
subst 13637 13649 13638 13666 13670
subst 13637 13638 13401 13648 13671
* 13636 13565
refl 13673
law 13674
subst 13635 13636 13401 13672 13675
subst 12936 13566 13403 13633 13676
subst 12936 13403 12944 13563 13677
subst 12936 12944 12947 13400 13678
subst 12931 193 5 12932 13679
mp 12924 12925 13680
intro 13681
mp 12921 1489 13682
intro 13683
gen 13684
mp 196 12914 13685
intro 13686
dne 13687
intro 13688
gen 13689
mp 478 12912 13690
intro 13691
spec 198 1 1489
mp 414 1495 1489
subst 1522 1 0 1489 1527
mp 1491 13694 13695
intro 13696
mp 192 13693 13697
intro 13698
gen 13699
mp 469 13692 13700
intro 13701
= 8 249
imp 13703 89
all 13704
imp 13705 89
imp 13706 453
imp 414 13707
all 13708
imp 13709 457
imp 13710 89
imp 13711 89
imp 414 13712
imp 13713 89
imp 13714 89
all 13715
imp 13716 89
imp 465 13717
all 13718
= 8 0
imp 13720 89
all 13721
imp 13722 89
imp 13723 453
imp 414 13724
all 13725
imp 13726 200
imp 13727 89
imp 13728 89
imp 414 13729
imp 13730 89
imp 13731 89
all 13732
imp 13733 89
ind 465
= 59 168
imp 13736 89
all 13737
imp 13738 89
imp 13723 13739
imp 414 13740
all 13741
imp 102 89
imp 13742 13743
imp 13744 89
imp 13745 89
imp 329 13746
imp 13747 89
spec 13732 193 1489
mp 329 1489 12097
= 216 0
imp 13751 89
all 13752
imp 13753 89
spec 181 0 1489
spec 1693 0 1696
mp 414 13756 1489
mp 13723 13757 1489
mp 13754 13755 13758
intro 13759
dne 13760
intro 13761
intro 13762
gen 13763
mp 13742 1489 13764
mp 102 13765 8085
intro 13766
mp 13745 13750 13767
intro 13768
mp 13748 13749 13769
intro 13770
mp 13734 13735 13771
= 8 676
imp 13773 89
all 13774
imp 13775 89
imp 13776 453
imp 414 13777
all 13778
imp 750 89
imp 13779 13780
imp 13781 89
imp 13782 89
imp 414 13783
imp 13784 89
imp 13785 89
all 13786
imp 13787 89
* 5 168
= 216 13789
imp 13790 89
all 13791
imp 13792 89
* 17 249
= 59 13794
imp 13795 89
all 13796
imp 13797 89
imp 13706 13798
imp 414 13799
all 13800
= 113 13789
imp 13802 89
all 13803
imp 13804 89
imp 13805 89
imp 13801 13806
imp 13807 89
imp 13808 89
imp 13793 13809
imp 13810 89
spec 13786 13378 1489
= 216 168
imp 13813 89
all 13814
imp 13815 89
spec 421 1 1489
spec 420 6 13817
mp 414 13818 1489
spec 329 5 1489
mp 13816 13819 13820
mp 13793 1489 13821
= 1 168
imp 13823 89
= 70 112
imp 13825 89
all 13826
imp 13827 89
= 70 148
imp 13829 89
all 13830
imp 13831 89
imp 13828 13832
spec 434 1 1489
spec 433 5 13834
spec 13833 168 13835
imp 494 546
imp 414 13837
spec 13838 1 1489
mp 414 13839 1489
spec 436 17 11399
spec 209 168 8823
mp 13706 13842 1489
mp 13824 13843 1489
mp 357 13841 13844
mp 449 13840 13845
mp 453 13836 13846
mp 13798 1489 13847
intro 13848
= 64 13789
spec 13796 5 1489
= 11520 13794
subst 1522 1 168 1489 1527
* 1 249
= 358 13854
spec 66 168 1489
spec 13855 5 13856
subst 13852 168 1 13853 13857
mp 13850 13851 13858
intro 13859
mp 13798 1489 13860
intro 13861
mp 13824 13849 13862
intro 13863
dne 13864
intro 13865
intro 13866
gen 13867
mp 13801 1489 13868
= 8 13789
imp 13870 89
all 13871
imp 13872 89
spec 7187 1 7188
spec 8988 13378 13874
mp 121 13875 1489
spec 444 1 1489
spec 443 6 13877
mp 13816 13878 13820
mp 13873 13876 13879
mp 13805 13869 13880
intro 13881
mp 13808 13822 13882
intro 13883
mp 13811 13812 13884
intro 13885
intro 13886
mp 121 1489 1489
intro 13888
intro 13889
mp 458 1489 13890
intro 13891
dne 13892
mp 121 13887 13893
intro 13894
mp 456 1489 1489
intro 13896
intro 13897
mp 458 1489 13898
intro 13899
dne 13900
mp 456 13895 13901
intro 13902
mp 459 1489 1489
intro 13904
intro 13905
mp 461 1489 13906
intro 13907
dne 13908
mp 459 13903 13909
intro 13910
mp 461 1489 7350
intro 13912
dne 13913
mp 414 13911 13914
intro 13915
mp 462 13916 1489
mp 13788 1489 13917
intro 13918
gen 13919
mp 464 1489 13920
intro 13921
dne 13922
intro 13923
gen 13924
mp 13719 13772 13925
gen 13926
mp 467 13702 13927
intro 13928
+ 9519 1
= 13930 69
imp 13931 89
all 13932
imp 13933 89
= 25 9519
imp 13935 89
all 13936
imp 13937 89
= 113 10370
imp 13939 89
all 13940
imp 13941 89
+ 10370 1
= 13943 5
imp 13944 89
all 13945
imp 13946 89
imp 13947 121
imp 13942 13948
spec 8989 9516 8990
spec 13949 59 13950
= 5 9516
spec 8830 9516 8831
= 1 9519
refl 9516
law 13955
subst 13954 9516 5 9542 13956
mp 13952 13953 13957
mp 13938 13951 13958
= 13943 148
imp 13960 89
all 13961
imp 13962 89
imp 414 13963
imp 11208 13964
= 147 10381
imp 13966 89
all 13967
imp 13968 89
imp 108 13969
imp 9038 13970
all 13971
= 6917 112
imp 13973 89
all 13974
imp 13975 89
* 262 17
+ 13977 1
= 13978 148
imp 13979 89
all 13980
imp 13981 89
imp 108 13982
imp 13976 13983
all 13984
all 13985
spec 157 5 1489
spec 13986 5 13987
spec 13972 51 13988
spec 13965 1 13989
mp 7385 13990 7387
mp 414 13991 1489
mp 13934 13959 13992
intro 13993
gen 13994
gen 13995
mp 445 13929 13996
intro 13997
+ 12134 1
= 13999 12132
imp 14000 89
all 14001
imp 14002 89
= 10248 18
imp 14004 89
all 14005
imp 14006 89
imp 14007 8986
all 14008
spec 166 5 1489
spec 14009 1 14010
spec 164 51 14011
= 169 12132
imp 14013 89
all 14014
imp 14015 89
= 13999 168
imp 14017 89
all 14018
imp 14019 89
+ 10533 1
= 14021 249
imp 14022 89
all 14023
imp 14024 89
= 14021 5
imp 14026 89
all 14027
imp 14028 89
imp 7446 14029
imp 14025 14030
+ 9697 1
= 14032 17
imp 14033 89
all 14034
imp 14035 89
= 14032 5
imp 14037 89
all 14038
imp 14039 89
imp 108 14040
imp 14036 14041
all 14042
spec 125 12132 1489
spec 14043 6 14044
spec 14031 12164 14045
= 12132 6
imp 12136 14029
spec 110 12132 1489
spec 14048 6 14049
refl 6
law 14051
subst 13823 6 9684 12153 14052
subst 12136 9684 6 14053 12133
mp 14047 14050 14054
mp 14020 14046 14055
= 7 12132
imp 14057 89
all 14058
imp 14059 89
= 780 168
imp 14061 89
all 14062
imp 14063 89
imp 186 7446
imp 14064 14065
spec 7455 193 7456
spec 14066 12164 14067
mp 173 14068 1489
= 193 12164
imp 12163 186
spec 110 193 1489
spec 14071 12164 14072
subst 12167 12164 216 12166 12181
subst 12163 216 12164 14074 12183
mp 14070 14073 14075
mp 14060 14069 14076
mp 14016 14056 14077
mp 14003 14012 14078
intro 14079
gen 14080
gen 14081
mp 438 13998 14082
intro 14083
= 10027 479
imp 14085 89
all 14086
imp 14087 89
* 112 64
= 14089 69
spec 14086 64 1489
* 127 10180
= 14092 1
* 423 5
* 10381 17
= 14095 11520
refl 14094
law 14097
subst 14096 423 17 1489 14098
= 1 14095
spec 10890 1 10891
spec 10416 5 14101
subst 14100 14094 14089 14102 14098
subst 14093 14094 69 14099 14103
mp 14090 14091 14104
intro 14105
mp 14088 1489 14106
intro 14107
gen 14108
mp 426 1489 14109
intro 14110
dne 14111
intro 14112
gen 14113
gen 14114
gen 14115
mp 435 14084 14116
intro 14117
+ 11692 1
= 14119 69
imp 14120 89
all 14121
imp 14122 89
= 216 11692
imp 14124 89
all 14125
imp 14126 89
= 14119 5
imp 14128 89
all 14129
imp 14130 89
imp 14131 414
imp 14127 14132
spec 1694 11692 1695
spec 14133 59 14134
= 51 11692
= 51 1
imp 14137 414
spec 110 51 1489
spec 14138 11692 14139
= 1 11692
refl 11692
law 14142
subst 14141 11692 51 11707 14143
mp 14136 14140 14144
mp 14127 14135 14145
= 14119 148
imp 14147 89
all 14148
imp 14149 89
imp 414 14150
imp 608 14151
= 9057 10381
imp 14153 89
all 14154
imp 14155 89
imp 108 14156
imp 490 14157
all 14158
spec 9072 5 9073
spec 14159 51 14160
spec 14152 1 14161
mp 410 14162 1489
mp 414 14163 1489
mp 14123 14146 14164
intro 14165
intro 14166
gen 14167
gen 14168
mp 422 14118 14169
intro 14170
imp 386 89
all 14172
= 8103 17
imp 14174 89
all 14175
imp 14176 89
imp 14177 89
imp 731 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
* 193 5
spec 370 14184 1489
spec 14183 17 14185
imp 739 89
all 14187
imp 14188 89
spec 14187 1 1489
imp 8110 739
* 511 1
+ 14192 5
= 14193 627
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
imp 7046 14198
imp 14199 89
imp 14200 7421
all 14201
= 379 634
imp 14203 89
all 14204
imp 14205 89
imp 14206 89
imp 377 14207
imp 14208 89
= 634 388
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 377 14214
imp 14215 89
imp 14209 14216
all 14217
all 14218
spec 399 112 1489
spec 14219 17 14220
spec 14202 5 14221
spec 14191 1 14222
mp 386 14223 1489
mp 395 14190 14224
intro 14225
mp 14189 1489 14226
intro 14227
gen 14228
mp 14173 14186 14229
intro 14230
dne 14231
gen 14232
gen 14233
gen 14234
mp 406 14171 14235
intro 14236
mp 385 1489 8237
intro 14238
dne 14239
mp 377 1489 14240
mp 383 1489 1489
intro 14242
intro 14243
mp 385 1489 14244
intro 14245
dne 14246
spec 266 1 1489
= 1 8250
subst 14249 379 127 1489 8258
subst 4209 379 388 8259 14250
mp 389 14248 14251
intro 14252
mp 268 1489 14253
intro 14254
gen 14255
mp 382 14247 14256
intro 14257
dne 14258
mp 392 14241 14259
intro 14260
intro 14261
gen 14262
gen 14263
gen 14264
gen 14265
mp 400 14237 14266
intro 14267
= 359 168
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 357 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
imp 369 14278
all 14279
= 7 168
imp 14281 89
all 14282
imp 14283 89
+ 12915 5
= 14285 0
imp 14286 89
all 14287
imp 14288 89
imp 14289 89
imp 14284 14290
imp 14291 89
imp 14292 89
all 14293
imp 14294 89
ind 369
+ 58 0
= 14297 0
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
imp 329 14302
imp 14303 89
spec 14293 0 1489
* 193 0
+ 14306 0
= 14307 0
spec 14299 0 1489
* 6 0
+ 14310 0
= 14311 1
mul0 193
law 14313
add0 14306
law 14315
subst 14312 14306 0 14314 14316
mp 14308 14309 14317
intro 14318
mp 14301 13750 14319
intro 14320
mp 14304 14305 14321
intro 14322
mp 14295 14296 14323
+ 686 5
= 14325 249
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 11186 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
mp 363 1489 1489
intro 14336
intro 14337
mp 365 1489 14338
intro 14339
dne 14340
+ 8294 5
= 14342 676
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
imp 11277 14347
imp 14348 89
imp 14349 89
all 14350
imp 14351 89
= 6 249
imp 14353 89
+ 3988 1
= 14355 676
imp 14356 89
all 14357
imp 14358 89
+ 686 168
= 14360 249
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 14359 14365
imp 14366 89
spec 14350 6 1489
imp 12131 89
= 251 5
imp 14370 89
all 14371
imp 14372 89
imp 14369 14373
imp 7446 14374
spec 210 6 1489
spec 14375 249 14376
mp 7393 14377 1489
mp 14354 14378 1489
mp 14359 1489 14379
+ 358 6
= 14381 168
spec 14362 1 1489
+ 683 168
= 14384 1
s 359
s 8280
= 14387 193
refl 14386
law 14389
subst 14388 359 17 1489 14390
addS 358 5
law 14392
subst 14385 14386 168 14391 14393
mp 14382 14383 14394
intro 14395
mp 14364 14380 14396
intro 14397
mp 14367 14368 14398
intro 14399
mp 14352 1489 14400
intro 14401
+ 686 0
= 14403 249
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 9046 14408
imp 14409 89
spec 14350 0 1489
spec 329 112 1489
mp 9046 1489 14412
* 249 193
+ 14414 0
= 14415 168
spec 14405 193 1489
+ 8716 0
= 14418 1
+ 358 249
= 8561 1
+ 64 1
+ 64 168
= 14422 14423
= 1 676
subst 13823 6 249 1489 14052
refl 249
law 14427
subst 14425 249 6 14426 14428
+ 58 6
refl 14430
law 14431
subst 14424 6 249 14429 14432
subst 14421 14381 168 14394 14433
mulS 249 1
law 14435
add0 14414
law 14437
subst 14419 14414 14420 14436 14438
subst 14419 14420 168 14434 14439
mp 14416 14417 14440
intro 14441
mp 14407 14413 14442
intro 14443
mp 14410 14411 14444
intro 14445
mp 14352 1489 14446
intro 14447
mp 14354 14402 14448
intro 14449
dne 14450
mp 14352 1489 14451
intro 14452
gen 14453
mp 362 14341 14454
intro 14455
dne 14456
intro 14457
mp 365 1489 8452
intro 14459
dne 14460
mp 357 14458 14461
mp 14335 1489 14462
intro 14463
gen 14464
mp 368 1489 14465
intro 14466
dne 14467
intro 14468
gen 14469
mp 14280 14324 14470
gen 14471
mp 371 14268 14472
intro 14473
s 232
s 14475
= 14476 224
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 222 14481
imp 14482 89
= 14476 241
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
imp 239 14488
imp 14489 89
= 14476 264
imp 14491 89
all 14492
imp 14493 89
imp 14494 89
imp 261 14495
imp 14496 89
= 14476 279
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 277 14502
imp 14503 89
= 14476 297
imp 14505 89
all 14506
imp 14507 89
imp 14508 89
imp 295 14509
imp 14510 89
imp 14504 14511
imp 14497 14512
imp 334 14513
all 14514
all 14515
all 14516
imp 14490 89
imp 14517 14518
imp 14519 89
imp 14520 89
imp 14490 14521
imp 14522 89
imp 14523 89
imp 14483 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
spec 351 14476 1489
s 11692
= 216 14531
imp 14532 89
all 14533
imp 14534 89
* 1 14531
+ 14536 0
= 14476 14537
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 14535 14542
imp 14543 89
* 232 51
s 14545
= 233 14546
imp 14547 89
all 14548
imp 14549 89
* 1 14546
+ 14551 51
= 14476 14552
imp 14553 89
all 14554
imp 14555 89
imp 14556 89
imp 14550 14557
imp 14558 89
* 249 51
s 14560
= 169 14561
imp 14562 89
all 14563
imp 14564 89
* 1 14561
+ 14566 17
= 14476 14567
imp 14568 89
all 14569
imp 14570 89
imp 14571 89
imp 14565 14572
imp 14573 89
* 250 51
s 14575
= 7 14576
imp 14577 89
all 14578
imp 14579 89
* 1 14576
+ 14581 5
= 14476 14582
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
imp 14580 14587
imp 14588 89
* 289 51
s 14590
= 288 14591
imp 14592 89
all 14593
imp 14594 89
* 1 14591
+ 14596 18
= 14476 14597
imp 14598 89
all 14599
imp 14600 89
imp 14601 89
imp 14595 14602
imp 14603 89
imp 14589 14604
imp 14574 14605
imp 334 14606
all 14607
all 14608
all 14609
imp 14559 89
imp 14610 14611
imp 14612 89
imp 14613 89
imp 14559 14614
imp 14615 89
imp 14616 89
imp 14544 14617
imp 14618 89
spec 14527 51 1489
+ 51 51
= 14621 14531
spec 14533 51 1489
= 1 14531
= 14531 1
= 1 14621
= 14621 1
+ 51 0
s 14628
= 14629 193
add0 51
law 14631
refl 14629
law 14633
subst 14630 14628 51 14632 14634
addS 51 0
law 14636
subst 14627 14629 232 14635 14637
refl 14621
law 14639
subst 14626 14621 232 14638 14640
= 14531 193
refl 14531
law 14643
subst 14642 11692 51 11707 14644
subst 14625 232 14621 14641 14645
subst 14624 14531 14621 14646 14644
mp 14622 14623 14647
intro 14648
mp 14535 1489 14649
* 232 14531
+ 14651 0
= 14476 14652
spec 14539 232 1489
= 14476 1
+ 51 14621
+ 51 14656
= 1 14652
= 14652 1
+ 14657 0
add0 14657
law 14661
= 14652 12169
= 14651 1
* 14621 14621
= 14665 1
+ 14621 14621
+ 14621 1
= 14668 13401
spec 11567 51 11568
spec 14669 14621 14670
* 51 14621
+ 14672 14672
= 14673 1
+ 14621 14672
= 14675 14668
= 14672 1
+ 11692 11692
= 14678 1
+ 51 11692
= 14680 216
refl 14680
law 14682
subst 14681 11692 51 11707 14683
+ 1 11692
= 14678 14685
refl 14678
law 14687
subst 14686 11692 51 11707 14688
subst 14679 14680 14621 14684 14689
spec 11714 51 11715
subst 14677 14678 14621 14690 14691
refl 14675
law 14693
subst 14676 14672 14621 14692 14694
+ 1 14672
= 14673 14696
refl 14673
law 14698
subst 14697 14672 14621 14692 14699
subst 14674 14675 14667 14695 14700
* 14621 1
+ 55 55
= 14702 14703
spec 9688 51 9689
spec 14704 14621 14705
subst 14666 14673 14667 14701 14706
subst 14666 14667 14657 14671 14707
* 14621 14531
= 14709 14702
refl 14709
law 14711
subst 14710 14531 14621 14646 14712
= 14651 14536
refl 14651
law 14715
subst 14714 232 14621 14641 14716
subst 14664 14709 14665 14713 14717
subst 14664 14665 14657 14708 14718
refl 14652
law 14720
subst 14663 14651 14657 14719 14721
subst 14659 14660 14657 14662 14722
subst 14658 14652 14657 14723 14721
+ 14656 51
= 14725 1
+ 14621 51
+ 51 14727
= 14728 216
spec 14669 51 14670
refl 14728
law 14731
subst 14729 14727 14656 14730 14732
+ 14656 1
+ 51 14668
= 14734 14735
spec 11567 14621 11568
spec 14736 51 14737
subst 14726 14728 14657 14733 14738
s 14656
= 1 14725
+ 14656 0
s 14742
= 14743 193
add0 14656
law 14745
refl 14743
law 14747
subst 14744 14742 14656 14746 14748
addS 14656 0
law 14750
subst 14726 14743 14740 14749 14751
refl 14725
law 14753
subst 14741 14725 14740 14752 14754
= 14476 193
= 14475 1
s 14621
= 1 14727
= 14727 1
+ 14621 0
s 14761
= 14762 193
add0 14621
law 14764
refl 14762
law 14766
subst 14763 14761 14621 14765 14767
addS 14621 0
law 14769
subst 14760 14762 14758 14768 14770
refl 14727
law 14772
subst 14759 14727 14758 14771 14773
= 14475 193
refl 14475
law 14776
subst 14775 232 14621 14641 14777
subst 14757 14758 14727 14774 14778
subst 14757 14727 14656 14730 14779
refl 14476
law 14781
subst 14756 14475 14656 14780 14782
subst 14655 14740 14725 14755 14783
subst 14655 14725 14657 14739 14784
subst 14655 14657 14652 14724 14785
mp 14653 14654 14786
intro 14787
mp 14541 14650 14788
intro 14789
mp 14544 1489 14790
+ 232 51
= 14792 14546
spec 14548 51 1489
= 14792 1
= 1 14546
= 14546 1
= 14546 193
= 14545 1
* 14621 51
= 14800 1
spec 14704 51 14705
subst 14801 14678 14621 14690 14802
= 14545 52
refl 14545
law 14805
subst 14804 232 14621 14641 14806
subst 14799 14800 14621 14803 14807
refl 14546
law 14809
subst 14798 14545 14621 14808 14810
subst 14797 14758 14727 14774 14811
subst 14797 14727 14656 14730 14812
subst 14796 14546 14656 14813 14810
= 14792 12164
refl 14792
law 14816
subst 14815 232 14621 14641 14817
subst 14795 14727 14656 14730 14818
subst 14795 14656 14546 14814 14819
mp 14793 14794 14820
intro 14821
mp 14550 1489 14822
* 51 14546
+ 14824 51
= 14476 14825
spec 14554 51 1489
= 1 14825
= 14825 1
= 14825 12164
= 14824 1
* 51 14656
= 14832 1
+ 11692 14672
= 14834 1
+ 51 14672
= 14836 216
refl 14836
law 14838
subst 14837 14672 14621 14692 14839
= 14834 14696
refl 14834
law 14842
subst 14841 11692 51 11707 14843
subst 14835 14836 14656 14840 14844
spec 11714 14621 11715
subst 14833 14834 14656 14845 14846
= 14824 55
refl 14824
law 14849
subst 14848 14546 14656 14813 14850
subst 14831 14832 14656 14847 14851
refl 14825
law 14853
subst 14830 14824 14656 14852 14854
subst 14829 14725 14657 14739 14855
subst 14828 14825 14657 14856 14854
subst 14655 14657 14825 14857 14785
mp 14826 14827 14858
intro 14859
mp 14556 14823 14860
intro 14861
mp 14559 1489 14862
= 251 249
imp 14864 89
all 14865
imp 14866 89
spec 181 168 1489
= 3790 51
imp 14869 89
all 14870
imp 14871 89
imp 414 3974
imp 14872 14873
spec 3987 51 3989
spec 14874 168 14875
mp 334 14876 1489
mp 9042 14877 9077
mp 14867 14868 14878
intro 14879
dne 14880
intro 14881
intro 14882
intro 14883
gen 14884
gen 14885
gen 14886
mp 14610 1489 14887
mp 14559 14888 14862
intro 14889
mp 14613 14863 14890
intro 14891
mp 14616 14791 14892
intro 14893
mp 14619 14620 14894
intro 14895
mp 14529 14530 14896
intro 14897
mp 353 14474 14898
intro 14899
imp 97 329
spec 175 0 1489
spec 14901 1 14902
mp 97 14903 2129
gen 14904
mp 330 14900 14905
intro 14906
imp 255 14513
all 14908
all 14909
all 14910
imp 14483 89
imp 14911 14912
imp 14913 89
imp 14914 89
imp 14490 14915
imp 14916 89
imp 14917 89
imp 14483 14918
imp 14919 89
imp 14920 89
all 14921
imp 14922 89
spec 323 14476 1489
imp 255 14606
all 14925
all 14926
all 14927
imp 14544 89
imp 14928 14929
imp 14930 89
imp 14931 89
imp 14559 14932
imp 14933 89
imp 14934 89
imp 14544 14935
imp 14936 89
spec 14921 51 1489
= 2 249
imp 14939 89
all 14940
imp 14941 89
= 3790 0
imp 14943 89
all 14944
imp 14945 89
imp 97 3974
imp 14946 14947
spec 3987 0 3989
spec 14948 168 14949
mp 255 14950 1489
spec 97 168 1489
mp 14942 14951 14952
mp 14867 14868 14953
intro 14954
dne 14955
intro 14956
intro 14957
intro 14958
gen 14959
gen 14960
gen 14961
mp 14928 1489 14962
mp 14544 14963 14790
intro 14964
mp 14931 14863 14965
intro 14966
mp 14934 14791 14967
intro 14968
mp 14937 14938 14969
intro 14970
mp 14923 14924 14971
intro 14972
mp 325 14907 14973
intro 14974
spec 7455 1 7456
spec 11163 5 14976
spec 7815 1 7816
mp 108 14978 1489
mp 187 14979 1489
mp 186 14977 14980
mp 204 14981 1489
mp 7437 7438 14982
intro 14983
dne 14984
intro 14985
intro 14986
gen 14987
gen 14988
mp 215 14975 14989
intro 14990
mp 192 13693 1489
= 677 112
imp 14993 89
all 14994
imp 14995 89
spec 14994 1 1489
+ 676 5
= 14998 1
= 1 133
refl 135
law 15001
subst 15000 135 17 1489 15002
subst 1844 17 135 15003 2072
= 14998 128
+ 51 1843
+ 112 193
+ 127 6
= 1 15008
= 15008 1
+ 112 216
+ 127 9684
= 15012 1
+ 51 113
+ 51 1841
= 15015 216
refl 15014
law 15017
subst 15016 113 1843 2077 15018
+ 127 216
+ 51 128
= 15020 15021
spec 9932 51 9933
spec 15022 1 15023
subst 15013 15014 15006 15019 15024
= 15008 128
refl 15007
law 15027
subst 15026 193 216 12183 15028
subst 15010 15011 15006 15025 15029
subst 15009 15007 15006 15030 15028
+ 10325 1
+ 9665 5
= 15033 1
+ 9665 1
= 15035 15021
spec 11567 112 11568
spec 15036 1 15037
subst 15034 15014 15006 15019 15038
= 14998 13
refl 780
law 15041
subst 15040 249 10325 10551 15042
subst 14999 15032 15006 15039 15043
subst 14999 15006 15007 15031 15044
subst 15005 193 5 12932 15045
subst 14999 135 17 15004 15046
mp 11158 14997 15047
intro 15048
mp 14996 1489 15049
intro 15050
gen 15051
mp 196 14992 15052
intro 15053
dne 15054
mp 11161 1489 15055
intro 15056
= 112 113
= 1 10537
refl 12139
law 15060
subst 15059 12139 17 12549 15061
subst 15058 0 1 13695 15062
subst 3356 25 5 1489 15063
mp 37 1489 15064
intro 15065
dne 15066
mp 11161 1489 15067
intro 15068
mp 192 15057 15069
intro 15070
dne 15071
mp 11161 1489 15072
intro 15073
gen 15074
mp 107 1489 15075
intro 15076
dne 15077
intro 15078
intro 15079
gen 15080
gen 15081
mp 211 14991 15082
intro 15083
imp 186 89
= 8 168
imp 15086 89
all 15087
imp 15088 89
imp 15085 15089
all 15090
imp 206 15091
all 15092
imp 97 89
imp 15094 13723
all 15095
ind 206
mp 97 1489 2129
intro 15098
dne 15099
intro 15100
gen 15101
mp 15096 15097 15102
= 25 249
imp 15104 89
all 15105
imp 15106 89
spec 175 1 1489
spec 174 17 15108
imp 13780 494
spec 15110 1 1489
imp 750 6150
spec 175 17 1489
spec 15112 1 15113
mp 121 15114 1489
subst 6070 193 5 12932 15115
mp 11161 1489 15116
intro 15117
mp 457 15111 15118
mp 449 15109 15119
subst 13776 193 5 12932 15120
mp 15107 1489 15121
intro 15122
gen 15123
mp 196 14992 15124
intro 15125
dne 15126
mp 15089 1489 15127
intro 15128
spec 97 6 1489
subst 13706 0 1 13695 15130
mp 15089 1489 15131
intro 15132
mp 192 15129 15133
intro 15134
dne 15135
intro 15136
gen 15137
intro 15138
gen 15139
mp 15093 15103 15140
mp 207 15084 15141
intro 15142
= 193 0
imp 15144 89
= 6 193
imp 15146 89
all 15147
imp 15148 89
imp 15145 15149
imp 198 15150
all 15151
= 0 0
imp 15153 89
= 0 193
imp 15155 89
all 15156
imp 15157 89
imp 15154 15158
ind 198
mp 15153 1489 1514
intro 15161
dne 15162
intro 15163
mp 15159 15160 15164
= 193 193
spec 15147 1 1489
refl 193
law 15168
mp 15166 15167 15169
intro 15170
intro 15171
intro 15172
gen 15173
mp 15152 15165 15174
mp 199 15143 15175
intro 15176
mp 186 14977 1489
spec 110 1 1489
spec 109 5 15179
subst 2095 5 1 1489 2127
mp 1522 15180 15181
mp 204 15178 15182
mp 7437 7438 15183
intro 15184
intro 15185
gen 15186
gen 15187
mp 190 15177 15188
intro 15189
nz 1
law 15191
+ 5 193
= 15193 12137
+ 1 6
= 15195 12169
= 6 0
imp 15196 15197
+ 1 168
= 15199 13
= 168 5
imp 15200 15201
all 15202
spec 46 193 1489
spec 15203 0 15204
spec 15198 5 15205
+ 17 6
= 15207 1
= 1 12139
refl 12137
law 15210
subst 15209 12137 5 12143 15211
subst 12115 5 12137 15212 1489
+ 17 9684
= 15214 1
+ 17 216
= 15216 12125
spec 9775 51 9776
spec 15217 1 15218
subst 15215 11017 12112 12123 15219
= 15207 25
refl 15193
law 15222
subst 15221 193 216 12183 15223
subst 15208 11016 12112 15220 15224
subst 15208 12112 7 12158 15225
subst 15208 7 12137 15213 15226
mp 15194 15206 15227
mp 15144 15192 15228
mp 89 1489 15229
intro 15230
gen 15231
mp 179 1489 15232
intro 15233
dne 15234
intro 15235
gen 15236
mp 182 15190 15237
intro 15238
spec 14062 1 1489
+ 249 5
= 15241 193
= 1 135
refl 25
law 15244
subst 15243 25 5 1489 15245
subst 2095 5 25 15246 2127
= 15241 1
+ 51 42
s 25
= 1 3825
= 3825 1
+ 42 51
+ 5 112
+ 15254 51
= 15255 1
+ 1 12116
spec 11018 17 11020
+ 1 12134
+ 5 10533
= 15260 8
refl 15259
law 15262
subst 15261 12134 12116 12544 15263
+ 15254 1
= 15265 9773
spec 22 17 9466
spec 15266 51 15267
subst 15256 15259 15257 15264 15268
subst 15256 15257 15249 15258 15269
s 42
= 1 15255
+ 42 0
s 15273
+ 15254 0
s 15275
= 15276 193
add0 42
law 15278
refl 15274
law 15280
subst 15277 15273 42 15279 15281
addS 42 0
law 15283
subst 15256 15274 15271 15282 15284
refl 15253
law 15286
subst 15272 15253 15271 15285 15287
= 3825 193
spec 7194 1 7195
refl 15250
law 15291
subst 15289 25 42 15290 15292
subst 15252 15271 15253 15288 15293
subst 15252 15253 15249 15270 15294
subst 15251 15250 15249 15295 15292
+ 10325 5
= 15297 1
+ 51 135
= 15299 216
refl 12125
law 15301
subst 15300 25 42 15290 15302
= 15032 15014
spec 11567 17 11568
spec 15304 1 15305
subst 15298 12125 15249 15303 15306
= 15241 13
refl 169
law 15309
subst 15308 168 12116 12559 15310
subst 15248 12124 15249 15307 15311
subst 15248 15249 15250 15296 15312
subst 15242 25 5 15247 15313
mp 170 15240 15314
intro 15315
mp 14064 1489 15316
intro 15317
gen 15318
mp 107 1489 15319
intro 15320
dne 15321
intro 15322
gen 15323
gen 15324
mp 176 15239 15325
intro 15326
+ 113 5
= 15328 18
= 10248 113
= 1841 112
imp 15330 15331
= 6866 8
= 6865 5
imp 15333 15334
all 15335
spec 40 113 1489
spec 15336 17 15337
spec 15332 5 15338
+ 1841 17
= 15340 1
+ 1 15254
+ 133 5
= 1 15343
= 15343 1
+ 17 127
+ 15346 5
= 15347 1
+ 5 1843
spec 32 112 9791
+ 17 1841
= 15351 25
refl 9773
law 15353
subst 15352 113 1843 2077 15354
+ 15346 1
+ 17 128
= 15356 15357
spec 9423 112 9424
spec 15358 1 15359
subst 15348 9773 15349 15355 15360
subst 15348 15349 15342 15350 15361
= 15343 13
spec 2075 5 2076
refl 159
law 15365
subst 15363 135 15254 15364 15366
subst 15345 15265 15342 15362 15367
subst 15344 159 15342 15368 15366
+ 1843 5
+ 1955 17
= 15371 1
+ 1 135
+ 5 133
= 15374 8
refl 15373
law 15376
subst 15375 135 15254 15364 15377
+ 1955 1
= 15379 9941
spec 22 112 9466
spec 15380 5 15381
subst 15372 15373 15342 15378 15382
= 15340 42
refl 15328
law 15385
subst 15384 113 1843 2077 15386
subst 15341 15370 15342 15383 15387
subst 15341 15342 159 15369 15388
subst 15341 159 18 1489 15389
mp 15329 15339 15390
mp 114 1840 15391
intro 15392
mp 132 1489 15393
intro 15394
gen 15395
mp 162 1489 15396
intro 15397
dne 15398
intro 15399
gen 15400
gen 15401
gen 15402
mp 167 15327 15403
intro 15404
* 262 112
+ 15406 1
= 15407 146
imp 15408 89
all 15409
imp 15410 89
* 627 127
+ 15412 1
= 15413 15406
imp 15414 89
all 15415
imp 15416 89
+ 10156 10027
+ 15406 15418
= 15419 146
spec 15415 15418 1489
+ 10181 64
+ 15412 15422
= 15423 10674
= 1 9306
refl 590
law 15426
subst 15425 590 127 1489 15427
subst 3056 127 590 15428 3058
* 9306 5
+ 10181 15430
+ 15412 15431
* 9306 1
= 15432 15433
= 1 1841
refl 113
law 15436
subst 15435 113 17 1489 15437
subst 1844 17 113 15438 2072
= 15432 1
+ 10156 10296
+ 9347 15441
+ 64 15442
* 590 113
* 9306 1841
= 1 15445
= 15445 1
+ 5 262
* 15448 1843
+ 17 627
* 15450 1955
= 15451 1
+ 64 10156
+ 9347 10296
+ 15453 15454
+ 10180 10181
* 127 627
+ 9366 15457
+ 15456 15458
= 15459 1
+ 10156 15454
+ 64 15461
+ 10181 15458
+ 10180 15463
= 15464 10199
+ 10181 9393
+ 9366 11552
= 15466 15467
spec 12603 9347 12604
spec 15468 10296 15469
refl 15462
law 15471
subst 15465 15461 15442 15470 15472
+ 15456 1
+ 10180 11552
= 15474 15475
spec 10316 10156 10317
spec 15476 15454 15477
subst 15460 15462 15443 15473 15478
* 5 1843
* 262 1843
+ 15480 15481
* 17 1955
* 627 1955
+ 15483 15484
= 15485 1
+ 15453 15481
+ 15456 15484
= 15488 15474
= 15484 1
+ 9681 15406
+ 10000 15412
= 15492 1
+ 9347 15406
+ 9366 15412
= 15495 9393
spec 10007 112 10008
refl 15494
law 15498
subst 15496 15406 10296 15497 15499
+ 1 15412
= 15492 15501
refl 15491
law 15503
subst 15502 9681 9347 10009 15504
subst 15493 15494 15454 15500 15505
* 627 8
+ 10000 10006
= 15507 15508
* 634 8
* 634 5
+ 15511 12747
= 15510 15512
all 15513
spec 74 262 1489
spec 15514 1 15515
spec 15509 112 15516
subst 15490 15491 15454 15506 15517
refl 15487
law 15519
subst 15489 15481 15454 15518 15520
+ 1 15484
= 15485 15522
= 15483 1
+ 59 10156
+ 69 10181
= 15526 12423
refl 15525
law 15528
subst 15527 59 64 11612 15529
spec 9533 1 9534
spec 72 112 15531
subst 15524 15525 15453 15530 15532
refl 15482
law 15534
subst 15523 15480 15453 15533 15535
subst 15486 15487 15455 15521 15536
* 15450 1
+ 70 10006
= 15538 15539
* 135 1
+ 423 59
= 15541 15542
all 15543
spec 80 5 1489
spec 15544 262 15545
spec 15540 1843 15546
subst 15452 15482 15455 15537 15547
subst 15452 15455 15443 15479 15548
* 15448 113
* 15450 1841
= 15551 15538
refl 15550
law 15553
subst 15552 113 1843 2077 15554
* 1 1841
= 15445 15556
spec 9627 5 9628
refl 15444
law 15559
subst 15557 590 15448 15558 15560
subst 15447 15550 15449 15555 15561
subst 15447 15449 15443 15549 15562
subst 15446 15444 15443 15563 15560
+ 9347 10156
+ 64 15565
+ 10296 15566
+ 9366 10181
+ 10180 15568
+ 15457 15569
= 15570 1
+ 10296 15565
+ 64 15572
+ 15457 15568
+ 10180 15574
= 15575 10199
= 15574 1
+ 10296 10156
+ 9347 15578
+ 15457 10181
+ 9366 15580
= 15581 9393
+ 15457 1
+ 1 15457
= 15583 15584
spec 15 10296 1489
spec 15585 10156 15586
refl 15579
law 15588
subst 15582 15578 15441 15587 15589
+ 15457 9393
+ 9366 15583
= 15591 15592
* 262 634
+ 15594 8
+ 15594 1
+ 5 15596
= 15595 15597
all 15598
spec 34 10296 1489
spec 15599 9347 15600
spec 15593 10156 15601
subst 15577 15579 15442 15590 15602
refl 15573
law 15604
subst 15576 15572 15442 15603 15605
+ 15457 10199
+ 10180 15583
= 15607 15608
spec 15599 64 15600
spec 15609 15565 15610
subst 15571 15573 15443 15606 15611
* 590 1
+ 10156 15613
+ 10296 15614
+ 15457 15431
= 15616 15583
= 15431 1
+ 64 9347
+ 10156 15619
+ 10180 9366
+ 10181 15621
= 15622 1
+ 10156 9347
+ 64 15624
+ 10181 9366
+ 10180 15626
= 15627 10199
spec 12424 9347 12425
refl 15625
law 15630
subst 15628 15624 15565 15629 15631
+ 10181 10199
= 15633 15475
spec 12603 64 12604
spec 15634 9347 15635
subst 15623 15625 15566 15632 15636
= 15431 11552
= 15430 1
* 15448 1
* 15450 5
= 15641 1
+ 59 9681
+ 69 10000
= 15644 1
+ 64 9681
+ 10180 10000
= 15647 10199
refl 15646
law 15649
subst 15648 9681 9347 10009 15650
= 15644 10013
refl 15643
law 15653
subst 15652 59 64 11612 15654
subst 15645 15646 15619 15651 15655
spec 15540 1 15546
subst 15642 15643 15619 15656 15657
= 15430 64
refl 15613
law 15660
subst 15659 590 15448 15558 15661
subst 15639 15640 15619 15658 15662
refl 15614
law 15664
subst 15638 15613 15619 15663 15665
subst 15618 15620 15566 15637 15666
refl 15615
law 15668
subst 15617 15614 15566 15667 15669
+ 1 15431
= 15432 15671
+ 15406 15614
refl 15673
law 15674
subst 15672 15406 10296 15497 15675
subst 15440 15615 15567 15670 15676
subst 15440 15567 15443 15612 15677
subst 15440 15443 15444 15564 15678
subst 15434 113 17 15439 15679
subst 15424 590 127 15429 15680
mp 15420 15421 15681
intro 15682
mp 15417 1489 15683
intro 15684
gen 15685
mp 116 1489 15686
intro 15687
dne 15688
mp 15411 1489 15689
intro 15690
gen 15691
mp 131 1489 15692
intro 15693
dne 15694
intro 15695
intro 15696
gen 15697
gen 15698
gen 15699
gen 15700
mp 158 15405 15701
intro 15702
+ 262 112
+ 15704 1
= 15705 133
imp 15706 89
all 15707
imp 15708 89
+ 627 127
+ 15710 1
= 15711 15704
imp 15712 89
all 15713
imp 15714 89
+ 15704 8
= 15716 133
spec 15713 8 1489
+ 15710 18
= 15719 1843
+ 9306 1
= 15719 15721
= 15719 1
+ 5 2608
+ 1 15724
+ 590 113
+ 9306 1841
= 1 15727
= 15727 1
+ 15448 1843
+ 15450 1955
= 15731 1
+ 1 2608
+ 5 15733
spec 32 2608 9791
+ 262 1843
+ 5 15736
+ 627 1955
+ 17 15738
= 15739 25
= 15738 1
+ 1 15704
+ 5 15710
= 15743 8
spec 9627 112 9628
refl 15742
law 15746
subst 15744 15704 2608 15745 15747
+ 627 8
+ 5 6929
= 15749 15750
+ 634 8
+ 5 6944
= 15752 15753
all 15754
spec 34 262 1489
spec 15755 1 15756
spec 15751 112 15757
subst 15741 15742 15733 15748 15758
refl 15737
law 15760
subst 15740 15736 15733 15759 15761
+ 15450 1
+ 17 6929
= 15763 15764
spec 9423 262 9424
spec 15765 1843 15766
subst 15732 15737 15734 15762 15767
subst 15732 15734 15725 15735 15768
+ 15448 113
+ 15450 1841
= 15771 15763
refl 15770
law 15773
subst 15772 113 1843 2077 15774
+ 1 1841
= 15727 15776
refl 15726
law 15778
subst 15777 590 15448 15558 15779
subst 15729 15770 15730 15775 15780
subst 15729 15730 15725 15769 15781
subst 15728 15726 15725 15782 15779
+ 2608 13
+ 127 627
+ 15785 6184
= 15786 1
+ 1 15448
+ 112 15788
+ 5 15450
+ 127 15790
= 15791 1
+ 112 15448
+ 1 15793
+ 127 15450
+ 5 15795
= 15796 8
+ 127 25
= 15798 15357
spec 9932 5 9933
spec 15799 262 15800
refl 15794
law 15802
subst 15797 15793 15724 15801 15803
spec 9942 15448 9943
subst 15792 15794 15725 15804 15805
+ 262 13
+ 112 15807
+ 627 6184
+ 127 15809
= 15810 128
= 15809 1
+ 1 590
+ 5 9306
= 15814 8
refl 15813
law 15816
subst 15815 590 15448 15558 15817
spec 15751 5 15757
subst 15812 15813 15788 15818 15819
refl 15808
law 15821
subst 15811 15807 15788 15820 15822
+ 15785 1
+ 127 6929
= 15824 15825
+ 590 1
= 15827 9929
all 15828
spec 23 112 1489
spec 15829 262 15830
spec 15826 13 15831
subst 15787 15808 15789 15823 15832
subst 15787 15789 15725 15806 15833
+ 2608 8
+ 15785 18
= 15836 15824
refl 15835
law 15838
subst 15837 8 13 9733 15839
+ 1 18
= 15719 15841
refl 15716
law 15843
subst 15842 15704 2608 15745 15844
subst 15723 15835 15784 15840 15845
subst 15723 15784 15725 15834 15846
subst 15723 15725 15726 15783 15847
subst 15722 113 17 15439 15848
subst 15720 590 127 15429 15849
mp 15717 15718 15850
intro 15851
mp 15715 1489 15852
intro 15853
gen 15854
mp 116 1489 15855
intro 15856
dne 15857
mp 15709 1489 15858
intro 15859
gen 15860
mp 131 1489 15861
intro 15862
dne 15863
intro 15864
intro 15865
gen 15866
gen 15867
gen 15868
gen 15869
mp 145 15703 15870
intro 15871
= 9940 17
spec 13974 8 1489
+ 262 18
= 15875 1
= 15875 13
= 1 6865
subst 15878 1841 112 1489 7005
subst 3061 112 1841 15879 3299
+ 1 1955
+ 6865 5
= 1 15882
= 15882 1
+ 7191 5
= 15885 1
+ 5 2074
spec 32 127 9791
+ 17 590
= 15889 25
spec 9698 1 9699
refl 9941
law 15892
subst 15890 128 2074 15891 15893
+ 7191 1
+ 17 6917
= 15895 15896
spec 9423 127 9424
spec 15897 1 15898
subst 15886 9941 15887 15894 15899
subst 15886 15887 15881 15888 15900
= 15882 13
spec 9698 5 9699
refl 10248
law 15904
subst 15902 1841 1955 15903 15905
subst 15884 15379 15881 15901 15906
subst 15883 10248 15881 15907 15905
+ 127 13
+ 262 6184
= 15910 1
+ 5 6865
= 15912 8
refl 15776
law 15914
subst 15913 1841 1955 15903 15915
all 15751
spec 34 127 1489
spec 15917 1 15918
spec 9931 5 15919
subst 15911 15776 15881 15916 15920
= 15875 6917
refl 9940
law 15923
subst 15922 8 13 9733 15924
subst 15876 15909 15881 15921 15925
subst 15876 15881 10248 15908 15926
subst 15877 1841 112 15880 15927
subst 15876 113 17 15439 15928
mp 15873 15874 15929
intro 15930
mp 13976 1489 15931
intro 15932
gen 15933
mp 116 1489 15934
intro 15935
dne 15936
mp 8986 1489 15937
intro 15938
gen 15939
mp 116 1489 15940
intro 15941
dne 15942
intro 15943
intro 15944
gen 15945
gen 15946
gen 15947
mp 126 15872 15948
intro 15949
= 12137 1
spec 106 0 1489
= 12139 1
subst 15953 5 1 1489 12143
mp 15951 15952 15954
intro 15955
intro 15956
gen 15957
gen 15958
mp 111 15950 15959
intro 15960
= 12164 193
spec 100 51 1489
= 1 6
subst 15964 193 216 12183 15169
subst 12168 216 193 15965 12166
mp 15962 15963 15966
intro 15967
gen 15968
mp 103 15961 15969
intro 15970
spec 95 1 1489
spec 3 1 1489
mp 3 15972 15973
intro 15974
gen 15975
mp 98 15971 15976
intro 15977
= 12169 1
spec 90 0 1489
mp 15979 15980 12173
intro 15981
gen 15982
mp 93 15978 15983
intro 15984
* 69 193
* 5 193
* 17 15987
= 15986 15988
imp 84 15989
all 15990
* 59 0
* 1 0
* 5 15993
= 15992 15994
ind 84
* 69 0
= 15997 1
* 5 0
* 17 0
= 16000 70
= 1 15999
mul0 1
law 16003
refl 15993
law 16005
subst 16002 15993 0 16004 16006
refl 15999
law 16008
subst 16001 0 15993 16007 16009
= 1 16000
mul0 5
law 16012
subst 16011 15999 0 16013 16009
subst 1491 15999 15994 16010 16014
mul0 59
law 16016
subst 15998 0 15994 16015 16017
mp 15995 15996 16018
* 479 6
= 16020 1
+ 82 69
* 479 5
+ 16023 479
= 16024 1
+ 83 69
+ 12854 479
= 16027 1
+ 59 5
* 17 16029
+ 69 17
* 112 16031
= 16032 423
* 17 6
= 1 16034
mulS 5 1
law 16036
refl 15987
law 16038
subst 16035 15987 16029 16037 16039
refl 16030
law 16041
subst 16033 16029 15987 16040 16042
= 1 16032
+ 69 1
* 112 16045
+ 12854 423
= 16046 16047
spec 10384 59 10385
spec 16048 5 16049
subst 16044 16030 16026 16050 16042
subst 16028 16030 15988 16043 16051
= 16024 11917
refl 16022
law 16054
subst 16053 82 83 1489 16055
subst 16025 16026 15988 16052 16056
mulS 69 1
law 16058
subst 16021 16022 15988 16057 16059
intro 16060
gen 16061
mp 15991 16019 16062
gen 16063
gen 16064
mp 87 15985 16065
intro 16066
* 3054 5
= 16068 1
* 1 18
* 5 3054
= 16071 1
+ 11520 64
+ 10156 10180
= 16074 1
+ 70 64
+ 148 10180
+ 148 1
= 16077 16078
spec 66 1 1489
spec 65 5 16080
refl 16076
law 16082
subst 16079 64 59 16081 16083
+ 1 10180
= 16074 16085
spec 65 17 16080
refl 16073
law 16088
subst 16086 11520 70 16087 16089
subst 16075 16076 77 16084 16090
* 5 113
+ 10156 59
= 16092 16093
spec 73 17 9570
spec 16094 5 16095
subst 16072 16073 77 16091 16096
* 3054 1
* 1 3054
= 16098 16099
spec 66 18 1489
spec 16100 1 16101
subst 16069 16070 77 16097 16102
gen 16103
gen 16104
gen 16105
mp 81 16067 16106
intro 16107
* 17 15193
* 17 193
+ 69 16110
= 16109 16111
imp 72 16112
all 16113
* 5 12169
+ 59 15999
= 16115 16116
ind 72
* 17 12137
= 16119 1
= 69 1
+ 59 0
+ 69 0
= 16123 16045
refl 16122
law 16125
subst 16124 0 15999 16014 16126
= 1 16123
add0 59
law 16129
subst 16128 16122 59 16130 16126
subst 16121 16122 16116 16127 16131
= 16119 70
refl 16115
law 16134
subst 16133 12169 1 12173 16135
subst 16120 59 16116 16132 16136
mp 16117 16118 16137
* 112 15207
= 16139 1
* 17 9
* 112 287
= 16142 1
+ 68 17
* 112 18
+ 16145 112
= 16146 1
+ 71 17
+ 479 148
+ 16149 112
= 16150 1
+ 70 17
+ 69 16152
+ 148 112
+ 479 16154
+ 479 1
= 16155 16156
* 112 6
= 1 16158
mulS 17 1
law 16160
refl 16110
law 16162
subst 16159 16110 16152 16161 16163
refl 16153
law 16165
subst 16157 16152 16110 16164 16166
+ 16149 1
+ 479 16078
= 16168 16169
+ 10151 5
+ 16171 1
+ 10151 8
= 16172 16173
all 16174
spec 23 69 1489
spec 16175 70 16176
spec 16170 17 16177
subst 16151 16153 16111 16167 16178
= 16146 1843
refl 16144
law 16181
subst 16180 68 71 1489 16182
subst 16147 16148 16111 16179 16183
mulS 17 8
law 16185
subst 16143 16144 16111 16184 16186
= 16139 423
addS 5 1
law 16189
refl 16109
law 16191
subst 16188 15193 9 16190 16192
subst 16140 16141 16111 16187 16193
intro 16194
gen 16195
mp 16114 16138 16196
gen 16197
gen 16198
mp 75 16108 16199
intro 16200
= 15987 14184
imp 65 16202
all 16203
= 15993 48
ind 65
= 15999 1
* 0 5
= 1 16208
spec 49 1 1489
refl 48
law 16211
subst 16209 48 0 16210 16212
subst 16207 0 48 16213 16004
mp 16205 16206 16214
= 16034 1
= 16031 1
+ 64 5
* 6 17
= 1 16219
spec 62 1 1489
spec 61 5 16221
refl 14184
law 16223
subst 16220 14184 16218 16222 16224
= 16031 42
refl 16029
law 16227
subst 16226 59 64 1489 16228
subst 16217 16218 14184 16225 16229
subst 16216 16029 14184 16230 16037
intro 16231
gen 16232
mp 16204 16215 16233
gen 16234
mp 67 16201 16235
intro 16236
* 6 193
+ 15987 193
= 16238 16239
imp 61 16240
all 16241
+ 15993 0
= 14306 16243
ind 61
= 14310 1
+ 15999 0
= 1 16247
add0 15993
law 16249
refl 16243
law 16251
subst 16248 16243 15993 16250 16252
subst 1491 15993 16243 16253 16007
subst 16246 0 16243 16254 14314
mp 16244 16245 16255
* 168 6
= 16257 1
+ 12388 168
= 16259 1
+ 60 6
+ 69 5
+ 16262 168
= 16263 1
+ 60 5
s 16265
+ 16262 17
s 16267
= 16268 1
+ 16029 1
s 16270
+ 16031 5
s 16272
= 16273 1
+ 16029 193
+ 16031 6
= 16276 15195
refl 16275
law 16278
subst 16277 16029 15987 16040 16279
= 1 16276
addS 16029 1
law 16282
subst 16281 16275 16271 16283 16279
subst 16274 16275 16239 16280 16284
= 16268 193
+ 16262 1
+ 16045 5
= 16287 16288
+ 573 1
+ 16156 5
= 16290 16291
all 16292
spec 29 59 1489
spec 16293 1 16294
spec 16289 5 16295
refl 16266
law 16297
subst 16286 16265 16270 16296 16298
subst 16269 16271 16239 16285 16299
addS 60 5
law 16301
subst 16264 16266 16239 16300 16302
= 16259 15199
subst 16304 58 60 1489 14432
subst 16260 16261 16239 16303 16305
mulS 6 1
law 16307
subst 16258 14430 16239 16306 16308
intro 16309
gen 16310
mp 16242 16256 16311
gen 16312
mp 63 16237 16313
intro 16314
* 51 193
= 16316 193
imp 56 16317
all 16318
* 51 0
= 16320 0
ind 56
mul0 51
law 16323
mp 16321 16322 16324
* 51 6
= 16326 1
+ 55 51
+ 217 51
= 16329 1
+ 55 0
s 16331
+ 217 0
s 16333
= 16334 1
s 55
= 218 193
refl 16336
law 16338
subst 16337 55 1 1489 16339
= 16334 193
add0 55
law 16342
refl 16332
law 16344
subst 16341 16331 55 16343 16345
subst 16335 16336 193 16340 16346
addS 55 0
law 16348
subst 16330 16332 193 16347 16349
mulS 51 1
law 16351
subst 16327 16328 193 16350 16352
intro 16353
gen 16354
mp 16319 16325 16355
mp 57 16315 16356
intro 16357
= 9516 1
+ 15993 1
+ 15999 5
= 16361 1
= 16361 13
refl 16360
law 16364
subst 16363 15993 0 16004 16365
subst 16362 2 1 15973 16366
mulS 1 0
law 16368
subst 16359 16360 1 16367 16369
gen 16370
mp 54 16358 16371
intro 16372
* 0 193
= 16374 0
imp 49 16375
all 16376
* 0 0
= 16378 0
ind 49
mul0 0
law 16381
mp 16379 16380 16382
* 0 6
= 16384 1
+ 48 0
+ 16208 0
= 16387 1
add0 48
law 16389
subst 16388 48 0 1489 16390
mulS 0 1
law 16392
subst 16385 16386 0 16391 16393
intro 16394
gen 16395
mp 16377 16383 16396
mp 50 16373 16397
intro 16398
= 113 25
imp 16400 2840
= 128 8
= 127 5
imp 16402 16403
all 16404
spec 40 17 1489
spec 16405 5 16406
spec 16401 1 16407
= 135 1
= 15254 1
spec 14 5 12165
subst 16410 13 8 16411 1489
subst 16409 42 8 16412 15290
mp 36 16408 16413
intro 16414
gen 16415
gen 16416
gen 16417
mp 47 16399 16418
intro 16419
+ 17 193
= 16421 15193
imp 16422 37
imp 38 16423
all 16424
= 12137 12169
imp 16426 104
ind 38
subst 15953 12169 1 12173 1489
subst 2786 12137 1 16429 15212
intro 16430
mp 16427 16428 16431
= 15250 9
inj 25 8
law 16434
+ 112 6
= 16436 1
subst 16437 15193 9 16190 1489
= 1 16436
addS 17 1
law 16440
refl 16421
law 16442
subst 16439 16421 15250 16441 16443
subst 15252 16421 9 16438 16444
mp 16433 16435 16445
mp 36 1489 16446
intro 16447
intro 16448
gen 16449
mp 16425 16432 16450
gen 16451
gen 16452
mp 41 16420 16453
intro 16454
+ 112 18
= 16456 1
+ 3054 5
= 16458 1
+ 6184 1
+ 17 112
+ 16461 1
= 16462 10226
spec 9423 17 9424
spec 16463 1 16464
= 16458 13
spec 7194 5 7195
refl 19
law 16468
subst 16466 18 6184 16467 16469
subst 16459 16460 31 16465 16470
= 1 16458
+ 3054 1
= 16473 10225
spec 10250 5 10251
spec 16474 1 16475
subst 16472 19 20 16476 16469
subst 16457 19 31 16471 16477
gen 16478
gen 16479
gen 16480
mp 35 16455 16481
intro 16482
+ 17 13
+ 135 17
= 1 16485
spec 10250 1 10251
spec 9422 5 16487
refl 26
law 16489
subst 16486 26 16484 16488 16490
= 16456 113
refl 20
law 16493
subst 16492 8 13 9733 16494
subst 16457 16484 26 16491 16495
subst 16459 20 26 16496 16476
gen 16497
gen 16498
gen 16499
mp 30 16483 16500
intro 16501
+ 18 193
+ 17 15193
= 16503 16504
imp 21 16505
all 16506
+ 8 0
+ 5 12169
= 16508 16509
ind 21
+ 18 0
= 16512 1
= 18 25
= 1 12137
refl 12169
law 16516
subst 16515 12169 1 12173 16517
subst 16514 1 12169 16518 3371
add0 8
law 16520
subst 16513 8 16509 16519 16521
mp 16510 16511 16522
+ 3054 6
= 16524 1
s 19
s 16458
= 16527 1
s 20
s 16456
= 16530 1
+ 17 9
+ 112 287
= 16533 113
= 1 15207
subst 16535 15193 9 16190 15223
refl 16532
law 16537
subst 16534 9 15193 16536 16538
= 1 16533
addS 17 8
law 16541
subst 16540 16532 16529 16542 16538
subst 16531 16532 16504 16539 16543
= 16527 193
refl 16526
law 16546
subst 16545 19 20 1489 16547
subst 16528 16529 16504 16544 16548
addS 18 1
law 16550
subst 16525 16526 16504 16549 16551
intro 16552
gen 16553
mp 16507 16523 16554
gen 16555
gen 16556
mp 24 16502 16557
intro 16558
= 15193 12107
imp 14 16560
all 16561
= 12169 2
ind 14
+ 0 5
= 1 16565
refl 2
law 16567
subst 16566 2 1 15973 16568
subst 15951 1 2 16569 12173
mp 16563 16564 16570
= 287 1
s 13
= 1 12110
spec 11 1 1489
spec 10 5 16575
subst 16574 12107 16573 16576 12185
= 287 193
refl 9
law 16579
subst 16578 8 13 1489 16580
subst 16572 16573 12107 16577 16581
subst 15208 9 12107 16582 16190
intro 16583
gen 16584
mp 16562 16571 16585
gen 16586
mp 16 16559 16587
intro 16588
+ 6 193
s 15193
= 16590 16591
imp 10 16592
all 16593
+ 193 0
= 16595 12170
ind 10
+ 6 0
= 16598 1
subst 15146 1 12169 16518 15169
add0 193
law 16601
subst 16599 193 12170 16600 16602
mp 16596 16597 16603
+ 168 6
= 16605 1
s 7
s 12113
= 16608 1
s 9
s 287
= 16611 193
refl 16610
law 16613
subst 16612 9 15193 16536 16614
= 16608 193
refl 16607
law 16617
subst 16616 7 9 1489 16618
subst 16609 16610 16591 16615 16619
addS 6 1
law 16621
subst 16606 16607 16591 16620 16622
intro 16623
gen 16624
mp 16594 16604 16625
gen 16626
mp 12 16589 16627
intro 16628
+ 0 193
= 16630 193
imp 3 16631
all 16632
+ 0 0
= 16634 0
ind 3
add0 0
law 16637
mp 16635 16636 16638
+ 0 6
= 16640 1
s 2
s 16565
= 16643 193
refl 16642
law 16645
subst 16644 2 1 1489 16646
addS 0 1
law 16648
subst 16641 16642 193 16647 16649
intro 16650
gen 16651
mp 16633 16639 16652
mp 4 16629 16653"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 8
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 2
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 5
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 2
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 5
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 8 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 8 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0))) → (n0 = 0)) → (((n0 = 0) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n1 = 0)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))) → (n1 = 0))) → (n0 = 0)) ∧ ((n0 = 0) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))) → (n1 = 0)))))) :=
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
