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
  peanis_table% "v n5
v n0
* 0 1
v n7
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n6
= 2 9
imp 10 5
all 11
imp 12 5
v n1
* 14 1
v n8
= 15 16
imp 17 5
all 18
imp 19 5
= 15 3
imp 21 5
all 22
imp 23 5
= 15 9
imp 25 5
all 26
imp 27 5
imp 24 28
imp 20 29
all 30
imp 31 5
imp 13 32
imp 33 5
imp 34 5
imp 8 35
imp 36 5
z
s 38
+ 39 1
* 39 14
s 41
= 40 42
imp 43 5
all 44
imp 45 5
v n2
* 1 42
+ 48 38
= 47 49
imp 50 5
all 51
imp 52 5
imp 53 5
imp 46 54
imp 55 5
s 39
+ 57 1
* 57 14
s 59
= 58 60
imp 61 5
all 62
imp 63 5
* 1 60
+ 65 39
= 47 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 64 71
imp 72 5
v n3
s 74
s 75
+ 76 1
v n10
= 77 78
imp 79 5
all 80
imp 81 5
s 47
+ 83 1
v n4
* 75 85
s 86
= 84 87
imp 88 5
all 89
imp 90 5
* 1 87
+ 92 47
= 0 93
imp 94 5
all 95
imp 96 5
imp 97 5
imp 91 98
imp 99 5
s 14
+ 101 1
* 76 85
s 103
= 102 104
imp 105 5
all 106
imp 107 5
* 1 104
+ 109 14
= 0 110
imp 111 5
all 112
imp 113 5
imp 114 5
imp 108 115
imp 116 5
+ 47 14
s 118
+ 119 1
s 76
* 121 85
s 122
= 120 123
imp 124 5
all 125
imp 126 5
* 1 123
+ 128 118
= 0 129
imp 130 5
all 131
imp 132 5
imp 133 5
imp 127 134
imp 135 5
imp 117 136
imp 100 137
imp 82 138
all 139
all 140
all 141
s 9
+ 143 1
s 3
* 145 14
s 146
= 144 147
imp 148 5
all 149
imp 150 5
* 1 147
+ 152 9
= 47 153
imp 154 5
all 155
imp 156 5
imp 157 5
imp 151 158
imp 159 5
imp 160 5
imp 142 161
imp 162 5
imp 163 5
imp 73 164
imp 165 5
imp 166 5
imp 56 167
imp 168 5
imp 169 5
all 170
imp 171 5
imp 172 5
all 173
imp 174 5
v n12
= 77 176
imp 177 5
all 178
imp 179 5
imp 180 138
all 181
all 182
all 183
s 0
+ 185 1
v n9
s 187
* 188 14
s 189
= 186 190
imp 191 5
all 192
imp 193 5
* 1 190
+ 195 0
= 47 196
imp 197 5
all 198
imp 199 5
imp 200 5
imp 194 201
imp 202 5
imp 203 5
imp 184 204
imp 205 5
imp 206 5
imp 73 207
imp 208 5
imp 209 5
imp 56 210
imp 211 5
imp 212 5
all 213
imp 214 5
imp 215 5
all 216
imp 217 5
v n11
= 77 219
imp 220 5
all 221
imp 222 5
imp 223 138
all 224
all 225
all 226
s 85
+ 228 1
s 16
* 230 14
s 231
= 229 232
imp 233 5
all 234
imp 235 5
* 1 232
+ 237 85
= 47 238
imp 239 5
all 240
imp 241 5
imp 242 5
imp 236 243
imp 244 5
imp 245 5
imp 227 246
imp 247 5
imp 248 5
imp 73 249
imp 250 5
imp 251 5
imp 56 252
imp 253 5
imp 254 5
all 255
imp 256 5
imp 257 5
all 258
imp 259 5
= 15 74
imp 261 5
all 262
imp 263 5
= 15 47
imp 265 5
all 266
imp 267 5
= 15 85
imp 269 5
all 270
imp 271 5
imp 264 268
imp 272 273
all 274
imp 275 5
imp 268 276
imp 277 5
imp 278 5
imp 264 279
imp 280 5
= 74 1
imp 281 282
imp 260 283
imp 218 284
imp 175 285
imp 37 286
all 287
all 288
all 289
all 290
all 291
all 292
all 293"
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 5
imp 247 89
all 248
imp 249 89
= 25 69
imp 251 89
all 252
imp 253 89
imp 250 254
all 255
all 256
= 70 5
imp 258 89
all 259
imp 260 89
imp 207 123
imp 261 262
all 263
all 264
= 48 5
imp 266 89
all 267
imp 268 89
imp 269 206
all 270
= 59 17
imp 272 89
all 273
imp 274 89
imp 275 119
imp 261 276
all 277
all 278
= 70 142
imp 280 89
all 281
imp 282 89
= 70 127
imp 284 89
all 285
imp 286 89
v n5
= 59 288
imp 289 89
all 290
imp 291 89
= 59 142
imp 293 89
all 294
imp 295 89
= 59 127
imp 297 89
all 298
imp 299 89
imp 296 300
imp 292 301
all 302
imp 303 89
imp 287 304
imp 305 89
imp 306 89
imp 283 307
imp 308 89
imp 296 275
imp 292 310
all 311
imp 312 89
imp 300 313
imp 314 89
imp 315 89
imp 296 316
imp 317 89
imp 318 119
imp 309 319
all 320
all 321
all 322
all 323
imp 250 212
all 325
= 246 6
imp 327 89
all 328
imp 329 89
all 330
s 127
= 7 332
imp 333 89
all 334
imp 335 89
* 332 1
+ 337 5
= 338 17
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
imp 345 89
all 346
imp 347 89
all 348
all 349
= 7 127
imp 351 89
all 352
imp 353 89
+ 69 1
= 355 127
imp 356 89
imp 354 357
imp 358 89
imp 359 89
all 360
imp 361 89
imp 362 89
all 363
imp 364 89
imp 250 365
all 366
all 367
* 51 5
s 369
= 246 370
imp 371 89
all 372
imp 373 89
* 1 370
+ 375 0
= 17 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
s 51
+ 384 1
* 384 5
s 386
= 385 387
imp 388 89
all 389
imp 390 89
* 1 387
+ 392 51
= 17 393
imp 394 89
all 395
imp 396 89
imp 397 89
imp 391 398
imp 399 89
s 332
+ 401 1
= 402 0
imp 403 89
all 404
imp 405 89
* 332 142
s 407
= 184 408
imp 409 89
all 410
imp 411 89
* 1 408
+ 413 17
= 288 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 412 419
imp 420 89
* 401 142
s 422
= 7 423
imp 424 89
all 425
imp 426 89
* 1 423
+ 428 5
= 288 429
imp 430 89
all 431
imp 432 89
imp 433 89
imp 427 434
imp 435 89
s 18
+ 437 1
s 401
* 439 142
s 440
= 438 441
imp 442 89
all 443
imp 444 89
* 1 441
+ 446 18
= 288 447
imp 448 89
all 449
imp 450 89
imp 451 89
imp 445 452
imp 453 89
imp 436 454
imp 421 455
imp 406 456
all 457
all 458
all 459
imp 383 89
imp 460 461
imp 462 89
imp 463 89
imp 400 464
imp 465 89
imp 466 89
imp 383 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
= 402 51
imp 476 89
all 477
imp 478 89
imp 479 456
all 480
all 481
all 482
imp 400 89
imp 483 484
imp 485 89
imp 486 89
imp 400 487
imp 488 89
imp 489 89
imp 383 490
imp 491 89
imp 492 89
all 493
imp 494 89
imp 495 89
all 496
imp 497 89
* 183 127
s 499
= 7 500
imp 501 89
all 502
imp 503 89
* 500 1
+ 505 5
= 506 142
imp 507 89
all 508
imp 509 89
imp 510 89
imp 504 511
imp 512 89
* 1 500
+ 514 5
= 142 515
imp 516 89
all 517
imp 518 89
imp 519 89
imp 504 520
imp 521 89
imp 513 522
all 523
all 524
all 525
all 526
imp 522 89
all 528
imp 529 89
all 530
all 531
all 532
= 246 17
imp 534 89
all 535
imp 536 89
= 246 69
imp 538 89
all 539
imp 540 89
imp 250 541
imp 537 542
all 543
all 544
* 127 1
= 546 17
imp 547 89
all 548
imp 549 89
= 546 69
imp 551 89
all 552
imp 553 89
imp 550 554
all 555
all 556
all 557
imp 188 123
all 559
all 560
= 8 127
imp 562 89
all 563
imp 564 89
imp 565 275
imp 250 566
all 567
imp 136 89
imp 568 569
imp 570 89
imp 571 89
imp 250 572
imp 573 89
imp 574 89
all 575
imp 576 89
all 577
all 578
* 5 5
* 5 580
s 581
= 58 582
imp 583 89
all 584
imp 585 89
imp 250 586
all 587
* 127 17
* 589 59
* 163 70
= 590 591
all 592
all 593
all 594
all 595
= 246 142
imp 597 89
all 598
imp 599 89
= 8 142
imp 601 89
all 602
imp 603 89
imp 604 292
imp 250 605
all 606
= 25 127
imp 608 89
all 609
imp 610 89
= 7 17
imp 612 89
all 613
imp 614 89
* 183 288
s 616
* 617 5
* 332 288
s 619
* 620 1
s 621
= 618 622
imp 623 89
all 624
imp 625 89
imp 626 89
all 627
imp 628 89
imp 615 629
imp 611 630
imp 607 631
imp 600 632
all 633
all 634
all 635
all 636
s 70
* 5 638
+ 639 1
* 17 640
s 641
s 69
* 643 638
= 642 644
all 645
all 646
all 647
imp 219 300
imp 250 649
all 650
* 6 142
s 652
* 653 1
* 408 17
s 655
= 654 656
imp 657 89
all 658
imp 659 89
imp 354 660
all 661
imp 662 89
all 663
imp 664 89
imp 651 665
imp 537 666
all 667
all 668
s 337
+ 589 5
* 670 671
+ 17 672
* 1 671
+ 674 17
* 675 332
+ 676 5
= 673 677
all 678
all 679
all 680
all 681
* 408 1
= 683 5
imp 684 89
all 685
imp 686 89
+ 288 5
= 688 414
imp 689 89
all 690
imp 691 89
imp 692 89
imp 412 693
imp 694 89
imp 687 695
imp 421 696
all 697
all 698
all 699
all 700
all 701
= 246 127
imp 703 89
all 704
imp 705 89
imp 565 296
imp 250 707
all 708
= 5 414
imp 710 89
all 711
imp 712 89
imp 713 89
imp 412 714
imp 715 89
= 184 288
imp 717 89
all 718
imp 719 89
v n6
* 183 721
s 722
= 7 723
imp 724 89
all 725
imp 726 89
v n7
* 1 723
+ 729 5
= 728 730
imp 731 89
all 732
imp 733 89
imp 734 89
imp 727 735
imp 736 89
= 127 730
imp 738 89
all 739
imp 740 89
imp 741 89
imp 727 742
imp 743 89
imp 737 744
imp 720 745
all 746
all 747
imp 748 89
imp 716 749
imp 750 89
imp 751 89
all 752
imp 753 89
imp 565 754
imp 709 755
imp 706 756
all 757
all 758
all 759
all 760
imp 522 604
all 762
all 763
all 764
all 765
imp 215 615
all 767
all 768
s 142
+ 770 1
s 288
= 771 772
imp 773 89
all 774
imp 775 89
* 770 5
+ 777 127
= 778 288
* 770 1
+ 780 17
= 781 288
imp 782 219
imp 779 783
imp 776 784
all 785
all 786
all 787
all 788
all 789
all 790
= 184 332
imp 792 89
all 793
imp 794 89
+ 337 17
= 796 142
imp 797 89
all 798
imp 799 89
imp 800 89
imp 795 801
imp 802 89
= 338 142
imp 804 89
all 805
imp 806 89
imp 807 89
imp 336 808
imp 809 89
imp 810 119
imp 803 811
all 812
all 813
all 814
all 815
imp 522 513
all 817
all 818
all 819
all 820
= 7 408
imp 822 89
all 823
imp 824 89
+ 413 5
= 288 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 825 831
imp 832 89
imp 833 119
imp 421 834
all 835
all 836
all 837
all 838
all 839
= 143 5
imp 841 89
all 842
imp 843 89
* 183 142
s 845
= 7 846
imp 847 89
all 848
imp 849 89
* 1 846
+ 851 5
= 127 852
imp 853 89
all 854
imp 855 89
imp 856 89
imp 850 857
imp 858 89
imp 737 859
imp 720 860
all 861
all 862
imp 863 89
all 864
imp 865 89
imp 844 866
imp 568 867
imp 250 868
all 869
all 870
all 871
all 872
+ 332 1
s 777
= 874 875
imp 876 89
all 877
imp 878 89
* 1 875
+ 880 127
= 17 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 879 886
imp 887 89
= 184 721
imp 889 89
all 890
imp 891 89
* 183 728
s 893
= 7 894
imp 895 89
all 896
imp 897 89
v n8
* 1 894
+ 900 5
= 899 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 898 906
imp 907 89
imp 908 522
imp 892 909
all 910
all 911
imp 912 89
imp 888 913
imp 914 89
imp 915 89
all 916
imp 917 89
imp 918 89
all 919
imp 920 89
all 921
all 922
all 923
all 924
* 183 899
s 926
= 7 927
imp 928 89
all 929
imp 930 89
v n9
* 1 927
+ 933 5
= 932 934
imp 935 89
all 936
imp 937 89
imp 938 89
imp 931 939
imp 940 89
imp 941 737
imp 720 942
all 943
all 944
= 184 127
imp 946 89
all 947
imp 948 89
= 288 852
imp 950 89
all 951
imp 952 89
imp 953 89
imp 850 954
imp 955 89
imp 956 737
imp 949 957
imp 945 958
all 959
all 960
all 961
all 962
all 963
all 964
all 965
s 728
= 402 967
imp 968 89
all 969
imp 970 89
imp 971 456
all 972
all 973
all 974
s 770
* 976 5
s 977
= 874 978
imp 979 89
all 980
imp 981 89
* 1 978
+ 983 127
= 17 984
imp 985 89
all 986
imp 987 89
imp 988 89
imp 982 989
imp 990 89
imp 991 89
imp 975 992
imp 993 89
imp 994 89
imp 400 995
imp 996 89
imp 997 89
imp 383 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
all 1004
imp 1005 89
= 402 899
imp 1007 89
all 1008
imp 1009 89
imp 1010 456
all 1011
all 1012
all 1013
* 772 5
s 1015
= 874 1016
imp 1017 89
all 1018
imp 1019 89
* 1 1016
+ 1021 127
= 17 1022
imp 1023 89
all 1024
imp 1025 89
imp 1026 89
imp 1020 1027
imp 1028 89
imp 1029 89
imp 1014 1030
imp 1031 89
imp 1032 89
imp 400 1033
imp 1034 89
imp 1035 89
imp 383 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
s 899
s 1045
= 402 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 456
all 1051
all 1052
all 1053
+ 127 142
s 1055
+ 1056 1
s 772
s 1058
* 1059 5
s 1060
= 1057 1061
imp 1062 89
all 1063
imp 1064 89
* 1 1061
+ 1066 1055
= 17 1067
imp 1068 89
all 1069
imp 1070 89
imp 1071 89
imp 1065 1072
imp 1073 89
imp 1074 89
imp 1054 1075
imp 1076 89
imp 1077 89
imp 400 1078
imp 1079 89
imp 1080 89
imp 383 1081
imp 1082 89
imp 1083 89
all 1084
imp 1085 89
imp 1086 89
all 1087
imp 1088 89
imp 1089 89
imp 1044 1090
imp 1091 89
imp 1092 89
all 1093
imp 1094 89
imp 1006 1095
all 1096
all 1097
imp 1006 89
all 1099
imp 1100 89
all 1101
= 402 728
imp 1103 89
all 1104
imp 1105 89
imp 1106 456
all 1107
all 1108
all 1109
imp 888 89
imp 1110 1111
imp 1112 89
imp 1113 89
imp 400 1114
imp 1115 89
imp 1116 89
imp 383 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
all 1126
imp 1127 89
all 1128
= 874 370
imp 1130 89
all 1131
imp 1132 89
+ 375 127
= 17 1134
imp 1135 89
all 1136
imp 1137 89
imp 1138 89
imp 1133 1139
imp 1140 89
imp 1141 89
imp 460 1142
imp 1143 89
imp 1144 89
imp 400 1145
imp 1146 89
imp 1147 89
imp 383 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
imp 1156 206
all 1157
= 874 387
imp 1159 89
all 1160
imp 1161 89
+ 392 127
= 17 1163
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1162 1168
imp 1169 89
imp 1170 89
imp 483 1171
imp 1172 89
imp 1173 89
imp 400 1174
imp 1175 89
imp 1176 89
imp 383 1177
imp 1178 89
imp 1179 89
all 1180
imp 1181 89
imp 1182 89
all 1183
imp 1184 89
= 1 51
imp 1185 1186
all 1187
s 967
= 402 1189
imp 1190 89
all 1191
imp 1192 89
imp 1193 456
all 1194
all 1195
all 1196
s 976
* 1198 5
s 1199
= 874 1200
imp 1201 89
all 1202
imp 1203 89
* 1 1200
+ 1205 127
= 17 1206
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1204 1211
imp 1212 89
imp 1213 89
imp 1197 1214
imp 1215 89
imp 1216 89
imp 400 1217
imp 1218 89
imp 1219 89
imp 383 1220
imp 1221 89
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
= 402 932
imp 1229 89
all 1230
imp 1231 89
imp 1232 456
all 1233
all 1234
all 1235
s 721
* 1237 5
s 1238
= 771 1239
imp 1240 89
all 1241
imp 1242 89
* 1 1239
+ 1244 142
= 17 1245
imp 1246 89
all 1247
imp 1248 89
imp 1249 89
imp 1243 1250
imp 1251 89
imp 1252 89
imp 1236 1253
imp 1254 89
imp 1255 89
imp 400 1256
imp 1257 89
imp 1258 89
imp 383 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
s 932
= 402 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 456
all 1273
all 1274
all 1275
s 1237
* 1277 5
s 1278
= 874 1279
imp 1280 89
all 1281
imp 1282 89
* 1 1279
+ 1284 127
= 17 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1283 1290
imp 1291 89
imp 1292 89
imp 1276 1293
imp 1294 89
imp 1295 89
imp 400 1296
imp 1297 89
imp 1298 89
imp 383 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
= 17 8
imp 1308 89
imp 1307 1309
imp 1310 89
imp 1311 89
imp 1267 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1228 1320
all 1321
all 1322
= 771 1016
imp 1324 89
all 1325
imp 1326 89
+ 1021 142
= 17 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 1335 89
imp 1014 1336
imp 1337 89
imp 1338 89
imp 400 1339
imp 1340 89
imp 1341 89
imp 383 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
all 1348
imp 1349 89
imp 1044 119
imp 1350 1351
all 1352
all 1353
= 402 1045
imp 1355 89
all 1356
imp 1357 89
imp 1358 456
all 1359
all 1360
all 1361
* 1058 5
s 1363
= 771 1364
imp 1365 89
all 1366
imp 1367 89
* 1 1364
+ 1369 142
= 17 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
imp 1368 1375
imp 1376 89
imp 1377 89
imp 1362 1378
imp 1379 89
imp 1380 89
imp 400 1381
imp 1382 89
imp 1383 89
imp 383 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
= 874 1364
imp 1393 89
all 1394
imp 1395 89
+ 1369 127
= 17 1397
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
imp 1396 1402
imp 1403 89
imp 1404 89
imp 1362 1405
imp 1406 89
imp 1407 89
imp 400 1408
imp 1409 89
imp 1410 89
imp 383 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 1419 119
imp 1392 1420
all 1421
all 1422
imp 1423 89
imp 1354 1424
imp 1425 89
all 1426
all 1354
imp 300 275
imp 296 1429
all 1430
imp 1431 89
imp 275 1432
imp 1433 89
imp 1434 89
imp 300 1435
imp 1436 89
imp 300 310
all 1438
imp 1439 89
imp 300 1440
imp 1441 89
imp 1442 89
imp 275 1443
imp 1444 89
imp 1437 1445
all 1446
all 1447
all 1448
imp 231 89
all 1450
imp 1451 89
imp 1452 206
all 1453
= 546 18
imp 1455 89
all 1456
imp 1457 89
= 546 5
imp 1459 89
all 1460
imp 1461 89
imp 1458 1462
imp 550 1463
all 1464
all 1465
all 1466
imp 1458 550
imp 1462 1468
all 1469
all 1470
all 1471
+ 17 163
+ 0 546
= 1473 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 261
all 1482
all 1483
* 288 5
+ 142 1485
* 288 1
+ 127 1487
= 1486 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
+ 127 1485
+ 17 1487
= 1496 1497
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
= 1486 1497
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1504 1511
imp 1495 1512
all 1513
all 1514
all 1515
all 1516
* 142 5
+ 127 1518
* 142 1
+ 17 1520
= 1519 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
+ 17 1518
+ 127 1520
= 1529 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1528 1537
all 1538
all 1539
all 1540
= 1520 127
imp 1542 89
all 1543
imp 1544 89
imp 1528 1504
imp 1545 1546
all 1547
all 1548
all 1549
all 1550
imp 261 1481
all 1552
all 1553
imp 292 275
imp 296 1555
all 1556
imp 1557 89
imp 296 1558
imp 1559 89
imp 1560 89
imp 300 1561
imp 1562 89
imp 300 1555
all 1564
imp 1565 89
imp 296 1566
imp 1567 89
imp 1568 89
imp 275 1569
imp 1570 89
imp 1563 1571
imp 1495 1572
all 1573
all 1574
all 1575
all 1576
+ 142 127
s 1578
+ 1579 1
= 1580 1061
imp 1581 89
all 1582
imp 1583 89
+ 1066 1578
= 17 1585
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
imp 1584 1590
imp 1591 89
imp 1592 89
imp 1054 1593
imp 1594 89
imp 1595 89
imp 400 1596
imp 1597 89
imp 1598 89
imp 383 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1419 1607
imp 1350 1608
all 1609
all 1610
all 1611
+ 772 1
= 1613 1239
imp 1614 89
all 1615
imp 1616 89
+ 1244 288
= 17 1618
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
imp 1617 1623
imp 1624 89
imp 1625 89
imp 1236 1626
imp 1627 89
imp 1628 89
imp 400 1629
imp 1630 89
imp 1631 89
imp 383 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
= 771 1279
imp 1641 89
all 1642
imp 1643 89
+ 1284 142
= 17 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1644 1650
imp 1651 89
imp 1652 89
imp 1276 1653
imp 1654 89
imp 1655 89
imp 400 1656
imp 1657 89
imp 1658 89
imp 383 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
s 1268
= 402 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 456
all 1673
all 1674
all 1675
s 1277
* 1677 5
s 1678
= 874 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 127
= 17 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
imp 1692 89
imp 1676 1693
imp 1694 89
imp 1695 89
imp 400 1696
imp 1697 89
imp 1698 89
imp 383 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
= 1 18
imp 1707 1708
imp 1667 1709
imp 1640 1710
all 1711
all 1712
all 1713
all 1714
v n11
+ 1716 899
s 1717
= 402 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 456
all 1723
all 1724
all 1725
* 728 142
* 721 127
+ 1727 1728
s 1729
+ 1730 1
+ 899 288
s 1732
s 1733
* 1734 5
s 1735
= 1731 1736
imp 1737 89
all 1738
imp 1739 89
* 1 1736
+ 1741 1729
= 17 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
imp 1740 1747
imp 1748 89
imp 1749 89
imp 1726 1750
imp 1751 89
imp 1752 89
imp 400 1753
imp 1754 89
imp 1755 89
imp 383 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
s 1718
= 402 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 456
all 1770
all 1771
all 1772
* 728 127
* 721 1578
+ 1774 1775
s 1776
+ 1777 1
s 1734
* 1779 5
s 1780
= 1778 1781
imp 1782 89
all 1783
imp 1784 89
* 1 1781
+ 1786 1776
= 17 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1785 1792
imp 1793 89
imp 1794 89
imp 1773 1795
imp 1796 89
imp 1797 89
imp 400 1798
imp 1799 89
imp 1800 89
imp 383 1801
imp 1802 89
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1764 1810
imp 1811 89
imp 1419 1812
imp 1350 1813
all 1814
all 1815
all 1816
imp 1419 1817
imp 1350 1818
all 1819
all 1820
all 1821
imp 275 275
imp 102 1823
all 1824
imp 1825 89
imp 92 1826
imp 1827 89
imp 1828 89
imp 102 1829
imp 1830 89
all 1831
= 17 0
= 1 127
imp 1833 1834
+ 546 5
= 1836 142
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 354 1841
imp 1842 89
imp 706 1843
imp 1844 89
imp 1835 1845
imp 1846 89
imp 359 1847
all 1848
all 1849
all 1850
all 1851
= 5 0
= 1 17
imp 1853 1854
+ 70 5
= 1856 127
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
imp 615 1861
imp 1862 89
imp 537 1863
imp 1864 89
imp 1855 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
all 1870
all 1871
imp 1833 1853
= 7 142
imp 1874 89
all 1875
imp 1876 89
+ 589 1
= 1878 142
imp 1879 89
imp 1877 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 706 1885
imp 1886 89
imp 1873 1887
imp 1888 89
imp 359 1889
all 1890
all 1891
all 1892
all 1893
imp 1853 206
imp 537 362
imp 1896 89
imp 1895 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
all 1902
all 1903
= 874 288
imp 1905 89
all 1906
imp 1907 89
* 142 127
+ 1909 17
= 1910 288
imp 1911 89
imp 1908 1912
imp 1913 89
= 7 288
imp 1915 89
all 1916
imp 1917 89
+ 1518 1
= 1919 288
imp 1920 89
imp 1918 1921
imp 1922 89
= 127 5
= 17 1
imp 1925 89
imp 1924 1926
imp 1927 89
imp 1923 1928
imp 1914 1929
all 1930
all 1931
all 1932
all 1933
all 1934
all 1935
imp 1847 359
imp 1889 1937
imp 706 1938
all 1939
all 1940
all 1941
all 1942
imp 1847 356
imp 1889 1944
all 1945
all 1946
all 1947
all 1948
+ 142 546
= 1473 1950
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1867 1957
all 1958
all 1959
all 1960
= 127 0
= 5 17
imp 1962 1963
= 184 142
imp 1965 89
all 1966
imp 1967 89
+ 1520 17
= 1969 127
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
imp 1968 1974
imp 1975 89
imp 600 1976
imp 1977 89
imp 1964 1978
imp 1979 89
imp 1571 318
imp 1980 1981
all 1982
all 1983
all 1984
all 1985
imp 1437 89
all 1987
imp 1988 89
imp 611 1989
all 1990
all 1991
all 1992
all 1989
all 1994
imp 261 1462
imp 550 1996
all 1997
all 1998
all 1999
* 589 1
= 2001 163
imp 2002 89
all 2003
imp 2004 89
imp 261 2005
all 2006
all 2007
all 2008
imp 1833 89
imp 2005 261
imp 2010 2011
all 2012
all 2013
all 2014
= 546 288
imp 2016 89
all 2017
imp 2018 89
= 546 142
imp 2020 89
all 2021
imp 2022 89
= 59 721
imp 2024 89
all 2025
imp 2026 89
imp 292 296
imp 2027 2028
all 2029
imp 2030 89
imp 2023 2031
imp 2032 89
imp 2033 89
imp 2019 2034
imp 2035 89
* 17 288
= 59 2037
imp 2038 89
all 2039
imp 2040 89
* 17 142
= 59 2042
imp 2043 89
all 2044
imp 2045 89
* 17 127
= 59 2047
imp 2048 89
all 2049
imp 2050 89
imp 2046 2051
imp 2041 2052
imp 2036 2053
all 2054
all 2055
all 2056
all 2057
all 2058
imp 119 261
all 2060
all 2061
imp 275 1186
imp 300 2063
all 2064
= 55 17
imp 2066 89
all 2067
imp 2068 89
= 59 51
imp 2070 89
all 2071
imp 2072 89
imp 275 2073
imp 300 2074
all 2075
imp 2076 89
imp 97 2077
imp 2078 89
imp 2079 89
imp 2069 2080
imp 2081 89
imp 2065 2082
all 2083
all 2084
imp 300 1186
imp 275 2086
all 2087
= 59 589
imp 2089 89
all 2090
imp 2091 89
imp 2092 300
imp 300 2092
imp 2094 89
imp 2093 2095
imp 2096 89
imp 2088 2097
all 2098
all 2099
all 2100
imp 296 2063
all 2102
imp 2065 2103
imp 550 2104
all 2105
all 2106
all 2107
imp 292 2086
all 2109
= 59 1909
imp 2111 89
all 2112
imp 2113 89
imp 2114 275
imp 292 2115
all 2116
imp 2117 89
imp 2092 2118
imp 2119 89
imp 2120 89
imp 296 2121
imp 2122 89
imp 318 2123
imp 2110 2124
all 2125
all 2126
all 2127
all 2128
imp 2073 1186
all 2130
imp 2065 2088
all 2132
all 2133
imp 296 1186
imp 300 2135
all 2136
imp 275 2135
all 2138
imp 2137 2139
imp 1528 2140
all 2141
all 2142
all 2143
imp 1419 2065
imp 1350 2145
all 2146
all 2147
all 2148
= 402 1716
imp 2150 89
all 2151
imp 2152 89
imp 2153 456
all 2154
all 2155
all 2156
+ 1237 1
* 1045 5
s 2159
= 2158 2160
imp 2161 89
all 2162
imp 2163 89
* 1 2160
+ 2165 721
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2164 2171
imp 2172 89
imp 2173 89
imp 2157 2174
imp 2175 89
imp 2176 89
imp 400 2177
imp 2178 89
imp 2179 89
imp 383 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
v n10
= 402 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 456
all 2194
all 2195
all 2196
* 967 5
s 2198
= 1613 2199
imp 2200 89
all 2201
imp 2202 89
* 1 2199
+ 2204 288
= 17 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2203 2210
imp 2211 89
imp 2212 89
imp 2197 2213
imp 2214 89
imp 2215 89
imp 400 2216
imp 2217 89
imp 2218 89
imp 383 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
+ 2189 1716
= 402 2228
imp 2229 89
all 2230
imp 2231 89
imp 2232 456
all 2233
all 2234
all 2235
+ 728 899
s 2237
* 2238 5
s 2239
= 771 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 142
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
imp 2253 89
imp 2236 2254
imp 2255 89
imp 2256 89
imp 400 2257
imp 2258 89
imp 2259 89
imp 383 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
imp 292 1429
all 2269
imp 2270 89
imp 275 2271
imp 2272 89
imp 2273 89
imp 296 2274
imp 2275 89
imp 318 2276
imp 2268 2277
imp 2227 2278
imp 2188 2279
all 2280
all 2281
all 2282
all 2283
all 2284
all 2285
v n12
* 728 2287
+ 1716 2288
= 402 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 456
all 2294
all 2295
all 2296
* 142 932
+ 899 2298
s 2299
* 2300 5
s 2301
= 874 2302
imp 2303 89
all 2304
imp 2305 89
* 1 2302
+ 2307 127
= 17 2308
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
imp 2306 2313
imp 2314 89
imp 2315 89
imp 2297 2316
imp 2317 89
imp 2318 89
imp 400 2319
imp 2320 89
imp 2321 89
imp 383 2322
imp 2323 89
imp 2324 89
all 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 275 296
imp 2027 2331
all 2332
imp 2333 89
imp 1462 2334
imp 2335 89
imp 2336 89
imp 2019 2337
imp 2338 89
imp 2330 2339
all 2340
all 2341
imp 1437 2342
imp 1267 2343
imp 2227 2344
all 2345
all 2346
all 2347
all 2348
all 2349
= 2158 728
imp 2351 89
all 2352
imp 2353 89
= 1520 721
imp 2355 89
all 2356
imp 2357 89
= 1520 288
imp 2359 89
all 2360
imp 2361 89
= 59 728
imp 2363 89
all 2364
imp 2365 89
imp 2027 292
imp 2366 2367
all 2368
imp 2369 89
imp 2362 2370
imp 2371 89
imp 2372 89
imp 2358 2373
imp 2374 89
= 771 2160
imp 2376 89
all 2377
imp 2378 89
+ 2165 142
= 17 2380
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
imp 2379 2385
imp 2386 89
imp 2387 89
imp 2157 2388
imp 2389 89
imp 2390 89
imp 400 2391
imp 2392 89
imp 2393 89
imp 383 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
= 874 2199
imp 2403 89
all 2404
imp 2405 89
+ 2204 127
= 17 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
imp 2406 2412
imp 2413 89
imp 2414 89
imp 2197 2415
imp 2416 89
imp 2417 89
imp 400 2418
imp 2419 89
imp 2420 89
imp 383 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 300 2331
all 2430
imp 2431 89
imp 1462 2432
imp 2433 89
imp 2434 89
imp 550 2435
imp 2436 89
imp 2429 2437
imp 2402 2438
imp 1640 2439
imp 2375 2440
imp 2354 2441
all 2442
all 2443
all 2444
all 2445
all 2446
all 2447
all 2448
= 1520 17
imp 2450 89
all 2451
imp 2452 89
imp 300 292
imp 296 2454
all 2455
imp 2456 89
imp 2453 2457
imp 2458 89
imp 2459 89
imp 1545 2460
imp 2461 89
= 1487 142
imp 2463 89
all 2464
imp 2465 89
= 1487 127
imp 2467 89
all 2468
imp 2469 89
imp 296 2027
imp 292 2471
all 2472
imp 2473 89
imp 2470 2474
imp 2475 89
imp 2476 89
imp 2466 2477
imp 2478 89
= 142 1
imp 318 2480
imp 2479 2481
= 70 288
imp 2483 89
all 2484
imp 2485 89
imp 292 300
imp 2027 2487
all 2488
imp 2489 89
imp 283 2490
imp 2491 89
imp 2492 89
imp 2486 2493
imp 2494 89
imp 2027 1555
all 2496
imp 2497 89
imp 296 2498
imp 2499 89
imp 2500 89
imp 292 2501
imp 2502 89
imp 2503 119
imp 2495 2504
all 2505
= 70 721
imp 2507 89
all 2508
imp 2509 89
imp 2366 301
all 2511
imp 2512 89
imp 287 2513
imp 2514 89
imp 2515 89
imp 2510 2516
imp 2517 89
imp 2366 310
all 2519
imp 2520 89
imp 300 2521
imp 2522 89
imp 2523 89
imp 2027 2524
imp 2525 89
imp 2526 119
imp 2518 2527
all 2528
all 2529
hyp
spec 323 17 2531
spec 2530 5 2532
spec 2506 127 2533
spec 2482 1 2534
= 402 2287
imp 2536 89
all 2537
imp 2538 89
imp 2539 456
all 2540
all 2541
all 2542
* 1268 5
s 2544
= 1613 2545
imp 2546 89
all 2547
imp 2548 89
* 1 2545
+ 2550 288
= 17 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2549 2556
imp 2557 89
imp 2558 89
imp 2543 2559
imp 2560 89
imp 2561 89
imp 400 2562
imp 2563 89
imp 2564 89
imp 383 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
= 2158 2199
imp 2574 89
all 2575
imp 2576 89
+ 2204 721
= 17 2578
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
imp 2577 2583
imp 2584 89
imp 2585 89
imp 2197 2586
imp 2587 89
imp 2588 89
imp 400 2589
imp 2590 89
imp 2591 89
imp 383 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
= 1487 728
imp 2601 89
all 2602
imp 2603 89
= 1487 721
imp 2605 89
all 2606
imp 2607 89
= 59 899
imp 2609 89
all 2610
imp 2611 89
imp 2366 2027
imp 2612 2613
all 2614
imp 2615 89
imp 2608 2616
imp 2617 89
imp 2618 89
imp 2604 2619
imp 2620 89
+ 967 1
= 2622 967
imp 2623 89
all 2624
imp 2625 89
+ 1045 1
= 2627 1045
imp 2628 89
all 2629
imp 2630 89
* 721 1
= 2632 899
imp 2633 89
all 2634
imp 2635 89
= 2632 728
imp 2637 89
all 2638
imp 2639 89
= 59 932
imp 2641 89
all 2642
imp 2643 89
imp 2612 2366
imp 2644 2645
all 2646
imp 2647 89
imp 2640 2648
imp 2649 89
imp 2650 89
imp 2636 2651
imp 2652 89
= 2622 2160
imp 2654 89
all 2655
imp 2656 89
+ 2165 728
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2657 2663
imp 2664 89
imp 2665 89
imp 2157 2666
imp 2667 89
imp 2668 89
imp 400 2669
imp 2670 89
imp 2671 89
imp 383 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
v n13
= 402 2681
imp 2682 89
all 2683
imp 2684 89
imp 2685 456
all 2686
all 2687
all 2688
s 2189
* 2690 5
s 2691
= 2158 2692
imp 2693 89
all 2694
imp 2695 89
* 1 2692
+ 2697 721
= 17 2698
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
imp 2696 2703
imp 2704 89
imp 2705 89
imp 2689 2706
imp 2707 89
imp 2708 89
imp 400 2709
imp 2710 89
imp 2711 89
imp 383 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
= 874 2545
imp 2721 89
all 2722
imp 2723 89
+ 2550 127
= 17 2725
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
imp 2724 2730
imp 2731 89
imp 2732 89
imp 2543 2733
imp 2734 89
imp 2735 89
imp 400 2736
imp 2737 89
imp 2738 89
imp 383 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
= 1487 5
imp 2748 89
all 2749
imp 2750 89
imp 275 2027
imp 292 2752
all 2753
imp 2754 89
imp 2751 2755
imp 2756 89
imp 2757 89
imp 2466 2758
imp 2759 89
imp 2747 2760
imp 2720 2761
imp 2680 2762
imp 2653 2763
imp 2631 2764
+ 1268 1
= 2766 1268
imp 2767 89
all 2768
imp 2769 89
* 728 1
= 2771 932
imp 2772 89
all 2773
imp 2774 89
= 2771 899
imp 2776 89
all 2777
imp 2778 89
= 59 2189
imp 2780 89
all 2781
imp 2782 89
imp 2644 2612
imp 2783 2784
all 2785
imp 2786 89
imp 2779 2787
imp 2788 89
imp 2789 89
imp 2775 2790
imp 2791 89
= 2627 2545
imp 2793 89
all 2794
imp 2795 89
+ 2550 899
= 17 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2796 2802
imp 2803 89
imp 2804 89
imp 2543 2805
imp 2806 89
imp 2807 89
imp 400 2808
imp 2809 89
imp 2810 89
imp 383 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
v n14
= 402 2820
imp 2821 89
all 2822
imp 2823 89
imp 2824 456
all 2825
all 2826
all 2827
s 1716
* 2829 5
s 2830
= 771 2831
imp 2832 89
all 2833
imp 2834 89
* 1 2831
+ 2836 142
= 17 2837
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
imp 2835 2842
imp 2843 89
imp 2844 89
imp 2828 2845
imp 2846 89
imp 2847 89
imp 400 2848
imp 2849 89
imp 2850 89
imp 383 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
= 874 2692
imp 2860 89
all 2861
imp 2862 89
+ 2697 127
= 17 2864
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2863 2869
imp 2870 89
imp 2871 89
imp 2689 2872
imp 2873 89
imp 2874 89
imp 400 2875
imp 2876 89
imp 2877 89
imp 383 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
= 2632 17
imp 2887 89
all 2888
imp 2889 89
= 2632 5
imp 2891 89
all 2892
imp 2893 89
imp 275 2366
imp 300 2895
all 2896
imp 2897 89
imp 2894 2898
imp 2899 89
imp 2900 89
imp 2890 2901
imp 2902 89
imp 2886 2903
imp 2859 2904
imp 2819 2905
imp 2792 2906
imp 2770 2907
all 2908
+ 2690 1
= 2910 2690
imp 2911 89
all 2912
imp 2913 89
* 899 1
= 2915 2189
imp 2916 89
all 2917
imp 2918 89
= 2915 932
imp 2920 89
all 2921
imp 2922 89
= 59 1716
imp 2924 89
all 2925
imp 2926 89
imp 2783 2644
imp 2927 2928
all 2929
imp 2930 89
imp 2923 2931
imp 2932 89
imp 2933 89
imp 2919 2934
imp 2935 89
= 1613 2692
imp 2937 89
all 2938
imp 2939 89
+ 2697 288
= 17 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2940 2946
imp 2947 89
imp 2948 89
imp 2689 2949
imp 2950 89
imp 2951 89
imp 400 2952
imp 2953 89
imp 2954 89
imp 383 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
v n15
= 402 2964
imp 2965 89
all 2966
imp 2967 89
imp 2968 456
all 2969
all 2970
all 2971
s 2287
* 2973 5
s 2974
= 771 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 142
= 17 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2988 89
imp 2972 2989
imp 2990 89
imp 2991 89
imp 400 2992
imp 2993 89
imp 2994 89
imp 383 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
= 874 2831
imp 3004 89
all 3005
imp 3006 89
+ 2836 127
= 17 3008
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 3007 3013
imp 3014 89
imp 3015 89
imp 2828 3016
imp 3017 89
imp 3018 89
imp 400 3019
imp 3020 89
imp 3021 89
imp 383 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 2437
imp 3003 3031
imp 2963 3032
imp 2936 3033
imp 2914 3034
all 3035
all 3036
+ 2829 1
= 3038 2829
imp 3039 89
all 3040
imp 3041 89
= 1520 1716
imp 3043 89
all 3044
imp 3045 89
= 1520 2189
imp 3047 89
all 3048
imp 3049 89
= 59 2287
imp 3051 89
all 3052
imp 3053 89
imp 2927 292
imp 3054 3055
all 3056
imp 3057 89
imp 3050 3058
imp 3059 89
imp 3060 89
imp 3046 3061
imp 3062 89
v n16
= 402 3064
imp 3065 89
all 3066
imp 3067 89
imp 3068 456
all 3069
all 3070
all 3071
s 2681
* 3073 5
s 3074
= 771 3075
imp 3076 89
all 3077
imp 3078 89
* 1 3075
+ 3080 142
= 17 3081
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
imp 3079 3086
imp 3087 89
imp 3088 89
imp 3072 3089
imp 3090 89
imp 3091 89
imp 400 3092
imp 3093 89
imp 3094 89
imp 383 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
= 874 2975
imp 3104 89
all 3105
imp 3106 89
+ 2980 127
= 17 3108
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
imp 3107 3113
imp 3114 89
imp 3115 89
imp 2972 3116
imp 3117 89
imp 3118 89
imp 400 3119
imp 3120 89
imp 3121 89
imp 383 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 2437
imp 3103 3131
imp 1640 3132
imp 3063 3133
imp 3042 3134
all 3135
all 3136
all 3137
+ 2973 1
= 3139 2973
imp 3140 89
all 3141
imp 3142 89
= 1520 2287
imp 3144 89
all 3145
imp 3146 89
= 59 2681
imp 3148 89
all 3149
imp 3150 89
imp 3151 2367
all 3152
imp 3153 89
imp 2362 3154
imp 3155 89
imp 3156 89
imp 3147 3157
imp 3158 89
v n17
= 402 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 456
all 3165
all 3166
all 3167
s 2820
* 3169 5
s 3170
= 771 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 142
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
imp 3184 89
imp 3168 3185
imp 3186 89
imp 3187 89
imp 400 3188
imp 3189 89
imp 3190 89
imp 383 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 2438
imp 1640 3200
imp 3159 3201
imp 3143 3202
all 3203
all 3204
all 3205
all 3206
= 2158 3073
imp 3208 89
all 3209
imp 3210 89
imp 3211 2441
all 3212
all 3213
all 3214
all 3215
all 3216
spec 2448 1237 2531
spec 3217 721 3218
spec 3207 288 3219
spec 3138 142 3220
spec 3037 127 3221
spec 2909 17 3222
spec 2765 5 3223
spec 107 1237 2531
mp 2626 3224 3225
mp 2621 3226 2531
mp 2600 3227 2531
mp 2573 3228 2531
mp 2402 3229 2531
mp 2462 2535 3230
mp 1437 3231 2531
intro 3232
intro 3233
intro 3234
intro 3235
intro 3236
gen 3237
gen 3238
gen 3239
gen 3240
gen 3241
gen 3242
gen 3243
intro 3244
= 2158 967
imp 3246 89
all 3247
imp 3248 89
imp 3249 2441
all 3250
all 3251
all 3252
all 3253
all 3254
all 3255
imp 2448 3256
all 3257
= 2158 0
imp 3259 89
all 3260
imp 3261 89
imp 3262 2441
all 3263
all 3264
all 3265
all 3266
all 3267
all 3268
ind 2448
= 2158 721
imp 3271 89
all 3272
imp 3273 89
spec 196 288 2531
= 2 721
imp 3276 89
all 3277
imp 3278 89
= 2622 0
imp 3280 89
all 3281
imp 3282 89
= 2622 5
imp 3284 89
all 3285
imp 3286 89
imp 112 3287
imp 3283 3288
= 2627 17
imp 3290 89
all 3291
imp 3292 89
= 2627 5
imp 3294 89
all 3295
imp 3296 89
imp 123 3297
imp 3293 3298
all 3299
spec 140 772 2531
spec 3300 0 3301
spec 3289 288 3302
mp 3262 3303 2531
spec 112 288 2531
mp 3279 3304 3305
mp 3274 3275 3306
intro 3307
dne 3308
intro 3309
intro 3310
intro 3311
intro 3312
intro 3313
gen 3314
gen 3315
gen 3316
gen 3317
gen 3318
gen 3319
mp 3269 3270 3320
= 288 0
imp 3322 89
= 7 899
imp 3324 89
all 3325
imp 3326 89
* 728 5
+ 3328 1
= 3329 721
imp 3330 89
imp 3327 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
= 246 721
imp 3339 89
all 3340
imp 3341 89
= 355 728
imp 3343 89
imp 354 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
all 3350
imp 3351 89
imp 250 3352
spec 367 142 2531
spec 3353 288 3354
= 0 288
imp 3356 89
= 0 1
imp 3358 89
imp 3359 250
imp 112 3360
spec 225 0 2531
spec 3361 288 3362
mp 3279 3363 3305
refl 0
law 3365
subst 206 0 288 2531 3366
mp 3322 2531 3367
intro 3368
mp 3357 3364 3369
mp 3342 3355 3370
spec 1128 1 2531
= 2632 288
imp 3373 89
all 3374
imp 3375 89
= 2632 142
imp 3377 89
all 3378
imp 3379 89
imp 292 2366
imp 2027 3381
all 3382
imp 3383 89
imp 3380 3384
imp 3385 89
imp 3386 89
imp 3376 3387
imp 3388 89
* 899 2820
+ 728 3390
= 402 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 456
all 3396
all 3397
all 3398
* 288 1716
+ 142 3400
s 3401
* 3402 5
s 3403
= 2158 3404
imp 3405 89
all 3406
imp 3407 89
* 1 3404
+ 3409 721
= 17 3410
imp 3411 89
all 3412
imp 3413 89
imp 3414 89
imp 3408 3415
imp 3416 89
imp 3417 89
imp 3399 3418
imp 3419 89
imp 3420 89
imp 400 3421
imp 3422 89
imp 3423 89
imp 383 3424
imp 3425 89
imp 3426 89
all 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
* 932 2964
+ 899 3433
= 402 3434
imp 3435 89
all 3436
imp 3437 89
imp 3438 456
all 3439
all 3440
all 3441
* 721 2287
+ 288 3443
s 3444
* 3445 5
s 3446
= 874 3447
imp 3448 89
all 3449
imp 3450 89
* 1 3447
+ 3452 127
= 17 3453
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
imp 3451 3458
imp 3459 89
imp 3460 89
imp 3442 3461
imp 3462 89
imp 3463 89
imp 400 3464
imp 3465 89
imp 3466 89
imp 383 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
= 2771 721
imp 3476 89
all 3477
imp 3478 89
= 2771 5
imp 3480 89
all 3481
imp 3482 89
imp 275 2612
imp 2366 3484
all 3485
imp 3486 89
imp 3483 3487
imp 3488 89
imp 3489 89
imp 3479 3490
imp 3491 89
imp 3475 3492
* 728 3064
+ 932 3494
= 402 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 456
all 3500
all 3501
all 3502
* 142 2681
+ 721 3504
s 3505
* 3506 5
s 3507
= 874 3508
imp 3509 89
all 3510
imp 3511 89
* 1 3508
+ 3513 127
= 17 3514
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
imp 3512 3519
imp 3520 89
imp 3521 89
imp 3503 3522
imp 3523 89
imp 3524 89
imp 400 3525
imp 3526 89
imp 3527 89
imp 383 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
= 2915 728
imp 3537 89
all 3538
imp 3539 89
= 2915 5
imp 3541 89
all 3542
imp 3543 89
imp 275 2644
imp 2612 3545
all 3546
imp 3547 89
imp 3544 3548
imp 3549 89
imp 3550 89
imp 3540 3551
imp 3552 89
imp 3536 3553
all 3554
imp 2027 2895
all 3556
imp 3557 89
imp 2894 3558
imp 3559 89
imp 3560 89
imp 3376 3561
imp 3562 89
= 2622 2831
imp 3564 89
all 3565
imp 3566 89
+ 2836 728
= 17 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
imp 3567 3573
imp 3574 89
imp 3575 89
imp 2828 3576
imp 3577 89
imp 3578 89
imp 400 3579
imp 3580 89
imp 3581 89
imp 383 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
= 2627 2975
imp 3591 89
all 3592
imp 3593 89
+ 2980 899
= 17 3595
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
imp 3594 3600
imp 3601 89
imp 3602 89
imp 2972 3603
imp 3604 89
imp 3605 89
imp 400 3606
imp 3607 89
imp 3608 89
imp 383 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 2366 1429
all 3618
imp 3619 89
imp 275 3620
imp 3621 89
imp 3622 89
imp 2027 3623
imp 3624 89
* 728 3160
+ 2189 3626
= 402 3627
imp 3628 89
all 3629
imp 3630 89
imp 3631 456
all 3632
all 3633
all 3634
* 142 2820
+ 728 3636
s 3637
* 3638 5
s 3639
= 874 3640
imp 3641 89
all 3642
imp 3643 89
* 1 3640
+ 3645 127
= 17 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3644 3651
imp 3652 89
imp 3653 89
imp 3635 3654
imp 3655 89
imp 3656 89
imp 400 3657
imp 3658 89
imp 3659 89
imp 383 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
= 546 899
imp 3669 89
all 3670
imp 3671 89
imp 2644 2331
all 3673
imp 3674 89
imp 1462 3675
imp 3676 89
imp 3677 89
imp 3672 3678
imp 3679 89
imp 3668 3680
all 3681
all 3682
imp 3625 3683
imp 1350 3684
imp 3617 3685
= 2766 3075
imp 3687 89
all 3688
imp 3689 89
+ 3080 932
= 17 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3690 3696
imp 3697 89
imp 3698 89
imp 3072 3699
imp 3700 89
imp 3701 89
imp 400 3702
imp 3703 89
imp 3704 89
imp 383 3705
imp 3706 89
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 2612 1429
all 3714
imp 3715 89
imp 275 3716
imp 3717 89
imp 3718 89
imp 2366 3719
imp 3720 89
v n18
* 728 3722
+ 1716 3723
= 402 3724
imp 3725 89
all 3726
imp 3727 89
imp 3728 456
all 3729
all 3730
all 3731
* 142 2964
+ 899 3733
s 3734
* 3735 5
s 3736
= 874 3737
imp 3738 89
all 3739
imp 3740 89
* 1 3737
+ 3742 127
= 17 3743
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
imp 3741 3748
imp 3749 89
imp 3750 89
imp 3732 3751
imp 3752 89
imp 3753 89
imp 400 3754
imp 3755 89
imp 3756 89
imp 383 3757
imp 3758 89
imp 3759 89
all 3760
imp 3761 89
imp 3762 89
all 3763
imp 3764 89
= 546 932
imp 3766 89
all 3767
imp 3768 89
imp 2783 2331
all 3770
imp 3771 89
imp 1462 3772
imp 3773 89
imp 3774 89
imp 3769 3775
imp 3776 89
imp 3765 3777
all 3778
all 3779
imp 3721 3780
imp 1267 3781
imp 3713 3782
all 3783
= 1613 3171
imp 3785 89
all 3786
imp 3787 89
+ 3176 288
= 17 3789
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 3788 3794
imp 3795 89
imp 3796 89
imp 3168 3797
imp 3798 89
imp 3799 89
imp 400 3800
imp 3801 89
imp 3802 89
imp 383 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
= 771 2199
imp 3812 89
all 3813
imp 3814 89
+ 2204 142
= 17 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3815 3821
imp 3822 89
imp 3823 89
imp 2197 3824
imp 3825 89
imp 3826 89
imp 400 3827
imp 3828 89
imp 3829 89
imp 383 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
v n19
* 728 3839
+ 2287 3840
= 402 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 456
all 3846
all 3847
all 3848
* 142 3064
+ 932 3850
s 3851
* 3852 5
s 3853
= 874 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 127
= 17 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
imp 3867 89
imp 3849 3868
imp 3869 89
imp 3870 89
imp 400 3871
imp 3872 89
imp 3873 89
imp 383 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 2339
all 3883
all 3884
imp 1437 3885
imp 3838 3886
imp 3811 3887
all 3888
all 3889
= 402 3722
imp 3891 89
all 3892
imp 3893 89
imp 3894 456
all 3895
all 3896
all 3897
s 2964
* 3899 5
s 3900
= 1613 3901
imp 3902 89
all 3903
imp 3904 89
* 1 3901
+ 3906 288
= 17 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3905 3912
imp 3913 89
imp 3914 89
imp 3898 3915
imp 3916 89
imp 3917 89
imp 400 3918
imp 3919 89
imp 3920 89
imp 383 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
v n20
* 728 3930
+ 1716 3931
= 402 3932
imp 3933 89
all 3934
imp 3935 89
imp 3936 456
all 3937
all 3938
all 3939
* 142 3160
+ 899 3941
s 3942
* 3943 5
s 3944
= 874 3945
imp 3946 89
all 3947
imp 3948 89
* 1 3945
+ 3950 127
= 17 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3949 3956
imp 3957 89
imp 3958 89
imp 3940 3959
imp 3960 89
imp 3961 89
imp 400 3962
imp 3963 89
imp 3964 89
imp 383 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 2339
all 3974
all 3975
imp 1437 3976
imp 1267 3977
imp 3929 3978
all 3979
all 3980
all 3981
spec 2349 899 2531
spec 3982 5 3983
spec 3890 142 3984
spec 3784 1 3985
spec 3686 288 3986
mp 3590 3987 2531
mp 1125 3988 2531
imp 2027 2366
imp 275 3990
all 3991
imp 3992 89
imp 3376 3993
imp 3994 89
imp 3995 89
imp 2894 3996
imp 3997 89
imp 2366 275
imp 300 3999
all 4000
imp 4001 89
imp 2027 4002
imp 4003 89
imp 4004 89
imp 275 4005
imp 4006 89
imp 4007 3625
spec 1448 1 2531
spec 1447 142 4009
spec 4008 288 4010
= 2771 17
imp 4012 89
all 4013
imp 4014 89
imp 2783 2612
imp 300 4016
all 4017
imp 4018 89
imp 2775 4019
imp 4020 89
imp 4021 89
imp 4015 4022
imp 4023 89
= 184 2189
imp 4025 89
all 4026
imp 4027 89
= 874 1716
imp 4029 89
all 4030
imp 4031 89
= 2915 127
imp 4033 89
all 4034
imp 4035 89
imp 2927 2644
imp 296 4037
all 4038
imp 4039 89
imp 2919 4040
imp 4041 89
imp 4042 89
imp 4036 4043
imp 4044 89
= 2766 2692
imp 4046 89
all 4047
imp 4048 89
+ 2697 932
= 17 4050
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
imp 4049 4055
imp 4056 89
imp 4057 89
imp 2689 4058
imp 4059 89
imp 4060 89
imp 400 4061
imp 4062 89
imp 4063 89
imp 383 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 300 3484
all 4073
imp 4074 89
imp 3483 4075
imp 4076 89
imp 4077 89
imp 4015 4078
imp 4079 89
imp 3130 4080
imp 1350 4081
imp 4072 4082
imp 4045 4083
imp 4032 4084
= 771 2287
imp 4086 89
all 4087
imp 4088 89
* 932 1
= 4090 142
imp 4091 89
all 4092
imp 4093 89
= 4090 1716
imp 4095 89
all 4096
imp 4097 89
imp 3054 2783
imp 292 4099
all 4100
imp 4101 89
imp 4098 4102
imp 4103 89
imp 4104 89
imp 4094 4105
imp 4106 89
= 2910 2831
imp 4108 89
all 4109
imp 4110 89
+ 2836 2189
= 17 4112
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
imp 4111 4117
imp 4118 89
imp 4119 89
imp 2828 4120
imp 4121 89
imp 4122 89
imp 400 4123
imp 4124 89
imp 4125 89
imp 383 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
= 874 3075
imp 4135 89
all 4136
imp 4137 89
+ 3080 127
= 17 4139
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 4138 4144
imp 4145 89
imp 4146 89
imp 3072 4147
imp 4148 89
imp 4149 89
imp 400 4150
imp 4151 89
imp 4152 89
imp 383 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
= 2915 17
imp 4162 89
all 4163
imp 4164 89
imp 300 3545
all 4166
imp 4167 89
imp 3544 4168
imp 4169 89
imp 4170 89
imp 4165 4171
imp 4172 89
imp 4161 4173
imp 1267 4174
imp 4134 4175
imp 4107 4176
imp 4089 4177
all 4178
= 1613 2681
imp 4180 89
all 4181
imp 4182 89
* 2189 1
= 4184 288
imp 4185 89
all 4186
imp 4187 89
= 4184 2287
imp 4189 89
all 4190
imp 4191 89
imp 3151 2927
imp 2027 4193
all 4194
imp 4195 89
imp 4192 4196
imp 4197 89
imp 4198 89
imp 4188 4199
imp 4200 89
= 1613 2975
imp 4202 89
all 4203
imp 4204 89
+ 2980 288
= 17 4206
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
imp 4205 4211
imp 4212 89
imp 4213 89
imp 2972 4214
imp 4215 89
imp 4216 89
imp 400 4217
imp 4218 89
imp 4219 89
imp 383 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
= 874 3171
imp 4229 89
all 4230
imp 4231 89
+ 3176 127
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 89
imp 3168 4241
imp 4242 89
imp 4243 89
imp 400 4244
imp 4245 89
imp 4246 89
imp 383 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4255 2437
imp 3838 4256
imp 4228 4257
imp 4201 4258
imp 4183 4259
all 4260
all 4261
= 2158 2820
imp 4263 89
all 4264
imp 4265 89
= 1520 2681
imp 4267 89
all 4268
imp 4269 89
= 59 2820
imp 4271 89
all 4272
imp 4273 89
imp 4274 292
imp 2366 4275
all 4276
imp 4277 89
imp 4270 4278
imp 4279 89
imp 4280 89
imp 2358 4281
imp 4282 89
= 874 3901
imp 4284 89
all 4285
imp 4286 89
+ 3906 127
= 17 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4287 4293
imp 4294 89
imp 4295 89
imp 3898 4296
imp 4297 89
imp 4298 89
imp 400 4299
imp 4300 89
imp 4301 89
imp 383 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 2437
imp 2402 4311
imp 1640 4312
imp 4283 4313
imp 4266 4314
all 4315
all 4316
all 4317
= 2622 2964
imp 4319 89
all 4320
imp 4321 89
= 1520 728
imp 4323 89
all 4324
imp 4325 89
imp 2612 2367
all 4327
imp 4328 89
imp 2362 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
= 771 2545
imp 4335 89
all 4336
imp 4337 89
+ 2550 142
= 17 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4338 4344
imp 4345 89
imp 4346 89
imp 2543 4347
imp 4348 89
imp 4349 89
imp 400 4350
imp 4351 89
imp 4352 89
imp 383 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 2438
imp 1640 4362
imp 4334 4363
imp 4322 4364
all 4365
all 4366
all 4367
all 4368
= 2158 3064
imp 4370 89
all 4371
imp 4372 89
imp 4373 2441
all 4374
all 4375
all 4376
all 4377
all 4378
spec 4379 5 2531
spec 4369 899 4380
spec 4318 721 4381
spec 4262 288 4382
spec 4179 1 4383
spec 4085 142 4384
+ 932 1
= 4386 2189
imp 4387 89
all 4388
imp 4389 89
= 184 932
imp 4391 89
all 4392
imp 4393 89
= 874 2189
imp 4395 89
all 4396
imp 4397 89
+ 2189 1
= 4399 5
imp 4400 89
all 4401
imp 4402 89
= 874 5
imp 4404 89
all 4405
imp 4406 89
imp 4403 4407
imp 4398 4408
= 771 17
imp 4410 89
all 4411
imp 4412 89
= 771 5
imp 4414 89
all 4415
imp 4416 89
imp 123 4417
imp 4413 4418
all 4419
spec 140 6 2531
spec 4420 899 4421
spec 4409 932 4422
mp 4394 4423 2531
= 2766 2690
imp 4425 89
all 4426
imp 4427 89
= 2910 6
imp 4429 89
all 4430
imp 4431 89
imp 4432 4403
spec 560 899 2531
spec 4433 932 4434
mp 4428 4435 2531
mp 4390 4424 4436
mp 4028 4385 4437
imp 2644 4016
all 4439
imp 4440 89
imp 2775 4441
imp 4442 89
imp 4443 89
imp 2779 4444
imp 4445 89
* 2189 5
+ 932 4447
+ 127 4184
= 4448 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
* 1716 5
+ 2189 4457
* 1716 1
+ 142 4459
= 4458 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 2927 275
imp 2783 4468
all 4469
imp 4470 89
imp 2783 4471
imp 4472 89
imp 4473 89
imp 2644 4474
imp 4475 89
imp 296 4468
all 4477
imp 4478 89
imp 2783 4479
imp 4480 89
imp 4481 89
imp 300 4482
imp 4483 89
imp 4476 4484
imp 4467 4485
* 2287 5
+ 1716 4487
* 2287 1
+ 127 4489
= 4488 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 3054 275
imp 2927 4498
all 4499
imp 4500 89
imp 2927 4501
imp 4502 89
imp 4503 89
imp 2783 4504
imp 4505 89
imp 300 4498
all 4507
imp 4508 89
imp 2927 4509
imp 4510 89
imp 4511 89
imp 275 4512
imp 4513 89
imp 4506 4514
imp 4497 4515
all 4516
* 2681 5
+ 142 4518
* 2681 1
+ 127 4520
= 4519 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 3151 275
imp 296 4529
all 4530
imp 4531 89
imp 3054 4532
imp 4533 89
imp 4534 89
imp 300 4535
imp 4536 89
imp 300 4529
all 4538
imp 4539 89
imp 3054 4540
imp 4541 89
imp 4542 89
imp 275 4543
imp 4544 89
imp 4537 4545
imp 4528 4546
all 4547
all 4548
spec 1576 899 2531
spec 4549 728 4550
spec 4517 5 4551
spec 4486 721 4552
* 932 0
+ 899 4554
+ 17 4090
= 4555 4556
imp 4557 89
all 4558
imp 4559 89
spec 4454 0 2531
* 899 0
+ 728 4562
* 899 17
+ 5 4564
= 4563 4565
spec 4558 17 2531
= 4555 1
= 899 1
+ 4564 5
* 932 127
+ 4571 17
= 4572 1
* 17 899
+ 5 4574
+ 17 4571
= 1 4576
= 4576 25
* 1 932
= 4090 4579
spec 66 899 2531
spec 4580 17 4581
refl 4565
law 4583
subst 4578 4564 4574 4582 4584
subst 4577 4565 4575 4585 4584
+ 4574 5
* 127 932
+ 4588 1
+ 1 4588
= 4589 4590
spec 15 4574 2531
spec 4591 5 4592
= 4572 42
refl 4570
law 4595
subst 4594 4564 4574 4582 4596
subst 4573 4587 4575 4593 4597
subst 4573 4575 4565 4586 4598
= 1 4572
subst 4600 4570 728 2531 4596
subst 4569 4570 4565 4599 4601
+ 728 0
add0 728
law 4604
+ 899 1
= 4555 4606
mul0 899
law 4608
refl 4563
law 4610
subst 4607 4562 0 4609 4611
subst 4568 4603 728 4605 4612
subst 4568 728 4565 4602 4613
mp 4566 4567 4614
intro 4615
mp 4560 4561 4616
intro 4617
mp 4456 4553 4618
imp 2783 275
imp 2927 4620
all 4621
imp 4622 89
imp 2644 4623
imp 4624 89
imp 4625 89
imp 2783 4626
imp 4627 89
imp 4628 4476
imp 3054 1429
all 4630
imp 4631 89
imp 275 4632
imp 4633 89
imp 4634 89
imp 2927 4635
imp 4636 89
imp 4637 4514
all 4638
spec 1448 899 2531
spec 4639 728 4640
spec 4629 721 4641
mp 2792 4642 2531
mp 4446 4619 4643
mp 4024 4438 4644
mp 2819 4645 2531
mp 1125 4646 2531
mp 3590 4647 2531
mp 3998 4011 4648
mp 3563 3989 4649
spec 3555 17 4650
spec 3493 127 4651
= 402 721
imp 4653 89
all 4654
imp 4655 89
imp 4656 456
all 4657
all 4658
all 4659
* 332 5
s 4661
= 2622 4662
imp 4663 89
all 4664
imp 4665 89
* 1 4662
+ 4667 728
= 17 4668
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 4666 4673
imp 4674 89
imp 4675 89
imp 4660 4676
imp 4677 89
imp 4678 89
imp 400 4679
imp 4680 89
imp 4681 89
imp 383 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
subst 4569 4570 4575 4598 4601
subst 4690 728 4575 4691 2531
mp 3432 4652 4692
mp 3389 2531 4693
intro 4694
gen 4695
mp 1127 3372 4696
intro 4697
dne 4698
intro 4699
mp 3330 2531 2531
intro 4701
intro 4702
mp 3332 2531 4703
intro 4704
dne 4705
mp 3330 4700 4706
intro 4707
mp 3327 2531 2531
intro 4709
intro 4710
mp 3332 2531 4711
intro 4712
dne 4713
mp 3327 4708 4714
intro 4715
mp 3333 4716 2531
mp 2479 2531 4717
intro 4718
gen 4719
mp 3335 2531 4720
intro 4721
dne 4722
mp 2462 2531 4723
intro 4724
gen 4725
mp 3338 3371 4726
intro 4727
dne 4728
mp 2437 2531 4729
intro 4730
= 1520 5
imp 4732 89
all 4733
imp 4734 89
imp 275 2454
all 4736
imp 4737 89
imp 2453 4738
imp 4739 89
imp 4740 89
imp 4735 4741
imp 4742 89
= 771 370
imp 4744 89
all 4745
imp 4746 89
+ 375 142
= 17 4748
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4747 4753
imp 4754 89
imp 4755 89
imp 460 4756
imp 4757 89
imp 4758 89
imp 400 4759
imp 4760 89
imp 4761 89
imp 383 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
spec 1157 5 2531
= 1613 4662
imp 4772 89
all 4773
imp 4774 89
+ 4667 288
= 17 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 4775 4781
imp 4782 89
imp 4783 89
imp 4660 4784
imp 4785 89
imp 4786 89
imp 400 4787
imp 4788 89
imp 4789 89
imp 383 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
subst 4798 288 0 2531 2531
mp 4770 4771 4799
refl 5
law 4801
subst 1854 5 0 4800 4802
imp 102 1429
all 4804
imp 4805 89
imp 275 4806
imp 4807 89
imp 4808 89
imp 102 4809
imp 4810 89
= 874 2160
imp 4812 89
all 4813
imp 4814 89
+ 2165 127
= 17 4816
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
imp 4815 4821
imp 4822 89
imp 4823 89
imp 2157 4824
imp 4825 89
imp 4826 89
imp 400 4827
imp 4828 89
imp 4829 89
imp 383 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 119
imp 2402 4839
imp 2747 119
imp 4361 4841
all 4842
spec 1354 142 2531
spec 4843 1 4844
spec 4840 17 4845
mp 2429 4846 2531
= 2158 4662
imp 4848 89
all 4849
imp 4850 89
+ 4667 721
= 17 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4851 4857
imp 4858 89
imp 4859 89
imp 4660 4860
imp 4861 89
imp 4862 89
imp 400 4863
imp 4864 89
imp 4865 89
imp 383 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
= 1 288
= 1520 0
imp 4876 89
all 4877
imp 4878 89
imp 102 2367
all 4880
imp 4881 89
imp 2362 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4886 89
= 1487 0
imp 4888 89
all 4889
imp 4890 89
= 1487 288
imp 4892 89
all 4893
imp 4894 89
imp 2027 2027
imp 102 4896
all 4897
imp 4898 89
imp 4895 4899
imp 4900 89
imp 4901 89
imp 4891 4902
imp 4903 89
= 2632 0
imp 4905 89
all 4906
imp 4907 89
= 2632 721
imp 4909 89
all 4910
imp 4911 89
imp 2366 2366
imp 102 4913
all 4914
imp 4915 89
imp 4912 4916
imp 4917 89
imp 4918 89
imp 4908 4919
imp 4920 89
imp 102 3999
all 4922
imp 4923 89
imp 2027 4924
imp 4925 89
imp 4926 89
imp 102 4927
imp 4928 89
= 288 1
imp 4929 4930
imp 4921 4931
= 70 0
imp 4933 89
all 4934
imp 4935 89
= 70 728
imp 4937 89
all 4938
imp 4939 89
imp 2612 300
imp 102 4941
all 4942
imp 4943 89
imp 4940 4944
imp 4945 89
imp 4946 89
imp 4936 4947
imp 4948 89
imp 2612 275
imp 102 4950
all 4951
imp 4952 89
imp 2366 4953
imp 4954 89
imp 4955 89
imp 102 4956
imp 4957 89
imp 4958 119
imp 4949 4959
all 4960
imp 102 301
all 4962
imp 4963 89
imp 287 4964
imp 4965 89
imp 4966 89
imp 4936 4967
imp 4968 89
imp 102 310
all 4970
imp 4971 89
imp 300 4972
imp 4973 89
imp 4974 89
imp 102 4975
imp 4976 89
imp 4977 119
imp 4969 4978
all 4979
all 4980
spec 323 0 2531
spec 4981 142 4982
spec 4961 142 4983
spec 4932 127 4984
spec 1831 142 2531
mp 4904 4985 4986
imp 275 2613
all 4988
imp 4989 89
imp 2608 4990
imp 4991 89
imp 4992 89
imp 2751 4993
imp 4994 89
subst 4995 288 0 2531 2531
mp 4887 4987 4996
refl 142
law 4998
subst 4875 142 127 4997 4999
subst 4874 127 142 5000 2531
mp 2227 4847 5001
spec 1831 1 2531
subst 4811 1 17 5002 5003
subst 4743 0 5 4803 5004
mp 2437 2531 5005
intro 5006
mp 3323 4731 5007
intro 5008
dne 5009
intro 5010
intro 5011
intro 5012
intro 5013
intro 5014
gen 5015
gen 5016
gen 5017
gen 5018
gen 5019
gen 5020
intro 5021
gen 5022
mp 3258 3321 5023
mp 2449 3245 5024
intro 5025
* 967 2287
+ 1716 5027
= 402 5028
imp 5029 89
all 5030
imp 5031 89
imp 5032 456
all 5033
all 5034
all 5035
* 770 932
+ 899 5037
s 5038
* 5039 5
s 5040
= 874 5041
imp 5042 89
all 5043
imp 5044 89
* 1 5041
+ 5046 127
= 17 5047
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
imp 5045 5052
imp 5053 89
imp 5054 89
imp 5036 5055
imp 5056 89
imp 5057 89
imp 400 5058
imp 5059 89
imp 5060 89
imp 383 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 2339
all 5070
imp 2341 5071
all 5072
* 0 1716
+ 2189 5074
= 402 5075
imp 5076 89
all 5077
imp 5078 89
imp 5079 456
all 5080
all 5081
all 5082
* 0 899
+ 728 5084
s 5085
* 5086 5
s 5087
= 874 5088
imp 5089 89
all 5090
imp 5091 89
* 1 5088
+ 5093 127
= 17 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5092 5099
imp 5100 89
imp 5101 89
imp 5083 5102
imp 5103 89
imp 5104 89
imp 400 5105
imp 5106 89
imp 5107 89
imp 383 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 275 300
imp 292 5117
all 5118
imp 5119 89
imp 261 5120
imp 5121 89
imp 5122 89
imp 283 5123
imp 5124 89
imp 5116 5125
all 5126
ind 2341
= 127 1
imp 4838 5129
imp 2188 5130
spec 4843 17 4844
spec 5131 1 5132
mp 2227 5133 2531
= 771 4662
imp 5135 89
all 5136
imp 5137 89
+ 4667 142
= 17 5139
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
imp 5138 5144
imp 5145 89
imp 5146 89
imp 4660 5147
imp 5148 89
imp 5149 89
imp 400 5150
imp 5151 89
imp 5152 89
imp 383 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
* 0 288
+ 142 5162
* 0 721
+ 288 5164
= 5165 1
+ 142 0
add0 142
law 5168
+ 288 1
= 5165 5170
spec 49 288 2531
refl 5163
law 5173
subst 5171 5162 0 5172 5174
subst 5166 5167 142 5169 5175
subst 5161 5163 142 5176 2531
mp 2429 5134 5177
subst 2339 17 1 5178 2531
intro 5179
gen 5180
mp 5127 5128 5181
* 899 2681
+ 2287 5183
= 402 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 456
all 5189
all 5190
all 5191
* 288 2189
+ 932 5193
s 5194
* 5195 5
s 5196
= 874 5197
imp 5198 89
all 5199
imp 5200 89
* 1 5197
+ 5202 127
= 17 5203
imp 5204 89
all 5205
imp 5206 89
imp 5207 89
imp 5201 5208
imp 5209 89
imp 5210 89
imp 5192 5211
imp 5212 89
imp 5213 89
imp 400 5214
imp 5215 89
imp 5216 89
imp 383 5217
imp 5218 89
imp 5219 89
all 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
* 5 721
+ 288 5228
spec 1128 5229 2531
imp 2366 2454
all 5231
imp 5232 89
imp 2453 5233
imp 5234 89
imp 5235 89
imp 2358 5236
imp 5237 89
imp 275 292
imp 2366 5239
all 5240
imp 5241 89
imp 4735 5242
imp 5243 89
imp 5244 89
imp 2358 5245
imp 5246 89
+ 5184 2681
= 402 5248
imp 5249 89
all 5250
imp 5251 89
imp 5252 456
all 5253
all 5254
all 5255
+ 5194 2189
s 5257
* 5258 5
s 5259
= 771 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 142
= 17 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
imp 5273 89
imp 5256 5274
imp 5275 89
imp 5276 89
imp 400 5277
imp 5278 89
imp 5279 89
imp 383 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
= 2627 2692
imp 5289 89
all 5290
imp 5291 89
+ 2697 899
= 17 5293
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
imp 5292 5298
imp 5299 89
imp 5300 89
imp 2689 5301
imp 5302 89
imp 5303 89
imp 400 5304
imp 5305 89
imp 5306 89
imp 383 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
= 2766 2831
imp 5316 89
all 5317
imp 5318 89
+ 2836 932
= 17 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5319 5325
imp 5326 89
imp 5327 89
imp 2828 5328
imp 5329 89
imp 5330 89
imp 400 5331
imp 5332 89
imp 5333 89
imp 383 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
* 932 2820
+ 2681 5343
= 402 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 456
all 5349
all 5350
all 5351
* 721 1716
+ 2189 5353
s 5354
* 5355 5
s 5356
= 771 5357
imp 5358 89
all 5359
imp 5360 89
* 1 5357
+ 5362 142
= 17 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5361 5368
imp 5369 89
imp 5370 89
imp 5352 5371
imp 5372 89
imp 5373 89
imp 400 5374
imp 5375 89
imp 5376 89
imp 383 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
+ 5344 2820
= 402 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 456
all 5391
all 5392
all 5393
+ 5354 1716
s 5395
* 5396 5
s 5397
= 1613 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 288
= 17 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
imp 5411 89
imp 5394 5412
imp 5413 89
imp 5414 89
imp 400 5415
imp 5416 89
imp 5417 89
imp 383 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 2612 310
all 5427
imp 5428 89
imp 300 5429
imp 5430 89
imp 5431 89
imp 2366 5432
imp 5433 89
imp 3721 5434
imp 5426 5435
imp 5385 5436
imp 5342 5437
= 2910 2975
imp 5439 89
all 5440
imp 5441 89
+ 2980 2189
= 17 5443
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
imp 5442 5448
imp 5449 89
imp 5450 89
imp 2972 5451
imp 5452 89
imp 5453 89
imp 400 5454
imp 5455 89
imp 5456 89
imp 383 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
* 2189 2964
+ 2820 5466
= 402 5467
imp 5468 89
all 5469
imp 5470 89
imp 5471 456
all 5472
all 5473
all 5474
s 2289
* 5476 5
s 5477
= 1613 5478
imp 5479 89
all 5480
imp 5481 89
* 1 5478
+ 5483 288
= 17 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5482 5489
imp 5490 89
imp 5491 89
imp 5475 5492
imp 5493 89
imp 5494 89
imp 400 5495
imp 5496 89
imp 5497 89
imp 383 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
+ 5467 2964
= 402 5507
imp 5508 89
all 5509
imp 5510 89
imp 5511 456
all 5512
all 5513
all 5514
+ 2289 2287
s 5516
* 5517 5
s 5518
= 771 5519
imp 5520 89
all 5521
imp 5522 89
* 1 5519
+ 5524 142
= 17 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
imp 5523 5530
imp 5531 89
imp 5532 89
imp 5515 5533
imp 5534 89
imp 5535 89
imp 400 5536
imp 5537 89
imp 5538 89
imp 383 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 2644 310
all 5548
imp 5549 89
imp 300 5550
imp 5551 89
imp 5552 89
imp 2612 5553
imp 5554 89
imp 2644 1429
all 5556
imp 5557 89
imp 275 5558
imp 5559 89
imp 5560 89
imp 2612 5561
imp 5562 89
imp 5555 5563
imp 5547 5564
imp 5506 5565
imp 5465 5566
all 5567
= 3038 3075
imp 5569 89
all 5570
imp 5571 89
+ 3080 1716
= 17 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5572 5578
imp 5579 89
imp 5580 89
imp 3072 5581
imp 5582 89
imp 5583 89
imp 400 5584
imp 5585 89
imp 5586 89
imp 383 5587
imp 5588 89
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
all 5593
imp 5594 89
* 1716 3064
+ 2964 5596
= 402 5597
imp 5598 89
all 5599
imp 5600 89
imp 5601 456
all 5602
all 5603
all 5604
s 5184
* 5606 5
s 5607
= 1613 5608
imp 5609 89
all 5610
imp 5611 89
* 1 5608
+ 5613 288
= 17 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5612 5619
imp 5620 89
imp 5621 89
imp 5605 5622
imp 5623 89
imp 5624 89
imp 400 5625
imp 5626 89
imp 5627 89
imp 383 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
+ 5597 3064
= 402 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 456
all 5642
all 5643
all 5644
s 5248
* 5646 5
s 5647
= 771 5648
imp 5649 89
all 5650
imp 5651 89
* 1 5648
+ 5653 142
= 17 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5652 5659
imp 5660 89
imp 5661 89
imp 5645 5662
imp 5663 89
imp 5664 89
imp 400 5665
imp 5666 89
imp 5667 89
imp 383 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 2783 310
all 5677
imp 5678 89
imp 300 5679
imp 5680 89
imp 5681 89
imp 2644 5682
imp 5683 89
imp 2783 1429
all 5685
imp 5686 89
imp 275 5687
imp 5688 89
imp 5689 89
imp 2644 5690
imp 5691 89
imp 5684 5692
imp 5676 5693
imp 5636 5694
imp 5595 5695
all 5696
all 5697
= 2158 3171
imp 5699 89
all 5700
imp 5701 89
+ 3176 721
= 17 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5702 5708
imp 5709 89
imp 5710 89
imp 3168 5711
imp 5712 89
imp 5713 89
imp 400 5714
imp 5715 89
imp 5716 89
imp 383 5717
imp 5718 89
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
all 5723
imp 5724 89
* 2287 3160
+ 3064 5726
= 402 5727
imp 5728 89
all 5729
imp 5730 89
imp 5731 456
all 5732
all 5733
all 5734
s 5344
* 5736 5
s 5737
= 1613 5738
imp 5739 89
all 5740
imp 5741 89
* 1 5738
+ 5743 288
= 17 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5742 5749
imp 5750 89
imp 5751 89
imp 5735 5752
imp 5753 89
imp 5754 89
imp 400 5755
imp 5756 89
imp 5757 89
imp 383 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
+ 5727 3160
= 402 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 456
all 5772
all 5773
all 5774
s 5386
* 5776 5
s 5777
= 771 5778
imp 5779 89
all 5780
imp 5781 89
* 1 5778
+ 5783 142
= 17 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5782 5789
imp 5790 89
imp 5791 89
imp 5775 5792
imp 5793 89
imp 5794 89
imp 400 5795
imp 5796 89
imp 5797 89
imp 383 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 2277
imp 5766 5807
imp 5725 5808
all 5809
all 5810
all 5811
= 2158 3901
imp 5813 89
all 5814
imp 5815 89
+ 3906 721
= 17 5817
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
imp 5816 5822
imp 5823 89
imp 5824 89
imp 3898 5825
imp 5826 89
imp 5827 89
imp 400 5828
imp 5829 89
imp 5830 89
imp 383 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
+ 2189 3722
= 402 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 456
all 5845
all 5846
all 5847
+ 728 2964
s 5849
* 5850 5
s 5851
= 771 5852
imp 5853 89
all 5854
imp 5855 89
* 1 5852
+ 5857 142
= 17 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
imp 5865 89
imp 5848 5866
imp 5867 89
imp 5868 89
imp 400 5869
imp 5870 89
imp 5871 89
imp 383 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 2277
imp 2227 5881
imp 5839 5882
all 5883
all 5884
all 5885
all 5886
* 17 728
+ 721 5888
spec 2285 728 2531
spec 5887 5889 5890
spec 5812 288 5891
spec 5698 1 5892
spec 5568 5 5893
spec 5438 127 5894
mp 5315 5895 2531
mp 5225 5896 2531
+ 721 893
+ 5889 728
* 332 899
+ 728 5900
= 5901 1
+ 721 728
+ 5888 5903
* 127 899
+ 728 5905
+ 5906 899
= 1 5907
= 5907 1
+ 5888 721
+ 5910 728
+ 5905 728
+ 5912 1
+ 728 1
+ 5905 5914
= 5913 5915
+ 2298 5
+ 5917 1
+ 2298 8
= 5918 5919
all 5920
spec 23 5888 2531
spec 5921 721 5922
spec 5916 728 5923
+ 1 899
= 5907 5925
+ 1 728
= 5914 5927
spec 15 721 2531
spec 5928 5888 5929
refl 5899
law 5931
subst 5926 5889 5910 5930 5932
subst 5909 5911 5904 5924 5933
subst 5908 5899 5904 5934 5932
+ 5888 728
+ 721 5936
+ 5905 1
+ 728 5938
= 5939 5915
+ 899 8
+ 5 4606
= 5941 5942
all 5943
spec 34 721 2531
spec 5944 5888 5945
spec 5940 728 5946
= 5901 5914
= 5900 1
+ 51 17
* 5950 728
+ 51 127
* 5952 899
= 5953 1
+ 728 5888
= 4606 5925
spec 15 728 2531
spec 5956 5888 5957
* 51 728
+ 5959 5888
* 51 899
+ 5961 5905
+ 1 5905
= 5962 5963
spec 56 728 2531
refl 5960
law 5966
subst 5964 5959 728 5965 5967
* 5952 1
+ 55 546
= 5969 5970
+ 51 5
* 5972 1
+ 55 59
= 5973 5974
all 5975
spec 80 51 2531
spec 5976 17 5977
spec 5971 728 5978
subst 5954 5960 5955 5968 5979
subst 5954 5955 5936 5958 5980
* 1 899
= 5900 5982
= 332 1
+ 17 51
+ 1 127
= 128 5986
spec 15 17 2531
spec 5987 51 5988
+ 127 51
= 1 5990
= 5990 1
+ 17 0
s 5993
+ 127 0
s 5995
= 5996 208
add0 17
law 5998
refl 5994
law 6000
subst 5997 5993 17 5999 6001
addS 17 0
law 6003
subst 5992 5994 183 6002 6004
refl 5985
law 6006
subst 5991 5985 183 6005 6007
subst 5984 5985 5950 5989 6008
refl 893
law 6010
subst 5983 183 5950 6009 6011
subst 5949 5951 5936 5981 6012
refl 5898
law 6014
subst 5948 893 5936 6013 6015
subst 5902 5937 5904 5947 6016
subst 5902 5904 5899 5935 6017
subst 4798 5898 5899 6018 2531
mp 5288 5897 6019
= 874 5357
imp 6021 89
all 6022
imp 6023 89
+ 5362 127
= 17 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6024 6030
imp 6031 89
imp 6032 89
imp 5352 6033
imp 6034 89
imp 6035 89
imp 400 6036
imp 6037 89
imp 6038 89
imp 383 6039
imp 6040 89
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 2612 2752
all 6048
imp 6049 89
imp 2751 6050
imp 6051 89
imp 6052 89
imp 2604 6053
imp 6054 89
imp 6047 6055
spec 6056 1 2531
mp 5225 6057 2531
mp 5247 6020 6058
mp 5238 2531 6059
intro 6060
gen 6061
mp 5227 5230 6062
intro 6063
dne 6064
intro 6065
gen 6066
intro 6067
gen 6068
mp 5073 5182 6069
intro 6070
intro 6071
intro 6072
gen 6073
gen 6074
gen 6075
gen 6076
gen 6077
mp 2350 5026 6078
intro 6079
= 142 0
imp 6081 89
= 288 208
imp 6083 89
all 6084
spec 213 142 2531
mp 6082 6086 2531
imp 2027 301
all 6088
imp 6089 89
imp 287 6090
imp 6091 89
imp 6092 89
imp 2486 6093
imp 6094 89
= 546 721
imp 6096 89
all 6097
imp 6098 89
imp 2366 2028
all 6100
imp 6101 89
imp 2023 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
= 402 3169
imp 6108 89
all 6109
imp 6110 89
imp 6111 456
all 6112
all 6113
all 6114
s 2829
* 6116 5
s 6117
= 874 6118
imp 6119 89
all 6120
imp 6121 89
* 1 6118
+ 6123 127
= 17 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6122 6129
imp 6130 89
imp 6131 89
imp 6115 6132
imp 6133 89
imp 6134 89
imp 400 6135
imp 6136 89
imp 6137 89
imp 383 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
spec 1128 967 2531
imp 2612 292
imp 2027 6150
all 6151
imp 6152 89
imp 4326 6153
imp 6154 89
imp 6155 89
imp 2362 6156
imp 6157 89
imp 2644 275
imp 2366 6159
all 6160
imp 6161 89
imp 2612 6162
imp 6163 89
imp 6164 89
imp 2027 6165
imp 6166 89
imp 2644 3999
all 6168
imp 6169 89
imp 2027 6170
imp 6171 89
imp 6172 89
imp 2612 6173
imp 6174 89
imp 6167 6175
imp 300 4950
all 6177
imp 6178 89
imp 2366 6179
imp 6180 89
imp 6181 89
imp 275 6182
imp 6183 89
imp 3721 6184
all 6185
spec 1448 142 2531
spec 6186 721 6187
spec 6176 127 6188
* 721 5
= 1520 6190
imp 6191 89
all 6192
imp 6193 89
* 728 17
= 59 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 6150
all 6200
imp 6201 89
imp 4326 6202
imp 6203 89
imp 6204 89
imp 6194 6205
imp 6206 89
* 899 5
+ 6195 6208
+ 721 2915
= 6209 6210
imp 6211 89
all 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
* 899 127
* 932 5
+ 6218 6219
+ 728 4090
= 6220 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
= 59 6218
imp 6229 89
all 6230
imp 6231 89
imp 6232 6159
all 6233
imp 6234 89
imp 2612 6235
imp 6236 89
imp 6237 89
imp 6199 6238
imp 6239 89
imp 6240 6167
imp 6228 6241
* 932 142
+ 6243 4447
= 6244 4449
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
= 59 6243
imp 6252 89
all 6253
imp 6254 89
imp 6255 4620
all 6256
imp 6257 89
imp 2644 6258
imp 6259 89
imp 6260 89
imp 6232 6261
imp 6262 89
imp 300 4620
all 6264
imp 6265 89
imp 2644 6266
imp 6267 89
imp 6268 89
imp 275 6269
imp 6270 89
imp 6263 6271
imp 6251 6272
all 6273
+ 142 4457
+ 127 4459
= 6275 6276
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 300 4468
all 6284
imp 6285 89
imp 2783 6286
imp 6287 89
imp 6288 89
imp 275 6289
imp 6290 89
imp 4484 6291
imp 6283 6292
all 6293
all 6294
spec 1576 721 2531
spec 6295 1487 6296
spec 6274 142 6297
spec 6242 127 6298
+ 6190 6195
+ 288 2771
= 6300 6301
imp 6302 89
all 6303
imp 6304 89
spec 6215 5 2531
+ 1487 6190
* 721 0
+ 142 6308
= 6307 6309
spec 6303 0 2531
* 728 0
+ 1 6312
= 6300 6313
* 1 288
+ 6190 6315
+ 2820 899
s 6317
= 402 6318
imp 6319 89
all 6320
imp 6321 89
imp 6322 456
all 6323
all 6324
all 6325
+ 6243 5905
s 6327
+ 6328 1
+ 1716 288
s 6330
s 6331
* 6332 5
s 6333
= 6329 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 6327
= 17 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
imp 6347 89
imp 6326 6348
imp 6349 89
imp 6350 89
imp 400 6351
imp 6352 89
imp 6353 89
imp 383 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
= 2622 6334
imp 6363 89
all 6364
imp 6365 89
+ 6339 728
= 17 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6366 6372
imp 6373 89
imp 6374 89
imp 6326 6375
imp 6376 89
imp 6377 89
imp 400 6378
imp 6379 89
imp 6380 89
imp 383 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
+ 2964 932
s 6390
= 402 6391
imp 6392 89
all 6393
imp 6394 89
imp 6395 456
all 6396
all 6397
all 6398
+ 2287 721
s 6400
s 6401
* 6402 5
s 6403
= 2627 6404
imp 6405 89
all 6406
imp 6407 89
* 1 6404
+ 6409 899
= 17 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6408 6415
imp 6416 89
imp 6417 89
imp 6399 6418
imp 6419 89
imp 6420 89
imp 400 6421
imp 6422 89
imp 6423 89
imp 383 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
= 874 6404
imp 6433 89
all 6434
imp 6435 89
+ 6409 127
= 17 6437
imp 6438 89
all 6439
imp 6440 89
imp 6441 89
imp 6436 6442
imp 6443 89
imp 6444 89
imp 6399 6445
imp 6446 89
imp 6447 89
imp 400 6448
imp 6449 89
imp 6450 89
imp 383 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 4930
imp 6432 6460
+ 3064 2189
s 6462
= 402 6463
imp 6464 89
all 6465
imp 6466 89
imp 6467 456
all 6468
all 6469
all 6470
+ 2681 728
s 6472
s 6473
* 6474 5
s 6475
= 771 6476
imp 6477 89
all 6478
imp 6479 89
* 1 6476
+ 6481 142
= 17 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6480 6487
imp 6488 89
imp 6489 89
imp 6471 6490
imp 6491 89
imp 6492 89
imp 400 6493
imp 6494 89
imp 6495 89
imp 383 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
= 874 6476
imp 6505 89
all 6506
imp 6507 89
+ 6481 127
= 17 6509
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
imp 6508 6514
imp 6515 89
imp 6516 89
imp 6471 6517
imp 6518 89
imp 6519 89
imp 400 6520
imp 6521 89
imp 6522 89
imp 383 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
all 6529
imp 6530 89
imp 6531 119
imp 6504 6532
all 6533
+ 899 17
s 6535
spec 1354 6536 2531
spec 6534 142 6537
spec 6461 6316 6538
= 2627 4662
imp 6540 89
all 6541
imp 6542 89
+ 4667 899
= 17 6544
imp 6545 89
all 6546
imp 6547 89
imp 6548 89
imp 6543 6549
imp 6550 89
imp 6551 89
imp 4660 6552
imp 6553 89
imp 6554 89
imp 400 6555
imp 6556 89
imp 6557 89
imp 383 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
+ 1 932
+ 932 127
s 6568
= 6567 6569
= 1 899
refl 728
law 6572
subst 6571 728 183 2531 6573
+ 332 932
= 6575 1
+ 17 899
+ 51 6577
= 1 6569
= 6569 1
+ 6577 51
+ 127 932
+ 6582 51
= 6583 1
+ 51 899
+ 17 6585
+ 127 246
+ 51 128
= 6587 6588
+ 142 8
+ 5 143
= 6590 6591
all 6592
spec 34 17 2531
spec 6593 51 6594
spec 6589 899 6595
+ 899 51
+ 17 6597
+ 932 51
+ 127 6599
= 6600 128
= 4386 6567
spec 15 899 2531
spec 6602 51 6603
refl 6598
law 6605
subst 6601 6597 6585 6604 6606
+ 6582 1
+ 127 4386
= 6608 6609
+ 142 5
+ 6611 1
= 6612 6590
all 6613
spec 23 17 2531
spec 6614 899 6615
spec 6610 51 6616
subst 6584 6598 6586 6607 6617
subst 6584 6586 6578 6596 6618
s 6577
= 1 6583
+ 6577 0
s 6622
+ 6582 0
s 6624
= 6625 208
add0 6577
law 6627
refl 6623
law 6629
subst 6626 6622 6577 6628 6630
addS 6577 0
law 6632
subst 6584 6623 6620 6631 6633
refl 6581
law 6635
subst 6621 6581 6620 6634 6636
= 6569 208
spec 6602 17 6603
refl 6536
law 6640
subst 6638 6535 6577 6639 6641
subst 6580 6620 6581 6637 6642
subst 6580 6581 6578 6619 6643
subst 6579 6536 6578 6644 6641
+ 5950 899
+ 5952 1
= 6647 6588
+ 5972 1
+ 51 8
= 6649 6650
all 6651
spec 23 51 2531
spec 6652 17 6653
spec 6648 899 6654
= 6575 6567
+ 183 899
refl 6657
law 6658
subst 6656 183 5950 6009 6659
subst 6576 6646 6578 6655 6660
subst 6576 6578 6536 6645 6661
subst 6570 183 728 6574 6662
subst 6566 2237 6536 6663 2531
mp 6389 6539 6664
s 6318
= 402 6666
imp 6667 89
all 6668
imp 6669 89
imp 6670 456
all 6671
all 6672
all 6673
* 932 899
+ 142 899
* 127 6676
+ 6675 6677
s 6678
+ 6679 1
s 6332
* 6681 5
s 6682
= 6680 6683
imp 6684 89
all 6685
imp 6686 89
* 1 6683
+ 6688 6678
= 17 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6687 6694
imp 6695 89
imp 6696 89
imp 6674 6697
imp 6698 89
imp 6699 89
imp 400 6700
imp 6701 89
imp 6702 89
imp 383 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6362 6712
= 2627 1364
imp 6714 89
all 6715
imp 6716 89
+ 1369 899
= 17 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6717 6723
imp 6724 89
imp 6725 89
imp 1362 6726
imp 6727 89
imp 6728 89
imp 400 6729
imp 6730 89
imp 6731 89
imp 383 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
* 2189 288
+ 6741 1909
s 6742
+ 6743 1
= 6744 6404
imp 6745 89
all 6746
imp 6747 89
+ 6409 6742
= 17 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6748 6754
imp 6755 89
imp 6756 89
imp 6399 6757
imp 6758 89
imp 6759 89
imp 400 6760
imp 6761 89
imp 6762 89
imp 383 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
s 6391
= 402 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 456
all 6777
all 6778
all 6779
* 2189 127
+ 288 127
* 142 6782
+ 6781 6783
s 6784
+ 6785 1
s 6402
* 6787 5
s 6788
= 6786 6789
imp 6790 89
all 6791
imp 6792 89
* 1 6789
+ 6794 6784
= 17 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6793 6800
imp 6801 89
imp 6802 89
imp 6780 6803
imp 6804 89
imp 6805 89
imp 400 6806
imp 6807 89
imp 6808 89
imp 383 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6771 6818
imp 6819 89
imp 1307 6820
imp 1640 6821
= 402 2690
imp 6823 89
all 6824
imp 6825 89
imp 6826 456
all 6827
all 6828
all 6829
* 1189 5
s 6831
= 874 6832
imp 6833 89
all 6834
imp 6835 89
* 1 6832
+ 6837 127
= 17 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6836 6843
imp 6844 89
imp 6845 89
imp 6830 6846
imp 6847 89
imp 6848 89
imp 400 6849
imp 6850 89
imp 6851 89
imp 383 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
* 1716 142
* 288 127
+ 6861 6862
s 6863
+ 6864 1
= 6865 6476
imp 6866 89
all 6867
imp 6868 89
+ 6481 6863
= 17 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6869 6875
imp 6876 89
imp 6877 89
imp 6471 6878
imp 6879 89
imp 6880 89
imp 400 6881
imp 6882 89
imp 6883 89
imp 383 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
s 6463
= 402 6893
imp 6894 89
all 6895
imp 6896 89
imp 6897 456
all 6898
all 6899
all 6900
* 1716 127
* 288 1578
+ 6902 6903
s 6904
+ 6905 1
s 6474
* 6907 5
s 6908
= 6906 6909
imp 6910 89
all 6911
imp 6912 89
* 1 6909
+ 6914 6904
= 17 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6913 6920
imp 6921 89
imp 6922 89
imp 6901 6923
imp 6924 89
imp 6925 89
imp 400 6926
imp 6927 89
imp 6928 89
imp 383 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 89
imp 6892 6938
imp 6939 89
imp 6860 6940
imp 3838 6941
all 6942
+ 3160 899
s 6944
= 402 6945
imp 6946 89
all 6947
imp 6948 89
imp 6949 456
all 6950
all 6951
all 6952
* 2287 142
+ 6954 1728
s 6955
+ 6956 1
+ 2820 288
s 6958
s 6959
* 6960 5
s 6961
= 6957 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 6955
= 17 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
imp 6975 89
imp 6953 6976
imp 6977 89
imp 6978 89
imp 400 6979
imp 6980 89
imp 6981 89
imp 383 6982
imp 6983 89
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
all 6988
imp 6989 89
s 6945
= 402 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 456
all 6996
all 6997
all 6998
* 2287 127
+ 7000 1775
s 7001
+ 7002 1
s 6960
* 7004 5
s 7005
= 7003 7006
imp 7007 89
all 7008
imp 7009 89
* 1 7006
+ 7011 7001
= 17 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7010 7017
imp 7018 89
imp 7019 89
imp 6999 7020
imp 7021 89
imp 7022 89
imp 400 7023
imp 7024 89
imp 7025 89
imp 383 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 6990 7035
imp 7036 89
imp 1419 7037
imp 1350 7038
all 7039
all 7040
= 402 3899
imp 7042 89
all 7043
imp 7044 89
imp 7045 456
all 7046
all 7047
all 7048
s 2973
* 7050 5
s 7051
= 874 7052
imp 7053 89
all 7054
imp 7055 89
* 1 7052
+ 7057 127
= 17 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7056 7063
imp 7064 89
imp 7065 89
imp 7049 7066
imp 7067 89
imp 7068 89
imp 400 7069
imp 7070 89
imp 7071 89
imp 383 7072
imp 7073 89
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
+ 3722 899
s 7081
= 402 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 456
all 7087
all 7088
all 7089
* 2681 142
+ 7091 1728
s 7092
+ 7093 1
+ 2964 288
s 7095
s 7096
* 7097 5
s 7098
= 7094 7099
imp 7100 89
all 7101
imp 7102 89
* 1 7099
+ 7104 7092
= 17 7105
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 7103 7110
imp 7111 89
imp 7112 89
imp 7090 7113
imp 7114 89
imp 7115 89
imp 400 7116
imp 7117 89
imp 7118 89
imp 383 7119
imp 7120 89
imp 7121 89
all 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
s 7082
= 402 7128
imp 7129 89
all 7130
imp 7131 89
imp 7132 456
all 7133
all 7134
all 7135
* 2681 127
+ 7137 1775
s 7138
+ 7139 1
s 7097
* 7141 5
s 7142
= 7140 7143
imp 7144 89
all 7145
imp 7146 89
* 1 7143
+ 7148 7138
= 17 7149
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
imp 7147 7154
imp 7155 89
imp 7156 89
imp 7136 7157
imp 7158 89
imp 7159 89
imp 400 7160
imp 7161 89
imp 7162 89
imp 383 7163
imp 7164 89
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 7127 7172
imp 7173 89
imp 1419 7174
imp 1350 7175
all 7176
all 7177
all 7178
imp 7080 7179
imp 5465 7180
s 3064
= 402 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 456
all 7187
all 7188
all 7189
s 3073
* 7191 5
s 7192
= 874 7193
imp 7194 89
all 7195
imp 7196 89
* 1 7193
+ 7198 127
= 17 7199
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 7197 7204
imp 7205 89
imp 7206 89
imp 7190 7207
imp 7208 89
imp 7209 89
imp 400 7210
imp 7211 89
imp 7212 89
imp 383 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 7218 89
all 7219
imp 7220 89
+ 3839 899
s 7222
= 402 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 456
all 7228
all 7229
all 7230
+ 3064 288
s 7232
s 7233
* 7234 5
s 7235
= 1731 7236
imp 7237 89
all 7238
imp 7239 89
* 1 7236
+ 7241 1729
= 17 7242
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
imp 7240 7247
imp 7248 89
imp 7249 89
imp 7231 7250
imp 7251 89
imp 7252 89
imp 400 7253
imp 7254 89
imp 7255 89
imp 383 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
s 7223
= 402 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 456
all 7270
all 7271
all 7272
s 7234
* 7274 5
s 7275
= 1778 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 1776
= 17 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
imp 7289 89
imp 7273 7290
imp 7291 89
imp 7292 89
imp 400 7293
imp 7294 89
imp 7295 89
imp 383 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
imp 7304 89
imp 7264 7305
imp 7306 89
imp 1419 7307
imp 1350 7308
all 7309
all 7310
all 7311
imp 7221 7312
imp 3103 7313
all 7314
spec 1821 899 2531
spec 7315 721 7316
spec 7181 1 7317
mp 5342 7318 2531
mp 6146 7319 2531
spec 7041 17 7320
spec 6943 5 7321
spec 6822 288 7322
mp 1350 7323 2531
= 2766 4662
imp 7325 89
all 7326
imp 7327 89
+ 4667 932
= 17 7329
imp 7330 89
all 7331
imp 7332 89
imp 7333 89
imp 7328 7334
imp 7335 89
imp 7336 89
imp 4660 7337
imp 7338 89
imp 7339 89
imp 400 7340
imp 7341 89
imp 7342 89
imp 383 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
subst 7351 728 183 2531 2531
mp 6740 7324 7352
mp 6362 2531 2531
intro 7354
intro 7355
mp 6713 7353 7356
intro 7357
dne 7358
mp 6362 6665 7359
subst 4875 142 6316 7360 4999
= 6300 1
+ 6315 5228
+ 6316 6308
+ 6195 5228
+ 7365 6312
= 1 7366
= 7366 1
+ 7363 0
add0 7363
law 7370
+ 7363 6308
+ 5228 5888
+ 7373 6312
+ 7373 1
= 7374 7375
mul0 721
law 7377
refl 7372
law 7379
subst 7376 6308 0 7378 7380
= 7366 6313
= 7365 1
+ 5228 6315
+ 5888 1
+ 1 5888
= 7385 7386
spec 15 5228 2531
spec 7387 6315 7388
+ 1 5228
= 7365 7390
* 1 728
= 2771 7392
spec 66 721 2531
spec 7393 5 7394
refl 6316
law 7396
subst 7391 6190 5228 7395 7397
subst 7383 7384 7363 7389 7398
refl 7364
law 7400
subst 7382 6316 7363 7399 7401
subst 7368 7372 7369 7381 7402
subst 7368 7369 7363 7371 7403
subst 7367 7364 7363 7404 7401
+ 6315 6190
+ 5228 6195
+ 5228 1
= 7407 7408
refl 7406
law 7410
subst 7409 6190 5228 7395 7411
+ 1 6195
= 6300 7413
* 1 721
= 2632 7415
spec 66 288 2531
spec 7416 1 7417
refl 6307
law 7419
subst 7414 1487 6315 7418 7420
subst 7362 7406 7363 7412 7421
subst 7362 7363 7364 7405 7422
subst 6314 6316 142 7361 7423
mp 6310 6311 7424
intro 7425
mp 6305 6306 7426
intro 7427
mp 6217 6299 7428
imp 6199 292
imp 2612 7430
all 7431
imp 7432 89
imp 6194 7433
imp 7434 89
imp 7435 89
imp 4326 7436
imp 7437 89
imp 6232 275
imp 2644 7439
all 7440
imp 7441 89
imp 6199 7442
imp 7443 89
imp 7444 89
imp 2612 7445
imp 7446 89
imp 7447 6240
imp 5692 6271
all 7449
spec 1448 721 2531
spec 7450 1487 7451
spec 7448 127 7452
imp 2366 292
imp 2612 7454
all 7455
imp 7456 89
imp 2358 7457
imp 7458 89
imp 7459 89
imp 4326 7460
imp 7461 89
imp 2612 2063
all 7463
imp 2644 2086
all 7465
imp 2644 4950
all 7467
imp 7468 89
imp 2366 7469
imp 7470 89
imp 7471 89
imp 2612 7472
imp 7473 89
imp 7474 7447
imp 7466 7475
imp 2783 2086
all 7477
imp 2783 6159
all 7479
imp 7480 89
imp 2612 7481
imp 7482 89
imp 7483 89
imp 2644 7484
imp 7485 89
= 59 4564
imp 7487 89
all 7488
imp 7489 89
= 59 4571
imp 7491 89
all 7492
imp 7493 89
imp 7494 275
imp 2783 7495
all 7496
imp 7497 89
imp 7490 7498
imp 7499 89
imp 7500 89
imp 2644 7501
imp 7502 89
imp 7486 7503
imp 7478 7504
all 7505
imp 2927 2086
all 7507
imp 2927 310
all 7509
imp 7510 89
imp 300 7511
imp 7512 89
imp 7513 89
imp 2783 7514
imp 7515 89
imp 2927 2115
all 7517
imp 7518 89
imp 2092 7519
imp 7520 89
imp 7521 89
imp 2783 7522
imp 7523 89
imp 7516 7524
imp 7508 7525
all 7526
all 7527
spec 2128 721 2531
spec 7528 288 7529
spec 7506 1 7530
spec 7476 127 7531
imp 2644 2063
all 7533
imp 7080 7534
imp 5465 7535
imp 7221 2065
imp 3103 7537
all 7538
spec 2148 899 2531
spec 7539 721 7540
spec 7536 1 7541
mp 5342 7542 2531
mp 6146 7543 2531
mp 7464 7532 7544
mp 7462 7545 2531
mp 7438 7453 7546
mp 6207 7429 7547
mp 6158 6189 7548
mp 4334 2531 7549
intro 7550
gen 7551
mp 6148 6149 7552
intro 7553
dne 7554
mp 6107 2531 7555
intro 7556
gen 7557
mp 1127 3372 7558
intro 7559
dne 7560
mp 6095 2531 7561
intro 7562
gen 7563
mp 6085 6087 7564
intro 7565
dne 7566
mp 2276 2531 7567
intro 7568
imp 2027 275
imp 296 7570
all 7571
imp 7572 89
imp 292 7573
imp 7574 89
imp 7575 89
imp 300 7576
imp 7577 89
imp 2027 310
all 7579
imp 7580 89
imp 300 7581
imp 7582 89
imp 7583 89
imp 292 7584
imp 7585 89
imp 7578 7586
imp 2276 1571
all 7588
spec 1448 5 2531
spec 7589 127 7590
spec 7587 1 7591
+ 288 6190
+ 142 2632
= 7593 7594
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
all 7599
imp 7600 89
imp 292 7570
all 7602
imp 7603 89
imp 292 7604
imp 7605 89
imp 7606 89
imp 296 7607
imp 7608 89
imp 7609 7578
imp 7601 7610
+ 721 3328
+ 127 2771
= 7612 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 2027 3999
all 7621
imp 7622 89
imp 2027 7623
imp 7624 89
imp 7625 89
imp 292 7626
imp 7627 89
imp 7628 4007
imp 7620 7629
all 7630
+ 142 6208
+ 127 2915
= 7632 7633
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 296 4950
all 7641
imp 7642 89
imp 2366 7643
imp 7644 89
imp 7645 89
imp 300 7646
imp 7647 89
imp 7648 6184
imp 7640 7649
all 7650
all 7651
spec 1576 127 2531
spec 7652 17 7653
spec 7631 5 7654
spec 7611 1 7655
* 142 51
+ 127 7657
= 7658 1521
imp 7659 89
all 7660
imp 7661 89
spec 1493 51 2531
* 127 51
+ 17 7664
* 127 0
+ 5 7666
= 7665 7667
spec 7660 0 2531
+ 1 7657
* 142 0
+ 17 7671
= 7670 7672
= 1613 370
imp 7674 89
all 7675
imp 7676 89
+ 375 288
= 17 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7677 7683
imp 7684 89
imp 7685 89
imp 460 7686
imp 7687 89
imp 7688 89
imp 400 7689
imp 7690 89
imp 7691 89
imp 383 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
all 7698
imp 7699 89
spec 1157 17 2531
subst 4874 142 0 2531 2531
mp 7700 7701 7702
refl 17
law 7704
subst 1834 17 0 7703 7705
+ 0 7657
+ 1 7671
= 7707 7708
imp 2747 1925
imp 2573 7710
= 771 2692
imp 7712 89
all 7713
imp 7714 89
+ 2697 142
= 17 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7715 7721
imp 7722 89
imp 7723 89
imp 2689 7724
imp 7725 89
imp 7726 89
imp 400 7727
imp 7728 89
imp 7729 89
imp 383 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 7735 89
all 7736
imp 7737 89
imp 2886 119
imp 7738 7739
all 7740
spec 1354 288 2531
spec 7741 5 7742
spec 7711 127 7743
+ 142 288
+ 1 721
= 7746 721
subst 4875 142 0 2531 4999
spec 3 288 2531
subst 7747 0 142 7748 7749
subst 4798 7745 288 7750 2531
mp 2402 7744 7751
mp 2188 7752 2531
subst 1854 5 127 7753 4802
= 7707 1
+ 127 7666
+ 142 7671
= 1 7757
= 7757 1
add0 127
law 7760
= 7757 143
mul0 127
law 7763
refl 7756
law 7765
subst 7762 7666 0 7764 7766
subst 7759 5995 127 7761 7767
subst 7758 7756 127 7768 7766
+ 0 127
spec 3 127 2531
= 7707 2
spec 53 127 2531
+ 0 7664
refl 7774
law 7775
subst 7772 7664 127 7773 7776
subst 7755 7770 127 7771 7777
subst 7755 127 7756 7769 7778
subst 7709 127 5 7754 7779
subst 7673 0 17 7706 7780
mp 7668 7669 7781
intro 7782
mp 7662 7663 7783
intro 7784
mp 1495 7656 7785
imp 2503 7609
imp 3625 4007
all 7788
spec 1448 127 2531
spec 7789 17 7790
spec 7787 1 7791
mp 318 7792 2531
mp 1563 7786 7793
mp 1571 7592 7794
mp 2276 2531 7795
intro 7796
mp 6082 7569 7797
intro 7798
dne 7799
intro 7800
intro 7801
intro 7802
intro 7803
gen 7804
gen 7805
gen 7806
gen 7807
gen 7808
gen 7809
mp 2286 6080 7810
intro 7811
= 874 1061
imp 7813 89
all 7814
imp 7815 89
+ 1066 127
= 17 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7816 7822
imp 7823 89
imp 7824 89
imp 1054 7825
imp 7826 89
imp 7827 89
imp 400 7828
imp 7829 89
imp 7830 89
imp 383 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
imp 7839 2065
imp 1392 7840
all 7841
all 7842
imp 2148 7843
all 7844
imp 1185 2065
imp 4770 7846
all 7847
all 7848
ind 2148
= 1 5
spec 1187 1 2531
mp 1185 7852 2531
refl 1
law 7854
subst 7851 1 51 7853 7855
spec 2130 1 2531
mp 2073 7857 2531
intro 7858
intro 7859
gen 7860
subst 2103 51 1 7856 7861
intro 7862
intro 7863
gen 7864
gen 7865
mp 7849 7850 7866
= 874 1239
imp 7868 89
all 7869
imp 7870 89
+ 1244 127
= 17 7872
imp 7873 89
all 7874
imp 7875 89
imp 7876 89
imp 7871 7877
imp 7878 89
imp 7879 89
imp 1236 7880
imp 7881 89
imp 7882 89
imp 400 7883
imp 7884 89
imp 7885 89
imp 383 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
spec 1128 17 2531
imp 296 2086
all 7898
imp 2103 2139
spec 2133 5 2531
spec 7900 17 7901
imp 292 1186
imp 300 7903
all 7904
imp 275 7903
all 7906
imp 7905 7907
imp 1504 7908
+ 127 6190
+ 17 2632
= 7910 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
all 7916
imp 7917 89
imp 2027 1186
imp 300 7919
all 7920
imp 275 7919
all 7922
imp 7921 7923
imp 7918 7924
all 7925
spec 2143 17 2531
spec 7926 1 7927
spec 7909 5 7928
+ 5 7664
+ 17 546
= 7930 7931
imp 7932 89
all 7933
imp 7934 89
spec 1535 51 2531
* 17 51
+ 1 7937
* 17 0
+ 5 7939
= 7938 7940
spec 7933 0 2531
= 7930 1
+ 5 127
= 7944 1
+ 17 7666
= 1 7946
= 7946 1
+ 5 0
add0 5
law 7950
= 7946 25
mul0 17
law 7953
refl 7940
law 7955
subst 7952 7939 0 7954 7956
subst 7948 7949 5 7951 7957
subst 7947 7940 5 7958 7956
= 771 1679
imp 7960 89
all 7961
imp 7962 89
+ 1684 142
= 17 7964
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
imp 7963 7969
imp 7970 89
imp 7971 89
imp 1676 7972
imp 7973 89
imp 7974 89
imp 400 7975
imp 7976 89
imp 7977 89
imp 383 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
= 1613 1279
imp 7987 89
all 7988
imp 7989 89
+ 1284 288
= 17 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7990 7996
imp 7997 89
imp 7998 89
imp 1276 7999
imp 8000 89
imp 8001 89
imp 400 8002
imp 8003 89
imp 8004 89
imp 383 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
= 2158 6832
imp 8014 89
all 8015
imp 8016 89
+ 6837 721
= 17 8018
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
imp 8017 8023
imp 8024 89
imp 8025 89
imp 6830 8026
imp 8027 89
imp 8028 89
imp 400 8029
imp 8030 89
imp 8031 89
imp 383 8032
imp 8033 89
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
s 2690
= 402 8041
imp 8042 89
all 8043
imp 8044 89
imp 8045 456
all 8046
all 8047
all 8048
s 1189
* 8050 5
s 8051
= 874 8052
imp 8053 89
all 8054
imp 8055 89
* 1 8052
+ 8057 127
= 17 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8056 8063
imp 8064 89
imp 8065 89
imp 8049 8066
imp 8067 89
imp 8068 89
imp 400 8069
imp 8070 89
imp 8071 89
imp 383 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
= 1 7944
imp 8080 8081
imp 8040 8082
imp 3838 8083
= 1613 2160
imp 8085 89
all 8086
imp 8087 89
+ 2165 288
= 17 8089
imp 8090 89
all 8091
imp 8092 89
imp 8093 89
imp 8088 8094
imp 8095 89
imp 8096 89
imp 2157 8097
imp 8098 89
imp 8099 89
imp 400 8100
imp 8101 89
imp 8102 89
imp 383 8103
imp 8104 89
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
= 402 2829
imp 8112 89
all 8113
imp 8114 89
imp 8115 456
all 8116
all 8117
all 8118
* 1046 5
s 8120
= 771 8121
imp 8122 89
all 8123
imp 8124 89
* 1 8121
+ 8126 142
= 17 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 8125 8132
imp 8133 89
imp 8134 89
imp 8119 8135
imp 8136 89
imp 8137 89
imp 400 8138
imp 8139 89
imp 8140 89
imp 383 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
= 402 6116
imp 8150 89
all 8151
imp 8152 89
imp 8153 456
all 8154
all 8155
all 8156
s 1046
* 8158 5
s 8159
= 874 8160
imp 8161 89
all 8162
imp 8163 89
* 1 8160
+ 8165 127
= 17 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8164 8171
imp 8172 89
imp 8173 89
imp 8157 8174
imp 8175 89
imp 8176 89
imp 400 8177
imp 8178 89
imp 8179 89
imp 383 8180
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8185 89
all 8186
imp 8187 89
imp 8188 1708
imp 8149 8189
imp 8111 8190
all 8191
= 402 2973
imp 8193 89
all 8194
imp 8195 89
imp 8196 456
all 8197
all 8198
all 8199
* 1668 5
s 8201
= 771 8202
imp 8203 89
all 8204
imp 8205 89
* 1 8202
+ 8207 142
= 17 8208
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
imp 8206 8213
imp 8214 89
imp 8215 89
imp 8200 8216
imp 8217 89
imp 8218 89
imp 400 8219
imp 8220 89
imp 8221 89
imp 383 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
= 402 7050
imp 8231 89
all 8232
imp 8233 89
imp 8234 456
all 8235
all 8236
all 8237
s 1668
* 8239 5
s 8240
= 874 8241
imp 8242 89
all 8243
imp 8244 89
* 1 8241
+ 8246 127
= 17 8247
imp 8248 89
all 8249
imp 8250 89
imp 8251 89
imp 8245 8252
imp 8253 89
imp 8254 89
imp 8238 8255
imp 8256 89
imp 8257 89
imp 400 8258
imp 8259 89
imp 8260 89
imp 383 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 1708
imp 8230 8270
imp 2573 8271
all 8272
all 8273
spec 1714 127 2531
spec 8274 1 8275
spec 8192 17 8276
spec 8084 5 8277
mp 7894 8278 2531
mp 8013 8279 2531
mp 7986 8280 2531
subst 1854 5 42 8281 4802
subst 7945 5 7940 7959 8282
= 7930 8
spec 53 17 2531
refl 7938
law 8286
subst 8284 7937 17 8285 8287
subst 7943 42 7940 8283 8288
mp 7941 7942 8289
intro 8290
mp 7935 7936 8291
intro 8292
mp 1537 7929 8293
imp 6860 2065
imp 3838 8295
= 874 8121
imp 8297 89
all 8298
imp 8299 89
+ 8126 127
= 17 8301
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
imp 8308 89
imp 8119 8309
imp 8310 89
imp 8311 89
imp 400 8312
imp 8313 89
imp 8314 89
imp 383 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 2065
imp 2402 8324
all 8325
spec 8326 1 2531
spec 8296 17 8327
mp 7894 8328 2531
mp 8013 8329 2531
mp 2139 8294 8330
mp 2137 7902 8331
mp 7899 2531 8332
intro 8333
gen 8334
mp 7896 7897 8335
intro 8336
dne 8337
intro 8338
intro 8339
gen 8340
gen 8341
intro 8342
gen 8343
mp 7845 7867 8344
mp 2149 7812 8345
intro 8346
imp 296 7903
spec 8348 1 2531
+ 142 69
+ 0 70
= 8350 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
spec 1483 1 2531
spec 1482 17 8359
+ 127 69
= 8361 8351
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
all 8366
imp 8367 89
+ 127 70
= 8350 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
+ 288 163
= 8377 1950
imp 8378 89
all 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
+ 142 163
= 8385 7931
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
= 8377 7931
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
all 8397
imp 8398 89
imp 8392 8399
imp 8384 8400
+ 721 1518
= 8402 1530
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
= 8402 1521
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 1528 8416
imp 8409 8417
all 8418
spec 1516 1 2531
spec 1515 17 8420
spec 8419 5 8421
spec 8401 0 8422
+ 142 70
= 8361 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
all 8429
imp 8430 89
imp 8392 1957
spec 1540 1 2531
spec 1539 5 8433
spec 8432 17 8434
+ 142 1487
= 1496 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
all 8441
imp 8442 89
+ 142 6190
= 8444 7911
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 8392
imp 2486 8452
+ 127 3328
+ 17 2771
= 8454 8455
imp 8456 89
all 8457
imp 8458 89
imp 8459 89
all 8460
imp 8461 89
imp 8462 1528
imp 6099 8463
all 8464
spec 1550 1 2531
spec 1549 127 8466
spec 8465 5 8467
spec 8453 17 8468
mp 296 8469 2531
= 7593 7911
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
all 8475
imp 8476 89
+ 17 6190
+ 288 2632
= 8478 8479
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
imp 8477 8486
+ 17 3328
= 8488 7613
imp 8489 89
all 8490
imp 8491 89
imp 8492 89
all 8493
imp 8494 89
imp 8462 8495
all 8496
spec 1540 127 2531
spec 8497 17 8498
spec 8487 5 8499
mp 1495 8500 2531
mp 8443 8470 8501
mp 8431 8435 8502
mp 8376 8423 8503
spec 1553 1 2531
spec 1552 5 8505
mp 275 8506 2531
mp 8368 8504 8507
mp 8358 8360 8508
mp 300 8349 8509
mp 296 8510 2531
intro 8511
intro 8512
gen 8513
intro 8514
intro 8515
gen 8516
gen 8517
gen 8518
mp 2144 8347 8519
intro 8520
spec 7898 1 2531
mp 300 8522 2531
mp 275 8523 2531
intro 8524
intro 8525
gen 8526
intro 8527
gen 8528
gen 8529
mp 2134 8521 8530
intro 8531
spec 278 1 2531
spec 277 51 8533
mp 2073 8534 2531
spec 97 1 2531
mp 97 8535 8536
intro 8537
gen 8538
mp 2131 8532 8539
intro 8540
mp 296 2531 2531
intro 8542
intro 8543
mp 317 2531 8544
intro 8545
dne 8546
mp 296 2531 8547
= 70 1518
imp 8549 89
all 8550
imp 8551 89
imp 283 8552
spec 557 1 2531
spec 556 17 8554
spec 8553 5 8555
mp 315 2531 2531
intro 8557
intro 8558
mp 317 2531 8559
intro 8560
dne 8561
mp 300 2531 2531
intro 8563
intro 8564
mp 314 8562 8565
intro 8566
dne 8567
mp 300 8556 8568
mp 2092 2531 8569
mp 2492 2531 2531
intro 8571
intro 8572
mp 2494 2531 8573
intro 8574
dne 8575
mp 2489 2531 2531
intro 8577
intro 8578
mp 2491 8576 8579
intro 8580
dne 8581
spec 2488 1 8582
mp 292 8583 2531
imp 2114 296
imp 296 2114
imp 8586 89
imp 8585 8587
* 288 142
= 59 8589
imp 8590 89
all 8591
imp 8592 89
imp 8593 292
imp 292 8593
imp 8595 89
imp 8594 8596
imp 8597 89
imp 7907 8598
* 721 17
= 59 8600
imp 8601 89
all 8602
imp 8603 89
imp 8604 2027
imp 2027 8604
imp 8606 89
imp 8605 8607
imp 8608 89
imp 2088 8609
all 8610
spec 2100 127 2531
spec 8611 17 8612
spec 8599 1 8613
imp 2027 2135
all 8615
imp 2366 2063
all 8617
imp 8618 2065
imp 2510 8619
spec 2107 1 2531
spec 2106 142 8621
spec 8620 17 8622
mp 292 8623 2531
mp 8616 8624 2531
mp 2139 8614 8625
mp 8585 2531 2531
intro 8627
intro 8628
mp 8588 8626 8629
intro 8630
dne 8631
mp 2114 8632 2531
mp 296 8584 8633
intro 8634
intro 8635
gen 8636
mp 2117 8570 8637
intro 8638
mp 2120 8548 8639
intro 8640
intro 8641
intro 8642
gen 8643
gen 8644
gen 8645
gen 8646
mp 2129 8541 8647
intro 8648
imp 2751 261
imp 2486 8650
spec 1999 1 2531
spec 1998 127 8652
spec 8651 17 8653
mp 296 8654 2531
mp 1545 8655 2531
mp 300 8522 8656
mp 275 8657 2531
intro 8658
intro 8659
gen 8660
intro 8661
intro 8662
gen 8663
gen 8664
gen 8665
mp 2108 8649 8666
intro 8667
= 59 163
imp 8669 89
all 8670
imp 8671 89
imp 300 2073
imp 275 8673
all 8674
imp 8675 89
imp 2069 8676
imp 8677 89
imp 8678 89
imp 97 8679
imp 8680 89
= 55 127
imp 8682 89
all 8683
imp 8684 89
imp 296 2073
imp 300 8686
all 8687
imp 8688 89
imp 8685 8689
imp 8690 89
imp 8691 89
imp 2069 8692
imp 8693 89
= 59 161
imp 8695 89
all 8696
imp 8697 89
= 59 7657
imp 8699 89
all 8700
imp 8701 89
imp 2114 8702
imp 8698 8703
imp 8694 8704
= 55 142
imp 8706 89
all 8707
imp 8708 89
imp 292 2073
imp 296 8710
all 8711
imp 8712 89
imp 8709 8713
imp 8714 89
imp 8715 89
imp 8685 8716
imp 8717 89
= 59 7937
imp 8719 89
all 8720
imp 8721 89
imp 2046 8722
imp 2051 8723
imp 8718 8724
all 8725
imp 2027 296
imp 292 8727
all 8728
imp 8729 89
imp 2019 8730
imp 8731 89
imp 8732 89
imp 2023 8733
imp 8734 89
imp 2041 2051
imp 2046 8736
imp 8735 8737
all 8738
all 8739
spec 2058 1 2531
spec 2057 5 8741
spec 8740 51 8742
spec 8726 17 8743
spec 8705 1 8744
spec 2084 1 2531
spec 2083 5 8746
mp 2088 8747 2531
mp 8681 8745 8748
* 1 17
= 8750 70
spec 8670 17 2531
= 1 163
* 1 127
= 546 8754
spec 66 17 2531
spec 8755 1 8756
refl 70
law 8758
subst 8753 70 8750 8757 8759
mp 8751 8752 8760
intro 8761
mp 8672 8749 8762
mp 2092 8763 2531
subst 261 7937 17 8285 8764
intro 8765
mp 2093 2531 8766
mp 300 8556 2531
intro 8768
mp 2094 8767 8769
intro 8770
intro 8771
gen 8772
gen 8773
gen 8774
mp 2101 8668 8775
intro 8776
spec 97 5 2531
mp 2069 2531 8778
mp 97 2531 8536
spec 2061 1 2531
spec 2060 51 8781
mp 1186 8782 8524
intro 8783
intro 8784
gen 8785
mp 2076 8780 8786
intro 8787
mp 2079 8779 8788
intro 8789
intro 8790
gen 8791
gen 8792
mp 2085 8777 8793
intro 8794
spec 92 5 2531
subst 1462 5 1 2531 8796
intro 8797
gen 8798
gen 8799
mp 2062 8795 8800
intro 8801
imp 1853 89
* 127 721
= 59 8804
imp 8805 89
all 8806
imp 8807 89
* 127 288
= 59 8809
imp 8810 89
all 8811
imp 8812 89
* 142 728
= 59 8814
imp 8815 89
all 8816
imp 8817 89
* 142 721
= 59 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 275
imp 8818 8824
all 8825
imp 8826 89
imp 8813 8827
imp 8828 89
imp 8829 89
imp 8808 8830
imp 8831 89
imp 8832 89
all 8833
* 288 899
= 59 8835
imp 8836 89
all 8837
imp 8838 89
imp 8839 1429
all 8840
imp 8841 89
imp 275 8842
imp 8843 89
imp 8844 89
imp 8818 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
* 5 127
* 5 142
spec 1994 8852 2531
spec 8850 8851 8853
* 127 142
= 70 8855
imp 8856 89
all 8857
imp 8858 89
= 546 8809
imp 8860 89
all 8861
imp 8862 89
= 546 8804
imp 8864 89
all 8865
imp 8866 89
mp 8829 2531 2531
intro 8868
intro 8869
mp 8831 2531 8870
intro 8871
dne 8872
mp 8826 2531 2531
intro 8874
intro 8875
mp 8828 8873 8876
intro 8877
dne 8878
spec 8825 17 8879
= 2037 2037
spec 8865 288 2531
refl 2037
law 8883
mp 8881 8882 8884
intro 8885
mp 8867 8880 8886
= 2042 2042
spec 8861 142 2531
refl 2042
law 8890
mp 8888 8889 8891
intro 8892
mp 8863 8887 8893
* 142 288
= 546 8895
imp 8896 89
all 8897
imp 8898 89
= 70 8895
imp 8900 89
all 8901
imp 8902 89
imp 1462 4735
imp 1545 8904
= 1487 17
imp 8906 89
all 8907
imp 8908 89
imp 261 2751
imp 8909 8910
all 8911
spec 1999 17 2531
spec 8912 5 8913
spec 8905 8855 8914
= 546 8819
imp 8916 89
all 8917
imp 8918 89
= 546 8814
imp 8920 89
all 8921
imp 8922 89
* 288 728
= 59 8924
imp 8925 89
all 8926
imp 8927 89
imp 8928 300
imp 8839 8929
= 70 8819
imp 8931 89
all 8932
imp 8933 89
all 8930
imp 8935 89
imp 8934 8936
= 70 8814
imp 8938 89
all 8939
imp 8940 89
imp 8937 89
imp 8942 89
imp 8941 8943
mp 8942 2531 2531
intro 8945
intro 8946
mp 8944 2531 8947
intro 8948
dne 8949
mp 8935 2531 2531
intro 8951
intro 8952
mp 8937 8950 8953
intro 8954
dne 8955
spec 8930 17 8956
mp 8923 8957 2531
mp 8919 8958 2531
mp 550 8915 8959
* 288 721
= 59 8961
imp 8962 89
all 8963
imp 8964 89
* 288 17
* 8966 1
= 8967 1485
imp 8968 89
all 8969
imp 8970 89
imp 261 8971
* 8600 1
= 8973 6190
imp 8974 89
all 8975
imp 8976 89
imp 261 8977
all 8978
spec 2008 127 2531
spec 8979 1 8980
spec 8972 142 8981
mp 2618 2531 2531
intro 8983
intro 8984
mp 2620 2531 8985
intro 8986
dne 8987
mp 2615 2531 2531
intro 8989
intro 8990
mp 2617 8988 8991
intro 8992
dne 8993
spec 2614 1 8994
* 1518 1
= 8996 8814
imp 8997 89
all 8998
imp 8999 89
imp 1962 89
imp 8971 261
imp 6082 9002
imp 8977 261
imp 3323 9004
all 9005
spec 2014 127 2531
spec 9006 1 9007
spec 9003 721 9008
mp 9001 9009 2531
= 1 1518
refl 546
law 9012
subst 9011 546 5 2531 9013
mp 8941 2531 2531
intro 9015
intro 9016
mp 8944 2531 9017
intro 9018
dne 9019
subst 8839 5 546 9014 9020
mp 9000 9010 9021
mp 2366 8995 9022
= 8996 8819
imp 9024 89
all 9025
imp 9026 89
spec 9003 288 9008
mp 9001 9028 2531
mp 8934 2531 2531
intro 9030
intro 9031
mp 8937 8950 9032
intro 9033
dne 9034
subst 8928 5 546 9014 9035
mp 9027 9029 9036
mp 2027 9023 9037
mp 292 8982 9038
subst 8965 546 5 2531 9039
mp 8903 8960 9040
mp 8899 2531 9041
intro 9042
gen 9043
mp 1461 8894 9044
intro 9045
dne 9046
mp 8859 2531 9047
intro 9048
gen 9049
mp 8834 8854 9050
intro 9051
dne 9052
mp 2051 2531 9053
intro 9054
* 5 17
= 1 2047
= 8754 0
subst 1854 5 0 2531 4802
spec 49 17 2531
subst 9058 0 5 9059 9060
refl 9056
law 9062
subst 9057 9056 0 9061 9063
spec 102 1 2531
subst 261 0 9056 9064 9065
mp 2051 2531 9066
intro 9067
mp 8803 9055 9068
intro 9069
dne 9070
intro 9071
intro 9072
intro 9073
gen 9074
gen 9075
gen 9076
gen 9077
gen 9078
mp 2059 8802 9079
intro 9080
spec 548 1 2531
= 142 208
imp 9083 89
all 9084
spec 213 127 2531
mp 9001 9086 2531
= 163 17
* 163 208
= 9089 235
* 161 208
* 127 208
= 9091 9092
= 161 127
imp 9093 9094
* 6862 208
= 9096 236
= 6862 5
imp 9097 9098
all 9099
spec 244 163 2531
spec 9100 17 9101
spec 9095 1 9102
* 161 1
= 9104 546
* 161 288
= 9106 1
* 1909 5
* 8589 17
= 9109 1
= 1487 6315
spec 66 142 2531
spec 9111 17 9112
subst 9110 161 2042 9113 2531
* 5 8855
= 1 9109
* 8855 5
* 8895 17
= 9118 1
* 127 8852
* 142 2037
= 9121 1
* 8851 142
* 2042 1
* 17 1520
= 9124 9125
* 163 1
* 127 59
= 9127 9128
all 9129
spec 86 5 2531
spec 9130 127 9131
spec 9126 142 9132
* 163 142
= 9106 6315
* 1 142
= 1520 9136
spec 66 127 2531
spec 9137 5 9138
refl 9134
law 9140
subst 9135 163 8851 9139 9141
= 1 9106
* 142 70
= 9104 9144
* 1485 1
* 288 59
= 9146 9147
all 9148
spec 86 127 2531
spec 9149 5 9150
spec 9145 142 9151
subst 9143 9134 9120 9152 9141
subst 9122 9134 9123 9142 9153
subst 9122 9123 9115 9133 9154
* 127 1518
* 142 8966
= 9157 1520
spec 9111 5 9112
refl 9156
law 9160
subst 9158 1518 8852 9159 9161
* 8895 1
* 142 1487
= 9163 9164
spec 9149 142 9150
spec 9165 5 9166
subst 9119 9156 9120 9162 9167
subst 9119 9120 9115 9155 9168
= 9109 8750
spec 9111 127 9112
refl 9108
law 9172
subst 9170 1909 8855 9171 9173
subst 9110 9117 9115 9169 9174
subst 9116 9108 9115 9175 9173
subst 9107 9123 9115 9133 9142
subst 9107 9115 9108 9176 9177
subst 9107 9108 2042 9114 9178
subst 9105 142 208 2531 9179
mp 9090 9103 9180
mp 9088 2531 9181
intro 9182
gen 9183
mp 9085 9087 9184
intro 9185
dne 9186
mp 258 9082 9187
intro 9188
mp 550 2531 9189
intro 9190
gen 9191
mp 2004 2531 9192
intro 9193
dne 9194
intro 9195
intro 9196
gen 9197
gen 9198
gen 9199
mp 2015 9081 9200
intro 9201
* 1909 1
= 9203 161
imp 9204 89
all 9205
imp 9206 89
spec 9205 1 2531
= 9108 1
* 127 70
* 142 163
= 9211 1520
refl 9210
law 9213
subst 9212 70 5 2531 9214
* 1 2047
= 1 9211
= 9211 1
* 127 8750
* 142 8851
= 9220 1
* 1 589
* 5 1909
= 9223 59
spec 9137 17 9138
refl 9222
law 9226
subst 9224 589 2047 9225 9227
* 8754 17
* 8852 1
* 5 1520
= 9230 9231
spec 86 1 2531
spec 85 127 9233
spec 9232 17 9234
* 546 17
* 1518 127
= 9237 8754
spec 9137 1 9138
refl 9236
law 9240
subst 9238 546 8754 9239 9241
= 1 9237
* 142 59
= 8996 9244
spec 9149 1 9150
spec 9245 17 9246
subst 9243 9236 9219 9247 9241
subst 9221 9236 9229 9242 9248
subst 9221 9229 9222 9235 9249
subst 9221 9222 9216 9228 9250
subst 9212 70 8750 8757 9214
subst 9218 9219 9216 9251 9252
subst 9217 9210 9216 9253 9214
* 2047 1
= 9117 1
* 17 8754
= 9120 1
* 8750 127
* 8851 1
* 5 546
= 9260 9261
spec 85 17 9233
spec 9262 127 9263
* 70 127
= 9134 9136
refl 9265
law 9267
subst 9266 70 8750 8757 9268
= 1 9134
all 9245
spec 86 17 2531
spec 9271 1 9272
spec 9129 127 9273
subst 9270 9265 9257 9274 9268
subst 9258 9265 9259 9269 9275
subst 9258 9259 9216 9264 9276
* 17 546
= 9156 546
refl 9278
law 9280
subst 9279 546 8754 9239 9281
* 8855 1
* 127 1520
= 9283 9284
spec 9271 127 9272
spec 9285 1 9286
subst 9256 9278 9257 9282 9287
subst 9256 9257 9216 9277 9288
= 9108 64
refl 2001
law 9291
subst 9290 589 2047 9225 9292
subst 9209 9255 9216 9289 9293
subst 9209 9216 9210 9254 9294
subst 9209 9210 163 9215 9295
mp 2002 9208 9296
intro 9297
mp 9207 2531 9298
intro 9299
gen 9300
mp 260 2531 9301
intro 9302
dne 9303
intro 9304
gen 9305
gen 9306
gen 9307
mp 2009 9202 9308
intro 9309
= 9244 17
spec 2468 59 2531
* 288 69
= 9313 1
* 8966 5
= 9315 1
= 9315 64
refl 8996
law 9318
subst 9317 1518 127 2531 9319
subst 9316 546 17 2531 9320
= 1 9315
* 288 70
= 8967 9323
* 6190 1
* 721 59
= 9325 9326
all 9327
spec 86 142 2531
spec 9328 5 9329
spec 9324 1 9330
subst 9322 8996 9244 9331 9319
subst 9314 8996 17 9321 9332
mp 9311 9312 9333
intro 9334
mp 2470 2531 9335
intro 9336
gen 9337
mp 549 2531 9338
intro 9339
dne 9340
mp 2453 2531 9341
intro 9342
gen 9343
mp 549 2531 9344
intro 9345
dne 9346
intro 9347
intro 9348
gen 9349
gen 9350
gen 9351
mp 2000 9310 9352
intro 9353
= 25 17
imp 9355 89
all 9356
imp 9357 89
= 128 127
imp 9359 89
all 9360
imp 9361 89
imp 2276 89
all 9363
imp 9364 89
imp 9362 9365
= 25 142
imp 9367 89
all 9368
imp 9369 89
imp 9370 1989
all 9371
spec 1992 5 2531
spec 9372 5 9373
spec 9366 1 9374
spec 107 5 2531
mp 9358 9375 9376
gen 9377
gen 9378
mp 1995 9354 9379
intro 9380
= 25 332
imp 9382 89
all 9383
imp 9384 89
imp 9385 1989
all 9386
all 9387
imp 1992 9388
all 9389
= 25 0
imp 9391 89
all 9392
imp 9393 89
imp 9394 1989
all 9395
all 9396
ind 1992
imp 300 1823
all 9399
imp 9400 89
imp 92 9401
imp 9402 89
imp 9403 89
imp 275 9404
imp 9405 89
spec 1987 1 2531
= 70 17
imp 9408 89
all 9409
imp 9410 89
imp 300 300
imp 275 9412
all 9413
imp 9414 89
imp 9411 9415
imp 9416 89
imp 9417 89
imp 261 9418
imp 9419 89
spec 1453 5 2531
mp 9394 9421 2531
subst 1854 5 0 9422 4802
subst 9420 0 5 9423 5003
mp 9406 9407 9424
intro 9425
intro 9426
gen 9427
gen 9428
mp 9397 9398 9429
imp 1833 7851
= 1836 17
imp 9432 89
all 9433
imp 9434 89
imp 9435 89
imp 354 9436
imp 9437 89
imp 706 9438
imp 9439 89
imp 9431 9440
imp 9441 89
imp 9442 89
all 9443
spec 1871 1 2531
spec 1870 5 9445
imp 318 89
all 9447
imp 9448 89
imp 1571 89
all 9450
= 25 288
imp 9452 89
all 9453
imp 9454 89
imp 9455 1989
= 25 721
imp 9457 89
all 9458
imp 9459 89
imp 9460 1989
all 9461
spec 9462 1 2531
spec 9456 17 9463
= 7 770
imp 9465 89
all 9466
imp 9467 89
spec 560 1 2531
spec 559 127 9469
= 128 770
imp 9471 89
all 9472
imp 9473 89
imp 844 201
imp 1968 9475
= 874 17
imp 9477 89
all 9478
imp 9479 89
imp 123 4407
imp 9480 9481
all 9482
spec 140 208 2531
spec 9483 17 9484
spec 9476 332 9485
mp 9439 2531 2531
intro 9487
intro 9488
mp 9441 2531 9489
intro 9490
dne 9491
= 0 17
imp 9493 89
= 2 127
imp 9495 89
all 9496
imp 9497 89
spec 3361 17 3362
spec 112 17 2531
mp 9498 9499 9500
subst 206 0 17 2531 3366
mp 1833 2531 9502
intro 9503
mp 9494 9501 9504
mp 706 9492 9505
mp 354 2531 2531
intro 9507
intro 9508
mp 9437 9506 9509
intro 9510
dne 9511
mp 354 9486 9512
mp 9474 9513 2531
mp 9468 9470 9514
mp 604 9464 9515
imp 2503 89
all 9517
imp 9518 89
spec 9517 1 2531
= 17 127
imp 6081 9521
= 246 288
imp 9523 89
all 9524
imp 9525 89
+ 1487 127
= 9527 142
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 1908 9532
imp 9533 89
imp 9526 9534
imp 9535 89
imp 9522 9536
imp 9537 89
imp 7578 2503
imp 9538 9539
= 5 142
imp 3322 9541
+ 2632 17
= 9543 288
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 892 9548
imp 9549 89
imp 3342 9550
imp 9551 89
imp 9542 9552
imp 9553 89
imp 2366 7570
all 9555
imp 9556 89
imp 292 9557
imp 9558 89
imp 9559 89
imp 2027 9560
imp 9561 89
imp 4007 9562
imp 9554 9563
all 9564
= 721 0
imp 9566 1963
= 246 728
imp 9568 89
all 9569
imp 9570 89
= 184 728
imp 9572 89
all 9573
imp 9574 89
+ 2771 17
= 9576 127
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 9575 9581
imp 9582 89
imp 9571 9583
imp 9584 89
imp 9567 9585
imp 9586 89
imp 6184 5434
imp 9587 9588
all 9589
all 9590
spec 1985 127 2531
spec 9591 17 9592
spec 9565 5 9593
spec 9540 1 9594
mp 1980 9595 2531
mp 1571 9596 2531
mp 318 9520 9597
intro 9598
mp 9519 2531 9599
intro 9600
gen 9601
mp 9451 9516 9602
intro 9603
dne 9604
mp 9449 2531 9605
intro 9606
gen 9607
mp 9444 9446 9608
intro 9609
dne 9610
mp 1989 2531 9611
intro 9612
subst 9420 0 5 9059 5003
mp 9406 9407 9614
intro 9615
mp 1989 2531 9616
intro 9617
mp 8803 9613 9618
intro 9619
dne 9620
intro 9621
gen 9622
gen 9623
intro 9624
gen 9625
mp 9390 9430 9626
mp 1993 9381 9627
intro 9628
imp 7609 2503
imp 2027 1429
all 9631
imp 9632 89
imp 275 9633
imp 9634 89
imp 9635 89
imp 292 9636
imp 9637 89
imp 300 7570
all 9639
imp 9640 89
imp 292 9641
imp 9642 89
imp 9643 89
imp 275 9644
imp 9645 89
imp 9638 9646
all 9647
spec 1448 17 2531
spec 9648 127 9649
spec 9630 1 9650
= 8444 8479
imp 9652 89
all 9653
imp 9654 89
imp 9655 89
all 9656
imp 9657 89
imp 7578 7609
imp 9658 9659
+ 288 3328
= 9661 7613
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
all 9666
imp 9667 89
imp 292 3999
all 9669
imp 9670 89
imp 2027 9671
imp 9672 89
imp 9673 89
imp 296 9674
imp 9675 89
imp 9676 4007
imp 9668 9677
all 9678
spec 7652 5 7653
spec 9679 17 9680
spec 9660 1 9681
imp 6081 1834
+ 1487 5
= 9684 142
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 1918 9689
imp 9690 89
imp 9526 9691
imp 9692 89
imp 9683 9693
imp 9694 89
imp 9695 8486
= 1 142
imp 1853 9697
= 1856 288
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 615 9703
imp 9704 89
imp 537 9705
imp 9706 89
imp 9698 9707
imp 9708 89
+ 721 546
= 1473 9710
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9709 9717
all 9718
spec 1960 17 2531
spec 9719 127 9720
spec 9696 5 9721
mp 1980 9722 2531
mp 8443 9682 9723
mp 1571 9724 2531
mp 1563 9651 9725
intro 9726
intro 9727
gen 9728
gen 9729
gen 9730
gen 9731
mp 1986 9629 9732
intro 9733
imp 1833 206
+ 163 1
= 9736 142
imp 9737 89
imp 1877 9738
imp 9739 89
imp 9740 89
all 9741
imp 9742 89
imp 706 9743
imp 9744 89
imp 9735 9745
imp 9746 89
imp 9747 89
all 9748
= 355 288
imp 9750 89
imp 354 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 537 9756
imp 9757 89
imp 1895 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
spec 1903 17 2531
spec 9763 5 9764
+ 288 1520
= 1519 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
all 9771
imp 9772 89
spec 9771 1 2531
+ 5 70
+ 127 7939
= 9775 9776
spec 1952 0 2531
= 1473 1
+ 163 17
= 9780 1
+ 142 7666
= 1 9782
= 9782 1
= 9782 143
refl 9776
law 9786
subst 9785 7939 0 7954 9787
subst 9784 5995 127 7761 9788
subst 9783 9776 127 9789 9787
= 5 127
imp 1833 9791
+ 546 17
= 9793 142
imp 9794 89
all 9795
imp 9796 89
imp 9797 89
imp 949 9798
imp 9799 89
imp 706 9800
imp 9801 89
imp 9792 9802
imp 9803 89
imp 1962 1853
= 162 288
imp 9806 89
imp 1918 9807
imp 9808 89
imp 9809 89
all 9810
imp 9811 89
imp 600 9812
imp 9813 89
imp 9805 9814
imp 9815 89
imp 1962 9697
+ 1520 5
= 9818 288
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 1877 9823
imp 9824 89
imp 600 9825
imp 9826 89
imp 9817 9827
imp 9828 89
imp 9829 9737
imp 9816 9830
imp 6081 1853
= 7 721
imp 9833 89
all 9834
imp 9835 89
+ 8966 1
= 9837 721
imp 9838 89
imp 9836 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9526 9844
imp 9845 89
imp 9832 9846
imp 9847 89
imp 6081 4875
= 9684 721
imp 9850 89
all 9851
imp 9852 89
imp 9853 89
imp 1918 9854
imp 9855 89
imp 9526 9856
imp 9857 89
imp 9849 9858
imp 9859 89
imp 9860 1920
imp 9848 9861
all 9862
= 1878 728
imp 9864 89
imp 1877 9865
imp 9866 89
imp 9867 89
all 9868
imp 9869 89
imp 706 9870
imp 9871 89
imp 1873 9872
imp 9873 89
= 1 721
imp 1833 9875
= 1836 728
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
imp 354 9881
imp 9882 89
imp 706 9883
imp 9884 89
imp 9876 9885
imp 9886 89
= 355 721
imp 9887 9888
imp 9874 9889
all 9890
all 9891
spec 1948 127 2531
spec 9892 17 9893
spec 9863 1 9894
spec 9831 5 9895
mp 9747 9896 2531
mp 9804 9897 2531
subst 9781 127 9776 9790 9898
+ 8750 5
= 1 9780
= 9780 42
refl 1856
law 9903
subst 9902 70 8750 8757 9904
subst 9901 1856 9900 9905 9904
+ 5 8750
= 25 42
spec 15 5 2531
spec 9908 8750 9909
= 1473 25
refl 9775
law 9912
subst 9911 70 8750 8757 9913
subst 9779 9907 9900 9910 9914
subst 9779 9900 1856 9906 9915
subst 9779 1856 9776 9899 9916
mp 9777 9778 9917
intro 9918
mp 1954 9774 9919
intro 9920
mp 9773 2531 9921
intro 9922
gen 9923
mp 9749 9765 9924
intro 9925
dne 9926
intro 9927
gen 9928
gen 9929
gen 9930
mp 1961 9734 9931
intro 9932
imp 1962 1833
+ 1909 1
= 9935 288
imp 9936 89
imp 1918 9937
imp 9938 89
imp 9939 89
all 9940
imp 9941 89
imp 600 9942
imp 9943 89
imp 9934 9944
imp 9945 89
imp 9829 1882
imp 9946 9947
imp 600 9948
imp 9860 1923
imp 9848 9950
imp 9526 9951
all 9952
imp 9888 89
imp 354 9954
imp 9955 89
imp 9887 9956
imp 9874 9957
imp 706 9958
all 9959
all 9960
spec 1942 127 2531
spec 9961 17 9962
spec 9953 5 9963
spec 9949 1 9964
mp 706 9965 9505
mp 1889 9966 2531
mp 1847 9967 2531
mp 356 2531 2531
intro 9969
intro 9970
mp 358 9968 9971
intro 9972
dne 9973
mp 356 2531 9974
intro 9975
= 671 1
mp 1835 2531 2531
intro 9978
intro 9979
mp 1846 2531 9980
intro 9981
dne 9982
mp 1833 9983 2531
spec 3 1 2531
= 671 13
= 589 1
* 0 5
spec 49 5 2531
= 589 8750
refl 69
law 9991
subst 9990 17 0 2531 9992
subst 9987 9988 0 9989 9993
refl 355
law 9995
subst 9986 69 0 9994 9996
subst 9977 2 1 9985 9997
subst 9977 1 127 9984 9998
mp 356 2531 9999
intro 10000
mp 2010 9976 10001
intro 10002
dne 10003
intro 10004
intro 10005
gen 10006
gen 10007
gen 10008
gen 10009
mp 1949 9933 10010
intro 10011
mp 1886 2531 2531
intro 10013
intro 10014
mp 1888 2531 10015
intro 10016
dne 10017
mp 706 10018 2531
= 671 142
imp 10020 89
imp 1968 10021
imp 10022 89
= 1969 288
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
imp 1968 10028
imp 10029 89
imp 1908 10025
imp 10031 89
+ 8589 1
= 10033 721
imp 10034 89
imp 9836 10035
imp 10036 89
imp 1963 89
imp 5129 10038
+ 1909 5
= 10040 288
imp 10041 89
imp 720 10042
imp 10043 89
= 874 721
imp 10045 89
all 10046
imp 10047 89
+ 8589 17
= 10049 721
imp 10050 89
imp 10048 10051
imp 10052 89
+ 1485 1
= 10054 721
imp 10055 89
imp 9836 10056
imp 10057 89
= 142 5
imp 10059 1926
imp 10060 89
imp 10058 10061
imp 10053 10062
= 771 728
imp 10064 89
all 10065
imp 10066 89
* 721 288
+ 10068 127
= 10069 728
imp 10070 89
imp 10067 10071
imp 10072 89
= 7 728
imp 10074 89
all 10075
imp 10076 89
+ 6190 1
= 10078 728
imp 10079 89
imp 10077 10080
imp 10081 89
= 288 5
imp 5129 89
imp 10083 10084
imp 10085 89
imp 10082 10086
imp 10073 10087
all 10088
= 874 899
imp 10090 89
all 10091
imp 10092 89
* 728 721
+ 10094 17
= 10095 899
imp 10096 89
imp 10093 10097
imp 10098 89
= 3329 899
imp 10100 89
imp 3327 10101
imp 10102 89
= 721 5
imp 10104 1926
imp 10105 89
imp 10103 10106
imp 10099 10107
all 10108
all 10109
= 874 932
imp 10111 89
all 10112
imp 10113 89
+ 6218 17
= 10115 932
imp 10116 89
imp 10114 10117
imp 10118 89
= 7 932
imp 10120 89
all 10121
imp 10122 89
+ 6208 1
= 10124 932
imp 10125 89
imp 10123 10126
imp 10127 89
imp 10128 1928
imp 10119 10129
all 10130
all 10131
all 10132
= 1910 2189
imp 10134 89
imp 1908 10135
imp 10136 89
= 1919 2189
imp 10138 89
imp 1918 10139
imp 10140 89
imp 10141 1928
imp 10137 10142
all 10143
all 10144
all 10145
all 10146
spec 1935 288 2531
spec 10147 142 10148
spec 10133 127 10149
spec 10110 5 10150
spec 10089 1 10151
spec 10063 17 10152
mp 10044 10153 2531
mp 10032 10154 2531
mp 1963 2531 2531
intro 10156
intro 10157
mp 10039 10155 10158
intro 10159
dne 10160
subst 10037 5 17 10161 2531
intro 10162
mp 1908 2531 2531
mp 10024 10164 2531
intro 10165
mp 10032 10163 10166
mp 1914 2531 10167
intro 10168
gen 10169
mp 10026 2531 10170
intro 10171
dne 10172
intro 10173
mp 10027 2531 2531
intro 10175
intro 10176
mp 10029 2531 10177
intro 10178
dne 10179
mp 10027 10174 10180
intro 10181
mp 1968 2531 2531
intro 10183
intro 10184
mp 10029 2531 10185
intro 10186
dne 10187
mp 1968 10182 10188
intro 10189
imp 1962 9541
imp 600 10030
imp 10192 89
imp 10191 10193
mp 10192 2531 2531
intro 10195
intro 10196
mp 10194 2531 10197
intro 10198
dne 10199
mp 600 10200 2531
mp 10030 10190 10201
intro 10202
mp 1879 2531 2531
intro 10204
intro 10205
mp 1881 2531 10206
intro 10207
dne 10208
mp 1879 10203 10209
intro 10210
mp 1877 2531 2531
intro 10212
intro 10213
mp 1881 2531 10214
intro 10215
dne 10216
mp 1877 10211 10217
intro 10218
mp 1882 10219 2531
mp 10023 2531 10220
intro 10221
gen 10222
mp 1884 10019 10223
intro 10224
dne 10225
intro 10226
intro 10227
intro 10228
gen 10229
gen 10230
gen 10231
gen 10232
mp 1943 10012 10233
intro 10234
spec 325 142 2531
= 246 332
imp 10237 89
all 10238
imp 10239 89
= 246 770
imp 10241 89
all 10242
imp 10243 89
imp 4417 250
imp 10244 10245
imp 123 250
imp 537 10247
all 10248
spec 140 51 2531
spec 10249 183 10250
spec 10246 142 10251
imp 112 330
spec 190 0 2531
spec 10253 17 10254
mp 9498 10255 9500
mp 10240 10252 10256
intro 10164
intro 10258
mp 1913 2531 10259
intro 10260
dne 10261
mp 1908 10257 10262
mp 9526 10236 10263
= 142 17
imp 1924 89
imp 10265 10266
imp 10267 89
= 771 6
imp 10269 89
all 10270
imp 10271 89
* 208 142
+ 10273 127
= 10274 721
imp 10275 89
imp 10272 10276
imp 10277 89
* 208 17
+ 10279 5
= 10280 721
imp 10281 89
imp 188 10282
imp 10283 89
= 128 288
imp 10285 89
all 10286
imp 10287 89
= 5170 127
imp 10289 89
all 10290
imp 10291 89
+ 721 1
= 10293 5
imp 10294 89
all 10295
imp 10296 89
= 8 721
imp 10298 89
all 10299
imp 10300 89
imp 10301 4930
imp 10297 10302
spec 229 142 2531
spec 10303 17 10304
= 874 183
imp 10306 89
all 10307
imp 10308 89
* 6 127
+ 10310 17
= 10311 728
+ 58 142
= 10313 728
imp 10314 604
imp 10312 10315
imp 10309 10316
= 771 332
imp 10318 89
all 10319
imp 10320 89
* 183 5
+ 10322 127
= 10323 899
* 183 1
+ 10325 288
= 10326 899
imp 10327 219
imp 10324 10328
imp 10321 10329
all 10330
= 1613 770
imp 10332 89
all 10333
imp 10334 89
+ 4661 142
= 10336 932
= 796 932
imp 10338 219
imp 10337 10339
imp 10335 10340
all 10341
all 10342
= 778 2189
= 781 2189
imp 10345 219
imp 10344 10346
imp 776 10347
all 10348
all 10349
all 10350
= 778 1716
= 781 1716
imp 10353 219
imp 10352 10354
imp 776 10355
all 10356
all 10357
all 10358
all 10359
spec 790 721 2531
spec 10360 1 10361
spec 10351 5 10362
spec 10343 127 10363
spec 10331 17 10364
spec 10317 142 10365
mp 188 10366 2531
mp 10281 10367 2531
mp 10275 10368 2531
mp 10292 10305 10369
= 1613 183
imp 10371 89
all 10372
imp 10373 89
* 6 288
+ 10375 142
= 10376 728
+ 58 17
= 10378 728
imp 10379 10301
imp 10377 10380
imp 10374 10381
= 2158 332
imp 10383 89
all 10384
imp 10385 89
+ 10322 288
= 10387 899
+ 10325 127
= 10389 899
imp 10390 219
imp 10388 10391
imp 10386 10392
all 10393
= 2622 770
imp 10395 89
all 10396
imp 10397 89
+ 4661 721
= 10399 932
imp 10400 10339
imp 10398 10401
all 10402
all 10403
spec 10351 127 10362
spec 10404 5 10405
spec 10394 142 10406
spec 10382 17 10407
mp 10272 10408 2531
mp 10275 10409 2531
mp 10281 10410 2531
mp 10288 10370 10411
mp 10265 2531 10412
+ 10273 5
= 10274 10414
+ 1 142
= 10416 42
imp 10417 10265
+ 1 288
= 10419 13
imp 10420 10083
all 10421
spec 46 127 2531
spec 10422 5 10423
spec 10418 10273 10424
= 10376 1
= 728 1
= 10311 10378
subst 4875 142 17 10412 4999
refl 10280
law 10430
subst 10428 17 142 10429 10431
= 1 10311
subst 10433 10280 721 2531 10431
subst 10427 10280 10414 10432 10434
subst 10426 721 10414 10435 2531
mp 10415 10425 10436
mp 1924 10413 10437
intro 10438
intro 10439
mp 10281 2531 2531
intro 10441
intro 10442
mp 10283 2531 10443
intro 10444
dne 10445
mp 10281 10440 10446
intro 10447
mp 188 2531 2531
intro 10449
intro 10450
mp 10283 2531 10451
intro 10452
dne 10453
mp 188 10448 10454
intro 10455
+ 8754 17
= 10457 728
imp 10458 89
imp 4407 10459
imp 10460 89
subst 10461 288 208 2531 2531
mp 10284 10456 10462
intro 10463
mp 10275 2531 2531
intro 10465
intro 10466
mp 10277 2531 10467
intro 10468
dne 10469
mp 10275 10464 10470
intro 10471
mp 10272 2531 2531
intro 10473
intro 10474
mp 10277 2531 10475
intro 10476
dne 10477
mp 10272 10472 10478
intro 10479
= 1613 5
imp 10481 89
all 10482
imp 10483 89
+ 6315 142
= 10485 728
imp 10486 89
imp 10484 10487
imp 10488 89
subst 10489 288 208 2531 2531
mp 10278 10480 10490
mp 10268 2531 10491
intro 10492
gen 10493
mp 6085 10264 10494
intro 10495
dne 10496
intro 10497
intro 10498
gen 10499
gen 10500
gen 10501
gen 10502
gen 10503
gen 10504
mp 1936 10235 10505
intro 10506
= 355 142
imp 10508 89
imp 354 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
imp 10516 89
imp 250 10517
spec 367 5 2531
spec 10518 1 10519
spec 3361 1 3362
spec 112 1 2531
mp 112 10521 10522
subst 206 0 1 2531 3366
mp 206 2531 10524
intro 10525
mp 3359 10523 10526
mp 250 10520 10527
imp 9749 89
imp 1962 206
imp 1923 89
all 10531
imp 10532 89
imp 600 10533
imp 10534 89
imp 10530 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
spec 10538 5 2531
imp 1882 9946
imp 1923 9848
all 10543
imp 9956 9874
all 10545
all 10546
spec 1893 127 2531
spec 10547 17 10548
spec 10544 5 10549
spec 10542 1 10550
mp 359 10551 2531
mp 1889 10541 10552
intro 10553
mp 10540 2531 10554
intro 10555
gen 10556
mp 361 2531 10557
intro 10558
dne 10559
mp 10529 2531 10560
intro 10561
gen 10562
mp 364 10528 10563
intro 10564
dne 10565
mp 1902 2531 10566
intro 10567
= 0 0
imp 206 10569
* 5 0
+ 10571 1
= 10572 17
imp 10573 89
imp 615 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
imp 250 10579
imp 10580 89
imp 10570 10581
imp 10582 89
spec 1900 0 2531
intro 3366
mp 10570 2531 10585
imp 250 3359
spec 204 0 2531
spec 10587 1 10588
mp 250 10589 2531
subst 7851 1 0 2531 7855
mp 3358 10590 10591
intro 10592
dne 10593
intro 10594
mp 10580 10586 10595
intro 10596
mp 10583 10584 10597
intro 10598
mp 1902 2531 10599
intro 10600
mp 207 10568 10601
intro 10602
dne 10603
gen 10604
gen 10605
mp 1904 10507 10606
intro 10607
spec 10587 17 10588
= 246 183
imp 10610 89
all 10611
imp 10612 89
imp 201 250
imp 10613 10614
spec 10249 208 10250
spec 10615 17 10616
spec 10253 1 10254
mp 112 10618 10522
mp 330 10617 10619
mp 358 2531 9509
intro 10621
dne 10622
mp 354 10620 10623
mp 706 10609 10624
subst 1834 17 0 2531 7705
mp 9493 10625 10626
intro 10627
dne 10628
intro 10629
mp 1873 2531 10630
spec 1883 1 2531
mp 359 10632 2531
intro 10633
intro 10634
mp 1886 10631 10635
intro 10636
intro 10637
gen 10638
gen 10639
gen 10640
gen 10641
mp 1894 10608 10642
intro 10643
imp 1847 89
all 10645
imp 10646 89
imp 9829 89
all 10648
imp 10649 89
spec 10648 1 2531
imp 1882 9829
imp 1923 9860
all 10653
imp 9956 9887
all 10655
all 10656
spec 1851 127 2531
spec 10657 17 10658
spec 10654 5 10659
spec 10652 1 10660
mp 359 10661 2531
mp 1847 10651 10662
intro 10663
mp 10650 2531 10664
intro 10665
gen 10666
mp 361 2531 10667
intro 10668
dne 10669
mp 10647 2531 10670
intro 10671
gen 10672
mp 364 10528 10673
intro 10674
dne 10675
mp 1870 2531 10676
intro 10677
= 5 5
imp 206 10679
+ 59 17
= 10681 17
imp 10682 89
all 10683
imp 10684 89
imp 10685 89
imp 201 10686
imp 10687 89
imp 250 10688
imp 10689 89
imp 10680 10690
imp 10691 89
spec 1868 5 2531
intro 4802
mp 10680 2531 10694
mp 10689 10695 10595
intro 10696
mp 10692 10693 10697
intro 10698
mp 1870 2531 10699
intro 10700
mp 207 10678 10701
intro 10702
dne 10703
gen 10704
gen 10705
mp 1872 10644 10706
intro 10707
mp 1835 2531 10630
mp 354 2531 10623
spec 1838 5 2531
mp 358 2531 9971
intro 10712
dne 10713
mp 356 10711 10714
intro 10715
mp 1840 10710 10716
intro 10717
intro 10718
mp 1844 10709 10719
intro 10720
intro 10721
gen 10722
gen 10723
gen 10724
gen 10725
mp 1852 10708 10726
intro 10727
mp 102 2531 9065
spec 92 1 2531
mp 92 2531 10730
intro 2531
intro 10732
gen 10733
mp 1825 10731 10734
intro 10735
mp 1828 10729 10736
intro 10737
gen 10738
mp 1832 10728 10739
intro 10740
+ 1716 1045
s 10742
= 402 10743
imp 10744 89
all 10745
imp 10746 89
imp 10747 456
all 10748
all 10749
all 10750
+ 899 772
s 10752
s 10753
* 10754 5
s 10755
= 1731 10756
imp 10757 89
all 10758
imp 10759 89
* 1 10756
+ 10761 1729
= 17 10762
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
imp 10760 10767
imp 10768 89
imp 10769 89
imp 10751 10770
imp 10771 89
imp 10772 89
imp 400 10773
imp 10774 89
imp 10775 89
imp 383 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
s 10743
= 402 10785
imp 10786 89
all 10787
imp 10788 89
imp 10789 456
all 10790
all 10791
all 10792
s 10754
* 10794 5
s 10795
= 1778 10796
imp 10797 89
all 10798
imp 10799 89
* 1 10796
+ 10801 1776
= 17 10802
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 10800 10807
imp 10808 89
imp 10809 89
imp 10793 10810
imp 10811 89
imp 10812 89
imp 400 10813
imp 10814 89
imp 10815 89
imp 383 10816
imp 10817 89
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10784 10825
imp 10826 89
imp 7839 10827
imp 1392 10828
all 10829
all 10830
imp 1816 10831
all 10832
+ 2189 0
s 10834
= 402 10835
imp 10836 89
all 10837
imp 10838 89
imp 10839 456
all 10840
all 10841
all 10842
* 721 142
+ 10844 6862
s 10845
+ 10846 1
s 4603
s 10848
* 10849 5
s 10850
= 10847 10851
imp 10852 89
all 10853
imp 10854 89
* 1 10851
+ 10856 10845
= 17 10857
imp 10858 89
all 10859
imp 10860 89
imp 10861 89
imp 10855 10862
imp 10863 89
imp 10864 89
imp 10843 10865
imp 10866 89
imp 10867 89
imp 400 10868
imp 10869 89
imp 10870 89
imp 383 10871
imp 10872 89
imp 10873 89
all 10874
imp 10875 89
imp 10876 89
all 10877
imp 10878 89
s 10835
= 402 10880
imp 10881 89
all 10882
imp 10883 89
imp 10884 456
all 10885
all 10886
all 10887
+ 1728 6903
s 10889
+ 10890 1
s 10849
* 10892 5
s 10893
= 10891 10894
imp 10895 89
all 10896
imp 10897 89
* 1 10894
+ 10899 10889
= 17 10900
imp 10901 89
all 10902
imp 10903 89
imp 10904 89
imp 10898 10905
imp 10906 89
imp 10907 89
imp 10888 10908
imp 10909 89
imp 10910 89
imp 400 10911
imp 10912 89
imp 10913 89
imp 383 10914
imp 10915 89
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
all 10920
imp 10921 89
imp 10922 89
imp 10879 10923
imp 10924 89
imp 1185 10925
imp 4770 10926
all 10927
all 10928
ind 1816
+ 1716 0
s 10931
= 402 10932
imp 10933 89
all 10934
imp 10935 89
imp 10936 456
all 10937
all 10938
all 10939
+ 899 0
s 10941
s 10942
* 10943 5
s 10944
= 874 10945
imp 10946 89
all 10947
imp 10948 89
* 1 10945
+ 10950 127
= 17 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 10949 10956
imp 10957 89
imp 10958 89
imp 10940 10959
imp 10960 89
imp 10961 89
imp 400 10962
imp 10963 89
imp 10964 89
imp 383 10965
imp 10966 89
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
all 10971
imp 10972 89
+ 163 70
+ 161 163
= 1 10975
+ 1520 163
= 10977 127
mp 4770 4771 2531
subst 1854 5 0 10979 4802
+ 7671 546
= 10981 127
+ 7671 7664
= 10983 1
+ 0 17
spec 3 17 2531
+ 0 7937
= 7774 2
refl 10987
law 10989
subst 10988 7937 17 8285 10990
+ 1 7664
= 10983 10992
+ 7666 7937
refl 10994
law 10995
subst 10993 7666 0 7764 10996
subst 10984 10987 10985 10991 10997
subst 10984 10985 17 10986 10998
subst 10982 51 1 7856 10999
subst 10978 0 5 10980 11000
refl 10974
law 11002
subst 10976 10974 17 11001 11003
s 5167
= 772 1
+ 51 142
+ 288 0
s 11008
= 1 11009
= 11009 1
+ 142 51
= 5170 10419
spec 15 142 2531
spec 11013 51 11014
+ 288 51
= 1 11016
= 11016 1
= 11009 208
refl 11005
law 11020
subst 11019 5167 142 5169 11021
addS 142 0
law 11023
subst 11018 11005 770 11022 11024
refl 11012
law 11026
subst 11017 11012 770 11025 11027
subst 11011 770 11012 11028 11022
subst 11011 11012 11007 11015 11029
subst 11010 11005 11007 11030 11021
subst 11006 11012 11007 11015 11028
subst 11006 11007 11005 11031 11032
subst 4874 770 11005 11033 2531
subst 10973 17 10974 11004 11034
mp 10879 2531 11035
s 10932
= 402 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 456
all 11042
all 11043
all 11044
s 10943
* 11046 5
s 11047
= 874 11048
imp 11049 89
all 11050
imp 11051 89
* 1 11048
+ 11053 127
= 17 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11052 11059
imp 11060 89
imp 11061 89
imp 11045 11062
imp 11063 89
imp 11064 89
imp 400 11065
imp 11066 89
imp 11067 89
imp 383 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
all 11074
imp 11075 89
+ 127 17
+ 546 68
* 127 18
+ 1518 11079
= 1 11080
* 127 13
+ 1518 11082
= 11083 1578
* 127 2
+ 1520 11085
= 11086 1578
+ 0 51
* 127 11088
+ 7657 11089
= 11090 1
+ 17 127
= 1 1578
= 143 10416
spec 15 127 2531
spec 11094 17 11095
refl 11077
law 11097
subst 11093 11077 11092 11096 11098
* 17 11088
+ 127 11100
+ 142 11089
= 11102 143
= 11089 1
= 11089 546
spec 3 51 2531
refl 11100
law 11107
subst 11105 11088 51 11106 11108
subst 11104 7937 17 8285 11109
refl 11101
law 11111
subst 11103 11100 17 11110 11112
+ 1 11089
= 11090 11114
+ 7664 11100
refl 11116
law 11117
subst 11115 7664 127 7773 11118
subst 11091 11101 11077 11113 11119
subst 11091 11077 11092 11096 11120
subst 11091 11092 11077 11099 11121
subst 11087 51 1 7856 11122
subst 11084 0 5 10980 11123
refl 11078
law 11125
subst 11081 11078 11077 11124 11126
+ 728 721
s 11128
+ 11129 1
= 11130 4662
imp 11131 89
all 11132
imp 11133 89
+ 4667 11128
= 17 11135
imp 11136 89
all 11137
imp 11138 89
imp 11139 89
imp 11134 11140
imp 11141 89
imp 11142 89
imp 4660 11143
imp 11144 89
imp 11145 89
imp 400 11146
imp 11147 89
imp 11148 89
imp 383 11149
imp 11150 89
imp 11151 89
all 11152
imp 11153 89
imp 11154 89
all 11155
imp 11156 89
s 11005
= 1058 1
+ 51 11007
s 11009
= 1 11161
= 11161 1
+ 11007 51
+ 51 288
+ 11165 51
= 11166 1
+ 51 11012
+ 51 11016
= 11169 246
refl 11168
law 11171
subst 11170 11012 11007 11015 11172
+ 11165 1
+ 51 5170
= 11174 11175
spec 6652 142 6653
spec 11176 51 11177
subst 11167 11168 11160 11173 11178
s 11007
= 1 11166
+ 11007 0
s 11182
+ 11165 0
s 11184
= 11185 208
add0 11007
law 11187
refl 11183
law 11189
subst 11186 11182 11007 11188 11190
addS 11007 0
law 11192
subst 11167 11183 11180 11191 11193
refl 11164
law 11195
subst 11181 11164 11180 11194 11196
= 11161 208
refl 11158
law 11199
subst 11198 11005 11007 11030 11200
subst 11163 11180 11164 11197 11201
subst 11163 11164 11160 11179 11202
subst 11162 11158 11160 11203 11200
= 1058 208
refl 976
law 11206
subst 11205 770 11007 11032 11207
subst 11159 11180 11164 11197 11208
subst 11159 11164 11160 11179 11209
subst 11159 11160 11158 11204 11210
= 1613 6832
imp 11212 89
all 11213
imp 11214 89
+ 6837 288
= 17 11216
imp 11217 89
all 11218
imp 11219 89
imp 11220 89
imp 11215 11221
imp 11222 89
imp 11223 89
imp 6830 11224
imp 11225 89
imp 11226 89
imp 400 11227
imp 11228 89
imp 11229 89
imp 383 11230
imp 11231 89
imp 11232 89
all 11233
imp 11234 89
imp 11235 89
all 11236
imp 11237 89
+ 728 127
s 11239
+ 11240 1
= 11241 8160
imp 11242 89
all 11243
imp 11244 89
+ 8165 11239
= 17 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
imp 11245 11251
imp 11252 89
imp 11253 89
imp 8157 11254
imp 11255 89
imp 11256 89
imp 400 11257
imp 11258 89
imp 11259 89
imp 383 11260
imp 11261 89
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
all 11266
imp 11267 89
imp 8323 11268
imp 2680 11269
= 874 8202
imp 11271 89
all 11272
imp 11273 89
+ 8207 127
= 17 11275
imp 11276 89
all 11277
imp 11278 89
imp 11279 89
imp 11274 11280
imp 11281 89
imp 11282 89
imp 8200 11283
imp 11284 89
imp 11285 89
imp 400 11286
imp 11287 89
imp 11288 89
imp 383 11289
imp 11290 89
imp 11291 89
all 11292
imp 11293 89
imp 11294 89
all 11295
imp 11296 89
= 1580 8241
imp 11298 89
all 11299
imp 11300 89
+ 8246 1578
= 17 11302
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 11301 11307
imp 11308 89
imp 11309 89
imp 8238 11310
imp 11311 89
imp 11312 89
imp 400 11313
imp 11314 89
imp 11315 89
imp 383 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 11297 11324
imp 4361 11325
all 11326
spec 1611 142 2531
spec 11327 127 11328
spec 11270 17 11329
mp 2600 11330 2531
mp 11238 11331 2531
subst 11157 976 11158 11211 11332
subst 11076 11077 11078 11127 11333
mp 10922 11036 11334
intro 11335
intro 11336
intro 11337
gen 11338
gen 11339
mp 10929 10930 11340
+ 2287 1268
s 11342
= 402 11343
imp 11344 89
all 11345
imp 11346 89
imp 11347 456
all 11348
all 11349
all 11350
* 899 288
+ 11352 1727
s 11353
+ 11354 1
+ 932 1237
s 11356
s 11357
* 11358 5
s 11359
= 11355 11360
imp 11361 89
all 11362
imp 11363 89
* 1 11360
+ 11365 11353
= 17 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11364 11371
imp 11372 89
imp 11373 89
imp 11351 11374
imp 11375 89
imp 11376 89
imp 400 11377
imp 11378 89
imp 11379 89
imp 383 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
all 11386
imp 11387 89
s 11343
= 402 11389
imp 11390 89
all 11391
imp 11392 89
imp 11393 456
all 11394
all 11395
all 11396
* 899 142
+ 288 142
* 728 11399
+ 11398 11400
s 11401
+ 11402 1
s 11358
* 11404 5
s 11405
= 11403 11406
imp 11407 89
all 11408
imp 11409 89
* 1 11406
+ 11411 11401
= 17 11412
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
imp 11410 11417
imp 11418 89
imp 11419 89
imp 11397 11420
imp 11421 89
imp 11422 89
imp 400 11423
imp 11424 89
imp 11425 89
imp 383 11426
imp 11427 89
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 11388 11435
imp 11436 89
+ 2287 932
s 11438
= 402 11439
imp 11440 89
all 11441
imp 11442 89
imp 11443 456
all 11444
all 11445
all 11446
* 728 288
+ 6218 11448
s 11449
+ 11450 1
+ 932 721
s 11452
s 11453
* 11454 5
s 11455
= 11451 11456
imp 11457 89
all 11458
imp 11459 89
* 1 11456
+ 11461 11449
= 17 11462
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 11460 11467
imp 11468 89
imp 11469 89
imp 11447 11470
imp 11471 89
imp 11472 89
imp 400 11473
imp 11474 89
imp 11475 89
imp 383 11476
imp 11477 89
imp 11478 89
all 11479
imp 11480 89
imp 11481 89
all 11482
imp 11483 89
s 11439
= 402 11485
imp 11486 89
all 11487
imp 11488 89
imp 11489 456
all 11490
all 11491
all 11492
+ 127 288
* 728 11494
+ 11352 11495
s 11496
+ 11497 1
s 11454
* 11499 5
s 11500
= 11498 11501
imp 11502 89
all 11503
imp 11504 89
* 1 11501
+ 11506 11496
= 17 11507
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 11505 11512
imp 11513 89
imp 11514 89
imp 11493 11515
imp 11516 89
imp 11517 89
imp 400 11518
imp 11519 89
imp 11520 89
imp 383 11521
imp 11522 89
imp 11523 89
all 11524
imp 11525 89
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11484 11530
imp 11531 89
+ 2681 2690
s 11533
= 402 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 456
all 11539
all 11540
all 11541
+ 2189 967
s 11543
s 11544
* 11545 5
s 11546
= 874 11547
imp 11548 89
all 11549
imp 11550 89
* 1 11547
+ 11552 127
= 17 11553
imp 11554 89
all 11555
imp 11556 89
imp 11557 89
imp 11551 11558
imp 11559 89
imp 11560 89
imp 11542 11561
imp 11562 89
imp 11563 89
imp 400 11564
imp 11565 89
imp 11566 89
imp 383 11567
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
* 142 42
+ 8966 11576
+ 8966 1518
+ 1728 8966
= 1 11579
+ 1728 1487
* 288 7944
+ 1728 11582
= 11581 11583
refl 11577
law 11585
subst 11584 42 5 8282 11586
refl 11578
law 11588
subst 11580 11578 11577 11587 11589
* 932 721
+ 142 721
* 899 11592
+ 11591 11593
s 11594
+ 11595 1
= 11596 4662
imp 11597 89
all 11598
imp 11599 89
+ 4667 11594
= 17 11601
imp 11602 89
all 11603
imp 11604 89
imp 11605 89
imp 11600 11606
imp 11607 89
imp 11608 89
imp 4660 11609
imp 11610 89
imp 11611 89
imp 400 11612
imp 11613 89
imp 11614 89
imp 383 11615
imp 11616 89
imp 11617 89
all 11618
imp 11619 89
imp 11620 89
all 11621
imp 11622 89
+ 721 127
s 11624
s 11625
+ 721 332
s 11627
+ 728 142
s 11629
s 11630
= 11631 1
+ 127 721
+ 51 11633
+ 51 11634
+ 728 770
s 11636
= 1 11637
= 11637 1
+ 11634 51
+ 142 728
+ 51 11641
+ 11642 51
= 11643 1
+ 11633 51
+ 51 11645
+ 11641 51
+ 51 11647
= 11648 246
= 11647 1
+ 51 721
+ 127 11651
+ 142 246
+ 51 143
= 11653 11654
+ 288 8
+ 5 5170
= 11656 11657
all 11658
spec 34 127 2531
spec 11659 51 11660
spec 11655 721 11661
+ 721 51
+ 127 11663
+ 728 51
+ 142 11665
= 11666 143
spec 5928 51 5929
refl 11664
law 11669
subst 11667 11663 11651 11668 11670
+ 11641 1
+ 142 5914
= 11672 11673
+ 688 1
= 11675 11656
all 11676
spec 23 127 2531
spec 11677 721 11678
spec 11674 51 11679
subst 11650 11664 11652 11671 11680
subst 11650 11652 11634 11662 11681
refl 11646
law 11683
subst 11649 11645 11634 11682 11684
+ 11642 1
+ 51 11672
= 11686 11687
spec 6652 11633 6653
spec 11688 51 11689
subst 11644 11646 11635 11685 11690
s 11634
= 1 11643
+ 11634 0
s 11694
+ 11642 0
s 11696
= 11697 208
add0 11634
law 11699
refl 11695
law 11701
subst 11698 11694 11634 11700 11702
addS 11634 0
law 11704
subst 11644 11695 11692 11703 11705
refl 11640
law 11707
subst 11693 11640 11692 11706 11708
= 11637 208
= 11636 1
+ 721 5952
+ 728 11007
= 11713 1
+ 51 11624
+ 51 11629
= 11716 246
spec 5928 127 5929
refl 11715
law 11719
subst 11717 11624 11633 11718 11720
+ 728 246
+ 51 5914
= 11722 11723
spec 5944 51 5945
spec 11724 127 11725
subst 11714 11715 11634 11721 11726
= 11636 5914
= 770 1
spec 11094 51 11095
= 1 11012
= 11012 1
= 11005 208
refl 5996
law 11734
subst 11733 5995 127 7761 11735
addS 127 0
law 11737
subst 11732 5996 332 11736 11738
refl 5990
law 11740
subst 11731 5990 332 11739 11741
subst 11729 5990 5952 11730 11742
refl 11627
law 11744
subst 11728 332 5952 11743 11745
subst 11711 11712 11634 11727 11746
refl 11628
law 11748
subst 11710 11627 11634 11747 11749
subst 11639 11692 11640 11709 11750
subst 11639 11640 11635 11691 11751
subst 11638 11628 11635 11752 11749
= 11631 208
= 11630 1
s 11633
= 1 11647
+ 11633 0
s 11758
+ 11641 0
s 11760
= 11761 208
add0 11633
law 11763
refl 11759
law 11765
subst 11762 11758 11633 11764 11766
addS 11633 0
law 11768
subst 11650 11759 11756 11767 11769
refl 11645
law 11771
subst 11757 11645 11756 11770 11772
= 11630 208
refl 11625
law 11775
subst 11774 11624 11633 11718 11776
subst 11755 11756 11645 11773 11777
subst 11755 11645 11634 11682 11778
refl 11626
law 11780
subst 11754 11625 11634 11779 11781
subst 11632 11692 11640 11709 11782
subst 11632 11640 11635 11691 11783
subst 11632 11635 11628 11753 11784
mp 11529 2531 2531
intro 11786
intro 11787
mp 11531 2531 11788
intro 11789
dne 11790
subst 11623 11626 11628 11785 11791
subst 11575 11577 11578 11590 11792
mp 11388 2531 11793
s 11534
= 402 11795
imp 11796 89
all 11797
imp 11798 89
imp 11799 456
all 11800
all 11801
all 11802
s 11545
* 11804 5
s 11805
= 874 11806
imp 11807 89
all 11808
imp 11809 89
* 1 11806
+ 11811 127
= 17 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 11810 11817
imp 11818 89
imp 11819 89
imp 11803 11820
imp 11821 89
imp 11822 89
imp 400 11823
imp 11824 89
imp 11825 89
imp 383 11826
imp 11827 89
imp 11828 89
all 11829
imp 11830 89
imp 11831 89
all 11832
imp 11833 89
+ 1487 161
+ 11835 11577
* 142 18
+ 1485 11837
* 288 11077
+ 8600 11839
= 1 11840
* 288 128
+ 2632 11842
+ 6190 6862
+ 11844 11583
= 11843 11845
* 721 7944
+ 127 7944
* 288 11848
+ 11847 11849
= 11850 1
+ 2042 2037
+ 2042 11852
+ 6315 11853
+ 9136 11854
= 1 11845
= 11845 1
+ 6315 2042
+ 9136 11852
+ 11858 11859
+ 5228 8809
* 5 288
+ 8809 8804
+ 11862 11863
+ 11861 11864
= 11865 1
+ 9136 11853
+ 6315 11867
+ 11862 1
+ 5228 11869
+ 11862 7408
= 11870 11871
+ 5888 8
+ 5 7385
= 11873 11874
all 11875
spec 34 6315 2531
spec 11876 9136 11877
spec 11872 11853 11878
+ 2042 11859
+ 6315 11880
+ 8809 11864
+ 5228 11882
= 11883 7408
+ 8809 11869
+ 8809 1
+ 11862 11886
= 11885 11887
+ 8819 8
+ 8819 1
+ 5 11890
= 11889 11891
all 11892
spec 34 2042 2531
spec 11893 9136 11894
spec 11888 11852 11895
refl 11881
law 11897
subst 11884 11880 11867 11896 11898
+ 11861 1
+ 5228 11886
= 11900 11901
+ 5888 5
+ 11903 1
= 11904 11873
all 11905
spec 23 6315 2531
spec 11906 2042 11907
spec 11902 11859 11908
subst 11866 11881 11868 11899 11909
subst 11866 11868 11855 11879 11910
+ 11858 11577
+ 11861 11583
= 11913 11900
= 11583 1
+ 9136 2042
+ 2037 11916
+ 11862 8809
+ 8804 11918
= 11919 1
+ 2037 2042
+ 9136 11921
+ 8804 8809
+ 11862 11923
= 11924 11869
+ 8804 1
+ 1 8804
= 11926 11927
spec 15 2037 2531
spec 11928 2042 11929
refl 11922
law 11931
subst 11925 11921 11852 11930 11932
+ 8804 11869
+ 11862 11926
= 11934 11935
+ 8814 8
+ 8814 1
+ 5 11938
= 11937 11939
all 11940
spec 34 2037 2531
spec 11941 9136 11942
spec 11936 2042 11943
subst 11920 11922 11859 11933 11944
+ 2037 11576
+ 8804 11582
= 11947 11926
= 11582 1
+ 1520 161
+ 1485 6862
= 11951 1
+ 9136 161
+ 11862 6862
= 11954 11869
refl 11953
law 11956
subst 11955 161 2042 9113 11957
+ 1 6862
= 11951 11959
spec 9111 1 9112
refl 11950
law 11962
subst 11960 1520 9136 11961 11963
subst 11952 11953 11916 11958 11964
* 288 8
+ 1485 1487
= 11966 11967
* 721 8
+ 6190 2632
= 11969 11970
all 11971
spec 74 142 2531
spec 11972 1 11973
spec 11968 17 11974
subst 11949 11950 11916 11965 11975
refl 11946
law 11977
subst 11948 11576 11916 11976 11978
+ 1 11582
= 11583 11980
spec 7416 17 7417
subst 11981 8966 2037 11982 11586
subst 11915 11946 11917 11979 11983
subst 11915 11917 11859 11945 11984
refl 11912
law 11986
subst 11914 11577 11859 11985 11987
+ 1 11583
= 11845 11989
= 11844 1
+ 6315 161
+ 5228 6862
= 11993 7408
refl 11992
law 11995
subst 11994 161 2042 9113 11996
= 11844 11959
refl 11835
law 11999
subst 11998 1487 6315 7418 12000
subst 11991 11992 11858 11997 12001
refl 11836
law 12003
subst 11990 11835 11858 12002 12004
subst 11857 11912 11860 11988 12005
subst 11857 11860 11855 11911 12006
subst 11856 11836 11855 12007 12004
+ 6315 2037
+ 2042 2042
+ 9136 12010
+ 12009 12011
+ 5228 8804
+ 8809 8809
+ 11862 12014
+ 12013 12015
= 12016 1
+ 2037 12011
+ 6315 12018
+ 8804 12015
+ 5228 12020
= 12021 7408
= 12020 1
+ 2037 12010
+ 9136 12024
+ 8804 12014
+ 11862 12026
= 12027 11869
= 12026 1
+ 2042 11921
+ 8809 11923
= 12031 11886
refl 12030
law 12033
subst 12032 11921 11852 11930 12034
+ 8804 11886
+ 8809 11926
= 12036 12037
spec 11941 2042 11942
spec 12038 2042 12039
subst 12029 12030 11853 12035 12040
refl 12025
law 12042
subst 12028 12024 11853 12041 12043
spec 11936 12010 11943
subst 12023 12025 11867 12044 12045
refl 12019
law 12047
subst 12022 12018 11867 12046 12048
+ 12013 1
+ 5228 11926
= 12050 12051
spec 11906 2037 11907
spec 12052 12011 12053
subst 12017 12019 11868 12049 12054
subst 12017 11868 11855 11879 12055
+ 17 42
* 142 12057
+ 12009 12058
+ 12013 11849
= 12060 12050
= 11849 1
+ 17 17
+ 1 12063
* 142 12064
+ 127 127
+ 5 12066
* 288 12067
= 12068 1
* 142 12063
+ 1520 12070
* 288 12066
+ 1485 12072
= 12073 1
+ 9136 12070
+ 11862 12072
= 12076 11869
= 12072 1
+ 161 161
+ 6862 6862
= 12080 1
+ 2042 161
+ 8809 6862
= 12083 11886
refl 12082
law 12085
subst 12084 161 2042 9113 12086
= 12080 11959
refl 12079
law 12089
subst 12088 161 2042 9113 12090
subst 12081 12082 12010 12087 12091
+ 6862 1487
= 11842 12093
spec 11972 17 11973
spec 12094 17 12095
subst 12078 12079 12010 12092 12096
refl 12075
law 12098
subst 12077 12070 12010 12097 12099
+ 1 12072
= 12073 12101
refl 12071
law 12103
subst 12102 1520 9136 11961 12104
subst 12074 12075 12011 12100 12105
spec 11968 12063 11974
subst 12069 12071 12011 12106 12107
= 11849 1487
+ 127 8
+ 5 128
= 12110 12111
spec 6593 1 6594
spec 12112 17 12113
refl 12058
law 12115
subst 12109 12057 12064 12114 12116
subst 12062 12065 12011 12108 12117
refl 12059
law 12119
subst 12061 12058 12011 12118 12120
+ 1 11849
= 11850 12122
* 288 42
= 11847 1
+ 1487 8966
+ 6190 1728
= 12127 1
+ 6315 8966
+ 5228 1728
= 12130 7408
refl 12129
law 12132
subst 12131 8966 2037 11982 12133
+ 1 1728
= 12127 12135
refl 12126
law 12137
subst 12136 1487 6315 7418 12138
subst 12128 12129 12009 12134 12139
* 728 8
+ 3328 2771
= 12141 12142
all 12143
spec 74 288 2531
spec 12144 1 12145
spec 11971 17 12146
subst 12125 12126 12009 12140 12147
+ 12124 12058
refl 12149
law 12150
subst 12123 12124 12009 12148 12151
subst 11851 12059 12012 12121 12152
subst 11851 12012 11855 12056 12153
subst 11851 11855 11836 12008 12154
subst 11846 42 5 8282 12155
refl 11838
law 12157
subst 11841 11838 11836 12156 12158
* 899 721
+ 6243 12160
+ 12161 11594
s 12162
+ 12163 1
= 12164 4662
imp 12165 89
all 12166
imp 12167 89
+ 4667 12162
= 17 12169
imp 12170 89
all 12171
imp 12172 89
imp 12173 89
imp 12168 12174
imp 12175 89
imp 12176 89
imp 4660 12177
imp 12178 89
imp 12179 89
imp 400 12180
imp 12181 89
imp 12182 89
imp 383 12183
imp 12184 89
imp 12185 89
all 12186
imp 12187 89
imp 12188 89
all 12189
imp 12190 89
s 11626
s 11628
s 11631
= 12194 1
+ 51 11635
s 11637
= 1 12197
= 12197 1
+ 11635 51
+ 51 11642
+ 12201 51
= 12202 1
+ 51 11640
+ 51 11643
= 12205 246
refl 12204
law 12207
subst 12206 11640 11635 11691 12208
+ 12201 1
+ 51 11686
= 12210 12211
spec 6652 11634 6653
spec 12212 51 12213
subst 12203 12204 12196 12209 12214
s 11635
= 1 12202
+ 11635 0
s 12218
+ 12201 0
s 12220
= 12221 208
add0 11635
law 12223
refl 12219
law 12225
subst 12222 12218 11635 12224 12226
addS 11635 0
law 12228
subst 12203 12219 12216 12227 12229
refl 12200
law 12231
subst 12217 12200 12216 12230 12232
= 12197 208
refl 12193
law 12235
subst 12234 11628 11635 11752 12236
subst 12199 12216 12200 12233 12237
subst 12199 12200 12196 12215 12238
subst 12198 12193 12196 12239 12236
= 12194 208
refl 12192
law 12242
subst 12241 11626 11635 11784 12243
subst 12195 12216 12200 12233 12244
subst 12195 12200 12196 12215 12245
subst 12195 12196 12193 12240 12246
+ 2681 2189
s 12248
= 402 12249
imp 12250 89
all 12251
imp 12252 89
imp 12253 456
all 12254
all 12255
all 12256
s 12161
+ 12258 1
+ 2189 728
s 12260
s 12261
* 12262 5
s 12263
= 12259 12264
imp 12265 89
all 12266
imp 12267 89
* 1 12264
+ 12269 12161
= 17 12270
imp 12271 89
all 12272
imp 12273 89
imp 12274 89
imp 12268 12275
imp 12276 89
imp 12277 89
imp 12257 12278
imp 12279 89
imp 12280 89
imp 400 12281
imp 12282 89
imp 12283 89
imp 383 12284
imp 12285 89
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
all 12290
imp 12291 89
s 12249
= 402 12293
imp 12294 89
all 12295
imp 12296 89
imp 12297 456
all 12298
all 12299
all 12300
s 12262
* 12302 5
s 12303
= 874 12304
imp 12305 89
all 12306
imp 12307 89
* 1 12304
+ 12309 127
= 17 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12308 12315
imp 12316 89
imp 12317 89
imp 12301 12318
imp 12319 89
imp 12320 89
imp 400 12321
imp 12322 89
imp 12323 89
imp 383 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
s 12293
= 402 12333
imp 12334 89
all 12335
imp 12336 89
imp 12337 456
all 12338
all 12339
all 12340
+ 12161 127
s 12342
+ 12343 1
s 12302
* 12345 5
s 12346
= 12344 12347
imp 12348 89
all 12349
imp 12350 89
* 1 12347
+ 12352 12342
= 17 12353
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 12351 12358
imp 12359 89
imp 12360 89
imp 12341 12361
imp 12362 89
imp 12363 89
imp 400 12364
imp 12365 89
imp 12366 89
imp 383 12367
imp 12368 89
imp 12369 89
all 12370
imp 12371 89
imp 12372 89
all 12373
imp 12374 89
imp 12332 12375
imp 12292 12376
+ 2820 1716
s 12378
= 402 12379
imp 12380 89
all 12381
imp 12382 89
imp 12383 456
all 12384
all 12385
all 12386
* 1765 5
s 12388
= 771 12389
imp 12390 89
all 12391
imp 12392 89
* 1 12389
+ 12394 142
= 17 12395
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
imp 12393 12400
imp 12401 89
imp 12402 89
imp 12387 12403
imp 12404 89
imp 12405 89
imp 400 12406
imp 12407 89
imp 12408 89
imp 383 12409
imp 12410 89
imp 12411 89
all 12412
imp 12413 89
imp 12414 89
all 12415
imp 12416 89
s 12379
= 402 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 456
all 12423
all 12424
all 12425
s 1765
* 12427 5
s 12428
= 874 12429
imp 12430 89
all 12431
imp 12432 89
* 1 12429
+ 12434 127
= 17 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12433 12440
imp 12441 89
imp 12442 89
imp 12426 12443
imp 12444 89
imp 12445 89
imp 400 12446
imp 12447 89
imp 12448 89
imp 383 12449
imp 12450 89
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
all 12455
imp 12456 89
s 12418
= 402 12458
imp 12459 89
all 12460
imp 12461 89
imp 12462 456
all 12463
all 12464
all 12465
s 12427
* 12467 5
s 12468
= 1580 12469
imp 12470 89
all 12471
imp 12472 89
* 1 12469
+ 12474 1578
= 17 12475
imp 12476 89
all 12477
imp 12478 89
imp 12479 89
imp 12473 12480
imp 12481 89
imp 12482 89
imp 12466 12483
imp 12484 89
imp 12485 89
imp 400 12486
imp 12487 89
imp 12488 89
imp 383 12489
imp 12490 89
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 12457 12497
imp 12417 12498
all 12499
spec 1611 11625 2531
spec 12500 11835 12501
spec 12377 11577 12502
mp 11484 2531 2531
intro 12504
intro 12505
mp 11531 2531 12506
intro 12507
dne 12508
mp 11484 12503 12509
mp 11529 12510 11791
subst 12191 12192 12193 12247 12511
subst 11834 11836 11838 12159 12512
mp 11434 11794 12513
intro 12514
intro 12515
+ 6243 6218
s 12517
+ 12518 1
= 12519 12264
imp 12520 89
all 12521
imp 12522 89
+ 12269 12517
= 17 12524
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 12523 12529
imp 12530 89
imp 12531 89
imp 12257 12532
imp 12533 89
imp 12534 89
imp 400 12535
imp 12536 89
imp 12537 89
imp 383 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
* 899 1578
+ 4571 12547
s 12548
+ 12549 1
= 12550 12304
imp 12551 89
all 12552
imp 12553 89
+ 12309 12548
= 17 12555
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 12554 12560
imp 12561 89
imp 12562 89
imp 12301 12563
imp 12564 89
imp 12565 89
imp 400 12566
imp 12567 89
imp 12568 89
imp 383 12569
imp 12570 89
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 12546 12578
imp 12579 89
imp 6860 12580
imp 3838 12581
* 2189 142
+ 12583 4571
s 12584
+ 12585 1
= 12586 12389
imp 12587 89
all 12588
imp 12589 89
+ 12394 12584
= 17 12591
imp 12592 89
all 12593
imp 12594 89
imp 12595 89
imp 12590 12596
imp 12597 89
imp 12598 89
imp 12387 12599
imp 12600 89
imp 12601 89
imp 400 12602
imp 12603 89
imp 12604 89
imp 383 12605
imp 12606 89
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
* 932 1578
+ 6781 12614
s 12615
+ 12616 1
= 12617 12429
imp 12618 89
all 12619
imp 12620 89
+ 12434 12615
= 17 12622
imp 12623 89
all 12624
imp 12625 89
imp 12626 89
imp 12621 12627
imp 12628 89
imp 12629 89
imp 12426 12630
imp 12631 89
imp 12632 89
imp 400 12633
imp 12634 89
imp 12635 89
imp 383 12636
imp 12637 89
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12613 12645
imp 12646 89
imp 8323 12647
imp 2402 12648
all 12649
spec 12650 1 2531
spec 12582 17 12651
mp 7894 12652 2531
mp 8013 12653 2531
mp 11532 12516 12654
mp 11437 2531 12655
intro 12656
gen 12657
mp 7896 7897 12658
intro 12659
dne 12660
intro 12661
intro 12662
gen 12663
gen 12664
intro 12665
gen 12666
mp 10833 11341 12667
intro 12668
intro 12669
gen 12670
gen 12671
gen 12672
mp 1822 10741 12673
intro 12674
s 11399
+ 12676 1
= 12677 1679
imp 12678 89
all 12679
imp 12680 89
+ 1684 11399
= 17 12682
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 12681 12687
imp 12688 89
imp 12689 89
imp 1676 12690
imp 12691 89
imp 12692 89
imp 400 12693
imp 12694 89
imp 12695 89
imp 383 12696
imp 12697 89
imp 12698 89
all 12699
imp 12700 89
imp 12701 89
all 12702
imp 12703 89
= 771 8052
imp 12705 89
all 12706
imp 12707 89
+ 8057 142
= 17 12709
imp 12710 89
all 12711
imp 12712 89
imp 12713 89
imp 12708 12714
imp 12715 89
imp 12716 89
imp 8049 12717
imp 12718 89
imp 12719 89
imp 400 12720
imp 12721 89
imp 12722 89
imp 383 12723
imp 12724 89
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
all 12729
imp 12730 89
imp 8080 119
imp 12731 12732
= 771 8160
imp 12734 89
all 12735
imp 12736 89
+ 8165 142
= 17 12738
imp 12739 89
all 12740
imp 12741 89
imp 12742 89
imp 12737 12743
imp 12744 89
imp 12745 89
imp 8157 12746
imp 12747 89
imp 12748 89
imp 400 12749
imp 12750 89
imp 12751 89
imp 383 12752
imp 12753 89
imp 12754 89
all 12755
imp 12756 89
imp 12757 89
all 12758
imp 12759 89
imp 8188 119
imp 12760 12761
all 12762
spec 1354 401 2531
spec 12763 1 12764
spec 12733 18 12765
mp 1707 12766 2531
+ 11625 1
= 12768 8052
imp 12769 89
all 12770
imp 12771 89
+ 8057 11624
= 17 12773
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
imp 12772 12778
imp 12779 89
imp 12780 89
imp 8049 12781
imp 12782 89
imp 12783 89
imp 400 12784
imp 12785 89
imp 12786 89
imp 383 12787
imp 12788 89
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 6860 12795
imp 2600 12796
= 1580 8160
imp 12798 89
all 12799
imp 12800 89
+ 8165 1578
= 17 12802
imp 12803 89
all 12804
imp 12805 89
imp 12806 89
imp 12801 12807
imp 12808 89
imp 12809 89
imp 8157 12810
imp 12811 89
imp 12812 89
imp 400 12813
imp 12814 89
imp 12815 89
imp 383 12816
imp 12817 89
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
all 12822
imp 12823 89
imp 8323 12824
imp 2402 12825
all 12826
spec 1611 127 2531
spec 12827 17 12828
spec 12797 5 12829
mp 1640 12830 2531
mp 1667 12831 2531
mp 12704 12767 12832
intro 12833
intro 12834
intro 12835
gen 12836
gen 12837
gen 12838
gen 12839
mp 1715 12675 12840
intro 12841
= 1057 1679
imp 12843 89
all 12844
imp 12845 89
+ 1684 1055
= 17 12847
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 12846 12852
imp 12853 89
imp 12854 89
imp 1676 12855
imp 12856 89
imp 12857 89
imp 400 12858
imp 12859 89
imp 12860 89
imp 383 12861
imp 12862 89
imp 12863 89
all 12864
imp 12865 89
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 7894 12870
imp 12871 89
imp 12872 89
all 12873
= 1057 8052
imp 12875 89
all 12876
imp 12877 89
+ 8057 1055
= 17 12879
imp 12880 89
all 12881
imp 12882 89
imp 12883 89
imp 12878 12884
imp 12885 89
imp 12886 89
imp 8049 12887
imp 12888 89
imp 12889 89
imp 400 12890
imp 12891 89
imp 12892 89
imp 383 12893
imp 12894 89
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
all 12899
imp 12900 89
imp 12901 89
imp 2429 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 1307 12907
spec 1097 17 2531
spec 12908 1 12909
mp 1419 12910 2531
s 11494
+ 12912 1
= 12913 8052
imp 12914 89
all 12915
imp 12916 89
+ 8057 11494
= 17 12918
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 12917 12923
imp 12924 89
imp 12925 89
imp 8049 12926
imp 12927 89
imp 12928 89
imp 400 12929
imp 12930 89
imp 12931 89
imp 383 12932
imp 12933 89
imp 12934 89
all 12935
imp 12936 89
imp 12937 89
all 12938
imp 12939 89
imp 2429 119
imp 3838 12941
all 4840
spec 1354 127 2531
spec 12943 1 12944
spec 12942 17 12945
mp 7894 2531 2531
intro 12947
intro 12948
mp 12871 2531 12949
intro 12950
dne 12951
mp 7894 12946 12952
mp 1640 12953 2531
mp 12869 2531 2531
intro 12955
intro 12956
mp 12871 2531 12957
intro 12958
dne 12959
subst 12940 1 17 12954 12960
mp 12704 2531 12961
intro 12962
gen 12963
mp 12874 12911 12964
intro 12965
dne 12966
intro 12967
intro 12968
gen 12969
gen 12970
gen 12971
mp 1612 12842 12972
intro 12973
spec 1482 5 8359
+ 288 546
= 8385 12976
imp 12977 89
all 12978
imp 12979 89
imp 12980 89
all 12981
imp 12982 89
imp 8399 8392
imp 12983 12984
+ 288 1518
= 12986 1530
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
all 12991
imp 12992 89
= 12986 1521
imp 12994 89
all 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 1528 13000
imp 12993 13001
all 13002
spec 1515 5 8420
spec 13003 17 13004
spec 12985 0 13005
= 1473 12976
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
imp 8399 13013
spec 1539 17 8433
spec 13014 5 13015
imp 8477 8399
imp 2486 13017
spec 8465 17 8467
spec 13018 5 13019
mp 1560 2531 2531
intro 13021
intro 13022
mp 1562 2531 13023
intro 13024
dne 13025
mp 1559 13026 8544
intro 13027
dne 13028
mp 296 13020 13029
mp 1495 13030 2531
mp 8376 13016 13031
mp 8431 13006 13032
spec 1552 17 8505
mp 1562 2531 8565
intro 13035
dne 13036
mp 300 13034 13037
mp 8358 13033 13038
mp 8368 12975 13039
mp 275 2531 13040
mp 296 2531 13029
imp 2027 300
imp 292 13043
all 13044
imp 13045 89
imp 2486 13046
imp 13047 89
imp 13048 89
imp 283 13049
mp 13048 2531 2531
intro 13051
intro 13052
mp 13050 2531 13053
intro 13054
dne 13055
mp 13045 2531 2531
intro 13057
intro 13058
mp 13047 13056 13059
intro 13060
dne 13061
spec 13044 1 13062
+ 288 69
= 13064 8351
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
all 13069
imp 13070 89
spec 1482 127 8359
= 13064 8424
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
all 13077
imp 13078 89
+ 721 163
= 13080 12976
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
all 13085
imp 13086 89
= 13080 7931
imp 13088 89
all 13089
imp 13090 89
imp 13091 89
all 13092
imp 13093 89
imp 8399 13094
imp 13087 13095
+ 728 1518
= 13097 1530
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
all 13102
imp 13103 89
= 13097 1521
imp 13105 89
all 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
imp 1528 13111
imp 13104 13112
all 13113
spec 1515 127 8420
spec 13114 17 13115
spec 13096 0 13116
+ 288 70
= 8350 13118
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
all 13123
imp 13124 89
spec 13014 127 13015
= 9661 8455
imp 13127 89
all 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13133 8399
imp 2510 13134
= 546 728
imp 13136 89
all 13137
imp 13138 89
+ 127 6208
+ 17 2915
= 13140 13141
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
all 13146
imp 13147 89
imp 13148 1528
imp 13139 13149
all 13150
spec 1549 142 8466
spec 13151 17 13152
spec 13135 127 13153
mp 292 13154 2531
= 7612 8455
imp 13156 89
all 13157
imp 13158 89
imp 13159 89
all 13160
imp 13161 89
+ 721 2771
= 8488 13163
imp 13164 89
all 13165
imp 13166 89
imp 13167 89
all 13168
imp 13169 89
imp 13162 13170
+ 17 6208
= 13172 7633
imp 13173 89
all 13174
imp 13175 89
imp 13176 89
all 13177
imp 13178 89
imp 13148 13179
all 13180
spec 1540 142 2531
spec 13181 127 13182
spec 13171 17 13183
mp 7601 13184 2531
mp 9658 13155 13185
mp 13125 13126 13186
mp 13079 13117 13187
mp 300 13034 2531
mp 8358 13188 13189
mp 13071 13072 13190
mp 296 13063 13191
mp 292 13192 2531
intro 13193
intro 13194
gen 13195
mp 1565 13042 13196
intro 13197
mp 1568 13041 13198
intro 13199
intro 13200
intro 13201
gen 13202
gen 13203
gen 13204
gen 13205
mp 1577 12974 13206
intro 13207
+ 0 1520
= 1519 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
all 13214
imp 13215 89
= 7946 1474
imp 13217 89
all 13218
imp 13219 89
spec 13214 0 2531
= 7940 8351
spec 13218 1 2531
= 163 1
+ 0 163
= 1 13225
= 13225 1
+ 0 8750
spec 3 8750 2531
= 13225 2
refl 8351
law 13231
subst 13230 70 8750 8757 13232
subst 13227 13228 8750 13229 13233
subst 13226 8351 8750 13234 13232
subst 13224 8750 8351 13235 8757
subst 8753 70 5 2531 8759
subst 1925 70 8351 13236 13237
subst 7948 5 8351 13238 7958
mp 13222 13223 13239
intro 13240
mp 13220 13221 13241
intro 13242
mp 13216 2531 13243
intro 13244
gen 13245
mp 260 2531 13246
intro 13247
dne 13248
intro 13249
gen 13250
gen 13251
mp 1554 13208 13252
intro 13253
+ 127 2632
= 8444 13255
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
all 13260
imp 13261 89
+ 142 2771
= 9661 13263
imp 13264 89
all 13265
imp 13266 89
imp 13267 89
all 13268
imp 13269 89
+ 721 6208
+ 288 2915
= 13271 13272
imp 13273 89
all 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
* 728 589
+ 288 13280
= 13281 13263
imp 13282 89
all 13283
imp 13284 89
spec 13277 69 2531
* 721 69
+ 142 13287
* 721 70
+ 127 13289
= 13288 13290
spec 13283 70 2531
= 13281 1
* 8600 5
+ 142 13294
* 1774 17
+ 288 13296
= 13297 1
+ 288 8600
= 13299 1
= 8444 1
+ 127 8973
* 1774 5
+ 142 13303
= 13304 1
* 17 721
* 1 13306
+ 13307 127
* 728 163
+ 142 13309
= 1 13310
= 13310 1
+ 127 13307
spec 11094 13307 11095
= 13310 143
= 13309 1
* 721 8750
* 728 8851
= 13318 1
* 1 8600
* 5 1774
= 13321 59
spec 7393 17 7394
refl 13320
law 13324
subst 13322 8600 13306 13323 13325
* 7415 17
* 5 728
* 13328 1
* 5 2771
= 13329 13330
spec 85 721 9233
spec 13331 17 13332
* 2632 17
* 3328 127
= 13335 8754
spec 7393 1 7394
refl 13334
law 13338
subst 13336 2632 7415 13337 13339
= 1 13335
* 3328 1
* 728 59
= 13342 13343
* 6208 1
* 899 59
= 13345 13346
all 13347
spec 86 721 2531
spec 13348 1 13349
spec 13344 17 13350
subst 13341 13334 13317 13351 13339
subst 13319 13334 13327 13340 13352
subst 13319 13327 13320 13333 13353
subst 13319 13320 13307 13326 13354
= 13309 2771
refl 13289
law 13357
subst 13356 70 8750 8757 13358
subst 13316 13317 13307 13355 13359
refl 13290
law 13361
subst 13315 13289 13307 13360 13362
subst 13312 13313 13308 13314 13363
subst 13311 13290 13308 13364 13362
= 13304 143
= 13303 1
* 13306 1
* 127 728
* 13369 5
= 13370 1
* 17 7415
* 127 13328
= 13373 1
* 8750 721
spec 9262 721 9263
* 70 721
* 163 728
= 13378 7392
refl 13377
law 13380
subst 13379 70 8750 8757 13381
= 1 13378
spec 9129 721 9273
subst 13383 13377 13372 13384 13381
subst 13374 13377 13375 13382 13385
subst 13374 13375 13307 13376 13386
* 17 2632
* 127 3328
= 13389 546
refl 13388
law 13391
subst 13390 2632 7415 13337 13392
* 13369 1
* 127 2771
= 13394 13395
spec 9271 721 9272
spec 13396 1 13397
subst 13371 13388 13372 13393 13398
subst 13371 13372 13307 13387 13399
= 13303 64
refl 8973
law 13402
subst 13401 8600 13306 13323 13403
subst 13367 13368 13307 13400 13404
refl 13302
law 13406
subst 13366 8973 13307 13405 13407
subst 13305 13313 13308 13314 13408
subst 13305 13308 13290 13365 13409
+ 142 64
= 8444 13411
= 1 1774
refl 8600
law 13414
subst 13413 8600 288 2531 13415
refl 1488
law 13417
subst 13412 288 8600 13416 13418
subst 13301 13302 13290 13410 13419
subst 13300 1488 13290 13420 2531
+ 288 8750
= 13297 13422
refl 13295
law 13424
subst 13423 8600 288 2531 13425
subst 13298 1486 13290 13421 13426
* 5 13306
+ 13428 142
= 1 13297
+ 142 13428
spec 11013 13428 11014
= 13297 5170
= 13296 1
* 13306 5
* 13369 17
= 13436 1
* 17 5228
* 127 5888
= 13439 1
* 9056 721
= 9255 9278
spec 9130 17 9131
spec 13442 721 13443
* 69 721
* 589 728
= 13446 7392
spec 8755 5 8756
refl 13445
law 13449
subst 13447 69 9056 13448 13450
= 1 13446
= 2001 9210
spec 9271 5 9272
spec 13453 721 13454
subst 13452 13445 13438 13455 13450
subst 13440 13445 13441 13451 13456
subst 13440 13441 13428 13444 13457
* 17 6190
* 127 6195
= 13460 546
refl 13459
law 13462
subst 13461 6190 5228 7395 13463
spec 13396 5 13397
subst 13437 13459 13438 13464 13465
subst 13437 13438 13428 13458 13466
= 13296 8750
refl 13294
law 13469
subst 13468 8600 13306 13323 13470
subst 13434 13435 13428 13467 13471
subst 13433 13294 13428 13472 13425
subst 13298 13431 13429 13432 13473
subst 13430 13295 13429 13474 13425
= 13281 5170
= 13280 1
* 721 9056
* 728 2047
= 13479 1
* 5 8600
* 17 1774
= 13482 70
refl 13481
law 13484
subst 13483 8600 13306 13323 13485
* 5228 17
* 5888 1
* 17 2771
= 13488 13489
spec 9130 721 9131
spec 13490 17 13491
* 6190 17
* 6195 127
= 13494 8754
refl 13493
law 13496
subst 13495 6190 5228 7395 13497
= 1 13494
* 6195 1
* 728 70
= 13500 13501
spec 13348 5 13349
spec 13502 17 13503
subst 13499 13493 13478 13504 13497
subst 13480 13493 13487 13498 13505
subst 13480 13487 13481 13492 13506
subst 13480 13481 13428 13486 13507
= 13280 2771
refl 13287
law 13510
subst 13509 69 9056 13448 13511
subst 13477 13478 13428 13508 13512
refl 13288
law 13514
subst 13476 13287 13428 13513 13515
subst 13293 13431 13429 13432 13516
subst 13293 13429 13295 13475 13517
subst 13293 13295 13290 13427 13518
mp 13291 13292 13519
intro 13520
mp 13285 13286 13521
intro 13522
mp 13279 2531 13523
intro 13524
gen 13525
mp 1491 2531 13526
intro 13527
dne 13528
mp 13270 2531 13529
intro 13530
gen 13531
mp 1494 2531 13532
intro 13533
dne 13534
mp 13262 2531 13535
intro 13536
gen 13537
mp 1544 2531 13538
intro 13539
dne 13540
intro 13541
intro 13542
gen 13543
gen 13544
gen 13545
gen 13546
mp 1551 13254 13547
intro 13548
spec 9656 1 2531
= 1521 1519
spec 8438 5 2531
+ 142 8966
= 1 13553
refl 1519
law 13555
subst 13554 1519 1521 2531 13556
mp 13551 13552 13557
intro 13558
mp 8440 13550 13559
intro 13560
mp 9658 2531 13561
intro 13562
gen 13563
mp 1524 2531 13564
intro 13565
dne 13566
mp 8443 2531 13567
intro 13568
gen 13569
mp 1527 2531 13570
intro 13571
dne 13572
intro 13573
gen 13574
gen 13575
gen 13576
mp 1541 13549 13577
intro 13578
= 7593 13255
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
all 13584
imp 13585 89
= 7612 13263
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
+ 728 6208
= 13594 13272
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
all 13599
imp 13600 89
+ 899 6219
+ 721 4090
= 13602 13603
imp 13604 89
all 13605
imp 13606 89
imp 13607 89
all 13608
imp 13609 89
* 899 148
+ 728 13611
= 13612 13272
imp 13613 89
all 13614
imp 13615 89
spec 13608 150 2531
* 728 150
+ 721 13618
* 728 25
+ 142 13620
= 13619 13621
spec 13614 25 2531
= 13612 1
+ 721 1774
+ 13625 3328
+ 728 11398
+ 13627 4564
= 13628 1
+ 288 6195
+ 13630 3328
+ 721 6218
+ 13632 4564
= 13633 1
+ 9661 6195
+ 721 4564
+ 13636 6218
= 13637 1
+ 13263 6195
+ 288 6208
+ 13640 6218
= 13641 1
+ 5888 142
+ 7392 13643
* 899 150
+ 288 13645
= 1 13646
= 13646 1
+ 7392 5888
+ 142 13649
* 5 899
+ 13651 5905
+ 288 13652
= 13653 1
+ 142 5888
+ 7392 13655
+ 288 5905
+ 13651 13657
+ 13651 1
= 13658 13659
spec 11013 5888 11014
refl 13656
law 13662
subst 13660 13655 13643 13661 13663
+ 288 13659
+ 13651 5170
= 13665 13666
+ 721 8
+ 5 10293
= 13668 13669
all 13670
spec 34 142 2531
spec 13671 7392 13672
spec 13667 5888 13673
subst 13654 13656 13644 13664 13674
= 13646 5170
= 13645 1
* 728 42
* 899 7944
= 13679 1
+ 2771 6195
+ 6208 6218
= 13682 1
+ 7392 6195
+ 13651 6218
= 13685 13659
= 2915 5982
spec 66 728 2531
spec 13687 17 13688
refl 13684
law 13690
subst 13686 6195 5888 13689 13691
+ 1 6218
= 13682 13693
spec 13687 1 13688
refl 13681
law 13696
subst 13694 2771 7392 13695 13697
subst 13683 13684 13649 13692 13698
* 899 8
+ 6208 2915
= 13700 13701
* 932 8
+ 6219 4090
= 13703 13704
all 13705
spec 74 728 2531
spec 13706 1 13707
spec 13702 17 13708
subst 13680 13681 13649 13699 13709
= 13645 2915
spec 5987 1 5988
refl 13620
law 13713
subst 13711 25 42 13712 13714
subst 13677 13678 13649 13710 13715
refl 13621
law 13717
subst 13676 13620 13649 13716 13718
subst 13648 13650 13644 13675 13719
subst 13647 13621 13644 13720 13718
+ 7392 142
+ 13722 5888
+ 13651 288
+ 13724 5905
= 13725 1
+ 13724 1
= 13727 13666
* 17 932
+ 13729 5
+ 13730 1
+ 13729 8
= 13731 13732
all 13733
spec 23 7392 2531
spec 13734 142 13735
spec 13728 5888 13736
subst 13726 13656 13644 13664 13737
+ 13722 6195
+ 13724 6218
= 13740 13727
refl 13739
law 13742
subst 13741 6195 5888 13689 13743
= 13641 13693
= 13640 1
+ 142 7392
spec 11013 7392 11014
= 13640 5170
refl 13263
law 13750
subst 13749 2771 7392 13695 13751
subst 13746 13747 13722 13748 13752
refl 13639
law 13754
subst 13745 13263 13722 13753 13755
subst 13642 13739 13723 13744 13756
subst 13642 13723 13644 13738 13757
subst 13642 13644 13621 13721 13758
= 13637 13693
refl 13635
law 13761
subst 13760 9661 13263 2531 13762
subst 13638 13639 13621 13759 13763
+ 5888 288
+ 13328 13765
= 1 13637
+ 13328 288
+ 13768 5888
+ 4574 721
+ 13770 5905
= 13771 1
+ 288 5888
+ 13328 13773
+ 721 5905
+ 4574 13775
+ 4574 1
= 13776 13777
= 10293 7746
spec 15 288 2531
spec 13779 5888 13780
refl 13774
law 13782
subst 13778 13773 13765 13781 13783
+ 13770 1
+ 4574 10293
= 13785 13786
+ 4588 5
+ 13788 1
+ 4588 8
= 13789 13790
all 13791
spec 23 13328 2531
spec 13792 288 13793
spec 13787 5888 13794
subst 13772 13774 13766 13784 13795
+ 13768 6195
+ 13770 6218
= 13798 13785
refl 13797
law 13800
subst 13799 6195 5888 13689 13801
= 13636 1
+ 288 13328
spec 13779 13328 13780
= 13636 10293
spec 13687 5 13688
refl 9661
law 13808
subst 13806 3328 13328 13807 13809
subst 13803 13804 13768 13805 13810
subst 13760 9661 13768 13811 13762
subst 13638 13797 13769 13802 13812
subst 13638 13769 13766 13796 13813
subst 13767 13635 13766 13814 13762
+ 13765 13328
+ 5905 721
+ 13817 4574
= 13818 1
+ 5888 13768
+ 5905 13777
+ 4574 5938
= 13821 13822
+ 2298 1
+ 5 13824
= 5919 13825
all 13826
spec 34 5888 2531
spec 13827 13328 13828
spec 13823 288 13829
+ 5888 13804
+ 721 4574
+ 5905 13832
= 13833 5938
refl 13831
law 13835
subst 13834 13804 13768 13805 13836
+ 13817 1
+ 5905 10293
= 13838 13839
spec 5921 288 5922
spec 13840 13328 13841
subst 13819 13831 13820 13837 13842
subst 13819 13820 13766 13830 13843
+ 13765 3328
+ 13817 4564
= 13846 13838
refl 13845
law 13848
subst 13847 3328 13328 13807 13849
+ 1 4564
= 13633 13851
= 13632 1
= 13632 10293
refl 13630
law 13855
subst 13854 6195 5888 13689 13856
subst 13853 13773 13765 13781 13857
refl 13631
law 13859
subst 13852 13630 13765 13858 13860
subst 13634 13845 13816 13850 13861
subst 13634 13816 13766 13844 13862
subst 13634 13766 13635 13815 13863
subst 13634 13635 13621 13764 13864
= 13628 13851
refl 13626
law 13867
subst 13866 13625 13630 2531 13868
subst 13629 13631 13621 13865 13869
+ 13369 721
+ 13328 13871
= 1 13628
+ 13871 13328
* 142 899
+ 13875 728
+ 13876 4574
= 13877 1
+ 13328 721
+ 13369 13879
+ 13875 13777
+ 13875 1
+ 4574 13882
= 13881 13883
* 288 932
+ 13885 8
+ 13885 1
+ 5 13887
= 13886 13888
all 13889
spec 34 13369 2531
spec 13890 13328 13891
spec 13884 721 13892
+ 721 13328
+ 13369 13894
+ 728 4574
+ 13875 13896
= 13897 13882
spec 5928 13328 5929
refl 13895
law 13900
subst 13898 13894 13879 13899 13901
+ 13876 1
+ 13875 5914
= 13903 13904
+ 13885 5
+ 13906 1
= 13907 13886
all 13908
spec 23 13369 2531
spec 13909 721 13910
spec 13905 13328 13911
subst 13878 13895 13880 13902 13912
subst 13878 13880 13872 13893 13913
+ 13871 3328
+ 13876 4564
= 13916 13903
refl 13915
law 13918
subst 13917 3328 13328 13807 13919
= 13627 1
+ 721 13369
spec 5928 13369 5929
= 13627 5914
spec 13687 127 13688
refl 13625
law 13926
subst 13924 1774 13369 13925 13927
subst 13921 13922 13871 13923 13928
subst 13866 13625 13871 13929 13868
subst 13629 13915 13874 13920 13930
subst 13629 13874 13872 13914 13931
subst 13873 13626 13872 13932 13868
+ 13328 13369
+ 721 13934
+ 4574 13875
+ 728 13936
= 13937 1
+ 13328 13922
+ 728 13875
+ 4574 13940
= 13941 13777
refl 13939
law 13943
subst 13942 13922 13871 13923 13944
+ 728 13777
+ 4574 5914
= 13946 13947
spec 5944 13328 5945
spec 13948 13369 13949
subst 13938 13939 13872 13945 13950
= 13612 5914
= 13611 1
* 728 7944
+ 17 142
* 899 13955
= 13956 1
+ 3328 1774
+ 4564 11398
= 13959 1
+ 13328 1774
+ 4574 11398
= 13962 13777
refl 13961
law 13964
subst 13963 1774 13369 13925 13965
+ 1 11398
= 13959 13967
refl 13958
law 13969
subst 13968 3328 13328 13807 13970
subst 13960 13961 13934 13966 13971
* 899 25
+ 4564 2915
= 13973 13974
spec 13706 5 13707
spec 13975 127 13976
subst 13957 13958 13934 13972 13977
= 13611 2915
spec 11094 5 11095
refl 13618
law 13981
subst 13979 150 7944 13980 13982
subst 13953 13954 13934 13978 13983
refl 13619
law 13985
subst 13952 13618 13934 13984 13986
subst 13624 13935 13872 13951 13987
subst 13624 13872 13626 13933 13988
subst 13624 13626 13621 13870 13989
mp 13622 13623 13990
intro 13991
mp 13616 13617 13992
intro 13993
mp 13610 2531 13994
intro 13995
gen 13996
mp 13266 2531 13997
intro 13998
dne 13999
mp 13601 2531 14000
intro 14001
gen 14002
mp 13269 2531 14003
intro 14004
dne 14005
mp 13593 2531 14006
intro 14007
gen 14008
mp 1491 2531 14009
intro 14010
dne 14011
mp 13586 2531 14012
intro 14013
gen 14014
mp 1494 2531 14015
intro 14016
dne 14017
intro 14018
intro 14019
gen 14020
gen 14021
gen 14022
gen 14023
mp 1517 13579 14024
intro 14025
+ 127 161
= 1520 14027
imp 14028 89
all 14029
imp 14030 89
= 1520 161
imp 14032 89
all 14033
imp 14034 89
= 1487 6611
imp 14036 89
all 14037
imp 14038 89
imp 14039 2466
imp 2751 14040
= 2632 18
imp 14042 89
all 14043
imp 14044 89
imp 14045 2890
imp 2894 14046
all 14047
spec 1471 127 2531
spec 14048 17 14049
spec 14041 163 14050
= 163 163
spec 14033 5 2531
refl 163
law 14054
mp 14052 14053 14055
intro 14056
mp 14035 14051 14057
= 546 1473
spec 14029 1 2531
= 1518 1
= 1 14027
refl 1473
law 14063
subst 14062 1473 1474 2531 14064
+ 0 1518
= 1 14066
= 14066 1
+ 0 8754
spec 3 8754 2531
= 14066 2
refl 1474
law 14072
subst 14071 546 8754 9239 14073
subst 14068 14069 8754 14070 14074
subst 14067 1474 8754 14075 14073
subst 14061 8754 1474 14076 9239
subst 14061 1474 1473 14065 14077
mp 14059 14060 14078
intro 14079
mp 14031 14058 14080
mp 1545 2531 14081
intro 14082
gen 14083
mp 1477 2531 14084
intro 14085
dne 14086
mp 550 2531 14087
intro 14088
gen 14089
mp 1480 2531 14090
intro 14091
dne 14092
intro 14093
gen 14094
gen 14095
mp 1484 14026 14096
intro 14097
+ 5 17
= 546 14099
imp 14100 89
all 14101
imp 14102 89
= 1520 18
imp 14104 89
all 14105
imp 14106 89
imp 14107 4735
imp 2453 14108
= 1487 18
imp 14110 89
all 14111
imp 14112 89
imp 14113 2751
imp 8909 14114
all 14115
spec 1466 17 2531
spec 14116 1 14117
spec 14109 5 14118
mp 1462 14119 2531
spec 9908 1 9909
subst 4735 8 13 14121 2531
mp 14103 14120 14122
intro 14123
intro 14124
gen 14125
gen 14126
gen 14127
mp 1472 14098 14128
intro 14129
= 1520 11077
imp 14131 89
all 14132
+ 1578 1
= 14134 142
imp 14135 89
all 14136
imp 14137 89
spec 102 142 2531
subst 2894 0 17 10626 14139
intro 14140
= 128 0
imp 14142 89
all 14143
imp 14144 89
spec 1453 17 2531
+ 1055 1
+ 0 142
= 14147 14148
imp 14149 89
all 14150
imp 14151 89
+ 0 5
= 6612 14153
imp 14154 89
all 14155
imp 14156 89
= 143 0
imp 14158 89
all 14159
imp 14160 89
imp 14157 14161
= 11675 18
imp 14163 89
all 14164
imp 14165 89
= 5170 17
imp 14167 89
all 14168
imp 14169 89
imp 14166 14170
all 14171
spec 181 17 2531
spec 14172 0 14173
spec 14162 127 14174
= 14134 14148
imp 14176 89
all 14177
imp 14178 89
= 14147 1578
imp 14180 89
all 14181
imp 14182 89
+ 7745 1
= 14184 11399
imp 14185 89
all 14186
imp 14187 89
+ 11399 1
= 14189 5
imp 14190 89
all 14191
imp 14192 89
= 14184 5
imp 14194 89
all 14195
imp 14196 89
imp 14193 14197
imp 14188 14198
+ 288 721
+ 14200 1
= 14201 17
imp 14202 89
all 14203
imp 14204 89
= 14201 5
imp 14206 89
all 14207
imp 14208 89
imp 123 14209
imp 14205 14210
all 14211
spec 140 11092 2531
spec 14212 11077 14213
spec 14199 7770 14214
= 11092 11077
= 1055 1
imp 14217 14197
spec 125 11092 2531
spec 14218 11077 14219
mp 14216 14220 11099
mp 14183 14215 14221
= 143 14148
imp 14223 89
all 14224
imp 14225 89
= 14189 288
imp 14227 89
all 14228
imp 14229 89
= 5170 5
imp 14231 89
all 14232
imp 14233 89
imp 14234 14193
imp 14230 14235
+ 721 288
+ 14237 1
= 14238 17
imp 14239 89
all 14240
imp 14241 89
= 14238 5
imp 14243 89
all 14244
imp 14245 89
imp 123 14246
imp 14242 14247
all 14248
spec 140 11077 2531
spec 14249 127 14250
spec 14236 7770 14251
mp 14138 14252 2531
= 127 7770
imp 2480 14234
spec 125 127 2531
spec 14255 7770 14256
= 1 14148
refl 7770
law 14259
subst 14258 7770 127 7771 14260
mp 14254 14257 14261
mp 14226 14253 14262
mp 14179 14222 14263
mp 14152 14175 14264
mp 14145 14146 14265
mp 1833 14141 14266
intro 14267
= 10054 142
imp 14269 89
all 14270
imp 14271 89
= 14134 1485
imp 14273 89
all 14274
imp 14275 89
= 14189 8600
imp 14277 89
all 14278
imp 14279 89
+ 8600 1
= 14281 5
imp 14282 89
all 14283
imp 14284 89
imp 14285 14193
imp 14280 14286
spec 14249 1520 14250
spec 14287 127 14288
= 11077 1520
= 1578 1
imp 14291 14193
spec 125 11077 2531
spec 14292 1520 14293
= 1 1485
refl 1520
law 14296
subst 14295 1520 11077 2531 14297
mp 14290 14294 14298
mp 14276 14289 14299
= 9837 142
imp 14301 89
all 14302
imp 14303 89
= 10054 8966
imp 14305 89
all 14306
imp 14307 89
= 14281 1728
imp 14309 89
all 14310
imp 14311 89
+ 1728 1
= 14313 5
imp 14314 89
all 14315
imp 14316 89
imp 14317 14285
imp 14312 14318
+ 1774 1
= 14320 17
imp 14321 89
all 14322
imp 14323 89
= 14320 5
imp 14325 89
all 14326
imp 14327 89
imp 123 14328
imp 14324 14329
all 14330
spec 140 1520 2531
spec 14331 1518 14332
spec 14319 127 14333
= 5170 288
imp 14335 89
all 14336
imp 14337 89
= 10293 721
imp 14339 89
all 14340
imp 14341 89
= 14281 6190
imp 14343 89
all 14344
imp 14345 89
imp 123 14346
imp 14342 14347
= 5914 728
imp 14349 89
all 14350
imp 14351 89
+ 6195 1
= 14353 3328
imp 14354 89
all 14355
imp 14356 89
imp 123 14357
imp 14352 14358
all 14359
= 4606 127
imp 14361 89
all 14362
imp 14363 89
+ 4564 1
= 14365 163
imp 14366 89
all 14367
imp 14368 89
imp 123 14369
imp 14364 14370
all 14371
all 14372
spec 172 142 2531
spec 14373 142 14374
spec 14360 1 14375
spec 14348 5 14376
spec 107 142 2531
mp 14338 14377 14378
imp 569 565
spec 221 5 2531
spec 14380 1 14381
mp 215 14382 2531
mp 219 14379 14383
mp 14308 14334 14384
= 1518 127
= 8966 1
imp 14387 14317
spec 125 1518 2531
spec 14388 127 14389
mp 14386 14390 2531
mp 14304 14385 14391
mp 14272 14300 14392
mp 14138 14268 14393
mp 2470 2531 14394
intro 14395
spec 3378 1 2531
= 8436 1578
+ 1 6190
= 14399 10416
= 6190 142
imp 14400 14401
= 7413 13
= 6195 5
imp 14403 14404
all 14405
spec 46 1487 2531
spec 14406 127 14407
spec 14402 142 14408
= 7593 1
+ 8966 1487
+ 1728 6190
= 14412 1
* 288 25
* 721 150
= 14415 1
= 14415 2632
refl 14414
law 14418
subst 14417 25 5 2531 14419
subst 14416 1485 1578 2531 14420
= 1 14415
* 721 128
+ 1728 2632
= 14423 14424
spec 12144 17 12145
spec 14425 1 14426
subst 14422 14414 14411 14427 14419
subst 14413 14414 1578 14421 14428
= 7593 14399
= 1 1728
refl 8966
law 14432
subst 14431 8966 142 2531 14433
refl 8436
law 14435
subst 14430 142 8966 14434 14436
subst 14410 14411 1578 14429 14437
mp 14398 14409 14438
mp 2467 14397 14439
intro 14440
mp 3380 2531 14441
intro 14442
gen 14443
mp 122 2531 14444
intro 14445
dne 14446
mp 2470 2531 14447
intro 14448
mp 215 14396 14449
intro 14450
dne 14451
mp 2470 2531 14452
intro 14453
gen 14454
mp 14133 2531 14455
intro 14456
dne 14457
mp 2453 2531 14458
intro 14459
gen 14460
mp 549 2531 14461
intro 14462
dne 14463
intro 14464
intro 14465
gen 14466
gen 14467
gen 14468
mp 1467 14130 14469
intro 14470
spec 229 1 2531
spec 228 0 14472
mp 1452 14473 2531
mp 112 14474 10522
intro 14475
gen 14476
mp 1454 14471 14477
intro 14478
mp 1434 2531 2531
intro 14480
intro 14481
mp 1436 2531 14482
intro 14483
dne 14484
mp 275 2531 2531
intro 14486
intro 14487
mp 1433 14485 14488
intro 14489
dne 14490
mp 275 2531 14491
mp 1436 2531 8565
intro 14493
dne 14494
mp 300 2531 14495
mp 306 2531 2531
intro 14497
intro 14498
mp 308 2531 14499
intro 14500
dne 14501
mp 303 2531 2531
intro 14503
intro 14504
mp 305 14502 14505
intro 14506
dne 14507
spec 302 1 14508
mp 296 14509 2531
mp 300 14510 2531
intro 14511
intro 14512
gen 14513
mp 1439 14496 14514
intro 14515
mp 1442 14492 14516
intro 14517
intro 14518
gen 14519
gen 14520
gen 14521
mp 1449 14479 14522
intro 14523
spec 1426 1 2531
mp 1354 2531 2531
intro 14526
intro 14527
mp 1425 14525 14528
intro 14529
dne 14530
gen 14531
mp 1428 14524 14532
intro 14533
= 771 1061
imp 14535 89
all 14536
imp 14537 89
+ 1066 142
= 17 14539
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 14538 14544
imp 14545 89
imp 14546 89
imp 1054 14547
imp 14548 89
imp 14549 89
imp 400 14550
imp 14551 89
imp 14552 89
imp 383 14553
imp 14554 89
imp 14555 89
all 14556
imp 14557 89
imp 14558 89
all 14559
imp 14560 89
imp 7839 119
imp 14561 14562
all 14563
all 14564
imp 14565 89
imp 1423 14566
imp 14567 89
imp 1426 14568
all 14569
imp 1156 119
imp 4770 14571
all 14572
all 14573
= 771 387
imp 14575 89
all 14576
imp 14577 89
+ 392 142
= 17 14579
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 14578 14584
imp 14585 89
imp 14586 89
imp 483 14587
imp 14588 89
imp 14589 89
imp 400 14590
imp 14591 89
imp 14592 89
imp 383 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
imp 1185 119
imp 14601 14602
all 14603
all 14604
imp 14605 89
imp 14574 14606
imp 14607 89
ind 1426
spec 1157 1 2531
mp 1156 14610 2531
subst 7851 1 0 14611 7855
subst 1925 0 1 14612 10979
intro 14613
intro 14614
gen 14615
gen 14616
mp 14574 2531 14617
spec 1187 5 2531
mp 14601 14619 2531
subst 1925 51 1 7856 14620
intro 14621
intro 14622
gen 14623
gen 14624
mp 14605 14618 14625
intro 14626
mp 14608 14609 14627
mp 1423 2531 2531
intro 14629
intro 14630
mp 1425 2531 14631
intro 14632
dne 14633
mp 1423 2531 14634
= 127 8
imp 14636 89
imp 6860 14637
imp 14638 89
imp 14639 89
imp 3838 14640
imp 14641 89
imp 14642 89
all 14643
imp 14644 89
imp 14645 89
all 14646
imp 8323 1309
imp 14648 89
imp 14649 89
imp 2402 14650
imp 14651 89
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
all 14656
imp 14657 89
imp 1707 14658
spec 1322 17 2531
spec 14659 5 14660
mp 14561 14661 2531
= 127 17
= 142 8
imp 14664 89
imp 11297 14665
imp 14666 89
imp 14667 89
imp 4361 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
= 1613 8052
imp 14676 89
all 14677
imp 14678 89
+ 8057 288
= 17 14680
imp 14681 89
all 14682
imp 14683 89
imp 14684 89
imp 14679 14685
imp 14686 89
imp 14687 89
imp 8049 14688
imp 14689 89
imp 14690 89
imp 400 14691
imp 14692 89
imp 14693 89
imp 383 14694
imp 14695 89
imp 14696 89
all 14697
imp 14698 89
imp 14699 89
all 14700
imp 14701 89
= 402 3073
imp 14703 89
all 14704
imp 14705 89
imp 14706 456
all 14707
all 14708
all 14709
* 8041 5
s 14711
= 874 14712
imp 14713 89
all 14714
imp 14715 89
* 1 14712
+ 14717 127
= 17 14718
imp 14719 89
all 14720
imp 14721 89
imp 14722 89
imp 14716 14723
imp 14724 89
imp 14725 89
imp 14710 14726
imp 14727 89
imp 14728 89
imp 400 14729
imp 14730 89
imp 14731 89
imp 383 14732
imp 14733 89
imp 14734 89
all 14735
imp 14736 89
imp 14737 89
all 14738
imp 14739 89
imp 14740 1309
imp 14741 89
imp 14742 89
imp 7738 14743
imp 14744 89
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
all 14749
imp 14750 89
imp 8188 14751
spec 1322 142 2531
spec 14752 17 14753
mp 14702 14754 2531
= 142 127
= 288 142
= 721 1
subst 4875 142 8 2531 4999
= 5986 18
= 2158 2545
imp 14761 89
all 14762
imp 14763 89
+ 2550 721
= 17 14765
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
imp 14764 14770
imp 14771 89
imp 14772 89
imp 2543 14773
imp 14774 89
imp 14775 89
imp 400 14776
imp 14777 89
imp 14778 89
imp 383 14779
imp 14780 89
imp 14781 89
all 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
= 2622 2692
imp 14788 89
all 14789
imp 14790 89
+ 2697 728
= 17 14792
imp 14793 89
all 14794
imp 14795 89
imp 14796 89
imp 14791 14797
imp 14798 89
imp 14799 89
imp 2689 14800
imp 14801 89
imp 14802 89
imp 400 14803
imp 14804 89
imp 14805 89
imp 383 14806
imp 14807 89
imp 14808 89
all 14809
imp 14810 89
imp 14811 89
all 14812
imp 14813 89
imp 2886 2480
imp 14814 14815
imp 3030 119
imp 2859 14817
all 14818
all 14819
= 771 6118
imp 14821 89
all 14822
imp 14823 89
+ 6123 142
= 17 14825
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 14824 14830
imp 14831 89
imp 14832 89
imp 6115 14833
imp 14834 89
imp 14835 89
imp 400 14836
imp 14837 89
imp 14838 89
imp 383 14839
imp 14840 89
imp 14841 89
all 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 6146 119
imp 14847 14848
all 14849
all 14850
imp 14851 89
imp 14820 14852
mp 14820 2531 2531
intro 14854
intro 14855
mp 14853 2531 14856
intro 14857
dne 14858
spec 14819 127 14859
spec 14816 5 14860
mp 14787 14861 2531
mp 4361 14862 2531
refl 127
law 14864
subst 9697 127 5 14863 14865
= 25 18
= 1613 8202
imp 14868 89
all 14869
imp 14870 89
+ 8207 288
= 17 14872
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
imp 14871 14877
imp 14878 89
imp 14879 89
imp 8200 14880
imp 14881 89
imp 14882 89
imp 400 14883
imp 14884 89
imp 14885 89
imp 383 14886
imp 14887 89
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
= 2158 14712
imp 14895 89
all 14896
imp 14897 89
+ 14717 721
= 17 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14898 14904
imp 14905 89
imp 14906 89
imp 14710 14907
imp 14908 89
imp 14909 89
imp 400 14910
imp 14911 89
imp 14912 89
imp 383 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
all 14919
imp 14920 89
imp 14740 5129
imp 14921 14922
mp 14851 2531 2531
intro 14924
intro 14925
mp 14853 2531 14926
intro 14927
dne 14928
spec 14850 17 14929
spec 14923 1 14930
mp 14894 14931 2531
mp 11297 14932 2531
subst 1834 17 1 14933 7705
refl 8
law 14935
subst 14867 1 17 14934 14936
subst 14760 5 127 14866 14937
subst 14291 8 142 14759 14938
subst 14758 11077 142 14939 2531
intro 14940
mp 14664 2531 2531
intro 14942
intro 14943
mp 14666 2531 14944
intro 14945
dne 14946
mp 14664 14941 14947
intro 14948
mp 11297 2531 2531
intro 14950
intro 14951
mp 14666 2531 14952
intro 14953
dne 14954
mp 11297 14949 14955
intro 14956
mp 14667 2531 2531
intro 14958
intro 14959
mp 14669 2531 14960
intro 14961
dne 14962
mp 14667 14957 14963
intro 14964
mp 4361 2531 2531
intro 14966
intro 14967
mp 14669 2531 14968
intro 14969
dne 14970
mp 4361 14965 14971
intro 14972
mp 14670 14973 2531
mp 14757 2531 14974
intro 14975
gen 14976
mp 14672 2531 14977
intro 14978
dne 14979
mp 14756 2531 14980
intro 14981
gen 14982
mp 14675 14755 14983
intro 14984
dne 14985
intro 14986
mp 14636 2531 2531
intro 14988
intro 14989
mp 14638 2531 14990
intro 14991
dne 14992
mp 14636 14987 14993
intro 14994
mp 6860 2531 2531
intro 14996
intro 14997
mp 14638 2531 14998
intro 14999
dne 15000
mp 6860 14995 15001
intro 15002
mp 14639 2531 2531
intro 15004
intro 15005
mp 14641 2531 15006
intro 15007
dne 15008
mp 14639 15003 15009
intro 15010
mp 3838 2531 2531
intro 15012
intro 15013
mp 14641 2531 15014
intro 15015
dne 15016
mp 3838 15011 15017
intro 15018
mp 14642 15019 2531
mp 14663 2531 15020
intro 15021
gen 15022
mp 14644 2531 15023
intro 15024
dne 15025
mp 37 2531 15026
intro 15027
gen 15028
mp 14647 14662 15029
intro 15030
dne 15031
intro 15032
intro 15033
gen 15034
gen 15035
mp 14565 14635 15036
intro 15037
intro 15038
gen 15039
mp 14570 14628 15040
mp 1427 14534 15041
intro 15042
imp 14647 89
imp 8323 14665
imp 15045 89
imp 15046 89
imp 2402 15047
imp 15048 89
imp 15049 89
all 15050
imp 15051 89
imp 15052 89
all 15053
imp 15054 89
* 772 17
s 15056
= 7 15057
imp 15058 89
all 15059
imp 15060 89
* 1 15057
+ 15062 5
= 127 15063
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 15061 15068
imp 15069 89
imp 15070 89
all 15071
= 288 515
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 504 15077
imp 15078 89
imp 15079 89
all 15080
imp 15081 89
all 15082
spec 532 5 2531
spec 15083 1 15084
spec 530 127 15085
= 288 8
imp 15087 89
imp 11297 15088
imp 15089 89
imp 15090 89
imp 4361 15091
imp 15092 89
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
all 15097
imp 15098 89
* 1277 127
s 15100
= 7 15101
imp 15102 89
all 15103
imp 15104 89
* 1 15101
+ 15106 5
= 142 15107
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
imp 15105 15112
imp 15113 89
imp 15114 89
all 15115
imp 956 89
all 15117
imp 15118 89
= 721 515
imp 15120 89
all 15121
imp 15122 89
imp 15123 89
imp 504 15124
imp 15125 89
imp 15126 89
all 15127
imp 15128 89
all 15129
spec 532 17 2531
spec 15130 5 15131
spec 15119 770 15132
= 721 8
imp 15134 89
imp 14740 15135
imp 15136 89
imp 15137 89
imp 7738 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
= 288 25
imp 15147 89
imp 11297 15148
imp 15149 89
imp 15150 89
imp 2573 15151
imp 15152 89
imp 15153 89
all 15154
imp 15155 89
spec 15144 5 2531
spec 15154 1 2531
= 288 376
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
imp 374 15163
imp 15164 89
= 288 393
imp 15166 89
all 15167
imp 15168 89
imp 15169 89
imp 391 15170
imp 15171 89
= 899 414
imp 15173 89
all 15174
imp 15175 89
imp 15176 89
imp 412 15177
imp 15178 89
= 899 429
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
imp 427 15184
imp 15185 89
= 899 447
imp 15187 89
all 15188
imp 15189 89
imp 15190 89
imp 445 15191
imp 15192 89
imp 15186 15193
imp 15179 15194
imp 2193 15195
all 15196
all 15197
all 15198
= 288 2407
imp 15200 89
all 15201
imp 15202 89
imp 15203 89
imp 2406 15204
imp 15205 89
imp 15206 89
imp 15199 15207
imp 15208 89
imp 15209 89
imp 15172 15210
imp 15211 89
imp 15212 89
imp 15165 15213
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
spec 2400 127 2531
* 51 127
s 15220
= 246 15221
imp 15222 89
all 15223
imp 15224 89
* 1 15221
+ 15226 0
= 142 15227
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
imp 15225 15232
imp 15233 89
* 384 127
s 15235
= 385 15236
imp 15237 89
all 15238
imp 15239 89
* 1 15236
+ 15241 51
= 142 15242
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
imp 15240 15247
imp 15248 89
* 332 721
s 15250
= 184 15251
imp 15252 89
all 15253
imp 15254 89
* 1 15251
+ 15256 17
= 728 15257
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
imp 15255 15262
imp 15263 89
* 401 721
s 15265
= 7 15266
imp 15267 89
all 15268
imp 15269 89
* 1 15266
+ 15271 5
= 728 15272
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
imp 15270 15277
imp 15278 89
* 439 721
s 15280
= 438 15281
imp 15282 89
all 15283
imp 15284 89
* 1 15281
+ 15286 18
= 728 15287
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
imp 15285 15292
imp 15293 89
imp 15279 15294
imp 15264 15295
imp 1232 15296
all 15297
all 15298
all 15299
* 1237 127
s 15301
= 184 15302
imp 15303 89
all 15304
imp 15305 89
* 1 15302
+ 15307 17
= 142 15308
imp 15309 89
all 15310
imp 15311 89
imp 15312 89
imp 15306 15313
imp 15314 89
imp 15315 89
imp 15300 15316
imp 15317 89
imp 15318 89
imp 15249 15319
imp 15320 89
imp 15321 89
imp 15234 15322
imp 15323 89
spec 15216 17 2531
mp 15234 2531 2531
mp 15249 2531 2531
+ 976 1
= 15328 8041
imp 15329 89
all 15330
imp 15331 89
* 770 728
s 15333
= 874 15334
imp 15335 89
all 15336
imp 15337 89
* 1 15334
+ 15339 127
= 899 15340
imp 15341 89
all 15342
imp 15343 89
imp 15344 89
imp 15338 15345
imp 15346 89
* 976 728
s 15348
= 7 15349
imp 15350 89
all 15351
imp 15352 89
* 1 15349
+ 15354 5
= 899 15355
imp 15356 89
all 15357
imp 15358 89
imp 15359 89
imp 15353 15360
imp 15361 89
s 150
+ 15363 1
* 1198 728
s 15365
= 15364 15366
imp 15367 89
all 15368
imp 15369 89
* 1 15366
+ 15371 150
= 899 15372
imp 15373 89
all 15374
imp 15375 89
imp 15376 89
imp 15370 15377
imp 15378 89
imp 15362 15379
imp 15347 15380
imp 15332 15381
+ 1058 1
= 15383 6116
imp 15384 89
all 15385
imp 15386 89
* 772 899
s 15388
= 184 15389
imp 15390 89
all 15391
imp 15392 89
* 1 15389
+ 15394 17
= 932 15395
imp 15396 89
all 15397
imp 15398 89
imp 15399 89
imp 15393 15400
imp 15401 89
* 1058 899
s 15403
= 7 15404
imp 15405 89
all 15406
imp 15407 89
* 1 15404
+ 15409 5
= 932 15410
imp 15411 89
all 15412
imp 15413 89
imp 15414 89
imp 15408 15415
imp 15416 89
* 1059 899
s 15418
= 438 15419
imp 15420 89
all 15421
imp 15422 89
* 1 15419
+ 15424 18
= 932 15425
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
imp 15423 15430
imp 15431 89
imp 15417 15432
imp 15402 15433
imp 15387 15434
all 15435
* 332 932
s 15437
= 184 15438
imp 15439 89
all 15440
imp 15441 89
* 1 15438
+ 15443 17
= 2189 15444
imp 15445 89
all 15446
imp 15447 89
imp 15448 89
imp 15442 15449
imp 15450 89
* 401 932
s 15452
= 7 15453
imp 15454 89
all 15455
imp 15456 89
* 1 15453
+ 15458 5
= 2189 15459
imp 15460 89
all 15461
imp 15462 89
imp 15463 89
imp 15457 15464
imp 15465 89
* 439 932
s 15467
= 438 15468
imp 15469 89
all 15470
imp 15471 89
* 1 15468
+ 15473 18
= 2189 15474
imp 15475 89
all 15476
imp 15477 89
imp 15478 89
imp 15472 15479
imp 15480 89
imp 15466 15481
imp 15451 15482
imp 8234 15483
all 15484
all 15485
spec 15486 17 2531
spec 15436 5 15487
spec 15382 1 15488
= 4386 1668
imp 15490 89
all 15491
imp 15492 89
= 15328 2189
imp 15494 89
all 15495
imp 15496 89
= 15328 5
imp 15498 89
all 15499
imp 15500 89
imp 4403 15501
imp 15497 15502
= 15383 17
imp 15504 89
all 15505
imp 15506 89
= 15383 5
imp 15508 89
all 15509
imp 15510 89
imp 123 15511
imp 15507 15512
all 15513
s 183
spec 140 15515 2531
spec 15514 899 15516
spec 15503 1046 15517
mp 1232 15518 2531
= 2766 1668
imp 15520 89
all 15521
imp 15522 89
= 4386 1268
imp 15524 89
all 15525
imp 15526 89
= 4399 2690
imp 15528 89
all 15529
imp 15530 89
= 2910 5
imp 15532 89
all 15533
imp 15534 89
imp 15535 4403
imp 15531 15536
+ 1716 1
= 15538 17
imp 15539 89
all 15540
imp 15541 89
= 15538 5
imp 15543 89
all 15544
imp 15545 89
imp 123 15546
imp 15542 15547
all 15548
spec 140 899 2531
spec 15549 1045 15550
spec 15537 1046 15551
spec 117 899 2531
mp 15527 15552 15553
imp 15535 15535
imp 2914 15555
= 3038 17
imp 15557 89
all 15558
imp 15559 89
= 3038 5
imp 15561 89
all 15562
imp 15563 89
imp 123 15564
imp 15560 15565
all 15566
spec 140 1045 2531
spec 15567 1045 15568
spec 15556 1046 15569
spec 107 1045 2531
mp 2770 15570 15571
spec 117 1045 2531
mp 15523 15572 15573
mp 15523 15554 15574
mp 15493 15519 15575
mp 1672 15489 15576
mp 15264 15577 2531
mp 15279 15578 2531
intro 15579
intro 15580
intro 15581
gen 15582
gen 15583
gen 15584
mp 15300 2531 15585
mp 15315 15586 2531
intro 15587
mp 15318 15327 15588
intro 15589
mp 15321 15326 15590
intro 15591
mp 15324 15325 15592
intro 15593
mp 15218 15219 15594
intro 15595
mp 2402 2531 15596
imp 6826 15195
all 15598
all 15599
all 15600
= 184 6832
imp 15602 89
all 15603
imp 15604 89
+ 6837 17
= 288 15606
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
imp 15605 15611
imp 15612 89
imp 15613 89
imp 15601 15614
imp 15615 89
imp 15616 89
imp 15172 15617
imp 15618 89
imp 15619 89
imp 15165 15620
imp 15621 89
imp 15622 89
all 15623
imp 15624 89
spec 8321 127 2531
imp 1272 15296
all 15627
all 15628
all 15629
imp 15630 15115
imp 15631 89
imp 15632 89
imp 15249 15633
imp 15634 89
imp 15635 89
imp 15234 15636
imp 15637 89
spec 15623 17 2531
= 15328 2690
imp 15640 89
all 15641
imp 15642 89
imp 15535 15501
imp 15643 15644
spec 15514 1045 15516
spec 15645 1046 15646
mp 1272 15647 2531
mp 15523 15648 15573
mp 1672 15489 15649
mp 15264 15650 2531
mp 15279 15651 2531
intro 15652
intro 15653
intro 15654
gen 15655
gen 15656
gen 15657
mp 15630 2531 15658
mp 15114 15659 2531
intro 15660
mp 15632 15327 15661
intro 15662
mp 15635 15326 15663
intro 15664
mp 15638 15639 15665
intro 15666
mp 15625 15626 15667
intro 15668
mp 8323 2531 15669
* 1677 127
s 15671
= 438 15672
imp 15673 89
all 15674
imp 15675 89
* 1 15672
+ 15677 18
= 142 15678
imp 15679 89
all 15680
imp 15681 89
imp 15682 89
imp 15676 15683
imp 15684 89
= 1613 15672
imp 15686 89
all 15687
imp 15688 89
+ 15677 288
= 142 15690
imp 15691 89
all 15692
imp 15693 89
imp 15694 89
imp 15689 15695
imp 15696 89
* 8050 142
s 15698
= 2158 15699
imp 15700 89
all 15701
imp 15702 89
* 1 15699
+ 15704 721
= 288 15705
imp 15706 89
all 15707
imp 15708 89
imp 15709 89
imp 15703 15710
imp 15711 89
= 7 15699
imp 15713 89
all 15714
imp 15715 89
+ 15704 5
= 288 15717
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 15716 15722
imp 15723 89
imp 15724 4930
imp 15712 15725
* 8158 288
s 15727
= 184 15728
imp 15729 89
all 15730
imp 15731 89
* 1 15728
+ 15733 17
= 721 15734
imp 15735 89
all 15736
imp 15737 89
imp 15738 89
imp 15732 15739
imp 15740 89
= 7 15728
imp 15742 89
all 15743
imp 15744 89
+ 15733 5
= 721 15746
imp 15747 89
all 15748
imp 15749 89
imp 15750 89
imp 15745 15751
imp 15752 89
imp 15753 119
imp 15741 15754
all 15755
= 7 15251
imp 15757 89
all 15758
imp 15759 89
+ 15256 5
= 728 15761
imp 15762 89
all 15763
imp 15764 89
imp 15765 89
imp 15760 15766
imp 15767 89
imp 15768 119
imp 15264 15769
all 15770
all 15771
= 899 826
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 825 15777
imp 15778 89
imp 15779 119
imp 15179 15780
all 15781
all 15782
all 15783
spec 839 127 2531
spec 15784 17 15785
spec 15772 1058 15786
spec 15756 142 15787
spec 15726 8 15788
mp 15697 15789 2531
+ 1277 1
= 15791 1277
imp 15792 89
all 15793
imp 15794 89
+ 1189 1
= 15796 1189
imp 15797 89
all 15798
imp 15799 89
* 967 142
s 15801
= 874 15802
imp 15803 89
all 15804
imp 15805 89
* 1 15802
+ 15807 127
= 288 15808
imp 15809 89
all 15810
imp 15811 89
imp 15812 89
imp 15806 15813
imp 15814 89
* 1189 142
s 15816
= 7 15817
imp 15818 89
all 15819
imp 15820 89
* 1 15817
+ 15822 5
= 288 15823
imp 15824 89
all 15825
imp 15826 89
imp 15827 89
imp 15821 15828
imp 15829 89
= 15364 15699
imp 15831 89
all 15832
imp 15833 89
+ 15704 150
= 288 15835
imp 15836 89
all 15837
imp 15838 89
imp 15839 89
imp 15834 15840
imp 15841 89
imp 15830 15842
imp 15815 15843
imp 15800 15844
+ 1046 1
= 15846 1046
imp 15847 89
all 15848
imp 15849 89
* 1045 288
s 15851
= 184 15852
imp 15853 89
all 15854
imp 15855 89
* 1 15852
+ 15857 17
= 721 15858
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
imp 15856 15863
imp 15864 89
* 1046 288
s 15866
= 7 15867
imp 15868 89
all 15869
imp 15870 89
* 1 15867
+ 15872 5
= 721 15873
imp 15874 89
all 15875
imp 15876 89
imp 15877 89
imp 15871 15878
imp 15879 89
= 438 15728
imp 15881 89
all 15882
imp 15883 89
+ 15733 18
= 721 15885
imp 15886 89
all 15887
imp 15888 89
imp 15889 89
imp 15884 15890
imp 15891 89
imp 15880 15892
imp 15865 15893
imp 15850 15894
all 15895
imp 1672 15296
all 15897
all 15898
spec 15899 288 2531
spec 15896 5 15900
spec 15845 1 15901
spec 107 1058 2531
mp 15795 15902 15903
mp 15315 15904 2531
mp 15114 15905 2531
mp 15685 15790 15906
mp 14664 15670 15907
intro 15908
mp 15046 15597 15909
intro 15910
mp 15049 15158 15911
intro 15912
mp 15156 15157 15913
intro 15914
mp 15146 2531 15915
intro 15916
gen 15917
mp 15116 15133 15918
intro 15919
dne 15920
mp 15099 2531 15921
intro 15922
gen 15923
mp 15072 15086 15924
intro 15925
dne 15926
intro 15927
mp 1213 2531 2531
intro 15929
intro 15930
mp 1215 2531 15931
intro 15932
dne 15933
mp 1213 15928 15934
intro 15935
mp 1197 2531 2531
intro 15937
intro 15938
mp 1215 2531 15939
intro 15940
dne 15941
mp 1197 15936 15942
intro 15943
mp 1216 2531 2531
intro 15945
intro 15946
mp 1218 2531 15947
intro 15948
dne 15949
mp 1216 15944 15950
intro 15951
mp 400 2531 2531
intro 15953
intro 15954
mp 1218 2531 15955
intro 15956
dne 15957
mp 400 15952 15958
intro 15959
mp 1219 2531 2531
intro 15961
intro 15962
mp 1221 2531 15963
intro 15964
dne 15965
mp 1219 15960 15966
intro 15967
mp 383 2531 2531
intro 15969
intro 15970
mp 1221 2531 15971
intro 15972
dne 15973
mp 383 15968 15974
intro 15975
mp 1222 15976 2531
mp 15055 2531 15977
intro 15978
gen 15979
mp 1224 2531 15980
intro 15981
dne 15982
mp 15044 2531 15983
intro 15984
gen 15985
mp 1227 2531 15986
intro 15987
dne 15988
intro 15989
gen 15990
gen 15991
mp 1323 15043 15992
intro 15993
= 5 51
= 17 51
* 384 17
s 15997
= 771 15998
imp 15999 89
all 16000
imp 16001 89
* 1 15998
+ 16003 142
= 127 16004
imp 16005 89
all 16006
imp 16007 89
imp 16008 89
imp 16002 16009
imp 16010 89
= 7 15998
imp 16012 89
all 16013
imp 16014 89
+ 16003 5
= 127 16016
imp 16017 89
all 16018
imp 16019 89
imp 16020 89
imp 16015 16021
imp 16022 89
imp 16023 5129
imp 16011 16024
= 184 15236
imp 16026 89
all 16027
imp 16028 89
+ 15241 17
= 142 16030
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
imp 16029 16035
imp 16036 89
= 7 15236
imp 16038 89
all 16039
imp 16040 89
+ 15241 5
= 142 16042
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
imp 16041 16047
imp 16048 89
imp 16049 119
imp 16037 16050
all 16051
= 721 414
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
imp 412 16057
imp 16058 89
= 721 826
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 825 16064
imp 16065 89
imp 16066 119
imp 16059 16067
all 16068
all 16069
all 16070
spec 839 5 2531
spec 16071 1 16072
spec 837 51 16073
spec 16052 17 16074
spec 16025 51 16075
mp 1170 16076 2531
mp 400 16077 2531
intro 16078
mp 1170 2531 2531
intro 16080
intro 16081
mp 1172 2531 16082
intro 16083
dne 16084
mp 1170 16079 16085
intro 16086
mp 483 2531 2531
intro 16088
intro 16089
mp 1172 2531 16090
intro 16091
dne 16092
mp 483 16087 16093
intro 16094
mp 1173 2531 2531
intro 16096
intro 16097
mp 1175 2531 16098
intro 16099
dne 16100
mp 1173 16095 16101
intro 16102
mp 1175 2531 15955
intro 16104
dne 16105
mp 400 16103 16106
intro 16107
mp 1176 2531 2531
intro 16109
intro 16110
mp 1178 2531 16111
intro 16112
dne 16113
mp 1176 16108 16114
intro 16115
mp 1178 2531 15971
intro 16117
dne 16118
mp 383 16116 16119
intro 16120
mp 1179 16121 2531
mp 15996 2531 16122
intro 16123
gen 16124
mp 1181 2531 16125
intro 16126
dne 16127
mp 15995 2531 16128
intro 16129
gen 16130
mp 1184 2531 16131
intro 16132
dne 16133
intro 16134
gen 16135
mp 1188 15994 16136
intro 16137
* 51 17
s 16139
= 771 16140
imp 16141 89
all 16142
imp 16143 89
* 1 16140
+ 16145 142
= 127 16146
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
imp 16144 16151
imp 16152 89
= 7 16140
imp 16154 89
all 16155
imp 16156 89
+ 16145 5
= 127 16158
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
imp 16157 16163
imp 16164 89
imp 16165 5129
imp 16153 16166
= 184 15221
imp 16168 89
all 16169
imp 16170 89
+ 15226 17
= 142 16172
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
imp 16171 16177
imp 16178 89
= 7 15221
imp 16180 89
all 16181
imp 16182 89
+ 15226 5
= 142 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16183 16189
imp 16190 89
imp 16191 119
imp 16179 16192
all 16193
spec 837 0 16073
spec 16194 17 16195
spec 16167 0 16196
mp 1141 16197 2531
mp 383 16198 2531
intro 16199
mp 1141 2531 2531
intro 16201
intro 16202
mp 1143 2531 16203
intro 16204
dne 16205
mp 1141 16200 16206
intro 16207
mp 460 2531 2531
intro 16209
intro 16210
mp 1143 2531 16211
intro 16212
dne 16213
mp 460 16208 16214
intro 16215
mp 1144 2531 2531
intro 16217
intro 16218
mp 1146 2531 16219
intro 16220
dne 16221
mp 1144 16216 16222
intro 16223
mp 1146 2531 15955
intro 16225
dne 16226
mp 400 16224 16227
intro 16228
mp 1147 2531 2531
intro 16230
intro 16231
mp 1149 2531 16232
intro 16233
dne 16234
mp 1147 16229 16235
intro 16236
mp 1149 2531 15971
intro 16238
dne 16239
mp 383 16237 16240
intro 16241
mp 1150 16242 2531
mp 1833 2531 16243
intro 16244
gen 16245
mp 1152 2531 16246
intro 16247
dne 16248
mp 1853 2531 16249
intro 16250
gen 16251
mp 1155 2531 16252
intro 16253
dne 16254
intro 16255
gen 16256
mp 1158 16138 16257
intro 16258
imp 1128 1101
all 16260
imp 1156 89
all 16262
imp 16263 89
ind 1128
spec 16262 0 2531
mp 475 16266 2531
intro 16267
mp 16264 16265 16268
spec 1101 1 2531
intro 16270
gen 16271
mp 16261 16269 16272
mp 1129 16259 16273
intro 16274
imp 1228 89
all 16276
imp 16277 89
imp 1101 16278
all 16279
imp 1185 89
all 16281
imp 16282 89
ind 1101
spec 16281 51 2531
mp 498 16285 2531
intro 16286
mp 16283 16284 16287
imp 7839 89
all 16289
imp 16290 89
imp 12874 89
imp 1419 16292
spec 1097 5 2531
spec 16293 1 16294
mp 1006 16295 2531
imp 1707 89
all 16297
imp 16298 89
spec 16297 13 2531
mp 1089 2531 2531
intro 16301
intro 16302
mp 1091 2531 16303
intro 16304
dne 16305
mp 1089 16300 16306
intro 16307
mp 16299 2531 16308
intro 16309
gen 16310
mp 1094 16296 16311
intro 16312
dne 16313
mp 16291 2531 16314
intro 16315
gen 16316
mp 1100 2531 16317
intro 16318
dne 16319
intro 16320
gen 16321
mp 16280 16288 16322
mp 1102 16275 16323
intro 16324
= 12913 1679
imp 16326 89
all 16327
imp 16328 89
+ 1684 11494
= 17 16330
imp 16331 89
all 16332
imp 16333 89
imp 16334 89
imp 16329 16335
imp 16336 89
imp 16337 89
imp 1676 16338
imp 16339 89
imp 16340 89
imp 400 16341
imp 16342 89
imp 16343 89
imp 383 16344
imp 16345 89
imp 16346 89
all 16347
imp 16348 89
imp 16349 89
all 16350
imp 16351 89
imp 16352 89
imp 7894 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
+ 11756 1
= 16359 8052
imp 16360 89
all 16361
imp 16362 89
+ 8057 11633
= 17 16364
imp 16365 89
all 16366
imp 16367 89
imp 16368 89
imp 16363 16369
imp 16370 89
imp 16371 89
imp 8049 16372
imp 16373 89
imp 16374 89
imp 400 16375
imp 16376 89
imp 16377 89
imp 383 16378
imp 16379 89
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
imp 2429 16387
imp 16388 89
imp 16389 89
all 16390
imp 16391 89
+ 127 728
s 16393
+ 16394 1
= 16395 8160
imp 16396 89
all 16397
imp 16398 89
+ 8165 16393
= 17 16400
imp 16401 89
all 16402
imp 16403 89
imp 16404 89
imp 16399 16405
imp 16406 89
imp 16407 89
imp 8157 16408
imp 16409 89
imp 16410 89
imp 400 16411
imp 16412 89
imp 16413 89
imp 383 16414
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
imp 16419 89
all 16420
imp 16421 89
imp 16422 89
imp 4838 16423
imp 16424 89
imp 16425 89
all 16426
imp 16427 89
spec 16426 1 2531
= 142 376
imp 16430 89
all 16431
imp 16432 89
imp 16433 89
imp 374 16434
imp 16435 89
= 142 393
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 391 16441
imp 16442 89
= 728 414
imp 16444 89
all 16445
imp 16446 89
imp 16447 89
imp 412 16448
imp 16449 89
= 728 429
imp 16451 89
all 16452
imp 16453 89
imp 16454 89
imp 427 16455
imp 16456 89
= 728 447
imp 16458 89
all 16459
imp 16460 89
imp 16461 89
imp 445 16462
imp 16463 89
imp 16457 16464
imp 16450 16465
imp 1232 16466
all 16467
all 16468
all 16469
= 184 1239
imp 16471 89
all 16472
imp 16473 89
+ 1244 17
= 142 16475
imp 16476 89
all 16477
imp 16478 89
imp 16479 89
imp 16474 16480
imp 16481 89
imp 16482 89
imp 16470 16483
imp 16484 89
imp 16485 89
imp 16443 16486
imp 16487 89
imp 16488 89
imp 16436 16489
imp 16490 89
imp 16491 89
all 16492
imp 16493 89
spec 2427 17 2531
= 246 16140
imp 16496 89
all 16497
imp 16498 89
+ 16145 0
= 127 16500
imp 16501 89
all 16502
imp 16503 89
imp 16504 89
imp 16499 16505
imp 16506 89
= 385 15998
imp 16508 89
all 16509
imp 16510 89
+ 16003 51
= 127 16512
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 16511 16517
imp 16518 89
= 184 620
imp 16520 89
all 16521
imp 16522 89
* 1 620
+ 16524 17
= 721 16525
imp 16526 89
all 16527
imp 16528 89
imp 16529 89
imp 16523 16530
imp 16531 89
* 401 288
s 16533
= 7 16534
imp 16535 89
all 16536
imp 16537 89
* 1 16534
+ 16539 5
= 721 16540
imp 16541 89
all 16542
imp 16543 89
imp 16544 89
imp 16538 16545
imp 16546 89
* 439 288
s 16548
= 438 16549
imp 16550 89
all 16551
imp 16552 89
* 1 16549
+ 16554 18
= 721 16555
imp 16556 89
all 16557
imp 16558 89
imp 16559 89
imp 16553 16560
imp 16561 89
imp 16547 16562
imp 16532 16563
imp 1010 16564
all 16565
all 16566
all 16567
imp 16568 15071
imp 16569 89
imp 16570 89
imp 16519 16571
imp 16572 89
imp 16573 89
imp 16507 16574
imp 16575 89
spec 16492 5 2531
mp 16507 2531 2531
mp 16519 2531 2531
= 15328 1268
imp 16580 89
all 16581
imp 16582 89
* 770 721
s 16584
= 874 16585
imp 16586 89
all 16587
imp 16588 89
* 1 16585
+ 16590 127
= 728 16591
imp 16592 89
all 16593
imp 16594 89
imp 16595 89
imp 16589 16596
imp 16597 89
* 976 721
s 16599
= 7 16600
imp 16601 89
all 16602
imp 16603 89
* 1 16600
+ 16605 5
= 728 16606
imp 16607 89
all 16608
imp 16609 89
imp 16610 89
imp 16604 16611
imp 16612 89
* 1198 721
s 16614
= 15364 16615
imp 16616 89
all 16617
imp 16618 89
* 1 16615
+ 16620 150
= 728 16621
imp 16622 89
all 16623
imp 16624 89
imp 16625 89
imp 16619 16626
imp 16627 89
imp 16613 16628
imp 16598 16629
imp 16583 16630
= 15383 2690
imp 16632 89
all 16633
imp 16634 89
* 772 728
s 16636
= 184 16637
imp 16638 89
all 16639
imp 16640 89
* 1 16637
+ 16642 17
= 899 16643
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 16641 16648
imp 16649 89
* 1058 728
s 16651
= 7 16652
imp 16653 89
all 16654
imp 16655 89
* 1 16652
+ 16657 5
= 899 16658
imp 16659 89
all 16660
imp 16661 89
imp 16662 89
imp 16656 16663
imp 16664 89
* 1059 728
s 16666
= 438 16667
imp 16668 89
all 16669
imp 16670 89
* 1 16667
+ 16672 18
= 899 16673
imp 16674 89
all 16675
imp 16676 89
imp 16677 89
imp 16671 16678
imp 16679 89
imp 16665 16680
imp 16650 16681
imp 16635 16682
all 16683
s 5900
= 184 16685
imp 16686 89
all 16687
imp 16688 89
* 1 16685
+ 16690 17
= 932 16691
imp 16692 89
all 16693
imp 16694 89
imp 16695 89
imp 16689 16696
imp 16697 89
* 401 899
s 16699
= 7 16700
imp 16701 89
all 16702
imp 16703 89
* 1 16700
+ 16705 5
= 932 16706
imp 16707 89
all 16708
imp 16709 89
imp 16710 89
imp 16704 16711
imp 16712 89
* 439 899
s 16714
= 438 16715
imp 16716 89
all 16717
imp 16718 89
* 1 16715
+ 16720 18
= 932 16721
imp 16722 89
all 16723
imp 16724 89
imp 16725 89
imp 16719 16726
imp 16727 89
imp 16713 16728
imp 16698 16729
imp 8115 16730
all 16731
all 16732
spec 16733 17 2531
spec 16684 5 16734
spec 16631 1 16735
= 4606 1045
imp 16737 89
all 16738
imp 16739 89
= 15328 932
imp 16741 89
all 16742
imp 16743 89
= 4386 5
imp 16745 89
all 16746
imp 16747 89
imp 16748 15501
imp 16744 16749
spec 15514 728 15516
spec 16750 967 16751
mp 1010 16752 2531
spec 117 728 2531
mp 16740 16753 16754
mp 1358 16736 16755
mp 16532 16756 2531
mp 16547 16757 2531
intro 16758
intro 16759
intro 16760
gen 16761
gen 16762
gen 16763
mp 16568 2531 16764
mp 15070 16765 2531
intro 16766
mp 16570 16579 16767
intro 16768
mp 16573 16578 16769
intro 16770
mp 16576 16577 16771
intro 16772
mp 16494 16495 16773
intro 16774
mp 2429 2531 16775
= 184 1668
imp 16777 89
all 16778
imp 16779 89
imp 737 522
imp 16780 16781
all 16782
all 16783
imp 16784 89
imp 16371 16785
imp 16786 89
imp 16787 89
all 16788
imp 16789 89
imp 16790 89
all 16791
= 184 8041
imp 16793 89
all 16794
imp 16795 89
imp 16796 909
all 16797
all 16798
imp 16799 89
imp 8173 16800
imp 16801 89
imp 16802 89
all 16803
imp 16804 89
imp 16805 89
all 16806
imp 16807 89
imp 941 522
imp 892 16809
all 16810
all 16811
imp 16812 89
imp 888 16813
imp 16814 89
imp 16815 89
all 16816
imp 16817 89
imp 16818 89
all 16819
imp 16820 89
all 16821
= 2189 901
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
imp 898 16827
imp 16828 89
imp 16829 522
imp 892 16830
all 16831
all 16832
imp 16833 89
imp 888 16834
imp 16835 89
imp 16836 89
all 16837
imp 16838 89
imp 16839 89
all 16840
imp 16841 89
all 16842
all 16843
spec 924 17 2531
spec 16844 5 16845
spec 16822 976 16846
spec 16808 5986 16847
s 11641
+ 16849 1
= 16850 8160
imp 16851 89
all 16852
imp 16853 89
+ 8165 11641
= 17 16855
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 16854 16860
imp 16861 89
imp 16862 89
imp 8157 16863
imp 16864 89
imp 16865 89
imp 400 16866
imp 16867 89
imp 16868 89
imp 383 16869
imp 16870 89
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
all 16875
imp 16876 89
+ 288 899
s 16878
+ 16879 1
= 16880 8241
imp 16881 89
all 16882
imp 16883 89
+ 8246 16878
= 17 16885
imp 16886 89
all 16887
imp 16888 89
imp 16889 89
imp 16884 16890
imp 16891 89
imp 16892 89
imp 8238 16893
imp 16894 89
imp 16895 89
imp 400 16896
imp 16897 89
imp 16898 89
imp 383 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
= 127 376
imp 16908 89
all 16909
imp 16910 89
imp 16911 89
imp 374 16912
imp 16913 89
= 127 393
imp 16915 89
all 16916
imp 16917 89
imp 16918 89
imp 391 16919
imp 16920 89
= 721 429
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
imp 427 16926
imp 16927 89
= 721 447
imp 16929 89
all 16930
imp 16931 89
imp 16932 89
imp 445 16933
imp 16934 89
imp 16928 16935
imp 16059 16936
imp 8153 16937
all 16938
all 16939
all 16940
= 127 16855
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
imp 16854 16946
imp 16947 89
imp 16948 89
imp 16941 16949
imp 16950 89
imp 16951 89
imp 16921 16952
imp 16953 89
imp 16954 89
imp 16914 16955
imp 16956 89
imp 16957 89
all 16958
imp 16959 89
spec 16905 5 2531
spec 16958 1 2531
* 51 142
s 16963
= 246 16964
imp 16965 89
all 16966
imp 16967 89
* 1 16964
+ 16969 0
= 288 16970
imp 16971 89
all 16972
imp 16973 89
imp 16974 89
imp 16968 16975
imp 16976 89
= 246 1189
imp 16978 89
all 16979
imp 16980 89
= 246 1046
imp 16982 89
all 16983
imp 16984 89
* 51 288
s 16986
= 7 16987
imp 16988 89
all 16989
imp 16990 89
* 1 16987
+ 16992 5
= 721 16993
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 16991 16998
imp 16999 89
imp 17000 16165
imp 16985 17001
spec 16783 0 2531
spec 17002 0 17003
spec 330 1237 2531
mp 16981 17004 17005
mp 16977 17006 2531
mp 383 2531 17007
* 384 142
s 17009
= 385 17010
imp 17011 89
all 17012
imp 17013 89
* 1 17010
+ 17015 51
= 288 17016
imp 17017 89
all 17018
imp 17019 89
imp 17020 89
imp 17014 17021
imp 17022 89
= 385 1189
imp 17024 89
all 17025
imp 17026 89
= 385 1046
imp 17028 89
all 17029
imp 17030 89
* 384 288
s 17032
= 7 17033
imp 17034 89
all 17035
imp 17036 89
* 1 17033
+ 17038 5
= 721 17039
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
imp 17037 17044
imp 17045 89
imp 17046 16023
imp 17031 17047
spec 16783 51 2531
spec 17048 51 17049
= 246 967
imp 17051 89
all 17052
imp 17053 89
= 385 6
imp 17055 89
all 17056
imp 17057 89
imp 250 17058
spec 190 51 2531
spec 17059 1237 17060
spec 330 721 2531
mp 17054 17061 17062
mp 17027 17050 17063
mp 17023 17064 2531
mp 400 2531 17065
= 17 932
imp 17067 89
* 439 728
s 17069
= 438 17070
imp 17071 89
all 17072
imp 17073 89
* 1 17070
+ 17075 18
= 899 17076
imp 17077 89
all 17078
imp 17079 89
imp 17080 89
imp 17074 17081
imp 17082 89
+ 439 1
= 17084 8041
imp 17085 89
all 17086
imp 17087 89
+ 1198 1
= 17089 6116
imp 17090 89
all 17091
imp 17092 89
* 1198 899
s 17094
= 7 17095
imp 17096 89
all 17097
imp 17098 89
* 1 17095
+ 17100 5
= 932 17101
imp 17102 89
all 17103
imp 17104 89
imp 17105 89
imp 17099 17106
imp 17107 89
* 1198 288
s 17109
= 7 17110
imp 17111 89
all 17112
imp 17113 89
* 1 17110
+ 17115 5
= 721 17116
imp 17117 89
all 17118
imp 17119 89
imp 17120 89
imp 17114 17121
imp 17122 89
imp 17108 17123
imp 17093 17124
= 184 7050
imp 17126 89
all 17127
imp 17128 89
* 183 932
s 17130
= 7 17131
imp 17132 89
all 17133
imp 17134 89
* 1 17131
+ 17136 5
= 2189 17137
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
imp 17135 17142
imp 17143 89
imp 17144 737
imp 17129 17145
all 17146
spec 17147 15515 2531
spec 17125 8 17148
= 17089 6
imp 17150 89
all 17151
imp 17152 89
imp 15501 17153
spec 190 15515 2531
spec 17154 1268 17155
mp 6826 17156 2531
mp 17088 17149 17157
* 401 728
s 17159
= 7 17160
imp 17161 89
all 17162
imp 17163 89
* 1 17160
+ 17165 5
= 899 17166
imp 17167 89
all 17168
imp 17169 89
imp 17170 89
imp 17164 17171
imp 17172 89
* 332 728
s 17174
= 184 17175
imp 17176 89
all 17177
imp 17178 89
* 1 17175
+ 17180 17
= 899 17181
imp 17182 89
all 17183
imp 17184 89
imp 17185 89
imp 17179 17186
imp 17187 89
= 15328 2829
imp 17189 89
all 17190
imp 17191 89
* 770 899
s 17193
= 874 17194
imp 17195 89
all 17196
imp 17197 89
* 1 17194
+ 17199 127
= 932 17200
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
imp 17198 17205
imp 17206 89
* 976 899
s 17208
= 7 17209
imp 17210 89
all 17211
imp 17212 89
* 1 17209
+ 17214 5
= 932 17215
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 17213 17220
imp 17221 89
= 15364 17095
imp 17223 89
all 17224
imp 17225 89
+ 17100 150
= 932 17227
imp 17228 89
all 17229
imp 17230 89
imp 17231 89
imp 17226 17232
imp 17233 89
imp 17222 17234
imp 17207 17235
imp 17192 17236
= 15383 2973
imp 17238 89
all 17239
imp 17240 89
* 772 932
s 17242
= 184 17243
imp 17244 89
all 17245
imp 17246 89
* 1 17243
+ 17248 17
= 2189 17249
imp 17250 89
all 17251
imp 17252 89
imp 17253 89
imp 17247 17254
imp 17255 89
* 1058 932
s 17257
= 7 17258
imp 17259 89
all 17260
imp 17261 89
* 1 17258
+ 17263 5
= 2189 17264
imp 17265 89
all 17266
imp 17267 89
imp 17268 89
imp 17262 17269
imp 17270 89
* 1059 932
s 17272
= 438 17273
imp 17274 89
all 17275
imp 17276 89
* 1 17273
+ 17278 18
= 2189 17279
imp 17280 89
all 17281
imp 17282 89
imp 17283 89
imp 17277 17284
imp 17285 89
imp 17271 17286
imp 17256 17287
imp 17241 17288
all 17289
* 332 2189
s 17291
= 184 17292
imp 17293 89
all 17294
imp 17295 89
* 1 17292
+ 17297 17
= 1716 17298
imp 17299 89
all 17300
imp 17301 89
imp 17302 89
imp 17296 17303
imp 17304 89
* 401 2189
s 17306
= 7 17307
imp 17308 89
all 17309
imp 17310 89
* 1 17307
+ 17312 5
= 1716 17313
imp 17314 89
all 17315
imp 17316 89
imp 17317 89
imp 17311 17318
imp 17319 89
* 439 2189
s 17321
= 438 17322
imp 17323 89
all 17324
imp 17325 89
* 1 17322
+ 17327 18
= 1716 17328
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 17326 17333
imp 17334 89
imp 17320 17335
imp 17305 17336
imp 14706 17337
all 17338
all 17339
spec 17340 17 2531
spec 17290 5 17341
spec 17237 1 17342
mp 6826 17343 2531
= 874 8041
imp 17345 89
all 17346
imp 17347 89
all 17147
= 184 7191
imp 17350 89
all 17351
imp 17352 89
* 183 2189
s 17354
= 7 17355
imp 17356 89
all 17357
imp 17358 89
* 1 17355
+ 17360 5
= 1716 17361
imp 17362 89
all 17363
imp 17364 89
imp 17365 89
imp 17359 17366
imp 17367 89
imp 17368 908
imp 17353 17369
all 17370
all 17371
= 771 6116
imp 17373 89
all 17374
imp 17375 89
* 770 288
s 17377
= 7 17378
imp 17379 89
all 17380
imp 17381 89
* 1 17378
+ 17383 5
= 721 17384
imp 17385 89
all 17386
imp 17387 89
imp 17388 89
imp 17382 17389
imp 17390 89
= 7 17194
imp 17392 89
all 17393
imp 17394 89
+ 17199 5
= 932 17396
imp 17397 89
all 17398
imp 17399 89
imp 17400 89
imp 17395 17401
imp 17402 89
imp 17391 17403
imp 17376 17404
imp 17372 17405
s 3169
= 184 17407
imp 17408 89
all 17409
imp 17410 89
* 183 1716
s 17412
= 7 17413
imp 17414 89
all 17415
imp 17416 89
* 1 17413
+ 17418 5
= 2287 17419
imp 17420 89
all 17421
imp 17422 89
imp 17423 89
imp 17417 17424
imp 17425 89
imp 17426 941
imp 17411 17427
all 17428
all 17429
imp 737 17144
imp 17129 17431
imp 17430 17432
all 17433
* 183 2287
s 17435
= 7 17436
imp 17437 89
all 17438
imp 17439 89
* 1 17436
+ 17441 5
= 2681 17442
imp 17443 89
all 17444
imp 17445 89
imp 17446 89
imp 17440 17447
imp 17448 89
imp 17449 17144
imp 720 17450
all 17451
all 17452
imp 908 17368
imp 949 17454
imp 17453 17455
all 17456
all 17457
* 183 2681
s 17459
= 7 17460
imp 17461 89
all 17462
imp 17463 89
* 1 17460
+ 17465 5
= 2820 17466
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
imp 17464 17471
imp 17472 89
= 1716 730
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
imp 727 17478
imp 17479 89
imp 17473 17480
imp 720 17481
all 17482
all 17483
= 932 852
imp 17485 89
all 17486
imp 17487 89
imp 17488 89
imp 850 17489
imp 17490 89
imp 17491 17426
imp 949 17492
imp 17484 17493
all 17494
all 17495
all 17496
* 183 2820
s 17498
= 7 17499
imp 17500 89
all 17501
imp 17502 89
* 1 17499
+ 17504 5
= 2964 17505
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
imp 17503 17510
imp 17511 89
imp 17512 737
imp 720 17513
all 17514
all 17515
imp 956 17449
imp 949 17517
imp 17516 17518
all 17519
all 17520
all 17521
all 17522
= 3064 934
imp 17524 89
all 17525
imp 17526 89
imp 17527 89
imp 931 17528
imp 17529 89
imp 17530 737
imp 720 17531
all 17532
all 17533
= 2820 730
imp 17535 89
all 17536
imp 17537 89
imp 17538 89
imp 727 17539
imp 17540 89
imp 956 17541
imp 949 17542
imp 17534 17543
all 17544
all 17545
all 17546
all 17547
all 17548
spec 965 728 2531
spec 17549 721 17550
spec 17523 142 17551
spec 17497 127 17552
spec 17458 1668 17553
spec 17434 17 17554
spec 17406 5 17555
mp 17349 17556 2531
= 874 401
imp 17558 89
all 17559
imp 17560 89
= 771 976
imp 17562 89
all 17563
imp 17564 89
imp 15501 4417
imp 17565 17566
= 1613 17
imp 17568 89
all 17569
imp 17570 89
imp 123 10484
imp 17571 17572
all 17573
spec 140 183 2531
spec 17574 15515 17575
spec 17567 1668 17576
spec 117 183 2531
mp 17561 17577 17578
mp 8045 17579 2531
mp 17348 17557 17580
mp 421 17581 2531
mp 17188 17344 17582
= 15328 6116
imp 17584 89
all 17585
imp 17586 89
* 976 288
s 17588
= 7 17589
imp 17590 89
all 17591
imp 17592 89
* 1 17589
+ 17594 5
= 721 17595
imp 17596 89
all 17597
imp 17598 89
imp 17599 89
imp 17593 17600
imp 17601 89
imp 17602 17222
imp 17587 17603
imp 17372 17604
spec 17434 183 17554
spec 17605 1 17606
mp 17349 17607 2531
mp 8045 17608 2531
mp 436 17609 2531
mp 17173 17583 17610
mp 17083 17158 17611
intro 17612
= 15328 6
imp 17614 89
all 17615
imp 17616 89
imp 4417 17617
spec 190 183 2531
spec 17618 932 17619
= 128 2189
imp 17621 89
all 17622
imp 17623 89
imp 10084 4417
imp 844 17625
spec 225 17 2531
spec 17626 932 17627
= 874 2690
imp 17629 89
all 17630
imp 17631 89
imp 10272 844
spec 560 17 2531
spec 17633 932 17634
imp 17617 4417
spec 560 183 2531
spec 17636 1268 17637
mp 8045 17638 2531
mp 17632 17635 17639
mp 17624 17628 17640
mp 17068 17641 2531
mp 4398 17620 17642
mp 6826 17613 17643
mp 454 2531 17644
intro 17645
s 11077
+ 17647 1
s 6
s 17649
* 17650 288
s 17651
= 17648 17652
imp 17653 89
all 17654
imp 17655 89
* 1 17652
+ 17657 11077
= 721 17658
imp 17659 89
all 17660
imp 17661 89
imp 17662 89
imp 17656 17663
imp 17664 89
subst 1834 17 932 2531 7705
s 14099
+ 17667 1
s 6116
* 17669 288
s 17670
= 17668 17671
imp 17672 89
all 17673
imp 17674 89
* 1 17671
+ 17676 14099
= 721 17677
imp 17678 89
all 17679
imp 17680 89
imp 17681 89
imp 17675 17682
imp 17683 89
* 2690 142
s 17685
= 184 17686
imp 17687 89
all 17688
imp 17689 89
* 1 17686
+ 17691 17
= 288 17692
imp 17693 89
all 17694
imp 17695 89
imp 17696 89
imp 17690 17697
imp 17698 89
= 2158 17686
imp 17700 89
all 17701
imp 17702 89
+ 17691 721
= 288 17704
imp 17705 89
all 17706
imp 17707 89
imp 17708 89
imp 17703 17709
imp 17710 89
* 2829 288
s 17712
= 2622 17713
imp 17714 89
all 17715
imp 17716 89
* 1 17713
+ 17718 728
= 721 17719
imp 17720 89
all 17721
imp 17722 89
imp 17723 89
imp 17717 17724
imp 17725 89
= 7 17713
imp 17727 89
all 17728
imp 17729 89
+ 17718 5
= 721 17731
imp 17732 89
all 17733
imp 17734 89
imp 17735 89
imp 17730 17736
imp 17737 89
imp 17738 14758
imp 17726 17739
* 2973 721
s 17741
= 184 17742
imp 17743 89
all 17744
imp 17745 89
* 1 17742
+ 17747 17
= 728 17748
imp 17749 89
all 17750
imp 17751 89
imp 17752 89
imp 17746 17753
imp 17754 89
= 7 17742
imp 17756 89
all 17757
imp 17758 89
+ 17747 5
= 728 17760
imp 17761 89
all 17762
imp 17763 89
imp 17764 89
imp 17759 17765
imp 17766 89
imp 17767 119
imp 17755 17768
all 17769
= 7 17175
imp 17771 89
all 17772
imp 17773 89
+ 17180 5
= 899 17775
imp 17776 89
all 17777
imp 17778 89
imp 17779 89
imp 17774 17780
imp 17781 89
imp 17782 119
imp 17188 17783
all 17784
all 17785
= 932 414
imp 17787 89
all 17788
imp 17789 89
imp 17790 89
imp 412 17791
imp 17792 89
= 932 826
imp 17794 89
all 17795
imp 17796 89
imp 17797 89
imp 825 17798
imp 17799 89
imp 17800 119
imp 17793 17801
all 17802
all 17803
all 17804
spec 839 142 2531
spec 17805 127 17806
spec 17786 932 17807
spec 17770 288 17808
spec 17740 5 17809
* 2690 728
s 17811
= 2158 17812
imp 17813 89
all 17814
imp 17815 89
* 1 17812
+ 17817 721
= 899 17818
imp 17819 89
all 17820
imp 17821 89
imp 17822 89
imp 17816 17823
imp 17824 89
= 2910 8041
imp 17826 89
all 17827
imp 17828 89
= 3038 6116
imp 17830 89
all 17831
imp 17832 89
* 2829 899
s 17834
= 7 17835
imp 17836 89
all 17837
imp 17838 89
* 1 17835
+ 17840 5
= 932 17841
imp 17842 89
all 17843
imp 17844 89
imp 17845 89
imp 17839 17846
imp 17847 89
imp 17848 17738
imp 17833 17849
spec 17147 932 2531
spec 17850 288 17851
imp 15564 15564
imp 3042 17853
= 3139 17
imp 17855 89
all 17856
imp 17857 89
= 3139 5
imp 17859 89
all 17860
imp 17861 89
imp 123 17862
imp 17858 17863
all 17864
spec 140 1268 2531
spec 17865 1268 17866
spec 17854 1668 17867
spec 107 1268 2531
mp 2914 17868 17869
spec 117 1268 2531
mp 17829 17870 17871
mp 17829 17852 17872
mp 17825 17873 2531
mp 17711 17810 17874
s 10375
= 874 17876
imp 17877 89
all 17878
imp 17879 89
* 1 17876
+ 17881 127
= 721 17882
imp 17883 89
all 17884
imp 17885 89
imp 17886 89
imp 17880 17887
imp 17888 89
subst 17889 17 932 2531 2531
mp 17699 17875 17890
+ 728 5
s 17892
+ 17893 1
= 17894 17671
imp 17895 89
all 17896
imp 17897 89
+ 17676 17892
= 721 17899
imp 17900 89
all 17901
imp 17902 89
imp 17903 89
imp 17898 17904
imp 17905 89
* 8041 142
s 17907
= 7 17908
imp 17909 89
all 17910
imp 17911 89
* 1 17908
+ 17913 5
= 288 17914
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
imp 17912 17919
imp 17920 89
= 2766 17908
imp 17922 89
all 17923
imp 17924 89
+ 17913 932
= 288 17926
imp 17927 89
all 17928
imp 17929 89
imp 17930 89
imp 17925 17931
imp 17932 89
* 6116 288
s 17934
= 2910 17935
imp 17936 89
all 17937
imp 17938 89
* 1 17935
+ 17940 2189
= 721 17941
imp 17942 89
all 17943
imp 17944 89
imp 17945 89
imp 17939 17946
imp 17947 89
= 7 17935
imp 17949 89
all 17950
imp 17951 89
+ 17940 5
= 721 17953
imp 17954 89
all 17955
imp 17956 89
imp 17957 89
imp 17952 17958
imp 17959 89
= 932 1
imp 17960 17961
imp 17948 17962
* 7050 721
s 17964
= 184 17965
imp 17966 89
all 17967
imp 17968 89
* 1 17965
+ 17970 17
= 728 17971
imp 17972 89
all 17973
imp 17974 89
imp 17975 89
imp 17969 17976
imp 17977 89
= 7 17965
imp 17979 89
all 17980
imp 17981 89
+ 17970 5
= 728 17983
imp 17984 89
all 17985
imp 17986 89
imp 17987 89
imp 17982 17988
imp 17989 89
imp 17990 119
imp 17978 17991
all 17992
spec 17786 1268 17807
spec 17993 899 17994
spec 17963 1 17995
* 8041 728
s 17997
= 2766 17998
imp 17999 89
all 18000
imp 18001 89
* 1 17998
+ 18003 932
= 899 18004
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
imp 18002 18009
imp 18010 89
+ 8041 1
= 18012 8041
imp 18013 89
all 18014
imp 18015 89
+ 6116 1
= 18017 6116
imp 18018 89
all 18019
imp 18020 89
* 6116 899
s 18022
= 7 18023
imp 18024 89
all 18025
imp 18026 89
* 1 18023
+ 18028 5
= 932 18029
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
imp 18027 18034
imp 18035 89
imp 18036 17960
imp 18021 18037
spec 17147 1268 2531
spec 18038 899 18039
spec 107 1668 2531
mp 18016 18040 18041
mp 18011 18042 2531
mp 17933 17996 18043
* 17649 288
s 18045
= 184 18046
imp 18047 89
all 18048
imp 18049 89
* 1 18046
+ 18051 17
= 721 18052
imp 18053 89
all 18054
imp 18055 89
imp 18056 89
imp 18050 18057
imp 18058 89
subst 18059 17 932 2531 2531
mp 17921 18044 18060
subst 17906 899 1 18061 2531
subst 17684 288 5 17891 18062
subst 17665 932 17 17666 18063
mp 454 2531 18064
intro 18065
mp 17068 17646 18066
intro 18067
dne 18068
intro 18069
intro 18070
intro 18071
gen 18072
gen 18073
gen 18074
mp 8049 2531 18075
mp 16371 18076 2531
intro 18077
mp 16374 17066 18078
intro 18079
mp 16377 17008 18080
intro 18081
mp 16380 16962 18082
intro 18083
mp 16960 16961 18084
intro 18085
intro 18086
mp 16784 2531 2531
intro 18088
intro 18089
mp 16786 2531 18090
intro 18091
dne 18092
mp 16784 18087 18093
intro 18094
mp 16371 2531 2531
intro 18096
intro 18097
mp 16786 2531 18098
intro 18099
dne 18100
mp 16371 18095 18101
intro 18102
mp 16787 18103 2531
mp 16907 2531 18104
intro 18105
gen 18106
mp 16789 2531 18107
intro 18108
dne 18109
mp 16877 2531 18110
intro 18111
gen 18112
mp 16792 16848 18113
intro 18114
dne 18115
mp 16386 16776 18116
intro 18117
mp 16389 16429 18118
intro 18119
mp 16428 2531 18120
intro 18121
gen 18122
mp 15072 15086 18123
intro 18124
dne 18125
intro 18126
mp 991 2531 2531
intro 18128
intro 18129
mp 993 2531 18130
intro 18131
dne 18132
mp 991 18127 18133
intro 18134
mp 975 2531 2531
intro 18136
intro 18137
mp 993 2531 18138
intro 18139
dne 18140
mp 975 18135 18141
intro 18142
mp 994 2531 2531
intro 18144
intro 18145
mp 996 2531 18146
intro 18147
dne 18148
mp 994 18143 18149
intro 18150
mp 996 2531 15955
intro 18152
dne 18153
mp 400 18151 18154
intro 18155
mp 997 2531 2531
intro 18157
intro 18158
mp 999 2531 18159
intro 18160
dne 18161
mp 997 18156 18162
intro 18163
mp 999 2531 15971
intro 18165
dne 18166
mp 383 18164 18167
intro 18168
mp 1000 18169 2531
mp 16392 2531 18170
intro 18171
gen 18172
mp 1002 2531 18173
intro 18174
dne 18175
mp 16358 2531 18176
intro 18177
gen 18178
mp 1005 2531 18179
intro 18180
dne 18181
intro 18182
gen 18183
gen 18184
mp 1098 16325 18185
intro 18186
imp 17782 89
all 18188
imp 941 89
all 18190
imp 18191 89
= 2189 515
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
imp 504 18197
imp 18198 89
imp 18199 89
all 18200
imp 18201 89
all 18202
spec 532 721 2531
spec 18203 288 18204
spec 18192 5 18205
= 7 620
imp 18207 89
all 18208
imp 18209 89
+ 16524 5
= 721 18211
imp 18212 89
all 18213
imp 18214 89
imp 18215 89
imp 18210 18216
imp 18217 89
= 184 16585
imp 18219 89
all 18220
imp 18221 89
+ 16590 17
= 728 18223
imp 18224 89
all 18225
imp 18226 89
imp 18227 89
imp 18222 18228
imp 18229 89
= 7 16585
imp 18231 89
all 18232
imp 18233 89
+ 16590 5
= 728 18235
imp 18236 89
all 18237
imp 18238 89
imp 18239 89
imp 18234 18240
imp 18241 89
imp 18242 119
imp 18230 18243
= 7 16637
imp 18245 89
all 18246
imp 18247 89
+ 16642 5
= 899 18249
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
imp 18248 18254
imp 18255 89
imp 18256 119
imp 16650 18257
all 18258
= 7 16685
imp 18260 89
all 18261
imp 18262 89
+ 16690 5
= 932 18264
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
imp 18263 18269
imp 18270 89
imp 18271 119
imp 16698 18272
all 18273
all 18274
= 2189 414
imp 18276 89
all 18277
imp 18278 89
imp 18279 89
imp 412 18280
imp 18281 89
= 2189 826
imp 18283 89
all 18284
imp 18285 89
imp 18286 89
imp 825 18287
imp 18288 89
imp 18289 119
imp 18282 18290
all 18291
all 18292
all 18293
spec 839 288 2531
spec 18294 142 18295
spec 18275 17 18296
spec 18259 1 18297
spec 18244 5 18298
= 874 142
imp 18300 89
all 18301
imp 18302 89
= 771 288
imp 18304 89
all 18305
imp 18306 89
imp 17403 18242
imp 18307 18308
imp 17144 908
imp 892 18310
all 18311
spec 18312 17 2531
spec 18309 1 18313
mp 18303 18314 2531
mp 17782 18315 2531
mp 18218 18299 18316
mp 16532 18317 2531
subst 17403 1 5 18318 2531
mp 17188 2531 18319
intro 18320
gen 18321
mp 18189 18206 18322
intro 18323
dne 18324
intro 18325
intro 18326
intro 18327
gen 18328
gen 18329
gen 18330
gen 18331
gen 18332
gen 18333
gen 18334
mp 966 18187 18335
intro 18336
imp 604 275
imp 250 18338
all 18339
+ 288 17
+ 18341 1
= 18342 5
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
imp 18340 18347
imp 18348 89
imp 18349 89
imp 250 18350
imp 18351 89
imp 18352 89
all 18353
+ 11624 1
= 18355 5
imp 18356 89
all 18357
imp 18358 89
imp 18359 89
imp 568 18360
imp 18361 89
imp 18362 89
imp 250 18363
imp 18364 89
imp 18365 89
all 18366
imp 18367 89
spec 578 128 2531
spec 18368 5 18369
imp 9575 16809
all 18371
all 18372
imp 18373 89
imp 1335 18374
imp 18375 89
imp 18376 89
all 18377
imp 18378 89
imp 18379 89
all 18380
imp 18381 89
imp 908 859
imp 892 18383
all 18384
all 18385
imp 18386 89
all 18387
= 8 288
imp 18389 89
all 18390
imp 18391 89
imp 18392 275
imp 250 18393
all 18394
imp 941 859
imp 9575 18396
all 18397
all 18398
imp 18399 89
all 18400
imp 18401 89
imp 10297 18402
imp 18395 18403
imp 250 18404
= 5914 5
imp 18406 89
all 18407
imp 18408 89
imp 17144 859
imp 720 18410
all 18411
all 18412
imp 18413 89
all 18414
imp 18415 89
imp 18409 18416
imp 568 18417
imp 250 18418
all 18419
= 4606 5
imp 18421 89
all 18422
imp 18423 89
imp 17480 859
imp 720 18425
all 18426
all 18427
imp 18428 89
all 18429
imp 18430 89
imp 18424 18431
imp 568 18432
imp 250 18433
all 18434
all 18435
spec 872 142 2531
spec 18436 127 18437
spec 18420 17 18438
spec 18405 1 18439
mp 250 18440 2531
mp 18340 18441 2531
= 5170 18341
imp 18443 89
all 18444
imp 18445 89
= 10293 11624
imp 18447 89
all 18448
imp 18449 89
imp 18359 10297
imp 18450 18451
= 5914 17
imp 18453 89
all 18454
imp 18455 89
imp 123 18409
imp 18456 18457
all 18458
spec 140 142 2531
spec 18459 6611 18460
spec 18452 1 18461
= 6611 6611
spec 18444 5 2531
refl 6611
law 18465
mp 18463 18464 18466
intro 18467
mp 18446 18462 18468
mp 18346 18469 2531
mp 14234 18442 18470
= 184 899
imp 18472 89
all 18473
imp 18474 89
imp 17144 522
imp 18475 18476
all 18477
all 18478
imp 18479 89
imp 1625 18480
imp 18481 89
imp 18482 89
all 18483
imp 18484 89
imp 18485 89
all 18486
imp 18487 89
* 772 127
s 18489
= 771 18490
imp 18491 89
all 18492
imp 18493 89
* 1 18490
+ 18495 142
= 5 18496
imp 18497 89
all 18498
imp 18499 89
imp 18500 89
imp 18494 18501
imp 18502 89
= 7 617
imp 18504 89
all 18505
imp 18506 89
* 1 617
+ 18508 5
= 142 18509
imp 18510 89
all 18511
imp 18512 89
imp 18513 89
imp 18507 18514
imp 18515 89
= 127 18509
imp 18517 89
all 18518
imp 18519 89
imp 18520 89
imp 18507 18521
imp 18522 89
imp 18516 18523
imp 9575 18524
all 18525
all 18526
imp 18527 89
imp 18503 18528
imp 18529 89
imp 18530 89
all 18531
imp 18392 300
imp 250 18533
all 18534
imp 10301 296
imp 250 18536
all 18537
* 1237 142
s 18539
= 184 18540
imp 18541 89
all 18542
imp 18543 89
* 1 18540
+ 18545 17
= 5 18546
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
imp 18544 18551
imp 18552 89
= 288 730
imp 18554 89
all 18555
imp 18556 89
imp 18557 89
imp 727 18558
imp 18559 89
imp 18560 744
imp 18475 18561
all 18562
all 18563
imp 18564 89
imp 18553 18565
imp 18566 89
imp 18567 89
all 18568
imp 18569 89
imp 565 18570
imp 18538 18571
imp 706 18572
imp 565 292
imp 250 18574
all 18575
= 5 16525
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
imp 16523 18581
imp 18582 89
= 721 901
imp 18584 89
all 18585
imp 18586 89
imp 18587 89
imp 898 18588
imp 18589 89
= 127 901
imp 18591 89
all 18592
imp 18593 89
imp 18594 89
imp 898 18595
imp 18596 89
imp 18590 18597
imp 720 18598
all 18599
all 18600
imp 18601 89
imp 18583 18602
imp 18603 89
imp 18604 89
all 18605
imp 18606 89
imp 604 18607
imp 18576 18608
imp 600 18609
all 18610
spec 760 1 2531
spec 759 5 18612
spec 18611 127 18613
spec 18573 17 18614
mp 537 18615 2531
mp 18535 18616 2531
= 18355 17
imp 18618 89
all 18619
imp 18620 89
= 128 11624
imp 18622 89
all 18623
imp 18624 89
= 143 11629
imp 18626 89
all 18627
imp 18628 89
+ 11629 1
= 18630 5
imp 18631 89
all 18632
imp 18633 89
imp 18634 844
imp 18629 18635
imp 123 14234
imp 14170 18637
all 18638
spec 140 17 2531
spec 18639 18341 18640
spec 18636 5 18641
+ 17 288
= 18643 18341
spec 18623 288 2531
spec 5987 288 5988
mp 18644 18645 18646
intro 18647
mp 18625 18642 18648
mp 18621 18649 2531
mp 132 18617 18650
imp 17368 522
imp 4394 18652
all 18653
all 18654
imp 18655 89
imp 2585 18656
imp 18657 89
imp 18658 89
all 18659
imp 18660 89
imp 18661 89
all 18662
imp 18663 89
spec 18662 1 2531
imp 941 18523
imp 9575 18666
all 18667
all 18668
imp 18669 89
imp 18503 18670
imp 18671 89
spec 18483 17 2531
mp 18503 2531 2531
= 288 15761
imp 18675 89
all 18676
imp 18677 89
imp 18678 89
imp 15760 18679
imp 18680 89
= 142 15761
imp 18682 89
all 18683
imp 18684 89
imp 18685 89
imp 15760 18686
imp 18687 89
imp 18681 18688
imp 10093 18689
= 288 901
imp 18691 89
all 18692
imp 18693 89
imp 18694 89
imp 898 18695
imp 18696 89
imp 18590 18697
imp 4394 18698
all 18699
spec 18700 5 2531
spec 18690 1 18701
mp 9575 18702 2531
= 7 15438
imp 18704 89
all 18705
imp 18706 89
+ 15443 5
= 2189 18708
imp 18709 89
all 18710
imp 18711 89
imp 18712 89
imp 18707 18713
imp 18714 89
imp 18715 18681
imp 10093 18716
imp 17368 18590
imp 4394 18718
all 18719
spec 18720 5 2531
spec 18717 1 18721
mp 9575 18722 2531
mp 941 18723 2531
mp 18516 18703 18724
intro 18725
intro 18726
gen 18727
gen 18728
mp 18669 18674 18729
intro 18730
mp 18672 18673 18731
intro 18732
mp 18485 18665 18733
intro 18734
intro 18735
mp 18527 2531 2531
intro 18737
intro 18738
mp 18529 2531 18739
intro 18740
dne 18741
mp 18527 18736 18742
intro 18743
intro 18674
intro 18745
mp 18529 2531 18746
intro 18747
dne 18748
mp 18503 18744 18749
intro 18750
mp 18530 18751 2531
mp 18664 2531 18752
intro 18753
gen 18754
mp 18532 18651 18755
intro 18756
dne 18757
mp 18488 2531 18758
intro 18759
gen 18760
mp 18388 18471 18761
intro 18762
dne 18763
intro 18764
mp 18346 2531 2531
intro 18766
intro 18767
mp 18348 2531 18768
intro 18769
dne 18770
mp 18346 18765 18771
intro 18772
mp 18340 2531 2531
intro 18774
intro 18775
mp 18348 2531 18776
intro 18777
dne 18778
mp 18340 18773 18779
intro 18780
mp 18349 2531 2531
intro 18782
intro 18783
mp 18351 2531 18784
intro 18785
dne 18786
mp 18349 18781 18787
intro 18788
mp 250 2531 2531
intro 18790
intro 18791
mp 18351 2531 18792
intro 18793
dne 18794
mp 250 18789 18795
intro 18796
mp 18352 18797 2531
mp 18382 2531 18798
intro 18799
gen 18800
mp 18354 18370 18801
intro 18802
dne 18803
gen 18804
gen 18805
gen 18806
gen 18807
mp 925 18337 18808
intro 18809
imp 908 18523
imp 1968 18811
all 18812
all 18813
imp 18814 89
all 18815
imp 18816 89
imp 565 18817
all 18818
spec 18818 5 2531
mp 9358 18820 9376
intro 18821
= 184 770
imp 18823 89
all 18824
imp 18825 89
imp 18826 18811
all 18827
all 18828
imp 18829 89
all 18830
imp 18831 89
imp 354 18832
imp 18818 18833
all 18834
= 2 17
imp 18836 89
all 18837
imp 18838 89
= 184 0
imp 18840 89
all 18841
imp 18842 89
imp 18843 860
all 18844
all 18845
imp 18846 89
all 18847
imp 18848 89
imp 18839 18849
ind 18818
= 721 18509
imp 18852 89
all 18853
imp 18854 89
imp 18855 89
imp 18507 18856
imp 18857 89
= 0 515
imp 18859 89
all 18860
imp 18861 89
imp 18862 89
imp 504 18863
imp 18864 89
imp 18858 18865
imp 18843 18866
all 18867
all 18868
spec 18847 0 2531
= 184 17
imp 18871 89
all 18872
imp 18873 89
spec 196 5 2531
= 874 0
imp 18876 89
all 18877
imp 18878 89
imp 112 4407
imp 18879 18880
spec 4420 0 4421
spec 18881 5 18882
mp 18843 18883 2531
spec 112 5 2531
mp 18839 18884 18885
mp 18874 18875 18886
intro 18887
dne 18888
intro 18889
intro 18890
gen 18891
gen 18892
mp 18869 18870 18893
intro 18894
intro 18895
mp 18850 18851 18896
mp 565 2531 2531
= 184 772
imp 18899 89
all 18900
imp 18901 89
imp 941 744
imp 18902 18903
all 18904
all 18905
imp 18906 89
all 18907
imp 18908 89
imp 15768 89
all 18910
imp 908 89
all 18912
imp 18913 89
= 932 515
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
imp 504 18919
imp 18920 89
imp 18921 89
all 18922
imp 18923 89
all 18924
spec 532 288 2531
spec 18925 142 18926
spec 18914 5 18927
= 184 1237
imp 18929 89
all 18930
imp 18931 89
imp 17144 18597
imp 18932 18933
all 18934
all 18935
imp 18936 89
all 18937
imp 18938 89
= 184 17378
imp 18940 89
all 18941
imp 18942 89
+ 17383 17
= 5 18944
imp 18945 89
all 18946
imp 18947 89
imp 18948 89
imp 18943 18949
imp 18950 89
imp 18697 18597
imp 892 18952
all 18953
all 18954
imp 18955 89
imp 18951 18956
imp 18957 89
imp 18958 89
all 18959
imp 18392 2027
imp 250 18961
all 18962
* 772 721
s 18964
= 184 18965
imp 18966 89
all 18967
imp 18968 89
* 1 18965
+ 18970 17
= 5 18971
imp 18972 89
all 18973
imp 18974 89
imp 18975 89
imp 18969 18976
imp 18977 89
= 721 934
imp 18979 89
all 18980
imp 18981 89
imp 18982 89
imp 931 18983
imp 18984 89
= 127 934
imp 18986 89
all 18987
imp 18988 89
imp 18989 89
imp 931 18990
imp 18991 89
imp 18985 18992
imp 9575 18993
all 18994
all 18995
imp 18996 89
imp 18978 18997
imp 18998 89
imp 18999 89
all 19000
imp 19001 89
imp 18392 19002
imp 18963 19003
imp 9526 19004
imp 565 2366
imp 250 19006
all 19007
= 5 17181
imp 19009 89
all 19010
imp 19011 89
imp 19012 89
imp 17179 19013
imp 19014 89
= 728 17137
imp 19016 89
all 19017
imp 19018 89
imp 19019 89
imp 17135 19020
imp 19021 89
= 127 17137
imp 19023 89
all 19024
imp 19025 89
imp 19026 89
imp 17135 19027
imp 19028 89
imp 19022 19029
imp 720 19030
all 19031
all 19032
imp 19033 89
imp 19015 19034
imp 19035 89
imp 19036 89
all 19037
imp 19038 89
imp 10301 19039
imp 19008 19040
imp 3342 19041
all 19042
= 899 730
imp 19044 89
all 19045
imp 19046 89
imp 19047 89
imp 727 19048
imp 19049 89
imp 19050 744
imp 720 19051
all 19052
all 19053
imp 19054 89
imp 716 19055
imp 19056 89
imp 19057 89
all 19058
imp 19059 89
imp 565 19060
imp 709 19061
imp 706 19062
all 19063
all 19064
spec 760 5 2531
spec 19065 127 19066
spec 19043 17 19067
spec 19005 1 19068
mp 600 19069 2531
= 8 728
imp 19071 89
all 19072
imp 19073 89
imp 19074 2027
imp 250 19075
spec 19076 1 2531
mp 250 19077 2531
= 143 721
imp 19079 89
all 19080
imp 19081 89
imp 14234 123
imp 9455 19083
spec 140 1 2531
spec 139 127 19085
spec 19084 288 19086
mp 604 19087 2531
mp 19082 19088 2531
mp 10301 19078 19089
intro 19090
intro 19091
gen 19092
mp 607 19070 19093
= 5914 142
imp 19095 89
all 19096
imp 19097 89
= 25 899
imp 19099 89
all 19100
imp 19101 89
imp 18424 123
imp 19102 19103
spec 139 721 19085
spec 19104 127 19105
= 7 15334
imp 19107 89
all 19108
imp 19109 89
+ 15339 5
= 899 19111
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
imp 19110 19116
imp 19117 89
= 8 899
imp 19119 89
all 19120
imp 19121 89
imp 19118 19122
= 8 932
imp 19124 89
all 19125
imp 19126 89
imp 941 19127
all 19128
= 8 2189
imp 19130 89
all 19131
imp 19132 89
imp 18199 19133
all 19134
all 19135
spec 765 721 2531
spec 19136 288 19137
spec 19129 17 19138
spec 19123 1 19139
mp 15768 19140 2531
mp 19074 19106 19141
mp 19098 19142 2531
mp 604 19094 19143
= 184 967
imp 19145 89
all 19146
imp 19147 89
imp 17368 18992
imp 19148 19149
all 19150
all 19151
imp 19152 89
all 19153
imp 19154 89
spec 19153 1 2531
= 5 288
imp 19157 89
= 874 728
imp 19159 89
all 19160
imp 19161 89
= 721 18264
imp 19163 89
all 19164
imp 19165 89
imp 19166 89
imp 18263 19167
imp 19168 89
= 142 18264
imp 19170 89
all 19171
imp 19172 89
imp 19173 89
imp 18263 19174
imp 19175 89
imp 19169 19176
imp 19162 19177
= 288 17137
imp 19179 89
all 19180
imp 19181 89
imp 19182 89
imp 17135 19183
imp 19184 89
imp 19022 19185
imp 18475 19186
all 19187
spec 19188 5 2531
spec 19178 1 19189
mp 892 19190 2531
= 7 17292
imp 19192 89
all 19193
imp 19194 89
+ 17297 5
= 1716 19196
imp 19197 89
all 19198
imp 19199 89
imp 19200 89
imp 19195 19201
imp 19202 89
imp 19203 19169
imp 19162 19204
imp 17426 19022
imp 18475 19206
all 19207
spec 19208 5 2531
spec 19205 1 19209
mp 892 19210 2531
mp 17144 19211 2531
mp 18697 19191 19212
intro 19213
imp 1926 4407
imp 136 19215
spec 225 5 2531
spec 19216 288 19217
= 874 6
imp 19219 89
all 19220
imp 19221 89
imp 19222 136
spec 560 5 2531
spec 19223 288 19224
mp 18932 19225 2531
mp 9460 19218 19226
mp 19158 19227 2531
mp 892 19214 19228
mp 18597 2531 19229
intro 19230
* 6 899
s 19232
= 184 19233
imp 19234 89
all 19235
imp 19236 89
* 1 19233
+ 19238 17
= 142 19239
imp 19240 89
all 19241
imp 19242 89
imp 19243 89
imp 19237 19244
imp 19245 89
subst 1854 5 288 2531 4802
* 1237 932
s 19248
= 7 19249
imp 19250 89
all 19251
imp 19252 89
* 1 19249
+ 19254 5
= 2189 19255
imp 19256 89
all 19257
imp 19258 89
imp 19259 89
imp 19253 19260
imp 19261 89
* 967 899
s 19263
= 7 19264
imp 19265 89
all 19266
imp 19267 89
* 1 19264
+ 19269 5
= 142 19270
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
imp 19268 19275
imp 19276 89
= 771 19249
imp 19278 89
all 19279
imp 19280 89
+ 19254 142
= 2189 19282
imp 19283 89
all 19284
imp 19285 89
imp 19286 89
imp 19281 19287
imp 19288 89
* 967 2189
s 19290
= 1613 19291
imp 19292 89
all 19293
imp 19294 89
* 1 19291
+ 19296 288
= 1716 19297
imp 19298 89
all 19299
imp 19300 89
imp 19301 89
imp 19295 19302
imp 19303 89
= 7 19291
imp 19305 89
all 19306
imp 19307 89
+ 19296 5
= 1716 19309
imp 19310 89
all 19311
imp 19312 89
imp 19313 89
imp 19308 19314
imp 19315 89
imp 19316 2480
imp 19304 19317
* 1045 1716
s 19319
= 184 19320
imp 19321 89
all 19322
imp 19323 89
* 1 19320
+ 19325 17
= 2287 19326
imp 19327 89
all 19328
imp 19329 89
imp 19330 89
imp 19324 19331
imp 19332 89
= 7 19320
imp 19334 89
all 19335
imp 19336 89
+ 19325 5
= 2287 19338
imp 19339 89
all 19340
imp 19341 89
imp 19342 89
imp 19337 19343
imp 19344 89
imp 19345 119
imp 19333 19346
all 19347
* 332 2287
s 19349
= 184 19350
imp 19351 89
all 19352
imp 19353 89
* 1 19350
+ 19355 17
= 2681 19356
imp 19357 89
all 19358
imp 19359 89
imp 19360 89
imp 19354 19361
imp 19362 89
= 7 19350
imp 19364 89
all 19365
imp 19366 89
+ 19355 5
= 2681 19368
imp 19369 89
all 19370
imp 19371 89
imp 19372 89
imp 19367 19373
imp 19374 89
imp 19375 119
imp 19363 19376
all 19377
all 19378
= 2820 414
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
imp 412 19384
imp 19385 89
= 2820 826
imp 19387 89
all 19388
imp 19389 89
imp 19390 89
imp 825 19391
imp 19392 89
imp 19393 119
imp 19386 19394
all 19395
all 19396
all 19397
spec 839 932 2531
spec 19398 899 19399
spec 19379 288 19400
spec 19348 127 19401
spec 19318 1 19402
mp 19289 19403 2531
mp 19262 19404 2531
subst 19277 127 1 19405 2531
intro 19406
* 6 2189
s 19408
= 184 19409
imp 19410 89
all 19411
imp 19412 89
* 1 19409
+ 19414 17
= 1716 19415
imp 19416 89
all 19417
imp 19418 89
imp 19419 89
imp 19413 19420
imp 19421 89
refl 288
law 19423
subst 9875 288 5 19247 19424
subst 19422 5 288 19425 2531
mp 19262 19407 19426
subst 19246 288 5 19247 19427
mp 18597 2531 19428
intro 19429
mp 19158 19231 19430
intro 19431
dne 19432
intro 19433
intro 19434
gen 19435
gen 19436
mp 18936 19156 19437
intro 19438
intro 19439
mp 18955 2531 2531
intro 19441
intro 19442
mp 18957 2531 19443
intro 19444
dne 19445
mp 18955 19440 19446
intro 19447
mp 18951 2531 2531
intro 19449
intro 19450
mp 18957 2531 19451
intro 19452
dne 19453
mp 18951 19448 19454
intro 19455
mp 18958 19456 2531
mp 19155 2531 19457
intro 19458
gen 19459
mp 18960 19144 19460
intro 19461
dne 19462
mp 18939 2531 19463
intro 19464
gen 19465
mp 18911 18928 19466
intro 19467
dne 19468
mp 18909 2531 19469
intro 19470
gen 19471
mp 18816 18898 19472
intro 19473
dne 19474
intro 19475
= 25 183
imp 19477 89
all 19478
imp 19479 89
imp 201 123
imp 19480 19481
spec 139 208 19085
spec 19482 17 19483
spec 117 1 2531
mp 117 19484 19485
mp 354 19486 2531
mp 565 19476 19487
intro 19488
intro 19489
gen 19490
mp 18835 18897 19491
mp 18819 18822 19492
intro 19493
intro 19494
intro 19495
gen 19496
gen 19497
gen 19498
gen 19499
mp 873 18810 19500
intro 19501
+ 683 5
= 19503 288
imp 19504 89
all 19505
imp 19506 89
imp 19507 89
imp 825 19508
imp 19509 89
+ 683 17
= 19511 288
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
imp 412 19516
imp 19517 89
= 874 17378
imp 19519 89
all 19520
imp 19521 89
* 17378 1
+ 19523 127
= 19524 721
imp 19525 89
all 19526
imp 19527 89
imp 19528 89
imp 19522 19529
imp 19530 89
+ 19523 5
= 19532 721
imp 19533 89
all 19534
imp 19535 89
imp 19536 89
imp 17382 19537
imp 19538 89
imp 19539 1925
imp 19531 19540
* 18965 1
+ 19542 17
= 19543 728
imp 19544 89
all 19545
imp 19546 89
imp 19547 89
imp 18969 19548
imp 19549 89
= 7 18965
imp 19551 89
all 19552
imp 19553 89
+ 19542 5
= 19555 728
imp 19556 89
all 19557
imp 19558 89
imp 19559 89
imp 19554 19560
imp 19561 89
imp 19562 119
imp 19550 19563
all 19564
= 796 899
imp 19566 89
all 19567
imp 19568 89
imp 19569 89
imp 795 19570
imp 19571 89
= 338 899
imp 19573 89
all 19574
imp 19575 89
imp 19576 89
imp 336 19577
imp 19578 89
imp 19579 119
imp 19572 19580
all 19581
all 19582
spec 815 142 2531
spec 19583 499 19584
spec 19565 5 19585
spec 19541 1 19586
imp 17391 19539
* 723 1
+ 19589 5
= 19590 728
imp 19591 89
all 19592
imp 19593 89
imp 19594 89
imp 727 19595
imp 19596 89
imp 737 19597
all 19598
= 899 515
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
imp 504 19604
imp 19605 89
= 506 899
imp 19607 89
all 19608
imp 19609 89
imp 19610 89
imp 504 19611
imp 19612 89
imp 19606 19613
all 19614
all 19615
spec 820 142 2531
spec 19616 127 19617
spec 19599 17 19618
spec 19588 5 19619
mp 421 19620 2531
mp 19518 19587 19621
spec 19588 1 19619
mp 833 19623 2531
mp 19510 19622 19624
intro 19625
intro 19626
gen 19627
gen 19628
gen 19629
gen 19630
gen 19631
mp 840 19502 19632
intro 19633
mp 504 2531 2531
intro 19635
intro 19636
mp 521 2531 19637
intro 19638
dne 19639
mp 504 2531 19640
mp 519 2531 2531
intro 19642
intro 19643
mp 521 2531 19644
intro 19645
dne 19646
spec 19513 1 2531
* 408 5
+ 19649 17
= 19650 1
subst 4875 142 515 2531 4999
= 19650 42
= 683 413
spec 66 500 2531
spec 19654 1 19655
refl 506
law 19657
subst 19653 505 514 19656 19658
subst 19651 515 142 19652 19659
mp 507 19648 19660
intro 19661
mp 19515 2531 19662
intro 19663
gen 19664
mp 518 19647 19665
intro 19666
dne 19667
mp 510 19641 19668
intro 19669
intro 19670
gen 19671
gen 19672
gen 19673
gen 19674
mp 821 19634 19675
intro 19676
imp 782 89
all 19678
+ 777 17
= 778 19680
= 10416 5986
imp 19682 14756
spec 10422 17 10423
spec 19683 777 19684
+ 15056 142
= 19686 1
* 772 1
+ 19688 127
+ 15056 127
= 19689 19690
imp 565 1925
imp 136 19692
spec 229 5 2531
spec 19693 1 19694
= 874 772
imp 19696 89
all 19697
imp 19698 89
= 771 1237
imp 19700 89
all 19701
imp 19702 89
+ 1015 127
= 19704 721
+ 19688 142
= 19706 721
imp 19707 219
imp 19705 19708
imp 19703 19709
= 1613 967
imp 19711 89
all 19712
imp 19713 89
+ 1238 142
= 19715 728
* 1237 1
+ 19717 288
= 19718 728
imp 19719 219
imp 19716 19720
imp 19714 19721
all 19722
= 2158 1045
imp 19724 89
all 19725
imp 19726 89
+ 2198 288
= 19728 899
* 967 1
+ 19730 17
= 19731 899
imp 19732 219
imp 19729 19733
imp 19727 19734
all 19735
all 19736
= 771 1268
imp 19738 89
all 19739
imp 19740 89
+ 2159 127
= 19742 932
* 1045 1
+ 19744 17
= 19745 932
imp 19746 219
imp 19743 19747
imp 19741 19748
all 19749
all 19750
all 19751
all 10351
spec 790 288 2531
spec 19753 142 19754
spec 19752 17 19755
spec 19737 127 19756
spec 19723 1 19757
spec 19710 5 19758
mp 19699 19759 2531
mp 782 19760 2531
mp 779 19761 2531
mp 123 19695 19762
= 1613 1237
imp 19764 89
all 19765
imp 19766 89
= 19686 721
= 19689 721
imp 19769 565
imp 19768 19770
imp 19767 19771
+ 1238 288
= 19773 728
+ 19717 142
= 19775 728
imp 19776 219
imp 19774 19777
imp 3249 19778
all 19779
= 2622 1045
imp 19781 89
all 19782
imp 19783 89
+ 2198 721
= 19785 899
imp 19786 19733
imp 19784 19787
all 19788
all 19789
spec 19752 127 19755
spec 19790 17 19791
spec 19780 5 19792
spec 19772 1 19793
mp 776 19794 2531
mp 779 19795 2531
mp 782 19796 2531
mp 219 19763 19797
subst 1854 5 1 19798 4802
subst 7851 1 5 19799 7855
refl 19680
law 19801
subst 19691 5 1 19800 19802
= 1 19704
refl 781
law 19805
subst 19804 781 288 2531 19806
subst 14758 781 19680 19803 19807
subst 19687 288 19680 19808 2531
mp 19681 19685 19809
mp 14663 2531 19810
intro 19811
gen 19812
mp 19679 2531 19813
intro 19814
dne 19815
mp 37 2531 19816
intro 19817
gen 19818
mp 799 2531 19819
intro 19820
dne 19821
intro 19822
mp 807 2531 2531
intro 19824
intro 19825
mp 809 2531 19826
intro 19827
dne 19828
mp 807 19823 19829
intro 19830
mp 336 2531 2531
intro 19832
intro 19833
mp 809 2531 19834
intro 19835
dne 19836
mp 336 19831 19837
intro 19838
mp 810 19839 2531
intro 19840
mp 800 2531 2531
intro 19842
intro 19843
mp 802 2531 19844
intro 19845
dne 19846
mp 800 19841 19847
intro 19848
mp 795 2531 2531
intro 19850
intro 19851
mp 802 2531 19852
intro 19853
dne 19854
mp 795 19849 19855
intro 19856
mp 803 19857 2531
intro 19858
intro 19859
gen 19860
gen 19861
gen 19862
gen 19863
mp 816 19677 19864
intro 19865
s 19686
+ 19867 1
= 19868 19686
imp 19869 89
all 19870
imp 19871 89
spec 196 778 2531
+ 19704 1
= 19874 19686
imp 19875 89
all 19876
imp 19877 89
= 19868 19704
imp 19879 89
all 19880
imp 19881 89
+ 15301 288
s 19883
+ 19884 1
* 1237 17
+ 19886 142
= 19885 19887
imp 19888 89
all 19889
imp 19890 89
+ 19887 1
= 19892 5
imp 19893 89
all 19894
imp 19895 89
= 19885 5
imp 19897 89
all 19898
imp 19899 89
imp 19896 19900
imp 19891 19901
+ 15801 721
s 19903
+ 19904 1
= 19905 17
imp 19906 89
all 19907
imp 19908 89
= 19905 5
imp 19910 89
all 19911
imp 19912 89
imp 123 19913
imp 19909 19914
all 19915
s 778
spec 140 19917 2531
spec 19916 781 19918
spec 19902 778 19919
+ 15056 772
+ 19921 1
= 19922 19704
imp 19923 89
all 19924
imp 19925 89
= 19868 19921
imp 19927 89
all 19928
imp 19929 89
+ 15301 1237
= 19885 19931
imp 19932 89
all 19933
imp 19934 89
+ 19931 1
= 19936 5
imp 19937 89
all 19938
imp 19939 89
imp 19940 19900
imp 19935 19941
+ 777 770
spec 19916 19943 19918
spec 19942 781 19944
+ 15056 770
+ 19946 1
= 19947 19921
imp 19948 89
all 19949
imp 19950 89
= 19868 19946
imp 19952 89
all 19953
imp 19954 89
+ 15301 772
= 19885 19956
imp 19957 89
all 19958
imp 19959 89
+ 19956 1
= 19961 5
imp 19962 89
all 19963
imp 19964 89
imp 19965 19900
imp 19960 19966
+ 777 332
spec 19916 19968 19918
spec 19967 19943 19969
= 19917 19968
= 19867 1
imp 19972 19900
spec 125 19917 2531
spec 19973 19968 19974
= 1 19946
addS 777 127
law 19977
refl 19968
law 19979
subst 19976 19968 19917 19978 19980
mp 19971 19975 19981
mp 19955 19970 19982
+ 15056 1
= 19984 15056
imp 19985 89
all 19986
imp 19987 89
+ 15301 1
= 19989 15301
imp 19990 89
all 19991
imp 19992 89
+ 15301 5
= 19961 19994
imp 19995 89
all 19996
imp 19997 89
imp 10484 19998
imp 19993 19999
+ 15801 1
= 20001 15801
imp 20002 89
all 20003
imp 20004 89
+ 15801 17
+ 20006 1
+ 15801 5
= 20007 20008
imp 20009 89
all 20010
imp 20011 89
imp 123 20012
imp 20005 20013
all 20014
+ 15851 1
= 20016 127
imp 20017 89
all 20018
imp 20019 89
+ 15851 17
+ 20021 1
= 20022 150
imp 20023 89
all 20024
imp 20025 89
imp 123 20026
imp 20020 20027
all 20028
all 20029
spec 159 777 2531
spec 20030 777 20031
spec 20015 332 20032
spec 20000 770 20033
spec 107 777 2531
mp 19988 20034 20035
mp 776 20036 2531
mp 19951 19983 20037
mp 19930 19945 20038
+ 1015 1
= 20040 19704
imp 20041 89
all 20042
imp 20043 89
= 19922 1015
imp 20045 89
all 20046
imp 20047 89
= 19936 19886
imp 20049 89
all 20050
imp 20051 89
+ 19886 1
= 20053 5
imp 20054 89
all 20055
imp 20056 89
imp 20057 19940
imp 20052 20058
+ 15801 967
+ 20060 1
= 20061 17
imp 20062 89
all 20063
imp 20064 89
= 20061 5
imp 20066 89
all 20067
imp 20068 89
imp 123 20069
imp 20065 20070
all 20071
spec 140 19943 2531
spec 20072 780 20073
spec 20059 781 20074
* 772 183
+ 20076 1
= 20077 1015
imp 20078 89
all 20079
imp 20080 89
= 19922 20076
imp 20082 89
all 20083
imp 20084 89
* 1237 332
= 19936 20086
imp 20087 89
all 20088
imp 20089 89
+ 20086 1
= 20091 5
imp 20092 89
all 20093
imp 20094 89
imp 20095 19940
imp 20090 20096
* 770 6
spec 20072 20098 20073
spec 20097 780 20099
= 19943 20098
= 19921 1
imp 20102 19940
spec 125 19943 2531
spec 20103 20098 20104
= 1 20076
mulS 770 5
law 20107
refl 20098
law 20109
subst 20106 20098 19943 20108 20110
mp 20101 20105 20111
mp 20085 20100 20112
= 1613 772
imp 20114 89
all 20115
imp 20116 89
= 2158 1237
imp 20118 89
all 20119
imp 20120 89
= 20091 1238
imp 20122 89
all 20123
imp 20124 89
imp 4407 20125
imp 20121 20126
* 967 17
+ 20128 1
= 20129 2198
imp 20130 89
all 20131
imp 20132 89
imp 123 20133
imp 2626 20134
all 20135
= 2627 127
imp 20137 89
all 20138
imp 20139 89
* 1045 17
+ 20141 1
= 20142 163
imp 20143 89
all 20144
imp 20145 89
imp 123 20146
imp 20140 20147
all 20148
all 20149
spec 172 770 2531
spec 20150 770 20151
spec 20136 6 20152
spec 20127 1 20153
spec 107 770 2531
mp 20117 20154 20155
mp 201 20156 2531
mp 20081 20113 20157
mp 20048 20075 20158
= 781 781
spec 20042 17 2531
mp 20160 20161 19806
intro 20162
mp 20044 20159 20163
mp 19926 20039 20164
mp 19882 19920 20165
= 781 778
= 19704 1
imp 20168 19896
spec 125 781 2531
spec 20169 778 20170
= 1 19686
refl 778
law 20173
subst 20172 778 288 2531 20174
subst 20168 288 778 20175 2531
mp 20167 20171 20176
mp 19878 20166 20177
mp 19872 19873 20178
intro 20179
imp 219 89
spec 768 1 2531
spec 767 5 20182
mp 20181 20183 2531
mp 201 20180 20184
intro 20185
dne 20186
intro 20187
intro 20188
intro 20189
gen 20190
gen 20191
gen 20192
gen 20193
gen 20194
gen 20195
mp 791 19866 20196
intro 20197
imp 7851 89
spec 225 1 2531
spec 224 5 20200
mp 219 20201 14383
imp 1925 136
spec 125 5 2531
spec 20203 1 20204
subst 7851 1 5 2531 7855
mp 119 20205 20206
mp 123 2531 20207
intro 20208
mp 20199 20202 20209
intro 20210
gen 20211
gen 20212
mp 769 20198 20213
intro 20214
+ 5 514
= 20216 142
spec 9453 514 2531
* 5 408
+ 17 20219
= 20220 1
spec 9908 514 9909
subst 20221 515 142 19652 20222
mp 20217 20218 20223
intro 20224
mp 9455 2531 20225
intro 20226
gen 20227
mp 518 19647 20228
intro 20229
dne 20230
intro 20231
gen 20232
gen 20233
gen 20234
gen 20235
mp 766 20215 20236
intro 20237
* 17876 1
* 17378 17
s 20240
= 20239 20241
imp 20242 89
all 20243
imp 20244 89
imp 1877 20245
all 20246
imp 20247 89
all 20248
imp 219 292
imp 250 20250
all 20251
* 6 721
s 20253
* 20254 1
* 15251 17
s 20256
= 20255 20257
imp 20258 89
all 20259
imp 20260 89
imp 354 20261
all 20262
imp 20263 89
all 20264
imp 20265 89
imp 20252 20266
imp 600 20267
spec 668 17 2531
spec 20268 5 20269
mp 706 20270 2531
mp 709 20271 2531
+ 17383 127
= 5 20273
imp 20274 89
all 20275
imp 20276 89
imp 20277 89
imp 19522 20278
imp 20279 89
imp 908 18597
imp 892 20281
all 20282
all 20283
imp 20284 89
imp 20280 20285
imp 20286 89
imp 20287 89
all 20288
imp 20289 89
s 19649
* 407 288
+ 20292 17
* 20291 20293
+ 288 20294
= 20295 414
imp 20296 89
all 20297
imp 20298 89
imp 20299 89
imp 412 20300
imp 20301 89
* 18965 127
s 20303
* 18964 728
+ 20305 142
* 20304 20306
+ 728 20307
= 20308 730
imp 20309 89
all 20310
imp 20311 89
imp 20312 89
imp 727 20313
imp 20314 89
imp 737 20315
imp 720 20316
all 20317
all 20318
imp 20319 89
imp 20302 20320
imp 20321 89
s 505
* 499 142
+ 20324 5
* 20323 20325
+ 142 20326
spec 20288 20327 2531
= 25 407
imp 20329 89
all 20330
imp 20331 89
imp 136 19222
spec 190 5 2531
spec 20333 499 20334
= 143 407
imp 20336 89
all 20337
imp 20338 89
imp 14234 136
imp 10288 20340
= 143 17
imp 20342 89
all 20343
imp 20344 89
imp 123 844
imp 20345 20346
all 20347
spec 140 5 2531
spec 20348 127 20349
spec 20341 499 20350
mp 9370 20351 2531
+ 16963 1
= 20353 407
imp 20354 89
all 20355
imp 20356 89
= 143 16963
imp 20358 89
all 20359
imp 20360 89
= 5170 16986
imp 20362 89
all 20363
imp 20364 89
+ 16986 1
= 20366 5
imp 20367 89
all 20368
imp 20369 89
imp 20370 14234
imp 20365 20371
= 10293 17
imp 20373 89
all 20374
imp 20375 89
imp 123 10297
imp 20376 20377
all 20378
spec 140 127 2531
spec 20379 15220 20380
spec 20372 499 20381
= 127 15220
spec 14255 15220 14256
= 1 16963
spec 56 127 2531
refl 15220
law 20387
subst 20385 15220 127 20386 20388
mp 20383 20384 20389
mp 20361 20382 20390
= 143 142
imp 20392 89
all 20393
imp 20394 89
= 20366 777
imp 20396 89
all 20397
imp 20398 89
imp 14234 20399
imp 10244 20400
= 246 772
imp 20402 89
all 20403
imp 20404 89
+ 16139 1
= 20406 1015
imp 20407 89
all 20408
imp 20409 89
imp 123 20410
imp 20405 20411
all 20412
= 20406 163
imp 20414 89
all 20415
imp 20416 89
imp 123 20417
imp 706 20418
all 20419
all 20420
spec 172 51 2531
spec 20421 183 20422
spec 20413 127 20423
spec 20401 127 20424
spec 330 17 2531
mp 10240 20425 20426
spec 107 127 2531
mp 20395 20427 20428
mp 20357 20391 20429
mp 20339 20352 20430
mp 20332 20335 20431
mp 412 2531 20432
* 1 20325
+ 20434 142
* 20435 500
+ 20436 5
= 20327 20437
spec 20297 20435 2531
s 683
* 20440 20293
+ 288 20441
* 1 20293
+ 20443 288
* 20444 408
+ 20445 17
= 20442 20446
s 19523
* 17377 721
+ 20449 5
* 20448 20450
+ 721 20451
* 1 20450
+ 20453 721
* 20454 17378
+ 20455 5
= 20452 20456
all 20457
s 19542
* 18964 17
+ 20460 5
* 20459 20461
+ 17 20462
* 1 20461
+ 20464 17
* 20465 18965
+ 20466 5
= 20463 20467
all 20468
all 20469
spec 681 499 2531
spec 20470 142 20471
spec 20458 5 20472
spec 20447 1 20473
mp 20438 20439 20474
intro 20475
mp 20299 20433 20476
intro 20477
mp 20302 2531 20478
= 19589 20307
imp 20480 89
all 20481
imp 20482 89
* 17175 1
= 20484 5
imp 20485 89
all 20486
imp 20487 89
+ 899 5
= 20489 17181
imp 20490 89
all 20491
imp 20492 89
imp 20493 89
imp 17179 20494
imp 20495 89
imp 20488 20496
imp 17188 20497
+ 20449 127
* 20241 20499
= 184 17194
imp 20501 89
all 20502
imp 20503 89
+ 17199 17
= 932 20505
imp 20506 89
all 20507
imp 20508 89
imp 20509 89
imp 20504 20510
imp 20511 89
* 17194 1
= 20513 5
imp 20514 89
all 20515
imp 20516 89
+ 932 5
= 20518 20505
imp 20519 89
all 20520
imp 20521 89
imp 20522 89
imp 20504 20523
imp 20524 89
imp 20517 20525
imp 20512 20526
all 20527
* 15438 1
= 20529 5
imp 20530 89
all 20531
imp 20532 89
+ 2189 5
= 20534 15444
imp 20535 89
all 20536
imp 20537 89
imp 20538 89
imp 15442 20539
imp 20540 89
imp 20533 20541
imp 15451 20542
all 20543
all 20544
= 1716 414
imp 20546 89
all 20547
imp 20548 89
imp 20549 89
imp 412 20550
imp 20551 89
+ 1716 5
= 20553 414
imp 20554 89
all 20555
imp 20556 89
imp 20557 89
imp 412 20558
imp 20559 89
imp 687 20560
imp 20552 20561
all 20562
all 20563
all 20564
spec 701 721 2531
spec 20565 288 20566
spec 20545 5 20567
spec 20528 1 20568
spec 20498 20500 20569
mp 737 20570 2531
= 19589 20304
imp 20572 89
all 20573
imp 20574 89
* 1237 728
s 20576
* 20577 142
s 20578
= 20484 20579
imp 20580 89
all 20581
imp 20582 89
* 20579 5
= 20484 20584
imp 20585 89
all 20586
imp 20587 89
imp 20583 20588
= 20513 17
imp 20590 89
all 20591
imp 20592 89
= 20513 69
imp 20594 89
all 20595
imp 20596 89
imp 20593 20597
all 20598
spec 557 17876 2531
spec 20599 20241 20600
spec 20589 20499 20601
* 6 728
s 20603
* 20604 1
= 20605 20579
imp 20606 89
all 20607
imp 20608 89
imp 9836 20609
spec 20610 5 2531
mp 720 20611 2531
mp 20575 20602 20612
mp 20483 20571 20613
intro 20614
intro 20615
gen 20616
gen 20617
mp 20319 20479 20618
intro 20619
mp 20322 20328 20620
intro 20621
mp 20290 2531 20622
intro 20623
gen 20624
mp 20249 20272 20625
intro 20626
dne 20627
intro 20628
intro 20629
intro 20630
gen 20631
gen 20632
gen 20633
gen 20634
mp 761 20238 20635
intro 20636
mp 412 2531 2531
intro 20638
intro 20639
mp 420 2531 20640
intro 20641
dne 20642
mp 412 2531 20643
mp 418 2531 2531
intro 20645
intro 20646
mp 420 2531 20647
intro 20648
dne 20649
+ 721 17
= 20651 20273
imp 20652 89
all 20653
imp 20654 89
= 19523 17
imp 20656 89
all 20657
+ 18970 142
= 11239 20659
imp 20660 89
all 20661
imp 20662 89
* 8 17378
+ 20664 127
= 20651 20665
spec 20661 8 2531
* 18 18965
+ 20668 142
= 5986 20669
* 5 17378
+ 20671 127
= 1 728
refl 721
law 20674
subst 20673 721 20672 2531 20675
* 17 18965
+ 20677 142
+ 20678 1
= 20679 20669
* 18965 5
= 1 20681
refl 19523
law 20683
subst 20682 19523 17 2531 20684
subst 1834 17 19523 20685 7705
+ 20678 20681
= 20687 1
* 1 8895
* 5 8895
+ 11862 127
+ 20690 20691
+ 5 20692
+ 6315 20693
+ 20689 20694
+ 1 20695
= 1 20669
= 20669 1
+ 20690 11862
+ 5 20699
+ 6315 20700
+ 20689 20701
+ 1 20702
+ 20703 127
* 5 8961
* 17 8961
+ 20706 13306
+ 17 20707
+ 5228 20708
+ 20705 20709
+ 5 20710
+ 20711 142
= 20712 1
+ 20702 127
+ 1 20714
+ 20710 142
+ 5 20716
= 20717 8
= 20716 1
+ 20701 127
+ 20689 20720
+ 20709 142
+ 20705 20722
+ 20705 1
= 20723 20724
= 20722 1
+ 20700 127
+ 6315 20727
+ 20708 142
+ 5228 20729
= 20730 7408
= 20729 1
+ 20699 127
+ 5 20733
+ 20707 142
+ 17 20735
= 20736 25
+ 20707 1
+ 13306 1
+ 20706 20739
= 20738 20740
* 721 728
* 127 20742
+ 20743 5
+ 20744 1
+ 20743 8
= 20745 20746
all 20747
spec 23 20690 2531
spec 20748 11862 20749
spec 20741 127 20750
refl 20734
law 20752
subst 20737 20733 20692 20751 20753
+ 20708 1
+ 17 20738
= 20755 20756
= 174 12110
all 20758
spec 23 5 2531
spec 20759 20699 20760
spec 20757 127 20761
subst 20732 20734 20693 20754 20762
refl 20728
law 20764
subst 20731 20727 20693 20763 20765
+ 20709 1
+ 5228 20755
= 20767 20768
spec 11906 20700 11907
spec 20769 127 20770
subst 20726 20728 20694 20766 20771
refl 20721
law 20773
subst 20725 20720 20694 20772 20774
+ 20710 1
+ 20705 20767
= 20776 20777
* 17 20742
+ 20779 5
+ 20780 1
+ 20779 8
= 20781 20782
all 20783
spec 23 20689 2531
spec 20784 20701 20785
spec 20778 127 20786
subst 20719 20721 20695 20775 20787
refl 20715
law 20789
subst 20718 20714 20695 20788 20790
+ 20711 1
+ 5 20776
= 20792 20793
spec 23 1 2531
spec 22 20702 20795
spec 20794 127 20796
subst 20713 20715 20696 20791 20797
= 20669 10416
= 20668 1
+ 8895 288
+ 51 20801
* 13 20802
+ 8961 721
+ 51 20804
* 14099 20805
= 20806 1
+ 20689 6315
+ 1 20808
+ 20809 20700
+ 20705 5228
+ 5 20811
+ 20812 20708
= 20813 1
+ 20808 20700
+ 1 20815
+ 20811 20708
+ 5 20817
= 20818 8
+ 20811 1
+ 20705 7408
= 20820 20821
spec 20784 6315 20785
spec 20822 20700 20823
refl 20816
law 20825
subst 20819 20815 20702 20824 20826
+ 20812 1
+ 5 20820
= 20828 20829
spec 22 20808 20795
spec 20830 20700 20831
subst 20814 20816 20703 20827 20832
* 1 20802
* 5 20802
+ 20834 20835
* 5 20805
* 17 20805
+ 20837 20838
= 20839 1
+ 20809 20835
+ 20812 20838
= 20842 20828
= 20838 1
* 5 51
* 5 20801
+ 20845 20846
* 17 20804
+ 7937 20848
= 20849 1
+ 5 20846
+ 17 20848
= 20852 25
+ 8961 1
* 17 20854
+ 20706 70
= 20855 20856
* 127 8
+ 163 546
= 20858 20859
all 20860
spec 74 5 2531
spec 20861 8895 20862
spec 20857 288 20863
refl 20851
law 20865
subst 20853 20846 20699 20864 20866
+ 1 20848
= 20849 20868
spec 53 5 2531
refl 20847
law 20871
subst 20869 20845 5 20870 20872
subst 20850 20851 20700 20867 20873
* 17 246
+ 7937 70
= 20875 20876
spec 20861 51 20862
spec 20877 20801 20878
subst 20844 20847 20700 20874 20879
refl 20841
law 20881
subst 20843 20835 20700 20880 20882
+ 1 20838
= 20839 20884
= 20837 1
* 1 20801
+ 52 20887
* 5 20804
+ 20845 20889
= 20890 1
+ 1 20887
+ 5 20889
= 20893 8
* 5 20854
+ 20705 59
= 20895 20896
spec 74 1 2531
spec 73 8895 20898
spec 20897 288 20899
refl 20892
law 20901
subst 20894 20887 20808 20900 20902
+ 1 20889
= 20890 20904
spec 53 1 2531
refl 20888
law 20907
subst 20905 52 1 20906 20908
subst 20891 20892 20809 20903 20909
* 5 246
+ 20845 59
= 20911 20912
spec 73 51 20898
spec 20913 20801 20914
subst 20886 20888 20809 20910 20915
refl 20836
law 20917
subst 20885 20834 20809 20916 20918
subst 20840 20841 20810 20883 20919
* 14099 1
+ 59 70
= 20921 20922
spec 80 1 2531
spec 79 5 20924
spec 20923 20802 20925
subst 20807 20836 20810 20920 20926
subst 20807 20810 20703 20833 20927
* 13 17378
* 14099 18965
= 20930 20921
= 18965 1
+ 20801 51
+ 20804 51
= 20934 1
+ 8895 11165
+ 8961 246
+ 51 20854
= 20937 20938
+ 20742 8
+ 20742 1
+ 5 20941
= 20940 20942
all 20943
spec 34 8895 2531
spec 20944 51 20945
spec 20939 288 20946
+ 8895 11016
+ 8961 11663
= 20949 20854
spec 13779 51 13780
refl 20948
law 20952
subst 20950 11016 11165 20951 20953
+ 20804 1
+ 8961 10293
= 20955 20956
+ 20742 5
+ 20958 1
= 20959 20940
all 20960
spec 23 8895 2531
spec 20961 288 20962
spec 20957 51 20963
subst 20935 20948 20936 20954 20964
subst 20935 20936 20802 20947 20965
s 20801
= 1 20934
+ 20801 0
s 20969
+ 20804 0
s 20971
= 20972 208
add0 20801
law 20974
refl 20970
law 20976
subst 20973 20969 20801 20975 20977
addS 20801 0
law 20979
subst 20935 20970 20967 20978 20980
refl 20933
law 20982
subst 20968 20933 20967 20981 20983
= 18965 208
= 18964 1
* 11007 288
* 11165 721
= 20988 1
+ 288 8895
spec 13779 8895 13780
+ 16986 8895
* 51 721
+ 20993 8961
+ 1 8961
= 20994 20995
spec 56 288 2531
refl 20992
law 20998
subst 20996 16986 288 20997 20999
* 11165 1
+ 55 1487
= 21001 21002
spec 5976 142 5977
spec 21003 288 21004
subst 20989 20992 20990 21000 21005
subst 20989 20990 20801 20991 21006
= 18964 7415
refl 17377
law 21009
subst 21008 770 11007 11032 21010
subst 20986 20987 20801 21007 21011
refl 17378
law 21013
subst 20985 17377 20801 21012 21014
subst 20932 20967 20933 20984 21015
subst 20932 20933 20802 20966 21016
refl 20929
law 21018
subst 20931 17378 20802 21017 21019
= 20668 18970
refl 20664
law 21022
subst 21021 8 13 14121 21023
subst 20800 20929 20803 21020 21024
subst 20800 20803 20703 20928 21025
refl 20665
law 21027
subst 20799 20664 20703 21026 21028
subst 20698 20704 20696 20798 21029
subst 20697 20665 20696 21030 21028
+ 20693 20809
+ 13306 142
+ 20706 21033
+ 17 21034
+ 21035 20812
= 21036 1
+ 6315 20692
+ 20689 21038
+ 1 21039
+ 5 21040
+ 5228 21034
+ 20705 21042
+ 5 21043
+ 17 21044
= 21045 1
+ 5 21039
+ 1 21047
+ 17 21043
+ 5 21049
= 21050 8
= 21049 1
+ 5 21038
+ 20689 21053
+ 17 21042
+ 20705 21055
= 21056 20724
+ 17 7408
+ 5228 25
= 21058 21059
all 12112
spec 34 5 2531
spec 21061 6315 21062
spec 21060 20692 21063
refl 21054
law 21065
subst 21057 21053 20694 21064 21066
+ 17 20724
+ 20705 25
= 21068 21069
spec 21061 20689 21062
spec 21070 21038 21071
subst 21052 21054 20695 21067 21072
refl 21048
law 21074
subst 21051 21047 20695 21073 21075
spec 21061 1 21062
spec 32 21039 21077
subst 21046 21048 20696 21076 21078
+ 20692 20809
+ 5 21080
+ 21034 20812
+ 17 21082
= 21083 25
= 21082 1
+ 6315 20691
+ 20689 21086
+ 1 21087
+ 20690 21088
+ 5228 21033
+ 20705 21090
+ 5 21091
+ 20706 21092
= 21093 1
+ 20690 21087
+ 1 21095
+ 20706 21091
+ 5 21097
= 21098 8
= 21097 1
+ 20690 21086
+ 20689 21101
+ 20706 21090
+ 20705 21103
= 21104 20724
+ 20706 7408
+ 20706 1
+ 5228 21107
= 21106 21108
+ 20743 1
+ 5 21110
= 20746 21111
all 21112
spec 34 20690 2531
spec 21113 6315 21114
spec 21109 20691 21115
refl 21102
law 21117
subst 21105 21101 21038 21116 21118
+ 20706 20724
+ 20705 21107
= 21120 21121
spec 21113 20689 21114
spec 21122 21086 21123
subst 21100 21102 21039 21119 21124
refl 21096
law 21126
subst 21099 21095 21039 21125 21127
+ 20706 8
+ 5 21107
= 21129 21130
spec 21113 1 21114
spec 21131 21087 21132
subst 21094 21096 21040 21128 21133
+ 20691 20809
+ 20690 21135
+ 21033 20812
+ 20706 21137
= 21138 21107
= 21137 1
+ 6315 127
+ 20689 21141
+ 1 21142
+ 11862 21143
+ 5228 142
+ 20705 21145
+ 5 21146
+ 13306 21147
= 21148 1
+ 11862 21142
+ 1 21150
+ 13306 21146
+ 5 21152
= 21153 8
= 21152 1
+ 11862 21141
+ 20689 21156
+ 13306 21145
+ 20705 21158
= 21159 20724
+ 13306 7408
+ 5228 20739
= 21161 21162
+ 13369 8
+ 13369 1
+ 5 21165
= 21164 21166
all 21167
spec 34 11862 2531
spec 21168 6315 21169
spec 21163 127 21170
refl 21157
law 21172
subst 21160 21156 21086 21171 21173
+ 13306 20724
+ 20705 20739
= 21175 21176
spec 21168 20689 21169
spec 21177 21141 21178
subst 21155 21157 21087 21174 21179
refl 21151
law 21181
subst 21154 21150 21087 21180 21182
+ 13306 8
+ 5 20739
= 21184 21185
spec 21168 1 21169
spec 21186 21142 21187
subst 21149 21151 21088 21183 21188
+ 127 20809
+ 11862 21190
+ 142 20812
+ 13306 21192
= 21193 20739
= 21192 1
+ 127 20808
+ 1 21196
+ 142 20811
+ 5 21198
= 21199 8
= 21198 1
+ 127 6315
+ 20689 21202
+ 142 5228
+ 20705 21204
= 21205 20724
spec 11094 6315 11095
refl 21203
law 21208
subst 21206 21202 21141 21207 21209
+ 142 20724
+ 20705 143
= 21211 21212
spec 11659 20689 11660
spec 21213 6315 21214
subst 21201 21203 21142 21210 21215
refl 21197
law 21217
subst 21200 21196 21142 21216 21218
spec 11659 1 11660
spec 6592 20808 21220
subst 21195 21197 21143 21219 21221
refl 21191
law 21223
subst 21194 21190 21143 21222 21224
+ 21033 1
+ 13306 143
= 21226 21227
+ 13369 5
+ 21229 1
= 21230 21164
all 21231
spec 23 11862 2531
spec 21232 127 21233
spec 21228 20809 21234
subst 21140 21191 21144 21225 21235
subst 21140 21144 21088 21189 21236
refl 21136
law 21238
subst 21139 21135 21088 21237 21239
+ 21034 1
+ 20706 21226
= 21241 21242
spec 20748 20691 20749
spec 21243 20809 21244
subst 21085 21136 21089 21240 21245
subst 21085 21089 21040 21134 21246
refl 21081
law 21248
subst 21084 21080 21040 21247 21249
+ 21035 1
+ 17 21241
= 21251 21252
spec 20759 20692 20760
spec 21253 20809 21254
subst 21037 21081 21041 21250 21255
subst 21037 21041 20696 21079 21256
+ 20693 19523
+ 21035 20681
= 21259 21251
= 20681 1
* 20802 1
* 20805 5
= 21263 1
* 20801 1
+ 55 21265
* 20804 5
+ 369 21267
= 21268 1
+ 1 21265
+ 5 21267
= 21271 8
= 21267 1
+ 9163 1487
* 8961 5
+ 21275 6190
= 21276 1
+ 20689 1487
+ 20705 6190
= 21279 20724
refl 21278
law 21281
subst 21280 1487 6315 7418 21282
= 21276 14399
= 21275 1
* 142 6315
* 288 5228
= 21287 1
* 9136 288
* 11862 1
* 5 1487
= 21290 21291
spec 85 142 9233
spec 21292 288 21293
* 1520 288
* 1485 721
= 21296 7415
refl 21295
law 21298
subst 21297 1520 9136 11961 21299
= 1 21296
spec 9328 1 9329
spec 9148 288 21302
subst 21301 21295 21286 21303 21299
subst 21288 21295 21289 21300 21304
subst 21288 21289 20689 21294 21305
* 288 6190
= 21307 1487
refl 9164
law 21309
subst 21308 1487 6315 7418 21310
* 8961 1
* 288 2632
= 21312 21313
spec 9328 288 9329
spec 21314 1 21315
subst 21285 9164 21286 21311 21316
subst 21285 21286 20689 21306 21317
refl 21274
law 21319
subst 21284 9163 20689 21318 21320
subst 21277 21278 20808 21283 21321
* 20804 1
+ 21312 2632
= 21323 21324
* 20958 1
* 20742 1
+ 21327 59
= 21326 21328
all 21329
spec 80 8895 2531
spec 21330 288 21331
spec 21325 1 21332
subst 21273 21274 20808 21322 21333
refl 21270
law 21335
subst 21272 21265 20808 21334 21336
+ 1 21267
= 21268 21338
spec 56 1 2531
refl 21266
law 21341
subst 21339 55 1 21340 21342
subst 21269 21270 20809 21337 21343
* 20805 1
+ 55 21323
= 21345 21346
spec 5976 20801 5977
spec 21347 1 21348
subst 21264 21266 20809 21344 21349
= 20681 64
subst 21351 17378 20802 21017 20684
subst 21261 21262 20809 21350 21352
refl 21258
law 21354
subst 21260 19523 20809 21353 21355
+ 1 20681
= 20687 21357
= 20678 1
= 20678 10416
= 20677 1
= 20677 70
refl 20671
law 21363
subst 21362 17378 20802 21017 21364
subst 21361 20835 20700 20880 21365
refl 20672
law 21367
subst 21360 20671 20700 21366 21368
subst 21359 20727 20693 20763 21369
+ 20672 19523
refl 21371
law 21372
subst 21358 20672 20693 21370 21373
subst 20688 21258 21032 21356 21374
subst 20688 21032 20696 21257 21375
subst 20688 20696 20665 21031 21376
subst 20680 19523 17 20686 21377
subst 20670 20672 721 20676 21378
mp 20666 20667 21379
intro 21380
mp 20663 2531 21381
intro 21382
gen 21383
mp 20658 2531 21384
intro 21385
dne 21386
mp 20655 2531 21387
intro 21388
gen 21389
mp 417 20650 21390
intro 21391
dne 21392
mp 692 20644 21393
intro 21394
intro 21395
intro 21396
gen 21397
gen 21398
gen 21399
gen 21400
gen 21401
mp 702 20637 21402
intro 21403
* 875 1910
+ 127 21405
= 21406 1
* 1 8851
* 127 127
* 17 21409
* 1 21410
+ 17 2047
+ 5 21412
+ 21411 21413
+ 9216 21414
+ 21408 21415
+ 64 21416
* 5 1910
+ 21418 127
* 21419 770
+ 21420 17
= 1 21421
= 21421 1
+ 21411 21412
+ 9216 21424
+ 21408 21425
+ 64 21426
+ 21427 5
* 5 2042
* 142 142
* 127 21430
* 5 21431
+ 127 8855
+ 21432 21433
+ 9115 21434
+ 21429 21435
+ 9056 21436
+ 21437 17
= 21438 1
+ 21426 5
+ 64 21440
+ 21436 17
+ 9056 21442
+ 9056 1
= 21443 21444
= 21442 1
+ 21425 5
+ 21408 21447
+ 21435 17
+ 21429 21449
+ 21429 1
= 21450 21451
= 21449 1
+ 21424 5
+ 9216 21454
+ 21434 17
+ 9115 21456
+ 9115 1
= 21457 21458
= 21456 1
+ 21412 5
+ 21411 21461
+ 21433 17
+ 21432 21463
+ 21432 1
= 21464 21465
= 21463 1
+ 5 2047
+ 17 21468
+ 127 25
+ 17 128
= 21470 21471
spec 6593 5 6594
spec 21472 2047 21473
+ 2047 5
+ 17 21475
+ 8855 17
+ 127 21477
= 21478 128
+ 8855 1
+ 1 8855
= 21480 21481
spec 15 2047 2531
spec 21482 5 21483
refl 21476
law 21485
subst 21479 21475 21468 21484 21486
+ 21433 1
+ 127 21480
= 21488 21489
spec 6614 2047 6615
spec 21490 5 21491
subst 21467 21476 21469 21487 21492
subst 21467 21469 21413 21474 21493
refl 21462
law 21495
subst 21466 21461 21413 21494 21496
+ 21434 1
+ 21432 21488
= 21498 21499
* 288 288
* 142 21501
* 17 21502
+ 21503 5
+ 21504 1
+ 21503 8
= 21505 21506
all 21507
spec 23 21411 2531
spec 21508 21412 21509
spec 21500 5 21510
subst 21460 21462 21414 21497 21511
refl 21455
law 21513
subst 21459 21454 21414 21512 21514
+ 21435 1
+ 9115 21498
= 21516 21517
* 17 8895
+ 21519 5
+ 21520 1
+ 21519 8
= 21521 21522
all 21523
spec 23 9216 2531
spec 21524 21424 21525
spec 21518 5 21526
subst 21453 21455 21415 21515 21527
refl 21448
law 21529
subst 21452 21447 21415 21528 21530
+ 21436 1
+ 21429 21516
= 21532 21533
* 17 8809
+ 21535 5
+ 21536 1
+ 21535 8
= 21537 21538
all 21539
spec 23 21408 2531
spec 21540 21425 21541
spec 21534 5 21542
subst 21446 21448 21416 21531 21543
refl 21441
law 21545
subst 21445 21440 21416 21544 21546
+ 21437 1
+ 9056 21532
= 21548 21549
+ 21475 1
+ 2047 8
= 21551 21552
all 21553
spec 23 64 2531
spec 21554 21426 21555
spec 21550 5 21556
subst 21439 21441 21417 21547 21557
= 21421 42
= 21420 1
+ 9216 17
+ 64 21561
* 21562 5952
+ 9115 127
+ 9056 21564
* 21565 11007
= 21566 1
+ 64 21408
+ 21568 21425
+ 9056 21429
+ 21570 1
+ 9056 21451
= 21571 21572
spec 21554 21408 21555
spec 21573 21425 21574
* 64 5952
* 21561 5952
+ 21576 21577
* 9056 11007
* 21564 11007
+ 21579 21580
= 21581 1
+ 21568 21577
+ 21570 21580
= 21584 21571
= 21580 1
+ 9216 21411
+ 21587 21412
+ 9115 21432
+ 21589 1
+ 9115 21465
= 21590 21591
spec 21524 21411 21525
spec 21592 21412 21593
* 9216 5952
* 17 5952
+ 21595 21596
* 9115 11007
* 127 11007
+ 21598 21599
= 21600 1
+ 21587 21596
+ 21589 21599
= 21603 21590
= 21599 1
+ 7937 2047
+ 7664 8855
= 21607 21481
refl 21606
law 21609
subst 21608 7937 17 8285 21610
* 127 246
+ 7664 546
= 21612 21613
* 142 8
+ 1518 1520
= 21615 21616
all 21617
spec 74 17 2531
spec 21618 51 21619
spec 21614 127 21620
subst 21605 21606 21412 21611 21621
refl 21602
law 21623
subst 21604 21596 21412 21622 21624
+ 1 21599
= 21600 21626
= 21598 1
* 9216 51
* 9216 127
+ 21629 21630
* 9115 51
* 9115 142
+ 21632 21633
= 21634 1
+ 9216 21630
+ 9115 21633
= 21637 21458
= 21633 1
* 2047 127
* 1 21640
* 8855 142
* 5 21642
= 21643 59
spec 9285 127 9286
refl 21641
law 21646
subst 21644 21640 21410 21645 21647
* 9115 1
* 5 9283
= 21649 21650
spec 85 2047 9233
spec 21651 127 21652
subst 21639 21641 21411 21648 21653
refl 21636
law 21655
subst 21638 21630 21411 21654 21656
+ 1 21633
= 21634 21658
spec 53 9216 2531
refl 21631
law 21661
subst 21659 21629 9216 21660 21662
subst 21635 21636 21587 21657 21663
* 9115 246
+ 21632 21649
= 21665 21666
* 21519 8
* 21519 5
* 21519 1
+ 21669 21670
= 21668 21671
all 21672
spec 74 9216 2531
spec 21673 51 21674
spec 21667 127 21675
subst 21628 21631 21587 21664 21676
refl 21597
law 21678
subst 21627 21595 21587 21677 21679
subst 21601 21602 21588 21625 21680
* 21564 1
+ 21649 546
= 21682 21683
* 21520 1
+ 21670 59
= 21685 21686
all 21687
spec 80 9216 2531
spec 21688 17 21689
spec 21684 5952 21690
subst 21586 21597 21588 21681 21691
subst 21586 21588 21425 21594 21692
refl 21583
law 21694
subst 21585 21577 21425 21693 21695
+ 1 21580
= 21581 21697
= 21579 1
* 64 51
* 64 127
+ 21700 21701
* 9056 51
* 9056 142
+ 21703 21704
= 21705 1
+ 64 21701
+ 9056 21704
= 21708 21444
* 9056 1
* 5 70
= 21710 21711
spec 85 5 9233
spec 21712 127 21713
refl 21707
law 21715
subst 21709 21701 21408 21714 21716
+ 1 21704
= 21705 21718
spec 53 64 2531
refl 21702
law 21721
subst 21719 21700 64 21720 21722
subst 21706 21707 21568 21717 21723
* 9056 246
+ 21703 21710
= 21725 21726
* 2047 8
* 2047 5
+ 21729 9255
= 21728 21730
all 21731
spec 74 64 2531
spec 21732 51 21733
spec 21727 127 21734
subst 21699 21702 21568 21724 21735
refl 21578
law 21737
subst 21698 21576 21568 21736 21738
subst 21582 21583 21569 21696 21739
* 21565 1
+ 21710 21682
= 21741 21742
* 21475 1
+ 9255 59
= 21744 21745
all 21746
spec 80 64 2531
spec 21747 21561 21748
spec 21743 5952 21749
subst 21567 21578 21569 21740 21750
subst 21567 21569 21427 21575 21751
* 21562 332
* 21565 770
= 21754 21741
refl 21753
law 21756
subst 21755 332 5952 11743 21757
* 1 770
= 21420 21759
= 21419 1
+ 64 9216
+ 21762 17
+ 9056 9115
+ 21764 1
+ 9056 21458
= 21765 21766
spec 21554 9216 21555
spec 21767 17 21768
= 21419 5986
= 21418 1
* 1 21468
* 5 25
+ 9056 59
= 21773 21774
spec 73 5 20898
spec 21775 2047 21776
= 21418 59
= 1910 1
= 1910 42
refl 671
law 21781
subst 21780 589 2047 9225 21782
subst 21779 21475 21468 21484 21783
refl 674
law 21785
subst 21778 671 21468 21784 21786
subst 21771 21772 21762 21777 21787
refl 675
law 21789
subst 21770 674 21762 21788 21790
subst 21761 21763 21562 21769 21791
refl 676
law 21793
subst 21760 675 21562 21792 21794
subst 21560 21753 21563 21758 21795
subst 21560 21563 21427 21752 21796
refl 677
law 21798
subst 21559 676 21427 21797 21799
subst 21423 21428 21417 21558 21800
subst 21422 677 21417 21801 21799
+ 21411 21468
+ 9216 21803
+ 21408 21804
+ 64 21805
+ 17 21806
+ 17 8855
+ 21432 21808
+ 9115 21809
+ 21429 21810
+ 9056 21811
+ 127 21812
= 21813 1
+ 17 21805
+ 64 21815
+ 127 21811
+ 9056 21817
= 21818 21444
= 21817 1
+ 17 21804
+ 21408 21821
+ 127 21810
+ 21429 21823
= 21824 21451
= 21823 1
+ 17 21803
+ 9216 21827
+ 127 21809
+ 9115 21829
= 21830 21458
= 21829 1
+ 21411 21469
+ 127 21808
+ 21432 21834
= 21835 21465
refl 21833
law 21837
subst 21836 21469 21413 21474 21838
+ 127 21465
+ 21432 128
= 21840 21841
spec 6593 21411 6594
spec 21842 21468 21843
subst 21832 21833 21414 21839 21844
refl 21828
law 21846
subst 21831 21827 21414 21845 21847
+ 127 21458
+ 9115 128
= 21849 21850
spec 6593 9216 6594
spec 21851 21803 21852
subst 21826 21828 21415 21848 21853
refl 21822
law 21855
subst 21825 21821 21415 21854 21856
+ 127 21451
+ 21429 128
= 21858 21859
spec 6593 21408 6594
spec 21860 21804 21861
subst 21820 21822 21416 21857 21862
refl 21816
law 21864
subst 21819 21815 21416 21863 21865
+ 127 21444
+ 9056 128
= 21867 21868
spec 6593 64 6594
spec 21869 21805 21870
subst 21814 21816 21417 21866 21871
= 21406 128
= 21405 1
+ 1 8754
+ 51 21875
* 21876 21468
+ 5 8852
+ 51 21878
* 21879 21808
= 21880 1
+ 21408 21587
+ 64 21882
+ 21468 21883
+ 21429 21589
+ 9056 21885
+ 21808 21886
= 21887 1
+ 21411 2047
+ 9216 21889
+ 21408 21890
+ 64 21891
+ 5 21892
+ 21432 8855
+ 9115 21894
+ 21429 21895
+ 9056 21896
+ 17 21897
= 21898 1
+ 5 21891
+ 64 21900
+ 17 21896
+ 9056 21902
= 21903 21444
= 21902 1
+ 5 21890
+ 21408 21906
+ 17 21895
+ 21429 21908
= 21909 21451
= 21908 1
+ 5 21889
+ 9216 21912
+ 17 21894
+ 9115 21914
= 21915 21458
+ 17 21465
+ 21432 25
= 21917 21918
spec 21061 21411 21062
spec 21919 2047 21920
refl 21913
law 21922
subst 21916 21912 21803 21921 21923
+ 17 21458
+ 9115 25
= 21925 21926
spec 21061 9216 21062
spec 21927 21889 21928
subst 21911 21913 21804 21924 21929
refl 21907
law 21931
subst 21910 21906 21804 21930 21932
+ 17 21451
+ 21429 25
= 21934 21935
spec 21061 21408 21062
spec 21936 21890 21937
subst 21905 21907 21805 21933 21938
refl 21901
law 21940
subst 21904 21900 21805 21939 21941
+ 17 21444
+ 9056 25
= 21943 21944
spec 21061 64 21062
spec 21945 21891 21946
subst 21899 21901 21806 21942 21947
+ 2047 21883
+ 5 21949
+ 8855 21886
+ 17 21951
= 21952 25
= 21951 1
+ 2047 21882
+ 64 21955
+ 8855 21885
+ 9056 21957
= 21958 21444
= 21957 1
+ 2047 21587
+ 21408 21961
+ 8855 21589
+ 21429 21963
= 21964 21451
= 21963 1
+ 2047 21411
+ 9216 21967
+ 8855 21432
+ 9115 21969
= 21970 21458
spec 21482 21411 21483
refl 21968
law 21973
subst 21971 21967 21889 21972 21974
+ 8855 21458
+ 9115 21480
= 21976 21977
+ 8895 8
+ 8895 1
+ 5 21980
= 21979 21981
all 21982
spec 34 2047 2531
spec 21983 9216 21984
spec 21978 21411 21985
subst 21966 21968 21890 21975 21986
refl 21962
law 21988
subst 21965 21961 21890 21987 21989
+ 8855 21451
+ 21429 21480
= 21991 21992
spec 21983 21408 21984
spec 21993 21587 21994
subst 21960 21962 21891 21990 21995
refl 21956
law 21997
subst 21959 21955 21891 21996 21998
+ 8855 21444
+ 9056 21480
= 22000 22001
spec 21983 64 21984
spec 22002 21882 22003
subst 21954 21956 21892 21999 22004
refl 21950
law 22006
subst 21953 21949 21892 22005 22007
+ 21808 1
+ 17 21480
= 22009 22010
spec 20759 2047 20760
spec 22011 21883 22012
subst 21888 21950 21893 22008 22013
subst 21888 21893 21806 21948 22014
* 51 21468
* 21875 21468
+ 22016 22017
* 51 21808
* 21878 21808
+ 22019 22020
= 22021 1
+ 21468 22017
+ 21808 22020
= 22024 22009
= 22020 1
+ 21408 21411
+ 21762 22027
+ 21429 21432
+ 21764 22029
= 22030 1
+ 9216 22027
+ 64 22032
+ 9115 22029
+ 9056 22034
= 22035 21444
+ 9115 21451
+ 21429 21458
= 22037 22038
+ 21519 1
+ 5 22040
= 21522 22041
all 22042
spec 34 9216 2531
spec 22043 21408 22044
spec 22039 21411 22045
refl 22033
law 22047
subst 22036 22032 21882 22046 22048
spec 21767 22027 21768
subst 22031 22033 21883 22049 22050
* 8754 21468
+ 21772 22052
* 5 21808
* 8852 21808
+ 22054 22055
= 22056 1
+ 21762 22052
+ 21764 22055
= 22059 21765
= 22055 1
* 8754 5
* 8754 2047
+ 22062 22063
* 8852 17
* 8852 8855
+ 22065 22066
= 22067 1
+ 21408 22063
+ 21429 22066
= 22070 21451
= 22066 1
* 127 2047
* 1 22073
* 142 8855
* 5 22075
= 22076 59
= 22075 1
* 589 127
* 1909 142
= 22080 9136
refl 22079
law 22082
subst 22081 589 2047 9225 22083
= 1 22080
* 142 546
= 9203 22086
spec 9149 17 9150
spec 22087 127 22088
subst 22085 22079 22073 22089 22083
subst 22078 22079 21640 22084 22090
subst 22078 21640 21410 21645 22091
refl 22074
law 22093
subst 22077 22073 21410 22092 22094
spec 9232 2047 9234
subst 22072 22074 21411 22095 22096
refl 22069
law 22098
subst 22071 22063 21411 22097 22099
+ 1 22066
= 22067 22101
= 22065 1
* 1 163
* 5 161
= 22105 59
refl 22104
law 22107
subst 22106 163 8851 9139 22108
spec 9232 5 9234
subst 22103 22104 21408 22109 22110
refl 22064
law 22112
subst 22102 22062 21408 22111 22113
subst 22068 22069 22027 22100 22114
* 8852 25
+ 22065 9230
= 22116 22117
* 2037 8
* 2037 5
* 2037 1
+ 22120 22121
= 22119 22122
all 22123
spec 74 8754 2531
spec 22124 5 22125
spec 22118 2047 22126
subst 22061 22064 22027 22115 22127
refl 22058
law 22129
subst 22060 22052 22027 22128 22130
+ 1 22055
= 22056 22132
refl 22053
law 22134
subst 22133 21772 21762 21777 22135
subst 22057 22058 22028 22131 22136
* 21878 1
+ 59 9230
= 22138 22139
spec 79 8754 20924
spec 22140 21468 22141
subst 22026 22053 22028 22137 22142
subst 22026 22028 21883 22051 22143
refl 22023
law 22145
subst 22025 22017 21883 22144 22146
+ 1 22020
= 22021 22148
= 22019 1
* 51 2047
+ 369 22151
* 51 8855
+ 16139 22153
= 22154 1
+ 5 22151
+ 17 22153
= 22157 25
spec 56 2047 2531
refl 22156
law 22160
subst 22158 22151 2047 22159 22161
+ 1 22153
= 22154 22163
spec 56 5 2531
refl 22152
law 22166
subst 22164 369 5 22165 22167
subst 22155 22156 21468 22162 22168
* 51 25
+ 16139 55
= 22170 22171
* 51 8
+ 369 55
= 22173 22174
all 22175
spec 74 51 2531
spec 22176 5 22177
spec 22172 2047 22178
subst 22150 22152 21468 22169 22179
refl 22018
law 22181
subst 22149 22016 21468 22180 22182
subst 22022 22023 21884 22147 22183
* 21879 1
+ 55 22138
= 22185 22186
spec 5976 21875 5977
spec 22187 21468 22188
subst 21881 22018 21884 22184 22189
subst 21881 21884 21806 22015 22190
* 21876 671
* 21879 1910
= 22193 22185
refl 22192
law 22195
subst 22194 671 21468 21784 22196
* 1 1910
= 21405 22198
= 875 1
+ 21875 51
+ 21878 51
= 22202 1
+ 51 8754
+ 1 22204
+ 5 246
= 22206 6650
spec 34 1 2531
spec 33 51 22208
spec 22207 8754 22209
+ 8754 51
+ 1 22211
+ 8852 51
+ 5 22213
= 22214 8
+ 8852 1
+ 1 8852
= 22216 22217
spec 15 8754 2531
spec 22218 51 22219
refl 22212
law 22221
subst 22215 22211 22204 22220 22222
+ 21878 1
+ 5 22216
= 22224 22225
spec 22 8754 20795
spec 22226 51 22227
subst 22203 22212 22205 22223 22228
subst 22203 22205 21876 22210 22229
s 21875
= 1 22202
+ 21875 0
s 22233
+ 21878 0
s 22235
= 22236 208
add0 21875
law 22238
refl 22234
law 22240
subst 22237 22233 21875 22239 22241
addS 21875 0
law 22243
subst 22203 22234 22231 22242 22244
refl 22201
law 22246
subst 22232 22201 22231 22245 22247
= 875 208
= 777 1
* 11007 5
= 22251 1
+ 369 1518
= 22253 1
+ 1 546
+ 5 1518
= 22256 8
refl 22255
law 22258
subst 22257 546 8754 9239 22259
+ 1 1518
= 22253 22261
refl 5970
law 22263
subst 22262 55 1 21340 22264
subst 22254 22255 21875 22260 22265
* 11007 1
+ 55 1520
= 22267 22268
spec 5976 127 5977
spec 22269 1 22270
subst 22252 5970 21875 22266 22271
= 777 64
refl 337
law 22274
subst 22273 332 5952 11743 22275
subst 22250 5969 21875 22272 22276
refl 670
law 22278
subst 22249 337 21875 22277 22279
subst 22200 22231 22201 22248 22280
subst 22200 22201 21876 22230 22281
refl 672
law 22283
subst 22199 670 21876 22282 22284
subst 21874 22192 21877 22197 22285
subst 21874 21877 21806 22191 22286
refl 673
law 22288
subst 21873 672 21806 22287 22289
subst 21407 21807 21417 21872 22290
subst 21407 21417 677 21802 22291
gen 22292
gen 22293
gen 22294
gen 22295
mp 682 21404 22296
intro 22297
imp 354 20245
all 22299
imp 22300 89
all 22301
imp 22302 89
imp 219 22303
all 22304
spec 22304 1 2531
spec 107 1 2531
mp 107 22306 22307
intro 22308
imp 336 20245
all 22310
imp 22311 89
all 22312
imp 22313 89
imp 615 22314
imp 22304 22315
all 22316
= 7 0
imp 22318 89
all 22319
imp 22320 89
imp 22321 660
all 22322
imp 22323 89
all 22324
imp 22325 89
imp 112 22326
ind 22304
s 10310
* 22329 1
* 500 0
s 22331
= 22330 22332
imp 22333 89
all 22334
imp 22335 89
imp 22321 22336
all 22337
spec 22324 0 2531
spec 196 1 2531
imp 112 201
imp 18843 22341
spec 9483 0 9484
spec 22342 1 22343
mp 22321 22344 2531
mp 112 22345 10522
mp 195 22340 22346
intro 22347
dne 22348
intro 22349
gen 22350
mp 22338 22339 22351
intro 22352
intro 22353
mp 22327 22328 22354
spec 19482 5 19483
mp 117 22356 19485
mp 615 22357 2531
mp 219 2531 22358
* 18965 17
s 22360
= 20255 22361
imp 22362 89
all 22363
imp 22364 89
imp 9468 22365
all 22366
imp 22367 89
all 22368
imp 22369 89
* 620 5
= 22371 20448
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
all 22376
* 723 5
= 22378 20459
imp 22379 89
all 22380
imp 22381 89
imp 22382 89
all 22383
imp 22384 89
imp 1877 22385
imp 20395 22386
imp 18963 22387
imp 9526 22388
imp 10301 2366
imp 250 22390
all 22391
* 894 5
s 20484
= 22393 22394
imp 22395 89
all 22396
imp 22397 89
imp 22398 89
all 22399
imp 22400 89
imp 615 22401
imp 9455 22402
imp 22392 22403
imp 3342 22404
all 22405
imp 604 2612
imp 250 22407
all 22408
* 927 5
* 16685 1
s 22411
= 22410 22412
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
imp 615 22419
imp 611 22420
imp 22409 22421
imp 9571 22422
all 22423
all 22424
spec 636 127 2531
spec 22425 17 22426
spec 22406 17 22427
spec 22389 5 22428
mp 600 22429 2531
mp 607 22430 2531
spec 107 17 2531
mp 9362 22431 22432
mp 949 22433 2531
= 7 772
imp 22435 89
all 22436
imp 22437 89
* 20577 17
s 22439
= 20605 22440
imp 22441 89
all 22442
imp 22443 89
imp 22438 22444
all 22445
imp 22446 89
all 22447
imp 22448 89
= 7 1237
imp 22450 89
all 22451
imp 22452 89
* 19233 1
* 19264 17
s 22455
= 22454 22456
imp 22457 89
all 22458
imp 22459 89
imp 22453 22460
all 22461
imp 22462 89
all 22463
imp 22464 89
* 142 22440
+ 22466 17
* 20577 22467
s 22468
= 20605 22469
imp 22470 89
all 22471
imp 22472 89
imp 22438 22473
all 22474
* 17 20448
+ 22476 1
spec 22463 22477 2531
* 927 1
= 22479 5
imp 22480 89
all 22481
imp 22482 89
s 20681
* 20304 22484
* 127 22484
+ 22486 5
* 18965 22487
s 22488
= 1 22469
* 20577 1
s 22491
* 142 22492
+ 22493 1
* 20577 22494
s 22495
* 20579 22492
= 22496 22497
* 19264 1
s 22499
* 5 22500
+ 22501 1
* 19264 22502
s 22503
* 19264 5
s 22505
* 22506 22500
= 22504 22507
all 22508
spec 647 18965 2531
spec 22509 127 22510
spec 22498 5 22511
refl 22489
law 22513
subst 22490 22489 22485 22512 22514
imp 9697 89
* 20579 22440
= 20605 22517
imp 22518 89
all 22519
imp 22520 89
* 19264 288
s 22522
= 22479 22523
imp 22524 89
all 22525
imp 22526 89
* 22523 5
= 22479 22528
imp 22529 89
all 22530
imp 22531 89
imp 22527 22532
= 20529 17
imp 22534 89
all 22535
imp 22536 89
= 20529 69
imp 22538 89
all 22539
imp 22540 89
imp 22537 22541
all 22542
* 208 721
s 22544
spec 557 22545 2531
spec 22543 20304 22546
spec 22533 22484 22547
= 22454 22523
imp 22549 89
all 22550
imp 22551 89
imp 9836 22552
spec 22553 1 2531
spec 224 142 20200
spec 559 142 9469
mp 22438 22556 2531
mp 18392 22555 22557
mp 22516 22558 2531
mp 1918 22554 22559
mp 20609 22548 22560
mp 22521 2531 22561
intro 22562
* 19264 127
s 22564
* 22523 22565
= 22454 22566
imp 22567 89
all 22568
imp 22569 89
subst 7851 1 142 2531 7855
* 1237 899
s 22572
* 22573 1
= 22574 5
imp 22575 89
all 22576
imp 22577 89
* 22484 20304
= 1 22517
* 20579 1
* 1 20579
= 22581 22582
spec 66 20304 2531
spec 22583 22484 22584
refl 22485
law 22586
subst 22580 22485 22579 22585 22587
* 16637 1
= 22589 22440
imp 22590 89
all 22591
imp 22592 89
= 22574 22565
imp 22594 89
all 22595
imp 22596 89
* 22565 5
= 22574 22598
imp 22599 89
all 22600
imp 22601 89
imp 22597 22602
* 967 932
s 22604
* 22605 1
= 22606 17
imp 22607 89
all 22608
imp 22609 89
= 22606 69
imp 22611 89
all 22612
imp 22613 89
imp 22610 22614
all 22615
spec 557 16585 2531
spec 22616 22484 22617
spec 22603 20304 22618
* 16585 17
= 22620 22484
spec 22591 17 2531
mp 22621 22622 2531
intro 22623
mp 22593 22619 22624
subst 22578 22579 22485 22588 22625
subst 22570 142 1 22571 22626
mp 22521 2531 22627
intro 22628
mp 22516 22563 22629
intro 22630
dne 22631
subst 22483 22485 22489 22515 22632
intro 22633
gen 22634
mp 22475 22478 22635
intro 22636
mp 22465 2531 22637
intro 22638
gen 22639
mp 22374 2531 22640
intro 22641
dne 22642
mp 22449 2531 22643
intro 22644
gen 22645
mp 22377 22434 22646
intro 22647
dne 22648
mp 22370 2531 22649
intro 22650
gen 22651
mp 22302 22359 22652
intro 22653
dne 22654
intro 22655
intro 22656
gen 22657
mp 22317 22355 22658
mp 22305 22309 22659
intro 22660
intro 22661
gen 22662
gen 22663
mp 669 22298 22664
intro 22665
s 163
* 17 22667
+ 22668 5
* 127 22669
s 22670
= 22671 1
* 17 17
* 5 22673
* 1 22674
+ 8750 9056
+ 22675 22676
+ 51 22677
s 589
* 22679 22667
= 1 22680
= 22680 1
+ 51 9056
+ 51 8750
* 22683 22684
+ 51 2047
+ 51 8851
* 22686 22687
= 22688 1
+ 22675 9056
+ 22684 22690
* 5 21410
+ 22692 2047
+ 22687 22693
= 22694 1
+ 8750 22690
+ 51 22696
+ 8851 22693
+ 51 22698
= 22699 246
+ 22692 1
+ 8851 22701
+ 8851 1
+ 22692 22703
= 22702 22704
+ 2042 8
+ 2042 1
+ 5 22707
= 22706 22708
all 22709
spec 34 8750 2531
spec 22710 22675 22711
spec 22705 9056 22712
refl 22697
law 22714
subst 22700 22696 22677 22713 22715
+ 22687 1
+ 51 22703
= 22717 22718
spec 6652 8750 6653
spec 22719 22690 22720
subst 22695 22697 22678 22716 22721
* 51 22684
* 9056 22684
+ 22723 22724
* 51 22687
* 2047 22687
+ 22726 22727
= 22728 1
+ 22684 22724
+ 22687 22727
= 22731 22717
= 22727 1
+ 9056 22675
+ 2047 1
+ 1 2047
= 22735 22736
spec 15 9056 2531
spec 22737 22675 22738
* 9056 8750
+ 21703 22740
* 2047 51
* 2047 8851
+ 22742 22743
= 22744 1
+ 9056 22740
+ 2047 22743
= 22747 22735
= 22743 1
* 1 22673
* 5 22750
* 5 21409
* 17 22752
= 22753 1
* 64 22673
spec 21712 22673 21713
* 59 22673
* 69 21409
* 1 21409
= 22758 22759
= 70 8750
spec 66 5 2531
spec 22761 1 22762
refl 22757
law 22764
subst 22760 59 64 22763 22765
= 1 22758
spec 9130 1 9131
spec 84 22673 22768
subst 22767 22757 22751 22769 22765
subst 22754 22757 22755 22766 22770
subst 22754 22755 22675 22756 22771
* 17 8750
* 5 22773
* 127 8851
* 17 22775
= 22776 70
= 22775 1
* 8750 17
spec 9262 17 9263
* 70 17
* 163 127
= 22782 8754
refl 22781
law 22784
subst 22783 70 8750 8757 22785
= 1 22782
spec 9129 17 9273
subst 22787 22781 22773 22788 22785
subst 22778 22781 22779 22786 22789
subst 22778 22779 22750 22780 22790
refl 22774
law 22792
subst 22777 22773 22750 22791 22793
spec 13442 8750 13443
subst 22749 22774 22751 22794 22795
subst 22749 22751 22675 22772 22796
refl 22746
law 22798
subst 22748 22740 22675 22797 22799
+ 1 22743
= 22744 22801
spec 53 9056 2531
refl 22741
law 22804
subst 22802 21703 9056 22803 22805
subst 22745 22746 22734 22800 22806
* 2047 246
+ 22742 9255
= 22808 22809
* 8855 8
+ 9117 9283
= 22811 22812
all 22813
spec 74 9056 2531
spec 22814 51 22815
spec 22810 8750 22816
subst 22733 22741 22734 22807 22817
subst 22733 22734 22690 22739 22818
refl 22730
law 22820
subst 22732 22724 22690 22819 22821
+ 1 22727
= 22728 22823
= 22726 1
* 51 51
* 51 8750
+ 22826 22827
* 51 8851
+ 22826 22829
= 22830 1
+ 51 22827
+ 51 22829
= 22833 246
spec 56 8750 2531
refl 22832
law 22836
subst 22834 22827 8750 22835 22837
+ 1 22829
= 22830 22839
spec 56 51 2531
refl 22828
law 22842
subst 22840 22826 51 22841 22843
subst 22831 22832 22684 22838 22844
* 51 246
+ 22826 55
= 22846 22847
spec 22176 51 22177
spec 22848 8750 22849
subst 22825 22828 22684 22845 22850
refl 22725
law 22852
subst 22824 22723 22684 22851 22853
subst 22729 22730 22691 22822 22854
* 22686 1
+ 55 9255
= 22856 22857
spec 5976 9056 5977
spec 22858 22684 22859
subst 22689 22725 22691 22855 22860
subst 22689 22691 22678 22722 22861
* 22683 638
* 22686 22667
= 22864 22856
= 22667 1
+ 8750 51
+ 1 8851
= 22703 22868
spec 15 8750 2531
spec 22869 51 22870
s 8750
+ 8851 51
= 1 22873
= 22873 1
+ 8750 0
s 22876
+ 8851 0
s 22878
= 22879 208
add0 8750
law 22881
refl 22877
law 22883
subst 22880 22876 8750 22882 22884
addS 8750 0
law 22886
subst 22875 22877 22872 22885 22887
refl 22867
law 22889
subst 22874 22867 22872 22888 22890
= 22667 208
refl 638
law 22893
subst 22892 70 8750 8757 22894
subst 22866 22872 22867 22891 22895
subst 22866 22867 22684 22871 22896
refl 22863
law 22898
subst 22865 638 22684 22897 22899
* 1 22667
= 22680 22901
= 22679 1
+ 9056 51
spec 22737 51 22738
s 9056
+ 2047 51
= 1 22907
= 22907 1
+ 9056 0
s 22910
+ 2047 0
s 22912
= 22913 208
add0 9056
law 22915
refl 22911
law 22917
subst 22914 22910 9056 22916 22918
addS 9056 0
law 22920
subst 22909 22911 22906 22919 22921
refl 22904
law 22923
subst 22908 22904 22906 22922 22924
= 22679 208
refl 643
law 22927
subst 22926 69 9056 13448 22928
subst 22903 22906 22904 22925 22929
subst 22903 22904 22683 22905 22930
refl 644
law 22932
subst 22902 643 22683 22931 22933
subst 22682 22863 22685 22900 22934
subst 22682 22685 22678 22862 22935
subst 22681 644 22678 22936 22933
+ 22677 51
+ 8851 2047
+ 22692 22939
+ 22940 51
= 22941 1
+ 51 22676
+ 22675 22943
+ 22692 246
+ 51 22701
= 22945 22946
* 17 21431
+ 22948 8
+ 22948 1
+ 5 22950
= 22949 22951
all 22952
spec 34 22675 2531
spec 22953 51 22954
spec 22947 22676 22955
+ 22676 51
+ 22675 22957
+ 22939 51
+ 22692 22959
= 22960 22701
= 22959 1
+ 8750 22683
+ 8851 246
= 22964 22718
spec 22710 51 22711
spec 22965 9056 22966
+ 8750 22904
+ 8851 22907
= 22969 22703
refl 22968
law 22971
subst 22970 22904 22683 22905 22972
+ 22939 1
+ 8851 22735
= 22974 22975
+ 2042 5
+ 22977 1
= 22978 22706
all 22979
spec 23 8750 2531
spec 22980 9056 22981
spec 22976 51 22982
subst 22962 22968 22963 22973 22983
subst 22962 22963 22943 22967 22984
refl 22958
law 22986
subst 22961 22957 22943 22985 22987
+ 22940 1
+ 22692 22974
= 22989 22990
+ 22948 5
+ 22992 1
= 22993 22949
all 22994
spec 23 22675 2531
spec 22995 22676 22996
spec 22991 51 22997
subst 22942 22958 22944 22988 22998
subst 22942 22944 22678 22956 22999
s 22677
= 1 22941
+ 22677 0
s 23003
+ 22940 0
s 23005
= 23006 208
add0 22677
law 23008
refl 23004
law 23010
subst 23007 23003 22677 23009 23011
addS 22677 0
law 23013
subst 22942 23004 23001 23012 23014
refl 22938
law 23016
subst 23002 22938 23001 23015 23017
= 22671 208
= 22670 1
* 1 9056
+ 23021 5
+ 1 23022
* 17 23023
* 5 2047
+ 23025 17
+ 5 23026
* 127 23027
= 23028 1
* 17 23022
+ 70 23030
* 127 23026
+ 163 23032
= 23033 1
+ 8750 23030
+ 8851 23032
= 23036 22703
= 23032 1
* 17 23021
+ 23039 69
* 127 23025
+ 23041 589
= 23042 1
+ 22675 69
+ 22692 589
= 23045 22701
refl 23044
law 23047
subst 23046 69 9056 13448 23048
+ 1 589
= 23042 23050
= 23041 1
* 17 9056
* 1 23053
* 5 22073
= 23055 59
= 22073 1
* 9056 17
spec 13442 17 13443
* 69 17
= 22079 8754
refl 23060
law 23062
subst 23061 69 9056 13448 23063
= 1 22079
spec 13453 17 13454
subst 23065 23060 23053 23066 23063
subst 23057 23060 23058 23064 23067
subst 23057 23058 22674 23059 23068
refl 23054
law 23070
subst 23056 23053 22674 23069 23071
* 8750 9056
spec 9262 9056 9263
* 70 9056
* 163 2047
= 23076 9216
refl 23075
law 23078
subst 23077 70 8750 8757 23079
= 1 23076
spec 9129 9056 9273
subst 23081 23075 23039 23082 23079
subst 23052 23075 23073 23080 23083
subst 23052 23073 23054 23074 23084
subst 23052 23054 22675 23072 23085
refl 23040
law 23087
subst 23051 23039 22675 23086 23088
subst 23043 23044 22690 23049 23089
+ 23025 1
* 127 23091
+ 23041 546
= 23092 23093
spec 21618 23021 21619
spec 23094 5 23095
subst 23038 23040 22690 23090 23096
refl 23035
law 23098
subst 23037 23030 22690 23097 23099
+ 1 23032
= 23033 23101
refl 23031
law 23103
subst 23102 70 8750 8757 23104
subst 23034 23035 22696 23100 23105
spec 21618 1 21619
spec 20860 23022 23107
subst 23029 23031 22696 23106 23108
subst 23029 22696 22677 22713 23109
= 22670 546
= 22669 1
+ 23022 1
+ 23026 5
= 23114 1
+ 23021 13
+ 23025 8
+ 5 23091
= 23117 23118
* 17 8855
+ 23120 8
+ 23120 1
+ 5 23122
= 23121 23123
all 23124
spec 34 23021 2531
spec 23125 1 23126
spec 23119 5 23127
+ 23021 8
+ 23025 18
= 23130 23091
refl 23129
law 23132
subst 23131 8 13 14121 23133
+ 23026 1
+ 23025 25
= 23135 23136
+ 23120 5
+ 23138 1
= 23139 23121
all 23140
spec 23 23021 2531
spec 23141 5 23142
spec 23137 1 23143
subst 23115 23129 23116 23134 23144
subst 23115 23116 23023 23128 23145
= 22669 13
= 22668 1
* 5 22684
* 17 22687
= 23150 1
+ 5 23021
spec 9908 23021 9909
* 5 8750
+ 20845 23154
* 17 8851
+ 7937 23156
= 23157 1
+ 5 23154
+ 17 23156
= 23160 25
= 23156 1
* 64 17
spec 21712 17 21713
* 59 17
* 69 127
= 23166 8754
refl 23165
law 23168
subst 23167 59 64 22763 23169
= 1 23166
spec 84 17 22768
subst 23171 23165 23154 23172 23169
subst 23162 23165 23163 23170 23173
subst 23162 23163 23021 23164 23174
refl 23159
law 23176
subst 23161 23154 23021 23175 23177
+ 1 23156
= 23157 23179
refl 23155
law 23181
subst 23180 20845 5 20870 23182
subst 23158 23159 23152 23178 23183
spec 20877 8750 20878
subst 23151 23155 23152 23184 23185
subst 23151 23152 23022 23153 23186
= 22668 70
refl 639
law 23189
subst 23188 638 22684 22897 23190
subst 23148 23149 23022 23187 23191
refl 640
law 23193
subst 23147 639 23022 23192 23194
subst 23112 23113 23023 23146 23195
refl 641
law 23197
subst 23111 640 23023 23196 23198
subst 23020 23024 22677 23110 23199
refl 642
law 23201
subst 23019 641 22677 23200 23202
subst 22672 23001 22938 23018 23203
subst 22672 22938 22678 23000 23204
subst 22672 22678 644 22937 23205
gen 23206
gen 23207
gen 23208
mp 648 22666 23209
intro 23210
* 15251 5
* 16585 1
s 23213
= 23212 23214
imp 23215 89
all 23216
imp 23217 89
imp 23218 89
all 23219
imp 23220 89
= 58 288
imp 23222 89
all 23223
spec 18962 208 2531
spec 330 1 2531
mp 330 23225 23226
= 128 142
imp 23228 89
all 23229
imp 23230 89
spec 9476 127 9485
+ 208 5
= 23233 17
spec 352 5 2531
+ 6 17
= 23236 1
+ 51 13
+ 183 5
= 1 23239
= 23239 1
+ 5950 5
= 23242 1
+ 51 18
= 23244 246
refl 6650
law 23246
subst 23245 8 13 14121 23247
+ 5950 1
+ 51 25
= 23249 23250
spec 6652 5 6653
spec 23251 1 23252
subst 23243 6650 23238 23248 23253
= 23239 13
= 183 1
+ 5 51
spec 9908 51 9909
= 1 5985
= 5985 1
s 7949
= 5994 208
refl 23261
law 23263
subst 23262 7949 5 7951 23264
addS 5 0
law 23266
subst 23260 23261 6 23265 23267
refl 23257
law 23269
subst 23259 23257 6 23268 23270
subst 23256 23257 5972 23258 23271
refl 7
law 23273
subst 23255 6 5972 23272 23274
subst 23241 6649 23238 23254 23275
subst 23240 7 23238 23276 23274
+ 246 5
spec 6652 1 6653
spec 6651 5 23279
= 23236 42
= 6 1
+ 1 51
spec 15 1 2531
spec 14 51 23284
= 1 23257
= 23257 1
+ 1 0
s 23288
= 23261 208
add0 1
law 23291
refl 23289
law 23293
subst 23290 23288 1 23292 23294
addS 1 0
law 23296
subst 23287 23289 208 23295 23297
refl 23283
law 23299
subst 23286 23283 208 23298 23300
subst 23282 23283 246 23285 23301
refl 23233
law 23303
subst 23281 208 246 23302 23304
subst 23237 23278 23238 23280 23305
subst 23237 23238 7 23277 23306
subst 23237 7 17 2531 23307
mp 23234 23235 23308
intro 23309
mp 354 23232 23310
mp 23231 23311 2531
mp 1877 23227 23312
* 15334 5
s 22589
= 23314 23315
imp 23316 89
all 23317
imp 23318 89
imp 23319 89
all 23320
imp 23321 89
* 15251 1
* 15250 15250
* 15250 23324
s 23325
= 23323 23326
imp 23327 89
all 23328
= 246 15250
imp 23330 89
all 23331
imp 23332 89
spec 587 616 2531
= 246 777
imp 23335 89
all 23336
imp 23337 89
imp 250 23338
imp 10244 23339
spec 544 183 2531
spec 23340 288 23341
mp 10240 23342 20426
mp 3342 23343 2531
mp 23333 23334 23344
* 15389 5
s 22574
= 23346 23347
imp 23348 89
all 23349
imp 23350 89
imp 23351 89
all 23352
imp 23353 89
* 770 17
* 770 15333
* 23355 23356
+ 23357 5
* 15334 23358
= 23359 23315
imp 23360 89
all 23361
imp 23362 89
* 332 15250
* 4661 23364
+ 23365 1
spec 23352 23366 2531
* 15251 23366
* 16585 23365
s 23369
= 23368 23370
spec 23361 23365 2531
= 23359 1
* 15251 23365
+ 23374 23323
* 15334 23357
+ 23376 23314
= 23377 1
+ 23374 23326
* 15333 15333
* 15333 23380
s 23381
+ 23376 23382
= 23383 1
* 722 23365
s 23385
+ 23374 23386
* 17174 23357
s 23388
+ 23376 23389
= 23390 1
+ 15251 722
* 23392 23365
s 23393
+ 15334 17174
* 23395 23357
s 23396
* 1 23357
s 23398
= 23397 23399
= 1 16637
= 16637 1
+ 332 183
* 23403 721
s 23404
+ 770 332
* 23406 728
s 23407
= 23408 1
+ 15250 722
s 23410
= 1 23395
+ 15334 1
+ 15333 1
s 23414
= 23413 23415
spec 11 15250 2531
spec 23416 722 23417
refl 23392
law 23419
subst 23412 23392 23411 23418 23420
= 23408 208
* 23406 1
+ 780 337
= 23423 23424
+ 772 5
* 23426 1
+ 19688 59
= 23427 23428
all 23429
spec 80 332 2531
spec 23430 183 23431
spec 23425 721 23432
refl 23405
law 23434
subst 23422 23404 23410 23433 23435
subst 23409 23411 23392 23421 23436
s 7392
= 16637 23438
+ 332 17
s 23440
= 1 23406
addS 332 17
law 23443
refl 23403
law 23445
subst 23442 23403 23441 23444 23446
= 772 208
+ 770 127
= 1 23449
refl 23440
law 23451
subst 23450 23440 142 2531 23452
refl 770
law 23454
subst 23448 142 23440 23453 23455
subst 11006 23441 23403 23447 23456
refl 16585
law 23458
subst 23439 770 23403 23457 23459
subst 23402 23405 23392 23437 23460
subst 23401 16585 23392 23461 23459
refl 23394
law 23463
subst 23400 23392 16585 23462 23464
+ 23374 23385
s 23466
+ 23376 23388
s 23468
= 23469 208
= 1 23396
* 23395 1
* 15334 1
* 17174 1
+ 23473 23474
= 23472 23475
+ 15389 5
* 23477 1
* 15389 1
+ 23479 59
= 23478 23480
all 23481
spec 80 15251 2531
spec 23482 722 23483
spec 23476 23365 23484
refl 23393
law 23486
subst 23471 23393 23466 23485 23487
refl 23467
law 23489
subst 23470 23466 23393 23488 23490
addS 23374 23385
law 23492
subst 23391 23467 23394 23491 23493
subst 23391 23394 23370 23465 23494
+ 23376 208
= 23383 23496
= 1 23388
= 23388 1
* 183 4661
* 721 23364
* 23500 23501
* 728 23356
* 1 23503
= 23504 23381
* 332 23355
= 1 23506
= 23506 1
* 332 10322
* 332 17
* 770 23510
= 23511 780
refl 23509
law 23513
subst 23512 10322 721 2531 23514
+ 23025 8851
+ 9056 23516
+ 5 23517
= 1 23511
= 23511 1
+ 5 9056
* 5952 23521
* 11007 21412
= 23523 1
+ 23521 23516
+ 21412 1
+ 17 22735
= 23526 23527
spec 20759 9056 20760
spec 23528 23516 23529
* 51 23521
* 127 23521
+ 23531 23532
* 51 21412
* 142 21412
+ 23534 23535
= 23536 1
+ 23521 23532
+ 21412 23535
= 23539 23526
= 23535 1
+ 8851 23025
+ 1 2042
= 22707 23543
spec 15 8851 2531
spec 23544 23025 23545
* 127 9056
+ 163 23547
* 142 2047
+ 161 23549
= 23550 1
+ 8851 23547
+ 2042 23549
= 23553 22707
= 23549 1
* 5 589
* 17 1909
= 23557 70
refl 23556
law 23559
subst 23558 589 2047 9225 23560
* 8851 17
spec 9126 17 9132
* 163 17
* 161 127
= 23565 8754
refl 23564
law 23567
subst 23566 163 8851 9139 23568
= 1 23565
spec 9145 17 9151
subst 23570 23564 23547 23571 23568
subst 23555 23564 23562 23569 23572
subst 23555 23562 23556 23563 23573
subst 23555 23556 23025 23561 23574
refl 23552
law 23576
subst 23554 23547 23025 23575 23577
+ 1 23549
= 23550 23579
refl 23548
law 23581
subst 23580 163 8851 9139 23582
subst 23551 23552 23542 23578 23583
* 142 25
+ 161 1520
= 23585 23586
all 11968
spec 74 127 2531
spec 23588 5 23589
spec 23587 9056 23590
subst 23541 23548 23542 23584 23591
subst 23541 23542 23516 23546 23592
refl 23538
law 23594
subst 23540 23532 23516 23593 23595
+ 1 23535
= 23536 23597
= 23534 1
* 51 9056
+ 369 23600
+ 16139 22151
= 23602 1
+ 5 23600
+ 17 22151
= 23605 25
spec 56 9056 2531
refl 23604
law 23608
subst 23606 23600 9056 23607 23609
+ 1 22151
= 23602 23611
refl 23601
law 23613
subst 23612 369 5 22165 23614
subst 23603 23604 23521 23610 23615
spec 22172 9056 22178
subst 23599 23601 23521 23616 23617
refl 23533
law 23619
subst 23598 23531 23521 23618 23620
subst 23537 23538 23525 23596 23621
spec 22269 23521 22270
subst 23524 23533 23525 23622 23623
subst 23524 23525 23518 23530 23624
* 5952 10322
* 11007 23510
= 23627 22267
= 23510 1
* 5950 5
* 5952 17
= 23631 1
+ 369 69
+ 16139 589
= 23634 1
+ 5 69
+ 17 589
= 23637 25
refl 23636
law 23639
subst 23638 69 9056 13448 23640
= 23634 23050
refl 23633
law 23643
subst 23642 369 5 22165 23644
subst 23635 23636 23521 23641 23645
spec 5971 5 5978
subst 23632 23633 23521 23646 23647
= 23510 8750
refl 10322
law 23650
subst 23649 183 5950 6009 23651
subst 23629 23630 23521 23648 23652
refl 23626
law 23654
subst 23628 10322 23521 23653 23655
* 1 23510
= 23511 23657
subst 23658 332 5952 11743 23514
subst 23520 23626 23522 23656 23659
subst 23520 23522 23518 23625 23660
subst 23519 23509 23518 23661 23514
+ 5 8851
* 5950 23663
+ 17 2042
* 5952 23665
= 23666 1
+ 9056 23025
+ 23663 23668
+ 2047 23120
+ 23665 23670
= 23671 1
+ 8851 23668
+ 5 23673
+ 2042 23670
+ 17 23675
= 23676 25
= 23675 1
+ 9056 23542
+ 2042 23120
+ 2047 23680
= 23681 22735
refl 23679
law 23683
subst 23682 23542 23516 23546 23684
+ 2042 22735
+ 2047 22707
= 23686 23687
+ 8809 8
+ 5 11886
= 23689 23690
all 23691
spec 34 8851 2531
spec 23692 9056 23693
spec 23688 23025 23694
subst 23678 23679 23517 23685 23695
refl 23674
law 23697
subst 23677 23673 23517 23696 23698
+ 23665 1
+ 17 22707
= 23700 23701
spec 20759 8851 20760
spec 23702 23668 23703
subst 23672 23674 23518 23699 23704
* 51 23663
* 17 23663
+ 23706 23707
* 51 23665
* 127 23665
+ 23709 23710
= 23711 1
+ 23663 23707
+ 23665 23710
= 23714 23700
= 23710 1
+ 69 23156
* 127 2042
+ 589 23718
= 23719 1
+ 9056 23156
+ 2047 23718
= 23722 22735
= 23718 1
* 9056 127
spec 13442 127 13443
* 589 142
= 23727 9136
refl 23166
law 23729
subst 23728 69 9056 13448 23730
= 1 23727
spec 13453 127 13454
subst 23732 23166 23156 23733 23730
subst 23724 23166 23725 23731 23734
subst 23724 23725 23025 23726 23735
refl 23721
law 23737
subst 23723 23156 23025 23736 23738
+ 1 23718
= 23719 23740
refl 23717
law 23742
subst 23741 69 9056 13448 23743
subst 23720 23721 23668 23739 23744
* 127 25
+ 589 546
= 23746 23747
spec 21618 5 21619
spec 23748 8851 23749
subst 23716 23717 23668 23745 23750
refl 23713
law 23752
subst 23715 23707 23668 23751 23753
+ 1 23710
= 23711 23755
= 23709 1
+ 369 22829
* 51 2042
+ 16139 23759
= 23760 1
+ 5 22829
+ 17 23759
= 23763 25
spec 56 8851 2531
refl 23762
law 23766
subst 23764 22829 8851 23765 23767
+ 1 23759
= 23760 23769
refl 23758
law 23771
subst 23770 369 5 22165 23772
subst 23761 23762 23663 23768 23773
spec 22172 8851 22178
subst 23757 23758 23663 23774 23775
refl 23708
law 23777
subst 23756 23706 23663 23776 23778
subst 23712 23713 23669 23754 23779
spec 5971 23663 5978
subst 23667 23708 23669 23780 23781
subst 23667 23669 23518 23705 23782
* 5950 4661
* 5952 23355
= 23785 5969
= 23355 1
* 5952 5
* 11007 17
= 23789 1
+ 369 163
+ 16139 161
= 23792 1
+ 5 163
+ 17 161
= 23795 25
refl 23794
law 23797
subst 23796 163 8851 9139 23798
+ 1 161
= 23792 23800
refl 23791
law 23802
subst 23801 369 5 22165 23803
subst 23793 23794 23663 23799 23804
spec 22269 5 22270
subst 23790 23791 23663 23805 23806
= 23355 8750
refl 4661
law 23809
subst 23808 332 5952 11743 23810
subst 23787 23788 23663 23807 23811
refl 23784
law 23813
subst 23786 4661 23663 23812 23814
* 1 23355
= 23506 23816
refl 23500
law 23818
subst 23817 183 5950 6009 23819
subst 23508 23784 23664 23815 23820
subst 23508 23664 23518 23783 23821
subst 23508 23518 23509 23662 23822
subst 23508 23509 15250 23515 23823
subst 23507 23500 15250 23824 23819
* 15333 1
= 23826 23381
= 1 23503
= 23503 1
* 721 332
* 23830 15250
* 728 770
* 23832 15333
* 1 15333
= 23833 23834
spec 7393 332 7394
refl 23831
law 23837
subst 23835 23830 15250 23836 23838
= 1 23833
* 23832 1
* 728 780
= 23841 23842
spec 13348 332 13349
spec 23843 15250 23844
subst 23840 23831 23501 23845 23838
subst 23829 23831 23324 23839 23846
refl 23501
law 23848
subst 23828 23501 23324 23847 23849
refl 23325
law 23851
subst 23827 23324 23501 23850 23852
subst 23505 15250 23500 23825 23853
* 23355 1
* 17174 23855
* 23506 2771
= 23856 23857
* 17193 59
* 777 2915
= 23859 23860
all 23861
* 15056 59
* 1015 70
= 23863 23864
all 23865
all 23866
spec 595 183 2531
spec 23867 721 23868
spec 23862 4661 23869
spec 23858 23364 23870
subst 23499 23502 23325 23854 23871
refl 23385
law 23873
subst 23498 23385 23325 23872 23874
refl 23379
law 23876
subst 23497 23325 23385 23875 23877
subst 23384 23387 23370 23495 23878
+ 23376 1
= 23377 23880
refl 23375
law 23882
subst 23881 23323 23326 2531 23883
subst 23378 23379 23370 23879 23884
+ 23357 1
* 15334 23886
+ 23376 23473
= 23887 23888
* 15389 8
+ 23346 23479
= 23890 23891
all 23892
spec 74 15251 2531
spec 23893 23365 23894
spec 23889 1 23895
subst 23373 23375 23370 23885 23896
mp 23371 23372 23897
intro 23898
mp 23363 23367 23899
intro 23900
mp 23354 2531 23901
intro 23902
gen 23903
mp 23329 23345 23904
intro 23905
dne 23906
mp 23322 2531 23907
intro 23908
gen 23909
mp 23224 23313 23910
intro 23911
dne 23912
mp 23221 2531 23913
intro 23914
gen 23915
mp 614 2531 23916
intro 23917
dne 23918
intro 23919
intro 23920
intro 23921
intro 23922
gen 23923
gen 23924
gen 23925
gen 23926
mp 637 23211 23927
intro 23928
* 1909 69
= 23930 1
* 127 83
* 127 69
* 142 23933
= 23934 1
* 127 21711
* 161 163
= 1 23937
spec 9145 70 9151
refl 591
law 23940
subst 23938 591 23936 23939 23941
= 23934 1520
= 23933 1
* 17 163
= 1 23945
= 23945 1
= 23945 70
refl 21711
law 23949
subst 23948 70 8750 8757 23950
subst 23947 23154 23021 23175 23951
subst 23946 21711 23021 23952 23950
* 17 64
= 23547 1
* 1 69
= 23556 59
refl 23956
law 23958
subst 23957 69 9056 13448 23959
* 8750 5
spec 9262 5 9263
* 70 5
= 23564 8750
refl 23963
law 23965
subst 23964 70 8750 8757 23966
= 1 23564
spec 9129 5 9273
subst 23968 23963 23954 23969 23966
subst 23955 23963 23961 23967 23970
subst 23955 23961 23956 23962 23971
subst 23955 23956 23021 23960 23972
= 23933 546
refl 83
law 23975
subst 23974 59 64 22763 23976
subst 23944 23954 23021 23973 23977
subst 23944 23021 21711 23953 23978
refl 23932
law 23980
subst 23943 83 21711 23979 23981
subst 23935 23936 591 23942 23982
spec 22087 59 22088
subst 23931 23932 591 23983 23984
gen 23985
gen 23986
gen 23987
gen 23988
mp 596 23929 23989
intro 23990
spec 325 1 2531
mp 250 23992 2531
* 17 22673
s 23994
= 10325 23995
imp 23996 89
all 23997
imp 23998 89
s 59
* 6 24000
= 24001 582
spec 23997 24000 2531
s 64
* 208 24004
* 1 1
* 1 24006
s 24007
= 24005 24008
subst 1854 5 208 2531 4802
* 6 5
s 24011
* 17649 24012
= 24013 1
+ 24006 24007
+ 24006 24015
+ 24006 24016
+ 1 24017
+ 1 24018
+ 1 24019
+ 51 24020
+ 51 24021
* 208 208
* 208 24023
s 24024
* 6 6
* 6 24026
s 24027
= 1 24028
= 24028 1
+ 24021 51
+ 580 581
+ 580 24032
+ 580 24033
+ 5 24034
+ 5 24035
+ 5 24036
+ 51 24037
+ 24038 51
= 24039 1
+ 24020 51
+ 51 24041
+ 24037 51
+ 51 24043
= 24044 246
= 24043 1
+ 51 24019
+ 1 24047
spec 22207 24019 22209
+ 24019 51
+ 1 24050
+ 24036 51
+ 5 24052
= 24053 8
= 24052 1
+ 51 24018
+ 1 24056
spec 22207 24018 22209
+ 24018 51
+ 1 24059
+ 24035 51
+ 5 24061
= 24062 8
= 24061 1
+ 51 24017
+ 1 24065
spec 22207 24017 22209
+ 24017 51
+ 1 24068
+ 24034 51
+ 5 24070
= 24071 8
= 24070 1
+ 51 24016
+ 24006 24074
+ 580 246
+ 580 1
+ 51 24077
= 24076 24078
+ 22673 8
+ 22673 1
+ 5 24081
= 24080 24082
all 24083
spec 34 24006 2531
spec 24084 51 24085
spec 24079 24016 24086
+ 24016 51
+ 24006 24088
+ 24033 51
+ 580 24090
= 24091 24077
= 24090 1
+ 51 24015
+ 24006 24094
spec 24079 24015 24086
+ 24015 51
+ 24006 24097
+ 24032 51
+ 580 24099
= 24100 24077
= 24099 1
+ 51 24007
+ 24006 24103
spec 24079 24007 24086
+ 24007 51
+ 24006 24106
+ 581 51
+ 580 24108
= 24109 24077
+ 581 1
+ 1 581
= 24111 24112
spec 15 24007 2531
spec 24113 51 24114
refl 24107
law 24116
subst 24110 24106 24103 24115 24117
+ 24032 1
+ 580 24111
= 24119 24120
+ 22673 5
+ 24122 1
= 24123 24080
all 24124
spec 23 24006 2531
spec 24125 24007 24126
spec 24121 51 24127
subst 24102 24107 24104 24118 24128
subst 24102 24104 24094 24105 24129
refl 24098
law 24131
subst 24101 24097 24094 24130 24132
+ 24033 1
+ 580 24119
= 24134 24135
spec 24125 24015 24126
spec 24136 51 24137
subst 24093 24098 24095 24133 24138
subst 24093 24095 24074 24096 24139
refl 24089
law 24141
subst 24092 24088 24074 24140 24142
+ 24034 1
+ 580 24134
= 24144 24145
spec 24125 24016 24126
spec 24146 51 24147
subst 24073 24089 24075 24143 24148
subst 24073 24075 24065 24087 24149
refl 24069
law 24151
subst 24072 24068 24065 24150 24152
+ 24035 1
+ 5 24144
= 24154 24155
spec 22 24017 20795
spec 24156 51 24157
subst 24064 24069 24066 24153 24158
subst 24064 24066 24056 24067 24159
refl 24060
law 24161
subst 24063 24059 24056 24160 24162
+ 24036 1
+ 5 24154
= 24164 24165
spec 22 24018 20795
spec 24166 51 24167
subst 24055 24060 24057 24163 24168
subst 24055 24057 24047 24058 24169
refl 24051
law 24171
subst 24054 24050 24047 24170 24172
+ 24037 1
+ 5 24164
= 24174 24175
spec 22 24019 20795
spec 24176 51 24177
subst 24046 24051 24048 24173 24178
subst 24046 24048 24021 24049 24179
refl 24042
law 24181
subst 24045 24041 24021 24180 24182
+ 24038 1
+ 51 24174
= 24184 24185
spec 6652 24020 6653
spec 24186 51 24187
subst 24040 24042 24022 24183 24188
s 24021
= 1 24039
+ 24021 0
s 24192
+ 24038 0
s 24194
= 24195 208
add0 24021
law 24197
refl 24193
law 24199
subst 24196 24192 24021 24198 24200
addS 24021 0
law 24202
subst 24040 24193 24190 24201 24203
refl 24031
law 24205
subst 24191 24031 24190 24204 24206
= 24028 208
= 24027 1
+ 1 24006
+ 1 24210
+ 51 24211
* 246 24212
+ 5 580
+ 5 24214
+ 51 24215
* 5972 24216
= 24217 1
+ 1 24016
+ 24212 24219
+ 5 24033
+ 24216 24221
= 24222 1
+ 24211 24219
+ 51 24224
+ 24215 24221
+ 51 24226
= 24227 246
= 24226 1
+ 24210 24219
+ 1 24230
+ 24214 24221
+ 5 24232
= 24233 8
= 24232 1
+ 24006 24219
+ 1 24236
+ 580 24221
+ 5 24238
= 24239 8
+ 580 8
+ 5 24077
= 24241 24242
spec 24084 1 24085
spec 24243 24016 24244
refl 24237
law 24246
subst 24240 24236 24018 24245 24247
+ 24214 1
= 24249 24242
spec 22 24006 20795
spec 24250 24219 24251
subst 24235 24237 24019 24248 24252
refl 24231
law 24254
subst 24234 24230 24019 24253 24255
+ 24215 1
+ 5 24249
= 24257 24258
spec 22 24210 20795
spec 24259 24219 24260
subst 24229 24231 24020 24256 24261
refl 24225
law 24263
subst 24228 24224 24020 24262 24264
+ 24216 1
+ 51 24257
= 24266 24267
spec 6652 24211 6653
spec 24268 24219 24269
subst 24223 24225 24021 24265 24270
* 51 24212
* 1 24212
+ 24272 24273
* 51 24216
* 5 24216
+ 24275 24276
= 24277 1
+ 24212 24273
+ 24216 24276
= 24280 24266
= 24276 1
* 1 24211
+ 52 24283
* 5 24215
+ 20845 24285
= 24286 1
+ 1 24283
+ 5 24285
= 24289 8
= 24285 1
* 1 24210
+ 24006 24292
* 5 24214
+ 580 24294
= 24295 24077
* 5 8
+ 580 59
= 24297 24298
spec 73 1 20898
spec 24299 24006 24300
refl 24293
law 24302
subst 24296 24292 24015 24301 24303
spec 24299 24210 24300
subst 24291 24293 24016 24304 24305
refl 24288
law 24307
subst 24290 24283 24016 24306 24308
+ 1 24285
= 24286 24310
refl 24284
law 24312
subst 24311 52 1 20906 24313
subst 24287 24288 24219 24309 24314
spec 20913 24211 20914
subst 24282 24284 24219 24315 24316
refl 24279
law 24318
subst 24281 24273 24219 24317 24319
+ 1 24276
= 24277 24321
= 24275 1
* 51 24211
+ 22826 24324
* 51 24215
+ 22826 24326
= 24327 1
+ 51 24324
+ 51 24326
= 24330 246
= 24326 1
* 51 24210
+ 55 24333
* 51 24214
+ 369 24335
= 24336 1
+ 1 24333
+ 5 24335
= 24339 8
= 24335 1
* 51 24006
+ 55 24342
* 51 580
+ 369 24344
= 24345 1
+ 1 24342
+ 5 24344
= 24348 8
spec 56 24006 2531
refl 24347
law 24351
subst 24349 24342 24006 24350 24352
+ 1 24344
= 24345 24354
refl 24343
law 24356
subst 24355 55 1 21340 24357
subst 24346 24347 24210 24353 24358
spec 22176 1 22177
spec 22175 24006 24360
subst 24341 24343 24210 24359 24361
refl 24338
law 24363
subst 24340 24333 24210 24362 24364
+ 1 24335
= 24336 24366
refl 24334
law 24368
subst 24367 55 1 21340 24369
subst 24337 24338 24211 24365 24370
spec 22175 24210 24360
subst 24332 24334 24211 24371 24372
refl 24329
law 24374
subst 24331 24324 24211 24373 24375
+ 1 24326
= 24327 24377
refl 24325
law 24379
subst 24378 22826 51 22841 24380
subst 24328 24329 24212 24376 24381
spec 22848 24211 22849
subst 24323 24325 24212 24382 24383
refl 24274
law 24385
subst 24322 24272 24212 24384 24386
subst 24278 24279 24220 24320 24387
spec 5976 1 5977
spec 5975 24212 24389
subst 24218 24274 24220 24388 24390
subst 24218 24220 24021 24271 24391
* 246 24023
* 5972 24026
= 24394 5973
= 24026 1
* 246 246
* 5972 5972
= 24398 1
+ 246 24210
spec 6651 24210 23279
* 1 246
+ 22846 24402
* 51 5972
* 5 5972
+ 24404 24405
= 24406 1
+ 246 24402
+ 5972 24405
= 24409 6649
= 24405 1
+ 52 24006
+ 20845 580
+ 1 580
= 24413 24414
refl 24412
law 24416
subst 24415 52 1 20906 24417
spec 20913 1 20914
subst 24411 24412 24210 24418 24419
refl 24408
law 24421
subst 24410 24402 24210 24420 24422
+ 1 24405
= 24406 24424
= 24404 1
+ 22826 369
= 24427 1
+ 51 55
+ 51 369
= 24430 246
refl 24429
law 24432
subst 24431 55 1 21340 24433
+ 1 369
= 24427 24435
refl 22847
law 24437
subst 24436 22826 51 22841 24438
subst 24428 24429 246 24434 24439
spec 22848 1 22849
subst 24426 22847 246 24440 24441
refl 24403
law 24443
subst 24425 22846 246 24442 24444
subst 24407 24408 24400 24423 24445
spec 5975 246 24389
subst 24399 24403 24400 24446 24447
subst 24399 24400 24212 24401 24448
* 246 208
* 5972 6
= 24451 5973
refl 24450
law 24453
subst 24452 208 246 23302 24454
* 1 6
= 24026 24456
refl 24023
law 24458
subst 24457 208 246 23302 24459
subst 24396 24450 24397 24455 24460
subst 24396 24397 24212 24449 24461
refl 24393
law 24463
subst 24395 24023 24212 24462 24464
* 1 24026
= 24027 24466
refl 24024
law 24468
subst 24467 208 246 23302 24469
subst 24209 24393 24213 24465 24470
subst 24209 24213 24021 24392 24471
refl 24025
law 24473
subst 24208 24024 24021 24472 24474
subst 24030 24190 24031 24207 24475
subst 24030 24031 24022 24189 24476
subst 24029 24025 24022 24477 24474
+ 51 246
+ 51 24210
* 24479 24480
+ 51 5972
+ 51 24214
* 24482 24483
= 24484 1
+ 1 24219
+ 51 24486
+ 24480 24487
+ 5 24221
+ 51 24489
+ 24483 24490
= 24491 1
+ 24210 24487
+ 51 24493
+ 24214 24490
+ 51 24495
= 24496 246
= 24495 1
+ 24006 24487
+ 1 24499
+ 580 24490
+ 5 24501
= 24502 8
= 24501 1
+ 24006 24486
+ 51 24505
+ 580 24489
+ 51 24507
= 24508 246
= 24507 1
spec 24243 24219 24244
subst 24510 24237 24019 24248 24511
refl 24506
law 24513
subst 24509 24505 24019 24512 24514
spec 24079 24486 24086
subst 24504 24506 24047 24515 24516
refl 24500
law 24518
subst 24503 24499 24047 24517 24519
spec 24250 24487 24251
subst 24498 24500 24048 24520 24521
subst 24498 24048 24021 24049 24522
refl 24494
law 24524
subst 24497 24493 24021 24523 24525
+ 24483 1
+ 51 24249
= 24527 24528
spec 6652 24210 6653
spec 24529 24487 24530
subst 24492 24494 24022 24526 24531
* 51 24480
* 246 24480
+ 24533 24534
* 51 24483
* 5972 24483
+ 24536 24537
= 24538 1
+ 24480 24534
+ 24483 24537
= 24541 24527
= 24537 1
+ 1 24015
+ 24480 24544
+ 5 24032
+ 24483 24546
= 24547 1
+ 24210 24544
+ 51 24549
+ 24214 24546
+ 51 24551
= 24552 246
= 24551 1
+ 24006 24544
+ 1 24555
+ 580 24546
+ 5 24557
= 24558 8
spec 24243 24015 24244
refl 24556
law 24561
subst 24559 24555 24219 24560 24562
spec 24250 24544 24251
subst 24554 24556 24486 24563 24564
refl 24550
law 24566
subst 24553 24549 24486 24565 24567
spec 24529 24544 24530
subst 24548 24550 24487 24568 24569
* 1 24480
+ 24533 24571
* 5 24483
+ 24536 24573
= 24574 1
+ 24480 24571
+ 24483 24573
= 24577 24527
= 24573 1
+ 52 24292
+ 20845 24294
= 24581 1
+ 1 24292
+ 5 24294
= 24584 8
refl 24583
law 24586
subst 24585 24292 24015 24301 24587
+ 1 24294
= 24581 24589
refl 24580
law 24591
subst 24590 52 1 20906 24592
subst 24582 24583 24544 24588 24593
spec 20913 24210 20914
subst 24579 24580 24544 24594 24595
refl 24576
law 24597
subst 24578 24571 24544 24596 24598
+ 1 24573
= 24574 24600
= 24536 1
+ 22826 24333
+ 22826 24335
= 24604 1
+ 51 24333
+ 51 24335
= 24607 246
refl 24606
law 24609
subst 24608 24333 24210 24362 24610
= 24604 24366
refl 24603
law 24613
subst 24612 22826 51 22841 24614
subst 24605 24606 24480 24611 24615
spec 22848 24210 22849
subst 24602 24603 24480 24616 24617
refl 24572
law 24619
subst 24601 24533 24480 24618 24620
subst 24575 24576 24545 24599 24621
spec 5975 24480 24389
subst 24543 24572 24545 24622 24623
subst 24543 24545 24487 24570 24624
refl 24540
law 24626
subst 24542 24534 24487 24625 24627
+ 1 24537
= 24538 24629
refl 24535
law 24631
subst 24630 24533 24480 24618 24632
subst 24539 24540 24488 24628 24633
* 24482 1
+ 55 5973
= 24635 24636
spec 5976 246 5977
spec 24637 24480 24638
subst 24485 24535 24488 24634 24639
subst 24485 24488 24022 24532 24640
* 208 1
s 24642
* 24479 24643
* 24482 24012
= 24645 24635
= 24012 1
+ 24210 51
+ 24214 51
= 24649 1
+ 51 24006
+ 1 24651
spec 22207 24006 22209
+ 24006 51
+ 1 24654
+ 580 51
+ 5 24656
= 24657 8
= 24077 24414
spec 15 24006 2531
spec 24659 51 24660
refl 24655
law 24662
subst 24658 24654 24651 24661 24663
spec 24250 51 24251
subst 24650 24655 24652 24664 24665
subst 24650 24652 24480 24653 24666
s 24210
= 1 24649
+ 24210 0
s 24670
+ 24214 0
s 24672
= 24673 208
add0 24210
law 24675
refl 24671
law 24677
subst 24674 24670 24210 24676 24678
addS 24210 0
law 24680
subst 24650 24671 24668 24679 24681
refl 24648
law 24683
subst 24669 24648 24668 24682 24684
= 24012 208
= 24011 1
* 246 1
* 5972 5
= 24689 1
+ 55 24006
+ 369 580
= 24692 24414
refl 24691
law 24694
subst 24693 55 1 21340 24695
spec 5975 1 24389
subst 24690 24691 24210 24696 24697
= 24011 64
refl 24642
law 24700
subst 24699 208 246 23302 24701
subst 24687 24688 24210 24698 24702
refl 24643
law 24704
subst 24686 24642 24210 24703 24705
subst 24647 24668 24648 24685 24706
subst 24647 24648 24480 24667 24707
refl 24644
law 24709
subst 24646 24643 24480 24708 24710
* 1 24012
= 24013 24712
s 208
= 17649 1
+ 246 51
+ 5972 51
= 24717 1
+ 51 23283
+ 51 23257
= 24720 246
refl 24719
law 24722
subst 24721 23283 246 23285 24723
spec 6651 51 23279
subst 24718 24719 24479 24724 24725
s 246
= 1 24717
+ 246 0
s 24729
+ 5972 0
s 24731
= 24732 208
add0 246
law 24734
refl 24730
law 24736
subst 24733 24729 246 24735 24737
addS 246 0
law 24739
subst 24718 24730 24727 24738 24740
refl 24716
law 24742
subst 24728 24716 24727 24741 24743
= 17649 208
refl 24714
law 24746
subst 24745 208 246 23302 24747
subst 24715 24727 24716 24744 24748
subst 24715 24716 24479 24726 24749
* 24714 24643
refl 24751
law 24752
subst 24713 24714 24479 24750 24753
subst 24014 24644 24481 24711 24754
subst 24014 24481 24022 24641 24755
subst 24014 24022 24025 24478 24756
subst 24009 208 5 24010 24757
mp 24002 24003 24758
intro 24759
mp 23999 2531 24760
intro 24761
gen 24762
mp 211 23993 24763
intro 24764
dne 24765
intro 24766
gen 24767
mp 588 23991 24768
intro 24769
= 8 332
imp 24771 89
all 24772
imp 24773 89
imp 24774 275
imp 250 24775
all 24776
imp 24777 569
imp 24778 89
imp 24779 89
imp 250 24780
imp 24781 89
imp 24782 89
all 24783
imp 24784 89
imp 577 24785
all 24786
imp 1452 275
imp 250 24788
all 24789
imp 24790 215
imp 24791 89
imp 24792 89
imp 250 24793
imp 24794 89
imp 24795 89
all 24796
imp 24797 89
ind 577
= 59 183
imp 24800 89
all 24801
imp 24802 89
imp 1452 24803
imp 250 24804
all 24805
imp 117 89
imp 24806 24807
imp 24808 89
imp 24809 89
imp 330 24810
imp 24811 89
spec 24796 208 2531
mp 330 2531 23226
= 246 0
imp 24815 89
all 24816
imp 24817 89
spec 196 0 2531
spec 10249 1 10250
spec 10248 0 24820
mp 250 24821 2531
mp 1452 24822 2531
mp 24818 24819 24823
intro 24824
dne 24825
intro 24826
intro 24827
gen 24828
mp 24806 2531 24829
mp 117 24830 19485
intro 24831
mp 24809 24814 24832
intro 24833
mp 24812 24813 24834
intro 24835
mp 24798 24799 24836
= 8 770
imp 24838 89
all 24839
imp 24840 89
imp 24841 275
imp 250 24842
all 24843
imp 844 89
imp 24844 24845
imp 24846 89
imp 24847 89
imp 250 24848
imp 24849 89
imp 24850 89
all 24851
imp 24852 89
* 5 183
= 246 24854
imp 24855 89
all 24856
imp 24857 89
* 17 332
= 59 24859
imp 24860 89
all 24861
imp 24862 89
imp 24774 24863
imp 250 24864
all 24865
= 128 24854
imp 24867 89
all 24868
imp 24869 89
imp 24870 89
imp 24866 24871
imp 24872 89
imp 24873 89
imp 24858 24874
imp 24875 89
spec 24851 24456 2531
spec 544 1 2531
spec 543 6 24878
mp 250 24879 2531
spec 330 5 2531
mp 10613 24880 24881
mp 24858 2531 24882
= 1 183
imp 24884 89
= 70 163
imp 24886 89
all 24887
imp 24888 89
imp 287 24889
spec 556 5 8554
spec 24890 183 24891
imp 604 300
imp 250 24893
spec 24894 1 2531
mp 250 24895 2531
spec 559 17 9469
spec 224 183 20200
mp 24774 24898 2531
mp 24885 24899 2531
mp 336 24897 24900
mp 565 24896 24901
mp 275 24892 24902
mp 24863 2531 24903
intro 24904
= 64 24854
spec 24861 5 2531
= 8750 24859
subst 7851 1 183 2531 7855
* 1 332
= 337 24910
spec 66 183 2531
spec 24911 5 24912
subst 24908 183 1 24909 24913
mp 24906 24907 24914
intro 24915
mp 24863 2531 24916
intro 24917
mp 24885 24905 24918
intro 24919
dne 24920
intro 24921
intro 24922
gen 24923
mp 24866 2531 24924
= 8 24854
imp 24926 89
all 24927
imp 24928 89
spec 18639 1 18640
spec 20347 24456 24930
mp 136 24931 2531
spec 256 1 2531
spec 255 6 24933
mp 10613 24934 24881
mp 24929 24932 24935
mp 24870 24925 24936
intro 24937
mp 24873 24883 24938
intro 24939
mp 24876 24877 24940
intro 24941
intro 24942
mp 136 2531 2531
intro 24944
intro 24945
mp 570 2531 24946
intro 24947
dne 24948
mp 136 24943 24949
intro 24950
mp 568 2531 2531
intro 24952
intro 24953
mp 570 2531 24954
intro 24955
dne 24956
mp 568 24951 24957
intro 24958
mp 571 2531 2531
intro 24960
intro 24961
mp 573 2531 24962
intro 24963
dne 24964
mp 571 24959 24965
intro 24966
mp 573 2531 18792
intro 24968
dne 24969
mp 250 24967 24970
intro 24971
mp 574 24972 2531
mp 24853 2531 24973
intro 24974
gen 24975
mp 576 2531 24976
intro 24977
dne 24978
intro 24979
gen 24980
mp 24787 24837 24981
gen 24982
mp 579 24770 24983
intro 24984
+ 5985 1
= 24986 23257
imp 24987 89
all 24988
imp 24989 89
= 6612 18
imp 24991 89
all 24992
imp 24993 89
imp 24994 20345
all 24995
spec 181 5 2531
spec 24996 1 24997
spec 179 51 24998
= 184 23257
imp 25000 89
all 25001
imp 25002 89
= 24986 183
imp 25004 89
all 25005
imp 25006 89
+ 5990 1
= 25008 332
imp 25009 89
all 25010
imp 25011 89
= 25008 5
imp 25013 89
all 25014
imp 25015 89
imp 4407 25016
imp 25012 25017
+ 11012 1
= 25019 17
imp 25020 89
all 25021
imp 25022 89
= 25019 5
imp 25024 89
all 25025
imp 25026 89
imp 123 25027
imp 25023 25028
all 25029
spec 140 23257 2531
spec 25030 6 25031
spec 25018 23283 25032
= 23257 6
imp 23260 25016
spec 125 23257 2531
spec 25035 6 25036
refl 6
law 25038
subst 24884 6 5972 23272 25039
subst 23260 5972 6 25040 23258
mp 25034 25037 25041
mp 25007 25033 25042
= 7 23257
imp 25044 89
all 25045
imp 25046 89
imp 201 4407
imp 10309 25048
spec 4420 208 4421
spec 25049 23283 25050
mp 188 25051 2531
= 208 23283
imp 23282 201
spec 125 208 2531
spec 25054 23283 25055
subst 23286 23283 246 23285 23300
subst 23282 246 23283 25057 23302
mp 25053 25056 25058
mp 25047 25052 25059
mp 25003 25043 25060
mp 24990 24999 25061
intro 25062
gen 25063
gen 25064
mp 561 24985 25065
intro 25066
= 1520 589
imp 25068 89
all 25069
imp 25070 89
* 127 64
= 25072 69
spec 25069 64 2531
* 142 9056
= 25075 1
* 546 5
* 1518 17
= 25078 8750
refl 25077
law 25080
subst 25079 546 17 2531 25081
= 1 25078
spec 9245 5 9246
subst 25083 25077 25072 25084 25081
subst 25076 25077 69 25082 25085
mp 25073 25074 25086
intro 25087
mp 25071 2531 25088
intro 25089
gen 25090
mp 549 2531 25091
intro 25092
dne 25093
intro 25094
gen 25095
gen 25096
gen 25097
mp 558 25067 25098
intro 25099
+ 22826 1
= 25101 69
imp 25102 89
all 25103
imp 25104 89
= 246 22826
imp 25106 89
all 25107
imp 25108 89
= 25101 5
imp 25110 89
all 25111
imp 25112 89
imp 25113 250
imp 25109 25114
spec 10249 22826 10250
spec 25115 59 25116
= 51 22826
= 51 1
imp 25119 250
spec 125 51 2531
spec 25120 22826 25121
= 1 22826
refl 22826
law 25124
subst 25123 22826 51 22841 25125
mp 25118 25122 25126
mp 25109 25117 25127
= 25101 163
imp 25129 89
all 25130
imp 25131 89
imp 250 25132
imp 706 25133
= 20406 1518
imp 25135 89
all 25136
imp 25137 89
imp 123 25138
imp 600 25139
all 25140
spec 20421 5 20422
spec 25141 51 25142
spec 25134 1 25143
mp 537 25144 2531
mp 250 25145 2531
mp 25105 25128 25146
intro 25147
intro 25148
gen 25149
gen 25150
mp 545 25100 25151
intro 25152
imp 513 89
all 25154
= 19503 17
imp 25156 89
all 25157
imp 25158 89
imp 25159 89
imp 825 25160
imp 25161 89
imp 25162 89
all 25163
imp 25164 89
* 208 5
spec 349 25166 2531
spec 25165 17 25167
imp 833 89
all 25169
imp 25170 89
spec 25169 1 2531
imp 19510 833
* 617 1
+ 25174 5
= 25175 721
imp 25176 89
all 25177
imp 25178 89
imp 25179 89
imp 18507 25180
imp 25181 89
imp 25182 18858
all 25183
= 506 728
imp 25185 89
all 25186
imp 25187 89
imp 25188 89
imp 504 25189
imp 25190 89
= 728 515
imp 25192 89
all 25193
imp 25194 89
imp 25195 89
imp 504 25196
imp 25197 89
imp 25191 25198
all 25199
all 25200
spec 526 127 2531
spec 25201 17 25202
spec 25184 5 25203
spec 25173 1 25204
mp 513 25205 2531
mp 522 25172 25206
intro 25207
mp 25171 2531 25208
intro 25209
gen 25210
mp 25155 25168 25211
intro 25212
dne 25213
gen 25214
gen 25215
gen 25216
mp 533 25153 25217
intro 25218
mp 512 2531 19637
intro 25220
dne 25221
mp 504 2531 25222
mp 510 2531 2531
intro 25224
intro 25225
mp 512 2531 25226
intro 25227
dne 25228
spec 416 1 2531
= 1 19650
subst 25231 506 142 2531 19658
subst 4930 506 515 19659 25232
mp 516 25230 25233
intro 25234
mp 418 2531 25235
intro 25236
gen 25237
mp 509 25229 25238
intro 25239
dne 25240
mp 519 25223 25241
intro 25242
intro 25243
gen 25244
gen 25245
gen 25246
gen 25247
mp 527 25219 25248
intro 25249
s 384
s 25251
= 25252 376
imp 25253 89
all 25254
imp 25255 89
imp 25256 89
imp 374 25257
imp 25258 89
= 25252 393
imp 25260 89
all 25261
imp 25262 89
imp 25263 89
imp 391 25264
imp 25265 89
= 25252 414
imp 25267 89
all 25268
imp 25269 89
imp 25270 89
imp 412 25271
imp 25272 89
= 25252 429
imp 25274 89
all 25275
imp 25276 89
imp 25277 89
imp 427 25278
imp 25279 89
= 25252 447
imp 25281 89
all 25282
imp 25283 89
imp 25284 89
imp 445 25285
imp 25286 89
imp 25280 25287
imp 25273 25288
imp 479 25289
all 25290
all 25291
all 25292
imp 25266 89
imp 25293 25294
imp 25295 89
imp 25296 89
imp 25266 25297
imp 25298 89
imp 25299 89
imp 25259 25300
imp 25301 89
imp 25302 89
all 25303
imp 25304 89
spec 496 25252 2531
s 22826
= 246 25307
imp 25308 89
all 25309
imp 25310 89
* 1 25307
+ 25312 0
= 25252 25313
imp 25314 89
all 25315
imp 25316 89
imp 25317 89
imp 25311 25318
imp 25319 89
* 384 51
s 25321
= 385 25322
imp 25323 89
all 25324
imp 25325 89
* 1 25322
+ 25327 51
= 25252 25328
imp 25329 89
all 25330
imp 25331 89
imp 25332 89
imp 25326 25333
imp 25334 89
* 332 51
s 25336
= 184 25337
imp 25338 89
all 25339
imp 25340 89
* 1 25337
+ 25342 17
= 25252 25343
imp 25344 89
all 25345
imp 25346 89
imp 25347 89
imp 25341 25348
imp 25349 89
* 401 51
s 25351
= 7 25352
imp 25353 89
all 25354
imp 25355 89
* 1 25352
+ 25357 5
= 25252 25358
imp 25359 89
all 25360
imp 25361 89
imp 25362 89
imp 25356 25363
imp 25364 89
* 439 51
s 25366
= 438 25367
imp 25368 89
all 25369
imp 25370 89
* 1 25367
+ 25372 18
= 25252 25373
imp 25374 89
all 25375
imp 25376 89
imp 25377 89
imp 25371 25378
imp 25379 89
imp 25365 25380
imp 25350 25381
imp 479 25382
all 25383
all 25384
all 25385
imp 25335 89
imp 25386 25387
imp 25388 89
imp 25389 89
imp 25335 25390
imp 25391 89
imp 25392 89
imp 25320 25393
imp 25394 89
spec 25303 51 2531
+ 51 51
= 25397 25307
spec 25309 51 2531
= 1 25307
= 25307 1
= 1 25397
= 25397 1
+ 51 0
s 25404
= 25405 208
add0 51
law 25407
refl 25405
law 25409
subst 25406 25404 51 25408 25410
addS 51 0
law 25412
subst 25403 25405 384 25411 25413
refl 25397
law 25415
subst 25402 25397 384 25414 25416
= 25307 208
refl 25307
law 25419
subst 25418 22826 51 22841 25420
subst 25401 384 25397 25417 25421
subst 25400 25307 25397 25422 25420
mp 25398 25399 25423
intro 25424
mp 25311 2531 25425
* 384 25307
+ 25427 0
= 25252 25428
spec 25315 384 2531
= 25252 1
+ 51 25397
+ 51 25432
= 1 25428
= 25428 1
+ 25433 0
add0 25433
law 25437
= 25428 23288
= 25427 1
* 25397 25397
= 25441 1
+ 25397 25397
+ 25397 1
= 25444 24479
spec 6652 51 6653
spec 25445 25397 25446
* 51 25397
+ 25448 25448
= 25449 1
+ 25397 25448
= 25451 25444
= 25448 1
+ 22826 22826
= 25454 1
+ 51 22826
= 25456 246
refl 25456
law 25458
subst 25457 22826 51 22841 25459
+ 1 22826
= 25454 25461
refl 25454
law 25463
subst 25462 22826 51 22841 25464
subst 25455 25456 25397 25460 25465
spec 22848 51 22849
subst 25453 25454 25397 25466 25467
refl 25451
law 25469
subst 25452 25448 25397 25468 25470
+ 1 25448
= 25449 25472
refl 25449
law 25474
subst 25473 25448 25397 25468 25475
subst 25450 25451 25443 25471 25476
* 25397 1
+ 55 55
= 25478 25479
spec 5976 51 5977
spec 25480 25397 25481
subst 25442 25449 25443 25477 25482
subst 25442 25443 25433 25447 25483
* 25397 25307
= 25485 25478
refl 25485
law 25487
subst 25486 25307 25397 25422 25488
= 25427 25312
refl 25427
law 25491
subst 25490 384 25397 25417 25492
subst 25440 25485 25441 25489 25493
subst 25440 25441 25433 25484 25494
refl 25428
law 25496
subst 25439 25427 25433 25495 25497
subst 25435 25436 25433 25438 25498
subst 25434 25428 25433 25499 25497
+ 25432 51
= 25501 1
+ 25397 51
+ 51 25503
= 25504 246
spec 25445 51 25446
refl 25504
law 25507
subst 25505 25503 25432 25506 25508
+ 25432 1
+ 51 25444
= 25510 25511
spec 6652 25397 6653
spec 25512 51 25513
subst 25502 25504 25433 25509 25514
s 25432
= 1 25501
+ 25432 0
s 25518
= 25519 208
add0 25432
law 25521
refl 25519
law 25523
subst 25520 25518 25432 25522 25524
addS 25432 0
law 25526
subst 25502 25519 25516 25525 25527
refl 25501
law 25529
subst 25517 25501 25516 25528 25530
= 25252 208
= 25251 1
s 25397
= 1 25503
= 25503 1
+ 25397 0
s 25537
= 25538 208
add0 25397
law 25540
refl 25538
law 25542
subst 25539 25537 25397 25541 25543
addS 25397 0
law 25545
subst 25536 25538 25534 25544 25546
refl 25503
law 25548
subst 25535 25503 25534 25547 25549
= 25251 208
refl 25251
law 25552
subst 25551 384 25397 25417 25553
subst 25533 25534 25503 25550 25554
subst 25533 25503 25432 25506 25555
refl 25252
law 25557
subst 25532 25251 25432 25556 25558
subst 25431 25516 25501 25531 25559
subst 25431 25501 25433 25515 25560
subst 25431 25433 25428 25500 25561
mp 25429 25430 25562
intro 25563
mp 25317 25426 25564
intro 25565
mp 25320 2531 25566
+ 384 51
= 25568 25322
spec 25324 51 2531
= 25568 1
= 1 25322
= 25322 1
= 25322 208
= 25321 1
* 25397 51
= 25576 1
spec 25480 51 25481
subst 25577 25454 25397 25466 25578
= 25321 52
refl 25321
law 25581
subst 25580 384 25397 25417 25582
subst 25575 25576 25397 25579 25583
refl 25322
law 25585
subst 25574 25321 25397 25584 25586
subst 25573 25534 25503 25550 25587
subst 25573 25503 25432 25506 25588
subst 25572 25322 25432 25589 25586
= 25568 23283
refl 25568
law 25592
subst 25591 384 25397 25417 25593
subst 25571 25503 25432 25506 25594
subst 25571 25432 25322 25590 25595
mp 25569 25570 25596
intro 25597
mp 25326 2531 25598
* 51 25322
+ 25600 51
= 25252 25601
spec 25330 51 2531
= 1 25601
= 25601 1
= 25601 23283
= 25600 1
* 51 25432
= 25608 1
+ 22826 25448
= 25610 1
+ 51 25448
= 25612 246
refl 25612
law 25614
subst 25613 25448 25397 25468 25615
= 25610 25472
refl 25610
law 25618
subst 25617 22826 51 22841 25619
subst 25611 25612 25432 25616 25620
spec 22848 25397 22849
subst 25609 25610 25432 25621 25622
= 25600 55
refl 25600
law 25625
subst 25624 25322 25432 25589 25626
subst 25607 25608 25432 25623 25627
refl 25601
law 25629
subst 25606 25600 25432 25628 25630
subst 25605 25501 25433 25515 25631
subst 25604 25601 25433 25632 25630
subst 25431 25433 25601 25633 25561
mp 25602 25603 25634
intro 25635
mp 25332 25599 25636
intro 25637
mp 25335 2531 25638
= 402 332
imp 25640 89
all 25641
imp 25642 89
spec 196 183 2531
= 15328 51
imp 25645 89
all 25646
imp 25647 89
imp 250 15501
imp 25648 25649
spec 15514 51 15516
spec 25650 183 25651
mp 479 25652 2531
mp 10240 25653 20426
mp 25643 25644 25654
intro 25655
dne 25656
intro 25657
intro 25658
intro 25659
gen 25660
gen 25661
gen 25662
mp 25386 2531 25663
mp 25335 25664 25638
intro 25665
mp 25389 25639 25666
intro 25667
mp 25392 25567 25668
intro 25669
mp 25395 25396 25670
intro 25671
mp 25305 25306 25672
intro 25673
mp 498 25250 25674
intro 25675
imp 406 25289
all 25677
all 25678
all 25679
imp 25259 89
imp 25680 25681
imp 25682 89
imp 25683 89
imp 25266 25684
imp 25685 89
imp 25686 89
imp 25259 25687
imp 25688 89
imp 25689 89
all 25690
imp 25691 89
spec 473 25252 2531
imp 406 25382
all 25694
all 25695
all 25696
imp 25320 89
imp 25697 25698
imp 25699 89
imp 25700 89
imp 25335 25701
imp 25702 89
imp 25703 89
imp 25320 25704
imp 25705 89
spec 25690 51 2531
= 2 332
imp 25708 89
all 25709
imp 25710 89
= 15328 0
imp 25712 89
all 25713
imp 25714 89
imp 112 15501
imp 25715 25716
spec 15514 0 15516
spec 25717 183 25718
mp 406 25719 2531
spec 112 183 2531
mp 25711 25720 25721
mp 25643 25644 25722
intro 25723
dne 25724
intro 25725
intro 25726
intro 25727
gen 25728
gen 25729
gen 25730
mp 25697 2531 25731
mp 25320 25732 25566
intro 25733
mp 25700 25639 25734
intro 25735
mp 25703 25567 25736
intro 25737
mp 25706 25707 25738
intro 25739
mp 25692 25693 25740
intro 25741
mp 475 25676 25742
intro 25743
imp 9743 89
all 25745
imp 25746 89
imp 9756 89
all 25748
imp 25749 89
= 7 183
imp 25751 89
all 25752
imp 25753 89
+ 10325 5
= 25755 142
imp 25756 89
all 25757
imp 25758 89
imp 25759 89
imp 25754 25760
imp 25761 89
imp 25762 89
all 25763
spec 349 1 2531
spec 348 17 25765
+ 4661 1
= 25767 288
imp 25768 89
imp 9468 25769
imp 25770 89
imp 25771 89
all 25772
imp 25773 89
imp 25774 89
all 25775
imp 25776 89
+ 777 1
= 25778 721
imp 25779 89
imp 22438 25780
imp 25781 89
imp 25782 89
all 25783
imp 25784 89
imp 25785 89
all 25786
imp 25787 89
spec 25786 1 2531
imp 795 25757
imp 25790 89
spec 25772 5 2531
mp 25756 19850 2531
intro 25793
mp 25791 25792 25794
intro 25795
mp 25774 25789 25796
intro 25797
mp 25788 2531 25798
intro 25799
gen 25800
mp 25758 2531 25801
intro 25802
dne 25803
intro 25804
mp 25759 2531 2531
intro 25806
intro 25807
mp 25761 2531 25808
intro 25809
dne 25810
mp 25759 25805 25811
intro 25812
mp 25754 2531 2531
intro 25814
intro 25815
mp 25761 2531 25816
intro 25817
dne 25818
mp 25754 25813 25819
intro 25820
mp 25762 25821 2531
mp 25777 2531 25822
intro 25823
gen 25824
mp 25764 25766 25825
intro 25826
dne 25827
subst 25750 208 5 24010 25828
mp 25747 2531 25829
intro 25830
gen 25831
mp 211 23993 25832
intro 25833
dne 25834
intro 25835
gen 25836
gen 25837
mp 368 25744 25838
intro 25839
= 338 183
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
imp 336 25845
imp 25846 89
imp 25847 89
all 25848
imp 25849 89
imp 348 25850
all 25851
= 25755 0
imp 25853 89
all 25854
imp 25855 89
imp 25856 89
imp 25754 25857
imp 25858 89
imp 25859 89
all 25860
imp 25861 89
ind 348
+ 58 0
= 25864 0
imp 25865 89
all 25866
imp 25867 89
imp 25868 89
imp 330 25869
imp 25870 89
spec 25860 0 2531
* 208 0
+ 25873 0
= 25874 0
spec 25866 0 2531
* 6 0
+ 25877 0
= 25878 1
mul0 208
law 25880
add0 25873
law 25882
subst 25879 25873 0 25881 25883
mp 25875 25876 25884
intro 25885
mp 25868 24814 25886
intro 25887
mp 25871 25872 25888
intro 25889
mp 25862 25863 25890
+ 780 5
= 25892 332
imp 25893 89
all 25894
imp 25895 89
imp 25896 89
imp 9468 25897
imp 25898 89
imp 25899 89
all 25900
imp 25901 89
mp 342 2531 2531
intro 25903
intro 25904
mp 344 2531 25905
intro 25906
dne 25907
+ 19688 5
= 25909 770
imp 25910 89
all 25911
imp 25912 89
imp 25913 89
imp 22438 25914
imp 25915 89
imp 25916 89
all 25917
imp 25918 89
= 6 332
imp 25920 89
+ 15515 1
= 25922 770
imp 25923 89
all 25924
imp 25925 89
+ 780 183
= 25927 332
imp 25928 89
all 25929
imp 25930 89
imp 25931 89
imp 25926 25932
imp 25933 89
spec 25917 6 2531
imp 23256 89
= 402 5
imp 25937 89
all 25938
imp 25939 89
imp 25936 25940
imp 4407 25941
spec 225 6 2531
spec 25942 332 25943
mp 18826 25944 2531
mp 25921 25945 2531
mp 25926 2531 25946
+ 337 6
= 25948 183
spec 25929 1 2531
+ 777 183
= 25951 1
s 338
s 19680
= 25954 208
refl 25953
law 25956
subst 25955 338 17 2531 25957
addS 337 5
law 25959
subst 25952 25953 183 25958 25960
mp 25949 25950 25961
intro 25962
mp 25931 25947 25963
intro 25964
mp 25934 25935 25965
intro 25966
mp 25919 2531 25967
intro 25968
+ 780 0
= 25970 332
imp 25971 89
all 25972
imp 25973 89
imp 25974 89
imp 10244 25975
imp 25976 89
spec 25917 0 2531
spec 330 127 2531
mp 10244 2531 25979
* 332 208
+ 25981 0
= 25982 183
spec 25972 208 2531
+ 20098 0
= 25985 1
+ 337 332
= 19943 1
+ 64 1
+ 64 183
= 25989 25990
= 1 770
subst 24884 6 332 2531 25039
refl 332
law 25994
subst 25992 332 6 25993 25995
+ 58 6
refl 25997
law 25998
subst 25991 6 332 25996 25999
subst 25988 25948 183 25961 26000
mulS 332 1
law 26002
add0 25981
law 26004
subst 25986 25981 25987 26003 26005
subst 25986 25987 183 26001 26006
mp 25983 25984 26007
intro 26008
mp 25974 25980 26009
intro 26010
mp 25977 25978 26011
intro 26012
mp 25919 2531 26013
intro 26014
mp 25921 25969 26015
intro 26016
dne 26017
mp 25919 2531 26018
intro 26019
gen 26020
mp 341 25908 26021
intro 26022
dne 26023
intro 26024
mp 344 2531 19834
intro 26026
dne 26027
mp 336 26025 26028
mp 25902 2531 26029
intro 26030
gen 26031
mp 347 2531 26032
intro 26033
dne 26034
intro 26035
gen 26036
mp 25852 25891 26037
gen 26038
mp 350 25840 26039
intro 26040
gen 10619
mp 331 26041 26042
intro 26043
spec 213 1 2531
mp 207 26045 10593
intro 26046
gen 26047
mp 326 26044 26048
intro 26049
imp 300 1925
imp 1462 26051
spec 278 5 2531
spec 26052 1 26053
mp 312 2531 2531
intro 26055
intro 26056
mp 314 8562 26057
intro 26058
dne 26059
spec 311 5 26060
mp 283 2531 2531
intro 26062
intro 26063
mp 308 2531 26064
intro 26065
dne 26066
mp 283 26061 26067
mp 287 2531 2531
intro 26069
intro 26070
mp 305 14502 26071
intro 26072
dne 26073
mp 287 26068 26074
mp 261 26054 26075
mp 296 14509 8547
mp 300 26077 8568
mp 275 26076 26078
intro 26079
intro 26080
gen 26081
gen 26082
gen 26083
gen 26084
mp 324 26050 26085
intro 26086
imp 207 136
imp 1462 26088
spec 264 5 2531
spec 26089 1 26090
mp 261 26091 2531
mp 207 26092 2531
mp 123 19695 26093
spec 264 1 2531
spec 263 5 26095
mp 275 26096 2531
mp 8803 26097 2531
mp 219 26094 26098
mp 119 2531 26099
intro 26100
subst 119 0 5 9059 2531
intro 26102
= 48 17
imp 26104 89
all 26105
imp 26106 89
spec 270 5 2531
subst 300 1 0 2531 2531
mp 26107 26108 26109
mp 1853 26103 26110
subst 7851 1 5 26111 7855
mp 119 2531 26112
intro 26113
mp 207 26101 26114
intro 26115
dne 26116
mp 119 2531 26117
intro 26118
subst 1925 0 1 10591 2531
intro 26120
spec 270 1 2531
subst 275 5 0 2531 2531
mp 269 26122 26123
mp 206 26121 26124
mp 119 2531 26125
intro 26126
mp 8803 26119 26127
intro 26128
dne 26129
intro 26130
intro 26131
gen 26132
gen 26133
mp 279 26087 26134
intro 26135
spec 49 1 2531
= 1 9988
refl 48
law 26139
subst 26138 48 5 2531 26140
subst 1925 48 0 26137 26141
mp 1853 2531 26142
intro 26143
gen 26144
mp 268 2531 26145
intro 26146
dne 26147
intro 26148
gen 26149
mp 271 26136 26150
intro 26151
= 9736 17
imp 26153 89
all 26154
imp 26155 89
= 128 163
imp 26157 89
all 26158
imp 26159 89
= 143 161
imp 26161 89
all 26162
imp 26163 89
= 162 5
imp 26165 89
all 26166
imp 26167 89
imp 26168 844
imp 26164 26169
spec 18639 70 18640
spec 26170 5 26171
= 143 1518
imp 26173 89
all 26174
imp 26175 89
imp 250 26176
spec 256 17 2531
spec 26177 1 26178
mp 250 26179 10527
mp 26160 26172 26180
imp 13224 26168
spec 125 70 2531
spec 26182 5 26183
mp 258 26184 2531
mp 26156 26181 26185
intro 26186
= 163 546
subst 26188 1 0 2531 8759
subst 13224 7939 0 7954 26189
subst 1925 70 0 26190 13237
mp 1853 2531 26191
intro 26192
mp 207 26187 26193
mp 132 2531 26194
intro 26195
gen 26196
mp 260 2531 26197
intro 26198
dne 26199
intro 26200
intro 26201
gen 26202
gen 26203
mp 265 26152 26204
intro 26205
+ 7937 1
= 26207 69
imp 26208 89
all 26209
imp 26210 89
= 25 7937
imp 26212 89
all 26213
imp 26214 89
= 128 7664
imp 26216 89
all 26217
imp 26218 89
+ 7664 1
= 26220 5
imp 26221 89
all 26222
imp 26223 89
imp 26224 136
imp 26219 26225
spec 20348 20845 20349
spec 26226 59 26227
= 5 20845
spec 20203 20845 20204
= 1 7937
refl 20845
law 26232
subst 26231 20845 5 20870 26233
mp 26229 26230 26234
mp 26215 26228 26235
= 26220 163
imp 26237 89
all 26238
imp 26239 89
imp 250 26240
imp 9362 26241
= 162 1518
imp 26243 89
all 26244
imp 26245 89
imp 123 26246
imp 20395 26247
all 26248
= 9837 163
imp 26250 89
all 26251
imp 26252 89
imp 123 26253
imp 10292 26254
all 26255
all 26256
spec 172 5 2531
spec 26257 5 26258
spec 26249 51 26259
spec 26242 1 26260
mp 9358 26261 9376
mp 250 26262 2531
mp 26211 26236 26263
intro 26264
gen 26265
gen 26266
mp 257 26206 26267
intro 26268
imp 132 89
= 236 235
= 235 9092
imp 26272 9521
imp 23231 26273
= 9092 236
imp 26275 1924
imp 20345 26276
all 26277
spec 241 5 2531
spec 26278 17 26279
spec 26274 1 26280
imp 24845 604
spec 221 17 2531
spec 26282 5 26283
mp 26270 26284 2531
mp 611 26281 26285
* 127 6
= 1 26287
refl 235
law 26289
subst 26288 235 236 2531 26290
mp 26271 26286 26291
subst 1854 5 17 26292 4802
mp 37 2531 26293
intro 26294
= 9092 235
imp 26296 14663
imp 147 26297
* 142 208
= 26299 236
imp 26300 10059
imp 14170 26301
all 26302
spec 241 17 2531
spec 26303 5 26304
spec 26298 1 26305
mp 132 26306 2531
mp 237 26307 2531
mp 37 2531 26308
intro 26309
mp 26270 26295 26310
intro 26311
dne 26312
intro 26313
gen 26314
gen 26315
gen 26316
mp 245 26269 26317
intro 26318
= 24456 0
= 142 143
= 1 5167
refl 5995
law 26323
subst 26322 5995 127 7761 26324
subst 26321 0 1 10591 26325
subst 2480 128 17 2531 26326
intro 26327
= 25989 0
= 21444 0
imp 26330 206
spec 233 64 2531
spec 26331 1 26332
+ 9056 5
= 26334 1
= 1 24854
mulS 1 5
law 26337
refl 24456
law 26339
subst 26336 24456 25989 26338 26340
subst 26335 24456 0 2531 26341
mp 26329 26333 26342
mp 206 26328 26343
intro 26344
+ 26287 24456
+ 26287 0
= 26346 26347
+ 1 24854
= 26349 23288
= 24854 0
imp 26350 26351
+ 1 24859
= 26353 13
= 24859 5
imp 26354 26355
all 26356
spec 46 24456 2531
spec 26357 0 26358
spec 26352 26287 26359
* 142 183
+ 26361 24854
= 26362 1
* 128 6
* 6611 183
= 26365 1
* 17 6
* 127 183
= 26368 1
+ 26361 0
= 1 26370
add0 26287
law 26372
refl 26347
law 26374
subst 26371 26347 26287 26373 26375
= 1 26361
refl 26287
law 26378
subst 26377 26287 26367 2531 26379
subst 26369 26287 26347 26376 26380
* 1 183
= 26365 26382
refl 26364
law 26384
subst 26383 128 17 2531 26385
subst 26366 26367 26347 26381 26386
+ 8851 127
+ 64 26388
+ 1 26389
= 1 26365
* 5986 5972
+ 5 142
* 26393 5950
= 26394 1
+ 1 64
+ 26396 26388
+ 23521 1
+ 5 21444
= 26398 26399
spec 22 64 20795
spec 26400 26388 26401
* 1 5972
* 127 5972
+ 26403 26404
* 5 5950
* 142 5950
+ 26406 26407
= 26408 1
+ 26396 26404
+ 23521 26407
= 26411 26398
= 26407 1
+ 127 8851
spec 11094 8851 11095
+ 7664 163
+ 7657 161
= 26417 1
+ 127 163
+ 142 161
= 26420 143
refl 26419
law 26422
subst 26421 163 8851 9139 26423
= 26417 23800
refl 26416
law 26426
subst 26425 7664 127 7773 26427
subst 26418 26419 26414 26424 26428
* 142 246
+ 7657 1520
= 26430 26431
spec 23588 51 23589
spec 26432 5 26433
subst 26413 26416 26414 26429 26434
subst 26413 26414 26388 26415 26435
refl 26410
law 26437
subst 26412 26404 26388 26436 26438
+ 1 26407
= 26408 26440
= 26406 1
+ 52 64
+ 20845 9056
+ 1 9056
= 26444 26445
refl 26443
law 26447
subst 26446 52 1 20906 26448
spec 20913 5 20914
subst 26442 26443 26396 26449 26450
refl 26405
law 26452
subst 26441 26403 26396 26451 26453
subst 26409 26410 26397 26439 26454
* 26393 1
+ 59 1520
= 26456 26457
spec 79 127 20924
spec 26458 5972 26459
subst 26395 26405 26397 26455 26460
subst 26395 26397 26390 26402 26461
* 5986 6
* 26393 183
= 26464 26456
refl 26463
law 26466
subst 26465 6 5972 23272 26467
spec 11094 1 11095
subst 26383 128 5986 26469 26385
subst 26366 26463 26392 26468 26470
subst 26366 26392 26390 26462 26471
subst 26391 26364 26390 26472 26385
+ 26388 26396
+ 2042 142
+ 26475 23521
= 26476 1
+ 64 127
+ 1 26478
+ 8851 26479
+ 9056 142
+ 5 26481
+ 2042 26482
= 26483 1
+ 8851 26478
+ 1 26485
+ 2042 26481
+ 5 26487
= 26488 8
+ 2042 21444
+ 9056 22707
= 26490 26491
spec 23692 64 23693
spec 26492 127 26493
refl 26486
law 26495
subst 26489 26485 26389 26494 26496
spec 23692 1 23693
spec 22709 26478 26498
subst 26484 26486 26390 26497 26499
+ 127 26396
+ 8851 26501
+ 142 23521
+ 2042 26503
= 26504 22707
= 26503 1
+ 127 64
+ 1 26507
+ 142 9056
+ 5 26509
= 26510 8
spec 11094 64 11095
refl 26508
law 26513
subst 26511 26507 26478 26512 26514
spec 6592 64 21220
subst 26506 26508 26479 26515 26516
refl 26502
law 26518
subst 26505 26501 26479 26517 26519
+ 26475 1
+ 2042 143
= 26521 26522
+ 8809 5
+ 26524 1
= 26525 23689
all 26526
spec 23 8851 2531
spec 26527 127 26528
spec 26523 26396 26529
subst 26477 26502 26480 26520 26530
subst 26477 26480 26390 26500 26531
+ 26388 24456
+ 26475 24854
= 26534 26521
= 24854 1
= 24854 59
subst 26537 6 5972 23272 26340
subst 26536 26403 26396 26451 26538
refl 26533
law 26540
subst 26535 24456 26396 26539 26541
= 26362 26349
= 26361 1
= 26361 1520
subst 26545 6 5972 23272 26379
subst 26544 26404 26388 26436 26546
refl 26346
law 26548
subst 26543 26287 26388 26547 26549
subst 26363 26533 26474 26542 26550
subst 26363 26474 26390 26532 26551
subst 26363 26390 26364 26473 26552
subst 26363 26364 26347 26387 26553
mp 26348 26360 26554
mp 26320 26345 26555
mp 14663 2531 26556
intro 26557
gen 26558
mp 131 2531 26559
intro 26560
dne 26561
intro 26562
intro 26563
gen 26564
gen 26565
gen 26566
mp 242 26319 26567
intro 26568
+ 5 208
= 26570 0
= 208 0
imp 26571 26572
imp 232 26573
all 26574
= 23288 0
imp 26576 10569
ind 232
mp 26577 26578 10585
= 9 0
nz 8
law 26581
= 437 1
+ 17 6
= 1 26584
addS 5 1
law 26586
refl 26570
law 26588
subst 26585 26570 9 26587 26589
subst 26583 26570 0 2531 26590
mp 26580 26582 26591
intro 26592
dne 26593
intro 26594
intro 26595
gen 26596
mp 26575 26579 26597
gen 26598
mp 234 26569 26599
intro 26600
spec 4420 1 4421
spec 9482 5 26602
spec 19216 1 19217
mp 123 26604 2531
mp 202 26605 2531
mp 201 26603 26606
mp 219 26607 2531
mp 18874 18875 26608
intro 26609
dne 26610
intro 26611
intro 26612
gen 26613
gen 26614
mp 230 26601 26615
intro 26616
mp 207 26045 2531
= 771 127
imp 26619 89
all 26620
imp 26621 89
spec 26620 1 2531
+ 770 5
= 26624 1
= 1 148
refl 150
law 26627
subst 26626 150 17 2531 26628
subst 1834 17 150 26629 7705
= 26624 143
+ 51 5986
+ 127 208
+ 142 6
= 1 26634
= 26634 1
+ 142 5972
= 26637 1
+ 51 6611
= 26639 246
refl 6588
law 26641
subst 26640 128 5986 26469 26642
spec 11655 1 11661
subst 26638 6588 26632 26643 26644
= 26634 143
refl 26633
law 26647
subst 26646 208 246 23302 26648
subst 26636 6587 26632 26645 26649
subst 26635 26633 26632 26650 26648
+ 11007 5
= 26652 1
+ 11007 1
= 26654 11654
spec 6652 127 6653
spec 26655 1 26656
subst 26653 6588 26632 26643 26657
= 26624 13
refl 874
law 26660
subst 26659 332 5952 11743 26661
subst 26625 6647 26632 26658 26662
subst 26625 26632 26633 26651 26663
subst 26631 208 5 24010 26664
subst 26625 150 17 26630 26665
mp 9477 26623 26666
intro 26667
mp 26622 2531 26668
intro 26669
gen 26670
mp 211 26618 26671
intro 26672
dne 26673
mp 9480 2531 26674
intro 26675
= 127 128
= 1 5995
refl 5993
law 26679
subst 26678 5993 17 5999 26680
subst 26677 0 1 10591 26681
subst 5129 25 5 2531 26682
mp 37 2531 26683
intro 26684
dne 26685
mp 9480 2531 26686
intro 26687
mp 207 26676 26688
intro 26689
dne 26690
mp 9480 2531 26691
intro 26692
gen 26693
mp 122 2531 26694
intro 26695
dne 26696
intro 26697
intro 26698
gen 26699
gen 26700
mp 226 26617 26701
intro 26702
imp 201 89
= 8 183
imp 26705 89
all 26706
imp 26707 89
imp 26704 26708
all 26709
imp 221 26710
all 26711
imp 112 89
imp 26713 1452
all 26714
ind 221
mp 112 2531 10522
intro 26717
dne 26718
intro 26719
gen 26720
mp 26715 26716 26721
spec 190 1 2531
spec 189 17 26723
spec 26282 1 2531
imp 844 10272
spec 190 17 2531
spec 26726 1 26727
mp 136 26728 2531
subst 4417 208 5 24010 26729
mp 9480 2531 26730
intro 26731
mp 569 26725 26732
mp 565 26724 26733
subst 24841 208 5 24010 26734
mp 9385 2531 26735
intro 26736
gen 26737
mp 211 26618 26738
intro 26739
dne 26740
mp 26708 2531 26741
intro 26742
spec 112 6 2531
subst 24774 0 1 10591 26744
mp 26708 2531 26745
intro 26746
mp 207 26743 26747
intro 26748
dne 26749
intro 26750
gen 26751
intro 26752
gen 26753
mp 26712 26722 26754
mp 222 26703 26755
intro 26756
imp 26572 89
= 6 208
imp 26759 89
all 26760
imp 26761 89
imp 26758 26762
imp 213 26763
all 26764
imp 10569 89
= 0 208
imp 26767 89
all 26768
imp 26769 89
imp 26766 26770
ind 213
mp 10569 2531 3366
intro 26773
dne 26774
intro 26775
mp 26771 26772 26776
= 208 208
spec 26760 1 2531
refl 208
law 26780
mp 26778 26779 26781
intro 26782
intro 26783
intro 26784
gen 26785
mp 26765 26777 26786
mp 214 26757 26787
intro 26788
mp 201 26603 2531
spec 125 1 2531
spec 124 5 26791
subst 1854 5 1 2531 4802
mp 7851 26792 26793
mp 219 26790 26794
mp 18874 18875 26795
intro 26796
intro 26797
gen 26798
gen 26799
mp 205 26789 26800
intro 26801
nz 1
law 26803
= 26570 7949
+ 1 6
= 26806 23288
= 6 0
imp 26807 26808
+ 1 183
= 26810 13
= 183 5
imp 26811 26812
all 26813
spec 46 208 2531
spec 26814 0 26815
spec 26809 5 26816
= 26584 1
= 1 5993
refl 7949
law 26820
subst 26819 7949 5 7951 26821
subst 23241 5 7949 26822 2531
+ 17 5972
= 26824 1
+ 17 246
= 26826 23250
spec 21061 51 21062
spec 26827 1 26828
subst 26825 6650 23238 23248 26829
= 26584 25
subst 26831 208 246 23302 26589
subst 26818 22206 23238 26830 26832
subst 26818 23238 7 23277 26833
subst 26818 7 7949 26823 26834
mp 26805 26817 26835
mp 26572 26804 26836
mp 89 2531 26837
intro 26838
gen 26839
mp 194 2531 26840
intro 26841
dne 26842
intro 26843
gen 26844
mp 197 26802 26845
intro 26846
spec 10307 1 2531
+ 332 5
= 26849 208
= 1 150
refl 25
law 26852
subst 26851 25 5 2531 26853
subst 1854 5 25 26854 4802
= 26849 1
+ 51 42
s 25
= 1 15363
= 15363 1
+ 42 51
+ 7944 51
= 26862 1
+ 1 5950
spec 22207 17 22209
+ 1 5985
+ 5 5990
= 26867 8
refl 26866
law 26869
subst 26868 5985 5950 5989 26870
+ 7944 1
= 26872 12111
spec 22 17 20795
spec 26873 51 26874
subst 26863 26866 26864 26871 26875
subst 26863 26864 26857 26865 26876
s 42
= 1 26862
+ 42 0
s 26880
+ 7944 0
s 26882
= 26883 208
add0 42
law 26885
refl 26881
law 26887
subst 26884 26880 42 26886 26888
addS 42 0
law 26890
subst 26863 26881 26878 26889 26891
refl 26861
law 26893
subst 26879 26861 26878 26892 26894
= 15363 208
refl 26858
law 26897
subst 26896 25 42 13712 26898
subst 26860 26878 26861 26895 26899
subst 26860 26861 26857 26877 26900
subst 26859 26858 26857 26901 26898
+ 5952 5
= 26903 1
+ 51 150
= 26905 246
refl 23250
law 26907
subst 26906 25 42 13712 26908
spec 6648 1 6654
subst 26904 23250 26857 26909 26910
= 26849 13
refl 184
law 26913
subst 26912 183 5950 6009 26914
subst 26856 23249 26857 26911 26915
subst 26856 26857 26858 26902 26916
subst 26850 25 5 26855 26917
mp 185 26848 26918
intro 26919
mp 10309 2531 26920
intro 26921
gen 26922
mp 122 2531 26923
intro 26924
dne 26925
intro 26926
gen 26927
gen 26928
mp 191 26847 26929
intro 26930
spec 145 1 2531
+ 128 5
= 26933 18
= 6612 128
= 6611 127
imp 26935 26936
= 18342 8
= 18341 5
imp 26938 26939
all 26940
spec 40 128 2531
spec 26941 17 26942
spec 26937 5 26943
+ 6611 17
= 26945 1
+ 1 7944
+ 148 5
= 1 26948
= 26948 1
+ 13955 5
= 26951 1
+ 5 5986
spec 32 127 21077
+ 17 6611
= 26955 25
refl 12111
law 26957
subst 26956 128 5986 26469 26958
+ 13955 1
+ 17 143
= 26960 26961
spec 20759 127 20760
spec 26962 1 26963
subst 26952 12111 26953 26959 26964
subst 26952 26953 26947 26954 26965
= 26948 13
refl 174
law 26968
subst 26967 150 7944 13980 26969
subst 26950 26872 26947 26966 26970
subst 26949 174 26947 26971 26969
+ 5986 5
+ 26393 17
= 26974 1
+ 1 150
+ 5 148
= 26977 8
refl 26976
law 26979
subst 26978 150 7944 13980 26980
+ 26393 1
= 26982 6591
spec 22 127 20795
spec 26983 5 26984
subst 26975 26976 26947 26981 26985
= 26945 42
refl 26933
law 26988
subst 26987 128 5986 26469 26989
subst 26946 26973 26947 26986 26990
subst 26946 26947 174 26972 26991
subst 26946 174 18 2531 26992
mp 26934 26944 26993
mp 129 26932 26994
intro 26995
mp 147 2531 26996
intro 26997
gen 26998
mp 177 2531 26999
intro 27000
dne 27001
intro 27002
gen 27003
gen 27004
gen 27005
mp 182 26931 27006
intro 27007
+ 6862 1
= 27009 161
imp 27010 89
all 27011
imp 27012 89
+ 10844 1
= 27014 6862
imp 27015 89
all 27016
imp 27017 89
+ 8851 1520
+ 6862 27019
= 27020 161
spec 27016 27019 2531
+ 2042 64
+ 10844 27023
= 27024 8754
= 1 20651
refl 688
law 27027
subst 27026 688 142 2531 27028
subst 4875 142 688 27029 4999
* 20651 5
+ 2042 27031
+ 10844 27032
* 20651 1
= 27033 27034
= 1 6611
refl 128
law 27037
subst 27036 128 17 2531 27038
subst 1834 17 128 27039 7705
= 27033 1
+ 8851 8809
+ 6315 27042
+ 64 27043
* 688 128
* 20651 6611
= 1 27046
= 27046 1
+ 5 288
* 27049 5986
+ 17 721
* 27051 26393
= 27052 1
+ 64 8851
+ 6315 8809
+ 27054 27055
+ 9056 2042
+ 5228 8819
+ 27057 27058
= 27059 1
+ 8851 27055
+ 64 27061
+ 2042 27058
+ 9056 27063
= 27064 21444
+ 2042 7408
+ 5228 22707
= 27066 27067
spec 23692 6315 23693
spec 27068 8809 27069
refl 27062
law 27071
subst 27065 27061 27043 27070 27072
+ 27057 1
= 27074 26491
spec 21554 8851 21555
spec 27075 27055 27076
subst 27060 27062 27044 27073 27077
* 5 5986
* 288 5986
+ 27079 27080
* 17 26393
* 721 26393
+ 27082 27083
= 27084 1
+ 27054 27080
+ 27057 27083
= 27087 27074
= 27083 1
+ 1487 6862
+ 6190 10844
= 27091 1
+ 6315 6862
+ 5228 10844
= 27094 7408
spec 7416 127 7417
refl 27093
law 27097
subst 27095 6862 8809 27096 27098
+ 1 10844
= 27091 27100
refl 27090
law 27102
subst 27101 1487 6315 7418 27103
subst 27092 27093 27055 27099 27104
spec 11971 127 12146
subst 27089 27090 27055 27105 27106
refl 27086
law 27108
subst 27088 27080 27055 27107 27109
+ 1 27083
= 27084 27111
= 27082 1
+ 59 8851
+ 69 2042
= 27115 23543
refl 27114
law 27117
subst 27116 59 64 22763 27118
spec 20861 1 20862
spec 72 127 27120
subst 27113 27114 27054 27119 27121
refl 27081
law 27123
subst 27112 27079 27054 27122 27124
subst 27085 27086 27056 27110 27125
* 27051 1
+ 70 2632
= 27127 27128
* 150 1
+ 546 59
= 27130 27131
all 27132
spec 80 5 2531
spec 27133 288 27134
spec 27129 5986 27135
subst 27053 27081 27056 27126 27136
subst 27053 27056 27044 27078 27137
* 27049 128
* 27051 6611
= 27140 27127
refl 27139
law 27142
subst 27141 128 5986 26469 27143
* 1 6611
= 27046 27145
spec 13779 5 13780
refl 27045
law 27148
subst 27146 688 27049 27147 27149
subst 27048 27139 27050 27144 27150
subst 27048 27050 27044 27138 27151
subst 27047 27045 27044 27152 27149
+ 6315 8851
+ 64 27154
+ 8809 27155
+ 5228 2042
+ 9056 27157
+ 8819 27158
= 27159 1
+ 8809 27154
+ 64 27161
+ 8819 27157
+ 9056 27163
= 27164 21444
= 27163 1
+ 8809 8851
+ 6315 27167
+ 8819 2042
+ 5228 27169
= 27170 7408
+ 1 8819
= 11890 27172
spec 15 8809 2531
spec 27173 8851 27174
refl 27168
law 27176
subst 27171 27167 27042 27175 27177
+ 8819 7408
+ 5228 11890
= 27179 27180
+ 8924 8
+ 8924 1
+ 5 27183
= 27182 27184
all 27185
spec 34 8809 2531
spec 27186 6315 27187
spec 27181 8851 27188
subst 27166 27168 27043 27178 27189
refl 27162
law 27191
subst 27165 27161 27043 27190 27192
+ 8819 21444
+ 9056 11890
= 27194 27195
spec 27186 64 27187
spec 27196 27154 27197
subst 27160 27162 27044 27193 27198
* 688 1
+ 8851 27200
+ 8809 27201
+ 8819 27032
= 27203 11890
= 27032 1
+ 64 6315
+ 8851 27206
+ 9056 5228
+ 2042 27208
= 27209 1
+ 8851 6315
+ 64 27211
+ 2042 5228
+ 9056 27213
= 27214 21444
spec 23544 6315 23545
refl 27212
law 27217
subst 27215 27211 27154 27216 27218
spec 26492 6315 26493
subst 27210 27212 27155 27219 27220
= 27032 22707
= 27031 1
* 27049 1
* 27051 5
= 27225 1
+ 59 1487
+ 69 6190
= 27228 1
+ 64 1487
+ 9056 6190
= 27231 21444
refl 27230
law 27233
subst 27232 1487 6315 7418 27234
= 27228 14399
refl 27227
law 27237
subst 27236 59 64 22763 27238
subst 27229 27230 27206 27235 27239
spec 27129 1 27135
subst 27226 27227 27206 27240 27241
= 27031 64
refl 27200
law 27244
subst 27243 688 27049 27147 27245
subst 27223 27224 27206 27242 27246
refl 27201
law 27248
subst 27222 27200 27206 27247 27249
subst 27205 27207 27155 27221 27250
refl 27202
law 27252
subst 27204 27201 27155 27251 27253
+ 1 27032
= 27033 27255
+ 6862 27201
refl 27257
law 27258
subst 27256 6862 8809 27096 27259
subst 27041 27202 27156 27254 27260
subst 27041 27156 27044 27199 27261
subst 27041 27044 27045 27153 27262
subst 27035 128 17 27040 27263
subst 27025 688 142 27030 27264
mp 27021 27022 27265
intro 27266
mp 27018 2531 27267
intro 27268
gen 27269
mp 131 2531 27270
intro 27271
dne 27272
mp 27013 2531 27273
intro 27274
gen 27275
mp 146 2531 27276
intro 27277
dne 27278
intro 27279
intro 27280
gen 27281
gen 27282
gen 27283
gen 27284
mp 173 27008 27285
intro 27286
+ 6782 1
= 27288 148
imp 27289 89
all 27290
imp 27291 89
+ 721 142
+ 27293 1
= 27294 6782
imp 27295 89
all 27296
imp 27297 89
+ 6782 8
= 27299 148
spec 27296 8 2531
+ 27293 18
= 27302 5986
+ 20651 1
= 27302 27304
= 27302 1
+ 5 11494
+ 1 27307
+ 688 128
+ 20651 6611
= 1 27310
= 27310 1
+ 27049 5986
+ 27051 26393
= 27314 1
+ 1 11494
+ 5 27316
spec 32 11494 21077
+ 288 5986
+ 5 27319
+ 721 26393
+ 17 27321
= 27322 25
= 27321 1
+ 1 6782
+ 5 27293
= 27326 8
spec 13779 127 13780
refl 27325
law 27329
subst 27327 6782 11494 27328 27330
+ 728 8
+ 5 5914
= 27332 27333
all 27334
spec 34 288 2531
spec 27335 1 27336
spec 13670 127 27337
subst 27324 27325 27316 27331 27338
refl 27320
law 27340
subst 27323 27319 27316 27339 27341
+ 27051 1
+ 17 10293
= 27343 27344
spec 20759 288 20760
spec 27345 5986 27346
subst 27315 27320 27317 27342 27347
subst 27315 27317 27308 27318 27348
+ 27049 128
+ 27051 6611
= 27351 27343
refl 27350
law 27353
subst 27352 128 5986 26469 27354
+ 1 6611
= 27310 27356
refl 27309
law 27358
subst 27357 688 27049 27147 27359
subst 27312 27350 27313 27355 27360
subst 27312 27313 27308 27349 27361
subst 27311 27309 27308 27362 27359
+ 11494 13
+ 11592 14099
= 27365 1
+ 1 27049
+ 127 27367
+ 5 27051
+ 142 27369
= 27370 1
+ 127 27049
+ 1 27372
+ 142 27051
+ 5 27374
= 27375 8
+ 142 25
= 27377 26961
spec 11659 5 11660
spec 27378 288 27379
refl 27373
law 27381
subst 27376 27372 27307 27380 27382
spec 6592 27049 21220
subst 27371 27373 27308 27383 27384
+ 288 13
+ 127 27386
+ 721 14099
+ 142 27388
= 27389 143
= 27388 1
+ 1 688
+ 5 20651
= 27393 8
refl 27392
law 27395
subst 27394 688 27049 27147 27396
spec 13670 5 27337
subst 27391 27392 27367 27397 27398
refl 27387
law 27400
subst 27390 27386 27367 27399 27401
+ 11592 1
+ 142 10293
= 27403 27404
spec 11677 288 11678
spec 27405 13 27406
subst 27366 27387 27368 27402 27407
subst 27366 27368 27308 27385 27408
+ 11494 8
+ 11592 18
= 27411 27403
refl 27410
law 27413
subst 27412 8 13 14121 27414
+ 1 18
= 27302 27416
refl 27299
law 27418
subst 27417 6782 11494 27328 27419
subst 27306 27410 27364 27415 27420
subst 27306 27364 27308 27409 27421
subst 27306 27308 27309 27363 27422
subst 27305 128 17 27040 27423
subst 27303 688 142 27030 27424
mp 27300 27301 27425
intro 27426
mp 27298 2531 27427
intro 27428
gen 27429
mp 131 2531 27430
intro 27431
dne 27432
mp 27292 2531 27433
intro 27434
gen 27435
mp 146 2531 27436
intro 27437
dne 27438
intro 27439
intro 27440
gen 27441
gen 27442
gen 27443
gen 27444
mp 160 27287 27445
intro 27446
= 6590 17
spec 10290 8 2531
+ 288 18
= 27450 1
= 27450 13
= 1 18341
subst 27453 6611 127 2531 18466
subst 9697 127 6611 27454 14865
+ 1 26393
+ 18341 5
= 1 27457
= 27457 1
+ 18643 5
= 27460 1
+ 5 10416
spec 32 142 21077
+ 17 688
= 27464 25
spec 11013 1 11014
refl 6591
law 27467
subst 27465 143 10416 27466 27468
+ 18643 1
+ 17 5170
= 27470 27471
spec 20759 142 20760
spec 27472 1 27473
subst 27461 6591 27462 27469 27474
subst 27461 27462 27456 27463 27475
= 27457 13
spec 11013 5 11014
refl 6612
law 27479
subst 27477 6611 26393 27478 27480
subst 27459 26982 27456 27476 27481
subst 27458 6612 27456 27482 27480
+ 142 13
+ 288 14099
= 27485 1
+ 5 18341
= 27487 8
refl 27356
law 27489
subst 27488 6611 26393 27478 27490
spec 13671 1 13672
spec 11658 5 27492
subst 27486 27356 27456 27491 27493
= 27450 5170
refl 6590
law 27496
subst 27495 8 13 14121 27497
subst 27451 27484 27456 27494 27498
subst 27451 27456 6612 27483 27499
subst 27452 6611 127 27455 27500
subst 27451 128 17 27040 27501
mp 27448 27449 27502
intro 27503
mp 10292 2531 27504
intro 27505
gen 27506
mp 131 2531 27507
intro 27508
dne 27509
mp 20345 2531 27510
intro 27511
gen 27512
mp 131 2531 27513
intro 27514
dne 27515
intro 27516
intro 27517
gen 27518
gen 27519
gen 27520
mp 141 27447 27521
intro 27522
= 7949 1
spec 121 0 2531
= 5993 1
subst 27526 5 1 2531 7951
mp 27524 27525 27527
intro 27528
intro 27529
gen 27530
gen 27531
mp 126 27523 27532
intro 27533
= 23283 208
spec 115 51 2531
= 1 6
subst 27537 208 246 23302 26781
subst 23287 246 208 27538 23285
mp 27535 27536 27539
intro 27540
gen 27541
mp 118 27534 27542
intro 27543
spec 110 1 2531
mp 3 27545 9985
intro 27546
gen 27547
mp 113 27544 27548
intro 27549
= 23288 1
spec 105 0 2531
mp 27551 27552 23292
intro 27553
gen 27554
mp 108 27550 27555
intro 27556
* 1 0
= 27558 0
spec 100 0 2531
mul0 1
law 27561
mp 27559 27560 27562
intro 27563
gen 27564
mp 103 27557 27565
intro 27566
spec 95 1 2531
mp 56 27568 21340
intro 27569
gen 27570
mp 98 27567 27571
intro 27572
spec 90 51 2531
mp 53 27574 20906
intro 27575
gen 27576
mp 93 27573 27577
intro 27578
* 69 208
* 17 236
= 27580 27581
imp 84 27582
all 27583
* 59 0
* 5 27558
= 27585 27586
ind 84
* 69 0
= 27589 1
= 7939 70
= 1 10571
refl 27558
law 27593
subst 27592 27558 0 27562 27594
refl 10571
law 27596
subst 27591 0 27558 27595 27597
= 1 7939
mul0 5
law 27600
subst 27599 10571 0 27601 27597
subst 3358 10571 27586 27598 27602
mul0 59
law 27604
subst 27590 0 27586 27603 27605
mp 27587 27588 27606
* 589 6
= 27608 1
+ 82 69
* 589 5
+ 27611 589
= 27612 1
+ 83 69
+ 23933 589
= 27615 1
+ 59 5
* 17 27617
+ 69 17
* 127 27619
= 27620 546
= 1 26367
mulS 5 1
law 27623
refl 236
law 27625
subst 27622 236 27617 27624 27626
refl 27618
law 27628
subst 27621 27617 236 27627 27629
= 1 27620
* 127 355
+ 23933 546
= 27632 27633
spec 21618 59 21619
spec 27634 5 27635
subst 27631 27618 27614 27636 27629
subst 27616 27618 27581 27630 27637
= 27612 23050
refl 27610
law 27640
subst 27639 82 83 2531 27641
subst 27613 27614 27581 27638 27642
mulS 69 1
law 27644
subst 27609 27610 27581 27643 27645
intro 27646
gen 27647
mp 27584 27607 27648
gen 27649
gen 27650
mp 87 27579 27651
intro 27652
* 11077 5
= 27654 1
* 1 18
* 5 11077
= 27657 1
+ 8750 64
+ 8851 9056
= 27660 1
+ 70 64
+ 163 9056
= 27663 9736
spec 66 1 2531
spec 65 5 27665
refl 27662
law 27667
subst 27664 64 59 27666 27668
= 27660 26445
spec 65 17 27665
refl 27659
law 27672
subst 27670 8750 70 27671 27673
subst 27661 27662 77 27669 27674
* 5 128
+ 8851 59
= 27676 27677
spec 73 17 20898
spec 27678 5 27679
subst 27658 27659 77 27675 27680
* 11077 1
* 1 11077
= 27682 27683
spec 66 18 2531
spec 27684 1 27685
subst 27655 27656 77 27681 27686
gen 27687
gen 27688
gen 27689
mp 81 27653 27690
intro 27691
* 17 26570
+ 69 235
= 27693 27694
imp 72 27695
all 27696
* 5 23288
+ 59 10571
= 27698 27699
ind 72
* 17 7949
= 27702 1
= 69 1
+ 59 0
+ 69 0
= 27706 355
refl 27705
law 27708
subst 27707 0 10571 27602 27709
= 1 27706
add0 59
law 27712
subst 27711 27705 59 27713 27709
subst 27704 27705 27699 27710 27714
= 27702 70
refl 27698
law 27717
subst 27716 23288 1 23292 27718
subst 27703 59 27699 27715 27719
mp 27700 27701 27720
* 127 26584
= 27722 1
* 17 9
* 127 437
= 27725 1
+ 68 17
+ 11079 127
= 27728 1
+ 71 17
+ 589 163
+ 27731 127
= 27732 1
+ 70 17
+ 69 27734
+ 163 127
+ 589 27736
= 27737 1878
mulS 17 1
law 27739
subst 26288 235 27734 27740 26290
refl 27735
law 27742
subst 27738 27734 235 27741 27743
+ 27731 1
+ 589 9736
= 27745 27746
+ 10040 1
+ 1909 8
= 27748 27749
all 27750
spec 23 69 2531
spec 27751 70 27752
spec 27747 17 27753
subst 27733 27735 27694 27744 27754
= 27728 5986
refl 27727
law 27757
subst 27756 68 71 2531 27758
subst 27729 27730 27694 27755 27759
mulS 17 8
law 27761
subst 27726 27727 27694 27760 27762
= 27722 546
refl 27693
law 27765
subst 27764 26570 9 26587 27766
subst 27723 27724 27694 27763 27767
intro 27768
gen 27769
mp 27697 27721 27770
gen 27771
gen 27772
mp 75 27692 27773
intro 27774
= 236 25166
imp 65 27776
all 27777
= 27558 48
ind 65
= 10571 1
subst 26138 48 0 26137 26140
subst 27781 0 48 27782 27562
mp 27779 27780 27783
= 26367 1
= 27619 1
+ 64 5
* 6 17
= 1 27788
spec 62 1 2531
spec 61 5 27790
refl 25166
law 27792
subst 27789 25166 27787 27791 27793
= 27619 42
refl 27617
law 27796
subst 27795 59 64 2531 27797
subst 27786 27787 25166 27794 27798
subst 27785 27617 25166 27799 27624
intro 27800
gen 27801
mp 27778 27784 27802
gen 27803
mp 67 27775 27804
intro 27805
* 6 208
+ 236 208
= 27807 27808
imp 61 27809
all 27810
+ 27558 0
= 25873 27812
ind 61
= 25877 1
+ 10571 0
= 1 27816
add0 27558
law 27818
refl 27812
law 27820
subst 27817 27812 27558 27819 27821
subst 3358 27558 27812 27822 27595
subst 27815 0 27812 27823 25881
mp 27813 27814 27824
* 183 6
= 27826 1
+ 10322 183
= 27828 1
+ 60 6
+ 69 5
+ 27831 183
= 27832 1
+ 60 5
s 27834
+ 27831 17
s 27836
= 27837 1
+ 27617 1
s 27839
+ 27619 5
s 27841
= 27842 1
+ 27617 208
+ 27619 6
= 27845 26806
refl 27844
law 27847
subst 27846 27617 236 27627 27848
= 1 27845
addS 27617 1
law 27851
subst 27850 27844 27840 27852 27848
subst 27843 27844 27808 27849 27853
= 27837 208
+ 27831 1
+ 355 5
= 27856 27857
+ 671 1
+ 1878 5
= 27859 27860
all 27861
spec 29 59 2531
spec 27862 1 27863
spec 27858 5 27864
refl 27835
law 27866
subst 27855 27834 27839 27865 27867
subst 27838 27840 27808 27854 27868
addS 60 5
law 27870
subst 27833 27835 27808 27869 27871
= 27828 26810
subst 27873 58 60 2531 25999
subst 27829 27830 27808 27872 27874
mulS 6 1
law 27876
subst 27827 25997 27808 27875 27877
intro 27878
gen 27879
mp 27811 27825 27880
gen 27881
mp 63 27806 27882
intro 27883
* 51 208
= 27885 208
imp 56 27886
all 27887
* 51 0
= 27889 0
ind 56
mul0 51
law 27892
mp 27890 27891 27893
* 51 6
= 27895 1
+ 55 51
+ 369 51
= 27898 1
+ 55 0
s 27900
+ 369 0
s 27902
= 27903 1
s 55
= 370 208
refl 27905
law 27907
subst 27906 55 1 2531 27908
= 27903 208
add0 55
law 27911
refl 27901
law 27913
subst 27910 27900 55 27912 27914
subst 27904 27905 208 27909 27915
addS 55 0
law 27917
subst 27899 27901 208 27916 27918
mulS 51 1
law 27920
subst 27896 27897 208 27919 27921
intro 27922
gen 27923
mp 27888 27894 27924
mp 57 27884 27925
intro 27926
= 20845 1
+ 27558 1
+ 10571 5
= 27930 1
= 27930 13
refl 27929
law 27933
subst 27932 27558 0 27562 27934
subst 27931 2 1 9985 27935
mulS 1 0
law 27937
subst 27928 27929 1 27936 27938
gen 27939
mp 54 27927 27940
intro 27941
* 0 208
= 27943 0
imp 49 27944
all 27945
* 0 0
= 27947 0
ind 49
mul0 0
law 27950
mp 27948 27949 27951
* 0 6
= 27953 1
+ 48 0
+ 9988 0
= 27956 1
add0 48
law 27958
subst 27957 48 0 2531 27959
mulS 0 1
law 27961
subst 27954 27955 0 27960 27962
intro 27963
gen 27964
mp 27946 27952 27965
mp 50 27942 27966
intro 27967
= 128 25
imp 27969 14663
= 143 8
imp 27971 10059
all 27972
spec 40 17 2531
spec 27973 5 27974
spec 27970 1 27975
= 150 1
spec 14 5 23284
subst 7945 13 8 27978 2531
subst 27977 42 8 27979 13712
mp 36 27976 27980
intro 27981
gen 27982
gen 27983
gen 27984
mp 47 27968 27985
intro 27986
+ 17 208
= 27988 26570
imp 27989 37
imp 38 27990
all 27991
= 7949 23288
imp 27993 119
ind 38
subst 27526 23288 1 23292 2531
subst 1925 7949 1 27996 26822
intro 27997
mp 27994 27995 27998
= 26858 9
inj 25 8
law 28001
+ 127 6
= 28003 1
subst 28004 26570 9 26587 2531
= 1 28003
addS 17 1
law 28007
refl 27988
law 28009
subst 28006 27988 26858 28008 28010
subst 26860 27988 9 28005 28011
mp 28000 28002 28012
mp 36 2531 28013
intro 28014
intro 28015
gen 28016
mp 27992 27999 28017
gen 28018
gen 28019
mp 41 27987 28020
intro 28021
+ 127 18
= 28023 1
+ 11077 5
= 28025 1
+ 14099 1
+ 11092 1
= 28028 21471
spec 20759 17 20760
spec 28029 1 28030
= 28025 13
spec 5987 5 5988
refl 19
law 28034
subst 28032 18 14099 28033 28035
subst 28026 28027 31 28031 28036
= 1 28025
+ 11077 1
= 28039 21470
spec 6614 5 6615
spec 28040 1 28041
subst 28038 19 20 28042 28035
subst 28024 19 31 28037 28043
gen 28044
gen 28045
gen 28046
mp 35 28022 28047
intro 28048
+ 17 13
+ 150 17
= 1 28051
spec 6614 1 6615
spec 20758 5 28053
refl 26
law 28055
subst 28052 26 28050 28054 28056
= 28023 128
refl 20
law 28059
subst 28058 8 13 14121 28060
subst 28024 28050 26 28057 28061
subst 28026 20 26 28062 28042
gen 28063
gen 28064
gen 28065
mp 30 28049 28066
intro 28067
+ 18 208
+ 17 26570
= 28069 28070
imp 21 28071
all 28072
+ 8 0
+ 5 23288
= 28074 28075
ind 21
+ 18 0
= 28078 1
= 18 25
= 1 7949
refl 23288
law 28082
subst 28081 23288 1 23292 28083
subst 28080 1 23288 28084 14936
add0 8
law 28086
subst 28079 8 28075 28085 28087
mp 28076 28077 28088
+ 11077 6
= 28090 1
s 19
s 28025
= 28093 1
s 20
s 28023
= 28096 1
+ 17 9
+ 127 437
= 28099 128
refl 28098
law 28101
subst 28100 9 26570 26590 28102
= 1 28099
addS 17 8
law 28105
subst 28104 28098 28095 28106 28102
subst 28097 28098 28070 28103 28107
= 28093 208
refl 28092
law 28110
subst 28109 19 20 2531 28111
subst 28094 28095 28070 28108 28112
addS 18 1
law 28114
subst 28091 28092 28070 28113 28115
intro 28116
gen 28117
mp 28073 28089 28118
gen 28119
gen 28120
mp 24 28068 28121
intro 28122
= 26570 23233
imp 14 28124
all 28125
= 23288 2
ind 14
= 1 14153
refl 2
law 28130
subst 28129 2 1 9985 28131
subst 27524 1 2 28132 23292
mp 28127 28128 28133
s 13
= 1 23236
spec 11 1 2531
spec 10 5 28137
subst 28136 23233 28135 28138 23304
= 437 208
refl 9
law 28141
subst 28140 8 13 2531 28142
subst 26583 28135 23233 28139 28143
subst 26818 9 23233 28144 26587
intro 28145
gen 28146
mp 28126 28134 28147
gen 28148
mp 16 28123 28149
intro 28150
+ 6 208
s 26570
= 28152 28153
imp 10 28154
all 28155
+ 208 0
= 28157 23289
ind 10
+ 6 0
= 28160 1
subst 26759 1 23288 28084 26781
add0 208
law 28163
subst 28161 208 23289 28162 28164
mp 28158 28159 28165
+ 183 6
= 28167 1
s 7
s 23239
= 28170 1
s 9
s 437
= 28173 208
refl 28172
law 28175
subst 28174 9 26570 26590 28176
= 28170 208
refl 28169
law 28179
subst 28178 7 9 2531 28180
subst 28171 28172 28153 28177 28181
addS 6 1
law 28183
subst 28168 28169 28153 28182 28184
intro 28185
gen 28186
mp 28156 28166 28187
gen 28188
mp 12 28151 28189
intro 28190
+ 0 208
= 28192 208
imp 3 28193
all 28194
+ 0 0
= 28196 0
ind 3
add0 0
law 28199
mp 28197 28198 28200
+ 0 6
= 28202 1
s 2
s 14153
= 28205 208
refl 28204
law 28207
subst 28206 2 1 2531 28208
addS 0 1
law 28210
subst 28203 28204 208 28209 28211
intro 28212
gen 28213
mp 28195 28201 28214
mp 4 28191 28215"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 1
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 6
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 3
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 7
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 2
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 9
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 14
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 1 result3
    (link Peanis.Theory.pa target part3.rest 6 result4
    (link Peanis.Theory.pa target part4.rest 3 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 7 result12
    (link Peanis.Theory.pa target part12.rest 2 result13
    (link Peanis.Theory.pa target part13.rest 9 result14
    (link Peanis.Theory.pa target part14.rest 14 result15
    (link Peanis.Theory.pa target part15.rest 4 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((∀ n7 : Nat, (((n2 * n7) = n0) → False)) → False) → (((((∀ n7 : Nat, (((n2 * n7) = n1) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n0) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n2) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ (Nat.succ n9)) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))) → False)) → False) → False)) → False))))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n4) → False)) → False) → (((((∀ n7 : Nat, (((n6 * n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((n7 * n8) = n4) → False)) → False) → (((∀ n8 : Nat, (((n7 * n8) = n5) → False)) → False) → ((∀ n8 : Nat, (((n7 * n8) = n6) → False)) → False)))) → False)) → False) → False)) → False) → (n3 = n6))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∃ n7 : Nat, ((n2 * n7) = n0)) ∧ ((∃ n7 : Nat, ((n2 * n7) = n1)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n0)) → ((∃ n8 : Nat, ((n7 * n8) = n1)) → (∃ n8 : Nat, ((n7 * n8) = n2))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n2)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n2) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n2) * n8))) + n3))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ (Nat.succ n9)) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n9))) * n8))) + (n10 + n11))))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5))))))))) → (((∃ n7 : Nat, ((n6 * n7) = n4)) ∧ ((∃ n7 : Nat, ((n6 * n7) = n5)) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, ((n7 * n8) = n4)) → ((∃ n8 : Nat, ((n7 * n8) = n5)) → (∃ n8 : Nat, ((n7 * n8) = n6))))))) → (n3 = n6))))))))))))) :=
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
