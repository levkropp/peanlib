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
+ 12 2
= 184 4
imp 185 8
all 186
imp 187 8
imp 183 188
imp 141 189
all 190
all 191
all 192"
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
= 780 218
imp 1036 89
all 1037
imp 1038 89
+ 223 112
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 1047 89
imp 310 1048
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
imp 1062 191
all 1063
= 780 235
imp 1065 89
all 1066
imp 1067 89
+ 240 112
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 338 1077
imp 1078 89
imp 1079 89
imp 248 1080
imp 1081 89
imp 1082 89
imp 231 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
= 1 51
imp 1091 1092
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
imp 1213 121
imp 1397 1478
v n10
= 251 1480
imp 1481 89
all 1482
imp 1483 89
imp 1484 306
all 1485
all 1486
all 1487
* 873 5
s 1489
= 677 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 127
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1488 1504
imp 1505 89
imp 1506 89
imp 248 1507
imp 1508 89
imp 1509 89
imp 231 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
s 1480
= 251 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 306
all 1524
all 1525
all 1526
* 1095 5
s 1528
= 780 1529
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
imp 1527 1543
imp 1544 89
imp 1545 89
imp 248 1546
imp 1547 89
imp 1548 89
imp 231 1549
imp 1550 89
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 108
imp 1518 1558
all 1559
hyp
spec 1476 17 1561
spec 1560 5 1562
spec 1479 1 1563
mp 1256 1564 1561
= 251 627
imp 1566 89
all 1567
imp 1568 89
imp 1569 306
all 1570
all 1571
all 1572
* 249 5
s 1574
= 677 1575
imp 1576 89
all 1577
imp 1578 89
* 1 1575
+ 1580 127
= 17 1581
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
imp 1579 1586
imp 1587 89
imp 1588 89
imp 1573 1589
imp 1590 89
imp 1591 89
imp 248 1592
imp 1593 89
imp 1594 89
imp 231 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
+ 17 51
+ 112 51
= 1605 1
+ 51 17
= 1 249
= 249 1
+ 1 112
= 113 1610
spec 15 17 1561
spec 1611 51 1612
= 1 1605
+ 17 0
s 1615
+ 112 0
s 1617
= 1618 193
add0 17
law 1620
refl 1616
law 1622
subst 1619 1615 17 1621 1623
addS 17 0
law 1625
subst 1606 1616 168 1624 1626
refl 1604
law 1628
subst 1614 1604 168 1627 1629
subst 1609 1604 1607 1613 1630
refl 168
law 1632
subst 1608 168 1607 1631 1633
subst 1606 1607 168 1634 1613
subst 1603 1604 168 1635 1561
mp 1325 1565 1636
intro 1637
intro 1638
gen 1639
gen 1640
gen 1641
intro 1642
= 17 0
imp 1644 89
= 112 193
imp 1646 89
all 1647
spec 198 17 1561
mp 1645 1649 1561
spec 1034 1 1561
spec 130 1 1561
+ 127 5
= 1653 1
= 1 112
= 1370 1106
imp 1656 89
all 1657
imp 1658 89
+ 1111 262
= 17 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1659 1665
imp 1666 89
imp 1667 89
imp 1103 1668
imp 1669 89
imp 1670 89
imp 248 1671
imp 1672 89
imp 1673 89
imp 231 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
+ 1143 1
= 1683 884
imp 1684 89
all 1685
imp 1686 89
+ 889 627
= 17 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1687 1693
imp 1694 89
imp 1695 89
imp 881 1696
imp 1697 89
imp 1698 89
imp 248 1699
imp 1700 89
imp 1701 89
imp 231 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
+ 873 1
= 1711 1270
imp 1712 89
all 1713
imp 1714 89
+ 1275 634
= 17 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1715 1721
imp 1722 89
imp 1723 89
imp 1268 1724
imp 1725 89
imp 1726 89
imp 248 1727
imp 1728 89
imp 1729 89
imp 231 1730
imp 1731 89
imp 1732 89
all 1733
imp 1734 89
imp 1735 89
all 1736
imp 1737 89
= 780 967
imp 1739 89
all 1740
imp 1741 89
+ 972 112
= 17 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1742 1748
imp 1749 89
imp 1750 89
imp 960 1751
imp 1752 89
imp 1753 89
imp 248 1754
imp 1755 89
imp 1756 89
imp 231 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
+ 5 127
= 1 1766
imp 1765 1767
imp 1738 1768
imp 1256 1769
= 1370 1490
imp 1771 89
all 1772
imp 1773 89
+ 1495 262
= 17 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1781 89
imp 1782 89
imp 1488 1783
imp 1784 89
imp 1785 89
imp 248 1786
imp 1787 89
imp 1788 89
imp 231 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
= 677 1529
imp 1798 89
all 1799
imp 1800 89
+ 1534 127
= 17 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 89
imp 1801 1807
imp 1808 89
imp 1809 89
imp 1527 1810
imp 1811 89
imp 1812 89
imp 248 1813
imp 1814 89
imp 1815 89
imp 231 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
s 1519
= 251 1825
imp 1826 89
all 1827
imp 1828 89
imp 1829 306
all 1830
all 1831
all 1832
s 1095
* 1834 5
s 1835
= 780 1836
imp 1837 89
all 1838
imp 1839 89
* 1 1836
+ 1841 112
= 17 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1840 1847
imp 1848 89
imp 1849 89
imp 1833 1850
imp 1851 89
imp 1852 89
imp 248 1853
imp 1854 89
imp 1855 89
imp 231 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 1465
imp 1824 1865
imp 1797 1866
all 1867
all 1868
spec 1471 5 1561
spec 1869 1 1870
spec 1469 112 1871
spec 1770 17 1872
mp 1031 1873 1561
= 1711 1575
imp 1875 89
all 1876
imp 1877 89
+ 1580 634
= 17 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1878 1884
imp 1885 89
imp 1886 89
imp 1573 1887
imp 1888 89
imp 1889 89
imp 248 1890
imp 1891 89
imp 1892 89
imp 231 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
subst 1901 127 6 1561 1561
mp 1710 1874 1902
= 1683 1575
imp 1904 89
all 1905
imp 1906 89
+ 1580 627
= 17 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1907 1913
imp 1914 89
imp 1915 89
imp 1573 1916
imp 1917 89
imp 1918 89
imp 248 1919
imp 1920 89
imp 1921 89
imp 231 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
s 6
= 678 193
refl 676
law 1933
subst 1932 127 6 1561 1934
subst 1930 676 1931 1935 1561
mp 1682 1903 1936
refl 17
law 1938
subst 1655 17 1610 1937 1939
+ 1 127
= 128 1941
spec 15 112 1561
spec 1942 1 1943
subst 1654 1610 17 1940 1944
mp 114 1652 1945
intro 1946
mp 132 1561 1947
intro 1948
gen 1949
mp 1033 1651 1950
intro 1951
dne 1952
mp 117 1561 1953
intro 1954
gen 1955
mp 1648 1650 1956
intro 1957
dne 1958
mp 108 1561 1959
intro 1960
= 1 17
= 677 218
imp 1963 89
all 1964
imp 1965 89
+ 223 127
= 17 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1966 1972
imp 1973 89
imp 1974 89
imp 310 1975
imp 1976 89
imp 1977 89
imp 248 1978
imp 1979 89
imp 1980 89
imp 231 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
spec 1063 5 1561
= 1370 1575
imp 1991 89
all 1992
imp 1993 89
+ 1580 262
= 17 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
imp 1994 2000
imp 2001 89
imp 2002 89
imp 1573 2003
imp 2004 89
imp 2005 89
imp 248 2006
imp 2007 89
imp 2008 89
imp 231 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
subst 2017 17 0 1561 1561
mp 1989 1990 2018
refl 5
law 2020
subst 1962 5 0 2019 2021
spec 97 1 1561
subst 204 0 5 2022 2023
mp 108 1561 2024
intro 2025
mp 1645 1961 2026
intro 2027
dne 2028
intro 2029
intro 2030
gen 2031
gen 2032
gen 2033
mp 1477 1643 2034
intro 2035
+ 262 127
s 2037
+ 2038 1
= 2039 1436
imp 2040 89
all 2041
imp 2042 89
+ 1441 2037
= 17 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2043 2049
imp 2050 89
imp 2051 89
imp 1433 2052
imp 2053 89
imp 2054 89
imp 248 2055
imp 2056 89
imp 2057 89
imp 231 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
= 677 1836
imp 2067 89
all 2068
imp 2069 89
+ 1841 127
= 17 2071
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
imp 2070 2076
imp 2077 89
imp 2078 89
imp 1833 2079
imp 2080 89
imp 2081 89
imp 248 2082
imp 2083 89
imp 2084 89
imp 231 2085
imp 2086 89
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 1864 104
imp 2093 2094
v n11
s 2096
s 2097
= 251 2098
imp 2099 89
all 2100
imp 2101 89
imp 2102 306
all 2103
all 2104
all 2105
s 952
* 2107 5
s 2108
= 677 2109
imp 2110 89
all 2111
imp 2112 89
* 1 2109
+ 2114 127
= 17 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2113 2120
imp 2121 89
imp 2122 89
imp 2106 2123
imp 2124 89
imp 2125 89
imp 248 2126
imp 2127 89
imp 2128 89
imp 231 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
= 780 2109
imp 2138 89
all 2139
imp 2140 89
+ 2114 112
= 17 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2141 2147
imp 2148 89
imp 2149 89
imp 2106 2150
imp 2151 89
imp 2152 89
imp 248 2153
imp 2154 89
imp 2155 89
imp 231 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 104
imp 2137 2165
all 2166
spec 1260 250 1561
spec 2167 1 2168
spec 2095 18 2169
mp 1464 2170 1561
= 1683 1490
imp 2172 89
all 2173
imp 2174 89
+ 1495 627
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2175 2181
imp 2182 89
imp 2183 89
imp 1488 2184
imp 2185 89
imp 2186 89
imp 248 2187
imp 2188 89
imp 2189 89
imp 231 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
+ 627 112
s 2199
+ 2200 1
= 2201 1836
imp 2202 89
all 2203
imp 2204 89
+ 1841 2199
= 17 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
imp 2213 89
imp 1833 2214
imp 2215 89
imp 2216 89
imp 248 2217
imp 2218 89
imp 2219 89
imp 231 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 1557 2228
imp 2198 2229
= 251 2096
imp 2231 89
all 2232
imp 2233 89
imp 2234 306
all 2235
all 2236
all 2237
* 951 5
s 2239
= 677 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 127
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
imp 2253 89
imp 2238 2254
imp 2255 89
imp 2256 89
imp 248 2257
imp 2258 89
imp 2259 89
imp 231 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
all 2266
imp 2267 89
= 251 2097
imp 2269 89
all 2270
imp 2271 89
imp 2272 306
all 2273
all 2274
all 2275
* 952 5
s 2277
= 780 2278
imp 2279 89
all 2280
imp 2281 89
* 1 2278
+ 2283 112
= 17 2284
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
imp 2282 2289
imp 2290 89
imp 2291 89
imp 2276 2292
imp 2293 89
imp 2294 89
imp 248 2295
imp 2296 89
imp 2297 89
imp 231 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
= 1337 2109
imp 2307 89
all 2308
imp 2309 89
+ 2114 1335
= 17 2311
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
imp 2310 2316
imp 2317 89
imp 2318 89
imp 2106 2319
imp 2320 89
imp 2321 89
imp 248 2322
imp 2323 89
imp 2324 89
imp 231 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2306 2333
imp 2268 2334
all 2335
spec 1368 112 1561
spec 2336 17 2337
spec 2230 5 2338
mp 1397 2339 1561
mp 1424 2340 1561
mp 2066 2171 2341
intro 2342
intro 2343
intro 2344
gen 2345
gen 2346
gen 2347
gen 2348
mp 1472 2036 2349
intro 2350
= 780 1145
imp 2352 89
all 2353
imp 2354 89
+ 1150 112
= 17 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 2355 2361
imp 2362 89
imp 2363 89
imp 1142 2364
imp 2365 89
imp 2366 89
imp 248 2367
imp 2368 89
imp 2369 89
imp 231 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
= 963 1436
imp 2379 89
all 2380
imp 2381 89
+ 1441 961
= 17 2383
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
imp 2382 2388
imp 2389 89
imp 2390 89
imp 1433 2391
imp 2392 89
imp 2393 89
imp 248 2394
imp 2395 89
imp 2396 89
imp 231 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
imp 2378 2406
imp 2407 89
imp 2408 89
all 2409
= 780 1490
imp 2411 89
all 2412
imp 2413 89
+ 1495 112
= 17 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2414 2420
imp 2421 89
imp 2422 89
imp 1488 2423
imp 2424 89
imp 2425 89
imp 248 2426
imp 2427 89
imp 2428 89
imp 231 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
= 963 1836
imp 2438 89
all 2439
imp 2440 89
+ 1841 961
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2441 2447
imp 2448 89
imp 2449 89
imp 1833 2450
imp 2451 89
imp 2452 89
imp 248 2453
imp 2454 89
imp 2455 89
imp 231 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2464 89
imp 2437 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
imp 1213 2470
spec 1003 17 1561
spec 2471 1 2472
mp 1325 2473 1561
+ 112 262
s 2475
+ 2476 1
= 2477 1836
imp 2478 89
all 2479
imp 2480 89
+ 1841 2475
= 17 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2481 2487
imp 2488 89
imp 2489 89
imp 1833 2490
imp 2491 89
imp 2492 89
imp 248 2493
imp 2494 89
imp 2495 89
imp 231 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2437 104
imp 1518 2505
= 780 2240
imp 2507 89
all 2508
imp 2509 89
+ 2245 112
= 17 2511
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
imp 2510 2516
imp 2517 89
imp 2518 89
imp 2238 2519
imp 2520 89
imp 2521 89
imp 248 2522
imp 2523 89
imp 2524 89
imp 231 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 104
imp 2268 2534
all 2535
spec 1260 112 1561
spec 2536 1 2537
spec 2506 17 2538
mp 2378 1561 1561
intro 2540
intro 2541
mp 2407 1561 2542
intro 2543
dne 2544
mp 2378 2539 2545
mp 1397 2546 1561
mp 2405 1561 1561
intro 2548
intro 2549
mp 2407 1561 2550
intro 2551
dne 2552
subst 2504 1 17 2547 2553
mp 2066 1561 2554
intro 2555
gen 2556
mp 2410 2474 2557
intro 2558
dne 2559
intro 2560
intro 2561
gen 2562
gen 2563
gen 2564
mp 1369 2351 2565
intro 2566
spec 1332 1 1561
mp 1260 1561 1561
intro 2569
intro 2570
mp 1331 2568 2571
intro 2572
dne 2573
gen 2574
mp 1334 2567 2575
intro 2576
= 677 967
imp 2578 89
all 2579
imp 2580 89
+ 972 127
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2581 2587
imp 2588 89
imp 2589 89
imp 960 2590
imp 2591 89
imp 2592 89
imp 248 2593
imp 2594 89
imp 2595 89
imp 231 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 89
all 2602
imp 2603 89
imp 1765 104
imp 2604 2605
all 2606
all 2607
imp 2608 89
imp 1329 2609
imp 2610 89
imp 1332 2611
all 2612
imp 1062 104
imp 1989 2614
all 2615
all 2616
= 677 235
imp 2618 89
all 2619
imp 2620 89
+ 240 127
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 89
imp 338 2630
imp 2631 89
imp 2632 89
imp 248 2633
imp 2634 89
imp 2635 89
imp 231 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 1091 104
imp 2644 2645
all 2646
all 2647
imp 2648 89
imp 2617 2649
imp 2650 89
ind 1332
= 17 1
= 1 5
spec 1063 1 1561
mp 1062 2655 1561
refl 1
law 2657
subst 2654 1 0 2656 2658
mp 1989 1990 1561
subst 2653 0 1 2659 2660
intro 2661
intro 2662
gen 2663
gen 2664
mp 2617 1561 2665
spec 1093 1 1561
mp 1091 2667 1561
subst 2654 1 51 2668 2658
spec 1093 5 1561
mp 2644 2670 1561
subst 2653 51 1 2669 2671
intro 2672
intro 2673
gen 2674
gen 2675
mp 2648 2666 2676
intro 2677
mp 2651 2652 2678
mp 1329 1561 1561
intro 2680
intro 2681
mp 1331 1561 2682
intro 2683
dne 2684
mp 1329 1561 2685
= 112 8
imp 2687 89
imp 1557 2688
imp 2689 89
imp 2690 89
imp 1518 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 89
all 2697
imp 2306 1215
imp 2699 89
imp 2700 89
imp 2268 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 1464 2709
spec 1228 17 1561
spec 2710 5 2711
mp 2604 2712 1561
= 112 17
v n12
= 251 2715
imp 2716 89
all 2717
imp 2718 89
imp 2719 306
all 2720
all 2721
all 2722
* 1174 5
s 2724
= 677 2725
imp 2726 89
all 2727
imp 2728 89
* 1 2725
+ 2730 127
= 17 2731
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
imp 2729 2736
imp 2737 89
imp 2738 89
imp 2723 2739
imp 2740 89
imp 2741 89
imp 248 2742
imp 2743 89
imp 2744 89
imp 231 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
s 2715
= 251 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 306
all 2759
all 2760
all 2761
* 1425 5
s 2763
= 780 2764
imp 2765 89
all 2766
imp 2767 89
* 1 2764
+ 2769 112
= 17 2770
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
imp 2768 2775
imp 2776 89
imp 2777 89
imp 2762 2778
imp 2779 89
imp 2780 89
imp 248 2781
imp 2782 89
imp 2783 89
imp 231 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
= 127 8
imp 2793 89
imp 2792 2794
imp 2795 89
imp 2796 89
imp 2753 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
= 1370 1836
imp 2805 89
all 2806
imp 2807 89
+ 1841 262
= 17 2809
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
imp 2808 2814
imp 2815 89
imp 2816 89
imp 1833 2817
imp 2818 89
imp 2819 89
imp 248 2820
imp 2821 89
imp 2822 89
imp 231 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
v n13
= 251 2832
imp 2833 89
all 2834
imp 2835 89
imp 2836 306
all 2837
all 2838
all 2839
* 1519 5
s 2841
= 677 2842
imp 2843 89
all 2844
imp 2845 89
* 1 2842
+ 2847 127
= 17 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2846 2853
imp 2854 89
imp 2855 89
imp 2840 2856
imp 2857 89
imp 2858 89
imp 248 2859
imp 2860 89
imp 2861 89
imp 231 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
all 2868
imp 2869 89
s 2832
= 251 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 306
all 2876
all 2877
all 2878
* 1825 5
s 2880
= 780 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 112
= 17 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
imp 2894 89
imp 2879 2895
imp 2896 89
imp 2897 89
imp 248 2898
imp 2899 89
imp 2900 89
imp 231 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 2909 1215
imp 2910 89
imp 2911 89
imp 2870 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2164 2920
spec 1228 127 1561
spec 2921 17 2922
mp 2831 2923 1561
= 127 112
= 262 127
= 627 1
+ 112 17
= 1335 1
= 1 262
refl 127
law 2931
subst 2930 127 8 1561 2932
= 1610 18
= 1 127
= 1683 2725
imp 2936 89
all 2937
imp 2938 89
+ 2730 627
= 17 2940
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
imp 2939 2945
imp 2946 89
imp 2947 89
imp 2723 2948
imp 2949 89
imp 2950 89
imp 248 2951
imp 2952 89
imp 2953 89
imp 231 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
= 1711 2842
imp 2963 89
all 2964
imp 2965 89
+ 2847 634
= 17 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2966 2972
imp 2973 89
imp 2974 89
imp 2840 2975
imp 2976 89
imp 2977 89
imp 248 2978
imp 2979 89
imp 2980 89
imp 231 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
= 780 2842
imp 2990 89
all 2991
imp 2992 89
+ 2847 112
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2993 2999
imp 3000 89
imp 3001 89
imp 2840 3002
imp 3003 89
imp 3004 89
imp 248 3005
imp 3006 89
imp 3007 89
imp 231 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
= 127 1
imp 3016 3017
imp 2989 3018
v n14
= 251 3020
imp 3021 89
all 3022
imp 3023 89
imp 3024 306
all 3025
all 3026
all 3027
* 2097 5
s 3029
= 677 3030
imp 3031 89
all 3032
imp 3033 89
* 1 3030
+ 3035 127
= 17 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
imp 3034 3041
imp 3042 89
imp 3043 89
imp 3028 3044
imp 3045 89
imp 3046 89
imp 248 3047
imp 3048 89
imp 3049 89
imp 231 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
= 780 3030
imp 3059 89
all 3060
imp 3061 89
+ 3035 112
= 17 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3062 3068
imp 3069 89
imp 3070 89
imp 3028 3071
imp 3072 89
imp 3073 89
imp 248 3074
imp 3075 89
imp 3076 89
imp 231 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 104
imp 3058 3086
all 3087
all 3088
s 3020
= 251 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 306
all 3095
all 3096
all 3097
* 2098 5
s 3099
= 677 3100
imp 3101 89
all 3102
imp 3103 89
* 1 3100
+ 3105 127
= 17 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3104 3111
imp 3112 89
imp 3113 89
imp 3098 3114
imp 3115 89
imp 3116 89
imp 248 3117
imp 3118 89
imp 3119 89
imp 231 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
= 780 3100
imp 3129 89
all 3130
imp 3131 89
+ 3105 112
= 17 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
imp 3132 3138
imp 3139 89
imp 3140 89
imp 3098 3141
imp 3142 89
imp 3143 89
imp 248 3144
imp 3145 89
imp 3146 89
imp 231 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 104
imp 3128 3156
all 3157
all 3158
imp 3159 89
imp 3089 3160
mp 3089 1561 1561
intro 3162
intro 3163
mp 3161 1561 3164
intro 3165
dne 3166
spec 3088 112 3167
spec 3019 5 3168
mp 2962 3169 1561
mp 2753 3170 1561
refl 112
law 3172
subst 2935 112 5 3171 3173
= 25 18
= 1370 2764
imp 3176 89
all 3177
imp 3178 89
+ 2769 262
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 89
imp 2762 3188
imp 3189 89
imp 3190 89
imp 248 3191
imp 3192 89
imp 3193 89
imp 231 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
= 1683 2881
imp 3203 89
all 3204
imp 3205 89
+ 2886 627
= 17 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3206 3212
imp 3213 89
imp 3214 89
imp 2879 3215
imp 3216 89
imp 3217 89
imp 248 3218
imp 3219 89
imp 3220 89
imp 231 3221
imp 3222 89
imp 3223 89
all 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
= 112 1
imp 2909 3230
imp 3229 3231
mp 3159 1561 1561
intro 3233
intro 3234
mp 3161 1561 3235
intro 3236
dne 3237
spec 3158 17 3238
spec 3232 1 3239
mp 3202 3240 1561
mp 2792 3241 1561
subst 1655 17 1 3242 1939
refl 8
law 3244
subst 3175 1 17 3243 3245
subst 2934 5 112 3174 3246
subst 2929 8 127 2933 3247
subst 2927 2928 127 3248 1561
intro 3249
mp 2793 1561 1561
intro 3251
intro 3252
mp 2795 1561 3253
intro 3254
dne 3255
mp 2793 3250 3256
intro 3257
mp 2792 1561 1561
intro 3259
intro 3260
mp 2795 1561 3261
intro 3262
dne 3263
mp 2792 3258 3264
intro 3265
mp 2796 1561 1561
intro 3267
intro 3268
mp 2798 1561 3269
intro 3270
dne 3271
mp 2796 3266 3272
intro 3273
mp 2753 1561 1561
intro 3275
intro 3276
mp 2798 1561 3277
intro 3278
dne 3279
mp 2753 3274 3280
intro 3281
mp 2799 3282 1561
mp 2926 1561 3283
intro 3284
gen 3285
mp 2801 1561 3286
intro 3287
dne 3288
mp 2925 1561 3289
intro 3290
gen 3291
mp 2804 2924 3292
intro 3293
dne 3294
intro 3295
mp 2687 1561 1561
intro 3297
intro 3298
mp 2689 1561 3299
intro 3300
dne 3301
mp 2687 3296 3302
intro 3303
mp 1557 1561 1561
intro 3305
intro 3306
mp 2689 1561 3307
intro 3308
dne 3309
mp 1557 3304 3310
intro 3311
mp 2690 1561 1561
intro 3313
intro 3314
mp 2692 1561 3315
intro 3316
dne 3317
mp 2690 3312 3318
intro 3319
mp 1518 1561 1561
intro 3321
intro 3322
mp 2692 1561 3323
intro 3324
dne 3325
mp 1518 3320 3326
intro 3327
mp 2693 3328 1561
mp 2714 1561 3329
intro 3330
gen 3331
mp 2695 1561 3332
intro 3333
dne 3334
mp 37 1561 3335
intro 3336
gen 3337
mp 2698 2713 3338
intro 3339
dne 3340
intro 3341
intro 3342
gen 3343
gen 3344
mp 2608 2686 3345
intro 3346
intro 3347
gen 3348
mp 2613 2679 3349
mp 1333 2577 3350
intro 3351
imp 2698 89
imp 2306 2794
imp 3354 89
imp 3355 89
imp 2268 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
* 678 17
s 3365
= 7 3366
imp 3367 89
all 3368
imp 3369 89
* 1 3366
+ 3371 5
= 112 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3370 3377
imp 3378 89
imp 3379 89
all 3380
= 262 388
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
imp 377 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
all 3391
spec 405 5 1561
spec 3392 1 3393
spec 403 112 3394
= 262 8
imp 3396 89
imp 2792 3397
imp 3398 89
imp 3399 89
imp 2753 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
* 1183 112
s 3409
= 7 3410
imp 3411 89
all 3412
imp 3413 89
* 1 3410
+ 3415 5
= 127 3416
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
imp 3414 3421
imp 3422 89
imp 3423 89
all 3424
imp 862 89
all 3426
imp 3427 89
= 627 388
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 377 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
all 3438
spec 405 17 1561
spec 3439 5 3440
spec 3428 676 3441
= 627 8
imp 3443 89
imp 2909 3444
imp 3445 89
imp 3446 89
imp 2870 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
= 1370 2725
imp 3456 89
all 3457
imp 3458 89
+ 2730 262
= 17 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3459 3465
imp 3466 89
imp 3467 89
imp 2723 3468
imp 3469 89
imp 3470 89
imp 248 3471
imp 3472 89
imp 3473 89
imp 231 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
= 262 25
imp 3483 89
imp 2792 3484
imp 3485 89
imp 3486 89
imp 3482 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
spec 3453 5 1561
spec 3490 1 1561
= 262 224
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
imp 222 3499
imp 3500 89
= 262 241
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 239 3506
imp 3507 89
= 805 264
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
imp 261 3513
imp 3514 89
= 805 279
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 277 3520
imp 3521 89
= 805 297
imp 3523 89
all 3524
imp 3525 89
imp 3526 89
imp 295 3527
imp 3528 89
imp 3522 3529
imp 3515 3530
imp 1484 3531
all 3532
all 3533
all 3534
= 262 2415
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
imp 2414 3540
imp 3541 89
imp 3542 89
imp 3535 3543
imp 3544 89
imp 3545 89
imp 3508 3546
imp 3547 89
imp 3548 89
imp 3501 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
spec 2266 112 1561
* 51 112
s 3556
= 216 3557
imp 3558 89
all 3559
imp 3560 89
* 1 3557
+ 3562 0
= 127 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3561 3568
imp 3569 89
* 232 112
s 3571
= 233 3572
imp 3573 89
all 3574
imp 3575 89
* 1 3572
+ 3577 51
= 127 3578
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
imp 3576 3583
imp 3584 89
* 249 627
s 3586
= 169 3587
imp 3588 89
all 3589
imp 3590 89
* 1 3587
+ 3592 17
= 634 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3591 3598
imp 3599 89
* 250 627
s 3601
= 7 3602
imp 3603 89
all 3604
imp 3605 89
* 1 3602
+ 3607 5
= 634 3608
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
imp 3606 3613
imp 3614 89
* 289 627
s 3616
= 288 3617
imp 3618 89
all 3619
imp 3620 89
* 1 3617
+ 3622 18
= 634 3623
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 3621 3628
imp 3629 89
imp 3615 3630
imp 3600 3631
imp 1138 3632
all 3633
all 3634
all 3635
* 1143 112
s 3637
= 169 3638
imp 3639 89
all 3640
imp 3641 89
* 1 3638
+ 3643 17
= 127 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3642 3649
imp 3650 89
imp 3651 89
imp 3636 3652
imp 3653 89
imp 3654 89
imp 3585 3655
imp 3656 89
imp 3657 89
imp 3570 3658
imp 3659 89
spec 3552 17 1561
mp 3570 1561 1561
mp 3585 1561 1561
+ 882 1
= 3664 1825
imp 3665 89
all 3666
imp 3667 89
* 676 634
s 3669
= 780 3670
imp 3671 89
all 3672
imp 3673 89
* 1 3670
+ 3675 112
= 805 3676
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
imp 3674 3681
imp 3682 89
* 882 634
s 3684
= 7 3685
imp 3686 89
all 3687
imp 3688 89
* 1 3685
+ 3690 5
= 805 3691
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
imp 3689 3696
imp 3697 89
s 135
+ 3699 1
* 1104 634
s 3701
= 3700 3702
imp 3703 89
all 3704
imp 3705 89
* 1 3702
+ 3707 135
= 805 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3706 3713
imp 3714 89
imp 3698 3715
imp 3683 3716
imp 3668 3717
+ 964 1
= 3719 2098
imp 3720 89
all 3721
imp 3722 89
* 678 805
s 3724
= 169 3725
imp 3726 89
all 3727
imp 3728 89
* 1 3725
+ 3730 17
= 838 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3729 3736
imp 3737 89
* 964 805
s 3739
= 7 3740
imp 3741 89
all 3742
imp 3743 89
* 1 3740
+ 3745 5
= 838 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3744 3751
imp 3752 89
* 965 805
s 3754
= 288 3755
imp 3756 89
all 3757
imp 3758 89
* 1 3755
+ 3760 18
= 838 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3759 3766
imp 3767 89
imp 3753 3768
imp 3738 3769
imp 3723 3770
all 3771
s 2754
= 251 3773
imp 3774 89
all 3775
imp 3776 89
* 249 838
s 3778
= 169 3779
imp 3780 89
all 3781
imp 3782 89
* 1 3779
+ 3784 17
= 1480 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 89
imp 3783 3790
imp 3791 89
* 250 838
s 3793
= 7 3794
imp 3795 89
all 3796
imp 3797 89
* 1 3794
+ 3799 5
= 1480 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3798 3805
imp 3806 89
* 289 838
s 3808
= 288 3809
imp 3810 89
all 3811
imp 3812 89
* 1 3809
+ 3814 18
= 1480 3815
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
imp 3813 3820
imp 3821 89
imp 3807 3822
imp 3792 3823
imp 3777 3824
all 3825
all 3826
spec 3827 17 1561
spec 3772 5 3828
spec 3718 1 3829
+ 838 1
= 3831 1425
imp 3832 89
all 3833
imp 3834 89
= 3664 1480
imp 3836 89
all 3837
imp 3838 89
+ 1480 1
= 3840 5
imp 3841 89
all 3842
imp 3843 89
= 3664 5
imp 3845 89
all 3846
imp 3847 89
imp 3844 3848
imp 3839 3849
= 3719 17
imp 3851 89
all 3852
imp 3853 89
= 3719 5
imp 3855 89
all 3856
imp 3857 89
imp 108 3858
imp 3854 3859
all 3860
s 168
spec 125 3862 1561
spec 3861 805 3863
spec 3850 952 3864
mp 1138 3865 1561
+ 1174 1
= 3867 1425
imp 3868 89
all 3869
imp 3870 89
= 3831 1174
imp 3872 89
all 3873
imp 3874 89
= 3840 1519
imp 3876 89
all 3877
imp 3878 89
+ 1519 1
= 3880 5
imp 3881 89
all 3882
imp 3883 89
imp 3884 3844
imp 3879 3885
+ 2096 1
= 3887 17
imp 3888 89
all 3889
imp 3890 89
= 3887 5
imp 3892 89
all 3893
imp 3894 89
imp 108 3895
imp 3891 3896
all 3897
spec 125 805 1561
spec 3898 951 3899
spec 3886 952 3900
spec 102 805 1561
mp 3875 3901 3902
= 3867 1174
imp 3904 89
all 3905
imp 3906 89
= 3880 1519
imp 3908 89
all 3909
imp 3910 89
imp 3884 3884
imp 3911 3912
+ 2097 1
= 3914 17
imp 3915 89
all 3916
imp 3917 89
= 3914 5
imp 3919 89
all 3920
imp 3921 89
imp 108 3922
imp 3918 3923
all 3924
spec 125 951 1561
spec 3925 951 3926
spec 3913 952 3927
spec 92 951 1561
mp 3907 3928 3929
spec 102 951 1561
mp 3871 3930 3931
mp 3871 3903 3932
mp 3835 3866 3933
mp 1429 3830 3934
mp 3600 3935 1561
mp 3615 3936 1561
intro 3937
intro 3938
intro 3939
gen 3940
gen 3941
gen 3942
mp 3636 1561 3943
mp 3651 3944 1561
intro 3945
mp 3654 3663 3946
intro 3947
mp 3657 3662 3948
intro 3949
mp 3660 3661 3950
intro 3951
mp 3554 3555 3952
intro 3953
mp 2268 1561 3954
imp 1523 3531
all 3956
all 3957
all 3958
= 169 1529
imp 3960 89
all 3961
imp 3962 89
+ 1534 17
= 262 3964
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
imp 3963 3969
imp 3970 89
imp 3971 89
imp 3959 3972
imp 3973 89
imp 3974 89
imp 3508 3975
imp 3976 89
imp 3977 89
imp 3501 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
spec 2304 112 1561
imp 1178 3632
all 3985
all 3986
all 3987
imp 3988 3424
imp 3989 89
imp 3990 89
imp 3585 3991
imp 3992 89
imp 3993 89
imp 3570 3994
imp 3995 89
spec 3981 17 1561
= 3664 1519
imp 3998 89
all 3999
imp 4000 89
imp 3884 3848
imp 4001 4002
spec 3861 951 3863
spec 4003 952 4004
mp 1178 4005 1561
mp 3871 4006 3931
mp 1429 3830 4007
mp 3600 4008 1561
mp 3615 4009 1561
intro 4010
intro 4011
intro 4012
gen 4013
gen 4014
gen 4015
mp 3988 1561 4016
mp 3423 4017 1561
intro 4018
mp 3990 3663 4019
intro 4020
mp 3993 3662 4021
intro 4022
mp 3996 3997 4023
intro 4024
mp 3983 3984 4025
intro 4026
mp 2306 1561 4027
* 1434 112
s 4029
= 288 4030
imp 4031 89
all 4032
imp 4033 89
* 1 4030
+ 4035 18
= 127 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4034 4041
imp 4042 89
= 1370 4030
imp 4044 89
all 4045
imp 4046 89
+ 4035 262
= 127 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4047 4053
imp 4054 89
* 1834 127
s 4056
= 1683 4057
imp 4058 89
all 4059
imp 4060 89
* 1 4057
+ 4062 627
= 262 4063
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
imp 4061 4068
imp 4069 89
= 7 4057
imp 4071 89
all 4072
imp 4073 89
+ 4062 5
= 262 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4074 4080
imp 4081 89
= 262 1
imp 4082 4083
imp 4070 4084
* 2107 262
s 4086
= 169 4087
imp 4088 89
all 4089
imp 4090 89
* 1 4087
+ 4092 17
= 627 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4091 4098
imp 4099 89
= 7 4087
imp 4101 89
all 4102
imp 4103 89
+ 4092 5
= 627 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
imp 4112 104
imp 4100 4113
all 4114
= 7 3587
imp 4116 89
all 4117
imp 4118 89
+ 3592 5
= 634 4120
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
imp 4119 4125
imp 4126 89
imp 4127 104
imp 3600 4128
all 4129
all 4130
= 805 732
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 731 4136
imp 4137 89
imp 4138 104
imp 3515 4139
all 4140
all 4141
all 4142
spec 745 112 1561
spec 4143 17 4144
spec 4131 964 4145
spec 4115 127 4146
spec 4085 8 4147
mp 4055 4148 1561
+ 1183 1
= 4150 1183
imp 4151 89
all 4152
imp 4153 89
+ 1095 1
= 4155 1095
imp 4156 89
all 4157
imp 4158 89
* 873 127
s 4160
= 780 4161
imp 4162 89
all 4163
imp 4164 89
* 1 4161
+ 4166 112
= 262 4167
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
imp 4165 4172
imp 4173 89
* 1095 127
s 4175
= 7 4176
imp 4177 89
all 4178
imp 4179 89
* 1 4176
+ 4181 5
= 262 4182
imp 4183 89
all 4184
imp 4185 89
imp 4186 89
imp 4180 4187
imp 4188 89
= 3700 4057
imp 4190 89
all 4191
imp 4192 89
+ 4062 135
= 262 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4193 4199
imp 4200 89
imp 4189 4201
imp 4174 4202
imp 4159 4203
+ 952 1
= 4205 952
imp 4206 89
all 4207
imp 4208 89
* 951 262
s 4210
= 169 4211
imp 4212 89
all 4213
imp 4214 89
* 1 4211
+ 4216 17
= 627 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4215 4222
imp 4223 89
* 952 262
s 4225
= 7 4226
imp 4227 89
all 4228
imp 4229 89
* 1 4226
+ 4231 5
= 627 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4230 4237
imp 4238 89
= 288 4087
imp 4240 89
all 4241
imp 4242 89
+ 4092 18
= 627 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4239 4251
imp 4224 4252
imp 4209 4253
all 4254
imp 1429 3632
all 4256
all 4257
spec 4258 262 1561
spec 4255 5 4259
spec 4204 1 4260
spec 92 964 1561
mp 4154 4261 4262
mp 3651 4263 1561
mp 3423 4264 1561
mp 4043 4149 4265
mp 2793 4028 4266
intro 4267
mp 3355 3955 4268
intro 4269
mp 3358 3494 4270
intro 4271
mp 3492 3493 4272
intro 4273
mp 3455 1561 4274
intro 4275
gen 4276
mp 3425 3442 4277
intro 4278
dne 4279
mp 3408 1561 4280
intro 4281
gen 4282
mp 3381 3395 4283
intro 4284
dne 4285
intro 4286
mp 1119 1561 1561
intro 4288
intro 4289
mp 1121 1561 4290
intro 4291
dne 4292
mp 1119 4287 4293
intro 4294
mp 1103 1561 1561
intro 4296
intro 4297
mp 1121 1561 4298
intro 4299
dne 4300
mp 1103 4295 4301
intro 4302
mp 1122 1561 1561
intro 4304
intro 4305
mp 1124 1561 4306
intro 4307
dne 4308
mp 1122 4303 4309
intro 4310
mp 248 1561 1561
intro 4312
intro 4313
mp 1124 1561 4314
intro 4315
dne 4316
mp 248 4311 4317
intro 4318
mp 1125 1561 1561
intro 4320
intro 4321
mp 1127 1561 4322
intro 4323
dne 4324
mp 1125 4319 4325
intro 4326
mp 231 1561 1561
intro 4328
intro 4329
mp 1127 1561 4330
intro 4331
dne 4332
mp 231 4327 4333
intro 4334
mp 1128 4335 1561
mp 3364 1561 4336
intro 4337
gen 4338
mp 1130 1561 4339
intro 4340
dne 4341
mp 3353 1561 4342
intro 4343
gen 4344
mp 1133 1561 4345
intro 4346
dne 4347
intro 4348
gen 4349
gen 4350
mp 1229 3352 4351
intro 4352
= 5 51
= 17 51
* 232 17
s 4356
= 677 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 127
= 112 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
= 7 4357
imp 4371 89
all 4372
imp 4373 89
+ 4362 5
= 112 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 4374 4380
imp 4381 89
imp 4382 3230
imp 4370 4383
= 169 3572
imp 4385 89
all 4386
imp 4387 89
+ 3577 17
= 127 4389
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
imp 4388 4394
imp 4395 89
= 7 3572
imp 4397 89
all 4398
imp 4399 89
+ 3577 5
= 127 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4400 4406
imp 4407 89
imp 4408 104
imp 4396 4409
all 4410
= 627 264
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 261 4416
imp 4417 89
= 627 732
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
imp 731 4423
imp 4424 89
imp 4425 104
imp 4418 4426
all 4427
all 4428
all 4429
spec 745 5 1561
spec 4430 1 4431
spec 743 51 4432
spec 4411 17 4433
spec 4384 51 4434
mp 1076 4435 1561
mp 248 4436 1561
intro 4437
mp 1076 1561 1561
intro 4439
intro 4440
mp 1078 1561 4441
intro 4442
dne 4443
mp 1076 4438 4444
intro 4445
mp 338 1561 1561
intro 4447
intro 4448
mp 1078 1561 4449
intro 4450
dne 4451
mp 338 4446 4452
intro 4453
mp 1079 1561 1561
intro 4455
intro 4456
mp 1081 1561 4457
intro 4458
dne 4459
mp 1079 4454 4460
intro 4461
mp 1081 1561 4314
intro 4463
dne 4464
mp 248 4462 4465
intro 4466
mp 1082 1561 1561
intro 4468
intro 4469
mp 1084 1561 4470
intro 4471
dne 4472
mp 1082 4467 4473
intro 4474
mp 1084 1561 4330
intro 4476
dne 4477
mp 231 4475 4478
intro 4479
mp 1085 4480 1561
mp 4355 1561 4481
intro 4482
gen 4483
mp 1087 1561 4484
intro 4485
dne 4486
mp 4354 1561 4487
intro 4488
gen 4489
mp 1090 1561 4490
intro 4491
dne 4492
intro 4493
gen 4494
mp 1094 4353 4495
intro 4496
= 5 0
* 51 17
s 4499
= 677 4500
imp 4501 89
all 4502
imp 4503 89
* 1 4500
+ 4505 127
= 112 4506
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
imp 4504 4511
imp 4512 89
= 7 4500
imp 4514 89
all 4515
imp 4516 89
+ 4505 5
= 112 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
imp 4525 3230
imp 4513 4526
= 169 3557
imp 4528 89
all 4529
imp 4530 89
+ 3562 17
= 127 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4531 4537
imp 4538 89
= 7 3557
imp 4540 89
all 4541
imp 4542 89
+ 3562 5
= 127 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 4543 4549
imp 4550 89
imp 4551 104
imp 4539 4552
all 4553
spec 743 0 4432
spec 4554 17 4555
spec 4527 0 4556
mp 1047 4557 1561
mp 231 4558 1561
intro 4559
mp 1047 1561 1561
intro 4561
intro 4562
mp 1049 1561 4563
intro 4564
dne 4565
mp 1047 4560 4566
intro 4567
mp 310 1561 1561
intro 4569
intro 4570
mp 1049 1561 4571
intro 4572
dne 4573
mp 310 4568 4574
intro 4575
mp 1050 1561 1561
intro 4577
intro 4578
mp 1052 1561 4579
intro 4580
dne 4581
mp 1050 4576 4582
intro 4583
mp 1052 1561 4314
intro 4585
dne 4586
mp 248 4584 4587
intro 4588
mp 1053 1561 1561
intro 4590
intro 4591
mp 1055 1561 4592
intro 4593
dne 4594
mp 1053 4589 4595
intro 4596
mp 1055 1561 4330
intro 4598
dne 4599
mp 231 4597 4600
intro 4601
mp 1056 4602 1561
mp 1644 1561 4603
intro 4604
gen 4605
mp 1058 1561 4606
intro 4607
dne 4608
mp 4498 1561 4609
intro 4610
gen 4611
mp 1061 1561 4612
intro 4613
dne 4614
intro 4615
gen 4616
mp 1064 4497 4617
intro 4618
imp 1034 1007
all 4620
imp 1062 89
all 4622
imp 4623 89
ind 1034
spec 4622 0 1561
mp 325 4626 1561
intro 4627
mp 4624 4625 4628
spec 1007 1 1561
intro 4630
gen 4631
mp 4621 4629 4632
mp 1035 4619 4633
intro 4634
imp 1134 89
all 4636
imp 4637 89
imp 1007 4638
all 4639
imp 1091 89
all 4641
imp 4642 89
ind 1007
spec 4641 51 1561
mp 353 4645 1561
intro 4646
mp 4643 4644 4647
imp 1765 89
all 4649
imp 4650 89
imp 2410 89
imp 1325 4652
spec 1003 5 1561
spec 4653 1 4654
mp 912 4655 1561
imp 1464 89
all 4657
imp 4658 89
spec 4657 13 1561
mp 995 1561 1561
intro 4661
intro 4662
mp 997 1561 4663
intro 4664
dne 4665
mp 995 4660 4666
intro 4667
mp 4659 1561 4668
intro 4669
gen 4670
mp 1000 4656 4671
intro 4672
dne 4673
mp 4651 1561 4674
intro 4675
gen 4676
mp 1006 1561 4677
intro 4678
dne 4679
intro 4680
gen 4681
mp 4640 4648 4682
mp 1008 4635 4683
intro 4684
= 2477 1436
imp 4686 89
all 4687
imp 4688 89
+ 1441 2475
= 17 4690
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
imp 4689 4695
imp 4696 89
imp 4697 89
imp 1433 4698
imp 4699 89
imp 4700 89
imp 248 4701
imp 4702 89
imp 4703 89
imp 231 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 2378 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
+ 112 627
s 4719
+ 4720 1
= 4721 1836
imp 4722 89
all 4723
imp 4724 89
+ 1841 4719
= 17 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
imp 4733 89
imp 1833 4734
imp 4735 89
imp 4736 89
imp 248 4737
imp 4738 89
imp 4739 89
imp 231 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 2437 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
+ 112 634
s 4755
+ 4756 1
= 4757 2109
imp 4758 89
all 4759
imp 4760 89
+ 2114 4755
= 17 4762
imp 4763 89
all 4764
imp 4765 89
imp 4766 89
imp 4761 4767
imp 4768 89
imp 4769 89
imp 2106 4770
imp 4771 89
imp 4772 89
imp 248 4773
imp 4774 89
imp 4775 89
imp 231 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 2533 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
spec 4788 1 1561
= 127 224
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 222 4796
imp 4797 89
= 127 241
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
imp 239 4803
imp 4804 89
= 634 264
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 261 4810
imp 4811 89
= 634 279
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 277 4817
imp 4818 89
= 634 297
imp 4820 89
all 4821
imp 4822 89
imp 4823 89
imp 295 4824
imp 4825 89
imp 4819 4826
imp 4812 4827
imp 1138 4828
all 4829
all 4830
all 4831
= 169 1145
imp 4833 89
all 4834
imp 4835 89
+ 1150 17
= 127 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4836 4842
imp 4843 89
imp 4844 89
imp 4832 4845
imp 4846 89
imp 4847 89
imp 4805 4848
imp 4849 89
imp 4850 89
imp 4798 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
spec 2435 17 1561
= 216 4500
imp 4858 89
all 4859
imp 4860 89
+ 4505 0
= 112 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 4861 4867
imp 4868 89
= 233 4357
imp 4870 89
all 4871
imp 4872 89
+ 4362 51
= 112 4874
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
imp 4873 4879
imp 4880 89
= 169 514
imp 4882 89
all 4883
imp 4884 89
* 1 514
+ 4886 17
= 627 4887
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 4885 4892
imp 4893 89
* 250 262
s 4895
= 7 4896
imp 4897 89
all 4898
imp 4899 89
* 1 4896
+ 4901 5
= 627 4902
imp 4903 89
all 4904
imp 4905 89
imp 4906 89
imp 4900 4907
imp 4908 89
* 289 262
s 4910
= 288 4911
imp 4912 89
all 4913
imp 4914 89
* 1 4911
+ 4916 18
= 627 4917
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
imp 4915 4922
imp 4923 89
imp 4909 4924
imp 4894 4925
imp 916 4926
all 4927
all 4928
all 4929
imp 4930 3380
imp 4931 89
imp 4932 89
imp 4881 4933
imp 4934 89
imp 4935 89
imp 4869 4936
imp 4937 89
spec 4854 5 1561
mp 4869 1561 1561
mp 4881 1561 1561
= 3664 1174
imp 4942 89
all 4943
imp 4944 89
* 676 627
s 4946
= 780 4947
imp 4948 89
all 4949
imp 4950 89
* 1 4947
+ 4952 112
= 634 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4951 4958
imp 4959 89
* 882 627
s 4961
= 7 4962
imp 4963 89
all 4964
imp 4965 89
* 1 4962
+ 4967 5
= 634 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4966 4973
imp 4974 89
* 1104 627
s 4976
= 3700 4977
imp 4978 89
all 4979
imp 4980 89
* 1 4977
+ 4982 135
= 634 4983
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
imp 4981 4988
imp 4989 89
imp 4975 4990
imp 4960 4991
imp 4945 4992
= 3719 1519
imp 4994 89
all 4995
imp 4996 89
* 678 634
s 4998
= 169 4999
imp 5000 89
all 5001
imp 5002 89
* 1 4999
+ 5004 17
= 805 5005
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
imp 5003 5010
imp 5011 89
* 964 634
s 5013
= 7 5014
imp 5015 89
all 5016
imp 5017 89
* 1 5014
+ 5019 5
= 805 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5018 5025
imp 5026 89
* 965 634
s 5028
= 288 5029
imp 5030 89
all 5031
imp 5032 89
* 1 5029
+ 5034 18
= 805 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5033 5040
imp 5041 89
imp 5027 5042
imp 5012 5043
imp 4997 5044
all 5045
* 249 805
s 5047
= 169 5048
imp 5049 89
all 5050
imp 5051 89
* 1 5048
+ 5053 17
= 838 5054
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
imp 5052 5059
imp 5060 89
* 250 805
s 5062
= 7 5063
imp 5064 89
all 5065
imp 5066 89
* 1 5063
+ 5068 5
= 838 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5067 5074
imp 5075 89
* 289 805
s 5077
= 288 5078
imp 5079 89
all 5080
imp 5081 89
* 1 5078
+ 5083 18
= 838 5084
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
imp 5082 5089
imp 5090 89
imp 5076 5091
imp 5061 5092
imp 2272 5093
all 5094
all 5095
spec 5096 17 1561
spec 5046 5 5097
spec 4993 1 5098
+ 805 1
= 5100 951
imp 5101 89
all 5102
imp 5103 89
= 3664 838
imp 5105 89
all 5106
imp 5107 89
= 3831 5
imp 5109 89
all 5110
imp 5111 89
imp 5112 3848
imp 5108 5113
spec 3861 634 3863
spec 5114 873 5115
mp 916 5116 1561
spec 102 634 1561
mp 5104 5117 5118
mp 1264 5099 5119
mp 4894 5120 1561
mp 4909 5121 1561
intro 5122
intro 5123
intro 5124
gen 5125
gen 5126
gen 5127
mp 4930 1561 5128
mp 3379 5129 1561
intro 5130
mp 4932 4941 5131
intro 5132
mp 4935 4940 5133
intro 5134
mp 4938 4939 5135
intro 5136
mp 4856 4857 5137
intro 5138
mp 2437 1561 5139
= 169 1425
imp 5141 89
all 5142
imp 5143 89
imp 643 395
imp 5144 5145
all 5146
all 5147
imp 5148 89
imp 4733 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
= 169 1825
imp 5157 89
all 5158
imp 5159 89
imp 5160 815
all 5161
all 5162
imp 5163 89
imp 2149 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
imp 5169 89
all 5170
imp 5171 89
imp 847 395
imp 798 5173
all 5174
all 5175
imp 5176 89
imp 794 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
all 5185
= 1480 807
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
imp 804 5191
imp 5192 89
imp 5193 395
imp 798 5194
all 5195
all 5196
imp 5197 89
imp 794 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
all 5206
all 5207
spec 830 17 1561
spec 5208 5 5209
spec 5186 882 5210
spec 5172 1610 5211
+ 127 634
s 5213
+ 5214 1
= 5215 2109
imp 5216 89
all 5217
imp 5218 89
+ 2114 5213
= 17 5220
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
imp 5219 5225
imp 5226 89
imp 5227 89
imp 2106 5228
imp 5229 89
imp 5230 89
imp 248 5231
imp 5232 89
imp 5233 89
imp 231 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 3777 306
all 5243
all 5244
all 5245
+ 262 805
s 5247
+ 5248 1
s 1425
* 5250 5
s 5251
= 5249 5252
imp 5253 89
all 5254
imp 5255 89
* 1 5252
+ 5257 5247
= 17 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
imp 5256 5263
imp 5264 89
imp 5265 89
imp 5246 5266
imp 5267 89
imp 5268 89
imp 248 5269
imp 5270 89
imp 5271 89
imp 231 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
= 112 224
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 222 5285
imp 5286 89
= 112 241
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
imp 239 5292
imp 5293 89
= 627 279
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
imp 277 5299
imp 5300 89
= 627 297
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 295 5306
imp 5307 89
imp 5301 5308
imp 4418 5309
imp 2102 5310
all 5311
all 5312
all 5313
= 112 5220
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5219 5319
imp 5320 89
imp 5321 89
imp 5314 5322
imp 5323 89
imp 5324 89
imp 5294 5325
imp 5326 89
imp 5327 89
imp 5287 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
spec 5278 5 1561
spec 5331 1 1561
* 51 127
s 5336
= 216 5337
imp 5338 89
all 5339
imp 5340 89
* 1 5337
+ 5342 0
= 262 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5341 5348
imp 5349 89
= 216 1095
imp 5351 89
all 5352
imp 5353 89
= 216 952
imp 5355 89
all 5356
imp 5357 89
* 51 262
s 5359
= 7 5360
imp 5361 89
all 5362
imp 5363 89
* 1 5360
+ 5365 5
= 627 5366
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 5364 5371
imp 5372 89
imp 5373 4525
imp 5358 5374
spec 5147 0 1561
spec 5375 0 5376
spec 329 1143 1561
mp 5354 5377 5378
mp 5350 5379 1561
mp 231 1561 5380
* 232 127
s 5382
= 233 5383
imp 5384 89
all 5385
imp 5386 89
* 1 5383
+ 5388 51
= 262 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5387 5394
imp 5395 89
= 233 1095
imp 5397 89
all 5398
imp 5399 89
= 233 952
imp 5401 89
all 5402
imp 5403 89
* 232 262
s 5405
= 7 5406
imp 5407 89
all 5408
imp 5409 89
* 1 5406
+ 5411 5
= 627 5412
imp 5413 89
all 5414
imp 5415 89
imp 5416 89
imp 5410 5417
imp 5418 89
imp 5419 4382
imp 5404 5420
spec 5147 51 1561
spec 5421 51 5422
= 216 873
imp 5424 89
all 5425
imp 5426 89
= 233 6
imp 5428 89
all 5429
imp 5430 89
imp 414 5431
spec 175 51 1561
spec 5432 1143 5433
spec 329 627 1561
mp 5427 5434 5435
mp 5400 5423 5436
mp 5396 5437 1561
mp 248 1561 5438
= 17 838
imp 5440 89
* 289 634
s 5442
= 288 5443
imp 5444 89
all 5445
imp 5446 89
* 1 5443
+ 5448 18
= 805 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5447 5454
imp 5455 89
+ 289 1
= 5457 1825
imp 5458 89
all 5459
imp 5460 89
+ 1104 1
= 5462 2098
imp 5463 89
all 5464
imp 5465 89
* 1104 805
s 5467
= 7 5468
imp 5469 89
all 5470
imp 5471 89
* 1 5468
+ 5473 5
= 838 5474
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
imp 5472 5479
imp 5480 89
* 1104 262
s 5482
= 7 5483
imp 5484 89
all 5485
imp 5486 89
* 1 5483
+ 5488 5
= 627 5489
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
imp 5487 5494
imp 5495 89
imp 5481 5496
imp 5466 5497
= 169 3773
imp 5499 89
all 5500
imp 5501 89
* 168 838
s 5503
= 7 5504
imp 5505 89
all 5506
imp 5507 89
* 1 5504
+ 5509 5
= 1480 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5508 5515
imp 5516 89
imp 5517 643
imp 5502 5518
all 5519
spec 5520 3862 1561
spec 5498 8 5521
= 5462 6
imp 5523 89
all 5524
imp 5525 89
imp 3848 5526
spec 175 3862 1561
spec 5527 1174 5528
mp 1523 5529 1561
mp 5461 5522 5530
* 250 634
s 5532
= 7 5533
imp 5534 89
all 5535
imp 5536 89
* 1 5533
+ 5538 5
= 805 5539
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
imp 5537 5544
imp 5545 89
* 249 634
s 5547
= 169 5548
imp 5549 89
all 5550
imp 5551 89
* 1 5548
+ 5553 17
= 805 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5552 5559
imp 5560 89
= 3664 2097
imp 5562 89
all 5563
imp 5564 89
* 676 805
s 5566
= 780 5567
imp 5568 89
all 5569
imp 5570 89
* 1 5567
+ 5572 112
= 838 5573
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 5571 5578
imp 5579 89
* 882 805
s 5581
= 7 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 5
= 838 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
= 3700 5468
imp 5596 89
all 5597
imp 5598 89
+ 5473 135
= 838 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5599 5605
imp 5606 89
imp 5595 5607
imp 5580 5608
imp 5565 5609
= 3719 2754
imp 5611 89
all 5612
imp 5613 89
* 678 838
s 5615
= 169 5616
imp 5617 89
all 5618
imp 5619 89
* 1 5616
+ 5621 17
= 1480 5622
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
imp 5620 5627
imp 5628 89
* 964 838
s 5630
= 7 5631
imp 5632 89
all 5633
imp 5634 89
* 1 5631
+ 5636 5
= 1480 5637
imp 5638 89
all 5639
imp 5640 89
imp 5641 89
imp 5635 5642
imp 5643 89
* 965 838
s 5645
= 288 5646
imp 5647 89
all 5648
imp 5649 89
* 1 5646
+ 5651 18
= 1480 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5650 5657
imp 5658 89
imp 5644 5659
imp 5629 5660
imp 5614 5661
all 5662
* 249 1480
s 5664
= 169 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 17
= 2096 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
* 250 1480
s 5679
= 7 5680
imp 5681 89
all 5682
imp 5683 89
* 1 5680
+ 5685 5
= 2096 5686
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5684 5691
imp 5692 89
* 289 1480
s 5694
= 288 5695
imp 5696 89
all 5697
imp 5698 89
* 1 5695
+ 5700 18
= 2096 5701
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
imp 5699 5706
imp 5707 89
imp 5693 5708
imp 5678 5709
imp 2875 5710
all 5711
all 5712
spec 5713 17 1561
spec 5663 5 5714
spec 5610 1 5715
mp 1523 5716 1561
= 780 1825
imp 5718 89
all 5719
imp 5720 89
all 5520
s 2871
= 169 5723
imp 5724 89
all 5725
imp 5726 89
* 168 1480
s 5728
= 7 5729
imp 5730 89
all 5731
imp 5732 89
* 1 5729
+ 5734 5
= 2096 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 5733 5740
imp 5741 89
imp 5742 814
imp 5727 5743
all 5744
all 5745
= 677 2098
imp 5747 89
all 5748
imp 5749 89
* 676 262
s 5751
= 7 5752
imp 5753 89
all 5754
imp 5755 89
* 1 5752
+ 5757 5
= 627 5758
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
imp 5756 5763
imp 5764 89
= 7 5567
imp 5766 89
all 5767
imp 5768 89
+ 5572 5
= 838 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5769 5775
imp 5776 89
imp 5765 5777
imp 5750 5778
imp 5746 5779
s 3090
= 169 5781
imp 5782 89
all 5783
imp 5784 89
* 168 2096
s 5786
= 7 5787
imp 5788 89
all 5789
imp 5790 89
* 1 5787
+ 5792 5
= 2715 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5791 5798
imp 5799 89
imp 5800 847
imp 5785 5801
all 5802
all 5803
imp 643 5517
imp 5502 5805
imp 5804 5806
all 5807
* 168 2715
s 5809
= 7 5810
imp 5811 89
all 5812
imp 5813 89
* 1 5810
+ 5815 5
= 2832 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5814 5821
imp 5822 89
imp 5823 5517
imp 626 5824
all 5825
all 5826
imp 814 5742
imp 855 5828
imp 5827 5829
all 5830
all 5831
* 168 2832
s 5833
= 7 5834
imp 5835 89
all 5836
imp 5837 89
* 1 5834
+ 5839 5
= 3020 5840
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
imp 5838 5845
imp 5846 89
= 2096 636
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 633 5852
imp 5853 89
imp 5847 5854
imp 626 5855
all 5856
all 5857
= 838 758
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 756 5863
imp 5864 89
imp 5865 5800
imp 855 5866
imp 5858 5867
all 5868
all 5869
all 5870
* 168 3020
s 5872
= 7 5873
imp 5874 89
all 5875
imp 5876 89
v n15
* 1 5873
+ 5879 5
= 5878 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5877 5885
imp 5886 89
imp 5887 643
imp 626 5888
all 5889
all 5890
imp 862 5823
imp 855 5892
imp 5891 5893
all 5894
all 5895
all 5896
all 5897
v n16
= 5899 840
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 837 5904
imp 5905 89
imp 5906 643
imp 626 5907
all 5908
all 5909
= 3020 636
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 633 5915
imp 5916 89
imp 862 5917
imp 855 5918
imp 5910 5919
all 5920
all 5921
all 5922
all 5923
all 5924
spec 871 634 1561
spec 5925 627 5926
spec 5898 127 5927
spec 5871 112 5928
spec 5832 1425 5929
spec 5808 17 5930
spec 5780 5 5931
mp 5722 5932 1561
= 780 250
imp 5934 89
all 5935
imp 5936 89
= 677 882
imp 5938 89
all 5939
imp 5940 89
= 677 5
imp 5942 89
all 5943
imp 5944 89
imp 3848 5945
imp 5941 5946
= 1370 17
imp 5948 89
all 5949
imp 5950 89
= 1370 5
imp 5952 89
all 5953
imp 5954 89
imp 108 5955
imp 5951 5956
all 5957
spec 125 168 1561
spec 5958 3862 5959
spec 5947 1425 5960
spec 102 168 1561
mp 5937 5961 5962
mp 1829 5963 1561
mp 5721 5933 5964
mp 271 5965 1561
mp 5561 5717 5966
= 3664 2098
imp 5968 89
all 5969
imp 5970 89
* 882 262
s 5972
= 7 5973
imp 5974 89
all 5975
imp 5976 89
* 1 5973
+ 5978 5
= 627 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5977 5984
imp 5985 89
imp 5986 5595
imp 5971 5987
imp 5746 5988
spec 5808 168 5930
spec 5989 1 5990
mp 5722 5991 1561
mp 1829 5992 1561
mp 286 5993 1561
mp 5546 5967 5994
mp 5456 5531 5995
intro 5996
= 780 1480
imp 5998 89
all 5999
imp 6000 89
= 3664 6
imp 6002 89
all 6003
imp 6004 89
imp 5945 6005
spec 175 168 1561
spec 6006 838 6007
= 113 1480
imp 6009 89
all 6010
imp 6011 89
imp 3230 89
imp 6013 5945
imp 750 6014
spec 210 17 1561
spec 6015 838 6016
= 780 1519
imp 6018 89
all 6019
imp 6020 89
= 677 6
imp 6022 89
all 6023
imp 6024 89
imp 6025 750
spec 437 17 1561
spec 6026 838 6027
imp 6005 5945
spec 437 168 1561
spec 6029 1174 6030
mp 1829 6031 1561
mp 6021 6028 6032
mp 6012 6017 6033
mp 5441 6034 1561
mp 6001 6008 6035
mp 1523 5997 6036
mp 304 1561 6037
intro 6038
s 2928
+ 6040 1
s 1931
* 6042 262
s 6043
= 6041 6044
imp 6045 89
all 6046
imp 6047 89
* 1 6044
+ 6049 2928
= 627 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6048 6055
imp 6056 89
subst 1655 17 838 1561 1939
+ 5 17
s 6059
+ 6060 1
s 2098
* 6062 262
s 6063
= 6061 6064
imp 6065 89
all 6066
imp 6067 89
* 1 6064
+ 6069 6059
= 627 6070
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
imp 6068 6075
imp 6076 89
* 1519 127
s 6078
= 169 6079
imp 6080 89
all 6081
imp 6082 89
* 1 6079
+ 6084 17
= 262 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6083 6090
imp 6091 89
= 1683 6079
imp 6093 89
all 6094
imp 6095 89
+ 6084 627
= 262 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6096 6102
imp 6103 89
* 2097 262
s 6105
= 1711 6106
imp 6107 89
all 6108
imp 6109 89
* 1 6106
+ 6111 634
= 627 6112
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
imp 6110 6117
imp 6118 89
= 7 6106
imp 6120 89
all 6121
imp 6122 89
+ 6111 5
= 627 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6123 6129
imp 6130 89
imp 6131 2927
imp 6119 6132
* 2754 627
s 6134
= 169 6135
imp 6136 89
all 6137
imp 6138 89
* 1 6135
+ 6140 17
= 634 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6139 6146
imp 6147 89
= 7 6135
imp 6149 89
all 6150
imp 6151 89
+ 6140 5
= 634 6153
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 6152 6158
imp 6159 89
imp 6160 104
imp 6148 6161
all 6162
= 7 5548
imp 6164 89
all 6165
imp 6166 89
+ 5553 5
= 805 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6167 6173
imp 6174 89
imp 6175 104
imp 5561 6176
all 6177
all 6178
= 838 264
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 261 6184
imp 6185 89
= 838 732
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 731 6191
imp 6192 89
imp 6193 104
imp 6186 6194
all 6195
all 6196
all 6197
spec 745 127 1561
spec 6198 112 6199
spec 6179 838 6200
spec 6163 262 6201
spec 6133 5 6202
* 1519 634
s 6204
= 1683 6205
imp 6206 89
all 6207
imp 6208 89
* 1 6205
+ 6210 627
= 805 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6209 6216
imp 6217 89
= 3880 1825
imp 6219 89
all 6220
imp 6221 89
= 3914 2098
imp 6223 89
all 6224
imp 6225 89
* 2097 805
s 6227
= 7 6228
imp 6229 89
all 6230
imp 6231 89
* 1 6228
+ 6233 5
= 838 6234
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
imp 6232 6239
imp 6240 89
imp 6241 6131
imp 6226 6242
spec 5520 838 1561
spec 6243 262 6244
= 3914 2097
imp 6246 89
all 6247
imp 6248 89
imp 3922 3922
imp 6249 6250
+ 2754 1
= 6252 17
imp 6253 89
all 6254
imp 6255 89
= 6252 5
imp 6257 89
all 6258
imp 6259 89
imp 108 6260
imp 6256 6261
all 6262
spec 125 1174 1561
spec 6263 1174 6264
spec 6251 1425 6265
spec 92 1174 1561
mp 3911 6266 6267
spec 102 1174 1561
mp 6222 6268 6269
mp 6222 6245 6270
mp 6218 6271 1561
mp 6104 6203 6272
* 6 262
s 6274
= 780 6275
imp 6276 89
all 6277
imp 6278 89
* 1 6275
+ 6280 112
= 627 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6279 6286
imp 6287 89
subst 6288 17 838 1561 1561
mp 6092 6273 6289
+ 634 5
s 6291
+ 6292 1
= 6293 6064
imp 6294 89
all 6295
imp 6296 89
+ 6069 6291
= 627 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6297 6303
imp 6304 89
* 1825 127
s 6306
= 7 6307
imp 6308 89
all 6309
imp 6310 89
* 1 6307
+ 6312 5
= 262 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6311 6318
imp 6319 89
= 3867 6307
imp 6321 89
all 6322
imp 6323 89
+ 6312 838
= 262 6325
imp 6326 89
all 6327
imp 6328 89
imp 6329 89
imp 6324 6330
imp 6331 89
* 2098 262
s 6333
= 3880 6334
imp 6335 89
all 6336
imp 6337 89
* 1 6334
+ 6339 1480
= 627 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
= 7 6334
imp 6348 89
all 6349
imp 6350 89
+ 6339 5
= 627 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
= 838 1
imp 6359 6360
imp 6347 6361
* 3773 627
s 6363
= 169 6364
imp 6365 89
all 6366
imp 6367 89
* 1 6364
+ 6369 17
= 634 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6368 6375
imp 6376 89
= 7 6364
imp 6378 89
all 6379
imp 6380 89
+ 6369 5
= 634 6382
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
imp 6381 6387
imp 6388 89
imp 6389 104
imp 6377 6390
all 6391
spec 6179 1174 6200
spec 6392 805 6393
spec 6362 1 6394
* 1825 634
s 6396
= 3867 6397
imp 6398 89
all 6399
imp 6400 89
* 1 6397
+ 6402 838
= 805 6403
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 6401 6408
imp 6409 89
+ 1825 1
= 6411 1825
imp 6412 89
all 6413
imp 6414 89
+ 2098 1
= 6416 2098
imp 6417 89
all 6418
imp 6419 89
* 2098 805
s 6421
= 7 6422
imp 6423 89
all 6424
imp 6425 89
* 1 6422
+ 6427 5
= 838 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6426 6433
imp 6434 89
imp 6435 6359
imp 6420 6436
spec 5520 1174 1561
spec 6437 805 6438
spec 92 1425 1561
mp 6415 6439 6440
mp 6410 6441 1561
mp 6332 6395 6442
* 1931 262
s 6444
= 169 6445
imp 6446 89
all 6447
imp 6448 89
* 1 6445
+ 6450 17
= 627 6451
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 6449 6456
imp 6457 89
subst 6458 17 838 1561 1561
mp 6320 6443 6459
subst 6305 805 1 6460 1561
subst 6077 262 5 6290 6461
subst 6057 838 17 6058 6462
mp 304 1561 6463
intro 6464
mp 5441 6039 6465
intro 6466
dne 6467
intro 6468
intro 6469
intro 6470
gen 6471
gen 6472
gen 6473
mp 1833 1561 6474
mp 4733 6475 1561
intro 6476
mp 4736 5439 6477
intro 6478
mp 4739 5381 6479
intro 6480
mp 4742 5335 6481
intro 6482
mp 5333 5334 6483
intro 6484
intro 6485
mp 5148 1561 1561
intro 6487
intro 6488
mp 5150 1561 6489
intro 6490
dne 6491
mp 5148 6486 6492
intro 6493
mp 4733 1561 1561
intro 6495
intro 6496
mp 5150 1561 6497
intro 6498
dne 6499
mp 4733 6494 6500
intro 6501
mp 5151 6502 1561
mp 5280 1561 6503
intro 6504
gen 6505
mp 5153 1561 6506
intro 6507
dne 6508
mp 5242 1561 6509
intro 6510
gen 6511
mp 5156 5212 6512
intro 6513
dne 6514
mp 4748 5140 6515
intro 6516
mp 4751 4791 6517
intro 6518
mp 4790 1561 6519
intro 6520
gen 6521
mp 3381 3395 6522
intro 6523
dne 6524
intro 6525
mp 897 1561 1561
intro 6527
intro 6528
mp 899 1561 6529
intro 6530
dne 6531
mp 897 6526 6532
intro 6533
mp 881 1561 1561
intro 6535
intro 6536
mp 899 1561 6537
intro 6538
dne 6539
mp 881 6534 6540
intro 6541
mp 900 1561 1561
intro 6543
intro 6544
mp 902 1561 6545
intro 6546
dne 6547
mp 900 6542 6548
intro 6549
mp 902 1561 4314
intro 6551
dne 6552
mp 248 6550 6553
intro 6554
mp 903 1561 1561
intro 6556
intro 6557
mp 905 1561 6558
intro 6559
dne 6560
mp 903 6555 6561
intro 6562
mp 905 1561 4330
intro 6564
dne 6565
mp 231 6563 6566
intro 6567
mp 906 6568 1561
mp 4754 1561 6569
intro 6570
gen 6571
mp 908 1561 6572
intro 6573
dne 6574
mp 4718 1561 6575
intro 6576
gen 6577
mp 911 1561 6578
intro 6579
dne 6580
intro 6581
gen 6582
gen 6583
mp 1004 4685 6584
intro 6585
imp 6175 89
all 6587
imp 847 89
all 6589
imp 6590 89
= 1480 388
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 377 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
all 6601
spec 405 627 1561
spec 6602 262 6603
spec 6591 5 6604
= 7 514
imp 6606 89
all 6607
imp 6608 89
+ 4886 5
= 627 6610
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 6609 6615
imp 6616 89
= 169 4947
imp 6618 89
all 6619
imp 6620 89
+ 4952 17
= 634 6622
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 6621 6627
imp 6628 89
= 7 4947
imp 6630 89
all 6631
imp 6632 89
+ 4952 5
= 634 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6633 6639
imp 6640 89
imp 6641 104
imp 6629 6642
= 7 4999
imp 6644 89
all 6645
imp 6646 89
+ 5004 5
= 805 6648
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 6647 6653
imp 6654 89
imp 6655 104
imp 5012 6656
all 6657
= 7 5048
imp 6659 89
all 6660
imp 6661 89
+ 5053 5
= 838 6663
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
imp 6662 6668
imp 6669 89
imp 6670 104
imp 5061 6671
all 6672
all 6673
= 1480 264
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 261 6679
imp 6680 89
= 1480 732
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 731 6686
imp 6687 89
imp 6688 104
imp 6681 6689
all 6690
all 6691
all 6692
spec 745 262 1561
spec 6693 127 6694
spec 6674 17 6695
spec 6658 1 6696
spec 6643 5 6697
= 780 127
imp 6699 89
all 6700
imp 6701 89
= 677 262
imp 6703 89
all 6704
imp 6705 89
imp 5777 6641
imp 6706 6707
imp 5517 814
imp 798 6709
all 6710
spec 6711 17 1561
spec 6708 1 6712
mp 6702 6713 1561
mp 6175 6714 1561
mp 6617 6698 6715
mp 4894 6716 1561
subst 5777 1 5 6717 1561
mp 5561 1561 6718
intro 6719
gen 6720
mp 6588 6605 6721
intro 6722
dne 6723
intro 6724
intro 6725
intro 6726
gen 6727
gen 6728
gen 6729
gen 6730
gen 6731
gen 6732
gen 6733
mp 872 6586 6734
intro 6735
imp 494 453
imp 414 6737
all 6738
+ 262 17
+ 6740 1
= 6741 5
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 6739 6746
imp 6747 89
imp 6748 89
imp 414 6749
imp 6750 89
imp 6751 89
all 6752
+ 2199 1
= 6754 5
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
imp 456 6759
imp 6760 89
imp 6761 89
imp 414 6762
imp 6763 89
imp 6764 89
all 6765
imp 6766 89
spec 466 113 1561
spec 6767 5 6768
= 169 634
imp 6770 89
all 6771
imp 6772 89
imp 6773 5173
all 6774
all 6775
imp 6776 89
imp 1241 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 814 765
imp 798 6786
all 6787
all 6788
imp 6789 89
all 6790
+ 262 1
= 6792 5
imp 6793 89
all 6794
imp 6795 89
= 8 262
imp 6797 89
all 6798
imp 6799 89
imp 6800 453
imp 414 6801
all 6802
+ 627 1
= 6804 5
imp 6805 89
all 6806
imp 6807 89
imp 847 765
imp 6773 6809
all 6810
all 6811
imp 6812 89
all 6813
imp 6814 89
imp 6808 6815
imp 6803 6816
imp 414 6817
+ 634 1
= 6819 5
imp 6820 89
all 6821
imp 6822 89
imp 5517 765
imp 626 6824
all 6825
all 6826
imp 6827 89
all 6828
imp 6829 89
imp 6823 6830
imp 456 6831
imp 414 6832
all 6833
= 5100 5
imp 6835 89
all 6836
imp 6837 89
imp 5854 765
imp 626 6839
all 6840
all 6841
imp 6842 89
all 6843
imp 6844 89
imp 6838 6845
imp 456 6846
imp 414 6847
all 6848
all 6849
spec 778 127 1561
spec 6850 112 6851
spec 6834 17 6852
spec 6818 1 6853
mp 414 6854 1561
mp 6739 6855 1561
= 6792 6740
imp 6857 89
all 6858
imp 6859 89
= 6804 2199
imp 6861 89
all 6862
imp 6863 89
imp 6758 6808
imp 6864 6865
= 6819 17
imp 6867 89
all 6868
imp 6869 89
imp 108 6823
imp 6870 6871
all 6872
spec 125 127 1561
spec 6873 1653 6874
spec 6866 1 6875
= 1653 1653
spec 6858 5 1561
refl 1653
law 6879
mp 6877 6878 6880
intro 6881
mp 6860 6876 6882
mp 6745 6883 1561
mp 6796 6856 6884
= 169 805
imp 6886 89
all 6887
imp 6888 89
imp 5517 395
imp 6889 6890
all 6891
all 6892
imp 6893 89
imp 1382 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
* 678 112
s 6903
= 677 6904
imp 6905 89
all 6906
imp 6907 89
* 1 6904
+ 6909 127
= 5 6910
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
= 7 511
imp 6918 89
all 6919
imp 6920 89
* 1 511
+ 6922 5
= 127 6923
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 6921 6928
imp 6929 89
= 112 6923
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6921 6935
imp 6936 89
imp 6930 6937
imp 6773 6938
all 6939
all 6940
imp 6941 89
imp 6917 6942
imp 6943 89
imp 6944 89
all 6945
imp 6800 546
imp 414 6947
all 6948
= 8 627
imp 6950 89
all 6951
imp 6952 89
imp 6953 612
imp 414 6954
all 6955
* 1143 127
s 6957
= 169 6958
imp 6959 89
all 6960
imp 6961 89
* 1 6958
+ 6963 17
= 5 6964
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 6962 6969
imp 6970 89
= 262 636
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 633 6976
imp 6977 89
imp 6978 650
imp 6889 6979
all 6980
all 6981
imp 6982 89
imp 6971 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 449 6988
imp 6956 6989
imp 608 6990
imp 449 498
imp 414 6992
all 6993
= 5 4887
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 4885 6999
imp 7000 89
= 627 807
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 804 7006
imp 7007 89
= 112 807
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 804 7013
imp 7014 89
imp 7008 7015
imp 626 7016
all 7017
all 7018
imp 7019 89
imp 7001 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 494 7025
imp 6994 7026
imp 490 7027
all 7028
spec 666 1 1561
spec 665 5 7030
spec 7029 112 7031
spec 6991 17 7032
mp 410 7033 1561
mp 6949 7034 1561
= 6754 17
imp 7036 89
all 7037
imp 7038 89
= 113 2199
imp 7040 89
all 7041
imp 7042 89
+ 634 127
= 128 7044
imp 7045 89
all 7046
imp 7047 89
+ 7044 1
= 7049 5
imp 7050 89
all 7051
imp 7052 89
imp 7053 750
imp 7048 7054
= 6792 17
imp 7056 89
all 7057
imp 7058 89
imp 108 6796
imp 7059 7060
all 7061
spec 125 17 1561
spec 7062 6740 7063
spec 7055 5 7064
+ 17 262
= 7066 6740
spec 7041 262 1561
spec 1611 262 1612
mp 7067 7068 7069
intro 7070
mp 7043 7065 7071
mp 7039 7072 1561
mp 117 7035 7073
= 169 838
imp 7075 89
all 7076
imp 7077 89
imp 5742 395
imp 7078 7079
all 7080
all 7081
imp 7082 89
imp 2183 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 7088 89
all 7089
imp 7090 89
spec 7089 1 1561
imp 847 6937
imp 6773 7093
all 7094
all 7095
imp 7096 89
imp 6917 7097
imp 7098 89
spec 6897 17 1561
mp 6917 1561 1561
= 780 805
imp 7102 89
all 7103
imp 7104 89
= 262 4120
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
imp 4119 7110
imp 7111 89
= 127 4120
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 4119 7117
imp 7118 89
imp 7112 7119
imp 7105 7120
= 262 807
imp 7122 89
all 7123
imp 7124 89
imp 7125 89
imp 804 7126
imp 7127 89
imp 7008 7128
imp 7078 7129
all 7130
spec 7131 5 1561
spec 7121 1 7132
mp 6773 7133 1561
= 7 3779
imp 7135 89
all 7136
imp 7137 89
+ 3784 5
= 1480 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7138 7144
imp 7145 89
imp 7146 7112
imp 7105 7147
imp 5742 7008
imp 7078 7149
all 7150
spec 7151 5 1561
spec 7148 1 7152
mp 6773 7153 1561
mp 847 7154 1561
mp 6930 7134 7155
intro 7156
intro 7157
gen 7158
gen 7159
mp 7096 7101 7160
intro 7161
mp 7099 7100 7162
intro 7163
mp 6899 7092 7164
intro 7165
intro 7166
mp 6941 1561 1561
intro 7168
intro 7169
mp 6943 1561 7170
intro 7171
dne 7172
mp 6941 7167 7173
intro 7174
intro 7101
intro 7176
mp 6943 1561 7177
intro 7178
dne 7179
mp 6917 7175 7180
intro 7181
mp 6944 7182 1561
mp 7091 1561 7183
intro 7184
gen 7185
mp 6946 7074 7186
intro 7187
dne 7188
mp 6902 1561 7189
intro 7190
gen 7191
mp 6791 6885 7192
intro 7193
dne 7194
intro 7195
mp 6745 1561 1561
intro 7197
intro 7198
mp 6747 1561 7199
intro 7200
dne 7201
mp 6745 7196 7202
intro 7203
mp 6739 1561 1561
intro 7205
intro 7206
mp 6747 1561 7207
intro 7208
dne 7209
mp 6739 7204 7210
intro 7211
mp 6748 1561 1561
intro 7213
intro 7214
mp 6750 1561 7215
intro 7216
dne 7217
mp 6748 7212 7218
intro 7219
mp 414 1561 1561
intro 7221
intro 7222
mp 6750 1561 7223
intro 7224
dne 7225
mp 414 7220 7226
intro 7227
mp 6751 7228 1561
mp 6785 1561 7229
intro 7230
gen 7231
mp 6753 6769 7232
intro 7233
dne 7234
gen 7235
gen 7236
gen 7237
gen 7238
mp 831 6736 7239
intro 7240
= 169 127
imp 7242 89
all 7243
imp 7244 89
imp 814 6937
imp 7245 7246
all 7247
all 7248
imp 7249 89
all 7250
imp 7251 89
imp 449 7252
all 7253
= 25 17
imp 7255 89
all 7256
imp 7257 89
spec 7253 5 1561
spec 92 5 1561
mp 7258 7259 7260
intro 7261
= 169 676
imp 7263 89
all 7264
imp 7265 89
imp 7266 7246
all 7267
all 7268
imp 7269 89
all 7270
imp 7271 89
imp 553 7272
imp 7253 7273
all 7274
= 2 17
imp 7276 89
all 7277
imp 7278 89
= 169 0
imp 7280 89
all 7281
imp 7282 89
imp 7283 766
all 7284
all 7285
imp 7286 89
all 7287
imp 7288 89
imp 7279 7289
ind 7253
= 627 6923
imp 7292 89
all 7293
imp 7294 89
imp 7295 89
imp 6921 7296
imp 7297 89
= 0 388
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 377 7303
imp 7304 89
imp 7298 7305
imp 7283 7306
all 7307
all 7308
spec 7287 0 1561
= 169 17
imp 7311 89
all 7312
imp 7313 89
spec 181 5 1561
= 780 0
imp 7316 89
all 7317
imp 7318 89
= 780 5
imp 7320 89
all 7321
imp 7322 89
imp 97 7323
imp 7319 7324
= 677 17
imp 7326 89
all 7327
imp 7328 89
imp 108 5945
imp 7329 7330
all 7331
spec 125 6 1561
spec 7332 0 7333
spec 7325 5 7334
mp 7283 7335 1561
spec 97 5 1561
mp 7279 7336 7337
mp 7314 7315 7338
intro 7339
dne 7340
intro 7341
intro 7342
gen 7343
gen 7344
mp 7309 7310 7345
intro 7346
intro 7347
mp 7290 7291 7348
mp 449 1561 1561
= 169 678
imp 7351 89
all 7352
imp 7353 89
imp 847 650
imp 7354 7355
all 7356
all 7357
imp 7358 89
all 7359
imp 7360 89
imp 4127 89
all 7362
imp 814 89
all 7364
imp 7365 89
= 838 388
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 377 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
all 7376
spec 405 262 1561
spec 7377 127 7378
spec 7366 5 7379
= 169 1143
imp 7381 89
all 7382
imp 7383 89
imp 5517 7015
imp 7384 7385
all 7386
all 7387
imp 7388 89
all 7389
imp 7390 89
= 169 5752
imp 7392 89
all 7393
imp 7394 89
+ 5757 17
= 5 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7395 7401
imp 7402 89
imp 7128 7015
imp 798 7404
all 7405
all 7406
imp 7407 89
imp 7403 7408
imp 7409 89
imp 7410 89
all 7411
= 216 262
imp 7413 89
all 7414
imp 7415 89
= 59 627
imp 7417 89
all 7418
imp 7419 89
imp 6800 7420
imp 414 7421
all 7422
* 678 627
s 7424
= 169 7425
imp 7426 89
all 7427
imp 7428 89
* 1 7425
+ 7430 17
= 5 7431
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
imp 7429 7436
imp 7437 89
= 627 840
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 837 7443
imp 7444 89
= 112 840
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 837 7450
imp 7451 89
imp 7445 7452
imp 6773 7453
all 7454
all 7455
imp 7456 89
imp 7438 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
imp 6800 7462
imp 7423 7463
imp 7416 7464
= 216 627
imp 7466 89
all 7467
imp 7468 89
= 59 634
imp 7470 89
all 7471
imp 7472 89
imp 449 7473
imp 414 7474
all 7475
= 5 5554
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 5552 7481
imp 7482 89
= 634 5510
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 5508 7488
imp 7489 89
= 112 5510
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 5508 7495
imp 7496 89
imp 7490 7497
imp 626 7498
all 7499
all 7500
imp 7501 89
imp 7483 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
imp 6953 7507
imp 7476 7508
imp 7469 7509
all 7510
= 805 636
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 633 7516
imp 7517 89
imp 7518 650
imp 626 7519
all 7520
all 7521
imp 7522 89
imp 622 7523
imp 7524 89
imp 7525 89
all 7526
imp 7527 89
imp 449 7528
imp 615 7529
imp 608 7530
all 7531
all 7532
spec 666 5 1561
spec 7533 112 7534
spec 7511 17 7535
spec 7465 1 7536
mp 490 7537 1561
= 8 634
imp 7539 89
all 7540
imp 7541 89
imp 7542 7420
imp 414 7543
spec 7544 1 1561
mp 414 7545 1561
= 128 627
imp 7547 89
all 7548
imp 7549 89
= 25 262
imp 7551 89
all 7552
imp 7553 89
imp 6796 108
imp 7554 7555
spec 125 1 1561
spec 124 112 7557
spec 7556 262 7558
mp 494 7559 1561
mp 7550 7560 1561
mp 6953 7546 7561
intro 7562
intro 7563
gen 7564
mp 501 7538 7565
= 6819 127
imp 7567 89
all 7568
imp 7569 89
= 25 805
imp 7571 89
all 7572
imp 7573 89
imp 6838 108
imp 7574 7575
spec 124 627 7557
spec 7576 112 7577
= 7 3670
imp 7579 89
all 7580
imp 7581 89
+ 3675 5
= 805 7583
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
imp 7582 7588
imp 7589 89
= 8 805
imp 7591 89
all 7592
imp 7593 89
imp 7590 7594
= 8 838
imp 7596 89
all 7597
imp 7598 89
imp 847 7599
all 7600
= 8 1480
imp 7602 89
all 7603
imp 7604 89
imp 6598 7605
all 7606
all 7607
spec 671 627 1561
spec 7608 262 7609
spec 7601 17 7610
spec 7595 1 7611
mp 4127 7612 1561
mp 7542 7578 7613
mp 7570 7614 1561
mp 494 7566 7615
= 169 873
imp 7617 89
all 7618
imp 7619 89
imp 5742 7452
imp 7620 7621
all 7622
all 7623
imp 7624 89
all 7625
imp 7626 89
spec 7625 1 1561
= 5 262
imp 7629 89
= 780 634
imp 7631 89
all 7632
imp 7633 89
= 627 6663
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 6662 7639
imp 7640 89
= 127 6663
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 6662 7646
imp 7647 89
imp 7641 7648
imp 7634 7649
= 262 5510
imp 7651 89
all 7652
imp 7653 89
imp 7654 89
imp 5508 7655
imp 7656 89
imp 7490 7657
imp 6889 7658
all 7659
spec 7660 5 1561
spec 7650 1 7661
mp 798 7662 1561
= 7 5665
imp 7664 89
all 7665
imp 7666 89
+ 5670 5
= 2096 7668
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 7667 7673
imp 7674 89
imp 7675 7641
imp 7634 7676
imp 5800 7490
imp 6889 7678
all 7679
spec 7680 5 1561
spec 7677 1 7681
mp 798 7682 1561
mp 5517 7683 1561
mp 7128 7663 7684
intro 7685
= 25 627
imp 7687 89
all 7688
imp 7689 89
imp 2653 89
imp 7691 7323
imp 121 7692
spec 210 5 1561
spec 7693 262 7694
= 780 6
imp 7696 89
all 7697
imp 7698 89
imp 7699 121
spec 437 5 1561
spec 7700 262 7701
mp 7384 7702 1561
mp 7690 7695 7703
mp 7630 7704 1561
mp 798 7686 7705
mp 7015 1561 7706
intro 7707
* 6 805
s 7709
= 169 7710
imp 7711 89
all 7712
imp 7713 89
* 1 7710
+ 7715 17
= 127 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7714 7721
imp 7722 89
subst 1962 5 262 1561 2021
* 1143 838
s 7725
= 7 7726
imp 7727 89
all 7728
imp 7729 89
* 1 7726
+ 7731 5
= 1480 7732
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
imp 7730 7737
imp 7738 89
* 873 805
s 7740
= 7 7741
imp 7742 89
all 7743
imp 7744 89
* 1 7741
+ 7746 5
= 127 7747
imp 7748 89
all 7749
imp 7750 89
imp 7751 89
imp 7745 7752
imp 7753 89
= 677 7726
imp 7755 89
all 7756
imp 7757 89
+ 7731 127
= 1480 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7758 7764
imp 7765 89
* 873 1480
s 7767
= 1370 7768
imp 7769 89
all 7770
imp 7771 89
* 1 7768
+ 7773 262
= 2096 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7772 7779
imp 7780 89
= 7 7768
imp 7782 89
all 7783
imp 7784 89
+ 7773 5
= 2096 7786
imp 7787 89
all 7788
imp 7789 89
imp 7790 89
imp 7785 7791
imp 7792 89
imp 7793 3017
imp 7781 7794
* 951 2096
s 7796
= 169 7797
imp 7798 89
all 7799
imp 7800 89
* 1 7797
+ 7802 17
= 2715 7803
imp 7804 89
all 7805
imp 7806 89
imp 7807 89
imp 7801 7808
imp 7809 89
= 7 7797
imp 7811 89
all 7812
imp 7813 89
+ 7802 5
= 2715 7815
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 7814 7820
imp 7821 89
imp 7822 104
imp 7810 7823
all 7824
* 249 2715
s 7826
= 169 7827
imp 7828 89
all 7829
imp 7830 89
* 1 7827
+ 7832 17
= 2832 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7831 7838
imp 7839 89
= 7 7827
imp 7841 89
all 7842
imp 7843 89
+ 7832 5
= 2832 7845
imp 7846 89
all 7847
imp 7848 89
imp 7849 89
imp 7844 7850
imp 7851 89
imp 7852 104
imp 7840 7853
all 7854
all 7855
= 3020 264
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 261 7861
imp 7862 89
= 3020 732
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 731 7868
imp 7869 89
imp 7870 104
imp 7863 7871
all 7872
all 7873
all 7874
spec 745 838 1561
spec 7875 805 7876
spec 7856 262 7877
spec 7825 112 7878
spec 7795 1 7879
mp 7766 7880 1561
mp 7739 7881 1561
subst 7754 112 1 7882 1561
intro 7883
* 6 1480
s 7885
= 169 7886
imp 7887 89
all 7888
imp 7889 89
* 1 7886
+ 7891 17
= 2096 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7890 7897
imp 7898 89
= 1 627
refl 262
law 7901
subst 7900 262 5 7724 7902
subst 7899 5 262 7903 1561
mp 7739 7884 7904
subst 7723 262 5 7724 7905
mp 7015 1561 7906
intro 7907
mp 7630 7708 7908
intro 7909
dne 7910
intro 7911
intro 7912
gen 7913
gen 7914
mp 7388 7628 7915
intro 7916
intro 7917
mp 7407 1561 1561
intro 7919
intro 7920
mp 7409 1561 7921
intro 7922
dne 7923
mp 7407 7918 7924
intro 7925
mp 7403 1561 1561
intro 7927
intro 7928
mp 7409 1561 7929
intro 7930
dne 7931
mp 7403 7926 7932
intro 7933
mp 7410 7934 1561
mp 7627 1561 7935
intro 7936
gen 7937
mp 7412 7616 7938
intro 7939
dne 7940
mp 7391 1561 7941
intro 7942
gen 7943
mp 7363 7380 7944
intro 7945
dne 7946
mp 7361 1561 7947
intro 7948
gen 7949
mp 7251 7350 7950
intro 7951
dne 7952
intro 7953
= 25 168
imp 7955 89
all 7956
imp 7957 89
imp 186 108
imp 7958 7959
spec 124 193 7557
spec 7960 17 7961
spec 102 1 1561
mp 102 7962 7963
mp 553 7964 1561
mp 449 7954 7965
intro 7966
intro 7967
gen 7968
mp 7275 7349 7969
mp 7254 7262 7970
intro 7971
intro 7972
intro 7973
gen 7974
gen 7975
gen 7976
gen 7977
mp 779 7241 7978
intro 7979
+ 585 5
= 7981 262
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
imp 731 7986
imp 7987 89
+ 585 17
= 7989 262
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 261 7994
imp 7995 89
= 780 5752
imp 7997 89
all 7998
imp 7999 89
* 5752 1
+ 8001 112
= 8002 627
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 8000 8007
imp 8008 89
+ 8001 5
= 8010 627
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 5756 8015
imp 8016 89
imp 8017 2653
imp 8009 8018
* 7425 1
+ 8020 17
= 8021 634
imp 8022 89
all 8023
imp 8024 89
imp 8025 89
imp 7429 8026
imp 8027 89
= 7 7425
imp 8029 89
all 8030
imp 8031 89
+ 8020 5
= 8033 634
imp 8034 89
all 8035
imp 8036 89
imp 8037 89
imp 8032 8038
imp 8039 89
imp 8040 104
imp 8028 8041
all 8042
= 702 805
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 701 8048
imp 8049 89
= 359 805
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 357 8055
imp 8056 89
imp 8057 104
imp 8050 8058
all 8059
all 8060
spec 721 127 1561
spec 8061 372 8062
spec 8043 5 8063
spec 8019 1 8064
imp 5765 8017
* 629 1
+ 8067 5
= 8068 634
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 633 8073
imp 8074 89
imp 643 8075
all 8076
= 805 388
imp 8078 89
all 8079
imp 8080 89
imp 8081 89
imp 377 8082
imp 8083 89
= 379 805
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 377 8089
imp 8090 89
imp 8084 8091
all 8092
all 8093
spec 726 127 1561
spec 8094 112 8095
spec 8077 17 8096
spec 8066 5 8097
mp 271 8098 1561
mp 7996 8065 8099
spec 8066 1 8097
mp 739 8101 1561
mp 7988 8100 8102
intro 8103
intro 8104
gen 8105
gen 8106
gen 8107
gen 8108
gen 8109
mp 746 7980 8110
intro 8111
mp 377 1561 1561
intro 8113
intro 8114
mp 394 1561 8115
intro 8116
dne 8117
mp 377 1561 8118
mp 392 1561 1561
intro 8120
intro 8121
mp 394 1561 8122
intro 8123
dne 8124
spec 7991 1 1561
* 257 5
+ 8127 17
= 8128 1
subst 2930 127 388 1561 2932
= 8128 42
= 585 263
spec 66 373 1561
spec 8132 1 8133
refl 379
law 8135
subst 8131 378 387 8134 8136
subst 8129 388 127 8130 8137
mp 380 8126 8138
intro 8139
mp 7993 1561 8140
intro 8141
gen 8142
mp 391 8125 8143
intro 8144
dne 8145
mp 383 8119 8146
intro 8147
intro 8148
gen 8149
gen 8150
gen 8151
gen 8152
mp 727 8112 8153
intro 8154
imp 688 89
all 8156
+ 683 17
= 684 8158
= 1941 1610
imp 8160 2925
+ 1 262
= 8162 13
= 262 5
imp 8163 8164
all 8165
spec 46 112 1561
spec 8166 17 8167
spec 8161 683 8168
+ 3365 127
= 8170 1
* 678 1
+ 8172 112
+ 3365 112
= 8173 8174
imp 449 2653
imp 121 8176
spec 214 5 1561
spec 8177 1 8178
= 780 678
imp 8180 89
all 8181
imp 8182 89
= 677 1143
imp 8184 89
all 8185
imp 8186 89
+ 921 112
= 8188 627
+ 8172 127
= 8190 627
imp 8191 204
imp 8189 8192
imp 8187 8193
= 1370 873
imp 8195 89
all 8196
imp 8197 89
+ 1144 127
= 8199 634
* 1143 1
+ 8201 262
= 8202 634
imp 8203 204
imp 8200 8204
imp 8198 8205
all 8206
= 1683 951
imp 8208 89
all 8209
imp 8210 89
+ 1489 262
= 8212 805
* 873 1
+ 8214 17
= 8215 805
imp 8216 204
imp 8213 8217
imp 8211 8218
all 8219
all 8220
= 677 1174
imp 8222 89
all 8223
imp 8224 89
+ 2239 112
= 8226 838
* 951 1
+ 8228 17
= 8229 838
imp 8230 204
imp 8227 8231
imp 8225 8232
all 8233
all 8234
all 8235
= 684 1480
= 687 1480
imp 8238 204
imp 8237 8239
imp 682 8240
all 8241
all 8242
all 8243
all 8244
spec 696 262 1561
spec 8245 127 8246
spec 8236 17 8247
spec 8221 112 8248
spec 8207 1 8249
spec 8194 5 8250
mp 8183 8251 1561
mp 688 8252 1561
mp 685 8253 1561
mp 108 8179 8254
= 1370 1143
imp 8256 89
all 8257
imp 8258 89
= 8170 627
= 8173 627
imp 8261 449
imp 8260 8262
imp 8259 8263
= 1683 873
imp 8265 89
all 8266
imp 8267 89
+ 1144 262
= 8269 634
+ 8201 127
= 8271 634
imp 8272 204
imp 8270 8273
imp 8268 8274
all 8275
= 1711 951
imp 8277 89
all 8278
imp 8279 89
+ 1489 627
= 8281 805
imp 8282 8217
imp 8280 8283
all 8284
all 8285
spec 8236 112 8247
spec 8286 17 8287
spec 8276 5 8288
spec 8264 1 8289
mp 682 8290 1561
mp 685 8291 1561
mp 688 8292 1561
mp 204 8255 8293
subst 1962 5 1 8294 2021
subst 2654 1 5 8295 2658
refl 8158
law 8297
subst 8175 5 1 8296 8298
= 1 8188
refl 687
law 8301
subst 8300 687 262 1561 8302
subst 2927 687 8158 8299 8303
subst 8171 262 8158 8304 1561
mp 8159 8169 8305
mp 2714 1561 8306
intro 8307
gen 8308
mp 8157 1561 8309
intro 8310
dne 8311
mp 37 1561 8312
intro 8313
gen 8314
mp 705 1561 8315
intro 8316
dne 8317
intro 8318
mp 713 1561 1561
intro 8320
intro 8321
mp 715 1561 8322
intro 8323
dne 8324
mp 713 8319 8325
intro 8326
mp 357 1561 1561
intro 8328
intro 8329
mp 715 1561 8330
intro 8331
dne 8332
mp 357 8327 8333
intro 8334
mp 716 8335 1561
intro 8336
mp 706 1561 1561
intro 8338
intro 8339
mp 708 1561 8340
intro 8341
dne 8342
mp 706 8337 8343
intro 8344
mp 701 1561 1561
intro 8346
intro 8347
mp 708 1561 8348
intro 8349
dne 8350
mp 701 8345 8351
intro 8352
mp 709 8353 1561
intro 8354
intro 8355
gen 8356
gen 8357
gen 8358
gen 8359
mp 722 8155 8360
intro 8361
s 8170
+ 8363 1
= 8364 8170
imp 8365 89
all 8366
imp 8367 89
spec 181 684 1561
+ 8188 1
= 8370 8170
imp 8371 89
all 8372
imp 8373 89
= 8364 8188
imp 8375 89
all 8376
imp 8377 89
+ 3637 262
s 8379
+ 8380 1
* 1143 17
+ 8382 127
= 8381 8383
imp 8384 89
all 8385
imp 8386 89
+ 8383 1
= 8388 5
imp 8389 89
all 8390
imp 8391 89
= 8381 5
imp 8393 89
all 8394
imp 8395 89
imp 8392 8396
imp 8387 8397
+ 4160 627
s 8399
+ 8400 1
= 8401 17
imp 8402 89
all 8403
imp 8404 89
= 8401 5
imp 8406 89
all 8407
imp 8408 89
imp 108 8409
imp 8405 8410
all 8411
s 684
spec 125 8413 1561
spec 8412 687 8414
spec 8398 684 8415
+ 3365 678
+ 8417 1
= 8418 8188
imp 8419 89
all 8420
imp 8421 89
= 8364 8417
imp 8423 89
all 8424
imp 8425 89
+ 3637 1143
= 8381 8427
imp 8428 89
all 8429
imp 8430 89
+ 8427 1
= 8432 5
imp 8433 89
all 8434
imp 8435 89
imp 8436 8396
imp 8431 8437
+ 683 676
spec 8412 8439 8414
spec 8438 687 8440
+ 3365 676
+ 8442 1
= 8443 8417
imp 8444 89
all 8445
imp 8446 89
= 8364 8442
imp 8448 89
all 8449
imp 8450 89
+ 3637 678
= 8381 8452
imp 8453 89
all 8454
imp 8455 89
+ 8452 1
= 8457 5
imp 8458 89
all 8459
imp 8460 89
imp 8461 8396
imp 8456 8462
+ 683 249
spec 8412 8464 8414
spec 8463 8439 8465
= 8413 8464
= 8363 1
imp 8468 8396
spec 110 8413 1561
spec 8469 8464 8470
= 1 8442
addS 683 112
law 8473
refl 8464
law 8475
subst 8472 8464 8413 8474 8476
mp 8467 8471 8477
mp 8451 8466 8478
+ 3365 1
= 8480 3365
imp 8481 89
all 8482
imp 8483 89
+ 3637 1
= 8485 3637
imp 8486 89
all 8487
imp 8488 89
+ 3637 5
= 8457 8490
imp 8491 89
all 8492
imp 8493 89
imp 5955 8494
imp 8489 8495
+ 4160 1
= 8497 4160
imp 8498 89
all 8499
imp 8500 89
+ 4160 17
+ 8502 1
+ 4160 5
= 8503 8504
imp 8505 89
all 8506
imp 8507 89
imp 108 8508
imp 8501 8509
all 8510
+ 4210 1
= 8512 112
imp 8513 89
all 8514
imp 8515 89
+ 4210 17
+ 8517 1
= 8518 135
imp 8519 89
all 8520
imp 8521 89
imp 108 8522
imp 8516 8523
all 8524
all 8525
spec 144 683 1561
spec 8526 683 8527
spec 8511 249 8528
spec 8496 676 8529
spec 92 683 1561
mp 8484 8530 8531
mp 682 8532 1561
mp 8447 8479 8533
mp 8426 8441 8534
+ 921 1
= 8536 8188
imp 8537 89
all 8538
imp 8539 89
= 8418 921
imp 8541 89
all 8542
imp 8543 89
= 8432 8382
imp 8545 89
all 8546
imp 8547 89
+ 8382 1
= 8549 5
imp 8550 89
all 8551
imp 8552 89
imp 8553 8436
imp 8548 8554
+ 4160 873
+ 8556 1
= 8557 17
imp 8558 89
all 8559
imp 8560 89
= 8557 5
imp 8562 89
all 8563
imp 8564 89
imp 108 8565
imp 8561 8566
all 8567
spec 125 8439 1561
spec 8568 686 8569
spec 8555 687 8570
* 678 168
+ 8572 1
= 8573 921
imp 8574 89
all 8575
imp 8576 89
= 8418 8572
imp 8578 89
all 8579
imp 8580 89
* 1143 249
= 8432 8582
imp 8583 89
all 8584
imp 8585 89
+ 8582 1
= 8587 5
imp 8588 89
all 8589
imp 8590 89
imp 8591 8436
imp 8586 8592
* 676 6
spec 8568 8594 8569
spec 8593 686 8595
= 8439 8594
= 8417 1
imp 8598 8436
spec 110 8439 1561
spec 8599 8594 8600
= 1 8572
mulS 676 5
law 8603
refl 8594
law 8605
subst 8602 8594 8439 8604 8606
mp 8597 8601 8607
mp 8581 8596 8608
= 1370 678
imp 8610 89
all 8611
imp 8612 89
= 1683 1143
imp 8614 89
all 8615
imp 8616 89
= 8587 1144
imp 8618 89
all 8619
imp 8620 89
imp 7323 8621
imp 8617 8622
= 1711 873
imp 8624 89
all 8625
imp 8626 89
* 873 17
+ 8628 1
= 8629 1489
imp 8630 89
all 8631
imp 8632 89
imp 108 8633
imp 8627 8634
all 8635
+ 951 1
= 8637 112
imp 8638 89
all 8639
imp 8640 89
* 951 17
+ 8642 1
= 8643 148
imp 8644 89
all 8645
imp 8646 89
imp 108 8647
imp 8641 8648
all 8649
all 8650
spec 157 676 1561
spec 8651 676 8652
spec 8636 6 8653
spec 8623 1 8654
spec 92 676 1561
mp 8613 8655 8656
mp 186 8657 1561
mp 8577 8609 8658
mp 8544 8571 8659
= 687 687
spec 8538 17 1561
mp 8661 8662 8302
intro 8663
mp 8540 8660 8664
mp 8422 8535 8665
mp 8378 8416 8666
= 687 684
= 8188 1
imp 8669 8392
spec 110 687 1561
spec 8670 684 8671
= 1 8170
refl 684
law 8674
subst 8673 684 262 1561 8675
subst 8669 262 684 8676 1561
mp 8668 8672 8677
mp 8374 8667 8678
mp 8368 8369 8679
intro 8680
imp 204 89
spec 674 1 1561
spec 673 5 8683
mp 8682 8684 1561
mp 186 8681 8685
intro 8686
dne 8687
intro 8688
intro 8689
intro 8690
gen 8691
gen 8692
gen 8693
gen 8694
gen 8695
gen 8696
mp 697 8362 8697
intro 8698
imp 2654 89
spec 210 1 1561
spec 209 5 8701
imp 457 449
spec 206 5 1561
spec 8703 1 8704
mp 200 8705 1561
mp 204 8702 8706
imp 2653 121
spec 110 5 1561
spec 8708 1 8709
subst 2654 1 5 1561 2658
mp 104 8710 8711
mp 108 1561 8712
intro 8713
mp 8700 8707 8714
intro 8715
gen 8716
gen 8717
mp 675 8699 8718
intro 8719
+ 5 387
= 8721 127
spec 7552 387 1561
* 5 257
+ 17 8724
= 8725 1
= 25 42
spec 15 5 1561
spec 8727 387 8728
subst 8726 388 127 8130 8729
mp 8722 8723 8730
intro 8731
mp 7554 1561 8732
intro 8733
gen 8734
mp 391 8125 8735
intro 8736
dne 8737
intro 8738
gen 8739
gen 8740
gen 8741
gen 8742
mp 672 8720 8743
intro 8744
= 7 127
imp 8746 89
all 8747
imp 8748 89
* 6275 1
* 5752 17
s 8751
= 8750 8752
imp 8753 89
all 8754
imp 8755 89
imp 8749 8756
all 8757
imp 8758 89
all 8759
imp 204 498
imp 414 8761
all 8762
* 6 627
s 8764
* 8765 1
* 3587 17
s 8767
= 8766 8768
imp 8769 89
all 8770
imp 8771 89
imp 553 8772
all 8773
imp 8774 89
all 8775
imp 8776 89
imp 8763 8777
imp 490 8778
spec 570 17 1561
spec 8779 5 8780
mp 608 8781 1561
mp 615 8782 1561
+ 5757 112
= 5 8784
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 8000 8789
imp 8790 89
imp 814 7015
imp 798 8792
all 8793
all 8794
imp 8795 89
imp 8791 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
s 8127
* 256 262
+ 8803 17
* 8802 8804
+ 262 8805
= 8806 264
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 261 8811
imp 8812 89
* 7425 112
s 8814
* 7424 634
+ 8816 127
* 8815 8817
+ 634 8818
= 8819 636
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 633 8824
imp 8825 89
imp 643 8826
imp 626 8827
all 8828
all 8829
imp 8830 89
imp 8813 8831
imp 8832 89
s 378
* 372 127
+ 8835 5
* 8834 8836
+ 127 8837
spec 8799 8838 1561
= 25 256
imp 8840 89
all 8841
imp 8842 89
imp 121 7699
spec 175 5 1561
spec 8844 372 8845
= 128 256
imp 8847 89
all 8848
imp 8849 89
= 25 127
imp 8851 89
all 8852
imp 8853 89
= 113 262
imp 8855 89
all 8856
imp 8857 89
imp 6796 121
imp 8858 8859
= 128 17
imp 8861 89
all 8862
imp 8863 89
imp 108 750
imp 8864 8865
all 8866
spec 125 5 1561
spec 8867 112 8868
spec 8860 372 8869
mp 8854 8870 1561
+ 5336 1
= 8872 256
imp 8873 89
all 8874
imp 8875 89
= 128 5336
imp 8877 89
all 8878
imp 8879 89
= 6792 5359
imp 8881 89
all 8882
imp 8883 89
+ 5359 1
= 8885 5
imp 8886 89
all 8887
imp 8888 89
imp 8889 6796
imp 8884 8890
= 6804 17
imp 8892 89
all 8893
imp 8894 89
imp 108 6808
imp 8895 8896
all 8897
spec 125 112 1561
spec 8898 3556 8899
spec 8891 372 8900
= 112 3556
imp 3017 6796
spec 110 112 1561
spec 8903 3556 8904
= 1 5336
spec 56 112 1561
refl 3556
law 8908
subst 8906 3556 112 8907 8909
mp 8902 8905 8910
mp 8880 8901 8911
= 128 127
imp 8913 89
all 8914
imp 8915 89
= 216 249
imp 8917 89
all 8918
imp 8919 89
= 216 676
imp 8921 89
all 8922
imp 8923 89
= 8885 683
imp 8925 89
all 8926
imp 8927 89
imp 6796 8928
imp 8924 8929
= 216 678
imp 8931 89
all 8932
imp 8933 89
+ 4499 1
= 8935 921
imp 8936 89
all 8937
imp 8938 89
imp 108 8939
imp 8934 8940
all 8941
= 8935 148
imp 8943 89
all 8944
imp 8945 89
imp 108 8946
imp 608 8947
all 8948
all 8949
spec 157 51 1561
spec 8950 168 8951
spec 8942 112 8952
spec 8930 112 8953
spec 329 17 1561
mp 8920 8954 8955
spec 92 112 1561
mp 8916 8956 8957
mp 8876 8912 8958
mp 8850 8871 8959
mp 8843 8846 8960
mp 261 1561 8961
* 1 8836
+ 8963 127
* 8964 373
+ 8965 5
= 8838 8966
spec 8808 8964 1561
s 585
* 8969 8804
+ 262 8970
* 1 8804
+ 8972 262
* 8973 257
+ 8974 17
= 8971 8975
s 8001
* 5751 627
+ 8978 5
* 8977 8979
+ 627 8980
* 1 8979
+ 8982 627
* 8983 5752
+ 8984 5
= 8981 8985
all 8986
s 8020
* 7424 17
+ 8989 5
* 8988 8990
+ 17 8991
* 1 8990
+ 8993 17
* 8994 7425
+ 8995 5
= 8992 8996
all 8997
all 8998
spec 583 372 1561
spec 8999 127 9000
spec 8987 5 9001
spec 8976 1 9002
mp 8967 8968 9003
intro 9004
mp 8810 8962 9005
intro 9006
mp 8813 1561 9007
= 8067 8818
imp 9009 89
all 9010
imp 9011 89
* 5548 1
= 9013 5
imp 9014 89
all 9015
imp 9016 89
+ 805 5
= 9018 5554
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 5552 9023
imp 9024 89
imp 9017 9025
imp 5561 9026
+ 8978 112
* 8752 9028
= 169 5567
imp 9030 89
all 9031
imp 9032 89
+ 5572 17
= 838 9034
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 9033 9039
imp 9040 89
* 5567 1
= 9042 5
imp 9043 89
all 9044
imp 9045 89
+ 838 5
= 9047 9034
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 9033 9052
imp 9053 89
imp 9046 9054
imp 9041 9055
all 9056
* 3779 1
= 9058 5
imp 9059 89
all 9060
imp 9061 89
+ 1480 5
= 9063 3785
imp 9064 89
all 9065
imp 9066 89
imp 9067 89
imp 3783 9068
imp 9069 89
imp 9062 9070
imp 3792 9071
all 9072
all 9073
= 2096 264
imp 9075 89
all 9076
imp 9077 89
imp 9078 89
imp 261 9079
imp 9080 89
+ 2096 5
= 9082 264
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 261 9087
imp 9088 89
imp 589 9089
imp 9081 9090
all 9091
all 9092
all 9093
spec 603 627 1561
spec 9094 262 9095
spec 9074 5 9096
spec 9057 1 9097
spec 9027 9029 9098
mp 643 9099 1561
= 8067 8815
imp 9101 89
all 9102
imp 9103 89
* 1143 634
s 9105
* 9106 127
s 9107
= 9013 9108
imp 9109 89
all 9110
imp 9111 89
* 9108 5
= 9013 9113
imp 9114 89
all 9115
imp 9116 89
imp 9112 9117
= 9042 17
imp 9119 89
all 9120
imp 9121 89
= 9042 69
imp 9123 89
all 9124
imp 9125 89
imp 9122 9126
all 9127
spec 434 6275 1561
spec 9128 8752 9129
spec 9118 9028 9130
= 7 627
imp 9132 89
all 9133
imp 9134 89
* 6 634
s 9136
* 9137 1
= 9138 9108
imp 9139 89
all 9140
imp 9141 89
imp 9135 9142
spec 9143 5 1561
mp 626 9144 1561
mp 9104 9131 9145
mp 9012 9100 9146
intro 9147
intro 9148
gen 9149
gen 9150
mp 8830 9008 9151
intro 9152
mp 8833 8839 9153
intro 9154
mp 8801 1561 9155
intro 9156
gen 9157
mp 8760 8783 9158
intro 9159
dne 9160
intro 9161
intro 9162
intro 9163
gen 9164
gen 9165
gen 9166
gen 9167
mp 667 8745 9168
intro 9169
mp 261 1561 1561
intro 9171
intro 9172
mp 270 1561 9173
intro 9174
dne 9175
mp 261 1561 9176
mp 268 1561 1561
intro 9178
intro 9179
mp 270 1561 9180
intro 9181
dne 9182
+ 627 17
= 9184 8784
imp 9185 89
all 9186
imp 9187 89
= 8001 17
imp 9189 89
all 9190
+ 634 112
+ 7430 127
= 9192 9193
imp 9194 89
all 9195
imp 9196 89
* 8 5752
+ 9198 112
= 9184 9199
spec 9195 8 1561
* 18 7425
+ 9202 127
= 1610 9203
* 5 5752
+ 9205 112
= 1 634
refl 627
law 9208
subst 9207 627 9206 1561 9209
* 17 7425
+ 9211 127
+ 9212 1
= 9213 9203
* 7425 5
= 1 9215
refl 8001
law 9217
subst 9216 8001 17 1561 9218
subst 1655 17 8001 9219 1939
+ 9212 9215
= 9221 1
* 127 262
* 1 9223
* 1 262
* 5 9223
* 5 262
+ 9227 112
+ 9226 9228
+ 5 9229
+ 9225 9230
+ 9224 9231
+ 1 9232
= 1 9203
= 9203 1
+ 9226 9227
+ 5 9236
+ 9225 9237
+ 9224 9238
+ 1 9239
+ 9240 112
* 262 627
* 5 9242
* 5 627
* 17 9242
* 17 627
+ 9245 9246
+ 17 9247
+ 9244 9248
+ 9243 9249
+ 5 9250
+ 9251 127
= 9252 1
+ 9239 112
+ 1 9254
+ 9250 127
+ 5 9256
= 9257 8
= 9256 1
+ 9238 112
+ 9224 9260
+ 9249 127
+ 9243 9262
+ 9243 1
= 9263 9264
= 9262 1
+ 9237 112
+ 9225 9267
+ 9248 127
+ 9244 9269
+ 9244 1
= 9270 9271
= 9269 1
+ 9236 112
+ 5 9274
+ 9247 127
+ 17 9276
= 9277 25
+ 9247 1
+ 9246 1
+ 9245 9280
= 9279 9281
* 627 634
* 112 9283
+ 9284 5
+ 9285 1
+ 9284 8
= 9286 9287
all 9288
spec 23 9226 1561
spec 9289 9227 9290
spec 9282 112 9291
refl 9275
law 9293
subst 9278 9274 9229 9292 9294
+ 9248 1
+ 17 9279
= 9296 9297
+ 112 8
= 159 9299
all 9300
spec 23 5 1561
spec 9301 9236 9302
spec 9298 112 9303
subst 9273 9275 9230 9295 9304
refl 9268
law 9306
subst 9272 9267 9230 9305 9307
+ 9249 1
+ 9244 9296
= 9309 9310
* 17 634
+ 9312 5
+ 9313 1
+ 9312 8
= 9314 9315
all 9316
spec 23 9225 1561
spec 9317 9237 9318
spec 9311 112 9319
subst 9266 9268 9231 9308 9320
refl 9261
law 9322
subst 9265 9260 9231 9321 9323
+ 9250 1
+ 9243 9309
= 9325 9326
* 17 9283
+ 9328 5
+ 9329 1
+ 9328 8
= 9330 9331
all 9332
spec 23 9224 1561
spec 9333 9238 9334
spec 9327 112 9335
subst 9259 9261 9232 9324 9336
refl 9255
law 9338
subst 9258 9254 9232 9337 9339
+ 9251 1
+ 5 9325
= 9341 9342
spec 23 1 1561
spec 22 9239 9344
spec 9343 112 9345
subst 9253 9255 9233 9340 9346
= 9203 1941
= 9202 1
+ 9223 262
+ 51 9350
* 13 9351
+ 9242 627
+ 51 9353
* 6059 9354
= 9355 1
+ 9224 9225
+ 1 9357
+ 9358 9237
+ 9243 9244
+ 5 9360
+ 9361 9248
= 9362 1
+ 9357 9237
+ 1 9364
+ 9360 9248
+ 5 9366
= 9367 8
+ 9360 1
+ 9243 9271
= 9369 9370
spec 9333 9225 9334
spec 9371 9237 9372
refl 9365
law 9374
subst 9368 9364 9239 9373 9375
+ 9361 1
+ 5 9369
= 9377 9378
spec 22 9357 9344
spec 9379 9237 9380
subst 9363 9365 9240 9376 9381
* 1 9351
* 5 9351
+ 9383 9384
* 5 9354
* 17 9354
+ 9386 9387
= 9388 1
+ 9358 9384
+ 9361 9387
= 9391 9377
= 9387 1
* 5 51
* 5 9350
+ 9394 9395
* 17 51
* 17 9353
+ 9397 9398
= 9399 1
+ 5 9395
+ 17 9398
= 9402 25
+ 9242 1
* 17 9404
+ 9245 70
= 9405 9406
* 112 8
+ 148 423
= 9408 9409
all 9410
spec 74 5 1561
spec 9411 9223 9412
spec 9407 262 9413
refl 9401
law 9415
subst 9403 9395 9236 9414 9416
+ 1 9398
= 9399 9418
spec 53 5 1561
refl 9396
law 9421
subst 9419 9394 5 9420 9422
subst 9400 9401 9237 9417 9423
* 17 216
+ 9397 70
= 9425 9426
spec 9411 51 9412
spec 9427 9350 9428
subst 9393 9396 9237 9424 9429
refl 9390
law 9431
subst 9392 9384 9237 9430 9432
+ 1 9387
= 9388 9434
= 9386 1
* 1 9350
+ 52 9437
* 5 9353
+ 9394 9439
= 9440 1
+ 1 9437
+ 5 9439
= 9443 8
* 5 9404
+ 9243 59
= 9445 9446
spec 74 1 1561
spec 73 9223 9448
spec 9447 262 9449
refl 9442
law 9451
subst 9444 9437 9357 9450 9452
+ 1 9439
= 9440 9454
spec 53 1 1561
refl 9438
law 9457
subst 9455 52 1 9456 9458
subst 9441 9442 9358 9453 9459
* 5 216
+ 9394 59
= 9461 9462
spec 73 51 9448
spec 9463 9350 9464
subst 9436 9438 9358 9460 9465
refl 9385
law 9467
subst 9435 9383 9358 9466 9468
subst 9389 9390 9359 9433 9469
* 6059 1
+ 59 70
= 9471 9472
spec 80 1 1561
spec 79 5 9474
spec 9473 9351 9475
subst 9356 9385 9359 9470 9476
subst 9356 9359 9240 9382 9477
* 13 5752
* 6059 7425
= 9480 9471
= 7425 1
+ 9350 51
+ 9353 51
= 9484 1
+ 51 262
+ 9223 9486
+ 9242 216
+ 51 9404
= 9488 9489
+ 9283 8
+ 9283 1
+ 5 9492
= 9491 9493
all 9494
spec 34 9223 1561
spec 9495 51 9496
spec 9490 262 9497
+ 262 51
+ 9223 9499
+ 627 51
+ 9242 9501
= 9502 9404
+ 1 627
= 6804 9504
spec 15 262 1561
spec 9505 51 9506
refl 9500
law 9508
subst 9503 9499 9486 9507 9509
+ 9353 1
+ 9242 6804
= 9511 9512
+ 9283 5
+ 9514 1
= 9515 9491
all 9516
spec 23 9223 1561
spec 9517 262 9518
spec 9513 51 9519
subst 9485 9500 9487 9510 9520
subst 9485 9487 9351 9498 9521
s 9350
= 1 9484
+ 9350 0
s 9525
+ 9353 0
s 9527
= 9528 193
add0 9350
law 9530
refl 9526
law 9532
subst 9529 9525 9350 9531 9533
addS 9350 0
law 9535
subst 9485 9526 9523 9534 9536
refl 9483
law 9538
subst 9524 9483 9523 9537 9539
= 7425 193
= 7424 1
+ 51 127
* 9543 262
* 9486 627
= 9545 1
+ 262 9223
spec 9505 9223 9506
+ 5359 9223
* 51 627
+ 9550 9242
+ 1 9242
= 9551 9552
spec 56 262 1561
refl 9549
law 9555
subst 9553 5359 262 9554 9556
* 9486 1
* 262 1
+ 55 9559
= 9558 9560
+ 51 5
* 9562 1
+ 55 59
= 9563 9564
all 9565
spec 80 51 1561
spec 9566 127 9567
spec 9561 262 9568
subst 9546 9549 9547 9557 9569
subst 9546 9547 9350 9548 9570
* 1 627
= 7424 9572
= 678 1
+ 127 51
= 6792 8162
spec 15 127 1561
spec 9576 51 9577
= 1 9499
= 9499 1
+ 127 0
s 9581
+ 262 0
s 9583
= 9584 193
add0 127
law 9586
refl 9582
law 9588
subst 9585 9581 127 9587 9589
addS 127 0
law 9591
subst 9580 9582 676 9590 9592
refl 9575
law 9594
subst 9579 9575 676 9593 9595
subst 9574 9575 9543 9578 9596
refl 5751
law 9598
subst 9573 676 9543 9597 9599
subst 9542 9544 9350 9571 9600
refl 5752
law 9602
subst 9541 5751 9350 9601 9603
subst 9482 9523 9483 9540 9604
subst 9482 9483 9351 9522 9605
refl 9479
law 9607
subst 9481 5752 9351 9606 9608
= 9202 7430
spec 8727 1 8728
refl 9198
law 9612
subst 9610 8 13 9611 9613
subst 9349 9479 9352 9609 9614
subst 9349 9352 9240 9478 9615
refl 9199
law 9617
subst 9348 9198 9240 9616 9618
subst 9235 9241 9233 9347 9619
subst 9234 9199 9233 9620 9618
+ 9230 9358
+ 9246 127
+ 9245 9623
+ 17 9624
+ 9625 9361
= 9626 1
+ 9225 9229
+ 9224 9628
+ 1 9629
+ 5 9630
+ 9244 9624
+ 9243 9632
+ 5 9633
+ 17 9634
= 9635 1
+ 5 9629
+ 1 9637
+ 17 9633
+ 5 9639
= 9640 8
= 9639 1
+ 5 9628
+ 9224 9643
+ 17 9632
+ 9243 9645
= 9646 9264
+ 17 9271
+ 9244 25
= 9648 9649
+ 5 113
= 9299 9651
all 9652
spec 34 5 1561
spec 9653 9225 9654
spec 9650 9229 9655
refl 9644
law 9657
subst 9647 9643 9231 9656 9658
+ 17 9264
+ 9243 25
= 9660 9661
spec 9653 9224 9654
spec 9662 9628 9663
subst 9642 9644 9232 9659 9664
refl 9638
law 9666
subst 9641 9637 9232 9665 9667
spec 9653 1 9654
spec 32 9629 9669
subst 9636 9638 9233 9668 9670
+ 9229 9358
+ 5 9672
+ 9624 9361
+ 17 9674
= 9675 25
= 9674 1
+ 9225 9228
+ 9224 9678
+ 1 9679
+ 9226 9680
+ 9244 9623
+ 9243 9682
+ 5 9683
+ 9245 9684
= 9685 1
+ 9226 9679
+ 1 9687
+ 9245 9683
+ 5 9689
= 9690 8
= 9689 1
+ 9226 9678
+ 9224 9693
+ 9245 9682
+ 9243 9695
= 9696 9264
+ 9245 9271
+ 9245 1
+ 9244 9699
= 9698 9700
+ 9284 1
+ 5 9702
= 9287 9703
all 9704
spec 34 9226 1561
spec 9705 9225 9706
spec 9701 9228 9707
refl 9694
law 9709
subst 9697 9693 9628 9708 9710
+ 9245 9264
+ 9243 9699
= 9712 9713
spec 9705 9224 9706
spec 9714 9678 9715
subst 9692 9694 9629 9711 9716
refl 9688
law 9718
subst 9691 9687 9629 9717 9719
+ 9245 8
+ 5 9699
= 9721 9722
spec 9705 1 9706
spec 9723 9679 9724
subst 9686 9688 9630 9720 9725
+ 9228 9358
+ 9226 9727
+ 9623 9361
+ 9245 9729
= 9730 9699
= 9729 1
+ 9225 112
+ 9224 9733
+ 1 9734
+ 9227 9735
+ 9244 127
+ 9243 9737
+ 5 9738
+ 9246 9739
= 9740 1
+ 9227 9734
+ 1 9742
+ 9246 9738
+ 5 9744
= 9745 8
= 9744 1
+ 9227 9733
+ 9224 9748
+ 9246 9737
+ 9243 9750
= 9751 9264
+ 9246 9271
+ 9244 9280
= 9753 9754
* 112 634
+ 9756 8
+ 9756 1
+ 5 9758
= 9757 9759
all 9760
spec 34 9227 1561
spec 9761 9225 9762
spec 9755 112 9763
refl 9749
law 9765
subst 9752 9748 9678 9764 9766
+ 9246 9264
+ 9243 9280
= 9768 9769
spec 9761 9224 9762
spec 9770 9733 9771
subst 9747 9749 9679 9767 9772
refl 9743
law 9774
subst 9746 9742 9679 9773 9775
+ 9246 8
+ 5 9280
= 9777 9778
spec 9761 1 9762
spec 9779 9734 9780
subst 9741 9743 9680 9776 9781
+ 112 9358
+ 9227 9783
+ 127 9361
+ 9246 9785
= 9786 9280
= 9785 1
+ 112 9357
+ 1 9789
+ 127 9360
+ 5 9791
= 9792 8
= 9791 1
+ 112 9225
+ 9224 9795
+ 127 9244
+ 9243 9797
= 9798 9264
spec 1942 9225 1943
refl 9796
law 9801
subst 9799 9795 9733 9800 9802
+ 127 9264
+ 9243 128
= 9804 9805
+ 262 8
+ 5 6792
= 9807 9808
all 9809
spec 34 112 1561
spec 9810 9224 9811
spec 9806 9225 9812
subst 9794 9796 9734 9803 9813
refl 9790
law 9815
subst 9793 9789 9734 9814 9816
+ 127 8
+ 5 128
= 9818 9819
spec 9810 1 9811
spec 9820 9357 9821
subst 9788 9790 9735 9817 9822
refl 9784
law 9824
subst 9787 9783 9735 9823 9825
+ 9623 1
+ 9246 128
= 9827 9828
+ 9756 5
+ 9830 1
= 9831 9757
all 9832
spec 23 9227 1561
spec 9833 112 9834
spec 9829 9358 9835
subst 9732 9784 9736 9826 9836
subst 9732 9736 9680 9782 9837
refl 9728
law 9839
subst 9731 9727 9680 9838 9840
+ 9624 1
+ 9245 9827
= 9842 9843
spec 9289 9228 9290
spec 9844 9358 9845
subst 9677 9728 9681 9841 9846
subst 9677 9681 9630 9726 9847
refl 9673
law 9849
subst 9676 9672 9630 9848 9850
+ 9625 1
+ 17 9842
= 9852 9853
spec 9301 9229 9302
spec 9854 9358 9855
subst 9627 9673 9631 9851 9856
subst 9627 9631 9233 9671 9857
+ 9230 8001
+ 9625 9215
= 9860 9852
= 9215 1
* 9351 1
* 9354 5
= 9864 1
* 9350 1
+ 55 9866
* 9353 5
+ 217 9868
= 9869 1
+ 1 9866
+ 5 9868
= 9872 8
= 9868 1
* 9223 1
+ 9875 9559
* 9242 5
* 627 5
+ 9877 9878
= 9879 1
+ 9224 9559
+ 9243 9878
= 9882 9264
* 627 1
= 9884 9572
spec 66 262 1561
spec 9885 1 9886
refl 9881
law 9888
subst 9883 9559 9225 9887 9889
+ 1 9878
= 9879 9891
= 9877 1
* 127 9225
* 262 9244
= 9895 1
* 1 127
* 9897 262
* 9227 1
* 5 9559
= 9899 9900
spec 86 1 1561
spec 85 127 9902
spec 9901 262 9903
* 127 1
* 9905 262
* 262 5
* 9907 627
= 9908 9572
= 9559 9225
spec 66 127 1561
spec 9910 1 9911
refl 9906
law 9913
subst 9909 9905 9897 9912 9914
= 1 9908
* 9907 1
* 262 59
= 9917 9918
* 9878 1
* 627 59
= 9920 9921
all 9922
spec 86 127 1561
spec 9923 1 9924
spec 9919 262 9925
subst 9916 9906 9894 9926 9914
subst 9896 9906 9898 9915 9927
subst 9896 9898 9224 9904 9928
* 127 9559
* 262 9878
= 9931 9559
refl 9930
law 9933
subst 9932 9559 9225 9887 9934
* 9242 1
* 262 9884
= 9936 9937
spec 9923 262 9924
spec 9938 1 9939
subst 9893 9930 9894 9935 9940
subst 9893 9894 9224 9929 9941
refl 9876
law 9943
subst 9892 9875 9224 9942 9944
subst 9880 9881 9357 9890 9945
* 9353 1
+ 9936 9884
= 9947 9948
* 9514 1
* 9283 1
+ 9951 59
= 9950 9952
all 9953
spec 80 9223 1561
spec 9954 262 9955
spec 9949 1 9956
subst 9874 9876 9357 9946 9957
refl 9871
law 9959
subst 9873 9866 9357 9958 9960
+ 1 9868
= 9869 9962
spec 56 1 1561
refl 9867
law 9965
subst 9963 55 1 9964 9966
subst 9870 9871 9358 9961 9967
* 9354 1
+ 55 9947
= 9969 9970
spec 9566 9350 9567
spec 9971 1 9972
subst 9865 9867 9358 9968 9973
= 9215 64
subst 9975 5752 9351 9606 9218
subst 9862 9863 9358 9974 9976
refl 9859
law 9978
subst 9861 8001 9358 9977 9979
+ 1 9215
= 9221 9981
= 9212 1
= 9212 1941
= 9211 1
= 9211 70
refl 9205
law 9987
subst 9986 5752 9351 9606 9988
subst 9985 9384 9237 9430 9989
refl 9206
law 9991
subst 9984 9205 9237 9990 9992
subst 9983 9267 9230 9305 9993
+ 9206 8001
refl 9995
law 9996
subst 9982 9206 9230 9994 9997
subst 9222 9859 9622 9980 9998
subst 9222 9622 9233 9858 9999
subst 9222 9233 9199 9621 10000
subst 9214 8001 17 9220 10001
subst 9204 9206 627 9210 10002
mp 9200 9201 10003
intro 10004
mp 9197 1561 10005
intro 10006
gen 10007
mp 9191 1561 10008
intro 10009
dne 10010
mp 9188 1561 10011
intro 10012
gen 10013
mp 267 9183 10014
intro 10015
dne 10016
mp 594 9177 10017
intro 10018
intro 10019
intro 10020
gen 10021
gen 10022
gen 10023
gen 10024
gen 10025
mp 604 9170 10026
intro 10027
* 127 112
+ 10029 17
* 781 10030
+ 112 10031
= 10032 1
* 5 112
* 1 10034
* 17 112
* 1 10036
* 112 112
* 17 10038
* 1 10039
+ 17 10036
+ 5 10041
+ 10040 10042
+ 10037 10043
+ 10035 10044
+ 64 10045
* 5 10030
+ 10047 112
* 10048 676
+ 10049 17
= 1 10050
= 10050 1
+ 10040 10041
+ 10037 10053
+ 10035 10054
+ 64 10055
+ 10056 5
* 5 17
* 17 127
* 5 10059
* 112 127
* 5 10061
* 127 127
* 112 10063
* 5 10064
+ 112 10061
+ 10065 10066
+ 10062 10067
+ 10060 10068
+ 10058 10069
+ 10070 17
= 10071 1
+ 10055 5
+ 64 10073
+ 10069 17
+ 10058 10075
+ 10058 1
= 10076 10077
= 10075 1
+ 10054 5
+ 10035 10080
+ 10068 17
+ 10060 10082
+ 10060 1
= 10083 10084
= 10082 1
+ 10053 5
+ 10037 10087
+ 10067 17
+ 10062 10089
+ 10062 1
= 10090 10091
= 10089 1
+ 10041 5
+ 10040 10094
+ 10066 17
+ 10065 10096
+ 10065 1
= 10097 10098
= 10096 1
+ 5 10036
+ 17 10101
+ 112 25
+ 17 113
= 10103 10104
all 9820
spec 34 17 1561
spec 10106 5 10107
spec 10105 10036 10108
+ 10036 5
+ 17 10110
+ 10061 17
+ 112 10112
= 10113 113
+ 10061 1
+ 1 10061
= 10115 10116
spec 15 10036 1561
spec 10117 5 10118
refl 10111
law 10120
subst 10114 10110 10101 10119 10121
+ 10066 1
+ 112 10115
= 10123 10124
+ 1653 1
= 10126 9818
all 10127
spec 23 17 1561
spec 10128 10036 10129
spec 10125 5 10130
subst 10100 10111 10102 10122 10131
subst 10100 10102 10042 10109 10132
refl 10095
law 10134
subst 10099 10094 10042 10133 10135
+ 10067 1
+ 10065 10123
= 10137 10138
* 262 262
* 127 10140
* 17 10141
+ 10142 5
+ 10143 1
+ 10142 8
= 10144 10145
all 10146
spec 23 10040 1561
spec 10147 10041 10148
spec 10139 5 10149
subst 10093 10095 10043 10136 10150
refl 10088
law 10152
subst 10092 10087 10043 10151 10153
+ 10068 1
+ 10062 10137
= 10155 10156
* 17 9223
+ 10158 5
+ 10159 1
+ 10158 8
= 10160 10161
all 10162
spec 23 10037 1561
spec 10163 10053 10164
spec 10157 5 10165
subst 10086 10088 10044 10154 10166
refl 10081
law 10168
subst 10085 10080 10044 10167 10169
+ 10069 1
+ 10060 10155
= 10171 10172
* 112 262
* 17 10174
+ 10175 5
+ 10176 1
+ 10175 8
= 10177 10178
all 10179
spec 23 10035 1561
spec 10180 10054 10181
spec 10173 5 10182
subst 10079 10081 10045 10170 10183
refl 10074
law 10185
subst 10078 10073 10045 10184 10186
+ 10070 1
+ 10058 10171
= 10188 10189
+ 10110 1
+ 10036 8
= 10191 10192
all 10193
spec 23 64 1561
spec 10194 10055 10195
spec 10190 5 10196
subst 10072 10074 10046 10187 10197
= 10050 42
= 10049 1
+ 10037 17
+ 64 10201
+ 51 112
* 10202 10203
+ 10062 112
+ 10058 10205
* 10206 9543
= 10207 1
+ 64 10035
+ 10209 10054
+ 10058 10060
+ 10211 1
+ 10058 10084
= 10212 10213
spec 10194 10035 10195
spec 10214 10054 10215
* 64 10203
* 10201 10203
+ 10217 10218
* 10058 9543
* 10205 9543
+ 10220 10221
= 10222 1
+ 10209 10218
+ 10211 10221
= 10225 10212
= 10221 1
+ 10037 10040
+ 10228 10041
+ 10062 10065
+ 10230 1
+ 10062 10098
= 10231 10232
spec 10163 10040 10164
spec 10233 10041 10234
* 10037 10203
* 17 10203
+ 10236 10237
* 10062 9543
* 112 9543
+ 10239 10240
= 10241 1
+ 10228 10237
+ 10230 10240
= 10244 10231
= 10240 1
+ 9397 10036
* 112 51
+ 10248 10061
= 10249 10116
spec 53 17 1561
refl 10247
law 10252
subst 10250 9397 17 10251 10253
* 112 216
+ 10248 423
= 10255 10256
* 127 8
* 127 5
+ 10259 9905
= 10258 10260
all 10261
spec 74 17 1561
spec 10262 51 10263
spec 10257 112 10264
subst 10246 10247 10041 10254 10265
refl 10243
law 10267
subst 10245 10237 10041 10266 10268
+ 1 10240
= 10241 10270
= 10239 1
* 10037 51
* 10037 112
+ 10273 10274
* 10062 51
* 10062 127
+ 10276 10277
= 10278 1
+ 10037 10274
+ 10062 10277
= 10281 10091
= 10277 1
* 10036 112
* 1 10284
* 10061 127
* 5 10286
= 10287 59
* 10061 1
* 112 9905
= 10289 10290
* 10259 1
* 127 59
= 10292 10293
all 10294
spec 86 17 1561
spec 10295 112 10296
spec 10291 112 10297
refl 10285
law 10299
subst 10288 10284 10039 10298 10300
* 10062 1
* 5 10289
= 10302 10303
spec 85 10036 9902
spec 10304 112 10305
subst 10283 10285 10040 10301 10306
refl 10280
law 10308
subst 10282 10274 10040 10307 10309
+ 1 10277
= 10278 10311
spec 53 10037 1561
refl 10275
law 10314
subst 10312 10273 10037 10313 10315
subst 10279 10280 10228 10310 10316
* 10062 216
+ 10276 10302
= 10318 10319
* 10158 8
* 10158 5
* 10158 1
+ 10322 10323
= 10321 10324
all 10325
spec 74 10037 1561
spec 10326 51 10327
spec 10320 112 10328
subst 10272 10275 10228 10317 10329
refl 10238
law 10331
subst 10271 10236 10228 10330 10332
subst 10242 10243 10229 10269 10333
* 10205 1
+ 10302 423
= 10335 10336
* 10159 1
+ 10323 59
= 10338 10339
all 10340
spec 80 10037 1561
spec 10341 17 10342
spec 10337 10203 10343
subst 10227 10238 10229 10334 10344
subst 10227 10229 10054 10235 10345
refl 10224
law 10347
subst 10226 10218 10054 10346 10348
+ 1 10221
= 10222 10350
= 10220 1
* 64 51
* 64 112
+ 10353 10354
* 10058 51
* 10058 127
+ 10356 10357
= 10358 1
+ 64 10354
+ 10058 10357
= 10361 10077
* 10058 1
* 5 70
= 10363 10364
spec 85 5 9902
spec 10365 112 10366
refl 10360
law 10368
subst 10362 10354 10035 10367 10369
+ 1 10357
= 10358 10371
spec 53 64 1561
refl 10355
law 10374
subst 10372 10353 64 10373 10375
subst 10359 10360 10209 10370 10376
* 10058 216
+ 10356 10363
= 10378 10379
* 10036 8
* 10036 5
* 10036 1
+ 10382 10383
= 10381 10384
all 10385
spec 74 64 1561
spec 10386 51 10387
spec 10380 112 10388
subst 10352 10355 10209 10377 10389
refl 10219
law 10391
subst 10351 10217 10209 10390 10392
subst 10223 10224 10210 10349 10393
* 10206 1
+ 10363 10335
= 10395 10396
* 10110 1
+ 10383 59
= 10398 10399
all 10400
spec 80 64 1561
spec 10401 10201 10402
spec 10397 10203 10403
subst 10208 10219 10210 10394 10404
subst 10208 10210 10056 10216 10405
* 10202 249
* 10206 676
= 10408 10395
= 676 1
spec 1942 51 1943
= 1 9575
= 9575 1
= 9582 193
add0 112
law 10415
refl 1618
law 10417
subst 10414 1617 112 10416 10418
addS 112 0
law 10420
subst 10413 1618 249 10419 10421
refl 1605
law 10423
subst 10412 1605 249 10422 10424
subst 10410 1605 10203 10411 10425
refl 10407
law 10427
subst 10409 249 10203 10426 10428
* 1 676
= 10049 10430
= 10048 1
+ 64 10037
+ 10433 17
+ 10058 10062
+ 10435 1
+ 10058 10091
= 10436 10437
spec 10194 10037 10195
spec 10438 17 10439
= 10048 1610
= 10047 1
* 1 10101
* 5 25
+ 10058 59
= 10444 10445
spec 73 5 9448
spec 10446 10036 10447
= 10047 59
= 10030 1
= 10030 42
= 9905 9897
spec 66 112 1561
spec 10452 17 10453
refl 573
law 10455
subst 10451 479 10036 10454 10456
subst 10450 10110 10101 10119 10457
refl 576
law 10459
subst 10449 573 10101 10458 10460
subst 10442 10443 10433 10448 10461
refl 577
law 10463
subst 10441 576 10433 10462 10464
subst 10432 10434 10202 10440 10465
refl 578
law 10467
subst 10431 577 10202 10466 10468
subst 10200 10407 10204 10429 10469
subst 10200 10204 10056 10406 10470
refl 579
law 10472
subst 10199 578 10056 10471 10473
subst 10052 10057 10046 10198 10474
subst 10051 579 10046 10475 10473
+ 10040 10101
+ 10037 10477
+ 10035 10478
+ 64 10479
+ 17 10480
+ 17 10061
+ 10065 10482
+ 10062 10483
+ 10060 10484
+ 10058 10485
+ 112 10486
= 10487 1
+ 17 10479
+ 64 10489
+ 112 10485
+ 10058 10491
= 10492 10077
= 10491 1
+ 17 10478
+ 10035 10495
+ 112 10484
+ 10060 10497
= 10498 10084
= 10497 1
+ 17 10477
+ 10037 10501
+ 112 10483
+ 10062 10503
= 10504 10091
= 10503 1
+ 10040 10102
+ 112 10482
+ 10065 10508
= 10509 10098
refl 10507
law 10511
subst 10510 10102 10042 10109 10512
+ 112 10098
+ 10065 113
= 10514 10515
spec 10106 10040 10107
spec 10516 10101 10517
subst 10506 10507 10043 10513 10518
refl 10502
law 10520
subst 10505 10501 10043 10519 10521
+ 112 10091
+ 10062 113
= 10523 10524
spec 10106 10037 10107
spec 10525 10477 10526
subst 10500 10502 10044 10522 10527
refl 10496
law 10529
subst 10499 10495 10044 10528 10530
+ 112 10084
+ 10060 113
= 10532 10533
spec 10106 10035 10107
spec 10534 10478 10535
subst 10494 10496 10045 10531 10536
refl 10490
law 10538
subst 10493 10489 10045 10537 10539
+ 112 10077
+ 10058 113
= 10541 10542
spec 10106 64 10107
spec 10543 10479 10544
subst 10488 10490 10046 10540 10545
= 10032 113
= 10031 1
* 1 112
+ 1 10549
+ 51 10550
* 10551 10101
* 5 127
+ 5 10553
+ 51 10554
* 10555 10482
= 10556 1
+ 10035 10228
+ 64 10558
+ 10101 10559
+ 10060 10230
+ 10058 10561
+ 10482 10562
= 10563 1
+ 10040 10036
+ 10037 10565
+ 10035 10566
+ 64 10567
+ 5 10568
+ 10065 10061
+ 10062 10570
+ 10060 10571
+ 10058 10572
+ 17 10573
= 10574 1
+ 5 10567
+ 64 10576
+ 17 10572
+ 10058 10578
= 10579 10077
= 10578 1
+ 5 10566
+ 10035 10582
+ 17 10571
+ 10060 10584
= 10585 10084
= 10584 1
+ 5 10565
+ 10037 10588
+ 17 10570
+ 10062 10590
= 10591 10091
+ 17 10098
+ 10065 25
= 10593 10594
spec 9653 10040 9654
spec 10595 10036 10596
refl 10589
law 10598
subst 10592 10588 10477 10597 10599
+ 17 10091
+ 10062 25
= 10601 10602
spec 9653 10037 9654
spec 10603 10565 10604
subst 10587 10589 10478 10600 10605
refl 10583
law 10607
subst 10586 10582 10478 10606 10608
+ 17 10084
+ 10060 25
= 10610 10611
spec 9653 10035 9654
spec 10612 10566 10613
subst 10581 10583 10479 10609 10614
refl 10577
law 10616
subst 10580 10576 10479 10615 10617
+ 17 10077
+ 10058 25
= 10619 10620
spec 9653 64 9654
spec 10621 10567 10622
subst 10575 10577 10480 10618 10623
+ 10036 10559
+ 5 10625
+ 10061 10562
+ 17 10627
= 10628 25
= 10627 1
+ 10036 10558
+ 64 10631
+ 10061 10561
+ 10058 10633
= 10634 10077
= 10633 1
+ 10036 10228
+ 10035 10637
+ 10061 10230
+ 10060 10639
= 10640 10084
= 10639 1
+ 10036 10040
+ 10037 10643
+ 10061 10065
+ 10062 10645
= 10646 10091
spec 10117 10040 10118
refl 10644
law 10649
subst 10647 10643 10565 10648 10650
+ 10061 10091
+ 10062 10115
= 10652 10653
+ 9223 8
+ 9223 1
+ 5 10656
= 10655 10657
all 10658
spec 34 10036 1561
spec 10659 10037 10660
spec 10654 10040 10661
subst 10642 10644 10566 10651 10662
refl 10638
law 10664
subst 10641 10637 10566 10663 10665
+ 10061 10084
+ 10060 10115
= 10667 10668
spec 10659 10035 10660
spec 10669 10228 10670
subst 10636 10638 10567 10666 10671
refl 10632
law 10673
subst 10635 10631 10567 10672 10674
+ 10061 10077
+ 10058 10115
= 10676 10677
spec 10659 64 10660
spec 10678 10558 10679
subst 10630 10632 10568 10675 10680
refl 10626
law 10682
subst 10629 10625 10568 10681 10683
+ 10482 1
+ 17 10115
= 10685 10686
spec 9301 10036 9302
spec 10687 10559 10688
subst 10564 10626 10569 10684 10689
subst 10564 10569 10480 10624 10690
* 51 10101
* 10550 10101
+ 10692 10693
* 51 10482
* 10554 10482
+ 10695 10696
= 10697 1
+ 10101 10693
+ 10482 10696
= 10700 10685
= 10696 1
+ 10035 10040
+ 10433 10703
+ 10060 10065
+ 10435 10705
= 10706 1
+ 10037 10703
+ 64 10708
+ 10062 10705
+ 10058 10710
= 10711 10077
+ 10062 10084
+ 10060 10091
= 10713 10714
+ 10158 1
+ 5 10716
= 10161 10717
all 10718
spec 34 10037 1561
spec 10719 10035 10720
spec 10715 10040 10721
refl 10709
law 10723
subst 10712 10708 10558 10722 10724
spec 10438 10703 10439
subst 10707 10709 10559 10725 10726
* 10549 10101
+ 10443 10728
* 5 10482
* 10553 10482
+ 10730 10731
= 10732 1
+ 10433 10728
+ 10435 10731
= 10735 10436
= 10731 1
* 10549 5
* 10549 10036
+ 10738 10739
* 10553 17
* 10553 10061
+ 10741 10742
= 10743 1
+ 10035 10739
+ 10060 10742
= 10746 10084
= 10742 1
* 112 10036
* 1 10749
* 127 10061
* 5 10751
= 10752 59
= 10751 1
* 479 112
* 10029 127
= 10756 9897
refl 10755
law 10758
subst 10757 479 10036 10454 10759
= 1 10756
* 10029 1
* 127 423
= 10762 10763
all 9919
spec 86 112 1561
spec 10765 17 10766
spec 10764 112 10767
subst 10761 10755 10749 10768 10759
subst 10754 10755 10284 10760 10769
subst 10754 10284 10039 10298 10770
refl 10750
law 10772
subst 10753 10749 10039 10771 10773
* 10553 1
* 5 9905
= 10775 10776
spec 85 112 9902
spec 10777 10036 10778
subst 10748 10750 10040 10774 10779
refl 10745
law 10781
subst 10747 10739 10040 10780 10782
+ 1 10742
= 10743 10784
= 10741 1
* 1 148
* 5 146
= 10788 59
spec 10452 5 10453
refl 10787
law 10791
subst 10789 148 10034 10790 10792
spec 10777 5 10778
subst 10786 10787 10035 10793 10794
refl 10740
law 10796
subst 10785 10738 10035 10795 10797
subst 10744 10745 10703 10783 10798
* 10553 25
+ 10741 10775
= 10800 10801
* 17 262
* 10803 8
* 10803 5
* 10803 1
+ 10805 10806
= 10804 10807
all 10808
spec 74 10549 1561
spec 10809 5 10810
spec 10802 10036 10811
subst 10737 10740 10703 10799 10812
refl 10734
law 10814
subst 10736 10728 10703 10813 10815
+ 1 10731
= 10732 10817
refl 10729
law 10819
subst 10818 10443 10433 10448 10820
subst 10733 10734 10704 10816 10821
* 10554 1
+ 59 10775
= 10823 10824
spec 79 10549 9474
spec 10825 10101 10826
subst 10702 10729 10704 10822 10827
subst 10702 10704 10559 10727 10828
refl 10699
law 10830
subst 10701 10693 10559 10829 10831
+ 1 10696
= 10697 10833
= 10695 1
* 51 10036
+ 217 10836
* 51 10061
+ 4499 10838
= 10839 1
+ 5 10836
+ 17 10838
= 10842 25
spec 56 10036 1561
refl 10841
law 10845
subst 10843 10836 10036 10844 10846
+ 1 10838
= 10839 10848
spec 56 5 1561
refl 10837
law 10851
subst 10849 217 5 10850 10852
subst 10840 10841 10101 10847 10853
* 51 25
+ 4499 55
= 10855 10856
* 51 8
+ 217 55
= 10858 10859
all 10860
spec 74 51 1561
spec 10861 5 10862
spec 10857 10036 10863
subst 10835 10837 10101 10854 10864
refl 10694
law 10866
subst 10834 10692 10101 10865 10867
subst 10698 10699 10560 10832 10868
* 10555 1
+ 55 10823
= 10870 10871
spec 9566 10550 9567
spec 10872 10101 10873
subst 10557 10694 10560 10869 10874
subst 10557 10560 10480 10691 10875
* 10551 573
* 10555 10030
= 10878 10870
refl 10877
law 10880
subst 10879 573 10101 10458 10881
* 1 10030
= 10031 10883
= 781 1
+ 10550 51
+ 10554 51
= 10887 1
+ 51 10549
+ 1 10889
+ 5 216
+ 51 8
= 10891 10892
spec 34 1 1561
spec 33 51 10894
spec 10893 10549 10895
+ 10549 51
+ 1 10897
+ 10553 51
+ 5 10899
= 10900 8
+ 10553 1
+ 1 10553
= 10902 10903
spec 15 10549 1561
spec 10904 51 10905
refl 10898
law 10907
subst 10901 10897 10889 10906 10908
+ 10554 1
+ 5 10902
= 10910 10911
spec 22 10549 9344
spec 10912 51 10913
subst 10888 10898 10890 10909 10914
subst 10888 10890 10551 10896 10915
s 10550
= 1 10887
+ 10550 0
s 10919
+ 10554 0
s 10921
= 10922 193
add0 10550
law 10924
refl 10920
law 10926
subst 10923 10919 10550 10925 10927
addS 10550 0
law 10929
subst 10888 10920 10917 10928 10930
refl 10886
law 10932
subst 10918 10886 10917 10931 10933
= 781 193
= 683 1
* 10203 1
* 9543 5
= 10938 1
+ 55 423
+ 217 10259
= 10941 1
+ 1 423
+ 5 10259
= 10944 8
spec 10452 1 10453
refl 10943
law 10947
subst 10945 423 10549 10946 10948
+ 1 10259
= 10941 10950
refl 10940
law 10952
subst 10951 55 1 9964 10953
subst 10942 10943 10550 10949 10954
* 9543 1
+ 55 9905
= 10956 10957
spec 9566 112 9567
spec 10958 1 10959
subst 10939 10940 10550 10955 10960
= 683 64
refl 358
law 10963
subst 10962 249 10203 10426 10964
subst 10936 10937 10550 10961 10965
refl 572
law 10967
subst 10935 358 10550 10966 10968
subst 10885 10917 10886 10934 10969
subst 10885 10886 10551 10916 10970
refl 574
law 10972
subst 10884 572 10551 10971 10973
subst 10548 10877 10552 10882 10974
subst 10548 10552 10480 10876 10975
refl 575
law 10977
subst 10547 574 10480 10976 10978
subst 10033 10481 10046 10546 10979
subst 10033 10046 579 10476 10980
gen 10981
gen 10982
gen 10983
gen 10984
mp 584 10028 10985
intro 10986
imp 553 8756
all 10988
imp 10989 89
all 10990
imp 10991 89
imp 204 10992
all 10993
spec 10993 1 1561
spec 92 1 1561
mp 92 10995 10996
intro 10997
imp 357 8756
all 10999
imp 11000 89
all 11001
imp 11002 89
imp 509 11003
imp 10993 11004
all 11005
= 7 0
imp 11007 89
all 11008
imp 11009 89
imp 11010 562
all 11011
imp 11012 89
all 11013
imp 11014 89
imp 97 11015
ind 10993
* 6 112
s 11018
* 11019 1
* 373 0
s 11021
= 11020 11022
imp 11023 89
all 11024
imp 11025 89
imp 11010 11026
all 11027
spec 11013 0 1561
spec 181 1 1561
imp 97 186
imp 7283 11031
= 780 17
imp 11033 89
all 11034
imp 11035 89
imp 108 7323
imp 11036 11037
all 11038
spec 125 193 1561
spec 11039 0 11040
spec 11032 1 11041
mp 11010 11042 1561
mp 97 11043 2023
mp 180 11030 11044
intro 11045
dne 11046
intro 11047
gen 11048
mp 11028 11029 11049
intro 11050
intro 11051
mp 11016 11017 11052
spec 7960 5 7961
mp 102 11054 7963
mp 509 11055 1561
mp 204 1561 11056
= 7 676
imp 11058 89
all 11059
imp 11060 89
* 7425 17
s 11062
= 8766 11063
imp 11064 89
all 11065
imp 11066 89
imp 11061 11067
all 11068
imp 11069 89
all 11070
imp 11071 89
* 514 5
= 11073 8977
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
all 11078
= 113 112
imp 11080 89
all 11081
imp 11082 89
* 629 5
= 11084 8988
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
all 11089
imp 11090 89
imp 8749 11091
imp 8916 11092
imp 7423 11093
imp 7416 11094
imp 6953 7473
imp 414 11096
all 11097
* 800 5
s 9013
= 11099 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
imp 509 11107
imp 7554 11108
imp 11098 11109
imp 7469 11110
all 11111
= 216 634
imp 11113 89
all 11114
imp 11115 89
= 59 805
imp 11117 89
all 11118
imp 11119 89
imp 494 11120
imp 414 11121
all 11122
* 833 5
* 5048 1
s 11125
= 11124 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
all 11131
imp 11132 89
imp 509 11133
imp 505 11134
imp 11123 11135
imp 11116 11136
all 11137
all 11138
spec 530 112 1561
spec 11139 17 11140
spec 11112 17 11141
spec 11095 5 11142
mp 490 11143 1561
mp 501 11144 1561
spec 92 17 1561
mp 11083 11145 11146
mp 855 11147 1561
= 7 678
imp 11149 89
all 11150
imp 11151 89
* 9106 17
s 11153
= 9138 11154
imp 11155 89
all 11156
imp 11157 89
imp 11152 11158
all 11159
imp 11160 89
all 11161
imp 11162 89
= 7 1143
imp 11164 89
all 11165
imp 11166 89
* 7710 1
* 7741 17
s 11169
= 11168 11170
imp 11171 89
all 11172
imp 11173 89
imp 11167 11174
all 11175
imp 11176 89
all 11177
imp 11178 89
* 127 11154
+ 11180 17
* 9106 11181
s 11182
= 9138 11183
imp 11184 89
all 11185
imp 11186 89
imp 11152 11187
all 11188
* 17 8977
+ 11190 1
spec 11177 11191 1561
* 833 1
= 11193 5
imp 11194 89
all 11195
imp 11196 89
s 9215
* 8815 11198
* 112 11198
+ 11200 5
* 7425 11201
s 11202
= 1 11183
* 9106 1
s 11205
* 127 11206
+ 11207 1
* 9106 11208
s 11209
* 9108 11206
= 11210 11211
* 7741 1
s 11213
* 5 11214
+ 11215 1
* 7741 11216
s 11217
* 7741 5
s 11219
* 11220 11214
= 11218 11221
all 11222
spec 541 7425 1561
spec 11223 112 11224
spec 11212 5 11225
refl 11203
law 11227
subst 11204 11203 11199 11226 11228
imp 2935 89
* 9108 11154
= 9138 11231
imp 11232 89
all 11233
imp 11234 89
* 7741 262
s 11236
= 11193 11237
imp 11238 89
all 11239
imp 11240 89
* 11237 5
= 11193 11242
imp 11243 89
all 11244
imp 11245 89
imp 11241 11246
= 9058 17
imp 11248 89
all 11249
imp 11250 89
= 9058 69
imp 11252 89
all 11253
imp 11254 89
imp 11251 11255
all 11256
* 193 627
s 11258
spec 434 11259 1561
spec 11257 8815 11260
spec 11247 11198 11261
= 7 262
imp 11263 89
all 11264
imp 11265 89
= 11168 11237
imp 11267 89
all 11268
imp 11269 89
imp 9135 11270
spec 11271 1 1561
spec 209 127 8701
spec 437 1 1561
spec 436 127 11274
mp 11152 11275 1561
mp 6800 11273 11276
mp 11230 11277 1561
mp 11266 11272 11278
mp 9142 11262 11279
mp 11235 1561 11280
intro 11281
* 7741 112
s 11283
* 11237 11284
= 11168 11285
imp 11286 89
all 11287
imp 11288 89
subst 2654 1 127 1561 2658
* 1143 805
s 11291
* 11292 1
= 11293 5
imp 11294 89
all 11295
imp 11296 89
* 11198 8815
= 1 11231
* 9108 1
* 1 9108
= 11300 11301
spec 66 8815 1561
spec 11302 11198 11303
refl 11199
law 11305
subst 11299 11199 11298 11304 11306
* 4999 1
= 11308 11154
imp 11309 89
all 11310
imp 11311 89
= 11293 11284
imp 11313 89
all 11314
imp 11315 89
* 11284 5
= 11293 11317
imp 11318 89
all 11319
imp 11320 89
imp 11316 11321
* 873 838
s 11323
* 11324 1
= 11325 17
imp 11326 89
all 11327
imp 11328 89
= 11325 69
imp 11330 89
all 11331
imp 11332 89
imp 11329 11333
all 11334
spec 434 4947 1561
spec 11335 11198 11336
spec 11322 8815 11337
* 4947 17
= 11339 11198
spec 11310 17 1561
mp 11340 11341 1561
intro 11342
mp 11312 11338 11343
subst 11297 11298 11199 11307 11344
subst 11289 127 1 11290 11345
mp 11235 1561 11346
intro 11347
mp 11230 11282 11348
intro 11349
dne 11350
subst 11197 11199 11203 11229 11351
intro 11352
gen 11353
mp 11189 11192 11354
intro 11355
mp 11179 1561 11356
intro 11357
gen 11358
mp 11076 1561 11359
intro 11360
dne 11361
mp 11163 1561 11362
intro 11363
gen 11364
mp 11079 11148 11365
intro 11366
dne 11367
mp 11072 1561 11368
intro 11369
gen 11370
mp 10991 11057 11371
intro 11372
dne 11373
intro 11374
intro 11375
gen 11376
mp 11006 11053 11377
mp 10994 10998 11378
intro 11379
intro 11380
gen 11381
gen 11382
mp 571 10987 11383
intro 11384
s 148
* 17 11386
+ 11387 5
* 112 11388
s 11389
= 11390 1
* 17 17
* 5 11392
* 1 11393
* 1 17
+ 11395 10058
+ 11394 11396
+ 51 11397
s 479
* 11399 11386
= 1 11400
= 11400 1
+ 51 10058
+ 51 11395
* 11403 11404
+ 51 10036
+ 51 10034
* 11406 11407
= 11408 1
+ 11394 10058
+ 11404 11410
* 5 10039
+ 11412 10036
+ 11407 11413
= 11414 1
+ 11395 11410
+ 51 11416
+ 10034 11413
+ 51 11418
= 11419 216
+ 11412 1
+ 10034 11421
+ 10034 1
+ 11412 11423
= 11422 11424
+ 10059 8
+ 10059 1
+ 5 11427
= 11426 11428
all 11429
spec 34 11395 1561
spec 11430 11394 11431
spec 11425 10058 11432
refl 11417
law 11434
subst 11420 11416 11397 11433 11435
+ 11407 1
+ 51 11423
= 11437 11438
+ 9562 1
= 11440 10892
all 11441
spec 23 51 1561
spec 11442 11395 11443
spec 11439 11410 11444
subst 11415 11417 11398 11436 11445
* 51 11404
* 10058 11404
+ 11447 11448
* 51 11407
* 10036 11407
+ 11450 11451
= 11452 1
+ 11404 11448
+ 11407 11451
= 11455 11437
= 11451 1
+ 10058 11394
+ 10036 1
+ 1 10036
= 11459 11460
spec 15 10058 1561
spec 11461 11394 11462
* 10058 11395
+ 10356 11464
* 10036 51
* 10036 10034
+ 11466 11467
= 11468 1
+ 10058 11464
+ 10036 11467
= 11471 11459
= 11467 1
* 1 11392
* 5 11474
* 5 10038
* 17 11476
= 11477 1
* 64 11392
spec 10365 11392 10366
* 59 11392
* 69 10038
* 1 10038
= 11482 11483
= 70 11395
spec 66 5 1561
spec 11485 1 11486
refl 11481
law 11488
subst 11484 59 64 11487 11489
= 1 11482
* 148 1
* 112 59
= 11492 11493
all 11494
spec 86 5 1561
spec 11495 1 11496
spec 84 11392 11497
subst 11491 11481 11475 11498 11489
subst 11478 11481 11479 11490 11499
subst 11478 11479 11394 11480 11500
* 17 11395
* 5 11502
* 112 10034
* 17 11504
= 11505 70
= 11504 1
* 11395 17
* 10034 1
* 5 423
= 11509 11510
spec 85 17 9902
spec 11511 17 11512
* 70 17
* 148 112
= 11515 10549
= 423 10549
spec 66 17 1561
spec 11517 1 11518
refl 11514
law 11520
subst 11516 70 11395 11519 11521
= 1 11515
spec 10295 1 10296
spec 11494 17 11524
subst 11523 11514 11502 11525 11521
subst 11507 11514 11508 11522 11526
subst 11507 11508 11474 11513 11527
refl 11503
law 11529
subst 11506 11502 11474 11528 11530
* 17 423
= 10383 11532
spec 11495 17 11496
spec 11533 11395 11534
subst 11473 11503 11475 11531 11535
subst 11473 11475 11394 11501 11536
refl 11470
law 11538
subst 11472 11464 11394 11537 11539
+ 1 11467
= 11468 11541
spec 53 10058 1561
refl 11465
law 11544
subst 11542 10356 10058 11543 11545
subst 11469 11470 11458 11540 11546
* 10036 216
+ 11466 10383
= 11548 11549
* 10061 8
* 10061 5
+ 11552 10289
= 11551 11553
all 11554
spec 74 10058 1561
spec 11555 51 11556
spec 11550 11395 11557
subst 11457 11465 11458 11547 11558
subst 11457 11458 11410 11463 11559
refl 11454
law 11561
subst 11456 11448 11410 11560 11562
+ 1 11451
= 11452 11564
= 11450 1
* 51 51
* 51 11395
+ 11567 11568
* 51 10034
+ 11567 11570
= 11571 1
+ 51 11568
+ 51 11570
= 11574 216
spec 56 11395 1561
refl 11573
law 11577
subst 11575 11568 11395 11576 11578
+ 1 11570
= 11571 11580
spec 56 51 1561
refl 11569
law 11583
subst 11581 11567 51 11582 11584
subst 11572 11573 11404 11579 11585
* 51 216
+ 11567 55
= 11587 11588
spec 10861 51 10862
spec 11589 11395 11590
subst 11566 11569 11404 11586 11591
refl 11449
law 11593
subst 11565 11447 11404 11592 11594
subst 11453 11454 11411 11563 11595
* 11406 1
+ 55 10383
= 11597 11598
spec 9566 10058 9567
spec 11599 11404 11600
subst 11409 11449 11411 11596 11601
subst 11409 11411 11398 11446 11602
* 11403 532
* 11406 11386
= 11605 11597
= 11386 1
+ 11395 51
+ 1 10034
= 11423 11609
spec 15 11395 1561
spec 11610 51 11611
s 11395
+ 10034 51
= 1 11614
= 11614 1
+ 11395 0
s 11617
+ 10034 0
s 11619
= 11620 193
add0 11395
law 11622
refl 11618
law 11624
subst 11621 11617 11395 11623 11625
addS 11395 0
law 11627
subst 11616 11618 11613 11626 11628
refl 11608
law 11630
subst 11615 11608 11613 11629 11631
= 11386 193
refl 532
law 11634
subst 11633 70 11395 11519 11635
subst 11607 11613 11608 11632 11636
subst 11607 11608 11404 11612 11637
refl 11604
law 11639
subst 11606 532 11404 11638 11640
* 1 11386
= 11400 11642
= 11399 1
+ 10058 51
spec 11461 51 11462
s 10058
+ 10036 51
= 1 11648
= 11648 1
+ 10058 0
s 11651
+ 10036 0
s 11653
= 11654 193
add0 10058
law 11656
refl 11652
law 11658
subst 11655 11651 10058 11657 11659
addS 10058 0
law 11661
subst 11650 11652 11647 11660 11662
refl 11645
law 11664
subst 11649 11645 11647 11663 11665
= 11399 193
spec 11517 5 11518
refl 537
law 11669
subst 11667 69 10058 11668 11670
subst 11644 11647 11645 11666 11671
subst 11644 11645 11403 11646 11672
refl 538
law 11674
subst 11643 537 11403 11673 11675
subst 11402 11604 11405 11641 11676
subst 11402 11405 11398 11603 11677
subst 11401 538 11398 11678 11675
+ 11397 51
+ 10034 10036
+ 11412 11681
+ 11682 51
= 11683 1
+ 51 11396
+ 11394 11685
+ 11412 216
+ 51 11421
= 11687 11688
* 17 10064
+ 11690 8
+ 11690 1
+ 5 11692
= 11691 11693
all 11694
spec 34 11394 1561
spec 11695 51 11696
spec 11689 11396 11697
+ 11396 51
+ 11394 11699
+ 11681 51
+ 11412 11701
= 11702 11421
= 11701 1
+ 11395 11403
+ 10034 216
= 11706 11438
spec 11430 51 11431
spec 11707 10058 11708
+ 11395 11645
+ 10034 11648
= 11711 11423
refl 11710
law 11713
subst 11712 11645 11403 11646 11714
+ 11681 1
+ 10034 11459
= 11716 11717
+ 10059 5
+ 11719 1
= 11720 11426
all 11721
spec 23 11395 1561
spec 11722 10058 11723
spec 11718 51 11724
subst 11704 11710 11705 11715 11725
subst 11704 11705 11685 11709 11726
refl 11700
law 11728
subst 11703 11699 11685 11727 11729
+ 11682 1
+ 11412 11716
= 11731 11732
+ 11690 5
+ 11734 1
= 11735 11691
all 11736
spec 23 11394 1561
spec 11737 11396 11738
spec 11733 51 11739
subst 11684 11700 11686 11730 11740
subst 11684 11686 11398 11698 11741
s 11397
= 1 11683
+ 11397 0
s 11745
+ 11682 0
s 11747
= 11748 193
add0 11397
law 11750
refl 11746
law 11752
subst 11749 11745 11397 11751 11753
addS 11397 0
law 11755
subst 11684 11746 11743 11754 11756
refl 11680
law 11758
subst 11744 11680 11743 11757 11759
= 11390 193
= 11389 1
* 1 10058
+ 11763 5
+ 1 11764
* 17 11765
* 5 10036
+ 11767 17
+ 5 11768
* 112 11769
= 11770 1
* 17 11764
+ 70 11772
* 112 11768
+ 148 11774
= 11775 1
+ 11395 11772
+ 10034 11774
= 11778 11423
= 11774 1
* 17 11763
+ 11781 69
* 112 11767
+ 11783 479
= 11784 1
+ 11394 69
+ 11412 479
= 11787 11421
refl 11786
law 11789
subst 11788 69 10058 11668 11790
+ 1 479
= 11784 11792
= 11783 1
* 17 10058
* 1 11795
* 5 10749
= 11797 59
= 10749 1
* 10058 17
spec 11533 17 11534
* 69 17
= 10755 10549
refl 11802
law 11804
subst 11803 69 10058 11668 11805
= 1 10755
* 479 1
* 112 70
= 11808 11809
spec 10295 5 10296
spec 11810 17 11811
subst 11807 11802 11795 11812 11805
subst 11799 11802 11800 11806 11813
subst 11799 11800 11393 11801 11814
refl 11796
law 11816
subst 11798 11795 11393 11815 11817
* 11395 10058
spec 11511 10058 11512
* 70 10058
* 148 10036
= 11822 10037
refl 11821
law 11824
subst 11823 70 11395 11519 11825
= 1 11822
spec 11494 10058 11524
subst 11827 11821 11781 11828 11825
subst 11794 11821 11819 11826 11829
subst 11794 11819 11796 11820 11830
subst 11794 11796 11394 11818 11831
refl 11782
law 11833
subst 11793 11781 11394 11832 11834
subst 11785 11786 11410 11791 11835
+ 11767 1
* 112 11837
+ 11783 423
= 11838 11839
spec 10262 11763 10263
spec 11840 5 11841
subst 11780 11782 11410 11836 11842
refl 11777
law 11844
subst 11779 11772 11410 11843 11845
+ 1 11774
= 11775 11847
refl 11773
law 11849
subst 11848 70 11395 11519 11850
subst 11776 11777 11416 11846 11851
spec 10262 1 10263
spec 9410 11764 11853
subst 11771 11773 11416 11852 11854
subst 11771 11416 11397 11433 11855
= 11389 423
= 11388 1
+ 11764 1
+ 11768 5
= 11860 1
+ 11763 13
+ 11767 8
+ 5 11837
= 11863 11864
* 17 10061
+ 11866 8
+ 11866 1
+ 5 11868
= 11867 11869
all 11870
spec 34 11763 1561
spec 11871 1 11872
spec 11865 5 11873
+ 11763 8
+ 11767 18
= 11876 11837
refl 11875
law 11878
subst 11877 8 13 9611 11879
+ 11768 1
+ 11767 25
= 11881 11882
+ 11866 5
+ 11884 1
= 11885 11867
all 11886
spec 23 11763 1561
spec 11887 5 11888
spec 11883 1 11889
subst 11861 11875 11862 11880 11890
subst 11861 11862 11765 11874 11891
= 11388 13
= 11387 1
* 5 11404
* 17 11407
= 11896 1
+ 5 11763
spec 8727 11763 8728
* 5 11395
+ 9394 11900
* 17 10034
+ 9397 11902
= 11903 1
+ 5 11900
+ 17 11902
= 11906 25
= 11902 1
* 64 17
spec 10365 17 10366
* 59 17
* 69 112
= 11912 10549
refl 11911
law 11914
subst 11913 59 64 11487 11915
= 1 11912
spec 84 17 11497
subst 11917 11911 11900 11918 11915
subst 11908 11911 11909 11916 11919
subst 11908 11909 11763 11910 11920
refl 11905
law 11922
subst 11907 11900 11763 11921 11923
+ 1 11902
= 11903 11925
refl 11901
law 11927
subst 11926 9394 5 9420 11928
subst 11904 11905 11898 11924 11929
spec 9427 11395 9428
subst 11897 11901 11898 11930 11931
subst 11897 11898 11764 11899 11932
= 11387 70
refl 533
law 11935
subst 11934 532 11404 11638 11936
subst 11894 11895 11764 11933 11937
refl 534
law 11939
subst 11893 533 11764 11938 11940
subst 11858 11859 11765 11892 11941
refl 535
law 11943
subst 11857 534 11765 11942 11944
subst 11762 11766 11397 11856 11945
refl 536
law 11947
subst 11761 535 11397 11946 11948
subst 11391 11743 11680 11760 11949
subst 11391 11680 11398 11742 11950
subst 11391 11398 538 11679 11951
gen 11952
gen 11953
gen 11954
mp 542 11385 11955
intro 11956
* 3587 5
* 4947 1
s 11959
= 11958 11960
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
all 11965
imp 11966 89
= 58 262
imp 11968 89
all 11969
spec 7422 193 1561
spec 329 1 1561
mp 329 11971 11972
= 113 127
imp 11974 89
all 11975
imp 11976 89
imp 750 186
imp 7245 11978
spec 11039 17 11040
spec 11979 112 11980
+ 193 5
= 11982 17
spec 551 5 1561
+ 6 17
= 11985 1
+ 51 13
+ 168 5
= 1 11988
= 11988 1
+ 1607 5
= 11991 1
+ 51 18
= 11993 216
refl 10892
law 11995
subst 11994 8 13 9611 11996
+ 1607 1
+ 51 25
= 11998 11999
spec 11442 5 11443
spec 12000 1 12001
subst 11992 10892 11987 11997 12002
= 11988 13
= 168 1
+ 5 51
spec 8727 51 8728
= 1 1604
= 1604 1
+ 5 0
s 12010
= 1616 193
add0 5
law 12013
refl 12011
law 12015
subst 12012 12010 5 12014 12016
addS 5 0
law 12018
subst 12009 12011 6 12017 12019
refl 12006
law 12021
subst 12008 12006 6 12020 12022
subst 12005 12006 9562 12007 12023
refl 7
law 12025
subst 12004 6 9562 12024 12026
subst 11990 11440 11987 12003 12027
subst 11989 7 11987 12028 12026
+ 216 5
spec 11442 1 11443
spec 11441 5 12031
= 11985 42
= 6 1
+ 1 51
spec 15 1 1561
spec 14 51 12036
= 1 12006
= 12006 1
+ 1 0
s 12040
= 12011 193
add0 1
law 12043
refl 12041
law 12045
subst 12042 12040 1 12044 12046
addS 1 0
law 12048
subst 12039 12041 193 12047 12049
refl 12035
law 12051
subst 12038 12035 193 12050 12052
subst 12034 12035 216 12037 12053
refl 11982
law 12055
subst 12033 193 216 12054 12056
subst 11986 12030 11987 12032 12057
subst 11986 11987 7 12029 12058
subst 11986 7 17 1561 12059
mp 11983 11984 12060
intro 12061
mp 553 11981 12062
mp 11977 12063 1561
mp 8749 11973 12064
* 3670 5
s 11308
= 12066 12067
imp 12068 89
all 12069
imp 12070 89
imp 12071 89
all 12072
imp 12073 89
* 3587 1
* 3586 3586
* 3586 12076
s 12077
= 12075 12078
imp 12079 89
all 12080
= 216 3586
imp 12082 89
all 12083
imp 12084 89
spec 477 510 1561
= 216 683
imp 12087 89
all 12088
imp 12089 89
imp 414 12090
imp 8924 12091
spec 421 168 1561
spec 12092 262 12093
mp 8920 12094 8955
mp 7469 12095 1561
mp 12085 12086 12096
* 3725 5
s 11293
= 12098 12099
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
all 12104
imp 12105 89
* 676 17
* 676 3669
* 12107 12108
+ 12109 5
* 3670 12110
= 12111 12067
imp 12112 89
all 12113
imp 12114 89
* 249 3586
* 1574 12116
+ 12117 1
spec 12104 12118 1561
* 3587 12118
* 4947 12117
s 12121
= 12120 12122
spec 12113 12117 1561
= 12111 1
* 3587 12117
+ 12126 12075
* 3670 12109
+ 12128 12066
= 12129 1
+ 12126 12078
* 3669 3669
* 3669 12132
s 12133
+ 12128 12134
= 12135 1
* 628 12117
s 12137
+ 12126 12138
* 5547 12109
s 12140
+ 12128 12141
= 12142 1
+ 3587 628
* 12144 12117
s 12145
+ 3670 5547
* 12147 12109
s 12148
* 1 12109
s 12150
= 12149 12151
= 1 4999
= 4999 1
+ 249 168
* 12155 627
s 12156
+ 676 249
* 12158 634
s 12159
= 12160 1
+ 3586 628
s 12162
= 1 12147
+ 3670 1
+ 3669 1
s 12166
= 12165 12167
spec 11 3586 1561
spec 12168 628 12169
refl 12144
law 12171
subst 12164 12144 12163 12170 12172
= 12160 193
* 12158 1
+ 686 358
= 12175 12176
+ 678 5
* 12178 1
+ 8172 59
= 12179 12180
all 12181
spec 80 249 1561
spec 12182 168 12183
spec 12177 627 12184
refl 12157
law 12186
subst 12174 12156 12162 12185 12187
subst 12161 12163 12144 12173 12188
* 1 634
s 12190
= 4999 12191
+ 249 17
s 12193
= 1 12158
addS 249 17
law 12196
refl 12155
law 12198
subst 12195 12155 12194 12197 12199
+ 676 112
= 1 12201
refl 12193
law 12203
subst 12202 12193 127 1561 12204
subst 1932 127 12193 12205 1934
subst 9574 12194 12155 12200 12206
refl 4947
law 12208
subst 12192 676 12155 12207 12209
subst 12154 12157 12144 12189 12210
subst 12153 4947 12144 12211 12209
refl 12146
law 12213
subst 12152 12144 4947 12212 12214
+ 12126 12137
s 12216
+ 12128 12140
s 12218
= 12219 193
= 1 12148
* 12147 1
* 3670 1
* 5547 1
+ 12223 12224
= 12222 12225
+ 3725 5
* 12227 1
* 3725 1
+ 12229 59
= 12228 12230
all 12231
spec 80 3587 1561
spec 12232 628 12233
spec 12226 12117 12234
refl 12145
law 12236
subst 12221 12145 12216 12235 12237
refl 12217
law 12239
subst 12220 12216 12145 12238 12240
addS 12126 12137
law 12242
subst 12143 12217 12146 12241 12243
subst 12143 12146 12122 12215 12244
+ 12128 193
= 12135 12246
= 1 12140
= 12140 1
* 168 1574
* 627 12116
* 12250 12251
* 634 12108
* 1 12253
= 12254 12133
* 249 12107
= 1 12256
= 12256 1
* 168 5
* 249 12259
* 249 17
* 676 12261
= 12262 686
refl 12260
law 12264
subst 12263 12259 627 1561 12265
+ 11767 10034
+ 10058 12267
+ 5 12268
= 1 12262
= 12262 1
+ 5 10058
* 10203 12272
* 9543 10041
= 12274 1
+ 12272 12267
+ 10041 1
+ 17 11459
= 12277 12278
spec 9301 10058 9302
spec 12279 12267 12280
* 51 12272
* 112 12272
+ 12282 12283
* 51 10041
* 127 10041
+ 12285 12286
= 12287 1
+ 12272 12283
+ 10041 12286
= 12290 12277
= 12286 1
+ 10034 11767
+ 1 10059
= 11427 12294
spec 15 10034 1561
spec 12295 11767 12296
* 112 10058
+ 148 12298
* 127 10036
+ 146 12300
= 12301 1
+ 10034 12298
+ 10059 12300
= 12304 11427
= 12300 1
* 5 479
* 17 10029
= 12308 70
refl 12307
law 12310
subst 12309 479 10036 10454 12311
* 10034 17
* 10059 1
* 17 9905
= 12314 12315
spec 11495 112 11496
spec 12316 17 12317
* 148 17
* 146 112
= 12320 10549
refl 12319
law 12322
subst 12321 148 10034 10790 12323
= 1 12320
* 146 1
* 127 70
= 12326 12327
spec 10765 5 10766
spec 12328 17 12329
subst 12325 12319 12298 12330 12323
subst 12306 12319 12313 12324 12331
subst 12306 12313 12307 12318 12332
subst 12306 12307 11767 12312 12333
refl 12303
law 12335
subst 12305 12298 11767 12334 12336
+ 1 12300
= 12301 12338
refl 12299
law 12340
subst 12339 148 10034 10790 12341
subst 12302 12303 12293 12337 12342
* 127 25
+ 146 9905
= 12344 12345
* 262 8
+ 9907 9559
= 12347 12348
all 12349
spec 74 112 1561
spec 12350 5 12351
spec 12346 10058 12352
subst 12292 12299 12293 12343 12353
subst 12292 12293 12267 12297 12354
refl 12289
law 12356
subst 12291 12283 12267 12355 12357
+ 1 12286
= 12287 12359
= 12285 1
* 51 10058
+ 217 12362
+ 4499 10836
= 12364 1
+ 5 12362
+ 17 10836
= 12367 25
spec 56 10058 1561
refl 12366
law 12370
subst 12368 12362 10058 12369 12371
+ 1 10836
= 12364 12373
refl 12363
law 12375
subst 12374 217 5 10850 12376
subst 12365 12366 12272 12372 12377
spec 10857 10058 10863
subst 12361 12363 12272 12378 12379
refl 12284
law 12381
subst 12360 12282 12272 12380 12382
subst 12288 12289 12276 12358 12383
spec 10958 12272 10959
subst 12275 12284 12276 12384 12385
subst 12275 12276 12269 12281 12386
* 10203 12259
* 9543 12261
= 12389 10956
= 12261 1
* 1607 5
* 10203 17
= 12393 1
+ 217 69
+ 4499 479
= 12396 1
+ 5 69
+ 17 479
= 12399 25
refl 12398
law 12401
subst 12400 69 10058 11668 12402
= 12396 11792
refl 12395
law 12405
subst 12404 217 5 10850 12406
subst 12397 12398 12272 12403 12407
= 10937 10940
spec 9566 17 9567
spec 12409 5 12410
subst 12394 12395 12272 12408 12411
= 12261 11395
refl 12259
law 12414
subst 12413 168 1607 1631 12415
subst 12391 12392 12272 12412 12416
refl 12388
law 12418
subst 12390 12259 12272 12417 12419
* 1 12261
= 12262 12421
subst 12422 249 10203 10426 12265
subst 12271 12388 12273 12420 12423
subst 12271 12273 12269 12387 12424
subst 12270 12260 12269 12425 12265
+ 5 10034
* 1607 12427
+ 17 10059
* 10203 12429
= 12430 1
+ 10058 11767
+ 12427 12432
+ 10036 11866
+ 12429 12434
= 12435 1
+ 10034 12432
+ 5 12437
+ 10059 12434
+ 17 12439
= 12440 25
= 12439 1
+ 10058 12293
+ 10059 11866
+ 10036 12444
= 12445 11459
refl 12443
law 12447
subst 12446 12293 12267 12297 12448
+ 10059 11459
+ 10036 11427
= 12450 12451
+ 10174 8
+ 10174 1
+ 5 12454
= 12453 12455
all 12456
spec 34 10034 1561
spec 12457 10058 12458
spec 12452 11767 12459
subst 12442 12443 12268 12449 12460
refl 12438
law 12462
subst 12441 12437 12268 12461 12463
+ 12429 1
+ 17 11427
= 12465 12466
spec 9301 10034 9302
spec 12467 12432 12468
subst 12436 12438 12269 12464 12469
* 51 12427
* 17 12427
+ 12471 12472
* 51 12429
* 112 12429
+ 12474 12475
= 12476 1
+ 12427 12472
+ 12429 12475
= 12479 12465
= 12475 1
+ 69 11902
* 112 10059
+ 479 12483
= 12484 1
+ 10058 11902
+ 10036 12483
= 12487 11459
= 12483 1
* 10058 112
spec 11533 112 11534
* 479 127
= 12492 9897
refl 11912
law 12494
subst 12493 69 10058 11668 12495
= 1 12492
spec 11810 112 11811
subst 12497 11912 11902 12498 12495
subst 12489 11912 12490 12496 12499
subst 12489 12490 11767 12491 12500
refl 12486
law 12502
subst 12488 11902 11767 12501 12503
+ 1 12483
= 12484 12505
refl 12482
law 12507
subst 12506 69 10058 11668 12508
subst 12485 12486 12432 12504 12509
* 112 25
+ 479 423
= 12511 12512
spec 10262 5 10263
spec 12513 10034 12514
subst 12481 12482 12432 12510 12515
refl 12478
law 12517
subst 12480 12472 12432 12516 12518
+ 1 12475
= 12476 12520
= 12474 1
+ 217 11570
* 51 10059
+ 4499 12524
= 12525 1
+ 5 11570
+ 17 12524
= 12528 25
spec 56 10034 1561
refl 12527
law 12531
subst 12529 11570 10034 12530 12532
+ 1 12524
= 12525 12534
refl 12523
law 12536
subst 12535 217 5 10850 12537
subst 12526 12527 12427 12533 12538
spec 10857 10034 10863
subst 12522 12523 12427 12539 12540
refl 12473
law 12542
subst 12521 12471 12427 12541 12543
subst 12477 12478 12433 12519 12544
spec 12409 12427 12410
subst 12431 12473 12433 12545 12546
subst 12431 12433 12269 12470 12547
* 1607 1574
* 10203 12107
= 12550 10937
= 12107 1
* 10203 5
* 9543 17
= 12554 1
+ 217 148
+ 4499 146
= 12557 1
+ 5 148
+ 17 146
= 12560 25
refl 12559
law 12562
subst 12561 148 10034 10790 12563
+ 1 146
= 12557 12565
refl 12556
law 12567
subst 12566 217 5 10850 12568
subst 12558 12559 12427 12564 12569
spec 10958 5 10959
subst 12555 12556 12427 12570 12571
= 12107 11395
refl 1574
law 12574
subst 12573 249 10203 10426 12575
subst 12552 12553 12427 12572 12576
refl 12549
law 12578
subst 12551 1574 12427 12577 12579
* 1 12107
= 12256 12581
refl 12250
law 12583
subst 12582 168 1607 1631 12584
subst 12258 12549 12428 12580 12585
subst 12258 12428 12269 12548 12586
subst 12258 12269 12260 12426 12587
subst 12258 12260 3586 12266 12588
subst 12257 12250 3586 12589 12584
* 3669 1
= 12591 12133
= 1 12253
= 12253 1
* 627 249
* 12595 3586
* 634 676
* 12597 3669
* 1 3669
= 12598 12599
* 634 1
= 12601 12190
spec 66 627 1561
spec 12602 249 12603
refl 12596
law 12605
subst 12600 12595 3586 12604 12606
= 1 12598
* 12597 1
* 634 686
= 12609 12610
* 805 5
* 12612 1
* 805 59
= 12613 12614
all 12615
spec 86 627 1561
spec 12616 249 12617
spec 12611 3586 12618
subst 12608 12596 12251 12619 12606
subst 12594 12596 12076 12607 12620
refl 12251
law 12622
subst 12593 12251 12076 12621 12623
refl 12077
law 12625
subst 12592 12076 12251 12624 12626
subst 12255 3586 12250 12590 12627
* 12107 1
* 5547 12629
* 12256 12601
= 12630 12631
* 5566 59
* 805 1
* 683 12634
= 12633 12635
all 12636
* 3365 59
* 921 70
= 12638 12639
all 12640
all 12641
spec 485 168 1561
spec 12642 627 12643
spec 12637 1574 12644
spec 12632 12116 12645
subst 12249 12252 12077 12628 12646
refl 12137
law 12648
subst 12248 12137 12077 12647 12649
refl 12131
law 12651
subst 12247 12077 12137 12650 12652
subst 12136 12139 12122 12245 12653
+ 12128 1
= 12129 12655
refl 12127
law 12657
subst 12656 12075 12078 1561 12658
subst 12130 12131 12122 12654 12659
+ 12109 1
* 3670 12661
+ 12128 12223
= 12662 12663
* 3725 8
+ 12098 12229
= 12665 12666
all 12667
spec 74 3587 1561
spec 12668 12117 12669
spec 12664 1 12670
subst 12125 12127 12122 12660 12671
mp 12123 12124 12672
intro 12673
mp 12115 12119 12674
intro 12675
mp 12106 1561 12676
intro 12677
gen 12678
mp 12081 12097 12679
intro 12680
dne 12681
mp 12074 1561 12682
intro 12683
gen 12684
mp 11970 12065 12685
intro 12686
dne 12687
mp 11967 1561 12688
intro 12689
gen 12690
mp 508 1561 12691
intro 12692
dne 12693
intro 12694
intro 12695
intro 12696
intro 12697
gen 12698
gen 12699
gen 12700
gen 12701
mp 531 11957 12702
intro 12703
* 10029 69
= 12705 1
* 112 83
* 112 69
* 127 12708
= 12709 1
* 112 10364
* 146 148
= 1 12712
spec 12328 70 12329
refl 481
law 12715
subst 12713 481 12711 12714 12716
= 12709 9905
= 12708 1
* 17 148
= 1 12720
= 12720 1
= 12720 70
refl 10364
law 12724
subst 12723 70 11395 11519 12725
subst 12722 11900 11763 11921 12726
subst 12721 10364 11763 12727 12725
* 17 64
= 12298 1
* 1 69
= 12307 59
refl 12731
law 12733
subst 12732 69 10058 11668 12734
* 11395 5
spec 11511 5 11512
* 70 5
= 12319 11395
refl 12738
law 12740
subst 12739 70 11395 11519 12741
= 1 12319
spec 11494 5 11524
subst 12743 12738 12729 12744 12741
subst 12730 12738 12736 12742 12745
subst 12730 12736 12731 12737 12746
subst 12730 12731 11763 12735 12747
= 12708 423
refl 83
law 12750
subst 12749 59 64 11487 12751
subst 12719 12729 11763 12748 12752
subst 12719 11763 10364 12728 12753
refl 12707
law 12755
subst 12718 83 10364 12754 12756
subst 12710 12711 481 12717 12757
spec 10764 59 10767
subst 12706 12707 481 12758 12759
gen 12760
gen 12761
gen 12762
gen 12763
mp 486 12704 12764
intro 12765
spec 468 1 1561
mp 414 12767 1561
* 168 1
* 17 11392
s 12770
= 12769 12771
imp 12772 89
all 12773
imp 12774 89
s 59
* 6 12776
= 12777 472
spec 12773 12776 1561
s 64
* 193 12780
* 1 1
* 1 12782
s 12783
= 12781 12784
subst 1962 5 193 1561 2021
* 6 5
s 12787
* 1931 12788
= 12789 1
+ 12782 12783
+ 12782 12791
+ 12782 12792
+ 1 12793
+ 1 12794
+ 1 12795
+ 51 12796
+ 51 12797
* 193 193
* 193 12799
s 12800
* 6 6
* 6 12802
s 12803
= 1 12804
= 12804 1
+ 12797 51
+ 470 471
+ 470 12808
+ 470 12809
+ 5 12810
+ 5 12811
+ 5 12812
+ 51 12813
+ 12814 51
= 12815 1
+ 12796 51
+ 51 12817
+ 12813 51
+ 51 12819
= 12820 216
= 12819 1
+ 51 12795
+ 1 12823
spec 10893 12795 10895
+ 12795 51
+ 1 12826
+ 12812 51
+ 5 12828
= 12829 8
= 12828 1
+ 51 12794
+ 1 12832
spec 10893 12794 10895
+ 12794 51
+ 1 12835
+ 12811 51
+ 5 12837
= 12838 8
= 12837 1
+ 51 12793
+ 1 12841
spec 10893 12793 10895
+ 12793 51
+ 1 12844
+ 12810 51
+ 5 12846
= 12847 8
= 12846 1
+ 51 12792
+ 12782 12850
+ 470 216
+ 470 1
+ 51 12853
= 12852 12854
+ 11392 8
+ 11392 1
+ 5 12857
= 12856 12858
all 12859
spec 34 12782 1561
spec 12860 51 12861
spec 12855 12792 12862
+ 12792 51
+ 12782 12864
+ 12809 51
+ 470 12866
= 12867 12853
= 12866 1
+ 51 12791
+ 12782 12870
spec 12855 12791 12862
+ 12791 51
+ 12782 12873
+ 12808 51
+ 470 12875
= 12876 12853
= 12875 1
+ 51 12783
+ 12782 12879
spec 12855 12783 12862
+ 12783 51
+ 12782 12882
+ 471 51
+ 470 12884
= 12885 12853
+ 471 1
+ 1 471
= 12887 12888
spec 15 12783 1561
spec 12889 51 12890
refl 12883
law 12892
subst 12886 12882 12879 12891 12893
+ 12808 1
+ 470 12887
= 12895 12896
+ 11392 5
+ 12898 1
= 12899 12856
all 12900
spec 23 12782 1561
spec 12901 12783 12902
spec 12897 51 12903
subst 12878 12883 12880 12894 12904
subst 12878 12880 12870 12881 12905
refl 12874
law 12907
subst 12877 12873 12870 12906 12908
+ 12809 1
+ 470 12895
= 12910 12911
spec 12901 12791 12902
spec 12912 51 12913
subst 12869 12874 12871 12909 12914
subst 12869 12871 12850 12872 12915
refl 12865
law 12917
subst 12868 12864 12850 12916 12918
+ 12810 1
+ 470 12910
= 12920 12921
spec 12901 12792 12902
spec 12922 51 12923
subst 12849 12865 12851 12919 12924
subst 12849 12851 12841 12863 12925
refl 12845
law 12927
subst 12848 12844 12841 12926 12928
+ 12811 1
+ 5 12920
= 12930 12931
spec 22 12793 9344
spec 12932 51 12933
subst 12840 12845 12842 12929 12934
subst 12840 12842 12832 12843 12935
refl 12836
law 12937
subst 12839 12835 12832 12936 12938
+ 12812 1
+ 5 12930
= 12940 12941
spec 22 12794 9344
spec 12942 51 12943
subst 12831 12836 12833 12939 12944
subst 12831 12833 12823 12834 12945
refl 12827
law 12947
subst 12830 12826 12823 12946 12948
+ 12813 1
+ 5 12940
= 12950 12951
spec 22 12795 9344
spec 12952 51 12953
subst 12822 12827 12824 12949 12954
subst 12822 12824 12797 12825 12955
refl 12818
law 12957
subst 12821 12817 12797 12956 12958
+ 12814 1
+ 51 12950
= 12960 12961
spec 11442 12796 11443
spec 12962 51 12963
subst 12816 12818 12798 12959 12964
s 12797
= 1 12815
+ 12797 0
s 12968
+ 12814 0
s 12970
= 12971 193
add0 12797
law 12973
refl 12969
law 12975
subst 12972 12968 12797 12974 12976
addS 12797 0
law 12978
subst 12816 12969 12966 12977 12979
refl 12807
law 12981
subst 12967 12807 12966 12980 12982
= 12804 193
= 12803 1
+ 1 12782
+ 1 12986
+ 51 12987
* 216 12988
+ 5 470
+ 5 12990
+ 51 12991
* 9562 12992
= 12993 1
+ 1 12792
+ 12988 12995
+ 5 12809
+ 12992 12997
= 12998 1
+ 12987 12995
+ 51 13000
+ 12991 12997
+ 51 13002
= 13003 216
= 13002 1
+ 12986 12995
+ 1 13006
+ 12990 12997
+ 5 13008
= 13009 8
= 13008 1
+ 12782 12995
+ 1 13012
+ 470 12997
+ 5 13014
= 13015 8
+ 470 8
+ 5 12853
= 13017 13018
spec 12860 1 12861
spec 13019 12792 13020
refl 13013
law 13022
subst 13016 13012 12794 13021 13023
+ 12990 1
= 13025 13018
spec 22 12782 9344
spec 13026 12995 13027
subst 13011 13013 12795 13024 13028
refl 13007
law 13030
subst 13010 13006 12795 13029 13031
+ 12991 1
+ 5 13025
= 13033 13034
spec 22 12986 9344
spec 13035 12995 13036
subst 13005 13007 12796 13032 13037
refl 13001
law 13039
subst 13004 13000 12796 13038 13040
+ 12992 1
+ 51 13033
= 13042 13043
spec 11442 12987 11443
spec 13044 12995 13045
subst 12999 13001 12797 13041 13046
* 51 12988
* 1 12988
+ 13048 13049
* 51 12992
* 5 12992
+ 13051 13052
= 13053 1
+ 12988 13049
+ 12992 13052
= 13056 13042
= 13052 1
* 1 12987
+ 52 13059
* 5 12991
+ 9394 13061
= 13062 1
+ 1 13059
+ 5 13061
= 13065 8
= 13061 1
* 1 12986
+ 12782 13068
* 5 12990
+ 470 13070
= 13071 12853
* 5 8
+ 470 59
= 13073 13074
spec 73 1 9448
spec 13075 12782 13076
refl 13069
law 13078
subst 13072 13068 12791 13077 13079
spec 13075 12986 13076
subst 13067 13069 12792 13080 13081
refl 13064
law 13083
subst 13066 13059 12792 13082 13084
+ 1 13061
= 13062 13086
refl 13060
law 13088
subst 13087 52 1 9456 13089
subst 13063 13064 12995 13085 13090
spec 9463 12987 9464
subst 13058 13060 12995 13091 13092
refl 13055
law 13094
subst 13057 13049 12995 13093 13095
+ 1 13052
= 13053 13097
= 13051 1
* 51 12987
+ 11567 13100
* 51 12991
+ 11567 13102
= 13103 1
+ 51 13100
+ 51 13102
= 13106 216
= 13102 1
* 51 12986
+ 55 13109
* 51 12990
+ 217 13111
= 13112 1
+ 1 13109
+ 5 13111
= 13115 8
= 13111 1
* 51 12782
+ 55 13118
* 51 470
+ 217 13120
= 13121 1
+ 1 13118
+ 5 13120
= 13124 8
spec 56 12782 1561
refl 13123
law 13127
subst 13125 13118 12782 13126 13128
+ 1 13120
= 13121 13130
refl 13119
law 13132
subst 13131 55 1 9964 13133
subst 13122 13123 12986 13129 13134
spec 10861 1 10862
spec 10860 12782 13136
subst 13117 13119 12986 13135 13137
refl 13114
law 13139
subst 13116 13109 12986 13138 13140
+ 1 13111
= 13112 13142
refl 13110
law 13144
subst 13143 55 1 9964 13145
subst 13113 13114 12987 13141 13146
spec 10860 12986 13136
subst 13108 13110 12987 13147 13148
refl 13105
law 13150
subst 13107 13100 12987 13149 13151
+ 1 13102
= 13103 13153
refl 13101
law 13155
subst 13154 11567 51 11582 13156
subst 13104 13105 12988 13152 13157
spec 11589 12987 11590
subst 13099 13101 12988 13158 13159
refl 13050
law 13161
subst 13098 13048 12988 13160 13162
subst 13054 13055 12996 13096 13163
spec 9566 1 9567
spec 9565 12988 13165
subst 12994 13050 12996 13164 13166
subst 12994 12996 12797 13047 13167
* 216 12799
* 9562 12802
= 13170 9563
= 12802 1
* 216 216
* 9562 9562
= 13174 1
+ 216 12986
spec 11441 12986 12031
* 1 216
+ 11587 13178
* 51 9562
* 5 9562
+ 13180 13181
= 13182 1
+ 216 13178
+ 9562 13181
= 13185 11440
= 13181 1
+ 52 12782
+ 9394 470
+ 1 470
= 13189 13190
refl 13188
law 13192
subst 13191 52 1 9456 13193
spec 9463 1 9464
subst 13187 13188 12986 13194 13195
refl 13184
law 13197
subst 13186 13178 12986 13196 13198
+ 1 13181
= 13182 13200
= 13180 1
+ 11567 217
= 13203 1
+ 51 55
+ 51 217
= 13206 216
refl 13205
law 13208
subst 13207 55 1 9964 13209
+ 1 217
= 13203 13211
refl 11588
law 13213
subst 13212 11567 51 11582 13214
subst 13204 13205 216 13210 13215
spec 11589 1 11590
subst 13202 11588 216 13216 13217
refl 13179
law 13219
subst 13201 11587 216 13218 13220
subst 13183 13184 13176 13199 13221
spec 9565 216 13165
subst 13175 13179 13176 13222 13223
subst 13175 13176 12988 13177 13224
* 216 193
* 9562 6
= 13227 9563
refl 13226
law 13229
subst 13228 193 216 12054 13230
* 1 6
= 12802 13232
refl 12799
law 13234
subst 13233 193 216 12054 13235
subst 13172 13226 13173 13231 13236
subst 13172 13173 12988 13225 13237
refl 13169
law 13239
subst 13171 12799 12988 13238 13240
* 1 12802
= 12803 13242
refl 12800
law 13244
subst 13243 193 216 12054 13245
subst 12985 13169 12989 13241 13246
subst 12985 12989 12797 13168 13247
refl 12801
law 13249
subst 12984 12800 12797 13248 13250
subst 12806 12966 12807 12983 13251
subst 12806 12807 12798 12965 13252
subst 12805 12801 12798 13253 13250
+ 51 216
+ 51 12986
* 13255 13256
+ 51 9562
+ 51 12990
* 13258 13259
= 13260 1
+ 1 12995
+ 51 13262
+ 13256 13263
+ 5 12997
+ 51 13265
+ 13259 13266
= 13267 1
+ 12986 13263
+ 51 13269
+ 12990 13266
+ 51 13271
= 13272 216
= 13271 1
+ 12782 13263
+ 1 13275
+ 470 13266
+ 5 13277
= 13278 8
= 13277 1
+ 12782 13262
+ 51 13281
+ 470 13265
+ 51 13283
= 13284 216
= 13283 1
spec 13019 12995 13020
subst 13286 13013 12795 13024 13287
refl 13282
law 13289
subst 13285 13281 12795 13288 13290
spec 12855 13262 12862
subst 13280 13282 12823 13291 13292
refl 13276
law 13294
subst 13279 13275 12823 13293 13295
spec 13026 13263 13027
subst 13274 13276 12824 13296 13297
subst 13274 12824 12797 12825 13298
refl 13270
law 13300
subst 13273 13269 12797 13299 13301
+ 13259 1
+ 51 13025
= 13303 13304
spec 11442 12986 11443
spec 13305 13263 13306
subst 13268 13270 12798 13302 13307
* 51 13256
* 216 13256
+ 13309 13310
* 51 13259
* 9562 13259
+ 13312 13313
= 13314 1
+ 13256 13310
+ 13259 13313
= 13317 13303
= 13313 1
+ 1 12791
+ 13256 13320
+ 5 12808
+ 13259 13322
= 13323 1
+ 12986 13320
+ 51 13325
+ 12990 13322
+ 51 13327
= 13328 216
= 13327 1
+ 12782 13320
+ 1 13331
+ 470 13322
+ 5 13333
= 13334 8
spec 13019 12791 13020
refl 13332
law 13337
subst 13335 13331 12995 13336 13338
spec 13026 13320 13027
subst 13330 13332 13262 13339 13340
refl 13326
law 13342
subst 13329 13325 13262 13341 13343
spec 13305 13320 13306
subst 13324 13326 13263 13344 13345
* 1 13256
+ 13309 13347
* 5 13259
+ 13312 13349
= 13350 1
+ 13256 13347
+ 13259 13349
= 13353 13303
= 13349 1
+ 52 13068
+ 9394 13070
= 13357 1
+ 1 13068
+ 5 13070
= 13360 8
refl 13359
law 13362
subst 13361 13068 12791 13077 13363
+ 1 13070
= 13357 13365
refl 13356
law 13367
subst 13366 52 1 9456 13368
subst 13358 13359 13320 13364 13369
spec 9463 12986 9464
subst 13355 13356 13320 13370 13371
refl 13352
law 13373
subst 13354 13347 13320 13372 13374
+ 1 13349
= 13350 13376
= 13312 1
+ 11567 13109
+ 11567 13111
= 13380 1
+ 51 13109
+ 51 13111
= 13383 216
refl 13382
law 13385
subst 13384 13109 12986 13138 13386
= 13380 13142
refl 13379
law 13389
subst 13388 11567 51 11582 13390
subst 13381 13382 13256 13387 13391
spec 11589 12986 11590
subst 13378 13379 13256 13392 13393
refl 13348
law 13395
subst 13377 13309 13256 13394 13396
subst 13351 13352 13321 13375 13397
spec 9565 13256 13165
subst 13319 13348 13321 13398 13399
subst 13319 13321 13263 13346 13400
refl 13316
law 13402
subst 13318 13310 13263 13401 13403
+ 1 13313
= 13314 13405
refl 13311
law 13407
subst 13406 13309 13256 13394 13408
subst 13315 13316 13264 13404 13409
* 13258 1
+ 55 9563
= 13411 13412
spec 9566 216 9567
spec 13413 13256 13414
subst 13261 13311 13264 13410 13415
subst 13261 13264 12798 13308 13416
* 193 1
s 13418
* 13255 13419
* 13258 12788
= 13421 13411
= 12788 1
+ 12986 51
+ 12990 51
= 13425 1
+ 51 12782
+ 1 13427
spec 10893 12782 10895
+ 12782 51
+ 1 13430
+ 470 51
+ 5 13432
= 13433 8
= 12853 13190
spec 15 12782 1561
spec 13435 51 13436
refl 13431
law 13438
subst 13434 13430 13427 13437 13439
spec 13026 51 13027
subst 13426 13431 13428 13440 13441
subst 13426 13428 13256 13429 13442
s 12986
= 1 13425
+ 12986 0
s 13446
+ 12990 0
s 13448
= 13449 193
add0 12986
law 13451
refl 13447
law 13453
subst 13450 13446 12986 13452 13454
addS 12986 0
law 13456
subst 13426 13447 13444 13455 13457
refl 13424
law 13459
subst 13445 13424 13444 13458 13460
= 12788 193
= 12787 1
* 216 1
* 9562 5
= 13465 1
+ 55 12782
+ 217 470
= 13468 13190
refl 13467
law 13470
subst 13469 55 1 9964 13471
spec 9565 1 13165
subst 13466 13467 12986 13472 13473
= 12787 64
refl 13418
law 13476
subst 13475 193 216 12054 13477
subst 13463 13464 12986 13474 13478
refl 13419
law 13480
subst 13462 13418 12986 13479 13481
subst 13423 13444 13424 13461 13482
subst 13423 13424 13256 13443 13483
refl 13420
law 13485
subst 13422 13419 13256 13484 13486
* 1 12788
= 12789 13488
s 193
= 1931 1
+ 216 51
+ 9562 51
= 13493 1
+ 51 12035
+ 51 12006
= 13496 216
refl 13495
law 13498
subst 13497 12035 216 12037 13499
spec 11441 51 12031
subst 13494 13495 13255 13500 13501
s 216
= 1 13493
+ 216 0
s 13505
+ 9562 0
s 13507
= 13508 193
add0 216
law 13510
refl 13506
law 13512
subst 13509 13505 216 13511 13513
addS 216 0
law 13515
subst 13494 13506 13503 13514 13516
refl 13492
law 13518
subst 13504 13492 13503 13517 13519
= 1931 193
refl 13490
law 13522
subst 13521 193 216 12054 13523
subst 13491 13503 13492 13520 13524
subst 13491 13492 13255 13502 13525
* 13490 13419
refl 13527
law 13528
subst 13489 13490 13255 13526 13529
subst 12790 13420 13257 13487 13530
subst 12790 13257 12798 13417 13531
subst 12790 12798 12801 13254 13532
subst 12785 193 5 12786 13533
mp 12778 12779 13534
intro 13535
mp 12775 1561 13536
intro 13537
gen 13538
mp 196 12768 13539
intro 13540
dne 13541
intro 13542
gen 13543
mp 478 12766 13544
intro 13545
spec 198 1 1561
= 0 1
imp 13548 89
imp 414 13549
spec 189 0 1561
spec 13550 1 13551
mp 414 13552 1561
subst 2654 1 0 1561 2658
mp 13548 13553 13554
intro 13555
mp 192 13547 13556
intro 13557
gen 13558
mp 469 13546 13559
intro 13560
= 8 249
imp 13562 89
all 13563
imp 13564 89
imp 13565 453
imp 414 13566
all 13567
imp 13568 457
imp 13569 89
imp 13570 89
imp 414 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
imp 465 13576
all 13577
= 8 0
imp 13579 89
all 13580
imp 13581 89
imp 13582 453
imp 414 13583
all 13584
imp 13585 200
imp 13586 89
imp 13587 89
imp 414 13588
imp 13589 89
imp 13590 89
all 13591
imp 13592 89
ind 465
= 59 168
imp 13595 89
all 13596
imp 13597 89
imp 13582 13598
imp 414 13599
all 13600
imp 102 89
imp 13601 13602
imp 13603 89
imp 13604 89
imp 329 13605
imp 13606 89
spec 13591 193 1561
mp 329 1561 11972
= 216 0
imp 13610 89
all 13611
imp 13612 89
spec 181 0 1561
imp 108 414
imp 410 13615
all 13616
spec 125 51 1561
spec 13617 1 13618
spec 13616 0 13619
mp 414 13620 1561
mp 13582 13621 1561
mp 13613 13614 13622
intro 13623
dne 13624
intro 13625
intro 13626
gen 13627
mp 13601 1561 13628
mp 102 13629 7963
intro 13630
mp 13604 13609 13631
intro 13632
mp 13607 13608 13633
intro 13634
mp 13593 13594 13635
= 8 676
imp 13637 89
all 13638
imp 13639 89
imp 13640 453
imp 414 13641
all 13642
imp 750 89
imp 13643 13644
imp 13645 89
imp 13646 89
imp 414 13647
imp 13648 89
imp 13649 89
all 13650
imp 13651 89
* 5 168
= 216 13653
imp 13654 89
all 13655
imp 13656 89
* 17 249
= 59 13658
imp 13659 89
all 13660
imp 13661 89
imp 13565 13662
imp 414 13663
all 13664
= 113 13653
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
imp 13665 13670
imp 13671 89
imp 13672 89
imp 13657 13673
imp 13674 89
spec 13650 13232 1561
= 216 168
imp 13677 89
all 13678
imp 13679 89
spec 421 1 1561
spec 420 6 13681
mp 414 13682 1561
spec 329 5 1561
mp 13680 13683 13684
mp 13657 1561 13685
= 1 168
imp 13687 89
= 70 112
imp 13689 89
all 13690
imp 13691 89
= 70 148
imp 13693 89
all 13694
imp 13695 89
imp 13692 13696
spec 434 1 1561
spec 433 5 13698
spec 13697 168 13699
imp 494 546
imp 414 13701
spec 13702 1 1561
mp 414 13703 1561
spec 436 17 11274
spec 209 168 8701
mp 13565 13706 1561
mp 13688 13707 1561
mp 357 13705 13708
mp 449 13704 13709
mp 453 13700 13710
mp 13662 1561 13711
intro 13712
= 64 13653
spec 13660 5 1561
= 11395 13658
subst 2654 1 168 1561 2658
* 1 249
= 358 13718
spec 66 168 1561
spec 13719 5 13720
subst 13716 168 1 13717 13721
mp 13714 13715 13722
intro 13723
mp 13662 1561 13724
intro 13725
mp 13688 13713 13726
intro 13727
dne 13728
intro 13729
intro 13730
gen 13731
mp 13665 1561 13732
= 8 13653
imp 13734 89
all 13735
imp 13736 89
spec 7062 1 7063
spec 8866 13232 13738
mp 121 13739 1561
spec 444 1 1561
spec 443 6 13741
mp 13680 13742 13684
mp 13737 13740 13743
mp 13669 13733 13744
intro 13745
mp 13672 13686 13746
intro 13747
mp 13675 13676 13748
intro 13749
intro 13750
mp 121 1561 1561
intro 13752
intro 13753
mp 458 1561 13754
intro 13755
dne 13756
mp 121 13751 13757
intro 13758
mp 456 1561 1561
intro 13760
intro 13761
mp 458 1561 13762
intro 13763
dne 13764
mp 456 13759 13765
intro 13766
mp 459 1561 1561
intro 13768
intro 13769
mp 461 1561 13770
intro 13771
dne 13772
mp 459 13767 13773
intro 13774
mp 461 1561 7223
intro 13776
dne 13777
mp 414 13775 13778
intro 13779
mp 462 13780 1561
mp 13652 1561 13781
intro 13782
gen 13783
mp 464 1561 13784
intro 13785
dne 13786
intro 13787
gen 13788
mp 13578 13636 13789
gen 13790
mp 467 13561 13791
intro 13792
+ 9397 1
= 13794 69
imp 13795 89
all 13796
imp 13797 89
= 25 9397
imp 13799 89
all 13800
imp 13801 89
= 113 10248
imp 13803 89
all 13804
imp 13805 89
+ 10248 1
= 13807 5
imp 13808 89
all 13809
imp 13810 89
imp 13811 121
imp 13806 13812
spec 8867 9394 8868
spec 13813 59 13814
= 5 9394
spec 8708 9394 8709
= 1 9397
refl 9394
law 13819
subst 13818 9394 5 9420 13820
mp 13816 13817 13821
mp 13802 13815 13822
= 13807 148
imp 13824 89
all 13825
imp 13826 89
imp 414 13827
imp 11083 13828
= 147 10259
imp 13830 89
all 13831
imp 13832 89
imp 108 13833
imp 8916 13834
all 13835
= 6792 112
imp 13837 89
all 13838
imp 13839 89
* 262 17
+ 13841 1
= 13842 148
imp 13843 89
all 13844
imp 13845 89
imp 108 13846
imp 13840 13847
all 13848
all 13849
spec 157 5 1561
spec 13850 5 13851
spec 13836 51 13852
spec 13829 1 13853
mp 7258 13854 7260
mp 414 13855 1561
mp 13798 13823 13856
intro 13857
gen 13858
gen 13859
mp 445 13793 13860
intro 13861
+ 1604 1
= 13863 12006
imp 13864 89
all 13865
imp 13866 89
= 10126 18
imp 13868 89
all 13869
imp 13870 89
imp 13871 8864
all 13872
spec 166 5 1561
spec 13873 1 13874
spec 164 51 13875
= 169 12006
imp 13877 89
all 13878
imp 13879 89
= 13863 168
imp 13881 89
all 13882
imp 13883 89
+ 1605 1
= 13885 249
imp 13886 89
all 13887
imp 13888 89
= 13885 5
imp 13890 89
all 13891
imp 13892 89
imp 7323 13893
imp 13889 13894
+ 9575 1
= 13896 17
imp 13897 89
all 13898
imp 13899 89
= 13896 5
imp 13901 89
all 13902
imp 13903 89
imp 108 13904
imp 13900 13905
all 13906
spec 125 12006 1561
spec 13907 6 13908
spec 13895 12035 13909
= 12006 6
imp 12009 13893
spec 110 12006 1561
spec 13912 6 13913
refl 6
law 13915
subst 13687 6 9562 12024 13916
subst 12009 9562 6 13917 12007
mp 13911 13914 13918
mp 13884 13910 13919
= 7 12006
imp 13921 89
all 13922
imp 13923 89
= 780 168
imp 13925 89
all 13926
imp 13927 89
imp 186 7323
imp 13928 13929
spec 7332 193 7333
spec 13930 12035 13931
mp 173 13932 1561
= 193 12035
imp 12034 186
spec 110 193 1561
spec 13935 12035 13936
subst 12038 12035 216 12037 12052
subst 12034 216 12035 13938 12054
mp 13934 13937 13939
mp 13924 13933 13940
mp 13880 13920 13941
mp 13867 13876 13942
intro 13943
gen 13944
gen 13945
mp 438 13862 13946
intro 13947
= 9905 479
imp 13949 89
all 13950
imp 13951 89
* 112 64
= 13953 69
spec 13950 64 1561
* 127 10058
= 13956 1
* 423 5
* 10259 17
= 13959 11395
refl 13958
law 13961
subst 13960 423 17 1561 13962
= 1 13959
spec 10765 1 10766
spec 10294 5 13965
subst 13964 13958 13953 13966 13962
subst 13957 13958 69 13963 13967
mp 13954 13955 13968
intro 13969
mp 13952 1561 13970
intro 13971
gen 13972
mp 426 1561 13973
intro 13974
dne 13975
intro 13976
gen 13977
gen 13978
gen 13979
mp 435 13948 13980
intro 13981
+ 11567 1
= 13983 69
imp 13984 89
all 13985
imp 13986 89
= 216 11567
imp 13988 89
all 13989
imp 13990 89
= 13983 5
imp 13992 89
all 13993
imp 13994 89
imp 13995 414
imp 13991 13996
spec 13617 11567 13618
spec 13997 59 13998
= 51 11567
= 51 1
imp 14001 414
spec 110 51 1561
spec 14002 11567 14003
= 1 11567
refl 11567
law 14006
subst 14005 11567 51 11582 14007
mp 14000 14004 14008
mp 13991 13999 14009
= 13983 148
imp 14011 89
all 14012
imp 14013 89
imp 414 14014
imp 608 14015
= 8935 10259
imp 14017 89
all 14018
imp 14019 89
imp 108 14020
imp 490 14021
all 14022
spec 8950 5 8951
spec 14023 51 14024
spec 14016 1 14025
mp 410 14026 1561
mp 414 14027 1561
mp 13987 14010 14028
intro 14029
intro 14030
gen 14031
gen 14032
mp 422 13982 14033
intro 14034
imp 386 89
all 14036
= 7981 17
imp 14038 89
all 14039
imp 14040 89
imp 14041 89
imp 731 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
* 193 5
spec 370 14048 1561
spec 14047 17 14049
imp 739 89
all 14051
imp 14052 89
spec 14051 1 1561
imp 7988 739
* 511 1
+ 14056 5
= 14057 627
imp 14058 89
all 14059
imp 14060 89
imp 14061 89
imp 6921 14062
imp 14063 89
imp 14064 7298
all 14065
= 379 634
imp 14067 89
all 14068
imp 14069 89
imp 14070 89
imp 377 14071
imp 14072 89
= 634 388
imp 14074 89
all 14075
imp 14076 89
imp 14077 89
imp 377 14078
imp 14079 89
imp 14073 14080
all 14081
all 14082
spec 399 112 1561
spec 14083 17 14084
spec 14066 5 14085
spec 14055 1 14086
mp 386 14087 1561
mp 395 14054 14088
intro 14089
mp 14053 1561 14090
intro 14091
gen 14092
mp 14037 14050 14093
intro 14094
dne 14095
gen 14096
gen 14097
gen 14098
mp 406 14035 14099
intro 14100
mp 385 1561 8115
intro 14102
dne 14103
mp 377 1561 14104
mp 383 1561 1561
intro 14106
intro 14107
mp 385 1561 14108
intro 14109
dne 14110
spec 266 1 1561
= 1 8128
subst 14113 379 127 1561 8136
subst 4083 379 388 8137 14114
mp 389 14112 14115
intro 14116
mp 268 1561 14117
intro 14118
gen 14119
mp 382 14111 14120
intro 14121
dne 14122
mp 392 14105 14123
intro 14124
intro 14125
gen 14126
gen 14127
gen 14128
gen 14129
mp 400 14101 14130
intro 14131
= 359 168
imp 14133 89
all 14134
imp 14135 89
imp 14136 89
imp 357 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 369 14142
all 14143
= 7 168
imp 14145 89
all 14146
imp 14147 89
+ 12769 5
= 14149 0
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
imp 14148 14154
imp 14155 89
imp 14156 89
all 14157
imp 14158 89
ind 369
+ 58 0
= 14161 0
imp 14162 89
all 14163
imp 14164 89
imp 14165 89
imp 329 14166
imp 14167 89
spec 14157 0 1561
* 193 0
+ 14170 0
= 14171 0
spec 14163 0 1561
* 6 0
+ 14174 0
= 14175 1
mul0 193
law 14177
add0 14170
law 14179
subst 14176 14170 0 14178 14180
mp 14172 14173 14181
intro 14182
mp 14165 13609 14183
intro 14184
mp 14168 14169 14185
intro 14186
mp 14159 14160 14187
+ 686 5
= 14189 249
imp 14190 89
all 14191
imp 14192 89
imp 14193 89
imp 11061 14194
imp 14195 89
imp 14196 89
all 14197
imp 14198 89
mp 363 1561 1561
intro 14200
intro 14201
mp 365 1561 14202
intro 14203
dne 14204
+ 8172 5
= 14206 676
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 11152 14211
imp 14212 89
imp 14213 89
all 14214
imp 14215 89
= 6 249
imp 14217 89
+ 3862 1
= 14219 676
imp 14220 89
all 14221
imp 14222 89
+ 686 168
= 14224 249
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
imp 14223 14229
imp 14230 89
spec 14214 6 1561
imp 12005 89
= 251 5
imp 14234 89
all 14235
imp 14236 89
imp 14233 14237
imp 7323 14238
spec 210 6 1561
spec 14239 249 14240
mp 7266 14241 1561
mp 14218 14242 1561
mp 14223 1561 14243
+ 358 6
= 14245 168
spec 14226 1 1561
+ 683 168
= 14248 1
s 359
s 8158
= 14251 193
refl 14250
law 14253
subst 14252 359 17 1561 14254
addS 358 5
law 14256
subst 14249 14250 168 14255 14257
mp 14246 14247 14258
intro 14259
mp 14228 14244 14260
intro 14261
mp 14231 14232 14262
intro 14263
mp 14216 1561 14264
intro 14265
+ 686 0
= 14267 249
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
imp 8924 14272
imp 14273 89
spec 14214 0 1561
spec 329 112 1561
mp 8924 1561 14276
* 249 193
+ 14278 0
= 14279 168
spec 14269 193 1561
+ 8594 0
= 14282 1
+ 358 249
= 8439 1
+ 64 1
+ 64 168
= 14286 14287
= 1 676
subst 13687 6 249 1561 13916
refl 249
law 14291
subst 14289 249 6 14290 14292
+ 58 6
refl 14294
law 14295
subst 14288 6 249 14293 14296
subst 14285 14245 168 14258 14297
mulS 249 1
law 14299
add0 14278
law 14301
subst 14283 14278 14284 14300 14302
subst 14283 14284 168 14298 14303
mp 14280 14281 14304
intro 14305
mp 14271 14277 14306
intro 14307
mp 14274 14275 14308
intro 14309
mp 14216 1561 14310
intro 14311
mp 14218 14266 14312
intro 14313
dne 14314
mp 14216 1561 14315
intro 14316
gen 14317
mp 362 14205 14318
intro 14319
dne 14320
intro 14321
mp 365 1561 8330
intro 14323
dne 14324
mp 357 14322 14325
mp 14199 1561 14326
intro 14327
gen 14328
mp 368 1561 14329
intro 14330
dne 14331
intro 14332
gen 14333
mp 14144 14188 14334
gen 14335
mp 371 14132 14336
intro 14337
s 232
s 14339
= 14340 224
imp 14341 89
all 14342
imp 14343 89
imp 14344 89
imp 222 14345
imp 14346 89
= 14340 241
imp 14348 89
all 14349
imp 14350 89
imp 14351 89
imp 239 14352
imp 14353 89
= 14340 264
imp 14355 89
all 14356
imp 14357 89
imp 14358 89
imp 261 14359
imp 14360 89
= 14340 279
imp 14362 89
all 14363
imp 14364 89
imp 14365 89
imp 277 14366
imp 14367 89
= 14340 297
imp 14369 89
all 14370
imp 14371 89
imp 14372 89
imp 295 14373
imp 14374 89
imp 14368 14375
imp 14361 14376
imp 334 14377
all 14378
all 14379
all 14380
imp 14354 89
imp 14381 14382
imp 14383 89
imp 14384 89
imp 14354 14385
imp 14386 89
imp 14387 89
imp 14347 14388
imp 14389 89
imp 14390 89
all 14391
imp 14392 89
spec 351 14340 1561
s 11567
= 216 14395
imp 14396 89
all 14397
imp 14398 89
* 1 14395
+ 14400 0
= 14340 14401
imp 14402 89
all 14403
imp 14404 89
imp 14405 89
imp 14399 14406
imp 14407 89
* 232 51
s 14409
= 233 14410
imp 14411 89
all 14412
imp 14413 89
* 1 14410
+ 14415 51
= 14340 14416
imp 14417 89
all 14418
imp 14419 89
imp 14420 89
imp 14414 14421
imp 14422 89
* 249 51
s 14424
= 169 14425
imp 14426 89
all 14427
imp 14428 89
* 1 14425
+ 14430 17
= 14340 14431
imp 14432 89
all 14433
imp 14434 89
imp 14435 89
imp 14429 14436
imp 14437 89
* 250 51
s 14439
= 7 14440
imp 14441 89
all 14442
imp 14443 89
* 1 14440
+ 14445 5
= 14340 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14444 14451
imp 14452 89
* 289 51
s 14454
= 288 14455
imp 14456 89
all 14457
imp 14458 89
* 1 14455
+ 14460 18
= 14340 14461
imp 14462 89
all 14463
imp 14464 89
imp 14465 89
imp 14459 14466
imp 14467 89
imp 14453 14468
imp 14438 14469
imp 334 14470
all 14471
all 14472
all 14473
imp 14423 89
imp 14474 14475
imp 14476 89
imp 14477 89
imp 14423 14478
imp 14479 89
imp 14480 89
imp 14408 14481
imp 14482 89
spec 14391 51 1561
+ 51 51
= 14485 14395
spec 14397 51 1561
= 1 14395
= 14395 1
= 1 14485
= 14485 1
+ 51 0
s 14492
= 14493 193
add0 51
law 14495
refl 14493
law 14497
subst 14494 14492 51 14496 14498
addS 51 0
law 14500
subst 14491 14493 232 14499 14501
refl 14485
law 14503
subst 14490 14485 232 14502 14504
= 14395 193
refl 14395
law 14507
subst 14506 11567 51 11582 14508
subst 14489 232 14485 14505 14509
subst 14488 14395 14485 14510 14508
mp 14486 14487 14511
intro 14512
mp 14399 1561 14513
* 232 14395
+ 14515 0
= 14340 14516
spec 14403 232 1561
= 14340 1
+ 51 14485
+ 51 14520
= 1 14516
= 14516 1
+ 14521 0
add0 14521
law 14525
= 14516 12040
= 14515 1
* 14485 14485
= 14529 1
+ 14485 14485
+ 14485 1
= 14532 13255
spec 11442 51 11443
spec 14533 14485 14534
* 51 14485
+ 14536 14536
= 14537 1
+ 14485 14536
= 14539 14532
= 14536 1
+ 11567 11567
= 14542 1
+ 51 11567
= 14544 216
refl 14544
law 14546
subst 14545 11567 51 11582 14547
+ 1 11567
= 14542 14549
refl 14542
law 14551
subst 14550 11567 51 11582 14552
subst 14543 14544 14485 14548 14553
spec 11589 51 11590
subst 14541 14542 14485 14554 14555
refl 14539
law 14557
subst 14540 14536 14485 14556 14558
+ 1 14536
= 14537 14560
refl 14537
law 14562
subst 14561 14536 14485 14556 14563
subst 14538 14539 14531 14559 14564
* 14485 1
+ 55 55
= 14566 14567
spec 9566 51 9567
spec 14568 14485 14569
subst 14530 14537 14531 14565 14570
subst 14530 14531 14521 14535 14571
* 14485 14395
= 14573 14566
refl 14573
law 14575
subst 14574 14395 14485 14510 14576
= 14515 14400
refl 14515
law 14579
subst 14578 232 14485 14505 14580
subst 14528 14573 14529 14577 14581
subst 14528 14529 14521 14572 14582
refl 14516
law 14584
subst 14527 14515 14521 14583 14585
subst 14523 14524 14521 14526 14586
subst 14522 14516 14521 14587 14585
+ 14520 51
= 14589 1
+ 14485 51
+ 51 14591
= 14592 216
spec 14533 51 14534
refl 14592
law 14595
subst 14593 14591 14520 14594 14596
+ 14520 1
+ 51 14532
= 14598 14599
spec 11442 14485 11443
spec 14600 51 14601
subst 14590 14592 14521 14597 14602
s 14520
= 1 14589
+ 14520 0
s 14606
= 14607 193
add0 14520
law 14609
refl 14607
law 14611
subst 14608 14606 14520 14610 14612
addS 14520 0
law 14614
subst 14590 14607 14604 14613 14615
refl 14589
law 14617
subst 14605 14589 14604 14616 14618
= 14340 193
= 14339 1
s 14485
= 1 14591
= 14591 1
+ 14485 0
s 14625
= 14626 193
add0 14485
law 14628
refl 14626
law 14630
subst 14627 14625 14485 14629 14631
addS 14485 0
law 14633
subst 14624 14626 14622 14632 14634
refl 14591
law 14636
subst 14623 14591 14622 14635 14637
= 14339 193
refl 14339
law 14640
subst 14639 232 14485 14505 14641
subst 14621 14622 14591 14638 14642
subst 14621 14591 14520 14594 14643
refl 14340
law 14645
subst 14620 14339 14520 14644 14646
subst 14519 14604 14589 14619 14647
subst 14519 14589 14521 14603 14648
subst 14519 14521 14516 14588 14649
mp 14517 14518 14650
intro 14651
mp 14405 14514 14652
intro 14653
mp 14408 1561 14654
+ 232 51
= 14656 14410
spec 14412 51 1561
= 14656 1
= 1 14410
= 14410 1
= 14410 193
= 14409 1
* 14485 51
= 14664 1
spec 14568 51 14569
subst 14665 14542 14485 14554 14666
= 14409 52
refl 14409
law 14669
subst 14668 232 14485 14505 14670
subst 14663 14664 14485 14667 14671
refl 14410
law 14673
subst 14662 14409 14485 14672 14674
subst 14661 14622 14591 14638 14675
subst 14661 14591 14520 14594 14676
subst 14660 14410 14520 14677 14674
= 14656 12035
refl 14656
law 14680
subst 14679 232 14485 14505 14681
subst 14659 14591 14520 14594 14682
subst 14659 14520 14410 14678 14683
mp 14657 14658 14684
intro 14685
mp 14414 1561 14686
* 51 14410
+ 14688 51
= 14340 14689
spec 14418 51 1561
= 1 14689
= 14689 1
= 14689 12035
= 14688 1
* 51 14520
= 14696 1
+ 11567 14536
= 14698 1
+ 51 14536
= 14700 216
refl 14700
law 14702
subst 14701 14536 14485 14556 14703
= 14698 14560
refl 14698
law 14706
subst 14705 11567 51 11582 14707
subst 14699 14700 14520 14704 14708
spec 11589 14485 11590
subst 14697 14698 14520 14709 14710
= 14688 55
refl 14688
law 14713
subst 14712 14410 14520 14677 14714
subst 14695 14696 14520 14711 14715
refl 14689
law 14717
subst 14694 14688 14520 14716 14718
subst 14693 14589 14521 14603 14719
subst 14692 14689 14521 14720 14718
subst 14519 14521 14689 14721 14649
mp 14690 14691 14722
intro 14723
mp 14420 14687 14724
intro 14725
mp 14423 1561 14726
= 251 249
imp 14728 89
all 14729
imp 14730 89
spec 181 168 1561
= 3664 51
imp 14733 89
all 14734
imp 14735 89
imp 414 3848
imp 14736 14737
spec 3861 51 3863
spec 14738 168 14739
mp 334 14740 1561
mp 8920 14741 8955
mp 14731 14732 14742
intro 14743
dne 14744
intro 14745
intro 14746
intro 14747
gen 14748
gen 14749
gen 14750
mp 14474 1561 14751
mp 14423 14752 14726
intro 14753
mp 14477 14727 14754
intro 14755
mp 14480 14655 14756
intro 14757
mp 14483 14484 14758
intro 14759
mp 14393 14394 14760
intro 14761
mp 353 14338 14762
intro 14763
imp 97 329
spec 175 0 1561
spec 14765 1 14766
mp 97 14767 2023
gen 14768
mp 330 14764 14769
intro 14770
imp 255 14377
all 14772
all 14773
all 14774
imp 14347 89
imp 14775 14776
imp 14777 89
imp 14778 89
imp 14354 14779
imp 14780 89
imp 14781 89
imp 14347 14782
imp 14783 89
imp 14784 89
all 14785
imp 14786 89
spec 323 14340 1561
imp 255 14470
all 14789
all 14790
all 14791
imp 14408 89
imp 14792 14793
imp 14794 89
imp 14795 89
imp 14423 14796
imp 14797 89
imp 14798 89
imp 14408 14799
imp 14800 89
spec 14785 51 1561
= 2 249
imp 14803 89
all 14804
imp 14805 89
= 3664 0
imp 14807 89
all 14808
imp 14809 89
imp 97 3848
imp 14810 14811
spec 3861 0 3863
spec 14812 168 14813
mp 255 14814 1561
spec 97 168 1561
mp 14806 14815 14816
mp 14731 14732 14817
intro 14818
dne 14819
intro 14820
intro 14821
intro 14822
gen 14823
gen 14824
gen 14825
mp 14792 1561 14826
mp 14408 14827 14654
intro 14828
mp 14795 14727 14829
intro 14830
mp 14798 14655 14831
intro 14832
mp 14801 14802 14833
intro 14834
mp 14787 14788 14835
intro 14836
mp 325 14771 14837
intro 14838
spec 7332 1 7333
spec 11038 5 14840
spec 7693 1 7694
mp 108 14842 1561
mp 187 14843 1561
mp 186 14841 14844
mp 204 14845 1561
mp 7314 7315 14846
intro 14847
dne 14848
intro 14849
intro 14850
gen 14851
gen 14852
mp 215 14839 14853
intro 14854
mp 192 13547 1561
= 677 112
imp 14857 89
all 14858
imp 14859 89
spec 14858 1 1561
+ 676 5
= 14862 1
= 1 133
refl 135
law 14865
subst 14864 135 17 1561 14866
subst 1655 17 135 14867 1939
= 14862 128
+ 51 1610
+ 112 193
+ 127 6
= 1 14872
= 14872 1
+ 112 216
+ 127 9562
= 14876 1
+ 51 113
+ 51 1653
= 14879 216
refl 14878
law 14881
subst 14880 113 1610 1944 14882
+ 127 216
+ 51 128
= 14884 14885
spec 9810 51 9811
spec 14886 1 14887
subst 14877 14878 14870 14883 14888
= 14872 128
refl 14871
law 14891
subst 14890 193 216 12054 14892
subst 14874 14875 14870 14889 14893
subst 14873 14871 14870 14894 14892
+ 10203 1
+ 9543 5
= 14897 1
+ 9543 1
= 14899 14885
spec 11442 112 11443
spec 14900 1 14901
subst 14898 14878 14870 14883 14902
= 14862 13
refl 780
law 14905
subst 14904 249 10203 10426 14906
subst 14863 14896 14870 14903 14907
subst 14863 14870 14871 14895 14908
subst 14869 193 5 12786 14909
subst 14863 135 17 14868 14910
mp 11033 14861 14911
intro 14912
mp 14860 1561 14913
intro 14914
gen 14915
mp 196 14856 14916
intro 14917
dne 14918
mp 11036 1561 14919
intro 14920
= 112 113
= 1 1617
refl 1615
law 14924
subst 14923 1615 17 1621 14925
subst 14922 0 1 13554 14926
subst 3230 25 5 1561 14927
mp 37 1561 14928
intro 14929
dne 14930
mp 11036 1561 14931
intro 14932
mp 192 14921 14933
intro 14934
dne 14935
mp 11036 1561 14936
intro 14937
gen 14938
mp 107 1561 14939
intro 14940
dne 14941
intro 14942
intro 14943
gen 14944
gen 14945
mp 211 14855 14946
intro 14947
imp 186 89
= 8 168
imp 14950 89
all 14951
imp 14952 89
imp 14949 14953
all 14954
imp 206 14955
all 14956
imp 97 89
imp 14958 13582
all 14959
ind 206
mp 97 1561 2023
intro 14962
dne 14963
intro 14964
gen 14965
mp 14960 14961 14966
= 25 249
imp 14968 89
all 14969
imp 14970 89
spec 175 1 1561
spec 174 17 14972
imp 13644 494
spec 14974 1 1561
imp 750 6025
spec 175 17 1561
spec 14976 1 14977
mp 121 14978 1561
subst 5945 193 5 12786 14979
mp 11036 1561 14980
intro 14981
mp 457 14975 14982
mp 449 14973 14983
subst 13640 193 5 12786 14984
mp 14971 1561 14985
intro 14986
gen 14987
mp 196 14856 14988
intro 14989
dne 14990
mp 14953 1561 14991
intro 14992
spec 97 6 1561
subst 13565 0 1 13554 14994
mp 14953 1561 14995
intro 14996
mp 192 14993 14997
intro 14998
dne 14999
intro 15000
gen 15001
intro 15002
gen 15003
mp 14957 14967 15004
mp 207 14948 15005
intro 15006
= 193 0
imp 15008 89
= 6 193
imp 15010 89
all 15011
imp 15012 89
imp 15009 15013
imp 198 15014
all 15015
= 0 0
imp 15017 89
= 0 193
imp 15019 89
all 15020
imp 15021 89
imp 15018 15022
ind 198
refl 0
law 15025
mp 15017 1561 15026
intro 15027
dne 15028
intro 15029
mp 15023 15024 15030
= 193 193
spec 15011 1 1561
refl 193
law 15034
mp 15032 15033 15035
intro 15036
intro 15037
intro 15038
gen 15039
mp 15016 15031 15040
mp 199 15007 15041
intro 15042
mp 186 14841 1561
spec 110 1 1561
spec 109 5 15045
subst 1962 5 1 1561 2021
mp 2654 15046 15047
mp 204 15044 15048
mp 7314 7315 15049
intro 15050
intro 15051
gen 15052
gen 15053
mp 190 15043 15054
intro 15055
nz 1
law 15057
+ 5 193
= 15059 12010
+ 1 6
= 15061 12040
= 6 0
imp 15062 15063
+ 1 168
= 15065 13
= 168 5
imp 15066 15067
all 15068
spec 46 193 1561
spec 15069 0 15070
spec 15064 5 15071
+ 17 6
= 15073 1
= 1 1615
refl 12010
law 15076
subst 15075 12010 5 12014 15077
subst 11990 5 12010 15078 1561
+ 17 9562
= 15080 1
+ 17 216
= 15082 11999
spec 9653 51 9654
spec 15083 1 15084
subst 15081 10892 11987 11997 15085
= 15073 25
refl 15059
law 15088
subst 15087 193 216 12054 15089
subst 15074 10891 11987 15086 15090
subst 15074 11987 7 12029 15091
subst 15074 7 12010 15079 15092
mp 15060 15072 15093
mp 15008 15058 15094
mp 89 1561 15095
intro 15096
gen 15097
mp 179 1561 15098
intro 15099
dne 15100
intro 15101
gen 15102
mp 182 15056 15103
intro 15104
spec 13926 1 1561
+ 249 5
= 15107 193
= 1 135
refl 25
law 15110
subst 15109 25 5 1561 15111
subst 1962 5 25 15112 2021
= 15107 1
+ 51 42
s 25
= 1 3699
= 3699 1
+ 42 51
+ 5 112
+ 15120 51
= 15121 1
+ 1 1607
spec 10893 17 10895
+ 1 1604
+ 5 1605
= 15126 8
refl 15125
law 15128
subst 15127 1604 1607 1613 15129
+ 15120 1
= 15131 9651
spec 22 17 9344
spec 15132 51 15133
subst 15122 15125 15123 15130 15134
subst 15122 15123 15115 15124 15135
s 42
= 1 15121
+ 42 0
s 15139
+ 15120 0
s 15141
= 15142 193
add0 42
law 15144
refl 15140
law 15146
subst 15143 15139 42 15145 15147
addS 42 0
law 15149
subst 15122 15140 15137 15148 15150
refl 15119
law 15152
subst 15138 15119 15137 15151 15153
= 3699 193
spec 1611 1 1612
refl 15116
law 15157
subst 15155 25 42 15156 15158
subst 15118 15137 15119 15154 15159
subst 15118 15119 15115 15136 15160
subst 15117 15116 15115 15161 15158
+ 10203 5
= 15163 1
+ 51 135
= 15165 216
refl 11999
law 15167
subst 15166 25 42 15156 15168
= 14896 14878
spec 11442 17 11443
spec 15170 1 15171
subst 15164 11999 15115 15169 15172
= 15107 13
refl 169
law 15175
subst 15174 168 1607 1631 15176
subst 15114 11998 15115 15173 15177
subst 15114 15115 15116 15162 15178
subst 15108 25 5 15113 15179
mp 170 15106 15180
intro 15181
mp 13928 1561 15182
intro 15183
gen 15184
mp 107 1561 15185
intro 15186
dne 15187
intro 15188
gen 15189
gen 15190
mp 176 15105 15191
intro 15192
+ 113 5
= 15194 18
= 10126 113
= 1653 112
imp 15196 15197
= 6741 8
= 6740 5
imp 15199 15200
all 15201
spec 40 113 1561
spec 15202 17 15203
spec 15198 5 15204
+ 1653 17
= 15206 1
+ 1 15120
+ 133 5
= 1 15209
= 15209 1
+ 17 127
+ 15212 5
= 15213 1
+ 5 1610
spec 32 112 9669
+ 17 1653
= 15217 25
refl 9651
law 15219
subst 15218 113 1610 1944 15220
+ 15212 1
+ 17 128
= 15222 15223
spec 9301 112 9302
spec 15224 1 15225
subst 15214 9651 15215 15221 15226
subst 15214 15215 15208 15216 15227
= 15209 13
spec 1942 5 1943
refl 159
law 15231
subst 15229 135 15120 15230 15232
subst 15211 15131 15208 15228 15233
subst 15210 159 15208 15234 15232
+ 1610 5
+ 1766 17
= 15237 1
+ 1 135
+ 5 133
= 15240 8
refl 15239
law 15242
subst 15241 135 15120 15230 15243
+ 1766 1
= 15245 9819
spec 22 112 9344
spec 15246 5 15247
subst 15238 15239 15208 15244 15248
= 15206 42
refl 15194
law 15251
subst 15250 113 1610 1944 15252
subst 15207 15236 15208 15249 15253
subst 15207 15208 159 15235 15254
subst 15207 159 18 1561 15255
mp 15195 15205 15256
mp 114 1652 15257
intro 15258
mp 132 1561 15259
intro 15260
gen 15261
mp 162 1561 15262
intro 15263
dne 15264
intro 15265
gen 15266
gen 15267
gen 15268
mp 167 15193 15269
intro 15270
* 262 112
+ 15272 1
= 15273 146
imp 15274 89
all 15275
imp 15276 89
* 627 127
+ 15278 1
= 15279 15272
imp 15280 89
all 15281
imp 15282 89
+ 10034 9905
+ 15272 15284
= 15285 146
spec 15281 15284 1561
+ 10059 64
+ 15278 15288
= 15289 10549
= 1 9184
refl 590
law 15292
subst 15291 590 127 1561 15293
subst 2930 127 590 15294 2932
* 9184 5
+ 10059 15296
+ 15278 15297
* 9184 1
= 15298 15299
= 1 1653
refl 113
law 15302
subst 15301 113 17 1561 15303
subst 1655 17 113 15304 1939
= 15298 1
+ 10034 10174
+ 9225 15307
+ 64 15308
* 590 113
* 9184 1653
= 1 15311
= 15311 1
+ 5 262
* 15314 1610
+ 17 627
* 15316 1766
= 15317 1
+ 64 10034
+ 9225 10174
+ 15319 15320
+ 10058 10059
* 127 627
+ 9244 15323
+ 15322 15324
= 15325 1
+ 10034 15320
+ 64 15327
+ 10059 15324
+ 10058 15329
= 15330 10077
+ 10059 9271
+ 9244 11427
= 15332 15333
spec 12457 9225 12458
spec 15334 10174 15335
refl 15328
law 15337
subst 15331 15327 15308 15336 15338
+ 15322 1
+ 10058 11427
= 15340 15341
spec 10194 10034 10195
spec 15342 15320 15343
subst 15326 15328 15309 15339 15344
* 5 1610
* 262 1610
+ 15346 15347
* 17 1766
* 627 1766
+ 15349 15350
= 15351 1
+ 15319 15347
+ 15322 15350
= 15354 15340
= 15350 1
+ 9559 15272
+ 9878 15278
= 15358 1
+ 9225 15272
+ 9244 15278
= 15361 9271
spec 9885 112 9886
refl 15360
law 15364
subst 15362 15272 10174 15363 15365
+ 1 15278
= 15358 15367
refl 15357
law 15369
subst 15368 9559 9225 9887 15370
subst 15359 15360 15320 15366 15371
* 627 8
+ 9878 9884
= 15373 15374
* 634 8
* 634 5
+ 15377 12601
= 15376 15378
all 15379
spec 74 262 1561
spec 15380 1 15381
spec 15375 112 15382
subst 15356 15357 15320 15372 15383
refl 15353
law 15385
subst 15355 15347 15320 15384 15386
+ 1 15350
= 15351 15388
= 15349 1
+ 59 10034
+ 69 10059
= 15392 12294
refl 15391
law 15394
subst 15393 59 64 11487 15395
spec 9411 1 9412
spec 72 112 15397
subst 15390 15391 15319 15396 15398
refl 15348
law 15400
subst 15389 15346 15319 15399 15401
subst 15352 15353 15321 15387 15402
* 15316 1
+ 70 9884
= 15404 15405
* 135 1
+ 423 59
= 15407 15408
all 15409
spec 80 5 1561
spec 15410 262 15411
spec 15406 1610 15412
subst 15318 15348 15321 15403 15413
subst 15318 15321 15309 15345 15414
* 15314 113
* 15316 1653
= 15417 15404
refl 15416
law 15419
subst 15418 113 1610 1944 15420
* 1 1653
= 15311 15422
spec 9505 5 9506
refl 15310
law 15425
subst 15423 590 15314 15424 15426
subst 15313 15416 15315 15421 15427
subst 15313 15315 15309 15415 15428
subst 15312 15310 15309 15429 15426
+ 9225 10034
+ 64 15431
+ 10174 15432
+ 9244 10059
+ 10058 15434
+ 15323 15435
= 15436 1
+ 10174 15431
+ 64 15438
+ 15323 15434
+ 10058 15440
= 15441 10077
= 15440 1
+ 10174 10034
+ 9225 15444
+ 15323 10059
+ 9244 15446
= 15447 9271
+ 15323 1
+ 1 15323
= 15449 15450
spec 15 10174 1561
spec 15451 10034 15452
refl 15445
law 15454
subst 15448 15444 15307 15453 15455
+ 15323 9271
+ 9244 15449
= 15457 15458
* 262 634
+ 15460 8
+ 15460 1
+ 5 15462
= 15461 15463
all 15464
spec 34 10174 1561
spec 15465 9225 15466
spec 15459 10034 15467
subst 15443 15445 15308 15456 15468
refl 15439
law 15470
subst 15442 15438 15308 15469 15471
+ 15323 10077
+ 10058 15449
= 15473 15474
spec 15465 64 15466
spec 15475 15431 15476
subst 15437 15439 15309 15472 15477
* 590 1
+ 10034 15479
+ 10174 15480
+ 15323 15297
= 15482 15449
= 15297 1
+ 64 9225
+ 10034 15485
+ 10058 9244
+ 10059 15487
= 15488 1
+ 10034 9225
+ 64 15490
+ 10059 9244
+ 10058 15492
= 15493 10077
spec 12295 9225 12296
refl 15491
law 15496
subst 15494 15490 15431 15495 15497
+ 10059 10077
= 15499 15341
spec 12457 64 12458
spec 15500 9225 15501
subst 15489 15491 15432 15498 15502
= 15297 11427
= 15296 1
* 15314 1
* 15316 5
= 15507 1
+ 59 9559
+ 69 9878
= 15510 1
+ 64 9559
+ 10058 9878
= 15513 10077
refl 15512
law 15515
subst 15514 9559 9225 9887 15516
= 15510 9891
refl 15509
law 15519
subst 15518 59 64 11487 15520
subst 15511 15512 15485 15517 15521
spec 15406 1 15412
subst 15508 15509 15485 15522 15523
= 15296 64
refl 15479
law 15526
subst 15525 590 15314 15424 15527
subst 15505 15506 15485 15524 15528
refl 15480
law 15530
subst 15504 15479 15485 15529 15531
subst 15484 15486 15432 15503 15532
refl 15481
law 15534
subst 15483 15480 15432 15533 15535
+ 1 15297
= 15298 15537
+ 15272 15480
refl 15539
law 15540
subst 15538 15272 10174 15363 15541
subst 15306 15481 15433 15536 15542
subst 15306 15433 15309 15478 15543
subst 15306 15309 15310 15430 15544
subst 15300 113 17 15305 15545
subst 15290 590 127 15295 15546
mp 15286 15287 15547
intro 15548
mp 15283 1561 15549
intro 15550
gen 15551
mp 116 1561 15552
intro 15553
dne 15554
mp 15277 1561 15555
intro 15556
gen 15557
mp 131 1561 15558
intro 15559
dne 15560
intro 15561
intro 15562
gen 15563
gen 15564
gen 15565
gen 15566
mp 158 15271 15567
intro 15568
+ 262 112
+ 15570 1
= 15571 133
imp 15572 89
all 15573
imp 15574 89
+ 627 127
+ 15576 1
= 15577 15570
imp 15578 89
all 15579
imp 15580 89
+ 15570 8
= 15582 133
spec 15579 8 1561
+ 15576 18
= 15585 1610
+ 9184 1
= 15585 15587
= 15585 1
+ 5 2475
+ 1 15590
+ 590 113
+ 9184 1653
= 1 15593
= 15593 1
+ 15314 1610
+ 15316 1766
= 15597 1
+ 1 2475
+ 5 15599
spec 32 2475 9669
+ 262 1610
+ 5 15602
+ 627 1766
+ 17 15604
= 15605 25
= 15604 1
+ 1 15570
+ 5 15576
= 15609 8
spec 9505 112 9506
refl 15608
law 15612
subst 15610 15570 2475 15611 15613
+ 627 8
+ 5 6804
= 15615 15616
+ 634 8
+ 5 6819
= 15618 15619
all 15620
spec 34 262 1561
spec 15621 1 15622
spec 15617 112 15623
subst 15607 15608 15599 15614 15624
refl 15603
law 15626
subst 15606 15602 15599 15625 15627
+ 15316 1
+ 17 6804
= 15629 15630
spec 9301 262 9302
spec 15631 1610 15632
subst 15598 15603 15600 15628 15633
subst 15598 15600 15591 15601 15634
+ 15314 113
+ 15316 1653
= 15637 15629
refl 15636
law 15639
subst 15638 113 1610 1944 15640
+ 1 1653
= 15593 15642
refl 15592
law 15644
subst 15643 590 15314 15424 15645
subst 15595 15636 15596 15641 15646
subst 15595 15596 15591 15635 15647
subst 15594 15592 15591 15648 15645
+ 2475 13
+ 127 627
+ 15651 6059
= 15652 1
+ 1 15314
+ 112 15654
+ 5 15316
+ 127 15656
= 15657 1
+ 112 15314
+ 1 15659
+ 127 15316
+ 5 15661
= 15662 8
+ 127 25
= 15664 15223
spec 9810 5 9811
spec 15665 262 15666
refl 15660
law 15668
subst 15663 15659 15590 15667 15669
spec 9820 15314 9821
subst 15658 15660 15591 15670 15671
+ 262 13
+ 112 15673
+ 627 6059
+ 127 15675
= 15676 128
= 15675 1
+ 1 590
+ 5 9184
= 15680 8
refl 15679
law 15682
subst 15681 590 15314 15424 15683
spec 15617 5 15623
subst 15678 15679 15654 15684 15685
refl 15674
law 15687
subst 15677 15673 15654 15686 15688
+ 15651 1
+ 127 6804
= 15690 15691
+ 590 1
= 15693 9807
all 15694
spec 23 112 1561
spec 15695 262 15696
spec 15692 13 15697
subst 15653 15674 15655 15689 15698
subst 15653 15655 15591 15672 15699
+ 2475 8
+ 15651 18
= 15702 15690
refl 15701
law 15704
subst 15703 8 13 9611 15705
+ 1 18
= 15585 15707
refl 15582
law 15709
subst 15708 15570 2475 15611 15710
subst 15589 15701 15650 15706 15711
subst 15589 15650 15591 15700 15712
subst 15589 15591 15592 15649 15713
subst 15588 113 17 15305 15714
subst 15586 590 127 15295 15715
mp 15583 15584 15716
intro 15717
mp 15581 1561 15718
intro 15719
gen 15720
mp 116 1561 15721
intro 15722
dne 15723
mp 15575 1561 15724
intro 15725
gen 15726
mp 131 1561 15727
intro 15728
dne 15729
intro 15730
intro 15731
gen 15732
gen 15733
gen 15734
gen 15735
mp 145 15569 15736
intro 15737
= 9818 17
spec 13838 8 1561
+ 262 18
= 15741 1
= 15741 13
= 1 6740
subst 15744 1653 112 1561 6880
subst 2935 112 1653 15745 3173
+ 1 1766
+ 6740 5
= 1 15748
= 15748 1
+ 7066 5
= 15751 1
+ 5 1941
spec 32 127 9669
+ 17 590
= 15755 25
spec 9576 1 9577
refl 9819
law 15758
subst 15756 128 1941 15757 15759
+ 7066 1
+ 17 6792
= 15761 15762
spec 9301 127 9302
spec 15763 1 15764
subst 15752 9819 15753 15760 15765
subst 15752 15753 15747 15754 15766
= 15748 13
spec 9576 5 9577
refl 10126
law 15770
subst 15768 1653 1766 15769 15771
subst 15750 15245 15747 15767 15772
subst 15749 10126 15747 15773 15771
+ 127 13
+ 262 6059
= 15776 1
+ 5 6740
= 15778 8
refl 15642
law 15780
subst 15779 1653 1766 15769 15781
all 15617
spec 34 127 1561
spec 15783 1 15784
spec 9809 5 15785
subst 15777 15642 15747 15782 15786
= 15741 6792
refl 9818
law 15789
subst 15788 8 13 9611 15790
subst 15742 15775 15747 15787 15791
subst 15742 15747 10126 15774 15792
subst 15743 1653 112 15746 15793
subst 15742 113 17 15305 15794
mp 15739 15740 15795
intro 15796
mp 13840 1561 15797
intro 15798
gen 15799
mp 116 1561 15800
intro 15801
dne 15802
mp 8864 1561 15803
intro 15804
gen 15805
mp 116 1561 15806
intro 15807
dne 15808
intro 15809
intro 15810
gen 15811
gen 15812
gen 15813
mp 126 15738 15814
intro 15815
= 12010 1
spec 106 0 1561
= 1615 1
subst 15819 5 1 1561 12014
mp 15817 15818 15820
intro 15821
intro 15822
gen 15823
gen 15824
mp 111 15816 15825
intro 15826
= 12035 193
spec 100 51 1561
= 1 6
subst 15830 193 216 12054 15035
subst 12039 216 193 15831 12037
mp 15828 15829 15832
intro 15833
gen 15834
mp 103 15827 15835
intro 15836
spec 95 1 1561
spec 3 1 1561
mp 3 15838 15839
intro 15840
gen 15841
mp 98 15837 15842
intro 15843
= 12040 1
spec 90 0 1561
mp 15845 15846 12044
intro 15847
gen 15848
mp 93 15844 15849
intro 15850
* 69 193
* 5 193
* 17 15853
= 15852 15854
imp 84 15855
all 15856
* 59 0
* 1 0
* 5 15859
= 15858 15860
ind 84
* 69 0
= 15863 1
* 5 0
* 17 0
= 15866 70
= 1 15865
mul0 1
law 15869
refl 15859
law 15871
subst 15868 15859 0 15870 15872
refl 15865
law 15874
subst 15867 0 15859 15873 15875
= 1 15866
mul0 5
law 15878
subst 15877 15865 0 15879 15875
subst 13548 15865 15860 15876 15880
mul0 59
law 15882
subst 15864 0 15860 15881 15883
mp 15861 15862 15884
* 479 6
= 15886 1
+ 82 69
* 479 5
+ 15889 479
= 15890 1
+ 83 69
+ 12708 479
= 15893 1
+ 59 5
* 17 15895
+ 69 17
* 112 15897
= 15898 423
* 17 6
= 1 15900
mulS 5 1
law 15902
refl 15853
law 15904
subst 15901 15853 15895 15903 15905
refl 15896
law 15907
subst 15899 15895 15853 15906 15908
= 1 15898
+ 69 1
* 112 15911
+ 12708 423
= 15912 15913
spec 10262 59 10263
spec 15914 5 15915
subst 15910 15896 15892 15916 15908
subst 15894 15896 15854 15909 15917
= 15890 11792
refl 15888
law 15920
subst 15919 82 83 1561 15921
subst 15891 15892 15854 15918 15922
mulS 69 1
law 15924
subst 15887 15888 15854 15923 15925
intro 15926
gen 15927
mp 15857 15885 15928
gen 15929
gen 15930
mp 87 15851 15931
intro 15932
* 2928 5
= 15934 1
* 1 18
* 5 2928
= 15937 1
+ 11395 64
+ 10034 10058
= 15940 1
+ 70 64
+ 148 10058
+ 148 1
= 15943 15944
spec 66 1 1561
spec 65 5 15946
refl 15942
law 15948
subst 15945 64 59 15947 15949
+ 1 10058
= 15940 15951
spec 65 17 15946
refl 15939
law 15954
subst 15952 11395 70 15953 15955
subst 15941 15942 77 15950 15956
* 5 113
+ 10034 59
= 15958 15959
spec 73 17 9448
spec 15960 5 15961
subst 15938 15939 77 15957 15962
* 2928 1
* 1 2928
= 15964 15965
spec 66 18 1561
spec 15966 1 15967
subst 15935 15936 77 15963 15968
gen 15969
gen 15970
gen 15971
mp 81 15933 15972
intro 15973
* 17 15059
* 17 193
+ 69 15976
= 15975 15977
imp 72 15978
all 15979
* 5 12040
+ 59 15865
= 15981 15982
ind 72
* 17 12010
= 15985 1
= 69 1
+ 59 0
+ 69 0
= 15989 15911
refl 15988
law 15991
subst 15990 0 15865 15880 15992
= 1 15989
add0 59
law 15995
subst 15994 15988 59 15996 15992
subst 15987 15988 15982 15993 15997
= 15985 70
refl 15981
law 16000
subst 15999 12040 1 12044 16001
subst 15986 59 15982 15998 16002
mp 15983 15984 16003
* 112 15073
= 16005 1
* 17 9
* 112 287
= 16008 1
+ 68 17
* 112 18
+ 16011 112
= 16012 1
+ 71 17
+ 479 148
+ 16015 112
= 16016 1
+ 70 17
+ 69 16018
+ 148 112
+ 479 16020
+ 479 1
= 16021 16022
* 112 6
= 1 16024
mulS 17 1
law 16026
refl 15976
law 16028
subst 16025 15976 16018 16027 16029
refl 16019
law 16031
subst 16023 16018 15976 16030 16032
+ 16015 1
+ 479 15944
= 16034 16035
+ 10029 5
+ 16037 1
+ 10029 8
= 16038 16039
all 16040
spec 23 69 1561
spec 16041 70 16042
spec 16036 17 16043
subst 16017 16019 15977 16033 16044
= 16012 1610
refl 16010
law 16047
subst 16046 68 71 1561 16048
subst 16013 16014 15977 16045 16049
mulS 17 8
law 16051
subst 16009 16010 15977 16050 16052
= 16005 423
addS 5 1
law 16055
refl 15975
law 16057
subst 16054 15059 9 16056 16058
subst 16006 16007 15977 16053 16059
intro 16060
gen 16061
mp 15980 16004 16062
gen 16063
gen 16064
mp 75 15974 16065
intro 16066
= 15853 14048
imp 65 16068
all 16069
= 15859 48
ind 65
= 15865 1
* 0 5
= 1 16074
spec 49 1 1561
refl 48
law 16077
subst 16075 48 0 16076 16078
subst 16073 0 48 16079 15870
mp 16071 16072 16080
= 15900 1
= 15897 1
+ 64 5
* 6 17
= 1 16085
spec 62 1 1561
spec 61 5 16087
refl 14048
law 16089
subst 16086 14048 16084 16088 16090
= 15897 42
refl 15895
law 16093
subst 16092 59 64 1561 16094
subst 16083 16084 14048 16091 16095
subst 16082 15895 14048 16096 15903
intro 16097
gen 16098
mp 16070 16081 16099
gen 16100
mp 67 16067 16101
intro 16102
* 6 193
+ 15853 193
= 16104 16105
imp 61 16106
all 16107
+ 15859 0
= 14170 16109
ind 61
= 14174 1
+ 15865 0
= 1 16113
add0 15859
law 16115
refl 16109
law 16117
subst 16114 16109 15859 16116 16118
subst 13548 15859 16109 16119 15873
subst 16112 0 16109 16120 14178
mp 16110 16111 16121
* 168 6
= 16123 1
+ 12259 168
= 16125 1
+ 60 6
+ 69 5
+ 16128 168
= 16129 1
+ 60 5
s 16131
+ 16128 17
s 16133
= 16134 1
+ 15895 1
s 16136
+ 15897 5
s 16138
= 16139 1
+ 15895 193
+ 15897 6
= 16142 15061
refl 16141
law 16144
subst 16143 15895 15853 15906 16145
= 1 16142
addS 15895 1
law 16148
subst 16147 16141 16137 16149 16145
subst 16140 16141 16105 16146 16150
= 16134 193
+ 16128 1
+ 15911 5
= 16153 16154
+ 573 1
+ 16022 5
= 16156 16157
all 16158
spec 29 59 1561
spec 16159 1 16160
spec 16155 5 16161
refl 16132
law 16163
subst 16152 16131 16136 16162 16164
subst 16135 16137 16105 16151 16165
addS 60 5
law 16167
subst 16130 16132 16105 16166 16168
= 16125 15065
subst 16170 58 60 1561 14296
subst 16126 16127 16105 16169 16171
mulS 6 1
law 16173
subst 16124 14294 16105 16172 16174
intro 16175
gen 16176
mp 16108 16122 16177
gen 16178
mp 63 16103 16179
intro 16180
* 51 193
= 16182 193
imp 56 16183
all 16184
* 51 0
= 16186 0
ind 56
mul0 51
law 16189
mp 16187 16188 16190
* 51 6
= 16192 1
+ 55 51
+ 217 51
= 16195 1
+ 55 0
s 16197
+ 217 0
s 16199
= 16200 1
s 55
= 218 193
refl 16202
law 16204
subst 16203 55 1 1561 16205
= 16200 193
add0 55
law 16208
refl 16198
law 16210
subst 16207 16197 55 16209 16211
subst 16201 16202 193 16206 16212
addS 55 0
law 16214
subst 16196 16198 193 16213 16215
mulS 51 1
law 16217
subst 16193 16194 193 16216 16218
intro 16219
gen 16220
mp 16185 16191 16221
mp 57 16181 16222
intro 16223
= 9394 1
+ 15859 1
+ 15865 5
= 16227 1
= 16227 13
refl 16226
law 16230
subst 16229 15859 0 15870 16231
subst 16228 2 1 15839 16232
mulS 1 0
law 16234
subst 16225 16226 1 16233 16235
gen 16236
mp 54 16224 16237
intro 16238
* 0 193
= 16240 0
imp 49 16241
all 16242
* 0 0
= 16244 0
ind 49
mul0 0
law 16247
mp 16245 16246 16248
* 0 6
= 16250 1
+ 48 0
+ 16074 0
= 16253 1
add0 48
law 16255
subst 16254 48 0 1561 16256
mulS 0 1
law 16258
subst 16251 16252 0 16257 16259
intro 16260
gen 16261
mp 16243 16249 16262
mp 50 16239 16263
intro 16264
= 113 25
imp 16266 2714
= 128 8
= 127 5
imp 16268 16269
all 16270
spec 40 17 1561
spec 16271 5 16272
spec 16267 1 16273
= 135 1
= 15120 1
spec 14 5 12036
subst 16276 13 8 16277 1561
subst 16275 42 8 16278 15156
mp 36 16274 16279
intro 16280
gen 16281
gen 16282
gen 16283
mp 47 16265 16284
intro 16285
+ 17 193
= 16287 15059
imp 16288 37
imp 38 16289
all 16290
= 12010 12040
imp 16292 104
ind 38
subst 15819 12040 1 12044 1561
subst 2653 12010 1 16295 15078
intro 16296
mp 16293 16294 16297
= 15116 9
inj 25 8
law 16300
+ 112 6
= 16302 1
subst 16303 15059 9 16056 1561
= 1 16302
addS 17 1
law 16306
refl 16287
law 16308
subst 16305 16287 15116 16307 16309
subst 15118 16287 9 16304 16310
mp 16299 16301 16311
mp 36 1561 16312
intro 16313
intro 16314
gen 16315
mp 16291 16298 16316
gen 16317
gen 16318
mp 41 16286 16319
intro 16320
+ 112 18
= 16322 1
+ 2928 5
= 16324 1
+ 6059 1
+ 17 112
+ 16327 1
= 16328 10104
spec 9301 17 9302
spec 16329 1 16330
= 16324 13
spec 1611 5 1612
refl 19
law 16334
subst 16332 18 6059 16333 16335
subst 16325 16326 31 16331 16336
= 1 16324
+ 2928 1
= 16339 10103
spec 10128 5 10129
spec 16340 1 16341
subst 16338 19 20 16342 16335
subst 16323 19 31 16337 16343
gen 16344
gen 16345
gen 16346
mp 35 16321 16347
intro 16348
+ 17 13
+ 135 17
= 1 16351
spec 10128 1 10129
spec 9300 5 16353
refl 26
law 16355
subst 16352 26 16350 16354 16356
= 16322 113
refl 20
law 16359
subst 16358 8 13 9611 16360
subst 16323 16350 26 16357 16361
subst 16325 20 26 16362 16342
gen 16363
gen 16364
gen 16365
mp 30 16349 16366
intro 16367
+ 18 193
+ 17 15059
= 16369 16370
imp 21 16371
all 16372
+ 8 0
+ 5 12040
= 16374 16375
ind 21
+ 18 0
= 16378 1
= 18 25
= 1 12010
refl 12040
law 16382
subst 16381 12040 1 12044 16383
subst 16380 1 12040 16384 3245
add0 8
law 16386
subst 16379 8 16375 16385 16387
mp 16376 16377 16388
+ 2928 6
= 16390 1
s 19
s 16324
= 16393 1
s 20
s 16322
= 16396 1
+ 17 9
+ 112 287
= 16399 113
= 1 15073
subst 16401 15059 9 16056 15089
refl 16398
law 16403
subst 16400 9 15059 16402 16404
= 1 16399
addS 17 8
law 16407
subst 16406 16398 16395 16408 16404
subst 16397 16398 16370 16405 16409
= 16393 193
refl 16392
law 16412
subst 16411 19 20 1561 16413
subst 16394 16395 16370 16410 16414
addS 18 1
law 16416
subst 16391 16392 16370 16415 16417
intro 16418
gen 16419
mp 16373 16389 16420
gen 16421
gen 16422
mp 24 16368 16423
intro 16424
= 15059 11982
imp 14 16426
all 16427
= 12040 2
ind 14
+ 0 5
= 1 16431
refl 2
law 16433
subst 16432 2 1 15839 16434
subst 15817 1 2 16435 12044
mp 16429 16430 16436
= 287 1
s 13
= 1 11985
spec 11 1 1561
spec 10 5 16441
subst 16440 11982 16439 16442 12056
= 287 193
refl 9
law 16445
subst 16444 8 13 1561 16446
subst 16438 16439 11982 16443 16447
subst 15074 9 11982 16448 16056
intro 16449
gen 16450
mp 16428 16437 16451
gen 16452
mp 16 16425 16453
intro 16454
+ 6 193
s 15059
= 16456 16457
imp 10 16458
all 16459
+ 193 0
= 16461 12041
ind 10
+ 6 0
= 16464 1
subst 15010 1 12040 16384 15035
add0 193
law 16467
subst 16465 193 12041 16466 16468
mp 16462 16463 16469
+ 168 6
= 16471 1
s 7
s 11988
= 16474 1
s 9
s 287
= 16477 193
refl 16476
law 16479
subst 16478 9 15059 16402 16480
= 16474 193
refl 16473
law 16483
subst 16482 7 9 1561 16484
subst 16475 16476 16457 16481 16485
addS 6 1
law 16487
subst 16472 16473 16457 16486 16488
intro 16489
gen 16490
mp 16460 16470 16491
gen 16492
mp 12 16455 16493
intro 16494
+ 0 193
= 16496 193
imp 3 16497
all 16498
+ 0 0
= 16500 0
ind 3
add0 0
law 16503
mp 16501 16502 16504
+ 0 6
= 16506 1
s 2
s 16431
= 16509 193
refl 16508
law 16511
subst 16510 2 1 1561 16512
addS 0 1
law 16514
subst 16507 16508 193 16513 16515
intro 16516
gen 16517
mp 16499 16505 16518
mp 4 16495 16519"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 6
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
    (link Peanis.Theory.pa target part10.rest 6 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (n0 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) + n2))))))))) → (∃ n3 : Nat, ((n1 + n3) = n2))))))) :=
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
