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
s 1
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 1 3
* 1 5
s 12
= 11 13
imp 14 7
all 15
imp 16 7
v n2
* 3 13
+ 19 0
= 18 20
imp 21 7
all 22
imp 23 7
imp 24 7
imp 17 25
imp 26 7
* 2 5
s 28
= 4 29
imp 30 7
all 31
imp 32 7
* 3 29
+ 34 1
= 18 35
imp 36 7
all 37
imp 38 7
imp 39 7
imp 33 40
imp 41 7
v n3
s 43
s 44
+ 45 3
v n9
= 46 47
imp 48 7
all 49
imp 50 7
s 18
+ 52 3
v n4
* 44 54
s 55
= 53 56
imp 57 7
all 58
imp 59 7
v n5
* 3 56
+ 62 18
= 61 63
imp 64 7
all 65
imp 66 7
imp 67 7
imp 60 68
imp 69 7
s 5
+ 71 3
* 45 54
s 73
= 72 74
imp 75 7
all 76
imp 77 7
* 3 74
+ 79 5
= 61 80
imp 81 7
all 82
imp 83 7
imp 84 7
imp 78 85
imp 86 7
+ 18 5
s 88
+ 89 3
s 45
* 91 54
s 92
= 90 93
imp 94 7
all 95
imp 96 7
* 3 93
+ 98 88
= 61 99
imp 100 7
all 101
imp 102 7
imp 103 7
imp 97 104
imp 105 7
imp 87 106
imp 70 107
imp 51 108
all 109
all 110
all 111
s 54
+ 113 3
v n6
s 115
* 116 5
s 117
= 114 118
imp 119 7
all 120
imp 121 7
* 3 118
+ 123 54
= 18 124
imp 125 7
all 126
imp 127 7
imp 128 7
imp 122 129
imp 130 7
imp 131 7
imp 112 132
imp 133 7
imp 134 7
imp 42 135
imp 136 7
imp 137 7
imp 27 138
imp 139 7
imp 140 7
all 141
imp 142 7
imp 143 7
all 144
imp 145 7
v n8
= 46 147
imp 148 7
all 149
imp 150 7
imp 151 108
all 152
all 153
all 154
+ 44 3
s 61
* 157 5
s 158
= 156 159
imp 160 7
all 161
imp 162 7
* 3 159
+ 164 43
= 18 165
imp 166 7
all 167
imp 168 7
imp 169 7
imp 163 170
imp 171 7
imp 172 7
imp 155 173
imp 174 7
imp 175 7
imp 42 176
imp 177 7
imp 178 7
imp 27 179
imp 180 7
imp 181 7
all 182
imp 183 7
imp 184 7
all 185
imp 186 7
= 53 5
imp 188 7
all 189
imp 190 7
imp 187 191
imp 146 192
all 193
all 194
imp 195 191
imp 191 195
imp 197 7
imp 196 198
imp 199 7
all 200
imp 10 201
all 202"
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
+ 51 1
* 51 5
s 224
= 223 225
imp 226 89
all 227
imp 228 89
* 1 225
+ 230 0
= 17 231
imp 232 89
all 233
imp 234 89
imp 235 89
imp 229 236
imp 237 89
s 51
+ 239 1
* 239 5
s 241
= 240 242
imp 243 89
all 244
imp 245 89
* 1 242
+ 247 51
= 17 248
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
s 112
s 256
+ 257 1
= 258 0
imp 259 89
all 260
imp 261 89
* 256 127
s 263
= 169 264
imp 265 89
all 266
imp 267 89
v n5
* 1 264
+ 270 17
= 269 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 268 276
imp 277 89
* 257 127
s 279
= 7 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 5
= 269 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
s 18
+ 294 1
s 257
* 296 127
s 297
= 295 298
imp 299 89
all 300
imp 301 89
* 1 298
+ 303 18
= 269 304
imp 305 89
all 306
imp 307 89
imp 308 89
imp 302 309
imp 310 89
imp 293 311
imp 278 312
imp 262 313
all 314
all 315
all 316
imp 238 89
imp 317 318
imp 319 89
imp 320 89
imp 255 321
imp 322 89
imp 323 89
imp 238 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 329 89
all 330
imp 331 89
= 223 6
imp 333 89
all 334
imp 335 89
all 336
= 258 51
imp 338 89
all 339
imp 340 89
imp 341 313
all 342
all 343
all 344
imp 255 89
imp 345 346
imp 347 89
imp 348 89
imp 255 349
imp 350 89
imp 351 89
imp 238 352
imp 353 89
imp 354 89
all 355
imp 356 89
imp 357 89
all 358
imp 359 89
= 7 256
imp 361 89
all 362
imp 363 89
* 256 1
+ 365 5
= 366 17
imp 367 89
all 368
imp 369 89
imp 370 89
imp 364 371
imp 372 89
imp 373 89
all 374
imp 375 89
all 376
all 377
* 168 112
s 379
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 127
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
* 1 380
+ 394 5
= 127 395
imp 396 89
all 397
imp 398 89
imp 399 89
imp 384 400
imp 401 89
imp 393 402
all 403
all 404
all 405
all 406
imp 402 89
all 408
imp 409 89
all 410
all 411
all 412
= 223 17
imp 414 89
all 415
imp 416 89
= 223 5
imp 418 89
all 419
imp 420 89
= 223 69
imp 422 89
all 423
imp 424 89
imp 421 425
imp 417 426
all 427
all 428
* 112 1
= 430 17
imp 431 89
all 432
imp 433 89
= 430 69
imp 435 89
all 436
imp 437 89
imp 434 438
all 439
all 440
all 441
imp 173 108
all 443
all 444
= 25 69
imp 446 89
all 447
imp 448 89
imp 421 449
all 450
all 451
= 8 112
imp 453 89
all 454
imp 455 89
= 59 17
imp 457 89
all 458
imp 459 89
imp 456 460
imp 421 461
all 462
imp 121 89
imp 463 464
imp 465 89
imp 466 89
imp 421 467
imp 468 89
imp 469 89
all 470
imp 471 89
all 472
all 473
imp 421 197
all 475
* 5 5
* 5 477
s 478
= 58 479
imp 480 89
all 481
imp 482 89
imp 421 483
all 484
* 112 17
* 486 59
* 148 70
= 487 488
all 489
all 490
all 491
all 492
= 223 127
imp 494 89
all 495
imp 496 89
= 8 127
imp 498 89
all 499
imp 500 89
= 59 269
imp 502 89
all 503
imp 504 89
imp 501 505
imp 421 506
all 507
= 25 112
imp 509 89
all 510
imp 511 89
* 168 269
s 513
* 514 5
* 256 269
s 516
* 517 1
s 518
= 515 519
imp 520 89
all 521
imp 522 89
imp 523 89
all 524
imp 525 89
imp 219 526
imp 512 527
imp 508 528
imp 497 529
all 530
all 531
all 532
all 533
s 70
* 5 535
+ 536 1
* 17 537
s 538
s 69
* 540 535
= 539 541
all 542
all 543
all 544
= 59 112
imp 546 89
all 547
imp 548 89
imp 204 549
imp 421 550
all 551
= 7 112
imp 553 89
all 554
imp 555 89
* 6 127
s 557
* 558 1
* 264 17
s 560
= 559 561
imp 562 89
all 563
imp 564 89
imp 556 565
all 566
imp 567 89
all 568
imp 569 89
imp 552 570
imp 417 571
all 572
all 573
s 365
+ 486 5
* 575 576
+ 17 577
* 1 576
+ 579 17
* 580 256
+ 581 5
= 578 582
all 583
all 584
all 585
all 586
* 264 1
= 588 5
imp 589 89
all 590
imp 591 89
+ 269 5
= 593 271
imp 594 89
all 595
imp 596 89
imp 597 89
imp 268 598
imp 599 89
imp 592 600
imp 278 601
all 602
all 603
all 604
all 605
all 606
= 223 112
imp 608 89
all 609
imp 610 89
= 59 127
imp 612 89
all 613
imp 614 89
imp 456 615
imp 421 616
all 617
= 5 271
imp 619 89
all 620
imp 621 89
imp 622 89
imp 268 623
imp 624 89
= 169 269
imp 626 89
all 627
imp 628 89
v n6
* 168 630
s 631
= 7 632
imp 633 89
all 634
imp 635 89
v n7
* 1 632
+ 638 5
= 637 639
imp 640 89
all 641
imp 642 89
imp 643 89
imp 636 644
imp 645 89
= 112 639
imp 647 89
all 648
imp 649 89
imp 650 89
imp 636 651
imp 652 89
imp 646 653
imp 629 654
all 655
all 656
imp 657 89
imp 625 658
imp 659 89
imp 660 89
all 661
imp 662 89
imp 456 663
imp 618 664
imp 611 665
all 666
all 667
all 668
all 669
imp 402 501
all 671
all 672
all 673
all 674
s 127
+ 676 1
s 269
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 112
= 684 269
* 676 1
+ 686 17
= 687 269
imp 688 204
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 169 256
imp 698 89
all 699
imp 700 89
+ 365 17
= 702 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 366 127
imp 710 89
all 711
imp 712 89
imp 713 89
imp 364 714
imp 715 89
imp 716 104
imp 709 717
all 718
all 719
all 720
all 721
imp 402 393
all 723
all 724
all 725
all 726
= 7 264
imp 728 89
all 729
imp 730 89
+ 270 5
= 269 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 104
imp 278 740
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
imp 646 765
imp 629 766
all 767
all 768
imp 769 89
all 770
imp 771 89
imp 750 772
imp 463 773
imp 421 774
all 775
all 776
all 777
all 778
+ 256 1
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
= 169 630
imp 795 89
all 796
imp 797 89
* 168 637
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
imp 814 402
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
imp 847 646
imp 629 848
all 849
all 850
= 169 112
imp 852 89
all 853
imp 854 89
= 269 758
imp 856 89
all 857
imp 858 89
imp 859 89
imp 756 860
imp 861 89
imp 862 646
imp 855 863
imp 851 864
all 865
all 866
all 867
all 868
all 869
all 870
all 871
s 637
= 258 873
imp 874 89
all 875
imp 876 89
imp 877 313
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
imp 255 901
imp 902 89
imp 903 89
imp 238 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 258 805
imp 913 89
all 914
imp 915 89
imp 916 313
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
imp 255 939
imp 940 89
imp 941 89
imp 238 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 805
s 951
= 258 952
imp 953 89
all 954
imp 955 89
imp 956 313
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
imp 255 984
imp 985 89
imp 986 89
imp 238 987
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
= 258 637
imp 1009 89
all 1010
imp 1011 89
imp 1012 313
all 1013
all 1014
all 1015
imp 794 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 255 1020
imp 1021 89
imp 1022 89
imp 238 1023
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
= 780 225
imp 1036 89
all 1037
imp 1038 89
+ 230 112
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1039 1045
imp 1046 89
imp 1047 89
imp 317 1048
imp 1049 89
imp 1050 89
imp 255 1051
imp 1052 89
imp 1053 89
imp 238 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
imp 1062 191
all 1063
= 780 242
imp 1065 89
all 1066
imp 1067 89
+ 247 112
= 17 1069
imp 1070 89
all 1071
imp 1072 89
imp 1073 89
imp 1068 1074
imp 1075 89
imp 1076 89
imp 345 1077
imp 1078 89
imp 1079 89
imp 255 1080
imp 1081 89
imp 1082 89
imp 238 1083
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
= 258 1095
imp 1096 89
all 1097
imp 1098 89
imp 1099 313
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
imp 255 1123
imp 1124 89
imp 1125 89
imp 238 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 258 838
imp 1135 89
all 1136
imp 1137 89
imp 1138 313
all 1139
all 1140
all 1141
s 630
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
imp 255 1162
imp 1163 89
imp 1164 89
imp 238 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
s 838
= 258 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 313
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
imp 255 1202
imp 1203 89
imp 1204 89
imp 238 1205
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
imp 255 1245
imp 1246 89
imp 1247 89
imp 238 1248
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
= 258 951
imp 1261 89
all 1262
imp 1263 89
imp 1264 313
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
imp 255 1287
imp 1288 89
imp 1289 89
imp 238 1290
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
imp 255 1314
imp 1315 89
imp 1316 89
imp 238 1317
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
imp 255 1353
imp 1354 89
imp 1355 89
imp 238 1356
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
+ 1150 269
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
imp 255 1386
imp 1387 89
imp 1388 89
imp 238 1389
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
imp 255 1413
imp 1414 89
imp 1415 89
imp 238 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1421 89
all 1422
imp 1423 89
s 1174
= 258 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 313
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
imp 255 1453
imp 1454 89
imp 1455 89
imp 238 1456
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
+ 838 637
= 258 1478
imp 1479 89
all 1480
imp 1481 89
imp 1482 313
all 1483
all 1484
all 1485
+ 630 127
s 1487
* 1488 5
s 1489
= 780 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 112
= 17 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1486 1504
imp 1505 89
imp 1506 89
imp 255 1507
imp 1508 89
imp 1509 89
imp 238 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 121
all 1519
all 1520
imp 1031 1521
all 1522
all 1523
imp 950 108
imp 1173 1525
imp 132 1526
all 1527
all 1528
all 1529
all 1530
= 677 112
imp 1532 89
all 1533
imp 1534 89
s 133
+ 1536 1
= 1537 135
imp 1538 89
all 1539
imp 1540 89
imp 108 1541
imp 1535 1542
all 1543
all 1544
all 1545
all 1546
imp 912 421
all 1548
all 1549
imp 1031 421
imp 417 1551
all 1552
all 1553
= 240 112
imp 1555 89
all 1556
imp 1557 89
imp 1325 186
imp 1256 1559
imp 1558 1560
all 1561
all 1562
all 1563
imp 950 186
imp 1173 1565
all 1566
all 1567
imp 186 1568
imp 1568 186
hyp
imp 204 89
spec 221 1 1571
spec 220 5 1573
imp 950 89
all 1575
spec 1034 5 1571
= 169 17
imp 1578 89
all 1579
imp 1580 89
spec 181 5 1571
= 780 17
imp 1583 89
all 1584
imp 1585 89
= 780 5
imp 1587 89
all 1588
imp 1589 89
imp 108 1590
imp 1586 1591
= 677 17
imp 1593 89
all 1594
imp 1595 89
= 677 5
imp 1597 89
all 1598
imp 1599 89
imp 108 1600
imp 1596 1601
all 1602
spec 125 6 1571
spec 1603 1 1604
spec 1592 5 1605
v n10
= 258 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 313
all 1612
all 1613
all 1614
* 873 5
s 1616
= 1370 1617
imp 1618 89
all 1619
imp 1620 89
* 1 1617
+ 1622 269
= 17 1623
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
imp 1621 1628
imp 1629 89
imp 1630 89
imp 1615 1631
imp 1632 89
imp 1633 89
imp 255 1634
imp 1635 89
imp 1636 89
imp 238 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
= 780 1145
imp 1646 89
all 1647
imp 1648 89
+ 1150 112
= 17 1650
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
imp 1649 1655
imp 1656 89
imp 1657 89
imp 1142 1658
imp 1659 89
imp 1660 89
imp 255 1661
imp 1662 89
imp 1663 89
imp 238 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 1590
imp 1645 1673
v n11
= 258 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 313
all 1680
all 1681
all 1682
* 951 5
s 1684
= 677 1685
imp 1686 89
all 1687
imp 1688 89
* 1 1685
+ 1690 127
= 17 1691
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
imp 1689 1696
imp 1697 89
imp 1698 89
imp 1683 1699
imp 1700 89
imp 1701 89
imp 255 1702
imp 1703 89
imp 1704 89
imp 238 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
= 780 1617
imp 1714 89
all 1715
imp 1716 89
+ 1622 112
= 17 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
imp 1717 1723
imp 1724 89
imp 1725 89
imp 1615 1726
imp 1727 89
imp 1728 89
imp 255 1729
imp 1730 89
imp 1731 89
imp 238 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 186
imp 1713 1741
all 1742
spec 1743 5 1571
spec 1674 1 1744
mp 1173 1745 1571
mp 950 1746 1571
mp 186 1606 1747
= 113 127
imp 1749 89
all 1750
imp 1751 89
= 128 269
imp 1753 89
all 1754
imp 1755 89
imp 1740 108
imp 1173 1757
imp 1756 1758
+ 269 1
= 1760 630
imp 1761 89
all 1762
imp 1763 89
= 677 1617
imp 1765 89
all 1766
imp 1767 89
+ 1622 127
= 17 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1768 1774
imp 1775 89
imp 1776 89
imp 1615 1777
imp 1778 89
imp 1779 89
imp 255 1780
imp 1781 89
imp 1782 89
imp 238 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
= 780 1685
imp 1792 89
all 1793
imp 1794 89
+ 1690 112
= 17 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1795 1801
imp 1802 89
imp 1803 89
imp 1683 1804
imp 1805 89
imp 1806 89
imp 255 1807
imp 1808 89
imp 1809 89
imp 238 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 108
imp 1791 1819
imp 1764 1820
all 1821
+ 630 1
= 1823 112
imp 1824 89
all 1825
imp 1826 89
imp 1713 1525
imp 1827 1828
all 1829
all 1830
spec 1530 17 1571
spec 1831 112 1832
spec 1822 1 1833
spec 1759 5 1834
mp 1752 1835 1571
mp 950 1836 1571
mp 1173 1837 1571
mp 204 1748 1838
mp 1581 1582 1839
mp 89 1571 1840
intro 1841
gen 1842
mp 1576 1577 1843
intro 1844
dne 1845
mp 89 1571 1846
intro 1847
gen 1848
mp 1576 1577 1849
intro 1850
dne 1851
intro 1852
mp 1572 1574 1853
intro 1854
mp 1570 1571 1855
s 1607
= 258 1857
imp 1858 89
all 1859
imp 1860 89
imp 1861 313
all 1862
all 1863
all 1864
* 1095 5
s 1866
= 780 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 112
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
imp 1880 89
imp 1865 1881
imp 1882 89
imp 1883 89
imp 255 1884
imp 1885 89
imp 1886 89
imp 238 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
spec 1034 256 1571
= 1370 17
imp 1899 89
all 1900
imp 1901 89
= 1370 5
imp 1903 89
all 1904
imp 1905 89
imp 108 1906
imp 1902 1907
all 1908
spec 125 168 1571
spec 1909 1 1910
spec 1602 5 1911
= 240 269
imp 1913 89
all 1914
imp 1915 89
= 240 630
imp 1917 89
all 1918
imp 1919 89
+ 1143 1
= 1921 1685
imp 1922 89
all 1923
imp 1924 89
+ 1690 630
= 17 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1925 1931
imp 1932 89
imp 1933 89
imp 1683 1934
imp 1935 89
imp 1936 89
imp 255 1937
imp 1938 89
imp 1939 89
imp 238 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
s 1675
= 258 1949
imp 1950 89
all 1951
imp 1952 89
imp 1953 313
all 1954
all 1955
all 1956
* 952 5
s 1958
= 780 1959
imp 1960 89
all 1961
imp 1962 89
* 1 1959
+ 1964 112
= 17 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1963 1970
imp 1971 89
imp 1972 89
imp 1957 1973
imp 1974 89
imp 1975 89
imp 255 1976
imp 1977 89
imp 1978 89
imp 238 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1987 1600
imp 1948 1988
imp 1920 1989
= 240 637
imp 1991 89
all 1992
imp 1993 89
v n12
= 258 1995
imp 1996 89
all 1997
imp 1998 89
imp 1999 313
all 2000
all 2001
all 2002
* 1174 5
s 2004
= 677 2005
imp 2006 89
all 2007
imp 2008 89
* 1 2005
+ 2010 127
= 17 2011
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 2009 2016
imp 2017 89
imp 2018 89
imp 2003 2019
imp 2020 89
imp 2021 89
imp 255 2022
imp 2023 89
imp 2024 89
imp 238 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
s 1995
= 258 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 313
all 2039
all 2040
all 2041
* 1425 5
s 2043
= 780 2044
imp 2045 89
all 2046
imp 2047 89
* 1 2044
+ 2049 112
= 17 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2048 2055
imp 2056 89
imp 2057 89
imp 2042 2058
imp 2059 89
imp 2060 89
imp 255 2061
imp 2062 89
imp 2063 89
imp 238 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 186
imp 2033 2073
imp 1994 2074
all 2075
spec 1563 127 1571
spec 2076 17 2077
spec 1990 1 2078
mp 1916 2079 1571
mp 1645 2080 1571
mp 1895 2081 1571
mp 1590 1912 2082
= 1370 127
imp 2084 89
all 2085
imp 2086 89
= 1921 269
imp 2088 89
all 2089
imp 2090 89
= 677 1959
imp 2092 89
all 2093
imp 2094 89
+ 1964 127
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
imp 2103 89
imp 1957 2104
imp 2105 89
imp 2106 89
imp 255 2107
imp 2108 89
imp 2109 89
imp 238 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 1757
imp 2091 2119
+ 873 1
= 2121 630
imp 2122 89
all 2123
imp 2124 89
= 677 2044
imp 2126 89
all 2127
imp 2128 89
+ 2049 127
= 17 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2129 2135
imp 2136 89
imp 2137 89
imp 2042 2138
imp 2139 89
imp 2140 89
imp 255 2141
imp 2142 89
imp 2143 89
imp 238 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 1819
imp 2125 2153
all 2154
+ 951 1
= 2156 112
imp 2157 89
all 2158
imp 2159 89
v n13
s 2161
= 258 2162
imp 2163 89
all 2164
imp 2165 89
imp 2166 313
all 2167
all 2168
all 2169
s 1857
* 2171 5
s 2172
= 677 2173
imp 2174 89
all 2175
imp 2176 89
* 1 2173
+ 2178 127
= 17 2179
imp 2180 89
all 2181
imp 2182 89
imp 2183 89
imp 2177 2184
imp 2185 89
imp 2186 89
imp 2170 2187
imp 2188 89
imp 2189 89
imp 255 2190
imp 2191 89
imp 2192 89
imp 238 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 1525
imp 2160 2202
all 2203
all 2204
spec 1530 676 1571
spec 2205 112 2206
spec 2155 1 2207
spec 2120 5 2208
mp 2087 2209 1571
mp 1895 2210 1571
mp 1173 2211 1571
mp 204 2083 2212
mp 1586 1571 2213
intro 2214
gen 2215
mp 1897 1898 2216
intro 2217
dne 2218
intro 2219
intro 2220
gen 2221
gen 2222
intro 2223
mp 1569 1856 2224
intro 2225
gen 2226
intro 2227
gen 2228
intro 2229
= 112 193
imp 2231 89
all 2232
spec 475 17 1571
= 223 239
imp 2235 89
all 2236
imp 2237 89
= 240 5
imp 2239 89
all 2240
imp 2241 89
imp 2242 421
imp 2238 2243
imp 108 421
imp 417 2245
all 2246
spec 125 51 1571
spec 2247 239 2248
spec 2244 17 2249
spec 102 51 1571
mp 2238 2250 2251
mp 1558 2252 1571
mp 611 2234 2253
spec 1034 1 1571
+ 0 127
s 2256
+ 2257 1
= 2258 112
imp 2259 89
all 2260
imp 2261 89
= 677 2257
imp 2263 89
all 2264
imp 2265 89
+ 0 269
s 2267
= 1370 2268
imp 2269 89
all 2270
imp 2271 89
+ 2268 1
= 2273 5
imp 2274 89
all 2275
imp 2276 89
imp 2277 1906
imp 2272 2278
= 1921 17
imp 2280 89
all 2281
imp 2282 89
= 1921 5
imp 2284 89
all 2285
imp 2286 89
imp 108 2287
imp 2283 2288
all 2289
+ 0 112
s 2291
spec 125 256 1571
spec 2290 2292 2293
spec 2279 17 2294
= 256 2292
= 676 1
imp 2297 1906
spec 110 256 1571
spec 2298 2292 2299
+ 51 112
= 1 2257
= 2257 1
+ 112 51
+ 1 127
= 128 2305
spec 15 112 1571
spec 2306 51 2307
+ 127 51
= 1 2309
= 2309 1
+ 112 0
s 2312
+ 127 0
s 2314
= 2315 193
add0 112
law 2317
refl 2313
law 2319
subst 2316 2312 112 2318 2320
addS 112 0
law 2322
subst 2311 2313 256 2321 2323
refl 2304
law 2325
subst 2310 2304 256 2324 2326
= 2257 193
spec 3 112 1571
refl 2292
law 2330
subst 2328 2291 112 2329 2331
subst 2303 256 2304 2327 2332
subst 2303 2304 2301 2308 2333
subst 2302 2292 2301 2334 2331
subst 2297 2304 2301 2308 2327
subst 2297 2301 2292 2335 2336
mp 2296 2300 2337
mp 2266 2295 2338
+ 5 127
+ 2340 1
= 2341 112
imp 2342 89
all 2343
imp 2344 89
= 2258 2340
imp 2346 89
all 2347
imp 2348 89
+ 17 269
= 2273 2350
imp 2351 89
all 2352
imp 2353 89
+ 2350 1
= 2355 5
imp 2356 89
all 2357
imp 2358 89
imp 2359 2277
imp 2354 2360
+ 0 630
s 2362
+ 2363 1
= 2364 17
imp 2365 89
all 2366
imp 2367 89
= 2364 5
imp 2369 89
all 2370
imp 2371 89
imp 108 2372
imp 2368 2373
all 2374
+ 1 112
spec 125 2292 1571
spec 2375 2376 2377
spec 2361 17 2378
= 128 127
imp 2380 89
all 2381
imp 2382 89
= 1760 5
imp 2384 89
all 2385
imp 2386 89
= 2273 18
imp 2388 89
all 2389
imp 2390 89
imp 2387 2391
imp 417 2392
+ 0 17
s 2394
+ 2395 1
= 2396 135
imp 2397 89
all 2398
imp 2399 89
imp 108 2400
imp 611 2401
all 2402
all 2403
spec 1546 0 1571
spec 2404 1 2405
spec 2403 112 2406
spec 2393 112 2407
imp 950 421
imp 611 2409
spec 1553 5 1571
spec 2410 1 2411
= 240 168
imp 2413 89
all 2414
imp 2415 89
= 240 6
imp 2417 89
all 2418
imp 2419 89
imp 2420 421
spec 444 51 1571
spec 2421 5 2422
subst 2242 127 6 1571 1571
mp 2416 2423 2424
mp 417 2412 2425
mp 1031 2426 1571
mp 421 2408 2427
spec 92 112 1571
mp 2383 2428 2429
mp 2349 2379 2430
= 2376 17
= 2340 1
imp 2433 2359
spec 110 2376 1571
spec 2434 17 2435
= 1 112
= 1370 1106
imp 2438 89
all 2439
imp 2440 89
+ 1111 269
= 17 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2441 2447
imp 2448 89
imp 2449 89
imp 1103 2450
imp 2451 89
imp 2452 89
imp 255 2453
imp 2454 89
imp 2455 89
imp 238 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
= 1921 884
imp 2465 89
all 2466
imp 2467 89
+ 889 630
= 17 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2468 2474
imp 2475 89
imp 2476 89
imp 881 2477
imp 2478 89
imp 2479 89
imp 255 2480
imp 2481 89
imp 2482 89
imp 238 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
= 2121 1270
imp 2492 89
all 2493
imp 2494 89
+ 1275 637
= 17 2496
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
imp 2495 2501
imp 2502 89
imp 2503 89
imp 1268 2504
imp 2505 89
imp 2506 89
imp 255 2507
imp 2508 89
imp 2509 89
imp 238 2510
imp 2511 89
imp 2512 89
all 2513
imp 2514 89
imp 2515 89
all 2516
imp 2517 89
= 780 967
imp 2519 89
all 2520
imp 2521 89
+ 972 112
= 17 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2522 2528
imp 2529 89
imp 2530 89
imp 960 2531
imp 2532 89
imp 2533 89
imp 255 2534
imp 2535 89
imp 2536 89
imp 238 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
= 1 2340
imp 2545 2546
imp 2518 2547
imp 1256 2548
= 677 1867
imp 2550 89
all 2551
imp 2552 89
+ 1872 127
= 17 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2553 2559
imp 2560 89
imp 2561 89
imp 1865 2562
imp 2563 89
imp 2564 89
imp 255 2565
imp 2566 89
imp 2567 89
imp 238 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
= 258 2171
imp 2577 89
all 2578
imp 2579 89
imp 2580 313
all 2581
all 2582
all 2583
s 1095
* 2585 5
s 2586
= 780 2587
imp 2588 89
all 2589
imp 2590 89
* 1 2587
+ 2592 112
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
imp 2600 89
imp 2584 2601
imp 2602 89
imp 2603 89
imp 255 2604
imp 2605 89
imp 2606 89
imp 238 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 1465
imp 2576 2616
imp 1645 2617
all 2618
all 2619
spec 1471 5 1571
spec 2620 1 2621
spec 1469 112 2622
spec 2549 17 2623
mp 1031 2624 1571
= 258 630
imp 2626 89
all 2627
imp 2628 89
imp 2629 313
all 2630
all 2631
all 2632
* 256 5
s 2634
= 2121 2635
imp 2636 89
all 2637
imp 2638 89
* 1 2635
+ 2640 637
= 17 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2639 2646
imp 2647 89
imp 2648 89
imp 2633 2649
imp 2650 89
imp 2651 89
imp 255 2652
imp 2653 89
imp 2654 89
imp 238 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
subst 2663 127 6 1571 1571
mp 2491 2625 2664
= 1921 2635
imp 2666 89
all 2667
imp 2668 89
+ 2640 630
= 17 2670
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2669 2675
imp 2676 89
imp 2677 89
imp 2633 2678
imp 2679 89
imp 2680 89
imp 255 2681
imp 2682 89
imp 2683 89
imp 238 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
s 6
= 678 193
refl 676
law 2695
subst 2694 127 6 1571 2696
subst 2692 676 2693 2697 1571
mp 2464 2665 2698
refl 17
law 2700
subst 2437 17 2376 2699 2701
mp 2432 2436 2702
mp 2345 2431 2703
mp 2262 2339 2704
mp 1535 1571 2705
intro 2706
gen 2707
mp 1033 2255 2708
intro 2709
dne 2710
mp 1586 1571 2711
intro 2712
gen 2713
mp 2233 2254 2714
intro 2715
dne 2716
intro 2717
intro 2718
intro 2719
gen 2720
gen 2721
gen 2722
mp 1564 2230 2723
intro 2724
= 17 193
imp 2726 89
all 2727
spec 475 5 1571
mp 417 2729 1571
= 258 1143
imp 2731 89
all 2732
imp 2733 89
imp 2734 313
all 2735
all 2736
all 2737
* 257 5
s 2739
= 677 2740
imp 2741 89
all 2742
imp 2743 89
* 1 2740
+ 2745 127
= 17 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
imp 2753 89
imp 2738 2754
imp 2755 89
imp 2756 89
imp 255 2757
imp 2758 89
imp 2759 89
imp 238 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
spec 1549 1 1571
spec 1548 5 2769
= 1370 2635
imp 2771 89
all 2772
imp 2773 89
+ 2640 269
= 17 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2774 2780
imp 2781 89
imp 2782 89
imp 2633 2783
imp 2784 89
imp 2785 89
imp 255 2786
imp 2787 89
imp 2788 89
imp 238 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
subst 2797 17 193 1571 1571
mp 2768 2770 2798
mp 417 1571 2799
intro 2800
gen 2801
mp 2728 2730 2802
intro 2803
dne 2804
intro 2805
intro 2806
gen 2807
gen 2808
mp 1554 2725 2809
intro 2810
imp 1134 421
all 2812
imp 1549 2813
all 2814
imp 1091 421
all 2816
ind 1549
= 1 5
spec 1093 1 1571
mp 1091 2820 1571
refl 1
law 2822
subst 2819 1 51 2821 2823
spec 92 51 1571
subst 421 51 1 2824 2825
intro 2826
gen 2827
mp 2817 2818 2828
imp 1325 89
all 2830
spec 1034 6 1571
spec 2247 1 2248
spec 2246 5 2833
imp 1213 421
spec 2835 1 1571
mp 1325 2836 1571
mp 421 2834 2837
= 677 967
imp 2839 89
all 2840
imp 2841 89
+ 972 127
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2842 2848
imp 2849 89
imp 2850 89
imp 960 2851
imp 2852 89
imp 2853 89
imp 255 2854
imp 2855 89
imp 2856 89
imp 238 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 1464 108
imp 1424 2866
imp 2615 108
imp 2576 2868
all 2869
spec 1476 168 1571
spec 2870 1 2871
spec 2867 5 2872
mp 1325 2873 1571
mp 2865 2874 1571
mp 204 2838 2875
mp 417 1571 2876
intro 2877
gen 2878
mp 2831 2832 2879
intro 2880
dne 2881
intro 2882
gen 2883
intro 2884
gen 2885
mp 2815 2829 2886
mp 1550 2811 2887
intro 2888
+ 676 17
+ 2890 1
= 2891 135
imp 2892 89
all 2893
imp 2894 89
= 1537 2890
imp 2896 89
all 2897
imp 2898 89
+ 269 112
s 2900
+ 2901 1
+ 678 112
= 2902 2903
imp 2904 89
all 2905
imp 2906 89
+ 2903 1
= 2908 5
imp 2909 89
all 2910
imp 2911 89
= 2902 5
imp 2913 89
all 2914
imp 2915 89
imp 2912 2916
imp 2907 2917
+ 1488 1
= 2919 17
imp 2920 89
all 2921
imp 2922 89
= 2919 5
imp 2924 89
all 2925
imp 2926 89
imp 108 2927
imp 2923 2928
all 2929
+ 256 5
s 135
spec 125 2932 1571
spec 2930 2931 2933
spec 2918 25 2934
= 2932 2931
= 1536 1
imp 2937 2916
spec 110 2932 1571
spec 2938 2931 2939
= 1 2890
s 128
= 677 2942
spec 11 112 1571
spec 2943 5 2944
refl 2931
law 2946
subst 2941 2931 2932 2945 2947
mp 2936 2940 2948
mp 2899 2935 2949
+ 127 5
= 2908 2951
imp 2952 89
all 2953
imp 2954 89
imp 121 2955
imp 2087 2956
+ 1143 17
+ 2958 1
= 2959 593
imp 2960 89
all 2961
imp 2962 89
imp 108 2963
imp 2091 2964
all 2965
= 2121 112
imp 2967 89
all 2968
imp 2969 89
+ 873 17
+ 2971 1
= 2972 135
imp 2973 89
all 2974
imp 2975 89
imp 108 2976
imp 2970 2977
all 2978
all 2979
spec 144 256 1571
spec 2980 17 2981
spec 2966 5 2982
spec 2957 1 2983
mp 1535 2984 1571
mp 108 2985 1571
mp 2895 2950 2986
intro 2987
intro 2988
gen 2989
gen 2990
gen 2991
gen 2992
mp 1547 2889 2993
intro 2994
+ 1607 630
= 258 2996
imp 2997 89
all 2998
imp 2999 89
imp 3000 313
all 3001
all 3002
all 3003
+ 637 112
s 3005
* 3006 5
s 3007
= 677 3008
imp 3009 89
all 3010
imp 3011 89
* 1 3008
+ 3013 127
= 17 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
imp 3012 3019
imp 3020 89
imp 3021 89
imp 3004 3022
imp 3023 89
imp 3024 89
imp 255 3025
imp 3026 89
imp 3027 89
imp 238 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
+ 1675 637
= 258 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 313
all 3042
all 3043
all 3044
+ 805 127
s 3046
* 3047 5
s 3048
= 780 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 112
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
imp 3062 89
imp 3045 3063
imp 3064 89
imp 3065 89
imp 255 3066
imp 3067 89
imp 3068 89
imp 238 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 750
+ 1995 637
= 258 3079
imp 3080 89
all 3081
imp 3082 89
imp 3083 313
all 3084
all 3085
all 3086
+ 838 127
s 3088
* 3089 5
s 3090
= 780 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 112
= 17 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
imp 3104 89
imp 3087 3105
imp 3106 89
imp 3107 89
imp 255 3108
imp 3109 89
imp 3110 89
imp 238 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
all 3117
imp 3118 89
imp 3119 2387
all 3120
+ 2161 637
= 258 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 313
all 3127
all 3128
all 3129
+ 1607 127
s 3131
* 3132 5
s 3133
= 780 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 112
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
imp 3147 89
imp 3130 3148
imp 3149 89
imp 3150 89
imp 255 3151
imp 3152 89
imp 3153 89
imp 238 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 121
all 3163
all 3164
imp 1818 3165
spec 1523 127 1571
spec 3166 17 3167
mp 1645 3168 1571
spec 3121 1 3169
spec 3078 5 3170
= 1 593
refl 128
law 3173
subst 3172 128 112 1571 3174
subst 2797 112 128 3175 1571
mp 3036 3171 3176
mp 117 1571 3177
intro 3178
gen 3179
mp 131 1571 3180
intro 3181
dne 3182
intro 3183
intro 3184
intro 3185
gen 3186
gen 3187
gen 3188
gen 3189
mp 1531 2995 3190
intro 3191
+ 838 873
= 258 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 313
all 3198
all 3199
all 3200
+ 630 676
s 3202
* 3203 5
s 3204
= 780 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 112
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
imp 3218 89
imp 3201 3219
imp 3220 89
imp 3221 89
imp 255 3222
imp 3223 89
imp 3224 89
imp 238 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 121
all 3234
imp 1520 3235
all 3236
+ 805 0
= 258 3238
imp 3239 89
all 3240
imp 3241 89
imp 3242 313
all 3243
all 3244
all 3245
+ 269 0
s 3247
* 3248 5
s 3249
= 780 3250
imp 3251 89
all 3252
imp 3253 89
* 1 3250
+ 3255 112
= 17 3256
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
imp 3254 3261
imp 3262 89
imp 3263 89
imp 3246 3264
imp 3265 89
imp 3266 89
imp 255 3267
imp 3268 89
imp 3269 89
imp 238 3270
imp 3271 89
imp 3272 89
all 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 108
all 3279
ind 1520
= 17 1
imp 3282 121
spec 110 5 1571
spec 3283 1 3284
imp 1672 3282
imp 1397 3286
imp 1740 104
imp 1791 3288
all 3289
spec 1260 17 1571
spec 3290 5 3291
spec 3287 1 3292
mp 1256 3293 1571
= 677 2635
imp 3295 89
all 3296
imp 3297 89
+ 2640 127
= 17 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
imp 3306 89
imp 2633 3307
imp 3308 89
imp 3309 89
imp 255 3310
imp 3311 89
imp 3312 89
imp 238 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
+ 17 0
add0 17
law 3323
subst 3321 3322 17 3324 1571
mp 950 3294 3325
mp 104 3285 3326
intro 3327
gen 3328
mp 3280 3281 3329
+ 1607 805
= 258 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 313
all 3336
all 3337
all 3338
+ 637 269
s 3340
* 3341 5
s 3342
= 780 3343
imp 3344 89
all 3345
imp 3346 89
* 1 3343
+ 3348 112
= 17 3349
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
imp 3347 3354
imp 3355 89
imp 3356 89
imp 3339 3357
imp 3358 89
imp 3359 89
imp 255 3360
imp 3361 89
imp 3362 89
imp 238 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
all 3372
spec 1034 135 1571
= 128 17
imp 3375 89
all 3376
imp 3377 89
= 1760 17
imp 3379 89
all 3380
imp 3381 89
imp 108 2387
imp 3382 3383
= 1823 17
imp 3385 89
all 3386
imp 3387 89
= 1823 5
imp 3389 89
all 3390
imp 3391 89
imp 108 3392
imp 3388 3393
all 3394
spec 125 112 1571
spec 3395 1 3396
spec 3384 5 3397
+ 1675 838
= 258 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 313
all 3404
all 3405
all 3406
+ 805 630
s 3408
* 3409 5
s 3410
= 780 3411
imp 3412 89
all 3413
imp 3414 89
* 1 3411
+ 3416 112
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3415 3422
imp 3423 89
imp 3424 89
imp 3407 3425
imp 3426 89
imp 3427 89
imp 255 3428
imp 3429 89
imp 3430 89
imp 238 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 2387
spec 3440 1 1571
mp 3371 3441 1571
mp 750 3398 3442
s 3331
= 258 3444
imp 3445 89
all 3446
imp 3447 89
imp 3448 313
all 3449
all 3450
all 3451
s 3341
* 3453 5
s 3454
= 677 3455
imp 3456 89
all 3457
imp 3458 89
* 1 3455
+ 3460 127
= 17 3461
imp 3462 89
all 3463
imp 3464 89
imp 3465 89
imp 3459 3466
imp 3467 89
imp 3468 89
imp 3452 3469
imp 3470 89
imp 3471 89
imp 255 3472
imp 3473 89
imp 3474 89
imp 238 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
= 677 3411
imp 3484 89
all 3485
imp 3486 89
+ 3416 127
= 17 3488
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
imp 3487 3493
imp 3494 89
imp 3495 89
imp 3407 3496
imp 3497 89
imp 3498 89
imp 255 3499
imp 3500 89
imp 3501 89
imp 238 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
all 3508
imp 3509 89
s 3399
= 258 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 313
all 3516
all 3517
all 3518
s 3409
* 3520 5
s 3521
= 780 3522
imp 3523 89
all 3524
imp 3525 89
* 1 3522
+ 3527 112
= 17 3528
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
imp 3526 3533
imp 3534 89
imp 3535 89
imp 3519 3536
imp 3537 89
imp 3538 89
imp 255 3539
imp 3540 89
imp 3541 89
imp 238 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 108
imp 3510 3551
+ 1995 1607
= 258 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 313
all 3558
all 3559
all 3560
s 1478
* 3562 5
s 3563
= 677 3564
imp 3565 89
all 3566
imp 3567 89
* 1 3564
+ 3569 127
= 17 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
imp 3568 3575
imp 3576 89
imp 3577 89
imp 3561 3578
imp 3579 89
imp 3580 89
imp 255 3581
imp 3582 89
imp 3583 89
imp 238 3584
imp 3585 89
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
s 3553
= 258 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 313
all 3598
all 3599
all 3600
s 3562
* 3602 5
s 3603
= 780 3604
imp 3605 89
all 3606
imp 3607 89
* 1 3604
+ 3609 112
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
imp 3617 89
imp 3601 3618
imp 3619 89
imp 3620 89
imp 255 3621
imp 3622 89
imp 3623 89
imp 238 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 108
imp 3592 3633
all 3634
spec 1476 133 1571
spec 3635 1 3636
spec 3552 5 3637
mp 3371 3638 1571
+ 127 168
+ 269 256
= 3641 1
+ 17 127
+ 51 3643
= 1 2901
= 2901 1
+ 3643 51
+ 112 269
+ 3648 51
= 3649 1
+ 51 127
+ 17 3651
+ 112 223
+ 51 113
= 3653 3654
+ 127 8
+ 5 128
= 3656 3657
all 3658
spec 34 17 1571
spec 3659 51 3660
spec 3655 127 3661
+ 17 2309
+ 269 51
+ 112 3664
= 3665 113
+ 1 269
= 1760 3667
spec 15 127 1571
spec 3668 51 3669
refl 3663
law 3671
subst 3666 2309 3651 3670 3672
+ 3648 1
+ 112 1760
= 3674 3675
+ 2951 1
= 3677 3656
all 3678
spec 23 17 1571
spec 3679 127 3680
spec 3676 51 3681
subst 3650 3663 3652 3673 3682
subst 3650 3652 3644 3662 3683
s 3643
= 1 3649
+ 3643 0
s 3687
+ 3648 0
s 3689
= 3690 193
add0 3643
law 3692
refl 3688
law 3694
subst 3691 3687 3643 3693 3695
addS 3643 0
law 3697
subst 3650 3688 3685 3696 3698
refl 3647
law 3700
subst 3686 3647 3685 3699 3701
= 2901 193
spec 3668 17 3669
refl 1536
law 3705
subst 3703 133 3643 3704 3706
subst 3646 3685 3647 3702 3707
subst 3646 3647 3644 3684 3708
subst 3645 1536 3644 3709 3706
+ 51 17
+ 127 3711
+ 269 2301
= 3713 1
+ 51 133
+ 51 2900
= 3716 223
refl 3715
law 3718
subst 3717 133 3643 3704 3719
+ 269 223
+ 51 1760
= 3721 3722
+ 630 8
+ 5 1823
= 3724 3725
all 3726
spec 34 127 1571
spec 3727 51 3728
spec 3723 17 3729
subst 3714 3715 3644 3720 3730
= 3641 1760
= 256 1
+ 17 51
= 113 2376
spec 15 17 1571
spec 3735 51 3736
= 1 2304
= 2304 1
s 3322
= 2313 193
refl 3740
law 3742
subst 3741 3322 17 3324 3743
addS 17 0
law 3745
subst 3739 3740 168 3744 3746
refl 3734
law 3748
subst 3738 3734 168 3747 3749
subst 3733 3734 3711 3737 3750
refl 3640
law 3752
subst 3732 168 3711 3751 3753
subst 3642 3712 3644 3731 3754
subst 3642 3644 1536 3710 3755
subst 2797 3640 1536 3756 1571
mp 3483 3639 3757
mp 204 3443 3758
mp 3378 1571 3759
intro 3760
gen 3761
mp 3373 3374 3762
intro 3763
dne 3764
intro 3765
gen 3766
intro 3767
gen 3768
mp 3237 3330 3769
intro 3770
gen 3771
gen 3772
mp 1524 3192 3773
intro 3774
= 17 0
imp 3776 89
spec 198 17 1571
mp 3777 3778 1571
spec 130 1 1571
= 2951 1
spec 2306 1 2307
subst 3781 2376 17 2702 3782
mp 114 3780 3783
intro 3784
mp 132 1571 3785
intro 3786
gen 3787
mp 1033 2255 3788
intro 3789
dne 3790
mp 117 1571 3791
intro 3792
gen 3793
mp 2233 3779 3794
intro 3795
dne 3796
mp 108 1571 3797
intro 3798
= 1 17
= 677 225
imp 3801 89
all 3802
imp 3803 89
+ 230 127
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3804 3810
imp 3811 89
imp 3812 89
imp 317 3813
imp 3814 89
imp 3815 89
imp 255 3816
imp 3817 89
imp 3818 89
imp 238 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
spec 1063 5 1571
subst 2797 17 0 1571 1571
mp 3827 3828 3829
refl 5
law 3831
subst 3800 5 0 3830 3832
spec 97 1 1571
subst 204 0 5 3833 3834
mp 108 1571 3835
intro 3836
mp 3777 3799 3837
intro 3838
dne 3839
intro 3840
intro 3841
gen 3842
gen 3843
gen 3844
mp 1477 3775 3845
intro 3846
+ 269 127
s 3848
+ 3849 1
= 3850 1436
imp 3851 89
all 3852
imp 3853 89
+ 1441 3848
= 17 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
imp 3862 89
imp 1433 3863
imp 3864 89
imp 3865 89
imp 255 3866
imp 3867 89
imp 3868 89
imp 238 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
= 677 2587
imp 3878 89
all 3879
imp 3880 89
+ 2592 127
= 17 3882
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 3881 3887
imp 3888 89
imp 3889 89
imp 2584 3890
imp 3891 89
imp 3892 89
imp 255 3893
imp 3894 89
imp 3895 89
imp 238 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 2615 104
imp 3904 3905
s 1949
= 258 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 313
all 3912
all 3913
all 3914
s 952
* 3916 5
s 3917
= 677 3918
imp 3919 89
all 3920
imp 3921 89
* 1 3918
+ 3923 127
= 17 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3922 3929
imp 3930 89
imp 3931 89
imp 3915 3932
imp 3933 89
imp 3934 89
imp 255 3935
imp 3936 89
imp 3937 89
imp 238 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
= 780 3918
imp 3947 89
all 3948
imp 3949 89
+ 3923 112
= 17 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3950 3956
imp 3957 89
imp 3958 89
imp 3915 3959
imp 3960 89
imp 3961 89
imp 255 3962
imp 3963 89
imp 3964 89
imp 238 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3970 89
all 3971
imp 3972 89
imp 3973 104
imp 3946 3974
all 3975
spec 1260 257 1571
spec 3976 1 3977
spec 3906 18 3978
mp 1464 3979 1571
= 1921 1617
imp 3981 89
all 3982
imp 3983 89
+ 1622 630
= 17 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3984 3990
imp 3991 89
imp 3992 89
imp 1615 3993
imp 3994 89
imp 3995 89
imp 255 3996
imp 3997 89
imp 3998 89
imp 238 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
+ 630 112
s 4008
+ 4009 1
= 4010 2587
imp 4011 89
all 4012
imp 4013 89
+ 2592 4008
= 17 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
imp 4014 4020
imp 4021 89
imp 4022 89
imp 2584 4023
imp 4024 89
imp 4025 89
imp 255 4026
imp 4027 89
imp 4028 89
imp 238 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 1895 4037
imp 4007 4038
= 1337 3918
imp 4040 89
all 4041
imp 4042 89
+ 3923 1335
= 17 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4043 4049
imp 4050 89
imp 4051 89
imp 3915 4052
imp 4053 89
imp 4054 89
imp 255 4055
imp 4056 89
imp 4057 89
imp 238 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 1987 4066
imp 1713 4067
all 4068
spec 1368 112 1571
spec 4069 17 4070
spec 4039 5 4071
mp 1397 4072 1571
mp 1424 4073 1571
mp 3877 3980 4074
intro 4075
intro 4076
intro 4077
gen 4078
gen 4079
gen 4080
gen 4081
mp 1472 3847 4082
intro 4083
= 963 1436
imp 4085 89
all 4086
imp 4087 89
+ 1441 961
= 17 4089
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
imp 4088 4094
imp 4095 89
imp 4096 89
imp 1433 4097
imp 4098 89
imp 4099 89
imp 255 4100
imp 4101 89
imp 4102 89
imp 238 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
imp 1672 4112
imp 4113 89
imp 4114 89
all 4115
= 963 2587
imp 4117 89
all 4118
imp 4119 89
+ 2592 961
= 17 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4120 4126
imp 4127 89
imp 4128 89
imp 2584 4129
imp 4130 89
imp 4131 89
imp 255 4132
imp 4133 89
imp 4134 89
imp 238 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 4143 89
imp 1740 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 1213 4149
spec 1003 17 1571
spec 4150 1 4151
mp 1325 4152 1571
s 3648
+ 4154 1
= 4155 2587
imp 4156 89
all 4157
imp 4158 89
+ 2592 3648
= 17 4160
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
imp 4159 4165
imp 4166 89
imp 4167 89
imp 2584 4168
imp 4169 89
imp 4170 89
imp 255 4171
imp 4172 89
imp 4173 89
imp 238 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 1818 104
imp 1713 4183
all 4184
spec 1260 112 1571
spec 4185 1 4186
spec 3289 17 4187
mp 1672 1571 1571
intro 4189
intro 4190
mp 4113 1571 4191
intro 4192
dne 4193
mp 1672 4188 4194
mp 1397 4195 1571
mp 4111 1571 1571
intro 4197
intro 4198
mp 4113 1571 4199
intro 4200
dne 4201
subst 4182 1 17 4196 4202
mp 3877 1571 4203
intro 4204
gen 4205
mp 4116 4153 4206
intro 4207
dne 4208
intro 4209
intro 4210
gen 4211
gen 4212
gen 4213
mp 1369 4084 4214
intro 4215
spec 1332 1 1571
mp 1260 1571 1571
intro 4218
intro 4219
mp 1331 4217 4220
intro 4221
dne 4222
gen 4223
mp 1334 4216 4224
intro 4225
imp 2545 104
imp 2865 4227
all 4228
all 4229
imp 4230 89
imp 1329 4231
imp 4232 89
imp 1332 4233
all 4234
imp 1062 104
imp 3827 4236
all 4237
all 4238
= 677 242
imp 4240 89
all 4241
imp 4242 89
+ 247 127
= 17 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4251 89
imp 345 4252
imp 4253 89
imp 4254 89
imp 255 4255
imp 4256 89
imp 4257 89
imp 238 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 1091 104
imp 4266 4267
all 4268
all 4269
imp 4270 89
imp 4239 4271
imp 4272 89
ind 1332
spec 1063 1 1571
mp 1062 4275 1571
subst 2819 1 0 4276 2823
mp 3827 3828 1571
subst 3282 0 1 4277 4278
intro 4279
intro 4280
gen 4281
gen 4282
mp 4239 1571 4283
spec 1093 5 1571
mp 4266 4285 1571
subst 3282 51 1 2824 4286
intro 4287
intro 4288
gen 4289
gen 4290
mp 4270 4284 4291
intro 4292
mp 4273 4274 4293
mp 1329 1571 1571
intro 4295
intro 4296
mp 1331 1571 4297
intro 4298
dne 4299
mp 1329 1571 4300
= 112 8
imp 4302 89
imp 1895 4303
imp 4304 89
imp 4305 89
imp 1791 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 1987 1215
imp 4314 89
imp 4315 89
imp 1713 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 1464 4324
spec 1228 17 1571
spec 4325 5 4326
mp 2865 4327 1571
= 112 17
= 127 8
imp 4330 89
imp 2072 4331
imp 4332 89
imp 4333 89
imp 2033 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 89
all 4340
= 1370 2587
imp 4342 89
all 4343
imp 4344 89
+ 2592 269
= 17 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
imp 4345 4351
imp 4352 89
imp 4353 89
imp 2584 4354
imp 4355 89
imp 4356 89
imp 255 4357
imp 4358 89
imp 4359 89
imp 238 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
= 258 2161
imp 4369 89
all 4370
imp 4371 89
imp 4372 313
all 4373
all 4374
all 4375
* 1857 5
s 4377
= 677 4378
imp 4379 89
all 4380
imp 4381 89
* 1 4378
+ 4383 127
= 17 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4382 4389
imp 4390 89
imp 4391 89
imp 4376 4392
imp 4393 89
imp 4394 89
imp 255 4395
imp 4396 89
imp 4397 89
imp 238 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
= 780 2173
imp 4407 89
all 4408
imp 4409 89
+ 2178 112
= 17 4411
imp 4412 89
all 4413
imp 4414 89
imp 4415 89
imp 4410 4416
imp 4417 89
imp 4418 89
imp 2170 4419
imp 4420 89
imp 4421 89
imp 255 4422
imp 4423 89
imp 4424 89
imp 238 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
imp 4433 1215
imp 4434 89
imp 4435 89
imp 4406 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 3973 4444
spec 1228 127 1571
spec 4445 17 4446
mp 4368 4447 1571
= 127 112
= 269 127
= 630 1
+ 112 17
= 1335 1
= 1 269
refl 127
law 4455
subst 4454 127 8 1571 4456
= 2376 18
= 1 127
= 1921 2005
imp 4460 89
all 4461
imp 4462 89
+ 2010 630
= 17 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
imp 4471 89
imp 2003 4472
imp 4473 89
imp 4474 89
imp 255 4475
imp 4476 89
imp 4477 89
imp 238 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
= 2121 4378
imp 4487 89
all 4488
imp 4489 89
+ 4383 637
= 17 4491
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
imp 4490 4496
imp 4497 89
imp 4498 89
imp 4376 4499
imp 4500 89
imp 4501 89
imp 255 4502
imp 4503 89
imp 4504 89
imp 238 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
= 780 4378
imp 4514 89
all 4515
imp 4516 89
+ 4383 112
= 17 4518
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
imp 4517 4523
imp 4524 89
imp 4525 89
imp 4376 4526
imp 4527 89
imp 4528 89
imp 255 4529
imp 4530 89
imp 4531 89
imp 238 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
= 127 1
imp 4540 4541
imp 4513 4542
v n14
= 258 4544
imp 4545 89
all 4546
imp 4547 89
imp 4548 313
all 4549
all 4550
all 4551
* 1949 5
s 4553
= 677 4554
imp 4555 89
all 4556
imp 4557 89
* 1 4554
+ 4559 127
= 17 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4558 4565
imp 4566 89
imp 4567 89
imp 4552 4568
imp 4569 89
imp 4570 89
imp 255 4571
imp 4572 89
imp 4573 89
imp 238 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
= 780 4554
imp 4583 89
all 4584
imp 4585 89
+ 4559 112
= 17 4587
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
imp 4586 4592
imp 4593 89
imp 4594 89
imp 4552 4595
imp 4596 89
imp 4597 89
imp 255 4598
imp 4599 89
imp 4600 89
imp 238 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 104
imp 4582 4610
all 4611
all 4612
s 4544
= 258 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 313
all 4619
all 4620
all 4621
* 3907 5
s 4623
= 677 4624
imp 4625 89
all 4626
imp 4627 89
* 1 4624
+ 4629 127
= 17 4630
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
imp 4628 4635
imp 4636 89
imp 4637 89
imp 4622 4638
imp 4639 89
imp 4640 89
imp 255 4641
imp 4642 89
imp 4643 89
imp 238 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
= 780 4624
imp 4653 89
all 4654
imp 4655 89
+ 4629 112
= 17 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
imp 4664 89
imp 4622 4665
imp 4666 89
imp 4667 89
imp 255 4668
imp 4669 89
imp 4670 89
imp 238 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
all 4677
imp 4678 89
imp 4679 104
imp 4652 4680
all 4681
all 4682
imp 4683 89
imp 4613 4684
mp 4613 1571 1571
intro 4686
intro 4687
mp 4685 1571 4688
intro 4689
dne 4690
spec 4612 112 4691
spec 4543 5 4692
mp 4486 4693 1571
mp 2033 4694 1571
refl 112
law 4696
subst 4459 112 5 4695 4697
= 25 18
= 1370 2044
imp 4700 89
all 4701
imp 4702 89
+ 2049 269
= 17 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4703 4709
imp 4710 89
imp 4711 89
imp 2042 4712
imp 4713 89
imp 4714 89
imp 255 4715
imp 4716 89
imp 4717 89
imp 238 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
= 1921 2173
imp 4727 89
all 4728
imp 4729 89
+ 2178 630
= 17 4731
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
imp 4730 4736
imp 4737 89
imp 4738 89
imp 2170 4739
imp 4740 89
imp 4741 89
imp 255 4742
imp 4743 89
imp 4744 89
imp 238 4745
imp 4746 89
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
= 112 1
imp 4433 4754
imp 4753 4755
mp 4683 1571 1571
intro 4757
intro 4758
mp 4685 1571 4759
intro 4760
dne 4761
spec 4682 17 4762
spec 4756 1 4763
mp 4726 4764 1571
mp 2072 4765 1571
subst 2437 17 1 4766 2701
refl 8
law 4768
subst 4699 1 17 4767 4769
subst 4458 5 112 4698 4770
subst 4453 8 127 4457 4771
subst 4451 4452 127 4772 1571
intro 4773
mp 4330 1571 1571
intro 4775
intro 4776
mp 4332 1571 4777
intro 4778
dne 4779
mp 4330 4774 4780
intro 4781
mp 2072 1571 1571
intro 4783
intro 4784
mp 4332 1571 4785
intro 4786
dne 4787
mp 2072 4782 4788
intro 4789
mp 4333 1571 1571
intro 4791
intro 4792
mp 4335 1571 4793
intro 4794
dne 4795
mp 4333 4790 4796
intro 4797
mp 2033 1571 1571
intro 4799
intro 4800
mp 4335 1571 4801
intro 4802
dne 4803
mp 2033 4798 4804
intro 4805
mp 4336 4806 1571
mp 4450 1571 4807
intro 4808
gen 4809
mp 4338 1571 4810
intro 4811
dne 4812
mp 4449 1571 4813
intro 4814
gen 4815
mp 4341 4448 4816
intro 4817
dne 4818
intro 4819
mp 4302 1571 1571
intro 4821
intro 4822
mp 4304 1571 4823
intro 4824
dne 4825
mp 4302 4820 4826
intro 4827
mp 1895 1571 1571
intro 4829
intro 4830
mp 4304 1571 4831
intro 4832
dne 4833
mp 1895 4828 4834
intro 4835
mp 4305 1571 1571
intro 4837
intro 4838
mp 4307 1571 4839
intro 4840
dne 4841
mp 4305 4836 4842
intro 4843
mp 1791 1571 1571
intro 4845
intro 4846
mp 4307 1571 4847
intro 4848
dne 4849
mp 1791 4844 4850
intro 4851
mp 4308 4852 1571
mp 4329 1571 4853
intro 4854
gen 4855
mp 4310 1571 4856
intro 4857
dne 4858
mp 37 1571 4859
intro 4860
gen 4861
mp 4313 4328 4862
intro 4863
dne 4864
intro 4865
intro 4866
gen 4867
gen 4868
mp 4230 4301 4869
intro 4870
intro 4871
gen 4872
mp 4235 4294 4873
mp 1333 4226 4874
intro 4875
imp 4313 89
imp 1987 4331
imp 4878 89
imp 4879 89
imp 1713 4880
imp 4881 89
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
all 4886
imp 4887 89
* 678 17
s 4889
= 7 4890
imp 4891 89
all 4892
imp 4893 89
* 1 4890
+ 4895 5
= 112 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4894 4901
imp 4902 89
imp 4903 89
all 4904
= 269 395
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 384 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
all 4915
spec 412 5 1571
spec 4916 1 4917
spec 410 112 4918
= 269 8
imp 4920 89
imp 2072 4921
imp 4922 89
imp 4923 89
imp 2033 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
* 1183 112
s 4933
= 7 4934
imp 4935 89
all 4936
imp 4937 89
* 1 4934
+ 4939 5
= 127 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4938 4945
imp 4946 89
imp 4947 89
all 4948
imp 862 89
all 4950
imp 4951 89
= 630 395
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 384 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
all 4962
spec 412 17 1571
spec 4963 5 4964
spec 4952 676 4965
= 630 8
imp 4967 89
imp 4433 4968
imp 4969 89
imp 4970 89
imp 4406 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
= 1370 2005
imp 4980 89
all 4981
imp 4982 89
+ 2010 269
= 17 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 89
imp 2003 4992
imp 4993 89
imp 4994 89
imp 255 4995
imp 4996 89
imp 4997 89
imp 238 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
all 5004
imp 5005 89
= 269 25
imp 5007 89
imp 2072 5008
imp 5009 89
imp 5010 89
imp 5006 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
spec 4977 5 1571
spec 5014 1 1571
= 269 231
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 229 5023
imp 5024 89
= 269 248
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
imp 246 5030
imp 5031 89
= 805 271
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 268 5037
imp 5038 89
= 805 286
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
imp 284 5044
imp 5045 89
= 805 304
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 302 5051
imp 5052 89
imp 5046 5053
imp 5039 5054
imp 1611 5055
all 5056
all 5057
all 5058
= 269 1718
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 1717 5064
imp 5065 89
imp 5066 89
imp 5059 5067
imp 5068 89
imp 5069 89
imp 5032 5070
imp 5071 89
imp 5072 89
imp 5025 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
spec 1711 112 1571
* 51 112
s 5080
= 223 5081
imp 5082 89
all 5083
imp 5084 89
* 1 5081
+ 5086 0
= 127 5087
imp 5088 89
all 5089
imp 5090 89
imp 5091 89
imp 5085 5092
imp 5093 89
* 239 112
s 5095
= 240 5096
imp 5097 89
all 5098
imp 5099 89
* 1 5096
+ 5101 51
= 127 5102
imp 5103 89
all 5104
imp 5105 89
imp 5106 89
imp 5100 5107
imp 5108 89
* 256 630
s 5110
= 169 5111
imp 5112 89
all 5113
imp 5114 89
* 1 5111
+ 5116 17
= 637 5117
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
imp 5115 5122
imp 5123 89
* 257 630
s 5125
= 7 5126
imp 5127 89
all 5128
imp 5129 89
* 1 5126
+ 5131 5
= 637 5132
imp 5133 89
all 5134
imp 5135 89
imp 5136 89
imp 5130 5137
imp 5138 89
* 296 630
s 5140
= 295 5141
imp 5142 89
all 5143
imp 5144 89
* 1 5141
+ 5146 18
= 637 5147
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
imp 5145 5152
imp 5153 89
imp 5139 5154
imp 5124 5155
imp 1138 5156
all 5157
all 5158
all 5159
* 1143 112
s 5161
= 169 5162
imp 5163 89
all 5164
imp 5165 89
* 1 5162
+ 5167 17
= 127 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5166 5173
imp 5174 89
imp 5175 89
imp 5160 5176
imp 5177 89
imp 5178 89
imp 5109 5179
imp 5180 89
imp 5181 89
imp 5094 5182
imp 5183 89
spec 5076 17 1571
mp 5094 1571 1571
mp 5109 1571 1571
+ 882 1
= 5188 2171
imp 5189 89
all 5190
imp 5191 89
* 676 637
s 5193
= 780 5194
imp 5195 89
all 5196
imp 5197 89
* 1 5194
+ 5199 112
= 805 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5198 5205
imp 5206 89
* 882 637
s 5208
= 7 5209
imp 5210 89
all 5211
imp 5212 89
* 1 5209
+ 5214 5
= 805 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 5213 5220
imp 5221 89
+ 2932 1
* 1104 637
s 5224
= 5223 5225
imp 5226 89
all 5227
imp 5228 89
* 1 5225
+ 5230 135
= 805 5231
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
imp 5229 5236
imp 5237 89
imp 5222 5238
imp 5207 5239
imp 5192 5240
+ 964 1
= 5242 3907
imp 5243 89
all 5244
imp 5245 89
* 678 805
s 5247
= 169 5248
imp 5249 89
all 5250
imp 5251 89
* 1 5248
+ 5253 17
= 838 5254
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
imp 5252 5259
imp 5260 89
* 964 805
s 5262
= 7 5263
imp 5264 89
all 5265
imp 5266 89
* 1 5263
+ 5268 5
= 838 5269
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
imp 5267 5274
imp 5275 89
* 965 805
s 5277
= 295 5278
imp 5279 89
all 5280
imp 5281 89
* 1 5278
+ 5283 18
= 838 5284
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 5282 5289
imp 5290 89
imp 5276 5291
imp 5261 5292
imp 5246 5293
all 5294
s 2034
= 258 5296
imp 5297 89
all 5298
imp 5299 89
* 256 838
s 5301
= 169 5302
imp 5303 89
all 5304
imp 5305 89
* 1 5302
+ 5307 17
= 1607 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5306 5313
imp 5314 89
* 257 838
s 5316
= 7 5317
imp 5318 89
all 5319
imp 5320 89
* 1 5317
+ 5322 5
= 1607 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5321 5328
imp 5329 89
* 296 838
s 5331
= 295 5332
imp 5333 89
all 5334
imp 5335 89
* 1 5332
+ 5337 18
= 1607 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5336 5343
imp 5344 89
imp 5330 5345
imp 5315 5346
imp 5300 5347
all 5348
all 5349
spec 5350 17 1571
spec 5295 5 5351
spec 5241 1 5352
+ 838 1
= 5354 1425
imp 5355 89
all 5356
imp 5357 89
= 5188 1607
imp 5359 89
all 5360
imp 5361 89
+ 1607 1
= 5363 5
imp 5364 89
all 5365
imp 5366 89
= 5188 5
imp 5368 89
all 5369
imp 5370 89
imp 5367 5371
imp 5362 5372
= 5242 17
imp 5374 89
all 5375
imp 5376 89
= 5242 5
imp 5378 89
all 5379
imp 5380 89
imp 108 5381
imp 5377 5382
all 5383
s 168
spec 125 5385 1571
spec 5384 805 5386
spec 5373 952 5387
mp 1138 5388 1571
+ 1174 1
= 5390 1425
imp 5391 89
all 5392
imp 5393 89
= 5354 1174
imp 5395 89
all 5396
imp 5397 89
= 5363 1857
imp 5399 89
all 5400
imp 5401 89
+ 1857 1
= 5403 5
imp 5404 89
all 5405
imp 5406 89
imp 5407 5367
imp 5402 5408
+ 1675 1
= 5410 17
imp 5411 89
all 5412
imp 5413 89
= 5410 5
imp 5415 89
all 5416
imp 5417 89
imp 108 5418
imp 5414 5419
all 5420
spec 125 805 1571
spec 5421 951 5422
spec 5409 952 5423
spec 102 805 1571
mp 5398 5424 5425
= 5390 1174
imp 5427 89
all 5428
imp 5429 89
= 5403 1857
imp 5431 89
all 5432
imp 5433 89
imp 5407 5407
imp 5434 5435
+ 1949 1
= 5437 17
imp 5438 89
all 5439
imp 5440 89
= 5437 5
imp 5442 89
all 5443
imp 5444 89
imp 108 5445
imp 5441 5446
all 5447
spec 125 951 1571
spec 5448 951 5449
spec 5436 952 5450
spec 92 951 1571
mp 5430 5451 5452
spec 102 951 1571
mp 5394 5453 5454
mp 5394 5426 5455
mp 5358 5389 5456
mp 1429 5353 5457
mp 5124 5458 1571
mp 5139 5459 1571
intro 5460
intro 5461
intro 5462
gen 5463
gen 5464
gen 5465
mp 5160 1571 5466
mp 5175 5467 1571
intro 5468
mp 5178 5187 5469
intro 5470
mp 5181 5186 5471
intro 5472
mp 5184 5185 5473
intro 5474
mp 5078 5079 5475
intro 5476
mp 1713 1571 5477
imp 1861 5055
all 5479
all 5480
all 5481
= 169 1867
imp 5483 89
all 5484
imp 5485 89
+ 1872 17
= 269 5487
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
imp 5486 5492
imp 5493 89
imp 5494 89
imp 5482 5495
imp 5496 89
imp 5497 89
imp 5032 5498
imp 5499 89
imp 5500 89
imp 5025 5501
imp 5502 89
imp 5503 89
all 5504
imp 5505 89
spec 1985 112 1571
imp 1178 5156
all 5508
all 5509
all 5510
imp 5511 4948
imp 5512 89
imp 5513 89
imp 5109 5514
imp 5515 89
imp 5516 89
imp 5094 5517
imp 5518 89
spec 5504 17 1571
= 5188 1857
imp 5521 89
all 5522
imp 5523 89
imp 5407 5371
imp 5524 5525
spec 5384 951 5386
spec 5526 952 5527
mp 1178 5528 1571
mp 5394 5529 5454
mp 1429 5353 5530
mp 5124 5531 1571
mp 5139 5532 1571
intro 5533
intro 5534
intro 5535
gen 5536
gen 5537
gen 5538
mp 5511 1571 5539
mp 4947 5540 1571
intro 5541
mp 5513 5187 5542
intro 5543
mp 5516 5186 5544
intro 5545
mp 5519 5520 5546
intro 5547
mp 5506 5507 5548
intro 5549
mp 1987 1571 5550
* 1434 112
s 5552
= 295 5553
imp 5554 89
all 5555
imp 5556 89
* 1 5553
+ 5558 18
= 127 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5557 5564
imp 5565 89
= 1370 5553
imp 5567 89
all 5568
imp 5569 89
+ 5558 269
= 127 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5570 5576
imp 5577 89
* 2585 127
s 5579
= 1921 5580
imp 5581 89
all 5582
imp 5583 89
* 1 5580
+ 5585 630
= 269 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5584 5591
imp 5592 89
= 7 5580
imp 5594 89
all 5595
imp 5596 89
+ 5585 5
= 269 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5597 5603
imp 5604 89
= 269 1
imp 5605 5606
imp 5593 5607
* 3916 269
s 5609
= 169 5610
imp 5611 89
all 5612
imp 5613 89
* 1 5610
+ 5615 17
= 630 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5614 5621
imp 5622 89
= 7 5610
imp 5624 89
all 5625
imp 5626 89
+ 5615 5
= 630 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5627 5633
imp 5634 89
imp 5635 104
imp 5623 5636
all 5637
= 7 5111
imp 5639 89
all 5640
imp 5641 89
+ 5116 5
= 637 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5642 5648
imp 5649 89
imp 5650 104
imp 5124 5651
all 5652
all 5653
= 805 732
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 731 5659
imp 5660 89
imp 5661 104
imp 5039 5662
all 5663
all 5664
all 5665
spec 745 112 1571
spec 5666 17 5667
spec 5654 964 5668
spec 5638 127 5669
spec 5608 8 5670
mp 5578 5671 1571
+ 1183 1
= 5673 1183
imp 5674 89
all 5675
imp 5676 89
+ 1095 1
= 5678 1095
imp 5679 89
all 5680
imp 5681 89
* 873 127
s 5683
= 780 5684
imp 5685 89
all 5686
imp 5687 89
* 1 5684
+ 5689 112
= 269 5690
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5688 5695
imp 5696 89
* 1095 127
s 5698
= 7 5699
imp 5700 89
all 5701
imp 5702 89
* 1 5699
+ 5704 5
= 269 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5703 5710
imp 5711 89
= 5223 5580
imp 5713 89
all 5714
imp 5715 89
+ 5585 135
= 269 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5716 5722
imp 5723 89
imp 5712 5724
imp 5697 5725
imp 5682 5726
+ 952 1
= 5728 952
imp 5729 89
all 5730
imp 5731 89
* 951 269
s 5733
= 169 5734
imp 5735 89
all 5736
imp 5737 89
* 1 5734
+ 5739 17
= 630 5740
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
imp 5738 5745
imp 5746 89
* 952 269
s 5748
= 7 5749
imp 5750 89
all 5751
imp 5752 89
* 1 5749
+ 5754 5
= 630 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5753 5760
imp 5761 89
= 295 5610
imp 5763 89
all 5764
imp 5765 89
+ 5615 18
= 630 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5766 5772
imp 5773 89
imp 5762 5774
imp 5747 5775
imp 5732 5776
all 5777
imp 1429 5156
all 5779
all 5780
spec 5781 269 1571
spec 5778 5 5782
spec 5727 1 5783
spec 92 964 1571
mp 5677 5784 5785
mp 5175 5786 1571
mp 4947 5787 1571
mp 5566 5672 5788
mp 4330 5551 5789
intro 5790
mp 4879 5478 5791
intro 5792
mp 4882 5018 5793
intro 5794
mp 5016 5017 5795
intro 5796
mp 4979 1571 5797
intro 5798
gen 5799
mp 4949 4966 5800
intro 5801
dne 5802
mp 4932 1571 5803
intro 5804
gen 5805
mp 4905 4919 5806
intro 5807
dne 5808
intro 5809
mp 1119 1571 1571
intro 5811
intro 5812
mp 1121 1571 5813
intro 5814
dne 5815
mp 1119 5810 5816
intro 5817
mp 1103 1571 1571
intro 5819
intro 5820
mp 1121 1571 5821
intro 5822
dne 5823
mp 1103 5818 5824
intro 5825
mp 1122 1571 1571
intro 5827
intro 5828
mp 1124 1571 5829
intro 5830
dne 5831
mp 1122 5826 5832
intro 5833
mp 255 1571 1571
intro 5835
intro 5836
mp 1124 1571 5837
intro 5838
dne 5839
mp 255 5834 5840
intro 5841
mp 1125 1571 1571
intro 5843
intro 5844
mp 1127 1571 5845
intro 5846
dne 5847
mp 1125 5842 5848
intro 5849
mp 238 1571 1571
intro 5851
intro 5852
mp 1127 1571 5853
intro 5854
dne 5855
mp 238 5850 5856
intro 5857
mp 1128 5858 1571
mp 4888 1571 5859
intro 5860
gen 5861
mp 1130 1571 5862
intro 5863
dne 5864
mp 4877 1571 5865
intro 5866
gen 5867
mp 1133 1571 5868
intro 5869
dne 5870
intro 5871
gen 5872
gen 5873
mp 1229 4876 5874
intro 5875
= 5 51
= 17 51
* 239 17
s 5879
= 677 5880
imp 5881 89
all 5882
imp 5883 89
* 1 5880
+ 5885 127
= 112 5886
imp 5887 89
all 5888
imp 5889 89
imp 5890 89
imp 5884 5891
imp 5892 89
= 7 5880
imp 5894 89
all 5895
imp 5896 89
+ 5885 5
= 112 5898
imp 5899 89
all 5900
imp 5901 89
imp 5902 89
imp 5897 5903
imp 5904 89
imp 5905 4754
imp 5893 5906
= 169 5096
imp 5908 89
all 5909
imp 5910 89
+ 5101 17
= 127 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5911 5917
imp 5918 89
= 7 5096
imp 5920 89
all 5921
imp 5922 89
+ 5101 5
= 127 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5923 5929
imp 5930 89
imp 5931 104
imp 5919 5932
all 5933
= 630 271
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 268 5939
imp 5940 89
= 630 732
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 731 5946
imp 5947 89
imp 5948 104
imp 5941 5949
all 5950
all 5951
all 5952
spec 745 5 1571
spec 5953 1 5954
spec 743 51 5955
spec 5934 17 5956
spec 5907 51 5957
mp 1076 5958 1571
mp 255 5959 1571
intro 5960
mp 1076 1571 1571
intro 5962
intro 5963
mp 1078 1571 5964
intro 5965
dne 5966
mp 1076 5961 5967
intro 5968
mp 345 1571 1571
intro 5970
intro 5971
mp 1078 1571 5972
intro 5973
dne 5974
mp 345 5969 5975
intro 5976
mp 1079 1571 1571
intro 5978
intro 5979
mp 1081 1571 5980
intro 5981
dne 5982
mp 1079 5977 5983
intro 5984
mp 1081 1571 5837
intro 5986
dne 5987
mp 255 5985 5988
intro 5989
mp 1082 1571 1571
intro 5991
intro 5992
mp 1084 1571 5993
intro 5994
dne 5995
mp 1082 5990 5996
intro 5997
mp 1084 1571 5853
intro 5999
dne 6000
mp 238 5998 6001
intro 6002
mp 1085 6003 1571
mp 5878 1571 6004
intro 6005
gen 6006
mp 1087 1571 6007
intro 6008
dne 6009
mp 5877 1571 6010
intro 6011
gen 6012
mp 1090 1571 6013
intro 6014
dne 6015
intro 6016
gen 6017
mp 1094 5876 6018
intro 6019
= 5 0
* 51 17
s 6022
= 677 6023
imp 6024 89
all 6025
imp 6026 89
* 1 6023
+ 6028 127
= 112 6029
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
imp 6027 6034
imp 6035 89
= 7 6023
imp 6037 89
all 6038
imp 6039 89
+ 6028 5
= 112 6041
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
imp 6040 6046
imp 6047 89
imp 6048 4754
imp 6036 6049
= 169 5081
imp 6051 89
all 6052
imp 6053 89
+ 5086 17
= 127 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6054 6060
imp 6061 89
= 7 5081
imp 6063 89
all 6064
imp 6065 89
+ 5086 5
= 127 6067
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
imp 6066 6072
imp 6073 89
imp 6074 104
imp 6062 6075
all 6076
spec 743 0 5955
spec 6077 17 6078
spec 6050 0 6079
mp 1047 6080 1571
mp 238 6081 1571
intro 6082
mp 1047 1571 1571
intro 6084
intro 6085
mp 1049 1571 6086
intro 6087
dne 6088
mp 1047 6083 6089
intro 6090
mp 317 1571 1571
intro 6092
intro 6093
mp 1049 1571 6094
intro 6095
dne 6096
mp 317 6091 6097
intro 6098
mp 1050 1571 1571
intro 6100
intro 6101
mp 1052 1571 6102
intro 6103
dne 6104
mp 1050 6099 6105
intro 6106
mp 1052 1571 5837
intro 6108
dne 6109
mp 255 6107 6110
intro 6111
mp 1053 1571 1571
intro 6113
intro 6114
mp 1055 1571 6115
intro 6116
dne 6117
mp 1053 6112 6118
intro 6119
mp 1055 1571 5853
intro 6121
dne 6122
mp 238 6120 6123
intro 6124
mp 1056 6125 1571
mp 3776 1571 6126
intro 6127
gen 6128
mp 1058 1571 6129
intro 6130
dne 6131
mp 6021 1571 6132
intro 6133
gen 6134
mp 1061 1571 6135
intro 6136
dne 6137
intro 6138
gen 6139
mp 1064 6020 6140
intro 6141
imp 1034 1007
all 6143
imp 1062 89
all 6145
imp 6146 89
ind 1034
spec 6145 0 1571
mp 332 6149 1571
intro 6150
mp 6147 6148 6151
spec 1007 1 1571
intro 6153
gen 6154
mp 6144 6152 6155
mp 1035 6142 6156
intro 6157
imp 1134 89
all 6159
imp 6160 89
imp 1007 6161
all 6162
imp 1091 89
all 6164
imp 6165 89
ind 1007
spec 6164 51 1571
mp 360 6168 1571
intro 6169
mp 6166 6167 6170
imp 2545 89
all 6172
imp 6173 89
imp 4116 89
imp 1325 6175
spec 1003 5 1571
spec 6176 1 6177
mp 912 6178 1571
imp 1464 89
all 6180
imp 6181 89
spec 6180 13 1571
mp 995 1571 1571
intro 6184
intro 6185
mp 997 1571 6186
intro 6187
dne 6188
mp 995 6183 6189
intro 6190
mp 6182 1571 6191
intro 6192
gen 6193
mp 1000 6179 6194
intro 6195
dne 6196
mp 6174 1571 6197
intro 6198
gen 6199
mp 1006 1571 6200
intro 6201
dne 6202
intro 6203
gen 6204
mp 6163 6171 6205
mp 1008 6158 6206
intro 6207
= 4155 1436
imp 6209 89
all 6210
imp 6211 89
+ 1441 3648
= 17 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6212 6218
imp 6219 89
imp 6220 89
imp 1433 6221
imp 6222 89
imp 6223 89
imp 255 6224
imp 6225 89
imp 6226 89
imp 238 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 1672 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
+ 112 630
s 6242
+ 6243 1
= 6244 2587
imp 6245 89
all 6246
imp 6247 89
+ 2592 6242
= 17 6249
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
imp 6248 6254
imp 6255 89
imp 6256 89
imp 2584 6257
imp 6258 89
imp 6259 89
imp 255 6260
imp 6261 89
imp 6262 89
imp 238 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 1740 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
+ 112 637
s 6278
+ 6279 1
= 6280 3918
imp 6281 89
all 6282
imp 6283 89
+ 3923 6278
= 17 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6284 6290
imp 6291 89
imp 6292 89
imp 3915 6293
imp 6294 89
imp 6295 89
imp 255 6296
imp 6297 89
imp 6298 89
imp 238 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
imp 1818 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
spec 6311 1 1571
= 127 231
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 229 6319
imp 6320 89
= 127 248
imp 6322 89
all 6323
imp 6324 89
imp 6325 89
imp 246 6326
imp 6327 89
= 637 271
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 268 6333
imp 6334 89
= 637 286
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 284 6340
imp 6341 89
= 637 304
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 302 6347
imp 6348 89
imp 6342 6349
imp 6335 6350
imp 1138 6351
all 6352
all 6353
all 6354
= 169 1145
imp 6356 89
all 6357
imp 6358 89
+ 1150 17
= 127 6360
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 6359 6365
imp 6366 89
imp 6367 89
imp 6355 6368
imp 6369 89
imp 6370 89
imp 6328 6371
imp 6372 89
imp 6373 89
imp 6321 6374
imp 6375 89
imp 6376 89
all 6377
imp 6378 89
spec 1738 17 1571
= 223 6023
imp 6381 89
all 6382
imp 6383 89
+ 6028 0
= 112 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6384 6390
imp 6391 89
= 240 5880
imp 6393 89
all 6394
imp 6395 89
+ 5885 51
= 112 6397
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
imp 6396 6402
imp 6403 89
= 169 517
imp 6405 89
all 6406
imp 6407 89
* 1 517
+ 6409 17
= 630 6410
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 6408 6415
imp 6416 89
* 257 269
s 6418
= 7 6419
imp 6420 89
all 6421
imp 6422 89
* 1 6419
+ 6424 5
= 630 6425
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 6423 6430
imp 6431 89
* 296 269
s 6433
= 295 6434
imp 6435 89
all 6436
imp 6437 89
* 1 6434
+ 6439 18
= 630 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6438 6445
imp 6446 89
imp 6432 6447
imp 6417 6448
imp 916 6449
all 6450
all 6451
all 6452
imp 6453 4904
imp 6454 89
imp 6455 89
imp 6404 6456
imp 6457 89
imp 6458 89
imp 6392 6459
imp 6460 89
spec 6377 5 1571
mp 6392 1571 1571
mp 6404 1571 1571
= 5188 1174
imp 6465 89
all 6466
imp 6467 89
* 676 630
s 6469
= 780 6470
imp 6471 89
all 6472
imp 6473 89
* 1 6470
+ 6475 112
= 637 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6474 6481
imp 6482 89
* 882 630
s 6484
= 7 6485
imp 6486 89
all 6487
imp 6488 89
* 1 6485
+ 6490 5
= 637 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6489 6496
imp 6497 89
* 1104 630
s 6499
= 5223 6500
imp 6501 89
all 6502
imp 6503 89
* 1 6500
+ 6505 135
= 637 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6504 6511
imp 6512 89
imp 6498 6513
imp 6483 6514
imp 6468 6515
= 5242 1857
imp 6517 89
all 6518
imp 6519 89
* 678 637
s 6521
= 169 6522
imp 6523 89
all 6524
imp 6525 89
* 1 6522
+ 6527 17
= 805 6528
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
imp 6526 6533
imp 6534 89
* 964 637
s 6536
= 7 6537
imp 6538 89
all 6539
imp 6540 89
* 1 6537
+ 6542 5
= 805 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6541 6548
imp 6549 89
* 965 637
s 6551
= 295 6552
imp 6553 89
all 6554
imp 6555 89
* 1 6552
+ 6557 18
= 805 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6556 6563
imp 6564 89
imp 6550 6565
imp 6535 6566
imp 6520 6567
all 6568
* 256 805
s 6570
= 169 6571
imp 6572 89
all 6573
imp 6574 89
* 1 6571
+ 6576 17
= 838 6577
imp 6578 89
all 6579
imp 6580 89
imp 6581 89
imp 6575 6582
imp 6583 89
* 257 805
s 6585
= 7 6586
imp 6587 89
all 6588
imp 6589 89
* 1 6586
+ 6591 5
= 838 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6590 6597
imp 6598 89
* 296 805
s 6600
= 295 6601
imp 6602 89
all 6603
imp 6604 89
* 1 6601
+ 6606 18
= 838 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 6605 6612
imp 6613 89
imp 6599 6614
imp 6584 6615
imp 1953 6616
all 6617
all 6618
spec 6619 17 1571
spec 6569 5 6620
spec 6516 1 6621
+ 805 1
= 6623 951
imp 6624 89
all 6625
imp 6626 89
= 5188 838
imp 6628 89
all 6629
imp 6630 89
= 5354 5
imp 6632 89
all 6633
imp 6634 89
imp 6635 5371
imp 6631 6636
spec 5384 637 5386
spec 6637 873 6638
mp 916 6639 1571
spec 102 637 1571
mp 6627 6640 6641
mp 1264 6622 6642
mp 6417 6643 1571
mp 6432 6644 1571
intro 6645
intro 6646
intro 6647
gen 6648
gen 6649
gen 6650
mp 6453 1571 6651
mp 4903 6652 1571
intro 6653
mp 6455 6464 6654
intro 6655
mp 6458 6463 6656
intro 6657
mp 6461 6462 6658
intro 6659
mp 6379 6380 6660
intro 6661
mp 1740 1571 6662
= 169 1425
imp 6664 89
all 6665
imp 6666 89
imp 646 402
imp 6667 6668
all 6669
all 6670
imp 6671 89
imp 6256 6672
imp 6673 89
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
all 6678
= 169 2171
imp 6680 89
all 6681
imp 6682 89
imp 6683 815
all 6684
all 6685
imp 6686 89
imp 3958 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 847 402
imp 798 6696
all 6697
all 6698
imp 6699 89
imp 794 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
all 6708
= 1607 807
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 804 6714
imp 6715 89
imp 6716 402
imp 798 6717
all 6718
all 6719
imp 6720 89
imp 794 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
all 6727
imp 6728 89
all 6729
all 6730
spec 830 17 1571
spec 6731 5 6732
spec 6709 882 6733
spec 6695 2376 6734
+ 127 637
s 6736
+ 6737 1
= 6738 3918
imp 6739 89
all 6740
imp 6741 89
+ 3923 6736
= 17 6743
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
imp 6742 6748
imp 6749 89
imp 6750 89
imp 3915 6751
imp 6752 89
imp 6753 89
imp 255 6754
imp 6755 89
imp 6756 89
imp 238 6757
imp 6758 89
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
all 6763
imp 6764 89
imp 5300 313
all 6766
all 6767
all 6768
+ 269 805
s 6770
+ 6771 1
s 1425
* 6773 5
s 6774
= 6772 6775
imp 6776 89
all 6777
imp 6778 89
* 1 6775
+ 6780 6770
= 17 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6779 6786
imp 6787 89
imp 6788 89
imp 6769 6789
imp 6790 89
imp 6791 89
imp 255 6792
imp 6793 89
imp 6794 89
imp 238 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
= 112 231
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 229 6808
imp 6809 89
= 112 248
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 246 6815
imp 6816 89
= 630 286
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 284 6822
imp 6823 89
= 630 304
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 302 6829
imp 6830 89
imp 6824 6831
imp 5941 6832
imp 3911 6833
all 6834
all 6835
all 6836
= 112 6743
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6742 6842
imp 6843 89
imp 6844 89
imp 6837 6845
imp 6846 89
imp 6847 89
imp 6817 6848
imp 6849 89
imp 6850 89
imp 6810 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
spec 6801 5 1571
spec 6854 1 1571
* 51 127
s 6859
= 223 6860
imp 6861 89
all 6862
imp 6863 89
* 1 6860
+ 6865 0
= 269 6866
imp 6867 89
all 6868
imp 6869 89
imp 6870 89
imp 6864 6871
imp 6872 89
= 223 1095
imp 6874 89
all 6875
imp 6876 89
= 223 952
imp 6878 89
all 6879
imp 6880 89
* 51 269
s 6882
= 7 6883
imp 6884 89
all 6885
imp 6886 89
* 1 6883
+ 6888 5
= 630 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6887 6894
imp 6895 89
imp 6896 6048
imp 6881 6897
spec 6670 0 1571
spec 6898 0 6899
spec 336 1143 1571
mp 6877 6900 6901
mp 6873 6902 1571
mp 238 1571 6903
* 239 127
s 6905
= 240 6906
imp 6907 89
all 6908
imp 6909 89
* 1 6906
+ 6911 51
= 269 6912
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
imp 6910 6917
imp 6918 89
= 240 1095
imp 6920 89
all 6921
imp 6922 89
= 240 952
imp 6924 89
all 6925
imp 6926 89
* 239 269
s 6928
= 7 6929
imp 6930 89
all 6931
imp 6932 89
* 1 6929
+ 6934 5
= 630 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6933 6940
imp 6941 89
imp 6942 5905
imp 6927 6943
spec 6670 51 1571
spec 6944 51 6945
= 223 873
imp 6947 89
all 6948
imp 6949 89
imp 421 2420
spec 175 51 1571
spec 6951 1143 6952
spec 336 630 1571
mp 6950 6953 6954
mp 6923 6946 6955
mp 6919 6956 1571
mp 255 1571 6957
= 17 838
imp 6959 89
* 296 637
s 6961
= 295 6962
imp 6963 89
all 6964
imp 6965 89
* 1 6962
+ 6967 18
= 805 6968
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
imp 6966 6973
imp 6974 89
+ 296 1
= 6976 2171
imp 6977 89
all 6978
imp 6979 89
+ 1104 1
= 6981 3907
imp 6982 89
all 6983
imp 6984 89
* 1104 805
s 6986
= 7 6987
imp 6988 89
all 6989
imp 6990 89
* 1 6987
+ 6992 5
= 838 6993
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
imp 6991 6998
imp 6999 89
* 1104 269
s 7001
= 7 7002
imp 7003 89
all 7004
imp 7005 89
* 1 7002
+ 7007 5
= 630 7008
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
imp 7006 7013
imp 7014 89
imp 7000 7015
imp 6985 7016
= 169 5296
imp 7018 89
all 7019
imp 7020 89
* 168 838
s 7022
= 7 7023
imp 7024 89
all 7025
imp 7026 89
* 1 7023
+ 7028 5
= 1607 7029
imp 7030 89
all 7031
imp 7032 89
imp 7033 89
imp 7027 7034
imp 7035 89
imp 7036 646
imp 7021 7037
all 7038
spec 7039 5385 1571
spec 7017 8 7040
= 6981 6
imp 7042 89
all 7043
imp 7044 89
imp 5371 7045
spec 175 5385 1571
spec 7046 1174 7047
mp 1861 7048 1571
mp 6980 7041 7049
* 257 637
s 7051
= 7 7052
imp 7053 89
all 7054
imp 7055 89
* 1 7052
+ 7057 5
= 805 7058
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
imp 7056 7063
imp 7064 89
* 256 637
s 7066
= 169 7067
imp 7068 89
all 7069
imp 7070 89
* 1 7067
+ 7072 17
= 805 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7071 7078
imp 7079 89
= 5188 1949
imp 7081 89
all 7082
imp 7083 89
* 676 805
s 7085
= 780 7086
imp 7087 89
all 7088
imp 7089 89
* 1 7086
+ 7091 112
= 838 7092
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
imp 7090 7097
imp 7098 89
* 882 805
s 7100
= 7 7101
imp 7102 89
all 7103
imp 7104 89
* 1 7101
+ 7106 5
= 838 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7105 7112
imp 7113 89
= 5223 6987
imp 7115 89
all 7116
imp 7117 89
+ 6992 135
= 838 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
imp 7114 7126
imp 7099 7127
imp 7084 7128
= 5242 2034
imp 7130 89
all 7131
imp 7132 89
* 678 838
s 7134
= 169 7135
imp 7136 89
all 7137
imp 7138 89
* 1 7135
+ 7140 17
= 1607 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7139 7146
imp 7147 89
* 964 838
s 7149
= 7 7150
imp 7151 89
all 7152
imp 7153 89
* 1 7150
+ 7155 5
= 1607 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7154 7161
imp 7162 89
* 965 838
s 7164
= 295 7165
imp 7166 89
all 7167
imp 7168 89
* 1 7165
+ 7170 18
= 1607 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7169 7176
imp 7177 89
imp 7163 7178
imp 7148 7179
imp 7133 7180
all 7181
* 256 1607
s 7183
= 169 7184
imp 7185 89
all 7186
imp 7187 89
* 1 7184
+ 7189 17
= 1675 7190
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 7188 7195
imp 7196 89
* 257 1607
s 7198
= 7 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 5
= 1675 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
* 296 1607
s 7213
= 295 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 18
= 1675 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
imp 7212 7227
imp 7197 7228
imp 2166 7229
all 7230
all 7231
spec 7232 17 1571
spec 7182 5 7233
spec 7129 1 7234
mp 1861 7235 1571
= 780 2171
imp 7237 89
all 7238
imp 7239 89
all 7039
s 2162
= 169 7242
imp 7243 89
all 7244
imp 7245 89
* 168 1607
s 7247
= 7 7248
imp 7249 89
all 7250
imp 7251 89
* 1 7248
+ 7253 5
= 1675 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7252 7259
imp 7260 89
imp 7261 814
imp 7246 7262
all 7263
all 7264
= 677 3907
imp 7266 89
all 7267
imp 7268 89
* 676 269
s 7270
= 7 7271
imp 7272 89
all 7273
imp 7274 89
* 1 7271
+ 7276 5
= 630 7277
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 7275 7282
imp 7283 89
= 7 7086
imp 7285 89
all 7286
imp 7287 89
+ 7091 5
= 838 7289
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
imp 7288 7294
imp 7295 89
imp 7284 7296
imp 7269 7297
imp 7265 7298
s 4614
= 169 7300
imp 7301 89
all 7302
imp 7303 89
* 168 1675
s 7305
= 7 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 5
= 1995 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
imp 7319 847
imp 7304 7320
all 7321
all 7322
imp 646 7036
imp 7021 7324
imp 7323 7325
all 7326
* 168 1995
s 7328
= 7 7329
imp 7330 89
all 7331
imp 7332 89
* 1 7329
+ 7334 5
= 2161 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7333 7340
imp 7341 89
imp 7342 7036
imp 629 7343
all 7344
all 7345
imp 814 7261
imp 855 7347
imp 7346 7348
all 7349
all 7350
* 168 2161
s 7352
= 7 7353
imp 7354 89
all 7355
imp 7356 89
* 1 7353
+ 7358 5
= 4544 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7357 7364
imp 7365 89
= 1675 639
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 636 7371
imp 7372 89
imp 7366 7373
imp 629 7374
all 7375
all 7376
= 838 758
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 756 7382
imp 7383 89
imp 7384 7319
imp 855 7385
imp 7377 7386
all 7387
all 7388
all 7389
* 168 4544
s 7391
= 7 7392
imp 7393 89
all 7394
imp 7395 89
v n15
* 1 7392
+ 7398 5
= 7397 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7396 7404
imp 7405 89
imp 7406 646
imp 629 7407
all 7408
all 7409
imp 862 7342
imp 855 7411
imp 7410 7412
all 7413
all 7414
all 7415
all 7416
v n16
= 7418 840
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 837 7423
imp 7424 89
imp 7425 646
imp 629 7426
all 7427
all 7428
= 4544 639
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 636 7434
imp 7435 89
imp 862 7436
imp 855 7437
imp 7429 7438
all 7439
all 7440
all 7441
all 7442
all 7443
spec 871 637 1571
spec 7444 630 7445
spec 7417 127 7446
spec 7390 112 7447
spec 7351 1425 7448
spec 7327 17 7449
spec 7299 5 7450
mp 7241 7451 1571
= 780 257
imp 7453 89
all 7454
imp 7455 89
= 677 882
imp 7457 89
all 7458
imp 7459 89
imp 5371 1600
imp 7460 7461
spec 1909 5385 1910
spec 7462 1425 7463
spec 102 168 1571
mp 7456 7464 7465
mp 2580 7466 1571
mp 7240 7452 7467
mp 278 7468 1571
mp 7080 7236 7469
= 5188 3907
imp 7471 89
all 7472
imp 7473 89
* 882 269
s 7475
= 7 7476
imp 7477 89
all 7478
imp 7479 89
* 1 7476
+ 7481 5
= 630 7482
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
imp 7480 7487
imp 7488 89
imp 7489 7114
imp 7474 7490
imp 7265 7491
spec 7327 168 7449
spec 7492 1 7493
mp 7241 7494 1571
mp 2580 7495 1571
mp 293 7496 1571
mp 7065 7470 7497
mp 6975 7050 7498
intro 7499
= 780 1607
imp 7501 89
all 7502
imp 7503 89
= 5188 6
imp 7505 89
all 7506
imp 7507 89
imp 1600 7508
spec 175 168 1571
spec 7509 838 7510
= 113 1607
imp 7512 89
all 7513
imp 7514 89
imp 4754 89
imp 7516 1600
imp 750 7517
spec 210 17 1571
spec 7518 838 7519
= 780 1857
imp 7521 89
all 7522
imp 7523 89
= 677 6
imp 7525 89
all 7526
imp 7527 89
imp 7528 750
spec 444 17 1571
spec 7529 838 7530
imp 7508 1600
spec 444 168 1571
spec 7532 1174 7533
mp 2580 7534 1571
mp 7524 7531 7535
mp 7515 7520 7536
mp 6960 7537 1571
mp 7504 7511 7538
mp 1861 7500 7539
mp 311 1571 7540
intro 7541
s 4452
+ 7543 1
s 2693
* 7545 269
s 7546
= 7544 7547
imp 7548 89
all 7549
imp 7550 89
* 1 7547
+ 7552 4452
= 630 7553
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
imp 7551 7558
imp 7559 89
subst 2437 17 838 1571 2701
+ 5 17
s 7562
+ 7563 1
s 3907
* 7565 269
s 7566
= 7564 7567
imp 7568 89
all 7569
imp 7570 89
* 1 7567
+ 7572 7562
= 630 7573
imp 7574 89
all 7575
imp 7576 89
imp 7577 89
imp 7571 7578
imp 7579 89
* 1857 127
s 7581
= 169 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 17
= 269 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
= 1921 7582
imp 7596 89
all 7597
imp 7598 89
+ 7587 630
= 269 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7599 7605
imp 7606 89
* 1949 269
s 7608
= 2121 7609
imp 7610 89
all 7611
imp 7612 89
* 1 7609
+ 7614 637
= 630 7615
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 7613 7620
imp 7621 89
= 7 7609
imp 7623 89
all 7624
imp 7625 89
+ 7614 5
= 630 7627
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7626 7632
imp 7633 89
imp 7634 4451
imp 7622 7635
* 2034 630
s 7637
= 169 7638
imp 7639 89
all 7640
imp 7641 89
* 1 7638
+ 7643 17
= 637 7644
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
imp 7642 7649
imp 7650 89
= 7 7638
imp 7652 89
all 7653
imp 7654 89
+ 7643 5
= 637 7656
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 7655 7661
imp 7662 89
imp 7663 104
imp 7651 7664
all 7665
= 7 7067
imp 7667 89
all 7668
imp 7669 89
+ 7072 5
= 805 7671
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
imp 7670 7676
imp 7677 89
imp 7678 104
imp 7080 7679
all 7680
all 7681
= 838 271
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 268 7687
imp 7688 89
= 838 732
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 731 7694
imp 7695 89
imp 7696 104
imp 7689 7697
all 7698
all 7699
all 7700
spec 745 127 1571
spec 7701 112 7702
spec 7682 838 7703
spec 7666 269 7704
spec 7636 5 7705
* 1857 637
s 7707
= 1921 7708
imp 7709 89
all 7710
imp 7711 89
* 1 7708
+ 7713 630
= 805 7714
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
imp 7712 7719
imp 7720 89
= 5403 2171
imp 7722 89
all 7723
imp 7724 89
= 5437 3907
imp 7726 89
all 7727
imp 7728 89
* 1949 805
s 7730
= 7 7731
imp 7732 89
all 7733
imp 7734 89
* 1 7731
+ 7736 5
= 838 7737
imp 7738 89
all 7739
imp 7740 89
imp 7741 89
imp 7735 7742
imp 7743 89
imp 7744 7634
imp 7729 7745
spec 7039 838 1571
spec 7746 269 7747
= 5437 1949
imp 7749 89
all 7750
imp 7751 89
imp 5445 5445
imp 7752 7753
+ 2034 1
= 7755 17
imp 7756 89
all 7757
imp 7758 89
= 7755 5
imp 7760 89
all 7761
imp 7762 89
imp 108 7763
imp 7759 7764
all 7765
spec 125 1174 1571
spec 7766 1174 7767
spec 7754 1425 7768
spec 92 1174 1571
mp 5434 7769 7770
spec 102 1174 1571
mp 7725 7771 7772
mp 7725 7748 7773
mp 7721 7774 1571
mp 7607 7706 7775
* 6 269
s 7777
= 780 7778
imp 7779 89
all 7780
imp 7781 89
* 1 7778
+ 7783 112
= 630 7784
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 7782 7789
imp 7790 89
subst 7791 17 838 1571 1571
mp 7595 7776 7792
+ 637 5
s 7794
+ 7795 1
= 7796 7567
imp 7797 89
all 7798
imp 7799 89
+ 7572 7794
= 630 7801
imp 7802 89
all 7803
imp 7804 89
imp 7805 89
imp 7800 7806
imp 7807 89
* 2171 127
s 7809
= 7 7810
imp 7811 89
all 7812
imp 7813 89
* 1 7810
+ 7815 5
= 269 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 7814 7821
imp 7822 89
= 5390 7810
imp 7824 89
all 7825
imp 7826 89
+ 7815 838
= 269 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 7827 7833
imp 7834 89
* 3907 269
s 7836
= 5403 7837
imp 7838 89
all 7839
imp 7840 89
* 1 7837
+ 7842 1607
= 630 7843
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
imp 7841 7848
imp 7849 89
= 7 7837
imp 7851 89
all 7852
imp 7853 89
+ 7842 5
= 630 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7854 7860
imp 7861 89
= 838 1
imp 7862 7863
imp 7850 7864
* 5296 630
s 7866
= 169 7867
imp 7868 89
all 7869
imp 7870 89
* 1 7867
+ 7872 17
= 637 7873
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
imp 7871 7878
imp 7879 89
= 7 7867
imp 7881 89
all 7882
imp 7883 89
+ 7872 5
= 637 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7884 7890
imp 7891 89
imp 7892 104
imp 7880 7893
all 7894
spec 7682 1174 7703
spec 7895 805 7896
spec 7865 1 7897
* 2171 637
s 7899
= 5390 7900
imp 7901 89
all 7902
imp 7903 89
* 1 7900
+ 7905 838
= 805 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7904 7911
imp 7912 89
+ 2171 1
= 7914 2171
imp 7915 89
all 7916
imp 7917 89
+ 3907 1
= 7919 3907
imp 7920 89
all 7921
imp 7922 89
* 3907 805
s 7924
= 7 7925
imp 7926 89
all 7927
imp 7928 89
* 1 7925
+ 7930 5
= 838 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7929 7936
imp 7937 89
imp 7938 7862
imp 7923 7939
spec 7039 1174 1571
spec 7940 805 7941
spec 92 1425 1571
mp 7918 7942 7943
mp 7913 7944 1571
mp 7835 7898 7945
* 2693 269
s 7947
= 169 7948
imp 7949 89
all 7950
imp 7951 89
* 1 7948
+ 7953 17
= 630 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7952 7959
imp 7960 89
subst 7961 17 838 1571 1571
mp 7823 7946 7962
subst 7808 805 1 7963 1571
subst 7580 269 5 7793 7964
subst 7560 838 17 7561 7965
mp 311 1571 7966
intro 7967
mp 6960 7542 7968
intro 7969
dne 7970
intro 7971
intro 7972
intro 7973
gen 7974
gen 7975
gen 7976
mp 2584 1571 7977
mp 6256 7978 1571
intro 7979
mp 6259 6958 7980
intro 7981
mp 6262 6904 7982
intro 7983
mp 6265 6858 7984
intro 7985
mp 6856 6857 7986
intro 7987
intro 7988
mp 6671 1571 1571
intro 7990
intro 7991
mp 6673 1571 7992
intro 7993
dne 7994
mp 6671 7989 7995
intro 7996
mp 6256 1571 1571
intro 7998
intro 7999
mp 6673 1571 8000
intro 8001
dne 8002
mp 6256 7997 8003
intro 8004
mp 6674 8005 1571
mp 6803 1571 8006
intro 8007
gen 8008
mp 6676 1571 8009
intro 8010
dne 8011
mp 6765 1571 8012
intro 8013
gen 8014
mp 6679 6735 8015
intro 8016
dne 8017
mp 6271 6663 8018
intro 8019
mp 6274 6314 8020
intro 8021
mp 6313 1571 8022
intro 8023
gen 8024
mp 4905 4919 8025
intro 8026
dne 8027
intro 8028
mp 897 1571 1571
intro 8030
intro 8031
mp 899 1571 8032
intro 8033
dne 8034
mp 897 8029 8035
intro 8036
mp 881 1571 1571
intro 8038
intro 8039
mp 899 1571 8040
intro 8041
dne 8042
mp 881 8037 8043
intro 8044
mp 900 1571 1571
intro 8046
intro 8047
mp 902 1571 8048
intro 8049
dne 8050
mp 900 8045 8051
intro 8052
mp 902 1571 5837
intro 8054
dne 8055
mp 255 8053 8056
intro 8057
mp 903 1571 1571
intro 8059
intro 8060
mp 905 1571 8061
intro 8062
dne 8063
mp 903 8058 8064
intro 8065
mp 905 1571 5853
intro 8067
dne 8068
mp 238 8066 8069
intro 8070
mp 906 8071 1571
mp 6277 1571 8072
intro 8073
gen 8074
mp 908 1571 8075
intro 8076
dne 8077
mp 6241 1571 8078
intro 8079
gen 8080
mp 911 1571 8081
intro 8082
dne 8083
intro 8084
gen 8085
gen 8086
mp 1004 6208 8087
intro 8088
imp 7678 89
all 8090
imp 847 89
all 8092
imp 8093 89
= 1607 395
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 384 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
all 8104
spec 412 630 1571
spec 8105 269 8106
spec 8094 5 8107
= 7 517
imp 8109 89
all 8110
imp 8111 89
+ 6409 5
= 630 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8112 8118
imp 8119 89
= 169 6470
imp 8121 89
all 8122
imp 8123 89
+ 6475 17
= 637 8125
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 8124 8130
imp 8131 89
= 7 6470
imp 8133 89
all 8134
imp 8135 89
+ 6475 5
= 637 8137
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
imp 8136 8142
imp 8143 89
imp 8144 104
imp 8132 8145
= 7 6522
imp 8147 89
all 8148
imp 8149 89
+ 6527 5
= 805 8151
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
imp 8150 8156
imp 8157 89
imp 8158 104
imp 6535 8159
all 8160
= 7 6571
imp 8162 89
all 8163
imp 8164 89
+ 6576 5
= 838 8166
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
imp 8173 104
imp 6584 8174
all 8175
all 8176
= 1607 271
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 268 8182
imp 8183 89
= 1607 732
imp 8185 89
all 8186
imp 8187 89
imp 8188 89
imp 731 8189
imp 8190 89
imp 8191 104
imp 8184 8192
all 8193
all 8194
all 8195
spec 745 269 1571
spec 8196 127 8197
spec 8177 17 8198
spec 8161 1 8199
spec 8146 5 8200
= 780 127
imp 8202 89
all 8203
imp 8204 89
= 677 269
imp 8206 89
all 8207
imp 8208 89
imp 7296 8144
imp 8209 8210
imp 7036 814
imp 798 8212
all 8213
spec 8214 17 1571
spec 8211 1 8215
mp 8205 8216 1571
mp 7678 8217 1571
mp 8120 8201 8218
mp 6417 8219 1571
subst 7296 1 5 8220 1571
mp 7080 1571 8221
intro 8222
gen 8223
mp 8091 8108 8224
intro 8225
dne 8226
intro 8227
intro 8228
intro 8229
gen 8230
gen 8231
gen 8232
gen 8233
gen 8234
gen 8235
gen 8236
mp 872 8089 8237
intro 8238
imp 501 460
imp 421 8240
all 8241
+ 269 17
+ 8243 1
= 8244 5
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
imp 8242 8249
imp 8250 89
imp 8251 89
imp 421 8252
imp 8253 89
imp 8254 89
all 8255
+ 4008 1
= 8257 5
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 463 8262
imp 8263 89
imp 8264 89
imp 421 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
spec 473 113 1571
spec 8270 5 8271
= 169 637
imp 8273 89
all 8274
imp 8275 89
imp 8276 6696
all 8277
all 8278
imp 8279 89
imp 1241 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 814 765
imp 798 8289
all 8290
all 8291
imp 8292 89
all 8293
= 8 269
imp 8295 89
all 8296
imp 8297 89
imp 8298 460
imp 421 8299
all 8300
imp 847 765
imp 8276 8302
all 8303
all 8304
imp 8305 89
all 8306
imp 8307 89
imp 3392 8308
imp 8301 8309
imp 421 8310
+ 637 1
= 8312 5
imp 8313 89
all 8314
imp 8315 89
imp 7036 765
imp 629 8317
all 8318
all 8319
imp 8320 89
all 8321
imp 8322 89
imp 8316 8323
imp 463 8324
imp 421 8325
all 8326
= 6623 5
imp 8328 89
all 8329
imp 8330 89
imp 7373 765
imp 629 8332
all 8333
all 8334
imp 8335 89
all 8336
imp 8337 89
imp 8331 8338
imp 463 8339
imp 421 8340
all 8341
all 8342
spec 778 127 1571
spec 8343 112 8344
spec 8327 17 8345
spec 8311 1 8346
mp 421 8347 1571
mp 8242 8348 1571
= 1760 8243
imp 8350 89
all 8351
imp 8352 89
= 1823 4008
imp 8354 89
all 8355
imp 8356 89
imp 8261 3392
imp 8357 8358
= 8312 17
imp 8360 89
all 8361
imp 8362 89
imp 108 8316
imp 8363 8364
all 8365
spec 125 127 1571
spec 8366 2951 8367
spec 8359 1 8368
= 2951 2951
spec 8351 5 1571
refl 2951
law 8372
mp 8370 8371 8373
intro 8374
mp 8353 8369 8375
mp 8248 8376 1571
mp 2387 8349 8377
= 169 805
imp 8379 89
all 8380
imp 8381 89
imp 7036 402
imp 8382 8383
all 8384
all 8385
imp 8386 89
imp 1382 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
* 678 112
s 8396
= 677 8397
imp 8398 89
all 8399
imp 8400 89
* 1 8397
+ 8402 127
= 5 8403
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 8401 8408
imp 8409 89
= 7 514
imp 8411 89
all 8412
imp 8413 89
* 1 514
+ 8415 5
= 127 8416
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 8414 8421
imp 8422 89
= 112 8416
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 8414 8428
imp 8429 89
imp 8423 8430
imp 8276 8431
all 8432
all 8433
imp 8434 89
imp 8410 8435
imp 8436 89
imp 8437 89
all 8438
imp 8298 549
imp 421 8440
all 8441
= 8 630
imp 8443 89
all 8444
imp 8445 89
imp 8446 615
imp 421 8447
all 8448
* 1143 127
s 8450
= 169 8451
imp 8452 89
all 8453
imp 8454 89
* 1 8451
+ 8456 17
= 5 8457
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 8455 8462
imp 8463 89
= 269 639
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 636 8469
imp 8470 89
imp 8471 653
imp 8382 8472
all 8473
all 8474
imp 8475 89
imp 8464 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 456 8481
imp 8449 8482
imp 611 8483
imp 456 505
imp 421 8485
all 8486
= 5 6410
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 6408 8492
imp 8493 89
= 630 807
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
imp 804 8499
imp 8500 89
= 112 807
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 804 8506
imp 8507 89
imp 8501 8508
imp 629 8509
all 8510
all 8511
imp 8512 89
imp 8494 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 501 8518
imp 8487 8519
imp 497 8520
all 8521
spec 669 1 1571
spec 668 5 8523
spec 8522 112 8524
spec 8484 17 8525
mp 417 8526 1571
mp 8442 8527 1571
= 8257 17
imp 8529 89
all 8530
imp 8531 89
= 113 4008
imp 8533 89
all 8534
imp 8535 89
+ 637 127
= 128 8537
imp 8538 89
all 8539
imp 8540 89
+ 8537 1
= 8542 5
imp 8543 89
all 8544
imp 8545 89
imp 8546 750
imp 8541 8547
all 3384
spec 125 17 1571
spec 8549 8243 8550
spec 8548 5 8551
= 2350 8243
spec 8534 269 1571
spec 3735 269 3736
mp 8553 8554 8555
intro 8556
mp 8536 8552 8557
mp 8532 8558 1571
mp 117 8528 8559
= 169 838
imp 8561 89
all 8562
imp 8563 89
imp 7261 402
imp 8564 8565
all 8566
all 8567
imp 8568 89
imp 3992 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
spec 8575 1 1571
imp 847 8430
imp 8276 8579
all 8580
all 8581
imp 8582 89
imp 8410 8583
imp 8584 89
spec 8390 17 1571
mp 8410 1571 1571
= 780 805
imp 8588 89
all 8589
imp 8590 89
= 269 5643
imp 8592 89
all 8593
imp 8594 89
imp 8595 89
imp 5642 8596
imp 8597 89
= 127 5643
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 5642 8603
imp 8604 89
imp 8598 8605
imp 8591 8606
= 269 807
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 804 8612
imp 8613 89
imp 8501 8614
imp 8564 8615
all 8616
spec 8617 5 1571
spec 8607 1 8618
mp 8276 8619 1571
= 7 5302
imp 8621 89
all 8622
imp 8623 89
+ 5307 5
= 1607 8625
imp 8626 89
all 8627
imp 8628 89
imp 8629 89
imp 8624 8630
imp 8631 89
imp 8632 8598
imp 8591 8633
imp 7261 8501
imp 8564 8635
all 8636
spec 8637 5 1571
spec 8634 1 8638
mp 8276 8639 1571
mp 847 8640 1571
mp 8423 8620 8641
intro 8642
intro 8643
gen 8644
gen 8645
mp 8582 8587 8646
intro 8647
mp 8585 8586 8648
intro 8649
mp 8392 8578 8650
intro 8651
intro 8652
mp 8434 1571 1571
intro 8654
intro 8655
mp 8436 1571 8656
intro 8657
dne 8658
mp 8434 8653 8659
intro 8660
intro 8587
intro 8662
mp 8436 1571 8663
intro 8664
dne 8665
mp 8410 8661 8666
intro 8667
mp 8437 8668 1571
mp 8577 1571 8669
intro 8670
gen 8671
mp 8439 8560 8672
intro 8673
dne 8674
mp 8395 1571 8675
intro 8676
gen 8677
mp 8294 8378 8678
intro 8679
dne 8680
intro 8681
mp 8248 1571 1571
intro 8683
intro 8684
mp 8250 1571 8685
intro 8686
dne 8687
mp 8248 8682 8688
intro 8689
mp 8242 1571 1571
intro 8691
intro 8692
mp 8250 1571 8693
intro 8694
dne 8695
mp 8242 8690 8696
intro 8697
mp 8251 1571 1571
intro 8699
intro 8700
mp 8253 1571 8701
intro 8702
dne 8703
mp 8251 8698 8704
intro 8705
mp 421 1571 1571
intro 8707
intro 8708
mp 8253 1571 8709
intro 8710
dne 8711
mp 421 8706 8712
intro 8713
mp 8254 8714 1571
mp 8288 1571 8715
intro 8716
gen 8717
mp 8256 8272 8718
intro 8719
dne 8720
gen 8721
gen 8722
gen 8723
gen 8724
mp 831 8239 8725
intro 8726
= 169 127
imp 8728 89
all 8729
imp 8730 89
imp 814 8430
imp 8731 8732
all 8733
all 8734
imp 8735 89
all 8736
imp 8737 89
imp 456 8738
all 8739
= 25 17
imp 8741 89
all 8742
imp 8743 89
spec 8739 5 1571
spec 92 5 1571
mp 8744 8745 8746
intro 8747
= 169 676
imp 8749 89
all 8750
imp 8751 89
imp 8752 8732
all 8753
all 8754
imp 8755 89
all 8756
imp 8757 89
imp 556 8758
imp 8739 8759
all 8760
= 2 17
imp 8762 89
all 8763
imp 8764 89
= 169 0
imp 8766 89
all 8767
imp 8768 89
imp 8769 766
all 8770
all 8771
imp 8772 89
all 8773
imp 8774 89
imp 8765 8775
ind 8739
= 630 8416
imp 8778 89
all 8779
imp 8780 89
imp 8781 89
imp 8414 8782
imp 8783 89
= 0 395
imp 8785 89
all 8786
imp 8787 89
imp 8788 89
imp 384 8789
imp 8790 89
imp 8784 8791
imp 8769 8792
all 8793
all 8794
spec 8773 0 1571
= 780 0
imp 8797 89
all 8798
imp 8799 89
imp 97 1590
imp 8800 8801
spec 1603 0 1604
spec 8802 5 8803
mp 8769 8804 1571
spec 97 5 1571
mp 8765 8805 8806
mp 1581 1582 8807
intro 8808
dne 8809
intro 8810
intro 8811
gen 8812
gen 8813
mp 8795 8796 8814
intro 8815
intro 8816
mp 8776 8777 8817
mp 456 1571 1571
= 169 678
imp 8820 89
all 8821
imp 8822 89
imp 847 653
imp 8823 8824
all 8825
all 8826
imp 8827 89
all 8828
imp 8829 89
imp 5650 89
all 8831
imp 814 89
all 8833
imp 8834 89
= 838 395
imp 8836 89
all 8837
imp 8838 89
imp 8839 89
imp 384 8840
imp 8841 89
imp 8842 89
all 8843
imp 8844 89
all 8845
spec 412 269 1571
spec 8846 127 8847
spec 8835 5 8848
= 169 1143
imp 8850 89
all 8851
imp 8852 89
imp 7036 8508
imp 8853 8854
all 8855
all 8856
imp 8857 89
all 8858
imp 8859 89
= 169 7271
imp 8861 89
all 8862
imp 8863 89
+ 7276 17
= 5 8865
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
imp 8864 8870
imp 8871 89
imp 8614 8508
imp 798 8873
all 8874
all 8875
imp 8876 89
imp 8872 8877
imp 8878 89
imp 8879 89
all 8880
= 223 269
imp 8882 89
all 8883
imp 8884 89
= 59 630
imp 8886 89
all 8887
imp 8888 89
imp 8298 8889
imp 421 8890
all 8891
* 678 630
s 8893
= 169 8894
imp 8895 89
all 8896
imp 8897 89
* 1 8894
+ 8899 17
= 5 8900
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
imp 8898 8905
imp 8906 89
= 630 840
imp 8908 89
all 8909
imp 8910 89
imp 8911 89
imp 837 8912
imp 8913 89
= 112 840
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
imp 837 8919
imp 8920 89
imp 8914 8921
imp 8276 8922
all 8923
all 8924
imp 8925 89
imp 8907 8926
imp 8927 89
imp 8928 89
all 8929
imp 8930 89
imp 8298 8931
imp 8892 8932
imp 8885 8933
= 223 630
imp 8935 89
all 8936
imp 8937 89
= 59 637
imp 8939 89
all 8940
imp 8941 89
imp 456 8942
imp 421 8943
all 8944
= 5 7073
imp 8946 89
all 8947
imp 8948 89
imp 8949 89
imp 7071 8950
imp 8951 89
= 637 7029
imp 8953 89
all 8954
imp 8955 89
imp 8956 89
imp 7027 8957
imp 8958 89
= 112 7029
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
imp 7027 8964
imp 8965 89
imp 8959 8966
imp 629 8967
all 8968
all 8969
imp 8970 89
imp 8952 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8446 8976
imp 8945 8977
imp 8938 8978
all 8979
= 805 639
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 636 8985
imp 8986 89
imp 8987 653
imp 629 8988
all 8989
all 8990
imp 8991 89
imp 625 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 456 8997
imp 618 8998
imp 611 8999
all 9000
all 9001
spec 669 5 1571
spec 9002 112 9003
spec 8980 17 9004
spec 8934 1 9005
mp 497 9006 1571
= 8 637
imp 9008 89
all 9009
imp 9010 89
imp 9011 8889
imp 421 9012
spec 9013 1 1571
mp 421 9014 1571
= 128 630
imp 9016 89
all 9017
imp 9018 89
= 25 269
imp 9020 89
all 9021
imp 9022 89
imp 2387 108
imp 9023 9024
spec 125 1 1571
spec 124 112 9026
spec 9025 269 9027
mp 501 9028 1571
mp 9019 9029 1571
mp 8446 9015 9030
intro 9031
intro 9032
gen 9033
mp 508 9007 9034
= 8312 127
imp 9036 89
all 9037
imp 9038 89
= 25 805
imp 9040 89
all 9041
imp 9042 89
imp 8331 108
imp 9043 9044
spec 124 630 9026
spec 9045 112 9046
= 7 5194
imp 9048 89
all 9049
imp 9050 89
+ 5199 5
= 805 9052
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 9051 9057
imp 9058 89
= 8 805
imp 9060 89
all 9061
imp 9062 89
imp 9059 9063
= 8 838
imp 9065 89
all 9066
imp 9067 89
imp 847 9068
all 9069
= 8 1607
imp 9071 89
all 9072
imp 9073 89
imp 8101 9074
all 9075
all 9076
spec 674 630 1571
spec 9077 269 9078
spec 9070 17 9079
spec 9064 1 9080
mp 5650 9081 1571
mp 9011 9047 9082
mp 9039 9083 1571
mp 501 9035 9084
= 169 873
imp 9086 89
all 9087
imp 9088 89
imp 7261 8921
imp 9089 9090
all 9091
all 9092
imp 9093 89
all 9094
imp 9095 89
spec 9094 1 1571
= 5 269
imp 9098 89
= 780 637
imp 9100 89
all 9101
imp 9102 89
= 630 8166
imp 9104 89
all 9105
imp 9106 89
imp 9107 89
imp 8165 9108
imp 9109 89
= 127 8166
imp 9111 89
all 9112
imp 9113 89
imp 9114 89
imp 8165 9115
imp 9116 89
imp 9110 9117
imp 9103 9118
= 269 7029
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
imp 7027 9124
imp 9125 89
imp 8959 9126
imp 8382 9127
all 9128
spec 9129 5 1571
spec 9119 1 9130
mp 798 9131 1571
= 7 7184
imp 9133 89
all 9134
imp 9135 89
+ 7189 5
= 1675 9137
imp 9138 89
all 9139
imp 9140 89
imp 9141 89
imp 9136 9142
imp 9143 89
imp 9144 9110
imp 9103 9145
imp 7319 8959
imp 8382 9147
all 9148
spec 9149 5 1571
spec 9146 1 9150
mp 798 9151 1571
mp 7036 9152 1571
mp 8614 9132 9153
intro 9154
= 25 630
imp 9156 89
all 9157
imp 9158 89
imp 3282 89
imp 9160 1590
imp 121 9161
spec 210 5 1571
spec 9162 269 9163
= 780 6
imp 9165 89
all 9166
imp 9167 89
imp 9168 121
spec 444 5 1571
spec 9169 269 9170
mp 8853 9171 1571
mp 9159 9164 9172
mp 9099 9173 1571
mp 798 9155 9174
mp 8508 1571 9175
intro 9176
* 6 805
s 9178
= 169 9179
imp 9180 89
all 9181
imp 9182 89
* 1 9179
+ 9184 17
= 127 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9183 9190
imp 9191 89
subst 3800 5 269 1571 3832
* 1143 838
s 9194
= 7 9195
imp 9196 89
all 9197
imp 9198 89
* 1 9195
+ 9200 5
= 1607 9201
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9199 9206
imp 9207 89
* 873 805
s 9209
= 7 9210
imp 9211 89
all 9212
imp 9213 89
* 1 9210
+ 9215 5
= 127 9216
imp 9217 89
all 9218
imp 9219 89
imp 9220 89
imp 9214 9221
imp 9222 89
= 677 9195
imp 9224 89
all 9225
imp 9226 89
+ 9200 127
= 1607 9228
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
imp 9227 9233
imp 9234 89
* 873 1607
s 9236
= 1370 9237
imp 9238 89
all 9239
imp 9240 89
* 1 9237
+ 9242 269
= 1675 9243
imp 9244 89
all 9245
imp 9246 89
imp 9247 89
imp 9241 9248
imp 9249 89
= 7 9237
imp 9251 89
all 9252
imp 9253 89
+ 9242 5
= 1675 9255
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
imp 9254 9260
imp 9261 89
imp 9262 4541
imp 9250 9263
* 951 1675
s 9265
= 169 9266
imp 9267 89
all 9268
imp 9269 89
* 1 9266
+ 9271 17
= 1995 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9270 9277
imp 9278 89
= 7 9266
imp 9280 89
all 9281
imp 9282 89
+ 9271 5
= 1995 9284
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 9283 9289
imp 9290 89
imp 9291 104
imp 9279 9292
all 9293
* 256 1995
s 9295
= 169 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 17
= 2161 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
= 7 9296
imp 9310 89
all 9311
imp 9312 89
+ 9301 5
= 2161 9314
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 9313 9319
imp 9320 89
imp 9321 104
imp 9309 9322
all 9323
all 9324
= 4544 271
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 268 9330
imp 9331 89
= 4544 732
imp 9333 89
all 9334
imp 9335 89
imp 9336 89
imp 731 9337
imp 9338 89
imp 9339 104
imp 9332 9340
all 9341
all 9342
all 9343
spec 745 838 1571
spec 9344 805 9345
spec 9325 269 9346
spec 9294 112 9347
spec 9264 1 9348
mp 9235 9349 1571
mp 9208 9350 1571
subst 9223 112 1 9351 1571
intro 9352
* 6 1607
s 9354
= 169 9355
imp 9356 89
all 9357
imp 9358 89
* 1 9355
+ 9360 17
= 1675 9361
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 9359 9366
imp 9367 89
= 1 630
refl 269
law 9370
subst 9369 269 5 9193 9371
subst 9368 5 269 9372 1571
mp 9208 9353 9373
subst 9192 269 5 9193 9374
mp 8508 1571 9375
intro 9376
mp 9099 9177 9377
intro 9378
dne 9379
intro 9380
intro 9381
gen 9382
gen 9383
mp 8857 9097 9384
intro 9385
intro 9386
mp 8876 1571 1571
intro 9388
intro 9389
mp 8878 1571 9390
intro 9391
dne 9392
mp 8876 9387 9393
intro 9394
mp 8872 1571 1571
intro 9396
intro 9397
mp 8878 1571 9398
intro 9399
dne 9400
mp 8872 9395 9401
intro 9402
mp 8879 9403 1571
mp 9096 1571 9404
intro 9405
gen 9406
mp 8881 9085 9407
intro 9408
dne 9409
mp 8860 1571 9410
intro 9411
gen 9412
mp 8832 8849 9413
intro 9414
dne 9415
mp 8830 1571 9416
intro 9417
gen 9418
mp 8737 8819 9419
intro 9420
dne 9421
intro 9422
= 25 168
imp 9424 89
all 9425
imp 9426 89
imp 186 108
imp 9427 9428
spec 124 193 9026
spec 9429 17 9430
spec 102 1 1571
mp 102 9431 9432
mp 556 9433 1571
mp 456 9423 9434
intro 9435
intro 9436
gen 9437
mp 8761 8818 9438
mp 8740 8748 9439
intro 9440
intro 9441
intro 9442
gen 9443
gen 9444
gen 9445
gen 9446
mp 779 8727 9447
intro 9448
+ 588 5
= 9450 269
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 731 9455
imp 9456 89
+ 588 17
= 9458 269
imp 9459 89
all 9460
imp 9461 89
imp 9462 89
imp 268 9463
imp 9464 89
= 780 7271
imp 9466 89
all 9467
imp 9468 89
* 7271 1
+ 9470 112
= 9471 630
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 9469 9476
imp 9477 89
+ 9470 5
= 9479 630
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
imp 7275 9484
imp 9485 89
imp 9486 3282
imp 9478 9487
* 8894 1
+ 9489 17
= 9490 637
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 8898 9495
imp 9496 89
= 7 8894
imp 9498 89
all 9499
imp 9500 89
+ 9489 5
= 9502 637
imp 9503 89
all 9504
imp 9505 89
imp 9506 89
imp 9501 9507
imp 9508 89
imp 9509 104
imp 9497 9510
all 9511
= 702 805
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 701 9517
imp 9518 89
= 366 805
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 364 9524
imp 9525 89
imp 9526 104
imp 9519 9527
all 9528
all 9529
spec 721 127 1571
spec 9530 379 9531
spec 9512 5 9532
spec 9488 1 9533
imp 7284 9486
* 632 1
+ 9536 5
= 9537 637
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 636 9542
imp 9543 89
imp 646 9544
all 9545
= 805 395
imp 9547 89
all 9548
imp 9549 89
imp 9550 89
imp 384 9551
imp 9552 89
= 386 805
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 384 9558
imp 9559 89
imp 9553 9560
all 9561
all 9562
spec 726 127 1571
spec 9563 112 9564
spec 9546 17 9565
spec 9535 5 9566
mp 278 9567 1571
mp 9465 9534 9568
spec 9535 1 9566
mp 739 9570 1571
mp 9457 9569 9571
intro 9572
intro 9573
gen 9574
gen 9575
gen 9576
gen 9577
gen 9578
mp 746 9449 9579
intro 9580
mp 384 1571 1571
intro 9582
intro 9583
mp 401 1571 9584
intro 9585
dne 9586
mp 384 1571 9587
mp 399 1571 1571
intro 9589
intro 9590
mp 401 1571 9591
intro 9592
dne 9593
spec 9460 1 1571
* 264 5
+ 9596 17
= 9597 1
subst 4454 127 395 1571 4456
= 9597 42
= 588 270
spec 66 380 1571
spec 9601 1 9602
refl 386
law 9604
subst 9600 385 394 9603 9605
subst 9598 395 127 9599 9606
mp 387 9595 9607
intro 9608
mp 9462 1571 9609
intro 9610
gen 9611
mp 398 9594 9612
intro 9613
dne 9614
mp 390 9588 9615
intro 9616
intro 9617
gen 9618
gen 9619
gen 9620
gen 9621
mp 727 9581 9622
intro 9623
imp 688 89
all 9625
+ 683 17
= 684 9627
= 2305 2376
imp 9629 4449
= 3667 13
= 269 5
imp 9631 9632
all 9633
spec 46 112 1571
spec 9634 17 9635
spec 9630 683 9636
+ 4889 127
= 9638 1
* 678 1
+ 9640 112
+ 4889 112
= 9641 9642
imp 456 3282
imp 121 9644
spec 214 5 1571
spec 9645 1 9646
= 780 678
imp 9648 89
all 9649
imp 9650 89
= 677 1143
imp 9652 89
all 9653
imp 9654 89
+ 921 112
= 9656 630
+ 9640 127
= 9658 630
imp 9659 204
imp 9657 9660
imp 9655 9661
= 1370 873
imp 9663 89
all 9664
imp 9665 89
+ 1144 127
= 9667 637
* 1143 1
+ 9669 269
= 9670 637
imp 9671 204
imp 9668 9672
imp 9666 9673
all 9674
= 1921 951
imp 9676 89
all 9677
imp 9678 89
+ 1616 269
= 9680 805
* 873 1
+ 9682 17
= 9683 805
imp 9684 204
imp 9681 9685
imp 9679 9686
all 9687
all 9688
= 677 1174
imp 9690 89
all 9691
imp 9692 89
+ 1684 112
= 9694 838
* 951 1
+ 9696 17
= 9697 838
imp 9698 204
imp 9695 9699
imp 9693 9700
all 9701
all 9702
all 9703
= 684 1607
= 687 1607
imp 9706 204
imp 9705 9707
imp 682 9708
all 9709
all 9710
all 9711
all 9712
spec 696 269 1571
spec 9713 127 9714
spec 9704 17 9715
spec 9689 112 9716
spec 9675 1 9717
spec 9662 5 9718
mp 9651 9719 1571
mp 688 9720 1571
mp 685 9721 1571
mp 108 9647 9722
= 1370 1143
imp 9724 89
all 9725
imp 9726 89
= 9638 630
= 9641 630
imp 9729 456
imp 9728 9730
imp 9727 9731
= 1921 873
imp 9733 89
all 9734
imp 9735 89
+ 1144 269
= 9737 637
+ 9669 127
= 9739 637
imp 9740 204
imp 9738 9741
imp 9736 9742
all 9743
= 2121 951
imp 9745 89
all 9746
imp 9747 89
+ 1616 630
= 9749 805
imp 9750 9685
imp 9748 9751
all 9752
all 9753
spec 9704 112 9715
spec 9754 17 9755
spec 9744 5 9756
spec 9732 1 9757
mp 682 9758 1571
mp 685 9759 1571
mp 688 9760 1571
mp 204 9723 9761
subst 3800 5 1 9762 3832
subst 2819 1 5 9763 2823
refl 9627
law 9765
subst 9643 5 1 9764 9766
= 1 9656
refl 687
law 9769
subst 9768 687 269 1571 9770
subst 4451 687 9627 9767 9771
subst 9639 269 9627 9772 1571
mp 9628 9637 9773
mp 4329 1571 9774
intro 9775
gen 9776
mp 9626 1571 9777
intro 9778
dne 9779
mp 37 1571 9780
intro 9781
gen 9782
mp 705 1571 9783
intro 9784
dne 9785
intro 9786
mp 713 1571 1571
intro 9788
intro 9789
mp 715 1571 9790
intro 9791
dne 9792
mp 713 9787 9793
intro 9794
mp 364 1571 1571
intro 9796
intro 9797
mp 715 1571 9798
intro 9799
dne 9800
mp 364 9795 9801
intro 9802
mp 716 9803 1571
intro 9804
mp 706 1571 1571
intro 9806
intro 9807
mp 708 1571 9808
intro 9809
dne 9810
mp 706 9805 9811
intro 9812
mp 701 1571 1571
intro 9814
intro 9815
mp 708 1571 9816
intro 9817
dne 9818
mp 701 9813 9819
intro 9820
mp 709 9821 1571
intro 9822
intro 9823
gen 9824
gen 9825
gen 9826
gen 9827
mp 722 9624 9828
intro 9829
s 9638
+ 9831 1
= 9832 9638
imp 9833 89
all 9834
imp 9835 89
spec 181 684 1571
+ 9656 1
= 9838 9638
imp 9839 89
all 9840
imp 9841 89
= 9832 9656
imp 9843 89
all 9844
imp 9845 89
+ 5161 269
s 9847
+ 9848 1
* 1143 17
+ 9850 127
= 9849 9851
imp 9852 89
all 9853
imp 9854 89
+ 9851 1
= 9856 5
imp 9857 89
all 9858
imp 9859 89
= 9849 5
imp 9861 89
all 9862
imp 9863 89
imp 9860 9864
imp 9855 9865
+ 5683 630
s 9867
+ 9868 1
= 9869 17
imp 9870 89
all 9871
imp 9872 89
= 9869 5
imp 9874 89
all 9875
imp 9876 89
imp 108 9877
imp 9873 9878
all 9879
s 684
spec 125 9881 1571
spec 9880 687 9882
spec 9866 684 9883
+ 4889 678
+ 9885 1
= 9886 9656
imp 9887 89
all 9888
imp 9889 89
= 9832 9885
imp 9891 89
all 9892
imp 9893 89
+ 5161 1143
= 9849 9895
imp 9896 89
all 9897
imp 9898 89
+ 9895 1
= 9900 5
imp 9901 89
all 9902
imp 9903 89
imp 9904 9864
imp 9899 9905
+ 683 676
spec 9880 9907 9882
spec 9906 687 9908
+ 4889 676
+ 9910 1
= 9911 9885
imp 9912 89
all 9913
imp 9914 89
= 9832 9910
imp 9916 89
all 9917
imp 9918 89
+ 5161 678
= 9849 9920
imp 9921 89
all 9922
imp 9923 89
+ 9920 1
= 9925 5
imp 9926 89
all 9927
imp 9928 89
imp 9929 9864
imp 9924 9930
+ 683 256
spec 9880 9932 9882
spec 9931 9907 9933
= 9881 9932
= 9831 1
imp 9936 9864
spec 110 9881 1571
spec 9937 9932 9938
= 1 9910
addS 683 112
law 9941
refl 9932
law 9943
subst 9940 9932 9881 9942 9944
mp 9935 9939 9945
mp 9919 9934 9946
+ 4889 1
= 9948 4889
imp 9949 89
all 9950
imp 9951 89
+ 5161 1
= 9953 5161
imp 9954 89
all 9955
imp 9956 89
+ 5161 5
= 9925 9958
imp 9959 89
all 9960
imp 9961 89
imp 1906 9962
imp 9957 9963
+ 5683 1
= 9965 5683
imp 9966 89
all 9967
imp 9968 89
+ 5683 17
+ 9970 1
+ 5683 5
= 9971 9972
imp 9973 89
all 9974
imp 9975 89
imp 108 9976
imp 9969 9977
all 9978
+ 5733 1
= 9980 112
imp 9981 89
all 9982
imp 9983 89
+ 5733 17
+ 9985 1
= 9986 135
imp 9987 89
all 9988
imp 9989 89
imp 108 9990
imp 9984 9991
all 9992
all 9993
spec 144 683 1571
spec 9994 683 9995
spec 9979 256 9996
spec 9964 676 9997
spec 92 683 1571
mp 9952 9998 9999
mp 682 10000 1571
mp 9915 9947 10001
mp 9894 9909 10002
+ 921 1
= 10004 9656
imp 10005 89
all 10006
imp 10007 89
= 9886 921
imp 10009 89
all 10010
imp 10011 89
= 9900 9850
imp 10013 89
all 10014
imp 10015 89
+ 9850 1
= 10017 5
imp 10018 89
all 10019
imp 10020 89
imp 10021 9904
imp 10016 10022
+ 5683 873
+ 10024 1
= 10025 17
imp 10026 89
all 10027
imp 10028 89
= 10025 5
imp 10030 89
all 10031
imp 10032 89
imp 108 10033
imp 10029 10034
all 10035
spec 125 9907 1571
spec 10036 686 10037
spec 10023 687 10038
* 678 168
+ 10040 1
= 10041 921
imp 10042 89
all 10043
imp 10044 89
= 9886 10040
imp 10046 89
all 10047
imp 10048 89
* 1143 256
= 9900 10050
imp 10051 89
all 10052
imp 10053 89
+ 10050 1
= 10055 5
imp 10056 89
all 10057
imp 10058 89
imp 10059 9904
imp 10054 10060
* 676 6
spec 10036 10062 10037
spec 10061 686 10063
= 9907 10062
= 9885 1
imp 10066 9904
spec 110 9907 1571
spec 10067 10062 10068
= 1 10040
mulS 676 5
law 10071
refl 10062
law 10073
subst 10070 10062 9907 10072 10074
mp 10065 10069 10075
mp 10049 10064 10076
= 1370 678
imp 10078 89
all 10079
imp 10080 89
= 1921 1143
imp 10082 89
all 10083
imp 10084 89
= 10055 1144
imp 10086 89
all 10087
imp 10088 89
imp 1590 10089
imp 10085 10090
= 2121 873
imp 10092 89
all 10093
imp 10094 89
* 873 17
+ 10096 1
= 10097 1616
imp 10098 89
all 10099
imp 10100 89
imp 108 10101
imp 10095 10102
all 10103
* 951 17
+ 10105 1
= 10106 148
imp 10107 89
all 10108
imp 10109 89
imp 108 10110
imp 2160 10111
all 10112
all 10113
spec 157 676 1571
spec 10114 676 10115
spec 10104 6 10116
spec 10091 1 10117
spec 92 676 1571
mp 10081 10118 10119
mp 186 10120 1571
mp 10045 10077 10121
mp 10012 10039 10122
= 687 687
spec 10006 17 1571
mp 10124 10125 9770
intro 10126
mp 10008 10123 10127
mp 9890 10003 10128
mp 9846 9884 10129
= 687 684
= 9656 1
imp 10132 9860
spec 110 687 1571
spec 10133 684 10134
= 1 9638
refl 684
law 10137
subst 10136 684 269 1571 10138
subst 10132 269 684 10139 1571
mp 10131 10135 10140
mp 9842 10130 10141
mp 9836 9837 10142
intro 10143
mp 1572 1574 1571
mp 186 10144 10145
intro 10146
dne 10147
intro 10148
intro 10149
intro 10150
gen 10151
gen 10152
gen 10153
gen 10154
gen 10155
gen 10156
mp 697 9830 10157
intro 10158
+ 5 394
= 10160 127
spec 9021 394 1571
* 5 264
+ 17 10163
= 10164 1
= 25 42
spec 15 5 1571
spec 10166 394 10167
subst 10165 395 127 9599 10168
mp 10161 10162 10169
intro 10170
mp 9023 1571 10171
intro 10172
gen 10173
mp 398 9594 10174
intro 10175
dne 10176
intro 10177
gen 10178
gen 10179
gen 10180
gen 10181
mp 675 10159 10182
intro 10183
= 7 127
imp 10185 89
all 10186
imp 10187 89
* 7778 1
* 7271 17
s 10190
= 10189 10191
imp 10192 89
all 10193
imp 10194 89
imp 10188 10195
all 10196
imp 10197 89
all 10198
imp 204 505
imp 421 10200
all 10201
* 6 630
s 10203
* 10204 1
* 5111 17
s 10206
= 10205 10207
imp 10208 89
all 10209
imp 10210 89
imp 556 10211
all 10212
imp 10213 89
all 10214
imp 10215 89
imp 10202 10216
imp 497 10217
spec 573 17 1571
spec 10218 5 10219
mp 611 10220 1571
mp 618 10221 1571
+ 7276 112
= 5 10223
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
imp 9469 10228
imp 10229 89
imp 814 8508
imp 798 10231
all 10232
all 10233
imp 10234 89
imp 10230 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
s 9596
* 263 269
+ 10242 17
* 10241 10243
+ 269 10244
= 10245 271
imp 10246 89
all 10247
imp 10248 89
imp 10249 89
imp 268 10250
imp 10251 89
* 8894 112
s 10253
* 8893 637
+ 10255 127
* 10254 10256
+ 637 10257
= 10258 639
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 636 10263
imp 10264 89
imp 646 10265
imp 629 10266
all 10267
all 10268
imp 10269 89
imp 10252 10270
imp 10271 89
s 385
* 379 127
+ 10274 5
* 10273 10275
+ 127 10276
spec 10238 10277 1571
= 25 263
imp 10279 89
all 10280
imp 10281 89
imp 121 9168
spec 175 5 1571
spec 10283 379 10284
= 128 263
imp 10286 89
all 10287
imp 10288 89
= 25 127
imp 10290 89
all 10291
imp 10292 89
= 113 269
imp 10294 89
all 10295
imp 10296 89
imp 2387 121
imp 10297 10298
imp 108 750
imp 3378 10300
all 10301
spec 125 5 1571
spec 10302 112 10303
spec 10299 379 10304
mp 10293 10305 1571
+ 6859 1
= 10307 263
imp 10308 89
all 10309
imp 10310 89
= 128 6859
imp 10312 89
all 10313
imp 10314 89
= 1760 6882
imp 10316 89
all 10317
imp 10318 89
+ 6882 1
= 10320 5
imp 10321 89
all 10322
imp 10323 89
imp 10324 2387
imp 10319 10325
spec 3395 5080 3396
spec 10326 379 10327
= 112 5080
imp 4541 2387
spec 110 112 1571
spec 10330 5080 10331
= 1 6859
spec 56 112 1571
refl 5080
law 10335
subst 10333 5080 112 10334 10336
mp 10329 10332 10337
mp 10315 10328 10338
= 223 256
imp 10340 89
all 10341
imp 10342 89
= 223 676
imp 10344 89
all 10345
imp 10346 89
= 10320 683
imp 10348 89
all 10349
imp 10350 89
imp 2387 10351
imp 10347 10352
= 223 678
imp 10354 89
all 10355
imp 10356 89
+ 6022 1
= 10358 921
imp 10359 89
all 10360
imp 10361 89
imp 108 10362
imp 10357 10363
all 10364
= 10358 148
imp 10366 89
all 10367
imp 10368 89
imp 108 10369
imp 611 10370
all 10371
all 10372
spec 157 51 1571
spec 10373 168 10374
spec 10365 112 10375
spec 10353 112 10376
spec 336 17 1571
mp 10343 10377 10378
mp 2383 10379 2429
mp 10311 10339 10380
mp 10289 10306 10381
mp 10282 10285 10382
mp 268 1571 10383
* 1 10275
+ 10385 127
* 10386 380
+ 10387 5
= 10277 10388
spec 10247 10386 1571
s 588
* 10391 10243
+ 269 10392
* 1 10243
+ 10394 269
* 10395 264
+ 10396 17
= 10393 10397
s 9470
* 7270 630
+ 10400 5
* 10399 10401
+ 630 10402
* 1 10401
+ 10404 630
* 10405 7271
+ 10406 5
= 10403 10407
all 10408
s 9489
* 8893 17
+ 10411 5
* 10410 10412
+ 17 10413
* 1 10412
+ 10415 17
* 10416 8894
+ 10417 5
= 10414 10418
all 10419
all 10420
spec 586 379 1571
spec 10421 127 10422
spec 10409 5 10423
spec 10398 1 10424
mp 10389 10390 10425
intro 10426
mp 10249 10384 10427
intro 10428
mp 10252 1571 10429
= 9536 10257
imp 10431 89
all 10432
imp 10433 89
* 7067 1
= 10435 5
imp 10436 89
all 10437
imp 10438 89
+ 805 5
= 10440 7073
imp 10441 89
all 10442
imp 10443 89
imp 10444 89
imp 7071 10445
imp 10446 89
imp 10439 10447
imp 7080 10448
+ 10400 112
* 10191 10450
= 169 7086
imp 10452 89
all 10453
imp 10454 89
+ 7091 17
= 838 10456
imp 10457 89
all 10458
imp 10459 89
imp 10460 89
imp 10455 10461
imp 10462 89
* 7086 1
= 10464 5
imp 10465 89
all 10466
imp 10467 89
+ 838 5
= 10469 10456
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 10455 10474
imp 10475 89
imp 10468 10476
imp 10463 10477
all 10478
* 5302 1
= 10480 5
imp 10481 89
all 10482
imp 10483 89
+ 1607 5
= 10485 5308
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
imp 5306 10490
imp 10491 89
imp 10484 10492
imp 5315 10493
all 10494
all 10495
= 1675 271
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 268 10501
imp 10502 89
+ 1675 5
= 10504 271
imp 10505 89
all 10506
imp 10507 89
imp 10508 89
imp 268 10509
imp 10510 89
imp 592 10511
imp 10503 10512
all 10513
all 10514
all 10515
spec 606 630 1571
spec 10516 269 10517
spec 10496 5 10518
spec 10479 1 10519
spec 10449 10451 10520
mp 646 10521 1571
= 9536 10254
imp 10523 89
all 10524
imp 10525 89
* 1143 637
s 10527
* 10528 127
s 10529
= 10435 10530
imp 10531 89
all 10532
imp 10533 89
* 10530 5
= 10435 10535
imp 10536 89
all 10537
imp 10538 89
imp 10534 10539
= 10464 17
imp 10541 89
all 10542
imp 10543 89
= 10464 69
imp 10545 89
all 10546
imp 10547 89
imp 10544 10548
all 10549
spec 441 7778 1571
spec 10550 10191 10551
spec 10540 10450 10552
= 7 630
imp 10554 89
all 10555
imp 10556 89
* 6 637
s 10558
* 10559 1
= 10560 10530
imp 10561 89
all 10562
imp 10563 89
imp 10557 10564
spec 10565 5 1571
mp 629 10566 1571
mp 10526 10553 10567
mp 10434 10522 10568
intro 10569
intro 10570
gen 10571
gen 10572
mp 10269 10430 10573
intro 10574
mp 10272 10278 10575
intro 10576
mp 10240 1571 10577
intro 10578
gen 10579
mp 10199 10222 10580
intro 10581
dne 10582
intro 10583
intro 10584
intro 10585
gen 10586
gen 10587
gen 10588
gen 10589
mp 670 10184 10590
intro 10591
mp 268 1571 1571
intro 10593
intro 10594
mp 277 1571 10595
intro 10596
dne 10597
mp 268 1571 10598
mp 275 1571 1571
intro 10600
intro 10601
mp 277 1571 10602
intro 10603
dne 10604
+ 630 17
= 10606 10223
imp 10607 89
all 10608
imp 10609 89
= 9470 17
imp 10611 89
all 10612
+ 8899 127
= 3005 10614
imp 10615 89
all 10616
imp 10617 89
* 8 7271
+ 10619 112
= 10606 10620
spec 10616 8 1571
* 18 8894
+ 10623 127
= 2376 10624
* 5 7271
+ 10626 112
= 1 637
refl 630
law 10629
subst 10628 630 10627 1571 10630
* 17 8894
+ 10632 127
+ 10633 1
= 10634 10624
* 8894 5
= 1 10636
refl 9470
law 10638
subst 10637 9470 17 1571 10639
subst 2437 17 9470 10640 2701
+ 10633 10636
= 10642 1
* 127 269
* 1 10644
* 1 269
* 5 10644
* 5 269
+ 10648 112
+ 10647 10649
+ 5 10650
+ 10646 10651
+ 10645 10652
+ 1 10653
= 1 10624
= 10624 1
+ 10647 10648
+ 5 10657
+ 10646 10658
+ 10645 10659
+ 1 10660
+ 10661 112
* 269 630
* 5 10663
* 5 630
* 17 10663
* 17 630
+ 10666 10667
+ 17 10668
+ 10665 10669
+ 10664 10670
+ 5 10671
+ 10672 127
= 10673 1
+ 10660 112
+ 1 10675
+ 10671 127
+ 5 10677
= 10678 8
= 10677 1
+ 10659 112
+ 10645 10681
+ 10670 127
+ 10664 10683
+ 10664 1
= 10684 10685
= 10683 1
+ 10658 112
+ 10646 10688
+ 10669 127
+ 10665 10690
+ 10665 1
= 10691 10692
= 10690 1
+ 10657 112
+ 5 10695
+ 10668 127
+ 17 10697
= 10698 25
+ 10668 1
+ 10667 1
+ 10666 10701
= 10700 10702
* 630 637
* 112 10704
+ 10705 5
+ 10706 1
+ 10705 8
= 10707 10708
all 10709
spec 23 10647 1571
spec 10710 10648 10711
spec 10703 112 10712
refl 10696
law 10714
subst 10699 10695 10650 10713 10715
+ 10669 1
+ 17 10700
= 10717 10718
+ 112 8
= 159 10720
all 10721
spec 23 5 1571
spec 10722 10657 10723
spec 10719 112 10724
subst 10694 10696 10651 10716 10725
refl 10689
law 10727
subst 10693 10688 10651 10726 10728
+ 10670 1
+ 10665 10717
= 10730 10731
* 17 637
+ 10733 5
+ 10734 1
+ 10733 8
= 10735 10736
all 10737
spec 23 10646 1571
spec 10738 10658 10739
spec 10732 112 10740
subst 10687 10689 10652 10729 10741
refl 10682
law 10743
subst 10686 10681 10652 10742 10744
+ 10671 1
+ 10664 10730
= 10746 10747
* 17 10704
+ 10749 5
+ 10750 1
+ 10749 8
= 10751 10752
all 10753
spec 23 10645 1571
spec 10754 10659 10755
spec 10748 112 10756
subst 10680 10682 10653 10745 10757
refl 10676
law 10759
subst 10679 10675 10653 10758 10760
+ 10672 1
+ 5 10746
= 10762 10763
spec 23 1 1571
spec 22 10660 10765
spec 10764 112 10766
subst 10674 10676 10654 10761 10767
= 10624 2305
= 10623 1
+ 10644 269
+ 51 10771
* 13 10772
+ 10663 630
+ 51 10774
* 7562 10775
= 10776 1
+ 10645 10646
+ 1 10778
+ 10779 10658
+ 10664 10665
+ 5 10781
+ 10782 10669
= 10783 1
+ 10778 10658
+ 1 10785
+ 10781 10669
+ 5 10787
= 10788 8
+ 10781 1
+ 10664 10692
= 10790 10791
spec 10754 10646 10755
spec 10792 10658 10793
refl 10786
law 10795
subst 10789 10785 10660 10794 10796
+ 10782 1
+ 5 10790
= 10798 10799
spec 22 10778 10765
spec 10800 10658 10801
subst 10784 10786 10661 10797 10802
* 1 10772
* 5 10772
+ 10804 10805
* 5 10775
* 17 10775
+ 10807 10808
= 10809 1
+ 10779 10805
+ 10782 10808
= 10812 10798
= 10808 1
* 5 51
* 5 10771
+ 10815 10816
* 17 51
* 17 10774
+ 10818 10819
= 10820 1
+ 5 10816
+ 17 10819
= 10823 25
+ 10663 1
* 17 10825
+ 10666 70
= 10826 10827
* 112 8
+ 148 430
= 10829 10830
all 10831
spec 74 5 1571
spec 10832 10644 10833
spec 10828 269 10834
refl 10822
law 10836
subst 10824 10816 10657 10835 10837
+ 1 10819
= 10820 10839
spec 53 5 1571
refl 10817
law 10842
subst 10840 10815 5 10841 10843
subst 10821 10822 10658 10838 10844
* 17 223
+ 10818 70
= 10846 10847
spec 10832 51 10833
spec 10848 10771 10849
subst 10814 10817 10658 10845 10850
refl 10811
law 10852
subst 10813 10805 10658 10851 10853
+ 1 10808
= 10809 10855
= 10807 1
* 1 10771
+ 52 10858
* 5 10774
+ 10815 10860
= 10861 1
+ 1 10858
+ 5 10860
= 10864 8
* 5 10825
+ 10664 59
= 10866 10867
spec 74 1 1571
spec 73 10644 10869
spec 10868 269 10870
refl 10863
law 10872
subst 10865 10858 10778 10871 10873
+ 1 10860
= 10861 10875
spec 53 1 1571
refl 10859
law 10878
subst 10876 52 1 10877 10879
subst 10862 10863 10779 10874 10880
* 5 223
+ 10815 59
= 10882 10883
spec 73 51 10869
spec 10884 10771 10885
subst 10857 10859 10779 10881 10886
refl 10806
law 10888
subst 10856 10804 10779 10887 10889
subst 10810 10811 10780 10854 10890
* 7562 1
+ 59 70
= 10892 10893
spec 80 1 1571
spec 79 5 10895
spec 10894 10772 10896
subst 10777 10806 10780 10891 10897
subst 10777 10780 10661 10803 10898
* 13 7271
* 7562 8894
= 10901 10892
= 8894 1
+ 10771 51
+ 10774 51
= 10905 1
+ 51 269
+ 10644 10907
+ 10663 223
+ 51 10825
= 10909 10910
+ 10704 8
+ 10704 1
+ 5 10913
= 10912 10914
all 10915
spec 34 10644 1571
spec 10916 51 10917
spec 10911 269 10918
+ 10644 3664
+ 630 51
+ 10663 10921
= 10922 10825
+ 1 630
= 1823 10924
spec 15 269 1571
spec 10925 51 10926
refl 10920
law 10928
subst 10923 3664 10907 10927 10929
+ 10774 1
+ 10663 1823
= 10931 10932
+ 10704 5
+ 10934 1
= 10935 10912
all 10936
spec 23 10644 1571
spec 10937 269 10938
spec 10933 51 10939
subst 10906 10920 10908 10930 10940
subst 10906 10908 10772 10919 10941
s 10771
= 1 10905
+ 10771 0
s 10945
+ 10774 0
s 10947
= 10948 193
add0 10771
law 10950
refl 10946
law 10952
subst 10949 10945 10771 10951 10953
addS 10771 0
law 10955
subst 10906 10946 10943 10954 10956
refl 10904
law 10958
subst 10944 10904 10943 10957 10959
= 8894 193
= 8893 1
* 3651 269
* 10907 630
= 10964 1
+ 269 10644
spec 10925 10644 10926
+ 6882 10644
* 51 630
+ 10969 10663
+ 1 10663
= 10970 10971
spec 56 269 1571
refl 10968
law 10974
subst 10972 6882 269 10973 10975
* 10907 1
* 269 1
+ 55 10978
= 10977 10979
+ 51 5
* 10981 1
+ 55 59
= 10982 10983
all 10984
spec 80 51 1571
spec 10985 127 10986
spec 10980 269 10987
subst 10965 10968 10966 10976 10988
subst 10965 10966 10771 10967 10989
* 1 630
= 8893 10991
= 678 1
= 1 3664
= 3664 1
= 3248 193
add0 127
law 10997
refl 2315
law 10999
subst 10996 2314 127 10998 11000
addS 127 0
law 11002
subst 10995 2315 676 11001 11003
refl 2309
law 11005
subst 10994 2309 676 11004 11006
subst 10993 2309 3651 3670 11007
refl 7270
law 11009
subst 10992 676 3651 11008 11010
subst 10962 10963 10771 10990 11011
refl 7271
law 11013
subst 10961 7270 10771 11012 11014
subst 10903 10943 10904 10960 11015
subst 10903 10904 10772 10942 11016
refl 10900
law 11018
subst 10902 7271 10772 11017 11019
= 10623 8899
spec 10166 1 10167
refl 10619
law 11023
subst 11021 8 13 11022 11024
subst 10770 10900 10773 11020 11025
subst 10770 10773 10661 10899 11026
refl 10620
law 11028
subst 10769 10619 10661 11027 11029
subst 10656 10662 10654 10768 11030
subst 10655 10620 10654 11031 11029
+ 10651 10779
+ 10667 127
+ 10666 11034
+ 17 11035
+ 11036 10782
= 11037 1
+ 10646 10650
+ 10645 11039
+ 1 11040
+ 5 11041
+ 10665 11035
+ 10664 11043
+ 5 11044
+ 17 11045
= 11046 1
+ 5 11040
+ 1 11048
+ 17 11044
+ 5 11050
= 11051 8
= 11050 1
+ 5 11039
+ 10645 11054
+ 17 11043
+ 10664 11056
= 11057 10685
+ 17 10692
+ 10665 25
= 11059 11060
+ 5 113
= 10720 11062
all 11063
spec 34 5 1571
spec 11064 10646 11065
spec 11061 10650 11066
refl 11055
law 11068
subst 11058 11054 10652 11067 11069
+ 17 10685
+ 10664 25
= 11071 11072
spec 11064 10645 11065
spec 11073 11039 11074
subst 11053 11055 10653 11070 11075
refl 11049
law 11077
subst 11052 11048 10653 11076 11078
spec 11064 1 11065
spec 32 11040 11080
subst 11047 11049 10654 11079 11081
+ 10650 10779
+ 5 11083
+ 11035 10782
+ 17 11085
= 11086 25
= 11085 1
+ 10646 10649
+ 10645 11089
+ 1 11090
+ 10647 11091
+ 10665 11034
+ 10664 11093
+ 5 11094
+ 10666 11095
= 11096 1
+ 10647 11090
+ 1 11098
+ 10666 11094
+ 5 11100
= 11101 8
= 11100 1
+ 10647 11089
+ 10645 11104
+ 10666 11093
+ 10664 11106
= 11107 10685
+ 10666 10692
+ 10666 1
+ 10665 11110
= 11109 11111
+ 10705 1
+ 5 11113
= 10708 11114
all 11115
spec 34 10647 1571
spec 11116 10646 11117
spec 11112 10649 11118
refl 11105
law 11120
subst 11108 11104 11039 11119 11121
+ 10666 10685
+ 10664 11110
= 11123 11124
spec 11116 10645 11117
spec 11125 11089 11126
subst 11103 11105 11040 11122 11127
refl 11099
law 11129
subst 11102 11098 11040 11128 11130
+ 10666 8
+ 5 11110
= 11132 11133
spec 11116 1 11117
spec 11134 11090 11135
subst 11097 11099 11041 11131 11136
+ 10649 10779
+ 10647 11138
+ 11034 10782
+ 10666 11140
= 11141 11110
= 11140 1
+ 10646 112
+ 10645 11144
+ 1 11145
+ 10648 11146
+ 10665 127
+ 10664 11148
+ 5 11149
+ 10667 11150
= 11151 1
+ 10648 11145
+ 1 11153
+ 10667 11149
+ 5 11155
= 11156 8
= 11155 1
+ 10648 11144
+ 10645 11159
+ 10667 11148
+ 10664 11161
= 11162 10685
+ 10667 10692
+ 10665 10701
= 11164 11165
* 112 637
+ 11167 8
+ 11167 1
+ 5 11169
= 11168 11170
all 11171
spec 34 10648 1571
spec 11172 10646 11173
spec 11166 112 11174
refl 11160
law 11176
subst 11163 11159 11089 11175 11177
+ 10667 10685
+ 10664 10701
= 11179 11180
spec 11172 10645 11173
spec 11181 11144 11182
subst 11158 11160 11090 11178 11183
refl 11154
law 11185
subst 11157 11153 11090 11184 11186
+ 10667 8
+ 5 10701
= 11188 11189
spec 11172 1 11173
spec 11190 11145 11191
subst 11152 11154 11091 11187 11192
+ 112 10779
+ 10648 11194
+ 127 10782
+ 10667 11196
= 11197 10701
= 11196 1
+ 112 10778
+ 1 11200
+ 127 10781
+ 5 11202
= 11203 8
= 11202 1
+ 112 10646
+ 10645 11206
+ 127 10665
+ 10664 11208
= 11209 10685
spec 2306 10646 2307
refl 11207
law 11212
subst 11210 11206 11144 11211 11213
+ 127 10685
+ 10664 128
= 11215 11216
+ 269 8
+ 5 1760
= 11218 11219
all 11220
spec 34 112 1571
spec 11221 10645 11222
spec 11217 10646 11223
subst 11205 11207 11145 11214 11224
refl 11201
law 11226
subst 11204 11200 11145 11225 11227
spec 11221 1 11222
spec 3658 10778 11229
subst 11199 11201 11146 11228 11230
refl 11195
law 11232
subst 11198 11194 11146 11231 11233
+ 11034 1
+ 10667 128
= 11235 11236
+ 11167 5
+ 11238 1
= 11239 11168
all 11240
spec 23 10648 1571
spec 11241 112 11242
spec 11237 10779 11243
subst 11143 11195 11147 11234 11244
subst 11143 11147 11091 11193 11245
refl 11139
law 11247
subst 11142 11138 11091 11246 11248
+ 11035 1
+ 10666 11235
= 11250 11251
spec 10710 10649 10711
spec 11252 10779 11253
subst 11088 11139 11092 11249 11254
subst 11088 11092 11041 11137 11255
refl 11084
law 11257
subst 11087 11083 11041 11256 11258
+ 11036 1
+ 17 11250
= 11260 11261
spec 10722 10650 10723
spec 11262 10779 11263
subst 11038 11084 11042 11259 11264
subst 11038 11042 10654 11082 11265
+ 10651 9470
+ 11036 10636
= 11268 11260
= 10636 1
* 10772 1
* 10775 5
= 11272 1
* 10771 1
+ 55 11274
* 10774 5
+ 224 11276
= 11277 1
+ 1 11274
+ 5 11276
= 11280 8
= 11276 1
* 10644 1
+ 11283 10978
* 10663 5
* 630 5
+ 11285 11286
= 11287 1
+ 10645 10978
+ 10664 11286
= 11290 10685
* 630 1
= 11292 10991
spec 66 269 1571
spec 11293 1 11294
refl 11289
law 11296
subst 11291 10978 10646 11295 11297
+ 1 11286
= 11287 11299
= 11285 1
* 127 10646
* 269 10665
= 11303 1
* 1 127
* 11305 269
* 10648 1
* 5 10978
= 11307 11308
spec 86 1 1571
spec 85 127 11310
spec 11309 269 11311
* 127 1
* 11313 269
* 269 5
* 11315 630
= 11316 10991
= 10978 10646
spec 66 127 1571
spec 11318 1 11319
refl 11314
law 11321
subst 11317 11313 11305 11320 11322
= 1 11316
* 11315 1
* 269 59
= 11325 11326
* 11286 1
* 630 59
= 11328 11329
all 11330
spec 86 127 1571
spec 11331 1 11332
spec 11327 269 11333
subst 11324 11314 11302 11334 11322
subst 11304 11314 11306 11323 11335
subst 11304 11306 10645 11312 11336
* 127 10978
* 269 11286
= 11339 10978
refl 11338
law 11341
subst 11340 10978 10646 11295 11342
* 10663 1
* 269 11292
= 11344 11345
spec 11331 269 11332
spec 11346 1 11347
subst 11301 11338 11302 11343 11348
subst 11301 11302 10645 11337 11349
refl 11284
law 11351
subst 11300 11283 10645 11350 11352
subst 11288 11289 10778 11298 11353
* 10774 1
+ 11344 11292
= 11355 11356
* 10934 1
* 10704 1
+ 11359 59
= 11358 11360
all 11361
spec 80 10644 1571
spec 11362 269 11363
spec 11357 1 11364
subst 11282 11284 10778 11354 11365
refl 11279
law 11367
subst 11281 11274 10778 11366 11368
+ 1 11276
= 11277 11370
spec 56 1 1571
refl 11275
law 11373
subst 11371 55 1 11372 11374
subst 11278 11279 10779 11369 11375
* 10775 1
+ 55 11355
= 11377 11378
spec 10985 10771 10986
spec 11379 1 11380
subst 11273 11275 10779 11376 11381
= 10636 64
subst 11383 7271 10772 11017 10639
subst 11270 11271 10779 11382 11384
refl 11267
law 11386
subst 11269 9470 10779 11385 11387
+ 1 10636
= 10642 11389
= 10633 1
= 10633 2305
= 10632 1
= 10632 70
refl 10626
law 11395
subst 11394 7271 10772 11017 11396
subst 11393 10805 10658 10851 11397
refl 10627
law 11399
subst 11392 10626 10658 11398 11400
subst 11391 10688 10651 10726 11401
+ 10627 9470
refl 11403
law 11404
subst 11390 10627 10651 11402 11405
subst 10643 11267 11033 11388 11406
subst 10643 11033 10654 11266 11407
subst 10643 10654 10620 11032 11408
subst 10635 9470 17 10641 11409
subst 10625 10627 630 10631 11410
mp 10621 10622 11411
intro 11412
mp 10618 1571 11413
intro 11414
gen 11415
mp 10613 1571 11416
intro 11417
dne 11418
mp 10610 1571 11419
intro 11420
gen 11421
mp 274 10605 11422
intro 11423
dne 11424
mp 597 10599 11425
intro 11426
intro 11427
intro 11428
gen 11429
gen 11430
gen 11431
gen 11432
gen 11433
mp 607 10592 11434
intro 11435
* 127 112
+ 11437 17
* 781 11438
+ 112 11439
= 11440 1
* 5 112
* 1 11442
* 17 112
* 1 11444
* 112 112
* 17 11446
* 1 11447
+ 17 11444
+ 5 11449
+ 11448 11450
+ 11445 11451
+ 11443 11452
+ 64 11453
* 5 11438
+ 11455 112
* 11456 676
+ 11457 17
= 1 11458
= 11458 1
+ 11448 11449
+ 11445 11461
+ 11443 11462
+ 64 11463
+ 11464 5
* 5 17
* 17 127
* 5 11467
* 112 127
* 5 11469
* 127 127
* 112 11471
* 5 11472
+ 112 11469
+ 11473 11474
+ 11470 11475
+ 11468 11476
+ 11466 11477
+ 11478 17
= 11479 1
+ 11463 5
+ 64 11481
+ 11477 17
+ 11466 11483
+ 11466 1
= 11484 11485
= 11483 1
+ 11462 5
+ 11443 11488
+ 11476 17
+ 11468 11490
+ 11468 1
= 11491 11492
= 11490 1
+ 11461 5
+ 11445 11495
+ 11475 17
+ 11470 11497
+ 11470 1
= 11498 11499
= 11497 1
+ 11449 5
+ 11448 11502
+ 11474 17
+ 11473 11504
+ 11473 1
= 11505 11506
= 11504 1
+ 5 11444
+ 17 11509
+ 112 25
+ 17 113
= 11511 11512
spec 3659 5 3660
spec 11513 11444 11514
+ 11444 5
+ 17 11516
+ 11469 17
+ 112 11518
= 11519 113
+ 11469 1
+ 1 11469
= 11521 11522
spec 15 11444 1571
spec 11523 5 11524
refl 11517
law 11526
subst 11520 11516 11509 11525 11527
+ 11474 1
+ 112 11521
= 11529 11530
spec 3679 11444 3680
spec 11531 5 11532
subst 11508 11517 11510 11528 11533
subst 11508 11510 11450 11515 11534
refl 11503
law 11536
subst 11507 11502 11450 11535 11537
+ 11475 1
+ 11473 11529
= 11539 11540
* 269 269
* 127 11542
* 17 11543
+ 11544 5
+ 11545 1
+ 11544 8
= 11546 11547
all 11548
spec 23 11448 1571
spec 11549 11449 11550
spec 11541 5 11551
subst 11501 11503 11451 11538 11552
refl 11496
law 11554
subst 11500 11495 11451 11553 11555
+ 11476 1
+ 11470 11539
= 11557 11558
* 17 10644
+ 11560 5
+ 11561 1
+ 11560 8
= 11562 11563
all 11564
spec 23 11445 1571
spec 11565 11461 11566
spec 11559 5 11567
subst 11494 11496 11452 11556 11568
refl 11489
law 11570
subst 11493 11488 11452 11569 11571
+ 11477 1
+ 11468 11557
= 11573 11574
* 112 269
* 17 11576
+ 11577 5
+ 11578 1
+ 11577 8
= 11579 11580
all 11581
spec 23 11443 1571
spec 11582 11462 11583
spec 11575 5 11584
subst 11487 11489 11453 11572 11585
refl 11482
law 11587
subst 11486 11481 11453 11586 11588
+ 11478 1
+ 11466 11573
= 11590 11591
+ 11516 1
+ 11444 8
= 11593 11594
all 11595
spec 23 64 1571
spec 11596 11463 11597
spec 11592 5 11598
subst 11480 11482 11454 11589 11599
= 11458 42
= 11457 1
+ 11445 17
+ 64 11603
* 11604 2301
+ 11470 112
+ 11466 11606
* 11607 3651
= 11608 1
+ 64 11443
+ 11610 11462
+ 11466 11468
+ 11612 1
+ 11466 11492
= 11613 11614
spec 11596 11443 11597
spec 11615 11462 11616
* 64 2301
* 11603 2301
+ 11618 11619
* 11466 3651
* 11606 3651
+ 11621 11622
= 11623 1
+ 11610 11619
+ 11612 11622
= 11626 11613
= 11622 1
+ 11445 11448
+ 11629 11449
+ 11470 11473
+ 11631 1
+ 11470 11506
= 11632 11633
spec 11565 11448 11566
spec 11634 11449 11635
* 11445 2301
* 17 2301
+ 11637 11638
* 11470 3651
* 112 3651
+ 11640 11641
= 11642 1
+ 11629 11638
+ 11631 11641
= 11645 11632
= 11641 1
+ 10818 11444
* 112 51
+ 11649 11469
= 11650 11522
spec 53 17 1571
refl 11648
law 11653
subst 11651 10818 17 11652 11654
* 112 223
+ 11649 430
= 11656 11657
* 127 8
* 127 5
+ 11660 11313
= 11659 11661
all 11662
spec 74 17 1571
spec 11663 51 11664
spec 11658 112 11665
subst 11647 11648 11449 11655 11666
refl 11644
law 11668
subst 11646 11638 11449 11667 11669
+ 1 11641
= 11642 11671
= 11640 1
* 11445 51
* 11445 112
+ 11674 11675
* 11470 51
* 11470 127
+ 11677 11678
= 11679 1
+ 11445 11675
+ 11470 11678
= 11682 11499
= 11678 1
* 11444 112
* 1 11685
* 11469 127
* 5 11687
= 11688 59
* 11469 1
* 112 11313
= 11690 11691
* 11660 1
* 127 59
= 11693 11694
all 11695
spec 86 17 1571
spec 11696 112 11697
spec 11692 112 11698
refl 11686
law 11700
subst 11689 11685 11447 11699 11701
* 11470 1
* 5 11690
= 11703 11704
spec 85 11444 11310
spec 11705 112 11706
subst 11684 11686 11448 11702 11707
refl 11681
law 11709
subst 11683 11675 11448 11708 11710
+ 1 11678
= 11679 11712
spec 53 11445 1571
refl 11676
law 11715
subst 11713 11674 11445 11714 11716
subst 11680 11681 11629 11711 11717
* 11470 223
+ 11677 11703
= 11719 11720
* 11560 8
* 11560 5
* 11560 1
+ 11723 11724
= 11722 11725
all 11726
spec 74 11445 1571
spec 11727 51 11728
spec 11721 112 11729
subst 11673 11676 11629 11718 11730
refl 11639
law 11732
subst 11672 11637 11629 11731 11733
subst 11643 11644 11630 11670 11734
* 11606 1
+ 11703 430
= 11736 11737
* 11561 1
+ 11724 59
= 11739 11740
all 11741
spec 80 11445 1571
spec 11742 17 11743
spec 11738 2301 11744
subst 11628 11639 11630 11735 11745
subst 11628 11630 11462 11636 11746
refl 11625
law 11748
subst 11627 11619 11462 11747 11749
+ 1 11622
= 11623 11751
= 11621 1
* 64 51
* 64 112
+ 11754 11755
* 11466 51
* 11466 127
+ 11757 11758
= 11759 1
+ 64 11755
+ 11466 11758
= 11762 11485
* 11466 1
* 5 70
= 11764 11765
spec 85 5 11310
spec 11766 112 11767
refl 11761
law 11769
subst 11763 11755 11443 11768 11770
+ 1 11758
= 11759 11772
spec 53 64 1571
refl 11756
law 11775
subst 11773 11754 64 11774 11776
subst 11760 11761 11610 11771 11777
* 11466 223
+ 11757 11764
= 11779 11780
* 11444 8
* 11444 5
* 11444 1
+ 11783 11784
= 11782 11785
all 11786
spec 74 64 1571
spec 11787 51 11788
spec 11781 112 11789
subst 11753 11756 11610 11778 11790
refl 11620
law 11792
subst 11752 11618 11610 11791 11793
subst 11624 11625 11611 11750 11794
* 11607 1
+ 11764 11736
= 11796 11797
* 11516 1
+ 11784 59
= 11799 11800
all 11801
spec 80 64 1571
spec 11802 11603 11803
spec 11798 2301 11804
subst 11609 11620 11611 11795 11805
subst 11609 11611 11464 11617 11806
* 11604 256
* 11607 676
= 11809 11796
refl 11808
law 11811
subst 11810 256 2301 2336 11812
* 1 676
= 11457 11814
= 11456 1
+ 64 11445
+ 11817 17
+ 11466 11470
+ 11819 1
+ 11466 11499
= 11820 11821
spec 11596 11445 11597
spec 11822 17 11823
= 11456 2376
= 11455 1
* 1 11509
* 5 25
+ 11466 59
= 11828 11829
spec 73 5 10869
spec 11830 11444 11831
= 11455 59
= 11438 1
= 11438 42
= 11313 11305
spec 66 112 1571
spec 11836 17 11837
refl 576
law 11839
subst 11835 486 11444 11838 11840
subst 11834 11516 11509 11525 11841
refl 579
law 11843
subst 11833 576 11509 11842 11844
subst 11826 11827 11817 11832 11845
refl 580
law 11847
subst 11825 579 11817 11846 11848
subst 11816 11818 11604 11824 11849
refl 581
law 11851
subst 11815 580 11604 11850 11852
subst 11602 11808 11605 11813 11853
subst 11602 11605 11464 11807 11854
refl 582
law 11856
subst 11601 581 11464 11855 11857
subst 11460 11465 11454 11600 11858
subst 11459 582 11454 11859 11857
+ 11448 11509
+ 11445 11861
+ 11443 11862
+ 64 11863
+ 17 11864
+ 17 11469
+ 11473 11866
+ 11470 11867
+ 11468 11868
+ 11466 11869
+ 112 11870
= 11871 1
+ 17 11863
+ 64 11873
+ 112 11869
+ 11466 11875
= 11876 11485
= 11875 1
+ 17 11862
+ 11443 11879
+ 112 11868
+ 11468 11881
= 11882 11492
= 11881 1
+ 17 11861
+ 11445 11885
+ 112 11867
+ 11470 11887
= 11888 11499
= 11887 1
+ 11448 11510
+ 112 11866
+ 11473 11892
= 11893 11506
refl 11891
law 11895
subst 11894 11510 11450 11515 11896
+ 112 11506
+ 11473 113
= 11898 11899
spec 3659 11448 3660
spec 11900 11509 11901
subst 11890 11891 11451 11897 11902
refl 11886
law 11904
subst 11889 11885 11451 11903 11905
+ 112 11499
+ 11470 113
= 11907 11908
spec 3659 11445 3660
spec 11909 11861 11910
subst 11884 11886 11452 11906 11911
refl 11880
law 11913
subst 11883 11879 11452 11912 11914
+ 112 11492
+ 11468 113
= 11916 11917
spec 3659 11443 3660
spec 11918 11862 11919
subst 11878 11880 11453 11915 11920
refl 11874
law 11922
subst 11877 11873 11453 11921 11923
+ 112 11485
+ 11466 113
= 11925 11926
spec 3659 64 3660
spec 11927 11863 11928
subst 11872 11874 11454 11924 11929
= 11440 113
= 11439 1
* 1 112
+ 1 11933
+ 51 11934
* 11935 11509
* 5 127
+ 5 11937
+ 51 11938
* 11939 11866
= 11940 1
+ 11443 11629
+ 64 11942
+ 11509 11943
+ 11468 11631
+ 11466 11945
+ 11866 11946
= 11947 1
+ 11448 11444
+ 11445 11949
+ 11443 11950
+ 64 11951
+ 5 11952
+ 11473 11469
+ 11470 11954
+ 11468 11955
+ 11466 11956
+ 17 11957
= 11958 1
+ 5 11951
+ 64 11960
+ 17 11956
+ 11466 11962
= 11963 11485
= 11962 1
+ 5 11950
+ 11443 11966
+ 17 11955
+ 11468 11968
= 11969 11492
= 11968 1
+ 5 11949
+ 11445 11972
+ 17 11954
+ 11470 11974
= 11975 11499
+ 17 11506
+ 11473 25
= 11977 11978
spec 11064 11448 11065
spec 11979 11444 11980
refl 11973
law 11982
subst 11976 11972 11861 11981 11983
+ 17 11499
+ 11470 25
= 11985 11986
spec 11064 11445 11065
spec 11987 11949 11988
subst 11971 11973 11862 11984 11989
refl 11967
law 11991
subst 11970 11966 11862 11990 11992
+ 17 11492
+ 11468 25
= 11994 11995
spec 11064 11443 11065
spec 11996 11950 11997
subst 11965 11967 11863 11993 11998
refl 11961
law 12000
subst 11964 11960 11863 11999 12001
+ 17 11485
+ 11466 25
= 12003 12004
spec 11064 64 11065
spec 12005 11951 12006
subst 11959 11961 11864 12002 12007
+ 11444 11943
+ 5 12009
+ 11469 11946
+ 17 12011
= 12012 25
= 12011 1
+ 11444 11942
+ 64 12015
+ 11469 11945
+ 11466 12017
= 12018 11485
= 12017 1
+ 11444 11629
+ 11443 12021
+ 11469 11631
+ 11468 12023
= 12024 11492
= 12023 1
+ 11444 11448
+ 11445 12027
+ 11469 11473
+ 11470 12029
= 12030 11499
spec 11523 11448 11524
refl 12028
law 12033
subst 12031 12027 11949 12032 12034
+ 11469 11499
+ 11470 11521
= 12036 12037
+ 10644 8
+ 10644 1
+ 5 12040
= 12039 12041
all 12042
spec 34 11444 1571
spec 12043 11445 12044
spec 12038 11448 12045
subst 12026 12028 11950 12035 12046
refl 12022
law 12048
subst 12025 12021 11950 12047 12049
+ 11469 11492
+ 11468 11521
= 12051 12052
spec 12043 11443 12044
spec 12053 11629 12054
subst 12020 12022 11951 12050 12055
refl 12016
law 12057
subst 12019 12015 11951 12056 12058
+ 11469 11485
+ 11466 11521
= 12060 12061
spec 12043 64 12044
spec 12062 11942 12063
subst 12014 12016 11952 12059 12064
refl 12010
law 12066
subst 12013 12009 11952 12065 12067
+ 11866 1
+ 17 11521
= 12069 12070
spec 10722 11444 10723
spec 12071 11943 12072
subst 11948 12010 11953 12068 12073
subst 11948 11953 11864 12008 12074
* 51 11509
* 11934 11509
+ 12076 12077
* 51 11866
* 11938 11866
+ 12079 12080
= 12081 1
+ 11509 12077
+ 11866 12080
= 12084 12069
= 12080 1
+ 11443 11448
+ 11817 12087
+ 11468 11473
+ 11819 12089
= 12090 1
+ 11445 12087
+ 64 12092
+ 11470 12089
+ 11466 12094
= 12095 11485
+ 11470 11492
+ 11468 11499
= 12097 12098
+ 11560 1
+ 5 12100
= 11563 12101
all 12102
spec 34 11445 1571
spec 12103 11443 12104
spec 12099 11448 12105
refl 12093
law 12107
subst 12096 12092 11942 12106 12108
spec 11822 12087 11823
subst 12091 12093 11943 12109 12110
* 11933 11509
+ 11827 12112
* 5 11866
* 11937 11866
+ 12114 12115
= 12116 1
+ 11817 12112
+ 11819 12115
= 12119 11820
= 12115 1
* 11933 5
* 11933 11444
+ 12122 12123
* 11937 17
* 11937 11469
+ 12125 12126
= 12127 1
+ 11443 12123
+ 11468 12126
= 12130 11492
= 12126 1
* 112 11444
* 1 12133
* 127 11469
* 5 12135
= 12136 59
= 12135 1
* 486 112
* 11437 127
= 12140 11305
refl 12139
law 12142
subst 12141 486 11444 11838 12143
= 1 12140
* 11437 1
* 127 430
= 12146 12147
all 11327
spec 86 112 1571
spec 12149 17 12150
spec 12148 112 12151
subst 12145 12139 12133 12152 12143
subst 12138 12139 11685 12144 12153
subst 12138 11685 11447 11699 12154
refl 12134
law 12156
subst 12137 12133 11447 12155 12157
* 11937 1
* 5 11313
= 12159 12160
spec 85 112 11310
spec 12161 11444 12162
subst 12132 12134 11448 12158 12163
refl 12129
law 12165
subst 12131 12123 11448 12164 12166
+ 1 12126
= 12127 12168
= 12125 1
* 1 148
* 5 146
= 12172 59
spec 11836 5 11837
refl 12171
law 12175
subst 12173 148 11442 12174 12176
spec 12161 5 12162
subst 12170 12171 11443 12177 12178
refl 12124
law 12180
subst 12169 12122 11443 12179 12181
subst 12128 12129 12087 12167 12182
* 11937 25
+ 12125 12159
= 12184 12185
* 17 269
* 12187 8
* 12187 5
* 12187 1
+ 12189 12190
= 12188 12191
all 12192
spec 74 11933 1571
spec 12193 5 12194
spec 12186 11444 12195
subst 12121 12124 12087 12183 12196
refl 12118
law 12198
subst 12120 12112 12087 12197 12199
+ 1 12115
= 12116 12201
refl 12113
law 12203
subst 12202 11827 11817 11832 12204
subst 12117 12118 12088 12200 12205
* 11938 1
+ 59 12159
= 12207 12208
spec 79 11933 10895
spec 12209 11509 12210
subst 12086 12113 12088 12206 12211
subst 12086 12088 11943 12111 12212
refl 12083
law 12214
subst 12085 12077 11943 12213 12215
+ 1 12080
= 12081 12217
= 12079 1
* 51 11444
+ 224 12220
* 51 11469
+ 6022 12222
= 12223 1
+ 5 12220
+ 17 12222
= 12226 25
spec 56 11444 1571
refl 12225
law 12229
subst 12227 12220 11444 12228 12230
+ 1 12222
= 12223 12232
spec 56 5 1571
refl 12221
law 12235
subst 12233 224 5 12234 12236
subst 12224 12225 11509 12231 12237
* 51 25
+ 6022 55
= 12239 12240
* 51 8
+ 224 55
= 12242 12243
all 12244
spec 74 51 1571
spec 12245 5 12246
spec 12241 11444 12247
subst 12219 12221 11509 12238 12248
refl 12078
law 12250
subst 12218 12076 11509 12249 12251
subst 12082 12083 11944 12216 12252
* 11939 1
+ 55 12207
= 12254 12255
spec 10985 11934 10986
spec 12256 11509 12257
subst 11941 12078 11944 12253 12258
subst 11941 11944 11864 12075 12259
* 11935 576
* 11939 11438
= 12262 12254
refl 12261
law 12264
subst 12263 576 11509 11842 12265
* 1 11438
= 11439 12267
= 781 1
+ 11934 51
+ 11938 51
= 12271 1
+ 51 11933
+ 1 12273
+ 5 223
+ 51 8
= 12275 12276
spec 34 1 1571
spec 33 51 12278
spec 12277 11933 12279
+ 11933 51
+ 1 12281
+ 11937 51
+ 5 12283
= 12284 8
+ 11937 1
+ 1 11937
= 12286 12287
spec 15 11933 1571
spec 12288 51 12289
refl 12282
law 12291
subst 12285 12281 12273 12290 12292
+ 11938 1
+ 5 12286
= 12294 12295
spec 22 11933 10765
spec 12296 51 12297
subst 12272 12282 12274 12293 12298
subst 12272 12274 11935 12280 12299
s 11934
= 1 12271
+ 11934 0
s 12303
+ 11938 0
s 12305
= 12306 193
add0 11934
law 12308
refl 12304
law 12310
subst 12307 12303 11934 12309 12311
addS 11934 0
law 12313
subst 12272 12304 12301 12312 12314
refl 12270
law 12316
subst 12302 12270 12301 12315 12317
= 781 193
= 683 1
* 2301 1
* 3651 5
= 12322 1
+ 55 430
+ 224 11660
= 12325 1
+ 1 430
+ 5 11660
= 12328 8
spec 11836 1 11837
refl 12327
law 12331
subst 12329 430 11933 12330 12332
+ 1 11660
= 12325 12334
refl 12324
law 12336
subst 12335 55 1 11372 12337
subst 12326 12327 11934 12333 12338
* 3651 1
+ 55 11313
= 12340 12341
spec 10985 112 10986
spec 12342 1 12343
subst 12323 12324 11934 12339 12344
= 683 64
refl 365
law 12347
subst 12346 256 2301 2336 12348
subst 12320 12321 11934 12345 12349
refl 575
law 12351
subst 12319 365 11934 12350 12352
subst 12269 12301 12270 12318 12353
subst 12269 12270 11935 12300 12354
refl 577
law 12356
subst 12268 575 11935 12355 12357
subst 11932 12261 11936 12266 12358
subst 11932 11936 11864 12260 12359
refl 578
law 12361
subst 11931 577 11864 12360 12362
subst 11441 11865 11454 11930 12363
subst 11441 11454 582 11860 12364
gen 12365
gen 12366
gen 12367
gen 12368
mp 587 11436 12369
intro 12370
imp 556 10195
all 12372
imp 12373 89
all 12374
imp 12375 89
imp 204 12376
all 12377
spec 12377 1 1571
spec 92 1 1571
mp 92 12379 12380
intro 12381
imp 364 10195
all 12383
imp 12384 89
all 12385
imp 12386 89
imp 219 12387
imp 12377 12388
all 12389
= 7 0
imp 12391 89
all 12392
imp 12393 89
imp 12394 565
all 12395
imp 12396 89
all 12397
imp 12398 89
imp 97 12399
ind 12377
* 6 112
s 12402
* 12403 1
* 380 0
s 12405
= 12404 12406
imp 12407 89
all 12408
imp 12409 89
imp 12394 12410
all 12411
spec 12397 0 1571
spec 181 1 1571
imp 97 186
imp 8769 12415
all 1592
spec 125 193 1571
spec 12417 0 12418
spec 12416 1 12419
mp 12394 12420 1571
mp 97 12421 3834
mp 180 12414 12422
intro 12423
dne 12424
intro 12425
gen 12426
mp 12412 12413 12427
intro 12428
intro 12429
mp 12400 12401 12430
spec 9429 5 9430
mp 102 12432 9432
mp 219 12433 1571
mp 204 1571 12434
= 7 676
imp 12436 89
all 12437
imp 12438 89
* 8894 17
s 12440
= 10205 12441
imp 12442 89
all 12443
imp 12444 89
imp 12439 12445
all 12446
imp 12447 89
all 12448
imp 12449 89
* 517 5
= 12451 10399
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
all 12456
= 113 112
imp 12458 89
all 12459
imp 12460 89
* 632 5
= 12462 10410
imp 12463 89
all 12464
imp 12465 89
imp 12466 89
all 12467
imp 12468 89
imp 10188 12469
imp 2383 12470
imp 8892 12471
imp 8885 12472
imp 8446 8942
imp 421 12474
all 12475
* 800 5
s 10435
= 12477 12478
imp 12479 89
all 12480
imp 12481 89
imp 12482 89
all 12483
imp 12484 89
imp 219 12485
imp 9023 12486
imp 12476 12487
imp 8938 12488
all 12489
= 223 637
imp 12491 89
all 12492
imp 12493 89
= 59 805
imp 12495 89
all 12496
imp 12497 89
imp 501 12498
imp 421 12499
all 12500
* 833 5
* 6571 1
s 12503
= 12502 12504
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
all 12509
imp 12510 89
imp 219 12511
imp 512 12512
imp 12501 12513
imp 12494 12514
all 12515
all 12516
spec 533 112 1571
spec 12517 17 12518
spec 12490 17 12519
spec 12473 5 12520
mp 497 12521 1571
mp 508 12522 1571
spec 92 17 1571
mp 12461 12523 12524
mp 855 12525 1571
= 7 678
imp 12527 89
all 12528
imp 12529 89
* 10528 17
s 12531
= 10560 12532
imp 12533 89
all 12534
imp 12535 89
imp 12530 12536
all 12537
imp 12538 89
all 12539
imp 12540 89
= 7 1143
imp 12542 89
all 12543
imp 12544 89
* 9179 1
* 9210 17
s 12547
= 12546 12548
imp 12549 89
all 12550
imp 12551 89
imp 12545 12552
all 12553
imp 12554 89
all 12555
imp 12556 89
* 127 12532
+ 12558 17
* 10528 12559
s 12560
= 10560 12561
imp 12562 89
all 12563
imp 12564 89
imp 12530 12565
all 12566
* 17 10399
+ 12568 1
spec 12555 12569 1571
* 833 1
= 12571 5
imp 12572 89
all 12573
imp 12574 89
s 10636
* 10254 12576
* 112 12576
+ 12578 5
* 8894 12579
s 12580
= 1 12561
* 10528 1
s 12583
* 127 12584
+ 12585 1
* 10528 12586
s 12587
* 10530 12584
= 12588 12589
* 9210 1
s 12591
* 5 12592
+ 12593 1
* 9210 12594
s 12595
* 9210 5
s 12597
* 12598 12592
= 12596 12599
all 12600
spec 544 8894 1571
spec 12601 112 12602
spec 12590 5 12603
refl 12581
law 12605
subst 12582 12581 12577 12604 12606
imp 4459 89
* 10530 12532
= 10560 12609
imp 12610 89
all 12611
imp 12612 89
* 9210 269
s 12614
= 12571 12615
imp 12616 89
all 12617
imp 12618 89
* 12615 5
= 12571 12620
imp 12621 89
all 12622
imp 12623 89
imp 12619 12624
= 10480 17
imp 12626 89
all 12627
imp 12628 89
= 10480 69
imp 12630 89
all 12631
imp 12632 89
imp 12629 12633
all 12634
* 193 630
s 12636
spec 441 12637 1571
spec 12635 10254 12638
spec 12625 12576 12639
= 7 269
imp 12641 89
all 12642
imp 12643 89
= 12546 12615
imp 12645 89
all 12646
imp 12647 89
imp 10557 12648
spec 12649 1 1571
spec 210 1 1571
spec 209 127 12651
spec 444 1 1571
spec 443 127 12653
mp 12530 12654 1571
mp 8298 12652 12655
mp 12608 12656 1571
mp 12644 12650 12657
mp 10564 12640 12658
mp 12613 1571 12659
intro 12660
* 9210 112
s 12662
* 12615 12663
= 12546 12664
imp 12665 89
all 12666
imp 12667 89
subst 2819 1 127 1571 2823
* 1143 805
s 12670
* 12671 1
= 12672 5
imp 12673 89
all 12674
imp 12675 89
* 12576 10254
= 1 12609
* 10530 1
* 1 10530
= 12679 12680
spec 66 10254 1571
spec 12681 12576 12682
refl 12577
law 12684
subst 12678 12577 12677 12683 12685
* 6522 1
= 12687 12532
imp 12688 89
all 12689
imp 12690 89
= 12672 12663
imp 12692 89
all 12693
imp 12694 89
* 12663 5
= 12672 12696
imp 12697 89
all 12698
imp 12699 89
imp 12695 12700
* 873 838
s 12702
* 12703 1
= 12704 17
imp 12705 89
all 12706
imp 12707 89
= 12704 69
imp 12709 89
all 12710
imp 12711 89
imp 12708 12712
all 12713
spec 441 6470 1571
spec 12714 12576 12715
spec 12701 10254 12716
* 6470 17
= 12718 12576
spec 12689 17 1571
mp 12719 12720 1571
intro 12721
mp 12691 12717 12722
subst 12676 12677 12577 12686 12723
subst 12668 127 1 12669 12724
mp 12613 1571 12725
intro 12726
mp 12608 12661 12727
intro 12728
dne 12729
subst 12575 12577 12581 12607 12730
intro 12731
gen 12732
mp 12567 12570 12733
intro 12734
mp 12557 1571 12735
intro 12736
gen 12737
mp 12454 1571 12738
intro 12739
dne 12740
mp 12541 1571 12741
intro 12742
gen 12743
mp 12457 12526 12744
intro 12745
dne 12746
mp 12450 1571 12747
intro 12748
gen 12749
mp 12375 12435 12750
intro 12751
dne 12752
intro 12753
intro 12754
gen 12755
mp 12390 12431 12756
mp 12378 12382 12757
intro 12758
intro 12759
gen 12760
gen 12761
mp 574 12371 12762
intro 12763
s 148
* 17 12765
+ 12766 5
* 112 12767
s 12768
= 12769 1
* 17 17
* 5 12771
* 1 12772
* 1 17
+ 12774 11466
+ 12773 12775
+ 51 12776
s 486
* 12778 12765
= 1 12779
= 12779 1
+ 51 11466
+ 51 12774
* 12782 12783
+ 51 11444
+ 51 11442
* 12785 12786
= 12787 1
+ 12773 11466
+ 12783 12789
* 5 11447
+ 12791 11444
+ 12786 12792
= 12793 1
+ 12774 12789
+ 51 12795
+ 11442 12792
+ 51 12797
= 12798 223
+ 12791 1
+ 11442 12800
+ 11442 1
+ 12791 12802
= 12801 12803
+ 11467 8
+ 11467 1
+ 5 12806
= 12805 12807
all 12808
spec 34 12774 1571
spec 12809 12773 12810
spec 12804 11466 12811
refl 12796
law 12813
subst 12799 12795 12776 12812 12814
+ 12786 1
+ 51 12802
= 12816 12817
+ 10981 1
= 12819 12276
all 12820
spec 23 51 1571
spec 12821 12774 12822
spec 12818 12789 12823
subst 12794 12796 12777 12815 12824
* 51 12783
* 11466 12783
+ 12826 12827
* 51 12786
* 11444 12786
+ 12829 12830
= 12831 1
+ 12783 12827
+ 12786 12830
= 12834 12816
= 12830 1
+ 11466 12773
+ 11444 1
+ 1 11444
= 12838 12839
spec 15 11466 1571
spec 12840 12773 12841
* 11466 12774
+ 11757 12843
* 11444 51
* 11444 11442
+ 12845 12846
= 12847 1
+ 11466 12843
+ 11444 12846
= 12850 12838
= 12846 1
* 1 12771
* 5 12853
* 5 11446
* 17 12855
= 12856 1
* 64 12771
spec 11766 12771 11767
* 59 12771
* 69 11446
* 1 11446
= 12861 12862
= 70 12774
spec 66 5 1571
spec 12864 1 12865
refl 12860
law 12867
subst 12863 59 64 12866 12868
= 1 12861
* 148 1
* 112 59
= 12871 12872
all 12873
spec 86 5 1571
spec 12874 1 12875
spec 84 12771 12876
subst 12870 12860 12854 12877 12868
subst 12857 12860 12858 12869 12878
subst 12857 12858 12773 12859 12879
* 17 12774
* 5 12881
* 112 11442
* 17 12883
= 12884 70
= 12883 1
* 12774 17
* 11442 1
* 5 430
= 12888 12889
spec 85 17 11310
spec 12890 17 12891
* 70 17
* 148 112
= 12894 11933
= 430 11933
spec 66 17 1571
spec 12896 1 12897
refl 12893
law 12899
subst 12895 70 12774 12898 12900
= 1 12894
spec 11696 1 11697
spec 12873 17 12903
subst 12902 12893 12881 12904 12900
subst 12886 12893 12887 12901 12905
subst 12886 12887 12853 12892 12906
refl 12882
law 12908
subst 12885 12881 12853 12907 12909
* 17 430
= 11784 12911
spec 12874 17 12875
spec 12912 12774 12913
subst 12852 12882 12854 12910 12914
subst 12852 12854 12773 12880 12915
refl 12849
law 12917
subst 12851 12843 12773 12916 12918
+ 1 12846
= 12847 12920
spec 53 11466 1571
refl 12844
law 12923
subst 12921 11757 11466 12922 12924
subst 12848 12849 12837 12919 12925
* 11444 223
+ 12845 11784
= 12927 12928
* 11469 8
* 11469 5
+ 12931 11690
= 12930 12932
all 12933
spec 74 11466 1571
spec 12934 51 12935
spec 12929 12774 12936
subst 12836 12844 12837 12926 12937
subst 12836 12837 12789 12842 12938
refl 12833
law 12940
subst 12835 12827 12789 12939 12941
+ 1 12830
= 12831 12943
= 12829 1
* 51 51
* 51 12774
+ 12946 12947
* 51 11442
+ 12946 12949
= 12950 1
+ 51 12947
+ 51 12949
= 12953 223
spec 56 12774 1571
refl 12952
law 12956
subst 12954 12947 12774 12955 12957
+ 1 12949
= 12950 12959
spec 56 51 1571
refl 12948
law 12962
subst 12960 12946 51 12961 12963
subst 12951 12952 12783 12958 12964
* 51 223
+ 12946 55
= 12966 12967
spec 12245 51 12246
spec 12968 12774 12969
subst 12945 12948 12783 12965 12970
refl 12828
law 12972
subst 12944 12826 12783 12971 12973
subst 12832 12833 12790 12942 12974
* 12785 1
+ 55 11784
= 12976 12977
spec 10985 11466 10986
spec 12978 12783 12979
subst 12788 12828 12790 12975 12980
subst 12788 12790 12777 12825 12981
* 12782 535
* 12785 12765
= 12984 12976
= 12765 1
+ 12774 51
+ 1 11442
= 12802 12988
spec 15 12774 1571
spec 12989 51 12990
s 12774
+ 11442 51
= 1 12993
= 12993 1
+ 12774 0
s 12996
+ 11442 0
s 12998
= 12999 193
add0 12774
law 13001
refl 12997
law 13003
subst 13000 12996 12774 13002 13004
addS 12774 0
law 13006
subst 12995 12997 12992 13005 13007
refl 12987
law 13009
subst 12994 12987 12992 13008 13010
= 12765 193
refl 535
law 13013
subst 13012 70 12774 12898 13014
subst 12986 12992 12987 13011 13015
subst 12986 12987 12783 12991 13016
refl 12983
law 13018
subst 12985 535 12783 13017 13019
* 1 12765
= 12779 13021
= 12778 1
+ 11466 51
spec 12840 51 12841
s 11466
+ 11444 51
= 1 13027
= 13027 1
+ 11466 0
s 13030
+ 11444 0
s 13032
= 13033 193
add0 11466
law 13035
refl 13031
law 13037
subst 13034 13030 11466 13036 13038
addS 11466 0
law 13040
subst 13029 13031 13026 13039 13041
refl 13024
law 13043
subst 13028 13024 13026 13042 13044
= 12778 193
spec 12896 5 12897
refl 540
law 13048
subst 13046 69 11466 13047 13049
subst 13023 13026 13024 13045 13050
subst 13023 13024 12782 13025 13051
refl 541
law 13053
subst 13022 540 12782 13052 13054
subst 12781 12983 12784 13020 13055
subst 12781 12784 12777 12982 13056
subst 12780 541 12777 13057 13054
+ 12776 51
+ 11442 11444
+ 12791 13060
+ 13061 51
= 13062 1
+ 51 12775
+ 12773 13064
+ 12791 223
+ 51 12800
= 13066 13067
* 17 11472
+ 13069 8
+ 13069 1
+ 5 13071
= 13070 13072
all 13073
spec 34 12773 1571
spec 13074 51 13075
spec 13068 12775 13076
+ 12775 51
+ 12773 13078
+ 13060 51
+ 12791 13080
= 13081 12800
= 13080 1
+ 12774 12782
+ 11442 223
= 13085 12817
spec 12809 51 12810
spec 13086 11466 13087
+ 12774 13024
+ 11442 13027
= 13090 12802
refl 13089
law 13092
subst 13091 13024 12782 13025 13093
+ 13060 1
+ 11442 12838
= 13095 13096
+ 11467 5
+ 13098 1
= 13099 12805
all 13100
spec 23 12774 1571
spec 13101 11466 13102
spec 13097 51 13103
subst 13083 13089 13084 13094 13104
subst 13083 13084 13064 13088 13105
refl 13079
law 13107
subst 13082 13078 13064 13106 13108
+ 13061 1
+ 12791 13095
= 13110 13111
+ 13069 5
+ 13113 1
= 13114 13070
all 13115
spec 23 12773 1571
spec 13116 12775 13117
spec 13112 51 13118
subst 13063 13079 13065 13109 13119
subst 13063 13065 12777 13077 13120
s 12776
= 1 13062
+ 12776 0
s 13124
+ 13061 0
s 13126
= 13127 193
add0 12776
law 13129
refl 13125
law 13131
subst 13128 13124 12776 13130 13132
addS 12776 0
law 13134
subst 13063 13125 13122 13133 13135
refl 13059
law 13137
subst 13123 13059 13122 13136 13138
= 12769 193
= 12768 1
* 1 11466
+ 13142 5
+ 1 13143
* 17 13144
* 5 11444
+ 13146 17
+ 5 13147
* 112 13148
= 13149 1
* 17 13143
+ 70 13151
* 112 13147
+ 148 13153
= 13154 1
+ 12774 13151
+ 11442 13153
= 13157 12802
= 13153 1
* 17 13142
+ 13160 69
* 112 13146
+ 13162 486
= 13163 1
+ 12773 69
+ 12791 486
= 13166 12800
refl 13165
law 13168
subst 13167 69 11466 13047 13169
+ 1 486
= 13163 13171
= 13162 1
* 17 11466
* 1 13174
* 5 12133
= 13176 59
= 12133 1
* 11466 17
spec 12912 17 12913
* 69 17
= 12139 11933
refl 13181
law 13183
subst 13182 69 11466 13047 13184
= 1 12139
* 486 1
* 112 70
= 13187 13188
spec 11696 5 11697
spec 13189 17 13190
subst 13186 13181 13174 13191 13184
subst 13178 13181 13179 13185 13192
subst 13178 13179 12772 13180 13193
refl 13175
law 13195
subst 13177 13174 12772 13194 13196
* 12774 11466
spec 12890 11466 12891
* 70 11466
* 148 11444
= 13201 11445
refl 13200
law 13203
subst 13202 70 12774 12898 13204
= 1 13201
spec 12873 11466 12903
subst 13206 13200 13160 13207 13204
subst 13173 13200 13198 13205 13208
subst 13173 13198 13175 13199 13209
subst 13173 13175 12773 13197 13210
refl 13161
law 13212
subst 13172 13160 12773 13211 13213
subst 13164 13165 12789 13170 13214
+ 13146 1
* 112 13216
+ 13162 430
= 13217 13218
spec 11663 13142 11664
spec 13219 5 13220
subst 13159 13161 12789 13215 13221
refl 13156
law 13223
subst 13158 13151 12789 13222 13224
+ 1 13153
= 13154 13226
refl 13152
law 13228
subst 13227 70 12774 12898 13229
subst 13155 13156 12795 13225 13230
spec 11663 1 11664
spec 10831 13143 13232
subst 13150 13152 12795 13231 13233
subst 13150 12795 12776 12812 13234
= 12768 430
= 12767 1
+ 13143 1
+ 13147 5
= 13239 1
+ 13142 13
+ 13146 8
+ 5 13216
= 13242 13243
* 17 11469
+ 13245 8
+ 13245 1
+ 5 13247
= 13246 13248
all 13249
spec 34 13142 1571
spec 13250 1 13251
spec 13244 5 13252
+ 13142 8
+ 13146 18
= 13255 13216
refl 13254
law 13257
subst 13256 8 13 11022 13258
+ 13147 1
+ 13146 25
= 13260 13261
+ 13245 5
+ 13263 1
= 13264 13246
all 13265
spec 23 13142 1571
spec 13266 5 13267
spec 13262 1 13268
subst 13240 13254 13241 13259 13269
subst 13240 13241 13144 13253 13270
= 12767 13
= 12766 1
* 5 12783
* 17 12786
= 13275 1
+ 5 13142
spec 10166 13142 10167
* 5 12774
+ 10815 13279
* 17 11442
+ 10818 13281
= 13282 1
+ 5 13279
+ 17 13281
= 13285 25
= 13281 1
* 64 17
spec 11766 17 11767
* 59 17
* 69 112
= 13291 11933
refl 13290
law 13293
subst 13292 59 64 12866 13294
= 1 13291
spec 84 17 12876
subst 13296 13290 13279 13297 13294
subst 13287 13290 13288 13295 13298
subst 13287 13288 13142 13289 13299
refl 13284
law 13301
subst 13286 13279 13142 13300 13302
+ 1 13281
= 13282 13304
refl 13280
law 13306
subst 13305 10815 5 10841 13307
subst 13283 13284 13277 13303 13308
spec 10848 12774 10849
subst 13276 13280 13277 13309 13310
subst 13276 13277 13143 13278 13311
= 12766 70
refl 536
law 13314
subst 13313 535 12783 13017 13315
subst 13273 13274 13143 13312 13316
refl 537
law 13318
subst 13272 536 13143 13317 13319
subst 13237 13238 13144 13271 13320
refl 538
law 13322
subst 13236 537 13144 13321 13323
subst 13141 13145 12776 13235 13324
refl 539
law 13326
subst 13140 538 12776 13325 13327
subst 12770 13122 13059 13139 13328
subst 12770 13059 12777 13121 13329
subst 12770 12777 541 13058 13330
gen 13331
gen 13332
gen 13333
mp 545 12764 13334
intro 13335
* 5111 5
* 6470 1
s 13338
= 13337 13339
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
= 58 269
imp 13347 89
all 13348
spec 8891 193 1571
spec 336 1 1571
mp 336 13350 13351
imp 750 186
imp 8731 13353
spec 12417 17 12418
spec 13354 112 13355
+ 193 5
= 13357 17
spec 554 5 1571
+ 6 17
= 13360 1
+ 51 13
+ 168 5
= 1 13363
= 13363 1
+ 3711 5
= 13366 1
+ 51 18
= 13368 223
refl 12276
law 13370
subst 13369 8 13 11022 13371
+ 3711 1
+ 51 25
= 13373 13374
spec 12821 5 12822
spec 13375 1 13376
subst 13367 12276 13362 13372 13377
= 13363 13
= 168 1
+ 5 51
spec 10166 51 10167
= 1 3734
= 3734 1
+ 5 0
s 13385
= 3740 193
add0 5
law 13388
refl 13386
law 13390
subst 13387 13385 5 13389 13391
addS 5 0
law 13393
subst 13384 13386 6 13392 13394
refl 13381
law 13396
subst 13383 13381 6 13395 13397
subst 13380 13381 10981 13382 13398
refl 7
law 13400
subst 13379 6 10981 13399 13401
subst 13365 12819 13362 13378 13402
subst 13364 7 13362 13403 13401
+ 223 5
spec 12821 1 12822
spec 12820 5 13406
= 13360 42
= 6 1
+ 1 51
spec 15 1 1571
spec 14 51 13411
= 1 13381
= 13381 1
+ 1 0
s 13415
= 13386 193
add0 1
law 13418
refl 13416
law 13420
subst 13417 13415 1 13419 13421
addS 1 0
law 13423
subst 13414 13416 193 13422 13424
refl 13410
law 13426
subst 13413 13410 193 13425 13427
subst 13409 13410 223 13412 13428
refl 13357
law 13430
subst 13408 193 223 13429 13431
subst 13361 13405 13362 13407 13432
subst 13361 13362 7 13404 13433
subst 13361 7 17 1571 13434
mp 13358 13359 13435
intro 13436
mp 556 13356 13437
mp 1752 13438 1571
mp 10188 13352 13439
* 5194 5
s 12687
= 13441 13442
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
all 13447
imp 13448 89
* 5111 1
* 5110 5110
* 5110 13451
s 13452
= 13450 13453
imp 13454 89
all 13455
= 223 5110
imp 13457 89
all 13458
imp 13459 89
spec 484 513 1571
= 223 683
imp 13462 89
all 13463
imp 13464 89
imp 421 13465
imp 10347 13466
spec 428 168 1571
spec 13467 269 13468
mp 10343 13469 10378
mp 8938 13470 1571
mp 13460 13461 13471
* 5248 5
s 12672
= 13473 13474
imp 13475 89
all 13476
imp 13477 89
imp 13478 89
all 13479
imp 13480 89
* 676 17
* 676 5193
* 13482 13483
+ 13484 5
* 5194 13485
= 13486 13442
imp 13487 89
all 13488
imp 13489 89
* 256 5110
* 2634 13491
+ 13492 1
spec 13479 13493 1571
* 5111 13493
* 6470 13492
s 13496
= 13495 13497
spec 13488 13492 1571
= 13486 1
* 5111 13492
+ 13501 13450
* 5194 13484
+ 13503 13441
= 13504 1
+ 13501 13453
* 5193 5193
* 5193 13507
s 13508
+ 13503 13509
= 13510 1
* 631 13492
s 13512
+ 13501 13513
* 7066 13484
s 13515
+ 13503 13516
= 13517 1
+ 5111 631
* 13519 13492
s 13520
+ 5194 7066
* 13522 13484
s 13523
* 1 13484
s 13525
= 13524 13526
= 1 6522
= 6522 1
+ 256 168
* 13530 630
s 13531
+ 676 256
* 13533 637
s 13534
= 13535 1
+ 5110 631
s 13537
= 1 13522
+ 5194 1
+ 5193 1
s 13541
= 13540 13542
spec 11 5110 1571
spec 13543 631 13544
refl 13519
law 13546
subst 13539 13519 13538 13545 13547
= 13535 193
* 13533 1
+ 686 365
= 13550 13551
+ 678 5
* 13553 1
+ 9640 59
= 13554 13555
all 13556
spec 80 256 1571
spec 13557 168 13558
spec 13552 630 13559
refl 13532
law 13561
subst 13549 13531 13537 13560 13562
subst 13536 13538 13519 13548 13563
* 1 637
s 13565
= 6522 13566
+ 256 17
s 13568
= 1 13533
addS 256 17
law 13571
refl 13530
law 13573
subst 13570 13530 13569 13572 13574
+ 676 112
= 1 13576
refl 13568
law 13578
subst 13577 13568 127 1571 13579
subst 2694 127 13568 13580 2696
subst 10993 13569 13530 13575 13581
refl 6470
law 13583
subst 13567 676 13530 13582 13584
subst 13529 13532 13519 13564 13585
subst 13528 6470 13519 13586 13584
refl 13521
law 13588
subst 13527 13519 6470 13587 13589
+ 13501 13512
s 13591
+ 13503 13515
s 13593
= 13594 193
= 1 13523
* 13522 1
* 5194 1
* 7066 1
+ 13598 13599
= 13597 13600
+ 5248 5
* 13602 1
* 5248 1
+ 13604 59
= 13603 13605
all 13606
spec 80 5111 1571
spec 13607 631 13608
spec 13601 13492 13609
refl 13520
law 13611
subst 13596 13520 13591 13610 13612
refl 13592
law 13614
subst 13595 13591 13520 13613 13615
addS 13501 13512
law 13617
subst 13518 13592 13521 13616 13618
subst 13518 13521 13497 13590 13619
+ 13503 193
= 13510 13621
= 1 13515
= 13515 1
* 168 2634
* 630 13491
* 13625 13626
* 637 13483
* 1 13628
= 13629 13508
* 256 13482
= 1 13631
= 13631 1
* 168 5
* 256 13634
* 256 17
* 676 13636
= 13637 686
refl 13635
law 13639
subst 13638 13634 630 1571 13640
+ 13146 11442
+ 11466 13642
+ 5 13643
= 1 13637
= 13637 1
+ 5 11466
* 2301 13647
* 3651 11449
= 13649 1
+ 13647 13642
+ 11449 1
+ 17 12838
= 13652 13653
spec 10722 11466 10723
spec 13654 13642 13655
* 51 13647
* 112 13647
+ 13657 13658
* 51 11449
* 127 11449
+ 13660 13661
= 13662 1
+ 13647 13658
+ 11449 13661
= 13665 13652
= 13661 1
+ 11442 13146
+ 1 11467
= 12806 13669
spec 15 11442 1571
spec 13670 13146 13671
* 112 11466
+ 148 13673
* 127 11444
+ 146 13675
= 13676 1
+ 11442 13673
+ 11467 13675
= 13679 12806
= 13675 1
* 5 486
* 17 11437
= 13683 70
refl 13682
law 13685
subst 13684 486 11444 11838 13686
* 11442 17
* 11467 1
* 17 11313
= 13689 13690
spec 12874 112 12875
spec 13691 17 13692
* 148 17
* 146 112
= 13695 11933
refl 13694
law 13697
subst 13696 148 11442 12174 13698
= 1 13695
* 146 1
* 127 70
= 13701 13702
spec 12149 5 12150
spec 13703 17 13704
subst 13700 13694 13673 13705 13698
subst 13681 13694 13688 13699 13706
subst 13681 13688 13682 13693 13707
subst 13681 13682 13146 13687 13708
refl 13678
law 13710
subst 13680 13673 13146 13709 13711
+ 1 13675
= 13676 13713
refl 13674
law 13715
subst 13714 148 11442 12174 13716
subst 13677 13678 13668 13712 13717
* 127 25
+ 146 11313
= 13719 13720
* 269 8
+ 11315 10978
= 13722 13723
all 13724
spec 74 112 1571
spec 13725 5 13726
spec 13721 11466 13727
subst 13667 13674 13668 13718 13728
subst 13667 13668 13642 13672 13729
refl 13664
law 13731
subst 13666 13658 13642 13730 13732
+ 1 13661
= 13662 13734
= 13660 1
* 51 11466
+ 224 13737
+ 6022 12220
= 13739 1
+ 5 13737
+ 17 12220
= 13742 25
spec 56 11466 1571
refl 13741
law 13745
subst 13743 13737 11466 13744 13746
+ 1 12220
= 13739 13748
refl 13738
law 13750
subst 13749 224 5 12234 13751
subst 13740 13741 13647 13747 13752
spec 12241 11466 12247
subst 13736 13738 13647 13753 13754
refl 13659
law 13756
subst 13735 13657 13647 13755 13757
subst 13663 13664 13651 13733 13758
spec 12342 13647 12343
subst 13650 13659 13651 13759 13760
subst 13650 13651 13644 13656 13761
* 2301 13634
* 3651 13636
= 13764 12340
= 13636 1
* 3711 5
* 2301 17
= 13768 1
+ 224 69
+ 6022 486
= 13771 1
+ 5 69
+ 17 486
= 13774 25
refl 13773
law 13776
subst 13775 69 11466 13047 13777
= 13771 13171
refl 13770
law 13780
subst 13779 224 5 12234 13781
subst 13772 13773 13647 13778 13782
= 12321 12324
spec 10985 17 10986
spec 13784 5 13785
subst 13769 13770 13647 13783 13786
= 13636 12774
refl 13634
law 13789
subst 13788 168 3711 3751 13790
subst 13766 13767 13647 13787 13791
refl 13763
law 13793
subst 13765 13634 13647 13792 13794
* 1 13636
= 13637 13796
subst 13797 256 2301 2336 13640
subst 13646 13763 13648 13795 13798
subst 13646 13648 13644 13762 13799
subst 13645 13635 13644 13800 13640
+ 5 11442
* 3711 13802
+ 17 11467
* 2301 13804
= 13805 1
+ 11466 13146
+ 13802 13807
+ 11444 13245
+ 13804 13809
= 13810 1
+ 11442 13807
+ 5 13812
+ 11467 13809
+ 17 13814
= 13815 25
= 13814 1
+ 11466 13668
+ 11467 13245
+ 11444 13819
= 13820 12838
refl 13818
law 13822
subst 13821 13668 13642 13672 13823
+ 11467 12838
+ 11444 12806
= 13825 13826
+ 11576 8
+ 11576 1
+ 5 13829
= 13828 13830
all 13831
spec 34 11442 1571
spec 13832 11466 13833
spec 13827 13146 13834
subst 13817 13818 13643 13824 13835
refl 13813
law 13837
subst 13816 13812 13643 13836 13838
+ 13804 1
+ 17 12806
= 13840 13841
spec 10722 11442 10723
spec 13842 13807 13843
subst 13811 13813 13644 13839 13844
* 51 13802
* 17 13802
+ 13846 13847
* 51 13804
* 112 13804
+ 13849 13850
= 13851 1
+ 13802 13847
+ 13804 13850
= 13854 13840
= 13850 1
+ 69 13281
* 112 11467
+ 486 13858
= 13859 1
+ 11466 13281
+ 11444 13858
= 13862 12838
= 13858 1
* 11466 112
spec 12912 112 12913
* 486 127
= 13867 11305
refl 13291
law 13869
subst 13868 69 11466 13047 13870
= 1 13867
spec 13189 112 13190
subst 13872 13291 13281 13873 13870
subst 13864 13291 13865 13871 13874
subst 13864 13865 13146 13866 13875
refl 13861
law 13877
subst 13863 13281 13146 13876 13878
+ 1 13858
= 13859 13880
refl 13857
law 13882
subst 13881 69 11466 13047 13883
subst 13860 13861 13807 13879 13884
* 112 25
+ 486 430
= 13886 13887
spec 11663 5 11664
spec 13888 11442 13889
subst 13856 13857 13807 13885 13890
refl 13853
law 13892
subst 13855 13847 13807 13891 13893
+ 1 13850
= 13851 13895
= 13849 1
+ 224 12949
* 51 11467
+ 6022 13899
= 13900 1
+ 5 12949
+ 17 13899
= 13903 25
spec 56 11442 1571
refl 13902
law 13906
subst 13904 12949 11442 13905 13907
+ 1 13899
= 13900 13909
refl 13898
law 13911
subst 13910 224 5 12234 13912
subst 13901 13902 13802 13908 13913
spec 12241 11442 12247
subst 13897 13898 13802 13914 13915
refl 13848
law 13917
subst 13896 13846 13802 13916 13918
subst 13852 13853 13808 13894 13919
spec 13784 13802 13785
subst 13806 13848 13808 13920 13921
subst 13806 13808 13644 13845 13922
* 3711 2634
* 2301 13482
= 13925 12321
= 13482 1
* 2301 5
* 3651 17
= 13929 1
+ 224 148
+ 6022 146
= 13932 1
+ 5 148
+ 17 146
= 13935 25
refl 13934
law 13937
subst 13936 148 11442 12174 13938
+ 1 146
= 13932 13940
refl 13931
law 13942
subst 13941 224 5 12234 13943
subst 13933 13934 13802 13939 13944
spec 12342 5 12343
subst 13930 13931 13802 13945 13946
= 13482 12774
refl 2634
law 13949
subst 13948 256 2301 2336 13950
subst 13927 13928 13802 13947 13951
refl 13924
law 13953
subst 13926 2634 13802 13952 13954
* 1 13482
= 13631 13956
refl 13625
law 13958
subst 13957 168 3711 3751 13959
subst 13633 13924 13803 13955 13960
subst 13633 13803 13644 13923 13961
subst 13633 13644 13635 13801 13962
subst 13633 13635 5110 13641 13963
subst 13632 13625 5110 13964 13959
* 5193 1
= 13966 13508
= 1 13628
= 13628 1
* 630 256
* 13970 5110
* 637 676
* 13972 5193
* 1 5193
= 13973 13974
* 637 1
= 13976 13565
spec 66 630 1571
spec 13977 256 13978
refl 13971
law 13980
subst 13975 13970 5110 13979 13981
= 1 13973
* 13972 1
* 637 686
= 13984 13985
* 805 5
* 13987 1
* 805 59
= 13988 13989
all 13990
spec 86 630 1571
spec 13991 256 13992
spec 13986 5110 13993
subst 13983 13971 13626 13994 13981
subst 13969 13971 13451 13982 13995
refl 13626
law 13997
subst 13968 13626 13451 13996 13998
refl 13452
law 14000
subst 13967 13451 13626 13999 14001
subst 13630 5110 13625 13965 14002
* 13482 1
* 7066 14004
* 13631 13976
= 14005 14006
* 7085 59
* 805 1
* 683 14009
= 14008 14010
all 14011
* 4889 59
* 921 70
= 14013 14014
all 14015
all 14016
spec 492 168 1571
spec 14017 630 14018
spec 14012 2634 14019
spec 14007 13491 14020
subst 13624 13627 13452 14003 14021
refl 13512
law 14023
subst 13623 13512 13452 14022 14024
refl 13506
law 14026
subst 13622 13452 13512 14025 14027
subst 13511 13514 13497 13620 14028
+ 13503 1
= 13504 14030
refl 13502
law 14032
subst 14031 13450 13453 1571 14033
subst 13505 13506 13497 14029 14034
+ 13484 1
* 5194 14036
+ 13503 13598
= 14037 14038
* 5248 8
+ 13473 13604
= 14040 14041
all 14042
spec 74 5111 1571
spec 14043 13492 14044
spec 14039 1 14045
subst 13500 13502 13497 14035 14046
mp 13498 13499 14047
intro 14048
mp 13490 13494 14049
intro 14050
mp 13481 1571 14051
intro 14052
gen 14053
mp 13456 13472 14054
intro 14055
dne 14056
mp 13449 1571 14057
intro 14058
gen 14059
mp 13349 13440 14060
intro 14061
dne 14062
mp 13346 1571 14063
intro 14064
gen 14065
mp 218 1571 14066
intro 14067
dne 14068
intro 14069
intro 14070
intro 14071
intro 14072
gen 14073
gen 14074
gen 14075
gen 14076
mp 534 13336 14077
intro 14078
* 11437 69
= 14080 1
* 112 83
* 112 69
* 127 14083
= 14084 1
* 112 11765
* 146 148
= 1 14087
spec 13703 70 13704
refl 488
law 14090
subst 14088 488 14086 14089 14091
= 14084 11313
= 14083 1
* 17 148
= 1 14095
= 14095 1
= 14095 70
refl 11765
law 14099
subst 14098 70 12774 12898 14100
subst 14097 13279 13142 13300 14101
subst 14096 11765 13142 14102 14100
* 17 64
= 13673 1
* 1 69
= 13682 59
refl 14106
law 14108
subst 14107 69 11466 13047 14109
* 12774 5
spec 12890 5 12891
* 70 5
= 13694 12774
refl 14113
law 14115
subst 14114 70 12774 12898 14116
= 1 13694
spec 12873 5 12903
subst 14118 14113 14104 14119 14116
subst 14105 14113 14111 14117 14120
subst 14105 14111 14106 14112 14121
subst 14105 14106 13142 14110 14122
= 14083 430
refl 83
law 14125
subst 14124 59 64 12866 14126
subst 14094 14104 13142 14123 14127
subst 14094 13142 11765 14103 14128
refl 14082
law 14130
subst 14093 83 11765 14129 14131
subst 14085 14086 488 14092 14132
spec 12148 59 12151
subst 14081 14082 488 14133 14134
gen 14135
gen 14136
gen 14137
gen 14138
mp 493 14079 14139
intro 14140
spec 475 1 1571
mp 421 14142 1571
* 168 1
* 17 12771
s 14145
= 14144 14146
imp 14147 89
all 14148
imp 14149 89
s 59
* 6 14151
= 14152 479
spec 14148 14151 1571
s 64
* 193 14155
* 1 1
* 1 14157
s 14158
= 14156 14159
subst 3800 5 193 1571 3832
* 6 5
s 14162
* 2693 14163
= 14164 1
+ 14157 14158
+ 14157 14166
+ 14157 14167
+ 1 14168
+ 1 14169
+ 1 14170
+ 51 14171
+ 51 14172
* 193 193
* 193 14174
s 14175
* 6 6
* 6 14177
s 14178
= 1 14179
= 14179 1
+ 14172 51
+ 477 478
+ 477 14183
+ 477 14184
+ 5 14185
+ 5 14186
+ 5 14187
+ 51 14188
+ 14189 51
= 14190 1
+ 14171 51
+ 51 14192
+ 14188 51
+ 51 14194
= 14195 223
= 14194 1
+ 51 14170
+ 1 14198
spec 12277 14170 12279
+ 14170 51
+ 1 14201
+ 14187 51
+ 5 14203
= 14204 8
= 14203 1
+ 51 14169
+ 1 14207
spec 12277 14169 12279
+ 14169 51
+ 1 14210
+ 14186 51
+ 5 14212
= 14213 8
= 14212 1
+ 51 14168
+ 1 14216
spec 12277 14168 12279
+ 14168 51
+ 1 14219
+ 14185 51
+ 5 14221
= 14222 8
= 14221 1
+ 51 14167
+ 14157 14225
+ 477 223
+ 477 1
+ 51 14228
= 14227 14229
+ 12771 8
+ 12771 1
+ 5 14232
= 14231 14233
all 14234
spec 34 14157 1571
spec 14235 51 14236
spec 14230 14167 14237
+ 14167 51
+ 14157 14239
+ 14184 51
+ 477 14241
= 14242 14228
= 14241 1
+ 51 14166
+ 14157 14245
spec 14230 14166 14237
+ 14166 51
+ 14157 14248
+ 14183 51
+ 477 14250
= 14251 14228
= 14250 1
+ 51 14158
+ 14157 14254
spec 14230 14158 14237
+ 14158 51
+ 14157 14257
+ 478 51
+ 477 14259
= 14260 14228
+ 478 1
+ 1 478
= 14262 14263
spec 15 14158 1571
spec 14264 51 14265
refl 14258
law 14267
subst 14261 14257 14254 14266 14268
+ 14183 1
+ 477 14262
= 14270 14271
+ 12771 5
+ 14273 1
= 14274 14231
all 14275
spec 23 14157 1571
spec 14276 14158 14277
spec 14272 51 14278
subst 14253 14258 14255 14269 14279
subst 14253 14255 14245 14256 14280
refl 14249
law 14282
subst 14252 14248 14245 14281 14283
+ 14184 1
+ 477 14270
= 14285 14286
spec 14276 14166 14277
spec 14287 51 14288
subst 14244 14249 14246 14284 14289
subst 14244 14246 14225 14247 14290
refl 14240
law 14292
subst 14243 14239 14225 14291 14293
+ 14185 1
+ 477 14285
= 14295 14296
spec 14276 14167 14277
spec 14297 51 14298
subst 14224 14240 14226 14294 14299
subst 14224 14226 14216 14238 14300
refl 14220
law 14302
subst 14223 14219 14216 14301 14303
+ 14186 1
+ 5 14295
= 14305 14306
spec 22 14168 10765
spec 14307 51 14308
subst 14215 14220 14217 14304 14309
subst 14215 14217 14207 14218 14310
refl 14211
law 14312
subst 14214 14210 14207 14311 14313
+ 14187 1
+ 5 14305
= 14315 14316
spec 22 14169 10765
spec 14317 51 14318
subst 14206 14211 14208 14314 14319
subst 14206 14208 14198 14209 14320
refl 14202
law 14322
subst 14205 14201 14198 14321 14323
+ 14188 1
+ 5 14315
= 14325 14326
spec 22 14170 10765
spec 14327 51 14328
subst 14197 14202 14199 14324 14329
subst 14197 14199 14172 14200 14330
refl 14193
law 14332
subst 14196 14192 14172 14331 14333
+ 14189 1
+ 51 14325
= 14335 14336
spec 12821 14171 12822
spec 14337 51 14338
subst 14191 14193 14173 14334 14339
s 14172
= 1 14190
+ 14172 0
s 14343
+ 14189 0
s 14345
= 14346 193
add0 14172
law 14348
refl 14344
law 14350
subst 14347 14343 14172 14349 14351
addS 14172 0
law 14353
subst 14191 14344 14341 14352 14354
refl 14182
law 14356
subst 14342 14182 14341 14355 14357
= 14179 193
= 14178 1
+ 1 14157
+ 1 14361
+ 51 14362
* 223 14363
+ 5 477
+ 5 14365
+ 51 14366
* 10981 14367
= 14368 1
+ 1 14167
+ 14363 14370
+ 5 14184
+ 14367 14372
= 14373 1
+ 14362 14370
+ 51 14375
+ 14366 14372
+ 51 14377
= 14378 223
= 14377 1
+ 14361 14370
+ 1 14381
+ 14365 14372
+ 5 14383
= 14384 8
= 14383 1
+ 14157 14370
+ 1 14387
+ 477 14372
+ 5 14389
= 14390 8
+ 477 8
+ 5 14228
= 14392 14393
spec 14235 1 14236
spec 14394 14167 14395
refl 14388
law 14397
subst 14391 14387 14169 14396 14398
+ 14365 1
= 14400 14393
spec 22 14157 10765
spec 14401 14370 14402
subst 14386 14388 14170 14399 14403
refl 14382
law 14405
subst 14385 14381 14170 14404 14406
+ 14366 1
+ 5 14400
= 14408 14409
spec 22 14361 10765
spec 14410 14370 14411
subst 14380 14382 14171 14407 14412
refl 14376
law 14414
subst 14379 14375 14171 14413 14415
+ 14367 1
+ 51 14408
= 14417 14418
spec 12821 14362 12822
spec 14419 14370 14420
subst 14374 14376 14172 14416 14421
* 51 14363
* 1 14363
+ 14423 14424
* 51 14367
* 5 14367
+ 14426 14427
= 14428 1
+ 14363 14424
+ 14367 14427
= 14431 14417
= 14427 1
* 1 14362
+ 52 14434
* 5 14366
+ 10815 14436
= 14437 1
+ 1 14434
+ 5 14436
= 14440 8
= 14436 1
* 1 14361
+ 14157 14443
* 5 14365
+ 477 14445
= 14446 14228
* 5 8
+ 477 59
= 14448 14449
spec 73 1 10869
spec 14450 14157 14451
refl 14444
law 14453
subst 14447 14443 14166 14452 14454
spec 14450 14361 14451
subst 14442 14444 14167 14455 14456
refl 14439
law 14458
subst 14441 14434 14167 14457 14459
+ 1 14436
= 14437 14461
refl 14435
law 14463
subst 14462 52 1 10877 14464
subst 14438 14439 14370 14460 14465
spec 10884 14362 10885
subst 14433 14435 14370 14466 14467
refl 14430
law 14469
subst 14432 14424 14370 14468 14470
+ 1 14427
= 14428 14472
= 14426 1
* 51 14362
+ 12946 14475
* 51 14366
+ 12946 14477
= 14478 1
+ 51 14475
+ 51 14477
= 14481 223
= 14477 1
* 51 14361
+ 55 14484
* 51 14365
+ 224 14486
= 14487 1
+ 1 14484
+ 5 14486
= 14490 8
= 14486 1
* 51 14157
+ 55 14493
* 51 477
+ 224 14495
= 14496 1
+ 1 14493
+ 5 14495
= 14499 8
spec 56 14157 1571
refl 14498
law 14502
subst 14500 14493 14157 14501 14503
+ 1 14495
= 14496 14505
refl 14494
law 14507
subst 14506 55 1 11372 14508
subst 14497 14498 14361 14504 14509
spec 12245 1 12246
spec 12244 14157 14511
subst 14492 14494 14361 14510 14512
refl 14489
law 14514
subst 14491 14484 14361 14513 14515
+ 1 14486
= 14487 14517
refl 14485
law 14519
subst 14518 55 1 11372 14520
subst 14488 14489 14362 14516 14521
spec 12244 14361 14511
subst 14483 14485 14362 14522 14523
refl 14480
law 14525
subst 14482 14475 14362 14524 14526
+ 1 14477
= 14478 14528
refl 14476
law 14530
subst 14529 12946 51 12961 14531
subst 14479 14480 14363 14527 14532
spec 12968 14362 12969
subst 14474 14476 14363 14533 14534
refl 14425
law 14536
subst 14473 14423 14363 14535 14537
subst 14429 14430 14371 14471 14538
spec 10985 1 10986
spec 10984 14363 14540
subst 14369 14425 14371 14539 14541
subst 14369 14371 14172 14422 14542
* 223 14174
* 10981 14177
= 14545 10982
= 14177 1
* 223 223
* 10981 10981
= 14549 1
+ 223 14361
spec 12820 14361 13406
* 1 223
+ 12966 14553
* 51 10981
* 5 10981
+ 14555 14556
= 14557 1
+ 223 14553
+ 10981 14556
= 14560 12819
= 14556 1
+ 52 14157
+ 10815 477
+ 1 477
= 14564 14565
refl 14563
law 14567
subst 14566 52 1 10877 14568
spec 10884 1 10885
subst 14562 14563 14361 14569 14570
refl 14559
law 14572
subst 14561 14553 14361 14571 14573
+ 1 14556
= 14557 14575
= 14555 1
+ 12946 224
= 14578 1
+ 51 55
+ 51 224
= 14581 223
refl 14580
law 14583
subst 14582 55 1 11372 14584
+ 1 224
= 14578 14586
refl 12967
law 14588
subst 14587 12946 51 12961 14589
subst 14579 14580 223 14585 14590
spec 12968 1 12969
subst 14577 12967 223 14591 14592
refl 14554
law 14594
subst 14576 12966 223 14593 14595
subst 14558 14559 14551 14574 14596
spec 10984 223 14540
subst 14550 14554 14551 14597 14598
subst 14550 14551 14363 14552 14599
* 223 193
* 10981 6
= 14602 10982
refl 14601
law 14604
subst 14603 193 223 13429 14605
* 1 6
= 14177 14607
refl 14174
law 14609
subst 14608 193 223 13429 14610
subst 14547 14601 14548 14606 14611
subst 14547 14548 14363 14600 14612
refl 14544
law 14614
subst 14546 14174 14363 14613 14615
* 1 14177
= 14178 14617
refl 14175
law 14619
subst 14618 193 223 13429 14620
subst 14360 14544 14364 14616 14621
subst 14360 14364 14172 14543 14622
refl 14176
law 14624
subst 14359 14175 14172 14623 14625
subst 14181 14341 14182 14358 14626
subst 14181 14182 14173 14340 14627
subst 14180 14176 14173 14628 14625
+ 51 223
+ 51 14361
* 14630 14631
+ 51 10981
+ 51 14365
* 14633 14634
= 14635 1
+ 1 14370
+ 51 14637
+ 14631 14638
+ 5 14372
+ 51 14640
+ 14634 14641
= 14642 1
+ 14361 14638
+ 51 14644
+ 14365 14641
+ 51 14646
= 14647 223
= 14646 1
+ 14157 14638
+ 1 14650
+ 477 14641
+ 5 14652
= 14653 8
= 14652 1
+ 14157 14637
+ 51 14656
+ 477 14640
+ 51 14658
= 14659 223
= 14658 1
spec 14394 14370 14395
subst 14661 14388 14170 14399 14662
refl 14657
law 14664
subst 14660 14656 14170 14663 14665
spec 14230 14637 14237
subst 14655 14657 14198 14666 14667
refl 14651
law 14669
subst 14654 14650 14198 14668 14670
spec 14401 14638 14402
subst 14649 14651 14199 14671 14672
subst 14649 14199 14172 14200 14673
refl 14645
law 14675
subst 14648 14644 14172 14674 14676
+ 14634 1
+ 51 14400
= 14678 14679
spec 12821 14361 12822
spec 14680 14638 14681
subst 14643 14645 14173 14677 14682
* 51 14631
* 223 14631
+ 14684 14685
* 51 14634
* 10981 14634
+ 14687 14688
= 14689 1
+ 14631 14685
+ 14634 14688
= 14692 14678
= 14688 1
+ 1 14166
+ 14631 14695
+ 5 14183
+ 14634 14697
= 14698 1
+ 14361 14695
+ 51 14700
+ 14365 14697
+ 51 14702
= 14703 223
= 14702 1
+ 14157 14695
+ 1 14706
+ 477 14697
+ 5 14708
= 14709 8
spec 14394 14166 14395
refl 14707
law 14712
subst 14710 14706 14370 14711 14713
spec 14401 14695 14402
subst 14705 14707 14637 14714 14715
refl 14701
law 14717
subst 14704 14700 14637 14716 14718
spec 14680 14695 14681
subst 14699 14701 14638 14719 14720
* 1 14631
+ 14684 14722
* 5 14634
+ 14687 14724
= 14725 1
+ 14631 14722
+ 14634 14724
= 14728 14678
= 14724 1
+ 52 14443
+ 10815 14445
= 14732 1
+ 1 14443
+ 5 14445
= 14735 8
refl 14734
law 14737
subst 14736 14443 14166 14452 14738
+ 1 14445
= 14732 14740
refl 14731
law 14742
subst 14741 52 1 10877 14743
subst 14733 14734 14695 14739 14744
spec 10884 14361 10885
subst 14730 14731 14695 14745 14746
refl 14727
law 14748
subst 14729 14722 14695 14747 14749
+ 1 14724
= 14725 14751
= 14687 1
+ 12946 14484
+ 12946 14486
= 14755 1
+ 51 14484
+ 51 14486
= 14758 223
refl 14757
law 14760
subst 14759 14484 14361 14513 14761
= 14755 14517
refl 14754
law 14764
subst 14763 12946 51 12961 14765
subst 14756 14757 14631 14762 14766
spec 12968 14361 12969
subst 14753 14754 14631 14767 14768
refl 14723
law 14770
subst 14752 14684 14631 14769 14771
subst 14726 14727 14696 14750 14772
spec 10984 14631 14540
subst 14694 14723 14696 14773 14774
subst 14694 14696 14638 14721 14775
refl 14691
law 14777
subst 14693 14685 14638 14776 14778
+ 1 14688
= 14689 14780
refl 14686
law 14782
subst 14781 14684 14631 14769 14783
subst 14690 14691 14639 14779 14784
* 14633 1
+ 55 10982
= 14786 14787
spec 10985 223 10986
spec 14788 14631 14789
subst 14636 14686 14639 14785 14790
subst 14636 14639 14173 14683 14791
* 193 1
s 14793
* 14630 14794
* 14633 14163
= 14796 14786
= 14163 1
+ 14361 51
+ 14365 51
= 14800 1
+ 51 14157
+ 1 14802
spec 12277 14157 12279
+ 14157 51
+ 1 14805
+ 477 51
+ 5 14807
= 14808 8
= 14228 14565
spec 15 14157 1571
spec 14810 51 14811
refl 14806
law 14813
subst 14809 14805 14802 14812 14814
spec 14401 51 14402
subst 14801 14806 14803 14815 14816
subst 14801 14803 14631 14804 14817
s 14361
= 1 14800
+ 14361 0
s 14821
+ 14365 0
s 14823
= 14824 193
add0 14361
law 14826
refl 14822
law 14828
subst 14825 14821 14361 14827 14829
addS 14361 0
law 14831
subst 14801 14822 14819 14830 14832
refl 14799
law 14834
subst 14820 14799 14819 14833 14835
= 14163 193
= 14162 1
* 223 1
* 10981 5
= 14840 1
+ 55 14157
+ 224 477
= 14843 14565
refl 14842
law 14845
subst 14844 55 1 11372 14846
spec 10984 1 14540
subst 14841 14842 14361 14847 14848
= 14162 64
refl 14793
law 14851
subst 14850 193 223 13429 14852
subst 14838 14839 14361 14849 14853
refl 14794
law 14855
subst 14837 14793 14361 14854 14856
subst 14798 14819 14799 14836 14857
subst 14798 14799 14631 14818 14858
refl 14795
law 14860
subst 14797 14794 14631 14859 14861
* 1 14163
= 14164 14863
s 193
= 2693 1
+ 223 51
+ 10981 51
= 14868 1
+ 51 13410
+ 51 13381
= 14871 223
refl 14870
law 14873
subst 14872 13410 223 13412 14874
spec 12820 51 13406
subst 14869 14870 14630 14875 14876
s 223
= 1 14868
+ 223 0
s 14880
+ 10981 0
s 14882
= 14883 193
add0 223
law 14885
refl 14881
law 14887
subst 14884 14880 223 14886 14888
addS 223 0
law 14890
subst 14869 14881 14878 14889 14891
refl 14867
law 14893
subst 14879 14867 14878 14892 14894
= 2693 193
refl 14865
law 14897
subst 14896 193 223 13429 14898
subst 14866 14878 14867 14895 14899
subst 14866 14867 14630 14877 14900
* 14865 14794
refl 14902
law 14903
subst 14864 14865 14630 14901 14904
subst 14165 14795 14632 14862 14905
subst 14165 14632 14173 14792 14906
subst 14165 14173 14176 14629 14907
subst 14160 193 5 14161 14908
mp 14153 14154 14909
intro 14910
mp 14150 1571 14911
intro 14912
gen 14913
mp 196 14143 14914
intro 14915
dne 14916
intro 14917
gen 14918
mp 485 14141 14919
intro 14920
spec 198 1 1571
= 0 1
imp 14923 89
imp 421 14924
spec 189 0 1571
spec 14925 1 14926
mp 421 14927 1571
subst 2819 1 0 1571 2823
mp 14923 14928 14929
intro 14930
mp 192 14922 14931
intro 14932
gen 14933
mp 476 14921 14934
intro 14935
= 8 256
imp 14937 89
all 14938
imp 14939 89
imp 14940 460
imp 421 14941
all 14942
imp 14943 464
imp 14944 89
imp 14945 89
imp 421 14946
imp 14947 89
imp 14948 89
all 14949
imp 14950 89
imp 472 14951
all 14952
= 8 0
imp 14954 89
all 14955
imp 14956 89
imp 14957 460
imp 421 14958
all 14959
imp 14960 200
imp 14961 89
imp 14962 89
imp 421 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
ind 472
= 59 168
imp 14970 89
all 14971
imp 14972 89
imp 14957 14973
imp 421 14974
all 14975
imp 102 89
imp 14976 14977
imp 14978 89
imp 14979 89
imp 336 14980
imp 14981 89
spec 14966 193 1571
mp 336 1571 13351
= 223 0
imp 14985 89
all 14986
imp 14987 89
spec 181 0 1571
spec 2246 0 2833
mp 421 14990 1571
mp 14957 14991 1571
mp 14988 14989 14992
intro 14993
dne 14994
intro 14995
intro 14996
gen 14997
mp 14976 1571 14998
mp 102 14999 9432
intro 15000
mp 14979 14984 15001
intro 15002
mp 14982 14983 15003
intro 15004
mp 14968 14969 15005
= 8 676
imp 15007 89
all 15008
imp 15009 89
imp 15010 460
imp 421 15011
all 15012
imp 750 89
imp 15013 15014
imp 15015 89
imp 15016 89
imp 421 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
* 5 168
= 223 15023
imp 15024 89
all 15025
imp 15026 89
* 17 256
= 59 15028
imp 15029 89
all 15030
imp 15031 89
imp 14940 15032
imp 421 15033
all 15034
= 113 15023
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
imp 15035 15040
imp 15041 89
imp 15042 89
imp 15027 15043
imp 15044 89
spec 15020 14607 1571
= 223 168
imp 15047 89
all 15048
imp 15049 89
spec 428 1 1571
spec 427 6 15051
mp 421 15052 1571
spec 336 5 1571
mp 15050 15053 15054
mp 15027 1571 15055
= 1 168
imp 15057 89
= 70 112
imp 15059 89
all 15060
imp 15061 89
= 70 148
imp 15063 89
all 15064
imp 15065 89
imp 15062 15066
spec 441 1 1571
spec 440 5 15068
spec 15067 168 15069
imp 501 549
imp 421 15071
spec 15072 1 1571
mp 421 15073 1571
spec 443 17 12653
spec 209 168 12651
mp 14940 15076 1571
mp 15058 15077 1571
mp 364 15075 15078
mp 456 15074 15079
mp 460 15070 15080
mp 15032 1571 15081
intro 15082
= 64 15023
spec 15030 5 1571
= 12774 15028
subst 2819 1 168 1571 2823
* 1 256
= 365 15088
spec 66 168 1571
spec 15089 5 15090
subst 15086 168 1 15087 15091
mp 15084 15085 15092
intro 15093
mp 15032 1571 15094
intro 15095
mp 15058 15083 15096
intro 15097
dne 15098
intro 15099
intro 15100
gen 15101
mp 15035 1571 15102
= 8 15023
imp 15104 89
all 15105
imp 15106 89
spec 8549 1 8550
spec 10301 14607 15108
mp 121 15109 1571
spec 451 1 1571
spec 450 6 15111
mp 15050 15112 15054
mp 15107 15110 15113
mp 15039 15103 15114
intro 15115
mp 15042 15056 15116
intro 15117
mp 15045 15046 15118
intro 15119
intro 15120
mp 121 1571 1571
intro 15122
intro 15123
mp 465 1571 15124
intro 15125
dne 15126
mp 121 15121 15127
intro 15128
mp 463 1571 1571
intro 15130
intro 15131
mp 465 1571 15132
intro 15133
dne 15134
mp 463 15129 15135
intro 15136
mp 466 1571 1571
intro 15138
intro 15139
mp 468 1571 15140
intro 15141
dne 15142
mp 466 15137 15143
intro 15144
mp 468 1571 8709
intro 15146
dne 15147
mp 421 15145 15148
intro 15149
mp 469 15150 1571
mp 15022 1571 15151
intro 15152
gen 15153
mp 471 1571 15154
intro 15155
dne 15156
intro 15157
gen 15158
mp 14953 15006 15159
gen 15160
mp 474 14936 15161
intro 15162
+ 10818 1
= 15164 69
imp 15165 89
all 15166
imp 15167 89
= 25 10818
imp 15169 89
all 15170
imp 15171 89
= 113 11649
imp 15173 89
all 15174
imp 15175 89
+ 11649 1
= 15177 5
imp 15178 89
all 15179
imp 15180 89
imp 15181 121
imp 15176 15182
spec 10302 10815 10303
spec 15183 59 15184
= 5 10815
spec 3283 10815 3284
= 1 10818
refl 10815
law 15189
subst 15188 10815 5 10841 15190
mp 15186 15187 15191
mp 15172 15185 15192
= 15177 148
imp 15194 89
all 15195
imp 15196 89
imp 421 15197
imp 12461 15198
= 147 11660
imp 15200 89
all 15201
imp 15202 89
imp 108 15203
imp 2383 15204
all 15205
= 1760 112
imp 15207 89
all 15208
imp 15209 89
* 269 17
+ 15211 1
= 15212 148
imp 15213 89
all 15214
imp 15215 89
imp 108 15216
imp 15210 15217
all 15218
all 15219
spec 157 5 1571
spec 15220 5 15221
spec 15206 51 15222
spec 15199 1 15223
mp 8744 15224 8746
mp 421 15225 1571
mp 15168 15193 15226
intro 15227
gen 15228
gen 15229
mp 452 15163 15230
intro 15231
+ 3734 1
= 15233 13381
imp 15234 89
all 15235
imp 15236 89
= 3677 18
imp 15238 89
all 15239
imp 15240 89
imp 15241 3378
all 15242
spec 166 5 1571
spec 15243 1 15244
spec 164 51 15245
= 169 13381
imp 15247 89
all 15248
imp 15249 89
= 15233 168
imp 15251 89
all 15252
imp 15253 89
+ 2304 1
= 15255 256
imp 15256 89
all 15257
imp 15258 89
= 15255 5
imp 15260 89
all 15261
imp 15262 89
imp 1590 15263
imp 15259 15264
+ 2309 1
= 15266 17
imp 15267 89
all 15268
imp 15269 89
= 15266 5
imp 15271 89
all 15272
imp 15273 89
imp 108 15274
imp 15270 15275
all 15276
spec 125 13381 1571
spec 15277 6 15278
spec 15265 13410 15279
= 13381 6
imp 13384 15263
spec 110 13381 1571
spec 15282 6 15283
refl 6
law 15285
subst 15057 6 10981 13399 15286
subst 13384 10981 6 15287 13382
mp 15281 15284 15288
mp 15254 15280 15289
= 7 13381
imp 15291 89
all 15292
imp 15293 89
= 780 168
imp 15295 89
all 15296
imp 15297 89
imp 186 1590
imp 15298 15299
spec 1603 193 1604
spec 15300 13410 15301
mp 173 15302 1571
= 193 13410
imp 13409 186
spec 110 193 1571
spec 15305 13410 15306
subst 13413 13410 223 13412 13427
subst 13409 223 13410 15308 13429
mp 15304 15307 15309
mp 15294 15303 15310
mp 15250 15290 15311
mp 15237 15246 15312
intro 15313
gen 15314
gen 15315
mp 445 15232 15316
intro 15317
= 11313 486
imp 15319 89
all 15320
imp 15321 89
* 112 64
= 15323 69
spec 15320 64 1571
* 127 11466
= 15326 1
* 430 5
* 11660 17
= 15329 12774
refl 15328
law 15331
subst 15330 430 17 1571 15332
= 1 15329
spec 12149 1 12150
spec 11695 5 15335
subst 15334 15328 15323 15336 15332
subst 15327 15328 69 15333 15337
mp 15324 15325 15338
intro 15339
mp 15322 1571 15340
intro 15341
gen 15342
mp 433 1571 15343
intro 15344
dne 15345
intro 15346
gen 15347
gen 15348
gen 15349
mp 442 15318 15350
intro 15351
+ 12946 1
= 15353 69
imp 15354 89
all 15355
imp 15356 89
= 223 12946
imp 15358 89
all 15359
imp 15360 89
= 15353 5
imp 15362 89
all 15363
imp 15364 89
imp 15365 421
imp 15361 15366
spec 2247 12946 2248
spec 15367 59 15368
= 51 12946
= 51 1
imp 15371 421
spec 110 51 1571
spec 15372 12946 15373
= 1 12946
refl 12946
law 15376
subst 15375 12946 51 12961 15377
mp 15370 15374 15378
mp 15361 15369 15379
= 15353 148
imp 15381 89
all 15382
imp 15383 89
imp 421 15384
imp 611 15385
= 10358 11660
imp 15387 89
all 15388
imp 15389 89
imp 108 15390
imp 497 15391
all 15392
spec 10373 5 10374
spec 15393 51 15394
spec 15386 1 15395
mp 417 15396 1571
mp 421 15397 1571
mp 15357 15380 15398
intro 15399
intro 15400
gen 15401
gen 15402
mp 429 15352 15403
intro 15404
imp 393 89
all 15406
= 9450 17
imp 15408 89
all 15409
imp 15410 89
imp 15411 89
imp 731 15412
imp 15413 89
imp 15414 89
all 15415
imp 15416 89
* 193 5
spec 377 15418 1571
spec 15417 17 15419
imp 739 89
all 15421
imp 15422 89
spec 15421 1 1571
imp 9457 739
* 514 1
+ 15426 5
= 15427 630
imp 15428 89
all 15429
imp 15430 89
imp 15431 89
imp 8414 15432
imp 15433 89
imp 15434 8784
all 15435
= 386 637
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 384 15441
imp 15442 89
= 637 395
imp 15444 89
all 15445
imp 15446 89
imp 15447 89
imp 384 15448
imp 15449 89
imp 15443 15450
all 15451
all 15452
spec 406 112 1571
spec 15453 17 15454
spec 15436 5 15455
spec 15425 1 15456
mp 393 15457 1571
mp 402 15424 15458
intro 15459
mp 15423 1571 15460
intro 15461
gen 15462
mp 15407 15420 15463
intro 15464
dne 15465
gen 15466
gen 15467
gen 15468
mp 413 15405 15469
intro 15470
mp 392 1571 9584
intro 15472
dne 15473
mp 384 1571 15474
mp 390 1571 1571
intro 15476
intro 15477
mp 392 1571 15478
intro 15479
dne 15480
spec 273 1 1571
= 1 9597
subst 15483 386 127 1571 9605
subst 5606 386 395 9606 15484
mp 396 15482 15485
intro 15486
mp 275 1571 15487
intro 15488
gen 15489
mp 389 15481 15490
intro 15491
dne 15492
mp 399 15475 15493
intro 15494
intro 15495
gen 15496
gen 15497
gen 15498
gen 15499
mp 407 15471 15500
intro 15501
= 366 168
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
imp 364 15507
imp 15508 89
imp 15509 89
all 15510
imp 15511 89
imp 376 15512
all 15513
= 7 168
imp 15515 89
all 15516
imp 15517 89
+ 14144 5
= 15519 0
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
imp 15518 15524
imp 15525 89
imp 15526 89
all 15527
imp 15528 89
ind 376
+ 58 0
= 15531 0
imp 15532 89
all 15533
imp 15534 89
imp 15535 89
imp 336 15536
imp 15537 89
spec 15527 0 1571
* 193 0
+ 15540 0
= 15541 0
spec 15533 0 1571
* 6 0
+ 15544 0
= 15545 1
mul0 193
law 15547
add0 15540
law 15549
subst 15546 15540 0 15548 15550
mp 15542 15543 15551
intro 15552
mp 15535 14984 15553
intro 15554
mp 15538 15539 15555
intro 15556
mp 15529 15530 15557
+ 686 5
= 15559 256
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 12439 15564
imp 15565 89
imp 15566 89
all 15567
imp 15568 89
mp 370 1571 1571
intro 15570
intro 15571
mp 372 1571 15572
intro 15573
dne 15574
+ 9640 5
= 15576 676
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 12530 15581
imp 15582 89
imp 15583 89
all 15584
imp 15585 89
= 6 256
imp 15587 89
+ 5385 1
= 15589 676
imp 15590 89
all 15591
imp 15592 89
+ 686 168
= 15594 256
imp 15595 89
all 15596
imp 15597 89
imp 15598 89
imp 15593 15599
imp 15600 89
spec 15584 6 1571
imp 13380 89
= 258 5
imp 15604 89
all 15605
imp 15606 89
imp 15603 15607
imp 1590 15608
spec 210 6 1571
spec 15609 256 15610
mp 8752 15611 1571
mp 15588 15612 1571
mp 15593 1571 15613
+ 365 6
= 15615 168
spec 15596 1 1571
+ 683 168
= 15618 1
s 366
s 9627
= 15621 193
refl 15620
law 15623
subst 15622 366 17 1571 15624
addS 365 5
law 15626
subst 15619 15620 168 15625 15627
mp 15616 15617 15628
intro 15629
mp 15598 15614 15630
intro 15631
mp 15601 15602 15632
intro 15633
mp 15586 1571 15634
intro 15635
+ 686 0
= 15637 256
imp 15638 89
all 15639
imp 15640 89
imp 15641 89
imp 10347 15642
imp 15643 89
spec 15584 0 1571
spec 336 112 1571
mp 10347 1571 15646
* 256 193
+ 15648 0
= 15649 168
spec 15639 193 1571
+ 10062 0
= 15652 1
+ 365 256
= 9907 1
+ 64 1
+ 64 168
= 15656 15657
= 1 676
subst 15057 6 256 1571 15286
refl 256
law 15661
subst 15659 256 6 15660 15662
+ 58 6
refl 15664
law 15665
subst 15658 6 256 15663 15666
subst 15655 15615 168 15628 15667
mulS 256 1
law 15669
add0 15648
law 15671
subst 15653 15648 15654 15670 15672
subst 15653 15654 168 15668 15673
mp 15650 15651 15674
intro 15675
mp 15641 15647 15676
intro 15677
mp 15644 15645 15678
intro 15679
mp 15586 1571 15680
intro 15681
mp 15588 15636 15682
intro 15683
dne 15684
mp 15586 1571 15685
intro 15686
gen 15687
mp 369 15575 15688
intro 15689
dne 15690
intro 15691
mp 372 1571 9798
intro 15693
dne 15694
mp 364 15692 15695
mp 15569 1571 15696
intro 15697
gen 15698
mp 375 1571 15699
intro 15700
dne 15701
intro 15702
gen 15703
mp 15514 15558 15704
gen 15705
mp 378 15502 15706
intro 15707
s 239
s 15709
= 15710 231
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 229 15715
imp 15716 89
= 15710 248
imp 15718 89
all 15719
imp 15720 89
imp 15721 89
imp 246 15722
imp 15723 89
= 15710 271
imp 15725 89
all 15726
imp 15727 89
imp 15728 89
imp 268 15729
imp 15730 89
= 15710 286
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 284 15736
imp 15737 89
= 15710 304
imp 15739 89
all 15740
imp 15741 89
imp 15742 89
imp 302 15743
imp 15744 89
imp 15738 15745
imp 15731 15746
imp 341 15747
all 15748
all 15749
all 15750
imp 15724 89
imp 15751 15752
imp 15753 89
imp 15754 89
imp 15724 15755
imp 15756 89
imp 15757 89
imp 15717 15758
imp 15759 89
imp 15760 89
all 15761
imp 15762 89
spec 358 15710 1571
s 12946
= 223 15765
imp 15766 89
all 15767
imp 15768 89
* 1 15765
+ 15770 0
= 15710 15771
imp 15772 89
all 15773
imp 15774 89
imp 15775 89
imp 15769 15776
imp 15777 89
* 239 51
s 15779
= 240 15780
imp 15781 89
all 15782
imp 15783 89
* 1 15780
+ 15785 51
= 15710 15786
imp 15787 89
all 15788
imp 15789 89
imp 15790 89
imp 15784 15791
imp 15792 89
* 256 51
s 15794
= 169 15795
imp 15796 89
all 15797
imp 15798 89
* 1 15795
+ 15800 17
= 15710 15801
imp 15802 89
all 15803
imp 15804 89
imp 15805 89
imp 15799 15806
imp 15807 89
* 257 51
s 15809
= 7 15810
imp 15811 89
all 15812
imp 15813 89
* 1 15810
+ 15815 5
= 15710 15816
imp 15817 89
all 15818
imp 15819 89
imp 15820 89
imp 15814 15821
imp 15822 89
* 296 51
s 15824
= 295 15825
imp 15826 89
all 15827
imp 15828 89
* 1 15825
+ 15830 18
= 15710 15831
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 15829 15836
imp 15837 89
imp 15823 15838
imp 15808 15839
imp 341 15840
all 15841
all 15842
all 15843
imp 15793 89
imp 15844 15845
imp 15846 89
imp 15847 89
imp 15793 15848
imp 15849 89
imp 15850 89
imp 15778 15851
imp 15852 89
spec 15761 51 1571
+ 51 51
= 15855 15765
spec 15767 51 1571
= 1 15765
= 15765 1
= 1 15855
= 15855 1
+ 51 0
s 15862
= 15863 193
add0 51
law 15865
refl 15863
law 15867
subst 15864 15862 51 15866 15868
addS 51 0
law 15870
subst 15861 15863 239 15869 15871
refl 15855
law 15873
subst 15860 15855 239 15872 15874
= 15765 193
refl 15765
law 15877
subst 15876 12946 51 12961 15878
subst 15859 239 15855 15875 15879
subst 15858 15765 15855 15880 15878
mp 15856 15857 15881
intro 15882
mp 15769 1571 15883
* 239 15765
+ 15885 0
= 15710 15886
spec 15773 239 1571
= 15710 1
+ 51 15855
+ 51 15890
= 1 15886
= 15886 1
+ 15891 0
add0 15891
law 15895
= 15886 13415
= 15885 1
* 15855 15855
= 15899 1
+ 15855 15855
+ 15855 1
= 15902 14630
spec 12821 51 12822
spec 15903 15855 15904
* 51 15855
+ 15906 15906
= 15907 1
+ 15855 15906
= 15909 15902
= 15906 1
+ 12946 12946
= 15912 1
+ 51 12946
= 15914 223
refl 15914
law 15916
subst 15915 12946 51 12961 15917
+ 1 12946
= 15912 15919
refl 15912
law 15921
subst 15920 12946 51 12961 15922
subst 15913 15914 15855 15918 15923
spec 12968 51 12969
subst 15911 15912 15855 15924 15925
refl 15909
law 15927
subst 15910 15906 15855 15926 15928
+ 1 15906
= 15907 15930
refl 15907
law 15932
subst 15931 15906 15855 15926 15933
subst 15908 15909 15901 15929 15934
* 15855 1
+ 55 55
= 15936 15937
spec 10985 51 10986
spec 15938 15855 15939
subst 15900 15907 15901 15935 15940
subst 15900 15901 15891 15905 15941
* 15855 15765
= 15943 15936
refl 15943
law 15945
subst 15944 15765 15855 15880 15946
= 15885 15770
refl 15885
law 15949
subst 15948 239 15855 15875 15950
subst 15898 15943 15899 15947 15951
subst 15898 15899 15891 15942 15952
refl 15886
law 15954
subst 15897 15885 15891 15953 15955
subst 15893 15894 15891 15896 15956
subst 15892 15886 15891 15957 15955
+ 15890 51
= 15959 1
+ 15855 51
+ 51 15961
= 15962 223
spec 15903 51 15904
refl 15962
law 15965
subst 15963 15961 15890 15964 15966
+ 15890 1
+ 51 15902
= 15968 15969
spec 12821 15855 12822
spec 15970 51 15971
subst 15960 15962 15891 15967 15972
s 15890
= 1 15959
+ 15890 0
s 15976
= 15977 193
add0 15890
law 15979
refl 15977
law 15981
subst 15978 15976 15890 15980 15982
addS 15890 0
law 15984
subst 15960 15977 15974 15983 15985
refl 15959
law 15987
subst 15975 15959 15974 15986 15988
= 15710 193
= 15709 1
s 15855
= 1 15961
= 15961 1
+ 15855 0
s 15995
= 15996 193
add0 15855
law 15998
refl 15996
law 16000
subst 15997 15995 15855 15999 16001
addS 15855 0
law 16003
subst 15994 15996 15992 16002 16004
refl 15961
law 16006
subst 15993 15961 15992 16005 16007
= 15709 193
refl 15709
law 16010
subst 16009 239 15855 15875 16011
subst 15991 15992 15961 16008 16012
subst 15991 15961 15890 15964 16013
refl 15710
law 16015
subst 15990 15709 15890 16014 16016
subst 15889 15974 15959 15989 16017
subst 15889 15959 15891 15973 16018
subst 15889 15891 15886 15958 16019
mp 15887 15888 16020
intro 16021
mp 15775 15884 16022
intro 16023
mp 15778 1571 16024
+ 239 51
= 16026 15780
spec 15782 51 1571
= 16026 1
= 1 15780
= 15780 1
= 15780 193
= 15779 1
* 15855 51
= 16034 1
spec 15938 51 15939
subst 16035 15912 15855 15924 16036
= 15779 52
refl 15779
law 16039
subst 16038 239 15855 15875 16040
subst 16033 16034 15855 16037 16041
refl 15780
law 16043
subst 16032 15779 15855 16042 16044
subst 16031 15992 15961 16008 16045
subst 16031 15961 15890 15964 16046
subst 16030 15780 15890 16047 16044
= 16026 13410
refl 16026
law 16050
subst 16049 239 15855 15875 16051
subst 16029 15961 15890 15964 16052
subst 16029 15890 15780 16048 16053
mp 16027 16028 16054
intro 16055
mp 15784 1571 16056
* 51 15780
+ 16058 51
= 15710 16059
spec 15788 51 1571
= 1 16059
= 16059 1
= 16059 13410
= 16058 1
* 51 15890
= 16066 1
+ 12946 15906
= 16068 1
+ 51 15906
= 16070 223
refl 16070
law 16072
subst 16071 15906 15855 15926 16073
= 16068 15930
refl 16068
law 16076
subst 16075 12946 51 12961 16077
subst 16069 16070 15890 16074 16078
spec 12968 15855 12969
subst 16067 16068 15890 16079 16080
= 16058 55
refl 16058
law 16083
subst 16082 15780 15890 16047 16084
subst 16065 16066 15890 16081 16085
refl 16059
law 16087
subst 16064 16058 15890 16086 16088
subst 16063 15959 15891 15973 16089
subst 16062 16059 15891 16090 16088
subst 15889 15891 16059 16091 16019
mp 16060 16061 16092
intro 16093
mp 15790 16057 16094
intro 16095
mp 15793 1571 16096
= 258 256
imp 16098 89
all 16099
imp 16100 89
spec 181 168 1571
= 5188 51
imp 16103 89
all 16104
imp 16105 89
imp 421 5371
imp 16106 16107
spec 5384 51 5386
spec 16108 168 16109
mp 341 16110 1571
mp 10343 16111 10378
mp 16101 16102 16112
intro 16113
dne 16114
intro 16115
intro 16116
intro 16117
gen 16118
gen 16119
gen 16120
mp 15844 1571 16121
mp 15793 16122 16096
intro 16123
mp 15847 16097 16124
intro 16125
mp 15850 16025 16126
intro 16127
mp 15853 15854 16128
intro 16129
mp 15763 15764 16130
intro 16131
mp 360 15708 16132
intro 16133
imp 97 336
spec 175 0 1571
spec 16135 1 16136
mp 97 16137 3834
gen 16138
mp 337 16134 16139
intro 16140
imp 262 15747
all 16142
all 16143
all 16144
imp 15717 89
imp 16145 16146
imp 16147 89
imp 16148 89
imp 15724 16149
imp 16150 89
imp 16151 89
imp 15717 16152
imp 16153 89
imp 16154 89
all 16155
imp 16156 89
spec 330 15710 1571
imp 262 15840
all 16159
all 16160
all 16161
imp 15778 89
imp 16162 16163
imp 16164 89
imp 16165 89
imp 15793 16166
imp 16167 89
imp 16168 89
imp 15778 16169
imp 16170 89
spec 16155 51 1571
= 2 256
imp 16173 89
all 16174
imp 16175 89
= 5188 0
imp 16177 89
all 16178
imp 16179 89
imp 97 5371
imp 16180 16181
spec 5384 0 5386
spec 16182 168 16183
mp 262 16184 1571
spec 97 168 1571
mp 16176 16185 16186
mp 16101 16102 16187
intro 16188
dne 16189
intro 16190
intro 16191
intro 16192
gen 16193
gen 16194
gen 16195
mp 16162 1571 16196
mp 15778 16197 16024
intro 16198
mp 16165 16097 16199
intro 16200
mp 16168 16025 16201
intro 16202
mp 16171 16172 16203
intro 16204
mp 16157 16158 16205
intro 16206
mp 332 16141 16207
intro 16208
imp 2819 89
spec 209 5 12651
imp 464 456
spec 206 5 1571
spec 16212 1 16213
mp 200 16214 1571
mp 204 16211 16215
subst 2819 1 5 1571 2823
mp 104 3285 16217
mp 108 1571 16218
intro 16219
mp 16210 16216 16220
intro 16221
gen 16222
gen 16223
mp 222 16209 16224
intro 16225
spec 9162 1 9163
mp 108 16227 1571
mp 187 16228 1571
mp 186 1606 16229
mp 204 16230 1571
mp 1581 1582 16231
intro 16232
dne 16233
intro 16234
intro 16235
gen 16236
gen 16237
mp 215 16226 16238
intro 16239
mp 192 14922 1571
spec 1533 1 1571
+ 676 5
= 16243 1
= 1 133
refl 135
law 16246
subst 16245 135 17 1571 16247
subst 2437 17 135 16248 2701
= 16243 128
+ 51 2376
+ 112 193
+ 127 6
= 1 16253
= 16253 1
+ 127 10981
= 16256 1
+ 51 2951
= 16258 223
refl 3654
law 16260
subst 16259 113 2376 3782 16261
+ 127 223
+ 51 128
= 16263 16264
spec 11221 51 11222
spec 16265 1 16266
subst 16257 3654 16251 16262 16267
= 16253 128
refl 16252
law 16270
subst 16269 193 223 13429 16271
subst 16255 3653 16251 16268 16272
subst 16254 16252 16251 16273 16271
+ 2301 1
+ 3651 5
= 16276 1
+ 3651 1
= 16278 16264
spec 12821 112 12822
spec 16279 1 16280
subst 16277 3654 16251 16262 16281
= 16243 13
refl 780
law 16284
subst 16283 256 2301 2336 16285
subst 16244 16275 16251 16282 16286
subst 16244 16251 16252 16274 16287
subst 16250 193 5 14161 16288
subst 16244 135 17 16249 16289
mp 1583 16242 16290
intro 16291
mp 1535 1571 16292
intro 16293
gen 16294
mp 196 16241 16295
intro 16296
dne 16297
mp 1586 1571 16298
intro 16299
= 112 113
= 1 2312
refl 3322
law 16303
subst 16302 3322 17 3324 16304
subst 16301 0 1 14929 16305
subst 4754 25 5 1571 16306
mp 37 1571 16307
intro 16308
dne 16309
mp 1586 1571 16310
intro 16311
mp 192 16300 16312
intro 16313
dne 16314
mp 1586 1571 16315
intro 16316
gen 16317
mp 107 1571 16318
intro 16319
dne 16320
intro 16321
intro 16322
gen 16323
gen 16324
mp 211 16240 16325
intro 16326
imp 186 89
= 8 168
imp 16329 89
all 16330
imp 16331 89
imp 16328 16332
all 16333
imp 206 16334
all 16335
imp 97 89
imp 16337 14957
all 16338
ind 206
mp 97 1571 3834
intro 16341
dne 16342
intro 16343
gen 16344
mp 16339 16340 16345
= 25 256
imp 16347 89
all 16348
imp 16349 89
spec 175 1 1571
spec 174 17 16351
imp 15014 501
spec 16353 1 1571
imp 750 7528
spec 175 17 1571
spec 16355 1 16356
mp 121 16357 1571
subst 1600 193 5 14161 16358
mp 1586 1571 16359
intro 16360
mp 464 16354 16361
mp 456 16352 16362
subst 15010 193 5 14161 16363
mp 16350 1571 16364
intro 16365
gen 16366
mp 196 16241 16367
intro 16368
dne 16369
mp 16332 1571 16370
intro 16371
spec 97 6 1571
subst 14940 0 1 14929 16373
mp 16332 1571 16374
intro 16375
mp 192 16372 16376
intro 16377
dne 16378
intro 16379
gen 16380
intro 16381
gen 16382
mp 16336 16346 16383
mp 207 16327 16384
intro 16385
= 193 0
imp 16387 89
= 6 193
imp 16389 89
all 16390
imp 16391 89
imp 16388 16392
imp 198 16393
all 16394
= 0 0
imp 16396 89
= 0 193
imp 16398 89
all 16399
imp 16400 89
imp 16397 16401
ind 198
refl 0
law 16404
mp 16396 1571 16405
intro 16406
dne 16407
intro 16408
mp 16402 16403 16409
= 193 193
spec 16390 1 1571
refl 193
law 16413
mp 16411 16412 16414
intro 16415
intro 16416
intro 16417
gen 16418
mp 16395 16410 16419
mp 199 16386 16420
intro 16421
mp 186 1606 1571
spec 110 1 1571
spec 109 5 16424
subst 3800 5 1 1571 3832
mp 2819 16425 16426
mp 204 16423 16427
mp 1581 1582 16428
intro 16429
intro 16430
gen 16431
gen 16432
mp 190 16422 16433
intro 16434
nz 1
law 16436
+ 5 193
= 16438 13385
+ 1 6
= 16440 13415
= 6 0
imp 16441 16442
+ 1 168
= 16444 13
= 168 5
imp 16445 16446
all 16447
spec 46 193 1571
spec 16448 0 16449
spec 16443 5 16450
+ 17 6
= 16452 1
= 1 3322
refl 13385
law 16455
subst 16454 13385 5 13389 16456
subst 13365 5 13385 16457 1571
+ 17 10981
= 16459 1
+ 17 223
= 16461 13374
spec 11064 51 11065
spec 16462 1 16463
subst 16460 12276 13362 13372 16464
= 16452 25
refl 16438
law 16467
subst 16466 193 223 13429 16468
subst 16453 12275 13362 16465 16469
subst 16453 13362 7 13404 16470
subst 16453 7 13385 16458 16471
mp 16439 16451 16472
mp 16387 16437 16473
mp 89 1571 16474
intro 16475
gen 16476
mp 179 1571 16477
intro 16478
dne 16479
intro 16480
gen 16481
mp 182 16435 16482
intro 16483
spec 15296 1 1571
= 2931 193
= 1 135
refl 25
law 16488
subst 16487 25 5 1571 16489
subst 3800 5 25 16490 3832
= 2931 1
+ 51 42
s 25
= 1 2932
= 2932 1
+ 42 51
+ 5 112
+ 16498 51
= 16499 1
+ 1 3711
spec 12277 17 12279
+ 1 3734
+ 5 2304
= 16504 8
refl 16503
law 16506
subst 16505 3734 3711 3737 16507
+ 16498 1
= 16509 11062
spec 22 17 10765
spec 16510 51 16511
subst 16500 16503 16501 16508 16512
subst 16500 16501 16493 16502 16513
s 42
= 1 16499
+ 42 0
s 16517
+ 16498 0
s 16519
= 16520 193
add0 42
law 16522
refl 16518
law 16524
subst 16521 16517 42 16523 16525
addS 42 0
law 16527
subst 16500 16518 16515 16526 16528
refl 16497
law 16530
subst 16516 16497 16515 16529 16531
= 2932 193
spec 3735 1 3736
refl 16494
law 16535
subst 16533 25 42 16534 16536
subst 16496 16515 16497 16532 16537
subst 16496 16497 16493 16514 16538
subst 16495 16494 16493 16539 16536
+ 2301 5
= 16541 1
+ 51 135
= 16543 223
refl 13374
law 16545
subst 16544 25 42 16534 16546
= 16275 3654
spec 12821 17 12822
spec 16548 1 16549
subst 16542 13374 16493 16547 16550
= 2931 13
refl 169
law 16553
subst 16552 168 3711 3751 16554
subst 16492 13373 16493 16551 16555
subst 16492 16493 16494 16540 16556
subst 16486 25 5 16491 16557
mp 170 16485 16558
intro 16559
mp 15298 1571 16560
intro 16561
gen 16562
mp 107 1571 16563
intro 16564
dne 16565
intro 16566
gen 16567
gen 16568
mp 176 16484 16569
intro 16570
+ 113 5
= 16572 18
= 3677 113
= 2951 112
imp 16574 16575
= 8244 8
= 8243 5
imp 16577 16578
all 16579
spec 40 113 1571
spec 16580 17 16581
spec 16576 5 16582
+ 2951 17
= 16584 1
+ 1 16498
+ 133 5
= 1 16587
= 16587 1
+ 3643 5
= 16590 1
+ 5 2376
spec 32 112 11080
+ 17 2951
= 16594 25
refl 11062
law 16596
subst 16595 113 2376 3782 16597
+ 3643 1
+ 17 128
= 16599 16600
spec 10722 112 10723
spec 16601 1 16602
subst 16591 11062 16592 16598 16603
subst 16591 16592 16586 16593 16604
= 16587 13
spec 2306 5 2307
refl 159
law 16608
subst 16606 135 16498 16607 16609
subst 16589 16509 16586 16605 16610
subst 16588 159 16586 16611 16609
+ 2376 5
+ 2340 17
= 16614 1
+ 1 135
+ 5 133
= 16617 8
refl 16616
law 16619
subst 16618 135 16498 16607 16620
= 2341 3657
spec 22 112 10765
spec 16622 5 16623
subst 16615 16616 16586 16621 16624
= 16584 42
refl 16572
law 16627
subst 16626 113 2376 3782 16628
subst 16585 16613 16586 16625 16629
subst 16585 16586 159 16612 16630
subst 16585 159 18 1571 16631
mp 16573 16583 16632
mp 114 3780 16633
intro 16634
mp 132 1571 16635
intro 16636
gen 16637
mp 162 1571 16638
intro 16639
dne 16640
intro 16641
gen 16642
gen 16643
gen 16644
mp 167 16571 16645
intro 16646
* 269 112
+ 16648 1
= 16649 146
imp 16650 89
all 16651
imp 16652 89
* 630 127
+ 16654 1
= 16655 16648
imp 16656 89
all 16657
imp 16658 89
+ 11442 11313
+ 16648 16660
= 16661 146
spec 16657 16660 1571
+ 11467 64
+ 16654 16664
= 16665 11933
= 1 10606
refl 593
law 16668
subst 16667 593 127 1571 16669
subst 4454 127 593 16670 4456
* 10606 5
+ 11467 16672
+ 16654 16673
* 10606 1
= 16674 16675
= 1 2951
refl 113
law 16678
subst 16677 113 17 1571 16679
subst 2437 17 113 16680 2701
= 16674 1
+ 11442 11576
+ 10646 16683
+ 64 16684
* 593 113
* 10606 2951
= 1 16687
= 16687 1
+ 5 269
* 16690 2376
+ 17 630
* 16692 2340
= 16693 1
+ 64 11442
+ 10646 11576
+ 16695 16696
+ 11466 11467
* 127 630
+ 10665 16699
+ 16698 16700
= 16701 1
+ 11442 16696
+ 64 16703
+ 11467 16700
+ 11466 16705
= 16706 11485
+ 11467 10692
+ 10665 12806
= 16708 16709
spec 13832 10646 13833
spec 16710 11576 16711
refl 16704
law 16713
subst 16707 16703 16684 16712 16714
+ 16698 1
+ 11466 12806
= 16716 16717
spec 11596 11442 11597
spec 16718 16696 16719
subst 16702 16704 16685 16715 16720
* 5 2376
* 269 2376
+ 16722 16723
* 17 2340
* 630 2340
+ 16725 16726
= 16727 1
+ 16695 16723
+ 16698 16726
= 16730 16716
= 16726 1
+ 10978 16648
+ 11286 16654
= 16734 1
+ 10646 16648
+ 10665 16654
= 16737 10692
spec 11293 112 11294
refl 16736
law 16740
subst 16738 16648 11576 16739 16741
+ 1 16654
= 16734 16743
refl 16733
law 16745
subst 16744 10978 10646 11295 16746
subst 16735 16736 16696 16742 16747
* 630 8
+ 11286 11292
= 16749 16750
* 637 8
* 637 5
+ 16753 13976
= 16752 16754
all 16755
spec 74 269 1571
spec 16756 1 16757
spec 16751 112 16758
subst 16732 16733 16696 16748 16759
refl 16729
law 16761
subst 16731 16723 16696 16760 16762
+ 1 16726
= 16727 16764
= 16725 1
+ 59 11442
+ 69 11467
= 16768 13669
refl 16767
law 16770
subst 16769 59 64 12866 16771
spec 10832 1 10833
spec 72 112 16773
subst 16766 16767 16695 16772 16774
refl 16724
law 16776
subst 16765 16722 16695 16775 16777
subst 16728 16729 16697 16763 16778
* 16692 1
+ 70 11292
= 16780 16781
* 135 1
+ 430 59
= 16783 16784
all 16785
spec 80 5 1571
spec 16786 269 16787
spec 16782 2376 16788
subst 16694 16724 16697 16779 16789
subst 16694 16697 16685 16721 16790
* 16690 113
* 16692 2951
= 16793 16780
refl 16792
law 16795
subst 16794 113 2376 3782 16796
* 1 2951
= 16687 16798
spec 10925 5 10926
refl 16686
law 16801
subst 16799 593 16690 16800 16802
subst 16689 16792 16691 16797 16803
subst 16689 16691 16685 16791 16804
subst 16688 16686 16685 16805 16802
+ 10646 11442
+ 64 16807
+ 11576 16808
+ 10665 11467
+ 11466 16810
+ 16699 16811
= 16812 1
+ 11576 16807
+ 64 16814
+ 16699 16810
+ 11466 16816
= 16817 11485
= 16816 1
+ 11576 11442
+ 10646 16820
+ 16699 11467
+ 10665 16822
= 16823 10692
+ 16699 1
+ 1 16699
= 16825 16826
spec 15 11576 1571
spec 16827 11442 16828
refl 16821
law 16830
subst 16824 16820 16683 16829 16831
+ 16699 10692
+ 10665 16825
= 16833 16834
* 269 637
+ 16836 8
+ 16836 1
+ 5 16838
= 16837 16839
all 16840
spec 34 11576 1571
spec 16841 10646 16842
spec 16835 11442 16843
subst 16819 16821 16684 16832 16844
refl 16815
law 16846
subst 16818 16814 16684 16845 16847
+ 16699 11485
+ 11466 16825
= 16849 16850
spec 16841 64 16842
spec 16851 16807 16852
subst 16813 16815 16685 16848 16853
* 593 1
+ 11442 16855
+ 11576 16856
+ 16699 16673
= 16858 16825
= 16673 1
+ 64 10646
+ 11442 16861
+ 11466 10665
+ 11467 16863
= 16864 1
+ 11442 10646
+ 64 16866
+ 11467 10665
+ 11466 16868
= 16869 11485
spec 13670 10646 13671
refl 16867
law 16872
subst 16870 16866 16807 16871 16873
+ 11467 11485
= 16875 16717
spec 13832 64 13833
spec 16876 10646 16877
subst 16865 16867 16808 16874 16878
= 16673 12806
= 16672 1
* 16690 1
* 16692 5
= 16883 1
+ 59 10978
+ 69 11286
= 16886 1
+ 64 10978
+ 11466 11286
= 16889 11485
refl 16888
law 16891
subst 16890 10978 10646 11295 16892
= 16886 11299
refl 16885
law 16895
subst 16894 59 64 12866 16896
subst 16887 16888 16861 16893 16897
spec 16782 1 16788
subst 16884 16885 16861 16898 16899
= 16672 64
refl 16855
law 16902
subst 16901 593 16690 16800 16903
subst 16881 16882 16861 16900 16904
refl 16856
law 16906
subst 16880 16855 16861 16905 16907
subst 16860 16862 16808 16879 16908
refl 16857
law 16910
subst 16859 16856 16808 16909 16911
+ 1 16673
= 16674 16913
+ 16648 16856
refl 16915
law 16916
subst 16914 16648 11576 16739 16917
subst 16682 16857 16809 16912 16918
subst 16682 16809 16685 16854 16919
subst 16682 16685 16686 16806 16920
subst 16676 113 17 16681 16921
subst 16666 593 127 16671 16922
mp 16662 16663 16923
intro 16924
mp 16659 1571 16925
intro 16926
gen 16927
mp 116 1571 16928
intro 16929
dne 16930
mp 16653 1571 16931
intro 16932
gen 16933
mp 131 1571 16934
intro 16935
dne 16936
intro 16937
intro 16938
gen 16939
gen 16940
gen 16941
gen 16942
mp 158 16647 16943
intro 16944
+ 2900 1
= 16946 133
imp 16947 89
all 16948
imp 16949 89
+ 1487 1
= 16951 2900
imp 16952 89
all 16953
imp 16954 89
+ 2900 8
= 16956 133
spec 16953 8 1571
+ 1487 18
= 16959 2376
+ 10606 1
= 16959 16961
= 16959 1
+ 5 3648
+ 1 16964
+ 593 113
+ 10606 2951
= 1 16967
= 16967 1
+ 16690 2376
+ 16692 2340
= 16971 1
+ 1 3648
+ 5 16973
spec 32 3648 11080
+ 269 2376
+ 5 16976
+ 630 2340
+ 17 16978
= 16979 25
= 16978 1
+ 1 2900
+ 5 1487
= 16983 8
spec 10925 112 10926
refl 16982
law 16986
subst 16984 2900 3648 16985 16987
+ 637 8
+ 5 8312
= 16989 16990
all 16991
spec 34 269 1571
spec 16992 1 16993
spec 3726 112 16994
subst 16981 16982 16973 16988 16995
refl 16977
law 16997
subst 16980 16976 16973 16996 16998
+ 16692 1
+ 17 1823
= 17000 17001
spec 10722 269 10723
spec 17002 2376 17003
subst 16972 16977 16974 16999 17004
subst 16972 16974 16965 16975 17005
+ 16690 113
+ 16692 2951
= 17008 17000
refl 17007
law 17010
subst 17009 113 2376 3782 17011
+ 1 2951
= 16967 17013
refl 16966
law 17015
subst 17014 593 16690 16800 17016
subst 16969 17007 16970 17012 17017
subst 16969 16970 16965 17006 17018
subst 16968 16966 16965 17019 17016
+ 3648 13
+ 127 630
+ 17022 7562
= 17023 1
+ 1 16690
+ 112 17025
+ 5 16692
+ 127 17027
= 17028 1
+ 112 16690
+ 1 17030
+ 127 16692
+ 5 17032
= 17033 8
+ 127 25
= 17035 16600
spec 11221 5 11222
spec 17036 269 17037
refl 17031
law 17039
subst 17034 17030 16964 17038 17040
spec 3658 16690 11229
subst 17029 17031 16965 17041 17042
+ 269 13
+ 112 17044
+ 630 7562
+ 127 17046
= 17047 128
= 17046 1
+ 1 593
+ 5 10606
= 17051 8
refl 17050
law 17053
subst 17052 593 16690 16800 17054
spec 3726 5 16994
subst 17049 17050 17025 17055 17056
refl 17045
law 17058
subst 17048 17044 17025 17057 17059
+ 17022 1
+ 127 1823
= 17061 17062
+ 593 1
= 17064 11218
all 17065
spec 23 112 1571
spec 17066 269 17067
spec 17063 13 17068
subst 17024 17045 17026 17060 17069
subst 17024 17026 16965 17043 17070
+ 3648 8
+ 17022 18
= 17073 17061
refl 17072
law 17075
subst 17074 8 13 11022 17076
+ 1 18
= 16959 17078
refl 16956
law 17080
subst 17079 2900 3648 16985 17081
subst 16963 17072 17021 17077 17082
subst 16963 17021 16965 17071 17083
subst 16963 16965 16966 17020 17084
subst 16962 113 17 16681 17085
subst 16960 593 127 16671 17086
mp 16957 16958 17087
intro 17088
mp 16955 1571 17089
intro 17090
gen 17091
mp 116 1571 17092
intro 17093
dne 17094
mp 16950 1571 17095
intro 17096
gen 17097
mp 131 1571 17098
intro 17099
dne 17100
intro 17101
intro 17102
gen 17103
gen 17104
gen 17105
gen 17106
mp 145 16945 17107
intro 17108
= 3656 17
spec 15208 8 1571
+ 269 18
= 17112 1
= 17112 13
= 1 8243
subst 17115 2951 112 1571 8373
subst 4459 112 2951 17116 4697
+ 1 2340
+ 8243 5
= 1 17119
= 17119 1
+ 2350 5
= 17122 1
+ 5 2305
spec 32 127 11080
+ 17 593
= 17126 25
spec 3668 1 3669
refl 3657
law 17129
subst 17127 128 2305 17128 17130
+ 17 1760
= 2355 17132
spec 10722 127 10723
spec 17133 1 17134
subst 17123 3657 17124 17131 17135
subst 17123 17124 17118 17125 17136
= 17119 13
spec 3668 5 3669
refl 3677
law 17140
subst 17138 2951 2340 17139 17141
subst 17121 2341 17118 17137 17142
subst 17120 3677 17118 17143 17141
+ 127 13
+ 269 7562
= 17146 1
+ 5 8243
= 17148 8
refl 17013
law 17150
subst 17149 2951 2340 17139 17151
spec 3727 1 3728
spec 11220 5 17153
subst 17147 17013 17118 17152 17154
= 17112 1760
refl 3656
law 17157
subst 17156 8 13 11022 17158
subst 17113 17145 17118 17155 17159
subst 17113 17118 3677 17144 17160
subst 17114 2951 112 17117 17161
subst 17113 113 17 16681 17162
mp 17110 17111 17163
intro 17164
mp 15210 1571 17165
intro 17166
gen 17167
mp 116 1571 17168
intro 17169
dne 17170
mp 3378 1571 17171
intro 17172
gen 17173
mp 116 1571 17174
intro 17175
dne 17176
intro 17177
intro 17178
gen 17179
gen 17180
gen 17181
mp 126 17109 17182
intro 17183
= 13385 1
spec 106 0 1571
= 3322 1
subst 17187 5 1 1571 13389
mp 17185 17186 17188
intro 17189
intro 17190
gen 17191
gen 17192
mp 111 17184 17193
intro 17194
= 13410 193
spec 100 51 1571
= 1 6
subst 17198 193 223 13429 16414
subst 13414 223 193 17199 13412
mp 17196 17197 17200
intro 17201
gen 17202
mp 103 17195 17203
intro 17204
spec 95 1 1571
spec 3 1 1571
mp 3 17206 17207
intro 17208
gen 17209
mp 98 17205 17210
intro 17211
= 13415 1
spec 90 0 1571
mp 17213 17214 13419
intro 17215
gen 17216
mp 93 17212 17217
intro 17218
* 69 193
* 5 193
* 17 17221
= 17220 17222
imp 84 17223
all 17224
* 59 0
* 1 0
* 5 17227
= 17226 17228
ind 84
* 69 0
= 17231 1
* 5 0
* 17 0
= 17234 70
= 1 17233
mul0 1
law 17237
refl 17227
law 17239
subst 17236 17227 0 17238 17240
refl 17233
law 17242
subst 17235 0 17227 17241 17243
= 1 17234
mul0 5
law 17246
subst 17245 17233 0 17247 17243
subst 14923 17233 17228 17244 17248
mul0 59
law 17250
subst 17232 0 17228 17249 17251
mp 17229 17230 17252
* 486 6
= 17254 1
+ 82 69
* 486 5
+ 17257 486
= 17258 1
+ 83 69
+ 14083 486
= 17261 1
+ 59 5
* 17 17263
+ 69 17
* 112 17265
= 17266 430
* 17 6
= 1 17268
mulS 5 1
law 17270
refl 17221
law 17272
subst 17269 17221 17263 17271 17273
refl 17264
law 17275
subst 17267 17263 17221 17274 17276
= 1 17266
+ 69 1
* 112 17279
+ 14083 430
= 17280 17281
spec 11663 59 11664
spec 17282 5 17283
subst 17278 17264 17260 17284 17276
subst 17262 17264 17222 17277 17285
= 17258 13171
refl 17256
law 17288
subst 17287 82 83 1571 17289
subst 17259 17260 17222 17286 17290
mulS 69 1
law 17292
subst 17255 17256 17222 17291 17293
intro 17294
gen 17295
mp 17225 17253 17296
gen 17297
gen 17298
mp 87 17219 17299
intro 17300
* 4452 5
= 17302 1
* 1 18
* 5 4452
= 17305 1
+ 12774 64
+ 11442 11466
= 17308 1
+ 70 64
+ 148 11466
+ 148 1
= 17311 17312
spec 66 1 1571
spec 65 5 17314
refl 17310
law 17316
subst 17313 64 59 17315 17317
+ 1 11466
= 17308 17319
spec 65 17 17314
refl 17307
law 17322
subst 17320 12774 70 17321 17323
subst 17309 17310 77 17318 17324
* 5 113
+ 11442 59
= 17326 17327
spec 73 17 10869
spec 17328 5 17329
subst 17306 17307 77 17325 17330
* 4452 1
* 1 4452
= 17332 17333
spec 66 18 1571
spec 17334 1 17335
subst 17303 17304 77 17331 17336
gen 17337
gen 17338
gen 17339
mp 81 17301 17340
intro 17341
* 17 16438
* 17 193
+ 69 17344
= 17343 17345
imp 72 17346
all 17347
* 5 13415
+ 59 17233
= 17349 17350
ind 72
* 17 13385
= 17353 1
= 69 1
+ 59 0
+ 69 0
= 17357 17279
refl 17356
law 17359
subst 17358 0 17233 17248 17360
= 1 17357
add0 59
law 17363
subst 17362 17356 59 17364 17360
subst 17355 17356 17350 17361 17365
= 17353 70
refl 17349
law 17368
subst 17367 13415 1 13419 17369
subst 17354 59 17350 17366 17370
mp 17351 17352 17371
* 112 16452
= 17373 1
* 17 9
* 112 294
= 17376 1
+ 68 17
* 112 18
+ 17379 112
= 17380 1
+ 71 17
+ 486 148
+ 17383 112
= 17384 1
+ 70 17
+ 69 17386
+ 148 112
+ 486 17388
+ 486 1
= 17389 17390
* 112 6
= 1 17392
mulS 17 1
law 17394
refl 17344
law 17396
subst 17393 17344 17386 17395 17397
refl 17387
law 17399
subst 17391 17386 17344 17398 17400
+ 17383 1
+ 486 17312
= 17402 17403
+ 11437 5
+ 17405 1
+ 11437 8
= 17406 17407
all 17408
spec 23 69 1571
spec 17409 70 17410
spec 17404 17 17411
subst 17385 17387 17345 17401 17412
= 17380 2376
refl 17378
law 17415
subst 17414 68 71 1571 17416
subst 17381 17382 17345 17413 17417
mulS 17 8
law 17419
subst 17377 17378 17345 17418 17420
= 17373 430
addS 5 1
law 17423
refl 17343
law 17425
subst 17422 16438 9 17424 17426
subst 17374 17375 17345 17421 17427
intro 17428
gen 17429
mp 17348 17372 17430
gen 17431
gen 17432
mp 75 17342 17433
intro 17434
= 17221 15418
imp 65 17436
all 17437
= 17227 48
ind 65
= 17233 1
* 0 5
= 1 17442
spec 49 1 1571
refl 48
law 17445
subst 17443 48 0 17444 17446
subst 17441 0 48 17447 17238
mp 17439 17440 17448
= 17268 1
= 17265 1
+ 64 5
* 6 17
= 1 17453
spec 62 1 1571
spec 61 5 17455
refl 15418
law 17457
subst 17454 15418 17452 17456 17458
= 17265 42
refl 17263
law 17461
subst 17460 59 64 1571 17462
subst 17451 17452 15418 17459 17463
subst 17450 17263 15418 17464 17271
intro 17465
gen 17466
mp 17438 17449 17467
gen 17468
mp 67 17435 17469
intro 17470
* 6 193
+ 17221 193
= 17472 17473
imp 61 17474
all 17475
+ 17227 0
= 15540 17477
ind 61
= 15544 1
+ 17233 0
= 1 17481
add0 17227
law 17483
refl 17477
law 17485
subst 17482 17477 17227 17484 17486
subst 14923 17227 17477 17487 17241
subst 17480 0 17477 17488 15548
mp 17478 17479 17489
* 168 6
= 17491 1
+ 13634 168
= 17493 1
+ 60 6
+ 69 5
+ 17496 168
= 17497 1
+ 60 5
s 17499
+ 17496 17
s 17501
= 17502 1
+ 17263 1
s 17504
+ 17265 5
s 17506
= 17507 1
+ 17263 193
+ 17265 6
= 17510 16440
refl 17509
law 17512
subst 17511 17263 17221 17274 17513
= 1 17510
addS 17263 1
law 17516
subst 17515 17509 17505 17517 17513
subst 17508 17509 17473 17514 17518
= 17502 193
+ 17496 1
+ 17279 5
= 17521 17522
+ 576 1
+ 17390 5
= 17524 17525
all 17526
spec 29 59 1571
spec 17527 1 17528
spec 17523 5 17529
refl 17500
law 17531
subst 17520 17499 17504 17530 17532
subst 17503 17505 17473 17519 17533
addS 60 5
law 17535
subst 17498 17500 17473 17534 17536
= 17493 16444
subst 17538 58 60 1571 15666
subst 17494 17495 17473 17537 17539
mulS 6 1
law 17541
subst 17492 15664 17473 17540 17542
intro 17543
gen 17544
mp 17476 17490 17545
gen 17546
mp 63 17471 17547
intro 17548
* 51 193
= 17550 193
imp 56 17551
all 17552
* 51 0
= 17554 0
ind 56
mul0 51
law 17557
mp 17555 17556 17558
* 51 6
= 17560 1
+ 55 51
+ 224 51
= 17563 1
+ 55 0
s 17565
+ 224 0
s 17567
= 17568 1
s 55
= 225 193
refl 17570
law 17572
subst 17571 55 1 1571 17573
= 17568 193
add0 55
law 17576
refl 17566
law 17578
subst 17575 17565 55 17577 17579
subst 17569 17570 193 17574 17580
addS 55 0
law 17582
subst 17564 17566 193 17581 17583
mulS 51 1
law 17585
subst 17561 17562 193 17584 17586
intro 17587
gen 17588
mp 17553 17559 17589
mp 57 17549 17590
intro 17591
= 10815 1
+ 17227 1
+ 17233 5
= 17595 1
= 17595 13
refl 17594
law 17598
subst 17597 17227 0 17238 17599
subst 17596 2 1 17207 17600
mulS 1 0
law 17602
subst 17593 17594 1 17601 17603
gen 17604
mp 54 17592 17605
intro 17606
* 0 193
= 17608 0
imp 49 17609
all 17610
* 0 0
= 17612 0
ind 49
mul0 0
law 17615
mp 17613 17614 17616
* 0 6
= 17618 1
+ 48 0
+ 17442 0
= 17621 1
add0 48
law 17623
subst 17622 48 0 1571 17624
mulS 0 1
law 17626
subst 17619 17620 0 17625 17627
intro 17628
gen 17629
mp 17611 17617 17630
mp 50 17607 17631
intro 17632
= 113 25
imp 17634 4329
= 128 8
= 127 5
imp 17636 17637
all 17638
spec 40 17 1571
spec 17639 5 17640
spec 17635 1 17641
= 135 1
= 16498 1
spec 14 5 13411
subst 17644 13 8 17645 1571
subst 17643 42 8 17646 16534
mp 36 17642 17647
intro 17648
gen 17649
gen 17650
gen 17651
mp 47 17633 17652
intro 17653
+ 17 193
= 17655 16438
imp 17656 37
imp 38 17657
all 17658
= 13385 13415
imp 17660 104
ind 38
subst 17187 13415 1 13419 1571
subst 3282 13385 1 17663 16457
intro 17664
mp 17661 17662 17665
= 16494 9
inj 25 8
law 17668
+ 112 6
= 17670 1
subst 17671 16438 9 17424 1571
= 1 17670
addS 17 1
law 17674
refl 17655
law 17676
subst 17673 17655 16494 17675 17677
subst 16496 17655 9 17672 17678
mp 17667 17669 17679
mp 36 1571 17680
intro 17681
intro 17682
gen 17683
mp 17659 17666 17684
gen 17685
gen 17686
mp 41 17654 17687
intro 17688
+ 112 18
= 17690 1
+ 4452 5
= 17692 1
+ 7562 1
+ 17 112
+ 17695 1
= 17696 11512
spec 10722 17 10723
spec 17697 1 17698
= 17692 13
spec 3735 5 3736
refl 19
law 17702
subst 17700 18 7562 17701 17703
subst 17693 17694 31 17699 17704
= 1 17692
+ 4452 1
= 17707 11511
spec 3679 5 3680
spec 17708 1 17709
subst 17706 19 20 17710 17703
subst 17691 19 31 17705 17711
gen 17712
gen 17713
gen 17714
mp 35 17689 17715
intro 17716
+ 17 13
+ 135 17
= 1 17719
spec 3679 1 3680
spec 10721 5 17721
refl 26
law 17723
subst 17720 26 17718 17722 17724
= 17690 113
refl 20
law 17727
subst 17726 8 13 11022 17728
subst 17691 17718 26 17725 17729
subst 17693 20 26 17730 17710
gen 17731
gen 17732
gen 17733
mp 30 17717 17734
intro 17735
+ 18 193
+ 17 16438
= 17737 17738
imp 21 17739
all 17740
+ 8 0
+ 5 13415
= 17742 17743
ind 21
+ 18 0
= 17746 1
= 18 25
= 1 13385
refl 13415
law 17750
subst 17749 13415 1 13419 17751
subst 17748 1 13415 17752 4769
add0 8
law 17754
subst 17747 8 17743 17753 17755
mp 17744 17745 17756
+ 4452 6
= 17758 1
s 19
s 17692
= 17761 1
s 20
s 17690
= 17764 1
+ 17 9
+ 112 294
= 17767 113
= 1 16452
subst 17769 16438 9 17424 16468
refl 17766
law 17771
subst 17768 9 16438 17770 17772
= 1 17767
addS 17 8
law 17775
subst 17774 17766 17763 17776 17772
subst 17765 17766 17738 17773 17777
= 17761 193
refl 17760
law 17780
subst 17779 19 20 1571 17781
subst 17762 17763 17738 17778 17782
addS 18 1
law 17784
subst 17759 17760 17738 17783 17785
intro 17786
gen 17787
mp 17741 17757 17788
gen 17789
gen 17790
mp 24 17736 17791
intro 17792
= 16438 13357
imp 14 17794
all 17795
= 13415 2
ind 14
+ 0 5
= 1 17799
refl 2
law 17801
subst 17800 2 1 17207 17802
subst 17185 1 2 17803 13419
mp 17797 17798 17804
= 294 1
s 13
= 1 13360
spec 11 1 1571
spec 10 5 17809
subst 17808 13357 17807 17810 13431
= 294 193
refl 9
law 17813
subst 17812 8 13 1571 17814
subst 17806 17807 13357 17811 17815
subst 16453 9 13357 17816 17424
intro 17817
gen 17818
mp 17796 17805 17819
gen 17820
mp 16 17793 17821
intro 17822
+ 6 193
s 16438
= 17824 17825
imp 10 17826
all 17827
+ 193 0
= 17829 13416
ind 10
+ 6 0
= 17832 1
subst 16389 1 13415 17752 16414
add0 193
law 17835
subst 17833 193 13416 17834 17836
mp 17830 17831 17837
+ 168 6
= 17839 1
s 7
s 13363
= 17842 1
s 9
s 294
= 17845 193
refl 17844
law 17847
subst 17846 9 16438 17770 17848
= 17842 193
refl 17841
law 17851
subst 17850 7 9 1571 17852
subst 17843 17844 17825 17849 17853
addS 6 1
law 17855
subst 17840 17841 17825 17854 17856
intro 17857
gen 17858
mp 17828 17838 17859
gen 17860
mp 12 17823 17861
intro 17862
+ 0 193
= 17864 193
imp 3 17865
all 17866
+ 0 0
= 17868 0
ind 3
add0 0
law 17871
mp 17869 17870 17872
+ 0 6
= 17874 1
s 2
s 17799
= 17877 193
refl 17876
law 17879
subst 17878 2 1 1571 17880
addS 0 1
law 17882
subst 17875 17876 193 17881 17883
intro 17884
gen 17885
mp 17867 17873 17886
mp 4 17863 17887"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 5
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 4
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 5 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 5 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 4 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, ((((∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))) → ((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ (Nat.succ n6)) + n9) = n1) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))) → False)) → False) → False)) → False))))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (((∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))) → (∃ n2 : Nat, (((Nat.succ n0) + n2) = n1))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n0) * n5))) + n2))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ (Nat.succ n6)) + n9) = n1)) → (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n6))) * n5))) + (n7 + n8))))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n3))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))))) :=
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
