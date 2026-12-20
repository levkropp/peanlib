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
v n8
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
s 61
* 115 5
s 116
= 114 117
imp 118 7
all 119
imp 120 7
* 3 117
+ 122 54
= 18 123
imp 124 7
all 125
imp 126 7
imp 127 7
imp 121 128
imp 129 7
imp 130 7
imp 112 131
imp 132 7
imp 133 7
imp 42 134
imp 135 7
imp 136 7
imp 27 137
imp 138 7
imp 139 7
all 140
imp 141 7
imp 142 7
all 143
imp 144 7
+ 47 1
= 46 146
imp 147 7
all 148
imp 149 7
imp 150 108
all 151
all 152
all 153
+ 44 3
+ 61 1
s 156
* 157 5
s 158
= 155 159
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
imp 154 173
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
imp 145 192
all 193
all 194
imp 10 195
all 196"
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
= 216 5
imp 217 89
all 218
imp 219 89
imp 220 197
all 221
* 51 5
s 223
= 216 224
imp 225 89
all 226
imp 227 89
* 1 224
+ 229 0
= 17 230
imp 231 89
all 232
imp 233 89
imp 234 89
imp 228 235
imp 236 89
s 51
+ 238 1
* 238 5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 1 241
+ 246 51
= 17 247
imp 248 89
all 249
imp 250 89
imp 251 89
imp 245 252
imp 253 89
s 112
s 255
+ 256 1
= 257 0
imp 258 89
all 259
imp 260 89
* 255 127
s 262
= 169 263
imp 264 89
all 265
imp 266 89
v n5
* 1 263
+ 269 17
= 268 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 267 275
imp 276 89
* 256 127
s 278
= 7 279
imp 280 89
all 281
imp 282 89
* 1 279
+ 284 5
= 268 285
imp 286 89
all 287
imp 288 89
imp 289 89
imp 283 290
imp 291 89
s 18
+ 293 1
s 256
* 295 127
s 296
= 294 297
imp 298 89
all 299
imp 300 89
* 1 297
+ 302 18
= 268 303
imp 304 89
all 305
imp 306 89
imp 307 89
imp 301 308
imp 309 89
imp 292 310
imp 277 311
imp 261 312
all 313
all 314
all 315
imp 237 89
imp 316 317
imp 318 89
imp 319 89
imp 254 320
imp 321 89
imp 322 89
imp 237 323
imp 324 89
imp 325 89
all 326
imp 327 89
imp 328 89
all 329
imp 330 89
= 216 6
imp 332 89
all 333
imp 334 89
all 335
= 257 51
imp 337 89
all 338
imp 339 89
imp 340 312
all 341
all 342
all 343
imp 254 89
imp 344 345
imp 346 89
imp 347 89
imp 254 348
imp 349 89
imp 350 89
imp 237 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
= 7 255
imp 360 89
all 361
imp 362 89
* 255 1
+ 364 5
= 365 17
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
imp 372 89
all 373
imp 374 89
all 375
all 376
* 168 112
s 378
= 7 379
imp 380 89
all 381
imp 382 89
* 379 1
+ 384 5
= 385 127
imp 386 89
all 387
imp 388 89
imp 389 89
imp 383 390
imp 391 89
* 1 379
+ 393 5
= 127 394
imp 395 89
all 396
imp 397 89
imp 398 89
imp 383 399
imp 400 89
imp 392 401
all 402
all 403
all 404
all 405
imp 401 89
all 407
imp 408 89
all 409
all 410
all 411
= 216 17
imp 413 89
all 414
imp 415 89
= 216 69
imp 417 89
all 418
imp 419 89
imp 220 420
imp 416 421
all 422
all 423
* 112 1
= 425 17
imp 426 89
all 427
imp 428 89
= 425 69
imp 430 89
all 431
imp 432 89
imp 429 433
all 434
all 435
all 436
imp 173 108
all 438
all 439
= 25 69
imp 441 89
all 442
imp 443 89
imp 220 444
all 445
all 446
= 8 112
imp 448 89
all 449
imp 450 89
= 59 17
imp 452 89
all 453
imp 454 89
imp 451 455
imp 220 456
all 457
imp 121 89
imp 458 459
imp 460 89
imp 461 89
imp 220 462
imp 463 89
imp 464 89
all 465
imp 466 89
all 467
all 468
* 5 5
* 5 470
s 471
= 58 472
imp 473 89
all 474
imp 475 89
imp 220 476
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
= 59 268
imp 495 89
all 496
imp 497 89
imp 494 498
imp 220 499
all 500
= 25 112
imp 502 89
all 503
imp 504 89
= 7 17
imp 506 89
all 507
imp 508 89
* 168 268
s 510
* 511 5
* 255 268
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
imp 220 547
all 548
= 7 112
imp 550 89
all 551
imp 552 89
* 6 127
s 554
* 555 1
* 263 17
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
imp 416 568
all 569
all 570
s 364
+ 479 5
* 572 573
+ 17 574
* 1 573
+ 576 17
* 577 255
+ 578 5
= 575 579
all 580
all 581
all 582
all 583
* 263 1
= 585 5
imp 586 89
all 587
imp 588 89
+ 268 5
= 590 270
imp 591 89
all 592
imp 593 89
imp 594 89
imp 267 595
imp 596 89
imp 589 597
imp 277 598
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
imp 451 612
imp 220 613
all 614
= 5 270
imp 616 89
all 617
imp 618 89
imp 619 89
imp 267 620
imp 621 89
= 169 268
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
imp 451 660
imp 615 661
imp 608 662
all 663
all 664
all 665
all 666
imp 401 494
all 668
all 669
all 670
all 671
imp 200 509
all 673
all 674
s 127
+ 676 1
s 268
= 677 678
imp 679 89
all 680
imp 681 89
* 676 5
+ 683 112
= 684 268
* 676 1
+ 686 17
= 687 268
imp 688 204
imp 685 689
imp 682 690
all 691
all 692
all 693
all 694
all 695
all 696
= 169 255
imp 698 89
all 699
imp 700 89
+ 364 17
= 702 127
imp 703 89
all 704
imp 705 89
imp 706 89
imp 701 707
imp 708 89
= 365 127
imp 710 89
all 711
imp 712 89
imp 713 89
imp 363 714
imp 715 89
imp 716 104
imp 709 717
all 718
all 719
all 720
all 721
imp 401 392
all 723
all 724
all 725
all 726
= 7 263
imp 728 89
all 729
imp 730 89
+ 269 5
= 268 732
imp 733 89
all 734
imp 735 89
imp 736 89
imp 731 737
imp 738 89
imp 739 104
imp 277 740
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
imp 458 773
imp 220 774
all 775
all 776
all 777
all 778
+ 255 1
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
imp 814 401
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
= 268 758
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
= 257 873
imp 874 89
all 875
imp 876 89
imp 877 312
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
imp 254 901
imp 902 89
imp 903 89
imp 237 904
imp 905 89
imp 906 89
all 907
imp 908 89
imp 909 89
all 910
imp 911 89
= 257 805
imp 913 89
all 914
imp 915 89
imp 916 312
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
imp 254 939
imp 940 89
imp 941 89
imp 237 942
imp 943 89
imp 944 89
all 945
imp 946 89
imp 947 89
all 948
imp 949 89
s 805
s 951
= 257 952
imp 953 89
all 954
imp 955 89
imp 956 312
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
imp 254 984
imp 985 89
imp 986 89
imp 237 987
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
= 257 634
imp 1009 89
all 1010
imp 1011 89
imp 1012 312
all 1013
all 1014
all 1015
imp 794 89
imp 1016 1017
imp 1018 89
imp 1019 89
imp 254 1020
imp 1021 89
imp 1022 89
imp 237 1023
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
= 677 112
imp 1036 89
all 1037
imp 1038 89
s 133
+ 1040 1
= 1041 135
imp 1042 89
all 1043
imp 1044 89
imp 108 1045
imp 1039 1046
all 1047
all 1048
all 1049
all 1050
= 780 241
imp 1052 89
all 1053
imp 1054 89
+ 246 112
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1055 1061
imp 1062 89
imp 1063 89
imp 344 1064
imp 1065 89
imp 1066 89
imp 254 1067
imp 1068 89
imp 1069 89
imp 237 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
= 1 51
imp 1078 1079
all 1080
= 780 224
imp 1082 89
all 1083
imp 1084 89
+ 229 112
= 17 1086
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
imp 1085 1091
imp 1092 89
imp 1093 89
imp 316 1094
imp 1095 89
imp 1096 89
imp 254 1097
imp 1098 89
imp 1099 89
imp 237 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 191
all 1109
s 873
= 257 1111
imp 1112 89
all 1113
imp 1114 89
imp 1115 312
all 1116
all 1117
all 1118
s 882
* 1120 5
s 1121
= 780 1122
imp 1123 89
all 1124
imp 1125 89
* 1 1122
+ 1127 112
= 17 1128
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
imp 1126 1133
imp 1134 89
imp 1135 89
imp 1119 1136
imp 1137 89
imp 1138 89
imp 254 1139
imp 1140 89
imp 1141 89
imp 237 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
= 257 838
imp 1151 89
all 1152
imp 1153 89
imp 1154 312
all 1155
all 1156
all 1157
s 627
* 1159 5
s 1160
= 677 1161
imp 1162 89
all 1163
imp 1164 89
* 1 1161
+ 1166 127
= 17 1167
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
imp 1165 1172
imp 1173 89
imp 1174 89
imp 1158 1175
imp 1176 89
imp 1177 89
imp 254 1178
imp 1179 89
imp 1180 89
imp 237 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
s 838
= 257 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 312
all 1195
all 1196
all 1197
s 1159
* 1199 5
s 1200
= 780 1201
imp 1202 89
all 1203
imp 1204 89
* 1 1201
+ 1206 112
= 17 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1205 1212
imp 1213 89
imp 1214 89
imp 1198 1215
imp 1216 89
imp 1217 89
imp 254 1218
imp 1219 89
imp 1220 89
imp 237 1221
imp 1222 89
imp 1223 89
all 1224
imp 1225 89
imp 1226 89
all 1227
imp 1228 89
= 17 8
imp 1230 89
imp 1229 1231
imp 1232 89
imp 1233 89
imp 1189 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1150 1242
all 1243
all 1244
= 677 922
imp 1246 89
all 1247
imp 1248 89
+ 927 127
= 17 1250
imp 1251 89
all 1252
imp 1253 89
imp 1254 89
imp 1249 1255
imp 1256 89
imp 1257 89
imp 920 1258
imp 1259 89
imp 1260 89
imp 254 1261
imp 1262 89
imp 1263 89
imp 237 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
imp 950 104
imp 1272 1273
all 1274
all 1275
= 257 951
imp 1277 89
all 1278
imp 1279 89
imp 1280 312
all 1281
all 1282
all 1283
* 964 5
s 1285
= 677 1286
imp 1287 89
all 1288
imp 1289 89
* 1 1286
+ 1291 127
= 17 1292
imp 1293 89
all 1294
imp 1295 89
imp 1296 89
imp 1290 1297
imp 1298 89
imp 1299 89
imp 1284 1300
imp 1301 89
imp 1302 89
imp 254 1303
imp 1304 89
imp 1305 89
imp 237 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
= 780 1286
imp 1315 89
all 1316
imp 1317 89
+ 1291 112
= 17 1319
imp 1320 89
all 1321
imp 1322 89
imp 1323 89
imp 1318 1324
imp 1325 89
imp 1326 89
imp 1284 1327
imp 1328 89
imp 1329 89
imp 254 1330
imp 1331 89
imp 1332 89
imp 237 1333
imp 1334 89
imp 1335 89
all 1336
imp 1337 89
imp 1338 89
all 1339
imp 1340 89
imp 1341 104
imp 1314 1342
all 1343
all 1344
imp 1345 89
imp 1276 1346
imp 1347 89
all 1348
all 1276
+ 127 112
s 1351
+ 1352 1
= 1353 967
imp 1354 89
all 1355
imp 1356 89
+ 972 1351
= 17 1358
imp 1359 89
all 1360
imp 1361 89
imp 1362 89
imp 1357 1363
imp 1364 89
imp 1365 89
imp 960 1366
imp 1367 89
imp 1368 89
imp 254 1369
imp 1370 89
imp 1371 89
imp 237 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1341 1380
imp 1272 1381
all 1382
all 1383
all 1384
+ 678 1
= 1386 1161
imp 1387 89
all 1388
imp 1389 89
+ 1166 268
= 17 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1397 89
imp 1398 89
imp 1158 1399
imp 1400 89
imp 1401 89
imp 254 1402
imp 1403 89
imp 1404 89
imp 237 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
= 677 1201
imp 1414 89
all 1415
imp 1416 89
+ 1206 127
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1417 1423
imp 1424 89
imp 1425 89
imp 1198 1426
imp 1427 89
imp 1428 89
imp 254 1429
imp 1430 89
imp 1431 89
imp 237 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
s 1190
= 257 1441
imp 1442 89
all 1443
imp 1444 89
imp 1445 312
all 1446
all 1447
all 1448
s 1199
* 1450 5
s 1451
= 780 1452
imp 1453 89
all 1454
imp 1455 89
* 1 1452
+ 1457 112
= 17 1458
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
imp 1456 1463
imp 1464 89
imp 1465 89
imp 1449 1466
imp 1467 89
imp 1468 89
imp 254 1469
imp 1470 89
imp 1471 89
imp 237 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
= 1 18
imp 1480 1481
imp 1440 1482
imp 1413 1483
all 1484
all 1485
all 1486
all 1487
imp 1341 108
imp 1272 1489
all 1490
all 1491
all 1492
imp 912 220
all 1494
all 1495
imp 1031 220
imp 416 1497
all 1498
all 1499
= 239 112
imp 1501 89
all 1502
imp 1503 89
imp 1341 186
imp 1272 1505
imp 1504 1506
all 1507
all 1508
all 1509
= 239 127
imp 1511 89
all 1512
imp 1513 89
= 780 5
imp 1515 89
all 1516
imp 1517 89
imp 1229 1518
imp 1413 1519
imp 1514 1520
= 239 268
imp 1522 89
all 1523
imp 1524 89
v n10
= 257 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 312
all 1531
all 1532
all 1533
* 873 5
s 1535
= 677 1536
imp 1537 89
all 1538
imp 1539 89
* 1 1536
+ 1541 127
= 17 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
imp 1549 89
imp 1534 1550
imp 1551 89
imp 1552 89
imp 254 1553
imp 1554 89
imp 1555 89
imp 237 1556
imp 1557 89
imp 1558 89
all 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
s 1526
= 257 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 312
all 1570
all 1571
all 1572
* 1111 5
s 1574
= 780 1575
imp 1576 89
all 1577
imp 1578 89
* 1 1575
+ 1580 112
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
imp 254 1592
imp 1593 89
imp 1594 89
imp 237 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 186
imp 1564 1604
imp 1525 1605
all 1606
hyp
spec 1509 17 1608
spec 1607 5 1609
spec 1521 1 1610
mp 1504 1611 1608
mp 1272 1612 1608
= 257 627
imp 1614 89
all 1615
imp 1616 89
imp 1617 312
all 1618
all 1619
all 1620
* 255 5
s 1622
= 677 1623
imp 1624 89
all 1625
imp 1626 89
* 1 1623
+ 1628 127
= 17 1629
imp 1630 89
all 1631
imp 1632 89
imp 1633 89
imp 1627 1634
imp 1635 89
imp 1636 89
imp 1621 1637
imp 1638 89
imp 1639 89
imp 254 1640
imp 1641 89
imp 1642 89
imp 237 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
+ 17 51
+ 112 51
= 1653 1
+ 51 17
= 1 255
= 255 1
+ 1 112
= 113 1658
spec 15 17 1608
spec 1659 51 1660
= 1 1653
+ 17 0
s 1663
+ 112 0
s 1665
= 1666 193
add0 17
law 1668
refl 1664
law 1670
subst 1667 1663 17 1669 1671
addS 17 0
law 1673
subst 1654 1664 168 1672 1674
refl 1652
law 1676
subst 1662 1652 168 1675 1677
subst 1657 1652 1655 1661 1678
refl 168
law 1680
subst 1656 168 1655 1679 1681
subst 1654 1655 168 1682 1661
subst 1651 1652 168 1683 1608
mp 1341 1613 1684
intro 1685
intro 1686
gen 1687
gen 1688
intro 1689
gen 1690
intro 1691
= 112 193
imp 1693 89
all 1694
spec 221 17 1608
= 216 238
imp 1697 89
all 1698
imp 1699 89
= 239 5
imp 1701 89
all 1702
imp 1703 89
imp 1704 220
imp 1700 1705
imp 108 220
imp 416 1707
all 1708
spec 125 51 1608
spec 1709 238 1710
spec 1706 17 1711
spec 102 51 1608
mp 1700 1712 1713
mp 1504 1714 1608
mp 608 1696 1715
= 780 17
imp 1717 89
all 1718
imp 1719 89
spec 1034 1 1608
+ 0 127
s 1722
+ 1723 1
= 1724 112
imp 1725 89
all 1726
imp 1727 89
= 677 1723
imp 1729 89
all 1730
imp 1731 89
+ 0 268
s 1733
= 1386 1734
imp 1735 89
all 1736
imp 1737 89
+ 1734 1
= 1739 5
imp 1740 89
all 1741
imp 1742 89
= 1386 5
imp 1744 89
all 1745
imp 1746 89
imp 1743 1747
imp 1738 1748
+ 1159 1
= 1750 17
imp 1751 89
all 1752
imp 1753 89
= 1750 5
imp 1755 89
all 1756
imp 1757 89
imp 108 1758
imp 1754 1759
all 1760
+ 0 112
s 1762
spec 125 255 1608
spec 1761 1763 1764
spec 1749 17 1765
= 255 1763
= 676 1
imp 1768 1747
spec 110 255 1608
spec 1769 1763 1770
+ 51 112
= 1 1723
= 1723 1
+ 1 127
= 128 1775
spec 15 112 1608
spec 1776 51 1777
+ 127 51
= 1 1779
= 1779 1
+ 127 0
s 1782
= 1783 193
add0 112
law 1785
refl 1666
law 1787
subst 1784 1665 112 1786 1788
addS 112 0
law 1790
subst 1781 1666 255 1789 1791
refl 1653
law 1793
subst 1780 1653 255 1792 1794
= 1723 193
spec 3 112 1608
refl 1763
law 1798
subst 1796 1762 112 1797 1799
subst 1774 255 1653 1795 1800
subst 1774 1653 1772 1778 1801
subst 1773 1763 1772 1802 1799
subst 1768 1653 1772 1778 1795
subst 1768 1772 1763 1803 1804
mp 1767 1771 1805
mp 1732 1766 1806
+ 5 127
+ 1808 1
= 1809 112
imp 1810 89
all 1811
imp 1812 89
= 1724 1808
imp 1814 89
all 1815
imp 1816 89
+ 17 268
= 1739 1818
imp 1819 89
all 1820
imp 1821 89
+ 1818 1
= 1823 5
imp 1824 89
all 1825
imp 1826 89
imp 1827 1743
imp 1822 1828
+ 0 627
s 1830
+ 1831 1
= 1832 17
imp 1833 89
all 1834
imp 1835 89
= 1832 5
imp 1837 89
all 1838
imp 1839 89
imp 108 1840
imp 1836 1841
all 1842
spec 125 1763 1608
spec 1843 1658 1844
spec 1829 17 1845
= 128 127
imp 1847 89
all 1848
imp 1849 89
+ 268 1
= 1851 5
imp 1852 89
all 1853
imp 1854 89
= 1739 18
imp 1856 89
all 1857
imp 1858 89
imp 1855 1859
imp 416 1860
+ 0 17
s 1862
+ 1863 1
= 1864 135
imp 1865 89
all 1866
imp 1867 89
imp 108 1868
imp 608 1869
all 1870
all 1871
spec 1050 0 1608
spec 1872 1 1873
spec 1871 112 1874
spec 1861 112 1875
imp 950 220
imp 608 1877
spec 1499 5 1608
spec 1878 1 1879
= 239 168
imp 1881 89
all 1882
imp 1883 89
= 239 6
imp 1885 89
all 1886
imp 1887 89
imp 1888 220
spec 439 51 1608
spec 1889 5 1890
subst 1704 127 6 1608 1608
mp 1884 1891 1892
mp 416 1880 1893
mp 1031 1894 1608
mp 220 1876 1895
spec 92 112 1608
mp 1850 1896 1897
mp 1817 1846 1898
= 1658 17
= 1808 1
imp 1901 1827
spec 110 1658 1608
spec 1902 17 1903
= 1 112
= 1386 1122
imp 1906 89
all 1907
imp 1908 89
+ 1127 268
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1119 1918
imp 1919 89
imp 1920 89
imp 254 1921
imp 1922 89
imp 1923 89
imp 237 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
= 1750 884
imp 1933 89
all 1934
imp 1935 89
+ 889 627
= 17 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1936 1942
imp 1943 89
imp 1944 89
imp 881 1945
imp 1946 89
imp 1947 89
imp 254 1948
imp 1949 89
imp 1950 89
imp 237 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
+ 873 1
= 1960 1286
imp 1961 89
all 1962
imp 1963 89
+ 1291 634
= 17 1965
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1964 1970
imp 1971 89
imp 1972 89
imp 1284 1973
imp 1974 89
imp 1975 89
imp 254 1976
imp 1977 89
imp 1978 89
imp 237 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
= 780 967
imp 1988 89
all 1989
imp 1990 89
+ 972 112
= 17 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1991 1997
imp 1998 89
imp 1999 89
imp 960 2000
imp 2001 89
imp 2002 89
imp 254 2003
imp 2004 89
imp 2005 89
imp 237 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
all 2012
imp 2013 89
= 1 1808
imp 2014 2015
imp 1987 2016
imp 1272 2017
= 1386 1536
imp 2019 89
all 2020
imp 2021 89
+ 1541 268
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
imp 2030 89
imp 1534 2031
imp 2032 89
imp 2033 89
imp 254 2034
imp 2035 89
imp 2036 89
imp 237 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
= 677 1575
imp 2046 89
all 2047
imp 2048 89
+ 1580 127
= 17 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
imp 2057 89
imp 1573 2058
imp 2059 89
imp 2060 89
imp 254 2061
imp 2062 89
imp 2063 89
imp 237 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
s 1565
= 257 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 312
all 2078
all 2079
all 2080
s 1111
* 2082 5
s 2083
= 780 2084
imp 2085 89
all 2086
imp 2087 89
* 1 2084
+ 2089 112
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
imp 2097 89
imp 2081 2098
imp 2099 89
imp 2100 89
imp 254 2101
imp 2102 89
imp 2103 89
imp 237 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 1481
imp 2072 2113
imp 2045 2114
all 2115
all 2116
spec 1487 5 1608
spec 2117 1 2118
spec 1485 112 2119
spec 2018 17 2120
mp 1031 2121 1608
= 1960 1623
imp 2123 89
all 2124
imp 2125 89
+ 1628 634
= 17 2127
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
imp 2126 2132
imp 2133 89
imp 2134 89
imp 1621 2135
imp 2136 89
imp 2137 89
imp 254 2138
imp 2139 89
imp 2140 89
imp 237 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
subst 2149 127 6 1608 1608
mp 1959 2122 2150
= 1750 1623
imp 2152 89
all 2153
imp 2154 89
+ 1628 627
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 2163 89
imp 1621 2164
imp 2165 89
imp 2166 89
imp 254 2167
imp 2168 89
imp 2169 89
imp 237 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
s 6
= 678 193
refl 676
law 2181
subst 2180 127 6 1608 2182
subst 2178 676 2179 2183 1608
mp 1932 2151 2184
refl 17
law 2186
subst 1905 17 1658 2185 2187
mp 1900 1904 2188
mp 1813 1899 2189
mp 1728 1807 2190
mp 1039 1608 2191
intro 2192
gen 2193
mp 1033 1721 2194
intro 2195
dne 2196
mp 1720 1608 2197
intro 2198
gen 2199
mp 1695 1716 2200
intro 2201
dne 2202
intro 2203
intro 2204
intro 2205
gen 2206
gen 2207
gen 2208
mp 1510 1692 2209
intro 2210
= 17 193
imp 2212 89
all 2213
spec 221 5 1608
mp 416 2215 1608
= 257 1159
imp 2217 89
all 2218
imp 2219 89
imp 2220 312
all 2221
all 2222
all 2223
* 256 5
s 2225
= 677 2226
imp 2227 89
all 2228
imp 2229 89
* 1 2226
+ 2231 127
= 17 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2230 2237
imp 2238 89
imp 2239 89
imp 2224 2240
imp 2241 89
imp 2242 89
imp 254 2243
imp 2244 89
imp 2245 89
imp 237 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
spec 1495 1 1608
spec 1494 5 2255
= 1386 1623
imp 2257 89
all 2258
imp 2259 89
+ 1628 268
= 17 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2260 2266
imp 2267 89
imp 2268 89
imp 1621 2269
imp 2270 89
imp 2271 89
imp 254 2272
imp 2273 89
imp 2274 89
imp 237 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
subst 2283 17 193 1608 1608
mp 2254 2256 2284
mp 416 1608 2285
intro 2286
gen 2287
mp 2214 2216 2288
intro 2289
dne 2290
intro 2291
intro 2292
gen 2293
gen 2294
mp 1500 2211 2295
intro 2296
imp 1150 220
all 2298
imp 1495 2299
all 2300
imp 1078 220
all 2302
ind 1495
= 1 5
spec 1080 1 1608
mp 1078 2306 1608
refl 1
law 2308
subst 2305 1 51 2307 2309
spec 92 51 1608
subst 220 51 1 2310 2311
intro 2312
gen 2313
mp 2303 2304 2314
imp 1341 89
all 2316
spec 1034 6 1608
spec 1709 1 1710
spec 1708 5 2319
imp 1229 220
spec 2321 1 1608
mp 1341 2322 1608
mp 220 2320 2323
= 677 967
imp 2325 89
all 2326
imp 2327 89
+ 972 127
= 17 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2328 2334
imp 2335 89
imp 2336 89
imp 960 2337
imp 2338 89
imp 2339 89
imp 254 2340
imp 2341 89
imp 2342 89
imp 237 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 1480 108
imp 1440 2352
imp 2112 108
imp 2072 2354
all 2355
spec 1492 168 1608
spec 2356 1 2357
spec 2353 5 2358
mp 1341 2359 1608
mp 2351 2360 1608
mp 204 2324 2361
mp 416 1608 2362
intro 2363
gen 2364
mp 2317 2318 2365
intro 2366
dne 2367
intro 2368
gen 2369
intro 2370
gen 2371
mp 2301 2315 2372
mp 1496 2297 2373
intro 2374
= 17 0
imp 2376 89
spec 198 17 1608
mp 2377 2378 1608
spec 130 1 1608
+ 127 5
= 2381 1
spec 1776 1 1777
subst 2382 1658 17 2188 2383
mp 114 2380 2384
intro 2385
mp 132 1608 2386
intro 2387
gen 2388
mp 1033 1721 2389
intro 2390
dne 2391
mp 117 1608 2392
intro 2393
gen 2394
mp 1695 2379 2395
intro 2396
dne 2397
mp 108 1608 2398
intro 2399
= 1 17
= 677 224
imp 2402 89
all 2403
imp 2404 89
+ 229 127
= 17 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2405 2411
imp 2412 89
imp 2413 89
imp 316 2414
imp 2415 89
imp 2416 89
imp 254 2417
imp 2418 89
imp 2419 89
imp 237 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
spec 1109 5 1608
subst 2283 17 0 1608 1608
mp 2428 2429 2430
refl 5
law 2432
subst 2401 5 0 2431 2433
spec 97 1 1608
subst 204 0 5 2434 2435
mp 108 1608 2436
intro 2437
mp 2377 2400 2438
intro 2439
dne 2440
intro 2441
intro 2442
gen 2443
gen 2444
gen 2445
mp 1493 2375 2446
intro 2447
+ 268 127
s 2449
+ 2450 1
= 2451 1452
imp 2452 89
all 2453
imp 2454 89
+ 1457 2449
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2455 2461
imp 2462 89
imp 2463 89
imp 1449 2464
imp 2465 89
imp 2466 89
imp 254 2467
imp 2468 89
imp 2469 89
imp 237 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
= 677 2084
imp 2479 89
all 2480
imp 2481 89
+ 2089 127
= 17 2483
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
imp 2482 2488
imp 2489 89
imp 2490 89
imp 2081 2491
imp 2492 89
imp 2493 89
imp 254 2494
imp 2495 89
imp 2496 89
imp 237 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2112 104
imp 2505 2506
v n11
s 2508
s 2509
= 257 2510
imp 2511 89
all 2512
imp 2513 89
imp 2514 312
all 2515
all 2516
all 2517
s 952
* 2519 5
s 2520
= 677 2521
imp 2522 89
all 2523
imp 2524 89
* 1 2521
+ 2526 127
= 17 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2525 2532
imp 2533 89
imp 2534 89
imp 2518 2535
imp 2536 89
imp 2537 89
imp 254 2538
imp 2539 89
imp 2540 89
imp 237 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
= 780 2521
imp 2550 89
all 2551
imp 2552 89
+ 2526 112
= 17 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2553 2559
imp 2560 89
imp 2561 89
imp 2518 2562
imp 2563 89
imp 2564 89
imp 254 2565
imp 2566 89
imp 2567 89
imp 237 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 104
imp 2549 2577
all 2578
spec 1276 256 1608
spec 2579 1 2580
spec 2507 18 2581
mp 1480 2582 1608
= 1750 1536
imp 2584 89
all 2585
imp 2586 89
+ 1541 627
= 17 2588
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
imp 2587 2593
imp 2594 89
imp 2595 89
imp 1534 2596
imp 2597 89
imp 2598 89
imp 254 2599
imp 2600 89
imp 2601 89
imp 237 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
+ 627 112
s 2611
+ 2612 1
= 2613 2084
imp 2614 89
all 2615
imp 2616 89
+ 2089 2611
= 17 2618
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
imp 2617 2623
imp 2624 89
imp 2625 89
imp 2081 2626
imp 2627 89
imp 2628 89
imp 254 2629
imp 2630 89
imp 2631 89
imp 237 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 1603 2640
imp 2610 2641
= 257 2508
imp 2643 89
all 2644
imp 2645 89
imp 2646 312
all 2647
all 2648
all 2649
* 951 5
s 2651
= 677 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 127
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
imp 2665 89
imp 2650 2666
imp 2667 89
imp 2668 89
imp 254 2669
imp 2670 89
imp 2671 89
imp 237 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
= 257 2509
imp 2681 89
all 2682
imp 2683 89
imp 2684 312
all 2685
all 2686
all 2687
* 952 5
s 2689
= 780 2690
imp 2691 89
all 2692
imp 2693 89
* 1 2690
+ 2695 112
= 17 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2694 2701
imp 2702 89
imp 2703 89
imp 2688 2704
imp 2705 89
imp 2706 89
imp 254 2707
imp 2708 89
imp 2709 89
imp 237 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
= 1353 2521
imp 2719 89
all 2720
imp 2721 89
+ 2526 1351
= 17 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2722 2728
imp 2729 89
imp 2730 89
imp 2518 2731
imp 2732 89
imp 2733 89
imp 254 2734
imp 2735 89
imp 2736 89
imp 237 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2718 2745
imp 2680 2746
all 2747
spec 1384 112 1608
spec 2748 17 2749
spec 2642 5 2750
mp 1413 2751 1608
mp 1440 2752 1608
mp 2478 2583 2753
intro 2754
intro 2755
intro 2756
gen 2757
gen 2758
gen 2759
gen 2760
mp 1488 2448 2761
intro 2762
= 780 1161
imp 2764 89
all 2765
imp 2766 89
+ 1166 112
= 17 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2767 2773
imp 2774 89
imp 2775 89
imp 1158 2776
imp 2777 89
imp 2778 89
imp 254 2779
imp 2780 89
imp 2781 89
imp 237 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
= 963 1452
imp 2791 89
all 2792
imp 2793 89
+ 1457 961
= 17 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2794 2800
imp 2801 89
imp 2802 89
imp 1449 2803
imp 2804 89
imp 2805 89
imp 254 2806
imp 2807 89
imp 2808 89
imp 237 2809
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2790 2818
imp 2819 89
imp 2820 89
all 2821
= 780 1536
imp 2823 89
all 2824
imp 2825 89
+ 1541 112
= 17 2827
imp 2828 89
all 2829
imp 2830 89
imp 2831 89
imp 2826 2832
imp 2833 89
imp 2834 89
imp 1534 2835
imp 2836 89
imp 2837 89
imp 254 2838
imp 2839 89
imp 2840 89
imp 237 2841
imp 2842 89
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
= 963 2084
imp 2850 89
all 2851
imp 2852 89
+ 2089 961
= 17 2854
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
imp 2853 2859
imp 2860 89
imp 2861 89
imp 2081 2862
imp 2863 89
imp 2864 89
imp 254 2865
imp 2866 89
imp 2867 89
imp 237 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2849 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 1229 2882
spec 1003 17 1608
spec 2883 1 2884
mp 1341 2885 1608
+ 112 268
s 2887
+ 2888 1
= 2889 2084
imp 2890 89
all 2891
imp 2892 89
+ 2089 2887
= 17 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 89
imp 2081 2902
imp 2903 89
imp 2904 89
imp 254 2905
imp 2906 89
imp 2907 89
imp 237 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2849 104
imp 1564 2917
= 780 2652
imp 2919 89
all 2920
imp 2921 89
+ 2657 112
= 17 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2922 2928
imp 2929 89
imp 2930 89
imp 2650 2931
imp 2932 89
imp 2933 89
imp 254 2934
imp 2935 89
imp 2936 89
imp 237 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 104
imp 2680 2946
all 2947
spec 1276 112 1608
spec 2948 1 2949
spec 2918 17 2950
mp 2790 1608 1608
intro 2952
intro 2953
mp 2819 1608 2954
intro 2955
dne 2956
mp 2790 2951 2957
mp 1413 2958 1608
mp 2817 1608 1608
intro 2960
intro 2961
mp 2819 1608 2962
intro 2963
dne 2964
subst 2916 1 17 2959 2965
mp 2478 1608 2966
intro 2967
gen 2968
mp 2822 2886 2969
intro 2970
dne 2971
intro 2972
intro 2973
gen 2974
gen 2975
gen 2976
mp 1385 2763 2977
intro 2978
spec 1348 1 1608
mp 1276 1608 1608
intro 2981
intro 2982
mp 1347 2980 2983
intro 2984
dne 2985
gen 2986
mp 1350 2979 2987
intro 2988
imp 2014 104
imp 2351 2990
all 2991
all 2992
imp 2993 89
imp 1345 2994
imp 2995 89
imp 1348 2996
all 2997
imp 1108 104
imp 2428 2999
all 3000
all 3001
= 677 241
imp 3003 89
all 3004
imp 3005 89
+ 246 127
= 17 3007
imp 3008 89
all 3009
imp 3010 89
imp 3011 89
imp 3006 3012
imp 3013 89
imp 3014 89
imp 344 3015
imp 3016 89
imp 3017 89
imp 254 3018
imp 3019 89
imp 3020 89
imp 237 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 1078 104
imp 3029 3030
all 3031
all 3032
imp 3033 89
imp 3002 3034
imp 3035 89
ind 1348
= 17 1
spec 1109 1 1608
mp 1108 3039 1608
subst 2305 1 0 3040 2309
mp 2428 2429 1608
subst 3038 0 1 3041 3042
intro 3043
intro 3044
gen 3045
gen 3046
mp 3002 1608 3047
spec 1080 5 1608
mp 3029 3049 1608
subst 3038 51 1 2310 3050
intro 3051
intro 3052
gen 3053
gen 3054
mp 3033 3048 3055
intro 3056
mp 3036 3037 3057
mp 1345 1608 1608
intro 3059
intro 3060
mp 1347 1608 3061
intro 3062
dne 3063
mp 1345 1608 3064
= 112 8
imp 3066 89
imp 1603 3067
imp 3068 89
imp 3069 89
imp 1564 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 2718 1231
imp 3078 89
imp 3079 89
imp 2680 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 1480 3088
spec 1244 17 1608
spec 3089 5 3090
mp 2351 3091 1608
= 112 17
v n12
= 257 3094
imp 3095 89
all 3096
imp 3097 89
imp 3098 312
all 3099
all 3100
all 3101
* 1190 5
s 3103
= 677 3104
imp 3105 89
all 3106
imp 3107 89
* 1 3104
+ 3109 127
= 17 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3108 3115
imp 3116 89
imp 3117 89
imp 3102 3118
imp 3119 89
imp 3120 89
imp 254 3121
imp 3122 89
imp 3123 89
imp 237 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
s 3094
= 257 3133
imp 3134 89
all 3135
imp 3136 89
imp 3137 312
all 3138
all 3139
all 3140
* 1441 5
s 3142
= 780 3143
imp 3144 89
all 3145
imp 3146 89
* 1 3143
+ 3148 112
= 17 3149
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
imp 3147 3154
imp 3155 89
imp 3156 89
imp 3141 3157
imp 3158 89
imp 3159 89
imp 254 3160
imp 3161 89
imp 3162 89
imp 237 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
= 127 8
imp 3172 89
imp 3171 3173
imp 3174 89
imp 3175 89
imp 3132 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
= 1386 2084
imp 3184 89
all 3185
imp 3186 89
+ 2089 268
= 17 3188
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
imp 3187 3193
imp 3194 89
imp 3195 89
imp 2081 3196
imp 3197 89
imp 3198 89
imp 254 3199
imp 3200 89
imp 3201 89
imp 237 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
v n13
= 257 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 312
all 3216
all 3217
all 3218
* 1565 5
s 3220
= 677 3221
imp 3222 89
all 3223
imp 3224 89
* 1 3221
+ 3226 127
= 17 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3225 3232
imp 3233 89
imp 3234 89
imp 3219 3235
imp 3236 89
imp 3237 89
imp 254 3238
imp 3239 89
imp 3240 89
imp 237 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
s 3211
= 257 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 312
all 3255
all 3256
all 3257
* 2073 5
s 3259
= 780 3260
imp 3261 89
all 3262
imp 3263 89
* 1 3260
+ 3265 112
= 17 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3264 3271
imp 3272 89
imp 3273 89
imp 3258 3274
imp 3275 89
imp 3276 89
imp 254 3277
imp 3278 89
imp 3279 89
imp 237 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 1231
imp 3289 89
imp 3290 89
imp 3249 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 2576 3299
spec 1244 127 1608
spec 3300 17 3301
mp 3210 3302 1608
= 127 112
= 268 127
= 627 1
+ 112 17
= 1351 1
= 1 268
refl 127
law 3310
subst 3309 127 8 1608 3311
= 1658 18
= 1 127
= 1750 3104
imp 3315 89
all 3316
imp 3317 89
+ 3109 627
= 17 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 3326 89
imp 3102 3327
imp 3328 89
imp 3329 89
imp 254 3330
imp 3331 89
imp 3332 89
imp 237 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
= 1960 3221
imp 3342 89
all 3343
imp 3344 89
+ 3226 634
= 17 3346
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
imp 3345 3351
imp 3352 89
imp 3353 89
imp 3219 3354
imp 3355 89
imp 3356 89
imp 254 3357
imp 3358 89
imp 3359 89
imp 237 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
= 780 3221
imp 3369 89
all 3370
imp 3371 89
+ 3226 112
= 17 3373
imp 3374 89
all 3375
imp 3376 89
imp 3377 89
imp 3372 3378
imp 3379 89
imp 3380 89
imp 3219 3381
imp 3382 89
imp 3383 89
imp 254 3384
imp 3385 89
imp 3386 89
imp 237 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
= 127 1
imp 3395 3396
imp 3368 3397
v n14
= 257 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 312
all 3404
all 3405
all 3406
* 2509 5
s 3408
= 677 3409
imp 3410 89
all 3411
imp 3412 89
* 1 3409
+ 3414 127
= 17 3415
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3413 3420
imp 3421 89
imp 3422 89
imp 3407 3423
imp 3424 89
imp 3425 89
imp 254 3426
imp 3427 89
imp 3428 89
imp 237 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
= 780 3409
imp 3438 89
all 3439
imp 3440 89
+ 3414 112
= 17 3442
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
imp 3441 3447
imp 3448 89
imp 3449 89
imp 3407 3450
imp 3451 89
imp 3452 89
imp 254 3453
imp 3454 89
imp 3455 89
imp 237 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 104
imp 3437 3465
all 3466
all 3467
s 3399
= 257 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 312
all 3474
all 3475
all 3476
* 2510 5
s 3478
= 677 3479
imp 3480 89
all 3481
imp 3482 89
* 1 3479
+ 3484 127
= 17 3485
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
imp 3483 3490
imp 3491 89
imp 3492 89
imp 3477 3493
imp 3494 89
imp 3495 89
imp 254 3496
imp 3497 89
imp 3498 89
imp 237 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 89
all 3505
imp 3506 89
= 780 3479
imp 3508 89
all 3509
imp 3510 89
+ 3484 112
= 17 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3511 3517
imp 3518 89
imp 3519 89
imp 3477 3520
imp 3521 89
imp 3522 89
imp 254 3523
imp 3524 89
imp 3525 89
imp 237 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 104
imp 3507 3535
all 3536
all 3537
imp 3538 89
imp 3468 3539
mp 3468 1608 1608
intro 3541
intro 3542
mp 3540 1608 3543
intro 3544
dne 3545
spec 3467 112 3546
spec 3398 5 3547
mp 3341 3548 1608
mp 3132 3549 1608
refl 112
law 3551
subst 3314 112 5 3550 3552
= 25 18
= 1386 3143
imp 3555 89
all 3556
imp 3557 89
+ 3148 268
= 17 3559
imp 3560 89
all 3561
imp 3562 89
imp 3563 89
imp 3558 3564
imp 3565 89
imp 3566 89
imp 3141 3567
imp 3568 89
imp 3569 89
imp 254 3570
imp 3571 89
imp 3572 89
imp 237 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
= 1750 3260
imp 3582 89
all 3583
imp 3584 89
+ 3265 627
= 17 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3585 3591
imp 3592 89
imp 3593 89
imp 3258 3594
imp 3595 89
imp 3596 89
imp 254 3597
imp 3598 89
imp 3599 89
imp 237 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
= 112 1
imp 3288 3609
imp 3608 3610
mp 3538 1608 1608
intro 3612
intro 3613
mp 3540 1608 3614
intro 3615
dne 3616
spec 3537 17 3617
spec 3611 1 3618
mp 3581 3619 1608
mp 3171 3620 1608
subst 1905 17 1 3621 2187
refl 8
law 3623
subst 3554 1 17 3622 3624
subst 3313 5 112 3553 3625
subst 3308 8 127 3312 3626
subst 3306 3307 127 3627 1608
intro 3628
mp 3172 1608 1608
intro 3630
intro 3631
mp 3174 1608 3632
intro 3633
dne 3634
mp 3172 3629 3635
intro 3636
mp 3171 1608 1608
intro 3638
intro 3639
mp 3174 1608 3640
intro 3641
dne 3642
mp 3171 3637 3643
intro 3644
mp 3175 1608 1608
intro 3646
intro 3647
mp 3177 1608 3648
intro 3649
dne 3650
mp 3175 3645 3651
intro 3652
mp 3132 1608 1608
intro 3654
intro 3655
mp 3177 1608 3656
intro 3657
dne 3658
mp 3132 3653 3659
intro 3660
mp 3178 3661 1608
mp 3305 1608 3662
intro 3663
gen 3664
mp 3180 1608 3665
intro 3666
dne 3667
mp 3304 1608 3668
intro 3669
gen 3670
mp 3183 3303 3671
intro 3672
dne 3673
intro 3674
mp 3066 1608 1608
intro 3676
intro 3677
mp 3068 1608 3678
intro 3679
dne 3680
mp 3066 3675 3681
intro 3682
mp 1603 1608 1608
intro 3684
intro 3685
mp 3068 1608 3686
intro 3687
dne 3688
mp 1603 3683 3689
intro 3690
mp 3069 1608 1608
intro 3692
intro 3693
mp 3071 1608 3694
intro 3695
dne 3696
mp 3069 3691 3697
intro 3698
mp 1564 1608 1608
intro 3700
intro 3701
mp 3071 1608 3702
intro 3703
dne 3704
mp 1564 3699 3705
intro 3706
mp 3072 3707 1608
mp 3093 1608 3708
intro 3709
gen 3710
mp 3074 1608 3711
intro 3712
dne 3713
mp 37 1608 3714
intro 3715
gen 3716
mp 3077 3092 3717
intro 3718
dne 3719
intro 3720
intro 3721
gen 3722
gen 3723
mp 2993 3065 3724
intro 3725
intro 3726
gen 3727
mp 2998 3058 3728
mp 1349 2989 3729
intro 3730
imp 3077 89
imp 2718 3173
imp 3733 89
imp 3734 89
imp 2680 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
* 678 17
s 3744
= 7 3745
imp 3746 89
all 3747
imp 3748 89
* 1 3745
+ 3750 5
= 112 3751
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
imp 3749 3756
imp 3757 89
imp 3758 89
all 3759
= 268 394
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 383 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
all 3770
spec 411 5 1608
spec 3771 1 3772
spec 409 112 3773
= 268 8
imp 3775 89
imp 3171 3776
imp 3777 89
imp 3778 89
imp 3132 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
* 1199 112
s 3788
= 7 3789
imp 3790 89
all 3791
imp 3792 89
* 1 3789
+ 3794 5
= 127 3795
imp 3796 89
all 3797
imp 3798 89
imp 3799 89
imp 3793 3800
imp 3801 89
imp 3802 89
all 3803
imp 862 89
all 3805
imp 3806 89
= 627 394
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 383 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
all 3817
spec 411 17 1608
spec 3818 5 3819
spec 3807 676 3820
= 627 8
imp 3822 89
imp 3288 3823
imp 3824 89
imp 3825 89
imp 3249 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
= 1386 3104
imp 3835 89
all 3836
imp 3837 89
+ 3109 268
= 17 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
imp 3846 89
imp 3102 3847
imp 3848 89
imp 3849 89
imp 254 3850
imp 3851 89
imp 3852 89
imp 237 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
= 268 25
imp 3862 89
imp 3171 3863
imp 3864 89
imp 3865 89
imp 3861 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
spec 3832 5 1608
spec 3869 1 1608
= 268 230
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
imp 228 3878
imp 3879 89
= 268 247
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 245 3885
imp 3886 89
= 805 270
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 267 3892
imp 3893 89
= 805 285
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
imp 283 3899
imp 3900 89
= 805 303
imp 3902 89
all 3903
imp 3904 89
imp 3905 89
imp 301 3906
imp 3907 89
imp 3901 3908
imp 3894 3909
imp 1530 3910
all 3911
all 3912
all 3913
= 268 2827
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 2826 3919
imp 3920 89
imp 3921 89
imp 3914 3922
imp 3923 89
imp 3924 89
imp 3887 3925
imp 3926 89
imp 3927 89
imp 3880 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
spec 2678 112 1608
* 51 112
s 3935
= 216 3936
imp 3937 89
all 3938
imp 3939 89
* 1 3936
+ 3941 0
= 127 3942
imp 3943 89
all 3944
imp 3945 89
imp 3946 89
imp 3940 3947
imp 3948 89
* 238 112
s 3950
= 239 3951
imp 3952 89
all 3953
imp 3954 89
* 1 3951
+ 3956 51
= 127 3957
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
imp 3955 3962
imp 3963 89
* 255 627
s 3965
= 169 3966
imp 3967 89
all 3968
imp 3969 89
* 1 3966
+ 3971 17
= 634 3972
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
imp 3970 3977
imp 3978 89
* 256 627
s 3980
= 7 3981
imp 3982 89
all 3983
imp 3984 89
* 1 3981
+ 3986 5
= 634 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
imp 3985 3992
imp 3993 89
* 295 627
s 3995
= 294 3996
imp 3997 89
all 3998
imp 3999 89
* 1 3996
+ 4001 18
= 634 4002
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
imp 4000 4007
imp 4008 89
imp 3994 4009
imp 3979 4010
imp 1154 4011
all 4012
all 4013
all 4014
* 1159 112
s 4016
= 169 4017
imp 4018 89
all 4019
imp 4020 89
* 1 4017
+ 4022 17
= 127 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 4021 4028
imp 4029 89
imp 4030 89
imp 4015 4031
imp 4032 89
imp 4033 89
imp 3964 4034
imp 4035 89
imp 4036 89
imp 3949 4037
imp 4038 89
spec 3931 17 1608
mp 3949 1608 1608
mp 3964 1608 1608
+ 882 1
= 4043 2073
imp 4044 89
all 4045
imp 4046 89
* 676 634
s 4048
= 780 4049
imp 4050 89
all 4051
imp 4052 89
* 1 4049
+ 4054 112
= 805 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
* 882 634
s 4063
= 7 4064
imp 4065 89
all 4066
imp 4067 89
* 1 4064
+ 4069 5
= 805 4070
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
imp 4068 4075
imp 4076 89
s 135
+ 4078 1
* 1120 634
s 4080
= 4079 4081
imp 4082 89
all 4083
imp 4084 89
* 1 4081
+ 4086 135
= 805 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
imp 4085 4092
imp 4093 89
imp 4077 4094
imp 4062 4095
imp 4047 4096
+ 964 1
= 4098 2510
imp 4099 89
all 4100
imp 4101 89
* 678 805
s 4103
= 169 4104
imp 4105 89
all 4106
imp 4107 89
* 1 4104
+ 4109 17
= 838 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4108 4115
imp 4116 89
* 964 805
s 4118
= 7 4119
imp 4120 89
all 4121
imp 4122 89
* 1 4119
+ 4124 5
= 838 4125
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
imp 4123 4130
imp 4131 89
* 965 805
s 4133
= 294 4134
imp 4135 89
all 4136
imp 4137 89
* 1 4134
+ 4139 18
= 838 4140
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
imp 4138 4145
imp 4146 89
imp 4132 4147
imp 4117 4148
imp 4102 4149
all 4150
s 3133
= 257 4152
imp 4153 89
all 4154
imp 4155 89
* 255 838
s 4157
= 169 4158
imp 4159 89
all 4160
imp 4161 89
* 1 4158
+ 4163 17
= 1526 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4162 4169
imp 4170 89
* 256 838
s 4172
= 7 4173
imp 4174 89
all 4175
imp 4176 89
* 1 4173
+ 4178 5
= 1526 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
imp 4177 4184
imp 4185 89
* 295 838
s 4187
= 294 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 18
= 1526 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
imp 4186 4201
imp 4171 4202
imp 4156 4203
all 4204
all 4205
spec 4206 17 1608
spec 4151 5 4207
spec 4097 1 4208
+ 838 1
= 4210 1441
imp 4211 89
all 4212
imp 4213 89
= 4043 1526
imp 4215 89
all 4216
imp 4217 89
+ 1526 1
= 4219 5
imp 4220 89
all 4221
imp 4222 89
= 4043 5
imp 4224 89
all 4225
imp 4226 89
imp 4223 4227
imp 4218 4228
= 4098 17
imp 4230 89
all 4231
imp 4232 89
= 4098 5
imp 4234 89
all 4235
imp 4236 89
imp 108 4237
imp 4233 4238
all 4239
s 168
spec 125 4241 1608
spec 4240 805 4242
spec 4229 952 4243
mp 1154 4244 1608
+ 1190 1
= 4246 1441
imp 4247 89
all 4248
imp 4249 89
= 4210 1190
imp 4251 89
all 4252
imp 4253 89
= 4219 1565
imp 4255 89
all 4256
imp 4257 89
+ 1565 1
= 4259 5
imp 4260 89
all 4261
imp 4262 89
imp 4263 4223
imp 4258 4264
+ 2508 1
= 4266 17
imp 4267 89
all 4268
imp 4269 89
= 4266 5
imp 4271 89
all 4272
imp 4273 89
imp 108 4274
imp 4270 4275
all 4276
spec 125 805 1608
spec 4277 951 4278
spec 4265 952 4279
spec 102 805 1608
mp 4254 4280 4281
= 4246 1190
imp 4283 89
all 4284
imp 4285 89
= 4259 1565
imp 4287 89
all 4288
imp 4289 89
imp 4263 4263
imp 4290 4291
+ 2509 1
= 4293 17
imp 4294 89
all 4295
imp 4296 89
= 4293 5
imp 4298 89
all 4299
imp 4300 89
imp 108 4301
imp 4297 4302
all 4303
spec 125 951 1608
spec 4304 951 4305
spec 4292 952 4306
spec 92 951 1608
mp 4286 4307 4308
spec 102 951 1608
mp 4250 4309 4310
mp 4250 4282 4311
mp 4214 4245 4312
mp 1445 4209 4313
mp 3979 4314 1608
mp 3994 4315 1608
intro 4316
intro 4317
intro 4318
gen 4319
gen 4320
gen 4321
mp 4015 1608 4322
mp 4030 4323 1608
intro 4324
mp 4033 4042 4325
intro 4326
mp 4036 4041 4327
intro 4328
mp 4039 4040 4329
intro 4330
mp 3933 3934 4331
intro 4332
mp 2680 1608 4333
imp 1569 3910
all 4335
all 4336
all 4337
= 169 1575
imp 4339 89
all 4340
imp 4341 89
+ 1580 17
= 268 4343
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
imp 4342 4348
imp 4349 89
imp 4350 89
imp 4338 4351
imp 4352 89
imp 4353 89
imp 3887 4354
imp 4355 89
imp 4356 89
imp 3880 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
spec 2716 112 1608
imp 1194 4011
all 4364
all 4365
all 4366
imp 4367 3803
imp 4368 89
imp 4369 89
imp 3964 4370
imp 4371 89
imp 4372 89
imp 3949 4373
imp 4374 89
spec 4360 17 1608
= 4043 1565
imp 4377 89
all 4378
imp 4379 89
imp 4263 4227
imp 4380 4381
spec 4240 951 4242
spec 4382 952 4383
mp 1194 4384 1608
mp 4250 4385 4310
mp 1445 4209 4386
mp 3979 4387 1608
mp 3994 4388 1608
intro 4389
intro 4390
intro 4391
gen 4392
gen 4393
gen 4394
mp 4367 1608 4395
mp 3802 4396 1608
intro 4397
mp 4369 4042 4398
intro 4399
mp 4372 4041 4400
intro 4401
mp 4375 4376 4402
intro 4403
mp 4362 4363 4404
intro 4405
mp 2718 1608 4406
* 1450 112
s 4408
= 294 4409
imp 4410 89
all 4411
imp 4412 89
* 1 4409
+ 4414 18
= 127 4415
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
imp 4413 4420
imp 4421 89
= 1386 4409
imp 4423 89
all 4424
imp 4425 89
+ 4414 268
= 127 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
* 2082 127
s 4435
= 1750 4436
imp 4437 89
all 4438
imp 4439 89
* 1 4436
+ 4441 627
= 268 4442
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
imp 4440 4447
imp 4448 89
= 7 4436
imp 4450 89
all 4451
imp 4452 89
+ 4441 5
= 268 4454
imp 4455 89
all 4456
imp 4457 89
imp 4458 89
imp 4453 4459
imp 4460 89
= 268 1
imp 4461 4462
imp 4449 4463
* 2519 268
s 4465
= 169 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 17
= 627 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
= 7 4466
imp 4480 89
all 4481
imp 4482 89
+ 4471 5
= 627 4484
imp 4485 89
all 4486
imp 4487 89
imp 4488 89
imp 4483 4489
imp 4490 89
imp 4491 104
imp 4479 4492
all 4493
= 7 3966
imp 4495 89
all 4496
imp 4497 89
+ 3971 5
= 634 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
imp 4498 4504
imp 4505 89
imp 4506 104
imp 3979 4507
all 4508
all 4509
= 805 732
imp 4511 89
all 4512
imp 4513 89
imp 4514 89
imp 731 4515
imp 4516 89
imp 4517 104
imp 3894 4518
all 4519
all 4520
all 4521
spec 745 112 1608
spec 4522 17 4523
spec 4510 964 4524
spec 4494 127 4525
spec 4464 8 4526
mp 4434 4527 1608
+ 1199 1
= 4529 1199
imp 4530 89
all 4531
imp 4532 89
+ 1111 1
= 4534 1111
imp 4535 89
all 4536
imp 4537 89
* 873 127
s 4539
= 780 4540
imp 4541 89
all 4542
imp 4543 89
* 1 4540
+ 4545 112
= 268 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4544 4551
imp 4552 89
* 1111 127
s 4554
= 7 4555
imp 4556 89
all 4557
imp 4558 89
* 1 4555
+ 4560 5
= 268 4561
imp 4562 89
all 4563
imp 4564 89
imp 4565 89
imp 4559 4566
imp 4567 89
= 4079 4436
imp 4569 89
all 4570
imp 4571 89
+ 4441 135
= 268 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
imp 4572 4578
imp 4579 89
imp 4568 4580
imp 4553 4581
imp 4538 4582
+ 952 1
= 4584 952
imp 4585 89
all 4586
imp 4587 89
* 951 268
s 4589
= 169 4590
imp 4591 89
all 4592
imp 4593 89
* 1 4590
+ 4595 17
= 627 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4594 4601
imp 4602 89
* 952 268
s 4604
= 7 4605
imp 4606 89
all 4607
imp 4608 89
* 1 4605
+ 4610 5
= 627 4611
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
imp 4609 4616
imp 4617 89
= 294 4466
imp 4619 89
all 4620
imp 4621 89
+ 4471 18
= 627 4623
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
imp 4622 4628
imp 4629 89
imp 4618 4630
imp 4603 4631
imp 4588 4632
all 4633
imp 1445 4011
all 4635
all 4636
spec 4637 268 1608
spec 4634 5 4638
spec 4583 1 4639
spec 92 964 1608
mp 4533 4640 4641
mp 4030 4642 1608
mp 3802 4643 1608
mp 4422 4528 4644
mp 3172 4407 4645
intro 4646
mp 3734 4334 4647
intro 4648
mp 3737 3873 4649
intro 4650
mp 3871 3872 4651
intro 4652
mp 3834 1608 4653
intro 4654
gen 4655
mp 3804 3821 4656
intro 4657
dne 4658
mp 3787 1608 4659
intro 4660
gen 4661
mp 3760 3774 4662
intro 4663
dne 4664
intro 4665
mp 1135 1608 1608
intro 4667
intro 4668
mp 1137 1608 4669
intro 4670
dne 4671
mp 1135 4666 4672
intro 4673
mp 1119 1608 1608
intro 4675
intro 4676
mp 1137 1608 4677
intro 4678
dne 4679
mp 1119 4674 4680
intro 4681
mp 1138 1608 1608
intro 4683
intro 4684
mp 1140 1608 4685
intro 4686
dne 4687
mp 1138 4682 4688
intro 4689
mp 254 1608 1608
intro 4691
intro 4692
mp 1140 1608 4693
intro 4694
dne 4695
mp 254 4690 4696
intro 4697
mp 1141 1608 1608
intro 4699
intro 4700
mp 1143 1608 4701
intro 4702
dne 4703
mp 1141 4698 4704
intro 4705
mp 237 1608 1608
intro 4707
intro 4708
mp 1143 1608 4709
intro 4710
dne 4711
mp 237 4706 4712
intro 4713
mp 1144 4714 1608
mp 3743 1608 4715
intro 4716
gen 4717
mp 1146 1608 4718
intro 4719
dne 4720
mp 3732 1608 4721
intro 4722
gen 4723
mp 1149 1608 4724
intro 4725
dne 4726
intro 4727
gen 4728
gen 4729
mp 1245 3731 4730
intro 4731
= 5 0
* 51 17
s 4734
= 677 4735
imp 4736 89
all 4737
imp 4738 89
* 1 4735
+ 4740 127
= 112 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4739 4746
imp 4747 89
= 7 4735
imp 4749 89
all 4750
imp 4751 89
+ 4740 5
= 112 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4752 4758
imp 4759 89
imp 4760 3609
imp 4748 4761
= 169 3936
imp 4763 89
all 4764
imp 4765 89
+ 3941 17
= 127 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
imp 4766 4772
imp 4773 89
= 7 3936
imp 4775 89
all 4776
imp 4777 89
+ 3941 5
= 127 4779
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
imp 4778 4784
imp 4785 89
imp 4786 104
imp 4774 4787
all 4788
= 627 270
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
imp 267 4794
imp 4795 89
= 627 732
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
imp 731 4801
imp 4802 89
imp 4803 104
imp 4796 4804
all 4805
all 4806
all 4807
spec 745 5 1608
spec 4808 1 4809
spec 743 0 4810
spec 4789 17 4811
spec 4762 0 4812
mp 1093 4813 1608
mp 237 4814 1608
intro 4815
mp 1093 1608 1608
intro 4817
intro 4818
mp 1095 1608 4819
intro 4820
dne 4821
mp 1093 4816 4822
intro 4823
mp 316 1608 1608
intro 4825
intro 4826
mp 1095 1608 4827
intro 4828
dne 4829
mp 316 4824 4830
intro 4831
mp 1096 1608 1608
intro 4833
intro 4834
mp 1098 1608 4835
intro 4836
dne 4837
mp 1096 4832 4838
intro 4839
mp 1098 1608 4693
intro 4841
dne 4842
mp 254 4840 4843
intro 4844
mp 1099 1608 1608
intro 4846
intro 4847
mp 1101 1608 4848
intro 4849
dne 4850
mp 1099 4845 4851
intro 4852
mp 1101 1608 4709
intro 4854
dne 4855
mp 237 4853 4856
intro 4857
mp 1102 4858 1608
mp 2376 1608 4859
intro 4860
gen 4861
mp 1104 1608 4862
intro 4863
dne 4864
mp 4733 1608 4865
intro 4866
gen 4867
mp 1107 1608 4868
intro 4869
dne 4870
intro 4871
gen 4872
mp 1110 4732 4873
intro 4874
= 5 51
= 17 51
* 238 17
s 4878
= 677 4879
imp 4880 89
all 4881
imp 4882 89
* 1 4879
+ 4884 127
= 112 4885
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
imp 4883 4890
imp 4891 89
= 7 4879
imp 4893 89
all 4894
imp 4895 89
+ 4884 5
= 112 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4896 4902
imp 4903 89
imp 4904 3609
imp 4892 4905
= 169 3951
imp 4907 89
all 4908
imp 4909 89
+ 3956 17
= 127 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4910 4916
imp 4917 89
= 7 3951
imp 4919 89
all 4920
imp 4921 89
+ 3956 5
= 127 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4922 4928
imp 4929 89
imp 4930 104
imp 4918 4931
all 4932
spec 743 51 4810
spec 4933 17 4934
spec 4906 51 4935
mp 1063 4936 1608
mp 254 4937 1608
intro 4938
mp 1063 1608 1608
intro 4940
intro 4941
mp 1065 1608 4942
intro 4943
dne 4944
mp 1063 4939 4945
intro 4946
mp 344 1608 1608
intro 4948
intro 4949
mp 1065 1608 4950
intro 4951
dne 4952
mp 344 4947 4953
intro 4954
mp 1066 1608 1608
intro 4956
intro 4957
mp 1068 1608 4958
intro 4959
dne 4960
mp 1066 4955 4961
intro 4962
mp 1068 1608 4693
intro 4964
dne 4965
mp 254 4963 4966
intro 4967
mp 1069 1608 1608
intro 4969
intro 4970
mp 1071 1608 4971
intro 4972
dne 4973
mp 1069 4968 4974
intro 4975
mp 1071 1608 4709
intro 4977
dne 4978
mp 237 4976 4979
intro 4980
mp 1072 4981 1608
mp 4877 1608 4982
intro 4983
gen 4984
mp 1074 1608 4985
intro 4986
dne 4987
mp 4876 1608 4988
intro 4989
gen 4990
mp 1077 1608 4991
intro 4992
dne 4993
intro 4994
gen 4995
mp 1081 4875 4996
intro 4997
+ 676 17
+ 4999 1
= 5000 135
imp 5001 89
all 5002
imp 5003 89
= 1041 4999
imp 5005 89
all 5006
imp 5007 89
+ 268 112
s 5009
+ 5010 1
+ 678 112
= 5011 5012
imp 5013 89
all 5014
imp 5015 89
+ 5012 1
= 5017 5
imp 5018 89
all 5019
imp 5020 89
= 5011 5
imp 5022 89
all 5023
imp 5024 89
imp 5021 5025
imp 5016 5026
+ 627 127
s 5028
+ 5029 1
= 5030 17
imp 5031 89
all 5032
imp 5033 89
= 5030 5
imp 5035 89
all 5036
imp 5037 89
imp 108 5038
imp 5034 5039
all 5040
+ 255 5
spec 125 4078 1608
spec 5041 5042 5043
spec 5027 25 5044
= 4078 5042
= 1040 1
imp 5047 5025
spec 110 4078 1608
spec 5048 5042 5049
= 1 4999
s 128
= 677 5052
spec 11 112 1608
spec 5053 5 5054
refl 5042
law 5056
subst 5051 5042 4078 5055 5057
mp 5046 5050 5058
mp 5008 5045 5059
= 1386 127
imp 5061 89
all 5062
imp 5063 89
= 5017 2381
imp 5065 89
all 5066
imp 5067 89
imp 121 5068
imp 5064 5069
= 1750 268
imp 5071 89
all 5072
imp 5073 89
+ 1159 17
+ 5075 1
= 5076 590
imp 5077 89
all 5078
imp 5079 89
imp 108 5080
imp 5074 5081
all 5082
= 1960 112
imp 5084 89
all 5085
imp 5086 89
+ 873 17
+ 5088 1
= 5089 135
imp 5090 89
all 5091
imp 5092 89
imp 108 5093
imp 5087 5094
all 5095
all 5096
spec 144 255 1608
spec 5097 17 5098
spec 5083 5 5099
spec 5070 1 5100
mp 1039 5101 1608
mp 108 5102 1608
mp 5004 5060 5103
intro 5104
intro 5105
gen 5106
gen 5107
gen 5108
gen 5109
mp 1051 4998 5110
intro 5111
imp 1034 1007
all 5113
imp 1108 89
all 5115
imp 5116 89
ind 1034
spec 5115 0 1608
mp 331 5119 1608
intro 5120
mp 5117 5118 5121
spec 1007 1 1608
intro 5123
gen 5124
mp 5114 5122 5125
mp 1035 5112 5126
intro 5127
imp 1150 89
all 5129
imp 5130 89
imp 1007 5131
all 5132
imp 1078 89
all 5134
imp 5135 89
ind 1007
spec 5134 51 1608
mp 359 5138 1608
intro 5139
mp 5136 5137 5140
imp 2014 89
all 5142
imp 5143 89
imp 2822 89
imp 1341 5145
spec 1003 5 1608
spec 5146 1 5147
mp 912 5148 1608
imp 1480 89
all 5150
imp 5151 89
spec 5150 13 1608
mp 995 1608 1608
intro 5154
intro 5155
mp 997 1608 5156
intro 5157
dne 5158
mp 995 5153 5159
intro 5160
mp 5152 1608 5161
intro 5162
gen 5163
mp 1000 5149 5164
intro 5165
dne 5166
mp 5144 1608 5167
intro 5168
gen 5169
mp 1006 1608 5170
intro 5171
dne 5172
intro 5173
gen 5174
mp 5133 5141 5175
mp 1008 5128 5176
intro 5177
= 2889 1452
imp 5179 89
all 5180
imp 5181 89
+ 1457 2887
= 17 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5182 5188
imp 5189 89
imp 5190 89
imp 1449 5191
imp 5192 89
imp 5193 89
imp 254 5194
imp 5195 89
imp 5196 89
imp 237 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 2790 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
+ 112 627
s 5212
+ 5213 1
= 5214 2084
imp 5215 89
all 5216
imp 5217 89
+ 2089 5212
= 17 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5218 5224
imp 5225 89
imp 5226 89
imp 2081 5227
imp 5228 89
imp 5229 89
imp 254 5230
imp 5231 89
imp 5232 89
imp 237 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 2849 5242
imp 5243 89
imp 5244 89
all 5245
imp 5246 89
+ 112 634
s 5248
+ 5249 1
= 5250 2521
imp 5251 89
all 5252
imp 5253 89
+ 2526 5248
= 17 5255
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
imp 5254 5260
imp 5261 89
imp 5262 89
imp 2518 5263
imp 5264 89
imp 5265 89
imp 254 5266
imp 5267 89
imp 5268 89
imp 237 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 2945 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
spec 5281 1 1608
= 127 230
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
imp 228 5289
imp 5290 89
= 127 247
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
imp 245 5296
imp 5297 89
= 634 270
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
imp 267 5303
imp 5304 89
= 634 285
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 283 5310
imp 5311 89
= 634 303
imp 5313 89
all 5314
imp 5315 89
imp 5316 89
imp 301 5317
imp 5318 89
imp 5312 5319
imp 5305 5320
imp 1154 5321
all 5322
all 5323
all 5324
= 169 1161
imp 5326 89
all 5327
imp 5328 89
+ 1166 17
= 127 5330
imp 5331 89
all 5332
imp 5333 89
imp 5334 89
imp 5329 5335
imp 5336 89
imp 5337 89
imp 5325 5338
imp 5339 89
imp 5340 89
imp 5298 5341
imp 5342 89
imp 5343 89
imp 5291 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
spec 2847 17 1608
= 216 4735
imp 5351 89
all 5352
imp 5353 89
+ 4740 0
= 112 5355
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
imp 5354 5360
imp 5361 89
= 239 4879
imp 5363 89
all 5364
imp 5365 89
+ 4884 51
= 112 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5366 5372
imp 5373 89
= 169 514
imp 5375 89
all 5376
imp 5377 89
* 1 514
+ 5379 17
= 627 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
* 256 268
s 5388
= 7 5389
imp 5390 89
all 5391
imp 5392 89
* 1 5389
+ 5394 5
= 627 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5393 5400
imp 5401 89
* 295 268
s 5403
= 294 5404
imp 5405 89
all 5406
imp 5407 89
* 1 5404
+ 5409 18
= 627 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5408 5415
imp 5416 89
imp 5402 5417
imp 5387 5418
imp 916 5419
all 5420
all 5421
all 5422
imp 5423 3759
imp 5424 89
imp 5425 89
imp 5374 5426
imp 5427 89
imp 5428 89
imp 5362 5429
imp 5430 89
spec 5347 5 1608
mp 5362 1608 1608
mp 5374 1608 1608
= 4043 1190
imp 5435 89
all 5436
imp 5437 89
* 676 627
s 5439
= 780 5440
imp 5441 89
all 5442
imp 5443 89
* 1 5440
+ 5445 112
= 634 5446
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 5444 5451
imp 5452 89
* 882 627
s 5454
= 7 5455
imp 5456 89
all 5457
imp 5458 89
* 1 5455
+ 5460 5
= 634 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5459 5466
imp 5467 89
* 1120 627
s 5469
= 4079 5470
imp 5471 89
all 5472
imp 5473 89
* 1 5470
+ 5475 135
= 634 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5474 5481
imp 5482 89
imp 5468 5483
imp 5453 5484
imp 5438 5485
= 4098 1565
imp 5487 89
all 5488
imp 5489 89
* 678 634
s 5491
= 169 5492
imp 5493 89
all 5494
imp 5495 89
* 1 5492
+ 5497 17
= 805 5498
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
imp 5496 5503
imp 5504 89
* 964 634
s 5506
= 7 5507
imp 5508 89
all 5509
imp 5510 89
* 1 5507
+ 5512 5
= 805 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5511 5518
imp 5519 89
* 965 634
s 5521
= 294 5522
imp 5523 89
all 5524
imp 5525 89
* 1 5522
+ 5527 18
= 805 5528
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
imp 5526 5533
imp 5534 89
imp 5520 5535
imp 5505 5536
imp 5490 5537
all 5538
* 255 805
s 5540
= 169 5541
imp 5542 89
all 5543
imp 5544 89
* 1 5541
+ 5546 17
= 838 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
* 256 805
s 5555
= 7 5556
imp 5557 89
all 5558
imp 5559 89
* 1 5556
+ 5561 5
= 838 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5560 5567
imp 5568 89
* 295 805
s 5570
= 294 5571
imp 5572 89
all 5573
imp 5574 89
* 1 5571
+ 5576 18
= 838 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5575 5582
imp 5583 89
imp 5569 5584
imp 5554 5585
imp 2684 5586
all 5587
all 5588
spec 5589 17 1608
spec 5539 5 5590
spec 5486 1 5591
+ 805 1
= 5593 951
imp 5594 89
all 5595
imp 5596 89
= 4043 838
imp 5598 89
all 5599
imp 5600 89
= 4210 5
imp 5602 89
all 5603
imp 5604 89
imp 5605 4227
imp 5601 5606
spec 4240 634 4242
spec 5607 873 5608
mp 916 5609 1608
spec 102 634 1608
mp 5597 5610 5611
mp 1280 5592 5612
mp 5387 5613 1608
mp 5402 5614 1608
intro 5615
intro 5616
intro 5617
gen 5618
gen 5619
gen 5620
mp 5423 1608 5621
mp 3758 5622 1608
intro 5623
mp 5425 5434 5624
intro 5625
mp 5428 5433 5626
intro 5627
mp 5431 5432 5628
intro 5629
mp 5349 5350 5630
intro 5631
mp 2849 1608 5632
= 169 1441
imp 5634 89
all 5635
imp 5636 89
imp 643 401
imp 5637 5638
all 5639
all 5640
imp 5641 89
imp 5226 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
= 169 2073
imp 5650 89
all 5651
imp 5652 89
imp 5653 815
all 5654
all 5655
imp 5656 89
imp 2561 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 847 401
imp 798 5666
all 5667
all 5668
imp 5669 89
imp 794 5670
imp 5671 89
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
all 5678
= 1526 807
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 804 5684
imp 5685 89
imp 5686 401
imp 798 5687
all 5688
all 5689
imp 5690 89
imp 794 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
all 5699
all 5700
spec 830 17 1608
spec 5701 5 5702
spec 5679 882 5703
spec 5665 1658 5704
+ 127 634
s 5706
+ 5707 1
= 5708 2521
imp 5709 89
all 5710
imp 5711 89
+ 2526 5706
= 17 5713
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 5712 5718
imp 5719 89
imp 5720 89
imp 2518 5721
imp 5722 89
imp 5723 89
imp 254 5724
imp 5725 89
imp 5726 89
imp 237 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 4156 312
all 5736
all 5737
all 5738
+ 268 805
s 5740
+ 5741 1
s 1441
* 5743 5
s 5744
= 5742 5745
imp 5746 89
all 5747
imp 5748 89
* 1 5745
+ 5750 5740
= 17 5751
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
imp 5749 5756
imp 5757 89
imp 5758 89
imp 5739 5759
imp 5760 89
imp 5761 89
imp 254 5762
imp 5763 89
imp 5764 89
imp 237 5765
imp 5766 89
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
all 5771
imp 5772 89
= 112 230
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 228 5778
imp 5779 89
= 112 247
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 245 5785
imp 5786 89
= 627 285
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
imp 283 5792
imp 5793 89
= 627 303
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 301 5799
imp 5800 89
imp 5794 5801
imp 4796 5802
imp 2514 5803
all 5804
all 5805
all 5806
= 112 5713
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
imp 5712 5812
imp 5813 89
imp 5814 89
imp 5807 5815
imp 5816 89
imp 5817 89
imp 5787 5818
imp 5819 89
imp 5820 89
imp 5780 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
spec 5771 5 1608
spec 5824 1 1608
* 51 127
s 5829
= 216 5830
imp 5831 89
all 5832
imp 5833 89
* 1 5830
+ 5835 0
= 268 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5834 5841
imp 5842 89
= 216 1111
imp 5844 89
all 5845
imp 5846 89
= 216 952
imp 5848 89
all 5849
imp 5850 89
* 51 268
s 5852
= 7 5853
imp 5854 89
all 5855
imp 5856 89
* 1 5853
+ 5858 5
= 627 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 5857 5864
imp 5865 89
imp 5866 4760
imp 5851 5867
spec 5640 0 1608
spec 5868 0 5869
spec 335 1159 1608
mp 5847 5870 5871
mp 5843 5872 1608
mp 237 1608 5873
* 238 127
s 5875
= 239 5876
imp 5877 89
all 5878
imp 5879 89
* 1 5876
+ 5881 51
= 268 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5880 5887
imp 5888 89
= 239 1111
imp 5890 89
all 5891
imp 5892 89
= 239 952
imp 5894 89
all 5895
imp 5896 89
* 238 268
s 5898
= 7 5899
imp 5900 89
all 5901
imp 5902 89
* 1 5899
+ 5904 5
= 627 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5903 5910
imp 5911 89
imp 5912 4904
imp 5897 5913
spec 5640 51 1608
spec 5914 51 5915
= 216 873
imp 5917 89
all 5918
imp 5919 89
imp 220 1888
spec 175 51 1608
spec 5921 1159 5922
spec 335 627 1608
mp 5920 5923 5924
mp 5893 5916 5925
mp 5889 5926 1608
mp 254 1608 5927
= 17 838
imp 5929 89
* 295 634
s 5931
= 294 5932
imp 5933 89
all 5934
imp 5935 89
* 1 5932
+ 5937 18
= 805 5938
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
imp 5936 5943
imp 5944 89
+ 295 1
= 5946 2073
imp 5947 89
all 5948
imp 5949 89
+ 1120 1
= 5951 2510
imp 5952 89
all 5953
imp 5954 89
* 1120 805
s 5956
= 7 5957
imp 5958 89
all 5959
imp 5960 89
* 1 5957
+ 5962 5
= 838 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
imp 5961 5968
imp 5969 89
* 1120 268
s 5971
= 7 5972
imp 5973 89
all 5974
imp 5975 89
* 1 5972
+ 5977 5
= 627 5978
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
imp 5976 5983
imp 5984 89
imp 5970 5985
imp 5955 5986
= 169 4152
imp 5988 89
all 5989
imp 5990 89
* 168 838
s 5992
= 7 5993
imp 5994 89
all 5995
imp 5996 89
* 1 5993
+ 5998 5
= 1526 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5997 6004
imp 6005 89
imp 6006 643
imp 5991 6007
all 6008
spec 6009 4241 1608
spec 5987 8 6010
= 5951 6
imp 6012 89
all 6013
imp 6014 89
imp 4227 6015
spec 175 4241 1608
spec 6016 1190 6017
mp 1569 6018 1608
mp 5950 6011 6019
* 256 634
s 6021
= 7 6022
imp 6023 89
all 6024
imp 6025 89
* 1 6022
+ 6027 5
= 805 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6026 6033
imp 6034 89
* 255 634
s 6036
= 169 6037
imp 6038 89
all 6039
imp 6040 89
* 1 6037
+ 6042 17
= 805 6043
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 6041 6048
imp 6049 89
= 4043 2509
imp 6051 89
all 6052
imp 6053 89
* 676 805
s 6055
= 780 6056
imp 6057 89
all 6058
imp 6059 89
* 1 6056
+ 6061 112
= 838 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6060 6067
imp 6068 89
* 882 805
s 6070
= 7 6071
imp 6072 89
all 6073
imp 6074 89
* 1 6071
+ 6076 5
= 838 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6075 6082
imp 6083 89
= 4079 5957
imp 6085 89
all 6086
imp 6087 89
+ 5962 135
= 838 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6088 6094
imp 6095 89
imp 6084 6096
imp 6069 6097
imp 6054 6098
= 4098 3133
imp 6100 89
all 6101
imp 6102 89
* 678 838
s 6104
= 169 6105
imp 6106 89
all 6107
imp 6108 89
* 1 6105
+ 6110 17
= 1526 6111
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
imp 6109 6116
imp 6117 89
* 964 838
s 6119
= 7 6120
imp 6121 89
all 6122
imp 6123 89
* 1 6120
+ 6125 5
= 1526 6126
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
imp 6124 6131
imp 6132 89
* 965 838
s 6134
= 294 6135
imp 6136 89
all 6137
imp 6138 89
* 1 6135
+ 6140 18
= 1526 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6139 6146
imp 6147 89
imp 6133 6148
imp 6118 6149
imp 6103 6150
all 6151
* 255 1526
s 6153
= 169 6154
imp 6155 89
all 6156
imp 6157 89
* 1 6154
+ 6159 17
= 2508 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 89
imp 6158 6165
imp 6166 89
* 256 1526
s 6168
= 7 6169
imp 6170 89
all 6171
imp 6172 89
* 1 6169
+ 6174 5
= 2508 6175
imp 6176 89
all 6177
imp 6178 89
imp 6179 89
imp 6173 6180
imp 6181 89
* 295 1526
s 6183
= 294 6184
imp 6185 89
all 6186
imp 6187 89
* 1 6184
+ 6189 18
= 2508 6190
imp 6191 89
all 6192
imp 6193 89
imp 6194 89
imp 6188 6195
imp 6196 89
imp 6182 6197
imp 6167 6198
imp 3254 6199
all 6200
all 6201
spec 6202 17 1608
spec 6152 5 6203
spec 6099 1 6204
mp 1569 6205 1608
= 780 2073
imp 6207 89
all 6208
imp 6209 89
all 6009
s 3250
= 169 6212
imp 6213 89
all 6214
imp 6215 89
* 168 1526
s 6217
= 7 6218
imp 6219 89
all 6220
imp 6221 89
* 1 6218
+ 6223 5
= 2508 6224
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 6222 6229
imp 6230 89
imp 6231 814
imp 6216 6232
all 6233
all 6234
= 677 2510
imp 6236 89
all 6237
imp 6238 89
* 676 268
s 6240
= 7 6241
imp 6242 89
all 6243
imp 6244 89
* 1 6241
+ 6246 5
= 627 6247
imp 6248 89
all 6249
imp 6250 89
imp 6251 89
imp 6245 6252
imp 6253 89
= 7 6056
imp 6255 89
all 6256
imp 6257 89
+ 6061 5
= 838 6259
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 6258 6264
imp 6265 89
imp 6254 6266
imp 6239 6267
imp 6235 6268
s 3469
= 169 6270
imp 6271 89
all 6272
imp 6273 89
* 168 2508
s 6275
= 7 6276
imp 6277 89
all 6278
imp 6279 89
* 1 6276
+ 6281 5
= 3094 6282
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
imp 6280 6287
imp 6288 89
imp 6289 847
imp 6274 6290
all 6291
all 6292
imp 643 6006
imp 5991 6294
imp 6293 6295
all 6296
* 168 3094
s 6298
= 7 6299
imp 6300 89
all 6301
imp 6302 89
* 1 6299
+ 6304 5
= 3211 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 6303 6310
imp 6311 89
imp 6312 6006
imp 626 6313
all 6314
all 6315
imp 814 6231
imp 855 6317
imp 6316 6318
all 6319
all 6320
* 168 3211
s 6322
= 7 6323
imp 6324 89
all 6325
imp 6326 89
* 1 6323
+ 6328 5
= 3399 6329
imp 6330 89
all 6331
imp 6332 89
imp 6333 89
imp 6327 6334
imp 6335 89
= 2508 636
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
imp 633 6341
imp 6342 89
imp 6336 6343
imp 626 6344
all 6345
all 6346
= 838 758
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 756 6352
imp 6353 89
imp 6354 6289
imp 855 6355
imp 6347 6356
all 6357
all 6358
all 6359
* 168 3399
s 6361
= 7 6362
imp 6363 89
all 6364
imp 6365 89
v n15
* 1 6362
+ 6368 5
= 6367 6369
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 6366 6374
imp 6375 89
imp 6376 643
imp 626 6377
all 6378
all 6379
imp 862 6312
imp 855 6381
imp 6380 6382
all 6383
all 6384
all 6385
all 6386
v n16
= 6388 840
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 837 6393
imp 6394 89
imp 6395 643
imp 626 6396
all 6397
all 6398
= 3399 636
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
imp 633 6404
imp 6405 89
imp 862 6406
imp 855 6407
imp 6399 6408
all 6409
all 6410
all 6411
all 6412
all 6413
spec 871 634 1608
spec 6414 627 6415
spec 6387 127 6416
spec 6360 112 6417
spec 6321 1441 6418
spec 6297 17 6419
spec 6269 5 6420
mp 6211 6421 1608
= 780 256
imp 6423 89
all 6424
imp 6425 89
= 677 882
imp 6427 89
all 6428
imp 6429 89
= 677 5
imp 6431 89
all 6432
imp 6433 89
imp 4227 6434
imp 6430 6435
= 1386 17
imp 6437 89
all 6438
imp 6439 89
imp 108 1747
imp 6440 6441
all 6442
spec 125 168 1608
spec 6443 4241 6444
spec 6436 1441 6445
spec 102 168 1608
mp 6426 6446 6447
mp 2077 6448 1608
mp 6210 6422 6449
mp 277 6450 1608
mp 6050 6206 6451
= 4043 2510
imp 6453 89
all 6454
imp 6455 89
* 882 268
s 6457
= 7 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 5
= 627 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
imp 6471 6084
imp 6456 6472
imp 6235 6473
spec 6297 168 6419
spec 6474 1 6475
mp 6211 6476 1608
mp 2077 6477 1608
mp 292 6478 1608
mp 6035 6452 6479
mp 5945 6020 6480
intro 6481
= 780 1526
imp 6483 89
all 6484
imp 6485 89
= 4043 6
imp 6487 89
all 6488
imp 6489 89
imp 6434 6490
spec 175 168 1608
spec 6491 838 6492
= 113 1526
imp 6494 89
all 6495
imp 6496 89
imp 3609 89
imp 6498 6434
imp 750 6499
spec 210 17 1608
spec 6500 838 6501
= 780 1565
imp 6503 89
all 6504
imp 6505 89
= 677 6
imp 6507 89
all 6508
imp 6509 89
imp 6510 750
spec 439 17 1608
spec 6511 838 6512
imp 6490 6434
spec 439 168 1608
spec 6514 1190 6515
mp 2077 6516 1608
mp 6506 6513 6517
mp 6497 6502 6518
mp 5930 6519 1608
mp 6486 6493 6520
mp 1569 6482 6521
mp 310 1608 6522
intro 6523
s 3307
+ 6525 1
s 2179
* 6527 268
s 6528
= 6526 6529
imp 6530 89
all 6531
imp 6532 89
* 1 6529
+ 6534 3307
= 627 6535
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
imp 6533 6540
imp 6541 89
subst 1905 17 838 1608 2187
+ 5 17
s 6544
+ 6545 1
s 2510
* 6547 268
s 6548
= 6546 6549
imp 6550 89
all 6551
imp 6552 89
* 1 6549
+ 6554 6544
= 627 6555
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
imp 6553 6560
imp 6561 89
* 1565 127
s 6563
= 169 6564
imp 6565 89
all 6566
imp 6567 89
* 1 6564
+ 6569 17
= 268 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6568 6575
imp 6576 89
= 1750 6564
imp 6578 89
all 6579
imp 6580 89
+ 6569 627
= 268 6582
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 6581 6587
imp 6588 89
* 2509 268
s 6590
= 1960 6591
imp 6592 89
all 6593
imp 6594 89
* 1 6591
+ 6596 634
= 627 6597
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
imp 6595 6602
imp 6603 89
= 7 6591
imp 6605 89
all 6606
imp 6607 89
+ 6596 5
= 627 6609
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6608 6614
imp 6615 89
imp 6616 3306
imp 6604 6617
* 3133 627
s 6619
= 169 6620
imp 6621 89
all 6622
imp 6623 89
* 1 6620
+ 6625 17
= 634 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6624 6631
imp 6632 89
= 7 6620
imp 6634 89
all 6635
imp 6636 89
+ 6625 5
= 634 6638
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
imp 6637 6643
imp 6644 89
imp 6645 104
imp 6633 6646
all 6647
= 7 6037
imp 6649 89
all 6650
imp 6651 89
+ 6042 5
= 805 6653
imp 6654 89
all 6655
imp 6656 89
imp 6657 89
imp 6652 6658
imp 6659 89
imp 6660 104
imp 6050 6661
all 6662
all 6663
= 838 270
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 267 6669
imp 6670 89
= 838 732
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
imp 731 6676
imp 6677 89
imp 6678 104
imp 6671 6679
all 6680
all 6681
all 6682
spec 745 127 1608
spec 6683 112 6684
spec 6664 838 6685
spec 6648 268 6686
spec 6618 5 6687
* 1565 634
s 6689
= 1750 6690
imp 6691 89
all 6692
imp 6693 89
* 1 6690
+ 6695 627
= 805 6696
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
imp 6694 6701
imp 6702 89
= 4259 2073
imp 6704 89
all 6705
imp 6706 89
= 4293 2510
imp 6708 89
all 6709
imp 6710 89
* 2509 805
s 6712
= 7 6713
imp 6714 89
all 6715
imp 6716 89
* 1 6713
+ 6718 5
= 838 6719
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
imp 6717 6724
imp 6725 89
imp 6726 6616
imp 6711 6727
spec 6009 838 1608
spec 6728 268 6729
= 4293 2509
imp 6731 89
all 6732
imp 6733 89
imp 4301 4301
imp 6734 6735
+ 3133 1
= 6737 17
imp 6738 89
all 6739
imp 6740 89
= 6737 5
imp 6742 89
all 6743
imp 6744 89
imp 108 6745
imp 6741 6746
all 6747
spec 125 1190 1608
spec 6748 1190 6749
spec 6736 1441 6750
spec 92 1190 1608
mp 4290 6751 6752
spec 102 1190 1608
mp 6707 6753 6754
mp 6707 6730 6755
mp 6703 6756 1608
mp 6589 6688 6757
* 6 268
s 6759
= 780 6760
imp 6761 89
all 6762
imp 6763 89
* 1 6760
+ 6765 112
= 627 6766
imp 6767 89
all 6768
imp 6769 89
imp 6770 89
imp 6764 6771
imp 6772 89
subst 6773 17 838 1608 1608
mp 6577 6758 6774
+ 634 5
s 6776
+ 6777 1
= 6778 6549
imp 6779 89
all 6780
imp 6781 89
+ 6554 6776
= 627 6783
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 6782 6788
imp 6789 89
* 2073 127
s 6791
= 7 6792
imp 6793 89
all 6794
imp 6795 89
* 1 6792
+ 6797 5
= 268 6798
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 6796 6803
imp 6804 89
= 4246 6792
imp 6806 89
all 6807
imp 6808 89
+ 6797 838
= 268 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6809 6815
imp 6816 89
* 2510 268
s 6818
= 4259 6819
imp 6820 89
all 6821
imp 6822 89
* 1 6819
+ 6824 1526
= 627 6825
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
imp 6823 6830
imp 6831 89
= 7 6819
imp 6833 89
all 6834
imp 6835 89
+ 6824 5
= 627 6837
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 6836 6842
imp 6843 89
= 838 1
imp 6844 6845
imp 6832 6846
* 4152 627
s 6848
= 169 6849
imp 6850 89
all 6851
imp 6852 89
* 1 6849
+ 6854 17
= 634 6855
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
imp 6853 6860
imp 6861 89
= 7 6849
imp 6863 89
all 6864
imp 6865 89
+ 6854 5
= 634 6867
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 6866 6872
imp 6873 89
imp 6874 104
imp 6862 6875
all 6876
spec 6664 1190 6685
spec 6877 805 6878
spec 6847 1 6879
* 2073 634
s 6881
= 4246 6882
imp 6883 89
all 6884
imp 6885 89
* 1 6882
+ 6887 838
= 805 6888
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
imp 6886 6893
imp 6894 89
+ 2073 1
= 6896 2073
imp 6897 89
all 6898
imp 6899 89
+ 2510 1
= 6901 2510
imp 6902 89
all 6903
imp 6904 89
* 2510 805
s 6906
= 7 6907
imp 6908 89
all 6909
imp 6910 89
* 1 6907
+ 6912 5
= 838 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 6911 6918
imp 6919 89
imp 6920 6844
imp 6905 6921
spec 6009 1190 1608
spec 6922 805 6923
spec 92 1441 1608
mp 6900 6924 6925
mp 6895 6926 1608
mp 6817 6880 6927
* 2179 268
s 6929
= 169 6930
imp 6931 89
all 6932
imp 6933 89
* 1 6930
+ 6935 17
= 627 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6934 6941
imp 6942 89
subst 6943 17 838 1608 1608
mp 6805 6928 6944
subst 6790 805 1 6945 1608
subst 6562 268 5 6775 6946
subst 6542 838 17 6543 6947
mp 310 1608 6948
intro 6949
mp 5930 6524 6950
intro 6951
dne 6952
intro 6953
intro 6954
intro 6955
gen 6956
gen 6957
gen 6958
mp 2081 1608 6959
mp 5226 6960 1608
intro 6961
mp 5229 5928 6962
intro 6963
mp 5232 5874 6964
intro 6965
mp 5235 5828 6966
intro 6967
mp 5826 5827 6968
intro 6969
intro 6970
mp 5641 1608 1608
intro 6972
intro 6973
mp 5643 1608 6974
intro 6975
dne 6976
mp 5641 6971 6977
intro 6978
mp 5226 1608 1608
intro 6980
intro 6981
mp 5643 1608 6982
intro 6983
dne 6984
mp 5226 6979 6985
intro 6986
mp 5644 6987 1608
mp 5773 1608 6988
intro 6989
gen 6990
mp 5646 1608 6991
intro 6992
dne 6993
mp 5735 1608 6994
intro 6995
gen 6996
mp 5649 5705 6997
intro 6998
dne 6999
mp 5241 5633 7000
intro 7001
mp 5244 5284 7002
intro 7003
mp 5283 1608 7004
intro 7005
gen 7006
mp 3760 3774 7007
intro 7008
dne 7009
intro 7010
mp 897 1608 1608
intro 7012
intro 7013
mp 899 1608 7014
intro 7015
dne 7016
mp 897 7011 7017
intro 7018
mp 881 1608 1608
intro 7020
intro 7021
mp 899 1608 7022
intro 7023
dne 7024
mp 881 7019 7025
intro 7026
mp 900 1608 1608
intro 7028
intro 7029
mp 902 1608 7030
intro 7031
dne 7032
mp 900 7027 7033
intro 7034
mp 902 1608 4693
intro 7036
dne 7037
mp 254 7035 7038
intro 7039
mp 903 1608 1608
intro 7041
intro 7042
mp 905 1608 7043
intro 7044
dne 7045
mp 903 7040 7046
intro 7047
mp 905 1608 4709
intro 7049
dne 7050
mp 237 7048 7051
intro 7052
mp 906 7053 1608
mp 5247 1608 7054
intro 7055
gen 7056
mp 908 1608 7057
intro 7058
dne 7059
mp 5211 1608 7060
intro 7061
gen 7062
mp 911 1608 7063
intro 7064
dne 7065
intro 7066
gen 7067
gen 7068
mp 1004 5178 7069
intro 7070
imp 6660 89
all 7072
imp 847 89
all 7074
imp 7075 89
= 1526 394
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
imp 383 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
all 7086
spec 411 627 1608
spec 7087 268 7088
spec 7076 5 7089
= 7 514
imp 7091 89
all 7092
imp 7093 89
+ 5379 5
= 627 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7094 7100
imp 7101 89
= 169 5440
imp 7103 89
all 7104
imp 7105 89
+ 5445 17
= 634 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7106 7112
imp 7113 89
= 7 5440
imp 7115 89
all 7116
imp 7117 89
+ 5445 5
= 634 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7118 7124
imp 7125 89
imp 7126 104
imp 7114 7127
= 7 5492
imp 7129 89
all 7130
imp 7131 89
+ 5497 5
= 805 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7132 7138
imp 7139 89
imp 7140 104
imp 5505 7141
all 7142
= 7 5541
imp 7144 89
all 7145
imp 7146 89
+ 5546 5
= 838 7148
imp 7149 89
all 7150
imp 7151 89
imp 7152 89
imp 7147 7153
imp 7154 89
imp 7155 104
imp 5554 7156
all 7157
all 7158
= 1526 270
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 267 7164
imp 7165 89
= 1526 732
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 731 7171
imp 7172 89
imp 7173 104
imp 7166 7174
all 7175
all 7176
all 7177
spec 745 268 1608
spec 7178 127 7179
spec 7159 17 7180
spec 7143 1 7181
spec 7128 5 7182
= 780 127
imp 7184 89
all 7185
imp 7186 89
= 677 268
imp 7188 89
all 7189
imp 7190 89
imp 6266 7126
imp 7191 7192
imp 6006 814
imp 798 7194
all 7195
spec 7196 17 1608
spec 7193 1 7197
mp 7187 7198 1608
mp 6660 7199 1608
mp 7102 7183 7200
mp 5387 7201 1608
subst 6266 1 5 7202 1608
mp 6050 1608 7203
intro 7204
gen 7205
mp 7073 7090 7206
intro 7207
dne 7208
intro 7209
intro 7210
intro 7211
gen 7212
gen 7213
gen 7214
gen 7215
gen 7216
gen 7217
gen 7218
mp 872 7071 7219
intro 7220
imp 494 455
imp 220 7222
all 7223
+ 268 17
+ 7225 1
= 7226 5
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7224 7231
imp 7232 89
imp 7233 89
imp 220 7234
imp 7235 89
imp 7236 89
all 7237
+ 2611 1
= 7239 5
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
imp 458 7244
imp 7245 89
imp 7246 89
imp 220 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
spec 468 113 1608
spec 7252 5 7253
= 169 634
imp 7255 89
all 7256
imp 7257 89
imp 7258 5666
all 7259
all 7260
imp 7261 89
imp 1257 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 814 765
imp 798 7271
all 7272
all 7273
imp 7274 89
all 7275
= 8 268
imp 7277 89
all 7278
imp 7279 89
imp 7280 455
imp 220 7281
all 7282
+ 627 1
= 7284 5
imp 7285 89
all 7286
imp 7287 89
imp 847 765
imp 7258 7289
all 7290
all 7291
imp 7292 89
all 7293
imp 7294 89
imp 7288 7295
imp 7283 7296
imp 220 7297
+ 634 1
= 7299 5
imp 7300 89
all 7301
imp 7302 89
imp 6006 765
imp 626 7304
all 7305
all 7306
imp 7307 89
all 7308
imp 7309 89
imp 7303 7310
imp 458 7311
imp 220 7312
all 7313
= 5593 5
imp 7315 89
all 7316
imp 7317 89
imp 6343 765
imp 626 7319
all 7320
all 7321
imp 7322 89
all 7323
imp 7324 89
imp 7318 7325
imp 458 7326
imp 220 7327
all 7328
all 7329
spec 778 127 1608
spec 7330 112 7331
spec 7314 17 7332
spec 7298 1 7333
mp 220 7334 1608
mp 7224 7335 1608
= 1851 7225
imp 7337 89
all 7338
imp 7339 89
= 7284 2611
imp 7341 89
all 7342
imp 7343 89
imp 7243 7288
imp 7344 7345
= 7299 17
imp 7347 89
all 7348
imp 7349 89
imp 108 7303
imp 7350 7351
all 7352
spec 125 127 1608
spec 7353 2381 7354
spec 7346 1 7355
= 2381 2381
spec 7338 5 1608
refl 2381
law 7359
mp 7357 7358 7360
intro 7361
mp 7340 7356 7362
mp 7230 7363 1608
mp 1855 7336 7364
= 169 805
imp 7366 89
all 7367
imp 7368 89
imp 6006 401
imp 7369 7370
all 7371
all 7372
imp 7373 89
imp 1398 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
* 678 112
s 7383
= 677 7384
imp 7385 89
all 7386
imp 7387 89
* 1 7384
+ 7389 127
= 5 7390
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 7388 7395
imp 7396 89
= 7 511
imp 7398 89
all 7399
imp 7400 89
* 1 511
+ 7402 5
= 127 7403
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 7401 7408
imp 7409 89
= 112 7403
imp 7411 89
all 7412
imp 7413 89
imp 7414 89
imp 7401 7415
imp 7416 89
imp 7410 7417
imp 7258 7418
all 7419
all 7420
imp 7421 89
imp 7397 7422
imp 7423 89
imp 7424 89
all 7425
imp 7280 546
imp 220 7427
all 7428
= 8 627
imp 7430 89
all 7431
imp 7432 89
imp 7433 612
imp 220 7434
all 7435
* 1159 127
s 7437
= 169 7438
imp 7439 89
all 7440
imp 7441 89
* 1 7438
+ 7443 17
= 5 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7442 7449
imp 7450 89
= 268 636
imp 7452 89
all 7453
imp 7454 89
imp 7455 89
imp 633 7456
imp 7457 89
imp 7458 650
imp 7369 7459
all 7460
all 7461
imp 7462 89
imp 7451 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 451 7468
imp 7436 7469
imp 608 7470
imp 451 498
imp 220 7472
all 7473
= 5 5380
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 5378 7479
imp 7480 89
= 627 807
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 804 7486
imp 7487 89
= 112 807
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 804 7493
imp 7494 89
imp 7488 7495
imp 626 7496
all 7497
all 7498
imp 7499 89
imp 7481 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
imp 494 7505
imp 7474 7506
imp 490 7507
all 7508
spec 666 1 1608
spec 665 5 7510
spec 7509 112 7511
spec 7471 17 7512
mp 416 7513 1608
mp 7429 7514 1608
= 7239 17
imp 7516 89
all 7517
imp 7518 89
= 113 2611
imp 7520 89
all 7521
imp 7522 89
+ 634 127
= 128 7524
imp 7525 89
all 7526
imp 7527 89
+ 7524 1
= 7529 5
imp 7530 89
all 7531
imp 7532 89
imp 7533 750
imp 7528 7534
= 1851 17
imp 7536 89
all 7537
imp 7538 89
imp 108 1855
imp 7539 7540
all 7541
spec 125 17 1608
spec 7542 7225 7543
spec 7535 5 7544
= 1818 7225
spec 7521 268 1608
spec 1659 268 1660
mp 7546 7547 7548
intro 7549
mp 7523 7545 7550
mp 7519 7551 1608
mp 117 7515 7552
= 169 838
imp 7554 89
all 7555
imp 7556 89
imp 6231 401
imp 7557 7558
all 7559
all 7560
imp 7561 89
imp 2595 7562
imp 7563 89
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
all 7568
imp 7569 89
spec 7568 1 1608
imp 847 7417
imp 7258 7572
all 7573
all 7574
imp 7575 89
imp 7397 7576
imp 7577 89
spec 7377 17 1608
mp 7397 1608 1608
= 780 805
imp 7581 89
all 7582
imp 7583 89
= 268 4499
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 4498 7589
imp 7590 89
= 127 4499
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 4498 7596
imp 7597 89
imp 7591 7598
imp 7584 7599
= 268 807
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 804 7605
imp 7606 89
imp 7488 7607
imp 7557 7608
all 7609
spec 7610 5 1608
spec 7600 1 7611
mp 7258 7612 1608
= 7 4158
imp 7614 89
all 7615
imp 7616 89
+ 4163 5
= 1526 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7617 7623
imp 7624 89
imp 7625 7591
imp 7584 7626
imp 6231 7488
imp 7557 7628
all 7629
spec 7630 5 1608
spec 7627 1 7631
mp 7258 7632 1608
mp 847 7633 1608
mp 7410 7613 7634
intro 7635
intro 7636
gen 7637
gen 7638
mp 7575 7580 7639
intro 7640
mp 7578 7579 7641
intro 7642
mp 7379 7571 7643
intro 7644
intro 7645
mp 7421 1608 1608
intro 7647
intro 7648
mp 7423 1608 7649
intro 7650
dne 7651
mp 7421 7646 7652
intro 7653
intro 7580
intro 7655
mp 7423 1608 7656
intro 7657
dne 7658
mp 7397 7654 7659
intro 7660
mp 7424 7661 1608
mp 7570 1608 7662
intro 7663
gen 7664
mp 7426 7553 7665
intro 7666
dne 7667
mp 7382 1608 7668
intro 7669
gen 7670
mp 7276 7365 7671
intro 7672
dne 7673
intro 7674
mp 7230 1608 1608
intro 7676
intro 7677
mp 7232 1608 7678
intro 7679
dne 7680
mp 7230 7675 7681
intro 7682
mp 7224 1608 1608
intro 7684
intro 7685
mp 7232 1608 7686
intro 7687
dne 7688
mp 7224 7683 7689
intro 7690
mp 7233 1608 1608
intro 7692
intro 7693
mp 7235 1608 7694
intro 7695
dne 7696
mp 7233 7691 7697
intro 7698
mp 220 1608 1608
intro 7700
intro 7701
mp 7235 1608 7702
intro 7703
dne 7704
mp 220 7699 7705
intro 7706
mp 7236 7707 1608
mp 7270 1608 7708
intro 7709
gen 7710
mp 7238 7254 7711
intro 7712
dne 7713
gen 7714
gen 7715
gen 7716
gen 7717
mp 831 7221 7718
intro 7719
= 169 127
imp 7721 89
all 7722
imp 7723 89
imp 814 7417
imp 7724 7725
all 7726
all 7727
imp 7728 89
all 7729
imp 7730 89
imp 451 7731
all 7732
= 25 17
imp 7734 89
all 7735
imp 7736 89
spec 7732 5 1608
spec 92 5 1608
mp 7737 7738 7739
intro 7740
= 169 676
imp 7742 89
all 7743
imp 7744 89
imp 7745 7725
all 7746
all 7747
imp 7748 89
all 7749
imp 7750 89
imp 553 7751
imp 7732 7752
all 7753
= 2 17
imp 7755 89
all 7756
imp 7757 89
= 169 0
imp 7759 89
all 7760
imp 7761 89
imp 7762 766
all 7763
all 7764
imp 7765 89
all 7766
imp 7767 89
imp 7758 7768
ind 7732
= 627 7403
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7401 7775
imp 7776 89
= 0 394
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 383 7782
imp 7783 89
imp 7777 7784
imp 7762 7785
all 7786
all 7787
spec 7766 0 1608
= 169 17
imp 7790 89
all 7791
imp 7792 89
spec 181 5 1608
= 780 0
imp 7795 89
all 7796
imp 7797 89
imp 97 1518
imp 7798 7799
= 677 17
imp 7801 89
all 7802
imp 7803 89
imp 108 6434
imp 7804 7805
all 7806
spec 125 6 1608
spec 7807 0 7808
spec 7800 5 7809
mp 7762 7810 1608
spec 97 5 1608
mp 7758 7811 7812
mp 7793 7794 7813
intro 7814
dne 7815
intro 7816
intro 7817
gen 7818
gen 7819
mp 7788 7789 7820
intro 7821
intro 7822
mp 7769 7770 7823
mp 451 1608 1608
= 169 678
imp 7826 89
all 7827
imp 7828 89
imp 847 650
imp 7829 7830
all 7831
all 7832
imp 7833 89
all 7834
imp 7835 89
imp 4506 89
all 7837
imp 814 89
all 7839
imp 7840 89
= 838 394
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 383 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
all 7851
spec 411 268 1608
spec 7852 127 7853
spec 7841 5 7854
= 169 1159
imp 7856 89
all 7857
imp 7858 89
imp 6006 7495
imp 7859 7860
all 7861
all 7862
imp 7863 89
all 7864
imp 7865 89
= 169 6241
imp 7867 89
all 7868
imp 7869 89
+ 6246 17
= 5 7871
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
imp 7870 7876
imp 7877 89
imp 7607 7495
imp 798 7879
all 7880
all 7881
imp 7882 89
imp 7878 7883
imp 7884 89
imp 7885 89
all 7886
= 216 268
imp 7888 89
all 7889
imp 7890 89
= 59 627
imp 7892 89
all 7893
imp 7894 89
imp 7280 7895
imp 220 7896
all 7897
* 678 627
s 7899
= 169 7900
imp 7901 89
all 7902
imp 7903 89
* 1 7900
+ 7905 17
= 5 7906
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 7904 7911
imp 7912 89
= 627 840
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 837 7918
imp 7919 89
= 112 840
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 837 7925
imp 7926 89
imp 7920 7927
imp 7258 7928
all 7929
all 7930
imp 7931 89
imp 7913 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7280 7937
imp 7898 7938
imp 7891 7939
= 216 627
imp 7941 89
all 7942
imp 7943 89
= 59 634
imp 7945 89
all 7946
imp 7947 89
imp 451 7948
imp 220 7949
all 7950
= 5 6043
imp 7952 89
all 7953
imp 7954 89
imp 7955 89
imp 6041 7956
imp 7957 89
= 634 5999
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
imp 5997 7963
imp 7964 89
= 112 5999
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 5997 7970
imp 7971 89
imp 7965 7972
imp 626 7973
all 7974
all 7975
imp 7976 89
imp 7958 7977
imp 7978 89
imp 7979 89
all 7980
imp 7981 89
imp 7433 7982
imp 7951 7983
imp 7944 7984
all 7985
= 805 636
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
imp 633 7991
imp 7992 89
imp 7993 650
imp 626 7994
all 7995
all 7996
imp 7997 89
imp 622 7998
imp 7999 89
imp 8000 89
all 8001
imp 8002 89
imp 451 8003
imp 615 8004
imp 608 8005
all 8006
all 8007
spec 666 5 1608
spec 8008 112 8009
spec 7986 17 8010
spec 7940 1 8011
mp 490 8012 1608
= 8 634
imp 8014 89
all 8015
imp 8016 89
imp 8017 7895
imp 220 8018
spec 8019 1 1608
mp 220 8020 1608
= 128 627
imp 8022 89
all 8023
imp 8024 89
= 25 268
imp 8026 89
all 8027
imp 8028 89
imp 1855 108
imp 8029 8030
spec 125 1 1608
spec 124 112 8032
spec 8031 268 8033
mp 494 8034 1608
mp 8025 8035 1608
mp 7433 8021 8036
intro 8037
intro 8038
gen 8039
mp 501 8013 8040
= 7299 127
imp 8042 89
all 8043
imp 8044 89
= 25 805
imp 8046 89
all 8047
imp 8048 89
imp 7318 108
imp 8049 8050
spec 124 627 8032
spec 8051 112 8052
= 7 4049
imp 8054 89
all 8055
imp 8056 89
+ 4054 5
= 805 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8057 8063
imp 8064 89
= 8 805
imp 8066 89
all 8067
imp 8068 89
imp 8065 8069
= 8 838
imp 8071 89
all 8072
imp 8073 89
imp 847 8074
all 8075
= 8 1526
imp 8077 89
all 8078
imp 8079 89
imp 7083 8080
all 8081
all 8082
spec 671 627 1608
spec 8083 268 8084
spec 8076 17 8085
spec 8070 1 8086
mp 4506 8087 1608
mp 8017 8053 8088
mp 8045 8089 1608
mp 494 8041 8090
= 169 873
imp 8092 89
all 8093
imp 8094 89
imp 6231 7927
imp 8095 8096
all 8097
all 8098
imp 8099 89
all 8100
imp 8101 89
spec 8100 1 1608
= 5 268
imp 8104 89
= 780 634
imp 8106 89
all 8107
imp 8108 89
= 627 7148
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 7147 8114
imp 8115 89
= 127 7148
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 7147 8121
imp 8122 89
imp 8116 8123
imp 8109 8124
= 268 5999
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 5997 8130
imp 8131 89
imp 7965 8132
imp 7369 8133
all 8134
spec 8135 5 1608
spec 8125 1 8136
mp 798 8137 1608
= 7 6154
imp 8139 89
all 8140
imp 8141 89
+ 6159 5
= 2508 8143
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
imp 8142 8148
imp 8149 89
imp 8150 8116
imp 8109 8151
imp 6289 7965
imp 7369 8153
all 8154
spec 8155 5 1608
spec 8152 1 8156
mp 798 8157 1608
mp 6006 8158 1608
mp 7607 8138 8159
intro 8160
= 25 627
imp 8162 89
all 8163
imp 8164 89
imp 3038 89
imp 8166 1518
imp 121 8167
spec 210 5 1608
spec 8168 268 8169
= 780 6
imp 8171 89
all 8172
imp 8173 89
imp 8174 121
spec 439 5 1608
spec 8175 268 8176
mp 7859 8177 1608
mp 8165 8170 8178
mp 8105 8179 1608
mp 798 8161 8180
mp 7495 1608 8181
intro 8182
* 6 805
s 8184
= 169 8185
imp 8186 89
all 8187
imp 8188 89
* 1 8185
+ 8190 17
= 127 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8189 8196
imp 8197 89
subst 2401 5 268 1608 2433
* 1159 838
s 8200
= 7 8201
imp 8202 89
all 8203
imp 8204 89
* 1 8201
+ 8206 5
= 1526 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 8205 8212
imp 8213 89
* 873 805
s 8215
= 7 8216
imp 8217 89
all 8218
imp 8219 89
* 1 8216
+ 8221 5
= 127 8222
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
imp 8220 8227
imp 8228 89
= 677 8201
imp 8230 89
all 8231
imp 8232 89
+ 8206 127
= 1526 8234
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 8233 8239
imp 8240 89
* 873 1526
s 8242
= 1386 8243
imp 8244 89
all 8245
imp 8246 89
* 1 8243
+ 8248 268
= 2508 8249
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 8247 8254
imp 8255 89
= 7 8243
imp 8257 89
all 8258
imp 8259 89
+ 8248 5
= 2508 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8260 8266
imp 8267 89
imp 8268 3396
imp 8256 8269
* 951 2508
s 8271
= 169 8272
imp 8273 89
all 8274
imp 8275 89
* 1 8272
+ 8277 17
= 3094 8278
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
imp 8276 8283
imp 8284 89
= 7 8272
imp 8286 89
all 8287
imp 8288 89
+ 8277 5
= 3094 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 8289 8295
imp 8296 89
imp 8297 104
imp 8285 8298
all 8299
* 255 3094
s 8301
= 169 8302
imp 8303 89
all 8304
imp 8305 89
* 1 8302
+ 8307 17
= 3211 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8306 8313
imp 8314 89
= 7 8302
imp 8316 89
all 8317
imp 8318 89
+ 8307 5
= 3211 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8319 8325
imp 8326 89
imp 8327 104
imp 8315 8328
all 8329
all 8330
= 3399 270
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 267 8336
imp 8337 89
= 3399 732
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 731 8343
imp 8344 89
imp 8345 104
imp 8338 8346
all 8347
all 8348
all 8349
spec 745 838 1608
spec 8350 805 8351
spec 8331 268 8352
spec 8300 112 8353
spec 8270 1 8354
mp 8241 8355 1608
mp 8214 8356 1608
subst 8229 112 1 8357 1608
intro 8358
* 6 1526
s 8360
= 169 8361
imp 8362 89
all 8363
imp 8364 89
* 1 8361
+ 8366 17
= 2508 8367
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
imp 8365 8372
imp 8373 89
= 1 627
refl 268
law 8376
subst 8375 268 5 8199 8377
subst 8374 5 268 8378 1608
mp 8214 8359 8379
subst 8198 268 5 8199 8380
mp 7495 1608 8381
intro 8382
mp 8105 8183 8383
intro 8384
dne 8385
intro 8386
intro 8387
gen 8388
gen 8389
mp 7863 8103 8390
intro 8391
intro 8392
mp 7882 1608 1608
intro 8394
intro 8395
mp 7884 1608 8396
intro 8397
dne 8398
mp 7882 8393 8399
intro 8400
mp 7878 1608 1608
intro 8402
intro 8403
mp 7884 1608 8404
intro 8405
dne 8406
mp 7878 8401 8407
intro 8408
mp 7885 8409 1608
mp 8102 1608 8410
intro 8411
gen 8412
mp 7887 8091 8413
intro 8414
dne 8415
mp 7866 1608 8416
intro 8417
gen 8418
mp 7838 7855 8419
intro 8420
dne 8421
mp 7836 1608 8422
intro 8423
gen 8424
mp 7730 7825 8425
intro 8426
dne 8427
intro 8428
= 25 168
imp 8430 89
all 8431
imp 8432 89
imp 186 108
imp 8433 8434
spec 124 193 8032
spec 8435 17 8436
spec 102 1 1608
mp 102 8437 8438
mp 553 8439 1608
mp 451 8429 8440
intro 8441
intro 8442
gen 8443
mp 7754 7824 8444
mp 7733 7741 8445
intro 8446
intro 8447
intro 8448
gen 8449
gen 8450
gen 8451
gen 8452
mp 779 7720 8453
intro 8454
+ 585 5
= 8456 268
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 731 8461
imp 8462 89
+ 585 17
= 8464 268
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 267 8469
imp 8470 89
= 780 6241
imp 8472 89
all 8473
imp 8474 89
* 6241 1
+ 8476 112
= 8477 627
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8475 8482
imp 8483 89
+ 8476 5
= 8485 627
imp 8486 89
all 8487
imp 8488 89
imp 8489 89
imp 6245 8490
imp 8491 89
imp 8492 3038
imp 8484 8493
* 7900 1
+ 8495 17
= 8496 634
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 7904 8501
imp 8502 89
= 7 7900
imp 8504 89
all 8505
imp 8506 89
+ 8495 5
= 8508 634
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8507 8513
imp 8514 89
imp 8515 104
imp 8503 8516
all 8517
= 702 805
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 701 8523
imp 8524 89
= 365 805
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
imp 363 8530
imp 8531 89
imp 8532 104
imp 8525 8533
all 8534
all 8535
spec 721 127 1608
spec 8536 378 8537
spec 8518 5 8538
spec 8494 1 8539
imp 6254 8492
* 629 1
+ 8542 5
= 8543 634
imp 8544 89
all 8545
imp 8546 89
imp 8547 89
imp 633 8548
imp 8549 89
imp 643 8550
all 8551
= 805 394
imp 8553 89
all 8554
imp 8555 89
imp 8556 89
imp 383 8557
imp 8558 89
= 385 805
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 383 8564
imp 8565 89
imp 8559 8566
all 8567
all 8568
spec 726 127 1608
spec 8569 112 8570
spec 8552 17 8571
spec 8541 5 8572
mp 277 8573 1608
mp 8471 8540 8574
spec 8541 1 8572
mp 739 8576 1608
mp 8463 8575 8577
intro 8578
intro 8579
gen 8580
gen 8581
gen 8582
gen 8583
gen 8584
mp 746 8455 8585
intro 8586
mp 383 1608 1608
intro 8588
intro 8589
mp 400 1608 8590
intro 8591
dne 8592
mp 383 1608 8593
mp 398 1608 1608
intro 8595
intro 8596
mp 400 1608 8597
intro 8598
dne 8599
spec 8466 1 1608
* 263 5
+ 8602 17
= 8603 1
subst 3309 127 394 1608 3311
= 8603 42
= 585 269
spec 66 379 1608
spec 8607 1 8608
refl 385
law 8610
subst 8606 384 393 8609 8611
subst 8604 394 127 8605 8612
mp 386 8601 8613
intro 8614
mp 8468 1608 8615
intro 8616
gen 8617
mp 397 8600 8618
intro 8619
dne 8620
mp 389 8594 8621
intro 8622
intro 8623
gen 8624
gen 8625
gen 8626
gen 8627
mp 727 8587 8628
intro 8629
imp 688 89
all 8631
+ 683 17
= 684 8633
= 1775 1658
imp 8635 3304
+ 1 268
= 8637 13
= 268 5
imp 8638 8639
all 8640
spec 46 112 1608
spec 8641 17 8642
spec 8636 683 8643
+ 3744 127
= 8645 1
* 678 1
+ 8647 112
+ 3744 112
= 8648 8649
imp 451 3038
imp 121 8651
spec 214 5 1608
spec 8652 1 8653
= 780 678
imp 8655 89
all 8656
imp 8657 89
= 677 1159
imp 8659 89
all 8660
imp 8661 89
+ 921 112
= 8663 627
+ 8647 127
= 8665 627
imp 8666 204
imp 8664 8667
imp 8662 8668
= 1386 873
imp 8670 89
all 8671
imp 8672 89
+ 1160 127
= 8674 634
* 1159 1
+ 8676 268
= 8677 634
imp 8678 204
imp 8675 8679
imp 8673 8680
all 8681
= 1750 951
imp 8683 89
all 8684
imp 8685 89
+ 1535 268
= 8687 805
* 873 1
+ 8689 17
= 8690 805
imp 8691 204
imp 8688 8692
imp 8686 8693
all 8694
all 8695
= 677 1190
imp 8697 89
all 8698
imp 8699 89
+ 2651 112
= 8701 838
* 951 1
+ 8703 17
= 8704 838
imp 8705 204
imp 8702 8706
imp 8700 8707
all 8708
all 8709
all 8710
= 684 1526
= 687 1526
imp 8713 204
imp 8712 8714
imp 682 8715
all 8716
all 8717
all 8718
all 8719
spec 696 268 1608
spec 8720 127 8721
spec 8711 17 8722
spec 8696 112 8723
spec 8682 1 8724
spec 8669 5 8725
mp 8658 8726 1608
mp 688 8727 1608
mp 685 8728 1608
mp 108 8654 8729
= 1386 1159
imp 8731 89
all 8732
imp 8733 89
= 8645 627
= 8648 627
imp 8736 451
imp 8735 8737
imp 8734 8738
= 1750 873
imp 8740 89
all 8741
imp 8742 89
+ 1160 268
= 8744 634
+ 8676 127
= 8746 634
imp 8747 204
imp 8745 8748
imp 8743 8749
all 8750
= 1960 951
imp 8752 89
all 8753
imp 8754 89
+ 1535 627
= 8756 805
imp 8757 8692
imp 8755 8758
all 8759
all 8760
spec 8711 112 8722
spec 8761 17 8762
spec 8751 5 8763
spec 8739 1 8764
mp 682 8765 1608
mp 685 8766 1608
mp 688 8767 1608
mp 204 8730 8768
subst 2401 5 1 8769 2433
subst 2305 1 5 8770 2309
refl 8633
law 8772
subst 8650 5 1 8771 8773
= 1 8663
refl 687
law 8776
subst 8775 687 268 1608 8777
subst 3306 687 8633 8774 8778
subst 8646 268 8633 8779 1608
mp 8634 8644 8780
mp 3093 1608 8781
intro 8782
gen 8783
mp 8632 1608 8784
intro 8785
dne 8786
mp 37 1608 8787
intro 8788
gen 8789
mp 705 1608 8790
intro 8791
dne 8792
intro 8793
mp 713 1608 1608
intro 8795
intro 8796
mp 715 1608 8797
intro 8798
dne 8799
mp 713 8794 8800
intro 8801
mp 363 1608 1608
intro 8803
intro 8804
mp 715 1608 8805
intro 8806
dne 8807
mp 363 8802 8808
intro 8809
mp 716 8810 1608
intro 8811
mp 706 1608 1608
intro 8813
intro 8814
mp 708 1608 8815
intro 8816
dne 8817
mp 706 8812 8818
intro 8819
mp 701 1608 1608
intro 8821
intro 8822
mp 708 1608 8823
intro 8824
dne 8825
mp 701 8820 8826
intro 8827
mp 709 8828 1608
intro 8829
intro 8830
gen 8831
gen 8832
gen 8833
gen 8834
mp 722 8630 8835
intro 8836
s 8645
+ 8838 1
= 8839 8645
imp 8840 89
all 8841
imp 8842 89
spec 181 684 1608
+ 8663 1
= 8845 8645
imp 8846 89
all 8847
imp 8848 89
= 8839 8663
imp 8850 89
all 8851
imp 8852 89
+ 4016 268
s 8854
+ 8855 1
* 1159 17
+ 8857 127
= 8856 8858
imp 8859 89
all 8860
imp 8861 89
+ 8858 1
= 8863 5
imp 8864 89
all 8865
imp 8866 89
= 8856 5
imp 8868 89
all 8869
imp 8870 89
imp 8867 8871
imp 8862 8872
+ 4539 627
s 8874
+ 8875 1
= 8876 17
imp 8877 89
all 8878
imp 8879 89
= 8876 5
imp 8881 89
all 8882
imp 8883 89
imp 108 8884
imp 8880 8885
all 8886
s 684
spec 125 8888 1608
spec 8887 687 8889
spec 8873 684 8890
+ 3744 678
+ 8892 1
= 8893 8663
imp 8894 89
all 8895
imp 8896 89
= 8839 8892
imp 8898 89
all 8899
imp 8900 89
+ 4016 1159
= 8856 8902
imp 8903 89
all 8904
imp 8905 89
+ 8902 1
= 8907 5
imp 8908 89
all 8909
imp 8910 89
imp 8911 8871
imp 8906 8912
+ 683 676
spec 8887 8914 8889
spec 8913 687 8915
+ 3744 676
+ 8917 1
= 8918 8892
imp 8919 89
all 8920
imp 8921 89
= 8839 8917
imp 8923 89
all 8924
imp 8925 89
+ 4016 678
= 8856 8927
imp 8928 89
all 8929
imp 8930 89
+ 8927 1
= 8932 5
imp 8933 89
all 8934
imp 8935 89
imp 8936 8871
imp 8931 8937
+ 683 255
spec 8887 8939 8889
spec 8938 8914 8940
= 8888 8939
= 8838 1
imp 8943 8871
spec 110 8888 1608
spec 8944 8939 8945
= 1 8917
addS 683 112
law 8948
refl 8939
law 8950
subst 8947 8939 8888 8949 8951
mp 8942 8946 8952
mp 8926 8941 8953
+ 3744 1
= 8955 3744
imp 8956 89
all 8957
imp 8958 89
+ 4016 1
= 8960 4016
imp 8961 89
all 8962
imp 8963 89
+ 4016 5
= 8932 8965
imp 8966 89
all 8967
imp 8968 89
imp 1747 8969
imp 8964 8970
+ 4539 1
= 8972 4539
imp 8973 89
all 8974
imp 8975 89
+ 4539 17
+ 8977 1
+ 4539 5
= 8978 8979
imp 8980 89
all 8981
imp 8982 89
imp 108 8983
imp 8976 8984
all 8985
+ 4589 1
= 8987 112
imp 8988 89
all 8989
imp 8990 89
+ 4589 17
+ 8992 1
= 8993 135
imp 8994 89
all 8995
imp 8996 89
imp 108 8997
imp 8991 8998
all 8999
all 9000
spec 144 683 1608
spec 9001 683 9002
spec 8986 255 9003
spec 8971 676 9004
spec 92 683 1608
mp 8959 9005 9006
mp 682 9007 1608
mp 8922 8954 9008
mp 8901 8916 9009
+ 921 1
= 9011 8663
imp 9012 89
all 9013
imp 9014 89
= 8893 921
imp 9016 89
all 9017
imp 9018 89
= 8907 8857
imp 9020 89
all 9021
imp 9022 89
+ 8857 1
= 9024 5
imp 9025 89
all 9026
imp 9027 89
imp 9028 8911
imp 9023 9029
+ 4539 873
+ 9031 1
= 9032 17
imp 9033 89
all 9034
imp 9035 89
= 9032 5
imp 9037 89
all 9038
imp 9039 89
imp 108 9040
imp 9036 9041
all 9042
spec 125 8914 1608
spec 9043 686 9044
spec 9030 687 9045
* 678 168
+ 9047 1
= 9048 921
imp 9049 89
all 9050
imp 9051 89
= 8893 9047
imp 9053 89
all 9054
imp 9055 89
* 1159 255
= 8907 9057
imp 9058 89
all 9059
imp 9060 89
+ 9057 1
= 9062 5
imp 9063 89
all 9064
imp 9065 89
imp 9066 8911
imp 9061 9067
* 676 6
spec 9043 9069 9044
spec 9068 686 9070
= 8914 9069
= 8892 1
imp 9073 8911
spec 110 8914 1608
spec 9074 9069 9075
= 1 9047
mulS 676 5
law 9078
refl 9069
law 9080
subst 9077 9069 8914 9079 9081
mp 9072 9076 9082
mp 9056 9071 9083
= 1386 678
imp 9085 89
all 9086
imp 9087 89
= 1750 1159
imp 9089 89
all 9090
imp 9091 89
= 9062 1160
imp 9093 89
all 9094
imp 9095 89
imp 1518 9096
imp 9092 9097
= 1960 873
imp 9099 89
all 9100
imp 9101 89
* 873 17
+ 9103 1
= 9104 1535
imp 9105 89
all 9106
imp 9107 89
imp 108 9108
imp 9102 9109
all 9110
+ 951 1
= 9112 112
imp 9113 89
all 9114
imp 9115 89
* 951 17
+ 9117 1
= 9118 148
imp 9119 89
all 9120
imp 9121 89
imp 108 9122
imp 9116 9123
all 9124
all 9125
spec 157 676 1608
spec 9126 676 9127
spec 9111 6 9128
spec 9098 1 9129
spec 92 676 1608
mp 9088 9130 9131
mp 186 9132 1608
mp 9052 9084 9133
mp 9019 9046 9134
= 687 687
spec 9013 17 1608
mp 9136 9137 8777
intro 9138
mp 9015 9135 9139
mp 8897 9010 9140
mp 8853 8891 9141
= 687 684
= 8663 1
imp 9144 8867
spec 110 687 1608
spec 9145 684 9146
= 1 8645
refl 684
law 9149
subst 9148 684 268 1608 9150
subst 9144 268 684 9151 1608
mp 9143 9147 9152
mp 8849 9142 9153
mp 8843 8844 9154
intro 9155
imp 204 89
spec 674 1 1608
spec 673 5 9158
mp 9157 9159 1608
mp 186 9156 9160
intro 9161
dne 9162
intro 9163
intro 9164
intro 9165
gen 9166
gen 9167
gen 9168
gen 9169
gen 9170
gen 9171
mp 697 8837 9172
intro 9173
imp 2305 89
spec 210 1 1608
spec 209 5 9176
imp 459 451
spec 206 5 1608
spec 9178 1 9179
mp 200 9180 1608
mp 204 9177 9181
imp 3038 121
spec 110 5 1608
spec 9183 1 9184
subst 2305 1 5 1608 2309
mp 104 9185 9186
mp 108 1608 9187
intro 9188
mp 9175 9182 9189
intro 9190
gen 9191
gen 9192
mp 675 9174 9193
intro 9194
+ 5 393
= 9196 127
spec 8027 393 1608
* 5 263
+ 17 9199
= 9200 1
= 25 42
spec 15 5 1608
spec 9202 393 9203
subst 9201 394 127 8605 9204
mp 9197 9198 9205
intro 9206
mp 8029 1608 9207
intro 9208
gen 9209
mp 397 8600 9210
intro 9211
dne 9212
intro 9213
gen 9214
gen 9215
gen 9216
gen 9217
mp 672 9195 9218
intro 9219
= 7 127
imp 9221 89
all 9222
imp 9223 89
* 6760 1
* 6241 17
s 9226
= 9225 9227
imp 9228 89
all 9229
imp 9230 89
imp 9224 9231
all 9232
imp 9233 89
all 9234
imp 204 498
imp 220 9236
all 9237
* 6 627
s 9239
* 9240 1
* 3966 17
s 9242
= 9241 9243
imp 9244 89
all 9245
imp 9246 89
imp 553 9247
all 9248
imp 9249 89
all 9250
imp 9251 89
imp 9238 9252
imp 490 9253
spec 570 17 1608
spec 9254 5 9255
mp 608 9256 1608
mp 615 9257 1608
+ 6246 112
= 5 9259
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 8475 9264
imp 9265 89
imp 814 7495
imp 798 9267
all 9268
all 9269
imp 9270 89
imp 9266 9271
imp 9272 89
imp 9273 89
all 9274
imp 9275 89
s 8602
* 262 268
+ 9278 17
* 9277 9279
+ 268 9280
= 9281 270
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
imp 267 9286
imp 9287 89
* 7900 112
s 9289
* 7899 634
+ 9291 127
* 9290 9292
+ 634 9293
= 9294 636
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
imp 633 9299
imp 9300 89
imp 643 9301
imp 626 9302
all 9303
all 9304
imp 9305 89
imp 9288 9306
imp 9307 89
s 384
* 378 127
+ 9310 5
* 9309 9311
+ 127 9312
spec 9274 9313 1608
= 25 262
imp 9315 89
all 9316
imp 9317 89
imp 121 8174
spec 175 5 1608
spec 9319 378 9320
= 128 262
imp 9322 89
all 9323
imp 9324 89
= 25 127
imp 9326 89
all 9327
imp 9328 89
= 113 268
imp 9330 89
all 9331
imp 9332 89
imp 1855 121
imp 9333 9334
= 128 17
imp 9336 89
all 9337
imp 9338 89
imp 108 750
imp 9339 9340
all 9341
spec 125 5 1608
spec 9342 112 9343
spec 9335 378 9344
mp 9329 9345 1608
+ 5829 1
= 9347 262
imp 9348 89
all 9349
imp 9350 89
= 128 5829
imp 9352 89
all 9353
imp 9354 89
= 1851 5852
imp 9356 89
all 9357
imp 9358 89
+ 5852 1
= 9360 5
imp 9361 89
all 9362
imp 9363 89
imp 9364 1855
imp 9359 9365
= 7284 17
imp 9367 89
all 9368
imp 9369 89
imp 108 7288
imp 9370 9371
all 9372
spec 125 112 1608
spec 9373 3935 9374
spec 9366 378 9375
= 112 3935
imp 3396 1855
spec 110 112 1608
spec 9378 3935 9379
= 1 5829
spec 56 112 1608
refl 3935
law 9383
subst 9381 3935 112 9382 9384
mp 9377 9380 9385
mp 9355 9376 9386
= 216 255
imp 9388 89
all 9389
imp 9390 89
= 216 676
imp 9392 89
all 9393
imp 9394 89
= 9360 683
imp 9396 89
all 9397
imp 9398 89
imp 1855 9399
imp 9395 9400
= 216 678
imp 9402 89
all 9403
imp 9404 89
+ 4734 1
= 9406 921
imp 9407 89
all 9408
imp 9409 89
imp 108 9410
imp 9405 9411
all 9412
= 9406 148
imp 9414 89
all 9415
imp 9416 89
imp 108 9417
imp 608 9418
all 9419
all 9420
spec 157 51 1608
spec 9421 168 9422
spec 9413 112 9423
spec 9401 112 9424
spec 335 17 1608
mp 9391 9425 9426
mp 1850 9427 1897
mp 9351 9387 9428
mp 9325 9346 9429
mp 9318 9321 9430
mp 267 1608 9431
* 1 9311
+ 9433 127
* 9434 379
+ 9435 5
= 9313 9436
spec 9283 9434 1608
s 585
* 9439 9279
+ 268 9440
* 1 9279
+ 9442 268
* 9443 263
+ 9444 17
= 9441 9445
s 8476
* 6240 627
+ 9448 5
* 9447 9449
+ 627 9450
* 1 9449
+ 9452 627
* 9453 6241
+ 9454 5
= 9451 9455
all 9456
s 8495
* 7899 17
+ 9459 5
* 9458 9460
+ 17 9461
* 1 9460
+ 9463 17
* 9464 7900
+ 9465 5
= 9462 9466
all 9467
all 9468
spec 583 378 1608
spec 9469 127 9470
spec 9457 5 9471
spec 9446 1 9472
mp 9437 9438 9473
intro 9474
mp 9285 9432 9475
intro 9476
mp 9288 1608 9477
= 8542 9293
imp 9479 89
all 9480
imp 9481 89
* 6037 1
= 9483 5
imp 9484 89
all 9485
imp 9486 89
+ 805 5
= 9488 6043
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
imp 6041 9493
imp 9494 89
imp 9487 9495
imp 6050 9496
+ 9448 112
* 9227 9498
= 169 6056
imp 9500 89
all 9501
imp 9502 89
+ 6061 17
= 838 9504
imp 9505 89
all 9506
imp 9507 89
imp 9508 89
imp 9503 9509
imp 9510 89
* 6056 1
= 9512 5
imp 9513 89
all 9514
imp 9515 89
+ 838 5
= 9517 9504
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 9503 9522
imp 9523 89
imp 9516 9524
imp 9511 9525
all 9526
* 4158 1
= 9528 5
imp 9529 89
all 9530
imp 9531 89
+ 1526 5
= 9533 4164
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 4162 9538
imp 9539 89
imp 9532 9540
imp 4171 9541
all 9542
all 9543
= 2508 270
imp 9545 89
all 9546
imp 9547 89
imp 9548 89
imp 267 9549
imp 9550 89
+ 2508 5
= 9552 270
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 267 9557
imp 9558 89
imp 589 9559
imp 9551 9560
all 9561
all 9562
all 9563
spec 603 627 1608
spec 9564 268 9565
spec 9544 5 9566
spec 9527 1 9567
spec 9497 9499 9568
mp 643 9569 1608
= 8542 9290
imp 9571 89
all 9572
imp 9573 89
* 1159 634
s 9575
* 9576 127
s 9577
= 9483 9578
imp 9579 89
all 9580
imp 9581 89
* 9578 5
= 9483 9583
imp 9584 89
all 9585
imp 9586 89
imp 9582 9587
= 9512 17
imp 9589 89
all 9590
imp 9591 89
= 9512 69
imp 9593 89
all 9594
imp 9595 89
imp 9592 9596
all 9597
spec 436 6760 1608
spec 9598 9227 9599
spec 9588 9498 9600
= 7 627
imp 9602 89
all 9603
imp 9604 89
* 6 634
s 9606
* 9607 1
= 9608 9578
imp 9609 89
all 9610
imp 9611 89
imp 9605 9612
spec 9613 5 1608
mp 626 9614 1608
mp 9574 9601 9615
mp 9482 9570 9616
intro 9617
intro 9618
gen 9619
gen 9620
mp 9305 9478 9621
intro 9622
mp 9308 9314 9623
intro 9624
mp 9276 1608 9625
intro 9626
gen 9627
mp 9235 9258 9628
intro 9629
dne 9630
intro 9631
intro 9632
intro 9633
gen 9634
gen 9635
gen 9636
gen 9637
mp 667 9220 9638
intro 9639
mp 267 1608 1608
intro 9641
intro 9642
mp 276 1608 9643
intro 9644
dne 9645
mp 267 1608 9646
mp 274 1608 1608
intro 9648
intro 9649
mp 276 1608 9650
intro 9651
dne 9652
+ 627 17
= 9654 9259
imp 9655 89
all 9656
imp 9657 89
= 8476 17
imp 9659 89
all 9660
+ 634 112
+ 7905 127
= 9662 9663
imp 9664 89
all 9665
imp 9666 89
* 8 6241
+ 9668 112
= 9654 9669
spec 9665 8 1608
* 18 7900
+ 9672 127
= 1658 9673
* 5 6241
+ 9675 112
= 1 634
refl 627
law 9678
subst 9677 627 9676 1608 9679
* 17 7900
+ 9681 127
+ 9682 1
= 9683 9673
* 7900 5
= 1 9685
refl 8476
law 9687
subst 9686 8476 17 1608 9688
subst 1905 17 8476 9689 2187
+ 9682 9685
= 9691 1
* 127 268
* 1 9693
* 1 268
* 5 9693
* 5 268
+ 9697 112
+ 9696 9698
+ 5 9699
+ 9695 9700
+ 9694 9701
+ 1 9702
= 1 9673
= 9673 1
+ 9696 9697
+ 5 9706
+ 9695 9707
+ 9694 9708
+ 1 9709
+ 9710 112
* 268 627
* 5 9712
* 5 627
* 17 9712
* 17 627
+ 9715 9716
+ 17 9717
+ 9714 9718
+ 9713 9719
+ 5 9720
+ 9721 127
= 9722 1
+ 9709 112
+ 1 9724
+ 9720 127
+ 5 9726
= 9727 8
= 9726 1
+ 9708 112
+ 9694 9730
+ 9719 127
+ 9713 9732
+ 9713 1
= 9733 9734
= 9732 1
+ 9707 112
+ 9695 9737
+ 9718 127
+ 9714 9739
+ 9714 1
= 9740 9741
= 9739 1
+ 9706 112
+ 5 9744
+ 9717 127
+ 17 9746
= 9747 25
+ 9717 1
+ 9716 1
+ 9715 9750
= 9749 9751
* 627 634
* 112 9753
+ 9754 5
+ 9755 1
+ 9754 8
= 9756 9757
all 9758
spec 23 9696 1608
spec 9759 9697 9760
spec 9752 112 9761
refl 9745
law 9763
subst 9748 9744 9699 9762 9764
+ 9718 1
+ 17 9749
= 9766 9767
+ 112 8
= 159 9769
all 9770
spec 23 5 1608
spec 9771 9706 9772
spec 9768 112 9773
subst 9743 9745 9700 9765 9774
refl 9738
law 9776
subst 9742 9737 9700 9775 9777
+ 9719 1
+ 9714 9766
= 9779 9780
* 17 634
+ 9782 5
+ 9783 1
+ 9782 8
= 9784 9785
all 9786
spec 23 9695 1608
spec 9787 9707 9788
spec 9781 112 9789
subst 9736 9738 9701 9778 9790
refl 9731
law 9792
subst 9735 9730 9701 9791 9793
+ 9720 1
+ 9713 9779
= 9795 9796
* 17 9753
+ 9798 5
+ 9799 1
+ 9798 8
= 9800 9801
all 9802
spec 23 9694 1608
spec 9803 9708 9804
spec 9797 112 9805
subst 9729 9731 9702 9794 9806
refl 9725
law 9808
subst 9728 9724 9702 9807 9809
+ 9721 1
+ 5 9795
= 9811 9812
spec 23 1 1608
spec 22 9709 9814
spec 9813 112 9815
subst 9723 9725 9703 9810 9816
= 9673 1775
= 9672 1
+ 9693 268
+ 51 9820
* 13 9821
+ 9712 627
+ 51 9823
* 6544 9824
= 9825 1
+ 9694 9695
+ 1 9827
+ 9828 9707
+ 9713 9714
+ 5 9830
+ 9831 9718
= 9832 1
+ 9827 9707
+ 1 9834
+ 9830 9718
+ 5 9836
= 9837 8
+ 9830 1
+ 9713 9741
= 9839 9840
spec 9803 9695 9804
spec 9841 9707 9842
refl 9835
law 9844
subst 9838 9834 9709 9843 9845
+ 9831 1
+ 5 9839
= 9847 9848
spec 22 9827 9814
spec 9849 9707 9850
subst 9833 9835 9710 9846 9851
* 1 9821
* 5 9821
+ 9853 9854
* 5 9824
* 17 9824
+ 9856 9857
= 9858 1
+ 9828 9854
+ 9831 9857
= 9861 9847
= 9857 1
* 5 51
* 5 9820
+ 9864 9865
* 17 51
* 17 9823
+ 9867 9868
= 9869 1
+ 5 9865
+ 17 9868
= 9872 25
+ 9712 1
* 17 9874
+ 9715 70
= 9875 9876
* 112 8
+ 148 425
= 9878 9879
all 9880
spec 74 5 1608
spec 9881 9693 9882
spec 9877 268 9883
refl 9871
law 9885
subst 9873 9865 9706 9884 9886
+ 1 9868
= 9869 9888
spec 53 5 1608
refl 9866
law 9891
subst 9889 9864 5 9890 9892
subst 9870 9871 9707 9887 9893
* 17 216
+ 9867 70
= 9895 9896
spec 9881 51 9882
spec 9897 9820 9898
subst 9863 9866 9707 9894 9899
refl 9860
law 9901
subst 9862 9854 9707 9900 9902
+ 1 9857
= 9858 9904
= 9856 1
* 1 9820
+ 52 9907
* 5 9823
+ 9864 9909
= 9910 1
+ 1 9907
+ 5 9909
= 9913 8
* 5 9874
+ 9713 59
= 9915 9916
spec 74 1 1608
spec 73 9693 9918
spec 9917 268 9919
refl 9912
law 9921
subst 9914 9907 9827 9920 9922
+ 1 9909
= 9910 9924
spec 53 1 1608
refl 9908
law 9927
subst 9925 52 1 9926 9928
subst 9911 9912 9828 9923 9929
* 5 216
+ 9864 59
= 9931 9932
spec 73 51 9918
spec 9933 9820 9934
subst 9906 9908 9828 9930 9935
refl 9855
law 9937
subst 9905 9853 9828 9936 9938
subst 9859 9860 9829 9903 9939
* 6544 1
+ 59 70
= 9941 9942
spec 80 1 1608
spec 79 5 9944
spec 9943 9821 9945
subst 9826 9855 9829 9940 9946
subst 9826 9829 9710 9852 9947
* 13 6241
* 6544 7900
= 9950 9941
= 7900 1
+ 9820 51
+ 9823 51
= 9954 1
+ 51 268
+ 9693 9956
+ 9712 216
+ 51 9874
= 9958 9959
+ 9753 8
+ 9753 1
+ 5 9962
= 9961 9963
all 9964
spec 34 9693 1608
spec 9965 51 9966
spec 9960 268 9967
+ 268 51
+ 9693 9969
+ 627 51
+ 9712 9971
= 9972 9874
+ 1 627
= 7284 9974
spec 15 268 1608
spec 9975 51 9976
refl 9970
law 9978
subst 9973 9969 9956 9977 9979
+ 9823 1
+ 9712 7284
= 9981 9982
+ 9753 5
+ 9984 1
= 9985 9961
all 9986
spec 23 9693 1608
spec 9987 268 9988
spec 9983 51 9989
subst 9955 9970 9957 9980 9990
subst 9955 9957 9821 9968 9991
s 9820
= 1 9954
+ 9820 0
s 9995
+ 9823 0
s 9997
= 9998 193
add0 9820
law 10000
refl 9996
law 10002
subst 9999 9995 9820 10001 10003
addS 9820 0
law 10005
subst 9955 9996 9993 10004 10006
refl 9953
law 10008
subst 9994 9953 9993 10007 10009
= 7900 193
= 7899 1
+ 51 127
* 10013 268
* 9956 627
= 10015 1
+ 268 9693
spec 9975 9693 9976
+ 5852 9693
* 51 627
+ 10020 9712
+ 1 9712
= 10021 10022
spec 56 268 1608
refl 10019
law 10025
subst 10023 5852 268 10024 10026
* 9956 1
* 268 1
+ 55 10029
= 10028 10030
+ 51 5
* 10032 1
+ 55 59
= 10033 10034
all 10035
spec 80 51 1608
spec 10036 127 10037
spec 10031 268 10038
subst 10016 10019 10017 10027 10039
subst 10016 10017 9820 10018 10040
* 1 627
= 7899 10042
= 678 1
= 1851 8637
spec 15 127 1608
spec 10045 51 10046
= 1 9969
= 9969 1
+ 268 0
s 10050
= 10051 193
add0 127
law 10053
refl 1783
law 10055
subst 10052 1782 127 10054 10056
addS 127 0
law 10058
subst 10049 1783 676 10057 10059
refl 1779
law 10061
subst 10048 1779 676 10060 10062
subst 10044 1779 10013 10047 10063
refl 6240
law 10065
subst 10043 676 10013 10064 10066
subst 10012 10014 9820 10041 10067
refl 6241
law 10069
subst 10011 6240 9820 10068 10070
subst 9952 9993 9953 10010 10071
subst 9952 9953 9821 9992 10072
refl 9949
law 10074
subst 9951 6241 9821 10073 10075
= 9672 7905
spec 9202 1 9203
refl 9668
law 10079
subst 10077 8 13 10078 10080
subst 9819 9949 9822 10076 10081
subst 9819 9822 9710 9948 10082
refl 9669
law 10084
subst 9818 9668 9710 10083 10085
subst 9705 9711 9703 9817 10086
subst 9704 9669 9703 10087 10085
+ 9700 9828
+ 9716 127
+ 9715 10090
+ 17 10091
+ 10092 9831
= 10093 1
+ 9695 9699
+ 9694 10095
+ 1 10096
+ 5 10097
+ 9714 10091
+ 9713 10099
+ 5 10100
+ 17 10101
= 10102 1
+ 5 10096
+ 1 10104
+ 17 10100
+ 5 10106
= 10107 8
= 10106 1
+ 5 10095
+ 9694 10110
+ 17 10099
+ 9713 10112
= 10113 9734
+ 17 9741
+ 9714 25
= 10115 10116
+ 5 113
= 9769 10118
all 10119
spec 34 5 1608
spec 10120 9695 10121
spec 10117 9699 10122
refl 10111
law 10124
subst 10114 10110 9701 10123 10125
+ 17 9734
+ 9713 25
= 10127 10128
spec 10120 9694 10121
spec 10129 10095 10130
subst 10109 10111 9702 10126 10131
refl 10105
law 10133
subst 10108 10104 9702 10132 10134
spec 10120 1 10121
spec 32 10096 10136
subst 10103 10105 9703 10135 10137
+ 9699 9828
+ 5 10139
+ 10091 9831
+ 17 10141
= 10142 25
= 10141 1
+ 9695 9698
+ 9694 10145
+ 1 10146
+ 9696 10147
+ 9714 10090
+ 9713 10149
+ 5 10150
+ 9715 10151
= 10152 1
+ 9696 10146
+ 1 10154
+ 9715 10150
+ 5 10156
= 10157 8
= 10156 1
+ 9696 10145
+ 9694 10160
+ 9715 10149
+ 9713 10162
= 10163 9734
+ 9715 9741
+ 9715 1
+ 9714 10166
= 10165 10167
+ 9754 1
+ 5 10169
= 9757 10170
all 10171
spec 34 9696 1608
spec 10172 9695 10173
spec 10168 9698 10174
refl 10161
law 10176
subst 10164 10160 10095 10175 10177
+ 9715 9734
+ 9713 10166
= 10179 10180
spec 10172 9694 10173
spec 10181 10145 10182
subst 10159 10161 10096 10178 10183
refl 10155
law 10185
subst 10158 10154 10096 10184 10186
+ 9715 8
+ 5 10166
= 10188 10189
spec 10172 1 10173
spec 10190 10146 10191
subst 10153 10155 10097 10187 10192
+ 9698 9828
+ 9696 10194
+ 10090 9831
+ 9715 10196
= 10197 10166
= 10196 1
+ 9695 112
+ 9694 10200
+ 1 10201
+ 9697 10202
+ 9714 127
+ 9713 10204
+ 5 10205
+ 9716 10206
= 10207 1
+ 9697 10201
+ 1 10209
+ 9716 10205
+ 5 10211
= 10212 8
= 10211 1
+ 9697 10200
+ 9694 10215
+ 9716 10204
+ 9713 10217
= 10218 9734
+ 9716 9741
+ 9714 9750
= 10220 10221
* 112 634
+ 10223 8
+ 10223 1
+ 5 10225
= 10224 10226
all 10227
spec 34 9697 1608
spec 10228 9695 10229
spec 10222 112 10230
refl 10216
law 10232
subst 10219 10215 10145 10231 10233
+ 9716 9734
+ 9713 9750
= 10235 10236
spec 10228 9694 10229
spec 10237 10200 10238
subst 10214 10216 10146 10234 10239
refl 10210
law 10241
subst 10213 10209 10146 10240 10242
+ 9716 8
+ 5 9750
= 10244 10245
spec 10228 1 10229
spec 10246 10201 10247
subst 10208 10210 10147 10243 10248
+ 112 9828
+ 9697 10250
+ 127 9831
+ 9716 10252
= 10253 9750
= 10252 1
+ 112 9827
+ 1 10256
+ 127 9830
+ 5 10258
= 10259 8
= 10258 1
+ 112 9695
+ 9694 10262
+ 127 9714
+ 9713 10264
= 10265 9734
spec 1776 9695 1777
refl 10263
law 10268
subst 10266 10262 10200 10267 10269
+ 127 9734
+ 9713 128
= 10271 10272
+ 268 8
+ 5 1851
= 10274 10275
all 10276
spec 34 112 1608
spec 10277 9694 10278
spec 10273 9695 10279
subst 10261 10263 10201 10270 10280
refl 10257
law 10282
subst 10260 10256 10201 10281 10283
+ 127 8
+ 5 128
= 10285 10286
spec 10277 1 10278
spec 10287 9827 10288
subst 10255 10257 10202 10284 10289
refl 10251
law 10291
subst 10254 10250 10202 10290 10292
+ 10090 1
+ 9716 128
= 10294 10295
+ 10223 5
+ 10297 1
= 10298 10224
all 10299
spec 23 9697 1608
spec 10300 112 10301
spec 10296 9828 10302
subst 10199 10251 10203 10293 10303
subst 10199 10203 10147 10249 10304
refl 10195
law 10306
subst 10198 10194 10147 10305 10307
+ 10091 1
+ 9715 10294
= 10309 10310
spec 9759 9698 9760
spec 10311 9828 10312
subst 10144 10195 10148 10308 10313
subst 10144 10148 10097 10193 10314
refl 10140
law 10316
subst 10143 10139 10097 10315 10317
+ 10092 1
+ 17 10309
= 10319 10320
spec 9771 9699 9772
spec 10321 9828 10322
subst 10094 10140 10098 10318 10323
subst 10094 10098 9703 10138 10324
+ 9700 8476
+ 10092 9685
= 10327 10319
= 9685 1
* 9821 1
* 9824 5
= 10331 1
* 9820 1
+ 55 10333
* 9823 5
+ 223 10335
= 10336 1
+ 1 10333
+ 5 10335
= 10339 8
= 10335 1
* 9693 1
+ 10342 10029
* 9712 5
* 627 5
+ 10344 10345
= 10346 1
+ 9694 10029
+ 9713 10345
= 10349 9734
* 627 1
= 10351 10042
spec 66 268 1608
spec 10352 1 10353
refl 10348
law 10355
subst 10350 10029 9695 10354 10356
+ 1 10345
= 10346 10358
= 10344 1
* 127 9695
* 268 9714
= 10362 1
* 1 127
* 10364 268
* 9697 1
* 5 10029
= 10366 10367
spec 86 1 1608
spec 85 127 10369
spec 10368 268 10370
* 127 1
* 10372 268
* 268 5
* 10374 627
= 10375 10042
= 10029 9695
spec 66 127 1608
spec 10377 1 10378
refl 10373
law 10380
subst 10376 10372 10364 10379 10381
= 1 10375
* 10374 1
* 268 59
= 10384 10385
* 10345 1
* 627 59
= 10387 10388
all 10389
spec 86 127 1608
spec 10390 1 10391
spec 10386 268 10392
subst 10383 10373 10361 10393 10381
subst 10363 10373 10365 10382 10394
subst 10363 10365 9694 10371 10395
* 127 10029
* 268 10345
= 10398 10029
refl 10397
law 10400
subst 10399 10029 9695 10354 10401
* 9712 1
* 268 10351
= 10403 10404
spec 10390 268 10391
spec 10405 1 10406
subst 10360 10397 10361 10402 10407
subst 10360 10361 9694 10396 10408
refl 10343
law 10410
subst 10359 10342 9694 10409 10411
subst 10347 10348 9827 10357 10412
* 9823 1
+ 10403 10351
= 10414 10415
* 9984 1
* 9753 1
+ 10418 59
= 10417 10419
all 10420
spec 80 9693 1608
spec 10421 268 10422
spec 10416 1 10423
subst 10341 10343 9827 10413 10424
refl 10338
law 10426
subst 10340 10333 9827 10425 10427
+ 1 10335
= 10336 10429
spec 56 1 1608
refl 10334
law 10432
subst 10430 55 1 10431 10433
subst 10337 10338 9828 10428 10434
* 9824 1
+ 55 10414
= 10436 10437
spec 10036 9820 10037
spec 10438 1 10439
subst 10332 10334 9828 10435 10440
= 9685 64
subst 10442 6241 9821 10073 9688
subst 10329 10330 9828 10441 10443
refl 10326
law 10445
subst 10328 8476 9828 10444 10446
+ 1 9685
= 9691 10448
= 9682 1
= 9682 1775
= 9681 1
= 9681 70
refl 9675
law 10454
subst 10453 6241 9821 10073 10455
subst 10452 9854 9707 9900 10456
refl 9676
law 10458
subst 10451 9675 9707 10457 10459
subst 10450 9737 9700 9775 10460
+ 9676 8476
refl 10462
law 10463
subst 10449 9676 9700 10461 10464
subst 9692 10326 10089 10447 10465
subst 9692 10089 9703 10325 10466
subst 9692 9703 9669 10088 10467
subst 9684 8476 17 9690 10468
subst 9674 9676 627 9680 10469
mp 9670 9671 10470
intro 10471
mp 9667 1608 10472
intro 10473
gen 10474
mp 9661 1608 10475
intro 10476
dne 10477
mp 9658 1608 10478
intro 10479
gen 10480
mp 273 9653 10481
intro 10482
dne 10483
mp 594 9647 10484
intro 10485
intro 10486
intro 10487
gen 10488
gen 10489
gen 10490
gen 10491
gen 10492
mp 604 9640 10493
intro 10494
* 127 112
+ 10496 17
* 781 10497
+ 112 10498
= 10499 1
* 5 112
* 1 10501
* 17 112
* 1 10503
* 112 112
* 17 10505
* 1 10506
+ 17 10503
+ 5 10508
+ 10507 10509
+ 10504 10510
+ 10502 10511
+ 64 10512
* 5 10497
+ 10514 112
* 10515 676
+ 10516 17
= 1 10517
= 10517 1
+ 10507 10508
+ 10504 10520
+ 10502 10521
+ 64 10522
+ 10523 5
* 5 17
* 17 127
* 5 10526
* 112 127
* 5 10528
* 127 127
* 112 10530
* 5 10531
+ 112 10528
+ 10532 10533
+ 10529 10534
+ 10527 10535
+ 10525 10536
+ 10537 17
= 10538 1
+ 10522 5
+ 64 10540
+ 10536 17
+ 10525 10542
+ 10525 1
= 10543 10544
= 10542 1
+ 10521 5
+ 10502 10547
+ 10535 17
+ 10527 10549
+ 10527 1
= 10550 10551
= 10549 1
+ 10520 5
+ 10504 10554
+ 10534 17
+ 10529 10556
+ 10529 1
= 10557 10558
= 10556 1
+ 10508 5
+ 10507 10561
+ 10533 17
+ 10532 10563
+ 10532 1
= 10564 10565
= 10563 1
+ 5 10503
+ 17 10568
+ 112 25
+ 17 113
= 10570 10571
all 10287
spec 34 17 1608
spec 10573 5 10574
spec 10572 10503 10575
+ 10503 5
+ 17 10577
+ 10528 17
+ 112 10579
= 10580 113
+ 10528 1
+ 1 10528
= 10582 10583
spec 15 10503 1608
spec 10584 5 10585
refl 10578
law 10587
subst 10581 10577 10568 10586 10588
+ 10533 1
+ 112 10582
= 10590 10591
+ 2381 1
= 10593 10285
all 10594
spec 23 17 1608
spec 10595 10503 10596
spec 10592 5 10597
subst 10567 10578 10569 10589 10598
subst 10567 10569 10509 10576 10599
refl 10562
law 10601
subst 10566 10561 10509 10600 10602
+ 10534 1
+ 10532 10590
= 10604 10605
* 268 268
* 127 10607
* 17 10608
+ 10609 5
+ 10610 1
+ 10609 8
= 10611 10612
all 10613
spec 23 10507 1608
spec 10614 10508 10615
spec 10606 5 10616
subst 10560 10562 10510 10603 10617
refl 10555
law 10619
subst 10559 10554 10510 10618 10620
+ 10535 1
+ 10529 10604
= 10622 10623
* 17 9693
+ 10625 5
+ 10626 1
+ 10625 8
= 10627 10628
all 10629
spec 23 10504 1608
spec 10630 10520 10631
spec 10624 5 10632
subst 10553 10555 10511 10621 10633
refl 10548
law 10635
subst 10552 10547 10511 10634 10636
+ 10536 1
+ 10527 10622
= 10638 10639
* 112 268
* 17 10641
+ 10642 5
+ 10643 1
+ 10642 8
= 10644 10645
all 10646
spec 23 10502 1608
spec 10647 10521 10648
spec 10640 5 10649
subst 10546 10548 10512 10637 10650
refl 10541
law 10652
subst 10545 10540 10512 10651 10653
+ 10537 1
+ 10525 10638
= 10655 10656
+ 10577 1
+ 10503 8
= 10658 10659
all 10660
spec 23 64 1608
spec 10661 10522 10662
spec 10657 5 10663
subst 10539 10541 10513 10654 10664
= 10517 42
= 10516 1
+ 10504 17
+ 64 10668
* 10669 1772
+ 10529 112
+ 10525 10671
* 10672 10013
= 10673 1
+ 64 10502
+ 10675 10521
+ 10525 10527
+ 10677 1
+ 10525 10551
= 10678 10679
spec 10661 10502 10662
spec 10680 10521 10681
* 64 1772
* 10668 1772
+ 10683 10684
* 10525 10013
* 10671 10013
+ 10686 10687
= 10688 1
+ 10675 10684
+ 10677 10687
= 10691 10678
= 10687 1
+ 10504 10507
+ 10694 10508
+ 10529 10532
+ 10696 1
+ 10529 10565
= 10697 10698
spec 10630 10507 10631
spec 10699 10508 10700
* 10504 1772
* 17 1772
+ 10702 10703
* 10529 10013
* 112 10013
+ 10705 10706
= 10707 1
+ 10694 10703
+ 10696 10706
= 10710 10697
= 10706 1
+ 9867 10503
* 112 51
+ 10714 10528
= 10715 10583
spec 53 17 1608
refl 10713
law 10718
subst 10716 9867 17 10717 10719
* 112 216
+ 10714 425
= 10721 10722
* 127 8
* 127 5
+ 10725 10372
= 10724 10726
all 10727
spec 74 17 1608
spec 10728 51 10729
spec 10723 112 10730
subst 10712 10713 10508 10720 10731
refl 10709
law 10733
subst 10711 10703 10508 10732 10734
+ 1 10706
= 10707 10736
= 10705 1
* 10504 51
* 10504 112
+ 10739 10740
* 10529 51
* 10529 127
+ 10742 10743
= 10744 1
+ 10504 10740
+ 10529 10743
= 10747 10558
= 10743 1
* 10503 112
* 1 10750
* 10528 127
* 5 10752
= 10753 59
* 10528 1
* 112 10372
= 10755 10756
* 10725 1
* 127 59
= 10758 10759
all 10760
spec 86 17 1608
spec 10761 112 10762
spec 10757 112 10763
refl 10751
law 10765
subst 10754 10750 10506 10764 10766
* 10529 1
* 5 10755
= 10768 10769
spec 85 10503 10369
spec 10770 112 10771
subst 10749 10751 10507 10767 10772
refl 10746
law 10774
subst 10748 10740 10507 10773 10775
+ 1 10743
= 10744 10777
spec 53 10504 1608
refl 10741
law 10780
subst 10778 10739 10504 10779 10781
subst 10745 10746 10694 10776 10782
* 10529 216
+ 10742 10768
= 10784 10785
* 10625 8
* 10625 5
* 10625 1
+ 10788 10789
= 10787 10790
all 10791
spec 74 10504 1608
spec 10792 51 10793
spec 10786 112 10794
subst 10738 10741 10694 10783 10795
refl 10704
law 10797
subst 10737 10702 10694 10796 10798
subst 10708 10709 10695 10735 10799
* 10671 1
+ 10768 425
= 10801 10802
* 10626 1
+ 10789 59
= 10804 10805
all 10806
spec 80 10504 1608
spec 10807 17 10808
spec 10803 1772 10809
subst 10693 10704 10695 10800 10810
subst 10693 10695 10521 10701 10811
refl 10690
law 10813
subst 10692 10684 10521 10812 10814
+ 1 10687
= 10688 10816
= 10686 1
* 64 51
* 64 112
+ 10819 10820
* 10525 51
* 10525 127
+ 10822 10823
= 10824 1
+ 64 10820
+ 10525 10823
= 10827 10544
* 10525 1
* 5 70
= 10829 10830
spec 85 5 10369
spec 10831 112 10832
refl 10826
law 10834
subst 10828 10820 10502 10833 10835
+ 1 10823
= 10824 10837
spec 53 64 1608
refl 10821
law 10840
subst 10838 10819 64 10839 10841
subst 10825 10826 10675 10836 10842
* 10525 216
+ 10822 10829
= 10844 10845
* 10503 8
* 10503 5
* 10503 1
+ 10848 10849
= 10847 10850
all 10851
spec 74 64 1608
spec 10852 51 10853
spec 10846 112 10854
subst 10818 10821 10675 10843 10855
refl 10685
law 10857
subst 10817 10683 10675 10856 10858
subst 10689 10690 10676 10815 10859
* 10672 1
+ 10829 10801
= 10861 10862
* 10577 1
+ 10849 59
= 10864 10865
all 10866
spec 80 64 1608
spec 10867 10668 10868
spec 10863 1772 10869
subst 10674 10685 10676 10860 10870
subst 10674 10676 10523 10682 10871
* 10669 255
* 10672 676
= 10874 10861
refl 10873
law 10876
subst 10875 255 1772 1804 10877
* 1 676
= 10516 10879
= 10515 1
+ 64 10504
+ 10882 17
+ 10525 10529
+ 10884 1
+ 10525 10558
= 10885 10886
spec 10661 10504 10662
spec 10887 17 10888
= 10515 1658
= 10514 1
* 1 10568
* 5 25
+ 10525 59
= 10893 10894
spec 73 5 9918
spec 10895 10503 10896
= 10514 59
= 10497 1
= 10497 42
= 10372 10364
spec 66 112 1608
spec 10901 17 10902
refl 573
law 10904
subst 10900 479 10503 10903 10905
subst 10899 10577 10568 10586 10906
refl 576
law 10908
subst 10898 573 10568 10907 10909
subst 10891 10892 10882 10897 10910
refl 577
law 10912
subst 10890 576 10882 10911 10913
subst 10881 10883 10669 10889 10914
refl 578
law 10916
subst 10880 577 10669 10915 10917
subst 10667 10873 10670 10878 10918
subst 10667 10670 10523 10872 10919
refl 579
law 10921
subst 10666 578 10523 10920 10922
subst 10519 10524 10513 10665 10923
subst 10518 579 10513 10924 10922
+ 10507 10568
+ 10504 10926
+ 10502 10927
+ 64 10928
+ 17 10929
+ 17 10528
+ 10532 10931
+ 10529 10932
+ 10527 10933
+ 10525 10934
+ 112 10935
= 10936 1
+ 17 10928
+ 64 10938
+ 112 10934
+ 10525 10940
= 10941 10544
= 10940 1
+ 17 10927
+ 10502 10944
+ 112 10933
+ 10527 10946
= 10947 10551
= 10946 1
+ 17 10926
+ 10504 10950
+ 112 10932
+ 10529 10952
= 10953 10558
= 10952 1
+ 10507 10569
+ 112 10931
+ 10532 10957
= 10958 10565
refl 10956
law 10960
subst 10959 10569 10509 10576 10961
+ 112 10565
+ 10532 113
= 10963 10964
spec 10573 10507 10574
spec 10965 10568 10966
subst 10955 10956 10510 10962 10967
refl 10951
law 10969
subst 10954 10950 10510 10968 10970
+ 112 10558
+ 10529 113
= 10972 10973
spec 10573 10504 10574
spec 10974 10926 10975
subst 10949 10951 10511 10971 10976
refl 10945
law 10978
subst 10948 10944 10511 10977 10979
+ 112 10551
+ 10527 113
= 10981 10982
spec 10573 10502 10574
spec 10983 10927 10984
subst 10943 10945 10512 10980 10985
refl 10939
law 10987
subst 10942 10938 10512 10986 10988
+ 112 10544
+ 10525 113
= 10990 10991
spec 10573 64 10574
spec 10992 10928 10993
subst 10937 10939 10513 10989 10994
= 10499 113
= 10498 1
* 1 112
+ 1 10998
+ 51 10999
* 11000 10568
* 5 127
+ 5 11002
+ 51 11003
* 11004 10931
= 11005 1
+ 10502 10694
+ 64 11007
+ 10568 11008
+ 10527 10696
+ 10525 11010
+ 10931 11011
= 11012 1
+ 10507 10503
+ 10504 11014
+ 10502 11015
+ 64 11016
+ 5 11017
+ 10532 10528
+ 10529 11019
+ 10527 11020
+ 10525 11021
+ 17 11022
= 11023 1
+ 5 11016
+ 64 11025
+ 17 11021
+ 10525 11027
= 11028 10544
= 11027 1
+ 5 11015
+ 10502 11031
+ 17 11020
+ 10527 11033
= 11034 10551
= 11033 1
+ 5 11014
+ 10504 11037
+ 17 11019
+ 10529 11039
= 11040 10558
+ 17 10565
+ 10532 25
= 11042 11043
spec 10120 10507 10121
spec 11044 10503 11045
refl 11038
law 11047
subst 11041 11037 10926 11046 11048
+ 17 10558
+ 10529 25
= 11050 11051
spec 10120 10504 10121
spec 11052 11014 11053
subst 11036 11038 10927 11049 11054
refl 11032
law 11056
subst 11035 11031 10927 11055 11057
+ 17 10551
+ 10527 25
= 11059 11060
spec 10120 10502 10121
spec 11061 11015 11062
subst 11030 11032 10928 11058 11063
refl 11026
law 11065
subst 11029 11025 10928 11064 11066
+ 17 10544
+ 10525 25
= 11068 11069
spec 10120 64 10121
spec 11070 11016 11071
subst 11024 11026 10929 11067 11072
+ 10503 11008
+ 5 11074
+ 10528 11011
+ 17 11076
= 11077 25
= 11076 1
+ 10503 11007
+ 64 11080
+ 10528 11010
+ 10525 11082
= 11083 10544
= 11082 1
+ 10503 10694
+ 10502 11086
+ 10528 10696
+ 10527 11088
= 11089 10551
= 11088 1
+ 10503 10507
+ 10504 11092
+ 10528 10532
+ 10529 11094
= 11095 10558
spec 10584 10507 10585
refl 11093
law 11098
subst 11096 11092 11014 11097 11099
+ 10528 10558
+ 10529 10582
= 11101 11102
+ 9693 8
+ 9693 1
+ 5 11105
= 11104 11106
all 11107
spec 34 10503 1608
spec 11108 10504 11109
spec 11103 10507 11110
subst 11091 11093 11015 11100 11111
refl 11087
law 11113
subst 11090 11086 11015 11112 11114
+ 10528 10551
+ 10527 10582
= 11116 11117
spec 11108 10502 11109
spec 11118 10694 11119
subst 11085 11087 11016 11115 11120
refl 11081
law 11122
subst 11084 11080 11016 11121 11123
+ 10528 10544
+ 10525 10582
= 11125 11126
spec 11108 64 11109
spec 11127 11007 11128
subst 11079 11081 11017 11124 11129
refl 11075
law 11131
subst 11078 11074 11017 11130 11132
+ 10931 1
+ 17 10582
= 11134 11135
spec 9771 10503 9772
spec 11136 11008 11137
subst 11013 11075 11018 11133 11138
subst 11013 11018 10929 11073 11139
* 51 10568
* 10999 10568
+ 11141 11142
* 51 10931
* 11003 10931
+ 11144 11145
= 11146 1
+ 10568 11142
+ 10931 11145
= 11149 11134
= 11145 1
+ 10502 10507
+ 10882 11152
+ 10527 10532
+ 10884 11154
= 11155 1
+ 10504 11152
+ 64 11157
+ 10529 11154
+ 10525 11159
= 11160 10544
+ 10529 10551
+ 10527 10558
= 11162 11163
+ 10625 1
+ 5 11165
= 10628 11166
all 11167
spec 34 10504 1608
spec 11168 10502 11169
spec 11164 10507 11170
refl 11158
law 11172
subst 11161 11157 11007 11171 11173
spec 10887 11152 10888
subst 11156 11158 11008 11174 11175
* 10998 10568
+ 10892 11177
* 5 10931
* 11002 10931
+ 11179 11180
= 11181 1
+ 10882 11177
+ 10884 11180
= 11184 10885
= 11180 1
* 10998 5
* 10998 10503
+ 11187 11188
* 11002 17
* 11002 10528
+ 11190 11191
= 11192 1
+ 10502 11188
+ 10527 11191
= 11195 10551
= 11191 1
* 112 10503
* 1 11198
* 127 10528
* 5 11200
= 11201 59
= 11200 1
* 479 112
* 10496 127
= 11205 10364
refl 11204
law 11207
subst 11206 479 10503 10903 11208
= 1 11205
* 10496 1
* 127 425
= 11211 11212
all 10386
spec 86 112 1608
spec 11214 17 11215
spec 11213 112 11216
subst 11210 11204 11198 11217 11208
subst 11203 11204 10750 11209 11218
subst 11203 10750 10506 10764 11219
refl 11199
law 11221
subst 11202 11198 10506 11220 11222
* 11002 1
* 5 10372
= 11224 11225
spec 85 112 10369
spec 11226 10503 11227
subst 11197 11199 10507 11223 11228
refl 11194
law 11230
subst 11196 11188 10507 11229 11231
+ 1 11191
= 11192 11233
= 11190 1
* 1 148
* 5 146
= 11237 59
spec 10901 5 10902
refl 11236
law 11240
subst 11238 148 10501 11239 11241
spec 11226 5 11227
subst 11235 11236 10502 11242 11243
refl 11189
law 11245
subst 11234 11187 10502 11244 11246
subst 11193 11194 11152 11232 11247
* 11002 25
+ 11190 11224
= 11249 11250
* 17 268
* 11252 8
* 11252 5
* 11252 1
+ 11254 11255
= 11253 11256
all 11257
spec 74 10998 1608
spec 11258 5 11259
spec 11251 10503 11260
subst 11186 11189 11152 11248 11261
refl 11183
law 11263
subst 11185 11177 11152 11262 11264
+ 1 11180
= 11181 11266
refl 11178
law 11268
subst 11267 10892 10882 10897 11269
subst 11182 11183 11153 11265 11270
* 11003 1
+ 59 11224
= 11272 11273
spec 79 10998 9944
spec 11274 10568 11275
subst 11151 11178 11153 11271 11276
subst 11151 11153 11008 11176 11277
refl 11148
law 11279
subst 11150 11142 11008 11278 11280
+ 1 11145
= 11146 11282
= 11144 1
* 51 10503
+ 223 11285
* 51 10528
+ 4734 11287
= 11288 1
+ 5 11285
+ 17 11287
= 11291 25
spec 56 10503 1608
refl 11290
law 11294
subst 11292 11285 10503 11293 11295
+ 1 11287
= 11288 11297
spec 56 5 1608
refl 11286
law 11300
subst 11298 223 5 11299 11301
subst 11289 11290 10568 11296 11302
* 51 25
+ 4734 55
= 11304 11305
* 51 8
+ 223 55
= 11307 11308
all 11309
spec 74 51 1608
spec 11310 5 11311
spec 11306 10503 11312
subst 11284 11286 10568 11303 11313
refl 11143
law 11315
subst 11283 11141 10568 11314 11316
subst 11147 11148 11009 11281 11317
* 11004 1
+ 55 11272
= 11319 11320
spec 10036 10999 10037
spec 11321 10568 11322
subst 11006 11143 11009 11318 11323
subst 11006 11009 10929 11140 11324
* 11000 573
* 11004 10497
= 11327 11319
refl 11326
law 11329
subst 11328 573 10568 10907 11330
* 1 10497
= 10498 11332
= 781 1
+ 10999 51
+ 11003 51
= 11336 1
+ 51 10998
+ 1 11338
+ 5 216
+ 51 8
= 11340 11341
spec 34 1 1608
spec 33 51 11343
spec 11342 10998 11344
+ 10998 51
+ 1 11346
+ 11002 51
+ 5 11348
= 11349 8
+ 11002 1
+ 1 11002
= 11351 11352
spec 15 10998 1608
spec 11353 51 11354
refl 11347
law 11356
subst 11350 11346 11338 11355 11357
+ 11003 1
+ 5 11351
= 11359 11360
spec 22 10998 9814
spec 11361 51 11362
subst 11337 11347 11339 11358 11363
subst 11337 11339 11000 11345 11364
s 10999
= 1 11336
+ 10999 0
s 11368
+ 11003 0
s 11370
= 11371 193
add0 10999
law 11373
refl 11369
law 11375
subst 11372 11368 10999 11374 11376
addS 10999 0
law 11378
subst 11337 11369 11366 11377 11379
refl 11335
law 11381
subst 11367 11335 11366 11380 11382
= 781 193
= 683 1
* 1772 1
* 10013 5
= 11387 1
+ 55 425
+ 223 10725
= 11390 1
+ 1 425
+ 5 10725
= 11393 8
spec 10901 1 10902
refl 11392
law 11396
subst 11394 425 10998 11395 11397
+ 1 10725
= 11390 11399
refl 11389
law 11401
subst 11400 55 1 10431 11402
subst 11391 11392 10999 11398 11403
* 10013 1
+ 55 10372
= 11405 11406
spec 10036 112 10037
spec 11407 1 11408
subst 11388 11389 10999 11404 11409
= 683 64
refl 364
law 11412
subst 11411 255 1772 1804 11413
subst 11385 11386 10999 11410 11414
refl 572
law 11416
subst 11384 364 10999 11415 11417
subst 11334 11366 11335 11383 11418
subst 11334 11335 11000 11365 11419
refl 574
law 11421
subst 11333 572 11000 11420 11422
subst 10997 11326 11001 11331 11423
subst 10997 11001 10929 11325 11424
refl 575
law 11426
subst 10996 574 10929 11425 11427
subst 10500 10930 10513 10995 11428
subst 10500 10513 579 10925 11429
gen 11430
gen 11431
gen 11432
gen 11433
mp 584 10495 11434
intro 11435
imp 553 9231
all 11437
imp 11438 89
all 11439
imp 11440 89
imp 204 11441
all 11442
spec 11442 1 1608
spec 92 1 1608
mp 92 11444 11445
intro 11446
imp 363 9231
all 11448
imp 11449 89
all 11450
imp 11451 89
imp 509 11452
imp 11442 11453
all 11454
= 7 0
imp 11456 89
all 11457
imp 11458 89
imp 11459 562
all 11460
imp 11461 89
all 11462
imp 11463 89
imp 97 11464
ind 11442
* 6 112
s 11467
* 11468 1
* 379 0
s 11470
= 11469 11471
imp 11472 89
all 11473
imp 11474 89
imp 11459 11475
all 11476
spec 11462 0 1608
spec 181 1 1608
imp 97 186
imp 7762 11480
imp 108 1518
imp 1720 11482
all 11483
spec 125 193 1608
spec 11484 0 11485
spec 11481 1 11486
mp 11459 11487 1608
mp 97 11488 2435
mp 180 11479 11489
intro 11490
dne 11491
intro 11492
gen 11493
mp 11477 11478 11494
intro 11495
intro 11496
mp 11465 11466 11497
spec 8435 5 8436
mp 102 11499 8438
mp 509 11500 1608
mp 204 1608 11501
= 7 676
imp 11503 89
all 11504
imp 11505 89
* 7900 17
s 11507
= 9241 11508
imp 11509 89
all 11510
imp 11511 89
imp 11506 11512
all 11513
imp 11514 89
all 11515
imp 11516 89
* 514 5
= 11518 9447
imp 11519 89
all 11520
imp 11521 89
imp 11522 89
all 11523
= 113 112
imp 11525 89
all 11526
imp 11527 89
* 629 5
= 11529 9458
imp 11530 89
all 11531
imp 11532 89
imp 11533 89
all 11534
imp 11535 89
imp 9224 11536
imp 1850 11537
imp 7898 11538
imp 7891 11539
imp 7433 7948
imp 220 11541
all 11542
* 800 5
s 9483
= 11544 11545
imp 11546 89
all 11547
imp 11548 89
imp 11549 89
all 11550
imp 11551 89
imp 509 11552
imp 8029 11553
imp 11543 11554
imp 7944 11555
all 11556
= 216 634
imp 11558 89
all 11559
imp 11560 89
= 59 805
imp 11562 89
all 11563
imp 11564 89
imp 494 11565
imp 220 11566
all 11567
* 833 5
* 5541 1
s 11570
= 11569 11571
imp 11572 89
all 11573
imp 11574 89
imp 11575 89
all 11576
imp 11577 89
imp 509 11578
imp 505 11579
imp 11568 11580
imp 11561 11581
all 11582
all 11583
spec 530 112 1608
spec 11584 17 11585
spec 11557 17 11586
spec 11540 5 11587
mp 490 11588 1608
mp 501 11589 1608
spec 92 17 1608
mp 11528 11590 11591
mp 855 11592 1608
= 7 678
imp 11594 89
all 11595
imp 11596 89
* 9576 17
s 11598
= 9608 11599
imp 11600 89
all 11601
imp 11602 89
imp 11597 11603
all 11604
imp 11605 89
all 11606
imp 11607 89
= 7 1159
imp 11609 89
all 11610
imp 11611 89
* 8185 1
* 8216 17
s 11614
= 11613 11615
imp 11616 89
all 11617
imp 11618 89
imp 11612 11619
all 11620
imp 11621 89
all 11622
imp 11623 89
* 127 11599
+ 11625 17
* 9576 11626
s 11627
= 9608 11628
imp 11629 89
all 11630
imp 11631 89
imp 11597 11632
all 11633
* 17 9447
+ 11635 1
spec 11622 11636 1608
* 833 1
= 11638 5
imp 11639 89
all 11640
imp 11641 89
s 9685
* 9290 11643
* 112 11643
+ 11645 5
* 7900 11646
s 11647
= 1 11628
* 9576 1
s 11650
* 127 11651
+ 11652 1
* 9576 11653
s 11654
* 9578 11651
= 11655 11656
* 8216 1
s 11658
* 5 11659
+ 11660 1
* 8216 11661
s 11662
* 8216 5
s 11664
* 11665 11659
= 11663 11666
all 11667
spec 541 7900 1608
spec 11668 112 11669
spec 11657 5 11670
refl 11648
law 11672
subst 11649 11648 11644 11671 11673
imp 3314 89
* 9578 11599
= 9608 11676
imp 11677 89
all 11678
imp 11679 89
* 8216 268
s 11681
= 11638 11682
imp 11683 89
all 11684
imp 11685 89
* 11682 5
= 11638 11687
imp 11688 89
all 11689
imp 11690 89
imp 11686 11691
= 9528 17
imp 11693 89
all 11694
imp 11695 89
= 9528 69
imp 11697 89
all 11698
imp 11699 89
imp 11696 11700
all 11701
* 193 627
s 11703
spec 436 11704 1608
spec 11702 9290 11705
spec 11692 11643 11706
= 7 268
imp 11708 89
all 11709
imp 11710 89
= 11613 11682
imp 11712 89
all 11713
imp 11714 89
imp 9605 11715
spec 11716 1 1608
spec 209 127 9176
spec 439 1 1608
spec 438 127 11719
mp 11597 11720 1608
mp 7280 11718 11721
mp 11675 11722 1608
mp 11711 11717 11723
mp 9612 11707 11724
mp 11680 1608 11725
intro 11726
* 8216 112
s 11728
* 11682 11729
= 11613 11730
imp 11731 89
all 11732
imp 11733 89
subst 2305 1 127 1608 2309
* 1159 805
s 11736
* 11737 1
= 11738 5
imp 11739 89
all 11740
imp 11741 89
* 11643 9290
= 1 11676
* 9578 1
* 1 9578
= 11745 11746
spec 66 9290 1608
spec 11747 11643 11748
refl 11644
law 11750
subst 11744 11644 11743 11749 11751
* 5492 1
= 11753 11599
imp 11754 89
all 11755
imp 11756 89
= 11738 11729
imp 11758 89
all 11759
imp 11760 89
* 11729 5
= 11738 11762
imp 11763 89
all 11764
imp 11765 89
imp 11761 11766
* 873 838
s 11768
* 11769 1
= 11770 17
imp 11771 89
all 11772
imp 11773 89
= 11770 69
imp 11775 89
all 11776
imp 11777 89
imp 11774 11778
all 11779
spec 436 5440 1608
spec 11780 11643 11781
spec 11767 9290 11782
* 5440 17
= 11784 11643
spec 11755 17 1608
mp 11785 11786 1608
intro 11787
mp 11757 11783 11788
subst 11742 11743 11644 11752 11789
subst 11734 127 1 11735 11790
mp 11680 1608 11791
intro 11792
mp 11675 11727 11793
intro 11794
dne 11795
subst 11642 11644 11648 11674 11796
intro 11797
gen 11798
mp 11634 11637 11799
intro 11800
mp 11624 1608 11801
intro 11802
gen 11803
mp 11521 1608 11804
intro 11805
dne 11806
mp 11608 1608 11807
intro 11808
gen 11809
mp 11524 11593 11810
intro 11811
dne 11812
mp 11517 1608 11813
intro 11814
gen 11815
mp 11440 11502 11816
intro 11817
dne 11818
intro 11819
intro 11820
gen 11821
mp 11455 11498 11822
mp 11443 11447 11823
intro 11824
intro 11825
gen 11826
gen 11827
mp 571 11436 11828
intro 11829
s 148
* 17 11831
+ 11832 5
* 112 11833
s 11834
= 11835 1
* 17 17
* 5 11837
* 1 11838
* 1 17
+ 11840 10525
+ 11839 11841
+ 51 11842
s 479
* 11844 11831
= 1 11845
= 11845 1
+ 51 10525
+ 51 11840
* 11848 11849
+ 51 10503
+ 51 10501
* 11851 11852
= 11853 1
+ 11839 10525
+ 11849 11855
* 5 10506
+ 11857 10503
+ 11852 11858
= 11859 1
+ 11840 11855
+ 51 11861
+ 10501 11858
+ 51 11863
= 11864 216
+ 11857 1
+ 10501 11866
+ 10501 1
+ 11857 11868
= 11867 11869
+ 10526 8
+ 10526 1
+ 5 11872
= 11871 11873
all 11874
spec 34 11840 1608
spec 11875 11839 11876
spec 11870 10525 11877
refl 11862
law 11879
subst 11865 11861 11842 11878 11880
+ 11852 1
+ 51 11868
= 11882 11883
+ 10032 1
= 11885 11341
all 11886
spec 23 51 1608
spec 11887 11840 11888
spec 11884 11855 11889
subst 11860 11862 11843 11881 11890
* 51 11849
* 10525 11849
+ 11892 11893
* 51 11852
* 10503 11852
+ 11895 11896
= 11897 1
+ 11849 11893
+ 11852 11896
= 11900 11882
= 11896 1
+ 10525 11839
+ 10503 1
+ 1 10503
= 11904 11905
spec 15 10525 1608
spec 11906 11839 11907
* 10525 11840
+ 10822 11909
* 10503 51
* 10503 10501
+ 11911 11912
= 11913 1
+ 10525 11909
+ 10503 11912
= 11916 11904
= 11912 1
* 1 11837
* 5 11919
* 5 10505
* 17 11921
= 11922 1
* 64 11837
spec 10831 11837 10832
* 59 11837
* 69 10505
* 1 10505
= 11927 11928
= 70 11840
spec 66 5 1608
spec 11930 1 11931
refl 11926
law 11933
subst 11929 59 64 11932 11934
= 1 11927
* 148 1
* 112 59
= 11937 11938
all 11939
spec 86 5 1608
spec 11940 1 11941
spec 84 11837 11942
subst 11936 11926 11920 11943 11934
subst 11923 11926 11924 11935 11944
subst 11923 11924 11839 11925 11945
* 17 11840
* 5 11947
* 112 10501
* 17 11949
= 11950 70
= 11949 1
* 11840 17
* 10501 1
* 5 425
= 11954 11955
spec 85 17 10369
spec 11956 17 11957
* 70 17
* 148 112
= 11960 10998
= 425 10998
spec 66 17 1608
spec 11962 1 11963
refl 11959
law 11965
subst 11961 70 11840 11964 11966
= 1 11960
spec 10761 1 10762
spec 11939 17 11969
subst 11968 11959 11947 11970 11966
subst 11952 11959 11953 11967 11971
subst 11952 11953 11919 11958 11972
refl 11948
law 11974
subst 11951 11947 11919 11973 11975
* 17 425
= 10849 11977
spec 11940 17 11941
spec 11978 11840 11979
subst 11918 11948 11920 11976 11980
subst 11918 11920 11839 11946 11981
refl 11915
law 11983
subst 11917 11909 11839 11982 11984
+ 1 11912
= 11913 11986
spec 53 10525 1608
refl 11910
law 11989
subst 11987 10822 10525 11988 11990
subst 11914 11915 11903 11985 11991
* 10503 216
+ 11911 10849
= 11993 11994
* 10528 8
* 10528 5
+ 11997 10755
= 11996 11998
all 11999
spec 74 10525 1608
spec 12000 51 12001
spec 11995 11840 12002
subst 11902 11910 11903 11992 12003
subst 11902 11903 11855 11908 12004
refl 11899
law 12006
subst 11901 11893 11855 12005 12007
+ 1 11896
= 11897 12009
= 11895 1
* 51 51
* 51 11840
+ 12012 12013
* 51 10501
+ 12012 12015
= 12016 1
+ 51 12013
+ 51 12015
= 12019 216
spec 56 11840 1608
refl 12018
law 12022
subst 12020 12013 11840 12021 12023
+ 1 12015
= 12016 12025
spec 56 51 1608
refl 12014
law 12028
subst 12026 12012 51 12027 12029
subst 12017 12018 11849 12024 12030
* 51 216
+ 12012 55
= 12032 12033
spec 11310 51 11311
spec 12034 11840 12035
subst 12011 12014 11849 12031 12036
refl 11894
law 12038
subst 12010 11892 11849 12037 12039
subst 11898 11899 11856 12008 12040
* 11851 1
+ 55 10849
= 12042 12043
spec 10036 10525 10037
spec 12044 11849 12045
subst 11854 11894 11856 12041 12046
subst 11854 11856 11843 11891 12047
* 11848 532
* 11851 11831
= 12050 12042
= 11831 1
+ 11840 51
+ 1 10501
= 11868 12054
spec 15 11840 1608
spec 12055 51 12056
s 11840
+ 10501 51
= 1 12059
= 12059 1
+ 11840 0
s 12062
+ 10501 0
s 12064
= 12065 193
add0 11840
law 12067
refl 12063
law 12069
subst 12066 12062 11840 12068 12070
addS 11840 0
law 12072
subst 12061 12063 12058 12071 12073
refl 12053
law 12075
subst 12060 12053 12058 12074 12076
= 11831 193
refl 532
law 12079
subst 12078 70 11840 11964 12080
subst 12052 12058 12053 12077 12081
subst 12052 12053 11849 12057 12082
refl 12049
law 12084
subst 12051 532 11849 12083 12085
* 1 11831
= 11845 12087
= 11844 1
+ 10525 51
spec 11906 51 11907
s 10525
+ 10503 51
= 1 12093
= 12093 1
+ 10525 0
s 12096
+ 10503 0
s 12098
= 12099 193
add0 10525
law 12101
refl 12097
law 12103
subst 12100 12096 10525 12102 12104
addS 10525 0
law 12106
subst 12095 12097 12092 12105 12107
refl 12090
law 12109
subst 12094 12090 12092 12108 12110
= 11844 193
spec 11962 5 11963
refl 537
law 12114
subst 12112 69 10525 12113 12115
subst 12089 12092 12090 12111 12116
subst 12089 12090 11848 12091 12117
refl 538
law 12119
subst 12088 537 11848 12118 12120
subst 11847 12049 11850 12086 12121
subst 11847 11850 11843 12048 12122
subst 11846 538 11843 12123 12120
+ 11842 51
+ 10501 10503
+ 11857 12126
+ 12127 51
= 12128 1
+ 51 11841
+ 11839 12130
+ 11857 216
+ 51 11866
= 12132 12133
* 17 10531
+ 12135 8
+ 12135 1
+ 5 12137
= 12136 12138
all 12139
spec 34 11839 1608
spec 12140 51 12141
spec 12134 11841 12142
+ 11841 51
+ 11839 12144
+ 12126 51
+ 11857 12146
= 12147 11866
= 12146 1
+ 11840 11848
+ 10501 216
= 12151 11883
spec 11875 51 11876
spec 12152 10525 12153
+ 11840 12090
+ 10501 12093
= 12156 11868
refl 12155
law 12158
subst 12157 12090 11848 12091 12159
+ 12126 1
+ 10501 11904
= 12161 12162
+ 10526 5
+ 12164 1
= 12165 11871
all 12166
spec 23 11840 1608
spec 12167 10525 12168
spec 12163 51 12169
subst 12149 12155 12150 12160 12170
subst 12149 12150 12130 12154 12171
refl 12145
law 12173
subst 12148 12144 12130 12172 12174
+ 12127 1
+ 11857 12161
= 12176 12177
+ 12135 5
+ 12179 1
= 12180 12136
all 12181
spec 23 11839 1608
spec 12182 11841 12183
spec 12178 51 12184
subst 12129 12145 12131 12175 12185
subst 12129 12131 11843 12143 12186
s 11842
= 1 12128
+ 11842 0
s 12190
+ 12127 0
s 12192
= 12193 193
add0 11842
law 12195
refl 12191
law 12197
subst 12194 12190 11842 12196 12198
addS 11842 0
law 12200
subst 12129 12191 12188 12199 12201
refl 12125
law 12203
subst 12189 12125 12188 12202 12204
= 11835 193
= 11834 1
* 1 10525
+ 12208 5
+ 1 12209
* 17 12210
* 5 10503
+ 12212 17
+ 5 12213
* 112 12214
= 12215 1
* 17 12209
+ 70 12217
* 112 12213
+ 148 12219
= 12220 1
+ 11840 12217
+ 10501 12219
= 12223 11868
= 12219 1
* 17 12208
+ 12226 69
* 112 12212
+ 12228 479
= 12229 1
+ 11839 69
+ 11857 479
= 12232 11866
refl 12231
law 12234
subst 12233 69 10525 12113 12235
+ 1 479
= 12229 12237
= 12228 1
* 17 10525
* 1 12240
* 5 11198
= 12242 59
= 11198 1
* 10525 17
spec 11978 17 11979
* 69 17
= 11204 10998
refl 12247
law 12249
subst 12248 69 10525 12113 12250
= 1 11204
* 479 1
* 112 70
= 12253 12254
spec 10761 5 10762
spec 12255 17 12256
subst 12252 12247 12240 12257 12250
subst 12244 12247 12245 12251 12258
subst 12244 12245 11838 12246 12259
refl 12241
law 12261
subst 12243 12240 11838 12260 12262
* 11840 10525
spec 11956 10525 11957
* 70 10525
* 148 10503
= 12267 10504
refl 12266
law 12269
subst 12268 70 11840 11964 12270
= 1 12267
spec 11939 10525 11969
subst 12272 12266 12226 12273 12270
subst 12239 12266 12264 12271 12274
subst 12239 12264 12241 12265 12275
subst 12239 12241 11839 12263 12276
refl 12227
law 12278
subst 12238 12226 11839 12277 12279
subst 12230 12231 11855 12236 12280
+ 12212 1
* 112 12282
+ 12228 425
= 12283 12284
spec 10728 12208 10729
spec 12285 5 12286
subst 12225 12227 11855 12281 12287
refl 12222
law 12289
subst 12224 12217 11855 12288 12290
+ 1 12219
= 12220 12292
refl 12218
law 12294
subst 12293 70 11840 11964 12295
subst 12221 12222 11861 12291 12296
spec 10728 1 10729
spec 9880 12209 12298
subst 12216 12218 11861 12297 12299
subst 12216 11861 11842 11878 12300
= 11834 425
= 11833 1
+ 12209 1
+ 12213 5
= 12305 1
+ 12208 13
+ 12212 8
+ 5 12282
= 12308 12309
* 17 10528
+ 12311 8
+ 12311 1
+ 5 12313
= 12312 12314
all 12315
spec 34 12208 1608
spec 12316 1 12317
spec 12310 5 12318
+ 12208 8
+ 12212 18
= 12321 12282
refl 12320
law 12323
subst 12322 8 13 10078 12324
+ 12213 1
+ 12212 25
= 12326 12327
+ 12311 5
+ 12329 1
= 12330 12312
all 12331
spec 23 12208 1608
spec 12332 5 12333
spec 12328 1 12334
subst 12306 12320 12307 12325 12335
subst 12306 12307 12210 12319 12336
= 11833 13
= 11832 1
* 5 11849
* 17 11852
= 12341 1
+ 5 12208
spec 9202 12208 9203
* 5 11840
+ 9864 12345
* 17 10501
+ 9867 12347
= 12348 1
+ 5 12345
+ 17 12347
= 12351 25
= 12347 1
* 64 17
spec 10831 17 10832
* 59 17
* 69 112
= 12357 10998
refl 12356
law 12359
subst 12358 59 64 11932 12360
= 1 12357
spec 84 17 11942
subst 12362 12356 12345 12363 12360
subst 12353 12356 12354 12361 12364
subst 12353 12354 12208 12355 12365
refl 12350
law 12367
subst 12352 12345 12208 12366 12368
+ 1 12347
= 12348 12370
refl 12346
law 12372
subst 12371 9864 5 9890 12373
subst 12349 12350 12343 12369 12374
spec 9897 11840 9898
subst 12342 12346 12343 12375 12376
subst 12342 12343 12209 12344 12377
= 11832 70
refl 533
law 12380
subst 12379 532 11849 12083 12381
subst 12339 12340 12209 12378 12382
refl 534
law 12384
subst 12338 533 12209 12383 12385
subst 12303 12304 12210 12337 12386
refl 535
law 12388
subst 12302 534 12210 12387 12389
subst 12207 12211 11842 12301 12390
refl 536
law 12392
subst 12206 535 11842 12391 12393
subst 11836 12188 12125 12205 12394
subst 11836 12125 11843 12187 12395
subst 11836 11843 538 12124 12396
gen 12397
gen 12398
gen 12399
mp 542 11830 12400
intro 12401
* 3966 5
* 5440 1
s 12404
= 12403 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
all 12410
imp 12411 89
= 58 268
imp 12413 89
all 12414
spec 7897 193 1608
spec 335 1 1608
mp 335 12416 12417
= 113 127
imp 12419 89
all 12420
imp 12421 89
imp 750 186
imp 7724 12423
spec 11484 17 11485
spec 12424 112 12425
+ 193 5
= 12427 17
spec 551 5 1608
+ 6 17
= 12430 1
+ 51 13
+ 168 5
= 1 12433
= 12433 1
+ 1655 5
= 12436 1
+ 51 18
= 12438 216
refl 11341
law 12440
subst 12439 8 13 10078 12441
+ 1655 1
+ 51 25
= 12443 12444
spec 11887 5 11888
spec 12445 1 12446
subst 12437 11341 12432 12442 12447
= 12433 13
= 168 1
+ 5 51
spec 9202 51 9203
= 1 1652
= 1652 1
+ 5 0
s 12455
= 1664 193
add0 5
law 12458
refl 12456
law 12460
subst 12457 12455 5 12459 12461
addS 5 0
law 12463
subst 12454 12456 6 12462 12464
refl 12451
law 12466
subst 12453 12451 6 12465 12467
subst 12450 12451 10032 12452 12468
refl 7
law 12470
subst 12449 6 10032 12469 12471
subst 12435 11885 12432 12448 12472
subst 12434 7 12432 12473 12471
+ 216 5
spec 11887 1 11888
spec 11886 5 12476
= 12430 42
= 6 1
+ 1 51
spec 15 1 1608
spec 14 51 12481
= 1 12451
= 12451 1
+ 1 0
s 12485
= 12456 193
add0 1
law 12488
refl 12486
law 12490
subst 12487 12485 1 12489 12491
addS 1 0
law 12493
subst 12484 12486 193 12492 12494
refl 12480
law 12496
subst 12483 12480 193 12495 12497
subst 12479 12480 216 12482 12498
refl 12427
law 12500
subst 12478 193 216 12499 12501
subst 12431 12475 12432 12477 12502
subst 12431 12432 7 12474 12503
subst 12431 7 17 1608 12504
mp 12428 12429 12505
intro 12506
mp 553 12426 12507
mp 12422 12508 1608
mp 9224 12418 12509
* 4049 5
s 11753
= 12511 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
* 3966 1
* 3965 3965
* 3965 12521
s 12522
= 12520 12523
imp 12524 89
all 12525
= 216 3965
imp 12527 89
all 12528
imp 12529 89
spec 477 510 1608
= 216 683
imp 12532 89
all 12533
imp 12534 89
imp 220 12535
imp 9395 12536
spec 423 168 1608
spec 12537 268 12538
mp 9391 12539 9426
mp 7944 12540 1608
mp 12530 12531 12541
* 4104 5
s 11738
= 12543 12544
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
all 12549
imp 12550 89
* 676 17
* 676 4048
* 12552 12553
+ 12554 5
* 4049 12555
= 12556 12512
imp 12557 89
all 12558
imp 12559 89
* 255 3965
* 1622 12561
+ 12562 1
spec 12549 12563 1608
* 3966 12563
* 5440 12562
s 12566
= 12565 12567
spec 12558 12562 1608
= 12556 1
* 3966 12562
+ 12571 12520
* 4049 12554
+ 12573 12511
= 12574 1
+ 12571 12523
* 4048 4048
* 4048 12577
s 12578
+ 12573 12579
= 12580 1
* 628 12562
s 12582
+ 12571 12583
* 6036 12554
s 12585
+ 12573 12586
= 12587 1
+ 3966 628
* 12589 12562
s 12590
+ 4049 6036
* 12592 12554
s 12593
* 1 12554
s 12595
= 12594 12596
= 1 5492
= 5492 1
+ 255 168
* 12600 627
s 12601
+ 676 255
* 12603 634
s 12604
= 12605 1
+ 3965 628
s 12607
= 1 12592
+ 4049 1
+ 4048 1
s 12611
= 12610 12612
spec 11 3965 1608
spec 12613 628 12614
refl 12589
law 12616
subst 12609 12589 12608 12615 12617
= 12605 193
* 12603 1
+ 686 364
= 12620 12621
+ 678 5
* 12623 1
+ 8647 59
= 12624 12625
all 12626
spec 80 255 1608
spec 12627 168 12628
spec 12622 627 12629
refl 12602
law 12631
subst 12619 12601 12607 12630 12632
subst 12606 12608 12589 12618 12633
* 1 634
s 12635
= 5492 12636
+ 255 17
s 12638
= 1 12603
addS 255 17
law 12641
refl 12600
law 12643
subst 12640 12600 12639 12642 12644
+ 676 112
= 1 12646
refl 12638
law 12648
subst 12647 12638 127 1608 12649
subst 2180 127 12638 12650 2182
subst 10044 12639 12600 12645 12651
refl 5440
law 12653
subst 12637 676 12600 12652 12654
subst 12599 12602 12589 12634 12655
subst 12598 5440 12589 12656 12654
refl 12591
law 12658
subst 12597 12589 5440 12657 12659
+ 12571 12582
s 12661
+ 12573 12585
s 12663
= 12664 193
= 1 12593
* 12592 1
* 4049 1
* 6036 1
+ 12668 12669
= 12667 12670
+ 4104 5
* 12672 1
* 4104 1
+ 12674 59
= 12673 12675
all 12676
spec 80 3966 1608
spec 12677 628 12678
spec 12671 12562 12679
refl 12590
law 12681
subst 12666 12590 12661 12680 12682
refl 12662
law 12684
subst 12665 12661 12590 12683 12685
addS 12571 12582
law 12687
subst 12588 12662 12591 12686 12688
subst 12588 12591 12567 12660 12689
+ 12573 193
= 12580 12691
= 1 12585
= 12585 1
* 168 1622
* 627 12561
* 12695 12696
* 634 12553
* 1 12698
= 12699 12578
* 255 12552
= 1 12701
= 12701 1
* 168 5
* 255 12704
* 255 17
* 676 12706
= 12707 686
refl 12705
law 12709
subst 12708 12704 627 1608 12710
+ 12212 10501
+ 10525 12712
+ 5 12713
= 1 12707
= 12707 1
+ 5 10525
* 1772 12717
* 10013 10508
= 12719 1
+ 12717 12712
+ 10508 1
+ 17 11904
= 12722 12723
spec 9771 10525 9772
spec 12724 12712 12725
* 51 12717
* 112 12717
+ 12727 12728
* 51 10508
* 127 10508
+ 12730 12731
= 12732 1
+ 12717 12728
+ 10508 12731
= 12735 12722
= 12731 1
+ 10501 12212
+ 1 10526
= 11872 12739
spec 15 10501 1608
spec 12740 12212 12741
* 112 10525
+ 148 12743
* 127 10503
+ 146 12745
= 12746 1
+ 10501 12743
+ 10526 12745
= 12749 11872
= 12745 1
* 5 479
* 17 10496
= 12753 70
refl 12752
law 12755
subst 12754 479 10503 10903 12756
* 10501 17
* 10526 1
* 17 10372
= 12759 12760
spec 11940 112 11941
spec 12761 17 12762
* 148 17
* 146 112
= 12765 10998
refl 12764
law 12767
subst 12766 148 10501 11239 12768
= 1 12765
* 146 1
* 127 70
= 12771 12772
spec 11214 5 11215
spec 12773 17 12774
subst 12770 12764 12743 12775 12768
subst 12751 12764 12758 12769 12776
subst 12751 12758 12752 12763 12777
subst 12751 12752 12212 12757 12778
refl 12748
law 12780
subst 12750 12743 12212 12779 12781
+ 1 12745
= 12746 12783
refl 12744
law 12785
subst 12784 148 10501 11239 12786
subst 12747 12748 12738 12782 12787
* 127 25
+ 146 10372
= 12789 12790
* 268 8
+ 10374 10029
= 12792 12793
all 12794
spec 74 112 1608
spec 12795 5 12796
spec 12791 10525 12797
subst 12737 12744 12738 12788 12798
subst 12737 12738 12712 12742 12799
refl 12734
law 12801
subst 12736 12728 12712 12800 12802
+ 1 12731
= 12732 12804
= 12730 1
* 51 10525
+ 223 12807
+ 4734 11285
= 12809 1
+ 5 12807
+ 17 11285
= 12812 25
spec 56 10525 1608
refl 12811
law 12815
subst 12813 12807 10525 12814 12816
+ 1 11285
= 12809 12818
refl 12808
law 12820
subst 12819 223 5 11299 12821
subst 12810 12811 12717 12817 12822
spec 11306 10525 11312
subst 12806 12808 12717 12823 12824
refl 12729
law 12826
subst 12805 12727 12717 12825 12827
subst 12733 12734 12721 12803 12828
spec 11407 12717 11408
subst 12720 12729 12721 12829 12830
subst 12720 12721 12714 12726 12831
* 1772 12704
* 10013 12706
= 12834 11405
= 12706 1
* 1655 5
* 1772 17
= 12838 1
+ 223 69
+ 4734 479
= 12841 1
+ 5 69
+ 17 479
= 12844 25
refl 12843
law 12846
subst 12845 69 10525 12113 12847
= 12841 12237
refl 12840
law 12850
subst 12849 223 5 11299 12851
subst 12842 12843 12717 12848 12852
= 11386 11389
spec 10036 17 10037
spec 12854 5 12855
subst 12839 12840 12717 12853 12856
= 12706 11840
refl 12704
law 12859
subst 12858 168 1655 1679 12860
subst 12836 12837 12717 12857 12861
refl 12833
law 12863
subst 12835 12704 12717 12862 12864
* 1 12706
= 12707 12866
subst 12867 255 1772 1804 12710
subst 12716 12833 12718 12865 12868
subst 12716 12718 12714 12832 12869
subst 12715 12705 12714 12870 12710
+ 5 10501
* 1655 12872
+ 17 10526
* 1772 12874
= 12875 1
+ 10525 12212
+ 12872 12877
+ 10503 12311
+ 12874 12879
= 12880 1
+ 10501 12877
+ 5 12882
+ 10526 12879
+ 17 12884
= 12885 25
= 12884 1
+ 10525 12738
+ 10526 12311
+ 10503 12889
= 12890 11904
refl 12888
law 12892
subst 12891 12738 12712 12742 12893
+ 10526 11904
+ 10503 11872
= 12895 12896
+ 10641 8
+ 10641 1
+ 5 12899
= 12898 12900
all 12901
spec 34 10501 1608
spec 12902 10525 12903
spec 12897 12212 12904
subst 12887 12888 12713 12894 12905
refl 12883
law 12907
subst 12886 12882 12713 12906 12908
+ 12874 1
+ 17 11872
= 12910 12911
spec 9771 10501 9772
spec 12912 12877 12913
subst 12881 12883 12714 12909 12914
* 51 12872
* 17 12872
+ 12916 12917
* 51 12874
* 112 12874
+ 12919 12920
= 12921 1
+ 12872 12917
+ 12874 12920
= 12924 12910
= 12920 1
+ 69 12347
* 112 10526
+ 479 12928
= 12929 1
+ 10525 12347
+ 10503 12928
= 12932 11904
= 12928 1
* 10525 112
spec 11978 112 11979
* 479 127
= 12937 10364
refl 12357
law 12939
subst 12938 69 10525 12113 12940
= 1 12937
spec 12255 112 12256
subst 12942 12357 12347 12943 12940
subst 12934 12357 12935 12941 12944
subst 12934 12935 12212 12936 12945
refl 12931
law 12947
subst 12933 12347 12212 12946 12948
+ 1 12928
= 12929 12950
refl 12927
law 12952
subst 12951 69 10525 12113 12953
subst 12930 12931 12877 12949 12954
* 112 25
+ 479 425
= 12956 12957
spec 10728 5 10729
spec 12958 10501 12959
subst 12926 12927 12877 12955 12960
refl 12923
law 12962
subst 12925 12917 12877 12961 12963
+ 1 12920
= 12921 12965
= 12919 1
+ 223 12015
* 51 10526
+ 4734 12969
= 12970 1
+ 5 12015
+ 17 12969
= 12973 25
spec 56 10501 1608
refl 12972
law 12976
subst 12974 12015 10501 12975 12977
+ 1 12969
= 12970 12979
refl 12968
law 12981
subst 12980 223 5 11299 12982
subst 12971 12972 12872 12978 12983
spec 11306 10501 11312
subst 12967 12968 12872 12984 12985
refl 12918
law 12987
subst 12966 12916 12872 12986 12988
subst 12922 12923 12878 12964 12989
spec 12854 12872 12855
subst 12876 12918 12878 12990 12991
subst 12876 12878 12714 12915 12992
* 1655 1622
* 1772 12552
= 12995 11386
= 12552 1
* 1772 5
* 10013 17
= 12999 1
+ 223 148
+ 4734 146
= 13002 1
+ 5 148
+ 17 146
= 13005 25
refl 13004
law 13007
subst 13006 148 10501 11239 13008
+ 1 146
= 13002 13010
refl 13001
law 13012
subst 13011 223 5 11299 13013
subst 13003 13004 12872 13009 13014
spec 11407 5 11408
subst 13000 13001 12872 13015 13016
= 12552 11840
refl 1622
law 13019
subst 13018 255 1772 1804 13020
subst 12997 12998 12872 13017 13021
refl 12994
law 13023
subst 12996 1622 12872 13022 13024
* 1 12552
= 12701 13026
refl 12695
law 13028
subst 13027 168 1655 1679 13029
subst 12703 12994 12873 13025 13030
subst 12703 12873 12714 12993 13031
subst 12703 12714 12705 12871 13032
subst 12703 12705 3965 12711 13033
subst 12702 12695 3965 13034 13029
* 4048 1
= 13036 12578
= 1 12698
= 12698 1
* 627 255
* 13040 3965
* 634 676
* 13042 4048
* 1 4048
= 13043 13044
* 634 1
= 13046 12635
spec 66 627 1608
spec 13047 255 13048
refl 13041
law 13050
subst 13045 13040 3965 13049 13051
= 1 13043
* 13042 1
* 634 686
= 13054 13055
* 805 5
* 13057 1
* 805 59
= 13058 13059
all 13060
spec 86 627 1608
spec 13061 255 13062
spec 13056 3965 13063
subst 13053 13041 12696 13064 13051
subst 13039 13041 12521 13052 13065
refl 12696
law 13067
subst 13038 12696 12521 13066 13068
refl 12522
law 13070
subst 13037 12521 12696 13069 13071
subst 12700 3965 12695 13035 13072
* 12552 1
* 6036 13074
* 12701 13046
= 13075 13076
* 6055 59
* 805 1
* 683 13079
= 13078 13080
all 13081
* 3744 59
* 921 70
= 13083 13084
all 13085
all 13086
spec 485 168 1608
spec 13087 627 13088
spec 13082 1622 13089
spec 13077 12561 13090
subst 12694 12697 12522 13073 13091
refl 12582
law 13093
subst 12693 12582 12522 13092 13094
refl 12576
law 13096
subst 12692 12522 12582 13095 13097
subst 12581 12584 12567 12690 13098
+ 12573 1
= 12574 13100
refl 12572
law 13102
subst 13101 12520 12523 1608 13103
subst 12575 12576 12567 13099 13104
+ 12554 1
* 4049 13106
+ 12573 12668
= 13107 13108
* 4104 8
+ 12543 12674
= 13110 13111
all 13112
spec 74 3966 1608
spec 13113 12562 13114
spec 13109 1 13115
subst 12570 12572 12567 13105 13116
mp 12568 12569 13117
intro 13118
mp 12560 12564 13119
intro 13120
mp 12551 1608 13121
intro 13122
gen 13123
mp 12526 12542 13124
intro 13125
dne 13126
mp 12519 1608 13127
intro 13128
gen 13129
mp 12415 12510 13130
intro 13131
dne 13132
mp 12412 1608 13133
intro 13134
gen 13135
mp 508 1608 13136
intro 13137
dne 13138
intro 13139
intro 13140
intro 13141
intro 13142
gen 13143
gen 13144
gen 13145
gen 13146
mp 531 12402 13147
intro 13148
* 10496 69
= 13150 1
* 112 83
* 112 69
* 127 13153
= 13154 1
* 112 10830
* 146 148
= 1 13157
spec 12773 70 12774
refl 481
law 13160
subst 13158 481 13156 13159 13161
= 13154 10372
= 13153 1
* 17 148
= 1 13165
= 13165 1
= 13165 70
refl 10830
law 13169
subst 13168 70 11840 11964 13170
subst 13167 12345 12208 12366 13171
subst 13166 10830 12208 13172 13170
* 17 64
= 12743 1
* 1 69
= 12752 59
refl 13176
law 13178
subst 13177 69 10525 12113 13179
* 11840 5
spec 11956 5 11957
* 70 5
= 12764 11840
refl 13183
law 13185
subst 13184 70 11840 11964 13186
= 1 12764
spec 11939 5 11969
subst 13188 13183 13174 13189 13186
subst 13175 13183 13181 13187 13190
subst 13175 13181 13176 13182 13191
subst 13175 13176 12208 13180 13192
= 13153 425
refl 83
law 13195
subst 13194 59 64 11932 13196
subst 13164 13174 12208 13193 13197
subst 13164 12208 10830 13173 13198
refl 13152
law 13200
subst 13163 83 10830 13199 13201
subst 13155 13156 481 13162 13202
spec 11213 59 11216
subst 13151 13152 481 13203 13204
gen 13205
gen 13206
gen 13207
gen 13208
mp 486 13149 13209
intro 13210
spec 221 1 1608
mp 220 13212 1608
* 168 1
* 17 11837
s 13215
= 13214 13216
imp 13217 89
all 13218
imp 13219 89
s 59
* 6 13221
= 13222 472
spec 13218 13221 1608
s 64
* 193 13225
* 1 1
* 1 13227
s 13228
= 13226 13229
subst 2401 5 193 1608 2433
* 6 5
s 13232
* 2179 13233
= 13234 1
+ 13227 13228
+ 13227 13236
+ 13227 13237
+ 1 13238
+ 1 13239
+ 1 13240
+ 51 13241
+ 51 13242
* 193 193
* 193 13244
s 13245
* 6 6
* 6 13247
s 13248
= 1 13249
= 13249 1
+ 13242 51
+ 470 471
+ 470 13253
+ 470 13254
+ 5 13255
+ 5 13256
+ 5 13257
+ 51 13258
+ 13259 51
= 13260 1
+ 13241 51
+ 51 13262
+ 13258 51
+ 51 13264
= 13265 216
= 13264 1
+ 51 13240
+ 1 13268
spec 11342 13240 11344
+ 13240 51
+ 1 13271
+ 13257 51
+ 5 13273
= 13274 8
= 13273 1
+ 51 13239
+ 1 13277
spec 11342 13239 11344
+ 13239 51
+ 1 13280
+ 13256 51
+ 5 13282
= 13283 8
= 13282 1
+ 51 13238
+ 1 13286
spec 11342 13238 11344
+ 13238 51
+ 1 13289
+ 13255 51
+ 5 13291
= 13292 8
= 13291 1
+ 51 13237
+ 13227 13295
+ 470 216
+ 470 1
+ 51 13298
= 13297 13299
+ 11837 8
+ 11837 1
+ 5 13302
= 13301 13303
all 13304
spec 34 13227 1608
spec 13305 51 13306
spec 13300 13237 13307
+ 13237 51
+ 13227 13309
+ 13254 51
+ 470 13311
= 13312 13298
= 13311 1
+ 51 13236
+ 13227 13315
spec 13300 13236 13307
+ 13236 51
+ 13227 13318
+ 13253 51
+ 470 13320
= 13321 13298
= 13320 1
+ 51 13228
+ 13227 13324
spec 13300 13228 13307
+ 13228 51
+ 13227 13327
+ 471 51
+ 470 13329
= 13330 13298
+ 471 1
+ 1 471
= 13332 13333
spec 15 13228 1608
spec 13334 51 13335
refl 13328
law 13337
subst 13331 13327 13324 13336 13338
+ 13253 1
+ 470 13332
= 13340 13341
+ 11837 5
+ 13343 1
= 13344 13301
all 13345
spec 23 13227 1608
spec 13346 13228 13347
spec 13342 51 13348
subst 13323 13328 13325 13339 13349
subst 13323 13325 13315 13326 13350
refl 13319
law 13352
subst 13322 13318 13315 13351 13353
+ 13254 1
+ 470 13340
= 13355 13356
spec 13346 13236 13347
spec 13357 51 13358
subst 13314 13319 13316 13354 13359
subst 13314 13316 13295 13317 13360
refl 13310
law 13362
subst 13313 13309 13295 13361 13363
+ 13255 1
+ 470 13355
= 13365 13366
spec 13346 13237 13347
spec 13367 51 13368
subst 13294 13310 13296 13364 13369
subst 13294 13296 13286 13308 13370
refl 13290
law 13372
subst 13293 13289 13286 13371 13373
+ 13256 1
+ 5 13365
= 13375 13376
spec 22 13238 9814
spec 13377 51 13378
subst 13285 13290 13287 13374 13379
subst 13285 13287 13277 13288 13380
refl 13281
law 13382
subst 13284 13280 13277 13381 13383
+ 13257 1
+ 5 13375
= 13385 13386
spec 22 13239 9814
spec 13387 51 13388
subst 13276 13281 13278 13384 13389
subst 13276 13278 13268 13279 13390
refl 13272
law 13392
subst 13275 13271 13268 13391 13393
+ 13258 1
+ 5 13385
= 13395 13396
spec 22 13240 9814
spec 13397 51 13398
subst 13267 13272 13269 13394 13399
subst 13267 13269 13242 13270 13400
refl 13263
law 13402
subst 13266 13262 13242 13401 13403
+ 13259 1
+ 51 13395
= 13405 13406
spec 11887 13241 11888
spec 13407 51 13408
subst 13261 13263 13243 13404 13409
s 13242
= 1 13260
+ 13242 0
s 13413
+ 13259 0
s 13415
= 13416 193
add0 13242
law 13418
refl 13414
law 13420
subst 13417 13413 13242 13419 13421
addS 13242 0
law 13423
subst 13261 13414 13411 13422 13424
refl 13252
law 13426
subst 13412 13252 13411 13425 13427
= 13249 193
= 13248 1
+ 1 13227
+ 1 13431
+ 51 13432
* 216 13433
+ 5 470
+ 5 13435
+ 51 13436
* 10032 13437
= 13438 1
+ 1 13237
+ 13433 13440
+ 5 13254
+ 13437 13442
= 13443 1
+ 13432 13440
+ 51 13445
+ 13436 13442
+ 51 13447
= 13448 216
= 13447 1
+ 13431 13440
+ 1 13451
+ 13435 13442
+ 5 13453
= 13454 8
= 13453 1
+ 13227 13440
+ 1 13457
+ 470 13442
+ 5 13459
= 13460 8
+ 470 8
+ 5 13298
= 13462 13463
spec 13305 1 13306
spec 13464 13237 13465
refl 13458
law 13467
subst 13461 13457 13239 13466 13468
+ 13435 1
= 13470 13463
spec 22 13227 9814
spec 13471 13440 13472
subst 13456 13458 13240 13469 13473
refl 13452
law 13475
subst 13455 13451 13240 13474 13476
+ 13436 1
+ 5 13470
= 13478 13479
spec 22 13431 9814
spec 13480 13440 13481
subst 13450 13452 13241 13477 13482
refl 13446
law 13484
subst 13449 13445 13241 13483 13485
+ 13437 1
+ 51 13478
= 13487 13488
spec 11887 13432 11888
spec 13489 13440 13490
subst 13444 13446 13242 13486 13491
* 51 13433
* 1 13433
+ 13493 13494
* 51 13437
* 5 13437
+ 13496 13497
= 13498 1
+ 13433 13494
+ 13437 13497
= 13501 13487
= 13497 1
* 1 13432
+ 52 13504
* 5 13436
+ 9864 13506
= 13507 1
+ 1 13504
+ 5 13506
= 13510 8
= 13506 1
* 1 13431
+ 13227 13513
* 5 13435
+ 470 13515
= 13516 13298
* 5 8
+ 470 59
= 13518 13519
spec 73 1 9918
spec 13520 13227 13521
refl 13514
law 13523
subst 13517 13513 13236 13522 13524
spec 13520 13431 13521
subst 13512 13514 13237 13525 13526
refl 13509
law 13528
subst 13511 13504 13237 13527 13529
+ 1 13506
= 13507 13531
refl 13505
law 13533
subst 13532 52 1 9926 13534
subst 13508 13509 13440 13530 13535
spec 9933 13432 9934
subst 13503 13505 13440 13536 13537
refl 13500
law 13539
subst 13502 13494 13440 13538 13540
+ 1 13497
= 13498 13542
= 13496 1
* 51 13432
+ 12012 13545
* 51 13436
+ 12012 13547
= 13548 1
+ 51 13545
+ 51 13547
= 13551 216
= 13547 1
* 51 13431
+ 55 13554
* 51 13435
+ 223 13556
= 13557 1
+ 1 13554
+ 5 13556
= 13560 8
= 13556 1
* 51 13227
+ 55 13563
* 51 470
+ 223 13565
= 13566 1
+ 1 13563
+ 5 13565
= 13569 8
spec 56 13227 1608
refl 13568
law 13572
subst 13570 13563 13227 13571 13573
+ 1 13565
= 13566 13575
refl 13564
law 13577
subst 13576 55 1 10431 13578
subst 13567 13568 13431 13574 13579
spec 11310 1 11311
spec 11309 13227 13581
subst 13562 13564 13431 13580 13582
refl 13559
law 13584
subst 13561 13554 13431 13583 13585
+ 1 13556
= 13557 13587
refl 13555
law 13589
subst 13588 55 1 10431 13590
subst 13558 13559 13432 13586 13591
spec 11309 13431 13581
subst 13553 13555 13432 13592 13593
refl 13550
law 13595
subst 13552 13545 13432 13594 13596
+ 1 13547
= 13548 13598
refl 13546
law 13600
subst 13599 12012 51 12027 13601
subst 13549 13550 13433 13597 13602
spec 12034 13432 12035
subst 13544 13546 13433 13603 13604
refl 13495
law 13606
subst 13543 13493 13433 13605 13607
subst 13499 13500 13441 13541 13608
spec 10036 1 10037
spec 10035 13433 13610
subst 13439 13495 13441 13609 13611
subst 13439 13441 13242 13492 13612
* 216 13244
* 10032 13247
= 13615 10033
= 13247 1
* 216 216
* 10032 10032
= 13619 1
+ 216 13431
spec 11886 13431 12476
* 1 216
+ 12032 13623
* 51 10032
* 5 10032
+ 13625 13626
= 13627 1
+ 216 13623
+ 10032 13626
= 13630 11885
= 13626 1
+ 52 13227
+ 9864 470
+ 1 470
= 13634 13635
refl 13633
law 13637
subst 13636 52 1 9926 13638
spec 9933 1 9934
subst 13632 13633 13431 13639 13640
refl 13629
law 13642
subst 13631 13623 13431 13641 13643
+ 1 13626
= 13627 13645
= 13625 1
+ 12012 223
= 13648 1
+ 51 55
+ 51 223
= 13651 216
refl 13650
law 13653
subst 13652 55 1 10431 13654
+ 1 223
= 13648 13656
refl 12033
law 13658
subst 13657 12012 51 12027 13659
subst 13649 13650 216 13655 13660
spec 12034 1 12035
subst 13647 12033 216 13661 13662
refl 13624
law 13664
subst 13646 12032 216 13663 13665
subst 13628 13629 13621 13644 13666
spec 10035 216 13610
subst 13620 13624 13621 13667 13668
subst 13620 13621 13433 13622 13669
* 216 193
* 10032 6
= 13672 10033
refl 13671
law 13674
subst 13673 193 216 12499 13675
* 1 6
= 13247 13677
refl 13244
law 13679
subst 13678 193 216 12499 13680
subst 13617 13671 13618 13676 13681
subst 13617 13618 13433 13670 13682
refl 13614
law 13684
subst 13616 13244 13433 13683 13685
* 1 13247
= 13248 13687
refl 13245
law 13689
subst 13688 193 216 12499 13690
subst 13430 13614 13434 13686 13691
subst 13430 13434 13242 13613 13692
refl 13246
law 13694
subst 13429 13245 13242 13693 13695
subst 13251 13411 13252 13428 13696
subst 13251 13252 13243 13410 13697
subst 13250 13246 13243 13698 13695
+ 51 216
+ 51 13431
* 13700 13701
+ 51 10032
+ 51 13435
* 13703 13704
= 13705 1
+ 1 13440
+ 51 13707
+ 13701 13708
+ 5 13442
+ 51 13710
+ 13704 13711
= 13712 1
+ 13431 13708
+ 51 13714
+ 13435 13711
+ 51 13716
= 13717 216
= 13716 1
+ 13227 13708
+ 1 13720
+ 470 13711
+ 5 13722
= 13723 8
= 13722 1
+ 13227 13707
+ 51 13726
+ 470 13710
+ 51 13728
= 13729 216
= 13728 1
spec 13464 13440 13465
subst 13731 13458 13240 13469 13732
refl 13727
law 13734
subst 13730 13726 13240 13733 13735
spec 13300 13707 13307
subst 13725 13727 13268 13736 13737
refl 13721
law 13739
subst 13724 13720 13268 13738 13740
spec 13471 13708 13472
subst 13719 13721 13269 13741 13742
subst 13719 13269 13242 13270 13743
refl 13715
law 13745
subst 13718 13714 13242 13744 13746
+ 13704 1
+ 51 13470
= 13748 13749
spec 11887 13431 11888
spec 13750 13708 13751
subst 13713 13715 13243 13747 13752
* 51 13701
* 216 13701
+ 13754 13755
* 51 13704
* 10032 13704
+ 13757 13758
= 13759 1
+ 13701 13755
+ 13704 13758
= 13762 13748
= 13758 1
+ 1 13236
+ 13701 13765
+ 5 13253
+ 13704 13767
= 13768 1
+ 13431 13765
+ 51 13770
+ 13435 13767
+ 51 13772
= 13773 216
= 13772 1
+ 13227 13765
+ 1 13776
+ 470 13767
+ 5 13778
= 13779 8
spec 13464 13236 13465
refl 13777
law 13782
subst 13780 13776 13440 13781 13783
spec 13471 13765 13472
subst 13775 13777 13707 13784 13785
refl 13771
law 13787
subst 13774 13770 13707 13786 13788
spec 13750 13765 13751
subst 13769 13771 13708 13789 13790
* 1 13701
+ 13754 13792
* 5 13704
+ 13757 13794
= 13795 1
+ 13701 13792
+ 13704 13794
= 13798 13748
= 13794 1
+ 52 13513
+ 9864 13515
= 13802 1
+ 1 13513
+ 5 13515
= 13805 8
refl 13804
law 13807
subst 13806 13513 13236 13522 13808
+ 1 13515
= 13802 13810
refl 13801
law 13812
subst 13811 52 1 9926 13813
subst 13803 13804 13765 13809 13814
spec 9933 13431 9934
subst 13800 13801 13765 13815 13816
refl 13797
law 13818
subst 13799 13792 13765 13817 13819
+ 1 13794
= 13795 13821
= 13757 1
+ 12012 13554
+ 12012 13556
= 13825 1
+ 51 13554
+ 51 13556
= 13828 216
refl 13827
law 13830
subst 13829 13554 13431 13583 13831
= 13825 13587
refl 13824
law 13834
subst 13833 12012 51 12027 13835
subst 13826 13827 13701 13832 13836
spec 12034 13431 12035
subst 13823 13824 13701 13837 13838
refl 13793
law 13840
subst 13822 13754 13701 13839 13841
subst 13796 13797 13766 13820 13842
spec 10035 13701 13610
subst 13764 13793 13766 13843 13844
subst 13764 13766 13708 13791 13845
refl 13761
law 13847
subst 13763 13755 13708 13846 13848
+ 1 13758
= 13759 13850
refl 13756
law 13852
subst 13851 13754 13701 13839 13853
subst 13760 13761 13709 13849 13854
* 13703 1
+ 55 10033
= 13856 13857
spec 10036 216 10037
spec 13858 13701 13859
subst 13706 13756 13709 13855 13860
subst 13706 13709 13243 13753 13861
* 193 1
s 13863
* 13700 13864
* 13703 13233
= 13866 13856
= 13233 1
+ 13431 51
+ 13435 51
= 13870 1
+ 51 13227
+ 1 13872
spec 11342 13227 11344
+ 13227 51
+ 1 13875
+ 470 51
+ 5 13877
= 13878 8
= 13298 13635
spec 15 13227 1608
spec 13880 51 13881
refl 13876
law 13883
subst 13879 13875 13872 13882 13884
spec 13471 51 13472
subst 13871 13876 13873 13885 13886
subst 13871 13873 13701 13874 13887
s 13431
= 1 13870
+ 13431 0
s 13891
+ 13435 0
s 13893
= 13894 193
add0 13431
law 13896
refl 13892
law 13898
subst 13895 13891 13431 13897 13899
addS 13431 0
law 13901
subst 13871 13892 13889 13900 13902
refl 13869
law 13904
subst 13890 13869 13889 13903 13905
= 13233 193
= 13232 1
* 216 1
* 10032 5
= 13910 1
+ 55 13227
+ 223 470
= 13913 13635
refl 13912
law 13915
subst 13914 55 1 10431 13916
spec 10035 1 13610
subst 13911 13912 13431 13917 13918
= 13232 64
refl 13863
law 13921
subst 13920 193 216 12499 13922
subst 13908 13909 13431 13919 13923
refl 13864
law 13925
subst 13907 13863 13431 13924 13926
subst 13868 13889 13869 13906 13927
subst 13868 13869 13701 13888 13928
refl 13865
law 13930
subst 13867 13864 13701 13929 13931
* 1 13233
= 13234 13933
s 193
= 2179 1
+ 216 51
+ 10032 51
= 13938 1
+ 51 12480
+ 51 12451
= 13941 216
refl 13940
law 13943
subst 13942 12480 216 12482 13944
spec 11886 51 12476
subst 13939 13940 13700 13945 13946
s 216
= 1 13938
+ 216 0
s 13950
+ 10032 0
s 13952
= 13953 193
add0 216
law 13955
refl 13951
law 13957
subst 13954 13950 216 13956 13958
addS 216 0
law 13960
subst 13939 13951 13948 13959 13961
refl 13937
law 13963
subst 13949 13937 13948 13962 13964
= 2179 193
refl 13935
law 13967
subst 13966 193 216 12499 13968
subst 13936 13948 13937 13965 13969
subst 13936 13937 13700 13947 13970
* 13935 13864
refl 13972
law 13973
subst 13934 13935 13700 13971 13974
subst 13235 13865 13702 13932 13975
subst 13235 13702 13243 13862 13976
subst 13235 13243 13246 13699 13977
subst 13230 193 5 13231 13978
mp 13223 13224 13979
intro 13980
mp 13220 1608 13981
intro 13982
gen 13983
mp 196 13213 13984
intro 13985
dne 13986
intro 13987
gen 13988
mp 478 13211 13989
intro 13990
= 8 255
imp 13992 89
all 13993
imp 13994 89
imp 13995 455
imp 220 13996
all 13997
imp 13998 459
imp 13999 89
imp 14000 89
imp 220 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 467 14006
all 14007
= 8 0
imp 14009 89
all 14010
imp 14011 89
imp 14012 455
imp 220 14013
all 14014
imp 14015 200
imp 14016 89
imp 14017 89
imp 220 14018
imp 14019 89
imp 14020 89
all 14021
imp 14022 89
ind 467
= 59 168
imp 14025 89
all 14026
imp 14027 89
imp 14012 14028
imp 220 14029
all 14030
imp 102 89
imp 14031 14032
imp 14033 89
imp 14034 89
imp 335 14035
imp 14036 89
spec 14021 193 1608
mp 335 1608 12417
= 216 0
imp 14040 89
all 14041
imp 14042 89
spec 181 0 1608
spec 1708 0 2319
mp 220 14045 1608
mp 14012 14046 1608
mp 14043 14044 14047
intro 14048
dne 14049
intro 14050
intro 14051
gen 14052
mp 14031 1608 14053
mp 102 14054 8438
intro 14055
mp 14034 14039 14056
intro 14057
mp 14037 14038 14058
intro 14059
mp 14023 14024 14060
= 8 676
imp 14062 89
all 14063
imp 14064 89
imp 14065 455
imp 220 14066
all 14067
imp 750 89
imp 14068 14069
imp 14070 89
imp 14071 89
imp 220 14072
imp 14073 89
imp 14074 89
all 14075
imp 14076 89
* 5 168
= 216 14078
imp 14079 89
all 14080
imp 14081 89
* 17 255
= 59 14083
imp 14084 89
all 14085
imp 14086 89
imp 13995 14087
imp 220 14088
all 14089
= 113 14078
imp 14091 89
all 14092
imp 14093 89
imp 14094 89
imp 14090 14095
imp 14096 89
imp 14097 89
imp 14082 14098
imp 14099 89
spec 14075 13677 1608
= 216 168
imp 14102 89
all 14103
imp 14104 89
spec 423 1 1608
spec 422 6 14106
mp 220 14107 1608
spec 335 5 1608
mp 14105 14108 14109
mp 14082 1608 14110
= 1 168
imp 14112 89
= 70 112
imp 14114 89
all 14115
imp 14116 89
= 70 148
imp 14118 89
all 14119
imp 14120 89
imp 14117 14121
spec 436 1 1608
spec 435 5 14123
spec 14122 168 14124
imp 494 546
imp 220 14126
spec 14127 1 1608
mp 220 14128 1608
spec 438 17 11719
spec 209 168 9176
mp 13995 14131 1608
mp 14113 14132 1608
mp 363 14130 14133
mp 451 14129 14134
mp 455 14125 14135
mp 14087 1608 14136
intro 14137
= 64 14078
spec 14085 5 1608
= 11840 14083
subst 2305 1 168 1608 2309
* 1 255
= 364 14143
spec 66 168 1608
spec 14144 5 14145
subst 14141 168 1 14142 14146
mp 14139 14140 14147
intro 14148
mp 14087 1608 14149
intro 14150
mp 14113 14138 14151
intro 14152
dne 14153
intro 14154
intro 14155
gen 14156
mp 14090 1608 14157
= 8 14078
imp 14159 89
all 14160
imp 14161 89
spec 7542 1 7543
spec 9341 13677 14163
mp 121 14164 1608
spec 446 1 1608
spec 445 6 14166
mp 14105 14167 14109
mp 14162 14165 14168
mp 14094 14158 14169
intro 14170
mp 14097 14111 14171
intro 14172
mp 14100 14101 14173
intro 14174
intro 14175
mp 121 1608 1608
intro 14177
intro 14178
mp 460 1608 14179
intro 14180
dne 14181
mp 121 14176 14182
intro 14183
mp 458 1608 1608
intro 14185
intro 14186
mp 460 1608 14187
intro 14188
dne 14189
mp 458 14184 14190
intro 14191
mp 461 1608 1608
intro 14193
intro 14194
mp 463 1608 14195
intro 14196
dne 14197
mp 461 14192 14198
intro 14199
mp 463 1608 7702
intro 14201
dne 14202
mp 220 14200 14203
intro 14204
mp 464 14205 1608
mp 14077 1608 14206
intro 14207
gen 14208
mp 466 1608 14209
intro 14210
dne 14211
intro 14212
gen 14213
mp 14008 14061 14214
gen 14215
mp 469 13991 14216
intro 14217
+ 9867 1
= 14219 69
imp 14220 89
all 14221
imp 14222 89
= 25 9867
imp 14224 89
all 14225
imp 14226 89
= 113 10714
imp 14228 89
all 14229
imp 14230 89
+ 10714 1
= 14232 5
imp 14233 89
all 14234
imp 14235 89
imp 14236 121
imp 14231 14237
spec 9342 9864 9343
spec 14238 59 14239
= 5 9864
spec 9183 9864 9184
= 1 9867
refl 9864
law 14244
subst 14243 9864 5 9890 14245
mp 14241 14242 14246
mp 14227 14240 14247
= 14232 148
imp 14249 89
all 14250
imp 14251 89
imp 220 14252
imp 11528 14253
= 147 10725
imp 14255 89
all 14256
imp 14257 89
imp 108 14258
imp 1850 14259
all 14260
= 1851 112
imp 14262 89
all 14263
imp 14264 89
* 268 17
+ 14266 1
= 14267 148
imp 14268 89
all 14269
imp 14270 89
imp 108 14271
imp 14265 14272
all 14273
all 14274
spec 157 5 1608
spec 14275 5 14276
spec 14261 51 14277
spec 14254 1 14278
mp 7737 14279 7739
mp 220 14280 1608
mp 14223 14248 14281
intro 14282
gen 14283
gen 14284
mp 447 14218 14285
intro 14286
+ 1652 1
= 14288 12451
imp 14289 89
all 14290
imp 14291 89
= 10593 18
imp 14293 89
all 14294
imp 14295 89
imp 14296 9339
all 14297
spec 166 5 1608
spec 14298 1 14299
spec 164 51 14300
= 169 12451
imp 14302 89
all 14303
imp 14304 89
= 14288 168
imp 14306 89
all 14307
imp 14308 89
+ 1653 1
= 14310 255
imp 14311 89
all 14312
imp 14313 89
= 14310 5
imp 14315 89
all 14316
imp 14317 89
imp 1518 14318
imp 14314 14319
+ 1779 1
= 14321 17
imp 14322 89
all 14323
imp 14324 89
= 14321 5
imp 14326 89
all 14327
imp 14328 89
imp 108 14329
imp 14325 14330
all 14331
spec 125 12451 1608
spec 14332 6 14333
spec 14320 12480 14334
= 12451 6
imp 12454 14318
spec 110 12451 1608
spec 14337 6 14338
refl 6
law 14340
subst 14112 6 10032 12469 14341
subst 12454 10032 6 14342 12452
mp 14336 14339 14343
mp 14309 14335 14344
= 7 12451
imp 14346 89
all 14347
imp 14348 89
= 780 168
imp 14350 89
all 14351
imp 14352 89
imp 186 1518
imp 14353 14354
spec 7807 193 7808
spec 14355 12480 14356
mp 173 14357 1608
= 193 12480
imp 12479 186
spec 110 193 1608
spec 14360 12480 14361
subst 12483 12480 216 12482 12497
subst 12479 216 12480 14363 12499
mp 14359 14362 14364
mp 14349 14358 14365
mp 14305 14345 14366
mp 14292 14301 14367
intro 14368
gen 14369
gen 14370
mp 440 14287 14371
intro 14372
= 10372 479
imp 14374 89
all 14375
imp 14376 89
* 112 64
= 14378 69
spec 14375 64 1608
* 127 10525
= 14381 1
* 425 5
* 10725 17
= 14384 11840
refl 14383
law 14386
subst 14385 425 17 1608 14387
= 1 14384
spec 11214 1 11215
spec 10760 5 14390
subst 14389 14383 14378 14391 14387
subst 14382 14383 69 14388 14392
mp 14379 14380 14393
intro 14394
mp 14377 1608 14395
intro 14396
gen 14397
mp 428 1608 14398
intro 14399
dne 14400
intro 14401
gen 14402
gen 14403
gen 14404
mp 437 14373 14405
intro 14406
+ 12012 1
= 14408 69
imp 14409 89
all 14410
imp 14411 89
= 216 12012
imp 14413 89
all 14414
imp 14415 89
= 14408 5
imp 14417 89
all 14418
imp 14419 89
imp 14420 220
imp 14416 14421
spec 1709 12012 1710
spec 14422 59 14423
= 51 12012
= 51 1
imp 14426 220
spec 110 51 1608
spec 14427 12012 14428
= 1 12012
refl 12012
law 14431
subst 14430 12012 51 12027 14432
mp 14425 14429 14433
mp 14416 14424 14434
= 14408 148
imp 14436 89
all 14437
imp 14438 89
imp 220 14439
imp 608 14440
= 9406 10725
imp 14442 89
all 14443
imp 14444 89
imp 108 14445
imp 490 14446
all 14447
spec 9421 5 9422
spec 14448 51 14449
spec 14441 1 14450
mp 416 14451 1608
mp 220 14452 1608
mp 14412 14435 14453
intro 14454
intro 14455
gen 14456
gen 14457
mp 424 14407 14458
intro 14459
imp 392 89
all 14461
= 8456 17
imp 14463 89
all 14464
imp 14465 89
imp 14466 89
imp 731 14467
imp 14468 89
imp 14469 89
all 14470
imp 14471 89
* 193 5
spec 376 14473 1608
spec 14472 17 14474
imp 739 89
all 14476
imp 14477 89
spec 14476 1 1608
imp 8463 739
* 511 1
+ 14481 5
= 14482 627
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 7401 14487
imp 14488 89
imp 14489 7777
all 14490
= 385 634
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 383 14496
imp 14497 89
= 634 394
imp 14499 89
all 14500
imp 14501 89
imp 14502 89
imp 383 14503
imp 14504 89
imp 14498 14505
all 14506
all 14507
spec 405 112 1608
spec 14508 17 14509
spec 14491 5 14510
spec 14480 1 14511
mp 392 14512 1608
mp 401 14479 14513
intro 14514
mp 14478 1608 14515
intro 14516
gen 14517
mp 14462 14475 14518
intro 14519
dne 14520
gen 14521
gen 14522
gen 14523
mp 412 14460 14524
intro 14525
mp 391 1608 8590
intro 14527
dne 14528
mp 383 1608 14529
mp 389 1608 1608
intro 14531
intro 14532
mp 391 1608 14533
intro 14534
dne 14535
spec 272 1 1608
= 1 8603
subst 14538 385 127 1608 8611
subst 4462 385 394 8612 14539
mp 395 14537 14540
intro 14541
mp 274 1608 14542
intro 14543
gen 14544
mp 388 14536 14545
intro 14546
dne 14547
mp 398 14530 14548
intro 14549
intro 14550
gen 14551
gen 14552
gen 14553
gen 14554
mp 406 14526 14555
intro 14556
= 365 168
imp 14558 89
all 14559
imp 14560 89
imp 14561 89
imp 363 14562
imp 14563 89
imp 14564 89
all 14565
imp 14566 89
imp 375 14567
all 14568
= 7 168
imp 14570 89
all 14571
imp 14572 89
+ 13214 5
= 14574 0
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
imp 14573 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
ind 375
+ 58 0
= 14586 0
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
imp 335 14591
imp 14592 89
spec 14582 0 1608
* 193 0
+ 14595 0
= 14596 0
spec 14588 0 1608
* 6 0
+ 14599 0
= 14600 1
mul0 193
law 14602
add0 14595
law 14604
subst 14601 14595 0 14603 14605
mp 14597 14598 14606
intro 14607
mp 14590 14039 14608
intro 14609
mp 14593 14594 14610
intro 14611
mp 14584 14585 14612
+ 686 5
= 14614 255
imp 14615 89
all 14616
imp 14617 89
imp 14618 89
imp 11506 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
mp 369 1608 1608
intro 14625
intro 14626
mp 371 1608 14627
intro 14628
dne 14629
+ 8647 5
= 14631 676
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
imp 11597 14636
imp 14637 89
imp 14638 89
all 14639
imp 14640 89
= 6 255
imp 14642 89
+ 4241 1
= 14644 676
imp 14645 89
all 14646
imp 14647 89
+ 686 168
= 14649 255
imp 14650 89
all 14651
imp 14652 89
imp 14653 89
imp 14648 14654
imp 14655 89
spec 14639 6 1608
imp 12450 89
= 257 5
imp 14659 89
all 14660
imp 14661 89
imp 14658 14662
imp 1518 14663
spec 210 6 1608
spec 14664 255 14665
mp 7745 14666 1608
mp 14643 14667 1608
mp 14648 1608 14668
+ 364 6
= 14670 168
spec 14651 1 1608
+ 683 168
= 14673 1
s 365
s 8633
= 14676 193
refl 14675
law 14678
subst 14677 365 17 1608 14679
addS 364 5
law 14681
subst 14674 14675 168 14680 14682
mp 14671 14672 14683
intro 14684
mp 14653 14669 14685
intro 14686
mp 14656 14657 14687
intro 14688
mp 14641 1608 14689
intro 14690
+ 686 0
= 14692 255
imp 14693 89
all 14694
imp 14695 89
imp 14696 89
imp 9395 14697
imp 14698 89
spec 14639 0 1608
spec 335 112 1608
mp 9395 1608 14701
* 255 193
+ 14703 0
= 14704 168
spec 14694 193 1608
+ 9069 0
= 14707 1
+ 364 255
= 8914 1
+ 64 1
+ 64 168
= 14711 14712
= 1 676
subst 14112 6 255 1608 14341
refl 255
law 14716
subst 14714 255 6 14715 14717
+ 58 6
refl 14719
law 14720
subst 14713 6 255 14718 14721
subst 14710 14670 168 14683 14722
mulS 255 1
law 14724
add0 14703
law 14726
subst 14708 14703 14709 14725 14727
subst 14708 14709 168 14723 14728
mp 14705 14706 14729
intro 14730
mp 14696 14702 14731
intro 14732
mp 14699 14700 14733
intro 14734
mp 14641 1608 14735
intro 14736
mp 14643 14691 14737
intro 14738
dne 14739
mp 14641 1608 14740
intro 14741
gen 14742
mp 368 14630 14743
intro 14744
dne 14745
intro 14746
mp 371 1608 8805
intro 14748
dne 14749
mp 363 14747 14750
mp 14624 1608 14751
intro 14752
gen 14753
mp 374 1608 14754
intro 14755
dne 14756
intro 14757
gen 14758
mp 14569 14613 14759
gen 14760
mp 377 14557 14761
intro 14762
s 238
s 14764
= 14765 230
imp 14766 89
all 14767
imp 14768 89
imp 14769 89
imp 228 14770
imp 14771 89
= 14765 247
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 245 14777
imp 14778 89
= 14765 270
imp 14780 89
all 14781
imp 14782 89
imp 14783 89
imp 267 14784
imp 14785 89
= 14765 285
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 283 14791
imp 14792 89
= 14765 303
imp 14794 89
all 14795
imp 14796 89
imp 14797 89
imp 301 14798
imp 14799 89
imp 14793 14800
imp 14786 14801
imp 340 14802
all 14803
all 14804
all 14805
imp 14779 89
imp 14806 14807
imp 14808 89
imp 14809 89
imp 14779 14810
imp 14811 89
imp 14812 89
imp 14772 14813
imp 14814 89
imp 14815 89
all 14816
imp 14817 89
spec 357 14765 1608
s 12012
= 216 14820
imp 14821 89
all 14822
imp 14823 89
* 1 14820
+ 14825 0
= 14765 14826
imp 14827 89
all 14828
imp 14829 89
imp 14830 89
imp 14824 14831
imp 14832 89
* 238 51
s 14834
= 239 14835
imp 14836 89
all 14837
imp 14838 89
* 1 14835
+ 14840 51
= 14765 14841
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 14839 14846
imp 14847 89
* 255 51
s 14849
= 169 14850
imp 14851 89
all 14852
imp 14853 89
* 1 14850
+ 14855 17
= 14765 14856
imp 14857 89
all 14858
imp 14859 89
imp 14860 89
imp 14854 14861
imp 14862 89
* 256 51
s 14864
= 7 14865
imp 14866 89
all 14867
imp 14868 89
* 1 14865
+ 14870 5
= 14765 14871
imp 14872 89
all 14873
imp 14874 89
imp 14875 89
imp 14869 14876
imp 14877 89
* 295 51
s 14879
= 294 14880
imp 14881 89
all 14882
imp 14883 89
* 1 14880
+ 14885 18
= 14765 14886
imp 14887 89
all 14888
imp 14889 89
imp 14890 89
imp 14884 14891
imp 14892 89
imp 14878 14893
imp 14863 14894
imp 340 14895
all 14896
all 14897
all 14898
imp 14848 89
imp 14899 14900
imp 14901 89
imp 14902 89
imp 14848 14903
imp 14904 89
imp 14905 89
imp 14833 14906
imp 14907 89
spec 14816 51 1608
+ 51 51
= 14910 14820
spec 14822 51 1608
= 1 14820
= 14820 1
= 1 14910
= 14910 1
+ 51 0
s 14917
= 14918 193
add0 51
law 14920
refl 14918
law 14922
subst 14919 14917 51 14921 14923
addS 51 0
law 14925
subst 14916 14918 238 14924 14926
refl 14910
law 14928
subst 14915 14910 238 14927 14929
= 14820 193
refl 14820
law 14932
subst 14931 12012 51 12027 14933
subst 14914 238 14910 14930 14934
subst 14913 14820 14910 14935 14933
mp 14911 14912 14936
intro 14937
mp 14824 1608 14938
* 238 14820
+ 14940 0
= 14765 14941
spec 14828 238 1608
= 14765 1
+ 51 14910
+ 51 14945
= 1 14941
= 14941 1
+ 14946 0
add0 14946
law 14950
= 14941 12485
= 14940 1
* 14910 14910
= 14954 1
+ 14910 14910
+ 14910 1
= 14957 13700
spec 11887 51 11888
spec 14958 14910 14959
* 51 14910
+ 14961 14961
= 14962 1
+ 14910 14961
= 14964 14957
= 14961 1
+ 12012 12012
= 14967 1
+ 51 12012
= 14969 216
refl 14969
law 14971
subst 14970 12012 51 12027 14972
+ 1 12012
= 14967 14974
refl 14967
law 14976
subst 14975 12012 51 12027 14977
subst 14968 14969 14910 14973 14978
spec 12034 51 12035
subst 14966 14967 14910 14979 14980
refl 14964
law 14982
subst 14965 14961 14910 14981 14983
+ 1 14961
= 14962 14985
refl 14962
law 14987
subst 14986 14961 14910 14981 14988
subst 14963 14964 14956 14984 14989
* 14910 1
+ 55 55
= 14991 14992
spec 10036 51 10037
spec 14993 14910 14994
subst 14955 14962 14956 14990 14995
subst 14955 14956 14946 14960 14996
* 14910 14820
= 14998 14991
refl 14998
law 15000
subst 14999 14820 14910 14935 15001
= 14940 14825
refl 14940
law 15004
subst 15003 238 14910 14930 15005
subst 14953 14998 14954 15002 15006
subst 14953 14954 14946 14997 15007
refl 14941
law 15009
subst 14952 14940 14946 15008 15010
subst 14948 14949 14946 14951 15011
subst 14947 14941 14946 15012 15010
+ 14945 51
= 15014 1
+ 14910 51
+ 51 15016
= 15017 216
spec 14958 51 14959
refl 15017
law 15020
subst 15018 15016 14945 15019 15021
+ 14945 1
+ 51 14957
= 15023 15024
spec 11887 14910 11888
spec 15025 51 15026
subst 15015 15017 14946 15022 15027
s 14945
= 1 15014
+ 14945 0
s 15031
= 15032 193
add0 14945
law 15034
refl 15032
law 15036
subst 15033 15031 14945 15035 15037
addS 14945 0
law 15039
subst 15015 15032 15029 15038 15040
refl 15014
law 15042
subst 15030 15014 15029 15041 15043
= 14765 193
= 14764 1
s 14910
= 1 15016
= 15016 1
+ 14910 0
s 15050
= 15051 193
add0 14910
law 15053
refl 15051
law 15055
subst 15052 15050 14910 15054 15056
addS 14910 0
law 15058
subst 15049 15051 15047 15057 15059
refl 15016
law 15061
subst 15048 15016 15047 15060 15062
= 14764 193
refl 14764
law 15065
subst 15064 238 14910 14930 15066
subst 15046 15047 15016 15063 15067
subst 15046 15016 14945 15019 15068
refl 14765
law 15070
subst 15045 14764 14945 15069 15071
subst 14944 15029 15014 15044 15072
subst 14944 15014 14946 15028 15073
subst 14944 14946 14941 15013 15074
mp 14942 14943 15075
intro 15076
mp 14830 14939 15077
intro 15078
mp 14833 1608 15079
+ 238 51
= 15081 14835
spec 14837 51 1608
= 15081 1
= 1 14835
= 14835 1
= 14835 193
= 14834 1
* 14910 51
= 15089 1
spec 14993 51 14994
subst 15090 14967 14910 14979 15091
= 14834 52
refl 14834
law 15094
subst 15093 238 14910 14930 15095
subst 15088 15089 14910 15092 15096
refl 14835
law 15098
subst 15087 14834 14910 15097 15099
subst 15086 15047 15016 15063 15100
subst 15086 15016 14945 15019 15101
subst 15085 14835 14945 15102 15099
= 15081 12480
refl 15081
law 15105
subst 15104 238 14910 14930 15106
subst 15084 15016 14945 15019 15107
subst 15084 14945 14835 15103 15108
mp 15082 15083 15109
intro 15110
mp 14839 1608 15111
* 51 14835
+ 15113 51
= 14765 15114
spec 14843 51 1608
= 1 15114
= 15114 1
= 15114 12480
= 15113 1
* 51 14945
= 15121 1
+ 12012 14961
= 15123 1
+ 51 14961
= 15125 216
refl 15125
law 15127
subst 15126 14961 14910 14981 15128
= 15123 14985
refl 15123
law 15131
subst 15130 12012 51 12027 15132
subst 15124 15125 14945 15129 15133
spec 12034 14910 12035
subst 15122 15123 14945 15134 15135
= 15113 55
refl 15113
law 15138
subst 15137 14835 14945 15102 15139
subst 15120 15121 14945 15136 15140
refl 15114
law 15142
subst 15119 15113 14945 15141 15143
subst 15118 15014 14946 15028 15144
subst 15117 15114 14946 15145 15143
subst 14944 14946 15114 15146 15074
mp 15115 15116 15147
intro 15148
mp 14845 15112 15149
intro 15150
mp 14848 1608 15151
= 257 255
imp 15153 89
all 15154
imp 15155 89
spec 181 168 1608
= 4043 51
imp 15158 89
all 15159
imp 15160 89
imp 220 4227
imp 15161 15162
spec 4240 51 4242
spec 15163 168 15164
mp 340 15165 1608
mp 9391 15166 9426
mp 15156 15157 15167
intro 15168
dne 15169
intro 15170
intro 15171
intro 15172
gen 15173
gen 15174
gen 15175
mp 14899 1608 15176
mp 14848 15177 15151
intro 15178
mp 14902 15152 15179
intro 15180
mp 14905 15080 15181
intro 15182
mp 14908 14909 15183
intro 15184
mp 14818 14819 15185
intro 15186
mp 359 14763 15187
intro 15188
imp 97 335
spec 175 0 1608
spec 15190 1 15191
mp 97 15192 2435
gen 15193
mp 336 15189 15194
intro 15195
imp 261 14802
all 15197
all 15198
all 15199
imp 14772 89
imp 15200 15201
imp 15202 89
imp 15203 89
imp 14779 15204
imp 15205 89
imp 15206 89
imp 14772 15207
imp 15208 89
imp 15209 89
all 15210
imp 15211 89
spec 329 14765 1608
imp 261 14895
all 15214
all 15215
all 15216
imp 14833 89
imp 15217 15218
imp 15219 89
imp 15220 89
imp 14848 15221
imp 15222 89
imp 15223 89
imp 14833 15224
imp 15225 89
spec 15210 51 1608
= 2 255
imp 15228 89
all 15229
imp 15230 89
= 4043 0
imp 15232 89
all 15233
imp 15234 89
imp 97 4227
imp 15235 15236
spec 4240 0 4242
spec 15237 168 15238
mp 261 15239 1608
spec 97 168 1608
mp 15231 15240 15241
mp 15156 15157 15242
intro 15243
dne 15244
intro 15245
intro 15246
intro 15247
gen 15248
gen 15249
gen 15250
mp 15217 1608 15251
mp 14833 15252 15079
intro 15253
mp 15220 15152 15254
intro 15255
mp 15223 15080 15256
intro 15257
mp 15226 15227 15258
intro 15259
mp 15212 15213 15260
intro 15261
mp 331 15196 15262
intro 15263
spec 198 1 1608
= 0 1
imp 15266 89
imp 220 15267
spec 189 0 1608
spec 15268 1 15269
mp 220 15270 1608
subst 2305 1 0 1608 2309
mp 15266 15271 15272
intro 15273
mp 192 15265 15274
intro 15275
gen 15276
mp 222 15264 15277
intro 15278
spec 7807 1 7808
spec 11483 5 15280
spec 8168 1 8169
mp 108 15282 1608
mp 187 15283 1608
mp 186 15281 15284
mp 204 15285 1608
mp 7793 7794 15286
intro 15287
dne 15288
intro 15289
intro 15290
gen 15291
gen 15292
mp 215 15279 15293
intro 15294
mp 192 15265 1608
spec 1037 1 1608
+ 676 5
= 15298 1
= 1 133
refl 135
law 15301
subst 15300 135 17 1608 15302
subst 1905 17 135 15303 2187
= 15298 128
+ 51 1658
+ 112 193
+ 127 6
= 1 15308
= 15308 1
+ 112 216
+ 127 10032
= 15312 1
+ 51 113
+ 51 2381
= 15315 216
refl 15314
law 15317
subst 15316 113 1658 2383 15318
+ 127 216
+ 51 128
= 15320 15321
spec 10277 51 10278
spec 15322 1 15323
subst 15313 15314 15306 15319 15324
= 15308 128
refl 15307
law 15327
subst 15326 193 216 12499 15328
subst 15310 15311 15306 15325 15329
subst 15309 15307 15306 15330 15328
+ 1772 1
+ 10013 5
= 15333 1
+ 10013 1
= 15335 15321
spec 11887 112 11888
spec 15336 1 15337
subst 15334 15314 15306 15319 15338
= 15298 13
refl 780
law 15341
subst 15340 255 1772 1804 15342
subst 15299 15332 15306 15339 15343
subst 15299 15306 15307 15331 15344
subst 15305 193 5 13231 15345
subst 15299 135 17 15304 15346
mp 1717 15297 15347
intro 15348
mp 1039 1608 15349
intro 15350
gen 15351
mp 196 15296 15352
intro 15353
dne 15354
mp 1720 1608 15355
intro 15356
= 112 113
= 1 1665
refl 1663
law 15360
subst 15359 1663 17 1669 15361
subst 15358 0 1 15272 15362
subst 3609 25 5 1608 15363
mp 37 1608 15364
intro 15365
dne 15366
mp 1720 1608 15367
intro 15368
mp 192 15357 15369
intro 15370
dne 15371
mp 1720 1608 15372
intro 15373
gen 15374
mp 107 1608 15375
intro 15376
dne 15377
intro 15378
intro 15379
gen 15380
gen 15381
mp 211 15295 15382
intro 15383
imp 186 89
= 8 168
imp 15386 89
all 15387
imp 15388 89
imp 15385 15389
all 15390
imp 206 15391
all 15392
imp 97 89
imp 15394 14012
all 15395
ind 206
mp 97 1608 2435
intro 15398
dne 15399
intro 15400
gen 15401
mp 15396 15397 15402
= 25 255
imp 15404 89
all 15405
imp 15406 89
spec 175 1 1608
spec 174 17 15408
imp 14069 494
spec 15410 1 1608
imp 750 6510
spec 175 17 1608
spec 15412 1 15413
mp 121 15414 1608
subst 6434 193 5 13231 15415
mp 1720 1608 15416
intro 15417
mp 459 15411 15418
mp 451 15409 15419
subst 14065 193 5 13231 15420
mp 15407 1608 15421
intro 15422
gen 15423
mp 196 15296 15424
intro 15425
dne 15426
mp 15389 1608 15427
intro 15428
spec 97 6 1608
subst 13995 0 1 15272 15430
mp 15389 1608 15431
intro 15432
mp 192 15429 15433
intro 15434
dne 15435
intro 15436
gen 15437
intro 15438
gen 15439
mp 15393 15403 15440
mp 207 15384 15441
intro 15442
= 193 0
imp 15444 89
= 6 193
imp 15446 89
all 15447
imp 15448 89
imp 15445 15449
imp 198 15450
all 15451
= 0 0
imp 15453 89
= 0 193
imp 15455 89
all 15456
imp 15457 89
imp 15454 15458
ind 198
refl 0
law 15461
mp 15453 1608 15462
intro 15463
dne 15464
intro 15465
mp 15459 15460 15466
= 193 193
spec 15447 1 1608
refl 193
law 15470
mp 15468 15469 15471
intro 15472
intro 15473
intro 15474
gen 15475
mp 15452 15467 15476
mp 199 15443 15477
intro 15478
mp 186 15281 1608
spec 110 1 1608
spec 109 5 15481
subst 2401 5 1 1608 2433
mp 2305 15482 15483
mp 204 15480 15484
mp 7793 7794 15485
intro 15486
intro 15487
gen 15488
gen 15489
mp 190 15479 15490
intro 15491
nz 1
law 15493
+ 5 193
= 15495 12455
+ 1 6
= 15497 12485
= 6 0
imp 15498 15499
+ 1 168
= 15501 13
= 168 5
imp 15502 15503
all 15504
spec 46 193 1608
spec 15505 0 15506
spec 15500 5 15507
+ 17 6
= 15509 1
= 1 1663
refl 12455
law 15512
subst 15511 12455 5 12459 15513
subst 12435 5 12455 15514 1608
+ 17 10032
= 15516 1
+ 17 216
= 15518 12444
spec 10120 51 10121
spec 15519 1 15520
subst 15517 11341 12432 12442 15521
= 15509 25
refl 15495
law 15524
subst 15523 193 216 12499 15525
subst 15510 11340 12432 15522 15526
subst 15510 12432 7 12474 15527
subst 15510 7 12455 15515 15528
mp 15496 15508 15529
mp 15444 15494 15530
mp 89 1608 15531
intro 15532
gen 15533
mp 179 1608 15534
intro 15535
dne 15536
intro 15537
gen 15538
mp 182 15492 15539
intro 15540
spec 14351 1 1608
= 5042 193
= 1 135
refl 25
law 15545
subst 15544 25 5 1608 15546
subst 2401 5 25 15547 2433
= 5042 1
+ 51 42
s 25
= 1 4078
= 4078 1
+ 42 51
+ 5 112
+ 15555 51
= 15556 1
+ 1 1655
spec 11342 17 11344
+ 1 1652
+ 5 1653
= 15561 8
refl 15560
law 15563
subst 15562 1652 1655 1661 15564
+ 15555 1
= 15566 10118
spec 22 17 9814
spec 15567 51 15568
subst 15557 15560 15558 15565 15569
subst 15557 15558 15550 15559 15570
s 42
= 1 15556
+ 42 0
s 15574
+ 15555 0
s 15576
= 15577 193
add0 42
law 15579
refl 15575
law 15581
subst 15578 15574 42 15580 15582
addS 42 0
law 15584
subst 15557 15575 15572 15583 15585
refl 15554
law 15587
subst 15573 15554 15572 15586 15588
= 4078 193
spec 1659 1 1660
refl 15551
law 15592
subst 15590 25 42 15591 15593
subst 15553 15572 15554 15589 15594
subst 15553 15554 15550 15571 15595
subst 15552 15551 15550 15596 15593
+ 1772 5
= 15598 1
+ 51 135
= 15600 216
refl 12444
law 15602
subst 15601 25 42 15591 15603
= 15332 15314
spec 11887 17 11888
spec 15605 1 15606
subst 15599 12444 15550 15604 15607
= 5042 13
refl 169
law 15610
subst 15609 168 1655 1679 15611
subst 15549 12443 15550 15608 15612
subst 15549 15550 15551 15597 15613
subst 15543 25 5 15548 15614
mp 170 15542 15615
intro 15616
mp 14353 1608 15617
intro 15618
gen 15619
mp 107 1608 15620
intro 15621
dne 15622
intro 15623
gen 15624
gen 15625
mp 176 15541 15626
intro 15627
+ 113 5
= 15629 18
= 10593 113
= 2381 112
imp 15631 15632
= 7226 8
= 7225 5
imp 15634 15635
all 15636
spec 40 113 1608
spec 15637 17 15638
spec 15633 5 15639
+ 2381 17
= 15641 1
+ 1 15555
+ 133 5
= 1 15644
= 15644 1
+ 17 127
+ 15647 5
= 15648 1
+ 5 1658
spec 32 112 10136
+ 17 2381
= 15652 25
refl 10118
law 15654
subst 15653 113 1658 2383 15655
+ 15647 1
+ 17 128
= 15657 15658
spec 9771 112 9772
spec 15659 1 15660
subst 15649 10118 15650 15656 15661
subst 15649 15650 15643 15651 15662
= 15644 13
spec 1776 5 1777
refl 159
law 15666
subst 15664 135 15555 15665 15667
subst 15646 15566 15643 15663 15668
subst 15645 159 15643 15669 15667
+ 1658 5
+ 1808 17
= 15672 1
+ 1 135
+ 5 133
= 15675 8
refl 15674
law 15677
subst 15676 135 15555 15665 15678
= 1809 10286
spec 22 112 9814
spec 15680 5 15681
subst 15673 15674 15643 15679 15682
= 15641 42
refl 15629
law 15685
subst 15684 113 1658 2383 15686
subst 15642 15671 15643 15683 15687
subst 15642 15643 159 15670 15688
subst 15642 159 18 1608 15689
mp 15630 15640 15690
mp 114 2380 15691
intro 15692
mp 132 1608 15693
intro 15694
gen 15695
mp 162 1608 15696
intro 15697
dne 15698
intro 15699
gen 15700
gen 15701
gen 15702
mp 167 15628 15703
intro 15704
* 268 112
+ 15706 1
= 15707 146
imp 15708 89
all 15709
imp 15710 89
* 627 127
+ 15712 1
= 15713 15706
imp 15714 89
all 15715
imp 15716 89
+ 10501 10372
+ 15706 15718
= 15719 146
spec 15715 15718 1608
+ 10526 64
+ 15712 15722
= 15723 10998
= 1 9654
refl 590
law 15726
subst 15725 590 127 1608 15727
subst 3309 127 590 15728 3311
* 9654 5
+ 10526 15730
+ 15712 15731
* 9654 1
= 15732 15733
= 1 2381
refl 113
law 15736
subst 15735 113 17 1608 15737
subst 1905 17 113 15738 2187
= 15732 1
+ 10501 10641
+ 9695 15741
+ 64 15742
* 590 113
* 9654 2381
= 1 15745
= 15745 1
+ 5 268
* 15748 1658
+ 17 627
* 15750 1808
= 15751 1
+ 64 10501
+ 9695 10641
+ 15753 15754
+ 10525 10526
* 127 627
+ 9714 15757
+ 15756 15758
= 15759 1
+ 10501 15754
+ 64 15761
+ 10526 15758
+ 10525 15763
= 15764 10544
+ 10526 9741
+ 9714 11872
= 15766 15767
spec 12902 9695 12903
spec 15768 10641 15769
refl 15762
law 15771
subst 15765 15761 15742 15770 15772
+ 15756 1
+ 10525 11872
= 15774 15775
spec 10661 10501 10662
spec 15776 15754 15777
subst 15760 15762 15743 15773 15778
* 5 1658
* 268 1658
+ 15780 15781
* 17 1808
* 627 1808
+ 15783 15784
= 15785 1
+ 15753 15781
+ 15756 15784
= 15788 15774
= 15784 1
+ 10029 15706
+ 10345 15712
= 15792 1
+ 9695 15706
+ 9714 15712
= 15795 9741
spec 10352 112 10353
refl 15794
law 15798
subst 15796 15706 10641 15797 15799
+ 1 15712
= 15792 15801
refl 15791
law 15803
subst 15802 10029 9695 10354 15804
subst 15793 15794 15754 15800 15805
* 627 8
+ 10345 10351
= 15807 15808
* 634 8
* 634 5
+ 15811 13046
= 15810 15812
all 15813
spec 74 268 1608
spec 15814 1 15815
spec 15809 112 15816
subst 15790 15791 15754 15806 15817
refl 15787
law 15819
subst 15789 15781 15754 15818 15820
+ 1 15784
= 15785 15822
= 15783 1
+ 59 10501
+ 69 10526
= 15826 12739
refl 15825
law 15828
subst 15827 59 64 11932 15829
spec 9881 1 9882
spec 72 112 15831
subst 15824 15825 15753 15830 15832
refl 15782
law 15834
subst 15823 15780 15753 15833 15835
subst 15786 15787 15755 15821 15836
* 15750 1
+ 70 10351
= 15838 15839
* 135 1
+ 425 59
= 15841 15842
all 15843
spec 80 5 1608
spec 15844 268 15845
spec 15840 1658 15846
subst 15752 15782 15755 15837 15847
subst 15752 15755 15743 15779 15848
* 15748 113
* 15750 2381
= 15851 15838
refl 15850
law 15853
subst 15852 113 1658 2383 15854
* 1 2381
= 15745 15856
spec 9975 5 9976
refl 15744
law 15859
subst 15857 590 15748 15858 15860
subst 15747 15850 15749 15855 15861
subst 15747 15749 15743 15849 15862
subst 15746 15744 15743 15863 15860
+ 9695 10501
+ 64 15865
+ 10641 15866
+ 9714 10526
+ 10525 15868
+ 15757 15869
= 15870 1
+ 10641 15865
+ 64 15872
+ 15757 15868
+ 10525 15874
= 15875 10544
= 15874 1
+ 10641 10501
+ 9695 15878
+ 15757 10526
+ 9714 15880
= 15881 9741
+ 15757 1
+ 1 15757
= 15883 15884
spec 15 10641 1608
spec 15885 10501 15886
refl 15879
law 15888
subst 15882 15878 15741 15887 15889
+ 15757 9741
+ 9714 15883
= 15891 15892
* 268 634
+ 15894 8
+ 15894 1
+ 5 15896
= 15895 15897
all 15898
spec 34 10641 1608
spec 15899 9695 15900
spec 15893 10501 15901
subst 15877 15879 15742 15890 15902
refl 15873
law 15904
subst 15876 15872 15742 15903 15905
+ 15757 10544
+ 10525 15883
= 15907 15908
spec 15899 64 15900
spec 15909 15865 15910
subst 15871 15873 15743 15906 15911
* 590 1
+ 10501 15913
+ 10641 15914
+ 15757 15731
= 15916 15883
= 15731 1
+ 64 9695
+ 10501 15919
+ 10525 9714
+ 10526 15921
= 15922 1
+ 10501 9695
+ 64 15924
+ 10526 9714
+ 10525 15926
= 15927 10544
spec 12740 9695 12741
refl 15925
law 15930
subst 15928 15924 15865 15929 15931
+ 10526 10544
= 15933 15775
spec 12902 64 12903
spec 15934 9695 15935
subst 15923 15925 15866 15932 15936
= 15731 11872
= 15730 1
* 15748 1
* 15750 5
= 15941 1
+ 59 10029
+ 69 10345
= 15944 1
+ 64 10029
+ 10525 10345
= 15947 10544
refl 15946
law 15949
subst 15948 10029 9695 10354 15950
= 15944 10358
refl 15943
law 15953
subst 15952 59 64 11932 15954
subst 15945 15946 15919 15951 15955
spec 15840 1 15846
subst 15942 15943 15919 15956 15957
= 15730 64
refl 15913
law 15960
subst 15959 590 15748 15858 15961
subst 15939 15940 15919 15958 15962
refl 15914
law 15964
subst 15938 15913 15919 15963 15965
subst 15918 15920 15866 15937 15966
refl 15915
law 15968
subst 15917 15914 15866 15967 15969
+ 1 15731
= 15732 15971
+ 15706 15914
refl 15973
law 15974
subst 15972 15706 10641 15797 15975
subst 15740 15915 15867 15970 15976
subst 15740 15867 15743 15912 15977
subst 15740 15743 15744 15864 15978
subst 15734 113 17 15739 15979
subst 15724 590 127 15729 15980
mp 15720 15721 15981
intro 15982
mp 15717 1608 15983
intro 15984
gen 15985
mp 116 1608 15986
intro 15987
dne 15988
mp 15711 1608 15989
intro 15990
gen 15991
mp 131 1608 15992
intro 15993
dne 15994
intro 15995
intro 15996
gen 15997
gen 15998
gen 15999
gen 16000
mp 158 15705 16001
intro 16002
+ 5009 1
= 16004 133
imp 16005 89
all 16006
imp 16007 89
+ 5028 1
= 16009 5009
imp 16010 89
all 16011
imp 16012 89
+ 5009 8
= 16014 133
spec 16011 8 1608
+ 5028 18
= 16017 1658
+ 9654 1
= 16017 16019
= 16017 1
+ 5 2887
+ 1 16022
+ 590 113
+ 9654 2381
= 1 16025
= 16025 1
+ 15748 1658
+ 15750 1808
= 16029 1
+ 1 2887
+ 5 16031
spec 32 2887 10136
+ 268 1658
+ 5 16034
+ 627 1808
+ 17 16036
= 16037 25
= 16036 1
+ 1 5009
+ 5 5028
= 16041 8
spec 9975 112 9976
refl 16040
law 16044
subst 16042 5009 2887 16043 16045
+ 627 8
+ 5 7284
= 16047 16048
+ 634 8
+ 5 7299
= 16050 16051
all 16052
spec 34 268 1608
spec 16053 1 16054
spec 16049 112 16055
subst 16039 16040 16031 16046 16056
refl 16035
law 16058
subst 16038 16034 16031 16057 16059
+ 15750 1
+ 17 7284
= 16061 16062
spec 9771 268 9772
spec 16063 1658 16064
subst 16030 16035 16032 16060 16065
subst 16030 16032 16023 16033 16066
+ 15748 113
+ 15750 2381
= 16069 16061
refl 16068
law 16071
subst 16070 113 1658 2383 16072
+ 1 2381
= 16025 16074
refl 16024
law 16076
subst 16075 590 15748 15858 16077
subst 16027 16068 16028 16073 16078
subst 16027 16028 16023 16067 16079
subst 16026 16024 16023 16080 16077
+ 2887 13
+ 127 627
+ 16083 6544
= 16084 1
+ 1 15748
+ 112 16086
+ 5 15750
+ 127 16088
= 16089 1
+ 112 15748
+ 1 16091
+ 127 15750
+ 5 16093
= 16094 8
+ 127 25
= 16096 15658
spec 10277 5 10278
spec 16097 268 16098
refl 16092
law 16100
subst 16095 16091 16022 16099 16101
spec 10287 15748 10288
subst 16090 16092 16023 16102 16103
+ 268 13
+ 112 16105
+ 627 6544
+ 127 16107
= 16108 128
= 16107 1
+ 1 590
+ 5 9654
= 16112 8
refl 16111
law 16114
subst 16113 590 15748 15858 16115
spec 16049 5 16055
subst 16110 16111 16086 16116 16117
refl 16106
law 16119
subst 16109 16105 16086 16118 16120
+ 16083 1
+ 127 7284
= 16122 16123
+ 590 1
= 16125 10274
all 16126
spec 23 112 1608
spec 16127 268 16128
spec 16124 13 16129
subst 16085 16106 16087 16121 16130
subst 16085 16087 16023 16104 16131
+ 2887 8
+ 16083 18
= 16134 16122
refl 16133
law 16136
subst 16135 8 13 10078 16137
+ 1 18
= 16017 16139
refl 16014
law 16141
subst 16140 5009 2887 16043 16142
subst 16021 16133 16082 16138 16143
subst 16021 16082 16023 16132 16144
subst 16021 16023 16024 16081 16145
subst 16020 113 17 15739 16146
subst 16018 590 127 15729 16147
mp 16015 16016 16148
intro 16149
mp 16013 1608 16150
intro 16151
gen 16152
mp 116 1608 16153
intro 16154
dne 16155
mp 16008 1608 16156
intro 16157
gen 16158
mp 131 1608 16159
intro 16160
dne 16161
intro 16162
intro 16163
gen 16164
gen 16165
gen 16166
gen 16167
mp 145 16003 16168
intro 16169
= 10285 17
spec 14263 8 1608
+ 268 18
= 16173 1
= 16173 13
= 1 7225
subst 16176 2381 112 1608 7360
subst 3314 112 2381 16177 3552
+ 1 1808
+ 7225 5
= 1 16180
= 16180 1
+ 1818 5
= 16183 1
+ 5 1775
spec 32 127 10136
+ 17 590
= 16187 25
spec 10045 1 10046
refl 10286
law 16190
subst 16188 128 1775 16189 16191
+ 17 1851
= 1823 16193
spec 9771 127 9772
spec 16194 1 16195
subst 16184 10286 16185 16192 16196
subst 16184 16185 16179 16186 16197
= 16180 13
spec 10045 5 10046
refl 10593
law 16201
subst 16199 2381 1808 16200 16202
subst 16182 1809 16179 16198 16203
subst 16181 10593 16179 16204 16202
+ 127 13
+ 268 6544
= 16207 1
+ 5 7225
= 16209 8
refl 16074
law 16211
subst 16210 2381 1808 16200 16212
all 16049
spec 34 127 1608
spec 16214 1 16215
spec 10276 5 16216
subst 16208 16074 16179 16213 16217
= 16173 1851
refl 10285
law 16220
subst 16219 8 13 10078 16221
subst 16174 16206 16179 16218 16222
subst 16174 16179 10593 16205 16223
subst 16175 2381 112 16178 16224
subst 16174 113 17 15739 16225
mp 16171 16172 16226
intro 16227
mp 14265 1608 16228
intro 16229
gen 16230
mp 116 1608 16231
intro 16232
dne 16233
mp 9339 1608 16234
intro 16235
gen 16236
mp 116 1608 16237
intro 16238
dne 16239
intro 16240
intro 16241
gen 16242
gen 16243
gen 16244
mp 126 16170 16245
intro 16246
= 12455 1
spec 106 0 1608
= 1663 1
subst 16250 5 1 1608 12459
mp 16248 16249 16251
intro 16252
intro 16253
gen 16254
gen 16255
mp 111 16247 16256
intro 16257
= 12480 193
spec 100 51 1608
= 1 6
subst 16261 193 216 12499 15471
subst 12484 216 193 16262 12482
mp 16259 16260 16263
intro 16264
gen 16265
mp 103 16258 16266
intro 16267
spec 95 1 1608
spec 3 1 1608
mp 3 16269 16270
intro 16271
gen 16272
mp 98 16268 16273
intro 16274
= 12485 1
spec 90 0 1608
mp 16276 16277 12489
intro 16278
gen 16279
mp 93 16275 16280
intro 16281
* 69 193
* 5 193
* 17 16284
= 16283 16285
imp 84 16286
all 16287
* 59 0
* 1 0
* 5 16290
= 16289 16291
ind 84
* 69 0
= 16294 1
* 5 0
* 17 0
= 16297 70
= 1 16296
mul0 1
law 16300
refl 16290
law 16302
subst 16299 16290 0 16301 16303
refl 16296
law 16305
subst 16298 0 16290 16304 16306
= 1 16297
mul0 5
law 16309
subst 16308 16296 0 16310 16306
subst 15266 16296 16291 16307 16311
mul0 59
law 16313
subst 16295 0 16291 16312 16314
mp 16292 16293 16315
* 479 6
= 16317 1
+ 82 69
* 479 5
+ 16320 479
= 16321 1
+ 83 69
+ 13153 479
= 16324 1
+ 59 5
* 17 16326
+ 69 17
* 112 16328
= 16329 425
* 17 6
= 1 16331
mulS 5 1
law 16333
refl 16284
law 16335
subst 16332 16284 16326 16334 16336
refl 16327
law 16338
subst 16330 16326 16284 16337 16339
= 1 16329
+ 69 1
* 112 16342
+ 13153 425
= 16343 16344
spec 10728 59 10729
spec 16345 5 16346
subst 16341 16327 16323 16347 16339
subst 16325 16327 16285 16340 16348
= 16321 12237
refl 16319
law 16351
subst 16350 82 83 1608 16352
subst 16322 16323 16285 16349 16353
mulS 69 1
law 16355
subst 16318 16319 16285 16354 16356
intro 16357
gen 16358
mp 16288 16316 16359
gen 16360
gen 16361
mp 87 16282 16362
intro 16363
* 3307 5
= 16365 1
* 1 18
* 5 3307
= 16368 1
+ 11840 64
+ 10501 10525
= 16371 1
+ 70 64
+ 148 10525
+ 148 1
= 16374 16375
spec 66 1 1608
spec 65 5 16377
refl 16373
law 16379
subst 16376 64 59 16378 16380
+ 1 10525
= 16371 16382
spec 65 17 16377
refl 16370
law 16385
subst 16383 11840 70 16384 16386
subst 16372 16373 77 16381 16387
* 5 113
+ 10501 59
= 16389 16390
spec 73 17 9918
spec 16391 5 16392
subst 16369 16370 77 16388 16393
* 3307 1
* 1 3307
= 16395 16396
spec 66 18 1608
spec 16397 1 16398
subst 16366 16367 77 16394 16399
gen 16400
gen 16401
gen 16402
mp 81 16364 16403
intro 16404
* 17 15495
* 17 193
+ 69 16407
= 16406 16408
imp 72 16409
all 16410
* 5 12485
+ 59 16296
= 16412 16413
ind 72
* 17 12455
= 16416 1
= 69 1
+ 59 0
+ 69 0
= 16420 16342
refl 16419
law 16422
subst 16421 0 16296 16311 16423
= 1 16420
add0 59
law 16426
subst 16425 16419 59 16427 16423
subst 16418 16419 16413 16424 16428
= 16416 70
refl 16412
law 16431
subst 16430 12485 1 12489 16432
subst 16417 59 16413 16429 16433
mp 16414 16415 16434
* 112 15509
= 16436 1
* 17 9
* 112 293
= 16439 1
+ 68 17
* 112 18
+ 16442 112
= 16443 1
+ 71 17
+ 479 148
+ 16446 112
= 16447 1
+ 70 17
+ 69 16449
+ 148 112
+ 479 16451
+ 479 1
= 16452 16453
* 112 6
= 1 16455
mulS 17 1
law 16457
refl 16407
law 16459
subst 16456 16407 16449 16458 16460
refl 16450
law 16462
subst 16454 16449 16407 16461 16463
+ 16446 1
+ 479 16375
= 16465 16466
+ 10496 5
+ 16468 1
+ 10496 8
= 16469 16470
all 16471
spec 23 69 1608
spec 16472 70 16473
spec 16467 17 16474
subst 16448 16450 16408 16464 16475
= 16443 1658
refl 16441
law 16478
subst 16477 68 71 1608 16479
subst 16444 16445 16408 16476 16480
mulS 17 8
law 16482
subst 16440 16441 16408 16481 16483
= 16436 425
addS 5 1
law 16486
refl 16406
law 16488
subst 16485 15495 9 16487 16489
subst 16437 16438 16408 16484 16490
intro 16491
gen 16492
mp 16411 16435 16493
gen 16494
gen 16495
mp 75 16405 16496
intro 16497
= 16284 14473
imp 65 16499
all 16500
= 16290 48
ind 65
= 16296 1
* 0 5
= 1 16505
spec 49 1 1608
refl 48
law 16508
subst 16506 48 0 16507 16509
subst 16504 0 48 16510 16301
mp 16502 16503 16511
= 16331 1
= 16328 1
+ 64 5
* 6 17
= 1 16516
spec 62 1 1608
spec 61 5 16518
refl 14473
law 16520
subst 16517 14473 16515 16519 16521
= 16328 42
refl 16326
law 16524
subst 16523 59 64 1608 16525
subst 16514 16515 14473 16522 16526
subst 16513 16326 14473 16527 16334
intro 16528
gen 16529
mp 16501 16512 16530
gen 16531
mp 67 16498 16532
intro 16533
* 6 193
+ 16284 193
= 16535 16536
imp 61 16537
all 16538
+ 16290 0
= 14595 16540
ind 61
= 14599 1
+ 16296 0
= 1 16544
add0 16290
law 16546
refl 16540
law 16548
subst 16545 16540 16290 16547 16549
subst 15266 16290 16540 16550 16304
subst 16543 0 16540 16551 14603
mp 16541 16542 16552
* 168 6
= 16554 1
+ 12704 168
= 16556 1
+ 60 6
+ 69 5
+ 16559 168
= 16560 1
+ 60 5
s 16562
+ 16559 17
s 16564
= 16565 1
+ 16326 1
s 16567
+ 16328 5
s 16569
= 16570 1
+ 16326 193
+ 16328 6
= 16573 15497
refl 16572
law 16575
subst 16574 16326 16284 16337 16576
= 1 16573
addS 16326 1
law 16579
subst 16578 16572 16568 16580 16576
subst 16571 16572 16536 16577 16581
= 16565 193
+ 16559 1
+ 16342 5
= 16584 16585
+ 573 1
+ 16453 5
= 16587 16588
all 16589
spec 29 59 1608
spec 16590 1 16591
spec 16586 5 16592
refl 16563
law 16594
subst 16583 16562 16567 16593 16595
subst 16566 16568 16536 16582 16596
addS 60 5
law 16598
subst 16561 16563 16536 16597 16599
= 16556 15501
subst 16601 58 60 1608 14721
subst 16557 16558 16536 16600 16602
mulS 6 1
law 16604
subst 16555 14719 16536 16603 16605
intro 16606
gen 16607
mp 16539 16553 16608
gen 16609
mp 63 16534 16610
intro 16611
* 51 193
= 16613 193
imp 56 16614
all 16615
* 51 0
= 16617 0
ind 56
mul0 51
law 16620
mp 16618 16619 16621
* 51 6
= 16623 1
+ 55 51
+ 223 51
= 16626 1
+ 55 0
s 16628
+ 223 0
s 16630
= 16631 1
s 55
= 224 193
refl 16633
law 16635
subst 16634 55 1 1608 16636
= 16631 193
add0 55
law 16639
refl 16629
law 16641
subst 16638 16628 55 16640 16642
subst 16632 16633 193 16637 16643
addS 55 0
law 16645
subst 16627 16629 193 16644 16646
mulS 51 1
law 16648
subst 16624 16625 193 16647 16649
intro 16650
gen 16651
mp 16616 16622 16652
mp 57 16612 16653
intro 16654
= 9864 1
+ 16290 1
+ 16296 5
= 16658 1
= 16658 13
refl 16657
law 16661
subst 16660 16290 0 16301 16662
subst 16659 2 1 16270 16663
mulS 1 0
law 16665
subst 16656 16657 1 16664 16666
gen 16667
mp 54 16655 16668
intro 16669
* 0 193
= 16671 0
imp 49 16672
all 16673
* 0 0
= 16675 0
ind 49
mul0 0
law 16678
mp 16676 16677 16679
* 0 6
= 16681 1
+ 48 0
+ 16505 0
= 16684 1
add0 48
law 16686
subst 16685 48 0 1608 16687
mulS 0 1
law 16689
subst 16682 16683 0 16688 16690
intro 16691
gen 16692
mp 16674 16680 16693
mp 50 16670 16694
intro 16695
= 113 25
imp 16697 3093
= 128 8
= 127 5
imp 16699 16700
all 16701
spec 40 17 1608
spec 16702 5 16703
spec 16698 1 16704
= 135 1
= 15555 1
spec 14 5 12481
subst 16707 13 8 16708 1608
subst 16706 42 8 16709 15591
mp 36 16705 16710
intro 16711
gen 16712
gen 16713
gen 16714
mp 47 16696 16715
intro 16716
+ 17 193
= 16718 15495
imp 16719 37
imp 38 16720
all 16721
= 12455 12485
imp 16723 104
ind 38
subst 16250 12485 1 12489 1608
subst 3038 12455 1 16726 15514
intro 16727
mp 16724 16725 16728
= 15551 9
inj 25 8
law 16731
+ 112 6
= 16733 1
subst 16734 15495 9 16487 1608
= 1 16733
addS 17 1
law 16737
refl 16718
law 16739
subst 16736 16718 15551 16738 16740
subst 15553 16718 9 16735 16741
mp 16730 16732 16742
mp 36 1608 16743
intro 16744
intro 16745
gen 16746
mp 16722 16729 16747
gen 16748
gen 16749
mp 41 16717 16750
intro 16751
+ 112 18
= 16753 1
+ 3307 5
= 16755 1
+ 6544 1
+ 17 112
+ 16758 1
= 16759 10571
spec 9771 17 9772
spec 16760 1 16761
= 16755 13
spec 1659 5 1660
refl 19
law 16765
subst 16763 18 6544 16764 16766
subst 16756 16757 31 16762 16767
= 1 16755
+ 3307 1
= 16770 10570
spec 10595 5 10596
spec 16771 1 16772
subst 16769 19 20 16773 16766
subst 16754 19 31 16768 16774
gen 16775
gen 16776
gen 16777
mp 35 16752 16778
intro 16779
+ 17 13
+ 135 17
= 1 16782
spec 10595 1 10596
spec 9770 5 16784
refl 26
law 16786
subst 16783 26 16781 16785 16787
= 16753 113
refl 20
law 16790
subst 16789 8 13 10078 16791
subst 16754 16781 26 16788 16792
subst 16756 20 26 16793 16773
gen 16794
gen 16795
gen 16796
mp 30 16780 16797
intro 16798
+ 18 193
+ 17 15495
= 16800 16801
imp 21 16802
all 16803
+ 8 0
+ 5 12485
= 16805 16806
ind 21
+ 18 0
= 16809 1
= 18 25
= 1 12455
refl 12485
law 16813
subst 16812 12485 1 12489 16814
subst 16811 1 12485 16815 3624
add0 8
law 16817
subst 16810 8 16806 16816 16818
mp 16807 16808 16819
+ 3307 6
= 16821 1
s 19
s 16755
= 16824 1
s 20
s 16753
= 16827 1
+ 17 9
+ 112 293
= 16830 113
= 1 15509
subst 16832 15495 9 16487 15525
refl 16829
law 16834
subst 16831 9 15495 16833 16835
= 1 16830
addS 17 8
law 16838
subst 16837 16829 16826 16839 16835
subst 16828 16829 16801 16836 16840
= 16824 193
refl 16823
law 16843
subst 16842 19 20 1608 16844
subst 16825 16826 16801 16841 16845
addS 18 1
law 16847
subst 16822 16823 16801 16846 16848
intro 16849
gen 16850
mp 16804 16820 16851
gen 16852
gen 16853
mp 24 16799 16854
intro 16855
= 15495 12427
imp 14 16857
all 16858
= 12485 2
ind 14
+ 0 5
= 1 16862
refl 2
law 16864
subst 16863 2 1 16270 16865
subst 16248 1 2 16866 12489
mp 16860 16861 16867
= 293 1
s 13
= 1 12430
spec 11 1 1608
spec 10 5 16872
subst 16871 12427 16870 16873 12501
= 293 193
refl 9
law 16876
subst 16875 8 13 1608 16877
subst 16869 16870 12427 16874 16878
subst 15510 9 12427 16879 16487
intro 16880
gen 16881
mp 16859 16868 16882
gen 16883
mp 16 16856 16884
intro 16885
+ 6 193
s 15495
= 16887 16888
imp 10 16889
all 16890
+ 193 0
= 16892 12486
ind 10
+ 6 0
= 16895 1
subst 15446 1 12485 16815 15471
add0 193
law 16898
subst 16896 193 12486 16897 16899
mp 16893 16894 16900
+ 168 6
= 16902 1
s 7
s 12433
= 16905 1
s 9
s 293
= 16908 193
refl 16907
law 16910
subst 16909 9 15495 16833 16911
= 16905 193
refl 16904
law 16914
subst 16913 7 9 1608 16915
subst 16906 16907 16888 16912 16916
addS 6 1
law 16918
subst 16903 16904 16888 16917 16919
intro 16920
gen 16921
mp 16891 16901 16922
gen 16923
mp 12 16886 16924
intro 16925
+ 0 193
= 16927 193
imp 3 16928
all 16929
+ 0 0
= 16931 0
ind 3
add0 0
law 16934
mp 16932 16933 16935
+ 0 6
= 16937 1
s 2
s 16862
= 16940 193
refl 16939
law 16942
subst 16941 2 1 1608 16943
addS 0 1
law 16945
subst 16938 16939 193 16944 16946
intro 16947
gen 16948
mp 16930 16936 16949
mp 4 16926 16950"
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
noncomputable def part4 := take Peanis.Theory.pa part3.rest 4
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 6
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1
    (link Peanis.Theory.pa target part1.rest 2 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 4 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 2 result7
    (link Peanis.Theory.pa target part7.rest 5 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 6 result10
    (link Peanis.Theory.pa target part10.rest 8 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = n0) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ (Nat.succ n5)) + n8) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))) → False)) → False) → False)) → False))))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = n0)) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ ((Nat.succ n0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n0) * n4))) + n1))))))))) → ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ (Nat.succ n5)) + n8) = (n0 + (Nat.succ 0)))) → (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n5))) * n4))) + (n6 + n7))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n4))) + n2))))))))) → (∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)))))))) :=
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
