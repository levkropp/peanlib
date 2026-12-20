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
= 42 1
imp 43 8
all 44
imp 45 8
s 12
+ 47 2
v n4
* 40 49
s 50
= 48 51
imp 52 8
all 53
imp 54 8
v n5
* 2 51
+ 57 12
= 56 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 55 63
imp 64 8
s 4
+ 66 2
* 41 49
s 68
= 67 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 4
= 56 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
+ 12 4
s 83
+ 84 2
s 41
* 86 49
s 87
= 85 88
imp 89 8
all 90
imp 91 8
* 2 88
+ 93 83
= 56 94
imp 95 8
all 96
imp 97 8
imp 98 8
imp 92 99
imp 100 8
imp 82 101
imp 65 102
imp 46 103
all 104
all 105
all 106
+ 40 2
= 108 25
imp 109 8
all 110
imp 111 8
+ 30 39
= 12 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 112 118
imp 119 8
imp 120 8
imp 107 121
imp 122 8
imp 123 8
imp 38 124
imp 125 8
imp 126 8
imp 21 127
imp 128 8
imp 129 8
all 130
imp 131 8
imp 132 8
all 133
imp 134 8
= 2 1
imp 135 136
all 137"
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
= 5 1
= 25 5
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 1
= 108 17
imp 109 89
all 110
imp 111 89
= 108 5
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 1
= 123 107
imp 124 89
all 125
imp 126 89
+ 122 17
+ 128 1
+ 107 5
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
* 122 17
+ 141 1
* 107 5
= 142 143
imp 144 89
all 145
imp 146 89
imp 103 147
imp 127 148
all 149
all 150
all 151
all 152
s 17
+ 154 1
= 155 6
imp 156 89
all 157
imp 158 89
imp 103 159
all 160
all 161
= 7 5
imp 163 89
all 164
imp 165 89
imp 166 89
all 167
= 1 0
imp 169 89
s 1
= 5 171
imp 172 89
all 173
imp 174 89
imp 170 175
all 176
imp 103 89
= 8 17
imp 179 89
all 180
imp 181 89
imp 178 182
all 183
all 184
imp 99 89
= 155 5
imp 187 89
all 188
imp 189 89
imp 186 190
imp 103 191
all 192
all 193
imp 182 99
imp 103 195
all 196
all 197
= 7 17
imp 199 89
all 200
imp 201 89
imp 178 202
all 203
all 204
s 122
+ 206 1
v n5
s 208
= 207 209
imp 210 89
all 211
imp 212 89
* 206 5
+ 214 107
= 215 208
* 206 1
+ 217 17
= 218 208
imp 219 182
imp 216 220
imp 213 221
all 222
all 223
all 224
all 225
all 226
all 227
s 107
= 155 229
imp 230 89
all 231
imp 232 89
* 229 1
+ 234 17
= 235 122
imp 236 89
all 237
imp 238 89
imp 239 89
imp 233 240
imp 241 89
= 7 229
imp 243 89
all 244
imp 245 89
+ 234 5
= 247 122
imp 248 89
all 249
imp 250 89
imp 251 89
imp 246 252
imp 253 89
imp 254 99
imp 242 255
all 256
all 257
all 258
all 259
* 154 107
s 261
= 7 262
imp 263 89
all 264
imp 265 89
* 1 262
+ 267 5
= 122 268
imp 269 89
all 270
imp 271 89
imp 272 89
imp 266 273
imp 274 89
* 262 1
+ 276 5
= 277 122
imp 278 89
all 279
imp 280 89
imp 281 89
imp 266 282
imp 283 89
imp 275 284
all 285
all 286
all 287
all 288
* 229 122
s 290
= 155 291
imp 292 89
all 293
imp 294 89
* 1 291
+ 296 17
= 208 297
imp 298 89
all 299
imp 300 89
imp 301 89
imp 295 302
imp 303 89
= 7 291
imp 305 89
all 306
imp 307 89
+ 296 5
= 208 309
imp 310 89
all 311
imp 312 89
imp 313 89
imp 308 314
imp 315 89
imp 316 99
imp 304 317
all 318
all 319
all 320
all 321
all 322
+ 51 1
* 51 5
s 325
= 324 326
imp 327 89
all 328
imp 329 89
* 1 326
+ 331 0
= 17 332
imp 333 89
all 334
imp 335 89
imp 336 89
imp 330 337
imp 338 89
s 51
+ 340 1
* 340 5
s 342
= 341 343
imp 344 89
all 345
imp 346 89
* 1 343
+ 348 51
= 17 349
imp 350 89
all 351
imp 352 89
imp 353 89
imp 347 354
imp 355 89
s 229
+ 357 1
= 358 51
imp 359 89
all 360
imp 361 89
* 357 122
s 363
= 7 364
imp 365 89
all 366
imp 367 89
* 1 364
+ 369 5
= 208 370
imp 371 89
all 372
imp 373 89
imp 374 89
imp 368 375
imp 376 89
s 18
+ 378 1
s 357
* 380 122
s 381
= 379 382
imp 383 89
all 384
imp 385 89
* 1 382
+ 387 18
= 208 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 377 395
imp 304 396
imp 362 397
all 398
all 399
all 400
+ 229 1
= 402 343
imp 403 89
all 404
imp 405 89
+ 348 107
= 17 407
imp 408 89
all 409
imp 410 89
imp 411 89
imp 406 412
imp 413 89
imp 414 89
imp 401 415
imp 416 89
imp 417 89
imp 356 418
imp 419 89
imp 420 89
imp 339 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
hyp
= 5 51
= 17 51
* 340 17
s 432
= 207 433
imp 434 89
all 435
imp 436 89
* 1 433
+ 438 122
= 107 439
imp 440 89
all 441
imp 442 89
imp 443 89
imp 437 444
imp 445 89
= 7 433
imp 447 89
all 448
imp 449 89
+ 438 5
= 107 451
imp 452 89
all 453
imp 454 89
imp 455 89
imp 450 456
imp 457 89
= 107 1
imp 458 459
imp 446 460
* 340 107
s 462
= 155 463
imp 464 89
all 465
imp 466 89
* 1 463
+ 468 17
= 122 469
imp 470 89
all 471
imp 472 89
imp 473 89
imp 467 474
imp 475 89
= 7 463
imp 477 89
all 478
imp 479 89
+ 468 5
= 122 481
imp 482 89
all 483
imp 484 89
imp 485 89
imp 480 486
imp 487 89
imp 488 99
imp 476 489
all 490
v n6
= 492 297
imp 493 89
all 494
imp 495 89
imp 496 89
imp 295 497
imp 498 89
= 492 309
imp 500 89
all 501
imp 502 89
imp 503 89
imp 308 504
imp 505 89
imp 506 99
imp 499 507
all 508
all 509
all 510
spec 322 5 429
spec 511 1 512
spec 320 51 513
spec 491 17 514
spec 461 51 515
mp 414 516 429
mp 356 517 429
intro 518
mp 414 429 429
intro 520
intro 521
mp 416 429 522
intro 523
dne 524
mp 414 519 525
intro 526
mp 401 429 429
intro 528
intro 529
mp 416 429 530
intro 531
dne 532
mp 401 527 533
intro 534
mp 417 429 429
intro 536
intro 537
mp 419 429 538
intro 539
dne 540
mp 417 535 541
intro 542
mp 356 429 429
intro 544
intro 545
mp 419 429 546
intro 547
dne 548
mp 356 543 549
intro 550
mp 420 429 429
intro 552
intro 553
mp 422 429 554
intro 555
dne 556
mp 420 551 557
intro 558
mp 339 429 429
intro 560
intro 561
mp 422 429 562
intro 563
dne 564
mp 339 559 565
intro 566
mp 423 567 429
mp 431 429 568
intro 569
gen 570
mp 425 429 571
intro 572
dne 573
mp 430 429 574
intro 575
gen 576
mp 428 429 577
intro 578
dne 579
intro 580
gen 581
intro 582
* 291 1
+ 584 5
= 585 208
imp 586 89
all 587
imp 588 89
imp 589 89
imp 308 590
imp 591 89
+ 584 17
= 593 208
imp 594 89
all 595
imp 596 89
imp 597 89
imp 295 598
imp 599 89
* 206 208
s 601
= 402 602
imp 603 89
all 604
imp 605 89
* 602 1
+ 607 107
= 608 492
imp 609 89
all 610
imp 611 89
imp 612 89
imp 606 613
imp 614 89
= 7 602
imp 616 89
all 617
imp 618 89
+ 607 5
= 620 492
imp 621 89
all 622
imp 623 89
imp 624 89
imp 619 625
imp 626 89
= 17 1
imp 627 628
imp 615 629
* 209 492
s 631
= 155 632
imp 633 89
all 634
imp 635 89
* 632 1
+ 637 17
v n7
= 638 639
imp 640 89
all 641
imp 642 89
imp 643 89
imp 636 644
imp 645 89
= 7 632
imp 647 89
all 648
imp 649 89
+ 637 5
= 651 639
imp 652 89
all 653
imp 654 89
imp 655 89
imp 650 656
imp 657 89
imp 658 99
imp 646 659
all 660
v n8
= 235 662
imp 663 89
all 664
imp 665 89
imp 666 89
imp 233 667
imp 668 89
= 247 662
imp 670 89
all 671
imp 672 89
imp 673 89
imp 246 674
imp 675 89
imp 676 99
imp 669 677
all 678
all 679
spec 259 122 429
spec 680 261 681
spec 661 5 682
spec 630 1 683
* 1 602
+ 685 5
= 492 686
imp 687 89
all 688
imp 689 89
imp 690 89
imp 619 691
imp 692 89
imp 693 627
* 154 492
s 695
= 7 696
imp 697 89
all 698
imp 699 89
* 1 696
+ 701 5
= 639 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 700 707
imp 708 89
* 696 1
+ 710 5
= 711 639
imp 712 89
all 713
imp 714 89
imp 715 89
imp 700 716
imp 717 89
imp 709 718
all 719
= 662 268
imp 721 89
all 722
imp 723 89
imp 724 89
imp 266 725
imp 726 89
= 277 662
imp 728 89
all 729
imp 730 89
imp 731 89
imp 266 732
imp 733 89
imp 727 734
all 735
all 736
spec 288 122 429
spec 737 107 738
spec 720 17 739
spec 694 5 740
mp 304 741 429
mp 600 684 742
spec 694 1 740
mp 316 744 429
mp 592 743 745
intro 746
intro 747
gen 748
gen 749
gen 750
gen 751
gen 752
mp 323 583 753
intro 754
mp 266 429 429
intro 756
intro 757
mp 274 429 758
intro 759
dne 760
mp 266 429 761
mp 272 429 429
intro 763
intro 764
mp 274 429 765
intro 766
dne 767
spec 595 1 429
* 291 5
+ 770 17
= 771 1
= 1 208
refl 122
law 774
subst 773 122 268 429 775
= 771 42
= 584 296
spec 66 262 429
spec 778 1 779
refl 277
law 781
subst 777 276 267 780 782
subst 772 268 122 776 783
mp 278 769 784
intro 785
mp 597 429 786
intro 787
gen 788
mp 271 768 789
intro 790
dne 791
mp 281 762 792
intro 793
intro 794
gen 795
gen 796
gen 797
gen 798
mp 289 755 799
intro 800
imp 219 89
all 802
= 107 17
+ 214 17
= 215 805
+ 1 122
+ 1 107
= 807 808
= 122 107
imp 809 810
+ 1 208
= 812 13
= 208 5
imp 813 814
all 815
spec 46 107 429
spec 816 17 817
spec 811 214 818
* 209 17
+ 820 122
= 821 1
= 492 1
* 209 1
+ 824 107
+ 820 107
= 825 826
= 1 5
= 1 17
= 8 107
imp 830 89
all 831
imp 832 89
imp 833 628
imp 116 834
spec 197 5 429
spec 835 1 836
= 402 209
imp 838 89
all 839
imp 840 89
s 492
= 207 842
imp 843 89
all 844
imp 845 89
* 209 5
+ 847 107
= 848 492
+ 824 122
= 850 492
imp 851 182
imp 849 852
imp 846 853
+ 209 1
s 639
= 855 856
imp 857 89
all 858
imp 859 89
* 842 5
+ 861 122
= 862 639
* 842 1
+ 864 208
= 865 639
imp 866 182
imp 863 867
imp 860 868
all 869
+ 842 1
s 662
= 871 872
imp 873 89
all 874
imp 875 89
* 856 5
+ 877 208
= 878 662
* 856 1
+ 880 17
= 881 662
imp 882 182
imp 879 883
imp 876 884
all 885
all 886
v n9
s 888
= 207 889
imp 890 89
all 891
imp 892 89
* 872 5
+ 894 107
= 895 888
* 872 1
+ 897 17
= 898 888
imp 899 182
imp 896 900
imp 893 901
all 902
all 903
all 904
v n10
= 215 906
= 218 906
imp 908 182
imp 907 909
imp 213 910
all 911
all 912
all 913
all 914
spec 227 208 429
spec 915 122 916
spec 905 17 917
spec 887 107 918
spec 870 1 919
spec 854 5 920
mp 841 921 429
mp 219 922 429
mp 216 923 429
mp 103 837 924
= 855 842
imp 926 89
all 927
imp 928 89
= 821 492
= 825 492
imp 931 833
imp 930 932
imp 929 933
= 871 856
imp 935 89
all 936
imp 937 89
+ 861 208
= 939 639
+ 864 122
= 941 639
imp 942 182
imp 940 943
imp 938 944
all 945
+ 856 1
= 947 872
imp 948 89
all 949
imp 950 89
+ 877 492
= 952 662
imp 953 883
imp 951 954
all 955
all 956
spec 905 107 917
spec 957 17 958
spec 946 5 959
spec 934 1 960
mp 213 961 429
mp 216 962 429
mp 219 963 429
mp 182 925 964
refl 5
law 966
subst 829 5 1 965 967
refl 1
law 969
subst 828 1 5 968 970
refl 805
law 972
subst 827 5 1 971 973
= 1 848
refl 218
law 976
subst 975 218 208 429 977
subst 823 218 805 974 978
subst 822 208 805 979 429
mp 806 819 980
mp 804 429 981
intro 982
gen 983
mp 803 429 984
intro 985
dne 986
mp 37 429 987
intro 988
gen 989
mp 238 429 990
intro 991
dne 992
intro 993
mp 251 429 429
intro 995
intro 996
mp 253 429 997
intro 998
dne 999
mp 251 994 1000
intro 1001
mp 246 429 429
intro 1003
intro 1004
mp 253 429 1005
intro 1006
dne 1007
mp 246 1002 1008
intro 1009
mp 254 1010 429
intro 1011
mp 239 429 429
intro 1013
intro 1014
mp 241 429 1015
intro 1016
dne 1017
mp 239 1012 1018
intro 1019
mp 233 429 429
intro 1021
intro 1022
mp 241 429 1023
intro 1024
dne 1025
mp 233 1020 1026
intro 1027
mp 242 1028 429
intro 1029
intro 1030
gen 1031
gen 1032
gen 1033
gen 1034
mp 260 801 1035
intro 1036
s 821
+ 1038 1
= 1039 821
imp 1040 89
all 1041
imp 1042 89
spec 167 215 429
+ 848 1
= 1045 821
imp 1046 89
all 1047
imp 1048 89
= 1039 848
imp 1050 89
all 1051
imp 1052 89
* 842 107
+ 1054 208
s 1055
+ 1056 1
* 842 17
+ 1058 122
= 1057 1059
imp 1060 89
all 1061
imp 1062 89
+ 1059 1
= 1064 5
imp 1065 89
all 1066
imp 1067 89
= 1057 5
imp 1069 89
all 1070
imp 1071 89
imp 1068 1072
imp 1063 1073
* 856 122
+ 1075 492
s 1076
+ 1077 1
= 1078 17
imp 1079 89
all 1080
imp 1081 89
= 1078 5
imp 1083 89
all 1084
imp 1085 89
imp 103 1086
imp 1082 1087
all 1088
s 215
spec 120 1090 429
spec 1089 218 1091
spec 1074 215 1092
+ 820 209
+ 1094 1
= 1095 848
imp 1096 89
all 1097
imp 1098 89
= 1039 1094
imp 1100 89
all 1101
imp 1102 89
+ 1054 842
= 1057 1104
imp 1105 89
all 1106
imp 1107 89
+ 1104 1
= 1109 5
imp 1110 89
all 1111
imp 1112 89
imp 1113 1072
imp 1108 1114
+ 214 206
spec 1089 1116 1091
spec 1115 218 1117
+ 820 206
+ 1119 1
= 1120 1094
imp 1121 89
all 1122
imp 1123 89
= 1039 1119
imp 1125 89
all 1126
imp 1127 89
+ 1054 209
= 1057 1129
imp 1130 89
all 1131
imp 1132 89
+ 1129 1
= 1134 5
imp 1135 89
all 1136
imp 1137 89
imp 1138 1072
imp 1133 1139
+ 214 229
spec 1089 1141 1091
spec 1140 1116 1142
= 1090 1141
= 1038 1
imp 1145 1072
spec 105 1090 429
spec 1146 1141 1147
= 1 1119
addS 214 107
law 1150
refl 1141
law 1152
subst 1149 1141 1090 1151 1153
mp 1144 1148 1154
mp 1128 1143 1155
+ 820 1
= 1157 820
imp 1158 89
all 1159
imp 1160 89
+ 1054 1
= 1162 1054
imp 1163 89
all 1164
imp 1165 89
= 855 5
imp 1167 89
all 1168
imp 1169 89
+ 1054 5
= 1134 1171
imp 1172 89
all 1173
imp 1174 89
imp 1170 1175
imp 1166 1176
+ 1075 1
= 1178 1075
imp 1179 89
all 1180
imp 1181 89
+ 1075 17
+ 1183 1
+ 1075 5
= 1184 1185
imp 1186 89
all 1187
imp 1188 89
imp 103 1189
imp 1182 1190
all 1191
* 872 208
+ 1193 1
= 1194 107
imp 1195 89
all 1196
imp 1197 89
+ 1193 17
+ 1199 1
= 1200 130
imp 1201 89
all 1202
imp 1203 89
imp 103 1204
imp 1198 1205
all 1206
all 1207
spec 139 214 429
spec 1208 214 1209
spec 1192 229 1210
spec 1177 206 1211
spec 92 214 429
mp 1161 1212 1213
mp 213 1214 429
mp 1124 1156 1215
mp 1103 1118 1216
+ 847 1
= 1218 848
imp 1219 89
all 1220
imp 1221 89
= 1095 847
imp 1223 89
all 1224
imp 1225 89
= 1109 1058
imp 1227 89
all 1228
imp 1229 89
+ 1058 1
= 1231 5
imp 1232 89
all 1233
imp 1234 89
imp 1235 1113
imp 1230 1236
+ 1075 856
+ 1238 1
= 1239 17
imp 1240 89
all 1241
imp 1242 89
= 1239 5
imp 1244 89
all 1245
imp 1246 89
imp 103 1247
imp 1243 1248
all 1249
spec 120 1116 429
spec 1250 217 1251
spec 1237 218 1252
* 209 154
+ 1254 1
= 1255 847
imp 1256 89
all 1257
imp 1258 89
= 1095 1254
imp 1260 89
all 1261
imp 1262 89
* 842 229
= 1109 1264
imp 1265 89
all 1266
imp 1267 89
+ 1264 1
= 1269 5
imp 1270 89
all 1271
imp 1272 89
imp 1273 1113
imp 1268 1274
* 206 6
spec 1250 1276 1251
spec 1275 217 1277
= 1116 1276
= 1094 1
imp 1280 1113
spec 105 1116 429
spec 1281 1276 1282
= 1 1254
mulS 206 5
law 1285
refl 1276
law 1287
subst 1284 1276 1116 1286 1288
mp 1279 1283 1289
mp 1263 1278 1290
= 855 209
imp 1292 89
all 1293
imp 1294 89
= 871 842
imp 1296 89
all 1297
imp 1298 89
= 402 5
imp 1300 89
all 1301
imp 1302 89
= 1269 861
imp 1304 89
all 1305
imp 1306 89
imp 1303 1307
imp 1299 1308
= 947 856
imp 1310 89
all 1311
imp 1312 89
* 856 17
+ 1314 1
= 1315 877
imp 1316 89
all 1317
imp 1318 89
imp 103 1319
imp 1313 1320
all 1321
+ 872 1
= 1323 107
imp 1324 89
all 1325
imp 1326 89
* 872 17
+ 1328 1
= 1329 143
imp 1330 89
all 1331
imp 1332 89
imp 103 1333
imp 1327 1334
all 1335
all 1336
spec 152 206 429
spec 1337 206 1338
spec 1322 6 1339
spec 1309 1 1340
spec 92 206 429
mp 1295 1341 1342
mp 190 1343 429
mp 1259 1291 1344
mp 1226 1253 1345
= 218 218
spec 1220 17 429
mp 1347 1348 977
intro 1349
mp 1222 1346 1350
mp 1099 1217 1351
mp 1053 1093 1352
= 218 215
= 848 1
imp 1355 1068
spec 105 218 429
spec 1356 215 1357
= 1 821
refl 215
law 1360
subst 1359 215 208 429 1361
subst 1355 208 215 1362 429
mp 1354 1358 1363
mp 1049 1353 1364
mp 1043 1044 1365
intro 1366
imp 182 89
spec 204 1 429
spec 203 5 1369
mp 1368 1370 429
mp 190 1367 1371
intro 1372
dne 1373
intro 1374
intro 1375
intro 1376
gen 1377
gen 1378
gen 1379
gen 1380
gen 1381
gen 1382
mp 228 1037 1383
intro 1384
imp 828 89
spec 193 1 429
spec 192 5 1387
imp 116 89
imp 1389 833
spec 184 5 429
spec 1390 1 1391
mp 178 1392 429
mp 182 1388 1393
imp 628 116
spec 105 5 429
spec 1395 1 1396
subst 828 1 5 429 970
mp 99 1397 1398
mp 103 429 1399
intro 1400
mp 1386 1394 1401
intro 1402
gen 1403
gen 1404
mp 205 1385 1405
intro 1406
= 155 17
imp 1408 89
all 1409
imp 1410 89
spec 167 5 429
= 402 17
imp 1413 89
all 1414
imp 1415 89
imp 103 1303
imp 1416 1417
= 207 17
imp 1419 89
all 1420
imp 1421 89
= 207 5
imp 1423 89
all 1424
imp 1425 89
imp 103 1426
imp 1422 1427
all 1428
spec 120 6 429
spec 1429 1 1430
spec 1418 5 1431
imp 628 89
imp 1433 1303
imp 116 1434
spec 193 5 429
spec 1435 1 1436
mp 103 1437 429
mp 186 1438 429
mp 190 1432 1439
mp 182 1440 429
mp 1411 1412 1441
intro 1442
dne 1443
intro 1444
intro 1445
gen 1446
gen 1447
mp 198 1407 1448
intro 1449
spec 176 1 429
mp 170 1451 429
= 207 107
imp 1453 89
all 1454
imp 1455 89
spec 1454 1 429
+ 206 5
= 1458 1
= 1 107
= 1 128
refl 130
law 1462
subst 1461 130 17 429 1463
refl 17
law 1465
subst 1460 17 130 1464 1466
= 1458 123
subst 829 5 171 429 967
+ 51 808
+ 107 171
+ 122 6
= 1 1472
= 1472 1
+ 107 324
+ 51 5
+ 122 1476
= 1477 1
+ 51 108
+ 122 5
+ 51 1480
= 1481 324
= 123 807
spec 15 107 429
spec 1483 1 1484
refl 1479
law 1486
subst 1482 108 808 1485 1487
+ 122 324
+ 51 123
= 1489 1490
+ 208 8
+ 208 1
+ 5 1493
= 1492 1494
all 1495
spec 34 107 429
spec 1496 51 1497
spec 1491 1 1498
subst 1478 1479 1470 1488 1499
= 1472 123
= 6 1
+ 1 51
spec 15 1 429
spec 14 51 1504
+ 5 51
= 1 1506
= 1506 1
+ 1 0
s 1509
+ 5 0
s 1511
= 1512 171
add0 1
law 1514
refl 1510
law 1516
subst 1513 1509 1 1515 1517
addS 1 0
law 1519
subst 1508 1510 171 1518 1520
refl 1503
law 1522
subst 1507 1503 171 1521 1523
subst 1502 1503 324 1505 1524
refl 1471
law 1526
subst 1501 171 324 1525 1527
subst 1474 1475 1470 1500 1528
subst 1473 1471 1470 1529 1527
+ 51 107
+ 1531 1
+ 51 122
+ 1533 5
= 1534 1
+ 1533 1
= 1536 1490
+ 1476 1
+ 51 8
= 1538 1539
all 1540
spec 23 51 429
spec 1541 107 1542
spec 1537 1 1543
subst 1535 1479 1470 1488 1544
= 1458 13
= 206 1
+ 107 51
spec 1483 51 1484
+ 122 51
= 1 1550
= 1550 1
+ 107 0
s 1553
+ 122 0
s 1555
= 1556 171
add0 107
law 1558
refl 1554
law 1560
subst 1557 1553 107 1559 1561
addS 107 0
law 1563
subst 1552 1554 229 1562 1564
refl 1548
law 1566
subst 1551 1548 229 1565 1567
subst 1547 1548 1531 1549 1568
refl 402
law 1570
subst 1546 229 1531 1569 1571
subst 1459 1532 1470 1545 1572
subst 1459 1470 1471 1530 1573
subst 1468 171 5 1469 1574
subst 1459 130 17 1467 1575
mp 1413 1457 1576
intro 1577
mp 1456 429 1578
intro 1579
gen 1580
mp 174 1452 1581
intro 1582
dne 1583
mp 1416 429 1584
intro 1585
= 107 108
subst 828 1 0 429 970
= 1 1553
+ 17 0
add0 17
law 1591
refl 1590
law 1593
subst 1589 1590 17 1592 1594
subst 1587 0 1 1588 1595
subst 459 25 5 429 1596
mp 37 429 1597
intro 1598
dne 1599
mp 1416 429 1600
intro 1601
mp 170 1586 1602
intro 1603
dne 1604
mp 1416 429 1605
intro 1606
gen 1607
mp 102 429 1608
intro 1609
dne 1610
intro 1611
intro 1612
gen 1613
gen 1614
mp 194 1450 1615
intro 1616
imp 190 89
= 8 154
imp 1619 89
all 1620
imp 1621 89
imp 1618 1622
all 1623
imp 184 1624
all 1625
imp 97 89
= 8 0
imp 1628 89
all 1629
imp 1630 89
imp 1627 1631
all 1632
ind 184
spec 97 1 429
mp 97 429 1635
intro 1636
dne 1637
intro 1638
gen 1639
mp 1633 1634 1640
= 25 229
imp 1642 89
all 1643
imp 1644 89
= 8 206
imp 1646 89
all 1647
imp 1648 89
spec 161 1 429
spec 160 17 1650
= 123 5
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
= 8 122
imp 1657 89
all 1658
imp 1659 89
imp 1656 1660
spec 1661 1 429
= 207 6
imp 1663 89
all 1664
imp 1665 89
imp 1655 1666
spec 161 17 429
spec 1667 1 1668
mp 116 1669 429
subst 1426 171 5 1469 1670
mp 1416 429 1671
intro 1672
mp 1389 1662 1673
mp 833 1651 1674
subst 1649 171 5 1469 1675
mp 1645 429 1676
intro 1677
gen 1678
mp 174 1452 1679
intro 1680
dne 1681
mp 1622 429 1682
intro 1683
= 8 229
imp 1685 89
all 1686
imp 1687 89
spec 97 6 429
subst 1688 0 1 1588 1689
mp 1622 429 1690
intro 1691
mp 170 1684 1692
intro 1693
dne 1694
intro 1695
gen 1696
intro 1697
gen 1698
mp 1626 1641 1699
mp 185 1617 1700
intro 1701
= 171 0
imp 1703 89
= 6 171
imp 1705 89
all 1706
imp 1707 89
imp 1704 1708
imp 176 1709
all 1710
= 0 0
imp 1712 89
= 0 171
imp 1714 89
all 1715
imp 1716 89
imp 1713 1717
ind 176
refl 0
law 1720
mp 1712 429 1721
intro 1722
dne 1723
intro 1724
mp 1718 1719 1725
= 171 171
spec 1706 1 429
refl 171
law 1729
mp 1727 1728 1730
intro 1731
intro 1732
intro 1733
gen 1734
mp 1711 1726 1735
mp 177 1702 1736
intro 1737
nz 1
law 1739
+ 5 171
= 1741 1511
+ 1 6
= 1743 1509
= 6 0
imp 1744 1745
+ 1 154
= 1747 13
= 154 5
imp 1748 1749
all 1750
spec 46 171 429
spec 1751 0 1752
spec 1746 5 1753
+ 17 6
= 1755 1
+ 154 5
= 1757 1
= 1 1590
add0 5
law 1760
refl 1511
law 1762
subst 1759 1511 5 1761 1763
subst 1758 5 1511 1764 429
+ 51 13
= 1 1757
+ 51 17
+ 1768 5
= 1769 1
+ 51 18
= 1771 324
= 25 42
spec 15 5 429
spec 1773 1 1774
refl 1539
law 1776
subst 1772 8 13 1775 1777
+ 1768 1
+ 51 25
= 1779 1780
spec 1541 5 1542
spec 1781 1 1782
subst 1770 1539 1766 1778 1783
= 1757 13
= 154 1
spec 1773 51 1774
+ 17 51
= 1 1788
= 1788 1
s 1590
= 1791 171
refl 1512
law 1793
subst 1792 1511 5 1761 1794
addS 5 0
law 1796
subst 1790 1512 6 1795 1797
refl 1506
law 1799
subst 1789 1506 6 1798 1800
subst 1786 1506 1476 1787 1801
refl 7
law 1803
subst 1785 6 1476 1802 1804
subst 1758 1538 1766 1784 1805
subst 1767 7 1766 1806 1804
+ 5 324
+ 17 1476
= 1809 1
+ 17 324
= 1811 1780
+ 107 8
+ 5 108
= 1813 1814
all 1815
spec 34 5 429
spec 1816 51 1817
spec 1812 1 1818
subst 1810 1539 1766 1778 1819
= 1755 25
refl 1741
law 1822
subst 1821 171 324 1525 1823
subst 1756 1808 1766 1820 1824
subst 1756 1766 7 1807 1825
subst 1756 7 1511 1765 1826
mp 1742 1754 1827
mp 1703 1740 1828
mp 89 429 1829
intro 1830
gen 1831
mp 165 429 1832
intro 1833
dne 1834
intro 1835
gen 1836
mp 168 1738 1837
intro 1838
= 402 154
imp 1840 89
all 1841
imp 1842 89
spec 1841 1 429
+ 229 5
= 1845 171
= 1 130
refl 25
law 1848
subst 1847 25 5 429 1849
subst 829 5 25 1850 967
= 1845 1
+ 51 42
s 25
s 130
= 1 1855
= 1855 1
+ 42 51
+ 5 107
+ 1859 51
= 1860 1
+ 1 1768
= 1808 1539
spec 34 1 429
spec 33 51 1864
spec 1863 17 1865
+ 1 1788
+ 5 1548
= 1868 8
= 108 808
spec 15 17 429
spec 1870 51 1871
refl 1867
law 1873
subst 1869 1788 1768 1872 1874
+ 1859 1
= 1876 1814
spec 23 1 429
spec 22 17 1878
spec 1877 51 1879
subst 1861 1867 1862 1875 1880
subst 1861 1862 1853 1866 1881
s 42
= 1 1860
+ 42 0
s 1885
+ 1859 0
s 1887
= 1888 171
add0 42
law 1890
refl 1886
law 1892
subst 1889 1885 42 1891 1893
addS 42 0
law 1895
subst 1861 1886 1883 1894 1896
refl 1858
law 1898
subst 1884 1858 1883 1897 1899
= 1855 171
spec 1870 1 1871
refl 1854
law 1903
subst 1901 25 42 1902 1904
subst 1857 1883 1858 1900 1905
subst 1857 1858 1853 1882 1906
subst 1856 1854 1853 1907 1904
+ 1531 5
= 1909 1
+ 51 130
= 1911 324
refl 1780
law 1913
subst 1912 25 42 1902 1914
= 1532 1479
spec 1541 17 1542
spec 1916 1 1917
subst 1910 1780 1853 1915 1918
= 1845 13
= 229 1
= 1 1548
= 1548 1
= 1554 171
refl 1791
law 1925
subst 1924 1590 17 1592 1926
addS 17 0
law 1928
subst 1923 1791 154 1927 1929
refl 1788
law 1931
subst 1922 1788 154 1930 1932
subst 1921 1788 1768 1872 1933
refl 155
law 1935
subst 1920 154 1768 1934 1936
subst 1852 1779 1853 1919 1937
subst 1852 1853 1854 1908 1938
subst 1846 25 5 1851 1939
mp 156 1844 1940
intro 1941
mp 1843 429 1942
intro 1943
gen 1944
mp 102 429 1945
intro 1946
dne 1947
intro 1948
gen 1949
gen 1950
mp 162 1839 1951
intro 1952
* 208 107
+ 1954 1
= 1955 141
imp 1956 89
all 1957
imp 1958 89
* 492 122
+ 1960 1
= 1961 1954
imp 1962 89
all 1963
imp 1964 89
* 5 107
* 122 1
+ 1966 1967
+ 1954 1968
= 1969 141
spec 1963 1968 429
* 17 122
+ 1972 64
+ 1960 1973
* 1 107
= 1974 1975
+ 208 5
+ 492 17
= 1 1978
refl 1977
law 1980
subst 1979 1977 122 429 1981
subst 773 122 1977 1982 775
* 1978 5
+ 1972 1984
+ 1960 1985
* 1978 1
= 1986 1987
= 1 1480
refl 108
law 1990
subst 1989 108 17 429 1991
subst 1460 17 108 1992 1466
= 1986 1
* 1 208
* 107 208
+ 1966 1996
+ 1995 1997
+ 64 1998
* 1977 108
* 1978 1480
= 1 2001
= 2001 1
+ 5 208
* 2004 808
+ 17 492
+ 5 122
* 2006 2007
= 2008 1
+ 64 1966
+ 1995 1996
+ 2010 2011
* 5 17
+ 2013 1972
* 5 492
* 122 492
+ 2015 2016
+ 2014 2017
= 2018 1
+ 1966 2011
+ 64 2020
+ 1972 2017
+ 2013 2022
+ 2013 1
= 2023 2024
+ 2015 1
+ 1972 2026
+ 1972 1
+ 2015 2028
= 2027 2029
+ 1996 8
+ 1996 1
+ 5 2032
= 2031 2033
all 2034
spec 34 1966 429
spec 2035 1995 2036
spec 2030 1996 2037
refl 2021
law 2039
subst 2025 2020 1998 2038 2040
+ 2014 1
+ 2013 2028
= 2042 2043
* 17 107
+ 2045 5
+ 2046 1
+ 2045 8
= 2047 2048
all 2049
spec 23 64 429
spec 2050 1966 2051
spec 2044 2011 2052
subst 2019 2021 1999 2041 2053
* 5 808
* 208 808
+ 2055 2056
* 17 2007
* 492 2007
+ 2058 2059
= 2060 1
+ 2010 2056
+ 2014 2059
= 2063 2042
= 2059 1
* 208 1
+ 2066 1954
* 492 5
+ 2068 1960
= 2069 1
+ 1995 1954
+ 2015 1960
= 2072 2026
* 492 1
* 1 492
= 2074 2075
spec 66 208 429
spec 2076 107 2077
refl 2071
law 2079
subst 2073 1954 1996 2078 2080
+ 1 1960
= 2069 2082
spec 2076 1 2077
refl 2067
law 2085
subst 2083 2066 1995 2084 2086
subst 2070 2071 2011 2081 2087
* 492 8
+ 2068 2074
= 2089 2090
* 639 8
* 639 5
* 639 1
+ 2093 2094
= 2092 2095
all 2096
spec 74 208 429
spec 2097 1 2098
spec 2091 107 2099
subst 2065 2067 2011 2088 2100
refl 2062
law 2102
subst 2064 2056 2011 2101 2103
+ 1 2059
= 2060 2105
= 2058 1
+ 59 1966
+ 69 1972
+ 1 1972
= 2109 2110
* 1 17
= 70 2112
spec 66 5 429
spec 2113 1 2114
refl 2108
law 2116
subst 2111 59 64 2115 2117
* 107 8
* 107 1
+ 143 2120
= 2119 2121
all 2122
spec 74 5 429
spec 2123 1 2124
spec 72 107 2125
subst 2107 2108 2010 2118 2126
refl 2057
law 2128
subst 2106 2055 2010 2127 2129
subst 2061 2062 2012 2104 2130
* 2006 1
+ 70 2074
= 2132 2133
* 130 1
+ 2120 59
= 2135 2136
all 2137
spec 80 5 429
spec 2138 208 2139
spec 2134 808 2140
subst 2009 2057 2012 2131 2141
subst 2009 2012 1999 2054 2142
* 2004 108
* 2006 1480
= 2145 2132
refl 2144
law 2147
subst 2146 108 808 1485 2148
* 1 1480
= 2001 2150
+ 492 1
+ 1 492
= 2152 2153
spec 15 208 429
spec 2154 5 2155
refl 2000
law 2157
subst 2151 1977 2004 2156 2158
subst 2003 2144 2005 2149 2159
subst 2003 2005 1999 2143 2160
subst 2002 2000 1999 2161 2158
+ 1995 1966
+ 64 2163
+ 1996 2164
+ 2015 1972
+ 2013 2166
+ 2016 2167
= 2168 1
+ 1996 2163
+ 64 2170
+ 2016 2166
+ 2013 2172
= 2173 2024
= 2172 1
+ 1996 1966
+ 1995 2176
+ 2016 1972
+ 2015 2178
= 2179 2026
+ 2016 1
+ 1 2016
= 2181 2182
spec 15 1996 429
spec 2183 1966 2184
refl 2177
law 2186
subst 2180 2176 1997 2185 2187
+ 2016 2026
+ 2015 2181
= 2189 2190
* 208 639
+ 2192 8
+ 2192 1
+ 5 2194
= 2193 2195
all 2196
spec 34 1996 429
spec 2197 1995 2198
spec 2191 1966 2199
subst 2175 2177 1998 2188 2200
refl 2171
law 2202
subst 2174 2170 1998 2201 2203
+ 2016 2024
+ 2013 2181
= 2205 2206
spec 2197 64 2198
spec 2207 2163 2208
subst 2169 2171 1999 2204 2209
* 1977 1
+ 1966 2211
+ 1996 2212
+ 2016 1985
= 2214 2181
= 1985 1
+ 64 1995
+ 1966 2217
+ 2013 2015
+ 1972 2219
= 2220 1
+ 1966 1995
+ 64 2222
+ 1972 2015
+ 2013 2224
= 2225 2024
= 2028 2110
spec 15 1966 429
spec 2227 1995 2228
refl 2223
law 2230
subst 2226 2222 2163 2229 2231
+ 1972 2024
= 2233 2043
spec 2035 64 2036
spec 2234 1995 2235
subst 2221 2223 2164 2232 2236
= 1985 2028
= 1984 1
* 2004 1
* 2006 5
= 2241 1
+ 59 2066
+ 69 2068
= 2244 1
+ 64 2066
+ 2013 2068
= 2247 2024
refl 2246
law 2249
subst 2248 2066 1995 2084 2250
+ 1 2068
= 2244 2252
refl 2243
law 2254
subst 2253 59 64 2115 2255
subst 2245 2246 2217 2251 2256
spec 2134 1 2140
subst 2242 2243 2217 2257 2258
= 1984 64
refl 2211
law 2261
subst 2260 1977 2004 2156 2262
subst 2239 2240 2217 2259 2263
refl 2212
law 2265
subst 2238 2211 2217 2264 2266
subst 2216 2218 2164 2237 2267
refl 2213
law 2269
subst 2215 2212 2164 2268 2270
+ 1 1985
= 1986 2272
+ 1954 2212
refl 2274
law 2275
subst 2273 1954 1996 2078 2276
subst 1994 2213 2165 2271 2277
subst 1994 2165 1999 2210 2278
subst 1994 1999 2000 2162 2279
subst 1988 108 17 1993 2280
subst 1976 1977 122 1983 2281
mp 1970 1971 2282
intro 2283
mp 1965 429 2284
intro 2285
gen 2286
mp 111 429 2287
intro 2288
dne 2289
mp 1959 429 2290
intro 2291
gen 2292
mp 126 429 2293
intro 2294
dne 2295
intro 2296
intro 2297
gen 2298
gen 2299
gen 2300
gen 2301
mp 153 1953 2302
intro 2303
+ 208 107
+ 2305 1
= 2306 128
imp 2307 89
all 2308
imp 2309 89
+ 492 122
+ 2311 1
= 2312 2305
imp 2313 89
all 2314
imp 2315 89
+ 2305 8
= 2317 128
spec 2314 8 429
+ 2311 18
= 2320 808
+ 1978 1
= 2320 2322
= 2320 1
+ 107 208
+ 5 2325
+ 1 2326
+ 1977 108
+ 1978 1480
= 1 2329
= 2329 1
+ 2004 808
+ 2006 2007
= 2333 1
+ 1 2325
+ 5 2335
spec 1816 1 1817
spec 32 2325 2337
+ 208 808
+ 5 2339
+ 492 2007
+ 17 2341
= 2342 25
= 2341 1
+ 1 2305
+ 5 2311
= 2346 8
spec 2154 107 2155
refl 2345
law 2349
subst 2347 2305 2325 2348 2350
+ 492 8
+ 5 2152
= 2352 2353
+ 639 8
+ 639 1
+ 5 2356
= 2355 2357
all 2358
spec 34 208 429
spec 2359 1 2360
spec 2354 107 2361
subst 2344 2345 2335 2351 2362
refl 2340
law 2364
subst 2343 2339 2335 2363 2365
+ 2006 1
+ 17 2152
= 2367 2368
+ 130 1
= 2370 1813
all 2371
spec 23 5 429
spec 2372 208 2373
spec 2369 808 2374
subst 2334 2340 2336 2366 2375
subst 2334 2336 2327 2338 2376
+ 2004 108
+ 2006 1480
= 2379 2367
refl 2378
law 2381
subst 2380 108 808 1485 2382
+ 1 1480
= 2329 2384
refl 2328
law 2386
subst 2385 1977 2004 2156 2387
subst 2331 2378 2332 2383 2388
subst 2331 2332 2327 2377 2389
subst 2330 2328 2327 2390 2387
+ 2325 13
+ 122 492
+ 5 17
+ 2393 2394
= 2395 1
+ 1 2004
+ 107 2397
+ 5 2006
+ 122 2399
= 2400 1
+ 107 2004
+ 1 2402
+ 122 2006
+ 5 2404
= 2405 8
+ 122 25
+ 17 123
= 2407 2408
spec 1496 5 1497
spec 2409 208 2410
refl 2403
law 2412
subst 2406 2402 2326 2411 2413
+ 122 8
+ 5 123
= 2415 2416
spec 1496 1 1497
spec 2417 2004 2418
subst 2401 2403 2327 2414 2419
+ 208 13
+ 107 2421
+ 492 2394
+ 122 2423
= 2424 123
= 2423 1
+ 1 1977
+ 5 1978
= 2428 8
refl 2427
law 2430
subst 2429 1977 2004 2156 2431
spec 2354 5 2361
subst 2426 2427 2397 2432 2433
refl 2422
law 2435
subst 2425 2421 2397 2434 2436
+ 2393 1
+ 122 2152
= 2438 2439
+ 1977 1
= 2441 1492
all 2442
spec 23 107 429
spec 2443 208 2444
spec 2440 13 2445
subst 2396 2422 2398 2437 2446
subst 2396 2398 2327 2420 2447
+ 2325 8
+ 2393 18
= 2450 2438
refl 2449
law 2452
subst 2451 8 13 1775 2453
+ 1 18
= 2320 2455
refl 2317
law 2457
subst 2456 2305 2325 2348 2458
subst 2324 2449 2392 2454 2459
subst 2324 2392 2327 2448 2460
subst 2324 2327 2328 2391 2461
subst 2323 108 17 1993 2462
subst 2321 1977 122 1983 2463
mp 2318 2319 2464
intro 2465
mp 2316 429 2466
intro 2467
gen 2468
mp 111 429 2469
intro 2470
dne 2471
mp 2310 429 2472
intro 2473
gen 2474
mp 126 429 2475
intro 2476
dne 2477
intro 2478
intro 2479
gen 2480
gen 2481
gen 2482
gen 2483
mp 140 2304 2484
intro 2485
= 123 17
imp 2487 89
all 2488
imp 2489 89
= 1493 107
imp 2491 89
all 2492
imp 2493 89
= 2415 17
spec 2492 8 429
+ 208 18
= 2497 1
= 2497 13
= 1 122
+ 208 17
= 1 2501
refl 1480
law 2503
subst 2502 1480 107 429 2504
refl 107
law 2506
subst 2500 107 1480 2505 2507
+ 1 2007
+ 1480 1
+ 2501 5
= 1 2511
= 2511 1
+ 2007 1
+ 17 208
+ 2515 5
= 2516 1
+ 5 807
spec 32 122 2337
+ 17 1977
= 2520 25
= 1493 812
spec 15 122 429
spec 2522 1 2523
refl 2416
law 2525
subst 2521 123 807 2524 2526
+ 2515 1
+ 17 1493
= 2528 2529
spec 2372 122 2373
spec 2530 1 2531
subst 2517 2416 2518 2527 2532
subst 2517 2518 2509 2519 2533
= 2511 13
spec 2522 5 2523
refl 2510
law 2537
subst 2535 1480 2007 2536 2538
subst 2513 2514 2509 2534 2539
subst 2512 2510 2509 2540 2538
+ 122 13
+ 208 2394
= 2543 1
+ 5 2501
= 2545 8
refl 2384
law 2547
subst 2546 1480 2007 2536 2548
all 2354
spec 34 122 429
spec 2550 1 2551
spec 1495 5 2552
subst 2544 2384 2509 2549 2553
= 2497 1493
refl 2415
law 2556
subst 2555 8 13 1775 2557
subst 2498 2542 2509 2554 2558
subst 2498 2509 2510 2541 2559
subst 2499 1480 107 2508 2560
subst 2498 108 17 1993 2561
mp 2495 2496 2562
intro 2563
mp 2494 429 2564
intro 2565
gen 2566
mp 111 429 2567
intro 2568
dne 2569
mp 2490 429 2570
intro 2571
gen 2572
mp 111 429 2573
intro 2574
dne 2575
intro 2576
intro 2577
gen 2578
gen 2579
gen 2580
mp 121 2486 2581
intro 2582
= 1511 1
spec 101 0 429
= 1590 1
subst 2586 5 1 429 1761
mp 2584 2585 2587
intro 2588
intro 2589
gen 2590
gen 2591
mp 106 2583 2592
intro 2593
spec 95 1 429
spec 3 1 429
mp 3 2595 2596
intro 2597
gen 2598
mp 98 2594 2599
intro 2600
= 1509 1
spec 90 0 429
mp 2602 2603 1515
intro 2604
gen 2605
mp 93 2601 2606
intro 2607
* 69 171
* 5 171
* 17 2610
= 2609 2611
imp 84 2612
all 2613
* 59 0
* 1 0
* 5 2616
= 2615 2617
ind 84
* 69 0
= 2620 1
= 0 1
* 5 0
* 17 0
= 2624 70
= 1 2623
mul0 1
law 2627
refl 2616
law 2629
subst 2626 2616 0 2628 2630
refl 2623
law 2632
subst 2625 0 2616 2631 2633
= 1 2624
mul0 5
law 2636
subst 2635 2623 0 2637 2633
subst 2622 2623 2617 2634 2638
mul0 59
law 2640
subst 2621 0 2617 2639 2641
mp 2618 2619 2642
* 107 17
* 2644 6
= 2645 1
+ 82 69
* 2644 5
+ 2648 2644
= 2649 1
+ 83 69
* 107 69
+ 2652 2644
= 2653 1
+ 59 5
* 17 2655
+ 69 17
* 107 2657
= 2658 2120
* 17 6
= 1 2660
mulS 5 1
law 2662
refl 2610
law 2664
subst 2661 2610 2655 2663 2665
refl 2656
law 2667
subst 2659 2655 2610 2666 2668
= 1 2658
+ 69 1
* 107 2671
+ 2652 2120
= 2672 2673
* 122 8
* 122 5
+ 2676 1967
= 2675 2677
all 2678
spec 74 17 429
spec 2679 59 2680
spec 2674 5 2681
subst 2670 2656 2651 2682 2668
subst 2654 2656 2611 2669 2683
+ 1 2644
= 2649 2685
refl 2647
law 2687
subst 2686 82 83 429 2688
subst 2650 2651 2611 2684 2689
mulS 69 1
law 2691
subst 2646 2647 2611 2690 2692
intro 2693
gen 2694
mp 2614 2643 2695
gen 2696
gen 2697
mp 87 2608 2698
intro 2699
+ 107 17
* 2701 5
= 2702 1
* 1 18
* 5 2701
= 2705 1
+ 2112 64
+ 1966 2013
= 2708 1
+ 70 64
+ 143 2013
+ 143 1
= 2711 2712
spec 66 1 429
spec 65 5 2714
refl 2710
law 2716
subst 2713 64 59 2715 2717
+ 1 2013
= 2708 2719
spec 65 17 2714
refl 2707
law 2722
subst 2720 2112 70 2721 2723
subst 2709 2710 77 2718 2724
* 5 108
+ 1966 59
= 2726 2727
spec 74 1 429
spec 73 17 2729
spec 2728 5 2730
subst 2706 2707 77 2725 2731
* 2701 1
* 1 2701
= 2733 2734
spec 66 18 429
spec 2735 1 2736
subst 2703 2704 77 2732 2737
gen 2738
gen 2739
gen 2740
mp 81 2700 2741
intro 2742
* 17 1741
* 17 171
+ 69 2745
= 2744 2746
imp 72 2747
all 2748
* 5 1509
+ 59 2623
= 2750 2751
ind 72
* 17 1511
= 2754 1
= 69 1
+ 59 0
+ 69 0
= 2758 2671
refl 2757
law 2760
subst 2759 0 2623 2638 2761
= 1 2758
add0 59
law 2764
subst 2763 2757 59 2765 2761
subst 2756 2757 2751 2762 2766
= 2754 70
refl 2750
law 2769
subst 2768 1509 1 1515 2770
subst 2755 59 2751 2767 2771
mp 2752 2753 2772
* 107 1755
= 2774 1
* 17 9
* 107 378
= 2777 1
+ 68 17
* 107 18
+ 2780 107
= 2781 1
+ 71 17
+ 2644 143
+ 2784 107
= 2785 1
+ 70 17
+ 69 2787
+ 143 107
+ 2644 2789
+ 2644 1
= 2790 2791
* 107 6
= 1 2793
mulS 17 1
law 2795
refl 2745
law 2797
subst 2794 2745 2787 2796 2798
refl 2788
law 2800
subst 2792 2787 2745 2799 2801
+ 2784 1
+ 2644 2712
= 2803 2804
* 122 107
+ 2806 5
+ 2807 1
+ 2806 8
= 2808 2809
all 2810
spec 23 69 429
spec 2811 70 2812
spec 2805 17 2813
subst 2786 2788 2746 2802 2814
= 2781 808
refl 2779
law 2817
subst 2816 68 71 429 2818
subst 2782 2783 2746 2815 2819
mulS 17 8
law 2821
subst 2778 2779 2746 2820 2822
= 2774 2120
addS 5 1
law 2825
refl 2744
law 2827
subst 2824 1741 9 2826 2828
subst 2775 2776 2746 2823 2829
intro 2830
gen 2831
mp 2749 2773 2832
gen 2833
gen 2834
mp 75 2743 2835
intro 2836
* 171 5
= 2610 2838
imp 65 2839
all 2840
= 2616 48
ind 65
= 2623 1
* 0 5
= 1 2845
spec 49 1 429
refl 48
law 2848
subst 2846 48 0 2847 2849
subst 2844 0 48 2850 2628
mp 2842 2843 2851
= 2660 1
= 2657 1
+ 64 5
* 6 17
= 1 2856
spec 62 1 429
spec 61 5 2858
refl 2838
law 2860
subst 2857 2838 2855 2859 2861
= 2657 42
refl 2655
law 2864
subst 2863 59 64 429 2865
subst 2854 2855 2838 2862 2866
subst 2853 2655 2838 2867 2663
intro 2868
gen 2869
mp 2841 2852 2870
gen 2871
mp 67 2837 2872
intro 2873
* 6 171
+ 2610 171
= 2875 2876
imp 61 2877
all 2878
* 171 0
+ 2616 0
= 2880 2881
ind 61
* 6 0
= 2884 1
+ 2623 0
= 1 2886
add0 2616
law 2888
refl 2881
law 2890
subst 2887 2881 2616 2889 2891
subst 2622 2616 2881 2892 2631
mul0 171
law 2894
subst 2885 0 2881 2893 2895
mp 2882 2883 2896
* 154 6
= 2898 1
+ 58 6
* 154 5
+ 2901 154
= 2902 1
+ 60 6
+ 69 5
+ 2905 154
= 2906 1
+ 60 5
s 2908
+ 2905 17
s 2910
= 2911 1
+ 2655 1
s 2913
+ 2657 5
s 2915
= 2916 1
+ 2655 171
+ 2657 6
= 2919 1743
refl 2918
law 2921
subst 2920 2655 2610 2666 2922
= 1 2919
addS 2655 1
law 2925
subst 2924 2918 2914 2926 2922
subst 2917 2918 2876 2923 2927
= 2911 171
+ 2905 1
+ 2671 5
= 2930 2931
+ 2644 5
+ 2933 1
+ 2791 5
= 2934 2935
all 2936
spec 29 59 429
spec 2937 1 2938
spec 2932 5 2939
refl 2909
law 2941
subst 2929 2908 2913 2940 2942
subst 2912 2914 2876 2928 2943
addS 60 5
law 2945
subst 2907 2909 2876 2944 2946
= 2902 1747
refl 2900
law 2949
subst 2948 58 60 429 2950
subst 2903 2904 2876 2947 2951
mulS 6 1
law 2953
subst 2899 2900 2876 2952 2954
intro 2955
gen 2956
mp 2879 2897 2957
gen 2958
mp 63 2874 2959
intro 2960
* 51 171
= 2962 171
imp 56 2963
all 2964
* 51 0
= 2966 0
ind 56
mul0 51
law 2969
mp 2967 2968 2970
* 51 6
= 2972 1
+ 55 51
+ 325 51
= 2975 1
+ 55 0
s 2977
+ 325 0
s 2979
= 2980 1
s 55
= 326 171
refl 2982
law 2984
subst 2983 55 1 429 2985
= 2980 171
add0 55
law 2988
refl 2978
law 2990
subst 2987 2977 55 2989 2991
subst 2981 2982 171 2986 2992
addS 55 0
law 2994
subst 2976 2978 171 2993 2995
mulS 51 1
law 2997
subst 2973 2974 171 2996 2998
intro 2999
gen 3000
mp 2965 2971 3001
mp 57 2961 3002
intro 3003
* 5 51
= 3005 1
+ 2616 1
+ 2623 5
= 3008 1
= 3008 13
refl 3007
law 3011
subst 3010 2616 0 2628 3012
subst 3009 2 1 2596 3013
mulS 1 0
law 3015
subst 3006 3007 1 3014 3016
gen 3017
mp 54 3004 3018
intro 3019
* 0 171
= 3021 0
imp 49 3022
all 3023
* 0 0
= 3025 0
ind 49
mul0 0
law 3028
mp 3026 3027 3029
* 0 6
= 3031 1
+ 48 0
+ 2845 0
= 3034 1
add0 48
law 3036
subst 3035 48 0 429 3037
mulS 0 1
law 3039
subst 3032 3033 0 3038 3040
intro 3041
gen 3042
mp 3024 3030 3043
mp 50 3020 3044
intro 3045
= 108 25
imp 3047 804
= 123 8
= 122 5
imp 3049 3050
all 3051
spec 40 17 429
spec 3052 5 3053
spec 3048 1 3054
= 130 1
= 1859 1
spec 14 5 1504
subst 3057 13 8 3058 429
subst 3056 42 8 3059 1902
mp 36 3055 3060
intro 3061
gen 3062
gen 3063
gen 3064
mp 47 3046 3065
intro 3066
+ 17 171
= 3068 1741
imp 3069 37
imp 38 3070
all 3071
= 1511 1509
imp 3073 99
ind 38
subst 2586 1509 1 1515 429
subst 628 1511 1 3076 1764
intro 3077
mp 3074 3075 3078
= 1854 9
inj 25 8
law 3081
+ 107 6
= 3083 1
subst 3084 1741 9 2826 429
= 1 3083
addS 17 1
law 3087
refl 3068
law 3089
subst 3086 3068 1854 3088 3090
subst 1857 3068 9 3085 3091
mp 3080 3082 3092
mp 36 429 3093
intro 3094
intro 3095
gen 3096
mp 3072 3079 3097
gen 3098
gen 3099
mp 41 3067 3100
intro 3101
+ 107 18
= 3103 1
+ 2701 5
= 3105 1
+ 2394 1
+ 17 107
+ 3108 1
+ 17 108
= 3109 3110
spec 2372 17 2373
spec 3111 1 3112
= 3105 13
spec 1870 5 1871
refl 19
law 3116
subst 3114 18 2394 3115 3117
subst 3106 3107 31 3113 3118
= 1 3105
+ 2701 1
+ 107 25
= 3121 3122
= 2510 2415
all 3124
spec 23 17 429
spec 3125 5 3126
spec 3123 1 3127
subst 3120 19 20 3128 3117
subst 3104 19 31 3119 3129
gen 3130
gen 3131
gen 3132
mp 35 3102 3133
intro 3134
+ 17 13
+ 130 17
= 1 3137
spec 3125 1 3126
spec 2371 5 3139
refl 26
law 3141
subst 3138 26 3136 3140 3142
= 3103 108
refl 20
law 3145
subst 3144 8 13 1775 3146
subst 3104 3136 26 3143 3147
subst 3106 20 26 3148 3128
gen 3149
gen 3150
gen 3151
mp 30 3135 3152
intro 3153
+ 18 171
+ 17 1741
= 3155 3156
imp 21 3157
all 3158
+ 8 0
+ 5 1509
= 3160 3161
ind 21
+ 18 0
= 3164 1
= 18 25
= 1 1511
refl 1509
law 3168
subst 3167 1509 1 1515 3169
refl 8
law 3171
subst 3166 1 1509 3170 3172
add0 8
law 3174
subst 3165 8 3161 3173 3175
mp 3162 3163 3176
+ 2701 6
= 3178 1
s 19
s 3105
= 3181 1
s 20
s 3103
= 3184 1
+ 17 9
+ 107 378
= 3187 108
= 1 1755
subst 3189 1741 9 2826 1823
refl 3186
law 3191
subst 3188 9 1741 3190 3192
= 1 3187
addS 17 8
law 3195
subst 3194 3186 3183 3196 3192
subst 3185 3186 3156 3193 3197
= 3181 171
refl 3180
law 3200
subst 3199 19 20 429 3201
subst 3182 3183 3156 3198 3202
addS 18 1
law 3204
subst 3179 3180 3156 3203 3205
intro 3206
gen 3207
mp 3159 3177 3208
gen 3209
gen 3210
mp 24 3154 3211
intro 3212
+ 171 5
= 1741 3214
imp 14 3215
all 3216
= 1509 2
ind 14
+ 0 5
= 1 3220
refl 2
law 3222
subst 3221 2 1 2596 3223
subst 2584 1 2 3224 1515
mp 3218 3219 3225
= 378 1
s 13
+ 6 17
= 1 3229
spec 11 1 429
spec 10 5 3231
refl 3214
law 3233
subst 3230 3214 3228 3232 3234
= 378 171
refl 9
law 3237
subst 3236 8 13 429 3238
subst 3227 3228 3214 3235 3239
subst 1756 9 3214 3240 2826
intro 3241
gen 3242
mp 3217 3226 3243
gen 3244
mp 16 3213 3245
intro 3246
+ 6 171
s 1741
= 3248 3249
imp 10 3250
all 3251
+ 171 0
= 3253 1510
ind 10
+ 6 0
= 3256 1
subst 1705 1 1509 3170 1730
add0 171
law 3259
subst 3257 171 1510 3258 3260
mp 3254 3255 3261
+ 154 6
= 3263 1
s 7
s 1757
= 3266 1
s 9
s 378
= 3269 171
refl 3268
law 3271
subst 3270 9 1741 3190 3272
= 3266 171
refl 3265
law 3275
subst 3274 7 9 429 3276
subst 3267 3268 3249 3273 3277
addS 6 1
law 3279
subst 3264 3265 3249 3278 3280
intro 3281
gen 3282
mp 3252 3262 3283
gen 3284
mp 12 3247 3285
intro 3286
+ 0 171
= 3288 171
imp 3 3289
all 3290
+ 0 0
= 3292 0
ind 3
add0 0
law 3295
mp 3293 3294 3296
+ 0 6
= 3298 1
s 2
s 3220
= 3301 171
refl 3300
law 3303
subst 3302 2 1 429 3304
addS 0 1
law 3306
subst 3299 3300 171 3305 3307
intro 3308
gen 3309
mp 3291 3297 3310
mp 4 3287 3311"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((∀ n2 : Nat, (((((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ 0)) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n4 + n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) → False)) → False) → (((∀ n6 : Nat, ((n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) + (n4 + n5))) → False)) → False) → False)) → False))))))) → (((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) → False)) → False) → (((∀ n3 : Nat, ((n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n0 = (Nat.succ 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (∃ n2 : Nat, (((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ ((Nat.succ 0) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ 0) * n2))) + 0)))) ∧ (((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + (Nat.succ 0))))) ∧ ((∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ (Nat.succ n3)) + n6) = (Nat.succ 0))) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ ((Nat.succ n3) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ n3) * n2))) + n4)))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n2))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n4 + n5)) + n6) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2)))) ∧ (∃ n6 : Nat, (n1 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n3))) * n2))) + (n4 + n5))))))))))) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n2)))) ∧ (∃ n3 : Nat, (n1 = ((n3 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n2))) + n0))))))))) → (n0 = (Nat.succ 0)))) :=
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
