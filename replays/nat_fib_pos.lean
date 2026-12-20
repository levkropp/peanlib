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
= 3 4
imp 141 8
all 142
imp 143 8
imp 140 144
all 145
imp 146 144
imp 144 146
imp 148 8
imp 147 149
imp 150 8
all 151"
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
imp 912 414
all 1478
all 1479
imp 1031 414
imp 410 1481
all 1482
all 1483
all 1481
imp 414 1485
imp 1485 414
hyp
= 0 1
imp 1489 89
imp 1490 414
imp 97 1491
spec 210 0 1488
spec 1492 1 1493
spec 97 1 1488
mp 97 1494 1495
spec 1034 1 1488
imp 414 1490
spec 189 0 1488
spec 1498 1 1499
imp 950 414
spec 1501 1 1488
mp 1031 1502 1488
mp 414 1500 1503
= 1 5
spec 1063 1 1488
= 251 627
imp 1507 89
all 1508
imp 1509 89
imp 1510 306
all 1511
all 1512
all 1513
* 249 5
s 1515
= 677 1516
imp 1517 89
all 1518
imp 1519 89
* 1 1516
+ 1521 127
= 17 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1520 1527
imp 1528 89
imp 1529 89
imp 1514 1530
imp 1531 89
imp 1532 89
imp 248 1533
imp 1534 89
imp 1535 89
imp 231 1536
imp 1537 89
imp 1538 89
all 1539
imp 1540 89
imp 1541 89
all 1542
imp 1543 89
subst 1544 5 0 1488 1488
mp 1062 1506 1545
refl 1
law 1547
subst 1505 1 0 1546 1548
mp 1489 1504 1549
mp 89 1488 1550
intro 1551
gen 1552
mp 1033 1497 1553
intro 1554
dne 1555
intro 1556
refl 0
law 1558
subst 191 0 1 1488 1559
mp 191 1557 1560
intro 1561
mp 1490 1496 1562
intro 1563
mp 1487 1488 1564
imp 608 1501
spec 1483 5 1488
spec 1566 1 1567
mp 410 1568 1488
mp 1031 1569 1488
intro 1570
gen 1571
intro 1572
mp 1486 1565 1573
intro 1574
gen 1575
intro 1576
= 17 193
imp 1578 89
all 1579
spec 468 5 1488
mp 410 1581 1488
= 251 1143
imp 1583 89
all 1584
imp 1585 89
imp 1586 306
all 1587
all 1588
all 1589
* 250 5
s 1591
= 677 1592
imp 1593 89
all 1594
imp 1595 89
* 1 1592
+ 1597 127
= 17 1598
imp 1599 89
all 1600
imp 1601 89
imp 1602 89
imp 1596 1603
imp 1604 89
imp 1605 89
imp 1590 1606
imp 1607 89
imp 1608 89
imp 248 1609
imp 1610 89
imp 1611 89
imp 231 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
spec 1479 1 1488
spec 1478 5 1621
= 1370 1516
imp 1623 89
all 1624
imp 1625 89
+ 1521 262
= 17 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1626 1632
imp 1633 89
imp 1634 89
imp 1514 1635
imp 1636 89
imp 1637 89
imp 248 1638
imp 1639 89
imp 1640 89
imp 231 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
subst 1649 17 193 1488 1488
mp 1620 1622 1650
mp 410 1488 1651
intro 1652
gen 1653
mp 1580 1582 1654
intro 1655
dne 1656
intro 1657
intro 1658
gen 1659
gen 1660
mp 1484 1577 1661
intro 1662
imp 1134 414
all 1664
imp 1479 1665
all 1666
imp 1091 414
all 1668
ind 1479
spec 1093 1 1488
mp 1091 1671 1488
subst 1505 1 51 1672 1548
spec 92 51 1488
subst 414 51 1 1673 1674
intro 1675
gen 1676
mp 1669 1670 1677
imp 1325 89
all 1679
spec 1034 6 1488
imp 108 414
imp 410 1682
all 1683
spec 125 51 1488
spec 1684 1 1685
spec 1683 5 1686
imp 1213 414
spec 1688 1 1488
mp 1325 1689 1488
mp 414 1687 1690
= 677 967
imp 1692 89
all 1693
imp 1694 89
+ 972 127
= 17 1696
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
imp 1695 1701
imp 1702 89
imp 1703 89
imp 960 1704
imp 1705 89
imp 1706 89
imp 248 1707
imp 1708 89
imp 1709 89
imp 231 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1464 108
imp 1424 1719
v n10
s 1721
= 251 1722
imp 1723 89
all 1724
imp 1725 89
imp 1726 306
all 1727
all 1728
all 1729
* 1095 5
s 1731
= 677 1732
imp 1733 89
all 1734
imp 1735 89
* 1 1732
+ 1737 127
= 17 1738
imp 1739 89
all 1740
imp 1741 89
imp 1742 89
imp 1736 1743
imp 1744 89
imp 1745 89
imp 1730 1746
imp 1747 89
imp 1748 89
imp 248 1749
imp 1750 89
imp 1751 89
imp 231 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
s 1722
= 251 1761
imp 1762 89
all 1763
imp 1764 89
imp 1765 306
all 1766
all 1767
all 1768
s 1095
* 1770 5
s 1771
= 780 1772
imp 1773 89
all 1774
imp 1775 89
* 1 1772
+ 1777 112
= 17 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1776 1783
imp 1784 89
imp 1785 89
imp 1769 1786
imp 1787 89
imp 1788 89
imp 248 1789
imp 1790 89
imp 1791 89
imp 231 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 108
imp 1760 1801
all 1802
spec 1476 168 1488
spec 1803 1 1804
spec 1720 5 1805
mp 1325 1806 1488
mp 1718 1807 1488
mp 204 1691 1808
mp 410 1488 1809
intro 1810
gen 1811
mp 1680 1681 1812
intro 1813
dne 1814
intro 1815
gen 1816
intro 1817
gen 1818
mp 1667 1678 1819
mp 1480 1663 1820
intro 1821
= 17 0
imp 1823 89
= 112 193
imp 1825 89
all 1826
spec 198 17 1488
mp 1824 1828 1488
spec 130 1 1488
+ 127 5
= 1831 1
+ 1 112
= 1 112
= 1370 1106
imp 1835 89
all 1836
imp 1837 89
+ 1111 262
= 17 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1838 1844
imp 1845 89
imp 1846 89
imp 1103 1847
imp 1848 89
imp 1849 89
imp 248 1850
imp 1851 89
imp 1852 89
imp 231 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
+ 1143 1
= 1862 884
imp 1863 89
all 1864
imp 1865 89
+ 889 627
= 17 1867
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
imp 1866 1872
imp 1873 89
imp 1874 89
imp 881 1875
imp 1876 89
imp 1877 89
imp 248 1878
imp 1879 89
imp 1880 89
imp 231 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
+ 873 1
= 1890 1270
imp 1891 89
all 1892
imp 1893 89
+ 1275 634
= 17 1895
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
imp 1894 1900
imp 1901 89
imp 1902 89
imp 1268 1903
imp 1904 89
imp 1905 89
imp 248 1906
imp 1907 89
imp 1908 89
imp 231 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
= 780 967
imp 1918 89
all 1919
imp 1920 89
+ 972 112
= 17 1922
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1921 1927
imp 1928 89
imp 1929 89
imp 960 1930
imp 1931 89
imp 1932 89
imp 248 1933
imp 1934 89
imp 1935 89
imp 231 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
+ 5 127
= 1 1945
imp 1944 1946
imp 1917 1947
imp 1256 1948
= 251 1721
imp 1950 89
all 1951
imp 1952 89
imp 1953 306
all 1954
all 1955
all 1956
* 873 5
s 1958
= 1370 1959
imp 1960 89
all 1961
imp 1962 89
* 1 1959
+ 1964 262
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
imp 248 1976
imp 1977 89
imp 1978 89
imp 231 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
imp 1800 1465
imp 1760 1988
imp 1987 1989
all 1990
all 1991
spec 1471 5 1488
spec 1992 1 1993
spec 1469 112 1994
spec 1949 17 1995
mp 1031 1996 1488
= 1890 1516
imp 1998 89
all 1999
imp 2000 89
+ 1521 634
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
imp 2009 89
imp 1514 2010
imp 2011 89
imp 2012 89
imp 248 2013
imp 2014 89
imp 2015 89
imp 231 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
all 2022
imp 2023 89
subst 2024 127 6 1488 1488
mp 1889 1997 2025
= 1862 1516
imp 2027 89
all 2028
imp 2029 89
+ 1521 627
= 17 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 1514 2039
imp 2040 89
imp 2041 89
imp 248 2042
imp 2043 89
imp 2044 89
imp 231 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
s 6
= 678 193
refl 676
law 2056
subst 2055 127 6 1488 2057
subst 2053 676 2054 2058 1488
mp 1861 2026 2059
refl 17
law 2061
subst 1834 17 1833 2060 2062
+ 1 127
= 128 2064
spec 15 112 1488
spec 2065 1 2066
subst 1832 1833 17 2063 2067
mp 114 1830 2068
intro 2069
mp 132 1488 2070
intro 2071
gen 2072
mp 1033 1497 2073
intro 2074
dne 2075
mp 117 1488 2076
intro 2077
gen 2078
mp 1827 1829 2079
intro 2080
dne 2081
mp 108 1488 2082
intro 2083
= 1 17
= 677 218
imp 2086 89
all 2087
imp 2088 89
+ 223 127
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2089 2095
imp 2096 89
imp 2097 89
imp 310 2098
imp 2099 89
imp 2100 89
imp 248 2101
imp 2102 89
imp 2103 89
imp 231 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
spec 1063 5 1488
subst 1649 17 0 1488 1488
mp 2112 2113 2114
refl 5
law 2116
subst 2085 5 0 2115 2117
subst 204 0 5 2118 1495
mp 108 1488 2119
intro 2120
mp 1824 2084 2121
intro 2122
dne 2123
intro 2124
intro 2125
gen 2126
gen 2127
gen 2128
mp 1477 1822 2129
intro 2130
+ 262 127
s 2132
+ 2133 1
= 2134 1436
imp 2135 89
all 2136
imp 2137 89
+ 1441 2132
= 17 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2138 2144
imp 2145 89
imp 2146 89
imp 1433 2147
imp 2148 89
imp 2149 89
imp 248 2150
imp 2151 89
imp 2152 89
imp 231 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
= 677 1772
imp 2162 89
all 2163
imp 2164 89
+ 1777 127
= 17 2166
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
imp 2165 2171
imp 2172 89
imp 2173 89
imp 1769 2174
imp 2175 89
imp 2176 89
imp 248 2177
imp 2178 89
imp 2179 89
imp 231 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 1800 104
imp 2188 2189
v n11
s 2191
s 2192
= 251 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 306
all 2198
all 2199
all 2200
s 952
* 2202 5
s 2203
= 677 2204
imp 2205 89
all 2206
imp 2207 89
* 1 2204
+ 2209 127
= 17 2210
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
imp 2208 2215
imp 2216 89
imp 2217 89
imp 2201 2218
imp 2219 89
imp 2220 89
imp 248 2221
imp 2222 89
imp 2223 89
imp 231 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
= 780 2204
imp 2233 89
all 2234
imp 2235 89
+ 2209 112
= 17 2237
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
imp 2236 2242
imp 2243 89
imp 2244 89
imp 2201 2245
imp 2246 89
imp 2247 89
imp 248 2248
imp 2249 89
imp 2250 89
imp 231 2251
imp 2252 89
imp 2253 89
all 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 104
imp 2232 2260
all 2261
spec 1260 250 1488
spec 2262 1 2263
spec 2190 18 2264
mp 1464 2265 1488
= 1862 1959
imp 2267 89
all 2268
imp 2269 89
+ 1964 627
= 17 2271
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
imp 2278 89
imp 1957 2279
imp 2280 89
imp 2281 89
imp 248 2282
imp 2283 89
imp 2284 89
imp 231 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
= 780 1732
imp 2294 89
all 2295
imp 2296 89
+ 1737 112
= 17 2298
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
imp 2297 2303
imp 2304 89
imp 2305 89
imp 1730 2306
imp 2307 89
imp 2308 89
imp 248 2309
imp 2310 89
imp 2311 89
imp 231 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
+ 627 112
s 2321
+ 2322 1
= 2323 1772
imp 2324 89
all 2325
imp 2326 89
+ 1777 2321
= 17 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2334 89
imp 2335 89
imp 1769 2336
imp 2337 89
imp 2338 89
imp 248 2339
imp 2340 89
imp 2341 89
imp 231 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2320 2350
imp 2293 2351
= 251 2191
imp 2353 89
all 2354
imp 2355 89
imp 2356 306
all 2357
all 2358
all 2359
* 951 5
s 2361
= 677 2362
imp 2363 89
all 2364
imp 2365 89
* 1 2362
+ 2367 127
= 17 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2366 2373
imp 2374 89
imp 2375 89
imp 2360 2376
imp 2377 89
imp 2378 89
imp 248 2379
imp 2380 89
imp 2381 89
imp 231 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 251 2192
imp 2391 89
all 2392
imp 2393 89
imp 2394 306
all 2395
all 2396
all 2397
* 952 5
s 2399
= 780 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 112
= 17 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
imp 2413 89
imp 2398 2414
imp 2415 89
imp 2416 89
imp 248 2417
imp 2418 89
imp 2419 89
imp 231 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
= 1337 2204
imp 2429 89
all 2430
imp 2431 89
+ 2209 1335
= 17 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2432 2438
imp 2439 89
imp 2440 89
imp 2201 2441
imp 2442 89
imp 2443 89
imp 248 2444
imp 2445 89
imp 2446 89
imp 231 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2428 2455
imp 2390 2456
all 2457
spec 1368 112 1488
spec 2458 17 2459
spec 2352 5 2460
mp 1397 2461 1488
mp 1424 2462 1488
mp 2161 2266 2463
intro 2464
intro 2465
intro 2466
gen 2467
gen 2468
gen 2469
gen 2470
mp 1472 2131 2471
intro 2472
= 780 1145
imp 2474 89
all 2475
imp 2476 89
+ 1150 112
= 17 2478
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
imp 2477 2483
imp 2484 89
imp 2485 89
imp 1142 2486
imp 2487 89
imp 2488 89
imp 248 2489
imp 2490 89
imp 2491 89
imp 231 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
= 963 1436
imp 2501 89
all 2502
imp 2503 89
+ 1441 961
= 17 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2511 89
imp 2512 89
imp 1433 2513
imp 2514 89
imp 2515 89
imp 248 2516
imp 2517 89
imp 2518 89
imp 231 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
imp 2500 2528
imp 2529 89
imp 2530 89
all 2531
= 780 1959
imp 2533 89
all 2534
imp 2535 89
+ 1964 112
= 17 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2536 2542
imp 2543 89
imp 2544 89
imp 1957 2545
imp 2546 89
imp 2547 89
imp 248 2548
imp 2549 89
imp 2550 89
imp 231 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
= 963 1772
imp 2560 89
all 2561
imp 2562 89
+ 1777 961
= 17 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2563 2569
imp 2570 89
imp 2571 89
imp 1769 2572
imp 2573 89
imp 2574 89
imp 248 2575
imp 2576 89
imp 2577 89
imp 231 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2559 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 1213 2592
spec 1003 17 1488
spec 2593 1 2594
mp 1325 2595 1488
+ 112 262
s 2597
+ 2598 1
= 2599 1772
imp 2600 89
all 2601
imp 2602 89
+ 1777 2597
= 17 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2603 2609
imp 2610 89
imp 2611 89
imp 1769 2612
imp 2613 89
imp 2614 89
imp 248 2615
imp 2616 89
imp 2617 89
imp 231 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
= 677 1959
imp 2627 89
all 2628
imp 2629 89
+ 1964 127
= 17 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
imp 2638 89
imp 1957 2639
imp 2640 89
imp 2641 89
imp 248 2642
imp 2643 89
imp 2644 89
imp 231 2645
imp 2646 89
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2559 104
imp 2653 2654
= 780 2362
imp 2656 89
all 2657
imp 2658 89
+ 2367 112
= 17 2660
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
imp 2659 2665
imp 2666 89
imp 2667 89
imp 2360 2668
imp 2669 89
imp 2670 89
imp 248 2671
imp 2672 89
imp 2673 89
imp 231 2674
imp 2675 89
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 104
imp 2390 2683
all 2684
spec 1260 112 1488
spec 2685 1 2686
spec 2655 17 2687
mp 2500 1488 1488
intro 2689
intro 2690
mp 2529 1488 2691
intro 2692
dne 2693
mp 2500 2688 2694
mp 1397 2695 1488
mp 2527 1488 1488
intro 2697
intro 2698
mp 2529 1488 2699
intro 2700
dne 2701
subst 2626 1 17 2696 2702
mp 2161 1488 2703
intro 2704
gen 2705
mp 2532 2596 2706
intro 2707
dne 2708
intro 2709
intro 2710
gen 2711
gen 2712
gen 2713
mp 1369 2473 2714
intro 2715
spec 1332 1 1488
mp 1260 1488 1488
intro 2718
intro 2719
mp 1331 2717 2720
intro 2721
dne 2722
gen 2723
mp 1334 2716 2724
intro 2725
imp 1944 104
imp 1718 2727
all 2728
all 2729
imp 2730 89
imp 1329 2731
imp 2732 89
imp 1332 2733
all 2734
imp 1062 104
imp 2112 2736
all 2737
all 2738
= 677 235
imp 2740 89
all 2741
imp 2742 89
+ 240 127
= 17 2744
imp 2745 89
all 2746
imp 2747 89
imp 2748 89
imp 2743 2749
imp 2750 89
imp 2751 89
imp 338 2752
imp 2753 89
imp 2754 89
imp 248 2755
imp 2756 89
imp 2757 89
imp 231 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 1091 104
imp 2766 2767
all 2768
all 2769
imp 2770 89
imp 2739 2771
imp 2772 89
ind 1332
= 17 1
mp 1062 1506 1488
subst 1505 1 0 2776 1548
mp 2112 2113 1488
subst 2775 0 1 2777 2778
intro 2779
intro 2780
gen 2781
gen 2782
mp 2739 1488 2783
spec 1093 5 1488
mp 2766 2785 1488
subst 2775 51 1 1673 2786
intro 2787
intro 2788
gen 2789
gen 2790
mp 2770 2784 2791
intro 2792
mp 2773 2774 2793
mp 1329 1488 1488
intro 2795
intro 2796
mp 1331 1488 2797
intro 2798
dne 2799
mp 1329 1488 2800
= 112 8
imp 2802 89
imp 2320 2803
imp 2804 89
imp 2805 89
imp 2653 2806
imp 2807 89
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
all 2812
imp 2428 1215
imp 2814 89
imp 2815 89
imp 2390 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 1464 2824
spec 1228 17 1488
spec 2825 5 2826
mp 1718 2827 1488
= 112 17
v n12
= 251 2830
imp 2831 89
all 2832
imp 2833 89
imp 2834 306
all 2835
all 2836
all 2837
* 1174 5
s 2839
= 677 2840
imp 2841 89
all 2842
imp 2843 89
* 1 2840
+ 2845 127
= 17 2846
imp 2847 89
all 2848
imp 2849 89
imp 2850 89
imp 2844 2851
imp 2852 89
imp 2853 89
imp 2838 2854
imp 2855 89
imp 2856 89
imp 248 2857
imp 2858 89
imp 2859 89
imp 231 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
s 2830
= 251 2869
imp 2870 89
all 2871
imp 2872 89
imp 2873 306
all 2874
all 2875
all 2876
* 1425 5
s 2878
= 780 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 112
= 17 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
imp 2892 89
imp 2877 2893
imp 2894 89
imp 2895 89
imp 248 2896
imp 2897 89
imp 2898 89
imp 231 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
= 127 8
imp 2908 89
imp 2907 2909
imp 2910 89
imp 2911 89
imp 2868 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
= 1370 1772
imp 2920 89
all 2921
imp 2922 89
+ 1777 262
= 17 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2930 89
imp 2931 89
imp 1769 2932
imp 2933 89
imp 2934 89
imp 248 2935
imp 2936 89
imp 2937 89
imp 231 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
v n13
= 251 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 306
all 2952
all 2953
all 2954
* 1722 5
s 2956
= 677 2957
imp 2958 89
all 2959
imp 2960 89
* 1 2957
+ 2962 127
= 17 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
imp 2961 2968
imp 2969 89
imp 2970 89
imp 2955 2971
imp 2972 89
imp 2973 89
imp 248 2974
imp 2975 89
imp 2976 89
imp 231 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
s 2947
= 251 2986
imp 2987 89
all 2988
imp 2989 89
imp 2990 306
all 2991
all 2992
all 2993
* 1761 5
s 2995
= 780 2996
imp 2997 89
all 2998
imp 2999 89
* 1 2996
+ 3001 112
= 17 3002
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
imp 3000 3007
imp 3008 89
imp 3009 89
imp 2994 3010
imp 3011 89
imp 3012 89
imp 248 3013
imp 3014 89
imp 3015 89
imp 231 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 1215
imp 3025 89
imp 3026 89
imp 2985 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 2259 3035
spec 1228 127 1488
spec 3036 17 3037
mp 2946 3038 1488
= 127 112
= 262 127
= 627 1
+ 112 17
= 1335 1
= 1 262
refl 127
law 3046
subst 3045 127 8 1488 3047
= 1833 18
= 1 127
= 1862 2840
imp 3051 89
all 3052
imp 3053 89
+ 2845 627
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
imp 3062 89
imp 2838 3063
imp 3064 89
imp 3065 89
imp 248 3066
imp 3067 89
imp 3068 89
imp 231 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
= 1890 2957
imp 3078 89
all 3079
imp 3080 89
+ 2962 634
= 17 3082
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
imp 3081 3087
imp 3088 89
imp 3089 89
imp 2955 3090
imp 3091 89
imp 3092 89
imp 248 3093
imp 3094 89
imp 3095 89
imp 231 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
= 780 2957
imp 3105 89
all 3106
imp 3107 89
+ 2962 112
= 17 3109
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
imp 3108 3114
imp 3115 89
imp 3116 89
imp 2955 3117
imp 3118 89
imp 3119 89
imp 248 3120
imp 3121 89
imp 3122 89
imp 231 3123
imp 3124 89
imp 3125 89
all 3126
imp 3127 89
imp 3128 89
all 3129
imp 3130 89
= 127 1
imp 3131 3132
imp 3104 3133
v n14
= 251 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 306
all 3140
all 3141
all 3142
* 2192 5
s 3144
= 677 3145
imp 3146 89
all 3147
imp 3148 89
* 1 3145
+ 3150 127
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3149 3156
imp 3157 89
imp 3158 89
imp 3143 3159
imp 3160 89
imp 3161 89
imp 248 3162
imp 3163 89
imp 3164 89
imp 231 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
= 780 3145
imp 3174 89
all 3175
imp 3176 89
+ 3150 112
= 17 3178
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
imp 3177 3183
imp 3184 89
imp 3185 89
imp 3143 3186
imp 3187 89
imp 3188 89
imp 248 3189
imp 3190 89
imp 3191 89
imp 231 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 104
imp 3173 3201
all 3202
all 3203
s 3135
= 251 3205
imp 3206 89
all 3207
imp 3208 89
imp 3209 306
all 3210
all 3211
all 3212
* 2193 5
s 3214
= 677 3215
imp 3216 89
all 3217
imp 3218 89
* 1 3215
+ 3220 127
= 17 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3219 3226
imp 3227 89
imp 3228 89
imp 3213 3229
imp 3230 89
imp 3231 89
imp 248 3232
imp 3233 89
imp 3234 89
imp 231 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
= 780 3215
imp 3244 89
all 3245
imp 3246 89
+ 3220 112
= 17 3248
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
imp 3247 3253
imp 3254 89
imp 3255 89
imp 3213 3256
imp 3257 89
imp 3258 89
imp 248 3259
imp 3260 89
imp 3261 89
imp 231 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 104
imp 3243 3271
all 3272
all 3273
imp 3274 89
imp 3204 3275
mp 3204 1488 1488
intro 3277
intro 3278
mp 3276 1488 3279
intro 3280
dne 3281
spec 3203 112 3282
spec 3134 5 3283
mp 3077 3284 1488
mp 2868 3285 1488
refl 112
law 3287
subst 3050 112 5 3286 3288
= 25 18
= 1370 2879
imp 3291 89
all 3292
imp 3293 89
+ 2884 262
= 17 3295
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
imp 3294 3300
imp 3301 89
imp 3302 89
imp 2877 3303
imp 3304 89
imp 3305 89
imp 248 3306
imp 3307 89
imp 3308 89
imp 231 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
= 1862 2996
imp 3318 89
all 3319
imp 3320 89
+ 3001 627
= 17 3322
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 3321 3327
imp 3328 89
imp 3329 89
imp 2994 3330
imp 3331 89
imp 3332 89
imp 248 3333
imp 3334 89
imp 3335 89
imp 231 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
= 112 1
imp 3024 3345
imp 3344 3346
mp 3274 1488 1488
intro 3348
intro 3349
mp 3276 1488 3350
intro 3351
dne 3352
spec 3273 17 3353
spec 3347 1 3354
mp 3317 3355 1488
mp 2907 3356 1488
subst 1834 17 1 3357 2062
refl 8
law 3359
subst 3290 1 17 3358 3360
subst 3049 5 112 3289 3361
subst 3044 8 127 3048 3362
subst 3042 3043 127 3363 1488
intro 3364
mp 2908 1488 1488
intro 3366
intro 3367
mp 2910 1488 3368
intro 3369
dne 3370
mp 2908 3365 3371
intro 3372
mp 2907 1488 1488
intro 3374
intro 3375
mp 2910 1488 3376
intro 3377
dne 3378
mp 2907 3373 3379
intro 3380
mp 2911 1488 1488
intro 3382
intro 3383
mp 2913 1488 3384
intro 3385
dne 3386
mp 2911 3381 3387
intro 3388
mp 2868 1488 1488
intro 3390
intro 3391
mp 2913 1488 3392
intro 3393
dne 3394
mp 2868 3389 3395
intro 3396
mp 2914 3397 1488
mp 3041 1488 3398
intro 3399
gen 3400
mp 2916 1488 3401
intro 3402
dne 3403
mp 3040 1488 3404
intro 3405
gen 3406
mp 2919 3039 3407
intro 3408
dne 3409
intro 3410
mp 2802 1488 1488
intro 3412
intro 3413
mp 2804 1488 3414
intro 3415
dne 3416
mp 2802 3411 3417
intro 3418
mp 2320 1488 1488
intro 3420
intro 3421
mp 2804 1488 3422
intro 3423
dne 3424
mp 2320 3419 3425
intro 3426
mp 2805 1488 1488
intro 3428
intro 3429
mp 2807 1488 3430
intro 3431
dne 3432
mp 2805 3427 3433
intro 3434
mp 2653 1488 1488
intro 3436
intro 3437
mp 2807 1488 3438
intro 3439
dne 3440
mp 2653 3435 3441
intro 3442
mp 2808 3443 1488
mp 2829 1488 3444
intro 3445
gen 3446
mp 2810 1488 3447
intro 3448
dne 3449
mp 37 1488 3450
intro 3451
gen 3452
mp 2813 2828 3453
intro 3454
dne 3455
intro 3456
intro 3457
gen 3458
gen 3459
mp 2730 2801 3460
intro 3461
intro 3462
gen 3463
mp 2735 2794 3464
mp 1333 2726 3465
intro 3466
imp 2813 89
imp 2428 2909
imp 3469 89
imp 3470 89
imp 2390 3471
imp 3472 89
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
all 3477
imp 3478 89
* 678 17
s 3480
= 7 3481
imp 3482 89
all 3483
imp 3484 89
* 1 3481
+ 3486 5
= 112 3487
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
imp 3485 3492
imp 3493 89
imp 3494 89
all 3495
= 262 388
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 377 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
all 3506
spec 405 5 1488
spec 3507 1 3508
spec 403 112 3509
= 262 8
imp 3511 89
imp 2907 3512
imp 3513 89
imp 3514 89
imp 2868 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
* 1183 112
s 3524
= 7 3525
imp 3526 89
all 3527
imp 3528 89
* 1 3525
+ 3530 5
= 127 3531
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
imp 3529 3536
imp 3537 89
imp 3538 89
all 3539
imp 862 89
all 3541
imp 3542 89
= 627 388
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
imp 377 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
all 3553
spec 405 17 1488
spec 3554 5 3555
spec 3543 676 3556
= 627 8
imp 3558 89
imp 3024 3559
imp 3560 89
imp 3561 89
imp 2985 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
= 1370 2840
imp 3571 89
all 3572
imp 3573 89
+ 2845 262
= 17 3575
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
imp 3574 3580
imp 3581 89
imp 3582 89
imp 2838 3583
imp 3584 89
imp 3585 89
imp 248 3586
imp 3587 89
imp 3588 89
imp 231 3589
imp 3590 89
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
= 262 25
imp 3598 89
imp 2907 3599
imp 3600 89
imp 3601 89
imp 3597 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
spec 3568 5 1488
spec 3605 1 1488
= 262 224
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
imp 222 3614
imp 3615 89
= 262 241
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
imp 239 3621
imp 3622 89
= 805 264
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
imp 261 3628
imp 3629 89
= 805 279
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 277 3635
imp 3636 89
= 805 297
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 295 3642
imp 3643 89
imp 3637 3644
imp 3630 3645
imp 1953 3646
all 3647
all 3648
all 3649
= 262 2537
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 2536 3655
imp 3656 89
imp 3657 89
imp 3650 3658
imp 3659 89
imp 3660 89
imp 3623 3661
imp 3662 89
imp 3663 89
imp 3616 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
spec 2388 112 1488
* 51 112
s 3671
= 216 3672
imp 3673 89
all 3674
imp 3675 89
* 1 3672
+ 3677 0
= 127 3678
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
imp 3676 3683
imp 3684 89
* 232 112
s 3686
= 233 3687
imp 3688 89
all 3689
imp 3690 89
* 1 3687
+ 3692 51
= 127 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3691 3698
imp 3699 89
* 249 627
s 3701
= 169 3702
imp 3703 89
all 3704
imp 3705 89
* 1 3702
+ 3707 17
= 634 3708
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
imp 3706 3713
imp 3714 89
* 250 627
s 3716
= 7 3717
imp 3718 89
all 3719
imp 3720 89
* 1 3717
+ 3722 5
= 634 3723
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
imp 3721 3728
imp 3729 89
* 289 627
s 3731
= 288 3732
imp 3733 89
all 3734
imp 3735 89
* 1 3732
+ 3737 18
= 634 3738
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
imp 3736 3743
imp 3744 89
imp 3730 3745
imp 3715 3746
imp 1138 3747
all 3748
all 3749
all 3750
* 1143 112
s 3752
= 169 3753
imp 3754 89
all 3755
imp 3756 89
* 1 3753
+ 3758 17
= 127 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
imp 3757 3764
imp 3765 89
imp 3766 89
imp 3751 3767
imp 3768 89
imp 3769 89
imp 3700 3770
imp 3771 89
imp 3772 89
imp 3685 3773
imp 3774 89
spec 3667 17 1488
mp 3685 1488 1488
mp 3700 1488 1488
+ 882 1
= 3779 1761
imp 3780 89
all 3781
imp 3782 89
* 676 634
s 3784
= 780 3785
imp 3786 89
all 3787
imp 3788 89
* 1 3785
+ 3790 112
= 805 3791
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
imp 3789 3796
imp 3797 89
* 882 634
s 3799
= 7 3800
imp 3801 89
all 3802
imp 3803 89
* 1 3800
+ 3805 5
= 805 3806
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
imp 3804 3811
imp 3812 89
s 135
+ 3814 1
* 1104 634
s 3816
= 3815 3817
imp 3818 89
all 3819
imp 3820 89
* 1 3817
+ 3822 135
= 805 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3821 3828
imp 3829 89
imp 3813 3830
imp 3798 3831
imp 3783 3832
+ 964 1
= 3834 2193
imp 3835 89
all 3836
imp 3837 89
* 678 805
s 3839
= 169 3840
imp 3841 89
all 3842
imp 3843 89
* 1 3840
+ 3845 17
= 838 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3844 3851
imp 3852 89
* 964 805
s 3854
= 7 3855
imp 3856 89
all 3857
imp 3858 89
* 1 3855
+ 3860 5
= 838 3861
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
imp 3859 3866
imp 3867 89
* 965 805
s 3869
= 288 3870
imp 3871 89
all 3872
imp 3873 89
* 1 3870
+ 3875 18
= 838 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3874 3881
imp 3882 89
imp 3868 3883
imp 3853 3884
imp 3838 3885
all 3886
s 2869
= 251 3888
imp 3889 89
all 3890
imp 3891 89
* 249 838
s 3893
= 169 3894
imp 3895 89
all 3896
imp 3897 89
* 1 3894
+ 3899 17
= 1721 3900
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
imp 3898 3905
imp 3906 89
* 250 838
s 3908
= 7 3909
imp 3910 89
all 3911
imp 3912 89
* 1 3909
+ 3914 5
= 1721 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3913 3920
imp 3921 89
* 289 838
s 3923
= 288 3924
imp 3925 89
all 3926
imp 3927 89
* 1 3924
+ 3929 18
= 1721 3930
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
imp 3928 3935
imp 3936 89
imp 3922 3937
imp 3907 3938
imp 3892 3939
all 3940
all 3941
spec 3942 17 1488
spec 3887 5 3943
spec 3833 1 3944
+ 838 1
= 3946 1425
imp 3947 89
all 3948
imp 3949 89
= 3779 1721
imp 3951 89
all 3952
imp 3953 89
+ 1721 1
= 3955 5
imp 3956 89
all 3957
imp 3958 89
= 3779 5
imp 3960 89
all 3961
imp 3962 89
imp 3959 3963
imp 3954 3964
= 3834 17
imp 3966 89
all 3967
imp 3968 89
= 3834 5
imp 3970 89
all 3971
imp 3972 89
imp 108 3973
imp 3969 3974
all 3975
s 168
spec 125 3977 1488
spec 3976 805 3978
spec 3965 952 3979
mp 1138 3980 1488
+ 1174 1
= 3982 1425
imp 3983 89
all 3984
imp 3985 89
= 3946 1174
imp 3987 89
all 3988
imp 3989 89
= 3955 1722
imp 3991 89
all 3992
imp 3993 89
+ 1722 1
= 3995 5
imp 3996 89
all 3997
imp 3998 89
imp 3999 3959
imp 3994 4000
+ 2191 1
= 4002 17
imp 4003 89
all 4004
imp 4005 89
= 4002 5
imp 4007 89
all 4008
imp 4009 89
imp 108 4010
imp 4006 4011
all 4012
spec 125 805 1488
spec 4013 951 4014
spec 4001 952 4015
spec 102 805 1488
mp 3990 4016 4017
= 3982 1174
imp 4019 89
all 4020
imp 4021 89
= 3995 1722
imp 4023 89
all 4024
imp 4025 89
imp 3999 3999
imp 4026 4027
+ 2192 1
= 4029 17
imp 4030 89
all 4031
imp 4032 89
= 4029 5
imp 4034 89
all 4035
imp 4036 89
imp 108 4037
imp 4033 4038
all 4039
spec 125 951 1488
spec 4040 951 4041
spec 4028 952 4042
spec 92 951 1488
mp 4022 4043 4044
spec 102 951 1488
mp 3986 4045 4046
mp 3986 4018 4047
mp 3950 3981 4048
mp 1429 3945 4049
mp 3715 4050 1488
mp 3730 4051 1488
intro 4052
intro 4053
intro 4054
gen 4055
gen 4056
gen 4057
mp 3751 1488 4058
mp 3766 4059 1488
intro 4060
mp 3769 3778 4061
intro 4062
mp 3772 3777 4063
intro 4064
mp 3775 3776 4065
intro 4066
mp 3669 3670 4067
intro 4068
mp 2390 1488 4069
imp 1726 3646
all 4071
all 4072
all 4073
= 169 1732
imp 4075 89
all 4076
imp 4077 89
+ 1737 17
= 262 4079
imp 4080 89
all 4081
imp 4082 89
imp 4083 89
imp 4078 4084
imp 4085 89
imp 4086 89
imp 4074 4087
imp 4088 89
imp 4089 89
imp 3623 4090
imp 4091 89
imp 4092 89
imp 3616 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
spec 2426 112 1488
imp 1178 3747
all 4100
all 4101
all 4102
imp 4103 3539
imp 4104 89
imp 4105 89
imp 3700 4106
imp 4107 89
imp 4108 89
imp 3685 4109
imp 4110 89
spec 4096 17 1488
= 3779 1722
imp 4113 89
all 4114
imp 4115 89
imp 3999 3963
imp 4116 4117
spec 3976 951 3978
spec 4118 952 4119
mp 1178 4120 1488
mp 3986 4121 4046
mp 1429 3945 4122
mp 3715 4123 1488
mp 3730 4124 1488
intro 4125
intro 4126
intro 4127
gen 4128
gen 4129
gen 4130
mp 4103 1488 4131
mp 3538 4132 1488
intro 4133
mp 4105 3778 4134
intro 4135
mp 4108 3777 4136
intro 4137
mp 4111 4112 4138
intro 4139
mp 4098 4099 4140
intro 4141
mp 2428 1488 4142
* 1434 112
s 4144
= 288 4145
imp 4146 89
all 4147
imp 4148 89
* 1 4145
+ 4150 18
= 127 4151
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
imp 4149 4156
imp 4157 89
= 1370 4145
imp 4159 89
all 4160
imp 4161 89
+ 4150 262
= 127 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
imp 4162 4168
imp 4169 89
* 1770 127
s 4171
= 1862 4172
imp 4173 89
all 4174
imp 4175 89
* 1 4172
+ 4177 627
= 262 4178
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
imp 4176 4183
imp 4184 89
= 7 4172
imp 4186 89
all 4187
imp 4188 89
+ 4177 5
= 262 4190
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 4189 4195
imp 4196 89
= 262 1
imp 4197 4198
imp 4185 4199
* 2202 262
s 4201
= 169 4202
imp 4203 89
all 4204
imp 4205 89
* 1 4202
+ 4207 17
= 627 4208
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
imp 4206 4213
imp 4214 89
= 7 4202
imp 4216 89
all 4217
imp 4218 89
+ 4207 5
= 627 4220
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
imp 4227 104
imp 4215 4228
all 4229
= 7 3702
imp 4231 89
all 4232
imp 4233 89
+ 3707 5
= 634 4235
imp 4236 89
all 4237
imp 4238 89
imp 4239 89
imp 4234 4240
imp 4241 89
imp 4242 104
imp 3715 4243
all 4244
all 4245
= 805 732
imp 4247 89
all 4248
imp 4249 89
imp 4250 89
imp 731 4251
imp 4252 89
imp 4253 104
imp 3630 4254
all 4255
all 4256
all 4257
spec 745 112 1488
spec 4258 17 4259
spec 4246 964 4260
spec 4230 127 4261
spec 4200 8 4262
mp 4170 4263 1488
+ 1183 1
= 4265 1183
imp 4266 89
all 4267
imp 4268 89
+ 1095 1
= 4270 1095
imp 4271 89
all 4272
imp 4273 89
* 873 127
s 4275
= 780 4276
imp 4277 89
all 4278
imp 4279 89
* 1 4276
+ 4281 112
= 262 4282
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
imp 4280 4287
imp 4288 89
* 1095 127
s 4290
= 7 4291
imp 4292 89
all 4293
imp 4294 89
* 1 4291
+ 4296 5
= 262 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
imp 4295 4302
imp 4303 89
= 3815 4172
imp 4305 89
all 4306
imp 4307 89
+ 4177 135
= 262 4309
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
imp 4308 4314
imp 4315 89
imp 4304 4316
imp 4289 4317
imp 4274 4318
+ 952 1
= 4320 952
imp 4321 89
all 4322
imp 4323 89
* 951 262
s 4325
= 169 4326
imp 4327 89
all 4328
imp 4329 89
* 1 4326
+ 4331 17
= 627 4332
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
imp 4330 4337
imp 4338 89
* 952 262
s 4340
= 7 4341
imp 4342 89
all 4343
imp 4344 89
* 1 4341
+ 4346 5
= 627 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4345 4352
imp 4353 89
= 288 4202
imp 4355 89
all 4356
imp 4357 89
+ 4207 18
= 627 4359
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
imp 4358 4364
imp 4365 89
imp 4354 4366
imp 4339 4367
imp 4324 4368
all 4369
imp 1429 3747
all 4371
all 4372
spec 4373 262 1488
spec 4370 5 4374
spec 4319 1 4375
spec 92 964 1488
mp 4269 4376 4377
mp 3766 4378 1488
mp 3538 4379 1488
mp 4158 4264 4380
mp 2908 4143 4381
intro 4382
mp 3470 4070 4383
intro 4384
mp 3473 3609 4385
intro 4386
mp 3607 3608 4387
intro 4388
mp 3570 1488 4389
intro 4390
gen 4391
mp 3540 3557 4392
intro 4393
dne 4394
mp 3523 1488 4395
intro 4396
gen 4397
mp 3496 3510 4398
intro 4399
dne 4400
intro 4401
mp 1119 1488 1488
intro 4403
intro 4404
mp 1121 1488 4405
intro 4406
dne 4407
mp 1119 4402 4408
intro 4409
mp 1103 1488 1488
intro 4411
intro 4412
mp 1121 1488 4413
intro 4414
dne 4415
mp 1103 4410 4416
intro 4417
mp 1122 1488 1488
intro 4419
intro 4420
mp 1124 1488 4421
intro 4422
dne 4423
mp 1122 4418 4424
intro 4425
mp 248 1488 1488
intro 4427
intro 4428
mp 1124 1488 4429
intro 4430
dne 4431
mp 248 4426 4432
intro 4433
mp 1125 1488 1488
intro 4435
intro 4436
mp 1127 1488 4437
intro 4438
dne 4439
mp 1125 4434 4440
intro 4441
mp 231 1488 1488
intro 4443
intro 4444
mp 1127 1488 4445
intro 4446
dne 4447
mp 231 4442 4448
intro 4449
mp 1128 4450 1488
mp 3479 1488 4451
intro 4452
gen 4453
mp 1130 1488 4454
intro 4455
dne 4456
mp 3468 1488 4457
intro 4458
gen 4459
mp 1133 1488 4460
intro 4461
dne 4462
intro 4463
gen 4464
gen 4465
mp 1229 3467 4466
intro 4467
= 5 51
= 17 51
* 232 17
s 4471
= 677 4472
imp 4473 89
all 4474
imp 4475 89
* 1 4472
+ 4477 127
= 112 4478
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
imp 4476 4483
imp 4484 89
= 7 4472
imp 4486 89
all 4487
imp 4488 89
+ 4477 5
= 112 4490
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 4489 4495
imp 4496 89
imp 4497 3345
imp 4485 4498
= 169 3687
imp 4500 89
all 4501
imp 4502 89
+ 3692 17
= 127 4504
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
imp 4503 4509
imp 4510 89
= 7 3687
imp 4512 89
all 4513
imp 4514 89
+ 3692 5
= 127 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4515 4521
imp 4522 89
imp 4523 104
imp 4511 4524
all 4525
= 627 264
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 261 4531
imp 4532 89
= 627 732
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 731 4538
imp 4539 89
imp 4540 104
imp 4533 4541
all 4542
all 4543
all 4544
spec 745 5 1488
spec 4545 1 4546
spec 743 51 4547
spec 4526 17 4548
spec 4499 51 4549
mp 1076 4550 1488
mp 248 4551 1488
intro 4552
mp 1076 1488 1488
intro 4554
intro 4555
mp 1078 1488 4556
intro 4557
dne 4558
mp 1076 4553 4559
intro 4560
mp 338 1488 1488
intro 4562
intro 4563
mp 1078 1488 4564
intro 4565
dne 4566
mp 338 4561 4567
intro 4568
mp 1079 1488 1488
intro 4570
intro 4571
mp 1081 1488 4572
intro 4573
dne 4574
mp 1079 4569 4575
intro 4576
mp 1081 1488 4429
intro 4578
dne 4579
mp 248 4577 4580
intro 4581
mp 1082 1488 1488
intro 4583
intro 4584
mp 1084 1488 4585
intro 4586
dne 4587
mp 1082 4582 4588
intro 4589
mp 1084 1488 4445
intro 4591
dne 4592
mp 231 4590 4593
intro 4594
mp 1085 4595 1488
mp 4470 1488 4596
intro 4597
gen 4598
mp 1087 1488 4599
intro 4600
dne 4601
mp 4469 1488 4602
intro 4603
gen 4604
mp 1090 1488 4605
intro 4606
dne 4607
intro 4608
gen 4609
mp 1094 4468 4610
intro 4611
= 5 0
* 51 17
s 4614
= 677 4615
imp 4616 89
all 4617
imp 4618 89
* 1 4615
+ 4620 127
= 112 4621
imp 4622 89
all 4623
imp 4624 89
imp 4625 89
imp 4619 4626
imp 4627 89
= 7 4615
imp 4629 89
all 4630
imp 4631 89
+ 4620 5
= 112 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 3345
imp 4628 4641
= 169 3672
imp 4643 89
all 4644
imp 4645 89
+ 3677 17
= 127 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4646 4652
imp 4653 89
= 7 3672
imp 4655 89
all 4656
imp 4657 89
+ 3677 5
= 127 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4658 4664
imp 4665 89
imp 4666 104
imp 4654 4667
all 4668
spec 743 0 4547
spec 4669 17 4670
spec 4642 0 4671
mp 1047 4672 1488
mp 231 4673 1488
intro 4674
mp 1047 1488 1488
intro 4676
intro 4677
mp 1049 1488 4678
intro 4679
dne 4680
mp 1047 4675 4681
intro 4682
mp 310 1488 1488
intro 4684
intro 4685
mp 1049 1488 4686
intro 4687
dne 4688
mp 310 4683 4689
intro 4690
mp 1050 1488 1488
intro 4692
intro 4693
mp 1052 1488 4694
intro 4695
dne 4696
mp 1050 4691 4697
intro 4698
mp 1052 1488 4429
intro 4700
dne 4701
mp 248 4699 4702
intro 4703
mp 1053 1488 1488
intro 4705
intro 4706
mp 1055 1488 4707
intro 4708
dne 4709
mp 1053 4704 4710
intro 4711
mp 1055 1488 4445
intro 4713
dne 4714
mp 231 4712 4715
intro 4716
mp 1056 4717 1488
mp 1823 1488 4718
intro 4719
gen 4720
mp 1058 1488 4721
intro 4722
dne 4723
mp 4613 1488 4724
intro 4725
gen 4726
mp 1061 1488 4727
intro 4728
dne 4729
intro 4730
gen 4731
mp 1064 4612 4732
intro 4733
imp 1034 1007
all 4735
imp 1062 89
all 4737
imp 4738 89
ind 1034
spec 4737 0 1488
mp 325 4741 1488
intro 4742
mp 4739 4740 4743
spec 1007 1 1488
intro 4745
gen 4746
mp 4736 4744 4747
mp 1035 4734 4748
intro 4749
imp 1134 89
all 4751
imp 4752 89
imp 1007 4753
all 4754
imp 1091 89
all 4756
imp 4757 89
ind 1007
spec 4756 51 1488
mp 353 4760 1488
intro 4761
mp 4758 4759 4762
imp 1944 89
all 4764
imp 4765 89
imp 2532 89
imp 1325 4767
spec 1003 5 1488
spec 4768 1 4769
mp 912 4770 1488
imp 1464 89
all 4772
imp 4773 89
spec 4772 13 1488
mp 995 1488 1488
intro 4776
intro 4777
mp 997 1488 4778
intro 4779
dne 4780
mp 995 4775 4781
intro 4782
mp 4774 1488 4783
intro 4784
gen 4785
mp 1000 4771 4786
intro 4787
dne 4788
mp 4766 1488 4789
intro 4790
gen 4791
mp 1006 1488 4792
intro 4793
dne 4794
intro 4795
gen 4796
mp 4755 4763 4797
mp 1008 4750 4798
intro 4799
= 2599 1436
imp 4801 89
all 4802
imp 4803 89
+ 1441 2597
= 17 4805
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
imp 4804 4810
imp 4811 89
imp 4812 89
imp 1433 4813
imp 4814 89
imp 4815 89
imp 248 4816
imp 4817 89
imp 4818 89
imp 231 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 2500 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
+ 112 627
s 4834
+ 4835 1
= 4836 1772
imp 4837 89
all 4838
imp 4839 89
+ 1777 4834
= 17 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4840 4846
imp 4847 89
imp 4848 89
imp 1769 4849
imp 4850 89
imp 4851 89
imp 248 4852
imp 4853 89
imp 4854 89
imp 231 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
all 4861
imp 4862 89
imp 4863 89
imp 2559 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
+ 112 634
s 4870
+ 4871 1
= 4872 2204
imp 4873 89
all 4874
imp 4875 89
+ 2209 4870
= 17 4877
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
imp 4876 4882
imp 4883 89
imp 4884 89
imp 2201 4885
imp 4886 89
imp 4887 89
imp 248 4888
imp 4889 89
imp 4890 89
imp 231 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 2682 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
spec 4903 1 1488
= 127 224
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 222 4911
imp 4912 89
= 127 241
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 239 4918
imp 4919 89
= 634 264
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 261 4925
imp 4926 89
= 634 279
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
imp 277 4932
imp 4933 89
= 634 297
imp 4935 89
all 4936
imp 4937 89
imp 4938 89
imp 295 4939
imp 4940 89
imp 4934 4941
imp 4927 4942
imp 1138 4943
all 4944
all 4945
all 4946
= 169 1145
imp 4948 89
all 4949
imp 4950 89
+ 1150 17
= 127 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4951 4957
imp 4958 89
imp 4959 89
imp 4947 4960
imp 4961 89
imp 4962 89
imp 4920 4963
imp 4964 89
imp 4965 89
imp 4913 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
spec 2557 17 1488
= 216 4615
imp 4973 89
all 4974
imp 4975 89
+ 4620 0
= 112 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
= 233 4472
imp 4985 89
all 4986
imp 4987 89
+ 4477 51
= 112 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4988 4994
imp 4995 89
= 169 514
imp 4997 89
all 4998
imp 4999 89
* 1 514
+ 5001 17
= 627 5002
imp 5003 89
all 5004
imp 5005 89
imp 5006 89
imp 5000 5007
imp 5008 89
* 250 262
s 5010
= 7 5011
imp 5012 89
all 5013
imp 5014 89
* 1 5011
+ 5016 5
= 627 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5015 5022
imp 5023 89
* 289 262
s 5025
= 288 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 18
= 627 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
imp 5024 5039
imp 5009 5040
imp 916 5041
all 5042
all 5043
all 5044
imp 5045 3495
imp 5046 89
imp 5047 89
imp 4996 5048
imp 5049 89
imp 5050 89
imp 4984 5051
imp 5052 89
spec 4969 5 1488
mp 4984 1488 1488
mp 4996 1488 1488
= 3779 1174
imp 5057 89
all 5058
imp 5059 89
* 676 627
s 5061
= 780 5062
imp 5063 89
all 5064
imp 5065 89
* 1 5062
+ 5067 112
= 634 5068
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
imp 5066 5073
imp 5074 89
* 882 627
s 5076
= 7 5077
imp 5078 89
all 5079
imp 5080 89
* 1 5077
+ 5082 5
= 634 5083
imp 5084 89
all 5085
imp 5086 89
imp 5087 89
imp 5081 5088
imp 5089 89
* 1104 627
s 5091
= 3815 5092
imp 5093 89
all 5094
imp 5095 89
* 1 5092
+ 5097 135
= 634 5098
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
imp 5096 5103
imp 5104 89
imp 5090 5105
imp 5075 5106
imp 5060 5107
= 3834 1722
imp 5109 89
all 5110
imp 5111 89
* 678 634
s 5113
= 169 5114
imp 5115 89
all 5116
imp 5117 89
* 1 5114
+ 5119 17
= 805 5120
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
imp 5118 5125
imp 5126 89
* 964 634
s 5128
= 7 5129
imp 5130 89
all 5131
imp 5132 89
* 1 5129
+ 5134 5
= 805 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5133 5140
imp 5141 89
* 965 634
s 5143
= 288 5144
imp 5145 89
all 5146
imp 5147 89
* 1 5144
+ 5149 18
= 805 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5148 5155
imp 5156 89
imp 5142 5157
imp 5127 5158
imp 5112 5159
all 5160
* 249 805
s 5162
= 169 5163
imp 5164 89
all 5165
imp 5166 89
* 1 5163
+ 5168 17
= 838 5169
imp 5170 89
all 5171
imp 5172 89
imp 5173 89
imp 5167 5174
imp 5175 89
* 250 805
s 5177
= 7 5178
imp 5179 89
all 5180
imp 5181 89
* 1 5178
+ 5183 5
= 838 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5182 5189
imp 5190 89
* 289 805
s 5192
= 288 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 18
= 838 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
imp 5191 5206
imp 5176 5207
imp 2394 5208
all 5209
all 5210
spec 5211 17 1488
spec 5161 5 5212
spec 5108 1 5213
+ 805 1
= 5215 951
imp 5216 89
all 5217
imp 5218 89
= 3779 838
imp 5220 89
all 5221
imp 5222 89
= 3946 5
imp 5224 89
all 5225
imp 5226 89
imp 5227 3963
imp 5223 5228
spec 3976 634 3978
spec 5229 873 5230
mp 916 5231 1488
spec 102 634 1488
mp 5219 5232 5233
mp 1264 5214 5234
mp 5009 5235 1488
mp 5024 5236 1488
intro 5237
intro 5238
intro 5239
gen 5240
gen 5241
gen 5242
mp 5045 1488 5243
mp 3494 5244 1488
intro 5245
mp 5047 5056 5246
intro 5247
mp 5050 5055 5248
intro 5249
mp 5053 5054 5250
intro 5251
mp 4971 4972 5252
intro 5253
mp 2559 1488 5254
= 169 1425
imp 5256 89
all 5257
imp 5258 89
imp 643 395
imp 5259 5260
all 5261
all 5262
imp 5263 89
imp 4848 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
all 5270
= 169 1761
imp 5272 89
all 5273
imp 5274 89
imp 5275 815
all 5276
all 5277
imp 5278 89
imp 2244 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 847 395
imp 798 5288
all 5289
all 5290
imp 5291 89
imp 794 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
all 5300
= 1721 807
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 804 5306
imp 5307 89
imp 5308 395
imp 798 5309
all 5310
all 5311
imp 5312 89
imp 794 5313
imp 5314 89
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
all 5321
all 5322
spec 830 17 1488
spec 5323 5 5324
spec 5301 882 5325
spec 5287 1833 5326
+ 127 634
s 5328
+ 5329 1
= 5330 2204
imp 5331 89
all 5332
imp 5333 89
+ 2209 5328
= 17 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
imp 5334 5340
imp 5341 89
imp 5342 89
imp 2201 5343
imp 5344 89
imp 5345 89
imp 248 5346
imp 5347 89
imp 5348 89
imp 231 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 3892 306
all 5358
all 5359
all 5360
+ 262 805
s 5362
+ 5363 1
s 1425
* 5365 5
s 5366
= 5364 5367
imp 5368 89
all 5369
imp 5370 89
* 1 5367
+ 5372 5362
= 17 5373
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 5371 5378
imp 5379 89
imp 5380 89
imp 5361 5381
imp 5382 89
imp 5383 89
imp 248 5384
imp 5385 89
imp 5386 89
imp 231 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
= 112 224
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 222 5400
imp 5401 89
= 112 241
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 239 5407
imp 5408 89
= 627 279
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
imp 277 5414
imp 5415 89
= 627 297
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 295 5421
imp 5422 89
imp 5416 5423
imp 4533 5424
imp 2197 5425
all 5426
all 5427
all 5428
= 112 5335
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5334 5434
imp 5435 89
imp 5436 89
imp 5429 5437
imp 5438 89
imp 5439 89
imp 5409 5440
imp 5441 89
imp 5442 89
imp 5402 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
spec 5393 5 1488
spec 5446 1 1488
* 51 127
s 5451
= 216 5452
imp 5453 89
all 5454
imp 5455 89
* 1 5452
+ 5457 0
= 262 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
imp 5456 5463
imp 5464 89
= 216 1095
imp 5466 89
all 5467
imp 5468 89
= 216 952
imp 5470 89
all 5471
imp 5472 89
* 51 262
s 5474
= 7 5475
imp 5476 89
all 5477
imp 5478 89
* 1 5475
+ 5480 5
= 627 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
imp 5488 4640
imp 5473 5489
spec 5262 0 1488
spec 5490 0 5491
spec 329 1143 1488
mp 5469 5492 5493
mp 5465 5494 1488
mp 231 1488 5495
* 232 127
s 5497
= 233 5498
imp 5499 89
all 5500
imp 5501 89
* 1 5498
+ 5503 51
= 262 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
= 233 1095
imp 5512 89
all 5513
imp 5514 89
= 233 952
imp 5516 89
all 5517
imp 5518 89
* 232 262
s 5520
= 7 5521
imp 5522 89
all 5523
imp 5524 89
* 1 5521
+ 5526 5
= 627 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5525 5532
imp 5533 89
imp 5534 4497
imp 5519 5535
spec 5262 51 1488
spec 5536 51 5537
= 216 873
imp 5539 89
all 5540
imp 5541 89
= 233 6
imp 5543 89
all 5544
imp 5545 89
imp 414 5546
spec 175 51 1488
spec 5547 1143 5548
spec 329 627 1488
mp 5542 5549 5550
mp 5515 5538 5551
mp 5511 5552 1488
mp 248 1488 5553
= 17 838
imp 5555 89
* 289 634
s 5557
= 288 5558
imp 5559 89
all 5560
imp 5561 89
* 1 5558
+ 5563 18
= 805 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
+ 289 1
= 5572 1761
imp 5573 89
all 5574
imp 5575 89
+ 1104 1
= 5577 2193
imp 5578 89
all 5579
imp 5580 89
* 1104 805
s 5582
= 7 5583
imp 5584 89
all 5585
imp 5586 89
* 1 5583
+ 5588 5
= 838 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5587 5594
imp 5595 89
* 1104 262
s 5597
= 7 5598
imp 5599 89
all 5600
imp 5601 89
* 1 5598
+ 5603 5
= 627 5604
imp 5605 89
all 5606
imp 5607 89
imp 5608 89
imp 5602 5609
imp 5610 89
imp 5596 5611
imp 5581 5612
= 169 3888
imp 5614 89
all 5615
imp 5616 89
* 168 838
s 5618
= 7 5619
imp 5620 89
all 5621
imp 5622 89
* 1 5619
+ 5624 5
= 1721 5625
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 5623 5630
imp 5631 89
imp 5632 643
imp 5617 5633
all 5634
spec 5635 3977 1488
spec 5613 8 5636
= 5577 6
imp 5638 89
all 5639
imp 5640 89
imp 3963 5641
spec 175 3977 1488
spec 5642 1174 5643
mp 1726 5644 1488
mp 5576 5637 5645
* 250 634
s 5647
= 7 5648
imp 5649 89
all 5650
imp 5651 89
* 1 5648
+ 5653 5
= 805 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5652 5659
imp 5660 89
* 249 634
s 5662
= 169 5663
imp 5664 89
all 5665
imp 5666 89
* 1 5663
+ 5668 17
= 805 5669
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
imp 5667 5674
imp 5675 89
= 3779 2192
imp 5677 89
all 5678
imp 5679 89
* 676 805
s 5681
= 780 5682
imp 5683 89
all 5684
imp 5685 89
* 1 5682
+ 5687 112
= 838 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5686 5693
imp 5694 89
* 882 805
s 5696
= 7 5697
imp 5698 89
all 5699
imp 5700 89
* 1 5697
+ 5702 5
= 838 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 89
imp 5701 5708
imp 5709 89
= 3815 5583
imp 5711 89
all 5712
imp 5713 89
+ 5588 135
= 838 5715
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 5714 5720
imp 5721 89
imp 5710 5722
imp 5695 5723
imp 5680 5724
= 3834 2869
imp 5726 89
all 5727
imp 5728 89
* 678 838
s 5730
= 169 5731
imp 5732 89
all 5733
imp 5734 89
* 1 5731
+ 5736 17
= 1721 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5735 5742
imp 5743 89
* 964 838
s 5745
= 7 5746
imp 5747 89
all 5748
imp 5749 89
* 1 5746
+ 5751 5
= 1721 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5750 5757
imp 5758 89
* 965 838
s 5760
= 288 5761
imp 5762 89
all 5763
imp 5764 89
* 1 5761
+ 5766 18
= 1721 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
imp 5765 5772
imp 5773 89
imp 5759 5774
imp 5744 5775
imp 5729 5776
all 5777
* 249 1721
s 5779
= 169 5780
imp 5781 89
all 5782
imp 5783 89
* 1 5780
+ 5785 17
= 2191 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5784 5791
imp 5792 89
* 250 1721
s 5794
= 7 5795
imp 5796 89
all 5797
imp 5798 89
* 1 5795
+ 5800 5
= 2191 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5799 5806
imp 5807 89
* 289 1721
s 5809
= 288 5810
imp 5811 89
all 5812
imp 5813 89
* 1 5810
+ 5815 18
= 2191 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5814 5821
imp 5822 89
imp 5808 5823
imp 5793 5824
imp 2990 5825
all 5826
all 5827
spec 5828 17 1488
spec 5778 5 5829
spec 5725 1 5830
mp 1726 5831 1488
= 780 1761
imp 5833 89
all 5834
imp 5835 89
all 5635
s 2986
= 169 5838
imp 5839 89
all 5840
imp 5841 89
* 168 1721
s 5843
= 7 5844
imp 5845 89
all 5846
imp 5847 89
* 1 5844
+ 5849 5
= 2191 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5848 5855
imp 5856 89
imp 5857 814
imp 5842 5858
all 5859
all 5860
= 677 2193
imp 5862 89
all 5863
imp 5864 89
* 676 262
s 5866
= 7 5867
imp 5868 89
all 5869
imp 5870 89
* 1 5867
+ 5872 5
= 627 5873
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
imp 5871 5878
imp 5879 89
= 7 5682
imp 5881 89
all 5882
imp 5883 89
+ 5687 5
= 838 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 89
imp 5884 5890
imp 5891 89
imp 5880 5892
imp 5865 5893
imp 5861 5894
s 3205
= 169 5896
imp 5897 89
all 5898
imp 5899 89
* 168 2191
s 5901
= 7 5902
imp 5903 89
all 5904
imp 5905 89
* 1 5902
+ 5907 5
= 2830 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5906 5913
imp 5914 89
imp 5915 847
imp 5900 5916
all 5917
all 5918
imp 643 5632
imp 5617 5920
imp 5919 5921
all 5922
* 168 2830
s 5924
= 7 5925
imp 5926 89
all 5927
imp 5928 89
* 1 5925
+ 5930 5
= 2947 5931
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
imp 5929 5936
imp 5937 89
imp 5938 5632
imp 626 5939
all 5940
all 5941
imp 814 5857
imp 855 5943
imp 5942 5944
all 5945
all 5946
* 168 2947
s 5948
= 7 5949
imp 5950 89
all 5951
imp 5952 89
* 1 5949
+ 5954 5
= 3135 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5953 5960
imp 5961 89
= 2191 636
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 633 5967
imp 5968 89
imp 5962 5969
imp 626 5970
all 5971
all 5972
= 838 758
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
imp 756 5978
imp 5979 89
imp 5980 5915
imp 855 5981
imp 5973 5982
all 5983
all 5984
all 5985
* 168 3135
s 5987
= 7 5988
imp 5989 89
all 5990
imp 5991 89
v n15
* 1 5988
+ 5994 5
= 5993 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 5992 6000
imp 6001 89
imp 6002 643
imp 626 6003
all 6004
all 6005
imp 862 5938
imp 855 6007
imp 6006 6008
all 6009
all 6010
all 6011
all 6012
v n16
= 6014 840
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 837 6019
imp 6020 89
imp 6021 643
imp 626 6022
all 6023
all 6024
= 3135 636
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 633 6030
imp 6031 89
imp 862 6032
imp 855 6033
imp 6025 6034
all 6035
all 6036
all 6037
all 6038
all 6039
spec 871 634 1488
spec 6040 627 6041
spec 6013 127 6042
spec 5986 112 6043
spec 5947 1425 6044
spec 5923 17 6045
spec 5895 5 6046
mp 5837 6047 1488
= 780 250
imp 6049 89
all 6050
imp 6051 89
= 677 882
imp 6053 89
all 6054
imp 6055 89
= 677 5
imp 6057 89
all 6058
imp 6059 89
imp 3963 6060
imp 6056 6061
= 1370 17
imp 6063 89
all 6064
imp 6065 89
= 1370 5
imp 6067 89
all 6068
imp 6069 89
imp 108 6070
imp 6066 6071
all 6072
spec 125 168 1488
spec 6073 3977 6074
spec 6062 1425 6075
spec 102 168 1488
mp 6052 6076 6077
mp 1765 6078 1488
mp 5836 6048 6079
mp 271 6080 1488
mp 5676 5832 6081
= 3779 2193
imp 6083 89
all 6084
imp 6085 89
* 882 262
s 6087
= 7 6088
imp 6089 89
all 6090
imp 6091 89
* 1 6088
+ 6093 5
= 627 6094
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
imp 6092 6099
imp 6100 89
imp 6101 5710
imp 6086 6102
imp 5861 6103
spec 5923 168 6045
spec 6104 1 6105
mp 5837 6106 1488
mp 1765 6107 1488
mp 286 6108 1488
mp 5661 6082 6109
mp 5571 5646 6110
intro 6111
= 780 1721
imp 6113 89
all 6114
imp 6115 89
= 3779 6
imp 6117 89
all 6118
imp 6119 89
imp 6060 6120
spec 175 168 1488
spec 6121 838 6122
= 113 1721
imp 6124 89
all 6125
imp 6126 89
imp 3345 89
imp 6128 6060
imp 750 6129
spec 210 17 1488
spec 6130 838 6131
= 780 1722
imp 6133 89
all 6134
imp 6135 89
= 677 6
imp 6137 89
all 6138
imp 6139 89
imp 6140 750
spec 437 17 1488
spec 6141 838 6142
imp 6120 6060
spec 437 168 1488
spec 6144 1174 6145
mp 1765 6146 1488
mp 6136 6143 6147
mp 6127 6132 6148
mp 5556 6149 1488
mp 6116 6123 6150
mp 1726 6112 6151
mp 304 1488 6152
intro 6153
s 3043
+ 6155 1
s 2054
* 6157 262
s 6158
= 6156 6159
imp 6160 89
all 6161
imp 6162 89
* 1 6159
+ 6164 3043
= 627 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6163 6170
imp 6171 89
subst 1834 17 838 1488 2062
+ 5 17
s 6174
+ 6175 1
s 2193
* 6177 262
s 6178
= 6176 6179
imp 6180 89
all 6181
imp 6182 89
* 1 6179
+ 6184 6174
= 627 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6183 6190
imp 6191 89
* 1722 127
s 6193
= 169 6194
imp 6195 89
all 6196
imp 6197 89
* 1 6194
+ 6199 17
= 262 6200
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
imp 6198 6205
imp 6206 89
= 1862 6194
imp 6208 89
all 6209
imp 6210 89
+ 6199 627
= 262 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6211 6217
imp 6218 89
* 2192 262
s 6220
= 1890 6221
imp 6222 89
all 6223
imp 6224 89
* 1 6221
+ 6226 634
= 627 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6225 6232
imp 6233 89
= 7 6221
imp 6235 89
all 6236
imp 6237 89
+ 6226 5
= 627 6239
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
imp 6238 6244
imp 6245 89
imp 6246 3042
imp 6234 6247
* 2869 627
s 6249
= 169 6250
imp 6251 89
all 6252
imp 6253 89
* 1 6250
+ 6255 17
= 634 6256
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 6254 6261
imp 6262 89
= 7 6250
imp 6264 89
all 6265
imp 6266 89
+ 6255 5
= 634 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6267 6273
imp 6274 89
imp 6275 104
imp 6263 6276
all 6277
= 7 5663
imp 6279 89
all 6280
imp 6281 89
+ 5668 5
= 805 6283
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 6282 6288
imp 6289 89
imp 6290 104
imp 5676 6291
all 6292
all 6293
= 838 264
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
imp 261 6299
imp 6300 89
= 838 732
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 731 6306
imp 6307 89
imp 6308 104
imp 6301 6309
all 6310
all 6311
all 6312
spec 745 127 1488
spec 6313 112 6314
spec 6294 838 6315
spec 6278 262 6316
spec 6248 5 6317
* 1722 634
s 6319
= 1862 6320
imp 6321 89
all 6322
imp 6323 89
* 1 6320
+ 6325 627
= 805 6326
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
imp 6324 6331
imp 6332 89
= 3995 1761
imp 6334 89
all 6335
imp 6336 89
= 4029 2193
imp 6338 89
all 6339
imp 6340 89
* 2192 805
s 6342
= 7 6343
imp 6344 89
all 6345
imp 6346 89
* 1 6343
+ 6348 5
= 838 6349
imp 6350 89
all 6351
imp 6352 89
imp 6353 89
imp 6347 6354
imp 6355 89
imp 6356 6246
imp 6341 6357
spec 5635 838 1488
spec 6358 262 6359
= 4029 2192
imp 6361 89
all 6362
imp 6363 89
imp 4037 4037
imp 6364 6365
+ 2869 1
= 6367 17
imp 6368 89
all 6369
imp 6370 89
= 6367 5
imp 6372 89
all 6373
imp 6374 89
imp 108 6375
imp 6371 6376
all 6377
spec 125 1174 1488
spec 6378 1174 6379
spec 6366 1425 6380
spec 92 1174 1488
mp 4026 6381 6382
spec 102 1174 1488
mp 6337 6383 6384
mp 6337 6360 6385
mp 6333 6386 1488
mp 6219 6318 6387
* 6 262
s 6389
= 780 6390
imp 6391 89
all 6392
imp 6393 89
* 1 6390
+ 6395 112
= 627 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6394 6401
imp 6402 89
subst 6403 17 838 1488 1488
mp 6207 6388 6404
+ 634 5
s 6406
+ 6407 1
= 6408 6179
imp 6409 89
all 6410
imp 6411 89
+ 6184 6406
= 627 6413
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
imp 6412 6418
imp 6419 89
* 1761 127
s 6421
= 7 6422
imp 6423 89
all 6424
imp 6425 89
* 1 6422
+ 6427 5
= 262 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6426 6433
imp 6434 89
= 3982 6422
imp 6436 89
all 6437
imp 6438 89
+ 6427 838
= 262 6440
imp 6441 89
all 6442
imp 6443 89
imp 6444 89
imp 6439 6445
imp 6446 89
* 2193 262
s 6448
= 3995 6449
imp 6450 89
all 6451
imp 6452 89
* 1 6449
+ 6454 1721
= 627 6455
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 6453 6460
imp 6461 89
= 7 6449
imp 6463 89
all 6464
imp 6465 89
+ 6454 5
= 627 6467
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
imp 6466 6472
imp 6473 89
= 838 1
imp 6474 6475
imp 6462 6476
* 3888 627
s 6478
= 169 6479
imp 6480 89
all 6481
imp 6482 89
* 1 6479
+ 6484 17
= 634 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6483 6490
imp 6491 89
= 7 6479
imp 6493 89
all 6494
imp 6495 89
+ 6484 5
= 634 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6496 6502
imp 6503 89
imp 6504 104
imp 6492 6505
all 6506
spec 6294 1174 6315
spec 6507 805 6508
spec 6477 1 6509
* 1761 634
s 6511
= 3982 6512
imp 6513 89
all 6514
imp 6515 89
* 1 6512
+ 6517 838
= 805 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6516 6523
imp 6524 89
+ 1761 1
= 6526 1761
imp 6527 89
all 6528
imp 6529 89
+ 2193 1
= 6531 2193
imp 6532 89
all 6533
imp 6534 89
* 2193 805
s 6536
= 7 6537
imp 6538 89
all 6539
imp 6540 89
* 1 6537
+ 6542 5
= 838 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6541 6548
imp 6549 89
imp 6550 6474
imp 6535 6551
spec 5635 1174 1488
spec 6552 805 6553
spec 92 1425 1488
mp 6530 6554 6555
mp 6525 6556 1488
mp 6447 6510 6557
* 2054 262
s 6559
= 169 6560
imp 6561 89
all 6562
imp 6563 89
* 1 6560
+ 6565 17
= 627 6566
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 6564 6571
imp 6572 89
subst 6573 17 838 1488 1488
mp 6435 6558 6574
subst 6420 805 1 6575 1488
subst 6192 262 5 6405 6576
subst 6172 838 17 6173 6577
mp 304 1488 6578
intro 6579
mp 5556 6154 6580
intro 6581
dne 6582
intro 6583
intro 6584
intro 6585
gen 6586
gen 6587
gen 6588
mp 1769 1488 6589
mp 4848 6590 1488
intro 6591
mp 4851 5554 6592
intro 6593
mp 4854 5496 6594
intro 6595
mp 4857 5450 6596
intro 6597
mp 5448 5449 6598
intro 6599
intro 6600
mp 5263 1488 1488
intro 6602
intro 6603
mp 5265 1488 6604
intro 6605
dne 6606
mp 5263 6601 6607
intro 6608
mp 4848 1488 1488
intro 6610
intro 6611
mp 5265 1488 6612
intro 6613
dne 6614
mp 4848 6609 6615
intro 6616
mp 5266 6617 1488
mp 5395 1488 6618
intro 6619
gen 6620
mp 5268 1488 6621
intro 6622
dne 6623
mp 5357 1488 6624
intro 6625
gen 6626
mp 5271 5327 6627
intro 6628
dne 6629
mp 4863 5255 6630
intro 6631
mp 4866 4906 6632
intro 6633
mp 4905 1488 6634
intro 6635
gen 6636
mp 3496 3510 6637
intro 6638
dne 6639
intro 6640
mp 897 1488 1488
intro 6642
intro 6643
mp 899 1488 6644
intro 6645
dne 6646
mp 897 6641 6647
intro 6648
mp 881 1488 1488
intro 6650
intro 6651
mp 899 1488 6652
intro 6653
dne 6654
mp 881 6649 6655
intro 6656
mp 900 1488 1488
intro 6658
intro 6659
mp 902 1488 6660
intro 6661
dne 6662
mp 900 6657 6663
intro 6664
mp 902 1488 4429
intro 6666
dne 6667
mp 248 6665 6668
intro 6669
mp 903 1488 1488
intro 6671
intro 6672
mp 905 1488 6673
intro 6674
dne 6675
mp 903 6670 6676
intro 6677
mp 905 1488 4445
intro 6679
dne 6680
mp 231 6678 6681
intro 6682
mp 906 6683 1488
mp 4869 1488 6684
intro 6685
gen 6686
mp 908 1488 6687
intro 6688
dne 6689
mp 4833 1488 6690
intro 6691
gen 6692
mp 911 1488 6693
intro 6694
dne 6695
intro 6696
gen 6697
gen 6698
mp 1004 4800 6699
intro 6700
imp 6290 89
all 6702
imp 847 89
all 6704
imp 6705 89
= 1721 388
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 377 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
all 6716
spec 405 627 1488
spec 6717 262 6718
spec 6706 5 6719
= 7 514
imp 6721 89
all 6722
imp 6723 89
+ 5001 5
= 627 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6724 6730
imp 6731 89
= 169 5062
imp 6733 89
all 6734
imp 6735 89
+ 5067 17
= 634 6737
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
imp 6736 6742
imp 6743 89
= 7 5062
imp 6745 89
all 6746
imp 6747 89
+ 5067 5
= 634 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6748 6754
imp 6755 89
imp 6756 104
imp 6744 6757
= 7 5114
imp 6759 89
all 6760
imp 6761 89
+ 5119 5
= 805 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6762 6768
imp 6769 89
imp 6770 104
imp 5127 6771
all 6772
= 7 5163
imp 6774 89
all 6775
imp 6776 89
+ 5168 5
= 838 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6777 6783
imp 6784 89
imp 6785 104
imp 5176 6786
all 6787
all 6788
= 1721 264
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 261 6794
imp 6795 89
= 1721 732
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 731 6801
imp 6802 89
imp 6803 104
imp 6796 6804
all 6805
all 6806
all 6807
spec 745 262 1488
spec 6808 127 6809
spec 6789 17 6810
spec 6773 1 6811
spec 6758 5 6812
= 780 127
imp 6814 89
all 6815
imp 6816 89
= 677 262
imp 6818 89
all 6819
imp 6820 89
imp 5892 6756
imp 6821 6822
imp 5632 814
imp 798 6824
all 6825
spec 6826 17 1488
spec 6823 1 6827
mp 6817 6828 1488
mp 6290 6829 1488
mp 6732 6813 6830
mp 5009 6831 1488
subst 5892 1 5 6832 1488
mp 5676 1488 6833
intro 6834
gen 6835
mp 6703 6720 6836
intro 6837
dne 6838
intro 6839
intro 6840
intro 6841
gen 6842
gen 6843
gen 6844
gen 6845
gen 6846
gen 6847
gen 6848
mp 872 6701 6849
intro 6850
imp 494 453
imp 414 6852
all 6853
+ 262 17
+ 6855 1
= 6856 5
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
imp 6854 6861
imp 6862 89
imp 6863 89
imp 414 6864
imp 6865 89
imp 6866 89
all 6867
+ 2321 1
= 6869 5
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 456 6874
imp 6875 89
imp 6876 89
imp 414 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
spec 466 113 1488
spec 6882 5 6883
= 169 634
imp 6885 89
all 6886
imp 6887 89
imp 6888 5288
all 6889
all 6890
imp 6891 89
imp 1241 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
imp 6897 89
all 6898
imp 6899 89
imp 814 765
imp 798 6901
all 6902
all 6903
imp 6904 89
all 6905
+ 262 1
= 6907 5
imp 6908 89
all 6909
imp 6910 89
= 8 262
imp 6912 89
all 6913
imp 6914 89
imp 6915 453
imp 414 6916
all 6917
+ 627 1
= 6919 5
imp 6920 89
all 6921
imp 6922 89
imp 847 765
imp 6888 6924
all 6925
all 6926
imp 6927 89
all 6928
imp 6929 89
imp 6923 6930
imp 6918 6931
imp 414 6932
+ 634 1
= 6934 5
imp 6935 89
all 6936
imp 6937 89
imp 5632 765
imp 626 6939
all 6940
all 6941
imp 6942 89
all 6943
imp 6944 89
imp 6938 6945
imp 456 6946
imp 414 6947
all 6948
= 5215 5
imp 6950 89
all 6951
imp 6952 89
imp 5969 765
imp 626 6954
all 6955
all 6956
imp 6957 89
all 6958
imp 6959 89
imp 6953 6960
imp 456 6961
imp 414 6962
all 6963
all 6964
spec 778 127 1488
spec 6965 112 6966
spec 6949 17 6967
spec 6933 1 6968
mp 414 6969 1488
mp 6854 6970 1488
= 6907 6855
imp 6972 89
all 6973
imp 6974 89
= 6919 2321
imp 6976 89
all 6977
imp 6978 89
imp 6873 6923
imp 6979 6980
= 6934 17
imp 6982 89
all 6983
imp 6984 89
imp 108 6938
imp 6985 6986
all 6987
spec 125 127 1488
spec 6988 1831 6989
spec 6981 1 6990
= 1831 1831
spec 6973 5 1488
refl 1831
law 6994
mp 6992 6993 6995
intro 6996
mp 6975 6991 6997
mp 6860 6998 1488
mp 6911 6971 6999
= 169 805
imp 7001 89
all 7002
imp 7003 89
imp 5632 395
imp 7004 7005
all 7006
all 7007
imp 7008 89
imp 1382 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
* 678 112
s 7018
= 677 7019
imp 7020 89
all 7021
imp 7022 89
* 1 7019
+ 7024 127
= 5 7025
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
imp 7023 7030
imp 7031 89
= 7 511
imp 7033 89
all 7034
imp 7035 89
* 1 511
+ 7037 5
= 127 7038
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
imp 7036 7043
imp 7044 89
= 112 7038
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 7036 7050
imp 7051 89
imp 7045 7052
imp 6888 7053
all 7054
all 7055
imp 7056 89
imp 7032 7057
imp 7058 89
imp 7059 89
all 7060
imp 6915 546
imp 414 7062
all 7063
= 8 627
imp 7065 89
all 7066
imp 7067 89
imp 7068 612
imp 414 7069
all 7070
* 1143 127
s 7072
= 169 7073
imp 7074 89
all 7075
imp 7076 89
* 1 7073
+ 7078 17
= 5 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7077 7084
imp 7085 89
= 262 636
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 633 7091
imp 7092 89
imp 7093 650
imp 7004 7094
all 7095
all 7096
imp 7097 89
imp 7086 7098
imp 7099 89
imp 7100 89
all 7101
imp 7102 89
imp 449 7103
imp 7071 7104
imp 608 7105
imp 449 498
imp 414 7107
all 7108
= 5 5002
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
imp 5000 7114
imp 7115 89
= 627 807
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 804 7121
imp 7122 89
= 112 807
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 804 7128
imp 7129 89
imp 7123 7130
imp 626 7131
all 7132
all 7133
imp 7134 89
imp 7116 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 494 7140
imp 7109 7141
imp 490 7142
all 7143
spec 666 1 1488
spec 665 5 7145
spec 7144 112 7146
spec 7106 17 7147
mp 410 7148 1488
mp 7064 7149 1488
= 6869 17
imp 7151 89
all 7152
imp 7153 89
= 113 2321
imp 7155 89
all 7156
imp 7157 89
+ 634 127
= 128 7159
imp 7160 89
all 7161
imp 7162 89
+ 7159 1
= 7164 5
imp 7165 89
all 7166
imp 7167 89
imp 7168 750
imp 7163 7169
= 6907 17
imp 7171 89
all 7172
imp 7173 89
imp 108 6911
imp 7174 7175
all 7176
spec 125 17 1488
spec 7177 6855 7178
spec 7170 5 7179
+ 17 262
= 7181 6855
spec 7156 262 1488
= 113 1833
spec 15 17 1488
spec 7184 262 7185
mp 7182 7183 7186
intro 7187
mp 7158 7180 7188
mp 7154 7189 1488
mp 117 7150 7190
= 169 838
imp 7192 89
all 7193
imp 7194 89
imp 5857 395
imp 7195 7196
all 7197
all 7198
imp 7199 89
imp 2278 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
spec 7206 1 1488
imp 847 7052
imp 6888 7210
all 7211
all 7212
imp 7213 89
imp 7032 7214
imp 7215 89
spec 7012 17 1488
mp 7032 1488 1488
= 780 805
imp 7219 89
all 7220
imp 7221 89
= 262 4235
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
imp 4234 7227
imp 7228 89
= 127 4235
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 4234 7234
imp 7235 89
imp 7229 7236
imp 7222 7237
= 262 807
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 804 7243
imp 7244 89
imp 7123 7245
imp 7195 7246
all 7247
spec 7248 5 1488
spec 7238 1 7249
mp 6888 7250 1488
= 7 3894
imp 7252 89
all 7253
imp 7254 89
+ 3899 5
= 1721 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7255 7261
imp 7262 89
imp 7263 7229
imp 7222 7264
imp 5857 7123
imp 7195 7266
all 7267
spec 7268 5 1488
spec 7265 1 7269
mp 6888 7270 1488
mp 847 7271 1488
mp 7045 7251 7272
intro 7273
intro 7274
gen 7275
gen 7276
mp 7213 7218 7277
intro 7278
mp 7216 7217 7279
intro 7280
mp 7014 7209 7281
intro 7282
intro 7283
mp 7056 1488 1488
intro 7285
intro 7286
mp 7058 1488 7287
intro 7288
dne 7289
mp 7056 7284 7290
intro 7291
intro 7218
intro 7293
mp 7058 1488 7294
intro 7295
dne 7296
mp 7032 7292 7297
intro 7298
mp 7059 7299 1488
mp 7208 1488 7300
intro 7301
gen 7302
mp 7061 7191 7303
intro 7304
dne 7305
mp 7017 1488 7306
intro 7307
gen 7308
mp 6906 7000 7309
intro 7310
dne 7311
intro 7312
mp 6860 1488 1488
intro 7314
intro 7315
mp 6862 1488 7316
intro 7317
dne 7318
mp 6860 7313 7319
intro 7320
mp 6854 1488 1488
intro 7322
intro 7323
mp 6862 1488 7324
intro 7325
dne 7326
mp 6854 7321 7327
intro 7328
mp 6863 1488 1488
intro 7330
intro 7331
mp 6865 1488 7332
intro 7333
dne 7334
mp 6863 7329 7335
intro 7336
mp 414 1488 1488
intro 7338
intro 7339
mp 6865 1488 7340
intro 7341
dne 7342
mp 414 7337 7343
intro 7344
mp 6866 7345 1488
mp 6900 1488 7346
intro 7347
gen 7348
mp 6868 6884 7349
intro 7350
dne 7351
gen 7352
gen 7353
gen 7354
gen 7355
mp 831 6851 7356
intro 7357
= 169 127
imp 7359 89
all 7360
imp 7361 89
imp 814 7052
imp 7362 7363
all 7364
all 7365
imp 7366 89
all 7367
imp 7368 89
imp 449 7369
all 7370
= 25 17
imp 7372 89
all 7373
imp 7374 89
spec 7370 5 1488
spec 92 5 1488
mp 7375 7376 7377
intro 7378
= 169 676
imp 7380 89
all 7381
imp 7382 89
imp 7383 7363
all 7384
all 7385
imp 7386 89
all 7387
imp 7388 89
imp 553 7389
imp 7370 7390
all 7391
= 2 17
imp 7393 89
all 7394
imp 7395 89
= 169 0
imp 7397 89
all 7398
imp 7399 89
imp 7400 766
all 7401
all 7402
imp 7403 89
all 7404
imp 7405 89
imp 7396 7406
ind 7370
= 627 7038
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
imp 7036 7413
imp 7414 89
= 0 388
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 377 7420
imp 7421 89
imp 7415 7422
imp 7400 7423
all 7424
all 7425
spec 7404 0 1488
= 169 17
imp 7428 89
all 7429
imp 7430 89
spec 181 5 1488
= 780 0
imp 7433 89
all 7434
imp 7435 89
= 780 5
imp 7437 89
all 7438
imp 7439 89
imp 97 7440
imp 7436 7441
= 677 17
imp 7443 89
all 7444
imp 7445 89
imp 108 6060
imp 7446 7447
all 7448
spec 125 6 1488
spec 7449 0 7450
spec 7442 5 7451
mp 7400 7452 1488
spec 97 5 1488
mp 7396 7453 7454
mp 7431 7432 7455
intro 7456
dne 7457
intro 7458
intro 7459
gen 7460
gen 7461
mp 7426 7427 7462
intro 7463
intro 7464
mp 7407 7408 7465
mp 449 1488 1488
= 169 678
imp 7468 89
all 7469
imp 7470 89
imp 847 650
imp 7471 7472
all 7473
all 7474
imp 7475 89
all 7476
imp 7477 89
imp 4242 89
all 7479
imp 814 89
all 7481
imp 7482 89
= 838 388
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 377 7488
imp 7489 89
imp 7490 89
all 7491
imp 7492 89
all 7493
spec 405 262 1488
spec 7494 127 7495
spec 7483 5 7496
= 169 1143
imp 7498 89
all 7499
imp 7500 89
imp 5632 7130
imp 7501 7502
all 7503
all 7504
imp 7505 89
all 7506
imp 7507 89
= 169 5867
imp 7509 89
all 7510
imp 7511 89
+ 5872 17
= 5 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7512 7518
imp 7519 89
imp 7245 7130
imp 798 7521
all 7522
all 7523
imp 7524 89
imp 7520 7525
imp 7526 89
imp 7527 89
all 7528
= 216 262
imp 7530 89
all 7531
imp 7532 89
= 59 627
imp 7534 89
all 7535
imp 7536 89
imp 6915 7537
imp 414 7538
all 7539
* 678 627
s 7541
= 169 7542
imp 7543 89
all 7544
imp 7545 89
* 1 7542
+ 7547 17
= 5 7548
imp 7549 89
all 7550
imp 7551 89
imp 7552 89
imp 7546 7553
imp 7554 89
= 627 840
imp 7556 89
all 7557
imp 7558 89
imp 7559 89
imp 837 7560
imp 7561 89
= 112 840
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
imp 837 7567
imp 7568 89
imp 7562 7569
imp 6888 7570
all 7571
all 7572
imp 7573 89
imp 7555 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 6915 7579
imp 7540 7580
imp 7533 7581
= 216 627
imp 7583 89
all 7584
imp 7585 89
= 59 634
imp 7587 89
all 7588
imp 7589 89
imp 449 7590
imp 414 7591
all 7592
= 5 5669
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 5667 7598
imp 7599 89
= 634 5625
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 5623 7605
imp 7606 89
= 112 5625
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
imp 5623 7612
imp 7613 89
imp 7607 7614
imp 626 7615
all 7616
all 7617
imp 7618 89
imp 7600 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
imp 7068 7624
imp 7593 7625
imp 7586 7626
all 7627
= 805 636
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 633 7633
imp 7634 89
imp 7635 650
imp 626 7636
all 7637
all 7638
imp 7639 89
imp 622 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 449 7645
imp 615 7646
imp 608 7647
all 7648
all 7649
spec 666 5 1488
spec 7650 112 7651
spec 7628 17 7652
spec 7582 1 7653
mp 490 7654 1488
= 8 634
imp 7656 89
all 7657
imp 7658 89
imp 7659 7537
imp 414 7660
spec 7661 1 1488
mp 414 7662 1488
= 128 627
imp 7664 89
all 7665
imp 7666 89
= 25 262
imp 7668 89
all 7669
imp 7670 89
imp 6911 108
imp 7671 7672
spec 125 1 1488
spec 124 112 7674
spec 7673 262 7675
mp 494 7676 1488
mp 7667 7677 1488
mp 7068 7663 7678
intro 7679
intro 7680
gen 7681
mp 501 7655 7682
= 6934 127
imp 7684 89
all 7685
imp 7686 89
= 25 805
imp 7688 89
all 7689
imp 7690 89
imp 6953 108
imp 7691 7692
spec 124 627 7674
spec 7693 112 7694
= 7 3785
imp 7696 89
all 7697
imp 7698 89
+ 3790 5
= 805 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7699 7705
imp 7706 89
= 8 805
imp 7708 89
all 7709
imp 7710 89
imp 7707 7711
= 8 838
imp 7713 89
all 7714
imp 7715 89
imp 847 7716
all 7717
= 8 1721
imp 7719 89
all 7720
imp 7721 89
imp 6713 7722
all 7723
all 7724
spec 671 627 1488
spec 7725 262 7726
spec 7718 17 7727
spec 7712 1 7728
mp 4242 7729 1488
mp 7659 7695 7730
mp 7687 7731 1488
mp 494 7683 7732
= 169 873
imp 7734 89
all 7735
imp 7736 89
imp 5857 7569
imp 7737 7738
all 7739
all 7740
imp 7741 89
all 7742
imp 7743 89
spec 7742 1 1488
= 5 262
imp 7746 89
= 780 634
imp 7748 89
all 7749
imp 7750 89
= 627 6778
imp 7752 89
all 7753
imp 7754 89
imp 7755 89
imp 6777 7756
imp 7757 89
= 127 6778
imp 7759 89
all 7760
imp 7761 89
imp 7762 89
imp 6777 7763
imp 7764 89
imp 7758 7765
imp 7751 7766
= 262 5625
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 5623 7772
imp 7773 89
imp 7607 7774
imp 7004 7775
all 7776
spec 7777 5 1488
spec 7767 1 7778
mp 798 7779 1488
= 7 5780
imp 7781 89
all 7782
imp 7783 89
+ 5785 5
= 2191 7785
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 7784 7790
imp 7791 89
imp 7792 7758
imp 7751 7793
imp 5915 7607
imp 7004 7795
all 7796
spec 7797 5 1488
spec 7794 1 7798
mp 798 7799 1488
mp 5632 7800 1488
mp 7245 7780 7801
intro 7802
= 25 627
imp 7804 89
all 7805
imp 7806 89
imp 2775 89
imp 7808 7440
imp 121 7809
spec 210 5 1488
spec 7810 262 7811
= 780 6
imp 7813 89
all 7814
imp 7815 89
imp 7816 121
spec 437 5 1488
spec 7817 262 7818
mp 7501 7819 1488
mp 7807 7812 7820
mp 7747 7821 1488
mp 798 7803 7822
mp 7130 1488 7823
intro 7824
* 6 805
s 7826
= 169 7827
imp 7828 89
all 7829
imp 7830 89
* 1 7827
+ 7832 17
= 127 7833
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 7831 7838
imp 7839 89
subst 2085 5 262 1488 2117
* 1143 838
s 7842
= 7 7843
imp 7844 89
all 7845
imp 7846 89
* 1 7843
+ 7848 5
= 1721 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7847 7854
imp 7855 89
* 873 805
s 7857
= 7 7858
imp 7859 89
all 7860
imp 7861 89
* 1 7858
+ 7863 5
= 127 7864
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 7862 7869
imp 7870 89
= 677 7843
imp 7872 89
all 7873
imp 7874 89
+ 7848 127
= 1721 7876
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
imp 7875 7881
imp 7882 89
* 873 1721
s 7884
= 1370 7885
imp 7886 89
all 7887
imp 7888 89
* 1 7885
+ 7890 262
= 2191 7891
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
imp 7889 7896
imp 7897 89
= 7 7885
imp 7899 89
all 7900
imp 7901 89
+ 7890 5
= 2191 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7902 7908
imp 7909 89
imp 7910 3132
imp 7898 7911
* 951 2191
s 7913
= 169 7914
imp 7915 89
all 7916
imp 7917 89
* 1 7914
+ 7919 17
= 2830 7920
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
imp 7918 7925
imp 7926 89
= 7 7914
imp 7928 89
all 7929
imp 7930 89
+ 7919 5
= 2830 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7931 7937
imp 7938 89
imp 7939 104
imp 7927 7940
all 7941
* 249 2830
s 7943
= 169 7944
imp 7945 89
all 7946
imp 7947 89
* 1 7944
+ 7949 17
= 2947 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7948 7955
imp 7956 89
= 7 7944
imp 7958 89
all 7959
imp 7960 89
+ 7949 5
= 2947 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 104
imp 7957 7970
all 7971
all 7972
= 3135 264
imp 7974 89
all 7975
imp 7976 89
imp 7977 89
imp 261 7978
imp 7979 89
= 3135 732
imp 7981 89
all 7982
imp 7983 89
imp 7984 89
imp 731 7985
imp 7986 89
imp 7987 104
imp 7980 7988
all 7989
all 7990
all 7991
spec 745 838 1488
spec 7992 805 7993
spec 7973 262 7994
spec 7942 112 7995
spec 7912 1 7996
mp 7883 7997 1488
mp 7856 7998 1488
subst 7871 112 1 7999 1488
intro 8000
* 6 1721
s 8002
= 169 8003
imp 8004 89
all 8005
imp 8006 89
* 1 8003
+ 8008 17
= 2191 8009
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 8007 8014
imp 8015 89
= 1 627
refl 262
law 8018
subst 8017 262 5 7841 8019
subst 8016 5 262 8020 1488
mp 7856 8001 8021
subst 7840 262 5 7841 8022
mp 7130 1488 8023
intro 8024
mp 7747 7825 8025
intro 8026
dne 8027
intro 8028
intro 8029
gen 8030
gen 8031
mp 7505 7745 8032
intro 8033
intro 8034
mp 7524 1488 1488
intro 8036
intro 8037
mp 7526 1488 8038
intro 8039
dne 8040
mp 7524 8035 8041
intro 8042
mp 7520 1488 1488
intro 8044
intro 8045
mp 7526 1488 8046
intro 8047
dne 8048
mp 7520 8043 8049
intro 8050
mp 7527 8051 1488
mp 7744 1488 8052
intro 8053
gen 8054
mp 7529 7733 8055
intro 8056
dne 8057
mp 7508 1488 8058
intro 8059
gen 8060
mp 7480 7497 8061
intro 8062
dne 8063
mp 7478 1488 8064
intro 8065
gen 8066
mp 7368 7467 8067
intro 8068
dne 8069
intro 8070
= 25 168
imp 8072 89
all 8073
imp 8074 89
imp 186 108
imp 8075 8076
spec 124 193 7674
spec 8077 17 8078
spec 102 1 1488
mp 102 8079 8080
mp 553 8081 1488
mp 449 8071 8082
intro 8083
intro 8084
gen 8085
mp 7392 7466 8086
mp 7371 7379 8087
intro 8088
intro 8089
intro 8090
gen 8091
gen 8092
gen 8093
gen 8094
mp 779 7358 8095
intro 8096
+ 585 5
= 8098 262
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 731 8103
imp 8104 89
+ 585 17
= 8106 262
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
imp 261 8111
imp 8112 89
= 780 5867
imp 8114 89
all 8115
imp 8116 89
* 5867 1
+ 8118 112
= 8119 627
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8117 8124
imp 8125 89
+ 8118 5
= 8127 627
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 5871 8132
imp 8133 89
imp 8134 2775
imp 8126 8135
* 7542 1
+ 8137 17
= 8138 634
imp 8139 89
all 8140
imp 8141 89
imp 8142 89
imp 7546 8143
imp 8144 89
= 7 7542
imp 8146 89
all 8147
imp 8148 89
+ 8137 5
= 8150 634
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
imp 8157 104
imp 8145 8158
all 8159
= 702 805
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
imp 701 8165
imp 8166 89
= 359 805
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 357 8172
imp 8173 89
imp 8174 104
imp 8167 8175
all 8176
all 8177
spec 721 127 1488
spec 8178 372 8179
spec 8160 5 8180
spec 8136 1 8181
imp 5880 8134
* 629 1
+ 8184 5
= 8185 634
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 633 8190
imp 8191 89
imp 643 8192
all 8193
= 805 388
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 377 8199
imp 8200 89
= 379 805
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 377 8206
imp 8207 89
imp 8201 8208
all 8209
all 8210
spec 726 127 1488
spec 8211 112 8212
spec 8194 17 8213
spec 8183 5 8214
mp 271 8215 1488
mp 8113 8182 8216
spec 8183 1 8214
mp 739 8218 1488
mp 8105 8217 8219
intro 8220
intro 8221
gen 8222
gen 8223
gen 8224
gen 8225
gen 8226
mp 746 8097 8227
intro 8228
mp 377 1488 1488
intro 8230
intro 8231
mp 394 1488 8232
intro 8233
dne 8234
mp 377 1488 8235
mp 392 1488 1488
intro 8237
intro 8238
mp 394 1488 8239
intro 8240
dne 8241
spec 8108 1 1488
* 257 5
+ 8244 17
= 8245 1
subst 3045 127 388 1488 3047
= 8245 42
= 585 263
spec 66 373 1488
spec 8249 1 8250
refl 379
law 8252
subst 8248 378 387 8251 8253
subst 8246 388 127 8247 8254
mp 380 8243 8255
intro 8256
mp 8110 1488 8257
intro 8258
gen 8259
mp 391 8242 8260
intro 8261
dne 8262
mp 383 8236 8263
intro 8264
intro 8265
gen 8266
gen 8267
gen 8268
gen 8269
mp 727 8229 8270
intro 8271
imp 688 89
all 8273
+ 683 17
= 684 8275
= 2064 1833
imp 8277 3040
+ 1 262
= 8279 13
= 262 5
imp 8280 8281
all 8282
spec 46 112 1488
spec 8283 17 8284
spec 8278 683 8285
+ 3480 127
= 8287 1
* 678 1
+ 8289 112
+ 3480 112
= 8290 8291
imp 449 2775
imp 121 8293
spec 214 5 1488
spec 8294 1 8295
= 780 678
imp 8297 89
all 8298
imp 8299 89
= 677 1143
imp 8301 89
all 8302
imp 8303 89
+ 921 112
= 8305 627
+ 8289 127
= 8307 627
imp 8308 204
imp 8306 8309
imp 8304 8310
= 1370 873
imp 8312 89
all 8313
imp 8314 89
+ 1144 127
= 8316 634
* 1143 1
+ 8318 262
= 8319 634
imp 8320 204
imp 8317 8321
imp 8315 8322
all 8323
= 1862 951
imp 8325 89
all 8326
imp 8327 89
+ 1958 262
= 8329 805
* 873 1
+ 8331 17
= 8332 805
imp 8333 204
imp 8330 8334
imp 8328 8335
all 8336
all 8337
= 677 1174
imp 8339 89
all 8340
imp 8341 89
+ 2361 112
= 8343 838
* 951 1
+ 8345 17
= 8346 838
imp 8347 204
imp 8344 8348
imp 8342 8349
all 8350
all 8351
all 8352
= 684 1721
= 687 1721
imp 8355 204
imp 8354 8356
imp 682 8357
all 8358
all 8359
all 8360
all 8361
spec 696 262 1488
spec 8362 127 8363
spec 8353 17 8364
spec 8338 112 8365
spec 8324 1 8366
spec 8311 5 8367
mp 8300 8368 1488
mp 688 8369 1488
mp 685 8370 1488
mp 108 8296 8371
= 1370 1143
imp 8373 89
all 8374
imp 8375 89
= 8287 627
= 8290 627
imp 8378 449
imp 8377 8379
imp 8376 8380
= 1862 873
imp 8382 89
all 8383
imp 8384 89
+ 1144 262
= 8386 634
+ 8318 127
= 8388 634
imp 8389 204
imp 8387 8390
imp 8385 8391
all 8392
= 1890 951
imp 8394 89
all 8395
imp 8396 89
+ 1958 627
= 8398 805
imp 8399 8334
imp 8397 8400
all 8401
all 8402
spec 8353 112 8364
spec 8403 17 8404
spec 8393 5 8405
spec 8381 1 8406
mp 682 8407 1488
mp 685 8408 1488
mp 688 8409 1488
mp 204 8372 8410
subst 2085 5 1 8411 2117
subst 1505 1 5 8412 1548
refl 8275
law 8414
subst 8292 5 1 8413 8415
= 1 8305
refl 687
law 8418
subst 8417 687 262 1488 8419
subst 3042 687 8275 8416 8420
subst 8288 262 8275 8421 1488
mp 8276 8286 8422
mp 2829 1488 8423
intro 8424
gen 8425
mp 8274 1488 8426
intro 8427
dne 8428
mp 37 1488 8429
intro 8430
gen 8431
mp 705 1488 8432
intro 8433
dne 8434
intro 8435
mp 713 1488 1488
intro 8437
intro 8438
mp 715 1488 8439
intro 8440
dne 8441
mp 713 8436 8442
intro 8443
mp 357 1488 1488
intro 8445
intro 8446
mp 715 1488 8447
intro 8448
dne 8449
mp 357 8444 8450
intro 8451
mp 716 8452 1488
intro 8453
mp 706 1488 1488
intro 8455
intro 8456
mp 708 1488 8457
intro 8458
dne 8459
mp 706 8454 8460
intro 8461
mp 701 1488 1488
intro 8463
intro 8464
mp 708 1488 8465
intro 8466
dne 8467
mp 701 8462 8468
intro 8469
mp 709 8470 1488
intro 8471
intro 8472
gen 8473
gen 8474
gen 8475
gen 8476
mp 722 8272 8477
intro 8478
s 8287
+ 8480 1
= 8481 8287
imp 8482 89
all 8483
imp 8484 89
spec 181 684 1488
+ 8305 1
= 8487 8287
imp 8488 89
all 8489
imp 8490 89
= 8481 8305
imp 8492 89
all 8493
imp 8494 89
+ 3752 262
s 8496
+ 8497 1
* 1143 17
+ 8499 127
= 8498 8500
imp 8501 89
all 8502
imp 8503 89
+ 8500 1
= 8505 5
imp 8506 89
all 8507
imp 8508 89
= 8498 5
imp 8510 89
all 8511
imp 8512 89
imp 8509 8513
imp 8504 8514
+ 4275 627
s 8516
+ 8517 1
= 8518 17
imp 8519 89
all 8520
imp 8521 89
= 8518 5
imp 8523 89
all 8524
imp 8525 89
imp 108 8526
imp 8522 8527
all 8528
s 684
spec 125 8530 1488
spec 8529 687 8531
spec 8515 684 8532
+ 3480 678
+ 8534 1
= 8535 8305
imp 8536 89
all 8537
imp 8538 89
= 8481 8534
imp 8540 89
all 8541
imp 8542 89
+ 3752 1143
= 8498 8544
imp 8545 89
all 8546
imp 8547 89
+ 8544 1
= 8549 5
imp 8550 89
all 8551
imp 8552 89
imp 8553 8513
imp 8548 8554
+ 683 676
spec 8529 8556 8531
spec 8555 687 8557
+ 3480 676
+ 8559 1
= 8560 8534
imp 8561 89
all 8562
imp 8563 89
= 8481 8559
imp 8565 89
all 8566
imp 8567 89
+ 3752 678
= 8498 8569
imp 8570 89
all 8571
imp 8572 89
+ 8569 1
= 8574 5
imp 8575 89
all 8576
imp 8577 89
imp 8578 8513
imp 8573 8579
+ 683 249
spec 8529 8581 8531
spec 8580 8556 8582
= 8530 8581
= 8480 1
imp 8585 8513
spec 110 8530 1488
spec 8586 8581 8587
= 1 8559
addS 683 112
law 8590
refl 8581
law 8592
subst 8589 8581 8530 8591 8593
mp 8584 8588 8594
mp 8568 8583 8595
+ 3480 1
= 8597 3480
imp 8598 89
all 8599
imp 8600 89
+ 3752 1
= 8602 3752
imp 8603 89
all 8604
imp 8605 89
+ 3752 5
= 8574 8607
imp 8608 89
all 8609
imp 8610 89
imp 6070 8611
imp 8606 8612
+ 4275 1
= 8614 4275
imp 8615 89
all 8616
imp 8617 89
+ 4275 17
+ 8619 1
+ 4275 5
= 8620 8621
imp 8622 89
all 8623
imp 8624 89
imp 108 8625
imp 8618 8626
all 8627
+ 4325 1
= 8629 112
imp 8630 89
all 8631
imp 8632 89
+ 4325 17
+ 8634 1
= 8635 135
imp 8636 89
all 8637
imp 8638 89
imp 108 8639
imp 8633 8640
all 8641
all 8642
spec 144 683 1488
spec 8643 683 8644
spec 8628 249 8645
spec 8613 676 8646
spec 92 683 1488
mp 8601 8647 8648
mp 682 8649 1488
mp 8564 8596 8650
mp 8543 8558 8651
+ 921 1
= 8653 8305
imp 8654 89
all 8655
imp 8656 89
= 8535 921
imp 8658 89
all 8659
imp 8660 89
= 8549 8499
imp 8662 89
all 8663
imp 8664 89
+ 8499 1
= 8666 5
imp 8667 89
all 8668
imp 8669 89
imp 8670 8553
imp 8665 8671
+ 4275 873
+ 8673 1
= 8674 17
imp 8675 89
all 8676
imp 8677 89
= 8674 5
imp 8679 89
all 8680
imp 8681 89
imp 108 8682
imp 8678 8683
all 8684
spec 125 8556 1488
spec 8685 686 8686
spec 8672 687 8687
* 678 168
+ 8689 1
= 8690 921
imp 8691 89
all 8692
imp 8693 89
= 8535 8689
imp 8695 89
all 8696
imp 8697 89
* 1143 249
= 8549 8699
imp 8700 89
all 8701
imp 8702 89
+ 8699 1
= 8704 5
imp 8705 89
all 8706
imp 8707 89
imp 8708 8553
imp 8703 8709
* 676 6
spec 8685 8711 8686
spec 8710 686 8712
= 8556 8711
= 8534 1
imp 8715 8553
spec 110 8556 1488
spec 8716 8711 8717
= 1 8689
mulS 676 5
law 8720
refl 8711
law 8722
subst 8719 8711 8556 8721 8723
mp 8714 8718 8724
mp 8698 8713 8725
= 1370 678
imp 8727 89
all 8728
imp 8729 89
= 1862 1143
imp 8731 89
all 8732
imp 8733 89
= 8704 1144
imp 8735 89
all 8736
imp 8737 89
imp 7440 8738
imp 8734 8739
= 1890 873
imp 8741 89
all 8742
imp 8743 89
* 873 17
+ 8745 1
= 8746 1958
imp 8747 89
all 8748
imp 8749 89
imp 108 8750
imp 8744 8751
all 8752
+ 951 1
= 8754 112
imp 8755 89
all 8756
imp 8757 89
* 951 17
+ 8759 1
= 8760 148
imp 8761 89
all 8762
imp 8763 89
imp 108 8764
imp 8758 8765
all 8766
all 8767
spec 157 676 1488
spec 8768 676 8769
spec 8753 6 8770
spec 8740 1 8771
spec 92 676 1488
mp 8730 8772 8773
mp 186 8774 1488
mp 8694 8726 8775
mp 8661 8688 8776
= 687 687
spec 8655 17 1488
mp 8778 8779 8419
intro 8780
mp 8657 8777 8781
mp 8539 8652 8782
mp 8495 8533 8783
= 687 684
= 8305 1
imp 8786 8509
spec 110 687 1488
spec 8787 684 8788
= 1 8287
refl 684
law 8791
subst 8790 684 262 1488 8792
subst 8786 262 684 8793 1488
mp 8785 8789 8794
mp 8491 8784 8795
mp 8485 8486 8796
intro 8797
imp 204 89
spec 674 1 1488
spec 673 5 8800
mp 8799 8801 1488
mp 186 8798 8802
intro 8803
dne 8804
intro 8805
intro 8806
intro 8807
gen 8808
gen 8809
gen 8810
gen 8811
gen 8812
gen 8813
mp 697 8479 8814
intro 8815
imp 1505 89
spec 210 1 1488
spec 209 5 8818
imp 457 449
spec 206 5 1488
spec 8820 1 8821
mp 200 8822 1488
mp 204 8819 8823
imp 2775 121
spec 110 5 1488
spec 8825 1 8826
subst 1505 1 5 1488 1548
mp 104 8827 8828
mp 108 1488 8829
intro 8830
mp 8817 8824 8831
intro 8832
gen 8833
gen 8834
mp 675 8816 8835
intro 8836
+ 5 387
= 8838 127
spec 7669 387 1488
* 5 257
+ 17 8841
= 8842 1
= 25 42
spec 15 5 1488
spec 8844 387 8845
subst 8843 388 127 8247 8846
mp 8839 8840 8847
intro 8848
mp 7671 1488 8849
intro 8850
gen 8851
mp 391 8242 8852
intro 8853
dne 8854
intro 8855
gen 8856
gen 8857
gen 8858
gen 8859
mp 672 8837 8860
intro 8861
= 7 127
imp 8863 89
all 8864
imp 8865 89
* 6390 1
* 5867 17
s 8868
= 8867 8869
imp 8870 89
all 8871
imp 8872 89
imp 8866 8873
all 8874
imp 8875 89
all 8876
imp 204 498
imp 414 8878
all 8879
* 6 627
s 8881
* 8882 1
* 3702 17
s 8884
= 8883 8885
imp 8886 89
all 8887
imp 8888 89
imp 553 8889
all 8890
imp 8891 89
all 8892
imp 8893 89
imp 8880 8894
imp 490 8895
spec 570 17 1488
spec 8896 5 8897
mp 608 8898 1488
mp 615 8899 1488
+ 5872 112
= 5 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 8117 8906
imp 8907 89
imp 814 7130
imp 798 8909
all 8910
all 8911
imp 8912 89
imp 8908 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
s 8244
* 256 262
+ 8920 17
* 8919 8921
+ 262 8922
= 8923 264
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 261 8928
imp 8929 89
* 7542 112
s 8931
* 7541 634
+ 8933 127
* 8932 8934
+ 634 8935
= 8936 636
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 633 8941
imp 8942 89
imp 643 8943
imp 626 8944
all 8945
all 8946
imp 8947 89
imp 8930 8948
imp 8949 89
s 378
* 372 127
+ 8952 5
* 8951 8953
+ 127 8954
spec 8916 8955 1488
= 25 256
imp 8957 89
all 8958
imp 8959 89
imp 121 7816
spec 175 5 1488
spec 8961 372 8962
= 128 256
imp 8964 89
all 8965
imp 8966 89
= 25 127
imp 8968 89
all 8969
imp 8970 89
= 113 262
imp 8972 89
all 8973
imp 8974 89
imp 6911 121
imp 8975 8976
= 128 17
imp 8978 89
all 8979
imp 8980 89
imp 108 750
imp 8981 8982
all 8983
spec 125 5 1488
spec 8984 112 8985
spec 8977 372 8986
mp 8971 8987 1488
+ 5451 1
= 8989 256
imp 8990 89
all 8991
imp 8992 89
= 128 5451
imp 8994 89
all 8995
imp 8996 89
= 6907 5474
imp 8998 89
all 8999
imp 9000 89
+ 5474 1
= 9002 5
imp 9003 89
all 9004
imp 9005 89
imp 9006 6911
imp 9001 9007
= 6919 17
imp 9009 89
all 9010
imp 9011 89
imp 108 6923
imp 9012 9013
all 9014
spec 125 112 1488
spec 9015 3671 9016
spec 9008 372 9017
= 112 3671
imp 3132 6911
spec 110 112 1488
spec 9020 3671 9021
= 1 5451
spec 56 112 1488
refl 3671
law 9025
subst 9023 3671 112 9024 9026
mp 9019 9022 9027
mp 8997 9018 9028
= 128 127
imp 9030 89
all 9031
imp 9032 89
= 216 249
imp 9034 89
all 9035
imp 9036 89
= 216 676
imp 9038 89
all 9039
imp 9040 89
= 9002 683
imp 9042 89
all 9043
imp 9044 89
imp 6911 9045
imp 9041 9046
= 216 678
imp 9048 89
all 9049
imp 9050 89
+ 4614 1
= 9052 921
imp 9053 89
all 9054
imp 9055 89
imp 108 9056
imp 9051 9057
all 9058
= 9052 148
imp 9060 89
all 9061
imp 9062 89
imp 108 9063
imp 608 9064
all 9065
all 9066
spec 157 51 1488
spec 9067 168 9068
spec 9059 112 9069
spec 9047 112 9070
spec 329 17 1488
mp 9037 9071 9072
spec 92 112 1488
mp 9033 9073 9074
mp 8993 9029 9075
mp 8967 8988 9076
mp 8960 8963 9077
mp 261 1488 9078
* 1 8953
+ 9080 127
* 9081 373
+ 9082 5
= 8955 9083
spec 8925 9081 1488
s 585
* 9086 8921
+ 262 9087
* 1 8921
+ 9089 262
* 9090 257
+ 9091 17
= 9088 9092
s 8118
* 5866 627
+ 9095 5
* 9094 9096
+ 627 9097
* 1 9096
+ 9099 627
* 9100 5867
+ 9101 5
= 9098 9102
all 9103
s 8137
* 7541 17
+ 9106 5
* 9105 9107
+ 17 9108
* 1 9107
+ 9110 17
* 9111 7542
+ 9112 5
= 9109 9113
all 9114
all 9115
spec 583 372 1488
spec 9116 127 9117
spec 9104 5 9118
spec 9093 1 9119
mp 9084 9085 9120
intro 9121
mp 8927 9079 9122
intro 9123
mp 8930 1488 9124
= 8184 8935
imp 9126 89
all 9127
imp 9128 89
* 5663 1
= 9130 5
imp 9131 89
all 9132
imp 9133 89
+ 805 5
= 9135 5669
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 5667 9140
imp 9141 89
imp 9134 9142
imp 5676 9143
+ 9095 112
* 8869 9145
= 169 5682
imp 9147 89
all 9148
imp 9149 89
+ 5687 17
= 838 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9150 9156
imp 9157 89
* 5682 1
= 9159 5
imp 9160 89
all 9161
imp 9162 89
+ 838 5
= 9164 9151
imp 9165 89
all 9166
imp 9167 89
imp 9168 89
imp 9150 9169
imp 9170 89
imp 9163 9171
imp 9158 9172
all 9173
* 3894 1
= 9175 5
imp 9176 89
all 9177
imp 9178 89
+ 1721 5
= 9180 3900
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
imp 3898 9185
imp 9186 89
imp 9179 9187
imp 3907 9188
all 9189
all 9190
= 2191 264
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 261 9196
imp 9197 89
+ 2191 5
= 9199 264
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 261 9204
imp 9205 89
imp 589 9206
imp 9198 9207
all 9208
all 9209
all 9210
spec 603 627 1488
spec 9211 262 9212
spec 9191 5 9213
spec 9174 1 9214
spec 9144 9146 9215
mp 643 9216 1488
= 8184 8932
imp 9218 89
all 9219
imp 9220 89
* 1143 634
s 9222
* 9223 127
s 9224
= 9130 9225
imp 9226 89
all 9227
imp 9228 89
* 9225 5
= 9130 9230
imp 9231 89
all 9232
imp 9233 89
imp 9229 9234
= 9159 17
imp 9236 89
all 9237
imp 9238 89
= 9159 69
imp 9240 89
all 9241
imp 9242 89
imp 9239 9243
all 9244
spec 434 6390 1488
spec 9245 8869 9246
spec 9235 9145 9247
= 7 627
imp 9249 89
all 9250
imp 9251 89
* 6 634
s 9253
* 9254 1
= 9255 9225
imp 9256 89
all 9257
imp 9258 89
imp 9252 9259
spec 9260 5 1488
mp 626 9261 1488
mp 9221 9248 9262
mp 9129 9217 9263
intro 9264
intro 9265
gen 9266
gen 9267
mp 8947 9125 9268
intro 9269
mp 8950 8956 9270
intro 9271
mp 8918 1488 9272
intro 9273
gen 9274
mp 8877 8900 9275
intro 9276
dne 9277
intro 9278
intro 9279
intro 9280
gen 9281
gen 9282
gen 9283
gen 9284
mp 667 8862 9285
intro 9286
mp 261 1488 1488
intro 9288
intro 9289
mp 270 1488 9290
intro 9291
dne 9292
mp 261 1488 9293
mp 268 1488 1488
intro 9295
intro 9296
mp 270 1488 9297
intro 9298
dne 9299
+ 627 17
= 9301 8901
imp 9302 89
all 9303
imp 9304 89
= 8118 17
imp 9306 89
all 9307
+ 634 112
+ 7547 127
= 9309 9310
imp 9311 89
all 9312
imp 9313 89
* 8 5867
+ 9315 112
= 9301 9316
spec 9312 8 1488
* 18 7542
+ 9319 127
= 1833 9320
* 5 5867
+ 9322 112
= 1 634
refl 627
law 9325
subst 9324 627 9323 1488 9326
* 17 7542
+ 9328 127
+ 9329 1
= 9330 9320
* 7542 5
= 1 9332
refl 8118
law 9334
subst 9333 8118 17 1488 9335
subst 1834 17 8118 9336 2062
+ 9329 9332
= 9338 1
* 127 262
* 1 9340
* 1 262
* 5 9340
* 5 262
+ 9344 112
+ 9343 9345
+ 5 9346
+ 9342 9347
+ 9341 9348
+ 1 9349
= 1 9320
= 9320 1
+ 9343 9344
+ 5 9353
+ 9342 9354
+ 9341 9355
+ 1 9356
+ 9357 112
* 262 627
* 5 9359
* 5 627
* 17 9359
* 17 627
+ 9362 9363
+ 17 9364
+ 9361 9365
+ 9360 9366
+ 5 9367
+ 9368 127
= 9369 1
+ 9356 112
+ 1 9371
+ 9367 127
+ 5 9373
= 9374 8
= 9373 1
+ 9355 112
+ 9341 9377
+ 9366 127
+ 9360 9379
+ 9360 1
= 9380 9381
= 9379 1
+ 9354 112
+ 9342 9384
+ 9365 127
+ 9361 9386
+ 9361 1
= 9387 9388
= 9386 1
+ 9353 112
+ 5 9391
+ 9364 127
+ 17 9393
= 9394 25
+ 9364 1
+ 9363 1
+ 9362 9397
= 9396 9398
* 627 634
* 112 9400
+ 9401 5
+ 9402 1
+ 9401 8
= 9403 9404
all 9405
spec 23 9343 1488
spec 9406 9344 9407
spec 9399 112 9408
refl 9392
law 9410
subst 9395 9391 9346 9409 9411
+ 9365 1
+ 17 9396
= 9413 9414
+ 112 8
= 159 9416
all 9417
spec 23 5 1488
spec 9418 9353 9419
spec 9415 112 9420
subst 9390 9392 9347 9412 9421
refl 9385
law 9423
subst 9389 9384 9347 9422 9424
+ 9366 1
+ 9361 9413
= 9426 9427
* 17 634
+ 9429 5
+ 9430 1
+ 9429 8
= 9431 9432
all 9433
spec 23 9342 1488
spec 9434 9354 9435
spec 9428 112 9436
subst 9383 9385 9348 9425 9437
refl 9378
law 9439
subst 9382 9377 9348 9438 9440
+ 9367 1
+ 9360 9426
= 9442 9443
* 17 9400
+ 9445 5
+ 9446 1
+ 9445 8
= 9447 9448
all 9449
spec 23 9341 1488
spec 9450 9355 9451
spec 9444 112 9452
subst 9376 9378 9349 9441 9453
refl 9372
law 9455
subst 9375 9371 9349 9454 9456
+ 9368 1
+ 5 9442
= 9458 9459
spec 23 1 1488
spec 22 9356 9461
spec 9460 112 9462
subst 9370 9372 9350 9457 9463
= 9320 2064
= 9319 1
+ 9340 262
+ 51 9467
* 13 9468
+ 9359 627
+ 51 9470
* 6174 9471
= 9472 1
+ 9341 9342
+ 1 9474
+ 9475 9354
+ 9360 9361
+ 5 9477
+ 9478 9365
= 9479 1
+ 9474 9354
+ 1 9481
+ 9477 9365
+ 5 9483
= 9484 8
+ 9477 1
+ 9360 9388
= 9486 9487
spec 9450 9342 9451
spec 9488 9354 9489
refl 9482
law 9491
subst 9485 9481 9356 9490 9492
+ 9478 1
+ 5 9486
= 9494 9495
spec 22 9474 9461
spec 9496 9354 9497
subst 9480 9482 9357 9493 9498
* 1 9468
* 5 9468
+ 9500 9501
* 5 9471
* 17 9471
+ 9503 9504
= 9505 1
+ 9475 9501
+ 9478 9504
= 9508 9494
= 9504 1
* 5 51
* 5 9467
+ 9511 9512
* 17 51
* 17 9470
+ 9514 9515
= 9516 1
+ 5 9512
+ 17 9515
= 9519 25
+ 9359 1
* 17 9521
+ 9362 70
= 9522 9523
* 112 8
+ 148 423
= 9525 9526
all 9527
spec 74 5 1488
spec 9528 9340 9529
spec 9524 262 9530
refl 9518
law 9532
subst 9520 9512 9353 9531 9533
+ 1 9515
= 9516 9535
spec 53 5 1488
refl 9513
law 9538
subst 9536 9511 5 9537 9539
subst 9517 9518 9354 9534 9540
* 17 216
+ 9514 70
= 9542 9543
spec 9528 51 9529
spec 9544 9467 9545
subst 9510 9513 9354 9541 9546
refl 9507
law 9548
subst 9509 9501 9354 9547 9549
+ 1 9504
= 9505 9551
= 9503 1
* 1 9467
+ 52 9554
* 5 9470
+ 9511 9556
= 9557 1
+ 1 9554
+ 5 9556
= 9560 8
* 5 9521
+ 9360 59
= 9562 9563
spec 74 1 1488
spec 73 9340 9565
spec 9564 262 9566
refl 9559
law 9568
subst 9561 9554 9474 9567 9569
+ 1 9556
= 9557 9571
spec 53 1 1488
refl 9555
law 9574
subst 9572 52 1 9573 9575
subst 9558 9559 9475 9570 9576
* 5 216
+ 9511 59
= 9578 9579
spec 73 51 9565
spec 9580 9467 9581
subst 9553 9555 9475 9577 9582
refl 9502
law 9584
subst 9552 9500 9475 9583 9585
subst 9506 9507 9476 9550 9586
* 6174 1
+ 59 70
= 9588 9589
spec 80 1 1488
spec 79 5 9591
spec 9590 9468 9592
subst 9473 9502 9476 9587 9593
subst 9473 9476 9357 9499 9594
* 13 5867
* 6174 7542
= 9597 9588
= 7542 1
+ 9467 51
+ 9470 51
= 9601 1
+ 51 262
+ 9340 9603
+ 9359 216
+ 51 9521
= 9605 9606
+ 9400 8
+ 9400 1
+ 5 9609
= 9608 9610
all 9611
spec 34 9340 1488
spec 9612 51 9613
spec 9607 262 9614
+ 262 51
+ 9340 9616
+ 627 51
+ 9359 9618
= 9619 9521
+ 1 627
= 6919 9621
spec 15 262 1488
spec 9622 51 9623
refl 9617
law 9625
subst 9620 9616 9603 9624 9626
+ 9470 1
+ 9359 6919
= 9628 9629
+ 9400 5
+ 9631 1
= 9632 9608
all 9633
spec 23 9340 1488
spec 9634 262 9635
spec 9630 51 9636
subst 9602 9617 9604 9627 9637
subst 9602 9604 9468 9615 9638
s 9467
= 1 9601
+ 9467 0
s 9642
+ 9470 0
s 9644
= 9645 193
add0 9467
law 9647
refl 9643
law 9649
subst 9646 9642 9467 9648 9650
addS 9467 0
law 9652
subst 9602 9643 9640 9651 9653
refl 9600
law 9655
subst 9641 9600 9640 9654 9656
= 7542 193
= 7541 1
+ 51 127
* 9660 262
* 9603 627
= 9662 1
+ 262 9340
spec 9622 9340 9623
+ 5474 9340
* 51 627
+ 9667 9359
+ 1 9359
= 9668 9669
spec 56 262 1488
refl 9666
law 9672
subst 9670 5474 262 9671 9673
* 9603 1
* 262 1
+ 55 9676
= 9675 9677
+ 51 5
* 9679 1
+ 55 59
= 9680 9681
all 9682
spec 80 51 1488
spec 9683 127 9684
spec 9678 262 9685
subst 9663 9666 9664 9674 9686
subst 9663 9664 9467 9665 9687
* 1 627
= 7541 9689
= 678 1
+ 127 51
= 6907 8279
spec 15 127 1488
spec 9693 51 9694
= 1 9616
= 9616 1
+ 127 0
s 9698
+ 262 0
s 9700
= 9701 193
add0 127
law 9703
refl 9699
law 9705
subst 9702 9698 127 9704 9706
addS 127 0
law 9708
subst 9697 9699 676 9707 9709
refl 9692
law 9711
subst 9696 9692 676 9710 9712
subst 9691 9692 9660 9695 9713
refl 5866
law 9715
subst 9690 676 9660 9714 9716
subst 9659 9661 9467 9688 9717
refl 5867
law 9719
subst 9658 5866 9467 9718 9720
subst 9599 9640 9600 9657 9721
subst 9599 9600 9468 9639 9722
refl 9596
law 9724
subst 9598 5867 9468 9723 9725
= 9319 7547
spec 8844 1 8845
refl 9315
law 9729
subst 9727 8 13 9728 9730
subst 9466 9596 9469 9726 9731
subst 9466 9469 9357 9595 9732
refl 9316
law 9734
subst 9465 9315 9357 9733 9735
subst 9352 9358 9350 9464 9736
subst 9351 9316 9350 9737 9735
+ 9347 9475
+ 9363 127
+ 9362 9740
+ 17 9741
+ 9742 9478
= 9743 1
+ 9342 9346
+ 9341 9745
+ 1 9746
+ 5 9747
+ 9361 9741
+ 9360 9749
+ 5 9750
+ 17 9751
= 9752 1
+ 5 9746
+ 1 9754
+ 17 9750
+ 5 9756
= 9757 8
= 9756 1
+ 5 9745
+ 9341 9760
+ 17 9749
+ 9360 9762
= 9763 9381
+ 17 9388
+ 9361 25
= 9765 9766
+ 5 113
= 9416 9768
all 9769
spec 34 5 1488
spec 9770 9342 9771
spec 9767 9346 9772
refl 9761
law 9774
subst 9764 9760 9348 9773 9775
+ 17 9381
+ 9360 25
= 9777 9778
spec 9770 9341 9771
spec 9779 9745 9780
subst 9759 9761 9349 9776 9781
refl 9755
law 9783
subst 9758 9754 9349 9782 9784
spec 9770 1 9771
spec 32 9746 9786
subst 9753 9755 9350 9785 9787
+ 9346 9475
+ 5 9789
+ 9741 9478
+ 17 9791
= 9792 25
= 9791 1
+ 9342 9345
+ 9341 9795
+ 1 9796
+ 9343 9797
+ 9361 9740
+ 9360 9799
+ 5 9800
+ 9362 9801
= 9802 1
+ 9343 9796
+ 1 9804
+ 9362 9800
+ 5 9806
= 9807 8
= 9806 1
+ 9343 9795
+ 9341 9810
+ 9362 9799
+ 9360 9812
= 9813 9381
+ 9362 9388
+ 9362 1
+ 9361 9816
= 9815 9817
+ 9401 1
+ 5 9819
= 9404 9820
all 9821
spec 34 9343 1488
spec 9822 9342 9823
spec 9818 9345 9824
refl 9811
law 9826
subst 9814 9810 9745 9825 9827
+ 9362 9381
+ 9360 9816
= 9829 9830
spec 9822 9341 9823
spec 9831 9795 9832
subst 9809 9811 9746 9828 9833
refl 9805
law 9835
subst 9808 9804 9746 9834 9836
+ 9362 8
+ 5 9816
= 9838 9839
spec 9822 1 9823
spec 9840 9796 9841
subst 9803 9805 9747 9837 9842
+ 9345 9475
+ 9343 9844
+ 9740 9478
+ 9362 9846
= 9847 9816
= 9846 1
+ 9342 112
+ 9341 9850
+ 1 9851
+ 9344 9852
+ 9361 127
+ 9360 9854
+ 5 9855
+ 9363 9856
= 9857 1
+ 9344 9851
+ 1 9859
+ 9363 9855
+ 5 9861
= 9862 8
= 9861 1
+ 9344 9850
+ 9341 9865
+ 9363 9854
+ 9360 9867
= 9868 9381
+ 9363 9388
+ 9361 9397
= 9870 9871
* 112 634
+ 9873 8
+ 9873 1
+ 5 9875
= 9874 9876
all 9877
spec 34 9344 1488
spec 9878 9342 9879
spec 9872 112 9880
refl 9866
law 9882
subst 9869 9865 9795 9881 9883
+ 9363 9381
+ 9360 9397
= 9885 9886
spec 9878 9341 9879
spec 9887 9850 9888
subst 9864 9866 9796 9884 9889
refl 9860
law 9891
subst 9863 9859 9796 9890 9892
+ 9363 8
+ 5 9397
= 9894 9895
spec 9878 1 9879
spec 9896 9851 9897
subst 9858 9860 9797 9893 9898
+ 112 9475
+ 9344 9900
+ 127 9478
+ 9363 9902
= 9903 9397
= 9902 1
+ 112 9474
+ 1 9906
+ 127 9477
+ 5 9908
= 9909 8
= 9908 1
+ 112 9342
+ 9341 9912
+ 127 9361
+ 9360 9914
= 9915 9381
spec 2065 9342 2066
refl 9913
law 9918
subst 9916 9912 9850 9917 9919
+ 127 9381
+ 9360 128
= 9921 9922
+ 262 8
+ 5 6907
= 9924 9925
all 9926
spec 34 112 1488
spec 9927 9341 9928
spec 9923 9342 9929
subst 9911 9913 9851 9920 9930
refl 9907
law 9932
subst 9910 9906 9851 9931 9933
+ 127 8
+ 5 128
= 9935 9936
spec 9927 1 9928
spec 9937 9474 9938
subst 9905 9907 9852 9934 9939
refl 9901
law 9941
subst 9904 9900 9852 9940 9942
+ 9740 1
+ 9363 128
= 9944 9945
+ 9873 5
+ 9947 1
= 9948 9874
all 9949
spec 23 9344 1488
spec 9950 112 9951
spec 9946 9475 9952
subst 9849 9901 9853 9943 9953
subst 9849 9853 9797 9899 9954
refl 9845
law 9956
subst 9848 9844 9797 9955 9957
+ 9741 1
+ 9362 9944
= 9959 9960
spec 9406 9345 9407
spec 9961 9475 9962
subst 9794 9845 9798 9958 9963
subst 9794 9798 9747 9843 9964
refl 9790
law 9966
subst 9793 9789 9747 9965 9967
+ 9742 1
+ 17 9959
= 9969 9970
spec 9418 9346 9419
spec 9971 9475 9972
subst 9744 9790 9748 9968 9973
subst 9744 9748 9350 9788 9974
+ 9347 8118
+ 9742 9332
= 9977 9969
= 9332 1
* 9468 1
* 9471 5
= 9981 1
* 9467 1
+ 55 9983
* 9470 5
+ 217 9985
= 9986 1
+ 1 9983
+ 5 9985
= 9989 8
= 9985 1
* 9340 1
+ 9992 9676
* 9359 5
* 627 5
+ 9994 9995
= 9996 1
+ 9341 9676
+ 9360 9995
= 9999 9381
* 627 1
= 10001 9689
spec 66 262 1488
spec 10002 1 10003
refl 9998
law 10005
subst 10000 9676 9342 10004 10006
+ 1 9995
= 9996 10008
= 9994 1
* 127 9342
* 262 9361
= 10012 1
* 1 127
* 10014 262
* 9344 1
* 5 9676
= 10016 10017
spec 86 1 1488
spec 85 127 10019
spec 10018 262 10020
* 127 1
* 10022 262
* 262 5
* 10024 627
= 10025 9689
= 9676 9342
spec 66 127 1488
spec 10027 1 10028
refl 10023
law 10030
subst 10026 10022 10014 10029 10031
= 1 10025
* 10024 1
* 262 59
= 10034 10035
* 9995 1
* 627 59
= 10037 10038
all 10039
spec 86 127 1488
spec 10040 1 10041
spec 10036 262 10042
subst 10033 10023 10011 10043 10031
subst 10013 10023 10015 10032 10044
subst 10013 10015 9341 10021 10045
* 127 9676
* 262 9995
= 10048 9676
refl 10047
law 10050
subst 10049 9676 9342 10004 10051
* 9359 1
* 262 10001
= 10053 10054
spec 10040 262 10041
spec 10055 1 10056
subst 10010 10047 10011 10052 10057
subst 10010 10011 9341 10046 10058
refl 9993
law 10060
subst 10009 9992 9341 10059 10061
subst 9997 9998 9474 10007 10062
* 9470 1
+ 10053 10001
= 10064 10065
* 9631 1
* 9400 1
+ 10068 59
= 10067 10069
all 10070
spec 80 9340 1488
spec 10071 262 10072
spec 10066 1 10073
subst 9991 9993 9474 10063 10074
refl 9988
law 10076
subst 9990 9983 9474 10075 10077
+ 1 9985
= 9986 10079
spec 56 1 1488
refl 9984
law 10082
subst 10080 55 1 10081 10083
subst 9987 9988 9475 10078 10084
* 9471 1
+ 55 10064
= 10086 10087
spec 9683 9467 9684
spec 10088 1 10089
subst 9982 9984 9475 10085 10090
= 9332 64
subst 10092 5867 9468 9723 9335
subst 9979 9980 9475 10091 10093
refl 9976
law 10095
subst 9978 8118 9475 10094 10096
+ 1 9332
= 9338 10098
= 9329 1
= 9329 2064
= 9328 1
= 9328 70
refl 9322
law 10104
subst 10103 5867 9468 9723 10105
subst 10102 9501 9354 9547 10106
refl 9323
law 10108
subst 10101 9322 9354 10107 10109
subst 10100 9384 9347 9422 10110
+ 9323 8118
refl 10112
law 10113
subst 10099 9323 9347 10111 10114
subst 9339 9976 9739 10097 10115
subst 9339 9739 9350 9975 10116
subst 9339 9350 9316 9738 10117
subst 9331 8118 17 9337 10118
subst 9321 9323 627 9327 10119
mp 9317 9318 10120
intro 10121
mp 9314 1488 10122
intro 10123
gen 10124
mp 9308 1488 10125
intro 10126
dne 10127
mp 9305 1488 10128
intro 10129
gen 10130
mp 267 9300 10131
intro 10132
dne 10133
mp 594 9294 10134
intro 10135
intro 10136
intro 10137
gen 10138
gen 10139
gen 10140
gen 10141
gen 10142
mp 604 9287 10143
intro 10144
* 127 112
+ 10146 17
* 781 10147
+ 112 10148
= 10149 1
* 5 112
* 1 10151
* 17 112
* 1 10153
* 112 112
* 17 10155
* 1 10156
+ 17 10153
+ 5 10158
+ 10157 10159
+ 10154 10160
+ 10152 10161
+ 64 10162
* 5 10147
+ 10164 112
* 10165 676
+ 10166 17
= 1 10167
= 10167 1
+ 10157 10158
+ 10154 10170
+ 10152 10171
+ 64 10172
+ 10173 5
* 5 17
* 17 127
* 5 10176
* 112 127
* 5 10178
* 127 127
* 112 10180
* 5 10181
+ 112 10178
+ 10182 10183
+ 10179 10184
+ 10177 10185
+ 10175 10186
+ 10187 17
= 10188 1
+ 10172 5
+ 64 10190
+ 10186 17
+ 10175 10192
+ 10175 1
= 10193 10194
= 10192 1
+ 10171 5
+ 10152 10197
+ 10185 17
+ 10177 10199
+ 10177 1
= 10200 10201
= 10199 1
+ 10170 5
+ 10154 10204
+ 10184 17
+ 10179 10206
+ 10179 1
= 10207 10208
= 10206 1
+ 10158 5
+ 10157 10211
+ 10183 17
+ 10182 10213
+ 10182 1
= 10214 10215
= 10213 1
+ 5 10153
+ 17 10218
+ 112 25
+ 17 113
= 10220 10221
all 9937
spec 34 17 1488
spec 10223 5 10224
spec 10222 10153 10225
+ 10153 5
+ 17 10227
+ 10178 17
+ 112 10229
= 10230 113
+ 10178 1
+ 1 10178
= 10232 10233
spec 15 10153 1488
spec 10234 5 10235
refl 10228
law 10237
subst 10231 10227 10218 10236 10238
+ 10183 1
+ 112 10232
= 10240 10241
+ 1831 1
= 10243 9935
all 10244
spec 23 17 1488
spec 10245 10153 10246
spec 10242 5 10247
subst 10217 10228 10219 10239 10248
subst 10217 10219 10159 10226 10249
refl 10212
law 10251
subst 10216 10211 10159 10250 10252
+ 10184 1
+ 10182 10240
= 10254 10255
* 262 262
* 127 10257
* 17 10258
+ 10259 5
+ 10260 1
+ 10259 8
= 10261 10262
all 10263
spec 23 10157 1488
spec 10264 10158 10265
spec 10256 5 10266
subst 10210 10212 10160 10253 10267
refl 10205
law 10269
subst 10209 10204 10160 10268 10270
+ 10185 1
+ 10179 10254
= 10272 10273
* 17 9340
+ 10275 5
+ 10276 1
+ 10275 8
= 10277 10278
all 10279
spec 23 10154 1488
spec 10280 10170 10281
spec 10274 5 10282
subst 10203 10205 10161 10271 10283
refl 10198
law 10285
subst 10202 10197 10161 10284 10286
+ 10186 1
+ 10177 10272
= 10288 10289
* 112 262
* 17 10291
+ 10292 5
+ 10293 1
+ 10292 8
= 10294 10295
all 10296
spec 23 10152 1488
spec 10297 10171 10298
spec 10290 5 10299
subst 10196 10198 10162 10287 10300
refl 10191
law 10302
subst 10195 10190 10162 10301 10303
+ 10187 1
+ 10175 10288
= 10305 10306
+ 10227 1
+ 10153 8
= 10308 10309
all 10310
spec 23 64 1488
spec 10311 10172 10312
spec 10307 5 10313
subst 10189 10191 10163 10304 10314
= 10167 42
= 10166 1
+ 10154 17
+ 64 10318
+ 51 112
* 10319 10320
+ 10179 112
+ 10175 10322
* 10323 9660
= 10324 1
+ 64 10152
+ 10326 10171
+ 10175 10177
+ 10328 1
+ 10175 10201
= 10329 10330
spec 10311 10152 10312
spec 10331 10171 10332
* 64 10320
* 10318 10320
+ 10334 10335
* 10175 9660
* 10322 9660
+ 10337 10338
= 10339 1
+ 10326 10335
+ 10328 10338
= 10342 10329
= 10338 1
+ 10154 10157
+ 10345 10158
+ 10179 10182
+ 10347 1
+ 10179 10215
= 10348 10349
spec 10280 10157 10281
spec 10350 10158 10351
* 10154 10320
* 17 10320
+ 10353 10354
* 10179 9660
* 112 9660
+ 10356 10357
= 10358 1
+ 10345 10354
+ 10347 10357
= 10361 10348
= 10357 1
+ 9514 10153
* 112 51
+ 10365 10178
= 10366 10233
spec 53 17 1488
refl 10364
law 10369
subst 10367 9514 17 10368 10370
* 112 216
+ 10365 423
= 10372 10373
* 127 8
* 127 5
+ 10376 10022
= 10375 10377
all 10378
spec 74 17 1488
spec 10379 51 10380
spec 10374 112 10381
subst 10363 10364 10158 10371 10382
refl 10360
law 10384
subst 10362 10354 10158 10383 10385
+ 1 10357
= 10358 10387
= 10356 1
* 10154 51
* 10154 112
+ 10390 10391
* 10179 51
* 10179 127
+ 10393 10394
= 10395 1
+ 10154 10391
+ 10179 10394
= 10398 10208
= 10394 1
* 10153 112
* 1 10401
* 10178 127
* 5 10403
= 10404 59
* 10178 1
* 112 10022
= 10406 10407
* 10376 1
* 127 59
= 10409 10410
all 10411
spec 86 17 1488
spec 10412 112 10413
spec 10408 112 10414
refl 10402
law 10416
subst 10405 10401 10156 10415 10417
* 10179 1
* 5 10406
= 10419 10420
spec 85 10153 10019
spec 10421 112 10422
subst 10400 10402 10157 10418 10423
refl 10397
law 10425
subst 10399 10391 10157 10424 10426
+ 1 10394
= 10395 10428
spec 53 10154 1488
refl 10392
law 10431
subst 10429 10390 10154 10430 10432
subst 10396 10397 10345 10427 10433
* 10179 216
+ 10393 10419
= 10435 10436
* 10275 8
* 10275 5
* 10275 1
+ 10439 10440
= 10438 10441
all 10442
spec 74 10154 1488
spec 10443 51 10444
spec 10437 112 10445
subst 10389 10392 10345 10434 10446
refl 10355
law 10448
subst 10388 10353 10345 10447 10449
subst 10359 10360 10346 10386 10450
* 10322 1
+ 10419 423
= 10452 10453
* 10276 1
+ 10440 59
= 10455 10456
all 10457
spec 80 10154 1488
spec 10458 17 10459
spec 10454 10320 10460
subst 10344 10355 10346 10451 10461
subst 10344 10346 10171 10352 10462
refl 10341
law 10464
subst 10343 10335 10171 10463 10465
+ 1 10338
= 10339 10467
= 10337 1
* 64 51
* 64 112
+ 10470 10471
* 10175 51
* 10175 127
+ 10473 10474
= 10475 1
+ 64 10471
+ 10175 10474
= 10478 10194
* 10175 1
* 5 70
= 10480 10481
spec 85 5 10019
spec 10482 112 10483
refl 10477
law 10485
subst 10479 10471 10152 10484 10486
+ 1 10474
= 10475 10488
spec 53 64 1488
refl 10472
law 10491
subst 10489 10470 64 10490 10492
subst 10476 10477 10326 10487 10493
* 10175 216
+ 10473 10480
= 10495 10496
* 10153 8
* 10153 5
* 10153 1
+ 10499 10500
= 10498 10501
all 10502
spec 74 64 1488
spec 10503 51 10504
spec 10497 112 10505
subst 10469 10472 10326 10494 10506
refl 10336
law 10508
subst 10468 10334 10326 10507 10509
subst 10340 10341 10327 10466 10510
* 10323 1
+ 10480 10452
= 10512 10513
* 10227 1
+ 10500 59
= 10515 10516
all 10517
spec 80 64 1488
spec 10518 10318 10519
spec 10514 10320 10520
subst 10325 10336 10327 10511 10521
subst 10325 10327 10173 10333 10522
* 10319 249
* 10323 676
= 10525 10512
= 676 1
+ 112 51
spec 2065 51 2066
= 1 9692
= 9692 1
+ 112 0
s 10532
= 9699 193
add0 112
law 10535
refl 10533
law 10537
subst 10534 10532 112 10536 10538
addS 112 0
law 10540
subst 10531 10533 249 10539 10541
refl 10528
law 10543
subst 10530 10528 249 10542 10544
subst 10527 10528 10320 10529 10545
refl 10524
law 10547
subst 10526 249 10320 10546 10548
* 1 676
= 10166 10550
= 10165 1
+ 64 10154
+ 10553 17
+ 10175 10179
+ 10555 1
+ 10175 10208
= 10556 10557
spec 10311 10154 10312
spec 10558 17 10559
= 10165 1833
= 10164 1
* 1 10218
* 5 25
+ 10175 59
= 10564 10565
spec 73 5 9565
spec 10566 10153 10567
= 10164 59
= 10147 1
= 10147 42
= 10022 10014
spec 66 112 1488
spec 10572 17 10573
refl 573
law 10575
subst 10571 479 10153 10574 10576
subst 10570 10227 10218 10236 10577
refl 576
law 10579
subst 10569 573 10218 10578 10580
subst 10562 10563 10553 10568 10581
refl 577
law 10583
subst 10561 576 10553 10582 10584
subst 10552 10554 10319 10560 10585
refl 578
law 10587
subst 10551 577 10319 10586 10588
subst 10317 10524 10321 10549 10589
subst 10317 10321 10173 10523 10590
refl 579
law 10592
subst 10316 578 10173 10591 10593
subst 10169 10174 10163 10315 10594
subst 10168 579 10163 10595 10593
+ 10157 10218
+ 10154 10597
+ 10152 10598
+ 64 10599
+ 17 10600
+ 17 10178
+ 10182 10602
+ 10179 10603
+ 10177 10604
+ 10175 10605
+ 112 10606
= 10607 1
+ 17 10599
+ 64 10609
+ 112 10605
+ 10175 10611
= 10612 10194
= 10611 1
+ 17 10598
+ 10152 10615
+ 112 10604
+ 10177 10617
= 10618 10201
= 10617 1
+ 17 10597
+ 10154 10621
+ 112 10603
+ 10179 10623
= 10624 10208
= 10623 1
+ 10157 10219
+ 112 10602
+ 10182 10628
= 10629 10215
refl 10627
law 10631
subst 10630 10219 10159 10226 10632
+ 112 10215
+ 10182 113
= 10634 10635
spec 10223 10157 10224
spec 10636 10218 10637
subst 10626 10627 10160 10633 10638
refl 10622
law 10640
subst 10625 10621 10160 10639 10641
+ 112 10208
+ 10179 113
= 10643 10644
spec 10223 10154 10224
spec 10645 10597 10646
subst 10620 10622 10161 10642 10647
refl 10616
law 10649
subst 10619 10615 10161 10648 10650
+ 112 10201
+ 10177 113
= 10652 10653
spec 10223 10152 10224
spec 10654 10598 10655
subst 10614 10616 10162 10651 10656
refl 10610
law 10658
subst 10613 10609 10162 10657 10659
+ 112 10194
+ 10175 113
= 10661 10662
spec 10223 64 10224
spec 10663 10599 10664
subst 10608 10610 10163 10660 10665
= 10149 113
= 10148 1
* 1 112
+ 1 10669
+ 51 10670
* 10671 10218
* 5 127
+ 5 10673
+ 51 10674
* 10675 10602
= 10676 1
+ 10152 10345
+ 64 10678
+ 10218 10679
+ 10177 10347
+ 10175 10681
+ 10602 10682
= 10683 1
+ 10157 10153
+ 10154 10685
+ 10152 10686
+ 64 10687
+ 5 10688
+ 10182 10178
+ 10179 10690
+ 10177 10691
+ 10175 10692
+ 17 10693
= 10694 1
+ 5 10687
+ 64 10696
+ 17 10692
+ 10175 10698
= 10699 10194
= 10698 1
+ 5 10686
+ 10152 10702
+ 17 10691
+ 10177 10704
= 10705 10201
= 10704 1
+ 5 10685
+ 10154 10708
+ 17 10690
+ 10179 10710
= 10711 10208
+ 17 10215
+ 10182 25
= 10713 10714
spec 9770 10157 9771
spec 10715 10153 10716
refl 10709
law 10718
subst 10712 10708 10597 10717 10719
+ 17 10208
+ 10179 25
= 10721 10722
spec 9770 10154 9771
spec 10723 10685 10724
subst 10707 10709 10598 10720 10725
refl 10703
law 10727
subst 10706 10702 10598 10726 10728
+ 17 10201
+ 10177 25
= 10730 10731
spec 9770 10152 9771
spec 10732 10686 10733
subst 10701 10703 10599 10729 10734
refl 10697
law 10736
subst 10700 10696 10599 10735 10737
+ 17 10194
+ 10175 25
= 10739 10740
spec 9770 64 9771
spec 10741 10687 10742
subst 10695 10697 10600 10738 10743
+ 10153 10679
+ 5 10745
+ 10178 10682
+ 17 10747
= 10748 25
= 10747 1
+ 10153 10678
+ 64 10751
+ 10178 10681
+ 10175 10753
= 10754 10194
= 10753 1
+ 10153 10345
+ 10152 10757
+ 10178 10347
+ 10177 10759
= 10760 10201
= 10759 1
+ 10153 10157
+ 10154 10763
+ 10178 10182
+ 10179 10765
= 10766 10208
spec 10234 10157 10235
refl 10764
law 10769
subst 10767 10763 10685 10768 10770
+ 10178 10208
+ 10179 10232
= 10772 10773
+ 9340 8
+ 9340 1
+ 5 10776
= 10775 10777
all 10778
spec 34 10153 1488
spec 10779 10154 10780
spec 10774 10157 10781
subst 10762 10764 10686 10771 10782
refl 10758
law 10784
subst 10761 10757 10686 10783 10785
+ 10178 10201
+ 10177 10232
= 10787 10788
spec 10779 10152 10780
spec 10789 10345 10790
subst 10756 10758 10687 10786 10791
refl 10752
law 10793
subst 10755 10751 10687 10792 10794
+ 10178 10194
+ 10175 10232
= 10796 10797
spec 10779 64 10780
spec 10798 10678 10799
subst 10750 10752 10688 10795 10800
refl 10746
law 10802
subst 10749 10745 10688 10801 10803
+ 10602 1
+ 17 10232
= 10805 10806
spec 9418 10153 9419
spec 10807 10679 10808
subst 10684 10746 10689 10804 10809
subst 10684 10689 10600 10744 10810
* 51 10218
* 10670 10218
+ 10812 10813
* 51 10602
* 10674 10602
+ 10815 10816
= 10817 1
+ 10218 10813
+ 10602 10816
= 10820 10805
= 10816 1
+ 10152 10157
+ 10553 10823
+ 10177 10182
+ 10555 10825
= 10826 1
+ 10154 10823
+ 64 10828
+ 10179 10825
+ 10175 10830
= 10831 10194
+ 10179 10201
+ 10177 10208
= 10833 10834
+ 10275 1
+ 5 10836
= 10278 10837
all 10838
spec 34 10154 1488
spec 10839 10152 10840
spec 10835 10157 10841
refl 10829
law 10843
subst 10832 10828 10678 10842 10844
spec 10558 10823 10559
subst 10827 10829 10679 10845 10846
* 10669 10218
+ 10563 10848
* 5 10602
* 10673 10602
+ 10850 10851
= 10852 1
+ 10553 10848
+ 10555 10851
= 10855 10556
= 10851 1
* 10669 5
* 10669 10153
+ 10858 10859
* 10673 17
* 10673 10178
+ 10861 10862
= 10863 1
+ 10152 10859
+ 10177 10862
= 10866 10201
= 10862 1
* 112 10153
* 1 10869
* 127 10178
* 5 10871
= 10872 59
= 10871 1
* 479 112
* 10146 127
= 10876 10014
refl 10875
law 10878
subst 10877 479 10153 10574 10879
= 1 10876
* 10146 1
* 127 423
= 10882 10883
all 10036
spec 86 112 1488
spec 10885 17 10886
spec 10884 112 10887
subst 10881 10875 10869 10888 10879
subst 10874 10875 10401 10880 10889
subst 10874 10401 10156 10415 10890
refl 10870
law 10892
subst 10873 10869 10156 10891 10893
* 10673 1
* 5 10022
= 10895 10896
spec 85 112 10019
spec 10897 10153 10898
subst 10868 10870 10157 10894 10899
refl 10865
law 10901
subst 10867 10859 10157 10900 10902
+ 1 10862
= 10863 10904
= 10861 1
* 1 148
* 5 146
= 10908 59
spec 10572 5 10573
refl 10907
law 10911
subst 10909 148 10151 10910 10912
spec 10897 5 10898
subst 10906 10907 10152 10913 10914
refl 10860
law 10916
subst 10905 10858 10152 10915 10917
subst 10864 10865 10823 10903 10918
* 10673 25
+ 10861 10895
= 10920 10921
* 17 262
* 10923 8
* 10923 5
* 10923 1
+ 10925 10926
= 10924 10927
all 10928
spec 74 10669 1488
spec 10929 5 10930
spec 10922 10153 10931
subst 10857 10860 10823 10919 10932
refl 10854
law 10934
subst 10856 10848 10823 10933 10935
+ 1 10851
= 10852 10937
refl 10849
law 10939
subst 10938 10563 10553 10568 10940
subst 10853 10854 10824 10936 10941
* 10674 1
+ 59 10895
= 10943 10944
spec 79 10669 9591
spec 10945 10218 10946
subst 10822 10849 10824 10942 10947
subst 10822 10824 10679 10847 10948
refl 10819
law 10950
subst 10821 10813 10679 10949 10951
+ 1 10816
= 10817 10953
= 10815 1
* 51 10153
+ 217 10956
* 51 10178
+ 4614 10958
= 10959 1
+ 5 10956
+ 17 10958
= 10962 25
spec 56 10153 1488
refl 10961
law 10965
subst 10963 10956 10153 10964 10966
+ 1 10958
= 10959 10968
spec 56 5 1488
refl 10957
law 10971
subst 10969 217 5 10970 10972
subst 10960 10961 10218 10967 10973
* 51 25
+ 4614 55
= 10975 10976
* 51 8
+ 217 55
= 10978 10979
all 10980
spec 74 51 1488
spec 10981 5 10982
spec 10977 10153 10983
subst 10955 10957 10218 10974 10984
refl 10814
law 10986
subst 10954 10812 10218 10985 10987
subst 10818 10819 10680 10952 10988
* 10675 1
+ 55 10943
= 10990 10991
spec 9683 10670 9684
spec 10992 10218 10993
subst 10677 10814 10680 10989 10994
subst 10677 10680 10600 10811 10995
* 10671 573
* 10675 10147
= 10998 10990
refl 10997
law 11000
subst 10999 573 10218 10578 11001
* 1 10147
= 10148 11003
= 781 1
+ 10670 51
+ 10674 51
= 11007 1
+ 51 10669
+ 1 11009
+ 5 216
+ 51 8
= 11011 11012
spec 34 1 1488
spec 33 51 11014
spec 11013 10669 11015
+ 10669 51
+ 1 11017
+ 10673 51
+ 5 11019
= 11020 8
+ 10673 1
+ 1 10673
= 11022 11023
spec 15 10669 1488
spec 11024 51 11025
refl 11018
law 11027
subst 11021 11017 11009 11026 11028
+ 10674 1
+ 5 11022
= 11030 11031
spec 22 10669 9461
spec 11032 51 11033
subst 11008 11018 11010 11029 11034
subst 11008 11010 10671 11016 11035
s 10670
= 1 11007
+ 10670 0
s 11039
+ 10674 0
s 11041
= 11042 193
add0 10670
law 11044
refl 11040
law 11046
subst 11043 11039 10670 11045 11047
addS 10670 0
law 11049
subst 11008 11040 11037 11048 11050
refl 11006
law 11052
subst 11038 11006 11037 11051 11053
= 781 193
= 683 1
* 10320 1
* 9660 5
= 11058 1
+ 55 423
+ 217 10376
= 11061 1
+ 1 423
+ 5 10376
= 11064 8
spec 10572 1 10573
refl 11063
law 11067
subst 11065 423 10669 11066 11068
+ 1 10376
= 11061 11070
refl 11060
law 11072
subst 11071 55 1 10081 11073
subst 11062 11063 10670 11069 11074
* 9660 1
+ 55 10022
= 11076 11077
spec 9683 112 9684
spec 11078 1 11079
subst 11059 11060 10670 11075 11080
= 683 64
refl 358
law 11083
subst 11082 249 10320 10546 11084
subst 11056 11057 10670 11081 11085
refl 572
law 11087
subst 11055 358 10670 11086 11088
subst 11005 11037 11006 11054 11089
subst 11005 11006 10671 11036 11090
refl 574
law 11092
subst 11004 572 10671 11091 11093
subst 10668 10997 10672 11002 11094
subst 10668 10672 10600 10996 11095
refl 575
law 11097
subst 10667 574 10600 11096 11098
subst 10150 10601 10163 10666 11099
subst 10150 10163 579 10596 11100
gen 11101
gen 11102
gen 11103
gen 11104
mp 584 10145 11105
intro 11106
imp 553 8873
all 11108
imp 11109 89
all 11110
imp 11111 89
imp 204 11112
all 11113
spec 11113 1 1488
spec 92 1 1488
mp 92 11115 11116
intro 11117
imp 357 8873
all 11119
imp 11120 89
all 11121
imp 11122 89
imp 509 11123
imp 11113 11124
all 11125
= 7 0
imp 11127 89
all 11128
imp 11129 89
imp 11130 562
all 11131
imp 11132 89
all 11133
imp 11134 89
imp 97 11135
ind 11113
* 6 112
s 11138
* 11139 1
* 373 0
s 11141
= 11140 11142
imp 11143 89
all 11144
imp 11145 89
imp 11130 11146
all 11147
spec 11133 0 1488
spec 181 1 1488
imp 97 186
imp 7400 11151
= 780 17
imp 11153 89
all 11154
imp 11155 89
imp 108 7440
imp 11156 11157
all 11158
spec 125 193 1488
spec 11159 0 11160
spec 11152 1 11161
mp 11130 11162 1488
mp 97 11163 1495
mp 180 11150 11164
intro 11165
dne 11166
intro 11167
gen 11168
mp 11148 11149 11169
intro 11170
intro 11171
mp 11136 11137 11172
spec 8077 5 8078
mp 102 11174 8080
mp 509 11175 1488
mp 204 1488 11176
= 7 676
imp 11178 89
all 11179
imp 11180 89
* 7542 17
s 11182
= 8883 11183
imp 11184 89
all 11185
imp 11186 89
imp 11181 11187
all 11188
imp 11189 89
all 11190
imp 11191 89
* 514 5
= 11193 9094
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
all 11198
= 113 112
imp 11200 89
all 11201
imp 11202 89
* 629 5
= 11204 9105
imp 11205 89
all 11206
imp 11207 89
imp 11208 89
all 11209
imp 11210 89
imp 8866 11211
imp 9033 11212
imp 7540 11213
imp 7533 11214
imp 7068 7590
imp 414 11216
all 11217
* 800 5
s 9130
= 11219 11220
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 509 11227
imp 7671 11228
imp 11218 11229
imp 7586 11230
all 11231
= 216 634
imp 11233 89
all 11234
imp 11235 89
= 59 805
imp 11237 89
all 11238
imp 11239 89
imp 494 11240
imp 414 11241
all 11242
* 833 5
* 5163 1
s 11245
= 11244 11246
imp 11247 89
all 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 509 11253
imp 505 11254
imp 11243 11255
imp 11236 11256
all 11257
all 11258
spec 530 112 1488
spec 11259 17 11260
spec 11232 17 11261
spec 11215 5 11262
mp 490 11263 1488
mp 501 11264 1488
spec 92 17 1488
mp 11203 11265 11266
mp 855 11267 1488
= 7 678
imp 11269 89
all 11270
imp 11271 89
* 9223 17
s 11273
= 9255 11274
imp 11275 89
all 11276
imp 11277 89
imp 11272 11278
all 11279
imp 11280 89
all 11281
imp 11282 89
= 7 1143
imp 11284 89
all 11285
imp 11286 89
* 7827 1
* 7858 17
s 11289
= 11288 11290
imp 11291 89
all 11292
imp 11293 89
imp 11287 11294
all 11295
imp 11296 89
all 11297
imp 11298 89
* 127 11274
+ 11300 17
* 9223 11301
s 11302
= 9255 11303
imp 11304 89
all 11305
imp 11306 89
imp 11272 11307
all 11308
* 17 9094
+ 11310 1
spec 11297 11311 1488
* 833 1
= 11313 5
imp 11314 89
all 11315
imp 11316 89
s 9332
* 8932 11318
* 112 11318
+ 11320 5
* 7542 11321
s 11322
= 1 11303
* 9223 1
s 11325
* 127 11326
+ 11327 1
* 9223 11328
s 11329
* 9225 11326
= 11330 11331
* 7858 1
s 11333
* 5 11334
+ 11335 1
* 7858 11336
s 11337
* 7858 5
s 11339
* 11340 11334
= 11338 11341
all 11342
spec 541 7542 1488
spec 11343 112 11344
spec 11332 5 11345
refl 11323
law 11347
subst 11324 11323 11319 11346 11348
imp 3050 89
* 9225 11274
= 9255 11351
imp 11352 89
all 11353
imp 11354 89
* 7858 262
s 11356
= 11313 11357
imp 11358 89
all 11359
imp 11360 89
* 11357 5
= 11313 11362
imp 11363 89
all 11364
imp 11365 89
imp 11361 11366
= 9175 17
imp 11368 89
all 11369
imp 11370 89
= 9175 69
imp 11372 89
all 11373
imp 11374 89
imp 11371 11375
all 11376
* 193 627
s 11378
spec 434 11379 1488
spec 11377 8932 11380
spec 11367 11318 11381
= 7 262
imp 11383 89
all 11384
imp 11385 89
= 11288 11357
imp 11387 89
all 11388
imp 11389 89
imp 9252 11390
spec 11391 1 1488
spec 209 127 8818
spec 437 1 1488
spec 436 127 11394
mp 11272 11395 1488
mp 6915 11393 11396
mp 11350 11397 1488
mp 11386 11392 11398
mp 9259 11382 11399
mp 11355 1488 11400
intro 11401
* 7858 112
s 11403
* 11357 11404
= 11288 11405
imp 11406 89
all 11407
imp 11408 89
subst 1505 1 127 1488 1548
* 1143 805
s 11411
* 11412 1
= 11413 5
imp 11414 89
all 11415
imp 11416 89
* 11318 8932
= 1 11351
* 9225 1
* 1 9225
= 11420 11421
spec 66 8932 1488
spec 11422 11318 11423
refl 11319
law 11425
subst 11419 11319 11418 11424 11426
* 5114 1
= 11428 11274
imp 11429 89
all 11430
imp 11431 89
= 11413 11404
imp 11433 89
all 11434
imp 11435 89
* 11404 5
= 11413 11437
imp 11438 89
all 11439
imp 11440 89
imp 11436 11441
* 873 838
s 11443
* 11444 1
= 11445 17
imp 11446 89
all 11447
imp 11448 89
= 11445 69
imp 11450 89
all 11451
imp 11452 89
imp 11449 11453
all 11454
spec 434 5062 1488
spec 11455 11318 11456
spec 11442 8932 11457
* 5062 17
= 11459 11318
spec 11430 17 1488
mp 11460 11461 1488
intro 11462
mp 11432 11458 11463
subst 11417 11418 11319 11427 11464
subst 11409 127 1 11410 11465
mp 11355 1488 11466
intro 11467
mp 11350 11402 11468
intro 11469
dne 11470
subst 11317 11319 11323 11349 11471
intro 11472
gen 11473
mp 11309 11312 11474
intro 11475
mp 11299 1488 11476
intro 11477
gen 11478
mp 11196 1488 11479
intro 11480
dne 11481
mp 11283 1488 11482
intro 11483
gen 11484
mp 11199 11268 11485
intro 11486
dne 11487
mp 11192 1488 11488
intro 11489
gen 11490
mp 11111 11177 11491
intro 11492
dne 11493
intro 11494
intro 11495
gen 11496
mp 11126 11173 11497
mp 11114 11118 11498
intro 11499
intro 11500
gen 11501
gen 11502
mp 571 11107 11503
intro 11504
s 148
* 17 11506
+ 11507 5
* 112 11508
s 11509
= 11510 1
* 17 17
* 5 11512
* 1 11513
* 1 17
+ 11515 10175
+ 11514 11516
+ 51 11517
s 479
* 11519 11506
= 1 11520
= 11520 1
+ 51 10175
+ 51 11515
* 11523 11524
+ 51 10153
+ 51 10151
* 11526 11527
= 11528 1
+ 11514 10175
+ 11524 11530
* 5 10156
+ 11532 10153
+ 11527 11533
= 11534 1
+ 11515 11530
+ 51 11536
+ 10151 11533
+ 51 11538
= 11539 216
+ 11532 1
+ 10151 11541
+ 10151 1
+ 11532 11543
= 11542 11544
+ 10176 8
+ 10176 1
+ 5 11547
= 11546 11548
all 11549
spec 34 11515 1488
spec 11550 11514 11551
spec 11545 10175 11552
refl 11537
law 11554
subst 11540 11536 11517 11553 11555
+ 11527 1
+ 51 11543
= 11557 11558
+ 9679 1
= 11560 11012
all 11561
spec 23 51 1488
spec 11562 11515 11563
spec 11559 11530 11564
subst 11535 11537 11518 11556 11565
* 51 11524
* 10175 11524
+ 11567 11568
* 51 11527
* 10153 11527
+ 11570 11571
= 11572 1
+ 11524 11568
+ 11527 11571
= 11575 11557
= 11571 1
+ 10175 11514
+ 10153 1
+ 1 10153
= 11579 11580
spec 15 10175 1488
spec 11581 11514 11582
* 10175 11515
+ 10473 11584
* 10153 51
* 10153 10151
+ 11586 11587
= 11588 1
+ 10175 11584
+ 10153 11587
= 11591 11579
= 11587 1
* 1 11512
* 5 11594
* 5 10155
* 17 11596
= 11597 1
* 64 11512
spec 10482 11512 10483
* 59 11512
* 69 10155
* 1 10155
= 11602 11603
= 70 11515
spec 66 5 1488
spec 11605 1 11606
refl 11601
law 11608
subst 11604 59 64 11607 11609
= 1 11602
* 148 1
* 112 59
= 11612 11613
all 11614
spec 86 5 1488
spec 11615 1 11616
spec 84 11512 11617
subst 11611 11601 11595 11618 11609
subst 11598 11601 11599 11610 11619
subst 11598 11599 11514 11600 11620
* 17 11515
* 5 11622
* 112 10151
* 17 11624
= 11625 70
= 11624 1
* 11515 17
* 10151 1
* 5 423
= 11629 11630
spec 85 17 10019
spec 11631 17 11632
* 70 17
* 148 112
= 11635 10669
= 423 10669
spec 66 17 1488
spec 11637 1 11638
refl 11634
law 11640
subst 11636 70 11515 11639 11641
= 1 11635
spec 10412 1 10413
spec 11614 17 11644
subst 11643 11634 11622 11645 11641
subst 11627 11634 11628 11642 11646
subst 11627 11628 11594 11633 11647
refl 11623
law 11649
subst 11626 11622 11594 11648 11650
* 17 423
= 10500 11652
spec 11615 17 11616
spec 11653 11515 11654
subst 11593 11623 11595 11651 11655
subst 11593 11595 11514 11621 11656
refl 11590
law 11658
subst 11592 11584 11514 11657 11659
+ 1 11587
= 11588 11661
spec 53 10175 1488
refl 11585
law 11664
subst 11662 10473 10175 11663 11665
subst 11589 11590 11578 11660 11666
* 10153 216
+ 11586 10500
= 11668 11669
* 10178 8
* 10178 5
+ 11672 10406
= 11671 11673
all 11674
spec 74 10175 1488
spec 11675 51 11676
spec 11670 11515 11677
subst 11577 11585 11578 11667 11678
subst 11577 11578 11530 11583 11679
refl 11574
law 11681
subst 11576 11568 11530 11680 11682
+ 1 11571
= 11572 11684
= 11570 1
* 51 51
* 51 11515
+ 11687 11688
* 51 10151
+ 11687 11690
= 11691 1
+ 51 11688
+ 51 11690
= 11694 216
spec 56 11515 1488
refl 11693
law 11697
subst 11695 11688 11515 11696 11698
+ 1 11690
= 11691 11700
spec 56 51 1488
refl 11689
law 11703
subst 11701 11687 51 11702 11704
subst 11692 11693 11524 11699 11705
* 51 216
+ 11687 55
= 11707 11708
spec 10981 51 10982
spec 11709 11515 11710
subst 11686 11689 11524 11706 11711
refl 11569
law 11713
subst 11685 11567 11524 11712 11714
subst 11573 11574 11531 11683 11715
* 11526 1
+ 55 10500
= 11717 11718
spec 9683 10175 9684
spec 11719 11524 11720
subst 11529 11569 11531 11716 11721
subst 11529 11531 11518 11566 11722
* 11523 532
* 11526 11506
= 11725 11717
= 11506 1
+ 11515 51
+ 1 10151
= 11543 11729
spec 15 11515 1488
spec 11730 51 11731
s 11515
+ 10151 51
= 1 11734
= 11734 1
+ 11515 0
s 11737
+ 10151 0
s 11739
= 11740 193
add0 11515
law 11742
refl 11738
law 11744
subst 11741 11737 11515 11743 11745
addS 11515 0
law 11747
subst 11736 11738 11733 11746 11748
refl 11728
law 11750
subst 11735 11728 11733 11749 11751
= 11506 193
refl 532
law 11754
subst 11753 70 11515 11639 11755
subst 11727 11733 11728 11752 11756
subst 11727 11728 11524 11732 11757
refl 11724
law 11759
subst 11726 532 11524 11758 11760
* 1 11506
= 11520 11762
= 11519 1
+ 10175 51
spec 11581 51 11582
s 10175
+ 10153 51
= 1 11768
= 11768 1
+ 10175 0
s 11771
+ 10153 0
s 11773
= 11774 193
add0 10175
law 11776
refl 11772
law 11778
subst 11775 11771 10175 11777 11779
addS 10175 0
law 11781
subst 11770 11772 11767 11780 11782
refl 11765
law 11784
subst 11769 11765 11767 11783 11785
= 11519 193
spec 11637 5 11638
refl 537
law 11789
subst 11787 69 10175 11788 11790
subst 11764 11767 11765 11786 11791
subst 11764 11765 11523 11766 11792
refl 538
law 11794
subst 11763 537 11523 11793 11795
subst 11522 11724 11525 11761 11796
subst 11522 11525 11518 11723 11797
subst 11521 538 11518 11798 11795
+ 11517 51
+ 10151 10153
+ 11532 11801
+ 11802 51
= 11803 1
+ 51 11516
+ 11514 11805
+ 11532 216
+ 51 11541
= 11807 11808
* 17 10181
+ 11810 8
+ 11810 1
+ 5 11812
= 11811 11813
all 11814
spec 34 11514 1488
spec 11815 51 11816
spec 11809 11516 11817
+ 11516 51
+ 11514 11819
+ 11801 51
+ 11532 11821
= 11822 11541
= 11821 1
+ 11515 11523
+ 10151 216
= 11826 11558
spec 11550 51 11551
spec 11827 10175 11828
+ 11515 11765
+ 10151 11768
= 11831 11543
refl 11830
law 11833
subst 11832 11765 11523 11766 11834
+ 11801 1
+ 10151 11579
= 11836 11837
+ 10176 5
+ 11839 1
= 11840 11546
all 11841
spec 23 11515 1488
spec 11842 10175 11843
spec 11838 51 11844
subst 11824 11830 11825 11835 11845
subst 11824 11825 11805 11829 11846
refl 11820
law 11848
subst 11823 11819 11805 11847 11849
+ 11802 1
+ 11532 11836
= 11851 11852
+ 11810 5
+ 11854 1
= 11855 11811
all 11856
spec 23 11514 1488
spec 11857 11516 11858
spec 11853 51 11859
subst 11804 11820 11806 11850 11860
subst 11804 11806 11518 11818 11861
s 11517
= 1 11803
+ 11517 0
s 11865
+ 11802 0
s 11867
= 11868 193
add0 11517
law 11870
refl 11866
law 11872
subst 11869 11865 11517 11871 11873
addS 11517 0
law 11875
subst 11804 11866 11863 11874 11876
refl 11800
law 11878
subst 11864 11800 11863 11877 11879
= 11510 193
= 11509 1
* 1 10175
+ 11883 5
+ 1 11884
* 17 11885
* 5 10153
+ 11887 17
+ 5 11888
* 112 11889
= 11890 1
* 17 11884
+ 70 11892
* 112 11888
+ 148 11894
= 11895 1
+ 11515 11892
+ 10151 11894
= 11898 11543
= 11894 1
* 17 11883
+ 11901 69
* 112 11887
+ 11903 479
= 11904 1
+ 11514 69
+ 11532 479
= 11907 11541
refl 11906
law 11909
subst 11908 69 10175 11788 11910
+ 1 479
= 11904 11912
= 11903 1
* 17 10175
* 1 11915
* 5 10869
= 11917 59
= 10869 1
* 10175 17
spec 11653 17 11654
* 69 17
= 10875 10669
refl 11922
law 11924
subst 11923 69 10175 11788 11925
= 1 10875
* 479 1
* 112 70
= 11928 11929
spec 10412 5 10413
spec 11930 17 11931
subst 11927 11922 11915 11932 11925
subst 11919 11922 11920 11926 11933
subst 11919 11920 11513 11921 11934
refl 11916
law 11936
subst 11918 11915 11513 11935 11937
* 11515 10175
spec 11631 10175 11632
* 70 10175
* 148 10153
= 11942 10154
refl 11941
law 11944
subst 11943 70 11515 11639 11945
= 1 11942
spec 11614 10175 11644
subst 11947 11941 11901 11948 11945
subst 11914 11941 11939 11946 11949
subst 11914 11939 11916 11940 11950
subst 11914 11916 11514 11938 11951
refl 11902
law 11953
subst 11913 11901 11514 11952 11954
subst 11905 11906 11530 11911 11955
+ 11887 1
* 112 11957
+ 11903 423
= 11958 11959
spec 10379 11883 10380
spec 11960 5 11961
subst 11900 11902 11530 11956 11962
refl 11897
law 11964
subst 11899 11892 11530 11963 11965
+ 1 11894
= 11895 11967
refl 11893
law 11969
subst 11968 70 11515 11639 11970
subst 11896 11897 11536 11966 11971
spec 10379 1 10380
spec 9527 11884 11973
subst 11891 11893 11536 11972 11974
subst 11891 11536 11517 11553 11975
= 11509 423
= 11508 1
+ 11884 1
+ 11888 5
= 11980 1
+ 11883 13
+ 11887 8
+ 5 11957
= 11983 11984
* 17 10178
+ 11986 8
+ 11986 1
+ 5 11988
= 11987 11989
all 11990
spec 34 11883 1488
spec 11991 1 11992
spec 11985 5 11993
+ 11883 8
+ 11887 18
= 11996 11957
refl 11995
law 11998
subst 11997 8 13 9728 11999
+ 11888 1
+ 11887 25
= 12001 12002
+ 11986 5
+ 12004 1
= 12005 11987
all 12006
spec 23 11883 1488
spec 12007 5 12008
spec 12003 1 12009
subst 11981 11995 11982 12000 12010
subst 11981 11982 11885 11994 12011
= 11508 13
= 11507 1
* 5 11524
* 17 11527
= 12016 1
+ 5 11883
spec 8844 11883 8845
* 5 11515
+ 9511 12020
* 17 10151
+ 9514 12022
= 12023 1
+ 5 12020
+ 17 12022
= 12026 25
= 12022 1
* 64 17
spec 10482 17 10483
* 59 17
* 69 112
= 12032 10669
refl 12031
law 12034
subst 12033 59 64 11607 12035
= 1 12032
spec 84 17 11617
subst 12037 12031 12020 12038 12035
subst 12028 12031 12029 12036 12039
subst 12028 12029 11883 12030 12040
refl 12025
law 12042
subst 12027 12020 11883 12041 12043
+ 1 12022
= 12023 12045
refl 12021
law 12047
subst 12046 9511 5 9537 12048
subst 12024 12025 12018 12044 12049
spec 9544 11515 9545
subst 12017 12021 12018 12050 12051
subst 12017 12018 11884 12019 12052
= 11507 70
refl 533
law 12055
subst 12054 532 11524 11758 12056
subst 12014 12015 11884 12053 12057
refl 534
law 12059
subst 12013 533 11884 12058 12060
subst 11978 11979 11885 12012 12061
refl 535
law 12063
subst 11977 534 11885 12062 12064
subst 11882 11886 11517 11976 12065
refl 536
law 12067
subst 11881 535 11517 12066 12068
subst 11511 11863 11800 11880 12069
subst 11511 11800 11518 11862 12070
subst 11511 11518 538 11799 12071
gen 12072
gen 12073
gen 12074
mp 542 11505 12075
intro 12076
* 3702 5
* 5062 1
s 12079
= 12078 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
= 58 262
imp 12088 89
all 12089
spec 7539 193 1488
spec 329 1 1488
mp 329 12091 12092
= 113 127
imp 12094 89
all 12095
imp 12096 89
imp 750 186
imp 7362 12098
spec 11159 17 11160
spec 12099 112 12100
+ 193 5
= 12102 17
spec 551 5 1488
+ 6 17
= 12105 1
+ 51 13
+ 168 5
= 1 12108
= 12108 1
+ 51 17
+ 12111 5
= 12112 1
+ 51 18
= 12114 216
refl 11012
law 12116
subst 12115 8 13 9728 12117
+ 12111 1
+ 51 25
= 12119 12120
spec 11562 5 11563
spec 12121 1 12122
subst 12113 11012 12107 12118 12123
= 12108 13
= 168 1
+ 5 51
spec 8844 51 8845
+ 17 51
= 1 12129
= 12129 1
+ 5 0
s 12132
+ 17 0
s 12134
= 12135 193
add0 5
law 12137
refl 12133
law 12139
subst 12136 12132 5 12138 12140
addS 5 0
law 12142
subst 12131 12133 6 12141 12143
refl 12127
law 12145
subst 12130 12127 6 12144 12146
subst 12126 12127 9679 12128 12147
refl 7
law 12149
subst 12125 6 9679 12148 12150
subst 12110 11560 12107 12124 12151
subst 12109 7 12107 12152 12150
+ 216 5
spec 11562 1 11563
spec 11561 5 12155
= 12105 42
= 6 1
+ 1 51
spec 15 1 1488
spec 14 51 12160
= 1 12127
= 12127 1
+ 1 0
s 12164
= 12133 193
add0 1
law 12167
refl 12165
law 12169
subst 12166 12164 1 12168 12170
addS 1 0
law 12172
subst 12163 12165 193 12171 12173
refl 12159
law 12175
subst 12162 12159 193 12174 12176
subst 12158 12159 216 12161 12177
refl 12102
law 12179
subst 12157 193 216 12178 12180
subst 12106 12154 12107 12156 12181
subst 12106 12107 7 12153 12182
subst 12106 7 17 1488 12183
mp 12103 12104 12184
intro 12185
mp 553 12101 12186
mp 12097 12187 1488
mp 8866 12093 12188
* 3785 5
s 11428
= 12190 12191
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
all 12196
imp 12197 89
* 3702 1
* 3701 3701
* 3701 12200
s 12201
= 12199 12202
imp 12203 89
all 12204
= 216 3701
imp 12206 89
all 12207
imp 12208 89
spec 477 510 1488
= 216 683
imp 12211 89
all 12212
imp 12213 89
imp 414 12214
imp 9041 12215
spec 421 168 1488
spec 12216 262 12217
mp 9037 12218 9072
mp 7586 12219 1488
mp 12209 12210 12220
* 3840 5
s 11413
= 12222 12223
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
* 676 17
* 676 3784
* 12231 12232
+ 12233 5
* 3785 12234
= 12235 12191
imp 12236 89
all 12237
imp 12238 89
* 249 3701
* 1515 12240
+ 12241 1
spec 12228 12242 1488
* 3702 12242
* 5062 12241
s 12245
= 12244 12246
spec 12237 12241 1488
= 12235 1
* 3702 12241
+ 12250 12199
* 3785 12233
+ 12252 12190
= 12253 1
+ 12250 12202
* 3784 3784
* 3784 12256
s 12257
+ 12252 12258
= 12259 1
* 628 12241
s 12261
+ 12250 12262
* 5662 12233
s 12264
+ 12252 12265
= 12266 1
+ 3702 628
* 12268 12241
s 12269
+ 3785 5662
* 12271 12233
s 12272
* 1 12233
s 12274
= 12273 12275
= 1 5114
= 5114 1
+ 249 168
* 12279 627
s 12280
+ 676 249
* 12282 634
s 12283
= 12284 1
+ 3701 628
s 12286
= 1 12271
+ 3785 1
+ 3784 1
s 12290
= 12289 12291
spec 11 3701 1488
spec 12292 628 12293
refl 12268
law 12295
subst 12288 12268 12287 12294 12296
= 12284 193
* 12282 1
+ 686 358
= 12299 12300
+ 678 5
* 12302 1
+ 8289 59
= 12303 12304
all 12305
spec 80 249 1488
spec 12306 168 12307
spec 12301 627 12308
refl 12281
law 12310
subst 12298 12280 12286 12309 12311
subst 12285 12287 12268 12297 12312
* 1 634
s 12314
= 5114 12315
+ 249 17
s 12317
= 1 12282
addS 249 17
law 12320
refl 12279
law 12322
subst 12319 12279 12318 12321 12323
+ 676 112
= 1 12325
refl 12317
law 12327
subst 12326 12317 127 1488 12328
subst 2055 127 12317 12329 2057
subst 9691 12318 12279 12324 12330
refl 5062
law 12332
subst 12316 676 12279 12331 12333
subst 12278 12281 12268 12313 12334
subst 12277 5062 12268 12335 12333
refl 12270
law 12337
subst 12276 12268 5062 12336 12338
+ 12250 12261
s 12340
+ 12252 12264
s 12342
= 12343 193
= 1 12272
* 12271 1
* 3785 1
* 5662 1
+ 12347 12348
= 12346 12349
+ 3840 5
* 12351 1
* 3840 1
+ 12353 59
= 12352 12354
all 12355
spec 80 3702 1488
spec 12356 628 12357
spec 12350 12241 12358
refl 12269
law 12360
subst 12345 12269 12340 12359 12361
refl 12341
law 12363
subst 12344 12340 12269 12362 12364
addS 12250 12261
law 12366
subst 12267 12341 12270 12365 12367
subst 12267 12270 12246 12339 12368
+ 12252 193
= 12259 12370
= 1 12264
= 12264 1
* 168 1515
* 627 12240
* 12374 12375
* 634 12232
* 1 12377
= 12378 12257
* 249 12231
= 1 12380
= 12380 1
* 168 5
* 249 12383
* 249 17
* 676 12385
= 12386 686
refl 12384
law 12388
subst 12387 12383 627 1488 12389
+ 11887 10151
+ 10175 12391
+ 5 12392
= 1 12386
= 12386 1
+ 5 10175
* 10320 12396
* 9660 10158
= 12398 1
+ 12396 12391
+ 10158 1
+ 17 11579
= 12401 12402
spec 9418 10175 9419
spec 12403 12391 12404
* 51 12396
* 112 12396
+ 12406 12407
* 51 10158
* 127 10158
+ 12409 12410
= 12411 1
+ 12396 12407
+ 10158 12410
= 12414 12401
= 12410 1
+ 10151 11887
+ 1 10176
= 11547 12418
spec 15 10151 1488
spec 12419 11887 12420
* 112 10175
+ 148 12422
* 127 10153
+ 146 12424
= 12425 1
+ 10151 12422
+ 10176 12424
= 12428 11547
= 12424 1
* 5 479
* 17 10146
= 12432 70
refl 12431
law 12434
subst 12433 479 10153 10574 12435
* 10151 17
* 10176 1
* 17 10022
= 12438 12439
spec 11615 112 11616
spec 12440 17 12441
* 148 17
* 146 112
= 12444 10669
refl 12443
law 12446
subst 12445 148 10151 10910 12447
= 1 12444
* 146 1
* 127 70
= 12450 12451
spec 10885 5 10886
spec 12452 17 12453
subst 12449 12443 12422 12454 12447
subst 12430 12443 12437 12448 12455
subst 12430 12437 12431 12442 12456
subst 12430 12431 11887 12436 12457
refl 12427
law 12459
subst 12429 12422 11887 12458 12460
+ 1 12424
= 12425 12462
refl 12423
law 12464
subst 12463 148 10151 10910 12465
subst 12426 12427 12417 12461 12466
* 127 25
+ 146 10022
= 12468 12469
* 262 8
+ 10024 9676
= 12471 12472
all 12473
spec 74 112 1488
spec 12474 5 12475
spec 12470 10175 12476
subst 12416 12423 12417 12467 12477
subst 12416 12417 12391 12421 12478
refl 12413
law 12480
subst 12415 12407 12391 12479 12481
+ 1 12410
= 12411 12483
= 12409 1
* 51 10175
+ 217 12486
+ 4614 10956
= 12488 1
+ 5 12486
+ 17 10956
= 12491 25
spec 56 10175 1488
refl 12490
law 12494
subst 12492 12486 10175 12493 12495
+ 1 10956
= 12488 12497
refl 12487
law 12499
subst 12498 217 5 10970 12500
subst 12489 12490 12396 12496 12501
spec 10977 10175 10983
subst 12485 12487 12396 12502 12503
refl 12408
law 12505
subst 12484 12406 12396 12504 12506
subst 12412 12413 12400 12482 12507
spec 11078 12396 11079
subst 12399 12408 12400 12508 12509
subst 12399 12400 12393 12405 12510
* 10320 12383
* 9660 12385
= 12513 11076
= 12385 1
* 12111 5
* 10320 17
= 12517 1
+ 217 69
+ 4614 479
= 12520 1
+ 5 69
+ 17 479
= 12523 25
refl 12522
law 12525
subst 12524 69 10175 11788 12526
= 12520 11912
refl 12519
law 12529
subst 12528 217 5 10970 12530
subst 12521 12522 12396 12527 12531
= 11057 11060
spec 9683 17 9684
spec 12533 5 12534
subst 12518 12519 12396 12532 12535
= 12385 11515
= 249 1
spec 7184 51 7185
= 1 10528
= 10528 1
= 10533 193
add0 17
law 12543
refl 12135
law 12545
subst 12542 12134 17 12544 12546
addS 17 0
law 12548
subst 12541 12135 168 12547 12549
refl 12129
law 12551
subst 12540 12129 168 12550 12552
subst 12538 12129 12111 12539 12553
refl 12383
law 12555
subst 12537 168 12111 12554 12556
subst 12515 12516 12396 12536 12557
refl 12512
law 12559
subst 12514 12383 12396 12558 12560
* 1 12385
= 12386 12562
subst 12563 249 10320 10546 12389
subst 12395 12512 12397 12561 12564
subst 12395 12397 12393 12511 12565
subst 12394 12384 12393 12566 12389
+ 5 10151
* 12111 12568
+ 17 10176
* 10320 12570
= 12571 1
+ 10175 11887
+ 12568 12573
+ 10153 11986
+ 12570 12575
= 12576 1
+ 10151 12573
+ 5 12578
+ 10176 12575
+ 17 12580
= 12581 25
= 12580 1
+ 10175 12417
+ 10176 11986
+ 10153 12585
= 12586 11579
refl 12584
law 12588
subst 12587 12417 12391 12421 12589
+ 10176 11579
+ 10153 11547
= 12591 12592
+ 10291 8
+ 10291 1
+ 5 12595
= 12594 12596
all 12597
spec 34 10151 1488
spec 12598 10175 12599
spec 12593 11887 12600
subst 12583 12584 12392 12590 12601
refl 12579
law 12603
subst 12582 12578 12392 12602 12604
+ 12570 1
+ 17 11547
= 12606 12607
spec 9418 10151 9419
spec 12608 12573 12609
subst 12577 12579 12393 12605 12610
* 51 12568
* 17 12568
+ 12612 12613
* 51 12570
* 112 12570
+ 12615 12616
= 12617 1
+ 12568 12613
+ 12570 12616
= 12620 12606
= 12616 1
+ 69 12022
* 112 10176
+ 479 12624
= 12625 1
+ 10175 12022
+ 10153 12624
= 12628 11579
= 12624 1
* 10175 112
spec 11653 112 11654
* 479 127
= 12633 10014
refl 12032
law 12635
subst 12634 69 10175 11788 12636
= 1 12633
spec 11930 112 11931
subst 12638 12032 12022 12639 12636
subst 12630 12032 12631 12637 12640
subst 12630 12631 11887 12632 12641
refl 12627
law 12643
subst 12629 12022 11887 12642 12644
+ 1 12624
= 12625 12646
refl 12623
law 12648
subst 12647 69 10175 11788 12649
subst 12626 12627 12573 12645 12650
* 112 25
+ 479 423
= 12652 12653
spec 10379 5 10380
spec 12654 10151 12655
subst 12622 12623 12573 12651 12656
refl 12619
law 12658
subst 12621 12613 12573 12657 12659
+ 1 12616
= 12617 12661
= 12615 1
+ 217 11690
* 51 10176
+ 4614 12665
= 12666 1
+ 5 11690
+ 17 12665
= 12669 25
spec 56 10151 1488
refl 12668
law 12672
subst 12670 11690 10151 12671 12673
+ 1 12665
= 12666 12675
refl 12664
law 12677
subst 12676 217 5 10970 12678
subst 12667 12668 12568 12674 12679
spec 10977 10151 10983
subst 12663 12664 12568 12680 12681
refl 12614
law 12683
subst 12662 12612 12568 12682 12684
subst 12618 12619 12574 12660 12685
spec 12533 12568 12534
subst 12572 12614 12574 12686 12687
subst 12572 12574 12393 12611 12688
* 12111 1515
* 10320 12231
= 12691 11057
= 12231 1
* 10320 5
* 9660 17
= 12695 1
+ 217 148
+ 4614 146
= 12698 1
+ 5 148
+ 17 146
= 12701 25
refl 12700
law 12703
subst 12702 148 10151 10910 12704
+ 1 146
= 12698 12706
refl 12697
law 12708
subst 12707 217 5 10970 12709
subst 12699 12700 12568 12705 12710
spec 11078 5 11079
subst 12696 12697 12568 12711 12712
= 12231 11515
refl 1515
law 12715
subst 12714 249 10320 10546 12716
subst 12693 12694 12568 12713 12717
refl 12690
law 12719
subst 12692 1515 12568 12718 12720
* 1 12231
= 12380 12722
refl 12374
law 12724
subst 12723 168 12111 12554 12725
subst 12382 12690 12569 12721 12726
subst 12382 12569 12393 12689 12727
subst 12382 12393 12384 12567 12728
subst 12382 12384 3701 12390 12729
subst 12381 12374 3701 12730 12725
* 3784 1
= 12732 12257
= 1 12377
= 12377 1
* 627 249
* 12736 3701
* 634 676
* 12738 3784
* 1 3784
= 12739 12740
* 634 1
= 12742 12314
spec 66 627 1488
spec 12743 249 12744
refl 12737
law 12746
subst 12741 12736 3701 12745 12747
= 1 12739
* 12738 1
* 634 686
= 12750 12751
* 805 5
* 12753 1
* 805 59
= 12754 12755
all 12756
spec 86 627 1488
spec 12757 249 12758
spec 12752 3701 12759
subst 12749 12737 12375 12760 12747
subst 12735 12737 12200 12748 12761
refl 12375
law 12763
subst 12734 12375 12200 12762 12764
refl 12201
law 12766
subst 12733 12200 12375 12765 12767
subst 12379 3701 12374 12731 12768
* 12231 1
* 5662 12770
* 12380 12742
= 12771 12772
* 5681 59
* 805 1
* 683 12775
= 12774 12776
all 12777
* 3480 59
* 921 70
= 12779 12780
all 12781
all 12782
spec 485 168 1488
spec 12783 627 12784
spec 12778 1515 12785
spec 12773 12240 12786
subst 12373 12376 12201 12769 12787
refl 12261
law 12789
subst 12372 12261 12201 12788 12790
refl 12255
law 12792
subst 12371 12201 12261 12791 12793
subst 12260 12263 12246 12369 12794
+ 12252 1
= 12253 12796
refl 12251
law 12798
subst 12797 12199 12202 1488 12799
subst 12254 12255 12246 12795 12800
+ 12233 1
* 3785 12802
+ 12252 12347
= 12803 12804
* 3840 8
+ 12222 12353
= 12806 12807
all 12808
spec 74 3702 1488
spec 12809 12241 12810
spec 12805 1 12811
subst 12249 12251 12246 12801 12812
mp 12247 12248 12813
intro 12814
mp 12239 12243 12815
intro 12816
mp 12230 1488 12817
intro 12818
gen 12819
mp 12205 12221 12820
intro 12821
dne 12822
mp 12198 1488 12823
intro 12824
gen 12825
mp 12090 12189 12826
intro 12827
dne 12828
mp 12087 1488 12829
intro 12830
gen 12831
mp 508 1488 12832
intro 12833
dne 12834
intro 12835
intro 12836
intro 12837
intro 12838
gen 12839
gen 12840
gen 12841
gen 12842
mp 531 12077 12843
intro 12844
* 10146 69
= 12846 1
* 112 83
* 112 69
* 127 12849
= 12850 1
* 112 10481
* 146 148
= 1 12853
spec 12452 70 12453
refl 481
law 12856
subst 12854 481 12852 12855 12857
= 12850 10022
= 12849 1
* 17 148
= 1 12861
= 12861 1
= 12861 70
refl 10481
law 12865
subst 12864 70 11515 11639 12866
subst 12863 12020 11883 12041 12867
subst 12862 10481 11883 12868 12866
* 17 64
= 12422 1
* 1 69
= 12431 59
refl 12872
law 12874
subst 12873 69 10175 11788 12875
* 11515 5
spec 11631 5 11632
* 70 5
= 12443 11515
refl 12879
law 12881
subst 12880 70 11515 11639 12882
= 1 12443
spec 11614 5 11644
subst 12884 12879 12870 12885 12882
subst 12871 12879 12877 12883 12886
subst 12871 12877 12872 12878 12887
subst 12871 12872 11883 12876 12888
= 12849 423
refl 83
law 12891
subst 12890 59 64 11607 12892
subst 12860 12870 11883 12889 12893
subst 12860 11883 10481 12869 12894
refl 12848
law 12896
subst 12859 83 10481 12895 12897
subst 12851 12852 481 12858 12898
spec 10884 59 10887
subst 12847 12848 481 12899 12900
gen 12901
gen 12902
gen 12903
gen 12904
mp 486 12845 12905
intro 12906
spec 468 1 1488
mp 414 12908 1488
* 168 1
* 17 11512
s 12911
= 12910 12912
imp 12913 89
all 12914
imp 12915 89
s 59
* 6 12917
= 12918 472
spec 12914 12917 1488
s 64
* 193 12921
* 1 1
* 1 12923
s 12924
= 12922 12925
subst 2085 5 193 1488 2117
* 6 5
s 12928
* 2054 12929
= 12930 1
+ 12923 12924
+ 12923 12932
+ 12923 12933
+ 1 12934
+ 1 12935
+ 1 12936
+ 51 12937
+ 51 12938
* 193 193
* 193 12940
s 12941
* 6 6
* 6 12943
s 12944
= 1 12945
= 12945 1
+ 12938 51
+ 470 471
+ 470 12949
+ 470 12950
+ 5 12951
+ 5 12952
+ 5 12953
+ 51 12954
+ 12955 51
= 12956 1
+ 12937 51
+ 51 12958
+ 12954 51
+ 51 12960
= 12961 216
= 12960 1
+ 51 12936
+ 1 12964
spec 11013 12936 11015
+ 12936 51
+ 1 12967
+ 12953 51
+ 5 12969
= 12970 8
= 12969 1
+ 51 12935
+ 1 12973
spec 11013 12935 11015
+ 12935 51
+ 1 12976
+ 12952 51
+ 5 12978
= 12979 8
= 12978 1
+ 51 12934
+ 1 12982
spec 11013 12934 11015
+ 12934 51
+ 1 12985
+ 12951 51
+ 5 12987
= 12988 8
= 12987 1
+ 51 12933
+ 12923 12991
+ 470 216
+ 470 1
+ 51 12994
= 12993 12995
+ 11512 8
+ 11512 1
+ 5 12998
= 12997 12999
all 13000
spec 34 12923 1488
spec 13001 51 13002
spec 12996 12933 13003
+ 12933 51
+ 12923 13005
+ 12950 51
+ 470 13007
= 13008 12994
= 13007 1
+ 51 12932
+ 12923 13011
spec 12996 12932 13003
+ 12932 51
+ 12923 13014
+ 12949 51
+ 470 13016
= 13017 12994
= 13016 1
+ 51 12924
+ 12923 13020
spec 12996 12924 13003
+ 12924 51
+ 12923 13023
+ 471 51
+ 470 13025
= 13026 12994
+ 471 1
+ 1 471
= 13028 13029
spec 15 12924 1488
spec 13030 51 13031
refl 13024
law 13033
subst 13027 13023 13020 13032 13034
+ 12949 1
+ 470 13028
= 13036 13037
+ 11512 5
+ 13039 1
= 13040 12997
all 13041
spec 23 12923 1488
spec 13042 12924 13043
spec 13038 51 13044
subst 13019 13024 13021 13035 13045
subst 13019 13021 13011 13022 13046
refl 13015
law 13048
subst 13018 13014 13011 13047 13049
+ 12950 1
+ 470 13036
= 13051 13052
spec 13042 12932 13043
spec 13053 51 13054
subst 13010 13015 13012 13050 13055
subst 13010 13012 12991 13013 13056
refl 13006
law 13058
subst 13009 13005 12991 13057 13059
+ 12951 1
+ 470 13051
= 13061 13062
spec 13042 12933 13043
spec 13063 51 13064
subst 12990 13006 12992 13060 13065
subst 12990 12992 12982 13004 13066
refl 12986
law 13068
subst 12989 12985 12982 13067 13069
+ 12952 1
+ 5 13061
= 13071 13072
spec 22 12934 9461
spec 13073 51 13074
subst 12981 12986 12983 13070 13075
subst 12981 12983 12973 12984 13076
refl 12977
law 13078
subst 12980 12976 12973 13077 13079
+ 12953 1
+ 5 13071
= 13081 13082
spec 22 12935 9461
spec 13083 51 13084
subst 12972 12977 12974 13080 13085
subst 12972 12974 12964 12975 13086
refl 12968
law 13088
subst 12971 12967 12964 13087 13089
+ 12954 1
+ 5 13081
= 13091 13092
spec 22 12936 9461
spec 13093 51 13094
subst 12963 12968 12965 13090 13095
subst 12963 12965 12938 12966 13096
refl 12959
law 13098
subst 12962 12958 12938 13097 13099
+ 12955 1
+ 51 13091
= 13101 13102
spec 11562 12937 11563
spec 13103 51 13104
subst 12957 12959 12939 13100 13105
s 12938
= 1 12956
+ 12938 0
s 13109
+ 12955 0
s 13111
= 13112 193
add0 12938
law 13114
refl 13110
law 13116
subst 13113 13109 12938 13115 13117
addS 12938 0
law 13119
subst 12957 13110 13107 13118 13120
refl 12948
law 13122
subst 13108 12948 13107 13121 13123
= 12945 193
= 12944 1
+ 1 12923
+ 1 13127
+ 51 13128
* 216 13129
+ 5 470
+ 5 13131
+ 51 13132
* 9679 13133
= 13134 1
+ 1 12933
+ 13129 13136
+ 5 12950
+ 13133 13138
= 13139 1
+ 13128 13136
+ 51 13141
+ 13132 13138
+ 51 13143
= 13144 216
= 13143 1
+ 13127 13136
+ 1 13147
+ 13131 13138
+ 5 13149
= 13150 8
= 13149 1
+ 12923 13136
+ 1 13153
+ 470 13138
+ 5 13155
= 13156 8
+ 470 8
+ 5 12994
= 13158 13159
spec 13001 1 13002
spec 13160 12933 13161
refl 13154
law 13163
subst 13157 13153 12935 13162 13164
+ 13131 1
= 13166 13159
spec 22 12923 9461
spec 13167 13136 13168
subst 13152 13154 12936 13165 13169
refl 13148
law 13171
subst 13151 13147 12936 13170 13172
+ 13132 1
+ 5 13166
= 13174 13175
spec 22 13127 9461
spec 13176 13136 13177
subst 13146 13148 12937 13173 13178
refl 13142
law 13180
subst 13145 13141 12937 13179 13181
+ 13133 1
+ 51 13174
= 13183 13184
spec 11562 13128 11563
spec 13185 13136 13186
subst 13140 13142 12938 13182 13187
* 51 13129
* 1 13129
+ 13189 13190
* 51 13133
* 5 13133
+ 13192 13193
= 13194 1
+ 13129 13190
+ 13133 13193
= 13197 13183
= 13193 1
* 1 13128
+ 52 13200
* 5 13132
+ 9511 13202
= 13203 1
+ 1 13200
+ 5 13202
= 13206 8
= 13202 1
* 1 13127
+ 12923 13209
* 5 13131
+ 470 13211
= 13212 12994
* 5 8
+ 470 59
= 13214 13215
spec 73 1 9565
spec 13216 12923 13217
refl 13210
law 13219
subst 13213 13209 12932 13218 13220
spec 13216 13127 13217
subst 13208 13210 12933 13221 13222
refl 13205
law 13224
subst 13207 13200 12933 13223 13225
+ 1 13202
= 13203 13227
refl 13201
law 13229
subst 13228 52 1 9573 13230
subst 13204 13205 13136 13226 13231
spec 9580 13128 9581
subst 13199 13201 13136 13232 13233
refl 13196
law 13235
subst 13198 13190 13136 13234 13236
+ 1 13193
= 13194 13238
= 13192 1
* 51 13128
+ 11687 13241
* 51 13132
+ 11687 13243
= 13244 1
+ 51 13241
+ 51 13243
= 13247 216
= 13243 1
* 51 13127
+ 55 13250
* 51 13131
+ 217 13252
= 13253 1
+ 1 13250
+ 5 13252
= 13256 8
= 13252 1
* 51 12923
+ 55 13259
* 51 470
+ 217 13261
= 13262 1
+ 1 13259
+ 5 13261
= 13265 8
spec 56 12923 1488
refl 13264
law 13268
subst 13266 13259 12923 13267 13269
+ 1 13261
= 13262 13271
refl 13260
law 13273
subst 13272 55 1 10081 13274
subst 13263 13264 13127 13270 13275
spec 10981 1 10982
spec 10980 12923 13277
subst 13258 13260 13127 13276 13278
refl 13255
law 13280
subst 13257 13250 13127 13279 13281
+ 1 13252
= 13253 13283
refl 13251
law 13285
subst 13284 55 1 10081 13286
subst 13254 13255 13128 13282 13287
spec 10980 13127 13277
subst 13249 13251 13128 13288 13289
refl 13246
law 13291
subst 13248 13241 13128 13290 13292
+ 1 13243
= 13244 13294
refl 13242
law 13296
subst 13295 11687 51 11702 13297
subst 13245 13246 13129 13293 13298
spec 11709 13128 11710
subst 13240 13242 13129 13299 13300
refl 13191
law 13302
subst 13239 13189 13129 13301 13303
subst 13195 13196 13137 13237 13304
spec 9683 1 9684
spec 9682 13129 13306
subst 13135 13191 13137 13305 13307
subst 13135 13137 12938 13188 13308
* 216 12940
* 9679 12943
= 13311 9680
= 12943 1
* 216 216
* 9679 9679
= 13315 1
+ 216 13127
spec 11561 13127 12155
* 1 216
+ 11707 13319
* 51 9679
* 5 9679
+ 13321 13322
= 13323 1
+ 216 13319
+ 9679 13322
= 13326 11560
= 13322 1
+ 52 12923
+ 9511 470
+ 1 470
= 13330 13331
refl 13329
law 13333
subst 13332 52 1 9573 13334
spec 9580 1 9581
subst 13328 13329 13127 13335 13336
refl 13325
law 13338
subst 13327 13319 13127 13337 13339
+ 1 13322
= 13323 13341
= 13321 1
+ 11687 217
= 13344 1
+ 51 55
+ 51 217
= 13347 216
refl 13346
law 13349
subst 13348 55 1 10081 13350
+ 1 217
= 13344 13352
refl 11708
law 13354
subst 13353 11687 51 11702 13355
subst 13345 13346 216 13351 13356
spec 11709 1 11710
subst 13343 11708 216 13357 13358
refl 13320
law 13360
subst 13342 11707 216 13359 13361
subst 13324 13325 13317 13340 13362
spec 9682 216 13306
subst 13316 13320 13317 13363 13364
subst 13316 13317 13129 13318 13365
* 216 193
* 9679 6
= 13368 9680
refl 13367
law 13370
subst 13369 193 216 12178 13371
* 1 6
= 12943 13373
refl 12940
law 13375
subst 13374 193 216 12178 13376
subst 13313 13367 13314 13372 13377
subst 13313 13314 13129 13366 13378
refl 13310
law 13380
subst 13312 12940 13129 13379 13381
* 1 12943
= 12944 13383
refl 12941
law 13385
subst 13384 193 216 12178 13386
subst 13126 13310 13130 13382 13387
subst 13126 13130 12938 13309 13388
refl 12942
law 13390
subst 13125 12941 12938 13389 13391
subst 12947 13107 12948 13124 13392
subst 12947 12948 12939 13106 13393
subst 12946 12942 12939 13394 13391
+ 51 216
+ 51 13127
* 13396 13397
+ 51 9679
+ 51 13131
* 13399 13400
= 13401 1
+ 1 13136
+ 51 13403
+ 13397 13404
+ 5 13138
+ 51 13406
+ 13400 13407
= 13408 1
+ 13127 13404
+ 51 13410
+ 13131 13407
+ 51 13412
= 13413 216
= 13412 1
+ 12923 13404
+ 1 13416
+ 470 13407
+ 5 13418
= 13419 8
= 13418 1
+ 12923 13403
+ 51 13422
+ 470 13406
+ 51 13424
= 13425 216
= 13424 1
spec 13160 13136 13161
subst 13427 13154 12936 13165 13428
refl 13423
law 13430
subst 13426 13422 12936 13429 13431
spec 12996 13403 13003
subst 13421 13423 12964 13432 13433
refl 13417
law 13435
subst 13420 13416 12964 13434 13436
spec 13167 13404 13168
subst 13415 13417 12965 13437 13438
subst 13415 12965 12938 12966 13439
refl 13411
law 13441
subst 13414 13410 12938 13440 13442
+ 13400 1
+ 51 13166
= 13444 13445
spec 11562 13127 11563
spec 13446 13404 13447
subst 13409 13411 12939 13443 13448
* 51 13397
* 216 13397
+ 13450 13451
* 51 13400
* 9679 13400
+ 13453 13454
= 13455 1
+ 13397 13451
+ 13400 13454
= 13458 13444
= 13454 1
+ 1 12932
+ 13397 13461
+ 5 12949
+ 13400 13463
= 13464 1
+ 13127 13461
+ 51 13466
+ 13131 13463
+ 51 13468
= 13469 216
= 13468 1
+ 12923 13461
+ 1 13472
+ 470 13463
+ 5 13474
= 13475 8
spec 13160 12932 13161
refl 13473
law 13478
subst 13476 13472 13136 13477 13479
spec 13167 13461 13168
subst 13471 13473 13403 13480 13481
refl 13467
law 13483
subst 13470 13466 13403 13482 13484
spec 13446 13461 13447
subst 13465 13467 13404 13485 13486
* 1 13397
+ 13450 13488
* 5 13400
+ 13453 13490
= 13491 1
+ 13397 13488
+ 13400 13490
= 13494 13444
= 13490 1
+ 52 13209
+ 9511 13211
= 13498 1
+ 1 13209
+ 5 13211
= 13501 8
refl 13500
law 13503
subst 13502 13209 12932 13218 13504
+ 1 13211
= 13498 13506
refl 13497
law 13508
subst 13507 52 1 9573 13509
subst 13499 13500 13461 13505 13510
spec 9580 13127 9581
subst 13496 13497 13461 13511 13512
refl 13493
law 13514
subst 13495 13488 13461 13513 13515
+ 1 13490
= 13491 13517
= 13453 1
+ 11687 13250
+ 11687 13252
= 13521 1
+ 51 13250
+ 51 13252
= 13524 216
refl 13523
law 13526
subst 13525 13250 13127 13279 13527
= 13521 13283
refl 13520
law 13530
subst 13529 11687 51 11702 13531
subst 13522 13523 13397 13528 13532
spec 11709 13127 11710
subst 13519 13520 13397 13533 13534
refl 13489
law 13536
subst 13518 13450 13397 13535 13537
subst 13492 13493 13462 13516 13538
spec 9682 13397 13306
subst 13460 13489 13462 13539 13540
subst 13460 13462 13404 13487 13541
refl 13457
law 13543
subst 13459 13451 13404 13542 13544
+ 1 13454
= 13455 13546
refl 13452
law 13548
subst 13547 13450 13397 13535 13549
subst 13456 13457 13405 13545 13550
* 13399 1
+ 55 9680
= 13552 13553
spec 9683 216 9684
spec 13554 13397 13555
subst 13402 13452 13405 13551 13556
subst 13402 13405 12939 13449 13557
* 193 1
s 13559
* 13396 13560
* 13399 12929
= 13562 13552
= 12929 1
+ 13127 51
+ 13131 51
= 13566 1
+ 51 12923
+ 1 13568
spec 11013 12923 11015
+ 12923 51
+ 1 13571
+ 470 51
+ 5 13573
= 13574 8
= 12994 13331
spec 15 12923 1488
spec 13576 51 13577
refl 13572
law 13579
subst 13575 13571 13568 13578 13580
spec 13167 51 13168
subst 13567 13572 13569 13581 13582
subst 13567 13569 13397 13570 13583
s 13127
= 1 13566
+ 13127 0
s 13587
+ 13131 0
s 13589
= 13590 193
add0 13127
law 13592
refl 13588
law 13594
subst 13591 13587 13127 13593 13595
addS 13127 0
law 13597
subst 13567 13588 13585 13596 13598
refl 13565
law 13600
subst 13586 13565 13585 13599 13601
= 12929 193
= 12928 1
* 216 1
* 9679 5
= 13606 1
+ 55 12923
+ 217 470
= 13609 13331
refl 13608
law 13611
subst 13610 55 1 10081 13612
spec 9682 1 13306
subst 13607 13608 13127 13613 13614
= 12928 64
refl 13559
law 13617
subst 13616 193 216 12178 13618
subst 13604 13605 13127 13615 13619
refl 13560
law 13621
subst 13603 13559 13127 13620 13622
subst 13564 13585 13565 13602 13623
subst 13564 13565 13397 13584 13624
refl 13561
law 13626
subst 13563 13560 13397 13625 13627
* 1 12929
= 12930 13629
s 193
= 2054 1
+ 216 51
+ 9679 51
= 13634 1
+ 51 12159
+ 51 12127
= 13637 216
refl 13636
law 13639
subst 13638 12159 216 12161 13640
spec 11561 51 12155
subst 13635 13636 13396 13641 13642
s 216
= 1 13634
+ 216 0
s 13646
+ 9679 0
s 13648
= 13649 193
add0 216
law 13651
refl 13647
law 13653
subst 13650 13646 216 13652 13654
addS 216 0
law 13656
subst 13635 13647 13644 13655 13657
refl 13633
law 13659
subst 13645 13633 13644 13658 13660
= 2054 193
refl 13631
law 13663
subst 13662 193 216 12178 13664
subst 13632 13644 13633 13661 13665
subst 13632 13633 13396 13643 13666
* 13631 13560
refl 13668
law 13669
subst 13630 13631 13396 13667 13670
subst 12931 13561 13398 13628 13671
subst 12931 13398 12939 13558 13672
subst 12931 12939 12942 13395 13673
subst 12926 193 5 12927 13674
mp 12919 12920 13675
intro 13676
mp 12916 1488 13677
intro 13678
gen 13679
mp 196 12909 13680
intro 13681
dne 13682
intro 13683
gen 13684
mp 478 12907 13685
intro 13686
spec 198 1 1488
mp 414 1500 1488
subst 1505 1 0 1488 1548
mp 1489 13689 13690
intro 13691
mp 192 13688 13692
intro 13693
gen 13694
mp 469 13687 13695
intro 13696
= 8 249
imp 13698 89
all 13699
imp 13700 89
imp 13701 453
imp 414 13702
all 13703
imp 13704 457
imp 13705 89
imp 13706 89
imp 414 13707
imp 13708 89
imp 13709 89
all 13710
imp 13711 89
imp 465 13712
all 13713
= 8 0
imp 13715 89
all 13716
imp 13717 89
imp 13718 453
imp 414 13719
all 13720
imp 13721 200
imp 13722 89
imp 13723 89
imp 414 13724
imp 13725 89
imp 13726 89
all 13727
imp 13728 89
ind 465
= 59 168
imp 13731 89
all 13732
imp 13733 89
imp 13718 13734
imp 414 13735
all 13736
imp 102 89
imp 13737 13738
imp 13739 89
imp 13740 89
imp 329 13741
imp 13742 89
spec 13727 193 1488
mp 329 1488 12092
= 216 0
imp 13746 89
all 13747
imp 13748 89
spec 181 0 1488
spec 1683 0 1686
mp 414 13751 1488
mp 13718 13752 1488
mp 13749 13750 13753
intro 13754
dne 13755
intro 13756
intro 13757
gen 13758
mp 13737 1488 13759
mp 102 13760 8080
intro 13761
mp 13740 13745 13762
intro 13763
mp 13743 13744 13764
intro 13765
mp 13729 13730 13766
= 8 676
imp 13768 89
all 13769
imp 13770 89
imp 13771 453
imp 414 13772
all 13773
imp 750 89
imp 13774 13775
imp 13776 89
imp 13777 89
imp 414 13778
imp 13779 89
imp 13780 89
all 13781
imp 13782 89
* 5 168
= 216 13784
imp 13785 89
all 13786
imp 13787 89
* 17 249
= 59 13789
imp 13790 89
all 13791
imp 13792 89
imp 13701 13793
imp 414 13794
all 13795
= 113 13784
imp 13797 89
all 13798
imp 13799 89
imp 13800 89
imp 13796 13801
imp 13802 89
imp 13803 89
imp 13788 13804
imp 13805 89
spec 13781 13373 1488
= 216 168
imp 13808 89
all 13809
imp 13810 89
spec 421 1 1488
spec 420 6 13812
mp 414 13813 1488
spec 329 5 1488
mp 13811 13814 13815
mp 13788 1488 13816
= 1 168
imp 13818 89
= 70 112
imp 13820 89
all 13821
imp 13822 89
= 70 148
imp 13824 89
all 13825
imp 13826 89
imp 13823 13827
spec 434 1 1488
spec 433 5 13829
spec 13828 168 13830
imp 494 546
imp 414 13832
spec 13833 1 1488
mp 414 13834 1488
spec 436 17 11394
spec 209 168 8818
mp 13701 13837 1488
mp 13819 13838 1488
mp 357 13836 13839
mp 449 13835 13840
mp 453 13831 13841
mp 13793 1488 13842
intro 13843
= 64 13784
spec 13791 5 1488
= 11515 13789
subst 1505 1 168 1488 1548
* 1 249
= 358 13849
spec 66 168 1488
spec 13850 5 13851
subst 13847 168 1 13848 13852
mp 13845 13846 13853
intro 13854
mp 13793 1488 13855
intro 13856
mp 13819 13844 13857
intro 13858
dne 13859
intro 13860
intro 13861
gen 13862
mp 13796 1488 13863
= 8 13784
imp 13865 89
all 13866
imp 13867 89
spec 7177 1 7178
spec 8983 13373 13869
mp 121 13870 1488
spec 444 1 1488
spec 443 6 13872
mp 13811 13873 13815
mp 13868 13871 13874
mp 13800 13864 13875
intro 13876
mp 13803 13817 13877
intro 13878
mp 13806 13807 13879
intro 13880
intro 13881
mp 121 1488 1488
intro 13883
intro 13884
mp 458 1488 13885
intro 13886
dne 13887
mp 121 13882 13888
intro 13889
mp 456 1488 1488
intro 13891
intro 13892
mp 458 1488 13893
intro 13894
dne 13895
mp 456 13890 13896
intro 13897
mp 459 1488 1488
intro 13899
intro 13900
mp 461 1488 13901
intro 13902
dne 13903
mp 459 13898 13904
intro 13905
mp 461 1488 7340
intro 13907
dne 13908
mp 414 13906 13909
intro 13910
mp 462 13911 1488
mp 13783 1488 13912
intro 13913
gen 13914
mp 464 1488 13915
intro 13916
dne 13917
intro 13918
gen 13919
mp 13714 13767 13920
gen 13921
mp 467 13697 13922
intro 13923
+ 9514 1
= 13925 69
imp 13926 89
all 13927
imp 13928 89
= 25 9514
imp 13930 89
all 13931
imp 13932 89
= 113 10365
imp 13934 89
all 13935
imp 13936 89
+ 10365 1
= 13938 5
imp 13939 89
all 13940
imp 13941 89
imp 13942 121
imp 13937 13943
spec 8984 9511 8985
spec 13944 59 13945
= 5 9511
spec 8825 9511 8826
= 1 9514
refl 9511
law 13950
subst 13949 9511 5 9537 13951
mp 13947 13948 13952
mp 13933 13946 13953
= 13938 148
imp 13955 89
all 13956
imp 13957 89
imp 414 13958
imp 11203 13959
= 147 10376
imp 13961 89
all 13962
imp 13963 89
imp 108 13964
imp 9033 13965
all 13966
= 6907 112
imp 13968 89
all 13969
imp 13970 89
* 262 17
+ 13972 1
= 13973 148
imp 13974 89
all 13975
imp 13976 89
imp 108 13977
imp 13971 13978
all 13979
all 13980
spec 157 5 1488
spec 13981 5 13982
spec 13967 51 13983
spec 13960 1 13984
mp 7375 13985 7377
mp 414 13986 1488
mp 13929 13954 13987
intro 13988
gen 13989
gen 13990
mp 445 13924 13991
intro 13992
+ 12129 1
= 13994 12127
imp 13995 89
all 13996
imp 13997 89
= 10243 18
imp 13999 89
all 14000
imp 14001 89
imp 14002 8981
all 14003
spec 166 5 1488
spec 14004 1 14005
spec 164 51 14006
= 169 12127
imp 14008 89
all 14009
imp 14010 89
= 13994 168
imp 14012 89
all 14013
imp 14014 89
+ 10528 1
= 14016 249
imp 14017 89
all 14018
imp 14019 89
= 14016 5
imp 14021 89
all 14022
imp 14023 89
imp 7440 14024
imp 14020 14025
+ 9692 1
= 14027 17
imp 14028 89
all 14029
imp 14030 89
= 14027 5
imp 14032 89
all 14033
imp 14034 89
imp 108 14035
imp 14031 14036
all 14037
spec 125 12127 1488
spec 14038 6 14039
spec 14026 12159 14040
= 12127 6
imp 12131 14024
spec 110 12127 1488
spec 14043 6 14044
refl 6
law 14046
subst 13818 6 9679 12148 14047
subst 12131 9679 6 14048 12128
mp 14042 14045 14049
mp 14015 14041 14050
= 7 12127
imp 14052 89
all 14053
imp 14054 89
= 780 168
imp 14056 89
all 14057
imp 14058 89
imp 186 7440
imp 14059 14060
spec 7449 193 7450
spec 14061 12159 14062
mp 173 14063 1488
= 193 12159
imp 12158 186
spec 110 193 1488
spec 14066 12159 14067
subst 12162 12159 216 12161 12176
subst 12158 216 12159 14069 12178
mp 14065 14068 14070
mp 14055 14064 14071
mp 14011 14051 14072
mp 13998 14007 14073
intro 14074
gen 14075
gen 14076
mp 438 13993 14077
intro 14078
= 10022 479
imp 14080 89
all 14081
imp 14082 89
* 112 64
= 14084 69
spec 14081 64 1488
* 127 10175
= 14087 1
* 423 5
* 10376 17
= 14090 11515
refl 14089
law 14092
subst 14091 423 17 1488 14093
= 1 14090
spec 10885 1 10886
spec 10411 5 14096
subst 14095 14089 14084 14097 14093
subst 14088 14089 69 14094 14098
mp 14085 14086 14099
intro 14100
mp 14083 1488 14101
intro 14102
gen 14103
mp 426 1488 14104
intro 14105
dne 14106
intro 14107
gen 14108
gen 14109
gen 14110
mp 435 14079 14111
intro 14112
+ 11687 1
= 14114 69
imp 14115 89
all 14116
imp 14117 89
= 216 11687
imp 14119 89
all 14120
imp 14121 89
= 14114 5
imp 14123 89
all 14124
imp 14125 89
imp 14126 414
imp 14122 14127
spec 1684 11687 1685
spec 14128 59 14129
= 51 11687
= 51 1
imp 14132 414
spec 110 51 1488
spec 14133 11687 14134
= 1 11687
refl 11687
law 14137
subst 14136 11687 51 11702 14138
mp 14131 14135 14139
mp 14122 14130 14140
= 14114 148
imp 14142 89
all 14143
imp 14144 89
imp 414 14145
imp 608 14146
= 9052 10376
imp 14148 89
all 14149
imp 14150 89
imp 108 14151
imp 490 14152
all 14153
spec 9067 5 9068
spec 14154 51 14155
spec 14147 1 14156
mp 410 14157 1488
mp 414 14158 1488
mp 14118 14141 14159
intro 14160
intro 14161
gen 14162
gen 14163
mp 422 14113 14164
intro 14165
imp 386 89
all 14167
= 8098 17
imp 14169 89
all 14170
imp 14171 89
imp 14172 89
imp 731 14173
imp 14174 89
imp 14175 89
all 14176
imp 14177 89
* 193 5
spec 370 14179 1488
spec 14178 17 14180
imp 739 89
all 14182
imp 14183 89
spec 14182 1 1488
imp 8105 739
* 511 1
+ 14187 5
= 14188 627
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 7036 14193
imp 14194 89
imp 14195 7415
all 14196
= 379 634
imp 14198 89
all 14199
imp 14200 89
imp 14201 89
imp 377 14202
imp 14203 89
= 634 388
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
imp 377 14209
imp 14210 89
imp 14204 14211
all 14212
all 14213
spec 399 112 1488
spec 14214 17 14215
spec 14197 5 14216
spec 14186 1 14217
mp 386 14218 1488
mp 395 14185 14219
intro 14220
mp 14184 1488 14221
intro 14222
gen 14223
mp 14168 14181 14224
intro 14225
dne 14226
gen 14227
gen 14228
gen 14229
mp 406 14166 14230
intro 14231
mp 385 1488 8232
intro 14233
dne 14234
mp 377 1488 14235
mp 383 1488 1488
intro 14237
intro 14238
mp 385 1488 14239
intro 14240
dne 14241
spec 266 1 1488
= 1 8245
subst 14244 379 127 1488 8253
subst 4198 379 388 8254 14245
mp 389 14243 14246
intro 14247
mp 268 1488 14248
intro 14249
gen 14250
mp 382 14242 14251
intro 14252
dne 14253
mp 392 14236 14254
intro 14255
intro 14256
gen 14257
gen 14258
gen 14259
gen 14260
mp 400 14232 14261
intro 14262
= 359 168
imp 14264 89
all 14265
imp 14266 89
imp 14267 89
imp 357 14268
imp 14269 89
imp 14270 89
all 14271
imp 14272 89
imp 369 14273
all 14274
= 7 168
imp 14276 89
all 14277
imp 14278 89
+ 12910 5
= 14280 0
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 14279 14285
imp 14286 89
imp 14287 89
all 14288
imp 14289 89
ind 369
+ 58 0
= 14292 0
imp 14293 89
all 14294
imp 14295 89
imp 14296 89
imp 329 14297
imp 14298 89
spec 14288 0 1488
* 193 0
+ 14301 0
= 14302 0
spec 14294 0 1488
* 6 0
+ 14305 0
= 14306 1
mul0 193
law 14308
add0 14301
law 14310
subst 14307 14301 0 14309 14311
mp 14303 14304 14312
intro 14313
mp 14296 13745 14314
intro 14315
mp 14299 14300 14316
intro 14317
mp 14290 14291 14318
+ 686 5
= 14320 249
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 11181 14325
imp 14326 89
imp 14327 89
all 14328
imp 14329 89
mp 363 1488 1488
intro 14331
intro 14332
mp 365 1488 14333
intro 14334
dne 14335
+ 8289 5
= 14337 676
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 11272 14342
imp 14343 89
imp 14344 89
all 14345
imp 14346 89
= 6 249
imp 14348 89
+ 3977 1
= 14350 676
imp 14351 89
all 14352
imp 14353 89
+ 686 168
= 14355 249
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 14354 14360
imp 14361 89
spec 14345 6 1488
imp 12126 89
= 251 5
imp 14365 89
all 14366
imp 14367 89
imp 14364 14368
imp 7440 14369
spec 210 6 1488
spec 14370 249 14371
mp 7383 14372 1488
mp 14349 14373 1488
mp 14354 1488 14374
+ 358 6
= 14376 168
spec 14357 1 1488
+ 683 168
= 14379 1
s 359
s 8275
= 14382 193
refl 14381
law 14384
subst 14383 359 17 1488 14385
addS 358 5
law 14387
subst 14380 14381 168 14386 14388
mp 14377 14378 14389
intro 14390
mp 14359 14375 14391
intro 14392
mp 14362 14363 14393
intro 14394
mp 14347 1488 14395
intro 14396
+ 686 0
= 14398 249
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 9041 14403
imp 14404 89
spec 14345 0 1488
spec 329 112 1488
mp 9041 1488 14407
* 249 193
+ 14409 0
= 14410 168
spec 14400 193 1488
+ 8711 0
= 14413 1
+ 358 249
= 8556 1
+ 64 1
+ 64 168
= 14417 14418
= 1 676
subst 13818 6 249 1488 14047
refl 249
law 14422
subst 14420 249 6 14421 14423
+ 58 6
refl 14425
law 14426
subst 14419 6 249 14424 14427
subst 14416 14376 168 14389 14428
mulS 249 1
law 14430
add0 14409
law 14432
subst 14414 14409 14415 14431 14433
subst 14414 14415 168 14429 14434
mp 14411 14412 14435
intro 14436
mp 14402 14408 14437
intro 14438
mp 14405 14406 14439
intro 14440
mp 14347 1488 14441
intro 14442
mp 14349 14397 14443
intro 14444
dne 14445
mp 14347 1488 14446
intro 14447
gen 14448
mp 362 14336 14449
intro 14450
dne 14451
intro 14452
mp 365 1488 8447
intro 14454
dne 14455
mp 357 14453 14456
mp 14330 1488 14457
intro 14458
gen 14459
mp 368 1488 14460
intro 14461
dne 14462
intro 14463
gen 14464
mp 14275 14319 14465
gen 14466
mp 371 14263 14467
intro 14468
s 232
s 14470
= 14471 224
imp 14472 89
all 14473
imp 14474 89
imp 14475 89
imp 222 14476
imp 14477 89
= 14471 241
imp 14479 89
all 14480
imp 14481 89
imp 14482 89
imp 239 14483
imp 14484 89
= 14471 264
imp 14486 89
all 14487
imp 14488 89
imp 14489 89
imp 261 14490
imp 14491 89
= 14471 279
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 277 14497
imp 14498 89
= 14471 297
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 295 14504
imp 14505 89
imp 14499 14506
imp 14492 14507
imp 334 14508
all 14509
all 14510
all 14511
imp 14485 89
imp 14512 14513
imp 14514 89
imp 14515 89
imp 14485 14516
imp 14517 89
imp 14518 89
imp 14478 14519
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
spec 351 14471 1488
s 11687
= 216 14526
imp 14527 89
all 14528
imp 14529 89
* 1 14526
+ 14531 0
= 14471 14532
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 14530 14537
imp 14538 89
* 232 51
s 14540
= 233 14541
imp 14542 89
all 14543
imp 14544 89
* 1 14541
+ 14546 51
= 14471 14547
imp 14548 89
all 14549
imp 14550 89
imp 14551 89
imp 14545 14552
imp 14553 89
* 249 51
s 14555
= 169 14556
imp 14557 89
all 14558
imp 14559 89
* 1 14556
+ 14561 17
= 14471 14562
imp 14563 89
all 14564
imp 14565 89
imp 14566 89
imp 14560 14567
imp 14568 89
* 250 51
s 14570
= 7 14571
imp 14572 89
all 14573
imp 14574 89
* 1 14571
+ 14576 5
= 14471 14577
imp 14578 89
all 14579
imp 14580 89
imp 14581 89
imp 14575 14582
imp 14583 89
* 289 51
s 14585
= 288 14586
imp 14587 89
all 14588
imp 14589 89
* 1 14586
+ 14591 18
= 14471 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14590 14597
imp 14598 89
imp 14584 14599
imp 14569 14600
imp 334 14601
all 14602
all 14603
all 14604
imp 14554 89
imp 14605 14606
imp 14607 89
imp 14608 89
imp 14554 14609
imp 14610 89
imp 14611 89
imp 14539 14612
imp 14613 89
spec 14522 51 1488
+ 51 51
= 14616 14526
spec 14528 51 1488
= 1 14526
= 14526 1
= 1 14616
= 14616 1
+ 51 0
s 14623
= 14624 193
add0 51
law 14626
refl 14624
law 14628
subst 14625 14623 51 14627 14629
addS 51 0
law 14631
subst 14622 14624 232 14630 14632
refl 14616
law 14634
subst 14621 14616 232 14633 14635
= 14526 193
refl 14526
law 14638
subst 14637 11687 51 11702 14639
subst 14620 232 14616 14636 14640
subst 14619 14526 14616 14641 14639
mp 14617 14618 14642
intro 14643
mp 14530 1488 14644
* 232 14526
+ 14646 0
= 14471 14647
spec 14534 232 1488
= 14471 1
+ 51 14616
+ 51 14651
= 1 14647
= 14647 1
+ 14652 0
add0 14652
law 14656
= 14647 12164
= 14646 1
* 14616 14616
= 14660 1
+ 14616 14616
+ 14616 1
= 14663 13396
spec 11562 51 11563
spec 14664 14616 14665
* 51 14616
+ 14667 14667
= 14668 1
+ 14616 14667
= 14670 14663
= 14667 1
+ 11687 11687
= 14673 1
+ 51 11687
= 14675 216
refl 14675
law 14677
subst 14676 11687 51 11702 14678
+ 1 11687
= 14673 14680
refl 14673
law 14682
subst 14681 11687 51 11702 14683
subst 14674 14675 14616 14679 14684
spec 11709 51 11710
subst 14672 14673 14616 14685 14686
refl 14670
law 14688
subst 14671 14667 14616 14687 14689
+ 1 14667
= 14668 14691
refl 14668
law 14693
subst 14692 14667 14616 14687 14694
subst 14669 14670 14662 14690 14695
* 14616 1
+ 55 55
= 14697 14698
spec 9683 51 9684
spec 14699 14616 14700
subst 14661 14668 14662 14696 14701
subst 14661 14662 14652 14666 14702
* 14616 14526
= 14704 14697
refl 14704
law 14706
subst 14705 14526 14616 14641 14707
= 14646 14531
refl 14646
law 14710
subst 14709 232 14616 14636 14711
subst 14659 14704 14660 14708 14712
subst 14659 14660 14652 14703 14713
refl 14647
law 14715
subst 14658 14646 14652 14714 14716
subst 14654 14655 14652 14657 14717
subst 14653 14647 14652 14718 14716
+ 14651 51
= 14720 1
+ 14616 51
+ 51 14722
= 14723 216
spec 14664 51 14665
refl 14723
law 14726
subst 14724 14722 14651 14725 14727
+ 14651 1
+ 51 14663
= 14729 14730
spec 11562 14616 11563
spec 14731 51 14732
subst 14721 14723 14652 14728 14733
s 14651
= 1 14720
+ 14651 0
s 14737
= 14738 193
add0 14651
law 14740
refl 14738
law 14742
subst 14739 14737 14651 14741 14743
addS 14651 0
law 14745
subst 14721 14738 14735 14744 14746
refl 14720
law 14748
subst 14736 14720 14735 14747 14749
= 14471 193
= 14470 1
s 14616
= 1 14722
= 14722 1
+ 14616 0
s 14756
= 14757 193
add0 14616
law 14759
refl 14757
law 14761
subst 14758 14756 14616 14760 14762
addS 14616 0
law 14764
subst 14755 14757 14753 14763 14765
refl 14722
law 14767
subst 14754 14722 14753 14766 14768
= 14470 193
refl 14470
law 14771
subst 14770 232 14616 14636 14772
subst 14752 14753 14722 14769 14773
subst 14752 14722 14651 14725 14774
refl 14471
law 14776
subst 14751 14470 14651 14775 14777
subst 14650 14735 14720 14750 14778
subst 14650 14720 14652 14734 14779
subst 14650 14652 14647 14719 14780
mp 14648 14649 14781
intro 14782
mp 14536 14645 14783
intro 14784
mp 14539 1488 14785
+ 232 51
= 14787 14541
spec 14543 51 1488
= 14787 1
= 1 14541
= 14541 1
= 14541 193
= 14540 1
* 14616 51
= 14795 1
spec 14699 51 14700
subst 14796 14673 14616 14685 14797
= 14540 52
refl 14540
law 14800
subst 14799 232 14616 14636 14801
subst 14794 14795 14616 14798 14802
refl 14541
law 14804
subst 14793 14540 14616 14803 14805
subst 14792 14753 14722 14769 14806
subst 14792 14722 14651 14725 14807
subst 14791 14541 14651 14808 14805
= 14787 12159
refl 14787
law 14811
subst 14810 232 14616 14636 14812
subst 14790 14722 14651 14725 14813
subst 14790 14651 14541 14809 14814
mp 14788 14789 14815
intro 14816
mp 14545 1488 14817
* 51 14541
+ 14819 51
= 14471 14820
spec 14549 51 1488
= 1 14820
= 14820 1
= 14820 12159
= 14819 1
* 51 14651
= 14827 1
+ 11687 14667
= 14829 1
+ 51 14667
= 14831 216
refl 14831
law 14833
subst 14832 14667 14616 14687 14834
= 14829 14691
refl 14829
law 14837
subst 14836 11687 51 11702 14838
subst 14830 14831 14651 14835 14839
spec 11709 14616 11710
subst 14828 14829 14651 14840 14841
= 14819 55
refl 14819
law 14844
subst 14843 14541 14651 14808 14845
subst 14826 14827 14651 14842 14846
refl 14820
law 14848
subst 14825 14819 14651 14847 14849
subst 14824 14720 14652 14734 14850
subst 14823 14820 14652 14851 14849
subst 14650 14652 14820 14852 14780
mp 14821 14822 14853
intro 14854
mp 14551 14818 14855
intro 14856
mp 14554 1488 14857
= 251 249
imp 14859 89
all 14860
imp 14861 89
spec 181 168 1488
= 3779 51
imp 14864 89
all 14865
imp 14866 89
imp 414 3963
imp 14867 14868
spec 3976 51 3978
spec 14869 168 14870
mp 334 14871 1488
mp 9037 14872 9072
mp 14862 14863 14873
intro 14874
dne 14875
intro 14876
intro 14877
intro 14878
gen 14879
gen 14880
gen 14881
mp 14605 1488 14882
mp 14554 14883 14857
intro 14884
mp 14608 14858 14885
intro 14886
mp 14611 14786 14887
intro 14888
mp 14614 14615 14889
intro 14890
mp 14524 14525 14891
intro 14892
mp 353 14469 14893
intro 14894
imp 97 329
spec 175 0 1488
spec 14896 1 14897
mp 97 14898 1495
gen 14899
mp 330 14895 14900
intro 14901
imp 255 14508
all 14903
all 14904
all 14905
imp 14478 89
imp 14906 14907
imp 14908 89
imp 14909 89
imp 14485 14910
imp 14911 89
imp 14912 89
imp 14478 14913
imp 14914 89
imp 14915 89
all 14916
imp 14917 89
spec 323 14471 1488
imp 255 14601
all 14920
all 14921
all 14922
imp 14539 89
imp 14923 14924
imp 14925 89
imp 14926 89
imp 14554 14927
imp 14928 89
imp 14929 89
imp 14539 14930
imp 14931 89
spec 14916 51 1488
= 2 249
imp 14934 89
all 14935
imp 14936 89
= 3779 0
imp 14938 89
all 14939
imp 14940 89
imp 97 3963
imp 14941 14942
spec 3976 0 3978
spec 14943 168 14944
mp 255 14945 1488
spec 97 168 1488
mp 14937 14946 14947
mp 14862 14863 14948
intro 14949
dne 14950
intro 14951
intro 14952
intro 14953
gen 14954
gen 14955
gen 14956
mp 14923 1488 14957
mp 14539 14958 14785
intro 14959
mp 14926 14858 14960
intro 14961
mp 14929 14786 14962
intro 14963
mp 14932 14933 14964
intro 14965
mp 14918 14919 14966
intro 14967
mp 325 14902 14968
intro 14969
spec 7449 1 7450
spec 11158 5 14971
spec 7810 1 7811
mp 108 14973 1488
mp 187 14974 1488
mp 186 14972 14975
mp 204 14976 1488
mp 7431 7432 14977
intro 14978
dne 14979
intro 14980
intro 14981
gen 14982
gen 14983
mp 215 14970 14984
intro 14985
mp 192 13688 1488
= 677 112
imp 14988 89
all 14989
imp 14990 89
spec 14989 1 1488
+ 676 5
= 14993 1
= 1 133
refl 135
law 14996
subst 14995 135 17 1488 14997
subst 1834 17 135 14998 2062
= 14993 128
+ 51 1833
+ 112 193
+ 127 6
= 1 15003
= 15003 1
+ 112 216
+ 127 9679
= 15007 1
+ 51 113
+ 51 1831
= 15010 216
refl 15009
law 15012
subst 15011 113 1833 2067 15013
+ 127 216
+ 51 128
= 15015 15016
spec 9927 51 9928
spec 15017 1 15018
subst 15008 15009 15001 15014 15019
= 15003 128
refl 15002
law 15022
subst 15021 193 216 12178 15023
subst 15005 15006 15001 15020 15024
subst 15004 15002 15001 15025 15023
+ 10320 1
+ 9660 5
= 15028 1
+ 9660 1
= 15030 15016
spec 11562 112 11563
spec 15031 1 15032
subst 15029 15009 15001 15014 15033
= 14993 13
refl 780
law 15036
subst 15035 249 10320 10546 15037
subst 14994 15027 15001 15034 15038
subst 14994 15001 15002 15026 15039
subst 15000 193 5 12927 15040
subst 14994 135 17 14999 15041
mp 11153 14992 15042
intro 15043
mp 14991 1488 15044
intro 15045
gen 15046
mp 196 14987 15047
intro 15048
dne 15049
mp 11156 1488 15050
intro 15051
= 112 113
= 1 10532
refl 12134
law 15055
subst 15054 12134 17 12544 15056
subst 15053 0 1 13690 15057
subst 3345 25 5 1488 15058
mp 37 1488 15059
intro 15060
dne 15061
mp 11156 1488 15062
intro 15063
mp 192 15052 15064
intro 15065
dne 15066
mp 11156 1488 15067
intro 15068
gen 15069
mp 107 1488 15070
intro 15071
dne 15072
intro 15073
intro 15074
gen 15075
gen 15076
mp 211 14986 15077
intro 15078
imp 186 89
= 8 168
imp 15081 89
all 15082
imp 15083 89
imp 15080 15084
all 15085
imp 206 15086
all 15087
imp 97 89
imp 15089 13718
all 15090
ind 206
mp 97 1488 1495
intro 15093
dne 15094
intro 15095
gen 15096
mp 15091 15092 15097
= 25 249
imp 15099 89
all 15100
imp 15101 89
spec 175 1 1488
spec 174 17 15103
imp 13775 494
spec 15105 1 1488
imp 750 6140
spec 175 17 1488
spec 15107 1 15108
mp 121 15109 1488
subst 6060 193 5 12927 15110
mp 11156 1488 15111
intro 15112
mp 457 15106 15113
mp 449 15104 15114
subst 13771 193 5 12927 15115
mp 15102 1488 15116
intro 15117
gen 15118
mp 196 14987 15119
intro 15120
dne 15121
mp 15084 1488 15122
intro 15123
spec 97 6 1488
subst 13701 0 1 13690 15125
mp 15084 1488 15126
intro 15127
mp 192 15124 15128
intro 15129
dne 15130
intro 15131
gen 15132
intro 15133
gen 15134
mp 15088 15098 15135
mp 207 15079 15136
intro 15137
= 193 0
imp 15139 89
= 6 193
imp 15141 89
all 15142
imp 15143 89
imp 15140 15144
imp 198 15145
all 15146
= 0 0
imp 15148 89
= 0 193
imp 15150 89
all 15151
imp 15152 89
imp 15149 15153
ind 198
mp 15148 1488 1559
intro 15156
dne 15157
intro 15158
mp 15154 15155 15159
= 193 193
spec 15142 1 1488
refl 193
law 15163
mp 15161 15162 15164
intro 15165
intro 15166
intro 15167
gen 15168
mp 15147 15160 15169
mp 199 15138 15170
intro 15171
mp 186 14972 1488
spec 110 1 1488
spec 109 5 15174
subst 2085 5 1 1488 2117
mp 1505 15175 15176
mp 204 15173 15177
mp 7431 7432 15178
intro 15179
intro 15180
gen 15181
gen 15182
mp 190 15172 15183
intro 15184
nz 1
law 15186
+ 5 193
= 15188 12132
+ 1 6
= 15190 12164
= 6 0
imp 15191 15192
+ 1 168
= 15194 13
= 168 5
imp 15195 15196
all 15197
spec 46 193 1488
spec 15198 0 15199
spec 15193 5 15200
+ 17 6
= 15202 1
= 1 12134
refl 12132
law 15205
subst 15204 12132 5 12138 15206
subst 12110 5 12132 15207 1488
+ 17 9679
= 15209 1
+ 17 216
= 15211 12120
spec 9770 51 9771
spec 15212 1 15213
subst 15210 11012 12107 12118 15214
= 15202 25
refl 15188
law 15217
subst 15216 193 216 12178 15218
subst 15203 11011 12107 15215 15219
subst 15203 12107 7 12153 15220
subst 15203 7 12132 15208 15221
mp 15189 15201 15222
mp 15139 15187 15223
mp 89 1488 15224
intro 15225
gen 15226
mp 179 1488 15227
intro 15228
dne 15229
intro 15230
gen 15231
mp 182 15185 15232
intro 15233
spec 14057 1 1488
+ 249 5
= 15236 193
= 1 135
refl 25
law 15239
subst 15238 25 5 1488 15240
subst 2085 5 25 15241 2117
= 15236 1
+ 51 42
s 25
= 1 3814
= 3814 1
+ 42 51
+ 5 112
+ 15249 51
= 15250 1
+ 1 12111
spec 11013 17 11015
+ 1 12129
+ 5 10528
= 15255 8
refl 15254
law 15257
subst 15256 12129 12111 12539 15258
+ 15249 1
= 15260 9768
spec 22 17 9461
spec 15261 51 15262
subst 15251 15254 15252 15259 15263
subst 15251 15252 15244 15253 15264
s 42
= 1 15250
+ 42 0
s 15268
+ 15249 0
s 15270
= 15271 193
add0 42
law 15273
refl 15269
law 15275
subst 15272 15268 42 15274 15276
addS 42 0
law 15278
subst 15251 15269 15266 15277 15279
refl 15248
law 15281
subst 15267 15248 15266 15280 15282
= 3814 193
spec 7184 1 7185
refl 15245
law 15286
subst 15284 25 42 15285 15287
subst 15247 15266 15248 15283 15288
subst 15247 15248 15244 15265 15289
subst 15246 15245 15244 15290 15287
+ 10320 5
= 15292 1
+ 51 135
= 15294 216
refl 12120
law 15296
subst 15295 25 42 15285 15297
= 15027 15009
spec 11562 17 11563
spec 15299 1 15300
subst 15293 12120 15244 15298 15301
= 15236 13
refl 169
law 15304
subst 15303 168 12111 12554 15305
subst 15243 12119 15244 15302 15306
subst 15243 15244 15245 15291 15307
subst 15237 25 5 15242 15308
mp 170 15235 15309
intro 15310
mp 14059 1488 15311
intro 15312
gen 15313
mp 107 1488 15314
intro 15315
dne 15316
intro 15317
gen 15318
gen 15319
mp 176 15234 15320
intro 15321
+ 113 5
= 15323 18
= 10243 113
= 1831 112
imp 15325 15326
= 6856 8
= 6855 5
imp 15328 15329
all 15330
spec 40 113 1488
spec 15331 17 15332
spec 15327 5 15333
+ 1831 17
= 15335 1
+ 1 15249
+ 133 5
= 1 15338
= 15338 1
+ 17 127
+ 15341 5
= 15342 1
+ 5 1833
spec 32 112 9786
+ 17 1831
= 15346 25
refl 9768
law 15348
subst 15347 113 1833 2067 15349
+ 15341 1
+ 17 128
= 15351 15352
spec 9418 112 9419
spec 15353 1 15354
subst 15343 9768 15344 15350 15355
subst 15343 15344 15337 15345 15356
= 15338 13
spec 2065 5 2066
refl 159
law 15360
subst 15358 135 15249 15359 15361
subst 15340 15260 15337 15357 15362
subst 15339 159 15337 15363 15361
+ 1833 5
+ 1945 17
= 15366 1
+ 1 135
+ 5 133
= 15369 8
refl 15368
law 15371
subst 15370 135 15249 15359 15372
+ 1945 1
= 15374 9936
spec 22 112 9461
spec 15375 5 15376
subst 15367 15368 15337 15373 15377
= 15335 42
refl 15323
law 15380
subst 15379 113 1833 2067 15381
subst 15336 15365 15337 15378 15382
subst 15336 15337 159 15364 15383
subst 15336 159 18 1488 15384
mp 15324 15334 15385
mp 114 1830 15386
intro 15387
mp 132 1488 15388
intro 15389
gen 15390
mp 162 1488 15391
intro 15392
dne 15393
intro 15394
gen 15395
gen 15396
gen 15397
mp 167 15322 15398
intro 15399
* 262 112
+ 15401 1
= 15402 146
imp 15403 89
all 15404
imp 15405 89
* 627 127
+ 15407 1
= 15408 15401
imp 15409 89
all 15410
imp 15411 89
+ 10151 10022
+ 15401 15413
= 15414 146
spec 15410 15413 1488
+ 10176 64
+ 15407 15417
= 15418 10669
= 1 9301
refl 590
law 15421
subst 15420 590 127 1488 15422
subst 3045 127 590 15423 3047
* 9301 5
+ 10176 15425
+ 15407 15426
* 9301 1
= 15427 15428
= 1 1831
refl 113
law 15431
subst 15430 113 17 1488 15432
subst 1834 17 113 15433 2062
= 15427 1
+ 10151 10291
+ 9342 15436
+ 64 15437
* 590 113
* 9301 1831
= 1 15440
= 15440 1
+ 5 262
* 15443 1833
+ 17 627
* 15445 1945
= 15446 1
+ 64 10151
+ 9342 10291
+ 15448 15449
+ 10175 10176
* 127 627
+ 9361 15452
+ 15451 15453
= 15454 1
+ 10151 15449
+ 64 15456
+ 10176 15453
+ 10175 15458
= 15459 10194
+ 10176 9388
+ 9361 11547
= 15461 15462
spec 12598 9342 12599
spec 15463 10291 15464
refl 15457
law 15466
subst 15460 15456 15437 15465 15467
+ 15451 1
+ 10175 11547
= 15469 15470
spec 10311 10151 10312
spec 15471 15449 15472
subst 15455 15457 15438 15468 15473
* 5 1833
* 262 1833
+ 15475 15476
* 17 1945
* 627 1945
+ 15478 15479
= 15480 1
+ 15448 15476
+ 15451 15479
= 15483 15469
= 15479 1
+ 9676 15401
+ 9995 15407
= 15487 1
+ 9342 15401
+ 9361 15407
= 15490 9388
spec 10002 112 10003
refl 15489
law 15493
subst 15491 15401 10291 15492 15494
+ 1 15407
= 15487 15496
refl 15486
law 15498
subst 15497 9676 9342 10004 15499
subst 15488 15489 15449 15495 15500
* 627 8
+ 9995 10001
= 15502 15503
* 634 8
* 634 5
+ 15506 12742
= 15505 15507
all 15508
spec 74 262 1488
spec 15509 1 15510
spec 15504 112 15511
subst 15485 15486 15449 15501 15512
refl 15482
law 15514
subst 15484 15476 15449 15513 15515
+ 1 15479
= 15480 15517
= 15478 1
+ 59 10151
+ 69 10176
= 15521 12418
refl 15520
law 15523
subst 15522 59 64 11607 15524
spec 9528 1 9529
spec 72 112 15526
subst 15519 15520 15448 15525 15527
refl 15477
law 15529
subst 15518 15475 15448 15528 15530
subst 15481 15482 15450 15516 15531
* 15445 1
+ 70 10001
= 15533 15534
* 135 1
+ 423 59
= 15536 15537
all 15538
spec 80 5 1488
spec 15539 262 15540
spec 15535 1833 15541
subst 15447 15477 15450 15532 15542
subst 15447 15450 15438 15474 15543
* 15443 113
* 15445 1831
= 15546 15533
refl 15545
law 15548
subst 15547 113 1833 2067 15549
* 1 1831
= 15440 15551
spec 9622 5 9623
refl 15439
law 15554
subst 15552 590 15443 15553 15555
subst 15442 15545 15444 15550 15556
subst 15442 15444 15438 15544 15557
subst 15441 15439 15438 15558 15555
+ 9342 10151
+ 64 15560
+ 10291 15561
+ 9361 10176
+ 10175 15563
+ 15452 15564
= 15565 1
+ 10291 15560
+ 64 15567
+ 15452 15563
+ 10175 15569
= 15570 10194
= 15569 1
+ 10291 10151
+ 9342 15573
+ 15452 10176
+ 9361 15575
= 15576 9388
+ 15452 1
+ 1 15452
= 15578 15579
spec 15 10291 1488
spec 15580 10151 15581
refl 15574
law 15583
subst 15577 15573 15436 15582 15584
+ 15452 9388
+ 9361 15578
= 15586 15587
* 262 634
+ 15589 8
+ 15589 1
+ 5 15591
= 15590 15592
all 15593
spec 34 10291 1488
spec 15594 9342 15595
spec 15588 10151 15596
subst 15572 15574 15437 15585 15597
refl 15568
law 15599
subst 15571 15567 15437 15598 15600
+ 15452 10194
+ 10175 15578
= 15602 15603
spec 15594 64 15595
spec 15604 15560 15605
subst 15566 15568 15438 15601 15606
* 590 1
+ 10151 15608
+ 10291 15609
+ 15452 15426
= 15611 15578
= 15426 1
+ 64 9342
+ 10151 15614
+ 10175 9361
+ 10176 15616
= 15617 1
+ 10151 9342
+ 64 15619
+ 10176 9361
+ 10175 15621
= 15622 10194
spec 12419 9342 12420
refl 15620
law 15625
subst 15623 15619 15560 15624 15626
+ 10176 10194
= 15628 15470
spec 12598 64 12599
spec 15629 9342 15630
subst 15618 15620 15561 15627 15631
= 15426 11547
= 15425 1
* 15443 1
* 15445 5
= 15636 1
+ 59 9676
+ 69 9995
= 15639 1
+ 64 9676
+ 10175 9995
= 15642 10194
refl 15641
law 15644
subst 15643 9676 9342 10004 15645
= 15639 10008
refl 15638
law 15648
subst 15647 59 64 11607 15649
subst 15640 15641 15614 15646 15650
spec 15535 1 15541
subst 15637 15638 15614 15651 15652
= 15425 64
refl 15608
law 15655
subst 15654 590 15443 15553 15656
subst 15634 15635 15614 15653 15657
refl 15609
law 15659
subst 15633 15608 15614 15658 15660
subst 15613 15615 15561 15632 15661
refl 15610
law 15663
subst 15612 15609 15561 15662 15664
+ 1 15426
= 15427 15666
+ 15401 15609
refl 15668
law 15669
subst 15667 15401 10291 15492 15670
subst 15435 15610 15562 15665 15671
subst 15435 15562 15438 15607 15672
subst 15435 15438 15439 15559 15673
subst 15429 113 17 15434 15674
subst 15419 590 127 15424 15675
mp 15415 15416 15676
intro 15677
mp 15412 1488 15678
intro 15679
gen 15680
mp 116 1488 15681
intro 15682
dne 15683
mp 15406 1488 15684
intro 15685
gen 15686
mp 131 1488 15687
intro 15688
dne 15689
intro 15690
intro 15691
gen 15692
gen 15693
gen 15694
gen 15695
mp 158 15400 15696
intro 15697
+ 262 112
+ 15699 1
= 15700 133
imp 15701 89
all 15702
imp 15703 89
+ 627 127
+ 15705 1
= 15706 15699
imp 15707 89
all 15708
imp 15709 89
+ 15699 8
= 15711 133
spec 15708 8 1488
+ 15705 18
= 15714 1833
+ 9301 1
= 15714 15716
= 15714 1
+ 5 2597
+ 1 15719
+ 590 113
+ 9301 1831
= 1 15722
= 15722 1
+ 15443 1833
+ 15445 1945
= 15726 1
+ 1 2597
+ 5 15728
spec 32 2597 9786
+ 262 1833
+ 5 15731
+ 627 1945
+ 17 15733
= 15734 25
= 15733 1
+ 1 15699
+ 5 15705
= 15738 8
spec 9622 112 9623
refl 15737
law 15741
subst 15739 15699 2597 15740 15742
+ 627 8
+ 5 6919
= 15744 15745
+ 634 8
+ 5 6934
= 15747 15748
all 15749
spec 34 262 1488
spec 15750 1 15751
spec 15746 112 15752
subst 15736 15737 15728 15743 15753
refl 15732
law 15755
subst 15735 15731 15728 15754 15756
+ 15445 1
+ 17 6919
= 15758 15759
spec 9418 262 9419
spec 15760 1833 15761
subst 15727 15732 15729 15757 15762
subst 15727 15729 15720 15730 15763
+ 15443 113
+ 15445 1831
= 15766 15758
refl 15765
law 15768
subst 15767 113 1833 2067 15769
+ 1 1831
= 15722 15771
refl 15721
law 15773
subst 15772 590 15443 15553 15774
subst 15724 15765 15725 15770 15775
subst 15724 15725 15720 15764 15776
subst 15723 15721 15720 15777 15774
+ 2597 13
+ 127 627
+ 15780 6174
= 15781 1
+ 1 15443
+ 112 15783
+ 5 15445
+ 127 15785
= 15786 1
+ 112 15443
+ 1 15788
+ 127 15445
+ 5 15790
= 15791 8
+ 127 25
= 15793 15352
spec 9927 5 9928
spec 15794 262 15795
refl 15789
law 15797
subst 15792 15788 15719 15796 15798
spec 9937 15443 9938
subst 15787 15789 15720 15799 15800
+ 262 13
+ 112 15802
+ 627 6174
+ 127 15804
= 15805 128
= 15804 1
+ 1 590
+ 5 9301
= 15809 8
refl 15808
law 15811
subst 15810 590 15443 15553 15812
spec 15746 5 15752
subst 15807 15808 15783 15813 15814
refl 15803
law 15816
subst 15806 15802 15783 15815 15817
+ 15780 1
+ 127 6919
= 15819 15820
+ 590 1
= 15822 9924
all 15823
spec 23 112 1488
spec 15824 262 15825
spec 15821 13 15826
subst 15782 15803 15784 15818 15827
subst 15782 15784 15720 15801 15828
+ 2597 8
+ 15780 18
= 15831 15819
refl 15830
law 15833
subst 15832 8 13 9728 15834
+ 1 18
= 15714 15836
refl 15711
law 15838
subst 15837 15699 2597 15740 15839
subst 15718 15830 15779 15835 15840
subst 15718 15779 15720 15829 15841
subst 15718 15720 15721 15778 15842
subst 15717 113 17 15434 15843
subst 15715 590 127 15424 15844
mp 15712 15713 15845
intro 15846
mp 15710 1488 15847
intro 15848
gen 15849
mp 116 1488 15850
intro 15851
dne 15852
mp 15704 1488 15853
intro 15854
gen 15855
mp 131 1488 15856
intro 15857
dne 15858
intro 15859
intro 15860
gen 15861
gen 15862
gen 15863
gen 15864
mp 145 15698 15865
intro 15866
= 9935 17
spec 13969 8 1488
+ 262 18
= 15870 1
= 15870 13
= 1 6855
subst 15873 1831 112 1488 6995
subst 3050 112 1831 15874 3288
+ 1 1945
+ 6855 5
= 1 15877
= 15877 1
+ 7181 5
= 15880 1
+ 5 2064
spec 32 127 9786
+ 17 590
= 15884 25
spec 9693 1 9694
refl 9936
law 15887
subst 15885 128 2064 15886 15888
+ 7181 1
+ 17 6907
= 15890 15891
spec 9418 127 9419
spec 15892 1 15893
subst 15881 9936 15882 15889 15894
subst 15881 15882 15876 15883 15895
= 15877 13
spec 9693 5 9694
refl 10243
law 15899
subst 15897 1831 1945 15898 15900
subst 15879 15374 15876 15896 15901
subst 15878 10243 15876 15902 15900
+ 127 13
+ 262 6174
= 15905 1
+ 5 6855
= 15907 8
refl 15771
law 15909
subst 15908 1831 1945 15898 15910
all 15746
spec 34 127 1488
spec 15912 1 15913
spec 9926 5 15914
subst 15906 15771 15876 15911 15915
= 15870 6907
refl 9935
law 15918
subst 15917 8 13 9728 15919
subst 15871 15904 15876 15916 15920
subst 15871 15876 10243 15903 15921
subst 15872 1831 112 15875 15922
subst 15871 113 17 15434 15923
mp 15868 15869 15924
intro 15925
mp 13971 1488 15926
intro 15927
gen 15928
mp 116 1488 15929
intro 15930
dne 15931
mp 8981 1488 15932
intro 15933
gen 15934
mp 116 1488 15935
intro 15936
dne 15937
intro 15938
intro 15939
gen 15940
gen 15941
gen 15942
mp 126 15867 15943
intro 15944
= 12132 1
spec 106 0 1488
= 12134 1
subst 15948 5 1 1488 12138
mp 15946 15947 15949
intro 15950
intro 15951
gen 15952
gen 15953
mp 111 15945 15954
intro 15955
= 12159 193
spec 100 51 1488
= 1 6
subst 15959 193 216 12178 15164
subst 12163 216 193 15960 12161
mp 15957 15958 15961
intro 15962
gen 15963
mp 103 15956 15964
intro 15965
spec 95 1 1488
spec 3 1 1488
mp 3 15967 15968
intro 15969
gen 15970
mp 98 15966 15971
intro 15972
= 12164 1
spec 90 0 1488
mp 15974 15975 12168
intro 15976
gen 15977
mp 93 15973 15978
intro 15979
* 69 193
* 5 193
* 17 15982
= 15981 15983
imp 84 15984
all 15985
* 59 0
* 1 0
* 5 15988
= 15987 15989
ind 84
* 69 0
= 15992 1
* 5 0
* 17 0
= 15995 70
= 1 15994
mul0 1
law 15998
refl 15988
law 16000
subst 15997 15988 0 15999 16001
refl 15994
law 16003
subst 15996 0 15988 16002 16004
= 1 15995
mul0 5
law 16007
subst 16006 15994 0 16008 16004
subst 1489 15994 15989 16005 16009
mul0 59
law 16011
subst 15993 0 15989 16010 16012
mp 15990 15991 16013
* 479 6
= 16015 1
+ 82 69
* 479 5
+ 16018 479
= 16019 1
+ 83 69
+ 12849 479
= 16022 1
+ 59 5
* 17 16024
+ 69 17
* 112 16026
= 16027 423
* 17 6
= 1 16029
mulS 5 1
law 16031
refl 15982
law 16033
subst 16030 15982 16024 16032 16034
refl 16025
law 16036
subst 16028 16024 15982 16035 16037
= 1 16027
+ 69 1
* 112 16040
+ 12849 423
= 16041 16042
spec 10379 59 10380
spec 16043 5 16044
subst 16039 16025 16021 16045 16037
subst 16023 16025 15983 16038 16046
= 16019 11912
refl 16017
law 16049
subst 16048 82 83 1488 16050
subst 16020 16021 15983 16047 16051
mulS 69 1
law 16053
subst 16016 16017 15983 16052 16054
intro 16055
gen 16056
mp 15986 16014 16057
gen 16058
gen 16059
mp 87 15980 16060
intro 16061
* 3043 5
= 16063 1
* 1 18
* 5 3043
= 16066 1
+ 11515 64
+ 10151 10175
= 16069 1
+ 70 64
+ 148 10175
+ 148 1
= 16072 16073
spec 66 1 1488
spec 65 5 16075
refl 16071
law 16077
subst 16074 64 59 16076 16078
+ 1 10175
= 16069 16080
spec 65 17 16075
refl 16068
law 16083
subst 16081 11515 70 16082 16084
subst 16070 16071 77 16079 16085
* 5 113
+ 10151 59
= 16087 16088
spec 73 17 9565
spec 16089 5 16090
subst 16067 16068 77 16086 16091
* 3043 1
* 1 3043
= 16093 16094
spec 66 18 1488
spec 16095 1 16096
subst 16064 16065 77 16092 16097
gen 16098
gen 16099
gen 16100
mp 81 16062 16101
intro 16102
* 17 15188
* 17 193
+ 69 16105
= 16104 16106
imp 72 16107
all 16108
* 5 12164
+ 59 15994
= 16110 16111
ind 72
* 17 12132
= 16114 1
= 69 1
+ 59 0
+ 69 0
= 16118 16040
refl 16117
law 16120
subst 16119 0 15994 16009 16121
= 1 16118
add0 59
law 16124
subst 16123 16117 59 16125 16121
subst 16116 16117 16111 16122 16126
= 16114 70
refl 16110
law 16129
subst 16128 12164 1 12168 16130
subst 16115 59 16111 16127 16131
mp 16112 16113 16132
* 112 15202
= 16134 1
* 17 9
* 112 287
= 16137 1
+ 68 17
* 112 18
+ 16140 112
= 16141 1
+ 71 17
+ 479 148
+ 16144 112
= 16145 1
+ 70 17
+ 69 16147
+ 148 112
+ 479 16149
+ 479 1
= 16150 16151
* 112 6
= 1 16153
mulS 17 1
law 16155
refl 16105
law 16157
subst 16154 16105 16147 16156 16158
refl 16148
law 16160
subst 16152 16147 16105 16159 16161
+ 16144 1
+ 479 16073
= 16163 16164
+ 10146 5
+ 16166 1
+ 10146 8
= 16167 16168
all 16169
spec 23 69 1488
spec 16170 70 16171
spec 16165 17 16172
subst 16146 16148 16106 16162 16173
= 16141 1833
refl 16139
law 16176
subst 16175 68 71 1488 16177
subst 16142 16143 16106 16174 16178
mulS 17 8
law 16180
subst 16138 16139 16106 16179 16181
= 16134 423
addS 5 1
law 16184
refl 16104
law 16186
subst 16183 15188 9 16185 16187
subst 16135 16136 16106 16182 16188
intro 16189
gen 16190
mp 16109 16133 16191
gen 16192
gen 16193
mp 75 16103 16194
intro 16195
= 15982 14179
imp 65 16197
all 16198
= 15988 48
ind 65
= 15994 1
* 0 5
= 1 16203
spec 49 1 1488
refl 48
law 16206
subst 16204 48 0 16205 16207
subst 16202 0 48 16208 15999
mp 16200 16201 16209
= 16029 1
= 16026 1
+ 64 5
* 6 17
= 1 16214
spec 62 1 1488
spec 61 5 16216
refl 14179
law 16218
subst 16215 14179 16213 16217 16219
= 16026 42
refl 16024
law 16222
subst 16221 59 64 1488 16223
subst 16212 16213 14179 16220 16224
subst 16211 16024 14179 16225 16032
intro 16226
gen 16227
mp 16199 16210 16228
gen 16229
mp 67 16196 16230
intro 16231
* 6 193
+ 15982 193
= 16233 16234
imp 61 16235
all 16236
+ 15988 0
= 14301 16238
ind 61
= 14305 1
+ 15994 0
= 1 16242
add0 15988
law 16244
refl 16238
law 16246
subst 16243 16238 15988 16245 16247
subst 1489 15988 16238 16248 16002
subst 16241 0 16238 16249 14309
mp 16239 16240 16250
* 168 6
= 16252 1
+ 12383 168
= 16254 1
+ 60 6
+ 69 5
+ 16257 168
= 16258 1
+ 60 5
s 16260
+ 16257 17
s 16262
= 16263 1
+ 16024 1
s 16265
+ 16026 5
s 16267
= 16268 1
+ 16024 193
+ 16026 6
= 16271 15190
refl 16270
law 16273
subst 16272 16024 15982 16035 16274
= 1 16271
addS 16024 1
law 16277
subst 16276 16270 16266 16278 16274
subst 16269 16270 16234 16275 16279
= 16263 193
+ 16257 1
+ 16040 5
= 16282 16283
+ 573 1
+ 16151 5
= 16285 16286
all 16287
spec 29 59 1488
spec 16288 1 16289
spec 16284 5 16290
refl 16261
law 16292
subst 16281 16260 16265 16291 16293
subst 16264 16266 16234 16280 16294
addS 60 5
law 16296
subst 16259 16261 16234 16295 16297
= 16254 15194
subst 16299 58 60 1488 14427
subst 16255 16256 16234 16298 16300
mulS 6 1
law 16302
subst 16253 14425 16234 16301 16303
intro 16304
gen 16305
mp 16237 16251 16306
gen 16307
mp 63 16232 16308
intro 16309
* 51 193
= 16311 193
imp 56 16312
all 16313
* 51 0
= 16315 0
ind 56
mul0 51
law 16318
mp 16316 16317 16319
* 51 6
= 16321 1
+ 55 51
+ 217 51
= 16324 1
+ 55 0
s 16326
+ 217 0
s 16328
= 16329 1
s 55
= 218 193
refl 16331
law 16333
subst 16332 55 1 1488 16334
= 16329 193
add0 55
law 16337
refl 16327
law 16339
subst 16336 16326 55 16338 16340
subst 16330 16331 193 16335 16341
addS 55 0
law 16343
subst 16325 16327 193 16342 16344
mulS 51 1
law 16346
subst 16322 16323 193 16345 16347
intro 16348
gen 16349
mp 16314 16320 16350
mp 57 16310 16351
intro 16352
= 9511 1
+ 15988 1
+ 15994 5
= 16356 1
= 16356 13
refl 16355
law 16359
subst 16358 15988 0 15999 16360
subst 16357 2 1 15968 16361
mulS 1 0
law 16363
subst 16354 16355 1 16362 16364
gen 16365
mp 54 16353 16366
intro 16367
* 0 193
= 16369 0
imp 49 16370
all 16371
* 0 0
= 16373 0
ind 49
mul0 0
law 16376
mp 16374 16375 16377
* 0 6
= 16379 1
+ 48 0
+ 16203 0
= 16382 1
add0 48
law 16384
subst 16383 48 0 1488 16385
mulS 0 1
law 16387
subst 16380 16381 0 16386 16388
intro 16389
gen 16390
mp 16372 16378 16391
mp 50 16368 16392
intro 16393
= 113 25
imp 16395 2829
= 128 8
= 127 5
imp 16397 16398
all 16399
spec 40 17 1488
spec 16400 5 16401
spec 16396 1 16402
= 135 1
= 15249 1
spec 14 5 12160
subst 16405 13 8 16406 1488
subst 16404 42 8 16407 15285
mp 36 16403 16408
intro 16409
gen 16410
gen 16411
gen 16412
mp 47 16394 16413
intro 16414
+ 17 193
= 16416 15188
imp 16417 37
imp 38 16418
all 16419
= 12132 12164
imp 16421 104
ind 38
subst 15948 12164 1 12168 1488
subst 2775 12132 1 16424 15207
intro 16425
mp 16422 16423 16426
= 15245 9
inj 25 8
law 16429
+ 112 6
= 16431 1
subst 16432 15188 9 16185 1488
= 1 16431
addS 17 1
law 16435
refl 16416
law 16437
subst 16434 16416 15245 16436 16438
subst 15247 16416 9 16433 16439
mp 16428 16430 16440
mp 36 1488 16441
intro 16442
intro 16443
gen 16444
mp 16420 16427 16445
gen 16446
gen 16447
mp 41 16415 16448
intro 16449
+ 112 18
= 16451 1
+ 3043 5
= 16453 1
+ 6174 1
+ 17 112
+ 16456 1
= 16457 10221
spec 9418 17 9419
spec 16458 1 16459
= 16453 13
spec 7184 5 7185
refl 19
law 16463
subst 16461 18 6174 16462 16464
subst 16454 16455 31 16460 16465
= 1 16453
+ 3043 1
= 16468 10220
spec 10245 5 10246
spec 16469 1 16470
subst 16467 19 20 16471 16464
subst 16452 19 31 16466 16472
gen 16473
gen 16474
gen 16475
mp 35 16450 16476
intro 16477
+ 17 13
+ 135 17
= 1 16480
spec 10245 1 10246
spec 9417 5 16482
refl 26
law 16484
subst 16481 26 16479 16483 16485
= 16451 113
refl 20
law 16488
subst 16487 8 13 9728 16489
subst 16452 16479 26 16486 16490
subst 16454 20 26 16491 16471
gen 16492
gen 16493
gen 16494
mp 30 16478 16495
intro 16496
+ 18 193
+ 17 15188
= 16498 16499
imp 21 16500
all 16501
+ 8 0
+ 5 12164
= 16503 16504
ind 21
+ 18 0
= 16507 1
= 18 25
= 1 12132
refl 12164
law 16511
subst 16510 12164 1 12168 16512
subst 16509 1 12164 16513 3360
add0 8
law 16515
subst 16508 8 16504 16514 16516
mp 16505 16506 16517
+ 3043 6
= 16519 1
s 19
s 16453
= 16522 1
s 20
s 16451
= 16525 1
+ 17 9
+ 112 287
= 16528 113
= 1 15202
subst 16530 15188 9 16185 15218
refl 16527
law 16532
subst 16529 9 15188 16531 16533
= 1 16528
addS 17 8
law 16536
subst 16535 16527 16524 16537 16533
subst 16526 16527 16499 16534 16538
= 16522 193
refl 16521
law 16541
subst 16540 19 20 1488 16542
subst 16523 16524 16499 16539 16543
addS 18 1
law 16545
subst 16520 16521 16499 16544 16546
intro 16547
gen 16548
mp 16502 16518 16549
gen 16550
gen 16551
mp 24 16497 16552
intro 16553
= 15188 12102
imp 14 16555
all 16556
= 12164 2
ind 14
+ 0 5
= 1 16560
refl 2
law 16562
subst 16561 2 1 15968 16563
subst 15946 1 2 16564 12168
mp 16558 16559 16565
= 287 1
s 13
= 1 12105
spec 11 1 1488
spec 10 5 16570
subst 16569 12102 16568 16571 12180
= 287 193
refl 9
law 16574
subst 16573 8 13 1488 16575
subst 16567 16568 12102 16572 16576
subst 15203 9 12102 16577 16185
intro 16578
gen 16579
mp 16557 16566 16580
gen 16581
mp 16 16554 16582
intro 16583
+ 6 193
s 15188
= 16585 16586
imp 10 16587
all 16588
+ 193 0
= 16590 12165
ind 10
+ 6 0
= 16593 1
subst 15141 1 12164 16513 15164
add0 193
law 16596
subst 16594 193 12165 16595 16597
mp 16591 16592 16598
+ 168 6
= 16600 1
s 7
s 12108
= 16603 1
s 9
s 287
= 16606 193
refl 16605
law 16608
subst 16607 9 15188 16531 16609
= 16603 193
refl 16602
law 16612
subst 16611 7 9 1488 16613
subst 16604 16605 16586 16610 16614
addS 6 1
law 16616
subst 16601 16602 16586 16615 16617
intro 16618
gen 16619
mp 16589 16599 16620
gen 16621
mp 12 16584 16622
intro 16623
+ 0 193
= 16625 193
imp 3 16626
all 16627
+ 0 0
= 16629 0
ind 3
add0 0
law 16632
mp 16630 16631 16633
+ 0 6
= 16635 1
s 2
s 16560
= 16638 193
refl 16637
law 16640
subst 16639 2 1 1488 16641
addS 0 1
law 16643
subst 16636 16637 193 16642 16644
intro 16645
gen 16646
mp 16628 16634 16647
mp 4 16624 16648"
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
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False))) → ((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False)) → ((((∀ n1 : Nat, ((((Nat.succ 0) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ (Nat.succ n4)) + n7) = n0) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) → False)) → False) → (((∀ n7 : Nat, ((n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))) → False)) → False) → False)) → False))))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False)))) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)))) → (∃ n1 : Nat, (((Nat.succ 0) + n1) = n0))) ∧ ((∃ n1 : Nat, (((Nat.succ 0) + n1) = n0)) → (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + 0)))) ∧ (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ (Nat.succ n4)) + n7) = n0)) → (((∃ n7 : Nat, (((Nat.succ n5) + n7) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n5 + n6)) + n7) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3)))) ∧ (∃ n7 : Nat, (n2 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ n4))) * n3))) + (n5 + n6))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ n0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ n0) * n3))) + n1))))))))) → (∃ n2 : Nat, (((Nat.succ 0) + n2) = n1))))))) :=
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
