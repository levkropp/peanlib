-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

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



namespace PeanisMeta.Direct
open Peanis Lean
set_option maxRecDepth 16384
set_option genInjectivity false

-- Only data constructors are recognized, never arbitrary computation/evaluation.
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
def tagOf (n : Name) : Option Tag :=
  [(``Term.var,.termVar),(``Term.zero,.termZero),(``Term.succ,.termSucc),(``Term.add,.termAdd),(``Term.mul,.termMul),
    (``Form.bot,.formBot),(``Form.eq,.formEq),(``Form.mem,.formMem),(``Form.imp,.formImp),(``Form.allN,.formAllN),(``Form.allS,.formAllS),
    (``Law.refl,.lawRefl),(``Law.injective,.lawInjective),(``Law.nonzero,.lawNonzero),(``Law.addZero,.lawAddZero),(``Law.addSucc,.lawAddSucc),(``Law.mulZero,.lawMulZero),(``Law.mulSucc,.lawMulSucc),
    (``Proof.hole,.proofHole),(``Proof.hyp,.proofHyp),(``Proof.law,.proofLaw),(``Proof.intro,.proofIntro),(``Proof.app,.proofApp),(``Proof.dne,.proofDne),(``Proof.genN,.proofGenN),(``Proof.genS,.proofGenS),(``Proof.specN,.proofSpecN),(``Proof.specS,.proofSpecS),(``Proof.subst,.proofSubst),(``Proof.ind,.proofInd),(``Proof.comp,.proofComp)]
    |>.findSome? fun (k,t) => if k == n then some t else none

def arity : Tag → Nat
  | .termZero | .formBot | .proofHole | .proofHyp => 0
  | .termVar | .termSucc | .formAllN | .formAllS | .lawRefl | .lawNonzero
  | .lawAddZero | .lawMulZero | .proofLaw | .proofIntro | .proofDne | .proofGenN
  | .proofGenS | .proofInd | .proofComp => 1
  | .termAdd | .termMul | .formEq | .formMem | .formImp | .lawInjective
  | .lawAddSucc | .lawMulSucc => 2
  | .proofApp | .proofSpecN | .proofSpecS => 3
  | .proofSubst => 5

inductive Value where
  | nat (n : Nat)
  | term (t : Peanis.Term)
  | form (p : Form)
  | law (l : Law)
  | proof (d : Proof)
  | pending (t : Tag) (args : List Value)

def construct : Tag → List Value → Option Value
  | .termVar,[.nat n] => some (.term (.var n))
  | .termZero,[] => some (.term .zero)
  | .termSucc,[.term a] => some (.term (.succ a))
  | .termAdd,[.term a,.term b] => some (.term (.add a b))
  | .termMul,[.term a,.term b] => some (.term (.mul a b))
  | .formBot,[] => some (.form .bot)
  | .formEq,[.term a,.term b] => some (.form (.eq a b))
  | .formMem,[.term a,.nat i] => some (.form (.mem a i))
  | .formImp,[.form a,.form b] => some (.form (.imp a b))
  | .formAllN,[.form p] => some (.form (.allN p))
  | .formAllS,[.form p] => some (.form (.allS p))
  | .lawRefl,[.term a] => some (.law (.refl a))
  | .lawInjective,[.term a,.term b] => some (.law (.injective a b))
  | .lawNonzero,[.term a] => some (.law (.nonzero a))
  | .lawAddZero,[.term a] => some (.law (.addZero a))
  | .lawAddSucc,[.term a,.term b] => some (.law (.addSucc a b))
  | .lawMulZero,[.term a] => some (.law (.mulZero a))
  | .lawMulSucc,[.term a,.term b] => some (.law (.mulSucc a b))
  | .proofHole,[] => some (.proof .hole)
  | .proofHyp,[] => some (.proof .hyp)
  | .proofLaw,[.law l] => some (.proof (.law l))
  | .proofIntro,[.proof d] => some (.proof (.intro d))
  | .proofApp,[.form a,.proof f,.proof x] => some (.proof (.app a f x))
  | .proofDne,[.proof d] => some (.proof (.dne d))
  | .proofGenN,[.proof d] => some (.proof (.genN d))
  | .proofGenS,[.proof d] => some (.proof (.genS d))
  | .proofSpecN,[.form p,.term t,.proof d] => some (.proof (.specN p t d))
  | .proofSpecS,[.form p,.nat i,.proof d] => some (.proof (.specS p i d))
  | .proofSubst,[.form p,.term a,.term b,.proof e,.proof d] => some (.proof (.subst p a b e d))
  | .proofInd,[.form p] => some (.proof (.ind p))
  | .proofComp,[.form p] => some (.proof (.comp p))
  | _,_ => none

def makeConst (t : Tag) : Option Value :=
  if arity t == 0 then construct t [] else some (.pending t [])

def apply : Value → Value → Option Value
  | .pending t as,a =>
    let args := as ++ [a]
    if args.length < arity t then some (.pending t args)
    else if args.length == arity t then construct t args else none
  | _,_ => none


abbrev DecodeM := StateM (Std.HashMap Expr (Option Value))

def decodeExpr : Expr → DecodeM (Option Value)
  | e => do
    let cache ← get
    if let some v := cache[e]? then return v
    let v ← match _he : e with
      | .const n us => pure (if us.isEmpty then (tagOf n).bind makeConst else none)
      | .app f a =>
        let fv ← decodeExpr f
        let av ← decodeExpr a
        pure (do apply (← fv) (← av))
      | .lit (.natVal n) => pure (some (.nat n))
      | _ => pure none
    modify (·.insert e v)
    return v
termination_by e => sizeOf e
decreasing_by
  all_goals
    simp_wf
    change _ < sizeOf e
    rw [_he]
    simp
    omega

def decode (e : Expr) : Option Value := (decodeExpr e).run' {}

def c (n : Name) (us : List Level := []) : Expr := .const n us
def a (n : Name) (xs : Array Expr) (us : List Level := []) : Expr := mkAppN (c n us) xs
def pa : Expr := c ``Theory.pa
def qNil : Expr := a ``List.nil #[c ``Form] [.zero]
def reflTrue : Expr := a ``Eq.refl #[c ``Bool,c ``Bool.true] [.succ .zero]
def deriveType (g p : Expr) : Expr := a ``Derives #[pa,g,p]

-- The emitter is an untrusted proof-term producer. Only the stock kernel
-- declaration gate below grants theorem acceptance.
abbrev M := StateT (Std.HashMap Expr Expr) Option

def intern (e : Expr) : M Expr := do
  let s ← get
  match s[e]? with
  | some old => return old
  | none => set (s.insert e e); return e

def cM (n : Name) (us : List Level := []) : M Expr := intern (.const n us)
def aM (n : Name) (xs : Array Expr) (us : List Level := []) : M Expr := do
  let f ← cM n us
  xs.foldlM (fun f x => intern (.app f x)) f
def natM (n : Nat) : M Expr := intern (.lit (.natVal n))

def termM : Peanis.Term → M Expr
  | .var n => do aM ``Peanis.Term.var #[← natM n]
  | .zero => cM ``Peanis.Term.zero
  | .succ x => do aM ``Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``Peanis.Term.mul #[← termM x,← termM y]
def formM : Form → M Expr
  | .bot => cM ``Form.bot
  | .eq x y => do aM ``Form.eq #[← termM x,← termM y]
  | .mem x i => do aM ``Form.mem #[← termM x,← natM i]
  | .imp p q => do aM ``Form.imp #[← formM p,← formM q]
  | .allN p => do aM ``Form.allN #[← formM p]
  | .allS p => do aM ``Form.allS #[← formM p]
def lawM : Law → M Expr
  | .refl t => do aM ``Law.refl #[← termM t]
  | .injective x y => do aM ``Law.injective #[← termM x,← termM y]
  | .nonzero t => do aM ``Law.nonzero #[← termM t]
  | .addZero t => do aM ``Law.addZero #[← termM t]
  | .addSucc x y => do aM ``Law.addSucc #[← termM x,← termM y]
  | .mulZero t => do aM ``Law.mulZero #[← termM t]
  | .mulSucc x y => do aM ``Law.mulSucc #[← termM x,← termM y]

/-- Reify every certificate constructor exactly, using the same shared
expression representation as the direct emitter. -/
def proofM : Proof → M Expr
  | .hole => cM ``Proof.hole
  | .hyp => cM ``Proof.hyp
  | .law l => do aM ``Proof.law #[← lawM l]
  | .intro d => do aM ``Proof.intro #[← proofM d]
  | .app q f x => do aM ``Proof.app #[← formM q,← proofM f,← proofM x]
  | .dne d => do aM ``Proof.dne #[← proofM d]
  | .genN d => do aM ``Proof.genN #[← proofM d]
  | .genS d => do aM ``Proof.genS #[← proofM d]
  | .specN p t d => do aM ``Proof.specN #[← formM p,← termM t,← proofM d]
  | .specS p i d => do aM ``Proof.specS #[← formM p,← natM i,← proofM d]
  | .subst p a b e d => do aM ``Proof.subst #[← formM p,← termM a,← termM b,← proofM e,← proofM d]
  | .ind p => do aM ``Proof.ind #[← formM p]
  | .comp p => do aM ``Proof.comp #[← formM p]

def reifyInputs (p : Form) (d : Proof) : Option (Expr × Expr) := do
  let act : M (Expr × Expr) := do
    let pe ← formM p
    let de ← proofM d
    return (pe,de)
  let (pair,_) ← act.run {}
  return pair
/-- Keep exact contexts and all tail expressions shared. Membership traversal
never reconstructs lists or formula quotation. -/
structure Ctx where
  forms : List Form
  cells : List (Form × Expr × Expr)
  expr : Expr

def nilM : M Ctx := do
  let e ← aM ``List.nil #[← cM ``Form] [.zero]
  return ⟨[],[],e⟩
def consM (p : Form) (pe : Expr) (g : Ctx) : M Ctx := do
  let e ← aM ``List.cons #[← cM ``Form,pe,g.expr] [.zero]
  return ⟨p::g.forms,(p,pe,g.expr)::g.cells,e⟩
def ctxM : List Form → M Ctx
  | [] => nilM
  | p::ps => do consM p (← formM p) (← ctxM ps)

def memberM (p : Form) (pe : Expr) : List (Form × Expr × Expr) → M Expr
  | [] => failure
  | (q,qe,tail)::qs => do
    if p == q then
      aM ``List.Mem.head #[← cM ``Form,pe,tail] [.zero]
    else
      aM ``List.Mem.tail #[← cM ``Form,pe,qe,tail,← memberM p pe qs] [.zero]

def emitM (g : Ctx) (p : Form) (pe : Expr) :
    Proof → M Expr
  | .hole => failure
  | .hyp => do aM ``Derives.hyp #[pa,g.expr,pe,← memberM p pe g.cells]
  | .law l => do
    if p == l.claim then aM ``Derives.law #[pa,g.expr,← lawM l] else failure
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let re ← formM r
      let h ← emitM (← consM q qe g) r re d
      aM ``Derives.intro #[pa,qe,g.expr,re,reflTrue,h]
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let hf ← emitM g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let hx ← emitM g q qe x
      aM ``Derives.app #[pa,qe,g.expr,pe,reflTrue,hf,hx]
  | .dne d => do
    let q := p.neg.neg
    let h ← emitM g q (← formM q) d
    aM ``Derives.dne #[pa,g.expr,pe,h]
  | .genN d => do
    let .allN q := p | failure
    let qg := g.forms.map Form.upN
    let qe ← formM q
    let h ← emitM (← ctxM qg) q qe d
    aM ``Derives.genN #[pa,qe,g.expr,h]
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else do
      let qe ← formM q
      let h ← emitM g (.allN q) (← aM ``Form.allN #[qe]) d
      aM ``Derives.specN #[pa,qe,g.expr,← termM t,reflTrue,h]
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else do
      let eq := Form.eq x y
      let src := q.atN x
      let h₁ ← emitM g eq (← aM ``Form.eq #[← termM x,← termM y]) e
      let h₂ ← emitM g src (← formM src) d
      aM ``Derives.subst #[pa,g.expr,← termM x,← termM y,← formM q,reflTrue,h₁,h₂]
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      aM ``Derives.ind #[pa,g.expr,← formM q,reflTrue,reflTrue]
    else failure
  | .comp _ => failure

def run (p : Form) (d : Proof) : Option ((Expr × Expr) × Nat) := do
  let action : M (Expr × Expr) := do
    let pe ← formM p
    let g ← nilM
    let pr ← emitM g p pe d
    return (deriveType g.expr pe,pr)
  let (res,cache) ← action.run {}
  return (res,cache.size)

def readDataDef (env : Environment) (n ty : Name) : Except String (Expr × Value) := do
  let some (.defnInfo d) := env.find? n | throw s!"missing data definition {n}"
  if !d.levelParams.isEmpty || d.type != .const ty [] || d.safety != .safe then
    throw s!"not a safe monomorphic data definition {n}"
  let some v := decode d.value | throw s!"unsupported constructor data {n}"
  return (d.value,v)

/-- Build a closed direct PA proof for precisely the actual elaborated target
definition. Stock Kernel.isDefEq compares emitter type to actual target,
then official addDecl checks emitted proof value. The zero-axiom audit is
separate. No compiled Boolean result is used as a proof. -/
def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := readDataDef env target ``Form | throwError "direct verifier: malformed target data"
  let .ok (rawCert,.proof d) := readDataDef env cert ``Proof | throwError "direct verifier: malformed proof data"
  let some (targetData,certData) := reifyInputs p d | throwError "direct verifier: could not reify exact inputs"
  unless targetData == rawTarget && certData == rawCert do
    throwError "direct verifier: data roundtrip mismatch"
  let some ((ty,value),_) := run p d | throwError "direct verifier: no PA derivation"
  let expected := deriveType qNil (.const target [])
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "direct verifier: exact target type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "direct verifier: unexpected proof axiom"

end PeanisMeta.Direct

open Peanis Lean
namespace PeanisMeta.Checked
open PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (Peanis.decHyp p g) h

theorem lawOk (g : List Form) (l : Law) : check .pa g l.claim (.law l) = true := by
  unfold check
  exact decide_eq_true rfl

theorem introOk (g : List Form) (q p : Form) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa (q :: g) p d = true) :
    check .pa g (.imp q p) (.intro d) = true := both hq h

theorem appOk (g : List Form) (q p : Form) (f x : Proof)
    (hq : Theory.pa.permits q = true) (hf : check .pa g (.imp q p) f = true)
    (hx : check .pa g q x = true) :
    check .pa g p (.app q f x) = true := both (both hq hf) hx

theorem dneOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa g p.neg.neg d = true) : check .pa g p (.dne d) = true := h

theorem genOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa (g.map Form.upN) p d = true) : check .pa g (.allN p) (.genN d) = true := h

theorem specOk (g : List Form) (q : Form) (t : Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PeanisMeta.Checked

namespace PeanisMeta.Checked
open Peanis Lean Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The certificate-specific checker proof producer. Returns the exact
constructor certificate alongside a proof of check pa g p cert = true. -/
def emit (g : Ctx) (p : Form) (pe : Expr) : Proof → M (Expr × Expr)
  | .hole => failure
  | .hyp => do
    let d ← cM ``Proof.hyp
    let h ← aM ``hypOk #[g.expr,pe,← memberM p pe g.cells]
    pure (d,h)
  | .law l => do
    if p != l.claim then failure else
      let le ← lawM l
      pure (← aM ``Proof.law #[le],← aM ``lawOk #[g.expr,le])
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let re ← formM r
      let (de,h) ← emit (← consM q qe g) r re d
      pure (← aM ``Proof.intro #[de],← aM ``introOk #[g.expr,qe,re,de,reflTrue,h])
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let (fe,hf) ← emit g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let (xe,hx) ← emit g q qe x
      pure (← aM ``Proof.app #[qe,fe,xe],← aM ``appOk #[g.expr,qe,pe,fe,xe,reflTrue,hf,hx])
  | .dne d => do
    let q := p.neg.neg
    let (de,h) ← emit g q (← formM q) d
    pure (← aM ``Proof.dne #[de],← aM ``dneOk #[g.expr,pe,de,h])
  | .genN d => do
    let .allN q := p | failure
    let qe ← formM q
    let (de,h) ← emit (← ctxM (g.forms.map Form.upN)) q qe d
    pure (← aM ``Proof.genN #[de],← aM ``genOk #[g.expr,qe,de,h])
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else
      let qe ← formM q
      let te ← termM t
      let (de,h) ← emit g (.allN q) (← aM ``Form.allN #[qe]) d
      pure (← aM ``Proof.specN #[qe,te,de],← aM ``specOk #[g.expr,qe,te,de,reflTrue,h])
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else
      let qe ← formM q
      let xe ← termM x
      let ye ← termM y
      let (ee,he) ← emit g (.eq x y) (← aM ``Form.eq #[xe,ye]) e
      let src := q.atN x
      let (de,hd) ← emit g src (← formM src) d
      pure (← aM ``Proof.subst #[qe,xe,ye,ee,de],← aM ``substOk #[g.expr,qe,xe,ye,ee,de,reflTrue,he,hd])
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      let qe ← formM q
      pure (← aM ``Proof.ind #[qe],← aM ``indOk #[g.expr,qe,reflTrue,reflTrue])
    else failure
  | .comp _ => failure

def checkedType (p d : Expr) : Expr :=
  a ``Eq #[c ``Bool, a ``accept #[pa,p,d],c ``Bool.true] [.succ .zero]

def run (p : Form) (d : Proof) : Option ((Expr × Expr × Expr) × Nat) := do
  if !(p.scoped 0 0) || !(Theory.pa.permits p) then failure else
    let action : M (Expr × Expr × Expr) := do
      let pe ← formM p
      let (de,h) ← emit (← nilM) p pe d
      return (pe,de,← aM ``acceptOk #[pe,de,reflTrue,reflTrue,h])
    let (res,cache) ← action.run {}
    return (res,cache.size)

def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := Direct.readDataDef env target ``Form | throwError "malformed target data"
  let .ok (rawCert,.proof d) := Direct.readDataDef env cert ``Proof | throwError "malformed cert data"
  let some ((te,de,value),_) := run p d | throwError "no certificate-specific proof"
  unless te == rawTarget && de == rawCert do throwError "exact constructor-data mismatch"
  let expected := checkedType (.const target []) (.const cert [])
  let ty := checkedType te de
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "certificate-specific type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "unexpected proof axiom"
end PeanisMeta.Checked



namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
= 3 10
imp 11 6
all 12
imp 13 6
v n1
= 3 15
imp 16 6
all 17
imp 18 6
* 4 10
* 20 15
s 21
+ 22 2
* 4 15
+ 20 24
* 10 15
+ 25 26
= 23 27
imp 28 6
all 29
imp 30 6
v n5
= 32 10
v n4
= 34 15
= 4 2
imp 36 6
imp 35 37
imp 38 6
imp 39 6
imp 33 40
imp 41 6
imp 42 6
= 34 2
= 4 15
imp 45 6
imp 44 46
imp 47 6
imp 48 6
imp 33 49
imp 50 6
imp 51 6
= 32 15
= 34 10
imp 54 37
imp 55 6
imp 56 6
imp 53 57
imp 58 6
imp 59 6
= 4 10
imp 61 6
imp 44 62
imp 63 6
imp 64 6
imp 53 65
imp 66 6
imp 67 6
= 32 2
imp 54 46
imp 70 6
imp 71 6
imp 69 72
imp 73 6
imp 74 6
imp 35 62
imp 76 6
imp 77 6
imp 69 78
imp 79 6
imp 75 80
imp 68 81
imp 60 82
imp 52 83
imp 43 84
= 10 1
imp 86 6
s 1
= 10 88
= 15 88
imp 90 6
imp 89 91
imp 92 6
imp 93 6
s 88
= 15 95
= 2 95
imp 97 6
imp 96 98
imp 99 6
imp 100 6
imp 89 101
imp 102 6
imp 103 6
s 95
= 2 105
imp 106 6
imp 96 107
imp 108 6
imp 109 6
imp 89 110
imp 111 6
imp 112 6
s 105
= 2 114
imp 115 6
imp 96 116
imp 117 6
imp 118 6
imp 89 119
imp 120 6
imp 113 121
imp 104 122
imp 94 123
imp 87 124
imp 125 6
imp 85 126
imp 127 6
imp 128 6
all 129
imp 130 6
imp 131 6
all 132
imp 133 6
imp 134 6
all 135
imp 136 6
imp 31 137
imp 137 31
imp 139 6
imp 138 140
imp 141 6
imp 19 142
imp 14 143
imp 9 144
all 145
all 146
all 147"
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
= 2 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 1
= 25 5
imp 95 89
all 96
imp 97 89
imp 94 98
all 99
all 100
v n3
+ 102 1
= 103 17
imp 104 89
all 105
imp 106 89
= 103 5
imp 108 89
all 109
imp 110 89
imp 98 111
imp 107 112
all 113
all 114
all 115
+ 102 5
+ 117 1
= 118 18
imp 119 89
all 120
imp 121 89
imp 122 107
all 123
all 124
all 125
s 17
+ 127 1
= 128 6
imp 129 89
all 130
imp 131 89
imp 98 132
all 133
all 134
= 7 5
imp 136 89
all 137
imp 138 89
imp 139 89
all 140
= 1 0
imp 142 89
s 1
= 5 144
imp 145 89
all 146
imp 147 89
imp 143 148
all 149
imp 98 89
= 8 17
imp 152 89
all 153
imp 154 89
imp 151 155
all 156
all 157
imp 94 89
= 128 5
imp 160 89
all 161
imp 162 89
imp 159 163
imp 98 164
all 165
all 166
imp 155 94
imp 98 168
all 169
all 170
imp 132 98
all 172
all 173
= 7 17
imp 175 89
all 176
imp 177 89
imp 151 178
all 179
all 180
imp 163 89
imp 182 155
all 183
all 184
* 102 17
* 186 5
s 187
+ 188 1
* 102 5
+ 186 190
+ 191 69
= 189 192
imp 193 89
all 194
imp 195 89
s 102
+ 197 1
s 51
s 199
= 198 200
imp 201 89
all 202
imp 203 89
imp 196 204
imp 98 205
imp 107 206
all 207
all 208
all 209
* 199 17
* 211 5
s 212
+ 213 1
* 199 5
+ 211 215
+ 216 69
= 214 217
imp 218 89
all 219
imp 220 89
s 200
= 128 222
imp 223 89
all 224
imp 225 89
imp 221 226
imp 98 227
all 228
all 229
* 199 200
* 231 5
s 232
+ 233 1
+ 231 215
* 200 5
+ 235 236
= 234 237
imp 238 89
all 239
imp 240 89
s 222
s 242
= 7 243
imp 244 89
all 245
imp 246 89
imp 241 247
all 248
+ 51 1
= 250 102
imp 251 89
all 252
imp 253 89
= 250 17
imp 255 89
all 256
imp 257 89
= 250 5
imp 259 89
all 260
imp 261 89
= 17 51
imp 263 89
= 17 199
= 5 199
imp 266 89
imp 265 267
imp 268 89
imp 269 89
= 5 200
= 1 200
imp 272 89
imp 271 273
imp 274 89
imp 275 89
imp 265 276
imp 277 89
imp 278 89
= 1 222
imp 280 89
imp 271 281
imp 282 89
imp 283 89
imp 265 284
imp 285 89
imp 286 89
= 1 242
imp 288 89
imp 271 289
imp 290 89
imp 291 89
imp 265 292
imp 293 89
imp 287 294
imp 279 295
imp 270 296
imp 264 297
imp 196 298
imp 98 299
imp 107 300
imp 262 301
imp 258 302
imp 254 303
all 304
all 305
all 306
v n5
= 308 17
v n4
= 310 5
= 102 1
imp 312 89
imp 311 313
imp 314 89
imp 315 89
imp 309 316
imp 317 89
imp 318 89
= 310 1
= 102 5
imp 321 89
imp 320 322
imp 323 89
imp 324 89
imp 309 325
imp 326 89
imp 327 89
= 308 5
= 310 17
imp 330 313
imp 331 89
imp 332 89
imp 329 333
imp 334 89
imp 335 89
= 102 17
imp 337 89
imp 320 338
imp 339 89
imp 340 89
imp 329 341
imp 342 89
imp 343 89
= 308 1
imp 330 322
imp 346 89
imp 347 89
imp 345 348
imp 349 89
imp 350 89
imp 311 338
imp 352 89
imp 353 89
imp 345 354
imp 355 89
imp 351 356
imp 344 357
imp 336 358
imp 328 359
imp 319 360
imp 298 89
imp 361 362
imp 363 89
imp 364 89
all 365
imp 366 89
imp 367 89
all 368
imp 369 89
imp 370 89
all 371
imp 372 89
imp 196 373
imp 262 374
imp 258 375
imp 254 376
all 377
all 378
all 379
imp 298 196
imp 262 381
imp 258 382
imp 254 383
all 384
all 385
all 386
imp 373 196
imp 262 388
imp 258 389
imp 254 390
all 391
all 392
all 393
hyp
= 250 310
imp 396 89
all 397
imp 398 89
* 310 102
* 400 5
s 401
+ 402 1
* 310 5
+ 400 404
+ 405 190
= 403 406
imp 407 89
all 408
imp 409 89
v n6
= 411 17
imp 329 313
imp 413 89
imp 414 89
imp 412 415
imp 416 89
imp 417 89
imp 345 322
imp 419 89
imp 420 89
imp 412 421
imp 422 89
imp 423 89
= 411 5
imp 309 313
imp 426 89
imp 427 89
imp 425 428
imp 429 89
imp 430 89
imp 345 338
imp 432 89
imp 433 89
imp 425 434
imp 435 89
imp 436 89
= 411 1
imp 309 322
imp 439 89
imp 440 89
imp 438 441
imp 442 89
imp 443 89
imp 329 338
imp 445 89
imp 446 89
imp 438 447
imp 448 89
imp 444 449
imp 437 450
imp 431 451
imp 424 452
imp 418 453
imp 454 362
imp 455 89
imp 456 89
all 457
imp 458 89
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 410 465
imp 262 466
imp 254 467
imp 399 468
= 250 308
imp 470 89
all 471
imp 472 89
* 308 17
* 474 5
s 475
+ 476 1
* 308 5
+ 474 478
+ 479 69
= 477 480
imp 481 89
all 482
imp 483 89
v n7
= 485 17
imp 486 316
imp 487 89
imp 488 89
imp 486 325
imp 490 89
imp 491 89
= 485 5
imp 493 333
imp 494 89
imp 495 89
imp 493 341
imp 497 89
imp 498 89
= 485 1
imp 500 348
imp 501 89
imp 502 89
imp 500 354
imp 504 89
imp 503 505
imp 499 506
imp 496 507
imp 492 508
imp 489 509
imp 510 362
imp 511 89
imp 512 89
all 513
imp 514 89
imp 515 89
all 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 484 521
imp 262 522
imp 258 523
imp 473 524
all 525
spec 379 17 395
spec 526 5 527
spec 469 1 528
mp 254 529 395
mp 258 530 395
mp 262 531 395
mp 196 532 395
intro 533
mp 374 395 534
imp 465 410
imp 262 536
imp 254 537
imp 399 538
imp 521 484
imp 262 540
imp 258 541
imp 473 542
all 543
spec 393 17 395
spec 544 5 545
spec 539 1 546
mp 254 547 395
mp 258 548 395
mp 262 549 395
mp 373 550 395
intro 551
mp 388 535 552
intro 553
intro 554
intro 555
intro 556
gen 557
gen 558
gen 559
intro 560
* 400 17
s 562
+ 563 1
* 310 17
+ 400 565
+ 566 186
= 564 567
imp 568 89
all 569
imp 570 89
* 308 310
* 572 102
s 573
+ 574 1
* 308 102
+ 572 576
+ 577 400
= 575 578
imp 579 89
all 580
imp 581 89
* 411 308
* 583 310
s 584
+ 585 1
* 411 310
+ 583 587
+ 588 572
= 586 589
imp 590 89
all 591
imp 592 89
* 485 411
* 594 308
s 595
+ 596 1
= 597 5
imp 598 89
all 599
imp 600 89
* 102 310
* 102 308
+ 602 603
* 310 308
+ 604 605
* 310 411
+ 605 607
* 308 411
+ 608 609
= 610 1
+ 603 605
+ 602 612
= 1 589
= 589 1
+ 612 602
+ 607 609
+ 617 605
= 618 1
+ 602 605
+ 603 620
+ 605 1
+ 607 622
+ 607 1
+ 605 624
= 623 625
* 308 485
+ 627 8
+ 627 1
+ 5 629
= 628 630
all 631
spec 34 603 395
spec 632 602 633
spec 626 605 634
+ 605 602
+ 603 636
+ 609 605
+ 607 638
= 639 624
+ 609 1
+ 1 609
= 641 642
spec 15 605 395
spec 643 602 644
refl 637
law 646
subst 640 636 620 645 647
+ 617 1
+ 607 641
= 649 650
+ 627 5
+ 652 1
= 653 628
all 654
spec 23 603 395
spec 655 605 656
spec 651 602 657
subst 619 637 621 648 658
subst 619 621 613 635 659
+ 612 400
+ 617 572
= 662 649
* 308 1
* 1 308
= 664 665
spec 66 310 395
spec 666 102 667
refl 661
law 669
subst 663 400 602 668 670
+ 1 572
= 589 672
= 588 1
+ 605 603
spec 643 603 644
+ 605 576
+ 609 587
= 678 641
* 411 1
* 1 411
= 680 681
spec 66 308 395
spec 682 102 683
refl 677
law 685
subst 679 576 603 684 686
+ 1 587
= 588 688
spec 682 310 683
refl 577
law 691
subst 689 572 605 690 692
subst 674 677 675 687 693
subst 674 675 612 676 694
refl 578
law 696
subst 673 577 612 695 697
subst 615 661 616 671 698
subst 615 616 613 660 699
subst 614 578 613 700 697
+ 608 1
= 702 625
+ 609 5
+ 704 1
+ 609 8
= 705 706
all 707
spec 23 602 395
spec 708 603 709
spec 703 605 710
subst 611 613 578 701 711
+ 609 627
* 411 485
+ 713 714
= 7 715
imp 716 89
all 717
imp 718 89
* 602 308
* 605 411
= 721 1
* 102 605
= 1 584
= 584 1
* 605 102
* 609 310
= 727 1
* 310 603
* 308 607
= 730 1
* 605 1
* 310 664
= 732 733
* 478 1
* 308 59
= 735 736
all 737
spec 86 102 395
spec 738 310 739
spec 734 308 740
* 400 308
* 572 411
= 743 681
refl 742
law 745
subst 744 400 602 668 746
= 1 743
* 572 1
* 310 1
* 308 750
= 749 751
* 411 5
* 753 1
* 411 59
= 754 755
all 756
spec 86 310 395
spec 757 102 758
spec 752 308 759
subst 748 742 729 760 746
subst 731 742 720 747 761
subst 731 720 723 741 762
* 310 576
* 308 587
= 765 664
refl 764
law 767
subst 766 576 603 684 768
* 609 1
* 308 680
= 770 771
spec 757 308 758
spec 772 102 773
subst 728 764 729 769 774
subst 728 729 723 763 775
* 1 310
= 584 777
refl 573
law 779
subst 778 572 605 690 780
subst 725 726 723 776 781
subst 724 573 723 782 780
subst 722 723 573 783 741
* 609 5
s 785
+ 786 1
+ 609 478
+ 788 753
= 787 789
imp 790 89
all 791
imp 792 89
= 1 411
refl 308
law 795
subst 794 308 1 395 796
* 478 17
s 798
+ 799 1
+ 478 474
* 5 17
+ 801 802
= 800 803
imp 804 89
all 805
imp 806 89
= 1 308
refl 310
law 809
subst 808 310 5 395 810
* 5 102
* 812 17
s 813
+ 814 1
+ 812 802
+ 816 186
= 815 817
imp 818 89
all 819
imp 820 89
= 1 310
refl 102
law 823
subst 822 102 17 395 824
= 102 51
imp 826 89
= 102 199
imp 265 89
imp 828 829
imp 830 89
imp 831 89
= 17 200
imp 833 273
imp 834 89
imp 835 89
imp 828 836
imp 837 89
imp 838 89
imp 833 281
imp 840 89
imp 841 89
imp 828 842
imp 843 89
imp 844 89
imp 833 289
imp 846 89
imp 847 89
imp 828 848
imp 849 89
imp 845 850
imp 839 851
imp 832 852
imp 827 853
imp 854 410
imp 262 855
imp 254 856
imp 399 857
= 310 51
imp 859 89
= 310 199
imp 861 267
imp 862 89
imp 863 89
imp 861 276
imp 865 89
imp 866 89
imp 861 284
imp 868 89
imp 869 89
imp 861 292
imp 871 89
imp 870 872
imp 867 873
imp 864 874
imp 860 875
imp 876 484
imp 262 877
imp 258 878
imp 473 879
all 880
spec 386 17 395
spec 881 5 882
spec 858 1 883
subst 262 102 17 395 395
mp 254 884 885
subst 262 310 5 395 395
mp 258 886 887
subst 262 308 1 395 395
mp 262 888 889
mp 298 890 395
subst 821 17 102 825 891
subst 807 5 310 811 892
subst 793 1 308 797 893
subst 719 720 573 784 894
subst 601 606 578 712 895
intro 896
mp 337 395 395
intro 898
intro 899
mp 352 395 900
intro 901
dne 902
mp 337 897 903
intro 904
mp 311 395 395
intro 906
intro 907
mp 352 395 908
intro 909
dne 910
mp 311 905 911
intro 912
mp 353 395 395
intro 914
intro 915
mp 355 395 916
intro 917
dne 918
mp 353 913 919
intro 920
mp 345 395 395
intro 922
intro 923
mp 355 395 924
intro 925
dne 926
mp 345 921 927
intro 928
mp 356 929 395
intro 930
mp 356 931 395
intro 932
mp 351 395 395
mp 356 933 934
mp 593 395 935
intro 936
+ 400 605
+ 938 603
+ 572 609
+ 940 607
= 941 1
+ 620 603
+ 605 609
+ 944 607
= 945 1
+ 602 675
+ 609 607
+ 605 948
= 949 622
refl 947
law 951
subst 950 675 612 676 952
+ 944 1
+ 605 641
= 954 955
spec 708 605 709
spec 956 603 957
subst 946 947 613 953 958
+ 1 607
= 941 960
= 940 642
refl 938
law 963
subst 962 400 602 668 964
refl 939
law 966
subst 961 938 620 965 967
subst 942 943 613 959 968
subst 942 613 578 701 969
+ 583 714
+ 971 627
= 7 972
imp 973 89
all 974
imp 975 89
= 743 1
subst 977 720 723 741 747
subst 977 723 573 783 978
* 583 5
s 980
+ 981 1
+ 583 753
+ 983 478
= 982 984
imp 985 89
all 986
imp 987 89
* 753 17
s 989
+ 990 1
* 411 17
+ 753 992
+ 993 802
= 991 994
imp 995 89
all 996
imp 997 89
subst 822 102 5 395 824
subst 808 310 17 395 810
subst 262 310 17 395 395
mp 254 884 1001
subst 262 102 5 395 395
mp 258 1002 1003
mp 262 1004 889
mp 298 1005 395
subst 821 17 310 1000 1006
subst 998 5 102 999 1007
subst 988 1 308 797 1008
subst 976 742 573 979 1009
subst 601 939 578 970 1010
intro 1011
mp 321 395 395
intro 1013
intro 1014
mp 346 395 1015
intro 1016
dne 1017
mp 321 1012 1018
intro 1019
mp 330 395 395
intro 1021
intro 1022
mp 346 395 1023
intro 1024
dne 1025
mp 330 1020 1026
intro 1027
mp 347 395 395
intro 1029
intro 1030
mp 349 395 1031
intro 1032
dne 1033
mp 347 1028 1034
intro 1035
mp 349 395 924
intro 1037
dne 1038
mp 345 1036 1039
intro 1040
mp 350 1041 395
mp 593 395 1042
intro 1043
mp 351 937 1044
intro 1045
dne 1046
intro 1047
mp 344 395 395
mp 357 1048 1049
mp 593 395 1050
intro 1051
+ 603 602
+ 1053 572
+ 607 605
+ 1055 583
= 1056 1
+ 604 572
+ 608 583
= 1059 702
refl 1058
law 1061
subst 1060 572 605 690 1062
+ 1 583
= 1056 1064
= 624 960
spec 15 603 395
spec 1066 602 1067
refl 1054
law 1069
subst 1065 1053 604 1068 1070
subst 1057 1058 606 1063 1071
subst 1057 606 613 711 1072
subst 1057 613 578 701 1073
+ 627 609
+ 1075 594
= 7 1076
imp 1077 89
all 1078
imp 1079 89
* 603 310
* 607 308
= 1082 1
* 102 572
* 310 583
= 1085 750
refl 1084
law 1087
subst 1086 572 605 690 1088
* 607 1
* 310 680
= 1090 1091
spec 738 308 739
spec 1092 310 1093
subst 1083 1084 723 1089 1094
subst 1083 723 573 783 1095
* 627 5
s 1097
+ 1098 1
+ 627 478
* 485 5
+ 1100 1101
= 1099 1102
imp 1103 89
all 1104
imp 1105 89
subst 808 310 1 395 810
subst 794 308 5 395 796
subst 262 308 5 395 395
mp 258 886 1109
subst 262 310 1 395 395
mp 262 1110 1111
mp 298 1112 395
subst 821 17 102 825 1113
subst 807 5 308 1108 1114
subst 1106 1 310 1107 1115
subst 1080 1081 573 1096 1116
subst 601 1054 578 1074 1117
intro 1118
mp 339 395 900
intro 1120
dne 1121
mp 337 1119 1122
intro 1123
mp 320 395 395
intro 1125
intro 1126
mp 339 395 1127
intro 1128
dne 1129
mp 320 1124 1130
intro 1131
mp 340 395 395
intro 1133
intro 1134
mp 342 395 1135
intro 1136
dne 1137
mp 340 1132 1138
intro 1139
mp 329 395 395
intro 1141
intro 1142
mp 342 395 1143
intro 1144
dne 1145
mp 329 1140 1146
intro 1147
mp 343 1148 395
mp 593 395 1149
intro 1150
mp 344 1052 1151
intro 1152
dne 1153
intro 1154
mp 336 395 395
mp 358 1155 1156
mp 593 395 1157
intro 1158
+ 605 400
+ 1160 576
+ 609 572
+ 1162 587
= 1163 1
+ 620 576
+ 944 587
= 1166 954
refl 1165
law 1168
subst 1167 576 603 684 1169
= 1163 688
= 1162 1
= 1162 641
refl 1160
law 1174
subst 1173 400 602 668 1175
subst 1172 636 620 645 1176
refl 1161
law 1178
subst 1171 1160 620 1177 1179
subst 1164 1165 943 1170 1180
subst 1164 943 613 959 1181
subst 1164 613 578 701 1182
+ 714 583
* 485 308
+ 1184 1185
= 7 1186
imp 1187 89
all 1188
imp 1189 89
subst 728 723 573 783 776
* 714 5
s 1192
+ 1193 1
+ 714 753
+ 1195 1101
= 1194 1196
imp 1197 89
all 1198
imp 1199 89
subst 822 102 1 395 824
mp 258 1002 1109
subst 262 102 1 395 395
mp 262 1202 1203
mp 298 1204 395
subst 821 17 310 1000 1205
subst 998 5 308 1108 1206
subst 1200 1 102 1201 1207
subst 1190 726 573 1191 1208
subst 601 1161 578 1183 1209
intro 1210
mp 312 395 395
intro 1212
intro 1213
mp 331 395 1214
intro 1215
dne 1216
mp 312 1211 1217
intro 1218
mp 331 395 1023
intro 1220
dne 1221
mp 330 1219 1222
intro 1223
mp 332 395 395
intro 1225
intro 1226
mp 334 395 1227
intro 1228
dne 1229
mp 332 1224 1230
intro 1231
mp 334 395 1143
intro 1233
dne 1234
mp 329 1232 1235
intro 1236
mp 335 1237 395
mp 593 395 1238
intro 1239
mp 336 1159 1240
intro 1241
dne 1242
intro 1243
mp 328 395 395
mp 359 1244 1245
mp 593 395 1246
intro 1247
+ 576 572
+ 1249 602
+ 587 583
+ 1251 605
= 1252 1
+ 1 605
= 1252 1254
= 1251 1
+ 603 572
+ 607 583
= 1258 624
refl 1257
law 1260
subst 1259 572 605 690 1261
= 1251 1064
refl 1249
law 1264
subst 1263 576 603 684 1265
subst 1256 1257 612 1262 1266
refl 1250
law 1268
subst 1255 1249 612 1267 1269
subst 1253 616 613 660 1270
subst 1253 613 578 701 1271
+ 1185 594
+ 1273 609
= 7 1274
imp 1275 89
all 1276
imp 1277 89
* 576 310
* 587 308
= 1280 1
= 1280 665
refl 1279
law 1283
subst 1282 576 603 684 1284
subst 1281 1081 723 1095 1285
subst 1281 723 573 783 1286
* 1185 5
s 1288
+ 1289 1
+ 1185 1101
+ 1291 478
= 1290 1292
imp 1293 89
all 1294
imp 1295 89
* 1101 17
s 1297
+ 1298 1
* 485 17
+ 1101 1300
+ 1301 802
= 1299 1302
imp 1303 89
all 1304
imp 1305 89
subst 794 308 17 395 796
subst 262 308 17 395 395
mp 254 884 1308
mp 258 1309 1003
mp 262 1310 1111
mp 298 1311 395
subst 821 17 308 1307 1312
subst 1306 5 102 999 1313
subst 1296 1 310 1107 1314
subst 1278 1279 573 1287 1315
subst 601 1250 578 1272 1316
intro 1317
mp 323 395 1015
intro 1319
dne 1320
mp 321 1318 1321
intro 1322
mp 323 395 1127
intro 1324
dne 1325
mp 320 1323 1326
intro 1327
mp 324 395 395
intro 1329
intro 1330
mp 326 395 1331
intro 1332
dne 1333
mp 324 1328 1334
intro 1335
mp 309 395 395
intro 1337
intro 1338
mp 326 395 1339
intro 1340
dne 1341
mp 309 1336 1342
intro 1343
mp 327 1344 395
mp 593 395 1345
intro 1346
mp 328 1248 1347
intro 1348
dne 1349
intro 1350
mp 319 395 395
mp 360 1351 1352
mp 593 395 1353
intro 1354
+ 594 1185
+ 1356 583
= 7 1357
imp 1358 89
all 1359
imp 1360 89
* 594 5
s 1362
+ 1363 1
+ 594 1101
+ 1365 753
= 1364 1366
imp 1367 89
all 1368
imp 1369 89
mp 258 1309 887
mp 262 1371 1203
mp 298 1372 395
subst 821 17 308 1307 1373
subst 1306 5 310 811 1374
subst 1370 1 102 1201 1375
subst 1361 573 573 780 1376
subst 601 578 578 697 1377
intro 1378
mp 314 395 1214
intro 1380
dne 1381
mp 312 1379 1382
intro 1383
mp 314 395 908
intro 1385
dne 1386
mp 311 1384 1387
intro 1388
mp 315 395 395
intro 1390
intro 1391
mp 317 395 1392
intro 1393
dne 1394
mp 315 1389 1395
intro 1396
mp 317 395 1339
intro 1398
dne 1399
mp 309 1397 1400
intro 1401
mp 318 1402 395
mp 593 395 1403
intro 1404
mp 319 1355 1405
intro 1406
dne 1407
intro 1408
mp 298 395 395
intro 1410
intro 1411
mp 363 395 1412
intro 1413
dne 1414
mp 298 1409 1415
intro 1416
mp 361 395 395
intro 1418
intro 1419
mp 363 395 1420
intro 1421
dne 1422
mp 361 1417 1423
intro 1424
mp 364 1425 395
mp 593 395 1426
intro 1427
gen 1428
mp 366 395 1429
intro 1430
dne 1431
mp 582 395 1432
intro 1433
gen 1434
mp 369 395 1435
intro 1436
dne 1437
mp 571 395 1438
intro 1439
gen 1440
mp 372 395 1441
intro 1442
dne 1443
intro 1444
intro 1445
intro 1446
intro 1447
gen 1448
gen 1449
gen 1450
mp 394 561 1451
intro 1452
= 1 102
refl 17
law 1455
subst 1454 17 199 395 1456
* 215 17
s 1458
+ 1459 1
+ 215 211
+ 1461 802
= 1460 1462
imp 1463 89
all 1464
imp 1465 89
= 1 17
refl 5
law 1468
subst 1467 5 200 395 1469
= 1 5
refl 1
law 1472
subst 1471 1 242 395 1473
* 231 242
s 1475
+ 1476 0
* 199 242
+ 231 1478
* 200 242
+ 1479 1480
= 1477 1481
+ 1476 1
= 1483 1481
imp 1484 89
spec 1485 0 395
= 1477 1
+ 51 51
+ 51 1488
+ 51 1489
+ 51 1490
+ 51 1491
+ 51 1492
+ 51 1493
+ 51 1494
+ 51 1495
+ 51 1496
+ 51 1497
+ 51 1498
+ 51 1499
+ 51 1500
+ 51 1501
+ 51 1502
+ 51 1503
+ 51 1504
+ 51 1505
+ 51 1506
+ 51 1507
+ 51 1508
+ 51 1509
+ 51 1510
+ 51 1511
+ 51 1512
+ 51 1513
+ 51 1514
+ 51 1515
+ 51 1516
= 1 1481
= 1481 1
+ 1502 1501
= 1520 1
+ 1501 1501
+ 51 1522
= 1523 250
= 1522 1
+ 1500 1501
+ 51 1526
= 1527 250
= 1526 1
+ 1499 1501
+ 51 1530
= 1531 250
= 1530 1
+ 1498 1501
+ 51 1534
= 1535 250
= 1534 1
+ 1497 1501
+ 51 1538
= 1539 250
= 1538 1
+ 1496 1501
+ 51 1542
= 1543 250
= 1542 1
+ 1495 1501
+ 51 1546
= 1547 250
= 1546 1
+ 1494 1501
+ 51 1550
= 1551 250
= 1550 1
+ 1493 1501
+ 51 1554
= 1555 250
= 1554 1
+ 1492 1501
+ 51 1558
= 1559 250
= 1558 1
+ 1491 1501
+ 51 1562
= 1563 250
= 1562 1
+ 1490 1501
+ 51 1566
= 1567 250
= 1566 1
+ 1489 1501
+ 51 1570
= 1571 250
= 1570 1
+ 1488 1501
+ 51 1574
= 1575 250
+ 1488 1
+ 51 250
= 1577 1578
+ 51 5
+ 1580 1
+ 51 8
= 1581 1582
all 1583
spec 23 51 395
spec 1584 51 1585
spec 1579 1501 1586
refl 1575
law 1588
subst 1576 1574 1503 1587 1589
+ 1489 1
+ 51 1577
= 1591 1592
spec 1584 1488 1585
spec 1593 1501 1594
subst 1573 1575 1504 1590 1595
refl 1571
law 1597
subst 1572 1570 1504 1596 1598
+ 1490 1
+ 51 1591
= 1600 1601
spec 1584 1489 1585
spec 1602 1501 1603
subst 1569 1571 1505 1599 1604
refl 1567
law 1606
subst 1568 1566 1505 1605 1607
+ 1491 1
+ 51 1600
= 1609 1610
spec 1584 1490 1585
spec 1611 1501 1612
subst 1565 1567 1506 1608 1613
refl 1563
law 1615
subst 1564 1562 1506 1614 1616
+ 1492 1
+ 51 1609
= 1618 1619
spec 1584 1491 1585
spec 1620 1501 1621
subst 1561 1563 1507 1617 1622
refl 1559
law 1624
subst 1560 1558 1507 1623 1625
+ 1493 1
+ 51 1618
= 1627 1628
spec 1584 1492 1585
spec 1629 1501 1630
subst 1557 1559 1508 1626 1631
refl 1555
law 1633
subst 1556 1554 1508 1632 1634
+ 1494 1
+ 51 1627
= 1636 1637
spec 1584 1493 1585
spec 1638 1501 1639
subst 1553 1555 1509 1635 1640
refl 1551
law 1642
subst 1552 1550 1509 1641 1643
+ 1495 1
+ 51 1636
= 1645 1646
spec 1584 1494 1585
spec 1647 1501 1648
subst 1549 1551 1510 1644 1649
refl 1547
law 1651
subst 1548 1546 1510 1650 1652
+ 1496 1
+ 51 1645
= 1654 1655
spec 1584 1495 1585
spec 1656 1501 1657
subst 1545 1547 1511 1653 1658
refl 1543
law 1660
subst 1544 1542 1511 1659 1661
+ 1497 1
+ 51 1654
= 1663 1664
spec 1584 1496 1585
spec 1665 1501 1666
subst 1541 1543 1512 1662 1667
refl 1539
law 1669
subst 1540 1538 1512 1668 1670
+ 1498 1
+ 51 1663
= 1672 1673
spec 1584 1497 1585
spec 1674 1501 1675
subst 1537 1539 1513 1671 1676
refl 1535
law 1678
subst 1536 1534 1513 1677 1679
+ 1499 1
+ 51 1672
= 1681 1682
spec 1584 1498 1585
spec 1683 1501 1684
subst 1533 1535 1514 1680 1685
refl 1531
law 1687
subst 1532 1530 1514 1686 1688
+ 1500 1
+ 51 1681
= 1690 1691
spec 1584 1499 1585
spec 1692 1501 1693
subst 1529 1531 1515 1689 1694
refl 1527
law 1696
subst 1528 1526 1515 1695 1697
+ 1501 1
+ 51 1690
= 1699 1700
spec 1584 1500 1585
spec 1701 1501 1702
subst 1525 1527 1516 1698 1703
refl 1523
law 1705
subst 1524 1522 1516 1704 1706
+ 1502 1
+ 51 1699
= 1708 1709
spec 1584 1501 1585
spec 1710 1501 1711
subst 1521 1523 1517 1707 1712
+ 1502 1480
= 1714 1708
= 1480 1
* 1489 1491
= 1717 1
+ 1491 1496
= 1719 1
+ 1490 1496
+ 51 1721
= 1722 250
= 1721 1
+ 1489 1496
+ 51 1725
= 1726 250
= 1725 1
+ 1488 1496
+ 51 1729
= 1730 250
spec 1579 1496 1586
refl 1730
law 1733
subst 1731 1729 1498 1732 1734
spec 1593 1496 1594
subst 1728 1730 1499 1735 1736
refl 1726
law 1738
subst 1727 1725 1499 1737 1739
spec 1602 1496 1603
subst 1724 1726 1500 1740 1741
refl 1722
law 1743
subst 1723 1721 1500 1742 1744
spec 1611 1496 1612
subst 1720 1722 1501 1745 1746
* 51 1491
* 1488 1491
+ 1748 1749
= 1750 1
+ 1491 1749
= 1752 1609
= 1749 1
+ 1491 1491
= 1755 1
+ 1490 1491
+ 51 1757
= 1758 250
= 1757 1
+ 1489 1491
+ 51 1761
= 1762 250
= 1761 1
+ 1488 1491
+ 51 1765
= 1766 250
spec 1579 1491 1586
refl 1766
law 1769
subst 1767 1765 1493 1768 1770
spec 1593 1491 1594
subst 1764 1766 1494 1771 1772
refl 1762
law 1774
subst 1763 1761 1494 1773 1775
spec 1602 1491 1603
subst 1760 1762 1495 1776 1777
refl 1758
law 1779
subst 1759 1757 1495 1778 1780
spec 1611 1491 1612
subst 1756 1758 1496 1781 1782
+ 1748 1748
= 1784 1
+ 1491 1748
= 1786 1609
= 1748 1
* 51 51
* 51 1490
+ 1789 1790
= 1791 1
+ 51 1790
= 1793 250
= 1790 1
* 51 1489
+ 1789 1796
= 1797 1
+ 51 1796
= 1799 250
= 1796 1
* 51 1488
+ 1789 1802
= 1803 1
+ 51 1802
= 1805 250
= 1802 1
+ 1789 1789
= 1808 1
+ 51 1789
= 1810 250
spec 56 51 395
refl 1810
law 1813
subst 1811 1789 51 1812 1814
+ 1 1789
= 1808 1816
refl 1808
law 1818
subst 1817 1789 51 1812 1819
subst 1809 1810 1488 1815 1820
* 51 250
+ 1789 55
= 1822 1823
* 51 8
* 51 5
+ 1826 55
= 1825 1827
all 1828
spec 74 51 395
spec 1829 51 1830
spec 1824 51 1831
subst 1807 1808 1488 1821 1832
refl 1805
law 1834
subst 1806 1802 1488 1833 1835
+ 1 1802
= 1803 1837
refl 1803
law 1839
subst 1838 1789 51 1812 1840
subst 1804 1805 1489 1836 1841
spec 1824 1488 1831
subst 1801 1803 1489 1842 1843
refl 1799
law 1845
subst 1800 1796 1489 1844 1846
+ 1 1796
= 1797 1848
refl 1797
law 1850
subst 1849 1789 51 1812 1851
subst 1798 1799 1490 1847 1852
spec 1824 1489 1831
subst 1795 1797 1490 1853 1854
refl 1793
law 1856
subst 1794 1790 1490 1855 1857
+ 1 1790
= 1791 1859
refl 1791
law 1861
subst 1860 1789 51 1812 1862
subst 1792 1793 1491 1858 1863
spec 1824 1490 1831
subst 1788 1791 1491 1864 1865
refl 1786
law 1867
subst 1787 1748 1491 1866 1868
+ 1 1748
= 1784 1870
refl 1784
law 1872
subst 1871 1748 1491 1866 1873
subst 1785 1786 1755 1869 1874
* 1488 1
+ 55 55
= 1876 1877
* 1580 1
+ 55 59
= 1879 1880
all 1881
spec 80 51 395
spec 1882 51 1883
spec 1878 1491 1884
subst 1754 1784 1755 1875 1885
subst 1754 1755 1496 1783 1886
refl 1752
law 1888
subst 1753 1749 1496 1887 1889
+ 1 1749
= 1750 1891
refl 1750
law 1893
subst 1892 1748 1491 1866 1894
subst 1751 1752 1719 1890 1895
* 1489 1
+ 55 1876
= 1897 1898
spec 1882 1488 1883
spec 1899 1491 1900
subst 1718 1750 1719 1896 1901
subst 1718 1719 1501 1747 1902
* 1489 242
= 1904 1897
= 242 1
+ 1490 51
= 1907 1
+ 1489 51
+ 51 1909
= 1910 250
= 1909 1
+ 1488 51
+ 51 1913
= 1914 250
spec 1579 51 1586
refl 1914
law 1917
subst 1915 1913 1489 1916 1918
spec 1593 51 1594
subst 1912 1914 1490 1919 1920
refl 1910
law 1922
subst 1911 1909 1490 1921 1923
spec 1602 51 1603
subst 1908 1910 1491 1924 1925
s 1490
= 1 1907
+ 1490 0
s 1929
= 1930 144
add0 1490
law 1932
refl 1930
law 1934
subst 1931 1929 1490 1933 1935
addS 1490 0
law 1937
subst 1908 1930 1927 1936 1938
refl 1907
law 1940
subst 1928 1907 1927 1939 1941
= 242 144
= 222 1
s 1489
= 1 1909
+ 1489 0
s 1947
= 1948 144
add0 1489
law 1950
refl 1948
law 1952
subst 1949 1947 1489 1951 1953
addS 1489 0
law 1955
subst 1912 1948 1945 1954 1956
refl 1909
law 1958
subst 1946 1909 1945 1957 1959
= 222 144
= 200 1
s 1488
= 1 1913
= 1913 1
+ 1488 0
s 1966
= 1967 144
add0 1488
law 1969
refl 1967
law 1971
subst 1968 1966 1488 1970 1972
addS 1488 0
law 1974
subst 1965 1967 1963 1973 1975
refl 1913
law 1977
subst 1964 1913 1963 1976 1978
= 200 144
= 1 1488
= 1488 1
+ 51 0
s 1983
= 1984 144
add0 51
law 1986
refl 1984
law 1988
subst 1985 1983 51 1987 1989
addS 51 0
law 1991
subst 1982 1984 199 1990 1992
refl 1488
law 1994
subst 1981 1488 199 1993 1995
refl 200
law 1997
subst 1980 199 1488 1996 1998
subst 1962 1963 1913 1979 1999
subst 1962 1913 1489 1916 2000
refl 222
law 2002
subst 1961 200 1489 2001 2003
subst 1944 1945 1909 1960 2004
subst 1944 1909 1490 1921 2005
refl 242
law 2007
subst 1943 222 1490 2006 2008
subst 1906 1927 1907 1942 2009
subst 1906 1907 1491 1926 2010
refl 1904
law 2012
subst 1905 242 1491 2011 2013
* 1 242
= 1480 2015
refl 1480
law 2017
subst 2016 200 1489 2001 2018
subst 1716 1904 1717 2014 2019
subst 1716 1717 1501 1903 2020
refl 1714
law 2022
subst 1715 1480 1501 2021 2023
+ 1 1480
= 1481 2025
= 1479 1
+ 1492 1496
= 2028 1
+ 51 1719
= 2030 250
refl 2030
law 2032
subst 2031 1719 1501 1747 2033
spec 1620 1496 1621
subst 2029 2030 1502 2034 2035
+ 1492 1478
= 2037 1618
= 1478 1
* 1488 242
= 2040 1876
refl 2040
law 2042
subst 2041 242 1491 2011 2043
= 1478 2015
refl 1478
law 2046
subst 2045 199 1488 1996 2047
subst 2039 2040 1749 2044 2048
subst 2039 1749 1496 1887 2049
refl 2037
law 2051
subst 2038 1478 1496 2050 2052
+ 1 1478
= 1479 2054
= 231 1
* 1488 1489
= 2057 1
+ 1489 1489
= 2059 1
+ 1488 1489
+ 51 2061
= 2062 250
spec 1579 1489 1586
refl 2062
law 2065
subst 2063 2061 1491 2064 2066
spec 1593 1489 1594
subst 2060 2062 1492 2067 2068
+ 1796 1796
= 2070 1
+ 1489 1796
= 2072 1591
refl 2072
law 2074
subst 2073 1796 1489 1844 2075
= 2070 1848
refl 2070
law 2078
subst 2077 1796 1489 1844 2079
subst 2071 2072 2059 2076 2080
spec 1878 1489 1884
subst 2058 2070 2059 2081 2082
subst 2058 2059 1492 2069 2083
* 1488 200
= 2085 1876
refl 2085
law 2087
subst 2086 200 1489 2001 2088
* 1 200
= 231 2090
refl 231
law 2092
subst 2091 199 1488 1996 2093
subst 2056 2085 2057 2089 2094
subst 2056 2057 1492 2084 2095
refl 1479
law 2097
subst 2055 231 1492 2096 2098
subst 2027 2037 2028 2053 2099
subst 2027 2028 1502 2036 2100
refl 1481
law 2102
subst 2026 1479 1502 2101 2103
subst 1519 1714 1520 2024 2104
subst 1519 1520 1517 1713 2105
subst 1518 1481 1517 2106 2103
+ 1517 0
add0 1517
law 2109
+ 1 0
= 1477 2111
= 1476 1
+ 1516 51
= 2114 1
+ 1515 51
+ 51 2116
= 2117 250
= 2116 1
+ 1514 51
+ 51 2120
= 2121 250
= 2120 1
+ 1513 51
+ 51 2124
= 2125 250
= 2124 1
+ 1512 51
+ 51 2128
= 2129 250
= 2128 1
+ 1511 51
+ 51 2132
= 2133 250
= 2132 1
+ 1510 51
+ 51 2136
= 2137 250
= 2136 1
+ 1509 51
+ 51 2140
= 2141 250
= 2140 1
+ 1508 51
+ 51 2144
= 2145 250
= 2144 1
+ 1507 51
+ 51 2148
= 2149 250
= 2148 1
+ 1506 51
+ 51 2152
= 2153 250
= 2152 1
+ 1505 51
+ 51 2156
= 2157 250
= 2156 1
+ 1504 51
+ 51 2160
= 2161 250
= 2160 1
+ 1503 51
+ 51 2164
= 2165 250
= 2164 1
+ 1502 51
+ 51 2168
= 2169 250
= 2168 1
+ 1501 51
+ 51 2172
= 2173 250
= 2172 1
+ 1500 51
+ 51 2176
= 2177 250
= 2176 1
+ 1499 51
+ 51 2180
= 2181 250
= 2180 1
+ 1498 51
+ 51 2184
= 2185 250
= 2184 1
+ 1497 51
+ 51 2188
= 2189 250
= 2188 1
+ 1496 51
+ 51 2192
= 2193 250
= 2192 1
+ 1495 51
+ 51 2196
= 2197 250
= 2196 1
+ 1494 51
+ 51 2200
= 2201 250
= 2200 1
+ 1493 51
+ 51 2204
= 2205 250
= 2204 1
+ 1492 51
+ 51 2208
= 2209 250
= 2208 1
+ 1491 51
+ 51 2212
= 2213 250
= 2212 1
+ 51 1907
= 2216 250
refl 2216
law 2218
subst 2217 1907 1491 1926 2219
spec 1611 51 1612
subst 2215 2216 1492 2220 2221
refl 2213
law 2223
subst 2214 2212 1492 2222 2224
spec 1620 51 1621
subst 2211 2213 1493 2225 2226
refl 2209
law 2228
subst 2210 2208 1493 2227 2229
spec 1629 51 1630
subst 2207 2209 1494 2230 2231
refl 2205
law 2233
subst 2206 2204 1494 2232 2234
spec 1638 51 1639
subst 2203 2205 1495 2235 2236
refl 2201
law 2238
subst 2202 2200 1495 2237 2239
spec 1647 51 1648
subst 2199 2201 1496 2240 2241
refl 2197
law 2243
subst 2198 2196 1496 2242 2244
spec 1656 51 1657
subst 2195 2197 1497 2245 2246
refl 2193
law 2248
subst 2194 2192 1497 2247 2249
spec 1665 51 1666
subst 2191 2193 1498 2250 2251
refl 2189
law 2253
subst 2190 2188 1498 2252 2254
spec 1674 51 1675
subst 2187 2189 1499 2255 2256
refl 2185
law 2258
subst 2186 2184 1499 2257 2259
spec 1683 51 1684
subst 2183 2185 1500 2260 2261
refl 2181
law 2263
subst 2182 2180 1500 2262 2264
spec 1692 51 1693
subst 2179 2181 1501 2265 2266
refl 2177
law 2268
subst 2178 2176 1501 2267 2269
spec 1701 51 1702
subst 2175 2177 1502 2270 2271
refl 2173
law 2273
subst 2174 2172 1502 2272 2274
spec 1710 51 1711
subst 2171 2173 1503 2275 2276
refl 2169
law 2278
subst 2170 2168 1503 2277 2279
+ 1503 1
+ 51 1708
= 2281 2282
spec 1584 1502 1585
spec 2283 51 2284
subst 2167 2169 1504 2280 2285
refl 2165
law 2287
subst 2166 2164 1504 2286 2288
+ 1504 1
+ 51 2281
= 2290 2291
spec 1584 1503 1585
spec 2292 51 2293
subst 2163 2165 1505 2289 2294
refl 2161
law 2296
subst 2162 2160 1505 2295 2297
+ 1505 1
+ 51 2290
= 2299 2300
spec 1584 1504 1585
spec 2301 51 2302
subst 2159 2161 1506 2298 2303
refl 2157
law 2305
subst 2158 2156 1506 2304 2306
+ 1506 1
+ 51 2299
= 2308 2309
spec 1584 1505 1585
spec 2310 51 2311
subst 2155 2157 1507 2307 2312
refl 2153
law 2314
subst 2154 2152 1507 2313 2315
+ 1507 1
+ 51 2308
= 2317 2318
spec 1584 1506 1585
spec 2319 51 2320
subst 2151 2153 1508 2316 2321
refl 2149
law 2323
subst 2150 2148 1508 2322 2324
+ 1508 1
+ 51 2317
= 2326 2327
spec 1584 1507 1585
spec 2328 51 2329
subst 2147 2149 1509 2325 2330
refl 2145
law 2332
subst 2146 2144 1509 2331 2333
+ 1509 1
+ 51 2326
= 2335 2336
spec 1584 1508 1585
spec 2337 51 2338
subst 2143 2145 1510 2334 2339
refl 2141
law 2341
subst 2142 2140 1510 2340 2342
+ 1510 1
+ 51 2335
= 2344 2345
spec 1584 1509 1585
spec 2346 51 2347
subst 2139 2141 1511 2343 2348
refl 2137
law 2350
subst 2138 2136 1511 2349 2351
+ 1511 1
+ 51 2344
= 2353 2354
spec 1584 1510 1585
spec 2355 51 2356
subst 2135 2137 1512 2352 2357
refl 2133
law 2359
subst 2134 2132 1512 2358 2360
+ 1512 1
+ 51 2353
= 2362 2363
spec 1584 1511 1585
spec 2364 51 2365
subst 2131 2133 1513 2361 2366
refl 2129
law 2368
subst 2130 2128 1513 2367 2369
+ 1513 1
+ 51 2362
= 2371 2372
spec 1584 1512 1585
spec 2373 51 2374
subst 2127 2129 1514 2370 2375
refl 2125
law 2377
subst 2126 2124 1514 2376 2378
+ 1514 1
+ 51 2371
= 2380 2381
spec 1584 1513 1585
spec 2382 51 2383
subst 2123 2125 1515 2379 2384
refl 2121
law 2386
subst 2122 2120 1515 2385 2387
+ 1515 1
+ 51 2380
= 2389 2390
spec 1584 1514 1585
spec 2391 51 2392
subst 2119 2121 1516 2388 2393
refl 2117
law 2395
subst 2118 2116 1516 2394 2396
+ 1516 1
+ 51 2389
= 2398 2399
spec 1584 1515 1585
spec 2400 51 2401
subst 2115 2117 1517 2397 2402
s 1516
= 1 2114
+ 1516 0
s 2406
= 2407 144
add0 1516
law 2409
refl 2407
law 2411
subst 2408 2406 1516 2410 2412
addS 1516 0
law 2414
subst 2115 2407 2404 2413 2415
refl 2114
law 2417
subst 2405 2114 2404 2416 2418
= 1476 144
= 1475 1
* 1492 1491
= 2422 1
+ 1491 1511
= 2424 1
+ 1490 1511
+ 51 2426
= 2427 250
= 2426 1
+ 1489 1511
+ 51 2430
= 2431 250
= 2430 1
+ 1488 1511
+ 51 2434
= 2435 250
spec 1579 1511 1586
refl 2435
law 2438
subst 2436 2434 1513 2437 2439
spec 1593 1511 1594
subst 2433 2435 1514 2440 2441
refl 2431
law 2443
subst 2432 2430 1514 2442 2444
spec 1602 1511 1603
subst 2429 2431 1515 2445 2446
refl 2427
law 2448
subst 2428 2426 1515 2447 2449
spec 1611 1511 1612
subst 2425 2427 1516 2450 2451
* 1491 1491
+ 1748 2453
= 2454 1
+ 1491 2453
= 2456 1609
= 2453 1
+ 1491 1506
= 2459 1
+ 1490 1506
+ 51 2461
= 2462 250
= 2461 1
+ 1489 1506
+ 51 2465
= 2466 250
= 2465 1
+ 1488 1506
+ 51 2469
= 2470 250
spec 1579 1506 1586
refl 2470
law 2473
subst 2471 2469 1508 2472 2474
spec 1593 1506 1594
subst 2468 2470 1509 2475 2476
refl 2466
law 2478
subst 2467 2465 1509 2477 2479
spec 1602 1506 1603
subst 2464 2466 1510 2480 2481
refl 2462
law 2483
subst 2463 2461 1510 2482 2484
spec 1611 1506 1612
subst 2460 2462 1511 2485 2486
* 1490 1491
+ 1748 2488
= 2489 1
+ 1491 2488
= 2491 1609
= 2488 1
+ 1748 1717
= 2494 1
+ 1491 1717
= 2496 1609
refl 2496
law 2498
subst 2497 1717 1501 1903 2499
+ 1 1717
= 2494 2501
refl 2494
law 2503
subst 2502 1748 1491 1866 2504
subst 2495 2496 1562 2500 2505
* 1490 1
+ 55 1897
= 2507 2508
spec 1882 1489 1883
spec 2509 1491 2510
subst 2493 2494 1562 2506 2511
subst 2493 1562 1506 1614 2512
refl 2491
law 2514
subst 2492 2488 1506 2513 2515
+ 1 2488
= 2489 2517
refl 2489
law 2519
subst 2518 1748 1491 1866 2520
subst 2490 2491 2459 2516 2521
* 1491 1
+ 55 2507
= 2523 2524
spec 1882 1490 1883
spec 2525 1491 2526
subst 2458 2489 2459 2522 2527
subst 2458 2459 1511 2487 2528
refl 2456
law 2530
subst 2457 2453 1511 2529 2531
+ 1 2453
= 2454 2533
refl 2454
law 2535
subst 2534 1748 1491 1866 2536
subst 2455 2456 2424 2532 2537
* 1492 1
+ 55 2523
= 2539 2540
spec 1882 1491 1883
spec 2541 1491 2542
subst 2423 2454 2424 2538 2543
subst 2423 2424 1516 2452 2544
* 1492 242
= 2546 2539
refl 2546
law 2548
subst 2547 242 1491 2011 2549
= 1475 2015
refl 1475
law 2552
subst 2551 231 1492 2096 2553
subst 2421 2546 2422 2550 2554
subst 2421 2422 1516 2545 2555
refl 1476
law 2557
subst 2420 1475 1516 2556 2558
subst 2113 2404 2114 2419 2559
subst 2113 2114 1517 2403 2560
refl 1477
law 2562
subst 2112 1476 1517 2561 2563
subst 1487 2108 1517 2110 2564
subst 1487 1517 1481 2107 2565
mp 1482 1486 2566
intro 2567
subst 241 242 1 1474 2568
subst 1466 200 5 1470 2569
subst 821 199 17 1457 2570
intro 2571
mp 288 395 395
intro 2573
intro 2574
mp 290 395 2575
intro 2576
dne 2577
mp 288 2572 2578
intro 2579
mp 271 395 395
intro 2581
intro 2582
mp 290 395 2583
intro 2584
dne 2585
mp 271 2580 2586
intro 2587
mp 291 395 395
intro 2589
intro 2590
mp 293 395 2591
intro 2592
dne 2593
mp 291 2588 2594
intro 2595
mp 265 395 395
intro 2597
intro 2598
mp 293 395 2599
intro 2600
dne 2601
mp 265 2596 2602
intro 2603
mp 294 2604 395
intro 2605
mp 294 2606 395
intro 2607
mp 287 395 395
mp 294 2608 2609
mp 196 395 2610
intro 2611
subst 1471 1 222 395 1473
* 231 222
s 2614
+ 2615 51
* 199 222
+ 231 2617
* 200 222
+ 2618 2619
= 2616 2620
+ 2615 1
= 2622 2620
imp 2623 89
spec 2624 51 395
= 2616 1
= 1 2620
= 2620 1
+ 1500 1498
= 2629 1
+ 1499 1498
+ 51 2631
= 2632 250
= 2631 1
+ 1498 1498
+ 51 2635
= 2636 250
= 2635 1
+ 1497 1498
+ 51 2639
= 2640 250
= 2639 1
+ 1496 1498
+ 51 2643
= 2644 250
= 2643 1
+ 1495 1498
+ 51 2647
= 2648 250
= 2647 1
+ 1494 1498
+ 51 2651
= 2652 250
= 2651 1
+ 1493 1498
+ 51 2655
= 2656 250
= 2655 1
+ 1492 1498
+ 51 2659
= 2660 250
= 2659 1
+ 1491 1498
+ 51 2663
= 2664 250
= 2663 1
+ 1490 1498
+ 51 2667
= 2668 250
= 2667 1
+ 1489 1498
+ 51 2671
= 2672 250
= 2671 1
+ 1488 1498
+ 51 2675
= 2676 250
spec 1579 1498 1586
refl 2676
law 2679
subst 2677 2675 1500 2678 2680
spec 1593 1498 1594
subst 2674 2676 1501 2681 2682
refl 2672
law 2684
subst 2673 2671 1501 2683 2685
spec 1602 1498 1603
subst 2670 2672 1502 2686 2687
refl 2668
law 2689
subst 2669 2667 1502 2688 2690
spec 1611 1498 1612
subst 2666 2668 1503 2691 2692
refl 2664
law 2694
subst 2665 2663 1503 2693 2695
spec 1620 1498 1621
subst 2662 2664 1504 2696 2697
refl 2660
law 2699
subst 2661 2659 1504 2698 2700
spec 1629 1498 1630
subst 2658 2660 1505 2701 2702
refl 2656
law 2704
subst 2657 2655 1505 2703 2705
spec 1638 1498 1639
subst 2654 2656 1506 2706 2707
refl 2652
law 2709
subst 2653 2651 1506 2708 2710
spec 1647 1498 1648
subst 2650 2652 1507 2711 2712
refl 2648
law 2714
subst 2649 2647 1507 2713 2715
spec 1656 1498 1657
subst 2646 2648 1508 2716 2717
refl 2644
law 2719
subst 2645 2643 1508 2718 2720
spec 1665 1498 1666
subst 2642 2644 1509 2721 2722
refl 2640
law 2724
subst 2641 2639 1509 2723 2725
spec 1674 1498 1675
subst 2638 2640 1510 2726 2727
refl 2636
law 2729
subst 2637 2635 1510 2728 2730
spec 1683 1498 1684
subst 2634 2636 1511 2731 2732
refl 2632
law 2734
subst 2633 2631 1511 2733 2735
spec 1692 1498 1693
subst 2630 2632 1512 2736 2737
+ 1500 2619
= 2739 1690
= 2619 1
* 1489 1490
= 2742 1
+ 1490 1494
= 2744 1
+ 1489 1494
+ 51 2746
= 2747 250
= 2746 1
+ 1488 1494
+ 51 2750
= 2751 250
spec 1579 1494 1586
refl 2751
law 2754
subst 2752 2750 1496 2753 2755
spec 1593 1494 1594
subst 2749 2751 1497 2756 2757
refl 2747
law 2759
subst 2748 2746 1497 2758 2760
spec 1602 1494 1603
subst 2745 2747 1498 2761 2762
* 1488 1490
+ 1790 2764
= 2765 1
+ 1490 2764
= 2767 1600
= 2764 1
+ 1490 1490
= 2770 1
+ 1489 1490
+ 51 2772
= 2773 250
= 2772 1
+ 1488 1490
+ 51 2776
= 2777 250
spec 1579 1490 1586
refl 2777
law 2780
subst 2778 2776 1492 2779 2781
spec 1593 1490 1594
subst 2775 2777 1493 2782 2783
refl 2773
law 2785
subst 2774 2772 1493 2784 2786
spec 1602 1490 1603
subst 2771 2773 1494 2787 2788
+ 1790 1790
= 2790 1
+ 1490 1790
= 2792 1600
refl 2792
law 2794
subst 2793 1790 1490 1855 2795
= 2790 1859
refl 2790
law 2798
subst 2797 1790 1490 1855 2799
subst 2791 2792 2770 2796 2800
spec 1878 1490 1884
subst 2769 2790 2770 2801 2802
subst 2769 2770 1494 2789 2803
refl 2767
law 2805
subst 2768 2764 1494 2804 2806
+ 1 2764
= 2765 2808
refl 2765
law 2810
subst 2809 1790 1490 1855 2811
subst 2766 2767 2744 2807 2812
spec 1899 1490 1900
subst 2743 2765 2744 2813 2814
subst 2743 2744 1498 2763 2815
* 1489 222
= 2817 1897
refl 2817
law 2819
subst 2818 222 1490 2006 2820
* 1 222
= 2619 2822
refl 2619
law 2824
subst 2823 200 1489 2001 2825
subst 2741 2817 2742 2821 2826
subst 2741 2742 1498 2816 2827
refl 2739
law 2829
subst 2740 2619 1498 2828 2830
+ 1 2619
= 2620 2832
= 2618 1
+ 1492 1494
= 2835 1
+ 1491 1494
+ 51 2837
= 2838 250
= 2837 1
+ 51 2744
= 2841 250
refl 2841
law 2843
subst 2842 2744 1498 2763 2844
spec 1611 1494 1612
subst 2840 2841 1499 2845 2846
refl 2838
law 2848
subst 2839 2837 1499 2847 2849
spec 1620 1494 1621
subst 2836 2838 1500 2850 2851
+ 1492 2617
= 2853 1618
= 2617 1
* 1488 222
= 2856 1876
refl 2856
law 2858
subst 2857 222 1490 2006 2859
= 2617 2822
refl 2617
law 2862
subst 2861 199 1488 1996 2863
subst 2855 2856 2764 2860 2864
subst 2855 2764 1494 2804 2865
refl 2853
law 2867
subst 2854 2617 1494 2866 2868
+ 1 2617
= 2618 2870
refl 2618
law 2872
subst 2871 231 1492 2096 2873
subst 2834 2853 2835 2869 2874
subst 2834 2835 1500 2852 2875
refl 2620
law 2877
subst 2833 2618 1500 2876 2878
subst 2628 2739 2629 2831 2879
subst 2628 2629 1512 2738 2880
subst 2627 2620 1512 2881 2878
+ 1 51
= 2616 2883
= 2615 1
s 1510
= 1 2136
+ 1510 0
s 2888
= 2889 144
add0 1510
law 2891
refl 2889
law 2893
subst 2890 2888 1510 2892 2894
addS 1510 0
law 2896
subst 2139 2889 2886 2895 2897
refl 2136
law 2899
subst 2887 2136 2886 2898 2900
= 2615 144
= 2614 1
* 1492 1490
= 2904 1
* 1491 1490
+ 1790 2906
= 2907 1
+ 1490 2906
= 2909 1600
= 2906 1
+ 1490 1502
= 2912 1
+ 1489 1502
+ 51 2914
= 2915 250
= 2914 1
+ 1488 1502
+ 51 2918
= 2919 250
spec 1579 1502 1586
refl 2919
law 2922
subst 2920 2918 1504 2921 2923
spec 1593 1502 1594
subst 2917 2919 1505 2924 2925
refl 2915
law 2927
subst 2916 2914 1505 2926 2928
spec 1602 1502 1603
subst 2913 2915 1506 2929 2930
* 1490 1490
+ 1790 2932
= 2933 1
+ 1490 2932
= 2935 1600
= 2932 1
+ 1790 2742
= 2938 1
+ 1490 2742
= 2940 1600
refl 2940
law 2942
subst 2941 2742 1498 2816 2943
+ 1 2742
= 2938 2945
refl 2938
law 2947
subst 2946 1790 1490 1855 2948
subst 2939 2940 2667 2944 2949
spec 2509 1490 2510
subst 2937 2938 2667 2950 2951
subst 2937 2667 1502 2688 2952
refl 2935
law 2954
subst 2936 2932 1502 2953 2955
+ 1 2932
= 2933 2957
refl 2933
law 2959
subst 2958 1790 1490 1855 2960
subst 2934 2935 2912 2956 2961
spec 2525 1490 2526
subst 2911 2933 2912 2962 2963
subst 2911 2912 1506 2931 2964
refl 2909
law 2966
subst 2910 2906 1506 2965 2967
+ 1 2906
= 2907 2969
refl 2907
law 2971
subst 2970 1790 1490 1855 2972
subst 2908 2909 2461 2968 2973
spec 2541 1490 2542
subst 2905 2907 2461 2974 2975
subst 2905 2461 1510 2482 2976
* 1492 222
= 2978 2539
refl 2978
law 2980
subst 2979 222 1490 2006 2981
= 2614 2822
refl 2614
law 2984
subst 2983 231 1492 2096 2985
subst 2903 2978 2904 2982 2986
subst 2903 2904 1510 2977 2987
refl 2615
law 2989
subst 2902 2614 1510 2988 2990
subst 2885 2886 2136 2901 2991
subst 2885 2136 1511 2349 2992
refl 2616
law 2994
subst 2884 2615 1511 2993 2995
subst 2626 2132 1512 2358 2996
subst 2626 1512 2620 2882 2997
mp 2621 2625 2998
intro 2999
subst 241 222 1 2613 3000
subst 1466 200 5 1470 3001
subst 821 199 17 1457 3002
intro 3003
mp 280 395 395
intro 3005
intro 3006
mp 282 395 3007
intro 3008
dne 3009
mp 280 3004 3010
intro 3011
mp 282 395 2583
intro 3013
dne 3014
mp 271 3012 3015
intro 3016
mp 283 395 395
intro 3018
intro 3019
mp 285 395 3020
intro 3021
dne 3022
mp 283 3017 3023
intro 3024
mp 285 395 2599
intro 3026
dne 3027
mp 265 3025 3028
intro 3029
mp 286 3030 395
mp 196 395 3031
intro 3032
mp 287 2612 3033
intro 3034
dne 3035
intro 3036
mp 279 395 395
mp 295 3037 3038
mp 196 395 3039
intro 3040
subst 1471 1 200 395 1473
* 231 200
s 3043
+ 3044 199
+ 231 231
* 200 200
+ 3046 3047
= 3045 3048
+ 3044 1
= 3050 3048
imp 3051 89
spec 3052 199 395
= 3045 1
= 1 3048
= 3048 1
+ 1498 1495
= 3057 1
+ 1497 1495
+ 51 3059
= 3060 250
= 3059 1
+ 1496 1495
+ 51 3063
= 3064 250
= 3063 1
+ 1495 1495
+ 51 3067
= 3068 250
= 3067 1
+ 1494 1495
+ 51 3071
= 3072 250
= 3071 1
+ 1493 1495
+ 51 3075
= 3076 250
= 3075 1
+ 1492 1495
+ 51 3079
= 3080 250
= 3079 1
+ 1491 1495
+ 51 3083
= 3084 250
= 3083 1
+ 1490 1495
+ 51 3087
= 3088 250
= 3087 1
+ 1489 1495
+ 51 3091
= 3092 250
= 3091 1
+ 1488 1495
+ 51 3095
= 3096 250
spec 1579 1495 1586
refl 3096
law 3099
subst 3097 3095 1497 3098 3100
spec 1593 1495 1594
subst 3094 3096 1498 3101 3102
refl 3092
law 3104
subst 3093 3091 1498 3103 3105
spec 1602 1495 1603
subst 3090 3092 1499 3106 3107
refl 3088
law 3109
subst 3089 3087 1499 3108 3110
spec 1611 1495 1612
subst 3086 3088 1500 3111 3112
refl 3084
law 3114
subst 3085 3083 1500 3113 3115
spec 1620 1495 1621
subst 3082 3084 1501 3116 3117
refl 3080
law 3119
subst 3081 3079 1501 3118 3120
spec 1629 1495 1630
subst 3078 3080 1502 3121 3122
refl 3076
law 3124
subst 3077 3075 1502 3123 3125
spec 1638 1495 1639
subst 3074 3076 1503 3126 3127
refl 3072
law 3129
subst 3073 3071 1503 3128 3130
spec 1647 1495 1648
subst 3070 3072 1504 3131 3132
refl 3068
law 3134
subst 3069 3067 1504 3133 3135
spec 1656 1495 1657
subst 3066 3068 1505 3136 3137
refl 3064
law 3139
subst 3065 3063 1505 3138 3140
spec 1665 1495 1666
subst 3062 3064 1506 3141 3142
refl 3060
law 3144
subst 3061 3059 1506 3143 3145
spec 1674 1495 1675
subst 3058 3060 1507 3146 3147
+ 1498 3047
= 3149 1672
= 3047 1
* 1489 1489
= 3152 1
+ 1489 1492
= 3154 1
+ 1488 1492
+ 51 3156
= 3157 250
spec 1579 1492 1586
refl 3157
law 3160
subst 3158 3156 1494 3159 3161
spec 1593 1492 1594
subst 3155 3157 1495 3162 3163
+ 1796 2057
= 3165 1
+ 1489 2057
= 3167 1591
refl 3167
law 3169
subst 3168 2057 1492 2084 3170
+ 1 2057
= 3165 3172
refl 3165
law 3174
subst 3173 1796 1489 1844 3175
subst 3166 3167 3154 3171 3176
spec 1899 1489 1900
subst 3153 3165 3154 3177 3178
subst 3153 3154 1495 3164 3179
* 1489 200
= 3181 1897
refl 3181
law 3183
subst 3182 200 1489 2001 3184
= 3047 2090
refl 3047
law 3187
subst 3186 200 1489 2001 3188
subst 3151 3181 3152 3185 3189
subst 3151 3152 1495 3180 3190
refl 3149
law 3192
subst 3150 3047 1495 3191 3193
+ 1 3047
= 3048 3195
= 3046 1
+ 1492 1492
= 3198 1
+ 1491 1492
+ 51 3200
= 3201 250
= 3200 1
+ 1490 1492
+ 51 3204
= 3205 250
= 3204 1
+ 51 3154
= 3208 250
refl 3208
law 3210
subst 3209 3154 1495 3164 3211
spec 1602 1492 1603
subst 3207 3208 1496 3212 3213
refl 3205
law 3215
subst 3206 3204 1496 3214 3216
spec 1611 1492 1612
subst 3203 3205 1497 3217 3218
refl 3201
law 3220
subst 3202 3200 1497 3219 3221
spec 1620 1492 1621
subst 3199 3201 1498 3222 3223
+ 1492 231
= 3225 1618
refl 3225
law 3227
subst 3226 231 1492 2096 3228
+ 1 231
= 3046 3230
refl 3046
law 3232
subst 3231 231 1492 2096 3233
subst 3197 3225 3198 3229 3234
subst 3197 3198 1498 3224 3235
refl 3048
law 3237
subst 3196 3046 1498 3236 3238
subst 3056 3149 3057 3194 3239
subst 3056 3057 1507 3148 3240
subst 3055 3048 1507 3241 3238
+ 1505 1488
= 3243 1
+ 1504 1488
+ 51 3245
= 3246 250
= 3245 1
+ 1503 1488
+ 51 3249
= 3250 250
= 3249 1
+ 1502 1488
+ 51 3253
= 3254 250
= 3253 1
+ 1501 1488
+ 51 3257
= 3258 250
= 3257 1
+ 1500 1488
+ 51 3261
= 3262 250
= 3261 1
+ 1499 1488
+ 51 3265
= 3266 250
= 3265 1
+ 1498 1488
+ 51 3269
= 3270 250
= 3269 1
+ 1497 1488
+ 51 3273
= 3274 250
= 3273 1
+ 1496 1488
+ 51 3277
= 3278 250
= 3277 1
+ 1495 1488
+ 51 3281
= 3282 250
= 3281 1
+ 1494 1488
+ 51 3285
= 3286 250
= 3285 1
+ 1493 1488
+ 51 3289
= 3290 250
= 3289 1
+ 1492 1488
+ 51 3293
= 3294 250
= 3293 1
+ 1491 1488
+ 51 3297
= 3298 250
= 3297 1
+ 1490 1488
+ 51 3301
= 3302 250
= 3301 1
+ 1489 1488
+ 51 3305
= 3306 250
= 3305 1
+ 1488 1488
+ 51 3309
= 3310 250
spec 1579 1488 1586
refl 3310
law 3313
subst 3311 3309 1490 3312 3314
spec 1593 1488 1594
subst 3308 3310 1491 3315 3316
refl 3306
law 3318
subst 3307 3305 1491 3317 3319
spec 1602 1488 1603
subst 3304 3306 1492 3320 3321
refl 3302
law 3323
subst 3303 3301 1492 3322 3324
spec 1611 1488 1612
subst 3300 3302 1493 3325 3326
refl 3298
law 3328
subst 3299 3297 1493 3327 3329
spec 1620 1488 1621
subst 3296 3298 1494 3330 3331
refl 3294
law 3333
subst 3295 3293 1494 3332 3334
spec 1629 1488 1630
subst 3292 3294 1495 3335 3336
refl 3290
law 3338
subst 3291 3289 1495 3337 3339
spec 1638 1488 1639
subst 3288 3290 1496 3340 3341
refl 3286
law 3343
subst 3287 3285 1496 3342 3344
spec 1647 1488 1648
subst 3284 3286 1497 3345 3346
refl 3282
law 3348
subst 3283 3281 1497 3347 3349
spec 1656 1488 1657
subst 3280 3282 1498 3350 3351
refl 3278
law 3353
subst 3279 3277 1498 3352 3354
spec 1665 1488 1666
subst 3276 3278 1499 3355 3356
refl 3274
law 3358
subst 3275 3273 1499 3357 3359
spec 1674 1488 1675
subst 3272 3274 1500 3360 3361
refl 3270
law 3363
subst 3271 3269 1500 3362 3364
spec 1683 1488 1684
subst 3268 3270 1501 3365 3366
refl 3266
law 3368
subst 3267 3265 1501 3367 3369
spec 1692 1488 1693
subst 3264 3266 1502 3370 3371
refl 3262
law 3373
subst 3263 3261 1502 3372 3374
spec 1701 1488 1702
subst 3260 3262 1503 3375 3376
refl 3258
law 3378
subst 3259 3257 1503 3377 3379
spec 1710 1488 1711
subst 3256 3258 1504 3380 3381
refl 3254
law 3383
subst 3255 3253 1504 3382 3384
spec 2283 1488 2284
subst 3252 3254 1505 3385 3386
refl 3250
law 3388
subst 3251 3249 1505 3387 3389
spec 2292 1488 2293
subst 3248 3250 1506 3390 3391
refl 3246
law 3393
subst 3247 3245 1506 3392 3394
spec 2301 1488 2302
subst 3244 3246 1507 3395 3396
+ 1505 199
= 3398 2299
refl 3398
law 3400
subst 3399 199 1488 1996 3401
+ 1 199
= 3045 3403
= 3044 1
s 1504
= 1 2160
+ 1504 0
s 3408
= 3409 144
add0 1504
law 3411
refl 3409
law 3413
subst 3410 3408 1504 3412 3414
addS 1504 0
law 3416
subst 2163 3409 3406 3415 3417
refl 2160
law 3419
subst 3407 2160 3406 3418 3420
= 3044 144
= 3043 1
* 1492 1489
= 3424 1
* 1491 1489
+ 1796 3426
= 3427 1
+ 1489 3426
= 3429 1591
= 3426 1
* 1490 1489
+ 1796 3432
= 3433 1
+ 1489 3432
= 3435 1591
= 3432 1
+ 1796 3152
= 3438 1
+ 1489 3152
= 3440 1591
refl 3440
law 3442
subst 3441 3152 1495 3180 3443
+ 1 3152
= 3438 3445
refl 3438
law 3447
subst 3446 1796 1489 1844 3448
subst 3439 3440 3091 3444 3449
spec 2509 1489 2510
subst 3437 3438 3091 3450 3451
subst 3437 3091 1498 3103 3452
refl 3435
law 3454
subst 3436 3432 1498 3453 3455
+ 1 3432
= 3433 3457
refl 3433
law 3459
subst 3458 1796 1489 1844 3460
subst 3434 3435 2671 3456 3461
spec 2525 1489 2526
subst 3431 3433 2671 3462 3463
subst 3431 2671 1501 2683 3464
refl 3429
law 3466
subst 3430 3426 1501 3465 3467
+ 1 3426
= 3427 3469
refl 3427
law 3471
subst 3470 1796 1489 1844 3472
subst 3428 3429 1570 3468 3473
spec 2541 1489 2542
subst 3425 3427 1570 3474 3475
subst 3425 1570 1504 1596 3476
* 1492 200
= 3478 2539
refl 3478
law 3480
subst 3479 200 1489 2001 3481
= 3043 2090
refl 3043
law 3484
subst 3483 231 1492 2096 3485
subst 3423 3478 3424 3482 3486
subst 3423 3424 1504 3477 3487
refl 3044
law 3489
subst 3422 3043 1504 3488 3490
subst 3405 3406 2160 3421 3491
subst 3405 2160 1505 2295 3492
refl 3045
law 3494
subst 3404 3044 1505 3493 3495
subst 3054 3398 3243 3402 3496
subst 3054 3243 1507 3397 3497
subst 3054 1507 3048 3242 3498
mp 3049 3053 3499
intro 3500
subst 241 200 1 3042 3501
subst 1466 200 5 1470 3502
subst 821 199 17 1457 3503
intro 3504
mp 272 395 395
intro 3506
intro 3507
mp 274 395 3508
intro 3509
dne 3510
mp 272 3505 3511
intro 3512
mp 274 395 2583
intro 3514
dne 3515
mp 271 3513 3516
intro 3517
mp 275 395 395
intro 3519
intro 3520
mp 277 395 3521
intro 3522
dne 3523
mp 275 3518 3524
intro 3525
mp 277 395 2599
intro 3527
dne 3528
mp 265 3526 3529
intro 3530
mp 278 3531 395
mp 196 395 3532
intro 3533
mp 279 3041 3534
intro 3535
dne 3536
intro 3537
mp 270 395 395
mp 296 3538 3539
mp 196 395 3540
intro 3541
subst 1467 5 199 395 1469
* 199 199
* 3544 1
s 3545
+ 3546 200
* 199 1
+ 3544 3548
+ 3549 3548
= 3547 3550
* 3544 5
s 3552
+ 3553 1
+ 3544 215
+ 3555 215
= 3554 3556
imp 3557 89
spec 3558 200 395
+ 3553 200
= 3560 1
+ 1 1
+ 1 3562
+ 1 3563
+ 51 3564
+ 51 3565
+ 51 3566
+ 51 3567
= 1 3556
= 3556 1
+ 51 3562
+ 51 3571
+ 51 3572
+ 51 3573
+ 3574 3562
+ 5 5
+ 51 3576
+ 51 3577
+ 51 3578
+ 51 3579
+ 3580 3576
= 3581 1
+ 3573 3562
+ 51 3583
+ 3579 3576
+ 51 3585
= 3586 250
= 3585 1
+ 3572 3562
+ 51 3589
+ 3578 3576
+ 51 3591
= 3592 250
= 3591 1
+ 3571 3562
+ 51 3595
+ 3577 3576
+ 51 3597
= 3598 250
= 3597 1
+ 3562 3562
+ 51 3601
+ 3576 3576
+ 51 3603
= 3604 250
+ 3576 1
+ 5 8
= 3606 3607
spec 23 1 395
spec 22 1 3609
spec 3608 3562 3610
refl 3602
law 3612
subst 3605 3601 3564 3611 3613
+ 3577 1
+ 51 3606
= 3615 3616
spec 1584 3562 1585
spec 3617 3562 3618
subst 3600 3602 3565 3614 3619
refl 3596
law 3621
subst 3599 3595 3565 3620 3622
+ 3578 1
+ 51 3615
= 3624 3625
spec 1584 3571 1585
spec 3626 3562 3627
subst 3594 3596 3566 3623 3628
refl 3590
law 3630
subst 3593 3589 3566 3629 3631
+ 3579 1
+ 51 3624
= 3633 3634
spec 1584 3572 1585
spec 3635 3562 3636
subst 3588 3590 3567 3632 3637
refl 3584
law 3639
subst 3587 3583 3567 3638 3640
+ 3580 1
+ 51 3633
= 3642 3643
spec 1584 3573 1585
spec 3644 3562 3645
subst 3582 3584 3568 3641 3646
+ 3574 3548
+ 3580 215
= 3649 3642
= 215 1
* 1488 5
= 3652 1
+ 1826 1826
= 3654 1
+ 1 55
+ 5 1826
= 3657 8
spec 56 1 395
refl 3656
law 3660
subst 3658 55 1 3659 3661
+ 1 1826
= 3654 3663
refl 1877
law 3665
subst 3664 55 1 3659 3666
subst 3655 3656 3562 3662 3667
spec 1878 1 1884
subst 3653 1877 3562 3668 3669
= 215 64
refl 3548
law 3672
subst 3671 199 1488 1996 3673
subst 3651 1876 3562 3670 3674
refl 3648
law 3676
subst 3650 3548 3562 3675 3677
+ 1 215
= 3556 3679
= 3555 1
+ 1490 3562
+ 1490 3576
= 3683 1
+ 1489 3562
+ 51 3685
+ 1489 3576
+ 51 3687
= 3688 250
= 3687 1
+ 1488 3562
+ 51 3691
+ 1488 3576
+ 51 3693
= 3694 250
spec 1579 3562 1586
refl 3692
law 3697
subst 3695 3691 3572 3696 3698
spec 1593 3562 1594
subst 3690 3692 3573 3699 3700
refl 3686
law 3702
subst 3689 3685 3573 3701 3703
spec 1602 3562 1603
subst 3684 3686 3574 3704 3705
+ 1490 3548
+ 1490 215
= 3708 1600
refl 3707
law 3710
subst 3709 3548 3562 3675 3711
= 3555 3679
= 3544 1
* 1488 1488
= 3715 1
+ 1802 1802
= 3717 1
+ 1488 1802
= 3719 1577
refl 3719
law 3721
subst 3720 1802 1488 1833 3722
= 3717 1837
refl 3717
law 3725
subst 3724 1802 1488 1833 3726
subst 3718 3719 3309 3723 3727
spec 1878 1488 1884
subst 3716 3717 3309 3728 3729
subst 3716 3309 1490 3312 3730
* 1488 199
= 3732 1876
refl 3732
law 3734
subst 3733 199 1488 1996 3735
* 1 199
= 3544 3737
refl 3544
law 3739
subst 3738 199 1488 1996 3740
subst 3714 3732 3715 3736 3741
subst 3714 3715 1490 3731 3742
refl 3549
law 3744
subst 3713 3544 1490 3743 3745
subst 3681 3707 3682 3712 3746
subst 3681 3682 3574 3706 3747
refl 3550
law 3749
subst 3680 3549 3574 3748 3750
subst 3570 3648 3575 3678 3751
subst 3570 3575 3568 3647 3752
subst 3569 3550 3568 3753 3750
+ 3565 1489
+ 5 3576
+ 5 3756
+ 51 3757
+ 3758 1489
= 3759 1
+ 3564 1489
+ 51 3761
+ 3757 1489
+ 51 3763
= 3764 250
= 3763 1
+ 51 3563
+ 51 3767
+ 51 3768
+ 1 3769
+ 51 3756
+ 51 3771
+ 51 3772
+ 5 3773
= 3774 1
+ 1 3768
+ 51 3776
+ 5 3772
+ 51 3778
= 3779 250
= 3778 1
+ 1 3767
+ 51 3782
+ 5 3771
+ 51 3784
= 3785 250
+ 5 250
= 3787 1582
spec 34 1 395
spec 33 51 3789
spec 3788 3563 3790
refl 3783
law 3792
subst 3786 3782 3565 3791 3793
spec 3788 3767 3790
subst 3781 3783 3566 3794 3795
refl 3777
law 3797
subst 3780 3776 3566 3796 3798
spec 3788 3768 3790
subst 3775 3777 3567 3799 3800
+ 3563 1489
+ 1 3802
+ 3756 1489
+ 5 3804
= 3805 8
= 3804 1
+ 1 3573
+ 5 3579
= 3809 1
+ 1 3572
+ 51 3811
+ 5 3578
+ 51 3813
= 3814 250
= 3813 1
+ 1 3571
+ 51 3817
+ 5 3577
+ 51 3819
= 3820 250
spec 3788 3562 3790
refl 3818
law 3823
subst 3821 3817 3767 3822 3824
spec 3788 3571 3790
subst 3816 3818 3768 3825 3826
refl 3812
law 3828
subst 3815 3811 3768 3827 3829
spec 3788 3572 3790
subst 3810 3812 3769 3830 3831
+ 3562 1489
+ 1 3833
+ 3576 1489
+ 5 3835
= 3836 8
= 3835 1
+ 51 1578
+ 1 3839
+ 51 1580
+ 51 3841
+ 5 3842
= 3843 1
+ 1 1578
+ 51 3845
+ 5 3841
+ 51 3847
= 3848 250
= 3847 1
+ 1 250
+ 51 3851
+ 5 1580
+ 51 3853
= 3854 250
spec 3788 1 3790
refl 3852
law 3857
subst 3855 3851 3571 3856 3858
spec 3788 250 3790
subst 3850 3852 3572 3859 3860
refl 3846
law 3862
subst 3849 3845 3572 3861 3863
spec 3788 1578 3790
subst 3844 3846 3573 3864 3865
+ 1 1489
+ 1 3867
+ 5 1489
+ 5 3869
= 3870 8
= 3869 1
+ 1 1488
+ 51 3873
+ 5 1488
+ 51 3875
= 3876 250
= 3875 1
+ 51 2883
+ 5 51
+ 51 3880
= 3881 250
spec 15 1 395
spec 14 51 3883
refl 3879
law 3885
subst 3882 2883 250 3884 3886
spec 3788 51 3790
subst 3878 3879 1578 3887 3888
refl 3874
law 3890
subst 3877 3873 1578 3889 3891
spec 3788 1488 3790
subst 3872 3874 3839 3892 3893
refl 3868
law 3895
subst 3871 3867 3839 3894 3896
spec 3608 1489 3610
subst 3838 3868 3840 3897 3898
subst 3838 3840 3573 3866 3899
refl 3834
law 3901
subst 3837 3833 3573 3900 3902
+ 3756 1
+ 5 3606
= 3904 3905
spec 22 3562 3609
spec 3906 1489 3907
subst 3807 3834 3808 3903 3908
subst 3807 3808 3769 3832 3909
refl 3803
law 3911
subst 3806 3802 3769 3910 3912
+ 3757 1
+ 5 3904
= 3914 3915
spec 22 3563 3609
spec 3916 1489 3917
subst 3766 3803 3770 3913 3918
subst 3766 3770 3567 3801 3919
refl 3762
law 3921
subst 3765 3761 3567 3920 3922
+ 3758 1
+ 51 3914
= 3924 3925
spec 1584 3564 1585
spec 3926 1489 3927
subst 3760 3762 3568 3923 3928
+ 3565 200
+ 3758 200
= 3931 3924
refl 3930
law 3933
subst 3932 200 1489 2001 3934
+ 1 200
= 3560 3936
= 3553 1
+ 3564 51
+ 3757 51
= 3940 1
+ 3563 51
+ 1 3942
+ 3756 51
+ 5 3944
= 3945 8
= 3944 1
+ 3562 51
+ 1 3948
+ 3576 51
+ 5 3950
= 3951 8
= 3950 1
+ 1 2883
+ 5 3880
= 3955 8
refl 3954
law 3957
subst 3956 2883 250 3884 3958
spec 3608 51 3610
subst 3953 3954 3851 3959 3960
subst 3953 3851 3571 3856 3961
refl 3949
law 3963
subst 3952 3948 3571 3962 3964
spec 3906 51 3907
subst 3947 3949 3817 3965 3966
subst 3947 3817 3767 3822 3967
refl 3943
law 3969
subst 3946 3942 3767 3968 3970
spec 3916 51 3917
subst 3941 3943 3782 3971 3972
subst 3941 3782 3565 3791 3973
s 3564
= 1 3940
+ 3564 0
s 3977
+ 3757 0
s 3979
= 3980 144
add0 3564
law 3982
refl 3978
law 3984
subst 3981 3977 3564 3983 3985
addS 3564 0
law 3987
subst 3941 3978 3975 3986 3988
refl 3939
law 3990
subst 3976 3939 3975 3989 3991
= 3553 144
= 3552 1
* 1490 5
= 3995 1
* 1489 5
+ 1826 3997
= 3998 1
+ 1 1897
+ 5 3997
= 4001 8
= 3997 1
+ 1826 3652
= 4004 1
+ 1 1876
+ 5 3652
= 4007 8
refl 4006
law 4009
subst 4008 1876 3562 3670 4010
+ 1 3652
= 4004 4012
refl 1898
law 4014
subst 4013 55 1 3659 4015
subst 4005 4006 3563 4011 4016
spec 1899 1 1900
subst 4003 1898 3563 4017 4018
refl 4000
law 4020
subst 4002 1897 3563 4019 4021
+ 1 3997
= 3998 4023
refl 2508
law 4025
subst 4024 55 1 3659 4026
subst 3999 4000 3564 4022 4027
spec 2509 1 2510
subst 3996 2508 3564 4028 4029
= 3552 64
refl 3545
law 4032
subst 4031 3544 1490 3743 4033
subst 3994 2507 3564 4030 4034
refl 3546
law 4036
subst 3993 3545 3564 4035 4037
subst 3938 3975 3939 3992 4038
subst 3938 3939 3565 3974 4039
refl 3547
law 4041
subst 3937 3546 3565 4040 4042
subst 3561 3930 3755 3935 4043
subst 3561 3755 3568 3929 4044
subst 3561 3568 3550 3754 4045
mp 3551 3559 4046
intro 4047
subst 1466 199 5 3543 4048
subst 821 199 17 1457 4049
intro 4050
mp 266 395 395
intro 4052
intro 4053
mp 268 395 4054
intro 4055
dne 4056
mp 266 4051 4057
intro 4058
mp 268 395 2599
intro 4060
dne 4061
mp 265 4059 4062
intro 4063
mp 269 4064 395
mp 196 395 4065
intro 4066
mp 270 3542 4067
intro 4068
dne 4069
intro 4070
mp 264 395 395
mp 297 4071 4072
mp 196 395 4073
intro 4074
subst 1454 17 51 395 1456
* 51 102
* 4077 17
s 4078
+ 4079 1
* 51 17
+ 4077 4081
+ 4082 186
= 4080 4083
imp 4084 89
all 4085
imp 4086 89
* 1826 102
s 4088
+ 4089 1
+ 1826 4077
+ 4091 812
= 4090 4092
imp 4093 89
all 4094
imp 4095 89
* 1822 5
s 4097
+ 4098 13
+ 1822 1826
* 250 5
+ 4100 4101
= 4099 4102
* 51 1580
* 4104 17
s 4105
+ 4106 1
+ 4104 4081
* 1580 17
+ 4108 4109
= 4107 4110
imp 4111 89
spec 4112 13 395
+ 5 17
+ 4106 4114
= 4115 1
+ 64 3576
+ 1 4117
+ 51 4118
= 1 4110
= 4110 1
+ 51 13
+ 64 5
+ 4122 4123
+ 51 4114
+ 802 17
+ 4125 4126
= 4127 1
+ 13 4123
+ 51 4129
+ 4114 4126
+ 51 4131
= 4132 250
= 4131 1
+ 5 4123
+ 1 4135
+ 17 4126
+ 5 4137
= 4138 8
+ 802 1
+ 17 4140
+ 802 25
= 4141 4142
+ 102 8
+ 5 103
= 4144 4145
all 4146
spec 34 5 395
spec 4147 64 4148
spec 4143 5 4149
refl 4136
law 4151
subst 4139 4135 4117 4150 4152
+ 4114 1
= 4154 31
spec 22 5 3609
spec 4155 4123 4156
subst 4134 4136 4118 4153 4157
refl 4130
law 4159
subst 4133 4129 4118 4158 4160
+ 4125 1
+ 51 4154
= 4162 4163
spec 1584 13 1585
spec 4164 4123 4165
subst 4128 4130 4119 4161 4166
+ 4122 4101
+ 4125 4109
= 4169 4162
= 4109 1
+ 5 64
= 25 42
spec 15 5 395
spec 4173 64 4174
+ 1826 64
+ 4081 802
+ 1 802
= 4177 4178
spec 56 5 395
refl 4176
law 4181
subst 4179 1826 5 4180 4182
spec 1882 1 1883
spec 1881 5 4184
subst 4171 4176 4172 4183 4185
subst 4171 4172 4123 4175 4186
refl 4168
law 4188
subst 4170 4101 4123 4187 4189
+ 1 4109
= 4110 4191
= 4108 1
+ 250 5
spec 1584 1 1585
spec 1583 5 4195
+ 250 1826
+ 1580 4081
= 4198 1581
refl 4197
law 4200
subst 4199 1826 5 4180 4201
+ 1 4081
= 4108 4203
= 4104 1
+ 1789 1826
= 4206 1
+ 51 55
+ 51 1826
= 4209 250
refl 4208
law 4211
subst 4210 55 1 3659 4212
= 4206 3663
refl 1823
law 4215
subst 4214 1789 51 1812 4216
subst 4207 4208 250 4213 4217
spec 1824 1 1831
subst 4205 1823 250 4218 4219
refl 4100
law 4221
subst 4204 1822 250 4220 4222
subst 4193 4197 4194 4202 4223
subst 4193 4194 4122 4196 4224
refl 4102
law 4226
subst 4192 4100 4122 4225 4227
subst 4121 4168 4124 4190 4228
subst 4121 4124 4119 4167 4229
subst 4120 4102 4119 4230 4227
+ 51 4123
+ 4232 13
+ 51 4126
+ 4234 4114
= 4235 1
+ 4123 13
+ 51 4237
+ 4126 4114
+ 51 4239
= 4240 250
= 4239 1
+ 1 3576
+ 64 4243
+ 802 8
+ 5 4140
= 4245 4246
* 17 102
+ 4248 8
+ 4248 1
+ 5 4250
= 4249 4251
all 4252
spec 34 64 395
spec 4253 1 4254
spec 4247 3576 4255
+ 5 13
+ 64 4257
+ 17 4114
+ 802 4259
= 4260 4140
spec 4147 1 4148
spec 32 5 4262
refl 4258
law 4264
subst 4261 4257 4243 4263 4265
+ 4126 1
= 4267 4142
+ 4248 5
+ 4269 1
= 4270 4249
all 4271
spec 23 64 395
spec 4272 5 4273
spec 4268 13 4274
subst 4242 4258 4244 4266 4275
subst 4242 4244 4118 4256 4276
refl 4238
law 4278
subst 4241 4237 4118 4277 4279
+ 4234 1
+ 51 4267
= 4281 4282
spec 1584 4123 1585
spec 4283 13 4284
subst 4236 4238 4119 4280 4285
+ 1 4114
= 4115 4287
= 4106 1
+ 4123 51
+ 4126 51
= 4291 1
+ 64 1580
+ 802 250
+ 51 4140
= 4294 4295
spec 4253 51 4254
spec 4296 5 4297
+ 64 3880
+ 17 51
+ 802 4300
= 4301 4140
spec 4173 51 4174
refl 4299
law 4304
subst 4302 3880 1580 4303 4305
spec 4268 51 4274
subst 4292 4299 4293 4306 4307
subst 4292 4293 4232 4298 4308
s 4123
= 1 4291
+ 4123 0
s 4312
+ 4126 0
s 4314
= 4315 144
add0 4123
law 4317
refl 4313
law 4319
subst 4316 4312 4123 4318 4320
addS 4123 0
law 4322
subst 4292 4313 4310 4321 4323
refl 4290
law 4325
subst 4311 4290 4310 4324 4326
= 4106 144
= 4105 1
* 1 17
= 4105 4330
refl 4097
law 4332
subst 4331 1822 250 4220 4333
subst 4329 4101 4123 4187 4334
refl 4098
law 4336
subst 4328 4097 4123 4335 4337
subst 4289 4310 4290 4327 4338
subst 4289 4290 4232 4309 4339
refl 4099
law 4341
subst 4288 4098 4232 4340 4342
subst 4116 4233 4119 4286 4343
subst 4116 4119 4102 4231 4344
mp 4103 4113 4345
intro 4346
subst 4096 250 17 395 4347
mp 4087 395 4348
intro 4349
gen 4350
mp 257 395 4351
intro 4352
dne 4353
subst 821 51 17 4076 4354
mp 196 395 4355
intro 4356
mp 264 4075 4357
intro 4358
dne 4359
intro 4360
intro 4361
intro 4362
intro 4363
gen 4364
gen 4365
gen 4366
mp 387 1453 4367
intro 4368
imp 107 89
imp 111 89
= 17 1
imp 4372 89
imp 321 4373
imp 4374 89
imp 4375 89
imp 330 4376
imp 4377 89
imp 4378 89
imp 37 89
imp 312 4380
imp 4381 89
imp 4382 89
imp 330 4383
imp 4384 89
imp 4385 89
imp 337 4373
imp 4387 89
imp 4388 89
imp 311 4389
imp 4390 89
imp 4391 89
= 17 17
imp 4393 89
imp 312 4394
imp 4395 89
imp 4396 89
imp 311 4397
imp 4398 89
imp 4399 89
imp 337 4380
imp 4401 89
imp 4402 89
imp 320 4403
imp 4404 89
imp 4405 89
imp 321 4394
imp 4407 89
imp 4408 89
imp 320 4409
imp 4410 89
imp 4406 4411
imp 4400 4412
imp 4392 4413
imp 4386 4414
imp 4379 4415
imp 4416 362
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
spec 371 1 395
imp 4393 159
imp 4426 89
imp 4427 89
imp 321 4428
imp 4429 89
imp 4430 89
= 5 17
imp 4432 89
imp 4372 4433
imp 4434 89
imp 4435 89
imp 321 4436
imp 4437 89
imp 4438 89
imp 37 159
imp 4440 89
imp 4441 89
imp 337 4442
imp 4443 89
imp 4444 89
= 5 5
imp 4446 89
imp 4372 4447
imp 4448 89
imp 4449 89
imp 337 4450
imp 4451 89
imp 4452 89
imp 37 4433
imp 4454 89
imp 4455 89
imp 312 4456
imp 4457 89
imp 4458 89
imp 4393 4447
imp 4460 89
imp 4461 89
imp 312 4462
imp 4463 89
imp 4459 4464
imp 4453 4465
imp 4445 4466
imp 4439 4467
imp 4431 4468
= 5 51
imp 4470 89
imp 266 829
imp 4472 89
imp 4473 89
imp 266 836
imp 4475 89
imp 4476 89
imp 266 842
imp 4478 89
imp 4479 89
imp 266 848
imp 4481 89
imp 4480 4482
imp 4477 4483
imp 4474 4484
imp 4471 4485
imp 4486 89
imp 4469 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
spec 4422 5 395
imp 1467 89
imp 4446 4494
imp 4495 89
imp 4496 89
imp 4372 4497
imp 4498 89
imp 4499 89
imp 1471 89
imp 4432 4501
imp 4502 89
imp 4503 89
imp 4372 4504
imp 4505 89
imp 4506 89
imp 94 4494
imp 4508 89
imp 4509 89
imp 37 4510
imp 4511 89
imp 4512 89
= 1 1
imp 4514 89
imp 4432 4515
imp 4516 89
imp 4517 89
imp 37 4518
imp 4519 89
imp 4520 89
imp 94 4501
imp 4522 89
imp 4523 89
imp 4393 4524
imp 4525 89
imp 4526 89
imp 4446 4515
imp 4528 89
imp 4529 89
imp 4393 4530
imp 4531 89
imp 4527 4532
imp 4521 4533
imp 4513 4534
imp 4507 4535
imp 4500 4536
= 1 51
imp 4538 89
= 1 199
imp 4540 267
imp 4541 89
imp 4542 89
imp 833 89
imp 271 4544
imp 4545 89
imp 4546 89
imp 4540 4547
imp 4548 89
imp 4549 89
= 17 222
imp 4551 89
imp 271 4552
imp 4553 89
imp 4554 89
imp 4540 4555
imp 4556 89
imp 4557 89
= 17 242
imp 4559 89
imp 271 4560
imp 4561 89
imp 4562 89
imp 4540 4563
imp 4564 89
imp 4558 4565
imp 4550 4566
imp 4543 4567
imp 4539 4568
imp 4569 89
imp 4537 4570
imp 4571 89
spec 4490 17 395
mp 4393 395 1456
mp 4446 395 1469
mp 4514 4575 1473
intro 4576
mp 4529 4574 4577
intro 4578
intro 4579
intro 4580
intro 4581
intro 4582
intro 4583
mp 4537 395 4584
* 802 102
s 4586
+ 4587 1
+ 802 812
+ 4589 4248
= 4588 4590
imp 4591 89
all 4592
imp 4593 89
= 25 102
imp 4595 89
all 4596
imp 4597 89
* 4248 5
s 4599
+ 4600 1
+ 4248 69
+ 4602 190
= 4601 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 4486
imp 111 4608
imp 4598 4609
imp 262 4610
imp 254 4611
imp 258 4612
spec 306 1 395
spec 305 5 4614
spec 4613 17 4615
mp 262 4616 395
mp 258 4617 395
mp 254 4618 395
= 8 102
imp 4620 89
all 4621
imp 4622 89
imp 4371 4623
spec 157 5 395
spec 4624 1 4625
mp 151 4626 395
mp 155 4619 4627
+ 310 1
= 4629 5
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
= 8 310
imp 4635 89
all 4636
imp 4637 89
imp 4634 4638
spec 157 17 395
spec 4639 5 4640
mp 4370 4641 395
mp 4598 4628 4642
* 4248 310
s 4644
+ 4645 1
= 4646 5
imp 4647 89
all 4648
imp 4649 89
+ 71 59
+ 64 4330
+ 4652 802
= 192 1
+ 4330 802
+ 64 4655
= 1 4590
+ 4589 1
+ 812 1
+ 802 4659
= 4658 4660
spec 4272 4330 4273
spec 4661 802 4662
refl 4653
law 4664
subst 4657 4653 4656 4663 4665
+ 4655 64
+ 812 4248
+ 4668 802
= 4669 1
+ 64 802
+ 4330 4671
+ 812 4140
= 4673 4660
* 17 310
+ 4675 8
+ 4675 1
+ 5 4677
= 4676 4678
all 4679
spec 34 4330 395
spec 4680 64 4681
spec 4674 802 4682
+ 802 64
+ 4330 4684
+ 4248 802
+ 812 4686
= 4687 4659
+ 1 4248
= 4250 4689
spec 15 802 395
spec 4690 64 4691
refl 4685
law 4693
subst 4688 4684 4671 4692 4694
+ 4668 1
+ 812 4250
= 4696 4697
+ 4675 5
+ 4699 1
= 4700 4676
all 4701
spec 23 4330 395
spec 4702 802 4703
spec 4698 64 4704
subst 4670 4685 4672 4695 4705
subst 4670 4672 4656 4683 4706
+ 4655 59
+ 4668 69
= 4709 4696
= 70 4330
spec 66 5 395
spec 4711 1 4712
refl 4708
law 4714
subst 4710 59 64 4713 4715
+ 1 69
= 192 4717
= 191 1
+ 802 4330
spec 4690 4330 4691
+ 802 70
+ 4248 190
= 4723 4250
* 102 1
* 1 102
= 4725 4726
spec 66 17 395
spec 4727 1 4728
refl 4722
law 4730
subst 4724 70 4330 4729 4731
+ 1 190
= 191 4733
spec 4727 5 4728
refl 71
law 4736
subst 4734 69 802 4735 4737
subst 4719 4722 4720 4732 4738
subst 4719 4720 4655 4721 4739
refl 4651
law 4741
subst 4718 71 4655 4740 4742
subst 4654 4708 4667 4716 4743
subst 4654 4667 4656 4707 4744
subst 4654 4656 4653 4666 4745
= 7 567
imp 4747 89
all 4748
imp 4749 89
* 64 17
= 187 1
* 1 802
= 1 4586
* 802 1
* 5 70
= 4755 4756
spec 86 1 395
spec 85 5 4758
spec 4757 17 4759
refl 4751
law 4761
subst 4754 4751 4753 4760 4762
= 4599 1
* 5 4330
* 17 812
= 4766 1
* 59 17
* 69 102
= 4769 4726
refl 4768
law 4771
subst 4770 59 64 4713 4772
= 1 4769
* 190 1
* 102 59
= 4775 4776
all 4777
spec 86 5 395
spec 4778 1 4779
spec 84 17 4780
subst 4774 4768 4765 4781 4772
subst 4767 4768 4751 4773 4782
subst 4767 4751 4753 4760 4783
* 17 190
= 4785 70
refl 4756
law 4787
subst 4786 70 4330 4729 4788
* 4248 1
* 17 4725
= 4790 4791
spec 4778 17 4779
spec 4792 1 4793
subst 4764 4756 4765 4789 4794
subst 4764 4765 4753 4784 4795
= 187 64
refl 82
law 4798
subst 4797 69 802 4735 4799
subst 4752 4755 4753 4796 4800
subst 4752 4753 4751 4763 4801
subst 4750 82 4751 4802 395
subst 4650 4651 4653 4746 4803
mp 4594 4643 4804
mp 4569 4585 4805
intro 4806
mp 4572 4573 4807
intro 4808
mp 4492 4493 4809
intro 4810
mp 4424 4425 4811
intro 4812
mp 373 395 4813
intro 4814
= 310 102
imp 4816 4376
imp 4817 89
imp 4818 89
imp 4816 4383
imp 4820 89
imp 4821 89
= 102 102
imp 4823 4373
imp 4824 89
imp 4825 89
imp 311 4826
imp 4827 89
imp 4828 89
= 17 102
imp 4830 89
imp 312 4831
imp 4832 89
imp 4833 89
imp 311 4834
imp 4835 89
imp 4836 89
imp 4823 4380
imp 4838 89
imp 4839 89
imp 320 4840
imp 4841 89
imp 4842 89
imp 321 4831
imp 4844 89
imp 4845 89
imp 320 4846
imp 4847 89
imp 4843 4848
imp 4837 4849
imp 4829 4850
imp 4822 4851
imp 4819 4852
imp 828 267
imp 4854 89
imp 4855 89
imp 828 276
imp 4857 89
imp 4858 89
imp 828 284
imp 4860 89
imp 4861 89
imp 828 292
imp 4863 89
imp 4862 4864
imp 4859 4865
imp 4856 4866
imp 827 4867
imp 4868 89
imp 4853 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
spec 371 5 395
imp 4464 89
imp 4879 4458
imp 4439 4880
imp 4431 4881
imp 4453 4882
imp 4445 4883
imp 4884 362
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
spec 4875 1 395
imp 4532 89
imp 4891 4526
imp 4507 4892
imp 4500 4893
imp 4521 4894
imp 4513 4895
imp 4540 89
imp 266 4897
imp 4898 89
imp 4899 89
imp 272 4544
imp 4901 89
imp 4902 89
imp 266 4903
imp 4904 89
imp 4905 89
imp 272 4552
imp 4907 89
imp 4908 89
imp 266 4909
imp 4910 89
imp 4911 89
imp 272 4560
imp 4913 89
imp 4914 89
imp 266 4915
imp 4916 89
imp 4912 4917
imp 4906 4918
imp 4900 4919
imp 4471 4920
imp 4921 89
imp 4896 4922
imp 4923 89
spec 4887 17 395
mp 4532 395 4579
intro 4926
dne 4927
intro 4928
intro 4929
intro 4930
intro 4931
intro 4932
mp 4896 395 4933
s 4769
+ 4935 1
+ 69 4248
+ 4937 812
= 4936 4938
imp 4939 89
all 4940
imp 4941 89
= 4629 17
imp 4943 89
all 4944
imp 4945 89
* 565 5
s 4947
+ 4948 1
+ 565 404
+ 4950 69
= 4949 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 4868
imp 98 4956
imp 4946 4957
imp 262 4958
imp 258 4959
imp 399 4960
all 4961
spec 306 5 395
spec 4962 1 4963
spec 304 17 4964
mp 258 4965 395
mp 262 4966 395
mp 254 4967 395
mp 98 4968 395
spec 4639 1 4640
mp 4371 4970 395
mp 4623 4969 4971
* 186 310
s 4973
+ 4974 1
= 4975 5
imp 4976 89
all 4977
imp 4978 89
+ 59 802
+ 4980 4330
= 1 4938
= 4938 1
+ 4671 4330
+ 802 4248
+ 4985 812
= 4986 1
+ 64 4720
+ 4248 812
+ 802 4989
= 4990 4140
refl 4988
law 4992
subst 4991 4720 4655 4721 4993
+ 4985 1
+ 802 4250
= 4995 4996
spec 4272 802 4273
spec 4997 4330 4998
subst 4987 4988 4656 4994 4999
+ 1 812
= 4938 5001
= 4937 4689
refl 4980
law 5004
subst 5003 59 64 4713 5005
refl 4981
law 5007
subst 5002 4980 4671 5006 5008
subst 4983 4984 4656 5000 5009
subst 4982 4981 4656 5010 5008
subst 4654 4656 4981 5011 4745
= 4769 1
subst 5013 4751 4753 4760 4773
subst 4774 4768 4753 5014 4772
subst 4752 4753 4768 5015 4801
subst 4750 82 4768 5016 395
subst 4979 4651 4981 5012 5017
mp 4942 4972 5018
mp 4921 4934 5019
intro 5020
mp 4924 4925 5021
intro 5022
mp 4889 4890 5023
intro 5024
mp 4877 4878 5025
intro 5026
mp 373 395 5027
intro 5028
mp 151 4815 5029
intro 5030
dne 5031
mp 373 395 5032
intro 5033
imp 4830 159
imp 5035 89
imp 5036 89
imp 337 5037
imp 5038 89
imp 5039 89
= 5 102
imp 5041 89
imp 4372 5042
imp 5043 89
imp 5044 89
imp 337 5045
imp 5046 89
imp 5047 89
imp 4823 4428
imp 5049 89
imp 5050 89
imp 4823 4436
imp 5052 89
imp 5053 89
imp 4393 5042
imp 5055 89
imp 5056 89
imp 312 5057
imp 5058 89
imp 5059 89
imp 4830 4433
imp 5061 89
imp 5062 89
imp 312 5063
imp 5064 89
imp 5060 5065
imp 5054 5066
imp 5051 5067
imp 5048 5068
imp 5040 5069
imp 828 89
imp 265 5071
imp 5072 89
imp 5073 89
= 102 200
imp 5075 273
imp 5076 89
imp 5077 89
imp 265 5078
imp 5079 89
imp 5080 89
imp 5075 281
imp 5082 89
imp 5083 89
imp 265 5084
imp 5085 89
imp 5086 89
imp 5075 289
imp 5088 89
imp 5089 89
imp 265 5090
imp 5091 89
imp 5087 5092
imp 5081 5093
imp 5074 5094
imp 264 5095
imp 5096 89
imp 5070 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
spec 4875 17 395
imp 4500 4506
imp 4527 5104
imp 4891 5105
imp 4513 5106
imp 4521 5107
imp 5108 4487
imp 5109 89
spec 5100 1 395
mp 5108 395 4931
= 103 310
imp 5113 89
all 5114
imp 5115 89
* 602 5
s 5117
+ 5118 1
+ 602 190
+ 5120 404
= 5119 5121
imp 5122 89
all 5123
imp 5124 89
imp 5125 5096
imp 4633 5126
imp 5116 5127
imp 262 5128
imp 399 5129
imp 254 5130
spec 4962 17 4963
spec 5131 1 5132
mp 258 5133 395
mp 254 5134 395
mp 262 5135 395
mp 4598 5136 4642
mp 111 5137 395
* 602 17
s 5139
+ 5140 1
= 5141 5
imp 5142 89
all 5143
imp 5144 89
+ 802 59
+ 5146 70
= 1 4603
= 4603 1
+ 4671 70
+ 4985 190
= 5151 4995
refl 5150
law 5153
subst 5152 70 4330 4729 5154
= 4603 4733
= 4602 1
= 4602 4250
refl 5146
law 5159
subst 5158 59 64 4713 5160
subst 5157 4684 4671 4692 5161
refl 5147
law 5163
subst 5156 5146 4671 5162 5164
subst 5149 5150 4984 5155 5165
subst 5149 4984 4656 5000 5166
subst 5148 5147 4656 5167 5164
subst 4654 4656 5147 5168 4745
= 1 4599
refl 4755
law 5171
subst 5170 4755 4753 4796 5172
subst 4752 4753 4755 5173 4801
subst 4750 82 4755 5174 395
subst 5145 4651 5147 5169 5175
mp 4607 5138 5176
mp 4486 5112 5177
intro 5178
mp 5110 5111 5179
intro 5180
mp 5102 5103 5181
intro 5182
mp 4877 4878 5183
intro 5184
mp 373 395 5185
intro 5186
mp 4371 5034 5187
intro 5188
dne 5189
mp 373 395 5190
intro 5191
imp 321 5037
imp 5193 89
imp 5194 89
imp 321 5045
imp 5196 89
imp 5197 89
imp 4823 4442
imp 5199 89
imp 5200 89
imp 4823 4450
imp 5202 89
imp 5203 89
imp 37 5042
imp 5205 89
imp 5206 89
imp 312 5207
imp 5208 89
imp 5209 89
imp 4830 4447
imp 5211 89
imp 5212 89
imp 312 5213
imp 5214 89
imp 5210 5215
imp 5204 5216
imp 5201 5217
imp 5198 5218
imp 5195 5219
imp 266 5071
imp 5221 89
imp 5222 89
imp 266 5078
imp 5224 89
imp 5225 89
imp 266 5084
imp 5227 89
imp 5228 89
imp 266 5090
imp 5230 89
imp 5229 5231
imp 5226 5232
imp 5223 5233
imp 4471 5234
imp 5235 89
imp 5220 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
spec 4422 17 395
imp 4513 4520
imp 4891 5243
imp 4527 5244
imp 4500 5245
imp 4507 5246
imp 4540 829
imp 5248 89
imp 5249 89
imp 271 89
imp 833 5251
imp 5252 89
imp 5253 89
imp 4540 5254
imp 5255 89
imp 5256 89
= 5 222
imp 5258 89
imp 833 5259
imp 5260 89
imp 5261 89
imp 4540 5262
imp 5263 89
imp 5264 89
= 5 242
imp 5266 89
imp 833 5267
imp 5268 89
imp 5269 89
imp 4540 5270
imp 5271 89
imp 5265 5272
imp 5257 5273
imp 5250 5274
imp 4539 5275
imp 5276 89
imp 5247 5277
imp 5278 89
spec 5239 5 395
mp 5247 395 4932
= 25 310
imp 5282 89
all 5283
imp 5284 89
* 4675 5
s 5286
+ 5287 1
+ 4675 69
+ 5289 404
= 5288 5290
imp 5291 89
all 5292
imp 5293 89
imp 5294 5235
imp 4633 5295
imp 5285 5296
imp 262 5297
imp 399 5298
imp 258 5299
spec 305 17 4614
spec 5300 5 5301
mp 262 5302 395
mp 254 5303 395
mp 258 5304 395
mp 4623 5305 4971
mp 107 5306 395
* 4675 102
s 5308
+ 5309 1
= 5310 5
imp 5311 89
all 5312
imp 5313 89
+ 4330 64
+ 5315 69
= 1 817
= 817 1
+ 4652 69
+ 4589 186
= 5320 4658
refl 5319
law 5322
subst 5321 69 802 4735 5323
+ 1 186
= 817 5325
= 4659 5001
spec 15 4330 395
spec 5327 64 5328
refl 5316
law 5330
subst 5326 5315 4652 5329 5331
subst 5318 5319 4653 5324 5332
subst 5318 4653 4656 4663 5333
subst 5317 5316 4656 5334 5331
subst 4654 4656 5316 5335 4745
* 4330 5
= 1 813
= 813 1
* 1 69
* 5 186
= 5341 59
refl 5340
law 5343
subst 5342 69 802 4735 5344
* 812 1
* 5 4725
= 5346 5347
spec 85 17 4758
spec 5348 5 5349
subst 5339 5340 4753 5345 5350
refl 5337
law 5352
subst 5338 5337 4753 5351 5353
subst 4752 4753 5337 5354 4801
subst 4750 82 5337 5355 395
subst 5314 4651 5316 5336 5356
mp 821 5307 5357
mp 5276 5281 5358
intro 5359
mp 5279 5280 5360
intro 5361
mp 5241 5242 5362
intro 5363
mp 4424 4425 5364
intro 5365
mp 373 395 5366
intro 5367
= 310 310
imp 5369 4376
imp 5370 89
imp 5371 89
imp 5369 4383
imp 5373 89
imp 5374 89
= 102 310
imp 5376 4373
imp 5377 89
imp 5378 89
imp 311 5379
imp 5380 89
imp 5381 89
= 17 310
imp 5383 89
imp 312 5384
imp 5385 89
imp 5386 89
imp 311 5387
imp 5388 89
imp 5389 89
imp 5376 4380
imp 5391 89
imp 5392 89
imp 320 5393
imp 5394 89
imp 5395 89
imp 321 5384
imp 5397 89
imp 5398 89
imp 320 5399
imp 5400 89
imp 5396 5401
imp 5390 5402
imp 5382 5403
imp 5375 5404
imp 5372 5405
imp 876 89
imp 5406 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
spec 371 17 395
imp 5215 89
imp 5417 5209
imp 5198 5418
imp 5195 5419
imp 5204 5420
imp 5201 5421
imp 5422 4869
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
spec 5413 1 395
imp 4521 4512
imp 4500 5429
imp 4507 5430
imp 4891 5431
imp 4527 5432
imp 265 4897
imp 5434 89
imp 5435 89
imp 272 5251
imp 5437 89
imp 5438 89
imp 265 5439
imp 5440 89
imp 5441 89
imp 272 5259
imp 5443 89
imp 5444 89
imp 265 5445
imp 5446 89
imp 5447 89
imp 272 5267
imp 5449 89
imp 5450 89
imp 265 5451
imp 5452 89
imp 5448 5453
imp 5442 5454
imp 5436 5455
imp 264 5456
imp 5457 89
imp 5433 5458
imp 5459 89
spec 5425 5 395
mp 5433 395 4930
* 190 17
s 5463
+ 5464 1
+ 190 186
+ 5466 802
= 5465 5467
imp 5468 89
all 5469
imp 5470 89
+ 308 1
= 5472 17
imp 5473 89
all 5474
imp 5475 89
imp 484 876
imp 98 5477
imp 5476 5478
imp 262 5479
imp 258 5480
imp 473 5481
all 5482
spec 306 17 395
spec 5483 1 5484
spec 4961 5 5485
mp 254 5486 395
mp 262 5487 395
mp 258 5488 395
mp 111 5489 395
mp 155 5490 4627
* 565 102
s 5492
+ 5493 1
= 5494 5
imp 5495 89
all 5496
imp 5497 89
+ 70 69
+ 5499 64
= 1 5467
= 5467 1
= 5467 4178
= 5466 1
+ 4330 69
+ 812 186
= 5506 4659
refl 5505
law 5508
subst 5507 69 802 4735 5509
= 5466 5325
refl 5499
law 5512
subst 5511 70 4330 4729 5513
subst 5504 5505 4655 5510 5514
refl 5500
law 5516
subst 5503 5499 4655 5515 5517
subst 5502 4667 4656 4707 5518
subst 5501 5500 4656 5519 5517
subst 4654 4656 5500 5520 4745
* 70 5
= 1 5463
= 5463 1
= 5463 4330
refl 5522
law 5526
subst 5525 70 4330 4729 5527
subst 5524 5337 4753 5351 5528
subst 5523 5522 4753 5529 5527
subst 4752 4753 5522 5530 4801
subst 4750 82 5522 5531 395
subst 5498 4651 5500 5521 5532
mp 5471 5491 5533
mp 5457 5462 5534
intro 5535
mp 5460 5461 5536
intro 5537
mp 5427 5428 5538
intro 5539
mp 5415 5416 5540
intro 5541
mp 373 395 5542
intro 5543
mp 4371 5368 5544
intro 5545
dne 5546
mp 373 395 5547
intro 5548
imp 5065 89
imp 5550 5059
imp 5048 5551
imp 5040 5552
imp 5054 5553
imp 5051 5554
imp 854 89
imp 5555 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
spec 5413 5 395
imp 4507 4499
imp 4513 5563
imp 4521 5564
imp 4527 5565
imp 4891 5566
imp 5567 362
imp 5568 89
spec 5559 1 395
mp 5567 395 4929
= 4629 102
imp 5572 89
all 5573
imp 5574 89
imp 410 854
imp 111 5576
imp 5575 5577
imp 262 5578
imp 254 5579
imp 399 5580
spec 5483 5 5484
spec 5581 1 5582
mp 254 5583 395
mp 258 5584 395
mp 262 5585 395
mp 107 5586 395
mp 98 5587 395
= 564 5
imp 5589 89
all 5590
imp 5591 89
subst 4750 82 82 4799 395
subst 5592 4651 4651 4742 5593
mp 196 5588 5594
mp 298 5571 5595
intro 5596
mp 5569 5570 5597
intro 5598
mp 5561 5562 5599
intro 5600
mp 5415 5416 5601
intro 5602
mp 373 395 5603
intro 5604
mp 151 5549 5605
intro 5606
dne 5607
mp 373 395 5608
intro 5609
mp 4370 5192 5610
intro 5611
dne 5612
intro 5613
intro 5614
intro 5615
intro 5616
gen 5617
gen 5618
gen 5619
mp 380 4369 5620
intro 5621
+ 242 1
= 5623 5
imp 5624 89
all 5625
imp 5626 89
= 8 242
imp 5628 89
all 5629
imp 5630 89
spec 170 1 395
spec 169 242 5632
spec 173 1 395
spec 172 242 5634
spec 248 1 395
subst 821 17 199 395 395
subst 1466 5 200 395 5637
mp 241 5636 5638
mp 247 5635 5639
mp 5631 5633 5640
imp 1944 89
+ 222 1
= 5643 5
imp 5644 89
all 5645
imp 5646 89
imp 5642 5627
imp 5647 5648
spec 166 222 395
spec 5649 1 5650
imp 1962 89
+ 200 1
= 5653 5
imp 5654 89
all 5655
imp 5656 89
imp 5652 5647
imp 5657 5658
spec 166 200 395
spec 5659 1 5660
subst 155 5 200 395 395
mp 5657 5661 5662
subst 272 200 1 395 1998
mp 272 395 5664
intro 5665
mp 5652 5663 5666
mp 5647 5651 5667
subst 280 222 1 395 2003
mp 280 395 5669
intro 5670
mp 5642 5668 5671
mp 5627 5641 5672
mp 288 2581 5673
intro 5674
mp 291 2597 5675
intro 5676
intro 5677
intro 5678
intro 5679
intro 5680
mp 298 395 5681
intro 5682
mp 280 2581 395
intro 5684
mp 283 2597 5685
intro 5686
mp 286 395 5687
intro 5688
dne 5689
intro 5690
intro 5691
intro 5692
intro 5693
mp 298 395 5694
intro 5695
mp 281 5683 5696
intro 5697
dne 5698
mp 298 395 5699
intro 5700
mp 272 2581 395
intro 5702
mp 275 2597 5703
intro 5704
mp 278 395 5705
intro 5706
dne 5707
intro 5708
intro 5709
intro 5710
mp 298 395 5711
intro 5712
mp 273 5701 5713
intro 5714
dne 5715
intro 5716
= 5653 17
imp 5718 89
all 5719
imp 5720 89
= 25 200
imp 5722 89
all 5723
imp 5724 89
imp 4623 4372
imp 111 5726
spec 170 5 395
spec 5727 200 5728
= 198 6
imp 5730 89
all 5731
imp 5732 89
imp 5733 111
spec 173 5 395
spec 5734 200 5735
* 199 102
* 5737 5
s 5738
+ 5739 1
+ 5737 215
+ 5741 190
= 5740 5742
imp 5743 89
all 5744
imp 5745 89
= 198 222
imp 5747 89
all 5748
imp 5749 89
imp 5746 5750
imp 111 5751
spec 229 5 395
spec 5752 1 5753
mp 98 5754 395
mp 221 5755 5637
mp 226 5736 5756
mp 5725 5729 5757
= 199 5
imp 5759 89
+ 199 1
= 5761 17
imp 5762 89
all 5763
imp 5764 89
= 5761 5
imp 5766 89
all 5767
imp 5768 89
= 199 1
imp 5770 89
imp 5771 5657
imp 5769 5772
spec 166 199 395
spec 5773 5 5774
subst 4623 17 199 395 395
mp 5765 5775 5776
refl 199
law 5778
subst 4540 199 5 395 5779
mp 266 395 5780
intro 5781
mp 5760 5777 5782
mp 5721 5758 5783
mp 271 5717 5784
mp 298 395 5785
intro 5786
mp 266 2597 395
intro 5788
mp 269 395 5789
intro 5790
dne 5791
intro 5792
intro 5793
mp 298 395 5794
intro 5795
mp 267 5787 5796
intro 5797
dne 5798
intro 5799
= 5761 102
imp 5801 89
all 5802
imp 5803 89
= 103 199
imp 5805 89
all 5806
imp 5807 89
imp 4638 312
imp 4633 5809
spec 170 17 395
spec 5810 199 5811
s 310
+ 5813 1
= 5814 6
imp 5815 89
all 5816
imp 5817 89
imp 5818 4633
spec 173 17 395
spec 5819 199 5820
= 5814 200
imp 5822 89
all 5823
imp 5824 89
imp 410 5825
imp 111 5826
imp 5575 5827
s 308
+ 5829 1
= 5830 200
imp 5831 89
all 5832
imp 5833 89
imp 484 5834
imp 98 5835
imp 5476 5836
all 5837
spec 209 17 395
spec 5838 5 5839
spec 5828 1 5840
mp 107 5841 395
mp 98 5842 395
mp 196 5843 395
mp 204 5821 5844
mp 5808 5812 5845
= 51 17
imp 5847 89
= 51 1
imp 5849 89
imp 5850 5769
imp 262 5851
spec 166 51 395
spec 5852 17 5853
mp 254 5854 395
refl 51
law 5856
subst 4538 51 17 395 5857
mp 263 395 5858
intro 5859
mp 5848 5855 5860
mp 5804 5846 5861
mp 265 5800 5862
mp 298 395 5863
intro 5864
mp 263 395 395
intro 5866
dne 5867
intro 5868
mp 298 395 5869
intro 5870
mp 264 5865 5871
intro 5872
dne 5873
intro 5874
intro 5875
intro 5876
intro 5877
intro 5878
intro 5879
gen 5880
gen 5881
gen 5882
mp 307 5622 5883
intro 5884
= 234 232
imp 5886 89
all 5887
imp 5888 89
* 231 1
spec 140 5890 395
+ 237 1
= 5892 232
imp 5893 89
all 5894
imp 5895 89
* 231 17
s 5897
+ 5898 1
+ 231 211
* 200 17
+ 5900 5901
= 5899 5902
imp 5903 89
all 5904
imp 5905 89
+ 5902 1
= 5907 5
imp 5908 89
all 5909
imp 5910 89
= 5899 5
imp 5912 89
all 5913
imp 5914 89
imp 5911 5915
imp 5906 5916
* 231 102
s 5918
+ 5919 1
= 5920 17
imp 5921 89
all 5922
imp 5923 89
= 5920 5
imp 5925 89
all 5926
imp 5927 89
imp 98 5928
imp 5924 5929
all 5930
+ 231 3548
* 200 1
+ 5932 5933
s 5890
spec 115 5935 395
spec 5931 5934 5936
spec 5917 5890 5937
mp 241 5938 395
+ 243 1
= 5940 5
imp 5941 89
all 5942
imp 247 89
spec 184 1 395
spec 183 243 5945
mp 5944 5946 395
= 5907 5897
imp 5948 89
all 5949
imp 5950 89
* 199 5940
+ 231 5952
* 200 5940
+ 5953 5954
+ 5955 1
* 231 5940
= 5956 5957
+ 243 5
* 199 5959
+ 231 5960
* 200 5959
+ 5961 5962
+ 5963 1
* 231 5959
= 5964 5965
imp 5966 89
spec 5967 1 395
+ 5963 5
= 5969 1
+ 1 3564
+ 1 5971
+ 51 5972
+ 51 5973
+ 51 5974
+ 51 5975
+ 51 5976
+ 51 5977
+ 51 5978
+ 51 5979
+ 51 5980
+ 51 5981
+ 51 5982
+ 51 5983
+ 51 5984
+ 51 5985
+ 51 5986
+ 51 5987
+ 51 5988
+ 51 5989
+ 51 5990
+ 51 5991
+ 51 5992
+ 51 5993
+ 51 5994
+ 51 5995
+ 51 5996
+ 51 5997
+ 51 5998
+ 51 5999
+ 51 6000
+ 51 6001
+ 51 6002
+ 51 6003
+ 51 6004
+ 51 6005
+ 51 6006
+ 51 6007
= 1 5965
= 5965 1
+ 51 3839
+ 51 6011
+ 51 6012
* 1492 6013
+ 51 3842
+ 51 6015
+ 51 6016
* 1492 6017
= 6018 1
+ 51 5971
+ 51 6020
+ 51 6021
+ 51 6022
+ 51 6023
+ 51 6024
+ 51 6025
+ 51 6026
+ 51 6027
+ 51 6028
+ 51 6029
+ 51 6030
+ 51 6031
+ 51 6032
+ 51 6033
+ 51 6034
+ 51 6035
+ 51 6036
+ 51 6037
+ 51 6038
+ 51 6039
+ 51 6040
+ 51 6041
+ 51 6042
+ 51 6043
+ 51 6044
+ 51 6045
+ 51 6046
+ 51 6047
+ 51 6048
+ 6013 6049
+ 5 3757
+ 51 6051
+ 51 6052
+ 51 6053
+ 51 6054
+ 51 6055
+ 51 6056
+ 51 6057
+ 51 6058
+ 51 6059
+ 51 6060
+ 51 6061
+ 51 6062
+ 51 6063
+ 51 6064
+ 51 6065
+ 51 6066
+ 51 6067
+ 51 6068
+ 51 6069
+ 51 6070
+ 51 6071
+ 51 6072
+ 51 6073
+ 51 6074
+ 51 6075
+ 51 6076
+ 51 6077
+ 51 6078
+ 51 6079
+ 51 6080
+ 6017 6081
= 6082 1
+ 6012 6049
+ 51 6084
+ 6016 6081
+ 51 6086
= 6087 250
= 6086 1
+ 6011 6049
+ 51 6090
+ 6015 6081
+ 51 6092
= 6093 250
= 6092 1
+ 3839 6049
+ 51 6096
+ 3842 6081
+ 51 6098
= 6099 250
= 6098 1
+ 1578 6049
+ 51 6102
+ 3841 6081
+ 51 6104
= 6105 250
= 6104 1
+ 250 6049
+ 51 6108
+ 1580 6081
+ 51 6110
= 6111 250
= 6110 1
+ 1 6049
+ 51 6114
+ 5 6081
+ 51 6116
= 6117 250
= 6116 1
+ 1 6048
+ 51 6120
+ 5 6080
+ 51 6122
= 6123 250
= 6122 1
+ 1 6047
+ 51 6126
+ 5 6079
+ 51 6128
= 6129 250
= 6128 1
+ 1 6046
+ 51 6132
+ 5 6078
+ 51 6134
= 6135 250
= 6134 1
+ 1 6045
+ 51 6138
+ 5 6077
+ 51 6140
= 6141 250
= 6140 1
+ 1 6044
+ 51 6144
+ 5 6076
+ 51 6146
= 6147 250
= 6146 1
+ 1 6043
+ 51 6150
+ 5 6075
+ 51 6152
= 6153 250
= 6152 1
+ 1 6042
+ 51 6156
+ 5 6074
+ 51 6158
= 6159 250
= 6158 1
+ 1 6041
+ 51 6162
+ 5 6073
+ 51 6164
= 6165 250
= 6164 1
+ 1 6040
+ 51 6168
+ 5 6072
+ 51 6170
= 6171 250
= 6170 1
+ 1 6039
+ 51 6174
+ 5 6071
+ 51 6176
= 6177 250
= 6176 1
+ 1 6038
+ 51 6180
+ 5 6070
+ 51 6182
= 6183 250
= 6182 1
+ 1 6037
+ 51 6186
+ 5 6069
+ 51 6188
= 6189 250
= 6188 1
+ 1 6036
+ 51 6192
+ 5 6068
+ 51 6194
= 6195 250
= 6194 1
+ 1 6035
+ 51 6198
+ 5 6067
+ 51 6200
= 6201 250
= 6200 1
+ 1 6034
+ 51 6204
+ 5 6066
+ 51 6206
= 6207 250
= 6206 1
+ 1 6033
+ 51 6210
+ 5 6065
+ 51 6212
= 6213 250
= 6212 1
+ 1 6032
+ 51 6216
+ 5 6064
+ 51 6218
= 6219 250
= 6218 1
+ 1 6031
+ 51 6222
+ 5 6063
+ 51 6224
= 6225 250
= 6224 1
+ 1 6030
+ 51 6228
+ 5 6062
+ 51 6230
= 6231 250
= 6230 1
+ 1 6029
+ 51 6234
+ 5 6061
+ 51 6236
= 6237 250
= 6236 1
+ 1 6028
+ 51 6240
+ 5 6060
+ 51 6242
= 6243 250
= 6242 1
+ 1 6027
+ 51 6246
+ 5 6059
+ 51 6248
= 6249 250
= 6248 1
+ 1 6026
+ 51 6252
+ 5 6058
+ 51 6254
= 6255 250
= 6254 1
+ 1 6025
+ 51 6258
+ 5 6057
+ 51 6260
= 6261 250
= 6260 1
+ 1 6024
+ 51 6264
+ 5 6056
+ 51 6266
= 6267 250
= 6266 1
+ 1 6023
+ 51 6270
+ 5 6055
+ 51 6272
= 6273 250
= 6272 1
+ 1 6022
+ 51 6276
+ 5 6054
+ 51 6278
= 6279 250
= 6278 1
+ 1 6021
+ 51 6282
+ 5 6053
+ 51 6284
= 6285 250
= 6284 1
+ 1 6020
+ 51 6288
+ 5 6052
+ 51 6290
= 6291 250
spec 3788 5971 3790
refl 6289
law 6294
subst 6292 6288 5973 6293 6295
spec 3788 6020 3790
subst 6287 6289 5974 6296 6297
refl 6283
law 6299
subst 6286 6282 5974 6298 6300
spec 3788 6021 3790
subst 6281 6283 5975 6301 6302
refl 6277
law 6304
subst 6280 6276 5975 6303 6305
spec 3788 6022 3790
subst 6275 6277 5976 6306 6307
refl 6271
law 6309
subst 6274 6270 5976 6308 6310
spec 3788 6023 3790
subst 6269 6271 5977 6311 6312
refl 6265
law 6314
subst 6268 6264 5977 6313 6315
spec 3788 6024 3790
subst 6263 6265 5978 6316 6317
refl 6259
law 6319
subst 6262 6258 5978 6318 6320
spec 3788 6025 3790
subst 6257 6259 5979 6321 6322
refl 6253
law 6324
subst 6256 6252 5979 6323 6325
spec 3788 6026 3790
subst 6251 6253 5980 6326 6327
refl 6247
law 6329
subst 6250 6246 5980 6328 6330
spec 3788 6027 3790
subst 6245 6247 5981 6331 6332
refl 6241
law 6334
subst 6244 6240 5981 6333 6335
spec 3788 6028 3790
subst 6239 6241 5982 6336 6337
refl 6235
law 6339
subst 6238 6234 5982 6338 6340
spec 3788 6029 3790
subst 6233 6235 5983 6341 6342
refl 6229
law 6344
subst 6232 6228 5983 6343 6345
spec 3788 6030 3790
subst 6227 6229 5984 6346 6347
refl 6223
law 6349
subst 6226 6222 5984 6348 6350
spec 3788 6031 3790
subst 6221 6223 5985 6351 6352
refl 6217
law 6354
subst 6220 6216 5985 6353 6355
spec 3788 6032 3790
subst 6215 6217 5986 6356 6357
refl 6211
law 6359
subst 6214 6210 5986 6358 6360
spec 3788 6033 3790
subst 6209 6211 5987 6361 6362
refl 6205
law 6364
subst 6208 6204 5987 6363 6365
spec 3788 6034 3790
subst 6203 6205 5988 6366 6367
refl 6199
law 6369
subst 6202 6198 5988 6368 6370
spec 3788 6035 3790
subst 6197 6199 5989 6371 6372
refl 6193
law 6374
subst 6196 6192 5989 6373 6375
spec 3788 6036 3790
subst 6191 6193 5990 6376 6377
refl 6187
law 6379
subst 6190 6186 5990 6378 6380
spec 3788 6037 3790
subst 6185 6187 5991 6381 6382
refl 6181
law 6384
subst 6184 6180 5991 6383 6385
spec 3788 6038 3790
subst 6179 6181 5992 6386 6387
refl 6175
law 6389
subst 6178 6174 5992 6388 6390
spec 3788 6039 3790
subst 6173 6175 5993 6391 6392
refl 6169
law 6394
subst 6172 6168 5993 6393 6395
spec 3788 6040 3790
subst 6167 6169 5994 6396 6397
refl 6163
law 6399
subst 6166 6162 5994 6398 6400
spec 3788 6041 3790
subst 6161 6163 5995 6401 6402
refl 6157
law 6404
subst 6160 6156 5995 6403 6405
spec 3788 6042 3790
subst 6155 6157 5996 6406 6407
refl 6151
law 6409
subst 6154 6150 5996 6408 6410
spec 3788 6043 3790
subst 6149 6151 5997 6411 6412
refl 6145
law 6414
subst 6148 6144 5997 6413 6415
spec 3788 6044 3790
subst 6143 6145 5998 6416 6417
refl 6139
law 6419
subst 6142 6138 5998 6418 6420
spec 3788 6045 3790
subst 6137 6139 5999 6421 6422
refl 6133
law 6424
subst 6136 6132 5999 6423 6425
spec 3788 6046 3790
subst 6131 6133 6000 6426 6427
refl 6127
law 6429
subst 6130 6126 6000 6428 6430
spec 3788 6047 3790
subst 6125 6127 6001 6431 6432
refl 6121
law 6434
subst 6124 6120 6001 6433 6435
spec 3788 6048 3790
subst 6119 6121 6002 6436 6437
refl 6115
law 6439
subst 6118 6114 6002 6438 6440
spec 1583 6049 4195
subst 6113 6115 6003 6441 6442
refl 6109
law 6444
subst 6112 6108 6003 6443 6445
+ 3841 1
+ 51 1581
= 6447 6448
spec 1584 250 1585
spec 6449 6049 6450
subst 6107 6109 6004 6446 6451
refl 6103
law 6453
subst 6106 6102 6004 6452 6454
+ 3842 1
+ 51 6447
= 6456 6457
spec 1584 1578 1585
spec 6458 6049 6459
subst 6101 6103 6005 6455 6460
refl 6097
law 6462
subst 6100 6096 6005 6461 6463
+ 6015 1
+ 51 6456
= 6465 6466
spec 1584 3839 1585
spec 6467 6049 6468
subst 6095 6097 6006 6464 6469
refl 6091
law 6471
subst 6094 6090 6006 6470 6472
+ 6016 1
+ 51 6465
= 6474 6475
spec 1584 6011 1585
spec 6476 6049 6477
subst 6089 6091 6007 6473 6478
refl 6085
law 6480
subst 6088 6084 6007 6479 6481
+ 6017 1
+ 51 6474
= 6483 6484
spec 1584 6012 1585
spec 6485 6049 6486
subst 6083 6085 6008 6482 6487
* 51 6013
* 1491 6013
+ 6489 6490
* 51 6017
* 1491 6017
+ 6492 6493
= 6494 1
+ 6013 6490
+ 6017 6493
= 6497 6483
= 6493 1
+ 51 3568
+ 51 6500
+ 51 6501
+ 51 6502
+ 51 6503
+ 51 6504
+ 51 6505
+ 51 6506
+ 51 6507
+ 51 6508
+ 51 6509
+ 51 6510
+ 51 6511
+ 51 6512
+ 51 6513
+ 51 6514
+ 51 6515
+ 51 6516
+ 51 6517
+ 51 6518
+ 6013 6519
+ 51 3758
+ 51 6521
+ 51 6522
+ 51 6523
+ 51 6524
+ 51 6525
+ 51 6526
+ 51 6527
+ 51 6528
+ 51 6529
+ 51 6530
+ 51 6531
+ 51 6532
+ 51 6533
+ 51 6534
+ 51 6535
+ 51 6536
+ 51 6537
+ 51 6538
+ 51 6539
+ 51 6540
+ 51 6541
+ 51 6542
+ 6017 6543
= 6544 1
+ 6012 6519
+ 51 6546
+ 6016 6543
+ 51 6548
= 6549 250
= 6548 1
+ 6011 6519
+ 51 6552
+ 6015 6543
+ 51 6554
= 6555 250
= 6554 1
+ 3839 6519
+ 51 6558
+ 3842 6543
+ 51 6560
= 6561 250
= 6560 1
+ 1578 6519
+ 51 6564
+ 3841 6543
+ 51 6566
= 6567 250
= 6566 1
+ 250 6519
+ 51 6570
+ 1580 6543
+ 51 6572
= 6573 250
= 6572 1
+ 1 6519
+ 51 6576
+ 5 6543
+ 51 6578
= 6579 250
= 6578 1
+ 1 6518
+ 51 6582
+ 5 6542
+ 51 6584
= 6585 250
= 6584 1
+ 1 6517
+ 51 6588
+ 5 6541
+ 51 6590
= 6591 250
= 6590 1
+ 1 6516
+ 51 6594
+ 5 6540
+ 51 6596
= 6597 250
= 6596 1
+ 1 6515
+ 51 6600
+ 5 6539
+ 51 6602
= 6603 250
= 6602 1
+ 1 6514
+ 51 6606
+ 5 6538
+ 51 6608
= 6609 250
= 6608 1
+ 1 6513
+ 51 6612
+ 5 6537
+ 51 6614
= 6615 250
= 6614 1
+ 1 6512
+ 51 6618
+ 5 6536
+ 51 6620
= 6621 250
= 6620 1
+ 1 6511
+ 51 6624
+ 5 6535
+ 51 6626
= 6627 250
= 6626 1
+ 1 6510
+ 51 6630
+ 5 6534
+ 51 6632
= 6633 250
= 6632 1
+ 1 6509
+ 51 6636
+ 5 6533
+ 51 6638
= 6639 250
= 6638 1
+ 1 6508
+ 51 6642
+ 5 6532
+ 51 6644
= 6645 250
= 6644 1
+ 1 6507
+ 51 6648
+ 5 6531
+ 51 6650
= 6651 250
= 6650 1
+ 1 6506
+ 51 6654
+ 5 6530
+ 51 6656
= 6657 250
= 6656 1
+ 1 6505
+ 51 6660
+ 5 6529
+ 51 6662
= 6663 250
= 6662 1
+ 1 6504
+ 51 6666
+ 5 6528
+ 51 6668
= 6669 250
= 6668 1
+ 1 6503
+ 51 6672
+ 5 6527
+ 51 6674
= 6675 250
= 6674 1
+ 1 6502
+ 51 6678
+ 5 6526
+ 51 6680
= 6681 250
= 6680 1
+ 1 6501
+ 51 6684
+ 5 6525
+ 51 6686
= 6687 250
= 6686 1
+ 1 6500
+ 51 6690
+ 5 6524
+ 51 6692
= 6693 250
= 6692 1
+ 1 3568
+ 51 6696
+ 5 6523
+ 51 6698
= 6699 250
= 6698 1
+ 1 3567
+ 51 6702
+ 5 6522
+ 51 6704
= 6705 250
= 6704 1
+ 1 3566
+ 51 6708
+ 5 6521
+ 51 6710
= 6711 250
= 6710 1
+ 1 3565
+ 51 6714
+ 5 3758
+ 51 6716
= 6717 250
spec 3788 3564 3790
refl 6715
law 6720
subst 6718 6714 6020 6719 6721
spec 3788 3565 3790
subst 6713 6715 6021 6722 6723
refl 6709
law 6725
subst 6712 6708 6021 6724 6726
spec 3788 3566 3790
subst 6707 6709 6022 6727 6728
refl 6703
law 6730
subst 6706 6702 6022 6729 6731
spec 3788 3567 3790
subst 6701 6703 6023 6732 6733
refl 6697
law 6735
subst 6700 6696 6023 6734 6736
spec 3788 3568 3790
subst 6695 6697 6024 6737 6738
refl 6691
law 6740
subst 6694 6690 6024 6739 6741
spec 3788 6500 3790
subst 6689 6691 6025 6742 6743
refl 6685
law 6745
subst 6688 6684 6025 6744 6746
spec 3788 6501 3790
subst 6683 6685 6026 6747 6748
refl 6679
law 6750
subst 6682 6678 6026 6749 6751
spec 3788 6502 3790
subst 6677 6679 6027 6752 6753
refl 6673
law 6755
subst 6676 6672 6027 6754 6756
spec 3788 6503 3790
subst 6671 6673 6028 6757 6758
refl 6667
law 6760
subst 6670 6666 6028 6759 6761
spec 3788 6504 3790
subst 6665 6667 6029 6762 6763
refl 6661
law 6765
subst 6664 6660 6029 6764 6766
spec 3788 6505 3790
subst 6659 6661 6030 6767 6768
refl 6655
law 6770
subst 6658 6654 6030 6769 6771
spec 3788 6506 3790
subst 6653 6655 6031 6772 6773
refl 6649
law 6775
subst 6652 6648 6031 6774 6776
spec 3788 6507 3790
subst 6647 6649 6032 6777 6778
refl 6643
law 6780
subst 6646 6642 6032 6779 6781
spec 3788 6508 3790
subst 6641 6643 6033 6782 6783
refl 6637
law 6785
subst 6640 6636 6033 6784 6786
spec 3788 6509 3790
subst 6635 6637 6034 6787 6788
refl 6631
law 6790
subst 6634 6630 6034 6789 6791
spec 3788 6510 3790
subst 6629 6631 6035 6792 6793
refl 6625
law 6795
subst 6628 6624 6035 6794 6796
spec 3788 6511 3790
subst 6623 6625 6036 6797 6798
refl 6619
law 6800
subst 6622 6618 6036 6799 6801
spec 3788 6512 3790
subst 6617 6619 6037 6802 6803
refl 6613
law 6805
subst 6616 6612 6037 6804 6806
spec 3788 6513 3790
subst 6611 6613 6038 6807 6808
refl 6607
law 6810
subst 6610 6606 6038 6809 6811
spec 3788 6514 3790
subst 6605 6607 6039 6812 6813
refl 6601
law 6815
subst 6604 6600 6039 6814 6816
spec 3788 6515 3790
subst 6599 6601 6040 6817 6818
refl 6595
law 6820
subst 6598 6594 6040 6819 6821
spec 3788 6516 3790
subst 6593 6595 6041 6822 6823
refl 6589
law 6825
subst 6592 6588 6041 6824 6826
spec 3788 6517 3790
subst 6587 6589 6042 6827 6828
refl 6583
law 6830
subst 6586 6582 6042 6829 6831
spec 3788 6518 3790
subst 6581 6583 6043 6832 6833
refl 6577
law 6835
subst 6580 6576 6043 6834 6836
spec 1583 6519 4195
subst 6575 6577 6044 6837 6838
refl 6571
law 6840
subst 6574 6570 6044 6839 6841
spec 6449 6519 6450
subst 6569 6571 6045 6842 6843
refl 6565
law 6845
subst 6568 6564 6045 6844 6846
spec 6458 6519 6459
subst 6563 6565 6046 6847 6848
refl 6559
law 6850
subst 6562 6558 6046 6849 6851
spec 6467 6519 6468
subst 6557 6559 6047 6852 6853
refl 6553
law 6855
subst 6556 6552 6047 6854 6856
spec 6476 6519 6477
subst 6551 6553 6048 6857 6858
refl 6547
law 6860
subst 6550 6546 6048 6859 6861
spec 6485 6519 6486
subst 6545 6547 6049 6862 6863
* 1490 6013
+ 6489 6865
* 1490 6017
+ 6492 6867
= 6868 1
+ 6013 6865
+ 6017 6867
= 6871 6483
= 6867 1
+ 51 3769
+ 51 6874
+ 51 6875
+ 51 6876
+ 51 6877
+ 51 6878
+ 51 6879
+ 51 6880
+ 51 6881
+ 51 6882
+ 51 6883
+ 51 6884
+ 51 6885
+ 51 6886
+ 51 6887
+ 6013 6888
+ 51 3773
+ 51 6890
+ 51 6891
+ 51 6892
+ 51 6893
+ 51 6894
+ 51 6895
+ 51 6896
+ 51 6897
+ 51 6898
+ 51 6899
+ 51 6900
+ 51 6901
+ 51 6902
+ 51 6903
+ 6017 6904
= 6905 1
+ 6012 6888
+ 51 6907
+ 6016 6904
+ 51 6909
= 6910 250
= 6909 1
+ 6011 6888
+ 51 6913
+ 6015 6904
+ 51 6915
= 6916 250
= 6915 1
+ 3839 6888
+ 51 6919
+ 3842 6904
+ 51 6921
= 6922 250
= 6921 1
+ 1578 6888
+ 51 6925
+ 3841 6904
+ 51 6927
= 6928 250
= 6927 1
+ 250 6888
+ 51 6931
+ 1580 6904
+ 51 6933
= 6934 250
= 6933 1
+ 1 6888
+ 51 6937
+ 5 6904
+ 51 6939
= 6940 250
= 6939 1
+ 1 6887
+ 51 6943
+ 5 6903
+ 51 6945
= 6946 250
= 6945 1
+ 1 6886
+ 51 6949
+ 5 6902
+ 51 6951
= 6952 250
= 6951 1
+ 1 6885
+ 51 6955
+ 5 6901
+ 51 6957
= 6958 250
= 6957 1
+ 1 6884
+ 51 6961
+ 5 6900
+ 51 6963
= 6964 250
= 6963 1
+ 1 6883
+ 51 6967
+ 5 6899
+ 51 6969
= 6970 250
= 6969 1
+ 1 6882
+ 51 6973
+ 5 6898
+ 51 6975
= 6976 250
= 6975 1
+ 1 6881
+ 51 6979
+ 5 6897
+ 51 6981
= 6982 250
= 6981 1
+ 1 6880
+ 51 6985
+ 5 6896
+ 51 6987
= 6988 250
= 6987 1
+ 1 6879
+ 51 6991
+ 5 6895
+ 51 6993
= 6994 250
= 6993 1
+ 1 6878
+ 51 6997
+ 5 6894
+ 51 6999
= 7000 250
= 6999 1
+ 1 6877
+ 51 7003
+ 5 6893
+ 51 7005
= 7006 250
= 7005 1
+ 1 6876
+ 51 7009
+ 5 6892
+ 51 7011
= 7012 250
= 7011 1
+ 1 6875
+ 51 7015
+ 5 6891
+ 51 7017
= 7018 250
= 7017 1
+ 1 6874
+ 51 7021
+ 5 6890
+ 51 7023
= 7024 250
= 7023 1
+ 51 3770
+ 51 3774
= 7028 250
refl 7027
law 7030
subst 7029 3770 3567 3801 7031
spec 3788 3769 3790
subst 7026 7027 3568 7032 7033
refl 7022
law 7035
subst 7025 7021 3568 7034 7036
spec 3788 6874 3790
subst 7020 7022 6500 7037 7038
refl 7016
law 7040
subst 7019 7015 6500 7039 7041
spec 3788 6875 3790
subst 7014 7016 6501 7042 7043
refl 7010
law 7045
subst 7013 7009 6501 7044 7046
spec 3788 6876 3790
subst 7008 7010 6502 7047 7048
refl 7004
law 7050
subst 7007 7003 6502 7049 7051
spec 3788 6877 3790
subst 7002 7004 6503 7052 7053
refl 6998
law 7055
subst 7001 6997 6503 7054 7056
spec 3788 6878 3790
subst 6996 6998 6504 7057 7058
refl 6992
law 7060
subst 6995 6991 6504 7059 7061
spec 3788 6879 3790
subst 6990 6992 6505 7062 7063
refl 6986
law 7065
subst 6989 6985 6505 7064 7066
spec 3788 6880 3790
subst 6984 6986 6506 7067 7068
refl 6980
law 7070
subst 6983 6979 6506 7069 7071
spec 3788 6881 3790
subst 6978 6980 6507 7072 7073
refl 6974
law 7075
subst 6977 6973 6507 7074 7076
spec 3788 6882 3790
subst 6972 6974 6508 7077 7078
refl 6968
law 7080
subst 6971 6967 6508 7079 7081
spec 3788 6883 3790
subst 6966 6968 6509 7082 7083
refl 6962
law 7085
subst 6965 6961 6509 7084 7086
spec 3788 6884 3790
subst 6960 6962 6510 7087 7088
refl 6956
law 7090
subst 6959 6955 6510 7089 7091
spec 3788 6885 3790
subst 6954 6956 6511 7092 7093
refl 6950
law 7095
subst 6953 6949 6511 7094 7096
spec 3788 6886 3790
subst 6948 6950 6512 7097 7098
refl 6944
law 7100
subst 6947 6943 6512 7099 7101
spec 3788 6887 3790
subst 6942 6944 6513 7102 7103
refl 6938
law 7105
subst 6941 6937 6513 7104 7106
spec 1583 6888 4195
subst 6936 6938 6514 7107 7108
refl 6932
law 7110
subst 6935 6931 6514 7109 7111
spec 6449 6888 6450
subst 6930 6932 6515 7112 7113
refl 6926
law 7115
subst 6929 6925 6515 7114 7116
spec 6458 6888 6459
subst 6924 6926 6516 7117 7118
refl 6920
law 7120
subst 6923 6919 6516 7119 7121
spec 6467 6888 6468
subst 6918 6920 6517 7122 7123
refl 6914
law 7125
subst 6917 6913 6517 7124 7126
spec 6476 6888 6477
subst 6912 6914 6518 7127 7128
refl 6908
law 7130
subst 6911 6907 6518 7129 7131
spec 6485 6888 6486
subst 6906 6908 6519 7132 7133
* 1489 6013
+ 6489 7135
* 1489 6017
+ 6492 7137
= 7138 1
+ 6013 7135
+ 6017 7137
= 7141 6483
= 7137 1
+ 51 3574
+ 51 7144
+ 51 7145
+ 51 7146
+ 51 7147
+ 51 7148
+ 51 7149
+ 51 7150
+ 6013 7151
+ 51 3580
+ 51 7153
+ 51 7154
+ 51 7155
+ 51 7156
+ 51 7157
+ 51 7158
+ 51 7159
+ 6017 7160
= 7161 1
+ 6012 7151
+ 51 7163
+ 6016 7160
+ 51 7165
= 7166 250
= 7165 1
+ 6011 7151
+ 51 7169
+ 6015 7160
+ 51 7171
= 7172 250
= 7171 1
+ 3839 7151
+ 51 7175
+ 3842 7160
+ 51 7177
= 7178 250
= 7177 1
+ 1578 7151
+ 51 7181
+ 3841 7160
+ 51 7183
= 7184 250
= 7183 1
+ 250 7151
+ 51 7187
+ 1580 7160
+ 51 7189
= 7190 250
= 7189 1
+ 1 7151
+ 51 7193
+ 5 7160
+ 51 7195
= 7196 250
= 7195 1
+ 1 7150
+ 51 7199
+ 5 7159
+ 51 7201
= 7202 250
= 7201 1
+ 1 7149
+ 51 7205
+ 5 7158
+ 51 7207
= 7208 250
= 7207 1
+ 1 7148
+ 51 7211
+ 5 7157
+ 51 7213
= 7214 250
= 7213 1
+ 1 7147
+ 51 7217
+ 5 7156
+ 51 7219
= 7220 250
= 7219 1
+ 1 7146
+ 51 7223
+ 5 7155
+ 51 7225
= 7226 250
= 7225 1
+ 1 7145
+ 51 7229
+ 5 7154
+ 51 7231
= 7232 250
= 7231 1
+ 1 7144
+ 51 7235
+ 5 7153
+ 51 7237
= 7238 250
= 7237 1
+ 1 3574
+ 51 7241
+ 5 3580
+ 51 7243
= 7244 250
= 7243 1
+ 51 3808
+ 51 3809
= 7248 250
refl 7247
law 7250
subst 7249 3808 3769 3832 7251
spec 3788 3573 3790
subst 7246 7247 6874 7252 7253
refl 7242
law 7255
subst 7245 7241 6874 7254 7256
spec 3788 3574 3790
subst 7240 7242 6875 7257 7258
refl 7236
law 7260
subst 7239 7235 6875 7259 7261
spec 3788 7144 3790
subst 7234 7236 6876 7262 7263
refl 7230
law 7265
subst 7233 7229 6876 7264 7266
spec 3788 7145 3790
subst 7228 7230 6877 7267 7268
refl 7224
law 7270
subst 7227 7223 6877 7269 7271
spec 3788 7146 3790
subst 7222 7224 6878 7272 7273
refl 7218
law 7275
subst 7221 7217 6878 7274 7276
spec 3788 7147 3790
subst 7216 7218 6879 7277 7278
refl 7212
law 7280
subst 7215 7211 6879 7279 7281
spec 3788 7148 3790
subst 7210 7212 6880 7282 7283
refl 7206
law 7285
subst 7209 7205 6880 7284 7286
spec 3788 7149 3790
subst 7204 7206 6881 7287 7288
refl 7200
law 7290
subst 7203 7199 6881 7289 7291
spec 3788 7150 3790
subst 7198 7200 6882 7292 7293
refl 7194
law 7295
subst 7197 7193 6882 7294 7296
spec 1583 7151 4195
subst 7192 7194 6883 7297 7298
refl 7188
law 7300
subst 7191 7187 6883 7299 7301
spec 6449 7151 6450
subst 7186 7188 6884 7302 7303
refl 7182
law 7305
subst 7185 7181 6884 7304 7306
spec 6458 7151 6459
subst 7180 7182 6885 7307 7308
refl 7176
law 7310
subst 7179 7175 6885 7309 7311
spec 6467 7151 6468
subst 7174 7176 6886 7312 7313
refl 7170
law 7315
subst 7173 7169 6886 7314 7316
spec 6476 7151 6477
subst 7168 7170 6887 7317 7318
refl 7164
law 7320
subst 7167 7163 6887 7319 7321
spec 6485 7151 6486
subst 7162 7164 6888 7322 7323
* 1488 6013
+ 6489 7325
* 1488 6017
+ 6492 7327
= 7328 1
+ 6013 7325
+ 6017 7327
= 7331 6483
= 7327 1
+ 6013 6013
+ 6017 6017
= 7335 1
+ 6012 6013
+ 51 7337
+ 6016 6017
+ 51 7339
= 7340 250
= 7339 1
+ 6011 6013
+ 51 7343
+ 6015 6017
+ 51 7345
= 7346 250
= 7345 1
+ 3839 6013
+ 51 7349
+ 3842 6017
+ 51 7351
= 7352 250
= 7351 1
+ 1578 6013
+ 51 7355
+ 3841 6017
+ 51 7357
= 7358 250
= 7357 1
+ 250 6013
+ 51 7361
+ 1580 6017
+ 51 7363
= 7364 250
= 7363 1
+ 1 6013
+ 51 7367
+ 5 6017
+ 51 7369
= 7370 250
= 7369 1
+ 1 6012
+ 51 7373
+ 5 6016
+ 51 7375
= 7376 250
= 7375 1
+ 1 6011
+ 51 7379
+ 5 6015
+ 51 7381
= 7382 250
= 7381 1
+ 51 3840
+ 51 3843
= 7386 250
refl 7385
law 7388
subst 7387 3840 3573 3866 7389
spec 3788 3839 3790
subst 7384 7385 3574 7390 7391
refl 7380
law 7393
subst 7383 7379 3574 7392 7394
spec 3788 6011 3790
subst 7378 7380 7144 7395 7396
refl 7374
law 7398
subst 7377 7373 7144 7397 7399
spec 3788 6012 3790
subst 7372 7374 7145 7400 7401
refl 7368
law 7403
subst 7371 7367 7145 7402 7404
spec 1583 6013 4195
subst 7366 7368 7146 7405 7406
refl 7362
law 7408
subst 7365 7361 7146 7407 7409
spec 6449 6013 6450
subst 7360 7362 7147 7410 7411
refl 7356
law 7413
subst 7359 7355 7147 7412 7414
spec 6458 6013 6459
subst 7354 7356 7148 7415 7416
refl 7350
law 7418
subst 7353 7349 7148 7417 7419
spec 6467 6013 6468
subst 7348 7350 7149 7420 7421
refl 7344
law 7423
subst 7347 7343 7149 7422 7424
spec 6476 6013 6477
subst 7342 7344 7150 7425 7426
refl 7338
law 7428
subst 7341 7337 7150 7427 7429
spec 6485 6013 6486
subst 7336 7338 7151 7430 7431
+ 6489 6489
+ 6492 6492
= 7434 1
+ 6013 6489
+ 6017 6492
= 7437 6483
= 6492 1
* 51 6012
+ 1789 7440
* 51 6016
+ 1789 7442
= 7443 1
+ 51 7440
+ 51 7442
= 7446 250
= 7442 1
* 51 6011
+ 1789 7449
* 51 6015
+ 1789 7451
= 7452 1
+ 51 7449
+ 51 7451
= 7455 250
= 7451 1
* 51 3839
+ 1789 7458
* 51 3842
+ 1789 7460
= 7461 1
+ 51 7458
+ 51 7460
= 7464 250
= 7460 1
* 51 1578
+ 1789 7467
* 51 3841
+ 1789 7469
= 7470 1
+ 51 7467
+ 51 7469
= 7473 250
= 7469 1
+ 1789 1822
+ 1789 4104
= 7477 1
+ 51 1822
+ 51 4104
= 7480 250
refl 7479
law 7482
subst 7481 1822 250 4220 7483
+ 1 4104
= 7477 7485
refl 7476
law 7487
subst 7486 1789 51 1812 7488
subst 7478 7479 1578 7484 7489
spec 1824 250 1831
subst 7475 7476 1578 7490 7491
refl 7472
law 7493
subst 7474 7467 1578 7492 7494
+ 1 7469
= 7470 7496
refl 7468
law 7498
subst 7497 1789 51 1812 7499
subst 7471 7472 3839 7495 7500
spec 1824 1578 1831
subst 7466 7468 3839 7501 7502
refl 7463
law 7504
subst 7465 7458 3839 7503 7505
+ 1 7460
= 7461 7507
refl 7459
law 7509
subst 7508 1789 51 1812 7510
subst 7462 7463 6011 7506 7511
spec 1824 3839 1831
subst 7457 7459 6011 7512 7513
refl 7454
law 7515
subst 7456 7449 6011 7514 7516
+ 1 7451
= 7452 7518
refl 7450
law 7520
subst 7519 1789 51 1812 7521
subst 7453 7454 6012 7517 7522
spec 1824 6011 1831
subst 7448 7450 6012 7523 7524
refl 7445
law 7526
subst 7447 7440 6012 7525 7527
+ 1 7442
= 7443 7529
refl 7441
law 7531
subst 7530 1789 51 1812 7532
subst 7444 7445 6013 7528 7533
spec 1824 6012 1831
subst 7439 7441 6013 7534 7535
refl 7436
law 7537
subst 7438 6489 6013 7536 7538
+ 1 6492
= 7434 7540
refl 7433
law 7542
subst 7541 6489 6013 7536 7543
subst 7435 7436 7334 7539 7544
spec 1878 6013 1884
subst 7333 7433 7334 7545 7546
subst 7333 7334 7151 7432 7547
refl 7330
law 7549
subst 7332 7325 7151 7548 7550
+ 1 7327
= 7328 7552
refl 7326
law 7554
subst 7553 6489 6013 7536 7555
subst 7329 7330 7152 7551 7556
spec 1899 6013 1900
subst 7143 7326 7152 7557 7558
subst 7143 7152 6888 7324 7559
refl 7140
law 7561
subst 7142 7135 6888 7560 7562
+ 1 7137
= 7138 7564
refl 7136
law 7566
subst 7565 6489 6013 7536 7567
subst 7139 7140 6889 7563 7568
spec 2509 6013 2510
subst 6873 7136 6889 7569 7570
subst 6873 6889 6519 7134 7571
refl 6870
law 7573
subst 6872 6865 6519 7572 7574
+ 1 6867
= 6868 7576
refl 6866
law 7578
subst 7577 6489 6013 7536 7579
subst 6869 6870 6520 7575 7580
spec 2525 6013 2526
subst 6499 6866 6520 7581 7582
subst 6499 6520 6049 6864 7583
refl 6496
law 7585
subst 6498 6490 6049 7584 7586
+ 1 6493
= 6494 7588
refl 6491
law 7590
subst 7589 6489 6013 7536 7591
subst 6495 6496 6050 7587 7592
spec 2541 6013 2542
subst 6019 6491 6050 7593 7594
subst 6019 6050 6008 6488 7595
* 1492 5940
* 1492 5959
= 7598 2539
= 5959 1
+ 1492 5
= 7601 1
+ 1491 5
+ 51 7603
= 7604 250
= 7603 1
+ 1490 5
+ 51 7607
= 7608 250
= 7607 1
+ 1489 5
+ 51 7611
= 7612 250
= 7611 1
+ 1488 5
+ 51 7615
= 7616 250
spec 1579 1 1586
refl 1592
law 7619
subst 7617 1577 1578 7618 7620
spec 1593 1 1594
subst 7614 1592 3839 7621 7622
refl 1601
law 7624
subst 7613 1591 3839 7623 7625
spec 1602 1 1603
subst 7610 1601 6011 7626 7627
refl 1610
law 7629
subst 7609 1600 6011 7628 7630
spec 1611 1 1612
subst 7606 1610 6012 7631 7632
refl 1619
law 7634
subst 7605 1609 6012 7633 7635
spec 1620 1 1621
subst 7602 1619 6013 7636 7637
= 5959 13
= 243 1
s 1491
= 1 2212
+ 1491 0
s 7643
= 7644 144
add0 1491
law 7646
refl 7644
law 7648
subst 7645 7643 1491 7647 7649
addS 1491 0
law 7651
subst 2215 7644 7641 7650 7652
refl 2212
law 7654
subst 7642 2212 7641 7653 7655
= 243 144
refl 243
law 7658
subst 7657 242 1491 2011 7659
subst 7640 7641 2212 7656 7660
subst 7640 2212 1492 2222 7661
refl 5940
law 7663
subst 7639 243 1492 7662 7664
subst 7600 1618 6013 7638 7665
refl 7597
law 7667
subst 7599 5940 6013 7666 7668
* 1 5959
= 5965 7670
refl 5957
law 7672
subst 7671 231 1492 2096 7673
subst 6010 7597 6014 7669 7674
subst 6010 6014 6008 7596 7675
subst 6009 5957 6008 7676 7673
+ 51 6049
+ 51 7678
+ 51 7679
+ 51 7680
+ 51 7681
+ 51 7682
+ 7683 1
+ 51 6081
+ 51 7685
+ 51 7686
+ 51 7687
+ 51 7688
+ 51 7689
+ 7690 5
= 7691 1
+ 7682 1
+ 51 7693
+ 7689 5
+ 51 7695
= 7696 250
= 7695 1
+ 7681 1
+ 51 7699
+ 7688 5
+ 51 7701
= 7702 250
= 7701 1
+ 7680 1
+ 51 7705
+ 7687 5
+ 51 7707
= 7708 250
= 7707 1
+ 7679 1
+ 51 7711
+ 7686 5
+ 51 7713
= 7714 250
= 7713 1
+ 7678 1
+ 51 7717
+ 7685 5
+ 51 7719
= 7720 250
= 7719 1
+ 6049 1
+ 51 7723
+ 6081 5
+ 51 7725
= 7726 250
= 7725 1
+ 6048 1
+ 51 7729
+ 6080 5
+ 51 7731
= 7732 250
= 7731 1
+ 6047 1
+ 51 7735
+ 6079 5
+ 51 7737
= 7738 250
= 7737 1
+ 6046 1
+ 51 7741
+ 6078 5
+ 51 7743
= 7744 250
= 7743 1
+ 6045 1
+ 51 7747
+ 6077 5
+ 51 7749
= 7750 250
= 7749 1
+ 6044 1
+ 51 7753
+ 6076 5
+ 51 7755
= 7756 250
= 7755 1
+ 6043 1
+ 51 7759
+ 6075 5
+ 51 7761
= 7762 250
= 7761 1
+ 6042 1
+ 51 7765
+ 6074 5
+ 51 7767
= 7768 250
= 7767 1
+ 6041 1
+ 51 7771
+ 6073 5
+ 51 7773
= 7774 250
= 7773 1
+ 6040 1
+ 51 7777
+ 6072 5
+ 51 7779
= 7780 250
= 7779 1
+ 6039 1
+ 51 7783
+ 6071 5
+ 51 7785
= 7786 250
= 7785 1
+ 6038 1
+ 51 7789
+ 6070 5
+ 51 7791
= 7792 250
= 7791 1
+ 6037 1
+ 51 7795
+ 6069 5
+ 51 7797
= 7798 250
= 7797 1
+ 6036 1
+ 51 7801
+ 6068 5
+ 51 7803
= 7804 250
= 7803 1
+ 6035 1
+ 51 7807
+ 6067 5
+ 51 7809
= 7810 250
= 7809 1
+ 6034 1
+ 51 7813
+ 6066 5
+ 51 7815
= 7816 250
= 7815 1
+ 6033 1
+ 51 7819
+ 6065 5
+ 51 7821
= 7822 250
= 7821 1
+ 6032 1
+ 51 7825
+ 6064 5
+ 51 7827
= 7828 250
= 7827 1
+ 6031 1
+ 51 7831
+ 6063 5
+ 51 7833
= 7834 250
= 7833 1
+ 6030 1
+ 51 7837
+ 6062 5
+ 51 7839
= 7840 250
= 7839 1
+ 6029 1
+ 51 7843
+ 6061 5
+ 51 7845
= 7846 250
= 7845 1
+ 6028 1
+ 51 7849
+ 6060 5
+ 51 7851
= 7852 250
= 7851 1
+ 6027 1
+ 51 7855
+ 6059 5
+ 51 7857
= 7858 250
= 7857 1
+ 6026 1
+ 51 7861
+ 6058 5
+ 51 7863
= 7864 250
= 7863 1
+ 6025 1
+ 51 7867
+ 6057 5
+ 51 7869
= 7870 250
= 7869 1
+ 6024 1
+ 51 7873
+ 6056 5
+ 51 7875
= 7876 250
= 7875 1
+ 6023 1
+ 51 7879
+ 6055 5
+ 51 7881
= 7882 250
= 7881 1
+ 6022 1
+ 51 7885
+ 6054 5
+ 51 7887
= 7888 250
= 7887 1
+ 6021 1
+ 51 7891
+ 6053 5
+ 51 7893
= 7894 250
= 7893 1
+ 6020 1
+ 51 7897
+ 6052 5
+ 51 7899
= 7900 250
= 7899 1
+ 5971 1
+ 51 7903
+ 6051 5
+ 51 7905
= 7906 250
= 7905 1
+ 3564 1
+ 1 7909
+ 3757 5
+ 5 7911
= 7912 8
= 7911 1
+ 3563 1
+ 1 7915
+ 3756 5
+ 5 7917
= 7918 8
= 7917 1
+ 3562 1
+ 1 7921
+ 3576 5
+ 5 7923
= 7924 8
spec 3608 1 3610
refl 7922
law 7927
subst 7925 7921 3563 7926 7928
spec 3906 1 3907
subst 7920 7922 3564 7929 7930
refl 7916
law 7932
subst 7919 7915 3564 7931 7933
spec 3916 1 3917
subst 7914 7916 5971 7934 7935
refl 7910
law 7937
subst 7913 7909 5971 7936 7938
+ 6051 1
+ 5 3914
= 7940 7941
spec 22 3564 3609
spec 7942 1 7943
subst 7908 7910 5972 7939 7944
refl 7904
law 7946
subst 7907 7903 5972 7945 7947
+ 6052 1
+ 51 7940
= 7949 7950
spec 1584 5971 1585
spec 7951 1 7952
subst 7902 7904 5973 7948 7953
refl 7898
law 7955
subst 7901 7897 5973 7954 7956
+ 6053 1
+ 51 7949
= 7958 7959
spec 1584 6020 1585
spec 7960 1 7961
subst 7896 7898 5974 7957 7962
refl 7892
law 7964
subst 7895 7891 5974 7963 7965
+ 6054 1
+ 51 7958
= 7967 7968
spec 1584 6021 1585
spec 7969 1 7970
subst 7890 7892 5975 7966 7971
refl 7886
law 7973
subst 7889 7885 5975 7972 7974
+ 6055 1
+ 51 7967
= 7976 7977
spec 1584 6022 1585
spec 7978 1 7979
subst 7884 7886 5976 7975 7980
refl 7880
law 7982
subst 7883 7879 5976 7981 7983
+ 6056 1
+ 51 7976
= 7985 7986
spec 1584 6023 1585
spec 7987 1 7988
subst 7878 7880 5977 7984 7989
refl 7874
law 7991
subst 7877 7873 5977 7990 7992
+ 6057 1
+ 51 7985
= 7994 7995
spec 1584 6024 1585
spec 7996 1 7997
subst 7872 7874 5978 7993 7998
refl 7868
law 8000
subst 7871 7867 5978 7999 8001
+ 6058 1
+ 51 7994
= 8003 8004
spec 1584 6025 1585
spec 8005 1 8006
subst 7866 7868 5979 8002 8007
refl 7862
law 8009
subst 7865 7861 5979 8008 8010
+ 6059 1
+ 51 8003
= 8012 8013
spec 1584 6026 1585
spec 8014 1 8015
subst 7860 7862 5980 8011 8016
refl 7856
law 8018
subst 7859 7855 5980 8017 8019
+ 6060 1
+ 51 8012
= 8021 8022
spec 1584 6027 1585
spec 8023 1 8024
subst 7854 7856 5981 8020 8025
refl 7850
law 8027
subst 7853 7849 5981 8026 8028
+ 6061 1
+ 51 8021
= 8030 8031
spec 1584 6028 1585
spec 8032 1 8033
subst 7848 7850 5982 8029 8034
refl 7844
law 8036
subst 7847 7843 5982 8035 8037
+ 6062 1
+ 51 8030
= 8039 8040
spec 1584 6029 1585
spec 8041 1 8042
subst 7842 7844 5983 8038 8043
refl 7838
law 8045
subst 7841 7837 5983 8044 8046
+ 6063 1
+ 51 8039
= 8048 8049
spec 1584 6030 1585
spec 8050 1 8051
subst 7836 7838 5984 8047 8052
refl 7832
law 8054
subst 7835 7831 5984 8053 8055
+ 6064 1
+ 51 8048
= 8057 8058
spec 1584 6031 1585
spec 8059 1 8060
subst 7830 7832 5985 8056 8061
refl 7826
law 8063
subst 7829 7825 5985 8062 8064
+ 6065 1
+ 51 8057
= 8066 8067
spec 1584 6032 1585
spec 8068 1 8069
subst 7824 7826 5986 8065 8070
refl 7820
law 8072
subst 7823 7819 5986 8071 8073
+ 6066 1
+ 51 8066
= 8075 8076
spec 1584 6033 1585
spec 8077 1 8078
subst 7818 7820 5987 8074 8079
refl 7814
law 8081
subst 7817 7813 5987 8080 8082
+ 6067 1
+ 51 8075
= 8084 8085
spec 1584 6034 1585
spec 8086 1 8087
subst 7812 7814 5988 8083 8088
refl 7808
law 8090
subst 7811 7807 5988 8089 8091
+ 6068 1
+ 51 8084
= 8093 8094
spec 1584 6035 1585
spec 8095 1 8096
subst 7806 7808 5989 8092 8097
refl 7802
law 8099
subst 7805 7801 5989 8098 8100
+ 6069 1
+ 51 8093
= 8102 8103
spec 1584 6036 1585
spec 8104 1 8105
subst 7800 7802 5990 8101 8106
refl 7796
law 8108
subst 7799 7795 5990 8107 8109
+ 6070 1
+ 51 8102
= 8111 8112
spec 1584 6037 1585
spec 8113 1 8114
subst 7794 7796 5991 8110 8115
refl 7790
law 8117
subst 7793 7789 5991 8116 8118
+ 6071 1
+ 51 8111
= 8120 8121
spec 1584 6038 1585
spec 8122 1 8123
subst 7788 7790 5992 8119 8124
refl 7784
law 8126
subst 7787 7783 5992 8125 8127
+ 6072 1
+ 51 8120
= 8129 8130
spec 1584 6039 1585
spec 8131 1 8132
subst 7782 7784 5993 8128 8133
refl 7778
law 8135
subst 7781 7777 5993 8134 8136
+ 6073 1
+ 51 8129
= 8138 8139
spec 1584 6040 1585
spec 8140 1 8141
subst 7776 7778 5994 8137 8142
refl 7772
law 8144
subst 7775 7771 5994 8143 8145
+ 6074 1
+ 51 8138
= 8147 8148
spec 1584 6041 1585
spec 8149 1 8150
subst 7770 7772 5995 8146 8151
refl 7766
law 8153
subst 7769 7765 5995 8152 8154
+ 6075 1
+ 51 8147
= 8156 8157
spec 1584 6042 1585
spec 8158 1 8159
subst 7764 7766 5996 8155 8160
refl 7760
law 8162
subst 7763 7759 5996 8161 8163
+ 6076 1
+ 51 8156
= 8165 8166
spec 1584 6043 1585
spec 8167 1 8168
subst 7758 7760 5997 8164 8169
refl 7754
law 8171
subst 7757 7753 5997 8170 8172
+ 6077 1
+ 51 8165
= 8174 8175
spec 1584 6044 1585
spec 8176 1 8177
subst 7752 7754 5998 8173 8178
refl 7748
law 8180
subst 7751 7747 5998 8179 8181
+ 6078 1
+ 51 8174
= 8183 8184
spec 1584 6045 1585
spec 8185 1 8186
subst 7746 7748 5999 8182 8187
refl 7742
law 8189
subst 7745 7741 5999 8188 8190
+ 6079 1
+ 51 8183
= 8192 8193
spec 1584 6046 1585
spec 8194 1 8195
subst 7740 7742 6000 8191 8196
refl 7736
law 8198
subst 7739 7735 6000 8197 8199
+ 6080 1
+ 51 8192
= 8201 8202
spec 1584 6047 1585
spec 8203 1 8204
subst 7734 7736 6001 8200 8205
refl 7730
law 8207
subst 7733 7729 6001 8206 8208
+ 6081 1
+ 51 8201
= 8210 8211
spec 1584 6048 1585
spec 8212 1 8213
subst 7728 7730 6002 8209 8214
refl 7724
law 8216
subst 7727 7723 6002 8215 8217
+ 7685 1
+ 51 8210
= 8219 8220
spec 1584 6049 1585
spec 8221 1 8222
subst 7722 7724 6003 8218 8223
refl 7718
law 8225
subst 7721 7717 6003 8224 8226
+ 7686 1
+ 51 8219
= 8228 8229
spec 1584 7678 1585
spec 8230 1 8231
subst 7716 7718 6004 8227 8232
refl 7712
law 8234
subst 7715 7711 6004 8233 8235
+ 7687 1
+ 51 8228
= 8237 8238
spec 1584 7679 1585
spec 8239 1 8240
subst 7710 7712 6005 8236 8241
refl 7706
law 8243
subst 7709 7705 6005 8242 8244
+ 7688 1
+ 51 8237
= 8246 8247
spec 1584 7680 1585
spec 8248 1 8249
subst 7704 7706 6006 8245 8250
refl 7700
law 8252
subst 7703 7699 6006 8251 8253
+ 7689 1
+ 51 8246
= 8255 8256
spec 1584 7681 1585
spec 8257 1 8258
subst 7698 7700 6007 8254 8259
refl 7694
law 8261
subst 7697 7693 6007 8260 8262
+ 7690 1
+ 51 8255
= 8264 8265
spec 1584 7682 1585
spec 8266 1 8267
subst 7692 7694 6008 8263 8268
= 5969 13
= 5963 1
+ 51 7151
+ 51 8272
+ 51 8273
+ 51 8274
+ 51 8275
+ 51 8276
+ 8277 6888
+ 51 7160
+ 51 8279
+ 51 8280
+ 51 8281
+ 51 8282
+ 51 8283
+ 8284 6904
= 8285 1
+ 8276 6888
+ 51 8287
+ 8283 6904
+ 51 8289
= 8290 250
= 8289 1
+ 8275 6888
+ 51 8293
+ 8282 6904
+ 51 8295
= 8296 250
= 8295 1
+ 8274 6888
+ 51 8299
+ 8281 6904
+ 51 8301
= 8302 250
= 8301 1
+ 8273 6888
+ 51 8305
+ 8280 6904
+ 51 8307
= 8308 250
= 8307 1
+ 8272 6888
+ 51 8311
+ 8279 6904
+ 51 8313
= 8314 250
= 8313 1
+ 7151 6888
+ 51 8317
+ 7160 6904
+ 51 8319
= 8320 250
= 8319 1
+ 7150 6888
+ 51 8323
+ 7159 6904
+ 51 8325
= 8326 250
= 8325 1
+ 7149 6888
+ 51 8329
+ 7158 6904
+ 51 8331
= 8332 250
= 8331 1
+ 7148 6888
+ 51 8335
+ 7157 6904
+ 51 8337
= 8338 250
= 8337 1
+ 7147 6888
+ 51 8341
+ 7156 6904
+ 51 8343
= 8344 250
= 8343 1
+ 7146 6888
+ 51 8347
+ 7155 6904
+ 51 8349
= 8350 250
= 8349 1
+ 7145 6888
+ 51 8353
+ 7154 6904
+ 51 8355
= 8356 250
= 8355 1
+ 7144 6888
+ 51 8359
+ 7153 6904
+ 51 8361
= 8362 250
= 8361 1
+ 3574 6888
+ 51 8365
+ 3580 6904
+ 51 8367
= 8368 250
= 8367 1
+ 3573 6888
+ 51 8371
+ 3579 6904
+ 51 8373
= 8374 250
= 8373 1
+ 3572 6888
+ 51 8377
+ 3578 6904
+ 51 8379
= 8380 250
= 8379 1
+ 3571 6888
+ 51 8383
+ 3577 6904
+ 51 8385
= 8386 250
= 8385 1
+ 3562 6888
+ 51 8389
+ 3576 6904
+ 51 8391
= 8392 250
= 8391 1
+ 1 6937
+ 5 6939
= 8396 8
refl 8395
law 8398
subst 8397 6937 6513 7104 8399
spec 3608 6888 3610
subst 8394 8395 6612 8400 8401
subst 8394 6612 6037 6804 8402
refl 8390
law 8404
subst 8393 8389 6037 8403 8405
spec 3617 6888 3618
subst 8388 8390 6038 8406 8407
refl 8384
law 8409
subst 8387 8383 6038 8408 8410
spec 3626 6888 3627
subst 8382 8384 6039 8411 8412
refl 8378
law 8414
subst 8381 8377 6039 8413 8415
spec 3635 6888 3636
subst 8376 8378 6040 8416 8417
refl 8372
law 8419
subst 8375 8371 6040 8418 8420
spec 3644 6888 3645
subst 8370 8372 6041 8421 8422
refl 8366
law 8424
subst 8369 8365 6041 8423 8425
+ 7153 1
+ 51 3642
= 8427 8428
spec 1584 3574 1585
spec 8429 6888 8430
subst 8364 8366 6042 8426 8431
refl 8360
law 8433
subst 8363 8359 6042 8432 8434
+ 7154 1
+ 51 8427
= 8436 8437
spec 1584 7144 1585
spec 8438 6888 8439
subst 8358 8360 6043 8435 8440
refl 8354
law 8442
subst 8357 8353 6043 8441 8443
+ 7155 1
+ 51 8436
= 8445 8446
spec 1584 7145 1585
spec 8447 6888 8448
subst 8352 8354 6044 8444 8449
refl 8348
law 8451
subst 8351 8347 6044 8450 8452
+ 7156 1
+ 51 8445
= 8454 8455
spec 1584 7146 1585
spec 8456 6888 8457
subst 8346 8348 6045 8453 8458
refl 8342
law 8460
subst 8345 8341 6045 8459 8461
+ 7157 1
+ 51 8454
= 8463 8464
spec 1584 7147 1585
spec 8465 6888 8466
subst 8340 8342 6046 8462 8467
refl 8336
law 8469
subst 8339 8335 6046 8468 8470
+ 7158 1
+ 51 8463
= 8472 8473
spec 1584 7148 1585
spec 8474 6888 8475
subst 8334 8336 6047 8471 8476
refl 8330
law 8478
subst 8333 8329 6047 8477 8479
+ 7159 1
+ 51 8472
= 8481 8482
spec 1584 7149 1585
spec 8483 6888 8484
subst 8328 8330 6048 8480 8485
refl 8324
law 8487
subst 8327 8323 6048 8486 8488
+ 7160 1
+ 51 8481
= 8490 8491
spec 1584 7150 1585
spec 8492 6888 8493
subst 8322 8324 6049 8489 8494
refl 8318
law 8496
subst 8321 8317 6049 8495 8497
+ 8279 1
+ 51 8490
= 8499 8500
spec 1584 7151 1585
spec 8501 6888 8502
subst 8316 8318 7678 8498 8503
refl 8312
law 8505
subst 8315 8311 7678 8504 8506
+ 8280 1
+ 51 8499
= 8508 8509
spec 1584 8272 1585
spec 8510 6888 8511
subst 8310 8312 7679 8507 8512
refl 8306
law 8514
subst 8309 8305 7679 8513 8515
+ 8281 1
+ 51 8508
= 8517 8518
spec 1584 8273 1585
spec 8519 6888 8520
subst 8304 8306 7680 8516 8521
refl 8300
law 8523
subst 8303 8299 7680 8522 8524
+ 8282 1
+ 51 8517
= 8526 8527
spec 1584 8274 1585
spec 8528 6888 8529
subst 8298 8300 7681 8525 8530
refl 8294
law 8532
subst 8297 8293 7681 8531 8533
+ 8283 1
+ 51 8526
= 8535 8536
spec 1584 8275 1585
spec 8537 6888 8538
subst 8292 8294 7682 8534 8539
refl 8288
law 8541
subst 8291 8287 7682 8540 8542
+ 8284 1
+ 51 8535
= 8544 8545
spec 1584 8276 1585
spec 8546 6888 8547
subst 8286 8288 7683 8543 8548
+ 8277 5954
+ 8284 5962
= 8551 8544
= 5962 1
* 1489 5940
* 1489 5959
= 8555 1897
refl 8554
law 8557
subst 8556 5940 6013 7666 8558
= 5962 7670
refl 5954
law 8561
subst 8560 200 1489 2001 8562
subst 8553 8554 7135 8559 8563
subst 8553 7135 6888 7560 8564
refl 8550
law 8566
subst 8552 5954 6888 8565 8567
+ 1 5962
= 5963 8569
= 5961 1
+ 1492 7151
+ 1492 7160
= 8573 1
+ 1491 7151
+ 51 8575
+ 1491 7160
+ 51 8577
= 8578 250
= 8577 1
+ 1490 7151
+ 51 8581
+ 1490 7160
+ 51 8583
= 8584 250
= 8583 1
+ 1489 7151
+ 51 8587
+ 1489 7160
+ 51 8589
= 8590 250
= 8589 1
+ 1488 7151
+ 51 8593
+ 1488 7160
+ 51 8595
= 8596 250
spec 1579 7151 1586
refl 8594
law 8599
subst 8597 8593 8273 8598 8600
spec 1593 7151 1594
subst 8592 8594 8274 8601 8602
refl 8588
law 8604
subst 8591 8587 8274 8603 8605
spec 1602 7151 1603
subst 8586 8588 8275 8606 8607
refl 8582
law 8609
subst 8585 8581 8275 8608 8610
spec 1611 7151 1612
subst 8580 8582 8276 8611 8612
refl 8576
law 8614
subst 8579 8575 8276 8613 8615
spec 1620 7151 1621
subst 8574 8576 8277 8616 8617
+ 1492 5952
+ 1492 5960
= 8620 1618
= 5960 1
* 1488 5940
* 1488 5959
= 8624 1876
refl 8623
law 8626
subst 8625 5940 6013 7666 8627
= 5960 7670
refl 5952
law 8630
subst 8629 199 1488 1996 8631
subst 8622 8623 7325 8628 8632
subst 8622 7325 7151 7548 8633
refl 8619
law 8635
subst 8621 5952 7151 8634 8636
+ 1 5960
= 5961 8638
refl 5953
law 8640
subst 8639 231 1492 2096 8641
subst 8571 8619 8572 8637 8642
subst 8571 8572 8277 8618 8643
refl 5955
law 8645
subst 8570 5953 8277 8644 8646
subst 8271 8550 8278 8568 8647
subst 8271 8278 7683 8549 8648
refl 5956
law 8650
subst 8270 5955 7683 8649 8651
subst 5970 7684 6008 8269 8652
subst 5970 6008 5957 7677 8653
mp 5958 5968 8654
intro 8655
subst 5896 5940 5 395 8656
mp 5951 395 8657
intro 8658
gen 8659
mp 5943 5947 8660
intro 8661
dne 8662
mp 5896 5939 8663
mp 5889 5891 8664
intro 8665
dne 8666
intro 8667
gen 8668
mp 249 5885 8669
intro 8670
= 214 212
imp 8672 89
all 8673
imp 8674 89
* 215 1
spec 140 8676 395
+ 217 1
= 8678 212
imp 8679 89
all 8680
imp 8681 89
* 5737 17
s 8683
+ 8684 1
+ 5737 211
+ 8686 186
= 8685 8687
imp 8688 89
all 8689
imp 8690 89
+ 8687 1
= 8692 5
imp 8693 89
all 8694
imp 8695 89
= 8685 5
imp 8697 89
all 8698
imp 8699 89
imp 8696 8700
imp 8691 8701
* 199 310
* 8703 102
s 8704
+ 8705 1
= 8706 17
imp 8707 89
all 8708
imp 8709 89
= 8706 5
imp 8711 89
all 8712
imp 8713 89
imp 98 8714
imp 8710 8715
all 8716
+ 215 3548
+ 8718 59
s 8676
spec 115 8720 395
spec 8717 8719 8721
spec 8702 8676 8722
mp 221 8723 395
= 5643 17
imp 8725 89
all 8726
imp 226 89
= 198 5
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
imp 8733 4623
spec 184 5 395
spec 8734 222 8735
mp 8728 8736 395
= 8692 8683
imp 8738 89
all 8739
imp 8740 89
= 5643 102
imp 8742 89
all 8743
imp 8744 89
= 5643 310
imp 8746 89
all 8747
imp 8748 89
imp 4633 5647
imp 8749 8750
imp 8727 89
imp 98 5647
imp 8752 8753
all 8754
spec 115 222 395
spec 8755 17 8756
spec 8751 5 8757
imp 5750 89
= 5814 5
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 8764 4638
spec 184 17 395
spec 8765 222 8766
mp 8759 8767 395
mp 8745 8758 8768
mp 107 8769 395
+ 8703 5737
+ 8771 400
+ 8772 1
= 8773 8704
imp 8774 89
all 8775
imp 8776 89
+ 215 8703
* 5 310
+ 8778 8779
+ 8780 1
* 215 310
= 8781 8782
imp 8783 89
all 8784
imp 8785 89
+ 222 5
+ 222 102
* 199 8788
+ 8789 215
* 8788 5
+ 8790 8791
+ 8792 1
* 8789 5
= 8793 8794
imp 8795 89
all 8796
imp 8797 89
* 199 8787
* 199 5643
+ 8799 8800
* 8787 5643
+ 8801 8802
+ 8803 8719
* 8799 5643
= 8804 8805
+ 222 17
* 199 8807
+ 8808 8799
* 8807 8787
+ 8809 8810
+ 8811 1
* 8808 8787
= 8812 8813
imp 8814 89
spec 8815 8719 395
+ 8811 217
= 8817 1
+ 5 6051
+ 5 8819
+ 5 8820
+ 64 8821
+ 64 8822
+ 1 8823
+ 1 8824
+ 1 8825
+ 1 8826
+ 1 8827
+ 1 8828
+ 1 8829
+ 1 8830
+ 51 8831
+ 51 8832
+ 51 8833
+ 51 8834
+ 51 8835
+ 51 8836
+ 51 8837
+ 51 8838
+ 51 8839
+ 51 8840
+ 51 8841
+ 51 8842
+ 51 8843
+ 51 8844
+ 51 8845
+ 51 8846
+ 51 8847
+ 51 8848
+ 51 8849
+ 51 8850
+ 51 8851
+ 51 8852
+ 51 8853
+ 51 8854
+ 51 8855
+ 51 8856
+ 51 8857
+ 51 8858
+ 51 8859
+ 51 8860
+ 51 8861
+ 51 8862
= 1 8813
= 8813 1
* 7156 6011
+ 17 17
+ 51 8867
+ 51 8868
+ 51 8869
+ 51 8870
+ 51 8871
+ 51 8872
+ 51 8873
+ 51 8874
* 8875 6015
= 8876 1
+ 51 8830
+ 51 8878
+ 51 8879
+ 51 8880
+ 51 8881
+ 51 8882
+ 51 8883
+ 51 8884
+ 51 8885
+ 51 8886
+ 51 8887
+ 51 8888
+ 51 8889
+ 51 8890
+ 51 8891
+ 51 8892
+ 51 8893
+ 51 8894
+ 51 8895
+ 51 8896
+ 51 8897
+ 51 8898
+ 51 8899
+ 51 8900
+ 51 8901
+ 51 8902
+ 51 8903
+ 51 8904
+ 6011 8905
+ 17 8867
+ 17 8907
+ 17 8908
+ 17 8909
+ 17 8910
+ 17 8911
+ 802 8912
+ 802 8913
+ 5 8914
+ 5 8915
+ 5 8916
+ 5 8917
+ 5 8918
+ 5 8919
+ 5 8920
+ 51 8921
+ 51 8922
+ 51 8923
+ 51 8924
+ 51 8925
+ 51 8926
+ 51 8927
+ 51 8928
+ 51 8929
+ 51 8930
+ 51 8931
+ 51 8932
+ 51 8933
+ 51 8934
+ 51 8935
+ 51 8936
+ 51 8937
+ 51 8938
+ 51 8939
+ 51 8940
+ 51 8941
+ 51 8942
+ 51 8943
+ 51 8944
+ 51 8945
+ 51 8946
+ 51 8947
+ 51 8948
+ 6015 8949
= 8950 1
+ 3839 8905
+ 51 8952
+ 3842 8949
+ 51 8954
= 8955 250
= 8954 1
+ 1578 8905
+ 51 8958
+ 3841 8949
+ 51 8960
= 8961 250
= 8960 1
+ 250 8905
+ 51 8964
+ 1580 8949
+ 51 8966
= 8967 250
= 8966 1
+ 1 8905
+ 51 8970
+ 5 8949
+ 51 8972
= 8973 250
= 8972 1
+ 1 8904
+ 51 8976
+ 5 8948
+ 51 8978
= 8979 250
= 8978 1
+ 1 8903
+ 51 8982
+ 5 8947
+ 51 8984
= 8985 250
= 8984 1
+ 1 8902
+ 51 8988
+ 5 8946
+ 51 8990
= 8991 250
= 8990 1
+ 1 8901
+ 51 8994
+ 5 8945
+ 51 8996
= 8997 250
= 8996 1
+ 1 8900
+ 51 9000
+ 5 8944
+ 51 9002
= 9003 250
= 9002 1
+ 1 8899
+ 51 9006
+ 5 8943
+ 51 9008
= 9009 250
= 9008 1
+ 1 8898
+ 51 9012
+ 5 8942
+ 51 9014
= 9015 250
= 9014 1
+ 1 8897
+ 51 9018
+ 5 8941
+ 51 9020
= 9021 250
= 9020 1
+ 1 8896
+ 51 9024
+ 5 8940
+ 51 9026
= 9027 250
= 9026 1
+ 1 8895
+ 51 9030
+ 5 8939
+ 51 9032
= 9033 250
= 9032 1
+ 1 8894
+ 51 9036
+ 5 8938
+ 51 9038
= 9039 250
= 9038 1
+ 1 8893
+ 51 9042
+ 5 8937
+ 51 9044
= 9045 250
= 9044 1
+ 1 8892
+ 51 9048
+ 5 8936
+ 51 9050
= 9051 250
= 9050 1
+ 1 8891
+ 51 9054
+ 5 8935
+ 51 9056
= 9057 250
= 9056 1
+ 1 8890
+ 51 9060
+ 5 8934
+ 51 9062
= 9063 250
= 9062 1
+ 1 8889
+ 51 9066
+ 5 8933
+ 51 9068
= 9069 250
= 9068 1
+ 1 8888
+ 51 9072
+ 5 8932
+ 51 9074
= 9075 250
= 9074 1
+ 1 8887
+ 51 9078
+ 5 8931
+ 51 9080
= 9081 250
= 9080 1
+ 1 8886
+ 51 9084
+ 5 8930
+ 51 9086
= 9087 250
= 9086 1
+ 1 8885
+ 51 9090
+ 5 8929
+ 51 9092
= 9093 250
= 9092 1
+ 1 8884
+ 51 9096
+ 5 8928
+ 51 9098
= 9099 250
= 9098 1
+ 1 8883
+ 51 9102
+ 5 8927
+ 51 9104
= 9105 250
= 9104 1
+ 1 8882
+ 51 9108
+ 5 8926
+ 51 9110
= 9111 250
= 9110 1
+ 1 8881
+ 51 9114
+ 5 8925
+ 51 9116
= 9117 250
= 9116 1
+ 1 8880
+ 51 9120
+ 5 8924
+ 51 9122
= 9123 250
= 9122 1
+ 1 8879
+ 51 9126
+ 5 8923
+ 51 9128
= 9129 250
= 9128 1
+ 1 8878
+ 51 9132
+ 5 8922
+ 51 9134
= 9135 250
spec 3788 8830 3790
refl 9133
law 9138
subst 9136 9132 8832 9137 9139
spec 3788 8878 3790
subst 9131 9133 8833 9140 9141
refl 9127
law 9143
subst 9130 9126 8833 9142 9144
spec 3788 8879 3790
subst 9125 9127 8834 9145 9146
refl 9121
law 9148
subst 9124 9120 8834 9147 9149
spec 3788 8880 3790
subst 9119 9121 8835 9150 9151
refl 9115
law 9153
subst 9118 9114 8835 9152 9154
spec 3788 8881 3790
subst 9113 9115 8836 9155 9156
refl 9109
law 9158
subst 9112 9108 8836 9157 9159
spec 3788 8882 3790
subst 9107 9109 8837 9160 9161
refl 9103
law 9163
subst 9106 9102 8837 9162 9164
spec 3788 8883 3790
subst 9101 9103 8838 9165 9166
refl 9097
law 9168
subst 9100 9096 8838 9167 9169
spec 3788 8884 3790
subst 9095 9097 8839 9170 9171
refl 9091
law 9173
subst 9094 9090 8839 9172 9174
spec 3788 8885 3790
subst 9089 9091 8840 9175 9176
refl 9085
law 9178
subst 9088 9084 8840 9177 9179
spec 3788 8886 3790
subst 9083 9085 8841 9180 9181
refl 9079
law 9183
subst 9082 9078 8841 9182 9184
spec 3788 8887 3790
subst 9077 9079 8842 9185 9186
refl 9073
law 9188
subst 9076 9072 8842 9187 9189
spec 3788 8888 3790
subst 9071 9073 8843 9190 9191
refl 9067
law 9193
subst 9070 9066 8843 9192 9194
spec 3788 8889 3790
subst 9065 9067 8844 9195 9196
refl 9061
law 9198
subst 9064 9060 8844 9197 9199
spec 3788 8890 3790
subst 9059 9061 8845 9200 9201
refl 9055
law 9203
subst 9058 9054 8845 9202 9204
spec 3788 8891 3790
subst 9053 9055 8846 9205 9206
refl 9049
law 9208
subst 9052 9048 8846 9207 9209
spec 3788 8892 3790
subst 9047 9049 8847 9210 9211
refl 9043
law 9213
subst 9046 9042 8847 9212 9214
spec 3788 8893 3790
subst 9041 9043 8848 9215 9216
refl 9037
law 9218
subst 9040 9036 8848 9217 9219
spec 3788 8894 3790
subst 9035 9037 8849 9220 9221
refl 9031
law 9223
subst 9034 9030 8849 9222 9224
spec 3788 8895 3790
subst 9029 9031 8850 9225 9226
refl 9025
law 9228
subst 9028 9024 8850 9227 9229
spec 3788 8896 3790
subst 9023 9025 8851 9230 9231
refl 9019
law 9233
subst 9022 9018 8851 9232 9234
spec 3788 8897 3790
subst 9017 9019 8852 9235 9236
refl 9013
law 9238
subst 9016 9012 8852 9237 9239
spec 3788 8898 3790
subst 9011 9013 8853 9240 9241
refl 9007
law 9243
subst 9010 9006 8853 9242 9244
spec 3788 8899 3790
subst 9005 9007 8854 9245 9246
refl 9001
law 9248
subst 9004 9000 8854 9247 9249
spec 3788 8900 3790
subst 8999 9001 8855 9250 9251
refl 8995
law 9253
subst 8998 8994 8855 9252 9254
spec 3788 8901 3790
subst 8993 8995 8856 9255 9256
refl 8989
law 9258
subst 8992 8988 8856 9257 9259
spec 3788 8902 3790
subst 8987 8989 8857 9260 9261
refl 8983
law 9263
subst 8986 8982 8857 9262 9264
spec 3788 8903 3790
subst 8981 8983 8858 9265 9266
refl 8977
law 9268
subst 8980 8976 8858 9267 9269
spec 3788 8904 3790
subst 8975 8977 8859 9270 9271
refl 8971
law 9273
subst 8974 8970 8859 9272 9274
spec 1583 8905 4195
subst 8969 8971 8860 9275 9276
refl 8965
law 9278
subst 8968 8964 8860 9277 9279
spec 6449 8905 6450
subst 8963 8965 8861 9280 9281
refl 8959
law 9283
subst 8962 8958 8861 9282 9284
spec 6458 8905 6459
subst 8957 8959 8862 9285 9286
refl 8953
law 9288
subst 8956 8952 8862 9287 9289
spec 6467 8905 6468
subst 8951 8953 8863 9290 9291
* 7155 6011
+ 7449 9293
* 8874 6015
+ 7451 9295
= 9296 1
+ 6011 9293
+ 6015 9295
= 9299 6465
= 9295 1
+ 51 8829
+ 51 9302
+ 51 9303
+ 51 9304
+ 51 9305
+ 51 9306
+ 51 9307
+ 51 9308
+ 51 9309
+ 51 9310
+ 51 9311
+ 51 9312
+ 51 9313
+ 51 9314
+ 51 9315
+ 51 9316
+ 51 9317
+ 51 9318
+ 51 9319
+ 51 9320
+ 51 9321
+ 51 9322
+ 51 9323
+ 51 9324
+ 6011 9325
+ 51 8920
+ 51 9327
+ 51 9328
+ 51 9329
+ 51 9330
+ 51 9331
+ 51 9332
+ 51 9333
+ 51 9334
+ 51 9335
+ 51 9336
+ 51 9337
+ 51 9338
+ 51 9339
+ 51 9340
+ 51 9341
+ 51 9342
+ 51 9343
+ 51 9344
+ 51 9345
+ 51 9346
+ 51 9347
+ 51 9348
+ 51 9349
+ 6015 9350
= 9351 1
+ 3839 9325
+ 51 9353
+ 3842 9350
+ 51 9355
= 9356 250
= 9355 1
+ 1578 9325
+ 51 9359
+ 3841 9350
+ 51 9361
= 9362 250
= 9361 1
+ 250 9325
+ 51 9365
+ 1580 9350
+ 51 9367
= 9368 250
= 9367 1
+ 1 9325
+ 51 9371
+ 5 9350
+ 51 9373
= 9374 250
= 9373 1
+ 1 9324
+ 51 9377
+ 5 9349
+ 51 9379
= 9380 250
= 9379 1
+ 1 9323
+ 51 9383
+ 5 9348
+ 51 9385
= 9386 250
= 9385 1
+ 1 9322
+ 51 9389
+ 5 9347
+ 51 9391
= 9392 250
= 9391 1
+ 1 9321
+ 51 9395
+ 5 9346
+ 51 9397
= 9398 250
= 9397 1
+ 1 9320
+ 51 9401
+ 5 9345
+ 51 9403
= 9404 250
= 9403 1
+ 1 9319
+ 51 9407
+ 5 9344
+ 51 9409
= 9410 250
= 9409 1
+ 1 9318
+ 51 9413
+ 5 9343
+ 51 9415
= 9416 250
= 9415 1
+ 1 9317
+ 51 9419
+ 5 9342
+ 51 9421
= 9422 250
= 9421 1
+ 1 9316
+ 51 9425
+ 5 9341
+ 51 9427
= 9428 250
= 9427 1
+ 1 9315
+ 51 9431
+ 5 9340
+ 51 9433
= 9434 250
= 9433 1
+ 1 9314
+ 51 9437
+ 5 9339
+ 51 9439
= 9440 250
= 9439 1
+ 1 9313
+ 51 9443
+ 5 9338
+ 51 9445
= 9446 250
= 9445 1
+ 1 9312
+ 51 9449
+ 5 9337
+ 51 9451
= 9452 250
= 9451 1
+ 1 9311
+ 51 9455
+ 5 9336
+ 51 9457
= 9458 250
= 9457 1
+ 1 9310
+ 51 9461
+ 5 9335
+ 51 9463
= 9464 250
= 9463 1
+ 1 9309
+ 51 9467
+ 5 9334
+ 51 9469
= 9470 250
= 9469 1
+ 1 9308
+ 51 9473
+ 5 9333
+ 51 9475
= 9476 250
= 9475 1
+ 1 9307
+ 51 9479
+ 5 9332
+ 51 9481
= 9482 250
= 9481 1
+ 1 9306
+ 51 9485
+ 5 9331
+ 51 9487
= 9488 250
= 9487 1
+ 1 9305
+ 51 9491
+ 5 9330
+ 51 9493
= 9494 250
= 9493 1
+ 1 9304
+ 51 9497
+ 5 9329
+ 51 9499
= 9500 250
= 9499 1
+ 1 9303
+ 51 9503
+ 5 9328
+ 51 9505
= 9506 250
= 9505 1
+ 1 9302
+ 51 9509
+ 5 9327
+ 51 9511
= 9512 250
spec 3788 8829 3790
refl 9510
law 9515
subst 9513 9509 8878 9514 9516
spec 3788 9302 3790
subst 9508 9510 8879 9517 9518
refl 9504
law 9520
subst 9507 9503 8879 9519 9521
spec 3788 9303 3790
subst 9502 9504 8880 9522 9523
refl 9498
law 9525
subst 9501 9497 8880 9524 9526
spec 3788 9304 3790
subst 9496 9498 8881 9527 9528
refl 9492
law 9530
subst 9495 9491 8881 9529 9531
spec 3788 9305 3790
subst 9490 9492 8882 9532 9533
refl 9486
law 9535
subst 9489 9485 8882 9534 9536
spec 3788 9306 3790
subst 9484 9486 8883 9537 9538
refl 9480
law 9540
subst 9483 9479 8883 9539 9541
spec 3788 9307 3790
subst 9478 9480 8884 9542 9543
refl 9474
law 9545
subst 9477 9473 8884 9544 9546
spec 3788 9308 3790
subst 9472 9474 8885 9547 9548
refl 9468
law 9550
subst 9471 9467 8885 9549 9551
spec 3788 9309 3790
subst 9466 9468 8886 9552 9553
refl 9462
law 9555
subst 9465 9461 8886 9554 9556
spec 3788 9310 3790
subst 9460 9462 8887 9557 9558
refl 9456
law 9560
subst 9459 9455 8887 9559 9561
spec 3788 9311 3790
subst 9454 9456 8888 9562 9563
refl 9450
law 9565
subst 9453 9449 8888 9564 9566
spec 3788 9312 3790
subst 9448 9450 8889 9567 9568
refl 9444
law 9570
subst 9447 9443 8889 9569 9571
spec 3788 9313 3790
subst 9442 9444 8890 9572 9573
refl 9438
law 9575
subst 9441 9437 8890 9574 9576
spec 3788 9314 3790
subst 9436 9438 8891 9577 9578
refl 9432
law 9580
subst 9435 9431 8891 9579 9581
spec 3788 9315 3790
subst 9430 9432 8892 9582 9583
refl 9426
law 9585
subst 9429 9425 8892 9584 9586
spec 3788 9316 3790
subst 9424 9426 8893 9587 9588
refl 9420
law 9590
subst 9423 9419 8893 9589 9591
spec 3788 9317 3790
subst 9418 9420 8894 9592 9593
refl 9414
law 9595
subst 9417 9413 8894 9594 9596
spec 3788 9318 3790
subst 9412 9414 8895 9597 9598
refl 9408
law 9600
subst 9411 9407 8895 9599 9601
spec 3788 9319 3790
subst 9406 9408 8896 9602 9603
refl 9402
law 9605
subst 9405 9401 8896 9604 9606
spec 3788 9320 3790
subst 9400 9402 8897 9607 9608
refl 9396
law 9610
subst 9399 9395 8897 9609 9611
spec 3788 9321 3790
subst 9394 9396 8898 9612 9613
refl 9390
law 9615
subst 9393 9389 8898 9614 9616
spec 3788 9322 3790
subst 9388 9390 8899 9617 9618
refl 9384
law 9620
subst 9387 9383 8899 9619 9621
spec 3788 9323 3790
subst 9382 9384 8900 9622 9623
refl 9378
law 9625
subst 9381 9377 8900 9624 9626
spec 3788 9324 3790
subst 9376 9378 8901 9627 9628
refl 9372
law 9630
subst 9375 9371 8901 9629 9631
spec 1583 9325 4195
subst 9370 9372 8902 9632 9633
refl 9366
law 9635
subst 9369 9365 8902 9634 9636
spec 6449 9325 6450
subst 9364 9366 8903 9637 9638
refl 9360
law 9640
subst 9363 9359 8903 9639 9641
spec 6458 9325 6459
subst 9358 9360 8904 9642 9643
refl 9354
law 9645
subst 9357 9353 8904 9644 9646
spec 6467 9325 6468
subst 9352 9354 8905 9647 9648
* 7154 6011
+ 7449 9650
* 8873 6015
+ 7451 9652
= 9653 1
+ 6011 9650
+ 6015 9652
= 9656 6465
= 9652 1
+ 51 8828
+ 51 9659
+ 51 9660
+ 51 9661
+ 51 9662
+ 51 9663
+ 51 9664
+ 51 9665
+ 51 9666
+ 51 9667
+ 51 9668
+ 51 9669
+ 51 9670
+ 51 9671
+ 51 9672
+ 51 9673
+ 51 9674
+ 51 9675
+ 51 9676
+ 51 9677
+ 6011 9678
+ 51 8919
+ 51 9680
+ 51 9681
+ 51 9682
+ 51 9683
+ 51 9684
+ 51 9685
+ 51 9686
+ 51 9687
+ 51 9688
+ 51 9689
+ 51 9690
+ 51 9691
+ 51 9692
+ 51 9693
+ 51 9694
+ 51 9695
+ 51 9696
+ 51 9697
+ 51 9698
+ 6015 9699
= 9700 1
+ 3839 9678
+ 51 9702
+ 3842 9699
+ 51 9704
= 9705 250
= 9704 1
+ 1578 9678
+ 51 9708
+ 3841 9699
+ 51 9710
= 9711 250
= 9710 1
+ 250 9678
+ 51 9714
+ 1580 9699
+ 51 9716
= 9717 250
= 9716 1
+ 1 9678
+ 51 9720
+ 5 9699
+ 51 9722
= 9723 250
= 9722 1
+ 1 9677
+ 51 9726
+ 5 9698
+ 51 9728
= 9729 250
= 9728 1
+ 1 9676
+ 51 9732
+ 5 9697
+ 51 9734
= 9735 250
= 9734 1
+ 1 9675
+ 51 9738
+ 5 9696
+ 51 9740
= 9741 250
= 9740 1
+ 1 9674
+ 51 9744
+ 5 9695
+ 51 9746
= 9747 250
= 9746 1
+ 1 9673
+ 51 9750
+ 5 9694
+ 51 9752
= 9753 250
= 9752 1
+ 1 9672
+ 51 9756
+ 5 9693
+ 51 9758
= 9759 250
= 9758 1
+ 1 9671
+ 51 9762
+ 5 9692
+ 51 9764
= 9765 250
= 9764 1
+ 1 9670
+ 51 9768
+ 5 9691
+ 51 9770
= 9771 250
= 9770 1
+ 1 9669
+ 51 9774
+ 5 9690
+ 51 9776
= 9777 250
= 9776 1
+ 1 9668
+ 51 9780
+ 5 9689
+ 51 9782
= 9783 250
= 9782 1
+ 1 9667
+ 51 9786
+ 5 9688
+ 51 9788
= 9789 250
= 9788 1
+ 1 9666
+ 51 9792
+ 5 9687
+ 51 9794
= 9795 250
= 9794 1
+ 1 9665
+ 51 9798
+ 5 9686
+ 51 9800
= 9801 250
= 9800 1
+ 1 9664
+ 51 9804
+ 5 9685
+ 51 9806
= 9807 250
= 9806 1
+ 1 9663
+ 51 9810
+ 5 9684
+ 51 9812
= 9813 250
= 9812 1
+ 1 9662
+ 51 9816
+ 5 9683
+ 51 9818
= 9819 250
= 9818 1
+ 1 9661
+ 51 9822
+ 5 9682
+ 51 9824
= 9825 250
= 9824 1
+ 1 9660
+ 51 9828
+ 5 9681
+ 51 9830
= 9831 250
= 9830 1
+ 1 9659
+ 51 9834
+ 5 9680
+ 51 9836
= 9837 250
spec 3788 8828 3790
refl 9835
law 9840
subst 9838 9834 9302 9839 9841
spec 3788 9659 3790
subst 9833 9835 9303 9842 9843
refl 9829
law 9845
subst 9832 9828 9303 9844 9846
spec 3788 9660 3790
subst 9827 9829 9304 9847 9848
refl 9823
law 9850
subst 9826 9822 9304 9849 9851
spec 3788 9661 3790
subst 9821 9823 9305 9852 9853
refl 9817
law 9855
subst 9820 9816 9305 9854 9856
spec 3788 9662 3790
subst 9815 9817 9306 9857 9858
refl 9811
law 9860
subst 9814 9810 9306 9859 9861
spec 3788 9663 3790
subst 9809 9811 9307 9862 9863
refl 9805
law 9865
subst 9808 9804 9307 9864 9866
spec 3788 9664 3790
subst 9803 9805 9308 9867 9868
refl 9799
law 9870
subst 9802 9798 9308 9869 9871
spec 3788 9665 3790
subst 9797 9799 9309 9872 9873
refl 9793
law 9875
subst 9796 9792 9309 9874 9876
spec 3788 9666 3790
subst 9791 9793 9310 9877 9878
refl 9787
law 9880
subst 9790 9786 9310 9879 9881
spec 3788 9667 3790
subst 9785 9787 9311 9882 9883
refl 9781
law 9885
subst 9784 9780 9311 9884 9886
spec 3788 9668 3790
subst 9779 9781 9312 9887 9888
refl 9775
law 9890
subst 9778 9774 9312 9889 9891
spec 3788 9669 3790
subst 9773 9775 9313 9892 9893
refl 9769
law 9895
subst 9772 9768 9313 9894 9896
spec 3788 9670 3790
subst 9767 9769 9314 9897 9898
refl 9763
law 9900
subst 9766 9762 9314 9899 9901
spec 3788 9671 3790
subst 9761 9763 9315 9902 9903
refl 9757
law 9905
subst 9760 9756 9315 9904 9906
spec 3788 9672 3790
subst 9755 9757 9316 9907 9908
refl 9751
law 9910
subst 9754 9750 9316 9909 9911
spec 3788 9673 3790
subst 9749 9751 9317 9912 9913
refl 9745
law 9915
subst 9748 9744 9317 9914 9916
spec 3788 9674 3790
subst 9743 9745 9318 9917 9918
refl 9739
law 9920
subst 9742 9738 9318 9919 9921
spec 3788 9675 3790
subst 9737 9739 9319 9922 9923
refl 9733
law 9925
subst 9736 9732 9319 9924 9926
spec 3788 9676 3790
subst 9731 9733 9320 9927 9928
refl 9727
law 9930
subst 9730 9726 9320 9929 9931
spec 3788 9677 3790
subst 9725 9727 9321 9932 9933
refl 9721
law 9935
subst 9724 9720 9321 9934 9936
spec 1583 9678 4195
subst 9719 9721 9322 9937 9938
refl 9715
law 9940
subst 9718 9714 9322 9939 9941
spec 6449 9678 6450
subst 9713 9715 9323 9942 9943
refl 9709
law 9945
subst 9712 9708 9323 9944 9946
spec 6458 9678 6459
subst 9707 9709 9324 9947 9948
refl 9703
law 9950
subst 9706 9702 9324 9949 9951
spec 6467 9678 6468
subst 9701 9703 9325 9952 9953
* 7153 6011
+ 7449 9955
* 8872 6015
+ 7451 9957
= 9958 1
+ 6011 9955
+ 6015 9957
= 9961 6465
= 9957 1
+ 51 8827
+ 51 9964
+ 51 9965
+ 51 9966
+ 51 9967
+ 51 9968
+ 51 9969
+ 51 9970
+ 51 9971
+ 51 9972
+ 51 9973
+ 51 9974
+ 51 9975
+ 51 9976
+ 51 9977
+ 51 9978
+ 6011 9979
+ 51 8918
+ 51 9981
+ 51 9982
+ 51 9983
+ 51 9984
+ 51 9985
+ 51 9986
+ 51 9987
+ 51 9988
+ 51 9989
+ 51 9990
+ 51 9991
+ 51 9992
+ 51 9993
+ 51 9994
+ 51 9995
+ 6015 9996
= 9997 1
+ 3839 9979
+ 51 9999
+ 3842 9996
+ 51 10001
= 10002 250
= 10001 1
+ 1578 9979
+ 51 10005
+ 3841 9996
+ 51 10007
= 10008 250
= 10007 1
+ 250 9979
+ 51 10011
+ 1580 9996
+ 51 10013
= 10014 250
= 10013 1
+ 1 9979
+ 51 10017
+ 5 9996
+ 51 10019
= 10020 250
= 10019 1
+ 1 9978
+ 51 10023
+ 5 9995
+ 51 10025
= 10026 250
= 10025 1
+ 1 9977
+ 51 10029
+ 5 9994
+ 51 10031
= 10032 250
= 10031 1
+ 1 9976
+ 51 10035
+ 5 9993
+ 51 10037
= 10038 250
= 10037 1
+ 1 9975
+ 51 10041
+ 5 9992
+ 51 10043
= 10044 250
= 10043 1
+ 1 9974
+ 51 10047
+ 5 9991
+ 51 10049
= 10050 250
= 10049 1
+ 1 9973
+ 51 10053
+ 5 9990
+ 51 10055
= 10056 250
= 10055 1
+ 1 9972
+ 51 10059
+ 5 9989
+ 51 10061
= 10062 250
= 10061 1
+ 1 9971
+ 51 10065
+ 5 9988
+ 51 10067
= 10068 250
= 10067 1
+ 1 9970
+ 51 10071
+ 5 9987
+ 51 10073
= 10074 250
= 10073 1
+ 1 9969
+ 51 10077
+ 5 9986
+ 51 10079
= 10080 250
= 10079 1
+ 1 9968
+ 51 10083
+ 5 9985
+ 51 10085
= 10086 250
= 10085 1
+ 1 9967
+ 51 10089
+ 5 9984
+ 51 10091
= 10092 250
= 10091 1
+ 1 9966
+ 51 10095
+ 5 9983
+ 51 10097
= 10098 250
= 10097 1
+ 1 9965
+ 51 10101
+ 5 9982
+ 51 10103
= 10104 250
= 10103 1
+ 1 9964
+ 51 10107
+ 5 9981
+ 51 10109
= 10110 250
spec 3788 8827 3790
refl 10108
law 10113
subst 10111 10107 9659 10112 10114
spec 3788 9964 3790
subst 10106 10108 9660 10115 10116
refl 10102
law 10118
subst 10105 10101 9660 10117 10119
spec 3788 9965 3790
subst 10100 10102 9661 10120 10121
refl 10096
law 10123
subst 10099 10095 9661 10122 10124
spec 3788 9966 3790
subst 10094 10096 9662 10125 10126
refl 10090
law 10128
subst 10093 10089 9662 10127 10129
spec 3788 9967 3790
subst 10088 10090 9663 10130 10131
refl 10084
law 10133
subst 10087 10083 9663 10132 10134
spec 3788 9968 3790
subst 10082 10084 9664 10135 10136
refl 10078
law 10138
subst 10081 10077 9664 10137 10139
spec 3788 9969 3790
subst 10076 10078 9665 10140 10141
refl 10072
law 10143
subst 10075 10071 9665 10142 10144
spec 3788 9970 3790
subst 10070 10072 9666 10145 10146
refl 10066
law 10148
subst 10069 10065 9666 10147 10149
spec 3788 9971 3790
subst 10064 10066 9667 10150 10151
refl 10060
law 10153
subst 10063 10059 9667 10152 10154
spec 3788 9972 3790
subst 10058 10060 9668 10155 10156
refl 10054
law 10158
subst 10057 10053 9668 10157 10159
spec 3788 9973 3790
subst 10052 10054 9669 10160 10161
refl 10048
law 10163
subst 10051 10047 9669 10162 10164
spec 3788 9974 3790
subst 10046 10048 9670 10165 10166
refl 10042
law 10168
subst 10045 10041 9670 10167 10169
spec 3788 9975 3790
subst 10040 10042 9671 10170 10171
refl 10036
law 10173
subst 10039 10035 9671 10172 10174
spec 3788 9976 3790
subst 10034 10036 9672 10175 10176
refl 10030
law 10178
subst 10033 10029 9672 10177 10179
spec 3788 9977 3790
subst 10028 10030 9673 10180 10181
refl 10024
law 10183
subst 10027 10023 9673 10182 10184
spec 3788 9978 3790
subst 10022 10024 9674 10185 10186
refl 10018
law 10188
subst 10021 10017 9674 10187 10189
spec 1583 9979 4195
subst 10016 10018 9675 10190 10191
refl 10012
law 10193
subst 10015 10011 9675 10192 10194
spec 6449 9979 6450
subst 10010 10012 9676 10195 10196
refl 10006
law 10198
subst 10009 10005 9676 10197 10199
spec 6458 9979 6459
subst 10004 10006 9677 10200 10201
refl 10000
law 10203
subst 10003 9999 9677 10202 10204
spec 6467 9979 6468
subst 9998 10000 9678 10205 10206
* 3580 6011
+ 7449 10208
* 8871 6015
+ 7451 10210
= 10211 1
+ 6011 10208
+ 6015 10210
= 10214 6465
= 10210 1
+ 51 8826
+ 51 10217
+ 51 10218
+ 51 10219
+ 51 10220
+ 51 10221
+ 51 10222
+ 51 10223
+ 51 10224
+ 51 10225
+ 51 10226
+ 51 10227
+ 6011 10228
+ 51 8917
+ 51 10230
+ 51 10231
+ 51 10232
+ 51 10233
+ 51 10234
+ 51 10235
+ 51 10236
+ 51 10237
+ 51 10238
+ 51 10239
+ 51 10240
+ 6015 10241
= 10242 1
+ 3839 10228
+ 51 10244
+ 3842 10241
+ 51 10246
= 10247 250
= 10246 1
+ 1578 10228
+ 51 10250
+ 3841 10241
+ 51 10252
= 10253 250
= 10252 1
+ 250 10228
+ 51 10256
+ 1580 10241
+ 51 10258
= 10259 250
= 10258 1
+ 1 10228
+ 51 10262
+ 5 10241
+ 51 10264
= 10265 250
= 10264 1
+ 1 10227
+ 51 10268
+ 5 10240
+ 51 10270
= 10271 250
= 10270 1
+ 1 10226
+ 51 10274
+ 5 10239
+ 51 10276
= 10277 250
= 10276 1
+ 1 10225
+ 51 10280
+ 5 10238
+ 51 10282
= 10283 250
= 10282 1
+ 1 10224
+ 51 10286
+ 5 10237
+ 51 10288
= 10289 250
= 10288 1
+ 1 10223
+ 51 10292
+ 5 10236
+ 51 10294
= 10295 250
= 10294 1
+ 1 10222
+ 51 10298
+ 5 10235
+ 51 10300
= 10301 250
= 10300 1
+ 1 10221
+ 51 10304
+ 5 10234
+ 51 10306
= 10307 250
= 10306 1
+ 1 10220
+ 51 10310
+ 5 10233
+ 51 10312
= 10313 250
= 10312 1
+ 1 10219
+ 51 10316
+ 5 10232
+ 51 10318
= 10319 250
= 10318 1
+ 1 10218
+ 51 10322
+ 5 10231
+ 51 10324
= 10325 250
= 10324 1
+ 1 10217
+ 51 10328
+ 5 10230
+ 51 10330
= 10331 250
spec 3788 8826 3790
refl 10329
law 10334
subst 10332 10328 9964 10333 10335
spec 3788 10217 3790
subst 10327 10329 9965 10336 10337
refl 10323
law 10339
subst 10326 10322 9965 10338 10340
spec 3788 10218 3790
subst 10321 10323 9966 10341 10342
refl 10317
law 10344
subst 10320 10316 9966 10343 10345
spec 3788 10219 3790
subst 10315 10317 9967 10346 10347
refl 10311
law 10349
subst 10314 10310 9967 10348 10350
spec 3788 10220 3790
subst 10309 10311 9968 10351 10352
refl 10305
law 10354
subst 10308 10304 9968 10353 10355
spec 3788 10221 3790
subst 10303 10305 9969 10356 10357
refl 10299
law 10359
subst 10302 10298 9969 10358 10360
spec 3788 10222 3790
subst 10297 10299 9970 10361 10362
refl 10293
law 10364
subst 10296 10292 9970 10363 10365
spec 3788 10223 3790
subst 10291 10293 9971 10366 10367
refl 10287
law 10369
subst 10290 10286 9971 10368 10370
spec 3788 10224 3790
subst 10285 10287 9972 10371 10372
refl 10281
law 10374
subst 10284 10280 9972 10373 10375
spec 3788 10225 3790
subst 10279 10281 9973 10376 10377
refl 10275
law 10379
subst 10278 10274 9973 10378 10380
spec 3788 10226 3790
subst 10273 10275 9974 10381 10382
refl 10269
law 10384
subst 10272 10268 9974 10383 10385
spec 3788 10227 3790
subst 10267 10269 9975 10386 10387
refl 10263
law 10389
subst 10266 10262 9975 10388 10390
spec 1583 10228 4195
subst 10261 10263 9976 10391 10392
refl 10257
law 10394
subst 10260 10256 9976 10393 10395
spec 6449 10228 6450
subst 10255 10257 9977 10396 10397
refl 10251
law 10399
subst 10254 10250 9977 10398 10400
spec 6458 10228 6459
subst 10249 10251 9978 10401 10402
refl 10245
law 10404
subst 10248 10244 9978 10403 10405
spec 6467 10228 6468
subst 10243 10245 9979 10406 10407
* 3579 6011
+ 7449 10409
* 8870 6015
+ 7451 10411
= 10412 1
+ 6011 10409
+ 6015 10411
= 10415 6465
= 10411 1
+ 51 8825
+ 51 10418
+ 51 10419
+ 51 10420
+ 51 10421
+ 51 10422
+ 51 10423
+ 51 10424
+ 6011 10425
+ 51 8916
+ 51 10427
+ 51 10428
+ 51 10429
+ 51 10430
+ 51 10431
+ 51 10432
+ 51 10433
+ 6015 10434
= 10435 1
+ 3839 10425
+ 51 10437
+ 3842 10434
+ 51 10439
= 10440 250
= 10439 1
+ 1578 10425
+ 51 10443
+ 3841 10434
+ 51 10445
= 10446 250
= 10445 1
+ 250 10425
+ 51 10449
+ 1580 10434
+ 51 10451
= 10452 250
= 10451 1
+ 1 10425
+ 51 10455
+ 5 10434
+ 51 10457
= 10458 250
= 10457 1
+ 1 10424
+ 51 10461
+ 5 10433
+ 51 10463
= 10464 250
= 10463 1
+ 1 10423
+ 51 10467
+ 5 10432
+ 51 10469
= 10470 250
= 10469 1
+ 1 10422
+ 51 10473
+ 5 10431
+ 51 10475
= 10476 250
= 10475 1
+ 1 10421
+ 51 10479
+ 5 10430
+ 51 10481
= 10482 250
= 10481 1
+ 1 10420
+ 51 10485
+ 5 10429
+ 51 10487
= 10488 250
= 10487 1
+ 1 10419
+ 51 10491
+ 5 10428
+ 51 10493
= 10494 250
= 10493 1
+ 1 10418
+ 51 10497
+ 5 10427
+ 51 10499
= 10500 250
spec 3788 8825 3790
refl 10498
law 10503
subst 10501 10497 10217 10502 10504
spec 3788 10418 3790
subst 10496 10498 10218 10505 10506
refl 10492
law 10508
subst 10495 10491 10218 10507 10509
spec 3788 10419 3790
subst 10490 10492 10219 10510 10511
refl 10486
law 10513
subst 10489 10485 10219 10512 10514
spec 3788 10420 3790
subst 10484 10486 10220 10515 10516
refl 10480
law 10518
subst 10483 10479 10220 10517 10519
spec 3788 10421 3790
subst 10478 10480 10221 10520 10521
refl 10474
law 10523
subst 10477 10473 10221 10522 10524
spec 3788 10422 3790
subst 10472 10474 10222 10525 10526
refl 10468
law 10528
subst 10471 10467 10222 10527 10529
spec 3788 10423 3790
subst 10466 10468 10223 10530 10531
refl 10462
law 10533
subst 10465 10461 10223 10532 10534
spec 3788 10424 3790
subst 10460 10462 10224 10535 10536
refl 10456
law 10538
subst 10459 10455 10224 10537 10539
spec 1583 10425 4195
subst 10454 10456 10225 10540 10541
refl 10450
law 10543
subst 10453 10449 10225 10542 10544
spec 6449 10425 6450
subst 10448 10450 10226 10545 10546
refl 10444
law 10548
subst 10447 10443 10226 10547 10549
spec 6458 10425 6459
subst 10442 10444 10227 10550 10551
refl 10438
law 10553
subst 10441 10437 10227 10552 10554
spec 6467 10425 6468
subst 10436 10438 10228 10555 10556
* 3578 6011
+ 7449 10558
* 8869 6015
+ 7451 10560
= 10561 1
+ 6011 10558
+ 6015 10560
= 10564 6465
= 10560 1
+ 51 8824
+ 51 10567
+ 51 10568
+ 51 10569
+ 6011 10570
+ 51 8915
+ 51 10572
+ 51 10573
+ 51 10574
+ 6015 10575
= 10576 1
+ 3839 10570
+ 51 10578
+ 3842 10575
+ 51 10580
= 10581 250
= 10580 1
+ 1578 10570
+ 51 10584
+ 3841 10575
+ 51 10586
= 10587 250
= 10586 1
+ 250 10570
+ 51 10590
+ 1580 10575
+ 51 10592
= 10593 250
= 10592 1
+ 1 10570
+ 51 10596
+ 5 10575
+ 51 10598
= 10599 250
= 10598 1
+ 1 10569
+ 51 10602
+ 5 10574
+ 51 10604
= 10605 250
= 10604 1
+ 1 10568
+ 51 10608
+ 5 10573
+ 51 10610
= 10611 250
= 10610 1
+ 1 10567
+ 51 10614
+ 5 10572
+ 51 10616
= 10617 250
spec 3788 8824 3790
refl 10615
law 10620
subst 10618 10614 10418 10619 10621
spec 3788 10567 3790
subst 10613 10615 10419 10622 10623
refl 10609
law 10625
subst 10612 10608 10419 10624 10626
spec 3788 10568 3790
subst 10607 10609 10420 10627 10628
refl 10603
law 10630
subst 10606 10602 10420 10629 10631
spec 3788 10569 3790
subst 10601 10603 10421 10632 10633
refl 10597
law 10635
subst 10600 10596 10421 10634 10636
spec 1583 10570 4195
subst 10595 10597 10422 10637 10638
refl 10591
law 10640
subst 10594 10590 10422 10639 10641
spec 6449 10570 6450
subst 10589 10591 10423 10642 10643
refl 10585
law 10645
subst 10588 10584 10423 10644 10646
spec 6458 10570 6459
subst 10583 10585 10424 10647 10648
refl 10579
law 10650
subst 10582 10578 10424 10649 10651
spec 6467 10570 6468
subst 10577 10579 10425 10652 10653
* 3577 6011
+ 7449 10655
* 8868 6015
+ 7451 10657
= 10658 1
+ 6011 10655
+ 6015 10657
= 10661 6465
= 10657 1
+ 6011 8823
+ 6015 8914
= 10665 1
+ 3839 8823
+ 51 10667
+ 3842 8914
+ 51 10669
= 10670 250
= 10669 1
+ 1578 8823
+ 51 10673
+ 3841 8914
+ 51 10675
= 10676 250
= 10675 1
+ 250 8823
+ 51 10679
+ 1580 8914
+ 51 10681
= 10682 250
spec 1583 8823 4195
refl 10680
law 10685
subst 10683 10679 10567 10684 10686
spec 6449 8823 6450
subst 10678 10680 10568 10687 10688
refl 10674
law 10690
subst 10677 10673 10568 10689 10691
spec 6458 8823 6459
subst 10672 10674 10569 10692 10693
refl 10668
law 10695
subst 10671 10667 10569 10694 10696
spec 6467 8823 6468
subst 10666 10668 10570 10697 10698
* 3576 6011
+ 7449 10700
* 8867 6015
+ 7451 10702
= 10703 1
+ 6011 10700
+ 6015 10702
= 10706 6465
= 10702 1
+ 64 3757
+ 10709 10709
+ 802 8908
+ 10711 10711
= 10712 1
+ 3757 10709
+ 64 10714
+ 8908 10711
+ 802 10716
= 10717 4140
= 10716 1
+ 64 8820
+ 5 10720
spec 4143 8820 4149
+ 3756 10709
+ 5 10723
+ 8907 10711
+ 17 10725
= 10726 25
= 10725 1
+ 64 8819
+ 5 10729
spec 4143 8819 4149
+ 3576 10709
+ 5 10732
+ 8867 10711
+ 17 10734
= 10735 25
= 10734 1
+ 64 6051
+ 5 10738
spec 4143 6051 4149
+ 5 10709
+ 5 10741
+ 17 10711
+ 17 10743
= 10744 25
spec 4143 3757 4149
refl 10742
law 10747
subst 10745 10741 10738 10746 10748
+ 8867 1
+ 17 25
= 10750 10751
= 118 4144
all 10753
spec 23 5 395
spec 10754 5 10755
spec 10752 10709 10756
subst 10737 10742 10739 10749 10757
subst 10737 10739 10729 10740 10758
refl 10733
law 10760
subst 10736 10732 10729 10759 10761
+ 8907 1
+ 17 10750
= 10763 10764
spec 10754 3576 10755
spec 10765 10709 10766
subst 10728 10733 10730 10762 10767
subst 10728 10730 10720 10731 10768
refl 10724
law 10770
subst 10727 10723 10720 10769 10771
+ 8908 1
+ 17 10763
= 10773 10774
spec 10754 3756 10755
spec 10775 10709 10776
subst 10719 10724 10721 10772 10777
subst 10719 10721 8822 10722 10778
refl 10715
law 10780
subst 10718 10714 8822 10779 10781
+ 10711 1
+ 802 10773
= 10783 10784
spec 4272 3757 4273
spec 10785 10709 10786
subst 10713 10715 8823 10782 10787
* 5 6011
+ 10789 10789
* 17 6015
+ 10791 10791
= 10792 1
+ 10709 10789
+ 10711 10791
= 10795 10783
= 10791 1
+ 64 3756
+ 5 10798
spec 4143 3756 4149
* 5 51
* 5 3839
+ 10801 10802
* 17 51
* 17 3842
+ 10804 10805
= 10806 1
+ 5 10802
+ 17 10805
= 10809 25
= 10805 1
+ 5 4117
spec 4143 3576 4149
* 5 1578
+ 10801 10814
* 17 3841
+ 10804 10816
= 10817 1
+ 5 10814
+ 17 10816
= 10820 25
= 10816 1
* 5 250
+ 10801 10823
* 17 1580
+ 10804 10825
= 10826 1
+ 5 10823
+ 17 10825
= 10829 25
= 10825 1
+ 10801 59
+ 10804 69
= 10833 1
+ 5 59
+ 17 69
= 10836 25
refl 10835
law 10838
subst 10837 59 64 4713 10839
= 10833 4717
spec 53 5 395
refl 10832
law 10843
subst 10841 10801 5 10842 10844
subst 10834 10835 4172 10840 10845
* 17 250
+ 10804 70
= 10847 10848
* 102 8
+ 190 4725
= 10850 10851
all 10852
spec 74 5 395
spec 10853 51 10854
spec 10849 1 10855
subst 10831 10832 4172 10846 10856
subst 10831 4172 4123 4175 10857
refl 10828
law 10859
subst 10830 10823 4123 10858 10860
+ 1 10825
= 10826 10862
refl 10824
law 10864
subst 10863 10801 5 10842 10865
subst 10827 10828 4135 10861 10866
spec 10849 250 10855
subst 10822 10824 4135 10867 10868
subst 10822 4135 4117 4150 10869
refl 10819
law 10871
subst 10821 10814 4117 10870 10872
+ 1 10816
= 10817 10874
refl 10815
law 10876
subst 10875 10801 5 10842 10877
subst 10818 10819 10812 10873 10878
spec 10849 1578 10855
subst 10811 10815 10812 10879 10880
subst 10811 10812 10798 10813 10881
refl 10808
law 10883
subst 10810 10802 10798 10882 10884
+ 1 10805
= 10806 10886
refl 10803
law 10888
subst 10887 10801 5 10842 10889
subst 10807 10808 10799 10885 10890
spec 10849 3839 10855
subst 10797 10803 10799 10891 10892
subst 10797 10799 10709 10800 10893
refl 10794
law 10895
subst 10796 10789 10709 10894 10896
+ 1 10791
= 10792 10898
refl 10790
law 10900
subst 10899 10789 10709 10894 10901
subst 10793 10794 10710 10897 10902
* 8867 1
+ 70 70
= 10904 10905
* 117 1
+ 4725 59
= 10907 10908
all 10909
spec 80 5 395
spec 10910 5 10911
spec 10906 6011 10912
subst 10708 10790 10710 10903 10913
subst 10708 10710 8823 10788 10914
refl 10705
law 10916
subst 10707 10700 8823 10915 10917
+ 1 10702
= 10703 10919
refl 10701
law 10921
subst 10920 7449 6011 7514 10922
subst 10704 10705 10664 10918 10923
* 8868 1
+ 55 10904
= 10925 10926
spec 1882 3576 1883
spec 10927 6011 10928
subst 10663 10701 10664 10924 10929
subst 10663 10664 10570 10699 10930
refl 10660
law 10932
subst 10662 10655 10570 10931 10933
+ 1 10657
= 10658 10935
refl 10656
law 10937
subst 10936 7449 6011 7514 10938
subst 10659 10660 10571 10934 10939
* 8869 1
+ 55 10925
= 10941 10942
spec 1882 3577 1883
spec 10943 6011 10944
subst 10566 10656 10571 10940 10945
subst 10566 10571 10425 10654 10946
refl 10563
law 10948
subst 10565 10558 10425 10947 10949
+ 1 10560
= 10561 10951
refl 10559
law 10953
subst 10952 7449 6011 7514 10954
subst 10562 10563 10426 10950 10955
* 8870 1
+ 55 10941
= 10957 10958
spec 1882 3578 1883
spec 10959 6011 10960
subst 10417 10559 10426 10956 10961
subst 10417 10426 10228 10557 10962
refl 10414
law 10964
subst 10416 10409 10228 10963 10965
+ 1 10411
= 10412 10967
refl 10410
law 10969
subst 10968 7449 6011 7514 10970
subst 10413 10414 10229 10966 10971
* 8871 1
+ 55 10957
= 10973 10974
spec 1882 3579 1883
spec 10975 6011 10976
subst 10216 10410 10229 10972 10977
subst 10216 10229 9979 10408 10978
refl 10213
law 10980
subst 10215 10208 9979 10979 10981
+ 1 10210
= 10211 10983
refl 10209
law 10985
subst 10984 7449 6011 7514 10986
subst 10212 10213 9980 10982 10987
* 8872 1
+ 55 10973
= 10989 10990
spec 1882 3580 1883
spec 10991 6011 10992
subst 9963 10209 9980 10988 10993
subst 9963 9980 9678 10207 10994
refl 9960
law 10996
subst 9962 9955 9678 10995 10997
+ 1 9957
= 9958 10999
refl 9956
law 11001
subst 11000 7449 6011 7514 11002
subst 9959 9960 9679 10998 11003
* 8873 1
+ 55 10989
= 11005 11006
spec 1882 7153 1883
spec 11007 6011 11008
subst 9658 9956 9679 11004 11009
subst 9658 9679 9325 9954 11010
refl 9655
law 11012
subst 9657 9650 9325 11011 11013
+ 1 9652
= 9653 11015
refl 9651
law 11017
subst 11016 7449 6011 7514 11018
subst 9654 9655 9326 11014 11019
* 8874 1
+ 55 11005
= 11021 11022
spec 1882 7154 1883
spec 11023 6011 11024
subst 9301 9651 9326 11020 11025
subst 9301 9326 8905 9649 11026
refl 9298
law 11028
subst 9300 9293 8905 11027 11029
+ 1 9295
= 9296 11031
refl 9294
law 11033
subst 11032 7449 6011 7514 11034
subst 9297 9298 8906 11030 11035
* 8875 1
+ 55 11021
= 11037 11038
spec 1882 7155 1883
spec 11039 6011 11040
subst 8877 9294 8906 11036 11041
subst 8877 8906 8863 9292 11042
* 7156 5643
* 8875 8787
= 11045 11037
= 8787 1
= 8787 13
refl 5643
law 11049
subst 11048 222 1490 2006 11050
subst 11047 1600 6011 7628 11051
refl 11044
law 11053
subst 11046 5643 6011 11052 11054
* 1 8787
= 8813 11056
= 8808 1
* 1488 6015
+ 51 17
+ 51 11060
+ 51 11061
+ 51 11062
* 1488 11063
= 11064 1
+ 6015 6015
+ 11063 11063
= 11067 1
+ 3842 6015
+ 51 11069
+ 11062 11063
+ 51 11071
= 11072 250
= 11071 1
+ 3841 6015
+ 51 11075
+ 11061 11063
+ 51 11077
= 11078 250
= 11077 1
+ 1580 6015
+ 51 11081
+ 11060 11063
+ 51 11083
= 11084 250
= 11083 1
+ 17 11063
+ 51 11087
= 11088 250
= 11087 1
+ 17 11062
+ 51 11091
= 11092 250
= 11091 1
+ 17 11061
+ 51 11095
= 11096 250
= 11095 1
+ 17 11060
+ 51 11099
= 11100 250
+ 17 250
+ 51 25
= 11102 11103
spec 4147 51 4148
spec 11104 5 11105
refl 3854
law 11107
subst 11101 3853 3577 11106 11108
spec 11104 1580 11105
subst 11098 3854 3578 11109 11110
refl 3848
law 11112
subst 11097 3847 3578 11111 11113
spec 11104 3841 11105
subst 11094 3848 3579 11114 11115
refl 7386
law 11117
subst 11093 3843 3579 11116 11118
spec 11104 3842 11105
subst 11090 7386 3580 11119 11120
refl 7382
law 11122
subst 11089 7381 3580 11121 11123
+ 11060 1
= 11125 11103
spec 1584 5 1585
spec 11126 6015 11127
subst 11086 7382 7153 11124 11128
refl 11082
law 11130
subst 11085 11081 7153 11129 11131
+ 11061 1
+ 51 11125
= 11133 11134
spec 1584 1580 1585
spec 11135 6015 11136
subst 11080 11082 7154 11132 11137
refl 11076
law 11139
subst 11079 11075 7154 11138 11140
+ 11062 1
+ 51 11133
= 11142 11143
spec 1584 3841 1585
spec 11144 6015 11145
subst 11074 11076 7155 11141 11146
refl 11070
law 11148
subst 11073 11069 7155 11147 11149
+ 11063 1
+ 51 11142
= 11151 11152
spec 1584 3842 1585
spec 11153 6015 11154
subst 11068 11070 7156 11150 11155
+ 7451 7451
* 51 11063
+ 11158 11158
= 11159 1
+ 6015 7451
+ 11063 11158
= 11162 11151
= 11158 1
* 51 11062
+ 1789 11165
= 11166 1
+ 51 11165
= 11168 250
= 11165 1
* 51 11061
+ 1789 11171
= 11172 1
+ 51 11171
= 11174 250
= 11171 1
* 51 11060
+ 1789 11177
= 11178 1
+ 51 11177
= 11180 250
= 11177 1
+ 1789 4081
= 11183 1
+ 51 4081
= 11185 250
refl 4209
law 11187
subst 11186 1826 5 4180 11188
= 11183 4203
refl 4206
law 11191
subst 11190 1789 51 1812 11192
subst 11184 4209 1580 11189 11193
spec 1824 5 1831
subst 11182 4206 1580 11194 11195
refl 7480
law 11197
subst 11181 4104 1580 11196 11198
+ 1 11177
= 11178 11200
refl 7477
law 11202
subst 11201 1789 51 1812 11203
subst 11179 7480 3841 11199 11204
spec 1824 1580 1831
subst 11176 7477 3841 11205 11206
refl 7473
law 11208
subst 11175 7469 3841 11207 11209
+ 1 11171
= 11172 11211
refl 7470
law 11213
subst 11212 1789 51 1812 11214
subst 11173 7473 3842 11210 11215
spec 1824 3841 1831
subst 11170 7470 3842 11216 11217
refl 7464
law 11219
subst 11169 7460 3842 11218 11220
+ 1 11165
= 11166 11222
refl 7461
law 11224
subst 11223 1789 51 1812 11225
subst 11167 7464 6015 11221 11226
spec 1824 3842 1831
subst 11164 7461 6015 11227 11228
refl 11161
law 11230
subst 11163 7451 6015 11229 11231
+ 1 11158
= 11159 11233
refl 11157
law 11235
subst 11234 7451 6015 11229 11236
subst 11160 11161 11066 11232 11237
spec 1878 6015 1884
subst 11065 11157 11066 11238 11239
subst 11065 11066 7156 11156 11240
* 1488 8787
* 1488 8807
= 11243 1876
= 8807 1
+ 1490 17
= 11246 1
+ 1489 17
+ 51 11248
= 11249 250
= 11248 1
+ 1488 17
+ 51 11252
= 11253 250
spec 1579 5 1586
refl 7616
law 11256
subst 11254 7615 3841 11255 11257
spec 1593 5 1594
subst 11251 7616 3842 11258 11259
refl 7612
law 11261
subst 11250 7611 3842 11260 11262
spec 1602 5 1603
subst 11247 7612 6015 11263 11264
= 8807 42
refl 8787
law 11267
subst 11266 222 1490 2006 11268
subst 11245 7607 6015 11265 11269
refl 11242
law 11271
subst 11244 8787 6015 11270 11272
* 1 8807
= 8808 11274
refl 8799
law 11276
subst 11275 199 1488 1996 11277
subst 11058 11242 11059 11273 11278
subst 11058 11059 7156 11241 11279
refl 8805
law 11281
subst 11057 8799 7156 11280 11282
subst 8865 11044 8866 11055 11283
subst 8865 8866 8863 11043 11284
subst 8864 8805 8863 11285 11282
+ 1 10729
+ 1 11287
+ 1 11288
+ 1 11289
+ 1 11290
+ 1 11291
+ 51 11292
+ 51 11293
+ 51 11294
+ 51 11295
+ 51 11296
+ 51 11297
+ 51 11298
+ 51 11299
+ 51 11300
+ 51 11301
+ 51 11302
+ 51 11303
+ 51 11304
+ 51 11305
+ 51 11306
+ 51 11307
+ 51 11308
+ 51 11309
+ 51 11310
+ 51 11311
+ 51 11312
+ 51 11313
+ 51 11314
+ 51 11315
+ 51 11316
+ 51 11317
+ 51 11318
+ 51 11319
+ 51 11320
+ 51 11321
+ 51 11322
+ 51 11323
+ 1 4118
+ 11324 11325
+ 802 8910
+ 5 11327
+ 5 11328
+ 5 11329
+ 5 11330
+ 5 11331
+ 5 11332
+ 51 11333
+ 51 11334
+ 51 11335
+ 51 11336
+ 51 11337
+ 51 11338
+ 51 11339
+ 51 11340
+ 51 11341
+ 51 11342
+ 51 11343
+ 51 11344
+ 51 11345
+ 51 11346
+ 51 11347
+ 51 11348
+ 51 11349
+ 51 11350
+ 51 11351
+ 51 11352
+ 51 11353
+ 51 11354
+ 51 11355
+ 51 11356
+ 51 11357
+ 51 11358
+ 51 11359
+ 51 11360
+ 51 11361
+ 51 11362
+ 51 11363
+ 51 11364
+ 802 8867
+ 5 11366
+ 5 11367
+ 11365 11368
= 11369 1
+ 11323 11325
+ 51 11371
+ 11364 11368
+ 51 11373
= 11374 250
= 11373 1
+ 11322 11325
+ 51 11377
+ 11363 11368
+ 51 11379
= 11380 250
= 11379 1
+ 11321 11325
+ 51 11383
+ 11362 11368
+ 51 11385
= 11386 250
= 11385 1
+ 11320 11325
+ 51 11389
+ 11361 11368
+ 51 11391
= 11392 250
= 11391 1
+ 11319 11325
+ 51 11395
+ 11360 11368
+ 51 11397
= 11398 250
= 11397 1
+ 11318 11325
+ 51 11401
+ 11359 11368
+ 51 11403
= 11404 250
= 11403 1
+ 11317 11325
+ 51 11407
+ 11358 11368
+ 51 11409
= 11410 250
= 11409 1
+ 11316 11325
+ 51 11413
+ 11357 11368
+ 51 11415
= 11416 250
= 11415 1
+ 11315 11325
+ 51 11419
+ 11356 11368
+ 51 11421
= 11422 250
= 11421 1
+ 11314 11325
+ 51 11425
+ 11355 11368
+ 51 11427
= 11428 250
= 11427 1
+ 11313 11325
+ 51 11431
+ 11354 11368
+ 51 11433
= 11434 250
= 11433 1
+ 11312 11325
+ 51 11437
+ 11353 11368
+ 51 11439
= 11440 250
= 11439 1
+ 11311 11325
+ 51 11443
+ 11352 11368
+ 51 11445
= 11446 250
= 11445 1
+ 11310 11325
+ 51 11449
+ 11351 11368
+ 51 11451
= 11452 250
= 11451 1
+ 11309 11325
+ 51 11455
+ 11350 11368
+ 51 11457
= 11458 250
= 11457 1
+ 11308 11325
+ 51 11461
+ 11349 11368
+ 51 11463
= 11464 250
= 11463 1
+ 11307 11325
+ 51 11467
+ 11348 11368
+ 51 11469
= 11470 250
= 11469 1
+ 11306 11325
+ 51 11473
+ 11347 11368
+ 51 11475
= 11476 250
= 11475 1
+ 11305 11325
+ 51 11479
+ 11346 11368
+ 51 11481
= 11482 250
= 11481 1
+ 11304 11325
+ 51 11485
+ 11345 11368
+ 51 11487
= 11488 250
= 11487 1
+ 11303 11325
+ 51 11491
+ 11344 11368
+ 51 11493
= 11494 250
= 11493 1
+ 11302 11325
+ 51 11497
+ 11343 11368
+ 51 11499
= 11500 250
= 11499 1
+ 11301 11325
+ 51 11503
+ 11342 11368
+ 51 11505
= 11506 250
= 11505 1
+ 11300 11325
+ 51 11509
+ 11341 11368
+ 51 11511
= 11512 250
= 11511 1
+ 11299 11325
+ 51 11515
+ 11340 11368
+ 51 11517
= 11518 250
= 11517 1
+ 11298 11325
+ 51 11521
+ 11339 11368
+ 51 11523
= 11524 250
= 11523 1
+ 11297 11325
+ 51 11527
+ 11338 11368
+ 51 11529
= 11530 250
= 11529 1
+ 11296 11325
+ 51 11533
+ 11337 11368
+ 51 11535
= 11536 250
= 11535 1
+ 11295 11325
+ 51 11539
+ 11336 11368
+ 51 11541
= 11542 250
= 11541 1
+ 11294 11325
+ 51 11545
+ 11335 11368
+ 51 11547
= 11548 250
= 11547 1
+ 11293 11325
+ 51 11551
+ 11334 11368
+ 51 11553
= 11554 250
= 11553 1
+ 11292 11325
+ 51 11557
+ 11333 11368
+ 51 11559
= 11560 250
= 11559 1
+ 11291 11325
+ 1 11563
+ 11332 11368
+ 5 11565
= 11566 8
= 11565 1
+ 11290 11325
+ 1 11569
+ 11331 11368
+ 5 11571
= 11572 8
= 11571 1
+ 11289 11325
+ 1 11575
+ 11330 11368
+ 5 11577
= 11578 8
= 11577 1
+ 11288 11325
+ 1 11581
+ 11329 11368
+ 5 11583
= 11584 8
= 11583 1
+ 11287 11325
+ 1 11587
+ 11328 11368
+ 5 11589
= 11590 8
= 11589 1
+ 10729 11325
+ 1 11593
+ 11327 11368
+ 5 11595
= 11596 8
= 11595 1
+ 1 8822
+ 1 11599
+ 64 11600
+ 5 8913
+ 5 11602
+ 802 11603
= 11604 1
+ 64 11599
+ 1 11606
+ 802 11602
+ 5 11608
= 11609 8
spec 4247 8822 4255
refl 11607
law 11612
subst 11610 11606 8824 11611 11613
spec 4247 11599 4255
subst 11605 11607 8825 11614 11615
+ 8819 11325
+ 64 11617
+ 8910 11368
+ 802 11619
= 11620 4140
= 11619 1
+ 1 10720
+ 1 11623
+ 5 11624
+ 802 8911
+ 5 11626
+ 5 11627
+ 17 11628
= 11629 1
+ 5 11623
+ 1 11631
+ 17 11627
+ 5 11633
= 11634 8
= 11633 1
+ 1 10721
+ 17 11626
+ 5 11638
= 11639 8
refl 11637
law 11641
subst 11640 10721 8822 10722 11642
spec 32 10720 4262
subst 11636 11637 11599 11643 11644
refl 11632
law 11646
subst 11635 11631 11599 11645 11647
spec 32 11623 4262
subst 11630 11632 11600 11648 11649
+ 6051 11325
+ 5 11651
+ 8909 11368
+ 17 11653
= 11654 25
= 11653 1
+ 5 11288
+ 17 11329
= 11658 1
+ 5 11287
+ 1 11660
+ 17 11328
+ 5 11662
= 11663 8
= 11662 1
+ 1 10730
+ 17 11327
+ 5 11667
= 11668 8
refl 11666
law 11670
subst 11669 10730 10720 10731 11671
spec 32 10729 4262
subst 11665 11666 11623 11672 11673
refl 11661
law 11675
subst 11664 11660 11623 11674 11676
spec 32 11287 4262
subst 11659 11661 11624 11677 11678
+ 3757 11325
+ 5 11680
+ 8908 11368
+ 17 11682
= 11683 25
= 11682 1
+ 1 10738
+ 1 11686
+ 5 11687
+ 802 8909
+ 5 11689
+ 5 11690
+ 17 11691
= 11692 1
+ 5 11686
+ 1 11694
+ 17 11690
+ 5 11696
= 11697 8
= 11696 1
+ 1 10739
+ 17 11689
+ 5 11701
= 11702 8
refl 11700
law 11704
subst 11703 10739 10729 10740 11705
spec 32 10738 4262
subst 11699 11700 11287 11706 11707
refl 11695
law 11709
subst 11698 11694 11287 11708 11710
spec 32 11686 4262
subst 11693 11695 11288 11711 11712
+ 3756 11325
+ 5 11714
+ 8907 11368
+ 17 11716
= 11717 25
= 11716 1
+ 1 10709
+ 1 11720
+ 5 11721
+ 5 10711
+ 5 11723
+ 17 11724
= 11725 1
+ 5 11720
+ 1 11727
+ 17 11723
+ 5 11729
= 11730 8
= 11729 1
+ 1 10741
+ 5 10743
= 11734 8
refl 11733
law 11736
subst 11735 10741 10738 10746 11737
spec 32 10709 4262
subst 11732 11733 11686 11738 11739
refl 11728
law 11741
subst 11731 11727 11686 11740 11742
spec 32 11720 4262
subst 11726 11728 11687 11743 11744
+ 3576 11325
+ 5 11746
+ 8867 11368
+ 17 11748
= 11749 25
= 11748 1
+ 1 10798
+ 1 11752
+ 5 11753
+ 802 8907
+ 5 11755
+ 5 11756
+ 17 11757
= 11758 1
+ 5 11752
+ 1 11760
+ 17 11756
+ 5 11762
= 11763 8
= 11762 1
+ 1 10799
+ 17 11755
+ 5 11767
= 11768 8
refl 11766
law 11770
subst 11769 10799 10709 10800 11771
spec 32 10798 4262
subst 11765 11766 11720 11772 11773
refl 11761
law 11775
subst 11764 11760 11720 11774 11776
spec 32 11752 4262
subst 11759 11761 11721 11777 11778
+ 5 11325
+ 5 11780
+ 17 11368
+ 17 11782
= 11783 25
= 11782 1
+ 5 4118
+ 1 11786
+ 17 11367
+ 5 11788
= 11789 8
= 11788 1
+ 1 10812
+ 17 11366
+ 5 11793
= 11794 8
refl 11792
law 11796
subst 11795 10812 10798 10813 11797
spec 32 4117 4262
subst 11791 11792 11752 11798 11799
refl 11787
law 11801
subst 11790 11786 11752 11800 11802
spec 32 4118 4262
subst 11785 11787 11753 11803 11804
refl 11781
law 11806
subst 11784 11780 11753 11805 11807
spec 10752 11325 10756
subst 11751 11781 11754 11808 11809
subst 11751 11754 11721 11779 11810
refl 11747
law 11812
subst 11750 11746 11721 11811 11813
spec 10765 11325 10766
subst 11719 11747 11722 11814 11815
subst 11719 11722 11687 11745 11816
refl 11715
law 11818
subst 11718 11714 11687 11817 11819
spec 10775 11325 10776
subst 11685 11715 11688 11820 11821
subst 11685 11688 11288 11713 11822
refl 11681
law 11824
subst 11684 11680 11288 11823 11825
+ 8909 1
+ 17 10773
= 11827 11828
spec 10754 3757 10755
spec 11829 11325 11830
subst 11656 11681 11657 11826 11831
subst 11656 11657 11624 11679 11832
refl 11652
law 11834
subst 11655 11651 11624 11833 11835
+ 8910 1
+ 17 11827
= 11837 11838
spec 10754 6051 10755
spec 11839 11325 11840
subst 11622 11652 11625 11836 11841
subst 11622 11625 11600 11650 11842
refl 11618
law 11844
subst 11621 11617 11600 11843 11845
+ 11327 1
+ 802 11837
= 11847 11848
spec 4272 8819 4273
spec 11849 11325 11850
subst 11598 11618 11601 11846 11851
subst 11598 11601 8825 11616 11852
refl 11594
law 11854
subst 11597 11593 8825 11853 11855
+ 11328 1
+ 5 11847
= 11857 11858
spec 22 10729 3609
spec 11859 11325 11860
subst 11592 11594 8826 11856 11861
refl 11588
law 11863
subst 11591 11587 8826 11862 11864
+ 11329 1
+ 5 11857
= 11866 11867
spec 22 11287 3609
spec 11868 11325 11869
subst 11586 11588 8827 11865 11870
refl 11582
law 11872
subst 11585 11581 8827 11871 11873
+ 11330 1
+ 5 11866
= 11875 11876
spec 22 11288 3609
spec 11877 11325 11878
subst 11580 11582 8828 11874 11879
refl 11576
law 11881
subst 11579 11575 8828 11880 11882
+ 11331 1
+ 5 11875
= 11884 11885
spec 22 11289 3609
spec 11886 11325 11887
subst 11574 11576 8829 11883 11888
refl 11570
law 11890
subst 11573 11569 8829 11889 11891
+ 11332 1
+ 5 11884
= 11893 11894
spec 22 11290 3609
spec 11895 11325 11896
subst 11568 11570 8830 11892 11897
refl 11564
law 11899
subst 11567 11563 8830 11898 11900
+ 11333 1
+ 5 11893
= 11902 11903
spec 22 11291 3609
spec 11904 11325 11905
subst 11562 11564 8831 11901 11906
refl 11558
law 11908
subst 11561 11557 8831 11907 11909
+ 11334 1
+ 51 11902
= 11911 11912
spec 1584 11292 1585
spec 11913 11325 11914
subst 11556 11558 8832 11910 11915
refl 11552
law 11917
subst 11555 11551 8832 11916 11918
+ 11335 1
+ 51 11911
= 11920 11921
spec 1584 11293 1585
spec 11922 11325 11923
subst 11550 11552 8833 11919 11924
refl 11546
law 11926
subst 11549 11545 8833 11925 11927
+ 11336 1
+ 51 11920
= 11929 11930
spec 1584 11294 1585
spec 11931 11325 11932
subst 11544 11546 8834 11928 11933
refl 11540
law 11935
subst 11543 11539 8834 11934 11936
+ 11337 1
+ 51 11929
= 11938 11939
spec 1584 11295 1585
spec 11940 11325 11941
subst 11538 11540 8835 11937 11942
refl 11534
law 11944
subst 11537 11533 8835 11943 11945
+ 11338 1
+ 51 11938
= 11947 11948
spec 1584 11296 1585
spec 11949 11325 11950
subst 11532 11534 8836 11946 11951
refl 11528
law 11953
subst 11531 11527 8836 11952 11954
+ 11339 1
+ 51 11947
= 11956 11957
spec 1584 11297 1585
spec 11958 11325 11959
subst 11526 11528 8837 11955 11960
refl 11522
law 11962
subst 11525 11521 8837 11961 11963
+ 11340 1
+ 51 11956
= 11965 11966
spec 1584 11298 1585
spec 11967 11325 11968
subst 11520 11522 8838 11964 11969
refl 11516
law 11971
subst 11519 11515 8838 11970 11972
+ 11341 1
+ 51 11965
= 11974 11975
spec 1584 11299 1585
spec 11976 11325 11977
subst 11514 11516 8839 11973 11978
refl 11510
law 11980
subst 11513 11509 8839 11979 11981
+ 11342 1
+ 51 11974
= 11983 11984
spec 1584 11300 1585
spec 11985 11325 11986
subst 11508 11510 8840 11982 11987
refl 11504
law 11989
subst 11507 11503 8840 11988 11990
+ 11343 1
+ 51 11983
= 11992 11993
spec 1584 11301 1585
spec 11994 11325 11995
subst 11502 11504 8841 11991 11996
refl 11498
law 11998
subst 11501 11497 8841 11997 11999
+ 11344 1
+ 51 11992
= 12001 12002
spec 1584 11302 1585
spec 12003 11325 12004
subst 11496 11498 8842 12000 12005
refl 11492
law 12007
subst 11495 11491 8842 12006 12008
+ 11345 1
+ 51 12001
= 12010 12011
spec 1584 11303 1585
spec 12012 11325 12013
subst 11490 11492 8843 12009 12014
refl 11486
law 12016
subst 11489 11485 8843 12015 12017
+ 11346 1
+ 51 12010
= 12019 12020
spec 1584 11304 1585
spec 12021 11325 12022
subst 11484 11486 8844 12018 12023
refl 11480
law 12025
subst 11483 11479 8844 12024 12026
+ 11347 1
+ 51 12019
= 12028 12029
spec 1584 11305 1585
spec 12030 11325 12031
subst 11478 11480 8845 12027 12032
refl 11474
law 12034
subst 11477 11473 8845 12033 12035
+ 11348 1
+ 51 12028
= 12037 12038
spec 1584 11306 1585
spec 12039 11325 12040
subst 11472 11474 8846 12036 12041
refl 11468
law 12043
subst 11471 11467 8846 12042 12044
+ 11349 1
+ 51 12037
= 12046 12047
spec 1584 11307 1585
spec 12048 11325 12049
subst 11466 11468 8847 12045 12050
refl 11462
law 12052
subst 11465 11461 8847 12051 12053
+ 11350 1
+ 51 12046
= 12055 12056
spec 1584 11308 1585
spec 12057 11325 12058
subst 11460 11462 8848 12054 12059
refl 11456
law 12061
subst 11459 11455 8848 12060 12062
+ 11351 1
+ 51 12055
= 12064 12065
spec 1584 11309 1585
spec 12066 11325 12067
subst 11454 11456 8849 12063 12068
refl 11450
law 12070
subst 11453 11449 8849 12069 12071
+ 11352 1
+ 51 12064
= 12073 12074
spec 1584 11310 1585
spec 12075 11325 12076
subst 11448 11450 8850 12072 12077
refl 11444
law 12079
subst 11447 11443 8850 12078 12080
+ 11353 1
+ 51 12073
= 12082 12083
spec 1584 11311 1585
spec 12084 11325 12085
subst 11442 11444 8851 12081 12086
refl 11438
law 12088
subst 11441 11437 8851 12087 12089
+ 11354 1
+ 51 12082
= 12091 12092
spec 1584 11312 1585
spec 12093 11325 12094
subst 11436 11438 8852 12090 12095
refl 11432
law 12097
subst 11435 11431 8852 12096 12098
+ 11355 1
+ 51 12091
= 12100 12101
spec 1584 11313 1585
spec 12102 11325 12103
subst 11430 11432 8853 12099 12104
refl 11426
law 12106
subst 11429 11425 8853 12105 12107
+ 11356 1
+ 51 12100
= 12109 12110
spec 1584 11314 1585
spec 12111 11325 12112
subst 11424 11426 8854 12108 12113
refl 11420
law 12115
subst 11423 11419 8854 12114 12116
+ 11357 1
+ 51 12109
= 12118 12119
spec 1584 11315 1585
spec 12120 11325 12121
subst 11418 11420 8855 12117 12122
refl 11414
law 12124
subst 11417 11413 8855 12123 12125
+ 11358 1
+ 51 12118
= 12127 12128
spec 1584 11316 1585
spec 12129 11325 12130
subst 11412 11414 8856 12126 12131
refl 11408
law 12133
subst 11411 11407 8856 12132 12134
+ 11359 1
+ 51 12127
= 12136 12137
spec 1584 11317 1585
spec 12138 11325 12139
subst 11406 11408 8857 12135 12140
refl 11402
law 12142
subst 11405 11401 8857 12141 12143
+ 11360 1
+ 51 12136
= 12145 12146
spec 1584 11318 1585
spec 12147 11325 12148
subst 11400 11402 8858 12144 12149
refl 11396
law 12151
subst 11399 11395 8858 12150 12152
+ 11361 1
+ 51 12145
= 12154 12155
spec 1584 11319 1585
spec 12156 11325 12157
subst 11394 11396 8859 12153 12158
refl 11390
law 12160
subst 11393 11389 8859 12159 12161
+ 11362 1
+ 51 12154
= 12163 12164
spec 1584 11320 1585
spec 12165 11325 12166
subst 11388 11390 8860 12162 12167
refl 11384
law 12169
subst 11387 11383 8860 12168 12170
+ 11363 1
+ 51 12163
= 12172 12173
spec 1584 11321 1585
spec 12174 11325 12175
subst 11382 11384 8861 12171 12176
refl 11378
law 12178
subst 11381 11377 8861 12177 12179
+ 11364 1
+ 51 12172
= 12181 12182
spec 1584 11322 1585
spec 12183 11325 12184
subst 11376 11378 8862 12180 12185
refl 11372
law 12187
subst 11375 11371 8862 12186 12188
+ 11365 1
+ 51 12181
= 12190 12191
spec 1584 11323 1585
spec 12192 11325 12193
subst 11370 11372 8863 12189 12194
+ 11324 8719
+ 11365 217
= 12197 12190
= 217 1
+ 1 4243
+ 12200 64
+ 5 8867
+ 5 12202
+ 12203 802
= 12204 1
+ 4243 64
+ 1 12206
+ 12202 802
+ 5 12208
= 12209 8
= 12208 1
+ 3576 64
+ 1 12212
+ 8867 802
+ 5 12214
= 12215 8
= 12214 1
+ 5 4172
+ 17 802
+ 17 12219
= 12220 25
refl 12218
law 12222
subst 12221 4172 4123 4175 12223
spec 10752 64 10756
subst 12217 12218 4135 12224 12225
subst 12217 4135 4117 4150 12226
refl 12213
law 12228
subst 12216 12212 4117 12227 12229
+ 12202 1
+ 5 10750
= 12231 12232
spec 22 3576 3609
spec 12233 64 12234
subst 12211 12213 4118 12230 12235
refl 12207
law 12237
subst 12210 12206 4118 12236 12238
+ 12203 1
+ 5 12231
= 12240 12241
spec 22 4243 3609
spec 12242 64 12243
subst 12205 12207 11325 12239 12244
+ 12200 59
+ 12203 69
= 12247 12240
refl 12246
law 12249
subst 12248 59 64 4713 12250
= 217 4717
= 216 1
+ 3576 3562
+ 8867 3576
= 12255 1
+ 1 13
+ 5 12257
+ 5 4114
+ 17 12259
= 12260 1
+ 1 4257
+ 5 4259
= 12263 8
refl 12262
law 12265
subst 12264 4257 4243 4263 12266
spec 32 13 4262
subst 12261 12262 12200 12267 12268
+ 5 3562
+ 5 12270
+ 17 3576
+ 17 12272
= 12273 25
= 12272 1
+ 1 8
+ 5 18
= 12277 8
spec 4173 1 4174
refl 12276
law 12280
subst 12278 8 13 12279 12281
spec 32 1 4262
subst 12275 12276 12257 12282 12283
refl 12271
law 12285
subst 12274 12270 12257 12284 12286
spec 10752 3562 10756
subst 12256 12271 12258 12287 12288
subst 12256 12258 12200 12269 12289
+ 3576 3548
+ 8867 215
= 12292 10750
refl 12291
law 12294
subst 12293 3548 3562 3675 12295
= 216 3679
= 211 1
* 1488 17
= 12299 1
+ 4081 4081
= 12301 1
+ 17 4081
= 12303 25
refl 3657
law 12305
subst 12304 1826 5 4180 12306
= 12301 4203
refl 3654
law 12309
subst 12308 1826 5 4180 12310
subst 12302 3657 3576 12307 12311
spec 1878 5 1884
subst 12300 3654 3576 12312 12313
= 211 4330
refl 215
law 12316
subst 12315 199 1488 1996 12317
subst 12298 3652 3576 12314 12318
refl 8718
law 12320
subst 12297 215 3576 12319 12321
subst 12253 12291 12254 12296 12322
subst 12253 12254 12200 12290 12323
refl 8719
law 12325
subst 12252 8718 12200 12324 12326
subst 12199 12246 12201 12251 12327
subst 12199 12201 11325 12245 12328
refl 12196
law 12330
subst 12198 8719 11325 12329 12331
+ 1 217
= 8817 12333
= 8811 1
+ 51 12200
+ 51 12336
+ 51 12337
+ 51 12338
+ 51 12339
+ 51 12340
+ 51 12341
+ 51 12342
+ 51 12343
+ 51 12344
+ 51 12345
+ 51 12346
+ 51 12347
+ 51 12348
+ 51 12349
+ 51 12350
+ 1 11721
+ 1 12352
+ 51 12353
+ 51 12354
+ 51 12355
+ 51 12356
+ 51 12357
+ 51 12358
+ 51 12359
+ 51 12360
+ 51 12361
+ 51 12362
+ 51 12363
+ 51 12364
+ 51 12365
+ 51 12366
+ 51 12367
+ 51 12368
+ 12351 12369
+ 51 12203
+ 51 12371
+ 51 12372
+ 51 12373
+ 51 12374
+ 51 12375
+ 51 12376
+ 51 12377
+ 51 12378
+ 51 12379
+ 51 12380
+ 51 12381
+ 51 12382
+ 51 12383
+ 51 12384
+ 51 12385
+ 5 11724
+ 5 12387
+ 51 12388
+ 51 12389
+ 51 12390
+ 51 12391
+ 51 12392
+ 51 12393
+ 51 12394
+ 51 12395
+ 51 12396
+ 51 12397
+ 51 12398
+ 51 12399
+ 51 12400
+ 51 12401
+ 51 12402
+ 51 12403
+ 12386 12404
= 12405 1
+ 12350 12369
+ 51 12407
+ 12385 12404
+ 51 12409
= 12410 250
= 12409 1
+ 12349 12369
+ 51 12413
+ 12384 12404
+ 51 12415
= 12416 250
= 12415 1
+ 12348 12369
+ 51 12419
+ 12383 12404
+ 51 12421
= 12422 250
= 12421 1
+ 12347 12369
+ 51 12425
+ 12382 12404
+ 51 12427
= 12428 250
= 12427 1
+ 12346 12369
+ 51 12431
+ 12381 12404
+ 51 12433
= 12434 250
= 12433 1
+ 12345 12369
+ 51 12437
+ 12380 12404
+ 51 12439
= 12440 250
= 12439 1
+ 12344 12369
+ 51 12443
+ 12379 12404
+ 51 12445
= 12446 250
= 12445 1
+ 12343 12369
+ 51 12449
+ 12378 12404
+ 51 12451
= 12452 250
= 12451 1
+ 12342 12369
+ 51 12455
+ 12377 12404
+ 51 12457
= 12458 250
= 12457 1
+ 12341 12369
+ 51 12461
+ 12376 12404
+ 51 12463
= 12464 250
= 12463 1
+ 12340 12369
+ 51 12467
+ 12375 12404
+ 51 12469
= 12470 250
= 12469 1
+ 12339 12369
+ 51 12473
+ 12374 12404
+ 51 12475
= 12476 250
= 12475 1
+ 12338 12369
+ 51 12479
+ 12373 12404
+ 51 12481
= 12482 250
= 12481 1
+ 12337 12369
+ 51 12485
+ 12372 12404
+ 51 12487
= 12488 250
= 12487 1
+ 12336 12369
+ 51 12491
+ 12371 12404
+ 51 12493
= 12494 250
= 12493 1
+ 12200 12369
+ 51 12497
+ 12203 12404
+ 51 12499
= 12500 250
= 12499 1
+ 51 11291
+ 51 12503
+ 51 12504
+ 51 12505
+ 51 12506
+ 51 12507
+ 51 12508
+ 51 12509
+ 51 12510
+ 51 12511
+ 51 12512
+ 51 12513
+ 51 12514
+ 51 12515
+ 51 12516
+ 51 12517
+ 1 12518
+ 51 11332
+ 51 12520
+ 51 12521
+ 51 12522
+ 51 12523
+ 51 12524
+ 51 12525
+ 51 12526
+ 51 12527
+ 51 12528
+ 51 12529
+ 51 12530
+ 51 12531
+ 51 12532
+ 51 12533
+ 51 12534
+ 5 12535
= 12536 1
+ 1 12517
+ 51 12538
+ 5 12534
+ 51 12540
= 12541 250
= 12540 1
+ 1 12516
+ 51 12544
+ 5 12533
+ 51 12546
= 12547 250
= 12546 1
+ 1 12515
+ 51 12550
+ 5 12532
+ 51 12552
= 12553 250
= 12552 1
+ 1 12514
+ 51 12556
+ 5 12531
+ 51 12558
= 12559 250
= 12558 1
+ 1 12513
+ 51 12562
+ 5 12530
+ 51 12564
= 12565 250
= 12564 1
+ 1 12512
+ 51 12568
+ 5 12529
+ 51 12570
= 12571 250
= 12570 1
+ 1 12511
+ 51 12574
+ 5 12528
+ 51 12576
= 12577 250
= 12576 1
+ 1 12510
+ 51 12580
+ 5 12527
+ 51 12582
= 12583 250
= 12582 1
+ 1 12509
+ 51 12586
+ 5 12526
+ 51 12588
= 12589 250
= 12588 1
+ 1 12508
+ 51 12592
+ 5 12525
+ 51 12594
= 12595 250
= 12594 1
+ 1 12507
+ 51 12598
+ 5 12524
+ 51 12600
= 12601 250
= 12600 1
+ 1 12506
+ 51 12604
+ 5 12523
+ 51 12606
= 12607 250
= 12606 1
+ 1 12505
+ 51 12610
+ 5 12522
+ 51 12612
= 12613 250
= 12612 1
+ 1 12504
+ 51 12616
+ 5 12521
+ 51 12618
= 12619 250
= 12618 1
+ 1 12503
+ 51 12622
+ 5 12520
+ 51 12624
= 12625 250
spec 3788 11291 3790
refl 12623
law 12628
subst 12626 12622 11293 12627 12629
spec 3788 12503 3790
subst 12621 12623 11294 12630 12631
refl 12617
law 12633
subst 12620 12616 11294 12632 12634
spec 3788 12504 3790
subst 12615 12617 11295 12635 12636
refl 12611
law 12638
subst 12614 12610 11295 12637 12639
spec 3788 12505 3790
subst 12609 12611 11296 12640 12641
refl 12605
law 12643
subst 12608 12604 11296 12642 12644
spec 3788 12506 3790
subst 12603 12605 11297 12645 12646
refl 12599
law 12648
subst 12602 12598 11297 12647 12649
spec 3788 12507 3790
subst 12597 12599 11298 12650 12651
refl 12593
law 12653
subst 12596 12592 11298 12652 12654
spec 3788 12508 3790
subst 12591 12593 11299 12655 12656
refl 12587
law 12658
subst 12590 12586 11299 12657 12659
spec 3788 12509 3790
subst 12585 12587 11300 12660 12661
refl 12581
law 12663
subst 12584 12580 11300 12662 12664
spec 3788 12510 3790
subst 12579 12581 11301 12665 12666
refl 12575
law 12668
subst 12578 12574 11301 12667 12669
spec 3788 12511 3790
subst 12573 12575 11302 12670 12671
refl 12569
law 12673
subst 12572 12568 11302 12672 12674
spec 3788 12512 3790
subst 12567 12569 11303 12675 12676
refl 12563
law 12678
subst 12566 12562 11303 12677 12679
spec 3788 12513 3790
subst 12561 12563 11304 12680 12681
refl 12557
law 12683
subst 12560 12556 11304 12682 12684
spec 3788 12514 3790
subst 12555 12557 11305 12685 12686
refl 12551
law 12688
subst 12554 12550 11305 12687 12689
spec 3788 12515 3790
subst 12549 12551 11306 12690 12691
refl 12545
law 12693
subst 12548 12544 11306 12692 12694
spec 3788 12516 3790
subst 12543 12545 11307 12695 12696
refl 12539
law 12698
subst 12542 12538 11307 12697 12699
spec 3788 12517 3790
subst 12537 12539 11308 12700 12701
+ 4243 12369
+ 1 12703
+ 12202 12404
+ 5 12705
= 12706 8
= 12705 1
+ 51 11290
+ 51 12709
+ 51 12710
+ 51 12711
+ 51 12712
+ 51 12713
+ 51 12714
+ 51 12715
+ 51 12716
+ 51 12717
+ 51 12718
+ 51 12719
+ 51 12720
+ 51 12721
+ 51 12722
+ 51 12723
+ 1 12724
+ 51 11331
+ 51 12726
+ 51 12727
+ 51 12728
+ 51 12729
+ 51 12730
+ 51 12731
+ 51 12732
+ 51 12733
+ 51 12734
+ 51 12735
+ 51 12736
+ 51 12737
+ 51 12738
+ 51 12739
+ 51 12740
+ 5 12741
= 12742 1
+ 1 12723
+ 51 12744
+ 5 12740
+ 51 12746
= 12747 250
= 12746 1
+ 1 12722
+ 51 12750
+ 5 12739
+ 51 12752
= 12753 250
= 12752 1
+ 1 12721
+ 51 12756
+ 5 12738
+ 51 12758
= 12759 250
= 12758 1
+ 1 12720
+ 51 12762
+ 5 12737
+ 51 12764
= 12765 250
= 12764 1
+ 1 12719
+ 51 12768
+ 5 12736
+ 51 12770
= 12771 250
= 12770 1
+ 1 12718
+ 51 12774
+ 5 12735
+ 51 12776
= 12777 250
= 12776 1
+ 1 12717
+ 51 12780
+ 5 12734
+ 51 12782
= 12783 250
= 12782 1
+ 1 12716
+ 51 12786
+ 5 12733
+ 51 12788
= 12789 250
= 12788 1
+ 1 12715
+ 51 12792
+ 5 12732
+ 51 12794
= 12795 250
= 12794 1
+ 1 12714
+ 51 12798
+ 5 12731
+ 51 12800
= 12801 250
= 12800 1
+ 1 12713
+ 51 12804
+ 5 12730
+ 51 12806
= 12807 250
= 12806 1
+ 1 12712
+ 51 12810
+ 5 12729
+ 51 12812
= 12813 250
= 12812 1
+ 1 12711
+ 51 12816
+ 5 12728
+ 51 12818
= 12819 250
= 12818 1
+ 1 12710
+ 51 12822
+ 5 12727
+ 51 12824
= 12825 250
= 12824 1
+ 1 12709
+ 51 12828
+ 5 12726
+ 51 12830
= 12831 250
spec 3788 11290 3790
refl 12829
law 12834
subst 12832 12828 12503 12833 12835
spec 3788 12709 3790
subst 12827 12829 12504 12836 12837
refl 12823
law 12839
subst 12826 12822 12504 12838 12840
spec 3788 12710 3790
subst 12821 12823 12505 12841 12842
refl 12817
law 12844
subst 12820 12816 12505 12843 12845
spec 3788 12711 3790
subst 12815 12817 12506 12846 12847
refl 12811
law 12849
subst 12814 12810 12506 12848 12850
spec 3788 12712 3790
subst 12809 12811 12507 12851 12852
refl 12805
law 12854
subst 12808 12804 12507 12853 12855
spec 3788 12713 3790
subst 12803 12805 12508 12856 12857
refl 12799
law 12859
subst 12802 12798 12508 12858 12860
spec 3788 12714 3790
subst 12797 12799 12509 12861 12862
refl 12793
law 12864
subst 12796 12792 12509 12863 12865
spec 3788 12715 3790
subst 12791 12793 12510 12866 12867
refl 12787
law 12869
subst 12790 12786 12510 12868 12870
spec 3788 12716 3790
subst 12785 12787 12511 12871 12872
refl 12781
law 12874
subst 12784 12780 12511 12873 12875
spec 3788 12717 3790
subst 12779 12781 12512 12876 12877
refl 12775
law 12879
subst 12778 12774 12512 12878 12880
spec 3788 12718 3790
subst 12773 12775 12513 12881 12882
refl 12769
law 12884
subst 12772 12768 12513 12883 12885
spec 3788 12719 3790
subst 12767 12769 12514 12886 12887
refl 12763
law 12889
subst 12766 12762 12514 12888 12890
spec 3788 12720 3790
subst 12761 12763 12515 12891 12892
refl 12757
law 12894
subst 12760 12756 12515 12893 12895
spec 3788 12721 3790
subst 12755 12757 12516 12896 12897
refl 12751
law 12899
subst 12754 12750 12516 12898 12900
spec 3788 12722 3790
subst 12749 12751 12517 12901 12902
refl 12745
law 12904
subst 12748 12744 12517 12903 12905
spec 3788 12723 3790
subst 12743 12745 12518 12906 12907
+ 3576 12369
+ 1 12909
+ 8867 12404
+ 5 12911
= 12912 8
= 12911 1
+ 1 11687
+ 1 12915
+ 51 12916
+ 51 12917
+ 51 12918
+ 51 12919
+ 51 12920
+ 51 12921
+ 51 12922
+ 51 12923
+ 51 12924
+ 51 12925
+ 51 12926
+ 51 12927
+ 51 12928
+ 51 12929
+ 51 12930
+ 51 12931
+ 5 12932
+ 5 11691
+ 5 12934
+ 51 12935
+ 51 12936
+ 51 12937
+ 51 12938
+ 51 12939
+ 51 12940
+ 51 12941
+ 51 12942
+ 51 12943
+ 51 12944
+ 51 12945
+ 51 12946
+ 51 12947
+ 51 12948
+ 51 12949
+ 51 12950
+ 17 12951
= 12952 1
+ 5 12931
+ 51 12954
+ 17 12950
+ 51 12956
= 12957 250
= 12956 1
+ 5 12930
+ 51 12960
+ 17 12949
+ 51 12962
= 12963 250
= 12962 1
+ 5 12929
+ 51 12966
+ 17 12948
+ 51 12968
= 12969 250
= 12968 1
+ 5 12928
+ 51 12972
+ 17 12947
+ 51 12974
= 12975 250
= 12974 1
+ 5 12927
+ 51 12978
+ 17 12946
+ 51 12980
= 12981 250
= 12980 1
+ 5 12926
+ 51 12984
+ 17 12945
+ 51 12986
= 12987 250
= 12986 1
+ 5 12925
+ 51 12990
+ 17 12944
+ 51 12992
= 12993 250
= 12992 1
+ 5 12924
+ 51 12996
+ 17 12943
+ 51 12998
= 12999 250
= 12998 1
+ 5 12923
+ 51 13002
+ 17 12942
+ 51 13004
= 13005 250
= 13004 1
+ 5 12922
+ 51 13008
+ 17 12941
+ 51 13010
= 13011 250
= 13010 1
+ 5 12921
+ 51 13014
+ 17 12940
+ 51 13016
= 13017 250
= 13016 1
+ 5 12920
+ 51 13020
+ 17 12939
+ 51 13022
= 13023 250
= 13022 1
+ 5 12919
+ 51 13026
+ 17 12938
+ 51 13028
= 13029 250
= 13028 1
+ 5 12918
+ 51 13032
+ 17 12937
+ 51 13034
= 13035 250
= 13034 1
+ 5 12917
+ 51 13038
+ 17 12936
+ 51 13040
= 13041 250
= 13040 1
+ 5 12916
+ 51 13044
+ 17 12935
+ 51 13046
= 13047 250
= 13046 1
+ 5 12915
+ 1 13050
+ 17 12934
+ 5 13052
= 13053 8
= 13052 1
+ 1 11688
+ 5 11692
= 13057 8
refl 13056
law 13059
subst 13058 11688 11288 11713 13060
spec 32 11687 4262
subst 13055 13056 11289 13061 13062
refl 13051
law 13064
subst 13054 13050 11289 13063 13065
spec 32 12915 4262
subst 13049 13051 11290 13066 13067
refl 13045
law 13069
subst 13048 13044 11290 13068 13070
spec 11104 12916 11105
subst 13043 13045 12709 13071 13072
refl 13039
law 13074
subst 13042 13038 12709 13073 13075
spec 11104 12917 11105
subst 13037 13039 12710 13076 13077
refl 13033
law 13079
subst 13036 13032 12710 13078 13080
spec 11104 12918 11105
subst 13031 13033 12711 13081 13082
refl 13027
law 13084
subst 13030 13026 12711 13083 13085
spec 11104 12919 11105
subst 13025 13027 12712 13086 13087
refl 13021
law 13089
subst 13024 13020 12712 13088 13090
spec 11104 12920 11105
subst 13019 13021 12713 13091 13092
refl 13015
law 13094
subst 13018 13014 12713 13093 13095
spec 11104 12921 11105
subst 13013 13015 12714 13096 13097
refl 13009
law 13099
subst 13012 13008 12714 13098 13100
spec 11104 12922 11105
subst 13007 13009 12715 13101 13102
refl 13003
law 13104
subst 13006 13002 12715 13103 13105
spec 11104 12923 11105
subst 13001 13003 12716 13106 13107
refl 12997
law 13109
subst 13000 12996 12716 13108 13110
spec 11104 12924 11105
subst 12995 12997 12717 13111 13112
refl 12991
law 13114
subst 12994 12990 12717 13113 13115
spec 11104 12925 11105
subst 12989 12991 12718 13116 13117
refl 12985
law 13119
subst 12988 12984 12718 13118 13120
spec 11104 12926 11105
subst 12983 12985 12719 13121 13122
refl 12979
law 13124
subst 12982 12978 12719 13123 13125
spec 11104 12927 11105
subst 12977 12979 12720 13126 13127
refl 12973
law 13129
subst 12976 12972 12720 13128 13130
spec 11104 12928 11105
subst 12971 12973 12721 13131 13132
refl 12967
law 13134
subst 12970 12966 12721 13133 13135
spec 11104 12929 11105
subst 12965 12967 12722 13136 13137
refl 12961
law 13139
subst 12964 12960 12722 13138 13140
spec 11104 12930 11105
subst 12959 12961 12723 13141 13142
refl 12955
law 13144
subst 12958 12954 12723 13143 13145
spec 11104 12931 11105
subst 12953 12955 12724 13146 13147
+ 5 12369
+ 5 13149
+ 17 12404
+ 17 13151
= 13152 25
= 13151 1
+ 5 12368
+ 51 13155
+ 17 12403
+ 51 13157
= 13158 250
= 13157 1
+ 5 12367
+ 51 13161
+ 17 12402
+ 51 13163
= 13164 250
= 13163 1
+ 5 12366
+ 51 13167
+ 17 12401
+ 51 13169
= 13170 250
= 13169 1
+ 5 12365
+ 51 13173
+ 17 12400
+ 51 13175
= 13176 250
= 13175 1
+ 5 12364
+ 51 13179
+ 17 12399
+ 51 13181
= 13182 250
= 13181 1
+ 5 12363
+ 51 13185
+ 17 12398
+ 51 13187
= 13188 250
= 13187 1
+ 5 12362
+ 51 13191
+ 17 12397
+ 51 13193
= 13194 250
= 13193 1
+ 5 12361
+ 51 13197
+ 17 12396
+ 51 13199
= 13200 250
= 13199 1
+ 5 12360
+ 51 13203
+ 17 12395
+ 51 13205
= 13206 250
= 13205 1
+ 5 12359
+ 51 13209
+ 17 12394
+ 51 13211
= 13212 250
= 13211 1
+ 5 12358
+ 51 13215
+ 17 12393
+ 51 13217
= 13218 250
= 13217 1
+ 5 12357
+ 51 13221
+ 17 12392
+ 51 13223
= 13224 250
= 13223 1
+ 5 12356
+ 51 13227
+ 17 12391
+ 51 13229
= 13230 250
= 13229 1
+ 5 12355
+ 51 13233
+ 17 12390
+ 51 13235
= 13236 250
= 13235 1
+ 5 12354
+ 51 13239
+ 17 12389
+ 51 13241
= 13242 250
= 13241 1
+ 5 12353
+ 51 13245
+ 17 12388
+ 51 13247
= 13248 250
= 13247 1
+ 5 12352
+ 1 13251
+ 17 12387
+ 5 13253
= 13254 8
= 13253 1
+ 1 11722
+ 5 11725
= 13258 8
refl 13257
law 13260
subst 13259 11722 11687 11745 13261
spec 32 11721 4262
subst 13256 13257 12915 13262 13263
refl 13252
law 13265
subst 13255 13251 12915 13264 13266
spec 32 12352 4262
subst 13250 13252 12916 13267 13268
refl 13246
law 13270
subst 13249 13245 12916 13269 13271
spec 11104 12353 11105
subst 13244 13246 12917 13272 13273
refl 13240
law 13275
subst 13243 13239 12917 13274 13276
spec 11104 12354 11105
subst 13238 13240 12918 13277 13278
refl 13234
law 13280
subst 13237 13233 12918 13279 13281
spec 11104 12355 11105
subst 13232 13234 12919 13282 13283
refl 13228
law 13285
subst 13231 13227 12919 13284 13286
spec 11104 12356 11105
subst 13226 13228 12920 13287 13288
refl 13222
law 13290
subst 13225 13221 12920 13289 13291
spec 11104 12357 11105
subst 13220 13222 12921 13292 13293
refl 13216
law 13295
subst 13219 13215 12921 13294 13296
spec 11104 12358 11105
subst 13214 13216 12922 13297 13298
refl 13210
law 13300
subst 13213 13209 12922 13299 13301
spec 11104 12359 11105
subst 13208 13210 12923 13302 13303
refl 13204
law 13305
subst 13207 13203 12923 13304 13306
spec 11104 12360 11105
subst 13202 13204 12924 13307 13308
refl 13198
law 13310
subst 13201 13197 12924 13309 13311
spec 11104 12361 11105
subst 13196 13198 12925 13312 13313
refl 13192
law 13315
subst 13195 13191 12925 13314 13316
spec 11104 12362 11105
subst 13190 13192 12926 13317 13318
refl 13186
law 13320
subst 13189 13185 12926 13319 13321
spec 11104 12363 11105
subst 13184 13186 12927 13322 13323
refl 13180
law 13325
subst 13183 13179 12927 13324 13326
spec 11104 12364 11105
subst 13178 13180 12928 13327 13328
refl 13174
law 13330
subst 13177 13173 12928 13329 13331
spec 11104 12365 11105
subst 13172 13174 12929 13332 13333
refl 13168
law 13335
subst 13171 13167 12929 13334 13336
spec 11104 12366 11105
subst 13166 13168 12930 13337 13338
refl 13162
law 13340
subst 13165 13161 12930 13339 13341
spec 11104 12367 11105
subst 13160 13162 12931 13342 13343
refl 13156
law 13345
subst 13159 13155 12931 13344 13346
spec 11104 12368 11105
subst 13154 13156 12932 13347 13348
refl 13150
law 13350
subst 13153 13149 12932 13349 13351
spec 10752 12369 10756
subst 12914 13150 12933 13352 13353
subst 12914 12933 12724 13148 13354
refl 12910
law 13356
subst 12913 12909 12724 13355 13357
spec 12233 12369 12234
subst 12708 12910 12725 13358 13359
subst 12708 12725 12518 12908 13360
refl 12704
law 13362
subst 12707 12703 12518 13361 13363
spec 12242 12369 12243
subst 12502 12704 12519 13364 13365
subst 12502 12519 11308 12702 13366
refl 12498
law 13368
subst 12501 12497 11308 13367 13369
+ 12371 1
+ 51 12240
= 13371 13372
spec 1584 12200 1585
spec 13373 12369 13374
subst 12496 12498 11309 13370 13375
refl 12492
law 13377
subst 12495 12491 11309 13376 13378
+ 12372 1
+ 51 13371
= 13380 13381
spec 1584 12336 1585
spec 13382 12369 13383
subst 12490 12492 11310 13379 13384
refl 12486
law 13386
subst 12489 12485 11310 13385 13387
+ 12373 1
+ 51 13380
= 13389 13390
spec 1584 12337 1585
spec 13391 12369 13392
subst 12484 12486 11311 13388 13393
refl 12480
law 13395
subst 12483 12479 11311 13394 13396
+ 12374 1
+ 51 13389
= 13398 13399
spec 1584 12338 1585
spec 13400 12369 13401
subst 12478 12480 11312 13397 13402
refl 12474
law 13404
subst 12477 12473 11312 13403 13405
+ 12375 1
+ 51 13398
= 13407 13408
spec 1584 12339 1585
spec 13409 12369 13410
subst 12472 12474 11313 13406 13411
refl 12468
law 13413
subst 12471 12467 11313 13412 13414
+ 12376 1
+ 51 13407
= 13416 13417
spec 1584 12340 1585
spec 13418 12369 13419
subst 12466 12468 11314 13415 13420
refl 12462
law 13422
subst 12465 12461 11314 13421 13423
+ 12377 1
+ 51 13416
= 13425 13426
spec 1584 12341 1585
spec 13427 12369 13428
subst 12460 12462 11315 13424 13429
refl 12456
law 13431
subst 12459 12455 11315 13430 13432
+ 12378 1
+ 51 13425
= 13434 13435
spec 1584 12342 1585
spec 13436 12369 13437
subst 12454 12456 11316 13433 13438
refl 12450
law 13440
subst 12453 12449 11316 13439 13441
+ 12379 1
+ 51 13434
= 13443 13444
spec 1584 12343 1585
spec 13445 12369 13446
subst 12448 12450 11317 13442 13447
refl 12444
law 13449
subst 12447 12443 11317 13448 13450
+ 12380 1
+ 51 13443
= 13452 13453
spec 1584 12344 1585
spec 13454 12369 13455
subst 12442 12444 11318 13451 13456
refl 12438
law 13458
subst 12441 12437 11318 13457 13459
+ 12381 1
+ 51 13452
= 13461 13462
spec 1584 12345 1585
spec 13463 12369 13464
subst 12436 12438 11319 13460 13465
refl 12432
law 13467
subst 12435 12431 11319 13466 13468
+ 12382 1
+ 51 13461
= 13470 13471
spec 1584 12346 1585
spec 13472 12369 13473
subst 12430 12432 11320 13469 13474
refl 12426
law 13476
subst 12429 12425 11320 13475 13477
+ 12383 1
+ 51 13470
= 13479 13480
spec 1584 12347 1585
spec 13481 12369 13482
subst 12424 12426 11321 13478 13483
refl 12420
law 13485
subst 12423 12419 11321 13484 13486
+ 12384 1
+ 51 13479
= 13488 13489
spec 1584 12348 1585
spec 13490 12369 13491
subst 12418 12420 11322 13487 13492
refl 12414
law 13494
subst 12417 12413 11322 13493 13495
+ 12385 1
+ 51 13488
= 13497 13498
spec 1584 12349 1585
spec 13499 12369 13500
subst 12412 12414 11323 13496 13501
refl 12408
law 13503
subst 12411 12407 11323 13502 13504
+ 12386 1
+ 51 13497
= 13506 13507
spec 1584 12350 1585
spec 13508 12369 13509
subst 12406 12408 11324 13505 13510
+ 12351 8802
+ 12386 8810
= 13513 13506
= 8810 1
* 6015 6011
* 11063 6015
= 13517 1
+ 51 12352
+ 51 13519
+ 51 13520
+ 51 13521
+ 51 13522
+ 51 13523
+ 51 13524
+ 51 13525
+ 51 13526
+ 51 13527
+ 51 13528
+ 51 13529
+ 6011 13530
+ 51 12387
+ 51 13532
+ 51 13533
+ 51 13534
+ 51 13535
+ 51 13536
+ 51 13537
+ 51 13538
+ 51 13539
+ 51 13540
+ 51 13541
+ 51 13542
+ 6015 13543
= 13544 1
+ 3839 13530
+ 51 13546
+ 3842 13543
+ 51 13548
= 13549 250
= 13548 1
+ 1578 13530
+ 51 13552
+ 3841 13543
+ 51 13554
= 13555 250
= 13554 1
+ 250 13530
+ 51 13558
+ 1580 13543
+ 51 13560
= 13561 250
= 13560 1
+ 1 13530
+ 51 13564
+ 5 13543
+ 51 13566
= 13567 250
= 13566 1
+ 1 13529
+ 51 13570
+ 5 13542
+ 51 13572
= 13573 250
= 13572 1
+ 1 13528
+ 51 13576
+ 5 13541
+ 51 13578
= 13579 250
= 13578 1
+ 1 13527
+ 51 13582
+ 5 13540
+ 51 13584
= 13585 250
= 13584 1
+ 1 13526
+ 51 13588
+ 5 13539
+ 51 13590
= 13591 250
= 13590 1
+ 1 13525
+ 51 13594
+ 5 13538
+ 51 13596
= 13597 250
= 13596 1
+ 1 13524
+ 51 13600
+ 5 13537
+ 51 13602
= 13603 250
= 13602 1
+ 1 13523
+ 51 13606
+ 5 13536
+ 51 13608
= 13609 250
= 13608 1
+ 1 13522
+ 51 13612
+ 5 13535
+ 51 13614
= 13615 250
= 13614 1
+ 1 13521
+ 51 13618
+ 5 13534
+ 51 13620
= 13621 250
= 13620 1
+ 1 13520
+ 51 13624
+ 5 13533
+ 51 13626
= 13627 250
= 13626 1
+ 1 13519
+ 51 13630
+ 5 13532
+ 51 13632
= 13633 250
spec 3788 12352 3790
refl 13631
law 13636
subst 13634 13630 12354 13635 13637
spec 3788 13519 3790
subst 13629 13631 12355 13638 13639
refl 13625
law 13641
subst 13628 13624 12355 13640 13642
spec 3788 13520 3790
subst 13623 13625 12356 13643 13644
refl 13619
law 13646
subst 13622 13618 12356 13645 13647
spec 3788 13521 3790
subst 13617 13619 12357 13648 13649
refl 13613
law 13651
subst 13616 13612 12357 13650 13652
spec 3788 13522 3790
subst 13611 13613 12358 13653 13654
refl 13607
law 13656
subst 13610 13606 12358 13655 13657
spec 3788 13523 3790
subst 13605 13607 12359 13658 13659
refl 13601
law 13661
subst 13604 13600 12359 13660 13662
spec 3788 13524 3790
subst 13599 13601 12360 13663 13664
refl 13595
law 13666
subst 13598 13594 12360 13665 13667
spec 3788 13525 3790
subst 13593 13595 12361 13668 13669
refl 13589
law 13671
subst 13592 13588 12361 13670 13672
spec 3788 13526 3790
subst 13587 13589 12362 13673 13674
refl 13583
law 13676
subst 13586 13582 12362 13675 13677
spec 3788 13527 3790
subst 13581 13583 12363 13678 13679
refl 13577
law 13681
subst 13580 13576 12363 13680 13682
spec 3788 13528 3790
subst 13575 13577 12364 13683 13684
refl 13571
law 13686
subst 13574 13570 12364 13685 13687
spec 3788 13529 3790
subst 13569 13571 12365 13688 13689
refl 13565
law 13691
subst 13568 13564 12365 13690 13692
spec 1583 13530 4195
subst 13563 13565 12366 13693 13694
refl 13559
law 13696
subst 13562 13558 12366 13695 13697
spec 6449 13530 6450
subst 13557 13559 12367 13698 13699
refl 13553
law 13701
subst 13556 13552 12367 13700 13702
spec 6458 13530 6459
subst 13551 13553 12368 13703 13704
refl 13547
law 13706
subst 13550 13546 12368 13705 13707
spec 6467 13530 6468
subst 13545 13547 12369 13708 13709
* 3842 6011
+ 7449 13711
* 11062 6015
+ 7451 13713
= 13714 1
+ 6011 13711
+ 6015 13713
= 13717 6465
= 13713 1
+ 51 11721
+ 51 13720
+ 51 13721
+ 51 13722
+ 51 13723
+ 51 13724
+ 51 13725
+ 51 13726
+ 6011 13727
+ 51 11724
+ 51 13729
+ 51 13730
+ 51 13731
+ 51 13732
+ 51 13733
+ 51 13734
+ 51 13735
+ 6015 13736
= 13737 1
+ 3839 13727
+ 51 13739
+ 3842 13736
+ 51 13741
= 13742 250
= 13741 1
+ 1578 13727
+ 51 13745
+ 3841 13736
+ 51 13747
= 13748 250
= 13747 1
+ 250 13727
+ 51 13751
+ 1580 13736
+ 51 13753
= 13754 250
= 13753 1
+ 1 13727
+ 51 13757
+ 5 13736
+ 51 13759
= 13760 250
= 13759 1
+ 1 13726
+ 51 13763
+ 5 13735
+ 51 13765
= 13766 250
= 13765 1
+ 1 13725
+ 51 13769
+ 5 13734
+ 51 13771
= 13772 250
= 13771 1
+ 1 13724
+ 51 13775
+ 5 13733
+ 51 13777
= 13778 250
= 13777 1
+ 1 13723
+ 51 13781
+ 5 13732
+ 51 13783
= 13784 250
= 13783 1
+ 1 13722
+ 51 13787
+ 5 13731
+ 51 13789
= 13790 250
= 13789 1
+ 1 13721
+ 51 13793
+ 5 13730
+ 51 13795
= 13796 250
= 13795 1
+ 1 13720
+ 51 13799
+ 5 13729
+ 51 13801
= 13802 250
spec 3788 11721 3790
refl 13800
law 13805
subst 13803 13799 13519 13804 13806
spec 3788 13720 3790
subst 13798 13800 13520 13807 13808
refl 13794
law 13810
subst 13797 13793 13520 13809 13811
spec 3788 13721 3790
subst 13792 13794 13521 13812 13813
refl 13788
law 13815
subst 13791 13787 13521 13814 13816
spec 3788 13722 3790
subst 13786 13788 13522 13817 13818
refl 13782
law 13820
subst 13785 13781 13522 13819 13821
spec 3788 13723 3790
subst 13780 13782 13523 13822 13823
refl 13776
law 13825
subst 13779 13775 13523 13824 13826
spec 3788 13724 3790
subst 13774 13776 13524 13827 13828
refl 13770
law 13830
subst 13773 13769 13524 13829 13831
spec 3788 13725 3790
subst 13768 13770 13525 13832 13833
refl 13764
law 13835
subst 13767 13763 13525 13834 13836
spec 3788 13726 3790
subst 13762 13764 13526 13837 13838
refl 13758
law 13840
subst 13761 13757 13526 13839 13841
spec 1583 13727 4195
subst 13756 13758 13527 13842 13843
refl 13752
law 13845
subst 13755 13751 13527 13844 13846
spec 6449 13727 6450
subst 13750 13752 13528 13847 13848
refl 13746
law 13850
subst 13749 13745 13528 13849 13851
spec 6458 13727 6459
subst 13744 13746 13529 13852 13853
refl 13740
law 13855
subst 13743 13739 13529 13854 13856
spec 6467 13727 6468
subst 13738 13740 13530 13857 13858
* 3841 6011
+ 7449 13860
* 11061 6015
+ 7451 13862
= 13863 1
+ 6011 13860
+ 6015 13862
= 13866 6465
= 13862 1
+ 51 11720
+ 51 13869
+ 51 13870
+ 51 13871
+ 6011 13872
+ 51 11723
+ 51 13874
+ 51 13875
+ 51 13876
+ 6015 13877
= 13878 1
+ 3839 13872
+ 51 13880
+ 3842 13877
+ 51 13882
= 13883 250
= 13882 1
+ 1578 13872
+ 51 13886
+ 3841 13877
+ 51 13888
= 13889 250
= 13888 1
+ 250 13872
+ 51 13892
+ 1580 13877
+ 51 13894
= 13895 250
= 13894 1
+ 1 13872
+ 51 13898
+ 5 13877
+ 51 13900
= 13901 250
= 13900 1
+ 1 13871
+ 51 13904
+ 5 13876
+ 51 13906
= 13907 250
= 13906 1
+ 1 13870
+ 51 13910
+ 5 13875
+ 51 13912
= 13913 250
= 13912 1
+ 1 13869
+ 51 13916
+ 5 13874
+ 51 13918
= 13919 250
spec 3788 11720 3790
refl 13917
law 13922
subst 13920 13916 13720 13921 13923
spec 3788 13869 3790
subst 13915 13917 13721 13924 13925
refl 13911
law 13927
subst 13914 13910 13721 13926 13928
spec 3788 13870 3790
subst 13909 13911 13722 13929 13930
refl 13905
law 13932
subst 13908 13904 13722 13931 13933
spec 3788 13871 3790
subst 13903 13905 13723 13934 13935
refl 13899
law 13937
subst 13902 13898 13723 13936 13938
spec 1583 13872 4195
subst 13897 13899 13724 13939 13940
refl 13893
law 13942
subst 13896 13892 13724 13941 13943
spec 6449 13872 6450
subst 13891 13893 13725 13944 13945
refl 13887
law 13947
subst 13890 13886 13725 13946 13948
spec 6458 13872 6459
subst 13885 13887 13726 13949 13950
refl 13881
law 13952
subst 13884 13880 13726 13951 13953
spec 6467 13872 6468
subst 13879 13881 13727 13954 13955
* 1580 6011
+ 7449 13957
* 11060 6015
+ 7451 13959
= 13960 1
+ 6011 13957
+ 6015 13959
= 13963 6465
= 13959 1
+ 6011 10709
+ 6015 10711
= 13967 1
+ 3839 10709
+ 51 13969
+ 3842 10711
+ 51 13971
= 13972 250
= 13971 1
+ 1578 10709
+ 51 13975
+ 3841 10711
+ 51 13977
= 13978 250
= 13977 1
+ 250 10709
+ 51 13981
+ 1580 10711
+ 51 13983
= 13984 250
spec 1583 10709 4195
refl 13982
law 13987
subst 13985 13981 13869 13986 13988
spec 6449 10709 6450
subst 13980 13982 13870 13989 13990
refl 13976
law 13992
subst 13979 13975 13870 13991 13993
spec 6458 10709 6459
subst 13974 13976 13871 13994 13995
refl 13970
law 13997
subst 13973 13969 13871 13996 13998
spec 6467 10709 6468
subst 13968 13970 13872 13999 14000
+ 7449 10789
+ 7451 10791
= 14003 1
+ 6011 10789
+ 6015 10791
= 14006 6465
refl 14005
law 14008
subst 14007 10789 10709 10894 14009
= 14003 10898
refl 14002
law 14012
subst 14011 7449 6011 7514 14013
subst 14004 14005 13966 14010 14014
* 11060 1
+ 55 70
= 14016 14017
spec 1882 5 1883
spec 14018 6011 14019
subst 13965 14002 13966 14015 14020
subst 13965 13966 13872 14001 14021
refl 13962
law 14023
subst 13964 13957 13872 14022 14024
+ 1 13959
= 13960 14026
refl 13958
law 14028
subst 14027 7449 6011 7514 14029
subst 13961 13962 13873 14025 14030
* 11061 1
+ 55 14016
= 14032 14033
spec 1882 1580 1883
spec 14034 6011 14035
subst 13868 13958 13873 14031 14036
subst 13868 13873 13727 13956 14037
refl 13865
law 14039
subst 13867 13860 13727 14038 14040
+ 1 13862
= 13863 14042
refl 13861
law 14044
subst 14043 7449 6011 7514 14045
subst 13864 13865 13728 14041 14046
* 11062 1
+ 55 14032
= 14048 14049
spec 1882 3841 1883
spec 14050 6011 14051
subst 13719 13861 13728 14047 14052
subst 13719 13728 13530 13859 14053
refl 13716
law 14055
subst 13718 13711 13530 14054 14056
+ 1 13713
= 13714 14058
refl 13712
law 14060
subst 14059 7449 6011 7514 14061
subst 13715 13716 13531 14057 14062
* 11063 1
+ 55 14048
= 14064 14065
spec 1882 3842 1883
spec 14066 6011 14067
subst 13518 13712 13531 14063 14068
subst 13518 13531 12369 13710 14069
* 6015 5643
* 11063 8787
= 14072 14064
refl 14071
law 14074
subst 14073 5643 6011 11052 14075
= 8810 11056
refl 8802
law 14078
subst 14077 8787 6015 11270 14079
subst 13515 14071 13516 14076 14080
subst 13515 13516 12369 14070 14081
refl 13512
law 14083
subst 13514 8802 12369 14082 14084
+ 1 8810
= 8811 14086
= 8809 1
+ 7156 7147
+ 8875 7156
= 14090 1
+ 7155 7147
+ 51 14092
+ 8874 7156
+ 51 14094
= 14095 250
= 14094 1
+ 7154 7147
+ 51 14098
+ 8873 7156
+ 51 14100
= 14101 250
= 14100 1
+ 7153 7147
+ 51 14104
+ 8872 7156
+ 51 14106
= 14107 250
= 14106 1
+ 3580 7147
+ 51 14110
+ 8871 7156
+ 51 14112
= 14113 250
= 14112 1
+ 3579 7147
+ 51 14116
+ 8870 7156
+ 51 14118
= 14119 250
= 14118 1
+ 3578 7147
+ 51 14122
+ 8869 7156
+ 51 14124
= 14125 250
= 14124 1
+ 3577 7147
+ 51 14128
+ 8868 7156
+ 51 14130
= 14131 250
= 14130 1
+ 3576 7147
+ 51 14134
+ 8867 7156
+ 51 14136
= 14137 250
= 14136 1
+ 51 12257
+ 51 14140
+ 51 14141
+ 51 14142
+ 51 14143
+ 51 14144
+ 51 14145
+ 51 14146
+ 5 14147
+ 51 12259
+ 51 14149
+ 51 14150
+ 51 14151
+ 51 14152
+ 51 14153
+ 51 14154
+ 51 14155
+ 17 14156
= 14157 1
+ 5 14146
+ 51 14159
+ 17 14155
+ 51 14161
= 14162 250
= 14161 1
+ 5 14145
+ 51 14165
+ 17 14154
+ 51 14167
= 14168 250
= 14167 1
+ 5 14144
+ 51 14171
+ 17 14153
+ 51 14173
= 14174 250
= 14173 1
+ 5 14143
+ 51 14177
+ 17 14152
+ 51 14179
= 14180 250
= 14179 1
+ 5 14142
+ 51 14183
+ 17 14151
+ 51 14185
= 14186 250
= 14185 1
+ 5 14141
+ 51 14189
+ 17 14150
+ 51 14191
= 14192 250
= 14191 1
+ 5 14140
+ 51 14195
+ 17 14149
+ 51 14197
= 14198 250
= 14197 1
+ 51 12258
+ 51 12260
= 14202 250
refl 14201
law 14204
subst 14203 12258 12200 12269 14205
spec 11104 12257 11105
subst 14200 14201 12336 14206 14207
refl 14196
law 14209
subst 14199 14195 12336 14208 14210
spec 11104 14140 11105
subst 14194 14196 12337 14211 14212
refl 14190
law 14214
subst 14193 14189 12337 14213 14215
spec 11104 14141 11105
subst 14188 14190 12338 14216 14217
refl 14184
law 14219
subst 14187 14183 12338 14218 14220
spec 11104 14142 11105
subst 14182 14184 12339 14221 14222
refl 14178
law 14224
subst 14181 14177 12339 14223 14225
spec 11104 14143 11105
subst 14176 14178 12340 14226 14227
refl 14172
law 14229
subst 14175 14171 12340 14228 14230
spec 11104 14144 11105
subst 14170 14172 12341 14231 14232
refl 14166
law 14234
subst 14169 14165 12341 14233 14235
spec 11104 14145 11105
subst 14164 14166 12342 14236 14237
refl 14160
law 14239
subst 14163 14159 12342 14238 14240
spec 11104 14146 11105
subst 14158 14160 12343 14241 14242
+ 5 7147
+ 5 14244
+ 17 7156
+ 17 14246
= 14247 25
= 14246 1
+ 5 7146
+ 51 14250
+ 17 7155
+ 51 14252
= 14253 250
= 14252 1
+ 5 7145
+ 51 14256
+ 17 7154
+ 51 14258
= 14259 250
= 14258 1
+ 5 7144
+ 51 14262
+ 17 7153
+ 51 14264
= 14265 250
= 14264 1
+ 5 3574
+ 51 14268
+ 17 3580
+ 51 14270
= 14271 250
= 14270 1
+ 5 3573
+ 51 14274
+ 17 3579
+ 51 14276
= 14277 250
= 14276 1
+ 5 3572
+ 51 14280
+ 17 3578
+ 51 14282
= 14283 250
= 14282 1
+ 5 3571
+ 51 14286
+ 17 3577
+ 51 14288
= 14289 250
= 14288 1
+ 51 12270
+ 51 12272
= 14293 250
refl 14292
law 14295
subst 14294 12270 12257 12284 14296
spec 11104 3562 11105
subst 14291 14292 14140 14297 14298
refl 14287
law 14300
subst 14290 14286 14140 14299 14301
spec 11104 3571 11105
subst 14285 14287 14141 14302 14303
refl 14281
law 14305
subst 14284 14280 14141 14304 14306
spec 11104 3572 11105
subst 14279 14281 14142 14307 14308
refl 14275
law 14310
subst 14278 14274 14142 14309 14311
spec 11104 3573 11105
subst 14273 14275 14143 14312 14313
refl 14269
law 14315
subst 14272 14268 14143 14314 14316
spec 11104 3574 11105
subst 14267 14269 14144 14317 14318
refl 14263
law 14320
subst 14266 14262 14144 14319 14321
spec 11104 7144 11105
subst 14261 14263 14145 14322 14323
refl 14257
law 14325
subst 14260 14256 14145 14324 14326
spec 11104 7145 11105
subst 14255 14257 14146 14327 14328
refl 14251
law 14330
subst 14254 14250 14146 14329 14331
spec 11104 7146 11105
subst 14249 14251 14147 14332 14333
refl 14245
law 14335
subst 14248 14244 14147 14334 14336
spec 10752 7147 10756
subst 14139 14245 14148 14337 14338
subst 14139 14148 12343 14243 14339
refl 14135
law 14341
subst 14138 14134 12343 14340 14342
+ 8868 1
+ 51 10750
= 14344 14345
spec 1584 3576 1585
spec 14346 7147 14347
subst 14133 14135 12344 14343 14348
refl 14129
law 14350
subst 14132 14128 12344 14349 14351
+ 8869 1
+ 51 14344
= 14353 14354
spec 1584 3577 1585
spec 14355 7147 14356
subst 14127 14129 12345 14352 14357
refl 14123
law 14359
subst 14126 14122 12345 14358 14360
+ 8870 1
+ 51 14353
= 14362 14363
spec 1584 3578 1585
spec 14364 7147 14365
subst 14121 14123 12346 14361 14366
refl 14117
law 14368
subst 14120 14116 12346 14367 14369
+ 8871 1
+ 51 14362
= 14371 14372
spec 1584 3579 1585
spec 14373 7147 14374
subst 14115 14117 12347 14370 14375
refl 14111
law 14377
subst 14114 14110 12347 14376 14378
+ 8872 1
+ 51 14371
= 14380 14381
spec 1584 3580 1585
spec 14382 7147 14383
subst 14109 14111 12348 14379 14384
refl 14105
law 14386
subst 14108 14104 12348 14385 14387
+ 8873 1
+ 51 14380
= 14389 14390
spec 1584 7153 1585
spec 14391 7147 14392
subst 14103 14105 12349 14388 14393
refl 14099
law 14395
subst 14102 14098 12349 14394 14396
+ 8874 1
+ 51 14389
= 14398 14399
spec 1584 7154 1585
spec 14400 7147 14401
subst 14097 14099 12350 14397 14402
refl 14093
law 14404
subst 14096 14092 12350 14403 14405
+ 8875 1
+ 51 14398
= 14407 14408
spec 1584 7155 1585
spec 14409 7147 14410
subst 14091 14093 12351 14406 14411
+ 7156 8800
+ 8875 8799
= 14414 14407
= 8799 1
* 1488 6011
= 11059 1
+ 6011 6011
= 11066 1
+ 3839 6011
+ 51 14421
= 11070 250
= 11069 1
+ 1578 6011
+ 51 14425
= 11076 250
= 11075 1
+ 250 6011
+ 51 14429
= 11082 250
= 11081 1
spec 1583 6011 4195
subst 14432 7380 7144 7395 14433
refl 14430
law 14435
subst 14431 14429 7144 14434 14436
spec 6449 6011 6450
subst 14428 14430 7145 14437 14438
refl 14426
law 14440
subst 14427 14425 7145 14439 14441
spec 6458 6011 6459
subst 14424 14426 7146 14442 14443
refl 14422
law 14445
subst 14423 14421 7146 14444 14446
spec 6467 6011 6468
subst 14420 14422 7147 14447 14448
+ 7449 7449
= 11157 1
+ 6011 7449
= 11161 6465
refl 14452
law 14454
subst 14453 7449 6011 7514 14455
= 11157 7518
refl 14450
law 14458
subst 14457 7449 6011 7514 14459
subst 14451 14452 14419 14456 14460
spec 1878 6011 1884
subst 14418 14450 14419 14461 14462
subst 14418 14419 7147 14449 14463
* 1488 5643
= 11242 1876
refl 14465
law 14467
subst 14466 5643 6011 11052 14468
= 8799 11056
refl 8800
law 14471
subst 14470 199 1488 1996 14472
subst 14416 14465 14417 14469 14473
subst 14416 14417 7147 14464 14474
refl 14413
law 14476
subst 14415 8800 7147 14475 14477
+ 1 8799
= 8809 14479
refl 8801
law 14481
subst 14480 8799 7156 11280 14482
subst 14088 14413 14089 14478 14483
subst 14088 14089 12351 14412 14484
refl 8803
law 14486
subst 14087 8801 12351 14485 14487
subst 12335 13512 12370 14085 14488
subst 12335 12370 11324 13511 14489
refl 8804
law 14491
subst 12334 8803 11324 14490 14492
subst 8818 12196 11326 12332 14493
subst 8818 11326 8863 12195 14494
subst 8818 8863 8805 11286 14495
mp 8806 8816 14496
intro 14497
subst 8798 5643 17 395 14498
subst 8786 8787 102 395 14499
mp 8777 395 14500
intro 14501
gen 14502
mp 8727 8770 14503
intro 14504
dne 14505
mp 8741 395 14506
intro 14507
gen 14508
mp 8727 8737 14509
intro 14510
dne 14511
mp 8682 8724 14512
mp 8675 8677 14513
intro 14514
dne 14515
intro 14516
intro 14517
gen 14518
gen 14519
mp 230 8671 14520
intro 14521
= 189 187
imp 14523 89
all 14524
imp 14525 89
spec 140 82 395
+ 192 1
= 14528 187
imp 14529 89
all 14530
imp 14531 89
+ 567 1
= 14533 5
imp 14534 89
all 14535
imp 14536 89
imp 14537 5592
imp 571 14538
= 575 17
imp 14540 89
all 14541
imp 14542 89
= 575 5
imp 14544 89
all 14545
imp 14546 89
imp 98 14547
imp 14543 14548
all 14549
s 82
spec 115 14551 395
spec 14550 4651 14552
spec 14539 82 14553
mp 196 14554 395
= 5653 102
imp 14556 89
all 14557
imp 204 89
spec 8765 200 8766
mp 14559 14560 395
= 14533 562
imp 14562 89
all 14563
imp 14564 89
= 5653 310
imp 14566 89
all 14567
imp 14568 89
= 5653 308
imp 14570 89
all 14571
imp 14572 89
= 5472 5
imp 14574 89
all 14575
imp 14576 89
imp 14577 5657
imp 14573 14578
imp 98 5657
imp 5721 14580
all 14581
spec 115 200 395
spec 14582 102 14583
spec 14579 17 14584
imp 5825 89
= 5830 5
imp 14587 89
all 14588
imp 14589 89
imp 14590 89
= 8 308
imp 14592 89
all 14593
imp 14594 89
imp 14591 14595
spec 184 102 395
spec 14596 200 14597
mp 14586 14598 395
mp 14569 14585 14599
mp 5575 14600 395
+ 578 1
= 14602 573
imp 14603 89
all 14604
imp 14605 89
= 5472 310
imp 14607 89
all 14608
imp 14609 89
= 5653 411
imp 14611 89
all 14612
imp 14613 89
+ 411 1
= 14615 5
imp 14616 89
all 14617
imp 14618 89
imp 14619 5657
imp 14614 14620
spec 14582 310 14583
spec 14621 102 14622
imp 5834 89
s 411
+ 14625 1
= 14626 5
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
= 8 411
imp 14632 89
all 14633
imp 14634 89
imp 14631 14635
spec 184 310 395
spec 14636 200 14637
mp 14624 14638 395
mp 14573 14623 14639
mp 14610 14640 395
mp 14569 14585 14641
mp 5575 14642 395
+ 589 1
= 14644 584
imp 14645 89
all 14646
imp 14647 89
* 5 411
* 5 308
+ 14649 14650
+ 14651 583
+ 14652 1
* 14649 308
= 14653 14654
imp 14655 89
all 14656
imp 14657 89
+ 200 17
+ 200 310
* 14660 5
* 14660 308
+ 14661 14662
+ 14663 14650
+ 14664 1
* 14661 308
= 14665 14666
imp 14667 89
all 14668
imp 14669 89
+ 200 5
+ 200 102
* 14660 14672
+ 14673 14661
* 14672 5
+ 14674 14675
+ 14676 1
* 14673 5
= 14677 14678
imp 14679 89
all 14680
imp 14681 89
* 14659 14671
* 14659 5653
+ 14683 14684
* 14671 5653
+ 14685 14686
* 200 19
* 199 4651
+ 14688 14689
+ 14690 82
+ 14687 14691
* 14683 5653
= 14692 14693
* 14672 14659
* 14672 14671
+ 14695 14696
+ 14697 14683
+ 14698 1
* 14695 14671
= 14699 14700
imp 14701 89
spec 14702 14691 395
+ 102 17
+ 14704 5
* 200 14705
* 199 192
+ 14706 14707
+ 14708 187
+ 14698 14709
= 14710 1
+ 17 8912
+ 802 14712
+ 802 14713
+ 802 14714
+ 5 14715
+ 5 14716
+ 5 14717
+ 5 14718
+ 5 14719
+ 5 14720
+ 5 14721
+ 5 14722
+ 5 14723
+ 4330 14724
+ 4330 14725
+ 4330 14726
+ 4753 14727
+ 64 14728
+ 64 14729
+ 64 14730
+ 1 14731
+ 1 14732
+ 1 14733
+ 1 14734
+ 1 14735
+ 1 14736
+ 1 14737
+ 1 14738
+ 1 14739
+ 51 14740
+ 51 14741
+ 51 14742
+ 51 14743
+ 51 14744
+ 51 14745
+ 51 14746
+ 51 14747
+ 51 14748
+ 51 14749
+ 51 14750
+ 51 14751
+ 51 14752
+ 51 14753
+ 51 14754
+ 51 14755
+ 51 14756
+ 51 14757
+ 51 14758
+ 51 14759
+ 51 14760
+ 51 14761
+ 51 14762
+ 51 14763
+ 51 14764
+ 51 14765
+ 51 14766
= 1 14700
= 14700 1
+ 5 11757
+ 51 14770
+ 51 14771
+ 51 14772
+ 51 14773
+ 51 14774
+ 51 14775
+ 51 14776
+ 51 14777
+ 51 14778
* 14779 3839
+ 102 102
+ 102 14781
+ 4248 14782
+ 17 14783
+ 17 14784
+ 17 14785
+ 51 14786
+ 51 14787
+ 51 14788
+ 51 14789
+ 51 14790
+ 51 14791
+ 51 14792
+ 51 14793
+ 51 14794
* 14795 3842
= 14796 1
+ 51 14739
+ 51 14798
+ 51 14799
+ 51 14800
+ 51 14801
+ 51 14802
+ 51 14803
+ 51 14804
+ 51 14805
+ 51 14806
+ 51 14807
+ 51 14808
+ 51 14809
+ 51 14810
+ 51 14811
+ 51 14812
+ 51 14813
+ 51 14814
+ 51 14815
+ 51 14816
+ 51 14817
+ 51 14818
+ 51 14819
+ 51 14820
+ 3839 14821
* 5 4248
+ 102 14782
+ 102 14824
+ 102 14825
+ 102 14826
+ 102 14827
+ 102 14828
+ 4248 14829
+ 4248 14830
+ 4248 14831
+ 17 14832
+ 17 14833
+ 17 14834
+ 17 14835
+ 17 14836
+ 17 14837
+ 17 14838
+ 17 14839
+ 17 14840
+ 812 14841
+ 812 14842
+ 812 14843
+ 14823 14844
+ 802 14845
+ 802 14846
+ 802 14847
+ 5 14848
+ 5 14849
+ 5 14850
+ 5 14851
+ 5 14852
+ 5 14853
+ 5 14854
+ 5 14855
+ 51 14856
+ 51 14857
+ 51 14858
+ 51 14859
+ 51 14860
+ 51 14861
+ 51 14862
+ 51 14863
+ 51 14864
+ 51 14865
+ 51 14866
+ 51 14867
+ 51 14868
+ 51 14869
+ 51 14870
+ 51 14871
+ 51 14872
+ 51 14873
+ 51 14874
+ 51 14875
+ 51 14876
+ 51 14877
+ 51 14878
+ 51 14879
+ 3842 14880
= 14881 1
+ 1578 14821
+ 51 14883
+ 3841 14880
+ 51 14885
= 14886 250
= 14885 1
+ 250 14821
+ 51 14889
+ 1580 14880
+ 51 14891
= 14892 250
= 14891 1
+ 1 14821
+ 51 14895
+ 5 14880
+ 51 14897
= 14898 250
= 14897 1
+ 1 14820
+ 51 14901
+ 5 14879
+ 51 14903
= 14904 250
= 14903 1
+ 1 14819
+ 51 14907
+ 5 14878
+ 51 14909
= 14910 250
= 14909 1
+ 1 14818
+ 51 14913
+ 5 14877
+ 51 14915
= 14916 250
= 14915 1
+ 1 14817
+ 51 14919
+ 5 14876
+ 51 14921
= 14922 250
= 14921 1
+ 1 14816
+ 51 14925
+ 5 14875
+ 51 14927
= 14928 250
= 14927 1
+ 1 14815
+ 51 14931
+ 5 14874
+ 51 14933
= 14934 250
= 14933 1
+ 1 14814
+ 51 14937
+ 5 14873
+ 51 14939
= 14940 250
= 14939 1
+ 1 14813
+ 51 14943
+ 5 14872
+ 51 14945
= 14946 250
= 14945 1
+ 1 14812
+ 51 14949
+ 5 14871
+ 51 14951
= 14952 250
= 14951 1
+ 1 14811
+ 51 14955
+ 5 14870
+ 51 14957
= 14958 250
= 14957 1
+ 1 14810
+ 51 14961
+ 5 14869
+ 51 14963
= 14964 250
= 14963 1
+ 1 14809
+ 51 14967
+ 5 14868
+ 51 14969
= 14970 250
= 14969 1
+ 1 14808
+ 51 14973
+ 5 14867
+ 51 14975
= 14976 250
= 14975 1
+ 1 14807
+ 51 14979
+ 5 14866
+ 51 14981
= 14982 250
= 14981 1
+ 1 14806
+ 51 14985
+ 5 14865
+ 51 14987
= 14988 250
= 14987 1
+ 1 14805
+ 51 14991
+ 5 14864
+ 51 14993
= 14994 250
= 14993 1
+ 1 14804
+ 51 14997
+ 5 14863
+ 51 14999
= 15000 250
= 14999 1
+ 1 14803
+ 51 15003
+ 5 14862
+ 51 15005
= 15006 250
= 15005 1
+ 1 14802
+ 51 15009
+ 5 14861
+ 51 15011
= 15012 250
= 15011 1
+ 1 14801
+ 51 15015
+ 5 14860
+ 51 15017
= 15018 250
= 15017 1
+ 1 14800
+ 51 15021
+ 5 14859
+ 51 15023
= 15024 250
= 15023 1
+ 1 14799
+ 51 15027
+ 5 14858
+ 51 15029
= 15030 250
= 15029 1
+ 1 14798
+ 51 15033
+ 5 14857
+ 51 15035
= 15036 250
spec 3788 14739 3790
refl 15034
law 15039
subst 15037 15033 14741 15038 15040
spec 3788 14798 3790
subst 15032 15034 14742 15041 15042
refl 15028
law 15044
subst 15031 15027 14742 15043 15045
spec 3788 14799 3790
subst 15026 15028 14743 15046 15047
refl 15022
law 15049
subst 15025 15021 14743 15048 15050
spec 3788 14800 3790
subst 15020 15022 14744 15051 15052
refl 15016
law 15054
subst 15019 15015 14744 15053 15055
spec 3788 14801 3790
subst 15014 15016 14745 15056 15057
refl 15010
law 15059
subst 15013 15009 14745 15058 15060
spec 3788 14802 3790
subst 15008 15010 14746 15061 15062
refl 15004
law 15064
subst 15007 15003 14746 15063 15065
spec 3788 14803 3790
subst 15002 15004 14747 15066 15067
refl 14998
law 15069
subst 15001 14997 14747 15068 15070
spec 3788 14804 3790
subst 14996 14998 14748 15071 15072
refl 14992
law 15074
subst 14995 14991 14748 15073 15075
spec 3788 14805 3790
subst 14990 14992 14749 15076 15077
refl 14986
law 15079
subst 14989 14985 14749 15078 15080
spec 3788 14806 3790
subst 14984 14986 14750 15081 15082
refl 14980
law 15084
subst 14983 14979 14750 15083 15085
spec 3788 14807 3790
subst 14978 14980 14751 15086 15087
refl 14974
law 15089
subst 14977 14973 14751 15088 15090
spec 3788 14808 3790
subst 14972 14974 14752 15091 15092
refl 14968
law 15094
subst 14971 14967 14752 15093 15095
spec 3788 14809 3790
subst 14966 14968 14753 15096 15097
refl 14962
law 15099
subst 14965 14961 14753 15098 15100
spec 3788 14810 3790
subst 14960 14962 14754 15101 15102
refl 14956
law 15104
subst 14959 14955 14754 15103 15105
spec 3788 14811 3790
subst 14954 14956 14755 15106 15107
refl 14950
law 15109
subst 14953 14949 14755 15108 15110
spec 3788 14812 3790
subst 14948 14950 14756 15111 15112
refl 14944
law 15114
subst 14947 14943 14756 15113 15115
spec 3788 14813 3790
subst 14942 14944 14757 15116 15117
refl 14938
law 15119
subst 14941 14937 14757 15118 15120
spec 3788 14814 3790
subst 14936 14938 14758 15121 15122
refl 14932
law 15124
subst 14935 14931 14758 15123 15125
spec 3788 14815 3790
subst 14930 14932 14759 15126 15127
refl 14926
law 15129
subst 14929 14925 14759 15128 15130
spec 3788 14816 3790
subst 14924 14926 14760 15131 15132
refl 14920
law 15134
subst 14923 14919 14760 15133 15135
spec 3788 14817 3790
subst 14918 14920 14761 15136 15137
refl 14914
law 15139
subst 14917 14913 14761 15138 15140
spec 3788 14818 3790
subst 14912 14914 14762 15141 15142
refl 14908
law 15144
subst 14911 14907 14762 15143 15145
spec 3788 14819 3790
subst 14906 14908 14763 15146 15147
refl 14902
law 15149
subst 14905 14901 14763 15148 15150
spec 3788 14820 3790
subst 14900 14902 14764 15151 15152
refl 14896
law 15154
subst 14899 14895 14764 15153 15155
spec 1583 14821 4195
subst 14894 14896 14765 15156 15157
refl 14890
law 15159
subst 14893 14889 14765 15158 15160
spec 6449 14821 6450
subst 14888 14890 14766 15161 15162
refl 14884
law 15164
subst 14887 14883 14766 15163 15165
spec 6458 14821 6459
subst 14882 14884 14767 15166 15167
* 14778 3839
+ 7458 15169
* 14794 3842
+ 7460 15171
= 15172 1
+ 3839 15169
+ 3842 15171
= 15175 6456
= 15171 1
+ 51 14738
+ 51 15178
+ 51 15179
+ 51 15180
+ 51 15181
+ 51 15182
+ 51 15183
+ 51 15184
+ 51 15185
+ 51 15186
+ 51 15187
+ 51 15188
+ 51 15189
+ 51 15190
+ 51 15191
+ 51 15192
+ 51 15193
+ 51 15194
+ 51 15195
+ 51 15196
+ 51 15197
+ 3839 15198
+ 51 14855
+ 51 15200
+ 51 15201
+ 51 15202
+ 51 15203
+ 51 15204
+ 51 15205
+ 51 15206
+ 51 15207
+ 51 15208
+ 51 15209
+ 51 15210
+ 51 15211
+ 51 15212
+ 51 15213
+ 51 15214
+ 51 15215
+ 51 15216
+ 51 15217
+ 51 15218
+ 51 15219
+ 3842 15220
= 15221 1
+ 1578 15198
+ 51 15223
+ 3841 15220
+ 51 15225
= 15226 250
= 15225 1
+ 250 15198
+ 51 15229
+ 1580 15220
+ 51 15231
= 15232 250
= 15231 1
+ 1 15198
+ 51 15235
+ 5 15220
+ 51 15237
= 15238 250
= 15237 1
+ 1 15197
+ 51 15241
+ 5 15219
+ 51 15243
= 15244 250
= 15243 1
+ 1 15196
+ 51 15247
+ 5 15218
+ 51 15249
= 15250 250
= 15249 1
+ 1 15195
+ 51 15253
+ 5 15217
+ 51 15255
= 15256 250
= 15255 1
+ 1 15194
+ 51 15259
+ 5 15216
+ 51 15261
= 15262 250
= 15261 1
+ 1 15193
+ 51 15265
+ 5 15215
+ 51 15267
= 15268 250
= 15267 1
+ 1 15192
+ 51 15271
+ 5 15214
+ 51 15273
= 15274 250
= 15273 1
+ 1 15191
+ 51 15277
+ 5 15213
+ 51 15279
= 15280 250
= 15279 1
+ 1 15190
+ 51 15283
+ 5 15212
+ 51 15285
= 15286 250
= 15285 1
+ 1 15189
+ 51 15289
+ 5 15211
+ 51 15291
= 15292 250
= 15291 1
+ 1 15188
+ 51 15295
+ 5 15210
+ 51 15297
= 15298 250
= 15297 1
+ 1 15187
+ 51 15301
+ 5 15209
+ 51 15303
= 15304 250
= 15303 1
+ 1 15186
+ 51 15307
+ 5 15208
+ 51 15309
= 15310 250
= 15309 1
+ 1 15185
+ 51 15313
+ 5 15207
+ 51 15315
= 15316 250
= 15315 1
+ 1 15184
+ 51 15319
+ 5 15206
+ 51 15321
= 15322 250
= 15321 1
+ 1 15183
+ 51 15325
+ 5 15205
+ 51 15327
= 15328 250
= 15327 1
+ 1 15182
+ 51 15331
+ 5 15204
+ 51 15333
= 15334 250
= 15333 1
+ 1 15181
+ 51 15337
+ 5 15203
+ 51 15339
= 15340 250
= 15339 1
+ 1 15180
+ 51 15343
+ 5 15202
+ 51 15345
= 15346 250
= 15345 1
+ 1 15179
+ 51 15349
+ 5 15201
+ 51 15351
= 15352 250
= 15351 1
+ 1 15178
+ 51 15355
+ 5 15200
+ 51 15357
= 15358 250
spec 3788 14738 3790
refl 15356
law 15361
subst 15359 15355 14798 15360 15362
spec 3788 15178 3790
subst 15354 15356 14799 15363 15364
refl 15350
law 15366
subst 15353 15349 14799 15365 15367
spec 3788 15179 3790
subst 15348 15350 14800 15368 15369
refl 15344
law 15371
subst 15347 15343 14800 15370 15372
spec 3788 15180 3790
subst 15342 15344 14801 15373 15374
refl 15338
law 15376
subst 15341 15337 14801 15375 15377
spec 3788 15181 3790
subst 15336 15338 14802 15378 15379
refl 15332
law 15381
subst 15335 15331 14802 15380 15382
spec 3788 15182 3790
subst 15330 15332 14803 15383 15384
refl 15326
law 15386
subst 15329 15325 14803 15385 15387
spec 3788 15183 3790
subst 15324 15326 14804 15388 15389
refl 15320
law 15391
subst 15323 15319 14804 15390 15392
spec 3788 15184 3790
subst 15318 15320 14805 15393 15394
refl 15314
law 15396
subst 15317 15313 14805 15395 15397
spec 3788 15185 3790
subst 15312 15314 14806 15398 15399
refl 15308
law 15401
subst 15311 15307 14806 15400 15402
spec 3788 15186 3790
subst 15306 15308 14807 15403 15404
refl 15302
law 15406
subst 15305 15301 14807 15405 15407
spec 3788 15187 3790
subst 15300 15302 14808 15408 15409
refl 15296
law 15411
subst 15299 15295 14808 15410 15412
spec 3788 15188 3790
subst 15294 15296 14809 15413 15414
refl 15290
law 15416
subst 15293 15289 14809 15415 15417
spec 3788 15189 3790
subst 15288 15290 14810 15418 15419
refl 15284
law 15421
subst 15287 15283 14810 15420 15422
spec 3788 15190 3790
subst 15282 15284 14811 15423 15424
refl 15278
law 15426
subst 15281 15277 14811 15425 15427
spec 3788 15191 3790
subst 15276 15278 14812 15428 15429
refl 15272
law 15431
subst 15275 15271 14812 15430 15432
spec 3788 15192 3790
subst 15270 15272 14813 15433 15434
refl 15266
law 15436
subst 15269 15265 14813 15435 15437
spec 3788 15193 3790
subst 15264 15266 14814 15438 15439
refl 15260
law 15441
subst 15263 15259 14814 15440 15442
spec 3788 15194 3790
subst 15258 15260 14815 15443 15444
refl 15254
law 15446
subst 15257 15253 14815 15445 15447
spec 3788 15195 3790
subst 15252 15254 14816 15448 15449
refl 15248
law 15451
subst 15251 15247 14816 15450 15452
spec 3788 15196 3790
subst 15246 15248 14817 15453 15454
refl 15242
law 15456
subst 15245 15241 14817 15455 15457
spec 3788 15197 3790
subst 15240 15242 14818 15458 15459
refl 15236
law 15461
subst 15239 15235 14818 15460 15462
spec 1583 15198 4195
subst 15234 15236 14819 15463 15464
refl 15230
law 15466
subst 15233 15229 14819 15465 15467
spec 6449 15198 6450
subst 15228 15230 14820 15468 15469
refl 15224
law 15471
subst 15227 15223 14820 15470 15472
spec 6458 15198 6459
subst 15222 15224 14821 15473 15474
* 14777 3839
+ 7458 15476
* 14793 3842
+ 7460 15478
= 15479 1
+ 3839 15476
+ 3842 15478
= 15482 6456
= 15478 1
+ 51 14737
+ 51 15485
+ 51 15486
+ 51 15487
+ 51 15488
+ 51 15489
+ 51 15490
+ 51 15491
+ 51 15492
+ 51 15493
+ 51 15494
+ 51 15495
+ 51 15496
+ 51 15497
+ 51 15498
+ 51 15499
+ 51 15500
+ 51 15501
+ 3839 15502
+ 51 14854
+ 51 15504
+ 51 15505
+ 51 15506
+ 51 15507
+ 51 15508
+ 51 15509
+ 51 15510
+ 51 15511
+ 51 15512
+ 51 15513
+ 51 15514
+ 51 15515
+ 51 15516
+ 51 15517
+ 51 15518
+ 51 15519
+ 51 15520
+ 3842 15521
= 15522 1
+ 1578 15502
+ 51 15524
+ 3841 15521
+ 51 15526
= 15527 250
= 15526 1
+ 250 15502
+ 51 15530
+ 1580 15521
+ 51 15532
= 15533 250
= 15532 1
+ 1 15502
+ 51 15536
+ 5 15521
+ 51 15538
= 15539 250
= 15538 1
+ 1 15501
+ 51 15542
+ 5 15520
+ 51 15544
= 15545 250
= 15544 1
+ 1 15500
+ 51 15548
+ 5 15519
+ 51 15550
= 15551 250
= 15550 1
+ 1 15499
+ 51 15554
+ 5 15518
+ 51 15556
= 15557 250
= 15556 1
+ 1 15498
+ 51 15560
+ 5 15517
+ 51 15562
= 15563 250
= 15562 1
+ 1 15497
+ 51 15566
+ 5 15516
+ 51 15568
= 15569 250
= 15568 1
+ 1 15496
+ 51 15572
+ 5 15515
+ 51 15574
= 15575 250
= 15574 1
+ 1 15495
+ 51 15578
+ 5 15514
+ 51 15580
= 15581 250
= 15580 1
+ 1 15494
+ 51 15584
+ 5 15513
+ 51 15586
= 15587 250
= 15586 1
+ 1 15493
+ 51 15590
+ 5 15512
+ 51 15592
= 15593 250
= 15592 1
+ 1 15492
+ 51 15596
+ 5 15511
+ 51 15598
= 15599 250
= 15598 1
+ 1 15491
+ 51 15602
+ 5 15510
+ 51 15604
= 15605 250
= 15604 1
+ 1 15490
+ 51 15608
+ 5 15509
+ 51 15610
= 15611 250
= 15610 1
+ 1 15489
+ 51 15614
+ 5 15508
+ 51 15616
= 15617 250
= 15616 1
+ 1 15488
+ 51 15620
+ 5 15507
+ 51 15622
= 15623 250
= 15622 1
+ 1 15487
+ 51 15626
+ 5 15506
+ 51 15628
= 15629 250
= 15628 1
+ 1 15486
+ 51 15632
+ 5 15505
+ 51 15634
= 15635 250
= 15634 1
+ 1 15485
+ 51 15638
+ 5 15504
+ 51 15640
= 15641 250
spec 3788 14737 3790
refl 15639
law 15644
subst 15642 15638 15178 15643 15645
spec 3788 15485 3790
subst 15637 15639 15179 15646 15647
refl 15633
law 15649
subst 15636 15632 15179 15648 15650
spec 3788 15486 3790
subst 15631 15633 15180 15651 15652
refl 15627
law 15654
subst 15630 15626 15180 15653 15655
spec 3788 15487 3790
subst 15625 15627 15181 15656 15657
refl 15621
law 15659
subst 15624 15620 15181 15658 15660
spec 3788 15488 3790
subst 15619 15621 15182 15661 15662
refl 15615
law 15664
subst 15618 15614 15182 15663 15665
spec 3788 15489 3790
subst 15613 15615 15183 15666 15667
refl 15609
law 15669
subst 15612 15608 15183 15668 15670
spec 3788 15490 3790
subst 15607 15609 15184 15671 15672
refl 15603
law 15674
subst 15606 15602 15184 15673 15675
spec 3788 15491 3790
subst 15601 15603 15185 15676 15677
refl 15597
law 15679
subst 15600 15596 15185 15678 15680
spec 3788 15492 3790
subst 15595 15597 15186 15681 15682
refl 15591
law 15684
subst 15594 15590 15186 15683 15685
spec 3788 15493 3790
subst 15589 15591 15187 15686 15687
refl 15585
law 15689
subst 15588 15584 15187 15688 15690
spec 3788 15494 3790
subst 15583 15585 15188 15691 15692
refl 15579
law 15694
subst 15582 15578 15188 15693 15695
spec 3788 15495 3790
subst 15577 15579 15189 15696 15697
refl 15573
law 15699
subst 15576 15572 15189 15698 15700
spec 3788 15496 3790
subst 15571 15573 15190 15701 15702
refl 15567
law 15704
subst 15570 15566 15190 15703 15705
spec 3788 15497 3790
subst 15565 15567 15191 15706 15707
refl 15561
law 15709
subst 15564 15560 15191 15708 15710
spec 3788 15498 3790
subst 15559 15561 15192 15711 15712
refl 15555
law 15714
subst 15558 15554 15192 15713 15715
spec 3788 15499 3790
subst 15553 15555 15193 15716 15717
refl 15549
law 15719
subst 15552 15548 15193 15718 15720
spec 3788 15500 3790
subst 15547 15549 15194 15721 15722
refl 15543
law 15724
subst 15546 15542 15194 15723 15725
spec 3788 15501 3790
subst 15541 15543 15195 15726 15727
refl 15537
law 15729
subst 15540 15536 15195 15728 15730
spec 1583 15502 4195
subst 15535 15537 15196 15731 15732
refl 15531
law 15734
subst 15534 15530 15196 15733 15735
spec 6449 15502 6450
subst 15529 15531 15197 15736 15737
refl 15525
law 15739
subst 15528 15524 15197 15738 15740
spec 6458 15502 6459
subst 15523 15525 15198 15741 15742
* 14776 3839
+ 7458 15744
* 14792 3842
+ 7460 15746
= 15747 1
+ 3839 15744
+ 3842 15746
= 15750 6456
= 15746 1
+ 51 14736
+ 51 15753
+ 51 15754
+ 51 15755
+ 51 15756
+ 51 15757
+ 51 15758
+ 51 15759
+ 51 15760
+ 51 15761
+ 51 15762
+ 51 15763
+ 51 15764
+ 51 15765
+ 51 15766
+ 3839 15767
+ 51 14853
+ 51 15769
+ 51 15770
+ 51 15771
+ 51 15772
+ 51 15773
+ 51 15774
+ 51 15775
+ 51 15776
+ 51 15777
+ 51 15778
+ 51 15779
+ 51 15780
+ 51 15781
+ 51 15782
+ 3842 15783
= 15784 1
+ 1578 15767
+ 51 15786
+ 3841 15783
+ 51 15788
= 15789 250
= 15788 1
+ 250 15767
+ 51 15792
+ 1580 15783
+ 51 15794
= 15795 250
= 15794 1
+ 1 15767
+ 51 15798
+ 5 15783
+ 51 15800
= 15801 250
= 15800 1
+ 1 15766
+ 51 15804
+ 5 15782
+ 51 15806
= 15807 250
= 15806 1
+ 1 15765
+ 51 15810
+ 5 15781
+ 51 15812
= 15813 250
= 15812 1
+ 1 15764
+ 51 15816
+ 5 15780
+ 51 15818
= 15819 250
= 15818 1
+ 1 15763
+ 51 15822
+ 5 15779
+ 51 15824
= 15825 250
= 15824 1
+ 1 15762
+ 51 15828
+ 5 15778
+ 51 15830
= 15831 250
= 15830 1
+ 1 15761
+ 51 15834
+ 5 15777
+ 51 15836
= 15837 250
= 15836 1
+ 1 15760
+ 51 15840
+ 5 15776
+ 51 15842
= 15843 250
= 15842 1
+ 1 15759
+ 51 15846
+ 5 15775
+ 51 15848
= 15849 250
= 15848 1
+ 1 15758
+ 51 15852
+ 5 15774
+ 51 15854
= 15855 250
= 15854 1
+ 1 15757
+ 51 15858
+ 5 15773
+ 51 15860
= 15861 250
= 15860 1
+ 1 15756
+ 51 15864
+ 5 15772
+ 51 15866
= 15867 250
= 15866 1
+ 1 15755
+ 51 15870
+ 5 15771
+ 51 15872
= 15873 250
= 15872 1
+ 1 15754
+ 51 15876
+ 5 15770
+ 51 15878
= 15879 250
= 15878 1
+ 1 15753
+ 51 15882
+ 5 15769
+ 51 15884
= 15885 250
spec 3788 14736 3790
refl 15883
law 15888
subst 15886 15882 15485 15887 15889
spec 3788 15753 3790
subst 15881 15883 15486 15890 15891
refl 15877
law 15893
subst 15880 15876 15486 15892 15894
spec 3788 15754 3790
subst 15875 15877 15487 15895 15896
refl 15871
law 15898
subst 15874 15870 15487 15897 15899
spec 3788 15755 3790
subst 15869 15871 15488 15900 15901
refl 15865
law 15903
subst 15868 15864 15488 15902 15904
spec 3788 15756 3790
subst 15863 15865 15489 15905 15906
refl 15859
law 15908
subst 15862 15858 15489 15907 15909
spec 3788 15757 3790
subst 15857 15859 15490 15910 15911
refl 15853
law 15913
subst 15856 15852 15490 15912 15914
spec 3788 15758 3790
subst 15851 15853 15491 15915 15916
refl 15847
law 15918
subst 15850 15846 15491 15917 15919
spec 3788 15759 3790
subst 15845 15847 15492 15920 15921
refl 15841
law 15923
subst 15844 15840 15492 15922 15924
spec 3788 15760 3790
subst 15839 15841 15493 15925 15926
refl 15835
law 15928
subst 15838 15834 15493 15927 15929
spec 3788 15761 3790
subst 15833 15835 15494 15930 15931
refl 15829
law 15933
subst 15832 15828 15494 15932 15934
spec 3788 15762 3790
subst 15827 15829 15495 15935 15936
refl 15823
law 15938
subst 15826 15822 15495 15937 15939
spec 3788 15763 3790
subst 15821 15823 15496 15940 15941
refl 15817
law 15943
subst 15820 15816 15496 15942 15944
spec 3788 15764 3790
subst 15815 15817 15497 15945 15946
refl 15811
law 15948
subst 15814 15810 15497 15947 15949
spec 3788 15765 3790
subst 15809 15811 15498 15950 15951
refl 15805
law 15953
subst 15808 15804 15498 15952 15954
spec 3788 15766 3790
subst 15803 15805 15499 15955 15956
refl 15799
law 15958
subst 15802 15798 15499 15957 15959
spec 1583 15767 4195
subst 15797 15799 15500 15960 15961
refl 15793
law 15963
subst 15796 15792 15500 15962 15964
spec 6449 15767 6450
subst 15791 15793 15501 15965 15966
refl 15787
law 15968
subst 15790 15786 15501 15967 15969
spec 6458 15767 6459
subst 15785 15787 15502 15970 15971
* 14775 3839
+ 7458 15973
* 14791 3842
+ 7460 15975
= 15976 1
+ 3839 15973
+ 3842 15975
= 15979 6456
= 15975 1
+ 51 14735
+ 51 15982
+ 51 15983
+ 51 15984
+ 51 15985
+ 51 15986
+ 51 15987
+ 51 15988
+ 51 15989
+ 51 15990
+ 51 15991
+ 51 15992
+ 3839 15993
+ 51 14852
+ 51 15995
+ 51 15996
+ 51 15997
+ 51 15998
+ 51 15999
+ 51 16000
+ 51 16001
+ 51 16002
+ 51 16003
+ 51 16004
+ 51 16005
+ 3842 16006
= 16007 1
+ 1578 15993
+ 51 16009
+ 3841 16006
+ 51 16011
= 16012 250
= 16011 1
+ 250 15993
+ 51 16015
+ 1580 16006
+ 51 16017
= 16018 250
= 16017 1
+ 1 15993
+ 51 16021
+ 5 16006
+ 51 16023
= 16024 250
= 16023 1
+ 1 15992
+ 51 16027
+ 5 16005
+ 51 16029
= 16030 250
= 16029 1
+ 1 15991
+ 51 16033
+ 5 16004
+ 51 16035
= 16036 250
= 16035 1
+ 1 15990
+ 51 16039
+ 5 16003
+ 51 16041
= 16042 250
= 16041 1
+ 1 15989
+ 51 16045
+ 5 16002
+ 51 16047
= 16048 250
= 16047 1
+ 1 15988
+ 51 16051
+ 5 16001
+ 51 16053
= 16054 250
= 16053 1
+ 1 15987
+ 51 16057
+ 5 16000
+ 51 16059
= 16060 250
= 16059 1
+ 1 15986
+ 51 16063
+ 5 15999
+ 51 16065
= 16066 250
= 16065 1
+ 1 15985
+ 51 16069
+ 5 15998
+ 51 16071
= 16072 250
= 16071 1
+ 1 15984
+ 51 16075
+ 5 15997
+ 51 16077
= 16078 250
= 16077 1
+ 1 15983
+ 51 16081
+ 5 15996
+ 51 16083
= 16084 250
= 16083 1
+ 1 15982
+ 51 16087
+ 5 15995
+ 51 16089
= 16090 250
spec 3788 14735 3790
refl 16088
law 16093
subst 16091 16087 15753 16092 16094
spec 3788 15982 3790
subst 16086 16088 15754 16095 16096
refl 16082
law 16098
subst 16085 16081 15754 16097 16099
spec 3788 15983 3790
subst 16080 16082 15755 16100 16101
refl 16076
law 16103
subst 16079 16075 15755 16102 16104
spec 3788 15984 3790
subst 16074 16076 15756 16105 16106
refl 16070
law 16108
subst 16073 16069 15756 16107 16109
spec 3788 15985 3790
subst 16068 16070 15757 16110 16111
refl 16064
law 16113
subst 16067 16063 15757 16112 16114
spec 3788 15986 3790
subst 16062 16064 15758 16115 16116
refl 16058
law 16118
subst 16061 16057 15758 16117 16119
spec 3788 15987 3790
subst 16056 16058 15759 16120 16121
refl 16052
law 16123
subst 16055 16051 15759 16122 16124
spec 3788 15988 3790
subst 16050 16052 15760 16125 16126
refl 16046
law 16128
subst 16049 16045 15760 16127 16129
spec 3788 15989 3790
subst 16044 16046 15761 16130 16131
refl 16040
law 16133
subst 16043 16039 15761 16132 16134
spec 3788 15990 3790
subst 16038 16040 15762 16135 16136
refl 16034
law 16138
subst 16037 16033 15762 16137 16139
spec 3788 15991 3790
subst 16032 16034 15763 16140 16141
refl 16028
law 16143
subst 16031 16027 15763 16142 16144
spec 3788 15992 3790
subst 16026 16028 15764 16145 16146
refl 16022
law 16148
subst 16025 16021 15764 16147 16149
spec 1583 15993 4195
subst 16020 16022 15765 16150 16151
refl 16016
law 16153
subst 16019 16015 15765 16152 16154
spec 6449 15993 6450
subst 16014 16016 15766 16155 16156
refl 16010
law 16158
subst 16013 16009 15766 16157 16159
spec 6458 15993 6459
subst 16008 16010 15767 16160 16161
* 14774 3839
+ 7458 16163
* 14790 3842
+ 7460 16165
= 16166 1
+ 3839 16163
+ 3842 16165
= 16169 6456
= 16165 1
+ 51 14734
+ 51 16172
+ 51 16173
+ 51 16174
+ 51 16175
+ 51 16176
+ 51 16177
+ 51 16178
+ 51 16179
+ 3839 16180
+ 51 14851
+ 51 16182
+ 51 16183
+ 51 16184
+ 51 16185
+ 51 16186
+ 51 16187
+ 51 16188
+ 51 16189
+ 3842 16190
= 16191 1
+ 1578 16180
+ 51 16193
+ 3841 16190
+ 51 16195
= 16196 250
= 16195 1
+ 250 16180
+ 51 16199
+ 1580 16190
+ 51 16201
= 16202 250
= 16201 1
+ 1 16180
+ 51 16205
+ 5 16190
+ 51 16207
= 16208 250
= 16207 1
+ 1 16179
+ 51 16211
+ 5 16189
+ 51 16213
= 16214 250
= 16213 1
+ 1 16178
+ 51 16217
+ 5 16188
+ 51 16219
= 16220 250
= 16219 1
+ 1 16177
+ 51 16223
+ 5 16187
+ 51 16225
= 16226 250
= 16225 1
+ 1 16176
+ 51 16229
+ 5 16186
+ 51 16231
= 16232 250
= 16231 1
+ 1 16175
+ 51 16235
+ 5 16185
+ 51 16237
= 16238 250
= 16237 1
+ 1 16174
+ 51 16241
+ 5 16184
+ 51 16243
= 16244 250
= 16243 1
+ 1 16173
+ 51 16247
+ 5 16183
+ 51 16249
= 16250 250
= 16249 1
+ 1 16172
+ 51 16253
+ 5 16182
+ 51 16255
= 16256 250
spec 3788 14734 3790
refl 16254
law 16259
subst 16257 16253 15982 16258 16260
spec 3788 16172 3790
subst 16252 16254 15983 16261 16262
refl 16248
law 16264
subst 16251 16247 15983 16263 16265
spec 3788 16173 3790
subst 16246 16248 15984 16266 16267
refl 16242
law 16269
subst 16245 16241 15984 16268 16270
spec 3788 16174 3790
subst 16240 16242 15985 16271 16272
refl 16236
law 16274
subst 16239 16235 15985 16273 16275
spec 3788 16175 3790
subst 16234 16236 15986 16276 16277
refl 16230
law 16279
subst 16233 16229 15986 16278 16280
spec 3788 16176 3790
subst 16228 16230 15987 16281 16282
refl 16224
law 16284
subst 16227 16223 15987 16283 16285
spec 3788 16177 3790
subst 16222 16224 15988 16286 16287
refl 16218
law 16289
subst 16221 16217 15988 16288 16290
spec 3788 16178 3790
subst 16216 16218 15989 16291 16292
refl 16212
law 16294
subst 16215 16211 15989 16293 16295
spec 3788 16179 3790
subst 16210 16212 15990 16296 16297
refl 16206
law 16299
subst 16209 16205 15990 16298 16300
spec 1583 16180 4195
subst 16204 16206 15991 16301 16302
refl 16200
law 16304
subst 16203 16199 15991 16303 16305
spec 6449 16180 6450
subst 16198 16200 15992 16306 16307
refl 16194
law 16309
subst 16197 16193 15992 16308 16310
spec 6458 16180 6459
subst 16192 16194 15993 16311 16312
* 14773 3839
+ 7458 16314
* 14789 3842
+ 7460 16316
= 16317 1
+ 3839 16314
+ 3842 16316
= 16320 6456
= 16316 1
+ 51 14733
+ 51 16323
+ 51 16324
+ 51 16325
+ 51 16326
+ 51 16327
+ 3839 16328
+ 51 14850
+ 51 16330
+ 51 16331
+ 51 16332
+ 51 16333
+ 51 16334
+ 3842 16335
= 16336 1
+ 1578 16328
+ 51 16338
+ 3841 16335
+ 51 16340
= 16341 250
= 16340 1
+ 250 16328
+ 51 16344
+ 1580 16335
+ 51 16346
= 16347 250
= 16346 1
+ 1 16328
+ 51 16350
+ 5 16335
+ 51 16352
= 16353 250
= 16352 1
+ 1 16327
+ 51 16356
+ 5 16334
+ 51 16358
= 16359 250
= 16358 1
+ 1 16326
+ 51 16362
+ 5 16333
+ 51 16364
= 16365 250
= 16364 1
+ 1 16325
+ 51 16368
+ 5 16332
+ 51 16370
= 16371 250
= 16370 1
+ 1 16324
+ 51 16374
+ 5 16331
+ 51 16376
= 16377 250
= 16376 1
+ 1 16323
+ 51 16380
+ 5 16330
+ 51 16382
= 16383 250
spec 3788 14733 3790
refl 16381
law 16386
subst 16384 16380 16172 16385 16387
spec 3788 16323 3790
subst 16379 16381 16173 16388 16389
refl 16375
law 16391
subst 16378 16374 16173 16390 16392
spec 3788 16324 3790
subst 16373 16375 16174 16393 16394
refl 16369
law 16396
subst 16372 16368 16174 16395 16397
spec 3788 16325 3790
subst 16367 16369 16175 16398 16399
refl 16363
law 16401
subst 16366 16362 16175 16400 16402
spec 3788 16326 3790
subst 16361 16363 16176 16403 16404
refl 16357
law 16406
subst 16360 16356 16176 16405 16407
spec 3788 16327 3790
subst 16355 16357 16177 16408 16409
refl 16351
law 16411
subst 16354 16350 16177 16410 16412
spec 1583 16328 4195
subst 16349 16351 16178 16413 16414
refl 16345
law 16416
subst 16348 16344 16178 16415 16417
spec 6449 16328 6450
subst 16343 16345 16179 16418 16419
refl 16339
law 16421
subst 16342 16338 16179 16420 16422
spec 6458 16328 6459
subst 16337 16339 16180 16423 16424
* 14772 3839
+ 7458 16426
* 14788 3842
+ 7460 16428
= 16429 1
+ 3839 16426
+ 3842 16428
= 16432 6456
= 16428 1
+ 51 14732
+ 51 16435
+ 51 16436
+ 3839 16437
+ 51 14849
+ 51 16439
+ 51 16440
+ 3842 16441
= 16442 1
+ 1578 16437
+ 51 16444
+ 3841 16441
+ 51 16446
= 16447 250
= 16446 1
+ 250 16437
+ 51 16450
+ 1580 16441
+ 51 16452
= 16453 250
= 16452 1
+ 1 16437
+ 51 16456
+ 5 16441
+ 51 16458
= 16459 250
= 16458 1
+ 1 16436
+ 51 16462
+ 5 16440
+ 51 16464
= 16465 250
= 16464 1
+ 1 16435
+ 51 16468
+ 5 16439
+ 51 16470
= 16471 250
spec 3788 14732 3790
refl 16469
law 16474
subst 16472 16468 16323 16473 16475
spec 3788 16435 3790
subst 16467 16469 16324 16476 16477
refl 16463
law 16479
subst 16466 16462 16324 16478 16480
spec 3788 16436 3790
subst 16461 16463 16325 16481 16482
refl 16457
law 16484
subst 16460 16456 16325 16483 16485
spec 1583 16437 4195
subst 16455 16457 16326 16486 16487
refl 16451
law 16489
subst 16454 16450 16326 16488 16490
spec 6449 16437 6450
subst 16449 16451 16327 16491 16492
refl 16445
law 16494
subst 16448 16444 16327 16493 16495
spec 6458 16437 6459
subst 16443 16445 16328 16496 16497
* 14771 3839
+ 7458 16499
* 14787 3842
+ 7460 16501
= 16502 1
+ 3839 16499
+ 3842 16501
= 16505 6456
= 16501 1
+ 3839 14731
+ 3842 14848
= 16509 1
+ 1578 14731
+ 51 16511
+ 3841 14848
+ 51 16513
= 16514 250
= 16513 1
+ 250 14731
+ 51 16517
+ 1580 14848
+ 51 16519
= 16520 250
spec 1583 14731 4195
refl 16518
law 16523
subst 16521 16517 16435 16522 16524
spec 6449 14731 6450
subst 16516 16518 16436 16525 16526
refl 16512
law 16528
subst 16515 16511 16436 16527 16529
spec 6458 14731 6459
subst 16510 16512 16437 16530 16531
* 14770 3839
+ 7458 16533
* 14786 3842
+ 7460 16535
= 16536 1
+ 3839 16533
+ 3842 16535
= 16539 6456
= 16535 1
+ 4330 14721
+ 4330 16542
+ 4330 16543
+ 4753 16544
+ 64 16545
+ 64 16546
+ 10798 16547
+ 812 14838
+ 812 16549
+ 812 16550
+ 14823 16551
+ 802 16552
+ 802 16553
+ 11755 16554
= 16555 1
+ 3756 16547
+ 64 16557
+ 8907 16554
+ 802 16559
= 16560 4140
= 16559 1
+ 4330 14723
+ 4330 16563
+ 4330 16564
+ 4753 16565
+ 64 16566
+ 64 16567
+ 5 16568
+ 812 14840
+ 812 16570
+ 812 16571
+ 14823 16572
+ 802 16573
+ 802 16574
+ 17 16575
= 16576 1
+ 5 16567
+ 64 16578
+ 17 16574
+ 802 16580
= 16581 4140
= 16580 1
+ 5 16566
+ 64 16584
+ 17 16573
+ 802 16586
= 16587 4140
= 16586 1
+ 5 16565
+ 4753 16590
+ 17 16572
+ 14823 16592
+ 14823 1
= 16593 16594
= 16592 1
+ 5 16564
+ 4330 16597
+ 17 16571
+ 812 16599
= 16600 4659
= 16599 1
+ 5 16563
+ 4330 16603
+ 17 16570
+ 812 16605
= 16606 4659
+ 17 4659
+ 812 25
= 16608 16609
spec 4147 4330 4148
spec 16610 14723 16611
refl 16604
law 16613
subst 16607 16603 14725 16612 16614
spec 16610 16563 16611
subst 16602 16604 14726 16615 16616
refl 16598
law 16618
subst 16601 16597 14726 16617 16619
spec 16610 16564 16611
subst 16596 16598 14727 16620 16621
refl 16591
law 16623
subst 16595 16590 14727 16622 16624
+ 17 16594
+ 14823 25
= 16626 16627
spec 4147 4753 4148
spec 16628 16565 16629
subst 16589 16591 14728 16625 16630
refl 16585
law 16632
subst 16588 16584 14728 16631 16633
spec 4143 16566 4149
subst 16583 16585 14729 16634 16635
refl 16579
law 16637
subst 16582 16578 14729 16636 16638
spec 4143 16567 4149
subst 16577 16579 14730 16639 16640
+ 3576 16547
+ 5 16642
+ 8867 16554
+ 17 16644
= 16645 25
= 16644 1
+ 4330 14722
+ 4330 16648
+ 4330 16649
+ 4753 16650
+ 64 16651
+ 64 16652
+ 5 16653
+ 812 14839
+ 812 16655
+ 812 16656
+ 14823 16657
+ 802 16658
+ 802 16659
+ 17 16660
= 16661 1
+ 5 16652
+ 64 16663
+ 17 16659
+ 802 16665
= 16666 4140
= 16665 1
+ 5 16651
+ 64 16669
+ 17 16658
+ 802 16671
= 16672 4140
= 16671 1
+ 5 16650
+ 4753 16675
+ 17 16657
+ 14823 16677
= 16678 16594
= 16677 1
+ 5 16649
+ 4330 16681
+ 17 16656
+ 812 16683
= 16684 4659
= 16683 1
+ 5 16648
+ 4330 16687
+ 17 16655
+ 812 16689
= 16690 4659
spec 16610 14722 16611
refl 16688
law 16693
subst 16691 16687 16563 16692 16694
spec 16610 16648 16611
subst 16686 16688 16564 16695 16696
refl 16682
law 16698
subst 16685 16681 16564 16697 16699
spec 16610 16649 16611
subst 16680 16682 16565 16700 16701
refl 16676
law 16703
subst 16679 16675 16565 16702 16704
spec 16628 16650 16629
subst 16674 16676 16566 16705 16706
refl 16670
law 16708
subst 16673 16669 16566 16707 16709
spec 4143 16651 4149
subst 16668 16670 16567 16710 16711
refl 16664
law 16713
subst 16667 16663 16567 16712 16714
spec 4143 16652 4149
subst 16662 16664 16568 16715 16716
+ 5 16547
+ 5 16718
+ 17 16554
+ 17 16720
= 16721 25
= 16720 1
+ 5 16546
+ 64 16724
+ 17 16553
+ 802 16726
= 16727 4140
= 16726 1
+ 5 16545
+ 64 16730
+ 17 16552
+ 802 16732
= 16733 4140
= 16732 1
+ 5 16544
+ 4753 16736
+ 17 16551
+ 14823 16738
= 16739 16594
= 16738 1
+ 5 16543
+ 4330 16742
+ 17 16550
+ 812 16744
= 16745 4659
= 16744 1
+ 5 16542
+ 4330 16748
+ 17 16549
+ 812 16750
= 16751 4659
spec 16610 14721 16611
refl 16749
law 16754
subst 16752 16748 16648 16753 16755
spec 16610 16542 16611
subst 16747 16749 16649 16756 16757
refl 16743
law 16759
subst 16746 16742 16649 16758 16760
spec 16610 16543 16611
subst 16741 16743 16650 16761 16762
refl 16737
law 16764
subst 16740 16736 16650 16763 16765
spec 16628 16544 16629
subst 16735 16737 16651 16766 16767
refl 16731
law 16769
subst 16734 16730 16651 16768 16770
spec 4143 16545 4149
subst 16729 16731 16652 16771 16772
refl 16725
law 16774
subst 16728 16724 16652 16773 16775
spec 4143 16546 4149
subst 16723 16725 16653 16776 16777
refl 16719
law 16779
subst 16722 16718 16653 16778 16780
spec 10752 16547 10756
subst 16647 16719 16654 16781 16782
subst 16647 16654 16568 16717 16783
refl 16643
law 16785
subst 16646 16642 16568 16784 16786
spec 10765 16547 10766
subst 16562 16643 16569 16787 16788
subst 16562 16569 14730 16641 16789
refl 16558
law 16791
subst 16561 16557 14730 16790 16792
+ 11755 1
+ 802 10763
= 16794 16795
spec 4272 3756 4273
spec 16796 16547 16797
subst 16556 16558 14731 16793 16798
* 11757 3839
+ 10802 16800
* 14785 3842
+ 10805 16802
= 16803 1
+ 10798 16800
+ 11755 16802
= 16806 16794
= 16802 1
+ 4330 14718
+ 4330 16809
+ 4330 16810
+ 4753 16811
+ 64 16812
+ 10798 16813
+ 812 14835
+ 812 16815
+ 812 16816
+ 14823 16817
+ 802 16818
+ 11755 16819
= 16820 1
+ 3756 16813
+ 64 16822
+ 8907 16819
+ 802 16824
= 16825 4140
= 16824 1
+ 4330 14720
+ 4330 16828
+ 4330 16829
+ 4753 16830
+ 64 16831
+ 5 16832
+ 812 14837
+ 812 16834
+ 812 16835
+ 14823 16836
+ 802 16837
+ 17 16838
= 16839 1
+ 5 16831
+ 64 16841
+ 17 16837
+ 802 16843
= 16844 4140
= 16843 1
+ 5 16830
+ 4753 16847
+ 17 16836
+ 14823 16849
= 16850 16594
= 16849 1
+ 5 16829
+ 4330 16853
+ 17 16835
+ 812 16855
= 16856 4659
= 16855 1
+ 5 16828
+ 4330 16859
+ 17 16834
+ 812 16861
= 16862 4659
spec 16610 14720 16611
refl 16860
law 16865
subst 16863 16859 16542 16864 16866
spec 16610 16828 16611
subst 16858 16860 16543 16867 16868
refl 16854
law 16870
subst 16857 16853 16543 16869 16871
spec 16610 16829 16611
subst 16852 16854 16544 16872 16873
refl 16848
law 16875
subst 16851 16847 16544 16874 16876
spec 16628 16830 16629
subst 16846 16848 16545 16877 16878
refl 16842
law 16880
subst 16845 16841 16545 16879 16881
spec 4143 16831 4149
subst 16840 16842 16546 16882 16883
+ 3576 16813
+ 5 16885
+ 8867 16819
+ 17 16887
= 16888 25
= 16887 1
+ 4330 14719
+ 4330 16891
+ 4330 16892
+ 4753 16893
+ 64 16894
+ 5 16895
+ 812 14836
+ 812 16897
+ 812 16898
+ 14823 16899
+ 802 16900
+ 17 16901
= 16902 1
+ 5 16894
+ 64 16904
+ 17 16900
+ 802 16906
= 16907 4140
= 16906 1
+ 5 16893
+ 4753 16910
+ 17 16899
+ 14823 16912
= 16913 16594
= 16912 1
+ 5 16892
+ 4330 16916
+ 17 16898
+ 812 16918
= 16919 4659
= 16918 1
+ 5 16891
+ 4330 16922
+ 17 16897
+ 812 16924
= 16925 4659
spec 16610 14719 16611
refl 16923
law 16928
subst 16926 16922 16828 16927 16929
spec 16610 16891 16611
subst 16921 16923 16829 16930 16931
refl 16917
law 16933
subst 16920 16916 16829 16932 16934
spec 16610 16892 16611
subst 16915 16917 16830 16935 16936
refl 16911
law 16938
subst 16914 16910 16830 16937 16939
spec 16628 16893 16629
subst 16909 16911 16831 16940 16941
refl 16905
law 16943
subst 16908 16904 16831 16942 16944
spec 4143 16894 4149
subst 16903 16905 16832 16945 16946
+ 5 16813
+ 5 16948
+ 17 16819
+ 17 16950
= 16951 25
= 16950 1
+ 5 16812
+ 64 16954
+ 17 16818
+ 802 16956
= 16957 4140
= 16956 1
+ 5 16811
+ 4753 16960
+ 17 16817
+ 14823 16962
= 16963 16594
= 16962 1
+ 5 16810
+ 4330 16966
+ 17 16816
+ 812 16968
= 16969 4659
= 16968 1
+ 5 16809
+ 4330 16972
+ 17 16815
+ 812 16974
= 16975 4659
spec 16610 14718 16611
refl 16973
law 16978
subst 16976 16972 16891 16977 16979
spec 16610 16809 16611
subst 16971 16973 16892 16980 16981
refl 16967
law 16983
subst 16970 16966 16892 16982 16984
spec 16610 16810 16611
subst 16965 16967 16893 16985 16986
refl 16961
law 16988
subst 16964 16960 16893 16987 16989
spec 16628 16811 16629
subst 16959 16961 16894 16990 16991
refl 16955
law 16993
subst 16958 16954 16894 16992 16994
spec 4143 16812 4149
subst 16953 16955 16895 16995 16996
refl 16949
law 16998
subst 16952 16948 16895 16997 16999
spec 10752 16813 10756
subst 16890 16949 16896 17000 17001
subst 16890 16896 16832 16947 17002
refl 16886
law 17004
subst 16889 16885 16832 17003 17005
spec 10765 16813 10766
subst 16827 16886 16833 17006 17007
subst 16827 16833 16546 16884 17008
refl 16823
law 17010
subst 16826 16822 16546 17009 17011
spec 16796 16813 16797
subst 16821 16823 16547 17012 17013
* 11756 3839
+ 10802 17015
* 14784 3842
+ 10805 17017
= 17018 1
+ 10798 17015
+ 11755 17017
= 17021 16794
= 17017 1
+ 4330 14715
+ 4330 17024
+ 4330 17025
+ 4753 17026
+ 10798 17027
+ 812 14832
+ 812 17029
+ 812 17030
+ 14823 17031
+ 11755 17032
= 17033 1
+ 3756 17027
+ 64 17035
+ 8907 17032
+ 802 17037
= 17038 4140
= 17037 1
+ 4330 14717
+ 4330 17041
+ 4330 17042
+ 4753 17043
+ 5 17044
+ 812 14834
+ 812 17046
+ 812 17047
+ 14823 17048
+ 17 17049
= 17050 1
+ 5 17043
+ 4753 17052
+ 17 17048
+ 14823 17054
= 17055 16594
= 17054 1
+ 5 17042
+ 4330 17058
+ 17 17047
+ 812 17060
= 17061 4659
= 17060 1
+ 5 17041
+ 4330 17064
+ 17 17046
+ 812 17066
= 17067 4659
spec 16610 14717 16611
refl 17065
law 17070
subst 17068 17064 16809 17069 17071
spec 16610 17041 16611
subst 17063 17065 16810 17072 17073
refl 17059
law 17075
subst 17062 17058 16810 17074 17076
spec 16610 17042 16611
subst 17057 17059 16811 17077 17078
refl 17053
law 17080
subst 17056 17052 16811 17079 17081
spec 16628 17043 16629
subst 17051 17053 16812 17082 17083
+ 3576 17027
+ 5 17085
+ 8867 17032
+ 17 17087
= 17088 25
= 17087 1
+ 4330 14716
+ 4330 17091
+ 4330 17092
+ 4753 17093
+ 5 17094
+ 812 14833
+ 812 17096
+ 812 17097
+ 14823 17098
+ 17 17099
= 17100 1
+ 5 17093
+ 4753 17102
+ 17 17098
+ 14823 17104
= 17105 16594
= 17104 1
+ 5 17092
+ 4330 17108
+ 17 17097
+ 812 17110
= 17111 4659
= 17110 1
+ 5 17091
+ 4330 17114
+ 17 17096
+ 812 17116
= 17117 4659
spec 16610 14716 16611
refl 17115
law 17120
subst 17118 17114 17041 17119 17121
spec 16610 17091 16611
subst 17113 17115 17042 17122 17123
refl 17109
law 17125
subst 17112 17108 17042 17124 17126
spec 16610 17092 16611
subst 17107 17109 17043 17127 17128
refl 17103
law 17130
subst 17106 17102 17043 17129 17131
spec 16628 17093 16629
subst 17101 17103 17044 17132 17133
+ 5 17027
+ 5 17135
+ 17 17032
+ 17 17137
= 17138 25
= 17137 1
+ 5 17026
+ 4753 17141
+ 17 17031
+ 14823 17143
= 17144 16594
= 17143 1
+ 5 17025
+ 4330 17147
+ 17 17030
+ 812 17149
= 17150 4659
= 17149 1
+ 5 17024
+ 4330 17153
+ 17 17029
+ 812 17155
= 17156 4659
spec 16610 14715 16611
refl 17154
law 17159
subst 17157 17153 17091 17158 17160
spec 16610 17024 16611
subst 17152 17154 17092 17161 17162
refl 17148
law 17164
subst 17151 17147 17092 17163 17165
spec 16610 17025 16611
subst 17146 17148 17093 17166 17167
refl 17142
law 17169
subst 17145 17141 17093 17168 17170
spec 16628 17026 16629
subst 17140 17142 17094 17171 17172
refl 17136
law 17174
subst 17139 17135 17094 17173 17175
spec 10752 17027 10756
subst 17090 17136 17095 17176 17177
subst 17090 17095 17044 17134 17178
refl 17086
law 17180
subst 17089 17085 17044 17179 17181
spec 10765 17027 10766
subst 17040 17086 17045 17182 17183
subst 17040 17045 16812 17084 17184
refl 17036
law 17186
subst 17039 17035 16812 17185 17187
spec 16796 17027 16797
subst 17034 17036 16813 17188 17189
* 11755 3839
+ 10802 17191
* 14783 3842
+ 10805 17193
= 17194 1
+ 10798 17191
+ 11755 17193
= 17197 16794
= 17193 1
+ 802 802
+ 802 17200
+ 4753 17201
+ 4330 14712
+ 4330 17203
+ 4330 17204
+ 17202 17205
+ 4248 4248
+ 4248 17207
+ 14823 17208
+ 812 14829
+ 812 17210
+ 812 17211
+ 17209 17212
= 17213 1
+ 17201 17205
+ 4753 17215
+ 17208 17212
+ 14823 17217
= 17218 16594
= 17217 1
+ 4330 14714
+ 4330 17221
+ 4330 17222
+ 802 17223
+ 812 14831
+ 812 17225
+ 812 17226
+ 4248 17227
= 17228 1
+ 802 17222
+ 4330 17230
+ 4248 17226
+ 812 17232
= 17233 4659
= 17232 1
+ 802 17221
+ 4330 17236
+ 4248 17225
+ 812 17238
= 17239 4659
+ 4248 4659
= 17241 4697
+ 602 8
+ 602 1
+ 5 17244
= 17243 17245
all 17246
spec 34 802 395
spec 17247 4330 17248
spec 17242 14714 17249
refl 17237
law 17251
subst 17240 17236 17024 17250 17252
spec 17242 17221 17249
subst 17235 17237 17025 17253 17254
refl 17231
law 17256
subst 17234 17230 17025 17255 17257
spec 17242 17222 17249
subst 17229 17231 17026 17258 17259
+ 17200 17205
+ 802 17261
+ 17207 17212
+ 4248 17263
= 17264 4250
= 17263 1
+ 4330 14713
+ 4330 17267
+ 4330 17268
+ 802 17269
+ 812 14830
+ 812 17271
+ 812 17272
+ 4248 17273
= 17274 1
+ 802 17268
+ 4330 17276
+ 4248 17272
+ 812 17278
= 17279 4659
= 17278 1
+ 802 17267
+ 4330 17282
+ 4248 17271
+ 812 17284
= 17285 4659
spec 17242 14713 17249
refl 17283
law 17288
subst 17286 17282 17221 17287 17289
spec 17242 17267 17249
subst 17281 17283 17222 17290 17291
refl 17277
law 17293
subst 17280 17276 17222 17292 17294
spec 17242 17268 17249
subst 17275 17277 17223 17295 17296
+ 802 17205
+ 802 17298
+ 4248 17212
+ 4248 17300
= 17301 4250
= 17300 1
+ 802 17204
+ 4330 17304
+ 4248 17211
+ 812 17306
= 17307 4659
= 17306 1
+ 802 17203
+ 4330 17310
+ 4248 17210
+ 812 17312
= 17313 4659
spec 17242 14712 17249
refl 17311
law 17316
subst 17314 17310 17267 17315 17317
spec 17242 17203 17249
subst 17309 17311 17268 17318 17319
refl 17305
law 17321
subst 17308 17304 17268 17320 17322
spec 17242 17204 17249
subst 17303 17305 17269 17323 17324
refl 17299
law 17326
subst 17302 17298 17269 17325 17327
+ 17207 1
+ 4248 4250
= 17329 17330
+ 602 5
+ 17332 1
= 17333 17243
all 17334
spec 23 802 395
spec 17335 802 17336
spec 17331 17205 17337
subst 17266 17299 17270 17328 17338
subst 17266 17270 17223 17297 17339
refl 17262
law 17341
subst 17265 17261 17223 17340 17342
+ 17208 1
+ 4248 17329
= 17344 17345
spec 17335 17200 17336
spec 17346 17205 17347
subst 17220 17262 17224 17343 17348
subst 17220 17224 17026 17260 17349
refl 17216
law 17351
subst 17219 17215 17026 17350 17352
+ 17209 1
+ 14823 17344
= 17354 17355
* 17 602
+ 17357 5
+ 17358 1
+ 17357 8
= 17359 17360
all 17361
spec 23 4753 395
spec 17362 17201 17363
spec 17356 17205 17364
subst 17214 17216 17027 17353 17365
* 802 3839
* 8907 3839
+ 17367 17368
* 4248 3842
* 14782 3842
+ 17370 17371
= 17372 1
+ 17202 17368
+ 17209 17371
= 17375 17354
= 17371 1
+ 4330 8907
+ 4330 8910
+ 4330 17379
+ 17378 17380
+ 812 14782
+ 812 14826
+ 812 17383
+ 17382 17384
= 17385 1
+ 8907 17380
+ 4330 17387
+ 14782 17384
+ 812 17389
= 17390 4659
= 17389 1
+ 4330 8912
+ 4330 17393
+ 17 17394
+ 812 14828
+ 812 17396
+ 102 17397
= 17398 1
+ 17 17393
+ 4330 17400
+ 102 17396
+ 812 17402
= 17403 4659
+ 102 4659
+ 812 103
= 17405 17406
+ 310 8
+ 5 4629
= 17408 17409
all 17410
spec 34 17 395
spec 17411 4330 17412
spec 17407 8912 17413
refl 17401
law 17415
subst 17404 17400 17203 17414 17416
spec 17407 17393 17413
subst 17399 17401 17204 17417 17418
+ 8867 17380
+ 17 17420
+ 14781 17384
+ 102 17422
= 17423 103
= 17422 1
+ 4330 8911
+ 4330 17426
+ 17 17427
+ 812 14827
+ 812 17429
+ 102 17430
= 17431 1
+ 17 17426
+ 4330 17433
+ 102 17429
+ 812 17435
= 17436 4659
spec 17407 8911 17413
refl 17434
law 17439
subst 17437 17433 17393 17438 17440
spec 17407 17426 17413
subst 17432 17434 17394 17441 17442
+ 17 17380
+ 17 17444
+ 102 17384
+ 102 17446
= 17447 103
= 17446 1
+ 17 17379
+ 4330 17450
+ 102 17383
+ 812 17452
= 17453 4659
spec 17407 8910 17413
refl 17451
law 17456
subst 17454 17450 17426 17455 17457
spec 17407 17379 17413
subst 17449 17451 17427 17458 17459
refl 17445
law 17461
subst 17448 17444 17427 17460 17462
+ 14781 1
+ 102 103
= 17464 17465
+ 310 5
+ 17467 1
= 17468 17408
all 17469
spec 23 17 395
spec 17470 17 17471
spec 17466 17380 17472
subst 17425 17445 17428 17463 17473
subst 17425 17428 17394 17443 17474
refl 17421
law 17476
subst 17424 17420 17394 17475 17477
+ 14782 1
+ 102 17464
= 17479 17480
spec 17470 8867 17471
spec 17481 17380 17482
subst 17392 17421 17395 17478 17483
subst 17392 17395 17204 17419 17484
refl 17388
law 17486
subst 17391 17387 17204 17485 17487
+ 17382 1
+ 812 17479
= 17489 17490
spec 4702 8907 4703
spec 17491 17380 17492
subst 17386 17388 17205 17488 17493
* 17 3839
* 8867 3839
+ 17495 17496
* 102 3842
* 14781 3842
+ 17498 17499
= 17500 1
+ 17378 17496
+ 17382 17499
= 17503 17489
= 17499 1
+ 17378 17378
+ 17382 17382
= 17507 1
+ 8907 17378
+ 4330 17509
+ 14782 17382
+ 812 17511
= 17512 4659
= 17511 1
+ 4330 8909
+ 17 17515
spec 17407 8909 17413
+ 8867 17378
+ 17 17518
+ 14781 17382
+ 102 17520
= 17521 103
= 17520 1
+ 4330 8908
+ 17 17524
spec 17407 8908 17413
+ 17 17378
+ 17 17527
+ 102 17382
+ 102 17529
= 17530 103
spec 17407 8907 17413
refl 17528
law 17533
subst 17531 17527 17524 17532 17534
spec 17466 17378 17472
subst 17523 17528 17525 17535 17536
subst 17523 17525 17515 17526 17537
refl 17519
law 17539
subst 17522 17518 17515 17538 17540
spec 17481 17378 17482
subst 17514 17519 17516 17541 17542
subst 17514 17516 17379 17517 17543
refl 17510
law 17545
subst 17513 17509 17379 17544 17546
spec 17491 17378 17492
subst 17508 17510 17380 17547 17548
+ 17495 17495
+ 17498 17498
= 17551 1
+ 17378 17495
+ 17382 17498
= 17554 17489
= 17498 1
+ 4330 8867
+ 17 17557
spec 17407 8867 17413
* 17 1578
+ 10804 17560
* 102 51
* 102 3841
+ 17562 17563
= 17564 1
+ 17 17560
+ 102 17563
= 17567 103
= 17563 1
+ 4330 17
+ 17 17570
spec 17407 17 17413
+ 10804 10847
* 102 1580
+ 17562 17574
= 17575 1
+ 17 10847
+ 102 17574
= 17578 103
= 17574 1
+ 17 4330
+ 1 102
= 103 17582
spec 15 17 395
spec 17583 4330 17584
+ 17562 190
= 17586 1
+ 17 70
+ 102 190
= 17589 103
refl 17588
law 17591
subst 17590 70 4330 4729 17592
= 17586 4733
spec 53 17 395
refl 10848
law 17596
subst 17594 10804 17 17595 17597
subst 17587 17588 17581 17593 17598
* 102 250
+ 17562 4725
= 17600 17601
* 310 8
+ 404 750
= 17603 17604
all 17605
spec 74 17 395
spec 17606 51 17607
spec 17602 1 17608
subst 17580 10848 17581 17599 17609
subst 17580 17581 17570 17585 17610
refl 17577
law 17612
subst 17579 10847 17570 17611 17613
+ 1 17574
= 17575 17615
refl 17573
law 17617
subst 17616 10804 17 17595 17618
subst 17576 17577 17571 17614 17619
spec 17602 250 17608
subst 17569 17573 17571 17620 17621
subst 17569 17571 17557 17572 17622
refl 17566
law 17624
subst 17568 17560 17557 17623 17625
+ 1 17563
= 17564 17627
refl 17561
law 17629
subst 17628 10804 17 17595 17630
subst 17565 17566 17558 17626 17631
spec 17602 1578 17608
subst 17556 17561 17558 17632 17633
subst 17556 17558 17378 17559 17634
refl 17553
law 17636
subst 17555 17495 17378 17635 17637
+ 1 17498
= 17551 17639
refl 17550
law 17641
subst 17640 17495 17378 17635 17642
subst 17552 17553 17506 17638 17643
* 14781 1
+ 4725 4725
= 17645 17646
* 17467 1
+ 750 59
= 17648 17649
all 17650
spec 80 17 395
spec 17651 17 17652
spec 17647 3839 17653
subst 17505 17550 17506 17644 17654
subst 17505 17506 17380 17549 17655
refl 17502
law 17657
subst 17504 17496 17380 17656 17658
+ 1 17499
= 17500 17660
refl 17497
law 17662
subst 17661 17495 17378 17635 17663
subst 17501 17502 17381 17659 17664
* 14782 1
+ 4725 17645
= 17666 17667
spec 17651 8867 17652
spec 17668 3839 17669
subst 17377 17497 17381 17665 17670
subst 17377 17381 17205 17494 17671
refl 17374
law 17673
subst 17376 17368 17205 17672 17674
+ 1 17371
= 17372 17676
= 17370 1
+ 4753 17200
+ 802 17679
+ 4248 16594
+ 14823 4250
= 17681 17682
spec 17247 4753 17248
spec 17683 17200 17684
* 802 51
* 802 1578
+ 17686 17687
* 4248 51
* 4248 3841
+ 17689 17690
= 17691 1
+ 802 17687
+ 4248 17690
= 17694 4250
= 17690 1
+ 4753 802
+ 802 17697
spec 17683 802 17684
* 802 250
+ 17686 17700
* 4248 1580
+ 17689 17702
= 17703 1
+ 802 17700
+ 4248 17702
= 17706 4250
= 17702 1
+ 802 4753
spec 4690 4753 4691
+ 17686 4755
+ 17689 4599
= 17712 1
+ 802 4755
+ 4248 4599
= 17715 4250
refl 17714
law 17717
subst 17716 4755 4753 4796 17718
+ 1 4599
= 17712 17720
spec 53 802 395
refl 17711
law 17723
subst 17721 17686 802 17722 17724
subst 17713 17714 17709 17719 17725
* 4248 250
+ 17689 4790
= 17727 17728
* 602 8
* 602 1
+ 5117 17731
= 17730 17732
all 17733
spec 74 802 395
spec 17734 51 17735
spec 17729 1 17736
subst 17708 17711 17709 17726 17737
subst 17708 17709 17697 17710 17738
refl 17705
law 17740
subst 17707 17700 17697 17739 17741
+ 1 17702
= 17703 17743
refl 17701
law 17745
subst 17744 17686 802 17722 17746
subst 17704 17705 17698 17742 17747
spec 17729 250 17736
subst 17696 17701 17698 17748 17749
subst 17696 17698 17679 17699 17750
refl 17693
law 17752
subst 17695 17687 17679 17751 17753
+ 1 17690
= 17691 17755
refl 17688
law 17757
subst 17756 17686 802 17722 17758
subst 17692 17693 17680 17754 17759
spec 17729 1578 17736
subst 17678 17688 17680 17760 17761
subst 17678 17680 17202 17685 17762
refl 17369
law 17764
subst 17677 17367 17202 17763 17765
subst 17373 17374 17206 17675 17766
* 14783 1
+ 4790 17666
= 17768 17769
* 17332 1
+ 17731 59
= 17771 17772
all 17773
spec 80 802 395
spec 17774 8907 17775
spec 17770 3839 17776
subst 17199 17369 17206 17767 17777
subst 17199 17206 17027 17366 17778
refl 17196
law 17780
subst 17198 17191 17027 17779 17781
+ 1 17193
= 17194 17783
refl 17192
law 17785
subst 17784 10802 10798 10882 17786
subst 17195 17196 17028 17782 17787
* 14784 1
+ 70 17768
= 17789 17790
spec 10910 11755 10911
spec 17791 3839 17792
subst 17023 17192 17028 17788 17793
subst 17023 17028 16813 17190 17794
refl 17020
law 17796
subst 17022 17015 16813 17795 17797
+ 1 17017
= 17018 17799
refl 17016
law 17801
subst 17800 10802 10798 10882 17802
subst 17019 17020 16814 17798 17803
* 14785 1
+ 70 17789
= 17805 17806
spec 10910 11756 10911
spec 17807 3839 17808
subst 16808 17016 16814 17804 17809
subst 16808 16814 16547 17014 17810
refl 16805
law 17812
subst 16807 16800 16547 17811 17813
+ 1 16802
= 16803 17815
refl 16801
law 17817
subst 17816 10802 10798 10882 17818
subst 16804 16805 16548 17814 17819
* 14786 1
+ 70 17805
= 17821 17822
spec 10910 11757 10911
spec 17823 3839 17824
subst 16541 16801 16548 17820 17825
subst 16541 16548 14731 16799 17826
refl 16538
law 17828
subst 16540 16533 14731 17827 17829
+ 1 16535
= 16536 17831
refl 16534
law 17833
subst 17832 7458 3839 7503 17834
subst 16537 16538 16508 17830 17835
* 14787 1
+ 55 17821
= 17837 17838
spec 1882 14770 1883
spec 17839 3839 17840
subst 16507 16534 16508 17836 17841
subst 16507 16508 16437 16532 17842
refl 16504
law 17844
subst 16506 16499 16437 17843 17845
+ 1 16501
= 16502 17847
refl 16500
law 17849
subst 17848 7458 3839 7503 17850
subst 16503 16504 16438 17846 17851
* 14788 1
+ 55 17837
= 17853 17854
spec 1882 14771 1883
spec 17855 3839 17856
subst 16434 16500 16438 17852 17857
subst 16434 16438 16328 16498 17858
refl 16431
law 17860
subst 16433 16426 16328 17859 17861
+ 1 16428
= 16429 17863
refl 16427
law 17865
subst 17864 7458 3839 7503 17866
subst 16430 16431 16329 17862 17867
* 14789 1
+ 55 17853
= 17869 17870
spec 1882 14772 1883
spec 17871 3839 17872
subst 16322 16427 16329 17868 17873
subst 16322 16329 16180 16425 17874
refl 16319
law 17876
subst 16321 16314 16180 17875 17877
+ 1 16316
= 16317 17879
refl 16315
law 17881
subst 17880 7458 3839 7503 17882
subst 16318 16319 16181 17878 17883
* 14790 1
+ 55 17869
= 17885 17886
spec 1882 14773 1883
spec 17887 3839 17888
subst 16171 16315 16181 17884 17889
subst 16171 16181 15993 16313 17890
refl 16168
law 17892
subst 16170 16163 15993 17891 17893
+ 1 16165
= 16166 17895
refl 16164
law 17897
subst 17896 7458 3839 7503 17898
subst 16167 16168 15994 17894 17899
* 14791 1
+ 55 17885
= 17901 17902
spec 1882 14774 1883
spec 17903 3839 17904
subst 15981 16164 15994 17900 17905
subst 15981 15994 15767 16162 17906
refl 15978
law 17908
subst 15980 15973 15767 17907 17909
+ 1 15975
= 15976 17911
refl 15974
law 17913
subst 17912 7458 3839 7503 17914
subst 15977 15978 15768 17910 17915
* 14792 1
+ 55 17901
= 17917 17918
spec 1882 14775 1883
spec 17919 3839 17920
subst 15752 15974 15768 17916 17921
subst 15752 15768 15502 15972 17922
refl 15749
law 17924
subst 15751 15744 15502 17923 17925
+ 1 15746
= 15747 17927
refl 15745
law 17929
subst 17928 7458 3839 7503 17930
subst 15748 15749 15503 17926 17931
* 14793 1
+ 55 17917
= 17933 17934
spec 1882 14776 1883
spec 17935 3839 17936
subst 15484 15745 15503 17932 17937
subst 15484 15503 15198 15743 17938
refl 15481
law 17940
subst 15483 15476 15198 17939 17941
+ 1 15478
= 15479 17943
refl 15477
law 17945
subst 17944 7458 3839 7503 17946
subst 15480 15481 15199 17942 17947
* 14794 1
+ 55 17933
= 17949 17950
spec 1882 14777 1883
spec 17951 3839 17952
subst 15177 15477 15199 17948 17953
subst 15177 15199 14821 15475 17954
refl 15174
law 17956
subst 15176 15169 14821 17955 17957
+ 1 15171
= 15172 17959
refl 15170
law 17961
subst 17960 7458 3839 7503 17962
subst 15173 15174 14822 17958 17963
* 14795 1
+ 55 17949
= 17965 17966
spec 1882 14778 1883
spec 17967 3839 17968
subst 14797 15170 14822 17964 17969
subst 14797 14822 14767 15168 17970
* 14779 5653
* 14795 14671
= 17973 17965
= 14671 1
= 14671 13
refl 5653
law 17977
subst 17976 200 1489 2001 17978
subst 17975 1591 3839 7623 17979
refl 17972
law 17981
subst 17974 5653 3839 17980 17982
* 1 14671
= 14700 17984
= 14695 1
* 11062 3842
+ 51 102
+ 51 17988
+ 51 17989
* 17990 11062
= 17991 1
+ 51 11757
+ 51 17993
+ 51 17994
+ 51 17995
+ 51 17996
+ 51 17997
+ 3842 17998
+ 51 14785
+ 51 18000
+ 51 18001
+ 51 18002
+ 51 18003
+ 51 18004
+ 11062 18005
= 18006 1
+ 3841 17998
+ 51 18008
+ 11061 18005
+ 51 18010
= 18011 250
= 18010 1
+ 1580 17998
+ 51 18014
+ 11060 18005
+ 51 18016
= 18017 250
= 18016 1
+ 5 17998
+ 51 18020
+ 17 18005
+ 51 18022
= 18023 250
= 18022 1
+ 5 17997
+ 51 18026
+ 17 18004
+ 51 18028
= 18029 250
= 18028 1
+ 5 17996
+ 51 18032
+ 17 18003
+ 51 18034
= 18035 250
= 18034 1
+ 5 17995
+ 51 18038
+ 17 18002
+ 51 18040
= 18041 250
= 18040 1
+ 5 17994
+ 51 18044
+ 17 18001
+ 51 18046
= 18047 250
= 18046 1
+ 5 17993
+ 51 18050
+ 17 18000
+ 51 18052
= 18053 250
spec 11104 11757 11105
refl 18051
law 18056
subst 18054 18050 14771 18055 18057
spec 11104 17993 11105
subst 18049 18051 14772 18058 18059
refl 18045
law 18061
subst 18048 18044 14772 18060 18062
spec 11104 17994 11105
subst 18043 18045 14773 18063 18064
refl 18039
law 18066
subst 18042 18038 14773 18065 18067
spec 11104 17995 11105
subst 18037 18039 14774 18068 18069
refl 18033
law 18071
subst 18036 18032 14774 18070 18072
spec 11104 17996 11105
subst 18031 18033 14775 18073 18074
refl 18027
law 18076
subst 18030 18026 14775 18075 18077
spec 11104 17997 11105
subst 18025 18027 14776 18078 18079
refl 18021
law 18081
subst 18024 18020 14776 18080 18082
spec 11126 17998 11127
subst 18019 18021 14777 18083 18084
refl 18015
law 18086
subst 18018 18014 14777 18085 18087
spec 11135 17998 11136
subst 18013 18015 14778 18088 18089
refl 18009
law 18091
subst 18012 18008 14778 18090 18092
spec 11144 17998 11145
subst 18007 18009 14779 18093 18094
* 11061 3842
+ 7460 18096
* 17989 11062
+ 11165 18098
= 18099 1
+ 3842 18096
+ 11062 18098
= 18102 11142
= 18098 1
+ 51 11756
+ 51 18105
+ 51 18106
+ 3842 18107
+ 51 14784
+ 51 18109
+ 51 18110
+ 11062 18111
= 18112 1
+ 3841 18107
+ 51 18114
+ 11061 18111
+ 51 18116
= 18117 250
= 18116 1
+ 1580 18107
+ 51 18120
+ 11060 18111
+ 51 18122
= 18123 250
= 18122 1
+ 5 18107
+ 51 18126
+ 17 18111
+ 51 18128
= 18129 250
= 18128 1
+ 5 18106
+ 51 18132
+ 17 18110
+ 51 18134
= 18135 250
= 18134 1
+ 5 18105
+ 51 18138
+ 17 18109
+ 51 18140
= 18141 250
spec 11104 11756 11105
refl 18139
law 18144
subst 18142 18138 17993 18143 18145
spec 11104 18105 11105
subst 18137 18139 17994 18146 18147
refl 18133
law 18149
subst 18136 18132 17994 18148 18150
spec 11104 18106 11105
subst 18131 18133 17995 18151 18152
refl 18127
law 18154
subst 18130 18126 17995 18153 18155
spec 11126 18107 11127
subst 18125 18127 17996 18156 18157
refl 18121
law 18159
subst 18124 18120 17996 18158 18160
spec 11135 18107 11136
subst 18119 18121 17997 18161 18162
refl 18115
law 18164
subst 18118 18114 17997 18163 18165
spec 11144 18107 11145
subst 18113 18115 17998 18166 18167
* 11060 3842
+ 7460 18169
* 17988 11062
+ 11165 18171
= 18172 1
+ 3842 18169
+ 11062 18171
= 18175 11142
= 18171 1
+ 3842 11755
+ 11062 14783
= 18179 1
+ 3841 11755
+ 51 18181
+ 11061 14783
+ 51 18183
= 18184 250
= 18183 1
+ 1580 11755
+ 51 18187
+ 11060 14783
+ 51 18189
= 18190 250
spec 11126 11755 11127
refl 18188
law 18193
subst 18191 18187 18105 18192 18194
spec 11135 11755 11136
subst 18186 18188 18106 18195 18196
refl 18182
law 18198
subst 18185 18181 18106 18197 18199
spec 11144 11755 11145
subst 18180 18182 18107 18200 18201
+ 7460 10805
* 102 11062
+ 11165 18204
= 18205 1
+ 3842 10805
+ 11062 18204
= 18208 11142
= 18204 1
+ 102 4250
+ 4248 103
= 18211 18212
spec 17411 802 17412
spec 18213 8867 18214
* 102 11061
+ 17562 18216
= 18217 1
+ 102 18216
= 18219 103
= 18216 1
spec 18213 17 18214
* 102 11060
+ 17562 18223
= 18224 1
+ 102 18223
= 18226 103
= 18223 1
spec 17583 802 17584
+ 17562 186
= 18230 1
+ 102 186
= 18232 103
refl 10836
law 18234
subst 18233 69 802 4735 18235
= 18230 5325
refl 10833
law 18238
subst 18237 10804 17 17595 18239
subst 18231 10836 12219 18236 18240
spec 17602 5 17608
subst 18228 10833 12219 18241 18242
subst 18228 12219 4126 18229 18243
refl 10829
law 18245
subst 18227 10825 4126 18244 18246
+ 1 18223
= 18224 18248
refl 10826
law 18250
subst 18249 10804 17 17595 18251
subst 18225 10829 4137 18247 18252
spec 17602 1580 17608
subst 18221 10826 4137 18253 18254
subst 18221 4137 11366 18222 18255
refl 10820
law 18257
subst 18220 10816 11366 18256 18258
+ 1 18216
= 18217 18260
refl 10817
law 18262
subst 18261 10804 17 17595 18263
subst 18218 10820 11793 18259 18264
spec 17602 3841 17608
subst 18210 10817 11793 18265 18266
subst 18210 11793 11755 18215 18267
refl 18207
law 18269
subst 18209 10805 11755 18268 18270
+ 1 18204
= 18205 18272
refl 18203
law 18274
subst 18273 7460 3842 11218 18275
subst 18206 18207 18178 18271 18276
* 17988 1
+ 55 4725
= 18278 18279
spec 1882 17 1883
spec 18280 3842 18281
subst 18177 18203 18178 18277 18282
subst 18177 18178 18107 18202 18283
refl 18174
law 18285
subst 18176 18169 18107 18284 18286
+ 1 18171
= 18172 18288
refl 18170
law 18290
subst 18289 7460 3842 11218 18291
subst 18173 18174 18108 18287 18292
* 17989 1
+ 55 18278
= 18294 18295
spec 1882 11060 1883
spec 18296 3842 18297
subst 18104 18170 18108 18293 18298
subst 18104 18108 17998 18168 18299
refl 18101
law 18301
subst 18103 18096 17998 18300 18302
+ 1 18098
= 18099 18304
refl 18097
law 18306
subst 18305 7460 3842 11218 18307
subst 18100 18101 17999 18303 18308
* 17990 1
+ 55 18294
= 18310 18311
spec 1882 11061 1883
spec 18312 3842 18313
subst 17992 18097 17999 18309 18314
subst 17992 17999 14779 18095 18315
* 11062 14671
* 17990 14659
= 18318 18310
= 14659 1
= 14659 42
refl 14671
law 18322
subst 18321 200 1489 2001 18323
subst 18320 7611 3842 11260 18324
refl 18317
law 18326
subst 18319 14671 3842 18325 18327
* 1 14659
= 14695 18329
= 14672 1
+ 1489 102
= 18332 1
+ 1488 102
+ 51 18334
= 18335 250
spec 1579 17 1586
refl 11253
law 18338
subst 18336 11252 11061 18337 18339
spec 1593 17 1594
subst 18333 11253 11062 18340 18341
= 14672 17582
refl 14659
law 18344
subst 18343 200 1489 2001 18345
subst 18331 11248 11062 18342 18346
refl 14683
law 18348
subst 18330 14659 11062 18347 18349
subst 17986 18317 17987 18328 18350
subst 17986 17987 14779 18316 18351
refl 14693
law 18353
subst 17985 14683 14779 18352 18354
subst 14769 17972 14780 17983 18355
subst 14769 14780 14767 17971 18356
subst 14768 14693 14767 18357 18354
+ 4330 11333
+ 64 18359
+ 1 18360
+ 1 18361
+ 1 18362
+ 1 18363
+ 1 18364
+ 1 18365
+ 51 18366
+ 51 18367
+ 51 18368
+ 51 18369
+ 51 18370
+ 51 18371
+ 51 18372
+ 51 18373
+ 51 18374
+ 51 18375
+ 51 18376
+ 51 18377
+ 51 18378
+ 51 18379
+ 51 18380
+ 51 18381
+ 51 18382
+ 51 18383
+ 51 18384
+ 51 18385
+ 51 18386
+ 51 18387
+ 51 18388
+ 51 18389
+ 51 18390
+ 51 18391
+ 51 18392
+ 802 11755
+ 5 18394
+ 5 18395
+ 5 18396
+ 4330 18397
+ 4330 18398
+ 4753 18399
+ 64 18400
+ 64 18401
+ 1 18402
+ 1 18403
+ 1 18404
+ 18393 18405
+ 4248 14826
+ 17 18407
+ 17 18408
+ 17 18409
+ 17 18410
+ 17 18411
+ 17 18412
+ 812 18413
+ 802 18414
+ 5 18415
+ 5 18416
+ 5 18417
+ 5 18418
+ 5 18419
+ 5 18420
+ 51 18421
+ 51 18422
+ 51 18423
+ 51 18424
+ 51 18425
+ 51 18426
+ 51 18427
+ 51 18428
+ 51 18429
+ 51 18430
+ 51 18431
+ 51 18432
+ 51 18433
+ 51 18434
+ 51 18435
+ 51 18436
+ 51 18437
+ 51 18438
+ 51 18439
+ 51 18440
+ 51 18441
+ 51 18442
+ 51 18443
+ 51 18444
+ 51 18445
+ 51 18446
+ 51 18447
+ 4248 14783
+ 17 18449
+ 17 18450
+ 17 18451
+ 812 18452
+ 812 18453
+ 14823 18454
+ 802 18455
+ 802 18456
+ 5 18457
+ 5 18458
+ 5 18459
+ 18448 18460
= 18461 1
+ 18392 18405
+ 51 18463
+ 18447 18460
+ 51 18465
= 18466 250
= 18465 1
+ 18391 18405
+ 51 18469
+ 18446 18460
+ 51 18471
= 18472 250
= 18471 1
+ 18390 18405
+ 51 18475
+ 18445 18460
+ 51 18477
= 18478 250
= 18477 1
+ 18389 18405
+ 51 18481
+ 18444 18460
+ 51 18483
= 18484 250
= 18483 1
+ 18388 18405
+ 51 18487
+ 18443 18460
+ 51 18489
= 18490 250
= 18489 1
+ 18387 18405
+ 51 18493
+ 18442 18460
+ 51 18495
= 18496 250
= 18495 1
+ 18386 18405
+ 51 18499
+ 18441 18460
+ 51 18501
= 18502 250
= 18501 1
+ 18385 18405
+ 51 18505
+ 18440 18460
+ 51 18507
= 18508 250
= 18507 1
+ 18384 18405
+ 51 18511
+ 18439 18460
+ 51 18513
= 18514 250
= 18513 1
+ 18383 18405
+ 51 18517
+ 18438 18460
+ 51 18519
= 18520 250
= 18519 1
+ 18382 18405
+ 51 18523
+ 18437 18460
+ 51 18525
= 18526 250
= 18525 1
+ 18381 18405
+ 51 18529
+ 18436 18460
+ 51 18531
= 18532 250
= 18531 1
+ 18380 18405
+ 51 18535
+ 18435 18460
+ 51 18537
= 18538 250
= 18537 1
+ 18379 18405
+ 51 18541
+ 18434 18460
+ 51 18543
= 18544 250
= 18543 1
+ 18378 18405
+ 51 18547
+ 18433 18460
+ 51 18549
= 18550 250
= 18549 1
+ 18377 18405
+ 51 18553
+ 18432 18460
+ 51 18555
= 18556 250
= 18555 1
+ 18376 18405
+ 51 18559
+ 18431 18460
+ 51 18561
= 18562 250
= 18561 1
+ 18375 18405
+ 51 18565
+ 18430 18460
+ 51 18567
= 18568 250
= 18567 1
+ 18374 18405
+ 51 18571
+ 18429 18460
+ 51 18573
= 18574 250
= 18573 1
+ 18373 18405
+ 51 18577
+ 18428 18460
+ 51 18579
= 18580 250
= 18579 1
+ 18372 18405
+ 51 18583
+ 18427 18460
+ 51 18585
= 18586 250
= 18585 1
+ 18371 18405
+ 51 18589
+ 18426 18460
+ 51 18591
= 18592 250
= 18591 1
+ 18370 18405
+ 51 18595
+ 18425 18460
+ 51 18597
= 18598 250
= 18597 1
+ 18369 18405
+ 51 18601
+ 18424 18460
+ 51 18603
= 18604 250
= 18603 1
+ 18368 18405
+ 51 18607
+ 18423 18460
+ 51 18609
= 18610 250
= 18609 1
+ 18367 18405
+ 51 18613
+ 18422 18460
+ 51 18615
= 18616 250
= 18615 1
+ 18366 18405
+ 51 18619
+ 18421 18460
+ 51 18621
= 18622 250
= 18621 1
+ 18365 18405
+ 1 18625
+ 18420 18460
+ 5 18627
= 18628 8
= 18627 1
+ 18364 18405
+ 1 18631
+ 18419 18460
+ 5 18633
= 18634 8
= 18633 1
+ 18363 18405
+ 1 18637
+ 18418 18460
+ 5 18639
= 18640 8
= 18639 1
+ 18362 18405
+ 1 18643
+ 18417 18460
+ 5 18645
= 18646 8
= 18645 1
+ 18361 18405
+ 1 18649
+ 18416 18460
+ 5 18651
= 18652 8
= 18651 1
+ 18360 18405
+ 1 18655
+ 18415 18460
+ 5 18657
= 18658 8
= 18657 1
+ 1 14730
+ 1 18661
+ 1 18662
+ 64 18663
+ 5 14847
+ 5 18665
+ 5 18666
+ 802 18667
= 18668 1
+ 64 18662
+ 1 18670
+ 802 18666
+ 5 18672
= 18673 8
= 18672 1
+ 64 18661
+ 1 18676
+ 802 18665
+ 5 18678
= 18679 8
spec 4247 14730 4255
refl 18677
law 18682
subst 18680 18676 14732 18681 18683
spec 4247 18661 4255
subst 18675 18677 14733 18684 18685
refl 18671
law 18687
subst 18674 18670 14733 18686 18688
spec 4247 18662 4255
subst 18669 18671 14734 18689 18690
+ 18359 18405
+ 64 18692
+ 18414 18460
+ 802 18694
= 18695 4140
= 18694 1
+ 4753 14726
+ 64 18698
+ 64 18699
+ 1 18700
+ 1 18701
+ 1 18702
+ 4330 18703
+ 14823 14843
+ 802 18705
+ 802 18706
+ 5 18707
+ 5 18708
+ 5 18709
+ 812 18710
= 18711 1
+ 4330 18702
+ 1 18713
+ 812 18709
+ 5 18715
= 18716 8
= 18715 1
+ 4330 18701
+ 1 18719
+ 812 18708
+ 5 18721
= 18722 8
= 18721 1
+ 4330 18700
+ 1 18725
+ 812 18707
+ 5 18727
= 18728 8
= 18727 1
+ 4330 18699
+ 64 18731
+ 812 18706
+ 802 18733
= 18734 4140
= 18733 1
+ 4330 18698
+ 64 18737
+ 812 18705
+ 802 18739
= 18740 4140
+ 812 16594
+ 14823 4659
= 18742 18743
spec 4680 4753 4681
spec 18744 14726 18745
refl 18738
law 18747
subst 18741 18737 14728 18746 18748
spec 4674 18698 4682
subst 18736 18738 14729 18749 18750
refl 18732
law 18752
subst 18735 18731 14729 18751 18753
spec 4674 18699 4682
subst 18730 18732 14730 18754 18755
refl 18726
law 18757
subst 18729 18725 14730 18756 18758
+ 812 8
+ 5 4659
= 18760 18761
spec 4680 1 4681
spec 18762 18700 18763
subst 18724 18726 18661 18759 18764
refl 18720
law 18766
subst 18723 18719 18661 18765 18767
spec 18762 18701 18763
subst 18718 18720 18662 18768 18769
refl 18714
law 18771
subst 18717 18713 18662 18770 18772
spec 18762 18702 18763
subst 18712 18714 18663 18773 18774
+ 11333 18405
+ 4330 18776
+ 18413 18460
+ 812 18778
= 18779 4659
= 18778 1
+ 4753 16564
+ 64 18782
+ 64 18783
+ 1 18784
+ 1 18785
+ 1 18786
+ 5 18787
+ 14823 16571
+ 802 18789
+ 802 18790
+ 5 18791
+ 5 18792
+ 5 18793
+ 17 18794
= 18795 1
+ 5 18786
+ 1 18797
+ 17 18793
+ 5 18799
= 18800 8
= 18799 1
+ 5 18785
+ 1 18803
+ 17 18792
+ 5 18805
= 18806 8
= 18805 1
+ 5 18784
+ 1 18809
+ 17 18791
+ 5 18811
= 18812 8
= 18811 1
+ 5 18783
+ 64 18815
+ 17 18790
+ 802 18817
= 18818 4140
= 18817 1
+ 5 18782
+ 64 18821
+ 17 18789
+ 802 18823
= 18824 4140
= 18823 1
+ 4753 16597
+ 14823 16599
= 18828 16594
refl 18827
law 18830
subst 18829 16597 14726 16617 18831
spec 16628 16564 16629
subst 18826 18827 18698 18832 18833
refl 18822
law 18835
subst 18825 18821 18698 18834 18836
spec 4143 18782 4149
subst 18820 18822 18699 18837 18838
refl 18816
law 18840
subst 18819 18815 18699 18839 18841
spec 4143 18783 4149
subst 18814 18816 18700 18842 18843
refl 18810
law 18845
subst 18813 18809 18700 18844 18846
spec 32 18784 4262
subst 18808 18810 18701 18847 18848
refl 18804
law 18850
subst 18807 18803 18701 18849 18851
spec 32 18785 4262
subst 18802 18804 18702 18852 18853
refl 18798
law 18855
subst 18801 18797 18702 18854 18856
spec 32 18786 4262
subst 18796 18798 18703 18857 18858
+ 11332 18405
+ 5 18860
+ 18412 18460
+ 17 18862
= 18863 25
= 18862 1
+ 4753 16649
+ 64 18866
+ 64 18867
+ 1 18868
+ 1 18869
+ 1 18870
+ 5 18871
+ 14823 16656
+ 802 18873
+ 802 18874
+ 5 18875
+ 5 18876
+ 5 18877
+ 17 18878
= 18879 1
+ 5 18870
+ 1 18881
+ 17 18877
+ 5 18883
= 18884 8
= 18883 1
+ 5 18869
+ 1 18887
+ 17 18876
+ 5 18889
= 18890 8
= 18889 1
+ 5 18868
+ 1 18893
+ 17 18875
+ 5 18895
= 18896 8
= 18895 1
+ 5 18867
+ 64 18899
+ 17 18874
+ 802 18901
= 18902 4140
= 18901 1
+ 5 18866
+ 64 18905
+ 17 18873
+ 802 18907
= 18908 4140
= 18907 1
+ 4753 16681
+ 14823 16683
= 18912 16594
refl 18911
law 18914
subst 18913 16681 16564 16697 18915
spec 16628 16649 16629
subst 18910 18911 18782 18916 18917
refl 18906
law 18919
subst 18909 18905 18782 18918 18920
spec 4143 18866 4149
subst 18904 18906 18783 18921 18922
refl 18900
law 18924
subst 18903 18899 18783 18923 18925
spec 4143 18867 4149
subst 18898 18900 18784 18926 18927
refl 18894
law 18929
subst 18897 18893 18784 18928 18930
spec 32 18868 4262
subst 18892 18894 18785 18931 18932
refl 18888
law 18934
subst 18891 18887 18785 18933 18935
spec 32 18869 4262
subst 18886 18888 18786 18936 18937
refl 18882
law 18939
subst 18885 18881 18786 18938 18940
spec 32 18870 4262
subst 18880 18882 18787 18941 18942
+ 11331 18405
+ 5 18944
+ 18411 18460
+ 17 18946
= 18947 25
= 18946 1
+ 4753 16543
+ 64 18950
+ 64 18951
+ 1 18952
+ 1 18953
+ 1 18954
+ 5 18955
+ 14823 16550
+ 802 18957
+ 802 18958
+ 5 18959
+ 5 18960
+ 5 18961
+ 17 18962
= 18963 1
+ 5 18954
+ 1 18965
+ 17 18961
+ 5 18967
= 18968 8
= 18967 1
+ 5 18953
+ 1 18971
+ 17 18960
+ 5 18973
= 18974 8
= 18973 1
+ 5 18952
+ 1 18977
+ 17 18959
+ 5 18979
= 18980 8
= 18979 1
+ 5 18951
+ 64 18983
+ 17 18958
+ 802 18985
= 18986 4140
= 18985 1
+ 5 18950
+ 64 18989
+ 17 18957
+ 802 18991
= 18992 4140
= 18991 1
+ 4753 16742
+ 14823 16744
= 18996 16594
refl 18995
law 18998
subst 18997 16742 16649 16758 18999
spec 16628 16543 16629
subst 18994 18995 18866 19000 19001
refl 18990
law 19003
subst 18993 18989 18866 19002 19004
spec 4143 18950 4149
subst 18988 18990 18867 19005 19006
refl 18984
law 19008
subst 18987 18983 18867 19007 19009
spec 4143 18951 4149
subst 18982 18984 18868 19010 19011
refl 18978
law 19013
subst 18981 18977 18868 19012 19014
spec 32 18952 4262
subst 18976 18978 18869 19015 19016
refl 18972
law 19018
subst 18975 18971 18869 19017 19019
spec 32 18953 4262
subst 18970 18972 18870 19020 19021
refl 18966
law 19023
subst 18969 18965 18870 19022 19024
spec 32 18954 4262
subst 18964 18966 18871 19025 19026
+ 11330 18405
+ 5 19028
+ 18410 18460
+ 17 19030
= 19031 25
= 19030 1
+ 4753 16829
+ 64 19034
+ 64 19035
+ 1 19036
+ 1 19037
+ 1 19038
+ 5 19039
+ 14823 16835
+ 802 19041
+ 802 19042
+ 5 19043
+ 5 19044
+ 5 19045
+ 17 19046
= 19047 1
+ 5 19038
+ 1 19049
+ 17 19045
+ 5 19051
= 19052 8
= 19051 1
+ 5 19037
+ 1 19055
+ 17 19044
+ 5 19057
= 19058 8
= 19057 1
+ 5 19036
+ 1 19061
+ 17 19043
+ 5 19063
= 19064 8
= 19063 1
+ 5 19035
+ 64 19067
+ 17 19042
+ 802 19069
= 19070 4140
= 19069 1
+ 5 19034
+ 64 19073
+ 17 19041
+ 802 19075
= 19076 4140
= 19075 1
+ 4753 16853
+ 14823 16855
= 19080 16594
refl 19079
law 19082
subst 19081 16853 16543 16869 19083
spec 16628 16829 16629
subst 19078 19079 18950 19084 19085
refl 19074
law 19087
subst 19077 19073 18950 19086 19088
spec 4143 19034 4149
subst 19072 19074 18951 19089 19090
refl 19068
law 19092
subst 19071 19067 18951 19091 19093
spec 4143 19035 4149
subst 19066 19068 18952 19094 19095
refl 19062
law 19097
subst 19065 19061 18952 19096 19098
spec 32 19036 4262
subst 19060 19062 18953 19099 19100
refl 19056
law 19102
subst 19059 19055 18953 19101 19103
spec 32 19037 4262
subst 19054 19056 18954 19104 19105
refl 19050
law 19107
subst 19053 19049 18954 19106 19108
spec 32 19038 4262
subst 19048 19050 18955 19109 19110
+ 11329 18405
+ 5 19112
+ 18409 18460
+ 17 19114
= 19115 25
= 19114 1
+ 4753 16892
+ 64 19118
+ 64 19119
+ 1 19120
+ 1 19121
+ 1 19122
+ 5 19123
+ 14823 16898
+ 802 19125
+ 802 19126
+ 5 19127
+ 5 19128
+ 5 19129
+ 17 19130
= 19131 1
+ 5 19122
+ 1 19133
+ 17 19129
+ 5 19135
= 19136 8
= 19135 1
+ 5 19121
+ 1 19139
+ 17 19128
+ 5 19141
= 19142 8
= 19141 1
+ 5 19120
+ 1 19145
+ 17 19127
+ 5 19147
= 19148 8
= 19147 1
+ 5 19119
+ 64 19151
+ 17 19126
+ 802 19153
= 19154 4140
= 19153 1
+ 5 19118
+ 64 19157
+ 17 19125
+ 802 19159
= 19160 4140
= 19159 1
+ 4753 16916
+ 14823 16918
= 19164 16594
refl 19163
law 19166
subst 19165 16916 16829 16932 19167
spec 16628 16892 16629
subst 19162 19163 19034 19168 19169
refl 19158
law 19171
subst 19161 19157 19034 19170 19172
spec 4143 19118 4149
subst 19156 19158 19035 19173 19174
refl 19152
law 19176
subst 19155 19151 19035 19175 19177
spec 4143 19119 4149
subst 19150 19152 19036 19178 19179
refl 19146
law 19181
subst 19149 19145 19036 19180 19182
spec 32 19120 4262
subst 19144 19146 19037 19183 19184
refl 19140
law 19186
subst 19143 19139 19037 19185 19187
spec 32 19121 4262
subst 19138 19140 19038 19188 19189
refl 19134
law 19191
subst 19137 19133 19038 19190 19192
spec 32 19122 4262
subst 19132 19134 19039 19193 19194
+ 11328 18405
+ 5 19196
+ 18408 18460
+ 17 19198
= 19199 25
= 19198 1
+ 4753 16810
+ 64 19202
+ 64 19203
+ 1 19204
+ 1 19205
+ 1 19206
+ 5 19207
+ 14823 16816
+ 802 19209
+ 802 19210
+ 5 19211
+ 5 19212
+ 5 19213
+ 17 19214
= 19215 1
+ 5 19206
+ 1 19217
+ 17 19213
+ 5 19219
= 19220 8
= 19219 1
+ 5 19205
+ 1 19223
+ 17 19212
+ 5 19225
= 19226 8
= 19225 1
+ 5 19204
+ 1 19229
+ 17 19211
+ 5 19231
= 19232 8
= 19231 1
+ 5 19203
+ 64 19235
+ 17 19210
+ 802 19237
= 19238 4140
= 19237 1
+ 5 19202
+ 64 19241
+ 17 19209
+ 802 19243
= 19244 4140
= 19243 1
+ 4753 16966
+ 14823 16968
= 19248 16594
refl 19247
law 19250
subst 19249 16966 16892 16982 19251
spec 16628 16810 16629
subst 19246 19247 19118 19252 19253
refl 19242
law 19255
subst 19245 19241 19118 19254 19256
spec 4143 19202 4149
subst 19240 19242 19119 19257 19258
refl 19236
law 19260
subst 19239 19235 19119 19259 19261
spec 4143 19203 4149
subst 19234 19236 19120 19262 19263
refl 19230
law 19265
subst 19233 19229 19120 19264 19266
spec 32 19204 4262
subst 19228 19230 19121 19267 19268
refl 19224
law 19270
subst 19227 19223 19121 19269 19271
spec 32 19205 4262
subst 19222 19224 19122 19272 19273
refl 19218
law 19275
subst 19221 19217 19122 19274 19276
spec 32 19206 4262
subst 19216 19218 19123 19277 19278
+ 11327 18405
+ 5 19280
+ 18407 18460
+ 17 19282
= 19283 25
= 19282 1
+ 5 14714
+ 5 19286
+ 5 19287
+ 4330 19288
+ 4330 19289
+ 4753 19290
+ 64 19291
+ 64 19292
+ 1 19293
+ 1 19294
+ 1 19295
+ 802 19296
+ 17 14831
+ 17 19298
+ 17 19299
+ 812 19300
+ 812 19301
+ 14823 19302
+ 802 19303
+ 802 19304
+ 5 19305
+ 5 19306
+ 5 19307
+ 4248 19308
= 19309 1
+ 802 19295
+ 1 19311
+ 4248 19307
+ 5 19313
= 19314 8
= 19313 1
+ 802 19294
+ 1 19317
+ 4248 19306
+ 5 19319
= 19320 8
= 19319 1
+ 802 19293
+ 1 19323
+ 4248 19305
+ 5 19325
= 19326 8
= 19325 1
+ 802 19292
+ 64 19329
+ 4248 19304
+ 802 19331
= 19332 4140
= 19331 1
+ 802 19291
+ 64 19335
+ 4248 19303
+ 802 19337
= 19338 4140
= 19337 1
+ 802 19290
+ 4753 19341
+ 4248 19302
+ 14823 19343
= 19344 16594
= 19343 1
+ 802 19289
+ 4330 19347
+ 4248 19301
+ 812 19349
= 19350 4659
= 19349 1
+ 802 19288
+ 4330 19353
+ 4248 19300
+ 812 19355
= 19356 4659
= 19355 1
+ 802 19287
+ 5 19359
+ 4248 19299
+ 17 19361
= 19362 25
= 19361 1
+ 802 19286
+ 5 19365
+ 4248 19298
+ 17 19367
= 19368 25
+ 4248 25
+ 17 4250
= 19370 19371
spec 17247 5 17248
spec 19372 14714 19373
refl 19366
law 19375
subst 19369 19365 14716 19374 19376
spec 19372 19286 19373
subst 19364 19366 14717 19377 19378
refl 19360
law 19380
subst 19363 19359 14717 19379 19381
spec 19372 19287 19373
subst 19358 19360 14718 19382 19383
refl 19354
law 19385
subst 19357 19353 14718 19384 19386
spec 17242 19288 17249
subst 19352 19354 16809 19387 19388
refl 19348
law 19390
subst 19351 19347 16809 19389 19391
spec 17242 19289 17249
subst 19346 19348 16810 19392 19393
refl 19342
law 19395
subst 19345 19341 16810 19394 19396
spec 17683 19290 17684
subst 19340 19342 19202 19397 19398
refl 19336
law 19400
subst 19339 19335 19202 19399 19401
+ 4248 4140
= 19403 4996
spec 17247 64 17248
spec 19404 19291 19405
subst 19334 19336 19203 19402 19406
refl 19330
law 19408
subst 19333 19329 19203 19407 19409
spec 19404 19292 19405
subst 19328 19330 19204 19410 19411
refl 19324
law 19413
subst 19327 19323 19204 19412 19414
spec 17247 1 17248
spec 4252 19293 19416
subst 19322 19324 19205 19415 19417
refl 19318
law 19419
subst 19321 19317 19205 19418 19420
spec 4252 19294 19416
subst 19316 19318 19206 19421 19422
refl 19312
law 19424
subst 19315 19311 19206 19423 19425
spec 4252 19295 19416
subst 19310 19312 19207 19426 19427
+ 8910 18405
+ 802 19429
+ 14826 18460
+ 4248 19431
= 19432 4250
= 19431 1
+ 4330 8917
+ 4330 19435
+ 4753 19436
+ 64 19437
+ 64 19438
+ 1 19439
+ 1 19440
+ 1 19441
+ 17 19442
+ 4248 14828
+ 4248 19444
+ 17 19445
+ 17 19446
+ 17 19447
+ 812 19448
+ 812 19449
+ 14823 19450
+ 802 19451
+ 802 19452
+ 5 19453
+ 5 19454
+ 5 19455
+ 102 19456
= 19457 1
+ 17 19441
+ 1 19459
+ 102 19455
+ 5 19461
= 19462 8
= 19461 1
+ 17 19440
+ 1 19465
+ 102 19454
+ 5 19467
= 19468 8
= 19467 1
+ 17 19439
+ 1 19471
+ 102 19453
+ 5 19473
= 19474 8
= 19473 1
+ 17 19438
+ 64 19477
+ 102 19452
+ 802 19479
= 19480 4140
= 19479 1
+ 17 19437
+ 64 19483
+ 102 19451
+ 802 19485
= 19486 4140
= 19485 1
+ 17 19436
+ 4753 19489
+ 102 19450
+ 14823 19491
= 19492 16594
= 19491 1
+ 17 19435
+ 4330 19495
+ 102 19449
+ 812 19497
= 19498 4659
= 19497 1
+ 17 8917
+ 4330 19501
+ 102 19448
+ 812 19503
= 19504 4659
= 19503 1
+ 17 8916
+ 5 19507
+ 102 19447
+ 17 19509
= 19510 25
= 19509 1
+ 17 8915
+ 5 19513
+ 102 19446
+ 17 19515
= 19516 25
= 19515 1
+ 17 8914
+ 5 19519
+ 102 19445
+ 17 19521
= 19522 25
= 19521 1
+ 17 8913
+ 802 19525
+ 102 19444
+ 4248 19527
= 19528 4250
spec 18213 8912 18214
refl 19526
law 19531
subst 19529 19525 14713 19530 19532
spec 18213 8913 18214
subst 19524 19526 14714 19533 19534
refl 19520
law 19536
subst 19523 19519 14714 19535 19537
+ 102 25
+ 17 103
= 19539 19540
spec 17411 5 17412
spec 19541 8914 19542
subst 19518 19520 19286 19538 19543
refl 19514
law 19545
subst 19517 19513 19286 19544 19546
spec 19541 8915 19542
subst 19512 19514 19287 19547 19548
refl 19508
law 19550
subst 19511 19507 19287 19549 19551
spec 19541 8916 19542
subst 19506 19508 19288 19552 19553
refl 19502
law 19555
subst 19505 19501 19288 19554 19556
spec 17407 8917 17413
subst 19500 19502 19289 19557 19558
refl 19496
law 19560
subst 19499 19495 19289 19559 19561
spec 17407 19435 17413
subst 19494 19496 19290 19562 19563
refl 19490
law 19565
subst 19493 19489 19290 19564 19566
+ 102 16594
+ 14823 103
= 19568 19569
spec 17411 4753 17412
spec 19570 19436 19571
subst 19488 19490 19291 19567 19572
refl 19484
law 19574
subst 19487 19483 19291 19573 19575
+ 102 4140
+ 802 103
= 19577 19578
spec 17411 64 17412
spec 19579 19437 19580
subst 19482 19484 19292 19576 19581
refl 19478
law 19583
subst 19481 19477 19292 19582 19584
spec 19579 19438 19580
subst 19476 19478 19293 19585 19586
refl 19472
law 19588
subst 19475 19471 19293 19587 19589
spec 17411 1 17412
spec 4146 19439 19591
subst 19470 19472 19294 19590 19592
refl 19466
law 19594
subst 19469 19465 19294 19593 19595
spec 4146 19440 19591
subst 19464 19466 19295 19596 19597
refl 19460
law 19599
subst 19463 19459 19295 19598 19600
spec 4146 19441 19591
subst 19458 19460 19296 19601 19602
+ 8909 18405
+ 17 19604
+ 14825 18460
+ 102 19606
= 19607 103
= 19606 1
+ 802 11626
+ 5 19610
+ 5 19611
+ 5 19612
+ 4330 19613
+ 4330 19614
+ 4753 19615
+ 64 19616
+ 64 19617
+ 1 19618
+ 1 19619
+ 1 19620
+ 17 19621
+ 4248 14827
+ 4248 19623
+ 17 19624
+ 17 19625
+ 17 19626
+ 812 19627
+ 812 19628
+ 14823 19629
+ 802 19630
+ 802 19631
+ 5 19632
+ 5 19633
+ 5 19634
+ 102 19635
= 19636 1
+ 17 19620
+ 1 19638
+ 102 19634
+ 5 19640
= 19641 8
= 19640 1
+ 17 19619
+ 1 19644
+ 102 19633
+ 5 19646
= 19647 8
= 19646 1
+ 17 19618
+ 1 19650
+ 102 19632
+ 5 19652
= 19653 8
= 19652 1
+ 17 19617
+ 64 19656
+ 102 19631
+ 802 19658
= 19659 4140
= 19658 1
+ 17 19616
+ 64 19662
+ 102 19630
+ 802 19664
= 19665 4140
= 19664 1
+ 17 19615
+ 4753 19668
+ 102 19629
+ 14823 19670
= 19671 16594
= 19670 1
+ 17 19614
+ 4330 19674
+ 102 19628
+ 812 19676
= 19677 4659
= 19676 1
+ 17 19613
+ 4330 19680
+ 102 19627
+ 812 19682
= 19683 4659
= 19682 1
+ 17 19612
+ 5 19686
+ 102 19626
+ 17 19688
= 19689 25
= 19688 1
+ 17 19611
+ 5 19692
+ 102 19625
+ 17 19694
= 19695 25
= 19694 1
+ 17 19610
+ 5 19698
+ 102 19624
+ 17 19700
= 19701 25
= 19700 1
+ 802 11638
+ 102 19623
+ 4248 19705
= 19706 4250
spec 18213 8911 18214
refl 19704
law 19709
subst 19707 11638 8913 19708 19710
spec 18213 11626 18214
subst 19703 19704 8914 19711 19712
refl 19699
law 19714
subst 19702 19698 8914 19713 19715
spec 19541 19610 19542
subst 19697 19699 8915 19716 19717
refl 19693
law 19719
subst 19696 19692 8915 19718 19720
spec 19541 19611 19542
subst 19691 19693 8916 19721 19722
refl 19687
law 19724
subst 19690 19686 8916 19723 19725
spec 19541 19612 19542
subst 19685 19687 8917 19726 19727
refl 19681
law 19729
subst 19684 19680 8917 19728 19730
spec 17407 19613 17413
subst 19679 19681 19435 19731 19732
refl 19675
law 19734
subst 19678 19674 19435 19733 19735
spec 17407 19614 17413
subst 19673 19675 19436 19736 19737
refl 19669
law 19739
subst 19672 19668 19436 19738 19740
spec 19570 19615 19571
subst 19667 19669 19437 19741 19742
refl 19663
law 19744
subst 19666 19662 19437 19743 19745
spec 19579 19616 19580
subst 19661 19663 19438 19746 19747
refl 19657
law 19749
subst 19660 19656 19438 19748 19750
spec 19579 19617 19580
subst 19655 19657 19439 19751 19752
refl 19651
law 19754
subst 19654 19650 19439 19753 19755
spec 4146 19618 19591
subst 19649 19651 19440 19756 19757
refl 19645
law 19759
subst 19648 19644 19440 19758 19760
spec 4146 19619 19591
subst 19643 19645 19441 19761 19762
refl 19639
law 19764
subst 19642 19638 19441 19763 19765
spec 4146 19620 19591
subst 19637 19639 19442 19766 19767
+ 8908 18405
+ 17 19769
+ 14824 18460
+ 102 19771
= 19772 103
= 19771 1
+ 802 11327
+ 5 19775
+ 5 19776
+ 5 19777
+ 4330 19778
+ 4330 19779
+ 4753 19780
+ 64 19781
+ 64 19782
+ 1 19783
+ 1 19784
+ 1 19785
+ 17 19786
+ 4248 18407
+ 17 19788
+ 17 19789
+ 17 19790
+ 812 19791
+ 812 19792
+ 14823 19793
+ 802 19794
+ 802 19795
+ 5 19796
+ 5 19797
+ 5 19798
+ 102 19799
= 19800 1
+ 17 19785
+ 1 19802
+ 102 19798
+ 5 19804
= 19805 8
= 19804 1
+ 17 19784
+ 1 19808
+ 102 19797
+ 5 19810
= 19811 8
= 19810 1
+ 17 19783
+ 1 19814
+ 102 19796
+ 5 19816
= 19817 8
= 19816 1
+ 17 19782
+ 64 19820
+ 102 19795
+ 802 19822
= 19823 4140
= 19822 1
+ 17 19781
+ 64 19826
+ 102 19794
+ 802 19828
= 19829 4140
= 19828 1
+ 17 19780
+ 4753 19832
+ 102 19793
+ 14823 19834
= 19835 16594
= 19834 1
+ 17 19779
+ 4330 19838
+ 102 19792
+ 812 19840
= 19841 4659
= 19840 1
+ 17 19778
+ 4330 19844
+ 102 19791
+ 812 19846
= 19847 4659
= 19846 1
+ 17 19777
+ 5 19850
+ 102 19790
+ 17 19852
= 19853 25
= 19852 1
+ 17 19776
+ 5 19856
+ 102 19789
+ 17 19858
= 19859 25
= 19858 1
+ 17 19775
+ 5 19862
+ 102 19788
+ 17 19864
= 19865 25
= 19864 1
+ 802 11667
+ 102 18407
+ 4248 19869
= 19870 4250
spec 18213 8910 18214
refl 19868
law 19873
subst 19871 11667 11626 19872 19874
spec 18213 11327 18214
subst 19867 19868 19610 19875 19876
refl 19863
law 19878
subst 19866 19862 19610 19877 19879
spec 19541 19775 19542
subst 19861 19863 19611 19880 19881
refl 19857
law 19883
subst 19860 19856 19611 19882 19884
spec 19541 19776 19542
subst 19855 19857 19612 19885 19886
refl 19851
law 19888
subst 19854 19850 19612 19887 19889
spec 19541 19777 19542
subst 19849 19851 19613 19890 19891
refl 19845
law 19893
subst 19848 19844 19613 19892 19894
spec 17407 19778 17413
subst 19843 19845 19614 19895 19896
refl 19839
law 19898
subst 19842 19838 19614 19897 19899
spec 17407 19779 17413
subst 19837 19839 19615 19900 19901
refl 19833
law 19903
subst 19836 19832 19615 19902 19904
spec 19570 19780 19571
subst 19831 19833 19616 19905 19906
refl 19827
law 19908
subst 19830 19826 19616 19907 19909
spec 19579 19781 19580
subst 19825 19827 19617 19910 19911
refl 19821
law 19913
subst 19824 19820 19617 19912 19914
spec 19579 19782 19580
subst 19819 19821 19618 19915 19916
refl 19815
law 19918
subst 19818 19814 19618 19917 19919
spec 4146 19783 19591
subst 19813 19815 19619 19920 19921
refl 19809
law 19923
subst 19812 19808 19619 19922 19924
spec 4146 19784 19591
subst 19807 19809 19620 19925 19926
refl 19803
law 19928
subst 19806 19802 19620 19927 19929
spec 4146 19785 19591
subst 19801 19803 19621 19930 19931
+ 8907 18405
+ 17 19933
+ 14782 18460
+ 102 19935
= 19936 103
= 19935 1
+ 802 11689
+ 5 19939
+ 5 19940
+ 5 19941
+ 4330 19942
+ 4330 19943
+ 4753 19944
+ 64 19945
+ 64 19946
+ 1 19947
+ 1 19948
+ 1 19949
+ 17 19950
+ 4248 14825
+ 4248 19952
+ 17 19953
+ 17 19954
+ 17 19955
+ 812 19956
+ 812 19957
+ 14823 19958
+ 802 19959
+ 802 19960
+ 5 19961
+ 5 19962
+ 5 19963
+ 102 19964
= 19965 1
+ 17 19949
+ 1 19967
+ 102 19963
+ 5 19969
= 19970 8
= 19969 1
+ 17 19948
+ 1 19973
+ 102 19962
+ 5 19975
= 19976 8
= 19975 1
+ 17 19947
+ 1 19979
+ 102 19961
+ 5 19981
= 19982 8
= 19981 1
+ 17 19946
+ 64 19985
+ 102 19960
+ 802 19987
= 19988 4140
= 19987 1
+ 17 19945
+ 64 19991
+ 102 19959
+ 802 19993
= 19994 4140
= 19993 1
+ 17 19944
+ 4753 19997
+ 102 19958
+ 14823 19999
= 20000 16594
= 19999 1
+ 17 19943
+ 4330 20003
+ 102 19957
+ 812 20005
= 20006 4659
= 20005 1
+ 17 19942
+ 4330 20009
+ 102 19956
+ 812 20011
= 20012 4659
= 20011 1
+ 17 19941
+ 5 20015
+ 102 19955
+ 17 20017
= 20018 25
= 20017 1
+ 17 19940
+ 5 20021
+ 102 19954
+ 17 20023
= 20024 25
= 20023 1
+ 17 19939
+ 5 20027
+ 102 19953
+ 17 20029
= 20030 25
= 20029 1
+ 802 11701
+ 102 19952
+ 4248 20034
= 20035 4250
spec 18213 8909 18214
refl 20033
law 20038
subst 20036 11701 11327 20037 20039
spec 18213 11689 18214
subst 20032 20033 19775 20040 20041
refl 20028
law 20043
subst 20031 20027 19775 20042 20044
spec 19541 19939 19542
subst 20026 20028 19776 20045 20046
refl 20022
law 20048
subst 20025 20021 19776 20047 20049
spec 19541 19940 19542
subst 20020 20022 19777 20050 20051
refl 20016
law 20053
subst 20019 20015 19777 20052 20054
spec 19541 19941 19542
subst 20014 20016 19778 20055 20056
refl 20010
law 20058
subst 20013 20009 19778 20057 20059
spec 17407 19942 17413
subst 20008 20010 19779 20060 20061
refl 20004
law 20063
subst 20007 20003 19779 20062 20064
spec 17407 19943 17413
subst 20002 20004 19780 20065 20066
refl 19998
law 20068
subst 20001 19997 19780 20067 20069
spec 19570 19944 19571
subst 19996 19998 19781 20070 20071
refl 19992
law 20073
subst 19995 19991 19781 20072 20074
spec 19579 19945 19580
subst 19990 19992 19782 20075 20076
refl 19986
law 20078
subst 19989 19985 19782 20077 20079
spec 19579 19946 19580
subst 19984 19986 19783 20080 20081
refl 19980
law 20083
subst 19983 19979 19783 20082 20084
spec 4146 19947 19591
subst 19978 19980 19784 20085 20086
refl 19974
law 20088
subst 19977 19973 19784 20087 20089
spec 4146 19948 19591
subst 19972 19974 19785 20090 20091
refl 19968
law 20093
subst 19971 19967 19785 20092 20094
spec 4146 19949 19591
subst 19966 19968 19786 20095 20096
+ 8867 18405
+ 17 20098
+ 14781 18460
+ 102 20100
= 20101 103
= 20100 1
+ 802 10711
+ 5 20104
+ 5 20105
+ 5 20106
+ 4330 20107
+ 4330 20108
+ 4753 20109
+ 64 20110
+ 64 20111
+ 1 20112
+ 1 20113
+ 1 20114
+ 17 20115
+ 4248 14824
+ 4248 20117
+ 17 20118
+ 17 20119
+ 17 20120
+ 812 20121
+ 812 20122
+ 14823 20123
+ 802 20124
+ 802 20125
+ 5 20126
+ 5 20127
+ 5 20128
+ 102 20129
= 20130 1
+ 17 20114
+ 1 20132
+ 102 20128
+ 5 20134
= 20135 8
= 20134 1
+ 17 20113
+ 1 20138
+ 102 20127
+ 5 20140
= 20141 8
= 20140 1
+ 17 20112
+ 1 20144
+ 102 20126
+ 5 20146
= 20147 8
= 20146 1
+ 17 20111
+ 64 20150
+ 102 20125
+ 802 20152
= 20153 4140
= 20152 1
+ 17 20110
+ 64 20156
+ 102 20124
+ 802 20158
= 20159 4140
= 20158 1
+ 17 20109
+ 4753 20162
+ 102 20123
+ 14823 20164
= 20165 16594
= 20164 1
+ 17 20108
+ 4330 20168
+ 102 20122
+ 812 20170
= 20171 4659
= 20170 1
+ 17 20107
+ 4330 20174
+ 102 20121
+ 812 20176
= 20177 4659
= 20176 1
+ 17 20106
+ 5 20180
+ 102 20120
+ 17 20182
= 20183 25
= 20182 1
+ 17 20105
+ 5 20186
+ 102 20119
+ 17 20188
= 20189 25
= 20188 1
+ 17 20104
+ 5 20192
+ 102 20118
+ 17 20194
= 20195 25
= 20194 1
+ 802 10743
+ 102 20117
+ 4248 20199
= 20200 4250
spec 18213 8908 18214
refl 20198
law 20203
subst 20201 10743 11689 20202 20204
spec 18213 10711 18214
subst 20197 20198 19939 20205 20206
refl 20193
law 20208
subst 20196 20192 19939 20207 20209
spec 19541 20104 19542
subst 20191 20193 19940 20210 20211
refl 20187
law 20213
subst 20190 20186 19940 20212 20214
spec 19541 20105 19542
subst 20185 20187 19941 20215 20216
refl 20181
law 20218
subst 20184 20180 19941 20217 20219
spec 19541 20106 19542
subst 20179 20181 19942 20220 20221
refl 20175
law 20223
subst 20178 20174 19942 20222 20224
spec 17407 20107 17413
subst 20173 20175 19943 20225 20226
refl 20169
law 20228
subst 20172 20168 19943 20227 20229
spec 17407 20108 17413
subst 20167 20169 19944 20230 20231
refl 20163
law 20233
subst 20166 20162 19944 20232 20234
spec 19570 20109 19571
subst 20161 20163 19945 20235 20236
refl 20157
law 20238
subst 20160 20156 19945 20237 20239
spec 19579 20110 19580
subst 20155 20157 19946 20240 20241
refl 20151
law 20243
subst 20154 20150 19946 20242 20244
spec 19579 20111 19580
subst 20149 20151 19947 20245 20246
refl 20145
law 20248
subst 20148 20144 19947 20247 20249
spec 4146 20112 19591
subst 20143 20145 19948 20250 20251
refl 20139
law 20253
subst 20142 20138 19948 20252 20254
spec 4146 20113 19591
subst 20137 20139 19949 20255 20256
refl 20133
law 20258
subst 20136 20132 19949 20257 20259
spec 4146 20114 19591
subst 20131 20133 19950 20260 20261
+ 17 18405
+ 17 20263
+ 102 18460
+ 102 20265
= 20266 103
= 20265 1
+ 17 18404
+ 1 20269
+ 102 18459
+ 5 20271
= 20272 8
= 20271 1
+ 17 18403
+ 1 20275
+ 102 18458
+ 5 20277
= 20278 8
= 20277 1
+ 17 18402
+ 1 20281
+ 102 18457
+ 5 20283
= 20284 8
= 20283 1
+ 17 18401
+ 64 20287
+ 102 18456
+ 802 20289
= 20290 4140
= 20289 1
+ 17 18400
+ 64 20293
+ 102 18455
+ 802 20295
= 20296 4140
= 20295 1
+ 17 18399
+ 4753 20299
+ 102 18454
+ 14823 20301
= 20302 16594
= 20301 1
+ 17 18398
+ 4330 20305
+ 102 18453
+ 812 20307
= 20308 4659
= 20307 1
+ 17 18397
+ 4330 20311
+ 102 18452
+ 812 20313
= 20314 4659
= 20313 1
+ 17 18396
+ 5 20317
+ 102 18451
+ 17 20319
= 20320 25
= 20319 1
+ 17 18395
+ 5 20323
+ 102 18450
+ 17 20325
= 20326 25
= 20325 1
+ 17 18394
+ 5 20329
+ 102 18449
+ 17 20331
= 20332 25
= 20331 1
+ 802 11767
+ 102 14783
+ 4248 20336
= 20337 4250
spec 18213 8907 18214
refl 20335
law 20340
subst 20338 11767 10711 20339 20341
spec 18213 11755 18214
subst 20334 20335 20104 20342 20343
refl 20330
law 20345
subst 20333 20329 20104 20344 20346
spec 19541 18394 19542
subst 20328 20330 20105 20347 20348
refl 20324
law 20350
subst 20327 20323 20105 20349 20351
spec 19541 18395 19542
subst 20322 20324 20106 20352 20353
refl 20318
law 20355
subst 20321 20317 20106 20354 20356
spec 19541 18396 19542
subst 20316 20318 20107 20357 20358
refl 20312
law 20360
subst 20315 20311 20107 20359 20361
spec 17407 18397 17413
subst 20310 20312 20108 20362 20363
refl 20306
law 20365
subst 20309 20305 20108 20364 20366
spec 17407 18398 17413
subst 20304 20306 20109 20367 20368
refl 20300
law 20370
subst 20303 20299 20109 20369 20371
spec 19570 18399 19571
subst 20298 20300 20110 20372 20373
refl 20294
law 20375
subst 20297 20293 20110 20374 20376
spec 19579 18400 19580
subst 20292 20294 20111 20377 20378
refl 20288
law 20380
subst 20291 20287 20111 20379 20381
spec 19579 18401 19580
subst 20286 20288 20112 20382 20383
refl 20282
law 20385
subst 20285 20281 20112 20384 20386
spec 4146 18402 19591
subst 20280 20282 20113 20387 20388
refl 20276
law 20390
subst 20279 20275 20113 20389 20391
spec 4146 18403 19591
subst 20274 20276 20114 20392 20393
refl 20270
law 20395
subst 20273 20269 20114 20394 20396
spec 4146 18404 19591
subst 20268 20270 20115 20397 20398
refl 20264
law 20400
subst 20267 20263 20115 20399 20401
spec 17466 18405 17472
subst 20103 20264 20116 20402 20403
subst 20103 20116 19950 20262 20404
refl 20099
law 20406
subst 20102 20098 19950 20405 20407
spec 17481 18405 17482
subst 19938 20099 19951 20408 20409
subst 19938 19951 19786 20097 20410
refl 19934
law 20412
subst 19937 19933 19786 20411 20413
+ 14824 1
+ 102 17479
= 20415 20416
spec 17470 8907 17471
spec 20417 18405 20418
subst 19774 19934 19787 20414 20419
subst 19774 19787 19621 19932 20420
refl 19770
law 20422
subst 19773 19769 19621 20421 20423
+ 14825 1
+ 102 20415
= 20425 20426
spec 17470 8908 17471
spec 20427 18405 20428
subst 19609 19770 19622 20424 20429
subst 19609 19622 19442 19768 20430
refl 19605
law 20432
subst 19608 19604 19442 20431 20433
+ 14826 1
+ 102 20425
= 20435 20436
spec 17470 8909 17471
spec 20437 18405 20438
subst 19434 19605 19443 20434 20439
subst 19434 19443 19296 19603 20440
refl 19430
law 20442
subst 19433 19429 19296 20441 20443
+ 18407 1
+ 4248 20435
= 20445 20446
spec 17335 8910 17336
spec 20447 18405 20448
subst 19285 19430 19297 20444 20449
subst 19285 19297 19207 19428 20450
refl 19281
law 20452
subst 19284 19280 19207 20451 20453
+ 18408 1
+ 17 20445
= 20455 20456
spec 10754 11327 10755
spec 20457 18405 20458
subst 19201 19281 19208 20454 20459
subst 19201 19208 19123 19279 20460
refl 19197
law 20462
subst 19200 19196 19123 20461 20463
+ 18409 1
+ 17 20455
= 20465 20466
spec 10754 11328 10755
spec 20467 18405 20468
subst 19117 19197 19124 20464 20469
subst 19117 19124 19039 19195 20470
refl 19113
law 20472
subst 19116 19112 19039 20471 20473
+ 18410 1
+ 17 20465
= 20475 20476
spec 10754 11329 10755
spec 20477 18405 20478
subst 19033 19113 19040 20474 20479
subst 19033 19040 18955 19111 20480
refl 19029
law 20482
subst 19032 19028 18955 20481 20483
+ 18411 1
+ 17 20475
= 20485 20486
spec 10754 11330 10755
spec 20487 18405 20488
subst 18949 19029 18956 20484 20489
subst 18949 18956 18871 19027 20490
refl 18945
law 20492
subst 18948 18944 18871 20491 20493
+ 18412 1
+ 17 20485
= 20495 20496
spec 10754 11331 10755
spec 20497 18405 20498
subst 18865 18945 18872 20494 20499
subst 18865 18872 18787 18943 20500
refl 18861
law 20502
subst 18864 18860 18787 20501 20503
+ 18413 1
+ 17 20495
= 20505 20506
spec 10754 11332 10755
spec 20507 18405 20508
subst 18781 18861 18788 20504 20509
subst 18781 18788 18703 18859 20510
refl 18777
law 20512
subst 18780 18776 18703 20511 20513
+ 18414 1
+ 812 20505
= 20515 20516
spec 4702 11333 4703
spec 20517 18405 20518
subst 18697 18777 18704 20514 20519
subst 18697 18704 18663 18775 20520
refl 18693
law 20522
subst 18696 18692 18663 20521 20523
+ 18415 1
+ 802 20515
= 20525 20526
spec 4272 18359 4273
spec 20527 18405 20528
subst 18660 18693 18664 20524 20529
subst 18660 18664 14734 18691 20530
refl 18656
law 20532
subst 18659 18655 14734 20531 20533
+ 18416 1
+ 5 20525
= 20535 20536
spec 22 18360 3609
spec 20537 18405 20538
subst 18654 18656 14735 20534 20539
refl 18650
law 20541
subst 18653 18649 14735 20540 20542
+ 18417 1
+ 5 20535
= 20544 20545
spec 22 18361 3609
spec 20546 18405 20547
subst 18648 18650 14736 20543 20548
refl 18644
law 20550
subst 18647 18643 14736 20549 20551
+ 18418 1
+ 5 20544
= 20553 20554
spec 22 18362 3609
spec 20555 18405 20556
subst 18642 18644 14737 20552 20557
refl 18638
law 20559
subst 18641 18637 14737 20558 20560
+ 18419 1
+ 5 20553
= 20562 20563
spec 22 18363 3609
spec 20564 18405 20565
subst 18636 18638 14738 20561 20566
refl 18632
law 20568
subst 18635 18631 14738 20567 20569
+ 18420 1
+ 5 20562
= 20571 20572
spec 22 18364 3609
spec 20573 18405 20574
subst 18630 18632 14739 20570 20575
refl 18626
law 20577
subst 18629 18625 14739 20576 20578
+ 18421 1
+ 5 20571
= 20580 20581
spec 22 18365 3609
spec 20582 18405 20583
subst 18624 18626 14740 20579 20584
refl 18620
law 20586
subst 18623 18619 14740 20585 20587
+ 18422 1
+ 51 20580
= 20589 20590
spec 1584 18366 1585
spec 20591 18405 20592
subst 18618 18620 14741 20588 20593
refl 18614
law 20595
subst 18617 18613 14741 20594 20596
+ 18423 1
+ 51 20589
= 20598 20599
spec 1584 18367 1585
spec 20600 18405 20601
subst 18612 18614 14742 20597 20602
refl 18608
law 20604
subst 18611 18607 14742 20603 20605
+ 18424 1
+ 51 20598
= 20607 20608
spec 1584 18368 1585
spec 20609 18405 20610
subst 18606 18608 14743 20606 20611
refl 18602
law 20613
subst 18605 18601 14743 20612 20614
+ 18425 1
+ 51 20607
= 20616 20617
spec 1584 18369 1585
spec 20618 18405 20619
subst 18600 18602 14744 20615 20620
refl 18596
law 20622
subst 18599 18595 14744 20621 20623
+ 18426 1
+ 51 20616
= 20625 20626
spec 1584 18370 1585
spec 20627 18405 20628
subst 18594 18596 14745 20624 20629
refl 18590
law 20631
subst 18593 18589 14745 20630 20632
+ 18427 1
+ 51 20625
= 20634 20635
spec 1584 18371 1585
spec 20636 18405 20637
subst 18588 18590 14746 20633 20638
refl 18584
law 20640
subst 18587 18583 14746 20639 20641
+ 18428 1
+ 51 20634
= 20643 20644
spec 1584 18372 1585
spec 20645 18405 20646
subst 18582 18584 14747 20642 20647
refl 18578
law 20649
subst 18581 18577 14747 20648 20650
+ 18429 1
+ 51 20643
= 20652 20653
spec 1584 18373 1585
spec 20654 18405 20655
subst 18576 18578 14748 20651 20656
refl 18572
law 20658
subst 18575 18571 14748 20657 20659
+ 18430 1
+ 51 20652
= 20661 20662
spec 1584 18374 1585
spec 20663 18405 20664
subst 18570 18572 14749 20660 20665
refl 18566
law 20667
subst 18569 18565 14749 20666 20668
+ 18431 1
+ 51 20661
= 20670 20671
spec 1584 18375 1585
spec 20672 18405 20673
subst 18564 18566 14750 20669 20674
refl 18560
law 20676
subst 18563 18559 14750 20675 20677
+ 18432 1
+ 51 20670
= 20679 20680
spec 1584 18376 1585
spec 20681 18405 20682
subst 18558 18560 14751 20678 20683
refl 18554
law 20685
subst 18557 18553 14751 20684 20686
+ 18433 1
+ 51 20679
= 20688 20689
spec 1584 18377 1585
spec 20690 18405 20691
subst 18552 18554 14752 20687 20692
refl 18548
law 20694
subst 18551 18547 14752 20693 20695
+ 18434 1
+ 51 20688
= 20697 20698
spec 1584 18378 1585
spec 20699 18405 20700
subst 18546 18548 14753 20696 20701
refl 18542
law 20703
subst 18545 18541 14753 20702 20704
+ 18435 1
+ 51 20697
= 20706 20707
spec 1584 18379 1585
spec 20708 18405 20709
subst 18540 18542 14754 20705 20710
refl 18536
law 20712
subst 18539 18535 14754 20711 20713
+ 18436 1
+ 51 20706
= 20715 20716
spec 1584 18380 1585
spec 20717 18405 20718
subst 18534 18536 14755 20714 20719
refl 18530
law 20721
subst 18533 18529 14755 20720 20722
+ 18437 1
+ 51 20715
= 20724 20725
spec 1584 18381 1585
spec 20726 18405 20727
subst 18528 18530 14756 20723 20728
refl 18524
law 20730
subst 18527 18523 14756 20729 20731
+ 18438 1
+ 51 20724
= 20733 20734
spec 1584 18382 1585
spec 20735 18405 20736
subst 18522 18524 14757 20732 20737
refl 18518
law 20739
subst 18521 18517 14757 20738 20740
+ 18439 1
+ 51 20733
= 20742 20743
spec 1584 18383 1585
spec 20744 18405 20745
subst 18516 18518 14758 20741 20746
refl 18512
law 20748
subst 18515 18511 14758 20747 20749
+ 18440 1
+ 51 20742
= 20751 20752
spec 1584 18384 1585
spec 20753 18405 20754
subst 18510 18512 14759 20750 20755
refl 18506
law 20757
subst 18509 18505 14759 20756 20758
+ 18441 1
+ 51 20751
= 20760 20761
spec 1584 18385 1585
spec 20762 18405 20763
subst 18504 18506 14760 20759 20764
refl 18500
law 20766
subst 18503 18499 14760 20765 20767
+ 18442 1
+ 51 20760
= 20769 20770
spec 1584 18386 1585
spec 20771 18405 20772
subst 18498 18500 14761 20768 20773
refl 18494
law 20775
subst 18497 18493 14761 20774 20776
+ 18443 1
+ 51 20769
= 20778 20779
spec 1584 18387 1585
spec 20780 18405 20781
subst 18492 18494 14762 20777 20782
refl 18488
law 20784
subst 18491 18487 14762 20783 20785
+ 18444 1
+ 51 20778
= 20787 20788
spec 1584 18388 1585
spec 20789 18405 20790
subst 18486 18488 14763 20786 20791
refl 18482
law 20793
subst 18485 18481 14763 20792 20794
+ 18445 1
+ 51 20787
= 20796 20797
spec 1584 18389 1585
spec 20798 18405 20799
subst 18480 18482 14764 20795 20800
refl 18476
law 20802
subst 18479 18475 14764 20801 20803
+ 18446 1
+ 51 20796
= 20805 20806
spec 1584 18390 1585
spec 20807 18405 20808
subst 18474 18476 14765 20804 20809
refl 18470
law 20811
subst 18473 18469 14765 20810 20812
+ 18447 1
+ 51 20805
= 20814 20815
spec 1584 18391 1585
spec 20816 18405 20817
subst 18468 18470 14766 20813 20818
refl 18464
law 20820
subst 18467 18463 14766 20819 20821
+ 18448 1
+ 51 20814
= 20823 20824
spec 1584 18392 1585
spec 20825 18405 20826
subst 18462 18464 14767 20822 20827
+ 18393 14691
+ 18448 14709
= 20830 20823
= 14709 1
+ 64 18399
+ 64 20833
+ 1 20834
+ 1 20835
+ 1 20836
+ 20837 4753
+ 802 18454
+ 802 20839
+ 5 20840
+ 5 20841
+ 5 20842
+ 20843 14823
= 20844 1
+ 20836 4753
+ 1 20846
+ 20842 14823
+ 5 20848
= 20849 8
= 20848 1
+ 20835 4753
+ 1 20852
+ 20841 14823
+ 5 20854
= 20855 8
= 20854 1
+ 20834 4753
+ 1 20858
+ 20840 14823
+ 5 20860
= 20861 8
= 20860 1
+ 20833 4753
+ 64 20864
+ 20839 14823
+ 802 20866
= 20867 4140
= 20866 1
+ 18399 4753
+ 64 20870
+ 18454 14823
+ 802 20872
= 20873 4140
= 20872 1
+ 4753 18398
+ 4330 20876
spec 18744 18398 18745
+ 18398 4753
+ 4330 20879
+ 18453 14823
+ 812 20881
= 20882 4659
= 20881 1
+ 4753 18397
+ 4330 20885
spec 18744 18397 18745
+ 18397 4753
+ 4330 20888
+ 18452 14823
+ 812 20890
= 20891 4659
= 20890 1
+ 4753 18396
+ 5 20894
spec 16628 18396 16629
+ 18396 4753
+ 5 20897
+ 18451 14823
+ 17 20899
= 20900 25
= 20899 1
+ 4753 18395
+ 5 20903
spec 16628 18395 16629
+ 18395 4753
+ 5 20906
+ 18450 14823
+ 17 20908
= 20909 25
= 20908 1
+ 4753 18394
+ 5 20912
spec 16628 18394 16629
+ 18394 4753
+ 5 20915
+ 18449 14823
+ 17 20917
= 20918 25
= 20917 1
+ 4753 11755
+ 802 20921
spec 17683 11755 17684
+ 11755 4753
+ 802 20924
+ 14783 14823
+ 4248 20926
= 20927 4250
= 20926 1
+ 4753 8907
+ 802 20930
spec 17683 8907 17684
+ 8907 4753
+ 802 20933
+ 14782 14823
+ 4248 20935
= 20936 4250
= 20935 1
+ 4753 8867
+ 17 20939
spec 19570 8867 19571
+ 8867 4753
+ 17 20942
+ 14781 14823
+ 102 20944
= 20945 103
= 20944 1
+ 4753 17
+ 17 20948
spec 19570 17 19571
+ 17 4753
+ 17 20951
+ 102 14823
+ 102 20953
= 20954 103
spec 17583 4753 17584
refl 20952
law 20957
subst 20955 20951 20948 20956 20958
spec 17466 4753 17472
subst 20947 20952 20949 20959 20960
subst 20947 20949 20939 20950 20961
refl 20943
law 20963
subst 20946 20942 20939 20962 20964
spec 17481 4753 17482
subst 20938 20943 20940 20965 20966
subst 20938 20940 20930 20941 20967
refl 20934
law 20969
subst 20937 20933 20930 20968 20970
+ 14783 1
+ 4248 17479
= 20972 20973
spec 17335 8907 17336
spec 20974 4753 20975
subst 20929 20934 20931 20971 20976
subst 20929 20931 20921 20932 20977
refl 20925
law 20979
subst 20928 20924 20921 20978 20980
+ 18449 1
+ 4248 20972
= 20982 20983
spec 17335 11755 17336
spec 20984 4753 20985
subst 20920 20925 20922 20981 20986
subst 20920 20922 20912 20923 20987
refl 20916
law 20989
subst 20919 20915 20912 20988 20990
+ 18450 1
+ 17 20982
= 20992 20993
spec 10754 18394 10755
spec 20994 4753 20995
subst 20911 20916 20913 20991 20996
subst 20911 20913 20903 20914 20997
refl 20907
law 20999
subst 20910 20906 20903 20998 21000
+ 18451 1
+ 17 20992
= 21002 21003
spec 10754 18395 10755
spec 21004 4753 21005
subst 20902 20907 20904 21001 21006
subst 20902 20904 20894 20905 21007
refl 20898
law 21009
subst 20901 20897 20894 21008 21010
+ 18452 1
+ 17 21002
= 21012 21013
spec 10754 18396 10755
spec 21014 4753 21015
subst 20893 20898 20895 21011 21016
subst 20893 20895 20885 20896 21017
refl 20889
law 21019
subst 20892 20888 20885 21018 21020
+ 18453 1
+ 812 21012
= 21022 21023
spec 4702 18397 4703
spec 21024 4753 21025
subst 20884 20889 20886 21021 21026
subst 20884 20886 20876 20887 21027
refl 20880
law 21029
subst 20883 20879 20876 21028 21030
+ 18454 1
+ 812 21022
= 21032 21033
spec 4702 18398 4703
spec 21034 4753 21035
subst 20875 20880 20877 21031 21036
subst 20875 20877 18400 20878 21037
refl 20871
law 21039
subst 20874 20870 18400 21038 21040
+ 20839 1
+ 802 21032
= 21042 21043
spec 4272 18399 4273
spec 21044 4753 21045
subst 20869 20871 18401 21041 21046
refl 20865
law 21048
subst 20868 20864 18401 21047 21049
+ 20840 1
+ 802 21042
= 21051 21052
spec 4272 20833 4273
spec 21053 4753 21054
subst 20863 20865 18402 21050 21055
refl 20859
law 21057
subst 20862 20858 18402 21056 21058
+ 20841 1
+ 5 21051
= 21060 21061
spec 22 20834 3609
spec 21062 4753 21063
subst 20857 20859 18403 21059 21064
refl 20853
law 21066
subst 20856 20852 18403 21065 21067
+ 20842 1
+ 5 21060
= 21069 21070
spec 22 20835 3609
spec 21071 4753 21072
subst 20851 20853 18404 21068 21073
refl 20847
law 21075
subst 20850 20846 18404 21074 21076
+ 20843 1
+ 5 21069
= 21078 21079
spec 22 20836 3609
spec 21080 4753 21081
subst 20845 20847 18405 21077 21082
+ 20837 82
+ 20843 187
= 21085 21078
refl 21084
law 21087
subst 21086 82 4753 4801 21088
+ 1 187
= 14709 21090
= 14708 1
+ 5 8907
+ 5 21093
+ 5 21094
+ 1 21095
+ 1 21096
+ 1 21097
+ 4330 17200
+ 4330 21099
+ 64 21100
+ 64 21101
+ 21098 21102
+ 17 14782
+ 17 21104
+ 17 21105
+ 5 21106
+ 5 21107
+ 5 21108
+ 812 17207
+ 812 21110
+ 802 21111
+ 802 21112
+ 21109 21113
= 21114 1
+ 21097 21102
+ 1 21116
+ 21108 21113
+ 5 21118
= 21119 8
= 21118 1
+ 21096 21102
+ 1 21122
+ 21107 21113
+ 5 21124
= 21125 8
= 21124 1
+ 21095 21102
+ 1 21128
+ 21106 21113
+ 5 21130
= 21131 8
= 21130 1
+ 4330 18396
+ 4330 21134
+ 64 21135
+ 64 21136
+ 5 21137
+ 812 18451
+ 812 21139
+ 802 21140
+ 802 21141
+ 17 21142
= 21143 1
+ 5 21136
+ 64 21145
+ 17 21141
+ 802 21147
= 21148 4140
= 21147 1
+ 5 21135
+ 64 21151
+ 17 21140
+ 802 21153
= 21154 4140
= 21153 1
+ 5 21134
+ 4330 21157
+ 17 21139
+ 812 21159
= 21160 4659
spec 16610 18396 16611
refl 21158
law 21163
subst 21161 21157 18398 21162 21164
spec 16610 21134 16611
subst 21156 21158 18399 21165 21166
refl 21152
law 21168
subst 21155 21151 18399 21167 21169
spec 4143 21135 4149
subst 21150 21152 20833 21170 21171
refl 21146
law 21173
subst 21149 21145 20833 21172 21174
spec 4143 21136 4149
subst 21144 21146 20834 21175 21176
+ 21094 21102
+ 5 21178
+ 21105 21113
+ 17 21180
= 21181 25
= 21180 1
+ 4330 18395
+ 4330 21184
+ 64 21185
+ 64 21186
+ 5 21187
+ 812 18450
+ 812 21189
+ 802 21190
+ 802 21191
+ 17 21192
= 21193 1
+ 5 21186
+ 64 21195
+ 17 21191
+ 802 21197
= 21198 4140
= 21197 1
+ 5 21185
+ 64 21201
+ 17 21190
+ 802 21203
= 21204 4140
= 21203 1
+ 5 21184
+ 4330 21207
+ 17 21189
+ 812 21209
= 21210 4659
spec 16610 18395 16611
refl 21208
law 21213
subst 21211 21207 21134 21212 21214
spec 16610 21184 16611
subst 21206 21208 21135 21215 21216
refl 21202
law 21218
subst 21205 21201 21135 21217 21219
spec 4143 21185 4149
subst 21200 21202 21136 21220 21221
refl 21196
law 21223
subst 21199 21195 21136 21222 21224
spec 4143 21186 4149
subst 21194 21196 21137 21225 21226
+ 21093 21102
+ 5 21228
+ 21104 21113
+ 17 21230
= 21231 25
= 21230 1
+ 4330 18394
+ 4330 21234
+ 64 21235
+ 64 21236
+ 5 21237
+ 812 18449
+ 812 21239
+ 802 21240
+ 802 21241
+ 17 21242
= 21243 1
+ 5 21236
+ 64 21245
+ 17 21241
+ 802 21247
= 21248 4140
= 21247 1
+ 5 21235
+ 64 21251
+ 17 21240
+ 802 21253
= 21254 4140
= 21253 1
+ 5 21234
+ 4330 21257
+ 17 21239
+ 812 21259
= 21260 4659
spec 16610 18394 16611
refl 21258
law 21263
subst 21261 21257 21184 21262 21264
spec 16610 21234 16611
subst 21256 21258 21185 21265 21266
refl 21252
law 21268
subst 21255 21251 21185 21267 21269
spec 4143 21235 4149
subst 21250 21252 21186 21270 21271
refl 21246
law 21273
subst 21249 21245 21186 21272 21274
spec 4143 21236 4149
subst 21244 21246 21187 21275 21276
+ 8907 21102
+ 5 21278
+ 14782 21113
+ 17 21280
= 21281 25
= 21280 1
+ 802 11366
+ 4330 21284
+ 4330 21285
+ 64 21286
+ 64 21287
+ 17 21288
+ 4248 14781
+ 4248 21290
+ 812 21291
+ 812 21292
+ 802 21293
+ 802 21294
+ 102 21295
= 21296 1
+ 17 21287
+ 64 21298
+ 102 21294
+ 802 21300
= 21301 4140
= 21300 1
+ 17 21286
+ 64 21304
+ 102 21293
+ 802 21306
= 21307 4140
= 21306 1
+ 17 21285
+ 4330 21310
+ 102 21292
+ 812 21312
= 21313 4659
= 21312 1
+ 17 21284
+ 4330 21316
+ 102 21291
+ 812 21318
= 21319 4659
= 21318 1
+ 802 11793
+ 102 21290
+ 4248 21323
= 21324 4250
refl 21322
law 21326
subst 21325 11793 11755 18215 21327
spec 18213 11366 18214
subst 21321 21322 18394 21328 21329
refl 21317
law 21331
subst 21320 21316 18394 21330 21332
spec 17407 21284 17413
subst 21315 21317 21234 21333 21334
refl 21311
law 21336
subst 21314 21310 21234 21335 21337
spec 17407 21285 17413
subst 21309 21311 21235 21338 21339
refl 21305
law 21341
subst 21308 21304 21235 21340 21342
spec 19579 21286 19580
subst 21303 21305 21236 21343 21344
refl 21299
law 21346
subst 21302 21298 21236 21345 21347
spec 19579 21287 19580
subst 21297 21299 21237 21348 21349
+ 8867 21102
+ 17 21351
+ 14781 21113
+ 102 21353
= 21354 103
= 21353 1
+ 802 4126
+ 4330 21357
+ 4330 21358
+ 64 21359
+ 64 21360
+ 17 21361
+ 4248 102
+ 4248 21363
+ 812 21364
+ 812 21365
+ 802 21366
+ 802 21367
+ 102 21368
= 21369 1
+ 17 21360
+ 64 21371
+ 102 21367
+ 802 21373
= 21374 4140
= 21373 1
+ 17 21359
+ 64 21377
+ 102 21366
+ 802 21379
= 21380 4140
= 21379 1
+ 17 21358
+ 4330 21383
+ 102 21365
+ 812 21385
= 21386 4659
= 21385 1
+ 17 21357
+ 4330 21389
+ 102 21364
+ 812 21391
= 21392 4659
= 21391 1
+ 802 4137
+ 102 21363
+ 4248 21396
= 21397 4250
refl 21395
law 21399
subst 21398 4137 11366 18222 21400
spec 18213 4126 18214
subst 21394 21395 21284 21401 21402
refl 21390
law 21404
subst 21393 21389 21284 21403 21405
spec 17407 21357 17413
subst 21388 21390 21285 21406 21407
refl 21384
law 21409
subst 21387 21383 21285 21408 21410
spec 17407 21358 17413
subst 21382 21384 21286 21411 21412
refl 21378
law 21414
subst 21381 21377 21286 21413 21415
spec 19579 21359 19580
subst 21376 21378 21287 21416 21417
refl 21372
law 21419
subst 21375 21371 21287 21418 21420
spec 19579 21360 19580
subst 21370 21372 21288 21421 21422
+ 17 21102
+ 17 21424
+ 102 21113
+ 102 21426
= 21427 103
= 21426 1
+ 17 21101
+ 64 21430
+ 102 21112
+ 802 21432
= 21433 4140
= 21432 1
+ 17 21100
+ 64 21436
+ 102 21111
+ 802 21438
= 21439 4140
= 21438 1
+ 17 21099
+ 4330 21442
+ 102 21110
+ 812 21444
= 21445 4659
= 21444 1
+ 17 17200
+ 4330 21448
+ 102 17207
+ 812 21450
= 21451 4659
= 21450 1
+ 802 12219
+ 102 4248
+ 4248 21455
= 21456 4250
refl 21454
law 21458
subst 21457 12219 4126 18229 21459
spec 18213 802 18214
subst 21453 21454 21357 21460 21461
refl 21449
law 21463
subst 21452 21448 21357 21462 21464
spec 17407 17200 17413
subst 21447 21449 21358 21465 21466
refl 21443
law 21468
subst 21446 21442 21358 21467 21469
spec 17407 21099 17413
subst 21441 21443 21359 21470 21471
refl 21437
law 21473
subst 21440 21436 21359 21472 21474
spec 19579 21100 19580
subst 21435 21437 21360 21475 21476
refl 21431
law 21478
subst 21434 21430 21360 21477 21479
spec 19579 21101 19580
subst 21429 21431 21361 21480 21481
refl 21425
law 21483
subst 21428 21424 21361 21482 21484
spec 17466 21102 17472
subst 21356 21425 21362 21485 21486
subst 21356 21362 21288 21423 21487
refl 21352
law 21489
subst 21355 21351 21288 21488 21490
spec 17481 21102 17482
subst 21283 21352 21289 21491 21492
subst 21283 21289 21237 21350 21493
refl 21279
law 21495
subst 21282 21278 21237 21494 21496
+ 21104 1
+ 17 17479
= 21498 21499
spec 10754 8907 10755
spec 21500 21102 21501
subst 21233 21279 21238 21497 21502
subst 21233 21238 21187 21277 21503
refl 21229
law 21505
subst 21232 21228 21187 21504 21506
+ 21105 1
+ 17 21498
= 21508 21509
spec 10754 21093 10755
spec 21510 21102 21511
subst 21183 21229 21188 21507 21512
subst 21183 21188 21137 21227 21513
refl 21179
law 21515
subst 21182 21178 21137 21514 21516
+ 21106 1
+ 17 21508
= 21518 21519
spec 10754 21094 10755
spec 21520 21102 21521
subst 21133 21179 21138 21517 21522
subst 21133 21138 20834 21177 21523
refl 21129
law 21525
subst 21132 21128 20834 21524 21526
+ 21107 1
+ 5 21518
= 21528 21529
spec 22 21095 3609
spec 21530 21102 21531
subst 21127 21129 20835 21527 21532
refl 21123
law 21534
subst 21126 21122 20835 21533 21535
+ 21108 1
+ 5 21528
= 21537 21538
spec 22 21096 3609
spec 21539 21102 21540
subst 21121 21123 20836 21536 21541
refl 21117
law 21543
subst 21120 21116 20836 21542 21544
+ 21109 1
+ 5 21537
= 21546 21547
spec 22 21097 3609
spec 21548 21102 21549
subst 21115 21117 20837 21545 21550
+ 21098 14689
+ 21109 14707
= 21553 21546
= 14707 1
* 1488 4656
+ 802 4668
* 1488 21557
= 21558 1
+ 4656 4656
+ 21557 21557
= 21561 1
+ 4655 4656
+ 64 21563
+ 4668 21557
+ 802 21565
= 21566 4140
= 21565 1
+ 64 21099
+ 4330 21569
spec 4674 21099 4682
+ 802 4656
+ 4330 21572
+ 4248 21557
+ 812 21574
= 21575 4659
= 21574 1
+ 802 4655
+ 64 21578
+ 4248 4668
+ 802 21580
= 21581 4140
spec 17242 802 17249
refl 21579
law 21584
subst 21582 21578 21099 21583 21585
spec 19404 4655 19405
subst 21577 21579 21569 21586 21587
refl 21573
law 21589
subst 21576 21572 21569 21588 21590
spec 4698 4656 4704
subst 21568 21573 21570 21591 21592
subst 21568 21570 21101 21571 21593
refl 21564
law 21595
subst 21567 21563 21101 21594 21596
+ 21557 1
+ 802 4696
= 21598 21599
spec 4272 4655 4273
spec 21600 4656 21601
subst 21562 21564 21102 21597 21602
* 51 4656
+ 21604 21604
* 51 21557
+ 21606 21606
= 21607 1
+ 4656 21604
+ 21557 21606
= 21610 21598
= 21606 1
* 51 64
* 51 4655
+ 21613 21614
* 51 802
* 51 4668
+ 21616 21617
= 21618 1
+ 64 21614
+ 802 21617
= 21621 4140
= 21617 1
* 51 4330
+ 21624 21616
* 51 812
* 51 4248
+ 21626 21627
= 21628 1
+ 4330 21616
+ 812 21627
= 21631 4659
spec 56 802 395
refl 21630
law 21634
subst 21632 21616 802 21633 21635
+ 1 21627
= 21628 21637
spec 56 4330 395
refl 21625
law 21640
subst 21638 21624 4330 21639 21641
subst 21629 21630 4655 21636 21642
* 51 4659
+ 21626 55
= 21644 21645
spec 1829 4330 1830
spec 21646 802 21647
subst 21623 21625 4655 21643 21648
refl 21620
law 21650
subst 21622 21614 4655 21649 21651
+ 1 21617
= 21618 21653
spec 56 64 395
refl 21615
law 21656
subst 21654 21613 64 21655 21657
subst 21619 21620 4656 21652 21658
* 51 4140
+ 21616 55
= 21660 21661
spec 1829 64 1830
spec 21662 4655 21663
subst 21612 21615 4656 21659 21664
refl 21609
law 21666
subst 21611 21604 4656 21665 21667
+ 1 21606
= 21607 21669
refl 21605
law 21671
subst 21670 21604 4656 21665 21672
subst 21608 21609 21560 21668 21673
spec 1878 4656 1884
subst 21559 21605 21560 21674 21675
subst 21559 21560 21102 21603 21676
* 1488 4651
* 1488 192
= 21679 1876
refl 21678
law 21681
subst 21680 4651 4656 4745 21682
* 1 192
= 14707 21684
refl 14689
law 21686
subst 21685 199 1488 1996 21687
subst 21555 21678 21556 21683 21688
subst 21555 21556 21102 21677 21689
refl 21552
law 21691
subst 21554 14689 21102 21690 21692
+ 1 14707
= 14708 21694
= 14706 1
* 1489 4287
+ 17 102
+ 5 21698
* 1489 21699
= 21700 1
+ 1 12203
+ 1 21702
+ 4287 21703
+ 17 14781
+ 17 21705
+ 5 21706
+ 5 21707
+ 21699 21708
= 21709 1
+ 4114 21703
+ 1 21711
+ 21698 21708
+ 5 21713
= 21714 8
= 21713 1
+ 1 21094
+ 1 21717
+ 5 21718
+ 5 21105
+ 5 21720
+ 17 21721
= 21722 1
+ 5 21717
+ 1 21724
+ 17 21720
+ 5 21726
= 21727 8
spec 32 21094 4262
refl 21725
law 21730
subst 21728 21724 21096 21729 21731
spec 32 21717 4262
subst 21723 21725 21097 21732 21733
+ 17 21703
+ 5 21735
+ 102 21708
+ 17 21737
= 21738 25
= 21737 1
+ 17 21702
+ 1 21741
+ 102 21707
+ 5 21743
= 21744 8
= 21743 1
+ 17 12203
+ 1 21747
+ 102 21706
+ 5 21749
= 21750 8
= 21749 1
+ 17 12202
+ 5 21753
+ 102 21705
+ 17 21755
= 21756 25
spec 19541 8867 19542
refl 21754
law 21759
subst 21757 21753 21093 21758 21760
spec 19541 12202 19542
subst 21752 21754 21094 21761 21762
refl 21748
law 21764
subst 21751 21747 21094 21763 21765
spec 4146 12203 19591
subst 21746 21748 21717 21766 21767
refl 21742
law 21769
subst 21745 21741 21717 21768 21770
spec 4146 21702 19591
subst 21740 21742 21718 21771 21772
refl 21736
law 21774
subst 21739 21735 21718 21773 21775
+ 21698 1
= 21777 19540
spec 10754 17 10755
spec 21778 21703 21779
subst 21716 21736 21719 21776 21780
subst 21716 21719 21097 21734 21781
refl 21712
law 21783
subst 21715 21711 21097 21782 21784
+ 21699 1
+ 5 21777
= 21786 21787
spec 22 4114 3609
spec 21788 21703 21789
subst 21710 21712 21098 21785 21790
* 51 4287
* 1488 4287
+ 21792 21793
* 51 21699
* 1488 21699
+ 21795 21796
= 21797 1
+ 4287 21793
+ 21699 21796
= 21800 21786
= 21796 1
+ 4287 4287
+ 21699 21699
= 21804 1
+ 4114 4287
+ 1 21806
+ 21698 21699
+ 5 21808
= 21809 8
= 21808 1
+ 1 12202
+ 5 21812
spec 32 12202 4262
+ 17 4287
+ 5 21815
+ 102 21699
+ 17 21817
= 21818 25
= 21817 1
+ 1 4259
+ 102 21698
+ 5 21822
= 21823 8
spec 19541 17 19542
refl 21821
law 21826
subst 21824 4259 12202 21825 21827
spec 4146 4114 19591
subst 21820 21821 21812 21828 21829
refl 21816
law 21831
subst 21819 21815 21812 21830 21832
spec 21778 4287 21779
subst 21811 21816 21813 21833 21834
subst 21811 21813 21702 21814 21835
refl 21807
law 21837
subst 21810 21806 21702 21836 21838
spec 21788 4287 21789
subst 21805 21807 21703 21839 21840
+ 21792 21792
+ 21795 21795
= 21843 1
+ 4287 21792
+ 21699 21795
= 21846 21786
= 21795 1
* 51 4114
+ 55 21849
* 51 21698
+ 1826 21851
= 21852 1
+ 1 21849
+ 5 21851
= 21855 8
= 21851 1
+ 1826 4081
+ 4081 4077
= 21859 1
+ 5 4081
+ 17 4077
= 21862 25
spec 56 17 395
refl 21861
law 21865
subst 21863 4081 17 21864 21866
+ 1 4077
= 21859 21868
refl 21858
law 21870
subst 21869 1826 5 4180 21871
subst 21860 21861 4114 21867 21872
* 51 25
+ 4081 55
= 21874 21875
spec 1829 5 1830
spec 21876 17 21877
subst 21857 21858 4114 21873 21878
refl 21854
law 21880
subst 21856 21849 4114 21879 21881
+ 1 21851
= 21852 21883
refl 21850
law 21885
subst 21884 55 1 3659 21886
subst 21853 21854 4287 21882 21887
spec 1829 1 1830
spec 1828 4114 21889
subst 21848 21850 4287 21888 21890
refl 21845
law 21892
subst 21847 21792 4287 21891 21893
+ 1 21795
= 21843 21895
refl 21842
law 21897
subst 21896 21792 4287 21891 21898
subst 21844 21845 21803 21894 21899
spec 1878 4287 1884
subst 21802 21842 21803 21900 21901
subst 21802 21803 21703 21841 21902
refl 21799
law 21904
subst 21801 21793 21703 21903 21905
+ 1 21796
= 21797 21907
refl 21794
law 21909
subst 21908 21792 4287 21891 21910
subst 21798 21799 21704 21906 21911
spec 1899 4287 1900
subst 21701 21794 21704 21912 21913
subst 21701 21704 21098 21791 21914
* 1489 19
* 1489 14705
= 21917 1897
= 14705 1
+ 21698 5
= 21920 1
+ 5 42
spec 32 17 4262
+ 17 117
= 21924 25
spec 17583 1 17584
refl 31
law 21927
subst 21925 25 42 21926 21928
spec 21778 1 21779
subst 21921 31 21922 21929 21930
subst 21921 21922 4287 21923 21931
= 14705 13
spec 17583 5 17584
refl 19
law 21935
subst 21933 18 4114 21934 21936
subst 21919 4154 4287 21932 21937
refl 21916
law 21939
subst 21918 19 4287 21938 21940
* 1 14705
= 14706 21942
refl 14688
law 21944
subst 21943 200 1489 2001 21945
subst 21696 21916 21697 21941 21946
subst 21696 21697 21098 21915 21947
refl 14690
law 21949
subst 21695 14688 21098 21948 21950
subst 21092 21552 21103 21693 21951
subst 21092 21103 20837 21551 21952
refl 14691
law 21954
subst 21091 14690 20837 21953 21955
subst 20832 21084 20838 21089 21956
subst 20832 20838 18405 21083 21957
refl 20829
law 21959
subst 20831 14691 18405 21958 21960
+ 1 14709
= 14710 21962
= 14698 1
+ 4330 11330
+ 1 21965
+ 1 21966
+ 1 21967
+ 51 21968
+ 51 21969
+ 51 21970
+ 51 21971
+ 51 21972
+ 51 21973
+ 51 21974
+ 51 21975
+ 51 21976
+ 51 21977
+ 51 21978
+ 51 21979
+ 51 21980
+ 51 21981
+ 51 21982
+ 51 21983
+ 51 21984
+ 51 21985
+ 1 11753
+ 51 21987
+ 51 21988
+ 51 21989
+ 51 21990
+ 51 21991
+ 51 21992
+ 51 21993
+ 51 21994
+ 51 21995
+ 21986 21996
+ 812 18410
+ 5 21998
+ 5 21999
+ 5 22000
+ 51 22001
+ 51 22002
+ 51 22003
+ 51 22004
+ 51 22005
+ 51 22006
+ 51 22007
+ 51 22008
+ 51 22009
+ 51 22010
+ 51 22011
+ 51 22012
+ 51 22013
+ 51 22014
+ 51 22015
+ 51 22016
+ 51 22017
+ 51 22018
+ 22019 14779
= 22020 1
+ 21985 21996
+ 51 22022
+ 22018 14779
+ 51 22024
= 22025 250
= 22024 1
+ 21984 21996
+ 51 22028
+ 22017 14779
+ 51 22030
= 22031 250
= 22030 1
+ 21983 21996
+ 51 22034
+ 22016 14779
+ 51 22036
= 22037 250
= 22036 1
+ 21982 21996
+ 51 22040
+ 22015 14779
+ 51 22042
= 22043 250
= 22042 1
+ 21981 21996
+ 51 22046
+ 22014 14779
+ 51 22048
= 22049 250
= 22048 1
+ 21980 21996
+ 51 22052
+ 22013 14779
+ 51 22054
= 22055 250
= 22054 1
+ 21979 21996
+ 51 22058
+ 22012 14779
+ 51 22060
= 22061 250
= 22060 1
+ 21978 21996
+ 51 22064
+ 22011 14779
+ 51 22066
= 22067 250
= 22066 1
+ 21977 21996
+ 51 22070
+ 22010 14779
+ 51 22072
= 22073 250
= 22072 1
+ 21976 21996
+ 51 22076
+ 22009 14779
+ 51 22078
= 22079 250
= 22078 1
+ 21975 21996
+ 51 22082
+ 22008 14779
+ 51 22084
= 22085 250
= 22084 1
+ 21974 21996
+ 51 22088
+ 22007 14779
+ 51 22090
= 22091 250
= 22090 1
+ 21973 21996
+ 51 22094
+ 22006 14779
+ 51 22096
= 22097 250
= 22096 1
+ 21972 21996
+ 51 22100
+ 22005 14779
+ 51 22102
= 22103 250
= 22102 1
+ 21971 21996
+ 51 22106
+ 22004 14779
+ 51 22108
= 22109 250
= 22108 1
+ 21970 21996
+ 51 22112
+ 22003 14779
+ 51 22114
= 22115 250
= 22114 1
+ 21969 21996
+ 51 22118
+ 22002 14779
+ 51 22120
= 22121 250
= 22120 1
+ 21968 21996
+ 51 22124
+ 22001 14779
+ 51 22126
= 22127 250
= 22126 1
+ 51 18365
+ 51 22130
+ 51 22131
+ 51 22132
+ 51 22133
+ 51 22134
+ 51 22135
+ 51 22136
+ 51 22137
+ 1 22138
+ 51 18420
+ 51 22140
+ 51 22141
+ 51 22142
+ 51 22143
+ 51 22144
+ 51 22145
+ 51 22146
+ 51 22147
+ 5 22148
= 22149 1
+ 1 22137
+ 51 22151
+ 5 22147
+ 51 22153
= 22154 250
= 22153 1
+ 1 22136
+ 51 22157
+ 5 22146
+ 51 22159
= 22160 250
= 22159 1
+ 1 22135
+ 51 22163
+ 5 22145
+ 51 22165
= 22166 250
= 22165 1
+ 1 22134
+ 51 22169
+ 5 22144
+ 51 22171
= 22172 250
= 22171 1
+ 1 22133
+ 51 22175
+ 5 22143
+ 51 22177
= 22178 250
= 22177 1
+ 1 22132
+ 51 22181
+ 5 22142
+ 51 22183
= 22184 250
= 22183 1
+ 1 22131
+ 51 22187
+ 5 22141
+ 51 22189
= 22190 250
= 22189 1
+ 1 22130
+ 51 22193
+ 5 22140
+ 51 22195
= 22196 250
spec 3788 18365 3790
refl 22194
law 22199
subst 22197 22193 18367 22198 22200
spec 3788 22130 3790
subst 22192 22194 18368 22201 22202
refl 22188
law 22204
subst 22191 22187 18368 22203 22205
spec 3788 22131 3790
subst 22186 22188 18369 22206 22207
refl 22182
law 22209
subst 22185 22181 18369 22208 22210
spec 3788 22132 3790
subst 22180 22182 18370 22211 22212
refl 22176
law 22214
subst 22179 22175 18370 22213 22215
spec 3788 22133 3790
subst 22174 22176 18371 22216 22217
refl 22170
law 22219
subst 22173 22169 18371 22218 22220
spec 3788 22134 3790
subst 22168 22170 18372 22221 22222
refl 22164
law 22224
subst 22167 22163 18372 22223 22225
spec 3788 22135 3790
subst 22162 22164 18373 22226 22227
refl 22158
law 22229
subst 22161 22157 18373 22228 22230
spec 3788 22136 3790
subst 22156 22158 18374 22231 22232
refl 22152
law 22234
subst 22155 22151 18374 22233 22235
spec 3788 22137 3790
subst 22150 22152 18375 22236 22237
+ 21967 21996
+ 1 22239
+ 22000 14779
+ 5 22241
= 22242 8
= 22241 1
+ 51 18364
+ 51 22245
+ 51 22246
+ 51 22247
+ 51 22248
+ 51 22249
+ 51 22250
+ 51 22251
+ 51 22252
+ 1 22253
+ 51 18419
+ 51 22255
+ 51 22256
+ 51 22257
+ 51 22258
+ 51 22259
+ 51 22260
+ 51 22261
+ 51 22262
+ 5 22263
= 22264 1
+ 1 22252
+ 51 22266
+ 5 22262
+ 51 22268
= 22269 250
= 22268 1
+ 1 22251
+ 51 22272
+ 5 22261
+ 51 22274
= 22275 250
= 22274 1
+ 1 22250
+ 51 22278
+ 5 22260
+ 51 22280
= 22281 250
= 22280 1
+ 1 22249
+ 51 22284
+ 5 22259
+ 51 22286
= 22287 250
= 22286 1
+ 1 22248
+ 51 22290
+ 5 22258
+ 51 22292
= 22293 250
= 22292 1
+ 1 22247
+ 51 22296
+ 5 22257
+ 51 22298
= 22299 250
= 22298 1
+ 1 22246
+ 51 22302
+ 5 22256
+ 51 22304
= 22305 250
= 22304 1
+ 1 22245
+ 51 22308
+ 5 22255
+ 51 22310
= 22311 250
spec 3788 18364 3790
refl 22309
law 22314
subst 22312 22308 22130 22313 22315
spec 3788 22245 3790
subst 22307 22309 22131 22316 22317
refl 22303
law 22319
subst 22306 22302 22131 22318 22320
spec 3788 22246 3790
subst 22301 22303 22132 22321 22322
refl 22297
law 22324
subst 22300 22296 22132 22323 22325
spec 3788 22247 3790
subst 22295 22297 22133 22326 22327
refl 22291
law 22329
subst 22294 22290 22133 22328 22330
spec 3788 22248 3790
subst 22289 22291 22134 22331 22332
refl 22285
law 22334
subst 22288 22284 22134 22333 22335
spec 3788 22249 3790
subst 22283 22285 22135 22336 22337
refl 22279
law 22339
subst 22282 22278 22135 22338 22340
spec 3788 22250 3790
subst 22277 22279 22136 22341 22342
refl 22273
law 22344
subst 22276 22272 22136 22343 22345
spec 3788 22251 3790
subst 22271 22273 22137 22346 22347
refl 22267
law 22349
subst 22270 22266 22137 22348 22350
spec 3788 22252 3790
subst 22265 22267 22138 22351 22352
+ 21966 21996
+ 1 22354
+ 21999 14779
+ 5 22356
= 22357 8
= 22356 1
+ 51 18363
+ 51 22360
+ 51 22361
+ 51 22362
+ 51 22363
+ 51 22364
+ 51 22365
+ 51 22366
+ 51 22367
+ 1 22368
+ 51 18418
+ 51 22370
+ 51 22371
+ 51 22372
+ 51 22373
+ 51 22374
+ 51 22375
+ 51 22376
+ 51 22377
+ 5 22378
= 22379 1
+ 1 22367
+ 51 22381
+ 5 22377
+ 51 22383
= 22384 250
= 22383 1
+ 1 22366
+ 51 22387
+ 5 22376
+ 51 22389
= 22390 250
= 22389 1
+ 1 22365
+ 51 22393
+ 5 22375
+ 51 22395
= 22396 250
= 22395 1
+ 1 22364
+ 51 22399
+ 5 22374
+ 51 22401
= 22402 250
= 22401 1
+ 1 22363
+ 51 22405
+ 5 22373
+ 51 22407
= 22408 250
= 22407 1
+ 1 22362
+ 51 22411
+ 5 22372
+ 51 22413
= 22414 250
= 22413 1
+ 1 22361
+ 51 22417
+ 5 22371
+ 51 22419
= 22420 250
= 22419 1
+ 1 22360
+ 51 22423
+ 5 22370
+ 51 22425
= 22426 250
spec 3788 18363 3790
refl 22424
law 22429
subst 22427 22423 22245 22428 22430
spec 3788 22360 3790
subst 22422 22424 22246 22431 22432
refl 22418
law 22434
subst 22421 22417 22246 22433 22435
spec 3788 22361 3790
subst 22416 22418 22247 22436 22437
refl 22412
law 22439
subst 22415 22411 22247 22438 22440
spec 3788 22362 3790
subst 22410 22412 22248 22441 22442
refl 22406
law 22444
subst 22409 22405 22248 22443 22445
spec 3788 22363 3790
subst 22404 22406 22249 22446 22447
refl 22400
law 22449
subst 22403 22399 22249 22448 22450
spec 3788 22364 3790
subst 22398 22400 22250 22451 22452
refl 22394
law 22454
subst 22397 22393 22250 22453 22455
spec 3788 22365 3790
subst 22392 22394 22251 22456 22457
refl 22388
law 22459
subst 22391 22387 22251 22458 22460
spec 3788 22366 3790
subst 22386 22388 22252 22461 22462
refl 22382
law 22464
subst 22385 22381 22252 22463 22465
spec 3788 22367 3790
subst 22380 22382 22253 22466 22467
+ 21965 21996
+ 1 22469
+ 21998 14779
+ 5 22471
= 22472 8
= 22471 1
+ 64 11333
+ 1 22475
+ 1 22476
+ 1 22477
+ 51 22478
+ 51 22479
+ 51 22480
+ 51 22481
+ 51 22482
+ 51 22483
+ 51 22484
+ 51 22485
+ 51 22486
+ 4330 22487
+ 802 18413
+ 5 22489
+ 5 22490
+ 5 22491
+ 51 22492
+ 51 22493
+ 51 22494
+ 51 22495
+ 51 22496
+ 51 22497
+ 51 22498
+ 51 22499
+ 51 22500
+ 812 22501
= 22502 1
+ 4330 22486
+ 51 22504
+ 812 22500
+ 51 22506
= 22507 250
= 22506 1
+ 4330 22485
+ 51 22510
+ 812 22499
+ 51 22512
= 22513 250
= 22512 1
+ 4330 22484
+ 51 22516
+ 812 22498
+ 51 22518
= 22519 250
= 22518 1
+ 4330 22483
+ 51 22522
+ 812 22497
+ 51 22524
= 22525 250
= 22524 1
+ 4330 22482
+ 51 22528
+ 812 22496
+ 51 22530
= 22531 250
= 22530 1
+ 4330 22481
+ 51 22534
+ 812 22495
+ 51 22536
= 22537 250
= 22536 1
+ 4330 22480
+ 51 22540
+ 812 22494
+ 51 22542
= 22543 250
= 22542 1
+ 4330 22479
+ 51 22546
+ 812 22493
+ 51 22548
= 22549 250
= 22548 1
+ 4330 22478
+ 51 22552
+ 812 22492
+ 51 22554
= 22555 250
= 22554 1
+ 4330 22477
+ 1 22558
+ 812 22491
+ 5 22560
= 22561 8
= 22560 1
+ 4330 22476
+ 1 22564
+ 812 22490
+ 5 22566
= 22567 8
= 22566 1
+ 4330 22475
+ 1 22570
+ 812 22489
+ 5 22572
= 22573 8
spec 4674 11333 4682
refl 22571
law 22576
subst 22574 22570 18360 22575 22577
spec 18762 22475 18763
subst 22569 22571 18361 22578 22579
refl 22565
law 22581
subst 22568 22564 18361 22580 22582
spec 18762 22476 18763
subst 22563 22565 18362 22583 22584
refl 22559
law 22586
subst 22562 22558 18362 22585 22587
spec 18762 22477 18763
subst 22557 22559 18363 22588 22589
refl 22553
law 22591
subst 22556 22552 18363 22590 22592
+ 812 250
+ 51 4659
= 22594 22595
spec 4680 51 4681
spec 22596 22478 22597
subst 22551 22553 22360 22593 22598
refl 22547
law 22600
subst 22550 22546 22360 22599 22601
spec 22596 22479 22597
subst 22545 22547 22361 22602 22603
refl 22541
law 22605
subst 22544 22540 22361 22604 22606
spec 22596 22480 22597
subst 22539 22541 22362 22607 22608
refl 22535
law 22610
subst 22538 22534 22362 22609 22611
spec 22596 22481 22597
subst 22533 22535 22363 22612 22613
refl 22529
law 22615
subst 22532 22528 22363 22614 22616
spec 22596 22482 22597
subst 22527 22529 22364 22617 22618
refl 22523
law 22620
subst 22526 22522 22364 22619 22621
spec 22596 22483 22597
subst 22521 22523 22365 22622 22623
refl 22517
law 22625
subst 22520 22516 22365 22624 22626
spec 22596 22484 22597
subst 22515 22517 22366 22627 22628
refl 22511
law 22630
subst 22514 22510 22366 22629 22631
spec 22596 22485 22597
subst 22509 22511 22367 22632 22633
refl 22505
law 22635
subst 22508 22504 22367 22634 22636
spec 22596 22486 22597
subst 22503 22505 22368 22637 22638
+ 11330 21996
+ 4330 22640
+ 18410 14779
+ 812 22642
= 22643 4659
= 22642 1
+ 64 11332
+ 1 22646
+ 1 22647
+ 1 22648
+ 51 22649
+ 51 22650
+ 51 22651
+ 51 22652
+ 51 22653
+ 51 22654
+ 51 22655
+ 51 22656
+ 51 22657
+ 5 22658
+ 802 18412
+ 5 22660
+ 5 22661
+ 5 22662
+ 51 22663
+ 51 22664
+ 51 22665
+ 51 22666
+ 51 22667
+ 51 22668
+ 51 22669
+ 51 22670
+ 51 22671
+ 17 22672
= 22673 1
+ 5 22657
+ 51 22675
+ 17 22671
+ 51 22677
= 22678 250
= 22677 1
+ 5 22656
+ 51 22681
+ 17 22670
+ 51 22683
= 22684 250
= 22683 1
+ 5 22655
+ 51 22687
+ 17 22669
+ 51 22689
= 22690 250
= 22689 1
+ 5 22654
+ 51 22693
+ 17 22668
+ 51 22695
= 22696 250
= 22695 1
+ 5 22653
+ 51 22699
+ 17 22667
+ 51 22701
= 22702 250
= 22701 1
+ 5 22652
+ 51 22705
+ 17 22666
+ 51 22707
= 22708 250
= 22707 1
+ 5 22651
+ 51 22711
+ 17 22665
+ 51 22713
= 22714 250
= 22713 1
+ 5 22650
+ 51 22717
+ 17 22664
+ 51 22719
= 22720 250
= 22719 1
+ 5 22649
+ 51 22723
+ 17 22663
+ 51 22725
= 22726 250
= 22725 1
+ 5 22648
+ 1 22729
+ 17 22662
+ 5 22731
= 22732 8
= 22731 1
+ 5 22647
+ 1 22735
+ 17 22661
+ 5 22737
= 22738 8
= 22737 1
+ 5 22646
+ 1 22741
+ 17 22660
+ 5 22743
= 22744 8
spec 4143 11332 4149
refl 22742
law 22747
subst 22745 22741 22475 22746 22748
spec 32 22646 4262
subst 22740 22742 22476 22749 22750
refl 22736
law 22752
subst 22739 22735 22476 22751 22753
spec 32 22647 4262
subst 22734 22736 22477 22754 22755
refl 22730
law 22757
subst 22733 22729 22477 22756 22758
spec 32 22648 4262
subst 22728 22730 22478 22759 22760
refl 22724
law 22762
subst 22727 22723 22478 22761 22763
spec 11104 22649 11105
subst 22722 22724 22479 22764 22765
refl 22718
law 22767
subst 22721 22717 22479 22766 22768
spec 11104 22650 11105
subst 22716 22718 22480 22769 22770
refl 22712
law 22772
subst 22715 22711 22480 22771 22773
spec 11104 22651 11105
subst 22710 22712 22481 22774 22775
refl 22706
law 22777
subst 22709 22705 22481 22776 22778
spec 11104 22652 11105
subst 22704 22706 22482 22779 22780
refl 22700
law 22782
subst 22703 22699 22482 22781 22783
spec 11104 22653 11105
subst 22698 22700 22483 22784 22785
refl 22694
law 22787
subst 22697 22693 22483 22786 22788
spec 11104 22654 11105
subst 22692 22694 22484 22789 22790
refl 22688
law 22792
subst 22691 22687 22484 22791 22793
spec 11104 22655 11105
subst 22686 22688 22485 22794 22795
refl 22682
law 22797
subst 22685 22681 22485 22796 22798
spec 11104 22656 11105
subst 22680 22682 22486 22799 22800
refl 22676
law 22802
subst 22679 22675 22486 22801 22803
spec 11104 22657 11105
subst 22674 22676 22487 22804 22805
+ 11329 21996
+ 5 22807
+ 18409 14779
+ 17 22809
= 22810 25
= 22809 1
+ 64 11331
+ 1 22813
+ 1 22814
+ 1 22815
+ 51 22816
+ 51 22817
+ 51 22818
+ 51 22819
+ 51 22820
+ 51 22821
+ 51 22822
+ 51 22823
+ 51 22824
+ 5 22825
+ 802 18411
+ 5 22827
+ 5 22828
+ 5 22829
+ 51 22830
+ 51 22831
+ 51 22832
+ 51 22833
+ 51 22834
+ 51 22835
+ 51 22836
+ 51 22837
+ 51 22838
+ 17 22839
= 22840 1
+ 5 22824
+ 51 22842
+ 17 22838
+ 51 22844
= 22845 250
= 22844 1
+ 5 22823
+ 51 22848
+ 17 22837
+ 51 22850
= 22851 250
= 22850 1
+ 5 22822
+ 51 22854
+ 17 22836
+ 51 22856
= 22857 250
= 22856 1
+ 5 22821
+ 51 22860
+ 17 22835
+ 51 22862
= 22863 250
= 22862 1
+ 5 22820
+ 51 22866
+ 17 22834
+ 51 22868
= 22869 250
= 22868 1
+ 5 22819
+ 51 22872
+ 17 22833
+ 51 22874
= 22875 250
= 22874 1
+ 5 22818
+ 51 22878
+ 17 22832
+ 51 22880
= 22881 250
= 22880 1
+ 5 22817
+ 51 22884
+ 17 22831
+ 51 22886
= 22887 250
= 22886 1
+ 5 22816
+ 51 22890
+ 17 22830
+ 51 22892
= 22893 250
= 22892 1
+ 5 22815
+ 1 22896
+ 17 22829
+ 5 22898
= 22899 8
= 22898 1
+ 5 22814
+ 1 22902
+ 17 22828
+ 5 22904
= 22905 8
= 22904 1
+ 5 22813
+ 1 22908
+ 17 22827
+ 5 22910
= 22911 8
spec 4143 11331 4149
refl 22909
law 22914
subst 22912 22908 22646 22913 22915
spec 32 22813 4262
subst 22907 22909 22647 22916 22917
refl 22903
law 22919
subst 22906 22902 22647 22918 22920
spec 32 22814 4262
subst 22901 22903 22648 22921 22922
refl 22897
law 22924
subst 22900 22896 22648 22923 22925
spec 32 22815 4262
subst 22895 22897 22649 22926 22927
refl 22891
law 22929
subst 22894 22890 22649 22928 22930
spec 11104 22816 11105
subst 22889 22891 22650 22931 22932
refl 22885
law 22934
subst 22888 22884 22650 22933 22935
spec 11104 22817 11105
subst 22883 22885 22651 22936 22937
refl 22879
law 22939
subst 22882 22878 22651 22938 22940
spec 11104 22818 11105
subst 22877 22879 22652 22941 22942
refl 22873
law 22944
subst 22876 22872 22652 22943 22945
spec 11104 22819 11105
subst 22871 22873 22653 22946 22947
refl 22867
law 22949
subst 22870 22866 22653 22948 22950
spec 11104 22820 11105
subst 22865 22867 22654 22951 22952
refl 22861
law 22954
subst 22864 22860 22654 22953 22955
spec 11104 22821 11105
subst 22859 22861 22655 22956 22957
refl 22855
law 22959
subst 22858 22854 22655 22958 22960
spec 11104 22822 11105
subst 22853 22855 22656 22961 22962
refl 22849
law 22964
subst 22852 22848 22656 22963 22965
spec 11104 22823 11105
subst 22847 22849 22657 22966 22967
refl 22843
law 22969
subst 22846 22842 22657 22968 22970
spec 11104 22824 11105
subst 22841 22843 22658 22971 22972
+ 11328 21996
+ 5 22974
+ 18408 14779
+ 17 22976
= 22977 25
= 22976 1
+ 64 11330
+ 1 22980
+ 1 22981
+ 1 22982
+ 51 22983
+ 51 22984
+ 51 22985
+ 51 22986
+ 51 22987
+ 51 22988
+ 51 22989
+ 51 22990
+ 51 22991
+ 5 22992
+ 802 18410
+ 5 22994
+ 5 22995
+ 5 22996
+ 51 22997
+ 51 22998
+ 51 22999
+ 51 23000
+ 51 23001
+ 51 23002
+ 51 23003
+ 51 23004
+ 51 23005
+ 17 23006
= 23007 1
+ 5 22991
+ 51 23009
+ 17 23005
+ 51 23011
= 23012 250
= 23011 1
+ 5 22990
+ 51 23015
+ 17 23004
+ 51 23017
= 23018 250
= 23017 1
+ 5 22989
+ 51 23021
+ 17 23003
+ 51 23023
= 23024 250
= 23023 1
+ 5 22988
+ 51 23027
+ 17 23002
+ 51 23029
= 23030 250
= 23029 1
+ 5 22987
+ 51 23033
+ 17 23001
+ 51 23035
= 23036 250
= 23035 1
+ 5 22986
+ 51 23039
+ 17 23000
+ 51 23041
= 23042 250
= 23041 1
+ 5 22985
+ 51 23045
+ 17 22999
+ 51 23047
= 23048 250
= 23047 1
+ 5 22984
+ 51 23051
+ 17 22998
+ 51 23053
= 23054 250
= 23053 1
+ 5 22983
+ 51 23057
+ 17 22997
+ 51 23059
= 23060 250
= 23059 1
+ 5 22982
+ 1 23063
+ 17 22996
+ 5 23065
= 23066 8
= 23065 1
+ 5 22981
+ 1 23069
+ 17 22995
+ 5 23071
= 23072 8
= 23071 1
+ 5 22980
+ 1 23075
+ 17 22994
+ 5 23077
= 23078 8
spec 4143 11330 4149
refl 23076
law 23081
subst 23079 23075 22813 23080 23082
spec 32 22980 4262
subst 23074 23076 22814 23083 23084
refl 23070
law 23086
subst 23073 23069 22814 23085 23087
spec 32 22981 4262
subst 23068 23070 22815 23088 23089
refl 23064
law 23091
subst 23067 23063 22815 23090 23092
spec 32 22982 4262
subst 23062 23064 22816 23093 23094
refl 23058
law 23096
subst 23061 23057 22816 23095 23097
spec 11104 22983 11105
subst 23056 23058 22817 23098 23099
refl 23052
law 23101
subst 23055 23051 22817 23100 23102
spec 11104 22984 11105
subst 23050 23052 22818 23103 23104
refl 23046
law 23106
subst 23049 23045 22818 23105 23107
spec 11104 22985 11105
subst 23044 23046 22819 23108 23109
refl 23040
law 23111
subst 23043 23039 22819 23110 23112
spec 11104 22986 11105
subst 23038 23040 22820 23113 23114
refl 23034
law 23116
subst 23037 23033 22820 23115 23117
spec 11104 22987 11105
subst 23032 23034 22821 23118 23119
refl 23028
law 23121
subst 23031 23027 22821 23120 23122
spec 11104 22988 11105
subst 23026 23028 22822 23123 23124
refl 23022
law 23126
subst 23025 23021 22822 23125 23127
spec 11104 22989 11105
subst 23020 23022 22823 23128 23129
refl 23016
law 23131
subst 23019 23015 22823 23130 23132
spec 11104 22990 11105
subst 23014 23016 22824 23133 23134
refl 23010
law 23136
subst 23013 23009 22824 23135 23137
spec 11104 22991 11105
subst 23008 23010 22825 23138 23139
+ 11327 21996
+ 5 23141
+ 18407 14779
+ 17 23143
= 23144 25
= 23143 1
+ 5 8910
+ 5 23147
+ 5 23148
+ 64 23149
+ 1 23150
+ 1 23151
+ 1 23152
+ 51 23153
+ 51 23154
+ 51 23155
+ 51 23156
+ 51 23157
+ 51 23158
+ 51 23159
+ 51 23160
+ 51 23161
+ 802 23162
+ 17 14826
+ 17 23164
+ 17 23165
+ 802 23166
+ 5 23167
+ 5 23168
+ 5 23169
+ 51 23170
+ 51 23171
+ 51 23172
+ 51 23173
+ 51 23174
+ 51 23175
+ 51 23176
+ 51 23177
+ 51 23178
+ 4248 23179
= 23180 1
+ 802 23161
+ 51 23182
+ 4248 23178
+ 51 23184
= 23185 250
= 23184 1
+ 802 23160
+ 51 23188
+ 4248 23177
+ 51 23190
= 23191 250
= 23190 1
+ 802 23159
+ 51 23194
+ 4248 23176
+ 51 23196
= 23197 250
= 23196 1
+ 802 23158
+ 51 23200
+ 4248 23175
+ 51 23202
= 23203 250
= 23202 1
+ 802 23157
+ 51 23206
+ 4248 23174
+ 51 23208
= 23209 250
= 23208 1
+ 802 23156
+ 51 23212
+ 4248 23173
+ 51 23214
= 23215 250
= 23214 1
+ 802 23155
+ 51 23218
+ 4248 23172
+ 51 23220
= 23221 250
= 23220 1
+ 802 23154
+ 51 23224
+ 4248 23171
+ 51 23226
= 23227 250
= 23226 1
+ 802 23153
+ 51 23230
+ 4248 23170
+ 51 23232
= 23233 250
= 23232 1
+ 802 23152
+ 1 23236
+ 4248 23169
+ 5 23238
= 23239 8
= 23238 1
+ 802 23151
+ 1 23242
+ 4248 23168
+ 5 23244
= 23245 8
= 23244 1
+ 802 23150
+ 1 23248
+ 4248 23167
+ 5 23250
= 23251 8
= 23250 1
+ 802 23149
+ 64 23254
+ 4248 23166
+ 802 23256
= 23257 4140
= 23256 1
+ 802 23148
+ 5 23260
+ 4248 23165
+ 17 23262
= 23263 25
= 23262 1
+ 802 23147
+ 5 23266
+ 4248 23164
+ 17 23268
= 23269 25
spec 19372 8910 19373
refl 23267
law 23272
subst 23270 23266 11328 23271 23273
spec 19372 23147 19373
subst 23265 23267 11329 23274 23275
refl 23261
law 23277
subst 23264 23260 11329 23276 23278
spec 19372 23148 19373
subst 23259 23261 11330 23279 23280
refl 23255
law 23282
subst 23258 23254 11330 23281 23283
spec 19404 23149 19405
subst 23253 23255 22980 23284 23285
refl 23249
law 23287
subst 23252 23248 22980 23286 23288
spec 4252 23150 19416
subst 23247 23249 22981 23289 23290
refl 23243
law 23292
subst 23246 23242 22981 23291 23293
spec 4252 23151 19416
subst 23241 23243 22982 23294 23295
refl 23237
law 23297
subst 23240 23236 22982 23296 23298
spec 4252 23152 19416
subst 23235 23237 22983 23299 23300
refl 23231
law 23302
subst 23234 23230 22983 23301 23303
+ 4248 250
+ 51 4250
= 23305 23306
spec 17247 51 17248
spec 23307 23153 23308
subst 23229 23231 22984 23304 23309
refl 23225
law 23311
subst 23228 23224 22984 23310 23312
spec 23307 23154 23308
subst 23223 23225 22985 23313 23314
refl 23219
law 23316
subst 23222 23218 22985 23315 23317
spec 23307 23155 23308
subst 23217 23219 22986 23318 23319
refl 23213
law 23321
subst 23216 23212 22986 23320 23322
spec 23307 23156 23308
subst 23211 23213 22987 23323 23324
refl 23207
law 23326
subst 23210 23206 22987 23325 23327
spec 23307 23157 23308
subst 23205 23207 22988 23328 23329
refl 23201
law 23331
subst 23204 23200 22988 23330 23332
spec 23307 23158 23308
subst 23199 23201 22989 23333 23334
refl 23195
law 23336
subst 23198 23194 22989 23335 23337
spec 23307 23159 23308
subst 23193 23195 22990 23338 23339
refl 23189
law 23341
subst 23192 23188 22990 23340 23342
spec 23307 23160 23308
subst 23187 23189 22991 23343 23344
refl 23183
law 23346
subst 23186 23182 22991 23345 23347
spec 23307 23161 23308
subst 23181 23183 22992 23348 23349
+ 8910 21996
+ 802 23351
+ 14826 14779
+ 4248 23353
= 23354 4250
= 23353 1
+ 5 8909
+ 5 23357
+ 5 23358
+ 64 23359
+ 1 23360
+ 1 23361
+ 1 23362
+ 51 23363
+ 51 23364
+ 51 23365
+ 51 23366
+ 51 23367
+ 51 23368
+ 51 23369
+ 51 23370
+ 51 23371
+ 17 23372
+ 17 14825
+ 17 23374
+ 17 23375
+ 802 23376
+ 5 23377
+ 5 23378
+ 5 23379
+ 51 23380
+ 51 23381
+ 51 23382
+ 51 23383
+ 51 23384
+ 51 23385
+ 51 23386
+ 51 23387
+ 51 23388
+ 102 23389
= 23390 1
+ 17 23371
+ 51 23392
+ 102 23388
+ 51 23394
= 23395 250
= 23394 1
+ 17 23370
+ 51 23398
+ 102 23387
+ 51 23400
= 23401 250
= 23400 1
+ 17 23369
+ 51 23404
+ 102 23386
+ 51 23406
= 23407 250
= 23406 1
+ 17 23368
+ 51 23410
+ 102 23385
+ 51 23412
= 23413 250
= 23412 1
+ 17 23367
+ 51 23416
+ 102 23384
+ 51 23418
= 23419 250
= 23418 1
+ 17 23366
+ 51 23422
+ 102 23383
+ 51 23424
= 23425 250
= 23424 1
+ 17 23365
+ 51 23428
+ 102 23382
+ 51 23430
= 23431 250
= 23430 1
+ 17 23364
+ 51 23434
+ 102 23381
+ 51 23436
= 23437 250
= 23436 1
+ 17 23363
+ 51 23440
+ 102 23380
+ 51 23442
= 23443 250
= 23442 1
+ 17 23362
+ 1 23446
+ 102 23379
+ 5 23448
= 23449 8
= 23448 1
+ 17 23361
+ 1 23452
+ 102 23378
+ 5 23454
= 23455 8
= 23454 1
+ 17 23360
+ 1 23458
+ 102 23377
+ 5 23460
= 23461 8
= 23460 1
+ 17 23359
+ 64 23464
+ 102 23376
+ 802 23466
= 23467 4140
= 23466 1
+ 17 23358
+ 5 23470
+ 102 23375
+ 17 23472
= 23473 25
= 23472 1
+ 17 23357
+ 5 23476
+ 102 23374
+ 17 23478
= 23479 25
spec 19541 8909 19542
refl 23477
law 23482
subst 23480 23476 23147 23481 23483
spec 19541 23357 19542
subst 23475 23477 23148 23484 23485
refl 23471
law 23487
subst 23474 23470 23148 23486 23488
spec 19541 23358 19542
subst 23469 23471 23149 23489 23490
refl 23465
law 23492
subst 23468 23464 23149 23491 23493
spec 19579 23359 19580
subst 23463 23465 23150 23494 23495
refl 23459
law 23497
subst 23462 23458 23150 23496 23498
spec 4146 23360 19591
subst 23457 23459 23151 23499 23500
refl 23453
law 23502
subst 23456 23452 23151 23501 23503
spec 4146 23361 19591
subst 23451 23453 23152 23504 23505
refl 23447
law 23507
subst 23450 23446 23152 23506 23508
spec 4146 23362 19591
subst 23445 23447 23153 23509 23510
refl 23441
law 23512
subst 23444 23440 23153 23511 23513
+ 102 250
+ 51 103
= 23515 23516
spec 17411 51 17412
spec 23517 23363 23518
subst 23439 23441 23154 23514 23519
refl 23435
law 23521
subst 23438 23434 23154 23520 23522
spec 23517 23364 23518
subst 23433 23435 23155 23523 23524
refl 23429
law 23526
subst 23432 23428 23155 23525 23527
spec 23517 23365 23518
subst 23427 23429 23156 23528 23529
refl 23423
law 23531
subst 23426 23422 23156 23530 23532
spec 23517 23366 23518
subst 23421 23423 23157 23533 23534
refl 23417
law 23536
subst 23420 23416 23157 23535 23537
spec 23517 23367 23518
subst 23415 23417 23158 23538 23539
refl 23411
law 23541
subst 23414 23410 23158 23540 23542
spec 23517 23368 23518
subst 23409 23411 23159 23543 23544
refl 23405
law 23546
subst 23408 23404 23159 23545 23547
spec 23517 23369 23518
subst 23403 23405 23160 23548 23549
refl 23399
law 23551
subst 23402 23398 23160 23550 23552
spec 23517 23370 23518
subst 23397 23399 23161 23553 23554
refl 23393
law 23556
subst 23396 23392 23161 23555 23557
spec 23517 23371 23518
subst 23391 23393 23162 23558 23559
+ 8909 21996
+ 17 23561
+ 14825 14779
+ 102 23563
= 23564 103
= 23563 1
+ 5 8908
+ 5 23567
+ 5 23568
+ 64 23569
+ 1 23570
+ 1 23571
+ 1 23572
+ 51 23573
+ 51 23574
+ 51 23575
+ 51 23576
+ 51 23577
+ 51 23578
+ 51 23579
+ 51 23580
+ 51 23581
+ 17 23582
+ 17 14824
+ 17 23584
+ 17 23585
+ 802 23586
+ 5 23587
+ 5 23588
+ 5 23589
+ 51 23590
+ 51 23591
+ 51 23592
+ 51 23593
+ 51 23594
+ 51 23595
+ 51 23596
+ 51 23597
+ 51 23598
+ 102 23599
= 23600 1
+ 17 23581
+ 51 23602
+ 102 23598
+ 51 23604
= 23605 250
= 23604 1
+ 17 23580
+ 51 23608
+ 102 23597
+ 51 23610
= 23611 250
= 23610 1
+ 17 23579
+ 51 23614
+ 102 23596
+ 51 23616
= 23617 250
= 23616 1
+ 17 23578
+ 51 23620
+ 102 23595
+ 51 23622
= 23623 250
= 23622 1
+ 17 23577
+ 51 23626
+ 102 23594
+ 51 23628
= 23629 250
= 23628 1
+ 17 23576
+ 51 23632
+ 102 23593
+ 51 23634
= 23635 250
= 23634 1
+ 17 23575
+ 51 23638
+ 102 23592
+ 51 23640
= 23641 250
= 23640 1
+ 17 23574
+ 51 23644
+ 102 23591
+ 51 23646
= 23647 250
= 23646 1
+ 17 23573
+ 51 23650
+ 102 23590
+ 51 23652
= 23653 250
= 23652 1
+ 17 23572
+ 1 23656
+ 102 23589
+ 5 23658
= 23659 8
= 23658 1
+ 17 23571
+ 1 23662
+ 102 23588
+ 5 23664
= 23665 8
= 23664 1
+ 17 23570
+ 1 23668
+ 102 23587
+ 5 23670
= 23671 8
= 23670 1
+ 17 23569
+ 64 23674
+ 102 23586
+ 802 23676
= 23677 4140
= 23676 1
+ 17 23568
+ 5 23680
+ 102 23585
+ 17 23682
= 23683 25
= 23682 1
+ 17 23567
+ 5 23686
+ 102 23584
+ 17 23688
= 23689 25
spec 19541 8908 19542
refl 23687
law 23692
subst 23690 23686 23357 23691 23693
spec 19541 23567 19542
subst 23685 23687 23358 23694 23695
refl 23681
law 23697
subst 23684 23680 23358 23696 23698
spec 19541 23568 19542
subst 23679 23681 23359 23699 23700
refl 23675
law 23702
subst 23678 23674 23359 23701 23703
spec 19579 23569 19580
subst 23673 23675 23360 23704 23705
refl 23669
law 23707
subst 23672 23668 23360 23706 23708
spec 4146 23570 19591
subst 23667 23669 23361 23709 23710
refl 23663
law 23712
subst 23666 23662 23361 23711 23713
spec 4146 23571 19591
subst 23661 23663 23362 23714 23715
refl 23657
law 23717
subst 23660 23656 23362 23716 23718
spec 4146 23572 19591
subst 23655 23657 23363 23719 23720
refl 23651
law 23722
subst 23654 23650 23363 23721 23723
spec 23517 23573 23518
subst 23649 23651 23364 23724 23725
refl 23645
law 23727
subst 23648 23644 23364 23726 23728
spec 23517 23574 23518
subst 23643 23645 23365 23729 23730
refl 23639
law 23732
subst 23642 23638 23365 23731 23733
spec 23517 23575 23518
subst 23637 23639 23366 23734 23735
refl 23633
law 23737
subst 23636 23632 23366 23736 23738
spec 23517 23576 23518
subst 23631 23633 23367 23739 23740
refl 23627
law 23742
subst 23630 23626 23367 23741 23743
spec 23517 23577 23518
subst 23625 23627 23368 23744 23745
refl 23621
law 23747
subst 23624 23620 23368 23746 23748
spec 23517 23578 23518
subst 23619 23621 23369 23749 23750
refl 23615
law 23752
subst 23618 23614 23369 23751 23753
spec 23517 23579 23518
subst 23613 23615 23370 23754 23755
refl 23609
law 23757
subst 23612 23608 23370 23756 23758
spec 23517 23580 23518
subst 23607 23609 23371 23759 23760
refl 23603
law 23762
subst 23606 23602 23371 23761 23763
spec 23517 23581 23518
subst 23601 23603 23372 23764 23765
+ 8908 21996
+ 17 23767
+ 14824 14779
+ 102 23769
= 23770 103
= 23769 1
+ 64 21095
+ 1 23773
+ 1 23774
+ 1 23775
+ 51 23776
+ 51 23777
+ 51 23778
+ 51 23779
+ 51 23780
+ 51 23781
+ 51 23782
+ 51 23783
+ 51 23784
+ 17 23785
+ 802 21106
+ 5 23787
+ 5 23788
+ 5 23789
+ 51 23790
+ 51 23791
+ 51 23792
+ 51 23793
+ 51 23794
+ 51 23795
+ 51 23796
+ 51 23797
+ 51 23798
+ 102 23799
= 23800 1
+ 17 23784
+ 51 23802
+ 102 23798
+ 51 23804
= 23805 250
= 23804 1
+ 17 23783
+ 51 23808
+ 102 23797
+ 51 23810
= 23811 250
= 23810 1
+ 17 23782
+ 51 23814
+ 102 23796
+ 51 23816
= 23817 250
= 23816 1
+ 17 23781
+ 51 23820
+ 102 23795
+ 51 23822
= 23823 250
= 23822 1
+ 17 23780
+ 51 23826
+ 102 23794
+ 51 23828
= 23829 250
= 23828 1
+ 17 23779
+ 51 23832
+ 102 23793
+ 51 23834
= 23835 250
= 23834 1
+ 17 23778
+ 51 23838
+ 102 23792
+ 51 23840
= 23841 250
= 23840 1
+ 17 23777
+ 51 23844
+ 102 23791
+ 51 23846
= 23847 250
= 23846 1
+ 17 23776
+ 51 23850
+ 102 23790
+ 51 23852
= 23853 250
= 23852 1
+ 17 23775
+ 1 23856
+ 102 23789
+ 5 23858
= 23859 8
= 23858 1
+ 17 23774
+ 1 23862
+ 102 23788
+ 5 23864
= 23865 8
= 23864 1
+ 17 23773
+ 1 23868
+ 102 23787
+ 5 23870
= 23871 8
= 23870 1
+ 17 21095
+ 64 23874
+ 102 21106
+ 802 23876
= 23877 4140
= 23876 1
+ 17 21094
+ 5 23880
+ 102 21105
+ 17 23882
= 23883 25
= 23882 1
+ 17 21093
+ 5 23886
+ 102 21104
+ 17 23888
= 23889 25
spec 19541 8907 19542
refl 23887
law 23892
subst 23890 23886 23567 23891 23893
spec 19541 21093 19542
subst 23885 23887 23568 23894 23895
refl 23881
law 23897
subst 23884 23880 23568 23896 23898
spec 19541 21094 19542
subst 23879 23881 23569 23899 23900
refl 23875
law 23902
subst 23878 23874 23569 23901 23903
spec 19579 21095 19580
subst 23873 23875 23570 23904 23905
refl 23869
law 23907
subst 23872 23868 23570 23906 23908
spec 4146 23773 19591
subst 23867 23869 23571 23909 23910
refl 23863
law 23912
subst 23866 23862 23571 23911 23913
spec 4146 23774 19591
subst 23861 23863 23572 23914 23915
refl 23857
law 23917
subst 23860 23856 23572 23916 23918
spec 4146 23775 19591
subst 23855 23857 23573 23919 23920
refl 23851
law 23922
subst 23854 23850 23573 23921 23923
spec 23517 23776 23518
subst 23849 23851 23574 23924 23925
refl 23845
law 23927
subst 23848 23844 23574 23926 23928
spec 23517 23777 23518
subst 23843 23845 23575 23929 23930
refl 23839
law 23932
subst 23842 23838 23575 23931 23933
spec 23517 23778 23518
subst 23837 23839 23576 23934 23935
refl 23833
law 23937
subst 23836 23832 23576 23936 23938
spec 23517 23779 23518
subst 23831 23833 23577 23939 23940
refl 23827
law 23942
subst 23830 23826 23577 23941 23943
spec 23517 23780 23518
subst 23825 23827 23578 23944 23945
refl 23821
law 23947
subst 23824 23820 23578 23946 23948
spec 23517 23781 23518
subst 23819 23821 23579 23949 23950
refl 23815
law 23952
subst 23818 23814 23579 23951 23953
spec 23517 23782 23518
subst 23813 23815 23580 23954 23955
refl 23809
law 23957
subst 23812 23808 23580 23956 23958
spec 23517 23783 23518
subst 23807 23809 23581 23959 23960
refl 23803
law 23962
subst 23806 23802 23581 23961 23963
spec 23517 23784 23518
subst 23801 23803 23582 23964 23965
+ 8907 21996
+ 17 23967
+ 14782 14779
+ 102 23969
= 23970 103
= 23969 1
+ 5 12203
+ 64 23973
+ 1 23974
+ 1 23975
+ 1 23976
+ 51 23977
+ 51 23978
+ 51 23979
+ 51 23980
+ 51 23981
+ 51 23982
+ 51 23983
+ 51 23984
+ 51 23985
+ 17 23986
+ 17 21706
+ 802 23988
+ 5 23989
+ 5 23990
+ 5 23991
+ 51 23992
+ 51 23993
+ 51 23994
+ 51 23995
+ 51 23996
+ 51 23997
+ 51 23998
+ 51 23999
+ 51 24000
+ 102 24001
= 24002 1
+ 17 23985
+ 51 24004
+ 102 24000
+ 51 24006
= 24007 250
= 24006 1
+ 17 23984
+ 51 24010
+ 102 23999
+ 51 24012
= 24013 250
= 24012 1
+ 17 23983
+ 51 24016
+ 102 23998
+ 51 24018
= 24019 250
= 24018 1
+ 17 23982
+ 51 24022
+ 102 23997
+ 51 24024
= 24025 250
= 24024 1
+ 17 23981
+ 51 24028
+ 102 23996
+ 51 24030
= 24031 250
= 24030 1
+ 17 23980
+ 51 24034
+ 102 23995
+ 51 24036
= 24037 250
= 24036 1
+ 17 23979
+ 51 24040
+ 102 23994
+ 51 24042
= 24043 250
= 24042 1
+ 17 23978
+ 51 24046
+ 102 23993
+ 51 24048
= 24049 250
= 24048 1
+ 17 23977
+ 51 24052
+ 102 23992
+ 51 24054
= 24055 250
= 24054 1
+ 17 23976
+ 1 24058
+ 102 23991
+ 5 24060
= 24061 8
= 24060 1
+ 17 23975
+ 1 24064
+ 102 23990
+ 5 24066
= 24067 8
= 24066 1
+ 17 23974
+ 1 24070
+ 102 23989
+ 5 24072
= 24073 8
= 24072 1
+ 17 23973
+ 64 24076
+ 102 23988
+ 802 24078
= 24079 4140
= 24078 1
+ 5 21747
+ 17 21749
= 24083 25
refl 24082
law 24085
subst 24084 21747 21094 21763 24086
spec 19541 12203 19542
subst 24081 24082 21095 24087 24088
refl 24077
law 24090
subst 24080 24076 21095 24089 24091
spec 19579 23973 19580
subst 24075 24077 23773 24092 24093
refl 24071
law 24095
subst 24074 24070 23773 24094 24096
spec 4146 23974 19591
subst 24069 24071 23774 24097 24098
refl 24065
law 24100
subst 24068 24064 23774 24099 24101
spec 4146 23975 19591
subst 24063 24065 23775 24102 24103
refl 24059
law 24105
subst 24062 24058 23775 24104 24106
spec 4146 23976 19591
subst 24057 24059 23776 24107 24108
refl 24053
law 24110
subst 24056 24052 23776 24109 24111
spec 23517 23977 23518
subst 24051 24053 23777 24112 24113
refl 24047
law 24115
subst 24050 24046 23777 24114 24116
spec 23517 23978 23518
subst 24045 24047 23778 24117 24118
refl 24041
law 24120
subst 24044 24040 23778 24119 24121
spec 23517 23979 23518
subst 24039 24041 23779 24122 24123
refl 24035
law 24125
subst 24038 24034 23779 24124 24126
spec 23517 23980 23518
subst 24033 24035 23780 24127 24128
refl 24029
law 24130
subst 24032 24028 23780 24129 24131
spec 23517 23981 23518
subst 24027 24029 23781 24132 24133
refl 24023
law 24135
subst 24026 24022 23781 24134 24136
spec 23517 23982 23518
subst 24021 24023 23782 24137 24138
refl 24017
law 24140
subst 24020 24016 23782 24139 24141
spec 23517 23983 23518
subst 24015 24017 23783 24142 24143
refl 24011
law 24145
subst 24014 24010 23783 24144 24146
spec 23517 23984 23518
subst 24009 24011 23784 24147 24148
refl 24005
law 24150
subst 24008 24004 23784 24149 24151
spec 23517 23985 23518
subst 24003 24005 23785 24152 24153
+ 8867 21996
+ 17 24155
+ 14781 14779
+ 102 24157
= 24158 103
= 24157 1
+ 5 12259
+ 64 24161
+ 1 24162
+ 1 24163
+ 1 24164
+ 51 24165
+ 51 24166
+ 51 24167
+ 51 24168
+ 51 24169
+ 51 24170
+ 51 24171
+ 51 24172
+ 51 24173
+ 17 24174
+ 17 21698
+ 17 24176
+ 802 24177
+ 5 24178
+ 5 24179
+ 5 24180
+ 51 24181
+ 51 24182
+ 51 24183
+ 51 24184
+ 51 24185
+ 51 24186
+ 51 24187
+ 51 24188
+ 51 24189
+ 102 24190
= 24191 1
+ 17 24173
+ 51 24193
+ 102 24189
+ 51 24195
= 24196 250
= 24195 1
+ 17 24172
+ 51 24199
+ 102 24188
+ 51 24201
= 24202 250
= 24201 1
+ 17 24171
+ 51 24205
+ 102 24187
+ 51 24207
= 24208 250
= 24207 1
+ 17 24170
+ 51 24211
+ 102 24186
+ 51 24213
= 24214 250
= 24213 1
+ 17 24169
+ 51 24217
+ 102 24185
+ 51 24219
= 24220 250
= 24219 1
+ 17 24168
+ 51 24223
+ 102 24184
+ 51 24225
= 24226 250
= 24225 1
+ 17 24167
+ 51 24229
+ 102 24183
+ 51 24231
= 24232 250
= 24231 1
+ 17 24166
+ 51 24235
+ 102 24182
+ 51 24237
= 24238 250
= 24237 1
+ 17 24165
+ 51 24241
+ 102 24181
+ 51 24243
= 24244 250
= 24243 1
+ 17 24164
+ 1 24247
+ 102 24180
+ 5 24249
= 24250 8
= 24249 1
+ 17 24163
+ 1 24253
+ 102 24179
+ 5 24255
= 24256 8
= 24255 1
+ 17 24162
+ 1 24259
+ 102 24178
+ 5 24261
= 24262 8
= 24261 1
+ 17 24161
+ 64 24265
+ 102 24177
+ 802 24267
= 24268 4140
= 24267 1
+ 5 12260
+ 102 24176
+ 17 24272
= 24273 25
= 24272 1
+ 17 21822
= 24276 25
refl 12263
law 24278
subst 24277 4259 12202 21825 24279
spec 19541 4114 19542
subst 24275 12263 12203 24280 24281
refl 24271
law 24283
subst 24274 12260 12203 24282 24284
spec 19541 12259 19542
subst 24270 24271 23973 24285 24286
refl 24266
law 24288
subst 24269 24265 23973 24287 24289
spec 19579 24161 19580
subst 24264 24266 23974 24290 24291
refl 24260
law 24293
subst 24263 24259 23974 24292 24294
spec 4146 24162 19591
subst 24258 24260 23975 24295 24296
refl 24254
law 24298
subst 24257 24253 23975 24297 24299
spec 4146 24163 19591
subst 24252 24254 23976 24300 24301
refl 24248
law 24303
subst 24251 24247 23976 24302 24304
spec 4146 24164 19591
subst 24246 24248 23977 24305 24306
refl 24242
law 24308
subst 24245 24241 23977 24307 24309
spec 23517 24165 23518
subst 24240 24242 23978 24310 24311
refl 24236
law 24313
subst 24239 24235 23978 24312 24314
spec 23517 24166 23518
subst 24234 24236 23979 24315 24316
refl 24230
law 24318
subst 24233 24229 23979 24317 24319
spec 23517 24167 23518
subst 24228 24230 23980 24320 24321
refl 24224
law 24323
subst 24227 24223 23980 24322 24324
spec 23517 24168 23518
subst 24222 24224 23981 24325 24326
refl 24218
law 24328
subst 24221 24217 23981 24327 24329
spec 23517 24169 23518
subst 24216 24218 23982 24330 24331
refl 24212
law 24333
subst 24215 24211 23982 24332 24334
spec 23517 24170 23518
subst 24210 24212 23983 24335 24336
refl 24206
law 24338
subst 24209 24205 23983 24337 24339
spec 23517 24171 23518
subst 24204 24206 23984 24340 24341
refl 24200
law 24343
subst 24203 24199 23984 24342 24344
spec 23517 24172 23518
subst 24198 24200 23985 24345 24346
refl 24194
law 24348
subst 24197 24193 23985 24347 24349
spec 23517 24173 23518
subst 24192 24194 23986 24350 24351
+ 17 21996
+ 17 24353
+ 102 14779
+ 102 24355
= 24356 103
= 24355 1
+ 17 21995
+ 51 24359
+ 102 14778
+ 51 24361
= 24362 250
= 24361 1
+ 17 21994
+ 51 24365
+ 102 14777
+ 51 24367
= 24368 250
= 24367 1
+ 17 21993
+ 51 24371
+ 102 14776
+ 51 24373
= 24374 250
= 24373 1
+ 17 21992
+ 51 24377
+ 102 14775
+ 51 24379
= 24380 250
= 24379 1
+ 17 21991
+ 51 24383
+ 102 14774
+ 51 24385
= 24386 250
= 24385 1
+ 17 21990
+ 51 24389
+ 102 14773
+ 51 24391
= 24392 250
= 24391 1
+ 17 21989
+ 51 24395
+ 102 14772
+ 51 24397
= 24398 250
= 24397 1
+ 17 21988
+ 51 24401
+ 102 14771
+ 51 24403
= 24404 250
= 24403 1
+ 17 21987
+ 51 24407
+ 102 14770
+ 51 24409
= 24410 250
= 24409 1
+ 17 11753
+ 1 24413
+ 102 11757
+ 5 24415
= 24416 8
= 24415 1
+ 17 11752
+ 1 24419
+ 102 11756
+ 5 24421
= 24422 8
= 24421 1
+ 17 10798
+ 1 24425
+ 102 11755
+ 5 24427
= 24428 8
= 24427 1
+ 17 3756
+ 64 24431
+ 102 8907
+ 802 24433
= 24434 4140
= 24433 1
+ 5 12272
+ 102 8867
+ 17 24438
= 24439 25
= 24438 1
+ 17 14704
= 24442 25
refl 12277
law 24444
subst 24443 18 4114 21934 24445
spec 19541 5 19542
subst 24441 12277 12259 24446 24447
refl 24437
law 24449
subst 24440 12272 12259 24448 24450
spec 19541 3576 19542
subst 24436 24437 24161 24451 24452
refl 24432
law 24454
subst 24435 24431 24161 24453 24455
spec 19579 3756 19580
subst 24430 24432 24162 24456 24457
refl 24426
law 24459
subst 24429 24425 24162 24458 24460
spec 4146 10798 19591
subst 24424 24426 24163 24461 24462
refl 24420
law 24464
subst 24423 24419 24163 24463 24465
spec 4146 11752 19591
subst 24418 24420 24164 24466 24467
refl 24414
law 24469
subst 24417 24413 24164 24468 24470
spec 4146 11753 19591
subst 24412 24414 24165 24471 24472
refl 24408
law 24474
subst 24411 24407 24165 24473 24475
spec 23517 21987 23518
subst 24406 24408 24166 24476 24477
refl 24402
law 24479
subst 24405 24401 24166 24478 24480
spec 23517 21988 23518
subst 24400 24402 24167 24481 24482
refl 24396
law 24484
subst 24399 24395 24167 24483 24485
spec 23517 21989 23518
subst 24394 24396 24168 24486 24487
refl 24390
law 24489
subst 24393 24389 24168 24488 24490
spec 23517 21990 23518
subst 24388 24390 24169 24491 24492
refl 24384
law 24494
subst 24387 24383 24169 24493 24495
spec 23517 21991 23518
subst 24382 24384 24170 24496 24497
refl 24378
law 24499
subst 24381 24377 24170 24498 24500
spec 23517 21992 23518
subst 24376 24378 24171 24501 24502
refl 24372
law 24504
subst 24375 24371 24171 24503 24505
spec 23517 21993 23518
subst 24370 24372 24172 24506 24507
refl 24366
law 24509
subst 24369 24365 24172 24508 24510
spec 23517 21994 23518
subst 24364 24366 24173 24511 24512
refl 24360
law 24514
subst 24363 24359 24173 24513 24515
spec 23517 21995 23518
subst 24358 24360 24174 24516 24517
refl 24354
law 24519
subst 24357 24353 24174 24518 24520
spec 17466 21996 17472
subst 24160 24354 24175 24521 24522
subst 24160 24175 23986 24352 24523
refl 24156
law 24525
subst 24159 24155 23986 24524 24526
spec 17481 21996 17482
subst 23972 24156 23987 24527 24528
subst 23972 23987 23785 24154 24529
refl 23968
law 24531
subst 23971 23967 23785 24530 24532
spec 20417 21996 20418
subst 23772 23968 23786 24533 24534
subst 23772 23786 23582 23966 24535
refl 23768
law 24537
subst 23771 23767 23582 24536 24538
spec 20427 21996 20428
subst 23566 23768 23583 24539 24540
subst 23566 23583 23372 23766 24541
refl 23562
law 24543
subst 23565 23561 23372 24542 24544
spec 20437 21996 20438
subst 23356 23562 23373 24545 24546
subst 23356 23373 23162 23560 24547
refl 23352
law 24549
subst 23355 23351 23162 24548 24550
spec 20447 21996 20448
subst 23146 23352 23163 24551 24552
subst 23146 23163 22992 23350 24553
refl 23142
law 24555
subst 23145 23141 22992 24554 24556
spec 20457 21996 20458
subst 22979 23142 22993 24557 24558
subst 22979 22993 22825 23140 24559
refl 22975
law 24561
subst 22978 22974 22825 24560 24562
spec 20467 21996 20468
subst 22812 22975 22826 24563 24564
subst 22812 22826 22658 22973 24565
refl 22808
law 24567
subst 22811 22807 22658 24566 24568
spec 20477 21996 20478
subst 22645 22808 22659 24569 24570
subst 22645 22659 22487 22806 24571
refl 22641
law 24573
subst 22644 22640 22487 24572 24574
+ 21998 1
+ 812 20475
= 24576 24577
spec 4702 11330 4703
spec 24578 21996 24579
subst 22474 22641 22488 24575 24580
subst 22474 22488 22368 22639 24581
refl 22470
law 24583
subst 22473 22469 22368 24582 24584
+ 21999 1
+ 5 24576
= 24586 24587
spec 22 21965 3609
spec 24588 21996 24589
subst 22359 22470 22369 24585 24590
subst 22359 22369 22253 22468 24591
refl 22355
law 24593
subst 22358 22354 22253 24592 24594
+ 22000 1
+ 5 24586
= 24596 24597
spec 22 21966 3609
spec 24598 21996 24599
subst 22244 22355 22254 24595 24600
subst 22244 22254 22138 22353 24601
refl 22240
law 24603
subst 22243 22239 22138 24602 24604
+ 22001 1
+ 5 24596
= 24606 24607
spec 22 21967 3609
spec 24608 21996 24609
subst 22129 22240 22139 24605 24610
subst 22129 22139 18375 22238 24611
refl 22125
law 24613
subst 22128 22124 18375 24612 24614
+ 22002 1
+ 51 24606
= 24616 24617
spec 1584 21968 1585
spec 24618 21996 24619
subst 22123 22125 18376 24615 24620
refl 22119
law 24622
subst 22122 22118 18376 24621 24623
+ 22003 1
+ 51 24616
= 24625 24626
spec 1584 21969 1585
spec 24627 21996 24628
subst 22117 22119 18377 24624 24629
refl 22113
law 24631
subst 22116 22112 18377 24630 24632
+ 22004 1
+ 51 24625
= 24634 24635
spec 1584 21970 1585
spec 24636 21996 24637
subst 22111 22113 18378 24633 24638
refl 22107
law 24640
subst 22110 22106 18378 24639 24641
+ 22005 1
+ 51 24634
= 24643 24644
spec 1584 21971 1585
spec 24645 21996 24646
subst 22105 22107 18379 24642 24647
refl 22101
law 24649
subst 22104 22100 18379 24648 24650
+ 22006 1
+ 51 24643
= 24652 24653
spec 1584 21972 1585
spec 24654 21996 24655
subst 22099 22101 18380 24651 24656
refl 22095
law 24658
subst 22098 22094 18380 24657 24659
+ 22007 1
+ 51 24652
= 24661 24662
spec 1584 21973 1585
spec 24663 21996 24664
subst 22093 22095 18381 24660 24665
refl 22089
law 24667
subst 22092 22088 18381 24666 24668
+ 22008 1
+ 51 24661
= 24670 24671
spec 1584 21974 1585
spec 24672 21996 24673
subst 22087 22089 18382 24669 24674
refl 22083
law 24676
subst 22086 22082 18382 24675 24677
+ 22009 1
+ 51 24670
= 24679 24680
spec 1584 21975 1585
spec 24681 21996 24682
subst 22081 22083 18383 24678 24683
refl 22077
law 24685
subst 22080 22076 18383 24684 24686
+ 22010 1
+ 51 24679
= 24688 24689
spec 1584 21976 1585
spec 24690 21996 24691
subst 22075 22077 18384 24687 24692
refl 22071
law 24694
subst 22074 22070 18384 24693 24695
+ 22011 1
+ 51 24688
= 24697 24698
spec 1584 21977 1585
spec 24699 21996 24700
subst 22069 22071 18385 24696 24701
refl 22065
law 24703
subst 22068 22064 18385 24702 24704
+ 22012 1
+ 51 24697
= 24706 24707
spec 1584 21978 1585
spec 24708 21996 24709
subst 22063 22065 18386 24705 24710
refl 22059
law 24712
subst 22062 22058 18386 24711 24713
+ 22013 1
+ 51 24706
= 24715 24716
spec 1584 21979 1585
spec 24717 21996 24718
subst 22057 22059 18387 24714 24719
refl 22053
law 24721
subst 22056 22052 18387 24720 24722
+ 22014 1
+ 51 24715
= 24724 24725
spec 1584 21980 1585
spec 24726 21996 24727
subst 22051 22053 18388 24723 24728
refl 22047
law 24730
subst 22050 22046 18388 24729 24731
+ 22015 1
+ 51 24724
= 24733 24734
spec 1584 21981 1585
spec 24735 21996 24736
subst 22045 22047 18389 24732 24737
refl 22041
law 24739
subst 22044 22040 18389 24738 24740
+ 22016 1
+ 51 24733
= 24742 24743
spec 1584 21982 1585
spec 24744 21996 24745
subst 22039 22041 18390 24741 24746
refl 22035
law 24748
subst 22038 22034 18390 24747 24749
+ 22017 1
+ 51 24742
= 24751 24752
spec 1584 21983 1585
spec 24753 21996 24754
subst 22033 22035 18391 24750 24755
refl 22029
law 24757
subst 22032 22028 18391 24756 24758
+ 22018 1
+ 51 24751
= 24760 24761
spec 1584 21984 1585
spec 24762 21996 24763
subst 22027 22029 18392 24759 24764
refl 22023
law 24766
subst 22026 22022 18392 24765 24767
+ 22019 1
+ 51 24760
= 24769 24770
spec 1584 21985 1585
spec 24771 21996 24772
subst 22021 22023 18393 24768 24773
+ 21986 14686
+ 22019 14683
= 24776 24769
= 14683 1
* 3842 3839
= 17987 1
+ 51 11753
+ 51 24781
+ 51 24782
+ 51 24783
+ 51 24784
+ 51 24785
+ 3839 24786
= 17999 1
+ 1578 24786
+ 51 24789
= 18009 250
= 18008 1
+ 250 24786
+ 51 24793
= 18015 250
= 18014 1
+ 1 24786
+ 51 24797
= 18021 250
= 18020 1
+ 1 24785
+ 51 24801
= 18027 250
= 18026 1
+ 1 24784
+ 51 24805
= 18033 250
= 18032 1
+ 1 24783
+ 51 24809
= 18039 250
= 18038 1
+ 1 24782
+ 51 24813
= 18045 250
= 18044 1
+ 1 24781
+ 51 24817
= 18051 250
spec 3788 11753 3790
refl 24818
law 24821
subst 24819 24817 21988 24820 24822
spec 3788 24781 3790
subst 24816 24818 21989 24823 24824
refl 24814
law 24826
subst 24815 24813 21989 24825 24827
spec 3788 24782 3790
subst 24812 24814 21990 24828 24829
refl 24810
law 24831
subst 24811 24809 21990 24830 24832
spec 3788 24783 3790
subst 24808 24810 21991 24833 24834
refl 24806
law 24836
subst 24807 24805 21991 24835 24837
spec 3788 24784 3790
subst 24804 24806 21992 24838 24839
refl 24802
law 24841
subst 24803 24801 21992 24840 24842
spec 3788 24785 3790
subst 24800 24802 21993 24843 24844
refl 24798
law 24846
subst 24799 24797 21993 24845 24847
spec 1583 24786 4195
subst 24796 24798 21994 24848 24849
refl 24794
law 24851
subst 24795 24793 21994 24850 24852
spec 6449 24786 6450
subst 24792 24794 21995 24853 24854
refl 24790
law 24856
subst 24791 24789 21995 24855 24857
spec 6458 24786 6459
subst 24788 24790 21996 24858 24859
* 3841 3839
+ 7458 24861
= 18097 1
+ 3839 24861
= 18101 6456
= 18096 1
+ 51 11752
+ 51 24867
+ 51 24868
+ 3839 24869
= 18108 1
+ 1578 24869
+ 51 24872
= 18115 250
= 18114 1
+ 250 24869
+ 51 24876
= 18121 250
= 18120 1
+ 1 24869
+ 51 24880
= 18127 250
= 18126 1
+ 1 24868
+ 51 24884
= 18133 250
= 18132 1
+ 1 24867
+ 51 24888
= 18139 250
spec 3788 11752 3790
refl 24889
law 24892
subst 24890 24888 24781 24891 24893
spec 3788 24867 3790
subst 24887 24889 24782 24894 24895
refl 24885
law 24897
subst 24886 24884 24782 24896 24898
spec 3788 24868 3790
subst 24883 24885 24783 24899 24900
refl 24881
law 24902
subst 24882 24880 24783 24901 24903
spec 1583 24869 4195
subst 24879 24881 24784 24904 24905
refl 24877
law 24907
subst 24878 24876 24784 24906 24908
spec 6449 24869 6450
subst 24875 24877 24785 24909 24910
refl 24873
law 24912
subst 24874 24872 24785 24911 24913
spec 6458 24869 6459
subst 24871 24873 24786 24914 24915
* 1580 3839
+ 7458 24917
= 18170 1
+ 3839 24917
= 18174 6456
= 18169 1
+ 3839 10798
= 18178 1
+ 1578 10798
+ 51 24925
= 18182 250
= 18181 1
+ 250 10798
+ 51 24929
= 18188 250
spec 1583 10798 4195
refl 24930
law 24933
subst 24931 24929 24867 24932 24934
spec 6449 10798 6450
subst 24928 24930 24868 24935 24936
refl 24926
law 24938
subst 24927 24925 24868 24937 24939
spec 6458 10798 6459
subst 24924 24926 24869 24940 24941
+ 7458 10802
= 18203 1
+ 3839 10802
= 18207 6456
refl 24945
law 24947
subst 24946 10802 10798 10882 24948
= 18203 10886
refl 24943
law 24951
subst 24950 7458 3839 7503 24952
subst 24944 24945 24923 24949 24953
spec 14018 3839 14019
subst 24922 24943 24923 24954 24955
subst 24922 24923 24869 24942 24956
refl 24920
law 24958
subst 24921 24917 24869 24957 24959
+ 1 18169
= 18170 24961
refl 24918
law 24963
subst 24962 7458 3839 7503 24964
subst 24919 24920 24870 24960 24965
spec 14034 3839 14035
subst 24866 24918 24870 24966 24967
subst 24866 24870 24786 24916 24968
refl 24864
law 24970
subst 24865 24861 24786 24969 24971
+ 1 18096
= 18097 24973
refl 24862
law 24975
subst 24974 7458 3839 7503 24976
subst 24863 24864 24787 24972 24977
spec 14050 3839 14051
subst 24780 24862 24787 24978 24979
subst 24780 24787 21996 24860 24980
* 3842 5653
= 18317 14048
refl 24982
law 24984
subst 24983 5653 3839 17980 24985
= 14683 17984
refl 14686
law 24988
subst 24987 14671 3842 18325 24989
subst 24778 24982 24779 24986 24990
subst 24778 24779 21996 24981 24991
refl 24775
law 24993
subst 24777 14686 21996 24992 24994
+ 1 14683
= 14698 24996
= 14697 1
+ 1 17378
+ 1 24999
+ 1 25000
+ 51 25001
+ 51 25002
+ 51 25003
+ 51 25004
+ 51 25005
+ 51 25006
+ 51 25007
+ 51 25008
+ 51 25009
+ 14779 25010
+ 5 17382
+ 5 25012
+ 5 25013
+ 51 25014
+ 51 25015
+ 51 25016
+ 51 25017
+ 51 25018
+ 51 25019
+ 51 25020
+ 51 25021
+ 51 25022
+ 14795 25023
= 25024 1
+ 14778 25010
+ 51 25026
+ 14794 25023
+ 51 25028
= 25029 250
= 25028 1
+ 14777 25010
+ 51 25032
+ 14793 25023
+ 51 25034
= 25035 250
= 25034 1
+ 14776 25010
+ 51 25038
+ 14792 25023
+ 51 25040
= 25041 250
= 25040 1
+ 14775 25010
+ 51 25044
+ 14791 25023
+ 51 25046
= 25047 250
= 25046 1
+ 14774 25010
+ 51 25050
+ 14790 25023
+ 51 25052
= 25053 250
= 25052 1
+ 14773 25010
+ 51 25056
+ 14789 25023
+ 51 25058
= 25059 250
= 25058 1
+ 14772 25010
+ 51 25062
+ 14788 25023
+ 51 25064
= 25065 250
= 25064 1
+ 14771 25010
+ 51 25068
+ 14787 25023
+ 51 25070
= 25071 250
= 25070 1
+ 14770 25010
+ 51 25074
+ 14786 25023
+ 51 25076
= 25077 250
= 25076 1
+ 4330 11329
+ 1 25080
+ 1 25081
+ 1 25082
+ 51 25083
+ 51 25084
+ 51 25085
+ 51 25086
+ 51 25087
+ 51 25088
+ 51 25089
+ 51 25090
+ 51 25091
+ 5 25092
+ 812 18409
+ 5 25094
+ 5 25095
+ 5 25096
+ 51 25097
+ 51 25098
+ 51 25099
+ 51 25100
+ 51 25101
+ 51 25102
+ 51 25103
+ 51 25104
+ 51 25105
+ 17 25106
= 25107 1
+ 5 25091
+ 51 25109
+ 17 25105
+ 51 25111
= 25112 250
= 25111 1
+ 5 25090
+ 51 25115
+ 17 25104
+ 51 25117
= 25118 250
= 25117 1
+ 5 25089
+ 51 25121
+ 17 25103
+ 51 25123
= 25124 250
= 25123 1
+ 5 25088
+ 51 25127
+ 17 25102
+ 51 25129
= 25130 250
= 25129 1
+ 5 25087
+ 51 25133
+ 17 25101
+ 51 25135
= 25136 250
= 25135 1
+ 5 25086
+ 51 25139
+ 17 25100
+ 51 25141
= 25142 250
= 25141 1
+ 5 25085
+ 51 25145
+ 17 25099
+ 51 25147
= 25148 250
= 25147 1
+ 5 25084
+ 51 25151
+ 17 25098
+ 51 25153
= 25154 250
= 25153 1
+ 5 25083
+ 51 25157
+ 17 25097
+ 51 25159
= 25160 250
= 25159 1
+ 5 25082
+ 1 25163
+ 17 25096
+ 5 25165
= 25166 8
= 25165 1
+ 5 25081
+ 1 25169
+ 17 25095
+ 5 25171
= 25172 8
= 25171 1
+ 5 25080
+ 1 25175
+ 17 25094
+ 5 25177
= 25178 8
spec 16610 11329 16611
refl 25176
law 25181
subst 25179 25175 21965 25180 25182
spec 32 25080 4262
subst 25174 25176 21966 25183 25184
refl 25170
law 25186
subst 25173 25169 21966 25185 25187
spec 32 25081 4262
subst 25168 25170 21967 25188 25189
refl 25164
law 25191
subst 25167 25163 21967 25190 25192
spec 32 25082 4262
subst 25162 25164 21968 25193 25194
refl 25158
law 25196
subst 25161 25157 21968 25195 25197
spec 11104 25083 11105
subst 25156 25158 21969 25198 25199
refl 25152
law 25201
subst 25155 25151 21969 25200 25202
spec 11104 25084 11105
subst 25150 25152 21970 25203 25204
refl 25146
law 25206
subst 25149 25145 21970 25205 25207
spec 11104 25085 11105
subst 25144 25146 21971 25208 25209
refl 25140
law 25211
subst 25143 25139 21971 25210 25212
spec 11104 25086 11105
subst 25138 25140 21972 25213 25214
refl 25134
law 25216
subst 25137 25133 21972 25215 25217
spec 11104 25087 11105
subst 25132 25134 21973 25218 25219
refl 25128
law 25221
subst 25131 25127 21973 25220 25222
spec 11104 25088 11105
subst 25126 25128 21974 25223 25224
refl 25122
law 25226
subst 25125 25121 21974 25225 25227
spec 11104 25089 11105
subst 25120 25122 21975 25228 25229
refl 25116
law 25231
subst 25119 25115 21975 25230 25232
spec 11104 25090 11105
subst 25114 25116 21976 25233 25234
refl 25110
law 25236
subst 25113 25109 21976 25235 25237
spec 11104 25091 11105
subst 25108 25110 21977 25238 25239
+ 11757 25010
+ 5 25241
+ 14785 25023
+ 17 25243
= 25244 25
= 25243 1
+ 4330 11328
+ 1 25247
+ 1 25248
+ 1 25249
+ 51 25250
+ 51 25251
+ 51 25252
+ 51 25253
+ 51 25254
+ 51 25255
+ 51 25256
+ 51 25257
+ 51 25258
+ 5 25259
+ 812 18408
+ 5 25261
+ 5 25262
+ 5 25263
+ 51 25264
+ 51 25265
+ 51 25266
+ 51 25267
+ 51 25268
+ 51 25269
+ 51 25270
+ 51 25271
+ 51 25272
+ 17 25273
= 25274 1
+ 5 25258
+ 51 25276
+ 17 25272
+ 51 25278
= 25279 250
= 25278 1
+ 5 25257
+ 51 25282
+ 17 25271
+ 51 25284
= 25285 250
= 25284 1
+ 5 25256
+ 51 25288
+ 17 25270
+ 51 25290
= 25291 250
= 25290 1
+ 5 25255
+ 51 25294
+ 17 25269
+ 51 25296
= 25297 250
= 25296 1
+ 5 25254
+ 51 25300
+ 17 25268
+ 51 25302
= 25303 250
= 25302 1
+ 5 25253
+ 51 25306
+ 17 25267
+ 51 25308
= 25309 250
= 25308 1
+ 5 25252
+ 51 25312
+ 17 25266
+ 51 25314
= 25315 250
= 25314 1
+ 5 25251
+ 51 25318
+ 17 25265
+ 51 25320
= 25321 250
= 25320 1
+ 5 25250
+ 51 25324
+ 17 25264
+ 51 25326
= 25327 250
= 25326 1
+ 5 25249
+ 1 25330
+ 17 25263
+ 5 25332
= 25333 8
= 25332 1
+ 5 25248
+ 1 25336
+ 17 25262
+ 5 25338
= 25339 8
= 25338 1
+ 5 25247
+ 1 25342
+ 17 25261
+ 5 25344
= 25345 8
spec 16610 11328 16611
refl 25343
law 25348
subst 25346 25342 25080 25347 25349
spec 32 25247 4262
subst 25341 25343 25081 25350 25351
refl 25337
law 25353
subst 25340 25336 25081 25352 25354
spec 32 25248 4262
subst 25335 25337 25082 25355 25356
refl 25331
law 25358
subst 25334 25330 25082 25357 25359
spec 32 25249 4262
subst 25329 25331 25083 25360 25361
refl 25325
law 25363
subst 25328 25324 25083 25362 25364
spec 11104 25250 11105
subst 25323 25325 25084 25365 25366
refl 25319
law 25368
subst 25322 25318 25084 25367 25369
spec 11104 25251 11105
subst 25317 25319 25085 25370 25371
refl 25313
law 25373
subst 25316 25312 25085 25372 25374
spec 11104 25252 11105
subst 25311 25313 25086 25375 25376
refl 25307
law 25378
subst 25310 25306 25086 25377 25379
spec 11104 25253 11105
subst 25305 25307 25087 25380 25381
refl 25301
law 25383
subst 25304 25300 25087 25382 25384
spec 11104 25254 11105
subst 25299 25301 25088 25385 25386
refl 25295
law 25388
subst 25298 25294 25088 25387 25389
spec 11104 25255 11105
subst 25293 25295 25089 25390 25391
refl 25289
law 25393
subst 25292 25288 25089 25392 25394
spec 11104 25256 11105
subst 25287 25289 25090 25395 25396
refl 25283
law 25398
subst 25286 25282 25090 25397 25399
spec 11104 25257 11105
subst 25281 25283 25091 25400 25401
refl 25277
law 25403
subst 25280 25276 25091 25402 25404
spec 11104 25258 11105
subst 25275 25277 25092 25405 25406
+ 11756 25010
+ 5 25408
+ 14784 25023
+ 17 25410
= 25411 25
= 25410 1
+ 4330 11327
+ 1 25414
+ 1 25415
+ 1 25416
+ 51 25417
+ 51 25418
+ 51 25419
+ 51 25420
+ 51 25421
+ 51 25422
+ 51 25423
+ 51 25424
+ 51 25425
+ 5 25426
+ 812 18407
+ 5 25428
+ 5 25429
+ 5 25430
+ 51 25431
+ 51 25432
+ 51 25433
+ 51 25434
+ 51 25435
+ 51 25436
+ 51 25437
+ 51 25438
+ 51 25439
+ 17 25440
= 25441 1
+ 5 25425
+ 51 25443
+ 17 25439
+ 51 25445
= 25446 250
= 25445 1
+ 5 25424
+ 51 25449
+ 17 25438
+ 51 25451
= 25452 250
= 25451 1
+ 5 25423
+ 51 25455
+ 17 25437
+ 51 25457
= 25458 250
= 25457 1
+ 5 25422
+ 51 25461
+ 17 25436
+ 51 25463
= 25464 250
= 25463 1
+ 5 25421
+ 51 25467
+ 17 25435
+ 51 25469
= 25470 250
= 25469 1
+ 5 25420
+ 51 25473
+ 17 25434
+ 51 25475
= 25476 250
= 25475 1
+ 5 25419
+ 51 25479
+ 17 25433
+ 51 25481
= 25482 250
= 25481 1
+ 5 25418
+ 51 25485
+ 17 25432
+ 51 25487
= 25488 250
= 25487 1
+ 5 25417
+ 51 25491
+ 17 25431
+ 51 25493
= 25494 250
= 25493 1
+ 5 25416
+ 1 25497
+ 17 25430
+ 5 25499
= 25500 8
= 25499 1
+ 5 25415
+ 1 25503
+ 17 25429
+ 5 25505
= 25506 8
= 25505 1
+ 5 25414
+ 1 25509
+ 17 25428
+ 5 25511
= 25512 8
spec 16610 11327 16611
refl 25510
law 25515
subst 25513 25509 25247 25514 25516
spec 32 25414 4262
subst 25508 25510 25248 25517 25518
refl 25504
law 25520
subst 25507 25503 25248 25519 25521
spec 32 25415 4262
subst 25502 25504 25249 25522 25523
refl 25498
law 25525
subst 25501 25497 25249 25524 25526
spec 32 25416 4262
subst 25496 25498 25250 25527 25528
refl 25492
law 25530
subst 25495 25491 25250 25529 25531
spec 11104 25417 11105
subst 25490 25492 25251 25532 25533
refl 25486
law 25535
subst 25489 25485 25251 25534 25536
spec 11104 25418 11105
subst 25484 25486 25252 25537 25538
refl 25480
law 25540
subst 25483 25479 25252 25539 25541
spec 11104 25419 11105
subst 25478 25480 25253 25542 25543
refl 25474
law 25545
subst 25477 25473 25253 25544 25546
spec 11104 25420 11105
subst 25472 25474 25254 25547 25548
refl 25468
law 25550
subst 25471 25467 25254 25549 25551
spec 11104 25421 11105
subst 25466 25468 25255 25552 25553
refl 25462
law 25555
subst 25465 25461 25255 25554 25556
spec 11104 25422 11105
subst 25460 25462 25256 25557 25558
refl 25456
law 25560
subst 25459 25455 25256 25559 25561
spec 11104 25423 11105
subst 25454 25456 25257 25562 25563
refl 25450
law 25565
subst 25453 25449 25257 25564 25566
spec 11104 25424 11105
subst 25448 25450 25258 25567 25568
refl 25444
law 25570
subst 25447 25443 25258 25569 25571
spec 11104 25425 11105
subst 25442 25444 25259 25572 25573
+ 11755 25010
+ 5 25575
+ 14783 25023
+ 17 25577
= 25578 25
= 25577 1
+ 1 17379
+ 1 25581
+ 1 25582
+ 51 25583
+ 51 25584
+ 51 25585
+ 51 25586
+ 51 25587
+ 51 25588
+ 51 25589
+ 51 25590
+ 51 25591
+ 802 25592
+ 5 17383
+ 5 25594
+ 5 25595
+ 51 25596
+ 51 25597
+ 51 25598
+ 51 25599
+ 51 25600
+ 51 25601
+ 51 25602
+ 51 25603
+ 51 25604
+ 4248 25605
= 25606 1
+ 802 25591
+ 51 25608
+ 4248 25604
+ 51 25610
= 25611 250
= 25610 1
+ 802 25590
+ 51 25614
+ 4248 25603
+ 51 25616
= 25617 250
= 25616 1
+ 802 25589
+ 51 25620
+ 4248 25602
+ 51 25622
= 25623 250
= 25622 1
+ 802 25588
+ 51 25626
+ 4248 25601
+ 51 25628
= 25629 250
= 25628 1
+ 802 25587
+ 51 25632
+ 4248 25600
+ 51 25634
= 25635 250
= 25634 1
+ 802 25586
+ 51 25638
+ 4248 25599
+ 51 25640
= 25641 250
= 25640 1
+ 802 25585
+ 51 25644
+ 4248 25598
+ 51 25646
= 25647 250
= 25646 1
+ 802 25584
+ 51 25650
+ 4248 25597
+ 51 25652
= 25653 250
= 25652 1
+ 802 25583
+ 51 25656
+ 4248 25596
+ 51 25658
= 25659 250
= 25658 1
+ 802 25582
+ 1 25662
+ 4248 25595
+ 5 25664
= 25665 8
= 25664 1
+ 802 25581
+ 1 25668
+ 4248 25594
+ 5 25670
= 25671 8
= 25670 1
+ 802 17379
+ 1 25674
+ 4248 17383
+ 5 25676
= 25677 8
spec 17242 8910 17249
refl 25675
law 25680
subst 25678 25674 25414 25679 25681
spec 4252 17379 19416
subst 25673 25675 25415 25682 25683
refl 25669
law 25685
subst 25672 25668 25415 25684 25686
spec 4252 25581 19416
subst 25667 25669 25416 25687 25688
refl 25663
law 25690
subst 25666 25662 25416 25689 25691
spec 4252 25582 19416
subst 25661 25663 25417 25692 25693
refl 25657
law 25695
subst 25660 25656 25417 25694 25696
spec 23307 25583 23308
subst 25655 25657 25418 25697 25698
refl 25651
law 25700
subst 25654 25650 25418 25699 25701
spec 23307 25584 23308
subst 25649 25651 25419 25702 25703
refl 25645
law 25705
subst 25648 25644 25419 25704 25706
spec 23307 25585 23308
subst 25643 25645 25420 25707 25708
refl 25639
law 25710
subst 25642 25638 25420 25709 25711
spec 23307 25586 23308
subst 25637 25639 25421 25712 25713
refl 25633
law 25715
subst 25636 25632 25421 25714 25716
spec 23307 25587 23308
subst 25631 25633 25422 25717 25718
refl 25627
law 25720
subst 25630 25626 25422 25719 25721
spec 23307 25588 23308
subst 25625 25627 25423 25722 25723
refl 25621
law 25725
subst 25624 25620 25423 25724 25726
spec 23307 25589 23308
subst 25619 25621 25424 25727 25728
refl 25615
law 25730
subst 25618 25614 25424 25729 25731
spec 23307 25590 23308
subst 25613 25615 25425 25732 25733
refl 25609
law 25735
subst 25612 25608 25425 25734 25736
spec 23307 25591 23308
subst 25607 25609 25426 25737 25738
+ 8907 25010
+ 802 25740
+ 14782 25023
+ 4248 25742
= 25743 4250
= 25742 1
+ 1 17515
+ 1 25746
+ 1 25747
+ 51 25748
+ 51 25749
+ 51 25750
+ 51 25751
+ 51 25752
+ 51 25753
+ 51 25754
+ 51 25755
+ 51 25756
+ 17 25757
+ 812 14825
+ 5 25759
+ 5 25760
+ 5 25761
+ 51 25762
+ 51 25763
+ 51 25764
+ 51 25765
+ 51 25766
+ 51 25767
+ 51 25768
+ 51 25769
+ 51 25770
+ 102 25771
= 25772 1
+ 17 25756
+ 51 25774
+ 102 25770
+ 51 25776
= 25777 250
= 25776 1
+ 17 25755
+ 51 25780
+ 102 25769
+ 51 25782
= 25783 250
= 25782 1
+ 17 25754
+ 51 25786
+ 102 25768
+ 51 25788
= 25789 250
= 25788 1
+ 17 25753
+ 51 25792
+ 102 25767
+ 51 25794
= 25795 250
= 25794 1
+ 17 25752
+ 51 25798
+ 102 25766
+ 51 25800
= 25801 250
= 25800 1
+ 17 25751
+ 51 25804
+ 102 25765
+ 51 25806
= 25807 250
= 25806 1
+ 17 25750
+ 51 25810
+ 102 25764
+ 51 25812
= 25813 250
= 25812 1
+ 17 25749
+ 51 25816
+ 102 25763
+ 51 25818
= 25819 250
= 25818 1
+ 17 25748
+ 51 25822
+ 102 25762
+ 51 25824
= 25825 250
= 25824 1
+ 17 25747
+ 1 25828
+ 102 25761
+ 5 25830
= 25831 8
= 25830 1
+ 17 25746
+ 1 25834
+ 102 25760
+ 5 25836
= 25837 8
= 25836 1
+ 1 17516
+ 102 25759
+ 5 25841
= 25842 8
refl 25840
law 25844
subst 25843 17516 17379 17517 25845
spec 4146 17515 19591
subst 25839 25840 25581 25846 25847
refl 25835
law 25849
subst 25838 25834 25581 25848 25850
spec 4146 25746 19591
subst 25833 25835 25582 25851 25852
refl 25829
law 25854
subst 25832 25828 25582 25853 25855
spec 4146 25747 19591
subst 25827 25829 25583 25856 25857
refl 25823
law 25859
subst 25826 25822 25583 25858 25860
spec 23517 25748 23518
subst 25821 25823 25584 25861 25862
refl 25817
law 25864
subst 25820 25816 25584 25863 25865
spec 23517 25749 23518
subst 25815 25817 25585 25866 25867
refl 25811
law 25869
subst 25814 25810 25585 25868 25870
spec 23517 25750 23518
subst 25809 25811 25586 25871 25872
refl 25805
law 25874
subst 25808 25804 25586 25873 25875
spec 23517 25751 23518
subst 25803 25805 25587 25876 25877
refl 25799
law 25879
subst 25802 25798 25587 25878 25880
spec 23517 25752 23518
subst 25797 25799 25588 25881 25882
refl 25793
law 25884
subst 25796 25792 25588 25883 25885
spec 23517 25753 23518
subst 25791 25793 25589 25886 25887
refl 25787
law 25889
subst 25790 25786 25589 25888 25890
spec 23517 25754 23518
subst 25785 25787 25590 25891 25892
refl 25781
law 25894
subst 25784 25780 25590 25893 25895
spec 23517 25755 23518
subst 25779 25781 25591 25896 25897
refl 25775
law 25899
subst 25778 25774 25591 25898 25900
spec 23517 25756 23518
subst 25773 25775 25592 25901 25902
+ 8867 25010
+ 17 25904
+ 14781 25023
+ 102 25906
= 25907 103
= 25906 1
+ 1 17524
+ 1 25910
+ 1 25911
+ 51 25912
+ 51 25913
+ 51 25914
+ 51 25915
+ 51 25916
+ 51 25917
+ 51 25918
+ 51 25919
+ 51 25920
+ 17 25921
+ 812 14824
+ 5 25923
+ 5 25924
+ 5 25925
+ 51 25926
+ 51 25927
+ 51 25928
+ 51 25929
+ 51 25930
+ 51 25931
+ 51 25932
+ 51 25933
+ 51 25934
+ 102 25935
= 25936 1
+ 17 25920
+ 51 25938
+ 102 25934
+ 51 25940
= 25941 250
= 25940 1
+ 17 25919
+ 51 25944
+ 102 25933
+ 51 25946
= 25947 250
= 25946 1
+ 17 25918
+ 51 25950
+ 102 25932
+ 51 25952
= 25953 250
= 25952 1
+ 17 25917
+ 51 25956
+ 102 25931
+ 51 25958
= 25959 250
= 25958 1
+ 17 25916
+ 51 25962
+ 102 25930
+ 51 25964
= 25965 250
= 25964 1
+ 17 25915
+ 51 25968
+ 102 25929
+ 51 25970
= 25971 250
= 25970 1
+ 17 25914
+ 51 25974
+ 102 25928
+ 51 25976
= 25977 250
= 25976 1
+ 17 25913
+ 51 25980
+ 102 25927
+ 51 25982
= 25983 250
= 25982 1
+ 17 25912
+ 51 25986
+ 102 25926
+ 51 25988
= 25989 250
= 25988 1
+ 17 25911
+ 1 25992
+ 102 25925
+ 5 25994
= 25995 8
= 25994 1
+ 17 25910
+ 1 25998
+ 102 25924
+ 5 26000
= 26001 8
= 26000 1
+ 1 17525
+ 102 25923
+ 5 26005
= 26006 8
refl 26004
law 26008
subst 26007 17525 17515 17526 26009
spec 4146 17524 19591
subst 26003 26004 25746 26010 26011
refl 25999
law 26013
subst 26002 25998 25746 26012 26014
spec 4146 25910 19591
subst 25997 25999 25747 26015 26016
refl 25993
law 26018
subst 25996 25992 25747 26017 26019
spec 4146 25911 19591
subst 25991 25993 25748 26020 26021
refl 25987
law 26023
subst 25990 25986 25748 26022 26024
spec 23517 25912 23518
subst 25985 25987 25749 26025 26026
refl 25981
law 26028
subst 25984 25980 25749 26027 26029
spec 23517 25913 23518
subst 25979 25981 25750 26030 26031
refl 25975
law 26033
subst 25978 25974 25750 26032 26034
spec 23517 25914 23518
subst 25973 25975 25751 26035 26036
refl 25969
law 26038
subst 25972 25968 25751 26037 26039
spec 23517 25915 23518
subst 25967 25969 25752 26040 26041
refl 25963
law 26043
subst 25966 25962 25752 26042 26044
spec 23517 25916 23518
subst 25961 25963 25753 26045 26046
refl 25957
law 26048
subst 25960 25956 25753 26047 26049
spec 23517 25917 23518
subst 25955 25957 25754 26050 26051
refl 25951
law 26053
subst 25954 25950 25754 26052 26054
spec 23517 25918 23518
subst 25949 25951 25755 26055 26056
refl 25945
law 26058
subst 25948 25944 25755 26057 26059
spec 23517 25919 23518
subst 25943 25945 25756 26060 26061
refl 25939
law 26063
subst 25942 25938 25756 26062 26064
spec 23517 25920 23518
subst 25937 25939 25757 26065 26066
+ 17 25010
+ 17 26068
+ 102 25023
+ 102 26070
= 26071 103
= 26070 1
+ 17 25009
+ 51 26074
+ 102 25022
+ 51 26076
= 26077 250
= 26076 1
+ 17 25008
+ 51 26080
+ 102 25021
+ 51 26082
= 26083 250
= 26082 1
+ 17 25007
+ 51 26086
+ 102 25020
+ 51 26088
= 26089 250
= 26088 1
+ 17 25006
+ 51 26092
+ 102 25019
+ 51 26094
= 26095 250
= 26094 1
+ 17 25005
+ 51 26098
+ 102 25018
+ 51 26100
= 26101 250
= 26100 1
+ 17 25004
+ 51 26104
+ 102 25017
+ 51 26106
= 26107 250
= 26106 1
+ 17 25003
+ 51 26110
+ 102 25016
+ 51 26112
= 26113 250
= 26112 1
+ 17 25002
+ 51 26116
+ 102 25015
+ 51 26118
= 26119 250
= 26118 1
+ 17 25001
+ 51 26122
+ 102 25014
+ 51 26124
= 26125 250
= 26124 1
+ 17 25000
+ 1 26128
+ 102 25013
+ 5 26130
= 26131 8
= 26130 1
+ 17 24999
+ 1 26134
+ 102 25012
+ 5 26136
= 26137 8
= 26136 1
+ 1 17527
+ 5 17529
= 26141 8
refl 26140
law 26143
subst 26142 17527 17524 17532 26144
spec 4146 17378 19591
subst 26139 26140 25910 26145 26146
refl 26135
law 26148
subst 26138 26134 25910 26147 26149
spec 4146 24999 19591
subst 26133 26135 25911 26150 26151
refl 26129
law 26153
subst 26132 26128 25911 26152 26154
spec 4146 25000 19591
subst 26127 26129 25912 26155 26156
refl 26123
law 26158
subst 26126 26122 25912 26157 26159
spec 23517 25001 23518
subst 26121 26123 25913 26160 26161
refl 26117
law 26163
subst 26120 26116 25913 26162 26164
spec 23517 25002 23518
subst 26115 26117 25914 26165 26166
refl 26111
law 26168
subst 26114 26110 25914 26167 26169
spec 23517 25003 23518
subst 26109 26111 25915 26170 26171
refl 26105
law 26173
subst 26108 26104 25915 26172 26174
spec 23517 25004 23518
subst 26103 26105 25916 26175 26176
refl 26099
law 26178
subst 26102 26098 25916 26177 26179
spec 23517 25005 23518
subst 26097 26099 25917 26180 26181
refl 26093
law 26183
subst 26096 26092 25917 26182 26184
spec 23517 25006 23518
subst 26091 26093 25918 26185 26186
refl 26087
law 26188
subst 26090 26086 25918 26187 26189
spec 23517 25007 23518
subst 26085 26087 25919 26190 26191
refl 26081
law 26193
subst 26084 26080 25919 26192 26194
spec 23517 25008 23518
subst 26079 26081 25920 26195 26196
refl 26075
law 26198
subst 26078 26074 25920 26197 26199
spec 23517 25009 23518
subst 26073 26075 25921 26200 26201
refl 26069
law 26203
subst 26072 26068 25921 26202 26204
spec 17466 25010 17472
subst 25909 26069 25922 26205 26206
subst 25909 25922 25757 26067 26207
refl 25905
law 26209
subst 25908 25904 25757 26208 26210
spec 17481 25010 17482
subst 25745 25905 25758 26211 26212
subst 25745 25758 25592 25903 26213
refl 25741
law 26215
subst 25744 25740 25592 26214 26216
spec 20974 25010 20975
subst 25580 25741 25593 26217 26218
subst 25580 25593 25426 25739 26219
refl 25576
law 26221
subst 25579 25575 25426 26220 26222
+ 14784 1
+ 17 20972
= 26224 26225
spec 10754 11755 10755
spec 26226 25010 26227
subst 25413 25576 25427 26223 26228
subst 25413 25427 25259 25574 26229
refl 25409
law 26231
subst 25412 25408 25259 26230 26232
+ 14785 1
+ 17 26224
= 26234 26235
spec 10754 11756 10755
spec 26236 25010 26237
subst 25246 25409 25260 26233 26238
subst 25246 25260 25092 25407 26239
refl 25242
law 26241
subst 25245 25241 25092 26240 26242
+ 14786 1
+ 17 26234
= 26244 26245
spec 10754 11757 10755
spec 26246 25010 26247
subst 25079 25242 25093 26243 26248
subst 25079 25093 21977 25240 26249
refl 25075
law 26251
subst 25078 25074 21977 26250 26252
+ 14787 1
+ 51 26244
= 26254 26255
spec 1584 14770 1585
spec 26256 25010 26257
subst 25073 25075 21978 26253 26258
refl 25069
law 26260
subst 25072 25068 21978 26259 26261
+ 14788 1
+ 51 26254
= 26263 26264
spec 1584 14771 1585
spec 26265 25010 26266
subst 25067 25069 21979 26262 26267
refl 25063
law 26269
subst 25066 25062 21979 26268 26270
+ 14789 1
+ 51 26263
= 26272 26273
spec 1584 14772 1585
spec 26274 25010 26275
subst 25061 25063 21980 26271 26276
refl 25057
law 26278
subst 25060 25056 21980 26277 26279
+ 14790 1
+ 51 26272
= 26281 26282
spec 1584 14773 1585
spec 26283 25010 26284
subst 25055 25057 21981 26280 26285
refl 25051
law 26287
subst 25054 25050 21981 26286 26288
+ 14791 1
+ 51 26281
= 26290 26291
spec 1584 14774 1585
spec 26292 25010 26293
subst 25049 25051 21982 26289 26294
refl 25045
law 26296
subst 25048 25044 21982 26295 26297
+ 14792 1
+ 51 26290
= 26299 26300
spec 1584 14775 1585
spec 26301 25010 26302
subst 25043 25045 21983 26298 26303
refl 25039
law 26305
subst 25042 25038 21983 26304 26306
+ 14793 1
+ 51 26299
= 26308 26309
spec 1584 14776 1585
spec 26310 25010 26311
subst 25037 25039 21984 26307 26312
refl 25033
law 26314
subst 25036 25032 21984 26313 26315
+ 14794 1
+ 51 26308
= 26317 26318
spec 1584 14777 1585
spec 26319 25010 26320
subst 25031 25033 21985 26316 26321
refl 25027
law 26323
subst 25030 25026 21985 26322 26324
+ 14795 1
+ 51 26317
= 26326 26327
spec 1584 14778 1585
spec 26328 25010 26329
subst 25025 25027 21986 26325 26330
+ 14779 14684
+ 14795 14696
= 26333 26326
= 14696 1
* 11062 3839
* 17990 3842
= 26337 1
+ 51 25000
+ 51 26339
+ 51 26340
+ 51 26341
+ 51 26342
+ 51 26343
+ 3839 26344
+ 51 25013
+ 51 26346
+ 51 26347
+ 51 26348
+ 51 26349
+ 51 26350
+ 3842 26351
= 26352 1
+ 1578 26344
+ 51 26354
+ 3841 26351
+ 51 26356
= 26357 250
= 26356 1
+ 250 26344
+ 51 26360
+ 1580 26351
+ 51 26362
= 26363 250
= 26362 1
+ 1 26344
+ 51 26366
+ 5 26351
+ 51 26368
= 26369 250
= 26368 1
+ 1 26343
+ 51 26372
+ 5 26350
+ 51 26374
= 26375 250
= 26374 1
+ 1 26342
+ 51 26378
+ 5 26349
+ 51 26380
= 26381 250
= 26380 1
+ 1 26341
+ 51 26384
+ 5 26348
+ 51 26386
= 26387 250
= 26386 1
+ 1 26340
+ 51 26390
+ 5 26347
+ 51 26392
= 26393 250
= 26392 1
+ 1 26339
+ 51 26396
+ 5 26346
+ 51 26398
= 26399 250
spec 3788 25000 3790
refl 26397
law 26402
subst 26400 26396 25002 26401 26403
spec 3788 26339 3790
subst 26395 26397 25003 26404 26405
refl 26391
law 26407
subst 26394 26390 25003 26406 26408
spec 3788 26340 3790
subst 26389 26391 25004 26409 26410
refl 26385
law 26412
subst 26388 26384 25004 26411 26413
spec 3788 26341 3790
subst 26383 26385 25005 26414 26415
refl 26379
law 26417
subst 26382 26378 25005 26416 26418
spec 3788 26342 3790
subst 26377 26379 25006 26419 26420
refl 26373
law 26422
subst 26376 26372 25006 26421 26423
spec 3788 26343 3790
subst 26371 26373 25007 26424 26425
refl 26367
law 26427
subst 26370 26366 25007 26426 26428
spec 1583 26344 4195
subst 26365 26367 25008 26429 26430
refl 26361
law 26432
subst 26364 26360 25008 26431 26433
spec 6449 26344 6450
subst 26359 26361 25009 26434 26435
refl 26355
law 26437
subst 26358 26354 25009 26436 26438
spec 6458 26344 6459
subst 26353 26355 25010 26439 26440
* 11061 3839
+ 7458 26442
* 17989 3842
+ 7460 26444
= 26445 1
+ 3839 26442
+ 3842 26444
= 26448 6456
= 26444 1
+ 51 24999
+ 51 26451
+ 51 26452
+ 3839 26453
+ 51 25012
+ 51 26455
+ 51 26456
+ 3842 26457
= 26458 1
+ 1578 26453
+ 51 26460
+ 3841 26457
+ 51 26462
= 26463 250
= 26462 1
+ 250 26453
+ 51 26466
+ 1580 26457
+ 51 26468
= 26469 250
= 26468 1
+ 1 26453
+ 51 26472
+ 5 26457
+ 51 26474
= 26475 250
= 26474 1
+ 1 26452
+ 51 26478
+ 5 26456
+ 51 26480
= 26481 250
= 26480 1
+ 1 26451
+ 51 26484
+ 5 26455
+ 51 26486
= 26487 250
spec 3788 24999 3790
refl 26485
law 26490
subst 26488 26484 26339 26489 26491
spec 3788 26451 3790
subst 26483 26485 26340 26492 26493
refl 26479
law 26495
subst 26482 26478 26340 26494 26496
spec 3788 26452 3790
subst 26477 26479 26341 26497 26498
refl 26473
law 26500
subst 26476 26472 26341 26499 26501
spec 1583 26453 4195
subst 26471 26473 26342 26502 26503
refl 26467
law 26505
subst 26470 26466 26342 26504 26506
spec 6449 26453 6450
subst 26465 26467 26343 26507 26508
refl 26461
law 26510
subst 26464 26460 26343 26509 26511
spec 6458 26453 6459
subst 26459 26461 26344 26512 26513
* 11060 3839
+ 7458 26515
* 17988 3842
+ 7460 26517
= 26518 1
+ 3839 26515
+ 3842 26517
= 26521 6456
= 26517 1
+ 3839 17378
+ 3842 17382
= 26525 1
+ 1578 17378
+ 51 26527
+ 3841 17382
+ 51 26529
= 26530 250
= 26529 1
+ 250 17378
+ 51 26533
+ 1580 17382
+ 51 26535
= 26536 250
spec 1583 17378 4195
refl 26534
law 26539
subst 26537 26533 26451 26538 26540
spec 6449 17378 6450
subst 26532 26534 26452 26541 26542
refl 26528
law 26544
subst 26531 26527 26452 26543 26545
spec 6458 17378 6459
subst 26526 26528 26453 26546 26547
+ 7458 17495
+ 7460 17498
= 26550 1
+ 3839 17495
+ 3842 17498
= 26553 6456
refl 26552
law 26555
subst 26554 17495 17378 17635 26556
= 26550 17639
refl 26549
law 26559
subst 26558 7458 3839 7503 26560
subst 26551 26552 26524 26557 26561
spec 18280 3839 18281
subst 26523 26549 26524 26562 26563
subst 26523 26524 26453 26548 26564
refl 26520
law 26566
subst 26522 26515 26453 26565 26567
+ 1 26517
= 26518 26569
refl 26516
law 26571
subst 26570 7458 3839 7503 26572
subst 26519 26520 26454 26568 26573
spec 18296 3839 18297
subst 26450 26516 26454 26574 26575
subst 26450 26454 26344 26514 26576
refl 26447
law 26578
subst 26449 26442 26344 26577 26579
+ 1 26444
= 26445 26581
refl 26443
law 26583
subst 26582 7458 3839 7503 26584
subst 26446 26447 26345 26580 26585
spec 18312 3839 18313
subst 26338 26443 26345 26586 26587
subst 26338 26345 25010 26441 26588
* 11062 5653
* 17990 14671
= 26591 18310
refl 26590
law 26593
subst 26592 5653 3839 17980 26594
= 14696 17984
refl 14684
law 26597
subst 26596 14659 11062 18347 26598
subst 26335 26590 26336 26595 26599
subst 26335 26336 25010 26589 26600
refl 26332
law 26602
subst 26334 14684 25010 26601 26603
+ 1 14696
= 14697 26605
refl 14685
law 26607
subst 26606 14683 14779 18352 26608
subst 24998 26332 25011 26604 26609
subst 24998 25011 21986 26331 26610
refl 14687
law 26612
subst 24997 14685 21986 26611 26613
subst 21964 24775 21997 24995 26614
subst 21964 21997 18393 24774 26615
refl 14692
law 26617
subst 21963 14687 18393 26616 26618
subst 14711 20829 18406 21961 26619
subst 14711 18406 14767 20828 26620
subst 14711 14767 14693 18358 26621
mp 14694 14703 26622
intro 26623
subst 14682 5653 102 395 26624
subst 14670 14671 310 395 26625
subst 14658 14659 308 395 26626
mp 14648 395 26627
intro 26628
gen 26629
mp 14558 14643 26630
intro 26631
dne 26632
mp 14606 395 26633
intro 26634
gen 26635
mp 14558 14601 26636
intro 26637
dne 26638
mp 14565 395 26639
intro 26640
gen 26641
mp 14558 14561 26642
intro 26643
dne 26644
mp 14532 14555 26645
mp 14526 14527 26646
intro 26647
dne 26648
intro 26649
intro 26650
intro 26651
gen 26652
gen 26653
gen 26654
mp 210 14522 26655
intro 26656
imp 155 89
spec 180 1 395
spec 179 5 26659
mp 26658 26660 395
mp 163 395 26661
intro 26662
dne 26663
intro 26664
gen 26665
gen 26666
mp 185 26657 26667
intro 26668
spec 166 1 395
spec 165 5 26670
mp 155 26671 4627
imp 4372 111
spec 100 5 395
spec 26673 1 26674
subst 1471 1 5 395 1473
mp 94 26675 26676
mp 98 395 26677
intro 26678
mp 4501 26672 26679
intro 26680
gen 26681
gen 26682
mp 181 26669 26683
intro 26684
+ 4300 1
= 26686 3880
imp 26687 89
all 26688
imp 26689 89
= 17468 18
imp 26691 89
all 26692
imp 26693 89
imp 26694 4946
all 26695
spec 125 5 395
spec 26696 1 26697
spec 123 51 26698
= 128 3880
imp 26700 89
all 26701
imp 26702 89
= 26686 127
imp 26704 89
all 26705
imp 26706 89
+ 102 51
+ 26708 1
= 26709 197
imp 26710 89
all 26711
imp 26712 89
= 26709 5
imp 26714 89
all 26715
imp 26716 89
imp 8732 26717
imp 26713 26718
+ 310 51
+ 26720 1
= 26721 17
imp 26722 89
all 26723
imp 26724 89
= 26721 5
imp 26726 89
all 26727
imp 26728 89
imp 98 26729
imp 26725 26730
all 26731
spec 115 3880 395
spec 26732 6 26733
spec 26719 2883 26734
= 3880 6
= 4300 1
imp 26737 26717
spec 100 3880 395
spec 26738 6 26739
= 1 127
= 127 1
= 1 4300
+ 5 0
s 26744
+ 17 0
s 26746
= 26747 144
add0 5
law 26749
refl 26745
law 26751
subst 26748 26744 5 26750 26752
addS 5 0
law 26754
subst 26737 26745 6 26753 26755
refl 3880
law 26757
subst 26743 3880 6 26756 26758
subst 26742 3880 1580 4303 26759
refl 6
law 26761
subst 26741 6 1580 26760 26762
subst 26737 1580 6 26763 4303
mp 26736 26740 26764
mp 26707 26735 26765
= 7 3880
imp 26767 89
all 26768
imp 26769 89
= 198 127
imp 26771 89
all 26772
imp 26773 89
imp 163 8732
imp 26774 26775
= 5814 17
imp 26777 89
all 26778
imp 26779 89
imp 98 8763
imp 26780 26781
all 26782
spec 115 6 395
spec 26783 144 26784
spec 26776 2883 26785
mp 132 26786 395
= 144 2883
= 6 1
imp 26789 163
spec 100 144 395
spec 26790 2883 26791
= 1 3880
refl 2883
law 26794
subst 26793 2883 250 3884 26795
= 3880 1
s 2111
= 26745 144
add0 1
law 26800
refl 26798
law 26802
subst 26799 2111 1 26801 26803
addS 1 0
law 26805
subst 26797 26798 144 26804 26806
subst 26793 2883 144 26807 26795
subst 26789 2883 250 3884 26808
subst 26789 250 2883 26796 26809
mp 26788 26792 26810
mp 26770 26787 26811
mp 26703 26766 26812
mp 26690 26699 26813
intro 26814
gen 26815
gen 26816
mp 174 26685 26817
intro 26818
= 128 17
imp 26820 89
all 26821
imp 26822 89
spec 140 5 395
= 198 17
imp 26825 89
all 26826
imp 26827 89
imp 98 8732
imp 26828 26829
spec 26783 1 26784
spec 26830 5 26831
imp 4373 8732
imp 111 26833
spec 166 5 395
spec 26834 1 26835
mp 98 26836 395
mp 159 26837 395
mp 163 26832 26838
mp 155 26839 395
mp 26823 26824 26840
intro 26841
dne 26842
intro 26843
intro 26844
gen 26845
gen 26846
mp 171 26819 26847
intro 26848
spec 149 1 395
mp 143 26850 395
= 5814 102
imp 26852 89
all 26853
imp 26854 89
spec 26853 1 395
+ 5813 5
= 26857 1
+ 310 17
= 1 26859
refl 117
law 26861
subst 26860 117 17 395 26862
subst 1454 17 117 26863 1456
= 26857 4629
subst 1467 5 144 395 1469
+ 51 17582
+ 102 144
+ 310 6
= 1 26869
= 26869 1
+ 310 1580
= 26872 1
+ 51 17467
= 26874 250
+ 1 310
= 4629 26876
spec 15 102 395
spec 26877 1 26878
refl 23516
law 26880
subst 26875 103 17582 26879 26881
+ 310 250
+ 51 4629
= 26883 26884
+ 308 8
+ 5 5472
= 26886 26887
all 26888
spec 34 102 395
spec 26889 51 26890
spec 26885 1 26891
subst 26873 23516 26867 26882 26892
= 26869 4629
refl 26868
law 26895
subst 26894 144 250 26809 26896
subst 26871 23515 26867 26893 26897
subst 26870 26868 26867 26898 26896
+ 17988 1
+ 51 310
+ 26901 5
= 26902 1
+ 26901 1
= 26904 26884
spec 1584 102 1585
spec 26905 1 26906
subst 26903 23516 26867 26882 26907
= 26857 13
= 5813 1
spec 26877 51 26878
= 1 26720
= 26720 1
+ 102 0
s 26914
+ 310 0
s 26916
= 26917 144
add0 102
law 26919
refl 26915
law 26921
subst 26918 26914 102 26920 26922
addS 102 0
law 26924
subst 26913 26915 197 26923 26925
refl 26708
law 26927
subst 26912 26708 197 26926 26928
subst 26910 26708 17988 26911 26929
refl 198
law 26931
subst 26909 197 17988 26930 26932
subst 26858 26900 26867 26908 26933
subst 26858 26867 26868 26899 26934
subst 26865 144 5 26866 26935
subst 26858 117 17 26864 26936
mp 26825 26856 26937
intro 26938
mp 26855 395 26939
intro 26940
gen 26941
mp 147 26851 26942
intro 26943
dne 26944
mp 26828 395 26945
intro 26946
= 102 103
subst 1471 1 0 395 1473
= 1 26914
add0 17
law 26951
refl 26746
law 26953
subst 26950 26746 17 26952 26954
subst 26948 0 1 26949 26955
subst 312 25 5 395 26956
mp 37 395 26957
intro 26958
dne 26959
mp 26828 395 26960
intro 26961
mp 143 26947 26962
intro 26963
dne 26964
mp 26828 395 26965
intro 26966
gen 26967
mp 97 395 26968
intro 26969
dne 26970
intro 26971
intro 26972
gen 26973
gen 26974
mp 167 26849 26975
intro 26976
= 8 127
imp 26978 89
all 26979
imp 26980 89
imp 182 26981
all 26982
imp 157 26983
all 26984
imp 92 89
= 8 0
imp 26987 89
all 26988
imp 26989 89
imp 26986 26990
all 26991
ind 157
spec 92 1 395
mp 92 395 26994
intro 26995
dne 26996
intro 26997
gen 26998
mp 26992 26993 26999
= 25 197
imp 27001 89
all 27002
imp 27003 89
= 8 5813
imp 27005 89
all 27006
imp 27007 89
spec 134 1 395
spec 133 17 27009
spec 4639 1 395
imp 4633 5818
spec 134 17 395
spec 27012 1 27013
mp 111 27014 395
subst 8763 144 5 26866 27015
mp 26828 395 27016
intro 27017
mp 4371 27011 27018
mp 4623 27010 27019
subst 27008 144 5 26866 27020
mp 27004 395 27021
intro 27022
gen 27023
mp 147 26851 27024
intro 27025
dne 27026
mp 26981 395 27027
intro 27028
= 8 197
imp 27030 89
all 27031
imp 27032 89
spec 92 6 395
subst 27033 0 1 26949 27034
mp 26981 395 27035
intro 27036
mp 143 27029 27037
intro 27038
dne 27039
intro 27040
gen 27041
intro 27042
gen 27043
mp 26985 27000 27044
mp 158 26977 27045
intro 27046
= 144 0
imp 27048 89
= 6 144
imp 27050 89
all 27051
imp 27052 89
imp 27049 27053
imp 149 27054
all 27055
= 0 0
imp 27057 89
= 0 144
imp 27059 89
all 27060
imp 27061 89
imp 27058 27062
ind 149
refl 0
law 27065
mp 27057 395 27066
intro 27067
dne 27068
intro 27069
mp 27063 27064 27070
= 144 144
spec 27051 1 395
refl 144
law 27074
mp 27072 27073 27075
intro 27076
intro 27077
intro 27078
gen 27079
mp 27056 27071 27080
mp 150 27047 27081
intro 27082
nz 1
law 27084
+ 5 144
= 27086 26744
+ 1 6
= 27088 2111
= 6 0
imp 27089 27090
+ 1 127
= 27092 13
= 127 5
imp 27093 27094
all 27095
spec 46 144 395
spec 27096 0 27097
spec 27091 5 27098
+ 17 6
= 27100 1
+ 127 5
= 27102 1
= 1 26746
refl 26744
law 27105
subst 27104 26744 5 26750 27106
subst 27103 5 26744 27107 395
= 1 27102
+ 11060 5
= 27110 1
+ 51 18
= 27112 250
refl 1582
law 27114
subst 27113 8 13 12279 27115
spec 11126 1 11127
subst 27111 1582 4122 27116 27117
= 27102 13
refl 7
law 27120
subst 27119 6 1580 26760 27121
subst 27103 1581 4122 27118 27122
subst 27109 7 4122 27123 27121
+ 17 1580
= 27125 1
spec 11104 1 11105
subst 27126 1582 4122 27116 27127
= 27100 25
refl 27086
law 27130
subst 27129 144 250 26809 27131
subst 27101 3787 4122 27128 27132
subst 27101 4122 7 27124 27133
subst 27101 7 26744 27108 27134
mp 27087 27099 27135
mp 27048 27085 27136
mp 89 395 27137
intro 27138
gen 27139
mp 138 395 27140
intro 27141
dne 27142
intro 27143
gen 27144
mp 141 27083 27145
intro 27146
spec 26772 1 395
+ 197 5
= 27149 144
= 1 117
refl 25
law 27152
subst 27151 25 5 395 27153
subst 1467 5 25 27154 1469
= 27149 1
+ 51 42
s 25
s 117
= 1 27159
= 27159 1
+ 42 51
+ 5 102
+ 27163 51
= 27164 1
+ 1 11060
spec 3788 17 3790
+ 1 4300
+ 5 26708
= 27169 8
spec 17583 51 17584
refl 27168
law 27172
subst 27170 4300 11060 27171 27173
+ 27163 1
= 27175 4145
spec 22 17 3609
spec 27176 51 27177
subst 27165 27168 27166 27174 27178
subst 27165 27166 27157 27167 27179
s 42
= 1 27164
+ 42 0
s 27183
+ 27163 0
s 27185
= 27186 144
add0 42
law 27188
refl 27184
law 27190
subst 27187 27183 42 27189 27191
addS 42 0
law 27193
subst 27165 27184 27181 27192 27194
refl 27162
law 27196
subst 27182 27162 27181 27195 27197
= 27159 144
refl 27158
law 27200
subst 27199 25 42 21926 27201
subst 27161 27181 27162 27198 27202
subst 27161 27162 27157 27180 27203
subst 27160 27158 27157 27204 27201
+ 17988 5
= 27206 1
+ 51 117
= 27208 250
refl 11103
law 27210
subst 27209 25 42 21926 27211
= 26900 23516
spec 1584 17 1585
spec 27213 1 27214
subst 27207 11103 27157 27212 27215
= 27149 13
= 197 1
= 1 26708
= 26708 1
= 26915 144
refl 26747
law 27222
subst 27221 26746 17 26952 27223
addS 17 0
law 27225
subst 27220 26747 127 27224 27226
refl 4300
law 27228
subst 27219 4300 127 27227 27229
subst 27218 4300 11060 27171 27230
refl 128
law 27232
subst 27217 127 11060 27231 27233
subst 27156 11125 27157 27216 27234
subst 27156 27157 27158 27205 27235
subst 27150 25 5 27155 27236
mp 129 27148 27237
intro 27238
mp 26774 395 27239
intro 27240
gen 27241
mp 97 395 27242
intro 27243
dne 27244
intro 27245
gen 27246
gen 27247
mp 135 27147 27248
intro 27249
spec 5573 1 395
+ 103 5
= 27252 18
= 17468 103
= 17467 102
imp 27254 27255
+ 308 17
+ 27257 1
= 27258 8
= 27257 5
imp 27259 27260
all 27261
spec 40 103 395
spec 27262 17 27263
spec 27256 5 27264
+ 17467 17
= 27266 1
+ 1 27163
+ 26859 5
= 1 27269
= 27269 1
+ 17 310
+ 27272 5
= 27273 1
+ 5 17582
spec 32 102 4262
+ 17 17467
= 27277 25
refl 4145
law 27279
subst 27278 103 17582 26879 27280
+ 27272 1
+ 17 4629
= 27282 27283
spec 10754 102 10755
spec 27284 1 27285
subst 27274 4145 27275 27281 27286
subst 27274 27275 27268 27276 27287
= 27269 13
spec 26877 5 26878
refl 118
law 27291
subst 27289 117 27163 27290 27292
subst 27271 27175 27268 27288 27293
subst 27270 118 27268 27294 27292
+ 17582 5
+ 5 310
+ 27297 17
= 27298 1
+ 1 117
+ 5 26859
= 27301 8
refl 27300
law 27303
subst 27302 117 27163 27290 27304
+ 27297 1
= 27306 17409
spec 22 102 3609
spec 27307 5 27308
subst 27299 27300 27268 27305 27309
= 27266 42
refl 27252
law 27312
subst 27311 103 17582 26879 27313
subst 27267 27296 27268 27310 27314
subst 27267 27268 118 27295 27315
subst 27267 118 18 395 27316
mp 27253 27265 27317
mp 104 27251 27318
intro 27319
mp 5575 395 27320
intro 27321
gen 27322
mp 121 395 27323
intro 27324
dne 27325
intro 27326
gen 27327
gen 27328
gen 27329
mp 126 27250 27330
intro 27331
= 5472 102
imp 27333 89
all 27334
imp 27335 89
= 17408 17
spec 27334 8 395
+ 308 18
= 27339 1
= 1 17467
refl 103
law 27342
subst 27341 103 17 395 27343
subst 1454 17 103 27344 1456
= 27339 13
= 1 27257
refl 17467
law 27348
subst 27347 17467 102 395 27349
subst 822 102 17467 27350 824
+ 1 27297
+ 27257 5
= 1 27353
= 27353 1
+ 17 308
+ 27356 5
= 27357 1
+ 5 26876
spec 32 310 4262
+ 308 5
+ 17 27361
= 27362 25
+ 1 308
= 5472 27364
spec 15 310 395
spec 27365 1 27366
refl 17409
law 27368
subst 27363 4629 26876 27367 27369
+ 27356 1
+ 17 5472
= 27371 27372
spec 10754 310 10755
spec 27373 1 27374
subst 27358 17409 27359 27370 27375
subst 27358 27359 27352 27360 27376
= 27353 13
spec 27365 5 27366
refl 17468
law 27380
subst 27378 17467 27297 27379 27381
subst 27355 27306 27352 27377 27382
subst 27354 17468 27352 27383 27381
+ 310 13
+ 308 4114
= 27386 1
+ 1 17467
+ 5 27257
= 27389 8
refl 27388
law 27391
subst 27390 17467 27297 27379 27392
+ 411 8
+ 5 14615
= 27394 27395
all 27396
spec 34 310 395
spec 27397 1 27398
spec 26888 5 27399
subst 27387 27388 27352 27393 27400
= 27339 5472
refl 17408
law 27403
subst 27402 8 13 12279 27404
subst 27340 27385 27352 27401 27405
subst 27340 27352 17468 27384 27406
subst 27346 17467 102 27351 27407
subst 27340 103 17 27345 27408
mp 27337 27338 27409
intro 27410
mp 27336 395 27411
intro 27412
gen 27413
mp 106 395 27414
intro 27415
dne 27416
mp 4946 395 27417
intro 27418
gen 27419
mp 106 395 27420
intro 27421
dne 27422
intro 27423
intro 27424
gen 27425
gen 27426
gen 27427
mp 116 27332 27428
intro 27429
= 26744 1
spec 96 0 395
= 26746 1
subst 27433 5 1 395 26750
mp 27431 27432 27434
intro 27435
intro 27436
gen 27437
gen 27438
mp 101 27430 27439
intro 27440
spec 90 1 395
spec 3 1 395
mp 3 27442 27443
intro 27444
gen 27445
mp 93 27441 27446
intro 27447
* 69 144
* 5 144
* 17 27450
= 27449 27451
imp 84 27452
all 27453
* 59 0
* 1 0
* 5 27456
= 27455 27457
ind 84
* 69 0
= 27460 1
= 0 1
* 5 0
* 17 0
= 27464 70
= 1 27463
mul0 1
law 27467
refl 27456
law 27469
subst 27466 27456 0 27468 27470
refl 27463
law 27472
subst 27465 0 27456 27471 27473
= 1 27464
mul0 5
law 27476
subst 27475 27463 0 27477 27473
subst 27462 27463 27457 27474 27478
mul0 59
law 27480
subst 27461 0 27457 27479 27481
mp 27458 27459 27482
* 186 6
= 27484 1
+ 82 69
+ 187 186
= 27487 1
+ 83 69
* 102 69
+ 27490 186
= 27491 1
+ 59 5
* 17 27493
+ 69 17
* 102 27495
= 27496 4725
* 17 6
= 1 27498
mulS 5 1
law 27500
refl 27450
law 27502
subst 27499 27450 27493 27501 27503
refl 27494
law 27505
subst 27497 27493 27450 27504 27506
= 1 27496
+ 69 1
* 102 27509
+ 27490 4725
= 27510 27511
spec 17606 59 17607
spec 27512 5 27513
subst 27508 27494 27489 27514 27506
subst 27492 27494 27451 27507 27515
= 27487 5325
refl 27486
law 27518
subst 27517 82 83 395 27519
subst 27488 27489 27451 27516 27520
mulS 69 1
law 27522
subst 27485 27486 27451 27521 27523
intro 27524
gen 27525
mp 27454 27483 27526
gen 27527
gen 27528
mp 87 27448 27529
intro 27530
* 14704 5
= 27532 1
* 1 18
* 5 14704
= 27535 1
= 816 1
+ 70 64
+ 190 802
+ 190 1
= 27539 27540
spec 66 1 395
spec 65 5 27542
refl 27538
law 27544
subst 27541 64 59 27543 27545
= 816 4178
spec 65 17 27542
refl 5315
law 27549
subst 27547 4330 70 27548 27550
subst 27537 27538 77 27546 27551
* 5 103
+ 812 59
= 27553 27554
spec 74 1 395
spec 73 17 27556
spec 27555 5 27557
subst 27536 5315 77 27552 27558
* 14704 1
* 1 14704
= 27560 27561
spec 66 18 395
spec 27562 1 27563
subst 27533 27534 77 27559 27564
gen 27565
gen 27566
gen 27567
mp 81 27531 27568
intro 27569
* 17 27086
* 17 144
+ 69 27572
= 27571 27573
imp 72 27574
all 27575
* 5 2111
+ 59 27463
= 27577 27578
ind 72
* 17 26744
= 27581 1
= 69 1
+ 59 0
+ 69 0
= 27585 27509
refl 27584
law 27587
subst 27586 0 27463 27478 27588
= 1 27585
add0 59
law 27591
subst 27590 27584 59 27592 27588
subst 27583 27584 27578 27589 27593
= 27581 70
refl 27577
law 27596
subst 27595 2111 1 26801 27597
subst 27582 59 27578 27594 27598
mp 27579 27580 27599
* 102 27100
= 27601 1
* 17 9
s 18
* 102 27604
= 27605 1
+ 68 17
* 102 18
+ 27608 102
= 27609 1
+ 71 17
+ 191 102
= 27612 1
+ 70 17
+ 69 27614
+ 190 102
+ 186 27616
+ 186 1
= 27617 27618
* 102 6
= 1 27620
mulS 17 1
law 27622
refl 27572
law 27624
subst 27621 27572 27614 27623 27625
refl 27615
law 27627
subst 27619 27614 27572 27626 27628
+ 191 1
+ 186 27540
= 27630 27631
+ 400 5
+ 27633 1
+ 400 8
= 27634 27635
all 27636
spec 23 69 395
spec 27637 70 27638
spec 27632 17 27639
subst 27613 27615 27573 27629 27640
= 27609 17582
refl 27607
law 27643
subst 27642 68 71 395 27644
subst 27610 27611 27573 27641 27645
mulS 17 8
law 27647
subst 27606 27607 27573 27646 27648
= 27601 4725
addS 5 1
law 27651
refl 27571
law 27653
subst 27650 27086 9 27652 27654
subst 27602 27603 27573 27649 27655
intro 27656
gen 27657
mp 27576 27600 27658
gen 27659
gen 27660
mp 75 27570 27661
intro 27662
* 144 5
= 27450 27664
imp 65 27665
all 27666
= 27456 48
ind 65
= 27463 1
* 0 5
= 1 27671
spec 49 1 395
refl 48
law 27674
subst 27672 48 0 27673 27675
subst 27670 0 48 27676 27468
mp 27668 27669 27677
= 27498 1
= 27495 1
* 6 17
= 1 27681
spec 62 1 395
spec 61 5 27683
refl 27664
law 27685
subst 27682 27664 4123 27684 27686
= 27495 42
refl 27493
law 27689
subst 27688 59 64 395 27690
subst 27680 4123 27664 27687 27691
subst 27679 27493 27664 27692 27501
intro 27693
gen 27694
mp 27667 27678 27695
gen 27696
mp 67 27663 27697
intro 27698
* 6 144
+ 27450 144
= 27700 27701
imp 61 27702
all 27703
* 144 0
+ 27456 0
= 27705 27706
ind 61
* 6 0
= 27709 1
+ 27463 0
= 1 27711
add0 27456
law 27713
refl 27706
law 27715
subst 27712 27706 27456 27714 27716
subst 27462 27456 27706 27717 27471
mul0 144
law 27719
subst 27710 0 27706 27718 27720
mp 27707 27708 27721
* 127 6
= 27723 1
+ 58 6
* 127 5
+ 27726 127
= 27727 1
+ 60 6
+ 69 5
+ 27730 127
= 27731 1
+ 60 5
s 27733
+ 27730 17
s 27735
= 27736 1
+ 27493 1
s 27738
+ 27495 5
s 27740
= 27741 1
+ 27493 144
+ 27495 6
= 27744 27088
refl 27743
law 27746
subst 27745 27493 27450 27504 27747
= 1 27744
addS 27493 1
law 27750
subst 27749 27743 27739 27751 27747
subst 27742 27743 27701 27748 27752
= 27736 144
+ 27730 1
+ 27509 5
= 27755 27756
+ 186 5
+ 27758 1
+ 27618 5
= 27759 27760
all 27761
spec 29 59 395
spec 27762 1 27763
spec 27757 5 27764
refl 27734
law 27766
subst 27754 27733 27738 27765 27767
subst 27737 27739 27701 27753 27768
addS 60 5
law 27770
subst 27732 27734 27701 27769 27771
= 27727 27092
refl 27725
law 27774
subst 27773 58 60 395 27775
subst 27728 27729 27701 27772 27776
mulS 6 1
law 27778
subst 27724 27725 27701 27777 27779
intro 27780
gen 27781
mp 27704 27722 27782
gen 27783
mp 63 27699 27784
intro 27785
* 51 144
= 27787 144
imp 56 27788
all 27789
* 51 0
= 27791 0
ind 56
mul0 51
law 27794
mp 27792 27793 27795
* 51 6
= 27797 1
+ 55 51
+ 1826 51
= 27800 1
+ 55 0
s 27802
+ 1826 0
s 27804
= 27805 1
s 55
s 1826
= 27808 144
refl 27807
law 27810
subst 27809 55 1 395 27811
= 27805 144
add0 55
law 27814
refl 27803
law 27816
subst 27813 27802 55 27815 27817
subst 27806 27807 144 27812 27818
addS 55 0
law 27820
subst 27801 27803 144 27819 27821
mulS 51 1
law 27823
subst 27798 27799 144 27822 27824
intro 27825
gen 27826
mp 27790 27796 27827
mp 57 27786 27828
intro 27829
= 10801 1
+ 27456 1
+ 27463 5
= 27833 1
= 27833 13
refl 27832
law 27836
subst 27835 27456 0 27468 27837
subst 27834 2 1 27443 27838
mulS 1 0
law 27840
subst 27831 27832 1 27839 27841
gen 27842
mp 54 27830 27843
intro 27844
* 0 144
= 27846 0
imp 49 27847
all 27848
* 0 0
= 27850 0
ind 49
mul0 0
law 27853
mp 27851 27852 27854
* 0 6
= 27856 1
+ 48 0
+ 27671 0
= 27859 1
add0 48
law 27861
subst 27860 48 0 395 27862
mulS 0 1
law 27864
subst 27857 27858 0 27863 27865
intro 27866
gen 27867
mp 27849 27855 27868
mp 50 27845 27869
intro 27870
= 103 25
imp 27872 337
= 4629 8
imp 27874 311
all 27875
spec 40 17 395
spec 27876 5 27877
spec 27873 1 27878
= 117 1
= 27163 1
spec 14 5 3883
subst 27881 13 8 27882 395
subst 27880 42 8 27883 21926
mp 36 27879 27884
intro 27885
gen 27886
gen 27887
gen 27888
mp 47 27871 27889
intro 27890
+ 17 144
= 27892 27086
imp 27893 37
imp 38 27894
all 27895
= 26744 2111
imp 27897 94
ind 38
subst 27433 2111 1 26801 395
subst 4372 26744 1 27900 27107
intro 27901
mp 27898 27899 27902
= 27158 9
inj 25 8
law 27905
+ 102 6
= 27907 1
subst 27908 27086 9 27652 395
= 1 27907
addS 17 1
law 27911
refl 27892
law 27913
subst 27910 27892 27158 27912 27914
subst 27161 27892 9 27909 27915
mp 27904 27906 27916
mp 36 395 27917
intro 27918
intro 27919
gen 27920
mp 27896 27903 27921
gen 27922
gen 27923
mp 41 27891 27924
intro 27925
+ 102 18
= 27927 1
subst 21919 4154 31 21930 21937
= 1 14705
+ 14704 1
= 27931 19539
spec 17470 5 17471
spec 27932 1 27933
subst 27930 19 20 27934 21936
subst 27928 19 31 27929 27935
gen 27936
gen 27937
gen 27938
mp 35 27926 27939
intro 27940
+ 17 13
+ 117 17
= 1 27943
spec 17470 1 17471
spec 10753 5 27945
refl 26
law 27947
subst 27944 26 27942 27946 27948
= 27927 103
refl 20
law 27951
subst 27950 8 13 12279 27952
subst 27928 27942 26 27949 27953
subst 21919 20 26 27954 27934
gen 27955
gen 27956
gen 27957
mp 30 27941 27958
intro 27959
+ 18 144
+ 17 27086
= 27961 27962
imp 21 27963
all 27964
+ 8 0
+ 5 2111
= 27966 27967
ind 21
+ 18 0
= 27970 1
= 18 25
= 1 26744
refl 2111
law 27974
subst 27973 2111 1 26801 27975
refl 8
law 27977
subst 27972 1 2111 27976 27978
add0 8
law 27980
subst 27971 8 27967 27979 27981
mp 27968 27969 27982
+ 14704 6
= 27984 1
s 19
s 14705
= 27987 1
s 20
s 27927
= 27990 1
+ 17 9
+ 102 27604
= 27993 103
= 1 27100
subst 27995 27086 9 27652 27131
refl 27992
law 27997
subst 27994 9 27086 27996 27998
= 1 27993
addS 17 8
law 28001
subst 28000 27992 27989 28002 27998
subst 27991 27992 27962 27999 28003
= 27987 144
refl 27986
law 28006
subst 28005 19 20 395 28007
subst 27988 27989 27962 28004 28008
addS 18 1
law 28010
subst 27985 27986 27962 28009 28011
intro 28012
gen 28013
mp 27965 27983 28014
gen 28015
gen 28016
mp 24 27960 28017
intro 28018
+ 144 5
= 27086 28020
imp 14 28021
all 28022
= 2111 2
ind 14
+ 0 5
= 1 28026
refl 2
law 28028
subst 28027 2 1 27443 28029
subst 27431 1 2 28030 26801
mp 28024 28025 28031
= 27604 1
s 13
+ 6 17
= 1 28035
spec 11 1 395
spec 10 5 28037
refl 28020
law 28039
subst 28036 28020 28034 28038 28040
= 27604 144
refl 9
law 28043
subst 28042 8 13 395 28044
subst 28033 28034 28020 28041 28045
subst 27101 9 28020 28046 27652
intro 28047
gen 28048
mp 28023 28032 28049
gen 28050
mp 16 28019 28051
intro 28052
+ 6 144
s 27086
= 28054 28055
imp 10 28056
all 28057
+ 144 0
= 28059 26798
ind 10
+ 6 0
= 28062 1
subst 27050 1 2111 27976 27075
add0 144
law 28065
subst 28063 144 26798 28064 28066
mp 28060 28061 28067
+ 127 6
= 28069 1
s 7
s 27102
= 28072 1
s 9
s 27604
= 28075 144
refl 28074
law 28077
subst 28076 9 27086 27996 28078
= 28072 144
refl 28071
law 28081
subst 28080 7 9 395 28082
subst 28073 28074 28055 28079 28083
addS 6 1
law 28085
subst 28070 28071 28055 28084 28086
intro 28087
gen 28088
mp 28058 28068 28089
gen 28090
mp 12 28053 28091
intro 28092
+ 0 144
= 28094 144
imp 3 28095
all 28096
+ 0 0
= 28098 0
ind 3
add0 0
law 28101
mp 28099 28100 28102
+ 0 6
= 28104 1
s 2
s 28026
= 28107 144
refl 28106
law 28109
subst 28108 2 1 395 28110
addS 0 1
law 28112
subst 28105 28106 144 28111 28113
intro 28114
gen 28115
mp 28097 28103 28116
mp 4 28093 28117"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ ((n0 * n1) * n2)) + n3) = (((n0 * n1) + (n0 * n2)) + (n1 * n2))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((((((n0 = n3) → ((((n1 = n4) → ((n2 = n5) → False)) → False) → False)) → False) → False) → (((((n0 = n3) → ((((n1 = n5) → ((n2 = n4) → False)) → False) → False)) → False) → False) → (((((n0 = n4) → ((((n1 = n3) → ((n2 = n5) → False)) → False) → False)) → False) → False) → (((((n0 = n4) → ((((n1 = n5) → ((n2 = n3) → False)) → False) → False)) → False) → False) → (((((n0 = n5) → ((((n1 = n3) → ((n2 = n4) → False)) → False) → False)) → False) → False) → (((n0 = n5) → ((((n1 = n4) → ((n2 = n3) → False)) → False) → False)) → False)))))) → ((((n3 = (Nat.succ 0)) → False) → (((((n3 = (Nat.succ (Nat.succ 0))) → ((n4 = (Nat.succ (Nat.succ 0))) → False)) → False) → False) → (((((n3 = (Nat.succ (Nat.succ 0))) → ((((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) → ((n5 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False) → (((((n3 = (Nat.succ (Nat.succ 0))) → ((((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) → ((n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False) → False) → (((n3 = (Nat.succ (Nat.succ 0))) → ((((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) → ((n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((((((n0 = n3) → ((((n1 = n4) → ((n2 = n5) → False)) → False) → False)) → False) → False) → (((((n0 = n3) → ((((n1 = n5) → ((n2 = n4) → False)) → False) → False)) → False) → False) → (((((n0 = n4) → ((((n1 = n3) → ((n2 = n5) → False)) → False) → False)) → False) → False) → (((((n0 = n4) → ((((n1 = n5) → ((n2 = n3) → False)) → False) → False)) → False) → False) → (((((n0 = n5) → ((((n1 = n3) → ((n2 = n4) → False)) → False) → False)) → False) → False) → (((n0 = n5) → ((((n1 = n4) → ((n2 = n3) → False)) → False) → False)) → False)))))) → ((((n3 = (Nat.succ 0)) → False) → (((((n3 = (Nat.succ (Nat.succ 0))) → ((n4 = (Nat.succ (Nat.succ 0))) → False)) → False) → False) → (((((n3 = (Nat.succ (Nat.succ 0))) → ((((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) → ((n5 = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → False)) → False) → False) → (((((n3 = (Nat.succ (Nat.succ 0))) → ((((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) → ((n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False) → False) → (((n3 = (Nat.succ (Nat.succ 0))) → ((((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) → ((n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ ((n0 * n1) * n2)) + n3) = (((n0 * n1) + (n0 * n2)) + (n1 * n2))) → False)) → False)) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n1)) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (((∃ n3 : Nat, (((Nat.succ ((n0 * n1) * n2)) + n3) = (((n0 * n1) + (n0 * n2)) + (n1 * n2)))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((((n0 = n3) ∧ ((n1 = n4) ∧ (n2 = n5))) → False) → ((((n0 = n3) ∧ ((n1 = n5) ∧ (n2 = n4))) → False) → ((((n0 = n4) ∧ ((n1 = n3) ∧ (n2 = n5))) → False) → ((((n0 = n4) ∧ ((n1 = n5) ∧ (n2 = n3))) → False) → ((((n0 = n5) ∧ ((n1 = n3) ∧ (n2 = n4))) → False) → ((n0 = n5) ∧ ((n1 = n4) ∧ (n2 = n3)))))))) ∧ (((n3 = (Nat.succ 0)) → False) → ((((n3 = (Nat.succ (Nat.succ 0))) ∧ (n4 = (Nat.succ (Nat.succ 0)))) → False) → ((((n3 = (Nat.succ (Nat.succ 0))) ∧ ((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ (n5 = (Nat.succ (Nat.succ (Nat.succ 0)))))) → False) → ((((n3 = (Nat.succ (Nat.succ 0))) ∧ ((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False) → ((n3 = (Nat.succ (Nat.succ 0))) ∧ ((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) ∧ ((∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((((n0 = n3) ∧ ((n1 = n4) ∧ (n2 = n5))) → False) → ((((n0 = n3) ∧ ((n1 = n5) ∧ (n2 = n4))) → False) → ((((n0 = n4) ∧ ((n1 = n3) ∧ (n2 = n5))) → False) → ((((n0 = n4) ∧ ((n1 = n5) ∧ (n2 = n3))) → False) → ((((n0 = n5) ∧ ((n1 = n3) ∧ (n2 = n4))) → False) → ((n0 = n5) ∧ ((n1 = n4) ∧ (n2 = n3)))))))) ∧ (((n3 = (Nat.succ 0)) → False) → ((((n3 = (Nat.succ (Nat.succ 0))) ∧ (n4 = (Nat.succ (Nat.succ 0)))) → False) → ((((n3 = (Nat.succ (Nat.succ 0))) ∧ ((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ (n5 = (Nat.succ (Nat.succ (Nat.succ 0)))))) → False) → ((((n3 = (Nat.succ (Nat.succ 0))) ∧ ((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False) → ((n3 = (Nat.succ (Nat.succ 0))) ∧ ((n4 = (Nat.succ (Nat.succ (Nat.succ 0)))) ∧ (n5 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) → (∃ n3 : Nat, (((Nat.succ ((n0 * n1) * n2)) + n3) = (((n0 * n1) + (n0 * n2)) + (n1 * n2)))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end Replay
