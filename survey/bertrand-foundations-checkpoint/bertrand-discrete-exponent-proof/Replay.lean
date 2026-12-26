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
s 1
v n0
+ 2 3
v n1
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n9
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
* 5 2
s 49
+ 50 3
s 23
* 52 32
s 53
= 51 54
imp 55 9
all 56
imp 57 9
* 3 54
+ 59 49
= 39 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 58 65
imp 66 9
imp 48 67
imp 29 68
all 69
all 70
v n6
s 72
+ 73 3
v n7
s 75
* 76 5
s 77
= 74 78
imp 79 9
all 80
imp 81 9
* 3 78
+ 83 72
= 13 84
imp 85 9
all 86
imp 87 9
imp 88 9
imp 82 89
imp 90 9
imp 91 9
imp 71 92
imp 93 9
imp 94 9
imp 22 95
imp 96 9
imp 97 9
all 98
imp 99 9
imp 100 9
all 101
imp 102 9
+ 1 3
= 104 39
imp 105 9
all 106
imp 107 9
s 2
s 109
s 110
s 111
s 112
s 113
s 114
s 115
s 116
s 117
s 118
s 119
s 120
s 121
s 122
s 123
s 124
s 125
s 126
s 127
s 128
s 129
s 130
s 131
s 132
s 133
s 134
s 135
s 136
s 137
s 138
s 139
s 140
s 141
s 142
s 143
s 144
s 145
s 146
s 147
s 148
s 149
s 150
s 151
s 152
s 153
s 154
s 155
s 156
s 157
s 158
s 159
s 160
s 161
s 162
s 163
s 164
s 165
s 166
s 167
s 168
s 169
s 170
s 171
s 172
s 173
s 174
s 175
s 176
s 177
s 178
s 179
s 180
s 181
s 182
s 183
s 184
s 185
s 186
s 187
s 188
s 189
s 190
s 191
s 192
s 193
s 194
s 195
s 196
s 197
s 198
s 199
s 200
s 201
s 202
s 203
s 204
s 205
s 206
s 207
s 208
s 209
s 210
s 211
s 212
s 213
s 214
s 215
s 216
s 217
s 218
s 219
s 220
s 221
s 222
s 223
s 224
s 225
s 226
s 227
s 228
s 229
s 230
s 231
s 232
s 233
* 234 170
* 39 39
* 235 236
+ 237 3
= 238 32
imp 239 9
all 240
imp 241 9
* 122 122
* 243 39
= 24 244
imp 245 9
all 246
imp 247 9
* 109 5
+ 249 3
* 2 32
= 250 251
imp 252 9
all 253
imp 254 9
* 2 5
v n5
* 2 257
+ 122 258
* 259 23
+ 256 260
s 261
+ 262 3
= 263 251
imp 264 9
all 265
imp 266 9
imp 255 267
imp 248 268
imp 242 269
imp 108 270
imp 103 271
all 272
all 273
all 274
all 275
all 276"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n0
z
+ 0 1
= 2 0
all 3
+ 1 0
= 5 0
all 6
v n1
s 8
+ 9 0
+ 8 0
s 11
= 10 12
all 13
all 14
+ 0 8
= 11 16
all 17
all 18
v n2
+ 20 8
+ 21 0
+ 20 11
= 22 23
all 24
all 25
all 26
+ 20 0
+ 28 8
= 22 29
all 30
all 31
all 32
+ 8 28
= 23 34
all 35
all 36
all 37
= 28 11
= 20 8
imp 39 40
all 41
all 42
all 43
+ 0 20
= 45 16
imp 46 40
all 47
all 48
all 49
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 11 9
imp 105 95
all 106
imp 107 95
all 108
= 8 0
= 28 8
imp 111 95
all 112
imp 113 95
imp 110 114
all 115
all 116
v n3
+ 118 0
= 119 20
imp 120 95
all 121
imp 122 95
= 119 8
imp 124 95
all 125
imp 126 95
imp 114 127
imp 123 128
all 129
all 130
all 131
v n4
+ 133 0
= 134 118
imp 135 95
all 136
imp 137 95
+ 133 20
+ 139 0
+ 118 8
= 140 141
imp 142 95
all 143
imp 144 95
imp 114 145
imp 138 146
all 147
all 148
all 149
all 150
* 133 20
+ 152 0
* 118 8
= 153 154
imp 155 95
all 156
imp 157 95
imp 114 158
imp 138 159
all 160
all 161
all 162
all 163
+ 141 0
= 165 21
imp 166 95
all 167
imp 168 95
imp 169 123
all 170
all 171
all 172
s 20
+ 174 0
= 175 9
imp 176 95
all 177
imp 178 95
imp 114 179
all 180
all 181
= 10 8
imp 183 95
all 184
imp 185 95
imp 186 95
all 187
= 175 8
imp 189 95
all 190
imp 191 95
imp 110 95
imp 192 193
all 194
all 195
= 0 1
imp 197 95
s 0
= 8 199
imp 200 95
all 201
imp 202 95
imp 198 203
all 204
imp 114 95
= 11 20
imp 207 95
all 208
imp 209 95
imp 206 210
all 211
all 212
imp 193 192
imp 114 214
all 215
all 216
imp 210 110
imp 114 218
all 219
all 220
= 10 20
imp 222 95
all 223
imp 224 95
imp 206 225
all 226
all 227
s 154
+ 229 0
= 230 75
imp 231 95
all 232
imp 233 95
s 118
+ 235 0
= 236 20
imp 237 95
all 238
imp 239 95
imp 234 240
all 241
all 242
all 243
s 57
* 245 8
+ 246 0
s 245
* 247 248
* 248 0
* 248 8
* 245 251
+ 250 252
= 249 253
all 254
all 255
s 133
+ 257 0
= 258 118
imp 259 95
all 260
imp 261 95
s 139
+ 263 0
= 264 141
imp 265 95
all 266
imp 267 95
imp 114 268
imp 262 269
all 270
all 271
all 272
all 273
+ 57 0
= 275 9
imp 276 95
all 277
imp 278 95
all 279
= 10 235
imp 281 95
all 282
imp 283 95
* 235 0
+ 285 8
= 286 20
imp 287 95
all 288
imp 289 95
imp 290 95
imp 284 291
imp 292 95
imp 293 95
all 294
imp 295 95
all 296
all 297
* 174 118
s 299
= 10 300
imp 301 95
all 302
imp 303 95
* 300 0
+ 305 8
= 306 133
imp 307 95
all 308
imp 309 95
imp 310 95
imp 304 311
imp 312 95
* 0 300
+ 314 8
= 133 315
imp 316 95
all 317
imp 318 95
imp 319 95
imp 304 320
imp 321 95
imp 313 322
all 323
all 324
all 325
all 326
imp 322 95
all 328
imp 329 95
all 330
all 331
all 332
v n5
s 334
= 258 335
imp 336 95
all 337
imp 338 95
* 257 8
+ 340 118
= 341 334
* 257 0
+ 343 20
= 344 334
imp 345 210
imp 342 346
imp 339 347
all 348
all 349
all 350
all 351
all 352
all 353
= 175 235
imp 355 95
all 356
imp 357 95
+ 285 20
= 359 133
imp 360 95
all 361
imp 362 95
imp 363 95
imp 358 364
imp 365 95
= 286 133
imp 367 95
all 368
imp 369 95
imp 370 95
imp 284 371
imp 372 95
imp 373 110
imp 366 374
all 375
all 376
all 377
all 378
imp 322 313
all 380
all 381
all 382
all 383
* 235 133
s 385
= 175 386
imp 387 95
all 388
imp 389 95
* 0 386
+ 391 20
= 334 392
imp 393 95
all 394
imp 395 95
imp 396 95
imp 390 397
imp 398 95
= 10 386
imp 400 95
all 401
imp 402 95
+ 391 8
= 334 404
imp 405 95
all 406
imp 407 95
imp 408 95
imp 403 409
imp 410 95
imp 411 110
imp 399 412
all 413
all 414
all 415
all 416
all 417
+ 245 0
* 57 8
s 420
= 419 421
imp 422 95
all 423
imp 424 95
* 0 421
+ 426 57
= 20 427
imp 428 95
all 429
imp 430 95
imp 431 95
imp 425 432
imp 433 95
v n6
s 435
= 175 436
imp 437 95
all 438
imp 439 95
v n7
* 8 441
s 442
+ 443 0
s 174
* 445 118
s 446
= 444 447
imp 448 95
all 449
imp 450 95
* 0 447
+ 452 442
= 133 453
imp 454 95
all 455
imp 456 95
imp 457 95
imp 451 458
imp 459 95
imp 322 460
imp 440 461
all 462
all 463
s 257
* 465 8
s 466
= 236 467
imp 468 95
all 469
imp 470 95
* 0 467
+ 472 118
= 20 473
imp 474 95
all 475
imp 476 95
imp 477 95
imp 471 478
imp 479 95
imp 480 95
imp 464 481
imp 482 95
imp 483 95
imp 434 484
imp 485 95
imp 486 95
all 487
imp 488 95
imp 489 95
all 490
imp 491 95
= 175 441
imp 493 95
all 494
imp 495 95
v n8
* 8 497
s 498
+ 499 0
= 500 447
imp 501 95
all 502
imp 503 95
+ 452 498
= 133 505
imp 506 95
all 507
imp 508 95
imp 509 95
imp 504 510
imp 511 95
imp 322 512
imp 496 513
all 514
all 515
* 335 8
s 517
= 236 518
imp 519 95
all 520
imp 521 95
* 0 518
+ 523 118
= 20 524
imp 525 95
all 526
imp 527 95
imp 528 95
imp 522 529
imp 530 95
imp 531 95
imp 516 532
imp 533 95
imp 534 95
imp 434 535
imp 536 95
imp 537 95
all 538
imp 539 95
imp 540 95
all 541
imp 542 95
* 0 118
= 8 544
imp 545 95
imp 543 546
imp 547 95
imp 548 95
all 549
imp 550 95
imp 492 551
all 552
all 553
all 554
= 175 1
imp 556 95
all 557
imp 558 95
* 8 435
s 560
+ 561 0
= 562 447
imp 563 95
all 564
imp 565 95
+ 452 560
= 133 567
imp 568 95
all 569
imp 570 95
imp 571 95
imp 566 572
imp 573 95
imp 322 574
imp 559 575
all 576
all 577
= 236 421
imp 579 95
all 580
imp 581 95
+ 426 118
= 20 583
imp 584 95
all 585
imp 586 95
imp 587 95
imp 582 588
imp 589 95
imp 590 95
imp 578 591
imp 592 95
imp 593 95
imp 434 594
imp 595 95
imp 596 95
all 597
imp 598 95
imp 599 95
all 600
imp 601 95
= 0 57
imp 602 603
all 604
all 605
= 258 518
imp 607 95
all 608
imp 609 95
+ 523 133
= 20 611
imp 612 95
all 613
imp 614 95
imp 615 95
imp 610 616
imp 617 95
imp 618 95
imp 516 619
imp 620 95
imp 621 95
imp 434 622
imp 623 95
imp 624 95
all 625
imp 626 95
imp 627 95
all 628
imp 629 95
imp 543 110
imp 630 631
all 632
all 633
all 634
all 635
= 275 20
imp 637 95
all 638
imp 639 95
= 275 8
imp 641 95
all 642
imp 643 95
= 275 75
imp 645 95
all 646
imp 647 95
imp 644 648
imp 640 649
all 650
all 651
* 118 0
= 653 20
imp 654 95
all 655
imp 656 95
= 653 75
imp 658 95
all 659
imp 660 95
imp 657 661
all 662
all 663
all 664
imp 179 114
all 666
all 667
= 28 75
imp 669 95
all 670
imp 671 95
imp 644 672
all 673
all 674
= 11 118
imp 676 95
all 677
imp 678 95
= 65 20
imp 680 95
all 681
imp 682 95
imp 679 683
imp 644 684
all 685
imp 127 95
imp 686 687
imp 688 95
imp 689 95
imp 644 690
imp 691 95
imp 692 95
all 693
imp 694 95
all 695
all 696
imp 644 203
all 698
* 8 8
* 8 700
s 701
= 64 702
imp 703 95
all 704
imp 705 95
imp 644 706
all 707
* 118 20
* 709 65
* 154 76
= 710 711
all 712
all 713
all 714
all 715
= 275 133
imp 717 95
all 718
imp 719 95
= 11 133
imp 721 95
all 722
imp 723 95
= 65 334
imp 725 95
all 726
imp 727 95
imp 724 728
imp 644 729
all 730
= 28 118
imp 732 95
all 733
imp 734 95
* 174 334
s 736
* 737 8
* 235 334
s 739
* 740 0
s 741
= 738 742
imp 743 95
all 744
imp 745 95
imp 746 95
all 747
imp 748 95
imp 225 749
imp 735 750
imp 731 751
imp 720 752
all 753
all 754
all 755
all 756
s 76
* 8 758
+ 759 0
* 20 760
s 761
s 75
* 763 758
= 762 764
all 765
all 766
all 767
= 65 118
imp 769 95
all 770
imp 771 95
imp 210 772
imp 644 773
all 774
= 10 118
imp 776 95
all 777
imp 778 95
* 9 133
s 780
* 781 0
* 386 20
s 783
= 782 784
imp 785 95
all 786
imp 787 95
imp 779 788
all 789
imp 790 95
all 791
imp 792 95
imp 775 793
imp 640 794
all 795
all 796
s 285
+ 709 8
* 798 799
+ 20 800
* 0 799
+ 802 20
* 803 235
+ 804 8
= 801 805
all 806
all 807
all 808
all 809
* 386 0
= 811 8
imp 812 95
all 813
imp 814 95
+ 334 8
= 816 392
imp 817 95
all 818
imp 819 95
imp 820 95
imp 390 821
imp 822 95
imp 815 823
imp 399 824
all 825
all 826
all 827
all 828
all 829
= 275 118
imp 831 95
all 832
imp 833 95
= 65 133
imp 835 95
all 836
imp 837 95
imp 679 838
imp 644 839
all 840
= 8 392
imp 842 95
all 843
imp 844 95
imp 845 95
imp 390 846
imp 847 95
= 175 334
imp 849 95
all 850
imp 851 95
* 174 435
s 853
= 10 854
imp 855 95
all 856
imp 857 95
* 0 854
+ 859 8
= 441 860
imp 861 95
all 862
imp 863 95
imp 864 95
imp 858 865
imp 866 95
= 118 860
imp 868 95
all 869
imp 870 95
imp 871 95
imp 858 872
imp 873 95
imp 867 874
imp 852 875
all 876
all 877
imp 878 95
imp 848 879
imp 880 95
imp 881 95
all 882
imp 883 95
imp 679 884
imp 841 885
imp 834 886
all 887
all 888
all 889
all 890
imp 322 724
all 892
all 893
all 894
all 895
= 134 8
imp 897 95
all 898
imp 899 95
* 174 133
s 901
= 10 902
imp 903 95
all 904
imp 905 95
* 0 902
+ 907 8
= 118 908
imp 909 95
all 910
imp 911 95
imp 912 95
imp 906 913
imp 914 95
imp 867 915
imp 852 916
all 917
all 918
imp 919 95
all 920
imp 921 95
imp 900 922
imp 686 923
imp 644 924
all 925
all 926
all 927
all 928
s 340
= 236 930
imp 931 95
all 932
imp 933 95
* 0 930
+ 935 118
= 20 936
imp 937 95
all 938
imp 939 95
imp 940 95
imp 934 941
imp 942 95
= 175 435
imp 944 95
all 945
imp 946 95
* 174 441
s 948
= 10 949
imp 950 95
all 951
imp 952 95
* 0 949
+ 954 8
= 497 955
imp 956 95
all 957
imp 958 95
imp 959 95
imp 953 960
imp 961 95
imp 962 322
imp 947 963
all 964
all 965
imp 966 95
imp 943 967
imp 968 95
imp 969 95
all 970
imp 971 95
imp 972 95
all 973
imp 974 95
all 975
all 976
all 977
all 978
* 174 497
s 980
= 10 981
imp 982 95
all 983
imp 984 95
v n9
* 0 981
+ 987 8
= 986 988
imp 989 95
all 990
imp 991 95
imp 992 95
imp 985 993
imp 994 95
imp 995 867
imp 852 996
all 997
all 998
= 175 118
imp 1000 95
all 1001
imp 1002 95
= 334 908
imp 1004 95
all 1005
imp 1006 95
imp 1007 95
imp 906 1008
imp 1009 95
imp 1010 867
imp 1003 1011
imp 999 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
all 1019
imp 947 461
all 1021
all 1022
imp 943 95
imp 1023 1024
imp 1025 95
imp 1026 95
imp 434 1027
imp 1028 95
imp 1029 95
all 1030
imp 1031 95
imp 1032 95
all 1033
imp 1034 95
* 118 334
s 1036
+ 1037 0
= 1038 467
imp 1039 95
all 1040
imp 1041 95
+ 472 1036
= 20 1043
imp 1044 95
all 1045
imp 1046 95
imp 1047 95
imp 1042 1048
imp 1049 95
imp 1050 95
imp 464 1051
imp 1052 95
imp 1053 95
imp 434 1054
imp 1055 95
imp 1056 95
all 1057
imp 1058 95
imp 1059 95
all 1060
imp 1061 95
imp 1035 1062
all 1063
all 1064
all 1065
* 8 334
s 1067
+ 1068 0
= 1069 447
imp 1070 95
all 1071
imp 1072 95
+ 452 1067
= 133 1074
imp 1075 95
all 1076
imp 1077 95
imp 1078 95
imp 1073 1079
imp 1080 95
imp 322 1081
imp 559 1082
all 1083
all 1084
imp 434 95
imp 1085 1086
imp 1087 95
imp 1088 95
imp 434 1089
imp 1090 95
imp 1091 95
all 1092
imp 1093 95
imp 1094 95
all 1095
imp 1096 95
all 1097
= 175 57
imp 1099 95
all 1100
imp 1101 95
imp 1102 1082
all 1103
all 1104
s 246
= 236 1106
imp 1107 95
all 1108
imp 1109 95
* 0 1106
+ 1111 118
= 20 1112
imp 1113 95
all 1114
imp 1115 95
imp 1116 95
imp 1110 1117
imp 1118 95
imp 1119 95
imp 1105 1120
imp 1121 95
imp 1122 95
imp 434 1123
imp 1124 95
imp 1125 95
all 1126
imp 1127 95
imp 1128 95
all 1129
imp 1130 95
all 1131
imp 603 95
+ 709 0
= 1134 8
imp 1135 95
all 1136
imp 1137 95
imp 1035 1138
all 1139
all 1140
imp 1133 1141
all 1142
* 76 65
* 118 1144
* 118 75
* 0 0
* 1146 1147
= 1145 1148
all 1149
all 1150
all 1151
all 1152
s 152
+ 1154 0
= 1155 154
imp 1156 95
all 1157
imp 1158 95
imp 114 1159
imp 640 1160
imp 262 1161
all 1162
all 1163
all 1164
all 1165
+ 0 57
= 199 1167
all 1168
* 245 118
+ 1170 8
* 245 20
+ 1172 0
+ 1171 1173
+ 118 20
* 245 1175
+ 1176 11
= 1174 1177
all 1178
all 1179
all 1180
all 1181
* 245 0
+ 1183 245
* 245 1167
+ 1185 1
= 1184 1186
all 1187
+ 57 57
* 245 57
+ 1190 1
= 1189 1191
= 245 1191
+ 1191 57
+ 1190 57
= 1194 1195
= 248 1195
+ 1195 57
* 245 1191
+ 1199 1
= 1198 1200
s 248
= 1202 1200
+ 1200 57
+ 1199 57
= 1204 1205
s 1202
= 1207 1205
+ 1205 57
* 245 1195
+ 1210 1
= 1209 1211
s 1207
= 1213 1211
+ 1211 57
+ 1210 57
= 1215 1216
s 1213
= 1218 1216
+ 1216 57
* 245 1200
+ 1221 1
= 1220 1222
s 1218
= 1224 1222
+ 1222 57
+ 1221 57
= 1226 1227
s 1224
= 1229 1227
+ 1227 57
* 245 1205
+ 1232 1
= 1231 1233
s 1229
= 1235 1233
+ 1233 57
+ 1232 57
= 1237 1238
s 1235
= 1240 1238
+ 1238 57
* 245 1211
+ 1243 1
= 1242 1244
s 1240
= 1246 1244
+ 1244 57
+ 1243 57
= 1248 1249
s 1246
= 1251 1249
+ 1249 57
* 245 1216
+ 1254 1
= 1253 1255
s 1251
= 1257 1255
+ 1255 57
+ 1254 57
= 1259 1260
s 1257
= 1262 1260
+ 1260 57
* 245 1222
+ 1265 1
= 1264 1266
s 1262
= 1268 1266
+ 1266 57
+ 1265 57
= 1270 1271
s 1268
= 1273 1271
* 20 247
* 245 75
+ 1276 76
= 1275 1277
all 1278
all 1279
all 1280
* 1266 1191
* 245 1266
+ 1283 1
= 1282 1284
* 1266 1200
* 245 1284
+ 1287 1
= 1286 1288
* 1266 1222
* 245 1288
+ 1291 1
= 1290 1292
* 1266 1266
* 245 1292
+ 1295 1
= 1294 1296
* 1271 1191
* 245 1271
+ 1299 1
= 1298 1300
* 1271 1200
* 245 1300
+ 1303 1
= 1302 1304
* 1271 1222
* 245 1304
+ 1307 1
= 1306 1308
* 1271 1266
* 245 1308
+ 1311 1
= 1310 1312
* 1271 1284
* 245 1312
+ 1315 1
= 1314 1316
* 1271 1288
* 245 1316
+ 1319 1
= 1318 1320
* 1271 1292
* 245 1320
+ 1323 1
= 1322 1324
* 1271 1296
* 245 1324
+ 1327 1
= 1326 1328
* 1195 1191
= 1330 1211
* 1195 1200
= 1332 1244
* 1195 1222
* 245 1244
+ 1335 1
= 1334 1336
+ 1336 57
+ 1335 57
= 1338 1339
* 245 1336
+ 1341 1
+ 1342 1195
* 245 1339
+ 1344 57
= 1343 1345
* 1195 1271
= 1347 1345
* 1195 1300
* 245 1345
+ 1350 1
= 1349 1351
* 1195 1304
* 245 1351
+ 1354 1
= 1353 1355
* 1195 1308
* 245 1355
+ 1358 1
= 1357 1359
* 1195 1312
* 245 1359
+ 1362 1
= 1361 1363
* 1195 1316
* 245 1363
+ 1366 1
= 1365 1367
* 1195 1320
* 245 1367
+ 1370 1
= 1369 1371
* 1195 1324
* 245 1371
+ 1374 1
= 1373 1375
* 1195 1328
* 245 1375
+ 1378 1
= 1377 1379
+ 1379 57
+ 1378 57
= 1381 1382
+ 1200 1191
= 1384 1211
* 1191 1195
= 1386 1211
* 1191 1211
= 1388 1244
* 1191 1244
= 1390 1336
+ 1342 1191
+ 1344 1
= 1392 1393
* 1191 1339
= 1395 1393
+ 1393 57
= 1397 1345
* 245 1393
+ 1399 1
+ 1400 1191
= 1401 1351
* 1191 1345
= 1403 1351
+ 1351 57
+ 1350 57
= 1405 1406
+ 1355 1191
* 245 1406
+ 1409 1
= 1408 1410
* 1191 1406
= 1412 1410
+ 1410 57
+ 1409 57
= 1414 1415
* 245 1410
+ 1417 1
+ 1418 1191
* 245 1415
+ 1420 1
= 1419 1421
* 1191 1415
= 1423 1421
+ 1421 57
+ 1420 57
= 1425 1426
* 245 1421
+ 1428 1
+ 1429 1191
* 245 1426
+ 1431 1
= 1430 1432
* 1191 1426
= 1434 1432
+ 1432 57
+ 1431 57
= 1436 1437
* 245 1432
+ 1439 1
+ 1440 1191
* 245 1437
+ 1442 1
= 1441 1443
* 1191 1437
= 1445 1443
+ 1443 57
+ 1442 57
= 1447 1448
* 245 1443
+ 1450 1
+ 1451 1191
* 245 1448
+ 1453 1
= 1452 1454
* 1191 1448
= 1456 1454
+ 1454 57
+ 1453 57
= 1458 1459
+ 1244 1195
= 1461 1260
+ 1339 1211
* 245 1260
+ 1464 57
= 1463 1465
+ 1345 1244
* 245 1465
+ 1468 57
= 1467 1469
+ 1351 1339
* 245 1469
+ 1472 57
= 1471 1473
+ 1355 1345
* 245 1473
+ 1476 57
= 1475 1477
+ 1359 1406
* 245 1477
+ 1480 57
= 1479 1481
+ 1363 1415
* 245 1481
+ 1484 57
= 1483 1485
+ 1367 1426
* 245 1485
+ 1488 57
= 1487 1489
+ 1371 1437
* 245 1489
+ 1492 57
= 1491 1493
+ 1375 1448
* 245 1493
+ 1496 57
= 1495 1497
+ 1465 57
= 1499 1284
+ 1469 57
= 1501 1288
+ 1473 57
= 1503 1292
+ 1477 57
= 1505 1296
+ 1481 57
* 245 1296
+ 1508 1
= 1507 1509
+ 1485 57
* 245 1509
+ 1512 1
= 1511 1513
+ 1489 57
* 245 1513
+ 1516 1
= 1515 1517
+ 1493 57
* 245 1517
+ 1520 1
= 1519 1521
+ 1497 57
* 245 1521
+ 1524 1
= 1523 1525
+ 1382 1459
* 245 1525
+ 1528 1
= 1527 1529
+ 1271 57
* 245 1227
+ 1532 1
= 1531 1533
s 1273
= 1535 1533
+ 1533 57
+ 1532 57
= 1537 1538
s 1535
= 1540 1538
+ 1538 57
* 245 1233
+ 1543 1
= 1542 1544
s 1540
= 1546 1544
+ 1544 57
+ 1543 57
= 1548 1549
s 1546
= 1551 1549
+ 1549 57
* 245 1238
+ 1554 1
= 1553 1555
s 1551
= 1557 1555
+ 1555 57
+ 1554 57
= 1559 1560
s 1557
= 1562 1560
+ 1560 57
= 1564 1336
s 1562
= 1566 1336
s 1566
= 1568 1339
+ 1339 57
* 245 1249
+ 1571 1
= 1570 1572
s 1568
= 1574 1572
+ 1572 57
+ 1571 57
= 1576 1577
s 1574
= 1579 1577
+ 1577 57
* 245 1255
+ 1582 1
= 1581 1583
s 1579
= 1585 1583
+ 1583 57
+ 1582 57
= 1587 1588
s 1585
= 1590 1588
+ 1588 57
+ 1464 1
= 1592 1593
s 1590
= 1595 1593
+ 1593 57
= 1597 1465
s 1595
= 1599 1465
s 1599
= 1601 1284
+ 1284 57
+ 1283 57
= 1603 1604
s 1601
= 1606 1604
+ 1604 57
= 1608 1300
s 1606
= 1610 1300
+ 1300 57
+ 1299 57
= 1612 1613
s 1610
= 1615 1613
+ 1613 57
* 245 1533
+ 1618 1
= 1617 1619
s 1615
= 1621 1619
+ 1619 57
+ 1618 57
= 1623 1624
s 1621
= 1626 1624
+ 1624 57
* 245 1538
+ 1629 1
= 1628 1630
s 1626
= 1632 1630
+ 1630 57
+ 1629 57
= 1634 1635
s 1632
= 1637 1635
+ 1635 57
* 245 1544
+ 1640 1
= 1639 1641
s 1637
= 1643 1641
+ 1641 57
+ 1640 57
= 1645 1646
s 1643
= 1648 1646
+ 1646 57
* 245 1549
+ 1651 1
= 1650 1652
s 1648
= 1654 1652
+ 1652 57
+ 1651 57
= 1656 1657
s 1654
= 1659 1657
+ 1657 57
* 245 1555
+ 1662 1
= 1661 1663
s 1659
= 1665 1663
+ 1663 57
+ 1662 57
= 1667 1668
s 1665
= 1670 1668
+ 1668 57
* 245 1560
+ 1673 1
= 1672 1674
s 1670
= 1676 1674
+ 1674 57
+ 1673 57
= 1678 1679
s 1676
= 1681 1679
+ 1679 57
= 1683 1342
s 1681
= 1685 1342
+ 1342 57
+ 1341 57
= 1687 1688
s 1685
= 1690 1688
+ 1688 57
= 1692 1393
s 1690
= 1694 1393
s 1694
= 1696 1345
+ 1345 57
* 245 1572
+ 1699 1
= 1698 1700
s 1696
= 1702 1700
+ 1700 57
+ 1699 57
= 1704 1705
s 1702
= 1707 1705
+ 1705 57
* 245 1577
+ 1710 1
= 1709 1711
s 1707
= 1713 1711
+ 1711 57
+ 1710 57
= 1715 1716
s 1713
= 1718 1716
+ 1716 57
* 245 1583
+ 1721 1
= 1720 1722
s 1718
= 1724 1722
+ 1722 57
+ 1721 57
= 1726 1727
s 1724
= 1729 1727
+ 1727 57
* 245 1588
+ 1732 1
= 1731 1733
s 1729
= 1735 1733
+ 1733 57
+ 1732 57
= 1737 1738
s 1735
= 1740 1738
+ 1738 57
* 245 1593
+ 1743 1
= 1742 1744
s 1740
= 1746 1744
+ 1744 57
+ 1743 57
= 1748 1749
s 1746
= 1751 1749
+ 1749 57
+ 1468 1
= 1753 1754
s 1751
= 1756 1754
+ 1754 57
= 1758 1469
s 1756
= 1760 1469
s 1760
= 1762 1288
+ 1288 57
+ 1287 57
= 1764 1765
s 1762
= 1767 1765
+ 1765 57
* 245 1604
+ 1770 1
= 1769 1771
s 1767
= 1773 1771
+ 1771 57
+ 1770 57
= 1775 1776
s 1773
= 1778 1776
+ 1776 57
= 1780 1304
s 1778
= 1782 1304
+ 1304 57
+ 1303 57
= 1784 1785
s 1782
= 1787 1785
+ 1785 57
* 245 1613
+ 1790 1
= 1789 1791
s 1787
= 1793 1791
+ 1791 57
+ 1790 57
= 1795 1796
s 1793
= 1798 1796
+ 1796 57
* 245 1619
+ 1801 1
= 1800 1802
s 1798
= 1804 1802
+ 1802 57
+ 1801 57
= 1806 1807
s 1804
= 1809 1807
+ 1807 57
* 245 1624
+ 1812 1
= 1811 1813
s 1809
= 1815 1813
+ 1813 57
+ 1812 57
= 1817 1818
s 1815
= 1820 1818
+ 1818 57
* 245 1630
+ 1823 1
= 1822 1824
s 1820
= 1826 1824
+ 1824 57
+ 1823 57
= 1828 1829
s 1826
= 1831 1829
+ 1829 57
* 245 1635
+ 1834 1
= 1833 1835
s 1831
= 1837 1835
+ 1835 57
+ 1834 57
= 1839 1840
s 1837
= 1842 1840
+ 1840 57
* 245 1641
+ 1845 1
= 1844 1846
s 1842
= 1848 1846
+ 1846 57
+ 1845 57
= 1850 1851
s 1848
= 1853 1851
+ 1851 57
* 245 1646
+ 1856 1
= 1855 1857
s 1853
= 1859 1857
+ 1857 57
+ 1856 57
= 1861 1862
s 1859
= 1864 1862
+ 1862 57
* 245 1652
+ 1867 1
= 1866 1868
s 1864
= 1870 1868
+ 1868 57
+ 1867 57
= 1872 1873
s 1870
= 1875 1873
+ 1873 57
* 245 1657
+ 1878 1
= 1877 1879
s 1875
= 1881 1879
+ 1879 57
+ 1878 57
= 1883 1884
s 1881
= 1886 1884
+ 1884 57
* 245 1663
+ 1889 1
= 1888 1890
s 1886
= 1892 1890
+ 1890 57
+ 1889 57
= 1894 1895
s 1892
= 1897 1895
+ 1895 57
* 245 1668
+ 1900 1
= 1899 1901
s 1897
= 1903 1901
+ 1901 57
+ 1900 57
= 1905 1906
s 1903
= 1908 1906
+ 1906 57
* 245 1674
+ 1911 1
= 1910 1912
s 1908
= 1914 1912
+ 1912 57
+ 1911 57
= 1916 1917
s 1914
= 1919 1917
+ 1917 57
* 245 1679
+ 1922 1
= 1921 1923
s 1919
= 1925 1923
+ 1923 57
+ 1922 57
= 1927 1928
s 1925
= 1930 1928
+ 1928 57
* 245 1342
+ 1933 1
= 1932 1934
s 1930
= 1936 1934
+ 1934 57
+ 1933 57
= 1938 1939
s 1936
= 1941 1939
+ 1939 57
* 245 1688
+ 1944 1
= 1943 1945
s 1941
= 1947 1945
+ 1945 57
+ 1944 57
= 1949 1950
s 1947
= 1952 1950
+ 1950 57
= 1954 1400
s 1952
= 1956 1400
+ 1400 57
+ 1399 57
= 1958 1959
s 1956
= 1961 1959
+ 1959 57
= 1963 1351
s 1961
= 1965 1351
s 1965
= 1967 1406
+ 1406 57
* 245 1700
+ 1970 1
= 1969 1971
s 1967
= 1973 1971
+ 1971 57
+ 1970 57
= 1975 1976
s 1973
= 1978 1976
+ 1976 57
* 245 1705
+ 1981 1
= 1980 1982
s 1978
= 1984 1982
+ 1982 57
+ 1981 57
= 1986 1987
s 1984
= 1989 1987
+ 1987 57
* 245 1711
+ 1992 1
= 1991 1993
s 1989
= 1995 1993
+ 1993 57
+ 1992 57
= 1997 1998
s 1995
= 2000 1998
+ 1998 57
* 245 1716
+ 2003 1
= 2002 2004
s 2000
= 2006 2004
+ 2004 57
+ 2003 57
= 2008 2009
s 2006
= 2011 2009
+ 2009 57
* 245 1722
+ 2014 1
= 2013 2015
s 2011
= 2017 2015
+ 2015 57
+ 2014 57
= 2019 2020
s 2017
= 2022 2020
+ 2020 57
* 245 1727
+ 2025 1
= 2024 2026
s 2022
= 2028 2026
+ 2026 57
+ 2025 57
= 2030 2031
s 2028
= 2033 2031
+ 2031 57
* 245 1733
+ 2036 1
= 2035 2037
s 2033
= 2039 2037
+ 2037 57
+ 2036 57
= 2041 2042
s 2039
= 2044 2042
+ 2042 57
* 245 1738
+ 2047 1
= 2046 2048
s 2044
= 2050 2048
+ 2048 57
+ 2047 57
= 2052 2053
s 2050
= 2055 2053
+ 2053 57
* 245 1744
+ 2058 1
= 2057 2059
s 2055
= 2061 2059
+ 2059 57
+ 2058 57
= 2063 2064
s 2061
= 2066 2064
+ 2064 57
* 245 1749
+ 2069 1
= 2068 2070
s 2066
= 2072 2070
+ 2070 57
+ 2069 57
= 2074 2075
s 2072
= 2077 2075
+ 2075 57
* 245 1754
+ 2080 1
= 2079 2081
s 2077
= 2083 2081
+ 2081 57
+ 2080 57
= 2085 2086
s 2083
= 2088 2086
+ 2086 57
+ 1472 1
= 2090 2091
s 2088
= 2093 2091
+ 2091 57
= 2095 1473
s 2093
= 2097 1473
s 2097
= 2099 1292
* 1292 1191
= 2101 1296
* 1292 1200
= 2103 1509
* 1292 1222
= 2105 1513
* 1292 1266
= 2107 1517
* 1292 1284
= 2109 1521
* 1292 1288
= 2111 1525
* 1191 1191
= 2113 1200
* 1191 1200
= 2115 1222
* 1191 1222
= 2117 1266
* 1191 1266
= 2119 1284
* 1191 1284
= 2121 1288
* 1191 1288
= 2123 1292
* 1191 1292
= 2125 1296
* 1191 1296
= 2127 1509
* 1191 1509
= 2129 1513
* 1191 1513
= 2131 1517
* 1191 1517
= 2133 1521
* 1191 1521
= 2135 1525
* 1191 1525
= 2137 1529
* 245 1183
+ 1183 2139
* 1183 248
= 2140 2141
all 2142
* 245 334
+ 1268 2144
* 2145 174
+ 246 2146
* 2147 248
s 2148
+ 2149 0
* 1170 248
= 2150 2151
imp 2152 95
all 2153
imp 2154 95
* 245 435
+ 1268 2156
* 2157 235
+ 1172 2158
* 2159 8
s 2160
+ 2161 0
* 245 133
* 2163 8
= 2162 2164
imp 2165 95
all 2166
imp 2167 95
s 2159
+ 2169 0
= 2170 2163
imp 2171 95
all 2172
imp 2173 95
imp 2168 2174
* 245 441
+ 1268 2176
* 2177 257
+ 1170 2178
* 2179 8
s 2180
+ 2181 0
= 2182 75
imp 2183 95
all 2184
imp 2185 95
s 2179
+ 2187 0
= 2188 20
imp 2189 95
all 2190
imp 2191 95
imp 2186 2192
all 2193
+ 1268 2163
* 2195 9
+ 1183 2196
hyp
spec 243 2197 2198
spec 2194 1172 2199
spec 2175 248 2200
* 248 2146
+ 2202 252
s 2203
+ 2204 0
= 2205 2151
imp 2206 95
all 2207
imp 2208 95
= 2150 2204
imp 2210 95
all 2211
imp 2212 95
* 2159 248
s 2214
+ 2215 0
* 248 2158
* 248 20
* 245 2218
+ 2217 2219
s 2220
= 2216 2221
imp 2222 95
all 2223
imp 2224 95
+ 2221 0
= 2226 8
imp 2227 95
all 2228
imp 2229 95
= 2216 8
imp 2231 95
all 2232
imp 2233 95
imp 2230 2234
imp 2225 2235
* 1172 248
* 2179 248
s 2238
+ 2239 0
= 2240 20
imp 2241 95
all 2242
imp 2243 95
= 2240 8
imp 2245 95
all 2246
imp 2247 95
imp 114 2248
imp 2244 2249
all 2250
* 248 2196
* 245 250
+ 2252 2253
s 2254
* 2197 248
s 2256
spec 131 2257 2198
spec 2251 2255 2258
spec 2236 2237 2259
= 2257 2255
= 2149 0
imp 2262 2234
spec 116 2257 2198
spec 2263 2255 2264
= 2149 199
spec 255 0 2198
spec 254 2196 2267
refl 2257
law 2269
subst 2266 2256 2254 2268 2270
mp 2261 2265 2271
mp 2213 2260 2272
* 245 1170
+ 1170 2274
+ 2275 0
= 2276 2151
imp 2277 95
all 2278
imp 2279 95
= 2205 2275
imp 2281 95
all 2282
imp 2283 95
* 245 2163
+ 2163 2285
= 2226 2286
imp 2287 95
all 2288
imp 2289 95
+ 2286 0
= 2291 8
imp 2292 95
all 2293
imp 2294 95
imp 2295 2230
imp 2290 2296
* 248 2178
* 248 118
* 245 2299
+ 2298 2300
s 2301
+ 2302 0
= 2303 20
imp 2304 95
all 2305
imp 2306 95
= 2303 8
imp 2308 95
all 2309
imp 2310 95
imp 114 2311
imp 2307 2312
all 2313
* 245 1172
+ 1172 2315
spec 131 2255 2198
spec 2314 2316 2317
spec 2297 2237 2318
+ 252 0
= 2320 2274
imp 2321 95
all 2322
imp 2323 95
s 2202
+ 2325 0
= 2326 1170
imp 2327 95
all 2328
imp 2329 95
s 2217
+ 2331 0
= 2332 2163
imp 2333 95
all 2334
imp 2335 95
+ 2219 0
= 2337 8
imp 2338 95
all 2339
imp 2340 95
+ 2163 8
= 2226 2342
imp 2343 95
all 2344
imp 2345 95
imp 2341 2346
imp 2336 2347
s 2298
+ 2349 0
= 2350 2144
imp 2351 95
all 2352
imp 2353 95
+ 2298 20
s 2355
+ 2356 0
+ 2144 8
= 2357 2358
imp 2359 95
all 2360
imp 2361 95
imp 114 2362
imp 2354 2363
all 2364
* 245 497
+ 1268 2366
* 2367 335
* 248 2368
s 2369
+ 2370 0
= 2371 118
imp 2372 95
all 2373
imp 2374 95
+ 2369 20
s 2376
+ 2377 0
= 2378 141
imp 2379 95
all 2380
imp 2381 95
imp 114 2382
imp 2375 2383
all 2384
all 2385
spec 273 2252 2198
spec 2386 1172 2387
spec 2365 2253 2388
spec 2348 2315 2389
* 2099 1762
* 245 2391
* 133 133
* 2392 2393
+ 2394 0
= 2395 1170
imp 2396 95
all 2397
imp 2398 95
= 2326 2394
imp 2400 95
all 2401
imp 2402 95
* 334 334
* 2392 2404
= 2332 2405
imp 2406 95
all 2407
imp 2408 95
+ 2405 0
= 2410 8
imp 2411 95
all 2412
imp 2413 95
= 2332 8
imp 2415 95
all 2416
imp 2417 95
imp 2414 2418
imp 2409 2419
= 2350 20
imp 2421 95
all 2422
imp 2423 95
= 2350 8
imp 2425 95
all 2426
imp 2427 95
imp 114 2428
imp 2424 2429
all 2430
* 118 118
* 2392 2432
s 2252
spec 131 2434 2198
spec 2431 2433 2435
spec 2420 1172 2436
* 1268 1268
* 1273 2438
* 248 2439
* 2440 2393
s 2441
+ 2442 0
= 2443 2394
imp 2444 95
all 2445
imp 2446 95
= 2326 2442
imp 2448 95
all 2449
imp 2450 95
* 2440 2404
s 2452
= 2332 2453
imp 2454 95
all 2455
imp 2456 95
+ 2453 0
= 2458 8
imp 2459 95
all 2460
imp 2461 95
imp 2462 2418
imp 2457 2463
* 2440 2432
s 2465
spec 2431 2466 2435
spec 2464 2433 2467
+ 2202 0
= 2469 2441
imp 2470 95
all 2471
imp 2472 95
+ 2217 0
= 2474 8
imp 2475 95
all 2476
imp 2477 95
= 2332 9
imp 2479 95
all 2480
imp 2481 95
imp 2478 2482
spec 181 2252 2198
spec 2483 2465 2484
= 2469 2202
imp 2486 95
all 2487
imp 2488 95
= 2474 2217
imp 2490 95
all 2491
imp 2492 95
imp 2478 2478
imp 2493 2494
+ 2298 0
= 2496 20
imp 2497 95
all 2498
imp 2499 95
= 2496 8
imp 2501 95
all 2502
imp 2503 95
imp 114 2504
imp 2500 2505
all 2506
spec 131 2252 2198
spec 2507 2252 2508
spec 2495 2465 2509
= 2252 2252
= 2202 0
imp 2512 2478
spec 116 2252 2198
spec 2513 2252 2514
refl 2252
law 2516
mp 2511 2515 2517
mp 2489 2510 2518
* 1273 133
* 2438 133
* 2520 2521
* 248 2522
+ 2523 0
= 2524 2441
imp 2525 95
all 2526
imp 2527 95
= 2469 2523
imp 2529 95
all 2530
imp 2531 95
* 1273 334
* 2438 334
* 2533 2534
* 248 2535
= 2474 2536
imp 2537 95
all 2538
imp 2539 95
+ 2536 0
= 2541 8
imp 2542 95
all 2543
imp 2544 95
imp 2545 2478
imp 2540 2546
* 1273 118
* 2438 118
* 2548 2549
* 248 2550
spec 2507 2551 2508
spec 2547 2465 2552
+ 2146 0
= 2554 2522
imp 2555 95
all 2556
imp 2557 95
+ 248 0
= 2559 248
imp 2560 95
all 2561
imp 2562 95
+ 2158 0
= 2564 8
imp 2565 95
all 2566
imp 2567 95
= 2474 251
imp 2569 95
all 2570
imp 2571 95
imp 2568 2572
imp 2563 2573
+ 2218 0
= 2575 251
imp 2576 95
all 2577
imp 2578 95
imp 114 2579
imp 2563 2580
all 2581
= 2559 118
imp 2583 95
all 2584
imp 2585 95
= 2575 154
imp 2587 95
all 2588
imp 2589 95
imp 114 2590
imp 2586 2591
all 2592
all 2593
spec 163 248 2198
spec 2594 248 2595
spec 2582 2196 2596
spec 2574 2550 2597
spec 98 248 2198
mp 2563 2598 2599
= 175 2521
imp 2601 95
all 2602
imp 2603 95
+ 2145 0
= 2605 2520
imp 2606 95
all 2607
imp 2608 95
+ 2157 0
= 2610 2533
imp 2611 95
all 2612
imp 2613 95
= 236 8
imp 2615 95
all 2616
imp 2617 95
* 2533 8
= 2564 2619
imp 2620 95
all 2621
imp 2622 95
imp 2618 2623
imp 2614 2624
+ 2177 0
* 1273 435
= 2626 2627
imp 2628 95
all 2629
imp 2630 95
* 2177 20
+ 2632 0
* 2627 8
= 2633 2634
imp 2635 95
all 2636
imp 2637 95
imp 114 2638
imp 2631 2639
all 2640
+ 2367 0
= 2642 118
imp 2643 95
all 2644
imp 2645 95
* 2367 20
+ 2647 0
= 2648 154
imp 2649 95
all 2650
imp 2651 95
imp 114 2652
imp 2646 2653
all 2654
all 2655
spec 163 2195 2198
spec 2656 2548 2657
spec 2641 9 2658
spec 2625 2549 2659
= 2605 2145
imp 2661 95
all 2662
imp 2663 95
= 2610 2157
imp 2665 95
all 2666
imp 2667 95
= 2610 8
imp 2669 95
all 2670
imp 2671 95
imp 2672 2672
imp 2668 2673
= 2626 20
imp 2675 95
all 2676
imp 2677 95
= 2626 8
imp 2679 95
all 2680
imp 2681 95
imp 114 2682
imp 2678 2683
all 2684
spec 131 2195 2198
spec 2685 2195 2686
spec 2674 2548 2687
= 2195 2195
= 2145 0
imp 2690 2672
spec 116 2195 2198
spec 2691 2195 2692
refl 2195
law 2694
mp 2689 2693 2695
mp 2664 2688 2696
* 1268 133
+ 2698 133
+ 2699 0
= 2700 2520
imp 2701 95
all 2702
imp 2703 95
= 2605 2699
imp 2705 95
all 2706
imp 2707 95
* 1268 334
+ 2709 334
= 2610 2710
imp 2711 95
all 2712
imp 2713 95
+ 2710 0
= 2715 8
imp 2716 95
all 2717
imp 2718 95
imp 2719 2672
imp 2714 2720
* 1268 118
+ 2722 118
spec 2685 2723 2686
spec 2721 2548 2724
+ 2144 0
= 2726 133
imp 2727 95
all 2728
imp 2729 95
+ 1268 0
= 2731 2698
imp 2732 95
all 2733
imp 2734 95
= 2731 2709
imp 2736 95
all 2737
imp 2738 95
+ 2156 0
= 2740 8
imp 2741 95
all 2742
imp 2743 95
+ 2709 8
= 2610 2745
imp 2746 95
all 2747
imp 2748 95
imp 2744 2749
imp 2739 2750
* 1268 435
= 2731 2752
imp 2753 95
all 2754
imp 2755 95
+ 1268 20
+ 2757 0
+ 2752 8
= 2758 2759
imp 2760 95
all 2761
imp 2762 95
imp 114 2763
imp 2756 2764
all 2765
= 2731 118
imp 2767 95
all 2768
imp 2769 95
= 2758 141
imp 2771 95
all 2772
imp 2773 95
imp 114 2774
imp 2770 2775
all 2776
all 2777
spec 150 1268 2198
spec 2778 2722 2779
spec 2766 2163 2780
spec 2751 118 2781
* 1268 57
+ 2783 0
= 2784 2698
imp 2785 95
all 2786
imp 2787 95
= 2731 2783
imp 2789 95
all 2790
imp 2791 95
= 2784 8
imp 2793 95
all 2794
imp 2795 95
= 2731 8
imp 2797 95
all 2798
imp 2799 95
imp 2796 2800
imp 2792 2801
= 2731 20
imp 2803 95
all 2804
imp 2805 95
imp 114 2800
imp 2806 2807
all 2808
spec 131 1268 2198
spec 2809 2783 2810
spec 2802 2722 2811
= 1268 2783
= 1268 0
imp 2814 2800
spec 116 1268 2198
spec 2815 2783 2816
= 0 2783
spec 59 1268 2198
refl 2783
law 2820
subst 2818 2783 1268 2819 2821
mp 2813 2817 2822
mp 2792 2812 2823
+ 2698 0
= 2825 2698
imp 2826 95
all 2827
imp 2828 95
= 2784 2709
imp 2830 95
all 2831
imp 2832 95
+ 2709 0
= 2834 8
imp 2835 95
all 2836
imp 2837 95
imp 2838 2796
imp 2833 2839
= 2784 20
imp 2841 95
all 2842
imp 2843 95
imp 114 2796
imp 2844 2845
all 2846
spec 131 2783 2198
spec 2847 2722 2848
spec 2840 2722 2849
= 2731 1268
imp 2851 95
all 2852
imp 2853 95
* 1268 8
= 2784 2855
imp 2856 95
all 2857
imp 2858 95
imp 644 2859
imp 2854 2860
* 1268 20
+ 2862 0
= 2863 2855
imp 2864 95
all 2865
imp 2866 95
imp 114 2867
imp 2854 2868
all 2869
= 2863 154
imp 2871 95
all 2872
imp 2873 95
imp 114 2874
imp 2770 2875
all 2876
all 2877
spec 163 1268 2198
spec 2878 1268 2879
spec 2870 57 2880
spec 2861 118 2881
spec 98 1268 2198
mp 2854 2882 2883
mp 720 2884 2198
mp 2788 2850 2885
= 2722 2722
= 2698 0
imp 2888 2838
spec 116 2722 2198
spec 2889 2722 2890
refl 2722
law 2892
mp 2887 2891 2893
mp 2829 2886 2894
mp 2788 2824 2895
mp 2735 2782 2896
= 175 986
imp 2898 95
all 2899
imp 2900 95
* 8 245
s 2902
+ 2903 0
= 2904 447
imp 2905 95
all 2906
imp 2907 95
+ 452 2902
= 133 2909
imp 2910 95
all 2911
imp 2912 95
imp 2913 95
imp 2908 2914
imp 2915 95
imp 322 2916
imp 2901 2917
all 2918
all 2919
+ 436 0
s 441
* 2922 8
s 2923
= 2921 2924
imp 2925 95
all 2926
imp 2927 95
* 0 2924
+ 2929 435
= 20 2930
imp 2931 95
all 2932
imp 2933 95
imp 2934 95
imp 2928 2935
imp 2936 95
imp 2937 95
imp 2920 2938
imp 2939 95
imp 2940 95
imp 434 2941
imp 2942 95
imp 2943 95
all 2944
imp 2945 95
imp 2946 95
all 2947
imp 2948 95
v n10
= 175 2950
imp 2951 95
all 2952
imp 2953 95
imp 2954 2917
all 2955
all 2956
s 497
* 2958 8
s 2959
= 236 2960
imp 2961 95
all 2962
imp 2963 95
* 0 2960
+ 2965 118
= 20 2966
imp 2967 95
all 2968
imp 2969 95
imp 2970 95
imp 2964 2971
imp 2972 95
imp 2973 95
imp 2957 2974
imp 2975 95
imp 2976 95
imp 434 2977
imp 2978 95
imp 2979 95
all 2980
imp 2981 95
imp 2982 95
all 2983
imp 2984 95
imp 2985 2744
imp 947 2917
all 2987
all 2988
imp 2989 1024
imp 2990 95
imp 2991 95
imp 434 2992
imp 2993 95
imp 2994 95
all 2995
imp 2996 95
imp 2997 95
all 2998
imp 2999 95
= 1173 8
imp 3001 95
all 3002
imp 3003 95
imp 3000 3004
all 3005
= 245 57
imp 3007 95
spec 1142 245 2198
= 57 245
= 419 245
imp 3011 95
all 3012
imp 3013 95
= 419 8
imp 3015 95
all 3016
imp 3017 95
= 57 0
imp 3019 95
imp 3018 3020
spec 195 57 2198
spec 3021 245 3022
+ 245 1
= 3024 245
spec 3012 1 2198
= 3024 0
= 0 245
= 0 1189
= 1189 0
+ 57 1
s 3031
= 3032 199
add0 57
law 3034
refl 3032
law 3036
subst 3033 3031 57 3035 3037
addS 57 1
law 3039
subst 3030 3032 245 3038 3040
refl 1189
law 3042
subst 3029 1189 245 3041 3043
refl 245
law 3045
subst 3028 245 1189 3044 3046
+ 1189 1
add0 1189
law 3049
= 3024 2
refl 3024
law 3052
subst 3051 245 1189 3044 3053
subst 3027 3048 1189 3050 3054
subst 3027 1189 245 3047 3055
mp 3025 3026 3056
intro 3057
mp 3014 3023 3058
subst 3028 245 57 2198 3046
mp 3010 3059 3060
intro 3061
mp 3008 3009 3062
spec 3006 133 3063
spec 2986 118 3064
mp 2949 3065 2198
mp 2730 2897 3066
mp 2708 2725 3067
= 2723 2548
= 2699 0
imp 3070 2719
spec 116 2723 2198
spec 3071 2548 3072
= 0 2520
* 1273 0
* 1268 0
+ 3076 0
= 3075 3077
spec 68 1268 2198
spec 3078 118 3079
refl 2548
law 3081
subst 3074 2548 2723 3080 3082
mp 3069 3073 3083
mp 2704 3068 3084
mp 2609 2697 3085
mp 2609 2660 3086
mp 2604 3087 2198
mp 2558 2600 3088
mp 2532 2553 3089
= 2551 2465
= 2523 0
imp 3092 2545
spec 116 2551 2198
spec 3093 2465 3094
* 2438 0
* 3075 3096
* 248 3097
* 2440 1147
= 3098 3099
* 3075 65
* 248 3101
* 1273 8
* 248 3103
* 3104 1147
= 3102 3105
all 3106
* 248 1144
* 248 75
* 3109 1147
= 3108 3110
all 3111
all 3112
spec 1152 248 2198
spec 3113 1273 3114
spec 3107 2438 3115
spec 3100 118 3116
mp 3091 3095 3117
mp 2528 3090 3118
mp 2473 2519 3119
mp 2473 2485 3120
mp 2451 2468 3121
+ 2393 0
= 3123 2393
imp 3124 95
all 3125
imp 3126 95
= 275 2393
imp 3128 95
all 3129
imp 3130 95
s 2440
+ 3132 0
= 3133 2392
imp 3134 95
all 3135
imp 3136 95
= 275 2404
imp 3138 95
all 3139
imp 3140 95
+ 2404 0
= 3142 8
imp 3143 95
all 3144
imp 3145 95
* 2392 8
= 2458 3147
imp 3148 95
all 3149
imp 3150 95
imp 3146 3151
imp 3141 3152
imp 3137 3153
* 2440 20
s 3155
+ 3156 0
= 3157 3147
imp 3158 95
all 3159
imp 3160 95
imp 114 3161
imp 640 3162
imp 3137 3163
all 3164
= 3133 118
imp 3166 95
all 3167
imp 3168 95
= 3157 154
imp 3170 95
all 3171
imp 3172 95
imp 114 3173
imp 640 3174
imp 3169 3175
all 3176
all 3177
spec 1165 2440 2198
spec 3178 2392 3179
spec 3165 2432 3180
spec 3154 2432 3181
+ 3132 1459
= 3183 2392
spec 3135 1459 2198
= 3183 0
= 0 2392
= 2392 0
* 1191 2391
* 1191 0
= 3189 3190
= 2391 0
* 1292 1762
* 1292 0
= 3193 3194
refl 3193
law 3196
subst 3195 1762 1288 2198 3197
* 0 1762
= 2391 3199
refl 2391
law 3201
subst 3200 2099 1292 2198 3202
subst 3192 3193 2111 3198 3203
subst 3192 2111 1525 2198 3204
refl 3189
law 3206
subst 3191 2391 1525 3205 3207
* 0 2391
= 2392 3209
refl 2392
law 3211
subst 3210 245 1191 2198 3212
subst 3188 3189 2137 3208 3213
subst 3188 2137 1529 2198 3214
subst 3187 2392 1529 3215 3212
+ 1382 0
= 1527 3217
= 1459 0
+ 1454 0
= 1458 3220
refl 57
law 3222
refl 1458
law 3224
subst 3221 57 57 3223 3225
= 1459 1167
= 1453 0
= 1456 3190
= 1448 0
+ 1443 0
= 1447 3231
refl 1447
law 3233
subst 3232 57 57 3223 3234
= 1448 1167
= 1442 0
= 1445 3190
= 1437 0
+ 1432 0
= 1436 3240
refl 1436
law 3242
subst 3241 57 57 3223 3243
= 1437 1167
= 1431 0
= 1434 3190
= 1426 0
+ 1421 0
= 1425 3249
refl 1425
law 3251
subst 3250 57 57 3223 3252
= 1426 1167
= 1420 0
= 1423 3190
= 1415 0
+ 1410 0
= 1414 3258
refl 1414
law 3260
subst 3259 57 57 3223 3261
= 1415 1167
= 1409 0
= 1412 3190
= 1406 0
+ 1351 0
= 1405 3267
refl 1405
law 3269
subst 3268 57 57 3223 3270
= 1406 1167
= 1350 0
= 1403 3190
= 1345 0
+ 1393 0
= 1397 3276
refl 1397
law 3278
subst 3277 57 57 3223 3279
= 1345 1167
= 1344 0
= 1395 3190
= 1339 0
+ 1336 0
= 1338 3285
refl 1338
law 3287
subst 3286 57 57 3223 3288
= 1339 1167
= 1335 0
= 1390 3190
= 1244 0
+ 1244 1
spec 3 1244 2198
+ 1244 0
= 3294 3296
refl 1
law 3298
refl 3294
law 3300
subst 3297 1 1 3299 3301
= 1244 2
= 1243 0
= 1388 3190
= 1211 0
+ 1211 1
spec 3 1211 2198
+ 1211 0
= 3307 3309
refl 3307
law 3311
subst 3310 1 1 3299 3312
= 1211 2
= 1210 0
= 1386 3190
= 1195 0
+ 1191 0
= 1194 3318
refl 1194
law 3320
subst 3319 57 57 3223 3321
= 1195 1167
= 1190 0
* 1191 57
spec 59 1191 2198
= 3325 3190
refl 3325
law 3328
subst 3327 57 57 3223 3329
= 1190 58
refl 1190
law 3332
subst 3331 245 1191 2198 3333
subst 3324 3325 3325 3330 3334
subst 3324 3325 1191 3326 3335
refl 1195
law 3337
subst 3323 1190 1191 3336 3338
subst 3317 1194 1194 3322 3339
subst 3317 1194 1195 2198 3340
refl 1386
law 3342
subst 3316 1195 1195 3341 3343
* 0 1195
= 1210 3345
refl 1210
law 3347
subst 3346 245 1191 2198 3348
subst 3315 1386 1386 3344 3349
subst 3315 1386 1211 2198 3350
refl 1211
law 3352
subst 3314 1210 1211 3351 3353
subst 3306 3307 3307 3313 3354
subst 3306 3307 1211 3308 3355
refl 1388
law 3357
subst 3305 1211 1211 3356 3358
* 0 1211
= 1243 3360
refl 1243
law 3362
subst 3361 245 1191 2198 3363
subst 3304 1388 1388 3359 3364
subst 3304 1388 1244 2198 3365
refl 1244
law 3367
subst 3303 1243 1244 3366 3368
subst 3293 3294 3294 3302 3369
subst 3293 3294 1244 3295 3370
refl 1390
law 3372
subst 3292 1244 1244 3371 3373
* 0 1244
= 1335 3375
refl 1335
law 3377
subst 3376 245 1191 2198 3378
subst 3291 1390 1390 3374 3379
subst 3291 1390 1336 2198 3380
refl 1339
law 3382
subst 3290 1335 1336 3381 3383
subst 3284 1338 1338 3289 3384
subst 3284 1338 1339 2198 3385
refl 1395
law 3387
subst 3283 1339 1339 3386 3388
* 0 1339
= 1344 3390
refl 1344
law 3392
subst 3391 245 1191 2198 3393
subst 3282 1395 1395 3389 3394
subst 3282 1395 1393 2198 3395
refl 1345
law 3397
subst 3281 1344 1393 3396 3398
subst 3275 1397 1397 3280 3399
subst 3275 1397 1345 2198 3400
refl 1403
law 3402
subst 3274 1345 1345 3401 3403
* 0 1345
= 1350 3405
refl 1350
law 3407
subst 3406 245 1191 2198 3408
subst 3273 1403 1403 3404 3409
subst 3273 1403 1351 2198 3410
refl 1406
law 3412
subst 3272 1350 1351 3411 3413
subst 3266 1405 1405 3271 3414
subst 3266 1405 1406 2198 3415
refl 1412
law 3417
subst 3265 1406 1406 3416 3418
* 0 1406
= 1409 3420
refl 1409
law 3422
subst 3421 245 1191 2198 3423
subst 3264 1412 1412 3419 3424
subst 3264 1412 1410 2198 3425
refl 1415
law 3427
subst 3263 1409 1410 3426 3428
subst 3257 1414 1414 3262 3429
subst 3257 1414 1415 2198 3430
refl 1423
law 3432
subst 3256 1415 1415 3431 3433
* 0 1415
= 1420 3435
refl 1420
law 3437
subst 3436 245 1191 2198 3438
subst 3255 1423 1423 3434 3439
subst 3255 1423 1421 2198 3440
refl 1426
law 3442
subst 3254 1420 1421 3441 3443
subst 3248 1425 1425 3253 3444
subst 3248 1425 1426 2198 3445
refl 1434
law 3447
subst 3247 1426 1426 3446 3448
* 0 1426
= 1431 3450
refl 1431
law 3452
subst 3451 245 1191 2198 3453
subst 3246 1434 1434 3449 3454
subst 3246 1434 1432 2198 3455
refl 1437
law 3457
subst 3245 1431 1432 3456 3458
subst 3239 1436 1436 3244 3459
subst 3239 1436 1437 2198 3460
refl 1445
law 3462
subst 3238 1437 1437 3461 3463
* 0 1437
= 1442 3465
refl 1442
law 3467
subst 3466 245 1191 2198 3468
subst 3237 1445 1445 3464 3469
subst 3237 1445 1443 2198 3470
refl 1448
law 3472
subst 3236 1442 1443 3471 3473
subst 3230 1447 1447 3235 3474
subst 3230 1447 1448 2198 3475
refl 1456
law 3477
subst 3229 1448 1448 3476 3478
* 0 1448
= 1453 3480
refl 1453
law 3482
subst 3481 245 1191 2198 3483
subst 3228 1456 1456 3479 3484
subst 3228 1456 1454 2198 3485
refl 1459
law 3487
subst 3227 1453 1454 3486 3488
subst 3219 1458 1458 3226 3489
subst 3219 1458 1459 2198 3490
refl 1527
law 3492
subst 3218 1459 1459 3491 3493
+ 0 1459
= 3183 3495
= 3132 0
s 1379
= 3498 0
spec 1168 1379 2198
subst 3499 1381 1382 2198 3500
= 3132 199
= 2440 0
* 1195 2439
* 1195 0
= 3504 3505
= 2439 0
* 1271 2438
* 1271 0
= 3508 3509
= 2438 0
* 1266 1268
* 1266 0
= 3512 3513
refl 3512
law 3515
subst 3514 1268 1266 2198 3516
* 0 1268
= 2438 3518
refl 2438
law 3520
subst 3519 1268 1266 2198 3521
subst 3511 3512 1294 3517 3522
subst 3511 1294 1296 2198 3523
refl 3508
law 3525
subst 3510 2438 1296 3524 3526
* 0 2438
= 2439 3528
refl 2439
law 3530
subst 3529 1273 1271 2198 3531
subst 3507 3508 1326 3527 3532
subst 3507 1326 1328 2198 3533
refl 3504
law 3535
subst 3506 2439 1328 3534 3536
* 0 2439
= 2440 3538
refl 2440
law 3540
subst 3539 248 1195 2198 3541
subst 3503 3504 1377 3537 3542
subst 3503 1377 1379 2198 3543
refl 3132
law 3545
subst 3502 2440 1379 3544 3546
subst 3497 3498 1382 3501 3547
refl 3183
law 3549
subst 3496 3132 1382 3548 3550
subst 3186 1527 1527 3494 3551
subst 3186 1527 1529 2198 3552
subst 3186 1529 2392 3216 3553
mp 3184 3185 3554
intro 3555
mp 3137 3182 3556
= 275 334
imp 3558 95
all 3559
imp 3560 95
* 334 8
= 275 3562
imp 3563 95
all 3564
imp 3565 95
imp 644 3566
imp 3561 3567
spec 651 118 2198
spec 3568 118 3569
mp 720 3570 2198
mp 720 3571 2198
mp 3131 3557 3572
spec 98 2432 2198
mp 3127 3573 3574
mp 2447 3122 3575
mp 2403 2437 3576
* 2391 2393
* 245 3578
+ 3579 0
= 3580 1170
imp 3581 95
all 3582
imp 3583 95
= 2395 3579
imp 3585 95
all 3586
imp 3587 95
* 2391 2404
* 245 3589
= 2410 3590
imp 3591 95
all 3592
imp 3593 95
+ 3590 0
= 3595 8
imp 3596 95
all 3597
imp 3598 95
imp 3599 2414
imp 3594 3600
* 435 435
* 2392 3602
+ 3603 0
= 3604 20
imp 3605 95
all 3606
imp 3607 95
= 3604 8
imp 3609 95
all 3610
imp 3611 95
imp 114 3612
imp 3608 3613
all 3614
* 2391 2432
* 245 3616
spec 131 2433 2198
spec 3615 3617 3618
spec 3601 1172 3619
= 2433 3617
= 2394 0
imp 3622 2414
spec 116 2433 2198
spec 3623 3617 3624
* 2392 0
* 2391 0
* 245 3627
= 3626 3628
* 246 0
* 245 65
= 3630 3631
all 3632
spec 92 245 2198
spec 3633 2391 3634
spec 3629 2432 3635
mp 3621 3625 3636
mp 3588 3620 3637
+ 1170 0
= 3639 1170
imp 3640 95
all 3641
imp 3642 95
= 3595 2163
imp 3644 95
all 3645
imp 3646 95
+ 2163 0
= 3648 8
imp 3649 95
all 3650
imp 3651 95
imp 3652 3599
imp 3647 3653
* 2391 3602
* 245 3655
+ 3656 0
= 3657 20
imp 3658 95
all 3659
imp 3660 95
= 3657 8
imp 3662 95
all 3663
imp 3664 95
imp 114 3665
imp 3661 3666
all 3667
spec 131 3617 2198
spec 3668 1172 3669
spec 3654 1172 3670
+ 3578 0
= 3672 118
imp 3673 95
all 3674
imp 3675 95
+ 3589 0
= 3677 8
imp 3678 95
all 3679
imp 3680 95
= 3595 246
imp 3682 95
all 3683
imp 3684 95
imp 3681 3685
imp 3014 3686
= 1173 246
imp 3688 95
all 3689
imp 3690 95
imp 114 3691
imp 3014 3692
all 3693
= 419 118
imp 3695 95
all 3696
imp 3697 95
= 1173 154
imp 3699 95
all 3700
imp 3701 95
imp 114 3702
imp 3698 3703
all 3704
all 3705
spec 163 245 2198
spec 3706 245 3707
spec 3694 3616 3708
spec 3687 20 3709
spec 98 245 2198
mp 3014 3710 3711
mp 3676 3712 2198
mp 3584 3671 3713
= 1172 1172
= 1170 0
imp 3716 3652
spec 116 1172 2198
spec 3717 1172 3718
refl 1172
law 3720
mp 3715 3719 3721
mp 3643 3714 3722
mp 3584 3638 3723
mp 2399 3577 3724
mp 2330 2390 3725
+ 251 0
= 3727 1170
imp 3728 95
all 3729
imp 3730 95
= 2575 8
imp 3732 95
all 3733
imp 3734 95
= 2337 246
imp 3736 95
all 3737
imp 3738 95
imp 3735 3739
imp 3014 3740
spec 3694 250 3708
spec 3741 1172 3742
mp 3014 3743 3711
mp 3731 3744 2198
mp 2324 3726 3745
mp 2284 2319 3746
= 2316 2237
= 2275 0
imp 3749 2295
spec 116 2316 2198
spec 3750 2237 3751
spec 2142 20 2198
mp 3748 3752 3753
mp 2280 3747 3754
mp 2209 2273 3755
mp 2155 2201 3756
intro 3757
intro 3758
intro 3759
intro 3760
intro 3761
gen 3762
gen 3763
gen 3764
gen 3765
gen 3766
intro 3767
* 245 246
+ 246 3769
= 3770 0
+ 0 0
+ 0 3772
+ 0 3773
+ 0 3774
+ 0 3775
* 246 248
= 0 3777
= 3777 0
+ 57 1189
* 3772 3780
+ 8 8
* 3782 3780
= 3783 0
+ 3773 3773
+ 8 3782
+ 3786 3786
= 3787 0
+ 3772 3773
+ 0 3789
+ 3782 3786
+ 8 3791
= 3792 11
+ 3782 0
+ 8 11
= 3794 3795
spec 26 0 2198
spec 25 0 3797
spec 3796 3773 3798
refl 3790
law 3800
subst 3793 3789 3775 3799 3801
+ 3786 0
+ 8 3794
= 3803 3804
spec 25 3772 3797
spec 3805 3773 3806
subst 3788 3790 3776 3802 3807
* 0 3780
+ 3809 3809
* 8 3780
+ 3811 3811
= 3812 0
+ 3773 3809
+ 3786 3811
= 3815 3803
= 3811 0
* 0 1189
+ 58 3818
* 8 57
* 8 1189
+ 3820 3821
= 3822 0
+ 0 3818
+ 8 3821
= 3825 11
= 3821 0
+ 58 58
+ 3820 3820
= 3829 0
+ 0 58
+ 8 3820
= 3832 11
spec 59 0 2198
refl 3831
law 3835
subst 3833 58 0 3834 3836
+ 0 3820
= 3829 3838
refl 3828
law 3840
subst 3839 58 0 3834 3841
subst 3830 3831 3772 3837 3842
* 8 275
+ 3820 65
= 3844 3845
spec 80 0 2198
spec 79 57 3847
spec 3846 57 3848
subst 3827 3828 3772 3843 3849
refl 3824
law 3851
subst 3826 3818 3772 3850 3852
+ 0 3821
= 3822 3854
refl 3819
law 3856
subst 3855 58 0 3834 3857
subst 3823 3824 3773 3853 3858
spec 3846 1189 3848
subst 3817 3819 3773 3859 3860
refl 3814
law 3862
subst 3816 3809 3773 3861 3863
+ 0 3811
= 3812 3865
refl 3810
law 3867
subst 3866 3809 3773 3861 3868
subst 3813 3814 3785 3864 3869
* 3782 0
+ 65 65
= 3871 3872
spec 86 0 2198
spec 85 0 3874
spec 3873 3780 3875
subst 3784 3810 3785 3870 3876
subst 3784 3785 3776 3808 3877
* 3772 248
* 3782 248
= 3880 3871
= 248 0
+ 1189 57
+ 1189 0
+ 57 275
= 3884 3885
+ 57 8
+ 3887 0
+ 57 11
= 3888 3889
all 3890
spec 26 57 2198
spec 3891 57 3892
spec 3886 57 3893
s 1189
= 0 3883
= 3883 0
s 3048
= 3898 199
refl 3898
law 3900
subst 3899 3048 1189 3050 3901
addS 1189 1
law 3903
subst 3897 3898 3895 3902 3904
refl 3883
law 3906
subst 3896 3883 3895 3905 3907
= 248 199
refl 248
law 3910
subst 3909 245 1189 3044 3911
subst 3882 3895 3883 3908 3912
subst 3882 3883 3780 3894 3913
refl 3879
law 3915
subst 3881 248 3780 3914 3916
* 0 248
= 3777 3918
= 246 0
* 1189 0
* 1189 8
= 3922 0
+ 61 61
+ 420 420
= 3925 0
+ 0 61
+ 8 420
= 3928 11
spec 62 0 2198
refl 3927
law 3931
subst 3929 61 0 3930 3932
+ 0 420
= 3925 3934
refl 3924
law 3936
subst 3935 61 0 3930 3937
subst 3926 3927 3772 3933 3938
= 3921 3924
* 3887 0
+ 61 65
= 3941 3942
all 3943
spec 86 57 2198
spec 3944 57 3945
spec 3940 0 3946
subst 3923 3924 3772 3939 3947
= 246 70
refl 1183
law 3950
subst 3949 245 1189 3044 3951
subst 3920 3921 3772 3948 3952
refl 2141
law 3954
subst 3919 1183 3772 3953 3955
subst 3779 3879 3781 3917 3956
subst 3779 3781 3776 3878 3957
subst 3778 2141 3776 3958 3955
+ 3772 3774
spec 3796 3774 3798
+ 3772 2139
+ 3782 3769
= 3963 3794
= 3769 0
* 1189 3772
* 1189 3782
= 3967 0
+ 3772 3772
spec 3796 3772 3798
* 57 3772
+ 3971 3971
* 57 3782
+ 3973 3973
= 3974 0
+ 3772 3971
+ 3782 3973
= 3977 3794
= 3973 0
* 57 11
+ 420 61
= 3980 3981
all 3982
spec 80 57 2198
spec 3983 0 3984
spec 3982 0 3985
subst 3979 3924 3772 3939 3986
refl 3976
law 3988
subst 3978 3971 3772 3987 3989
+ 0 3973
= 3974 3991
refl 3972
law 3993
subst 3992 3971 3772 3987 3994
subst 3975 3976 3969 3990 3995
spec 3940 3772 3946
subst 3968 3972 3969 3996 3997
subst 3968 3969 3774 3970 3998
* 1189 1183
* 1189 246
= 4001 3921
refl 4000
law 4003
subst 4002 1183 3772 3953 4004
* 0 246
= 3769 4006
refl 2139
law 4008
subst 4007 245 1189 3044 4009
subst 3965 4000 3966 4005 4010
subst 3965 3966 3774 3999 4011
refl 3962
law 4013
subst 3964 2139 3774 4012 4014
+ 0 3769
= 3770 4016
refl 2140
law 4018
subst 4017 1183 3772 3953 4019
subst 3771 3962 3960 4015 4020
subst 3771 3960 3776 3961 4021
subst 3771 3776 2141 3959 4022
gen 4023
mp 2143 3768 4024
intro 4025
= 2137 0
* 245 2135
* 1191 1
+ 4028 4029
= 4030 0
= 1529 0
+ 1529 1
spec 3 1529 2198
+ 1529 0
= 4033 4035
refl 4033
law 4037
subst 4036 1 1 3299 4038
= 1529 2
= 0 1529
spec 3 1528 2198
refl 1529
law 4043
subst 4041 1529 1528 4042 4044
subst 4040 1528 1529 4045 4044
subst 4032 4033 4033 4039 4046
subst 4032 4033 1529 4034 4047
+ 1528 4029
+ 1528 0
= 4049 4050
spec 52 1191 2198
refl 4049
law 4053
subst 4051 4029 1 4052 4054
+ 0 4029
= 4030 4056
= 4028 1183
refl 4028
law 4059
subst 4058 2135 1525 2198 4060
refl 4030
law 4062
subst 4057 4028 1528 4061 4063
subst 4031 4049 1529 4055 4064
subst 4031 1529 1529 4048 4065
+ 1524 0
* 1191 4067
+ 4028 3190
= 4068 4069
* 1191 247
* 1191 8
* 245 4072
+ 4073 3190
= 4071 4074
all 4075
spec 1280 1191 2198
spec 4076 1521 4077
spec 4070 1 4078
subst 4027 4030 1529 4066 4079
= 2137 3190
refl 1525
law 4082
refl 2137
law 4084
subst 4081 1525 1525 4083 4085
subst 4027 2137 1529 4080 4086
mp 2138 4026 4087
intro 4088
= 2135 0
* 245 2133
+ 4091 4029
= 4092 0
= 1525 0
+ 1525 1
spec 3 1525 2198
+ 1525 0
= 4095 4097
refl 4095
law 4099
subst 4098 1 1 3299 4100
= 1525 2
= 0 1525
spec 3 1524 2198
subst 4103 1525 1524 4104 4083
subst 4102 1524 1525 4105 4083
subst 4094 4095 4095 4101 4106
subst 4094 4095 1525 4096 4107
+ 1524 4029
= 4109 4067
refl 4109
law 4111
subst 4110 4029 1 4052 4112
= 4092 4056
= 4091 1183
refl 4091
law 4116
subst 4115 2133 1521 2198 4117
refl 4092
law 4119
subst 4114 4091 1524 4118 4120
subst 4093 4109 1525 4113 4121
subst 4093 1525 1525 4108 4122
+ 1520 0
* 1191 4124
+ 4091 3190
= 4125 4126
spec 4076 1517 4077
spec 4127 1 4128
subst 4090 4092 1525 4123 4129
= 2135 3190
refl 1521
law 4132
refl 2135
law 4134
subst 4131 1521 1521 4133 4135
subst 4090 2135 1525 4130 4136
mp 2136 4089 4137
intro 4138
= 2133 0
* 245 2131
+ 4141 4029
= 4142 0
= 1521 0
+ 1521 1
spec 3 1521 2198
+ 1521 0
= 4145 4147
refl 4145
law 4149
subst 4148 1 1 3299 4150
= 1521 2
= 0 1521
spec 3 1520 2198
subst 4153 1521 1520 4154 4133
subst 4152 1520 1521 4155 4133
subst 4144 4145 4145 4151 4156
subst 4144 4145 1521 4146 4157
+ 1520 4029
= 4159 4124
refl 4159
law 4161
subst 4160 4029 1 4052 4162
= 4142 4056
= 4141 1183
refl 4141
law 4166
subst 4165 2131 1517 2198 4167
refl 4142
law 4169
subst 4164 4141 1520 4168 4170
subst 4143 4159 1521 4163 4171
subst 4143 1521 1521 4158 4172
+ 1516 0
* 1191 4174
+ 4141 3190
= 4175 4176
spec 4076 1513 4077
spec 4177 1 4178
subst 4140 4142 1521 4173 4179
= 2133 3190
refl 1517
law 4182
refl 2133
law 4184
subst 4181 1517 1517 4183 4185
subst 4140 2133 1521 4180 4186
mp 2134 4139 4187
intro 4188
= 2131 0
* 245 2129
+ 4191 4029
= 4192 0
= 1517 0
+ 1517 1
spec 3 1517 2198
+ 1517 0
= 4195 4197
refl 4195
law 4199
subst 4198 1 1 3299 4200
= 1517 2
= 0 1517
spec 3 1516 2198
subst 4203 1517 1516 4204 4183
subst 4202 1516 1517 4205 4183
subst 4194 4195 4195 4201 4206
subst 4194 4195 1517 4196 4207
+ 1516 4029
= 4209 4174
refl 4209
law 4211
subst 4210 4029 1 4052 4212
= 4192 4056
= 4191 1183
refl 4191
law 4216
subst 4215 2129 1513 2198 4217
refl 4192
law 4219
subst 4214 4191 1516 4218 4220
subst 4193 4209 1517 4213 4221
subst 4193 1517 1517 4208 4222
+ 1512 0
* 1191 4224
+ 4191 3190
= 4225 4226
spec 4076 1509 4077
spec 4227 1 4228
subst 4190 4192 1517 4223 4229
= 2131 3190
refl 1513
law 4232
refl 2131
law 4234
subst 4231 1513 1513 4233 4235
subst 4190 2131 1517 4230 4236
mp 2132 4189 4237
intro 4238
= 2129 0
* 245 2127
+ 4241 4029
= 4242 0
= 1513 0
+ 1513 1
spec 3 1513 2198
+ 1513 0
= 4245 4247
refl 4245
law 4249
subst 4248 1 1 3299 4250
= 1513 2
= 0 1513
spec 3 1512 2198
subst 4253 1513 1512 4254 4233
subst 4252 1512 1513 4255 4233
subst 4244 4245 4245 4251 4256
subst 4244 4245 1513 4246 4257
+ 1512 4029
= 4259 4224
refl 4259
law 4261
subst 4260 4029 1 4052 4262
= 4242 4056
= 4241 1183
refl 4241
law 4266
subst 4265 2127 1509 2198 4267
refl 4242
law 4269
subst 4264 4241 1512 4268 4270
subst 4243 4259 1513 4263 4271
subst 4243 1513 1513 4258 4272
+ 1508 0
* 1191 4274
+ 4241 3190
= 4275 4276
spec 4076 1296 4077
spec 4277 1 4278
subst 4240 4242 1513 4273 4279
= 2129 3190
refl 1509
law 4282
refl 2129
law 4284
subst 4281 1509 1509 4283 4285
subst 4240 2129 1513 4280 4286
mp 2130 4239 4287
intro 4288
= 2127 0
* 245 2125
+ 4291 4029
= 4292 0
= 1509 0
+ 1509 1
spec 3 1509 2198
+ 1509 0
= 4295 4297
refl 4295
law 4299
subst 4298 1 1 3299 4300
= 1509 2
= 0 1509
spec 3 1508 2198
subst 4303 1509 1508 4304 4283
subst 4302 1508 1509 4305 4283
subst 4294 4295 4295 4301 4306
subst 4294 4295 1509 4296 4307
+ 1508 4029
= 4309 4274
refl 4309
law 4311
subst 4310 4029 1 4052 4312
= 4292 4056
= 4291 1183
refl 4291
law 4316
subst 4315 2125 1296 2198 4317
refl 4292
law 4319
subst 4314 4291 1508 4318 4320
subst 4293 4309 1509 4313 4321
subst 4293 1509 1509 4308 4322
+ 1295 0
* 1191 4324
+ 4291 3190
= 4325 4326
spec 4076 1292 4077
spec 4327 1 4328
subst 4290 4292 1509 4323 4329
= 2127 3190
refl 1296
law 4332
refl 2127
law 4334
subst 4331 1296 1296 4333 4335
subst 4290 2127 1509 4330 4336
mp 2128 4289 4337
intro 4338
= 2125 0
* 245 2123
+ 4341 4029
= 4342 0
= 1296 0
+ 1296 1
spec 3 1296 2198
+ 1296 0
= 4345 4347
refl 4345
law 4349
subst 4348 1 1 3299 4350
= 1296 2
= 0 1296
spec 3 1295 2198
subst 4353 1296 1295 4354 4333
subst 4352 1295 1296 4355 4333
subst 4344 4345 4345 4351 4356
subst 4344 4345 1296 4346 4357
+ 1295 4029
= 4359 4324
refl 4359
law 4361
subst 4360 4029 1 4052 4362
= 4342 4056
= 4341 1183
refl 4341
law 4366
subst 4365 2123 1292 2198 4367
refl 4342
law 4369
subst 4364 4341 1295 4368 4370
subst 4343 4359 1296 4363 4371
subst 4343 1296 1296 4358 4372
+ 1291 0
* 1191 4374
+ 4341 3190
= 4375 4376
spec 4076 1288 4077
spec 4377 1 4378
subst 4340 4342 1296 4373 4379
= 2125 3190
refl 1292
law 4382
refl 2125
law 4384
subst 4381 1292 1292 4383 4385
subst 4340 2125 1296 4380 4386
mp 2126 4339 4387
intro 4388
= 2123 0
* 245 2121
+ 4391 4029
= 4392 0
= 1292 0
+ 1292 1
spec 3 1292 2198
+ 1292 0
= 4395 4397
refl 4395
law 4399
subst 4398 1 1 3299 4400
= 1292 2
= 0 1292
spec 3 1291 2198
subst 4403 1292 1291 4404 4383
subst 4402 1291 1292 4405 4383
subst 4394 4395 4395 4401 4406
subst 4394 4395 1292 4396 4407
+ 1291 4029
= 4409 4374
refl 4409
law 4411
subst 4410 4029 1 4052 4412
= 4392 4056
= 4391 1183
refl 4391
law 4416
subst 4415 2121 1288 2198 4417
refl 4392
law 4419
subst 4414 4391 1291 4418 4420
subst 4393 4409 1292 4413 4421
subst 4393 1292 1292 4408 4422
+ 1287 0
* 1191 4424
+ 4391 3190
= 4425 4426
spec 4076 1284 4077
spec 4427 1 4428
subst 4390 4392 1292 4423 4429
= 2123 3190
refl 1288
law 4432
refl 2123
law 4434
subst 4431 1288 1288 4433 4435
subst 4390 2123 1292 4430 4436
mp 2124 4389 4437
intro 4438
= 2121 0
* 245 2119
+ 4441 4029
= 4442 0
= 1288 0
+ 1288 1
spec 3 1288 2198
+ 1288 0
= 4445 4447
refl 4445
law 4449
subst 4448 1 1 3299 4450
= 1288 2
= 0 1288
spec 3 1287 2198
subst 4453 1288 1287 4454 4433
subst 4452 1287 1288 4455 4433
subst 4444 4445 4445 4451 4456
subst 4444 4445 1288 4446 4457
+ 1287 4029
= 4459 4424
refl 4459
law 4461
subst 4460 4029 1 4052 4462
= 4442 4056
= 4441 1183
refl 4441
law 4466
subst 4465 2119 1284 2198 4467
refl 4442
law 4469
subst 4464 4441 1287 4468 4470
subst 4443 4459 1288 4463 4471
subst 4443 1288 1288 4458 4472
+ 1283 0
* 1191 4474
+ 4441 3190
= 4475 4476
spec 4076 1266 4077
spec 4477 1 4478
subst 4440 4442 1288 4473 4479
= 2121 3190
refl 1284
law 4482
refl 2121
law 4484
subst 4481 1284 1284 4483 4485
subst 4440 2121 1288 4480 4486
mp 2122 4439 4487
intro 4488
= 2119 0
* 245 2117
+ 4491 4029
= 4492 0
= 1284 0
+ 1284 1
spec 3 1284 2198
+ 1284 0
= 4495 4497
refl 4495
law 4499
subst 4498 1 1 3299 4500
= 1284 2
= 0 1284
spec 3 1283 2198
subst 4503 1284 1283 4504 4483
subst 4502 1283 1284 4505 4483
subst 4494 4495 4495 4501 4506
subst 4494 4495 1284 4496 4507
+ 1283 4029
= 4509 4474
refl 4509
law 4511
subst 4510 4029 1 4052 4512
= 4492 4056
= 4491 1183
refl 4491
law 4516
subst 4515 2117 1266 2198 4517
refl 4492
law 4519
subst 4514 4491 1283 4518 4520
subst 4493 4509 1284 4513 4521
subst 4493 1284 1284 4508 4522
+ 1265 0
* 1191 4524
+ 4491 3190
= 4525 4526
spec 4076 1222 4077
spec 4527 1 4528
subst 4490 4492 1284 4523 4529
= 2119 3190
refl 1266
law 4532
refl 2119
law 4534
subst 4531 1266 1266 4533 4535
subst 4490 2119 1284 4530 4536
mp 2120 4489 4537
intro 4538
= 2117 0
* 245 2115
+ 4541 4029
= 4542 0
= 1266 0
+ 1266 1
spec 3 1266 2198
+ 1266 0
= 4545 4547
refl 4545
law 4549
subst 4548 1 1 3299 4550
= 1266 2
= 0 1266
spec 3 1265 2198
subst 4553 1266 1265 4554 4533
subst 4552 1265 1266 4555 4533
subst 4544 4545 4545 4551 4556
subst 4544 4545 1266 4546 4557
+ 1265 4029
= 4559 4524
refl 4559
law 4561
subst 4560 4029 1 4052 4562
= 4542 4056
= 4541 1183
refl 4541
law 4566
subst 4565 2115 1222 2198 4567
refl 4542
law 4569
subst 4564 4541 1265 4568 4570
subst 4543 4559 1266 4563 4571
subst 4543 1266 1266 4558 4572
+ 1221 0
* 1191 4574
+ 4541 3190
= 4575 4576
spec 4076 1200 4077
spec 4577 1 4578
subst 4540 4542 1266 4573 4579
= 2117 3190
refl 1222
law 4582
refl 2117
law 4584
subst 4581 1222 1222 4583 4585
subst 4540 2117 1266 4580 4586
mp 2118 4539 4587
intro 4588
= 2115 0
* 245 2113
+ 4591 4029
= 4592 0
= 1222 0
+ 1222 1
spec 3 1222 2198
+ 1222 0
= 4595 4597
refl 4595
law 4599
subst 4598 1 1 3299 4600
= 1222 2
= 0 1222
spec 3 1221 2198
subst 4603 1222 1221 4604 4583
subst 4602 1221 1222 4605 4583
subst 4594 4595 4595 4601 4606
subst 4594 4595 1222 4596 4607
+ 1221 4029
= 4609 4574
refl 4609
law 4611
subst 4610 4029 1 4052 4612
= 4592 4056
= 4591 1183
refl 4591
law 4616
subst 4615 2113 1200 2198 4617
refl 4592
law 4619
subst 4614 4591 1221 4618 4620
subst 4593 4609 1222 4613 4621
subst 4593 1222 1222 4608 4622
+ 1199 0
* 1191 4624
+ 4591 3190
= 4625 4626
spec 4076 1191 4077
spec 4627 1 4628
subst 4590 4592 1222 4623 4629
= 2115 3190
refl 1200
law 4632
refl 2115
law 4634
subst 4631 1200 1200 4633 4635
subst 4590 2115 1222 4630 4636
mp 2116 4589 4637
intro 4638
= 2113 0
* 245 3325
+ 4641 4029
= 4642 0
= 1200 0
+ 1200 1
spec 3 1200 2198
+ 1200 0
= 4645 4647
refl 4645
law 4649
subst 4648 1 1 3299 4650
= 1200 2
= 0 1200
spec 3 1199 2198
subst 4653 1200 1199 4654 4633
subst 4652 1199 1200 4655 4633
subst 4644 4645 4645 4651 4656
subst 4644 4645 1200 4646 4657
+ 1199 4029
= 4659 4624
refl 4659
law 4661
subst 4660 4029 1 4052 4662
= 4642 4056
= 4641 1183
refl 4641
law 4666
subst 4665 3325 1191 3326 4667
refl 4642
law 4669
subst 4664 4641 1199 4668 4670
subst 4643 4659 1200 4663 4671
subst 4643 1200 1200 4658 4672
+ 1190 0
* 1191 4674
+ 4641 3190
= 4675 4676
spec 4076 57 4077
spec 4677 1 4678
subst 4640 4642 1200 4673 4679
= 2113 3190
refl 1191
law 4682
refl 2113
law 4684
subst 4681 1191 1191 4683 4685
subst 4640 2113 1200 4680 4686
mp 2114 4639 4687
intro 4688
= 2111 0
* 245 2109
* 1292 1
+ 4691 4692
= 4693 0
+ 1524 4692
= 4695 4067
spec 52 1292 2198
refl 4695
law 4698
subst 4696 4692 1 4697 4699
+ 0 4692
= 4693 4701
= 4691 1183
refl 4691
law 4704
subst 4703 2109 1521 2198 4705
refl 4693
law 4707
subst 4702 4691 1524 4706 4708
subst 4694 4695 1525 4700 4709
subst 4694 1525 1525 4108 4710
* 1292 4424
+ 4691 3194
= 4712 4713
* 1292 247
* 1292 8
* 245 4716
+ 4717 3194
= 4715 4718
all 4719
spec 1280 1292 2198
spec 4720 1284 4721
spec 4714 1 4722
subst 4690 4693 1525 4711 4723
= 2111 3194
refl 2111
law 4726
subst 4725 1288 1288 4433 4727
subst 4690 2111 1525 4724 4728
mp 2112 4689 4729
intro 4730
= 2109 0
* 245 2107
+ 4733 4692
= 4734 0
+ 1520 4692
= 4736 4124
refl 4736
law 4738
subst 4737 4692 1 4697 4739
= 4734 4701
= 4733 1183
refl 4733
law 4743
subst 4742 2107 1517 2198 4744
refl 4734
law 4746
subst 4741 4733 1520 4745 4747
subst 4735 4736 1521 4740 4748
subst 4735 1521 1521 4158 4749
* 1292 4474
+ 4733 3194
= 4751 4752
spec 4720 1266 4721
spec 4753 1 4754
subst 4732 4734 1521 4750 4755
= 2109 3194
refl 2109
law 4758
subst 4757 1284 1284 4483 4759
subst 4732 2109 1521 4756 4760
mp 2110 4731 4761
intro 4762
= 2107 0
* 245 2105
+ 4765 4692
= 4766 0
+ 1516 4692
= 4768 4174
refl 4768
law 4770
subst 4769 4692 1 4697 4771
= 4766 4701
= 4765 1183
refl 4765
law 4775
subst 4774 2105 1513 2198 4776
refl 4766
law 4778
subst 4773 4765 1516 4777 4779
subst 4767 4768 1517 4772 4780
subst 4767 1517 1517 4208 4781
* 1292 4524
+ 4765 3194
= 4783 4784
spec 4720 1222 4721
spec 4785 1 4786
subst 4764 4766 1517 4782 4787
= 2107 3194
refl 2107
law 4790
subst 4789 1266 1266 4533 4791
subst 4764 2107 1517 4788 4792
mp 2108 4763 4793
intro 4794
= 2105 0
* 245 2103
+ 4797 4692
= 4798 0
+ 1512 4692
= 4800 4224
refl 4800
law 4802
subst 4801 4692 1 4697 4803
= 4798 4701
= 4797 1183
refl 4797
law 4807
subst 4806 2103 1509 2198 4808
refl 4798
law 4810
subst 4805 4797 1512 4809 4811
subst 4799 4800 1513 4804 4812
subst 4799 1513 1513 4258 4813
* 1292 4574
+ 4797 3194
= 4815 4816
spec 4720 1200 4721
spec 4817 1 4818
subst 4796 4798 1513 4814 4819
= 2105 3194
refl 2105
law 4822
subst 4821 1222 1222 4583 4823
subst 4796 2105 1513 4820 4824
mp 2106 4795 4825
intro 4826
= 2103 0
* 245 2101
+ 4829 4692
= 4830 0
+ 1508 4692
= 4832 4274
refl 4832
law 4834
subst 4833 4692 1 4697 4835
= 4830 4701
= 4829 1183
refl 4829
law 4839
subst 4838 2101 1296 2198 4840
refl 4830
law 4842
subst 4837 4829 1508 4841 4843
subst 4831 4832 1509 4836 4844
subst 4831 1509 1509 4308 4845
* 1292 4624
+ 4829 3194
= 4847 4848
spec 4720 1191 4721
spec 4849 1 4850
subst 4828 4830 1509 4846 4851
= 2103 3194
refl 2103
law 4854
subst 4853 1200 1200 4633 4855
subst 4828 2103 1509 4852 4856
mp 2104 4827 4857
intro 4858
= 2101 0
* 1292 57
* 245 4861
+ 4862 4692
= 4863 0
+ 1295 4692
= 4865 4324
refl 4865
law 4867
subst 4866 4692 1 4697 4868
= 4863 4701
= 4862 1183
spec 59 1292 2198
refl 4862
law 4873
subst 4871 4861 1292 4872 4874
refl 4863
law 4876
subst 4870 4862 1295 4875 4877
subst 4864 4865 1296 4869 4878
subst 4864 1296 1296 4358 4879
* 1292 4674
+ 4862 3194
= 4881 4882
spec 4720 57 4721
spec 4883 1 4884
subst 4860 4863 1296 4880 4885
= 2101 3194
refl 2101
law 4888
subst 4887 1191 1191 4683 4889
subst 4860 2101 1296 4886 4890
mp 2102 4859 4891
intro 4892
= 2099 0
s 1473
= 4895 0
spec 1168 1473 2198
subst 4896 1503 1292 2198 4897
= 2099 199
refl 2099
law 4900
subst 4899 2097 1473 2198 4901
subst 4894 4895 1292 4898 4902
mp 2100 4893 4903
intro 4904
= 2097 0
s 2091
= 4907 0
spec 1168 2091 2198
subst 4908 2095 1473 2198 4909
= 2097 199
refl 2097
law 4912
subst 4911 2093 2091 2198 4913
subst 4906 4907 1473 4910 4914
mp 2098 4905 4915
intro 4916
= 2095 0
* 245 1
+ 4919 57
+ 2091 4920
= 4921 0
+ 1469 1
* 245 4923
+ 1 57
+ 4924 4925
= 4926 0
= 0 1473
refl 1473
law 4929
subst 4928 1473 1473 4930 4930
+ 1472 4925
+ 1472 0
= 4932 4933
spec 6 57 2198
refl 4932
law 4936
subst 4934 4925 57 4935 4937
+ 0 4925
= 4926 4939
= 4924 1183
spec 3 1469 2198
refl 4924
law 4943
subst 4941 4923 1469 4942 4944
refl 4926
law 4946
subst 4940 4924 1472 4945 4947
subst 4927 4932 1473 4938 4948
subst 4927 1473 1473 4931 4949
+ 4919 0
+ 2091 4951
+ 4924 5
= 4952 4953
+ 1472 8
+ 4955 4951
+ 4924 11
= 4956 4957
all 4958
+ 4955 1173
+ 1469 20
* 245 4961
+ 4962 11
= 4960 4963
all 4964
all 4965
spec 1181 1469 2198
spec 4966 1 4967
spec 4959 1 4968
spec 4954 57 4969
subst 4922 4926 1473 4950 4970
+ 2091 0
= 2095 4972
= 0 4920
= 4920 0
= 4920 1167
= 4919 0
* 1189 1
mul0 1189
law 4979
= 4919 51
refl 4919
law 4982
subst 4981 245 1189 3044 4983
subst 4977 4978 1 4980 4984
refl 4920
law 4986
subst 4976 4919 1 4985 4987
subst 4975 4925 57 4935 4988
subst 4974 4920 57 4989 4987
refl 2095
law 4991
subst 4973 57 4920 4990 4992
= 2095 1167
refl 2091
law 4995
subst 4994 2091 2091 4996 4992
subst 4918 2095 4921 4993 4997
subst 4918 4921 1473 4971 4998
mp 2096 4917 4999
intro 5000
= 2093 0
s 2086
= 5003 0
spec 1168 2086 2198
subst 5004 2090 2091 2198 5005
= 2093 199
refl 2093
law 5008
subst 5007 2088 2086 2198 5009
subst 5002 5003 2091 5006 5010
mp 2094 5001 5011
intro 5012
= 2090 0
+ 2086 4920
= 5015 0
+ 1754 1
* 245 5017
+ 5018 1189
= 5019 0
+ 2080 245
= 5021 0
* 245 1758
+ 5023 1
= 5024 0
= 0 2091
subst 5026 2091 2091 4996 4996
= 2091 4933
subst 5028 1 1 3299 4996
= 5024 2
= 5023 1183
refl 5023
law 5032
subst 5031 1758 1469 2198 5033
refl 5024
law 5035
subst 5030 5023 1472 5034 5036
subst 5025 2091 2091 5029 5037
subst 5025 2091 2091 5027 5038
spec 1187 1754 2198
subst 5022 5024 2091 5039 5040
+ 2080 1189
+ 2080 0
= 5042 5043
refl 5042
law 5045
subst 5044 1189 245 3047 5046
+ 0 1189
= 5019 5048
= 5018 1183
spec 3 1754 2198
refl 5018
law 5052
subst 5050 5017 1754 5051 5053
refl 5019
law 5055
subst 5049 5018 2080 5054 5056
subst 5020 5042 5021 5047 5057
subst 5020 5021 2091 5041 5058
+ 2086 4951
+ 5018 275
= 5060 5061
+ 2080 8
+ 5063 4951
+ 5018 11
= 5064 5065
all 5066
+ 5063 1173
+ 1754 20
* 245 5069
+ 5070 11
= 5068 5071
all 5072
all 5073
spec 1181 1754 2198
spec 5074 1 5075
spec 5067 57 5076
spec 5062 57 5077
subst 5016 5019 2091 5059 5078
+ 2086 0
= 2090 5080
refl 2090
law 5082
subst 5081 57 4920 4990 5083
= 2090 1167
refl 2086
law 5086
subst 5085 2086 2086 5087 5083
subst 5014 2090 5015 5084 5088
subst 5014 5015 2091 5079 5089
mp 2092 5013 5090
intro 5091
= 2088 0
s 2081
= 5094 0
spec 1168 2081 2198
subst 5095 2085 2086 2198 5096
= 2088 199
refl 2088
law 5099
subst 5098 2083 2081 2198 5100
subst 5093 5094 2086 5097 5101
mp 2089 5092 5102
intro 5103
= 2085 0
+ 2081 4920
= 5106 0
+ 5018 4925
= 5108 0
= 0 2086
subst 5110 2086 2086 5087 5087
+ 2080 4925
= 5112 5043
refl 5112
law 5114
subst 5113 4925 57 4935 5115
= 5108 4939
refl 5108
law 5118
subst 5117 5018 2080 5054 5119
subst 5109 5112 2086 5116 5120
subst 5109 2086 2086 5111 5121
+ 2081 4951
+ 5018 5
= 5123 5124
spec 5067 1 5076
spec 5125 57 5126
subst 5107 5108 2086 5122 5127
+ 2081 0
= 2085 5129
refl 2085
law 5131
subst 5130 57 4920 4990 5132
= 2085 1167
refl 2081
law 5135
subst 5134 2081 2081 5136 5132
subst 5105 2085 5106 5133 5137
subst 5105 5106 2086 5128 5138
mp 2087 5104 5139
intro 5140
= 2083 0
s 2075
= 5143 0
spec 1168 2075 2198
subst 5144 2079 2081 2198 5145
= 2083 199
refl 2083
law 5148
subst 5147 2077 2075 2198 5149
subst 5142 5143 2081 5146 5150
mp 2084 5141 5151
intro 5152
= 2079 0
+ 2075 4920
= 5155 0
+ 1749 1
* 245 5157
+ 5158 1189
= 5159 0
+ 2069 245
= 5161 0
* 245 1753
+ 5163 1
= 5164 0
= 0 2081
subst 5166 2081 2081 5136 5136
= 2081 5043
subst 5168 1 1 3299 5136
= 5164 2
= 5163 1183
refl 5163
law 5172
subst 5171 1753 1754 2198 5173
refl 5164
law 5175
subst 5170 5163 2080 5174 5176
subst 5165 2081 2081 5169 5177
subst 5165 2081 2081 5167 5178
spec 1187 1749 2198
subst 5162 5164 2081 5179 5180
+ 2069 1189
+ 2069 0
= 5182 5183
refl 5182
law 5185
subst 5184 1189 245 3047 5186
= 5159 5048
= 5158 1183
spec 3 1749 2198
refl 5158
law 5191
subst 5189 5157 1749 5190 5192
refl 5159
law 5194
subst 5188 5158 2069 5193 5195
subst 5160 5182 5161 5187 5196
subst 5160 5161 2081 5181 5197
+ 2075 4951
+ 5158 275
= 5199 5200
+ 2069 8
+ 5202 4951
+ 5158 11
= 5203 5204
all 5205
+ 5202 1173
+ 1749 20
* 245 5208
+ 5209 11
= 5207 5210
all 5211
all 5212
spec 1181 1749 2198
spec 5213 1 5214
spec 5206 57 5215
spec 5201 57 5216
subst 5156 5159 2081 5198 5217
+ 2075 0
= 2079 5219
refl 2079
law 5221
subst 5220 57 4920 4990 5222
= 2079 1167
refl 2075
law 5225
subst 5224 2075 2075 5226 5222
subst 5154 2079 5155 5223 5227
subst 5154 5155 2081 5218 5228
mp 2082 5153 5229
intro 5230
= 2077 0
s 2070
= 5233 0
spec 1168 2070 2198
subst 5234 2074 2075 2198 5235
= 2077 199
refl 2077
law 5238
subst 5237 2072 2070 2198 5239
subst 5232 5233 2075 5236 5240
mp 2078 5231 5241
intro 5242
= 2074 0
+ 2070 4920
= 5245 0
+ 5158 4925
= 5247 0
= 0 2075
subst 5249 2075 2075 5226 5226
+ 2069 4925
= 5251 5183
refl 5251
law 5253
subst 5252 4925 57 4935 5254
= 5247 4939
refl 5247
law 5257
subst 5256 5158 2069 5193 5258
subst 5248 5251 2075 5255 5259
subst 5248 2075 2075 5250 5260
+ 2070 4951
+ 5158 5
= 5262 5263
spec 5206 1 5215
spec 5264 57 5265
subst 5246 5247 2075 5261 5266
+ 2070 0
= 2074 5268
refl 2074
law 5270
subst 5269 57 4920 4990 5271
= 2074 1167
refl 2070
law 5274
subst 5273 2070 2070 5275 5271
subst 5244 2074 5245 5272 5276
subst 5244 5245 2075 5267 5277
mp 2076 5243 5278
intro 5279
= 2072 0
s 2064
= 5282 0
spec 1168 2064 2198
subst 5283 2068 2070 2198 5284
= 2072 199
refl 2072
law 5287
subst 5286 2066 2064 2198 5288
subst 5281 5282 2070 5285 5289
mp 2073 5280 5290
intro 5291
= 2068 0
+ 2064 4920
= 5294 0
+ 1744 1
* 245 5296
+ 5297 1189
= 5298 0
+ 2058 245
= 5300 0
* 245 1748
+ 5302 1
= 5303 0
= 0 2070
subst 5305 2070 2070 5275 5275
= 2070 5183
subst 5307 1 1 3299 5275
= 5303 2
= 5302 1183
refl 5302
law 5311
subst 5310 1748 1749 2198 5312
refl 5303
law 5314
subst 5309 5302 2069 5313 5315
subst 5304 2070 2070 5308 5316
subst 5304 2070 2070 5306 5317
spec 1187 1744 2198
subst 5301 5303 2070 5318 5319
+ 2058 1189
+ 2058 0
= 5321 5322
refl 5321
law 5324
subst 5323 1189 245 3047 5325
= 5298 5048
= 5297 1183
spec 3 1744 2198
refl 5297
law 5330
subst 5328 5296 1744 5329 5331
refl 5298
law 5333
subst 5327 5297 2058 5332 5334
subst 5299 5321 5300 5326 5335
subst 5299 5300 2070 5320 5336
+ 2064 4951
+ 5297 275
= 5338 5339
+ 2058 8
+ 5341 4951
+ 5297 11
= 5342 5343
all 5344
+ 5341 1173
+ 1744 20
* 245 5347
+ 5348 11
= 5346 5349
all 5350
all 5351
spec 1181 1744 2198
spec 5352 1 5353
spec 5345 57 5354
spec 5340 57 5355
subst 5295 5298 2070 5337 5356
+ 2064 0
= 2068 5358
refl 2068
law 5360
subst 5359 57 4920 4990 5361
= 2068 1167
refl 2064
law 5364
subst 5363 2064 2064 5365 5361
subst 5293 2068 5294 5362 5366
subst 5293 5294 2070 5357 5367
mp 2071 5292 5368
intro 5369
= 2066 0
s 2059
= 5372 0
spec 1168 2059 2198
subst 5373 2063 2064 2198 5374
= 2066 199
refl 2066
law 5377
subst 5376 2061 2059 2198 5378
subst 5371 5372 2064 5375 5379
mp 2067 5370 5380
intro 5381
= 2063 0
+ 2059 4920
= 5384 0
+ 5297 4925
= 5386 0
= 0 2064
subst 5388 2064 2064 5365 5365
+ 2058 4925
= 5390 5322
refl 5390
law 5392
subst 5391 4925 57 4935 5393
= 5386 4939
refl 5386
law 5396
subst 5395 5297 2058 5332 5397
subst 5387 5390 2064 5394 5398
subst 5387 2064 2064 5389 5399
+ 2059 4951
+ 5297 5
= 5401 5402
spec 5345 1 5354
spec 5403 57 5404
subst 5385 5386 2064 5400 5405
+ 2059 0
= 2063 5407
refl 2063
law 5409
subst 5408 57 4920 4990 5410
= 2063 1167
refl 2059
law 5413
subst 5412 2059 2059 5414 5410
subst 5383 2063 5384 5411 5415
subst 5383 5384 2064 5406 5416
mp 2065 5382 5417
intro 5418
= 2061 0
s 2053
= 5421 0
spec 1168 2053 2198
subst 5422 2057 2059 2198 5423
= 2061 199
refl 2061
law 5426
subst 5425 2055 2053 2198 5427
subst 5420 5421 2059 5424 5428
mp 2062 5419 5429
intro 5430
= 2057 0
+ 2053 4920
= 5433 0
+ 1738 1
* 245 5435
+ 5436 1189
= 5437 0
+ 2047 245
= 5439 0
* 245 1742
+ 5441 1
= 5442 0
= 0 2059
subst 5444 2059 2059 5414 5414
= 2059 5322
subst 5446 1 1 3299 5414
= 5442 2
= 5441 1183
refl 5441
law 5450
subst 5449 1742 1744 2198 5451
refl 5442
law 5453
subst 5448 5441 2058 5452 5454
subst 5443 2059 2059 5447 5455
subst 5443 2059 2059 5445 5456
spec 1187 1738 2198
subst 5440 5442 2059 5457 5458
+ 2047 1189
+ 2047 0
= 5460 5461
refl 5460
law 5463
subst 5462 1189 245 3047 5464
= 5437 5048
= 5436 1183
spec 3 1738 2198
refl 5436
law 5469
subst 5467 5435 1738 5468 5470
refl 5437
law 5472
subst 5466 5436 2047 5471 5473
subst 5438 5460 5439 5465 5474
subst 5438 5439 2059 5459 5475
+ 2053 4951
+ 5436 275
= 5477 5478
+ 2047 8
+ 5480 4951
+ 5436 11
= 5481 5482
all 5483
+ 5480 1173
+ 1738 20
* 245 5486
+ 5487 11
= 5485 5488
all 5489
all 5490
spec 1181 1738 2198
spec 5491 1 5492
spec 5484 57 5493
spec 5479 57 5494
subst 5434 5437 2059 5476 5495
+ 2053 0
= 2057 5497
refl 2057
law 5499
subst 5498 57 4920 4990 5500
= 2057 1167
refl 2053
law 5503
subst 5502 2053 2053 5504 5500
subst 5432 2057 5433 5501 5505
subst 5432 5433 2059 5496 5506
mp 2060 5431 5507
intro 5508
= 2055 0
s 2048
= 5511 0
spec 1168 2048 2198
subst 5512 2052 2053 2198 5513
= 2055 199
refl 2055
law 5516
subst 5515 2050 2048 2198 5517
subst 5510 5511 2053 5514 5518
mp 2056 5509 5519
intro 5520
= 2052 0
+ 2048 4920
= 5523 0
+ 5436 4925
= 5525 0
= 0 2053
subst 5527 2053 2053 5504 5504
+ 2047 4925
= 5529 5461
refl 5529
law 5531
subst 5530 4925 57 4935 5532
= 5525 4939
refl 5525
law 5535
subst 5534 5436 2047 5471 5536
subst 5526 5529 2053 5533 5537
subst 5526 2053 2053 5528 5538
+ 2048 4951
+ 5436 5
= 5540 5541
spec 5484 1 5493
spec 5542 57 5543
subst 5524 5525 2053 5539 5544
+ 2048 0
= 2052 5546
refl 2052
law 5548
subst 5547 57 4920 4990 5549
= 2052 1167
refl 2048
law 5552
subst 5551 2048 2048 5553 5549
subst 5522 2052 5523 5550 5554
subst 5522 5523 2053 5545 5555
mp 2054 5521 5556
intro 5557
= 2050 0
s 2042
= 5560 0
spec 1168 2042 2198
subst 5561 2046 2048 2198 5562
= 2050 199
refl 2050
law 5565
subst 5564 2044 2042 2198 5566
subst 5559 5560 2048 5563 5567
mp 2051 5558 5568
intro 5569
= 2046 0
+ 2042 4920
= 5572 0
+ 1733 1
* 245 5574
+ 5575 1189
= 5576 0
+ 2036 245
= 5578 0
* 245 1737
+ 5580 1
= 5581 0
= 0 2048
subst 5583 2048 2048 5553 5553
= 2048 5461
subst 5585 1 1 3299 5553
= 5581 2
= 5580 1183
refl 5580
law 5589
subst 5588 1737 1738 2198 5590
refl 5581
law 5592
subst 5587 5580 2047 5591 5593
subst 5582 2048 2048 5586 5594
subst 5582 2048 2048 5584 5595
spec 1187 1733 2198
subst 5579 5581 2048 5596 5597
+ 2036 1189
+ 2036 0
= 5599 5600
refl 5599
law 5602
subst 5601 1189 245 3047 5603
= 5576 5048
= 5575 1183
spec 3 1733 2198
refl 5575
law 5608
subst 5606 5574 1733 5607 5609
refl 5576
law 5611
subst 5605 5575 2036 5610 5612
subst 5577 5599 5578 5604 5613
subst 5577 5578 2048 5598 5614
+ 2042 4951
+ 5575 275
= 5616 5617
+ 2036 8
+ 5619 4951
+ 5575 11
= 5620 5621
all 5622
+ 5619 1173
+ 1733 20
* 245 5625
+ 5626 11
= 5624 5627
all 5628
all 5629
spec 1181 1733 2198
spec 5630 1 5631
spec 5623 57 5632
spec 5618 57 5633
subst 5573 5576 2048 5615 5634
+ 2042 0
= 2046 5636
refl 2046
law 5638
subst 5637 57 4920 4990 5639
= 2046 1167
refl 2042
law 5642
subst 5641 2042 2042 5643 5639
subst 5571 2046 5572 5640 5644
subst 5571 5572 2048 5635 5645
mp 2049 5570 5646
intro 5647
= 2044 0
s 2037
= 5650 0
spec 1168 2037 2198
subst 5651 2041 2042 2198 5652
= 2044 199
refl 2044
law 5655
subst 5654 2039 2037 2198 5656
subst 5649 5650 2042 5653 5657
mp 2045 5648 5658
intro 5659
= 2041 0
+ 2037 4920
= 5662 0
+ 5575 4925
= 5664 0
= 0 2042
subst 5666 2042 2042 5643 5643
+ 2036 4925
= 5668 5600
refl 5668
law 5670
subst 5669 4925 57 4935 5671
= 5664 4939
refl 5664
law 5674
subst 5673 5575 2036 5610 5675
subst 5665 5668 2042 5672 5676
subst 5665 2042 2042 5667 5677
+ 2037 4951
+ 5575 5
= 5679 5680
spec 5623 1 5632
spec 5681 57 5682
subst 5663 5664 2042 5678 5683
+ 2037 0
= 2041 5685
refl 2041
law 5687
subst 5686 57 4920 4990 5688
= 2041 1167
refl 2037
law 5691
subst 5690 2037 2037 5692 5688
subst 5661 2041 5662 5689 5693
subst 5661 5662 2042 5684 5694
mp 2043 5660 5695
intro 5696
= 2039 0
s 2031
= 5699 0
spec 1168 2031 2198
subst 5700 2035 2037 2198 5701
= 2039 199
refl 2039
law 5704
subst 5703 2033 2031 2198 5705
subst 5698 5699 2037 5702 5706
mp 2040 5697 5707
intro 5708
= 2035 0
+ 2031 4920
= 5711 0
+ 1727 1
* 245 5713
+ 5714 1189
= 5715 0
+ 2025 245
= 5717 0
* 245 1731
+ 5719 1
= 5720 0
= 0 2037
subst 5722 2037 2037 5692 5692
= 2037 5600
subst 5724 1 1 3299 5692
= 5720 2
= 5719 1183
refl 5719
law 5728
subst 5727 1731 1733 2198 5729
refl 5720
law 5731
subst 5726 5719 2036 5730 5732
subst 5721 2037 2037 5725 5733
subst 5721 2037 2037 5723 5734
spec 1187 1727 2198
subst 5718 5720 2037 5735 5736
+ 2025 1189
+ 2025 0
= 5738 5739
refl 5738
law 5741
subst 5740 1189 245 3047 5742
= 5715 5048
= 5714 1183
spec 3 1727 2198
refl 5714
law 5747
subst 5745 5713 1727 5746 5748
refl 5715
law 5750
subst 5744 5714 2025 5749 5751
subst 5716 5738 5717 5743 5752
subst 5716 5717 2037 5737 5753
+ 2031 4951
+ 5714 275
= 5755 5756
+ 2025 8
+ 5758 4951
+ 5714 11
= 5759 5760
all 5761
+ 5758 1173
+ 1727 20
* 245 5764
+ 5765 11
= 5763 5766
all 5767
all 5768
spec 1181 1727 2198
spec 5769 1 5770
spec 5762 57 5771
spec 5757 57 5772
subst 5712 5715 2037 5754 5773
+ 2031 0
= 2035 5775
refl 2035
law 5777
subst 5776 57 4920 4990 5778
= 2035 1167
refl 2031
law 5781
subst 5780 2031 2031 5782 5778
subst 5710 2035 5711 5779 5783
subst 5710 5711 2037 5774 5784
mp 2038 5709 5785
intro 5786
= 2033 0
s 2026
= 5789 0
spec 1168 2026 2198
subst 5790 2030 2031 2198 5791
= 2033 199
refl 2033
law 5794
subst 5793 2028 2026 2198 5795
subst 5788 5789 2031 5792 5796
mp 2034 5787 5797
intro 5798
= 2030 0
+ 2026 4920
= 5801 0
+ 5714 4925
= 5803 0
= 0 2031
subst 5805 2031 2031 5782 5782
+ 2025 4925
= 5807 5739
refl 5807
law 5809
subst 5808 4925 57 4935 5810
= 5803 4939
refl 5803
law 5813
subst 5812 5714 2025 5749 5814
subst 5804 5807 2031 5811 5815
subst 5804 2031 2031 5806 5816
+ 2026 4951
+ 5714 5
= 5818 5819
spec 5762 1 5771
spec 5820 57 5821
subst 5802 5803 2031 5817 5822
+ 2026 0
= 2030 5824
refl 2030
law 5826
subst 5825 57 4920 4990 5827
= 2030 1167
refl 2026
law 5830
subst 5829 2026 2026 5831 5827
subst 5800 2030 5801 5828 5832
subst 5800 5801 2031 5823 5833
mp 2032 5799 5834
intro 5835
= 2028 0
s 2020
= 5838 0
spec 1168 2020 2198
subst 5839 2024 2026 2198 5840
= 2028 199
refl 2028
law 5843
subst 5842 2022 2020 2198 5844
subst 5837 5838 2026 5841 5845
mp 2029 5836 5846
intro 5847
= 2024 0
+ 2020 4920
= 5850 0
+ 1722 1
* 245 5852
+ 5853 1189
= 5854 0
+ 2014 245
= 5856 0
* 245 1726
+ 5858 1
= 5859 0
= 0 2026
subst 5861 2026 2026 5831 5831
= 2026 5739
subst 5863 1 1 3299 5831
= 5859 2
= 5858 1183
refl 5858
law 5867
subst 5866 1726 1727 2198 5868
refl 5859
law 5870
subst 5865 5858 2025 5869 5871
subst 5860 2026 2026 5864 5872
subst 5860 2026 2026 5862 5873
spec 1187 1722 2198
subst 5857 5859 2026 5874 5875
+ 2014 1189
+ 2014 0
= 5877 5878
refl 5877
law 5880
subst 5879 1189 245 3047 5881
= 5854 5048
= 5853 1183
spec 3 1722 2198
refl 5853
law 5886
subst 5884 5852 1722 5885 5887
refl 5854
law 5889
subst 5883 5853 2014 5888 5890
subst 5855 5877 5856 5882 5891
subst 5855 5856 2026 5876 5892
+ 2020 4951
+ 5853 275
= 5894 5895
+ 2014 8
+ 5897 4951
+ 5853 11
= 5898 5899
all 5900
+ 5897 1173
+ 1722 20
* 245 5903
+ 5904 11
= 5902 5905
all 5906
all 5907
spec 1181 1722 2198
spec 5908 1 5909
spec 5901 57 5910
spec 5896 57 5911
subst 5851 5854 2026 5893 5912
+ 2020 0
= 2024 5914
refl 2024
law 5916
subst 5915 57 4920 4990 5917
= 2024 1167
refl 2020
law 5920
subst 5919 2020 2020 5921 5917
subst 5849 2024 5850 5918 5922
subst 5849 5850 2026 5913 5923
mp 2027 5848 5924
intro 5925
= 2022 0
s 2015
= 5928 0
spec 1168 2015 2198
subst 5929 2019 2020 2198 5930
= 2022 199
refl 2022
law 5933
subst 5932 2017 2015 2198 5934
subst 5927 5928 2020 5931 5935
mp 2023 5926 5936
intro 5937
= 2019 0
+ 2015 4920
= 5940 0
+ 5853 4925
= 5942 0
= 0 2020
subst 5944 2020 2020 5921 5921
+ 2014 4925
= 5946 5878
refl 5946
law 5948
subst 5947 4925 57 4935 5949
= 5942 4939
refl 5942
law 5952
subst 5951 5853 2014 5888 5953
subst 5943 5946 2020 5950 5954
subst 5943 2020 2020 5945 5955
+ 2015 4951
+ 5853 5
= 5957 5958
spec 5901 1 5910
spec 5959 57 5960
subst 5941 5942 2020 5956 5961
+ 2015 0
= 2019 5963
refl 2019
law 5965
subst 5964 57 4920 4990 5966
= 2019 1167
refl 2015
law 5969
subst 5968 2015 2015 5970 5966
subst 5939 2019 5940 5967 5971
subst 5939 5940 2020 5962 5972
mp 2021 5938 5973
intro 5974
= 2017 0
s 2009
= 5977 0
spec 1168 2009 2198
subst 5978 2013 2015 2198 5979
= 2017 199
refl 2017
law 5982
subst 5981 2011 2009 2198 5983
subst 5976 5977 2015 5980 5984
mp 2018 5975 5985
intro 5986
= 2013 0
+ 2009 4920
= 5989 0
+ 1716 1
* 245 5991
+ 5992 1189
= 5993 0
+ 2003 245
= 5995 0
* 245 1720
+ 5997 1
= 5998 0
= 0 2015
subst 6000 2015 2015 5970 5970
= 2015 5878
subst 6002 1 1 3299 5970
= 5998 2
= 5997 1183
refl 5997
law 6006
subst 6005 1720 1722 2198 6007
refl 5998
law 6009
subst 6004 5997 2014 6008 6010
subst 5999 2015 2015 6003 6011
subst 5999 2015 2015 6001 6012
spec 1187 1716 2198
subst 5996 5998 2015 6013 6014
+ 2003 1189
+ 2003 0
= 6016 6017
refl 6016
law 6019
subst 6018 1189 245 3047 6020
= 5993 5048
= 5992 1183
spec 3 1716 2198
refl 5992
law 6025
subst 6023 5991 1716 6024 6026
refl 5993
law 6028
subst 6022 5992 2003 6027 6029
subst 5994 6016 5995 6021 6030
subst 5994 5995 2015 6015 6031
+ 2009 4951
+ 5992 275
= 6033 6034
+ 2003 8
+ 6036 4951
+ 5992 11
= 6037 6038
all 6039
+ 6036 1173
+ 1716 20
* 245 6042
+ 6043 11
= 6041 6044
all 6045
all 6046
spec 1181 1716 2198
spec 6047 1 6048
spec 6040 57 6049
spec 6035 57 6050
subst 5990 5993 2015 6032 6051
+ 2009 0
= 2013 6053
refl 2013
law 6055
subst 6054 57 4920 4990 6056
= 2013 1167
refl 2009
law 6059
subst 6058 2009 2009 6060 6056
subst 5988 2013 5989 6057 6061
subst 5988 5989 2015 6052 6062
mp 2016 5987 6063
intro 6064
= 2011 0
s 2004
= 6067 0
spec 1168 2004 2198
subst 6068 2008 2009 2198 6069
= 2011 199
refl 2011
law 6072
subst 6071 2006 2004 2198 6073
subst 6066 6067 2009 6070 6074
mp 2012 6065 6075
intro 6076
= 2008 0
+ 2004 4920
= 6079 0
+ 5992 4925
= 6081 0
= 0 2009
subst 6083 2009 2009 6060 6060
+ 2003 4925
= 6085 6017
refl 6085
law 6087
subst 6086 4925 57 4935 6088
= 6081 4939
refl 6081
law 6091
subst 6090 5992 2003 6027 6092
subst 6082 6085 2009 6089 6093
subst 6082 2009 2009 6084 6094
+ 2004 4951
+ 5992 5
= 6096 6097
spec 6040 1 6049
spec 6098 57 6099
subst 6080 6081 2009 6095 6100
+ 2004 0
= 2008 6102
refl 2008
law 6104
subst 6103 57 4920 4990 6105
= 2008 1167
refl 2004
law 6108
subst 6107 2004 2004 6109 6105
subst 6078 2008 6079 6106 6110
subst 6078 6079 2009 6101 6111
mp 2010 6077 6112
intro 6113
= 2006 0
s 1998
= 6116 0
spec 1168 1998 2198
subst 6117 2002 2004 2198 6118
= 2006 199
refl 2006
law 6121
subst 6120 2000 1998 2198 6122
subst 6115 6116 2004 6119 6123
mp 2007 6114 6124
intro 6125
= 2002 0
+ 1998 4920
= 6128 0
+ 1711 1
* 245 6130
+ 6131 1189
= 6132 0
+ 1992 245
= 6134 0
* 245 1715
+ 6136 1
= 6137 0
= 0 2004
subst 6139 2004 2004 6109 6109
= 2004 6017
subst 6141 1 1 3299 6109
= 6137 2
= 6136 1183
refl 6136
law 6145
subst 6144 1715 1716 2198 6146
refl 6137
law 6148
subst 6143 6136 2003 6147 6149
subst 6138 2004 2004 6142 6150
subst 6138 2004 2004 6140 6151
spec 1187 1711 2198
subst 6135 6137 2004 6152 6153
+ 1992 1189
+ 1992 0
= 6155 6156
refl 6155
law 6158
subst 6157 1189 245 3047 6159
= 6132 5048
= 6131 1183
spec 3 1711 2198
refl 6131
law 6164
subst 6162 6130 1711 6163 6165
refl 6132
law 6167
subst 6161 6131 1992 6166 6168
subst 6133 6155 6134 6160 6169
subst 6133 6134 2004 6154 6170
+ 1998 4951
+ 6131 275
= 6172 6173
+ 1992 8
+ 6175 4951
+ 6131 11
= 6176 6177
all 6178
+ 6175 1173
+ 1711 20
* 245 6181
+ 6182 11
= 6180 6183
all 6184
all 6185
spec 1181 1711 2198
spec 6186 1 6187
spec 6179 57 6188
spec 6174 57 6189
subst 6129 6132 2004 6171 6190
+ 1998 0
= 2002 6192
refl 2002
law 6194
subst 6193 57 4920 4990 6195
= 2002 1167
refl 1998
law 6198
subst 6197 1998 1998 6199 6195
subst 6127 2002 6128 6196 6200
subst 6127 6128 2004 6191 6201
mp 2005 6126 6202
intro 6203
= 2000 0
s 1993
= 6206 0
spec 1168 1993 2198
subst 6207 1997 1998 2198 6208
= 2000 199
refl 2000
law 6211
subst 6210 1995 1993 2198 6212
subst 6205 6206 1998 6209 6213
mp 2001 6204 6214
intro 6215
= 1997 0
+ 1993 4920
= 6218 0
+ 6131 4925
= 6220 0
= 0 1998
subst 6222 1998 1998 6199 6199
+ 1992 4925
= 6224 6156
refl 6224
law 6226
subst 6225 4925 57 4935 6227
= 6220 4939
refl 6220
law 6230
subst 6229 6131 1992 6166 6231
subst 6221 6224 1998 6228 6232
subst 6221 1998 1998 6223 6233
+ 1993 4951
+ 6131 5
= 6235 6236
spec 6179 1 6188
spec 6237 57 6238
subst 6219 6220 1998 6234 6239
+ 1993 0
= 1997 6241
refl 1997
law 6243
subst 6242 57 4920 4990 6244
= 1997 1167
refl 1993
law 6247
subst 6246 1993 1993 6248 6244
subst 6217 1997 6218 6245 6249
subst 6217 6218 1998 6240 6250
mp 1999 6216 6251
intro 6252
= 1995 0
s 1987
= 6255 0
spec 1168 1987 2198
subst 6256 1991 1993 2198 6257
= 1995 199
refl 1995
law 6260
subst 6259 1989 1987 2198 6261
subst 6254 6255 1993 6258 6262
mp 1996 6253 6263
intro 6264
= 1991 0
+ 1987 4920
= 6267 0
+ 1705 1
* 245 6269
+ 6270 1189
= 6271 0
+ 1981 245
= 6273 0
* 245 1709
+ 6275 1
= 6276 0
= 0 1993
subst 6278 1993 1993 6248 6248
= 1993 6156
subst 6280 1 1 3299 6248
= 6276 2
= 6275 1183
refl 6275
law 6284
subst 6283 1709 1711 2198 6285
refl 6276
law 6287
subst 6282 6275 1992 6286 6288
subst 6277 1993 1993 6281 6289
subst 6277 1993 1993 6279 6290
spec 1187 1705 2198
subst 6274 6276 1993 6291 6292
+ 1981 1189
+ 1981 0
= 6294 6295
refl 6294
law 6297
subst 6296 1189 245 3047 6298
= 6271 5048
= 6270 1183
spec 3 1705 2198
refl 6270
law 6303
subst 6301 6269 1705 6302 6304
refl 6271
law 6306
subst 6300 6270 1981 6305 6307
subst 6272 6294 6273 6299 6308
subst 6272 6273 1993 6293 6309
+ 1987 4951
+ 6270 275
= 6311 6312
+ 1981 8
+ 6314 4951
+ 6270 11
= 6315 6316
all 6317
+ 6314 1173
+ 1705 20
* 245 6320
+ 6321 11
= 6319 6322
all 6323
all 6324
spec 1181 1705 2198
spec 6325 1 6326
spec 6318 57 6327
spec 6313 57 6328
subst 6268 6271 1993 6310 6329
+ 1987 0
= 1991 6331
refl 1991
law 6333
subst 6332 57 4920 4990 6334
= 1991 1167
refl 1987
law 6337
subst 6336 1987 1987 6338 6334
subst 6266 1991 6267 6335 6339
subst 6266 6267 1993 6330 6340
mp 1994 6265 6341
intro 6342
= 1989 0
s 1982
= 6345 0
spec 1168 1982 2198
subst 6346 1986 1987 2198 6347
= 1989 199
refl 1989
law 6350
subst 6349 1984 1982 2198 6351
subst 6344 6345 1987 6348 6352
mp 1990 6343 6353
intro 6354
= 1986 0
+ 1982 4920
= 6357 0
+ 6270 4925
= 6359 0
= 0 1987
subst 6361 1987 1987 6338 6338
+ 1981 4925
= 6363 6295
refl 6363
law 6365
subst 6364 4925 57 4935 6366
= 6359 4939
refl 6359
law 6369
subst 6368 6270 1981 6305 6370
subst 6360 6363 1987 6367 6371
subst 6360 1987 1987 6362 6372
+ 1982 4951
+ 6270 5
= 6374 6375
spec 6318 1 6327
spec 6376 57 6377
subst 6358 6359 1987 6373 6378
+ 1982 0
= 1986 6380
refl 1986
law 6382
subst 6381 57 4920 4990 6383
= 1986 1167
refl 1982
law 6386
subst 6385 1982 1982 6387 6383
subst 6356 1986 6357 6384 6388
subst 6356 6357 1987 6379 6389
mp 1988 6355 6390
intro 6391
= 1984 0
s 1976
= 6394 0
spec 1168 1976 2198
subst 6395 1980 1982 2198 6396
= 1984 199
refl 1984
law 6399
subst 6398 1978 1976 2198 6400
subst 6393 6394 1982 6397 6401
mp 1985 6392 6402
intro 6403
= 1980 0
+ 1976 4920
= 6406 0
+ 1700 1
* 245 6408
+ 6409 1189
= 6410 0
+ 1970 245
= 6412 0
* 245 1704
+ 6414 1
= 6415 0
= 0 1982
subst 6417 1982 1982 6387 6387
= 1982 6295
subst 6419 1 1 3299 6387
= 6415 2
= 6414 1183
refl 6414
law 6423
subst 6422 1704 1705 2198 6424
refl 6415
law 6426
subst 6421 6414 1981 6425 6427
subst 6416 1982 1982 6420 6428
subst 6416 1982 1982 6418 6429
spec 1187 1700 2198
subst 6413 6415 1982 6430 6431
+ 1970 1189
+ 1970 0
= 6433 6434
refl 6433
law 6436
subst 6435 1189 245 3047 6437
= 6410 5048
= 6409 1183
spec 3 1700 2198
refl 6409
law 6442
subst 6440 6408 1700 6441 6443
refl 6410
law 6445
subst 6439 6409 1970 6444 6446
subst 6411 6433 6412 6438 6447
subst 6411 6412 1982 6432 6448
+ 1976 4951
+ 6409 275
= 6450 6451
+ 1970 8
+ 6453 4951
+ 6409 11
= 6454 6455
all 6456
+ 6453 1173
+ 1700 20
* 245 6459
+ 6460 11
= 6458 6461
all 6462
all 6463
spec 1181 1700 2198
spec 6464 1 6465
spec 6457 57 6466
spec 6452 57 6467
subst 6407 6410 1982 6449 6468
+ 1976 0
= 1980 6470
refl 1980
law 6472
subst 6471 57 4920 4990 6473
= 1980 1167
refl 1976
law 6476
subst 6475 1976 1976 6477 6473
subst 6405 1980 6406 6474 6478
subst 6405 6406 1982 6469 6479
mp 1983 6404 6480
intro 6481
= 1978 0
s 1971
= 6484 0
spec 1168 1971 2198
subst 6485 1975 1976 2198 6486
= 1978 199
refl 1978
law 6489
subst 6488 1973 1971 2198 6490
subst 6483 6484 1976 6487 6491
mp 1979 6482 6492
intro 6493
= 1975 0
+ 1971 4920
= 6496 0
+ 6409 4925
= 6498 0
= 0 1976
subst 6500 1976 1976 6477 6477
+ 1970 4925
= 6502 6434
refl 6502
law 6504
subst 6503 4925 57 4935 6505
= 6498 4939
refl 6498
law 6508
subst 6507 6409 1970 6444 6509
subst 6499 6502 1976 6506 6510
subst 6499 1976 1976 6501 6511
+ 1971 4951
+ 6409 5
= 6513 6514
spec 6457 1 6466
spec 6515 57 6516
subst 6497 6498 1976 6512 6517
+ 1971 0
= 1975 6519
refl 1975
law 6521
subst 6520 57 4920 4990 6522
= 1975 1167
refl 1971
law 6525
subst 6524 1971 1971 6526 6522
subst 6495 1975 6496 6523 6527
subst 6495 6496 1976 6518 6528
mp 1977 6494 6529
intro 6530
= 1973 0
s 1406
= 6533 0
spec 1168 1406 2198
subst 6534 1969 1971 2198 6535
= 1973 199
refl 1973
law 6538
subst 6537 1967 1406 2198 6539
subst 6532 6533 1971 6536 6540
mp 1974 6531 6541
intro 6542
= 1969 0
+ 1406 4920
= 6545 0
+ 1345 1
* 245 6547
+ 6548 1189
= 6549 0
+ 1350 245
= 6551 0
* 245 1698
+ 6553 1
= 6554 0
= 0 1971
subst 6556 1971 1971 6526 6526
= 1971 6434
subst 6558 1 1 3299 6526
= 6554 2
= 6553 1183
refl 6553
law 6562
subst 6561 1698 1700 2198 6563
refl 6554
law 6565
subst 6560 6553 1970 6564 6566
subst 6555 1971 1971 6559 6567
subst 6555 1971 1971 6557 6568
spec 1187 1345 2198
subst 6552 6554 1971 6569 6570
+ 1350 1189
+ 1350 0
= 6572 6573
refl 6572
law 6575
subst 6574 1189 245 3047 6576
= 6549 5048
= 6548 1183
spec 3 1345 2198
refl 6548
law 6581
subst 6579 6547 1345 6580 6582
refl 6549
law 6584
subst 6578 6548 1350 6583 6585
subst 6550 6572 6551 6577 6586
subst 6550 6551 1971 6571 6587
+ 1406 4951
+ 6548 275
= 6589 6590
+ 1350 8
+ 6592 4951
+ 6548 11
= 6593 6594
all 6595
+ 6592 1173
+ 1345 20
* 245 6598
+ 6599 11
= 6597 6600
all 6601
all 6602
spec 1181 1345 2198
spec 6603 1 6604
spec 6596 57 6605
spec 6591 57 6606
subst 6546 6549 1971 6588 6607
+ 1406 0
= 1969 6609
refl 1969
law 6611
subst 6610 57 4920 4990 6612
= 1969 1167
subst 6614 1406 1406 3413 6612
subst 6544 1969 6545 6613 6615
subst 6544 6545 1971 6608 6616
mp 1972 6543 6617
intro 6618
= 1967 0
s 1351
= 6621 0
spec 1168 1351 2198
subst 6622 1405 1406 2198 6623
= 1967 199
refl 1967
law 6626
subst 6625 1965 1351 2198 6627
subst 6620 6621 1406 6624 6628
mp 1968 6619 6629
intro 6630
= 1965 0
s 1959
= 6633 0
spec 1168 1959 2198
subst 6634 1963 1351 2198 6635
= 1965 199
refl 1965
law 6638
subst 6637 1961 1959 2198 6639
subst 6632 6633 1351 6636 6640
mp 1966 6631 6641
intro 6642
= 1963 0
+ 1959 4920
= 6645 0
+ 1393 1
* 245 6647
+ 6648 1189
= 6649 0
+ 1399 245
= 6651 0
* 245 1397
+ 6653 1
= 6654 0
= 0 1351
refl 1351
law 6657
subst 6656 1351 1351 6658 6658
= 1351 6573
subst 6660 1 1 3299 6658
= 6654 2
= 6653 1183
refl 6653
law 6664
subst 6663 1397 1345 2198 6665
refl 6654
law 6667
subst 6662 6653 1350 6666 6668
subst 6655 1351 1351 6661 6669
subst 6655 1351 1351 6659 6670
spec 1187 1393 2198
subst 6652 6654 1351 6671 6672
+ 1399 1189
+ 1399 0
= 6674 6675
refl 6674
law 6677
subst 6676 1189 245 3047 6678
= 6649 5048
= 6648 1183
spec 3 1393 2198
refl 6648
law 6683
subst 6681 6647 1393 6682 6684
refl 6649
law 6686
subst 6680 6648 1399 6685 6687
subst 6650 6674 6651 6679 6688
subst 6650 6651 1351 6673 6689
+ 1959 4951
+ 6648 275
= 6691 6692
+ 1399 8
+ 6694 4951
+ 6648 11
= 6695 6696
all 6697
+ 6694 1173
+ 1393 20
* 245 6700
+ 6701 11
= 6699 6702
all 6703
all 6704
spec 1181 1393 2198
spec 6705 1 6706
spec 6698 57 6707
spec 6693 57 6708
subst 6646 6649 1351 6690 6709
+ 1959 0
= 1963 6711
refl 1963
law 6713
subst 6712 57 4920 4990 6714
= 1963 1167
refl 1959
law 6717
subst 6716 1959 1959 6718 6714
subst 6644 1963 6645 6715 6719
subst 6644 6645 1351 6710 6720
mp 1964 6643 6721
intro 6722
= 1961 0
s 1400
= 6725 0
spec 1168 1400 2198
subst 6726 1958 1959 2198 6727
= 1961 199
refl 1961
law 6730
subst 6729 1956 1400 2198 6731
subst 6724 6725 1959 6728 6732
mp 1962 6723 6733
intro 6734
= 1958 0
+ 1400 4920
= 6737 0
+ 6648 4925
= 6739 0
= 0 1959
subst 6741 1959 1959 6718 6718
+ 1399 4925
= 6743 6675
refl 6743
law 6745
subst 6744 4925 57 4935 6746
= 6739 4939
refl 6739
law 6749
subst 6748 6648 1399 6685 6750
subst 6740 6743 1959 6747 6751
subst 6740 1959 1959 6742 6752
+ 1400 4951
+ 6648 5
= 6754 6755
spec 6698 1 6707
spec 6756 57 6757
subst 6738 6739 1959 6753 6758
+ 1400 0
= 1958 6760
refl 1958
law 6762
subst 6761 57 4920 4990 6763
= 1958 1167
refl 1400
law 6766
subst 6765 1400 1400 6767 6763
subst 6736 1958 6737 6764 6768
subst 6736 6737 1959 6759 6769
mp 1960 6735 6770
intro 6771
= 1956 0
s 1950
= 6774 0
spec 1168 1950 2198
subst 6775 1954 1400 2198 6776
= 1956 199
refl 1956
law 6779
subst 6778 1952 1950 2198 6780
subst 6773 6774 1400 6777 6781
mp 1957 6772 6782
intro 6783
= 1954 0
+ 1950 4920
= 6786 0
+ 1688 1
* 245 6788
+ 6789 1189
= 6790 0
+ 1944 245
= 6792 0
* 245 1692
+ 6794 1
= 6795 0
= 0 1400
subst 6797 1400 1400 6767 6767
= 1400 6675
subst 6799 1 1 3299 6767
= 6795 2
= 6794 1183
refl 6794
law 6803
subst 6802 1692 1393 2198 6804
refl 6795
law 6806
subst 6801 6794 1399 6805 6807
subst 6796 1400 1400 6800 6808
subst 6796 1400 1400 6798 6809
spec 1187 1688 2198
subst 6793 6795 1400 6810 6811
+ 1944 1189
+ 1944 0
= 6813 6814
refl 6813
law 6816
subst 6815 1189 245 3047 6817
= 6790 5048
= 6789 1183
spec 3 1688 2198
refl 6789
law 6822
subst 6820 6788 1688 6821 6823
refl 6790
law 6825
subst 6819 6789 1944 6824 6826
subst 6791 6813 6792 6818 6827
subst 6791 6792 1400 6812 6828
+ 1950 4951
+ 6789 275
= 6830 6831
+ 1944 8
+ 6833 4951
+ 6789 11
= 6834 6835
all 6836
+ 6833 1173
+ 1688 20
* 245 6839
+ 6840 11
= 6838 6841
all 6842
all 6843
spec 1181 1688 2198
spec 6844 1 6845
spec 6837 57 6846
spec 6832 57 6847
subst 6787 6790 1400 6829 6848
+ 1950 0
= 1954 6850
refl 1954
law 6852
subst 6851 57 4920 4990 6853
= 1954 1167
refl 1950
law 6856
subst 6855 1950 1950 6857 6853
subst 6785 1954 6786 6854 6858
subst 6785 6786 1400 6849 6859
mp 1955 6784 6860
intro 6861
= 1952 0
s 1945
= 6864 0
spec 1168 1945 2198
subst 6865 1949 1950 2198 6866
= 1952 199
refl 1952
law 6869
subst 6868 1947 1945 2198 6870
subst 6863 6864 1950 6867 6871
mp 1953 6862 6872
intro 6873
= 1949 0
+ 1945 4920
= 6876 0
+ 6789 4925
= 6878 0
= 0 1950
subst 6880 1950 1950 6857 6857
+ 1944 4925
= 6882 6814
refl 6882
law 6884
subst 6883 4925 57 4935 6885
= 6878 4939
refl 6878
law 6888
subst 6887 6789 1944 6824 6889
subst 6879 6882 1950 6886 6890
subst 6879 1950 1950 6881 6891
+ 1945 4951
+ 6789 5
= 6893 6894
spec 6837 1 6846
spec 6895 57 6896
subst 6877 6878 1950 6892 6897
+ 1945 0
= 1949 6899
refl 1949
law 6901
subst 6900 57 4920 4990 6902
= 1949 1167
refl 1945
law 6905
subst 6904 1945 1945 6906 6902
subst 6875 1949 6876 6903 6907
subst 6875 6876 1950 6898 6908
mp 1951 6874 6909
intro 6910
= 1947 0
s 1939
= 6913 0
spec 1168 1939 2198
subst 6914 1943 1945 2198 6915
= 1947 199
refl 1947
law 6918
subst 6917 1941 1939 2198 6919
subst 6912 6913 1945 6916 6920
mp 1948 6911 6921
intro 6922
= 1943 0
+ 1939 4920
= 6925 0
+ 1342 1
* 245 6927
+ 6928 1189
= 6929 0
+ 1933 245
= 6931 0
* 245 1687
+ 6933 1
= 6934 0
= 0 1945
subst 6936 1945 1945 6906 6906
= 1945 6814
subst 6938 1 1 3299 6906
= 6934 2
= 6933 1183
refl 6933
law 6942
subst 6941 1687 1688 2198 6943
refl 6934
law 6945
subst 6940 6933 1944 6944 6946
subst 6935 1945 1945 6939 6947
subst 6935 1945 1945 6937 6948
spec 1187 1342 2198
subst 6932 6934 1945 6949 6950
+ 1933 1189
+ 1933 0
= 6952 6953
refl 6952
law 6955
subst 6954 1189 245 3047 6956
= 6929 5048
= 6928 1183
spec 3 1342 2198
refl 6928
law 6961
subst 6959 6927 1342 6960 6962
refl 6929
law 6964
subst 6958 6928 1933 6963 6965
subst 6930 6952 6931 6957 6966
subst 6930 6931 1945 6951 6967
+ 1939 4951
+ 6928 275
= 6969 6970
+ 1933 8
+ 6972 4951
+ 6928 11
= 6973 6974
all 6975
+ 6972 1173
+ 1342 20
* 245 6978
+ 6979 11
= 6977 6980
all 6981
all 6982
spec 1181 1342 2198
spec 6983 1 6984
spec 6976 57 6985
spec 6971 57 6986
subst 6926 6929 1945 6968 6987
+ 1939 0
= 1943 6989
refl 1943
law 6991
subst 6990 57 4920 4990 6992
= 1943 1167
refl 1939
law 6995
subst 6994 1939 1939 6996 6992
subst 6924 1943 6925 6993 6997
subst 6924 6925 1945 6988 6998
mp 1946 6923 6999
intro 7000
= 1941 0
s 1934
= 7003 0
spec 1168 1934 2198
subst 7004 1938 1939 2198 7005
= 1941 199
refl 1941
law 7008
subst 7007 1936 1934 2198 7009
subst 7002 7003 1939 7006 7010
mp 1942 7001 7011
intro 7012
= 1938 0
+ 1934 4920
= 7015 0
+ 6928 4925
= 7017 0
= 0 1939
subst 7019 1939 1939 6996 6996
+ 1933 4925
= 7021 6953
refl 7021
law 7023
subst 7022 4925 57 4935 7024
= 7017 4939
refl 7017
law 7027
subst 7026 6928 1933 6963 7028
subst 7018 7021 1939 7025 7029
subst 7018 1939 1939 7020 7030
+ 1934 4951
+ 6928 5
= 7032 7033
spec 6976 1 6985
spec 7034 57 7035
subst 7016 7017 1939 7031 7036
+ 1934 0
= 1938 7038
refl 1938
law 7040
subst 7039 57 4920 4990 7041
= 1938 1167
refl 1934
law 7044
subst 7043 1934 1934 7045 7041
subst 7014 1938 7015 7042 7046
subst 7014 7015 1939 7037 7047
mp 1940 7013 7048
intro 7049
= 1936 0
s 1928
= 7052 0
spec 1168 1928 2198
subst 7053 1932 1934 2198 7054
= 1936 199
refl 1936
law 7057
subst 7056 1930 1928 2198 7058
subst 7051 7052 1934 7055 7059
mp 1937 7050 7060
intro 7061
= 1932 0
+ 1928 4920
= 7064 0
+ 1679 1
* 245 7066
+ 7067 1189
= 7068 0
+ 1922 245
= 7070 0
* 245 1683
+ 7072 1
= 7073 0
= 0 1934
subst 7075 1934 1934 7045 7045
= 1934 6953
subst 7077 1 1 3299 7045
= 7073 2
= 7072 1183
refl 7072
law 7081
subst 7080 1683 1342 2198 7082
refl 7073
law 7084
subst 7079 7072 1933 7083 7085
subst 7074 1934 1934 7078 7086
subst 7074 1934 1934 7076 7087
spec 1187 1679 2198
subst 7071 7073 1934 7088 7089
+ 1922 1189
+ 1922 0
= 7091 7092
refl 7091
law 7094
subst 7093 1189 245 3047 7095
= 7068 5048
= 7067 1183
spec 3 1679 2198
refl 7067
law 7100
subst 7098 7066 1679 7099 7101
refl 7068
law 7103
subst 7097 7067 1922 7102 7104
subst 7069 7091 7070 7096 7105
subst 7069 7070 1934 7090 7106
+ 1928 4951
+ 7067 275
= 7108 7109
+ 1922 8
+ 7111 4951
+ 7067 11
= 7112 7113
all 7114
+ 7111 1173
+ 1679 20
* 245 7117
+ 7118 11
= 7116 7119
all 7120
all 7121
spec 1181 1679 2198
spec 7122 1 7123
spec 7115 57 7124
spec 7110 57 7125
subst 7065 7068 1934 7107 7126
+ 1928 0
= 1932 7128
refl 1932
law 7130
subst 7129 57 4920 4990 7131
= 1932 1167
refl 1928
law 7134
subst 7133 1928 1928 7135 7131
subst 7063 1932 7064 7132 7136
subst 7063 7064 1934 7127 7137
mp 1935 7062 7138
intro 7139
= 1930 0
s 1923
= 7142 0
spec 1168 1923 2198
subst 7143 1927 1928 2198 7144
= 1930 199
refl 1930
law 7147
subst 7146 1925 1923 2198 7148
subst 7141 7142 1928 7145 7149
mp 1931 7140 7150
intro 7151
= 1927 0
+ 1923 4920
= 7154 0
+ 7067 4925
= 7156 0
= 0 1928
subst 7158 1928 1928 7135 7135
+ 1922 4925
= 7160 7092
refl 7160
law 7162
subst 7161 4925 57 4935 7163
= 7156 4939
refl 7156
law 7166
subst 7165 7067 1922 7102 7167
subst 7157 7160 1928 7164 7168
subst 7157 1928 1928 7159 7169
+ 1923 4951
+ 7067 5
= 7171 7172
spec 7115 1 7124
spec 7173 57 7174
subst 7155 7156 1928 7170 7175
+ 1923 0
= 1927 7177
refl 1927
law 7179
subst 7178 57 4920 4990 7180
= 1927 1167
refl 1923
law 7183
subst 7182 1923 1923 7184 7180
subst 7153 1927 7154 7181 7185
subst 7153 7154 1928 7176 7186
mp 1929 7152 7187
intro 7188
= 1925 0
s 1917
= 7191 0
spec 1168 1917 2198
subst 7192 1921 1923 2198 7193
= 1925 199
refl 1925
law 7196
subst 7195 1919 1917 2198 7197
subst 7190 7191 1923 7194 7198
mp 1926 7189 7199
intro 7200
= 1921 0
+ 1917 4920
= 7203 0
+ 1674 1
* 245 7205
+ 7206 1189
= 7207 0
+ 1911 245
= 7209 0
* 245 1678
+ 7211 1
= 7212 0
= 0 1923
subst 7214 1923 1923 7184 7184
= 1923 7092
subst 7216 1 1 3299 7184
= 7212 2
= 7211 1183
refl 7211
law 7220
subst 7219 1678 1679 2198 7221
refl 7212
law 7223
subst 7218 7211 1922 7222 7224
subst 7213 1923 1923 7217 7225
subst 7213 1923 1923 7215 7226
spec 1187 1674 2198
subst 7210 7212 1923 7227 7228
+ 1911 1189
+ 1911 0
= 7230 7231
refl 7230
law 7233
subst 7232 1189 245 3047 7234
= 7207 5048
= 7206 1183
spec 3 1674 2198
refl 7206
law 7239
subst 7237 7205 1674 7238 7240
refl 7207
law 7242
subst 7236 7206 1911 7241 7243
subst 7208 7230 7209 7235 7244
subst 7208 7209 1923 7229 7245
+ 1917 4951
+ 7206 275
= 7247 7248
+ 1911 8
+ 7250 4951
+ 7206 11
= 7251 7252
all 7253
+ 7250 1173
+ 1674 20
* 245 7256
+ 7257 11
= 7255 7258
all 7259
all 7260
spec 1181 1674 2198
spec 7261 1 7262
spec 7254 57 7263
spec 7249 57 7264
subst 7204 7207 1923 7246 7265
+ 1917 0
= 1921 7267
refl 1921
law 7269
subst 7268 57 4920 4990 7270
= 1921 1167
refl 1917
law 7273
subst 7272 1917 1917 7274 7270
subst 7202 1921 7203 7271 7275
subst 7202 7203 1923 7266 7276
mp 1924 7201 7277
intro 7278
= 1919 0
s 1912
= 7281 0
spec 1168 1912 2198
subst 7282 1916 1917 2198 7283
= 1919 199
refl 1919
law 7286
subst 7285 1914 1912 2198 7287
subst 7280 7281 1917 7284 7288
mp 1920 7279 7289
intro 7290
= 1916 0
+ 1912 4920
= 7293 0
+ 7206 4925
= 7295 0
= 0 1917
subst 7297 1917 1917 7274 7274
+ 1911 4925
= 7299 7231
refl 7299
law 7301
subst 7300 4925 57 4935 7302
= 7295 4939
refl 7295
law 7305
subst 7304 7206 1911 7241 7306
subst 7296 7299 1917 7303 7307
subst 7296 1917 1917 7298 7308
+ 1912 4951
+ 7206 5
= 7310 7311
spec 7254 1 7263
spec 7312 57 7313
subst 7294 7295 1917 7309 7314
+ 1912 0
= 1916 7316
refl 1916
law 7318
subst 7317 57 4920 4990 7319
= 1916 1167
refl 1912
law 7322
subst 7321 1912 1912 7323 7319
subst 7292 1916 7293 7320 7324
subst 7292 7293 1917 7315 7325
mp 1918 7291 7326
intro 7327
= 1914 0
s 1906
= 7330 0
spec 1168 1906 2198
subst 7331 1910 1912 2198 7332
= 1914 199
refl 1914
law 7335
subst 7334 1908 1906 2198 7336
subst 7329 7330 1912 7333 7337
mp 1915 7328 7338
intro 7339
= 1910 0
+ 1906 4920
= 7342 0
+ 1668 1
* 245 7344
+ 7345 1189
= 7346 0
+ 1900 245
= 7348 0
* 245 1672
+ 7350 1
= 7351 0
= 0 1912
subst 7353 1912 1912 7323 7323
= 1912 7231
subst 7355 1 1 3299 7323
= 7351 2
= 7350 1183
refl 7350
law 7359
subst 7358 1672 1674 2198 7360
refl 7351
law 7362
subst 7357 7350 1911 7361 7363
subst 7352 1912 1912 7356 7364
subst 7352 1912 1912 7354 7365
spec 1187 1668 2198
subst 7349 7351 1912 7366 7367
+ 1900 1189
+ 1900 0
= 7369 7370
refl 7369
law 7372
subst 7371 1189 245 3047 7373
= 7346 5048
= 7345 1183
spec 3 1668 2198
refl 7345
law 7378
subst 7376 7344 1668 7377 7379
refl 7346
law 7381
subst 7375 7345 1900 7380 7382
subst 7347 7369 7348 7374 7383
subst 7347 7348 1912 7368 7384
+ 1906 4951
+ 7345 275
= 7386 7387
+ 1900 8
+ 7389 4951
+ 7345 11
= 7390 7391
all 7392
+ 7389 1173
+ 1668 20
* 245 7395
+ 7396 11
= 7394 7397
all 7398
all 7399
spec 1181 1668 2198
spec 7400 1 7401
spec 7393 57 7402
spec 7388 57 7403
subst 7343 7346 1912 7385 7404
+ 1906 0
= 1910 7406
refl 1910
law 7408
subst 7407 57 4920 4990 7409
= 1910 1167
refl 1906
law 7412
subst 7411 1906 1906 7413 7409
subst 7341 1910 7342 7410 7414
subst 7341 7342 1912 7405 7415
mp 1913 7340 7416
intro 7417
= 1908 0
s 1901
= 7420 0
spec 1168 1901 2198
subst 7421 1905 1906 2198 7422
= 1908 199
refl 1908
law 7425
subst 7424 1903 1901 2198 7426
subst 7419 7420 1906 7423 7427
mp 1909 7418 7428
intro 7429
= 1905 0
+ 1901 4920
= 7432 0
+ 7345 4925
= 7434 0
= 0 1906
subst 7436 1906 1906 7413 7413
+ 1900 4925
= 7438 7370
refl 7438
law 7440
subst 7439 4925 57 4935 7441
= 7434 4939
refl 7434
law 7444
subst 7443 7345 1900 7380 7445
subst 7435 7438 1906 7442 7446
subst 7435 1906 1906 7437 7447
+ 1901 4951
+ 7345 5
= 7449 7450
spec 7393 1 7402
spec 7451 57 7452
subst 7433 7434 1906 7448 7453
+ 1901 0
= 1905 7455
refl 1905
law 7457
subst 7456 57 4920 4990 7458
= 1905 1167
refl 1901
law 7461
subst 7460 1901 1901 7462 7458
subst 7431 1905 7432 7459 7463
subst 7431 7432 1906 7454 7464
mp 1907 7430 7465
intro 7466
= 1903 0
s 1895
= 7469 0
spec 1168 1895 2198
subst 7470 1899 1901 2198 7471
= 1903 199
refl 1903
law 7474
subst 7473 1897 1895 2198 7475
subst 7468 7469 1901 7472 7476
mp 1904 7467 7477
intro 7478
= 1899 0
+ 1895 4920
= 7481 0
+ 1663 1
* 245 7483
+ 7484 1189
= 7485 0
+ 1889 245
= 7487 0
* 245 1667
+ 7489 1
= 7490 0
= 0 1901
subst 7492 1901 1901 7462 7462
= 1901 7370
subst 7494 1 1 3299 7462
= 7490 2
= 7489 1183
refl 7489
law 7498
subst 7497 1667 1668 2198 7499
refl 7490
law 7501
subst 7496 7489 1900 7500 7502
subst 7491 1901 1901 7495 7503
subst 7491 1901 1901 7493 7504
spec 1187 1663 2198
subst 7488 7490 1901 7505 7506
+ 1889 1189
+ 1889 0
= 7508 7509
refl 7508
law 7511
subst 7510 1189 245 3047 7512
= 7485 5048
= 7484 1183
spec 3 1663 2198
refl 7484
law 7517
subst 7515 7483 1663 7516 7518
refl 7485
law 7520
subst 7514 7484 1889 7519 7521
subst 7486 7508 7487 7513 7522
subst 7486 7487 1901 7507 7523
+ 1895 4951
+ 7484 275
= 7525 7526
+ 1889 8
+ 7528 4951
+ 7484 11
= 7529 7530
all 7531
+ 7528 1173
+ 1663 20
* 245 7534
+ 7535 11
= 7533 7536
all 7537
all 7538
spec 1181 1663 2198
spec 7539 1 7540
spec 7532 57 7541
spec 7527 57 7542
subst 7482 7485 1901 7524 7543
+ 1895 0
= 1899 7545
refl 1899
law 7547
subst 7546 57 4920 4990 7548
= 1899 1167
refl 1895
law 7551
subst 7550 1895 1895 7552 7548
subst 7480 1899 7481 7549 7553
subst 7480 7481 1901 7544 7554
mp 1902 7479 7555
intro 7556
= 1897 0
s 1890
= 7559 0
spec 1168 1890 2198
subst 7560 1894 1895 2198 7561
= 1897 199
refl 1897
law 7564
subst 7563 1892 1890 2198 7565
subst 7558 7559 1895 7562 7566
mp 1898 7557 7567
intro 7568
= 1894 0
+ 1890 4920
= 7571 0
+ 7484 4925
= 7573 0
= 0 1895
subst 7575 1895 1895 7552 7552
+ 1889 4925
= 7577 7509
refl 7577
law 7579
subst 7578 4925 57 4935 7580
= 7573 4939
refl 7573
law 7583
subst 7582 7484 1889 7519 7584
subst 7574 7577 1895 7581 7585
subst 7574 1895 1895 7576 7586
+ 1890 4951
+ 7484 5
= 7588 7589
spec 7532 1 7541
spec 7590 57 7591
subst 7572 7573 1895 7587 7592
+ 1890 0
= 1894 7594
refl 1894
law 7596
subst 7595 57 4920 4990 7597
= 1894 1167
refl 1890
law 7600
subst 7599 1890 1890 7601 7597
subst 7570 1894 7571 7598 7602
subst 7570 7571 1895 7593 7603
mp 1896 7569 7604
intro 7605
= 1892 0
s 1884
= 7608 0
spec 1168 1884 2198
subst 7609 1888 1890 2198 7610
= 1892 199
refl 1892
law 7613
subst 7612 1886 1884 2198 7614
subst 7607 7608 1890 7611 7615
mp 1893 7606 7616
intro 7617
= 1888 0
+ 1884 4920
= 7620 0
+ 1657 1
* 245 7622
+ 7623 1189
= 7624 0
+ 1878 245
= 7626 0
* 245 1661
+ 7628 1
= 7629 0
= 0 1890
subst 7631 1890 1890 7601 7601
= 1890 7509
subst 7633 1 1 3299 7601
= 7629 2
= 7628 1183
refl 7628
law 7637
subst 7636 1661 1663 2198 7638
refl 7629
law 7640
subst 7635 7628 1889 7639 7641
subst 7630 1890 1890 7634 7642
subst 7630 1890 1890 7632 7643
spec 1187 1657 2198
subst 7627 7629 1890 7644 7645
+ 1878 1189
+ 1878 0
= 7647 7648
refl 7647
law 7650
subst 7649 1189 245 3047 7651
= 7624 5048
= 7623 1183
spec 3 1657 2198
refl 7623
law 7656
subst 7654 7622 1657 7655 7657
refl 7624
law 7659
subst 7653 7623 1878 7658 7660
subst 7625 7647 7626 7652 7661
subst 7625 7626 1890 7646 7662
+ 1884 4951
+ 7623 275
= 7664 7665
+ 1878 8
+ 7667 4951
+ 7623 11
= 7668 7669
all 7670
+ 7667 1173
+ 1657 20
* 245 7673
+ 7674 11
= 7672 7675
all 7676
all 7677
spec 1181 1657 2198
spec 7678 1 7679
spec 7671 57 7680
spec 7666 57 7681
subst 7621 7624 1890 7663 7682
+ 1884 0
= 1888 7684
refl 1888
law 7686
subst 7685 57 4920 4990 7687
= 1888 1167
refl 1884
law 7690
subst 7689 1884 1884 7691 7687
subst 7619 1888 7620 7688 7692
subst 7619 7620 1890 7683 7693
mp 1891 7618 7694
intro 7695
= 1886 0
s 1879
= 7698 0
spec 1168 1879 2198
subst 7699 1883 1884 2198 7700
= 1886 199
refl 1886
law 7703
subst 7702 1881 1879 2198 7704
subst 7697 7698 1884 7701 7705
mp 1887 7696 7706
intro 7707
= 1883 0
+ 1879 4920
= 7710 0
+ 7623 4925
= 7712 0
= 0 1884
subst 7714 1884 1884 7691 7691
+ 1878 4925
= 7716 7648
refl 7716
law 7718
subst 7717 4925 57 4935 7719
= 7712 4939
refl 7712
law 7722
subst 7721 7623 1878 7658 7723
subst 7713 7716 1884 7720 7724
subst 7713 1884 1884 7715 7725
+ 1879 4951
+ 7623 5
= 7727 7728
spec 7671 1 7680
spec 7729 57 7730
subst 7711 7712 1884 7726 7731
+ 1879 0
= 1883 7733
refl 1883
law 7735
subst 7734 57 4920 4990 7736
= 1883 1167
refl 1879
law 7739
subst 7738 1879 1879 7740 7736
subst 7709 1883 7710 7737 7741
subst 7709 7710 1884 7732 7742
mp 1885 7708 7743
intro 7744
= 1881 0
s 1873
= 7747 0
spec 1168 1873 2198
subst 7748 1877 1879 2198 7749
= 1881 199
refl 1881
law 7752
subst 7751 1875 1873 2198 7753
subst 7746 7747 1879 7750 7754
mp 1882 7745 7755
intro 7756
= 1877 0
+ 1873 4920
= 7759 0
+ 1652 1
* 245 7761
+ 7762 1189
= 7763 0
+ 1867 245
= 7765 0
* 245 1656
+ 7767 1
= 7768 0
= 0 1879
subst 7770 1879 1879 7740 7740
= 1879 7648
subst 7772 1 1 3299 7740
= 7768 2
= 7767 1183
refl 7767
law 7776
subst 7775 1656 1657 2198 7777
refl 7768
law 7779
subst 7774 7767 1878 7778 7780
subst 7769 1879 1879 7773 7781
subst 7769 1879 1879 7771 7782
spec 1187 1652 2198
subst 7766 7768 1879 7783 7784
+ 1867 1189
+ 1867 0
= 7786 7787
refl 7786
law 7789
subst 7788 1189 245 3047 7790
= 7763 5048
= 7762 1183
spec 3 1652 2198
refl 7762
law 7795
subst 7793 7761 1652 7794 7796
refl 7763
law 7798
subst 7792 7762 1867 7797 7799
subst 7764 7786 7765 7791 7800
subst 7764 7765 1879 7785 7801
+ 1873 4951
+ 7762 275
= 7803 7804
+ 1867 8
+ 7806 4951
+ 7762 11
= 7807 7808
all 7809
+ 7806 1173
+ 1652 20
* 245 7812
+ 7813 11
= 7811 7814
all 7815
all 7816
spec 1181 1652 2198
spec 7817 1 7818
spec 7810 57 7819
spec 7805 57 7820
subst 7760 7763 1879 7802 7821
+ 1873 0
= 1877 7823
refl 1877
law 7825
subst 7824 57 4920 4990 7826
= 1877 1167
refl 1873
law 7829
subst 7828 1873 1873 7830 7826
subst 7758 1877 7759 7827 7831
subst 7758 7759 1879 7822 7832
mp 1880 7757 7833
intro 7834
= 1875 0
s 1868
= 7837 0
spec 1168 1868 2198
subst 7838 1872 1873 2198 7839
= 1875 199
refl 1875
law 7842
subst 7841 1870 1868 2198 7843
subst 7836 7837 1873 7840 7844
mp 1876 7835 7845
intro 7846
= 1872 0
+ 1868 4920
= 7849 0
+ 7762 4925
= 7851 0
= 0 1873
subst 7853 1873 1873 7830 7830
+ 1867 4925
= 7855 7787
refl 7855
law 7857
subst 7856 4925 57 4935 7858
= 7851 4939
refl 7851
law 7861
subst 7860 7762 1867 7797 7862
subst 7852 7855 1873 7859 7863
subst 7852 1873 1873 7854 7864
+ 1868 4951
+ 7762 5
= 7866 7867
spec 7810 1 7819
spec 7868 57 7869
subst 7850 7851 1873 7865 7870
+ 1868 0
= 1872 7872
refl 1872
law 7874
subst 7873 57 4920 4990 7875
= 1872 1167
refl 1868
law 7878
subst 7877 1868 1868 7879 7875
subst 7848 1872 7849 7876 7880
subst 7848 7849 1873 7871 7881
mp 1874 7847 7882
intro 7883
= 1870 0
s 1862
= 7886 0
spec 1168 1862 2198
subst 7887 1866 1868 2198 7888
= 1870 199
refl 1870
law 7891
subst 7890 1864 1862 2198 7892
subst 7885 7886 1868 7889 7893
mp 1871 7884 7894
intro 7895
= 1866 0
+ 1862 4920
= 7898 0
+ 1646 1
* 245 7900
+ 7901 1189
= 7902 0
+ 1856 245
= 7904 0
* 245 1650
+ 7906 1
= 7907 0
= 0 1868
subst 7909 1868 1868 7879 7879
= 1868 7787
subst 7911 1 1 3299 7879
= 7907 2
= 7906 1183
refl 7906
law 7915
subst 7914 1650 1652 2198 7916
refl 7907
law 7918
subst 7913 7906 1867 7917 7919
subst 7908 1868 1868 7912 7920
subst 7908 1868 1868 7910 7921
spec 1187 1646 2198
subst 7905 7907 1868 7922 7923
+ 1856 1189
+ 1856 0
= 7925 7926
refl 7925
law 7928
subst 7927 1189 245 3047 7929
= 7902 5048
= 7901 1183
spec 3 1646 2198
refl 7901
law 7934
subst 7932 7900 1646 7933 7935
refl 7902
law 7937
subst 7931 7901 1856 7936 7938
subst 7903 7925 7904 7930 7939
subst 7903 7904 1868 7924 7940
+ 1862 4951
+ 7901 275
= 7942 7943
+ 1856 8
+ 7945 4951
+ 7901 11
= 7946 7947
all 7948
+ 7945 1173
+ 1646 20
* 245 7951
+ 7952 11
= 7950 7953
all 7954
all 7955
spec 1181 1646 2198
spec 7956 1 7957
spec 7949 57 7958
spec 7944 57 7959
subst 7899 7902 1868 7941 7960
+ 1862 0
= 1866 7962
refl 1866
law 7964
subst 7963 57 4920 4990 7965
= 1866 1167
refl 1862
law 7968
subst 7967 1862 1862 7969 7965
subst 7897 1866 7898 7966 7970
subst 7897 7898 1868 7961 7971
mp 1869 7896 7972
intro 7973
= 1864 0
s 1857
= 7976 0
spec 1168 1857 2198
subst 7977 1861 1862 2198 7978
= 1864 199
refl 1864
law 7981
subst 7980 1859 1857 2198 7982
subst 7975 7976 1862 7979 7983
mp 1865 7974 7984
intro 7985
= 1861 0
+ 1857 4920
= 7988 0
+ 7901 4925
= 7990 0
= 0 1862
subst 7992 1862 1862 7969 7969
+ 1856 4925
= 7994 7926
refl 7994
law 7996
subst 7995 4925 57 4935 7997
= 7990 4939
refl 7990
law 8000
subst 7999 7901 1856 7936 8001
subst 7991 7994 1862 7998 8002
subst 7991 1862 1862 7993 8003
+ 1857 4951
+ 7901 5
= 8005 8006
spec 7949 1 7958
spec 8007 57 8008
subst 7989 7990 1862 8004 8009
+ 1857 0
= 1861 8011
refl 1861
law 8013
subst 8012 57 4920 4990 8014
= 1861 1167
refl 1857
law 8017
subst 8016 1857 1857 8018 8014
subst 7987 1861 7988 8015 8019
subst 7987 7988 1862 8010 8020
mp 1863 7986 8021
intro 8022
= 1859 0
s 1851
= 8025 0
spec 1168 1851 2198
subst 8026 1855 1857 2198 8027
= 1859 199
refl 1859
law 8030
subst 8029 1853 1851 2198 8031
subst 8024 8025 1857 8028 8032
mp 1860 8023 8033
intro 8034
= 1855 0
+ 1851 4920
= 8037 0
+ 1641 1
* 245 8039
+ 8040 1189
= 8041 0
+ 1845 245
= 8043 0
* 245 1645
+ 8045 1
= 8046 0
= 0 1857
subst 8048 1857 1857 8018 8018
= 1857 7926
subst 8050 1 1 3299 8018
= 8046 2
= 8045 1183
refl 8045
law 8054
subst 8053 1645 1646 2198 8055
refl 8046
law 8057
subst 8052 8045 1856 8056 8058
subst 8047 1857 1857 8051 8059
subst 8047 1857 1857 8049 8060
spec 1187 1641 2198
subst 8044 8046 1857 8061 8062
+ 1845 1189
+ 1845 0
= 8064 8065
refl 8064
law 8067
subst 8066 1189 245 3047 8068
= 8041 5048
= 8040 1183
spec 3 1641 2198
refl 8040
law 8073
subst 8071 8039 1641 8072 8074
refl 8041
law 8076
subst 8070 8040 1845 8075 8077
subst 8042 8064 8043 8069 8078
subst 8042 8043 1857 8063 8079
+ 1851 4951
+ 8040 275
= 8081 8082
+ 1845 8
+ 8084 4951
+ 8040 11
= 8085 8086
all 8087
+ 8084 1173
+ 1641 20
* 245 8090
+ 8091 11
= 8089 8092
all 8093
all 8094
spec 1181 1641 2198
spec 8095 1 8096
spec 8088 57 8097
spec 8083 57 8098
subst 8038 8041 1857 8080 8099
+ 1851 0
= 1855 8101
refl 1855
law 8103
subst 8102 57 4920 4990 8104
= 1855 1167
refl 1851
law 8107
subst 8106 1851 1851 8108 8104
subst 8036 1855 8037 8105 8109
subst 8036 8037 1857 8100 8110
mp 1858 8035 8111
intro 8112
= 1853 0
s 1846
= 8115 0
spec 1168 1846 2198
subst 8116 1850 1851 2198 8117
= 1853 199
refl 1853
law 8120
subst 8119 1848 1846 2198 8121
subst 8114 8115 1851 8118 8122
mp 1854 8113 8123
intro 8124
= 1850 0
+ 1846 4920
= 8127 0
+ 8040 4925
= 8129 0
= 0 1851
subst 8131 1851 1851 8108 8108
+ 1845 4925
= 8133 8065
refl 8133
law 8135
subst 8134 4925 57 4935 8136
= 8129 4939
refl 8129
law 8139
subst 8138 8040 1845 8075 8140
subst 8130 8133 1851 8137 8141
subst 8130 1851 1851 8132 8142
+ 1846 4951
+ 8040 5
= 8144 8145
spec 8088 1 8097
spec 8146 57 8147
subst 8128 8129 1851 8143 8148
+ 1846 0
= 1850 8150
refl 1850
law 8152
subst 8151 57 4920 4990 8153
= 1850 1167
refl 1846
law 8156
subst 8155 1846 1846 8157 8153
subst 8126 1850 8127 8154 8158
subst 8126 8127 1851 8149 8159
mp 1852 8125 8160
intro 8161
= 1848 0
s 1840
= 8164 0
spec 1168 1840 2198
subst 8165 1844 1846 2198 8166
= 1848 199
refl 1848
law 8169
subst 8168 1842 1840 2198 8170
subst 8163 8164 1846 8167 8171
mp 1849 8162 8172
intro 8173
= 1844 0
+ 1840 4920
= 8176 0
+ 1635 1
* 245 8178
+ 8179 1189
= 8180 0
+ 1834 245
= 8182 0
* 245 1639
+ 8184 1
= 8185 0
= 0 1846
subst 8187 1846 1846 8157 8157
= 1846 8065
subst 8189 1 1 3299 8157
= 8185 2
= 8184 1183
refl 8184
law 8193
subst 8192 1639 1641 2198 8194
refl 8185
law 8196
subst 8191 8184 1845 8195 8197
subst 8186 1846 1846 8190 8198
subst 8186 1846 1846 8188 8199
spec 1187 1635 2198
subst 8183 8185 1846 8200 8201
+ 1834 1189
+ 1834 0
= 8203 8204
refl 8203
law 8206
subst 8205 1189 245 3047 8207
= 8180 5048
= 8179 1183
spec 3 1635 2198
refl 8179
law 8212
subst 8210 8178 1635 8211 8213
refl 8180
law 8215
subst 8209 8179 1834 8214 8216
subst 8181 8203 8182 8208 8217
subst 8181 8182 1846 8202 8218
+ 1840 4951
+ 8179 275
= 8220 8221
+ 1834 8
+ 8223 4951
+ 8179 11
= 8224 8225
all 8226
+ 8223 1173
+ 1635 20
* 245 8229
+ 8230 11
= 8228 8231
all 8232
all 8233
spec 1181 1635 2198
spec 8234 1 8235
spec 8227 57 8236
spec 8222 57 8237
subst 8177 8180 1846 8219 8238
+ 1840 0
= 1844 8240
refl 1844
law 8242
subst 8241 57 4920 4990 8243
= 1844 1167
refl 1840
law 8246
subst 8245 1840 1840 8247 8243
subst 8175 1844 8176 8244 8248
subst 8175 8176 1846 8239 8249
mp 1847 8174 8250
intro 8251
= 1842 0
s 1835
= 8254 0
spec 1168 1835 2198
subst 8255 1839 1840 2198 8256
= 1842 199
refl 1842
law 8259
subst 8258 1837 1835 2198 8260
subst 8253 8254 1840 8257 8261
mp 1843 8252 8262
intro 8263
= 1839 0
+ 1835 4920
= 8266 0
+ 8179 4925
= 8268 0
= 0 1840
subst 8270 1840 1840 8247 8247
+ 1834 4925
= 8272 8204
refl 8272
law 8274
subst 8273 4925 57 4935 8275
= 8268 4939
refl 8268
law 8278
subst 8277 8179 1834 8214 8279
subst 8269 8272 1840 8276 8280
subst 8269 1840 1840 8271 8281
+ 1835 4951
+ 8179 5
= 8283 8284
spec 8227 1 8236
spec 8285 57 8286
subst 8267 8268 1840 8282 8287
+ 1835 0
= 1839 8289
refl 1839
law 8291
subst 8290 57 4920 4990 8292
= 1839 1167
refl 1835
law 8295
subst 8294 1835 1835 8296 8292
subst 8265 1839 8266 8293 8297
subst 8265 8266 1840 8288 8298
mp 1841 8264 8299
intro 8300
= 1837 0
s 1829
= 8303 0
spec 1168 1829 2198
subst 8304 1833 1835 2198 8305
= 1837 199
refl 1837
law 8308
subst 8307 1831 1829 2198 8309
subst 8302 8303 1835 8306 8310
mp 1838 8301 8311
intro 8312
= 1833 0
+ 1829 4920
= 8315 0
+ 1630 1
* 245 8317
+ 8318 1189
= 8319 0
+ 1823 245
= 8321 0
* 245 1634
+ 8323 1
= 8324 0
= 0 1835
subst 8326 1835 1835 8296 8296
= 1835 8204
subst 8328 1 1 3299 8296
= 8324 2
= 8323 1183
refl 8323
law 8332
subst 8331 1634 1635 2198 8333
refl 8324
law 8335
subst 8330 8323 1834 8334 8336
subst 8325 1835 1835 8329 8337
subst 8325 1835 1835 8327 8338
spec 1187 1630 2198
subst 8322 8324 1835 8339 8340
+ 1823 1189
+ 1823 0
= 8342 8343
refl 8342
law 8345
subst 8344 1189 245 3047 8346
= 8319 5048
= 8318 1183
spec 3 1630 2198
refl 8318
law 8351
subst 8349 8317 1630 8350 8352
refl 8319
law 8354
subst 8348 8318 1823 8353 8355
subst 8320 8342 8321 8347 8356
subst 8320 8321 1835 8341 8357
+ 1829 4951
+ 8318 275
= 8359 8360
+ 1823 8
+ 8362 4951
+ 8318 11
= 8363 8364
all 8365
+ 8362 1173
+ 1630 20
* 245 8368
+ 8369 11
= 8367 8370
all 8371
all 8372
spec 1181 1630 2198
spec 8373 1 8374
spec 8366 57 8375
spec 8361 57 8376
subst 8316 8319 1835 8358 8377
+ 1829 0
= 1833 8379
refl 1833
law 8381
subst 8380 57 4920 4990 8382
= 1833 1167
refl 1829
law 8385
subst 8384 1829 1829 8386 8382
subst 8314 1833 8315 8383 8387
subst 8314 8315 1835 8378 8388
mp 1836 8313 8389
intro 8390
= 1831 0
s 1824
= 8393 0
spec 1168 1824 2198
subst 8394 1828 1829 2198 8395
= 1831 199
refl 1831
law 8398
subst 8397 1826 1824 2198 8399
subst 8392 8393 1829 8396 8400
mp 1832 8391 8401
intro 8402
= 1828 0
+ 1824 4920
= 8405 0
+ 8318 4925
= 8407 0
= 0 1829
subst 8409 1829 1829 8386 8386
+ 1823 4925
= 8411 8343
refl 8411
law 8413
subst 8412 4925 57 4935 8414
= 8407 4939
refl 8407
law 8417
subst 8416 8318 1823 8353 8418
subst 8408 8411 1829 8415 8419
subst 8408 1829 1829 8410 8420
+ 1824 4951
+ 8318 5
= 8422 8423
spec 8366 1 8375
spec 8424 57 8425
subst 8406 8407 1829 8421 8426
+ 1824 0
= 1828 8428
refl 1828
law 8430
subst 8429 57 4920 4990 8431
= 1828 1167
refl 1824
law 8434
subst 8433 1824 1824 8435 8431
subst 8404 1828 8405 8432 8436
subst 8404 8405 1829 8427 8437
mp 1830 8403 8438
intro 8439
= 1826 0
s 1818
= 8442 0
spec 1168 1818 2198
subst 8443 1822 1824 2198 8444
= 1826 199
refl 1826
law 8447
subst 8446 1820 1818 2198 8448
subst 8441 8442 1824 8445 8449
mp 1827 8440 8450
intro 8451
= 1822 0
+ 1818 4920
= 8454 0
+ 1624 1
* 245 8456
+ 8457 1189
= 8458 0
+ 1812 245
= 8460 0
* 245 1628
+ 8462 1
= 8463 0
= 0 1824
subst 8465 1824 1824 8435 8435
= 1824 8343
subst 8467 1 1 3299 8435
= 8463 2
= 8462 1183
refl 8462
law 8471
subst 8470 1628 1630 2198 8472
refl 8463
law 8474
subst 8469 8462 1823 8473 8475
subst 8464 1824 1824 8468 8476
subst 8464 1824 1824 8466 8477
spec 1187 1624 2198
subst 8461 8463 1824 8478 8479
+ 1812 1189
+ 1812 0
= 8481 8482
refl 8481
law 8484
subst 8483 1189 245 3047 8485
= 8458 5048
= 8457 1183
spec 3 1624 2198
refl 8457
law 8490
subst 8488 8456 1624 8489 8491
refl 8458
law 8493
subst 8487 8457 1812 8492 8494
subst 8459 8481 8460 8486 8495
subst 8459 8460 1824 8480 8496
+ 1818 4951
+ 8457 275
= 8498 8499
+ 1812 8
+ 8501 4951
+ 8457 11
= 8502 8503
all 8504
+ 8501 1173
+ 1624 20
* 245 8507
+ 8508 11
= 8506 8509
all 8510
all 8511
spec 1181 1624 2198
spec 8512 1 8513
spec 8505 57 8514
spec 8500 57 8515
subst 8455 8458 1824 8497 8516
+ 1818 0
= 1822 8518
refl 1822
law 8520
subst 8519 57 4920 4990 8521
= 1822 1167
refl 1818
law 8524
subst 8523 1818 1818 8525 8521
subst 8453 1822 8454 8522 8526
subst 8453 8454 1824 8517 8527
mp 1825 8452 8528
intro 8529
= 1820 0
s 1813
= 8532 0
spec 1168 1813 2198
subst 8533 1817 1818 2198 8534
= 1820 199
refl 1820
law 8537
subst 8536 1815 1813 2198 8538
subst 8531 8532 1818 8535 8539
mp 1821 8530 8540
intro 8541
= 1817 0
+ 1813 4920
= 8544 0
+ 8457 4925
= 8546 0
= 0 1818
subst 8548 1818 1818 8525 8525
+ 1812 4925
= 8550 8482
refl 8550
law 8552
subst 8551 4925 57 4935 8553
= 8546 4939
refl 8546
law 8556
subst 8555 8457 1812 8492 8557
subst 8547 8550 1818 8554 8558
subst 8547 1818 1818 8549 8559
+ 1813 4951
+ 8457 5
= 8561 8562
spec 8505 1 8514
spec 8563 57 8564
subst 8545 8546 1818 8560 8565
+ 1813 0
= 1817 8567
refl 1817
law 8569
subst 8568 57 4920 4990 8570
= 1817 1167
refl 1813
law 8573
subst 8572 1813 1813 8574 8570
subst 8543 1817 8544 8571 8575
subst 8543 8544 1818 8566 8576
mp 1819 8542 8577
intro 8578
= 1815 0
s 1807
= 8581 0
spec 1168 1807 2198
subst 8582 1811 1813 2198 8583
= 1815 199
refl 1815
law 8586
subst 8585 1809 1807 2198 8587
subst 8580 8581 1813 8584 8588
mp 1816 8579 8589
intro 8590
= 1811 0
+ 1807 4920
= 8593 0
+ 1619 1
* 245 8595
+ 8596 1189
= 8597 0
+ 1801 245
= 8599 0
* 245 1623
+ 8601 1
= 8602 0
= 0 1813
subst 8604 1813 1813 8574 8574
= 1813 8482
subst 8606 1 1 3299 8574
= 8602 2
= 8601 1183
refl 8601
law 8610
subst 8609 1623 1624 2198 8611
refl 8602
law 8613
subst 8608 8601 1812 8612 8614
subst 8603 1813 1813 8607 8615
subst 8603 1813 1813 8605 8616
spec 1187 1619 2198
subst 8600 8602 1813 8617 8618
+ 1801 1189
+ 1801 0
= 8620 8621
refl 8620
law 8623
subst 8622 1189 245 3047 8624
= 8597 5048
= 8596 1183
spec 3 1619 2198
refl 8596
law 8629
subst 8627 8595 1619 8628 8630
refl 8597
law 8632
subst 8626 8596 1801 8631 8633
subst 8598 8620 8599 8625 8634
subst 8598 8599 1813 8619 8635
+ 1807 4951
+ 8596 275
= 8637 8638
+ 1801 8
+ 8640 4951
+ 8596 11
= 8641 8642
all 8643
+ 8640 1173
+ 1619 20
* 245 8646
+ 8647 11
= 8645 8648
all 8649
all 8650
spec 1181 1619 2198
spec 8651 1 8652
spec 8644 57 8653
spec 8639 57 8654
subst 8594 8597 1813 8636 8655
+ 1807 0
= 1811 8657
refl 1811
law 8659
subst 8658 57 4920 4990 8660
= 1811 1167
refl 1807
law 8663
subst 8662 1807 1807 8664 8660
subst 8592 1811 8593 8661 8665
subst 8592 8593 1813 8656 8666
mp 1814 8591 8667
intro 8668
= 1809 0
s 1802
= 8671 0
spec 1168 1802 2198
subst 8672 1806 1807 2198 8673
= 1809 199
refl 1809
law 8676
subst 8675 1804 1802 2198 8677
subst 8670 8671 1807 8674 8678
mp 1810 8669 8679
intro 8680
= 1806 0
+ 1802 4920
= 8683 0
+ 8596 4925
= 8685 0
= 0 1807
subst 8687 1807 1807 8664 8664
+ 1801 4925
= 8689 8621
refl 8689
law 8691
subst 8690 4925 57 4935 8692
= 8685 4939
refl 8685
law 8695
subst 8694 8596 1801 8631 8696
subst 8686 8689 1807 8693 8697
subst 8686 1807 1807 8688 8698
+ 1802 4951
+ 8596 5
= 8700 8701
spec 8644 1 8653
spec 8702 57 8703
subst 8684 8685 1807 8699 8704
+ 1802 0
= 1806 8706
refl 1806
law 8708
subst 8707 57 4920 4990 8709
= 1806 1167
refl 1802
law 8712
subst 8711 1802 1802 8713 8709
subst 8682 1806 8683 8710 8714
subst 8682 8683 1807 8705 8715
mp 1808 8681 8716
intro 8717
= 1804 0
s 1796
= 8720 0
spec 1168 1796 2198
subst 8721 1800 1802 2198 8722
= 1804 199
refl 1804
law 8725
subst 8724 1798 1796 2198 8726
subst 8719 8720 1802 8723 8727
mp 1805 8718 8728
intro 8729
= 1800 0
+ 1796 4920
= 8732 0
+ 1613 1
* 245 8734
+ 8735 1189
= 8736 0
+ 1790 245
= 8738 0
* 245 1617
+ 8740 1
= 8741 0
= 0 1802
subst 8743 1802 1802 8713 8713
= 1802 8621
subst 8745 1 1 3299 8713
= 8741 2
= 8740 1183
refl 8740
law 8749
subst 8748 1617 1619 2198 8750
refl 8741
law 8752
subst 8747 8740 1801 8751 8753
subst 8742 1802 1802 8746 8754
subst 8742 1802 1802 8744 8755
spec 1187 1613 2198
subst 8739 8741 1802 8756 8757
+ 1790 1189
+ 1790 0
= 8759 8760
refl 8759
law 8762
subst 8761 1189 245 3047 8763
= 8736 5048
= 8735 1183
spec 3 1613 2198
refl 8735
law 8768
subst 8766 8734 1613 8767 8769
refl 8736
law 8771
subst 8765 8735 1790 8770 8772
subst 8737 8759 8738 8764 8773
subst 8737 8738 1802 8758 8774
+ 1796 4951
+ 8735 275
= 8776 8777
+ 1790 8
+ 8779 4951
+ 8735 11
= 8780 8781
all 8782
+ 8779 1173
+ 1613 20
* 245 8785
+ 8786 11
= 8784 8787
all 8788
all 8789
spec 1181 1613 2198
spec 8790 1 8791
spec 8783 57 8792
spec 8778 57 8793
subst 8733 8736 1802 8775 8794
+ 1796 0
= 1800 8796
refl 1800
law 8798
subst 8797 57 4920 4990 8799
= 1800 1167
refl 1796
law 8802
subst 8801 1796 1796 8803 8799
subst 8731 1800 8732 8800 8804
subst 8731 8732 1802 8795 8805
mp 1803 8730 8806
intro 8807
= 1798 0
s 1791
= 8810 0
spec 1168 1791 2198
subst 8811 1795 1796 2198 8812
= 1798 199
refl 1798
law 8815
subst 8814 1793 1791 2198 8816
subst 8809 8810 1796 8813 8817
mp 1799 8808 8818
intro 8819
= 1795 0
+ 1791 4920
= 8822 0
+ 8735 4925
= 8824 0
= 0 1796
subst 8826 1796 1796 8803 8803
+ 1790 4925
= 8828 8760
refl 8828
law 8830
subst 8829 4925 57 4935 8831
= 8824 4939
refl 8824
law 8834
subst 8833 8735 1790 8770 8835
subst 8825 8828 1796 8832 8836
subst 8825 1796 1796 8827 8837
+ 1791 4951
+ 8735 5
= 8839 8840
spec 8783 1 8792
spec 8841 57 8842
subst 8823 8824 1796 8838 8843
+ 1791 0
= 1795 8845
refl 1795
law 8847
subst 8846 57 4920 4990 8848
= 1795 1167
refl 1791
law 8851
subst 8850 1791 1791 8852 8848
subst 8821 1795 8822 8849 8853
subst 8821 8822 1796 8844 8854
mp 1797 8820 8855
intro 8856
= 1793 0
s 1785
= 8859 0
spec 1168 1785 2198
subst 8860 1789 1791 2198 8861
= 1793 199
refl 1793
law 8864
subst 8863 1787 1785 2198 8865
subst 8858 8859 1791 8862 8866
mp 1794 8857 8867
intro 8868
= 1789 0
+ 1785 4920
= 8871 0
+ 1300 1
* 245 8873
+ 8874 1189
= 8875 0
+ 1303 245
= 8877 0
* 245 1612
+ 8879 1
= 8880 0
= 0 1791
subst 8882 1791 1791 8852 8852
= 1791 8760
subst 8884 1 1 3299 8852
= 8880 2
= 8879 1183
refl 8879
law 8888
subst 8887 1612 1613 2198 8889
refl 8880
law 8891
subst 8886 8879 1790 8890 8892
subst 8881 1791 1791 8885 8893
subst 8881 1791 1791 8883 8894
spec 1187 1300 2198
subst 8878 8880 1791 8895 8896
+ 1303 1189
+ 1303 0
= 8898 8899
refl 8898
law 8901
subst 8900 1189 245 3047 8902
= 8875 5048
= 8874 1183
spec 3 1300 2198
refl 8874
law 8907
subst 8905 8873 1300 8906 8908
refl 8875
law 8910
subst 8904 8874 1303 8909 8911
subst 8876 8898 8877 8903 8912
subst 8876 8877 1791 8897 8913
+ 1785 4951
+ 8874 275
= 8915 8916
+ 1303 8
+ 8918 4951
+ 8874 11
= 8919 8920
all 8921
+ 8918 1173
+ 1300 20
* 245 8924
+ 8925 11
= 8923 8926
all 8927
all 8928
spec 1181 1300 2198
spec 8929 1 8930
spec 8922 57 8931
spec 8917 57 8932
subst 8872 8875 1791 8914 8933
+ 1785 0
= 1789 8935
refl 1789
law 8937
subst 8936 57 4920 4990 8938
= 1789 1167
refl 1785
law 8941
subst 8940 1785 1785 8942 8938
subst 8870 1789 8871 8939 8943
subst 8870 8871 1791 8934 8944
mp 1792 8869 8945
intro 8946
= 1787 0
s 1304
= 8949 0
spec 1168 1304 2198
subst 8950 1784 1785 2198 8951
= 1787 199
refl 1787
law 8954
subst 8953 1782 1304 2198 8955
subst 8948 8949 1785 8952 8956
mp 1788 8947 8957
intro 8958
= 1784 0
+ 1304 4920
= 8961 0
+ 8874 4925
= 8963 0
= 0 1785
subst 8965 1785 1785 8942 8942
+ 1303 4925
= 8967 8899
refl 8967
law 8969
subst 8968 4925 57 4935 8970
= 8963 4939
refl 8963
law 8973
subst 8972 8874 1303 8909 8974
subst 8964 8967 1785 8971 8975
subst 8964 1785 1785 8966 8976
+ 1304 4951
+ 8874 5
= 8978 8979
spec 8922 1 8931
spec 8980 57 8981
subst 8962 8963 1785 8977 8982
+ 1304 0
= 1784 8984
refl 1784
law 8986
subst 8985 57 4920 4990 8987
= 1784 1167
refl 1304
law 8990
subst 8989 1304 1304 8991 8987
subst 8960 1784 8961 8988 8992
subst 8960 8961 1785 8983 8993
mp 1786 8959 8994
intro 8995
= 1782 0
s 1776
= 8998 0
spec 1168 1776 2198
subst 8999 1780 1304 2198 9000
= 1782 199
refl 1782
law 9003
subst 9002 1778 1776 2198 9004
subst 8997 8998 1304 9001 9005
mp 1783 8996 9006
intro 9007
= 1780 0
+ 1776 4920
= 9010 0
+ 1604 1
* 245 9012
+ 9013 1189
= 9014 0
+ 1770 245
= 9016 0
* 245 1608
+ 9018 1
= 9019 0
= 0 1304
subst 9021 1304 1304 8991 8991
= 1304 8899
subst 9023 1 1 3299 8991
= 9019 2
= 9018 1183
refl 9018
law 9027
subst 9026 1608 1300 2198 9028
refl 9019
law 9030
subst 9025 9018 1303 9029 9031
subst 9020 1304 1304 9024 9032
subst 9020 1304 1304 9022 9033
spec 1187 1604 2198
subst 9017 9019 1304 9034 9035
+ 1770 1189
+ 1770 0
= 9037 9038
refl 9037
law 9040
subst 9039 1189 245 3047 9041
= 9014 5048
= 9013 1183
spec 3 1604 2198
refl 9013
law 9046
subst 9044 9012 1604 9045 9047
refl 9014
law 9049
subst 9043 9013 1770 9048 9050
subst 9015 9037 9016 9042 9051
subst 9015 9016 1304 9036 9052
+ 1776 4951
+ 9013 275
= 9054 9055
+ 1770 8
+ 9057 4951
+ 9013 11
= 9058 9059
all 9060
+ 9057 1173
+ 1604 20
* 245 9063
+ 9064 11
= 9062 9065
all 9066
all 9067
spec 1181 1604 2198
spec 9068 1 9069
spec 9061 57 9070
spec 9056 57 9071
subst 9011 9014 1304 9053 9072
+ 1776 0
= 1780 9074
refl 1780
law 9076
subst 9075 57 4920 4990 9077
= 1780 1167
refl 1776
law 9080
subst 9079 1776 1776 9081 9077
subst 9009 1780 9010 9078 9082
subst 9009 9010 1304 9073 9083
mp 1781 9008 9084
intro 9085
= 1778 0
s 1771
= 9088 0
spec 1168 1771 2198
subst 9089 1775 1776 2198 9090
= 1778 199
refl 1778
law 9093
subst 9092 1773 1771 2198 9094
subst 9087 9088 1776 9091 9095
mp 1779 9086 9096
intro 9097
= 1775 0
+ 1771 4920
= 9100 0
+ 9013 4925
= 9102 0
= 0 1776
subst 9104 1776 1776 9081 9081
+ 1770 4925
= 9106 9038
refl 9106
law 9108
subst 9107 4925 57 4935 9109
= 9102 4939
refl 9102
law 9112
subst 9111 9013 1770 9048 9113
subst 9103 9106 1776 9110 9114
subst 9103 1776 1776 9105 9115
+ 1771 4951
+ 9013 5
= 9117 9118
spec 9061 1 9070
spec 9119 57 9120
subst 9101 9102 1776 9116 9121
+ 1771 0
= 1775 9123
refl 1775
law 9125
subst 9124 57 4920 4990 9126
= 1775 1167
refl 1771
law 9129
subst 9128 1771 1771 9130 9126
subst 9099 1775 9100 9127 9131
subst 9099 9100 1776 9122 9132
mp 1777 9098 9133
intro 9134
= 1773 0
s 1765
= 9137 0
spec 1168 1765 2198
subst 9138 1769 1771 2198 9139
= 1773 199
refl 1773
law 9142
subst 9141 1767 1765 2198 9143
subst 9136 9137 1771 9140 9144
mp 1774 9135 9145
intro 9146
= 1769 0
+ 1765 4920
= 9149 0
* 245 4495
+ 9151 1189
= 9152 0
+ 1287 245
= 9154 0
* 245 1603
+ 9156 1
= 9157 0
= 0 1771
subst 9159 1771 1771 9130 9130
= 1771 9038
subst 9161 1 1 3299 9130
= 9157 2
= 9156 1183
refl 9156
law 9165
subst 9164 1603 1604 2198 9166
refl 9157
law 9168
subst 9163 9156 1770 9167 9169
subst 9158 1771 1771 9162 9170
subst 9158 1771 1771 9160 9171
spec 1187 1284 2198
subst 9155 9157 1771 9172 9173
+ 1287 1189
= 9175 4424
refl 9175
law 9177
subst 9176 1189 245 3047 9178
= 9152 5048
= 9151 1183
refl 9151
law 9182
subst 9181 4495 1284 4496 9183
refl 9152
law 9185
subst 9180 9151 1287 9184 9186
subst 9153 9175 9154 9179 9187
subst 9153 9154 1771 9174 9188
+ 1765 4951
+ 9151 275
= 9190 9191
+ 1287 8
+ 9193 4951
+ 9151 11
= 9194 9195
all 9196
+ 9193 1173
+ 1284 20
* 245 9199
+ 9200 11
= 9198 9201
all 9202
all 9203
spec 1181 1284 2198
spec 9204 1 9205
spec 9197 57 9206
spec 9192 57 9207
subst 9150 9152 1771 9189 9208
+ 1765 0
= 1769 9210
refl 1769
law 9212
subst 9211 57 4920 4990 9213
= 1769 1167
refl 1765
law 9216
subst 9215 1765 1765 9217 9213
subst 9148 1769 9149 9214 9218
subst 9148 9149 1771 9209 9219
mp 1772 9147 9220
intro 9221
= 1767 0
s 1288
= 9224 0
spec 1168 1288 2198
subst 9225 1764 1765 2198 9226
= 1767 199
refl 1767
law 9229
subst 9228 1762 1288 2198 9230
subst 9223 9224 1765 9227 9231
mp 1768 9222 9232
intro 9233
= 1764 0
+ 1288 4920
= 9236 0
+ 9151 4925
= 9238 0
= 0 1765
subst 9240 1765 1765 9217 9217
+ 1287 4925
= 9242 4424
refl 9242
law 9244
subst 9243 4925 57 4935 9245
= 9238 4939
refl 9238
law 9248
subst 9247 9151 1287 9184 9249
subst 9239 9242 1765 9246 9250
subst 9239 1765 1765 9241 9251
+ 1288 4951
+ 9151 5
= 9253 9254
spec 9197 1 9206
spec 9255 57 9256
subst 9237 9238 1765 9252 9257
= 1764 4447
refl 1764
law 9260
subst 9259 57 4920 4990 9261
= 1764 1167
subst 9263 1288 1288 4433 9261
subst 9235 1764 9236 9262 9264
subst 9235 9236 1765 9258 9265
mp 1766 9234 9266
intro 9267
= 1762 0
s 1469
= 9270 0
spec 1168 1469 2198
subst 9271 1501 1288 2198 9272
= 1762 199
refl 1762
law 9275
subst 9274 1760 1469 2198 9276
subst 9269 9270 1288 9273 9277
mp 1763 9268 9278
intro 9279
= 1760 0
s 1754
= 9282 0
spec 1168 1754 2198
subst 9283 1758 1469 2198 9284
= 1760 199
refl 1760
law 9287
subst 9286 1756 1754 2198 9288
subst 9281 9282 1469 9285 9289
mp 1761 9280 9290
intro 9291
= 1758 0
+ 1754 4920
= 9294 0
+ 1465 1
* 245 9296
+ 9297 4925
= 9298 0
= 0 1469
refl 1469
law 9301
subst 9300 1469 1469 9302 9302
+ 1468 4925
+ 1468 0
= 9304 9305
refl 9304
law 9307
subst 9306 4925 57 4935 9308
= 9298 4939
= 9297 1183
spec 3 1465 2198
refl 9297
law 9313
subst 9311 9296 1465 9312 9314
refl 9298
law 9316
subst 9310 9297 1468 9315 9317
subst 9299 9304 1469 9309 9318
subst 9299 1469 1469 9303 9319
+ 1754 4951
+ 9297 5
= 9321 9322
+ 1468 8
+ 9324 4951
+ 9297 11
= 9325 9326
all 9327
+ 9324 1173
+ 1465 20
* 245 9330
+ 9331 11
= 9329 9332
all 9333
all 9334
spec 1181 1465 2198
spec 9335 1 9336
spec 9328 1 9337
spec 9323 57 9338
subst 9295 9298 1469 9320 9339
+ 1754 0
= 1758 9341
refl 1758
law 9343
subst 9342 57 4920 4990 9344
= 1758 1167
refl 1754
law 9347
subst 9346 1754 1754 9348 9344
subst 9293 1758 9294 9345 9349
subst 9293 9294 1469 9340 9350
mp 1759 9292 9351
intro 9352
= 1756 0
s 1749
= 9355 0
spec 1168 1749 2198
subst 9356 1753 1754 2198 9357
= 1756 199
refl 1756
law 9360
subst 9359 1751 1749 2198 9361
subst 9354 9355 1754 9358 9362
mp 1757 9353 9363
intro 9364
= 1753 0
+ 1749 4920
= 9367 0
+ 1593 1
* 245 9369
+ 9370 1189
= 9371 0
+ 1743 245
= 9373 0
* 245 1597
+ 9375 1
= 9376 0
= 0 1754
subst 9378 1754 1754 9348 9348
= 1754 9305
subst 9380 1 1 3299 9348
= 9376 2
= 9375 1183
refl 9375
law 9384
subst 9383 1597 1465 2198 9385
refl 9376
law 9387
subst 9382 9375 1468 9386 9388
subst 9377 1754 1754 9381 9389
subst 9377 1754 1754 9379 9390
spec 1187 1593 2198
subst 9374 9376 1754 9391 9392
+ 1743 1189
+ 1743 0
= 9394 9395
refl 9394
law 9397
subst 9396 1189 245 3047 9398
= 9371 5048
= 9370 1183
spec 3 1593 2198
refl 9370
law 9403
subst 9401 9369 1593 9402 9404
refl 9371
law 9406
subst 9400 9370 1743 9405 9407
subst 9372 9394 9373 9399 9408
subst 9372 9373 1754 9393 9409
+ 1749 4951
+ 9370 275
= 9411 9412
+ 1743 8
+ 9414 4951
+ 9370 11
= 9415 9416
all 9417
+ 9414 1173
+ 1593 20
* 245 9420
+ 9421 11
= 9419 9422
all 9423
all 9424
spec 1181 1593 2198
spec 9425 1 9426
spec 9418 57 9427
spec 9413 57 9428
subst 9368 9371 1754 9410 9429
+ 1749 0
= 1753 9431
refl 1753
law 9433
subst 9432 57 4920 4990 9434
= 1753 1167
refl 1749
law 9437
subst 9436 1749 1749 9438 9434
subst 9366 1753 9367 9435 9439
subst 9366 9367 1754 9430 9440
mp 1755 9365 9441
intro 9442
= 1751 0
s 1744
= 9445 0
spec 1168 1744 2198
subst 9446 1748 1749 2198 9447
= 1751 199
refl 1751
law 9450
subst 9449 1746 1744 2198 9451
subst 9444 9445 1749 9448 9452
mp 1752 9443 9453
intro 9454
= 1748 0
+ 1744 4920
= 9457 0
+ 9370 4925
= 9459 0
= 0 1749
subst 9461 1749 1749 9438 9438
+ 1743 4925
= 9463 9395
refl 9463
law 9465
subst 9464 4925 57 4935 9466
= 9459 4939
refl 9459
law 9469
subst 9468 9370 1743 9405 9470
subst 9460 9463 1749 9467 9471
subst 9460 1749 1749 9462 9472
+ 1744 4951
+ 9370 5
= 9474 9475
spec 9418 1 9427
spec 9476 57 9477
subst 9458 9459 1749 9473 9478
+ 1744 0
= 1748 9480
refl 1748
law 9482
subst 9481 57 4920 4990 9483
= 1748 1167
refl 1744
law 9486
subst 9485 1744 1744 9487 9483
subst 9456 1748 9457 9484 9488
subst 9456 9457 1749 9479 9489
mp 1750 9455 9490
intro 9491
= 1746 0
s 1738
= 9494 0
spec 1168 1738 2198
subst 9495 1742 1744 2198 9496
= 1746 199
refl 1746
law 9499
subst 9498 1740 1738 2198 9500
subst 9493 9494 1744 9497 9501
mp 1747 9492 9502
intro 9503
= 1742 0
+ 1738 4920
= 9506 0
+ 1588 1
* 245 9508
+ 9509 1189
= 9510 0
+ 1732 245
= 9512 0
* 245 1592
+ 9514 1
= 9515 0
= 0 1744
subst 9517 1744 1744 9487 9487
= 1744 9395
subst 9519 1 1 3299 9487
= 9515 2
= 9514 1183
refl 9514
law 9523
subst 9522 1592 1593 2198 9524
refl 9515
law 9526
subst 9521 9514 1743 9525 9527
subst 9516 1744 1744 9520 9528
subst 9516 1744 1744 9518 9529
spec 1187 1588 2198
subst 9513 9515 1744 9530 9531
+ 1732 1189
+ 1732 0
= 9533 9534
refl 9533
law 9536
subst 9535 1189 245 3047 9537
= 9510 5048
= 9509 1183
spec 3 1588 2198
refl 9509
law 9542
subst 9540 9508 1588 9541 9543
refl 9510
law 9545
subst 9539 9509 1732 9544 9546
subst 9511 9533 9512 9538 9547
subst 9511 9512 1744 9532 9548
+ 1738 4951
+ 9509 275
= 9550 9551
+ 1732 8
+ 9553 4951
+ 9509 11
= 9554 9555
all 9556
+ 9553 1173
+ 1588 20
* 245 9559
+ 9560 11
= 9558 9561
all 9562
all 9563
spec 1181 1588 2198
spec 9564 1 9565
spec 9557 57 9566
spec 9552 57 9567
subst 9507 9510 1744 9549 9568
+ 1738 0
= 1742 9570
refl 1742
law 9572
subst 9571 57 4920 4990 9573
= 1742 1167
refl 1738
law 9576
subst 9575 1738 1738 9577 9573
subst 9505 1742 9506 9574 9578
subst 9505 9506 1744 9569 9579
mp 1745 9504 9580
intro 9581
= 1740 0
s 1733
= 9584 0
spec 1168 1733 2198
subst 9585 1737 1738 2198 9586
= 1740 199
refl 1740
law 9589
subst 9588 1735 1733 2198 9590
subst 9583 9584 1738 9587 9591
mp 1741 9582 9592
intro 9593
= 1737 0
+ 1733 4920
= 9596 0
+ 9509 4925
= 9598 0
= 0 1738
subst 9600 1738 1738 9577 9577
+ 1732 4925
= 9602 9534
refl 9602
law 9604
subst 9603 4925 57 4935 9605
= 9598 4939
refl 9598
law 9608
subst 9607 9509 1732 9544 9609
subst 9599 9602 1738 9606 9610
subst 9599 1738 1738 9601 9611
+ 1733 4951
+ 9509 5
= 9613 9614
spec 9557 1 9566
spec 9615 57 9616
subst 9597 9598 1738 9612 9617
+ 1733 0
= 1737 9619
refl 1737
law 9621
subst 9620 57 4920 4990 9622
= 1737 1167
refl 1733
law 9625
subst 9624 1733 1733 9626 9622
subst 9595 1737 9596 9623 9627
subst 9595 9596 1738 9618 9628
mp 1739 9594 9629
intro 9630
= 1735 0
s 1727
= 9633 0
spec 1168 1727 2198
subst 9634 1731 1733 2198 9635
= 1735 199
refl 1735
law 9638
subst 9637 1729 1727 2198 9639
subst 9632 9633 1733 9636 9640
mp 1736 9631 9641
intro 9642
= 1731 0
+ 1727 4920
= 9645 0
+ 1583 1
* 245 9647
+ 9648 1189
= 9649 0
+ 1721 245
= 9651 0
* 245 1587
+ 9653 1
= 9654 0
= 0 1733
subst 9656 1733 1733 9626 9626
= 1733 9534
subst 9658 1 1 3299 9626
= 9654 2
= 9653 1183
refl 9653
law 9662
subst 9661 1587 1588 2198 9663
refl 9654
law 9665
subst 9660 9653 1732 9664 9666
subst 9655 1733 1733 9659 9667
subst 9655 1733 1733 9657 9668
spec 1187 1583 2198
subst 9652 9654 1733 9669 9670
+ 1721 1189
+ 1721 0
= 9672 9673
refl 9672
law 9675
subst 9674 1189 245 3047 9676
= 9649 5048
= 9648 1183
spec 3 1583 2198
refl 9648
law 9681
subst 9679 9647 1583 9680 9682
refl 9649
law 9684
subst 9678 9648 1721 9683 9685
subst 9650 9672 9651 9677 9686
subst 9650 9651 1733 9671 9687
+ 1727 4951
+ 9648 275
= 9689 9690
+ 1721 8
+ 9692 4951
+ 9648 11
= 9693 9694
all 9695
+ 9692 1173
+ 1583 20
* 245 9698
+ 9699 11
= 9697 9700
all 9701
all 9702
spec 1181 1583 2198
spec 9703 1 9704
spec 9696 57 9705
spec 9691 57 9706
subst 9646 9649 1733 9688 9707
+ 1727 0
= 1731 9709
refl 1731
law 9711
subst 9710 57 4920 4990 9712
= 1731 1167
refl 1727
law 9715
subst 9714 1727 1727 9716 9712
subst 9644 1731 9645 9713 9717
subst 9644 9645 1733 9708 9718
mp 1734 9643 9719
intro 9720
= 1729 0
s 1722
= 9723 0
spec 1168 1722 2198
subst 9724 1726 1727 2198 9725
= 1729 199
refl 1729
law 9728
subst 9727 1724 1722 2198 9729
subst 9722 9723 1727 9726 9730
mp 1730 9721 9731
intro 9732
= 1726 0
+ 1722 4920
= 9735 0
+ 9648 4925
= 9737 0
= 0 1727
subst 9739 1727 1727 9716 9716
+ 1721 4925
= 9741 9673
refl 9741
law 9743
subst 9742 4925 57 4935 9744
= 9737 4939
refl 9737
law 9747
subst 9746 9648 1721 9683 9748
subst 9738 9741 1727 9745 9749
subst 9738 1727 1727 9740 9750
+ 1722 4951
+ 9648 5
= 9752 9753
spec 9696 1 9705
spec 9754 57 9755
subst 9736 9737 1727 9751 9756
+ 1722 0
= 1726 9758
refl 1726
law 9760
subst 9759 57 4920 4990 9761
= 1726 1167
refl 1722
law 9764
subst 9763 1722 1722 9765 9761
subst 9734 1726 9735 9762 9766
subst 9734 9735 1727 9757 9767
mp 1728 9733 9768
intro 9769
= 1724 0
s 1716
= 9772 0
spec 1168 1716 2198
subst 9773 1720 1722 2198 9774
= 1724 199
refl 1724
law 9777
subst 9776 1718 1716 2198 9778
subst 9771 9772 1722 9775 9779
mp 1725 9770 9780
intro 9781
= 1720 0
+ 1716 4920
= 9784 0
+ 1577 1
* 245 9786
+ 9787 1189
= 9788 0
+ 1710 245
= 9790 0
* 245 1581
+ 9792 1
= 9793 0
= 0 1722
subst 9795 1722 1722 9765 9765
= 1722 9673
subst 9797 1 1 3299 9765
= 9793 2
= 9792 1183
refl 9792
law 9801
subst 9800 1581 1583 2198 9802
refl 9793
law 9804
subst 9799 9792 1721 9803 9805
subst 9794 1722 1722 9798 9806
subst 9794 1722 1722 9796 9807
spec 1187 1577 2198
subst 9791 9793 1722 9808 9809
+ 1710 1189
+ 1710 0
= 9811 9812
refl 9811
law 9814
subst 9813 1189 245 3047 9815
= 9788 5048
= 9787 1183
spec 3 1577 2198
refl 9787
law 9820
subst 9818 9786 1577 9819 9821
refl 9788
law 9823
subst 9817 9787 1710 9822 9824
subst 9789 9811 9790 9816 9825
subst 9789 9790 1722 9810 9826
+ 1716 4951
+ 9787 275
= 9828 9829
+ 1710 8
+ 9831 4951
+ 9787 11
= 9832 9833
all 9834
+ 9831 1173
+ 1577 20
* 245 9837
+ 9838 11
= 9836 9839
all 9840
all 9841
spec 1181 1577 2198
spec 9842 1 9843
spec 9835 57 9844
spec 9830 57 9845
subst 9785 9788 1722 9827 9846
+ 1716 0
= 1720 9848
refl 1720
law 9850
subst 9849 57 4920 4990 9851
= 1720 1167
refl 1716
law 9854
subst 9853 1716 1716 9855 9851
subst 9783 1720 9784 9852 9856
subst 9783 9784 1722 9847 9857
mp 1723 9782 9858
intro 9859
= 1718 0
s 1711
= 9862 0
spec 1168 1711 2198
subst 9863 1715 1716 2198 9864
= 1718 199
refl 1718
law 9867
subst 9866 1713 1711 2198 9868
subst 9861 9862 1716 9865 9869
mp 1719 9860 9870
intro 9871
= 1715 0
+ 1711 4920
= 9874 0
+ 9787 4925
= 9876 0
= 0 1716
subst 9878 1716 1716 9855 9855
+ 1710 4925
= 9880 9812
refl 9880
law 9882
subst 9881 4925 57 4935 9883
= 9876 4939
refl 9876
law 9886
subst 9885 9787 1710 9822 9887
subst 9877 9880 1716 9884 9888
subst 9877 1716 1716 9879 9889
+ 1711 4951
+ 9787 5
= 9891 9892
spec 9835 1 9844
spec 9893 57 9894
subst 9875 9876 1716 9890 9895
+ 1711 0
= 1715 9897
refl 1715
law 9899
subst 9898 57 4920 4990 9900
= 1715 1167
refl 1711
law 9903
subst 9902 1711 1711 9904 9900
subst 9873 1715 9874 9901 9905
subst 9873 9874 1716 9896 9906
mp 1717 9872 9907
intro 9908
= 1713 0
s 1705
= 9911 0
spec 1168 1705 2198
subst 9912 1709 1711 2198 9913
= 1713 199
refl 1713
law 9916
subst 9915 1707 1705 2198 9917
subst 9910 9911 1711 9914 9918
mp 1714 9909 9919
intro 9920
= 1709 0
+ 1705 4920
= 9923 0
+ 1572 1
* 245 9925
+ 9926 1189
= 9927 0
+ 1699 245
= 9929 0
* 245 1576
+ 9931 1
= 9932 0
= 0 1711
subst 9934 1711 1711 9904 9904
= 1711 9812
subst 9936 1 1 3299 9904
= 9932 2
= 9931 1183
refl 9931
law 9940
subst 9939 1576 1577 2198 9941
refl 9932
law 9943
subst 9938 9931 1710 9942 9944
subst 9933 1711 1711 9937 9945
subst 9933 1711 1711 9935 9946
spec 1187 1572 2198
subst 9930 9932 1711 9947 9948
+ 1699 1189
+ 1699 0
= 9950 9951
refl 9950
law 9953
subst 9952 1189 245 3047 9954
= 9927 5048
= 9926 1183
spec 3 1572 2198
refl 9926
law 9959
subst 9957 9925 1572 9958 9960
refl 9927
law 9962
subst 9956 9926 1699 9961 9963
subst 9928 9950 9929 9955 9964
subst 9928 9929 1711 9949 9965
+ 1705 4951
+ 9926 275
= 9967 9968
+ 1699 8
+ 9970 4951
+ 9926 11
= 9971 9972
all 9973
+ 9970 1173
+ 1572 20
* 245 9976
+ 9977 11
= 9975 9978
all 9979
all 9980
spec 1181 1572 2198
spec 9981 1 9982
spec 9974 57 9983
spec 9969 57 9984
subst 9924 9927 1711 9966 9985
+ 1705 0
= 1709 9987
refl 1709
law 9989
subst 9988 57 4920 4990 9990
= 1709 1167
refl 1705
law 9993
subst 9992 1705 1705 9994 9990
subst 9922 1709 9923 9991 9995
subst 9922 9923 1711 9986 9996
mp 1712 9921 9997
intro 9998
= 1707 0
s 1700
= 10001 0
spec 1168 1700 2198
subst 10002 1704 1705 2198 10003
= 1707 199
refl 1707
law 10006
subst 10005 1702 1700 2198 10007
subst 10000 10001 1705 10004 10008
mp 1708 9999 10009
intro 10010
= 1704 0
+ 1700 4920
= 10013 0
+ 9926 4925
= 10015 0
= 0 1705
subst 10017 1705 1705 9994 9994
+ 1699 4925
= 10019 9951
refl 10019
law 10021
subst 10020 4925 57 4935 10022
= 10015 4939
refl 10015
law 10025
subst 10024 9926 1699 9961 10026
subst 10016 10019 1705 10023 10027
subst 10016 1705 1705 10018 10028
+ 1700 4951
+ 9926 5
= 10030 10031
spec 9974 1 9983
spec 10032 57 10033
subst 10014 10015 1705 10029 10034
+ 1700 0
= 1704 10036
refl 1704
law 10038
subst 10037 57 4920 4990 10039
= 1704 1167
refl 1700
law 10042
subst 10041 1700 1700 10043 10039
subst 10012 1704 10013 10040 10044
subst 10012 10013 1705 10035 10045
mp 1706 10011 10046
intro 10047
= 1702 0
s 1345
= 10050 0
spec 1168 1345 2198
subst 10051 1698 1700 2198 10052
= 1702 199
refl 1702
law 10055
subst 10054 1696 1345 2198 10056
subst 10049 10050 1700 10053 10057
mp 1703 10048 10058
intro 10059
= 1698 0
+ 1345 4920
= 10062 0
+ 1339 1
* 245 10064
+ 10065 1189
= 10066 0
+ 1344 245
= 10068 0
* 245 1570
+ 10070 1
= 10071 0
= 0 1700
subst 10073 1700 1700 10043 10043
= 1700 9951
subst 10075 1 1 3299 10043
= 10071 2
= 10070 1183
refl 10070
law 10079
subst 10078 1570 1572 2198 10080
refl 10071
law 10082
subst 10077 10070 1699 10081 10083
subst 10072 1700 1700 10076 10084
subst 10072 1700 1700 10074 10085
spec 1187 1339 2198
subst 10069 10071 1700 10086 10087
+ 1344 1189
+ 1344 0
= 10089 10090
refl 10089
law 10092
subst 10091 1189 245 3047 10093
= 10066 5048
= 10065 1183
spec 3 1339 2198
refl 10065
law 10098
subst 10096 10064 1339 10097 10099
refl 10066
law 10101
subst 10095 10065 1344 10100 10102
subst 10067 10089 10068 10094 10103
subst 10067 10068 1700 10088 10104
+ 1345 4951
+ 10065 275
= 10106 10107
+ 1344 8
+ 10109 4951
+ 10065 11
= 10110 10111
all 10112
+ 10109 1173
+ 1339 20
* 245 10115
+ 10116 11
= 10114 10117
all 10118
all 10119
spec 1181 1339 2198
spec 10120 1 10121
spec 10113 57 10122
spec 10108 57 10123
subst 10063 10066 1700 10105 10124
+ 1345 0
= 1698 10126
refl 1698
law 10128
subst 10127 57 4920 4990 10129
= 1698 1167
subst 10131 1345 1345 3398 10129
subst 10061 1698 10062 10130 10132
subst 10061 10062 1700 10125 10133
mp 1701 10060 10134
intro 10135
= 1696 0
s 1393
= 10138 0
spec 1168 1393 2198
subst 10139 1397 1345 2198 10140
= 1696 199
refl 1696
law 10143
subst 10142 1694 1393 2198 10144
subst 10137 10138 1345 10141 10145
mp 1697 10136 10146
intro 10147
= 1694 0
s 1688
= 10150 0
spec 1168 1688 2198
subst 10151 1692 1393 2198 10152
= 1694 199
refl 1694
law 10155
subst 10154 1690 1688 2198 10156
subst 10149 10150 1393 10153 10157
mp 1695 10148 10158
intro 10159
= 1692 0
+ 1688 4920
= 10162 0
+ 1336 1
* 245 10164
+ 10165 1189
= 10166 0
+ 1341 245
= 10168 0
* 245 1338
+ 10170 1
= 10171 0
= 0 1393
refl 1393
law 10174
subst 10173 1393 1393 10175 10175
= 1393 10090
subst 10177 1 1 3299 10175
= 10171 2
= 10170 1183
refl 10170
law 10181
subst 10180 1338 1339 2198 10182
refl 10171
law 10184
subst 10179 10170 1344 10183 10185
subst 10172 1393 1393 10178 10186
subst 10172 1393 1393 10176 10187
spec 1187 1336 2198
subst 10169 10171 1393 10188 10189
+ 1341 1189
+ 1341 0
= 10191 10192
refl 10191
law 10194
subst 10193 1189 245 3047 10195
= 10166 5048
= 10165 1183
spec 3 1336 2198
refl 10165
law 10200
subst 10198 10164 1336 10199 10201
refl 10166
law 10203
subst 10197 10165 1341 10202 10204
subst 10167 10191 10168 10196 10205
subst 10167 10168 1393 10190 10206
+ 1688 4951
+ 10165 275
= 10208 10209
+ 1341 8
+ 10211 4951
+ 10165 11
= 10212 10213
all 10214
+ 10211 1173
+ 1336 20
* 245 10217
+ 10218 11
= 10216 10219
all 10220
all 10221
spec 1181 1336 2198
spec 10222 1 10223
spec 10215 57 10224
spec 10210 57 10225
subst 10163 10166 1393 10207 10226
+ 1688 0
= 1692 10228
refl 1692
law 10230
subst 10229 57 4920 4990 10231
= 1692 1167
refl 1688
law 10234
subst 10233 1688 1688 10235 10231
subst 10161 1692 10162 10232 10236
subst 10161 10162 1393 10227 10237
mp 1693 10160 10238
intro 10239
= 1690 0
s 1342
= 10242 0
spec 1168 1342 2198
subst 10243 1687 1688 2198 10244
= 1690 199
refl 1690
law 10247
subst 10246 1685 1342 2198 10248
subst 10241 10242 1688 10245 10249
mp 1691 10240 10250
intro 10251
= 1687 0
+ 1342 4920
= 10254 0
+ 10165 4925
= 10256 0
= 0 1688
subst 10258 1688 1688 10235 10235
+ 1341 4925
= 10260 10192
refl 10260
law 10262
subst 10261 4925 57 4935 10263
= 10256 4939
refl 10256
law 10266
subst 10265 10165 1341 10202 10267
subst 10257 10260 1688 10264 10268
subst 10257 1688 1688 10259 10269
+ 1342 4951
+ 10165 5
= 10271 10272
spec 10215 1 10224
spec 10273 57 10274
subst 10255 10256 1688 10270 10275
+ 1342 0
= 1687 10277
refl 1687
law 10279
subst 10278 57 4920 4990 10280
= 1687 1167
refl 1342
law 10283
subst 10282 1342 1342 10284 10280
subst 10253 1687 10254 10281 10285
subst 10253 10254 1688 10276 10286
mp 1689 10252 10287
intro 10288
= 1685 0
s 1679
= 10291 0
spec 1168 1679 2198
subst 10292 1683 1342 2198 10293
= 1685 199
refl 1685
law 10296
subst 10295 1681 1679 2198 10297
subst 10290 10291 1342 10294 10298
mp 1686 10289 10299
intro 10300
= 1683 0
+ 1679 4920
= 10303 0
+ 1560 1
* 245 10305
+ 10306 1189
= 10307 0
+ 1673 245
= 10309 0
* 245 1564
+ 10311 1
= 10312 0
= 0 1342
subst 10314 1342 1342 10284 10284
= 1342 10192
subst 10316 1 1 3299 10284
= 10312 2
= 10311 1183
refl 10311
law 10320
subst 10319 1564 1336 2198 10321
refl 10312
law 10323
subst 10318 10311 1341 10322 10324
subst 10313 1342 1342 10317 10325
subst 10313 1342 1342 10315 10326
spec 1187 1560 2198
subst 10310 10312 1342 10327 10328
+ 1673 1189
+ 1673 0
= 10330 10331
refl 10330
law 10333
subst 10332 1189 245 3047 10334
= 10307 5048
= 10306 1183
spec 3 1560 2198
refl 10306
law 10339
subst 10337 10305 1560 10338 10340
refl 10307
law 10342
subst 10336 10306 1673 10341 10343
subst 10308 10330 10309 10335 10344
subst 10308 10309 1342 10329 10345
+ 1679 4951
+ 10306 275
= 10347 10348
+ 1673 8
+ 10350 4951
+ 10306 11
= 10351 10352
all 10353
+ 10350 1173
+ 1560 20
* 245 10356
+ 10357 11
= 10355 10358
all 10359
all 10360
spec 1181 1560 2198
spec 10361 1 10362
spec 10354 57 10363
spec 10349 57 10364
subst 10304 10307 1342 10346 10365
+ 1679 0
= 1683 10367
refl 1683
law 10369
subst 10368 57 4920 4990 10370
= 1683 1167
refl 1679
law 10373
subst 10372 1679 1679 10374 10370
subst 10302 1683 10303 10371 10375
subst 10302 10303 1342 10366 10376
mp 1684 10301 10377
intro 10378
= 1681 0
s 1674
= 10381 0
spec 1168 1674 2198
subst 10382 1678 1679 2198 10383
= 1681 199
refl 1681
law 10386
subst 10385 1676 1674 2198 10387
subst 10380 10381 1679 10384 10388
mp 1682 10379 10389
intro 10390
= 1678 0
+ 1674 4920
= 10393 0
+ 10306 4925
= 10395 0
= 0 1679
subst 10397 1679 1679 10374 10374
+ 1673 4925
= 10399 10331
refl 10399
law 10401
subst 10400 4925 57 4935 10402
= 10395 4939
refl 10395
law 10405
subst 10404 10306 1673 10341 10406
subst 10396 10399 1679 10403 10407
subst 10396 1679 1679 10398 10408
+ 1674 4951
+ 10306 5
= 10410 10411
spec 10354 1 10363
spec 10412 57 10413
subst 10394 10395 1679 10409 10414
+ 1674 0
= 1678 10416
refl 1678
law 10418
subst 10417 57 4920 4990 10419
= 1678 1167
refl 1674
law 10422
subst 10421 1674 1674 10423 10419
subst 10392 1678 10393 10420 10424
subst 10392 10393 1679 10415 10425
mp 1680 10391 10426
intro 10427
= 1676 0
s 1668
= 10430 0
spec 1168 1668 2198
subst 10431 1672 1674 2198 10432
= 1676 199
refl 1676
law 10435
subst 10434 1670 1668 2198 10436
subst 10429 10430 1674 10433 10437
mp 1677 10428 10438
intro 10439
= 1672 0
+ 1668 4920
= 10442 0
+ 1555 1
* 245 10444
+ 10445 1189
= 10446 0
+ 1662 245
= 10448 0
* 245 1559
+ 10450 1
= 10451 0
= 0 1674
subst 10453 1674 1674 10423 10423
= 1674 10331
subst 10455 1 1 3299 10423
= 10451 2
= 10450 1183
refl 10450
law 10459
subst 10458 1559 1560 2198 10460
refl 10451
law 10462
subst 10457 10450 1673 10461 10463
subst 10452 1674 1674 10456 10464
subst 10452 1674 1674 10454 10465
spec 1187 1555 2198
subst 10449 10451 1674 10466 10467
+ 1662 1189
+ 1662 0
= 10469 10470
refl 10469
law 10472
subst 10471 1189 245 3047 10473
= 10446 5048
= 10445 1183
spec 3 1555 2198
refl 10445
law 10478
subst 10476 10444 1555 10477 10479
refl 10446
law 10481
subst 10475 10445 1662 10480 10482
subst 10447 10469 10448 10474 10483
subst 10447 10448 1674 10468 10484
+ 1668 4951
+ 10445 275
= 10486 10487
+ 1662 8
+ 10489 4951
+ 10445 11
= 10490 10491
all 10492
+ 10489 1173
+ 1555 20
* 245 10495
+ 10496 11
= 10494 10497
all 10498
all 10499
spec 1181 1555 2198
spec 10500 1 10501
spec 10493 57 10502
spec 10488 57 10503
subst 10443 10446 1674 10485 10504
+ 1668 0
= 1672 10506
refl 1672
law 10508
subst 10507 57 4920 4990 10509
= 1672 1167
refl 1668
law 10512
subst 10511 1668 1668 10513 10509
subst 10441 1672 10442 10510 10514
subst 10441 10442 1674 10505 10515
mp 1675 10440 10516
intro 10517
= 1670 0
s 1663
= 10520 0
spec 1168 1663 2198
subst 10521 1667 1668 2198 10522
= 1670 199
refl 1670
law 10525
subst 10524 1665 1663 2198 10526
subst 10519 10520 1668 10523 10527
mp 1671 10518 10528
intro 10529
= 1667 0
+ 1663 4920
= 10532 0
+ 10445 4925
= 10534 0
= 0 1668
subst 10536 1668 1668 10513 10513
+ 1662 4925
= 10538 10470
refl 10538
law 10540
subst 10539 4925 57 4935 10541
= 10534 4939
refl 10534
law 10544
subst 10543 10445 1662 10480 10545
subst 10535 10538 1668 10542 10546
subst 10535 1668 1668 10537 10547
+ 1663 4951
+ 10445 5
= 10549 10550
spec 10493 1 10502
spec 10551 57 10552
subst 10533 10534 1668 10548 10553
+ 1663 0
= 1667 10555
refl 1667
law 10557
subst 10556 57 4920 4990 10558
= 1667 1167
refl 1663
law 10561
subst 10560 1663 1663 10562 10558
subst 10531 1667 10532 10559 10563
subst 10531 10532 1668 10554 10564
mp 1669 10530 10565
intro 10566
= 1665 0
s 1657
= 10569 0
spec 1168 1657 2198
subst 10570 1661 1663 2198 10571
= 1665 199
refl 1665
law 10574
subst 10573 1659 1657 2198 10575
subst 10568 10569 1663 10572 10576
mp 1666 10567 10577
intro 10578
= 1661 0
+ 1657 4920
= 10581 0
+ 1549 1
* 245 10583
+ 10584 1189
= 10585 0
+ 1651 245
= 10587 0
* 245 1553
+ 10589 1
= 10590 0
= 0 1663
subst 10592 1663 1663 10562 10562
= 1663 10470
subst 10594 1 1 3299 10562
= 10590 2
= 10589 1183
refl 10589
law 10598
subst 10597 1553 1555 2198 10599
refl 10590
law 10601
subst 10596 10589 1662 10600 10602
subst 10591 1663 1663 10595 10603
subst 10591 1663 1663 10593 10604
spec 1187 1549 2198
subst 10588 10590 1663 10605 10606
+ 1651 1189
+ 1651 0
= 10608 10609
refl 10608
law 10611
subst 10610 1189 245 3047 10612
= 10585 5048
= 10584 1183
spec 3 1549 2198
refl 10584
law 10617
subst 10615 10583 1549 10616 10618
refl 10585
law 10620
subst 10614 10584 1651 10619 10621
subst 10586 10608 10587 10613 10622
subst 10586 10587 1663 10607 10623
+ 1657 4951
+ 10584 275
= 10625 10626
+ 1651 8
+ 10628 4951
+ 10584 11
= 10629 10630
all 10631
+ 10628 1173
+ 1549 20
* 245 10634
+ 10635 11
= 10633 10636
all 10637
all 10638
spec 1181 1549 2198
spec 10639 1 10640
spec 10632 57 10641
spec 10627 57 10642
subst 10582 10585 1663 10624 10643
+ 1657 0
= 1661 10645
refl 1661
law 10647
subst 10646 57 4920 4990 10648
= 1661 1167
refl 1657
law 10651
subst 10650 1657 1657 10652 10648
subst 10580 1661 10581 10649 10653
subst 10580 10581 1663 10644 10654
mp 1664 10579 10655
intro 10656
= 1659 0
s 1652
= 10659 0
spec 1168 1652 2198
subst 10660 1656 1657 2198 10661
= 1659 199
refl 1659
law 10664
subst 10663 1654 1652 2198 10665
subst 10658 10659 1657 10662 10666
mp 1660 10657 10667
intro 10668
= 1656 0
+ 1652 4920
= 10671 0
+ 10584 4925
= 10673 0
= 0 1657
subst 10675 1657 1657 10652 10652
+ 1651 4925
= 10677 10609
refl 10677
law 10679
subst 10678 4925 57 4935 10680
= 10673 4939
refl 10673
law 10683
subst 10682 10584 1651 10619 10684
subst 10674 10677 1657 10681 10685
subst 10674 1657 1657 10676 10686
+ 1652 4951
+ 10584 5
= 10688 10689
spec 10632 1 10641
spec 10690 57 10691
subst 10672 10673 1657 10687 10692
+ 1652 0
= 1656 10694
refl 1656
law 10696
subst 10695 57 4920 4990 10697
= 1656 1167
refl 1652
law 10700
subst 10699 1652 1652 10701 10697
subst 10670 1656 10671 10698 10702
subst 10670 10671 1657 10693 10703
mp 1658 10669 10704
intro 10705
= 1654 0
s 1646
= 10708 0
spec 1168 1646 2198
subst 10709 1650 1652 2198 10710
= 1654 199
refl 1654
law 10713
subst 10712 1648 1646 2198 10714
subst 10707 10708 1652 10711 10715
mp 1655 10706 10716
intro 10717
= 1650 0
+ 1646 4920
= 10720 0
+ 1544 1
* 245 10722
+ 10723 1189
= 10724 0
+ 1640 245
= 10726 0
* 245 1548
+ 10728 1
= 10729 0
= 0 1652
subst 10731 1652 1652 10701 10701
= 1652 10609
subst 10733 1 1 3299 10701
= 10729 2
= 10728 1183
refl 10728
law 10737
subst 10736 1548 1549 2198 10738
refl 10729
law 10740
subst 10735 10728 1651 10739 10741
subst 10730 1652 1652 10734 10742
subst 10730 1652 1652 10732 10743
spec 1187 1544 2198
subst 10727 10729 1652 10744 10745
+ 1640 1189
+ 1640 0
= 10747 10748
refl 10747
law 10750
subst 10749 1189 245 3047 10751
= 10724 5048
= 10723 1183
spec 3 1544 2198
refl 10723
law 10756
subst 10754 10722 1544 10755 10757
refl 10724
law 10759
subst 10753 10723 1640 10758 10760
subst 10725 10747 10726 10752 10761
subst 10725 10726 1652 10746 10762
+ 1646 4951
+ 10723 275
= 10764 10765
+ 1640 8
+ 10767 4951
+ 10723 11
= 10768 10769
all 10770
+ 10767 1173
+ 1544 20
* 245 10773
+ 10774 11
= 10772 10775
all 10776
all 10777
spec 1181 1544 2198
spec 10778 1 10779
spec 10771 57 10780
spec 10766 57 10781
subst 10721 10724 1652 10763 10782
+ 1646 0
= 1650 10784
refl 1650
law 10786
subst 10785 57 4920 4990 10787
= 1650 1167
refl 1646
law 10790
subst 10789 1646 1646 10791 10787
subst 10719 1650 10720 10788 10792
subst 10719 10720 1652 10783 10793
mp 1653 10718 10794
intro 10795
= 1648 0
s 1641
= 10798 0
spec 1168 1641 2198
subst 10799 1645 1646 2198 10800
= 1648 199
refl 1648
law 10803
subst 10802 1643 1641 2198 10804
subst 10797 10798 1646 10801 10805
mp 1649 10796 10806
intro 10807
= 1645 0
+ 1641 4920
= 10810 0
+ 10723 4925
= 10812 0
= 0 1646
subst 10814 1646 1646 10791 10791
+ 1640 4925
= 10816 10748
refl 10816
law 10818
subst 10817 4925 57 4935 10819
= 10812 4939
refl 10812
law 10822
subst 10821 10723 1640 10758 10823
subst 10813 10816 1646 10820 10824
subst 10813 1646 1646 10815 10825
+ 1641 4951
+ 10723 5
= 10827 10828
spec 10771 1 10780
spec 10829 57 10830
subst 10811 10812 1646 10826 10831
+ 1641 0
= 1645 10833
refl 1645
law 10835
subst 10834 57 4920 4990 10836
= 1645 1167
refl 1641
law 10839
subst 10838 1641 1641 10840 10836
subst 10809 1645 10810 10837 10841
subst 10809 10810 1646 10832 10842
mp 1647 10808 10843
intro 10844
= 1643 0
s 1635
= 10847 0
spec 1168 1635 2198
subst 10848 1639 1641 2198 10849
= 1643 199
refl 1643
law 10852
subst 10851 1637 1635 2198 10853
subst 10846 10847 1641 10850 10854
mp 1644 10845 10855
intro 10856
= 1639 0
+ 1635 4920
= 10859 0
+ 1538 1
* 245 10861
+ 10862 1189
= 10863 0
+ 1629 245
= 10865 0
* 245 1542
+ 10867 1
= 10868 0
= 0 1641
subst 10870 1641 1641 10840 10840
= 1641 10748
subst 10872 1 1 3299 10840
= 10868 2
= 10867 1183
refl 10867
law 10876
subst 10875 1542 1544 2198 10877
refl 10868
law 10879
subst 10874 10867 1640 10878 10880
subst 10869 1641 1641 10873 10881
subst 10869 1641 1641 10871 10882
spec 1187 1538 2198
subst 10866 10868 1641 10883 10884
+ 1629 1189
+ 1629 0
= 10886 10887
refl 10886
law 10889
subst 10888 1189 245 3047 10890
= 10863 5048
= 10862 1183
spec 3 1538 2198
refl 10862
law 10895
subst 10893 10861 1538 10894 10896
refl 10863
law 10898
subst 10892 10862 1629 10897 10899
subst 10864 10886 10865 10891 10900
subst 10864 10865 1641 10885 10901
+ 1635 4951
+ 10862 275
= 10903 10904
+ 1629 8
+ 10906 4951
+ 10862 11
= 10907 10908
all 10909
+ 10906 1173
+ 1538 20
* 245 10912
+ 10913 11
= 10911 10914
all 10915
all 10916
spec 1181 1538 2198
spec 10917 1 10918
spec 10910 57 10919
spec 10905 57 10920
subst 10860 10863 1641 10902 10921
+ 1635 0
= 1639 10923
refl 1639
law 10925
subst 10924 57 4920 4990 10926
= 1639 1167
refl 1635
law 10929
subst 10928 1635 1635 10930 10926
subst 10858 1639 10859 10927 10931
subst 10858 10859 1641 10922 10932
mp 1642 10857 10933
intro 10934
= 1637 0
s 1630
= 10937 0
spec 1168 1630 2198
subst 10938 1634 1635 2198 10939
= 1637 199
refl 1637
law 10942
subst 10941 1632 1630 2198 10943
subst 10936 10937 1635 10940 10944
mp 1638 10935 10945
intro 10946
= 1634 0
+ 1630 4920
= 10949 0
+ 10862 4925
= 10951 0
= 0 1635
subst 10953 1635 1635 10930 10930
+ 1629 4925
= 10955 10887
refl 10955
law 10957
subst 10956 4925 57 4935 10958
= 10951 4939
refl 10951
law 10961
subst 10960 10862 1629 10897 10962
subst 10952 10955 1635 10959 10963
subst 10952 1635 1635 10954 10964
+ 1630 4951
+ 10862 5
= 10966 10967
spec 10910 1 10919
spec 10968 57 10969
subst 10950 10951 1635 10965 10970
+ 1630 0
= 1634 10972
refl 1634
law 10974
subst 10973 57 4920 4990 10975
= 1634 1167
refl 1630
law 10978
subst 10977 1630 1630 10979 10975
subst 10948 1634 10949 10976 10980
subst 10948 10949 1635 10971 10981
mp 1636 10947 10982
intro 10983
= 1632 0
s 1624
= 10986 0
spec 1168 1624 2198
subst 10987 1628 1630 2198 10988
= 1632 199
refl 1632
law 10991
subst 10990 1626 1624 2198 10992
subst 10985 10986 1630 10989 10993
mp 1633 10984 10994
intro 10995
= 1628 0
+ 1624 4920
= 10998 0
+ 1533 1
* 245 11000
+ 11001 1189
= 11002 0
+ 1618 245
= 11004 0
* 245 1537
+ 11006 1
= 11007 0
= 0 1630
subst 11009 1630 1630 10979 10979
= 1630 10887
subst 11011 1 1 3299 10979
= 11007 2
= 11006 1183
refl 11006
law 11015
subst 11014 1537 1538 2198 11016
refl 11007
law 11018
subst 11013 11006 1629 11017 11019
subst 11008 1630 1630 11012 11020
subst 11008 1630 1630 11010 11021
spec 1187 1533 2198
subst 11005 11007 1630 11022 11023
+ 1618 1189
+ 1618 0
= 11025 11026
refl 11025
law 11028
subst 11027 1189 245 3047 11029
= 11002 5048
= 11001 1183
spec 3 1533 2198
refl 11001
law 11034
subst 11032 11000 1533 11033 11035
refl 11002
law 11037
subst 11031 11001 1618 11036 11038
subst 11003 11025 11004 11030 11039
subst 11003 11004 1630 11024 11040
+ 1624 4951
+ 11001 275
= 11042 11043
+ 1618 8
+ 11045 4951
+ 11001 11
= 11046 11047
all 11048
+ 11045 1173
+ 1533 20
* 245 11051
+ 11052 11
= 11050 11053
all 11054
all 11055
spec 1181 1533 2198
spec 11056 1 11057
spec 11049 57 11058
spec 11044 57 11059
subst 10999 11002 1630 11041 11060
+ 1624 0
= 1628 11062
refl 1628
law 11064
subst 11063 57 4920 4990 11065
= 1628 1167
refl 1624
law 11068
subst 11067 1624 1624 11069 11065
subst 10997 1628 10998 11066 11070
subst 10997 10998 1630 11061 11071
mp 1631 10996 11072
intro 11073
= 1626 0
s 1619
= 11076 0
spec 1168 1619 2198
subst 11077 1623 1624 2198 11078
= 1626 199
refl 1626
law 11081
subst 11080 1621 1619 2198 11082
subst 11075 11076 1624 11079 11083
mp 1627 11074 11084
intro 11085
= 1623 0
+ 1619 4920
= 11088 0
+ 11001 4925
= 11090 0
= 0 1624
subst 11092 1624 1624 11069 11069
+ 1618 4925
= 11094 11026
refl 11094
law 11096
subst 11095 4925 57 4935 11097
= 11090 4939
refl 11090
law 11100
subst 11099 11001 1618 11036 11101
subst 11091 11094 1624 11098 11102
subst 11091 1624 1624 11093 11103
+ 1619 4951
+ 11001 5
= 11105 11106
spec 11049 1 11058
spec 11107 57 11108
subst 11089 11090 1624 11104 11109
+ 1619 0
= 1623 11111
refl 1623
law 11113
subst 11112 57 4920 4990 11114
= 1623 1167
refl 1619
law 11117
subst 11116 1619 1619 11118 11114
subst 11087 1623 11088 11115 11119
subst 11087 11088 1624 11110 11120
mp 1625 11086 11121
intro 11122
= 1621 0
s 1613
= 11125 0
spec 1168 1613 2198
subst 11126 1617 1619 2198 11127
= 1621 199
refl 1621
law 11130
subst 11129 1615 1613 2198 11131
subst 11124 11125 1619 11128 11132
mp 1622 11123 11133
intro 11134
= 1617 0
+ 1613 4920
= 11137 0
+ 1271 1
* 245 11139
+ 11140 1189
= 11141 0
+ 1299 245
= 11143 0
* 245 1531
+ 11145 1
= 11146 0
= 0 1619
subst 11148 1619 1619 11118 11118
= 1619 11026
subst 11150 1 1 3299 11118
= 11146 2
= 11145 1183
refl 11145
law 11154
subst 11153 1531 1533 2198 11155
refl 11146
law 11157
subst 11152 11145 1618 11156 11158
subst 11147 1619 1619 11151 11159
subst 11147 1619 1619 11149 11160
spec 1187 1271 2198
subst 11144 11146 1619 11161 11162
+ 1299 1189
+ 1299 0
= 11164 11165
refl 11164
law 11167
subst 11166 1189 245 3047 11168
= 11141 5048
= 11140 1183
spec 3 1271 2198
refl 11140
law 11173
subst 11171 11139 1271 11172 11174
refl 11141
law 11176
subst 11170 11140 1299 11175 11177
subst 11142 11164 11143 11169 11178
subst 11142 11143 1619 11163 11179
+ 1613 4951
+ 11140 275
= 11181 11182
+ 1299 8
+ 11184 4951
+ 11140 11
= 11185 11186
all 11187
+ 11184 1173
+ 1271 20
* 245 11190
+ 11191 11
= 11189 11192
all 11193
all 11194
spec 1181 1271 2198
spec 11195 1 11196
spec 11188 57 11197
spec 11183 57 11198
subst 11138 11141 1619 11180 11199
+ 1613 0
= 1617 11201
refl 1617
law 11203
subst 11202 57 4920 4990 11204
= 1617 1167
refl 1613
law 11207
subst 11206 1613 1613 11208 11204
subst 11136 1617 11137 11205 11209
subst 11136 11137 1619 11200 11210
mp 1620 11135 11211
intro 11212
= 1615 0
s 1300
= 11215 0
spec 1168 1300 2198
subst 11216 1612 1613 2198 11217
= 1615 199
refl 1615
law 11220
subst 11219 1610 1300 2198 11221
subst 11214 11215 1613 11218 11222
mp 1616 11213 11223
intro 11224
= 1612 0
+ 1300 4920
= 11227 0
+ 11140 4925
= 11229 0
= 0 1613
subst 11231 1613 1613 11208 11208
+ 1299 4925
= 11233 11165
refl 11233
law 11235
subst 11234 4925 57 4935 11236
= 11229 4939
refl 11229
law 11239
subst 11238 11140 1299 11175 11240
subst 11230 11233 1613 11237 11241
subst 11230 1613 1613 11232 11242
+ 1300 4951
+ 11140 5
= 11244 11245
spec 11188 1 11197
spec 11246 57 11247
subst 11228 11229 1613 11243 11248
+ 1300 0
= 1612 11250
refl 1612
law 11252
subst 11251 57 4920 4990 11253
= 1612 1167
refl 1300
law 11256
subst 11255 1300 1300 11257 11253
subst 11226 1612 11227 11254 11258
subst 11226 11227 1613 11249 11259
mp 1614 11225 11260
intro 11261
= 1610 0
s 1604
= 11264 0
spec 1168 1604 2198
subst 11265 1608 1300 2198 11266
= 1610 199
refl 1610
law 11269
subst 11268 1606 1604 2198 11270
subst 11263 11264 1300 11267 11271
mp 1611 11262 11272
intro 11273
= 1608 0
+ 1604 4920
= 11276 0
* 245 4545
+ 11278 1189
= 11279 0
+ 1283 245
= 11281 0
* 245 1270
+ 11283 1
= 11284 0
= 0 1300
subst 11286 1300 1300 11257 11257
= 1300 11165
subst 11288 1 1 3299 11257
= 11284 2
= 11283 1183
refl 11283
law 11292
subst 11291 1270 1271 2198 11293
refl 11284
law 11295
subst 11290 11283 1299 11294 11296
subst 11285 1300 1300 11289 11297
subst 11285 1300 1300 11287 11298
spec 1187 1266 2198
subst 11282 11284 1300 11299 11300
+ 1283 1189
= 11302 4474
refl 11302
law 11304
subst 11303 1189 245 3047 11305
= 11279 5048
= 11278 1183
refl 11278
law 11309
subst 11308 4545 1266 4546 11310
refl 11279
law 11312
subst 11307 11278 1283 11311 11313
subst 11280 11302 11281 11306 11314
subst 11280 11281 1300 11301 11315
+ 1604 4951
+ 11278 275
= 11317 11318
+ 1283 8
+ 11320 4951
+ 11278 11
= 11321 11322
all 11323
+ 11320 1173
+ 1266 20
* 245 11326
+ 11327 11
= 11325 11328
all 11329
all 11330
spec 1181 1266 2198
spec 11331 1 11332
spec 11324 57 11333
spec 11319 57 11334
subst 11277 11279 1300 11316 11335
+ 1604 0
= 1608 11337
refl 1608
law 11339
subst 11338 57 4920 4990 11340
= 1608 1167
refl 1604
law 11343
subst 11342 1604 1604 11344 11340
subst 11275 1608 11276 11341 11345
subst 11275 11276 1300 11336 11346
mp 1609 11274 11347
intro 11348
= 1606 0
s 1284
= 11351 0
spec 1168 1284 2198
subst 11352 1603 1604 2198 11353
= 1606 199
refl 1606
law 11356
subst 11355 1601 1284 2198 11357
subst 11350 11351 1604 11354 11358
mp 1607 11349 11359
intro 11360
= 1603 0
+ 1284 4920
= 11363 0
+ 11278 4925
= 11365 0
= 0 1604
subst 11367 1604 1604 11344 11344
+ 1283 4925
= 11369 4474
refl 11369
law 11371
subst 11370 4925 57 4935 11372
= 11365 4939
refl 11365
law 11375
subst 11374 11278 1283 11311 11376
subst 11366 11369 1604 11373 11377
subst 11366 1604 1604 11368 11378
+ 1284 4951
+ 11278 5
= 11380 11381
spec 11324 1 11333
spec 11382 57 11383
subst 11364 11365 1604 11379 11384
= 1603 4497
refl 1603
law 11387
subst 11386 57 4920 4990 11388
= 1603 1167
subst 11390 1284 1284 4483 11388
subst 11362 1603 11363 11389 11391
subst 11362 11363 1604 11385 11392
mp 1605 11361 11393
intro 11394
= 1601 0
s 1465
= 11397 0
spec 1168 1465 2198
subst 11398 1499 1284 2198 11399
= 1601 199
refl 1601
law 11402
subst 11401 1599 1465 2198 11403
subst 11396 11397 1284 11400 11404
mp 1602 11395 11405
intro 11406
= 1599 0
s 1593
= 11409 0
spec 1168 1593 2198
subst 11410 1597 1465 2198 11411
= 1599 199
refl 1599
law 11414
subst 11413 1595 1593 2198 11415
subst 11408 11409 1465 11412 11416
mp 1600 11407 11417
intro 11418
= 1597 0
+ 1593 4920
= 11421 0
+ 1260 1
* 245 11423
+ 11424 4925
= 11425 0
= 0 1465
refl 1465
law 11428
subst 11427 1465 1465 11429 11429
+ 1464 4925
+ 1464 0
= 11431 11432
refl 11431
law 11434
subst 11433 4925 57 4935 11435
= 11425 4939
= 11424 1183
spec 3 1260 2198
refl 11424
law 11440
subst 11438 11423 1260 11439 11441
refl 11425
law 11443
subst 11437 11424 1464 11442 11444
subst 11426 11431 1465 11436 11445
subst 11426 1465 1465 11430 11446
+ 1593 4951
+ 11424 5
= 11448 11449
+ 1464 8
+ 11451 4951
+ 11424 11
= 11452 11453
all 11454
+ 11451 1173
+ 1260 20
* 245 11457
+ 11458 11
= 11456 11459
all 11460
all 11461
spec 1181 1260 2198
spec 11462 1 11463
spec 11455 1 11464
spec 11450 57 11465
subst 11422 11425 1465 11447 11466
+ 1593 0
= 1597 11468
refl 1597
law 11470
subst 11469 57 4920 4990 11471
= 1597 1167
refl 1593
law 11474
subst 11473 1593 1593 11475 11471
subst 11420 1597 11421 11472 11476
subst 11420 11421 1465 11467 11477
mp 1598 11419 11478
intro 11479
= 1595 0
s 1588
= 11482 0
spec 1168 1588 2198
subst 11483 1592 1593 2198 11484
= 1595 199
refl 1595
law 11487
subst 11486 1590 1588 2198 11488
subst 11481 11482 1593 11485 11489
mp 1596 11480 11490
intro 11491
= 1592 0
+ 1588 4920
= 11494 0
+ 1255 1
* 245 11496
+ 11497 1189
= 11498 0
+ 1582 245
= 11500 0
* 245 1259
+ 11502 1
= 11503 0
= 0 1593
subst 11505 1593 1593 11475 11475
= 1593 11432
subst 11507 1 1 3299 11475
= 11503 2
= 11502 1183
refl 11502
law 11511
subst 11510 1259 1260 2198 11512
refl 11503
law 11514
subst 11509 11502 1464 11513 11515
subst 11504 1593 1593 11508 11516
subst 11504 1593 1593 11506 11517
spec 1187 1255 2198
subst 11501 11503 1593 11518 11519
+ 1582 1189
+ 1582 0
= 11521 11522
refl 11521
law 11524
subst 11523 1189 245 3047 11525
= 11498 5048
= 11497 1183
spec 3 1255 2198
refl 11497
law 11530
subst 11528 11496 1255 11529 11531
refl 11498
law 11533
subst 11527 11497 1582 11532 11534
subst 11499 11521 11500 11526 11535
subst 11499 11500 1593 11520 11536
+ 1588 4951
+ 11497 275
= 11538 11539
+ 1582 8
+ 11541 4951
+ 11497 11
= 11542 11543
all 11544
+ 11541 1173
+ 1255 20
* 245 11547
+ 11548 11
= 11546 11549
all 11550
all 11551
spec 1181 1255 2198
spec 11552 1 11553
spec 11545 57 11554
spec 11540 57 11555
subst 11495 11498 1593 11537 11556
+ 1588 0
= 1592 11558
refl 1592
law 11560
subst 11559 57 4920 4990 11561
= 1592 1167
refl 1588
law 11564
subst 11563 1588 1588 11565 11561
subst 11493 1592 11494 11562 11566
subst 11493 11494 1593 11557 11567
mp 1594 11492 11568
intro 11569
= 1590 0
s 1583
= 11572 0
spec 1168 1583 2198
subst 11573 1587 1588 2198 11574
= 1590 199
refl 1590
law 11577
subst 11576 1585 1583 2198 11578
subst 11571 11572 1588 11575 11579
mp 1591 11570 11580
intro 11581
= 1587 0
+ 1583 4920
= 11584 0
+ 11497 4925
= 11586 0
= 0 1588
subst 11588 1588 1588 11565 11565
+ 1582 4925
= 11590 11522
refl 11590
law 11592
subst 11591 4925 57 4935 11593
= 11586 4939
refl 11586
law 11596
subst 11595 11497 1582 11532 11597
subst 11587 11590 1588 11594 11598
subst 11587 1588 1588 11589 11599
+ 1583 4951
+ 11497 5
= 11601 11602
spec 11545 1 11554
spec 11603 57 11604
subst 11585 11586 1588 11600 11605
+ 1583 0
= 1587 11607
refl 1587
law 11609
subst 11608 57 4920 4990 11610
= 1587 1167
refl 1583
law 11613
subst 11612 1583 1583 11614 11610
subst 11583 1587 11584 11611 11615
subst 11583 11584 1588 11606 11616
mp 1589 11582 11617
intro 11618
= 1585 0
s 1577
= 11621 0
spec 1168 1577 2198
subst 11622 1581 1583 2198 11623
= 1585 199
refl 1585
law 11626
subst 11625 1579 1577 2198 11627
subst 11620 11621 1583 11624 11628
mp 1586 11619 11629
intro 11630
= 1581 0
+ 1577 4920
= 11633 0
+ 1249 1
* 245 11635
+ 11636 1189
= 11637 0
+ 1571 245
= 11639 0
* 245 1253
+ 11641 1
= 11642 0
= 0 1583
subst 11644 1583 1583 11614 11614
= 1583 11522
subst 11646 1 1 3299 11614
= 11642 2
= 11641 1183
refl 11641
law 11650
subst 11649 1253 1255 2198 11651
refl 11642
law 11653
subst 11648 11641 1582 11652 11654
subst 11643 1583 1583 11647 11655
subst 11643 1583 1583 11645 11656
spec 1187 1249 2198
subst 11640 11642 1583 11657 11658
+ 1571 1189
+ 1571 0
= 11660 11661
refl 11660
law 11663
subst 11662 1189 245 3047 11664
= 11637 5048
= 11636 1183
spec 3 1249 2198
refl 11636
law 11669
subst 11667 11635 1249 11668 11670
refl 11637
law 11672
subst 11666 11636 1571 11671 11673
subst 11638 11660 11639 11665 11674
subst 11638 11639 1583 11659 11675
+ 1577 4951
+ 11636 275
= 11677 11678
+ 1571 8
+ 11680 4951
+ 11636 11
= 11681 11682
all 11683
+ 11680 1173
+ 1249 20
* 245 11686
+ 11687 11
= 11685 11688
all 11689
all 11690
spec 1181 1249 2198
spec 11691 1 11692
spec 11684 57 11693
spec 11679 57 11694
subst 11634 11637 1583 11676 11695
+ 1577 0
= 1581 11697
refl 1581
law 11699
subst 11698 57 4920 4990 11700
= 1581 1167
refl 1577
law 11703
subst 11702 1577 1577 11704 11700
subst 11632 1581 11633 11701 11705
subst 11632 11633 1583 11696 11706
mp 1584 11631 11707
intro 11708
= 1579 0
s 1572
= 11711 0
spec 1168 1572 2198
subst 11712 1576 1577 2198 11713
= 1579 199
refl 1579
law 11716
subst 11715 1574 1572 2198 11717
subst 11710 11711 1577 11714 11718
mp 1580 11709 11719
intro 11720
= 1576 0
+ 1572 4920
= 11723 0
+ 11636 4925
= 11725 0
= 0 1577
subst 11727 1577 1577 11704 11704
+ 1571 4925
= 11729 11661
refl 11729
law 11731
subst 11730 4925 57 4935 11732
= 11725 4939
refl 11725
law 11735
subst 11734 11636 1571 11671 11736
subst 11726 11729 1577 11733 11737
subst 11726 1577 1577 11728 11738
+ 1572 4951
+ 11636 5
= 11740 11741
spec 11684 1 11693
spec 11742 57 11743
subst 11724 11725 1577 11739 11744
+ 1572 0
= 1576 11746
refl 1576
law 11748
subst 11747 57 4920 4990 11749
= 1576 1167
refl 1572
law 11752
subst 11751 1572 1572 11753 11749
subst 11722 1576 11723 11750 11754
subst 11722 11723 1577 11745 11755
mp 1578 11721 11756
intro 11757
= 1574 0
s 1339
= 11760 0
spec 1168 1339 2198
subst 11761 1570 1572 2198 11762
= 1574 199
refl 1574
law 11765
subst 11764 1568 1339 2198 11766
subst 11759 11760 1572 11763 11767
mp 1575 11758 11768
intro 11769
= 1570 0
+ 1339 4920
= 11772 0
* 245 3294
+ 11774 1189
= 11775 0
+ 1335 245
= 11777 0
* 245 1248
+ 11779 1
= 11780 0
= 0 1572
subst 11782 1572 1572 11753 11753
= 1572 11661
subst 11784 1 1 3299 11753
= 11780 2
= 11779 1183
refl 11779
law 11788
subst 11787 1248 1249 2198 11789
refl 11780
law 11791
subst 11786 11779 1571 11790 11792
subst 11781 1572 1572 11785 11793
subst 11781 1572 1572 11783 11794
spec 1187 1244 2198
subst 11778 11780 1572 11795 11796
+ 1335 1189
+ 1335 0
= 11798 11799
refl 11798
law 11801
subst 11800 1189 245 3047 11802
= 11775 5048
= 11774 1183
refl 11774
law 11806
subst 11805 3294 1244 3295 11807
refl 11775
law 11809
subst 11804 11774 1335 11808 11810
subst 11776 11798 11777 11803 11811
subst 11776 11777 1572 11797 11812
+ 1339 4951
+ 11774 275
= 11814 11815
+ 1335 8
+ 11817 4951
+ 11774 11
= 11818 11819
all 11820
+ 11817 1173
+ 1244 20
* 245 11823
+ 11824 11
= 11822 11825
all 11826
all 11827
spec 1181 1244 2198
spec 11828 1 11829
spec 11821 57 11830
spec 11816 57 11831
subst 11773 11775 1572 11813 11832
+ 1339 0
= 1570 11834
refl 1570
law 11836
subst 11835 57 4920 4990 11837
= 1570 1167
subst 11839 1339 1339 3383 11837
subst 11771 1570 11772 11838 11840
subst 11771 11772 1572 11833 11841
mp 1573 11770 11842
intro 11843
= 1568 0
s 1336
= 11846 0
spec 1168 1336 2198
subst 11847 1338 1339 2198 11848
= 1568 199
refl 1568
law 11851
subst 11850 1566 1336 2198 11852
subst 11845 11846 1339 11849 11853
mp 1569 11844 11854
intro 11855
= 1566 0
s 1560
= 11858 0
spec 1168 1560 2198
subst 11859 1564 1336 2198 11860
= 1566 199
refl 1566
law 11863
subst 11862 1562 1560 2198 11864
subst 11857 11858 1336 11861 11865
mp 1567 11856 11866
intro 11867
= 1564 0
+ 1560 4920
= 11870 0
+ 1238 1
* 245 11872
+ 11873 1189
= 11874 0
+ 1554 245
= 11876 0
* 245 1242
+ 11878 1
= 11879 0
= 0 1336
refl 1336
law 11882
subst 11881 1336 1336 11883 11883
= 1336 11799
subst 11885 1 1 3299 11883
= 11879 2
= 11878 1183
refl 11878
law 11889
subst 11888 1242 1244 2198 11890
refl 11879
law 11892
subst 11887 11878 1335 11891 11893
subst 11880 1336 1336 11886 11894
subst 11880 1336 1336 11884 11895
spec 1187 1238 2198
subst 11877 11879 1336 11896 11897
+ 1554 1189
+ 1554 0
= 11899 11900
refl 11899
law 11902
subst 11901 1189 245 3047 11903
= 11874 5048
= 11873 1183
spec 3 1238 2198
refl 11873
law 11908
subst 11906 11872 1238 11907 11909
refl 11874
law 11911
subst 11905 11873 1554 11910 11912
subst 11875 11899 11876 11904 11913
subst 11875 11876 1336 11898 11914
+ 1560 4951
+ 11873 275
= 11916 11917
+ 1554 8
+ 11919 4951
+ 11873 11
= 11920 11921
all 11922
+ 11919 1173
+ 1238 20
* 245 11925
+ 11926 11
= 11924 11927
all 11928
all 11929
spec 1181 1238 2198
spec 11930 1 11931
spec 11923 57 11932
spec 11918 57 11933
subst 11871 11874 1336 11915 11934
+ 1560 0
= 1564 11936
refl 1564
law 11938
subst 11937 57 4920 4990 11939
= 1564 1167
refl 1560
law 11942
subst 11941 1560 1560 11943 11939
subst 11869 1564 11870 11940 11944
subst 11869 11870 1336 11935 11945
mp 1565 11868 11946
intro 11947
= 1562 0
s 1555
= 11950 0
spec 1168 1555 2198
subst 11951 1559 1560 2198 11952
= 1562 199
refl 1562
law 11955
subst 11954 1557 1555 2198 11956
subst 11949 11950 1560 11953 11957
mp 1563 11948 11958
intro 11959
= 1559 0
+ 1555 4920
= 11962 0
+ 11873 4925
= 11964 0
= 0 1560
subst 11966 1560 1560 11943 11943
+ 1554 4925
= 11968 11900
refl 11968
law 11970
subst 11969 4925 57 4935 11971
= 11964 4939
refl 11964
law 11974
subst 11973 11873 1554 11910 11975
subst 11965 11968 1560 11972 11976
subst 11965 1560 1560 11967 11977
+ 1555 4951
+ 11873 5
= 11979 11980
spec 11923 1 11932
spec 11981 57 11982
subst 11963 11964 1560 11978 11983
+ 1555 0
= 1559 11985
refl 1559
law 11987
subst 11986 57 4920 4990 11988
= 1559 1167
refl 1555
law 11991
subst 11990 1555 1555 11992 11988
subst 11961 1559 11962 11989 11993
subst 11961 11962 1560 11984 11994
mp 1561 11960 11995
intro 11996
= 1557 0
s 1549
= 11999 0
spec 1168 1549 2198
subst 12000 1553 1555 2198 12001
= 1557 199
refl 1557
law 12004
subst 12003 1551 1549 2198 12005
subst 11998 11999 1555 12002 12006
mp 1558 11997 12007
intro 12008
= 1553 0
+ 1549 4920
= 12011 0
+ 1233 1
* 245 12013
+ 12014 1189
= 12015 0
+ 1543 245
= 12017 0
* 245 1237
+ 12019 1
= 12020 0
= 0 1555
subst 12022 1555 1555 11992 11992
= 1555 11900
subst 12024 1 1 3299 11992
= 12020 2
= 12019 1183
refl 12019
law 12028
subst 12027 1237 1238 2198 12029
refl 12020
law 12031
subst 12026 12019 1554 12030 12032
subst 12021 1555 1555 12025 12033
subst 12021 1555 1555 12023 12034
spec 1187 1233 2198
subst 12018 12020 1555 12035 12036
+ 1543 1189
+ 1543 0
= 12038 12039
refl 12038
law 12041
subst 12040 1189 245 3047 12042
= 12015 5048
= 12014 1183
spec 3 1233 2198
refl 12014
law 12047
subst 12045 12013 1233 12046 12048
refl 12015
law 12050
subst 12044 12014 1543 12049 12051
subst 12016 12038 12017 12043 12052
subst 12016 12017 1555 12037 12053
+ 1549 4951
+ 12014 275
= 12055 12056
+ 1543 8
+ 12058 4951
+ 12014 11
= 12059 12060
all 12061
+ 12058 1173
+ 1233 20
* 245 12064
+ 12065 11
= 12063 12066
all 12067
all 12068
spec 1181 1233 2198
spec 12069 1 12070
spec 12062 57 12071
spec 12057 57 12072
subst 12012 12015 1555 12054 12073
+ 1549 0
= 1553 12075
refl 1553
law 12077
subst 12076 57 4920 4990 12078
= 1553 1167
refl 1549
law 12081
subst 12080 1549 1549 12082 12078
subst 12010 1553 12011 12079 12083
subst 12010 12011 1555 12074 12084
mp 1556 12009 12085
intro 12086
= 1551 0
s 1544
= 12089 0
spec 1168 1544 2198
subst 12090 1548 1549 2198 12091
= 1551 199
refl 1551
law 12094
subst 12093 1546 1544 2198 12095
subst 12088 12089 1549 12092 12096
mp 1552 12087 12097
intro 12098
= 1548 0
+ 1544 4920
= 12101 0
+ 12014 4925
= 12103 0
= 0 1549
subst 12105 1549 1549 12082 12082
+ 1543 4925
= 12107 12039
refl 12107
law 12109
subst 12108 4925 57 4935 12110
= 12103 4939
refl 12103
law 12113
subst 12112 12014 1543 12049 12114
subst 12104 12107 1549 12111 12115
subst 12104 1549 1549 12106 12116
+ 1544 4951
+ 12014 5
= 12118 12119
spec 12062 1 12071
spec 12120 57 12121
subst 12102 12103 1549 12117 12122
+ 1544 0
= 1548 12124
refl 1548
law 12126
subst 12125 57 4920 4990 12127
= 1548 1167
refl 1544
law 12130
subst 12129 1544 1544 12131 12127
subst 12100 1548 12101 12128 12132
subst 12100 12101 1549 12123 12133
mp 1550 12099 12134
intro 12135
= 1546 0
s 1538
= 12138 0
spec 1168 1538 2198
subst 12139 1542 1544 2198 12140
= 1546 199
refl 1546
law 12143
subst 12142 1540 1538 2198 12144
subst 12137 12138 1544 12141 12145
mp 1547 12136 12146
intro 12147
= 1542 0
+ 1538 4920
= 12150 0
+ 1227 1
* 245 12152
+ 12153 1189
= 12154 0
+ 1532 245
= 12156 0
* 245 1231
+ 12158 1
= 12159 0
= 0 1544
subst 12161 1544 1544 12131 12131
= 1544 12039
subst 12163 1 1 3299 12131
= 12159 2
= 12158 1183
refl 12158
law 12167
subst 12166 1231 1233 2198 12168
refl 12159
law 12170
subst 12165 12158 1543 12169 12171
subst 12160 1544 1544 12164 12172
subst 12160 1544 1544 12162 12173
spec 1187 1227 2198
subst 12157 12159 1544 12174 12175
+ 1532 1189
+ 1532 0
= 12177 12178
refl 12177
law 12180
subst 12179 1189 245 3047 12181
= 12154 5048
= 12153 1183
spec 3 1227 2198
refl 12153
law 12186
subst 12184 12152 1227 12185 12187
refl 12154
law 12189
subst 12183 12153 1532 12188 12190
subst 12155 12177 12156 12182 12191
subst 12155 12156 1544 12176 12192
+ 1538 4951
+ 12153 275
= 12194 12195
+ 1532 8
+ 12197 4951
+ 12153 11
= 12198 12199
all 12200
+ 12197 1173
+ 1227 20
* 245 12203
+ 12204 11
= 12202 12205
all 12206
all 12207
spec 1181 1227 2198
spec 12208 1 12209
spec 12201 57 12210
spec 12196 57 12211
subst 12151 12154 1544 12193 12212
+ 1538 0
= 1542 12214
refl 1542
law 12216
subst 12215 57 4920 4990 12217
= 1542 1167
refl 1538
law 12220
subst 12219 1538 1538 12221 12217
subst 12149 1542 12150 12218 12222
subst 12149 12150 1544 12213 12223
mp 1545 12148 12224
intro 12225
= 1540 0
s 1533
= 12228 0
spec 1168 1533 2198
subst 12229 1537 1538 2198 12230
= 1540 199
refl 1540
law 12233
subst 12232 1535 1533 2198 12234
subst 12227 12228 1538 12231 12235
mp 1541 12226 12236
intro 12237
= 1537 0
+ 1533 4920
= 12240 0
+ 12153 4925
= 12242 0
= 0 1538
subst 12244 1538 1538 12221 12221
+ 1532 4925
= 12246 12178
refl 12246
law 12248
subst 12247 4925 57 4935 12249
= 12242 4939
refl 12242
law 12252
subst 12251 12153 1532 12188 12253
subst 12243 12246 1538 12250 12254
subst 12243 1538 1538 12245 12255
+ 1533 4951
+ 12153 5
= 12257 12258
spec 12201 1 12210
spec 12259 57 12260
subst 12241 12242 1538 12256 12261
+ 1533 0
= 1537 12263
refl 1537
law 12265
subst 12264 57 4920 4990 12266
= 1537 1167
refl 1533
law 12269
subst 12268 1533 1533 12270 12266
subst 12239 1537 12240 12267 12271
subst 12239 12240 1538 12262 12272
mp 1539 12238 12273
intro 12274
= 1535 0
s 1271
= 12277 0
spec 1168 1271 2198
subst 12278 1531 1533 2198 12279
= 1535 199
refl 1535
law 12282
subst 12281 1273 1271 2198 12283
subst 12276 12277 1533 12280 12284
mp 1536 12275 12285
intro 12286
= 1531 0
+ 1271 4920
= 12289 0
* 245 4595
+ 12291 1189
= 12292 0
+ 1265 245
= 12294 0
* 245 1226
+ 12296 1
= 12297 0
= 0 1533
subst 12299 1533 1533 12270 12270
= 1533 12178
subst 12301 1 1 3299 12270
= 12297 2
= 12296 1183
refl 12296
law 12305
subst 12304 1226 1227 2198 12306
refl 12297
law 12308
subst 12303 12296 1532 12307 12309
subst 12298 1533 1533 12302 12310
subst 12298 1533 1533 12300 12311
spec 1187 1222 2198
subst 12295 12297 1533 12312 12313
+ 1265 1189
= 12315 4524
refl 12315
law 12317
subst 12316 1189 245 3047 12318
= 12292 5048
= 12291 1183
refl 12291
law 12322
subst 12321 4595 1222 4596 12323
refl 12292
law 12325
subst 12320 12291 1265 12324 12326
subst 12293 12315 12294 12319 12327
subst 12293 12294 1533 12314 12328
+ 1271 4951
+ 12291 275
= 12330 12331
+ 1265 8
+ 12333 4951
+ 12291 11
= 12334 12335
all 12336
+ 12333 1173
+ 1222 20
* 245 12339
+ 12340 11
= 12338 12341
all 12342
all 12343
spec 1181 1222 2198
spec 12344 1 12345
spec 12337 57 12346
spec 12332 57 12347
subst 12290 12292 1533 12329 12348
+ 1271 0
= 1531 12350
refl 1531
law 12352
subst 12351 57 4920 4990 12353
= 1531 1167
refl 1271
law 12356
subst 12355 1271 1271 12357 12353
subst 12288 1531 12289 12354 12358
subst 12288 12289 1533 12349 12359
mp 1534 12287 12360
intro 12361
= 1527 0
* 245 1495
+ 12364 1189
= 12365 0
* 245 1497
+ 12367 245
= 12368 0
* 245 1523
+ 12370 1
= 12371 0
subst 4041 1529 1529 4044 4044
= 1529 4050
subst 12374 1 1 3299 4044
= 12371 2
= 12370 1183
refl 12370
law 12378
subst 12377 1523 1525 2198 12379
refl 12371
law 12381
subst 12376 12370 1528 12380 12382
subst 12372 1529 1529 12375 12383
subst 12372 1529 1529 12373 12384
spec 1187 1497 2198
subst 12369 12371 1529 12385 12386
+ 12367 1189
+ 12367 0
= 12388 12389
refl 12388
law 12391
subst 12390 1189 245 3047 12392
= 12365 5048
= 12364 1183
refl 12364
law 12396
subst 12395 1495 1497 2198 12397
refl 12365
law 12399
subst 12394 12364 12367 12398 12400
subst 12366 12388 12368 12393 12401
subst 12366 12368 1529 12387 12402
+ 1453 0
+ 1382 12404
+ 12364 275
= 12405 12406
+ 1378 8
+ 12408 12404
+ 12364 11
= 12409 12410
all 12411
+ 12408 1173
+ 1375 20
* 245 12414
+ 12415 11
= 12413 12416
all 12417
all 12418
spec 1181 1375 2198
spec 12419 1448 12420
spec 12412 57 12421
spec 12407 57 12422
subst 12363 12365 1529 12403 12423
subst 3218 1459 1459 3488 3493
= 1527 3495
refl 1382
law 12427
subst 12426 1382 1382 12428 3493
subst 12363 1527 1527 12425 12429
subst 12363 1527 1529 12424 12430
mp 1530 12362 12431
intro 12432
= 1523 0
+ 1497 4920
= 12435 0
+ 1493 1
* 245 12437
+ 12438 1189
= 12439 0
+ 1496 245
= 12441 0
* 245 1519
+ 12443 1
= 12444 0
subst 4103 1525 1525 4083 4083
= 1525 4067
subst 12447 1 1 3299 4083
= 12444 2
= 12443 1183
refl 12443
law 12451
subst 12450 1519 1521 2198 12452
refl 12444
law 12454
subst 12449 12443 1524 12453 12455
subst 12445 1525 1525 12448 12456
subst 12445 1525 1525 12446 12457
spec 1187 1493 2198
subst 12442 12444 1525 12458 12459
+ 1496 1189
+ 1496 0
= 12461 12462
refl 12461
law 12464
subst 12463 1189 245 3047 12465
= 12439 5048
= 12438 1183
spec 3 1493 2198
refl 12438
law 12470
subst 12468 12437 1493 12469 12471
refl 12439
law 12473
subst 12467 12438 1496 12472 12474
subst 12440 12461 12441 12466 12475
subst 12440 12441 1525 12460 12476
+ 1497 4951
+ 12438 275
= 12478 12479
+ 1496 8
+ 12481 4951
+ 12438 11
= 12482 12483
all 12484
+ 12481 1173
+ 1493 20
* 245 12487
+ 12488 11
= 12486 12489
all 12490
all 12491
spec 1181 1493 2198
spec 12492 1 12493
spec 12485 57 12494
spec 12480 57 12495
subst 12436 12439 1525 12477 12496
+ 1497 0
= 1523 12498
refl 1523
law 12500
subst 12499 57 4920 4990 12501
= 1523 1167
refl 1497
law 12504
subst 12503 1497 1497 12505 12501
subst 12434 1523 12435 12502 12506
subst 12434 12435 1525 12497 12507
mp 1526 12433 12508
intro 12509
= 1519 0
+ 1493 4920
= 12512 0
+ 1489 1
* 245 12514
+ 12515 1189
= 12516 0
+ 1492 245
= 12518 0
* 245 1515
+ 12520 1
= 12521 0
subst 4153 1521 1521 4133 4133
= 1521 4124
subst 12524 1 1 3299 4133
= 12521 2
= 12520 1183
refl 12520
law 12528
subst 12527 1515 1517 2198 12529
refl 12521
law 12531
subst 12526 12520 1520 12530 12532
subst 12522 1521 1521 12525 12533
subst 12522 1521 1521 12523 12534
spec 1187 1489 2198
subst 12519 12521 1521 12535 12536
+ 1492 1189
+ 1492 0
= 12538 12539
refl 12538
law 12541
subst 12540 1189 245 3047 12542
= 12516 5048
= 12515 1183
spec 3 1489 2198
refl 12515
law 12547
subst 12545 12514 1489 12546 12548
refl 12516
law 12550
subst 12544 12515 1492 12549 12551
subst 12517 12538 12518 12543 12552
subst 12517 12518 1521 12537 12553
+ 1493 4951
+ 12515 275
= 12555 12556
+ 1492 8
+ 12558 4951
+ 12515 11
= 12559 12560
all 12561
+ 12558 1173
+ 1489 20
* 245 12564
+ 12565 11
= 12563 12566
all 12567
all 12568
spec 1181 1489 2198
spec 12569 1 12570
spec 12562 57 12571
spec 12557 57 12572
subst 12513 12516 1521 12554 12573
+ 1493 0
= 1519 12575
refl 1519
law 12577
subst 12576 57 4920 4990 12578
= 1519 1167
refl 1493
law 12581
subst 12580 1493 1493 12582 12578
subst 12511 1519 12512 12579 12583
subst 12511 12512 1521 12574 12584
mp 1522 12510 12585
intro 12586
= 1515 0
+ 1489 4920
= 12589 0
+ 1485 1
* 245 12591
+ 12592 1189
= 12593 0
+ 1488 245
= 12595 0
* 245 1511
+ 12597 1
= 12598 0
subst 4203 1517 1517 4183 4183
= 1517 4174
subst 12601 1 1 3299 4183
= 12598 2
= 12597 1183
refl 12597
law 12605
subst 12604 1511 1513 2198 12606
refl 12598
law 12608
subst 12603 12597 1516 12607 12609
subst 12599 1517 1517 12602 12610
subst 12599 1517 1517 12600 12611
spec 1187 1485 2198
subst 12596 12598 1517 12612 12613
+ 1488 1189
+ 1488 0
= 12615 12616
refl 12615
law 12618
subst 12617 1189 245 3047 12619
= 12593 5048
= 12592 1183
spec 3 1485 2198
refl 12592
law 12624
subst 12622 12591 1485 12623 12625
refl 12593
law 12627
subst 12621 12592 1488 12626 12628
subst 12594 12615 12595 12620 12629
subst 12594 12595 1517 12614 12630
+ 1489 4951
+ 12592 275
= 12632 12633
+ 1488 8
+ 12635 4951
+ 12592 11
= 12636 12637
all 12638
+ 12635 1173
+ 1485 20
* 245 12641
+ 12642 11
= 12640 12643
all 12644
all 12645
spec 1181 1485 2198
spec 12646 1 12647
spec 12639 57 12648
spec 12634 57 12649
subst 12590 12593 1517 12631 12650
+ 1489 0
= 1515 12652
refl 1515
law 12654
subst 12653 57 4920 4990 12655
= 1515 1167
refl 1489
law 12658
subst 12657 1489 1489 12659 12655
subst 12588 1515 12589 12656 12660
subst 12588 12589 1517 12651 12661
mp 1518 12587 12662
intro 12663
= 1511 0
+ 1485 4920
= 12666 0
+ 1481 1
* 245 12668
+ 12669 1189
= 12670 0
+ 1484 245
= 12672 0
* 245 1507
+ 12674 1
= 12675 0
subst 4253 1513 1513 4233 4233
= 1513 4224
subst 12678 1 1 3299 4233
= 12675 2
= 12674 1183
refl 12674
law 12682
subst 12681 1507 1509 2198 12683
refl 12675
law 12685
subst 12680 12674 1512 12684 12686
subst 12676 1513 1513 12679 12687
subst 12676 1513 1513 12677 12688
spec 1187 1481 2198
subst 12673 12675 1513 12689 12690
+ 1484 1189
+ 1484 0
= 12692 12693
refl 12692
law 12695
subst 12694 1189 245 3047 12696
= 12670 5048
= 12669 1183
spec 3 1481 2198
refl 12669
law 12701
subst 12699 12668 1481 12700 12702
refl 12670
law 12704
subst 12698 12669 1484 12703 12705
subst 12671 12692 12672 12697 12706
subst 12671 12672 1513 12691 12707
+ 1485 4951
+ 12669 275
= 12709 12710
+ 1484 8
+ 12712 4951
+ 12669 11
= 12713 12714
all 12715
+ 12712 1173
+ 1481 20
* 245 12718
+ 12719 11
= 12717 12720
all 12721
all 12722
spec 1181 1481 2198
spec 12723 1 12724
spec 12716 57 12725
spec 12711 57 12726
subst 12667 12670 1513 12708 12727
+ 1485 0
= 1511 12729
refl 1511
law 12731
subst 12730 57 4920 4990 12732
= 1511 1167
refl 1485
law 12735
subst 12734 1485 1485 12736 12732
subst 12665 1511 12666 12733 12737
subst 12665 12666 1513 12728 12738
mp 1514 12664 12739
intro 12740
= 1507 0
+ 1481 4920
= 12743 0
+ 1477 1
* 245 12745
+ 12746 1189
= 12747 0
+ 1480 245
= 12749 0
* 245 1505
+ 12751 1
= 12752 0
subst 4303 1509 1509 4283 4283
= 1509 4274
subst 12755 1 1 3299 4283
= 12752 2
= 12751 1183
refl 12751
law 12759
subst 12758 1505 1296 2198 12760
refl 12752
law 12762
subst 12757 12751 1508 12761 12763
subst 12753 1509 1509 12756 12764
subst 12753 1509 1509 12754 12765
spec 1187 1477 2198
subst 12750 12752 1509 12766 12767
+ 1480 1189
+ 1480 0
= 12769 12770
refl 12769
law 12772
subst 12771 1189 245 3047 12773
= 12747 5048
= 12746 1183
spec 3 1477 2198
refl 12746
law 12778
subst 12776 12745 1477 12777 12779
refl 12747
law 12781
subst 12775 12746 1480 12780 12782
subst 12748 12769 12749 12774 12783
subst 12748 12749 1509 12768 12784
+ 1481 4951
+ 12746 275
= 12786 12787
+ 1480 8
+ 12789 4951
+ 12746 11
= 12790 12791
all 12792
+ 12789 1173
+ 1477 20
* 245 12795
+ 12796 11
= 12794 12797
all 12798
all 12799
spec 1181 1477 2198
spec 12800 1 12801
spec 12793 57 12802
spec 12788 57 12803
subst 12744 12747 1509 12785 12804
+ 1481 0
= 1507 12806
refl 1507
law 12808
subst 12807 57 4920 4990 12809
= 1507 1167
refl 1481
law 12812
subst 12811 1481 1481 12813 12809
subst 12742 1507 12743 12810 12814
subst 12742 12743 1509 12805 12815
mp 1510 12741 12816
intro 12817
= 1505 0
+ 1477 4920
= 12820 0
+ 1473 1
* 245 12822
+ 12823 1189
= 12824 0
+ 1476 245
= 12826 0
* 245 1503
+ 12828 1
= 12829 0
subst 4353 1296 1296 4333 4333
= 1296 4324
subst 12832 1 1 3299 4333
= 12829 2
= 12828 1183
refl 12828
law 12836
subst 12835 1503 1292 2198 12837
refl 12829
law 12839
subst 12834 12828 1295 12838 12840
subst 12830 1296 1296 12833 12841
subst 12830 1296 1296 12831 12842
spec 1187 1473 2198
subst 12827 12829 1296 12843 12844
+ 1476 1189
+ 1476 0
= 12846 12847
refl 12846
law 12849
subst 12848 1189 245 3047 12850
= 12824 5048
= 12823 1183
spec 3 1473 2198
refl 12823
law 12855
subst 12853 12822 1473 12854 12856
refl 12824
law 12858
subst 12852 12823 1476 12857 12859
subst 12825 12846 12826 12851 12860
subst 12825 12826 1296 12845 12861
+ 1477 4951
+ 12823 275
= 12863 12864
+ 1476 8
+ 12866 4951
+ 12823 11
= 12867 12868
all 12869
+ 12866 1173
+ 1473 20
* 245 12872
+ 12873 11
= 12871 12874
all 12875
all 12876
spec 1181 1473 2198
spec 12877 1 12878
spec 12870 57 12879
spec 12865 57 12880
subst 12821 12824 1296 12862 12881
+ 1477 0
= 1505 12883
refl 1505
law 12885
subst 12884 57 4920 4990 12886
= 1505 1167
refl 1477
law 12889
subst 12888 1477 1477 12890 12886
subst 12819 1505 12820 12887 12891
subst 12819 12820 1296 12882 12892
mp 1506 12818 12893
intro 12894
= 1503 0
+ 1473 4920
= 12897 0
+ 4924 1189
= 12899 0
+ 1472 245
= 12901 0
* 245 1501
+ 12903 1
= 12904 0
subst 4403 1292 1292 4383 4383
= 1292 4374
subst 12907 1 1 3299 4383
= 12904 2
= 12903 1183
refl 12903
law 12911
subst 12910 1501 1288 2198 12912
refl 12904
law 12914
subst 12909 12903 1291 12913 12915
subst 12905 1292 1292 12908 12916
subst 12905 1292 1292 12906 12917
spec 1187 1469 2198
subst 12902 12904 1292 12918 12919
+ 1472 1189
= 12921 4933
refl 12921
law 12923
subst 12922 1189 245 3047 12924
= 12899 5048
refl 12899
law 12927
subst 12926 4924 1472 4945 12928
subst 12900 12921 12901 12925 12929
subst 12900 12901 1292 12920 12930
+ 1473 4951
+ 4924 275
= 12932 12933
spec 4959 57 4968
spec 12934 57 12935
subst 12898 12899 1292 12931 12936
+ 1473 0
= 1503 12938
refl 1503
law 12940
subst 12939 57 4920 4990 12941
= 1503 1167
subst 12943 1473 1473 4930 12941
subst 12896 1503 12897 12942 12944
subst 12896 12897 1292 12937 12945
mp 1504 12895 12946
intro 12947
= 1501 0
+ 1469 4920
= 12950 0
+ 9297 1189
= 12952 0
+ 1468 245
= 12954 0
* 245 1499
+ 12956 1
= 12957 0
subst 4453 1288 1288 4433 4433
= 1288 4424
subst 12960 1 1 3299 4433
= 12957 2
= 12956 1183
refl 12956
law 12964
subst 12963 1499 1284 2198 12965
refl 12957
law 12967
subst 12962 12956 1287 12966 12968
subst 12958 1288 1288 12961 12969
subst 12958 1288 1288 12959 12970
spec 1187 1465 2198
subst 12955 12957 1288 12971 12972
+ 1468 1189
= 12974 9305
refl 12974
law 12976
subst 12975 1189 245 3047 12977
= 12952 5048
refl 12952
law 12980
subst 12979 9297 1468 9315 12981
subst 12953 12974 12954 12978 12982
subst 12953 12954 1288 12973 12983
+ 1469 4951
+ 9297 275
= 12985 12986
spec 9328 57 9337
spec 12987 57 12988
subst 12951 12952 1288 12984 12989
+ 1469 0
= 1501 12991
refl 1501
law 12993
subst 12992 57 4920 4990 12994
= 1501 1167
subst 12996 1469 1469 9302 12994
subst 12949 1501 12950 12995 12997
subst 12949 12950 1288 12990 12998
mp 1502 12948 12999
intro 13000
= 1499 0
+ 1465 4920
= 13003 0
+ 11424 1189
= 13005 0
+ 1464 245
= 13007 0
* 245 1264
+ 13009 1
= 13010 0
subst 4503 1284 1284 4483 4483
= 1284 4474
subst 13013 1 1 3299 4483
= 13010 2
= 13009 1183
refl 13009
law 13017
subst 13016 1264 1266 2198 13018
refl 13010
law 13020
subst 13015 13009 1283 13019 13021
subst 13011 1284 1284 13014 13022
subst 13011 1284 1284 13012 13023
spec 1187 1260 2198
subst 13008 13010 1284 13024 13025
+ 1464 1189
= 13027 11432
refl 13027
law 13029
subst 13028 1189 245 3047 13030
= 13005 5048
refl 13005
law 13033
subst 13032 11424 1464 11442 13034
subst 13006 13027 13007 13031 13035
subst 13006 13007 1284 13026 13036
+ 1465 4951
+ 11424 275
= 13038 13039
spec 11455 57 11464
spec 13040 57 13041
subst 13004 13005 1284 13037 13042
+ 1465 0
= 1499 13044
refl 1499
law 13046
subst 13045 57 4920 4990 13047
= 1499 1167
subst 13049 1465 1465 11429 13047
subst 13002 1499 13003 13048 13050
subst 13002 13003 1284 13043 13051
mp 1500 13001 13052
intro 13053
= 1495 0
* 245 1491
+ 13056 4925
= 13057 0
= 0 1497
subst 13059 1497 1497 12505 12505
+ 1496 4925
= 13061 12462
refl 13061
law 13063
subst 13062 4925 57 4935 13064
= 13057 4939
= 13056 1183
refl 13056
law 13068
subst 13067 1491 1493 2198 13069
refl 13057
law 13071
subst 13066 13056 1496 13070 13072
subst 13058 13061 1497 13065 13073
subst 13058 1497 1497 13060 13074
+ 1442 0
+ 1375 13076
+ 13056 5
= 13077 13078
+ 1374 8
+ 13080 13076
+ 13056 11
= 13081 13082
all 13083
+ 13080 1173
+ 1371 20
* 245 13086
+ 13087 11
= 13085 13088
all 13089
all 13090
spec 1181 1371 2198
spec 13091 1437 13092
spec 13084 1 13093
spec 13079 57 13094
subst 13055 13057 1497 13075 13095
+ 1375 0
= 1495 13097
refl 1495
law 13099
subst 13098 1448 1448 3473 13100
+ 0 1448
= 1495 13102
refl 1375
law 13104
subst 13103 1375 1375 13105 13100
subst 13055 1495 1495 13101 13106
subst 13055 1495 1497 13096 13107
mp 1498 13054 13108
intro 13109
= 1491 0
* 245 1487
+ 13112 4925
= 13113 0
= 0 1493
subst 13115 1493 1493 12582 12582
+ 1492 4925
= 13117 12539
refl 13117
law 13119
subst 13118 4925 57 4935 13120
= 13113 4939
= 13112 1183
refl 13112
law 13124
subst 13123 1487 1489 2198 13125
refl 13113
law 13127
subst 13122 13112 1492 13126 13128
subst 13114 13117 1493 13121 13129
subst 13114 1493 1493 13116 13130
+ 1431 0
+ 1371 13132
+ 13112 5
= 13133 13134
+ 1370 8
+ 13136 13132
+ 13112 11
= 13137 13138
all 13139
+ 13136 1173
+ 1367 20
* 245 13142
+ 13143 11
= 13141 13144
all 13145
all 13146
spec 1181 1367 2198
spec 13147 1426 13148
spec 13140 1 13149
spec 13135 57 13150
subst 13111 13113 1493 13131 13151
+ 1371 0
= 1491 13153
refl 1491
law 13155
subst 13154 1437 1437 3458 13156
+ 0 1437
= 1491 13158
refl 1371
law 13160
subst 13159 1371 1371 13161 13156
subst 13111 1491 1491 13157 13162
subst 13111 1491 1493 13152 13163
mp 1494 13110 13164
intro 13165
= 1487 0
* 245 1483
+ 13168 4925
= 13169 0
= 0 1489
subst 13171 1489 1489 12659 12659
+ 1488 4925
= 13173 12616
refl 13173
law 13175
subst 13174 4925 57 4935 13176
= 13169 4939
= 13168 1183
refl 13168
law 13180
subst 13179 1483 1485 2198 13181
refl 13169
law 13183
subst 13178 13168 1488 13182 13184
subst 13170 13173 1489 13177 13185
subst 13170 1489 1489 13172 13186
+ 1420 0
+ 1367 13188
+ 13168 5
= 13189 13190
+ 1366 8
+ 13192 13188
+ 13168 11
= 13193 13194
all 13195
+ 13192 1173
+ 1363 20
* 245 13198
+ 13199 11
= 13197 13200
all 13201
all 13202
spec 1181 1363 2198
spec 13203 1415 13204
spec 13196 1 13205
spec 13191 57 13206
subst 13167 13169 1489 13187 13207
+ 1367 0
= 1487 13209
refl 1487
law 13211
subst 13210 1426 1426 3443 13212
+ 0 1426
= 1487 13214
refl 1367
law 13216
subst 13215 1367 1367 13217 13212
subst 13167 1487 1487 13213 13218
subst 13167 1487 1489 13208 13219
mp 1490 13166 13220
intro 13221
= 1483 0
* 245 1479
+ 13224 4925
= 13225 0
= 0 1485
subst 13227 1485 1485 12736 12736
+ 1484 4925
= 13229 12693
refl 13229
law 13231
subst 13230 4925 57 4935 13232
= 13225 4939
= 13224 1183
refl 13224
law 13236
subst 13235 1479 1481 2198 13237
refl 13225
law 13239
subst 13234 13224 1484 13238 13240
subst 13226 13229 1485 13233 13241
subst 13226 1485 1485 13228 13242
+ 1409 0
+ 1363 13244
+ 13224 5
= 13245 13246
+ 1362 8
+ 13248 13244
+ 13224 11
= 13249 13250
all 13251
+ 13248 1173
+ 1359 20
* 245 13254
+ 13255 11
= 13253 13256
all 13257
all 13258
spec 1181 1359 2198
spec 13259 1406 13260
spec 13252 1 13261
spec 13247 57 13262
subst 13223 13225 1485 13243 13263
+ 1363 0
= 1483 13265
refl 1483
law 13267
subst 13266 1415 1415 3428 13268
+ 0 1415
= 1483 13270
refl 1363
law 13272
subst 13271 1363 1363 13273 13268
subst 13223 1483 1483 13269 13274
subst 13223 1483 1485 13264 13275
mp 1486 13222 13276
intro 13277
= 1479 0
* 245 1475
+ 13280 4925
= 13281 0
= 0 1481
subst 13283 1481 1481 12813 12813
+ 1480 4925
= 13285 12770
refl 13285
law 13287
subst 13286 4925 57 4935 13288
= 13281 4939
= 13280 1183
refl 13280
law 13292
subst 13291 1475 1477 2198 13293
refl 13281
law 13295
subst 13290 13280 1480 13294 13296
subst 13282 13285 1481 13289 13297
subst 13282 1481 1481 13284 13298
+ 1359 6573
+ 13280 5
= 13300 13301
+ 1358 8
+ 13303 6573
+ 13280 11
= 13304 13305
all 13306
+ 13303 1173
+ 1355 20
* 245 13309
+ 13310 11
= 13308 13311
all 13312
all 13313
spec 1181 1355 2198
spec 13314 1345 13315
spec 13307 1 13316
spec 13302 57 13317
subst 13279 13281 1481 13299 13318
+ 1359 0
= 1479 13320
refl 1479
law 13322
subst 13321 1406 1406 3413 13323
+ 0 1406
= 1479 13325
refl 1359
law 13327
subst 13326 1359 1359 13328 13323
subst 13279 1479 1479 13324 13329
subst 13279 1479 1481 13319 13330
mp 1482 13278 13331
intro 13332
= 1475 0
* 245 1471
+ 13335 4925
= 13336 0
= 0 1477
subst 13338 1477 1477 12890 12890
+ 1476 4925
= 13340 12847
refl 13340
law 13342
subst 13341 4925 57 4935 13343
= 13336 4939
= 13335 1183
refl 13335
law 13347
subst 13346 1471 1473 2198 13348
refl 13336
law 13350
subst 13345 13335 1476 13349 13351
subst 13337 13340 1477 13344 13352
subst 13337 1477 1477 13339 13353
+ 1355 10090
+ 13335 5
= 13355 13356
+ 1354 8
+ 13358 10090
+ 13335 11
= 13359 13360
all 13361
+ 13358 1173
+ 1351 20
* 245 13364
+ 13365 11
= 13363 13366
all 13367
all 13368
spec 1181 1351 2198
spec 13369 1339 13370
spec 13362 1 13371
spec 13357 57 13372
subst 13334 13336 1477 13354 13373
+ 1355 0
= 1475 13375
refl 1475
law 13377
subst 13376 1345 1345 3398 13378
+ 0 1345
= 1475 13380
refl 1355
law 13382
subst 13381 1355 1355 13383 13378
subst 13334 1475 1475 13379 13384
subst 13334 1475 1477 13374 13385
mp 1478 13333 13386
intro 13387
= 1471 0
* 245 1467
+ 13390 4925
= 13391 0
= 13391 4939
= 13390 1183
refl 13390
law 13395
subst 13394 1467 1469 2198 13396
refl 13391
law 13398
subst 13393 13390 1472 13397 13399
subst 13392 4932 1473 4938 13400
subst 13392 1473 1473 4931 13401
+ 1351 11799
+ 13390 5
= 13403 13404
+ 6592 11799
+ 13390 11
= 13406 13407
all 13408
spec 6603 1244 6604
spec 13409 1 13410
spec 13405 57 13411
subst 13389 13391 1473 13402 13412
= 1471 3267
refl 1471
law 13415
subst 13414 1339 1339 3383 13416
+ 0 1339
= 1471 13418
subst 13419 1351 1351 6658 13416
subst 13389 1471 1471 13417 13420
subst 13389 1471 1473 13413 13421
mp 1474 13388 13422
intro 13423
= 1467 0
* 245 1463
+ 13426 3031
= 13427 0
+ 1468 3031
= 13429 9305
refl 13429
law 13431
subst 13430 3031 57 3035 13432
+ 0 3031
= 13427 13434
= 13426 1183
refl 13426
law 13437
subst 13436 1463 1465 2198 13438
refl 13427
law 13440
subst 13435 13426 1468 13439 13441
subst 13428 13429 1469 13433 13442
subst 13428 1469 1469 9303 13443
+ 1243 0
+ 1345 13445
+ 13426 275
= 13446 13447
+ 10109 13445
+ 13426 11
= 13449 13450
all 13451
spec 10120 1211 10121
spec 13452 57 13453
spec 13448 1 13454
subst 13425 13427 1469 13444 13455
= 1467 10126
refl 1467
law 13458
subst 13457 1244 1244 3368 13459
+ 0 1244
= 1467 13461
subst 13462 1345 1345 3398 13459
subst 13425 1467 1467 13460 13463
subst 13425 1467 1469 13456 13464
mp 1470 13424 13465
intro 13466
= 1463 0
* 245 1461
+ 13469 3031
= 13470 0
+ 1464 3031
= 13472 11432
refl 13472
law 13474
subst 13473 3031 57 3035 13475
= 13470 13434
= 13469 1183
refl 13469
law 13479
subst 13478 1461 1260 2198 13480
refl 13470
law 13482
subst 13477 13469 1464 13481 13483
subst 13471 13472 1465 13476 13484
subst 13471 1465 1465 11430 13485
+ 1210 0
+ 1339 13487
+ 13469 275
= 13488 13489
+ 11817 13487
+ 13469 11
= 13491 13492
all 13493
spec 11828 1195 11829
spec 13494 57 13495
spec 13490 1 13496
subst 13468 13470 1465 13486 13497
= 1463 11834
refl 1463
law 13500
subst 13499 1211 1211 3353 13501
+ 0 1211
= 1463 13503
subst 13504 1339 1339 3383 13501
subst 13468 1463 1463 13502 13505
subst 13468 1463 1465 13498 13506
mp 1466 13467 13507
intro 13508
= 1461 0
* 245 1215
+ 13511 4925
= 13512 0
= 0 1260
refl 1260
law 13515
subst 13514 1260 1260 13516 13516
+ 1254 4925
+ 1254 0
= 13518 13519
refl 13518
law 13521
subst 13520 4925 57 4935 13522
= 13512 4939
= 13511 1183
refl 13511
law 13526
subst 13525 1215 1216 2198 13527
refl 13512
law 13529
subst 13524 13511 1254 13528 13530
subst 13513 13518 1260 13523 13531
subst 13513 1260 1260 13517 13532
+ 1244 4674
+ 13511 5
= 13534 13535
+ 1243 8
+ 13537 4674
+ 13511 11
= 13538 13539
all 13540
+ 13537 1173
+ 1211 20
* 245 13543
+ 13544 11
= 13542 13545
all 13546
all 13547
spec 1181 1211 2198
spec 13548 57 13549
spec 13541 1 13550
spec 13536 57 13551
subst 13510 13512 1260 13533 13552
= 1461 3296
refl 1461
law 13555
subst 13554 1195 1195 3338 13556
+ 0 1195
= 1461 13558
subst 13559 1244 1244 3368 13556
subst 13510 1461 1461 13557 13560
subst 13510 1461 1260 13553 13561
mp 1462 13509 13562
intro 13563
= 1458 0
+ 1454 4920
= 13566 0
+ 1448 1
* 245 13568
+ 13569 4925
= 13570 0
= 0 1459
subst 13572 1459 1459 3488 3488
+ 1453 4925
= 13574 12404
refl 13574
law 13576
subst 13575 4925 57 4935 13577
= 13570 4939
= 13569 1183
spec 3 1448 2198
refl 13569
law 13582
subst 13580 13568 1448 13581 13583
refl 13570
law 13585
subst 13579 13569 1453 13584 13586
subst 13571 13574 1459 13578 13587
subst 13571 1459 1459 13573 13588
+ 1454 4951
+ 13569 5
= 13590 13591
+ 1453 8
+ 13593 4951
+ 13569 11
= 13594 13595
all 13596
+ 13593 1173
+ 1448 20
* 245 13599
+ 13600 11
= 13598 13601
all 13602
all 13603
spec 1181 1448 2198
spec 13604 1 13605
spec 13597 1 13606
spec 13592 57 13607
subst 13567 13570 1459 13589 13608
subst 3221 57 4920 4990 3225
= 1458 1167
refl 1454
law 13612
subst 13611 1454 1454 13613 3225
subst 13565 1458 13566 13610 13614
subst 13565 13566 1459 13609 13615
mp 1460 13564 13616
intro 13617
= 1456 0
* 245 1445
+ 13620 3325
= 13621 0
+ 1450 1191
= 13623 0
+ 1451 0
= 1452 13625
refl 1452
law 13627
subst 13626 1191 1191 4683 13628
+ 0 1191
= 13623 13630
= 0 1451
spec 3 1450 2198
refl 1451
law 13634
subst 13632 1451 1450 13633 13635
refl 13623
law 13637
subst 13631 1450 1451 13636 13638
subst 13624 1452 1452 13629 13639
subst 13624 1452 1454 2198 13640
+ 1450 3325
+ 1450 0
= 13642 13643
refl 13642
law 13645
subst 13644 3325 1191 3326 13646
+ 0 3325
= 13621 13648
= 13620 1183
refl 13620
law 13651
subst 13650 1445 1443 2198 13652
refl 13621
law 13654
subst 13649 13620 1450 13653 13655
subst 13622 13642 13623 13647 13656
subst 13622 13623 1454 13641 13657
* 1191 13076
+ 13620 3190
= 13659 13660
spec 4076 1437 4077
spec 13661 57 13662
subst 13619 13621 1454 13658 13663
subst 3229 1448 1448 3473 3478
subst 13619 1456 1454 13664 13665
mp 1457 13618 13666
intro 13667
= 1452 0
* 245 1447
+ 1 1
+ 13670 13671
= 13672 0
= 0 1454
subst 13674 1454 1454 13613 13613
+ 1453 13671
= 13676 12404
add0 1
law 13678
refl 13676
law 13680
subst 13677 13671 1 13679 13681
+ 0 13671
= 13672 13683
= 13670 1183
refl 13670
law 13686
subst 13685 1447 1448 2198 13687
refl 13672
law 13689
subst 13684 13670 1453 13688 13690
subst 13673 13676 1454 13682 13691
subst 13673 1454 1454 13675 13692
+ 1451 4674
+ 13670 5
= 13694 13695
+ 1450 8
+ 13697 4674
+ 13670 11
= 13698 13699
all 13700
+ 13697 1173
+ 1443 20
* 245 13703
+ 13704 11
= 13702 13705
all 13706
all 13707
spec 1181 1443 2198
spec 13708 57 13709
spec 13701 1 13710
spec 13696 1 13711
subst 13669 13672 1454 13693 13712
= 1452 13630
subst 13714 1451 1451 13635 13628
subst 13669 1452 1452 13629 13715
subst 13669 1452 1454 13713 13716
mp 1455 13668 13717
intro 13718
= 1447 0
+ 1443 4920
= 13721 0
+ 1437 1
* 245 13723
+ 13724 4925
= 13725 0
= 0 1448
subst 13727 1448 1448 3473 3473
+ 1442 4925
= 13729 13076
refl 13729
law 13731
subst 13730 4925 57 4935 13732
= 13725 4939
= 13724 1183
spec 3 1437 2198
refl 13724
law 13737
subst 13735 13723 1437 13736 13738
refl 13725
law 13740
subst 13734 13724 1442 13739 13741
subst 13726 13729 1448 13733 13742
subst 13726 1448 1448 13728 13743
+ 1443 4951
+ 13724 5
= 13745 13746
+ 1442 8
+ 13748 4951
+ 13724 11
= 13749 13750
all 13751
+ 13748 1173
+ 1437 20
* 245 13754
+ 13755 11
= 13753 13756
all 13757
all 13758
spec 1181 1437 2198
spec 13759 1 13760
spec 13752 1 13761
spec 13747 57 13762
subst 13722 13725 1448 13744 13763
subst 3232 57 4920 4990 3234
= 1447 1167
refl 1443
law 13767
subst 13766 1443 1443 13768 3234
subst 13720 1447 13721 13765 13769
subst 13720 13721 1448 13764 13770
mp 1449 13719 13771
intro 13772
= 1445 0
* 245 1434
+ 13775 3325
= 13776 0
+ 1439 1191
= 13778 0
+ 1440 0
= 1441 13780
refl 1441
law 13782
subst 13781 1191 1191 4683 13783
= 13778 13630
= 0 1440
spec 3 1439 2198
refl 1440
law 13788
subst 13786 1440 1439 13787 13789
refl 13778
law 13791
subst 13785 1439 1440 13790 13792
subst 13779 1441 1441 13784 13793
subst 13779 1441 1443 2198 13794
+ 1439 3325
+ 1439 0
= 13796 13797
refl 13796
law 13799
subst 13798 3325 1191 3326 13800
= 13776 13648
= 13775 1183
refl 13775
law 13804
subst 13803 1434 1432 2198 13805
refl 13776
law 13807
subst 13802 13775 1439 13806 13808
subst 13777 13796 13778 13801 13809
subst 13777 13778 1443 13795 13810
* 1191 13132
+ 13775 3190
= 13812 13813
spec 4076 1426 4077
spec 13814 57 13815
subst 13774 13776 1443 13811 13816
subst 3238 1437 1437 3458 3463
subst 13774 1445 1443 13817 13818
mp 1446 13773 13819
intro 13820
= 1441 0
* 245 1436
+ 13823 13671
= 13824 0
= 0 1443
subst 13826 1443 1443 13768 13768
+ 1442 13671
= 13828 13076
refl 13828
law 13830
subst 13829 13671 1 13679 13831
= 13824 13683
= 13823 1183
refl 13823
law 13835
subst 13834 1436 1437 2198 13836
refl 13824
law 13838
subst 13833 13823 1442 13837 13839
subst 13825 13828 1443 13832 13840
subst 13825 1443 1443 13827 13841
+ 1440 4674
+ 13823 5
= 13843 13844
+ 1439 8
+ 13846 4674
+ 13823 11
= 13847 13848
all 13849
+ 13846 1173
+ 1432 20
* 245 13852
+ 13853 11
= 13851 13854
all 13855
all 13856
spec 1181 1432 2198
spec 13857 57 13858
spec 13850 1 13859
spec 13845 1 13860
subst 13822 13824 1443 13842 13861
= 1441 13630
subst 13863 1440 1440 13789 13783
subst 13822 1441 1441 13784 13864
subst 13822 1441 1443 13862 13865
mp 1444 13821 13866
intro 13867
= 1436 0
+ 1432 4920
= 13870 0
+ 1426 1
* 245 13872
+ 13873 4925
= 13874 0
= 0 1437
subst 13876 1437 1437 3458 3458
+ 1431 4925
= 13878 13132
refl 13878
law 13880
subst 13879 4925 57 4935 13881
= 13874 4939
= 13873 1183
spec 3 1426 2198
refl 13873
law 13886
subst 13884 13872 1426 13885 13887
refl 13874
law 13889
subst 13883 13873 1431 13888 13890
subst 13875 13878 1437 13882 13891
subst 13875 1437 1437 13877 13892
+ 1432 4951
+ 13873 5
= 13894 13895
+ 1431 8
+ 13897 4951
+ 13873 11
= 13898 13899
all 13900
+ 13897 1173
+ 1426 20
* 245 13903
+ 13904 11
= 13902 13905
all 13906
all 13907
spec 1181 1426 2198
spec 13908 1 13909
spec 13901 1 13910
spec 13896 57 13911
subst 13871 13874 1437 13893 13912
subst 3241 57 4920 4990 3243
= 1436 1167
refl 1432
law 13916
subst 13915 1432 1432 13917 3243
subst 13869 1436 13870 13914 13918
subst 13869 13870 1437 13913 13919
mp 1438 13868 13920
intro 13921
= 1434 0
* 245 1423
+ 13924 3325
= 13925 0
+ 1428 1191
= 13927 0
+ 1429 0
= 1430 13929
refl 1430
law 13931
subst 13930 1191 1191 4683 13932
= 13927 13630
= 0 1429
spec 3 1428 2198
refl 1429
law 13937
subst 13935 1429 1428 13936 13938
refl 13927
law 13940
subst 13934 1428 1429 13939 13941
subst 13928 1430 1430 13933 13942
subst 13928 1430 1432 2198 13943
+ 1428 3325
+ 1428 0
= 13945 13946
refl 13945
law 13948
subst 13947 3325 1191 3326 13949
= 13925 13648
= 13924 1183
refl 13924
law 13953
subst 13952 1423 1421 2198 13954
refl 13925
law 13956
subst 13951 13924 1428 13955 13957
subst 13926 13945 13927 13950 13958
subst 13926 13927 1432 13944 13959
* 1191 13188
+ 13924 3190
= 13961 13962
spec 4076 1415 4077
spec 13963 57 13964
subst 13923 13925 1432 13960 13965
subst 3247 1426 1426 3443 3448
subst 13923 1434 1432 13966 13967
mp 1435 13922 13968
intro 13969
= 1430 0
* 245 1425
+ 13972 13671
= 13973 0
= 0 1432
subst 13975 1432 1432 13917 13917
+ 1431 13671
= 13977 13132
refl 13977
law 13979
subst 13978 13671 1 13679 13980
= 13973 13683
= 13972 1183
refl 13972
law 13984
subst 13983 1425 1426 2198 13985
refl 13973
law 13987
subst 13982 13972 1431 13986 13988
subst 13974 13977 1432 13981 13989
subst 13974 1432 1432 13976 13990
+ 1429 4674
+ 13972 5
= 13992 13993
+ 1428 8
+ 13995 4674
+ 13972 11
= 13996 13997
all 13998
+ 13995 1173
+ 1421 20
* 245 14001
+ 14002 11
= 14000 14003
all 14004
all 14005
spec 1181 1421 2198
spec 14006 57 14007
spec 13999 1 14008
spec 13994 1 14009
subst 13971 13973 1432 13991 14010
= 1430 13630
subst 14012 1429 1429 13938 13932
subst 13971 1430 1430 13933 14013
subst 13971 1430 1432 14011 14014
mp 1433 13970 14015
intro 14016
= 1425 0
+ 1421 4920
= 14019 0
+ 1415 1
* 245 14021
+ 14022 4925
= 14023 0
= 0 1426
subst 14025 1426 1426 3443 3443
+ 1420 4925
= 14027 13188
refl 14027
law 14029
subst 14028 4925 57 4935 14030
= 14023 4939
= 14022 1183
spec 3 1415 2198
refl 14022
law 14035
subst 14033 14021 1415 14034 14036
refl 14023
law 14038
subst 14032 14022 1420 14037 14039
subst 14024 14027 1426 14031 14040
subst 14024 1426 1426 14026 14041
+ 1421 4951
+ 14022 5
= 14043 14044
+ 1420 8
+ 14046 4951
+ 14022 11
= 14047 14048
all 14049
+ 14046 1173
+ 1415 20
* 245 14052
+ 14053 11
= 14051 14054
all 14055
all 14056
spec 1181 1415 2198
spec 14057 1 14058
spec 14050 1 14059
spec 14045 57 14060
subst 14020 14023 1426 14042 14061
subst 3250 57 4920 4990 3252
= 1425 1167
refl 1421
law 14065
subst 14064 1421 1421 14066 3252
subst 14018 1425 14019 14063 14067
subst 14018 14019 1426 14062 14068
mp 1427 14017 14069
intro 14070
= 1423 0
* 245 1412
+ 14073 3325
= 14074 0
+ 1417 1191
= 14076 0
+ 1418 0
= 1419 14078
refl 1419
law 14080
subst 14079 1191 1191 4683 14081
= 14076 13630
= 0 1418
spec 3 1417 2198
refl 1418
law 14086
subst 14084 1418 1417 14085 14087
refl 14076
law 14089
subst 14083 1417 1418 14088 14090
subst 14077 1419 1419 14082 14091
subst 14077 1419 1421 2198 14092
+ 1417 3325
+ 1417 0
= 14094 14095
refl 14094
law 14097
subst 14096 3325 1191 3326 14098
= 14074 13648
= 14073 1183
refl 14073
law 14102
subst 14101 1412 1410 2198 14103
refl 14074
law 14105
subst 14100 14073 1417 14104 14106
subst 14075 14094 14076 14099 14107
subst 14075 14076 1421 14093 14108
* 1191 13244
+ 14073 3190
= 14110 14111
spec 4076 1406 4077
spec 14112 57 14113
subst 14072 14074 1421 14109 14114
subst 3256 1415 1415 3428 3433
subst 14072 1423 1421 14115 14116
mp 1424 14071 14117
intro 14118
= 1419 0
* 245 1414
+ 14121 13671
= 14122 0
= 0 1421
subst 14124 1421 1421 14066 14066
+ 1420 13671
= 14126 13188
refl 14126
law 14128
subst 14127 13671 1 13679 14129
= 14122 13683
= 14121 1183
refl 14121
law 14133
subst 14132 1414 1415 2198 14134
refl 14122
law 14136
subst 14131 14121 1420 14135 14137
subst 14123 14126 1421 14130 14138
subst 14123 1421 1421 14125 14139
+ 1418 4674
+ 14121 5
= 14141 14142
+ 1417 8
+ 14144 4674
+ 14121 11
= 14145 14146
all 14147
+ 14144 1173
+ 1410 20
* 245 14150
+ 14151 11
= 14149 14152
all 14153
all 14154
spec 1181 1410 2198
spec 14155 57 14156
spec 14148 1 14157
spec 14143 1 14158
subst 14120 14122 1421 14140 14159
= 1419 13630
subst 14161 1418 1418 14087 14081
subst 14120 1419 1419 14082 14162
subst 14120 1419 1421 14160 14163
mp 1422 14119 14164
intro 14165
= 1414 0
+ 1410 4920
= 14168 0
+ 1406 1
* 245 14170
+ 14171 4925
= 14172 0
= 0 1415
subst 14174 1415 1415 3428 3428
+ 1409 4925
= 14176 13244
refl 14176
law 14178
subst 14177 4925 57 4935 14179
= 14172 4939
= 14171 1183
spec 3 1406 2198
refl 14171
law 14184
subst 14182 14170 1406 14183 14185
refl 14172
law 14187
subst 14181 14171 1409 14186 14188
subst 14173 14176 1415 14180 14189
subst 14173 1415 1415 14175 14190
+ 1410 4951
+ 14171 5
= 14192 14193
+ 1409 8
+ 14195 4951
+ 14171 11
= 14196 14197
all 14198
+ 14195 1173
+ 1406 20
* 245 14201
+ 14202 11
= 14200 14203
all 14204
all 14205
spec 1181 1406 2198
spec 14206 1 14207
spec 14199 1 14208
spec 14194 57 14209
subst 14169 14172 1415 14191 14210
subst 3259 57 4920 4990 3261
= 1414 1167
refl 1410
law 14214
subst 14213 1410 1410 14215 3261
subst 14167 1414 14168 14212 14216
subst 14167 14168 1415 14211 14217
mp 1416 14166 14218
intro 14219
= 1412 0
* 245 1403
+ 14222 3325
= 14223 0
+ 1354 1191
= 14225 0
= 1408 13375
refl 1408
law 14228
subst 14227 1191 1191 4683 14229
= 14225 13630
= 0 1355
spec 3 1354 2198
subst 14232 1355 1354 14233 13383
refl 14225
law 14235
subst 14231 1354 1355 14234 14236
subst 14226 1408 1408 14230 14237
subst 14226 1408 1410 2198 14238
+ 1354 3325
+ 1354 0
= 14240 14241
refl 14240
law 14243
subst 14242 3325 1191 3326 14244
= 14223 13648
= 14222 1183
refl 14222
law 14248
subst 14247 1403 1351 2198 14249
refl 14223
law 14251
subst 14246 14222 1354 14250 14252
subst 14224 14240 14225 14245 14253
subst 14224 14225 1410 14239 14254
* 1191 6573
+ 14222 3190
= 14256 14257
spec 4076 1345 4077
spec 14258 57 14259
subst 14221 14223 1410 14255 14260
subst 3265 1406 1406 3413 3418
subst 14221 1412 1410 14261 14262
mp 1413 14220 14263
intro 14264
= 1408 0
* 245 1405
+ 14267 13671
= 14268 0
= 0 1410
subst 14270 1410 1410 14215 14215
+ 1409 13671
= 14272 13244
refl 14272
law 14274
subst 14273 13671 1 13679 14275
= 14268 13683
= 14267 1183
refl 14267
law 14279
subst 14278 1405 1406 2198 14280
refl 14268
law 14282
subst 14277 14267 1409 14281 14283
subst 14269 14272 1410 14276 14284
subst 14269 1410 1410 14271 14285
+ 1355 4674
+ 14267 5
= 14287 14288
+ 13358 4674
+ 14267 11
= 14290 14291
all 14292
spec 13369 57 13370
spec 14293 1 14294
spec 14289 1 14295
subst 14266 14268 1410 14286 14296
= 1408 13630
subst 14298 1355 1355 13383 14229
subst 14266 1408 1408 14230 14299
subst 14266 1408 1410 14297 14300
mp 1411 14265 14301
intro 14302
= 1405 0
+ 1351 4920
= 14305 0
+ 6548 4925
= 14307 0
= 0 1406
subst 14309 1406 1406 3413 3413
+ 1350 4925
= 14311 6573
refl 14311
law 14313
subst 14312 4925 57 4935 14314
= 14307 4939
refl 14307
law 14317
subst 14316 6548 1350 6583 14318
subst 14308 14311 1406 14315 14319
subst 14308 1406 1406 14310 14320
+ 1351 4951
+ 6548 5
= 14322 14323
spec 6596 1 6605
spec 14324 57 14325
subst 14306 14307 1406 14321 14326
subst 3268 57 4920 4990 3270
= 1405 1167
subst 14329 1351 1351 6658 3270
subst 14304 1405 14305 14328 14330
subst 14304 14305 1406 14327 14331
mp 1407 14303 14332
intro 14333
= 1403 0
* 245 1395
+ 14336 3325
= 14337 0
+ 1399 1191
= 14339 0
= 1401 6760
refl 1401
law 14342
subst 14341 1191 1191 4683 14343
= 14339 13630
spec 3 1399 2198
subst 6797 1400 1399 14346 6767
refl 14339
law 14348
subst 14345 1399 1400 14347 14349
subst 14340 1401 1401 14344 14350
subst 14340 1401 1351 2198 14351
+ 1399 3325
= 14353 6675
refl 14353
law 14355
subst 14354 3325 1191 3326 14356
= 14337 13648
= 14336 1183
refl 14336
law 14360
subst 14359 1395 1393 2198 14361
refl 14337
law 14363
subst 14358 14336 1399 14362 14364
subst 14338 14353 14339 14357 14365
subst 14338 14339 1351 14352 14366
* 1191 10090
+ 14336 3190
= 14368 14369
spec 4076 1339 4077
spec 14370 57 14371
subst 14335 14337 1351 14367 14372
subst 3274 1345 1345 3398 3403
subst 14335 1403 1351 14373 14374
mp 1404 14334 14375
intro 14376
= 1401 0
+ 6653 13671
= 14379 0
+ 1350 13671
= 14381 6573
refl 14381
law 14383
subst 14382 13671 1 13679 14384
= 14379 13683
refl 14379
law 14387
subst 14386 6653 1350 6666 14388
subst 14380 14381 1351 14385 14389
subst 14380 1351 1351 6659 14390
+ 1400 4674
+ 6653 5
= 14392 14393
+ 6694 4674
+ 6653 11
= 14395 14396
all 14397
spec 6705 57 6706
spec 14398 1 14399
spec 14394 1 14400
subst 14378 14379 1351 14391 14401
= 1401 13630
subst 14403 1400 1400 6767 14343
subst 14378 1401 1401 14344 14404
subst 14378 1401 1351 14402 14405
mp 1402 14377 14406
intro 14407
= 1397 0
+ 1393 4920
= 14410 0
+ 10065 4925
= 14412 0
= 0 1345
subst 14414 1345 1345 3398 3398
+ 1344 4925
= 14416 10090
refl 14416
law 14418
subst 14417 4925 57 4935 14419
= 14412 4939
refl 14412
law 14422
subst 14421 10065 1344 10100 14423
subst 14413 14416 1345 14420 14424
subst 14413 1345 1345 14415 14425
+ 1393 4951
+ 10065 5
= 14427 14428
spec 10113 1 10122
spec 14429 57 14430
subst 14411 14412 1345 14426 14431
subst 3277 57 4920 4990 3279
= 1397 1167
subst 14434 1393 1393 10175 3279
subst 14409 1397 14410 14433 14435
subst 14409 14410 1345 14432 14436
mp 1398 14408 14437
intro 14438
= 1395 0
* 245 1390
+ 14441 3325
= 14442 0
+ 1341 1191
= 14444 0
= 1392 10277
refl 1392
law 14447
subst 14446 1191 1191 4683 14448
= 14444 13630
spec 3 1341 2198
subst 10314 1342 1341 14451 10284
refl 14444
law 14453
subst 14450 1341 1342 14452 14454
subst 14445 1392 1392 14449 14455
subst 14445 1392 1393 2198 14456
+ 1341 3325
= 14458 10192
refl 14458
law 14460
subst 14459 3325 1191 3326 14461
= 14442 13648
= 14441 1183
refl 14441
law 14465
subst 14464 1390 1336 2198 14466
refl 14442
law 14468
subst 14463 14441 1341 14467 14469
subst 14443 14458 14444 14462 14470
subst 14443 14444 1393 14457 14471
* 1191 11799
+ 14441 3190
= 14473 14474
spec 4076 1244 4077
spec 14475 57 14476
subst 14440 14442 1393 14472 14477
subst 3283 1339 1339 3383 3388
subst 14440 1395 1393 14478 14479
mp 1396 14439 14480
intro 14481
= 1392 0
+ 10170 13671
= 14484 0
+ 1344 13671
= 14486 10090
refl 14486
law 14488
subst 14487 13671 1 13679 14489
= 14484 13683
refl 14484
law 14492
subst 14491 10170 1344 10183 14493
subst 14485 14486 1393 14490 14494
subst 14485 1393 1393 10176 14495
+ 1342 4674
+ 10170 5
= 14497 14498
+ 10211 4674
+ 10170 11
= 14500 14501
all 14502
spec 10222 57 10223
spec 14503 1 14504
spec 14499 1 14505
subst 14483 14484 1393 14496 14506
= 1392 13630
subst 14508 1342 1342 10284 14448
subst 14483 1392 1392 14449 14509
subst 14483 1392 1393 14507 14510
mp 1394 14482 14511
intro 14512
= 1390 0
* 245 1388
+ 14515 4029
= 14516 0
= 1336 0
= 10164 3285
refl 10164
law 14520
subst 14519 1 1 3299 14521
= 1336 2
spec 3 1335 2198
subst 11881 1336 1335 14524 11883
subst 14523 1335 1336 14525 11883
subst 14518 10164 10164 14522 14526
subst 14518 10164 1336 10199 14527
+ 1335 4029
= 14529 11799
refl 14529
law 14531
subst 14530 4029 1 4052 14532
= 14516 4056
= 14515 1183
refl 14515
law 14536
subst 14535 1388 1244 2198 14537
refl 14516
law 14539
subst 14534 14515 1335 14538 14540
subst 14517 14529 1336 14533 14541
subst 14517 1336 1336 14528 14542
* 1191 13445
+ 14515 3190
= 14544 14545
spec 4076 1211 4077
spec 14546 1 14547
subst 14514 14516 1336 14543 14548
subst 3292 1244 1244 3368 3373
subst 14514 1390 1336 14549 14550
mp 1391 14513 14551
intro 14552
= 1388 0
* 245 1386
+ 14555 4029
= 14556 0
= 0 1244
spec 3 1243 2198
subst 14558 1244 1243 14559 3368
subst 3303 1243 1244 14560 3368
subst 3293 3294 3294 3302 14561
subst 3293 3294 1244 3295 14562
+ 1243 4029
= 14564 13445
refl 14564
law 14566
subst 14565 4029 1 4052 14567
= 14556 4056
= 14555 1183
refl 14555
law 14571
subst 14570 1386 1211 2198 14572
refl 14556
law 14574
subst 14569 14555 1243 14573 14575
subst 14557 14564 1244 14568 14576
subst 14557 1244 1244 14563 14577
* 1191 13487
+ 14555 3190
= 14579 14580
spec 4076 1195 4077
spec 14581 1 14582
subst 14554 14556 1244 14578 14583
subst 3305 1211 1211 3353 3358
subst 14554 1388 1244 14584 14585
mp 1389 14553 14586
intro 14587
= 1386 0
+ 4641 3325
= 14590 0
+ 1199 1191
= 14592 0
= 1384 4647
refl 1384
law 14595
subst 14594 1191 1191 4683 14596
= 14592 13630
refl 14592
law 14599
subst 14598 1199 1200 4655 14600
subst 14593 1384 1384 14597 14601
subst 14593 1384 1211 2198 14602
+ 1199 3325
= 14604 4624
refl 14604
law 14606
subst 14605 3325 1191 3326 14607
= 14590 13648
refl 14590
law 14610
subst 14609 4641 1199 4668 14611
subst 14591 14604 14592 14608 14612
subst 14591 14592 1211 14603 14613
spec 4677 57 4678
subst 14589 14590 1211 14614 14615
subst 3316 1195 1195 3338 3343
subst 14589 1386 1211 14616 14617
mp 1387 14588 14618
intro 14619
= 1384 0
* 245 1194
+ 14622 13671
= 14623 0
= 0 1211
subst 14625 1211 1211 3353 3353
+ 1210 13671
= 14627 13487
refl 14627
law 14629
subst 14628 13671 1 13679 14630
= 14623 13683
= 14622 1183
refl 14622
law 14634
subst 14633 1194 1195 2198 14635
refl 14623
law 14637
subst 14632 14622 1210 14636 14638
subst 14624 14627 1211 14631 14639
subst 14624 1211 1211 14626 14640
+ 1200 4674
+ 14622 5
= 14642 14643
+ 1199 8
+ 14645 4674
+ 14622 11
= 14646 14647
all 14648
+ 14645 1173
+ 1191 20
* 245 14651
+ 14652 11
= 14650 14653
all 14654
all 14655
spec 1181 1191 2198
spec 14656 57 14657
spec 14649 1 14658
spec 14644 1 14659
subst 14621 14623 1211 14641 14660
= 1384 13630
subst 14662 1200 1200 4633 14596
subst 14621 1384 1384 14597 14663
subst 14621 1384 1211 14661 14664
mp 1385 14620 14665
intro 14666
= 1381 0
+ 1379 4920
= 14669 0
+ 1375 1
* 245 14671
+ 14672 4925
= 14673 0
= 0 1382
subst 14675 1382 1382 12428 12428
+ 1378 4925
+ 1378 0
= 14677 14678
refl 14677
law 14680
subst 14679 4925 57 4935 14681
= 14673 4939
= 14672 1183
spec 3 1375 2198
refl 14672
law 14686
subst 14684 14671 1375 14685 14687
refl 14673
law 14689
subst 14683 14672 1378 14688 14690
subst 14674 14677 1382 14682 14691
subst 14674 1382 1382 14676 14692
+ 1379 4951
+ 14672 5
= 14694 14695
+ 12408 4951
+ 14672 11
= 14697 14698
all 14699
spec 12419 1 12420
spec 14700 1 14701
spec 14696 57 14702
subst 14670 14673 1382 14693 14703
+ 1379 0
= 1381 14705
refl 1381
law 14707
subst 14706 57 4920 4990 14708
= 1381 1167
refl 1379
law 14711
subst 14710 1379 1379 14712 14708
subst 14668 1381 14669 14709 14713
subst 14668 14669 1382 14704 14714
mp 1383 14667 14715
intro 14716
= 1377 0
* 245 1373
* 1195 1
+ 14719 14720
= 14721 0
= 1379 0
+ 1379 1
spec 3 1379 2198
= 14724 14705
refl 14724
law 14727
subst 14726 1 1 3299 14728
= 1379 2
= 0 1379
spec 3 1378 2198
subst 14731 1379 1378 14732 14712
subst 14730 1378 1379 14733 14712
subst 14723 14724 14724 14729 14734
subst 14723 14724 1379 14725 14735
+ 1378 14720
= 14737 14678
spec 52 1195 2198
refl 14737
law 14740
subst 14738 14720 1 14739 14741
+ 0 14720
= 14721 14743
= 14719 1183
refl 14719
law 14746
subst 14745 1373 1375 2198 14747
refl 14721
law 14749
subst 14744 14719 1378 14748 14750
subst 14722 14737 1379 14742 14751
subst 14722 1379 1379 14736 14752
+ 1327 0
* 1195 14754
+ 14719 3505
= 14755 14756
* 1195 247
* 1195 8
* 245 14759
+ 14760 3505
= 14758 14761
all 14762
spec 1280 1195 2198
spec 14763 1324 14764
spec 14757 1 14765
subst 14718 14721 1379 14753 14766
= 1377 3505
refl 1328
law 14769
refl 1377
law 14771
subst 14768 1328 1328 14770 14772
subst 14718 1377 1379 14767 14773
mp 1380 14717 14774
intro 14775
= 1373 0
* 245 1369
+ 14778 14720
= 14779 0
= 1375 0
= 14671 13097
refl 14671
law 14783
subst 14782 1 1 3299 14784
= 1375 2
= 0 1375
spec 3 1374 2198
subst 14787 1375 1374 14788 13105
subst 14786 1374 1375 14789 13105
subst 14781 14671 14671 14785 14790
subst 14781 14671 1375 14685 14791
+ 1374 14720
+ 1374 0
= 14793 14794
refl 14793
law 14796
subst 14795 14720 1 14739 14797
= 14779 14743
= 14778 1183
refl 14778
law 14801
subst 14800 1369 1371 2198 14802
refl 14779
law 14804
subst 14799 14778 1374 14803 14805
subst 14780 14793 1375 14798 14806
subst 14780 1375 1375 14792 14807
+ 1323 0
* 1195 14809
+ 14778 3505
= 14810 14811
spec 14763 1320 14764
spec 14812 1 14813
subst 14777 14779 1375 14808 14814
= 1373 3505
refl 1324
law 14817
refl 1373
law 14819
subst 14816 1324 1324 14818 14820
subst 14777 1373 1375 14815 14821
mp 1376 14776 14822
intro 14823
= 1369 0
* 245 1365
+ 14826 14720
= 14827 0
= 1371 0
+ 1371 1
spec 3 1371 2198
= 14830 13153
refl 14830
law 14833
subst 14832 1 1 3299 14834
= 1371 2
= 0 1371
spec 3 1370 2198
subst 14837 1371 1370 14838 13161
subst 14836 1370 1371 14839 13161
subst 14829 14830 14830 14835 14840
subst 14829 14830 1371 14831 14841
+ 1370 14720
+ 1370 0
= 14843 14844
refl 14843
law 14846
subst 14845 14720 1 14739 14847
= 14827 14743
= 14826 1183
refl 14826
law 14851
subst 14850 1365 1367 2198 14852
refl 14827
law 14854
subst 14849 14826 1370 14853 14855
subst 14828 14843 1371 14848 14856
subst 14828 1371 1371 14842 14857
+ 1319 0
* 1195 14859
+ 14826 3505
= 14860 14861
spec 14763 1316 14764
spec 14862 1 14863
subst 14825 14827 1371 14858 14864
= 1369 3505
refl 1320
law 14867
refl 1369
law 14869
subst 14866 1320 1320 14868 14870
subst 14825 1369 1371 14865 14871
mp 1372 14824 14872
intro 14873
= 1365 0
* 245 1361
+ 14876 14720
= 14877 0
= 1367 0
+ 1367 1
spec 3 1367 2198
= 14880 13209
refl 14880
law 14883
subst 14882 1 1 3299 14884
= 1367 2
= 0 1367
spec 3 1366 2198
subst 14887 1367 1366 14888 13217
subst 14886 1366 1367 14889 13217
subst 14879 14880 14880 14885 14890
subst 14879 14880 1367 14881 14891
+ 1366 14720
+ 1366 0
= 14893 14894
refl 14893
law 14896
subst 14895 14720 1 14739 14897
= 14877 14743
= 14876 1183
refl 14876
law 14901
subst 14900 1361 1363 2198 14902
refl 14877
law 14904
subst 14899 14876 1366 14903 14905
subst 14878 14893 1367 14898 14906
subst 14878 1367 1367 14892 14907
+ 1315 0
* 1195 14909
+ 14876 3505
= 14910 14911
spec 14763 1312 14764
spec 14912 1 14913
subst 14875 14877 1367 14908 14914
= 1365 3505
refl 1316
law 14917
refl 1365
law 14919
subst 14916 1316 1316 14918 14920
subst 14875 1365 1367 14915 14921
mp 1368 14874 14922
intro 14923
= 1361 0
* 245 1357
+ 14926 14720
= 14927 0
= 1363 0
+ 1363 1
spec 3 1363 2198
= 14930 13265
refl 14930
law 14933
subst 14932 1 1 3299 14934
= 1363 2
= 0 1363
spec 3 1362 2198
subst 14937 1363 1362 14938 13273
subst 14936 1362 1363 14939 13273
subst 14929 14930 14930 14935 14940
subst 14929 14930 1363 14931 14941
+ 1362 14720
+ 1362 0
= 14943 14944
refl 14943
law 14946
subst 14945 14720 1 14739 14947
= 14927 14743
= 14926 1183
refl 14926
law 14951
subst 14950 1357 1359 2198 14952
refl 14927
law 14954
subst 14949 14926 1362 14953 14955
subst 14928 14943 1363 14948 14956
subst 14928 1363 1363 14942 14957
+ 1311 0
* 1195 14959
+ 14926 3505
= 14960 14961
spec 14763 1308 14764
spec 14962 1 14963
subst 14925 14927 1363 14958 14964
= 1361 3505
refl 1312
law 14967
refl 1361
law 14969
subst 14966 1312 1312 14968 14970
subst 14925 1361 1363 14965 14971
mp 1364 14924 14972
intro 14973
= 1357 0
* 245 1353
+ 14976 14720
= 14977 0
= 1359 0
+ 1359 1
spec 3 1359 2198
= 14980 13320
refl 14980
law 14983
subst 14982 1 1 3299 14984
= 1359 2
= 0 1359
spec 3 1358 2198
subst 14987 1359 1358 14988 13328
subst 14986 1358 1359 14989 13328
subst 14979 14980 14980 14985 14990
subst 14979 14980 1359 14981 14991
+ 1358 14720
+ 1358 0
= 14993 14994
refl 14993
law 14996
subst 14995 14720 1 14739 14997
= 14977 14743
= 14976 1183
refl 14976
law 15001
subst 15000 1353 1355 2198 15002
refl 14977
law 15004
subst 14999 14976 1358 15003 15005
subst 14978 14993 1359 14998 15006
subst 14978 1359 1359 14992 15007
+ 1307 0
* 1195 15009
+ 14976 3505
= 15010 15011
spec 14763 1304 14764
spec 15012 1 15013
subst 14975 14977 1359 15008 15014
= 1357 3505
refl 1308
law 15017
refl 1357
law 15019
subst 15016 1308 1308 15018 15020
subst 14975 1357 1359 15015 15021
mp 1360 14974 15022
intro 15023
= 1353 0
* 245 1349
+ 15026 14720
= 15027 0
= 1355 0
+ 1355 1
spec 3 1355 2198
= 15030 13375
refl 15030
law 15033
subst 15032 1 1 3299 15034
= 1355 2
subst 15036 1354 1355 14234 13383
subst 15029 15030 15030 15035 15037
subst 15029 15030 1355 15031 15038
+ 1354 14720
= 15040 14241
refl 15040
law 15042
subst 15041 14720 1 14739 15043
= 15027 14743
= 15026 1183
refl 15026
law 15047
subst 15046 1349 1351 2198 15048
refl 15027
law 15050
subst 15045 15026 1354 15049 15051
subst 15028 15040 1355 15044 15052
subst 15028 1355 1355 15039 15053
* 1195 8899
+ 15026 3505
= 15055 15056
spec 14763 1300 14764
spec 15057 1 15058
subst 15025 15027 1355 15054 15059
= 1353 3505
refl 1353
law 15062
subst 15061 1304 1304 8991 15063
subst 15025 1353 1355 15060 15064
mp 1356 15024 15065
intro 15066
= 1349 0
* 245 1347
+ 15069 14720
= 15070 0
= 1351 0
+ 1351 1
spec 3 1351 2198
= 15073 3267
refl 15073
law 15076
subst 15075 1 1 3299 15077
= 1351 2
spec 3 1350 2198
subst 6656 1351 1350 15080 6658
subst 15079 1350 1351 15081 6658
subst 15072 15073 15073 15078 15082
subst 15072 15073 1351 15074 15083
+ 1350 14720
= 15085 6573
refl 15085
law 15087
subst 15086 14720 1 14739 15088
= 15070 14743
= 15069 1183
refl 15069
law 15092
subst 15091 1347 1345 2198 15093
refl 15070
law 15095
subst 15090 15069 1350 15094 15096
subst 15071 15085 1351 15089 15097
subst 15071 1351 1351 15084 15098
* 1195 11165
+ 15069 3505
= 15100 15101
spec 14763 1271 14764
spec 15102 1 15103
subst 15068 15070 1351 15099 15104
= 1349 3505
refl 1349
law 15107
subst 15106 1300 1300 11257 15108
subst 15068 1349 1351 15105 15109
mp 1352 15067 15110
intro 15111
= 1347 0
* 245 1334
* 1195 57
+ 15114 15115
= 15116 0
+ 1341 1195
= 15118 0
= 1343 10277
refl 1343
law 15121
subst 15120 1195 1195 3338 15122
= 15118 13558
refl 15118
law 15125
subst 15124 1341 1342 14452 15126
subst 15119 1343 1343 15123 15127
subst 15119 1343 1345 2198 15128
+ 1341 15115
= 15130 10192
spec 59 1195 2198
refl 15130
law 15133
subst 15131 15115 1195 15132 15134
+ 0 15115
= 15116 15136
= 15114 1183
refl 15114
law 15139
subst 15138 1334 1336 2198 15140
refl 15116
law 15142
subst 15137 15114 1341 15141 15143
subst 15117 15130 15118 15135 15144
subst 15117 15118 1345 15129 15145
* 1195 4524
+ 15114 3505
= 15147 15148
spec 14763 1222 14764
spec 15149 57 15150
subst 15113 15116 1345 15146 15151
= 1347 3505
refl 1347
law 15154
subst 15153 1271 1271 12357 15155
subst 15113 1347 1345 15152 15156
mp 1348 15112 15157
intro 15158
= 1343 0
+ 10170 4925
= 15161 0
= 15161 4939
refl 15161
law 15164
subst 15163 10170 1344 10183 15165
subst 15162 14416 1345 14420 15166
subst 15162 1345 1345 14415 15167
spec 14499 57 14505
subst 15160 15161 1345 15168 15169
= 1343 13558
subst 15171 1342 1342 10284 15122
subst 15160 1343 1343 15123 15172
subst 15160 1343 1345 15170 15173
mp 1346 15159 15174
intro 15175
= 1338 0
+ 1336 4920
= 15178 0
+ 11774 4925
= 15180 0
= 0 1339
subst 15182 1339 1339 3383 3383
+ 1335 4925
= 15184 11799
refl 15184
law 15186
subst 15185 4925 57 4935 15187
= 15180 4939
refl 15180
law 15190
subst 15189 11774 1335 11808 15191
subst 15181 15184 1339 15188 15192
subst 15181 1339 1339 15183 15193
+ 1336 4951
+ 11774 5
= 15195 15196
spec 11821 1 11830
spec 15197 57 15198
subst 15179 15180 1339 15194 15199
subst 3286 57 4920 4990 3288
= 1338 1167
subst 15202 1336 1336 11883 3288
subst 15177 1338 15178 15201 15203
subst 15177 15178 1339 15200 15204
mp 1340 15176 15205
intro 15206
= 1334 0
* 245 1332
+ 15209 14720
= 15210 0
+ 1335 14720
= 15212 11799
refl 15212
law 15214
subst 15213 14720 1 14739 15215
= 15210 14743
= 15209 1183
refl 15209
law 15219
subst 15218 1332 1244 2198 15220
refl 15210
law 15222
subst 15217 15209 1335 15221 15223
subst 15211 15212 1336 15216 15224
subst 15211 1336 1336 14528 15225
* 1195 4574
+ 15209 3505
= 15227 15228
spec 14763 1200 14764
spec 15229 1 15230
subst 15208 15210 1336 15226 15231
= 1334 3505
refl 1334
law 15234
subst 15233 1222 1222 4583 15235
subst 15208 1334 1336 15232 15236
mp 1337 15207 15237
intro 15238
= 1332 0
* 245 1330
+ 15241 14720
= 15242 0
+ 1243 14720
= 15244 13445
refl 15244
law 15246
subst 15245 14720 1 14739 15247
= 15242 14743
= 15241 1183
refl 15241
law 15251
subst 15250 1330 1211 2198 15252
refl 15242
law 15254
subst 15249 15241 1243 15253 15255
subst 15243 15244 1244 15248 15256
subst 15243 1244 1244 14563 15257
* 1195 4624
+ 15241 3505
= 15259 15260
spec 14763 1191 14764
spec 15261 1 15262
subst 15240 15242 1244 15258 15263
= 1332 3505
refl 1332
law 15266
subst 15265 1200 1200 4633 15267
subst 15240 1332 1244 15264 15268
mp 1333 15239 15269
intro 15270
= 1330 0
* 245 15115
+ 15273 14720
= 15274 0
spec 3 1210 2198
subst 14625 1211 1210 15276 3353
subst 3314 1210 1211 15277 3353
subst 3306 3307 3307 3313 15278
subst 3306 3307 1211 3308 15279
+ 1210 14720
= 15281 13487
refl 15281
law 15283
subst 15282 14720 1 14739 15284
= 15274 14743
= 15273 1183
refl 15273
law 15288
subst 15287 15115 1195 15132 15289
refl 15274
law 15291
subst 15286 15273 1210 15290 15292
subst 15275 15281 1211 15285 15293
subst 15275 1211 1211 15280 15294
* 1195 4674
+ 15273 3505
= 15296 15297
spec 14763 57 14764
spec 15298 1 15299
subst 15272 15274 1211 15295 15300
= 1330 3505
refl 1330
law 15303
subst 15302 1191 1191 4683 15304
subst 15272 1330 1211 15301 15305
mp 1331 15271 15306
intro 15307
= 1326 0
* 245 1322
* 1271 1
+ 15310 15311
= 15312 0
= 1328 0
+ 1328 1
spec 3 1328 2198
+ 1328 0
= 15315 15317
refl 15315
law 15319
subst 15318 1 1 3299 15320
= 1328 2
= 0 1328
spec 3 1327 2198
subst 15323 1328 1327 15324 14770
subst 15322 1327 1328 15325 14770
subst 15314 15315 15315 15321 15326
subst 15314 15315 1328 15316 15327
+ 1327 15311
= 15329 14754
spec 52 1271 2198
refl 15329
law 15332
subst 15330 15311 1 15331 15333
+ 0 15311
= 15312 15335
= 15310 1183
refl 15310
law 15338
subst 15337 1322 1324 2198 15339
refl 15312
law 15341
subst 15336 15310 1327 15340 15342
subst 15313 15329 1328 15334 15343
subst 15313 1328 1328 15328 15344
* 1271 4324
+ 15310 3509
= 15346 15347
* 1271 247
* 1271 8
* 245 15350
+ 15351 3509
= 15349 15352
all 15353
spec 1280 1271 2198
spec 15354 1292 15355
spec 15348 1 15356
subst 15309 15312 1328 15345 15357
= 1326 3509
refl 1326
law 15360
subst 15359 1296 1296 4333 15361
subst 15309 1326 1328 15358 15362
mp 1329 15308 15363
intro 15364
= 1322 0
* 245 1318
+ 15367 15311
= 15368 0
= 1324 0
+ 1324 1
spec 3 1324 2198
+ 1324 0
= 15371 15373
refl 15371
law 15375
subst 15374 1 1 3299 15376
= 1324 2
= 0 1324
spec 3 1323 2198
subst 15379 1324 1323 15380 14818
subst 15378 1323 1324 15381 14818
subst 15370 15371 15371 15377 15382
subst 15370 15371 1324 15372 15383
+ 1323 15311
= 15385 14809
refl 15385
law 15387
subst 15386 15311 1 15331 15388
= 15368 15335
= 15367 1183
refl 15367
law 15392
subst 15391 1318 1320 2198 15393
refl 15368
law 15395
subst 15390 15367 1323 15394 15396
subst 15369 15385 1324 15389 15397
subst 15369 1324 1324 15384 15398
* 1271 4374
+ 15367 3509
= 15400 15401
spec 15354 1288 15355
spec 15402 1 15403
subst 15366 15368 1324 15399 15404
= 1322 3509
refl 1322
law 15407
subst 15406 1292 1292 4383 15408
subst 15366 1322 1324 15405 15409
mp 1325 15365 15410
intro 15411
= 1318 0
* 245 1314
+ 15414 15311
= 15415 0
= 1320 0
+ 1320 1
spec 3 1320 2198
+ 1320 0
= 15418 15420
refl 15418
law 15422
subst 15421 1 1 3299 15423
= 1320 2
= 0 1320
spec 3 1319 2198
subst 15426 1320 1319 15427 14868
subst 15425 1319 1320 15428 14868
subst 15417 15418 15418 15424 15429
subst 15417 15418 1320 15419 15430
+ 1319 15311
= 15432 14859
refl 15432
law 15434
subst 15433 15311 1 15331 15435
= 15415 15335
= 15414 1183
refl 15414
law 15439
subst 15438 1314 1316 2198 15440
refl 15415
law 15442
subst 15437 15414 1319 15441 15443
subst 15416 15432 1320 15436 15444
subst 15416 1320 1320 15431 15445
* 1271 4424
+ 15414 3509
= 15447 15448
spec 15354 1284 15355
spec 15449 1 15450
subst 15413 15415 1320 15446 15451
= 1318 3509
refl 1318
law 15454
subst 15453 1288 1288 4433 15455
subst 15413 1318 1320 15452 15456
mp 1321 15412 15457
intro 15458
= 1314 0
* 245 1310
+ 15461 15311
= 15462 0
= 1316 0
+ 1316 1
spec 3 1316 2198
+ 1316 0
= 15465 15467
refl 15465
law 15469
subst 15468 1 1 3299 15470
= 1316 2
= 0 1316
spec 3 1315 2198
subst 15473 1316 1315 15474 14918
subst 15472 1315 1316 15475 14918
subst 15464 15465 15465 15471 15476
subst 15464 15465 1316 15466 15477
+ 1315 15311
= 15479 14909
refl 15479
law 15481
subst 15480 15311 1 15331 15482
= 15462 15335
= 15461 1183
refl 15461
law 15486
subst 15485 1310 1312 2198 15487
refl 15462
law 15489
subst 15484 15461 1315 15488 15490
subst 15463 15479 1316 15483 15491
subst 15463 1316 1316 15478 15492
* 1271 4474
+ 15461 3509
= 15494 15495
spec 15354 1266 15355
spec 15496 1 15497
subst 15460 15462 1316 15493 15498
= 1314 3509
refl 1314
law 15501
subst 15500 1284 1284 4483 15502
subst 15460 1314 1316 15499 15503
mp 1317 15459 15504
intro 15505
= 1310 0
* 245 1306
+ 15508 15311
= 15509 0
= 1312 0
+ 1312 1
spec 3 1312 2198
+ 1312 0
= 15512 15514
refl 15512
law 15516
subst 15515 1 1 3299 15517
= 1312 2
= 0 1312
spec 3 1311 2198
subst 15520 1312 1311 15521 14968
subst 15519 1311 1312 15522 14968
subst 15511 15512 15512 15518 15523
subst 15511 15512 1312 15513 15524
+ 1311 15311
= 15526 14959
refl 15526
law 15528
subst 15527 15311 1 15331 15529
= 15509 15335
= 15508 1183
refl 15508
law 15533
subst 15532 1306 1308 2198 15534
refl 15509
law 15536
subst 15531 15508 1311 15535 15537
subst 15510 15526 1312 15530 15538
subst 15510 1312 1312 15525 15539
* 1271 4524
+ 15508 3509
= 15541 15542
spec 15354 1222 15355
spec 15543 1 15544
subst 15507 15509 1312 15540 15545
= 1310 3509
refl 1310
law 15548
subst 15547 1266 1266 4533 15549
subst 15507 1310 1312 15546 15550
mp 1313 15506 15551
intro 15552
= 1306 0
* 245 1302
+ 15555 15311
= 15556 0
= 1308 0
+ 1308 1
spec 3 1308 2198
+ 1308 0
= 15559 15561
refl 15559
law 15563
subst 15562 1 1 3299 15564
= 1308 2
= 0 1308
spec 3 1307 2198
subst 15567 1308 1307 15568 15018
subst 15566 1307 1308 15569 15018
subst 15558 15559 15559 15565 15570
subst 15558 15559 1308 15560 15571
+ 1307 15311
= 15573 15009
refl 15573
law 15575
subst 15574 15311 1 15331 15576
= 15556 15335
= 15555 1183
refl 15555
law 15580
subst 15579 1302 1304 2198 15581
refl 15556
law 15583
subst 15578 15555 1307 15582 15584
subst 15557 15573 1308 15577 15585
subst 15557 1308 1308 15572 15586
* 1271 4574
+ 15555 3509
= 15588 15589
spec 15354 1200 15355
spec 15590 1 15591
subst 15554 15556 1308 15587 15592
= 1306 3509
refl 1306
law 15595
subst 15594 1222 1222 4583 15596
subst 15554 1306 1308 15593 15597
mp 1309 15553 15598
intro 15599
= 1302 0
* 245 1298
+ 15602 15311
= 15603 0
= 1304 0
+ 1304 1
spec 3 1304 2198
= 15606 8984
refl 15606
law 15609
subst 15608 1 1 3299 15610
= 1304 2
spec 3 1303 2198
subst 9021 1304 1303 15613 8991
subst 15612 1303 1304 15614 8991
subst 15605 15606 15606 15611 15615
subst 15605 15606 1304 15607 15616
+ 1303 15311
= 15618 8899
refl 15618
law 15620
subst 15619 15311 1 15331 15621
= 15603 15335
= 15602 1183
refl 15602
law 15625
subst 15624 1298 1300 2198 15626
refl 15603
law 15628
subst 15623 15602 1303 15627 15629
subst 15604 15618 1304 15622 15630
subst 15604 1304 1304 15617 15631
* 1271 4624
+ 15602 3509
= 15633 15634
spec 15354 1191 15355
spec 15635 1 15636
subst 15601 15603 1304 15632 15637
= 1302 3509
refl 1302
law 15640
subst 15639 1200 1200 4633 15641
subst 15601 1302 1304 15638 15642
mp 1305 15600 15643
intro 15644
= 1298 0
* 1271 57
* 245 15647
+ 15648 15311
= 15649 0
= 1300 0
= 8873 11250
refl 8873
law 15653
subst 15652 1 1 3299 15654
= 1300 2
spec 3 1299 2198
subst 11286 1300 1299 15657 11257
subst 15656 1299 1300 15658 11257
subst 15651 8873 8873 15655 15659
subst 15651 8873 1300 8906 15660
+ 1299 15311
= 15662 11165
refl 15662
law 15664
subst 15663 15311 1 15331 15665
= 15649 15335
= 15648 1183
spec 59 1271 2198
refl 15648
law 15670
subst 15668 15647 1271 15669 15671
refl 15649
law 15673
subst 15667 15648 1299 15672 15674
subst 15650 15662 1300 15666 15675
subst 15650 1300 1300 15661 15676
* 1271 4674
+ 15648 3509
= 15678 15679
spec 15354 57 15355
spec 15680 1 15681
subst 15646 15649 1300 15677 15682
= 1298 3509
refl 1298
law 15685
subst 15684 1191 1191 4683 15686
subst 15646 1298 1300 15683 15687
mp 1301 15645 15688
intro 15689
= 1294 0
* 245 1290
* 1266 1
+ 15692 15693
= 15694 0
+ 1295 15693
= 15696 4324
spec 52 1266 2198
refl 15696
law 15699
subst 15697 15693 1 15698 15700
+ 0 15693
= 15694 15702
= 15692 1183
refl 15692
law 15705
subst 15704 1290 1292 2198 15706
refl 15694
law 15708
subst 15703 15692 1295 15707 15709
subst 15695 15696 1296 15701 15710
subst 15695 1296 1296 4358 15711
* 1266 4524
+ 15692 3513
= 15713 15714
* 1266 247
* 1266 8
* 245 15717
+ 15718 3513
= 15716 15719
all 15720
spec 1280 1266 2198
spec 15721 1222 15722
spec 15715 1 15723
subst 15691 15694 1296 15712 15724
= 1294 3513
refl 1294
law 15727
subst 15726 1266 1266 4533 15728
subst 15691 1294 1296 15725 15729
mp 1297 15690 15730
intro 15731
= 1290 0
* 245 1286
+ 15734 15693
= 15735 0
+ 1291 15693
= 15737 4374
refl 15737
law 15739
subst 15738 15693 1 15698 15740
= 15735 15702
= 15734 1183
refl 15734
law 15744
subst 15743 1286 1288 2198 15745
refl 15735
law 15747
subst 15742 15734 1291 15746 15748
subst 15736 15737 1292 15741 15749
subst 15736 1292 1292 4408 15750
* 1266 4574
+ 15734 3513
= 15752 15753
spec 15721 1200 15722
spec 15754 1 15755
subst 15733 15735 1292 15751 15756
= 1290 3513
refl 1290
law 15759
subst 15758 1222 1222 4583 15760
subst 15733 1290 1292 15757 15761
mp 1293 15732 15762
intro 15763
= 1286 0
* 245 1282
+ 15766 15693
= 15767 0
+ 1287 15693
= 15769 4424
refl 15769
law 15771
subst 15770 15693 1 15698 15772
= 15767 15702
= 15766 1183
refl 15766
law 15776
subst 15775 1282 1284 2198 15777
refl 15767
law 15779
subst 15774 15766 1287 15778 15780
subst 15768 15769 1288 15773 15781
subst 15768 1288 1288 4458 15782
* 1266 4624
+ 15766 3513
= 15784 15785
spec 15721 1191 15722
spec 15786 1 15787
subst 15765 15767 1288 15783 15788
= 1286 3513
refl 1286
law 15791
subst 15790 1200 1200 4633 15792
subst 15765 1286 1288 15789 15793
mp 1289 15764 15794
intro 15795
= 1282 0
* 1266 57
* 245 15798
+ 15799 15693
= 15800 0
+ 1283 15693
= 15802 4474
refl 15802
law 15804
subst 15803 15693 1 15698 15805
= 15800 15702
= 15799 1183
spec 59 1266 2198
refl 15799
law 15810
subst 15808 15798 1266 15809 15811
refl 15800
law 15813
subst 15807 15799 1283 15812 15814
subst 15801 15802 1284 15806 15815
subst 15801 1284 1284 4508 15816
* 1266 4674
+ 15799 3513
= 15818 15819
spec 15721 57 15722
spec 15820 1 15821
subst 15797 15800 1284 15817 15822
= 1282 3513
refl 1282
law 15825
subst 15824 1191 1191 4683 15826
subst 15797 1282 1284 15823 15827
mp 1285 15796 15828
intro 15829
+ 1172 8
* 118 15831
= 15832 0
* 0 20
* 8 20
+ 15835 15835
+ 15834 15836
* 245 709
+ 15838 154
= 0 15839
= 15839 0
+ 15836 15834
* 20 118
+ 15843 15843
* 8 118
+ 15844 15845
= 15846 0
+ 15834 15835
+ 15835 15848
+ 15845 0
+ 15843 15850
+ 15843 0
+ 15845 15852
= 15851 15853
* 118 133
+ 15855 11
+ 15855 0
+ 8 15857
= 15856 15858
all 15859
spec 37 15835 2198
spec 15860 15834 15861
spec 15854 15835 15862
+ 15835 15834
+ 15835 15864
+ 15843 15845
+ 15843 15866
= 15867 15852
+ 0 15843
= 15852 15869
spec 18 15835 2198
spec 15870 15834 15871
refl 15865
law 15873
subst 15868 15864 15848 15872 15874
+ 15844 0
+ 15843 15852
= 15876 15877
+ 15855 8
+ 15879 0
= 15880 15856
all 15881
spec 26 15835 2198
spec 15882 15835 15883
spec 15878 15834 15884
subst 15847 15865 15849 15875 15885
subst 15847 15849 15837 15863 15886
+ 15836 76
+ 15844 154
= 15889 15876
= 653 544
spec 72 20 2198
spec 15891 0 15892
refl 15888
law 15894
subst 15890 76 15834 15893 15895
+ 0 154
= 15839 15897
= 15838 0
* 1189 15835
* 1189 15843
= 15901 0
* 57 15835
+ 15903 15903
* 57 15843
+ 15905 15905
= 15906 0
+ 15835 15903
+ 15843 15905
= 15909 15852
spec 62 15835 2198
refl 15908
law 15912
subst 15910 15903 15835 15911 15913
+ 0 15905
= 15906 15915
refl 15904
law 15917
subst 15916 15903 15835 15911 15918
subst 15907 15908 15836 15914 15919
spec 3940 15835 3946
subst 15902 15904 15836 15920 15921
* 1189 75
* 1189 709
= 15924 3921
spec 15891 8 15892
refl 15923
law 15927
subst 15925 75 15835 15926 15928
* 0 709
= 15838 15930
refl 1276
law 15932
subst 15931 245 1189 3044 15933
subst 15899 15923 15900 15929 15934
subst 15899 15900 15836 15922 15935
refl 1277
law 15937
subst 15898 1276 15836 15936 15938
subst 15841 15888 15842 15896 15939
subst 15841 15842 15837 15887 15940
subst 15840 1277 15837 15941 15938
+ 0 3782
* 20 15943
+ 20 20
+ 8 15945
* 118 15946
= 15947 0
* 20 3782
+ 76 15949
* 118 15945
+ 154 15951
= 15952 0
+ 15834 15949
+ 15845 15951
= 15955 15850
= 15951 0
+ 75 75
+ 709 709
= 15959 0
+ 15835 75
+ 15843 709
= 15962 15852
refl 15961
law 15964
subst 15963 75 15835 15926 15965
+ 0 709
= 15959 15967
refl 15958
law 15969
subst 15968 75 15835 15926 15970
subst 15960 15961 15836 15966 15971
* 118 28
+ 709 653
= 15973 15974
* 133 11
* 133 8
* 133 0
+ 15977 15978
= 15976 15979
all 15980
spec 80 20 2198
spec 15981 8 15982
spec 15975 8 15983
subst 15957 15958 15836 15972 15984
refl 15954
law 15986
subst 15956 15949 15836 15985 15987
+ 0 15951
= 15952 15989
refl 15950
law 15991
subst 15990 76 15834 15893 15992
subst 15953 15954 15837 15988 15993
* 118 11
+ 154 653
= 15995 15996
spec 15981 0 15982
spec 15997 3782 15998
subst 15948 15950 15837 15994 15999
= 15832 653
= 15831 0
+ 15945 8
= 16003 0
+ 8 16
+ 118 11
+ 8 119
= 16006 16007
all 16008
spec 37 8 2198
spec 16009 0 16010
spec 35 8 16011
+ 20 21
= 16013 28
= 28 45
spec 18 8 2198
spec 16015 0 16016
refl 3795
law 16018
subst 16014 11 16 16017 16019
+ 15945 0
+ 20 28
= 16021 16022
= 165 16006
all 16024
spec 26 8 2198
spec 16025 8 16026
spec 16023 0 16027
subst 16004 3795 16005 16020 16028
subst 16004 16005 15943 16012 16029
= 15831 16
= 1172 0
* 1189 20
= 16033 0
* 57 20
+ 16035 16035
= 16036 0
+ 20 16035
= 16038 28
spec 62 8 2198
refl 3928
law 16041
subst 16039 420 8 16040 16042
+ 0 16035
= 16036 16044
refl 3925
law 16046
subst 16045 420 8 16040 16047
subst 16037 3928 3782 16043 16048
spec 3940 8 3946
subst 16034 3925 3782 16049 16050
= 1172 15834
refl 246
law 16053
subst 16052 245 1189 3044 16054
subst 16032 3922 3782 16051 16055
refl 247
law 16057
subst 16031 246 3782 16056 16058
subst 16002 3794 15943 16030 16059
refl 1275
law 16061
subst 16001 247 15943 16060 16062
subst 15833 15944 15837 16000 16063
subst 15833 15837 1277 15942 16064
gen 16065
gen 16066
gen 16067
mp 1281 15830 16068
intro 16069
= 1273 0
s 1266
= 16072 0
spec 1168 1266 2198
subst 16073 1270 1271 2198 16074
= 1273 199
refl 1273
law 16077
subst 16076 1268 1266 2198 16078
subst 16071 16072 1271 16075 16079
mp 1274 16070 16080
intro 16081
= 1270 0
+ 1266 4920
= 16084 0
+ 12291 4925
= 16086 0
= 0 1271
subst 16088 1271 1271 12357 12357
+ 1265 4925
= 16090 4524
refl 16090
law 16092
subst 16091 4925 57 4935 16093
= 16086 4939
refl 16086
law 16096
subst 16095 12291 1265 12324 16097
subst 16087 16090 1271 16094 16098
subst 16087 1271 1271 16089 16099
+ 1266 4951
+ 12291 5
= 16101 16102
spec 12337 1 12346
spec 16103 57 16104
subst 16085 16086 1271 16100 16105
= 1270 4547
refl 1270
law 16108
subst 16107 57 4920 4990 16109
= 1270 1167
subst 16111 1266 1266 4533 16109
subst 16083 1270 16084 16110 16112
subst 16083 16084 1271 16106 16113
mp 1272 16082 16114
intro 16115
s 1260
= 16117 0
spec 1168 1260 2198
subst 16118 1264 1266 2198 16119
= 1268 199
refl 1268
law 16122
subst 16121 1262 1260 2198 16123
subst 2814 16117 1266 16120 16124
mp 1269 16116 16125
intro 16126
= 1264 0
+ 1260 4920
= 16129 0
+ 1216 1
* 245 16131
+ 16132 1189
= 16133 0
+ 1254 245
= 16135 0
* 245 1220
+ 16137 1
= 16138 0
subst 4553 1266 1266 4533 4533
= 1266 4524
subst 16141 1 1 3299 4533
= 16138 2
= 16137 1183
refl 16137
law 16145
subst 16144 1220 1222 2198 16146
refl 16138
law 16148
subst 16143 16137 1265 16147 16149
subst 16139 1266 1266 16142 16150
subst 16139 1266 1266 16140 16151
spec 1187 1216 2198
subst 16136 16138 1266 16152 16153
+ 1254 1189
= 16155 13519
refl 16155
law 16157
subst 16156 1189 245 3047 16158
= 16133 5048
= 16132 1183
spec 3 1216 2198
refl 16132
law 16163
subst 16161 16131 1216 16162 16164
refl 16133
law 16166
subst 16160 16132 1254 16165 16167
subst 16134 16155 16135 16159 16168
subst 16134 16135 1266 16154 16169
+ 1260 4951
+ 16132 275
= 16171 16172
+ 1254 8
+ 16174 4951
+ 16132 11
= 16175 16176
all 16177
+ 16174 1173
+ 1216 20
* 245 16180
+ 16181 11
= 16179 16182
all 16183
all 16184
spec 1181 1216 2198
spec 16185 1 16186
spec 16178 57 16187
spec 16173 57 16188
subst 16130 16133 1266 16170 16189
+ 1260 0
= 1264 16191
refl 1264
law 16193
subst 16192 57 4920 4990 16194
= 1264 1167
subst 16196 1260 1260 13516 16194
subst 16128 1264 16129 16195 16197
subst 16128 16129 1266 16190 16198
mp 1267 16127 16199
intro 16200
= 1262 0
s 1255
= 16203 0
spec 1168 1255 2198
subst 16204 1259 1260 2198 16205
= 1262 199
refl 1262
law 16208
subst 16207 1257 1255 2198 16209
subst 16202 16203 1260 16206 16210
mp 1263 16201 16211
intro 16212
= 1259 0
+ 1255 4920
= 16215 0
+ 16132 4925
= 16217 0
= 16217 4939
refl 16217
law 16220
subst 16219 16132 1254 16165 16221
subst 16218 13518 1260 13523 16222
subst 16218 1260 1260 13517 16223
+ 1255 4951
+ 16132 5
= 16225 16226
spec 16178 1 16187
spec 16227 57 16228
subst 16216 16217 1260 16224 16229
+ 1255 0
= 1259 16231
refl 1259
law 16233
subst 16232 57 4920 4990 16234
= 1259 1167
refl 1255
law 16237
subst 16236 1255 1255 16238 16234
subst 16214 1259 16215 16235 16239
subst 16214 16215 1260 16230 16240
mp 1261 16213 16241
intro 16242
= 1257 0
s 1249
= 16245 0
spec 1168 1249 2198
subst 16246 1253 1255 2198 16247
= 1257 199
refl 1257
law 16250
subst 16249 1251 1249 2198 16251
subst 16244 16245 1255 16248 16252
mp 1258 16243 16253
intro 16254
= 1253 0
+ 1249 4920
= 16257 0
* 245 3307
+ 16259 1189
= 16260 0
+ 1243 245
= 16262 0
+ 13511 1
= 16264 0
= 0 1255
subst 16266 1255 1255 16238 16238
= 1255 13519
subst 16268 1 1 3299 16238
= 16264 2
refl 16264
law 16271
subst 16270 13511 1254 13528 16272
subst 16265 1255 1255 16269 16273
subst 16265 1255 1255 16267 16274
spec 1187 1211 2198
subst 16263 16264 1255 16275 16276
+ 1243 1189
= 16278 13445
refl 16278
law 16280
subst 16279 1189 245 3047 16281
= 16260 5048
= 16259 1183
refl 16259
law 16285
subst 16284 3307 1211 3308 16286
refl 16260
law 16288
subst 16283 16259 1243 16287 16289
subst 16261 16278 16262 16282 16290
subst 16261 16262 1255 16277 16291
+ 1249 4951
+ 16259 275
= 16293 16294
+ 13537 4951
+ 16259 11
= 16296 16297
all 16298
spec 13548 1 13549
spec 16299 57 16300
spec 16295 57 16301
subst 16258 16260 1255 16292 16302
+ 1249 0
= 1253 16304
refl 1253
law 16306
subst 16305 57 4920 4990 16307
= 1253 1167
refl 1249
law 16310
subst 16309 1249 1249 16311 16307
subst 16256 1253 16257 16308 16312
subst 16256 16257 1255 16303 16313
mp 1256 16255 16314
intro 16315
= 1251 0
s 1244
= 16318 0
spec 1168 1244 2198
subst 16319 1248 1249 2198 16320
= 1251 199
refl 1251
law 16323
subst 16322 1246 1244 2198 16324
subst 16317 16318 1249 16321 16325
mp 1252 16316 16326
intro 16327
= 1248 0
+ 1244 4920
= 16330 0
+ 16259 4925
= 16332 0
= 0 1249
subst 16334 1249 1249 16311 16311
+ 1243 4925
= 16336 13445
refl 16336
law 16338
subst 16337 4925 57 4935 16339
= 16332 4939
refl 16332
law 16342
subst 16341 16259 1243 16287 16343
subst 16333 16336 1249 16340 16344
subst 16333 1249 1249 16335 16345
+ 1244 4951
+ 16259 5
= 16347 16348
spec 16299 1 16300
spec 16349 57 16350
subst 16331 16332 1249 16346 16351
= 1248 3296
refl 1248
law 16354
subst 16353 57 4920 4990 16355
= 1248 1167
subst 16357 1244 1244 3368 16355
subst 16329 1248 16330 16356 16358
subst 16329 16330 1249 16352 16359
mp 1250 16328 16360
intro 16361
= 1246 0
s 1238
= 16364 0
spec 1168 1238 2198
subst 16365 1242 1244 2198 16366
= 1246 199
refl 1246
law 16369
subst 16368 1240 1238 2198 16370
subst 16363 16364 1244 16367 16371
mp 1247 16362 16372
intro 16373
= 1242 0
+ 1238 4920
= 16376 0
+ 1205 1
* 245 16378
+ 16379 1189
= 16380 0
+ 1232 245
= 16382 0
* 245 1209
+ 16384 1
= 16385 0
subst 14558 1244 1244 3368 3368
= 1244 13445
subst 16388 1 1 3299 3368
= 16385 2
= 16384 1183
refl 16384
law 16392
subst 16391 1209 1211 2198 16393
refl 16385
law 16395
subst 16390 16384 1243 16394 16396
subst 16386 1244 1244 16389 16397
subst 16386 1244 1244 16387 16398
spec 1187 1205 2198
subst 16383 16385 1244 16399 16400
+ 1232 1189
+ 1232 0
= 16402 16403
refl 16402
law 16405
subst 16404 1189 245 3047 16406
= 16380 5048
= 16379 1183
spec 3 1205 2198
refl 16379
law 16411
subst 16409 16378 1205 16410 16412
refl 16380
law 16414
subst 16408 16379 1232 16413 16415
subst 16381 16402 16382 16407 16416
subst 16381 16382 1244 16401 16417
+ 1238 4951
+ 16379 275
= 16419 16420
+ 1232 8
+ 16422 4951
+ 16379 11
= 16423 16424
all 16425
+ 16422 1173
+ 1205 20
* 245 16428
+ 16429 11
= 16427 16430
all 16431
all 16432
spec 1181 1205 2198
spec 16433 1 16434
spec 16426 57 16435
spec 16421 57 16436
subst 16377 16380 1244 16418 16437
+ 1238 0
= 1242 16439
refl 1242
law 16441
subst 16440 57 4920 4990 16442
= 1242 1167
refl 1238
law 16445
subst 16444 1238 1238 16446 16442
subst 16375 1242 16376 16443 16447
subst 16375 16376 1244 16438 16448
mp 1245 16374 16449
intro 16450
= 1240 0
s 1233
= 16453 0
spec 1168 1233 2198
subst 16454 1237 1238 2198 16455
= 1240 199
refl 1240
law 16458
subst 16457 1235 1233 2198 16459
subst 16452 16453 1238 16456 16460
mp 1241 16451 16461
intro 16462
= 1237 0
+ 1233 4920
= 16465 0
+ 16379 4925
= 16467 0
= 0 1238
subst 16469 1238 1238 16446 16446
+ 1232 4925
= 16471 16403
refl 16471
law 16473
subst 16472 4925 57 4935 16474
= 16467 4939
refl 16467
law 16477
subst 16476 16379 1232 16413 16478
subst 16468 16471 1238 16475 16479
subst 16468 1238 1238 16470 16480
+ 1233 4951
+ 16379 5
= 16482 16483
spec 16426 1 16435
spec 16484 57 16485
subst 16466 16467 1238 16481 16486
+ 1233 0
= 1237 16488
refl 1237
law 16490
subst 16489 57 4920 4990 16491
= 1237 1167
refl 1233
law 16494
subst 16493 1233 1233 16495 16491
subst 16464 1237 16465 16492 16496
subst 16464 16465 1238 16487 16497
mp 1239 16463 16498
intro 16499
= 1235 0
s 1227
= 16502 0
spec 1168 1227 2198
subst 16503 1231 1233 2198 16504
= 1235 199
refl 1235
law 16507
subst 16506 1229 1227 2198 16508
subst 16501 16502 1233 16505 16509
mp 1236 16500 16510
intro 16511
= 1231 0
+ 1227 4920
= 16514 0
* 245 4645
+ 16516 1189
= 16517 0
+ 1221 245
= 16519 0
* 245 1204
+ 16521 1
= 16522 0
= 0 1233
subst 16524 1233 1233 16495 16495
= 1233 16403
subst 16526 1 1 3299 16495
= 16522 2
= 16521 1183
refl 16521
law 16530
subst 16529 1204 1205 2198 16531
refl 16522
law 16533
subst 16528 16521 1232 16532 16534
subst 16523 1233 1233 16527 16535
subst 16523 1233 1233 16525 16536
spec 1187 1200 2198
subst 16520 16522 1233 16537 16538
+ 1221 1189
= 16540 4574
refl 16540
law 16542
subst 16541 1189 245 3047 16543
= 16517 5048
= 16516 1183
refl 16516
law 16547
subst 16546 4645 1200 4646 16548
refl 16517
law 16550
subst 16545 16516 1221 16549 16551
subst 16518 16540 16519 16544 16552
subst 16518 16519 1233 16539 16553
+ 1227 4951
+ 16516 275
= 16555 16556
+ 1221 8
+ 16558 4951
+ 16516 11
= 16559 16560
all 16561
+ 16558 1173
+ 1200 20
* 245 16564
+ 16565 11
= 16563 16566
all 16567
all 16568
spec 1181 1200 2198
spec 16569 1 16570
spec 16562 57 16571
spec 16557 57 16572
subst 16515 16517 1233 16554 16573
+ 1227 0
= 1231 16575
refl 1231
law 16577
subst 16576 57 4920 4990 16578
= 1231 1167
refl 1227
law 16581
subst 16580 1227 1227 16582 16578
subst 16513 1231 16514 16579 16583
subst 16513 16514 1233 16574 16584
mp 1234 16512 16585
intro 16586
= 1229 0
s 1222
= 16589 0
spec 1168 1222 2198
subst 16590 1226 1227 2198 16591
= 1229 199
refl 1229
law 16594
subst 16593 1224 1222 2198 16595
subst 16588 16589 1227 16592 16596
mp 1230 16587 16597
intro 16598
= 1226 0
+ 1222 4920
= 16601 0
+ 16516 4925
= 16603 0
= 0 1227
subst 16605 1227 1227 16582 16582
+ 1221 4925
= 16607 4574
refl 16607
law 16609
subst 16608 4925 57 4935 16610
= 16603 4939
refl 16603
law 16613
subst 16612 16516 1221 16549 16614
subst 16604 16607 1227 16611 16615
subst 16604 1227 1227 16606 16616
+ 1222 4951
+ 16516 5
= 16618 16619
spec 16562 1 16571
spec 16620 57 16621
subst 16602 16603 1227 16617 16622
= 1226 4597
refl 1226
law 16625
subst 16624 57 4920 4990 16626
= 1226 1167
subst 16628 1222 1222 4583 16626
subst 16600 1226 16601 16627 16629
subst 16600 16601 1227 16623 16630
mp 1228 16599 16631
intro 16632
= 1224 0
s 1216
= 16635 0
spec 1168 1216 2198
subst 16636 1220 1222 2198 16637
= 1224 199
refl 1224
law 16640
subst 16639 1218 1216 2198 16641
subst 16634 16635 1222 16638 16642
mp 1225 16633 16643
intro 16644
= 1220 0
+ 1216 4920
= 16647 0
+ 1195 1
* 245 16649
+ 16650 1189
= 16651 0
+ 1210 245
= 16653 0
* 245 1198
+ 16655 1
= 16656 0
subst 4603 1222 1222 4583 4583
= 1222 4574
subst 16659 1 1 3299 4583
= 16656 2
= 16655 1183
refl 16655
law 16663
subst 16662 1198 1200 2198 16664
refl 16656
law 16666
subst 16661 16655 1221 16665 16667
subst 16657 1222 1222 16660 16668
subst 16657 1222 1222 16658 16669
spec 1187 1195 2198
subst 16654 16656 1222 16670 16671
+ 1210 1189
= 16673 13487
refl 16673
law 16675
subst 16674 1189 245 3047 16676
= 16651 5048
= 16650 1183
spec 3 1195 2198
refl 16650
law 16681
subst 16679 16649 1195 16680 16682
refl 16651
law 16684
subst 16678 16650 1210 16683 16685
subst 16652 16673 16653 16677 16686
subst 16652 16653 1222 16672 16687
+ 1216 4951
+ 16650 275
= 16689 16690
+ 1210 8
+ 16692 4951
+ 16650 11
= 16693 16694
all 16695
+ 16692 1173
+ 1195 20
* 245 16698
+ 16699 11
= 16697 16700
all 16701
all 16702
spec 1181 1195 2198
spec 16703 1 16704
spec 16696 57 16705
spec 16691 57 16706
subst 16648 16651 1222 16688 16707
+ 1216 0
= 1220 16709
refl 1220
law 16711
subst 16710 57 4920 4990 16712
= 1220 1167
refl 1216
law 16715
subst 16714 1216 1216 16716 16712
subst 16646 1220 16647 16713 16717
subst 16646 16647 1222 16708 16718
mp 1223 16645 16719
intro 16720
= 1218 0
s 1211
= 16723 0
spec 1168 1211 2198
subst 16724 1215 1216 2198 16725
= 1218 199
refl 1218
law 16728
subst 16727 1213 1211 2198 16729
subst 16722 16723 1216 16726 16730
mp 1219 16721 16731
intro 16732
= 1215 0
+ 1211 4920
= 16735 0
+ 16650 4925
= 16737 0
= 0 1216
subst 16739 1216 1216 16716 16716
+ 1210 4925
= 16741 13487
refl 16741
law 16743
subst 16742 4925 57 4935 16744
= 16737 4939
refl 16737
law 16747
subst 16746 16650 1210 16683 16748
subst 16738 16741 1216 16745 16749
subst 16738 1216 1216 16740 16750
+ 1211 4951
+ 16650 5
= 16752 16753
spec 16696 1 16705
spec 16754 57 16755
subst 16736 16737 1216 16751 16756
= 1215 3309
refl 1215
law 16759
subst 16758 57 4920 4990 16760
= 1215 1167
subst 16762 1211 1211 3353 16760
subst 16734 1215 16735 16761 16763
subst 16734 16735 1216 16757 16764
mp 1217 16733 16765
intro 16766
= 1213 0
s 1205
= 16769 0
spec 1168 1205 2198
subst 16770 1209 1211 2198 16771
= 1213 199
refl 1213
law 16774
subst 16773 1207 1205 2198 16775
subst 16768 16769 1211 16772 16776
mp 1214 16767 16777
intro 16778
= 1209 0
+ 1205 4920
= 16781 0
+ 1191 1
* 245 16783
+ 16784 1189
= 16785 0
+ 1199 245
= 16787 0
+ 14622 1
= 16789 0
= 1211 13487
subst 16791 1 1 3299 3353
= 16789 2
refl 16789
law 16794
subst 16793 14622 1210 14636 16795
subst 16790 1211 1211 16792 16796
subst 16790 1211 1211 14626 16797
spec 1187 1191 2198
subst 16788 16789 1211 16798 16799
+ 1199 1189
= 16801 4624
refl 16801
law 16803
subst 16802 1189 245 3047 16804
= 16785 5048
= 16784 1183
spec 3 1191 2198
refl 16784
law 16809
subst 16807 16783 1191 16808 16810
refl 16785
law 16812
subst 16806 16784 1199 16811 16813
subst 16786 16801 16787 16805 16814
subst 16786 16787 1211 16800 16815
+ 1205 4951
+ 16784 275
= 16817 16818
+ 14645 4951
+ 16784 11
= 16820 16821
all 16822
spec 14656 1 14657
spec 16823 57 16824
spec 16819 57 16825
subst 16782 16785 1211 16816 16826
+ 1205 0
= 1209 16828
refl 1209
law 16830
subst 16829 57 4920 4990 16831
= 1209 1167
refl 1205
law 16834
subst 16833 1205 1205 16835 16831
subst 16780 1209 16781 16832 16836
subst 16780 16781 1211 16827 16837
mp 1212 16779 16838
intro 16839
= 1207 0
s 1200
= 16842 0
spec 1168 1200 2198
subst 16843 1204 1205 2198 16844
= 1207 199
refl 1207
law 16847
subst 16846 1202 1200 2198 16848
subst 16841 16842 1205 16845 16849
mp 1208 16840 16850
intro 16851
= 1204 0
+ 1200 4920
= 16854 0
+ 16784 4925
= 16856 0
= 0 1205
subst 16858 1205 1205 16835 16835
+ 1199 4925
= 16860 4624
refl 16860
law 16862
subst 16861 4925 57 4935 16863
= 16856 4939
refl 16856
law 16866
subst 16865 16784 1199 16811 16867
subst 16857 16860 1205 16864 16868
subst 16857 1205 1205 16859 16869
+ 1200 4951
+ 16784 5
= 16871 16872
spec 16823 1 16824
spec 16873 57 16874
subst 16855 16856 1205 16870 16875
= 1204 4647
refl 1204
law 16878
subst 16877 57 4920 4990 16879
= 1204 1167
subst 16881 1200 1200 4633 16879
subst 16853 1204 16854 16880 16882
subst 16853 16854 1205 16876 16883
mp 1206 16852 16884
intro 16885
= 1202 0
s 1195
= 16888 0
spec 1168 1195 2198
subst 16889 1198 1200 2198 16890
= 1202 199
refl 1202
law 16893
subst 16892 248 1195 2198 16894
subst 16887 16888 1200 16891 16895
mp 1203 16886 16896
intro 16897
= 1198 0
+ 1195 4920
= 16900 0
* 245 3031
+ 16902 1189
= 16903 0
+ 1190 245
= 16905 0
* 245 1189
+ 16907 1
= 16908 0
subst 4653 1200 1200 4633 4633
= 1200 4624
subst 16911 1 1 3299 4633
= 16908 2
= 16907 1183
refl 16907
law 16915
subst 16914 1189 1191 2198 16916
refl 16908
law 16918
subst 16913 16907 1199 16917 16919
subst 16909 1200 1200 16912 16920
subst 16909 1200 1200 16910 16921
spec 1187 57 2198
subst 16906 16908 1200 16922 16923
+ 1190 1189
= 16925 4674
refl 16925
law 16927
subst 16926 1189 245 3047 16928
= 16903 5048
= 16902 1183
spec 3 57 2198
refl 16902
law 16933
subst 16931 3031 57 16932 16934
refl 16903
law 16936
subst 16930 16902 1190 16935 16937
subst 16904 16925 16905 16929 16938
subst 16904 16905 1200 16924 16939
+ 1195 4951
+ 16902 275
= 16941 16942
+ 1190 8
+ 16944 4951
+ 16902 11
= 16945 16946
all 16947
+ 16944 1173
+ 57 20
* 245 16950
+ 16951 11
= 16949 16952
all 16953
all 16954
spec 1181 57 2198
spec 16955 1 16956
spec 16948 57 16957
spec 16943 57 16958
subst 16901 16903 1200 16940 16959
+ 1195 0
= 1198 16961
refl 1198
law 16963
subst 16962 57 4920 4990 16964
= 1198 1167
subst 16966 1195 1195 3338 16964
subst 16899 1198 16900 16965 16967
subst 16899 16900 1200 16960 16968
mp 1201 16898 16969
intro 16970
s 1191
= 16972 0
spec 1168 1191 2198
subst 16973 1194 1195 2198 16974
subst 3909 245 1191 2198 3911
subst 3882 16972 1195 16975 16976
mp 1197 16971 16977
intro 16978
= 1194 0
+ 1191 4920
= 16981 0
+ 16902 4925
= 16983 0
= 0 1195
subst 16985 1195 1195 3338 3338
+ 1190 4925
= 16987 4674
refl 16987
law 16989
subst 16988 4925 57 4935 16990
= 16983 4939
refl 16983
law 16993
subst 16992 16902 1190 16935 16994
subst 16984 16987 1195 16991 16995
subst 16984 1195 1195 16986 16996
+ 1191 4951
+ 16902 5
= 16998 16999
spec 16948 1 16957
spec 17000 57 17001
subst 16982 16983 1195 16997 17002
subst 3319 57 4920 4990 3321
= 1194 1167
subst 17005 1191 1191 4683 3321
subst 16980 1194 16981 17004 17006
subst 16980 16981 1195 17003 17007
mp 1196 16979 17008
intro 17009
= 245 0
spec 1168 57 2198
subst 17011 1189 1191 2198 17012
= 245 199
subst 17014 57 57 3223 3046
subst 17011 245 1191 17013 17015
mp 1193 17010 17016
intro 17017
+ 4920 4920
= 17019 0
* 245 13671
+ 17021 1189
= 17022 0
+ 4919 245
= 17024 0
* 245 4925
+ 17026 1
= 17027 0
= 0 1191
subst 17029 1191 1191 4683 4683
= 1191 4674
subst 17031 1 1 3299 4683
= 17027 2
= 17026 1183
refl 17026
law 17035
subst 17034 4925 57 4935 17036
refl 17027
law 17038
subst 17033 17026 1190 17037 17039
subst 17028 1191 1191 17032 17040
subst 17028 1191 1191 17030 17041
spec 1187 1 2198
subst 17025 17027 1191 17042 17043
+ 4919 1189
= 17045 4951
refl 17045
law 17047
subst 17046 1189 245 3047 17048
= 17022 5048
= 17021 1183
spec 6 1 2198
refl 17021
law 17053
subst 17051 13671 1 17052 17054
refl 17022
law 17056
subst 17050 17021 4919 17055 17057
subst 17023 17045 17024 17049 17058
subst 17023 17024 1191 17044 17059
+ 4920 4951
+ 17021 275
= 17061 17062
+ 4919 8
+ 17064 4951
+ 17021 11
= 17065 17066
all 17067
+ 17064 1173
+ 1 20
* 245 17070
+ 17071 11
= 17069 17072
all 17073
all 17074
spec 1181 1 2198
spec 17075 1 17076
spec 17068 57 17077
spec 17063 57 17078
subst 17020 17022 1191 17060 17079
+ 4920 57
+ 4920 0
= 17081 17082
refl 17081
law 17084
subst 17083 57 4920 4990 17085
= 1189 1167
subst 17087 57 4920 4990 3043
subst 3030 17081 17019 17086 17088
subst 3030 17019 1191 17080 17089
mp 1192 17018 17090
intro 17091
+ 246 245
= 17093 0
+ 57 3772
+ 57 17095
+ 8 57
* 245 17097
+ 17098 1
= 0 17099
= 17099 0
+ 17096 1
add0 17096
law 17103
= 17099 2
= 17098 0
* 1189 275
* 1189 3887
= 17108 0
+ 275 275
+ 3887 3887
= 17111 0
+ 0 275
+ 57 17113
+ 8 3887
+ 57 17115
= 17116 275
+ 8 275
= 17118 3889
spec 37 0 2198
spec 36 57 17120
spec 17119 0 17121
refl 17114
law 17123
subst 17117 17113 17095 17122 17124
spec 3891 0 3892
spec 3890 275 17126
subst 17112 17114 17096 17125 17127
* 57 275
+ 17129 17129
* 57 3887
+ 17131 17131
= 17132 0
+ 275 17129
+ 3887 17131
= 17135 3888
= 17131 0
* 57 57
+ 17138 61
+ 17138 420
= 17140 0
+ 57 61
+ 57 420
= 17143 275
refl 17142
law 17145
subst 17144 61 0 3930 17146
= 17140 3934
spec 62 57 2198
refl 17139
law 17150
subst 17148 17138 57 17149 17151
subst 17141 17142 275 17147 17152
= 17129 17139
spec 3983 57 3984
spec 17154 0 17155
subst 17137 17139 275 17153 17156
refl 17134
law 17158
subst 17136 17129 275 17157 17159
+ 0 17131
= 17132 17161
refl 17130
law 17163
subst 17162 17129 275 17157 17164
subst 17133 17134 17110 17160 17165
spec 3940 275 3946
subst 17109 17130 17110 17166 17167
subst 17109 17110 17096 17128 17168
* 1189 1167
* 1189 17097
= 17171 3921
spec 18 0 2198
spec 17 57 17173
refl 17170
law 17175
subst 17172 1167 275 17174 17176
* 0 17097
= 17098 17178
refl 1185
law 17180
subst 17179 245 1189 3044 17181
subst 17106 17170 17107 17177 17182
subst 17106 17107 17096 17169 17183
refl 1186
law 17185
subst 17105 1185 17096 17184 17186
subst 17101 17102 17096 17104 17187
subst 17100 1186 17096 17188 17186
+ 3772 1189
+ 3782 1189
= 17191 0
+ 0 3885
+ 57 3887
+ 8 17194
= 17195 0
spec 17119 275 17121
subst 17196 17114 17096 17125 17197
+ 0 5048
+ 8 1189
+ 8 17200
= 17201 11
= 17200 0
+ 57 1167
+ 57 17097
= 17205 275
refl 17204
law 17207
subst 17206 1167 275 17174 17208
spec 17119 57 17121
subst 17203 17204 3885 17209 17210
refl 17199
law 17212
subst 17202 5048 3885 17211 17213
spec 3796 1189 3798
subst 17192 17199 17193 17214 17215
subst 17192 17193 17096 17198 17216
+ 3772 245
+ 3782 245
= 17219 3794
refl 17218
law 17221
subst 17220 245 1189 3044 17222
+ 0 245
= 17093 17224
refl 1184
law 17226
subst 17225 1183 3772 3953 17227
subst 17094 17218 17190 17223 17228
subst 17094 17190 17096 17217 17229
subst 17094 17096 1186 17189 17230
gen 17231
mp 1188 17092 17232
intro 17233
+ 2163 20
+ 17235 1171
= 17236 0
+ 118 118
+ 20 17238
+ 20 17239
+ 8 17240
+ 0 17241
+ 133 118
* 245 17243
+ 17244 21
= 0 17245
= 17245 0
+ 17240 16
+ 133 133
+ 118 17249
+ 118 17250
+ 8 20
+ 17251 17252
= 17253 0
+ 8 17239
+ 0 17255
+ 20 17256
+ 20 17250
+ 8 17258
+ 118 17259
= 17260 0
+ 20 17255
+ 0 17262
+ 118 17258
+ 8 17264
= 17265 11
+ 118 28
+ 20 119
= 17267 17268
+ 133 11
+ 8 134
= 17270 17271
all 17272
spec 37 20 2198
spec 17273 8 17274
spec 17269 17239 17275
refl 17263
law 17277
subst 17266 17262 17241 17276 17278
spec 17273 0 17274
spec 16008 17255 17280
subst 17261 17263 17242 17279 17281
+ 17239 16
+ 20 17283
+ 17250 17252
+ 118 17285
= 17286 119
= 17285 0
+ 8 17238
+ 0 17289
+ 20 17290
+ 20 17249
+ 8 17292
+ 118 17293
= 17294 0
+ 20 17289
+ 0 17296
+ 118 17292
+ 8 17298
= 17299 11
spec 17269 17238 17275
refl 17297
law 17302
subst 17300 17296 17255 17301 17303
spec 16008 17289 17280
subst 17295 17297 17256 17304 17305
+ 17238 16
+ 20 17307
+ 17249 17252
+ 118 17309
= 17310 119
= 17309 0
+ 8 118
+ 0 17313
+ 118 17314
+ 20 133
+ 8 17316
+ 133 17317
= 17318 0
+ 118 17313
+ 0 17320
+ 133 17316
+ 8 17322
= 17323 11
+ 133 28
+ 20 134
= 17325 17326
+ 334 11
+ 334 0
+ 8 17329
= 17328 17330
all 17331
spec 37 118 2198
spec 17332 8 17333
spec 17327 118 17334
refl 17321
law 17336
subst 17324 17320 17289 17335 17337
spec 17332 0 17333
spec 17272 17313 17339
subst 17319 17321 17290 17338 17340
+ 118 16
+ 118 17342
+ 133 17252
+ 133 17344
= 17345 134
= 17344 0
+ 0 141
+ 8 139
= 17349 11
+ 0 133
= 134 17351
spec 18 118 2198
spec 17352 8 17353
refl 17348
law 17355
subst 17350 141 17313 17354 17356
spec 17272 8 17339
subst 17347 17348 17314 17357 17358
refl 17343
law 17360
subst 17346 17342 17314 17359 17361
+ 17249 0
+ 133 134
= 17363 17364
+ 816 0
= 17366 17328
all 17367
spec 26 118 2198
spec 17368 118 17369
spec 17365 16 17370
subst 17312 17343 17315 17362 17371
subst 17312 17315 17290 17341 17372
refl 17308
law 17374
subst 17311 17307 17290 17373 17375
+ 17250 0
+ 118 17363
= 17377 17378
+ 133 8
+ 17380 0
= 17381 17270
all 17382
spec 26 20 2198
spec 17383 17238 17384
spec 17379 16 17385
subst 17288 17308 17291 17376 17386
subst 17288 17291 17256 17306 17387
refl 17284
law 17389
subst 17287 17283 17256 17388 17390
+ 17251 0
+ 118 17377
= 17392 17393
spec 17383 17239 17384
spec 17394 16 17395
subst 17254 17284 17257 17391 17396
subst 17254 17257 17242 17282 17397
+ 17240 11
+ 17251 21
= 17400 17392
refl 17399
law 17402
subst 17401 11 16 16017 17403
+ 0 21
= 17245 17405
= 17244 0
+ 20 118
* 1189 17408
+ 118 133
* 1189 17410
= 17411 0
+ 17408 17408
+ 17410 17410
= 17414 0
+ 118 17408
+ 20 17416
+ 133 17410
+ 118 17418
= 17419 119
+ 133 119
+ 118 134
= 17421 17422
spec 17332 20 17333
spec 17423 118 17424
refl 17417
law 17426
subst 17420 17416 17239 17425 17427
+ 17410 0
= 17429 17422
spec 17383 118 17384
spec 17430 17408 17431
subst 17415 17417 17240 17428 17432
* 57 17408
+ 17434 17434
* 57 17410
+ 17436 17436
= 17437 0
+ 17408 17434
+ 17410 17436
= 17440 17429
= 17436 0
* 57 118
+ 16035 17443
* 57 133
+ 17443 17445
= 17446 0
+ 20 17443
+ 118 17445
= 17449 119
spec 62 118 2198
refl 17448
law 17452
subst 17450 17443 118 17451 17453
+ 0 17445
= 17446 17455
spec 62 20 2198
refl 17444
law 17458
subst 17456 16035 20 17457 17459
subst 17447 17448 17408 17454 17460
* 57 119
+ 17443 61
= 17462 17463
spec 3983 20 3984
spec 17464 118 17465
subst 17442 17444 17408 17461 17466
refl 17439
law 17468
subst 17441 17434 17408 17467 17469
+ 0 17436
= 17437 17471
refl 17435
law 17473
subst 17472 17434 17408 17467 17474
subst 17438 17439 17413 17470 17475
spec 3940 17408 3946
subst 17412 17435 17413 17476 17477
subst 17412 17413 17240 17433 17478
* 1189 1175
* 1189 17243
= 17481 3921
spec 17352 20 17353
refl 17480
law 17484
subst 17482 1175 17408 17483 17485
* 0 17243
= 17244 17487
refl 1176
law 17489
subst 17488 245 1189 3044 17490
subst 17407 17480 17409 17486 17491
subst 17407 17409 17240 17479 17492
refl 1177
law 17494
subst 17406 1176 17240 17493 17495
subst 17247 17399 17248 17404 17496
subst 17247 17248 17242 17398 17497
subst 17246 1177 17242 17498 17495
+ 0 15945
+ 17289 17500
+ 17292 17289
= 17502 0
+ 0 17240
+ 8 17504
spec 35 17240 16011
+ 17238 17500
+ 8 17507
+ 17249 17289
+ 20 17509
= 17510 28
= 17509 0
+ 20 17408
+ 0 17513
+ 118 17514
+ 118 17410
+ 8 17516
+ 133 17517
= 17518 0
+ 118 17513
+ 0 17520
+ 133 17516
+ 8 17522
= 17523 11
= 17522 0
spec 17423 17408 17424
subst 17525 17417 17240 17428 17526
refl 17521
law 17528
subst 17524 17520 17240 17527 17529
spec 17272 17513 17339
subst 17519 17521 17504 17530 17531
+ 118 17500
+ 118 17533
+ 133 17289
+ 133 17535
= 17536 134
= 17535 0
+ 118 15945
+ 0 17539
+ 133 17238
+ 8 17541
= 17542 11
= 17541 0
+ 20 1175
+ 118 17243
= 17546 119
refl 17545
law 17548
subst 17547 1175 17408 17483 17549
spec 17423 20 17424
subst 17544 17545 17513 17550 17551
refl 17540
law 17553
subst 17543 17539 17513 17552 17554
spec 17272 15945 17339
subst 17538 17540 17514 17555 17556
refl 17534
law 17558
subst 17537 17533 17514 17557 17559
spec 17365 17500 17370
subst 17512 17534 17515 17560 17561
subst 17512 17515 17504 17532 17562
refl 17508
law 17564
subst 17511 17507 17504 17563 17565
+ 17292 0
+ 20 17363
= 17567 17568
spec 16025 17238 16026
spec 17569 17500 17570
subst 17503 17508 17505 17566 17571
subst 17503 17505 17242 17506 17572
+ 17289 1173
+ 17292 1171
= 17575 17567
= 1171 0
+ 17238 8
= 17578 0
+ 20 45
spec 16008 20 17280
+ 118 141
= 17582 119
+ 0 118
= 119 17584
spec 18 20 2198
spec 17585 0 17586
refl 16022
law 17588
subst 17583 28 45 17587 17589
+ 17238 0
+ 118 119
= 17591 17592
spec 17383 20 17384
spec 17593 0 17594
subst 17579 16022 17580 17590 17595
subst 17579 17580 17500 17581 17596
= 1171 16
* 1189 118
= 17599 0
+ 17443 17443
= 17601 0
+ 118 17443
= 17603 119
refl 16038
law 17605
subst 17604 16035 20 17457 17606
+ 0 17443
= 17601 17608
refl 16036
law 17610
subst 17609 16035 20 17457 17611
subst 17602 16038 15945 17607 17612
spec 3940 20 3946
subst 17600 16036 15945 17613 17614
= 1170 544
subst 17616 245 1189 3044 3721
subst 3716 16033 15945 17615 17617
refl 1173
law 17619
subst 17598 1172 15945 17618 17620
subst 17577 16021 17500 17597 17621
refl 17574
law 17623
subst 17576 1173 17500 17622 17624
+ 0 1171
= 17236 17626
= 17235 0
+ 17249 20
= 17629 0
+ 133 139
= 17631 134
refl 17582
law 17633
subst 17632 141 17313 17354 17634
spec 17365 8 17370
subst 17630 17582 17320 17635 17636
subst 17630 17320 17289 17335 17637
= 17235 45
= 2163 0
* 1189 133
= 17641 0
+ 17445 17445
= 17643 0
+ 133 17445
= 17645 134
refl 17603
law 17647
subst 17646 17443 118 17451 17648
= 17643 17455
refl 17601
law 17651
subst 17650 17443 118 17451 17652
subst 17644 17603 17238 17649 17653
spec 3940 118 3946
subst 17642 17601 17238 17654 17655
* 0 133
= 2163 17657
refl 1170
law 17659
subst 17658 245 1189 3044 17660
subst 17640 17599 17238 17656 17661
refl 1171
law 17663
subst 17639 1170 17238 17662 17664
subst 17628 17578 17289 17638 17665
refl 1174
law 17667
subst 17627 1171 17289 17666 17668
subst 17237 17574 17501 17625 17669
subst 17237 17501 17242 17573 17670
subst 17237 17242 1177 17499 17671
gen 17672
gen 17673
gen 17674
gen 17675
mp 1182 17234 17676
intro 17677
= 9 0
= 0 17097
refl 1167
law 17681
subst 17680 1167 275 17174 17682
= 17097 0
s 2
+ 8 1
s 17686
= 17687 199
add0 0
law 17689
refl 17685
law 17691
subst 17688 2 0 17690 17692
addS 0 1
law 17694
subst 17684 17685 199 17693 17695
subst 17680 1167 199 17696 17682
subst 17679 1167 275 17174 17697
subst 17679 275 1167 17683 17698
gen 17699
mp 1169 17678 17700
intro 17701
* 257 20
+ 17703 0
= 17704 154
imp 17705 95
all 17706
imp 17707 95
= 1155 17703
imp 17709 95
all 17710
imp 17711 95
* 334 118
s 17713
+ 17714 0
* 335 118
= 17715 17716
imp 17717 95
all 17718
imp 17719 95
+ 17716 0
= 17721 8
imp 17722 95
all 17723
imp 17724 95
= 17715 8
imp 17726 95
all 17727
imp 17728 95
imp 17725 17729
imp 17720 17730
* 435 133
s 17732
+ 17733 0
= 17734 20
imp 17735 95
all 17736
imp 17737 95
= 17734 8
imp 17739 95
all 17740
imp 17741 95
imp 114 17742
imp 17738 17743
all 17744
* 235 8
spec 131 229 2198
spec 17745 17746 17747
spec 17731 76 17748
+ 152 57
+ 17750 0
= 17751 17703
imp 17752 95
all 17753
imp 17754 95
= 1155 17750
imp 17756 95
all 17757
imp 17758 95
+ 17713 57
= 17715 17760
imp 17761 95
all 17762
imp 17763 95
+ 17760 0
= 17765 8
imp 17766 95
all 17767
imp 17768 95
imp 17769 17729
imp 17764 17770
+ 154 57
spec 17745 17772 17747
spec 17771 17746 17773
= 229 17772
= 1154 0
imp 17776 17729
spec 116 229 2198
spec 17777 17772 17778
+ 57 15845
= 0 17750
= 17750 0
+ 15845 57
* 20 133
+ 17784 0
+ 0 17784
= 17785 17786
spec 18 15845 2198
spec 17787 57 17788
= 17750 1167
= 15978 17657
spec 72 118 2198
spec 17791 8 17792
refl 17772
law 17794
subst 17790 154 15845 17793 17795
subst 17782 17783 17780 17789 17796
subst 17781 17772 17780 17797 17795
s 15845
+ 17784 57
= 0 17800
= 17800 0
+ 15845 1
s 17803
+ 17784 1
s 17805
= 17806 199
add0 15845
law 17808
refl 17804
law 17810
subst 17807 17803 15845 17809 17811
addS 15845 1
law 17813
subst 17802 17804 17799 17812 17814
refl 17783
law 17816
subst 17801 17783 17799 17815 17817
= 1154 199
refl 229
law 17820
subst 17819 154 15845 17793 17821
subst 17776 17799 17783 17818 17822
subst 17776 17783 17780 17789 17823
subst 17776 17780 17772 17798 17824
mp 17775 17779 17825
mp 17759 17774 17826
+ 152 20
+ 17828 0
= 17829 17703
imp 17830 95
all 17831
imp 17832 95
= 17751 17828
imp 17834 95
all 17835
imp 17836 95
+ 17713 118
= 17765 17838
imp 17839 95
all 17840
imp 17841 95
+ 17838 0
= 17843 8
imp 17844 95
all 17845
imp 17846 95
imp 17847 17769
imp 17842 17848
+ 17732 57
+ 17850 0
= 17851 20
imp 17852 95
all 17853
imp 17854 95
= 17851 8
imp 17856 95
all 17857
imp 17858 95
imp 114 17859
imp 17855 17860
all 17861
+ 154 8
spec 131 17772 2198
spec 17862 17863 17864
spec 17849 17746 17865
= 153 152
imp 17867 95
all 17868
imp 17869 95
+ 17713 0
= 17871 17713
imp 17872 95
all 17873
imp 17874 95
+ 17713 8
= 17765 17876
imp 17877 95
all 17878
imp 17879 95
imp 644 17880
imp 17875 17881
+ 17732 0
= 17883 17732
imp 17884 95
all 17885
imp 17886 95
+ 17732 20
+ 17888 0
+ 17732 8
= 17889 17890
imp 17891 95
all 17892
imp 17893 95
imp 114 17894
imp 17887 17895
all 17896
* 441 334
+ 17898 0
= 17899 118
imp 17900 95
all 17901
imp 17902 95
+ 17898 20
+ 17904 0
= 17905 141
imp 17906 95
all 17907
imp 17908 95
imp 114 17909
imp 17903 17910
all 17911
all 17912
spec 150 154 2198
spec 17913 154 17914
spec 17897 57 17915
spec 17882 8 17916
spec 98 154 2198
mp 17870 17917 17918
mp 640 17919 2198
mp 17837 17866 17920
= 17863 17746
= 17828 0
imp 17923 17847
spec 116 17863 2198
spec 17924 17746 17925
+ 8 15845
= 0 17703
= 17703 0
+ 57 118
* 17930 8
+ 57 133
* 17932 20
= 17933 0
+ 420 154
+ 16035 152
= 17936 0
+ 8 154
+ 20 152
= 17939 28
refl 17938
law 17941
subst 17940 154 15845 17793 17942
+ 0 152
= 17936 17944
refl 17935
law 17946
subst 17945 420 8 16040 17947
subst 17937 17938 17927 17943 17948
* 17932 0
+ 61 15978
= 17950 17951
spec 3944 118 3945
spec 17952 8 17953
subst 17934 17935 17927 17949 17954
= 17703 15834
= 257 0
+ 118 57
spec 17352 57 17353
+ 133 57
= 0 17960
= 17960 0
+ 118 1
s 17963
+ 133 1
s 17965
= 17966 199
add0 118
law 17968
refl 17964
law 17970
subst 17967 17963 118 17969 17971
addS 118 1
law 17973
subst 17962 17964 235 17972 17974
refl 17958
law 17976
subst 17961 17958 235 17975 17977
subst 17957 17958 17930 17959 17978
refl 17746
law 17980
subst 17956 235 17930 17979 17981
subst 17929 17931 17927 17955 17982
subst 17928 17746 17927 17983 17981
+ 15845 8
spec 17787 8 17788
= 17828 45
refl 17863
law 17988
subst 17987 154 15845 17793 17989
subst 17923 17985 17927 17986 17990
subst 17923 17927 17746 17984 17991
mp 17922 17926 17992
mp 17833 17921 17993
mp 17755 17827 17994
mp 17712 17749 17995
+ 335 0
= 17997 133
imp 17998 95
all 17999
imp 18000 95
= 17721 15977
imp 18002 95
all 18003
imp 18004 95
imp 127 18005
imp 18001 18006
= 2921 334
imp 18008 95
all 18009
imp 18010 95
* 436 20
+ 18012 0
= 18013 3562
imp 18014 95
all 18015
imp 18016 95
imp 114 18017
imp 18011 18018
all 18019
+ 2922 0
= 18021 118
imp 18022 95
all 18023
imp 18024 95
* 2922 20
+ 18026 0
= 18027 154
imp 18028 95
all 18029
imp 18030 95
imp 114 18031
imp 18025 18032
all 18033
all 18034
spec 163 235 2198
spec 18035 20 18036
spec 18020 8 18037
spec 18007 0 18038
mp 262 18039 2198
mp 114 18040 2198
mp 17708 17996 18041
intro 18042
intro 18043
intro 18044
gen 18045
gen 18046
gen 18047
gen 18048
mp 1166 17702 18049
intro 18050
* 154 75
* 133 18052
= 18053 0
* 8 15843
* 0 18055
* 0 18056
* 133 709
* 18058 700
= 0 18059
= 18059 0
* 18055 1147
* 20 15855
* 18063 700
= 18064 0
* 0 15843
* 0 18066
* 8 18067
* 8 15855
* 8 18069
* 20 18070
= 18071 0
* 8 18066
* 0 18073
* 20 18069
* 8 18075
= 18076 65
= 18075 0
* 70 15843
* 15835 0
* 8 76
= 18080 18081
spec 92 0 2198
spec 91 8 18083
spec 18082 15843 18084
* 65 15843
* 75 15855
* 0 15855
= 18087 18088
= 76 15834
spec 72 8 2198
spec 18090 0 18091
refl 18086
law 18093
subst 18089 65 70 18092 18094
= 0 18087
* 154 0
* 118 65
= 18097 18098
all 18099
spec 92 8 2198
spec 18100 0 18101
spec 90 15843 18102
subst 18096 18086 18073 18103 18094
subst 18078 18086 18079 18095 18104
subst 18078 18079 18056 18085 18105
refl 18074
law 18107
subst 18077 18073 18056 18106 18108
* 70 18066
spec 18082 18066 18084
* 65 18066
* 75 18069
* 0 18069
= 18113 18114
refl 18112
law 18116
subst 18115 65 70 18092 18117
= 0 18113
spec 90 18066 18102
subst 18119 18112 18068 18120 18117
subst 18072 18112 18110 18118 18121
subst 18072 18110 18074 18111 18122
subst 18072 18074 18057 18109 18123
* 15843 1147
* 8 18125
* 15855 700
* 20 18127
= 18128 76
= 18127 0
* 0 544
* 20 18131
* 8 133
* 8 18133
* 118 18134
= 18135 0
* 20 544
* 0 18137
* 118 18133
* 8 18139
= 18140 65
= 18139 0
* 15834 118
* 15845 0
* 8 653
= 18144 18145
spec 91 20 18083
spec 18146 118 18147
* 76 118
* 154 133
= 18150 17657
refl 18149
law 18152
subst 18151 76 15834 15893 18153
= 0 18150
* 15977 0
* 133 65
= 18156 18157
all 18158
spec 92 20 2198
spec 18159 0 18160
spec 18099 118 18161
subst 18155 18149 18137 18162 18153
subst 18142 18149 18143 18154 18163
subst 18142 18143 18066 18148 18164
refl 18138
law 18166
subst 18141 18137 18066 18165 18167
* 15834 544
spec 18146 544 18147
* 76 544
* 154 18133
* 0 18133
= 18172 18173
refl 18171
law 18175
subst 18174 76 15834 15893 18176
= 0 18172
spec 18099 544 18161
subst 18178 18171 18132 18179 18176
subst 18136 18171 18169 18177 18180
subst 18136 18169 18138 18170 18181
subst 18136 18138 18067 18168 18182
* 118 1147
* 20 18184
* 133 700
* 118 18186
= 18187 653
= 18186 0
* 0 653
* 8 15977
= 18191 65
spec 17791 0 17792
refl 18190
law 18194
subst 18192 653 544 18193 18195
* 544 0
* 18133 0
* 8 15978
= 18198 18199
spec 91 118 18083
spec 18200 0 18201
* 653 0
* 15977 8
= 18204 70
refl 18203
law 18206
subst 18205 653 544 18193 18207
= 0 18204
* 3562 0
* 334 65
= 18210 18211
all 18212
spec 92 118 2198
spec 18213 0 18214
spec 18158 0 18215
subst 18209 18203 18184 18216 18207
subst 18189 18203 18197 18208 18217
subst 18189 18197 18190 18202 18218
subst 18189 18190 18131 18196 18219
refl 18185
law 18221
subst 18188 18184 18131 18220 18222
* 15855 0
* 118 15978
= 18224 18225
spec 18159 118 18160
spec 18226 1147 18227
subst 18130 18185 18132 18223 18228
subst 18130 18132 18067 18183 18229
refl 18126
law 18231
subst 18129 18125 18067 18230 18232
* 18063 0
* 20 18224
= 18234 18235
spec 18100 15843 18101
spec 18236 1147 18237
subst 18065 18126 18068 18233 18238
subst 18065 18068 18057 18124 18239
* 0 700
= 18059 18241
= 18058 0
* 118 15835
* 133 15843
= 18245 0
* 8 709
* 133 118
* 20 18248
= 18249 76
spec 17791 20 17792
refl 18247
law 18252
subst 18250 709 15843 18251 18253
* 15845 20
* 17784 0
* 20 15978
= 18256 18257
spec 18100 118 18101
spec 18258 20 18259
* 154 20
* 152 118
= 18262 544
refl 18261
law 18264
subst 18263 154 15845 17793 18265
= 0 18262
* 152 0
* 133 76
= 18268 18269
spec 18213 8 18214
spec 18270 20 18271
subst 18267 18261 18244 18272 18265
subst 18246 18261 18255 18266 18273
subst 18246 18255 18247 18260 18274
subst 18246 18247 18055 18254 18275
= 18058 15978
refl 1146
law 18278
subst 18277 75 15835 15926 18279
subst 18243 18244 18055 18276 18280
refl 1148
law 18282
subst 18242 1146 18055 18281 18283
subst 18061 18062 18057 18240 18284
subst 18060 1148 18057 18285 18283
* 0 15835
* 0 18287
* 118 18288
* 8 18055
* 133 18290
= 18291 0
* 118 18287
* 0 18293
* 133 18055
* 8 18295
= 18296 65
= 18295 0
* 0 18244
* 8 18245
= 18300 65
refl 18299
law 18302
subst 18301 18244 18055 18276 18303
* 544 15835
spec 18200 15835 18201
* 653 15835
* 15977 15843
= 18308 18066
refl 18307
law 18310
subst 18309 653 544 18193 18311
= 0 18308
spec 18158 15835 18215
subst 18313 18307 18293 18314 18311
subst 18298 18307 18305 18312 18315
subst 18298 18305 18299 18306 18316
subst 18298 18299 18056 18304 18317
refl 18294
law 18319
subst 18297 18293 18056 18318 18320
* 544 18287
spec 18200 18287 18201
* 653 18287
* 15977 18055
= 18325 18056
refl 18324
law 18327
subst 18326 653 544 18193 18328
= 0 18325
spec 18158 18287 18215
subst 18330 18324 18289 18331 18328
subst 18292 18324 18322 18329 18332
subst 18292 18322 18294 18323 18333
subst 18292 18294 18057 18321 18334
= 18053 15978
= 18052 0
* 15834 70
* 15845 15835
= 18339 0
* 20 70
* 0 18341
* 8 18244
= 18343 65
= 18244 0
* 0 75
= 18247 65
refl 18346
law 18348
subst 18347 75 15835 15926 18349
* 15834 8
spec 18146 8 18147
* 76 8
= 18261 15834
refl 18353
law 18355
subst 18354 76 15834 15893 18356
= 0 18261
spec 18099 8 18161
subst 18358 18353 18341 18359 18356
subst 18345 18353 18351 18357 18360
subst 18345 18351 18346 18352 18361
subst 18345 18346 18287 18350 18362
refl 18342
law 18364
subst 18344 18341 18287 18363 18365
spec 18146 70 18147
subst 18340 18342 18288 18366 18367
* 15834 65
* 15845 75
= 18370 18144
refl 18369
law 18372
subst 18371 65 70 18092 18373
= 18052 18346
refl 1144
law 18376
subst 18375 76 15834 15893 18377
subst 18337 18369 18338 18374 18378
subst 18337 18338 18288 18368 18379
refl 1145
law 18381
subst 18336 1144 18288 18380 18382
subst 18054 18289 18057 18335 18383
subst 18054 18057 1148 18286 18384
gen 18385
gen 18386
gen 18387
gen 18388
mp 1153 18051 18389
intro 18390
* 118 174
+ 18392 0
= 18393 8
imp 18394 95
all 18395
imp 18396 95
imp 492 18397
all 18398
imp 1140 18399
all 18400
* 20 1
+ 18402 0
= 18403 8
imp 18404 95
all 18405
imp 18406 95
imp 602 18407
all 18408
ind 1140
= 18403 1
imp 18411 95
all 18412
imp 18413 95
* 118 1
+ 18415 0
= 18416 1
imp 18417 95
all 18418
imp 18419 95
= 18416 8
imp 18421 95
all 18422
imp 18423 95
imp 103 18424
imp 18420 18425
* 133 1
+ 18427 0
= 18428 20
imp 18429 95
all 18430
imp 18431 95
= 18428 8
imp 18433 95
all 18434
imp 18435 95
imp 114 18436
imp 18432 18437
all 18438
* 8 1
spec 131 18440 2198
spec 18439 1 18441
spec 18426 0 18442
= 18440 1
= 18402 0
imp 18445 18424
spec 116 18440 2198
spec 18446 1 18447
mul0 8
law 18449
mp 18444 18448 18450
mp 18414 18443 18451
= 5 20
imp 18453 95
all 18454
imp 18455 95
imp 114 103
imp 18456 18457
all 18458
spec 131 1 2198
spec 18459 0 18460
spec 18458 0 18461
spec 103 0 2198
mp 103 18462 18463
= 0 0
spec 116 0 2198
spec 115 0 18466
refl 0
law 18468
mp 18465 18467 18469
mp 98 18464 18470
mp 103 18452 18471
intro 18472
gen 18473
mp 18409 18410 18474
= 20 1
imp 18476 95
= 8 1
imp 18478 95
= 175 2922
imp 18480 95
all 18481
imp 18482 95
imp 18483 513
all 18484
all 18485
s 335
* 18487 8
s 18488
= 236 18489
imp 18490 95
all 18491
imp 18492 95
* 0 18489
+ 18494 118
= 20 18495
imp 18496 95
all 18497
imp 18498 95
imp 18499 95
imp 18493 18500
imp 18501 95
imp 18502 95
imp 18486 18503
imp 18504 95
imp 18505 95
imp 434 18506
imp 18507 95
imp 18508 95
all 18509
imp 18510 95
imp 18511 95
all 18512
imp 18513 95
= 175 497
imp 18515 95
all 18516
imp 18517 95
* 8 986
s 18519
+ 18520 0
= 18521 447
imp 18522 95
all 18523
imp 18524 95
+ 452 18519
= 133 18526
imp 18527 95
all 18528
imp 18529 95
imp 18530 95
imp 18525 18531
imp 18532 95
imp 322 18533
imp 18518 18534
all 18535
all 18536
* 436 8
s 18538
= 236 18539
imp 18540 95
all 18541
imp 18542 95
* 0 18539
+ 18544 118
= 20 18545
imp 18546 95
all 18547
imp 18548 95
imp 18549 95
imp 18543 18550
imp 18551 95
imp 18552 95
imp 18537 18553
imp 18554 95
imp 18555 95
imp 434 18556
imp 18557 95
imp 18558 95
all 18559
imp 18560 95
imp 18561 95
all 18562
imp 18563 95
= 8 17657
imp 18565 95
imp 18564 18566
imp 18567 95
imp 18568 95
all 18569
imp 18570 95
imp 18514 18571
imp 440 18534
all 18573
all 18574
imp 18575 481
imp 18576 95
imp 18577 95
imp 434 18578
imp 18579 95
imp 18580 95
all 18581
imp 18582 95
imp 18583 95
all 18584
imp 18585 95
* 8 2950
s 18587
+ 18588 0
= 18589 447
imp 18590 95
all 18591
imp 18592 95
+ 452 18587
= 133 18594
imp 18595 95
all 18596
imp 18597 95
imp 18598 95
imp 18593 18599
imp 18600 95
imp 322 18601
imp 496 18602
all 18603
all 18604
imp 18605 532
imp 18606 95
imp 18607 95
imp 434 18608
imp 18609 95
imp 18610 95
all 18611
imp 18612 95
imp 18613 95
all 18614
imp 18615 95
* 0 334
= 8 18617
imp 18618 95
imp 18616 18619
imp 18620 95
imp 18621 95
all 18622
imp 18623 95
imp 18586 18624
all 18625
spec 554 20 2198
spec 18626 8 18627
spec 18572 0 18628
mp 492 18629 2198
* 133 235
+ 18631 0
= 18632 20
imp 18633 95
all 18634
imp 18635 95
+ 18248 133
+ 18637 0
= 18638 20
imp 18639 95
all 18640
imp 18641 95
= 18632 18637
imp 18643 95
all 18644
imp 18645 95
* 334 257
+ 18647 0
* 334 133
+ 18649 334
= 18648 18650
imp 18651 95
all 18652
imp 18653 95
+ 18650 0
= 18655 8
imp 18656 95
all 18657
imp 18658 95
= 18648 8
imp 18660 95
all 18661
imp 18662 95
imp 18659 18663
imp 18654 18664
* 435 335
+ 18666 0
= 18667 20
imp 18668 95
all 18669
imp 18670 95
= 18667 8
imp 18672 95
all 18673
imp 18674 95
imp 114 18675
imp 18671 18676
all 18677
+ 709 118
spec 131 18392 2198
spec 18678 18679 18680
spec 18665 8 18681
= 18392 18679
= 18631 0
imp 18684 18663
spec 116 18392 2198
spec 18685 18679 18686
+ 15843 118
= 0 18637
= 18637 17351
refl 18679
law 18691
subst 18690 709 15843 18251 18692
subst 18689 18679 18688 18693 18692
* 118 16950
* 133 17930
= 18696 0
+ 118 15843
spec 17352 15843 17353
* 118 57
+ 18700 709
* 133 57
+ 18702 18248
= 18703 0
+ 118 709
+ 133 18248
= 18706 134
refl 18705
law 18708
subst 18707 709 15843 18251 18709
+ 0 18248
= 18703 18711
spec 59 118 2198
refl 18701
law 18714
subst 18712 18700 118 18713 18715
subst 18704 18705 18698 18710 18716
* 133 275
+ 18702 15978
= 18718 18719
* 334 11
* 334 0
+ 3562 18722
= 18721 18723
all 18724
spec 80 118 2198
spec 18725 57 18726
spec 18720 20 18727
subst 18697 18701 18698 18717 18728
subst 18697 18698 18688 18699 18729
= 18631 15978
= 235 0
+ 20 57
spec 17585 57 17586
= 0 17958
= 17958 0
+ 20 1
s 18737
= 17964 199
add0 20
law 18740
refl 18738
law 18742
subst 18739 18737 20 18741 18743
addS 20 1
law 18745
subst 18736 18738 174 18744 18746
refl 18733
law 18748
subst 18735 18733 174 18747 18749
subst 18732 18733 16950 18734 18750
refl 18392
law 18752
subst 18731 174 16950 18751 18753
subst 18684 18695 18688 18730 18754
subst 18684 18688 18679 18694 18755
mp 18683 18687 18756
mp 18646 18682 18757
+ 18133 0
= 18759 20
imp 18760 95
all 18761
imp 18762 95
= 18638 18133
imp 18764 95
all 18765
imp 18766 95
* 20 334
= 18655 18768
imp 18769 95
all 18770
imp 18771 95
+ 18768 0
= 18773 8
imp 18774 95
all 18775
imp 18776 95
imp 18777 18659
imp 18772 18778
* 435 334
+ 18780 435
+ 18781 0
= 18782 20
imp 18783 95
all 18784
imp 18785 95
= 18782 8
imp 18787 95
all 18788
imp 18789 95
imp 114 18790
imp 18786 18791
all 18792
spec 131 18679 2198
spec 18793 544 18794
spec 18779 8 18795
= 3794 18133
imp 18797 95
all 18798
imp 18799 95
= 18638 3782
imp 18801 95
all 18802
imp 18803 95
= 18655 15945
imp 18805 95
all 18806
imp 18807 95
= 16021 8
imp 18809 95
all 18810
imp 18811 95
imp 18812 18659
imp 18808 18813
spec 18793 3772 18794
spec 18814 544 18815
+ 18248 0
= 18817 8
imp 18818 95
all 18819
imp 18820 95
+ 18649 0
= 18822 20
imp 18823 95
all 18824
imp 18825 95
= 17329 8
imp 18827 95
all 18828
imp 18829 95
= 18655 21
imp 18831 95
all 18832
imp 18833 95
imp 18830 18834
imp 18826 18835
+ 18780 0
= 18837 118
imp 18838 95
all 18839
imp 18840 95
+ 18780 20
+ 18842 0
= 18843 141
imp 18844 95
all 18845
imp 18846 95
imp 114 18847
imp 18841 18848
all 18849
* 441 435
+ 18851 0
= 18852 118
imp 18853 95
all 18854
imp 18855 95
+ 18851 20
+ 18857 0
= 18858 141
imp 18859 95
all 18860
imp 18861 95
imp 114 18862
imp 18856 18863
all 18864
all 18865
spec 150 709 2198
spec 18866 0 18867
spec 18850 118 18868
spec 18836 0 18869
= 18822 8
imp 18871 95
all 18872
imp 18873 95
imp 18564 18874
spec 18875 0 2198
mp 543 18876 2198
mp 18821 18870 18877
= 134 18248
imp 18879 95
all 18880
imp 18881 95
= 17329 18649
imp 18883 95
all 18884
imp 18885 95
imp 18874 18830
imp 18886 18887
+ 435 0
= 18889 20
imp 18890 95
all 18891
imp 18892 95
= 18889 8
imp 18894 95
all 18895
imp 18896 95
imp 114 18897
imp 18893 18898
all 18899
spec 131 118 2198
spec 18900 709 18901
spec 18888 0 18902
+ 18702 0
= 18904 18248
imp 18905 95
all 18906
imp 18907 95
= 134 18702
imp 18909 95
all 18910
imp 18911 95
* 334 57
= 17329 18913
imp 18914 95
all 18915
imp 18916 95
+ 18913 0
= 18918 8
imp 18919 95
all 18920
imp 18921 95
imp 18922 18830
imp 18917 18923
spec 18900 18700 18901
spec 18924 709 18925
= 118 18700
= 133 0
imp 18928 18830
spec 116 118 2198
spec 18929 18700 18930
= 0 18702
refl 18700
law 18933
subst 18932 18700 118 18713 18934
mp 18927 18931 18935
mp 18912 18926 18936
= 18817 18248
imp 18938 95
all 18939
imp 18940 95
= 18918 18649
imp 18942 95
all 18943
imp 18944 95
imp 18874 18922
imp 18945 18946
* 435 57
+ 18948 0
= 18949 20
imp 18950 95
all 18951
imp 18952 95
= 18949 8
imp 18954 95
all 18955
imp 18956 95
imp 114 18957
imp 18953 18958
all 18959
spec 131 18700 2198
spec 18960 709 18961
spec 18947 709 18962
= 134 133
imp 18964 95
all 18965
imp 18966 95
= 17329 334
imp 18968 95
all 18969
imp 18970 95
= 18918 3562
imp 18972 95
all 18973
imp 18974 95
imp 644 18975
imp 18971 18976
= 18889 435
imp 18978 95
all 18979
imp 18980 95
* 435 20
+ 18982 0
* 435 8
= 18983 18984
imp 18985 95
all 18986
imp 18987 95
imp 114 18988
imp 18981 18989
all 18990
+ 441 0
= 18992 118
imp 18993 95
all 18994
imp 18995 95
* 441 20
+ 18997 0
= 18998 154
imp 18999 95
all 19000
imp 19001 95
imp 114 19002
imp 18996 19003
all 19004
all 19005
spec 163 118 2198
spec 19006 118 19007
spec 18991 57 19008
spec 18977 20 19009
spec 98 118 2198
mp 18967 19010 19011
= 1 20
imp 19013 95
= 5 118
imp 19015 95
all 19016
imp 19017 95
= 1 0
imp 19019 95
imp 19020 644
imp 103 19021
spec 216 1 2198
spec 19022 20 19023
spec 103 20 2198
mp 19018 19024 19025
subst 197 1 20 2198 3299
mp 18476 2198 19027
intro 19028
mp 19014 19026 19029
mp 834 19012 19030
mp 18908 18963 19031
= 709 709
= 18248 0
imp 19034 18874
spec 116 709 2198
spec 19035 709 19036
refl 709
law 19038
mp 19033 19037 19039
mp 18941 19032 19040
mp 18908 18937 19041
mp 18882 18903 19042
mp 18821 19043 18877
mp 900 18878 19044
mp 18804 18816 19045
+ 2902 0
= 19047 18133
imp 19048 95
all 19049
imp 19050 95
= 3794 2902
imp 19052 95
all 19053
imp 19054 95
* 20 245
= 16021 19056
imp 19057 95
all 19058
imp 19059 95
+ 19056 0
= 19061 8
imp 19062 95
all 19063
imp 19064 95
imp 19065 18812
imp 19060 19066
= 17591 20
imp 19068 95
all 19069
imp 19070 95
= 17591 8
imp 19072 95
all 19073
imp 19074 95
imp 114 19075
imp 19071 19076
all 19077
* 0 245
spec 131 3772 2198
spec 19078 19079 19080
spec 19067 544 19081
= 3772 19079
= 3782 0
imp 19084 18812
spec 116 3772 2198
spec 19085 19079 19086
= 0 2902
= 2902 0
= 2902 65
refl 19079
law 19091
subst 19090 245 1189 3044 19092
subst 19089 3818 3772 3850 19093
subst 19088 19079 3772 19094 19092
mp 19083 19087 19095
mp 19055 19082 19096
= 18759 18133
imp 19098 95
all 19099
imp 19100 95
= 19061 18768
imp 19102 95
all 19103
imp 19104 95
imp 18777 19065
imp 19105 19106
* 118 245
+ 19108 0
= 19109 20
imp 19110 95
all 19111
imp 19112 95
= 19109 8
imp 19114 95
all 19115
imp 19116 95
imp 114 19117
imp 19113 19118
all 19119
spec 131 19079 2198
spec 19120 544 19121
spec 19107 544 19122
= 419 133
imp 19124 95
all 19125
imp 19126 95
= 28 20
imp 19128 95
all 19129
imp 19130 95
= 19061 75
imp 19132 95
all 19133
imp 19134 95
imp 3018 19135
imp 19131 19136
= 119 118
imp 19138 95
all 19139
imp 19140 95
= 1134 154
imp 19142 95
all 19143
imp 19144 95
imp 114 19145
imp 19141 19146
all 19147
spec 163 0 2198
spec 162 0 19149
spec 19148 245 19150
spec 19137 118 19151
spec 98 0 2198
mp 98 19152 19153
= 57 118
imp 19155 95
imp 3020 3018
imp 644 19157
spec 216 57 2198
spec 19158 118 19159
= 1 118
imp 19161 95
= 5 133
imp 19163 95
all 19164
imp 19165 95
spec 19022 118 19023
spec 103 118 2198
mp 19166 19167 19168
= 118 1
subst 197 1 118 2198 3299
mp 19170 2198 19171
intro 19172
mp 19162 19169 19173
mp 720 19160 19174
= 118 57
subst 603 57 118 2198 3223
mp 19176 2198 19177
intro 19178
mp 19156 19175 19179
mp 19127 19154 19180
mp 19051 19123 19181
= 544 544
= 18133 0
imp 19184 18777
spec 116 544 2198
spec 19185 544 19186
refl 544
law 19188
mp 19183 19187 19189
mp 19101 19182 19190
mp 19051 19097 19191
mp 18800 19046 19192
mp 18767 18796 19193
= 544 8
spec 19185 8 19186
= 0 20
refl 8
law 19198
subst 19197 8 544 2198 19199
mp 19195 19196 19200
mp 18763 19194 19201
mp 18642 18758 19202
intro 19203
mp 545 2198 2198
intro 19205
intro 19206
mp 547 2198 19207
intro 19208
dne 19209
mp 545 19204 19210
intro 19211
mp 543 2198 2198
intro 19213
intro 19214
mp 547 2198 19215
intro 19216
dne 19217
mp 543 19212 19218
intro 19219
mp 548 19220 2198
mp 18636 2198 19221
intro 19222
gen 19223
mp 550 18630 19224
intro 19225
dne 19226
mp 18397 2198 19227
intro 19228
* 133 9
+ 19230 0
= 19231 20
imp 19232 95
all 19233
imp 19234 95
subst 19197 8 1 2198 19199
* 20 57
= 19237 0
= 18700 0
= 18904 8
imp 19240 95
all 19241
imp 19242 95
imp 19239 19243
spec 116 19237 2198
spec 19244 0 19245
= 0 8
imp 1102 461
all 19248
all 19249
= 17997 1106
imp 19251 95
all 19252
imp 19253 95
+ 1111 334
= 20 19255
imp 19256 95
all 19257
imp 19258 95
imp 19259 95
imp 19254 19260
imp 19261 95
imp 19262 95
imp 19250 19263
imp 19264 95
imp 19265 95
imp 434 19266
imp 19267 95
imp 19268 95
all 19269
imp 19270 95
imp 19271 95
all 19272
imp 19273 95
imp 19250 1120
imp 19275 95
imp 19276 95
imp 434 19277
imp 19278 95
imp 19279 95
all 19280
imp 19281 95
imp 19282 95
all 19283
imp 19284 95
imp 1102 513
all 19286
all 19287
= 258 1106
imp 19289 95
all 19290
imp 19291 95
+ 1111 133
= 20 19293
imp 19294 95
all 19295
imp 19296 95
imp 19297 95
imp 19292 19298
imp 19299 95
imp 19300 95
imp 19288 19301
imp 19302 95
imp 19303 95
imp 434 19304
imp 19305 95
imp 19306 95
all 19307
imp 19308 95
imp 19309 95
all 19310
imp 19311 95
imp 19288 1120
imp 19313 95
imp 19314 95
imp 434 19315
imp 19316 95
imp 19317 95
all 19318
imp 19319 95
imp 19320 95
all 19321
imp 19322 95
imp 19323 110
imp 19312 19324
imp 1102 18534
all 19326
all 19327
imp 19328 19301
imp 19329 95
imp 19330 95
imp 434 19331
imp 19332 95
imp 19333 95
all 19334
imp 19335 95
imp 19336 95
all 19337
imp 19338 95
imp 19328 1120
imp 19340 95
imp 19341 95
imp 434 19342
imp 19343 95
imp 19344 95
all 19345
imp 19346 95
imp 19347 95
all 19348
imp 19349 95
imp 19350 110
imp 19339 19351
all 19352
imp 18605 619
imp 19354 95
imp 19355 95
imp 434 19356
imp 19357 95
imp 19358 95
all 19359
imp 19360 95
imp 19361 95
all 19362
imp 19363 95
imp 18616 110
imp 19364 19365
all 19366
all 19367
spec 635 20 2198
spec 19368 57 19369
spec 19353 0 19370
spec 19325 20 19371
imp 852 513
all 19373
all 19374
s 17746
= 258 19376
imp 19377 95
all 19378
imp 19379 95
* 0 19376
+ 19381 133
= 20 19382
imp 19383 95
all 19384
imp 19385 95
imp 19386 95
imp 19380 19387
imp 19388 95
imp 19389 95
imp 19375 19390
imp 19391 95
imp 19392 95
imp 434 19393
imp 19394 95
imp 19395 95
all 19396
imp 19397 95
imp 19398 95
all 19399
imp 19400 95
= 199 57
subst 19402 1 8 19236 3223
subst 19401 9 57 19403 2198
mp 19285 19372 19404
spec 1131 20 2198
mp 19274 19405 19406
subst 19247 0 20 19407 18469
spec 59 20 2198
subst 19239 20 0 19408 19409
mp 19238 19246 19410
subst 19235 1 8 19236 19411
mp 18397 2198 19412
intro 19413
mp 18479 19229 19414
intro 19415
dne 19416
mp 18397 2198 19417
intro 19418
* 8 235
+ 19420 0
= 19421 20
imp 19422 95
all 19423
imp 19424 95
= 0 118
refl 20
law 19427
subst 19426 20 1 2198 19428
* 1 174
+ 19430 0
= 19431 1
imp 19432 95
all 19433
imp 19434 95
* 1 235
+ 19436 0
= 19437 1
imp 19438 95
all 19439
imp 19440 95
= 19437 8
imp 19442 95
all 19443
imp 19444 95
imp 103 19445
imp 19441 19446
* 1 257
+ 19448 0
= 19449 20
imp 19450 95
all 19451
imp 19452 95
= 19449 8
imp 19454 95
all 19455
imp 19456 95
imp 114 19457
imp 19453 19458
all 19459
* 1 9
spec 131 19461 2198
spec 19460 1 19462
spec 19447 0 19463
= 19461 1
= 19430 0
imp 19466 19445
spec 116 19461 2198
spec 19467 1 19468
* 1 3887
spec 55 3887 2198
= 19430 54
= 174 0
spec 16015 57 16016
= 0 18733
= 18733 0
= 18738 199
add0 8
law 19478
refl 17687
law 19480
subst 19477 17686 8 19479 19481
addS 8 1
law 19483
subst 19476 17687 9 19482 19484
refl 17097
law 19486
subst 19475 17097 9 19485 19487
subst 19473 17097 3887 19474 19488
refl 19461
law 19490
subst 19472 9 3887 19489 19491
subst 19466 19470 1 19471 19492
mp 19465 19469 19493
mp 19435 19464 19494
mp 103 19495 18471
subst 19425 1 20 19429 19496
mp 18397 2198 19497
intro 19498
mp 18477 19419 19499
intro 19500
dne 19501
intro 19502
gen 19503
intro 19504
gen 19505
mp 18401 18475 19506
intro 19507
gen 19508
mp 1143 18391 19509
intro 19510
imp 1102 575
all 19512
all 19513
imp 19514 1120
imp 19515 95
imp 19516 95
imp 434 19517
imp 19518 95
imp 19519 95
all 19520
imp 19521 95
imp 19522 95
all 19523
imp 19524 95
s 15855
+ 19526 0
= 19527 1106
imp 19528 95
all 19529
imp 19530 95
+ 1111 15855
= 20 19532
imp 19533 95
all 19534
imp 19535 95
imp 19536 95
imp 19531 19537
imp 19538 95
imp 19539 95
imp 19514 19540
imp 19541 95
imp 19542 95
imp 434 19543
imp 19544 95
imp 19545 95
all 19546
imp 19547 95
imp 19548 95
all 19549
imp 19550 95
imp 602 19551
spec 1065 0 2198
spec 1064 1 19553
spec 19552 57 19554
spec 1097 0 2198
mp 1097 19555 19556
subst 19525 61 0 3930 19557
gen 19558
mp 1132 19511 19559
intro 19560
= 57 427
imp 19562 95
all 19563
imp 19564 95
imp 19565 95
imp 425 19566
imp 19567 95
= 57 315
imp 19569 95
all 19570
imp 19571 95
imp 19572 95
imp 304 19573
imp 19574 95
s 18133
+ 19576 0
= 19577 447
imp 19578 95
all 19579
imp 19580 95
+ 452 18133
= 57 19582
imp 19583 95
all 19584
imp 19585 95
imp 19586 95
imp 19581 19587
imp 19588 95
imp 19575 19589
imp 559 19590
all 19591
all 19592
imp 19568 95
imp 19593 19594
imp 19595 95
imp 19596 95
imp 19568 19597
imp 19598 95
imp 19599 95
all 19600
imp 19601 95
spec 1095 57 2198
s 17138
= 419 19604
imp 19605 95
all 19606
imp 19607 95
* 0 19604
+ 19609 57
= 57 19610
imp 19611 95
all 19612
imp 19613 95
imp 19614 95
imp 19608 19615
imp 19616 95
* 174 57
s 19618
= 10 19619
imp 19620 95
all 19621
imp 19622 95
* 0 19619
+ 19624 8
= 57 19625
imp 19626 95
all 19627
imp 19628 95
imp 19629 95
imp 19623 19630
imp 19631 95
+ 17799 0
* 445 57
s 19634
= 19633 19635
imp 19636 95
all 19637
imp 19638 95
* 0 19635
+ 19640 15845
= 57 19641
imp 19642 95
all 19643
imp 19644 95
imp 19645 95
imp 19639 19646
imp 19647 95
imp 19632 19648
imp 559 19649
all 19650
all 19651
imp 19617 95
imp 19652 19653
imp 19654 95
imp 19655 95
imp 19617 19656
imp 19657 95
spec 19600 57 2198
= 3024 19604
spec 19606 1 2198
= 0 19604
= 19604 0
= 19604 199
refl 19604
law 19665
subst 19664 17138 57 17149 19666
subst 19663 245 1189 3044 19667
subst 19662 19604 1189 19668 19666
subst 3027 1189 19604 19669 3055
mp 19660 19661 19670
intro 19671
mp 19608 2198 19672
* 1 19604
+ 19674 57
= 57 19675
spec 19612 1 2198
= 0 19675
= 19675 0
= 19675 1167
= 19674 0
* 1 1189
spec 55 1189 2198
= 19674 54
refl 19674
law 19685
subst 19684 19604 1189 19668 19686
subst 19681 19682 1 19683 19687
refl 19675
law 19689
subst 19680 19674 1 19688 19690
subst 19679 4925 57 4935 19691
subst 19678 19675 57 19692 19690
mp 19676 19677 19693
intro 19694
mp 19614 19673 19695
intro 19696
mp 19617 2198 19697
= 175 20
imp 19699 95
all 19700
imp 19701 95
spec 187 8 2198
= 236 1
imp 19704 95
all 19705
imp 19706 95
imp 103 2618
imp 19707 19708
= 258 20
imp 19710 95
all 19711
imp 19712 95
= 258 8
imp 19714 95
all 19715
imp 19716 95
imp 114 19717
imp 19713 19718
all 19719
spec 131 9 2198
spec 19720 1 19721
spec 19709 8 19722
mp 559 19723 2198
spec 103 8 2198
mp 18456 19724 19725
mp 19702 19703 19726
intro 19727
dne 19728
intro 19729
intro 19730
gen 19731
gen 19732
mp 19652 2198 19733
mp 19617 19734 19697
intro 19735
mp 19655 19698 19736
intro 19737
mp 19658 19659 19738
intro 19739
mp 19602 19603 19740
intro 19741
gen 19742
mp 1098 19561 19743
intro 19744
* 133 435
s 19746
+ 19747 0
= 19748 18489
imp 19749 95
all 19750
imp 19751 95
+ 18494 19746
= 20 19753
imp 19754 95
all 19755
imp 19756 95
imp 19757 95
imp 19752 19758
imp 19759 95
imp 19760 95
imp 18486 19761
imp 19762 95
imp 19763 95
imp 434 19764
imp 19765 95
imp 19766 95
all 19767
imp 19768 95
imp 19769 95
all 19770
imp 19771 95
= 175 2958
imp 19773 95
all 19774
imp 19775 95
imp 19776 18534
all 19777
all 19778
* 334 441
s 19780
+ 19781 0
s 436
* 19783 8
s 19784
= 19782 19785
imp 19786 95
all 19787
imp 19788 95
* 0 19785
+ 19790 19780
= 20 19791
imp 19792 95
all 19793
imp 19794 95
imp 19795 95
imp 19789 19796
imp 19797 95
imp 19798 95
imp 19779 19799
imp 19800 95
imp 19801 95
imp 434 19802
imp 19803 95
imp 19804 95
all 19805
imp 19806 95
imp 19807 95
all 19808
imp 19809 95
= 10 737
imp 19811 95
all 19812
imp 19813 95
* 0 737
+ 19815 8
= 435 19816
imp 19817 95
all 19818
imp 19819 95
imp 19820 95
imp 19814 19821
imp 19822 95
imp 19823 322
imp 19776 19824
all 19825
all 19826
imp 19827 95
imp 19798 19828
imp 19829 95
imp 19830 95
all 19831
imp 19832 95
imp 19833 95
all 19834
s 2922
* 19836 8
s 19837
= 236 19838
imp 19839 95
all 19840
imp 19841 95
* 0 19838
+ 19843 118
= 20 19844
imp 19845 95
all 19846
imp 19847 95
imp 19848 95
imp 19842 19849
imp 19850 95
s 986
= 175 19852
imp 19853 95
all 19854
imp 19855 95
imp 867 322
imp 19856 19857
all 19858
all 19859
imp 19860 95
imp 19851 19861
imp 19862 95
imp 19863 95
all 19864
imp 19865 95
imp 19866 95
all 19867
imp 19868 95
= 986 955
imp 19870 95
all 19871
imp 19872 95
imp 19873 95
imp 953 19874
imp 19875 95
imp 19876 322
imp 947 19877
all 19878
all 19879
imp 19880 95
imp 943 19881
imp 19882 95
imp 19883 95
all 19884
imp 19885 95
imp 19886 95
all 19887
imp 19888 95
all 19889
all 19890
spec 978 8 2198
spec 19891 0 19892
spec 976 235 19893
spec 19869 17784 19894
imp 19856 18602
all 19896
all 19897
* 435 497
s 19899
+ 19900 0
= 19901 19838
imp 19902 95
all 19903
imp 19904 95
+ 19843 19899
= 20 19906
imp 19907 95
all 19908
imp 19909 95
imp 19910 95
imp 19905 19911
imp 19912 95
imp 19913 95
imp 19898 19914
imp 19915 95
imp 19916 95
imp 434 19917
imp 19918 95
imp 19919 95
all 19920
imp 19921 95
imp 19922 95
all 19923
imp 19924 95
s 2950
= 175 19926
imp 19927 95
all 19928
imp 19929 95
v n11
* 8 19931
s 19932
+ 19933 0
= 19934 447
imp 19935 95
all 19936
imp 19937 95
+ 452 19932
= 133 19939
imp 19940 95
all 19941
imp 19942 95
imp 19943 95
imp 19938 19944
imp 19945 95
imp 322 19946
imp 19930 19947
all 19948
all 19949
* 441 986
s 19951
+ 19952 0
s 2958
* 19954 8
s 19955
= 19953 19956
imp 19957 95
all 19958
imp 19959 95
* 0 19956
+ 19961 19951
= 20 19962
imp 19963 95
all 19964
imp 19965 95
imp 19966 95
imp 19960 19967
imp 19968 95
imp 19969 95
imp 19950 19970
imp 19971 95
imp 19972 95
imp 434 19973
imp 19974 95
imp 19975 95
all 19976
imp 19977 95
imp 19978 95
all 19979
imp 19980 95
= 118 427
imp 19982 95
all 19983
imp 19984 95
imp 19985 95
imp 425 19986
imp 19987 95
= 334 315
imp 19989 95
all 19990
imp 19991 95
imp 19992 95
imp 304 19993
imp 19994 95
= 334 18594
imp 19996 95
all 19997
imp 19998 95
imp 19999 95
imp 18593 20000
imp 20001 95
imp 19995 20002
imp 19856 20003
all 20004
all 20005
= 118 19906
imp 20007 95
all 20008
imp 20009 95
imp 20010 95
imp 19905 20011
imp 20012 95
imp 20013 95
imp 20006 20014
imp 20015 95
imp 20016 95
imp 19988 20017
imp 20018 95
imp 20019 95
all 20020
imp 20021 95
spec 19979 8 2198
spec 20020 0 2198
s 17443
= 419 20025
imp 20026 95
all 20027
imp 20028 95
* 0 20025
+ 20030 57
= 133 20031
imp 20032 95
all 20033
imp 20034 95
imp 20035 95
imp 20029 20036
imp 20037 95
= 275 436
imp 20039 95
all 20040
imp 20041 95
= 275 2922
imp 20043 95
all 20044
imp 20045 95
s 17445
= 10 20047
imp 20048 95
all 20049
imp 20050 95
* 0 20047
+ 20052 8
= 334 20053
imp 20054 95
all 20055
imp 20056 95
imp 20057 95
imp 20051 20058
imp 20059 95
s 16035
= 10 20061
imp 20062 95
all 20063
imp 20064 95
* 0 20061
+ 20066 8
= 118 20067
imp 20068 95
all 20069
imp 20070 95
imp 20071 95
imp 20065 20072
imp 20073 95
imp 20060 20074
imp 20046 20075
spec 19826 1 2198
spec 20076 57 20077
spec 279 334 2198
mp 20042 20078 20079
mp 20038 20080 2198
mp 434 2198 20081
= 8 441
imp 20083 95
* 445 334
s 20085
= 18521 20086
imp 20087 95
all 20088
imp 20089 95
* 0 20086
+ 20091 18519
= 435 20092
imp 20093 95
all 20094
imp 20095 95
imp 20096 95
imp 20090 20097
imp 20098 95
+ 445 0
= 20100 2958
imp 20101 95
all 20102
imp 20103 95
s 235
+ 20105 0
= 20106 19852
imp 20107 95
all 20108
imp 20109 95
* 20105 435
s 20111
= 10 20112
imp 20113 95
all 20114
imp 20115 95
* 0 20112
+ 20117 8
= 441 20118
imp 20119 95
all 20120
imp 20121 95
imp 20122 95
imp 20116 20123
imp 20124 95
* 20105 133
s 20126
= 10 20127
imp 20128 95
all 20129
imp 20130 95
* 0 20127
+ 20132 8
= 334 20133
imp 20134 95
all 20135
imp 20136 95
imp 20137 95
imp 20131 20138
imp 20139 95
imp 20125 20140
imp 20110 20141
* 0 497
imp 962 19823
imp 19930 20144
all 20145
spec 20146 9 2198
spec 20142 20143 20147
= 20106 9
imp 20149 95
all 20150
imp 20151 95
imp 2618 20152
spec 181 9 2198
spec 20153 441 20154
mp 18518 20155 2198
mp 20104 20148 20156
= 236 986
imp 20158 95
all 20159
imp 20160 95
* 235 435
s 20162
= 10 20163
imp 20164 95
all 20165
imp 20166 95
* 0 20163
+ 20168 8
= 441 20169
imp 20170 95
all 20171
imp 20172 95
imp 20173 95
imp 20167 20174
imp 20175 95
= 18589 20112
imp 20177 95
all 20178
imp 20179 95
+ 20117 18587
= 441 20181
imp 20182 95
all 20183
imp 20184 95
imp 20185 95
imp 20180 20186
imp 20187 95
imp 20176 20188
imp 20161 20189
* 445 441
s 20191
= 19934 20192
imp 20193 95
all 20194
imp 20195 95
* 0 20192
+ 20197 19932
= 497 20198
imp 20199 95
all 20200
imp 20201 95
imp 20202 95
imp 20196 20203
imp 20204 95
imp 962 20205
imp 2954 20206
all 20207
spec 20208 8 2198
spec 20190 0 20209
mp 18518 20210 2198
all 20146
s 19931
= 175 20213
imp 20214 95
all 20215
imp 20216 95
imp 20217 996
all 20218
all 20219
= 236 19852
imp 20221 95
all 20222
imp 20223 95
imp 411 20176
imp 20224 20225
imp 20220 20226
v n12
s 20228
= 175 20229
imp 20230 95
all 20231
imp 20232 95
* 174 986
s 20234
= 10 20235
imp 20236 95
all 20237
imp 20238 95
* 0 20235
+ 20240 8
= 2950 20241
imp 20242 95
all 20243
imp 20244 95
imp 20245 95
imp 20239 20246
imp 20247 95
imp 20248 962
imp 20233 20249
all 20250
all 20251
imp 19823 962
imp 19930 20253
imp 20252 20254
all 20255
* 174 2950
s 20257
= 10 20258
imp 20259 95
all 20260
imp 20261 95
* 0 20258
+ 20263 8
= 19931 20264
imp 20265 95
all 20266
imp 20267 95
imp 20268 95
imp 20262 20269
imp 20270 95
imp 20271 995
imp 852 20272
all 20273
all 20274
imp 867 995
imp 1003 20276
imp 20275 20277
all 20278
all 20279
* 174 19931
s 20281
= 10 20282
imp 20283 95
all 20284
imp 20285 95
* 0 20282
+ 20287 8
= 20228 20288
imp 20289 95
all 20290
imp 20291 95
imp 20292 95
imp 20286 20293
imp 20294 95
= 2950 860
imp 20296 95
all 20297
imp 20298 95
imp 20299 95
imp 858 20300
imp 20301 95
imp 20295 20302
imp 852 20303
all 20304
all 20305
= 497 908
imp 20307 95
all 20308
imp 20309 95
imp 20310 95
imp 906 20311
imp 20312 95
imp 20313 20248
imp 1003 20314
imp 20306 20315
all 20316
all 20317
all 20318
* 174 20228
s 20320
= 10 20321
imp 20322 95
all 20323
imp 20324 95
v n13
* 0 20321
+ 20327 8
= 20326 20328
imp 20329 95
all 20330
imp 20331 95
imp 20332 95
imp 20325 20333
imp 20334 95
imp 20335 867
imp 852 20336
all 20337
all 20338
imp 1010 20271
imp 1003 20340
imp 20339 20341
all 20342
all 20343
all 20344
all 20345
v n14
= 20347 988
imp 20348 95
all 20349
imp 20350 95
imp 20351 95
imp 985 20352
imp 20353 95
imp 20354 867
imp 852 20355
all 20356
all 20357
= 20228 860
imp 20359 95
all 20360
imp 20361 95
imp 20362 95
imp 858 20363
imp 20364 95
imp 1010 20365
imp 1003 20366
imp 20358 20367
all 20368
all 20369
all 20370
all 20371
all 20372
spec 1019 334 2198
spec 20373 133 20374
spec 20346 118 20375
spec 20319 20 20376
spec 20280 2922 20377
spec 20256 8 20378
spec 20227 0 20379
mp 20212 20380 2198
mp 19776 20381 2198
mp 322 20382 2198
mp 19823 20211 20383
mp 20099 20157 20384
intro 20385
= 28 497
imp 20387 95
all 20388
imp 20389 95
= 20 0
imp 20391 95
imp 20392 2618
imp 127 20393
spec 216 8 2198
spec 20394 441 20395
= 236 9
imp 20397 95
all 20398
imp 20399 95
imp 20400 127
spec 667 8 2198
spec 20401 441 20402
mp 19776 20403 2198
mp 20390 20396 20404
mp 20084 20405 2198
mp 18518 20386 20406
mp 18533 2198 20407
intro 20408
* 20 2950
s 20410
+ 20411 0
s 9
* 20413 133
s 20414
= 20412 20415
imp 20416 95
all 20417
imp 20418 95
* 0 20415
+ 20420 20410
= 334 20421
imp 20422 95
all 20423
imp 20424 95
imp 20425 95
imp 20419 20426
imp 20427 95
subst 19197 8 441 2198 19199
s 19852
* 20430 133
s 20431
= 18589 20432
imp 20433 95
all 20434
imp 20435 95
* 0 20432
+ 20437 18587
= 334 20438
imp 20439 95
all 20440
imp 20441 95
imp 20442 95
imp 20436 20443
imp 20444 95
* 2958 118
s 20446
= 10 20447
imp 20448 95
all 20449
imp 20450 95
* 0 20447
+ 20452 8
= 133 20453
imp 20454 95
all 20455
imp 20456 95
imp 20457 95
imp 20451 20458
imp 20459 95
= 18021 20447
imp 20461 95
all 20462
imp 20463 95
+ 20452 441
= 133 20465
imp 20466 95
all 20467
imp 20468 95
imp 20469 95
imp 20464 20470
imp 20471 95
+ 2958 0
* 19852 133
s 20474
= 20473 20475
imp 20476 95
all 20477
imp 20478 95
* 0 20475
+ 20480 497
= 334 20481
imp 20482 95
all 20483
imp 20484 95
imp 20485 95
imp 20479 20486
imp 20487 95
= 10 20475
imp 20489 95
all 20490
imp 20491 95
+ 20480 8
= 334 20493
imp 20494 95
all 20495
imp 20496 95
imp 20497 95
imp 20492 20498
imp 20499 95
= 441 0
imp 20500 20501
imp 20488 20502
* 19926 334
s 20504
= 175 20505
imp 20506 95
all 20507
imp 20508 95
* 0 20505
+ 20510 20
= 435 20511
imp 20512 95
all 20513
imp 20514 95
imp 20515 95
imp 20509 20516
imp 20517 95
= 10 20505
imp 20519 95
all 20520
imp 20521 95
+ 20510 8
= 435 20523
imp 20524 95
all 20525
imp 20526 95
imp 20527 95
imp 20522 20528
imp 20529 95
imp 20530 110
imp 20518 20531
all 20532
= 175 20163
imp 20534 95
all 20535
imp 20536 95
+ 20168 20
= 441 20538
imp 20539 95
all 20540
imp 20541 95
imp 20542 95
imp 20537 20543
imp 20544 95
imp 20176 110
imp 20545 20546
all 20547
all 20548
= 497 392
imp 20550 95
all 20551
imp 20552 95
imp 20553 95
imp 390 20554
imp 20555 95
= 497 404
imp 20557 95
all 20558
imp 20559 95
imp 20560 95
imp 403 20561
imp 20562 95
imp 20563 110
imp 20556 20564
all 20565
all 20566
all 20567
spec 417 118 2198
spec 20568 20 20569
spec 20549 441 20570
spec 20533 435 20571
spec 20503 0 20572
* 2958 334
s 20574
= 18021 20575
imp 20576 95
all 20577
imp 20578 95
* 0 20575
+ 20580 441
= 435 20581
imp 20582 95
all 20583
imp 20584 95
imp 20585 95
imp 20579 20586
imp 20587 95
= 20473 2958
imp 20589 95
all 20590
imp 20591 95
+ 19852 0
= 20593 19852
imp 20594 95
all 20595
imp 20596 95
* 19852 435
s 20598
= 10 20599
imp 20600 95
all 20601
imp 20602 95
* 0 20599
+ 20604 8
= 441 20605
imp 20606 95
all 20607
imp 20608 95
imp 20609 95
imp 20603 20610
imp 20611 95
imp 20612 20500
imp 20597 20613
spec 20146 441 2198
spec 20614 435 20615
spec 98 2922 2198
mp 20592 20616 20617
mp 20588 20618 2198
mp 20472 20573 20619
= 175 781
imp 20621 95
all 20622
imp 20623 95
* 0 781
+ 20625 20
= 334 20626
imp 20627 95
all 20628
imp 20629 95
imp 20630 95
imp 20624 20631
imp 20632 95
subst 20633 8 441 2198 2198
mp 20460 20620 20634
subst 20445 435 0 20635 2198
subst 20428 441 8 20429 20636
mp 18533 2198 20637
intro 20638
mp 20084 20409 20639
intro 20640
dne 20641
intro 20642
intro 20643
gen 20644
gen 20645
mp 19779 2198 20646
mp 19798 20647 2198
intro 20648
mp 19801 20082 20649
intro 20650
mp 19804 20024 20651
intro 20652
mp 20022 20023 20653
intro 20654
intro 20655
mp 19827 2198 2198
intro 20657
intro 20658
mp 19829 2198 20659
intro 20660
dne 20661
mp 19827 20656 20662
intro 20663
mp 19798 2198 2198
intro 20665
intro 20666
mp 19829 2198 20667
intro 20668
dne 20669
mp 19798 20664 20670
intro 20671
mp 19830 20672 2198
mp 19981 2198 20673
intro 20674
gen 20675
mp 19832 2198 20676
intro 20677
dne 20678
mp 19925 2198 20679
intro 20680
gen 20681
mp 19835 19895 20682
intro 20683
dne 20684
intro 20685
mp 943 2198 2198
intro 20687
intro 20688
mp 1025 2198 20689
intro 20690
dne 20691
mp 943 20686 20692
intro 20693
mp 1023 2198 2198
intro 20695
intro 20696
mp 1025 2198 20697
intro 20698
dne 20699
mp 1023 20694 20700
intro 20701
mp 1026 2198 2198
intro 20703
intro 20704
mp 1028 2198 20705
intro 20706
dne 20707
mp 1026 20702 20708
intro 20709
mp 434 2198 2198
intro 20711
intro 20712
mp 1028 2198 20713
intro 20714
dne 20715
mp 434 20710 20716
intro 20717
mp 1029 20718 2198
mp 19810 2198 20719
intro 20720
gen 20721
mp 1031 2198 20722
intro 20723
dne 20724
mp 19772 2198 20725
intro 20726
gen 20727
mp 1034 2198 20728
intro 20729
dne 20730
intro 20731
gen 20732
gen 20733
gen 20734
mp 1066 19745 20735
intro 20736
* 235 441
s 20738
= 10 20739
imp 20740 95
all 20741
imp 20742 95
* 0 20739
+ 20744 8
= 497 20745
imp 20746 95
all 20747
imp 20748 95
imp 20749 95
imp 20743 20750
imp 20751 95
imp 20752 95
all 20753
imp 995 95
all 20755
imp 20756 95
= 2950 315
imp 20758 95
all 20759
imp 20760 95
imp 20761 95
imp 304 20762
imp 20763 95
imp 20764 95
all 20765
imp 20766 95
all 20767
spec 332 435 2198
spec 20768 334 20769
spec 20757 8 20770
= 175 20739
imp 20772 95
all 20773
imp 20774 95
+ 20744 20
= 497 20776
imp 20777 95
all 20778
imp 20779 95
imp 20780 95
imp 20775 20781
imp 20782 95
* 257 497
s 20784
= 10 20785
imp 20786 95
all 20787
imp 20788 95
* 0 20785
+ 20790 8
= 986 20791
imp 20792 95
all 20793
imp 20794 95
imp 20795 95
imp 20789 20796
imp 20797 95
= 175 740
imp 20799 95
all 20800
imp 20801 95
* 0 740
+ 20803 20
= 435 20804
imp 20805 95
all 20806
imp 20807 95
imp 20808 95
imp 20802 20809
imp 20810 95
= 10 740
imp 20812 95
all 20813
imp 20814 95
+ 20803 8
= 435 20816
imp 20817 95
all 20818
imp 20819 95
imp 20820 95
imp 20815 20821
imp 20822 95
* 257 435
s 20824
= 175 20825
imp 20826 95
all 20827
imp 20828 95
* 0 20825
+ 20830 20
= 441 20831
imp 20832 95
all 20833
imp 20834 95
imp 20835 95
imp 20829 20836
imp 20837 95
= 10 20825
imp 20839 95
all 20840
imp 20841 95
+ 20830 8
= 441 20843
imp 20844 95
all 20845
imp 20846 95
imp 20847 95
imp 20842 20848
imp 20849 95
imp 20850 110
imp 20838 20851
* 335 441
s 20853
= 175 20854
imp 20855 95
all 20856
imp 20857 95
* 0 20854
+ 20859 20
= 497 20860
imp 20861 95
all 20862
imp 20863 95
imp 20864 95
imp 20858 20865
imp 20866 95
= 10 20854
imp 20868 95
all 20869
imp 20870 95
+ 20859 8
= 497 20872
imp 20873 95
all 20874
imp 20875 95
imp 20876 95
imp 20871 20877
imp 20878 95
imp 20879 110
imp 20867 20880
all 20881
* 235 497
s 20883
= 175 20884
imp 20885 95
all 20886
imp 20887 95
* 0 20884
+ 20889 20
= 986 20890
imp 20891 95
all 20892
imp 20893 95
imp 20894 95
imp 20888 20895
imp 20896 95
= 10 20884
imp 20898 95
all 20899
imp 20900 95
+ 20889 8
= 986 20902
imp 20903 95
all 20904
imp 20905 95
imp 20906 95
imp 20901 20907
imp 20908 95
imp 20909 110
imp 20897 20910
all 20911
all 20912
= 2950 392
imp 20914 95
all 20915
imp 20916 95
imp 20917 95
imp 390 20918
imp 20919 95
= 2950 404
imp 20921 95
all 20922
imp 20923 95
imp 20924 95
imp 403 20925
imp 20926 95
imp 20927 110
imp 20920 20928
all 20929
all 20930
all 20931
spec 417 334 2198
spec 20932 133 20933
spec 20913 20 20934
spec 20882 0 20935
spec 20852 8 20936
= 236 133
imp 20938 95
all 20939
imp 20940 95
= 258 334
imp 20942 95
all 20943
imp 20944 95
imp 20798 20850
imp 20945 20946
imp 947 20249
all 20948
spec 20949 20 2198
spec 20947 0 20950
mp 20941 20951 2198
mp 20752 20952 2198
mp 20823 20937 20953
mp 20811 20954 2198
subst 20798 0 8 20955 2198
mp 20783 2198 20956
intro 20957
gen 20958
mp 20754 20771 20959
intro 20960
dne 20961
intro 20962
intro 20963
intro 20964
gen 20965
gen 20966
gen 20967
gen 20968
gen 20969
gen 20970
gen 20971
mp 1020 20737 20972
intro 20973
imp 724 683
imp 644 20975
all 20976
+ 334 20
+ 20978 0
= 20979 8
imp 20980 95
all 20981
imp 20982 95
imp 20983 95
imp 20977 20984
imp 20985 95
imp 20986 95
imp 644 20987
imp 20988 95
imp 20989 95
all 20990
+ 435 118
+ 20992 0
= 20993 8
imp 20994 95
all 20995
imp 20996 95
imp 20997 95
imp 686 20998
imp 20999 95
imp 21000 95
imp 644 21001
imp 21002 95
imp 21003 95
all 21004
imp 21005 95
spec 696 119 2198
spec 21006 8 21007
imp 995 322
imp 496 21009
all 21010
all 21011
imp 21012 95
imp 618 21013
imp 21014 95
imp 21015 95
all 21016
imp 21017 95
imp 21018 95
all 21019
imp 21020 95
imp 962 915
imp 947 21022
all 21023
all 21024
imp 21025 95
all 21026
= 11 334
imp 21028 95
all 21029
imp 21030 95
imp 21031 683
imp 644 21032
all 21033
imp 995 915
imp 496 21035
all 21036
all 21037
imp 21038 95
all 21039
imp 21040 95
imp 18897 21041
imp 21034 21042
imp 644 21043
= 18992 8
imp 21045 95
all 21046
imp 21047 95
imp 20248 915
imp 852 21049
all 21050
all 21051
imp 21052 95
all 21053
imp 21054 95
imp 21048 21055
imp 686 21056
imp 644 21057
all 21058
+ 497 0
= 21060 8
imp 21061 95
all 21062
imp 21063 95
= 19931 860
imp 21065 95
all 21066
imp 21067 95
imp 21068 95
imp 858 21069
imp 21070 95
imp 21071 915
imp 852 21072
all 21073
all 21074
imp 21075 95
all 21076
imp 21077 95
imp 21064 21078
imp 686 21079
imp 644 21080
all 21081
all 21082
spec 928 133 2198
spec 21083 118 21084
spec 21059 20 21085
spec 21044 0 21086
mp 644 21087 2198
mp 20977 21088 2198
= 17329 20978
imp 21090 95
all 21091
imp 21092 95
= 18889 20992
imp 21094 95
all 21095
imp 21096 95
imp 20997 18897
imp 21097 21098
= 18992 20
imp 21100 95
all 21101
imp 21102 95
imp 114 21048
imp 21103 21104
all 21105
spec 131 133 2198
spec 21106 17380 21107
spec 21099 0 21108
= 17380 17380
spec 21091 8 2198
refl 17380
law 21112
mp 21110 21111 21113
intro 21114
mp 21093 21109 21115
mp 20983 21116 2198
mp 18830 21089 21117
= 17997 18539
imp 21119 95
all 21120
imp 21121 95
+ 18544 334
= 20 21123
imp 21124 95
all 21125
imp 21126 95
imp 21127 95
imp 21122 21128
imp 21129 95
imp 20248 322
imp 18518 21131
all 21132
all 21133
imp 21134 95
imp 21130 21135
imp 21136 95
imp 21137 95
all 21138
imp 21139 95
imp 21140 95
all 21141
imp 21142 95
s 17716
= 258 21144
imp 21145 95
all 21146
imp 21147 95
* 0 21144
+ 21149 133
= 8 21150
imp 21151 95
all 21152
imp 21153 95
imp 21154 95
imp 21148 21155
imp 21156 95
= 133 19816
imp 21158 95
all 21159
imp 21160 95
imp 21161 95
imp 19814 21162
imp 21163 95
= 118 19816
imp 21165 95
all 21166
imp 21167 95
imp 21168 95
imp 19814 21169
imp 21170 95
imp 21164 21171
imp 496 21172
all 21173
all 21174
imp 21175 95
imp 21157 21176
imp 21177 95
imp 21178 95
all 21179
imp 21031 772
imp 644 21181
all 21182
= 11 435
imp 21184 95
all 21185
imp 21186 95
imp 21187 838
imp 644 21188
all 21189
* 436 133
s 21191
= 175 21192
imp 21193 95
all 21194
imp 21195 95
* 0 21192
+ 21197 20
= 8 21198
imp 21199 95
all 21200
imp 21201 95
imp 21202 95
imp 21196 21203
imp 21204 95
= 334 860
imp 21206 95
all 21207
imp 21208 95
imp 21209 95
imp 858 21210
imp 21211 95
imp 21212 874
imp 18518 21213
all 21214
all 21215
imp 21216 95
imp 21205 21217
imp 21218 95
imp 21219 95
all 21220
imp 21221 95
imp 679 21222
imp 21190 21223
imp 834 21224
imp 679 728
imp 644 21226
all 21227
= 8 20804
imp 21229 95
all 21230
imp 21231 95
imp 21232 95
imp 20802 21233
imp 21234 95
= 435 955
imp 21236 95
all 21237
imp 21238 95
imp 21239 95
imp 953 21240
imp 21241 95
= 118 955
imp 21243 95
all 21244
imp 21245 95
imp 21246 95
imp 953 21247
imp 21248 95
imp 21242 21249
imp 852 21250
all 21251
all 21252
imp 21253 95
imp 21235 21254
imp 21255 95
imp 21256 95
all 21257
imp 21258 95
imp 724 21259
imp 21228 21260
imp 720 21261
all 21262
spec 890 0 2198
spec 889 8 21264
spec 21263 118 21265
spec 21225 20 21266
mp 640 21267 2198
mp 21183 21268 2198
= 20993 20
imp 21270 95
all 21271
imp 21272 95
= 119 20992
imp 21274 95
all 21275
imp 21276 95
+ 441 133
= 134 21278
imp 21279 95
all 21280
imp 21281 95
+ 21278 0
= 21283 8
imp 21284 95
all 21285
imp 21286 95
imp 21287 900
imp 21282 21288
= 17329 20
imp 21290 95
all 21291
imp 21292 95
imp 114 18830
imp 21293 21294
all 21295
spec 131 20 2198
spec 21296 20978 21297
spec 21289 8 21298
+ 20 334
= 21300 20978
spec 21275 334 2198
spec 17585 334 17586
mp 21301 21302 21303
intro 21304
mp 21277 21299 21305
mp 21273 21306 2198
mp 123 21269 21307
imp 20271 322
imp 2901 21309
all 21310
all 21311
imp 21312 95
imp 2937 21313
imp 21314 95
imp 21315 95
all 21316
imp 21317 95
imp 21318 95
all 21319
imp 21320 95
spec 21319 0 2198
imp 995 21171
imp 496 21323
all 21324
all 21325
imp 21326 95
imp 21157 21327
imp 21328 95
spec 21138 20 2198
mp 21157 2198 2198
= 236 497
imp 21332 95
all 21333
imp 21334 95
= 334 20169
imp 21336 95
all 21337
imp 21338 95
imp 21339 95
imp 20167 21340
imp 21341 95
= 133 20169
imp 21343 95
all 21344
imp 21345 95
imp 21346 95
imp 20167 21347
imp 21348 95
imp 21342 21349
imp 21335 21350
= 334 955
imp 21352 95
all 21353
imp 21354 95
imp 21355 95
imp 953 21356
imp 21357 95
imp 21242 21358
imp 2901 21359
all 21360
spec 21361 8 2198
spec 21351 0 21362
mp 496 21363 2198
* 235 986
s 21365
= 10 21366
imp 21367 95
all 21368
imp 21369 95
* 0 21366
+ 21371 8
= 2950 21372
imp 21373 95
all 21374
imp 21375 95
imp 21376 95
imp 21370 21377
imp 21378 95
imp 21379 21342
imp 21335 21380
imp 20271 21242
imp 2901 21382
all 21383
spec 21384 8 2198
spec 21381 0 21385
mp 496 21386 2198
mp 995 21387 2198
mp 21164 21364 21388
intro 21389
intro 21390
gen 21391
gen 21392
mp 21326 21331 21393
intro 21394
mp 21329 21330 21395
intro 21396
mp 21140 21322 21397
intro 21398
intro 21399
mp 21175 2198 2198
intro 21401
intro 21402
mp 21177 2198 21403
intro 21404
dne 21405
mp 21175 21400 21406
intro 21407
intro 21331
intro 21409
mp 21177 2198 21410
intro 21411
dne 21412
mp 21157 21408 21413
intro 21414
mp 21178 21415 2198
mp 21321 2198 21416
intro 21417
gen 21418
mp 21180 21308 21419
intro 21420
dne 21421
mp 21143 2198 21422
intro 21423
gen 21424
mp 21027 21118 21425
intro 21426
dne 21427
intro 21428
mp 20983 2198 2198
intro 21430
intro 21431
mp 20985 2198 21432
intro 21433
dne 21434
mp 20983 21429 21435
intro 21436
mp 20977 2198 2198
intro 21438
intro 21439
mp 20985 2198 21440
intro 21441
dne 21442
mp 20977 21437 21443
intro 21444
mp 20986 2198 2198
intro 21446
intro 21447
mp 20988 2198 21448
intro 21449
dne 21450
mp 20986 21445 21451
intro 21452
mp 644 2198 2198
intro 21454
intro 21455
mp 20988 2198 21456
intro 21457
dne 21458
mp 644 21453 21459
intro 21460
mp 20989 21461 2198
mp 21021 2198 21462
intro 21463
gen 21464
mp 20991 21008 21465
intro 21466
dne 21467
gen 21468
gen 21469
gen 21470
gen 21471
mp 979 20974 21472
intro 21473
= 175 133
imp 21475 95
all 21476
imp 21477 95
imp 962 21171
imp 21478 21479
all 21480
all 21481
imp 21482 95
all 21483
imp 21484 95
imp 679 21485
all 21486
spec 21486 8 2198
spec 98 8 2198
mp 19131 21488 21489
intro 21490
= 175 257
imp 21492 95
all 21493
imp 21494 95
imp 21495 21479
all 21496
all 21497
imp 21498 95
all 21499
imp 21500 95
imp 779 21501
imp 21486 21502
all 21503
imp 559 916
all 21505
all 21506
imp 21507 95
all 21508
imp 21509 95
imp 18456 21510
ind 21486
= 1 315
imp 21513 95
all 21514
imp 21515 95
imp 21516 95
imp 304 21517
imp 21518 95
imp 19823 21519
imp 559 21520
all 21521
all 21522
spec 21508 1 2198
mp 21523 21524 19733
intro 21525
intro 21526
mp 21511 21512 21527
mp 679 2198 2198
= 175 335
imp 21530 95
all 21531
imp 21532 95
imp 995 874
imp 21533 21534
all 21535
all 21536
imp 21537 95
all 21538
imp 21539 95
imp 20176 95
all 21541
imp 962 95
all 21543
imp 21544 95
= 986 315
imp 21546 95
all 21547
imp 21548 95
imp 21549 95
imp 304 21550
imp 21551 95
imp 21552 95
all 21553
imp 21554 95
all 21555
spec 332 334 2198
spec 21556 133 21557
spec 21545 8 21558
imp 20248 21249
imp 440 21560
all 21561
all 21562
imp 21563 95
all 21564
imp 21565 95
* 257 334
s 21567
= 175 21568
imp 21569 95
all 21570
imp 21571 95
* 0 21568
+ 21573 20
= 8 21574
imp 21575 95
all 21576
imp 21577 95
imp 21578 95
imp 21572 21579
imp 21580 95
imp 21358 21249
imp 947 21582
all 21583
all 21584
imp 21585 95
imp 21581 21586
imp 21587 95
imp 21588 95
all 21589
= 65 435
imp 21591 95
all 21592
imp 21593 95
imp 21031 21594
imp 644 21595
all 21596
* 335 435
s 21598
= 175 21599
imp 21600 95
all 21601
imp 21602 95
* 0 21599
+ 21604 20
= 8 21605
imp 21606 95
all 21607
imp 21608 95
imp 21609 95
imp 21603 21610
imp 21611 95
= 435 988
imp 21613 95
all 21614
imp 21615 95
imp 21616 95
imp 985 21617
imp 21618 95
= 118 988
imp 21620 95
all 21621
imp 21622 95
imp 21623 95
imp 985 21624
imp 21625 95
imp 21619 21626
imp 496 21627
all 21628
all 21629
imp 21630 95
imp 21612 21631
imp 21632 95
imp 21633 95
all 21634
imp 21635 95
imp 21031 21636
imp 21597 21637
imp 3561 21638
= 275 435
imp 21640 95
all 21641
imp 21642 95
= 65 441
imp 21644 95
all 21645
imp 21646 95
imp 679 21647
imp 644 21648
all 21649
= 8 20776
imp 21651 95
all 21652
imp 21653 95
imp 21654 95
imp 20775 21655
imp 21656 95
= 441 20241
imp 21658 95
all 21659
imp 21660 95
imp 21661 95
imp 20239 21662
imp 21663 95
= 118 20241
imp 21665 95
all 21666
imp 21667 95
imp 21668 95
imp 20239 21669
imp 21670 95
imp 21664 21671
imp 852 21672
all 21673
all 21674
imp 21675 95
imp 21657 21676
imp 21677 95
imp 21678 95
all 21679
imp 21680 95
imp 21187 21681
imp 21650 21682
imp 21643 21683
all 21684
= 497 860
imp 21686 95
all 21687
imp 21688 95
imp 21689 95
imp 858 21690
imp 21691 95
imp 21692 874
imp 852 21693
all 21694
all 21695
imp 21696 95
imp 848 21697
imp 21698 95
imp 21699 95
all 21700
imp 21701 95
imp 679 21702
imp 841 21703
imp 834 21704
all 21705
all 21706
spec 890 8 2198
spec 21707 118 21708
spec 21685 20 21709
spec 21639 0 21710
mp 720 21711 2198
= 11 441
imp 21713 95
all 21714
imp 21715 95
imp 21716 21594
imp 644 21717
spec 21718 0 2198
mp 644 21719 2198
= 134 435
imp 21721 95
all 21722
imp 21723 95
= 28 334
imp 21725 95
all 21726
imp 21727 95
imp 18830 114
imp 21728 21729
spec 131 0 2198
spec 130 118 21731
spec 21730 334 21732
mp 724 21733 2198
mp 21724 21734 2198
mp 21187 21720 21735
intro 21736
intro 21737
gen 21738
mp 731 21712 21739
= 18992 133
imp 21741 95
all 21742
imp 21743 95
imp 21064 114
imp 20390 21745
spec 130 435 21731
spec 21746 118 21747
* 257 441
s 21749
= 10 21750
imp 21751 95
all 21752
imp 21753 95
* 0 21750
+ 21755 8
= 497 21756
imp 21757 95
all 21758
imp 21759 95
imp 21760 95
imp 21754 21761
imp 21762 95
= 11 497
imp 21764 95
all 21765
imp 21766 95
imp 21763 21767
= 11 986
imp 21769 95
all 21770
imp 21771 95
imp 995 21772
all 21773
= 11 2950
imp 21775 95
all 21776
imp 21777 95
imp 20764 21778
all 21779
all 21780
spec 895 435 2198
spec 21781 334 21782
spec 21774 20 21783
spec 21768 0 21784
mp 20176 21785 2198
mp 21716 21748 21786
mp 21744 21787 2198
mp 724 21740 21788
imp 20271 21626
imp 18483 21790
all 21791
all 21792
imp 21793 95
all 21794
imp 21795 95
spec 21794 0 2198
= 8 334
imp 21798 95
= 236 441
imp 21800 95
all 21801
imp 21802 95
= 435 20902
imp 21804 95
all 21805
imp 21806 95
imp 21807 95
imp 20901 21808
imp 21809 95
= 133 20902
imp 21811 95
all 21812
imp 21813 95
imp 21814 95
imp 20901 21815
imp 21816 95
imp 21810 21817
imp 21803 21818
= 334 20241
imp 21820 95
all 21821
imp 21822 95
imp 21823 95
imp 20239 21824
imp 21825 95
imp 21664 21826
imp 18518 21827
all 21828
spec 21829 8 2198
spec 21819 0 21830
mp 947 21831 2198
* 235 2950
s 21833
= 10 21834
imp 21835 95
all 21836
imp 21837 95
* 0 21834
+ 21839 8
= 19931 21840
imp 21841 95
all 21842
imp 21843 95
imp 21844 95
imp 21838 21845
imp 21846 95
imp 21847 21810
imp 21803 21848
imp 20295 21664
imp 18518 21850
all 21851
spec 21852 8 2198
spec 21849 0 21853
mp 947 21854 2198
mp 20248 21855 2198
mp 21358 21832 21856
intro 21857
= 28 435
imp 21859 95
all 21860
imp 21861 95
spec 20394 334 20395
spec 20401 334 20402
mp 440 21864 2198
mp 21862 21863 21865
mp 21799 21866 2198
mp 947 21858 21867
mp 21249 2198 21868
intro 21869
* 9 497
s 21871
= 175 21872
imp 21873 95
all 21874
imp 21875 95
* 0 21872
+ 21877 20
= 133 21878
imp 21879 95
all 21880
imp 21881 95
imp 21882 95
imp 21876 21883
imp 21884 95
subst 19197 8 334 2198 19199
* 436 986
s 21887
= 10 21888
imp 21889 95
all 21890
imp 21891 95
* 0 21888
+ 21893 8
= 2950 21894
imp 21895 95
all 21896
imp 21897 95
imp 21898 95
imp 21892 21899
imp 21900 95
* 2922 497
s 21902
= 10 21903
imp 21904 95
all 21905
imp 21906 95
* 0 21903
+ 21908 8
= 133 21909
imp 21910 95
all 21911
imp 21912 95
imp 21913 95
imp 21907 21914
imp 21915 95
= 258 21888
imp 21917 95
all 21918
imp 21919 95
+ 21893 133
= 2950 21921
imp 21922 95
all 21923
imp 21924 95
imp 21925 95
imp 21920 21926
imp 21927 95
* 2922 2950
s 21929
= 17997 21930
imp 21931 95
all 21932
imp 21933 95
* 0 21930
+ 21935 334
= 19931 21936
imp 21937 95
all 21938
imp 21939 95
imp 21940 95
imp 21934 21941
imp 21942 95
= 10 21930
imp 21944 95
all 21945
imp 21946 95
+ 21935 8
= 19931 21948
imp 21949 95
all 21950
imp 21951 95
imp 21952 95
imp 21947 21953
imp 21954 95
imp 21955 18928
imp 21943 21956
* 2958 19931
s 21958
= 175 21959
imp 21960 95
all 21961
imp 21962 95
* 0 21959
+ 21964 20
= 20228 21965
imp 21966 95
all 21967
imp 21968 95
imp 21969 95
imp 21963 21970
imp 21971 95
= 10 21959
imp 21973 95
all 21974
imp 21975 95
+ 21964 8
= 20228 21977
imp 21978 95
all 21979
imp 21980 95
imp 21981 95
imp 21976 21982
imp 21983 95
imp 21984 110
imp 21972 21985
all 21986
* 235 20228
s 21988
= 175 21989
imp 21990 95
all 21991
imp 21992 95
* 0 21989
+ 21994 20
= 20326 21995
imp 21996 95
all 21997
imp 21998 95
imp 21999 95
imp 21993 22000
imp 22001 95
= 10 21989
imp 22003 95
all 22004
imp 22005 95
+ 21994 8
= 20326 22007
imp 22008 95
all 22009
imp 22010 95
imp 22011 95
imp 22006 22012
imp 22013 95
imp 22014 110
imp 22002 22015
all 22016
all 22017
= 20347 392
imp 22019 95
all 22020
imp 22021 95
imp 22022 95
imp 390 22023
imp 22024 95
= 20347 404
imp 22026 95
all 22027
imp 22028 95
imp 22029 95
imp 403 22030
imp 22031 95
imp 22032 110
imp 22025 22033
all 22034
all 22035
all 22036
spec 417 986 2198
spec 22037 497 22038
spec 22018 334 22039
spec 21987 118 22040
spec 21957 0 22041
mp 21928 22042 2198
mp 21901 22043 2198
subst 21916 118 0 22044 2198
intro 22045
* 9 2950
s 22047
= 175 22048
imp 22049 95
all 22050
imp 22051 95
* 0 22048
+ 22053 20
= 19931 22054
imp 22055 95
all 22056
imp 22057 95
imp 22058 95
imp 22052 22059
imp 22060 95
= 0 435
refl 334
law 22063
subst 22062 334 8 21886 22064
subst 22061 8 334 22065 2198
mp 21901 22046 22066
subst 21885 334 8 21886 22067
mp 21249 2198 22068
intro 22069
mp 21799 21870 22070
intro 22071
dne 22072
intro 22073
intro 22074
gen 22075
gen 22076
mp 21563 21797 22077
intro 22078
intro 22079
mp 21585 2198 2198
intro 22081
intro 22082
mp 21587 2198 22083
intro 22084
dne 22085
mp 21585 22080 22086
intro 22087
mp 21581 2198 2198
intro 22089
intro 22090
mp 21587 2198 22091
intro 22092
dne 22093
mp 21581 22088 22094
intro 22095
mp 21588 22096 2198
mp 21796 2198 22097
intro 22098
gen 22099
mp 21590 21789 22100
intro 22101
dne 22102
mp 21566 2198 22103
intro 22104
gen 22105
mp 21542 21559 22106
intro 22107
dne 22108
mp 21540 2198 22109
intro 22110
gen 22111
mp 21484 21529 22112
intro 22113
dne 22114
intro 22115
= 28 174
imp 22117 95
all 22118
imp 22119 95
imp 192 114
imp 22120 22121
spec 130 199 21731
spec 22122 20 22123
spec 108 0 2198
mp 108 22124 22125
mp 779 22126 2198
mp 679 22116 22127
intro 22128
intro 22129
gen 22130
mp 21504 21528 22131
mp 21487 21491 22132
intro 22133
intro 22134
intro 22135
gen 22136
gen 22137
gen 22138
gen 22139
mp 929 21474 22140
intro 22141
mp 319 2198 2198
intro 22143
intro 22144
mp 321 2198 22145
intro 22146
dne 22147
+ 8 314
= 22149 133
spec 21726 314 2198
* 8 386
+ 20 22152
= 22153 0
= 0 334
refl 133
law 22156
subst 22155 133 315 2198 22157
spec 16015 314 16016
subst 22154 315 133 22158 22159
mp 22150 22151 22160
intro 22161
mp 21728 2198 22162
intro 22163
gen 22164
mp 318 22148 22165
intro 22166
dne 22167
intro 22168
gen 22169
gen 22170
gen 22171
gen 22172
mp 896 22142 22173
intro 22174
= 10 133
imp 22176 95
all 22177
imp 22178 95
* 9 334
s 22180
* 22181 0
* 21568 20
s 22183
= 22182 22184
imp 22185 95
all 22186
imp 22187 95
imp 22179 22188
all 22189
imp 22190 95
all 22191
imp 210 728
imp 644 22193
all 22194
* 9 435
s 22196
* 22197 0
* 20163 20
s 22199
= 22198 22200
imp 22201 95
all 22202
imp 22203 95
imp 779 22204
all 22205
imp 22206 95
all 22207
imp 22208 95
imp 22195 22209
imp 720 22210
spec 796 20 2198
spec 22211 8 22212
mp 834 22213 2198
mp 841 22214 2198
= 236 21568
imp 22216 95
all 22217
imp 22218 95
+ 21573 118
= 8 22220
imp 22221 95
all 22222
imp 22223 95
imp 22224 95
imp 22219 22225
imp 22226 95
imp 962 21249
imp 947 22228
all 22229
all 22230
imp 22231 95
imp 22227 22232
imp 22233 95
imp 22234 95
all 22235
imp 22236 95
* 386 8
s 22238
* 385 334
+ 22240 20
* 22239 22241
+ 334 22242
= 22243 392
imp 22244 95
all 22245
imp 22246 95
imp 22247 95
imp 390 22248
imp 22249 95
* 21599 118
s 22251
* 21598 441
+ 22253 133
* 22252 22254
+ 441 22255
= 22256 860
imp 22257 95
all 22258
imp 22259 95
imp 22260 95
imp 858 22261
imp 22262 95
imp 867 22263
imp 852 22264
all 22265
all 22266
imp 22267 95
imp 22250 22268
imp 22269 95
s 305
* 299 133
+ 22272 8
* 22271 22273
+ 133 22274
spec 22235 22275 2198
= 28 385
imp 22277 95
all 22278
imp 22279 95
imp 127 20400
spec 181 8 2198
spec 22281 299 22282
= 134 385
imp 22284 95
all 22285
imp 22286 95
= 28 133
imp 22288 95
all 22289
imp 22290 95
= 119 334
imp 22292 95
all 22293
imp 22294 95
imp 18830 127
imp 22295 22296
= 134 20
imp 22298 95
all 22299
imp 22300 95
imp 114 900
imp 22301 22302
all 22303
spec 131 8 2198
spec 22304 118 22305
spec 22297 299 22306
mp 22291 22307 2198
+ 17445 0
= 22309 385
imp 22310 95
all 22311
imp 22312 95
= 134 17445
imp 22314 95
all 22315
imp 22316 95
* 57 334
= 17329 22318
imp 22319 95
all 22320
imp 22321 95
+ 22318 0
= 22323 8
imp 22324 95
all 22325
imp 22326 95
imp 22327 18830
imp 22322 22328
spec 18900 17443 18901
spec 22329 299 22330
= 118 17443
spec 18929 17443 18930
= 0 17445
refl 17443
law 22335
subst 22334 17443 118 17451 22336
mp 22332 22333 22337
mp 22317 22331 22338
= 275 235
imp 22340 95
all 22341
imp 22342 95
= 275 257
imp 22344 95
all 22345
imp 22346 95
= 22323 340
imp 22348 95
all 22349
imp 22350 95
imp 18830 22351
imp 22347 22352
= 275 335
imp 22354 95
all 22355
imp 22356 95
+ 16035 0
= 22358 517
imp 22359 95
all 22360
imp 22361 95
imp 114 22362
imp 22357 22363
all 22364
= 22358 154
imp 22366 95
all 22367
imp 22368 95
imp 114 22369
imp 834 22370
all 22371
all 22372
spec 163 57 2198
spec 22373 174 22374
spec 22365 118 22375
spec 22353 118 22376
spec 279 20 2198
mp 22343 22377 22378
mp 18967 22379 19011
mp 22313 22339 22380
mp 22287 22308 22381
mp 22280 22283 22382
mp 390 2198 22383
* 0 22273
+ 22385 133
* 22386 300
+ 22387 8
= 22275 22388
spec 22245 22386 2198
s 811
* 22391 22241
+ 334 22392
* 0 22241
+ 22394 334
* 22395 386
+ 22396 20
= 22393 22397
* 21568 0
s 22399
* 21567 435
+ 22401 8
* 22400 22402
+ 435 22403
* 0 22402
+ 22405 435
* 22406 21568
+ 22407 8
= 22404 22408
all 22409
* 21599 0
s 22411
* 21598 20
+ 22413 8
* 22412 22414
+ 20 22415
* 0 22414
+ 22417 20
* 22418 21599
+ 22419 8
= 22416 22420
all 22421
all 22422
spec 809 299 2198
spec 22423 133 22424
spec 22410 8 22425
spec 22398 0 22426
mp 22389 22390 22427
intro 22428
mp 22247 22384 22429
intro 22430
mp 22250 2198 22431
* 854 0
= 22433 22255
imp 22434 95
all 22435
imp 22436 95
* 20739 0
= 22438 8
imp 22439 95
all 22440
imp 22441 95
+ 497 8
= 22443 20776
imp 22444 95
all 22445
imp 22446 95
imp 22447 95
imp 20775 22448
imp 22449 95
imp 22442 22450
imp 20783 22451
+ 22401 118
* 22184 22453
= 175 20785
imp 22455 95
all 22456
imp 22457 95
+ 20790 20
= 986 22459
imp 22460 95
all 22461
imp 22462 95
imp 22463 95
imp 22458 22464
imp 22465 95
* 20785 0
= 22467 8
imp 22468 95
all 22469
imp 22470 95
+ 986 8
= 22472 22459
imp 22473 95
all 22474
imp 22475 95
imp 22476 95
imp 22458 22477
imp 22478 95
imp 22471 22479
imp 22466 22480
all 22481
= 175 21366
imp 22483 95
all 22484
imp 22485 95
+ 21371 20
= 2950 22487
imp 22488 95
all 22489
imp 22490 95
imp 22491 95
imp 22486 22492
imp 22493 95
* 21366 0
= 22495 8
imp 22496 95
all 22497
imp 22498 95
+ 2950 8
= 22500 22487
imp 22501 95
all 22502
imp 22503 95
imp 22504 95
imp 22486 22505
imp 22506 95
imp 22499 22507
imp 22494 22508
all 22509
all 22510
= 19931 392
imp 22512 95
all 22513
imp 22514 95
imp 22515 95
imp 390 22516
imp 22517 95
+ 19931 8
= 22519 392
imp 22520 95
all 22521
imp 22522 95
imp 22523 95
imp 390 22524
imp 22525 95
imp 815 22526
imp 22518 22527
all 22528
all 22529
all 22530
spec 829 435 2198
spec 22531 334 22532
spec 22511 8 22533
spec 22482 0 22534
spec 22452 22454 22535
mp 867 22536 2198
= 22433 22252
imp 22538 95
all 22539
imp 22540 95
* 436 441
s 22542
* 22543 133
s 22544
= 22438 22545
imp 22546 95
all 22547
imp 22548 95
* 22545 8
= 22438 22550
imp 22551 95
all 22552
imp 22553 95
imp 22549 22554
= 22467 20
imp 22556 95
all 22557
imp 22558 95
= 22467 75
imp 22560 95
all 22561
imp 22562 95
imp 22559 22563
all 22564
spec 664 22181 2198
spec 22565 22184 22566
spec 22555 22453 22567
= 10 435
imp 22569 95
all 22570
imp 22571 95
* 9 441
s 22573
* 22574 0
= 22575 22545
imp 22576 95
all 22577
imp 22578 95
imp 22572 22579
spec 22580 8 2198
mp 852 22581 2198
mp 22541 22568 22582
mp 22437 22537 22583
intro 22584
intro 22585
gen 22586
gen 22587
mp 22267 22432 22588
intro 22589
mp 22270 22276 22590
intro 22591
mp 22237 2198 22592
intro 22593
gen 22594
mp 22192 22215 22595
intro 22596
dne 22597
intro 22598
intro 22599
intro 22600
gen 22601
gen 22602
gen 22603
gen 22604
mp 891 22175 22605
intro 22606
mp 390 2198 2198
intro 22608
intro 22609
mp 398 2198 22610
intro 22611
dne 22612
mp 390 2198 22613
mp 396 2198 2198
intro 22615
intro 22616
mp 398 2198 22617
intro 22618
dne 22619
+ 435 20
= 22621 22220
imp 22622 95
all 22623
imp 22624 95
= 22399 20
imp 22626 95
all 22627
+ 441 118
+ 21604 133
= 22629 22630
imp 22631 95
all 22632
imp 22633 95
* 11 21568
+ 22635 118
= 22621 22636
spec 22632 11 2198
* 21 21599
+ 22639 133
= 17584 22640
* 8 21568
+ 22642 118
= 0 441
refl 435
law 22645
subst 22644 435 22643 2198 22646
* 20 21599
+ 22648 133
+ 22649 0
= 22650 22640
* 21599 8
= 0 22652
refl 22399
law 22654
subst 22653 22399 20 2198 22655
subst 19426 20 22399 22656 19428
+ 22649 22652
= 22658 0
* 133 334
* 0 22660
* 8 22660
+ 1067 118
+ 22662 22663
+ 8 22664
+ 18617 22665
+ 22661 22666
+ 0 22667
= 0 22640
= 22640 0
+ 22662 1067
+ 8 22671
+ 18617 22672
+ 22661 22673
+ 0 22674
+ 22675 118
* 334 435
* 8 22677
* 20 22677
* 20 435
+ 22679 22680
+ 20 22681
+ 560 22682
+ 22678 22683
+ 8 22684
+ 22685 133
= 22686 0
+ 22674 118
+ 0 22688
+ 22684 133
+ 8 22690
= 22691 11
= 22690 0
+ 22673 118
+ 22661 22694
+ 22683 133
+ 22678 22696
+ 22678 0
= 22697 22698
= 22696 0
+ 22672 118
+ 18617 22701
+ 22682 133
+ 560 22703
+ 560 0
= 22704 22705
= 22703 0
+ 22671 118
+ 8 22708
+ 22681 133
+ 20 22710
= 22711 28
+ 22681 0
+ 22680 0
+ 22679 22714
= 22713 22715
* 435 441
* 118 22717
+ 22718 8
+ 22719 0
+ 22718 11
= 22720 22721
all 22722
spec 26 22662 2198
spec 22723 1067 22724
spec 22716 118 22725
refl 22709
law 22727
subst 22712 22708 22664 22726 22728
+ 22682 0
+ 20 22713
= 22730 22731
spec 16025 22671 16026
spec 22732 118 22733
subst 22707 22709 22665 22729 22734
refl 22702
law 22736
subst 22706 22701 22665 22735 22737
+ 22683 0
+ 560 22730
= 22739 22740
* 20 441
+ 22742 8
+ 22743 0
+ 22742 11
= 22744 22745
all 22746
spec 26 18617 2198
spec 22747 22672 22748
spec 22741 118 22749
subst 22700 22702 22666 22738 22750
refl 22695
law 22752
subst 22699 22694 22666 22751 22753
+ 22684 0
+ 22678 22739
= 22755 22756
* 20 22717
+ 22758 8
+ 22759 0
+ 22758 11
= 22760 22761
all 22762
spec 26 22661 2198
spec 22763 22673 22764
spec 22757 118 22765
subst 22693 22695 22667 22754 22766
refl 22689
law 22768
subst 22692 22688 22667 22767 22769
+ 22685 0
+ 8 22755
= 22771 22772
spec 25 22674 3797
spec 22773 118 22774
subst 22687 22689 22668 22770 22775
= 22640 17351
= 22639 0
+ 22660 334
+ 57 22779
* 16 22780
+ 22677 435
+ 57 22782
* 17252 22783
= 22784 0
+ 22661 18617
+ 0 22786
+ 22787 22672
+ 22678 560
+ 8 22789
+ 22790 22682
= 22791 0
+ 22786 22672
+ 0 22793
+ 22789 22682
+ 8 22795
= 22796 11
+ 22789 0
+ 22678 22705
= 22798 22799
spec 22763 18617 22764
spec 22800 22672 22801
refl 22794
law 22803
subst 22797 22793 22674 22802 22804
+ 22790 0
+ 8 22798
= 22806 22807
spec 25 22786 3797
spec 22808 22672 22809
subst 22792 22794 22675 22805 22810
* 0 22780
* 8 22780
+ 22812 22813
* 8 22783
* 20 22783
+ 22815 22816
= 22817 0
+ 22787 22813
+ 22790 22816
= 22820 22806
= 22816 0
* 8 22779
+ 3820 22823
* 20 22782
+ 19237 22825
= 22826 0
+ 8 22823
+ 20 22825
= 22829 28
+ 22677 0
* 20 22831
+ 22679 76
= 22832 22833
all 15997
spec 80 8 2198
spec 22835 22660 22836
spec 22834 334 22837
refl 22828
law 22839
subst 22830 22823 22671 22838 22840
+ 0 22825
= 22826 22842
spec 59 8 2198
refl 22824
law 22845
subst 22843 3820 8 22844 22846
subst 22827 22828 22672 22841 22847
* 20 275
+ 19237 76
= 22849 22850
spec 22835 57 22836
spec 22851 22779 22852
subst 22822 22824 22672 22848 22853
refl 22819
law 22855
subst 22821 22813 22672 22854 22856
+ 0 22816
= 22817 22858
= 22815 0
* 0 22779
+ 58 22861
* 8 22782
+ 3820 22863
= 22864 0
+ 0 22861
+ 8 22863
= 22867 11
* 8 22831
+ 22678 65
= 22869 22870
spec 79 22660 3847
spec 22871 334 22872
refl 22866
law 22874
subst 22868 22861 22786 22873 22875
+ 0 22863
= 22864 22877
refl 22862
law 22879
subst 22878 58 0 3834 22880
subst 22865 22866 22787 22876 22881
spec 3846 22779 3848
subst 22860 22862 22787 22882 22883
refl 22814
law 22885
subst 22859 22812 22787 22884 22886
subst 22818 22819 22788 22857 22887
* 17252 0
+ 65 76
= 22889 22890
spec 85 8 3874
spec 22891 22780 22892
subst 22785 22814 22788 22888 22893
subst 22785 22788 22675 22811 22894
* 16 21568
* 17252 21599
= 22897 22889
= 21599 0
+ 22779 57
+ 22782 57
= 22901 0
+ 57 334
+ 22660 22903
+ 22677 275
+ 57 22831
= 22905 22906
+ 22717 11
+ 22717 0
+ 8 22909
= 22908 22910
all 22911
spec 37 22660 2198
spec 22912 57 22913
spec 22907 334 22914
+ 334 57
+ 22660 22916
+ 435 57
+ 22677 22918
= 22919 22831
+ 0 435
= 18889 22921
spec 18 334 2198
spec 22922 57 22923
refl 22917
law 22925
subst 22920 22916 22903 22924 22926
+ 22782 0
+ 22677 18889
= 22928 22929
+ 22717 8
+ 22931 0
= 22932 22908
all 22933
spec 26 22660 2198
spec 22934 334 22935
spec 22930 57 22936
subst 22902 22917 22904 22927 22937
subst 22902 22904 22780 22915 22938
s 22779
= 0 22901
+ 22779 1
s 22942
+ 22782 1
s 22944
= 22945 199
add0 22779
law 22947
refl 22943
law 22949
subst 22946 22942 22779 22948 22950
addS 22779 1
law 22952
subst 22902 22943 22940 22951 22953
refl 22900
law 22955
subst 22941 22900 22940 22954 22956
= 21599 199
= 21598 0
* 17932 334
* 22903 435
= 22961 0
+ 334 22660
spec 22922 22660 22923
+ 22318 22660
* 57 435
+ 22966 22677
+ 0 22677
= 22967 22968
spec 62 334 2198
refl 22965
law 22971
subst 22969 22318 334 22970 22972
* 22903 0
+ 61 18722
= 22974 22975
spec 3944 133 3945
spec 22976 334 22977
subst 22962 22965 22963 22973 22978
subst 22962 22963 22779 22964 22979
* 0 435
= 21598 22981
= 335 0
+ 0 334
= 17329 22984
spec 18 133 2198
spec 22985 57 22986
= 0 22916
= 22916 0
+ 334 1
s 22990
= 22991 199
add0 133
law 22993
refl 17966
law 22995
subst 22992 17965 133 22994 22996
addS 133 1
law 22998
subst 22989 17966 257 22997 22999
refl 17960
law 23001
subst 22988 17960 257 23000 23002
subst 22983 17960 17932 22987 23003
refl 21567
law 23005
subst 22982 257 17932 23004 23006
subst 22959 22960 22779 22980 23007
refl 21568
law 23009
subst 22958 21567 22779 23008 23010
subst 22899 22940 22900 22957 23011
subst 22899 22900 22780 22939 23012
refl 22896
law 23014
subst 22898 21568 22780 23013 23015
= 22639 21604
refl 22635
law 23018
subst 23017 11 16 16017 23019
subst 22778 22896 22781 23016 23020
subst 22778 22781 22675 22895 23021
refl 22636
law 23023
subst 22777 22635 22675 23022 23024
subst 22670 22676 22668 22776 23025
subst 22669 22636 22668 23026 23024
+ 22665 22787
+ 22680 133
+ 22679 23029
+ 20 23030
+ 23031 22790
= 23032 0
+ 18617 22664
+ 22661 23034
+ 0 23035
+ 8 23036
+ 560 23030
+ 22678 23038
+ 8 23039
+ 20 23040
= 23041 0
+ 8 23035
+ 0 23043
+ 20 23039
+ 8 23045
= 23046 11
= 23045 0
+ 8 23034
+ 22661 23049
+ 20 23038
+ 22678 23051
= 23052 22698
+ 20 22705
+ 560 28
= 23054 23055
spec 16009 18617 16010
spec 23056 22664 23057
refl 23050
law 23059
subst 23053 23049 22666 23058 23060
+ 20 22698
+ 22678 28
= 23062 23063
spec 16009 22661 16010
spec 23064 23034 23065
subst 23048 23050 22667 23061 23066
refl 23044
law 23068
subst 23047 23043 22667 23067 23069
spec 35 23035 16011
subst 23042 23044 22668 23070 23071
+ 22664 22787
+ 8 23073
+ 23030 22790
+ 20 23075
= 23076 28
= 23075 0
+ 18617 22663
+ 22661 23079
+ 0 23080
+ 22662 23081
+ 560 23029
+ 22678 23083
+ 8 23084
+ 22679 23085
= 23086 0
+ 22662 23080
+ 0 23088
+ 22679 23084
+ 8 23090
= 23091 11
= 23090 0
+ 22662 23079
+ 22661 23094
+ 22679 23083
+ 22678 23096
= 23097 22698
+ 22679 22705
+ 22679 0
+ 560 23100
= 23099 23101
+ 22718 0
+ 8 23103
= 22721 23104
all 23105
spec 37 22662 2198
spec 23106 18617 23107
spec 23102 22663 23108
refl 23095
law 23110
subst 23098 23094 23034 23109 23111
+ 22679 22698
+ 22678 23100
= 23113 23114
spec 23106 22661 23107
spec 23115 23079 23116
subst 23093 23095 23035 23112 23117
refl 23089
law 23119
subst 23092 23088 23035 23118 23120
+ 22679 11
+ 8 23100
= 23122 23123
spec 23106 0 23107
spec 23124 23080 23125
subst 23087 23089 23036 23121 23126
+ 22663 22787
+ 22662 23128
+ 23029 22790
+ 22679 23130
= 23131 23100
= 23130 0
+ 18617 118
+ 22661 23134
+ 0 23135
+ 1067 23136
+ 560 133
+ 22678 23138
+ 8 23139
+ 22680 23140
= 23141 0
+ 1067 23135
+ 0 23143
+ 22680 23139
+ 8 23145
= 23146 11
= 23145 0
+ 1067 23134
+ 22661 23149
+ 22680 23138
+ 22678 23151
= 23152 22698
+ 22680 22705
+ 560 22714
= 23154 23155
* 118 441
+ 23157 11
+ 23157 0
+ 8 23159
= 23158 23160
all 23161
spec 37 1067 2198
spec 23162 18617 23163
spec 23156 118 23164
refl 23150
law 23166
subst 23153 23149 23079 23165 23167
+ 22680 22698
+ 22678 22714
= 23169 23170
spec 23162 22661 23163
spec 23171 23134 23172
subst 23148 23150 23080 23168 23173
refl 23144
law 23175
subst 23147 23143 23080 23174 23176
+ 22680 11
+ 8 22714
= 23178 23179
spec 23162 0 23163
spec 23180 23135 23181
subst 23142 23144 23081 23177 23182
+ 118 22787
+ 1067 23184
+ 133 22790
+ 22680 23186
= 23187 22714
= 23186 0
+ 118 22786
+ 0 23190
+ 133 22789
+ 8 23192
= 23193 11
= 23192 0
+ 118 18617
+ 22661 23196
+ 133 560
+ 22678 23198
= 23199 22698
spec 17352 18617 17353
refl 23197
law 23202
subst 23200 23196 23134 23201 23203
+ 133 22698
+ 22678 134
= 23205 23206
spec 17332 22661 17333
spec 23207 18617 23208
subst 23195 23197 23135 23204 23209
refl 23191
law 23211
subst 23194 23190 23135 23210 23212
spec 17272 22786 17339
subst 23189 23191 23136 23213 23214
refl 23185
law 23216
subst 23188 23184 23136 23215 23217
+ 23029 0
+ 22680 134
= 23219 23220
+ 23157 8
+ 23222 0
= 23223 23158
all 23224
spec 26 1067 2198
spec 23225 118 23226
spec 23221 22787 23227
subst 23133 23185 23137 23218 23228
subst 23133 23137 23081 23183 23229
refl 23129
law 23231
subst 23132 23128 23081 23230 23232
+ 23030 0
+ 22679 23219
= 23234 23235
spec 22723 22663 22724
spec 23236 22787 23237
subst 23078 23129 23082 23233 23238
subst 23078 23082 23036 23127 23239
refl 23074
law 23241
subst 23077 23073 23036 23240 23242
+ 23031 0
+ 20 23234
= 23244 23245
spec 16025 22664 16026
spec 23246 22787 23247
subst 23033 23074 23037 23243 23248
subst 23033 23037 22668 23072 23249
+ 22665 22399
+ 23031 22652
= 23252 23244
= 22652 0
* 22780 0
* 22783 8
= 23256 0
* 22779 0
+ 61 23258
* 22782 8
+ 420 23260
= 23261 0
+ 0 23258
+ 8 23260
= 23264 11
= 23260 0
* 22660 0
+ 23267 18722
* 22677 8
+ 23269 18984
= 23270 0
+ 22661 18722
+ 22678 18984
= 23273 22698
* 435 0
= 23275 22981
spec 72 334 2198
spec 23276 0 23277
refl 23272
law 23279
subst 23274 18722 18617 23278 23280
+ 0 18984
= 23270 23282
= 23269 0
* 133 18617
* 334 560
= 23286 0
* 17657 334
* 1067 0
* 8 18722
= 23289 23290
spec 91 133 18083
spec 23291 334 23292
* 15978 334
* 3562 435
= 23295 22981
= 18722 18617
spec 72 133 2198
spec 23297 0 23298
refl 23294
law 23300
subst 23296 15978 17657 23299 23301
= 0 23295
* 18984 0
* 435 65
= 23304 23305
all 23306
spec 92 133 2198
spec 23307 0 23308
spec 18212 334 23309
subst 23303 23294 23285 23310 23301
subst 23287 23294 23288 23302 23311
subst 23287 23288 22661 23293 23312
* 133 18722
* 334 18984
= 23315 18722
refl 23314
law 23317
subst 23316 18722 18617 23278 23318
* 22677 0
* 334 23275
= 23320 23321
spec 23307 334 23308
spec 23322 0 23323
subst 23284 23314 23285 23319 23324
subst 23284 23285 22661 23313 23325
refl 23268
law 23327
subst 23283 23267 22661 23326 23328
subst 23271 23272 22786 23281 23329
* 22782 0
+ 23320 23275
= 23331 23332
* 22931 0
* 22717 0
+ 23335 65
= 23334 23336
all 23337
spec 86 22660 2198
spec 23338 334 23339
spec 23333 0 23340
subst 23266 23268 22786 23330 23341
refl 23263
law 23343
subst 23265 23258 22786 23342 23344
+ 0 23260
= 23261 23346
refl 23259
law 23348
subst 23347 61 0 3930 23349
subst 23262 23263 22787 23345 23350
* 22783 0
+ 61 23331
= 23352 23353
spec 3944 22779 3945
spec 23354 0 23355
subst 23257 23259 22787 23351 23356
= 22652 70
subst 23358 21568 22780 23013 22655
subst 23254 23255 22787 23357 23359
refl 23251
law 23361
subst 23253 22399 22787 23360 23362
+ 0 22652
= 22658 23364
= 22649 0
= 22649 17351
= 22648 0
= 22648 76
refl 22642
law 23370
subst 23369 21568 22780 23013 23371
subst 23368 22813 22672 22854 23372
refl 22643
law 23374
subst 23367 22642 22672 23373 23375
subst 23366 22701 22665 22735 23376
+ 22643 22399
refl 23378
law 23379
subst 23365 22643 22665 23377 23380
subst 22659 23251 23028 23363 23381
subst 22659 23028 22668 23250 23382
subst 22659 22668 22636 23027 23383
subst 22651 22399 20 22657 23384
subst 22641 22643 435 22647 23385
mp 22637 22638 23386
intro 23387
mp 22634 2198 23388
intro 23389
gen 23390
mp 22628 2198 23391
intro 23392
dne 23393
mp 22625 2198 23394
intro 23395
gen 23396
mp 395 22620 23397
intro 23398
dne 23399
mp 820 22614 23400
intro 23401
intro 23402
intro 23403
gen 23404
gen 23405
gen 23406
gen 23407
gen 23408
mp 830 22607 23409
intro 23410
+ 18248 20
* 930 23412
+ 118 23413
= 23414 0
* 0 15845
* 20 2432
* 0 23417
+ 20 15843
+ 8 23419
+ 23418 23420
+ 18066 23421
+ 23416 23422
+ 70 23423
* 8 23412
+ 23425 118
* 23426 257
+ 23427 20
= 0 23428
= 23428 0
+ 23418 23419
+ 18066 23431
+ 23416 23432
+ 70 23433
+ 23434 8
* 8 17784
* 118 2393
* 8 23437
+ 118 15855
+ 23438 23439
+ 18069 23440
+ 23436 23441
+ 15835 23442
+ 23443 20
= 23444 0
+ 23433 8
+ 70 23446
+ 23442 20
+ 15835 23448
+ 15835 0
= 23449 23450
= 23448 0
+ 23432 8
+ 23416 23453
+ 23441 20
+ 23436 23455
+ 23436 0
= 23456 23457
= 23455 0
+ 23431 8
+ 18066 23460
+ 23440 20
+ 18069 23462
+ 18069 0
= 23463 23464
= 23462 0
+ 23419 8
+ 23418 23467
+ 23439 20
+ 23438 23469
+ 23438 0
= 23470 23471
= 23469 0
+ 8 15843
+ 20 23474
spec 17269 15843 17275
+ 15843 8
+ 20 23477
+ 15855 20
+ 118 23479
= 23480 119
+ 0 15855
= 15857 23482
spec 18 15843 2198
spec 23483 8 23484
refl 23478
law 23486
subst 23481 23477 23474 23485 23487
+ 23439 0
+ 118 15857
= 23489 23490
spec 17383 15843 17384
spec 23491 8 23492
subst 23473 23478 23475 23488 23493
subst 23473 23475 23420 23476 23494
refl 23468
law 23496
subst 23472 23467 23420 23495 23497
+ 23440 0
+ 23438 23489
= 23499 23500
* 133 2404
* 20 23502
+ 23503 8
+ 23504 0
+ 23503 11
= 23505 23506
all 23507
spec 26 23418 2198
spec 23508 23419 23509
spec 23501 8 23510
subst 23466 23468 23421 23498 23511
refl 23461
law 23513
subst 23465 23460 23421 23512 23514
+ 23441 0
+ 18069 23499
= 23516 23517
* 20 22660
+ 23519 8
+ 23520 0
+ 23519 11
= 23521 23522
all 23523
spec 26 18066 2198
spec 23524 23431 23525
spec 23518 8 23526
subst 23459 23461 23422 23515 23527
refl 23454
law 23529
subst 23458 23453 23422 23528 23530
+ 23442 0
+ 23436 23516
= 23532 23533
* 20 1036
+ 23535 8
+ 23536 0
+ 23535 11
= 23537 23538
all 23539
spec 26 23416 2198
spec 23540 23432 23541
spec 23534 8 23542
subst 23452 23454 23423 23531 23543
refl 23447
law 23545
subst 23451 23446 23423 23544 23546
+ 23443 0
+ 15835 23532
= 23548 23549
+ 23477 0
+ 15843 11
= 23551 23552
all 23553
spec 26 70 2198
spec 23554 23433 23555
spec 23550 8 23556
subst 23445 23447 23424 23547 23557
= 23428 45
= 23427 0
+ 18066 20
+ 70 23561
* 23562 17930
+ 18069 118
+ 15835 23564
* 23565 17932
= 23566 0
+ 70 23416
+ 23568 23432
+ 15835 23436
+ 23570 0
+ 15835 23457
= 23571 23572
spec 23554 23416 23555
spec 23573 23432 23574
* 70 17930
* 23561 17930
+ 23576 23577
* 15835 17932
* 23564 17932
+ 23579 23580
= 23581 0
+ 23568 23577
+ 23570 23580
= 23584 23571
= 23580 0
+ 18066 23418
+ 23587 23419
+ 18069 23438
+ 23589 0
+ 18069 23471
= 23590 23591
spec 23524 23418 23525
spec 23592 23419 23593
* 18066 17930
* 20 17930
+ 23595 23596
* 18069 17932
* 118 17932
+ 23598 23599
= 23600 0
+ 23587 23596
+ 23589 23599
= 23603 23590
= 23599 0
+ 19237 15843
+ 18700 15855
= 23607 23482
refl 23606
law 23609
subst 23608 19237 20 19409 23610
* 118 275
+ 18700 653
= 23612 23613
spec 15981 57 15982
spec 23614 118 23615
subst 23605 23606 23419 23611 23616
refl 23602
law 23618
subst 23604 23596 23419 23617 23619
+ 0 23599
= 23600 23621
= 23598 0
* 18066 57
* 18066 118
+ 23624 23625
* 18069 57
* 18069 133
+ 23627 23628
= 23629 0
+ 18066 23625
+ 18069 23628
= 23632 23464
= 23628 0
* 15843 118
* 0 23635
* 15855 133
* 8 23637
= 23638 65
spec 18226 118 18227
refl 23636
law 23641
subst 23639 23635 23417 23640 23642
* 18069 0
* 8 18224
= 23644 23645
spec 91 15843 18083
spec 23646 118 23647
subst 23634 23636 23418 23643 23648
refl 23631
law 23650
subst 23633 23625 23418 23649 23651
+ 0 23628
= 23629 23653
spec 59 18066 2198
refl 23626
law 23656
subst 23654 23624 18066 23655 23657
subst 23630 23631 23587 23652 23658
* 18069 275
+ 23627 23644
= 23660 23661
* 23519 11
* 23519 8
* 23519 0
+ 23664 23665
= 23663 23666
all 23667
spec 80 18066 2198
spec 23668 57 23669
spec 23662 118 23670
subst 23623 23626 23587 23659 23671
refl 23597
law 23673
subst 23622 23595 23587 23672 23674
subst 23601 23602 23588 23620 23675
* 23564 0
+ 23644 653
= 23677 23678
* 23520 0
+ 23665 65
= 23680 23681
all 23682
spec 86 18066 2198
spec 23683 20 23684
spec 23679 17930 23685
subst 23586 23597 23588 23676 23686
subst 23586 23588 23432 23594 23687
refl 23583
law 23689
subst 23585 23577 23432 23688 23690
+ 0 23580
= 23581 23692
= 23579 0
* 70 57
* 70 118
+ 23695 23696
* 15835 57
* 15835 133
+ 23698 23699
= 23700 0
+ 70 23696
+ 15835 23699
= 23703 23450
spec 18082 118 18084
refl 23702
law 23706
subst 23704 23696 23416 23705 23707
+ 0 23699
= 23700 23709
spec 59 70 2198
refl 23697
law 23712
subst 23710 23695 70 23711 23713
subst 23701 23702 23568 23708 23714
* 15835 275
+ 23698 18080
= 23716 23717
* 15843 11
* 15843 8
* 15843 0
+ 23720 23721
= 23719 23722
all 23723
spec 80 70 2198
spec 23724 57 23725
spec 23718 118 23726
subst 23694 23697 23568 23715 23727
refl 23578
law 23729
subst 23693 23576 23568 23728 23730
subst 23582 23583 23569 23691 23731
* 23565 0
+ 18080 23677
= 23733 23734
* 23477 0
+ 23721 65
= 23736 23737
all 23738
spec 86 70 2198
spec 23739 23561 23740
spec 23735 17930 23741
subst 23567 23578 23569 23732 23742
subst 23567 23569 23434 23575 23743
* 23562 235
* 23565 257
= 23746 23733
refl 23745
law 23748
subst 23747 235 17930 17979 23749
* 0 257
= 23427 23751
= 23426 0
+ 70 18066
+ 23754 20
+ 15835 18069
+ 23756 0
+ 15835 23464
= 23757 23758
spec 23554 18066 23555
spec 23759 20 23760
= 23426 17584
= 23425 0
* 0 23474
* 8 28
+ 15835 65
= 23765 23766
spec 79 8 3847
spec 23767 15843 23768
= 23425 65
= 23412 0
= 23412 45
refl 799
law 23773
subst 23772 709 15843 18251 23774
subst 23771 23477 23474 23485 23775
refl 802
law 23777
subst 23770 799 23474 23776 23778
subst 23763 23764 23754 23769 23779
refl 803
law 23781
subst 23762 802 23754 23780 23782
subst 23753 23755 23562 23761 23783
refl 804
law 23785
subst 23752 803 23562 23784 23786
subst 23560 23745 23563 23750 23787
subst 23560 23563 23434 23744 23788
refl 805
law 23790
subst 23559 804 23434 23789 23791
subst 23430 23435 23424 23558 23792
subst 23429 805 23424 23793 23791
+ 23418 23474
+ 18066 23795
+ 23416 23796
+ 70 23797
+ 20 23798
+ 20 15855
+ 23438 23800
+ 18069 23801
+ 23436 23802
+ 15835 23803
+ 118 23804
= 23805 0
+ 20 23797
+ 70 23807
+ 118 23803
+ 15835 23809
= 23810 23450
= 23809 0
+ 20 23796
+ 23416 23813
+ 118 23802
+ 23436 23815
= 23816 23457
= 23815 0
+ 20 23795
+ 18066 23819
+ 118 23801
+ 18069 23821
= 23822 23464
= 23821 0
+ 23418 23475
+ 118 23800
+ 23438 23826
= 23827 23471
refl 23825
law 23829
subst 23828 23475 23420 23476 23830
+ 118 23471
+ 23438 119
= 23832 23833
spec 17273 23418 17274
spec 23834 23474 23835
subst 23824 23825 23421 23831 23836
refl 23820
law 23838
subst 23823 23819 23421 23837 23839
+ 118 23464
+ 18069 119
= 23841 23842
spec 17273 18066 17274
spec 23843 23795 23844
subst 23818 23820 23422 23840 23845
refl 23814
law 23847
subst 23817 23813 23422 23846 23848
+ 118 23457
+ 23436 119
= 23850 23851
spec 17273 23416 17274
spec 23852 23796 23853
subst 23812 23814 23423 23849 23854
refl 23808
law 23856
subst 23811 23807 23423 23855 23857
+ 118 23450
+ 15835 119
= 23859 23860
spec 17273 70 17274
spec 23861 23797 23862
subst 23806 23808 23424 23858 23863
= 23414 119
= 23413 0
+ 0 544
+ 57 23867
* 23868 23474
+ 8 18133
+ 57 23870
* 23871 23800
= 23872 0
+ 23416 23587
+ 70 23874
+ 23474 23875
+ 23436 23589
+ 15835 23877
+ 23800 23878
= 23879 0
+ 23418 15843
+ 18066 23881
+ 23416 23882
+ 70 23883
+ 8 23884
+ 23438 15855
+ 18069 23886
+ 23436 23887
+ 15835 23888
+ 20 23889
= 23890 0
+ 8 23883
+ 70 23892
+ 20 23888
+ 15835 23894
= 23895 23450
= 23894 0
+ 8 23882
+ 23416 23898
+ 20 23887
+ 23436 23900
= 23901 23457
= 23900 0
+ 8 23881
+ 18066 23904
+ 20 23886
+ 18069 23906
= 23907 23464
+ 20 23471
+ 23438 28
= 23909 23910
spec 16009 23418 16010
spec 23911 15843 23912
refl 23905
law 23914
subst 23908 23904 23795 23913 23915
+ 20 23464
+ 18069 28
= 23917 23918
spec 16009 18066 16010
spec 23919 23881 23920
subst 23903 23905 23796 23916 23921
refl 23899
law 23923
subst 23902 23898 23796 23922 23924
+ 20 23457
+ 23436 28
= 23926 23927
spec 16009 23416 16010
spec 23928 23882 23929
subst 23897 23899 23797 23925 23930
refl 23893
law 23932
subst 23896 23892 23797 23931 23933
+ 20 23450
+ 15835 28
= 23935 23936
spec 16009 70 16010
spec 23937 23883 23938
subst 23891 23893 23798 23934 23939
+ 15843 23875
+ 8 23941
+ 15855 23878
+ 20 23943
= 23944 28
= 23943 0
+ 15843 23874
+ 70 23947
+ 15855 23877
+ 15835 23949
= 23950 23450
= 23949 0
+ 15843 23587
+ 23416 23953
+ 15855 23589
+ 23436 23955
= 23956 23457
= 23955 0
+ 15843 23418
+ 18066 23959
+ 15855 23438
+ 18069 23961
= 23962 23464
spec 23483 23418 23484
refl 23960
law 23965
subst 23963 23959 23881 23964 23966
+ 15855 23464
+ 18069 15857
= 23968 23969
+ 22660 11
+ 22660 0
+ 8 23972
= 23971 23973
all 23974
spec 37 15843 2198
spec 23975 18066 23976
spec 23970 23418 23977
subst 23958 23960 23882 23967 23978
refl 23954
law 23980
subst 23957 23953 23882 23979 23981
+ 15855 23457
+ 23436 15857
= 23983 23984
spec 23975 23416 23976
spec 23985 23587 23986
subst 23952 23954 23883 23982 23987
refl 23948
law 23989
subst 23951 23947 23883 23988 23990
+ 15855 23450
+ 15835 15857
= 23992 23993
spec 23975 70 23976
spec 23994 23874 23995
subst 23946 23948 23884 23991 23996
refl 23942
law 23998
subst 23945 23941 23884 23997 23999
+ 23800 0
+ 20 15857
= 24001 24002
spec 16025 15843 16026
spec 24003 23875 24004
subst 23880 23942 23885 24000 24005
subst 23880 23885 23798 23940 24006
* 57 23474
* 23867 23474
+ 24008 24009
* 57 23800
* 23870 23800
+ 24011 24012
= 24013 0
+ 23474 24009
+ 23800 24012
= 24016 24001
= 24012 0
+ 23416 23418
+ 23754 24019
+ 23436 23438
+ 23756 24021
= 24022 0
+ 18066 24019
+ 70 24024
+ 18069 24021
+ 15835 24026
= 24027 23450
+ 18069 23457
+ 23436 23464
= 24029 24030
+ 23519 0
+ 8 24032
= 23522 24033
all 24034
spec 37 18066 2198
spec 24035 23416 24036
spec 24031 23418 24037
refl 24025
law 24039
subst 24028 24024 23874 24038 24040
spec 23759 24019 23760
subst 24023 24025 23875 24041 24042
* 544 23474
+ 23764 24044
* 8 23800
* 18133 23800
+ 24046 24047
= 24048 0
+ 23754 24044
+ 23756 24047
= 24051 23757
= 24047 0
* 544 8
* 544 15843
+ 24054 24055
* 18133 20
* 18133 15855
+ 24057 24058
= 24059 0
+ 23416 24055
+ 23436 24058
= 24062 23457
= 24058 0
* 118 15843
* 0 24065
* 133 15855
* 8 24067
= 24068 65
= 24067 0
* 709 118
* 18248 133
= 24072 17657
refl 24071
law 24074
subst 24073 709 15843 18251 24075
= 0 24072
* 18248 0
* 133 653
= 24078 24079
spec 18213 20 18214
spec 24080 118 24081
subst 24077 24071 24065 24082 24075
subst 24070 24071 23635 24076 24083
subst 24070 23635 23417 23640 24084
refl 24066
law 24086
subst 24069 24065 23417 24085 24087
spec 18200 15843 18201
subst 24064 24066 23418 24088 24089
refl 24061
law 24091
subst 24063 24055 23418 24090 24092
+ 0 24058
= 24059 24094
= 24057 0
* 0 154
* 8 152
= 24098 65
refl 24097
law 24100
subst 24099 154 15845 17793 24101
spec 18200 8 18201
subst 24096 24097 23416 24102 24103
refl 24056
law 24105
subst 24095 24054 23416 24104 24106
subst 24060 24061 24019 24093 24107
* 18133 28
+ 24057 18198
= 24109 24110
* 18768 11
* 18768 8
* 18768 0
+ 24113 24114
= 24112 24115
all 24116
spec 80 544 2198
spec 24117 8 24118
spec 24111 15843 24119
subst 24053 24056 24019 24108 24120
refl 24050
law 24122
subst 24052 24044 24019 24121 24123
+ 0 24047
= 24048 24125
refl 24045
law 24127
subst 24126 23764 23754 23769 24128
subst 24049 24050 24020 24124 24129
* 23870 0
+ 65 18198
= 24131 24132
spec 85 544 3874
spec 24133 23474 24134
subst 24018 24045 24020 24130 24135
subst 24018 24020 23875 24043 24136
refl 24015
law 24138
subst 24017 24009 23875 24137 24139
+ 0 24012
= 24013 24141
= 24011 0
+ 420 15905
* 57 15855
+ 16035 24145
= 24146 0
+ 8 15905
+ 20 24145
= 24149 28
spec 62 15843 2198
refl 24148
law 24152
subst 24150 15905 15843 24151 24153
+ 0 24145
= 24146 24155
refl 24144
law 24157
subst 24156 420 8 16040 24158
subst 24147 24148 23474 24154 24159
* 57 28
+ 16035 61
= 24161 24162
spec 3983 8 3984
spec 24163 15843 24164
subst 24143 24144 23474 24160 24165
refl 24010
law 24167
subst 24142 24008 23474 24166 24168
subst 24014 24015 23876 24140 24169
* 23871 0
+ 61 24131
= 24171 24172
spec 3944 23867 3945
spec 24173 23474 24174
subst 23873 24010 23876 24170 24175
subst 23873 23876 23798 24007 24176
* 23868 799
* 23871 23412
= 24179 24171
refl 24178
law 24181
subst 24180 799 23474 23776 24182
* 0 23412
= 23413 24184
= 930 0
+ 23867 57
+ 23870 57
= 24188 0
+ 57 544
+ 0 24190
spec 17119 544 17121
+ 544 57
+ 0 24193
+ 18133 57
+ 8 24195
= 24196 11
+ 0 18133
= 18759 24198
spec 18 544 2198
spec 24199 57 24200
refl 24194
law 24202
subst 24197 24193 24190 24201 24203
+ 23870 0
+ 8 18759
= 24205 24206
spec 25 544 3797
spec 24207 57 24208
subst 24189 24194 24191 24204 24209
subst 24189 24191 23868 24192 24210
s 23867
= 0 24188
+ 23867 1
s 24214
+ 23870 1
s 24216
= 24217 199
add0 23867
law 24219
refl 24215
law 24221
subst 24218 24214 23867 24220 24222
addS 23867 1
law 24224
subst 24189 24215 24212 24223 24225
refl 24187
law 24227
subst 24213 24187 24212 24226 24228
= 930 199
= 340 0
* 17930 0
* 17932 8
= 24233 0
+ 61 653
+ 420 15977
= 24236 0
+ 0 653
+ 8 15977
= 24239 11
refl 24238
law 24241
subst 24240 653 544 18193 24242
+ 0 15977
= 24236 24244
refl 24235
law 24246
subst 24245 61 0 3930 24247
subst 24237 24238 23867 24243 24248
spec 17952 0 17953
subst 24234 24235 23867 24249 24250
= 340 70
refl 285
law 24253
subst 24252 235 17930 17979 24254
subst 24231 24232 23867 24251 24255
refl 798
law 24257
subst 24230 285 23867 24256 24258
subst 24186 24212 24187 24229 24259
subst 24186 24187 23868 24211 24260
refl 800
law 24262
subst 24185 798 23868 24261 24263
subst 23866 24178 23869 24183 24264
subst 23866 23869 23798 24177 24265
refl 801
law 24267
subst 23865 800 23798 24266 24268
subst 23415 23799 23424 23864 24269
subst 23415 23424 805 23794 24270
gen 24271
gen 24272
gen 24273
gen 24274
mp 810 23411 24275
intro 24276
imp 779 22188
all 24278
imp 24279 95
all 24280
imp 24281 95
imp 210 24282
all 24283
spec 24283 0 2198
mp 98 24285 19153
intro 24286
imp 284 22188
all 24288
imp 24289 95
all 24290
imp 24291 95
imp 225 24292
imp 24283 24293
all 24294
= 10 1
imp 24296 95
all 24297
imp 24298 95
imp 24299 788
all 24300
imp 24301 95
all 24302
imp 24303 95
imp 103 24304
ind 24283
* 9 118
s 24307
* 24308 0
* 300 1
s 24310
= 24309 24311
imp 24312 95
all 24313
imp 24314 95
imp 24299 24315
all 24316
spec 24302 1 2198
spec 187 0 2198
imp 103 192
imp 559 24320
imp 114 2618
imp 240 24322
all 24323
spec 131 199 2198
spec 24324 1 24325
spec 24321 0 24326
mp 24299 24327 2198
mp 103 24328 18463
mp 186 24319 24329
intro 24330
dne 24331
intro 24332
gen 24333
mp 24317 24318 24334
intro 24335
intro 24336
mp 24305 24306 24337
spec 22122 8 22123
mp 108 24339 22125
mp 225 24340 2198
mp 210 2198 24341
= 10 257
imp 24343 95
all 24344
imp 24345 95
* 21599 20
s 24347
= 22198 24348
imp 24349 95
all 24350
imp 24351 95
imp 24346 24352
all 24353
imp 24354 95
all 24355
imp 24356 95
* 740 8
= 24358 22400
imp 24359 95
all 24360
imp 24361 95
imp 24362 95
all 24363
* 854 8
= 24365 22412
imp 24366 95
all 24367
imp 24368 95
imp 24369 95
all 24370
imp 24371 95
imp 22179 24372
imp 18967 24373
imp 21597 24374
imp 3561 24375
imp 21187 21647
imp 644 24377
all 24378
* 949 8
s 22438
= 24380 24381
imp 24382 95
all 24383
imp 24384 95
imp 24385 95
all 24386
imp 24387 95
imp 225 24388
imp 21728 24389
imp 24379 24390
imp 21643 24391
all 24392
= 275 441
imp 24394 95
all 24395
imp 24396 95
= 65 497
imp 24398 95
all 24399
imp 24400 95
imp 724 24401
imp 644 24402
all 24403
* 981 8
* 20884 0
s 24406
= 24405 24407
imp 24408 95
all 24409
imp 24410 95
imp 24411 95
all 24412
imp 24413 95
imp 225 24414
imp 735 24415
imp 24404 24416
imp 24397 24417
all 24418
all 24419
spec 756 118 2198
spec 24420 20 24421
spec 24393 20 24422
spec 24376 8 24423
mp 720 24424 2198
mp 731 24425 2198
spec 98 20 2198
mp 19141 24426 24427
mp 1003 24428 2198
= 10 335
imp 24430 95
all 24431
imp 24432 95
* 22543 20
s 24434
= 22575 24435
imp 24436 95
all 24437
imp 24438 95
imp 24433 24439
all 24440
imp 24441 95
all 24442
imp 24443 95
= 10 436
imp 24445 95
all 24446
imp 24447 95
* 21872 0
* 21903 20
s 24450
= 24449 24451
imp 24452 95
all 24453
imp 24454 95
imp 24448 24455
all 24456
imp 24457 95
all 24458
imp 24459 95
* 133 24435
+ 24461 20
* 22543 24462
s 24463
= 22575 24464
imp 24465 95
all 24466
imp 24467 95
imp 24433 24468
all 24469
* 20 22400
+ 24471 0
spec 24458 24472 2198
* 981 0
= 24474 8
imp 24475 95
all 24476
imp 24477 95
s 22652
* 22252 24479
* 118 24479
+ 24481 8
* 21599 24482
s 24483
= 0 24464
* 22543 0
s 24486
* 133 24487
+ 24488 0
* 22543 24489
s 24490
* 22545 24487
= 24491 24492
* 21903 0
s 24494
* 8 24495
+ 24496 0
* 21903 24497
s 24498
* 21903 8
s 24500
* 24501 24495
= 24499 24502
all 24503
spec 767 21599 2198
spec 24504 118 24505
spec 24493 8 24506
refl 24484
law 24508
subst 24485 24484 24480 24507 24509
= 0 133
imp 24511 95
* 22545 24435
= 22575 24513
imp 24514 95
all 24515
imp 24516 95
* 21903 334
s 24518
= 24474 24519
imp 24520 95
all 24521
imp 24522 95
* 24519 8
= 24474 24524
imp 24525 95
all 24526
imp 24527 95
imp 24523 24528
= 22495 20
imp 24530 95
all 24531
imp 24532 95
= 22495 75
imp 24534 95
all 24535
imp 24536 95
imp 24533 24537
all 24538
* 199 435
s 24540
spec 664 24541 2198
spec 24539 22252 24542
spec 24529 24479 24543
= 10 334
imp 24545 95
all 24546
imp 24547 95
= 24449 24519
imp 24549 95
all 24550
imp 24551 95
imp 22572 24552
spec 24553 0 2198
spec 216 0 2198
spec 215 133 24555
spec 667 0 2198
spec 666 133 24557
mp 24433 24558 2198
mp 21031 24556 24559
mp 24512 24560 2198
mp 24548 24554 24561
mp 22579 24544 24562
mp 24517 2198 24563
intro 24564
* 21903 118
s 24566
* 24519 24567
= 24449 24568
imp 24569 95
all 24570
imp 24571 95
subst 19247 0 133 2198 18469
* 436 497
s 24574
* 24575 0
= 24576 8
imp 24577 95
all 24578
imp 24579 95
* 24479 22252
= 0 24513
* 22545 0
* 0 22545
= 24583 24584
spec 72 22252 2198
spec 24585 24479 24586
refl 24480
law 24588
subst 24582 24480 24581 24587 24589
* 20854 0
= 24591 24435
imp 24592 95
all 24593
imp 24594 95
= 24576 24567
imp 24596 95
all 24597
imp 24598 95
* 24567 8
= 24576 24600
imp 24601 95
all 24602
imp 24603 95
imp 24599 24604
* 2922 986
s 24606
* 24607 0
= 24608 20
imp 24609 95
all 24610
imp 24611 95
= 24608 75
imp 24613 95
all 24614
imp 24615 95
imp 24612 24616
all 24617
spec 664 20825 2198
spec 24618 24479 24619
spec 24605 22252 24620
* 20825 20
= 24622 24479
spec 24593 20 2198
mp 24623 24624 2198
intro 24625
mp 24595 24621 24626
subst 24580 24581 24480 24590 24627
subst 24572 133 0 24573 24628
mp 24517 2198 24629
intro 24630
mp 24512 24565 24631
intro 24632
dne 24633
subst 24478 24480 24484 24510 24634
intro 24635
gen 24636
mp 24470 24473 24637
intro 24638
mp 24460 2198 24639
intro 24640
gen 24641
mp 24361 2198 24642
intro 24643
dne 24644
mp 24444 2198 24645
intro 24646
gen 24647
mp 24364 24429 24648
intro 24649
dne 24650
mp 24357 2198 24651
intro 24652
gen 24653
mp 24281 24342 24654
intro 24655
dne 24656
intro 24657
intro 24658
gen 24659
mp 24295 24338 24660
mp 24284 24287 24661
intro 24662
intro 24663
gen 24664
gen 24665
mp 797 24277 24666
intro 24667
* 20 229
+ 24669 8
* 118 24670
s 24671
= 24672 0
* 20 20
* 8 24674
* 0 24675
+ 24676 15848
+ 57 24677
s 709
* 24679 229
= 0 24680
= 24680 0
+ 57 15835
+ 57 15834
* 24683 24684
+ 57 15843
* 24686 17780
= 24687 0
+ 24676 15835
+ 24684 24689
* 8 23417
+ 24691 15843
+ 17780 24692
= 24693 0
+ 15834 24689
+ 57 24695
+ 15845 24692
+ 57 24697
= 24698 275
+ 24691 0
+ 15845 24700
+ 24691 15850
= 24701 24702
+ 17784 11
+ 8 17785
= 24704 24705
all 24706
spec 37 15834 2198
spec 24707 24676 24708
spec 24703 15835 24709
refl 24696
law 24711
subst 24699 24695 24677 24710 24712
+ 17780 0
+ 57 15850
= 24714 24715
spec 3891 15834 3892
spec 24716 24689 24717
subst 24694 24696 24678 24713 24718
* 57 24684
* 15835 24684
+ 24720 24721
* 57 17780
* 15843 17780
+ 24723 24724
= 24725 0
+ 24684 24721
+ 17780 24724
= 24728 24714
= 24724 0
+ 15835 24676
spec 15870 24676 15871
* 15835 15834
+ 23698 24733
* 15843 57
* 15843 15845
+ 24735 24736
= 24737 0
+ 15835 24733
+ 15843 24736
= 24740 15852
= 24736 0
* 0 24674
* 8 24743
* 8 2432
* 20 24745
= 24746 0
* 70 24674
spec 18082 24674 18084
* 65 24674
* 75 2432
* 0 2432
= 24751 24752
refl 24750
law 24754
subst 24753 65 70 18092 24755
= 0 24751
spec 90 24674 18102
subst 24757 24750 24744 24758 24755
subst 24747 24750 24748 24756 24759
subst 24747 24748 24676 24749 24760
* 20 15834
* 8 24762
* 118 15845
* 20 24764
= 24765 76
= 24764 0
* 15834 20
spec 18146 20 18147
* 76 20
* 154 118
= 24771 544
refl 24770
law 24773
subst 24772 76 15834 15893 24774
= 0 24771
spec 18099 20 18161
subst 24776 24770 24762 24777 24774
subst 24767 24770 24768 24775 24778
subst 24767 24768 24743 24769 24779
refl 24763
law 24781
subst 24766 24762 24743 24780 24782
* 20 653
= 23721 24784
spec 18100 20 18101
spec 24785 15834 24786
subst 24742 24763 24744 24783 24787
subst 24742 24744 24676 24761 24788
refl 24739
law 24790
subst 24741 24733 24676 24789 24791
+ 0 24736
= 24737 24793
spec 59 15835 2198
refl 24734
law 24796
subst 24794 23698 15835 24795 24797
subst 24738 24739 24731 24792 24798
* 15843 275
+ 24735 23721
= 24800 24801
* 15855 11
* 15855 8
+ 24804 18224
= 24803 24805
all 24806
spec 80 15835 2198
spec 24807 57 24808
spec 24802 15834 24809
subst 24730 24734 24731 24799 24810
subst 24730 24731 24689 24732 24811
refl 24727
law 24813
subst 24729 24721 24689 24812 24814
+ 0 24724
= 24725 24816
= 24723 0
* 57 15834
+ 17138 24819
* 57 15845
+ 17138 24821
= 24822 0
+ 57 24819
+ 57 24821
= 24825 275
spec 62 15834 2198
refl 24824
law 24828
subst 24826 24819 15834 24827 24829
+ 0 24821
= 24822 24831
refl 24820
law 24833
subst 24832 17138 57 17149 24834
subst 24823 24824 24684 24830 24835
spec 17154 15834 17155
subst 24818 24820 24684 24836 24837
refl 24722
law 24839
subst 24817 24720 24684 24838 24840
subst 24726 24727 24690 24815 24841
* 24686 0
+ 61 23721
= 24843 24844
spec 3944 15835 3945
spec 24845 24684 24846
subst 24688 24722 24690 24842 24847
subst 24688 24690 24678 24719 24848
* 24683 758
* 24686 229
= 24851 24843
= 229 0
+ 15834 57
+ 0 15845
= 15850 24855
spec 18 15834 2198
spec 24856 57 24857
s 15834
= 0 17783
= 17783 0
+ 15834 1
s 24862
= 17804 199
add0 15834
law 24865
refl 24863
law 24867
subst 24864 24862 15834 24866 24868
addS 15834 1
law 24870
subst 24861 24863 24859 24869 24871
refl 24854
law 24873
subst 24860 24854 24859 24872 24874
= 229 199
refl 758
law 24877
subst 24876 76 15834 15893 24878
subst 24853 24859 24854 24875 24879
subst 24853 24854 24684 24858 24880
refl 24850
law 24882
subst 24852 758 24684 24881 24883
* 0 229
= 24680 24885
= 24679 0
+ 15835 57
spec 15870 57 15871
s 15835
+ 15843 57
= 0 24891
= 24891 0
+ 15835 1
s 24894
+ 15843 1
s 24896
= 24897 199
add0 15835
law 24899
refl 24895
law 24901
subst 24898 24894 15835 24900 24902
addS 15835 1
law 24904
subst 24893 24895 24890 24903 24905
refl 24888
law 24907
subst 24892 24888 24890 24906 24908
= 24679 199
refl 763
law 24911
subst 24910 75 15835 15926 24912
subst 24887 24890 24888 24909 24913
subst 24887 24888 24683 24889 24914
refl 764
law 24916
subst 24886 763 24683 24915 24917
subst 24682 24850 24685 24884 24918
subst 24682 24685 24678 24849 24919
subst 24681 764 24678 24920 24917
+ 24677 57
+ 15845 15843
+ 24691 24923
+ 24924 57
= 24925 0
+ 57 15848
+ 24676 24927
+ 24691 275
+ 57 24700
= 24929 24930
* 20 23437
+ 24932 11
+ 24932 0
+ 8 24934
= 24933 24935
all 24936
spec 37 24676 2198
spec 24937 57 24938
spec 24931 15848 24939
+ 15848 57
+ 24676 24941
+ 24923 57
+ 24691 24943
= 24944 24700
= 24943 0
+ 15834 24683
+ 15845 275
= 24948 24715
spec 24707 57 24708
spec 24949 15835 24950
+ 15834 24888
+ 15845 24891
= 24953 15850
refl 24952
law 24955
subst 24954 24888 24683 24889 24956
+ 24923 0
= 24958 15853
+ 17784 8
+ 24960 0
= 24961 24704
all 24962
spec 26 15834 2198
spec 24963 15835 24964
spec 24959 57 24965
subst 24946 24952 24947 24957 24966
subst 24946 24947 24927 24951 24967
refl 24942
law 24969
subst 24945 24941 24927 24968 24970
+ 24924 0
+ 24691 24958
= 24972 24973
+ 24932 8
+ 24975 0
= 24976 24933
all 24977
spec 26 24676 2198
spec 24978 15848 24979
spec 24974 57 24980
subst 24926 24942 24928 24971 24981
subst 24926 24928 24678 24940 24982
s 24677
= 0 24925
+ 24677 1
s 24986
+ 24924 1
s 24988
= 24989 199
add0 24677
law 24991
refl 24987
law 24993
subst 24990 24986 24677 24992 24994
addS 24677 1
law 24996
subst 24926 24987 24984 24995 24997
refl 24922
law 24999
subst 24985 24922 24984 24998 25000
= 24672 199
= 24671 0
+ 18287 8
+ 0 25004
* 20 25005
+ 18055 20
+ 8 25007
* 118 25008
= 25009 0
* 20 25004
+ 76 25011
* 118 25007
+ 154 25013
= 25014 0
+ 15834 25011
+ 15845 25013
= 25017 15850
= 25013 0
* 20 18287
+ 25020 75
* 118 18055
+ 25022 709
= 25023 0
+ 24676 75
+ 24691 709
= 25026 24700
refl 25025
law 25028
subst 25027 75 15835 15926 25029
= 25023 15967
= 25022 0
* 20 15835
* 0 25033
* 8 24065
= 25035 65
= 24065 0
* 15835 20
spec 24785 20 24786
* 75 20
= 24071 544
refl 25040
law 25042
subst 25041 75 15835 15926 25043
= 0 24071
* 709 0
* 118 76
= 25046 25047
spec 18159 8 18160
spec 25048 20 25049
subst 25045 25040 25033 25050 25043
subst 25037 25040 25038 25044 25051
subst 25037 25038 24675 25039 25052
refl 25034
law 25054
subst 25036 25033 24675 25053 25055
* 15834 15835
spec 18146 15835 18147
* 76 15835
* 154 15843
= 25060 18066
refl 25059
law 25062
subst 25061 76 15834 15893 25063
= 0 25060
spec 18099 15835 18161
subst 25065 25059 25020 25066 25063
subst 25032 25059 25057 25064 25067
subst 25032 25057 25034 25058 25068
subst 25032 25034 24676 25056 25069
refl 25021
law 25071
subst 25031 25020 24676 25070 25072
subst 25024 25025 24689 25030 25073
+ 18055 0
* 118 25075
+ 25022 653
= 25076 25077
spec 15981 18287 15982
spec 25078 8 25079
subst 25019 25021 24689 25074 25080
refl 25016
law 25082
subst 25018 25011 24689 25081 25083
+ 0 25013
= 25014 25085
refl 25012
law 25087
subst 25086 76 15834 15893 25088
subst 25015 25016 24695 25084 25089
spec 15997 25004 15998
subst 25010 25012 24695 25090 25091
subst 25010 24695 24677 24710 25092
= 24671 653
= 24670 0
+ 25004 0
+ 25007 8
= 25097 0
+ 18287 16
+ 18055 11
+ 8 25075
= 25100 25101
+ 18063 11
+ 18063 0
+ 8 25104
= 25103 25105
all 25106
spec 37 18287 2198
spec 25107 0 25108
spec 25102 8 25109
+ 18287 11
+ 18055 21
= 25112 25075
refl 25111
law 25114
subst 25113 11 16 16017 25115
+ 25007 0
+ 18055 28
= 25117 25118
+ 18063 8
+ 25120 0
= 25121 25103
all 25122
spec 26 18287 2198
spec 25123 8 25124
spec 25119 0 25125
subst 25098 25111 25099 25116 25126
subst 25098 25099 25005 25110 25127
= 24670 16
= 24669 0
* 8 24684
* 20 17780
= 25132 0
+ 8 18287
spec 16015 18287 16016
* 8 15834
+ 3820 25136
* 20 15845
+ 19237 25138
= 25139 0
+ 8 25136
+ 20 25138
= 25142 28
= 25138 0
* 70 20
spec 18082 20 18084
* 65 20
* 75 118
= 25148 544
refl 25147
law 25150
subst 25149 65 70 18092 25151
= 0 25148
spec 90 20 18102
subst 25153 25147 25136 25154 25151
subst 25144 25147 25145 25152 25155
subst 25144 25145 18287 25146 25156
refl 25141
law 25158
subst 25143 25136 18287 25157 25159
+ 0 25138
= 25139 25161
refl 25137
law 25163
subst 25162 3820 8 22844 25164
subst 25140 25141 25134 25160 25165
spec 22851 15834 22852
subst 25133 25137 25134 25166 25167
subst 25133 25134 25004 25135 25168
= 24669 76
refl 759
law 25171
subst 25170 758 24684 24881 25172
subst 25130 25131 25004 25169 25173
refl 760
law 25175
subst 25129 759 25004 25174 25176
subst 25095 25096 25005 25128 25177
refl 761
law 25179
subst 25094 760 25005 25178 25180
subst 25003 25006 24677 25093 25181
refl 762
law 25183
subst 25002 761 24677 25182 25184
subst 24673 24984 24922 25001 25185
subst 24673 24922 24678 24983 25186
subst 24673 24678 764 24921 25187
gen 25188
gen 25189
gen 25190
mp 768 24668 25191
intro 25192
* 20163 8
* 20825 0
s 25195
= 25194 25196
imp 25197 95
all 25198
imp 25199 95
imp 25200 95
all 25201
imp 25202 95
= 64 334
imp 25204 95
all 25205
spec 21596 199 2198
spec 279 0 2198
mp 279 25207 25208
= 119 133
imp 25210 95
all 25211
imp 25212 95
imp 900 192
imp 21478 25214
spec 24324 20 24325
spec 25215 118 25216
+ 199 8
= 25218 20
spec 777 8 2198
+ 9 20
= 25221 0
+ 57 16
+ 174 8
= 0 25224
= 25224 0
+ 16950 8
= 25227 0
+ 57 21
= 25229 275
refl 3889
law 25231
subst 25230 11 16 16017 25232
+ 16950 0
+ 57 28
= 25234 25235
spec 3891 8 3892
spec 25236 0 25237
subst 25228 3889 25223 25233 25238
= 25224 16
refl 10
law 25241
subst 25240 9 3887 19489 25242
subst 25226 3888 25223 25239 25243
subst 25225 10 25223 25244 25242
+ 275 8
spec 3890 8 17126
= 25221 45
refl 25218
law 25249
subst 25248 199 275 17698 25250
subst 25222 25246 25223 25247 25251
subst 25222 25223 10 25245 25252
subst 25222 10 20 2198 25253
mp 25219 25220 25254
intro 25255
mp 779 25217 25256
mp 25213 25257 2198
mp 22179 25209 25258
* 21750 8
s 24591
= 25260 25261
imp 25262 95
all 25263
imp 25264 95
imp 25265 95
all 25266
imp 25267 95
* 20163 0
* 20162 20162
* 20162 25270
s 25271
= 25269 25272
imp 25273 95
all 25274
= 275 20162
imp 25276 95
all 25277
imp 25278 95
spec 707 736 2198
= 275 340
imp 25281 95
all 25282
imp 25283 95
imp 644 25284
imp 22347 25285
spec 651 174 2198
spec 25286 334 25287
mp 22343 25288 22378
mp 21643 25289 2198
mp 25279 25280 25290
* 335 497
s 25292
* 25293 8
s 24576
= 25294 25295
imp 25296 95
all 25297
imp 25298 95
imp 25299 95
all 25300
imp 25301 95
* 257 21749
* 17703 25303
+ 25304 8
* 21750 25305
= 25306 25261
imp 25307 95
all 25308
imp 25309 95
* 235 20162
* 17746 25311
+ 25312 0
spec 25300 25313 2198
* 20163 25313
* 20825 25312
s 25316
= 25315 25317
spec 25308 25312 2198
= 25306 0
* 20163 25312
+ 25321 25269
* 21750 25304
+ 25323 25260
= 25324 0
+ 25321 25272
* 21749 21749
* 21749 25327
s 25328
+ 25323 25329
= 25330 0
* 853 25312
s 25332
+ 25321 25333
* 20738 25304
s 25335
+ 25323 25336
= 25337 0
+ 20163 853
* 25339 25312
s 25340
+ 21750 20738
* 25342 25304
s 25343
* 0 25304
s 25345
= 25344 25346
= 0 20854
= 20854 0
+ 235 174
* 25350 435
s 25351
+ 257 235
* 25353 441
s 25354
= 25355 0
+ 20162 853
s 25357
= 0 25342
+ 21750 0
+ 21749 0
s 25361
= 25360 25362
spec 14 20162 2198
spec 25363 853 25364
refl 25339
law 25366
subst 25359 25339 25358 25365 25367
= 25355 199
* 25353 0
+ 343 285
= 25370 25371
+ 335 8
* 25373 0
* 335 0
+ 25375 65
= 25374 25376
all 25377
spec 86 235 2198
spec 25378 174 25379
spec 25372 435 25380
refl 25352
law 25382
subst 25369 25351 25357 25381 25383
subst 25356 25358 25339 25368 25384
* 0 441
s 25386
= 20854 25387
+ 235 20
s 25389
= 0 25353
addS 235 20
law 25392
refl 25350
law 25394
subst 25391 25350 25390 25393 25395
= 335 199
+ 257 118
= 0 25398
refl 25389
law 25400
subst 25399 25389 133 2198 25401
refl 257
law 25403
subst 25397 133 25389 25402 25404
subst 22983 25390 25350 25396 25405
refl 20825
law 25407
subst 25388 257 25350 25406 25408
subst 25349 25352 25339 25385 25409
subst 25348 20825 25339 25410 25408
refl 25341
law 25412
subst 25347 25339 20825 25411 25413
+ 25321 25332
s 25415
+ 25323 25335
s 25417
= 25418 199
= 0 25343
* 25342 0
* 21750 0
* 20738 0
+ 25422 25423
= 25421 25424
+ 25293 8
* 25426 0
* 25293 0
+ 25428 65
= 25427 25429
all 25430
spec 86 20163 2198
spec 25431 853 25432
spec 25425 25312 25433
refl 25340
law 25435
subst 25420 25340 25415 25434 25436
refl 25416
law 25438
subst 25419 25415 25340 25437 25439
addS 25321 25332
law 25441
subst 25338 25416 25341 25440 25442
subst 25338 25341 25317 25414 25443
+ 25323 199
= 25330 25445
= 0 25335
= 25335 0
* 174 17746
* 435 25311
* 25449 25450
* 441 25303
* 0 25452
= 25453 25328
* 235 17703
= 0 25455
= 25455 0
* 174 8
* 235 25458
* 235 20
* 257 25460
= 25461 343
refl 25459
law 25463
subst 25462 25458 435 2198 25464
+ 18055 15845
+ 15835 25466
+ 8 25467
= 0 25461
= 25461 0
+ 8 15835
* 17930 25471
* 17932 23419
= 25473 0
+ 25471 25466
+ 23419 0
+ 20 15852
= 25476 25477
spec 16025 15835 16026
spec 25478 25466 25479
* 57 25471
* 118 25471
+ 25481 25482
* 57 23419
* 133 23419
+ 25484 25485
= 25486 0
+ 25471 25482
+ 23419 25485
= 25489 25476
= 25485 0
+ 15845 18055
spec 17787 18055 17788
+ 154 18244
+ 152 18245
= 25495 0
+ 15845 18244
+ 17784 18245
= 25498 17785
refl 25497
law 25500
subst 25499 18244 18055 18276 25501
+ 0 18245
= 25495 25503
refl 25494
law 25505
subst 25504 154 15845 17793 25506
subst 25496 25497 25492 25502 25507
* 133 28
+ 152 15978
= 25509 25510
spec 18725 8 18726
spec 25511 15835 25512
subst 25491 25494 25492 25508 25513
subst 25491 25492 25466 25493 25514
refl 25488
law 25516
subst 25490 25482 25466 25515 25517
+ 0 25485
= 25486 25519
= 25484 0
+ 420 15903
+ 16035 15905
= 25523 0
+ 8 15903
+ 20 15905
= 25526 28
refl 25525
law 25528
subst 25527 15903 15835 15911 25529
= 25523 15915
refl 25522
law 25532
subst 25531 420 8 16040 25533
subst 25524 25525 25471 25530 25534
spec 24163 15835 24164
subst 25521 25522 25471 25535 25536
refl 25483
law 25538
subst 25520 25481 25471 25537 25539
subst 25487 25488 25475 25518 25540
spec 17952 25471 17953
subst 25474 25483 25475 25541 25542
subst 25474 25475 25468 25480 25543
* 17930 25458
* 17932 25460
= 25546 17950
= 25460 0
* 16950 8
* 17930 20
= 25550 0
+ 420 75
+ 16035 709
= 25553 0
+ 8 75
+ 20 709
= 25556 28
refl 25555
law 25558
subst 25557 75 15835 15926 25559
= 25553 15967
refl 25552
law 25562
subst 25561 420 8 16040 25563
subst 25554 25555 25471 25560 25564
= 24232 24235
spec 3944 20 3945
spec 25566 8 25567
subst 25551 25552 25471 25565 25568
= 25460 15834
refl 25458
law 25571
subst 25570 174 16950 18751 25572
subst 25548 25549 25471 25569 25573
refl 25545
law 25575
subst 25547 25458 25471 25574 25576
* 0 25460
= 25461 25578
subst 25579 235 17930 17979 25464
subst 25470 25545 25472 25577 25580
subst 25470 25472 25468 25544 25581
subst 25469 25459 25468 25582 25464
* 16950 17927
+ 20 17784
* 17930 25585
= 25586 0
+ 15835 18055
+ 17927 25588
+ 15843 18063
+ 25585 25590
= 25591 0
+ 15845 25588
+ 8 25593
+ 17784 25590
+ 20 25595
= 25596 28
= 25595 0
+ 15835 25492
+ 17784 18063
+ 15843 25600
= 25601 15852
refl 25599
law 25603
subst 25602 25492 25466 25493 25604
+ 17784 15852
+ 15843 17785
= 25606 25607
+ 1036 11
+ 1036 0
+ 8 25610
= 25609 25611
all 25612
spec 37 15845 2198
spec 25613 15835 25614
spec 25608 18055 25615
subst 25598 25599 25467 25605 25616
refl 25594
law 25618
subst 25597 25593 25467 25617 25619
+ 25585 0
+ 20 17785
= 25621 25622
spec 16025 15845 16026
spec 25623 25588 25624
subst 25592 25594 25468 25620 25625
* 57 17927
* 20 17927
+ 25627 25628
* 57 25585
* 118 25585
+ 25630 25631
= 25632 0
+ 17927 25628
+ 25585 25631
= 25635 25621
= 25631 0
+ 75 25138
* 118 17784
+ 709 25639
= 25640 0
+ 15835 25138
+ 15843 25639
= 25643 15852
= 25639 0
* 15835 118
spec 24785 118 24786
* 709 133
= 25648 17657
refl 25148
law 25650
subst 25649 75 15835 15926 25651
= 0 25648
spec 25048 118 25049
subst 25653 25148 25138 25654 25651
subst 25645 25148 25646 25652 25655
subst 25645 25646 18055 25647 25656
refl 25642
law 25658
subst 25644 25138 18055 25657 25659
+ 0 25639
= 25640 25661
refl 25638
law 25663
subst 25662 75 15835 15926 25664
subst 25641 25642 25588 25660 25665
spec 15975 15845 15983
subst 25637 25638 25588 25666 25667
refl 25634
law 25669
subst 25636 25628 25588 25668 25670
+ 0 25631
= 25632 25672
= 25630 0
+ 420 24821
* 57 17784
+ 16035 25676
= 25677 0
+ 8 24821
+ 20 25676
= 25680 28
spec 62 15845 2198
refl 25679
law 25683
subst 25681 24821 15845 25682 25684
+ 0 25676
= 25677 25686
refl 25675
law 25688
subst 25687 420 8 16040 25689
subst 25678 25679 17927 25685 25690
spec 24163 15845 24164
subst 25674 25675 17927 25691 25692
refl 25629
law 25694
subst 25673 25627 17927 25693 25695
subst 25633 25634 25589 25671 25696
spec 25566 17927 25567
subst 25587 25629 25589 25697 25698
subst 25587 25589 25468 25626 25699
* 16950 17746
* 17930 17703
= 25702 24232
refl 25701
law 25704
subst 25703 17746 17927 17983 25705
* 0 17703
= 25455 25707
refl 25449
law 25709
subst 25708 174 16950 18751 25710
subst 25457 25701 25584 25706 25711
subst 25457 25584 25468 25700 25712
subst 25457 25468 25459 25583 25713
subst 25457 25459 20162 25465 25714
subst 25456 25449 20162 25715 25710
* 21749 0
= 25717 25328
= 0 25452
= 25452 0
* 435 235
* 25721 20162
* 441 257
* 25723 21749
* 0 21749
= 25724 25725
* 441 0
= 25727 25386
spec 72 435 2198
spec 25728 235 25729
refl 25722
law 25731
subst 25726 25721 20162 25730 25732
= 0 25724
* 25723 0
* 441 343
= 25735 25736
* 497 8
* 25738 0
* 497 65
= 25739 25740
all 25741
spec 92 435 2198
spec 25742 235 25743
spec 25737 20162 25744
subst 25734 25722 25450 25745 25732
subst 25720 25722 25270 25733 25746
refl 25450
law 25748
subst 25719 25450 25270 25747 25749
refl 25271
law 25751
subst 25718 25270 25450 25750 25752
subst 25454 20162 25449 25716 25753
* 17703 0
* 20738 25755
* 25455 25727
= 25756 25757
* 20784 65
* 497 0
* 340 25760
= 25759 25761
all 25762
* 335 20
* 25764 65
* 517 76
= 25765 25766
all 25767
all 25768
spec 715 174 2198
spec 25769 435 25770
spec 25763 17746 25771
spec 25758 25311 25772
subst 25448 25451 25271 25754 25773
refl 25332
law 25775
subst 25447 25332 25271 25774 25776
refl 25326
law 25778
subst 25446 25271 25332 25777 25779
subst 25331 25334 25317 25444 25780
+ 25323 0
= 25324 25782
refl 25322
law 25784
subst 25783 25269 25272 2198 25785
subst 25325 25326 25317 25781 25786
+ 25304 0
* 21750 25788
+ 25323 25422
= 25789 25790
* 25293 11
+ 25294 25428
= 25792 25793
all 25794
spec 80 20163 2198
spec 25795 25312 25796
spec 25791 0 25797
subst 25320 25322 25317 25787 25798
mp 25318 25319 25799
intro 25800
mp 25310 25314 25801
intro 25802
mp 25302 2198 25803
intro 25804
gen 25805
mp 25275 25291 25806
intro 25807
dne 25808
mp 25268 2198 25809
intro 25810
gen 25811
mp 25206 25259 25812
intro 25813
dne 25814
mp 25203 2198 25815
intro 25816
gen 25817
mp 224 2198 25818
intro 25819
dne 25820
intro 25821
intro 25822
intro 25823
intro 25824
gen 25825
gen 25826
gen 25827
gen 25828
mp 757 25193 25829
intro 25830
* 18248 75
= 25832 0
* 118 89
* 133 1146
= 25835 0
* 118 18081
* 152 154
= 0 25838
spec 18270 76 18271
refl 711
law 25841
subst 25839 711 25837 25840 25842
= 25835 15978
= 1146 0
* 20 154
= 0 25846
= 25846 0
= 25846 76
refl 18081
law 25850
subst 25849 76 15834 15893 25851
subst 25848 25136 18287 25157 25852
subst 25847 18081 18287 25853 25851
= 1146 653
refl 89
law 25856
subst 25855 65 70 18092 25857
subst 25845 18341 18287 18363 25858
subst 25845 18287 18081 25854 25859
refl 25834
law 25861
subst 25844 89 18081 25860 25862
subst 25836 25837 711 25843 25863
spec 24080 65 24081
subst 25833 25834 711 25864 25865
gen 25866
gen 25867
gen 25868
gen 25869
mp 716 25831 25870
intro 25871
spec 698 0 2198
mp 644 25873 2198
* 174 0
* 20 24674
s 25876
= 25875 25877
imp 25878 95
all 25879
imp 25880 95
s 65
* 9 25882
= 25883 702
spec 25879 25882 2198
s 70
* 199 25886
* 0 1147
s 25888
= 25887 25889
subst 19197 8 199 2198 19199
* 9 8
s 25892
* 20413 25893
= 25894 0
+ 1147 25888
+ 1147 25896
+ 1147 25897
+ 0 25898
+ 0 25899
+ 0 25900
+ 57 25901
+ 57 25902
* 199 199
* 199 25904
s 25905
* 9 9
* 9 25907
s 25908
= 0 25909
= 25909 0
+ 25902 57
+ 700 701
+ 700 25913
+ 700 25914
+ 8 25915
+ 8 25916
+ 8 25917
+ 57 25918
+ 25919 57
= 25920 0
+ 25901 57
+ 57 25922
+ 25918 57
+ 57 25924
= 25925 275
= 25924 0
+ 57 25900
+ 0 25928
spec 17119 25900 17121
+ 25900 57
+ 0 25931
+ 25917 57
+ 8 25933
= 25934 11
= 25933 0
+ 57 25899
+ 0 25937
spec 17119 25899 17121
+ 25899 57
+ 0 25940
+ 25916 57
+ 8 25942
= 25943 11
= 25942 0
+ 57 25898
+ 0 25946
spec 17119 25898 17121
+ 25898 57
+ 0 25949
+ 25915 57
+ 8 25951
= 25952 11
= 25951 0
+ 57 25897
+ 1147 25955
+ 700 275
+ 700 0
+ 57 25958
= 25957 25959
+ 24674 11
+ 24674 0
+ 8 25962
= 25961 25963
all 25964
spec 37 1147 2198
spec 25965 57 25966
spec 25960 25897 25967
+ 25897 57
+ 1147 25969
+ 25914 57
+ 700 25971
= 25972 25958
= 25971 0
+ 57 25896
+ 1147 25975
spec 25960 25896 25967
+ 25896 57
+ 1147 25978
+ 25913 57
+ 700 25980
= 25981 25958
= 25980 0
+ 57 25888
+ 1147 25984
spec 25960 25888 25967
+ 25888 57
+ 1147 25987
+ 701 57
+ 700 25989
= 25990 25958
+ 701 0
+ 0 701
= 25992 25993
spec 18 25888 2198
spec 25994 57 25995
refl 25988
law 25997
subst 25991 25987 25984 25996 25998
+ 25913 0
+ 700 25992
= 26000 26001
+ 24674 8
+ 26003 0
= 26004 25961
all 26005
spec 26 1147 2198
spec 26006 25888 26007
spec 26002 57 26008
subst 25983 25988 25985 25999 26009
subst 25983 25985 25975 25986 26010
refl 25979
law 26012
subst 25982 25978 25975 26011 26013
+ 25914 0
+ 700 26000
= 26015 26016
spec 26006 25896 26007
spec 26017 57 26018
subst 25974 25979 25976 26014 26019
subst 25974 25976 25955 25977 26020
refl 25970
law 26022
subst 25973 25969 25955 26021 26023
+ 25915 0
+ 700 26015
= 26025 26026
spec 26006 25897 26007
spec 26027 57 26028
subst 25954 25970 25956 26024 26029
subst 25954 25956 25946 25968 26030
refl 25950
law 26032
subst 25953 25949 25946 26031 26033
+ 25916 0
+ 8 26025
= 26035 26036
spec 25 25898 3797
spec 26037 57 26038
subst 25945 25950 25947 26034 26039
subst 25945 25947 25937 25948 26040
refl 25941
law 26042
subst 25944 25940 25937 26041 26043
+ 25917 0
+ 8 26035
= 26045 26046
spec 25 25899 3797
spec 26047 57 26048
subst 25936 25941 25938 26044 26049
subst 25936 25938 25928 25939 26050
refl 25932
law 26052
subst 25935 25931 25928 26051 26053
+ 25918 0
+ 8 26045
= 26055 26056
spec 25 25900 3797
spec 26057 57 26058
subst 25927 25932 25929 26054 26059
subst 25927 25929 25902 25930 26060
refl 25923
law 26062
subst 25926 25922 25902 26061 26063
+ 25919 0
+ 57 26055
= 26065 26066
spec 3891 25901 3892
spec 26067 57 26068
subst 25921 25923 25903 26064 26069
s 25902
= 0 25920
+ 25902 1
s 26073
+ 25919 1
s 26075
= 26076 199
add0 25902
law 26078
refl 26074
law 26080
subst 26077 26073 25902 26079 26081
addS 25902 1
law 26083
subst 25921 26074 26071 26082 26084
refl 25912
law 26086
subst 26072 25912 26071 26085 26087
= 25909 199
= 25908 0
+ 0 1147
+ 0 26091
+ 57 26092
* 275 26093
+ 8 700
+ 8 26095
+ 57 26096
* 3887 26097
= 26098 0
+ 0 25897
+ 26093 26100
+ 8 25914
+ 26097 26102
= 26103 0
+ 26092 26100
+ 57 26105
+ 26096 26102
+ 57 26107
= 26108 275
= 26107 0
+ 26091 26100
+ 0 26111
+ 26095 26102
+ 8 26113
= 26114 11
= 26113 0
+ 1147 26100
+ 0 26117
+ 700 26102
+ 8 26119
= 26120 11
+ 700 11
+ 8 25958
= 26122 26123
spec 25965 0 25966
spec 26124 25897 26125
refl 26118
law 26127
subst 26121 26117 25899 26126 26128
+ 26095 0
= 26130 26123
spec 25 1147 3797
spec 26131 26100 26132
subst 26116 26118 25900 26129 26133
refl 26112
law 26135
subst 26115 26111 25900 26134 26136
+ 26096 0
+ 8 26130
= 26138 26139
spec 25 26091 3797
spec 26140 26100 26141
subst 26110 26112 25901 26137 26142
refl 26106
law 26144
subst 26109 26105 25901 26143 26145
+ 26097 0
+ 57 26138
= 26147 26148
spec 3891 26092 3892
spec 26149 26100 26150
subst 26104 26106 25902 26146 26151
* 57 26093
* 0 26093
+ 26153 26154
* 57 26097
* 8 26097
+ 26156 26157
= 26158 0
+ 26093 26154
+ 26097 26157
= 26161 26147
= 26157 0
* 0 26092
+ 58 26164
* 8 26096
+ 3820 26166
= 26167 0
+ 0 26164
+ 8 26166
= 26170 11
= 26166 0
* 0 26091
+ 1147 26173
* 8 26095
+ 700 26175
= 26176 25958
* 8 11
+ 700 65
= 26178 26179
spec 79 0 3847
spec 26180 1147 26181
refl 26174
law 26183
subst 26177 26173 25896 26182 26184
spec 26180 26091 26181
subst 26172 26174 25897 26185 26186
refl 26169
law 26188
subst 26171 26164 25897 26187 26189
+ 0 26166
= 26167 26191
refl 26165
law 26193
subst 26192 58 0 3834 26194
subst 26168 26169 26100 26190 26195
spec 3846 26092 3848
subst 26163 26165 26100 26196 26197
refl 26160
law 26199
subst 26162 26154 26100 26198 26200
+ 0 26157
= 26158 26202
= 26156 0
* 57 26092
+ 17138 26205
* 57 26096
+ 17138 26207
= 26208 0
+ 57 26205
+ 57 26207
= 26211 275
= 26207 0
* 57 26091
+ 61 26214
* 57 26095
+ 420 26216
= 26217 0
+ 0 26214
+ 8 26216
= 26220 11
= 26216 0
* 57 1147
+ 61 26223
* 57 700
+ 420 26225
= 26226 0
+ 0 26223
+ 8 26225
= 26229 11
spec 62 1147 2198
refl 26228
law 26232
subst 26230 26223 1147 26231 26233
+ 0 26225
= 26226 26235
refl 26224
law 26237
subst 26236 61 0 3930 26238
subst 26227 26228 26091 26234 26239
spec 3982 1147 3985
subst 26222 26224 26091 26240 26241
refl 26219
law 26243
subst 26221 26214 26091 26242 26244
+ 0 26216
= 26217 26246
refl 26215
law 26248
subst 26247 61 0 3930 26249
subst 26218 26219 26092 26245 26250
spec 3982 26091 3985
subst 26213 26215 26092 26251 26252
refl 26210
law 26254
subst 26212 26205 26092 26253 26255
+ 0 26207
= 26208 26257
refl 26206
law 26259
subst 26258 17138 57 17149 26260
subst 26209 26210 26093 26256 26261
spec 17154 26092 17155
subst 26204 26206 26093 26262 26263
refl 26155
law 26265
subst 26203 26153 26093 26264 26266
subst 26159 26160 26101 26201 26267
spec 3944 0 3945
spec 3943 26093 26269
subst 26099 26155 26101 26268 26270
subst 26099 26101 25902 26152 26271
* 275 25904
* 3887 25907
= 26274 3941
= 25907 0
* 275 275
* 3887 3887
= 26278 0
+ 275 26091
spec 3890 26091 17126
* 0 275
+ 17129 26282
* 8 3887
+ 17131 26284
= 26285 0
+ 275 26282
+ 3887 26284
= 26288 3888
= 26284 0
+ 58 1147
+ 3820 700
+ 0 700
= 26292 26293
refl 26291
law 26295
subst 26294 58 0 3834 26296
spec 3846 0 3848
subst 26290 26291 26091 26297 26298
refl 26287
law 26300
subst 26289 26282 26091 26299 26301
+ 0 26284
= 26285 26303
refl 26283
law 26305
subst 26304 17129 275 17157 26306
subst 26286 26287 26280 26302 26307
spec 3943 275 26269
subst 26279 26283 26280 26308 26309
subst 26279 26280 26093 26281 26310
* 275 199
* 3887 9
= 26313 3941
refl 26312
law 26315
subst 26314 199 275 17698 26316
* 0 9
= 25907 26318
refl 25904
law 26320
subst 26319 199 275 17698 26321
subst 26276 26312 26277 26317 26322
subst 26276 26277 26093 26311 26323
refl 26273
law 26325
subst 26275 25904 26093 26324 26326
* 0 25907
= 25908 26328
refl 25905
law 26330
subst 26329 199 275 17698 26331
subst 26090 26273 26094 26327 26332
subst 26090 26094 25902 26272 26333
refl 25906
law 26335
subst 26089 25905 25902 26334 26336
subst 25911 26071 25912 26088 26337
subst 25911 25912 25903 26070 26338
subst 25910 25906 25903 26339 26336
+ 57 26091
* 3885 26341
+ 57 26095
* 17194 26343
= 26344 0
+ 0 26100
+ 57 26346
+ 26341 26347
+ 8 26102
+ 57 26349
+ 26343 26350
= 26351 0
+ 26091 26347
+ 57 26353
+ 26095 26350
+ 57 26355
= 26356 275
= 26355 0
+ 1147 26347
+ 0 26359
+ 700 26350
+ 8 26361
= 26362 11
= 26361 0
+ 1147 26346
+ 57 26365
+ 700 26349
+ 57 26367
= 26368 275
= 26367 0
spec 26124 26100 26125
subst 26370 26118 25900 26129 26371
refl 26366
law 26373
subst 26369 26365 25900 26372 26374
spec 25960 26346 25967
subst 26364 26366 25928 26375 26376
refl 26360
law 26378
subst 26363 26359 25928 26377 26379
spec 26131 26347 26132
subst 26358 26360 25929 26380 26381
subst 26358 25929 25902 25930 26382
refl 26354
law 26384
subst 26357 26353 25902 26383 26385
+ 26343 0
+ 57 26130
= 26387 26388
spec 3891 26091 3892
spec 26389 26347 26390
subst 26352 26354 25903 26386 26391
* 57 26341
* 275 26341
+ 26393 26394
* 57 26343
* 3887 26343
+ 26396 26397
= 26398 0
+ 26341 26394
+ 26343 26397
= 26401 26387
= 26397 0
+ 0 25896
+ 26341 26404
+ 8 25913
+ 26343 26406
= 26407 0
+ 26091 26404
+ 57 26409
+ 26095 26406
+ 57 26411
= 26412 275
= 26411 0
+ 1147 26404
+ 0 26415
+ 700 26406
+ 8 26417
= 26418 11
spec 26124 25896 26125
refl 26416
law 26421
subst 26419 26415 26100 26420 26422
spec 26131 26404 26132
subst 26414 26416 26346 26423 26424
refl 26410
law 26426
subst 26413 26409 26346 26425 26427
spec 26389 26404 26390
subst 26408 26410 26347 26428 26429
* 0 26341
+ 26393 26431
* 8 26343
+ 26396 26433
= 26434 0
+ 26341 26431
+ 26343 26433
= 26437 26387
= 26433 0
+ 58 26173
+ 3820 26175
= 26441 0
+ 0 26173
+ 8 26175
= 26444 11
refl 26443
law 26446
subst 26445 26173 25896 26182 26447
+ 0 26175
= 26441 26449
refl 26440
law 26451
subst 26450 58 0 3834 26452
subst 26442 26443 26404 26448 26453
spec 3846 26091 3848
subst 26439 26440 26404 26454 26455
refl 26436
law 26457
subst 26438 26431 26404 26456 26458
+ 0 26433
= 26434 26460
= 26396 0
+ 17138 26214
+ 17138 26216
= 26464 0
+ 57 26214
+ 57 26216
= 26467 275
refl 26466
law 26469
subst 26468 26214 26091 26242 26470
= 26464 26246
refl 26463
law 26473
subst 26472 17138 57 17149 26474
subst 26465 26466 26341 26471 26475
spec 17154 26091 17155
subst 26462 26463 26341 26476 26477
refl 26432
law 26479
subst 26461 26393 26341 26478 26480
subst 26435 26436 26405 26459 26481
spec 3943 26341 26269
subst 26403 26432 26405 26482 26483
subst 26403 26405 26347 26430 26484
refl 26400
law 26486
subst 26402 26394 26347 26485 26487
+ 0 26397
= 26398 26489
refl 26395
law 26491
subst 26490 26393 26341 26478 26492
subst 26399 26400 26348 26488 26493
* 17194 0
+ 61 3941
= 26495 26496
spec 3944 275 3945
spec 26497 26341 26498
subst 26345 26395 26348 26494 26499
subst 26345 26348 25903 26392 26500
* 199 0
s 26502
* 3885 26503
* 17194 25893
= 26505 26495
= 25893 0
+ 26091 57
+ 26095 57
= 26509 0
+ 57 1147
+ 0 26511
spec 17119 1147 17121
+ 1147 57
+ 0 26514
+ 700 57
+ 8 26516
= 26517 11
= 25958 26293
spec 18 1147 2198
spec 26519 57 26520
refl 26515
law 26522
subst 26518 26514 26511 26521 26523
spec 26131 57 26132
subst 26510 26515 26512 26524 26525
subst 26510 26512 26341 26513 26526
s 26091
= 0 26509
+ 26091 1
s 26530
+ 26095 1
s 26532
= 26533 199
add0 26091
law 26535
refl 26531
law 26537
subst 26534 26530 26091 26536 26538
addS 26091 1
law 26540
subst 26510 26531 26528 26539 26541
refl 26508
law 26543
subst 26529 26508 26528 26542 26544
= 25893 199
= 25892 0
* 275 0
* 3887 8
= 26549 0
+ 61 1147
+ 420 700
= 26552 26293
refl 26551
law 26554
subst 26553 61 0 3930 26555
spec 3943 0 26269
subst 26550 26551 26091 26556 26557
= 25892 70
refl 26502
law 26560
subst 26559 199 275 17698 26561
subst 26547 26548 26091 26558 26562
refl 26503
law 26564
subst 26546 26502 26091 26563 26565
subst 26507 26528 26508 26545 26566
subst 26507 26508 26341 26527 26567
refl 26504
law 26569
subst 26506 26503 26341 26568 26570
* 0 25893
= 25894 26572
s 199
= 20413 0
+ 275 57
+ 3887 57
= 26577 0
spec 3890 57 17126
subst 26578 17204 3885 17209 26579
s 275
= 0 26577
+ 275 1
s 26583
+ 3887 1
s 26585
= 26586 199
add0 275
law 26588
refl 26584
law 26590
subst 26587 26583 275 26589 26591
addS 275 1
law 26593
subst 26578 26584 26581 26592 26594
refl 26576
law 26596
subst 26582 26576 26581 26595 26597
= 20413 199
refl 26574
law 26600
subst 26599 199 275 17698 26601
subst 26575 26581 26576 26598 26602
subst 26575 26576 3885 26580 26603
* 26574 26503
refl 26605
law 26606
subst 26573 26574 3885 26604 26607
subst 25895 26504 26342 26571 26608
subst 25895 26342 25903 26501 26609
subst 25895 25903 25906 26340 26610
subst 25890 199 8 25891 26611
mp 25884 25885 26612
intro 26613
mp 25881 2198 26614
intro 26615
gen 26616
mp 202 25874 26617
intro 26618
dne 26619
intro 26620
gen 26621
mp 708 25872 26622
intro 26623
spec 204 0 2198
imp 644 19020
spec 195 1 2198
spec 26626 0 26627
mp 644 26628 2198
subst 19247 0 1 2198 18469
mp 19019 26629 26630
intro 26631
mp 198 26625 26632
intro 26633
gen 26634
mp 699 26624 26635
intro 26636
= 11 235
imp 26638 95
all 26639
imp 26640 95
imp 26641 683
imp 644 26642
all 26643
imp 26644 687
imp 26645 95
imp 26646 95
imp 644 26647
imp 26648 95
imp 26649 95
all 26650
imp 26651 95
imp 695 26652
all 26653
= 11 1
imp 26655 95
all 26656
imp 26657 95
imp 26658 683
imp 644 26659
all 26660
imp 26661 206
imp 26662 95
imp 26663 95
imp 644 26664
imp 26665 95
imp 26666 95
all 26667
imp 26668 95
ind 695
= 65 174
imp 26671 95
all 26672
imp 26673 95
imp 26658 26674
imp 644 26675
all 26676
imp 108 95
imp 26677 26678
imp 26679 95
imp 26680 95
imp 279 26681
imp 26682 95
spec 26667 199 2198
mp 279 2198 25208
= 275 1
imp 26686 95
all 26687
imp 26688 95
spec 187 1 2198
imp 114 644
imp 640 26691
all 26692
spec 131 57 2198
spec 26693 0 26694
spec 26692 1 26695
mp 644 26696 2198
mp 26658 26697 2198
mp 26689 26690 26698
intro 26699
dne 26700
intro 26701
intro 26702
gen 26703
mp 26677 2198 26704
mp 108 26705 22125
intro 26706
mp 26680 26685 26707
intro 26708
mp 26683 26684 26709
intro 26710
mp 26669 26670 26711
= 11 257
imp 26713 95
all 26714
imp 26715 95
imp 26716 683
imp 644 26717
all 26718
imp 900 95
imp 26719 26720
imp 26721 95
imp 26722 95
imp 644 26723
imp 26724 95
imp 26725 95
all 26726
imp 26727 95
* 8 174
= 275 26729
imp 26730 95
all 26731
imp 26732 95
* 20 235
= 65 26734
imp 26735 95
all 26736
imp 26737 95
imp 26641 26738
imp 644 26739
all 26740
= 119 26729
imp 26742 95
all 26743
imp 26744 95
imp 26745 95
imp 26741 26746
imp 26747 95
imp 26748 95
imp 26733 26749
imp 26750 95
spec 26726 26318 2198
= 275 174
imp 26753 95
all 26754
imp 26755 95
spec 651 0 2198
spec 650 9 26757
mp 644 26758 2198
spec 279 8 2198
mp 26756 26759 26760
mp 26733 2198 26761
= 0 174
imp 26763 95
= 76 118
imp 26765 95
all 26766
imp 26767 95
= 76 154
imp 26769 95
all 26770
imp 26771 95
imp 26768 26772
spec 664 0 2198
spec 663 8 26774
spec 26773 174 26775
imp 724 772
imp 644 26777
spec 26778 0 2198
mp 644 26779 2198
spec 666 20 24557
spec 215 174 24555
mp 26641 26782 2198
mp 26764 26783 2198
mp 284 26781 26784
mp 679 26780 26785
mp 683 26776 26786
mp 26738 2198 26787
intro 26788
= 70 26729
spec 26736 8 2198
= 15834 26734
subst 19247 0 174 2198 18469
* 0 235
= 285 26794
spec 72 174 2198
spec 26795 8 26796
subst 26792 174 0 26793 26797
mp 26790 26791 26798
intro 26799
mp 26738 2198 26800
intro 26801
mp 26764 26789 26802
intro 26803
dne 26804
intro 26805
intro 26806
gen 26807
mp 26741 2198 26808
= 11 26729
imp 26810 95
all 26811
imp 26812 95
spec 21296 0 21297
spec 22303 26318 26814
mp 127 26815 2198
spec 674 0 2198
spec 673 9 26817
mp 26756 26818 26760
mp 26813 26816 26819
mp 26745 26809 26820
intro 26821
mp 26748 26762 26822
intro 26823
mp 26751 26752 26824
intro 26825
intro 26826
mp 127 2198 2198
intro 26828
intro 26829
mp 688 2198 26830
intro 26831
dne 26832
mp 127 26827 26833
intro 26834
mp 686 2198 2198
intro 26836
intro 26837
mp 688 2198 26838
intro 26839
dne 26840
mp 686 26835 26841
intro 26842
mp 689 2198 2198
intro 26844
intro 26845
mp 691 2198 26846
intro 26847
dne 26848
mp 689 26843 26849
intro 26850
mp 691 2198 21456
intro 26852
dne 26853
mp 644 26851 26854
intro 26855
mp 692 26856 2198
mp 26728 2198 26857
intro 26858
gen 26859
mp 694 2198 26860
intro 26861
dne 26862
intro 26863
gen 26864
mp 26654 26712 26865
gen 26866
mp 697 26637 26867
intro 26868
+ 19237 0
= 26870 75
imp 26871 95
all 26872
imp 26873 95
= 28 19237
imp 26875 95
all 26876
imp 26877 95
= 119 18700
imp 26879 95
all 26880
imp 26881 95
+ 18700 0
= 26883 8
imp 26884 95
all 26885
imp 26886 95
imp 26887 127
imp 26882 26888
spec 22304 3820 22305
spec 26889 65 26890
= 8 3820
imp 20391 127
spec 116 8 2198
spec 26893 3820 26894
= 0 19237
refl 3820
law 26897
subst 26896 3820 8 22844 26898
mp 26892 26895 26899
mp 26878 26891 26900
= 26883 154
imp 26902 95
all 26903
imp 26904 95
imp 644 26905
imp 19141 26906
= 153 15977
imp 26908 95
all 26909
imp 26910 95
imp 114 26911
imp 18967 26912
all 26913
= 17329 118
imp 26915 95
all 26916
imp 26917 95
* 334 20
+ 26919 0
= 26920 154
imp 26921 95
all 26922
imp 26923 95
imp 114 26924
imp 26918 26925
all 26926
all 26927
spec 163 8 2198
spec 26928 8 26929
spec 26914 57 26930
spec 26907 0 26931
mp 19131 26932 21489
mp 644 26933 2198
mp 26874 26901 26934
intro 26935
gen 26936
gen 26937
mp 675 26869 26938
intro 26939
+ 18733 0
= 26941 17097
imp 26942 95
all 26943
imp 26944 95
= 17381 21
imp 26946 95
all 26947
imp 26948 95
imp 26949 22301
all 26950
spec 172 8 2198
spec 26951 0 26952
spec 170 57 26953
= 175 17097
imp 26955 95
all 26956
imp 26957 95
= 26941 174
imp 26959 95
all 26960
imp 26961 95
+ 17958 0
= 26963 235
imp 26964 95
all 26965
imp 26966 95
= 26963 8
imp 26968 95
all 26969
imp 26970 95
imp 2618 26971
imp 26967 26972
+ 17960 0
= 26974 20
imp 26975 95
all 26976
imp 26977 95
= 26974 8
imp 26979 95
all 26980
imp 26981 95
imp 114 26982
imp 26978 26983
all 26984
spec 131 17097 2198
spec 26985 9 26986
spec 26973 1167 26987
= 17097 9
imp 19476 26971
spec 116 17097 2198
spec 26990 9 26991
refl 9
law 26993
subst 26763 9 3887 19489 26994
subst 19476 3887 9 26995 19474
mp 26989 26992 26996
mp 26962 26988 26997
= 10 17097
imp 26999 95
all 27000
imp 27001 95
= 236 174
imp 27003 95
all 27004
imp 27005 95
imp 192 2618
imp 27006 27007
spec 19720 199 19721
spec 27008 1167 27009
mp 179 27010 2198
imp 17679 192
spec 116 199 2198
spec 27012 1167 27013
mp 1168 27014 17699
mp 27002 27011 27015
mp 26958 26998 27016
mp 26945 26954 27017
intro 27018
gen 27019
gen 27020
mp 668 26940 27021
intro 27022
= 15978 709
imp 27024 95
all 27025
imp 27026 95
* 118 70
= 27028 75
spec 27025 70 2198
* 133 15835
= 27031 0
* 653 8
* 15977 20
= 27034 15834
refl 27033
law 27036
subst 27035 653 20 2198 27037
= 0 27034
spec 18158 8 18215
subst 27039 27033 27028 27040 27037
subst 27032 27033 75 27038 27041
mp 27029 27030 27042
intro 27043
mp 27027 2198 27044
intro 27045
gen 27046
mp 656 2198 27047
intro 27048
dne 27049
intro 27050
gen 27051
gen 27052
gen 27053
mp 665 27023 27054
intro 27055
+ 17138 0
= 27057 75
imp 27058 95
all 27059
imp 27060 95
= 275 17138
imp 27062 95
all 27063
imp 27064 95
= 27057 8
imp 27066 95
all 27067
imp 27068 95
imp 27069 644
imp 27065 27070
spec 26693 17138 26694
spec 27071 65 27072
= 57 17138
imp 3019 644
spec 116 57 2198
spec 27075 17138 27076
= 0 17138
refl 17138
law 27079
subst 27078 17138 57 17149 27080
mp 27074 27077 27081
mp 27065 27073 27082
= 27057 154
imp 27084 95
all 27085
imp 27086 95
imp 644 27087
imp 834 27088
= 22358 15977
imp 27090 95
all 27091
imp 27092 95
imp 114 27093
imp 720 27094
all 27095
spec 22373 8 22374
spec 27096 57 27097
spec 27089 0 27098
mp 640 27099 2198
mp 644 27100 2198
mp 27061 27083 27101
intro 27102
intro 27103
gen 27104
gen 27105
mp 652 27056 27106
intro 27107
= 258 18489
imp 27109 95
all 27110
imp 27111 95
+ 18494 133
= 20 27113
imp 27114 95
all 27115
imp 27116 95
imp 27117 95
imp 27112 27118
imp 27119 95
imp 27120 95
imp 18486 27121
imp 27122 95
imp 27123 95
imp 434 27124
imp 27125 95
imp 27126 95
all 27127
imp 27128 95
imp 27129 95
all 27130
imp 27131 95
imp 18514 110
imp 27132 27133
all 27134
all 27135
imp 634 27136
all 27137
imp 559 461
all 27139
all 27140
= 258 421
imp 27142 95
all 27143
imp 27144 95
+ 426 133
= 20 27146
imp 27147 95
all 27148
imp 27149 95
imp 27150 95
imp 27145 27151
imp 27152 95
imp 27153 95
imp 27141 27154
imp 27155 95
imp 27156 95
imp 434 27157
imp 27158 95
imp 27159 95
all 27160
imp 27161 95
imp 27162 95
all 27163
imp 27164 95
imp 27141 591
imp 27166 95
imp 27167 95
imp 434 27168
imp 27169 95
imp 27170 95
all 27171
imp 27172 95
imp 27173 95
all 27174
imp 27175 95
imp 27176 110
imp 27165 27177
all 27178
all 27179
ind 634
imp 559 513
all 27182
all 27183
imp 27184 591
imp 27185 95
imp 27186 95
imp 434 27187
imp 27188 95
imp 27189 95
all 27190
imp 27191 95
imp 27192 95
all 27193
imp 27194 95
imp 27195 603
spec 605 20 2198
spec 27196 0 27197
mp 27176 27198 2198
subst 19247 0 57 27199 18469
spec 27196 8 27197
mp 27165 27201 2198
subst 20391 57 0 27200 27202
intro 27203
intro 27204
gen 27205
gen 27206
mp 27180 27181 27207
= 20 17657
imp 27209 95
imp 18564 27210
imp 27211 95
imp 27212 95
all 27213
= 236 19785
imp 27215 95
all 27216
imp 27217 95
+ 19790 118
= 20 27219
imp 27220 95
all 27221
imp 27222 95
imp 27223 95
imp 27218 27224
imp 27225 95
imp 27226 95
imp 19779 27227
imp 27228 95
imp 27229 95
imp 434 27230
imp 27231 95
imp 27232 95
all 27233
imp 27234 95
imp 27235 95
all 27236
imp 27237 95
imp 2901 18602
all 27239
all 27240
= 236 2924
imp 27242 95
all 27243
imp 27244 95
+ 2929 118
= 20 27246
imp 27247 95
all 27248
imp 27249 95
imp 27250 95
imp 27245 27251
imp 27252 95
imp 27253 95
imp 27241 27254
imp 27255 95
imp 27256 95
imp 434 27257
imp 27258 95
imp 27259 95
all 27260
imp 27261 95
imp 27262 95
all 27263
imp 27264 95
imp 27265 18619
imp 27266 95
imp 27267 95
all 27268
imp 27269 95
imp 27238 27270
imp 440 18602
all 27272
all 27273
imp 27274 481
imp 27275 95
imp 27276 95
imp 434 27277
imp 27278 95
imp 27279 95
all 27280
imp 27281 95
imp 27282 95
all 27283
imp 27284 95
imp 496 19947
all 27286
all 27287
imp 27288 532
imp 27289 95
imp 27290 95
imp 434 27291
imp 27292 95
imp 27293 95
all 27294
imp 27295 95
imp 27296 95
all 27297
imp 27298 95
= 8 22981
imp 27300 95
imp 27299 27301
imp 27302 95
imp 27303 95
all 27304
imp 27305 95
imp 27285 27306
all 27307
spec 554 118 2198
spec 27308 20 27309
spec 27271 8 27310
mp 27132 27311 2198
= 20 18617
imp 27313 95
imp 27265 27314
imp 27315 95
imp 27316 95
all 27317
= 258 19785
imp 27319 95
all 27320
imp 27321 95
+ 19790 133
= 20 27323
imp 27324 95
all 27325
imp 27326 95
imp 27327 95
imp 27322 27328
imp 27329 95
imp 27330 95
imp 19779 27331
imp 27332 95
imp 27333 95
imp 434 27334
imp 27335 95
imp 27336 95
all 27337
imp 27338 95
imp 27339 95
all 27340
imp 27341 95
imp 19851 95
imp 19898 27343
imp 27344 95
imp 27345 95
imp 434 27346
imp 27347 95
imp 27348 95
all 27349
imp 27350 95
imp 27351 95
all 27352
imp 27353 95
imp 2954 19947
all 27355
all 27356
imp 27357 2974
imp 27358 95
imp 27359 95
imp 434 27360
imp 27361 95
imp 27362 95
all 27363
imp 27364 95
imp 27365 95
all 27366
imp 27367 95
imp 27368 27301
imp 27369 95
imp 27370 95
all 27371
imp 27372 95
imp 27354 27373
imp 440 19947
all 27375
all 27376
imp 27377 481
imp 27378 95
imp 27379 95
imp 434 27380
imp 27381 95
imp 27382 95
all 27383
imp 27384 95
imp 27385 95
all 27386
imp 27387 95
* 8 20228
s 27389
+ 27390 0
= 27391 447
imp 27392 95
all 27393
imp 27394 95
+ 452 27389
= 133 27396
imp 27397 95
all 27398
imp 27399 95
imp 27400 95
imp 27395 27401
imp 27402 95
imp 322 27403
imp 496 27404
all 27405
all 27406
imp 27407 532
imp 27408 95
imp 27409 95
imp 434 27410
imp 27411 95
imp 27412 95
all 27413
imp 27414 95
imp 27415 95
all 27416
imp 27417 95
= 8 25386
imp 27419 95
imp 27418 27420
imp 27421 95
imp 27422 95
all 27423
imp 27424 95
imp 27388 27425
all 27426
spec 554 133 2198
spec 27427 118 27428
spec 27374 8 27429
mp 27342 27430 2198
= 118 20
= 22680 0
mp 27313 2198 2198
intro 27434
intro 27435
mp 27315 2198 27436
intro 27437
dne 27438
subst 19426 20 18617 27439 19428
= 22680 22981
= 258 2924
imp 27442 95
all 27443
imp 27444 95
+ 2929 133
= 20 27446
imp 27447 95
all 27448
imp 27449 95
imp 27450 95
imp 27445 27451
imp 27452 95
imp 27453 95
imp 27241 27454
imp 27455 95
imp 27456 95
imp 434 27457
imp 27458 95
imp 27459 95
all 27460
imp 27461 95
imp 27462 95
all 27463
imp 27464 95
= 17997 2960
imp 27466 95
all 27467
imp 27468 95
+ 2965 334
= 20 27470
imp 27471 95
all 27472
imp 27473 95
imp 27474 95
imp 27469 27475
imp 27476 95
imp 27477 95
imp 27357 27478
imp 27479 95
imp 27480 95
imp 434 27481
imp 27482 95
imp 27483 95
all 27484
imp 27485 95
imp 27486 95
all 27487
imp 27488 95
imp 27368 20391
imp 27489 27490
= 175 19931
imp 27492 95
all 27493
imp 27494 95
imp 27495 27404
all 27496
all 27497
* 19852 8
s 27499
= 258 27500
imp 27501 95
all 27502
imp 27503 95
* 0 27500
+ 27505 133
= 20 27506
imp 27507 95
all 27508
imp 27509 95
imp 27510 95
imp 27504 27511
imp 27512 95
imp 27513 95
imp 27498 27514
imp 27515 95
imp 27516 95
imp 434 27517
imp 27518 95
imp 27519 95
all 27520
imp 27521 95
imp 27522 95
all 27523
imp 27524 95
= 236 27500
imp 27526 95
all 27527
imp 27528 95
+ 27505 118
= 20 27530
imp 27531 95
all 27532
imp 27533 95
imp 27534 95
imp 27529 27535
imp 27536 95
imp 27537 95
imp 27498 27538
imp 27539 95
imp 27540 95
imp 434 27541
imp 27542 95
imp 27543 95
all 27544
imp 27545 95
imp 27546 95
all 27547
imp 27548 95
imp 27549 110
imp 27525 27550
all 27551
spec 27552 8 2198
spec 27491 0 27553
= 118 1067
imp 27555 95
imp 27465 27556
mp 27465 2198 2198
intro 27558
intro 27559
mp 27557 2198 27560
intro 27561
dne 27562
mp 27465 27554 27563
mp 27265 2198 2198
intro 27565
intro 27566
mp 27315 2198 27567
intro 27568
dne 27569
mp 27265 27564 27570
refl 1067
law 27572
subst 27441 8 0 27571 27573
subst 27433 18617 20 27440 27574
mp 27555 2198 2198
intro 27576
intro 27577
mp 27557 2198 27578
intro 27579
dne 27580
subst 18928 1067 20 27575 27581
mp 27432 2198 27582
intro 27583
gen 27584
mp 27318 27431 27585
intro 27586
dne 27587
mp 40 2198 27588
intro 27589
gen 27590
mp 27214 27312 27591
intro 27592
dne 27593
intro 27594
intro 27595
gen 27596
gen 27597
intro 27598
gen 27599
mp 27138 27208 27600
gen 27601
mp 636 27108 27602
intro 27603
= 8 57
= 20 57
= 258 20061
imp 27607 95
all 27608
imp 27609 95
+ 20066 133
= 118 27611
imp 27612 95
all 27613
imp 27614 95
imp 27615 95
imp 27610 27616
imp 27617 95
= 118 0
imp 20074 27619
imp 27618 27620
= 175 20025
imp 27622 95
all 27623
imp 27624 95
+ 20030 20
= 133 27626
imp 27627 95
all 27628
imp 27629 95
imp 27630 95
imp 27625 27631
imp 27632 95
= 10 20025
imp 27634 95
all 27635
imp 27636 95
+ 20030 8
= 133 27638
imp 27639 95
all 27640
imp 27641 95
imp 27642 95
imp 27637 27643
imp 27644 95
imp 27645 110
imp 27633 27646
all 27647
= 435 392
imp 27649 95
all 27650
imp 27651 95
imp 27652 95
imp 390 27653
imp 27654 95
= 435 404
imp 27656 95
all 27657
imp 27658 95
imp 27659 95
imp 403 27660
imp 27661 95
imp 27662 110
imp 27655 27663
all 27664
all 27665
all 27666
spec 417 8 2198
spec 27667 0 27668
spec 415 1 27669
spec 27648 20 27670
spec 27621 57 27671
mp 590 27672 2198
mp 434 27673 2198
intro 27674
mp 590 2198 2198
intro 27676
intro 27677
mp 592 2198 27678
intro 27679
dne 27680
mp 590 27675 27681
intro 27682
mp 578 2198 2198
intro 27684
intro 27685
mp 592 2198 27686
intro 27687
dne 27688
mp 578 27683 27689
intro 27690
mp 593 2198 2198
intro 27692
intro 27693
mp 595 2198 27694
intro 27695
dne 27696
mp 593 27691 27697
intro 27698
mp 595 2198 20713
intro 27700
dne 27701
mp 434 27699 27702
intro 27703
mp 596 27704 2198
mp 27606 2198 27705
intro 27706
gen 27707
mp 598 2198 27708
intro 27709
dne 27710
mp 27605 2198 27711
intro 27712
gen 27713
mp 601 2198 27714
intro 27715
dne 27716
intro 27717
gen 27718
gen 27719
mp 606 27604 27720
intro 27721
imp 27214 95
= 118 18617
imp 27724 95
imp 27265 27725
imp 27726 95
imp 27727 95
all 27728
imp 27729 95
s 25764
= 10 27731
imp 27732 95
all 27733
imp 27734 95
* 0 27731
+ 27736 8
= 118 27737
imp 27738 95
all 27739
imp 27740 95
imp 27741 95
imp 27735 27742
imp 27743 95
imp 27744 95
all 27745
imp 19995 95
all 27747
imp 27748 95
all 27749
spec 332 8 2198
spec 27750 0 27751
spec 330 118 27752
= 133 22981
imp 27754 95
imp 27368 27755
imp 27756 95
imp 27757 95
all 27758
imp 27759 95
spec 27758 0 2198
= 133 427
imp 27762 95
all 27763
imp 27764 95
imp 27765 95
imp 425 27766
imp 27767 95
= 435 315
imp 27769 95
all 27770
imp 27771 95
imp 27772 95
imp 304 27773
imp 27774 95
= 435 18526
imp 27776 95
all 27777
imp 27778 95
imp 27779 95
imp 18525 27780
imp 27781 95
imp 27775 27782
imp 18518 27783
all 27784
all 27785
= 175 18539
imp 27787 95
all 27788
imp 27789 95
+ 18544 20
= 133 27791
imp 27792 95
all 27793
imp 27794 95
imp 27795 95
imp 27790 27796
imp 27797 95
imp 27798 95
imp 27786 27799
imp 27800 95
imp 27801 95
imp 27768 27802
imp 27803 95
imp 27804 95
all 27805
imp 27806 95
spec 27263 20 2198
= 419 20061
imp 27809 95
all 27810
imp 27811 95
+ 20066 57
= 118 27813
imp 27814 95
all 27815
imp 27816 95
imp 27817 95
imp 27812 27818
imp 27819 95
* 445 133
s 27821
= 500 27822
imp 27823 95
all 27824
imp 27825 95
* 0 27822
+ 27827 498
= 334 27828
imp 27829 95
all 27830
imp 27831 95
imp 27832 95
imp 27826 27833
imp 27834 95
imp 1010 27835
imp 496 27836
all 27837
all 27838
imp 27839 27745
imp 27840 95
imp 27841 95
imp 27820 27842
imp 27843 95
spec 27805 8 2198
mp 27820 2198 2198
= 236 2958
imp 27847 95
all 27848
imp 27849 95
* 20105 334
s 27851
= 18521 27852
imp 27853 95
all 27854
imp 27855 95
* 0 27852
+ 27857 18519
= 435 27858
imp 27859 95
all 27860
imp 27861 95
imp 27862 95
imp 27856 27863
imp 27864 95
imp 20823 27865
imp 27850 27866
* 445 435
s 27868
= 18589 27869
imp 27870 95
all 27871
imp 27872 95
* 0 27869
+ 27874 18587
= 441 27875
imp 27876 95
all 27877
imp 27878 95
imp 27879 95
imp 27873 27880
imp 27881 95
imp 867 27882
imp 19856 27883
all 27884
spec 27885 8 2198
spec 27867 0 27886
= 18992 2922
imp 27888 95
all 27889
imp 27890 95
imp 21064 2618
imp 21335 27892
spec 19720 435 19721
spec 27893 436 27894
mp 496 27895 2198
spec 108 435 2198
mp 27891 27896 27897
mp 18483 27887 27898
mp 1010 27899 2198
intro 27900
intro 27901
gen 27902
gen 27903
mp 27839 2198 27904
mp 27744 27905 2198
intro 27906
mp 27841 27846 27907
intro 27908
mp 27844 27845 27909
intro 27910
mp 27807 27808 27911
intro 27912
mp 27265 2198 27913
* 18487 20
s 27915
= 562 27916
imp 27917 95
all 27918
imp 27919 95
* 0 27916
+ 27921 560
= 118 27922
imp 27923 95
all 27924
imp 27925 95
imp 27926 95
imp 27920 27927
imp 27928 95
= 258 27916
imp 27930 95
all 27931
imp 27932 95
+ 27921 133
= 118 27934
imp 27935 95
all 27936
imp 27937 95
imp 27938 95
imp 27933 27939
imp 27940 95
* 19783 118
s 27942
= 17997 27943
imp 27944 95
all 27945
imp 27946 95
* 0 27943
+ 27948 334
= 133 27949
imp 27950 95
all 27951
imp 27952 95
imp 27953 95
imp 27947 27954
imp 27955 95
= 10 27943
imp 27957 95
all 27958
imp 27959 95
+ 27948 8
= 133 27961
imp 27962 95
all 27963
imp 27964 95
imp 27965 95
imp 27960 27966
imp 27967 95
imp 27968 18928
imp 27956 27969
* 19836 133
s 27971
= 175 27972
imp 27973 95
all 27974
imp 27975 95
* 0 27972
+ 27977 20
= 334 27978
imp 27979 95
all 27980
imp 27981 95
imp 27982 95
imp 27976 27983
imp 27984 95
= 10 27972
imp 27986 95
all 27987
imp 27988 95
+ 27977 8
= 334 27990
imp 27991 95
all 27992
imp 27993 95
imp 27994 95
imp 27989 27995
imp 27996 95
imp 27997 110
imp 27985 27998
all 27999
imp 20823 110
imp 20811 28001
all 28002
all 28003
= 441 392
imp 28005 95
all 28006
imp 28007 95
imp 28008 95
imp 390 28009
imp 28010 95
= 441 404
imp 28012 95
all 28013
imp 28014 95
imp 28015 95
imp 403 28016
imp 28017 95
imp 28018 110
imp 28011 28019
all 28020
all 28021
all 28022
spec 417 20 2198
spec 28023 8 28024
spec 28004 257 28025
spec 28000 118 28026
spec 27970 18617 28027
mp 27941 28028 2198
= 17997 335
imp 28030 95
all 28031
imp 28032 95
= 2921 436
imp 28034 95
all 28035
imp 28036 95
* 436 118
s 28038
= 10 28039
imp 28040 95
all 28041
imp 28042 95
* 0 28039
+ 28044 8
= 133 28045
imp 28046 95
all 28047
imp 28048 95
imp 28049 95
imp 28043 28050
imp 28051 95
= 444 27943
imp 28053 95
all 28054
imp 28055 95
+ 27948 442
= 133 28057
imp 28058 95
all 28059
imp 28060 95
imp 28061 95
imp 28056 28062
imp 28063 95
imp 28052 28064
imp 28037 28065
imp 18483 27836
all 28067
spec 28068 133 2198
spec 28066 0 28069
spec 98 257 2198
mp 28033 28070 28071
mp 27744 28072 2198
mp 27929 28029 28073
mp 27724 27914 28074
intro 28075
mp 27727 27761 28076
intro 28077
mp 27760 2198 28078
intro 28079
gen 28080
mp 27746 27753 28081
intro 28082
dne 28083
intro 28084
mp 480 2198 2198
intro 28086
intro 28087
mp 482 2198 28088
intro 28089
dne 28090
mp 480 28085 28091
intro 28092
mp 464 2198 2198
intro 28094
intro 28095
mp 482 2198 28096
intro 28097
dne 28098
mp 464 28093 28099
intro 28100
mp 483 2198 2198
intro 28102
intro 28103
mp 485 2198 28104
intro 28105
dne 28106
mp 483 28101 28107
intro 28108
mp 485 2198 20713
intro 28110
dne 28111
mp 434 28109 28112
intro 28113
mp 486 28114 2198
mp 27730 2198 28115
intro 28116
gen 28117
mp 488 2198 28118
intro 28119
dne 28120
mp 27723 2198 28121
intro 28122
gen 28123
mp 491 2198 28124
intro 28125
dne 28126
intro 28127
gen 28128
gen 28129
gen 28130
mp 555 27722 28131
intro 28132
+ 811 8
= 28134 334
imp 28135 95
all 28136
imp 28137 95
imp 28138 95
imp 403 28139
imp 28140 95
+ 811 20
= 28142 334
imp 28143 95
all 28144
imp 28145 95
imp 28146 95
imp 390 28147
imp 28148 95
+ 22399 118
= 28150 435
imp 28151 95
all 28152
imp 28153 95
imp 28154 95
imp 22219 28155
imp 28156 95
= 10 21568
imp 28158 95
all 28159
imp 28160 95
+ 22399 8
= 28162 435
imp 28163 95
all 28164
imp 28165 95
imp 28166 95
imp 28161 28167
imp 28168 95
imp 28169 20391
imp 28157 28170
+ 22411 20
= 28172 441
imp 28173 95
all 28174
imp 28175 95
imp 28176 95
imp 21603 28177
imp 28178 95
= 10 21599
imp 28180 95
all 28181
imp 28182 95
+ 22411 8
= 28184 441
imp 28185 95
all 28186
imp 28187 95
imp 28188 95
imp 28183 28189
imp 28190 95
imp 28191 110
imp 28179 28192
all 28193
= 359 497
imp 28195 95
all 28196
imp 28197 95
imp 28198 95
imp 358 28199
imp 28200 95
= 286 497
imp 28202 95
all 28203
imp 28204 95
imp 28205 95
imp 284 28206
imp 28207 95
imp 28208 110
imp 28201 28209
all 28210
all 28211
spec 378 133 2198
spec 28212 299 28213
spec 28194 8 28214
spec 28171 0 28215
+ 21573 8
= 435 28217
imp 28218 95
all 28219
imp 28220 95
imp 28221 95
imp 28161 28222
imp 28223 95
imp 28224 28169
+ 22433 8
= 28226 441
imp 28227 95
all 28228
imp 28229 95
imp 28230 95
imp 858 28231
imp 28232 95
imp 867 28233
all 28234
= 497 315
imp 28236 95
all 28237
imp 28238 95
imp 28239 95
imp 304 28240
imp 28241 95
= 306 497
imp 28243 95
all 28244
imp 28245 95
imp 28246 95
imp 304 28247
imp 28248 95
imp 28242 28249
all 28250
all 28251
spec 383 133 2198
spec 28252 118 28253
spec 28235 20 28254
spec 28225 8 28255
mp 399 28256 2198
mp 28149 28216 28257
spec 28225 0 28255
mp 411 28259 2198
mp 28141 28258 28260
intro 28261
intro 28262
gen 28263
gen 28264
gen 28265
gen 28266
gen 28267
mp 418 28133 28268
intro 28269
mp 304 2198 2198
intro 28271
intro 28272
mp 321 2198 28273
intro 28274
dne 28275
mp 304 2198 28276
spec 28144 0 2198
+ 22238 20
= 28279 0
= 28279 45
= 811 391
spec 72 300 2198
spec 28282 0 28283
refl 306
law 28285
subst 28281 305 314 28284 28286
subst 28280 315 133 22158 28287
mp 307 28278 28288
intro 28289
mp 28146 2198 28290
intro 28291
gen 28292
mp 318 22148 28293
intro 28294
dne 28295
mp 310 28277 28296
intro 28297
intro 28298
gen 28299
gen 28300
gen 28301
gen 28302
mp 384 28270 28303
intro 28304
imp 345 95
all 28306
+ 340 20
= 341 28308
= 17351 17584
= 133 118
imp 28310 28311
= 22984 16
= 334 8
imp 28313 28314
all 28315
spec 49 118 2198
spec 28316 20 28317
spec 28312 340 28318
+ 25764 133
= 28320 0
= 435 0
+ 25375 118
+ 25764 118
= 28323 28324
imp 679 20391
imp 127 28326
spec 220 8 2198
spec 28327 0 28328
= 236 335
imp 28330 95
all 28331
imp 28332 95
= 258 436
imp 28334 95
all 28335
imp 28336 95
+ 517 118
= 28338 435
+ 25375 133
= 28340 435
imp 28341 210
imp 28339 28342
imp 28337 28343
= 17997 2922
imp 28345 95
all 28346
imp 28347 95
+ 18538 133
= 28349 441
* 436 0
+ 28351 334
= 28352 441
imp 28353 210
imp 28350 28354
imp 28348 28355
all 28356
= 2921 2958
imp 28358 95
all 28359
imp 28360 95
+ 2923 334
= 28362 497
* 2922 0
+ 28364 20
= 28365 497
imp 28366 210
imp 28363 28367
imp 28361 28368
all 28369
all 28370
= 258 19852
imp 28372 95
all 28373
imp 28374 95
+ 2959 118
= 28376 986
* 2958 0
+ 28378 20
= 28379 986
imp 28380 210
imp 28377 28381
imp 28375 28382
all 28383
all 28384
all 28385
= 341 2950
= 344 2950
imp 28388 210
imp 28387 28389
imp 339 28390
all 28391
all 28392
all 28393
all 28394
spec 353 334 2198
spec 28395 133 28396
spec 28386 20 28397
spec 28371 118 28398
spec 28357 0 28399
spec 28344 8 28400
mp 28333 28401 2198
mp 345 28402 2198
mp 342 28403 2198
mp 114 28329 28404
= 17997 436
imp 28406 95
all 28407
imp 28408 95
= 28320 435
= 28323 435
imp 28411 679
imp 28410 28412
imp 28409 28413
= 2921 2922
imp 28415 95
all 28416
imp 28417 95
+ 18538 334
= 28419 441
+ 28351 133
= 28421 441
imp 28422 210
imp 28420 28423
imp 28418 28424
all 28425
= 18021 2958
imp 28427 95
all 28428
imp 28429 95
+ 2923 435
= 28431 497
imp 28432 28367
imp 28430 28433
all 28434
all 28435
spec 28386 118 28397
spec 28436 20 28437
spec 28426 8 28438
spec 28414 0 28439
mp 339 28440 2198
mp 342 28441 2198
mp 345 28442 2198
mp 210 28405 28443
subst 19197 8 0 28444 19199
subst 19247 0 8 28445 18469
refl 28308
law 28447
subst 28325 8 0 28446 28448
= 0 28338
refl 344
law 28451
subst 28450 344 334 2198 28452
subst 28322 344 28308 28449 28453
subst 28321 334 28308 28454 2198
mp 28309 28319 28455
mp 27432 2198 28456
intro 28457
gen 28458
mp 28307 2198 28459
intro 28460
dne 28461
mp 40 2198 28462
intro 28463
gen 28464
mp 362 2198 28465
intro 28466
dne 28467
intro 28468
mp 370 2198 2198
intro 28470
intro 28471
mp 372 2198 28472
intro 28473
dne 28474
mp 370 28469 28475
intro 28476
mp 284 2198 2198
intro 28478
intro 28479
mp 372 2198 28480
intro 28481
dne 28482
mp 284 28477 28483
intro 28484
mp 373 28485 2198
intro 28486
mp 363 2198 2198
intro 28488
intro 28489
mp 365 2198 28490
intro 28491
dne 28492
mp 363 28487 28493
intro 28494
mp 358 2198 2198
intro 28496
intro 28497
mp 365 2198 28498
intro 28499
dne 28500
mp 358 28495 28501
intro 28502
mp 366 28503 2198
intro 28504
intro 28505
gen 28506
gen 28507
gen 28508
gen 28509
mp 379 28305 28510
intro 28511
s 28320
+ 28513 0
= 28514 28320
imp 28515 95
all 28516
imp 28517 95
spec 187 341 2198
+ 28338 0
= 28520 28320
imp 28521 95
all 28522
imp 28523 95
= 28514 28338
imp 28525 95
all 28526
imp 28527 95
+ 28038 334
s 28529
+ 28530 0
+ 18012 133
= 28531 28532
imp 28533 95
all 28534
imp 28535 95
+ 28532 0
= 28537 8
imp 28538 95
all 28539
imp 28540 95
= 28531 8
imp 28542 95
all 28543
imp 28544 95
imp 28541 28545
imp 28536 28546
* 2922 133
+ 28548 435
s 28549
+ 28550 0
= 28551 20
imp 28552 95
all 28553
imp 28554 95
= 28551 8
imp 28556 95
all 28557
imp 28558 95
imp 114 28559
imp 28555 28560
all 28561
s 341
spec 131 28563 2198
spec 28562 344 28564
spec 28547 341 28565
+ 25764 335
+ 28567 0
= 28568 28338
imp 28569 95
all 28570
imp 28571 95
= 28514 28567
imp 28573 95
all 28574
imp 28575 95
+ 28038 436
= 28531 28577
imp 28578 95
all 28579
imp 28580 95
+ 28577 0
= 28582 8
imp 28583 95
all 28584
imp 28585 95
imp 28586 28545
imp 28581 28587
+ 340 257
spec 28562 28589 28564
spec 28588 344 28590
+ 25764 257
+ 28592 0
= 28593 28567
imp 28594 95
all 28595
imp 28596 95
= 28514 28592
imp 28598 95
all 28599
imp 28600 95
+ 28038 335
= 28531 28602
imp 28603 95
all 28604
imp 28605 95
+ 28602 0
= 28607 8
imp 28608 95
all 28609
imp 28610 95
imp 28611 28545
imp 28606 28612
+ 340 235
spec 28562 28614 28564
spec 28613 28589 28615
= 28563 28614
= 28513 0
imp 28618 28545
spec 116 28563 2198
spec 28619 28614 28620
= 0 28592
addS 340 118
law 28623
refl 28614
law 28625
subst 28622 28614 28563 28624 28626
mp 28617 28621 28627
mp 28601 28616 28628
+ 25764 0
= 28630 25764
imp 28631 95
all 28632
imp 28633 95
+ 28038 0
= 28635 28038
imp 28636 95
all 28637
imp 28638 95
= 17997 8
imp 28640 95
all 28641
imp 28642 95
+ 28038 8
= 28607 28644
imp 28645 95
all 28646
imp 28647 95
imp 28643 28648
imp 28639 28649
+ 28548 0
= 28651 28548
imp 28652 95
all 28653
imp 28654 95
+ 28548 20
+ 28656 0
+ 28548 8
= 28657 28658
imp 28659 95
all 28660
imp 28661 95
imp 114 28662
imp 28655 28663
all 28664
+ 20574 0
= 28666 118
imp 28667 95
all 28668
imp 28669 95
+ 20574 20
+ 28671 0
= 28672 141
imp 28673 95
all 28674
imp 28675 95
imp 114 28676
imp 28670 28677
all 28678
all 28679
spec 150 340 2198
spec 28680 340 28681
spec 28665 235 28682
spec 28650 257 28683
spec 98 340 2198
mp 28634 28684 28685
mp 339 28686 2198
mp 28597 28629 28687
mp 28576 28591 28688
+ 517 0
= 28690 28338
imp 28691 95
all 28692
imp 28693 95
= 28568 517
imp 28695 95
all 28696
imp 28697 95
= 28582 18012
imp 28699 95
all 28700
imp 28701 95
= 18013 8
imp 28703 95
all 28704
imp 28705 95
imp 28706 28586
imp 28702 28707
+ 28548 2922
+ 28709 0
= 28710 20
imp 28711 95
all 28712
imp 28713 95
= 28710 8
imp 28715 95
all 28716
imp 28717 95
imp 114 28718
imp 28714 28719
all 28720
spec 131 28589 2198
spec 28721 343 28722
spec 28708 344 28723
* 335 174
+ 28725 0
= 28726 517
imp 28727 95
all 28728
imp 28729 95
= 28568 28725
imp 28731 95
all 28732
imp 28733 95
* 436 235
= 28582 28735
imp 28736 95
all 28737
imp 28738 95
+ 28735 0
= 28740 8
imp 28741 95
all 28742
imp 28743 95
imp 28744 28586
imp 28739 28745
* 257 9
spec 28721 28747 28722
spec 28746 343 28748
= 28589 28747
= 28567 0
imp 28751 28586
spec 116 28589 2198
spec 28752 28747 28753
= 0 28725
mulS 257 8
law 28756
refl 28747
law 28758
subst 28755 28747 28589 28757 28759
mp 28750 28754 28760
mp 28734 28749 28761
= 28740 18538
imp 28763 95
all 28764
imp 28765 95
imp 2618 28766
imp 28037 28767
= 18021 2922
imp 28769 95
all 28770
imp 28771 95
= 18027 2923
imp 28773 95
all 28774
imp 28775 95
imp 114 28776
imp 28772 28777
all 28778
= 20473 118
imp 28780 95
all 28781
imp 28782 95
* 2958 20
+ 28784 0
= 28785 154
imp 28786 95
all 28787
imp 28788 95
imp 114 28789
imp 28783 28790
all 28791
all 28792
spec 163 257 2198
spec 28793 257 28794
spec 28779 9 28795
spec 28768 0 28796
mp 28033 28797 28071
mp 192 28798 2198
mp 28730 28762 28799
mp 28698 28724 28800
= 344 344
spec 28692 20 2198
mp 28802 28803 28452
intro 28804
mp 28694 28801 28805
mp 28572 28689 28806
mp 28528 28566 28807
= 344 341
= 28338 0
imp 28810 28541
spec 116 344 2198
spec 28811 341 28812
= 0 28320
refl 341
law 28815
subst 28814 341 334 2198 28816
subst 28810 334 341 28817 2198
mp 28809 28813 28818
mp 28524 28808 28819
mp 28518 28519 28820
intro 28821
imp 210 95
spec 227 0 2198
spec 226 8 28824
mp 28823 28825 2198
mp 192 28822 28826
intro 28827
dne 28828
intro 28829
intro 28830
intro 28831
gen 28832
gen 28833
gen 28834
gen 28835
gen 28836
gen 28837
mp 354 28512 28838
intro 28839
imp 313 95
all 28841
= 28134 20
imp 28843 95
all 28844
imp 28845 95
imp 28846 95
imp 403 28847
imp 28848 95
imp 28849 95
all 28850
imp 28851 95
* 199 8
spec 297 28853 2198
spec 28852 20 28854
imp 411 95
all 28856
imp 28857 95
spec 28856 0 2198
imp 28141 411
* 737 0
+ 28861 8
= 28862 435
imp 28863 95
all 28864
imp 28865 95
imp 28866 95
imp 19814 28867
imp 28868 95
imp 28869 19823
all 28870
= 306 441
imp 28872 95
all 28873
imp 28874 95
imp 28875 95
imp 304 28876
imp 28877 95
= 441 315
imp 28879 95
all 28880
imp 28881 95
imp 28882 95
imp 304 28883
imp 28884 95
imp 28878 28885
all 28886
all 28887
spec 326 118 2198
spec 28888 20 28889
spec 28871 8 28890
spec 28860 0 28891
mp 313 28892 2198
mp 322 28859 28893
intro 28894
mp 28858 2198 28895
intro 28896
gen 28897
mp 28842 28855 28898
intro 28899
dne 28900
gen 28901
gen 28902
gen 28903
mp 333 28840 28904
intro 28905
mp 312 2198 28273
intro 28907
dne 28908
mp 304 2198 28909
mp 310 2198 2198
intro 28911
intro 28912
mp 312 2198 28913
intro 28914
dne 28915
spec 394 0 2198
= 334 0
= 0 28279
subst 28919 306 133 2198 28286
subst 28918 306 315 28287 28920
mp 316 28917 28921
intro 28922
mp 396 2198 28923
intro 28924
gen 28925
mp 309 28916 28926
intro 28927
dne 28928
mp 319 28910 28929
intro 28930
intro 28931
gen 28932
gen 28933
gen 28934
gen 28935
mp 327 28906 28936
intro 28937
= 286 174
imp 28939 95
all 28940
imp 28941 95
imp 28942 95
imp 284 28943
imp 28944 95
imp 28945 95
all 28946
imp 28947 95
imp 296 28948
all 28949
= 10 174
imp 28951 95
all 28952
imp 28953 95
+ 25875 8
= 28955 1
imp 28956 95
all 28957
imp 28958 95
imp 28959 95
imp 28954 28960
imp 28961 95
imp 28962 95
all 28963
imp 28964 95
ind 296
+ 64 1
= 28967 1
imp 28968 95
all 28969
imp 28970 95
imp 28971 95
imp 279 28972
imp 28973 95
spec 28963 1 2198
* 199 1
+ 28976 1
= 28977 1
spec 28969 1 2198
* 9 1
+ 28980 1
= 28981 0
mul0 199
law 28983
add0 28976
law 28985
subst 28982 28976 1 28984 28986
mp 28978 28979 28987
intro 28988
mp 28971 26685 28989
intro 28990
mp 28974 28975 28991
intro 28992
mp 28965 28966 28993
+ 343 8
= 28995 235
imp 28996 95
all 28997
imp 28998 95
imp 28999 95
imp 24346 29000
imp 29001 95
imp 29002 95
all 29003
imp 29004 95
mp 290 2198 2198
intro 29006
intro 29007
mp 292 2198 29008
intro 29009
dne 29010
+ 25375 8
= 29012 257
imp 29013 95
all 29014
imp 29015 95
imp 29016 95
imp 24433 29017
imp 29018 95
imp 29019 95
all 29020
imp 29021 95
= 9 235
imp 29023 95
= 20100 257
imp 29025 95
all 29026
imp 29027 95
+ 343 174
= 29029 235
imp 29030 95
all 29031
imp 29032 95
imp 29033 95
imp 29028 29034
imp 29035 95
spec 29020 9 2198
imp 19473 95
= 20106 8
imp 29039 95
all 29040
imp 29041 95
imp 29038 29042
imp 2618 29043
spec 216 9 2198
spec 29044 235 29045
mp 21495 29046 2198
mp 29024 29047 2198
mp 29028 2198 29048
+ 285 9
= 29050 174
spec 29031 0 2198
+ 340 174
= 29053 0
s 286
s 28308
= 29056 199
refl 29055
law 29058
subst 29057 286 20 2198 29059
addS 285 8
law 29061
subst 29054 29055 174 29060 29062
mp 29051 29052 29063
intro 29064
mp 29033 29049 29065
intro 29066
mp 29036 29037 29067
intro 29068
mp 29022 2198 29069
intro 29070
+ 343 1
= 29072 235
imp 29073 95
all 29074
imp 29075 95
imp 29076 95
imp 22347 29077
imp 29078 95
spec 29020 1 2198
spec 279 118 2198
mp 22347 2198 29081
* 235 199
+ 29083 1
= 29084 174
spec 29074 199 2198
+ 28747 1
= 29087 0
+ 285 235
= 28589 0
+ 70 0
+ 70 174
= 29091 29092
= 0 257
subst 26763 9 235 2198 26994
refl 235
law 29096
subst 29094 235 9 29095 29097
+ 64 9
refl 29099
law 29100
subst 29093 9 235 29098 29101
subst 29090 29050 174 29063 29102
mulS 235 0
law 29104
add0 29083
law 29106
subst 29088 29083 29089 29105 29107
subst 29088 29089 174 29103 29108
mp 29085 29086 29109
intro 29110
mp 29076 29082 29111
intro 29112
mp 29079 29080 29113
intro 29114
mp 29022 2198 29115
intro 29116
mp 29024 29071 29117
intro 29118
dne 29119
mp 29022 2198 29120
intro 29121
gen 29122
mp 289 29011 29123
intro 29124
dne 29125
intro 29126
mp 292 2198 28480
intro 29128
dne 29129
mp 284 29127 29130
mp 29005 2198 29131
intro 29132
gen 29133
mp 295 2198 29134
intro 29135
dne 29136
intro 29137
gen 29138
mp 28950 28994 29139
gen 29140
mp 298 28938 29141
intro 29142
imp 103 279
spec 181 1 2198
spec 29144 0 29145
mp 103 29146 18463
gen 29147
mp 280 29143 29148
intro 29149
+ 257 20
+ 29151 0
= 29152 141
imp 29153 95
all 29154
imp 29155 95
= 264 29151
imp 29157 95
all 29158
imp 29159 95
+ 334 118
s 29161
+ 29162 0
+ 335 118
= 29163 29164
imp 29165 95
all 29166
imp 29167 95
+ 29164 0
= 29169 8
imp 29170 95
all 29171
imp 29172 95
= 29163 8
imp 29174 95
all 29175
imp 29176 95
imp 29173 29177
imp 29168 29178
+ 435 133
s 29180
+ 29181 0
= 29182 20
imp 29183 95
all 29184
imp 29185 95
= 29182 8
imp 29187 95
all 29188
imp 29189 95
imp 114 29190
imp 29186 29191
all 29192
+ 235 8
s 141
spec 131 29195 2198
spec 29193 29194 29196
spec 29179 28 29197
= 29195 29194
= 263 0
imp 29200 29177
spec 116 29195 2198
spec 29201 29194 29202
= 0 29151
s 134
= 258 29205
spec 14 118 2198
spec 29206 8 29207
refl 29194
law 29209
subst 29204 29194 29195 29208 29210
mp 29199 29203 29211
mp 29160 29198 29212
= 29169 17380
imp 29214 95
all 29215
imp 29216 95
imp 127 29217
imp 18001 29218
+ 436 20
+ 29220 0
= 29221 816
imp 29222 95
all 29223
imp 29224 95
imp 114 29225
imp 18011 29226
all 29227
+ 2922 20
+ 29229 0
= 29230 141
imp 29231 95
all 29232
imp 29233 95
imp 114 29234
imp 18025 29235
all 29236
all 29237
spec 150 235 2198
spec 29238 20 29239
spec 29228 8 29240
spec 29219 0 29241
mp 262 29242 2198
mp 114 29243 2198
mp 29156 29213 29244
intro 29245
intro 29246
gen 29247
gen 29248
gen 29249
gen 29250
mp 274 29150 29251
intro 29252
* 15831 248
= 29254 0
+ 8 3786
+ 8 29256
+ 8 29257
+ 0 29258
+ 0 29259
+ 0 29260
+ 251 2219
= 0 29262
= 29262 0
+ 3773 29258
+ 20 15945
+ 20 29266
+ 20 29267
+ 20 29268
+ 3786 29269
= 29270 0
+ 3772 29258
+ 0 29272
+ 3782 29269
+ 8 29274
= 29275 11
spec 3796 29258 3798
refl 29273
law 29278
subst 29276 29272 29260 29277 29279
spec 3805 29258 3806
subst 29271 29273 29261 29280 29281
+ 3773 252
+ 3786 2219
= 29284 3803
= 2219 0
* 1189 3786
* 1189 29266
= 29288 0
+ 29266 29266
= 29290 0
+ 15945 29266
+ 20 29292
= 29293 28
spec 16023 3786 16027
refl 3792
law 29296
subst 29294 3791 29257 29295 29297
+ 29266 0
+ 20 16021
= 29299 29300
spec 16025 3782 16026
spec 29301 3786 29302
subst 29291 3792 29258 29298 29303
* 57 3786
+ 29305 29305
* 57 29266
+ 29307 29307
= 29308 0
+ 3786 29305
+ 29266 29307
= 29311 29299
= 29307 0
+ 420 3973
* 57 15945
+ 16035 29315
= 29316 0
+ 8 3973
+ 20 29315
= 29319 28
= 29315 0
spec 24163 8 24164
subst 29321 3925 3782 16049 29322
refl 29318
law 29324
subst 29320 3973 3782 29323 29325
+ 0 29315
= 29316 29327
refl 29314
law 29329
subst 29328 420 8 16040 29330
subst 29317 29318 3786 29326 29331
spec 24163 3782 24164
subst 29313 29314 3786 29332 29333
refl 29310
law 29335
subst 29312 29305 3786 29334 29336
+ 0 29307
= 29308 29338
refl 29306
law 29340
subst 29339 29305 3786 29334 29341
subst 29309 29310 3787 29337 29342
spec 3940 3786 3946
subst 29289 29306 3787 29343 29344
subst 29289 3787 29258 29304 29345
* 1189 251
* 1189 2218
= 29348 3921
= 2218 0
* 3780 8
* 3780 20
= 29352 0
+ 420 3922
+ 16035 16033
= 29355 0
+ 8 3922
+ 20 16033
= 29358 28
refl 29357
law 29360
subst 29359 3922 3782 16051 29361
+ 0 16033
= 29355 29363
refl 29354
law 29365
subst 29364 420 8 16040 29366
subst 29356 29357 3786 29362 29367
* 3780 0
+ 61 3921
= 29369 29370
spec 3944 1189 3945
spec 29371 8 29372
subst 29353 29354 3786 29368 29373
= 2218 15834
refl 251
law 29376
subst 29375 248 3780 3914 29377
subst 29350 29351 3786 29374 29378
refl 29347
law 29380
subst 29349 251 3786 29379 29381
* 0 2218
= 2219 29383
refl 252
law 29385
subst 29384 245 1189 3044 29386
subst 29286 29347 29287 29382 29387
subst 29286 29287 29258 29346 29388
refl 29283
law 29390
subst 29285 252 29258 29389 29391
+ 0 2219
= 29262 29393
= 251 0
= 29351 0
= 29354 0
+ 0 3921
= 29357 11
refl 29398
law 29400
subst 29399 3921 3772 3948 29401
+ 0 3922
= 29354 29403
refl 29370
law 29405
subst 29404 61 0 3930 29406
subst 29397 29398 3773 29402 29407
spec 29371 0 29372
subst 29396 29370 3773 29408 29409
= 251 70
refl 250
law 29412
subst 29411 248 3780 3914 29413
subst 29395 29369 3773 29410 29414
refl 253
law 29416
subst 29394 250 3773 29415 29417
subst 29264 29283 29265 29392 29418
subst 29264 29265 29261 29282 29419
subst 29263 253 29261 29420 29417
* 15943 3780
* 15946 3780
= 29423 0
+ 3809 3783
* 15945 3780
+ 3811 29426
= 29427 0
+ 3773 3783
+ 3786 29426
= 29430 3803
= 29426 0
* 20 3780
+ 29433 29433
= 29434 0
+ 29266 29433
= 29436 29299
= 29433 0
* 20 1189
+ 19237 29439
= 29440 0
+ 20 29439
= 29442 28
= 29439 0
+ 19237 19237
= 29445 0
+ 20 19237
= 29447 28
refl 3832
law 29449
subst 29448 3820 8 22844 29450
+ 0 19237
= 29445 29452
refl 3829
law 29454
subst 29453 3820 8 22844 29455
subst 29446 3832 3782 29451 29456
spec 22851 57 22852
subst 29444 3829 3782 29457 29458
refl 3825
law 29460
subst 29443 3821 3782 29459 29461
+ 0 29439
= 29440 29463
refl 3822
law 29465
subst 29464 3820 8 22844 29466
subst 29441 3825 3786 29462 29467
spec 22851 1189 22852
subst 29438 3822 3786 29468 29469
refl 3815
law 29471
subst 29437 3811 3786 29470 29472
+ 0 29433
= 29434 29474
refl 3812
law 29476
subst 29475 3811 3786 29470 29477
subst 29435 3815 3787 29473 29478
* 15945 0
+ 76 76
= 29480 29481
* 141 0
+ 653 65
= 29483 29484
all 29485
spec 86 8 2198
spec 29486 8 29487
spec 29482 3780 29488
subst 29432 3812 3787 29479 29489
subst 29432 3787 29258 29304 29490
refl 29429
law 29492
subst 29431 3783 29258 29491 29493
+ 0 29426
= 29427 29495
refl 29425
law 29497
subst 29496 3809 3773 3861 29498
subst 29428 29429 29265 29494 29499
* 15946 0
+ 65 29480
= 29501 29502
spec 85 3782 3874
spec 29503 3780 29504
subst 29424 29425 29265 29500 29505
subst 29424 29265 29261 29282 29506
* 15943 248
* 15946 248
= 29509 29501
refl 29508
law 29511
subst 29510 248 3780 3914 29512
= 29254 3918
refl 249
law 29515
subst 29514 247 15943 16060 29516
subst 29255 29508 29422 29513 29517
subst 29255 29422 29261 29507 29518
subst 29255 29261 253 29421 29519
gen 29520
gen 29521
mp 256 29253 29522
intro 29523
imp 735 95
imp 687 779
spec 227 8 2198
spec 29526 20 29527
= 230 154
imp 29529 95
all 29530
imp 29531 95
spec 187 76 2198
+ 75 0
= 29534 154
imp 29535 95
all 29536
imp 29537 95
= 1155 709
imp 29539 95
all 29540
imp 29541 95
= 1155 8
imp 29543 95
all 29544
imp 29545 95
imp 1138 29546
imp 29542 29547
= 17715 20
imp 29549 95
all 29550
imp 29551 95
imp 114 17729
imp 29552 29553
all 29554
spec 131 758 2198
spec 29555 65 29556
spec 29548 76 29557
mp 234 29558 2198
= 1134 15977
imp 29560 95
all 29561
imp 29562 95
imp 114 29563
imp 25213 29564
= 134 334
imp 29566 95
all 29567
imp 29568 95
= 153 3562
imp 29570 95
all 29571
imp 29572 95
imp 114 29573
imp 29569 29574
all 29575
spec 26928 20 26929
spec 29576 0 29577
spec 29565 0 29578
mp 735 29579 2198
mp 98 29580 19153
mp 29538 29559 29581
mp 29532 29533 29582
intro 29583
mp 29525 29528 29584
intro 29585
gen 29586
gen 29587
gen 29588
mp 244 29524 29589
intro 29590
imp 19247 95
spec 215 8 24555
imp 687 679
spec 212 8 2198
spec 29594 0 29595
mp 206 29596 2198
mp 210 29593 29597
spec 26893 0 26894
subst 19247 0 8 2198 18469
mp 110 29599 29600
mp 114 2198 29601
intro 29602
mp 29592 29598 29603
intro 29604
gen 29605
gen 29606
mp 228 29591 29607
intro 29608
spec 19720 0 19721
spec 24323 8 29610
spec 20394 0 20395
mp 114 29612 2198
mp 193 29613 2198
mp 192 29611 29614
mp 210 29615 2198
mp 19702 19703 29616
intro 29617
dne 29618
intro 29619
intro 29620
gen 29621
gen 29622
mp 221 29609 29623
intro 29624
mp 198 26625 2198
spec 260 0 2198
+ 257 8
= 29628 0
= 0 139
refl 141
law 29631
subst 29630 141 20 2198 29632
subst 19426 20 141 29633 19428
= 29628 134
+ 57 17584
+ 118 199
+ 133 9
= 0 29638
= 29638 0
+ 118 275
+ 133 3887
= 29642 0
+ 57 119
+ 57 17380
= 29645 275
spec 17352 0 17353
refl 29644
law 29648
subst 29646 119 17584 29647 29649
+ 133 275
+ 57 134
= 29651 29652
spec 17332 57 17333
spec 29653 0 29654
subst 29643 29644 29636 29650 29655
= 29638 134
refl 29637
law 29658
subst 29657 199 275 17698 29659
subst 29640 29641 29636 29656 29660
subst 29639 29637 29636 29661 29659
+ 17930 0
+ 17932 8
= 29664 0
+ 17932 0
= 29666 29652
spec 3891 118 3892
spec 29667 0 29668
subst 29665 29644 29636 29650 29669
= 29628 16
refl 236
law 29672
subst 29671 235 17930 17979 29673
subst 29629 29663 29636 29670 29674
subst 29629 29636 29637 29662 29675
subst 29635 199 8 25891 29676
subst 29629 141 20 29634 29677
mp 237 29627 29678
intro 29679
mp 262 2198 29680
intro 29681
gen 29682
mp 202 29626 29683
intro 29684
dne 29685
mp 240 2198 29686
intro 29687
= 118 119
= 0 17963
refl 18737
law 29691
subst 29690 18737 20 18741 29692
subst 29689 1 0 26630 29693
subst 27619 28 8 2198 29694
mp 40 2198 29695
intro 29696
dne 29697
mp 240 2198 29698
intro 29699
mp 198 29688 29700
intro 29701
dne 29702
mp 240 2198 29703
intro 29704
gen 29705
mp 113 2198 29706
intro 29707
dne 29708
intro 29709
intro 29710
gen 29711
gen 29712
mp 217 29625 29713
intro 29714
imp 192 95
= 11 174
imp 29717 95
all 29718
imp 29719 95
imp 29716 29720
all 29721
imp 212 29722
all 29723
imp 103 95
imp 29725 26658
all 29726
ind 212
mp 103 2198 18463
intro 29729
dne 29730
intro 29731
gen 29732
mp 29727 29728 29733
= 28 235
imp 29735 95
all 29736
imp 29737 95
spec 181 0 2198
spec 180 20 29739
imp 26720 724
spec 29741 0 2198
= 258 9
imp 29743 95
all 29744
imp 29745 95
imp 900 29746
spec 181 20 2198
spec 29747 0 29748
mp 127 29749 2198
subst 19717 199 8 25891 29750
mp 240 2198 29751
intro 29752
mp 687 29742 29753
mp 679 29740 29754
subst 26716 199 8 25891 29755
mp 29738 2198 29756
intro 29757
gen 29758
mp 202 29626 29759
intro 29760
dne 29761
mp 29720 2198 29762
intro 29763
spec 103 9 2198
subst 26641 1 0 26630 29765
mp 29720 2198 29766
intro 29767
mp 198 29764 29768
intro 29769
dne 29770
intro 29771
gen 29772
intro 29773
gen 29774
mp 29724 29734 29775
mp 213 29715 29776
intro 29777
= 199 1
imp 29779 95
= 9 199
imp 29781 95
all 29782
imp 29783 95
imp 29780 29784
imp 204 29785
all 29786
= 1 1
imp 29788 95
= 1 199
imp 29790 95
all 29791
imp 29792 95
imp 29789 29793
ind 204
mp 29788 2198 3299
intro 29796
dne 29797
intro 29798
mp 29794 29795 29799
= 199 199
spec 29782 0 2198
refl 199
law 29803
mp 29801 29802 29804
intro 29805
intro 29806
intro 29807
gen 29808
mp 29787 29800 29809
mp 205 29778 29810
intro 29811
mp 192 29611 2198
spec 115 8 18466
subst 19197 8 0 2198 19199
mp 19247 29814 29815
mp 210 29813 29816
mp 19702 19703 29817
intro 29818
intro 29819
gen 29820
gen 29821
mp 196 29812 29822
intro 29823
nz 0
law 29825
+ 8 199
= 29827 17686
+ 0 9
= 29829 2
= 9 1
imp 29830 29831
+ 0 174
= 29833 16
= 174 8
imp 29834 29835
all 29836
spec 49 199 2198
spec 29837 1 29838
spec 29832 8 29839
+ 20 9
= 29841 0
= 0 18737
refl 17686
law 29844
subst 29843 17686 8 19479 29845
subst 25226 8 17686 29846 2198
+ 20 3887
= 29848 0
+ 20 275
= 29850 25235
spec 16009 57 16010
spec 29851 0 29852
subst 29849 3889 25223 25233 29853
= 29841 28
refl 29827
law 29856
subst 29855 199 275 17698 29857
subst 29842 17118 25223 29854 29858
subst 29842 25223 10 25245 29859
subst 29842 10 17686 29847 29860
mp 29828 29840 29861
mp 29779 29826 29862
mp 95 2198 29863
intro 29864
gen 29865
mp 185 2198 29866
intro 29867
dne 29868
intro 29869
gen 29870
mp 188 29824 29871
intro 29872
spec 27004 0 2198
= 29194 199
= 0 141
refl 28
law 29877
subst 29876 28 8 2198 29878
subst 19197 8 28 29879 19199
= 29194 0
+ 57 45
s 28
= 0 29195
= 29195 0
+ 45 57
+ 17313 57
= 29887 0
+ 0 16950
spec 17119 20 17121
+ 0 18733
+ 8 17958
= 29892 11
refl 29891
law 29894
subst 29893 18733 16950 18734 29895
+ 17313 0
= 29897 16007
spec 25 20 3797
spec 29898 57 29899
subst 29888 29891 29889 29896 29900
subst 29888 29889 29882 29890 29901
s 45
= 0 29887
+ 45 1
s 29905
+ 17313 1
s 29907
= 29908 199
add0 45
law 29910
refl 29906
law 29912
subst 29909 29905 45 29911 29913
addS 45 1
law 29915
subst 29888 29906 29903 29914 29916
refl 29886
law 29918
subst 29904 29886 29903 29917 29919
= 29195 199
refl 29883
law 29922
subst 29921 28 45 17587 29923
subst 29885 29903 29886 29920 29924
subst 29885 29886 29882 29902 29925
subst 29884 29883 29882 29926 29923
+ 17930 8
= 29928 0
+ 57 141
= 29930 275
refl 25235
law 29932
subst 29931 28 45 17587 29933
= 29663 29644
spec 3891 20 3892
spec 29935 0 29936
subst 29929 25235 29882 29934 29937
= 29194 16
refl 175
law 29940
subst 29939 174 16950 18751 29941
subst 29881 25234 29882 29938 29942
subst 29881 29882 29883 29927 29943
subst 29875 28 8 29880 29944
mp 176 29874 29945
intro 29946
mp 27006 2198 29947
intro 29948
gen 29949
mp 113 2198 29950
intro 29951
dne 29952
intro 29953
gen 29954
gen 29955
mp 182 29873 29956
intro 29957
spec 136 0 2198
+ 119 8
= 29960 21
= 17381 119
= 17380 118
imp 29962 29963
= 20979 11
= 20978 8
imp 29965 29966
all 29967
spec 43 119 2198
spec 29968 20 29969
spec 29964 8 29970
+ 17380 20
= 29972 0
+ 139 8
= 0 29974
= 29974 0
+ 17316 8
= 29977 0
+ 8 17584
spec 35 118 16011
+ 20 17380
= 29981 28
refl 16007
law 29983
subst 29982 119 17584 29647 29984
+ 17316 0
= 29986 17326
spec 16025 118 16026
spec 29987 0 29988
subst 29978 16007 29979 29985 29989
subst 29978 29979 17314 29980 29990
= 29974 16
refl 165
law 29993
subst 29992 141 17313 17354 29994
subst 29976 29897 17314 29991 29995
subst 29975 165 17314 29996 29994
+ 17584 8
+ 8 133
+ 29999 20
= 30000 0
+ 29999 0
= 30002 17271
spec 25 118 3797
spec 30003 8 30004
subst 30001 17348 17314 17357 30005
= 29972 45
refl 29960
law 30008
subst 30007 119 17584 29647 30009
subst 29973 29998 17314 30006 30010
subst 29973 17314 165 29997 30011
subst 29973 165 21 2198 30012
mp 29961 29971 30013
mp 120 29959 30014
intro 30015
mp 138 2198 30016
intro 30017
gen 30018
mp 168 2198 30019
intro 30020
dne 30021
intro 30022
gen 30023
gen 30024
gen 30025
mp 173 29958 30026
intro 30027
= 17871 152
imp 30029 95
all 30030
imp 30031 95
= 17883 17713
imp 30033 95
all 30034
imp 30035 95
+ 15845 15978
+ 17713 30037
= 30038 152
spec 30034 30037 2198
+ 17784 70
+ 17732 30041
= 30042 544
= 0 22621
refl 816
law 30045
subst 30044 816 133 2198 30046
subst 22155 133 816 30047 22157
* 22621 8
+ 17784 30049
+ 17732 30050
* 22621 0
= 30051 30052
= 0 17380
refl 119
law 30055
subst 30054 119 20 2198 30056
subst 19426 20 119 30057 19428
= 30051 0
+ 15845 1036
+ 18617 30060
+ 70 30061
* 816 119
* 22621 17380
= 0 30064
= 30064 0
+ 8 334
* 30067 17584
+ 20 435
* 30069 29999
= 30070 0
+ 70 15845
+ 18617 1036
+ 30072 30073
+ 15835 17784
+ 560 19746
+ 30075 30076
= 30077 0
+ 15845 30073
+ 70 30079
+ 17784 30076
+ 15835 30081
= 30082 23450
+ 17784 22705
+ 560 17785
= 30084 30085
spec 25613 18617 25614
spec 30086 1036 30087
refl 30080
law 30089
subst 30083 30079 30061 30088 30090
+ 30075 0
+ 15835 17785
= 30092 30093
spec 23554 15845 23555
spec 30094 30073 30095
subst 30078 30080 30062 30091 30096
* 8 17584
* 334 17584
+ 30098 30099
* 20 29999
* 435 29999
+ 30101 30102
= 30103 0
+ 30072 30099
+ 30075 30102
= 30106 30092
= 30102 0
+ 18722 17713
+ 18984 17732
= 30110 0
+ 18617 17713
+ 560 17732
= 30113 22705
spec 23276 118 23277
refl 30112
law 30116
subst 30114 17713 1036 30115 30117
+ 0 17732
= 30110 30119
refl 30109
law 30121
subst 30120 18722 18617 23278 30122
subst 30111 30112 30073 30118 30123
* 435 11
+ 18984 23275
= 30125 30126
* 441 11
* 441 8
+ 30129 25727
= 30128 30130
all 30131
spec 80 334 2198
spec 30132 0 30133
spec 30127 118 30134
subst 30108 30109 30073 30124 30135
refl 30105
law 30137
subst 30107 30099 30073 30136 30138
+ 0 30102
= 30103 30140
= 30101 0
+ 65 15845
+ 75 17784
= 30144 17786
refl 30143
law 30146
subst 30145 65 70 18092 30147
spec 22835 0 22836
spec 78 118 30149
subst 30142 30143 30072 30148 30150
refl 30100
law 30152
subst 30141 30098 30072 30151 30153
subst 30104 30105 30074 30139 30154
* 30069 0
+ 76 23275
= 30156 30157
spec 29486 334 29487
spec 30158 17584 30159
subst 30071 30100 30074 30155 30160
subst 30071 30074 30062 30097 30161
* 30067 119
* 30069 17380
= 30164 30156
refl 30163
law 30166
subst 30165 119 17584 29647 30167
* 0 17380
= 30064 30169
spec 22922 8 22923
refl 30063
law 30172
subst 30170 816 30067 30171 30173
subst 30066 30163 30068 30168 30174
subst 30066 30068 30062 30162 30175
subst 30065 30063 30062 30176 30173
+ 18617 15845
+ 70 30178
+ 1036 30179
+ 560 17784
+ 15835 30181
+ 19746 30182
= 30183 0
+ 1036 30178
+ 70 30185
+ 19746 30181
+ 15835 30187
= 30188 23450
= 30187 0
+ 1036 15845
+ 18617 30191
+ 19746 17784
+ 560 30193
= 30194 22705
+ 19746 0
+ 0 19746
= 30196 30197
spec 18 1036 2198
spec 30198 15845 30199
refl 30192
law 30201
subst 30195 30191 30060 30200 30202
+ 19746 22705
+ 560 30196
= 30204 30205
+ 19780 11
+ 19780 0
+ 8 30208
= 30207 30209
all 30210
spec 37 1036 2198
spec 30211 18617 30212
spec 30206 15845 30213
subst 30190 30192 30061 30203 30214
refl 30186
law 30216
subst 30189 30185 30061 30215 30217
+ 19746 23450
+ 15835 30196
= 30219 30220
spec 30211 70 30212
spec 30221 30178 30222
subst 30184 30186 30062 30218 30223
* 816 0
+ 15845 30225
+ 1036 30226
+ 19746 30050
= 30228 30196
= 30050 0
+ 70 18617
+ 15845 30231
+ 15835 560
+ 17784 30233
= 30234 0
+ 15845 18617
+ 70 30236
+ 17784 560
+ 15835 30238
= 30239 23450
spec 17787 18617 17788
refl 30237
law 30242
subst 30240 30236 30178 30241 30243
+ 17784 23450
= 30245 30093
spec 25613 70 25614
spec 30246 18617 30247
subst 30235 30237 30179 30244 30248
= 30050 17785
= 30049 0
* 30067 0
* 30069 8
= 30253 0
+ 65 18722
+ 75 18984
= 30256 0
+ 70 18722
+ 15835 18984
= 30259 23450
refl 30258
law 30261
subst 30260 18722 18617 23278 30262
= 30256 23282
refl 30255
law 30265
subst 30264 65 70 18092 30266
subst 30257 30258 30231 30263 30267
spec 30158 0 30159
subst 30254 30255 30231 30268 30269
= 30049 70
refl 30225
law 30272
subst 30271 816 30067 30171 30273
subst 30251 30252 30231 30270 30274
refl 30226
law 30276
subst 30250 30225 30231 30275 30277
subst 30230 30232 30179 30249 30278
refl 30227
law 30280
subst 30229 30226 30179 30279 30281
+ 0 30050
= 30051 30283
+ 17713 30226
refl 30285
law 30286
subst 30284 17713 1036 30115 30287
subst 30059 30227 30180 30282 30288
subst 30059 30180 30062 30224 30289
subst 30059 30062 30063 30177 30290
subst 30053 119 20 30058 30291
subst 30043 816 133 30048 30292
mp 30039 30040 30293
intro 30294
mp 30036 2198 30295
intro 30296
gen 30297
mp 122 2198 30298
intro 30299
dne 30300
mp 30032 2198 30301
intro 30302
gen 30303
mp 137 2198 30304
intro 30305
dne 30306
intro 30307
intro 30308
gen 30309
gen 30310
gen 30311
gen 30312
mp 164 30028 30313
intro 30314
+ 29161 0
= 30316 139
imp 30317 95
all 30318
imp 30319 95
+ 29180 0
= 30321 29161
imp 30322 95
all 30323
imp 30324 95
+ 29161 11
= 30326 139
spec 30323 11 2198
+ 29180 21
= 30329 17584
+ 22621 0
= 30329 30331
= 30329 0
+ 118 334
+ 8 30334
+ 0 30335
+ 816 119
+ 22621 17380
= 0 30338
= 30338 0
+ 30067 17584
+ 30069 29999
= 30342 0
+ 0 30334
+ 8 30344
spec 35 30334 16011
+ 334 17584
+ 8 30347
+ 435 29999
+ 20 30349
= 30350 28
= 30349 0
+ 0 29161
+ 8 29180
= 30354 11
spec 22922 118 22923
refl 30353
law 30357
subst 30355 29161 30334 30356 30358
+ 435 11
+ 8 18889
= 30360 30361
+ 441 11
+ 8 18992
= 30363 30364
all 30365
spec 37 334 2198
spec 30366 0 30367
spec 30362 118 30368
subst 30352 30353 30344 30359 30369
refl 30348
law 30371
subst 30351 30347 30344 30370 30372
+ 30069 0
+ 20 18889
= 30374 30375
spec 16025 334 16026
spec 30376 17584 30377
subst 30343 30348 30345 30373 30378
subst 30343 30345 30336 30346 30379
+ 30067 119
+ 30069 17380
= 30382 30374
refl 30381
law 30384
subst 30383 119 17584 29647 30385
+ 0 17380
= 30338 30387
refl 30337
law 30389
subst 30388 816 30067 30171 30390
subst 30340 30381 30341 30386 30391
subst 30340 30341 30336 30380 30392
subst 30339 30337 30336 30393 30390
+ 30334 16
+ 133 435
+ 30396 17252
= 30397 0
+ 0 30067
+ 118 30399
+ 8 30069
+ 133 30401
= 30402 0
+ 118 30067
+ 0 30404
+ 133 30069
+ 8 30406
= 30407 11
spec 17327 334 17334
refl 30405
law 30410
subst 30408 30404 30335 30409 30411
spec 17272 30067 17339
subst 30403 30405 30336 30412 30413
+ 334 16
+ 118 30415
+ 435 17252
+ 133 30417
= 30418 134
= 30417 0
+ 0 816
+ 8 22621
= 30422 11
refl 30421
law 30424
subst 30423 816 30067 30171 30425
spec 30362 8 30368
subst 30420 30421 30399 30426 30427
refl 30416
law 30429
subst 30419 30415 30399 30428 30430
+ 30396 0
+ 133 18889
= 30432 30433
spec 17368 334 17369
spec 30434 16 30435
subst 30398 30416 30400 30431 30436
subst 30398 30400 30336 30414 30437
+ 30334 11
+ 30396 21
= 30440 30432
refl 30439
law 30442
subst 30441 11 16 16017 30443
= 30329 17405
refl 30326
law 30446
subst 30445 29161 30334 30356 30447
subst 30333 30439 30395 30444 30448
subst 30333 30395 30336 30438 30449
subst 30333 30336 30337 30394 30450
subst 30332 119 20 30058 30451
subst 30330 816 133 30048 30452
mp 30327 30328 30453
intro 30454
mp 30325 2198 30455
intro 30456
gen 30457
mp 122 2198 30458
intro 30459
dne 30460
mp 30320 2198 30461
intro 30462
gen 30463
mp 137 2198 30464
intro 30465
dne 30466
intro 30467
intro 30468
gen 30469
gen 30470
gen 30471
gen 30472
mp 151 30315 30473
intro 30474
= 17270 20
spec 26916 11 2198
+ 334 21
= 30478 0
= 30478 16
= 0 20978
subst 30481 17380 118 2198 21113
refl 118
law 30483
subst 24511 118 17380 30482 30484
+ 0 29999
+ 20978 8
= 0 30487
= 30487 0
+ 21300 8
= 30490 0
+ 8 17351
spec 35 133 16011
+ 20 816
= 30494 28
spec 22985 0 22986
refl 17271
law 30497
subst 30495 134 17351 30496 30498
+ 21300 0
+ 20 17329
= 30500 30501
spec 16025 133 16026
spec 30502 0 30503
subst 30491 17271 30492 30499 30504
subst 30491 30492 30486 30493 30505
= 30487 16
spec 22985 8 22986
refl 17381
law 30509
subst 30507 17380 29999 30508 30510
subst 30489 30002 30486 30506 30511
subst 30488 17381 30486 30512 30510
+ 133 16
+ 334 17252
= 30515 0
+ 8 20978
= 30517 11
refl 30387
law 30519
subst 30518 17380 29999 30508 30520
all 30362
spec 37 133 2198
spec 30522 0 30523
spec 17331 8 30524
subst 30516 30387 30486 30521 30525
= 30478 17329
refl 17270
law 30528
subst 30527 11 16 16017 30529
subst 30479 30514 30486 30526 30530
subst 30479 30486 17381 30513 30531
subst 30480 17380 118 30485 30532
subst 30479 119 20 30058 30533
mp 30476 30477 30534
intro 30535
mp 26918 2198 30536
intro 30537
gen 30538
mp 122 2198 30539
intro 30540
dne 30541
mp 22301 2198 30542
intro 30543
gen 30544
mp 122 2198 30545
intro 30546
dne 30547
intro 30548
intro 30549
gen 30550
gen 30551
gen 30552
mp 132 30475 30553
intro 30554
= 17686 0
spec 112 1 2198
= 18737 0
subst 30558 8 0 2198 19479
mp 30556 30557 30559
intro 30560
intro 30561
gen 30562
gen 30563
mp 117 30555 30564
intro 30565
= 1167 199
spec 106 57 2198
= 0 9
subst 30569 199 275 17698 29804
subst 17684 275 199 30570 17174
mp 30567 30568 30571
intro 30572
gen 30573
mp 109 30566 30574
intro 30575
spec 101 0 2198
spec 6 0 2198
mp 6 30577 30578
intro 30579
gen 30580
mp 104 30576 30581
intro 30582
spec 96 1 2198
mp 3 30584 17690
intro 30585
gen 30586
mp 99 30583 30587
intro 30588
* 75 199
* 8 199
* 20 30591
= 30590 30592
imp 90 30593
all 30594
* 65 1
* 8 51
= 30596 30597
ind 90
* 75 1
= 30600 0
= 18402 76
= 0 18440
mul0 0
law 30604
refl 51
law 30606
subst 30603 51 1 30605 30607
refl 18440
law 30609
subst 30602 1 51 30608 30610
= 0 18402
subst 30612 18440 1 18450 30610
subst 19019 18440 30597 30611 30613
mul0 65
law 30615
subst 30601 1 30597 30614 30616
mp 30598 30599 30617
* 709 9
= 30619 0
+ 88 75
* 709 8
+ 30622 709
= 30623 0
+ 89 75
+ 1146 709
= 30626 0
+ 65 8
* 20 30628
+ 75 20
* 118 30630
= 30631 653
* 20 9
= 0 30633
mulS 8 0
law 30635
refl 30591
law 30637
subst 30634 30591 30628 30636 30638
refl 30629
law 30640
subst 30632 30628 30591 30639 30641
= 0 30631
* 118 29534
+ 1146 653
= 30644 30645
spec 15981 65 15982
spec 30646 8 30647
subst 30643 30629 30625 30648 30641
subst 30627 30629 30592 30642 30649
= 30623 15967
refl 30621
law 30652
subst 30651 88 89 2198 30653
subst 30624 30625 30592 30650 30654
mulS 75 0
law 30656
subst 30620 30621 30592 30655 30657
intro 30658
gen 30659
mp 30595 30618 30660
gen 30661
gen 30662
mp 93 30589 30663
intro 30664
* 1175 8
= 30666 0
* 0 21
* 8 1175
= 30669 0
+ 15834 70
+ 15845 15835
= 30672 0
+ 76 70
+ 154 15835
+ 154 0
= 30675 30676
spec 72 0 2198
spec 71 8 30678
refl 30674
law 30680
subst 30677 70 65 30679 30681
+ 0 15835
= 30672 30683
spec 71 20 30678
refl 30671
law 30686
subst 30684 15834 76 30685 30687
subst 30673 30674 83 30682 30688
* 8 119
+ 15845 65
= 30690 30691
spec 79 20 3847
spec 30692 8 30693
subst 30670 30671 83 30689 30694
* 1175 0
* 0 1175
= 30696 30697
spec 72 21 2198
spec 30698 0 30699
subst 30667 30668 83 30695 30700
gen 30701
gen 30702
gen 30703
mp 87 30665 30704
intro 30705
* 20 29827
* 20 199
+ 75 30708
= 30707 30709
imp 78 30710
all 30711
* 8 2
+ 65 18440
= 30713 30714
ind 78
* 20 17686
= 30717 0
= 75 0
+ 65 1
+ 75 1
= 30721 29534
refl 30720
law 30723
subst 30722 1 18440 30613 30724
= 0 30721
add0 65
law 30727
subst 30726 30720 65 30728 30724
subst 30719 30720 30714 30725 30729
= 30717 76
refl 30713
law 30732
subst 30731 2 0 17690 30733
subst 30718 65 30714 30730 30734
mp 30715 30716 30735
* 118 29841
= 30737 0
* 20 12
s 21
* 118 30740
= 30741 0
+ 74 20
* 118 21
+ 30744 118
= 30745 0
+ 77 20
+ 709 154
+ 30748 118
= 30749 0
+ 76 20
+ 75 30751
+ 154 118
+ 709 30753
= 30754 1134
* 118 9
= 0 30756
mulS 20 0
law 30758
refl 30708
law 30760
subst 30757 30708 30751 30759 30761
refl 30752
law 30763
subst 30755 30751 30708 30762 30764
+ 30748 0
+ 709 30676
= 30766 30767
+ 18248 8
+ 30769 0
+ 18248 11
= 30770 30771
all 30772
spec 26 75 2198
spec 30773 76 30774
spec 30768 20 30775
subst 30750 30752 30709 30765 30776
= 30745 17584
refl 30743
law 30779
subst 30778 74 77 2198 30780
subst 30746 30747 30709 30777 30781
mulS 20 11
law 30783
subst 30742 30743 30709 30782 30784
= 30737 653
addS 8 0
law 30787
refl 30707
law 30789
subst 30786 29827 12 30788 30790
subst 30738 30739 30709 30785 30791
intro 30792
gen 30793
mp 30712 30736 30794
gen 30795
gen 30796
mp 81 30706 30797
intro 30798
= 30591 28853
imp 71 30800
all 30801
= 51 54
ind 71
= 18440 0
* 1 8
= 0 30806
spec 55 0 2198
refl 54
law 30809
subst 30807 54 1 30808 30810
subst 30805 1 54 30811 30605
mp 30803 30804 30812
= 30633 0
= 30630 0
+ 70 8
* 9 20
= 0 30817
spec 68 0 2198
spec 67 8 30819
refl 28853
law 30821
subst 30818 28853 30816 30820 30822
= 30630 45
refl 30628
law 30825
subst 30824 65 70 2198 30826
subst 30815 30816 28853 30823 30827
subst 30814 30628 28853 30828 30636
intro 30829
gen 30830
mp 30802 30813 30831
gen 30832
mp 73 30799 30833
intro 30834
* 9 199
+ 30591 199
= 30836 30837
imp 67 30838
all 30839
+ 51 1
= 28976 30841
ind 67
= 28980 0
+ 18440 1
= 0 30845
add0 51
law 30847
refl 30841
law 30849
subst 30846 30841 51 30848 30850
subst 19019 51 30841 30851 30608
subst 30844 1 30841 30852 28984
mp 30842 30843 30853
* 174 9
= 30855 0
+ 25458 174
= 30857 0
+ 66 9
+ 75 8
+ 30860 174
= 30861 0
+ 66 8
s 30863
+ 30860 20
s 30865
= 30866 0
+ 30628 0
s 30868
+ 30630 8
s 30870
= 30871 0
+ 30628 199
+ 30630 9
= 30874 29829
refl 30873
law 30876
subst 30875 30628 30591 30639 30877
= 0 30874
addS 30628 0
law 30880
subst 30879 30873 30869 30881 30877
subst 30872 30873 30837 30878 30882
= 30866 199
+ 30860 0
+ 29534 8
= 30885 30886
+ 799 0
+ 1134 8
= 30888 30889
all 30890
spec 32 65 2198
spec 30891 0 30892
spec 30887 8 30893
refl 30864
law 30895
subst 30884 30863 30868 30894 30896
subst 30867 30869 30837 30883 30897
addS 66 8
law 30899
subst 30862 30864 30837 30898 30900
= 30857 29833
subst 30902 64 66 2198 29101
subst 30858 30859 30837 30901 30903
mulS 9 0
law 30905
subst 30856 29099 30837 30904 30906
intro 30907
gen 30908
mp 30840 30854 30909
gen 30910
mp 69 30835 30911
intro 30912
* 57 199
= 30914 199
imp 62 30915
all 30916
* 57 1
= 30918 1
ind 62
mul0 57
law 30921
mp 30919 30920 30922
* 57 9
= 30924 0
+ 61 57
+ 420 57
= 30927 0
+ 61 1
s 30929
+ 420 1
s 30931
= 30932 0
s 61
= 421 199
refl 30934
law 30936
subst 30935 61 0 2198 30937
= 30932 199
add0 61
law 30940
refl 30930
law 30942
subst 30939 30929 61 30941 30943
subst 30933 30934 199 30938 30944
addS 61 1
law 30946
subst 30928 30930 199 30945 30947
mulS 57 0
law 30949
subst 30925 30926 199 30948 30950
intro 30951
gen 30952
mp 30917 30923 30953
mp 63 30913 30954
intro 30955
= 3820 0
+ 51 0
+ 18440 8
= 30959 0
= 30959 16
refl 30958
law 30962
subst 30961 51 1 30605 30963
subst 30960 5 0 30578 30964
mulS 0 1
law 30966
subst 30957 30958 0 30965 30967
gen 30968
mp 60 30956 30969
intro 30970
* 1 199
= 30972 1
imp 55 30973
all 30974
* 1 1
= 30976 1
ind 55
mul0 1
law 30979
mp 30977 30978 30980
= 19461 0
+ 54 1
+ 30806 1
= 30984 0
add0 54
law 30986
subst 30985 54 1 2198 30987
mulS 1 0
law 30989
subst 30982 30983 1 30988 30990
intro 30991
gen 30992
mp 30975 30981 30993
mp 56 30971 30994
intro 30995
gen 30605
mp 53 30996 30997
intro 30998
= 119 28
imp 31000 27432
= 134 11
= 133 8
imp 31002 31003
all 31004
spec 43 20 2198
spec 31005 8 31006
spec 31001 0 31007
= 141 0
= 17313 0
spec 17 8 17173
subst 31010 16 11 31011 2198
subst 31009 45 11 31012 17587
mp 39 31008 31013
intro 31014
gen 31015
gen 31016
gen 31017
mp 50 30999 31018
intro 31019
+ 20 199
= 31021 29827
imp 31022 40
imp 41 31023
all 31024
= 17686 2
imp 31026 110
ind 41
subst 30558 2 0 17690 2198
subst 20391 17686 0 31029 29846
intro 31030
mp 31027 31028 31031
= 29883 12
inj 28 11
law 31034
+ 118 9
= 31036 0
subst 31037 29827 12 30788 2198
= 0 31036
addS 20 0
law 31040
refl 31021
law 31042
subst 31039 31021 29883 31041 31043
subst 29885 31021 12 31038 31044
mp 31033 31035 31045
mp 39 2198 31046
intro 31047
intro 31048
gen 31049
mp 31025 31032 31050
gen 31051
gen 31052
mp 44 31020 31053
intro 31054
+ 118 21
= 31056 0
+ 1175 8
= 31058 0
+ 17252 0
+ 17408 0
= 31061 17268
spec 16025 20 16026
spec 31062 0 31063
= 31058 16
spec 17585 8 17586
refl 22
law 31067
subst 31065 21 17252 31066 31068
subst 31059 31060 34 31064 31069
= 0 31058
+ 1175 0
= 31072 17267
spec 17383 8 17384
spec 31073 0 31074
subst 31071 22 23 31075 31068
subst 31057 22 34 31070 31076
gen 31077
gen 31078
gen 31079
mp 38 31055 31080
intro 31081
+ 20 16
+ 141 20
= 0 31084
spec 17383 0 17384
spec 16024 8 31086
refl 29
law 31088
subst 31085 29 31083 31087 31089
= 31056 119
refl 23
law 31092
subst 31091 11 16 16017 31093
subst 31057 31083 29 31090 31094
subst 31059 23 29 31095 31075
gen 31096
gen 31097
gen 31098
mp 33 31082 31099
intro 31100
+ 21 199
+ 20 29827
= 31102 31103
imp 24 31104
all 31105
+ 11 1
+ 8 2
= 31107 31108
ind 24
+ 21 1
= 31111 0
= 21 28
= 0 17686
refl 2
law 31115
subst 31114 2 0 17690 31116
refl 11
law 31118
subst 31113 0 2 31117 31119
add0 11
law 31121
subst 31112 11 31108 31120 31122
mp 31109 31110 31123
+ 1175 9
= 31125 0
s 22
s 31058
= 31128 0
s 23
s 31056
= 31131 0
+ 20 12
+ 118 30740
= 31134 119
= 0 29841
subst 31136 29827 12 30788 29857
refl 31133
law 31138
subst 31135 12 29827 31137 31139
= 0 31134
addS 20 11
law 31142
subst 31141 31133 31130 31143 31139
subst 31132 31133 31103 31140 31144
= 31128 199
refl 31127
law 31147
subst 31146 22 23 2198 31148
subst 31129 31130 31103 31145 31149
addS 21 0
law 31151
subst 31126 31127 31103 31150 31152
intro 31153
gen 31154
mp 31106 31124 31155
gen 31156
gen 31157
mp 27 31101 31158
intro 31159
= 29827 25218
imp 17 31161
all 31162
= 2 5
ind 17
+ 1 8
= 0 31166
refl 5
law 31168
subst 31167 5 0 30578 31169
subst 30556 0 5 31170 17690
mp 31164 31165 31171
= 30740 0
s 16
= 0 25221
spec 14 0 2198
spec 13 8 31176
subst 31175 25218 31174 31177 25250
= 30740 199
refl 12
law 31180
subst 31179 11 16 2198 31181
subst 31173 31174 25218 31178 31182
subst 29842 12 25218 31183 30788
intro 31184
gen 31185
mp 31163 31172 31186
gen 31187
mp 19 31160 31188
intro 31189
+ 9 199
s 29827
= 31191 31192
imp 13 31193
all 31194
+ 199 1
= 31196 17685
ind 13
+ 9 1
= 31199 0
subst 29781 0 2 31117 29804
add0 199
law 31202
subst 31200 199 17685 31201 31203
mp 31197 31198 31204
+ 174 9
= 31206 0
s 10
s 25224
= 31209 0
s 12
s 30740
= 31212 199
refl 31211
law 31214
subst 31213 12 29827 31137 31215
= 31209 199
refl 31208
law 31218
subst 31217 10 12 2198 31219
subst 31210 31211 31192 31216 31220
addS 9 0
law 31222
subst 31207 31208 31192 31221 31223
intro 31224
gen 31225
mp 31195 31205 31226
gen 31227
mp 15 31190 31228
intro 31229
+ 1 199
= 31231 199
imp 6 31232
all 31233
= 13671 1
ind 6
mp 31235 31236 13679
+ 1 9
= 31238 0
s 5
s 31166
= 31241 199
refl 31240
law 31243
subst 31242 5 0 2198 31244
addS 1 0
law 31246
subst 31239 31240 199 31245 31247
intro 31248
gen 31249
mp 31234 31237 31250
mp 7 31230 31251
intro 31252
gen 17690
mp 4 31253 31254"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (n1 * n1)) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) * n1)) → False)) → False) → (((∀ n5 : Nat, (((((Nat.succ (Nat.succ (Nat.succ 0))) * n4) + n5) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) + ((Nat.succ (Nat.succ 0)) * n0)) * (Nat.succ n3)))) + n5) = ((Nat.succ (Nat.succ 0)) * n2)) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * (Nat.succ (Nat.succ 0)))) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n1) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n1)))))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n1)) → ((∃ n5 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (n1 * n1)) + n5) = n2)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) * n1))) → ((∃ n5 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n4) + n5) = ((Nat.succ (Nat.succ 0)) * n2))) → (∃ n5 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n4) + (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) + ((Nat.succ (Nat.succ 0)) * n0)) * (Nat.succ n3)))) + n5) = ((Nat.succ (Nat.succ 0)) * n2))))))))))))) :=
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
