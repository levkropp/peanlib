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
* 2 1
+ 5 0
* 2 6
+ 7 0
* 2 8
+ 9 0
* 2 10
+ 11 1
* 2 12
+ 13 0
* 2 14
+ 15 0
* 2 16
+ 17 1
= 4 18
bot
imp 19 20
all 21
imp 22 20
v n1
* 24 3
= 25 18
imp 26 20
all 27
imp 28 20
= 3 1
imp 30 20
= 3 18
imp 31 32
imp 29 33
all 34
imp 35 20
imp 23 36
imp 37 20"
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
= 65 1
bot
imp 88 89
all 90
imp 91 89
all 92
= 11 8
imp 94 89
all 95
imp 96 89
all 97
= 5 8
imp 99 89
all 100
imp 101 89
all 102
= 11 9
imp 104 89
all 105
imp 106 89
all 107
= 8 0
= 28 8
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 0
= 118 20
imp 119 89
all 120
imp 121 89
= 118 8
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 0
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 20
+ 138 0
+ 117 8
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 20
+ 151 0
* 117 8
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 0
= 164 21
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 20
+ 173 0
= 174 9
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 10 8
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 8
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 0 1
imp 196 89
s 0
= 8 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 11 20
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
* 1 1
+ 221 0
= 222 1
imp 223 89
all 224
imp 225 89
+ 57 0
* 57 57
= 227 228
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
= 10 20
imp 236 89
all 237
imp 238 89
imp 205 239
all 240
all 241
imp 191 89
imp 243 209
all 244
all 245
* 8 8
s 247
+ 248 0
* 9 9
= 249 250
imp 251 89
all 252
imp 253 89
all 254
+ 247 0
= 256 247
imp 257 89
all 258
imp 259 89
imp 254 89
imp 260 261
imp 262 89
all 263
= 256 20
imp 265 89
all 266
imp 267 89
= 174 250
imp 269 89
all 270
imp 271 89
imp 272 89
imp 268 273
imp 274 89
s 117
= 256 276
imp 277 89
all 278
imp 279 89
s 276
+ 281 0
= 282 250
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
imp 289 89
all 290
imp 291 89
imp 275 292
all 293
all 294
imp 275 89
all 296
imp 297 89
all 298
= 76 8
imp 300 89
all 301
imp 302 89
= 8 57
imp 304 89
s 57
+ 306 0
= 307 8
imp 308 89
all 309
imp 310 89
= 65 20
imp 312 89
all 313
imp 314 89
= 0 57
imp 316 89
= 0 8
imp 317 318
imp 315 319
all 320
imp 321 89
imp 311 322
imp 323 89
imp 324 89
imp 192 325
imp 305 326
imp 303 327
all 328
all 329
= 307 20
imp 331 89
all 332
imp 333 89
imp 191 325
imp 334 335
imp 303 336
all 337
all 338
s 132
+ 340 0
= 341 117
imp 342 89
all 343
imp 344 89
= 227 20
imp 346 89
all 347
imp 348 89
s 151
+ 350 0
= 351 153
imp 352 89
all 353
imp 354 89
imp 113 355
imp 349 356
imp 345 357
all 358
all 359
all 360
all 361
= 10 247
imp 363 89
all 364
imp 365 89
imp 311 366
all 367
imp 275 239
imp 334 369
all 370
all 371
all 369
imp 311 373
all 374
imp 318 89
imp 376 89
imp 317 377
imp 378 89
imp 379 89
imp 315 380
imp 381 89
imp 382 89
all 383
imp 384 89
imp 325 385
imp 311 386
all 387
= 54 8
imp 389 89
all 390
imp 391 89
imp 392 196
all 393
= 8 1
imp 395 89
imp 197 396
imp 303 397
all 398
all 399
= 227 8
imp 401 89
all 402
imp 403 89
= 28 75
imp 405 89
all 406
imp 407 89
imp 404 408
all 409
all 410
imp 197 113
imp 303 412
all 413
all 414
imp 239 89
imp 311 416
imp 417 89
imp 418 89
imp 315 419
imp 420 89
imp 421 89
all 422
imp 423 89
imp 325 424
imp 311 425
all 426
* 20 20
+ 428 0
= 429 117
imp 430 89
all 431
imp 432 89
= 256 117
imp 434 89
all 435
imp 436 89
+ 276 0
= 438 250
imp 439 89
all 440
imp 441 89
imp 442 89
imp 437 443
imp 444 89
imp 445 113
imp 433 446
all 447
all 448
all 449
all 446
imp 315 89
imp 451 452
imp 311 453
all 454
imp 455 89
imp 311 456
imp 457 89
imp 324 458
imp 458 324
imp 460 89
imp 459 461
imp 462 89
all 463
= 65 117
imp 465 89
all 466
imp 467 89
imp 468 89
imp 209 469
imp 311 470
all 471
= 0 20
imp 317 473
imp 468 474
all 475
imp 476 89
imp 334 477
imp 478 89
imp 472 479
imp 272 480
imp 334 481
all 482
all 483
+ 0 57
= 198 485
all 486
* 306 117
+ 488 8
* 306 20
+ 490 0
+ 489 491
+ 117 20
* 306 493
+ 494 11
= 492 495
all 496
all 497
all 498
all 499
* 306 0
+ 501 306
* 306 485
+ 503 1
= 502 504
all 505
+ 57 57
* 306 57
+ 508 1
= 507 509
= 306 509
* 306 8
+ 512 0
* 20 513
* 306 75
+ 515 76
= 514 516
all 517
all 518
all 519
* 509 509
* 306 509
+ 522 1
= 521 523
* 509 523
* 306 523
+ 526 1
= 525 527
* 509 527
* 306 527
+ 530 1
= 529 531
* 509 531
* 306 531
+ 534 1
= 533 535
+ 535 57
+ 534 57
= 537 538
* 306 535
+ 540 1
+ 541 509
* 306 538
+ 543 1
= 542 544
* 509 538
= 546 544
+ 544 57
+ 543 57
= 548 549
* 306 544
+ 551 1
+ 552 509
* 306 549
+ 554 1
= 553 555
* 509 549
= 557 555
+ 555 57
+ 554 57
= 559 560
+ 531 57
+ 530 57
= 562 563
+ 538 57
* 306 563
+ 566 1
= 565 567
+ 57 549
* 306 567
+ 570 1
= 569 571
+ 509 560
* 306 571
+ 574 57
= 573 575
+ 535 509
= 577 567
* 509 563
= 579 567
* 509 567
= 581 571
* 509 571
+ 574 1
= 583 584
+ 584 57
= 586 575
+ 571 57
+ 570 57
= 588 589
+ 575 57
* 306 589
+ 592 1
= 591 593
+ 509 57
+ 508 57
= 595 596
+ 523 509
* 306 596
+ 599 1
= 598 600
* 509 596
= 602 600
+ 567 57
+ 566 57
= 604 605
+ 527 57
+ 526 57
= 607 608
+ 563 57
* 306 608
+ 611 1
= 610 612
+ 605 57
* 306 612
+ 615 1
= 614 616
+ 589 596
* 306 616
+ 619 1
= 618 620
+ 593 600
* 306 620
+ 623 1
= 622 624
s 306
= 626 596
+ 596 57
= 628 523
s 626
= 630 523
+ 523 57
+ 522 57
= 632 633
s 630
= 635 633
+ 633 57
= 637 600
s 635
= 639 600
+ 600 57
+ 599 57
= 641 642
s 639
= 644 642
+ 642 57
= 646 527
s 644
= 648 527
s 648
= 650 608
+ 608 57
* 306 633
+ 653 1
= 652 654
s 650
= 656 654
+ 654 57
+ 653 57
= 658 659
s 656
= 661 659
+ 659 57
* 306 600
+ 664 1
= 663 665
+ 600 596
= 667 608
+ 665 600
= 669 612
* 306 665
+ 671 1
+ 672 665
= 673 616
* 665 596
= 675 616
* 665 600
= 677 620
* 665 665
= 679 624
= 11 1
imp 681 89
all 682
imp 683 89
imp 684 196
all 685
* 117 0
= 687 20
imp 688 89
all 689
imp 690 89
= 687 21
imp 692 89
all 693
imp 694 89
= 687 8
imp 696 89
all 697
imp 698 89
imp 695 699
imp 691 700
all 701
all 702
all 703
* 509 600
= 705 665
+ 633 509
= 707 642
+ 659 633
= 709 531
* 306 659
+ 711 1
+ 712 659
= 713 538
* 659 596
= 715 538
* 659 600
= 717 544
* 659 665
= 719 552
+ 544 509
= 721 571
+ 552 633
= 723 575
+ 665 57
+ 664 57
= 725 726
+ 654 633
* 306 642
+ 729 57
= 728 730
* 306 654
+ 732 1
+ 733 654
* 306 730
+ 735 1
= 734 736
* 654 596
= 738 736
* 654 600
* 306 736
+ 741 1
= 740 742
+ 730 57
= 744 531
+ 736 509
= 746 535
+ 742 633
+ 540 57
= 748 749
* 306 742
+ 751 1
+ 752 654
* 306 749
+ 754 1
= 753 755
* 654 726
= 757 755
+ 749 596
= 759 571
+ 755 642
= 761 575
+ 665 509
+ 729 1
= 763 764
* 509 642
= 766 764
+ 764 57
= 768 730
+ 608 523
= 770 726
+ 612 608
* 306 726
+ 773 57
= 772 774
* 608 596
= 776 774
+ 726 509
= 778 730
+ 774 523
+ 735 57
= 780 781
* 306 774
+ 783 1
+ 784 608
* 306 781
+ 786 57
= 785 787
* 608 642
= 789 787
+ 781 509
= 791 538
+ 787 523
= 793 549
* 306 787
+ 795 1
+ 796 608
= 797 560
* 608 730
= 799 560
+ 549 57
= 801 571
+ 560 509
= 803 575
* 527 509
= 805 531
* 527 523
= 807 535
* 527 527
= 809 541
+ 541 523
= 811 571
* 306 541
+ 813 1
+ 814 527
= 815 584
* 527 563
= 817 584
+ 531 509
= 819 612
* 509 608
= 821 612
+ 612 57
+ 611 57
= 823 824
* 642 509
= 826 764
* 642 523
* 306 764
+ 829 1
= 828 830
+ 830 596
= 832 781
* 306 830
+ 834 1
+ 835 642
= 836 787
* 642 608
= 838 787
+ 781 57
= 840 535
+ 787 596
= 842 544
+ 796 642
+ 551 57
= 844 845
* 642 824
= 847 845
+ 845 523
= 849 575
+ 527 509
= 851 654
* 509 633
= 853 654
+ 733 509
= 855 712
* 509 659
= 857 712
* 600 509
= 859 665
+ 665 596
= 861 730
+ 672 600
= 863 736
* 600 633
= 865 736
+ 736 596
= 867 538
+ 742 600
= 869 544
* 600 659
= 871 544
* 600 712
= 873 552
+ 672 509
+ 773 1
= 875 876
* 509 726
= 878 876
+ 876 57
= 880 774
* 633 596
= 882 730
* 633 600
= 884 736
* 633 726
= 886 749
+ 749 509
= 888 549
+ 755 633
= 890 560
* 633 774
= 892 560
* 523 509
= 894 527
* 523 523
= 896 531
* 523 527
= 898 535
* 523 563
= 900 571
* 523 567
= 902 584
* 509 712
* 306 712
+ 905 1
= 904 906
+ 906 57
+ 905 57
= 908 909
* 596 509
= 911 600
* 596 633
= 913 730
* 596 659
= 915 538
* 596 712
= 917 544
+ 552 596
= 919 560
* 596 909
= 921 560
= 11 661
imp 923 89
all 924
imp 925 89
= 65 575
imp 927 89
all 928
imp 929 89
imp 930 89
imp 926 931
imp 311 932
all 933
s 575
+ 935 0
s 661
* 937 937
= 936 938
imp 939 89
all 940
imp 941 89
= 307 575
imp 943 89
all 944
imp 945 89
= 936 250
imp 947 89
all 948
imp 949 89
imp 209 931
imp 311 951
all 952
= 0 575
imp 317 954
imp 930 955
all 956
imp 957 89
imp 946 958
imp 959 89
imp 953 960
imp 950 961
imp 946 962
hyp
spec 483 575 964
spec 963 661 965
+ 306 560
= 967 575
spec 944 560 964
= 967 0
= 575 0
+ 584 0
= 586 972
refl 57
law 974
refl 586
law 976
subst 973 57 57 975 977
= 575 485
= 574 0
* 509 0
= 583 981
= 571 0
+ 571 1
spec 3 571 964
+ 571 0
= 984 986
refl 1
law 988
refl 984
law 990
subst 987 1 1 989 991
= 571 2
= 570 0
= 581 981
= 567 0
+ 567 1
spec 3 567 964
+ 567 0
= 997 999
refl 997
law 1001
subst 1000 1 1 989 1002
= 567 2
= 566 0
= 579 981
= 563 0
+ 531 0
= 562 1008
refl 562
law 1010
subst 1009 57 57 975 1011
= 563 485
= 530 0
= 529 981
= 527 0
+ 527 1
spec 3 527 964
+ 527 0
= 1017 1019
refl 1017
law 1021
subst 1020 1 1 989 1022
= 527 2
= 526 0
= 525 981
= 523 0
+ 523 1
spec 3 523 964
+ 523 0
= 1028 1030
refl 1028
law 1032
subst 1031 1 1 989 1033
= 523 2
= 522 0
= 521 981
= 509 0
+ 509 1
spec 3 509 964
+ 509 0
= 1039 1041
refl 1039
law 1043
subst 1042 1 1 989 1044
= 509 2
= 508 0
* 509 57
spec 59 509 964
= 1048 981
refl 1048
law 1051
subst 1050 57 57 975 1052
= 508 58
refl 508
law 1055
subst 1054 306 509 964 1056
subst 1047 1048 1048 1053 1057
subst 1047 1048 509 1049 1058
refl 509
law 1060
subst 1046 508 509 1059 1061
subst 1038 1039 1039 1045 1062
subst 1038 1039 509 1040 1063
refl 521
law 1065
subst 1037 509 509 1064 1066
* 0 509
= 522 1068
refl 522
law 1070
subst 1069 306 509 964 1071
subst 1036 521 521 1067 1072
subst 1036 521 523 964 1073
refl 523
law 1075
subst 1035 522 523 1074 1076
subst 1027 1028 1028 1034 1077
subst 1027 1028 523 1029 1078
refl 525
law 1080
subst 1026 523 523 1079 1081
* 0 523
= 526 1083
refl 526
law 1085
subst 1084 306 509 964 1086
subst 1025 525 525 1082 1087
subst 1025 525 527 964 1088
refl 527
law 1090
subst 1024 526 527 1089 1091
subst 1016 1017 1017 1023 1092
subst 1016 1017 527 1018 1093
refl 529
law 1095
subst 1015 527 527 1094 1096
* 0 527
= 530 1098
refl 530
law 1100
subst 1099 306 509 964 1101
subst 1014 529 529 1097 1102
subst 1014 529 531 964 1103
refl 563
law 1105
subst 1013 530 531 1104 1106
subst 1007 562 562 1012 1107
subst 1007 562 563 964 1108
refl 579
law 1110
subst 1006 563 563 1109 1111
* 0 563
= 566 1113
refl 566
law 1115
subst 1114 306 509 964 1116
subst 1005 579 579 1112 1117
subst 1005 579 567 964 1118
refl 567
law 1120
subst 1004 566 567 1119 1121
subst 996 997 997 1003 1122
subst 996 997 567 998 1123
refl 581
law 1125
subst 995 567 567 1124 1126
* 0 567
= 570 1128
refl 570
law 1130
subst 1129 306 509 964 1131
subst 994 581 581 1127 1132
subst 994 581 571 964 1133
refl 571
law 1135
subst 993 570 571 1134 1136
subst 983 984 984 992 1137
subst 983 984 571 985 1138
refl 583
law 1140
subst 982 571 571 1139 1141
* 0 571
= 574 1143
refl 574
law 1145
subst 1144 306 509 964 1146
subst 980 583 583 1142 1147
subst 980 583 584 964 1148
refl 575
law 1150
subst 979 574 584 1149 1151
subst 971 586 586 978 1152
subst 971 586 575 964 1153
subst 954 575 575 1154 1151
= 573 1041
= 560 0
+ 555 0
= 559 1158
refl 559
law 1160
subst 1159 57 57 975 1161
= 560 485
= 554 0
= 557 981
= 549 0
+ 544 0
= 548 1167
refl 548
law 1169
subst 1168 57 57 975 1170
= 549 485
= 543 0
= 546 981
= 538 0
+ 535 0
= 537 1176
refl 537
law 1178
subst 1177 57 57 975 1179
= 538 485
= 534 0
= 533 981
= 531 0
+ 531 1
spec 3 531 964
= 1185 1008
refl 1185
law 1188
subst 1187 1 1 989 1189
= 531 2
refl 531
law 1192
subst 1191 530 531 1104 1193
subst 1184 1185 1185 1190 1194
subst 1184 1185 531 1186 1195
refl 533
law 1197
subst 1183 531 531 1196 1198
* 0 531
= 534 1200
refl 534
law 1202
subst 1201 306 509 964 1203
subst 1182 533 533 1199 1204
subst 1182 533 535 964 1205
refl 538
law 1207
subst 1181 534 535 1206 1208
subst 1175 537 537 1180 1209
subst 1175 537 538 964 1210
refl 546
law 1212
subst 1174 538 538 1211 1213
* 0 538
= 543 1215
refl 543
law 1217
subst 1216 306 509 964 1218
subst 1173 546 546 1214 1219
subst 1173 546 544 964 1220
refl 549
law 1222
subst 1172 543 544 1221 1223
subst 1166 548 548 1171 1224
subst 1166 548 549 964 1225
refl 557
law 1227
subst 1165 549 549 1226 1228
* 0 549
= 554 1230
refl 554
law 1232
subst 1231 306 509 964 1233
subst 1164 557 557 1229 1234
subst 1164 557 555 964 1235
refl 560
law 1237
subst 1163 554 555 1236 1238
subst 1157 559 559 1162 1239
subst 1157 559 560 964 1240
refl 573
law 1242
subst 1156 560 560 1241 1243
+ 0 560
= 967 1245
refl 967
law 1247
subst 1246 306 509 964 1248
subst 970 573 573 1244 1249
subst 970 573 575 964 1250
subst 970 575 575 1155 1251
mp 968 969 1252
intro 1253
mp 946 966 1254
+ 935 600
= 1256 938
spec 940 600 964
= 1256 0
= 0 938
= 938 0
* 665 937
* 665 0
= 1262 1263
= 937 0
s 659
= 1266 0
spec 486 659 964
subst 1267 663 665 964 1268
= 937 198
refl 937
law 1271
subst 1270 661 659 964 1272
subst 1265 1266 665 1269 1273
refl 1262
law 1275
subst 1264 937 665 1274 1276
* 0 937
= 938 1278
refl 938
law 1280
subst 1279 937 665 1274 1281
subst 1261 1262 679 1277 1282
subst 1261 679 624 964 1283
subst 1260 938 624 1284 1281
+ 593 0
= 622 1286
= 600 0
+ 600 1
spec 3 600 964
+ 600 0
= 1289 1291
refl 1289
law 1293
subst 1292 1 1 989 1294
= 600 2
= 599 0
= 602 981
= 596 0
= 595 1041
refl 595
law 1301
subst 1300 57 57 975 1302
= 596 485
refl 596
law 1305
subst 1304 508 509 1059 1306
subst 1299 595 595 1303 1307
subst 1299 595 596 964 1308
refl 602
law 1310
subst 1298 596 596 1309 1311
* 0 596
= 599 1313
refl 599
law 1315
subst 1314 306 509 964 1316
subst 1297 602 602 1312 1317
subst 1297 602 600 964 1318
refl 600
law 1320
subst 1296 599 600 1319 1321
subst 1288 1289 1289 1295 1322
subst 1288 1289 600 1290 1323
refl 622
law 1325
subst 1287 600 600 1324 1326
+ 0 600
= 1256 1328
= 935 0
spec 486 575 964
subst 1330 591 593 964 1331
= 935 198
refl 935
law 1334
subst 1333 575 575 1154 1335
subst 1330 935 593 1332 1336
refl 1256
law 1338
subst 1329 935 593 1337 1339
subst 1259 622 622 1327 1340
subst 1259 622 624 964 1341
subst 1259 624 938 1285 1342
mp 1257 1258 1343
intro 1344
mp 942 1255 1345
= 11 639
imp 1347 89
all 1348
imp 1349 89
imp 1350 89
+ 644 0
= 1352 8
imp 1353 89
all 1354
imp 1355 89
= 11 650
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
+ 656 0
= 1362 8
imp 1363 89
all 1364
imp 1365 89
= 11 656
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
+ 661 0
= 1372 8
imp 1373 89
all 1374
imp 1375 89
= 0 661
+ 639 0
= 1378 635
imp 1379 89
all 1380
imp 1381 89
spec 186 635 964
= 1372 635
imp 1384 89
all 1385
imp 1386 89
= 1378 661
imp 1388 89
all 1389
imp 1390 89
= 1378 8
imp 1392 89
all 1393
imp 1394 89
imp 1376 1395
imp 1391 1396
= 1378 20
imp 1398 89
all 1399
imp 1400 89
imp 113 1395
imp 1401 1402
all 1403
spec 130 639 964
spec 1404 661 1405
spec 1397 635 1406
+ 639 635
= 1408 661
spec 1389 635 964
= 1408 0
+ 57 507
+ 57 1412
+ 57 1413
+ 57 1414
+ 57 1415
+ 57 1416
+ 57 1417
+ 57 1418
+ 57 1419
= 661 0
+ 1419 57
= 1422 0
+ 1418 57
+ 57 1424
= 1425 227
= 1424 0
+ 1417 57
+ 57 1428
= 1429 227
= 1428 0
+ 1416 57
+ 57 1432
= 1433 227
= 1432 0
+ 1415 57
+ 57 1436
= 1437 227
= 1436 0
+ 1414 57
+ 57 1440
= 1441 227
= 1440 0
+ 1413 57
+ 57 1444
= 1445 227
= 1444 0
+ 1412 57
+ 57 1448
= 1449 227
= 1448 0
+ 507 57
+ 57 1452
= 1453 227
+ 507 0
+ 57 227
= 1455 1456
+ 57 8
+ 1458 0
+ 57 11
= 1459 1460
all 1461
spec 26 57 964
spec 1462 57 1463
spec 1457 57 1464
refl 1453
law 1466
subst 1454 1452 1412 1465 1467
+ 1412 0
+ 57 1455
= 1469 1470
spec 1462 507 1463
spec 1471 57 1472
subst 1451 1453 1413 1468 1473
refl 1449
law 1475
subst 1450 1448 1413 1474 1476
+ 1413 0
+ 57 1469
= 1478 1479
spec 1462 1412 1463
spec 1480 57 1481
subst 1447 1449 1414 1477 1482
refl 1445
law 1484
subst 1446 1444 1414 1483 1485
+ 1414 0
+ 57 1478
= 1487 1488
spec 1462 1413 1463
spec 1489 57 1490
subst 1443 1445 1415 1486 1491
refl 1441
law 1493
subst 1442 1440 1415 1492 1494
+ 1415 0
+ 57 1487
= 1496 1497
spec 1462 1414 1463
spec 1498 57 1499
subst 1439 1441 1416 1495 1500
refl 1437
law 1502
subst 1438 1436 1416 1501 1503
+ 1416 0
+ 57 1496
= 1505 1506
spec 1462 1415 1463
spec 1507 57 1508
subst 1435 1437 1417 1504 1509
refl 1433
law 1511
subst 1434 1432 1417 1510 1512
+ 1417 0
+ 57 1505
= 1514 1515
spec 1462 1416 1463
spec 1516 57 1517
subst 1431 1433 1418 1513 1518
refl 1429
law 1520
subst 1430 1428 1418 1519 1521
+ 1418 0
+ 57 1514
= 1523 1524
spec 1462 1417 1463
spec 1525 57 1526
subst 1427 1429 1419 1522 1527
refl 1425
law 1529
subst 1426 1424 1419 1528 1530
+ 1419 0
+ 57 1523
= 1532 1533
spec 1462 1418 1463
spec 1534 57 1535
subst 1423 1425 1420 1531 1536
s 1419
= 0 1422
+ 1419 1
s 1540
= 1541 198
add0 1419
law 1543
refl 1541
law 1545
subst 1542 1540 1419 1544 1546
addS 1419 1
law 1548
subst 1423 1541 1538 1547 1549
refl 1422
law 1551
subst 1539 1422 1538 1550 1552
= 661 198
= 656 0
s 1418
= 0 1424
+ 1418 1
s 1558
= 1559 198
add0 1418
law 1561
refl 1559
law 1563
subst 1560 1558 1418 1562 1564
addS 1418 1
law 1566
subst 1427 1559 1556 1565 1567
refl 1424
law 1569
subst 1557 1424 1556 1568 1570
= 656 198
= 650 0
s 1417
= 0 1428
+ 1417 1
s 1576
= 1577 198
add0 1417
law 1579
refl 1577
law 1581
subst 1578 1576 1417 1580 1582
addS 1417 1
law 1584
subst 1431 1577 1574 1583 1585
refl 1428
law 1587
subst 1575 1428 1574 1586 1588
= 650 198
= 648 0
s 1416
= 0 1432
+ 1416 1
s 1594
= 1595 198
add0 1416
law 1597
refl 1595
law 1599
subst 1596 1594 1416 1598 1600
addS 1416 1
law 1602
subst 1435 1595 1592 1601 1603
refl 1432
law 1605
subst 1593 1432 1592 1604 1606
= 648 198
= 644 0
s 1415
= 0 1436
+ 1415 1
s 1612
= 1613 198
add0 1415
law 1615
refl 1613
law 1617
subst 1614 1612 1415 1616 1618
addS 1415 1
law 1620
subst 1439 1613 1610 1619 1621
refl 1436
law 1623
subst 1611 1436 1610 1622 1624
= 644 198
= 639 0
s 1414
= 0 1440
+ 1414 1
s 1630
= 1631 198
add0 1414
law 1633
refl 1631
law 1635
subst 1632 1630 1414 1634 1636
addS 1414 1
law 1638
subst 1443 1631 1628 1637 1639
refl 1440
law 1641
subst 1629 1440 1628 1640 1642
= 639 198
= 635 0
s 1413
= 0 1444
+ 1413 1
s 1648
= 1649 198
add0 1413
law 1651
refl 1649
law 1653
subst 1650 1648 1413 1652 1654
addS 1413 1
law 1656
subst 1447 1649 1646 1655 1657
refl 1444
law 1659
subst 1647 1444 1646 1658 1660
= 635 198
= 630 0
s 1412
= 0 1448
+ 1412 1
s 1666
= 1667 198
add0 1412
law 1669
refl 1667
law 1671
subst 1668 1666 1412 1670 1672
addS 1412 1
law 1674
subst 1451 1667 1664 1673 1675
refl 1448
law 1677
subst 1665 1448 1664 1676 1678
= 630 198
= 626 0
s 507
= 0 1452
= 1452 0
+ 507 1
s 1685
= 1686 198
add0 507
law 1688
refl 1686
law 1690
subst 1687 1685 507 1689 1691
addS 507 1
law 1693
subst 1684 1686 1682 1692 1694
refl 1452
law 1696
subst 1683 1452 1682 1695 1697
= 626 198
= 0 507
= 507 0
+ 57 1
s 1702
= 1703 198
add0 57
law 1705
refl 1703
law 1707
subst 1704 1702 57 1706 1708
addS 57 1
law 1710
subst 1701 1703 306 1709 1711
refl 507
law 1713
subst 1700 507 306 1712 1714
refl 626
law 1716
subst 1699 306 507 1715 1717
subst 1681 1682 1452 1698 1718
subst 1681 1452 1412 1465 1719
refl 630
law 1721
subst 1680 626 1412 1720 1722
subst 1663 1664 1448 1679 1723
subst 1663 1448 1413 1474 1724
refl 635
law 1726
subst 1662 630 1413 1725 1727
subst 1645 1646 1444 1661 1728
subst 1645 1444 1414 1483 1729
refl 639
law 1731
subst 1644 635 1414 1730 1732
subst 1627 1628 1440 1643 1733
subst 1627 1440 1415 1492 1734
refl 644
law 1736
subst 1626 639 1415 1735 1737
subst 1609 1610 1436 1625 1738
subst 1609 1436 1416 1501 1739
refl 648
law 1741
subst 1608 644 1416 1740 1742
subst 1591 1592 1432 1607 1743
subst 1591 1432 1417 1510 1744
refl 650
law 1746
subst 1590 648 1417 1745 1747
subst 1573 1574 1428 1589 1748
subst 1573 1428 1418 1519 1749
refl 656
law 1751
subst 1572 650 1418 1750 1752
subst 1555 1556 1424 1571 1753
subst 1555 1424 1419 1528 1754
refl 661
law 1756
subst 1554 656 1419 1755 1757
subst 1421 1538 1422 1553 1758
subst 1421 1422 1420 1537 1759
subst 1377 661 1420 1760 1757
+ 1415 1414
= 1762 0
+ 1414 1414
+ 57 1764
= 1765 227
= 1764 0
+ 1413 1414
+ 57 1768
= 1769 227
= 1768 0
+ 1412 1414
+ 57 1772
= 1773 227
= 1772 0
+ 507 1414
+ 57 1776
= 1777 227
spec 1457 1414 1464
refl 1777
law 1780
subst 1778 1776 1416 1779 1781
spec 1471 1414 1472
subst 1775 1777 1417 1782 1783
refl 1773
law 1785
subst 1774 1772 1417 1784 1786
spec 1480 1414 1481
subst 1771 1773 1418 1787 1788
refl 1769
law 1790
subst 1770 1768 1418 1789 1791
spec 1489 1414 1490
subst 1767 1769 1419 1792 1793
refl 1765
law 1795
subst 1766 1764 1419 1794 1796
spec 1498 1414 1499
subst 1763 1765 1420 1797 1798
+ 1415 635
= 1800 1496
refl 1800
law 1802
subst 1801 635 1414 1730 1803
+ 0 635
= 1408 1805
refl 1408
law 1807
subst 1806 639 1415 1735 1808
subst 1411 1800 1762 1804 1809
subst 1411 1762 1420 1799 1810
subst 1411 1420 661 1761 1811
mp 1409 1410 1812
intro 1813
mp 1391 1407 1814
= 635 1
imp 1816 89
* 661 0
= 1818 635
imp 1819 89
all 1820
imp 1821 89
= 1818 8
imp 1823 89
all 1824
imp 1825 89
imp 197 1376
imp 1826 1827
spec 414 661 964
spec 1828 635 1829
* 661 665
+ 1831 635
= 1818 1832
imp 1833 89
all 1834
imp 1835 89
= 1818 1831
imp 1837 89
all 1838
imp 1839 89
+ 1831 8
= 1818 1841
imp 1842 89
all 1843
imp 1844 89
imp 1845 1826
imp 1840 1846
= 1818 20
imp 1848 89
all 1849
imp 1850 89
= 1818 21
imp 1852 89
all 1853
imp 1854 89
imp 1855 1826
imp 1851 1856
all 1857
spec 703 661 964
spec 1858 1831 1859
spec 1847 635 1860
= 1831 1831
spec 1838 665 964
refl 1831
law 1864
mp 1862 1863 1865
intro 1866
mp 1840 1861 1867
= 0 1832
= 1832 0
+ 552 635
+ 552 0
= 1871 1872
refl 1871
law 1874
subst 1873 635 633 964 1875
= 1832 1805
= 1831 0
* 659 0
= 719 1879
= 665 0
+ 665 1
spec 3 665 964
+ 665 0
= 1882 1884
refl 1882
law 1886
subst 1885 1 1 989 1887
= 665 2
= 664 0
= 705 981
refl 705
law 1892
subst 1891 600 600 1324 1893
* 0 600
= 664 1895
refl 664
law 1897
subst 1896 306 509 964 1898
subst 1890 705 705 1894 1899
subst 1890 705 665 964 1900
refl 665
law 1902
subst 1889 664 665 1901 1903
subst 1881 1882 1882 1888 1904
subst 1881 1882 665 1883 1905
refl 719
law 1907
subst 1880 665 665 1906 1908
* 0 665
= 1831 1910
subst 1911 661 659 964 1865
subst 1878 719 719 1909 1912
subst 1878 719 552 964 1913
refl 1832
law 1915
subst 1877 1831 552 1914 1916
subst 1870 1871 723 1876 1917
subst 1870 723 575 964 1918
subst 1869 1832 575 1919 1916
subst 971 575 1832 1920 1154
subst 930 0 661 964 964
subst 1826 575 1832 1921 1922
mp 1836 1868 1923
mp 1822 1830 1924
nz 630
law 1926
mp 1817 1925 1927
mp 1387 1815 1928
mp 1382 1383 1929
intro 1930
spec 219 0 964
spec 218 661 1932
mp 926 1933 964
mp 1376 1934 964
mp 1377 1931 1935
intro 1936
spec 241 0 964
spec 240 656 1938
mp 1371 1939 964
mp 1376 1937 1940
mp 89 964 1941
intro 1942
= 0 656
+ 648 0
= 1945 644
imp 1946 89
all 1947
imp 1948 89
spec 186 644 964
= 1362 644
imp 1951 89
all 1952
imp 1953 89
= 1945 656
imp 1955 89
all 1956
imp 1957 89
= 1945 8
imp 1959 89
all 1960
imp 1961 89
imp 1366 1962
imp 1958 1963
= 1945 20
imp 1965 89
all 1966
imp 1967 89
imp 113 1962
imp 1968 1969
all 1970
spec 130 648 964
spec 1971 656 1972
spec 1964 644 1973
+ 648 306
= 1975 656
spec 1956 306 964
= 1975 0
subst 1944 656 1419 1755 1752
+ 1417 507
= 1980 0
+ 1416 507
+ 57 1982
= 1983 227
= 1982 0
+ 1415 507
+ 57 1986
= 1987 227
= 1986 0
+ 1414 507
+ 57 1990
= 1991 227
= 1990 0
+ 1413 507
+ 57 1994
= 1995 227
= 1994 0
+ 1412 507
+ 57 1998
= 1999 227
= 1998 0
+ 507 507
+ 57 2002
= 2003 227
spec 1457 507 1464
refl 2003
law 2006
subst 2004 2002 1413 2005 2007
spec 1471 507 1472
subst 2001 2003 1414 2008 2009
refl 1999
law 2011
subst 2000 1998 1414 2010 2012
spec 1480 507 1481
subst 1997 1999 1415 2013 2014
refl 1995
law 2016
subst 1996 1994 1415 2015 2017
spec 1489 507 1490
subst 1993 1995 1416 2018 2019
refl 1991
law 2021
subst 1992 1990 1416 2020 2022
spec 1498 507 1499
subst 1989 1991 1417 2023 2024
refl 1987
law 2026
subst 1988 1986 1417 2025 2027
spec 1507 507 1508
subst 1985 1987 1418 2028 2029
refl 1983
law 2031
subst 1984 1982 1418 2030 2032
spec 1516 507 1517
subst 1981 1983 1419 2033 2034
+ 1417 306
= 2036 1514
refl 2036
law 2038
subst 2037 306 507 1715 2039
+ 0 306
= 1975 2041
refl 1975
law 2043
subst 2042 648 1417 1745 2044
subst 1978 2036 1980 2040 2045
subst 1978 1980 1419 2035 2046
subst 1978 1419 656 1979 2047
mp 1976 1977 2048
intro 2049
mp 1958 1974 2050
= 644 1
imp 2052 89
* 656 0
= 2054 644
imp 2055 89
all 2056
imp 2057 89
= 2054 8
imp 2059 89
all 2060
imp 2061 89
imp 197 1366
imp 2062 2063
spec 414 656 964
spec 2064 644 2065
* 656 726
+ 2067 644
= 2054 2068
imp 2069 89
all 2070
imp 2071 89
= 2054 2067
imp 2073 89
all 2074
imp 2075 89
+ 2067 8
= 2054 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 2062
imp 2076 2082
= 2054 20
imp 2084 89
all 2085
imp 2086 89
= 2054 21
imp 2088 89
all 2089
imp 2090 89
imp 2091 2062
imp 2087 2092
all 2093
spec 703 656 964
spec 2094 2067 2095
spec 2083 644 2096
= 2067 2067
spec 2074 726 964
refl 2067
law 2100
mp 2098 2099 2101
intro 2102
mp 2076 2097 2103
= 0 2068
= 2068 0
+ 755 644
+ 755 0
= 2107 2108
refl 2107
law 2110
subst 2109 644 642 964 2111
+ 0 644
= 2068 2113
= 2067 0
* 654 0
= 757 2116
= 726 0
= 725 1884
refl 725
law 2120
subst 2119 57 57 975 2121
= 726 485
refl 726
law 2124
subst 2123 664 665 1901 2125
subst 2118 725 725 2122 2126
subst 2118 725 726 964 2127
refl 757
law 2129
subst 2117 726 726 2128 2130
* 0 726
= 2067 2132
subst 2133 656 654 964 2101
subst 2115 757 757 2131 2134
subst 2115 757 755 964 2135
refl 2068
law 2137
subst 2114 2067 755 2136 2138
subst 2106 2107 761 2112 2139
subst 2106 761 575 964 2140
subst 2105 2068 575 2141 2138
subst 971 575 2068 2142 1154
subst 930 0 656 964 964
subst 2062 575 2068 2143 2144
mp 2072 2104 2145
mp 2058 2066 2146
nz 639
law 2148
mp 2053 2147 2149
mp 1954 2051 2150
mp 1949 1950 2151
intro 2152
spec 218 656 1932
mp 1370 2154 964
mp 1366 2155 964
mp 1944 2153 2156
mp 89 964 2157
intro 2158
mp 1371 1943 2159
intro 2160
dne 2161
intro 2162
spec 240 650 1938
mp 1361 2164 964
mp 1366 2163 2165
mp 89 964 2166
intro 2167
= 11 648
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
+ 650 0
= 2174 8
imp 2175 89
all 2176
imp 2177 89
= 0 650
+ 626 0
= 2180 306
imp 2181 89
all 2182
imp 2183 89
spec 186 306 964
= 2174 306
imp 2186 89
all 2187
imp 2188 89
= 2180 650
imp 2190 89
all 2191
imp 2192 89
= 2180 8
imp 2194 89
all 2195
imp 2196 89
imp 2178 2197
imp 2193 2198
= 2180 20
imp 2200 89
all 2201
imp 2202 89
imp 113 2197
imp 2203 2204
all 2205
spec 130 626 964
spec 2206 650 2207
spec 2199 306 2208
+ 626 639
= 2210 650
spec 2191 639 964
= 2210 0
subst 2179 650 1418 1750 1747
+ 1412 1415
= 2215 0
+ 507 1415
+ 57 2217
= 2218 227
spec 1457 1415 1464
refl 2218
law 2221
subst 2219 2217 1417 2220 2222
spec 1471 1415 1472
subst 2216 2218 1418 2223 2224
+ 1412 639
= 2226 1469
refl 2226
law 2228
subst 2227 639 1415 1735 2229
+ 0 639
= 2210 2231
refl 2210
law 2233
subst 2232 626 1412 1720 2234
subst 2213 2226 2215 2230 2235
subst 2213 2215 1418 2225 2236
subst 2213 1418 650 2214 2237
mp 2211 2212 2238
intro 2239
mp 2193 2209 2240
= 306 1
imp 2242 89
* 650 0
= 2244 306
imp 2245 89
all 2246
imp 2247 89
= 2244 8
imp 2249 89
all 2250
imp 2251 89
imp 197 2178
imp 2252 2253
spec 414 650 964
spec 2254 306 2255
* 650 730
+ 2257 306
= 2244 2258
imp 2259 89
all 2260
imp 2261 89
= 2244 2257
imp 2263 89
all 2264
imp 2265 89
+ 2257 8
= 2244 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 2252
imp 2266 2272
= 2244 20
imp 2274 89
all 2275
imp 2276 89
= 2244 21
imp 2278 89
all 2279
imp 2280 89
imp 2281 2252
imp 2277 2282
all 2283
spec 703 650 964
spec 2284 2257 2285
spec 2273 306 2286
= 2257 2257
spec 2264 730 964
refl 2257
law 2290
mp 2288 2289 2291
intro 2292
mp 2266 2287 2293
= 0 2258
= 2258 0
+ 560 306
+ 560 0
= 2297 2298
refl 2297
law 2300
subst 2299 306 509 964 2301
= 2258 2041
= 2257 0
* 608 0
= 799 2305
= 730 0
+ 764 0
= 768 2308
refl 768
law 2310
subst 2309 57 57 975 2311
= 730 485
= 729 0
= 766 981
= 642 0
= 641 1291
refl 641
law 2318
subst 2317 57 57 975 2319
= 642 485
refl 642
law 2322
subst 2321 599 600 1319 2323
subst 2316 641 641 2320 2324
subst 2316 641 642 964 2325
refl 766
law 2327
subst 2315 642 642 2326 2328
* 0 642
= 729 2330
refl 729
law 2332
subst 2331 306 509 964 2333
subst 2314 766 766 2329 2334
subst 2314 766 764 964 2335
refl 730
law 2337
subst 2313 729 764 2336 2338
subst 2307 768 768 2312 2339
subst 2307 768 730 964 2340
refl 799
law 2342
subst 2306 730 730 2341 2343
* 0 730
= 2257 2345
subst 2346 650 608 964 2291
subst 2304 799 799 2344 2347
subst 2304 799 560 964 2348
refl 2258
law 2350
subst 2303 2257 560 2349 2351
subst 2296 2297 803 2302 2352
subst 2296 803 575 964 2353
subst 2295 2258 575 2354 2351
subst 971 575 2258 2355 1154
subst 930 0 650 964 964
subst 2252 575 2258 2356 2357
mp 2262 2294 2358
mp 2248 2256 2359
nz 57
law 2361
mp 2243 2360 2362
mp 2189 2241 2363
mp 2184 2185 2364
intro 2365
spec 218 650 1932
mp 1360 2367 964
mp 2178 2368 964
mp 2179 2366 2369
intro 2370
spec 240 648 1938
mp 2173 2372 964
mp 2178 2371 2373
mp 89 964 2374
intro 2375
= 11 644
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
= 0 648
= 307 57
imp 2383 89
all 2384
imp 2385 89
spec 186 57 964
= 1945 57
imp 2388 89
all 2389
imp 2390 89
= 307 648
imp 2392 89
all 2393
imp 2394 89
imp 1962 311
imp 2395 2396
imp 113 311
imp 334 2398
all 2399
spec 130 306 964
spec 2400 648 2401
spec 2397 57 2402
+ 306 639
= 2404 648
spec 2393 639 964
= 2404 0
subst 2382 648 1417 1745 1742
+ 507 639
= 2409 1455
refl 2409
law 2411
subst 2410 639 1415 1735 2412
= 2404 2231
refl 2404
law 2415
subst 2414 306 507 1715 2416
subst 2407 2409 2217 2413 2417
subst 2407 2217 1417 2220 2418
subst 2407 1417 648 2408 2419
mp 2405 2406 2420
intro 2421
mp 2395 2403 2422
= 57 1
imp 2424 89
* 648 0
= 2426 57
imp 2427 89
all 2428
imp 2429 89
= 2426 8
imp 2431 89
all 2432
imp 2433 89
imp 197 1962
imp 2434 2435
spec 414 648 964
spec 2436 57 2437
* 648 563
+ 2439 57
= 2426 2440
imp 2441 89
all 2442
imp 2443 89
= 2426 2439
imp 2445 89
all 2446
imp 2447 89
+ 2439 8
= 2426 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 2434
imp 2448 2454
= 2426 20
imp 2456 89
all 2457
imp 2458 89
= 2426 21
imp 2460 89
all 2461
imp 2462 89
imp 2463 2434
imp 2459 2464
all 2465
spec 703 648 964
spec 2466 2439 2467
spec 2455 57 2468
= 2439 2439
spec 2446 563 964
refl 2439
law 2472
mp 2470 2471 2473
intro 2474
mp 2448 2469 2475
= 0 2440
= 2440 0
= 2440 485
= 2439 0
* 527 0
= 817 2481
refl 817
law 2483
subst 2482 563 563 1109 2484
= 2439 1113
subst 2486 648 527 964 2473
subst 2480 817 817 2485 2487
subst 2480 817 584 964 2488
refl 2440
law 2490
subst 2479 2439 584 2489 2491
subst 2478 586 586 978 2492
subst 2478 586 575 964 2493
subst 2477 2440 575 2494 2491
subst 971 575 2440 2495 1154
subst 930 0 648 964 964
subst 2434 575 2440 2496 2497
mp 2444 2476 2498
mp 2430 2438 2499
nz 1
law 2501
mp 2425 2500 2502
mp 2391 2423 2503
mp 2386 2387 2504
intro 2505
spec 218 648 1932
mp 2172 2507 964
mp 1962 2508 964
mp 2382 2506 2509
intro 2510
spec 240 644 1938
mp 2381 2512 964
mp 1962 2511 2513
mp 89 964 2514
intro 2515
= 0 644
+ 635 0
= 2518 630
imp 2519 89
all 2520
imp 2521 89
spec 186 630 964
= 1352 630
imp 2524 89
all 2525
imp 2526 89
= 2518 644
imp 2528 89
all 2529
imp 2530 89
= 2518 8
imp 2532 89
all 2533
imp 2534 89
imp 1356 2535
imp 2531 2536
= 2518 20
imp 2538 89
all 2539
imp 2540 89
imp 113 2535
imp 2541 2542
all 2543
spec 130 635 964
spec 2544 644 2545
spec 2537 630 2546
+ 635 306
= 2548 644
spec 2529 306 964
= 2548 0
subst 2517 644 1416 1740 1737
+ 1414 306
= 2553 1487
refl 2553
law 2555
subst 2554 306 507 1715 2556
= 2548 2041
refl 2548
law 2559
subst 2558 635 1414 1730 2560
subst 2551 2553 1990 2557 2561
subst 2551 1990 1416 2020 2562
subst 2551 1416 644 2552 2563
mp 2549 2550 2564
intro 2565
mp 2531 2547 2566
= 630 1
imp 2568 89
* 644 0
= 2570 630
imp 2571 89
all 2572
imp 2573 89
= 2570 8
imp 2575 89
all 2576
imp 2577 89
imp 197 1356
imp 2578 2579
spec 414 644 964
spec 2580 630 2581
* 644 824
+ 2583 630
= 2570 2584
imp 2585 89
all 2586
imp 2587 89
= 2570 2583
imp 2589 89
all 2590
imp 2591 89
+ 2583 8
= 2570 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 2578
imp 2592 2598
= 2570 20
imp 2600 89
all 2601
imp 2602 89
= 2570 21
imp 2604 89
all 2605
imp 2606 89
imp 2607 2578
imp 2603 2608
all 2609
spec 703 644 964
spec 2610 2583 2611
spec 2599 630 2612
= 2583 2583
spec 2590 824 964
refl 2583
law 2616
mp 2614 2615 2617
intro 2618
mp 2592 2613 2619
= 0 2584
= 2584 0
+ 845 630
+ 845 0
= 2623 2624
refl 2623
law 2626
subst 2625 630 523 964 2627
+ 0 630
= 2584 2629
= 2583 0
* 642 0
= 847 2632
= 824 0
+ 612 0
= 823 2635
refl 823
law 2637
subst 2636 57 57 975 2638
= 824 485
= 611 0
= 821 981
= 608 0
= 607 1019
refl 607
law 2645
subst 2644 57 57 975 2646
= 608 485
refl 608
law 2649
subst 2648 526 527 1089 2650
subst 2643 607 607 2647 2651
subst 2643 607 608 964 2652
refl 821
law 2654
subst 2642 608 608 2653 2655
* 0 608
= 611 2657
refl 611
law 2659
subst 2658 306 509 964 2660
subst 2641 821 821 2656 2661
subst 2641 821 612 964 2662
refl 824
law 2664
subst 2640 611 612 2663 2665
subst 2634 823 823 2639 2666
subst 2634 823 824 964 2667
refl 847
law 2669
subst 2633 824 824 2668 2670
* 0 824
= 2583 2672
subst 2673 644 642 964 2617
subst 2631 847 847 2671 2674
subst 2631 847 845 964 2675
refl 2584
law 2677
subst 2630 2583 845 2676 2678
subst 2622 2623 849 2628 2679
subst 2622 849 575 964 2680
subst 2621 2584 575 2681 2678
subst 971 575 2584 2682 1154
subst 930 0 644 964 964
subst 2578 575 2584 2683 2684
mp 2588 2620 2685
mp 2574 2582 2686
nz 626
law 2688
mp 2569 2687 2689
mp 2527 2567 2690
mp 2522 2523 2691
intro 2692
spec 218 644 1932
mp 2380 2694 964
mp 1356 2695 964
mp 2517 2693 2696
mp 89 964 2697
intro 2698
mp 2381 2516 2699
intro 2700
dne 2701
mp 89 964 2702
intro 2703
mp 2173 2376 2704
intro 2705
dne 2706
mp 89 964 2707
intro 2708
mp 1361 2168 2709
intro 2710
dne 2711
intro 2712
spec 240 639 1938
mp 1351 2714 964
mp 1356 2713 2715
mp 89 964 2716
intro 2717
= 11 630
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
= 11 635
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
= 0 639
= 1378 639
imp 2730 89
all 2731
imp 2732 89
imp 1395 1395
imp 2733 2734
spec 1404 639 1405
spec 2735 635 2736
+ 639 1
= 2738 639
spec 2731 1 964
= 2738 0
subst 2729 639 1415 1735 1732
= 2738 2
refl 2738
law 2744
subst 2743 639 1415 1735 2745
subst 2741 1612 1415 1616 2746
subst 2741 1415 639 2742 2747
mp 2739 2740 2748
intro 2749
mp 2733 2737 2750
* 639 0
= 2752 635
imp 2753 89
all 2754
imp 2755 89
= 2752 8
imp 2757 89
all 2758
imp 2759 89
imp 197 1395
imp 2760 2761
spec 414 639 964
spec 2762 635 2763
* 639 712
+ 2765 635
= 2752 2766
imp 2767 89
all 2768
imp 2769 89
= 2752 2765
imp 2771 89
all 2772
imp 2773 89
+ 2765 8
= 2752 2775
imp 2776 89
all 2777
imp 2778 89
imp 2779 2760
imp 2774 2780
= 2752 20
imp 2782 89
all 2783
imp 2784 89
= 2752 21
imp 2786 89
all 2787
imp 2788 89
imp 2789 2760
imp 2785 2790
all 2791
spec 703 639 964
spec 2792 2765 2793
spec 2781 635 2794
= 2765 2765
spec 2772 712 964
refl 2765
law 2798
mp 2796 2797 2799
intro 2800
mp 2774 2795 2801
= 0 2766
= 2766 0
= 2766 1805
= 2765 0
* 600 0
= 873 2807
= 712 0
+ 712 1
spec 3 712 964
+ 712 0
= 2810 2812
refl 2810
law 2814
subst 2813 1 1 989 2815
= 712 2
= 711 0
= 857 981
= 659 0
+ 654 0
= 658 2821
refl 658
law 2823
subst 2822 57 57 975 2824
= 659 485
= 653 0
= 853 981
= 633 0
= 632 1030
refl 632
law 2831
subst 2830 57 57 975 2832
= 633 485
refl 633
law 2835
subst 2834 522 523 1074 2836
subst 2829 632 632 2833 2837
subst 2829 632 633 964 2838
refl 853
law 2840
subst 2828 633 633 2839 2841
* 0 633
= 653 2843
refl 653
law 2845
subst 2844 306 509 964 2846
subst 2827 853 853 2842 2847
subst 2827 853 654 964 2848
refl 659
law 2850
subst 2826 653 654 2849 2851
subst 2820 658 658 2825 2852
subst 2820 658 659 964 2853
refl 857
law 2855
subst 2819 659 659 2854 2856
* 0 659
= 711 2858
refl 711
law 2860
subst 2859 306 509 964 2861
subst 2818 857 857 2857 2862
subst 2818 857 712 964 2863
refl 712
law 2865
subst 2817 711 712 2864 2866
subst 2809 2810 2810 2816 2867
subst 2809 2810 712 2811 2868
refl 873
law 2870
subst 2808 712 712 2869 2871
* 0 712
= 2765 2873
subst 2874 639 600 964 2799
subst 2806 873 873 2872 2875
subst 2806 873 552 964 2876
refl 2766
law 2878
subst 2805 2765 552 2877 2879
subst 2804 1871 723 1876 2880
subst 2804 723 575 964 2881
subst 2803 2766 575 2882 2879
subst 971 575 2766 2883 1154
subst 930 0 639 964 964
subst 2760 575 2766 2884 2885
mp 2770 2802 2886
mp 2756 2764 2887
mp 1817 2888 1927
mp 1382 2751 2889
mp 1382 1383 2890
intro 2891
spec 218 639 1932
mp 1350 2893 964
mp 1395 2894 964
mp 2729 2892 2895
intro 2896
spec 240 635 1938
mp 2728 2898 964
mp 1395 2897 2899
mp 89 964 2900
intro 2901
= 0 635
= 2518 306
imp 2904 89
all 2905
imp 2906 89
= 2180 635
imp 2908 89
all 2909
imp 2910 89
imp 2535 2197
imp 2911 2912
spec 2206 635 2207
spec 2913 306 2914
+ 626 306
= 2916 635
spec 2909 306 964
= 2916 0
subst 2903 635 1414 1730 1727
+ 1412 306
= 2921 1469
refl 2921
law 2923
subst 2922 306 507 1715 2924
= 2916 2041
refl 2916
law 2927
subst 2926 626 1412 1720 2928
subst 2919 2921 1998 2925 2929
subst 2919 1998 1414 2010 2930
subst 2919 1414 635 2920 2931
mp 2917 2918 2932
intro 2933
mp 2911 2915 2934
* 635 0
= 2936 306
imp 2937 89
all 2938
imp 2939 89
= 2936 8
imp 2941 89
all 2942
imp 2943 89
imp 197 2535
imp 2944 2945
spec 414 635 964
spec 2946 306 2947
* 635 774
+ 2949 306
= 2936 2950
imp 2951 89
all 2952
imp 2953 89
= 2936 2949
imp 2955 89
all 2956
imp 2957 89
+ 2949 8
= 2936 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 2944
imp 2958 2964
= 2936 20
imp 2966 89
all 2967
imp 2968 89
= 2936 21
imp 2970 89
all 2971
imp 2972 89
imp 2973 2944
imp 2969 2974
all 2975
spec 703 635 964
spec 2976 2949 2977
spec 2965 306 2978
= 2949 2949
spec 2956 774 964
refl 2949
law 2982
mp 2980 2981 2983
intro 2984
mp 2958 2979 2985
= 0 2950
= 2950 0
= 2950 2041
= 2949 0
* 633 0
= 892 2991
= 774 0
+ 876 0
= 880 2994
refl 880
law 2996
subst 2995 57 57 975 2997
= 774 485
= 773 0
= 878 981
refl 878
law 3002
subst 3001 726 726 2128 3003
= 773 2132
refl 773
law 3006
subst 3005 306 509 964 3007
subst 3000 878 878 3004 3008
subst 3000 878 876 964 3009
refl 774
law 3011
subst 2999 773 876 3010 3012
subst 2993 880 880 2998 3013
subst 2993 880 774 964 3014
refl 892
law 3016
subst 2992 774 774 3015 3017
* 0 774
= 2949 3019
subst 3020 635 633 964 2983
subst 2990 892 892 3018 3021
subst 2990 892 560 964 3022
refl 2950
law 3024
subst 2989 2949 560 3023 3025
subst 2988 2297 803 2302 3026
subst 2988 803 575 964 3027
subst 2987 2950 575 3028 3025
subst 971 575 2950 3029 1154
subst 930 0 635 964 964
subst 2944 575 2950 3030 3031
mp 2954 2986 3032
mp 2940 2948 3033
mp 2243 3034 2362
mp 2907 2935 3035
mp 2184 2185 3036
intro 3037
spec 218 635 1932
mp 2727 3039 964
mp 2535 3040 964
mp 2903 3038 3041
mp 89 964 3042
intro 3043
mp 2728 2902 3044
intro 3045
dne 3046
intro 3047
spec 240 630 1938
mp 2723 3049 964
mp 2535 3048 3050
mp 89 964 3051
intro 3052
= 11 626
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
+ 630 0
= 3059 8
imp 3060 89
all 3061
imp 3062 89
= 0 630
= 3059 57
imp 3065 89
all 3066
imp 3067 89
= 307 630
imp 3069 89
all 3070
imp 3071 89
imp 3063 311
imp 3072 3073
spec 2400 630 2401
spec 3074 57 3075
+ 306 306
= 3077 630
spec 3070 306 964
= 3077 0
subst 3064 630 1413 1725 1722
+ 507 306
= 3082 1455
refl 3082
law 3084
subst 3083 306 507 1715 3085
= 3077 2041
refl 3077
law 3088
subst 3087 306 507 1715 3089
subst 3080 3082 2002 3086 3090
subst 3080 2002 1413 2005 3091
subst 3080 1413 630 3081 3092
mp 3078 3079 3093
intro 3094
mp 3072 3076 3095
* 630 0
= 3097 57
imp 3098 89
all 3099
imp 3100 89
= 3097 8
imp 3102 89
all 3103
imp 3104 89
imp 197 3063
imp 3105 3106
spec 414 630 964
spec 3107 57 3108
* 630 567
+ 3110 57
= 3097 3111
imp 3112 89
all 3113
imp 3114 89
= 3097 3110
imp 3116 89
all 3117
imp 3118 89
+ 3110 8
= 3097 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 3105
imp 3119 3125
= 3097 20
imp 3127 89
all 3128
imp 3129 89
= 3097 21
imp 3131 89
all 3132
imp 3133 89
imp 3134 3105
imp 3130 3135
all 3136
spec 703 630 964
spec 3137 3110 3138
spec 3126 57 3139
= 3110 3110
spec 3117 567 964
refl 3110
law 3143
mp 3141 3142 3144
intro 3145
mp 3119 3140 3146
= 0 3111
= 3111 0
= 3111 485
= 3110 0
* 523 0
= 902 3152
refl 902
law 3154
subst 3153 567 567 1124 3155
= 3110 1128
subst 3157 630 523 964 3144
subst 3151 902 902 3156 3158
subst 3151 902 584 964 3159
refl 3111
law 3161
subst 3150 3110 584 3160 3162
subst 3149 586 586 978 3163
subst 3149 586 575 964 3164
subst 3148 3111 575 3165 3162
subst 971 575 3111 3166 1154
subst 930 0 630 964 964
subst 3105 575 3111 3167 3168
mp 3115 3147 3169
mp 3101 3109 3170
mp 2425 3171 2502
mp 3068 3096 3172
mp 2386 2387 3173
intro 3174
spec 218 630 1932
mp 2722 3176 964
mp 3063 3177 964
mp 3064 3175 3178
intro 3179
spec 240 626 1938
mp 3058 3181 964
mp 3063 3180 3182
mp 89 964 3183
intro 3184
= 11 306
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
= 0 626
= 2180 626
imp 3192 89
all 3193
imp 3194 89
imp 2197 2197
imp 3195 3196
spec 2206 626 2207
spec 3197 306 3198
+ 626 1
= 3200 626
spec 3193 1 964
= 3200 0
subst 3191 626 1412 1720 1717
= 3200 2
refl 3200
law 3206
subst 3205 626 1412 1720 3207
subst 3203 1666 1412 1670 3208
subst 3203 1412 626 3204 3209
mp 3201 3202 3210
intro 3211
mp 3195 3199 3212
* 626 0
= 3214 306
imp 3215 89
all 3216
imp 3217 89
= 3214 8
imp 3219 89
all 3220
imp 3221 89
imp 197 2197
imp 3222 3223
spec 414 626 964
spec 3224 306 3225
* 626 909
+ 3227 306
= 3214 3228
imp 3229 89
all 3230
imp 3231 89
= 3214 3227
imp 3233 89
all 3234
imp 3235 89
+ 3227 8
= 3214 3237
imp 3238 89
all 3239
imp 3240 89
imp 3241 3222
imp 3236 3242
= 3214 20
imp 3244 89
all 3245
imp 3246 89
= 3214 21
imp 3248 89
all 3249
imp 3250 89
imp 3251 3222
imp 3247 3252
all 3253
spec 703 626 964
spec 3254 3227 3255
spec 3243 306 3256
= 3227 3227
spec 3234 909 964
refl 3227
law 3260
mp 3258 3259 3261
intro 3262
mp 3236 3257 3263
= 0 3228
= 3228 0
= 3228 2041
= 3227 0
* 596 0
= 921 3269
= 909 0
+ 906 0
= 908 3272
refl 908
law 3274
subst 3273 57 57 975 3275
= 909 485
= 905 0
= 904 981
refl 904
law 3280
subst 3279 712 712 2869 3281
= 905 2873
refl 905
law 3284
subst 3283 306 509 964 3285
subst 3278 904 904 3282 3286
subst 3278 904 906 964 3287
refl 909
law 3289
subst 3277 905 906 3288 3290
subst 3271 908 908 3276 3291
subst 3271 908 909 964 3292
refl 921
law 3294
subst 3270 909 909 3293 3295
* 0 909
= 3227 3297
subst 3298 626 596 964 3261
subst 3268 921 921 3296 3299
subst 3268 921 560 964 3300
refl 3228
law 3302
subst 3267 3227 560 3301 3303
subst 3266 2297 803 2302 3304
subst 3266 803 575 964 3305
subst 3265 3228 575 3306 3303
subst 971 575 3228 3307 1154
subst 930 0 626 964 964
subst 3222 575 3228 3308 3309
mp 3232 3264 3310
mp 3218 3226 3311
mp 2243 3312 2362
mp 2184 3213 3313
mp 2184 2185 3314
intro 3315
spec 218 626 1932
mp 3057 3317 964
mp 2197 3318 964
mp 3191 3316 3319
intro 3320
spec 240 306 1938
mp 3190 3322 964
mp 2197 3321 3323
mp 89 964 3324
intro 3325
= 0 306
= 307 306
imp 3328 89
all 3329
imp 3330 89
imp 311 311
imp 3331 3332
spec 2400 306 2401
spec 3333 57 3334
+ 306 1
= 3336 306
spec 3329 1 964
= 3336 0
refl 306
law 3340
subst 3327 306 507 1715 3341
= 3336 2
refl 3336
law 3344
subst 3343 306 507 1715 3345
subst 3339 1685 507 1689 3346
subst 3339 507 306 3342 3347
mp 3337 3338 3348
intro 3349
mp 3331 3335 3350
= 501 57
imp 3352 89
all 3353
imp 3354 89
= 501 8
imp 3356 89
all 3357
imp 3358 89
imp 197 311
imp 3359 3360
spec 414 306 964
spec 3361 57 3362
= 501 575
imp 3364 89
all 3365
imp 3366 89
= 501 574
imp 3368 89
all 3369
imp 3370 89
+ 574 8
= 501 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 3359
imp 3371 3377
= 501 20
imp 3379 89
all 3380
imp 3381 89
= 501 21
imp 3383 89
all 3384
imp 3385 89
imp 3386 3359
imp 3382 3387
all 3388
spec 703 306 964
spec 3389 574 3390
spec 3378 57 3391
= 574 574
spec 3369 571 964
mp 3393 3394 1146
intro 3395
mp 3371 3392 3396
subst 971 575 575 1155 1154
subst 930 0 306 964 964
subst 3359 575 575 3398 3399
mp 3367 3397 3400
mp 3355 3363 3401
mp 2425 3402 2502
mp 2386 3351 3403
mp 2386 2387 3404
intro 3405
spec 218 306 1932
mp 3189 3407 964
mp 311 3408 964
mp 3327 3406 3409
mp 89 964 3410
intro 3411
mp 3190 3326 3412
intro 3413
dne 3414
mp 89 964 3415
intro 3416
mp 3058 3185 3417
intro 3418
dne 3419
mp 89 964 3420
intro 3421
mp 2723 3053 3422
intro 3423
dne 3424
mp 89 964 3425
intro 3426
mp 1351 2718 3427
intro 3428
dne 3429
intro 3430
intro 3431
intro 3432
gen 3433
mp 934 1346 3434
intro 3435
= 921 0
* 306 917
* 596 57
+ 3438 3439
= 3440 0
+ 551 596
= 3442 0
= 919 1872
refl 919
law 3445
subst 3444 596 596 1306 3446
+ 0 596
= 3442 3448
= 0 552
spec 3 551 964
refl 552
law 3452
subst 3450 552 551 3451 3453
refl 3442
law 3455
subst 3449 551 552 3454 3456
subst 3443 919 919 3447 3457
subst 3443 919 560 964 3458
+ 551 3439
+ 551 0
= 3460 3461
spec 59 596 964
refl 3460
law 3464
subst 3462 3439 596 3463 3465
+ 0 3439
= 3440 3467
= 3438 501
refl 3438
law 3470
subst 3469 917 544 964 3471
refl 3440
law 3473
subst 3468 3438 551 3472 3474
subst 3441 3460 3442 3466 3475
subst 3441 3442 560 3459 3476
+ 905 0
* 596 3478
+ 3438 3269
= 3479 3480
* 596 513
* 596 8
* 306 3483
+ 3484 3269
= 3482 3485
all 3486
spec 519 596 964
spec 3487 712 3488
spec 3481 57 3489
subst 3437 3440 560 3477 3490
subst 3270 909 909 3290 3295
subst 3437 921 560 3491 3492
mp 922 3436 3493
intro 3494
= 919 0
* 306 548
+ 1 57
+ 3497 3498
= 3499 0
= 0 560
subst 3501 560 560 1238 1238
+ 554 3498
+ 554 0
= 3503 3504
spec 6 57 964
refl 3503
law 3507
subst 3505 3498 57 3506 3508
+ 0 3498
= 3499 3510
= 3497 501
refl 3497
law 3513
subst 3512 548 549 964 3514
refl 3499
law 3516
subst 3511 3497 554 3515 3517
subst 3500 3503 560 3509 3518
subst 3500 560 560 3502 3519
+ 508 0
+ 552 3521
+ 3497 5
= 3522 3523
+ 551 8
+ 3525 3521
+ 3497 11
= 3526 3527
all 3528
+ 3525 491
+ 544 20
* 306 3531
+ 3532 11
= 3530 3533
all 3534
all 3535
spec 499 544 964
spec 3536 57 3537
spec 3529 1 3538
spec 3524 57 3539
subst 3496 3499 560 3520 3540
= 919 3448
subst 3542 552 552 3453 3446
subst 3496 919 919 3447 3543
subst 3496 919 560 3541 3544
mp 920 3495 3545
intro 3546
= 917 0
* 306 915
* 596 1
+ 3549 3550
= 3551 0
= 544 0
+ 544 1
spec 3 544 964
= 3554 1167
refl 3554
law 3557
subst 3556 1 1 989 3558
= 544 2
= 0 544
spec 3 543 964
refl 544
law 3563
subst 3561 544 543 3562 3564
subst 3560 543 544 3565 3564
subst 3553 3554 3554 3559 3566
subst 3553 3554 544 3555 3567
+ 543 3550
+ 543 0
= 3569 3570
spec 52 596 964
refl 3569
law 3573
subst 3571 3550 1 3572 3574
+ 0 3550
= 3551 3576
= 3549 501
refl 3549
law 3579
subst 3578 915 538 964 3580
refl 3551
law 3582
subst 3577 3549 543 3581 3583
subst 3552 3569 544 3575 3584
subst 3552 544 544 3568 3585
+ 711 0
* 596 3587
+ 3549 3269
= 3588 3589
spec 3487 659 3488
spec 3590 1 3591
subst 3548 3551 544 3586 3592
= 917 3269
refl 917
law 3595
subst 3594 712 712 2866 3596
subst 3548 917 544 3593 3597
mp 918 3547 3598
intro 3599
= 915 0
* 306 913
+ 3602 3439
= 3603 0
+ 735 596
= 3605 0
+ 736 0
= 867 3607
refl 867
law 3609
subst 3608 596 596 1306 3610
= 3605 3448
= 0 736
spec 3 735 964
refl 736
law 3615
subst 3613 736 735 3614 3616
refl 3605
law 3618
subst 3612 735 736 3617 3619
subst 3606 867 867 3611 3620
subst 3606 867 538 964 3621
+ 735 3439
+ 735 0
= 3623 3624
refl 3623
law 3626
subst 3625 3439 596 3463 3627
= 3603 3467
= 3602 501
refl 3602
law 3631
subst 3630 913 730 964 3632
refl 3603
law 3634
subst 3629 3602 735 3633 3635
subst 3604 3623 3605 3628 3636
subst 3604 3605 538 3622 3637
+ 653 0
* 596 3639
+ 3602 3269
= 3640 3641
spec 3487 633 3488
spec 3642 57 3643
subst 3601 3603 538 3638 3644
= 915 3269
refl 915
law 3647
subst 3646 659 659 2851 3648
subst 3601 915 538 3645 3649
mp 916 3600 3650
intro 3651
= 913 0
* 306 911
+ 3654 3439
= 3655 0
+ 664 596
= 3657 0
= 861 1884
refl 861
law 3660
subst 3659 596 596 1306 3661
= 3657 3448
= 0 665
spec 3 664 964
subst 3664 665 664 3665 1903
refl 3657
law 3667
subst 3663 664 665 3666 3668
subst 3658 861 861 3662 3669
subst 3658 861 730 964 3670
+ 664 3439
+ 664 0
= 3672 3673
refl 3672
law 3675
subst 3674 3439 596 3463 3676
= 3655 3467
= 3654 501
refl 3654
law 3680
subst 3679 911 600 964 3681
refl 3655
law 3683
subst 3678 3654 664 3682 3684
subst 3656 3672 3657 3677 3685
subst 3656 3657 730 3671 3686
+ 522 0
* 596 3688
+ 3654 3269
= 3689 3690
spec 3487 509 3488
spec 3691 57 3692
subst 3653 3655 730 3687 3693
= 913 3269
refl 913
law 3696
subst 3695 633 633 2836 3697
subst 3653 913 730 3694 3698
mp 914 3652 3699
intro 3700
= 911 0
* 306 3439
+ 3703 3550
= 3704 0
= 0 600
spec 3 599 964
subst 3706 600 599 3707 1321
subst 1296 599 600 3708 1321
subst 1288 1289 1289 1295 3709
subst 1288 1289 600 1290 3710
+ 599 3550
+ 599 0
= 3712 3713
refl 3712
law 3715
subst 3714 3550 1 3572 3716
= 3704 3576
= 3703 501
refl 3703
law 3720
subst 3719 3439 596 3463 3721
refl 3704
law 3723
subst 3718 3703 599 3722 3724
subst 3705 3712 600 3717 3725
subst 3705 600 600 3711 3726
* 596 3521
+ 3703 3269
= 3728 3729
spec 3487 57 3488
spec 3730 1 3731
subst 3702 3704 600 3727 3732
= 911 3269
refl 911
law 3735
subst 3734 509 509 1061 3736
subst 3702 911 600 3733 3737
mp 912 3701 3738
intro 3739
= 908 0
* 306 1
+ 3742 57
+ 906 3743
= 3744 0
* 306 2810
+ 3746 3498
= 3747 0
= 0 909
subst 3749 909 909 3290 3290
+ 905 3498
= 3751 3478
refl 3751
law 3753
subst 3752 3498 57 3506 3754
= 3747 3510
= 3746 501
refl 3746
law 3758
subst 3757 2810 712 2811 3759
refl 3747
law 3761
subst 3756 3746 905 3760 3762
subst 3748 3751 909 3755 3763
subst 3748 909 909 3750 3764
+ 3742 0
+ 906 3766
+ 3746 5
= 3767 3768
+ 905 8
+ 3770 3766
+ 3746 11
= 3771 3772
all 3773
+ 3770 491
+ 712 20
* 306 3776
+ 3777 11
= 3775 3778
all 3779
all 3780
spec 499 712 964
spec 3781 1 3782
spec 3774 1 3783
spec 3769 57 3784
subst 3745 3747 909 3765 3785
= 0 3743
= 3743 0
= 3743 485
= 3742 0
* 507 1
mul0 507
law 3792
= 3742 51
refl 3742
law 3795
subst 3794 306 507 1715 3796
subst 3790 3791 1 3793 3797
refl 3743
law 3799
subst 3789 3742 1 3798 3800
subst 3788 3498 57 3506 3801
subst 3787 3743 57 3802 3800
subst 3273 57 3743 3803 3275
= 908 485
refl 906
law 3806
subst 3805 906 906 3807 3275
subst 3741 908 3744 3804 3808
subst 3741 3744 909 3786 3809
mp 910 3740 3810
intro 3811
= 904 0
* 306 857
* 509 1
+ 3814 3815
= 3816 0
= 906 0
+ 906 1
spec 3 906 964
= 3819 3272
refl 3819
law 3822
subst 3821 1 1 989 3823
= 906 2
= 0 906
spec 3 905 964
subst 3826 906 905 3827 3807
subst 3825 905 906 3828 3807
subst 3818 3819 3819 3824 3829
subst 3818 3819 906 3820 3830
+ 905 3815
= 3832 3478
spec 52 509 964
refl 3832
law 3835
subst 3833 3815 1 3834 3836
+ 0 3815
= 3816 3838
= 3814 501
refl 3814
law 3841
subst 3840 857 712 964 3842
refl 3816
law 3844
subst 3839 3814 905 3843 3845
subst 3817 3832 906 3837 3846
subst 3817 906 906 3831 3847
* 509 3587
+ 3814 981
= 3849 3850
* 509 513
* 509 8
* 306 3853
+ 3854 981
= 3852 3855
all 3856
spec 519 509 964
spec 3857 659 3858
spec 3851 1 3859
subst 3813 3816 906 3848 3860
subst 3279 712 712 2866 3281
subst 3813 904 906 3861 3862
mp 907 3812 3863
intro 3864
= 902 0
* 306 900
* 523 1
+ 3867 3868
= 3869 0
= 584 0
+ 584 1
spec 3 584 964
= 3872 972
refl 3872
law 3875
subst 3874 1 1 989 3876
= 584 2
= 0 584
spec 3 574 964
refl 584
law 3881
subst 3879 584 574 3880 3882
subst 3878 574 584 3883 3882
subst 3871 3872 3872 3877 3884
subst 3871 3872 584 3873 3885
+ 574 3868
+ 574 0
= 3887 3888
spec 52 523 964
refl 3887
law 3891
subst 3889 3868 1 3890 3892
+ 0 3868
= 3869 3894
= 3867 501
refl 3867
law 3897
subst 3896 900 571 964 3898
refl 3869
law 3900
subst 3895 3867 574 3899 3901
subst 3870 3887 584 3893 3902
subst 3870 584 584 3886 3903
+ 566 0
* 523 3905
+ 3867 3152
= 3906 3907
* 523 513
* 523 8
* 306 3910
+ 3911 3152
= 3909 3912
all 3913
spec 519 523 964
spec 3914 563 3915
spec 3908 1 3916
subst 3866 3869 584 3904 3917
subst 3153 567 567 1121 3155
subst 3866 902 584 3918 3919
mp 903 3865 3920
intro 3921
= 900 0
* 306 898
* 523 57
+ 3924 3925
= 3926 0
+ 540 523
= 3928 0
+ 541 0
= 811 3930
refl 811
law 3932
subst 3931 523 523 1076 3933
+ 0 523
= 3928 3935
= 0 541
spec 3 540 964
refl 541
law 3939
subst 3937 541 540 3938 3940
refl 3928
law 3942
subst 3936 540 541 3941 3943
subst 3929 811 811 3934 3944
subst 3929 811 571 964 3945
+ 540 3925
+ 540 0
= 3947 3948
spec 59 523 964
refl 3947
law 3951
subst 3949 3925 523 3950 3952
+ 0 3925
= 3926 3954
= 3924 501
refl 3924
law 3957
subst 3956 898 535 964 3958
refl 3926
law 3960
subst 3955 3924 540 3959 3961
subst 3927 3947 3928 3953 3962
subst 3927 3928 571 3946 3963
+ 530 0
* 523 3965
+ 3924 3152
= 3966 3967
spec 3914 527 3915
spec 3968 57 3969
subst 3923 3926 571 3964 3970
= 900 3152
refl 900
law 3973
subst 3972 563 563 1106 3974
subst 3923 900 571 3971 3975
mp 901 3922 3976
intro 3977
= 898 0
* 306 896
+ 3980 3868
= 3981 0
= 535 0
+ 535 1
spec 3 535 964
= 3984 1176
refl 3984
law 3987
subst 3986 1 1 989 3988
= 535 2
= 0 535
spec 3 534 964
refl 535
law 3993
subst 3991 535 534 3992 3994
subst 3990 534 535 3995 3994
subst 3983 3984 3984 3989 3996
subst 3983 3984 535 3985 3997
+ 534 3868
+ 534 0
= 3999 4000
refl 3999
law 4002
subst 4001 3868 1 3890 4003
= 3981 3894
= 3980 501
refl 3980
law 4007
subst 4006 896 531 964 4008
refl 3981
law 4010
subst 4005 3980 534 4009 4011
subst 3982 3999 535 4004 4012
subst 3982 535 535 3998 4013
+ 526 0
* 523 4015
+ 3980 3152
= 4016 4017
spec 3914 523 3915
spec 4018 1 4019
subst 3979 3981 535 4014 4020
= 898 3152
refl 898
law 4023
subst 4022 527 527 1091 4024
subst 3979 898 535 4021 4025
mp 899 3978 4026
intro 4027
= 896 0
* 306 894
+ 4030 3868
= 4031 0
= 0 531
spec 3 530 964
subst 4033 531 530 4034 1193
subst 1191 530 531 4035 1193
subst 1184 1185 1185 1190 4036
subst 1184 1185 531 1186 4037
+ 530 3868
= 4039 3965
refl 4039
law 4041
subst 4040 3868 1 3890 4042
= 4031 3894
= 4030 501
refl 4030
law 4046
subst 4045 894 527 964 4047
refl 4031
law 4049
subst 4044 4030 530 4048 4050
subst 4032 4039 531 4043 4051
subst 4032 531 531 4038 4052
* 523 3688
+ 4030 3152
= 4054 4055
spec 3914 509 3915
spec 4056 1 4057
subst 4029 4031 531 4053 4058
= 896 3152
refl 896
law 4061
subst 4060 523 523 1076 4062
subst 4029 896 531 4059 4063
mp 897 4028 4064
intro 4065
= 894 0
* 306 3925
+ 4068 3868
= 4069 0
= 0 527
spec 3 526 964
subst 4071 527 526 4072 1091
subst 1024 526 527 4073 1091
subst 1016 1017 1017 1023 4074
subst 1016 1017 527 1018 4075
+ 526 3868
= 4077 4015
refl 4077
law 4079
subst 4078 3868 1 3890 4080
= 4069 3894
= 4068 501
refl 4068
law 4084
subst 4083 3925 523 3950 4085
refl 4069
law 4087
subst 4082 4068 526 4086 4088
subst 4070 4077 527 4081 4089
subst 4070 527 527 4076 4090
* 523 3521
+ 4068 3152
= 4092 4093
spec 3914 57 3915
spec 4094 1 4095
subst 4067 4069 527 4091 4096
= 894 3152
refl 894
law 4099
subst 4098 509 509 1061 4100
subst 4067 894 527 4097 4101
mp 895 4066 4102
intro 4103
= 892 0
* 306 886
* 633 57
+ 4106 4107
= 4108 0
+ 754 633
= 4110 0
= 890 2108
refl 890
law 4113
subst 4112 633 633 2836 4114
+ 0 633
= 4110 4116
= 0 755
spec 3 754 964
refl 755
law 4120
subst 4118 755 754 4119 4121
refl 4110
law 4123
subst 4117 754 755 4122 4124
subst 4111 890 890 4115 4125
subst 4111 890 560 964 4126
+ 754 4107
+ 754 0
= 4128 4129
spec 59 633 964
refl 4128
law 4132
subst 4130 4107 633 4131 4133
+ 0 4107
= 4108 4135
= 4106 501
refl 4106
law 4138
subst 4137 886 749 964 4139
refl 4108
law 4141
subst 4136 4106 754 4140 4142
subst 4109 4128 4110 4134 4143
subst 4109 4110 560 4127 4144
+ 773 0
* 633 4146
+ 4106 2991
= 4147 4148
* 633 513
* 633 8
* 306 4151
+ 4152 2991
= 4150 4153
all 4154
spec 519 633 964
spec 4155 726 4156
spec 4149 57 4157
subst 4105 4108 560 4145 4158
subst 2992 774 774 3012 3017
subst 4105 892 560 4159 4160
mp 893 4104 4161
intro 4162
= 890 0
* 306 888
+ 4165 3498
= 4166 0
= 4166 3510
= 4165 501
refl 4165
law 4170
subst 4169 888 549 964 4171
refl 4166
law 4173
subst 4168 4165 554 4172 4174
subst 4167 3503 560 3509 4175
subst 4167 560 560 3502 4176
+ 755 3688
+ 4165 5
= 4178 4179
+ 754 8
+ 4181 3688
+ 4165 11
= 4182 4183
all 4184
+ 4181 491
+ 749 20
* 306 4187
+ 4188 11
= 4186 4189
all 4190
all 4191
spec 499 749 964
spec 4192 509 4193
spec 4185 1 4194
spec 4180 57 4195
subst 4164 4166 560 4177 4196
= 890 4116
subst 4198 755 755 4121 4114
subst 4164 890 890 4115 4199
subst 4164 890 560 4197 4200
mp 891 4163 4201
intro 4202
= 888 0
* 306 537
+ 4205 1702
= 4206 0
= 0 549
subst 4208 549 549 1223 1223
+ 543 1702
= 4210 3570
refl 4210
law 4212
subst 4211 1702 57 1706 4213
+ 0 1702
= 4206 4215
= 4205 501
refl 4205
law 4218
subst 4217 537 538 964 4219
refl 4206
law 4221
subst 4216 4205 543 4220 4222
subst 4207 4210 549 4214 4223
subst 4207 549 549 4209 4224
+ 749 3521
+ 4205 227
= 4226 4227
+ 540 8
+ 4229 3521
+ 4205 11
= 4230 4231
all 4232
+ 4229 491
+ 535 20
* 306 4235
+ 4236 11
= 4234 4237
all 4238
all 4239
spec 499 535 964
spec 4240 57 4241
spec 4233 57 4242
spec 4228 1 4243
subst 4204 4206 549 4225 4244
+ 749 0
= 888 4246
refl 888
law 4248
subst 4247 509 509 1061 4249
+ 0 509
= 888 4251
refl 749
law 4253
subst 4252 749 749 4254 4249
subst 4204 888 888 4250 4255
subst 4204 888 549 4245 4256
mp 889 4203 4257
intro 4258
= 886 0
* 306 884
+ 4261 4107
= 4262 0
+ 741 633
= 4264 0
+ 742 0
= 748 4266
refl 748
law 4268
subst 4267 633 633 2836 4269
= 4264 4116
= 0 742
spec 3 741 964
refl 742
law 4274
subst 4272 742 741 4273 4275
refl 4264
law 4277
subst 4271 741 742 4276 4278
subst 4265 748 748 4270 4279
subst 4265 748 749 964 4280
+ 741 4107
+ 741 0
= 4282 4283
refl 4282
law 4285
subst 4284 4107 633 4131 4286
= 4262 4135
= 4261 501
refl 4261
law 4290
subst 4289 884 736 964 4291
refl 4262
law 4293
subst 4288 4261 741 4292 4294
subst 4263 4282 4264 4287 4295
subst 4263 4264 749 4281 4296
* 633 3673
+ 4261 2991
= 4298 4299
spec 4155 600 4156
spec 4300 57 4301
subst 4260 4262 749 4297 4302
= 886 2991
refl 886
law 4305
subst 4304 726 726 2125 4306
subst 4260 886 749 4303 4307
mp 887 4259 4308
intro 4309
= 884 0
* 306 882
* 633 1
+ 4312 4313
= 4314 0
= 736 0
+ 736 1
spec 3 736 964
= 4317 3607
refl 4317
law 4320
subst 4319 1 1 989 4321
= 736 2
subst 4323 735 736 3617 3616
subst 4316 4317 4317 4322 4324
subst 4316 4317 736 4318 4325
+ 735 4313
= 4327 3624
spec 52 633 964
refl 4327
law 4330
subst 4328 4313 1 4329 4331
+ 0 4313
= 4314 4333
= 4312 501
refl 4312
law 4336
subst 4335 882 730 964 4337
refl 4314
law 4339
subst 4334 4312 735 4338 4340
subst 4315 4327 736 4332 4341
subst 4315 736 736 4326 4342
* 633 3713
+ 4312 2991
= 4344 4345
spec 4155 596 4156
spec 4346 1 4347
subst 4311 4314 736 4343 4348
= 884 2991
refl 884
law 4351
subst 4350 600 600 1321 4352
subst 4311 884 736 4349 4353
mp 885 4310 4354
intro 4355
= 882 0
* 306 4107
+ 4358 4107
= 4359 0
+ 653 633
= 4361 0
= 728 2821
refl 728
law 4364
subst 4363 633 633 2836 4365
= 4361 4116
= 0 654
spec 3 653 964
refl 654
law 4370
subst 4368 654 653 4369 4371
refl 4361
law 4373
subst 4367 653 654 4372 4374
subst 4362 728 728 4366 4375
subst 4362 728 730 964 4376
+ 653 4107
= 4378 3639
refl 4378
law 4380
subst 4379 4107 633 4131 4381
= 4359 4135
= 4358 501
refl 4358
law 4385
subst 4384 4107 633 4131 4386
refl 4359
law 4388
subst 4383 4358 653 4387 4389
subst 4360 4378 4361 4382 4390
subst 4360 4361 730 4377 4391
* 633 3521
+ 4358 2991
= 4393 4394
spec 4155 57 4156
spec 4395 57 4396
subst 4357 4359 730 4392 4397
= 882 2991
refl 882
law 4400
subst 4399 596 596 1306 4401
subst 4357 882 730 4398 4402
mp 883 4356 4403
intro 4404
= 880 0
+ 876 3743
= 4407 0
+ 726 1
* 306 4409
+ 4410 3498
= 4411 0
= 0 774
subst 4413 774 774 3012 3012
+ 773 3498
= 4415 4146
refl 4415
law 4417
subst 4416 3498 57 3506 4418
= 4411 3510
= 4410 501
spec 3 726 964
refl 4410
law 4423
subst 4421 4409 726 4422 4424
refl 4411
law 4426
subst 4420 4410 773 4425 4427
subst 4412 4415 774 4419 4428
subst 4412 774 774 4414 4429
+ 876 3766
+ 4410 5
= 4431 4432
+ 773 8
+ 4434 3766
+ 4410 11
= 4435 4436
all 4437
+ 4434 491
+ 726 20
* 306 4440
+ 4441 11
= 4439 4442
all 4443
all 4444
spec 499 726 964
spec 4445 1 4446
spec 4438 1 4447
spec 4433 57 4448
subst 4408 4411 774 4430 4449
subst 2995 57 3743 3803 2997
= 880 485
refl 876
law 4453
subst 4452 876 876 4454 2997
subst 4406 880 4407 4451 4455
subst 4406 4407 774 4450 4456
mp 881 4405 4457
intro 4458
= 878 0
* 306 705
+ 4461 1048
= 4462 0
+ 671 509
= 4464 0
+ 672 0
= 875 4466
refl 875
law 4468
subst 4467 509 509 1061 4469
= 4464 4251
= 0 672
spec 3 671 964
refl 672
law 4474
subst 4472 672 671 4473 4475
refl 4464
law 4477
subst 4471 671 672 4476 4478
subst 4465 875 875 4470 4479
subst 4465 875 876 964 4480
+ 671 1048
+ 671 0
= 4482 4483
refl 4482
law 4485
subst 4484 1048 509 1049 4486
+ 0 1048
= 4462 4488
= 4461 501
refl 4461
law 4491
subst 4490 705 665 964 4492
refl 4462
law 4494
subst 4489 4461 671 4493 4495
subst 4463 4482 4464 4487 4496
subst 4463 4464 876 4481 4497
* 509 3673
+ 4461 981
= 4499 4500
spec 3857 600 3858
spec 4501 57 4502
subst 4460 4462 876 4498 4503
subst 3001 726 726 2125 3003
subst 4460 878 876 4504 4505
mp 879 4459 4506
intro 4507
= 875 0
* 306 725
+ 1 1
+ 4510 4511
= 4512 0
= 0 876
subst 4514 876 876 4454 4454
+ 773 4511
= 4516 4146
add0 1
law 4518
refl 4516
law 4520
subst 4517 4511 1 4519 4521
+ 0 4511
= 4512 4523
= 4510 501
refl 4510
law 4526
subst 4525 725 726 964 4527
refl 4512
law 4529
subst 4524 4510 773 4528 4530
subst 4513 4516 876 4522 4531
subst 4513 876 876 4515 4532
+ 672 3521
+ 4510 5
= 4534 4535
+ 671 8
+ 4537 3521
+ 4510 11
= 4538 4539
all 4540
+ 4537 491
+ 665 20
* 306 4543
+ 4544 11
= 4542 4545
all 4546
all 4547
spec 499 665 964
spec 4548 57 4549
spec 4541 1 4550
spec 4536 1 4551
subst 4509 4512 876 4533 4552
= 875 4251
subst 4554 672 672 4475 4469
subst 4509 875 875 4470 4555
subst 4509 875 876 4553 4556
mp 877 4508 4557
intro 4558
= 873 0
* 306 871
* 600 1
+ 4561 4562
= 4563 0
= 552 0
+ 552 1
spec 3 552 964
= 4566 1872
refl 4566
law 4569
subst 4568 1 1 989 4570
= 552 2
subst 4572 551 552 3454 3453
subst 4565 4566 4566 4571 4573
subst 4565 4566 552 4567 4574
+ 551 4562
= 4576 3461
spec 52 600 964
refl 4576
law 4579
subst 4577 4562 1 4578 4580
+ 0 4562
= 4563 4582
= 4561 501
refl 4561
law 4585
subst 4584 871 544 964 4586
refl 4563
law 4588
subst 4583 4561 551 4587 4589
subst 4564 4576 552 4581 4590
subst 4564 552 552 4575 4591
* 600 3587
+ 4561 2807
= 4593 4594
* 600 513
* 600 8
* 306 4597
+ 4598 2807
= 4596 4599
all 4600
spec 519 600 964
spec 4601 659 4602
spec 4595 1 4603
subst 4560 4563 552 4592 4604
subst 2808 712 712 2866 2871
subst 4560 873 552 4605 4606
mp 874 4559 4607
intro 4608
= 871 0
* 306 865
* 600 57
+ 4611 4612
= 4613 0
+ 741 600
= 4615 0
= 869 4266
refl 869
law 4618
subst 4617 600 600 1321 4619
= 4615 1328
refl 4615
law 4622
subst 4621 741 742 4276 4623
subst 4616 869 869 4620 4624
subst 4616 869 544 964 4625
+ 741 4612
= 4627 4283
spec 59 600 964
refl 4627
law 4630
subst 4628 4612 600 4629 4631
+ 0 4612
= 4613 4633
= 4611 501
refl 4611
law 4636
subst 4635 865 736 964 4637
refl 4613
law 4639
subst 4634 4611 741 4638 4640
subst 4614 4627 4615 4632 4641
subst 4614 4615 544 4626 4642
* 600 3639
+ 4611 2807
= 4644 4645
spec 4601 633 4602
spec 4646 57 4647
subst 4610 4613 544 4643 4648
= 871 2807
refl 871
law 4651
subst 4650 659 659 2851 4652
subst 4610 871 544 4649 4653
mp 872 4609 4654
intro 4655
= 869 0
* 306 867
+ 4658 4511
= 4659 0
subst 3561 544 544 3564 3564
+ 543 4511
= 4662 3570
refl 4662
law 4664
subst 4663 4511 1 4519 4665
= 4659 4523
= 4658 501
refl 4658
law 4669
subst 4668 867 538 964 4670
refl 4659
law 4672
subst 4667 4658 543 4671 4673
subst 4660 4662 544 4666 4674
subst 4660 544 544 4661 4675
+ 742 3713
+ 4658 5
= 4677 4678
+ 741 8
+ 4680 3713
+ 4658 11
= 4681 4682
all 4683
+ 4680 491
+ 736 20
* 306 4686
+ 4687 11
= 4685 4688
all 4689
all 4690
spec 499 736 964
spec 4691 596 4692
spec 4684 1 4693
spec 4679 1 4694
subst 4657 4659 544 4676 4695
= 869 1328
subst 4697 742 742 4275 4619
subst 4657 869 869 4620 4698
subst 4657 869 544 4696 4699
mp 870 4656 4700
intro 4701
= 867 0
* 306 744
+ 4704 3498
= 4705 0
= 0 538
subst 4707 538 538 1208 1208
+ 534 3498
= 4709 4000
refl 4709
law 4711
subst 4710 3498 57 3506 4712
= 4705 3510
= 4704 501
refl 4704
law 4716
subst 4715 744 531 964 4717
refl 4705
law 4719
subst 4714 4704 534 4718 4720
subst 4706 4709 538 4713 4721
subst 4706 538 538 4708 4722
+ 736 3521
+ 4704 5
= 4724 4725
+ 735 8
+ 4727 3521
+ 4704 11
= 4728 4729
all 4730
+ 4727 491
+ 730 20
* 306 4733
+ 4734 11
= 4732 4735
all 4736
all 4737
spec 499 730 964
spec 4738 57 4739
spec 4731 1 4740
spec 4726 57 4741
subst 4703 4705 538 4723 4742
= 867 3448
subst 4744 736 736 3616 3610
subst 4703 867 867 3611 4745
subst 4703 867 538 4743 4746
mp 868 4702 4747
intro 4748
= 865 0
* 306 859
+ 4751 4612
= 4752 0
+ 671 600
= 4754 0
= 863 4466
refl 863
law 4757
subst 4756 600 600 1321 4758
= 4754 1328
refl 4754
law 4761
subst 4760 671 672 4476 4762
subst 4755 863 863 4759 4763
subst 4755 863 736 964 4764
+ 671 4612
= 4766 4483
refl 4766
law 4768
subst 4767 4612 600 4629 4769
= 4752 4633
= 4751 501
refl 4751
law 4773
subst 4772 859 665 964 4774
refl 4752
law 4776
subst 4771 4751 671 4775 4777
subst 4753 4766 4754 4770 4778
subst 4753 4754 736 4765 4779
* 600 3688
+ 4751 2807
= 4781 4782
spec 4601 509 4602
spec 4783 57 4784
subst 4750 4752 736 4780 4785
= 865 2807
refl 865
law 4788
subst 4787 633 633 2836 4789
subst 4750 865 736 4786 4790
mp 866 4749 4791
intro 4792
= 863 0
* 306 861
+ 4795 4511
= 4796 0
subst 3613 736 736 3616 3616
+ 735 4511
= 4799 3624
refl 4799
law 4801
subst 4800 4511 1 4519 4802
= 4796 4523
= 4795 501
refl 4795
law 4806
subst 4805 861 730 964 4807
refl 4796
law 4809
subst 4804 4795 735 4808 4810
subst 4797 4799 736 4803 4811
subst 4797 736 736 4798 4812
+ 672 3713
+ 4795 5
= 4814 4815
+ 4537 3713
+ 4795 11
= 4817 4818
all 4819
spec 4548 596 4549
spec 4820 1 4821
spec 4816 1 4822
subst 4794 4796 736 4813 4823
= 863 1328
subst 4825 672 672 4475 4758
subst 4794 863 863 4759 4826
subst 4794 863 736 4824 4827
mp 864 4793 4828
intro 4829
= 861 0
* 306 641
+ 4832 3498
= 4833 0
= 0 730
subst 4835 730 730 2338 2338
+ 729 3498
+ 729 0
= 4837 4838
refl 4837
law 4840
subst 4839 3498 57 3506 4841
= 4833 3510
= 4832 501
refl 4832
law 4845
subst 4844 641 642 964 4846
refl 4833
law 4848
subst 4843 4832 729 4847 4849
subst 4834 4837 730 4842 4850
subst 4834 730 730 4836 4851
+ 665 3521
+ 4832 5
= 4853 4854
+ 664 8
+ 4856 3521
+ 4832 11
= 4857 4858
all 4859
+ 4856 491
+ 600 20
* 306 4862
+ 4863 11
= 4861 4864
all 4865
all 4866
spec 499 600 964
spec 4867 57 4868
spec 4860 1 4869
spec 4855 57 4870
subst 4831 4833 730 4852 4871
= 861 3448
subst 4873 665 665 1903 3661
subst 4831 861 861 3662 4874
subst 4831 861 730 4872 4875
mp 862 4830 4876
intro 4877
= 859 0
* 306 4612
+ 4880 4562
= 4881 0
subst 1889 664 665 3666 1903
subst 1881 1882 1882 1888 4883
subst 1881 1882 665 1883 4884
+ 664 4562
= 4886 3673
refl 4886
law 4888
subst 4887 4562 1 4578 4889
= 4881 4582
= 4880 501
refl 4880
law 4893
subst 4892 4612 600 4629 4894
refl 4881
law 4896
subst 4891 4880 664 4895 4897
subst 4882 4886 665 4890 4898
subst 4882 665 665 4885 4899
* 600 3521
+ 4880 2807
= 4901 4902
spec 4601 57 4602
spec 4903 1 4904
subst 4879 4881 665 4900 4905
= 859 2807
refl 859
law 4908
subst 4907 509 509 1061 4909
subst 4879 859 665 4906 4910
mp 860 4878 4911
intro 4912
= 857 0
* 306 853
+ 4915 1048
= 4916 0
+ 732 509
= 4918 0
+ 733 0
= 855 4920
refl 855
law 4922
subst 4921 509 509 1061 4923
= 4918 4251
= 0 733
spec 3 732 964
refl 733
law 4928
subst 4926 733 732 4927 4929
refl 4918
law 4931
subst 4925 732 733 4930 4932
subst 4919 855 855 4924 4933
subst 4919 855 712 964 4934
+ 732 1048
+ 732 0
= 4936 4937
refl 4936
law 4939
subst 4938 1048 509 1049 4940
= 4916 4488
= 4915 501
refl 4915
law 4944
subst 4943 853 654 964 4945
refl 4916
law 4947
subst 4942 4915 732 4946 4948
subst 4917 4936 4918 4941 4949
subst 4917 4918 712 4935 4950
* 509 3639
+ 4915 981
= 4952 4953
spec 3857 633 3858
spec 4954 57 4955
subst 4914 4916 712 4951 4956
subst 2819 659 659 2851 2856
subst 4914 857 712 4957 4958
mp 858 4913 4959
intro 4960
= 855 0
* 306 658
+ 4963 4511
= 4964 0
= 0 712
subst 4966 712 712 2866 2866
+ 711 4511
= 4968 3587
refl 4968
law 4970
subst 4969 4511 1 4519 4971
= 4964 4523
= 4963 501
refl 4963
law 4975
subst 4974 658 659 964 4976
refl 4964
law 4978
subst 4973 4963 711 4977 4979
subst 4965 4968 712 4972 4980
subst 4965 712 712 4967 4981
+ 733 3521
+ 4963 5
= 4983 4984
+ 732 8
+ 4986 3521
+ 4963 11
= 4987 4988
all 4989
+ 4986 491
+ 654 20
* 306 4992
+ 4993 11
= 4991 4994
all 4995
all 4996
spec 499 654 964
spec 4997 57 4998
spec 4990 1 4999
spec 4985 1 5000
subst 4962 4964 712 4982 5001
= 855 4251
subst 5003 733 733 4929 4923
subst 4962 855 855 4924 5004
subst 4962 855 712 5002 5005
mp 856 4961 5006
intro 5007
= 853 0
* 306 521
+ 5010 1048
= 5011 0
+ 526 509
= 5013 0
= 851 1019
refl 851
law 5016
subst 5015 509 509 1061 5017
= 5013 4251
refl 5013
law 5020
subst 5019 526 527 4073 5021
subst 5014 851 851 5018 5022
subst 5014 851 654 964 5023
+ 526 1048
= 5025 4015
refl 5025
law 5027
subst 5026 1048 509 1049 5028
= 5011 4488
= 5010 501
refl 5010
law 5032
subst 5031 521 523 964 5033
refl 5011
law 5035
subst 5030 5010 526 5034 5036
subst 5012 5025 5013 5029 5037
subst 5012 5013 654 5024 5038
* 509 3688
+ 5010 981
= 5040 5041
spec 3857 509 3858
spec 5042 57 5043
subst 5009 5011 654 5039 5044
subst 2828 633 633 2836 2841
subst 5009 853 654 5045 5046
mp 854 5008 5047
intro 5048
= 851 0
* 306 632
+ 5051 4511
= 5052 0
subst 4368 654 654 4371 4371
+ 653 4511
= 5055 3639
refl 5055
law 5057
subst 5056 4511 1 4519 5058
= 5052 4523
= 5051 501
refl 5051
law 5062
subst 5061 632 633 964 5063
refl 5052
law 5065
subst 5060 5051 653 5064 5066
subst 5053 5055 654 5059 5067
subst 5053 654 654 5054 5068
+ 527 3521
+ 5051 5
= 5070 5071
+ 526 8
+ 5073 3521
+ 5051 11
= 5074 5075
all 5076
+ 5073 491
+ 523 20
* 306 5079
+ 5080 11
= 5078 5081
all 5082
all 5083
spec 499 523 964
spec 5084 57 5085
spec 5077 1 5086
spec 5072 1 5087
subst 5050 5052 654 5069 5088
= 851 4251
subst 5090 527 527 1091 5017
subst 5050 851 851 5018 5091
subst 5050 851 654 5089 5092
mp 852 5049 5093
intro 5094
= 849 0
* 306 721
+ 5097 1702
= 5098 0
subst 954 575 575 1151 1151
+ 574 1702
= 5101 3888
refl 5101
law 5103
subst 5102 1702 57 1706 5104
= 5098 4215
= 5097 501
refl 5097
law 5108
subst 5107 721 571 964 5109
refl 5098
law 5111
subst 5106 5097 574 5110 5112
subst 5099 5101 575 5105 5113
subst 5099 575 575 5100 5114
+ 845 3688
+ 5097 227
= 5116 5117
+ 3525 3688
+ 5097 11
= 5119 5120
all 5121
spec 3536 509 3537
spec 5122 57 5123
spec 5118 1 5124
subst 5096 5098 575 5115 5125
= 849 2624
refl 849
law 5128
subst 5127 523 523 1076 5129
= 849 3935
refl 845
law 5132
subst 5131 845 845 5133 5129
subst 5096 849 849 5130 5134
subst 5096 849 575 5126 5135
mp 850 5095 5136
intro 5137
= 847 0
* 306 838
* 642 57
+ 5140 5141
= 5142 0
+ 795 642
= 5144 0
+ 796 0
= 844 5146
refl 844
law 5148
subst 5147 642 642 2323 5149
+ 0 642
= 5144 5151
= 0 796
spec 3 795 964
refl 796
law 5155
subst 5153 796 795 5154 5156
refl 5144
law 5158
subst 5152 795 796 5157 5159
subst 5145 844 844 5150 5160
subst 5145 844 845 964 5161
+ 795 5141
+ 795 0
= 5163 5164
spec 59 642 964
refl 5163
law 5167
subst 5165 5141 642 5166 5168
+ 0 5141
= 5142 5170
= 5140 501
refl 5140
law 5173
subst 5172 838 787 964 5174
refl 5142
law 5176
subst 5171 5140 795 5175 5177
subst 5143 5163 5144 5169 5178
subst 5143 5144 845 5162 5179
+ 611 0
* 642 5181
+ 5140 2632
= 5182 5183
* 642 513
* 642 8
* 306 5186
+ 5187 2632
= 5185 5188
all 5189
spec 519 642 964
spec 5190 608 5191
spec 5184 57 5192
subst 5139 5142 845 5180 5193
subst 2633 824 824 2665 2670
subst 5139 847 845 5194 5195
mp 848 5138 5196
intro 5197
= 844 0
* 306 842
+ 5200 3498
= 5201 0
= 0 845
subst 5203 845 845 5133 5133
+ 551 3498
= 5205 3461
refl 5205
law 5207
subst 5206 3498 57 3506 5208
= 5201 3510
= 5200 501
refl 5200
law 5212
subst 5211 842 544 964 5213
refl 5201
law 5215
subst 5210 5200 551 5214 5216
subst 5202 5205 845 5209 5217
subst 5202 845 845 5204 5218
+ 796 3713
+ 5200 5
= 5220 5221
+ 795 8
+ 5223 3713
+ 5200 11
= 5224 5225
all 5226
+ 5223 491
+ 787 20
* 306 5229
+ 5230 11
= 5228 5231
all 5232
all 5233
spec 499 787 964
spec 5234 596 5235
spec 5227 1 5236
spec 5222 57 5237
subst 5199 5201 845 5219 5238
= 844 5151
subst 5240 796 796 5156 5149
subst 5199 844 844 5150 5241
subst 5199 844 845 5239 5242
mp 846 5198 5243
intro 5244
= 842 0
* 306 840
+ 5247 507
= 5248 0
+ 540 306
= 5250 0
+ 4205 1
= 5252 0
= 544 3570
subst 5254 1 1 989 3564
= 5252 2
refl 5252
law 5257
subst 5256 4205 543 4220 5258
subst 5253 544 544 5255 5259
subst 5253 544 544 4661 5260
spec 505 535 964
subst 5251 5252 544 5261 5262
+ 540 507
= 5264 3948
refl 5264
law 5266
subst 5265 507 306 3342 5267
+ 0 507
= 5248 5269
= 5247 501
refl 5247
law 5272
subst 5271 840 535 964 5273
refl 5248
law 5275
subst 5270 5247 540 5274 5276
subst 5249 5264 5250 5268 5277
subst 5249 5250 544 5263 5278
+ 787 3521
+ 5247 227
= 5280 5281
+ 786 8
+ 5283 3521
+ 5247 11
= 5284 5285
all 5286
+ 5283 491
+ 781 20
* 306 5289
+ 5290 11
= 5288 5291
all 5292
all 5293
spec 499 781 964
spec 5294 57 5295
spec 5287 57 5296
spec 5282 57 5297
subst 5246 5248 544 5279 5298
+ 787 0
= 842 5300
refl 842
law 5302
subst 5301 596 596 1306 5303
= 842 3448
refl 787
law 5306
subst 5305 787 787 5307 5303
subst 5246 842 842 5304 5308
subst 5246 842 544 5299 5309
mp 843 5245 5310
intro 5311
= 840 0
+ 781 3743
= 5314 0
+ 730 1
* 306 5316
+ 5317 507
= 5318 0
+ 735 306
= 5320 0
+ 4704 1
= 5322 0
subst 3991 535 535 3994 3994
= 535 4000
subst 5325 1 1 989 3994
= 5322 2
refl 5322
law 5328
subst 5327 4704 534 4718 5329
subst 5323 535 535 5326 5330
subst 5323 535 535 5324 5331
spec 505 730 964
subst 5321 5322 535 5332 5333
+ 735 507
= 5335 3624
refl 5335
law 5337
subst 5336 507 306 3342 5338
= 5318 5269
= 5317 501
spec 3 730 964
refl 5317
law 5343
subst 5341 5316 730 5342 5344
refl 5318
law 5346
subst 5340 5317 735 5345 5347
subst 5319 5335 5320 5339 5348
subst 5319 5320 535 5334 5349
+ 781 3766
+ 5317 227
= 5351 5352
+ 4727 3766
+ 5317 11
= 5354 5355
all 5356
spec 4738 1 4739
spec 5357 57 5358
spec 5353 57 5359
subst 5315 5318 535 5350 5360
+ 781 0
= 840 5362
refl 840
law 5364
subst 5363 57 3743 3803 5365
= 840 485
refl 781
law 5368
subst 5367 781 781 5369 5365
subst 5313 840 5314 5366 5370
subst 5313 5314 535 5361 5371
mp 841 5312 5372
intro 5373
= 838 0
* 306 828
+ 5376 5141
= 5377 0
+ 834 642
= 5379 0
+ 835 0
= 836 5381
refl 836
law 5383
subst 5382 642 642 2323 5384
= 5379 5151
= 0 835
spec 3 834 964
refl 835
law 5389
subst 5387 835 834 5388 5390
refl 5379
law 5392
subst 5386 834 835 5391 5393
subst 5380 836 836 5385 5394
subst 5380 836 787 964 5395
+ 834 5141
+ 834 0
= 5397 5398
refl 5397
law 5400
subst 5399 5141 642 5166 5401
= 5377 5170
= 5376 501
refl 5376
law 5405
subst 5404 828 830 964 5406
refl 5377
law 5408
subst 5403 5376 834 5407 5409
subst 5378 5397 5379 5402 5410
subst 5378 5379 787 5396 5411
* 642 4015
+ 5376 2632
= 5413 5414
spec 5190 523 5191
spec 5415 57 5416
subst 5375 5377 787 5412 5417
= 838 2632
refl 838
law 5420
subst 5419 608 608 2650 5421
subst 5375 838 787 5418 5422
mp 839 5374 5423
intro 5424
= 836 0
* 306 832
+ 5427 3498
= 5428 0
= 0 787
subst 5430 787 787 5307 5307
+ 786 3498
+ 786 0
= 5432 5433
refl 5432
law 5435
subst 5434 3498 57 3506 5436
= 5428 3510
= 5427 501
refl 5427
law 5440
subst 5439 832 781 964 5441
refl 5428
law 5443
subst 5438 5427 786 5442 5444
subst 5429 5432 787 5437 5445
subst 5429 787 787 5431 5446
+ 835 3713
+ 5427 5
= 5448 5449
+ 834 8
+ 5451 3713
+ 5427 11
= 5452 5453
all 5454
+ 5451 491
+ 830 20
* 306 5457
+ 5458 11
= 5456 5459
all 5460
all 5461
spec 499 830 964
spec 5462 596 5463
spec 5455 1 5464
spec 5450 57 5465
subst 5426 5428 787 5447 5466
= 836 5151
subst 5468 835 835 5390 5384
subst 5426 836 836 5385 5469
subst 5426 836 787 5467 5470
mp 837 5425 5471
intro 5472
= 832 0
* 306 768
+ 5475 3498
= 5476 0
= 0 781
subst 5478 781 781 5369 5369
+ 735 3498
= 5480 3624
refl 5480
law 5482
subst 5481 3498 57 3506 5483
= 5476 3510
= 5475 501
refl 5475
law 5487
subst 5486 768 730 964 5488
refl 5476
law 5490
subst 5485 5475 735 5489 5491
subst 5477 5480 781 5484 5492
subst 5477 781 781 5479 5493
+ 830 3521
+ 5475 5
= 5495 5496
+ 829 8
+ 5498 3521
+ 5475 11
= 5499 5500
all 5501
+ 5498 491
+ 764 20
* 306 5504
+ 5505 11
= 5503 5506
all 5507
all 5508
spec 499 764 964
spec 5509 57 5510
spec 5502 1 5511
spec 5497 57 5512
subst 5474 5476 781 5494 5513
+ 830 0
= 832 5515
refl 832
law 5517
subst 5516 596 596 1306 5518
= 832 3448
refl 830
law 5521
subst 5520 830 830 5522 5518
subst 5474 832 832 5519 5523
subst 5474 832 781 5514 5524
mp 833 5473 5525
intro 5526
= 828 0
* 306 826
* 642 1
+ 5529 5530
= 5531 0
= 830 0
+ 830 1
spec 3 830 964
= 5534 5515
refl 5534
law 5537
subst 5536 1 1 989 5538
= 830 2
= 0 830
spec 3 829 964
subst 5541 830 829 5542 5522
subst 5540 829 830 5543 5522
subst 5533 5534 5534 5539 5544
subst 5533 5534 830 5535 5545
+ 829 5530
+ 829 0
= 5547 5548
spec 52 642 964
refl 5547
law 5551
subst 5549 5530 1 5550 5552
+ 0 5530
= 5531 5554
= 5529 501
refl 5529
law 5557
subst 5556 826 764 964 5558
refl 5531
law 5560
subst 5555 5529 829 5559 5561
subst 5532 5547 830 5553 5562
subst 5532 830 830 5546 5563
* 642 3688
+ 5529 2632
= 5565 5566
spec 5190 509 5191
spec 5567 1 5568
subst 5528 5531 830 5564 5569
= 828 2632
refl 828
law 5572
subst 5571 523 523 1076 5573
subst 5528 828 830 5570 5574
mp 831 5527 5575
intro 5576
= 826 0
* 306 5141
+ 5579 5530
= 5580 0
= 764 0
+ 764 1
spec 3 764 964
= 5583 2308
refl 5583
law 5586
subst 5585 1 1 989 5587
= 764 2
= 0 764
spec 3 729 964
refl 764
law 5592
subst 5590 764 729 5591 5593
subst 5589 729 764 5594 5593
subst 5582 5583 5583 5588 5595
subst 5582 5583 764 5584 5596
+ 729 5530
= 5598 4838
refl 5598
law 5600
subst 5599 5530 1 5550 5601
= 5580 5554
= 5579 501
refl 5579
law 5605
subst 5604 5141 642 5166 5606
refl 5580
law 5608
subst 5603 5579 729 5607 5609
subst 5581 5598 764 5602 5610
subst 5581 764 764 5597 5611
* 642 3521
+ 5579 2632
= 5613 5614
spec 5190 57 5191
spec 5615 1 5616
subst 5578 5580 764 5612 5617
= 826 2632
refl 826
law 5620
subst 5619 509 509 1061 5621
subst 5578 826 764 5618 5622
mp 827 5577 5623
intro 5624
= 823 0
+ 612 3743
= 5627 0
+ 608 1
* 306 5629
+ 5630 3498
= 5631 0
= 0 824
subst 5633 824 824 2665 2665
+ 611 3498
= 5635 5181
refl 5635
law 5637
subst 5636 3498 57 3506 5638
= 5631 3510
= 5630 501
spec 3 608 964
refl 5630
law 5643
subst 5641 5629 608 5642 5644
refl 5631
law 5646
subst 5640 5630 611 5645 5647
subst 5632 5635 824 5639 5648
subst 5632 824 824 5634 5649
+ 612 3766
+ 5630 5
= 5651 5652
+ 611 8
+ 5654 3766
+ 5630 11
= 5655 5656
all 5657
+ 5654 491
+ 608 20
* 306 5660
+ 5661 11
= 5659 5662
all 5663
all 5664
spec 499 608 964
spec 5665 1 5666
spec 5658 1 5667
spec 5653 57 5668
subst 5628 5631 824 5650 5669
subst 2636 57 3743 3803 2638
= 823 485
refl 612
law 5673
subst 5672 612 612 5674 2638
subst 5626 823 5627 5671 5675
subst 5626 5627 824 5670 5676
mp 825 5625 5677
intro 5678
= 821 0
* 306 525
+ 5681 1048
= 5682 0
+ 530 509
= 5684 0
= 819 1008
refl 819
law 5687
subst 5686 509 509 1061 5688
= 5684 4251
refl 5684
law 5691
subst 5690 530 531 4035 5692
subst 5685 819 819 5689 5693
subst 5685 819 612 964 5694
+ 530 1048
= 5696 3965
refl 5696
law 5698
subst 5697 1048 509 1049 5699
= 5682 4488
= 5681 501
refl 5681
law 5703
subst 5702 525 527 964 5704
refl 5682
law 5706
subst 5701 5681 530 5705 5707
subst 5683 5696 5684 5700 5708
subst 5683 5684 612 5695 5709
* 509 4015
+ 5681 981
= 5711 5712
spec 3857 523 3858
spec 5713 57 5714
subst 5680 5682 612 5710 5715
subst 2642 608 608 2650 2655
subst 5680 821 612 5716 5717
mp 822 5679 5718
intro 5719
= 819 0
* 306 607
+ 5722 4511
= 5723 0
= 0 612
subst 5725 612 612 5674 5674
+ 611 4511
= 5727 5181
refl 5727
law 5729
subst 5728 4511 1 4519 5730
= 5723 4523
= 5722 501
refl 5722
law 5734
subst 5733 607 608 964 5735
refl 5723
law 5737
subst 5732 5722 611 5736 5738
subst 5724 5727 612 5731 5739
subst 5724 612 612 5726 5740
+ 531 3521
+ 5722 5
= 5742 5743
+ 530 8
+ 5745 3521
+ 5722 11
= 5746 5747
all 5748
+ 5745 491
+ 527 20
* 306 5751
+ 5752 11
= 5750 5753
all 5754
all 5755
spec 499 527 964
spec 5756 57 5757
spec 5749 1 5758
spec 5744 1 5759
subst 5721 5723 612 5741 5760
= 819 4251
subst 5762 531 531 1193 5688
subst 5721 819 819 5689 5763
subst 5721 819 612 5761 5764
mp 820 5720 5765
intro 5766
= 817 0
* 306 809
* 527 57
+ 5769 5770
= 5771 0
+ 813 527
= 5773 0
+ 814 0
= 815 5775
refl 815
law 5777
subst 5776 527 527 1091 5778
+ 0 527
= 5773 5780
= 0 814
spec 3 813 964
refl 814
law 5784
subst 5782 814 813 5783 5785
refl 5773
law 5787
subst 5781 813 814 5786 5788
subst 5774 815 815 5779 5789
subst 5774 815 584 964 5790
+ 813 5770
+ 813 0
= 5792 5793
spec 59 527 964
refl 5792
law 5796
subst 5794 5770 527 5795 5797
+ 0 5770
= 5771 5799
= 5769 501
refl 5769
law 5802
subst 5801 809 541 964 5803
refl 5771
law 5805
subst 5800 5769 813 5804 5806
subst 5772 5792 5773 5798 5807
subst 5772 5773 584 5791 5808
* 527 3965
+ 5769 2481
= 5810 5811
* 527 513
* 527 8
* 306 5814
+ 5815 2481
= 5813 5816
all 5817
spec 519 527 964
spec 5818 527 5819
spec 5812 57 5820
subst 5768 5771 584 5809 5821
subst 2482 563 563 1106 2484
subst 5768 817 584 5822 5823
mp 818 5767 5824
intro 5825
= 815 0
* 306 811
+ 5828 4511
= 5829 0
subst 3879 584 584 3882 3882
+ 574 4511
= 5832 3888
refl 5832
law 5834
subst 5833 4511 1 4519 5835
= 5829 4523
= 5828 501
refl 5828
law 5839
subst 5838 811 571 964 5840
refl 5829
law 5842
subst 5837 5828 574 5841 5843
subst 5830 5832 584 5836 5844
subst 5830 584 584 5831 5845
+ 814 4015
+ 5828 5
= 5847 5848
+ 813 8
+ 5850 4015
+ 5828 11
= 5851 5852
all 5853
+ 5850 491
+ 541 20
* 306 5856
+ 5857 11
= 5855 5858
all 5859
all 5860
spec 499 541 964
spec 5861 523 5862
spec 5854 1 5863
spec 5849 1 5864
subst 5827 5829 584 5846 5865
= 815 5780
subst 5867 814 814 5785 5778
subst 5827 815 815 5779 5868
subst 5827 815 584 5866 5869
mp 816 5826 5870
intro 5871
= 811 0
* 306 577
+ 5874 4511
= 5875 0
= 0 571
subst 5877 571 571 1136 1136
+ 570 4511
+ 570 0
= 5879 5880
refl 5879
law 5882
subst 5881 4511 1 4519 5883
= 5875 4523
= 5874 501
refl 5874
law 5887
subst 5886 577 567 964 5888
refl 5875
law 5890
subst 5885 5874 570 5889 5891
subst 5876 5879 571 5884 5892
subst 5876 571 571 5878 5893
+ 541 3688
+ 5874 5
= 5895 5896
+ 4229 3688
+ 5874 11
= 5898 5899
all 5900
spec 4240 509 4241
spec 5901 1 5902
spec 5897 1 5903
subst 5873 5875 571 5894 5904
= 811 3935
subst 5906 541 541 3940 3933
subst 5873 811 811 3934 5907
subst 5873 811 571 5905 5908
mp 812 5872 5909
intro 5910
= 809 0
* 306 807
* 527 1
+ 5913 5914
= 5915 0
= 541 0
+ 541 1
spec 3 541 964
= 5918 3930
refl 5918
law 5921
subst 5920 1 1 989 5922
= 541 2
subst 5924 540 541 3941 3940
subst 5917 5918 5918 5923 5925
subst 5917 5918 541 5919 5926
+ 540 5914
= 5928 3948
spec 52 527 964
refl 5928
law 5931
subst 5929 5914 1 5930 5932
+ 0 5914
= 5915 5934
= 5913 501
refl 5913
law 5937
subst 5936 807 535 964 5938
refl 5915
law 5940
subst 5935 5913 540 5939 5941
subst 5916 5928 541 5933 5942
subst 5916 541 541 5927 5943
* 527 4015
+ 5913 2481
= 5945 5946
spec 5818 523 5819
spec 5947 1 5948
subst 5912 5915 541 5944 5949
= 809 2481
refl 809
law 5952
subst 5951 527 527 1091 5953
subst 5912 809 541 5950 5954
mp 810 5911 5955
intro 5956
= 807 0
* 306 805
+ 5959 5914
= 5960 0
+ 534 5914
= 5962 4000
refl 5962
law 5964
subst 5963 5914 1 5930 5965
= 5960 5934
= 5959 501
refl 5959
law 5969
subst 5968 805 531 964 5970
refl 5960
law 5972
subst 5967 5959 534 5971 5973
subst 5961 5962 535 5966 5974
subst 5961 535 535 3998 5975
* 527 3688
+ 5959 2481
= 5977 5978
spec 5818 509 5819
spec 5979 1 5980
subst 5958 5960 535 5976 5981
= 807 2481
refl 807
law 5984
subst 5983 523 523 1076 5985
subst 5958 807 535 5982 5986
mp 808 5957 5987
intro 5988
= 805 0
* 306 5770
+ 5991 5914
= 5992 0
+ 530 5914
= 5994 3965
refl 5994
law 5996
subst 5995 5914 1 5930 5997
= 5992 5934
= 5991 501
refl 5991
law 6001
subst 6000 5770 527 5795 6002
refl 5992
law 6004
subst 5999 5991 530 6003 6005
subst 5993 5994 531 5998 6006
subst 5993 531 531 4038 6007
* 527 3521
+ 5991 2481
= 6009 6010
spec 5818 57 5819
spec 6011 1 6012
subst 5990 5992 531 6008 6013
= 805 2481
refl 805
law 6016
subst 6015 509 509 1061 6017
subst 5990 805 531 6014 6018
mp 806 5989 6019
intro 6020
= 803 0
* 306 801
+ 6023 1702
= 6024 0
= 6024 4215
= 6023 501
refl 6023
law 6028
subst 6027 801 571 964 6029
refl 6024
law 6031
subst 6026 6023 574 6030 6032
subst 6025 5101 575 5105 6033
subst 6025 575 575 5100 6034
+ 560 3521
+ 6023 227
= 6036 6037
+ 554 8
+ 6039 3521
+ 6023 11
= 6040 6041
all 6042
+ 6039 491
+ 549 20
* 306 6045
+ 6046 11
= 6044 6047
all 6048
all 6049
spec 499 549 964
spec 6050 57 6051
spec 6043 57 6052
spec 6038 1 6053
subst 6022 6024 575 6035 6054
= 803 2298
refl 803
law 6057
subst 6056 509 509 1061 6058
= 803 4251
subst 6060 560 560 1238 6058
subst 6022 803 803 6059 6061
subst 6022 803 575 6055 6062
mp 804 6021 6063
intro 6064
= 801 0
+ 549 3743
= 6067 0
+ 538 1
* 306 6069
+ 6070 507
= 6071 0
+ 543 306
= 6073 0
* 306 565
+ 6075 1
= 6076 0
= 571 5880
subst 6078 1 1 989 1136
= 6076 2
= 6075 501
refl 6075
law 6082
subst 6081 565 567 964 6083
refl 6076
law 6085
subst 6080 6075 570 6084 6086
subst 6077 571 571 6079 6087
subst 6077 571 571 5878 6088
spec 505 538 964
subst 6074 6076 571 6089 6090
+ 543 507
= 6092 3570
refl 6092
law 6094
subst 6093 507 306 3342 6095
= 6071 5269
= 6070 501
spec 3 538 964
refl 6070
law 6100
subst 6098 6069 538 6099 6101
refl 6071
law 6103
subst 6097 6070 543 6102 6104
subst 6072 6092 6073 6096 6105
subst 6072 6073 571 6091 6106
+ 549 3766
+ 6070 227
= 6108 6109
+ 543 8
+ 6111 3766
+ 6070 11
= 6112 6113
all 6114
+ 6111 491
+ 538 20
* 306 6117
+ 6118 11
= 6116 6119
all 6120
all 6121
spec 499 538 964
spec 6122 1 6123
spec 6115 57 6124
spec 6110 57 6125
subst 6068 6071 571 6107 6126
+ 549 0
= 801 6128
refl 801
law 6130
subst 6129 57 3743 3803 6131
= 801 485
subst 6133 549 549 1223 6131
subst 6066 801 6067 6132 6134
subst 6066 6067 571 6127 6135
mp 802 6065 6136
intro 6137
= 799 0
* 306 789
* 608 57
+ 6140 6141
= 6142 0
+ 795 608
= 6144 0
= 797 5146
refl 797
law 6147
subst 6146 608 608 2650 6148
+ 0 608
= 6144 6150
refl 6144
law 6152
subst 6151 795 796 5157 6153
subst 6145 797 797 6149 6154
subst 6145 797 560 964 6155
+ 795 6141
= 6157 5164
spec 59 608 964
refl 6157
law 6160
subst 6158 6141 608 6159 6161
+ 0 6141
= 6142 6163
= 6140 501
refl 6140
law 6166
subst 6165 789 787 964 6167
refl 6142
law 6169
subst 6164 6140 795 6168 6170
subst 6143 6157 6144 6162 6171
subst 6143 6144 560 6156 6172
* 608 4838
+ 6140 2305
= 6174 6175
* 608 513
* 608 8
* 306 6178
+ 6179 2305
= 6177 6180
all 6181
spec 519 608 964
spec 6182 642 6183
spec 6176 57 6184
subst 6139 6142 560 6173 6185
subst 2306 730 730 2338 2343
subst 6139 799 560 6186 6187
mp 800 6138 6188
intro 6189
= 797 0
* 306 793
+ 6192 3498
= 6193 0
= 6193 3510
= 6192 501
refl 6192
law 6197
subst 6196 793 549 964 6198
refl 6193
law 6200
subst 6195 6192 554 6199 6201
subst 6194 3503 560 3509 6202
subst 6194 560 560 3502 6203
+ 796 4015
+ 6192 5
= 6205 6206
+ 5223 4015
+ 6192 11
= 6208 6209
all 6210
spec 5234 523 5235
spec 6211 1 6212
spec 6207 57 6213
subst 6191 6193 560 6204 6214
= 797 6150
subst 6216 796 796 5156 6148
subst 6191 797 797 6149 6217
subst 6191 797 560 6215 6218
mp 798 6190 6219
intro 6220
= 793 0
* 306 791
+ 6223 1702
= 6224 0
= 6224 4215
= 6223 501
refl 6223
law 6228
subst 6227 791 538 964 6229
refl 6224
law 6231
subst 6226 6223 543 6230 6232
subst 6225 4210 549 4214 6233
subst 6225 549 549 4209 6234
+ 787 3688
+ 6223 227
= 6236 6237
+ 5283 3688
+ 6223 11
= 6239 6240
all 6241
spec 5294 509 5295
spec 6242 57 6243
spec 6238 1 6244
subst 6222 6224 549 6235 6245
= 793 5300
refl 793
law 6248
subst 6247 523 523 1076 6249
= 793 3935
subst 6251 787 787 5307 6249
subst 6222 793 793 6250 6252
subst 6222 793 549 6246 6253
mp 794 6221 6254
intro 6255
= 791 0
+ 4704 1702
= 6258 0
+ 534 1702
= 6260 4000
refl 6260
law 6262
subst 6261 1702 57 1706 6263
= 6258 4215
refl 6258
law 6266
subst 6265 4704 534 4718 6267
subst 6259 6260 538 6264 6268
subst 6259 538 538 4708 6269
+ 781 3521
+ 4704 227
= 6271 6272
spec 4731 57 4740
spec 6273 1 6274
subst 6257 6258 538 6270 6275
= 791 5362
refl 791
law 6278
subst 6277 509 509 1061 6279
= 791 4251
subst 6281 781 781 5369 6279
subst 6257 791 791 6280 6282
subst 6257 791 538 6276 6283
mp 792 6256 6284
intro 6285
= 789 0
* 306 776
+ 6288 6141
= 6289 0
+ 783 608
= 6291 0
+ 784 0
= 785 6293
refl 785
law 6295
subst 6294 608 608 2650 6296
= 6291 6150
= 0 784
spec 3 783 964
refl 784
law 6301
subst 6299 784 783 6300 6302
refl 6291
law 6304
subst 6298 783 784 6303 6305
subst 6292 785 785 6297 6306
subst 6292 785 787 964 6307
+ 783 6141
+ 783 0
= 6309 6310
refl 6309
law 6312
subst 6311 6141 608 6159 6313
= 6289 6163
= 6288 501
refl 6288
law 6317
subst 6316 776 774 964 6318
refl 6289
law 6320
subst 6315 6288 783 6319 6321
subst 6290 6309 6291 6314 6322
subst 6290 6291 787 6308 6323
* 608 3713
+ 6288 2305
= 6325 6326
spec 6182 596 6183
spec 6327 57 6328
subst 6287 6289 787 6324 6329
= 789 2305
refl 789
law 6332
subst 6331 642 642 2323 6333
subst 6287 789 787 6330 6334
mp 790 6286 6335
intro 6336
= 785 0
* 306 780
+ 6339 3498
= 6340 0
= 6340 3510
= 6339 501
refl 6339
law 6344
subst 6343 780 781 964 6345
refl 6340
law 6347
subst 6342 6339 786 6346 6348
subst 6341 5432 787 5437 6349
subst 6341 787 787 5431 6350
+ 784 4015
+ 6339 5
= 6352 6353
+ 783 8
+ 6355 4015
+ 6339 11
= 6356 6357
all 6358
+ 6355 491
+ 774 20
* 306 6361
+ 6362 11
= 6360 6363
all 6364
all 6365
spec 499 774 964
spec 6366 523 6367
spec 6359 1 6368
spec 6354 57 6369
subst 6338 6340 787 6351 6370
= 785 6150
subst 6372 784 784 6302 6296
subst 6338 785 785 6297 6373
subst 6338 785 787 6371 6374
mp 788 6337 6375
intro 6376
= 780 0
* 306 778
+ 6379 1702
= 6380 0
+ 735 1702
= 6382 3624
refl 6382
law 6384
subst 6383 1702 57 1706 6385
= 6380 4215
= 6379 501
refl 6379
law 6389
subst 6388 778 730 964 6390
refl 6380
law 6392
subst 6387 6379 735 6391 6393
subst 6381 6382 781 6386 6394
subst 6381 781 781 5479 6395
+ 774 3688
+ 6379 227
= 6397 6398
+ 4434 3688
+ 6379 11
= 6400 6401
all 6402
spec 4445 509 4446
spec 6403 57 6404
spec 6399 1 6405
subst 6378 6380 781 6396 6406
+ 774 0
= 780 6408
refl 780
law 6410
subst 6409 523 523 1076 6411
= 780 3935
subst 6413 774 774 3012 6411
subst 6378 780 780 6412 6414
subst 6378 780 781 6407 6415
mp 782 6377 6416
intro 6417
= 778 0
+ 4832 1702
= 6420 0
+ 729 1702
= 6422 4838
refl 6422
law 6424
subst 6423 1702 57 1706 6425
= 6420 4215
refl 6420
law 6428
subst 6427 4832 729 4847 6429
subst 6421 6422 730 6426 6430
subst 6421 730 730 4836 6431
+ 726 3521
+ 4832 227
= 6433 6434
spec 4860 57 4869
spec 6435 1 6436
subst 6419 6420 730 6432 6437
+ 726 0
= 778 6439
refl 778
law 6441
subst 6440 509 509 1061 6442
= 778 4251
subst 6444 726 726 2125 6442
subst 6419 778 778 6443 6445
subst 6419 778 730 6438 6446
mp 779 6418 6447
intro 6448
= 776 0
* 306 6141
+ 6451 6141
= 6452 0
+ 611 608
= 6454 0
= 772 2635
refl 772
law 6457
subst 6456 608 608 2650 6458
= 6454 6150
spec 3 611 964
subst 5725 612 611 6461 5674
refl 6454
law 6463
subst 6460 611 612 6462 6464
subst 6455 772 772 6459 6465
subst 6455 772 774 964 6466
+ 611 6141
= 6468 5181
refl 6468
law 6470
subst 6469 6141 608 6159 6471
= 6452 6163
= 6451 501
refl 6451
law 6475
subst 6474 6141 608 6159 6476
refl 6452
law 6478
subst 6473 6451 611 6477 6479
subst 6453 6468 6454 6472 6480
subst 6453 6454 774 6467 6481
* 608 3521
+ 6451 2305
= 6483 6484
spec 6182 57 6183
spec 6485 57 6486
subst 6450 6452 774 6482 6487
= 776 2305
refl 776
law 6490
subst 6489 596 596 1306 6491
subst 6450 776 774 6488 6492
mp 777 6449 6493
intro 6494
= 772 0
* 306 770
+ 6497 3498
= 6498 0
= 6498 3510
= 6497 501
refl 6497
law 6502
subst 6501 770 726 964 6503
refl 6498
law 6505
subst 6500 6497 773 6504 6506
subst 6499 4415 774 4419 6507
subst 6499 774 774 4414 6508
+ 612 4015
+ 6497 5
= 6510 6511
+ 5654 4015
+ 6497 11
= 6513 6514
all 6515
spec 5665 523 5666
spec 6516 1 6517
spec 6512 57 6518
subst 6496 6498 774 6509 6519
= 772 6150
subst 6521 612 612 5674 6458
subst 6496 772 772 6459 6522
subst 6496 772 774 6520 6523
mp 775 6495 6524
intro 6525
= 770 0
* 306 598
+ 6528 1702
= 6529 0
= 0 726
subst 6531 726 726 2125 2125
+ 664 1702
= 6533 3673
refl 6533
law 6535
subst 6534 1702 57 1706 6536
= 6529 4215
= 6528 501
refl 6528
law 6540
subst 6539 598 600 964 6541
refl 6529
law 6543
subst 6538 6528 664 6542 6544
subst 6530 6533 726 6537 6545
subst 6530 726 726 6532 6546
+ 608 3688
+ 6528 227
= 6548 6549
+ 5073 3688
+ 6528 11
= 6551 6552
all 6553
spec 5084 509 5085
spec 6554 57 6555
spec 6550 1 6556
subst 6527 6529 726 6547 6557
+ 608 0
= 770 6559
refl 770
law 6561
subst 6560 523 523 1076 6562
= 770 3935
subst 6564 608 608 2650 6562
subst 6527 770 770 6563 6565
subst 6527 770 726 6558 6566
mp 771 6526 6567
intro 6568
= 768 0
+ 764 3743
= 6571 0
+ 642 1
* 306 6573
+ 6574 3498
= 6575 0
= 6575 3510
= 6574 501
spec 3 642 964
refl 6574
law 6580
subst 6578 6573 642 6579 6581
refl 6575
law 6583
subst 6577 6574 729 6582 6584
subst 6576 4837 730 4842 6585
subst 6576 730 730 4836 6586
+ 764 3766
+ 6574 5
= 6588 6589
+ 729 8
+ 6591 3766
+ 6574 11
= 6592 6593
all 6594
+ 6591 491
+ 642 20
* 306 6597
+ 6598 11
= 6596 6599
all 6600
all 6601
spec 499 642 964
spec 6602 1 6603
spec 6595 1 6604
spec 6590 57 6605
subst 6572 6575 730 6587 6606
subst 2309 57 3743 3803 2311
= 768 485
subst 6609 764 764 5593 2311
subst 6570 768 6571 6608 6610
subst 6570 6571 730 6607 6611
mp 769 6569 6612
intro 6613
= 766 0
* 306 602
+ 6616 1048
= 6617 0
+ 664 509
= 6619 0
= 763 1884
refl 763
law 6622
subst 6621 509 509 1061 6623
= 6619 4251
refl 6619
law 6626
subst 6625 664 665 3666 6627
subst 6620 763 763 6624 6628
subst 6620 763 764 964 6629
+ 664 1048
= 6631 3673
refl 6631
law 6633
subst 6632 1048 509 1049 6634
= 6617 4488
= 6616 501
refl 6616
law 6638
subst 6637 602 600 964 6639
refl 6617
law 6641
subst 6636 6616 664 6640 6642
subst 6618 6631 6619 6635 6643
subst 6618 6619 764 6630 6644
* 509 3713
+ 6616 981
= 6646 6647
spec 3857 596 3858
spec 6648 57 6649
subst 6615 6617 764 6645 6650
subst 2315 642 642 2323 2328
subst 6615 766 764 6651 6652
mp 767 6614 6653
intro 6654
= 763 0
+ 4832 4511
= 6657 0
subst 5590 764 764 5593 5593
+ 729 4511
= 6660 4838
refl 6660
law 6662
subst 6661 4511 1 4519 6663
= 6657 4523
refl 6657
law 6666
subst 6665 4832 729 4847 6667
subst 6658 6660 764 6664 6668
subst 6658 764 764 6659 6669
spec 4855 1 4870
subst 6656 6657 764 6670 6671
= 763 4251
subst 6673 665 665 1903 6623
subst 6656 763 763 6624 6674
subst 6656 763 764 6672 6675
mp 765 6655 6676
intro 6677
= 761 0
* 306 759
+ 6680 3498
= 6681 0
+ 574 3498
= 6683 3888
refl 6683
law 6685
subst 6684 3498 57 3506 6686
= 6681 3510
= 6680 501
refl 6680
law 6690
subst 6689 759 571 964 6691
refl 6681
law 6693
subst 6688 6680 574 6692 6694
subst 6682 6683 575 6687 6695
subst 6682 575 575 5100 6696
+ 755 3713
+ 6680 5
= 6698 6699
+ 4181 3713
+ 6680 11
= 6701 6702
all 6703
spec 4192 596 4193
spec 6704 1 6705
spec 6700 57 6706
subst 6679 6681 575 6697 6707
= 761 2108
refl 761
law 6710
subst 6709 642 642 2323 6711
= 761 5151
subst 6713 755 755 4121 6711
subst 6679 761 761 6712 6714
subst 6679 761 575 6708 6715
mp 762 6678 6716
intro 6717
= 759 0
+ 4205 507
= 6720 0
= 6720 5269
refl 6720
law 6723
subst 6722 4205 543 4220 6724
subst 6721 6092 6073 6096 6725
subst 6721 6073 571 6091 6726
spec 4228 57 4243
subst 6719 6720 571 6727 6728
= 759 4246
refl 759
law 6731
subst 6730 596 596 1306 6732
= 759 3448
subst 6734 749 749 4254 6732
subst 6719 759 759 6733 6735
subst 6719 759 571 6729 6736
mp 760 6718 6737
intro 6738
= 757 0
* 306 740
* 654 57
+ 6741 6742
= 6743 0
+ 751 654
= 6745 0
+ 752 0
= 753 6747
refl 753
law 6749
subst 6748 654 654 4371 6750
+ 0 654
= 6745 6752
= 0 752
spec 3 751 964
refl 752
law 6756
subst 6754 752 751 6755 6757
refl 6745
law 6759
subst 6753 751 752 6758 6760
subst 6746 753 753 6751 6761
subst 6746 753 755 964 6762
+ 751 6742
+ 751 0
= 6764 6765
spec 59 654 964
refl 6764
law 6768
subst 6766 6742 654 6767 6769
+ 0 6742
= 6743 6771
= 6741 501
refl 6741
law 6774
subst 6773 740 742 964 6775
refl 6743
law 6777
subst 6772 6741 751 6776 6778
subst 6744 6764 6745 6770 6779
subst 6744 6745 755 6763 6780
* 654 3673
+ 6741 2116
= 6782 6783
* 654 513
* 654 8
* 306 6786
+ 6787 2116
= 6785 6788
all 6789
spec 519 654 964
spec 6790 600 6791
spec 6784 57 6792
subst 6740 6743 755 6781 6793
subst 2117 726 726 2125 2130
subst 6740 757 755 6794 6795
mp 758 6739 6796
intro 6797
= 753 0
* 306 748
+ 6800 4511
= 6801 0
subst 4118 755 755 4121 4121
+ 754 4511
= 6804 4129
refl 6804
law 6806
subst 6805 4511 1 4519 6807
= 6801 4523
= 6800 501
refl 6800
law 6811
subst 6810 748 749 964 6812
refl 6801
law 6814
subst 6809 6800 754 6813 6815
subst 6802 6804 755 6808 6816
subst 6802 755 755 6803 6817
+ 752 3639
+ 6800 5
= 6819 6820
+ 751 8
+ 6822 3639
+ 6800 11
= 6823 6824
all 6825
+ 6822 491
+ 742 20
* 306 6828
+ 6829 11
= 6827 6830
all 6831
all 6832
spec 499 742 964
spec 6833 633 6834
spec 6826 1 6835
spec 6821 1 6836
subst 6799 6801 755 6818 6837
= 753 6752
subst 6839 752 752 6757 6750
subst 6799 753 753 6751 6840
subst 6799 753 755 6838 6841
mp 756 6798 6842
intro 6843
= 748 0
* 306 746
+ 6846 3498
= 6847 0
= 0 749
subst 6849 749 749 4254 4254
+ 540 3498
= 6851 3948
refl 6851
law 6853
subst 6852 3498 57 3506 6854
= 6847 3510
= 6846 501
refl 6846
law 6858
subst 6857 746 535 964 6859
refl 6847
law 6861
subst 6856 6846 540 6860 6862
subst 6848 6851 749 6855 6863
subst 6848 749 749 6850 6864
+ 742 3688
+ 6846 5
= 6866 6867
+ 4680 3688
+ 6846 11
= 6869 6870
all 6871
spec 4691 509 4692
spec 6872 1 6873
spec 6868 57 6874
subst 6845 6847 749 6865 6875
= 748 4116
subst 6877 742 742 4275 4269
subst 6845 748 748 4270 6878
subst 6845 748 749 6876 6879
mp 750 6844 6880
intro 6881
= 746 0
+ 4704 4511
= 6884 0
+ 534 4511
= 6886 4000
refl 6886
law 6888
subst 6887 4511 1 4519 6889
= 6884 4523
refl 6884
law 6892
subst 6891 4704 534 4718 6893
subst 6885 6886 535 6890 6894
subst 6885 535 535 5324 6895
spec 4726 1 4741
subst 6883 6884 535 6896 6897
= 746 3607
refl 746
law 6900
subst 6899 509 509 1061 6901
= 746 4251
subst 6903 736 736 3616 6901
subst 6883 746 746 6902 6904
subst 6883 746 535 6898 6905
mp 747 6882 6906
intro 6907
= 744 0
+ 730 3743
= 6910 0
+ 6574 507
= 6912 0
+ 729 306
= 6914 0
* 306 646
+ 6916 1
= 6917 0
subst 4033 531 531 1193 1193
= 531 3965
subst 6920 1 1 989 1193
= 6917 2
= 6916 501
refl 6916
law 6924
subst 6923 646 527 964 6925
refl 6917
law 6927
subst 6922 6916 530 6926 6928
subst 6918 531 531 6921 6929
subst 6918 531 531 6919 6930
spec 505 642 964
subst 6915 6917 531 6931 6932
+ 729 507
= 6934 4838
refl 6934
law 6936
subst 6935 507 306 3342 6937
= 6912 5269
refl 6912
law 6940
subst 6939 6574 729 6582 6941
subst 6913 6934 6914 6938 6942
subst 6913 6914 531 6933 6943
+ 730 3766
+ 6574 227
= 6945 6946
spec 6595 57 6604
spec 6947 57 6948
subst 6911 6912 531 6944 6949
+ 730 0
= 744 6951
refl 744
law 6953
subst 6952 57 3743 3803 6954
= 744 485
subst 6956 730 730 2338 6954
subst 6909 744 6910 6955 6957
subst 6909 6910 531 6950 6958
mp 745 6908 6959
intro 6960
= 740 0
* 306 738
* 654 1
+ 6963 6964
= 6965 0
= 742 0
+ 742 1
spec 3 742 964
= 6968 4266
refl 6968
law 6971
subst 6970 1 1 989 6972
= 742 2
subst 6974 741 742 4276 4275
subst 6967 6968 6968 6973 6975
subst 6967 6968 742 6969 6976
+ 741 6964
= 6978 4283
spec 52 654 964
refl 6978
law 6981
subst 6979 6964 1 6980 6982
+ 0 6964
= 6965 6984
= 6963 501
refl 6963
law 6987
subst 6986 738 736 964 6988
refl 6965
law 6990
subst 6985 6963 741 6989 6991
subst 6966 6978 742 6983 6992
subst 6966 742 742 6977 6993
* 654 3713
+ 6963 2116
= 6995 6996
spec 6790 596 6791
spec 6997 1 6998
subst 6962 6965 742 6994 6999
= 740 2116
refl 740
law 7002
subst 7001 600 600 1321 7003
subst 6962 740 742 7000 7004
mp 743 6961 7005
intro 7006
= 738 0
* 306 6742
+ 7009 6742
= 7010 0
+ 732 654
= 7012 0
= 734 4920
refl 734
law 7015
subst 7014 654 654 4371 7016
= 7012 6752
refl 7012
law 7019
subst 7018 732 733 4930 7020
subst 7013 734 734 7017 7021
subst 7013 734 736 964 7022
+ 732 6742
= 7024 4937
refl 7024
law 7026
subst 7025 6742 654 6767 7027
= 7010 6771
= 7009 501
refl 7009
law 7031
subst 7030 6742 654 6767 7032
refl 7010
law 7034
subst 7029 7009 732 7033 7035
subst 7011 7024 7012 7028 7036
subst 7011 7012 736 7023 7037
* 654 3521
+ 7009 2116
= 7039 7040
spec 6790 57 6791
spec 7041 57 7042
subst 7008 7010 736 7038 7043
= 738 2116
refl 738
law 7046
subst 7045 596 596 1306 7047
subst 7008 738 736 7044 7048
mp 739 7007 7049
intro 7050
= 734 0
* 306 728
+ 7053 4511
= 7054 0
= 7054 4523
= 7053 501
refl 7053
law 7058
subst 7057 728 730 964 7059
refl 7054
law 7061
subst 7056 7053 735 7060 7062
subst 7055 4799 736 4803 7063
subst 7055 736 736 4798 7064
+ 733 3639
+ 7053 5
= 7066 7067
+ 4986 3639
+ 7053 11
= 7069 7070
all 7071
spec 4997 633 4998
spec 7072 1 7073
spec 7068 1 7074
subst 7052 7054 736 7065 7075
= 734 6752
subst 7077 733 733 4929 7016
subst 7052 734 734 7017 7078
subst 7052 734 736 7076 7079
mp 737 7051 7080
intro 7081
= 728 0
* 306 707
+ 7084 3498
= 7085 0
= 7085 3510
= 7084 501
refl 7084
law 7089
subst 7088 707 642 964 7090
refl 7085
law 7092
subst 7087 7084 729 7091 7093
subst 7086 4837 730 4842 7094
subst 7086 730 730 4836 7095
+ 654 3688
+ 7084 5
= 7097 7098
+ 653 8
+ 7100 3688
+ 7084 11
= 7101 7102
all 7103
+ 7100 491
+ 633 20
* 306 7106
+ 7107 11
= 7105 7108
all 7109
all 7110
spec 499 633 964
spec 7111 509 7112
spec 7104 1 7113
spec 7099 57 7114
subst 7083 7085 730 7096 7115
= 728 4116
subst 7117 654 654 4371 4365
subst 7083 728 728 4366 7118
subst 7083 728 730 7116 7119
mp 731 7082 7120
intro 7121
= 725 0
+ 665 3743
= 7124 0
* 306 1289
+ 7126 3498
= 7127 0
+ 664 3498
= 7129 3673
refl 7129
law 7131
subst 7130 3498 57 3506 7132
= 7127 3510
= 7126 501
refl 7126
law 7136
subst 7135 1289 600 1290 7137
refl 7127
law 7139
subst 7134 7126 664 7138 7140
subst 7128 7129 726 7133 7141
subst 7128 726 726 6532 7142
+ 665 3766
+ 7126 5
= 7144 7145
+ 4856 3766
+ 7126 11
= 7147 7148
all 7149
spec 4867 1 4868
spec 7150 1 7151
spec 7146 57 7152
subst 7125 7127 726 7143 7153
subst 2119 57 3743 3803 2121
= 725 485
subst 7156 665 665 1903 2121
subst 7123 725 7124 7155 7157
subst 7123 7124 726 7154 7158
mp 727 7122 7159
intro 7160
= 723 0
+ 5097 3498
= 7163 0
= 7163 3510
refl 7163
law 7166
subst 7165 5097 574 5110 7167
subst 7164 6683 575 6687 7168
subst 7164 575 575 5100 7169
+ 552 3688
+ 5097 5
= 7171 7172
spec 5122 1 5123
spec 7173 57 7174
subst 7162 7163 575 7170 7175
= 723 1872
refl 723
law 7178
subst 7177 633 633 2836 7179
= 723 4116
subst 7181 552 552 3453 7179
subst 7162 723 723 7180 7182
subst 7162 723 575 7176 7183
mp 724 7161 7184
intro 7185
= 721 0
+ 6075 4511
= 7188 0
= 7188 4523
refl 7188
law 7191
subst 7190 6075 570 6084 7192
subst 7189 5879 571 5884 7193
subst 7189 571 571 5878 7194
+ 544 3521
+ 6075 5
= 7196 7197
+ 6111 3521
+ 6075 11
= 7199 7200
all 7201
spec 6122 57 6123
spec 7202 1 7203
spec 7198 1 7204
subst 7187 7188 571 7195 7205
= 721 1167
refl 721
law 7208
subst 7207 509 509 1061 7209
= 721 4251
subst 7211 544 544 3564 7209
subst 7187 721 721 7210 7212
subst 7187 721 571 7206 7213
mp 722 7186 7214
intro 7215
= 719 0
* 306 717
* 659 1
+ 7218 7219
= 7220 0
+ 551 7219
= 7222 3461
spec 52 659 964
refl 7222
law 7225
subst 7223 7219 1 7224 7226
+ 0 7219
= 7220 7228
= 7218 501
refl 7218
law 7231
subst 7230 717 544 964 7232
refl 7220
law 7234
subst 7229 7218 551 7233 7235
subst 7221 7222 552 7227 7236
subst 7221 552 552 4575 7237
* 659 3673
+ 7218 1879
= 7239 7240
* 659 513
* 659 8
* 306 7243
+ 7244 1879
= 7242 7245
all 7246
spec 519 659 964
spec 7247 600 7248
spec 7241 1 7249
subst 7217 7220 552 7238 7250
subst 1880 665 665 1903 1908
subst 7217 719 552 7251 7252
mp 720 7216 7253
intro 7254
= 717 0
* 306 715
+ 7257 7219
= 7258 0
+ 543 7219
= 7260 3570
refl 7260
law 7262
subst 7261 7219 1 7224 7263
= 7258 7228
= 7257 501
refl 7257
law 7267
subst 7266 715 538 964 7268
refl 7258
law 7270
subst 7265 7257 543 7269 7271
subst 7259 7260 544 7264 7272
subst 7259 544 544 3568 7273
* 659 3713
+ 7257 1879
= 7275 7276
spec 7247 596 7248
spec 7277 1 7278
subst 7256 7258 544 7274 7279
= 717 1879
refl 717
law 7282
subst 7281 600 600 1321 7283
subst 7256 717 544 7280 7284
mp 718 7255 7285
intro 7286
= 715 0
* 659 57
* 306 7289
+ 7290 7289
= 7291 0
+ 711 659
= 7293 0
= 713 2812
refl 713
law 7296
subst 7295 659 659 2851 7297
+ 0 659
= 7293 7299
spec 3 711 964
subst 4966 712 711 7301 2866
refl 7293
law 7303
subst 7300 711 712 7302 7304
subst 7294 713 713 7298 7305
subst 7294 713 538 964 7306
+ 711 7289
= 7308 3587
spec 59 659 964
refl 7308
law 7311
subst 7309 7289 659 7310 7312
+ 0 7289
= 7291 7314
= 7290 501
refl 7290
law 7317
subst 7316 7289 659 7310 7318
refl 7291
law 7320
subst 7315 7290 711 7319 7321
subst 7292 7308 7293 7313 7322
subst 7292 7293 538 7307 7323
* 659 3521
+ 7290 1879
= 7325 7326
spec 7247 57 7248
spec 7327 57 7328
subst 7288 7291 538 7324 7329
= 715 1879
refl 715
law 7332
subst 7331 596 596 1306 7333
subst 7288 715 538 7330 7334
mp 716 7287 7335
intro 7336
= 713 0
* 306 709
+ 7339 3498
= 7340 0
= 7340 3510
= 7339 501
refl 7339
law 7344
subst 7343 709 531 964 7345
refl 7340
law 7347
subst 7342 7339 534 7346 7348
subst 7341 4709 538 4713 7349
subst 7341 538 538 4708 7350
+ 712 3639
+ 7339 5
= 7352 7353
+ 711 8
+ 7355 3639
+ 7339 11
= 7356 7357
all 7358
+ 7355 491
+ 659 20
* 306 7361
+ 7362 11
= 7360 7363
all 7364
all 7365
spec 499 659 964
spec 7366 633 7367
spec 7359 1 7368
spec 7354 57 7369
subst 7338 7340 538 7351 7370
= 713 7299
subst 7372 712 712 2866 7297
subst 7338 713 713 7298 7373
subst 7338 713 538 7371 7374
mp 714 7337 7375
intro 7376
= 709 0
+ 7084 507
= 7379 0
= 7379 5269
refl 7379
law 7382
subst 7381 7084 729 7091 7383
subst 7380 6934 6914 6938 7384
subst 7380 6914 531 6933 7385
+ 659 3688
+ 7084 227
= 7387 7388
spec 7104 57 7113
spec 7389 57 7390
subst 7378 7379 531 7386 7391
+ 659 0
= 709 7393
refl 709
law 7395
subst 7394 633 633 2836 7396
= 709 4116
subst 7398 659 659 2851 7396
subst 7378 709 709 7397 7399
subst 7378 709 531 7392 7400
mp 710 7377 7401
intro 7402
= 707 0
* 306 595
+ 7405 1702
= 7406 0
= 0 642
subst 7408 642 642 2323 2323
+ 599 1702
= 7410 3713
refl 7410
law 7412
subst 7411 1702 57 1706 7413
= 7406 4215
= 7405 501
refl 7405
law 7417
subst 7416 595 596 964 7418
refl 7406
law 7420
subst 7415 7405 599 7419 7421
subst 7407 7410 642 7414 7422
subst 7407 642 642 7409 7423
+ 633 3521
+ 7405 227
= 7425 7426
+ 522 8
+ 7428 3521
+ 7405 11
= 7429 7430
all 7431
+ 7428 491
+ 509 20
* 306 7434
+ 7435 11
= 7433 7436
all 7437
all 7438
spec 499 509 964
spec 7439 57 7440
spec 7432 57 7441
spec 7427 1 7442
subst 7404 7406 642 7424 7443
+ 633 0
= 707 7445
refl 707
law 7447
subst 7446 509 509 1061 7448
= 707 4251
subst 7450 633 633 2836 7448
subst 7404 707 707 7449 7451
subst 7404 707 642 7444 7452
mp 708 7403 7453
intro 7454
= 705 0
+ 6616 3815
= 7457 0
+ 664 3815
= 7459 3673
refl 7459
law 7461
subst 7460 3815 1 3834 7462
= 7457 3838
refl 7457
law 7465
subst 7464 6616 664 6640 7466
subst 7458 7459 665 7463 7467
subst 7458 665 665 4885 7468
spec 6648 1 6649
subst 7456 7457 665 7469 7470
subst 1891 600 600 1321 1893
subst 7456 705 665 7471 7472
mp 706 7455 7473
intro 7474
* 132 0
= 7476 20
imp 7477 89
all 7478
imp 7479 89
= 7476 493
imp 7481 89
all 7482
v n5
* 7484 0
= 7485 117
imp 7486 89
all 7487
imp 7488 89
+ 132 117
+ 7490 0
= 7491 132
imp 7492 89
all 7493
imp 7494 89
= 20 1
v n6
* 7497 0
= 7498 8
imp 7499 89
all 7500
imp 7501 89
= 0 117
refl 20
law 7504
subst 7503 20 1 964 7505
spec 92 132 964
subst 7502 1 20 7506 7507
intro 7508
= 118 1
imp 7510 89
all 7511
imp 7512 89
spec 685 20 964
+ 117 132
+ 7515 0
+ 1 132
= 7516 7517
imp 7518 89
all 7519
imp 7520 89
+ 132 8
+ 7522 0
+ 1 8
= 7523 7524
imp 7525 89
all 7526
imp 7527 89
= 133 1
imp 7529 89
all 7530
imp 7531 89
imp 7528 7532
+ 7484 8
+ 7534 0
= 7535 21
imp 7536 89
all 7537
imp 7538 89
+ 7484 0
= 7540 20
imp 7541 89
all 7542
imp 7543 89
imp 7539 7544
all 7545
spec 171 20 964
spec 7546 1 7547
spec 7533 117 7548
= 7491 7517
imp 7550 89
all 7551
imp 7552 89
= 7516 7490
imp 7554 89
all 7555
imp 7556 89
+ 132 7484
+ 7558 0
+ 7484 132
= 7559 7560
imp 7561 89
all 7562
imp 7563 89
+ 7560 0
= 7565 8
imp 7566 89
all 7567
imp 7568 89
= 7559 8
imp 7570 89
all 7571
imp 7572 89
imp 7569 7573
imp 7564 7574
+ 1 117
+ 7484 7497
+ 7577 0
= 7578 20
imp 7579 89
all 7580
imp 7581 89
= 7578 8
imp 7583 89
all 7584
imp 7585 89
imp 113 7586
imp 7582 7587
all 7588
+ 20 117
spec 130 7590 964
spec 7589 493 7591
spec 7575 7576 7592
= 7590 493
= 7515 0
imp 7595 7573
spec 115 7590 964
spec 7596 493 7597
= 0 7490
+ 0 132
= 133 7600
spec 18 117 964
spec 7601 20 7602
refl 493
law 7604
subst 7599 493 7590 7603 7605
mp 7594 7598 7606
mp 7557 7593 7607
= 133 7517
imp 7609 89
all 7610
imp 7611 89
= 7565 7484
imp 7613 89
all 7614
imp 7615 89
= 7540 8
imp 7617 89
all 7618
imp 7619 89
imp 7620 7569
imp 7616 7621
+ 7497 7484
+ 7623 0
= 7624 20
imp 7625 89
all 7626
imp 7627 89
= 7624 8
imp 7629 89
all 7630
imp 7631 89
imp 113 7632
imp 7628 7633
all 7634
spec 130 493 964
spec 7635 117 7636
spec 7622 7576 7637
mp 7495 7638 964
= 117 7576
= 132 0
imp 7641 7620
spec 115 117 964
spec 7642 7576 7643
= 0 7517
spec 6 117 964
refl 7576
law 7647
subst 7645 7576 117 7646 7648
mp 7640 7644 7649
mp 7612 7639 7650
mp 7553 7608 7651
mp 7521 7549 7652
mp 7513 7514 7653
mp 7496 7509 7654
intro 7655
* 7484 8
+ 7657 0
= 7658 132
imp 7659 89
all 7660
imp 7661 89
= 7491 7657
imp 7663 89
all 7664
imp 7665 89
* 7497 20
= 7565 7667
imp 7668 89
all 7669
imp 7670 89
+ 7667 0
= 7672 8
imp 7673 89
all 7674
imp 7675 89
imp 7676 7569
imp 7671 7677
spec 7635 7476 7636
spec 7678 117 7679
= 493 7476
= 7490 0
imp 7682 7569
spec 115 493 964
spec 7683 7476 7684
= 0 7657
refl 7476
law 7687
subst 7686 7476 493 964 7688
mp 7681 7685 7689
mp 7666 7680 7690
* 7484 20
+ 7692 0
= 7693 132
imp 7694 89
all 7695
imp 7696 89
= 7658 7692
imp 7698 89
all 7699
imp 7700 89
* 7497 117
= 7672 7702
imp 7703 89
all 7704
imp 7705 89
+ 7702 0
= 7707 8
imp 7708 89
all 7709
imp 7710 89
imp 7711 7676
imp 7706 7712
v n7
* 7714 117
+ 7715 0
= 7716 20
imp 7717 89
all 7718
imp 7719 89
= 7716 8
imp 7721 89
all 7722
imp 7723 89
imp 113 7724
imp 7720 7725
all 7726
* 132 8
spec 130 7476 964
spec 7727 7728 7729
spec 7713 117 7730
= 7540 7484
imp 7732 89
all 7733
imp 7734 89
+ 7497 0
= 7736 7497
imp 7737 89
all 7738
imp 7739 89
* 7497 8
= 7672 7741
imp 7742 89
all 7743
imp 7744 89
imp 113 7745
imp 7740 7746
+ 7714 0
= 7748 7714
imp 7749 89
all 7750
imp 7751 89
* 7714 20
+ 7753 0
* 7714 8
= 7754 7755
imp 7756 89
all 7757
imp 7758 89
imp 113 7759
imp 7752 7760
all 7761
v n8
+ 7763 0
= 7764 117
imp 7765 89
all 7766
imp 7767 89
* 7763 20
+ 7769 0
= 7770 153
imp 7771 89
all 7772
imp 7773 89
imp 113 7774
imp 7768 7775
all 7776
all 7777
spec 162 132 964
spec 7778 132 7779
spec 7762 0 7780
spec 7747 8 7781
spec 97 132 964
mp 7735 7782 7783
imp 126 89
= 11 117
imp 7786 89
all 7787
imp 7788 89
imp 7785 7789
spec 211 8 964
spec 7790 0 7791
mp 205 7792 964
mp 209 7784 7793
mp 7701 7731 7794
= 7728 117
= 7692 0
imp 7797 7711
spec 115 7728 964
spec 7798 117 7799
mp 7796 7800 964
mp 7697 7795 7801
mp 7662 7691 7802
mp 7495 7656 7803
mp 7489 964 7804
intro 7805
= 7498 132
imp 7807 89
all 7808
imp 7809 89
spec 7808 0 964
+ 132 7485
= 7812 7490
+ 0 7741
= 7814 7600
= 7741 132
imp 7815 7816
+ 0 7753
= 7818 16
= 7753 8
imp 7819 7820
all 7821
spec 49 7485 964
spec 7822 117 7823
spec 7817 132 7824
+ 7484 7741
= 7826 0
+ 7692 7485
+ 7702 7741
= 7829 0
* 7484 28
* 7497 140
= 7832 0
= 7832 7498
refl 7831
law 7835
subst 7834 28 8 964 7836
subst 7833 7657 7490 964 7837
= 0 7832
* 7497 118
+ 7702 7498
= 7840 7841
* 7714 11
* 7714 0
+ 7755 7844
= 7843 7845
all 7846
spec 80 7484 964
spec 7847 20 7848
spec 7842 0 7849
subst 7839 7831 7828 7850 7836
subst 7830 7831 7490 7838 7851
= 7826 7814
= 0 7702
refl 7692
law 7855
subst 7854 7692 132 964 7856
refl 7812
law 7858
subst 7853 132 7692 7857 7859
subst 7827 7828 7490 7852 7860
mp 7813 7825 7861
mp 7486 7811 7862
intro 7863
mp 7810 964 7864
intro 7865
gen 7866
mp 112 964 7867
intro 7868
dne 7869
mp 7489 964 7870
intro 7871
mp 205 7806 7872
intro 7873
dne 7874
mp 7489 964 7875
intro 7876
gen 7877
mp 7483 964 7878
intro 7879
dne 7880
mp 7480 964 7881
intro 7882
gen 7883
mp 690 964 7884
intro 7885
dne 7886
intro 7887
intro 7888
gen 7889
gen 7890
gen 7891
mp 704 7475 7892
intro 7893
spec 218 1 1932
mp 684 7895 964
spec 102 0 964
mp 102 7896 7897
intro 7898
gen 7899
mp 686 7894 7900
intro 7901
= 679 0
* 306 677
* 665 1
+ 7904 7905
= 7906 0
= 624 0
+ 624 1
spec 3 624 964
+ 624 0
= 7909 7911
refl 7909
law 7913
subst 7912 1 1 989 7914
= 624 2
= 0 624
spec 3 623 964
refl 624
law 7919
subst 7917 624 623 7918 7920
subst 7916 623 624 7921 7920
subst 7908 7909 7909 7915 7922
subst 7908 7909 624 7910 7923
+ 623 7905
+ 623 0
= 7925 7926
spec 52 665 964
refl 7925
law 7929
subst 7927 7905 1 7928 7930
+ 0 7905
= 7906 7932
= 7904 501
refl 7904
law 7935
subst 7934 677 620 964 7936
refl 7906
law 7938
subst 7933 7904 623 7937 7939
subst 7907 7925 624 7931 7940
subst 7907 624 624 7924 7941
* 665 3673
+ 7904 1263
= 7943 7944
* 665 513
* 665 8
* 306 7947
+ 7948 1263
= 7946 7949
all 7950
spec 519 665 964
spec 7951 600 7952
spec 7945 1 7953
subst 7903 7906 624 7942 7954
= 679 1263
refl 679
law 7957
subst 7956 665 665 1903 7958
subst 7903 679 624 7955 7959
mp 680 7902 7960
intro 7961
= 677 0
* 306 675
+ 7964 7905
= 7965 0
= 620 0
+ 620 1
spec 3 620 964
+ 620 0
= 7968 7970
refl 7968
law 7972
subst 7971 1 1 989 7973
= 620 2
= 0 620
spec 3 619 964
refl 620
law 7978
subst 7976 620 619 7977 7979
subst 7975 619 620 7980 7979
subst 7967 7968 7968 7974 7981
subst 7967 7968 620 7969 7982
+ 619 7905
+ 619 0
= 7984 7985
refl 7984
law 7987
subst 7986 7905 1 7928 7988
= 7965 7932
= 7964 501
refl 7964
law 7992
subst 7991 675 616 964 7993
refl 7965
law 7995
subst 7990 7964 619 7994 7996
subst 7966 7984 620 7989 7997
subst 7966 620 620 7983 7998
* 665 3713
+ 7964 1263
= 8000 8001
spec 7951 596 7952
spec 8002 1 8003
subst 7963 7965 620 7999 8004
= 677 1263
refl 677
law 8007
subst 8006 600 600 1321 8008
subst 7963 677 620 8005 8009
mp 678 7962 8010
intro 8011
= 675 0
* 665 57
* 306 8014
+ 8015 8014
= 8016 0
+ 671 665
= 8018 0
= 673 4466
refl 673
law 8021
subst 8020 665 665 1903 8022
+ 0 665
= 8018 8024
refl 8018
law 8026
subst 8025 671 672 4476 8027
subst 8019 673 673 8023 8028
subst 8019 673 616 964 8029
+ 671 8014
= 8031 4483
spec 59 665 964
refl 8031
law 8034
subst 8032 8014 665 8033 8035
+ 0 8014
= 8016 8037
= 8015 501
refl 8015
law 8040
subst 8039 8014 665 8033 8041
refl 8016
law 8043
subst 8038 8015 671 8042 8044
subst 8017 8031 8018 8036 8045
subst 8017 8018 616 8030 8046
* 665 3521
+ 8015 1263
= 8048 8049
spec 7951 57 7952
spec 8050 57 8051
subst 8013 8016 616 8047 8052
= 675 1263
refl 675
law 8055
subst 8054 596 596 1306 8056
subst 8013 675 616 8053 8057
mp 676 8012 8058
intro 8059
= 673 0
* 306 669
+ 8062 4511
= 8063 0
= 0 616
refl 616
law 8066
subst 8065 616 616 8067 8067
+ 615 4511
+ 615 0
= 8069 8070
refl 8069
law 8072
subst 8071 4511 1 4519 8073
= 8063 4523
= 8062 501
refl 8062
law 8077
subst 8076 669 612 964 8078
refl 8063
law 8080
subst 8075 8062 615 8079 8081
subst 8064 8069 616 8074 8082
subst 8064 616 616 8068 8083
+ 672 3673
+ 8062 5
= 8085 8086
+ 4537 3673
+ 8062 11
= 8088 8089
all 8090
spec 4548 600 4549
spec 8091 1 8092
spec 8087 1 8093
subst 8061 8063 616 8084 8094
= 673 8024
subst 8096 672 672 4475 8022
subst 8061 673 673 8023 8097
subst 8061 673 616 8095 8098
mp 674 8060 8099
intro 8100
= 669 0
* 306 667
+ 8103 4511
= 8104 0
= 8104 4523
= 8103 501
refl 8103
law 8108
subst 8107 667 608 964 8109
refl 8104
law 8111
subst 8106 8103 611 8110 8112
subst 8105 5727 612 5731 8113
subst 8105 612 612 5726 8114
+ 665 3713
+ 8103 5
= 8116 8117
+ 4856 3713
+ 8103 11
= 8119 8120
all 8121
spec 4867 596 4868
spec 8122 1 8123
spec 8118 1 8124
subst 8102 8104 612 8115 8125
= 669 1884
refl 669
law 8128
subst 8127 600 600 1321 8129
= 669 1328
subst 8131 665 665 1903 8129
subst 8102 669 669 8130 8132
subst 8102 669 612 8126 8133
mp 670 8101 8134
intro 8135
= 667 0
* 306 628
+ 8138 3498
= 8139 0
= 0 608
subst 8141 608 608 2650 2650
+ 526 3498
= 8143 4015
refl 8143
law 8145
subst 8144 3498 57 3506 8146
= 8139 3510
= 8138 501
refl 8138
law 8150
subst 8149 628 523 964 8151
refl 8139
law 8153
subst 8148 8138 526 8152 8154
subst 8140 8143 608 8147 8155
subst 8140 608 608 8142 8156
+ 600 3521
+ 8138 5
= 8158 8159
+ 599 8
+ 8161 3521
+ 8138 11
= 8162 8163
all 8164
+ 8161 491
+ 596 20
* 306 8167
+ 8168 11
= 8166 8169
all 8170
all 8171
spec 499 596 964
spec 8172 57 8173
spec 8165 1 8174
spec 8160 57 8175
subst 8137 8139 608 8157 8176
= 667 1291
refl 667
law 8179
subst 8178 596 596 1306 8180
= 667 3448
subst 8182 600 600 1321 8180
subst 8137 667 667 8181 8183
subst 8137 667 608 8177 8184
mp 668 8136 8185
intro 8186
= 663 0
+ 659 3743
= 8189 0
+ 633 1
* 306 8191
+ 8192 507
= 8193 0
+ 653 306
= 8195 0
* 306 637
+ 8197 1
= 8198 0
subst 3664 665 665 1903 1903
= 665 3673
subst 8201 1 1 989 1903
= 8198 2
= 8197 501
refl 8197
law 8205
subst 8204 637 600 964 8206
refl 8198
law 8208
subst 8203 8197 664 8207 8209
subst 8199 665 665 8202 8210
subst 8199 665 665 8200 8211
spec 505 633 964
subst 8196 8198 665 8212 8213
+ 653 507
= 8215 3639
refl 8215
law 8217
subst 8216 507 306 3342 8218
= 8193 5269
= 8192 501
spec 3 633 964
refl 8192
law 8223
subst 8221 8191 633 8222 8224
refl 8193
law 8226
subst 8220 8192 653 8225 8227
subst 8194 8215 8195 8219 8228
subst 8194 8195 665 8214 8229
+ 659 3766
+ 8192 227
= 8231 8232
+ 7100 3766
+ 8192 11
= 8234 8235
all 8236
spec 7111 1 7112
spec 8237 57 8238
spec 8233 57 8239
subst 8190 8193 665 8230 8240
= 663 7393
refl 663
law 8243
subst 8242 57 3743 3803 8244
= 663 485
subst 8246 659 659 2851 8244
subst 8188 663 8189 8245 8247
subst 8188 8189 665 8241 8248
mp 666 8187 8249
intro 8250
s 654
= 8252 0
spec 486 654 964
subst 8253 658 659 964 8254
subst 1554 656 654 964 1757
subst 1421 8252 659 8255 8256
mp 662 8251 8257
intro 8258
= 658 0
+ 654 3743
= 8261 0
+ 8192 3498
= 8263 0
= 0 659
subst 8265 659 659 2851 2851
+ 653 3498
= 8267 3639
refl 8267
law 8269
subst 8268 3498 57 3506 8270
= 8263 3510
refl 8263
law 8273
subst 8272 8192 653 8225 8274
subst 8264 8267 659 8271 8275
subst 8264 659 659 8266 8276
+ 654 3766
+ 8192 5
= 8278 8279
spec 8237 1 8238
spec 8280 57 8281
subst 8262 8263 659 8277 8282
subst 2822 57 3743 3803 2824
= 658 485
subst 8285 654 654 4371 2824
subst 8260 658 8261 8284 8286
subst 8260 8261 659 8283 8287
mp 660 8259 8288
intro 8289
s 608
= 8291 0
spec 486 608 964
subst 8292 652 654 964 8293
subst 1572 650 608 964 1752
subst 1555 8291 654 8294 8295
mp 657 8290 8296
intro 8297
= 652 0
+ 608 3743
= 8300 0
* 306 1028
+ 8302 507
= 8303 0
+ 526 306
= 8305 0
+ 5051 1
= 8307 0
= 654 3639
subst 8309 1 1 989 4371
= 8307 2
refl 8307
law 8312
subst 8311 5051 653 5064 8313
subst 8308 654 654 8310 8314
subst 8308 654 654 5054 8315
spec 505 523 964
subst 8306 8307 654 8316 8317
+ 526 507
= 8319 4015
refl 8319
law 8321
subst 8320 507 306 3342 8322
= 8303 5269
= 8302 501
refl 8302
law 8326
subst 8325 1028 523 1029 8327
refl 8303
law 8329
subst 8324 8302 526 8328 8330
subst 8304 8319 8305 8323 8331
subst 8304 8305 654 8318 8332
+ 608 3766
+ 8302 227
= 8334 8335
+ 5073 3766
+ 8302 11
= 8337 8338
all 8339
spec 5084 1 5085
spec 8340 57 8341
spec 8336 57 8342
subst 8301 8303 654 8333 8343
= 652 6559
refl 652
law 8346
subst 8345 57 3743 3803 8347
= 652 485
subst 8349 608 608 2650 8347
subst 8299 652 8300 8348 8350
subst 8299 8300 654 8344 8351
mp 655 8298 8352
intro 8353
s 527
= 8355 0
spec 486 527 964
subst 8356 607 608 964 8357
subst 1590 648 527 964 1747
subst 1573 8355 608 8358 8359
mp 651 8354 8360
intro 8361
s 642
= 8363 0
spec 486 642 964
subst 8364 646 527 964 8365
subst 1608 644 642 964 1742
subst 1591 8363 527 8366 8367
mp 649 8362 8368
intro 8369
= 646 0
+ 642 3743
= 8372 0
+ 596 1
* 306 8374
+ 8375 507
= 8376 0
+ 599 306
= 8378 0
+ 8138 1
= 8380 0
subst 4071 527 527 1091 1091
= 527 4015
subst 8383 1 1 989 1091
= 8380 2
refl 8380
law 8386
subst 8385 8138 526 8152 8387
subst 8381 527 527 8384 8388
subst 8381 527 527 8382 8389
spec 505 596 964
subst 8379 8380 527 8390 8391
+ 599 507
= 8393 3713
refl 8393
law 8395
subst 8394 507 306 3342 8396
= 8376 5269
= 8375 501
spec 3 596 964
refl 8375
law 8401
subst 8399 8374 596 8400 8402
refl 8376
law 8404
subst 8398 8375 599 8403 8405
subst 8377 8393 8378 8397 8406
subst 8377 8378 527 8392 8407
+ 642 3766
+ 8375 227
= 8409 8410
+ 8161 3766
+ 8375 11
= 8412 8413
all 8414
spec 8172 1 8173
spec 8415 57 8416
spec 8411 57 8417
subst 8373 8376 527 8408 8418
+ 642 0
= 646 8420
refl 646
law 8422
subst 8421 57 3743 3803 8423
= 646 485
subst 8425 642 642 2323 8423
subst 8371 646 8372 8424 8426
subst 8371 8372 527 8419 8427
mp 647 8370 8428
intro 8429
s 600
= 8431 0
spec 486 600 964
subst 8432 641 642 964 8433
subst 1626 639 600 964 1737
subst 1609 8431 642 8434 8435
mp 645 8430 8436
intro 8437
= 641 0
+ 600 3743
= 8440 0
+ 8375 3498
= 8442 0
+ 599 3498
= 8444 3713
refl 8444
law 8446
subst 8445 3498 57 3506 8447
= 8442 3510
refl 8442
law 8450
subst 8449 8375 599 8403 8451
subst 8443 8444 642 8448 8452
subst 8443 642 642 7409 8453
+ 600 3766
+ 8375 5
= 8455 8456
spec 8415 1 8416
spec 8457 57 8458
subst 8441 8442 642 8454 8459
subst 2317 57 3743 3803 2319
= 641 485
subst 8462 600 600 1321 2319
subst 8439 641 8440 8461 8463
subst 8439 8440 642 8460 8464
mp 643 8438 8465
intro 8466
s 633
= 8468 0
spec 486 633 964
subst 8469 637 600 964 8470
subst 1644 635 633 964 1732
subst 1627 8468 600 8471 8472
mp 640 8467 8473
intro 8474
= 637 0
+ 633 3743
= 8477 0
* 306 1039
+ 8479 507
= 8480 0
+ 522 306
= 8482 0
+ 7405 1
= 8484 0
subst 3706 600 600 1321 1321
= 600 3713
subst 8487 1 1 989 1321
= 8484 2
refl 8484
law 8490
subst 8489 7405 599 7419 8491
subst 8485 600 600 8488 8492
subst 8485 600 600 8486 8493
spec 505 509 964
subst 8483 8484 600 8494 8495
+ 522 507
= 8497 3688
refl 8497
law 8499
subst 8498 507 306 3342 8500
= 8480 5269
= 8479 501
refl 8479
law 8504
subst 8503 1039 509 1040 8505
refl 8480
law 8507
subst 8502 8479 522 8506 8508
subst 8481 8497 8482 8501 8509
subst 8481 8482 600 8496 8510
+ 633 3766
+ 8479 227
= 8512 8513
+ 7428 3766
+ 8479 11
= 8515 8516
all 8517
spec 7439 1 7440
spec 8518 57 8519
spec 8514 57 8520
subst 8478 8480 600 8511 8521
= 637 7445
refl 637
law 8524
subst 8523 57 3743 3803 8525
= 637 485
subst 8527 633 633 2836 8525
subst 8476 637 8477 8526 8528
subst 8476 8477 600 8522 8529
mp 638 8475 8530
intro 8531
s 523
= 8533 0
spec 486 523 964
subst 8534 632 633 964 8535
subst 1662 630 523 964 1727
subst 1645 8533 633 8536 8537
mp 636 8532 8538
intro 8539
= 632 0
+ 523 3743
= 8542 0
+ 8479 3498
= 8544 0
= 0 633
subst 8546 633 633 2836 2836
+ 522 3498
= 8548 3688
refl 8548
law 8550
subst 8549 3498 57 3506 8551
= 8544 3510
refl 8544
law 8554
subst 8553 8479 522 8506 8555
subst 8545 8548 633 8552 8556
subst 8545 633 633 8547 8557
+ 523 3766
+ 8479 5
= 8559 8560
spec 8518 1 8519
spec 8561 57 8562
subst 8543 8544 633 8558 8563
subst 2830 57 3743 3803 2832
= 632 485
subst 8566 523 523 1076 2832
subst 8541 632 8542 8565 8567
subst 8541 8542 633 8564 8568
mp 634 8540 8569
intro 8570
s 596
= 8572 0
spec 486 596 964
subst 8573 628 523 964 8574
subst 1680 626 596 964 1722
subst 1663 8572 523 8575 8576
mp 631 8571 8577
intro 8578
= 628 0
+ 596 3743
= 8581 0
* 306 1702
+ 8583 507
= 8584 0
+ 508 306
= 8586 0
* 306 507
+ 8588 1
= 8589 0
= 0 523
subst 8591 523 523 1076 1076
= 523 3688
subst 8593 1 1 989 1076
= 8589 2
= 8588 501
refl 8588
law 8597
subst 8596 507 509 964 8598
refl 8589
law 8600
subst 8595 8588 522 8599 8601
subst 8590 523 523 8594 8602
subst 8590 523 523 8592 8603
spec 505 57 964
subst 8587 8589 523 8604 8605
+ 508 507
= 8607 3521
refl 8607
law 8609
subst 8608 507 306 3342 8610
= 8584 5269
= 8583 501
spec 3 57 964
refl 8583
law 8615
subst 8613 1702 57 8614 8616
refl 8584
law 8618
subst 8612 8583 508 8617 8619
subst 8585 8607 8586 8611 8620
subst 8585 8586 523 8606 8621
+ 596 3766
+ 8583 227
= 8623 8624
+ 508 8
+ 8626 3766
+ 8583 11
= 8627 8628
all 8629
+ 8626 491
+ 57 20
* 306 8632
+ 8633 11
= 8631 8634
all 8635
all 8636
spec 499 57 964
spec 8637 1 8638
spec 8630 57 8639
spec 8625 57 8640
subst 8582 8584 523 8622 8641
+ 596 0
= 628 8643
refl 628
law 8645
subst 8644 57 3743 3803 8646
= 628 485
subst 8648 596 596 1306 8646
subst 8580 628 8581 8647 8649
subst 8580 8581 523 8642 8650
mp 629 8579 8651
intro 8652
s 509
= 8654 0
spec 486 509 964
subst 8655 595 596 964 8656
subst 1699 306 509 964 1717
subst 1681 8654 596 8657 8658
mp 627 8653 8659
intro 8660
= 622 0
* 306 618
+ 8663 4511
= 8664 0
subst 7917 624 624 7920 7920
+ 623 4511
= 8667 7926
refl 8667
law 8669
subst 8668 4511 1 4519 8670
= 8664 4523
= 8663 501
refl 8663
law 8674
subst 8673 618 620 964 8675
refl 8664
law 8677
subst 8672 8663 623 8676 8678
subst 8665 8667 624 8671 8679
subst 8665 624 624 8666 8680
+ 593 3713
+ 8663 5
= 8682 8683
+ 592 8
+ 8685 3713
+ 8663 11
= 8686 8687
all 8688
+ 8685 491
+ 589 20
* 306 8691
+ 8692 11
= 8690 8693
all 8694
all 8695
spec 499 589 964
spec 8696 596 8697
spec 8689 1 8698
spec 8684 1 8699
subst 8662 8664 624 8681 8700
subst 1287 600 600 1321 1326
= 622 1328
refl 593
law 8704
subst 8703 593 593 8705 1326
subst 8662 622 622 8702 8706
subst 8662 622 624 8701 8707
mp 625 8661 8708
intro 8709
= 618 0
* 306 604
+ 8712 507
= 8713 0
* 306 605
+ 8715 306
= 8716 0
* 306 614
+ 8718 1
= 8719 0
subst 7976 620 620 7979 7979
= 620 7985
subst 8722 1 1 989 7979
= 8719 2
= 8718 501
refl 8718
law 8726
subst 8725 614 616 964 8727
refl 8719
law 8729
subst 8724 8718 619 8728 8730
subst 8720 620 620 8723 8731
subst 8720 620 620 8721 8732
spec 505 605 964
subst 8717 8719 620 8733 8734
+ 8715 507
+ 8715 0
= 8736 8737
refl 8736
law 8739
subst 8738 507 306 3342 8740
= 8713 5269
= 8712 501
refl 8712
law 8744
subst 8743 604 605 964 8745
refl 8713
law 8747
subst 8742 8712 8715 8746 8748
subst 8714 8736 8716 8741 8749
subst 8714 8716 620 8735 8750
+ 589 3521
+ 8712 227
= 8752 8753
+ 570 8
+ 8755 3521
+ 8712 11
= 8756 8757
all 8758
+ 8755 491
+ 567 20
* 306 8761
+ 8762 11
= 8760 8763
all 8764
all 8765
spec 499 567 964
spec 8766 57 8767
spec 8759 57 8768
spec 8754 57 8769
subst 8711 8713 620 8751 8770
+ 589 0
= 618 8772
refl 618
law 8774
subst 8773 596 596 1306 8775
= 618 3448
refl 589
law 8778
subst 8777 589 589 8779 8775
subst 8711 618 618 8776 8780
subst 8711 618 620 8771 8781
mp 621 8710 8782
intro 8783
= 614 0
+ 605 3743
= 8786 0
+ 563 1
* 306 8788
+ 8789 507
= 8790 0
+ 566 306
= 8792 0
* 306 610
+ 8794 1
= 8795 0
= 616 8070
subst 8797 1 1 989 8067
= 8795 2
= 8794 501
refl 8794
law 8801
subst 8800 610 612 964 8802
refl 8795
law 8804
subst 8799 8794 615 8803 8805
subst 8796 616 616 8798 8806
subst 8796 616 616 8068 8807
spec 505 563 964
subst 8793 8795 616 8808 8809
+ 566 507
= 8811 3905
refl 8811
law 8813
subst 8812 507 306 3342 8814
= 8790 5269
= 8789 501
spec 3 563 964
refl 8789
law 8819
subst 8817 8788 563 8818 8820
refl 8790
law 8822
subst 8816 8789 566 8821 8823
subst 8791 8811 8792 8815 8824
subst 8791 8792 616 8810 8825
+ 605 3766
+ 8789 227
= 8827 8828
+ 566 8
+ 8830 3766
+ 8789 11
= 8831 8832
all 8833
+ 8830 491
+ 563 20
* 306 8836
+ 8837 11
= 8835 8838
all 8839
all 8840
spec 499 563 964
spec 8841 1 8842
spec 8834 57 8843
spec 8829 57 8844
subst 8787 8790 616 8826 8845
+ 605 0
= 614 8847
refl 614
law 8849
subst 8848 57 3743 3803 8850
= 614 485
refl 605
law 8853
subst 8852 605 605 8854 8850
subst 8785 614 8786 8851 8855
subst 8785 8786 616 8846 8856
mp 617 8784 8857
intro 8858
= 610 0
+ 563 3743
= 8861 0
* 306 1017
+ 8863 507
= 8864 0
+ 530 306
= 8866 0
+ 5722 1
= 8868 0
= 612 5181
subst 8870 1 1 989 5674
= 8868 2
refl 8868
law 8873
subst 8872 5722 611 5736 8874
subst 8869 612 612 8871 8875
subst 8869 612 612 5726 8876
spec 505 527 964
subst 8867 8868 612 8877 8878
+ 530 507
= 8880 3965
refl 8880
law 8882
subst 8881 507 306 3342 8883
= 8864 5269
= 8863 501
refl 8863
law 8887
subst 8886 1017 527 1018 8888
refl 8864
law 8890
subst 8885 8863 530 8889 8891
subst 8865 8880 8866 8884 8892
subst 8865 8866 612 8879 8893
+ 563 3766
+ 8863 227
= 8895 8896
+ 5745 3766
+ 8863 11
= 8898 8899
all 8900
spec 5756 1 5757
spec 8901 57 8902
spec 8897 57 8903
subst 8862 8864 612 8894 8904
+ 563 0
= 610 8906
refl 610
law 8908
subst 8907 57 3743 3803 8909
= 610 485
subst 8911 563 563 1106 8909
subst 8860 610 8861 8910 8912
subst 8860 8861 612 8905 8913
mp 613 8859 8914
intro 8915
= 607 0
+ 527 3743
= 8918 0
+ 8302 3498
= 8920 0
= 8920 3510
refl 8920
law 8923
subst 8922 8302 526 8328 8924
subst 8921 8143 608 8147 8925
subst 8921 608 608 8142 8926
+ 527 3766
+ 8302 5
= 8928 8929
spec 8340 1 8341
spec 8930 57 8931
subst 8919 8920 608 8927 8932
subst 2644 57 3743 3803 2646
= 607 485
subst 8935 527 527 1091 2646
subst 8917 607 8918 8934 8936
subst 8917 8918 608 8933 8937
mp 609 8916 8938
intro 8939
= 604 0
+ 567 3743
= 8942 0
+ 8789 3498
= 8944 0
= 0 605
subst 8946 605 605 8854 8854
+ 566 3498
= 8948 3905
refl 8948
law 8950
subst 8949 3498 57 3506 8951
= 8944 3510
refl 8944
law 8954
subst 8953 8789 566 8821 8955
subst 8945 8948 605 8952 8956
subst 8945 605 605 8947 8957
+ 567 3766
+ 8789 5
= 8959 8960
spec 8834 1 8843
spec 8961 57 8962
subst 8943 8944 605 8958 8963
= 604 999
refl 604
law 8966
subst 8965 57 3743 3803 8967
= 604 485
subst 8969 567 567 1121 8967
subst 8941 604 8942 8968 8970
subst 8941 8942 605 8964 8971
mp 606 8940 8972
intro 8973
= 602 0
* 306 1048
+ 8976 1048
= 8977 0
+ 522 509
= 8979 0
= 598 1030
refl 598
law 8982
subst 8981 509 509 1061 8983
= 8979 4251
spec 3 522 964
subst 8591 523 522 8986 1076
refl 8979
law 8988
subst 8985 522 523 8987 8989
subst 8980 598 598 8984 8990
subst 8980 598 600 964 8991
+ 522 1048
= 8993 3688
refl 8993
law 8995
subst 8994 1048 509 1049 8996
= 8977 4488
= 8976 501
refl 8976
law 9000
subst 8999 1048 509 1049 9001
refl 8977
law 9003
subst 8998 8976 522 9002 9004
subst 8978 8993 8979 8997 9005
subst 8978 8979 600 8992 9006
* 509 3521
+ 8976 981
= 9008 9009
spec 3857 57 3858
spec 9010 57 9011
subst 8975 8977 600 9007 9012
subst 1298 596 596 1306 1311
subst 8975 602 600 9013 9014
mp 603 8974 9015
intro 9016
= 598 0
+ 7405 4511
= 9019 0
+ 599 4511
= 9021 3713
refl 9021
law 9023
subst 9022 4511 1 4519 9024
= 9019 4523
refl 9019
law 9027
subst 9026 7405 599 7419 9028
subst 9020 9021 600 9025 9029
subst 9020 600 600 8486 9030
+ 523 3521
+ 7405 5
= 9032 9033
spec 7432 1 7441
spec 9034 1 9035
subst 9018 9019 600 9031 9036
= 598 4251
subst 9038 523 523 1076 8983
subst 9018 598 598 8984 9039
subst 9018 598 600 9037 9040
mp 601 9017 9041
intro 9042
= 595 0
+ 509 3743
= 9045 0
+ 8583 3498
= 9047 0
= 0 596
subst 9049 596 596 1306 1306
+ 508 3498
= 9051 3521
refl 9051
law 9053
subst 9052 3498 57 3506 9054
= 9047 3510
refl 9047
law 9057
subst 9056 8583 508 8617 9058
subst 9048 9051 596 9055 9059
subst 9048 596 596 9050 9060
+ 509 3766
+ 8583 5
= 9062 9063
spec 8630 1 8639
spec 9064 57 9065
subst 9046 9047 596 9061 9066
subst 1300 57 3743 3803 1302
= 595 485
subst 9069 509 509 1061 1302
subst 9044 595 9045 9068 9070
subst 9044 9045 596 9067 9071
mp 597 9043 9072
intro 9073
= 591 0
+ 575 3743
= 9076 0
* 306 984
+ 9078 507
= 9079 0
+ 574 306
= 9081 0
* 306 588
+ 9083 1
= 9084 0
= 0 593
subst 9086 593 593 8705 8705
+ 592 0
= 593 9088
subst 9089 1 1 989 8705
= 9084 2
= 9083 501
refl 9083
law 9093
subst 9092 588 589 964 9094
refl 9084
law 9096
subst 9091 9083 592 9095 9097
subst 9085 593 593 9090 9098
subst 9085 593 593 9087 9099
spec 505 571 964
subst 9082 9084 593 9100 9101
+ 574 507
= 9103 3888
refl 9103
law 9105
subst 9104 507 306 3342 9106
= 9079 5269
= 9078 501
refl 9078
law 9110
subst 9109 984 571 985 9111
refl 9079
law 9113
subst 9108 9078 574 9112 9114
subst 9080 9103 9081 9107 9115
subst 9080 9081 593 9102 9116
+ 575 3766
+ 9078 227
= 9118 9119
+ 3372 3766
+ 9078 11
= 9121 9122
all 9123
+ 3372 491
+ 571 20
* 306 9126
+ 9127 11
= 9125 9128
all 9129
all 9130
spec 499 571 964
spec 9131 1 9132
spec 9124 57 9133
spec 9120 57 9134
subst 9077 9079 593 9117 9135
+ 575 0
= 591 9137
refl 591
law 9139
subst 9138 57 3743 3803 9140
= 591 485
subst 9142 575 575 1151 9140
subst 9075 591 9076 9141 9143
subst 9075 9076 593 9136 9144
mp 594 9074 9145
intro 9146
= 588 0
+ 571 3743
= 9149 0
* 306 997
+ 9151 3498
= 9152 0
= 0 589
subst 9154 589 589 8779 8779
+ 570 3498
= 9156 5880
refl 9156
law 9158
subst 9157 3498 57 3506 9159
= 9152 3510
= 9151 501
refl 9151
law 9163
subst 9162 997 567 998 9164
refl 9152
law 9166
subst 9161 9151 570 9165 9167
subst 9153 9156 589 9160 9168
subst 9153 589 589 9155 9169
+ 571 3766
+ 9151 5
= 9171 9172
+ 8755 3766
+ 9151 11
= 9174 9175
all 9176
spec 8766 1 8767
spec 9177 1 9178
spec 9173 57 9179
subst 9150 9152 589 9170 9180
= 588 986
refl 588
law 9183
subst 9182 57 3743 3803 9184
= 588 485
subst 9186 571 571 1136 9184
subst 9148 588 9149 9185 9187
subst 9148 9149 589 9181 9188
mp 590 9147 9189
intro 9190
= 586 0
+ 584 3743
= 9193 0
+ 9078 3498
= 9195 0
= 9195 3510
refl 9195
law 9198
subst 9197 9078 574 9112 9199
subst 9196 6683 575 6687 9200
subst 9196 575 575 5100 9201
+ 584 3766
+ 9078 5
= 9203 9204
spec 9124 1 9133
spec 9205 57 9206
subst 9194 9195 575 9202 9207
subst 973 57 3743 3803 977
= 586 485
subst 9210 584 584 3882 977
subst 9192 586 9193 9209 9211
subst 9192 9193 575 9208 9212
mp 587 9191 9213
intro 9214
= 583 0
* 306 581
+ 9217 3815
= 9218 0
+ 574 3815
= 9220 3888
refl 9220
law 9222
subst 9221 3815 1 3834 9223
= 9218 3838
= 9217 501
refl 9217
law 9227
subst 9226 581 571 964 9228
refl 9218
law 9230
subst 9225 9217 574 9229 9231
subst 9219 9220 584 9224 9232
subst 9219 584 584 3886 9233
* 509 5880
+ 9217 981
= 9235 9236
spec 3857 567 3858
spec 9237 1 9238
subst 9216 9218 584 9234 9239
subst 982 571 571 1136 1141
subst 9216 583 584 9240 9241
mp 585 9215 9242
intro 9243
= 581 0
* 306 579
+ 9246 3815
= 9247 0
spec 3 570 964
subst 5877 571 570 9249 1136
subst 993 570 571 9250 1136
subst 983 984 984 992 9251
subst 983 984 571 985 9252
+ 570 3815
= 9254 5880
refl 9254
law 9256
subst 9255 3815 1 3834 9257
= 9247 3838
= 9246 501
refl 9246
law 9261
subst 9260 579 567 964 9262
refl 9247
law 9264
subst 9259 9246 570 9263 9265
subst 9248 9254 571 9258 9266
subst 9248 571 571 9253 9267
* 509 3905
+ 9246 981
= 9269 9270
spec 3857 563 3858
spec 9271 1 9272
subst 9245 9247 571 9268 9273
subst 995 567 567 1121 1126
subst 9245 581 571 9274 9275
mp 582 9244 9276
intro 9277
= 579 0
* 306 529
+ 9280 1048
= 9281 0
+ 534 509
= 9283 0
= 577 1176
refl 577
law 9286
subst 9285 509 509 1061 9287
= 9283 4251
refl 9283
law 9290
subst 9289 534 535 3995 9291
subst 9284 577 577 9288 9292
subst 9284 577 567 964 9293
+ 534 1048
= 9295 4000
refl 9295
law 9297
subst 9296 1048 509 1049 9298
= 9281 4488
= 9280 501
refl 9280
law 9302
subst 9301 529 531 964 9303
refl 9281
law 9305
subst 9300 9280 534 9304 9306
subst 9282 9295 9283 9299 9307
subst 9282 9283 567 9294 9308
* 509 3965
+ 9280 981
= 9310 9311
spec 3857 527 3858
spec 9312 57 9313
subst 9279 9281 567 9309 9314
subst 1006 563 563 1106 1111
subst 9279 579 567 9315 9316
mp 580 9278 9317
intro 9318
= 577 0
* 306 562
+ 9321 4511
= 9322 0
= 0 567
subst 9324 567 567 1121 1121
+ 566 4511
= 9326 3905
refl 9326
law 9328
subst 9327 4511 1 4519 9329
= 9322 4523
= 9321 501
refl 9321
law 9333
subst 9332 562 563 964 9334
refl 9322
law 9336
subst 9331 9321 566 9335 9337
subst 9323 9326 567 9330 9338
subst 9323 567 567 9325 9339
+ 535 3521
+ 9321 5
= 9341 9342
+ 534 8
+ 9344 3521
+ 9321 11
= 9345 9346
all 9347
+ 9344 491
+ 531 20
* 306 9350
+ 9351 11
= 9349 9352
all 9353
all 9354
spec 499 531 964
spec 9355 57 9356
spec 9348 1 9357
spec 9343 1 9358
subst 9320 9322 567 9340 9359
= 577 4251
subst 9361 535 535 3994 9287
subst 9320 577 577 9288 9362
subst 9320 577 567 9360 9363
mp 578 9319 9364
intro 9365
= 573 0
* 306 569
+ 9368 3498
= 9369 0
= 9369 3510
= 9368 501
refl 9368
law 9373
subst 9372 569 571 964 9374
refl 9369
law 9376
subst 9371 9368 574 9375 9377
subst 9370 6683 575 6687 9378
subst 9370 575 575 5100 9379
+ 509 3504
+ 9368 5
= 9381 9382
+ 8626 3504
+ 9368 11
= 9384 9385
all 9386
spec 8637 549 8638
spec 9387 1 9388
spec 9383 57 9389
subst 9367 9369 575 9380 9390
subst 1156 560 560 1238 1243
= 573 1245
subst 9393 509 509 1061 1243
subst 9367 573 573 9392 9394
subst 9367 573 575 9391 9395
mp 576 9366 9396
intro 9397
= 569 0
+ 3743 549
= 9400 0
+ 1 538
* 306 9402
+ 9403 507
= 9404 0
= 9404 5269
= 9403 501
spec 6 538 964
refl 9403
law 9409
subst 9407 9402 538 9408 9410
refl 9404
law 9412
subst 9406 9403 543 9411 9413
subst 9405 6092 6073 6096 9414
subst 9405 6073 571 6091 9415
+ 3743 3570
+ 9403 227
= 9417 9418
+ 3742 8
+ 9420 3570
+ 9403 11
= 9421 9422
all 9423
+ 9420 491
+ 1 20
* 306 9426
+ 9427 11
= 9425 9428
all 9429
all 9430
spec 499 1 964
spec 9431 538 9432
spec 9424 57 9433
spec 9419 57 9434
subst 9401 9404 571 9416 9435
+ 3743 0
= 9400 9437
refl 9400
law 9439
subst 9438 549 549 1223 9440
+ 0 549
= 569 9442
refl 569
law 9444
subst 9443 57 3743 3803 9445
subst 9399 9400 9400 9441 9446
subst 9399 9400 571 9436 9447
mp 572 9398 9448
intro 9449
= 565 0
+ 538 3743
= 9452 0
* 306 1185
+ 9454 507
= 9455 0
+ 534 306
= 9457 0
+ 9321 1
= 9459 0
= 567 3905
subst 9461 1 1 989 1121
= 9459 2
refl 9459
law 9464
subst 9463 9321 566 9335 9465
subst 9460 567 567 9462 9466
subst 9460 567 567 9325 9467
spec 505 531 964
subst 9458 9459 567 9468 9469
+ 534 507
= 9471 4000
refl 9471
law 9473
subst 9472 507 306 3342 9474
= 9455 5269
= 9454 501
refl 9454
law 9478
subst 9477 1185 531 1186 9479
refl 9455
law 9481
subst 9476 9454 534 9480 9482
subst 9456 9471 9457 9475 9483
subst 9456 9457 567 9470 9484
+ 538 3766
+ 9454 227
= 9486 9487
+ 9344 3766
+ 9454 11
= 9489 9490
all 9491
spec 9355 1 9356
spec 9492 57 9493
spec 9488 57 9494
subst 9453 9455 567 9485 9495
+ 538 0
= 565 9497
refl 565
law 9499
subst 9498 57 3743 3803 9500
= 565 485
subst 9502 538 538 1208 9500
subst 9451 565 9452 9501 9503
subst 9451 9452 567 9496 9504
mp 568 9450 9505
intro 9506
= 562 0
+ 531 3743
= 9509 0
+ 8863 3498
= 9511 0
= 0 563
subst 9513 563 563 1106 1106
+ 530 3498
= 9515 3965
refl 9515
law 9517
subst 9516 3498 57 3506 9518
= 9511 3510
refl 9511
law 9521
subst 9520 8863 530 8889 9522
subst 9512 9515 563 9519 9523
subst 9512 563 563 9514 9524
+ 531 3766
+ 8863 5
= 9526 9527
spec 8901 1 8902
spec 9528 57 9529
subst 9510 9511 563 9525 9530
subst 1009 57 3743 3803 1011
= 562 485
subst 9533 531 531 1193 1011
subst 9508 562 9509 9532 9534
subst 9508 9509 563 9531 9535
mp 564 9507 9536
intro 9537
= 559 0
+ 555 3743
= 9540 0
+ 549 1
* 306 9542
+ 9543 3498
= 9544 0
= 9544 3510
= 9543 501
spec 3 549 964
refl 9543
law 9549
subst 9547 9542 549 9548 9550
refl 9544
law 9552
subst 9546 9543 554 9551 9553
subst 9545 3503 560 3509 9554
subst 9545 560 560 3502 9555
+ 555 3766
+ 9543 5
= 9557 9558
+ 6039 3766
+ 9543 11
= 9560 9561
all 9562
spec 6050 1 6051
spec 9563 1 9564
spec 9559 57 9565
subst 9541 9544 560 9556 9566
subst 1159 57 3743 3803 1161
= 559 485
refl 555
law 9570
subst 9569 555 555 9571 1161
subst 9539 559 9540 9568 9572
subst 9539 9540 560 9567 9573
mp 561 9538 9574
intro 9575
= 557 0
* 306 546
+ 9578 1048
= 9579 0
+ 551 509
= 9581 0
= 553 1872
refl 553
law 9584
subst 9583 509 509 1061 9585
= 9581 4251
refl 9581
law 9588
subst 9587 551 552 3454 9589
subst 9582 553 553 9586 9590
subst 9582 553 555 964 9591
+ 551 1048
= 9593 3461
refl 9593
law 9595
subst 9594 1048 509 1049 9596
= 9579 4488
= 9578 501
refl 9578
law 9600
subst 9599 546 544 964 9601
refl 9579
law 9603
subst 9598 9578 551 9602 9604
subst 9580 9593 9581 9597 9605
subst 9580 9581 555 9592 9606
* 509 3570
+ 9578 981
= 9608 9609
spec 3857 538 3858
spec 9610 57 9611
subst 9577 9579 555 9607 9612
subst 1165 549 549 1223 1228
subst 9577 557 555 9613 9614
mp 558 9576 9615
intro 9616
= 553 0
+ 3497 4511
= 9619 0
= 0 555
subst 9621 555 555 9571 9571
+ 554 4511
= 9623 3504
refl 9623
law 9625
subst 9624 4511 1 4519 9626
= 9619 4523
refl 9619
law 9629
subst 9628 3497 554 3515 9630
subst 9620 9623 555 9627 9631
subst 9620 555 555 9622 9632
spec 3524 1 3539
subst 9618 9619 555 9633 9634
= 553 4251
subst 9636 552 552 3453 9585
subst 9618 553 553 9586 9637
subst 9618 553 555 9635 9638
mp 556 9617 9639
intro 9640
= 548 0
+ 544 3743
= 9643 0
+ 6070 3498
= 9645 0
+ 543 3498
= 9647 3570
refl 9647
law 9649
subst 9648 3498 57 3506 9650
= 9645 3510
refl 9645
law 9653
subst 9652 6070 543 6102 9654
subst 9646 9647 549 9651 9655
subst 9646 549 549 4209 9656
+ 544 3766
+ 6070 5
= 9658 9659
spec 6115 1 6124
spec 9660 57 9661
subst 9644 9645 549 9657 9662
subst 1168 57 3743 3803 1170
= 548 485
subst 9665 544 544 3564 1170
subst 9642 548 9643 9664 9666
subst 9642 9643 549 9663 9667
mp 550 9641 9668
intro 9669
= 546 0
* 306 533
+ 9672 1048
= 9673 0
+ 540 509
= 9675 0
= 542 3930
refl 542
law 9678
subst 9677 509 509 1061 9679
= 9675 4251
refl 9675
law 9682
subst 9681 540 541 3941 9683
subst 9676 542 542 9680 9684
subst 9676 542 544 964 9685
+ 540 1048
= 9687 3948
refl 9687
law 9689
subst 9688 1048 509 1049 9690
= 9673 4488
= 9672 501
refl 9672
law 9694
subst 9693 533 535 964 9695
refl 9673
law 9697
subst 9692 9672 540 9696 9698
subst 9674 9687 9675 9691 9699
subst 9674 9675 544 9686 9700
* 509 4000
+ 9672 981
= 9702 9703
spec 3857 531 3858
spec 9704 57 9705
subst 9671 9673 544 9701 9706
subst 1174 538 538 1208 1213
subst 9671 546 544 9707 9708
mp 547 9670 9709
intro 9710
= 542 0
+ 4205 4511
= 9713 0
= 9713 4523
refl 9713
law 9716
subst 9715 4205 543 4220 9717
subst 9714 4662 544 4666 9718
subst 9714 544 544 4661 9719
+ 541 3521
+ 4205 5
= 9721 9722
spec 4233 1 4242
spec 9723 1 9724
subst 9712 9713 544 9720 9725
= 542 4251
subst 9727 541 541 3940 9679
subst 9712 542 542 9680 9728
subst 9712 542 544 9726 9729
mp 545 9711 9730
intro 9731
= 537 0
+ 535 3743
= 9734 0
+ 9454 3498
= 9736 0
= 9736 3510
refl 9736
law 9739
subst 9738 9454 534 9480 9740
subst 9737 4709 538 4713 9741
subst 9737 538 538 4708 9742
+ 535 3766
+ 9454 5
= 9744 9745
spec 9492 1 9493
spec 9746 57 9747
subst 9735 9736 538 9743 9748
subst 1177 57 3743 3803 1179
= 537 485
subst 9751 535 535 3994 1179
subst 9733 537 9734 9750 9752
subst 9733 9734 538 9749 9753
mp 539 9732 9754
intro 9755
= 533 0
+ 9280 3815
= 9758 0
+ 534 3815
= 9760 4000
refl 9760
law 9762
subst 9761 3815 1 3834 9763
= 9758 3838
refl 9758
law 9766
subst 9765 9280 534 9304 9767
subst 9759 9760 535 9764 9768
subst 9759 535 535 3998 9769
spec 9312 1 9313
subst 9757 9758 535 9770 9771
subst 1183 531 531 1193 1198
subst 9757 533 535 9772 9773
mp 536 9756 9774
intro 9775
= 529 0
+ 5681 3815
= 9778 0
+ 530 3815
= 9780 3965
refl 9780
law 9782
subst 9781 3815 1 3834 9783
= 9778 3838
refl 9778
law 9786
subst 9785 5681 530 5705 9787
subst 9779 9780 531 9784 9788
subst 9779 531 531 4038 9789
spec 5713 1 5714
subst 9777 9778 531 9790 9791
subst 1015 527 527 1091 1096
subst 9777 529 531 9792 9793
mp 532 9776 9794
intro 9795
= 525 0
+ 5010 3815
= 9798 0
+ 526 3815
= 9800 4015
refl 9800
law 9802
subst 9801 3815 1 3834 9803
= 9798 3838
refl 9798
law 9806
subst 9805 5010 526 5034 9807
subst 9799 9800 527 9804 9808
subst 9799 527 527 4076 9809
spec 5042 1 5043
subst 9797 9798 527 9810 9811
subst 1026 523 523 1076 1081
subst 9797 525 527 9812 9813
mp 528 9796 9814
intro 9815
= 521 0
+ 8976 3815
= 9818 0
subst 1035 522 523 8987 1076
subst 1027 1028 1028 1034 9820
subst 1027 1028 523 1029 9821
+ 522 3815
= 9823 3688
refl 9823
law 9825
subst 9824 3815 1 3834 9826
= 9818 3838
refl 9818
law 9829
subst 9828 8976 522 9002 9830
subst 9819 9823 523 9827 9831
subst 9819 523 523 9822 9832
spec 9010 1 9011
subst 9817 9818 523 9833 9834
subst 1037 509 509 1061 1066
subst 9817 521 523 9835 9836
mp 524 9816 9837
intro 9838
+ 490 8
* 117 9840
= 9841 0
* 0 20
* 8 20
+ 9844 9844
+ 9843 9845
* 117 20
* 306 9847
+ 9848 153
= 0 9849
= 9849 0
+ 9845 9843
* 20 117
+ 9853 9853
* 8 117
+ 9854 9855
= 9856 0
+ 9843 9844
+ 9844 9858
+ 9855 0
+ 9853 9860
+ 9853 0
+ 9855 9862
= 9861 9863
* 117 132
+ 9865 11
+ 9865 0
+ 8 9867
= 9866 9868
all 9869
spec 37 9844 964
spec 9870 9843 9871
spec 9864 9844 9872
+ 9844 9843
+ 9844 9874
+ 9853 9855
+ 9853 9876
= 9877 9862
+ 0 9853
= 9862 9879
spec 18 9844 964
spec 9880 9843 9881
refl 9875
law 9883
subst 9878 9874 9858 9882 9884
+ 9854 0
+ 9853 9862
= 9886 9887
+ 9865 8
+ 9889 0
= 9890 9866
all 9891
spec 26 9844 964
spec 9892 9844 9893
spec 9888 9843 9894
subst 9857 9875 9859 9885 9895
subst 9857 9859 9846 9873 9896
+ 9845 76
+ 9854 153
= 9899 9886
* 0 117
= 687 9901
spec 72 20 964
spec 9902 0 9903
refl 9898
law 9905
subst 9900 76 9843 9904 9906
+ 0 153
= 9849 9908
= 9848 0
* 507 9844
* 507 9853
= 9912 0
* 57 9844
+ 9914 9914
* 57 9853
+ 9916 9916
= 9917 0
+ 9844 9914
+ 9853 9916
= 9920 9862
spec 62 9844 964
refl 9919
law 9923
subst 9921 9914 9844 9922 9924
+ 0 9916
= 9917 9926
refl 9915
law 9928
subst 9927 9914 9844 9922 9929
subst 9918 9919 9845 9925 9930
* 507 0
+ 61 61
= 9932 9933
* 1458 0
+ 61 65
= 9935 9936
all 9937
spec 86 57 964
spec 9938 57 9939
spec 9934 9844 9940
subst 9913 9915 9845 9931 9941
* 507 75
* 507 9847
= 9944 9932
spec 9902 8 9903
refl 9943
law 9947
subst 9945 75 9844 9946 9948
* 0 9847
= 9848 9950
refl 515
law 9952
subst 9951 306 507 1715 9953
subst 9910 9943 9911 9949 9954
subst 9910 9911 9845 9942 9955
refl 516
law 9957
subst 9909 515 9845 9956 9958
subst 9851 9898 9852 9907 9959
subst 9851 9852 9846 9897 9960
subst 9850 516 9846 9961 9958
+ 8 8
+ 0 9963
* 20 9964
+ 20 20
+ 8 9966
* 117 9967
= 9968 0
* 20 9963
+ 76 9970
* 117 9966
+ 153 9972
= 9973 0
+ 9843 9970
+ 9855 9972
= 9976 9860
= 9972 0
+ 75 75
+ 9847 9847
= 9980 0
+ 9844 75
+ 9853 9847
= 9983 9862
refl 9982
law 9985
subst 9984 75 9844 9946 9986
+ 0 9847
= 9980 9988
refl 9979
law 9990
subst 9989 75 9844 9946 9991
subst 9981 9982 9845 9987 9992
* 117 28
+ 9847 687
= 9994 9995
* 132 11
+ 7728 7476
= 9997 9998
all 9999
spec 80 20 964
spec 10000 8 10001
spec 9996 8 10002
subst 9978 9979 9845 9993 10003
refl 9975
law 10005
subst 9977 9970 9845 10004 10006
+ 0 9972
= 9973 10008
refl 9971
law 10010
subst 10009 76 9843 9904 10011
subst 9974 9975 9846 10007 10012
* 117 11
+ 153 687
= 10014 10015
spec 10000 0 10001
spec 10016 9963 10017
subst 9969 9971 9846 10013 10018
= 9841 687
= 9840 0
+ 9963 0
+ 9966 8
= 10023 0
+ 8 16
+ 117 11
+ 8 118
= 10026 10027
all 10028
spec 37 8 964
spec 10029 0 10030
spec 35 8 10031
+ 8 11
+ 20 21
= 10034 28
= 28 45
spec 18 8 964
spec 10036 0 10037
refl 10033
law 10039
subst 10035 11 16 10038 10040
+ 9966 0
+ 20 28
= 10042 10043
= 164 10026
all 10045
spec 26 8 964
spec 10046 8 10047
spec 10044 0 10048
subst 10024 10033 10025 10041 10049
subst 10024 10025 9964 10032 10050
= 9840 16
= 490 0
* 507 8
* 507 20
= 10055 0
* 57 8
+ 10057 10057
* 57 20
+ 10059 10059
= 10060 0
+ 8 10057
+ 20 10059
= 10063 28
spec 62 8 964
refl 10062
law 10066
subst 10064 10057 8 10065 10067
+ 0 10059
= 10060 10069
refl 10058
law 10071
subst 10070 10057 8 10065 10072
subst 10061 10062 9963 10068 10073
spec 9934 8 9940
subst 10056 10058 9963 10074 10075
= 490 9843
refl 512
law 10078
subst 10077 306 507 1715 10079
subst 10053 10054 9963 10076 10080
refl 513
law 10082
subst 10052 512 9963 10081 10083
subst 10021 10022 9964 10051 10084
refl 514
law 10086
subst 10020 513 9964 10085 10087
subst 9842 9965 9846 10019 10088
subst 9842 9846 516 9962 10089
gen 10090
gen 10091
gen 10092
mp 520 9839 10093
intro 10094
= 306 0
spec 486 57 964
subst 10096 507 509 964 10097
= 306 198
subst 10099 57 57 975 3341
subst 10096 306 509 10098 10100
mp 511 10095 10101
intro 10102
+ 3743 3743
= 10104 0
* 306 4511
+ 10106 507
= 10107 0
+ 3742 306
= 10109 0
* 306 3498
+ 10111 1
= 10112 0
= 0 509
subst 10114 509 509 1061 1061
= 509 3521
subst 10116 1 1 989 1061
= 10112 2
= 10111 501
refl 10111
law 10120
subst 10119 3498 57 3506 10121
refl 10112
law 10123
subst 10118 10111 508 10122 10124
subst 10113 509 509 10117 10125
subst 10113 509 509 10115 10126
spec 505 1 964
subst 10110 10112 509 10127 10128
+ 3742 507
= 10130 3766
refl 10130
law 10132
subst 10131 507 306 3342 10133
= 10107 5269
= 10106 501
spec 6 1 964
refl 10106
law 10138
subst 10136 4511 1 10137 10139
refl 10107
law 10141
subst 10135 10106 3742 10140 10142
subst 10108 10130 10109 10134 10143
subst 10108 10109 509 10129 10144
+ 3743 3766
+ 10106 227
= 10146 10147
+ 9420 3766
+ 10106 11
= 10149 10150
all 10151
spec 9431 1 9432
spec 10152 57 10153
spec 10148 57 10154
subst 10105 10107 509 10145 10155
+ 3743 57
= 10157 9437
refl 10157
law 10159
subst 10158 57 3743 3803 10160
= 507 485
subst 10162 57 3743 3803 1714
subst 1701 10157 10104 10161 10163
subst 1701 10104 509 10156 10164
mp 510 10103 10165
intro 10166
+ 512 306
= 10168 0
+ 0 0
+ 57 10170
+ 57 10171
+ 8 57
* 306 10173
+ 10174 1
= 0 10175
= 10175 0
+ 10172 1
add0 10172
law 10179
= 10175 2
= 10174 0
* 507 227
* 507 1458
= 10184 0
+ 227 227
+ 1458 1458
= 10187 0
+ 0 227
+ 57 10189
+ 8 1458
+ 57 10191
= 10192 227
+ 8 227
= 10194 1460
spec 37 0 964
spec 36 57 10196
spec 10195 0 10197
refl 10190
law 10199
subst 10193 10189 10171 10198 10200
spec 1462 0 1463
spec 1461 227 10202
subst 10188 10190 10172 10201 10203
* 57 227
+ 10205 10205
* 57 1458
+ 10207 10207
= 10208 0
+ 227 10205
+ 1458 10207
= 10211 1459
= 10207 0
+ 228 61
+ 228 10057
= 10215 0
+ 57 61
+ 57 10057
= 10218 227
spec 62 0 964
refl 10217
law 10221
subst 10219 61 0 10220 10222
+ 0 10057
= 10215 10224
spec 62 57 964
refl 10214
law 10227
subst 10225 228 57 10226 10228
subst 10216 10217 227 10223 10229
= 10205 10214
* 57 11
+ 10057 61
= 10232 10233
all 10234
spec 80 57 964
spec 10235 57 10236
spec 10231 0 10237
subst 10213 10214 227 10230 10238
refl 10210
law 10240
subst 10212 10205 227 10239 10241
+ 0 10207
= 10208 10243
refl 10206
law 10245
subst 10244 10205 227 10239 10246
subst 10209 10210 10186 10242 10247
spec 9934 227 9940
subst 10185 10206 10186 10248 10249
subst 10185 10186 10172 10204 10250
* 507 485
* 507 10173
= 10253 9932
spec 18 0 964
spec 17 57 10255
refl 10252
law 10257
subst 10254 485 227 10256 10258
* 0 10173
= 10174 10260
refl 503
law 10262
subst 10261 306 507 1715 10263
subst 10182 10252 10183 10259 10264
subst 10182 10183 10172 10251 10265
refl 504
law 10267
subst 10181 503 10172 10266 10268
subst 10177 10178 10172 10180 10269
subst 10176 504 10172 10270 10268
+ 10170 507
+ 9963 507
= 10273 0
+ 0 1456
+ 57 1458
+ 8 10276
= 10277 0
spec 10195 227 10197
subst 10278 10190 10172 10201 10279
+ 0 5269
+ 8 507
+ 8 10282
= 10283 11
= 10282 0
+ 57 485
+ 57 10173
= 10287 227
refl 10286
law 10289
subst 10288 485 227 10256 10290
spec 10195 57 10197
subst 10285 10286 1456 10291 10292
refl 10281
law 10294
subst 10284 5269 1456 10293 10295
= 10022 10033
spec 26 0 964
spec 25 0 10298
spec 10297 507 10299
subst 10274 10281 10275 10296 10300
subst 10274 10275 10172 10280 10301
+ 10170 306
+ 9963 306
= 10304 10022
refl 10303
law 10306
subst 10305 306 507 1715 10307
= 10168 2041
= 512 0
= 10054 0
= 10058 0
+ 0 61
= 10062 11
refl 10313
law 10315
subst 10314 61 0 10220 10316
= 10058 10224
refl 9933
law 10319
subst 10318 61 0 10220 10320
subst 10312 10313 10170 10317 10321
spec 9934 0 9940
subst 10311 9933 10170 10322 10323
= 512 70
refl 501
law 10326
subst 10325 306 507 1715 10327
subst 10310 9932 10170 10324 10328
refl 502
law 10330
subst 10309 501 10170 10329 10331
subst 10169 10303 10272 10308 10332
subst 10169 10272 10172 10302 10333
subst 10169 10172 504 10271 10334
gen 10335
mp 506 10167 10336
intro 10337
* 306 132
+ 10339 20
+ 10340 489
= 10341 0
+ 117 117
+ 20 10343
+ 20 10344
+ 8 10345
+ 0 10346
* 306 7490
+ 10348 21
= 0 10349
= 10349 0
+ 10345 16
+ 132 132
+ 117 10353
+ 117 10354
+ 8 20
+ 10355 10356
= 10357 0
+ 8 10344
+ 0 10359
+ 20 10360
+ 20 10354
+ 8 10362
+ 117 10363
= 10364 0
+ 20 10359
+ 0 10366
+ 117 10362
+ 8 10368
= 10369 11
+ 117 28
+ 20 118
= 10371 10372
+ 132 11
+ 8 133
= 10374 10375
all 10376
spec 37 20 964
spec 10377 8 10378
spec 10373 10344 10379
refl 10367
law 10381
subst 10370 10366 10346 10380 10382
spec 10377 0 10378
spec 10028 10359 10384
subst 10365 10367 10347 10383 10385
+ 10344 16
+ 20 10387
+ 10354 10356
+ 117 10389
= 10390 118
= 10389 0
+ 8 10343
+ 0 10393
+ 20 10394
+ 20 10353
+ 8 10396
+ 117 10397
= 10398 0
+ 20 10393
+ 0 10400
+ 117 10396
+ 8 10402
= 10403 11
spec 10373 10343 10379
refl 10401
law 10406
subst 10404 10400 10359 10405 10407
spec 10028 10393 10384
subst 10399 10401 10360 10408 10409
+ 10343 16
+ 20 10411
+ 10353 10356
+ 117 10413
= 10414 118
= 10413 0
+ 8 117
+ 0 10417
+ 117 10418
+ 20 132
+ 8 10420
+ 132 10421
= 10422 0
+ 117 10417
+ 0 10424
+ 132 10420
+ 8 10426
= 10427 11
+ 132 28
+ 20 133
= 10429 10430
+ 7484 11
+ 8 7540
= 10432 10433
all 10434
spec 37 117 964
spec 10435 8 10436
spec 10431 117 10437
refl 10425
law 10439
subst 10428 10424 10393 10438 10440
spec 10435 0 10436
spec 10376 10417 10442
subst 10423 10425 10394 10441 10443
+ 117 16
+ 117 10445
+ 132 10356
+ 132 10447
= 10448 133
= 10447 0
+ 0 140
+ 8 138
= 10452 11
spec 7601 8 7602
refl 10451
law 10455
subst 10453 140 10417 10454 10456
spec 10376 8 10442
subst 10450 10451 10418 10457 10458
refl 10446
law 10460
subst 10449 10445 10418 10459 10461
+ 10353 0
+ 132 133
= 10463 10464
= 7535 10432
all 10466
spec 26 117 964
spec 10467 117 10468
spec 10465 16 10469
subst 10416 10446 10419 10462 10470
subst 10416 10419 10394 10444 10471
refl 10412
law 10473
subst 10415 10411 10394 10472 10474
+ 10354 0
+ 117 10463
= 10476 10477
= 7523 10374
all 10479
spec 26 20 964
spec 10480 10343 10481
spec 10478 16 10482
subst 10392 10412 10395 10475 10483
subst 10392 10395 10360 10410 10484
refl 10388
law 10486
subst 10391 10387 10360 10485 10487
+ 10355 0
+ 117 10476
= 10489 10490
spec 10480 10344 10481
spec 10491 16 10492
subst 10358 10388 10361 10488 10493
subst 10358 10361 10347 10386 10494
+ 10345 11
+ 10355 21
= 10497 10489
refl 10496
law 10499
subst 10498 11 16 10038 10500
+ 0 21
= 10349 10502
= 10348 0
* 507 7590
* 507 7515
= 10506 0
+ 7590 7590
+ 7515 7515
= 10509 0
+ 117 7590
+ 20 10511
+ 132 7515
+ 117 10513
= 10514 118
+ 132 118
+ 117 133
= 10516 10517
spec 10435 20 10436
spec 10518 117 10519
refl 10512
law 10521
subst 10515 10511 10344 10520 10522
= 7516 10517
spec 10480 117 10481
spec 10524 7590 10525
subst 10510 10512 10345 10523 10526
* 57 7590
+ 10528 10528
* 57 7515
+ 10530 10530
= 10531 0
+ 7590 10528
+ 7515 10530
= 10534 7516
= 10530 0
* 57 117
+ 10059 10537
* 57 132
+ 10537 10539
= 10540 0
+ 20 10537
+ 117 10539
= 10543 118
spec 62 117 964
refl 10542
law 10546
subst 10544 10537 117 10545 10547
+ 0 10539
= 10540 10549
spec 62 20 964
refl 10538
law 10552
subst 10550 10059 20 10551 10553
subst 10541 10542 7590 10548 10554
* 57 118
+ 10537 61
= 10556 10557
spec 10235 20 10236
spec 10558 117 10559
subst 10536 10538 7590 10555 10560
refl 10533
law 10562
subst 10535 10528 7590 10561 10563
+ 0 10530
= 10531 10565
refl 10529
law 10567
subst 10566 10528 7590 10561 10568
subst 10532 10533 10508 10564 10569
spec 9934 7590 9940
subst 10507 10529 10508 10570 10571
subst 10507 10508 10345 10527 10572
* 507 493
* 507 7490
= 10575 9932
refl 10574
law 10577
subst 10576 493 7590 7603 10578
* 0 7490
= 10348 10580
refl 494
law 10582
subst 10581 306 507 1715 10583
subst 10504 10574 10505 10579 10584
subst 10504 10505 10345 10573 10585
refl 495
law 10587
subst 10503 494 10345 10586 10588
subst 10351 10496 10352 10501 10589
subst 10351 10352 10347 10495 10590
subst 10350 495 10347 10591 10588
+ 0 9966
+ 10393 10593
+ 10396 10393
= 10595 0
+ 0 10345
+ 8 10597
spec 35 10345 10031
+ 10343 10593
+ 8 10600
+ 10353 10393
+ 20 10602
= 10603 28
= 10602 0
+ 20 7590
+ 0 10606
+ 117 10607
+ 117 7515
+ 8 10609
+ 132 10610
= 10611 0
+ 117 10606
+ 0 10613
+ 132 10609
+ 8 10615
= 10616 11
= 10615 0
spec 10518 7590 10519
subst 10618 10512 10345 10523 10619
refl 10614
law 10621
subst 10617 10613 10345 10620 10622
spec 10376 10606 10442
subst 10612 10614 10597 10623 10624
+ 117 10593
+ 117 10626
+ 132 10393
+ 132 10628
= 10629 133
= 10628 0
+ 117 9966
+ 0 10632
+ 132 10343
+ 8 10634
= 10635 11
= 10634 0
+ 20 493
+ 117 7490
= 10639 118
refl 10638
law 10641
subst 10640 493 7590 7603 10642
spec 10518 20 10519
subst 10637 10638 10606 10643 10644
refl 10633
law 10646
subst 10636 10632 10606 10645 10647
spec 10376 9966 10442
subst 10631 10633 10607 10648 10649
refl 10627
law 10651
subst 10630 10626 10607 10650 10652
spec 10465 10593 10469
subst 10605 10627 10608 10653 10654
subst 10605 10608 10597 10625 10655
refl 10601
law 10657
subst 10604 10600 10597 10656 10658
+ 10396 0
+ 20 10463
= 10660 10661
spec 10046 10343 10047
spec 10662 10593 10663
subst 10596 10601 10598 10659 10664
subst 10596 10598 10347 10599 10665
+ 10393 491
+ 10396 489
= 10668 10660
= 489 0
+ 10343 8
= 10671 0
+ 20 45
spec 10028 20 10384
+ 117 140
= 10675 118
+ 0 117
= 118 10677
spec 18 20 964
spec 10678 0 10679
refl 10043
law 10681
subst 10676 28 45 10680 10682
+ 10343 0
+ 117 118
= 10684 10685
spec 10480 20 10481
spec 10686 0 10687
subst 10672 10043 10673 10683 10688
subst 10672 10673 10593 10674 10689
= 489 16
= 488 0
* 507 117
= 10693 0
+ 10537 10537
= 10695 0
+ 117 10537
= 10697 118
refl 10063
law 10699
subst 10698 10059 20 10551 10700
+ 0 10537
= 10695 10702
refl 10060
law 10704
subst 10703 10059 20 10551 10705
subst 10696 10063 9966 10701 10706
spec 9934 20 9940
subst 10694 10060 9966 10707 10708
= 488 9901
refl 490
law 10711
subst 10710 306 507 1715 10712
subst 10692 10055 9966 10709 10713
refl 491
law 10715
subst 10691 490 9966 10714 10716
subst 10670 10042 10593 10690 10717
refl 10667
law 10719
subst 10669 491 10593 10718 10720
+ 0 489
= 10341 10722
= 10340 0
+ 10353 20
= 10725 0
+ 132 138
= 10727 133
refl 10675
law 10729
subst 10728 140 10417 10454 10730
spec 10465 8 10469
subst 10726 10675 10424 10731 10732
subst 10726 10424 10393 10438 10733
= 10340 45
= 10339 0
* 507 132
= 10737 0
+ 10539 10539
= 10739 0
+ 132 10539
= 10741 133
refl 10697
law 10743
subst 10742 10537 117 10545 10744
= 10739 10549
refl 10695
law 10747
subst 10746 10537 117 10545 10748
subst 10740 10697 10343 10745 10749
spec 9934 117 9940
subst 10738 10695 10343 10750 10751
* 0 132
= 10339 10753
refl 488
law 10755
subst 10754 306 507 1715 10756
subst 10736 10693 10343 10752 10757
refl 489
law 10759
subst 10735 488 10343 10758 10760
subst 10724 10671 10393 10734 10761
refl 492
law 10763
subst 10723 489 10393 10762 10764
subst 10342 10667 10594 10721 10765
subst 10342 10594 10347 10666 10766
subst 10342 10347 495 10592 10767
gen 10768
gen 10769
gen 10770
gen 10771
mp 500 10338 10772
intro 10773
= 9 0
= 0 10173
refl 485
law 10777
subst 10776 485 227 10256 10778
= 10173 0
s 2
+ 8 1
s 10782
= 10783 198
add0 0
law 10785
refl 10781
law 10787
subst 10784 2 0 10786 10788
addS 0 1
law 10790
subst 10780 10781 198 10789 10791
subst 10776 485 198 10792 10778
subst 10775 485 227 10256 10793
subst 10775 227 485 10779 10794
gen 10795
mp 487 10774 10796
intro 10797
= 256 132
imp 10799 89
all 10800
imp 10801 89
= 341 250
imp 10803 89
all 10804
imp 10805 89
imp 10806 89
imp 10802 10807
imp 10808 89
imp 10809 113
all 10810
imp 10811 469
imp 311 10812
all 10813
imp 10814 89
imp 334 10815
imp 10816 89
imp 479 10817
imp 10817 479
imp 10819 89
imp 10818 10820
spec 463 8 964
mp 10819 964 964
intro 10823
intro 10824
mp 10821 10822 10825
intro 10826
dne 10827
mp 334 964 964
= 65 132
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
imp 7789 10834
imp 311 10835
spec 10836 0 964
mp 311 10837 964
= 438 8
imp 10839 89
all 10840
imp 10841 89
imp 10842 89
imp 10843 7789
spec 245 8 964
spec 10844 0 10845
imp 10809 89
all 10847
spec 298 20 964
= 341 132
imp 10850 89
all 10851
imp 10852 89
spec 186 117 964
* 276 276
+ 10855 0
= 10856 132
imp 10857 89
all 10858
imp 10859 89
= 341 10855
imp 10861 89
all 10862
imp 10863 89
s 7484
+ 10865 0
* 340 340
= 10866 10867
imp 10868 89
all 10869
imp 10870 89
+ 10867 0
= 10872 8
imp 10873 89
all 10874
imp 10875 89
= 10866 8
imp 10877 89
all 10878
imp 10879 89
imp 10876 10880
imp 10871 10881
s 7497
+ 10883 0
= 10884 20
imp 10885 89
all 10886
imp 10887 89
= 10884 8
imp 10889 89
all 10890
imp 10891 89
imp 113 10892
imp 10888 10893
all 10894
* 173 173
spec 130 276 964
spec 10895 10896 10897
spec 10882 117 10898
mp 10864 10899 964
= 10856 247
imp 10901 89
all 10902
imp 10903 89
= 10872 428
imp 10905 89
all 10906
imp 10907 89
= 429 8
imp 10909 89
all 10910
imp 10911 89
imp 10912 10876
imp 10908 10913
* 10865 10865
+ 10915 0
= 10916 20
imp 10917 89
all 10918
imp 10919 89
= 10916 8
imp 10921 89
all 10922
imp 10923 89
imp 113 10924
imp 10920 10925
all 10926
* 0 0
spec 130 10896 964
spec 10927 10928 10929
spec 10914 117 10930
= 341 20
imp 10932 89
all 10933
imp 10934 89
= 341 8
imp 10936 89
all 10937
imp 10938 89
= 10872 75
imp 10940 89
all 10941
imp 10942 89
imp 10939 10943
imp 10935 10944
= 10866 117
imp 10946 89
all 10947
imp 10948 89
* 10865 20
+ 10950 0
= 10951 153
imp 10952 89
all 10953
imp 10954 89
imp 113 10955
imp 10949 10956
all 10957
= 10884 117
imp 10959 89
all 10960
imp 10961 89
* 10883 20
+ 10963 0
= 10964 153
imp 10965 89
all 10966
imp 10967 89
imp 113 10968
imp 10962 10969
all 10970
all 10971
spec 162 173 964
spec 10972 0 10973
spec 10958 173 10974
spec 10945 0 10975
= 438 20
imp 10977 89
all 10978
imp 10979 89
imp 126 10939
imp 345 10981
= 10866 20
imp 10983 89
all 10984
imp 10985 89
imp 113 10880
imp 10986 10987
all 10988
spec 130 173 964
spec 10989 8 10990
spec 10982 0 10991
mp 10980 10992 964
= 256 7484
imp 10994 89
all 10995
imp 10996 89
= 10866 250
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 10997 11002
imp 11003 89
imp 11004 126
spec 11005 0 964
mp 10809 11006 964
mp 113 10993 11007
mp 10842 10976 11008
mp 10842 11009 11008
mp 10904 10931 11010
mp 10802 964 964
intro 11012
intro 11013
mp 10808 964 11014
intro 11015
dne 11016
mp 10802 11011 11017
mp 10860 10900 11018
mp 10853 10854 11019
mp 89 964 11020
intro 11021
gen 11022
mp 10848 10849 11023
intro 11024
dne 11025
intro 11026
mp 243 10846 11027
mp 209 10838 11028
mp 468 11029 964
intro 11030
intro 11031
intro 11032
gen 11033
mp 10814 10829 11034
intro 11035
mp 10817 10828 11036
intro 11037
intro 11038
intro 11039
gen 11040
gen 11041
mp 484 10798 11042
intro 11043
mp 311 964 964
intro 11045
intro 11046
mp 323 964 11047
intro 11048
dne 11049
mp 311 964 11050
imp 445 89
all 11052
spec 298 8 964
= 307 117
imp 11055 89
all 11056
imp 11057 89
imp 317 7503
imp 10833 11059
all 11060
imp 11061 89
imp 11058 11062
imp 11063 89
= 174 117
imp 11065 89
all 11066
imp 11067 89
= 76 117
imp 11069 89
all 11070
imp 11071 89
imp 10842 325
imp 11058 11073
imp 699 11074
spec 338 8 964
spec 11075 20 11076
mp 11072 11077 964
mp 334 11078 964
= 10 117
imp 11080 89
all 11081
imp 11082 89
= 438 173
imp 11084 89
all 11085
imp 11086 89
imp 191 10842
imp 11087 11088
imp 113 10939
imp 10935 11090
all 11091
spec 130 9 964
spec 11092 198 11093
spec 11089 20 11094
= 438 9
imp 11096 89
all 11097
imp 11098 89
imp 126 11099
spec 180 8 964
spec 11100 0 11101
imp 10809 126
spec 11103 0 964
mp 445 11104 964
mp 113 11102 11105
mp 178 11095 11106
= 10 132
imp 11108 89
all 11109
imp 11110 89
imp 10809 11111
spec 374 20 964
mp 11058 964 964
intro 11114
intro 11115
mp 11063 964 11116
intro 11117
dne 11118
mp 11058 11113 11119
spec 11112 0 11120
mp 445 11121 964
mp 11083 11107 11122
mp 11068 11079 11123
mp 11064 11124 964
mp 89 964 11125
intro 11126
gen 11127
mp 11053 11054 11128
intro 11129
dne 11130
intro 11131
intro 11132
intro 11133
gen 11134
mp 455 11051 11135
intro 11136
intro 11137
mp 459 964 11138
spec 426 0 964
mp 311 11140 964
mp 325 11141 964
imp 11004 113
all 11143
imp 11144 10834
imp 311 11145
spec 11146 0 964
= 57 0
imp 11148 89
imp 11149 311
imp 404 11150
spec 215 57 964
spec 11151 0 11152
= 1 0
imp 11154 89
imp 11155 404
imp 102 11156
spec 215 1 964
spec 11157 0 11158
mp 102 11159 7897
imp 7496 89
spec 399 0 964
spec 398 20 11162
= 70 20
spec 466 8 964
= 9844 0
= 0 75
= 76 9843
spec 72 8 964
spec 11168 0 11169
refl 65
law 11171
subst 11167 65 70 11170 11172
subst 11166 65 20 964 11173
mp 11164 11165 11174
intro 11175
mp 468 11163 11176
= 1 20
= 227 117
imp 11179 89
all 11180
imp 11181 89
imp 404 11155
spec 194 1 964
spec 11183 20 11184
= 227 306
imp 11186 89
all 11187
imp 11188 89
imp 311 404
imp 11189 11190
imp 113 404
imp 349 11192
all 11193
spec 130 57 964
spec 11194 306 11195
spec 11191 20 11196
spec 107 57 964
mp 11189 11197 11198
mp 11058 11199 964
mp 11182 11185 11200
mp 11178 11201 7506
intro 11202
mp 11161 11177 11203
subst 196 1 0 964 989
mp 196 11204 11205
intro 11206
mp 11155 11160 11207
mp 404 11153 11208
= 8 20
= 20 0
imp 11211 89
imp 10842 11212
spec 194 8 964
spec 11213 20 11214
mp 11068 11215 964
= 76 20
refl 0
law 11218
subst 318 0 57 964 11219
spec 59 8 964
subst 11217 57 0 11220 11221
subst 11167 65 8 11222 11172
subst 11211 65 20 964 11223
mp 11210 11216 11224
intro 11225
subst 316 57 0 964 975
mp 316 11226 11227
intro 11228
mp 11149 11209 11229
mp 311 11147 11230
= 429 132
imp 11232 89
all 11233
imp 11234 89
* 117 117
+ 11236 0
= 11237 7484
imp 11238 89
all 11239
imp 11240 89
imp 11241 11005
= 429 7497
imp 11243 89
all 11244
imp 11245 89
= 256 7497
imp 11247 89
all 11248
imp 11249 89
= 10884 250
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
imp 11250 11255
imp 11256 89
imp 11257 113
imp 11246 11258
all 11259
spec 449 117 964
spec 11260 8 11261
spec 11242 0 11262
+ 9847 0
= 11264 132
imp 11265 89
all 11266
imp 11267 89
= 429 9847
imp 11269 89
all 11270
imp 11271 89
* 132 117
= 11237 11273
imp 11274 89
all 11275
imp 11276 89
+ 11273 0
= 11278 8
imp 11279 89
all 11280
imp 11281 89
= 11237 8
imp 11283 89
all 11284
imp 11285 89
imp 11282 11286
imp 11277 11287
* 132 132
+ 11289 0
= 11290 20
imp 11291 89
all 11292
imp 11293 89
= 11290 8
imp 11295 89
all 11296
imp 11297 89
imp 113 11298
imp 11294 11299
all 11300
spec 130 247 964
spec 11301 75 11302
spec 11288 117 11303
= 28 20
imp 11305 89
all 11306
imp 11307 89
= 28 117
imp 11309 89
all 11310
imp 11311 89
= 118 132
imp 11313 89
all 11314
imp 11315 89
= 11237 7728
imp 11317 89
all 11318
imp 11319 89
imp 126 11320
imp 11316 11321
= 133 7484
imp 11323 89
all 11324
imp 11325 89
= 152 7657
imp 11327 89
all 11328
imp 11329 89
imp 113 11330
imp 11326 11331
all 11332
= 7540 117
imp 11334 89
all 11335
imp 11336 89
= 7693 153
imp 11338 89
all 11339
imp 11340 89
imp 113 11341
imp 11337 11342
all 11343
all 11344
spec 162 8 964
spec 11345 20 11346
spec 11333 8 11347
spec 11322 8 11348
imp 122 89
= 133 8
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
= 11 132
imp 11356 89
all 11357
imp 11358 89
imp 11355 11359
spec 211 20 964
spec 11360 8 11361
mp 11350 11362 964
mp 11312 11349 11363
spec 97 8 964
mp 11308 11364 11365
mp 11272 11304 11366
= 75 117
= 9847 0
imp 11369 11282
spec 115 75 964
spec 11370 117 11371
mp 11368 11372 964
mp 11268 11367 11373
mp 11235 11263 11374
mp 10809 11375 964
intro 11376
gen 11377
mp 10811 11231 11378
mp 468 11379 11176
mp 89 964 11380
intro 11381
all 11103
spec 11146 8 964
mp 334 11384 964
= 11237 132
imp 11386 89
all 11387
imp 11388 89
= 11290 7484
imp 11390 89
all 11391
imp 11392 89
imp 11004 11354
imp 11393 11394
spec 11260 20 11261
spec 11395 0 11396
= 11237 9847
imp 11398 89
all 11399
imp 11400 89
= 11290 11273
imp 11402 89
all 11403
imp 11404 89
imp 11282 11298
imp 11405 11406
* 7484 7484
+ 11408 0
= 11409 20
imp 11410 89
all 11411
imp 11412 89
= 11409 8
imp 11414 89
all 11415
imp 11416 89
imp 113 11417
imp 11413 11418
all 11419
spec 130 428 964
spec 11420 75 11421
spec 11407 117 11422
= 118 117
imp 11424 89
all 11425
imp 11426 89
= 133 132
imp 11428 89
all 11429
imp 11430 89
= 11290 7728
imp 11432 89
all 11433
imp 11434 89
imp 11354 11435
imp 11431 11436
= 7693 7657
imp 11438 89
all 11439
imp 11440 89
imp 113 11441
imp 7735 11442
all 11443
= 7736 117
imp 11445 89
all 11446
imp 11447 89
= 7672 153
imp 11449 89
all 11450
imp 11451 89
imp 113 11452
imp 11448 11453
all 11454
all 11455
spec 162 20 964
spec 11456 20 11457
spec 11444 20 11458
spec 11437 8 11459
spec 97 20 964
mp 11427 11460 11461
mp 122 11462 964
mp 11401 11423 11463
mp 11268 11464 11373
mp 11389 11397 11465
mp 10809 11466 964
intro 11467
gen 11468
mp 11383 11385 11469
mp 11072 11470 964
mp 89 964 11471
intro 11472
mp 205 11382 11473
intro 11474
dne 11475
mp 89 964 11476
intro 11477
gen 11478
mp 314 964 11479
intro 11480
dne 11481
intro 11482
mp 239 964 964
intro 11484
intro 11485
mp 417 964 11486
intro 11487
dne 11488
mp 239 11483 11489
intro 11490
mp 417 964 11047
intro 11492
dne 11493
mp 311 11491 11494
intro 11495
mp 418 964 964
intro 11497
intro 11498
mp 420 964 11499
intro 11500
dne 11501
mp 418 11496 11502
intro 11503
mp 315 964 964
intro 11505
intro 11506
mp 420 964 11507
intro 11508
dne 11509
mp 315 11504 11510
intro 11511
mp 421 11512 964
mp 89 964 11513
intro 11514
gen 11515
mp 423 11142 11516
intro 11517
dne 11518
intro 11519
dne 11520
intro 11521
mp 455 964 964
intro 11523
intro 11524
mp 457 964 11525
intro 11526
dne 11527
mp 455 11522 11528
intro 11529
mp 457 964 11047
intro 11531
dne 11532
mp 311 11530 11533
intro 11534
mp 458 11535 964
intro 11536
mp 460 11139 11537
intro 11538
gen 11539
mp 464 11044 11540
intro 11541
spec 245 0 964
spec 244 8 11543
= 438 117
imp 11545 89
all 11546
imp 11547 89
spec 186 20 964
+ 250 0
= 11550 117
imp 11551 89
all 11552
imp 11553 89
= 341 10896
imp 11555 89
all 11556
imp 11557 89
+ 10896 0
= 11559 8
imp 11560 89
all 11561
imp 11562 89
imp 11563 10939
imp 11558 11564
* 198 198
spec 10989 11566 10990
spec 11565 20 11567
mp 442 964 964
intro 11569
intro 11570
mp 444 964 11571
intro 11572
dne 11573
mp 442 11568 11574
= 11550 428
imp 11576 89
all 11577
imp 11578 89
= 11559 11236
imp 11580 89
all 11581
imp 11582 89
imp 11286 11563
imp 11583 11584
= 10856 20
imp 11586 89
all 11587
imp 11588 89
= 10856 8
imp 11590 89
all 11591
imp 11592 89
imp 113 11593
imp 11589 11594
all 11595
spec 130 11566 964
spec 11596 247 11597
spec 11585 20 11598
= 11559 153
imp 11600 89
all 11601
imp 11602 89
imp 191 11603
imp 11068 11604
= 438 132
imp 11606 89
all 11607
imp 11608 89
* 276 20
+ 11610 0
= 11611 7728
imp 11612 89
all 11613
imp 11614 89
imp 113 11615
imp 11609 11616
all 11617
* 340 20
+ 11619 0
= 11620 153
imp 11621 89
all 11622
imp 11623 89
imp 113 11624
imp 345 11625
all 11626
all 11627
spec 162 198 964
spec 11628 8 11629
spec 11618 198 11630
spec 11605 8 11631
mp 239 11632 964
mp 239 11633 964
mp 11579 11599 11634
mp 433 11635 964
mp 11554 11575 11636
mp 11548 11549 11637
intro 11638
mp 416 11544 11639
intro 11640
intro 11641
gen 11642
gen 11643
gen 11644
mp 450 11542 11645
intro 11646
spec 387 0 964
mp 311 11648 964
mp 325 11649 964
imp 11083 89
imp 311 11651
imp 11652 89
imp 11653 89
imp 468 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
spec 11657 0 964
spec 398 8 11162
mp 315 11661 964
= 1 8
spec 11183 8 11184
spec 11191 8 11196
mp 11189 11665 11198
mp 334 11666 964
mp 349 11664 11667
refl 8
law 11669
subst 473 8 1 964 11670
mp 11663 11668 11671
intro 11672
mp 396 11662 11673
mp 196 11674 11205
intro 11675
mp 11155 11160 11676
mp 404 11153 11677
mp 316 964 11227
intro 11679
mp 11149 11678 11680
mp 311 964 11681
spec 215 0 964
spec 214 8 11683
spec 414 0 964
spec 413 8 11685
mp 315 11686 964
mp 396 11687 11673
mp 209 11684 11688
mp 376 11689 964
mp 239 11682 11690
intro 11691
mp 418 11505 11692
intro 11693
mp 421 11660 11694
intro 11695
intro 11696
mp 376 964 964
intro 11698
intro 11699
mp 378 964 11700
intro 11701
dne 11702
mp 376 11697 11703
intro 11704
mp 317 964 964
intro 11706
intro 11707
mp 378 964 11708
intro 11709
dne 11710
mp 317 11705 11711
intro 11712
mp 379 964 964
intro 11714
intro 11715
mp 381 964 11716
intro 11717
dne 11718
mp 379 11713 11719
intro 11720
mp 381 964 11507
intro 11722
dne 11723
mp 315 11721 11724
intro 11725
mp 382 11726 964
mp 11659 964 11727
intro 11728
gen 11729
mp 384 11650 11730
intro 11731
dne 11732
intro 11733
intro 11734
gen 11735
mp 427 11647 11736
intro 11737
+ 153 0
= 11739 20
imp 11740 89
all 11741
imp 11742 89
= 118 153
imp 11744 89
all 11745
imp 11746 89
= 133 151
imp 11748 89
all 11749
imp 11750 89
= 152 8
imp 11752 89
all 11753
imp 11754 89
imp 11755 11354
imp 11751 11756
imp 113 7620
imp 7544 11758
all 11759
spec 130 20 964
spec 11760 76 11761
spec 11757 8 11762
= 133 7728
imp 11764 89
all 11765
imp 11766 89
imp 404 11767
spec 410 20 964
spec 11768 0 11769
mp 196 964 11205
intro 11771
mp 11155 11160 11772
mp 404 11770 11773
mp 11747 11763 11774
= 153 0
imp 11776 11755
spec 115 76 964
spec 11777 8 11778
mp 300 11779 964
mp 11743 11775 11780
intro 11781
* 20 1
mul0 20
law 11784
= 153 687
refl 76
law 11787
subst 11786 0 1 964 11788
subst 11776 11783 1 11785 11789
= 0 153
subst 11791 76 8 964 11788
subst 11211 76 1 11790 11792
mp 395 964 11793
intro 11794
mp 197 11782 11795
mp 122 964 11796
intro 11797
gen 11798
mp 302 964 11799
intro 11800
dne 11801
intro 11802
intro 11803
gen 11804
gen 11805
mp 415 11738 11806
intro 11807
* 20 57
+ 11809 0
= 11810 75
imp 11811 89
all 11812
imp 11813 89
= 28 11809
imp 11815 89
all 11816
imp 11817 89
* 117 57
= 118 11819
imp 11820 89
all 11821
imp 11822 89
+ 11819 0
= 11824 8
imp 11825 89
all 11826
imp 11827 89
imp 11828 126
imp 11823 11829
= 133 20
imp 11831 89
all 11832
imp 11833 89
imp 113 11354
imp 11834 11835
all 11836
* 8 57
spec 130 8 964
spec 11837 11838 11839
spec 11830 65 11840
= 8 11838
imp 11211 126
spec 115 8 964
spec 11843 11838 11844
= 0 11809
refl 11838
law 11847
subst 11846 11838 8 11221 11848
mp 11842 11845 11849
mp 11818 11841 11850
= 11824 153
imp 11852 89
all 11853
imp 11854 89
imp 404 11855
imp 11427 11856
= 152 7728
imp 11858 89
all 11859
imp 11860 89
imp 113 11861
imp 11431 11862
all 11863
spec 11345 8 11346
spec 11864 57 11865
spec 11857 0 11866
mp 11308 11867 11365
mp 404 11868 964
mp 11814 11851 11869
intro 11870
gen 11871
gen 11872
mp 411 11808 11873
intro 11874
spec 393 0 964
subst 315 8 1 964 964
mp 392 11876 11877
mp 196 964 11878
intro 11879
intro 11880
intro 11881
gen 11882
gen 11883
mp 400 11875 11884
intro 11885
spec 55 0 964
* 1 8
= 0 11888
refl 54
law 11890
subst 11889 54 8 964 11891
subst 11211 54 1 11887 11892
mp 395 964 11893
intro 11894
gen 11895
mp 391 964 11896
intro 11897
dne 11898
intro 11899
gen 11900
mp 394 11886 11901
intro 11902
imp 473 89
imp 11904 89
imp 317 11905
imp 11906 89
imp 11907 89
imp 468 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
spec 11911 0 964
mp 376 11706 964
intro 11915
mp 379 11505 11916
intro 11917
mp 382 11914 11918
intro 11919
mp 11913 964 11920
intro 11921
dne 11922
intro 11923
intro 11924
gen 11925
mp 321 11045 11926
intro 11927
mp 324 964 11928
intro 11929
dne 11930
intro 11931
intro 11932
gen 11933
mp 388 11903 11934
intro 11935
imp 445 11083
imp 11058 11937
spec 371 8 964
spec 11938 0 11939
mp 334 11940 964
mp 275 11941 964
intro 11942
gen 11943
intro 11944
gen 11945
mp 375 11936 11946
intro 11947
imp 7785 11083
spec 241 8 964
spec 11949 0 11950
= 174 20
imp 11952 89
all 11953
imp 11954 89
spec 186 8 964
= 429 20
imp 11957 89
all 11958
imp 11959 89
= 174 428
imp 11961 89
all 11962
imp 11963 89
= 438 11236
imp 11965 89
all 11966
imp 11967 89
imp 11286 10842
imp 11968 11969
spec 11092 247 11093
spec 11970 8 11971
spec 367 8 964
mp 334 11973 964
mp 11964 11972 11974
= 429 247
imp 11976 89
all 11977
imp 11978 89
= 11237 428
imp 11980 89
all 11981
imp 11982 89
imp 10912 11286
imp 11983 11984
spec 11301 10928 11302
spec 11985 8 11986
= 11237 75
imp 11988 89
all 11989
imp 11990 89
imp 126 11991
imp 122 11992
spec 11345 0 11346
spec 160 8 11994
spec 11993 0 11995
mp 113 11996 964
mp 113 11997 964
mp 11979 11987 11998
mp 268 964 964
intro 12000
intro 12001
mp 274 964 12002
intro 12003
dne 12004
mp 268 11999 12005
mp 11960 11975 12006
mp 11955 11956 12007
intro 12008
mp 205 11951 12009
intro 12010
intro 12011
gen 12012
gen 12013
mp 372 11948 12014
intro 12015
s 10057
+ 12017 0
= 12018 247
imp 12019 89
all 12020
imp 12021 89
= 10 12017
imp 12023 89
all 12024
imp 12025 89
s 10059
= 174 12027
imp 12028 89
all 12029
imp 12030 89
+ 12027 0
= 12032 8
imp 12033 89
all 12034
imp 12035 89
imp 12036 191
imp 12031 12037
imp 113 10842
imp 10980 12039
all 12040
s 61
spec 130 198 964
spec 12041 12042 12043
spec 12038 10928 12044
= 198 12042
imp 10775 191
spec 115 198 964
spec 12047 12042 12048
= 0 12017
= 12017 0
= 12017 198
refl 12042
law 12053
subst 12052 61 0 10220 12054
subst 12051 198 485 10793 12055
subst 12051 485 227 10256 12056
subst 12050 12042 227 12057 12054
subst 10775 227 12042 12058 10794
mp 12046 12049 12059
mp 12026 12045 12060
= 12032 428
imp 12062 89
all 12063
imp 12064 89
imp 10912 12036
imp 12065 12066
s 10537
+ 12068 0
= 12069 20
imp 12070 89
all 12071
imp 12072 89
= 12069 8
imp 12074 89
all 12075
imp 12076 89
imp 113 12077
imp 12073 12078
all 12079
spec 130 12042 964
spec 12080 10928 12081
spec 12067 10928 12082
= 12032 75
imp 12084 89
all 12085
imp 12086 89
imp 113 12087
imp 349 12088
imp 334 12089
= 12032 153
imp 12091 89
all 12092
imp 12093 89
imp 113 12094
imp 349 12095
imp 11058 12096
all 12097
all 12098
spec 361 57 964
spec 12099 0 12100
spec 12098 0 12101
spec 12090 0 12102
mp 311 12103 964
spec 11191 0 11196
mp 11189 12105 11198
mp 311 12106 964
mp 404 12104 12107
spec 97 0 964
mp 97 12108 12109
mp 12022 12083 12110
= 10928 10928
= 247 0
imp 12113 10912
spec 115 10928 964
spec 12114 10928 12115
refl 10928
law 12117
mp 12112 12116 12118
mp 260 12111 12119
mp 12022 12061 12120
intro 12121
gen 12122
mp 368 12016 12123
intro 12124
= 351 11619
imp 12126 89
all 12127
imp 12128 89
* 7484 117
s 12130
+ 12131 0
* 10865 117
= 12132 12133
imp 12134 89
all 12135
imp 12136 89
+ 12133 0
= 12138 8
imp 12139 89
all 12140
imp 12141 89
= 12132 8
imp 12143 89
all 12144
imp 12145 89
imp 12142 12146
imp 12137 12147
* 7497 132
s 12149
+ 12150 0
= 12151 20
imp 12152 89
all 12153
imp 12154 89
= 12151 8
imp 12156 89
all 12157
imp 12158 89
imp 113 12159
imp 12155 12160
all 12161
* 276 8
s 153
spec 130 12164 964
spec 12162 12163 12165
spec 12148 76 12166
+ 151 57
+ 12168 0
= 12169 11619
imp 12170 89
all 12171
imp 12172 89
= 351 12168
imp 12174 89
all 12175
imp 12176 89
+ 12130 57
= 12132 12178
imp 12179 89
all 12180
imp 12181 89
+ 12178 0
= 12183 8
imp 12184 89
all 12185
imp 12186 89
imp 12187 12146
imp 12182 12188
+ 153 57
spec 12162 12190 12165
spec 12189 12163 12191
= 12164 12190
= 350 0
imp 12194 12146
spec 115 12164 964
spec 12195 12190 12196
+ 57 9855
= 0 12168
= 12168 0
+ 9855 57
* 20 132
+ 12202 0
+ 0 12202
= 12203 12204
spec 18 9855 964
spec 12205 57 12206
= 12168 485
= 7476 10753
spec 72 117 964
spec 12209 8 12210
refl 12190
law 12212
subst 12208 153 9855 12211 12213
subst 12200 12201 12198 12207 12214
subst 12199 12190 12198 12215 12213
s 9855
+ 12202 57
= 0 12218
= 12218 0
+ 9855 1
s 12221
+ 12202 1
s 12223
= 12224 198
add0 9855
law 12226
refl 12222
law 12228
subst 12225 12221 9855 12227 12229
addS 9855 1
law 12231
subst 12220 12222 12217 12230 12232
refl 12201
law 12234
subst 12219 12201 12217 12233 12235
= 350 198
refl 12164
law 12238
subst 12237 153 9855 12211 12239
subst 12194 12217 12201 12236 12240
subst 12194 12201 12198 12207 12241
subst 12194 12198 12190 12216 12242
mp 12193 12197 12243
mp 12177 12192 12244
+ 151 20
+ 12246 0
= 12247 11619
imp 12248 89
all 12249
imp 12250 89
= 12169 12246
imp 12252 89
all 12253
imp 12254 89
+ 12130 117
= 12183 12256
imp 12257 89
all 12258
imp 12259 89
+ 12256 0
= 12261 8
imp 12262 89
all 12263
imp 12264 89
imp 12265 12187
imp 12260 12266
+ 12149 57
+ 12268 0
= 12269 20
imp 12270 89
all 12271
imp 12272 89
= 12269 8
imp 12274 89
all 12275
imp 12276 89
imp 113 12277
imp 12273 12278
all 12279
+ 153 8
spec 130 12190 964
spec 12280 12281 12282
spec 12267 12163 12283
= 152 151
imp 12285 89
all 12286
imp 12287 89
+ 12130 0
= 12289 12130
imp 12290 89
all 12291
imp 12292 89
+ 12130 8
= 12183 12294
imp 12295 89
all 12296
imp 12297 89
imp 404 12298
imp 12293 12299
+ 12149 0
= 12301 12149
imp 12302 89
all 12303
imp 12304 89
+ 12149 20
+ 12306 0
+ 12149 8
= 12307 12308
imp 12309 89
all 12310
imp 12311 89
imp 113 12312
imp 12305 12313
all 12314
* 7714 7484
+ 12316 0
= 12317 117
imp 12318 89
all 12319
imp 12320 89
+ 12316 20
+ 12322 0
= 12323 140
imp 12324 89
all 12325
imp 12326 89
imp 113 12327
imp 12321 12328
all 12329
all 12330
spec 149 153 964
spec 12331 153 12332
spec 12315 57 12333
spec 12300 8 12334
spec 97 153 964
mp 12288 12335 12336
mp 349 12337 964
mp 12255 12284 12338
= 12281 12163
= 12246 0
imp 12341 12265
spec 115 12281 964
spec 12342 12163 12343
+ 8 9855
= 0 11619
= 11619 0
+ 57 117
* 12348 8
+ 57 132
* 12350 20
= 12351 0
+ 10057 153
+ 10059 151
= 12354 0
+ 8 153
+ 20 151
= 12357 28
refl 12356
law 12359
subst 12358 153 9855 12211 12360
+ 0 151
= 12354 12362
refl 12353
law 12364
subst 12363 10057 8 10065 12365
subst 12355 12356 12345 12361 12366
* 12350 0
+ 61 7476
= 12368 12369
spec 9938 117 9939
spec 12370 8 12371
subst 12352 12353 12345 12367 12372
= 11619 9843
= 340 0
+ 117 57
spec 7601 57 7602
+ 132 57
= 0 12378
= 12378 0
+ 117 1
s 12381
+ 132 1
s 12383
= 12384 198
add0 117
law 12386
refl 12382
law 12388
subst 12385 12381 117 12387 12389
addS 117 1
law 12391
subst 12380 12382 276 12390 12392
refl 12376
law 12394
subst 12379 12376 276 12393 12395
subst 12375 12376 12348 12377 12396
refl 12163
law 12398
subst 12374 276 12348 12397 12399
subst 12347 12349 12345 12373 12400
subst 12346 12163 12345 12401 12399
+ 9855 8
spec 12205 8 12206
= 12246 45
refl 12281
law 12406
subst 12405 153 9855 12211 12407
subst 12341 12403 12345 12404 12408
subst 12341 12345 12163 12402 12409
mp 12340 12344 12410
mp 12251 12339 12411
mp 12173 12245 12412
mp 12129 12167 12413
= 10866 132
imp 12415 89
all 12416
imp 12417 89
= 12138 7728
imp 12419 89
all 12420
imp 12421 89
imp 126 12422
imp 12418 12423
= 10884 7484
imp 12425 89
all 12426
imp 12427 89
= 10964 7657
imp 12429 89
all 12430
imp 12431 89
imp 113 12432
imp 12428 12433
all 12434
s 7714
+ 12436 0
= 12437 117
imp 12438 89
all 12439
imp 12440 89
* 12436 20
+ 12442 0
= 12443 153
imp 12444 89
all 12445
imp 12446 89
imp 113 12447
imp 12441 12448
all 12449
all 12450
spec 162 276 964
spec 12451 20 12452
spec 12435 8 12453
spec 12424 0 12454
mp 345 12455 964
mp 113 12456 964
mp 11624 12414 12457
intro 12458
intro 12459
intro 12460
gen 12461
gen 12462
gen 12463
gen 12464
mp 362 12125 12465
intro 12466
= 20 57
imp 12468 89
imp 11212 325
imp 12469 12470
imp 699 12471
spec 329 8 964
spec 12472 0 12473
mp 303 12474 964
= 57 8
imp 311 11149
spec 194 57 964
spec 12477 8 12478
mp 334 12479 964
subst 473 8 57 964 11670
mp 12476 12480 12481
intro 12482
mp 305 12475 12483
spec 11213 0 11214
mp 191 12485 964
mp 192 12484 12486
intro 12487
intro 12488
intro 12489
gen 12490
gen 12491
mp 339 12467 12492
intro 12493
mp 321 964 964
intro 12495
intro 12496
mp 323 964 12497
intro 12498
dne 12499
spec 320 8 12500
mp 303 12501 964
mp 305 12502 964
mp 109 964 12503
intro 12504
intro 12505
intro 12506
intro 12507
gen 12508
gen 12509
mp 330 12494 12510
intro 12511
= 256 173
imp 12513 89
all 12514
imp 12515 89
s 173
+ 12517 0
= 12518 250
imp 12519 89
all 12520
imp 12521 89
imp 12522 89
imp 12516 12523
imp 12524 89
imp 12525 89
all 12526
imp 12527 89
imp 298 12528
all 12529
= 256 1
imp 12531 89
all 12532
imp 12533 89
= 227 250
imp 12535 89
all 12536
imp 12537 89
imp 12538 89
imp 12534 12539
imp 12540 89
imp 12541 89
all 12542
imp 12543 89
ind 298
spec 12542 1 964
mp 235 12546 964
intro 12547
mp 12544 12545 12548
= 256 340
imp 12550 89
all 12551
imp 12552 89
s 340
+ 12554 0
= 12555 250
imp 12556 89
all 12557
imp 12558 89
imp 12559 89
imp 12553 12560
imp 12561 89
imp 12562 89
all 12563
imp 12564 89
imp 445 12565
spec 294 8 964
spec 12566 0 12567
mp 275 12568 964
mp 292 964 12569
intro 12570
gen 12571
mp 297 964 12572
intro 12573
dne 12574
intro 12575
gen 12576
mp 12530 12549 12577
mp 299 12512 12578
intro 12579
= 11550 173
imp 12581 89
all 12582
imp 12583 89
s 9
* 12585 12585
= 12518 12586
imp 12587 89
all 12588
imp 12589 89
imp 12590 89
imp 12584 12591
imp 12592 89
spec 290 198 964
* 12517 12517
= 10 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 11563 12600
imp 12601 89
= 11 10896
imp 12603 89
all 12604
imp 12605 89
= 250 0
imp 12606 12607
imp 11563 12608
spec 219 11566 964
spec 12609 9 12610
= 282 8
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
= 11 276
imp 12617 89
all 12618
imp 12619 89
imp 12616 12620
spec 245 9 964
spec 12621 11566 12622
mp 12523 12623 964
mp 12584 12611 12624
mp 272 964 964
intro 12626
intro 12627
mp 274 964 12628
intro 12629
dne 12630
mp 272 12625 12631
spec 263 198 964
subst 12602 11566 9 12632 12633
mp 12593 12594 12634
intro 12635
mp 292 964 12636
intro 12637
spec 290 0 964
= 28 173
imp 12640 89
all 12641
imp 12642 89
imp 126 10912
imp 433 12644
= 11237 20
imp 12646 89
all 12647
imp 12648 89
imp 113 11286
imp 12649 12650
all 12651
spec 130 10928 964
spec 12652 8 12653
spec 12645 9 12654
mp 268 12655 12005
spec 107 8 964
mp 12643 12656 12657
mp 12516 964 12658
mp 12522 12659 964
intro 12660
mp 12525 12639 12661
intro 12662
mp 292 964 12663
intro 12664
mp 12523 12638 12665
intro 12666
dne 12667
intro 12668
gen 12669
gen 12670
mp 295 12580 12671
intro 12672
spec 97 10928 964
mp 260 964 12674
spec 254 0 964
mp 254 12675 12676
intro 12677
gen 12678
mp 264 12673 12679
intro 12680
s 10928
+ 12682 10170
= 12683 11566
spec 252 10170 964
+ 248 9963
= 12686 0
+ 0 10928
+ 0 12688
+ 57 12689
= 0 250
* 227 227
* 1458 1458
= 12693 0
+ 227 12688
spec 1461 12688 10202
* 0 227
+ 10205 12697
* 8 1458
+ 10207 12699
= 12700 0
+ 227 12697
+ 1458 12699
= 12703 1459
= 12699 0
+ 58 10928
+ 11838 247
+ 0 247
= 12707 12708
spec 59 0 964
refl 12706
law 12711
subst 12709 58 0 12710 12712
* 8 227
+ 11838 65
= 12714 12715
spec 80 0 964
spec 79 57 12717
spec 12716 0 12718
subst 12705 12706 12688 12713 12719
refl 12702
law 12721
subst 12704 12697 12688 12720 12722
+ 0 12699
= 12700 12724
refl 12698
law 12726
subst 12725 10205 227 10239 12727
subst 12701 12702 12695 12723 12728
spec 9938 0 9939
spec 9937 227 12730
subst 12694 12698 12695 12729 12731
subst 12694 12695 12690 12696 12732
* 227 198
* 1458 9
= 12735 9935
refl 12734
law 12737
subst 12736 198 227 10794 12738
* 0 9
= 250 12740
refl 11566
law 12742
subst 12741 198 227 10794 12743
subst 12607 12734 12692 12739 12744
subst 12607 12692 12690 12733 12745
subst 12691 11566 12690 12746 12743
+ 57 10928
+ 12748 10170
+ 57 247
+ 12750 9963
= 12751 0
+ 10928 10170
+ 57 12753
+ 247 9963
+ 57 12755
= 12756 227
= 12755 0
+ 10928 0
+ 0 12759
+ 247 8
+ 8 12761
= 12762 11
= 256 12708
spec 18 10928 964
spec 12764 0 12765
refl 12760
law 12767
subst 12763 12759 12688 12766 12768
+ 247 11
+ 8 256
= 12770 12771
+ 428 11
+ 8 429
= 12773 12774
all 12775
spec 37 10928 964
spec 12776 0 12777
spec 12772 0 12778
subst 12758 12760 12689 12769 12779
refl 12754
law 12781
subst 12757 12753 12689 12780 12782
+ 12750 0
+ 57 256
= 12784 12785
spec 1462 10928 1463
spec 12786 10170 12787
subst 12752 12754 12690 12783 12788
= 12686 9964
= 248 0
+ 10928 57
spec 12764 57 12765
+ 247 57
= 0 12794
= 12794 0
+ 10928 1
s 12797
+ 247 1
s 12799
= 12800 198
add0 10928
law 12802
refl 12798
law 12804
subst 12801 12797 10928 12803 12805
addS 10928 1
law 12807
subst 12796 12798 12682 12806 12808
refl 12792
law 12810
subst 12795 12792 12682 12809 12811
subst 12791 12792 12748 12793 12812
refl 12683
law 12814
subst 12790 12682 12748 12813 12815
subst 12687 12749 12690 12789 12816
subst 12687 12690 11566 12747 12817
mp 12684 12685 12818
intro 12819
gen 12820
mp 255 12681 12821
intro 12822
imp 209 89
spec 240 8 1938
mp 12824 12825 964
mp 191 964 12826
intro 12827
dne 12828
intro 12829
gen 12830
gen 12831
mp 246 12823 12832
intro 12833
mp 209 11684 7793
spec 11843 0 11844
subst 318 0 8 964 11219
mp 109 12836 12837
mp 113 964 12838
intro 12839
mp 376 12835 12840
intro 12841
gen 12842
gen 12843
mp 242 12834 12844
intro 12845
+ 221 1
= 12847 1
spec 224 1 964
= 12847 0
= 12847 2
mul0 1
law 12852
refl 12847
law 12854
subst 12851 221 1 12853 12855
subst 12850 4511 1 4519 12856
mp 12848 12849 12857
intro 12858
mp 226 964 12859
= 1702 228
spec 230 1 964
= 1702 0
= 0 228
refl 228
law 12865
subst 12864 228 57 10226 12866
subst 12863 57 228 12867 1706
mp 12861 12862 12868
intro 12869
mp 232 12860 12870
intro 12871
mp 235 12846 12872
intro 12873
spec 11092 0 11093
spec 12040 8 12875
imp 11212 10842
imp 126 12877
spec 215 8 964
spec 12878 0 12879
mp 113 12880 964
mp 192 12881 964
mp 191 12876 12882
mp 209 12883 964
mp 11955 11956 12884
intro 12885
dne 12886
intro 12887
intro 12888
gen 12889
gen 12890
mp 220 12874 12891
intro 12892
spec 203 0 964
mp 197 12894 964
spec 343 0 964
+ 340 8
= 12897 0
= 0 138
refl 140
law 12900
subst 12899 140 20 964 12901
subst 7503 20 140 12902 7505
= 12897 133
subst 473 8 198 964 11670
+ 57 10677
+ 117 198
+ 132 9
= 0 12908
= 12908 0
+ 117 227
+ 132 1458
= 12912 0
+ 57 118
+ 57 7522
= 12915 227
spec 7601 0 7602
refl 12914
law 12918
subst 12916 118 10677 12917 12919
+ 132 227
+ 57 133
= 12921 12922
spec 10435 57 10436
spec 12923 0 12924
subst 12913 12914 12906 12920 12925
= 12908 133
refl 12907
law 12928
subst 12927 198 227 10794 12929
subst 12910 12911 12906 12926 12930
subst 12909 12907 12906 12931 12929
+ 12348 0
+ 12350 8
= 12934 0
+ 12350 0
= 12936 12922
spec 1462 117 1463
spec 12937 0 12938
subst 12935 12914 12906 12920 12939
= 12897 16
refl 438
law 12942
subst 12941 276 12348 12397 12943
subst 12898 12933 12906 12940 12944
subst 12898 12906 12907 12932 12945
subst 12904 198 8 12905 12946
subst 12898 140 20 12903 12947
mp 10977 12896 12948
intro 12949
mp 345 964 12950
intro 12951
gen 12952
mp 201 12895 12953
intro 12954
dne 12955
mp 10980 964 12956
intro 12957
= 117 0
= 117 118
subst 318 0 1 964 11219
= 0 12381
+ 20 1
add0 20
law 12964
refl 12963
law 12966
subst 12962 12963 20 12965 12967
subst 12960 1 0 12961 12968
subst 12959 28 8 964 12969
mp 40 964 12970
intro 12971
dne 12972
mp 10980 964 12973
intro 12974
mp 197 12958 12975
intro 12976
dne 12977
mp 10980 964 12978
intro 12979
gen 12980
mp 112 964 12981
intro 12982
dne 12983
intro 12984
intro 12985
gen 12986
gen 12987
mp 216 12893 12988
intro 12989
= 11 173
imp 12991 89
all 12992
imp 12993 89
imp 243 12994
all 12995
imp 211 12996
all 12997
imp 102 89
imp 12999 684
all 13000
ind 211
mp 102 964 7897
intro 13003
dne 13004
intro 13005
gen 13006
mp 13001 13002 13007
= 28 276
imp 13009 89
all 13010
imp 13011 89
= 11 340
imp 13013 89
all 13014
imp 13015 89
spec 180 0 964
spec 179 20 13017
spec 11360 0 964
= 341 9
imp 13020 89
all 13021
imp 13022 89
imp 11354 13023
spec 180 20 964
spec 13024 0 13025
mp 126 13026 964
subst 10939 198 8 12905 13027
mp 10980 964 13028
intro 13029
mp 7785 13019 13030
mp 7789 13018 13031
subst 13016 198 8 12905 13032
mp 13012 964 13033
intro 13034
gen 13035
mp 201 12895 13036
intro 13037
dne 13038
mp 12994 964 13039
intro 13040
spec 102 9 964
subst 12620 1 0 12961 13042
mp 12994 964 13043
intro 13044
mp 197 13041 13045
intro 13046
dne 13047
intro 13048
gen 13049
intro 13050
gen 13051
mp 12998 13008 13052
mp 212 12990 13053
intro 13054
= 198 1
imp 13056 89
= 9 198
imp 13058 89
all 13059
imp 13060 89
imp 13057 13061
imp 203 13062
all 13063
= 1 1
imp 13065 89
= 1 198
imp 13067 89
all 13068
imp 13069 89
imp 13066 13070
ind 203
mp 13065 964 989
intro 13073
dne 13074
intro 13075
mp 13071 13072 13076
= 198 198
spec 13059 0 964
refl 198
law 13080
mp 13078 13079 13081
intro 13082
intro 13083
intro 13084
gen 13085
mp 13064 13077 13086
mp 204 13055 13087
intro 13088
mp 191 12876 964
spec 115 0 964
spec 114 8 13091
subst 473 8 0 964 11670
mp 318 13092 13093
mp 209 13090 13094
mp 11955 11956 13095
intro 13096
intro 13097
gen 13098
gen 13099
mp 195 13089 13100
intro 13101
nz 0
law 13103
+ 8 198
= 13105 10782
+ 0 9
= 13107 2
= 9 1
imp 13108 13109
+ 0 173
= 13111 16
= 173 8
imp 13112 13113
all 13114
spec 49 198 964
spec 13115 1 13116
spec 13110 8 13117
+ 20 9
= 13119 0
+ 173 8
= 13121 0
= 0 12963
add0 8
law 13124
refl 10782
law 13126
subst 13123 10782 8 13125 13127
subst 13122 8 10782 13128 964
+ 57 16
= 0 13121
+ 8632 8
= 13132 0
+ 57 21
= 13134 227
refl 1460
law 13136
subst 13135 11 16 10038 13137
+ 8632 0
+ 57 28
= 13139 13140
spec 1462 8 1463
spec 13141 0 13142
subst 13133 1460 13130 13138 13143
= 13121 16
= 173 0
spec 10036 57 10037
+ 20 57
= 0 13148
= 13148 0
s 12963
= 13151 198
refl 10783
law 13153
subst 13152 10782 8 13125 13154
addS 8 1
law 13156
subst 13150 10783 9 13155 13157
refl 10173
law 13159
subst 13149 10173 9 13158 13160
subst 13146 10173 1458 13147 13161
refl 10
law 13163
subst 13145 9 1458 13162 13164
subst 13122 1459 13130 13144 13165
subst 13131 10 13130 13166 13164
+ 20 1458
= 13168 0
+ 20 227
= 13170 13140
spec 10029 57 10030
spec 13171 0 13172
subst 13169 1460 13130 13138 13173
= 13119 28
refl 13105
law 13176
subst 13175 198 227 10794 13177
subst 13120 10194 13130 13174 13178
subst 13120 13130 10 13167 13179
subst 13120 10 10782 13129 13180
mp 13106 13118 13181
mp 13056 13104 13182
mp 89 964 13183
intro 13184
gen 13185
mp 184 964 13186
intro 13187
dne 13188
intro 13189
gen 13190
mp 187 13102 13191
intro 13192
spec 11085 0 964
+ 276 8
= 13195 198
= 0 140
refl 28
law 13198
subst 13197 28 8 964 13199
subst 473 8 28 13200 11670
= 13195 0
+ 57 45
s 28
s 140
= 0 13205
= 13205 0
+ 45 57
+ 10417 57
= 13209 0
+ 0 8632
spec 10195 20 10197
+ 0 13148
+ 8 12376
= 13214 11
spec 10678 57 10679
refl 13213
law 13217
subst 13215 13148 8632 13216 13218
+ 10417 0
= 13220 10027
spec 25 20 10298
spec 13221 57 13222
subst 13210 13213 13211 13219 13223
subst 13210 13211 13203 13212 13224
s 45
= 0 13209
+ 45 1
s 13228
+ 10417 1
s 13230
= 13231 198
add0 45
law 13233
refl 13229
law 13235
subst 13232 13228 45 13234 13236
addS 45 1
law 13238
subst 13210 13229 13226 13237 13239
refl 13208
law 13241
subst 13227 13208 13226 13240 13242
= 13205 198
refl 13204
law 13245
subst 13244 28 45 10680 13246
subst 13207 13226 13208 13243 13247
subst 13207 13208 13203 13225 13248
subst 13206 13204 13203 13249 13246
+ 12348 8
= 13251 0
+ 57 140
= 13253 227
refl 13140
law 13255
subst 13254 28 45 10680 13256
= 12933 12914
spec 1462 20 1463
spec 13258 0 13259
subst 13252 13140 13203 13257 13260
= 13195 16
= 276 0
= 0 12376
= 12376 0
= 12382 198
refl 13151
law 13267
subst 13266 12963 20 12965 13268
addS 20 1
law 13270
subst 13265 13151 173 13269 13271
refl 13148
law 13273
subst 13264 13148 173 13272 13274
subst 13263 13148 8632 13216 13275
refl 174
law 13277
subst 13262 173 8632 13276 13278
subst 13202 13139 13203 13261 13279
subst 13202 13203 13204 13250 13280
subst 13196 28 8 13201 13281
mp 175 13194 13282
intro 13283
mp 11087 964 13284
intro 13285
gen 13286
mp 112 964 13287
intro 13288
dne 13289
intro 13290
gen 13291
gen 13292
mp 181 13193 13293
intro 13294
spec 135 0 964
+ 118 8
= 13297 21
= 7523 118
= 7522 117
imp 13299 13300
+ 7484 20
+ 13302 0
= 13303 11
= 13302 8
imp 13304 13305
all 13306
spec 43 118 964
spec 13307 20 13308
spec 13301 8 13309
+ 7522 20
= 13311 0
+ 138 8
= 0 13313
= 13313 0
+ 10420 8
= 13316 0
+ 8 10677
spec 35 117 10031
+ 20 7522
= 13320 28
refl 10027
law 13322
subst 13321 118 10677 12917 13323
+ 10420 0
= 13325 10430
spec 10046 117 10047
spec 13326 0 13327
subst 13317 10027 13318 13324 13328
subst 13317 13318 10418 13319 13329
= 13313 16
refl 164
law 13332
subst 13331 140 10417 10454 13333
subst 13315 13220 10418 13330 13334
subst 13314 164 10418 13335 13333
+ 10677 8
+ 8 132
+ 13338 20
= 13339 0
+ 13338 0
= 13341 10375
spec 25 117 10298
spec 13342 8 13343
subst 13340 10451 10418 10457 13344
= 13311 45
refl 13297
law 13347
subst 13346 118 10677 12917 13348
subst 13312 13337 10418 13345 13349
subst 13312 10418 164 13336 13350
subst 13312 164 21 964 13351
mp 13298 13310 13352
mp 119 13296 13353
intro 13354
mp 137 964 13355
intro 13356
gen 13357
mp 167 964 13358
intro 13359
dne 13360
intro 13361
gen 13362
gen 13363
gen 13364
mp 172 13295 13365
intro 13366
= 12289 151
imp 13368 89
all 13369
imp 13370 89
= 12301 12130
imp 13372 89
all 13373
imp 13374 89
+ 9855 7476
+ 12130 13376
= 13377 151
spec 13373 13376 964
+ 12202 70
+ 12149 13380
= 13381 9901
= 0 7484
+ 7497 20
= 0 13384
refl 7534
law 13386
subst 13385 7534 132 964 13387
refl 132
law 13389
subst 13383 132 7534 13388 13390
* 13384 8
+ 12202 13392
+ 12149 13393
* 13384 0
= 13394 13395
= 0 7522
refl 118
law 13398
subst 13397 118 20 964 13399
subst 7503 20 118 13400 7505
= 13394 0
* 0 7484
* 117 7484
+ 9855 13404
+ 13403 13405
+ 70 13406
* 7534 118
* 13384 7522
= 0 13409
= 13409 0
+ 8 7484
* 13412 10677
+ 20 7497
* 13414 13338
= 13415 0
+ 70 9855
+ 13403 13404
+ 13417 13418
+ 9844 12202
* 8 7497
* 132 7497
+ 13421 13422
+ 13420 13423
= 13424 0
+ 9855 13418
+ 70 13426
+ 12202 13423
+ 9844 13428
+ 9844 0
= 13429 13430
+ 13421 0
+ 12202 13432
+ 13421 12203
= 13433 13434
+ 13404 11
+ 13404 0
+ 8 13437
= 13436 13438
all 13439
spec 37 9855 964
spec 13440 13403 13441
spec 13435 13404 13442
refl 13427
law 13444
subst 13431 13426 13406 13443 13445
+ 13420 0
+ 9844 12203
= 13447 13448
+ 9853 8
+ 13450 0
+ 9853 11
= 13451 13452
all 13453
spec 26 70 964
spec 13454 9855 13455
spec 13449 13418 13456
subst 13425 13427 13407 13446 13457
* 8 10677
* 7484 10677
+ 13459 13460
* 20 13338
* 7497 13338
+ 13462 13463
= 13464 0
+ 13417 13460
+ 13420 13463
= 13467 13447
= 13463 0
+ 7485 12130
+ 7741 12149
= 13471 0
+ 13403 12130
+ 13421 12149
= 13474 13432
* 0 7497
= 7498 13476
spec 72 7484 964
spec 13477 117 13478
refl 13473
law 13480
subst 13475 12130 13404 13479 13481
+ 0 12149
= 13471 13483
spec 13477 0 13478
refl 13470
law 13486
subst 13484 7485 13403 13485 13487
subst 13472 13473 13418 13482 13488
* 7497 11
+ 7741 7498
= 13490 13491
spec 7847 0 7848
spec 13492 117 13493
subst 13469 13470 13418 13489 13494
refl 13466
law 13496
subst 13468 13460 13418 13495 13497
+ 0 13463
= 13464 13499
= 13462 0
+ 65 9855
+ 75 12202
= 13503 12204
refl 13502
law 13505
subst 13504 65 70 11170 13506
all 10016
spec 80 8 964
spec 13508 0 13509
spec 78 117 13510
subst 13501 13502 13417 13507 13511
refl 13461
law 13513
subst 13500 13459 13417 13512 13514
subst 13465 13466 13419 13498 13515
* 13414 0
+ 76 7498
= 13517 13518
* 140 0
+ 687 65
= 13520 13521
all 13522
spec 86 8 964
spec 13523 7484 13524
spec 13519 10677 13525
subst 13416 13461 13419 13516 13526
subst 13416 13419 13407 13458 13527
* 13412 118
* 13414 7522
= 13530 13517
refl 13529
law 13532
subst 13531 118 10677 12917 13533
* 0 7522
= 13409 13535
+ 0 7497
= 7736 13537
spec 18 7484 964
spec 13538 8 13539
refl 13408
law 13541
subst 13536 7534 13412 13540 13542
subst 13411 13529 13413 13534 13543
subst 13411 13413 13407 13528 13544
subst 13410 13408 13407 13545 13542
+ 13403 9855
+ 70 13547
+ 13404 13548
+ 13421 12202
+ 9844 13550
+ 13422 13551
= 13552 0
+ 13404 13547
+ 70 13554
+ 13422 13550
+ 9844 13556
= 13557 13430
= 13556 0
+ 13404 9855
+ 13403 13560
+ 13422 12202
+ 13421 13562
= 13563 13432
+ 13422 0
+ 0 13422
= 13565 13566
spec 18 13404 964
spec 13567 9855 13568
refl 13561
law 13570
subst 13564 13560 13405 13569 13571
+ 13422 13432
+ 13421 13565
= 13573 13574
* 7484 7714
+ 13576 11
+ 13576 0
+ 8 13578
= 13577 13579
all 13580
spec 37 13404 964
spec 13581 13403 13582
spec 13575 9855 13583
subst 13559 13561 13406 13572 13584
refl 13555
law 13586
subst 13558 13554 13406 13585 13587
+ 13422 13430
+ 9844 13565
= 13589 13590
spec 13581 70 13582
spec 13591 13547 13592
subst 13553 13555 13407 13588 13593
* 7534 0
+ 9855 13595
+ 13404 13596
+ 13422 13393
= 13598 13565
= 13393 0
+ 70 13403
+ 9855 13601
+ 9844 13421
+ 12202 13603
= 13604 0
+ 9855 13403
+ 70 13606
+ 12202 13421
+ 9844 13608
= 13609 13430
spec 12205 13403 12206
refl 13607
law 13612
subst 13610 13606 13547 13611 13613
+ 12202 13430
= 13615 13448
spec 13440 70 13441
spec 13616 13403 13617
subst 13605 13607 13548 13614 13618
= 13393 12203
= 13392 0
* 13412 0
* 13414 8
= 13623 0
+ 65 7485
+ 75 7741
= 13626 0
+ 70 7485
+ 9844 7741
= 13629 13430
refl 13628
law 13631
subst 13630 7485 13403 13485 13632
= 13626 7814
refl 13625
law 13635
subst 13634 65 70 11170 13636
subst 13627 13628 13601 13633 13637
spec 13519 0 13525
subst 13624 13625 13601 13638 13639
= 13392 70
refl 13595
law 13642
subst 13641 7534 13412 13540 13643
subst 13621 13622 13601 13640 13644
refl 13596
law 13646
subst 13620 13595 13601 13645 13647
subst 13600 13602 13548 13619 13648
refl 13597
law 13650
subst 13599 13596 13548 13649 13651
+ 0 13393
= 13394 13653
+ 12130 13596
refl 13655
law 13656
subst 13654 12130 13404 13479 13657
subst 13402 13597 13549 13652 13658
subst 13402 13549 13407 13594 13659
subst 13402 13407 13408 13546 13660
subst 13396 118 20 13401 13661
subst 13382 7534 132 13391 13662
mp 13378 13379 13663
intro 13664
mp 13375 964 13665
intro 13666
gen 13667
mp 121 964 13668
intro 13669
dne 13670
mp 13371 964 13671
intro 13672
gen 13673
mp 136 964 13674
intro 13675
dne 13676
intro 13677
intro 13678
gen 13679
gen 13680
gen 13681
gen 13682
mp 163 13367 13683
intro 13684
+ 7484 117
+ 13686 0
= 13687 138
imp 13688 89
all 13689
imp 13690 89
+ 7497 132
+ 13692 0
= 13693 13686
imp 13694 89
all 13695
imp 13696 89
+ 13686 11
= 13698 138
spec 13695 11 964
+ 13692 21
= 13701 10677
+ 13384 0
= 13701 13703
= 13701 0
+ 117 7484
+ 8 13706
+ 0 13707
+ 7534 118
+ 13384 7522
= 0 13710
= 13710 0
+ 13412 10677
+ 13414 13338
= 13714 0
+ 0 13706
+ 8 13716
spec 35 13706 10031
+ 7484 10677
+ 8 13719
+ 7497 13338
+ 20 13721
= 13722 28
= 13721 0
+ 0 13686
+ 8 13692
= 13726 11
spec 13538 117 13539
refl 13725
law 13729
subst 13727 13686 13706 13728 13730
+ 7497 11
+ 8 7736
= 13732 13733
+ 7714 11
+ 8 7748
= 13735 13736
all 13737
spec 37 7484 964
spec 13738 0 13739
spec 13734 117 13740
subst 13724 13725 13716 13731 13741
refl 13720
law 13743
subst 13723 13719 13716 13742 13744
+ 13414 0
+ 20 7736
= 13746 13747
spec 10046 7484 10047
spec 13748 10677 13749
subst 13715 13720 13717 13745 13750
subst 13715 13717 13708 13718 13751
+ 13412 118
+ 13414 7522
= 13754 13746
refl 13753
law 13756
subst 13755 118 10677 12917 13757
+ 0 7522
= 13710 13759
refl 13709
law 13761
subst 13760 7534 13412 13540 13762
subst 13712 13753 13713 13758 13763
subst 13712 13713 13708 13752 13764
subst 13711 13709 13708 13765 13762
+ 13706 16
+ 132 7497
+ 13768 10356
= 13769 0
+ 0 13412
+ 117 13771
+ 8 13414
+ 132 13773
= 13774 0
+ 117 13412
+ 0 13776
+ 132 13414
+ 8 13778
= 13779 11
spec 10431 7484 10437
refl 13777
law 13782
subst 13780 13776 13707 13781 13783
spec 10376 13412 10442
subst 13775 13777 13708 13784 13785
+ 7484 16
+ 117 13787
+ 7497 10356
+ 132 13789
= 13790 133
= 13789 0
+ 0 7534
+ 8 13384
= 13794 11
refl 13793
law 13796
subst 13795 7534 13412 13540 13797
spec 13734 8 13740
subst 13792 13793 13771 13798 13799
refl 13788
law 13801
subst 13791 13787 13771 13800 13802
+ 13768 0
+ 132 7736
= 13804 13805
spec 10467 7484 10468
spec 13806 16 13807
subst 13770 13788 13772 13803 13808
subst 13770 13772 13708 13786 13809
+ 13706 11
+ 13768 21
= 13812 13804
refl 13811
law 13814
subst 13813 11 16 10038 13815
= 13701 10502
refl 13698
law 13818
subst 13817 13686 13706 13728 13819
subst 13705 13811 13767 13816 13820
subst 13705 13767 13708 13810 13821
subst 13705 13708 13709 13766 13822
subst 13704 118 20 13401 13823
subst 13702 7534 132 13391 13824
mp 13699 13700 13825
intro 13826
mp 13697 964 13827
intro 13828
gen 13829
mp 121 964 13830
intro 13831
dne 13832
mp 13691 964 13833
intro 13834
gen 13835
mp 136 964 13836
intro 13837
dne 13838
intro 13839
intro 13840
gen 13841
gen 13842
gen 13843
gen 13844
mp 150 13685 13845
intro 13846
= 10374 20
spec 11335 11 964
+ 7484 21
= 13850 0
= 13850 16
= 0 132
= 0 13302
refl 7522
law 13855
subst 13854 7522 117 964 13856
refl 117
law 13858
subst 13853 117 7522 13857 13859
+ 0 13338
+ 13302 8
= 0 13862
= 13862 0
+ 20 7484
+ 13865 8
= 13866 0
+ 8 7600
spec 35 132 10031
+ 20 7534
= 13870 28
+ 0 7484
= 7540 13872
spec 18 132 964
spec 13873 0 13874
refl 10375
law 13876
subst 13871 133 7600 13875 13877
+ 13865 0
+ 20 7540
= 13879 13880
spec 10046 132 10047
spec 13881 0 13882
subst 13867 10375 13868 13878 13883
subst 13867 13868 13861 13869 13884
= 13862 16
spec 13873 8 13874
refl 7523
law 13888
subst 13886 7522 13338 13887 13889
subst 13864 13341 13861 13885 13890
subst 13863 7523 13861 13891 13889
+ 132 16
+ 7484 10356
= 13894 0
+ 8 13302
= 13896 11
refl 13759
law 13898
subst 13897 7522 13338 13887 13899
all 13734
spec 37 132 964
spec 13901 0 13902
spec 10434 8 13903
subst 13895 13759 13861 13900 13904
= 13850 7540
refl 10374
law 13907
subst 13906 11 16 10038 13908
subst 13851 13893 13861 13905 13909
subst 13851 13861 7523 13892 13910
subst 13852 7522 117 13860 13911
subst 13851 118 20 13401 13912
mp 13848 13849 13913
intro 13914
mp 11337 964 13915
intro 13916
gen 13917
mp 121 964 13918
intro 13919
dne 13920
mp 11834 964 13921
intro 13922
gen 13923
mp 121 964 13924
intro 13925
dne 13926
intro 13927
intro 13928
gen 13929
gen 13930
gen 13931
mp 131 13847 13932
intro 13933
= 10782 0
spec 111 1 964
= 12963 0
subst 13937 8 0 964 13125
mp 13935 13936 13938
intro 13939
intro 13940
gen 13941
gen 13942
mp 116 13934 13943
intro 13944
= 485 198
spec 105 57 964
= 0 9
subst 13948 198 227 10794 13081
subst 10780 227 198 13949 10256
mp 13946 13947 13950
intro 13951
gen 13952
mp 108 13945 13953
intro 13954
spec 100 0 964
spec 6 0 964
mp 6 13956 13957
intro 13958
gen 13959
mp 103 13955 13960
intro 13961
spec 95 1 964
mp 3 13963 10786
intro 13964
gen 13965
mp 98 13962 13966
intro 13967
spec 90 1 964
mul0 0
law 13970
mp 52 13969 13971
intro 13972
gen 13973
mp 93 13968 13974
intro 13975
* 493 8
= 13977 0
* 0 21
* 8 493
= 13980 0
+ 9843 70
+ 9855 9844
= 13983 0
+ 76 70
+ 153 9844
= 13986 11739
spec 72 0 964
spec 71 8 13988
refl 13985
law 13990
subst 13987 70 65 13989 13991
+ 0 9844
= 13983 13993
spec 71 20 13988
refl 13982
law 13996
subst 13994 9843 76 13995 13997
subst 13984 13985 83 13992 13998
* 8 118
+ 9855 65
= 14000 14001
spec 79 20 12717
spec 14002 8 14003
subst 13981 13982 83 13999 14004
* 493 0
* 0 493
= 14006 14007
spec 72 21 964
spec 14008 0 14009
subst 13978 13979 83 14005 14010
gen 14011
gen 14012
gen 14013
mp 87 13976 14014
intro 14015
* 20 13105
* 20 198
+ 75 14018
= 14017 14019
imp 78 14020
all 14021
* 8 2
* 8 1
+ 65 14024
= 14023 14025
ind 78
* 20 10782
= 14028 0
= 75 0
+ 65 1
+ 75 1
+ 75 0
= 14032 14033
= 0 11783
mul0 8
law 14036
refl 14024
law 14038
subst 14035 14024 1 14037 14039
refl 14031
law 14041
subst 14034 1 14024 14040 14042
= 0 14032
add0 65
law 14045
subst 14044 14031 65 14046 14042
subst 14030 14031 14025 14043 14047
= 14028 76
refl 14023
law 14050
subst 14049 2 0 10786 14051
subst 14029 65 14025 14048 14052
mp 14026 14027 14053
* 117 13119
= 14055 0
* 20 12
s 21
* 117 14058
= 14059 0
+ 74 20
* 117 21
+ 14062 117
= 14063 0
+ 77 20
+ 9847 153
+ 14066 117
= 14067 0
+ 76 20
+ 75 14069
+ 153 117
+ 9847 14071
= 14072 11264
* 117 9
= 0 14074
mulS 20 0
law 14076
refl 14018
law 14078
subst 14075 14018 14069 14077 14079
refl 14070
law 14081
subst 14073 14069 14018 14080 14082
+ 14066 0
+ 9847 11739
= 14084 14085
+ 11273 8
+ 14087 0
+ 11273 11
= 14088 14089
all 14090
spec 26 75 964
spec 14091 76 14092
spec 14086 20 14093
subst 14068 14070 14019 14083 14094
= 14063 10677
refl 14061
law 14097
subst 14096 74 77 964 14098
subst 14064 14065 14019 14095 14099
mulS 20 11
law 14101
subst 14060 14061 14019 14100 14102
= 14055 687
addS 8 0
law 14105
refl 14017
law 14107
subst 14104 13105 12 14106 14108
subst 14056 14057 14019 14103 14109
intro 14110
gen 14111
mp 14022 14054 14112
gen 14113
gen 14114
mp 81 14016 14115
intro 14116
* 8 198
* 198 8
= 14118 14119
imp 71 14120
all 14121
= 51 54
ind 71
= 14024 0
subst 11889 54 1 11887 11891
subst 14125 1 54 14126 13971
mp 14123 14124 14127
* 20 9
= 14129 0
+ 65 8
+ 75 20
= 14132 0
+ 70 8
* 9 20
= 0 14135
spec 68 0 964
spec 67 8 14137
refl 14119
law 14139
subst 14136 14119 14134 14138 14140
= 14132 45
refl 14131
law 14143
subst 14142 65 70 964 14144
subst 14133 14134 14119 14141 14145
mulS 8 0
law 14147
subst 14130 14131 14119 14146 14148
intro 14149
gen 14150
mp 14122 14128 14151
gen 14152
mp 73 14117 14153
intro 14154
* 9 198
+ 14118 198
= 14156 14157
imp 67 14158
all 14159
* 198 1
+ 51 1
= 14161 14162
ind 67
* 9 1
= 14165 0
+ 14024 1
= 0 14167
add0 51
law 14169
refl 14162
law 14171
subst 14168 14162 51 14170 14172
= 0 14024
refl 51
law 14175
subst 14174 51 1 13971 14176
subst 11154 51 14162 14173 14177
mul0 198
law 14179
subst 14166 1 14162 14178 14180
mp 14163 14164 14181
* 173 9
= 14183 0
+ 64 9
* 173 8
+ 14186 173
= 14187 0
+ 66 9
+ 75 8
+ 14190 173
= 14191 0
+ 66 8
s 14193
+ 14190 20
s 14195
= 14196 0
+ 14131 0
s 14198
+ 14132 8
s 14200
= 14201 0
+ 14131 198
+ 14132 9
= 14204 13107
= 0 14129
refl 14118
law 14207
subst 14206 14118 14131 14148 14208
refl 14203
law 14210
subst 14205 14131 14118 14209 14211
= 0 14204
addS 14131 0
law 14214
subst 14213 14203 14199 14215 14211
subst 14202 14203 14157 14212 14216
= 14196 198
+ 14190 0
+ 14033 8
= 14219 14220
+ 9847 8
+ 14222 0
+ 11264 8
= 14223 14224
all 14225
spec 32 65 964
spec 14226 0 14227
spec 14221 8 14228
refl 14194
law 14230
subst 14218 14193 14198 14229 14231
subst 14197 14199 14157 14217 14232
addS 66 8
law 14234
subst 14192 14194 14157 14233 14235
= 14187 13111
refl 14185
law 14238
subst 14237 64 66 964 14239
subst 14188 14189 14157 14236 14240
mulS 9 0
law 14242
subst 14184 14185 14157 14241 14243
intro 14244
gen 14245
mp 14160 14182 14246
gen 14247
mp 69 14155 14248
intro 14249
* 57 198
= 14251 198
imp 62 14252
all 14253
* 57 1
= 14255 1
ind 62
mul0 57
law 14258
mp 14256 14257 14259
* 57 9
= 14261 0
+ 61 57
+ 10057 57
= 14264 0
+ 61 1
s 14266
+ 10057 1
s 14268
= 14269 0
subst 12052 61 0 964 12054
= 14269 198
add0 61
law 14273
refl 14267
law 14275
subst 14272 14266 61 14274 14276
subst 14270 12042 198 14271 14277
addS 61 1
law 14279
subst 14265 14267 198 14278 14280
mulS 57 0
law 14282
subst 14262 14263 198 14281 14283
intro 14284
gen 14285
mp 14254 14260 14286
mp 63 14250 14287
intro 14288
= 11838 0
+ 51 0
+ 14024 8
= 14292 0
= 14292 16
refl 14291
law 14295
subst 14294 51 1 13971 14296
subst 14293 5 0 13957 14297
mulS 0 1
law 14299
subst 14290 14291 0 14298 14300
gen 14301
mp 60 14289 14302
intro 14303
* 1 198
= 14305 1
imp 55 14306
all 14307
= 221 1
ind 55
mp 14309 14310 12853
* 1 9
= 14312 0
+ 54 1
+ 11888 1
= 14315 0
add0 54
law 14317
subst 14316 54 1 964 14318
mulS 1 0
law 14320
subst 14313 14314 1 14319 14321
intro 14322
gen 14323
mp 14308 14311 14324
mp 56 14304 14325
intro 14326
gen 13971
mp 53 14327 14328
intro 14329
= 118 28
= 117 20
imp 14331 14332
= 133 11
= 132 8
imp 14334 14335
all 14336
spec 43 20 964
spec 14337 8 14338
spec 14333 0 14339
= 140 0
= 10417 0
spec 17 8 10255
subst 14342 16 11 14343 964
subst 14341 45 11 14344 10680
mp 39 14340 14345
intro 14346
gen 14347
gen 14348
gen 14349
mp 50 14330 14350
intro 14351
+ 20 198
= 14353 13105
imp 14354 40
imp 41 14355
all 14356
= 10782 2
imp 14358 109
ind 41
subst 13937 2 0 10786 964
subst 11211 10782 0 14361 13128
intro 14362
mp 14359 14360 14363
= 13204 12
inj 28 11
law 14366
+ 117 9
= 14368 0
subst 14369 13105 12 14106 964
= 0 14368
addS 20 0
law 14372
refl 14353
law 14374
subst 14371 14353 13204 14373 14375
subst 13207 14353 12 14370 14376
mp 14365 14367 14377
mp 39 964 14378
intro 14379
intro 14380
gen 14381
mp 14357 14364 14382
gen 14383
gen 14384
mp 44 14352 14385
intro 14386
+ 117 21
= 14388 0
+ 493 8
= 14390 0
+ 10356 0
+ 7590 0
= 14393 10372
spec 10046 20 10047
spec 14394 0 14395
= 14390 16
spec 10678 8 10679
refl 22
law 14399
subst 14397 21 10356 14398 14400
subst 14391 14392 34 14396 14401
= 0 14390
+ 493 0
= 14404 10371
spec 10480 8 10481
spec 14405 0 14406
subst 14403 22 23 14407 14400
subst 14389 22 34 14402 14408
gen 14409
gen 14410
gen 14411
mp 38 14387 14412
intro 14413
+ 20 16
+ 140 20
= 0 14416
spec 10480 0 10481
spec 10045 8 14418
refl 29
law 14420
subst 14417 29 14415 14419 14421
= 14388 118
refl 23
law 14424
subst 14423 11 16 10038 14425
subst 14389 14415 29 14422 14426
subst 14391 23 29 14427 14407
gen 14428
gen 14429
gen 14430
mp 33 14414 14431
intro 14432
+ 21 198
+ 20 13105
= 14434 14435
imp 24 14436
all 14437
+ 11 1
+ 8 2
= 14439 14440
ind 24
+ 21 1
= 14443 0
= 21 28
= 0 10782
refl 2
law 14447
subst 14446 2 0 10786 14448
refl 11
law 14450
subst 14445 0 2 14449 14451
add0 11
law 14453
subst 14444 11 14440 14452 14454
mp 14441 14442 14455
+ 493 9
= 14457 0
s 22
s 14390
= 14460 0
s 23
s 14388
= 14463 0
+ 20 12
+ 117 14058
= 14466 118
= 0 13119
subst 14468 13105 12 14106 13177
refl 14465
law 14470
subst 14467 12 13105 14469 14471
= 0 14466
addS 20 11
law 14474
subst 14473 14465 14462 14475 14471
subst 14464 14465 14435 14472 14476
= 14460 198
refl 14459
law 14479
subst 14478 22 23 964 14480
subst 14461 14462 14435 14477 14481
addS 21 0
law 14483
subst 14458 14459 14435 14482 14484
intro 14485
gen 14486
mp 14438 14456 14487
gen 14488
gen 14489
mp 27 14433 14490
intro 14491
+ 198 8
= 13105 14493
imp 17 14494
all 14495
= 2 5
ind 17
= 0 7524
refl 5
law 14500
subst 14499 5 0 13957 14501
subst 13935 0 5 14502 10786
mp 14497 14498 14503
= 14058 0
s 16
+ 9 20
= 0 14507
spec 14 0 964
spec 13 8 14509
refl 14493
law 14511
subst 14508 14493 14506 14510 14512
= 14058 198
refl 12
law 14515
subst 14514 11 16 964 14516
subst 14505 14506 14493 14513 14517
subst 13120 12 14493 14518 14106
intro 14519
gen 14520
mp 14496 14504 14521
gen 14522
mp 19 14492 14523
intro 14524
+ 9 198
s 13105
= 14526 14527
imp 13 14528
all 14529
+ 198 1
= 14531 10781
ind 13
+ 9 1
= 14534 0
subst 13058 0 2 14449 13081
add0 198
law 14537
subst 14535 198 10781 14536 14538
mp 14532 14533 14539
+ 173 9
= 14541 0
s 10
s 13121
= 14544 0
s 12
s 14058
= 14547 198
refl 14546
law 14549
subst 14548 12 13105 14469 14550
= 14544 198
refl 14543
law 14553
subst 14552 10 12 964 14554
subst 14545 14546 14527 14551 14555
addS 9 0
law 14557
subst 14542 14543 14527 14556 14558
intro 14559
gen 14560
mp 14530 14540 14561
gen 14562
mp 15 14525 14563
intro 14564
+ 1 198
= 14566 198
imp 6 14567
all 14568
= 4511 1
ind 6
mp 14570 14571 4519
+ 1 9
= 14573 0
s 5
s 7524
= 14576 198
refl 14575
law 14578
subst 14577 5 0 964 14579
addS 1 0
law 14581
subst 14574 14575 198 14580 14582
intro 14583
gen 14584
mp 14569 14572 14585
mp 7 14565 14586
intro 14587
gen 10786
mp 4 14588 14589"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + (Nat.succ 0))) + 0)) + 0)) + (Nat.succ 0))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + (Nat.succ 0))) + 0)) + 0)) + (Nat.succ 0))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + (Nat.succ 0))) + 0)) + 0)) + (Nat.succ 0)))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + (Nat.succ 0))) + 0)) + 0)) + (Nat.succ 0)))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + (Nat.succ 0))) + 0)) + 0)) + (Nat.succ 0)))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + (Nat.succ 0))) + 0)) + 0)) + (Nat.succ 0))))))) :=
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
