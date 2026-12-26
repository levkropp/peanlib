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
s 2
s 5
s 6
s 7
s 8
s 9
s 10
s 11
s 12
s 13
s 14
s 15
s 16
s 17
s 18
s 19
s 20
= 4 21
bot
imp 22 23
all 24
imp 25 23
v n1
* 27 3
= 28 21
imp 29 23
all 30
imp 31 23
= 3 1
imp 33 23
= 3 21
imp 34 35
imp 32 36
all 37
imp 38 23
imp 26 39
imp 40 23"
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
= 59 0
bot
imp 82 83
all 84
imp 85 83
all 86
= 8 5
imp 88 83
all 89
imp 90 83
all 91
= 2 5
imp 93 83
all 94
imp 95 83
all 96
= 8 6
imp 98 83
all 99
imp 100 83
all 101
= 5 1
= 25 5
imp 104 83
all 105
imp 106 83
imp 103 107
all 108
all 109
v n3
+ 111 1
= 112 17
imp 113 83
all 114
imp 115 83
= 112 5
imp 117 83
all 118
imp 119 83
imp 107 120
imp 116 121
all 122
all 123
all 124
v n4
+ 126 1
= 127 111
imp 128 83
all 129
imp 130 83
+ 126 17
+ 132 1
+ 111 5
= 133 134
imp 135 83
all 136
imp 137 83
imp 107 138
imp 131 139
all 140
all 141
all 142
all 143
* 126 17
+ 145 1
* 111 5
= 146 147
imp 148 83
all 149
imp 150 83
imp 107 151
imp 131 152
all 153
all 154
all 155
all 156
+ 134 1
= 158 18
imp 159 83
all 160
imp 161 83
imp 162 116
all 163
all 164
all 165
s 17
+ 167 1
= 168 6
imp 169 83
all 170
imp 171 83
imp 107 172
all 173
all 174
= 7 5
imp 176 83
all 177
imp 178 83
imp 179 83
all 180
= 168 5
imp 182 83
all 183
imp 184 83
imp 103 83
imp 185 186
all 187
all 188
= 1 0
imp 190 83
s 1
= 5 192
imp 193 83
all 194
imp 195 83
imp 191 196
all 197
imp 107 83
= 8 17
imp 200 83
all 201
imp 202 83
imp 199 203
all 204
all 205
imp 186 185
imp 107 207
all 208
all 209
imp 203 103
imp 107 211
all 212
all 213
* 0 0
+ 215 1
= 216 0
imp 217 83
all 218
imp 219 83
+ 51 1
* 51 51
= 221 222
imp 223 83
all 224
imp 225 83
imp 226 83
imp 220 227
imp 228 83
= 7 17
imp 230 83
all 231
imp 232 83
imp 199 233
all 234
all 235
imp 185 83
imp 237 203
all 238
all 239
* 5 5
s 241
+ 242 1
* 6 6
= 243 244
imp 245 83
all 246
imp 247 83
all 248
+ 241 1
= 250 241
imp 251 83
all 252
imp 253 83
imp 248 83
imp 254 255
imp 256 83
all 257
= 250 17
imp 259 83
all 260
imp 261 83
= 168 244
imp 263 83
all 264
imp 265 83
imp 266 83
imp 262 267
imp 268 83
s 111
= 250 270
imp 271 83
all 272
imp 273 83
s 270
+ 275 1
= 276 244
imp 277 83
all 278
imp 279 83
imp 280 83
imp 274 281
imp 282 83
imp 283 83
all 284
imp 285 83
imp 269 286
all 287
all 288
imp 269 83
all 290
imp 291 83
all 292
= 70 5
imp 294 83
all 295
imp 296 83
= 5 51
imp 298 83
s 51
+ 300 1
= 301 5
imp 302 83
all 303
imp 304 83
= 59 17
imp 306 83
all 307
imp 308 83
= 1 51
imp 310 83
= 1 5
imp 311 312
imp 309 313
all 314
imp 315 83
imp 305 316
imp 317 83
imp 318 83
imp 186 319
imp 299 320
imp 297 321
all 322
all 323
= 301 17
imp 325 83
all 326
imp 327 83
imp 185 319
imp 328 329
imp 297 330
all 331
all 332
s 126
+ 334 1
= 335 111
imp 336 83
all 337
imp 338 83
= 221 17
imp 340 83
all 341
imp 342 83
s 145
+ 344 1
= 345 147
imp 346 83
all 347
imp 348 83
imp 107 349
imp 343 350
imp 339 351
all 352
all 353
all 354
all 355
= 7 241
imp 357 83
all 358
imp 359 83
imp 305 360
all 361
imp 269 233
imp 328 363
all 364
all 365
all 363
imp 305 367
all 368
imp 312 83
imp 370 83
imp 311 371
imp 372 83
imp 373 83
imp 309 374
imp 375 83
imp 376 83
all 377
imp 378 83
imp 319 379
imp 305 380
all 381
= 48 5
imp 383 83
all 384
imp 385 83
imp 386 190
all 387
= 5 0
imp 389 83
imp 191 390
imp 297 391
all 392
all 393
= 221 5
imp 395 83
all 396
imp 397 83
= 25 69
imp 399 83
all 400
imp 401 83
imp 398 402
all 403
all 404
imp 191 107
imp 297 406
all 407
all 408
imp 233 83
imp 305 410
imp 411 83
imp 412 83
imp 309 413
imp 414 83
imp 415 83
all 416
imp 417 83
imp 319 418
imp 305 419
all 420
* 17 17
+ 422 1
= 423 111
imp 424 83
all 425
imp 426 83
= 250 111
imp 428 83
all 429
imp 430 83
+ 270 1
= 432 244
imp 433 83
all 434
imp 435 83
imp 436 83
imp 431 437
imp 438 83
imp 439 107
imp 427 440
all 441
all 442
all 443
all 440
imp 309 83
imp 445 446
imp 305 447
all 448
imp 449 83
imp 305 450
imp 451 83
imp 318 452
imp 452 318
imp 454 83
imp 453 455
imp 456 83
all 457
= 59 111
imp 459 83
all 460
imp 461 83
imp 462 83
imp 203 463
imp 305 464
all 465
= 1 17
imp 311 467
imp 462 468
all 469
imp 470 83
imp 328 471
imp 472 83
imp 466 473
imp 266 474
imp 328 475
all 476
all 477
= 8 0
imp 479 83
all 480
imp 481 83
imp 482 190
all 483
* 111 1
= 485 17
imp 486 83
all 487
imp 488 83
= 485 18
imp 490 83
all 491
imp 492 83
= 485 5
imp 494 83
all 495
imp 496 83
imp 493 497
imp 489 498
all 499
all 500
all 501
s 300
s 503
= 8 504
imp 505 83
all 506
imp 507 83
s 504
s 509
s 510
s 511
s 512
s 513
s 514
s 515
s 516
s 517
s 518
s 519
s 520
s 521
s 522
= 59 523
imp 524 83
all 525
imp 526 83
imp 527 83
imp 508 528
imp 305 529
all 530
s 523
+ 532 1
* 509 509
= 533 534
imp 535 83
all 536
imp 537 83
= 301 523
imp 539 83
all 540
imp 541 83
= 533 244
imp 543 83
all 544
imp 545 83
imp 203 528
imp 305 547
all 548
= 1 523
imp 311 550
imp 527 551
all 552
imp 553 83
imp 542 554
imp 555 83
imp 549 556
imp 546 557
imp 542 558
hyp
spec 477 523 560
spec 559 504 561
+ 300 521
= 563 523
spec 540 521 560
= 563 1
+ 51 51
+ 51 567
+ 51 568
+ 51 569
+ 51 570
+ 51 571
+ 51 572
+ 51 573
+ 51 574
+ 51 575
+ 51 576
+ 51 577
+ 51 578
+ 51 579
+ 51 580
+ 51 581
+ 51 582
+ 51 583
= 523 1
+ 583 51
= 586 1
+ 582 51
+ 51 588
= 589 221
= 588 1
+ 581 51
+ 51 592
= 593 221
= 592 1
+ 580 51
+ 51 596
= 597 221
= 596 1
+ 579 51
+ 51 600
= 601 221
= 600 1
+ 578 51
+ 51 604
= 605 221
= 604 1
+ 577 51
+ 51 608
= 609 221
= 608 1
+ 576 51
+ 51 612
= 613 221
= 612 1
+ 575 51
+ 51 616
= 617 221
= 616 1
+ 574 51
+ 51 620
= 621 221
= 620 1
+ 573 51
+ 51 624
= 625 221
= 624 1
+ 572 51
+ 51 628
= 629 221
= 628 1
+ 571 51
+ 51 632
= 633 221
= 632 1
+ 570 51
+ 51 636
= 637 221
= 636 1
+ 569 51
+ 51 640
= 641 221
= 640 1
+ 568 51
+ 51 644
= 645 221
= 644 1
+ 567 51
+ 51 648
= 649 221
+ 567 1
+ 51 221
= 651 652
+ 51 5
+ 654 1
+ 51 8
= 655 656
all 657
spec 23 51 560
spec 658 51 659
spec 653 51 660
refl 649
law 662
subst 650 648 568 661 663
+ 568 1
+ 51 651
= 665 666
spec 658 567 659
spec 667 51 668
subst 647 649 569 664 669
refl 645
law 671
subst 646 644 569 670 672
+ 569 1
+ 51 665
= 674 675
spec 658 568 659
spec 676 51 677
subst 643 645 570 673 678
refl 641
law 680
subst 642 640 570 679 681
+ 570 1
+ 51 674
= 683 684
spec 658 569 659
spec 685 51 686
subst 639 641 571 682 687
refl 637
law 689
subst 638 636 571 688 690
+ 571 1
+ 51 683
= 692 693
spec 658 570 659
spec 694 51 695
subst 635 637 572 691 696
refl 633
law 698
subst 634 632 572 697 699
+ 572 1
+ 51 692
= 701 702
spec 658 571 659
spec 703 51 704
subst 631 633 573 700 705
refl 629
law 707
subst 630 628 573 706 708
+ 573 1
+ 51 701
= 710 711
spec 658 572 659
spec 712 51 713
subst 627 629 574 709 714
refl 625
law 716
subst 626 624 574 715 717
+ 574 1
+ 51 710
= 719 720
spec 658 573 659
spec 721 51 722
subst 623 625 575 718 723
refl 621
law 725
subst 622 620 575 724 726
+ 575 1
+ 51 719
= 728 729
spec 658 574 659
spec 730 51 731
subst 619 621 576 727 732
refl 617
law 734
subst 618 616 576 733 735
+ 576 1
+ 51 728
= 737 738
spec 658 575 659
spec 739 51 740
subst 615 617 577 736 741
refl 613
law 743
subst 614 612 577 742 744
+ 577 1
+ 51 737
= 746 747
spec 658 576 659
spec 748 51 749
subst 611 613 578 745 750
refl 609
law 752
subst 610 608 578 751 753
+ 578 1
+ 51 746
= 755 756
spec 658 577 659
spec 757 51 758
subst 607 609 579 754 759
refl 605
law 761
subst 606 604 579 760 762
+ 579 1
+ 51 755
= 764 765
spec 658 578 659
spec 766 51 767
subst 603 605 580 763 768
refl 601
law 770
subst 602 600 580 769 771
+ 580 1
+ 51 764
= 773 774
spec 658 579 659
spec 775 51 776
subst 599 601 581 772 777
refl 597
law 779
subst 598 596 581 778 780
+ 581 1
+ 51 773
= 782 783
spec 658 580 659
spec 784 51 785
subst 595 597 582 781 786
refl 593
law 788
subst 594 592 582 787 789
+ 582 1
+ 51 782
= 791 792
spec 658 581 659
spec 793 51 794
subst 591 593 583 790 795
refl 589
law 797
subst 590 588 583 796 798
+ 583 1
+ 51 791
= 800 801
spec 658 582 659
spec 802 51 803
subst 587 589 584 799 804
s 583
= 1 586
+ 583 0
s 808
= 809 192
add0 583
law 811
refl 809
law 813
subst 810 808 583 812 814
addS 583 0
law 816
subst 587 809 806 815 817
refl 586
law 819
subst 807 586 806 818 820
= 523 192
= 522 1
s 582
= 1 588
+ 582 0
s 826
= 827 192
add0 582
law 829
refl 827
law 831
subst 828 826 582 830 832
addS 582 0
law 834
subst 591 827 824 833 835
refl 588
law 837
subst 825 588 824 836 838
= 522 192
= 521 1
s 581
= 1 592
+ 581 0
s 844
= 845 192
add0 581
law 847
refl 845
law 849
subst 846 844 581 848 850
addS 581 0
law 852
subst 595 845 842 851 853
refl 592
law 855
subst 843 592 842 854 856
= 521 192
= 520 1
s 580
= 1 596
+ 580 0
s 862
= 863 192
add0 580
law 865
refl 863
law 867
subst 864 862 580 866 868
addS 580 0
law 870
subst 599 863 860 869 871
refl 596
law 873
subst 861 596 860 872 874
= 520 192
= 519 1
s 579
= 1 600
+ 579 0
s 880
= 881 192
add0 579
law 883
refl 881
law 885
subst 882 880 579 884 886
addS 579 0
law 888
subst 603 881 878 887 889
refl 600
law 891
subst 879 600 878 890 892
= 519 192
= 518 1
s 578
= 1 604
+ 578 0
s 898
= 899 192
add0 578
law 901
refl 899
law 903
subst 900 898 578 902 904
addS 578 0
law 906
subst 607 899 896 905 907
refl 604
law 909
subst 897 604 896 908 910
= 518 192
= 517 1
s 577
= 1 608
+ 577 0
s 916
= 917 192
add0 577
law 919
refl 917
law 921
subst 918 916 577 920 922
addS 577 0
law 924
subst 611 917 914 923 925
refl 608
law 927
subst 915 608 914 926 928
= 517 192
= 516 1
s 576
= 1 612
+ 576 0
s 934
= 935 192
add0 576
law 937
refl 935
law 939
subst 936 934 576 938 940
addS 576 0
law 942
subst 615 935 932 941 943
refl 612
law 945
subst 933 612 932 944 946
= 516 192
= 515 1
s 575
= 1 616
+ 575 0
s 952
= 953 192
add0 575
law 955
refl 953
law 957
subst 954 952 575 956 958
addS 575 0
law 960
subst 619 953 950 959 961
refl 616
law 963
subst 951 616 950 962 964
= 515 192
= 514 1
s 574
= 1 620
+ 574 0
s 970
= 971 192
add0 574
law 973
refl 971
law 975
subst 972 970 574 974 976
addS 574 0
law 978
subst 623 971 968 977 979
refl 620
law 981
subst 969 620 968 980 982
= 514 192
= 513 1
s 573
= 1 624
+ 573 0
s 988
= 989 192
add0 573
law 991
refl 989
law 993
subst 990 988 573 992 994
addS 573 0
law 996
subst 627 989 986 995 997
refl 624
law 999
subst 987 624 986 998 1000
= 513 192
= 512 1
s 572
= 1 628
+ 572 0
s 1006
= 1007 192
add0 572
law 1009
refl 1007
law 1011
subst 1008 1006 572 1010 1012
addS 572 0
law 1014
subst 631 1007 1004 1013 1015
refl 628
law 1017
subst 1005 628 1004 1016 1018
= 512 192
= 511 1
s 571
= 1 632
+ 571 0
s 1024
= 1025 192
add0 571
law 1027
refl 1025
law 1029
subst 1026 1024 571 1028 1030
addS 571 0
law 1032
subst 635 1025 1022 1031 1033
refl 632
law 1035
subst 1023 632 1022 1034 1036
= 511 192
= 510 1
s 570
= 1 636
+ 570 0
s 1042
= 1043 192
add0 570
law 1045
refl 1043
law 1047
subst 1044 1042 570 1046 1048
addS 570 0
law 1050
subst 639 1043 1040 1049 1051
refl 636
law 1053
subst 1041 636 1040 1052 1054
= 510 192
= 509 1
s 569
= 1 640
+ 569 0
s 1060
= 1061 192
add0 569
law 1063
refl 1061
law 1065
subst 1062 1060 569 1064 1066
addS 569 0
law 1068
subst 643 1061 1058 1067 1069
refl 640
law 1071
subst 1059 640 1058 1070 1072
= 509 192
= 504 1
s 568
= 1 644
+ 568 0
s 1078
= 1079 192
add0 568
law 1081
refl 1079
law 1083
subst 1080 1078 568 1082 1084
addS 568 0
law 1086
subst 647 1079 1076 1085 1087
refl 644
law 1089
subst 1077 644 1076 1088 1090
= 504 192
= 503 1
s 567
= 1 648
= 648 1
+ 567 0
s 1097
= 1098 192
add0 567
law 1100
refl 1098
law 1102
subst 1099 1097 567 1101 1103
addS 567 0
law 1105
subst 1096 1098 1094 1104 1106
refl 648
law 1108
subst 1095 648 1094 1107 1109
= 503 192
= 1 567
= 567 1
+ 51 0
s 1114
= 1115 192
add0 51
law 1117
refl 1115
law 1119
subst 1116 1114 51 1118 1120
addS 51 0
law 1122
subst 1113 1115 300 1121 1123
refl 567
law 1125
subst 1112 567 300 1124 1126
refl 503
law 1128
subst 1111 300 567 1127 1129
subst 1093 1094 648 1110 1130
subst 1093 648 568 661 1131
refl 504
law 1133
subst 1092 503 568 1132 1134
subst 1075 1076 644 1091 1135
subst 1075 644 569 670 1136
refl 509
law 1138
subst 1074 504 569 1137 1139
subst 1057 1058 640 1073 1140
subst 1057 640 570 679 1141
refl 510
law 1143
subst 1056 509 570 1142 1144
subst 1039 1040 636 1055 1145
subst 1039 636 571 688 1146
refl 511
law 1148
subst 1038 510 571 1147 1149
subst 1021 1022 632 1037 1150
subst 1021 632 572 697 1151
refl 512
law 1153
subst 1020 511 572 1152 1154
subst 1003 1004 628 1019 1155
subst 1003 628 573 706 1156
refl 513
law 1158
subst 1002 512 573 1157 1159
subst 985 986 624 1001 1160
subst 985 624 574 715 1161
refl 514
law 1163
subst 984 513 574 1162 1164
subst 967 968 620 983 1165
subst 967 620 575 724 1166
refl 515
law 1168
subst 966 514 575 1167 1169
subst 949 950 616 965 1170
subst 949 616 576 733 1171
refl 516
law 1173
subst 948 515 576 1172 1174
subst 931 932 612 947 1175
subst 931 612 577 742 1176
refl 517
law 1178
subst 930 516 577 1177 1179
subst 913 914 608 929 1180
subst 913 608 578 751 1181
refl 518
law 1183
subst 912 517 578 1182 1184
subst 895 896 604 911 1185
subst 895 604 579 760 1186
refl 519
law 1188
subst 894 518 579 1187 1189
subst 877 878 600 893 1190
subst 877 600 580 769 1191
refl 520
law 1193
subst 876 519 580 1192 1194
subst 859 860 596 875 1195
subst 859 596 581 778 1196
refl 521
law 1198
subst 858 520 581 1197 1199
subst 841 842 592 857 1200
subst 841 592 582 787 1201
refl 522
law 1203
subst 840 521 582 1202 1204
subst 823 824 588 839 1205
subst 823 588 583 796 1206
refl 523
law 1208
subst 822 522 583 1207 1209
subst 585 806 586 821 1210
subst 585 586 584 805 1211
subst 550 523 584 1212 1209
+ 567 582
spec 653 582 660
+ 567 521
= 1216 651
refl 1216
law 1218
subst 1217 521 582 1202 1219
+ 1 521
= 563 1221
refl 563
law 1223
subst 1222 300 567 1127 1224
subst 566 1216 1214 1220 1225
subst 566 1214 584 1215 1226
subst 566 584 523 1213 1227
mp 564 565 1228
intro 1229
mp 542 562 1230
+ 532 509
= 1232 534
spec 536 509 560
= 1232 1
+ 51 584
+ 51 1236
+ 51 1237
+ 51 1238
+ 51 1239
+ 51 1240
= 1 534
= 534 1
* 570 570
= 1244 1
+ 570 1236
= 1246 1
+ 569 1236
+ 51 1248
= 1249 221
= 1248 1
+ 568 1236
+ 51 1252
= 1253 221
= 1252 1
+ 567 1236
+ 51 1256
= 1257 221
spec 653 1236 660
refl 1257
law 1260
subst 1258 1256 1238 1259 1261
spec 667 1236 668
subst 1255 1257 1239 1262 1263
refl 1253
law 1265
subst 1254 1252 1239 1264 1266
spec 676 1236 677
subst 1251 1253 1240 1267 1268
refl 1249
law 1270
subst 1250 1248 1240 1269 1271
spec 685 1236 686
subst 1247 1249 1241 1272 1273
* 51 570
* 569 570
+ 1275 1276
= 1277 1
+ 570 1276
= 1279 683
= 1276 1
+ 570 580
= 1282 1
+ 569 580
+ 51 1284
= 1285 221
= 1284 1
+ 568 580
+ 51 1288
= 1289 221
= 1288 1
+ 567 580
+ 51 1292
= 1293 221
spec 653 580 660
refl 1293
law 1296
subst 1294 1292 582 1295 1297
spec 667 580 668
subst 1291 1293 583 1298 1299
refl 1289
law 1301
subst 1290 1288 583 1300 1302
spec 676 580 677
subst 1287 1289 584 1303 1304
refl 1285
law 1306
subst 1286 1284 584 1305 1307
spec 685 580 686
subst 1283 1285 1236 1308 1309
* 568 570
+ 1275 1311
= 1312 1
+ 570 1311
= 1314 683
= 1311 1
+ 570 575
= 1317 1
+ 569 575
+ 51 1319
= 1320 221
= 1319 1
+ 568 575
+ 51 1323
= 1324 221
= 1323 1
+ 567 575
+ 51 1327
= 1328 221
spec 653 575 660
refl 1328
law 1331
subst 1329 1327 577 1330 1332
spec 667 575 668
subst 1326 1328 578 1333 1334
refl 1324
law 1336
subst 1325 1323 578 1335 1337
spec 676 575 677
subst 1322 1324 579 1338 1339
refl 1320
law 1341
subst 1321 1319 579 1340 1342
spec 685 575 686
subst 1318 1320 580 1343 1344
* 567 570
+ 1275 1346
= 1347 1
+ 570 1346
= 1349 683
= 1346 1
+ 570 570
= 1352 1
+ 569 570
+ 51 1354
= 1355 221
= 1354 1
+ 568 570
+ 51 1358
= 1359 221
= 1358 1
+ 567 570
+ 51 1362
= 1363 221
spec 653 570 660
refl 1363
law 1366
subst 1364 1362 572 1365 1367
spec 667 570 668
subst 1361 1363 573 1368 1369
refl 1359
law 1371
subst 1360 1358 573 1370 1372
spec 676 570 677
subst 1357 1359 574 1373 1374
refl 1355
law 1376
subst 1356 1354 574 1375 1377
spec 685 570 686
subst 1353 1355 575 1378 1379
+ 1275 1275
= 1381 1
+ 570 1275
= 1383 683
= 1275 1
* 51 569
+ 222 1386
= 1387 1
+ 51 1386
= 1389 221
= 1386 1
* 51 568
+ 222 1392
= 1393 1
+ 51 1392
= 1395 221
= 1392 1
* 51 567
+ 222 1398
= 1399 1
+ 51 1398
= 1401 221
= 1398 1
+ 222 222
= 1404 1
+ 51 222
= 1406 221
spec 56 51 560
refl 1406
law 1409
subst 1407 222 51 1408 1410
+ 1 222
= 1404 1412
refl 1404
law 1414
subst 1413 222 51 1408 1415
subst 1405 1406 567 1411 1416
* 51 221
+ 222 55
= 1418 1419
* 51 8
* 51 5
+ 1422 55
= 1421 1423
all 1424
spec 74 51 560
spec 1425 51 1426
spec 1420 51 1427
subst 1403 1404 567 1417 1428
refl 1401
law 1430
subst 1402 1398 567 1429 1431
+ 1 1398
= 1399 1433
refl 1399
law 1435
subst 1434 222 51 1408 1436
subst 1400 1401 568 1432 1437
spec 1420 567 1427
subst 1397 1399 568 1438 1439
refl 1395
law 1441
subst 1396 1392 568 1440 1442
+ 1 1392
= 1393 1444
refl 1393
law 1446
subst 1445 222 51 1408 1447
subst 1394 1395 569 1443 1448
spec 1420 568 1427
subst 1391 1393 569 1449 1450
refl 1389
law 1452
subst 1390 1386 569 1451 1453
+ 1 1386
= 1387 1455
refl 1387
law 1457
subst 1456 222 51 1408 1458
subst 1388 1389 570 1454 1459
spec 1420 569 1427
subst 1385 1387 570 1460 1461
refl 1383
law 1463
subst 1384 1275 570 1462 1464
+ 1 1275
= 1381 1466
refl 1381
law 1468
subst 1467 1275 570 1462 1469
subst 1382 1383 1352 1465 1470
* 567 1
+ 55 55
= 1472 1473
* 654 1
+ 55 59
= 1475 1476
all 1477
spec 80 51 560
spec 1478 51 1479
spec 1474 570 1480
subst 1351 1381 1352 1471 1481
subst 1351 1352 575 1380 1482
refl 1349
law 1484
subst 1350 1346 575 1483 1485
+ 1 1346
= 1347 1487
refl 1347
law 1489
subst 1488 1275 570 1462 1490
subst 1348 1349 1317 1486 1491
* 568 1
+ 55 1472
= 1493 1494
spec 1478 567 1479
spec 1495 570 1496
subst 1316 1347 1317 1492 1497
subst 1316 1317 580 1345 1498
refl 1314
law 1500
subst 1315 1311 580 1499 1501
+ 1 1311
= 1312 1503
refl 1312
law 1505
subst 1504 1275 570 1462 1506
subst 1313 1314 1282 1502 1507
* 569 1
+ 55 1493
= 1509 1510
spec 1478 568 1479
spec 1511 570 1512
subst 1281 1312 1282 1508 1513
subst 1281 1282 1236 1310 1514
refl 1279
law 1516
subst 1280 1276 1236 1515 1517
+ 1 1276
= 1277 1519
refl 1277
law 1521
subst 1520 1275 570 1462 1522
subst 1278 1279 1246 1518 1523
* 570 1
+ 55 1509
= 1525 1526
spec 1478 569 1479
spec 1527 570 1528
subst 1245 1277 1246 1524 1529
subst 1245 1246 1241 1274 1530
* 570 509
= 1532 1525
refl 1532
law 1534
subst 1533 509 570 1142 1535
* 1 509
= 534 1537
refl 534
law 1539
subst 1538 509 570 1142 1540
subst 1243 1532 1244 1536 1541
subst 1243 1244 1241 1531 1542
subst 1242 534 1241 1543 1540
+ 1236 570
= 1545 1
+ 584 570
+ 51 1547
= 1548 221
= 1547 1
+ 583 570
+ 51 1551
= 1552 221
= 1551 1
+ 582 570
+ 51 1555
= 1556 221
= 1555 1
+ 581 570
+ 51 1559
= 1560 221
= 1559 1
+ 580 570
+ 51 1563
= 1564 221
= 1563 1
+ 579 570
+ 51 1567
= 1568 221
= 1567 1
+ 578 570
+ 51 1571
= 1572 221
= 1571 1
+ 577 570
+ 51 1575
= 1576 221
= 1575 1
+ 576 570
+ 51 1579
= 1580 221
= 1579 1
+ 575 570
+ 51 1583
= 1584 221
= 1583 1
+ 574 570
+ 51 1587
= 1588 221
= 1587 1
+ 573 570
+ 51 1591
= 1592 221
= 1591 1
+ 572 570
+ 51 1595
= 1596 221
= 1595 1
+ 571 570
+ 51 1599
= 1600 221
= 1599 1
+ 51 1352
= 1603 221
refl 1603
law 1605
subst 1604 1352 575 1380 1606
spec 694 570 695
subst 1602 1603 576 1607 1608
refl 1600
law 1610
subst 1601 1599 576 1609 1611
spec 703 570 704
subst 1598 1600 577 1612 1613
refl 1596
law 1615
subst 1597 1595 577 1614 1616
spec 712 570 713
subst 1594 1596 578 1617 1618
refl 1592
law 1620
subst 1593 1591 578 1619 1621
spec 721 570 722
subst 1590 1592 579 1622 1623
refl 1588
law 1625
subst 1589 1587 579 1624 1626
spec 730 570 731
subst 1586 1588 580 1627 1628
refl 1584
law 1630
subst 1585 1583 580 1629 1631
spec 739 570 740
subst 1582 1584 581 1632 1633
refl 1580
law 1635
subst 1581 1579 581 1634 1636
spec 748 570 749
subst 1578 1580 582 1637 1638
refl 1576
law 1640
subst 1577 1575 582 1639 1641
spec 757 570 758
subst 1574 1576 583 1642 1643
refl 1572
law 1645
subst 1573 1571 583 1644 1646
spec 766 570 767
subst 1570 1572 584 1647 1648
refl 1568
law 1650
subst 1569 1567 584 1649 1651
spec 775 570 776
subst 1566 1568 1236 1652 1653
refl 1564
law 1655
subst 1565 1563 1236 1654 1656
spec 784 570 785
subst 1562 1564 1237 1657 1658
refl 1560
law 1660
subst 1561 1559 1237 1659 1661
spec 793 570 794
subst 1558 1560 1238 1662 1663
refl 1556
law 1665
subst 1557 1555 1238 1664 1666
spec 802 570 803
subst 1554 1556 1239 1667 1668
refl 1552
law 1670
subst 1553 1551 1239 1669 1671
+ 584 1
+ 51 800
= 1673 1674
spec 658 583 659
spec 1675 570 1676
subst 1550 1552 1240 1672 1677
refl 1548
law 1679
subst 1549 1547 1240 1678 1680
+ 1236 1
+ 51 1673
= 1682 1683
spec 658 584 659
spec 1684 570 1685
subst 1546 1548 1241 1681 1686
+ 1236 509
= 1688 1682
refl 1688
law 1690
subst 1689 509 570 1142 1691
+ 1 509
= 1232 1693
= 532 1
+ 584 51
= 1696 1
+ 51 586
= 1698 221
refl 1698
law 1700
subst 1699 586 584 805 1701
spec 1675 51 1676
subst 1697 1698 1236 1702 1703
s 584
= 1 1696
+ 584 0
s 1707
= 1708 192
add0 584
law 1710
refl 1708
law 1712
subst 1709 1707 584 1711 1713
addS 584 0
law 1715
subst 1697 1708 1705 1714 1716
refl 1696
law 1718
subst 1706 1696 1705 1717 1719
= 532 192
refl 532
law 1722
subst 1721 523 584 1212 1723
subst 1695 1705 1696 1720 1724
subst 1695 1696 1236 1704 1725
refl 1232
law 1727
subst 1694 532 1236 1726 1728
subst 1235 1688 1545 1692 1729
subst 1235 1545 1241 1687 1730
subst 1235 1241 534 1544 1731
mp 1233 1234 1732
intro 1733
mp 538 1231 1734
= 8 503
imp 1736 83
all 1737
imp 1738 83
imp 1739 83
+ 504 1
= 1741 5
imp 1742 83
all 1743
imp 1744 83
= 1 504
= 1741 503
imp 1747 83
all 1748
imp 1749 83
spec 180 503 560
= 1741 504
imp 1752 83
all 1753
imp 1754 83
imp 1745 1745
imp 1755 1756
= 1741 17
imp 1758 83
all 1759
imp 1760 83
imp 107 1745
imp 1761 1762
all 1763
spec 124 504 560
spec 1764 504 1765
spec 1757 503 1766
+ 504 0
= 1768 504
spec 1753 0 560
= 1768 1
subst 1746 504 569 1137 1134
+ 1 0
= 1768 1773
refl 1768
law 1775
subst 1774 504 569 1137 1776
subst 1771 1060 569 1064 1777
subst 1771 569 504 1772 1778
mp 1769 1770 1779
intro 1780
mp 1755 1767 1781
= 503 0
imp 1783 83
* 504 1
= 1785 503
imp 1786 83
all 1787
imp 1788 83
= 1785 5
imp 1790 83
all 1791
imp 1792 83
imp 191 1745
imp 1793 1794
spec 408 504 560
spec 1795 503 1796
* 504 504
+ 1798 503
= 1785 1799
imp 1800 83
all 1801
imp 1802 83
= 1785 1798
imp 1804 83
all 1805
imp 1806 83
+ 1798 5
= 1785 1808
imp 1809 83
all 1810
imp 1811 83
imp 1812 1793
imp 1807 1813
= 1785 17
imp 1815 83
all 1816
imp 1817 83
= 1785 18
imp 1819 83
all 1820
imp 1821 83
imp 1822 1793
imp 1818 1823
all 1824
spec 501 504 560
spec 1825 1798 1826
spec 1814 503 1827
= 1798 1798
spec 1805 504 560
refl 1798
law 1831
mp 1829 1830 1832
intro 1833
mp 1807 1828 1834
= 1 1799
= 1799 1
+ 581 568
= 1838 1
+ 580 568
+ 51 1840
= 1841 221
= 1840 1
+ 579 568
+ 51 1844
= 1845 221
= 1844 1
+ 578 568
+ 51 1848
= 1849 221
= 1848 1
+ 577 568
+ 51 1852
= 1853 221
= 1852 1
+ 576 568
+ 51 1856
= 1857 221
= 1856 1
+ 575 568
+ 51 1860
= 1861 221
= 1860 1
+ 574 568
+ 51 1864
= 1865 221
= 1864 1
+ 573 568
+ 51 1868
= 1869 221
= 1868 1
+ 572 568
+ 51 1872
= 1873 221
= 1872 1
+ 571 568
+ 51 1876
= 1877 221
= 1876 1
+ 570 568
+ 51 1880
= 1881 221
= 1880 1
+ 569 568
+ 51 1884
= 1885 221
= 1884 1
+ 568 568
+ 51 1888
= 1889 221
= 1888 1
+ 567 568
+ 51 1892
= 1893 221
spec 653 568 660
refl 1893
law 1896
subst 1894 1892 570 1895 1897
spec 667 568 668
subst 1891 1893 571 1898 1899
refl 1889
law 1901
subst 1890 1888 571 1900 1902
spec 676 568 677
subst 1887 1889 572 1903 1904
refl 1885
law 1906
subst 1886 1884 572 1905 1907
spec 685 568 686
subst 1883 1885 573 1908 1909
refl 1881
law 1911
subst 1882 1880 573 1910 1912
spec 694 568 695
subst 1879 1881 574 1913 1914
refl 1877
law 1916
subst 1878 1876 574 1915 1917
spec 703 568 704
subst 1875 1877 575 1918 1919
refl 1873
law 1921
subst 1874 1872 575 1920 1922
spec 712 568 713
subst 1871 1873 576 1923 1924
refl 1869
law 1926
subst 1870 1868 576 1925 1927
spec 721 568 722
subst 1867 1869 577 1928 1929
refl 1865
law 1931
subst 1866 1864 577 1930 1932
spec 730 568 731
subst 1863 1865 578 1933 1934
refl 1861
law 1936
subst 1862 1860 578 1935 1937
spec 739 568 740
subst 1859 1861 579 1938 1939
refl 1857
law 1941
subst 1858 1856 579 1940 1942
spec 748 568 749
subst 1855 1857 580 1943 1944
refl 1853
law 1946
subst 1854 1852 580 1945 1947
spec 757 568 758
subst 1851 1853 581 1948 1949
refl 1849
law 1951
subst 1850 1848 581 1950 1952
spec 766 568 767
subst 1847 1849 582 1953 1954
refl 1845
law 1956
subst 1846 1844 582 1955 1957
spec 775 568 776
subst 1843 1845 583 1958 1959
refl 1841
law 1961
subst 1842 1840 583 1960 1962
spec 784 568 785
subst 1839 1841 584 1963 1964
+ 581 503
= 1966 782
refl 1966
law 1968
subst 1967 503 568 1132 1969
+ 1 503
= 1799 1971
= 1798 1
* 569 569
= 1974 1
+ 569 577
= 1976 1
+ 568 577
+ 51 1978
= 1979 221
= 1978 1
+ 567 577
+ 51 1982
= 1983 221
spec 653 577 660
refl 1983
law 1986
subst 1984 1982 579 1985 1987
spec 667 577 668
subst 1981 1983 580 1988 1989
refl 1979
law 1991
subst 1980 1978 580 1990 1992
spec 676 577 677
subst 1977 1979 581 1993 1994
* 568 569
+ 1386 1996
= 1997 1
+ 569 1996
= 1999 674
= 1996 1
+ 569 573
= 2002 1
+ 568 573
+ 51 2004
= 2005 221
= 2004 1
+ 567 573
+ 51 2008
= 2009 221
spec 653 573 660
refl 2009
law 2012
subst 2010 2008 575 2011 2013
spec 667 573 668
subst 2007 2009 576 2014 2015
refl 2005
law 2017
subst 2006 2004 576 2016 2018
spec 676 573 677
subst 2003 2005 577 2019 2020
* 567 569
+ 1386 2022
= 2023 1
+ 569 2022
= 2025 674
= 2022 1
+ 569 569
= 2028 1
+ 568 569
+ 51 2030
= 2031 221
= 2030 1
+ 567 569
+ 51 2034
= 2035 221
spec 653 569 660
refl 2035
law 2038
subst 2036 2034 571 2037 2039
spec 667 569 668
subst 2033 2035 572 2040 2041
refl 2031
law 2043
subst 2032 2030 572 2042 2044
spec 676 569 677
subst 2029 2031 573 2045 2046
+ 1386 1386
= 2048 1
+ 569 1386
= 2050 674
refl 2050
law 2052
subst 2051 1386 569 1451 2053
= 2048 1455
refl 2048
law 2056
subst 2055 1386 569 1451 2057
subst 2049 2050 2028 2054 2058
spec 1474 569 1480
subst 2027 2048 2028 2059 2060
subst 2027 2028 573 2047 2061
refl 2025
law 2063
subst 2026 2022 573 2062 2064
+ 1 2022
= 2023 2066
refl 2023
law 2068
subst 2067 1386 569 1451 2069
subst 2024 2025 2002 2065 2070
spec 1495 569 1496
subst 2001 2023 2002 2071 2072
subst 2001 2002 577 2021 2073
refl 1999
law 2075
subst 2000 1996 577 2074 2076
+ 1 1996
= 1997 2078
refl 1997
law 2080
subst 2079 1386 569 1451 2081
subst 1998 1999 1976 2077 2082
spec 1511 569 1512
subst 1975 1997 1976 2083 2084
subst 1975 1976 581 1995 2085
* 569 504
= 2087 1509
refl 2087
law 2089
subst 2088 504 569 1137 2090
* 1 504
= 1798 2092
subst 2093 504 569 1137 1832
subst 1973 2087 1974 2091 2094
subst 1973 1974 581 2086 2095
refl 1799
law 2097
subst 1972 1798 581 2096 2098
subst 1837 1966 1838 1970 2099
subst 1837 1838 584 1965 2100
subst 1836 1799 584 2101 2098
subst 585 584 1799 2102 1212
subst 527 1 504 560 560
subst 1793 523 1799 2103 2104
mp 1803 1835 2105
mp 1789 1797 2106
nz 300
law 2108
mp 1784 2107 2109
mp 1750 1782 2110
mp 1750 1751 2111
intro 2112
spec 213 1 560
spec 212 504 2114
mp 508 2115 560
mp 1745 2116 560
mp 1746 2113 2117
intro 2118
spec 235 1 560
spec 234 503 2120
mp 1740 2121 560
mp 1745 2119 2122
mp 83 560 2123
intro 2124
= 8 300
imp 2126 83
all 2127
imp 2128 83
imp 2129 83
+ 503 1
= 2131 5
imp 2132 83
all 2133
imp 2134 83
= 1 503
= 301 51
imp 2137 83
all 2138
imp 2139 83
spec 180 51 560
= 2131 51
imp 2142 83
all 2143
imp 2144 83
= 301 503
imp 2146 83
all 2147
imp 2148 83
imp 2135 305
imp 2149 2150
imp 107 305
imp 328 2152
all 2153
spec 124 300 560
spec 2154 503 2155
spec 2151 51 2156
+ 300 51
= 2158 503
spec 2147 51 560
= 2158 1
subst 2136 503 568 1132 1129
+ 1 51
= 2158 2163
refl 2158
law 2165
subst 2164 300 567 1127 2166
subst 2161 648 568 661 2167
subst 2161 568 503 2162 2168
mp 2159 2160 2169
intro 2170
mp 2149 2157 2171
= 51 0
imp 2173 83
* 503 1
= 2175 51
imp 2176 83
all 2177
imp 2178 83
= 2175 5
imp 2180 83
all 2181
imp 2182 83
imp 191 2135
imp 2183 2184
spec 408 503 560
spec 2185 51 2186
* 503 510
+ 2188 51
= 2175 2189
imp 2190 83
all 2191
imp 2192 83
= 2175 2188
imp 2194 83
all 2195
imp 2196 83
+ 2188 5
= 2175 2198
imp 2199 83
all 2200
imp 2201 83
imp 2202 2183
imp 2197 2203
= 2175 17
imp 2205 83
all 2206
imp 2207 83
= 2175 18
imp 2209 83
all 2210
imp 2211 83
imp 2212 2183
imp 2208 2213
all 2214
spec 501 503 560
spec 2215 2188 2216
spec 2204 51 2217
= 2188 2188
spec 2195 510 560
refl 2188
law 2221
mp 2219 2220 2222
intro 2223
mp 2197 2218 2224
= 1 2189
= 2189 1
= 2189 2163
= 2188 1
* 568 571
= 2230 1
+ 571 577
= 2232 1
+ 570 577
+ 51 2234
= 2235 221
= 2234 1
+ 51 1976
= 2238 221
refl 2238
law 2240
subst 2239 1976 581 1995 2241
spec 685 577 686
subst 2237 2238 582 2242 2243
refl 2235
law 2245
subst 2236 2234 582 2244 2246
spec 694 577 695
subst 2233 2235 583 2247 2248
* 51 571
* 567 571
+ 2250 2251
= 2252 1
+ 571 2251
= 2254 692
= 2251 1
+ 571 571
= 2257 1
+ 570 571
+ 51 2259
= 2260 221
= 2259 1
+ 569 571
+ 51 2263
= 2264 221
= 2263 1
+ 568 571
+ 51 2267
= 2268 221
= 2267 1
+ 567 571
+ 51 2271
= 2272 221
spec 653 571 660
refl 2272
law 2275
subst 2273 2271 573 2274 2276
spec 667 571 668
subst 2270 2272 574 2277 2278
refl 2268
law 2280
subst 2269 2267 574 2279 2281
spec 676 571 677
subst 2266 2268 575 2282 2283
refl 2264
law 2285
subst 2265 2263 575 2284 2286
spec 685 571 686
subst 2262 2264 576 2287 2288
refl 2260
law 2290
subst 2261 2259 576 2289 2291
spec 694 571 695
subst 2258 2260 577 2292 2293
+ 2250 2250
= 2295 1
+ 571 2250
= 2297 692
= 2250 1
+ 222 1275
= 2300 1
+ 51 1275
= 2302 221
refl 2302
law 2304
subst 2303 1275 570 1462 2305
= 2300 1466
refl 2300
law 2308
subst 2307 222 51 1408 2309
subst 2301 2302 571 2306 2310
spec 1420 570 1427
subst 2299 2300 571 2311 2312
refl 2297
law 2314
subst 2298 2250 571 2313 2315
+ 1 2250
= 2295 2317
refl 2295
law 2319
subst 2318 2250 571 2313 2320
subst 2296 2297 2257 2316 2321
spec 1474 571 1480
subst 2256 2295 2257 2322 2323
subst 2256 2257 577 2294 2324
refl 2254
law 2326
subst 2255 2251 577 2325 2327
+ 1 2251
= 2252 2329
refl 2252
law 2331
subst 2330 2250 571 2313 2332
subst 2253 2254 2232 2328 2333
spec 1495 571 1496
subst 2231 2252 2232 2334 2335
subst 2231 2232 583 2249 2336
* 568 510
= 2338 1493
refl 2338
law 2340
subst 2339 510 571 1147 2341
* 1 510
= 2188 2343
subst 2344 503 568 1132 2222
subst 2229 2338 2230 2342 2345
subst 2229 2230 583 2337 2346
refl 2189
law 2348
subst 2228 2188 583 2347 2349
subst 2227 586 584 805 2350
subst 2226 2189 584 2351 2349
subst 585 584 2189 2352 1212
subst 527 1 503 560 560
subst 2183 523 2189 2353 2354
mp 2193 2225 2355
mp 2179 2187 2356
nz 0
law 2358
mp 2174 2357 2359
mp 2145 2172 2360
mp 2140 2141 2361
intro 2362
spec 212 503 2114
mp 1739 2364 560
mp 2135 2365 560
mp 2136 2363 2366
intro 2367
spec 234 300 2120
mp 2130 2369 560
mp 2135 2368 2370
mp 83 560 2371
intro 2372
= 1 300
= 301 300
imp 2375 83
all 2376
imp 2377 83
imp 305 305
imp 2378 2379
spec 2154 300 2155
spec 2380 51 2381
+ 300 0
= 2383 300
spec 2376 0 560
= 2383 1
refl 300
law 2387
subst 2374 300 567 1127 2388
= 2383 1773
refl 2383
law 2391
subst 2390 300 567 1127 2392
subst 2386 1097 567 1101 2393
subst 2386 567 300 2389 2394
mp 2384 2385 2395
intro 2396
mp 2378 2382 2397
* 300 1
= 2399 51
imp 2400 83
all 2401
imp 2402 83
= 2399 5
imp 2404 83
all 2405
imp 2406 83
imp 191 305
imp 2407 2408
spec 408 300 560
spec 2409 51 2410
* 300 513
+ 2412 51
= 2399 2413
imp 2414 83
all 2415
imp 2416 83
= 2399 2412
imp 2418 83
all 2419
imp 2420 83
+ 2412 5
= 2399 2422
imp 2423 83
all 2424
imp 2425 83
imp 2426 2407
imp 2421 2427
= 2399 17
imp 2429 83
all 2430
imp 2431 83
= 2399 18
imp 2433 83
all 2434
imp 2435 83
imp 2436 2407
imp 2432 2437
all 2438
spec 501 300 560
spec 2439 2412 2440
spec 2428 51 2441
= 2412 2412
spec 2419 513 560
refl 2412
law 2445
mp 2443 2444 2446
intro 2447
mp 2421 2442 2448
= 1 2413
= 2413 1
= 2413 2163
= 2412 1
* 567 574
= 2454 1
+ 574 574
= 2456 1
+ 573 574
+ 51 2458
= 2459 221
= 2458 1
+ 572 574
+ 51 2462
= 2463 221
= 2462 1
+ 571 574
+ 51 2466
= 2467 221
= 2466 1
+ 570 574
+ 51 2470
= 2471 221
= 2470 1
+ 569 574
+ 51 2474
= 2475 221
= 2474 1
+ 568 574
+ 51 2478
= 2479 221
= 2478 1
+ 567 574
+ 51 2482
= 2483 221
spec 653 574 660
refl 2483
law 2486
subst 2484 2482 576 2485 2487
spec 667 574 668
subst 2481 2483 577 2488 2489
refl 2479
law 2491
subst 2480 2478 577 2490 2492
spec 676 574 677
subst 2477 2479 578 2493 2494
refl 2475
law 2496
subst 2476 2474 578 2495 2497
spec 685 574 686
subst 2473 2475 579 2498 2499
refl 2471
law 2501
subst 2472 2470 579 2500 2502
spec 694 574 695
subst 2469 2471 580 2503 2504
refl 2467
law 2506
subst 2468 2466 580 2505 2507
spec 703 574 704
subst 2465 2467 581 2508 2509
refl 2463
law 2511
subst 2464 2462 581 2510 2512
spec 712 574 713
subst 2461 2463 582 2513 2514
refl 2459
law 2516
subst 2460 2458 582 2515 2517
spec 721 574 722
subst 2457 2459 583 2518 2519
* 51 574
+ 2521 2521
= 2522 1
+ 574 2521
= 2524 719
= 2521 1
* 51 573
+ 222 2527
= 2528 1
+ 51 2527
= 2530 221
= 2527 1
* 51 572
+ 222 2533
= 2534 1
+ 51 2533
= 2536 221
= 2533 1
+ 222 2250
= 2539 1
+ 51 2250
= 2541 221
refl 2541
law 2543
subst 2542 2250 571 2313 2544
= 2539 2317
refl 2539
law 2547
subst 2546 222 51 1408 2548
subst 2540 2541 572 2545 2549
spec 1420 571 1427
subst 2538 2539 572 2550 2551
refl 2536
law 2553
subst 2537 2533 572 2552 2554
+ 1 2533
= 2534 2556
refl 2534
law 2558
subst 2557 222 51 1408 2559
subst 2535 2536 573 2555 2560
spec 1420 572 1427
subst 2532 2534 573 2561 2562
refl 2530
law 2564
subst 2531 2527 573 2563 2565
+ 1 2527
= 2528 2567
refl 2528
law 2569
subst 2568 222 51 1408 2570
subst 2529 2530 574 2566 2571
spec 1420 573 1427
subst 2526 2528 574 2572 2573
refl 2524
law 2575
subst 2525 2521 574 2574 2576
+ 1 2521
= 2522 2578
refl 2522
law 2580
subst 2579 2521 574 2574 2581
subst 2523 2524 2456 2577 2582
spec 1474 574 1480
subst 2455 2522 2456 2583 2584
subst 2455 2456 583 2520 2585
* 567 513
= 2587 1472
refl 2587
law 2589
subst 2588 513 574 1162 2590
* 1 513
= 2412 2592
subst 2593 300 567 1127 2446
subst 2453 2587 2454 2591 2594
subst 2453 2454 583 2586 2595
refl 2413
law 2597
subst 2452 2412 583 2596 2598
subst 2451 586 584 805 2599
subst 2450 2413 584 2600 2598
subst 585 584 2413 2601 1212
subst 527 1 300 560 560
subst 2407 523 2413 2602 2603
mp 2417 2449 2604
mp 2403 2411 2605
mp 2174 2606 2359
mp 2140 2398 2607
mp 2140 2141 2608
intro 2609
spec 212 300 2114
mp 2129 2611 560
mp 305 2612 560
mp 2374 2610 2613
mp 83 560 2614
intro 2615
mp 2130 2373 2616
intro 2617
dne 2618
mp 83 560 2619
intro 2620
mp 1740 2125 2621
intro 2622
dne 2623
intro 2624
intro 2625
intro 2626
gen 2627
mp 531 1735 2628
intro 2629
* 126 1
= 2631 17
imp 2632 83
all 2633
imp 2634 83
+ 111 17
= 2631 2636
imp 2637 83
all 2638
v n5
* 2640 1
= 2641 111
imp 2642 83
all 2643
imp 2644 83
+ 126 111
+ 2646 1
= 2647 126
imp 2648 83
all 2649
imp 2650 83
= 17 0
v n6
* 2653 1
= 2654 5
imp 2655 83
all 2656
imp 2657 83
= 1 111
refl 17
law 2660
subst 2659 17 0 560 2661
spec 86 126 560
subst 2658 0 17 2662 2663
intro 2664
= 112 0
imp 2666 83
all 2667
imp 2668 83
spec 483 17 560
+ 111 126
+ 2671 1
+ 0 126
= 2672 2673
imp 2674 83
all 2675
imp 2676 83
+ 126 5
+ 2678 1
+ 0 5
= 2679 2680
imp 2681 83
all 2682
imp 2683 83
= 127 0
imp 2685 83
all 2686
imp 2687 83
imp 2684 2688
+ 2640 5
+ 2690 1
= 2691 18
imp 2692 83
all 2693
imp 2694 83
+ 2640 1
= 2696 17
imp 2697 83
all 2698
imp 2699 83
imp 2695 2700
all 2701
spec 165 17 560
spec 2702 0 2703
spec 2689 111 2704
= 2647 2673
imp 2706 83
all 2707
imp 2708 83
= 2672 2646
imp 2710 83
all 2711
imp 2712 83
+ 126 2640
+ 2714 1
+ 2640 126
= 2715 2716
imp 2717 83
all 2718
imp 2719 83
+ 2716 1
= 2721 5
imp 2722 83
all 2723
imp 2724 83
= 2715 5
imp 2726 83
all 2727
imp 2728 83
imp 2725 2729
imp 2720 2730
+ 0 111
+ 2640 2653
+ 2733 1
= 2734 17
imp 2735 83
all 2736
imp 2737 83
= 2734 5
imp 2739 83
all 2740
imp 2741 83
imp 107 2742
imp 2738 2743
all 2744
+ 17 111
spec 124 2746 560
spec 2745 2636 2747
spec 2731 2732 2748
= 2746 2636
= 2671 1
imp 2751 2729
spec 109 2746 560
spec 2752 2636 2753
= 1 2646
+ 1 126
= 127 2756
spec 15 111 560
spec 2757 17 2758
refl 2636
law 2760
subst 2755 2636 2746 2759 2761
mp 2750 2754 2762
mp 2713 2749 2763
= 127 2673
imp 2765 83
all 2766
imp 2767 83
= 2721 2640
imp 2769 83
all 2770
imp 2771 83
= 2696 5
imp 2773 83
all 2774
imp 2775 83
imp 2776 2725
imp 2772 2777
+ 2653 2640
+ 2779 1
= 2780 17
imp 2781 83
all 2782
imp 2783 83
= 2780 5
imp 2785 83
all 2786
imp 2787 83
imp 107 2788
imp 2784 2789
all 2790
spec 124 2636 560
spec 2791 111 2792
spec 2778 2732 2793
mp 2651 2794 560
= 111 2732
= 126 1
imp 2797 2776
spec 109 111 560
spec 2798 2732 2799
= 1 2673
spec 3 111 560
refl 2732
law 2803
subst 2801 2732 111 2802 2804
mp 2796 2800 2805
mp 2768 2795 2806
mp 2709 2764 2807
mp 2677 2705 2808
mp 2669 2670 2809
mp 2652 2665 2810
intro 2811
* 2640 5
+ 2813 1
= 2814 126
imp 2815 83
all 2816
imp 2817 83
= 2647 2813
imp 2819 83
all 2820
imp 2821 83
* 2653 17
= 2721 2823
imp 2824 83
all 2825
imp 2826 83
+ 2823 1
= 2828 5
imp 2829 83
all 2830
imp 2831 83
imp 2832 2725
imp 2827 2833
spec 2791 2631 2792
spec 2834 111 2835
= 2636 2631
= 2646 1
imp 2838 2725
spec 109 2636 560
spec 2839 2631 2840
= 1 2813
refl 2631
law 2843
subst 2842 2631 2636 560 2844
mp 2837 2841 2845
mp 2822 2836 2846
* 2640 17
+ 2848 1
= 2849 126
imp 2850 83
all 2851
imp 2852 83
= 2814 2848
imp 2854 83
all 2855
imp 2856 83
* 2653 111
= 2828 2858
imp 2859 83
all 2860
imp 2861 83
+ 2858 1
= 2863 5
imp 2864 83
all 2865
imp 2866 83
imp 2867 2832
imp 2862 2868
v n7
* 2870 111
+ 2871 1
= 2872 17
imp 2873 83
all 2874
imp 2875 83
= 2872 5
imp 2877 83
all 2878
imp 2879 83
imp 107 2880
imp 2876 2881
all 2882
* 126 5
spec 124 2631 560
spec 2883 2884 2885
spec 2869 111 2886
= 2696 2640
imp 2888 83
all 2889
imp 2890 83
+ 2653 1
= 2892 2653
imp 2893 83
all 2894
imp 2895 83
* 2653 5
= 2828 2897
imp 2898 83
all 2899
imp 2900 83
imp 107 2901
imp 2896 2902
+ 2870 1
= 2904 2870
imp 2905 83
all 2906
imp 2907 83
* 2870 17
+ 2909 1
* 2870 5
= 2910 2911
imp 2912 83
all 2913
imp 2914 83
imp 107 2915
imp 2908 2916
all 2917
v n8
+ 2919 1
= 2920 111
imp 2921 83
all 2922
imp 2923 83
* 2919 17
+ 2925 1
= 2926 147
imp 2927 83
all 2928
imp 2929 83
imp 107 2930
imp 2924 2931
all 2932
all 2933
spec 156 126 560
spec 2934 126 2935
spec 2918 1 2936
spec 2903 5 2937
spec 91 126 560
mp 2891 2938 2939
imp 120 83
= 8 111
imp 2942 83
all 2943
imp 2944 83
imp 2941 2945
spec 205 5 560
spec 2946 1 2947
mp 199 2948 560
mp 203 2940 2949
mp 2857 2887 2950
= 2884 111
= 2848 1
imp 2953 2867
spec 109 2884 560
spec 2954 111 2955
mp 2952 2956 560
mp 2853 2951 2957
mp 2818 2847 2958
mp 2651 2812 2959
mp 2645 560 2960
intro 2961
= 2654 126
imp 2963 83
all 2964
imp 2965 83
spec 2964 1 560
+ 126 2641
= 2968 2646
+ 1 2897
= 2970 2756
= 2897 126
imp 2971 2972
+ 1 2909
= 2974 13
= 2909 5
imp 2975 2976
all 2977
spec 46 2641 560
spec 2978 111 2979
spec 2973 126 2980
+ 2640 2897
= 2982 1
+ 2848 2641
+ 2858 2897
= 2985 1
* 2640 25
* 2653 134
= 2988 1
= 2988 2654
refl 2987
law 2991
subst 2990 25 5 560 2992
subst 2989 2813 2646 560 2993
= 1 2988
* 2653 112
+ 2858 2654
= 2996 2997
* 2870 8
* 2870 1
+ 2911 3000
= 2999 3001
all 3002
spec 74 2640 560
spec 3003 17 3004
spec 2998 1 3005
subst 2995 2987 2984 3006 2992
subst 2986 2987 2646 2994 3007
= 2982 2970
= 1 2858
refl 2848
law 3011
subst 3010 2848 126 560 3012
refl 2968
law 3014
subst 3009 126 2848 3013 3015
subst 2983 2984 2646 3008 3016
mp 2969 2981 3017
mp 2642 2967 3018
intro 3019
mp 2966 560 3020
intro 3021
gen 3022
mp 106 560 3023
intro 3024
dne 3025
mp 2645 560 3026
intro 3027
mp 199 2962 3028
intro 3029
dne 3030
mp 2645 560 3031
intro 3032
gen 3033
mp 2639 560 3034
intro 3035
dne 3036
mp 2635 560 3037
intro 3038
gen 3039
mp 488 560 3040
intro 3041
dne 3042
intro 3043
intro 3044
gen 3045
gen 3046
gen 3047
mp 502 2630 3048
intro 3049
spec 212 0 2114
mp 482 3051 560
spec 96 1 560
mp 96 3052 3053
intro 3054
gen 3055
mp 484 3050 3056
intro 3057
= 250 126
imp 3059 83
all 3060
imp 3061 83
= 335 244
imp 3063 83
all 3064
imp 3065 83
imp 3066 83
imp 3062 3067
imp 3068 83
imp 3069 107
all 3070
imp 3071 463
imp 305 3072
all 3073
imp 3074 83
imp 328 3075
imp 3076 83
imp 473 3077
imp 3077 473
imp 3079 83
imp 3078 3080
spec 457 5 560
mp 3079 560 560
intro 3083
intro 3084
mp 3081 3082 3085
intro 3086
dne 3087
mp 328 560 560
= 59 126
imp 3090 83
all 3091
imp 3092 83
imp 3093 83
imp 2945 3094
imp 305 3095
spec 3096 1 560
mp 305 3097 560
= 432 5
imp 3099 83
all 3100
imp 3101 83
imp 3102 83
imp 3103 2945
spec 239 5 560
spec 3104 1 3105
imp 3069 83
all 3107
spec 292 17 560
= 335 126
imp 3110 83
all 3111
imp 3112 83
spec 180 111 560
* 270 270
+ 3115 1
= 3116 126
imp 3117 83
all 3118
imp 3119 83
= 335 3115
imp 3121 83
all 3122
imp 3123 83
s 2640
+ 3125 1
* 334 334
= 3126 3127
imp 3128 83
all 3129
imp 3130 83
+ 3127 1
= 3132 5
imp 3133 83
all 3134
imp 3135 83
= 3126 5
imp 3137 83
all 3138
imp 3139 83
imp 3136 3140
imp 3131 3141
s 2653
+ 3143 1
= 3144 17
imp 3145 83
all 3146
imp 3147 83
= 3144 5
imp 3149 83
all 3150
imp 3151 83
imp 107 3152
imp 3148 3153
all 3154
* 167 167
spec 124 270 560
spec 3155 3156 3157
spec 3142 111 3158
mp 3124 3159 560
= 3116 241
imp 3161 83
all 3162
imp 3163 83
= 3132 422
imp 3165 83
all 3166
imp 3167 83
= 423 5
imp 3169 83
all 3170
imp 3171 83
imp 3172 3136
imp 3168 3173
* 3125 3125
+ 3175 1
= 3176 17
imp 3177 83
all 3178
imp 3179 83
= 3176 5
imp 3181 83
all 3182
imp 3183 83
imp 107 3184
imp 3180 3185
all 3186
* 1 1
spec 124 3156 560
spec 3187 3188 3189
spec 3174 111 3190
= 335 17
imp 3192 83
all 3193
imp 3194 83
= 335 5
imp 3196 83
all 3197
imp 3198 83
= 3132 69
imp 3200 83
all 3201
imp 3202 83
imp 3199 3203
imp 3195 3204
= 3126 111
imp 3206 83
all 3207
imp 3208 83
* 3125 17
+ 3210 1
= 3211 147
imp 3212 83
all 3213
imp 3214 83
imp 107 3215
imp 3209 3216
all 3217
= 3144 111
imp 3219 83
all 3220
imp 3221 83
* 3143 17
+ 3223 1
= 3224 147
imp 3225 83
all 3226
imp 3227 83
imp 107 3228
imp 3222 3229
all 3230
all 3231
spec 156 167 560
spec 3232 1 3233
spec 3218 167 3234
spec 3205 1 3235
= 432 17
imp 3237 83
all 3238
imp 3239 83
imp 120 3199
imp 339 3241
= 3126 17
imp 3243 83
all 3244
imp 3245 83
imp 107 3140
imp 3246 3247
all 3248
spec 124 167 560
spec 3249 5 3250
spec 3242 1 3251
mp 3240 3252 560
= 250 2640
imp 3254 83
all 3255
imp 3256 83
= 3126 244
imp 3258 83
all 3259
imp 3260 83
imp 3261 83
imp 3257 3262
imp 3263 83
imp 3264 120
spec 3265 1 560
mp 3069 3266 560
mp 107 3253 3267
mp 3102 3236 3268
mp 3102 3269 3268
mp 3164 3191 3270
mp 3062 560 560
intro 3272
intro 3273
mp 3068 560 3274
intro 3275
dne 3276
mp 3062 3271 3277
mp 3120 3160 3278
mp 3113 3114 3279
mp 83 560 3280
intro 3281
gen 3282
mp 3108 3109 3283
intro 3284
dne 3285
intro 3286
mp 237 3106 3287
mp 203 3098 3288
mp 462 3289 560
intro 3290
intro 3291
intro 3292
gen 3293
mp 3074 3089 3294
intro 3295
mp 3077 3088 3296
intro 3297
intro 3298
intro 3299
gen 3300
gen 3301
mp 478 3058 3302
intro 3303
mp 305 560 560
intro 3305
intro 3306
mp 317 560 3307
intro 3308
dne 3309
mp 305 560 3310
imp 439 83
all 3312
spec 292 5 560
= 301 111
imp 3315 83
all 3316
imp 3317 83
imp 311 2659
imp 3093 3319
all 3320
imp 3321 83
imp 3318 3322
imp 3323 83
= 168 111
imp 3325 83
all 3326
imp 3327 83
= 70 111
imp 3329 83
all 3330
imp 3331 83
imp 3102 319
imp 3318 3333
imp 497 3334
spec 332 5 560
spec 3335 17 3336
mp 3332 3337 560
mp 328 3338 560
= 7 111
imp 3340 83
all 3341
imp 3342 83
= 432 167
imp 3344 83
all 3345
imp 3346 83
imp 185 3102
imp 3347 3348
imp 107 3199
imp 3195 3350
all 3351
spec 124 6 560
spec 3352 192 3353
spec 3349 17 3354
= 432 6
imp 3356 83
all 3357
imp 3358 83
imp 120 3359
spec 174 5 560
spec 3360 1 3361
imp 3069 120
spec 3363 1 560
mp 439 3364 560
mp 107 3362 3365
mp 172 3355 3366
= 7 126
imp 3368 83
all 3369
imp 3370 83
imp 3069 3371
spec 368 17 560
mp 3318 560 560
intro 3374
intro 3375
mp 3323 560 3376
intro 3377
dne 3378
mp 3318 3373 3379
spec 3372 1 3380
mp 439 3381 560
mp 3343 3367 3382
mp 3328 3339 3383
mp 3324 3384 560
mp 83 560 3385
intro 3386
gen 3387
mp 3313 3314 3388
intro 3389
dne 3390
intro 3391
intro 3392
intro 3393
gen 3394
mp 449 3311 3395
intro 3396
intro 3397
mp 453 560 3398
spec 420 1 560
mp 305 3400 560
mp 319 3401 560
imp 3264 107
all 3403
imp 3404 3094
imp 305 3405
spec 3406 1 560
= 51 1
imp 3408 83
imp 3409 305
imp 398 3410
spec 209 51 560
spec 3411 1 3412
= 0 1
imp 3414 83
imp 3415 398
imp 96 3416
spec 209 0 560
spec 3417 1 3418
mp 96 3419 3053
imp 2652 83
spec 393 1 560
spec 392 17 3422
= 64 17
spec 460 5 560
* 5 17
= 3426 1
= 1 69
* 1 17
= 70 3429
spec 66 5 560
spec 3430 1 3431
refl 59
law 3433
subst 3428 59 64 3432 3434
subst 3427 59 17 560 3435
mp 3424 3425 3436
intro 3437
mp 462 3423 3438
= 0 17
= 221 111
imp 3441 83
all 3442
imp 3443 83
imp 398 3415
spec 188 0 560
spec 3445 17 3446
= 221 300
imp 3448 83
all 3449
imp 3450 83
imp 305 398
imp 3451 3452
imp 107 398
imp 343 3454
all 3455
spec 124 51 560
spec 3456 300 3457
spec 3453 17 3458
spec 101 51 560
mp 3451 3459 3460
mp 3318 3461 560
mp 3444 3447 3462
mp 3440 3463 2662
intro 3464
mp 3421 3439 3465
refl 0
law 3467
subst 190 0 1 560 3468
mp 190 3466 3469
intro 3470
mp 3415 3420 3471
mp 398 3413 3472
= 5 17
= 17 1
imp 3475 83
imp 3102 3476
spec 188 5 560
spec 3477 17 3478
mp 3328 3479 560
= 70 17
refl 1
law 3482
subst 312 1 51 560 3483
spec 53 5 560
subst 3481 51 1 3484 3485
subst 3428 59 5 3486 3434
subst 3475 59 17 560 3487
mp 3474 3480 3488
intro 3489
refl 51
law 3491
subst 310 51 1 560 3492
mp 310 3490 3493
intro 3494
mp 3409 3473 3495
mp 305 3407 3496
= 423 126
imp 3498 83
all 3499
imp 3500 83
* 111 111
+ 3502 1
= 3503 2640
imp 3504 83
all 3505
imp 3506 83
imp 3507 3265
= 423 2653
imp 3509 83
all 3510
imp 3511 83
= 250 2653
imp 3513 83
all 3514
imp 3515 83
= 3144 244
imp 3517 83
all 3518
imp 3519 83
imp 3520 83
imp 3516 3521
imp 3522 83
imp 3523 107
imp 3512 3524
all 3525
spec 443 111 560
spec 3526 5 3527
spec 3508 1 3528
* 111 17
+ 3530 1
= 3531 126
imp 3532 83
all 3533
imp 3534 83
= 423 3530
imp 3536 83
all 3537
imp 3538 83
* 126 111
= 3503 3540
imp 3541 83
all 3542
imp 3543 83
+ 3540 1
= 3545 5
imp 3546 83
all 3547
imp 3548 83
= 3503 5
imp 3550 83
all 3551
imp 3552 83
imp 3549 3553
imp 3544 3554
* 126 126
+ 3556 1
= 3557 17
imp 3558 83
all 3559
imp 3560 83
= 3557 5
imp 3562 83
all 3563
imp 3564 83
imp 107 3565
imp 3561 3566
all 3567
spec 124 241 560
spec 3568 69 3569
spec 3555 111 3570
= 25 17
imp 3572 83
all 3573
imp 3574 83
= 25 111
imp 3576 83
all 3577
imp 3578 83
= 112 126
imp 3580 83
all 3581
imp 3582 83
= 3503 2884
imp 3584 83
all 3585
imp 3586 83
imp 120 3587
imp 3583 3588
= 127 2640
imp 3590 83
all 3591
imp 3592 83
= 146 2813
imp 3594 83
all 3595
imp 3596 83
imp 107 3597
imp 3593 3598
all 3599
= 2696 111
imp 3601 83
all 3602
imp 3603 83
= 2849 147
imp 3605 83
all 3606
imp 3607 83
imp 107 3608
imp 3604 3609
all 3610
all 3611
spec 156 5 560
spec 3612 17 3613
spec 3600 5 3614
spec 3589 5 3615
imp 116 83
= 127 5
imp 3618 83
all 3619
imp 3620 83
imp 3621 83
= 8 126
imp 3623 83
all 3624
imp 3625 83
imp 3622 3626
spec 205 17 560
spec 3627 5 3628
mp 3617 3629 560
mp 3579 3616 3630
spec 91 5 560
mp 3575 3631 3632
mp 3539 3571 3633
= 69 111
= 3530 1
imp 3636 3549
spec 109 69 560
spec 3637 111 3638
mp 3635 3639 560
mp 3535 3634 3640
mp 3501 3529 3641
mp 3069 3642 560
intro 3643
gen 3644
mp 3071 3497 3645
mp 462 3646 3438
mp 83 560 3647
intro 3648
all 3363
spec 3406 5 560
mp 328 3651 560
= 3503 126
imp 3653 83
all 3654
imp 3655 83
= 3557 2640
imp 3657 83
all 3658
imp 3659 83
imp 3264 3621
imp 3660 3661
spec 3526 17 3527
spec 3662 1 3663
= 3503 3530
imp 3665 83
all 3666
imp 3667 83
= 3557 3540
imp 3669 83
all 3670
imp 3671 83
imp 3549 3565
imp 3672 3673
* 2640 2640
+ 3675 1
= 3676 17
imp 3677 83
all 3678
imp 3679 83
= 3676 5
imp 3681 83
all 3682
imp 3683 83
imp 107 3684
imp 3680 3685
all 3686
spec 124 422 560
spec 3687 69 3688
spec 3674 111 3689
= 112 111
imp 3691 83
all 3692
imp 3693 83
= 127 126
imp 3695 83
all 3696
imp 3697 83
= 3557 2884
imp 3699 83
all 3700
imp 3701 83
imp 3621 3702
imp 3698 3703
= 2849 2813
imp 3705 83
all 3706
imp 3707 83
imp 107 3708
imp 2891 3709
all 3710
= 2892 111
imp 3712 83
all 3713
imp 3714 83
= 2828 147
imp 3716 83
all 3717
imp 3718 83
imp 107 3719
imp 3715 3720
all 3721
all 3722
spec 156 17 560
spec 3723 17 3724
spec 3711 17 3725
spec 3704 5 3726
spec 91 17 560
mp 3694 3727 3728
mp 116 3729 560
mp 3668 3690 3730
mp 3535 3731 3640
mp 3656 3664 3732
mp 3069 3733 560
intro 3734
gen 3735
mp 3650 3652 3736
mp 3332 3737 560
mp 83 560 3738
intro 3739
mp 199 3649 3740
intro 3741
dne 3742
mp 83 560 3743
intro 3744
gen 3745
mp 308 560 3746
intro 3747
dne 3748
intro 3749
mp 233 560 560
intro 3751
intro 3752
mp 411 560 3753
intro 3754
dne 3755
mp 233 3750 3756
intro 3757
mp 411 560 3307
intro 3759
dne 3760
mp 305 3758 3761
intro 3762
mp 412 560 560
intro 3764
intro 3765
mp 414 560 3766
intro 3767
dne 3768
mp 412 3763 3769
intro 3770
mp 309 560 560
intro 3772
intro 3773
mp 414 560 3774
intro 3775
dne 3776
mp 309 3771 3777
intro 3778
mp 415 3779 560
mp 83 560 3780
intro 3781
gen 3782
mp 417 3402 3783
intro 3784
dne 3785
intro 3786
dne 3787
intro 3788
mp 449 560 560
intro 3790
intro 3791
mp 451 560 3792
intro 3793
dne 3794
mp 449 3789 3795
intro 3796
mp 451 560 3307
intro 3798
dne 3799
mp 305 3797 3800
intro 3801
mp 452 3802 560
intro 3803
mp 454 3399 3804
intro 3805
gen 3806
mp 458 3304 3807
intro 3808
spec 239 1 560
spec 238 5 3810
= 432 111
imp 3812 83
all 3813
imp 3814 83
spec 180 17 560
+ 244 1
= 3817 111
imp 3818 83
all 3819
imp 3820 83
= 335 3156
imp 3822 83
all 3823
imp 3824 83
+ 3156 1
= 3826 5
imp 3827 83
all 3828
imp 3829 83
imp 3830 3199
imp 3825 3831
* 192 192
spec 3249 3833 3250
spec 3832 17 3834
mp 436 560 560
intro 3836
intro 3837
mp 438 560 3838
intro 3839
dne 3840
mp 436 3835 3841
= 3817 422
imp 3843 83
all 3844
imp 3845 83
= 3826 3502
imp 3847 83
all 3848
imp 3849 83
imp 3553 3830
imp 3850 3851
= 3116 17
imp 3853 83
all 3854
imp 3855 83
= 3116 5
imp 3857 83
all 3858
imp 3859 83
imp 107 3860
imp 3856 3861
all 3862
spec 124 3833 560
spec 3863 241 3864
spec 3852 17 3865
= 3826 147
imp 3867 83
all 3868
imp 3869 83
imp 185 3870
imp 3328 3871
= 432 126
imp 3873 83
all 3874
imp 3875 83
* 270 17
+ 3877 1
= 3878 2884
imp 3879 83
all 3880
imp 3881 83
imp 107 3882
imp 3876 3883
all 3884
* 334 17
+ 3886 1
= 3887 147
imp 3888 83
all 3889
imp 3890 83
imp 107 3891
imp 339 3892
all 3893
all 3894
spec 156 192 560
spec 3895 5 3896
spec 3885 192 3897
spec 3872 5 3898
mp 233 3899 560
mp 233 3900 560
mp 3846 3866 3901
mp 427 3902 560
mp 3821 3842 3903
mp 3815 3816 3904
intro 3905
mp 410 3811 3906
intro 3907
intro 3908
gen 3909
gen 3910
gen 3911
mp 444 3809 3912
intro 3913
spec 381 1 560
mp 305 3915 560
mp 319 3916 560
imp 3343 83
imp 305 3918
imp 3919 83
imp 3920 83
imp 462 3921
imp 3922 83
imp 3923 83
all 3924
imp 3925 83
spec 3924 1 560
spec 392 5 3422
mp 309 3928 560
= 0 5
spec 3445 5 3446
spec 3453 5 3458
mp 3451 3932 3460
mp 328 3933 560
mp 343 3931 3934
refl 5
law 3936
subst 467 5 0 560 3937
mp 3930 3935 3938
intro 3939
mp 390 3929 3940
mp 190 3941 3469
intro 3942
mp 3415 3420 3943
mp 398 3413 3944
mp 310 560 3493
intro 3946
mp 3409 3945 3947
mp 305 560 3948
spec 209 1 560
spec 208 5 3950
spec 408 1 560
spec 407 5 3952
mp 309 3953 560
mp 390 3954 3940
mp 203 3951 3955
mp 370 3956 560
mp 233 3949 3957
intro 3958
mp 412 3772 3959
intro 3960
mp 415 3927 3961
intro 3962
intro 3963
mp 370 560 560
intro 3965
intro 3966
mp 372 560 3967
intro 3968
dne 3969
mp 370 3964 3970
intro 3971
mp 311 560 560
intro 3973
intro 3974
mp 372 560 3975
intro 3976
dne 3977
mp 311 3972 3978
intro 3979
mp 373 560 560
intro 3981
intro 3982
mp 375 560 3983
intro 3984
dne 3985
mp 373 3980 3986
intro 3987
mp 375 560 3774
intro 3989
dne 3990
mp 309 3988 3991
intro 3992
mp 376 3993 560
mp 3926 560 3994
intro 3995
gen 3996
mp 378 3917 3997
intro 3998
dne 3999
intro 4000
intro 4001
gen 4002
mp 421 3914 4003
intro 4004
+ 147 1
= 4006 17
imp 4007 83
all 4008
imp 4009 83
= 112 147
imp 4011 83
all 4012
imp 4013 83
= 127 145
imp 4015 83
all 4016
imp 4017 83
= 146 5
imp 4019 83
all 4020
imp 4021 83
imp 4022 3621
imp 4018 4023
imp 107 2776
imp 2700 4025
all 4026
spec 124 17 560
spec 4027 70 4028
spec 4024 5 4029
= 127 2884
imp 4031 83
all 4032
imp 4033 83
imp 398 4034
spec 404 17 560
spec 4035 1 4036
mp 190 560 3469
intro 4038
mp 3415 3420 4039
mp 398 4037 4040
mp 4014 4030 4041
= 147 1
imp 4043 4022
spec 109 70 560
spec 4044 5 4045
mp 294 4046 560
mp 4010 4042 4047
intro 4048
* 17 0
mul0 17
law 4051
= 147 485
refl 70
law 4054
subst 4053 1 0 560 4055
subst 4043 4050 0 4052 4056
= 1 147
subst 4058 70 5 560 4055
subst 3475 70 0 4057 4059
mp 389 560 4060
intro 4061
mp 191 4049 4062
mp 116 560 4063
intro 4064
gen 4065
mp 296 560 4066
intro 4067
dne 4068
intro 4069
intro 4070
gen 4071
gen 4072
mp 409 4005 4073
intro 4074
* 17 51
+ 4076 1
= 4077 69
imp 4078 83
all 4079
imp 4080 83
= 25 4076
imp 4082 83
all 4083
imp 4084 83
* 111 51
= 112 4086
imp 4087 83
all 4088
imp 4089 83
+ 4086 1
= 4091 5
imp 4092 83
all 4093
imp 4094 83
imp 4095 120
imp 4090 4096
= 127 17
imp 4098 83
all 4099
imp 4100 83
imp 107 3621
imp 4101 4102
all 4103
* 5 51
spec 124 5 560
spec 4104 4105 4106
spec 4097 59 4107
= 5 4105
imp 3475 120
spec 109 5 560
spec 4110 4105 4111
= 1 4076
refl 4105
law 4114
subst 4113 4105 5 3485 4115
mp 4109 4112 4116
mp 4085 4108 4117
= 4091 147
imp 4119 83
all 4120
imp 4121 83
imp 398 4122
imp 3694 4123
= 146 2884
imp 4125 83
all 4126
imp 4127 83
imp 107 4128
imp 3698 4129
all 4130
spec 3612 5 3613
spec 4131 51 4132
spec 4124 1 4133
mp 3575 4134 3632
mp 398 4135 560
mp 4081 4118 4136
intro 4137
gen 4138
gen 4139
mp 405 4075 4140
intro 4141
spec 387 1 560
subst 309 5 0 560 560
mp 386 4143 4144
mp 190 560 4145
intro 4146
intro 4147
intro 4148
gen 4149
gen 4150
mp 394 4142 4151
intro 4152
spec 49 1 560
* 0 5
= 1 4155
refl 48
law 4157
subst 4156 48 5 560 4158
subst 3475 48 0 4154 4159
mp 389 560 4160
intro 4161
gen 4162
mp 385 560 4163
intro 4164
dne 4165
intro 4166
gen 4167
mp 388 4153 4168
intro 4169
imp 467 83
imp 4171 83
imp 311 4172
imp 4173 83
imp 4174 83
imp 462 4175
imp 4176 83
imp 4177 83
all 4178
imp 4179 83
spec 4178 1 560
mp 370 3973 560
intro 4182
mp 373 3772 4183
intro 4184
mp 376 4181 4185
intro 4186
mp 4180 560 4187
intro 4188
dne 4189
intro 4190
intro 4191
gen 4192
mp 315 3305 4193
intro 4194
mp 318 560 4195
intro 4196
dne 4197
intro 4198
intro 4199
gen 4200
mp 382 4170 4201
intro 4202
imp 439 3343
imp 3318 4204
spec 365 5 560
spec 4205 1 4206
mp 328 4207 560
mp 269 4208 560
intro 4209
gen 4210
intro 4211
gen 4212
mp 369 4203 4213
intro 4214
imp 2941 3343
spec 235 5 560
spec 4216 1 4217
= 168 17
imp 4219 83
all 4220
imp 4221 83
spec 180 5 560
= 423 17
imp 4224 83
all 4225
imp 4226 83
= 168 422
imp 4228 83
all 4229
imp 4230 83
= 432 3502
imp 4232 83
all 4233
imp 4234 83
imp 3553 3102
imp 4235 4236
spec 3352 241 3353
spec 4237 5 4238
spec 361 5 560
mp 328 4240 560
mp 4231 4239 4241
= 423 241
imp 4243 83
all 4244
imp 4245 83
= 3503 422
imp 4247 83
all 4248
imp 4249 83
imp 3172 3553
imp 4250 4251
spec 3568 3188 3569
spec 4252 5 4253
= 3503 69
imp 4255 83
all 4256
imp 4257 83
imp 120 4258
imp 116 4259
spec 3612 1 3613
spec 154 5 4261
spec 4260 1 4262
mp 107 4263 560
mp 107 4264 560
mp 4246 4254 4265
mp 262 560 560
intro 4267
intro 4268
mp 268 560 4269
intro 4270
dne 4271
mp 262 4266 4272
mp 4227 4242 4273
mp 4222 4223 4274
intro 4275
mp 199 4218 4276
intro 4277
intro 4278
gen 4279
gen 4280
mp 366 4215 4281
intro 4282
s 1422
+ 4284 1
= 4285 241
imp 4286 83
all 4287
imp 4288 83
= 7 4284
imp 4290 83
all 4291
imp 4292 83
* 51 17
s 4294
= 168 4295
imp 4296 83
all 4297
imp 4298 83
+ 4295 1
= 4300 5
imp 4301 83
all 4302
imp 4303 83
imp 4304 185
imp 4299 4305
imp 107 3102
imp 3240 4307
all 4308
s 55
spec 124 192 560
spec 4309 4310 4311
spec 4306 3188 4312
= 192 4310
= 6 1
imp 4315 185
spec 109 192 560
spec 4316 4310 4317
= 1 4284
= 4284 1
spec 15 1 560
spec 14 51 4321
+ 5 51
= 1 4323
= 4323 1
s 1773
+ 5 0
s 4327
= 4328 192
add0 1
law 4330
refl 4326
law 4332
subst 4329 1773 1 4331 4333
addS 1 0
law 4335
subst 4325 4326 192 4334 4336
refl 2163
law 4338
subst 4324 2163 192 4337 4339
= 4284 192
spec 56 1 560
refl 4310
law 4343
subst 4341 55 1 4342 4344
subst 4320 192 2163 4340 4345
subst 4320 2163 221 4322 4346
subst 4319 4310 221 4347 4344
subst 4315 2163 221 4322 4340
subst 4315 221 4310 4348 4349
mp 4314 4318 4350
mp 4293 4313 4351
= 4300 422
imp 4353 83
all 4354
imp 4355 83
imp 3172 4304
imp 4356 4357
* 51 111
s 4359
+ 4360 1
= 4361 17
imp 4362 83
all 4363
imp 4364 83
= 4361 5
imp 4366 83
all 4367
imp 4368 83
imp 107 4369
imp 4365 4370
all 4371
spec 124 4310 560
spec 4372 3188 4373
spec 4358 3188 4374
= 4300 69
imp 4376 83
all 4377
imp 4378 83
imp 107 4379
imp 343 4380
imp 328 4381
= 4300 147
imp 4383 83
all 4384
imp 4385 83
imp 107 4386
imp 343 4387
imp 3318 4388
all 4389
all 4390
spec 355 51 560
spec 4391 1 4392
spec 4390 1 4393
spec 4382 1 4394
mp 305 4395 560
spec 3453 1 3458
mp 3451 4397 3460
mp 305 4398 560
mp 398 4396 4399
spec 91 1 560
mp 91 4400 4401
mp 4289 4375 4402
= 3188 3188
= 241 1
imp 4405 3172
spec 109 3188 560
spec 4406 3188 4407
refl 3188
law 4409
mp 4404 4408 4410
mp 254 4403 4411
mp 4289 4352 4412
intro 4413
gen 4414
mp 362 4283 4415
intro 4416
= 345 3886
imp 4418 83
all 4419
imp 4420 83
* 2640 111
s 4422
+ 4423 1
* 3125 111
= 4424 4425
imp 4426 83
all 4427
imp 4428 83
+ 4425 1
= 4430 5
imp 4431 83
all 4432
imp 4433 83
= 4424 5
imp 4435 83
all 4436
imp 4437 83
imp 4434 4438
imp 4429 4439
* 2653 126
s 4441
+ 4442 1
= 4443 17
imp 4444 83
all 4445
imp 4446 83
= 4443 5
imp 4448 83
all 4449
imp 4450 83
imp 107 4451
imp 4447 4452
all 4453
* 270 5
s 147
spec 124 4456 560
spec 4454 4455 4457
spec 4440 70 4458
+ 145 51
+ 4460 1
= 4461 3886
imp 4462 83
all 4463
imp 4464 83
= 345 4460
imp 4466 83
all 4467
imp 4468 83
+ 4422 51
= 4424 4470
imp 4471 83
all 4472
imp 4473 83
+ 4470 1
= 4475 5
imp 4476 83
all 4477
imp 4478 83
imp 4479 4438
imp 4474 4480
+ 147 51
spec 4454 4482 4457
spec 4481 4455 4483
= 4456 4482
= 344 1
imp 4486 4438
spec 109 4456 560
spec 4487 4482 4488
* 5 111
+ 51 4490
= 1 4460
= 4460 1
+ 4490 51
* 17 126
+ 4495 1
+ 1 4495
= 4496 4497
spec 15 4490 560
spec 4498 51 4499
= 4460 2163
* 1 126
= 2631 4502
spec 66 111 560
spec 4503 5 4504
refl 4482
law 4506
subst 4501 147 4490 4505 4507
subst 4493 4494 4491 4500 4508
subst 4492 4482 4491 4509 4507
s 4490
+ 4495 51
= 1 4512
= 4512 1
+ 4490 0
s 4515
+ 4495 0
s 4517
= 4518 192
add0 4490
law 4520
refl 4516
law 4522
subst 4519 4515 4490 4521 4523
addS 4490 0
law 4525
subst 4514 4516 4511 4524 4526
refl 4494
law 4528
subst 4513 4494 4511 4527 4529
= 344 192
refl 4456
law 4532
subst 4531 147 4490 4505 4533
subst 4486 4511 4494 4530 4534
subst 4486 4494 4491 4500 4535
subst 4486 4491 4482 4510 4536
mp 4485 4489 4537
mp 4469 4484 4538
+ 145 17
+ 4540 1
= 4541 3886
imp 4542 83
all 4543
imp 4544 83
= 4461 4540
imp 4546 83
all 4547
imp 4548 83
+ 4422 111
= 4475 4550
imp 4551 83
all 4552
imp 4553 83
+ 4550 1
= 4555 5
imp 4556 83
all 4557
imp 4558 83
imp 4559 4479
imp 4554 4560
+ 4441 51
+ 4562 1
= 4563 17
imp 4564 83
all 4565
imp 4566 83
= 4563 5
imp 4568 83
all 4569
imp 4570 83
imp 107 4571
imp 4567 4572
all 4573
+ 147 5
spec 124 4482 560
spec 4574 4575 4576
spec 4561 4455 4577
= 146 145
imp 4579 83
all 4580
imp 4581 83
+ 4422 1
= 4583 4422
imp 4584 83
all 4585
imp 4586 83
+ 4422 5
= 4475 4588
imp 4589 83
all 4590
imp 4591 83
imp 398 4592
imp 4587 4593
+ 4441 1
= 4595 4441
imp 4596 83
all 4597
imp 4598 83
+ 4441 17
+ 4600 1
+ 4441 5
= 4601 4602
imp 4603 83
all 4604
imp 4605 83
imp 107 4606
imp 4599 4607
all 4608
* 2870 2640
+ 4610 1
= 4611 111
imp 4612 83
all 4613
imp 4614 83
+ 4610 17
+ 4616 1
= 4617 134
imp 4618 83
all 4619
imp 4620 83
imp 107 4621
imp 4615 4622
all 4623
all 4624
spec 143 147 560
spec 4625 147 4626
spec 4609 51 4627
spec 4594 5 4628
spec 91 147 560
mp 4582 4629 4630
mp 343 4631 560
mp 4549 4578 4632
= 4575 4455
= 4540 1
imp 4635 4559
spec 109 4575 560
spec 4636 4455 4637
+ 5 4490
= 1 3886
= 3886 1
+ 51 111
* 4642 5
+ 51 126
* 4644 17
= 4645 1
+ 1422 147
+ 4294 145
= 4648 1
+ 5 147
+ 17 145
= 4651 25
refl 4650
law 4653
subst 4652 147 4490 4505 4654
+ 1 145
= 4648 4656
spec 56 5 560
refl 4647
law 4659
subst 4657 1422 5 4658 4660
subst 4649 4650 4639 4655 4661
* 4644 1
+ 55 2631
= 4663 4664
spec 1478 111 1479
spec 4665 5 4666
subst 4646 4647 4639 4662 4667
= 3886 3429
= 334 1
+ 111 51
spec 2757 51 2758
+ 126 51
= 1 4673
= 4673 1
+ 111 0
s 4676
+ 126 0
s 4678
= 4679 192
add0 111
law 4681
refl 4677
law 4683
subst 4680 4676 111 4682 4684
addS 111 0
law 4686
subst 4675 4677 270 4685 4687
refl 4671
law 4689
subst 4674 4671 270 4688 4690
subst 4670 4671 4642 4672 4691
refl 4455
law 4693
subst 4669 270 4642 4692 4694
subst 4641 4643 4639 4668 4695
subst 4640 4455 4639 4696 4694
+ 4490 5
spec 4498 5 4499
= 4540 42
refl 4575
law 4701
subst 4700 147 4490 4505 4702
subst 4635 4698 4639 4699 4703
subst 4635 4639 4455 4697 4704
mp 4634 4638 4705
mp 4545 4633 4706
mp 4465 4539 4707
mp 4421 4459 4708
= 3126 126
imp 4710 83
all 4711
imp 4712 83
= 4430 2884
imp 4714 83
all 4715
imp 4716 83
imp 120 4717
imp 4713 4718
= 3144 2640
imp 4720 83
all 4721
imp 4722 83
= 3224 2813
imp 4724 83
all 4725
imp 4726 83
imp 107 4727
imp 4723 4728
all 4729
s 2870
+ 4731 1
= 4732 111
imp 4733 83
all 4734
imp 4735 83
* 4731 17
+ 4737 1
= 4738 147
imp 4739 83
all 4740
imp 4741 83
imp 107 4742
imp 4736 4743
all 4744
all 4745
spec 156 270 560
spec 4746 17 4747
spec 4730 5 4748
spec 4719 1 4749
mp 339 4750 560
mp 107 4751 560
mp 3891 4709 4752
intro 4753
intro 4754
intro 4755
gen 4756
gen 4757
gen 4758
gen 4759
mp 356 4417 4760
intro 4761
= 17 51
imp 4763 83
imp 3476 319
imp 4764 4765
imp 497 4766
spec 323 5 560
spec 4767 1 4768
mp 297 4769 560
= 51 5
imp 305 3409
spec 188 51 560
spec 4772 5 4773
mp 328 4774 560
subst 467 5 51 560 3937
mp 4771 4775 4776
intro 4777
mp 299 4770 4778
spec 3477 1 3478
mp 185 4780 560
mp 186 4779 4781
intro 4782
intro 4783
intro 4784
gen 4785
gen 4786
mp 333 4762 4787
intro 4788
mp 315 560 560
intro 4790
intro 4791
mp 317 560 4792
intro 4793
dne 4794
spec 314 5 4795
mp 297 4796 560
mp 299 4797 560
mp 103 560 4798
intro 4799
intro 4800
intro 4801
intro 4802
gen 4803
gen 4804
mp 324 4789 4805
intro 4806
= 250 167
imp 4808 83
all 4809
imp 4810 83
s 167
+ 4812 1
= 4813 244
imp 4814 83
all 4815
imp 4816 83
imp 4817 83
imp 4811 4818
imp 4819 83
imp 4820 83
all 4821
imp 4822 83
imp 292 4823
all 4824
= 250 0
imp 4826 83
all 4827
imp 4828 83
= 221 244
imp 4830 83
all 4831
imp 4832 83
imp 4833 83
imp 4829 4834
imp 4835 83
imp 4836 83
all 4837
imp 4838 83
ind 292
spec 4837 0 560
mp 229 4841 560
intro 4842
mp 4839 4840 4843
= 250 334
imp 4845 83
all 4846
imp 4847 83
s 334
+ 4849 1
= 4850 244
imp 4851 83
all 4852
imp 4853 83
imp 4854 83
imp 4848 4855
imp 4856 83
imp 4857 83
all 4858
imp 4859 83
imp 439 4860
spec 288 5 560
spec 4861 1 4862
mp 269 4863 560
mp 286 560 4864
intro 4865
gen 4866
mp 291 560 4867
intro 4868
dne 4869
intro 4870
gen 4871
mp 4825 4844 4872
mp 293 4807 4873
intro 4874
= 3817 167
imp 4876 83
all 4877
imp 4878 83
s 6
* 4880 4880
= 4813 4881
imp 4882 83
all 4883
imp 4884 83
imp 4885 83
imp 4879 4886
imp 4887 83
spec 284 192 560
* 4812 4812
= 7 4890
imp 4891 83
all 4892
imp 4893 83
imp 4894 83
imp 3830 4895
imp 4896 83
= 8 3156
imp 4898 83
all 4899
imp 4900 83
= 244 1
imp 4901 4902
imp 3830 4903
spec 213 3833 560
spec 4904 6 4905
= 276 5
imp 4907 83
all 4908
imp 4909 83
imp 4910 83
= 8 270
imp 4912 83
all 4913
imp 4914 83
imp 4911 4915
spec 239 6 560
spec 4916 3833 4917
mp 4818 4918 560
mp 4879 4906 4919
mp 266 560 560
intro 4921
intro 4922
mp 268 560 4923
intro 4924
dne 4925
mp 266 4920 4926
spec 257 192 560
subst 4897 3833 6 4927 4928
mp 4888 4889 4929
intro 4930
mp 286 560 4931
intro 4932
spec 284 1 560
= 25 167
imp 4935 83
all 4936
imp 4937 83
imp 120 3172
imp 427 4939
= 3503 17
imp 4941 83
all 4942
imp 4943 83
imp 107 3553
imp 4944 4945
all 4946
spec 124 3188 560
spec 4947 5 4948
spec 4940 6 4949
mp 262 4950 4272
spec 101 5 560
mp 4938 4951 4952
mp 4811 560 4953
mp 4817 4954 560
intro 4955
mp 4820 4934 4956
intro 4957
mp 286 560 4958
intro 4959
mp 4818 4933 4960
intro 4961
dne 4962
intro 4963
gen 4964
gen 4965
mp 289 4875 4966
intro 4967
spec 91 3188 560
mp 254 560 4969
spec 248 1 560
mp 248 4970 4971
intro 4972
gen 4973
mp 258 4968 4974
intro 4975
s 3188
+ 1 1
+ 4977 4978
= 4979 3833
spec 246 4978 560
+ 5 5
+ 242 4982
= 4983 1
+ 1 3188
+ 1 4985
+ 51 4986
= 1 244
* 221 221
* 654 654
= 4990 1
+ 221 4985
spec 658 1 659
spec 657 4985 4993
* 1 221
+ 1418 4995
* 51 654
* 5 654
+ 4997 4998
= 4999 1
+ 221 4995
+ 654 4998
= 5002 655
= 4998 1
+ 52 3188
+ 4105 241
+ 1 241
= 5006 5007
spec 53 1 560
refl 5005
law 5010
subst 5008 52 1 5009 5011
* 5 221
+ 4105 59
= 5013 5014
spec 74 1 560
spec 73 51 5016
spec 5015 1 5017
subst 5004 5005 4985 5012 5018
refl 5001
law 5020
subst 5003 4995 4985 5019 5021
+ 1 4998
= 4999 5023
= 4997 1
+ 222 1422
= 5026 1
+ 51 55
+ 51 1422
= 5029 221
refl 5028
law 5031
subst 5030 55 1 4342 5032
+ 1 1422
= 5026 5034
refl 1419
law 5036
subst 5035 222 51 1408 5037
subst 5027 5028 221 5033 5038
spec 1420 1 1427
subst 5025 1419 221 5039 5040
refl 4996
law 5042
subst 5024 1418 221 5041 5043
subst 5000 5001 4992 5022 5044
spec 1478 1 1479
spec 1477 221 5046
subst 4991 4996 4992 5045 5047
subst 4991 4992 4987 4994 5048
* 221 192
* 654 6
= 5051 1475
refl 5050
law 5053
subst 5052 192 221 4349 5054
* 1 6
= 244 5056
refl 3833
law 5058
subst 5057 192 221 4349 5059
subst 4902 5050 4989 5055 5060
subst 4902 4989 4987 5049 5061
subst 4988 3833 4987 5062 5059
+ 51 3188
+ 5064 4978
+ 51 241
+ 5066 4982
= 5067 1
+ 3188 4978
+ 51 5069
+ 241 4982
+ 51 5071
= 5072 221
= 5071 1
+ 3188 1
+ 1 5075
+ 241 5
+ 5 5077
= 5078 8
= 250 5007
spec 15 3188 560
spec 5080 1 5081
refl 5076
law 5083
subst 5079 5075 4985 5082 5084
+ 241 8
+ 5 250
= 5086 5087
+ 422 8
+ 5 423
= 5089 5090
all 5091
spec 34 3188 560
spec 5092 1 5093
spec 5088 1 5094
subst 5074 5076 4986 5085 5095
refl 5070
law 5097
subst 5073 5069 4986 5096 5098
+ 5066 1
+ 51 250
= 5100 5101
spec 658 3188 659
spec 5102 4978 5103
subst 5068 5070 4987 5099 5104
+ 1 4982
= 4983 5106
= 242 1
+ 3188 51
spec 5080 51 5081
+ 241 51
= 1 5111
= 5111 1
+ 3188 0
s 5114
+ 241 0
s 5116
= 5117 192
add0 3188
law 5119
refl 5115
law 5121
subst 5118 5114 3188 5120 5122
addS 3188 0
law 5124
subst 5113 5115 4977 5123 5125
refl 5109
law 5127
subst 5112 5109 4977 5126 5128
subst 5108 5109 5064 5110 5129
refl 4979
law 5131
subst 5107 4977 5064 5130 5132
subst 4984 5065 4987 5105 5133
subst 4984 4987 3833 5063 5134
mp 4980 4981 5135
intro 5136
gen 5137
mp 249 4976 5138
intro 5139
imp 203 83
spec 234 5 2120
mp 5141 5142 560
mp 185 560 5143
intro 5144
dne 5145
intro 5146
gen 5147
gen 5148
mp 240 5140 5149
intro 5150
mp 203 3951 2949
spec 4110 1 4111
subst 312 1 5 560 3483
mp 103 5153 5154
mp 107 560 5155
intro 5156
mp 370 5152 5157
intro 5158
gen 5159
gen 5160
mp 236 5151 5161
intro 5162
+ 215 0
= 5164 0
spec 218 0 560
= 5164 1
+ 0 0
add0 0
law 5169
= 5164 1773
mul0 0
law 5172
refl 5164
law 5174
subst 5171 215 0 5173 5175
subst 5167 5168 0 5170 5176
mp 5165 5166 5177
intro 5178
mp 220 560 5179
= 1114 222
spec 224 0 560
= 1114 1
= 1 222
refl 222
law 5185
subst 5184 222 51 1408 5186
subst 5183 51 222 5187 1118
mp 5181 5182 5188
intro 5189
mp 226 5180 5190
intro 5191
mp 229 5163 5192
intro 5193
spec 3352 1 3353
spec 4308 5 5195
imp 3476 3102
imp 120 5197
spec 209 5 560
spec 5198 1 5199
mp 107 5200 560
mp 186 5201 560
mp 185 5196 5202
mp 203 5203 560
mp 4222 4223 5204
intro 5205
dne 5206
intro 5207
intro 5208
gen 5209
gen 5210
mp 214 5194 5211
intro 5212
spec 197 1 560
mp 191 5214 560
spec 337 1 560
+ 334 5
= 5217 1
= 1 132
refl 134
law 5220
subst 5219 134 17 560 5221
subst 2659 17 134 5222 2661
= 5217 127
subst 467 5 192 560 3937
+ 1 111
+ 51 5226
+ 111 192
+ 126 6
= 1 5229
= 5229 1
+ 111 221
+ 126 654
= 5233 1
+ 51 112
+ 51 2678
= 5236 221
spec 2757 1 2758
refl 5235
law 5239
subst 5237 112 5226 5238 5240
+ 126 221
+ 51 127
= 5242 5243
+ 2640 8
+ 5 2696
= 5245 5246
all 5247
spec 34 111 560
spec 5248 51 5249
spec 5244 1 5250
subst 5234 5235 5227 5241 5251
= 5229 127
refl 5228
law 5254
subst 5253 192 221 4349 5255
subst 5231 5232 5227 5252 5256
subst 5230 5228 5227 5257 5255
+ 4642 1
+ 4644 5
= 5260 1
+ 4644 1
= 5262 5243
spec 658 111 659
spec 5263 1 5264
subst 5261 5235 5227 5241 5265
= 5217 13
refl 432
law 5268
subst 5267 270 4642 4692 5269
subst 5218 5259 5227 5266 5270
subst 5218 5227 5228 5258 5271
subst 5224 192 5 5225 5272
subst 5218 134 17 5223 5273
mp 3237 5216 5274
intro 5275
mp 339 560 5276
intro 5277
gen 5278
mp 195 5215 5279
intro 5280
dne 5281
mp 3240 560 5282
intro 5283
= 111 1
= 111 112
subst 312 1 0 560 3483
= 1 4676
+ 17 0
add0 17
law 5290
refl 5289
law 5292
subst 5288 5289 17 5291 5293
subst 5286 0 1 5287 5294
subst 5285 25 5 560 5295
mp 37 560 5296
intro 5297
dne 5298
mp 3240 560 5299
intro 5300
mp 191 5284 5301
intro 5302
dne 5303
mp 3240 560 5304
intro 5305
gen 5306
mp 106 560 5307
intro 5308
dne 5309
intro 5310
intro 5311
gen 5312
gen 5313
mp 210 5213 5314
intro 5315
= 8 167
imp 5317 83
all 5318
imp 5319 83
imp 237 5320
all 5321
imp 205 5322
all 5323
imp 96 83
imp 5325 482
all 5326
ind 205
mp 96 560 3053
intro 5329
dne 5330
intro 5331
gen 5332
mp 5327 5328 5333
= 25 270
imp 5335 83
all 5336
imp 5337 83
= 8 334
imp 5339 83
all 5340
imp 5341 83
spec 174 1 560
spec 173 17 5343
spec 3627 1 560
= 335 6
imp 5346 83
all 5347
imp 5348 83
imp 3621 5349
spec 174 17 560
spec 5350 1 5351
mp 120 5352 560
subst 3199 192 5 5225 5353
mp 3240 560 5354
intro 5355
mp 2941 5345 5356
mp 2945 5344 5357
subst 5342 192 5 5225 5358
mp 5338 560 5359
intro 5360
gen 5361
mp 195 5215 5362
intro 5363
dne 5364
mp 5320 560 5365
intro 5366
spec 96 6 560
subst 4915 0 1 5287 5368
mp 5320 560 5369
intro 5370
mp 191 5367 5371
intro 5372
dne 5373
intro 5374
gen 5375
intro 5376
gen 5377
mp 5324 5334 5378
mp 206 5316 5379
intro 5380
= 192 0
imp 5382 83
= 6 192
imp 5384 83
all 5385
imp 5386 83
imp 5383 5387
imp 197 5388
all 5389
= 0 0
imp 5391 83
= 0 192
imp 5393 83
all 5394
imp 5395 83
imp 5392 5396
ind 197
mp 5391 560 3468
intro 5399
dne 5400
intro 5401
mp 5397 5398 5402
= 192 192
spec 5385 1 560
refl 192
law 5406
mp 5404 5405 5407
intro 5408
intro 5409
intro 5410
gen 5411
mp 5390 5403 5412
mp 198 5381 5413
intro 5414
mp 185 5196 560
spec 109 1 560
spec 108 5 5417
subst 467 5 1 560 3937
mp 312 5418 5419
mp 203 5416 5420
mp 4222 4223 5421
intro 5422
intro 5423
gen 5424
gen 5425
mp 189 5415 5426
intro 5427
nz 1
law 5429
+ 5 192
= 5431 4327
+ 1 6
= 5433 1773
= 6 0
imp 5434 5435
+ 1 167
= 5437 13
= 167 5
imp 5438 5439
all 5440
spec 46 192 560
spec 5441 0 5442
spec 5436 5 5443
+ 17 6
= 5445 1
+ 167 5
= 5447 1
= 1 5289
add0 5
law 5450
refl 4327
law 5452
subst 5449 4327 5 5451 5453
subst 5448 5 4327 5454 560
+ 51 13
= 1 5447
+ 51 17
+ 5458 5
= 5459 1
+ 51 18
= 5461 221
= 25 42
spec 15 5 560
spec 5463 1 5464
refl 656
law 5466
subst 5462 8 13 5465 5467
+ 5458 1
+ 51 25
= 5469 5470
spec 658 5 659
spec 5471 1 5472
subst 5460 656 5456 5468 5473
= 5447 13
= 167 1
spec 5463 51 5464
+ 17 51
= 1 5478
= 5478 1
s 5289
= 5481 192
refl 4328
law 5483
subst 5482 4327 5 5451 5484
addS 5 0
law 5486
subst 5480 4328 6 5485 5487
refl 4323
law 5489
subst 5479 4323 6 5488 5490
subst 5476 4323 654 5477 5491
refl 7
law 5493
subst 5475 6 654 5492 5494
subst 5448 655 5456 5474 5495
subst 5457 7 5456 5496 5494
+ 5 221
+ 17 654
= 5499 1
+ 17 221
= 5501 5470
+ 111 8
+ 5 112
= 5503 5504
all 5505
spec 34 5 560
spec 5506 51 5507
spec 5502 1 5508
subst 5500 656 5456 5468 5509
= 5445 25
refl 5431
law 5512
subst 5511 192 221 4349 5513
subst 5446 5498 5456 5510 5514
subst 5446 5456 7 5497 5515
subst 5446 7 4327 5455 5516
mp 5432 5444 5517
mp 5382 5430 5518
mp 83 560 5519
intro 5520
gen 5521
mp 178 560 5522
intro 5523
dne 5524
intro 5525
gen 5526
mp 181 5428 5527
intro 5528
spec 3345 1 560
+ 270 5
= 5531 192
= 1 134
refl 25
law 5534
subst 5533 25 5 560 5535
subst 467 5 25 5536 3937
= 5531 1
+ 51 42
s 25
s 134
= 1 5541
= 5541 1
+ 42 51
+ 5 111
+ 5545 51
= 5546 1
+ 1 5458
= 5498 656
spec 34 1 560
spec 33 51 5550
spec 5549 17 5551
+ 1 5478
+ 5 4671
= 5554 8
= 112 5226
spec 15 17 560
spec 5556 51 5557
refl 5553
law 5559
subst 5555 5478 5458 5558 5560
+ 5545 1
= 5562 5504
spec 23 1 560
spec 22 17 5564
spec 5563 51 5565
subst 5547 5553 5548 5561 5566
subst 5547 5548 5539 5552 5567
s 42
= 1 5546
+ 42 0
s 5571
+ 5545 0
s 5573
= 5574 192
add0 42
law 5576
refl 5572
law 5578
subst 5575 5571 42 5577 5579
addS 42 0
law 5581
subst 5547 5572 5569 5580 5582
refl 5544
law 5584
subst 5570 5544 5569 5583 5585
= 5541 192
spec 5556 1 5557
refl 5540
law 5589
subst 5587 25 42 5588 5590
subst 5543 5569 5544 5586 5591
subst 5543 5544 5539 5568 5592
subst 5542 5540 5539 5593 5590
+ 4642 5
= 5595 1
+ 51 134
= 5597 221
refl 5470
law 5599
subst 5598 25 42 5588 5600
= 5259 5235
spec 658 17 659
spec 5602 1 5603
subst 5596 5470 5539 5601 5604
= 5531 13
= 270 1
= 1 4671
= 4671 1
= 4677 192
refl 5481
law 5611
subst 5610 5289 17 5291 5612
addS 17 0
law 5614
subst 5609 5481 167 5613 5615
refl 5478
law 5617
subst 5608 5478 167 5616 5618
subst 5607 5478 5458 5558 5619
refl 168
law 5621
subst 5606 167 5458 5620 5622
subst 5538 5469 5539 5605 5623
subst 5538 5539 5540 5594 5624
subst 5532 25 5 5537 5625
mp 169 5530 5626
intro 5627
mp 3347 560 5628
intro 5629
gen 5630
mp 106 560 5631
intro 5632
dne 5633
intro 5634
gen 5635
gen 5636
mp 175 5529 5637
intro 5638
spec 129 1 560
+ 112 5
= 5641 18
= 2679 112
= 2678 111
imp 5643 5644
+ 2640 17
+ 5646 1
= 5647 8
= 5646 5
imp 5648 5649
all 5650
spec 40 112 560
spec 5651 17 5652
spec 5645 5 5653
+ 2678 17
= 5655 1
+ 1 5545
+ 132 5
= 1 5658
= 5658 1
+ 17 126
+ 5661 5
= 5662 1
+ 5 5226
spec 5506 1 5507
spec 32 111 5665
+ 17 2678
= 5667 25
refl 5504
law 5669
subst 5668 112 5226 5238 5670
+ 5661 1
+ 17 127
= 5672 5673
= 158 5503
all 5675
spec 23 5 560
spec 5676 111 5677
spec 5674 1 5678
subst 5663 5504 5664 5671 5679
subst 5663 5664 5657 5666 5680
= 5658 13
spec 2757 5 2758
refl 158
law 5684
subst 5682 134 5545 5683 5685
subst 5660 5562 5657 5681 5686
subst 5659 158 5657 5687 5685
+ 5226 5
+ 5 126
+ 5690 17
= 5691 1
+ 1 134
+ 5 132
= 5694 8
refl 5693
law 5696
subst 5695 134 5545 5683 5697
+ 5690 1
+ 5 127
= 5699 5700
spec 22 111 5564
spec 5701 5 5702
subst 5692 5693 5657 5698 5703
= 5655 42
refl 5641
law 5706
subst 5705 112 5226 5238 5707
subst 5656 5689 5657 5704 5708
subst 5656 5657 158 5688 5709
subst 5656 158 18 560 5710
mp 5642 5654 5711
mp 113 5640 5712
intro 5713
mp 131 560 5714
intro 5715
gen 5716
mp 161 560 5717
intro 5718
dne 5719
intro 5720
gen 5721
gen 5722
gen 5723
mp 166 5639 5724
intro 5725
= 4583 145
imp 5727 83
all 5728
imp 5729 83
= 4595 4422
imp 5731 83
all 5732
imp 5733 83
+ 4490 2631
+ 4422 5735
= 5736 145
spec 5732 5735 560
+ 4495 64
+ 4441 5739
* 1 111
= 5740 5741
= 1 2640
+ 2653 17
= 1 5744
refl 2690
law 5746
subst 5745 2690 126 560 5747
refl 126
law 5749
subst 5743 126 2690 5748 5750
* 5744 5
+ 4495 5752
+ 4441 5753
* 5744 1
= 5754 5755
= 1 2678
refl 112
law 5758
subst 5757 112 17 560 5759
subst 2659 17 112 5760 2661
= 5754 1
* 1 2640
* 111 2640
+ 4490 5764
+ 5763 5765
+ 64 5766
* 2690 112
* 5744 2678
= 1 5769
= 5769 1
+ 5 2640
* 5772 5226
+ 17 2653
* 5774 5690
= 5775 1
+ 64 4490
+ 5763 5764
+ 5777 5778
+ 3426 4495
* 5 2653
* 126 2653
+ 5781 5782
+ 5780 5783
= 5784 1
+ 4490 5778
+ 64 5786
+ 4495 5783
+ 3426 5788
+ 3426 1
= 5789 5790
+ 5781 1
+ 4495 5792
+ 5781 4496
= 5793 5794
+ 5764 8
+ 5764 1
+ 5 5797
= 5796 5798
all 5799
spec 34 4490 560
spec 5800 5763 5801
spec 5795 5764 5802
refl 5787
law 5804
subst 5791 5786 5766 5803 5805
+ 5780 1
+ 3426 4496
= 5807 5808
* 17 111
+ 5810 5
+ 5811 1
+ 5810 8
= 5812 5813
all 5814
spec 23 64 560
spec 5815 4490 5816
spec 5809 5778 5817
subst 5785 5787 5767 5806 5818
* 5 5226
* 2640 5226
+ 5820 5821
* 17 5690
* 2653 5690
+ 5823 5824
= 5825 1
+ 5777 5821
+ 5780 5824
= 5828 5807
= 5824 1
+ 2641 4422
+ 2897 4441
= 5832 1
+ 5763 4422
+ 5781 4441
= 5835 5792
* 1 2653
= 2654 5837
spec 66 2640 560
spec 5838 111 5839
refl 5834
law 5841
subst 5836 4422 5764 5840 5842
+ 1 4441
= 5832 5844
spec 5838 1 5839
refl 5831
law 5847
subst 5845 2641 5763 5846 5848
subst 5833 5834 5778 5843 5849
* 2653 8
+ 2897 2654
= 5851 5852
spec 3003 1 3004
spec 5853 111 5854
subst 5830 5831 5778 5850 5855
refl 5827
law 5857
subst 5829 5821 5778 5856 5858
+ 1 5824
= 5825 5860
= 5823 1
+ 59 4490
+ 69 4495
= 5864 4497
refl 5863
law 5866
subst 5865 59 64 3432 5867
* 111 8
+ 147 485
= 5869 5870
all 5871
spec 74 5 560
spec 5872 1 5873
spec 72 111 5874
subst 5862 5863 5777 5868 5875
refl 5822
law 5877
subst 5861 5820 5777 5876 5878
subst 5826 5827 5779 5859 5879
* 5774 1
+ 70 2654
= 5881 5882
* 134 1
+ 485 59
= 5884 5885
all 5886
spec 80 5 560
spec 5887 2640 5888
spec 5883 5226 5889
subst 5776 5822 5779 5880 5890
subst 5776 5779 5767 5819 5891
* 5772 112
* 5774 2678
= 5894 5881
refl 5893
law 5896
subst 5895 112 5226 5238 5897
* 1 2678
= 5769 5899
+ 1 2653
= 2892 5901
spec 15 2640 560
spec 5902 5 5903
refl 5768
law 5905
subst 5900 2690 5772 5904 5906
subst 5771 5893 5773 5898 5907
subst 5771 5773 5767 5892 5908
subst 5770 5768 5767 5909 5906
+ 5763 4490
+ 64 5911
+ 5764 5912
+ 5781 4495
+ 3426 5914
+ 5782 5915
= 5916 1
+ 5764 5911
+ 64 5918
+ 5782 5914
+ 3426 5920
= 5921 5790
= 5920 1
+ 5764 4490
+ 5763 5924
+ 5782 4495
+ 5781 5926
= 5927 5792
+ 5782 1
+ 1 5782
= 5929 5930
spec 15 5764 560
spec 5931 4490 5932
refl 5925
law 5934
subst 5928 5924 5765 5933 5935
+ 5782 5792
+ 5781 5929
= 5937 5938
* 2640 2870
+ 5940 8
+ 5940 1
+ 5 5942
= 5941 5943
all 5944
spec 34 5764 560
spec 5945 5763 5946
spec 5939 4490 5947
subst 5923 5925 5766 5936 5948
refl 5919
law 5950
subst 5922 5918 5766 5949 5951
+ 5782 5790
+ 3426 5929
= 5953 5954
spec 5945 64 5946
spec 5955 5911 5956
subst 5917 5919 5767 5952 5957
* 2690 1
+ 4490 5959
+ 5764 5960
+ 5782 5753
= 5962 5929
= 5753 1
+ 64 5763
+ 4490 5965
+ 3426 5781
+ 4495 5967
= 5968 1
+ 4490 5763
+ 64 5970
+ 4495 5781
+ 3426 5972
= 5973 5790
spec 4498 5763 4499
refl 5971
law 5976
subst 5974 5970 5911 5975 5977
+ 4495 5790
= 5979 5808
spec 5800 64 5801
spec 5980 5763 5981
subst 5969 5971 5912 5978 5982
= 5753 4496
= 5752 1
* 5772 1
* 5774 5
= 5987 1
+ 59 2641
+ 69 2897
= 5990 1
+ 64 2641
+ 3426 2897
= 5993 5790
refl 5992
law 5995
subst 5994 2641 5763 5846 5996
= 5990 2970
refl 5989
law 5999
subst 5998 59 64 3432 6000
subst 5991 5992 5965 5997 6001
spec 5883 1 5889
subst 5988 5989 5965 6002 6003
= 5752 64
refl 5959
law 6006
subst 6005 2690 5772 5904 6007
subst 5985 5986 5965 6004 6008
refl 5960
law 6010
subst 5984 5959 5965 6009 6011
subst 5964 5966 5912 5983 6012
refl 5961
law 6014
subst 5963 5960 5912 6013 6015
+ 1 5753
= 5754 6017
+ 4422 5960
refl 6019
law 6020
subst 6018 4422 5764 5840 6021
subst 5762 5961 5913 6016 6022
subst 5762 5913 5767 5958 6023
subst 5762 5767 5768 5910 6024
subst 5756 112 17 5761 6025
subst 5742 2690 126 5751 6026
mp 5737 5738 6027
intro 6028
mp 5734 560 6029
intro 6030
gen 6031
mp 115 560 6032
intro 6033
dne 6034
mp 5730 560 6035
intro 6036
gen 6037
mp 130 560 6038
intro 6039
dne 6040
intro 6041
intro 6042
gen 6043
gen 6044
gen 6045
gen 6046
mp 157 5726 6047
intro 6048
+ 2640 111
+ 6050 1
= 6051 132
imp 6052 83
all 6053
imp 6054 83
+ 2653 126
+ 6056 1
= 6057 6050
imp 6058 83
all 6059
imp 6060 83
+ 6050 8
= 6062 132
spec 6059 8 560
+ 6056 18
= 6065 5226
+ 5744 1
= 6065 6067
= 6065 1
+ 111 2640
+ 5 6070
+ 1 6071
+ 2690 112
+ 5744 2678
= 1 6074
= 6074 1
+ 5772 5226
+ 5774 5690
= 6078 1
+ 1 6070
+ 5 6080
spec 32 6070 5665
+ 2640 5226
+ 5 6083
+ 2653 5690
+ 17 6085
= 6086 25
= 6085 1
+ 1 6050
+ 5 6056
= 6090 8
spec 5902 111 5903
refl 6089
law 6093
subst 6091 6050 6070 6092 6094
+ 2653 8
+ 5 2892
= 6096 6097
+ 2870 8
+ 5 2904
= 6099 6100
all 6101
spec 34 2640 560
spec 6102 1 6103
spec 6098 111 6104
subst 6088 6089 6080 6095 6105
refl 6084
law 6107
subst 6087 6083 6080 6106 6108
+ 5774 1
+ 17 2892
= 6110 6111
spec 5676 2640 5677
spec 6112 5226 6113
subst 6079 6084 6081 6109 6114
subst 6079 6081 6072 6082 6115
+ 5772 112
+ 5774 2678
= 6118 6110
refl 6117
law 6120
subst 6119 112 5226 5238 6121
+ 1 2678
= 6074 6123
refl 6073
law 6125
subst 6124 2690 5772 5904 6126
subst 6076 6117 6077 6122 6127
subst 6076 6077 6072 6116 6128
subst 6075 6073 6072 6129 6126
+ 6070 13
+ 126 2653
+ 5 17
+ 6132 6133
= 6134 1
+ 1 5772
+ 111 6136
+ 5 5774
+ 126 6138
= 6139 1
+ 111 5772
+ 1 6141
+ 126 5774
+ 5 6143
= 6144 8
+ 126 25
= 6146 5673
spec 5248 5 5249
spec 6147 2640 6148
refl 6142
law 6150
subst 6145 6141 6071 6149 6151
+ 126 8
= 6153 5700
spec 5248 1 5249
spec 6154 5772 6155
subst 6140 6142 6072 6152 6156
+ 2640 13
+ 111 6158
+ 2653 6133
+ 126 6160
= 6161 127
= 6160 1
+ 1 2690
+ 5 5744
= 6165 8
refl 6164
law 6167
subst 6166 2690 5772 5904 6168
spec 6098 5 6104
subst 6163 6164 6136 6169 6170
refl 6159
law 6172
subst 6162 6158 6136 6171 6173
+ 6132 1
+ 126 2892
= 6175 6176
= 2691 5245
all 6178
spec 23 111 560
spec 6179 2640 6180
spec 6177 13 6181
subst 6135 6159 6137 6174 6182
subst 6135 6137 6072 6157 6183
+ 6070 8
+ 6132 18
= 6186 6175
refl 6185
law 6188
subst 6187 8 13 5465 6189
+ 1 18
= 6065 6191
refl 6062
law 6193
subst 6192 6050 6070 6092 6194
subst 6069 6185 6131 6190 6195
subst 6069 6131 6072 6184 6196
subst 6069 6072 6073 6130 6197
subst 6068 112 17 5761 6198
subst 6066 2690 126 5751 6199
mp 6063 6064 6200
intro 6201
mp 6061 560 6202
intro 6203
gen 6204
mp 115 560 6205
intro 6206
dne 6207
mp 6055 560 6208
intro 6209
gen 6210
mp 130 560 6211
intro 6212
dne 6213
intro 6214
intro 6215
gen 6216
gen 6217
gen 6218
gen 6219
mp 144 6049 6220
intro 6221
= 6153 17
spec 3602 8 560
+ 2640 18
= 6225 1
= 6225 13
= 1 126
= 1 5646
refl 2678
law 6230
subst 6229 2678 111 560 6231
refl 111
law 6233
subst 6228 111 2678 6232 6234
+ 1 5690
+ 5646 5
= 1 6237
= 6237 1
+ 17 2640
+ 6240 5
= 6241 1
+ 5 2756
spec 32 126 5665
+ 17 2690
= 6245 25
+ 1 2640
= 2696 6247
spec 15 126 560
spec 6248 1 6249
refl 5700
law 6251
subst 6246 127 2756 6250 6252
+ 6240 1
+ 17 2696
= 6254 6255
spec 5676 126 5677
spec 6256 1 6257
subst 6242 5700 6243 6253 6258
subst 6242 6243 6236 6244 6259
= 6237 13
spec 6248 5 6249
refl 2679
law 6263
subst 6261 2678 5690 6262 6264
subst 6239 5699 6236 6260 6265
subst 6238 2679 6236 6266 6264
+ 126 13
+ 2640 6133
= 6269 1
+ 5 5646
= 6271 8
refl 6123
law 6273
subst 6272 2678 5690 6262 6274
all 6098
spec 34 126 560
spec 6276 1 6277
spec 5247 5 6278
subst 6270 6123 6236 6275 6279
= 6225 2696
refl 6153
law 6282
subst 6281 8 13 5465 6283
subst 6226 6268 6236 6280 6284
subst 6226 6236 2679 6267 6285
subst 6227 2678 111 6235 6286
subst 6226 112 17 5761 6287
mp 6223 6224 6288
intro 6289
mp 3604 560 6290
intro 6291
gen 6292
mp 115 560 6293
intro 6294
dne 6295
mp 4101 560 6296
intro 6297
gen 6298
mp 115 560 6299
intro 6300
dne 6301
intro 6302
intro 6303
gen 6304
gen 6305
gen 6306
mp 125 6222 6307
intro 6308
= 4327 1
spec 105 0 560
= 5289 1
subst 6312 5 1 560 5451
mp 6310 6311 6313
intro 6314
intro 6315
gen 6316
gen 6317
mp 110 6309 6318
intro 6319
= 2163 192
spec 99 51 560
= 1 6
subst 6323 192 221 4349 5407
subst 4325 221 192 6324 4322
mp 6321 6322 6325
intro 6326
gen 6327
mp 102 6320 6328
intro 6329
spec 94 1 560
spec 3 1 560
mp 3 6331 6332
intro 6333
gen 6334
mp 97 6330 6335
intro 6336
= 1773 1
spec 89 0 560
mp 6338 6339 4331
intro 6340
gen 6341
mp 92 6337 6342
intro 6343
* 1 0
= 6345 0
spec 84 0 560
mul0 1
law 6348
mp 6346 6347 6349
intro 6350
gen 6351
mp 87 6344 6352
intro 6353
* 2636 5
= 6355 1
* 1 18
* 5 2636
= 6358 1
+ 3429 64
+ 4490 3426
= 6361 1
+ 70 64
+ 147 3426
= 6364 4006
spec 66 1 560
spec 65 5 6366
refl 6363
law 6368
subst 6365 64 59 6367 6369
+ 1 3426
= 6361 6371
spec 65 17 6366
refl 6360
law 6374
subst 6372 3429 70 6373 6375
subst 6362 6363 77 6370 6376
* 5 112
+ 4490 59
= 6378 6379
spec 73 17 5016
spec 6380 5 6381
subst 6359 6360 77 6377 6382
* 2636 1
* 1 2636
= 6384 6385
spec 66 18 560
spec 6386 1 6387
subst 6356 6357 77 6383 6388
gen 6389
gen 6390
gen 6391
mp 81 6354 6392
intro 6393
* 17 5431
* 17 192
+ 69 6396
= 6395 6397
imp 72 6398
all 6399
* 5 1773
* 5 0
+ 59 6402
= 6401 6403
ind 72
* 17 4327
= 6406 1
= 69 1
+ 59 0
+ 69 0
+ 69 1
= 6410 6411
= 1 4050
mul0 5
law 6414
refl 6402
law 6416
subst 6413 6402 0 6415 6417
refl 6409
law 6419
subst 6412 0 6402 6418 6420
= 1 6410
add0 59
law 6423
subst 6422 6409 59 6424 6420
subst 6408 6409 6403 6421 6425
= 6406 70
refl 6401
law 6428
subst 6427 1773 1 4331 6429
subst 6407 59 6403 6426 6430
mp 6404 6405 6431
* 111 5445
= 6433 1
* 17 9
s 18
* 111 6436
= 6437 1
+ 68 17
* 111 18
+ 6440 111
= 6441 1
+ 71 17
+ 3530 147
+ 6444 111
= 6445 1
+ 70 17
+ 69 6447
+ 147 111
+ 3530 6449
= 6450 3531
* 111 6
= 1 6452
mulS 17 1
law 6454
refl 6396
law 6456
subst 6453 6396 6447 6455 6457
refl 6448
law 6459
subst 6451 6447 6396 6458 6460
+ 6444 1
+ 3530 4006
= 6462 6463
+ 3540 5
+ 6465 1
+ 3540 8
= 6466 6467
all 6468
spec 23 69 560
spec 6469 70 6470
spec 6464 17 6471
subst 6446 6448 6397 6461 6472
= 6441 5226
refl 6439
law 6475
subst 6474 68 71 560 6476
subst 6442 6443 6397 6473 6477
mulS 17 8
law 6479
subst 6438 6439 6397 6478 6480
= 6433 485
addS 5 1
law 6483
refl 6395
law 6485
subst 6482 5431 9 6484 6486
subst 6434 6435 6397 6481 6487
intro 6488
gen 6489
mp 6400 6432 6490
gen 6491
gen 6492
mp 75 6394 6493
intro 6494
* 5 192
* 192 5
= 6496 6497
imp 65 6498
all 6499
= 6345 48
ind 65
= 6402 1
subst 4156 48 0 4154 4158
subst 6503 0 48 6504 6349
mp 6501 6502 6505
* 17 6
= 6507 1
+ 59 5
+ 69 17
= 6510 1
+ 64 5
* 6 17
= 1 6513
spec 62 1 560
spec 61 5 6515
refl 6497
law 6517
subst 6514 6497 6512 6516 6518
= 6510 42
refl 6509
law 6521
subst 6520 59 64 560 6522
subst 6511 6512 6497 6519 6523
mulS 5 1
law 6525
subst 6508 6509 6497 6524 6526
intro 6527
gen 6528
mp 6500 6506 6529
gen 6530
mp 67 6495 6531
intro 6532
* 6 192
+ 6496 192
= 6534 6535
imp 61 6536
all 6537
* 192 0
+ 6345 0
= 6539 6540
ind 61
* 6 0
= 6543 1
+ 6402 0
= 1 6545
add0 6345
law 6547
refl 6540
law 6549
subst 6546 6540 6345 6548 6550
= 1 6402
refl 6345
law 6553
subst 6552 6345 0 6349 6554
subst 3414 6345 6540 6551 6555
mul0 192
law 6557
subst 6544 0 6540 6556 6558
mp 6541 6542 6559
* 167 6
= 6561 1
+ 58 6
* 167 5
+ 6564 167
= 6565 1
+ 60 6
+ 69 5
+ 6568 167
= 6569 1
+ 60 5
s 6571
+ 6568 17
s 6573
= 6574 1
+ 6509 1
s 6576
+ 6510 5
s 6578
= 6579 1
+ 6509 192
+ 6510 6
= 6582 5433
= 1 6507
refl 6496
law 6585
subst 6584 6496 6509 6526 6586
refl 6581
law 6588
subst 6583 6509 6496 6587 6589
= 1 6582
addS 6509 1
law 6592
subst 6591 6581 6577 6593 6589
subst 6580 6581 6535 6590 6594
= 6574 192
+ 6568 1
+ 6411 5
= 6597 6598
+ 3530 5
+ 6600 1
+ 3531 5
= 6601 6602
all 6603
spec 29 59 560
spec 6604 1 6605
spec 6599 5 6606
refl 6572
law 6608
subst 6596 6571 6576 6607 6609
subst 6575 6577 6535 6595 6610
addS 60 5
law 6612
subst 6570 6572 6535 6611 6613
= 6565 5437
refl 6563
law 6616
subst 6615 58 60 560 6617
subst 6566 6567 6535 6614 6618
mulS 6 1
law 6620
subst 6562 6563 6535 6619 6621
intro 6622
gen 6623
mp 6538 6560 6624
gen 6625
mp 63 6533 6626
intro 6627
* 51 192
= 6629 192
imp 56 6630
all 6631
* 51 0
= 6633 0
ind 56
mul0 51
law 6636
mp 6634 6635 6637
* 51 6
= 6639 1
+ 55 51
+ 1422 51
= 6642 1
+ 55 0
s 6644
+ 1422 0
s 6646
= 6647 1
subst 4341 55 1 560 4344
= 6647 192
add0 55
law 6651
refl 6645
law 6653
subst 6650 6644 55 6652 6654
subst 6648 4310 192 6649 6655
addS 55 0
law 6657
subst 6643 6645 192 6656 6658
mulS 51 1
law 6660
subst 6640 6641 192 6659 6661
intro 6662
gen 6663
mp 6632 6638 6664
mp 57 6628 6665
intro 6666
= 4105 1
+ 6345 1
+ 6402 5
= 6670 1
= 6670 13
refl 6669
law 6673
subst 6672 6345 0 6349 6674
subst 6671 2 1 6332 6675
mulS 1 0
law 6677
subst 6668 6669 1 6676 6678
gen 6679
mp 54 6667 6680
intro 6681
* 0 192
= 6683 0
imp 49 6684
all 6685
= 215 0
ind 49
mp 6687 6688 5173
* 0 6
= 6690 1
+ 48 0
+ 4155 0
= 6693 1
add0 48
law 6695
subst 6694 48 0 560 6696
mulS 0 1
law 6698
subst 6691 6692 0 6697 6699
intro 6700
gen 6701
mp 6686 6689 6702
mp 50 6682 6703
intro 6704
= 112 25
= 111 17
imp 6706 6707
= 127 8
= 126 5
imp 6709 6710
all 6711
spec 40 17 560
spec 6712 5 6713
spec 6708 1 6714
= 134 1
= 5545 1
spec 14 5 4321
subst 6717 13 8 6718 560
subst 6716 42 8 6719 5588
mp 36 6715 6720
intro 6721
gen 6722
gen 6723
gen 6724
mp 47 6705 6725
intro 6726
+ 17 192
= 6728 5431
imp 6729 37
imp 38 6730
all 6731
= 4327 1773
imp 6733 103
ind 38
subst 6312 1773 1 4331 560
subst 3475 4327 1 6736 5454
intro 6737
mp 6734 6735 6738
= 5540 9
inj 25 8
law 6741
+ 111 6
= 6743 1
subst 6744 5431 9 6484 560
= 1 6743
addS 17 1
law 6747
refl 6728
law 6749
subst 6746 6728 5540 6748 6750
subst 5543 6728 9 6745 6751
mp 6740 6742 6752
mp 36 560 6753
intro 6754
intro 6755
gen 6756
mp 6732 6739 6757
gen 6758
gen 6759
mp 41 6727 6760
intro 6761
+ 111 18
= 6763 1
+ 2636 5
= 6765 1
+ 6133 1
+ 2746 1
+ 17 112
= 6768 6769
spec 5676 17 5677
spec 6770 1 6771
= 6765 13
spec 5556 5 5557
refl 19
law 6775
subst 6773 18 6133 6774 6776
subst 6766 6767 31 6772 6777
= 1 6765
+ 2636 1
+ 111 25
= 6780 6781
= 2679 6153
all 6783
spec 23 17 560
spec 6784 5 6785
spec 6782 1 6786
subst 6779 19 20 6787 6776
subst 6764 19 31 6778 6788
gen 6789
gen 6790
gen 6791
mp 35 6762 6792
intro 6793
+ 17 13
+ 134 17
= 1 6796
spec 6784 1 6785
spec 5675 5 6798
refl 26
law 6800
subst 6797 26 6795 6799 6801
= 6763 112
refl 20
law 6804
subst 6803 8 13 5465 6805
subst 6764 6795 26 6802 6806
subst 6766 20 26 6807 6787
gen 6808
gen 6809
gen 6810
mp 30 6794 6811
intro 6812
+ 18 192
+ 17 5431
= 6814 6815
imp 21 6816
all 6817
+ 8 0
+ 5 1773
= 6819 6820
ind 21
+ 18 0
= 6823 1
= 18 25
= 1 4327
refl 1773
law 6827
subst 6826 1773 1 4331 6828
refl 8
law 6830
subst 6825 1 1773 6829 6831
add0 8
law 6833
subst 6824 8 6820 6832 6834
mp 6821 6822 6835
+ 2636 6
= 6837 1
s 19
s 6765
= 6840 1
s 20
s 6763
= 6843 1
+ 17 9
+ 111 6436
= 6846 112
= 1 5445
subst 6848 5431 9 6484 5513
refl 6845
law 6850
subst 6847 9 5431 6849 6851
= 1 6846
addS 17 8
law 6854
subst 6853 6845 6842 6855 6851
subst 6844 6845 6815 6852 6856
= 6840 192
refl 6839
law 6859
subst 6858 19 20 560 6860
subst 6841 6842 6815 6857 6861
addS 18 1
law 6863
subst 6838 6839 6815 6862 6864
intro 6865
gen 6866
mp 6818 6836 6867
gen 6868
gen 6869
mp 24 6813 6870
intro 6871
+ 192 5
= 5431 6873
imp 14 6874
all 6875
= 1773 2
ind 14
= 1 2680
refl 2
law 6880
subst 6879 2 1 6332 6881
subst 6310 1 2 6882 4331
mp 6877 6878 6883
= 6436 1
s 13
+ 6 17
= 1 6887
spec 11 1 560
spec 10 5 6889
refl 6873
law 6891
subst 6888 6873 6886 6890 6892
= 6436 192
refl 9
law 6895
subst 6894 8 13 560 6896
subst 6885 6886 6873 6893 6897
subst 5446 9 6873 6898 6484
intro 6899
gen 6900
mp 6876 6884 6901
gen 6902
mp 16 6872 6903
intro 6904
+ 6 192
s 5431
= 6906 6907
imp 10 6908
all 6909
+ 192 0
= 6911 4326
ind 10
+ 6 0
= 6914 1
subst 5384 1 1773 6829 5407
add0 192
law 6917
subst 6915 192 4326 6916 6918
mp 6912 6913 6919
+ 167 6
= 6921 1
s 7
s 5447
= 6924 1
s 9
s 6436
= 6927 192
refl 6926
law 6929
subst 6928 9 5431 6849 6930
= 6924 192
refl 6923
law 6933
subst 6932 7 9 560 6934
subst 6925 6926 6907 6931 6935
addS 6 1
law 6937
subst 6922 6923 6907 6936 6938
intro 6939
gen 6940
mp 6910 6920 6941
gen 6942
mp 12 6905 6943
intro 6944
+ 0 192
= 6946 192
imp 3 6947
all 6948
= 5168 0
ind 3
mp 6950 6951 5170
+ 0 6
= 6953 1
s 2
s 2680
= 6956 192
refl 6955
law 6958
subst 6957 2 1 560 6959
addS 0 1
law 6961
subst 6954 6955 192 6960 6962
intro 6963
gen 6964
mp 6949 6952 6965
mp 4 6945 6966"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((((∀ n0 : Nat, ((((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))) → False)) → False) → ((∀ n0 : Nat, (((∀ n1 : Nat, (((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))) → False)) → False) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))) → False)) → False) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∃ n0 : Nat, (((Nat.succ (Nat.succ 0)) + n0) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))) ∧ (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))) → (((n0 = (Nat.succ 0)) → False) → (n0 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))) :=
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
