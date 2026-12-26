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
s 2
s 3
s 4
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
s 21
s 22
s 23
s 24
s 25
s 26
s 27
s 28
s 29
s 30
s 31
s 32
s 33
s 34
s 35
s 36
s 37
s 38
s 39
s 40
s 41
s 42
s 43
s 44
s 45
s 46
s 47
s 48
s 49
s 50
s 51
s 52
s 53
s 54
s 55
s 56
s 57
s 58
s 59
s 60
s 61
s 62
s 63
s 64
s 65
s 66
s 67
s 68
s 69
s 70
s 71
s 72
s 73
s 74
s 75
s 76
s 77
s 78
s 79
s 80
s 81
s 82
s 83
s 84
s 85
s 86
s 87
s 88
s 89
s 90
s 91
s 92
s 93
s 94
s 95
s 96
s 97
s 98
s 99
s 100
s 101
s 102
s 103
s 104
s 105
s 106
s 107
s 108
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
* 128 64
v n0
+ 129 130
v n1
= 131 132
bot
imp 133 134
all 135
imp 136 134
+ 2 130
* 1 132
s 139
= 138 140
imp 141 134
all 142
imp 143 134
v n2
* 130 140
+ 146 1
= 145 147
imp 148 134
all 149
imp 150 134
imp 151 134
imp 144 152
imp 153 134
s 145
+ 155 130
v n6
= 156 157
imp 158 134
all 159
imp 160 134
s 132
+ 162 130
v n3
* 155 164
s 165
= 163 166
imp 167 134
all 168
imp 169 134
v n4
* 130 166
+ 172 132
= 171 173
imp 174 134
all 175
imp 176 134
imp 177 134
imp 170 178
imp 179 134
* 132 2
s 181
+ 182 130
s 155
* 184 164
s 185
= 183 186
imp 187 134
all 188
imp 189 134
* 130 186
+ 191 181
= 171 192
imp 193 134
all 194
imp 195 134
imp 196 134
imp 190 197
imp 198 134
imp 180 199
imp 161 200
all 201
all 202
s 164
+ 204 130
s 171
* 206 132
s 207
= 205 208
imp 209 134
all 210
imp 211 134
* 130 208
+ 213 164
= 145 214
imp 215 134
all 216
imp 217 134
imp 218 134
imp 212 219
imp 220 134
imp 221 134
imp 203 222
imp 223 134
imp 224 134
imp 154 225
imp 226 134
imp 227 134
all 228
imp 229 134
imp 230 134
all 231
imp 232 134
+ 1 130
= 234 132
imp 235 134
all 236
imp 237 134
* 132 132
* 129 239
+ 240 130
= 241 164
imp 242 134
all 243
imp 244 134
* 4 129
* 246 239
= 205 247
imp 248 134
all 249
imp 250 134
imp 251 134
imp 245 252
imp 253 134
imp 254 134
imp 238 255
imp 256 134
imp 257 134
imp 233 258
imp 259 134
imp 260 134
all 261
imp 262 134
imp 263 134
all 264
imp 265 134
imp 137 266
all 267"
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
+ 57 0
= 222 8
imp 223 95
all 224
imp 225 95
imp 226 203
all 227
= 222 9
imp 229 95
all 230
imp 231 95
all 232
s 118
= 10 234
imp 235 95
all 236
imp 237 95
* 234 0
+ 239 8
= 240 20
imp 241 95
all 242
imp 243 95
imp 244 95
imp 238 245
imp 246 95
imp 247 95
all 248
imp 249 95
all 250
all 251
= 10 118
imp 253 95
all 254
imp 255 95
+ 75 0
= 257 118
imp 258 95
imp 256 259
imp 260 95
imp 261 95
all 262
imp 263 95
imp 264 95
all 265
imp 266 95
imp 226 267
all 268
all 269
= 20 1
= 8 1
imp 271 272
= 222 118
imp 274 95
all 275
imp 276 95
= 10 133
imp 278 95
all 279
imp 280 95
* 118 20
+ 282 0
= 283 133
imp 284 95
imp 281 285
imp 286 95
imp 287 95
all 288
imp 289 95
imp 277 290
imp 291 95
imp 273 292
imp 293 95
imp 261 294
all 295
all 296
all 297
all 298
imp 272 197
= 222 20
imp 301 95
all 302
imp 303 95
imp 304 264
imp 305 95
imp 300 306
imp 307 95
imp 308 95
all 309
imp 310 95
all 311
all 312
s 57
+ 314 0
* 57 8
s 316
= 315 317
imp 318 95
all 319
imp 320 95
* 0 317
+ 322 57
= 20 323
imp 324 95
all 325
imp 326 95
imp 327 95
imp 321 328
imp 329 95
= 175 1
imp 331 95
all 332
imp 333 95
* 174 118
s 335
= 10 336
imp 337 95
all 338
imp 339 95
* 0 336
+ 341 8
= 133 342
imp 343 95
all 344
imp 345 95
imp 346 95
imp 340 347
imp 348 95
v n5
* 8 350
s 351
+ 352 0
s 174
* 354 118
s 355
= 353 356
imp 357 95
all 358
imp 359 95
* 0 356
+ 361 351
= 133 362
imp 363 95
all 364
imp 365 95
imp 366 95
imp 360 367
imp 368 95
imp 349 369
imp 334 370
all 371
all 372
imp 330 95
imp 373 374
imp 375 95
imp 376 95
imp 330 377
imp 378 95
imp 379 95
all 380
imp 381 95
imp 382 95
all 383
imp 384 95
all 385
= 10 20
imp 387 95
all 388
imp 389 95
= 28 57
imp 391 95
all 392
imp 393 95
= 1 1
imp 394 395
imp 197 395
= 315 20
imp 398 95
all 399
imp 400 95
v n7
* 8 402
s 403
+ 404 0
= 405 356
imp 406 95
all 407
imp 408 95
+ 361 403
= 133 410
imp 411 95
all 412
imp 413 95
imp 414 95
imp 409 415
imp 416 95
imp 349 417
imp 334 418
all 419
all 420
+ 234 0
= 422 317
imp 423 95
all 424
imp 425 95
+ 322 118
= 20 427
imp 428 95
all 429
imp 430 95
imp 431 95
imp 426 432
imp 433 95
imp 434 95
imp 421 435
imp 436 95
imp 437 95
imp 330 438
imp 439 95
imp 440 95
all 441
imp 442 95
imp 443 95
all 444
imp 445 95
* 8 118
= 175 447
imp 448 95
all 449
imp 450 95
imp 451 95
imp 210 452
imp 453 95
imp 454 95
imp 446 455
imp 456 95
imp 457 95
all 458
imp 459 95
imp 226 460
imp 401 461
imp 462 95
imp 397 463
imp 464 95
imp 465 95
imp 396 466
imp 467 95
imp 390 468
all 469
all 470
= 315 118
imp 472 95
all 473
imp 474 95
= 119 57
imp 476 95
all 477
imp 478 95
imp 479 197
v n6
= 175 481
imp 482 95
all 483
imp 484 95
v n8
* 8 486
s 487
+ 488 0
= 489 356
imp 490 95
all 491
imp 492 95
+ 361 487
= 133 494
imp 495 95
all 496
imp 497 95
imp 498 95
imp 493 499
imp 500 95
imp 349 501
imp 485 502
all 503
all 504
s 133
* 506 8
s 507
= 422 508
imp 509 95
all 510
imp 511 95
* 0 508
+ 513 118
= 20 514
imp 515 95
all 516
imp 517 95
imp 518 95
imp 512 519
imp 520 95
imp 521 95
imp 505 522
imp 523 95
imp 524 95
imp 330 525
imp 526 95
imp 527 95
all 528
imp 529 95
imp 530 95
all 531
imp 532 95
= 11 118
imp 534 95
all 535
imp 536 95
* 8 133
= 422 538
imp 539 95
all 540
imp 541 95
imp 542 95
imp 537 543
imp 544 95
imp 545 95
imp 533 546
imp 547 95
imp 548 95
all 549
imp 550 95
imp 304 551
imp 475 552
imp 553 95
imp 300 554
imp 555 95
imp 556 95
imp 480 557
imp 558 95
imp 559 551
imp 304 560
imp 475 561
all 562
all 563
all 564
imp 206 390
all 566
all 567
imp 192 95
imp 569 210
all 570
all 571
= 315 133
imp 573 95
all 574
imp 575 95
= 134 57
imp 577 95
all 578
imp 579 95
imp 580 272
= 175 402
imp 582 95
all 583
imp 584 95
v n9
* 8 586
s 587
+ 588 0
= 589 356
imp 590 95
all 591
imp 592 95
+ 361 587
= 133 594
imp 595 95
all 596
imp 597 95
imp 598 95
imp 593 599
imp 600 95
imp 349 601
imp 585 602
all 603
all 604
s 350
* 606 8
s 607
= 422 608
imp 609 95
all 610
imp 611 95
* 0 608
+ 613 118
= 20 614
imp 615 95
all 616
imp 617 95
imp 618 95
imp 612 619
imp 620 95
imp 621 95
imp 605 622
imp 623 95
imp 624 95
imp 330 625
imp 626 95
imp 627 95
all 628
imp 629 95
imp 630 95
all 631
imp 632 95
= 11 133
imp 634 95
all 635
imp 636 95
+ 506 0
= 638 351
imp 639 95
all 640
imp 641 95
imp 642 95
imp 637 643
imp 644 95
imp 645 95
imp 633 646
imp 647 95
imp 648 95
all 649
imp 650 95
imp 277 651
imp 576 652
imp 653 95
imp 273 654
imp 655 95
imp 656 95
imp 581 657
imp 658 95
imp 542 659
imp 537 660
imp 533 661
imp 277 662
imp 576 663
all 664
all 665
all 666
all 667
= 638 606
imp 669 95
all 670
imp 671 95
+ 507 118
= 673 350
* 506 0
+ 675 20
= 676 350
imp 677 210
imp 674 678
imp 672 679
all 680
all 681
all 682
all 683
all 684
all 685
= 175 234
imp 687 95
all 688
imp 689 95
+ 239 20
= 691 133
imp 692 95
all 693
imp 694 95
imp 695 95
imp 690 696
imp 697 95
= 240 133
imp 699 95
all 700
imp 701 95
imp 702 95
imp 238 703
imp 704 95
imp 705 110
imp 698 706
all 707
all 708
all 709
all 710
* 336 0
+ 712 8
= 713 133
imp 714 95
all 715
imp 716 95
imp 717 95
imp 340 718
imp 719 95
imp 349 720
all 721
all 722
all 723
all 724
* 234 133
s 726
= 175 727
imp 728 95
all 729
imp 730 95
* 0 727
+ 732 20
= 350 733
imp 734 95
all 735
imp 736 95
imp 737 95
imp 731 738
imp 739 95
= 10 727
imp 741 95
all 742
imp 743 95
+ 732 8
= 350 745
imp 746 95
all 747
imp 748 95
imp 749 95
imp 744 750
imp 751 95
imp 752 110
imp 740 753
all 754
all 755
all 756
all 757
all 758
* 8 481
s 760
+ 761 0
= 762 356
imp 763 95
all 764
imp 765 95
+ 361 760
= 133 767
imp 768 95
all 769
imp 770 95
imp 771 95
imp 766 772
imp 773 95
imp 349 774
imp 334 775
all 776
all 777
imp 778 435
imp 779 95
imp 780 95
imp 330 781
imp 782 95
imp 783 95
all 784
imp 785 95
imp 786 95
all 787
imp 788 95
= 0 57
imp 789 790
all 791
all 792
imp 720 349
all 794
all 795
all 796
all 797
imp 349 95
all 799
imp 800 95
all 801
all 802
all 803
s 481
= 175 805
imp 806 95
all 807
imp 808 95
imp 809 418
all 810
all 811
s 506
* 813 8
s 814
= 422 815
imp 816 95
all 817
imp 818 95
* 0 815
+ 820 118
= 20 821
imp 822 95
all 823
imp 824 95
imp 825 95
imp 819 826
imp 827 95
imp 828 95
imp 812 829
imp 830 95
imp 831 95
imp 330 832
imp 833 95
imp 834 95
all 835
imp 836 95
imp 837 95
all 838
imp 839 95
imp 585 502
all 841
all 842
imp 843 622
imp 844 95
imp 845 95
imp 330 846
imp 847 95
imp 848 95
all 849
imp 850 95
imp 851 95
all 852
imp 853 95
* 0 118
= 8 855
imp 856 95
imp 854 857
imp 858 95
imp 859 95
all 860
imp 861 95
imp 840 862
all 863
all 864
all 865
= 222 75
imp 867 95
all 868
imp 869 95
imp 226 870
imp 304 871
all 872
all 873
imp 485 418
all 875
all 876
imp 877 522
imp 878 95
imp 879 95
imp 330 880
imp 881 95
imp 882 95
all 883
imp 884 95
imp 885 95
all 886
imp 887 95
imp 888 226
all 889
all 890
imp 226 891
all 892
= 638 118
imp 894 95
all 895
imp 896 95
s 152
+ 898 0
= 899 154
imp 900 95
all 901
imp 902 95
imp 114 903
imp 304 904
imp 897 905
all 906
all 907
all 908
all 909
imp 479 272
imp 197 272
= 175 538
imp 913 95
all 914
imp 915 95
imp 916 95
imp 210 917
imp 918 95
imp 919 95
imp 854 920
imp 921 95
imp 922 95
all 923
imp 924 95
imp 226 925
imp 475 926
imp 927 95
imp 912 928
imp 929 95
imp 930 95
imp 911 931
imp 932 95
imp 888 933
imp 475 934
all 935
all 936
all 937
* 118 0
= 939 20
imp 940 95
all 941
imp 942 95
= 939 75
imp 944 95
all 945
imp 946 95
imp 943 947
all 948
all 949
all 950
imp 179 114
all 952
all 953
= 28 75
imp 955 95
all 956
imp 957 95
imp 226 958
all 959
all 960
= 65 20
imp 962 95
all 963
imp 964 95
imp 537 965
imp 226 966
all 967
imp 127 95
imp 968 969
imp 970 95
imp 971 95
imp 226 972
imp 973 95
imp 974 95
all 975
imp 976 95
all 977
all 978
* 8 8
* 8 980
s 981
= 64 982
imp 983 95
all 984
imp 985 95
imp 226 986
all 987
* 282 65
* 154 76
= 989 990
all 991
all 992
all 993
all 994
= 222 133
imp 996 95
all 997
imp 998 95
= 65 350
imp 1000 95
all 1001
imp 1002 95
imp 637 1003
imp 226 1004
all 1005
= 28 118
imp 1007 95
all 1008
imp 1009 95
* 174 350
s 1011
* 1012 8
* 234 350
s 1014
* 1015 0
s 1016
= 1013 1017
imp 1018 95
all 1019
imp 1020 95
imp 1021 95
all 1022
imp 1023 95
imp 390 1024
imp 1010 1025
imp 1006 1026
imp 999 1027
all 1028
all 1029
all 1030
all 1031
s 76
* 8 1033
+ 1034 0
* 20 1035
s 1036
s 75
* 1038 1033
= 1037 1039
all 1040
all 1041
all 1042
= 65 118
imp 1044 95
all 1045
imp 1046 95
imp 210 1047
imp 226 1048
all 1049
* 9 133
s 1051
* 1052 0
* 727 20
s 1054
= 1053 1055
imp 1056 95
all 1057
imp 1058 95
imp 256 1059
all 1060
imp 1061 95
all 1062
imp 1063 95
imp 1050 1064
imp 304 1065
all 1066
all 1067
s 239
+ 282 8
* 1069 1070
+ 20 1071
* 0 1070
+ 1073 20
* 1074 234
+ 1075 8
= 1072 1076
all 1077
all 1078
all 1079
all 1080
* 727 0
= 1082 8
imp 1083 95
all 1084
imp 1085 95
+ 350 8
= 1087 733
imp 1088 95
all 1089
imp 1090 95
imp 1091 95
imp 731 1092
imp 1093 95
imp 1086 1094
imp 740 1095
all 1096
all 1097
all 1098
all 1099
all 1100
= 65 133
imp 1102 95
all 1103
imp 1104 95
imp 537 1105
imp 226 1106
all 1107
= 8 733
imp 1109 95
all 1110
imp 1111 95
imp 1112 95
imp 731 1113
imp 1114 95
= 175 350
imp 1116 95
all 1117
imp 1118 95
* 174 481
s 1120
= 10 1121
imp 1122 95
all 1123
imp 1124 95
* 0 1121
+ 1126 8
= 402 1127
imp 1128 95
all 1129
imp 1130 95
imp 1131 95
imp 1125 1132
imp 1133 95
= 118 1127
imp 1135 95
all 1136
imp 1137 95
imp 1138 95
imp 1125 1139
imp 1140 95
imp 1134 1141
imp 1119 1142
all 1143
all 1144
imp 1145 95
imp 1115 1146
imp 1147 95
imp 1148 95
all 1149
imp 1150 95
imp 537 1151
imp 1108 1152
imp 277 1153
all 1154
all 1155
all 1156
all 1157
imp 349 637
all 1159
all 1160
all 1161
all 1162
= 134 8
imp 1164 95
all 1165
imp 1166 95
* 174 133
s 1168
= 10 1169
imp 1170 95
all 1171
imp 1172 95
* 0 1169
+ 1174 8
= 118 1175
imp 1176 95
all 1177
imp 1178 95
imp 1179 95
imp 1173 1180
imp 1181 95
imp 1134 1182
imp 1119 1183
all 1184
all 1185
imp 1186 95
all 1187
imp 1188 95
imp 1167 1189
imp 968 1190
imp 226 1191
all 1192
all 1193
all 1194
all 1195
* 174 402
s 1197
= 10 1198
imp 1199 95
all 1200
imp 1201 95
* 0 1198
+ 1203 8
= 486 1204
imp 1205 95
all 1206
imp 1207 95
imp 1208 95
imp 1202 1209
imp 1210 95
imp 1211 349
imp 485 1212
all 1213
all 1214
imp 1215 95
imp 521 1216
imp 1217 95
imp 1218 95
all 1219
imp 1220 95
imp 1221 95
all 1222
imp 1223 95
all 1224
all 1225
all 1226
all 1227
* 174 486
s 1229
= 10 1230
imp 1231 95
all 1232
imp 1233 95
* 0 1230
+ 1235 8
= 586 1236
imp 1237 95
all 1238
imp 1239 95
imp 1240 95
imp 1234 1241
imp 1242 95
imp 1243 1134
imp 1119 1244
all 1245
all 1246
= 175 118
imp 1248 95
all 1249
imp 1250 95
= 350 1175
imp 1252 95
all 1253
imp 1254 95
imp 1255 95
imp 1173 1256
imp 1257 95
imp 1258 1134
imp 1251 1259
imp 1247 1260
all 1261
all 1262
all 1263
all 1264
all 1265
all 1266
all 1267
* 118 350
s 1269
+ 1270 0
= 1271 815
imp 1272 95
all 1273
imp 1274 95
+ 820 1269
= 20 1276
imp 1277 95
all 1278
imp 1279 95
imp 1280 95
imp 1275 1281
imp 1282 95
imp 1283 95
imp 812 1284
imp 1285 95
imp 1286 95
imp 330 1287
imp 1288 95
imp 1289 95
all 1290
imp 1291 95
imp 1292 95
all 1293
imp 1294 95
imp 888 1295
all 1296
all 1297
all 1298
= 315 8
imp 1300 95
all 1301
imp 1302 95
= 9 1
imp 1304 197
= 222 174
imp 1306 95
all 1307
imp 1308 95
= 11 234
imp 1310 95
all 1311
imp 1312 95
s 234
+ 1314 0
= 1315 538
imp 1316 95
all 1317
imp 1318 95
imp 1319 95
imp 1313 1320
imp 1321 95
imp 1322 95
imp 533 1323
imp 1324 95
imp 1325 95
all 1326
imp 1327 95
imp 1309 1328
imp 475 1329
imp 1330 95
imp 1305 1331
imp 1332 95
imp 1333 95
imp 480 1334
imp 1335 95
imp 1336 95
all 1337
imp 1338 95
all 1339
imp 1303 1340
all 1341
= 11 57
imp 1343 95
all 1344
imp 1345 95
imp 1346 395
imp 395 395
= 222 1
imp 1349 95
all 1350
imp 1351 95
= 11 1
imp 1353 95
all 1354
imp 1355 95
* 8 20
= 222 1357
imp 1358 95
all 1359
imp 1360 95
imp 1361 95
imp 1356 1362
imp 1363 95
imp 1364 95
imp 789 1365
imp 1366 95
imp 1367 95
all 1368
imp 1369 95
imp 1352 1370
imp 1303 1371
imp 1372 95
imp 1348 1373
imp 1374 95
imp 1375 95
imp 1347 1376
imp 1377 95
all 1378
imp 394 468
all 1380
all 1381
imp 559 95
all 1383
imp 1384 95
all 1385
all 1386
s 139
+ 1388 0
= 1389 141
imp 1390 95
all 1391
imp 1392 95
imp 114 1393
imp 897 1394
all 1395
all 1396
all 1397
all 1398
* 20 9
= 422 1400
imp 1401 95
all 1402
imp 1403 95
imp 308 1404
imp 304 1405
all 1406
all 1407
all 1408
+ 0 57
= 199 1410
all 1411
* 314 118
+ 1413 8
* 314 20
+ 1415 0
+ 1414 1416
+ 118 20
* 314 1418
+ 1419 11
= 1417 1420
all 1421
all 1422
all 1423
all 1424
* 314 0
+ 1426 314
* 314 1410
+ 1428 1
= 1427 1429
all 1430
+ 57 57
* 314 57
+ 1433 1
= 1432 1434
= 314 1434
+ 1434 57
+ 1433 57
= 1437 1438
* 314 8
+ 1440 0
* 20 1441
* 314 75
+ 1443 76
= 1442 1444
all 1445
all 1446
all 1447
* 314 1434
+ 1449 1
+ 1450 1434
* 314 1438
+ 1452 1
= 1451 1453
* 1434 1438
= 1455 1453
+ 1453 57
+ 1452 57
= 1457 1458
* 314 1453
+ 1460 1
+ 1461 1434
* 314 1458
+ 1463 1
= 1462 1464
* 1434 1458
= 1466 1464
+ 1464 57
+ 1463 57
= 1468 1469
* 314 1464
+ 1471 1
+ 1472 1434
* 314 1469
+ 1474 1
= 1473 1475
* 1434 1469
= 1477 1475
+ 1475 57
+ 1474 57
= 1479 1480
* 314 1475
+ 1482 1
+ 1483 1434
* 314 1480
+ 1485 1
= 1484 1486
* 1434 1480
= 1488 1486
+ 1486 57
+ 1485 57
= 1490 1491
* 314 1486
+ 1493 1
+ 1494 1434
* 314 1491
+ 1496 1
= 1495 1497
* 1434 1491
= 1499 1497
+ 1497 57
+ 1496 57
= 1501 1502
* 314 1497
+ 1504 1
+ 1505 1434
* 314 1502
+ 1507 1
= 1506 1508
* 1434 1502
= 1510 1508
+ 1508 57
+ 1507 57
= 1512 1513
* 314 1508
+ 1515 1
+ 1516 1434
* 314 1513
+ 1518 1
= 1517 1519
* 1434 1513
= 1521 1519
+ 1519 57
+ 1518 57
= 1523 1524
* 314 1519
+ 1526 1
+ 1527 1434
* 314 1524
+ 1529 1
= 1528 1530
* 1434 1524
= 1532 1530
+ 1530 57
+ 1529 57
= 1534 1535
* 314 1530
+ 1537 1
+ 1538 1434
* 314 1535
+ 1540 1
= 1539 1541
* 1434 1535
= 1543 1541
+ 1541 57
+ 1540 57
= 1545 1546
* 314 1541
+ 1548 1
+ 1549 1434
* 314 1546
+ 1551 1
= 1550 1552
* 1434 1546
= 1554 1552
+ 1552 57
+ 1551 57
= 1556 1557
* 314 1552
+ 1559 1
+ 1560 1434
* 314 1557
+ 1562 1
= 1561 1563
* 1434 1557
= 1565 1563
+ 1563 57
+ 1562 57
= 1567 1568
+ 1438 57
= 1570 1450
+ 1458 57
* 314 1450
+ 1573 1
= 1572 1574
+ 1469 57
* 314 1574
+ 1577 1
= 1576 1578
+ 1480 57
* 314 1578
+ 1581 1
= 1580 1582
+ 1491 57
* 314 1582
+ 1585 1
= 1584 1586
+ 1502 57
* 314 1586
+ 1589 1
= 1588 1590
+ 1513 57
* 314 1590
+ 1593 1
= 1592 1594
+ 1524 57
* 314 1594
+ 1597 1
= 1596 1598
+ 1535 57
* 314 1598
+ 1601 1
= 1600 1602
+ 1546 57
* 314 1602
+ 1605 1
= 1604 1606
+ 1557 57
* 314 1606
+ 1609 1
= 1608 1610
+ 57 1568
* 314 1610
+ 1613 1
= 1612 1614
s 314
= 1616 1438
s 1616
= 1618 1450
+ 1450 57
+ 1449 57
= 1620 1621
s 1618
= 1623 1621
+ 1621 57
= 1625 1453
s 1623
= 1627 1453
s 1627
= 1629 1458
s 1629
= 1631 1574
+ 1574 57
+ 1573 57
= 1633 1634
s 1631
= 1636 1634
+ 1634 57
* 314 1621
+ 1639 1
= 1638 1640
s 1636
= 1642 1640
+ 1640 57
+ 1639 57
= 1644 1645
s 1642
= 1647 1645
+ 1645 57
= 1649 1461
s 1647
= 1651 1461
+ 1461 57
+ 1460 57
= 1653 1654
s 1651
= 1656 1654
+ 1654 57
= 1658 1464
s 1656
= 1660 1464
s 1660
= 1662 1469
s 1662
= 1664 1578
+ 1578 57
+ 1577 57
= 1666 1667
s 1664
= 1669 1667
+ 1667 57
* 314 1634
+ 1672 1
= 1671 1673
s 1669
= 1675 1673
+ 1673 57
+ 1672 57
= 1677 1678
s 1675
= 1680 1678
+ 1678 57
* 314 1640
+ 1683 1
= 1682 1684
s 1680
= 1686 1684
+ 1684 57
+ 1683 57
= 1688 1689
s 1686
= 1691 1689
+ 1689 57
* 314 1645
+ 1694 1
= 1693 1695
s 1691
= 1697 1695
+ 1695 57
+ 1694 57
= 1699 1700
s 1697
= 1702 1700
+ 1700 57
* 314 1461
+ 1705 1
= 1704 1706
s 1702
= 1708 1706
+ 1706 57
+ 1705 57
= 1710 1711
s 1708
= 1713 1711
+ 1711 57
* 314 1654
+ 1716 1
= 1715 1717
s 1713
= 1719 1717
+ 1717 57
+ 1716 57
= 1721 1722
s 1719
= 1724 1722
+ 1722 57
= 1726 1472
s 1724
= 1728 1472
+ 1472 57
+ 1471 57
= 1730 1731
s 1728
= 1733 1731
+ 1731 57
= 1735 1475
s 1733
= 1737 1475
s 1737
= 1739 1480
s 1739
= 1741 1582
+ 1582 57
+ 1581 57
= 1743 1744
s 1741
= 1746 1744
+ 1744 57
* 314 1667
+ 1749 1
= 1748 1750
s 1746
= 1752 1750
+ 1750 57
+ 1749 57
= 1754 1755
s 1752
= 1757 1755
+ 1755 57
* 314 1673
+ 1760 1
= 1759 1761
s 1757
= 1763 1761
+ 1761 57
+ 1760 57
= 1765 1766
s 1763
= 1768 1766
+ 1766 57
* 314 1678
+ 1771 1
= 1770 1772
s 1768
= 1774 1772
+ 1772 57
+ 1771 57
= 1776 1777
s 1774
= 1779 1777
+ 1777 57
* 314 1684
+ 1782 1
= 1781 1783
s 1779
= 1785 1783
+ 1783 57
+ 1782 57
= 1787 1788
s 1785
= 1790 1788
+ 1788 57
* 314 1689
+ 1793 1
= 1792 1794
s 1790
= 1796 1794
+ 1794 57
+ 1793 57
= 1798 1799
s 1796
= 1801 1799
+ 1799 57
* 314 1695
+ 1804 1
= 1803 1805
s 1801
= 1807 1805
+ 1805 57
+ 1804 57
= 1809 1810
s 1807
= 1812 1810
+ 1810 57
* 314 1700
+ 1815 1
= 1814 1816
s 1812
= 1818 1816
+ 1816 57
+ 1815 57
= 1820 1821
s 1818
= 1823 1821
+ 1821 57
* 314 1706
+ 1826 1
= 1825 1827
s 1823
= 1829 1827
+ 1827 57
+ 1826 57
= 1831 1832
s 1829
= 1834 1832
+ 1832 57
* 314 1711
+ 1837 1
= 1836 1838
s 1834
= 1840 1838
+ 1838 57
+ 1837 57
= 1842 1843
s 1840
= 1845 1843
+ 1843 57
* 314 1717
+ 1848 1
= 1847 1849
s 1845
= 1851 1849
+ 1849 57
+ 1848 57
= 1853 1854
s 1851
= 1856 1854
+ 1854 57
* 314 1722
+ 1859 1
= 1858 1860
s 1856
= 1862 1860
+ 1860 57
+ 1859 57
= 1864 1865
s 1862
= 1867 1865
+ 1865 57
* 314 1472
+ 1870 1
= 1869 1871
s 1867
= 1873 1871
+ 1871 57
+ 1870 57
= 1875 1876
s 1873
= 1878 1876
+ 1876 57
* 314 1731
+ 1881 1
= 1880 1882
s 1878
= 1884 1882
+ 1882 57
+ 1881 57
= 1886 1887
s 1884
= 1889 1887
+ 1887 57
= 1891 1483
s 1889
= 1893 1483
+ 1483 57
+ 1482 57
= 1895 1896
s 1893
= 1898 1896
+ 1896 57
= 1900 1486
s 1898
= 1902 1486
s 1902
= 1904 1491
s 1904
= 1906 1586
+ 1586 57
+ 1585 57
= 1908 1909
s 1906
= 1911 1909
+ 1909 57
* 314 1744
+ 1914 1
= 1913 1915
s 1911
= 1917 1915
+ 1915 57
+ 1914 57
= 1919 1920
s 1917
= 1922 1920
+ 1920 57
* 314 1750
+ 1925 1
= 1924 1926
s 1922
= 1928 1926
+ 1926 57
+ 1925 57
= 1930 1931
s 1928
= 1933 1931
+ 1931 57
* 314 1755
+ 1936 1
= 1935 1937
s 1933
= 1939 1937
+ 1937 57
+ 1936 57
= 1941 1942
s 1939
= 1944 1942
+ 1942 57
* 314 1761
+ 1947 1
= 1946 1948
s 1944
= 1950 1948
+ 1948 57
+ 1947 57
= 1952 1953
s 1950
= 1955 1953
+ 1953 57
* 314 1766
+ 1958 1
= 1957 1959
s 1955
= 1961 1959
+ 1959 57
+ 1958 57
= 1963 1964
s 1961
= 1966 1964
+ 1964 57
* 314 1772
+ 1969 1
= 1968 1970
s 1966
= 1972 1970
+ 1970 57
+ 1969 57
= 1974 1975
s 1972
= 1977 1975
+ 1975 57
* 314 1777
+ 1980 1
= 1979 1981
s 1977
= 1983 1981
+ 1981 57
+ 1980 57
= 1985 1986
s 1983
= 1988 1986
+ 1986 57
* 314 1783
+ 1991 1
= 1990 1992
s 1988
= 1994 1992
+ 1992 57
+ 1991 57
= 1996 1997
s 1994
= 1999 1997
+ 1997 57
* 314 1788
+ 2002 1
= 2001 2003
s 1999
= 2005 2003
+ 2003 57
+ 2002 57
= 2007 2008
s 2005
= 2010 2008
+ 2008 57
* 314 1794
+ 2013 1
= 2012 2014
s 2010
= 2016 2014
+ 2014 57
+ 2013 57
= 2018 2019
s 2016
= 2021 2019
+ 2019 57
* 314 1799
+ 2024 1
= 2023 2025
s 2021
= 2027 2025
+ 2025 57
+ 2024 57
= 2029 2030
s 2027
= 2032 2030
+ 2030 57
* 314 1805
+ 2035 1
= 2034 2036
s 2032
= 2038 2036
+ 2036 57
+ 2035 57
= 2040 2041
s 2038
= 2043 2041
+ 2041 57
* 314 1810
+ 2046 1
= 2045 2047
s 2043
= 2049 2047
+ 2047 57
+ 2046 57
= 2051 2052
s 2049
= 2054 2052
+ 2052 57
* 314 1816
+ 2057 1
= 2056 2058
s 2054
= 2060 2058
+ 2058 57
+ 2057 57
= 2062 2063
s 2060
= 2065 2063
+ 2063 57
* 314 1821
+ 2068 1
= 2067 2069
s 2065
= 2071 2069
+ 2069 57
+ 2068 57
= 2073 2074
s 2071
= 2076 2074
+ 2074 57
* 314 1827
+ 2079 1
= 2078 2080
s 2076
= 2082 2080
+ 2080 57
+ 2079 57
= 2084 2085
s 2082
= 2087 2085
+ 2085 57
* 314 1832
+ 2090 1
= 2089 2091
s 2087
= 2093 2091
+ 2091 57
+ 2090 57
= 2095 2096
s 2093
= 2098 2096
+ 2096 57
* 314 1838
+ 2101 1
= 2100 2102
s 2098
= 2104 2102
+ 2102 57
+ 2101 57
= 2106 2107
s 2104
= 2109 2107
+ 2107 57
* 314 1843
+ 2112 1
= 2111 2113
s 2109
= 2115 2113
+ 2113 57
+ 2112 57
= 2117 2118
s 2115
= 2120 2118
+ 2118 57
* 314 1849
+ 2123 1
= 2122 2124
s 2120
= 2126 2124
+ 2124 57
+ 2123 57
= 2128 2129
s 2126
= 2131 2129
+ 2129 57
* 314 1854
+ 2134 1
= 2133 2135
s 2131
= 2137 2135
+ 2135 57
+ 2134 57
= 2139 2140
s 2137
= 2142 2140
+ 2140 57
* 314 1860
+ 2145 1
= 2144 2146
s 2142
= 2148 2146
+ 2146 57
+ 2145 57
= 2150 2151
s 2148
= 2153 2151
+ 2151 57
* 314 1865
+ 2156 1
= 2155 2157
s 2153
= 2159 2157
+ 2157 57
+ 2156 57
= 2161 2162
s 2159
= 2164 2162
+ 2162 57
* 314 1871
+ 2167 1
= 2166 2168
s 2164
= 2170 2168
+ 2168 57
+ 2167 57
= 2172 2173
s 2170
= 2175 2173
+ 2173 57
* 314 1876
+ 2178 1
= 2177 2179
s 2175
= 2181 2179
+ 2179 57
+ 2178 57
= 2183 2184
s 2181
= 2186 2184
+ 2184 57
* 314 1882
+ 2189 1
= 2188 2190
s 2186
= 2192 2190
+ 2190 57
+ 2189 57
= 2194 2195
s 2192
= 2197 2195
+ 2195 57
* 314 1887
+ 2200 1
= 2199 2201
s 2197
= 2203 2201
+ 2201 57
+ 2200 57
= 2205 2206
s 2203
= 2208 2206
+ 2206 57
* 314 1483
+ 2211 1
= 2210 2212
s 2208
= 2214 2212
+ 2212 57
+ 2211 57
= 2216 2217
s 2214
= 2219 2217
+ 2217 57
* 314 1896
+ 2222 1
= 2221 2223
s 2219
= 2225 2223
+ 2223 57
+ 2222 57
= 2227 2228
s 2225
= 2230 2228
+ 2228 57
= 2232 1494
s 2230
= 2234 1494
+ 1494 57
+ 1493 57
= 2236 2237
s 2234
= 2239 2237
+ 2237 57
= 2241 1497
s 2239
= 2243 1497
s 2243
= 2245 1502
s 2245
= 2247 1590
* 1590 1434
= 2249 1594
* 1590 1450
= 2251 1598
* 1590 1574
= 2253 1602
* 1590 1578
= 2255 1606
* 1590 1582
= 2257 1610
* 1590 1586
= 2259 1614
imp 888 95
all 2261
imp 2262 95
all 2263
all 2264
= 638 608
imp 2266 95
all 2267
imp 2268 95
+ 613 133
= 20 2270
imp 2271 95
all 2272
imp 2273 95
imp 2274 95
imp 2269 2275
imp 2276 95
imp 2277 95
imp 843 2278
imp 2279 95
imp 2280 95
imp 330 2281
imp 2282 95
imp 2283 95
all 2284
imp 2285 95
imp 2286 95
all 2287
imp 2288 95
imp 854 110
imp 2289 2290
all 2291
all 2292
all 2293
all 2294
imp 605 2278
imp 2296 95
imp 2297 95
imp 330 2298
imp 2299 95
imp 2300 95
all 2301
imp 2302 95
imp 2303 95
all 2304
imp 2305 95
* 586 486
* 8 2307
s 2308
+ 2309 0
= 2310 356
imp 2311 95
all 2312
imp 2313 95
+ 361 2308
= 133 2315
imp 2316 95
all 2317
imp 2318 95
imp 2319 95
imp 2314 2320
imp 2321 95
imp 349 2322
imp 585 2323
all 2324
all 2325
* 133 118
s 2327
+ 2328 0
= 2329 608
imp 2330 95
all 2331
imp 2332 95
+ 613 2327
= 20 2334
imp 2335 95
all 2336
imp 2337 95
imp 2338 95
imp 2333 2339
imp 2340 95
imp 2341 95
imp 2326 2342
imp 2343 95
imp 2344 95
imp 330 2345
imp 2346 95
imp 2347 95
all 2348
imp 2349 95
imp 2350 95
all 2351
imp 2352 95
imp 854 2353
imp 2306 2354
all 2355
all 2356
all 2357
all 2358
all 2359
= 0 118
imp 271 2361
+ 939 8
= 2363 133
imp 2364 95
all 2365
imp 2366 95
imp 2367 95
imp 256 2368
imp 2369 95
imp 277 2370
imp 2371 95
imp 2362 2372
imp 2373 95
imp 261 2374
all 2375
all 2376
all 2377
all 2378
= 0 20
imp 272 2380
+ 76 8
= 2382 118
imp 2383 95
all 2384
imp 2385 95
imp 2386 95
imp 390 2387
imp 2388 95
imp 304 2389
imp 2390 95
imp 2381 2391
imp 2392 95
imp 2393 95
all 2394
imp 2395 95
all 2396
all 2397
= 422 350
imp 2399 95
all 2400
imp 2401 95
+ 2327 20
= 2403 350
imp 2404 95
imp 2402 2405
imp 2406 95
= 10 350
imp 2408 95
all 2409
imp 2410 95
* 133 8
+ 2412 0
= 2413 350
imp 2414 95
imp 2411 2415
imp 2416 95
= 118 8
= 20 0
imp 2419 95
imp 2418 2420
imp 2421 95
imp 2417 2422
imp 2407 2423
all 2424
all 2425
all 2426
all 2427
all 2428
all 2429
imp 2374 261
imp 294 2431
imp 277 2432
all 2433
all 2434
all 2435
all 2436
imp 2374 258
imp 294 2438
all 2439
all 2440
all 2441
all 2442
all 259
imp 2444 95
imp 308 2445
all 2446
all 2447
all 2448
* 0 1618
* 8 2450
* 1618 8
* 2452 0
= 2451 2453
all 2454
all 2455
* 2247 1906
= 2457 1
imp 2458 197
= 222 2457
imp 2460 95
all 2461
imp 2462 95
= 10 2457
imp 2464 95
all 2465
imp 2466 95
* 2457 8
+ 2468 0
= 2469 20
imp 2470 95
imp 2467 2471
imp 2472 95
imp 2473 95
all 2474
imp 2475 95
imp 2463 2476
imp 2477 95
imp 2459 2478
imp 2479 95
imp 2480 95
all 2481
hyp
spec 312 0 2483
spec 311 2457 2484
* 8 314
s 2486
+ 2487 0
= 2488 356
imp 2489 95
all 2490
imp 2491 95
+ 361 2486
= 133 2493
imp 2494 95
all 2495
imp 2496 95
imp 2497 95
imp 2492 2498
imp 2499 95
imp 349 2500
imp 485 2501
all 2502
all 2503
imp 2504 522
imp 2505 95
imp 2506 95
imp 330 2507
imp 2508 95
imp 2509 95
all 2510
imp 2511 95
imp 2512 95
all 2513
imp 2514 95
* 2457 980
+ 2516 0
= 2517 133
imp 2518 95
all 2519
imp 2520 95
* 1618 2457
* 2522 980
= 638 2523
imp 2524 95
all 2525
imp 2526 95
imp 2527 95
imp 2521 2528
imp 2529 95
imp 2530 95
imp 226 2531
imp 2532 95
imp 2533 95
imp 2515 2534
imp 2535 95
imp 2536 95
all 2537
imp 2538 95
imp 2539 95
all 2540
imp 2541 95
+ 1618 0
= 2543 57
imp 2544 95
all 2545
imp 2546 95
imp 2547 197
= 315 1618
imp 2549 95
all 2550
imp 2551 95
* 8 1618
s 2553
+ 2554 0
= 2555 356
imp 2556 95
all 2557
imp 2558 95
+ 361 2553
= 133 2560
imp 2561 95
all 2562
imp 2563 95
imp 2564 95
imp 2559 2565
imp 2566 95
imp 349 2567
imp 485 2568
all 2569
all 2570
imp 2571 522
imp 2572 95
imp 2573 95
imp 330 2574
imp 2575 95
imp 2576 95
all 2577
imp 2578 95
imp 2579 95
all 2580
imp 2581 95
= 422 2553
imp 2583 95
all 2584
imp 2585 95
imp 2586 95
imp 537 2587
imp 2588 95
imp 2589 95
imp 2582 2590
imp 2591 95
imp 2592 95
all 2593
imp 2594 95
imp 304 2595
imp 2552 2596
imp 2597 95
imp 300 2598
imp 2599 95
imp 2600 95
imp 2548 2601
imp 2602 95
imp 2603 95
all 2604
imp 2605 95
spec 1386 1618 2483
spec 2606 0 2607
= 2517 350
imp 2609 95
all 2610
imp 2611 95
+ 606 0
= 2613 2523
imp 2614 95
all 2615
imp 2616 95
imp 2617 95
imp 2612 2618
imp 2619 95
imp 2620 95
imp 226 2621
imp 2622 95
imp 2623 95
imp 2515 2624
imp 2625 95
imp 2626 95
all 2627
imp 2628 95
imp 2629 95
all 2630
imp 2631 95
imp 271 197
= 638 2553
imp 2634 95
all 2635
imp 2636 95
imp 2637 95
imp 637 2638
imp 2639 95
imp 2640 95
imp 2582 2641
imp 2642 95
imp 2643 95
all 2644
imp 2645 95
imp 277 2646
imp 2552 2647
imp 2648 95
imp 2633 2649
imp 2650 95
imp 2651 95
imp 2548 2652
imp 2653 95
imp 2654 2646
imp 277 2655
imp 2552 2656
imp 2603 2595
imp 304 2658
imp 2552 2659
all 2660
spec 564 1618 2483
spec 2661 8 2662
spec 2657 0 2663
+ 314 314
= 2665 1618
spec 2550 314 2483
= 2665 0
+ 57 1432
+ 57 2669
= 0 1618
= 1618 0
+ 2669 57
= 2673 0
+ 1432 57
+ 57 2675
= 2676 222
+ 1432 0
+ 57 222
= 2678 2679
+ 57 8
+ 2681 0
+ 57 11
= 2682 2683
all 2684
spec 26 57 2483
spec 2685 57 2686
spec 2680 57 2687
refl 2676
law 2689
subst 2677 2675 2669 2688 2690
+ 2669 0
+ 57 2678
= 2692 2693
spec 2685 1432 2686
spec 2694 57 2695
subst 2674 2676 2670 2691 2696
s 2669
= 0 2673
+ 2669 1
s 2700
= 2701 199
add0 2669
law 2703
refl 2701
law 2705
subst 2702 2700 2669 2704 2706
addS 2669 1
law 2708
subst 2674 2701 2698 2707 2709
refl 2673
law 2711
subst 2699 2673 2698 2710 2712
= 1618 199
= 1616 0
s 1432
= 0 2675
= 2675 0
+ 1432 1
s 2719
= 2720 199
add0 1432
law 2722
refl 2720
law 2724
subst 2721 2719 1432 2723 2725
addS 1432 1
law 2727
subst 2718 2720 2716 2726 2728
refl 2675
law 2730
subst 2717 2675 2716 2729 2731
= 1616 199
= 0 1432
= 1432 0
+ 57 1
s 2736
= 2737 199
add0 57
law 2739
refl 2737
law 2741
subst 2738 2736 57 2740 2742
addS 57 1
law 2744
subst 2735 2737 314 2743 2745
refl 1432
law 2747
subst 2734 1432 314 2746 2748
refl 1616
law 2750
subst 2733 314 1432 2749 2751
subst 2715 2716 2675 2732 2752
subst 2715 2675 2669 2688 2753
refl 1618
law 2755
subst 2714 1616 2669 2754 2756
subst 2672 2698 2673 2713 2757
subst 2672 2673 2670 2697 2758
subst 2671 1618 2670 2759 2756
+ 1432 1432
spec 2680 1432 2687
+ 1432 314
= 2763 2678
refl 2763
law 2765
subst 2764 314 1432 2749 2766
+ 0 314
= 2665 2768
refl 2665
law 2770
subst 2769 314 1432 2749 2771
subst 2668 2763 2761 2767 2772
subst 2668 2761 2670 2762 2773
subst 2668 2670 1618 2760 2774
mp 2666 2667 2775
intro 2776
mp 2552 2664 2777
= 1 8
imp 2779 95
= 5 20
imp 2781 95
all 2782
imp 2783 95
= 1 0
imp 2785 95
imp 2786 226
imp 103 2787
spec 216 1 2483
spec 2788 8 2789
spec 103 8 2483
mp 2784 2790 2791
= 422 118
imp 2793 95
all 2794
imp 2795 95
spec 187 20 2483
+ 2457 0
= 2798 118
imp 2799 95
all 2800
imp 2801 95
= 422 2457
imp 2803 95
all 2804
imp 2805 95
= 638 2457
imp 2807 95
all 2808
imp 2809 95
= 2798 8
imp 2811 95
all 2812
imp 2813 95
= 638 8
imp 2815 95
all 2816
imp 2817 95
imp 2814 2818
imp 2810 2819
= 2613 20
imp 2821 95
all 2822
imp 2823 95
= 2613 8
imp 2825 95
all 2826
imp 2827 95
imp 114 2828
imp 2824 2829
all 2830
spec 131 174 2483
spec 2831 2457 2832
spec 2820 20 2833
= 422 234
imp 2835 95
all 2836
imp 2837 95
= 638 506
imp 2839 95
all 2840
imp 2841 95
imp 2818 2818
imp 2842 2843
spec 2831 174 2832
spec 2844 2457 2845
= 174 174
= 234 0
imp 2848 2818
spec 116 174 2483
spec 2849 174 2850
refl 174
law 2852
mp 2847 2851 2853
mp 2838 2846 2854
* 2457 174
+ 2856 0
= 2857 2457
imp 2858 95
all 2859
imp 2860 95
= 422 2856
imp 2862 95
all 2863
imp 2864 95
* 2457 234
= 638 2866
imp 2867 95
all 2868
imp 2869 95
+ 2866 0
= 2871 8
imp 2872 95
all 2873
imp 2874 95
imp 2875 2818
imp 2870 2876
* 2457 9
spec 2831 2878 2832
spec 2877 2457 2879
imp 2458 272
* 2457 20
+ 2882 0
= 2883 118
imp 2884 95
imp 2467 2885
imp 2886 95
imp 2887 95
all 2888
imp 2889 95
imp 2463 2890
imp 2891 95
imp 2881 2892
imp 2893 95
= 2469 133
imp 2895 95
imp 2467 2896
imp 2897 95
imp 2898 95
all 2899
imp 2900 95
imp 2463 2901
imp 2902 95
imp 2459 2903
imp 2904 95
= 638 2878
imp 2906 95
all 2907
imp 2908 95
imp 2905 2909
imp 2463 2910
= 257 350
imp 2912 95
imp 256 2913
imp 2914 95
imp 2915 95
all 2916
imp 2917 95
imp 304 2918
imp 2919 95
imp 300 2920
imp 2921 95
= 2613 1400
imp 2923 95
all 2924
imp 2925 95
imp 2922 2926
imp 304 2927
all 2928
spec 1408 20 2483
spec 2929 2457 2930
spec 2911 8 2931
= 1612 2457
spec 2461 1568 2483
= 1612 0
= 0 2457
= 2457 0
* 1590 1906
* 1590 0
= 2938 2939
refl 2938
law 2941
subst 2940 1906 1586 2483 2942
* 0 1906
= 2457 2944
refl 2457
law 2946
subst 2945 2247 1590 2483 2947
subst 2937 2938 2259 2943 2948
subst 2937 2259 1614 2483 2949
subst 2936 2457 1614 2950 2947
= 1612 222
= 1568 0
+ 1563 0
= 1567 2954
refl 57
law 2956
refl 1567
law 2958
subst 2955 57 57 2957 2959
= 1568 1410
= 1562 0
* 1434 0
= 1565 2963
= 1557 0
+ 1552 0
= 1556 2966
refl 1556
law 2968
subst 2967 57 57 2957 2969
= 1557 1410
= 1551 0
= 1554 2963
= 1546 0
+ 1541 0
= 1545 2975
refl 1545
law 2977
subst 2976 57 57 2957 2978
= 1546 1410
= 1540 0
= 1543 2963
= 1535 0
+ 1530 0
= 1534 2984
refl 1534
law 2986
subst 2985 57 57 2957 2987
= 1535 1410
= 1529 0
= 1532 2963
= 1524 0
+ 1519 0
= 1523 2993
refl 1523
law 2995
subst 2994 57 57 2957 2996
= 1524 1410
= 1518 0
= 1521 2963
= 1513 0
+ 1508 0
= 1512 3002
refl 1512
law 3004
subst 3003 57 57 2957 3005
= 1513 1410
= 1507 0
= 1510 2963
= 1502 0
+ 1497 0
= 1501 3011
refl 1501
law 3013
subst 3012 57 57 2957 3014
= 1502 1410
= 1496 0
= 1499 2963
= 1491 0
+ 1486 0
= 1490 3020
refl 1490
law 3022
subst 3021 57 57 2957 3023
= 1491 1410
= 1485 0
= 1488 2963
= 1480 0
+ 1475 0
= 1479 3029
refl 1479
law 3031
subst 3030 57 57 2957 3032
= 1480 1410
= 1474 0
= 1477 2963
= 1469 0
+ 1464 0
= 1468 3038
refl 1468
law 3040
subst 3039 57 57 2957 3041
= 1469 1410
= 1463 0
= 1466 2963
= 1458 0
+ 1453 0
= 1457 3047
refl 1457
law 3049
subst 3048 57 57 2957 3050
= 1458 1410
= 1452 0
= 1455 2963
= 1438 0
+ 1434 0
= 1437 3056
refl 1437
law 3058
subst 3057 57 57 2957 3059
= 1438 1410
= 1433 0
* 1434 57
spec 59 1434 2483
= 3063 2963
refl 3063
law 3066
subst 3065 57 57 2957 3067
= 1433 58
refl 1433
law 3070
subst 3069 314 1434 2483 3071
subst 3062 3063 3063 3068 3072
subst 3062 3063 1434 3064 3073
refl 1438
law 3075
subst 3061 1433 1434 3074 3076
subst 3055 1437 1437 3060 3077
subst 3055 1437 1438 2483 3078
refl 1455
law 3080
subst 3054 1438 1438 3079 3081
* 0 1438
= 1452 3083
refl 1452
law 3085
subst 3084 314 1434 2483 3086
subst 3053 1455 1455 3082 3087
subst 3053 1455 1453 2483 3088
refl 1458
law 3090
subst 3052 1452 1453 3089 3091
subst 3046 1457 1457 3051 3092
subst 3046 1457 1458 2483 3093
refl 1466
law 3095
subst 3045 1458 1458 3094 3096
* 0 1458
= 1463 3098
refl 1463
law 3100
subst 3099 314 1434 2483 3101
subst 3044 1466 1466 3097 3102
subst 3044 1466 1464 2483 3103
refl 1469
law 3105
subst 3043 1463 1464 3104 3106
subst 3037 1468 1468 3042 3107
subst 3037 1468 1469 2483 3108
refl 1477
law 3110
subst 3036 1469 1469 3109 3111
* 0 1469
= 1474 3113
refl 1474
law 3115
subst 3114 314 1434 2483 3116
subst 3035 1477 1477 3112 3117
subst 3035 1477 1475 2483 3118
refl 1480
law 3120
subst 3034 1474 1475 3119 3121
subst 3028 1479 1479 3033 3122
subst 3028 1479 1480 2483 3123
refl 1488
law 3125
subst 3027 1480 1480 3124 3126
* 0 1480
= 1485 3128
refl 1485
law 3130
subst 3129 314 1434 2483 3131
subst 3026 1488 1488 3127 3132
subst 3026 1488 1486 2483 3133
refl 1491
law 3135
subst 3025 1485 1486 3134 3136
subst 3019 1490 1490 3024 3137
subst 3019 1490 1491 2483 3138
refl 1499
law 3140
subst 3018 1491 1491 3139 3141
* 0 1491
= 1496 3143
refl 1496
law 3145
subst 3144 314 1434 2483 3146
subst 3017 1499 1499 3142 3147
subst 3017 1499 1497 2483 3148
refl 1502
law 3150
subst 3016 1496 1497 3149 3151
subst 3010 1501 1501 3015 3152
subst 3010 1501 1502 2483 3153
refl 1510
law 3155
subst 3009 1502 1502 3154 3156
* 0 1502
= 1507 3158
refl 1507
law 3160
subst 3159 314 1434 2483 3161
subst 3008 1510 1510 3157 3162
subst 3008 1510 1508 2483 3163
refl 1513
law 3165
subst 3007 1507 1508 3164 3166
subst 3001 1512 1512 3006 3167
subst 3001 1512 1513 2483 3168
refl 1521
law 3170
subst 3000 1513 1513 3169 3171
* 0 1513
= 1518 3173
refl 1518
law 3175
subst 3174 314 1434 2483 3176
subst 2999 1521 1521 3172 3177
subst 2999 1521 1519 2483 3178
refl 1524
law 3180
subst 2998 1518 1519 3179 3181
subst 2992 1523 1523 2997 3182
subst 2992 1523 1524 2483 3183
refl 1532
law 3185
subst 2991 1524 1524 3184 3186
* 0 1524
= 1529 3188
refl 1529
law 3190
subst 3189 314 1434 2483 3191
subst 2990 1532 1532 3187 3192
subst 2990 1532 1530 2483 3193
refl 1535
law 3195
subst 2989 1529 1530 3194 3196
subst 2983 1534 1534 2988 3197
subst 2983 1534 1535 2483 3198
refl 1543
law 3200
subst 2982 1535 1535 3199 3201
* 0 1535
= 1540 3203
refl 1540
law 3205
subst 3204 314 1434 2483 3206
subst 2981 1543 1543 3202 3207
subst 2981 1543 1541 2483 3208
refl 1546
law 3210
subst 2980 1540 1541 3209 3211
subst 2974 1545 1545 2979 3212
subst 2974 1545 1546 2483 3213
refl 1554
law 3215
subst 2973 1546 1546 3214 3216
* 0 1546
= 1551 3218
refl 1551
law 3220
subst 3219 314 1434 2483 3221
subst 2972 1554 1554 3217 3222
subst 2972 1554 1552 2483 3223
refl 1557
law 3225
subst 2971 1551 1552 3224 3226
subst 2965 1556 1556 2970 3227
subst 2965 1556 1557 2483 3228
refl 1565
law 3230
subst 2964 1557 1557 3229 3231
* 0 1557
= 1562 3233
refl 1562
law 3235
subst 3234 314 1434 2483 3236
subst 2962 1565 1565 3232 3237
subst 2962 1565 1563 2483 3238
refl 1568
law 3240
subst 2961 1562 1563 3239 3241
subst 2953 1567 1567 2960 3242
subst 2953 1567 1568 2483 3243
refl 1612
law 3245
subst 2952 1568 1568 3244 3246
+ 0 1568
= 1612 3248
subst 3249 57 57 2957 3246
subst 2935 1612 1612 3247 3250
subst 2935 1612 1614 2483 3251
subst 2935 1614 2457 2951 3252
mp 2933 2934 3253
intro 3254
mp 2463 2932 3255
mp 2894 3256 2483
mp 2865 2880 3257
= 2878 2457
= 2856 0
imp 3260 2875
spec 116 2878 2483
spec 3261 2457 3262
* 2457 57
spec 59 2457 2483
* 2457 199
= 2856 3266
refl 2878
law 3268
subst 3267 8 1 2483 3269
subst 3260 3264 2457 3265 3270
mp 3259 3263 3271
mp 2861 3258 3272
mp 2806 2855 3273
mp 2806 2834 3274
mp 2802 3275 2483
mp 2796 2797 3276
intro 3277
refl 1
law 3279
subst 197 1 8 2483 3280
mp 272 3278 3281
intro 3282
mp 2780 2792 3283
mp 304 2778 3284
mp 2603 3285 2483
= 2517 481
imp 3287 95
all 3288
imp 3289 95
+ 805 0
= 3291 2523
imp 3292 95
all 3293
imp 3294 95
imp 3295 95
imp 3290 3296
imp 3297 95
imp 3298 95
imp 226 3299
imp 3300 95
imp 3301 95
imp 2515 3302
imp 3303 95
imp 3304 95
all 3305
imp 3306 95
imp 3307 95
all 3308
imp 3309 95
imp 585 2501
all 3311
all 3312
imp 3313 622
imp 3314 95
imp 3315 95
imp 330 3316
imp 3317 95
imp 3318 95
all 3319
imp 3320 95
imp 3321 95
all 3322
imp 3323 95
imp 3324 95
all 3325
imp 2515 95
all 3327
imp 3328 95
spec 2264 314 2483
spec 3329 8 3330
= 2517 402
imp 3332 95
all 3333
imp 3334 95
s 402
+ 3336 0
= 3337 2523
imp 3338 95
all 3339
imp 3340 95
imp 3341 95
imp 3335 3342
imp 3343 95
imp 3344 95
imp 226 3345
imp 3346 95
imp 3347 95
imp 2515 3348
imp 3349 95
imp 3350 95
all 3351
imp 3352 95
imp 3353 95
all 3354
imp 3355 95
= 175 486
imp 3357 95
all 3358
imp 3359 95
imp 3360 2501
all 3361
all 3362
* 805 8
s 3364
= 422 3365
imp 3366 95
all 3367
imp 3368 95
* 0 3365
+ 3370 118
= 20 3371
imp 3372 95
all 3373
imp 3374 95
imp 3375 95
imp 3369 3376
imp 3377 95
imp 3378 95
imp 3363 3379
imp 3380 95
imp 3381 95
imp 330 3382
imp 3383 95
imp 3384 95
all 3385
imp 3386 95
imp 3387 95
all 3388
imp 3389 95
imp 3390 3302
imp 3391 95
imp 3392 95
all 3393
imp 3394 95
spec 3354 20 2483
imp 3324 2624
imp 3397 95
spec 3393 0 2483
mp 3324 2483 2483
imp 3390 226
imp 2515 226
all 3402
= 222 314
imp 3404 95
all 3405
imp 3406 95
spec 892 314 2483
= 1432 314
spec 3405 57 2483
= 0 314
refl 314
law 3412
subst 3411 314 1432 2749 3413
mp 3409 3410 3414
intro 3415
mp 3407 3408 3416
spec 3403 20 3417
spec 3401 0 3418
mp 3324 3419 2483
mp 226 2483 3420
= 2469 481
imp 3422 95
all 3423
imp 3424 95
* 0 0
imp 585 2568
all 3427
all 3428
* 118 118
s 3430
+ 3431 0
= 3432 608
imp 3433 95
all 3434
imp 3435 95
+ 613 3430
= 20 3437
imp 3438 95
all 3439
imp 3440 95
imp 3441 95
imp 3436 3442
imp 3443 95
imp 3444 95
imp 3429 3445
imp 3446 95
imp 3447 95
imp 330 3448
imp 3449 95
imp 3450 95
all 3451
imp 3452 95
imp 3453 95
all 3454
imp 3455 95
imp 3429 2278
imp 3457 95
imp 3458 95
imp 330 3459
imp 3460 95
imp 3461 95
all 3462
imp 3463 95
imp 3464 95
all 3465
imp 3466 95
imp 3360 2568
all 3468
all 3469
= 2613 3365
imp 3471 95
all 3472
imp 3473 95
+ 3370 350
= 20 3475
imp 3476 95
all 3477
imp 3478 95
imp 3479 95
imp 3474 3480
imp 3481 95
imp 3482 95
imp 3470 3483
imp 3484 95
imp 3485 95
imp 330 3486
imp 3487 95
imp 3488 95
all 3489
imp 3490 95
imp 3491 95
all 3492
imp 3493 95
imp 3470 3379
imp 3495 95
imp 3496 95
imp 330 3497
imp 3498 95
imp 3499 95
all 3500
imp 3501 95
imp 3502 95
all 3503
imp 3504 95
imp 3505 2419
imp 3494 3506
= 175 586
imp 3508 95
all 3509
imp 3510 95
imp 3511 2568
all 3512
all 3513
* 3336 8
s 3515
= 638 3516
imp 3517 95
all 3518
imp 3519 95
* 0 3516
+ 3521 133
= 20 3522
imp 3523 95
all 3524
imp 3525 95
imp 3526 95
imp 3520 3527
imp 3528 95
imp 3529 95
imp 3514 3530
imp 3531 95
imp 3532 95
imp 330 3533
imp 3534 95
imp 3535 95
all 3536
imp 3537 95
imp 3538 95
all 3539
imp 3540 95
= 422 3516
imp 3542 95
all 3543
imp 3544 95
+ 3521 118
= 20 3546
imp 3547 95
all 3548
imp 3549 95
imp 3550 95
imp 3545 3551
imp 3552 95
imp 3553 95
imp 3514 3554
imp 3555 95
imp 3556 95
imp 330 3557
imp 3558 95
imp 3559 95
all 3560
imp 3561 95
imp 3562 95
all 3563
imp 3564 95
imp 3565 110
imp 3541 3566
all 3567
imp 3429 622
imp 3569 95
imp 3570 95
imp 330 3571
imp 3572 95
imp 3573 95
all 3574
imp 3575 95
imp 3576 95
all 3577
imp 3578 95
imp 3579 110
imp 3467 3580
all 3581
all 3582
spec 2294 1618 2483
spec 3583 20 3584
spec 3568 8 3585
spec 3507 3426 3586
mp 3467 3587 2483
imp 3360 370
all 3589
all 3590
* 133 133
s 3592
+ 3593 0
= 3594 3365
imp 3595 95
all 3596
imp 3597 95
+ 3370 3592
= 20 3599
imp 3600 95
all 3601
imp 3602 95
imp 3603 95
imp 3598 3604
imp 3605 95
imp 3606 95
imp 3591 3607
imp 3608 95
imp 3609 95
imp 330 3610
imp 3611 95
imp 3612 95
all 3613
imp 3614 95
imp 3615 95
all 3616
imp 3617 95
* 314 314
= 3619 0
* 1432 1432
= 3621 0
* 57 1432
+ 3623 3623
= 3624 0
+ 1432 3623
= 3626 2678
= 3623 0
* 57 57
+ 3629 3629
= 3630 0
+ 57 3629
= 3632 222
spec 62 57 2483
refl 3632
law 3635
subst 3633 3629 57 3634 3636
+ 0 3629
= 3630 3638
refl 3630
law 3640
subst 3639 3629 57 3634 3641
subst 3631 3632 1432 3637 3642
* 57 222
+ 3629 61
= 3644 3645
* 57 11
+ 316 61
= 3647 3648
all 3649
spec 80 57 2483
spec 3650 57 3651
spec 3646 57 3652
subst 3628 3630 1432 3643 3653
refl 3626
law 3655
subst 3627 3623 1432 3654 3656
+ 0 3623
= 3624 3658
refl 3624
law 3660
subst 3659 3623 1432 3654 3661
subst 3625 3626 2761 3657 3662
* 1432 0
+ 61 61
= 3664 3665
* 2681 0
+ 61 65
= 3667 3668
all 3669
spec 86 57 2483
spec 3670 57 3671
spec 3666 1432 3672
subst 3622 3624 2761 3663 3673
subst 3622 2761 2670 2762 3674
* 1432 314
= 3676 3664
refl 3676
law 3678
subst 3677 314 1432 2749 3679
* 0 314
= 3619 3681
refl 3619
law 3683
subst 3682 314 1432 2749 3684
subst 3620 3676 3621 3680 3685
subst 3620 3621 2670 3675 3686
subst 3620 2670 1618 2760 3687
= 638 3365
imp 3689 95
all 3690
imp 3691 95
+ 3370 133
= 20 3693
imp 3694 95
all 3695
imp 3696 95
imp 3697 95
imp 3692 3698
imp 3699 95
imp 3700 95
imp 3363 3701
imp 3702 95
imp 3703 95
imp 330 3704
imp 3705 95
imp 3706 95
all 3707
imp 3708 95
imp 3709 95
all 3710
imp 3711 95
* 8 3619
s 3713
+ 3714 0
= 3715 356
imp 3716 95
all 3717
imp 3718 95
+ 361 3713
= 133 3720
imp 3721 95
all 3722
imp 3723 95
imp 3724 95
imp 3719 3725
imp 3726 95
imp 349 3727
imp 3360 3728
all 3729
all 3730
= 2329 3365
imp 3732 95
all 3733
imp 3734 95
+ 3370 2327
= 20 3736
imp 3737 95
all 3738
imp 3739 95
imp 3740 95
imp 3735 3741
imp 3742 95
imp 3743 95
imp 3731 3744
imp 3745 95
imp 3746 95
imp 330 3747
imp 3748 95
imp 3749 95
all 3750
imp 3751 95
imp 3752 95
all 3753
imp 3754 95
imp 3390 3755
imp 3712 3756
imp 3511 2501
all 3758
all 3759
imp 3760 3530
imp 3761 95
imp 3762 95
imp 330 3763
imp 3764 95
imp 3765 95
all 3766
imp 3767 95
imp 3768 95
all 3769
imp 3770 95
imp 3760 3554
imp 3772 95
imp 3773 95
imp 330 3774
imp 3775 95
imp 3776 95
all 3777
imp 3778 95
imp 3779 95
all 3780
imp 3781 95
imp 3511 3728
all 3783
all 3784
= 2329 3516
imp 3786 95
all 3787
imp 3788 95
+ 3521 2327
= 20 3790
imp 3791 95
all 3792
imp 3793 95
imp 3794 95
imp 3789 3795
imp 3796 95
imp 3797 95
imp 3785 3798
imp 3799 95
imp 3800 95
imp 330 3801
imp 3802 95
imp 3803 95
all 3804
imp 3805 95
imp 3806 95
all 3807
imp 3808 95
imp 3782 3809
imp 3771 3810
all 3811
imp 3313 2278
imp 3813 95
imp 3814 95
imp 330 3815
imp 3816 95
imp 3817 95
all 3818
imp 3819 95
imp 3820 95
all 3821
imp 3822 95
imp 585 3728
all 3824
all 3825
imp 3826 2342
imp 3827 95
imp 3828 95
imp 330 3829
imp 3830 95
imp 3831 95
all 3832
imp 3833 95
imp 3834 95
all 3835
imp 3836 95
imp 3324 3837
imp 3823 3838
all 3839
all 3840
* 314 486
* 8 3842
s 3843
+ 3844 0
= 3845 356
imp 3846 95
all 3847
imp 3848 95
+ 361 3843
= 133 3850
imp 3851 95
all 3852
imp 3853 95
imp 3854 95
imp 3849 3855
imp 3856 95
imp 349 3857
imp 585 3858
all 3859
all 3860
imp 3861 2342
imp 3862 95
imp 3863 95
imp 330 3864
imp 3865 95
imp 3866 95
all 3867
imp 3868 95
imp 3869 95
all 3870
imp 3871 95
imp 854 3872
imp 3823 3873
all 3874
all 3875
all 3876
spec 2359 314 2483
spec 3877 314 3878
spec 3841 20 3879
spec 3812 0 3880
spec 3757 0 3881
mp 3324 3882 2483
mp 3324 3883 2483
subst 3618 3619 1618 3688 3884
mp 3456 3588 3885
* 2457 133
+ 3887 0
= 3888 350
imp 3889 95
all 3890
imp 3891 95
= 2883 3887
imp 3893 95
all 3894
imp 3895 95
* 2457 118
+ 3897 0
* 2457 350
= 3898 3899
imp 3900 95
all 3901
imp 3902 95
+ 3899 0
= 3904 8
imp 3905 95
all 3906
imp 3907 95
= 3898 8
imp 3909 95
all 3910
imp 3911 95
imp 3908 3912
imp 3903 3913
= 3888 20
imp 3915 95
all 3916
imp 3917 95
= 3888 8
imp 3919 95
all 3920
imp 3921 95
imp 114 3922
imp 3918 3923
all 3924
spec 131 2468 2483
spec 3925 3897 3926
spec 3914 133 3927
= 28 133
imp 3929 95
all 3930
imp 3931 95
= 2798 2457
imp 3933 95
all 3934
imp 3935 95
= 3898 2468
imp 3937 95
all 3938
imp 3939 95
imp 127 3940
imp 3936 3941
= 2883 2468
imp 3943 95
all 3944
imp 3945 95
imp 114 3946
imp 3936 3947
all 3948
= 2883 154
imp 3950 95
all 3951
imp 3952 95
imp 114 3953
imp 2802 3954
all 3955
all 3956
spec 163 2457 2483
spec 3957 2457 3958
spec 3949 8 3959
spec 3942 118 3960
spec 98 2457 2483
mp 3936 3961 3962
mp 3932 3963 2483
mp 3896 3928 3964
= 118 1
imp 2458 3966
imp 2467 3890
imp 3968 95
imp 3969 95
all 3970
imp 3971 95
imp 2463 3972
imp 3973 95
imp 3967 3974
imp 3975 95
imp 2467 3423
imp 3977 95
imp 3978 95
all 3979
imp 3980 95
imp 2463 3981
imp 3982 95
imp 2459 3983
imp 3984 95
imp 3985 3425
= 257 402
imp 3987 95
imp 256 3988
imp 3989 95
imp 3990 95
all 3991
imp 3992 95
imp 304 3993
imp 3994 95
imp 300 3995
imp 3996 95
all 3988
imp 3998 95
imp 3997 3999
all 4000
spec 2448 133 2483
spec 4001 2457 4002
spec 3986 118 4003
mp 3976 4004 2483
mp 3892 3965 4005
subst 3425 8 3426 3886 4006
mp 2612 2483 4007
* 2522 8
= 3291 4009
imp 4010 95
all 4011
imp 4012 95
* 2457 506
+ 4014 0
* 2522 20
= 4015 4016
imp 4017 95
all 4018
imp 4019 95
= 2613 4014
imp 4021 95
all 4022
imp 4023 95
* 2457 606
= 3291 4025
imp 4026 95
all 4027
imp 4028 95
+ 4025 0
= 4030 8
imp 4031 95
all 4032
imp 4033 95
= 3291 8
imp 4035 95
all 4036
imp 4037 95
imp 4034 4038
imp 4029 4039
= 3337 20
imp 4041 95
all 4042
imp 4043 95
= 3337 8
imp 4045 95
all 4046
imp 4047 95
imp 114 4048
imp 4044 4049
all 4050
spec 131 506 2483
spec 4051 2866 4052
spec 4040 4009 4053
= 3291 2878
imp 4055 95
all 4056
imp 4057 95
imp 3985 4058
imp 2463 4059
= 3337 1400
imp 4061 95
all 4062
imp 4063 95
imp 3997 4064
imp 304 4065
all 4066
spec 1408 133 2483
spec 4067 2457 4068
spec 4060 118 4069
mp 2463 4070 3255
mp 3976 4071 2483
mp 4024 4054 4072
= 4015 4014
imp 4074 95
all 4075
imp 4076 95
= 4030 4025
imp 4078 95
all 4079
imp 4080 95
imp 4034 4034
imp 4081 4082
* 2457 805
+ 4084 0
= 4085 20
imp 4086 95
all 4087
imp 4088 95
= 4085 8
imp 4090 95
all 4091
imp 4092 95
imp 114 4093
imp 4089 4094
all 4095
spec 131 2866 2483
spec 4096 2866 4097
spec 4083 4009 4098
= 2866 2866
= 4014 0
imp 4101 4034
spec 116 2866 2483
spec 4102 2866 4103
refl 2866
law 4105
mp 4100 4104 4106
mp 4077 4099 4107
* 20 1618
* 2457 4109
+ 4110 0
= 4111 4016
imp 4112 95
all 4113
imp 4114 95
= 4015 4110
imp 4116 95
all 4117
imp 4118 95
* 118 1618
* 2457 4120
= 4030 4121
imp 4122 95
all 4123
imp 4124 95
+ 4121 0
= 4126 8
imp 4127 95
all 4128
imp 4129 95
imp 4130 4034
imp 4125 4131
* 2457 2553
spec 4096 4133 4097
spec 4132 4009 4134
= 638 4109
imp 4136 95
all 4137
imp 4138 95
= 4030 2468
imp 4140 95
all 4141
imp 4142 95
imp 2828 4143
imp 3936 4144
spec 3949 234 3959
spec 4145 2553 4146
mp 3936 4147 3962
mp 4139 4148 2483
mp 4119 4135 4149
= 4133 4009
= 4110 0
imp 4152 4130
spec 116 4133 2483
spec 4153 4009 4154
* 2457 2450
* 2522 0
= 4156 4157
spec 2455 2457 2483
spec 4158 8 4159
mp 4151 4155 4160
mp 4115 4150 4161
mp 4020 4108 4162
mp 4020 4073 4163
subst 4013 8 3426 3886 4164
mp 2617 4008 4165
intro 4166
mp 2620 3421 4167
intro 4168
mp 2623 3400 4169
intro 4170
mp 3398 3399 4171
intro 4172
mp 3395 3396 4173
intro 4174
mp 3356 2483 4175
intro 4176
gen 4177
mp 3326 3331 4178
intro 4179
dne 4180
intro 4181
mp 2586 2483 2483
intro 4183
intro 4184
mp 2588 2483 4185
intro 4186
dne 4187
mp 2586 4182 4188
intro 4189
mp 537 2483 2483
intro 4191
intro 4192
mp 2588 2483 4193
intro 4194
dne 4195
mp 537 4190 4196
intro 4197
mp 2589 2483 2483
intro 4199
intro 4200
mp 2591 2483 4201
intro 4202
dne 4203
mp 2589 4198 4204
intro 4205
mp 2582 2483 2483
intro 4207
intro 4208
mp 2591 2483 4209
intro 4210
dne 4211
mp 2582 4206 4212
intro 4213
mp 2592 4214 2483
mp 3310 2483 4215
intro 4216
gen 4217
mp 2594 3286 4218
intro 4219
dne 4220
mp 2632 2483 4221
intro 4222
gen 4223
mp 2605 2608 4224
intro 4225
dne 4226
mp 2542 2483 4227
intro 4228
gen 4229
mp 2482 2485 4230
intro 4231
dne 4232
intro 4233
gen 4234
intro 4235
* 20 2553
= 4237 0
+ 70 70
+ 70 4239
+ 70 4240
* 1618 20
* 4242 8
= 0 4243
= 4243 0
+ 8 8
+ 8 4246
+ 8 4247
* 4248 0
+ 20 20
+ 20 4250
+ 20 4251
* 4252 8
= 4253 0
* 4247 0
+ 65 4255
* 4251 8
+ 75 4257
= 4258 0
+ 70 4255
+ 1357 4257
+ 1357 0
= 4261 4262
= 4257 0
* 4246 0
+ 65 4265
* 4250 8
+ 75 4267
= 4268 0
+ 70 4265
+ 1357 4267
= 4271 4262
= 4267 0
+ 65 65
+ 75 75
= 4275 0
+ 70 65
+ 1357 75
= 4278 4262
* 0 20
= 76 4280
spec 72 8 2483
spec 4281 0 4282
refl 4277
law 4284
subst 4279 65 70 4283 4285
+ 0 75
= 4275 4287
refl 4274
law 4289
subst 4288 65 70 4283 4290
subst 4276 4277 4239 4286 4291
* 4250 0
+ 76 76
= 4293 4294
* 141 0
+ 939 65
= 4296 4297
all 4298
spec 86 8 2483
spec 4299 8 4300
spec 4295 0 4301
subst 4273 4274 4239 4292 4302
refl 4270
law 4304
subst 4272 4265 4239 4303 4305
+ 0 4267
= 4268 4307
refl 4266
law 4309
subst 4308 65 70 4283 4310
subst 4269 4270 4240 4306 4311
* 4251 0
+ 76 4293
= 4313 4314
spec 4299 4246 4300
spec 4315 0 4316
subst 4264 4266 4240 4312 4317
refl 4260
law 4319
subst 4263 4255 4240 4318 4320
+ 0 4257
= 4258 4322
refl 4256
law 4324
subst 4323 65 70 4283 4325
subst 4259 4260 4241 4321 4326
* 4252 0
+ 76 4313
= 4328 4329
spec 4299 4247 4300
spec 4330 0 4331
subst 4254 4256 4241 4327 4332
= 4243 70
= 4242 0
* 2670 8
* 2670 20
= 4337 0
* 2669 8
+ 316 4339
* 57 20
* 2669 20
+ 4341 4342
= 4343 0
+ 8 4339
+ 20 4342
= 4346 28
= 4342 0
* 1432 8
+ 316 4349
* 1432 20
+ 4341 4351
= 4352 0
+ 8 4349
+ 20 4351
= 4355 28
= 4351 0
+ 316 316
+ 4341 4341
= 4359 0
+ 8 316
+ 20 4341
= 4362 28
spec 62 8 2483
refl 4361
law 4365
subst 4363 316 8 4364 4366
+ 0 4341
= 4359 4368
refl 4358
law 4370
subst 4369 316 8 4364 4371
subst 4360 4361 4246 4367 4372
spec 3666 8 3672
subst 4357 4358 4246 4373 4374
refl 4354
law 4376
subst 4356 4349 4246 4375 4377
+ 0 4351
= 4352 4379
refl 4350
law 4381
subst 4380 316 8 4364 4382
subst 4353 4354 4247 4378 4383
* 2669 0
+ 61 3664
= 4385 4386
spec 3670 1432 3671
spec 4387 8 4388
subst 4348 4350 4247 4384 4389
refl 4345
law 4391
subst 4347 4339 4247 4390 4392
+ 0 4342
= 4343 4394
refl 4340
law 4396
subst 4395 316 8 4364 4397
subst 4344 4345 4248 4393 4398
* 2670 0
+ 61 4385
= 4400 4401
spec 3670 2669 3671
spec 4402 8 4403
subst 4338 4340 4248 4399 4404
= 4242 4280
refl 2452
law 4407
subst 4406 1618 2670 2759 4408
subst 4335 4336 4248 4405 4409
refl 2453
law 4411
subst 4334 2452 4248 4410 4412
subst 4245 4249 4241 4333 4413
subst 4244 2453 4241 4414 4412
+ 0 0
+ 0 4416
+ 0 4417
* 8 4418
* 20 4248
= 4420 0
* 8 4417
+ 65 4422
* 20 4247
+ 75 4424
= 4425 0
+ 70 4422
+ 1357 4424
= 4428 4262
= 4424 0
* 8 4416
+ 65 4431
* 20 4246
+ 75 4433
= 4434 0
+ 70 4431
+ 1357 4433
= 4437 4262
= 4433 0
* 118 11
+ 154 939
= 4440 4441
all 4442
spec 80 8 2483
spec 4443 0 4444
spec 78 0 4445
subst 4439 4274 4239 4292 4446
refl 4436
law 4448
subst 4438 4431 4239 4447 4449
+ 0 4433
= 4434 4451
refl 4432
law 4453
subst 4452 65 70 4283 4454
subst 4435 4436 4240 4450 4455
spec 78 4416 4445
subst 4430 4432 4240 4456 4457
refl 4427
law 4459
subst 4429 4422 4240 4458 4460
+ 0 4424
= 4425 4462
refl 4423
law 4464
subst 4463 65 70 4283 4465
subst 4426 4427 4241 4461 4466
spec 78 4417 4445
subst 4421 4423 4241 4467 4468
= 4237 76
= 2553 0
* 0 2670
* 8 2670
= 4473 0
* 0 2669
+ 58 4475
* 8 57
* 8 2669
+ 4477 4478
= 4479 0
+ 0 4475
+ 8 4478
= 4482 11
= 4478 0
* 0 1432
+ 58 4485
* 8 1432
+ 4477 4487
= 4488 0
+ 0 4485
+ 8 4487
= 4491 11
= 4487 0
+ 58 58
+ 4477 4477
= 4495 0
+ 0 58
+ 8 4477
= 4498 11
spec 59 0 2483
refl 4497
law 4501
subst 4499 58 0 4500 4502
+ 0 4477
= 4495 4504
refl 4494
law 4506
subst 4505 58 0 4500 4507
subst 4496 4497 4416 4503 4508
* 8 222
+ 4477 65
= 4510 4511
spec 80 0 2483
spec 79 57 4513
spec 4512 57 4514
subst 4493 4494 4416 4509 4515
refl 4490
law 4517
subst 4492 4485 4416 4516 4518
+ 0 4487
= 4488 4520
refl 4486
law 4522
subst 4521 58 0 4500 4523
subst 4489 4490 4417 4519 4524
spec 4512 1432 4514
subst 4484 4486 4417 4525 4526
refl 4481
law 4528
subst 4483 4475 4417 4527 4529
+ 0 4478
= 4479 4531
refl 4476
law 4533
subst 4532 58 0 4500 4534
subst 4480 4481 4418 4530 4535
spec 4512 2669 4514
subst 4474 4476 4418 4536 4537
= 2553 65
refl 2450
law 4540
subst 4539 1618 2670 2759 4541
subst 4471 4472 4418 4538 4542
refl 2451
law 4544
subst 4470 2450 4418 4543 4545
subst 4238 4419 4241 4469 4546
subst 4238 4241 2453 4415 4547
gen 4548
gen 4549
mp 2456 4236 4550
intro 4551
imp 2374 95
all 4553
= 0 133
imp 272 4555
= 2382 350
imp 4557 95
all 4558
imp 4559 95
imp 4560 95
imp 390 4561
imp 4562 95
imp 304 4563
imp 4564 95
imp 4556 4565
imp 4566 95
imp 4567 95
all 4568
imp 4569 95
spec 2397 20 2483
spec 4570 8 4571
all 285
imp 4573 95
spec 285 0 2483
imp 3966 271
+ 2327 0
= 4577 350
imp 4578 95
imp 2411 4579
imp 4580 95
imp 4581 95
all 4582
imp 4583 95
imp 999 4584
imp 4585 95
imp 4576 4586
imp 4587 95
imp 3966 4555
* 133 0
+ 4590 8
= 4591 350
imp 4592 95
all 4593
imp 4594 95
imp 4595 95
imp 281 4596
imp 4597 95
imp 999 4598
imp 4599 95
imp 4589 4600
imp 4601 95
imp 4602 284
imp 4588 4603
= 133 1
imp 4605 272
= 222 350
imp 4607 95
all 4608
imp 4609 95
= 10 481
imp 4611 95
all 4612
imp 4613 95
* 350 20
+ 4615 0
= 4616 481
imp 4617 95
imp 4614 4618
imp 4619 95
imp 4620 95
all 4621
imp 4622 95
imp 4610 4623
imp 4624 95
imp 4606 4625
imp 4626 95
= 0 350
imp 4605 4628
* 350 0
+ 4630 8
= 4631 481
imp 4632 95
all 4633
imp 4634 95
imp 4635 95
imp 2411 4636
imp 4637 95
imp 4610 4638
imp 4639 95
imp 4629 4640
imp 4641 95
imp 4642 2414
imp 4627 4643
all 4644
= 283 402
imp 4646 95
imp 281 4647
imp 4648 95
imp 4649 95
all 4650
imp 4651 95
imp 277 4652
imp 4653 95
imp 273 4654
imp 4655 95
= 0 481
imp 271 4657
= 2363 402
imp 4659 95
all 4660
imp 4661 95
imp 4662 95
imp 256 4663
imp 4664 95
imp 277 4665
imp 4666 95
imp 4658 4667
imp 4668 95
= 257 481
imp 4669 4670
imp 4656 4671
all 4672
all 4673
spec 2442 118 2483
spec 4674 20 4675
spec 4645 8 4676
spec 4604 0 4677
mp 294 4678 2483
mp 2374 4679 2483
mp 258 4575 4680
intro 4681
mp 4574 2483 4682
intro 4683
gen 4684
mp 4554 4572 4685
intro 4686
dne 4687
intro 4688
gen 4689
gen 4690
gen 4691
mp 2449 4552 4692
intro 4693
imp 271 95
imp 4602 287
imp 4588 4696
imp 999 4697
imp 4642 2417
imp 4627 4699
imp 4610 4700
all 4701
imp 4670 95
imp 256 4703
imp 4704 95
imp 4669 4705
imp 4656 4706
imp 277 4707
all 4708
all 4709
spec 2436 118 2483
spec 4710 20 4711
spec 4702 8 4712
spec 4698 0 4713
= 1 20
imp 4715 95
= 5 118
imp 4717 95
all 4718
imp 4719 95
spec 2788 20 2789
spec 103 20 2483
mp 4720 4721 4722
subst 197 1 20 2483 3280
mp 271 2483 4724
intro 4725
mp 4716 4723 4726
mp 277 4714 4727
mp 294 4728 2483
mp 2374 4729 2483
mp 258 2483 2483
intro 4731
intro 4732
mp 260 4730 4733
intro 4734
dne 4735
mp 258 2483 4736
intro 4737
= 1070 0
mp 2362 2483 2483
intro 4740
intro 4741
mp 2373 2483 4742
intro 4743
dne 4744
mp 271 4745 2483
spec 6 0 2483
= 1070 16
= 282 0
* 1 8
spec 55 8 2483
= 282 4280
refl 75
law 4753
subst 4752 20 1 2483 4754
subst 4749 4750 1 4751 4755
refl 257
law 4757
subst 4748 75 1 4756 4758
subst 4739 5 0 4747 4759
subst 4739 0 118 4746 4760
mp 258 2483 4761
intro 4762
mp 4695 4738 4763
intro 4764
dne 4765
intro 4766
intro 4767
gen 4768
gen 4769
gen 4770
gen 4771
mp 2443 4694 4772
intro 4773
mp 291 2483 2483
intro 4775
intro 4776
mp 293 2483 4777
intro 4778
dne 4779
mp 277 4780 2483
= 175 133
imp 4782 95
all 4783
imp 4784 95
= 1070 133
imp 4786 95
imp 4785 4787
imp 4788 95
+ 4590 20
= 4790 350
imp 4791 95
all 4792
imp 4793 95
imp 4794 95
imp 4785 4795
imp 4796 95
imp 2402 4792
imp 4798 95
* 350 133
+ 4800 0
= 4801 481
imp 4802 95
imp 4614 4803
imp 4804 95
= 118 0
= 8 20
imp 4807 95
imp 4806 4808
+ 2327 8
= 4810 350
imp 4811 95
imp 1119 4812
imp 4813 95
= 422 481
imp 4815 95
all 4816
imp 4817 95
+ 4800 20
= 4819 481
imp 4820 95
imp 4818 4821
imp 4822 95
* 350 8
+ 4824 0
= 4825 481
imp 4826 95
imp 4614 4827
imp 4828 95
= 133 8
imp 4830 2420
imp 4831 95
imp 4829 4832
imp 4823 4833
= 638 402
imp 4835 95
all 4836
imp 4837 95
* 481 350
+ 4839 118
= 4840 402
imp 4841 95
imp 4838 4842
imp 4843 95
= 10 402
imp 4845 95
all 4846
imp 4847 95
* 481 8
+ 4849 0
= 4850 402
imp 4851 95
imp 4848 4852
imp 4853 95
= 350 8
imp 4806 95
imp 4855 4856
imp 4857 95
imp 4854 4858
imp 4844 4859
all 4860
= 422 486
imp 4862 95
all 4863
imp 4864 95
* 402 481
+ 4866 20
= 4867 486
imp 4868 95
imp 4865 4869
imp 4870 95
= 10 486
imp 4872 95
all 4873
imp 4874 95
* 402 8
+ 4876 0
= 4877 486
imp 4878 95
imp 4875 4879
imp 4880 95
= 481 8
imp 4882 2420
imp 4883 95
imp 4881 4884
imp 4871 4885
all 4886
all 4887
= 422 586
imp 4889 95
all 4890
imp 4891 95
* 486 118
+ 4893 20
= 4894 586
imp 4895 95
imp 4892 4896
imp 4897 95
= 10 586
imp 4899 95
all 4900
imp 4901 95
* 486 8
+ 4903 0
= 4904 586
imp 4905 95
imp 4902 4906
imp 4907 95
imp 4908 2422
imp 4898 4909
all 4910
all 4911
all 4912
v n10
= 2403 4914
imp 4915 95
imp 2402 4916
imp 4917 95
= 2413 4914
imp 4919 95
imp 2411 4920
imp 4921 95
imp 4922 2422
imp 4918 4923
all 4924
all 4925
all 4926
all 4927
spec 2429 350 2483
spec 4928 133 4929
spec 4913 118 4930
spec 4888 8 4931
spec 4861 0 4932
spec 4834 20 4933
mp 4814 4934 2483
mp 4799 4935 2483
mp 4807 2483 2483
intro 4937
intro 4938
mp 4809 4936 4939
intro 4940
dne 4941
subst 4805 8 20 4942 2483
intro 4943
mp 2402 2483 2483
mp 4791 4945 2483
intro 4946
mp 4799 4944 4947
mp 2407 2483 4948
intro 4949
gen 4950
mp 4793 2483 4951
intro 4952
dne 4953
intro 4954
mp 4794 2483 2483
intro 4956
intro 4957
mp 4796 2483 4958
intro 4959
dne 4960
mp 4794 4955 4961
intro 4962
mp 4785 2483 2483
intro 4964
intro 4965
mp 4796 2483 4966
intro 4967
dne 4968
mp 4785 4963 4969
intro 4970
= 8 133
imp 3966 4972
imp 999 4797
imp 4974 95
imp 4973 4975
mp 4974 2483 2483
intro 4977
intro 4978
mp 4976 2483 4979
intro 4980
dne 4981
mp 999 4982 2483
mp 4797 4971 4983
intro 4984
mp 284 2483 2483
intro 4986
intro 4987
mp 286 2483 4988
intro 4989
dne 4990
mp 284 4985 4991
intro 4992
mp 281 2483 2483
intro 4994
intro 4995
mp 286 2483 4996
intro 4997
dne 4998
mp 281 4993 4999
intro 5000
mp 287 5001 2483
mp 4789 2483 5002
intro 5003
gen 5004
mp 289 4781 5005
intro 5006
dne 5007
intro 5008
intro 5009
intro 5010
gen 5011
gen 5012
gen 5013
gen 5014
mp 2437 4774 5015
intro 5016
= 350 199
imp 5018 95
all 5019
spec 227 133 2483
= 222 234
imp 5022 95
all 5023
imp 5024 95
= 222 506
imp 5026 95
all 5027
imp 5028 95
imp 2818 226
imp 5029 5030
imp 114 226
imp 304 5032
all 5033
spec 131 57 2483
spec 5034 174 5035
spec 5031 133 5036
imp 103 232
spec 181 1 2483
spec 5038 20 5039
mp 4720 5040 4722
mp 5025 5037 5041
intro 4945
intro 5043
mp 2406 2483 5044
intro 5045
dne 5046
mp 2402 5042 5047
mp 4610 5021 5048
= 133 20
imp 2418 95
imp 5050 5051
imp 5052 95
= 638 9
imp 5054 95
all 5055
imp 5056 95
* 199 133
+ 5058 118
= 5059 481
imp 5060 95
imp 5057 5061
imp 5062 95
* 199 20
+ 5064 8
= 5065 481
imp 5066 95
imp 179 5067
imp 5068 95
= 119 350
imp 5070 95
all 5071
imp 5072 95
+ 350 0
= 5074 118
imp 5075 95
all 5076
imp 5077 95
+ 481 0
= 5079 8
imp 5080 95
all 5081
imp 5082 95
= 11 481
imp 5084 95
all 5085
imp 5086 95
= 350 0
imp 5087 5088
imp 5083 5089
spec 220 133 2483
spec 5090 20 5091
= 422 174
imp 5093 95
all 5094
imp 5095 95
* 9 118
+ 5097 20
= 5098 402
+ 64 133
= 5100 402
imp 5101 637
imp 5099 5102
imp 5096 5103
= 638 234
imp 5105 95
all 5106
imp 5107 95
* 174 8
+ 5109 118
= 5110 486
* 174 0
+ 5112 350
= 5113 486
imp 5114 210
imp 5111 5115
imp 5108 5116
all 5117
= 2613 506
imp 5119 95
all 5120
imp 5121 95
* 234 8
+ 5123 133
= 5124 586
= 691 586
imp 5126 210
imp 5125 5127
imp 5122 5128
all 5129
all 5130
= 673 4914
= 676 4914
imp 5133 210
imp 5132 5134
imp 672 5135
all 5136
all 5137
all 5138
v n11
= 673 5140
= 676 5140
imp 5142 210
imp 5141 5143
imp 672 5144
all 5145
all 5146
all 5147
all 5148
spec 685 481 2483
spec 5149 0 5150
spec 5139 8 5151
spec 5131 118 5152
spec 5118 20 5153
spec 5104 133 5154
mp 179 5155 2483
mp 5066 5156 2483
mp 5060 5157 2483
mp 5078 5092 5158
= 2613 174
imp 5160 95
all 5161
imp 5162 95
* 9 350
+ 5164 133
= 5165 402
+ 64 20
= 5167 402
imp 5168 5087
imp 5166 5169
imp 5163 5170
= 3291 234
imp 5172 95
all 5173
imp 5174 95
+ 5109 350
= 5176 486
+ 5112 118
= 5178 486
imp 5179 210
imp 5177 5180
imp 5175 5181
all 5182
= 3337 506
imp 5184 95
all 5185
imp 5186 95
+ 5123 481
= 5188 586
imp 5189 5127
imp 5187 5190
all 5191
all 5192
spec 5139 118 5151
spec 5193 8 5194
spec 5183 133 5195
spec 5171 20 5196
mp 5057 5197 2483
mp 5060 5198 2483
mp 5066 5199 2483
mp 5073 5159 5200
mp 5050 2483 5201
+ 5058 8
= 5059 5203
+ 0 133
= 5205 45
imp 5206 5050
+ 0 350
= 5208 16
imp 5209 4855
all 5210
spec 49 118 2483
spec 5211 8 5212
spec 5207 5058 5213
= 5165 0
= 402 0
= 5098 5167
refl 133
law 5218
subst 4628 133 20 5201 5219
refl 5065
law 5221
subst 5217 20 133 5220 5222
= 0 5098
subst 5224 5065 481 2483 5222
subst 5216 5065 5203 5223 5225
subst 5215 481 5203 5226 2483
mp 5204 5214 5227
mp 2418 5202 5228
intro 5229
intro 5230
mp 5066 2483 2483
intro 5232
intro 5233
mp 5068 2483 5234
intro 5235
dne 5236
mp 5066 5231 5237
intro 5238
mp 179 2483 2483
intro 5240
intro 5241
mp 5068 2483 5242
intro 5243
dne 5244
mp 179 5239 5245
intro 5246
= 422 8
imp 5248 95
all 5249
imp 5250 95
+ 855 20
= 5252 402
imp 5253 95
imp 5251 5254
imp 5255 95
subst 5256 350 199 2483 2483
mp 5069 5247 5257
intro 5258
mp 5060 2483 2483
intro 5260
intro 5261
mp 5062 2483 5262
intro 5263
dne 5264
mp 5060 5259 5265
intro 5266
mp 5057 2483 2483
intro 5268
intro 5269
mp 5062 2483 5270
intro 5271
dne 5272
mp 5057 5267 5273
intro 5274
* 0 350
+ 5276 133
= 5277 402
imp 5278 95
imp 2828 5279
imp 5280 95
subst 5281 350 199 2483 2483
mp 5063 5275 5282
mp 5053 2483 5283
intro 5284
gen 5285
mp 5020 5049 5286
intro 5287
dne 5288
intro 5289
intro 5290
gen 5291
gen 5292
gen 5293
gen 5294
gen 5295
gen 5296
mp 2430 5017 5297
intro 5298
= 257 133
imp 5300 95
imp 256 5301
imp 5302 95
imp 5303 95
all 5304
imp 5305 95
imp 5306 95
all 5307
imp 5308 95
imp 226 5309
spec 269 8 2483
spec 5310 0 5311
spec 2788 0 2789
spec 103 0 2483
mp 103 5313 5314
subst 197 1 0 2483 3280
mp 197 2483 5316
intro 5317
mp 2786 5315 5318
mp 226 5312 5319
imp 4554 95
imp 4602 95
all 5322
imp 5323 95
spec 5322 0 2483
imp 287 4602
imp 2417 4642
all 5327
imp 4705 4669
all 5329
all 5330
spec 2378 118 2483
spec 5331 20 5332
spec 5328 8 5333
spec 5326 0 5334
mp 261 5335 2483
mp 2374 5325 5336
intro 5337
mp 5324 2483 5338
intro 5339
gen 5340
mp 263 2483 5341
intro 5342
dne 5343
mp 5321 2483 5344
intro 5345
gen 5346
mp 266 5320 5347
intro 5348
dne 5349
mp 2396 2483 5350
intro 5351
= 8 8
imp 197 5353
+ 65 20
= 5355 20
imp 5356 95
all 5357
imp 5358 95
imp 5359 95
imp 192 5360
imp 5361 95
imp 226 5362
imp 5363 95
imp 5354 5364
imp 5365 95
spec 2394 8 2483
refl 8
law 5368
intro 5369
mp 5354 2483 5370
imp 226 2786
spec 195 1 2483
spec 5372 0 5373
mp 226 5374 2483
= 0 8
refl 0
law 5377
subst 5376 0 1 2483 5378
mp 2785 5375 5379
intro 5380
dne 5381
intro 5382
mp 5363 5371 5383
intro 5384
mp 5366 5367 5385
intro 5386
mp 2396 2483 5387
intro 5388
mp 198 5352 5389
intro 5390
dne 5391
gen 5392
gen 5393
mp 2398 5299 5394
intro 5395
spec 5372 20 5373
imp 192 226
imp 1309 5398
spec 5034 199 5035
spec 5399 20 5400
spec 5038 0 5039
mp 103 5402 5314
mp 232 5401 5403
mp 256 2483 2483
intro 5405
intro 5406
mp 260 2483 5407
intro 5408
dne 5409
mp 256 5404 5410
mp 277 5397 5411
refl 20
law 5413
subst 2361 20 1 2483 5414
mp 4715 5412 5415
intro 5416
dne 5417
intro 5418
mp 2362 2483 5419
mp 256 2483 5410
spec 2365 8 2483
mp 260 2483 4733
intro 5423
dne 5424
mp 258 5422 5425
intro 5426
mp 2367 5421 5427
intro 5428
intro 5429
mp 2371 5420 5430
intro 5431
intro 5432
gen 5433
gen 5434
gen 5435
gen 5436
mp 2379 5396 5437
intro 5438
= 175 3336
imp 5440 95
all 5441
imp 5442 95
imp 5443 602
all 5444
all 5445
s 606
* 5447 8
s 5448
= 638 5449
imp 5450 95
all 5451
imp 5452 95
* 0 5449
+ 5454 133
= 20 5455
imp 5456 95
all 5457
imp 5458 95
imp 5459 95
imp 5453 5460
imp 5461 95
imp 5462 95
imp 5446 5463
imp 5464 95
imp 5465 95
imp 330 5466
imp 5467 95
imp 5468 95
all 5469
imp 5470 95
imp 5471 95
all 5472
imp 5473 95
imp 5443 502
all 5475
all 5476
= 422 5449
imp 5478 95
all 5479
imp 5480 95
+ 5454 118
= 20 5482
imp 5483 95
all 5484
imp 5485 95
imp 5486 95
imp 5481 5487
imp 5488 95
imp 5489 95
imp 5477 5490
imp 5491 95
imp 5492 95
imp 330 5493
imp 5494 95
imp 5495 95
all 5496
imp 5497 95
imp 5498 95
all 5499
imp 5500 95
imp 5443 2323
all 5502
all 5503
= 2329 5449
imp 5505 95
all 5506
imp 5507 95
+ 5454 2327
= 20 5509
imp 5510 95
all 5511
imp 5512 95
imp 5513 95
imp 5508 5514
imp 5515 95
imp 5516 95
imp 5504 5517
imp 5518 95
imp 5519 95
imp 330 5520
imp 5521 95
imp 5522 95
all 5523
imp 5524 95
imp 5525 95
all 5526
imp 5527 95
imp 5501 5528
imp 5474 5529
all 5530
all 5531
imp 2357 5532
all 5533
imp 334 502
all 5535
all 5536
= 638 317
imp 5538 95
all 5539
imp 5540 95
+ 322 133
= 20 5542
imp 5543 95
all 5544
imp 5545 95
imp 5546 95
imp 5541 5547
imp 5548 95
imp 5549 95
imp 5537 5550
imp 5551 95
imp 5552 95
imp 330 5553
imp 5554 95
imp 5555 95
all 5556
imp 5557 95
imp 5558 95
all 5559
imp 5560 95
* 486 402
* 8 5562
s 5563
+ 5564 0
= 5565 356
imp 5566 95
all 5567
imp 5568 95
+ 361 5563
= 133 5570
imp 5571 95
all 5572
imp 5573 95
imp 5574 95
imp 5569 5575
imp 5576 95
imp 349 5577
imp 334 5578
all 5579
all 5580
= 2329 317
imp 5582 95
all 5583
imp 5584 95
+ 322 2327
= 20 5586
imp 5587 95
all 5588
imp 5589 95
imp 5590 95
imp 5585 5591
imp 5592 95
imp 5593 95
imp 5581 5594
imp 5595 95
imp 5596 95
imp 330 5597
imp 5598 95
imp 5599 95
all 5600
imp 5601 95
imp 5602 95
all 5603
imp 5604 95
imp 446 5605
imp 5561 5606
all 5607
all 5608
ind 2357
imp 334 2323
all 5611
all 5612
imp 5613 435
imp 5614 95
imp 5615 95
imp 330 5616
imp 5617 95
imp 5618 95
all 5619
imp 5620 95
imp 5621 95
all 5622
imp 5623 95
= 0 75
= 70 57
imp 334 602
all 5627
all 5628
imp 5629 435
imp 5630 95
imp 5631 95
imp 330 5632
imp 5633 95
imp 5634 95
all 5635
imp 5636 95
imp 5637 95
all 5638
imp 5639 95
imp 5640 790
spec 792 118 2483
spec 5641 8 5642
mp 5561 5643 2483
subst 2380 8 57 5644 5369
= 61 57
imp 5537 435
imp 5647 95
imp 5648 95
imp 330 5649
imp 5650 95
imp 5651 95
all 5652
imp 5653 95
imp 5654 95
all 5655
imp 5656 95
imp 5657 790
spec 792 20 2483
spec 5658 0 5659
mp 446 5660 2483
subst 5376 0 57 5661 5378
subst 5646 57 0 5662 3634
subst 5626 57 8 5645 5663
refl 65
law 5665
subst 5625 65 57 5664 5666
spec 385 282 2483
subst 5624 57 65 5667 5668
intro 5669
intro 5670
gen 5671
gen 5672
mp 5609 5610 5673
* 8 4914
s 5675
+ 5676 0
= 5677 356
imp 5678 95
all 5679
imp 5680 95
+ 361 5675
= 133 5682
imp 5683 95
all 5684
imp 5685 95
imp 5686 95
imp 5681 5687
imp 5688 95
imp 349 5689
imp 3360 5690
all 5691
all 5692
imp 5693 3379
imp 5694 95
imp 5695 95
imp 330 5696
imp 5697 95
imp 5698 95
all 5699
imp 5700 95
imp 5701 95
all 5702
imp 5703 95
= 20 5276
imp 5705 95
imp 5704 5706
imp 5707 95
imp 5708 95
all 5709
s 486
= 175 5711
imp 5712 95
all 5713
imp 5714 95
imp 5715 5690
all 5716
all 5717
s 805
* 5719 8
s 5720
= 422 5721
imp 5722 95
all 5723
imp 5724 95
* 0 5721
+ 5726 118
= 20 5727
imp 5728 95
all 5729
imp 5730 95
imp 5731 95
imp 5725 5732
imp 5733 95
imp 5734 95
imp 5718 5735
imp 5736 95
imp 5737 95
imp 330 5738
imp 5739 95
imp 5740 95
all 5741
imp 5742 95
imp 5743 95
all 5744
imp 5745 95
* 8 5140
s 5747
+ 5748 0
= 5749 356
imp 5750 95
all 5751
imp 5752 95
+ 361 5747
= 133 5754
imp 5755 95
all 5756
imp 5757 95
imp 5758 95
imp 5753 5759
imp 5760 95
imp 349 5761
imp 3511 5762
all 5763
all 5764
imp 5765 3554
imp 5766 95
imp 5767 95
imp 330 5768
imp 5769 95
imp 5770 95
all 5771
imp 5772 95
imp 5773 95
all 5774
imp 5775 95
* 0 481
= 8 5777
imp 5778 95
imp 5776 5779
imp 5780 95
imp 5781 95
all 5782
imp 5783 95
imp 5746 5784
imp 809 5762
all 5786
all 5787
imp 5788 829
imp 5789 95
imp 5790 95
imp 330 5791
imp 5792 95
imp 5793 95
all 5794
imp 5795 95
imp 5796 95
all 5797
imp 5798 95
v n12
* 8 5800
s 5801
+ 5802 0
= 5803 356
imp 5804 95
all 5805
imp 5806 95
+ 361 5801
= 133 5808
imp 5809 95
all 5810
imp 5811 95
imp 5812 95
imp 5807 5813
imp 5814 95
imp 349 5815
imp 585 5816
all 5817
all 5818
imp 5819 622
imp 5820 95
imp 5821 95
imp 330 5822
imp 5823 95
imp 5824 95
all 5825
imp 5826 95
imp 5827 95
all 5828
imp 5829 95
* 0 402
= 8 5831
imp 5832 95
imp 5830 5833
imp 5834 95
imp 5835 95
all 5836
imp 5837 95
imp 5799 5838
all 5839
spec 865 133 2483
spec 5840 20 5841
spec 5785 8 5842
mp 5474 5843 2483
* 4914 586
* 8 5845
s 5846
+ 5847 0
= 5848 356
imp 5849 95
all 5850
imp 5851 95
+ 361 5846
= 133 5853
imp 5854 95
all 5855
imp 5856 95
imp 5857 95
imp 5852 5858
imp 5859 95
imp 349 5860
imp 5715 5861
all 5862
all 5863
s 4800
+ 5865 0
= 5866 5721
imp 5867 95
all 5868
imp 5869 95
+ 5726 4800
= 20 5871
imp 5872 95
all 5873
imp 5874 95
imp 5875 95
imp 5870 5876
imp 5877 95
imp 5878 95
imp 5864 5879
imp 5880 95
imp 5881 95
imp 330 5882
imp 5883 95
imp 5884 95
all 5885
imp 5886 95
imp 5887 95
all 5888
imp 5889 95
imp 3511 5690
all 5891
all 5892
imp 5893 3554
imp 5894 95
imp 5895 95
imp 330 5896
imp 5897 95
imp 5898 95
all 5899
imp 5900 95
imp 5901 95
all 5902
imp 5903 95
imp 5904 5706
imp 5905 95
imp 5906 95
all 5907
imp 5715 602
all 5909
all 5910
= 638 5721
imp 5912 95
all 5913
imp 5914 95
+ 5726 133
= 20 5916
imp 5917 95
all 5918
imp 5919 95
imp 5920 95
imp 5915 5921
imp 5922 95
imp 5923 95
imp 5911 5924
imp 5925 95
imp 5926 95
imp 330 5927
imp 5928 95
imp 5929 95
all 5930
imp 5931 95
imp 5932 95
all 5933
imp 5934 95
s 586
= 175 5936
imp 5937 95
all 5938
imp 5939 95
imp 5940 5690
all 5941
all 5942
s 3336
* 5944 8
s 5945
= 422 5946
imp 5947 95
all 5948
imp 5949 95
* 0 5946
+ 5951 118
= 20 5952
imp 5953 95
all 5954
imp 5955 95
imp 5956 95
imp 5950 5957
imp 5958 95
imp 5959 95
imp 5943 5960
imp 5961 95
imp 5962 95
imp 330 5963
imp 5964 95
imp 5965 95
all 5966
imp 5967 95
imp 5968 95
all 5969
imp 5970 95
= 175 4914
imp 5972 95
all 5973
imp 5974 95
imp 5975 5762
all 5976
all 5977
* 5711 8
s 5979
= 422 5980
imp 5981 95
all 5982
imp 5983 95
* 0 5980
+ 5985 118
= 20 5986
imp 5987 95
all 5988
imp 5989 95
imp 5990 95
imp 5984 5991
imp 5992 95
imp 5993 95
imp 5978 5994
imp 5995 95
imp 5996 95
imp 330 5997
imp 5998 95
imp 5999 95
all 6000
imp 6001 95
imp 6002 95
all 6003
imp 6004 95
imp 6005 5779
imp 6006 95
imp 6007 95
all 6008
imp 6009 95
imp 5971 6010
spec 5840 118 5841
spec 6011 8 6012
mp 5935 6013 2483
* 5140 4914
* 8 6015
s 6016
+ 6017 0
= 6018 356
imp 6019 95
all 6020
imp 6021 95
+ 361 6016
= 133 6023
imp 6024 95
all 6025
imp 6026 95
imp 6027 95
imp 6022 6028
imp 6029 95
imp 349 6030
imp 5940 6031
all 6032
all 6033
s 4839
+ 6035 0
= 6036 5946
imp 6037 95
all 6038
imp 6039 95
+ 5951 4839
= 20 6041
imp 6042 95
all 6043
imp 6044 95
imp 6045 95
imp 6040 6046
imp 6047 95
imp 6048 95
imp 6034 6049
imp 6050 95
imp 6051 95
imp 330 6052
imp 6053 95
imp 6054 95
all 6055
imp 6056 95
imp 6057 95
all 6058
imp 6059 95
s 4914
= 175 6061
imp 6062 95
all 6063
imp 6064 95
* 5800 5140
* 8 6066
s 6067
+ 6068 0
= 6069 356
imp 6070 95
all 6071
imp 6072 95
+ 361 6067
= 133 6074
imp 6075 95
all 6076
imp 6077 95
imp 6078 95
imp 6073 6079
imp 6080 95
imp 349 6081
imp 6065 6082
all 6083
all 6084
s 5711
* 6086 8
s 6087
= 422 6088
imp 6089 95
all 6090
imp 6091 95
* 0 6088
+ 6093 118
= 20 6094
imp 6095 95
all 6096
imp 6097 95
imp 6098 95
imp 6092 6099
imp 6100 95
imp 6101 95
imp 6085 6102
imp 6103 95
imp 6104 95
imp 330 6105
imp 6106 95
imp 6107 95
all 6108
imp 6109 95
imp 6110 95
all 6111
imp 6112 95
* 65 4839
= 0 2327
* 75 4866
= 855 6116
refl 118
law 6118
subst 4555 118 760 2483 6119
* 20 402
* 6121 0
= 6122 6116
subst 2361 20 5276 2483 5414
* 6121 760
= 6125 0
* 350 481
* 8 6127
* 0 6128
= 0 6116
= 6116 0
* 70 6127
* 1357 0
* 8 76
= 6133 6134
spec 92 0 2483
spec 91 8 6136
spec 6135 6127 6137
* 70 4839
* 1357 4866
= 6140 6133
* 402 0
= 6142 5831
spec 72 481 2483
spec 6143 350 6144
refl 6139
law 6146
subst 6141 4839 6127 6145 6147
* 0 4866
= 6116 6149
refl 6114
law 6151
subst 6150 65 70 4283 6152
subst 6131 6139 6132 6148 6153
subst 6131 6132 6129 6138 6154
subst 6130 6114 6129 6155 6152
* 0 6127
* 8 6157
* 481 402
* 8 6159
* 20 6160
= 6161 0
* 65 6127
* 75 6159
* 0 6159
= 6164 6165
refl 6163
law 6167
subst 6166 65 70 4283 6168
= 0 6164
* 154 0
* 118 65
= 6171 6172
all 6173
spec 92 8 2483
spec 6174 0 6175
spec 90 6127 6176
subst 6170 6163 6158 6177 6168
subst 6162 6163 6132 6169 6178
subst 6162 6132 6129 6138 6179
* 481 5276
* 8 6181
* 402 760
* 20 6183
= 6184 76
= 6183 0
* 0 4839
* 8 4866
= 6188 65
refl 6187
law 6190
subst 6189 4839 6127 6145 6191
* 5777 350
* 403 0
* 8 6142
= 6194 6195
spec 91 481 6136
spec 6196 350 6197
* 481 0
* 6199 350
* 4876 481
= 6201 5777
spec 6143 0 6144
refl 6200
law 6204
subst 6202 6199 5777 6203 6205
= 0 6201
* 4876 0
* 402 65
= 6208 6209
* 4903 0
* 486 65
= 6211 6212
all 6213
spec 92 481 2483
spec 6214 0 6215
spec 6210 350 6216
subst 6207 6200 6181 6217 6205
subst 6186 6200 6193 6206 6218
subst 6186 6193 6187 6198 6219
subst 6186 6187 6157 6192 6220
refl 6182
law 6222
subst 6185 6181 6157 6221 6223
* 20 6142
= 6122 6225
spec 6174 481 6175
spec 6226 5276 6227
subst 6126 6182 6158 6224 6228
subst 6126 6158 6129 6180 6229
subst 6126 6129 6114 6156 6230
subst 6123 5276 20 6124 6231
subst 6117 760 118 6120 6232
refl 282
law 6234
subst 6115 282 6114 6233 6235
imp 3511 6031
all 6237
all 6238
imp 6239 3798
imp 6240 95
imp 6241 95
imp 330 6242
imp 6243 95
imp 6244 95
all 6245
imp 6246 95
imp 6247 95
all 6248
imp 6249 95
imp 5975 6082
all 6251
all 6252
imp 6253 5994
imp 6254 95
imp 6255 95
imp 330 6256
imp 6257 95
imp 6258 95
all 6259
imp 6260 95
imp 6261 95
all 6262
imp 6263 95
* 118 5845
s 6265
+ 6266 0
= 6267 6088
imp 6268 95
all 6269
imp 6270 95
+ 6093 6265
= 20 6272
imp 6273 95
all 6274
imp 6275 95
imp 6276 95
imp 6271 6277
imp 6278 95
imp 6279 95
imp 6085 6280
imp 6281 95
imp 6282 95
imp 330 6283
imp 6284 95
imp 6285 95
all 6286
imp 6287 95
imp 6288 95
all 6289
imp 6290 95
imp 6264 6291
v n13
* 6293 5800
* 8 6294
s 6295
+ 6296 0
= 6297 356
imp 6298 95
all 6299
imp 6300 95
+ 361 6295
= 133 6302
imp 6303 95
all 6304
imp 6305 95
imp 6306 95
imp 6301 6307
imp 6308 95
imp 349 6309
imp 485 6310
all 6311
all 6312
imp 6313 522
imp 6314 95
imp 6315 95
imp 330 6316
imp 6317 95
imp 6318 95
all 6319
imp 6320 95
imp 6321 95
all 6322
imp 6323 95
imp 809 6310
all 6325
all 6326
* 118 6015
s 6328
+ 6329 0
= 6330 815
imp 6331 95
all 6332
imp 6333 95
+ 820 6328
= 20 6335
imp 6336 95
all 6337
imp 6338 95
imp 6339 95
imp 6334 6340
imp 6341 95
imp 6342 95
imp 6327 6343
imp 6344 95
imp 6345 95
imp 330 6346
imp 6347 95
imp 6348 95
all 6349
imp 6350 95
imp 6351 95
all 6352
imp 6353 95
imp 6324 6354
all 6355
spec 1298 4839 2483
spec 6356 133 6357
spec 6292 65 6358
imp 5765 3530
imp 6360 95
imp 6361 95
imp 330 6362
imp 6363 95
imp 6364 95
all 6365
imp 6366 95
imp 6367 95
all 6368
imp 6369 95
imp 5975 5816
all 6371
all 6372
= 2613 5980
imp 6374 95
all 6375
imp 6376 95
+ 5985 350
= 20 6378
imp 6379 95
all 6380
imp 6381 95
imp 6382 95
imp 6377 6383
imp 6384 95
imp 6385 95
imp 6373 6386
imp 6387 95
imp 6388 95
imp 330 6389
imp 6390 95
imp 6391 95
all 6392
imp 6393 95
imp 6394 95
all 6395
imp 6396 95
* 350 118
s 6398
+ 6399 0
= 6400 5980
imp 6401 95
all 6402
imp 6403 95
+ 5985 6398
= 20 6405
imp 6406 95
all 6407
imp 6408 95
imp 6409 95
imp 6404 6410
imp 6411 95
imp 6412 95
imp 6253 6413
imp 6414 95
imp 6415 95
imp 330 6416
imp 6417 95
imp 6418 95
all 6419
imp 6420 95
imp 6421 95
all 6422
imp 6423 95
imp 6005 6424
imp 6397 6425
= 175 5140
imp 6427 95
all 6428
imp 6429 95
* 8 6293
s 6431
+ 6432 0
= 6433 356
imp 6434 95
all 6435
imp 6436 95
+ 361 6431
= 133 6438
imp 6439 95
all 6440
imp 6441 95
imp 6442 95
imp 6437 6443
imp 6444 95
imp 349 6445
imp 6430 6446
all 6447
all 6448
* 5936 8
s 6450
= 638 6451
imp 6452 95
all 6453
imp 6454 95
* 0 6451
+ 6456 133
= 20 6457
imp 6458 95
all 6459
imp 6460 95
imp 6461 95
imp 6455 6462
imp 6463 95
imp 6464 95
imp 6449 6465
imp 6466 95
imp 6467 95
imp 330 6468
imp 6469 95
imp 6470 95
all 6471
imp 6472 95
imp 6473 95
all 6474
imp 6475 95
imp 6430 5816
all 6477
all 6478
= 422 6451
imp 6480 95
all 6481
imp 6482 95
+ 6456 118
= 20 6484
imp 6485 95
all 6486
imp 6487 95
imp 6488 95
imp 6483 6489
imp 6490 95
imp 6491 95
imp 6479 6492
imp 6493 95
imp 6494 95
imp 330 6495
imp 6496 95
imp 6497 95
all 6498
imp 6499 95
imp 6500 95
all 6501
imp 6502 95
imp 6430 6310
all 6504
all 6505
= 2329 6451
imp 6507 95
all 6508
imp 6509 95
+ 6456 2327
= 20 6511
imp 6512 95
all 6513
imp 6514 95
imp 6515 95
imp 6510 6516
imp 6517 95
imp 6518 95
imp 6506 6519
imp 6520 95
imp 6521 95
imp 330 6522
imp 6523 95
imp 6524 95
all 6525
imp 6526 95
imp 6527 95
all 6528
imp 6529 95
imp 6503 6530
imp 6476 6531
all 6532
spec 6533 8 2483
spec 6426 0 6534
mp 6370 6535 2483
mp 5904 6536 2483
mp 6250 6359 6537
subst 6113 6114 282 6236 6538
intro 6539
mp 5705 2483 2483
intro 6541
intro 6542
mp 5905 2483 6543
intro 6544
dne 6545
mp 5705 6540 6546
intro 6547
mp 5904 2483 2483
intro 6549
intro 6550
mp 5905 2483 6551
intro 6552
dne 6553
mp 5904 6548 6554
intro 6555
mp 5906 6556 2483
mp 6060 2483 6557
intro 6558
gen 6559
mp 5908 6014 6560
intro 6561
dne 6562
intro 6563
mp 5707 2483 6543
intro 6565
dne 6566
mp 5705 6564 6567
intro 6568
mp 5704 2483 2483
intro 6570
intro 6571
mp 5707 2483 6572
intro 6573
dne 6574
mp 5704 6569 6575
intro 6576
mp 5708 6577 2483
mp 5890 2483 6578
intro 6579
gen 6580
mp 5710 5844 6581
intro 6582
dne 6583
intro 6584
intro 6585
gen 6586
gen 6587
intro 6588
gen 6589
mp 5534 5674 6590
gen 6591
gen 6592
mp 2360 5439 6593
intro 6594
imp 5477 5463
imp 6596 95
imp 6597 95
imp 330 6598
imp 6599 95
imp 6600 95
all 6601
imp 6602 95
imp 6603 95
all 6604
imp 6605 95
imp 5501 110
imp 6606 6607
all 6608
all 6609
imp 2293 6610
all 6611
imp 421 5550
imp 6613 95
imp 6614 95
imp 330 6615
imp 6616 95
imp 6617 95
all 6618
imp 6619 95
imp 6620 95
all 6621
imp 6622 95
imp 446 110
imp 6623 6624
all 6625
all 6626
ind 2293
spec 5658 8 5659
mp 6623 6629 2483
subst 2419 57 0 5662 6630
intro 6631
intro 6632
gen 6633
gen 6634
mp 6627 6628 6635
imp 3360 602
all 6637
all 6638
imp 6639 3379
imp 6640 95
imp 6641 95
imp 330 6642
imp 6643 95
imp 6644 95
all 6645
imp 6646 95
imp 6647 95
all 6648
imp 6649 95
* 0 133
= 20 6651
imp 6652 95
imp 6650 6653
imp 6654 95
imp 6655 95
all 6656
imp 5911 5735
imp 6658 95
imp 6659 95
imp 330 6660
imp 6661 95
imp 6662 95
all 6663
imp 6664 95
imp 6665 95
all 6666
imp 6667 95
= 8 5276
imp 6669 95
imp 5904 6670
imp 6671 95
imp 6672 95
all 6673
imp 6674 95
imp 6668 6675
imp 809 5690
all 6677
all 6678
imp 6679 829
imp 6680 95
imp 6681 95
imp 330 6682
imp 6683 95
imp 6684 95
all 6685
imp 6686 95
imp 6687 95
all 6688
imp 6689 95
imp 585 5762
all 6691
all 6692
imp 6693 622
imp 6694 95
imp 6695 95
imp 330 6696
imp 6697 95
imp 6698 95
all 6699
imp 6700 95
imp 6701 95
all 6702
imp 6703 95
imp 6704 5779
imp 6705 95
imp 6706 95
all 6707
imp 6708 95
imp 6690 6709
all 6710
spec 865 118 2483
spec 6711 20 6712
spec 6676 8 6713
mp 6606 6714 2483
= 118 20
= 133 0
* 20 481
= 6718 0
subst 2361 20 5276 6546 5414
= 6718 5777
imp 5893 3530
imp 6722 95
imp 6723 95
imp 330 6724
imp 6725 95
imp 6726 95
all 6727
imp 6728 95
imp 6729 95
all 6730
imp 6731 95
imp 5978 6386
imp 6733 95
imp 6734 95
imp 330 6735
imp 6736 95
imp 6737 95
all 6738
imp 6739 95
imp 6740 95
all 6741
imp 6742 95
imp 6005 2419
imp 6743 6744
imp 6479 6465
imp 6746 95
imp 6747 95
imp 330 6748
imp 6749 95
imp 6750 95
all 6751
imp 6752 95
imp 6753 95
all 6754
imp 6755 95
imp 6503 110
imp 6756 6757
all 6758
spec 6759 8 2483
spec 6745 0 6760
= 118 351
imp 6762 95
imp 6732 6763
mp 6732 2483 2483
intro 6765
intro 6766
mp 6764 2483 6767
intro 6768
dne 6769
mp 6732 6761 6770
mp 5904 6771 6554
refl 351
law 6773
subst 6721 8 0 6772 6774
subst 6719 5276 20 6720 6775
mp 6762 2483 2483
intro 6777
intro 6778
mp 6764 2483 6779
intro 6780
dne 6781
subst 6717 351 20 6776 6782
mp 6716 2483 6783
intro 6784
gen 6785
mp 5908 6014 6786
intro 6787
dne 6788
mp 40 2483 6789
intro 6790
gen 6791
mp 6657 6715 6792
intro 6793
dne 6794
intro 6795
intro 6796
gen 6797
gen 6798
intro 6799
gen 6800
mp 6612 6636 6801
gen 6802
mp 2295 6595 6803
intro 6804
imp 840 95
all 6806
imp 6807 95
imp 2263 6808
all 6809
imp 789 95
all 6811
imp 6812 95
ind 2263
spec 6811 57 2483
spec 385 0 2483
mp 385 6815 6816
intro 6817
mp 6813 6814 6818
imp 5501 95
all 6820
imp 6821 95
spec 6820 4280 2483
* 118 481
s 6824
+ 6825 0
= 6826 5449
imp 6827 95
all 6828
imp 6829 95
+ 5454 6824
= 20 6831
imp 6832 95
all 6833
imp 6834 95
imp 6835 95
imp 6830 6836
imp 6837 95
imp 6838 95
imp 5477 6839
imp 6840 95
imp 6841 95
imp 330 6842
imp 6843 95
imp 6844 95
all 6845
imp 6846 95
imp 6847 95
all 6848
imp 6849 95
imp 854 6850
imp 485 602
all 6852
all 6853
imp 6854 522
imp 6855 95
imp 6856 95
imp 330 6857
imp 6858 95
imp 6859 95
all 6860
imp 6861 95
imp 6862 95
all 6863
imp 6864 95
imp 809 602
all 6866
all 6867
* 118 402
s 6869
+ 6870 0
= 6871 815
imp 6872 95
all 6873
imp 6874 95
+ 820 6869
= 20 6876
imp 6877 95
all 6878
imp 6879 95
imp 6880 95
imp 6875 6881
imp 6882 95
imp 6883 95
imp 6868 6884
imp 6885 95
imp 6886 95
imp 330 6887
imp 6888 95
imp 6889 95
all 6890
imp 6891 95
imp 6892 95
all 6893
imp 6894 95
imp 6865 6895
all 6896
spec 1298 20 2483
spec 6897 8 6898
spec 6851 0 6899
mp 888 6900 2483
mp 1295 6823 6901
intro 6902
mp 6822 2483 6903
intro 6904
gen 6905
mp 2262 2483 6906
intro 6907
dne 6908
intro 6909
gen 6910
mp 6810 6819 6911
gen 6912
mp 2265 6805 6913
intro 6914
= 2259 0
* 314 2257
* 1590 1
+ 6917 6918
= 6919 0
= 1614 0
+ 1614 1
spec 3 1614 2483
+ 1614 0
= 6922 6924
refl 6922
law 6926
subst 6925 1 1 3280 6927
= 1614 2
= 0 1614
spec 3 1613 2483
refl 1614
law 6932
subst 6930 1614 1613 6931 6933
subst 6929 1613 1614 6934 6933
subst 6921 6922 6922 6928 6935
subst 6921 6922 1614 6923 6936
+ 1613 6918
+ 1613 0
= 6938 6939
spec 52 1590 2483
refl 6938
law 6942
subst 6940 6918 1 6941 6943
+ 0 6918
= 6919 6945
= 6917 1426
refl 6917
law 6948
subst 6947 2257 1610 2483 6949
refl 6919
law 6951
subst 6946 6917 1613 6950 6952
subst 6920 6938 1614 6944 6953
subst 6920 1614 1614 6937 6954
+ 1585 0
* 1590 6956
+ 6917 2939
= 6957 6958
* 1590 1441
* 1590 8
* 314 6961
+ 6962 2939
= 6960 6963
all 6964
spec 1447 1590 2483
spec 6965 1582 6966
spec 6959 1 6967
subst 6916 6919 1614 6955 6968
= 2259 2939
refl 1586
law 6971
refl 2259
law 6973
subst 6970 1586 1586 6972 6974
subst 6916 2259 1614 6969 6975
mp 2260 6915 6976
intro 6977
= 2257 0
* 314 2255
+ 6980 6918
= 6981 0
= 1610 0
+ 1610 1
spec 3 1610 2483
+ 1610 0
= 6984 6986
refl 6984
law 6988
subst 6987 1 1 3280 6989
= 1610 2
= 0 1610
spec 3 1609 2483
refl 1610
law 6994
subst 6992 1610 1609 6993 6995
subst 6991 1609 1610 6996 6995
subst 6983 6984 6984 6990 6997
subst 6983 6984 1610 6985 6998
+ 1609 6918
+ 1609 0
= 7000 7001
refl 7000
law 7003
subst 7002 6918 1 6941 7004
= 6981 6945
= 6980 1426
refl 6980
law 7008
subst 7007 2255 1606 2483 7009
refl 6981
law 7011
subst 7006 6980 1609 7010 7012
subst 6982 7000 1610 7005 7013
subst 6982 1610 1610 6999 7014
+ 1581 0
* 1590 7016
+ 6980 2939
= 7017 7018
spec 6965 1578 6966
spec 7019 1 7020
subst 6979 6981 1610 7015 7021
= 2257 2939
refl 1582
law 7024
refl 2257
law 7026
subst 7023 1582 1582 7025 7027
subst 6979 2257 1610 7022 7028
mp 2258 6978 7029
intro 7030
= 2255 0
* 314 2253
+ 7033 6918
= 7034 0
= 1606 0
+ 1606 1
spec 3 1606 2483
+ 1606 0
= 7037 7039
refl 7037
law 7041
subst 7040 1 1 3280 7042
= 1606 2
= 0 1606
spec 3 1605 2483
refl 1606
law 7047
subst 7045 1606 1605 7046 7048
subst 7044 1605 1606 7049 7048
subst 7036 7037 7037 7043 7050
subst 7036 7037 1606 7038 7051
+ 1605 6918
+ 1605 0
= 7053 7054
refl 7053
law 7056
subst 7055 6918 1 6941 7057
= 7034 6945
= 7033 1426
refl 7033
law 7061
subst 7060 2253 1602 2483 7062
refl 7034
law 7064
subst 7059 7033 1605 7063 7065
subst 7035 7053 1606 7058 7066
subst 7035 1606 1606 7052 7067
+ 1577 0
* 1590 7069
+ 7033 2939
= 7070 7071
spec 6965 1574 6966
spec 7072 1 7073
subst 7032 7034 1606 7068 7074
= 2255 2939
refl 1578
law 7077
refl 2255
law 7079
subst 7076 1578 1578 7078 7080
subst 7032 2255 1606 7075 7081
mp 2256 7031 7082
intro 7083
= 2253 0
* 314 2251
+ 7086 6918
= 7087 0
= 1602 0
+ 1602 1
spec 3 1602 2483
+ 1602 0
= 7090 7092
refl 7090
law 7094
subst 7093 1 1 3280 7095
= 1602 2
= 0 1602
spec 3 1601 2483
refl 1602
law 7100
subst 7098 1602 1601 7099 7101
subst 7097 1601 1602 7102 7101
subst 7089 7090 7090 7096 7103
subst 7089 7090 1602 7091 7104
+ 1601 6918
+ 1601 0
= 7106 7107
refl 7106
law 7109
subst 7108 6918 1 6941 7110
= 7087 6945
= 7086 1426
refl 7086
law 7114
subst 7113 2251 1598 2483 7115
refl 7087
law 7117
subst 7112 7086 1601 7116 7118
subst 7088 7106 1602 7111 7119
subst 7088 1602 1602 7105 7120
+ 1573 0
* 1590 7122
+ 7086 2939
= 7123 7124
spec 6965 1450 6966
spec 7125 1 7126
subst 7085 7087 1602 7121 7127
= 2253 2939
refl 1574
law 7130
refl 2253
law 7132
subst 7129 1574 1574 7131 7133
subst 7085 2253 1602 7128 7134
mp 2254 7084 7135
intro 7136
= 2251 0
* 314 2249
+ 7139 6918
= 7140 0
= 1598 0
+ 1598 1
spec 3 1598 2483
+ 1598 0
= 7143 7145
refl 7143
law 7147
subst 7146 1 1 3280 7148
= 1598 2
= 0 1598
spec 3 1597 2483
refl 1598
law 7153
subst 7151 1598 1597 7152 7154
subst 7150 1597 1598 7155 7154
subst 7142 7143 7143 7149 7156
subst 7142 7143 1598 7144 7157
+ 1597 6918
+ 1597 0
= 7159 7160
refl 7159
law 7162
subst 7161 6918 1 6941 7163
= 7140 6945
= 7139 1426
refl 7139
law 7167
subst 7166 2249 1594 2483 7168
refl 7140
law 7170
subst 7165 7139 1597 7169 7171
subst 7141 7159 1598 7164 7172
subst 7141 1598 1598 7158 7173
+ 1449 0
* 1590 7175
+ 7139 2939
= 7176 7177
spec 6965 1434 6966
spec 7178 1 7179
subst 7138 7140 1598 7174 7180
= 2251 2939
refl 1450
law 7183
refl 2251
law 7185
subst 7182 1450 1450 7184 7186
subst 7138 2251 1598 7181 7187
mp 2252 7137 7188
intro 7189
= 2249 0
* 1590 57
* 314 7192
+ 7193 6918
= 7194 0
= 1594 0
+ 1594 1
spec 3 1594 2483
+ 1594 0
= 7197 7199
refl 7197
law 7201
subst 7200 1 1 3280 7202
= 1594 2
= 0 1594
spec 3 1593 2483
refl 1594
law 7207
subst 7205 1594 1593 7206 7208
subst 7204 1593 1594 7209 7208
subst 7196 7197 7197 7203 7210
subst 7196 7197 1594 7198 7211
+ 1593 6918
+ 1593 0
= 7213 7214
refl 7213
law 7216
subst 7215 6918 1 6941 7217
= 7194 6945
= 7193 1426
spec 59 1590 2483
refl 7193
law 7222
subst 7220 7192 1590 7221 7223
refl 7194
law 7225
subst 7219 7193 1593 7224 7226
subst 7195 7213 1594 7218 7227
subst 7195 1594 1594 7212 7228
+ 1433 0
* 1590 7230
+ 7193 2939
= 7231 7232
spec 6965 57 6966
spec 7233 1 7234
subst 7191 7194 1594 7229 7235
= 2249 2939
refl 1434
law 7238
refl 2249
law 7240
subst 7237 1434 1434 7239 7241
subst 7191 2249 1594 7236 7242
mp 2250 7190 7243
intro 7244
= 2247 0
s 1502
= 7247 0
spec 1411 1502 2483
subst 7248 1588 1590 2483 7249
= 2247 199
refl 2247
law 7252
subst 7251 2245 1502 2483 7253
subst 7246 7247 1590 7250 7254
mp 2248 7245 7255
intro 7256
= 2245 0
s 1497
= 7259 0
spec 1411 1497 2483
subst 7260 1501 1502 2483 7261
= 2245 199
refl 2245
law 7264
subst 7263 2243 1497 2483 7265
subst 7258 7259 1502 7262 7266
mp 2246 7257 7267
intro 7268
= 2243 0
s 2237
= 7271 0
spec 1411 2237 2483
subst 7272 2241 1497 2483 7273
= 2243 199
refl 2243
law 7276
subst 7275 2239 2237 2483 7277
subst 7270 7271 1497 7274 7278
mp 2244 7269 7279
intro 7280
= 2241 0
* 314 1
+ 7283 57
+ 2237 7284
= 7285 0
+ 1486 1
* 314 7287
+ 7288 1432
= 7289 0
+ 1493 314
= 7291 0
* 314 1490
+ 7293 1
= 7294 0
= 0 1497
refl 1497
law 7297
subst 7296 1497 1497 7298 7298
+ 1496 0
= 1497 7300
subst 7301 1 1 3280 7298
= 7294 2
= 7293 1426
refl 7293
law 7305
subst 7304 1490 1491 2483 7306
refl 7294
law 7308
subst 7303 7293 1496 7307 7309
subst 7295 1497 1497 7302 7310
subst 7295 1497 1497 7299 7311
spec 1430 1486 2483
subst 7292 7294 1497 7312 7313
+ 1493 1432
+ 1493 0
= 7315 7316
refl 7315
law 7318
subst 7317 1432 314 3414 7319
+ 0 1432
= 7289 7321
= 7288 1426
spec 3 1486 2483
refl 7288
law 7325
subst 7323 7287 1486 7324 7326
refl 7289
law 7328
subst 7322 7288 1493 7327 7329
subst 7290 7315 7291 7320 7330
subst 7290 7291 1497 7314 7331
+ 7283 0
+ 2237 7333
+ 7288 222
= 7334 7335
+ 1493 8
+ 7337 7333
+ 7288 11
= 7338 7339
all 7340
+ 7337 1416
+ 1486 20
* 314 7343
+ 7344 11
= 7342 7345
all 7346
all 7347
spec 1424 1486 2483
spec 7348 1 7349
spec 7341 57 7350
spec 7336 57 7351
subst 7286 7289 1497 7332 7352
+ 2237 0
= 2241 7354
= 0 7284
= 7284 0
+ 1 57
spec 6 57 2483
= 7284 1410
= 7283 0
* 1432 1
mul0 1432
law 7363
= 7283 51
refl 7283
law 7366
subst 7365 314 1432 2749 7367
subst 7361 7362 1 7364 7368
refl 7284
law 7370
subst 7360 7283 1 7369 7371
subst 7357 7358 57 7359 7372
subst 7356 7284 57 7373 7371
refl 2241
law 7375
subst 7355 57 7284 7374 7376
= 2241 1410
refl 2237
law 7379
subst 7378 2237 2237 7380 7376
subst 7282 2241 7285 7377 7381
subst 7282 7285 1497 7353 7382
mp 2242 7281 7383
intro 7384
= 2239 0
s 1494
= 7387 0
spec 1411 1494 2483
subst 7388 2236 2237 2483 7389
= 2239 199
refl 2239
law 7392
subst 7391 2234 1494 2483 7393
subst 7386 7387 2237 7390 7394
mp 2240 7385 7395
intro 7396
= 2236 0
+ 1494 7284
= 7399 0
+ 7288 7358
= 7401 0
= 0 2237
subst 7403 2237 2237 7380 7380
+ 1493 7358
= 7405 7316
refl 7405
law 7407
subst 7406 7358 57 7359 7408
+ 0 7358
= 7401 7410
refl 7401
law 7412
subst 7411 7288 1493 7327 7413
subst 7402 7405 2237 7409 7414
subst 7402 2237 2237 7404 7415
+ 1494 7333
+ 7288 5
= 7417 7418
spec 7341 1 7350
spec 7419 57 7420
subst 7400 7401 2237 7416 7421
+ 1494 0
= 2236 7423
refl 2236
law 7425
subst 7424 57 7284 7374 7426
= 2236 1410
refl 1494
law 7429
subst 7428 1494 1494 7430 7426
subst 7398 2236 7399 7427 7431
subst 7398 7399 2237 7422 7432
mp 2238 7397 7433
intro 7434
= 2234 0
s 2228
= 7437 0
spec 1411 2228 2483
subst 7438 2232 1494 2483 7439
= 2234 199
refl 2234
law 7442
subst 7441 2230 2228 2483 7443
subst 7436 7437 1494 7440 7444
mp 2235 7435 7445
intro 7446
= 2232 0
+ 2228 7284
= 7449 0
+ 1896 1
* 314 7451
+ 7452 1432
= 7453 0
+ 2222 314
= 7455 0
* 314 1900
+ 7457 1
= 7458 0
= 0 1494
subst 7460 1494 1494 7430 7430
= 1494 7316
subst 7462 1 1 3280 7430
= 7458 2
= 7457 1426
refl 7457
law 7466
subst 7465 1900 1486 2483 7467
refl 7458
law 7469
subst 7464 7457 1493 7468 7470
subst 7459 1494 1494 7463 7471
subst 7459 1494 1494 7461 7472
spec 1430 1896 2483
subst 7456 7458 1494 7473 7474
+ 2222 1432
+ 2222 0
= 7476 7477
refl 7476
law 7479
subst 7478 1432 314 3414 7480
= 7453 7321
= 7452 1426
spec 3 1896 2483
refl 7452
law 7485
subst 7483 7451 1896 7484 7486
refl 7453
law 7488
subst 7482 7452 2222 7487 7489
subst 7454 7476 7455 7481 7490
subst 7454 7455 1494 7475 7491
+ 2228 7333
+ 7452 222
= 7493 7494
+ 2222 8
+ 7496 7333
+ 7452 11
= 7497 7498
all 7499
+ 7496 1416
+ 1896 20
* 314 7502
+ 7503 11
= 7501 7504
all 7505
all 7506
spec 1424 1896 2483
spec 7507 1 7508
spec 7500 57 7509
spec 7495 57 7510
subst 7450 7453 1494 7492 7511
+ 2228 0
= 2232 7513
refl 2232
law 7515
subst 7514 57 7284 7374 7516
= 2232 1410
refl 2228
law 7519
subst 7518 2228 2228 7520 7516
subst 7448 2232 7449 7517 7521
subst 7448 7449 1494 7512 7522
mp 2233 7447 7523
intro 7524
= 2230 0
s 2223
= 7527 0
spec 1411 2223 2483
subst 7528 2227 2228 2483 7529
= 2230 199
refl 2230
law 7532
subst 7531 2225 2223 2483 7533
subst 7526 7527 2228 7530 7534
mp 2231 7525 7535
intro 7536
= 2227 0
+ 2223 7284
= 7539 0
+ 7452 7358
= 7541 0
= 0 2228
subst 7543 2228 2228 7520 7520
+ 2222 7358
= 7545 7477
refl 7545
law 7547
subst 7546 7358 57 7359 7548
= 7541 7410
refl 7541
law 7551
subst 7550 7452 2222 7487 7552
subst 7542 7545 2228 7549 7553
subst 7542 2228 2228 7544 7554
+ 2223 7333
+ 7452 5
= 7556 7557
spec 7500 1 7509
spec 7558 57 7559
subst 7540 7541 2228 7555 7560
+ 2223 0
= 2227 7562
refl 2227
law 7564
subst 7563 57 7284 7374 7565
= 2227 1410
refl 2223
law 7568
subst 7567 2223 2223 7569 7565
subst 7538 2227 7539 7566 7570
subst 7538 7539 2228 7561 7571
mp 2229 7537 7572
intro 7573
= 2225 0
s 2217
= 7576 0
spec 1411 2217 2483
subst 7577 2221 2223 2483 7578
= 2225 199
refl 2225
law 7581
subst 7580 2219 2217 2483 7582
subst 7575 7576 2223 7579 7583
mp 2226 7574 7584
intro 7585
= 2221 0
+ 2217 7284
= 7588 0
+ 1483 1
* 314 7590
+ 7591 1432
= 7592 0
+ 2211 314
= 7594 0
* 314 1895
+ 7596 1
= 7597 0
= 0 2223
subst 7599 2223 2223 7569 7569
= 2223 7477
subst 7601 1 1 3280 7569
= 7597 2
= 7596 1426
refl 7596
law 7605
subst 7604 1895 1896 2483 7606
refl 7597
law 7608
subst 7603 7596 2222 7607 7609
subst 7598 2223 2223 7602 7610
subst 7598 2223 2223 7600 7611
spec 1430 1483 2483
subst 7595 7597 2223 7612 7613
+ 2211 1432
+ 2211 0
= 7615 7616
refl 7615
law 7618
subst 7617 1432 314 3414 7619
= 7592 7321
= 7591 1426
spec 3 1483 2483
refl 7591
law 7624
subst 7622 7590 1483 7623 7625
refl 7592
law 7627
subst 7621 7591 2211 7626 7628
subst 7593 7615 7594 7620 7629
subst 7593 7594 2223 7614 7630
+ 2217 7333
+ 7591 222
= 7632 7633
+ 2211 8
+ 7635 7333
+ 7591 11
= 7636 7637
all 7638
+ 7635 1416
+ 1483 20
* 314 7641
+ 7642 11
= 7640 7643
all 7644
all 7645
spec 1424 1483 2483
spec 7646 1 7647
spec 7639 57 7648
spec 7634 57 7649
subst 7589 7592 2223 7631 7650
+ 2217 0
= 2221 7652
refl 2221
law 7654
subst 7653 57 7284 7374 7655
= 2221 1410
refl 2217
law 7658
subst 7657 2217 2217 7659 7655
subst 7587 2221 7588 7656 7660
subst 7587 7588 2223 7651 7661
mp 2224 7586 7662
intro 7663
= 2219 0
s 2212
= 7666 0
spec 1411 2212 2483
subst 7667 2216 2217 2483 7668
= 2219 199
refl 2219
law 7671
subst 7670 2214 2212 2483 7672
subst 7665 7666 2217 7669 7673
mp 2220 7664 7674
intro 7675
= 2216 0
+ 2212 7284
= 7678 0
+ 7591 7358
= 7680 0
= 0 2217
subst 7682 2217 2217 7659 7659
+ 2211 7358
= 7684 7616
refl 7684
law 7686
subst 7685 7358 57 7359 7687
= 7680 7410
refl 7680
law 7690
subst 7689 7591 2211 7626 7691
subst 7681 7684 2217 7688 7692
subst 7681 2217 2217 7683 7693
+ 2212 7333
+ 7591 5
= 7695 7696
spec 7639 1 7648
spec 7697 57 7698
subst 7679 7680 2217 7694 7699
+ 2212 0
= 2216 7701
refl 2216
law 7703
subst 7702 57 7284 7374 7704
= 2216 1410
refl 2212
law 7707
subst 7706 2212 2212 7708 7704
subst 7677 2216 7678 7705 7709
subst 7677 7678 2217 7700 7710
mp 2218 7676 7711
intro 7712
= 2214 0
s 2206
= 7715 0
spec 1411 2206 2483
subst 7716 2210 2212 2483 7717
= 2214 199
refl 2214
law 7720
subst 7719 2208 2206 2483 7721
subst 7714 7715 2212 7718 7722
mp 2215 7713 7723
intro 7724
= 2210 0
+ 2206 7284
= 7727 0
+ 1887 1
* 314 7729
+ 7730 1432
= 7731 0
+ 2200 314
= 7733 0
* 314 1891
+ 7735 1
= 7736 0
= 0 2212
subst 7738 2212 2212 7708 7708
= 2212 7616
subst 7740 1 1 3280 7708
= 7736 2
= 7735 1426
refl 7735
law 7744
subst 7743 1891 1483 2483 7745
refl 7736
law 7747
subst 7742 7735 2211 7746 7748
subst 7737 2212 2212 7741 7749
subst 7737 2212 2212 7739 7750
spec 1430 1887 2483
subst 7734 7736 2212 7751 7752
+ 2200 1432
+ 2200 0
= 7754 7755
refl 7754
law 7757
subst 7756 1432 314 3414 7758
= 7731 7321
= 7730 1426
spec 3 1887 2483
refl 7730
law 7763
subst 7761 7729 1887 7762 7764
refl 7731
law 7766
subst 7760 7730 2200 7765 7767
subst 7732 7754 7733 7759 7768
subst 7732 7733 2212 7753 7769
+ 2206 7333
+ 7730 222
= 7771 7772
+ 2200 8
+ 7774 7333
+ 7730 11
= 7775 7776
all 7777
+ 7774 1416
+ 1887 20
* 314 7780
+ 7781 11
= 7779 7782
all 7783
all 7784
spec 1424 1887 2483
spec 7785 1 7786
spec 7778 57 7787
spec 7773 57 7788
subst 7728 7731 2212 7770 7789
+ 2206 0
= 2210 7791
refl 2210
law 7793
subst 7792 57 7284 7374 7794
= 2210 1410
refl 2206
law 7797
subst 7796 2206 2206 7798 7794
subst 7726 2210 7727 7795 7799
subst 7726 7727 2212 7790 7800
mp 2213 7725 7801
intro 7802
= 2208 0
s 2201
= 7805 0
spec 1411 2201 2483
subst 7806 2205 2206 2483 7807
= 2208 199
refl 2208
law 7810
subst 7809 2203 2201 2483 7811
subst 7804 7805 2206 7808 7812
mp 2209 7803 7813
intro 7814
= 2205 0
+ 2201 7284
= 7817 0
+ 7730 7358
= 7819 0
= 0 2206
subst 7821 2206 2206 7798 7798
+ 2200 7358
= 7823 7755
refl 7823
law 7825
subst 7824 7358 57 7359 7826
= 7819 7410
refl 7819
law 7829
subst 7828 7730 2200 7765 7830
subst 7820 7823 2206 7827 7831
subst 7820 2206 2206 7822 7832
+ 2201 7333
+ 7730 5
= 7834 7835
spec 7778 1 7787
spec 7836 57 7837
subst 7818 7819 2206 7833 7838
+ 2201 0
= 2205 7840
refl 2205
law 7842
subst 7841 57 7284 7374 7843
= 2205 1410
refl 2201
law 7846
subst 7845 2201 2201 7847 7843
subst 7816 2205 7817 7844 7848
subst 7816 7817 2206 7839 7849
mp 2207 7815 7850
intro 7851
= 2203 0
s 2195
= 7854 0
spec 1411 2195 2483
subst 7855 2199 2201 2483 7856
= 2203 199
refl 2203
law 7859
subst 7858 2197 2195 2483 7860
subst 7853 7854 2201 7857 7861
mp 2204 7852 7862
intro 7863
= 2199 0
+ 2195 7284
= 7866 0
+ 1882 1
* 314 7868
+ 7869 1432
= 7870 0
+ 2189 314
= 7872 0
* 314 1886
+ 7874 1
= 7875 0
= 0 2201
subst 7877 2201 2201 7847 7847
= 2201 7755
subst 7879 1 1 3280 7847
= 7875 2
= 7874 1426
refl 7874
law 7883
subst 7882 1886 1887 2483 7884
refl 7875
law 7886
subst 7881 7874 2200 7885 7887
subst 7876 2201 2201 7880 7888
subst 7876 2201 2201 7878 7889
spec 1430 1882 2483
subst 7873 7875 2201 7890 7891
+ 2189 1432
+ 2189 0
= 7893 7894
refl 7893
law 7896
subst 7895 1432 314 3414 7897
= 7870 7321
= 7869 1426
spec 3 1882 2483
refl 7869
law 7902
subst 7900 7868 1882 7901 7903
refl 7870
law 7905
subst 7899 7869 2189 7904 7906
subst 7871 7893 7872 7898 7907
subst 7871 7872 2201 7892 7908
+ 2195 7333
+ 7869 222
= 7910 7911
+ 2189 8
+ 7913 7333
+ 7869 11
= 7914 7915
all 7916
+ 7913 1416
+ 1882 20
* 314 7919
+ 7920 11
= 7918 7921
all 7922
all 7923
spec 1424 1882 2483
spec 7924 1 7925
spec 7917 57 7926
spec 7912 57 7927
subst 7867 7870 2201 7909 7928
+ 2195 0
= 2199 7930
refl 2199
law 7932
subst 7931 57 7284 7374 7933
= 2199 1410
refl 2195
law 7936
subst 7935 2195 2195 7937 7933
subst 7865 2199 7866 7934 7938
subst 7865 7866 2201 7929 7939
mp 2202 7864 7940
intro 7941
= 2197 0
s 2190
= 7944 0
spec 1411 2190 2483
subst 7945 2194 2195 2483 7946
= 2197 199
refl 2197
law 7949
subst 7948 2192 2190 2483 7950
subst 7943 7944 2195 7947 7951
mp 2198 7942 7952
intro 7953
= 2194 0
+ 2190 7284
= 7956 0
+ 7869 7358
= 7958 0
= 0 2195
subst 7960 2195 2195 7937 7937
+ 2189 7358
= 7962 7894
refl 7962
law 7964
subst 7963 7358 57 7359 7965
= 7958 7410
refl 7958
law 7968
subst 7967 7869 2189 7904 7969
subst 7959 7962 2195 7966 7970
subst 7959 2195 2195 7961 7971
+ 2190 7333
+ 7869 5
= 7973 7974
spec 7917 1 7926
spec 7975 57 7976
subst 7957 7958 2195 7972 7977
+ 2190 0
= 2194 7979
refl 2194
law 7981
subst 7980 57 7284 7374 7982
= 2194 1410
refl 2190
law 7985
subst 7984 2190 2190 7986 7982
subst 7955 2194 7956 7983 7987
subst 7955 7956 2195 7978 7988
mp 2196 7954 7989
intro 7990
= 2192 0
s 2184
= 7993 0
spec 1411 2184 2483
subst 7994 2188 2190 2483 7995
= 2192 199
refl 2192
law 7998
subst 7997 2186 2184 2483 7999
subst 7992 7993 2190 7996 8000
mp 2193 7991 8001
intro 8002
= 2188 0
+ 2184 7284
= 8005 0
+ 1876 1
* 314 8007
+ 8008 1432
= 8009 0
+ 2178 314
= 8011 0
* 314 1880
+ 8013 1
= 8014 0
= 0 2190
subst 8016 2190 2190 7986 7986
= 2190 7894
subst 8018 1 1 3280 7986
= 8014 2
= 8013 1426
refl 8013
law 8022
subst 8021 1880 1882 2483 8023
refl 8014
law 8025
subst 8020 8013 2189 8024 8026
subst 8015 2190 2190 8019 8027
subst 8015 2190 2190 8017 8028
spec 1430 1876 2483
subst 8012 8014 2190 8029 8030
+ 2178 1432
+ 2178 0
= 8032 8033
refl 8032
law 8035
subst 8034 1432 314 3414 8036
= 8009 7321
= 8008 1426
spec 3 1876 2483
refl 8008
law 8041
subst 8039 8007 1876 8040 8042
refl 8009
law 8044
subst 8038 8008 2178 8043 8045
subst 8010 8032 8011 8037 8046
subst 8010 8011 2190 8031 8047
+ 2184 7333
+ 8008 222
= 8049 8050
+ 2178 8
+ 8052 7333
+ 8008 11
= 8053 8054
all 8055
+ 8052 1416
+ 1876 20
* 314 8058
+ 8059 11
= 8057 8060
all 8061
all 8062
spec 1424 1876 2483
spec 8063 1 8064
spec 8056 57 8065
spec 8051 57 8066
subst 8006 8009 2190 8048 8067
+ 2184 0
= 2188 8069
refl 2188
law 8071
subst 8070 57 7284 7374 8072
= 2188 1410
refl 2184
law 8075
subst 8074 2184 2184 8076 8072
subst 8004 2188 8005 8073 8077
subst 8004 8005 2190 8068 8078
mp 2191 8003 8079
intro 8080
= 2186 0
s 2179
= 8083 0
spec 1411 2179 2483
subst 8084 2183 2184 2483 8085
= 2186 199
refl 2186
law 8088
subst 8087 2181 2179 2483 8089
subst 8082 8083 2184 8086 8090
mp 2187 8081 8091
intro 8092
= 2183 0
+ 2179 7284
= 8095 0
+ 8008 7358
= 8097 0
= 0 2184
subst 8099 2184 2184 8076 8076
+ 2178 7358
= 8101 8033
refl 8101
law 8103
subst 8102 7358 57 7359 8104
= 8097 7410
refl 8097
law 8107
subst 8106 8008 2178 8043 8108
subst 8098 8101 2184 8105 8109
subst 8098 2184 2184 8100 8110
+ 2179 7333
+ 8008 5
= 8112 8113
spec 8056 1 8065
spec 8114 57 8115
subst 8096 8097 2184 8111 8116
+ 2179 0
= 2183 8118
refl 2183
law 8120
subst 8119 57 7284 7374 8121
= 2183 1410
refl 2179
law 8124
subst 8123 2179 2179 8125 8121
subst 8094 2183 8095 8122 8126
subst 8094 8095 2184 8117 8127
mp 2185 8093 8128
intro 8129
= 2181 0
s 2173
= 8132 0
spec 1411 2173 2483
subst 8133 2177 2179 2483 8134
= 2181 199
refl 2181
law 8137
subst 8136 2175 2173 2483 8138
subst 8131 8132 2179 8135 8139
mp 2182 8130 8140
intro 8141
= 2177 0
+ 2173 7284
= 8144 0
+ 1871 1
* 314 8146
+ 8147 1432
= 8148 0
+ 2167 314
= 8150 0
* 314 1875
+ 8152 1
= 8153 0
= 0 2179
subst 8155 2179 2179 8125 8125
= 2179 8033
subst 8157 1 1 3280 8125
= 8153 2
= 8152 1426
refl 8152
law 8161
subst 8160 1875 1876 2483 8162
refl 8153
law 8164
subst 8159 8152 2178 8163 8165
subst 8154 2179 2179 8158 8166
subst 8154 2179 2179 8156 8167
spec 1430 1871 2483
subst 8151 8153 2179 8168 8169
+ 2167 1432
+ 2167 0
= 8171 8172
refl 8171
law 8174
subst 8173 1432 314 3414 8175
= 8148 7321
= 8147 1426
spec 3 1871 2483
refl 8147
law 8180
subst 8178 8146 1871 8179 8181
refl 8148
law 8183
subst 8177 8147 2167 8182 8184
subst 8149 8171 8150 8176 8185
subst 8149 8150 2179 8170 8186
+ 2173 7333
+ 8147 222
= 8188 8189
+ 2167 8
+ 8191 7333
+ 8147 11
= 8192 8193
all 8194
+ 8191 1416
+ 1871 20
* 314 8197
+ 8198 11
= 8196 8199
all 8200
all 8201
spec 1424 1871 2483
spec 8202 1 8203
spec 8195 57 8204
spec 8190 57 8205
subst 8145 8148 2179 8187 8206
+ 2173 0
= 2177 8208
refl 2177
law 8210
subst 8209 57 7284 7374 8211
= 2177 1410
refl 2173
law 8214
subst 8213 2173 2173 8215 8211
subst 8143 2177 8144 8212 8216
subst 8143 8144 2179 8207 8217
mp 2180 8142 8218
intro 8219
= 2175 0
s 2168
= 8222 0
spec 1411 2168 2483
subst 8223 2172 2173 2483 8224
= 2175 199
refl 2175
law 8227
subst 8226 2170 2168 2483 8228
subst 8221 8222 2173 8225 8229
mp 2176 8220 8230
intro 8231
= 2172 0
+ 2168 7284
= 8234 0
+ 8147 7358
= 8236 0
= 0 2173
subst 8238 2173 2173 8215 8215
+ 2167 7358
= 8240 8172
refl 8240
law 8242
subst 8241 7358 57 7359 8243
= 8236 7410
refl 8236
law 8246
subst 8245 8147 2167 8182 8247
subst 8237 8240 2173 8244 8248
subst 8237 2173 2173 8239 8249
+ 2168 7333
+ 8147 5
= 8251 8252
spec 8195 1 8204
spec 8253 57 8254
subst 8235 8236 2173 8250 8255
+ 2168 0
= 2172 8257
refl 2172
law 8259
subst 8258 57 7284 7374 8260
= 2172 1410
refl 2168
law 8263
subst 8262 2168 2168 8264 8260
subst 8233 2172 8234 8261 8265
subst 8233 8234 2173 8256 8266
mp 2174 8232 8267
intro 8268
= 2170 0
s 2162
= 8271 0
spec 1411 2162 2483
subst 8272 2166 2168 2483 8273
= 2170 199
refl 2170
law 8276
subst 8275 2164 2162 2483 8277
subst 8270 8271 2168 8274 8278
mp 2171 8269 8279
intro 8280
= 2166 0
+ 2162 7284
= 8283 0
+ 1865 1
* 314 8285
+ 8286 1432
= 8287 0
+ 2156 314
= 8289 0
* 314 1869
+ 8291 1
= 8292 0
= 0 2168
subst 8294 2168 2168 8264 8264
= 2168 8172
subst 8296 1 1 3280 8264
= 8292 2
= 8291 1426
refl 8291
law 8300
subst 8299 1869 1871 2483 8301
refl 8292
law 8303
subst 8298 8291 2167 8302 8304
subst 8293 2168 2168 8297 8305
subst 8293 2168 2168 8295 8306
spec 1430 1865 2483
subst 8290 8292 2168 8307 8308
+ 2156 1432
+ 2156 0
= 8310 8311
refl 8310
law 8313
subst 8312 1432 314 3414 8314
= 8287 7321
= 8286 1426
spec 3 1865 2483
refl 8286
law 8319
subst 8317 8285 1865 8318 8320
refl 8287
law 8322
subst 8316 8286 2156 8321 8323
subst 8288 8310 8289 8315 8324
subst 8288 8289 2168 8309 8325
+ 2162 7333
+ 8286 222
= 8327 8328
+ 2156 8
+ 8330 7333
+ 8286 11
= 8331 8332
all 8333
+ 8330 1416
+ 1865 20
* 314 8336
+ 8337 11
= 8335 8338
all 8339
all 8340
spec 1424 1865 2483
spec 8341 1 8342
spec 8334 57 8343
spec 8329 57 8344
subst 8284 8287 2168 8326 8345
+ 2162 0
= 2166 8347
refl 2166
law 8349
subst 8348 57 7284 7374 8350
= 2166 1410
refl 2162
law 8353
subst 8352 2162 2162 8354 8350
subst 8282 2166 8283 8351 8355
subst 8282 8283 2168 8346 8356
mp 2169 8281 8357
intro 8358
= 2164 0
s 2157
= 8361 0
spec 1411 2157 2483
subst 8362 2161 2162 2483 8363
= 2164 199
refl 2164
law 8366
subst 8365 2159 2157 2483 8367
subst 8360 8361 2162 8364 8368
mp 2165 8359 8369
intro 8370
= 2161 0
+ 2157 7284
= 8373 0
+ 8286 7358
= 8375 0
= 0 2162
subst 8377 2162 2162 8354 8354
+ 2156 7358
= 8379 8311
refl 8379
law 8381
subst 8380 7358 57 7359 8382
= 8375 7410
refl 8375
law 8385
subst 8384 8286 2156 8321 8386
subst 8376 8379 2162 8383 8387
subst 8376 2162 2162 8378 8388
+ 2157 7333
+ 8286 5
= 8390 8391
spec 8334 1 8343
spec 8392 57 8393
subst 8374 8375 2162 8389 8394
+ 2157 0
= 2161 8396
refl 2161
law 8398
subst 8397 57 7284 7374 8399
= 2161 1410
refl 2157
law 8402
subst 8401 2157 2157 8403 8399
subst 8372 2161 8373 8400 8404
subst 8372 8373 2162 8395 8405
mp 2163 8371 8406
intro 8407
= 2159 0
s 2151
= 8410 0
spec 1411 2151 2483
subst 8411 2155 2157 2483 8412
= 2159 199
refl 2159
law 8415
subst 8414 2153 2151 2483 8416
subst 8409 8410 2157 8413 8417
mp 2160 8408 8418
intro 8419
= 2155 0
+ 2151 7284
= 8422 0
+ 1860 1
* 314 8424
+ 8425 1432
= 8426 0
+ 2145 314
= 8428 0
* 314 1864
+ 8430 1
= 8431 0
= 0 2157
subst 8433 2157 2157 8403 8403
= 2157 8311
subst 8435 1 1 3280 8403
= 8431 2
= 8430 1426
refl 8430
law 8439
subst 8438 1864 1865 2483 8440
refl 8431
law 8442
subst 8437 8430 2156 8441 8443
subst 8432 2157 2157 8436 8444
subst 8432 2157 2157 8434 8445
spec 1430 1860 2483
subst 8429 8431 2157 8446 8447
+ 2145 1432
+ 2145 0
= 8449 8450
refl 8449
law 8452
subst 8451 1432 314 3414 8453
= 8426 7321
= 8425 1426
spec 3 1860 2483
refl 8425
law 8458
subst 8456 8424 1860 8457 8459
refl 8426
law 8461
subst 8455 8425 2145 8460 8462
subst 8427 8449 8428 8454 8463
subst 8427 8428 2157 8448 8464
+ 2151 7333
+ 8425 222
= 8466 8467
+ 2145 8
+ 8469 7333
+ 8425 11
= 8470 8471
all 8472
+ 8469 1416
+ 1860 20
* 314 8475
+ 8476 11
= 8474 8477
all 8478
all 8479
spec 1424 1860 2483
spec 8480 1 8481
spec 8473 57 8482
spec 8468 57 8483
subst 8423 8426 2157 8465 8484
+ 2151 0
= 2155 8486
refl 2155
law 8488
subst 8487 57 7284 7374 8489
= 2155 1410
refl 2151
law 8492
subst 8491 2151 2151 8493 8489
subst 8421 2155 8422 8490 8494
subst 8421 8422 2157 8485 8495
mp 2158 8420 8496
intro 8497
= 2153 0
s 2146
= 8500 0
spec 1411 2146 2483
subst 8501 2150 2151 2483 8502
= 2153 199
refl 2153
law 8505
subst 8504 2148 2146 2483 8506
subst 8499 8500 2151 8503 8507
mp 2154 8498 8508
intro 8509
= 2150 0
+ 2146 7284
= 8512 0
+ 8425 7358
= 8514 0
= 0 2151
subst 8516 2151 2151 8493 8493
+ 2145 7358
= 8518 8450
refl 8518
law 8520
subst 8519 7358 57 7359 8521
= 8514 7410
refl 8514
law 8524
subst 8523 8425 2145 8460 8525
subst 8515 8518 2151 8522 8526
subst 8515 2151 2151 8517 8527
+ 2146 7333
+ 8425 5
= 8529 8530
spec 8473 1 8482
spec 8531 57 8532
subst 8513 8514 2151 8528 8533
+ 2146 0
= 2150 8535
refl 2150
law 8537
subst 8536 57 7284 7374 8538
= 2150 1410
refl 2146
law 8541
subst 8540 2146 2146 8542 8538
subst 8511 2150 8512 8539 8543
subst 8511 8512 2151 8534 8544
mp 2152 8510 8545
intro 8546
= 2148 0
s 2140
= 8549 0
spec 1411 2140 2483
subst 8550 2144 2146 2483 8551
= 2148 199
refl 2148
law 8554
subst 8553 2142 2140 2483 8555
subst 8548 8549 2146 8552 8556
mp 2149 8547 8557
intro 8558
= 2144 0
+ 2140 7284
= 8561 0
+ 1854 1
* 314 8563
+ 8564 1432
= 8565 0
+ 2134 314
= 8567 0
* 314 1858
+ 8569 1
= 8570 0
= 0 2146
subst 8572 2146 2146 8542 8542
= 2146 8450
subst 8574 1 1 3280 8542
= 8570 2
= 8569 1426
refl 8569
law 8578
subst 8577 1858 1860 2483 8579
refl 8570
law 8581
subst 8576 8569 2145 8580 8582
subst 8571 2146 2146 8575 8583
subst 8571 2146 2146 8573 8584
spec 1430 1854 2483
subst 8568 8570 2146 8585 8586
+ 2134 1432
+ 2134 0
= 8588 8589
refl 8588
law 8591
subst 8590 1432 314 3414 8592
= 8565 7321
= 8564 1426
spec 3 1854 2483
refl 8564
law 8597
subst 8595 8563 1854 8596 8598
refl 8565
law 8600
subst 8594 8564 2134 8599 8601
subst 8566 8588 8567 8593 8602
subst 8566 8567 2146 8587 8603
+ 2140 7333
+ 8564 222
= 8605 8606
+ 2134 8
+ 8608 7333
+ 8564 11
= 8609 8610
all 8611
+ 8608 1416
+ 1854 20
* 314 8614
+ 8615 11
= 8613 8616
all 8617
all 8618
spec 1424 1854 2483
spec 8619 1 8620
spec 8612 57 8621
spec 8607 57 8622
subst 8562 8565 2146 8604 8623
+ 2140 0
= 2144 8625
refl 2144
law 8627
subst 8626 57 7284 7374 8628
= 2144 1410
refl 2140
law 8631
subst 8630 2140 2140 8632 8628
subst 8560 2144 8561 8629 8633
subst 8560 8561 2146 8624 8634
mp 2147 8559 8635
intro 8636
= 2142 0
s 2135
= 8639 0
spec 1411 2135 2483
subst 8640 2139 2140 2483 8641
= 2142 199
refl 2142
law 8644
subst 8643 2137 2135 2483 8645
subst 8638 8639 2140 8642 8646
mp 2143 8637 8647
intro 8648
= 2139 0
+ 2135 7284
= 8651 0
+ 8564 7358
= 8653 0
= 0 2140
subst 8655 2140 2140 8632 8632
+ 2134 7358
= 8657 8589
refl 8657
law 8659
subst 8658 7358 57 7359 8660
= 8653 7410
refl 8653
law 8663
subst 8662 8564 2134 8599 8664
subst 8654 8657 2140 8661 8665
subst 8654 2140 2140 8656 8666
+ 2135 7333
+ 8564 5
= 8668 8669
spec 8612 1 8621
spec 8670 57 8671
subst 8652 8653 2140 8667 8672
+ 2135 0
= 2139 8674
refl 2139
law 8676
subst 8675 57 7284 7374 8677
= 2139 1410
refl 2135
law 8680
subst 8679 2135 2135 8681 8677
subst 8650 2139 8651 8678 8682
subst 8650 8651 2140 8673 8683
mp 2141 8649 8684
intro 8685
= 2137 0
s 2129
= 8688 0
spec 1411 2129 2483
subst 8689 2133 2135 2483 8690
= 2137 199
refl 2137
law 8693
subst 8692 2131 2129 2483 8694
subst 8687 8688 2135 8691 8695
mp 2138 8686 8696
intro 8697
= 2133 0
+ 2129 7284
= 8700 0
+ 1849 1
* 314 8702
+ 8703 1432
= 8704 0
+ 2123 314
= 8706 0
* 314 1853
+ 8708 1
= 8709 0
= 0 2135
subst 8711 2135 2135 8681 8681
= 2135 8589
subst 8713 1 1 3280 8681
= 8709 2
= 8708 1426
refl 8708
law 8717
subst 8716 1853 1854 2483 8718
refl 8709
law 8720
subst 8715 8708 2134 8719 8721
subst 8710 2135 2135 8714 8722
subst 8710 2135 2135 8712 8723
spec 1430 1849 2483
subst 8707 8709 2135 8724 8725
+ 2123 1432
+ 2123 0
= 8727 8728
refl 8727
law 8730
subst 8729 1432 314 3414 8731
= 8704 7321
= 8703 1426
spec 3 1849 2483
refl 8703
law 8736
subst 8734 8702 1849 8735 8737
refl 8704
law 8739
subst 8733 8703 2123 8738 8740
subst 8705 8727 8706 8732 8741
subst 8705 8706 2135 8726 8742
+ 2129 7333
+ 8703 222
= 8744 8745
+ 2123 8
+ 8747 7333
+ 8703 11
= 8748 8749
all 8750
+ 8747 1416
+ 1849 20
* 314 8753
+ 8754 11
= 8752 8755
all 8756
all 8757
spec 1424 1849 2483
spec 8758 1 8759
spec 8751 57 8760
spec 8746 57 8761
subst 8701 8704 2135 8743 8762
+ 2129 0
= 2133 8764
refl 2133
law 8766
subst 8765 57 7284 7374 8767
= 2133 1410
refl 2129
law 8770
subst 8769 2129 2129 8771 8767
subst 8699 2133 8700 8768 8772
subst 8699 8700 2135 8763 8773
mp 2136 8698 8774
intro 8775
= 2131 0
s 2124
= 8778 0
spec 1411 2124 2483
subst 8779 2128 2129 2483 8780
= 2131 199
refl 2131
law 8783
subst 8782 2126 2124 2483 8784
subst 8777 8778 2129 8781 8785
mp 2132 8776 8786
intro 8787
= 2128 0
+ 2124 7284
= 8790 0
+ 8703 7358
= 8792 0
= 0 2129
subst 8794 2129 2129 8771 8771
+ 2123 7358
= 8796 8728
refl 8796
law 8798
subst 8797 7358 57 7359 8799
= 8792 7410
refl 8792
law 8802
subst 8801 8703 2123 8738 8803
subst 8793 8796 2129 8800 8804
subst 8793 2129 2129 8795 8805
+ 2124 7333
+ 8703 5
= 8807 8808
spec 8751 1 8760
spec 8809 57 8810
subst 8791 8792 2129 8806 8811
+ 2124 0
= 2128 8813
refl 2128
law 8815
subst 8814 57 7284 7374 8816
= 2128 1410
refl 2124
law 8819
subst 8818 2124 2124 8820 8816
subst 8789 2128 8790 8817 8821
subst 8789 8790 2129 8812 8822
mp 2130 8788 8823
intro 8824
= 2126 0
s 2118
= 8827 0
spec 1411 2118 2483
subst 8828 2122 2124 2483 8829
= 2126 199
refl 2126
law 8832
subst 8831 2120 2118 2483 8833
subst 8826 8827 2124 8830 8834
mp 2127 8825 8835
intro 8836
= 2122 0
+ 2118 7284
= 8839 0
+ 1843 1
* 314 8841
+ 8842 1432
= 8843 0
+ 2112 314
= 8845 0
* 314 1847
+ 8847 1
= 8848 0
= 0 2124
subst 8850 2124 2124 8820 8820
= 2124 8728
subst 8852 1 1 3280 8820
= 8848 2
= 8847 1426
refl 8847
law 8856
subst 8855 1847 1849 2483 8857
refl 8848
law 8859
subst 8854 8847 2123 8858 8860
subst 8849 2124 2124 8853 8861
subst 8849 2124 2124 8851 8862
spec 1430 1843 2483
subst 8846 8848 2124 8863 8864
+ 2112 1432
+ 2112 0
= 8866 8867
refl 8866
law 8869
subst 8868 1432 314 3414 8870
= 8843 7321
= 8842 1426
spec 3 1843 2483
refl 8842
law 8875
subst 8873 8841 1843 8874 8876
refl 8843
law 8878
subst 8872 8842 2112 8877 8879
subst 8844 8866 8845 8871 8880
subst 8844 8845 2124 8865 8881
+ 2118 7333
+ 8842 222
= 8883 8884
+ 2112 8
+ 8886 7333
+ 8842 11
= 8887 8888
all 8889
+ 8886 1416
+ 1843 20
* 314 8892
+ 8893 11
= 8891 8894
all 8895
all 8896
spec 1424 1843 2483
spec 8897 1 8898
spec 8890 57 8899
spec 8885 57 8900
subst 8840 8843 2124 8882 8901
+ 2118 0
= 2122 8903
refl 2122
law 8905
subst 8904 57 7284 7374 8906
= 2122 1410
refl 2118
law 8909
subst 8908 2118 2118 8910 8906
subst 8838 2122 8839 8907 8911
subst 8838 8839 2124 8902 8912
mp 2125 8837 8913
intro 8914
= 2120 0
s 2113
= 8917 0
spec 1411 2113 2483
subst 8918 2117 2118 2483 8919
= 2120 199
refl 2120
law 8922
subst 8921 2115 2113 2483 8923
subst 8916 8917 2118 8920 8924
mp 2121 8915 8925
intro 8926
= 2117 0
+ 2113 7284
= 8929 0
+ 8842 7358
= 8931 0
= 0 2118
subst 8933 2118 2118 8910 8910
+ 2112 7358
= 8935 8867
refl 8935
law 8937
subst 8936 7358 57 7359 8938
= 8931 7410
refl 8931
law 8941
subst 8940 8842 2112 8877 8942
subst 8932 8935 2118 8939 8943
subst 8932 2118 2118 8934 8944
+ 2113 7333
+ 8842 5
= 8946 8947
spec 8890 1 8899
spec 8948 57 8949
subst 8930 8931 2118 8945 8950
+ 2113 0
= 2117 8952
refl 2117
law 8954
subst 8953 57 7284 7374 8955
= 2117 1410
refl 2113
law 8958
subst 8957 2113 2113 8959 8955
subst 8928 2117 8929 8956 8960
subst 8928 8929 2118 8951 8961
mp 2119 8927 8962
intro 8963
= 2115 0
s 2107
= 8966 0
spec 1411 2107 2483
subst 8967 2111 2113 2483 8968
= 2115 199
refl 2115
law 8971
subst 8970 2109 2107 2483 8972
subst 8965 8966 2113 8969 8973
mp 2116 8964 8974
intro 8975
= 2111 0
+ 2107 7284
= 8978 0
+ 1838 1
* 314 8980
+ 8981 1432
= 8982 0
+ 2101 314
= 8984 0
* 314 1842
+ 8986 1
= 8987 0
= 0 2113
subst 8989 2113 2113 8959 8959
= 2113 8867
subst 8991 1 1 3280 8959
= 8987 2
= 8986 1426
refl 8986
law 8995
subst 8994 1842 1843 2483 8996
refl 8987
law 8998
subst 8993 8986 2112 8997 8999
subst 8988 2113 2113 8992 9000
subst 8988 2113 2113 8990 9001
spec 1430 1838 2483
subst 8985 8987 2113 9002 9003
+ 2101 1432
+ 2101 0
= 9005 9006
refl 9005
law 9008
subst 9007 1432 314 3414 9009
= 8982 7321
= 8981 1426
spec 3 1838 2483
refl 8981
law 9014
subst 9012 8980 1838 9013 9015
refl 8982
law 9017
subst 9011 8981 2101 9016 9018
subst 8983 9005 8984 9010 9019
subst 8983 8984 2113 9004 9020
+ 2107 7333
+ 8981 222
= 9022 9023
+ 2101 8
+ 9025 7333
+ 8981 11
= 9026 9027
all 9028
+ 9025 1416
+ 1838 20
* 314 9031
+ 9032 11
= 9030 9033
all 9034
all 9035
spec 1424 1838 2483
spec 9036 1 9037
spec 9029 57 9038
spec 9024 57 9039
subst 8979 8982 2113 9021 9040
+ 2107 0
= 2111 9042
refl 2111
law 9044
subst 9043 57 7284 7374 9045
= 2111 1410
refl 2107
law 9048
subst 9047 2107 2107 9049 9045
subst 8977 2111 8978 9046 9050
subst 8977 8978 2113 9041 9051
mp 2114 8976 9052
intro 9053
= 2109 0
s 2102
= 9056 0
spec 1411 2102 2483
subst 9057 2106 2107 2483 9058
= 2109 199
refl 2109
law 9061
subst 9060 2104 2102 2483 9062
subst 9055 9056 2107 9059 9063
mp 2110 9054 9064
intro 9065
= 2106 0
+ 2102 7284
= 9068 0
+ 8981 7358
= 9070 0
= 0 2107
subst 9072 2107 2107 9049 9049
+ 2101 7358
= 9074 9006
refl 9074
law 9076
subst 9075 7358 57 7359 9077
= 9070 7410
refl 9070
law 9080
subst 9079 8981 2101 9016 9081
subst 9071 9074 2107 9078 9082
subst 9071 2107 2107 9073 9083
+ 2102 7333
+ 8981 5
= 9085 9086
spec 9029 1 9038
spec 9087 57 9088
subst 9069 9070 2107 9084 9089
+ 2102 0
= 2106 9091
refl 2106
law 9093
subst 9092 57 7284 7374 9094
= 2106 1410
refl 2102
law 9097
subst 9096 2102 2102 9098 9094
subst 9067 2106 9068 9095 9099
subst 9067 9068 2107 9090 9100
mp 2108 9066 9101
intro 9102
= 2104 0
s 2096
= 9105 0
spec 1411 2096 2483
subst 9106 2100 2102 2483 9107
= 2104 199
refl 2104
law 9110
subst 9109 2098 2096 2483 9111
subst 9104 9105 2102 9108 9112
mp 2105 9103 9113
intro 9114
= 2100 0
+ 2096 7284
= 9117 0
+ 1832 1
* 314 9119
+ 9120 1432
= 9121 0
+ 2090 314
= 9123 0
* 314 1836
+ 9125 1
= 9126 0
= 0 2102
subst 9128 2102 2102 9098 9098
= 2102 9006
subst 9130 1 1 3280 9098
= 9126 2
= 9125 1426
refl 9125
law 9134
subst 9133 1836 1838 2483 9135
refl 9126
law 9137
subst 9132 9125 2101 9136 9138
subst 9127 2102 2102 9131 9139
subst 9127 2102 2102 9129 9140
spec 1430 1832 2483
subst 9124 9126 2102 9141 9142
+ 2090 1432
+ 2090 0
= 9144 9145
refl 9144
law 9147
subst 9146 1432 314 3414 9148
= 9121 7321
= 9120 1426
spec 3 1832 2483
refl 9120
law 9153
subst 9151 9119 1832 9152 9154
refl 9121
law 9156
subst 9150 9120 2090 9155 9157
subst 9122 9144 9123 9149 9158
subst 9122 9123 2102 9143 9159
+ 2096 7333
+ 9120 222
= 9161 9162
+ 2090 8
+ 9164 7333
+ 9120 11
= 9165 9166
all 9167
+ 9164 1416
+ 1832 20
* 314 9170
+ 9171 11
= 9169 9172
all 9173
all 9174
spec 1424 1832 2483
spec 9175 1 9176
spec 9168 57 9177
spec 9163 57 9178
subst 9118 9121 2102 9160 9179
+ 2096 0
= 2100 9181
refl 2100
law 9183
subst 9182 57 7284 7374 9184
= 2100 1410
refl 2096
law 9187
subst 9186 2096 2096 9188 9184
subst 9116 2100 9117 9185 9189
subst 9116 9117 2102 9180 9190
mp 2103 9115 9191
intro 9192
= 2098 0
s 2091
= 9195 0
spec 1411 2091 2483
subst 9196 2095 2096 2483 9197
= 2098 199
refl 2098
law 9200
subst 9199 2093 2091 2483 9201
subst 9194 9195 2096 9198 9202
mp 2099 9193 9203
intro 9204
= 2095 0
+ 2091 7284
= 9207 0
+ 9120 7358
= 9209 0
= 0 2096
subst 9211 2096 2096 9188 9188
+ 2090 7358
= 9213 9145
refl 9213
law 9215
subst 9214 7358 57 7359 9216
= 9209 7410
refl 9209
law 9219
subst 9218 9120 2090 9155 9220
subst 9210 9213 2096 9217 9221
subst 9210 2096 2096 9212 9222
+ 2091 7333
+ 9120 5
= 9224 9225
spec 9168 1 9177
spec 9226 57 9227
subst 9208 9209 2096 9223 9228
+ 2091 0
= 2095 9230
refl 2095
law 9232
subst 9231 57 7284 7374 9233
= 2095 1410
refl 2091
law 9236
subst 9235 2091 2091 9237 9233
subst 9206 2095 9207 9234 9238
subst 9206 9207 2096 9229 9239
mp 2097 9205 9240
intro 9241
= 2093 0
s 2085
= 9244 0
spec 1411 2085 2483
subst 9245 2089 2091 2483 9246
= 2093 199
refl 2093
law 9249
subst 9248 2087 2085 2483 9250
subst 9243 9244 2091 9247 9251
mp 2094 9242 9252
intro 9253
= 2089 0
+ 2085 7284
= 9256 0
+ 1827 1
* 314 9258
+ 9259 1432
= 9260 0
+ 2079 314
= 9262 0
* 314 1831
+ 9264 1
= 9265 0
= 0 2091
subst 9267 2091 2091 9237 9237
= 2091 9145
subst 9269 1 1 3280 9237
= 9265 2
= 9264 1426
refl 9264
law 9273
subst 9272 1831 1832 2483 9274
refl 9265
law 9276
subst 9271 9264 2090 9275 9277
subst 9266 2091 2091 9270 9278
subst 9266 2091 2091 9268 9279
spec 1430 1827 2483
subst 9263 9265 2091 9280 9281
+ 2079 1432
+ 2079 0
= 9283 9284
refl 9283
law 9286
subst 9285 1432 314 3414 9287
= 9260 7321
= 9259 1426
spec 3 1827 2483
refl 9259
law 9292
subst 9290 9258 1827 9291 9293
refl 9260
law 9295
subst 9289 9259 2079 9294 9296
subst 9261 9283 9262 9288 9297
subst 9261 9262 2091 9282 9298
+ 2085 7333
+ 9259 222
= 9300 9301
+ 2079 8
+ 9303 7333
+ 9259 11
= 9304 9305
all 9306
+ 9303 1416
+ 1827 20
* 314 9309
+ 9310 11
= 9308 9311
all 9312
all 9313
spec 1424 1827 2483
spec 9314 1 9315
spec 9307 57 9316
spec 9302 57 9317
subst 9257 9260 2091 9299 9318
+ 2085 0
= 2089 9320
refl 2089
law 9322
subst 9321 57 7284 7374 9323
= 2089 1410
refl 2085
law 9326
subst 9325 2085 2085 9327 9323
subst 9255 2089 9256 9324 9328
subst 9255 9256 2091 9319 9329
mp 2092 9254 9330
intro 9331
= 2087 0
s 2080
= 9334 0
spec 1411 2080 2483
subst 9335 2084 2085 2483 9336
= 2087 199
refl 2087
law 9339
subst 9338 2082 2080 2483 9340
subst 9333 9334 2085 9337 9341
mp 2088 9332 9342
intro 9343
= 2084 0
+ 2080 7284
= 9346 0
+ 9259 7358
= 9348 0
= 0 2085
subst 9350 2085 2085 9327 9327
+ 2079 7358
= 9352 9284
refl 9352
law 9354
subst 9353 7358 57 7359 9355
= 9348 7410
refl 9348
law 9358
subst 9357 9259 2079 9294 9359
subst 9349 9352 2085 9356 9360
subst 9349 2085 2085 9351 9361
+ 2080 7333
+ 9259 5
= 9363 9364
spec 9307 1 9316
spec 9365 57 9366
subst 9347 9348 2085 9362 9367
+ 2080 0
= 2084 9369
refl 2084
law 9371
subst 9370 57 7284 7374 9372
= 2084 1410
refl 2080
law 9375
subst 9374 2080 2080 9376 9372
subst 9345 2084 9346 9373 9377
subst 9345 9346 2085 9368 9378
mp 2086 9344 9379
intro 9380
= 2082 0
s 2074
= 9383 0
spec 1411 2074 2483
subst 9384 2078 2080 2483 9385
= 2082 199
refl 2082
law 9388
subst 9387 2076 2074 2483 9389
subst 9382 9383 2080 9386 9390
mp 2083 9381 9391
intro 9392
= 2078 0
+ 2074 7284
= 9395 0
+ 1821 1
* 314 9397
+ 9398 1432
= 9399 0
+ 2068 314
= 9401 0
* 314 1825
+ 9403 1
= 9404 0
= 0 2080
subst 9406 2080 2080 9376 9376
= 2080 9284
subst 9408 1 1 3280 9376
= 9404 2
= 9403 1426
refl 9403
law 9412
subst 9411 1825 1827 2483 9413
refl 9404
law 9415
subst 9410 9403 2079 9414 9416
subst 9405 2080 2080 9409 9417
subst 9405 2080 2080 9407 9418
spec 1430 1821 2483
subst 9402 9404 2080 9419 9420
+ 2068 1432
+ 2068 0
= 9422 9423
refl 9422
law 9425
subst 9424 1432 314 3414 9426
= 9399 7321
= 9398 1426
spec 3 1821 2483
refl 9398
law 9431
subst 9429 9397 1821 9430 9432
refl 9399
law 9434
subst 9428 9398 2068 9433 9435
subst 9400 9422 9401 9427 9436
subst 9400 9401 2080 9421 9437
+ 2074 7333
+ 9398 222
= 9439 9440
+ 2068 8
+ 9442 7333
+ 9398 11
= 9443 9444
all 9445
+ 9442 1416
+ 1821 20
* 314 9448
+ 9449 11
= 9447 9450
all 9451
all 9452
spec 1424 1821 2483
spec 9453 1 9454
spec 9446 57 9455
spec 9441 57 9456
subst 9396 9399 2080 9438 9457
+ 2074 0
= 2078 9459
refl 2078
law 9461
subst 9460 57 7284 7374 9462
= 2078 1410
refl 2074
law 9465
subst 9464 2074 2074 9466 9462
subst 9394 2078 9395 9463 9467
subst 9394 9395 2080 9458 9468
mp 2081 9393 9469
intro 9470
= 2076 0
s 2069
= 9473 0
spec 1411 2069 2483
subst 9474 2073 2074 2483 9475
= 2076 199
refl 2076
law 9478
subst 9477 2071 2069 2483 9479
subst 9472 9473 2074 9476 9480
mp 2077 9471 9481
intro 9482
= 2073 0
+ 2069 7284
= 9485 0
+ 9398 7358
= 9487 0
= 0 2074
subst 9489 2074 2074 9466 9466
+ 2068 7358
= 9491 9423
refl 9491
law 9493
subst 9492 7358 57 7359 9494
= 9487 7410
refl 9487
law 9497
subst 9496 9398 2068 9433 9498
subst 9488 9491 2074 9495 9499
subst 9488 2074 2074 9490 9500
+ 2069 7333
+ 9398 5
= 9502 9503
spec 9446 1 9455
spec 9504 57 9505
subst 9486 9487 2074 9501 9506
+ 2069 0
= 2073 9508
refl 2073
law 9510
subst 9509 57 7284 7374 9511
= 2073 1410
refl 2069
law 9514
subst 9513 2069 2069 9515 9511
subst 9484 2073 9485 9512 9516
subst 9484 9485 2074 9507 9517
mp 2075 9483 9518
intro 9519
= 2071 0
s 2063
= 9522 0
spec 1411 2063 2483
subst 9523 2067 2069 2483 9524
= 2071 199
refl 2071
law 9527
subst 9526 2065 2063 2483 9528
subst 9521 9522 2069 9525 9529
mp 2072 9520 9530
intro 9531
= 2067 0
+ 2063 7284
= 9534 0
+ 1816 1
* 314 9536
+ 9537 1432
= 9538 0
+ 2057 314
= 9540 0
* 314 1820
+ 9542 1
= 9543 0
= 0 2069
subst 9545 2069 2069 9515 9515
= 2069 9423
subst 9547 1 1 3280 9515
= 9543 2
= 9542 1426
refl 9542
law 9551
subst 9550 1820 1821 2483 9552
refl 9543
law 9554
subst 9549 9542 2068 9553 9555
subst 9544 2069 2069 9548 9556
subst 9544 2069 2069 9546 9557
spec 1430 1816 2483
subst 9541 9543 2069 9558 9559
+ 2057 1432
+ 2057 0
= 9561 9562
refl 9561
law 9564
subst 9563 1432 314 3414 9565
= 9538 7321
= 9537 1426
spec 3 1816 2483
refl 9537
law 9570
subst 9568 9536 1816 9569 9571
refl 9538
law 9573
subst 9567 9537 2057 9572 9574
subst 9539 9561 9540 9566 9575
subst 9539 9540 2069 9560 9576
+ 2063 7333
+ 9537 222
= 9578 9579
+ 2057 8
+ 9581 7333
+ 9537 11
= 9582 9583
all 9584
+ 9581 1416
+ 1816 20
* 314 9587
+ 9588 11
= 9586 9589
all 9590
all 9591
spec 1424 1816 2483
spec 9592 1 9593
spec 9585 57 9594
spec 9580 57 9595
subst 9535 9538 2069 9577 9596
+ 2063 0
= 2067 9598
refl 2067
law 9600
subst 9599 57 7284 7374 9601
= 2067 1410
refl 2063
law 9604
subst 9603 2063 2063 9605 9601
subst 9533 2067 9534 9602 9606
subst 9533 9534 2069 9597 9607
mp 2070 9532 9608
intro 9609
= 2065 0
s 2058
= 9612 0
spec 1411 2058 2483
subst 9613 2062 2063 2483 9614
= 2065 199
refl 2065
law 9617
subst 9616 2060 2058 2483 9618
subst 9611 9612 2063 9615 9619
mp 2066 9610 9620
intro 9621
= 2062 0
+ 2058 7284
= 9624 0
+ 9537 7358
= 9626 0
= 0 2063
subst 9628 2063 2063 9605 9605
+ 2057 7358
= 9630 9562
refl 9630
law 9632
subst 9631 7358 57 7359 9633
= 9626 7410
refl 9626
law 9636
subst 9635 9537 2057 9572 9637
subst 9627 9630 2063 9634 9638
subst 9627 2063 2063 9629 9639
+ 2058 7333
+ 9537 5
= 9641 9642
spec 9585 1 9594
spec 9643 57 9644
subst 9625 9626 2063 9640 9645
+ 2058 0
= 2062 9647
refl 2062
law 9649
subst 9648 57 7284 7374 9650
= 2062 1410
refl 2058
law 9653
subst 9652 2058 2058 9654 9650
subst 9623 2062 9624 9651 9655
subst 9623 9624 2063 9646 9656
mp 2064 9622 9657
intro 9658
= 2060 0
s 2052
= 9661 0
spec 1411 2052 2483
subst 9662 2056 2058 2483 9663
= 2060 199
refl 2060
law 9666
subst 9665 2054 2052 2483 9667
subst 9660 9661 2058 9664 9668
mp 2061 9659 9669
intro 9670
= 2056 0
+ 2052 7284
= 9673 0
+ 1810 1
* 314 9675
+ 9676 1432
= 9677 0
+ 2046 314
= 9679 0
* 314 1814
+ 9681 1
= 9682 0
= 0 2058
subst 9684 2058 2058 9654 9654
= 2058 9562
subst 9686 1 1 3280 9654
= 9682 2
= 9681 1426
refl 9681
law 9690
subst 9689 1814 1816 2483 9691
refl 9682
law 9693
subst 9688 9681 2057 9692 9694
subst 9683 2058 2058 9687 9695
subst 9683 2058 2058 9685 9696
spec 1430 1810 2483
subst 9680 9682 2058 9697 9698
+ 2046 1432
+ 2046 0
= 9700 9701
refl 9700
law 9703
subst 9702 1432 314 3414 9704
= 9677 7321
= 9676 1426
spec 3 1810 2483
refl 9676
law 9709
subst 9707 9675 1810 9708 9710
refl 9677
law 9712
subst 9706 9676 2046 9711 9713
subst 9678 9700 9679 9705 9714
subst 9678 9679 2058 9699 9715
+ 2052 7333
+ 9676 222
= 9717 9718
+ 2046 8
+ 9720 7333
+ 9676 11
= 9721 9722
all 9723
+ 9720 1416
+ 1810 20
* 314 9726
+ 9727 11
= 9725 9728
all 9729
all 9730
spec 1424 1810 2483
spec 9731 1 9732
spec 9724 57 9733
spec 9719 57 9734
subst 9674 9677 2058 9716 9735
+ 2052 0
= 2056 9737
refl 2056
law 9739
subst 9738 57 7284 7374 9740
= 2056 1410
refl 2052
law 9743
subst 9742 2052 2052 9744 9740
subst 9672 2056 9673 9741 9745
subst 9672 9673 2058 9736 9746
mp 2059 9671 9747
intro 9748
= 2054 0
s 2047
= 9751 0
spec 1411 2047 2483
subst 9752 2051 2052 2483 9753
= 2054 199
refl 2054
law 9756
subst 9755 2049 2047 2483 9757
subst 9750 9751 2052 9754 9758
mp 2055 9749 9759
intro 9760
= 2051 0
+ 2047 7284
= 9763 0
+ 9676 7358
= 9765 0
= 0 2052
subst 9767 2052 2052 9744 9744
+ 2046 7358
= 9769 9701
refl 9769
law 9771
subst 9770 7358 57 7359 9772
= 9765 7410
refl 9765
law 9775
subst 9774 9676 2046 9711 9776
subst 9766 9769 2052 9773 9777
subst 9766 2052 2052 9768 9778
+ 2047 7333
+ 9676 5
= 9780 9781
spec 9724 1 9733
spec 9782 57 9783
subst 9764 9765 2052 9779 9784
+ 2047 0
= 2051 9786
refl 2051
law 9788
subst 9787 57 7284 7374 9789
= 2051 1410
refl 2047
law 9792
subst 9791 2047 2047 9793 9789
subst 9762 2051 9763 9790 9794
subst 9762 9763 2052 9785 9795
mp 2053 9761 9796
intro 9797
= 2049 0
s 2041
= 9800 0
spec 1411 2041 2483
subst 9801 2045 2047 2483 9802
= 2049 199
refl 2049
law 9805
subst 9804 2043 2041 2483 9806
subst 9799 9800 2047 9803 9807
mp 2050 9798 9808
intro 9809
= 2045 0
+ 2041 7284
= 9812 0
+ 1805 1
* 314 9814
+ 9815 1432
= 9816 0
+ 2035 314
= 9818 0
* 314 1809
+ 9820 1
= 9821 0
= 0 2047
subst 9823 2047 2047 9793 9793
= 2047 9701
subst 9825 1 1 3280 9793
= 9821 2
= 9820 1426
refl 9820
law 9829
subst 9828 1809 1810 2483 9830
refl 9821
law 9832
subst 9827 9820 2046 9831 9833
subst 9822 2047 2047 9826 9834
subst 9822 2047 2047 9824 9835
spec 1430 1805 2483
subst 9819 9821 2047 9836 9837
+ 2035 1432
+ 2035 0
= 9839 9840
refl 9839
law 9842
subst 9841 1432 314 3414 9843
= 9816 7321
= 9815 1426
spec 3 1805 2483
refl 9815
law 9848
subst 9846 9814 1805 9847 9849
refl 9816
law 9851
subst 9845 9815 2035 9850 9852
subst 9817 9839 9818 9844 9853
subst 9817 9818 2047 9838 9854
+ 2041 7333
+ 9815 222
= 9856 9857
+ 2035 8
+ 9859 7333
+ 9815 11
= 9860 9861
all 9862
+ 9859 1416
+ 1805 20
* 314 9865
+ 9866 11
= 9864 9867
all 9868
all 9869
spec 1424 1805 2483
spec 9870 1 9871
spec 9863 57 9872
spec 9858 57 9873
subst 9813 9816 2047 9855 9874
+ 2041 0
= 2045 9876
refl 2045
law 9878
subst 9877 57 7284 7374 9879
= 2045 1410
refl 2041
law 9882
subst 9881 2041 2041 9883 9879
subst 9811 2045 9812 9880 9884
subst 9811 9812 2047 9875 9885
mp 2048 9810 9886
intro 9887
= 2043 0
s 2036
= 9890 0
spec 1411 2036 2483
subst 9891 2040 2041 2483 9892
= 2043 199
refl 2043
law 9895
subst 9894 2038 2036 2483 9896
subst 9889 9890 2041 9893 9897
mp 2044 9888 9898
intro 9899
= 2040 0
+ 2036 7284
= 9902 0
+ 9815 7358
= 9904 0
= 0 2041
subst 9906 2041 2041 9883 9883
+ 2035 7358
= 9908 9840
refl 9908
law 9910
subst 9909 7358 57 7359 9911
= 9904 7410
refl 9904
law 9914
subst 9913 9815 2035 9850 9915
subst 9905 9908 2041 9912 9916
subst 9905 2041 2041 9907 9917
+ 2036 7333
+ 9815 5
= 9919 9920
spec 9863 1 9872
spec 9921 57 9922
subst 9903 9904 2041 9918 9923
+ 2036 0
= 2040 9925
refl 2040
law 9927
subst 9926 57 7284 7374 9928
= 2040 1410
refl 2036
law 9931
subst 9930 2036 2036 9932 9928
subst 9901 2040 9902 9929 9933
subst 9901 9902 2041 9924 9934
mp 2042 9900 9935
intro 9936
= 2038 0
s 2030
= 9939 0
spec 1411 2030 2483
subst 9940 2034 2036 2483 9941
= 2038 199
refl 2038
law 9944
subst 9943 2032 2030 2483 9945
subst 9938 9939 2036 9942 9946
mp 2039 9937 9947
intro 9948
= 2034 0
+ 2030 7284
= 9951 0
+ 1799 1
* 314 9953
+ 9954 1432
= 9955 0
+ 2024 314
= 9957 0
* 314 1803
+ 9959 1
= 9960 0
= 0 2036
subst 9962 2036 2036 9932 9932
= 2036 9840
subst 9964 1 1 3280 9932
= 9960 2
= 9959 1426
refl 9959
law 9968
subst 9967 1803 1805 2483 9969
refl 9960
law 9971
subst 9966 9959 2035 9970 9972
subst 9961 2036 2036 9965 9973
subst 9961 2036 2036 9963 9974
spec 1430 1799 2483
subst 9958 9960 2036 9975 9976
+ 2024 1432
+ 2024 0
= 9978 9979
refl 9978
law 9981
subst 9980 1432 314 3414 9982
= 9955 7321
= 9954 1426
spec 3 1799 2483
refl 9954
law 9987
subst 9985 9953 1799 9986 9988
refl 9955
law 9990
subst 9984 9954 2024 9989 9991
subst 9956 9978 9957 9983 9992
subst 9956 9957 2036 9977 9993
+ 2030 7333
+ 9954 222
= 9995 9996
+ 2024 8
+ 9998 7333
+ 9954 11
= 9999 10000
all 10001
+ 9998 1416
+ 1799 20
* 314 10004
+ 10005 11
= 10003 10006
all 10007
all 10008
spec 1424 1799 2483
spec 10009 1 10010
spec 10002 57 10011
spec 9997 57 10012
subst 9952 9955 2036 9994 10013
+ 2030 0
= 2034 10015
refl 2034
law 10017
subst 10016 57 7284 7374 10018
= 2034 1410
refl 2030
law 10021
subst 10020 2030 2030 10022 10018
subst 9950 2034 9951 10019 10023
subst 9950 9951 2036 10014 10024
mp 2037 9949 10025
intro 10026
= 2032 0
s 2025
= 10029 0
spec 1411 2025 2483
subst 10030 2029 2030 2483 10031
= 2032 199
refl 2032
law 10034
subst 10033 2027 2025 2483 10035
subst 10028 10029 2030 10032 10036
mp 2033 10027 10037
intro 10038
= 2029 0
+ 2025 7284
= 10041 0
+ 9954 7358
= 10043 0
= 0 2030
subst 10045 2030 2030 10022 10022
+ 2024 7358
= 10047 9979
refl 10047
law 10049
subst 10048 7358 57 7359 10050
= 10043 7410
refl 10043
law 10053
subst 10052 9954 2024 9989 10054
subst 10044 10047 2030 10051 10055
subst 10044 2030 2030 10046 10056
+ 2025 7333
+ 9954 5
= 10058 10059
spec 10002 1 10011
spec 10060 57 10061
subst 10042 10043 2030 10057 10062
+ 2025 0
= 2029 10064
refl 2029
law 10066
subst 10065 57 7284 7374 10067
= 2029 1410
refl 2025
law 10070
subst 10069 2025 2025 10071 10067
subst 10040 2029 10041 10068 10072
subst 10040 10041 2030 10063 10073
mp 2031 10039 10074
intro 10075
= 2027 0
s 2019
= 10078 0
spec 1411 2019 2483
subst 10079 2023 2025 2483 10080
= 2027 199
refl 2027
law 10083
subst 10082 2021 2019 2483 10084
subst 10077 10078 2025 10081 10085
mp 2028 10076 10086
intro 10087
= 2023 0
+ 2019 7284
= 10090 0
+ 1794 1
* 314 10092
+ 10093 1432
= 10094 0
+ 2013 314
= 10096 0
* 314 1798
+ 10098 1
= 10099 0
= 0 2025
subst 10101 2025 2025 10071 10071
= 2025 9979
subst 10103 1 1 3280 10071
= 10099 2
= 10098 1426
refl 10098
law 10107
subst 10106 1798 1799 2483 10108
refl 10099
law 10110
subst 10105 10098 2024 10109 10111
subst 10100 2025 2025 10104 10112
subst 10100 2025 2025 10102 10113
spec 1430 1794 2483
subst 10097 10099 2025 10114 10115
+ 2013 1432
+ 2013 0
= 10117 10118
refl 10117
law 10120
subst 10119 1432 314 3414 10121
= 10094 7321
= 10093 1426
spec 3 1794 2483
refl 10093
law 10126
subst 10124 10092 1794 10125 10127
refl 10094
law 10129
subst 10123 10093 2013 10128 10130
subst 10095 10117 10096 10122 10131
subst 10095 10096 2025 10116 10132
+ 2019 7333
+ 10093 222
= 10134 10135
+ 2013 8
+ 10137 7333
+ 10093 11
= 10138 10139
all 10140
+ 10137 1416
+ 1794 20
* 314 10143
+ 10144 11
= 10142 10145
all 10146
all 10147
spec 1424 1794 2483
spec 10148 1 10149
spec 10141 57 10150
spec 10136 57 10151
subst 10091 10094 2025 10133 10152
+ 2019 0
= 2023 10154
refl 2023
law 10156
subst 10155 57 7284 7374 10157
= 2023 1410
refl 2019
law 10160
subst 10159 2019 2019 10161 10157
subst 10089 2023 10090 10158 10162
subst 10089 10090 2025 10153 10163
mp 2026 10088 10164
intro 10165
= 2021 0
s 2014
= 10168 0
spec 1411 2014 2483
subst 10169 2018 2019 2483 10170
= 2021 199
refl 2021
law 10173
subst 10172 2016 2014 2483 10174
subst 10167 10168 2019 10171 10175
mp 2022 10166 10176
intro 10177
= 2018 0
+ 2014 7284
= 10180 0
+ 10093 7358
= 10182 0
= 0 2019
subst 10184 2019 2019 10161 10161
+ 2013 7358
= 10186 10118
refl 10186
law 10188
subst 10187 7358 57 7359 10189
= 10182 7410
refl 10182
law 10192
subst 10191 10093 2013 10128 10193
subst 10183 10186 2019 10190 10194
subst 10183 2019 2019 10185 10195
+ 2014 7333
+ 10093 5
= 10197 10198
spec 10141 1 10150
spec 10199 57 10200
subst 10181 10182 2019 10196 10201
+ 2014 0
= 2018 10203
refl 2018
law 10205
subst 10204 57 7284 7374 10206
= 2018 1410
refl 2014
law 10209
subst 10208 2014 2014 10210 10206
subst 10179 2018 10180 10207 10211
subst 10179 10180 2019 10202 10212
mp 2020 10178 10213
intro 10214
= 2016 0
s 2008
= 10217 0
spec 1411 2008 2483
subst 10218 2012 2014 2483 10219
= 2016 199
refl 2016
law 10222
subst 10221 2010 2008 2483 10223
subst 10216 10217 2014 10220 10224
mp 2017 10215 10225
intro 10226
= 2012 0
+ 2008 7284
= 10229 0
+ 1788 1
* 314 10231
+ 10232 1432
= 10233 0
+ 2002 314
= 10235 0
* 314 1792
+ 10237 1
= 10238 0
= 0 2014
subst 10240 2014 2014 10210 10210
= 2014 10118
subst 10242 1 1 3280 10210
= 10238 2
= 10237 1426
refl 10237
law 10246
subst 10245 1792 1794 2483 10247
refl 10238
law 10249
subst 10244 10237 2013 10248 10250
subst 10239 2014 2014 10243 10251
subst 10239 2014 2014 10241 10252
spec 1430 1788 2483
subst 10236 10238 2014 10253 10254
+ 2002 1432
+ 2002 0
= 10256 10257
refl 10256
law 10259
subst 10258 1432 314 3414 10260
= 10233 7321
= 10232 1426
spec 3 1788 2483
refl 10232
law 10265
subst 10263 10231 1788 10264 10266
refl 10233
law 10268
subst 10262 10232 2002 10267 10269
subst 10234 10256 10235 10261 10270
subst 10234 10235 2014 10255 10271
+ 2008 7333
+ 10232 222
= 10273 10274
+ 2002 8
+ 10276 7333
+ 10232 11
= 10277 10278
all 10279
+ 10276 1416
+ 1788 20
* 314 10282
+ 10283 11
= 10281 10284
all 10285
all 10286
spec 1424 1788 2483
spec 10287 1 10288
spec 10280 57 10289
spec 10275 57 10290
subst 10230 10233 2014 10272 10291
+ 2008 0
= 2012 10293
refl 2012
law 10295
subst 10294 57 7284 7374 10296
= 2012 1410
refl 2008
law 10299
subst 10298 2008 2008 10300 10296
subst 10228 2012 10229 10297 10301
subst 10228 10229 2014 10292 10302
mp 2015 10227 10303
intro 10304
= 2010 0
s 2003
= 10307 0
spec 1411 2003 2483
subst 10308 2007 2008 2483 10309
= 2010 199
refl 2010
law 10312
subst 10311 2005 2003 2483 10313
subst 10306 10307 2008 10310 10314
mp 2011 10305 10315
intro 10316
= 2007 0
+ 2003 7284
= 10319 0
+ 10232 7358
= 10321 0
= 0 2008
subst 10323 2008 2008 10300 10300
+ 2002 7358
= 10325 10257
refl 10325
law 10327
subst 10326 7358 57 7359 10328
= 10321 7410
refl 10321
law 10331
subst 10330 10232 2002 10267 10332
subst 10322 10325 2008 10329 10333
subst 10322 2008 2008 10324 10334
+ 2003 7333
+ 10232 5
= 10336 10337
spec 10280 1 10289
spec 10338 57 10339
subst 10320 10321 2008 10335 10340
+ 2003 0
= 2007 10342
refl 2007
law 10344
subst 10343 57 7284 7374 10345
= 2007 1410
refl 2003
law 10348
subst 10347 2003 2003 10349 10345
subst 10318 2007 10319 10346 10350
subst 10318 10319 2008 10341 10351
mp 2009 10317 10352
intro 10353
= 2005 0
s 1997
= 10356 0
spec 1411 1997 2483
subst 10357 2001 2003 2483 10358
= 2005 199
refl 2005
law 10361
subst 10360 1999 1997 2483 10362
subst 10355 10356 2003 10359 10363
mp 2006 10354 10364
intro 10365
= 2001 0
+ 1997 7284
= 10368 0
+ 1783 1
* 314 10370
+ 10371 1432
= 10372 0
+ 1991 314
= 10374 0
* 314 1787
+ 10376 1
= 10377 0
= 0 2003
subst 10379 2003 2003 10349 10349
= 2003 10257
subst 10381 1 1 3280 10349
= 10377 2
= 10376 1426
refl 10376
law 10385
subst 10384 1787 1788 2483 10386
refl 10377
law 10388
subst 10383 10376 2002 10387 10389
subst 10378 2003 2003 10382 10390
subst 10378 2003 2003 10380 10391
spec 1430 1783 2483
subst 10375 10377 2003 10392 10393
+ 1991 1432
+ 1991 0
= 10395 10396
refl 10395
law 10398
subst 10397 1432 314 3414 10399
= 10372 7321
= 10371 1426
spec 3 1783 2483
refl 10371
law 10404
subst 10402 10370 1783 10403 10405
refl 10372
law 10407
subst 10401 10371 1991 10406 10408
subst 10373 10395 10374 10400 10409
subst 10373 10374 2003 10394 10410
+ 1997 7333
+ 10371 222
= 10412 10413
+ 1991 8
+ 10415 7333
+ 10371 11
= 10416 10417
all 10418
+ 10415 1416
+ 1783 20
* 314 10421
+ 10422 11
= 10420 10423
all 10424
all 10425
spec 1424 1783 2483
spec 10426 1 10427
spec 10419 57 10428
spec 10414 57 10429
subst 10369 10372 2003 10411 10430
+ 1997 0
= 2001 10432
refl 2001
law 10434
subst 10433 57 7284 7374 10435
= 2001 1410
refl 1997
law 10438
subst 10437 1997 1997 10439 10435
subst 10367 2001 10368 10436 10440
subst 10367 10368 2003 10431 10441
mp 2004 10366 10442
intro 10443
= 1999 0
s 1992
= 10446 0
spec 1411 1992 2483
subst 10447 1996 1997 2483 10448
= 1999 199
refl 1999
law 10451
subst 10450 1994 1992 2483 10452
subst 10445 10446 1997 10449 10453
mp 2000 10444 10454
intro 10455
= 1996 0
+ 1992 7284
= 10458 0
+ 10371 7358
= 10460 0
= 0 1997
subst 10462 1997 1997 10439 10439
+ 1991 7358
= 10464 10396
refl 10464
law 10466
subst 10465 7358 57 7359 10467
= 10460 7410
refl 10460
law 10470
subst 10469 10371 1991 10406 10471
subst 10461 10464 1997 10468 10472
subst 10461 1997 1997 10463 10473
+ 1992 7333
+ 10371 5
= 10475 10476
spec 10419 1 10428
spec 10477 57 10478
subst 10459 10460 1997 10474 10479
+ 1992 0
= 1996 10481
refl 1996
law 10483
subst 10482 57 7284 7374 10484
= 1996 1410
refl 1992
law 10487
subst 10486 1992 1992 10488 10484
subst 10457 1996 10458 10485 10489
subst 10457 10458 1997 10480 10490
mp 1998 10456 10491
intro 10492
= 1994 0
s 1986
= 10495 0
spec 1411 1986 2483
subst 10496 1990 1992 2483 10497
= 1994 199
refl 1994
law 10500
subst 10499 1988 1986 2483 10501
subst 10494 10495 1992 10498 10502
mp 1995 10493 10503
intro 10504
= 1990 0
+ 1986 7284
= 10507 0
+ 1777 1
* 314 10509
+ 10510 1432
= 10511 0
+ 1980 314
= 10513 0
* 314 1781
+ 10515 1
= 10516 0
= 0 1992
subst 10518 1992 1992 10488 10488
= 1992 10396
subst 10520 1 1 3280 10488
= 10516 2
= 10515 1426
refl 10515
law 10524
subst 10523 1781 1783 2483 10525
refl 10516
law 10527
subst 10522 10515 1991 10526 10528
subst 10517 1992 1992 10521 10529
subst 10517 1992 1992 10519 10530
spec 1430 1777 2483
subst 10514 10516 1992 10531 10532
+ 1980 1432
+ 1980 0
= 10534 10535
refl 10534
law 10537
subst 10536 1432 314 3414 10538
= 10511 7321
= 10510 1426
spec 3 1777 2483
refl 10510
law 10543
subst 10541 10509 1777 10542 10544
refl 10511
law 10546
subst 10540 10510 1980 10545 10547
subst 10512 10534 10513 10539 10548
subst 10512 10513 1992 10533 10549
+ 1986 7333
+ 10510 222
= 10551 10552
+ 1980 8
+ 10554 7333
+ 10510 11
= 10555 10556
all 10557
+ 10554 1416
+ 1777 20
* 314 10560
+ 10561 11
= 10559 10562
all 10563
all 10564
spec 1424 1777 2483
spec 10565 1 10566
spec 10558 57 10567
spec 10553 57 10568
subst 10508 10511 1992 10550 10569
+ 1986 0
= 1990 10571
refl 1990
law 10573
subst 10572 57 7284 7374 10574
= 1990 1410
refl 1986
law 10577
subst 10576 1986 1986 10578 10574
subst 10506 1990 10507 10575 10579
subst 10506 10507 1992 10570 10580
mp 1993 10505 10581
intro 10582
= 1988 0
s 1981
= 10585 0
spec 1411 1981 2483
subst 10586 1985 1986 2483 10587
= 1988 199
refl 1988
law 10590
subst 10589 1983 1981 2483 10591
subst 10584 10585 1986 10588 10592
mp 1989 10583 10593
intro 10594
= 1985 0
+ 1981 7284
= 10597 0
+ 10510 7358
= 10599 0
= 0 1986
subst 10601 1986 1986 10578 10578
+ 1980 7358
= 10603 10535
refl 10603
law 10605
subst 10604 7358 57 7359 10606
= 10599 7410
refl 10599
law 10609
subst 10608 10510 1980 10545 10610
subst 10600 10603 1986 10607 10611
subst 10600 1986 1986 10602 10612
+ 1981 7333
+ 10510 5
= 10614 10615
spec 10558 1 10567
spec 10616 57 10617
subst 10598 10599 1986 10613 10618
+ 1981 0
= 1985 10620
refl 1985
law 10622
subst 10621 57 7284 7374 10623
= 1985 1410
refl 1981
law 10626
subst 10625 1981 1981 10627 10623
subst 10596 1985 10597 10624 10628
subst 10596 10597 1986 10619 10629
mp 1987 10595 10630
intro 10631
= 1983 0
s 1975
= 10634 0
spec 1411 1975 2483
subst 10635 1979 1981 2483 10636
= 1983 199
refl 1983
law 10639
subst 10638 1977 1975 2483 10640
subst 10633 10634 1981 10637 10641
mp 1984 10632 10642
intro 10643
= 1979 0
+ 1975 7284
= 10646 0
+ 1772 1
* 314 10648
+ 10649 1432
= 10650 0
+ 1969 314
= 10652 0
* 314 1776
+ 10654 1
= 10655 0
= 0 1981
subst 10657 1981 1981 10627 10627
= 1981 10535
subst 10659 1 1 3280 10627
= 10655 2
= 10654 1426
refl 10654
law 10663
subst 10662 1776 1777 2483 10664
refl 10655
law 10666
subst 10661 10654 1980 10665 10667
subst 10656 1981 1981 10660 10668
subst 10656 1981 1981 10658 10669
spec 1430 1772 2483
subst 10653 10655 1981 10670 10671
+ 1969 1432
+ 1969 0
= 10673 10674
refl 10673
law 10676
subst 10675 1432 314 3414 10677
= 10650 7321
= 10649 1426
spec 3 1772 2483
refl 10649
law 10682
subst 10680 10648 1772 10681 10683
refl 10650
law 10685
subst 10679 10649 1969 10684 10686
subst 10651 10673 10652 10678 10687
subst 10651 10652 1981 10672 10688
+ 1975 7333
+ 10649 222
= 10690 10691
+ 1969 8
+ 10693 7333
+ 10649 11
= 10694 10695
all 10696
+ 10693 1416
+ 1772 20
* 314 10699
+ 10700 11
= 10698 10701
all 10702
all 10703
spec 1424 1772 2483
spec 10704 1 10705
spec 10697 57 10706
spec 10692 57 10707
subst 10647 10650 1981 10689 10708
+ 1975 0
= 1979 10710
refl 1979
law 10712
subst 10711 57 7284 7374 10713
= 1979 1410
refl 1975
law 10716
subst 10715 1975 1975 10717 10713
subst 10645 1979 10646 10714 10718
subst 10645 10646 1981 10709 10719
mp 1982 10644 10720
intro 10721
= 1977 0
s 1970
= 10724 0
spec 1411 1970 2483
subst 10725 1974 1975 2483 10726
= 1977 199
refl 1977
law 10729
subst 10728 1972 1970 2483 10730
subst 10723 10724 1975 10727 10731
mp 1978 10722 10732
intro 10733
= 1974 0
+ 1970 7284
= 10736 0
+ 10649 7358
= 10738 0
= 0 1975
subst 10740 1975 1975 10717 10717
+ 1969 7358
= 10742 10674
refl 10742
law 10744
subst 10743 7358 57 7359 10745
= 10738 7410
refl 10738
law 10748
subst 10747 10649 1969 10684 10749
subst 10739 10742 1975 10746 10750
subst 10739 1975 1975 10741 10751
+ 1970 7333
+ 10649 5
= 10753 10754
spec 10697 1 10706
spec 10755 57 10756
subst 10737 10738 1975 10752 10757
+ 1970 0
= 1974 10759
refl 1974
law 10761
subst 10760 57 7284 7374 10762
= 1974 1410
refl 1970
law 10765
subst 10764 1970 1970 10766 10762
subst 10735 1974 10736 10763 10767
subst 10735 10736 1975 10758 10768
mp 1976 10734 10769
intro 10770
= 1972 0
s 1964
= 10773 0
spec 1411 1964 2483
subst 10774 1968 1970 2483 10775
= 1972 199
refl 1972
law 10778
subst 10777 1966 1964 2483 10779
subst 10772 10773 1970 10776 10780
mp 1973 10771 10781
intro 10782
= 1968 0
+ 1964 7284
= 10785 0
+ 1766 1
* 314 10787
+ 10788 1432
= 10789 0
+ 1958 314
= 10791 0
* 314 1770
+ 10793 1
= 10794 0
= 0 1970
subst 10796 1970 1970 10766 10766
= 1970 10674
subst 10798 1 1 3280 10766
= 10794 2
= 10793 1426
refl 10793
law 10802
subst 10801 1770 1772 2483 10803
refl 10794
law 10805
subst 10800 10793 1969 10804 10806
subst 10795 1970 1970 10799 10807
subst 10795 1970 1970 10797 10808
spec 1430 1766 2483
subst 10792 10794 1970 10809 10810
+ 1958 1432
+ 1958 0
= 10812 10813
refl 10812
law 10815
subst 10814 1432 314 3414 10816
= 10789 7321
= 10788 1426
spec 3 1766 2483
refl 10788
law 10821
subst 10819 10787 1766 10820 10822
refl 10789
law 10824
subst 10818 10788 1958 10823 10825
subst 10790 10812 10791 10817 10826
subst 10790 10791 1970 10811 10827
+ 1964 7333
+ 10788 222
= 10829 10830
+ 1958 8
+ 10832 7333
+ 10788 11
= 10833 10834
all 10835
+ 10832 1416
+ 1766 20
* 314 10838
+ 10839 11
= 10837 10840
all 10841
all 10842
spec 1424 1766 2483
spec 10843 1 10844
spec 10836 57 10845
spec 10831 57 10846
subst 10786 10789 1970 10828 10847
+ 1964 0
= 1968 10849
refl 1968
law 10851
subst 10850 57 7284 7374 10852
= 1968 1410
refl 1964
law 10855
subst 10854 1964 1964 10856 10852
subst 10784 1968 10785 10853 10857
subst 10784 10785 1970 10848 10858
mp 1971 10783 10859
intro 10860
= 1966 0
s 1959
= 10863 0
spec 1411 1959 2483
subst 10864 1963 1964 2483 10865
= 1966 199
refl 1966
law 10868
subst 10867 1961 1959 2483 10869
subst 10862 10863 1964 10866 10870
mp 1967 10861 10871
intro 10872
= 1963 0
+ 1959 7284
= 10875 0
+ 10788 7358
= 10877 0
= 0 1964
subst 10879 1964 1964 10856 10856
+ 1958 7358
= 10881 10813
refl 10881
law 10883
subst 10882 7358 57 7359 10884
= 10877 7410
refl 10877
law 10887
subst 10886 10788 1958 10823 10888
subst 10878 10881 1964 10885 10889
subst 10878 1964 1964 10880 10890
+ 1959 7333
+ 10788 5
= 10892 10893
spec 10836 1 10845
spec 10894 57 10895
subst 10876 10877 1964 10891 10896
+ 1959 0
= 1963 10898
refl 1963
law 10900
subst 10899 57 7284 7374 10901
= 1963 1410
refl 1959
law 10904
subst 10903 1959 1959 10905 10901
subst 10874 1963 10875 10902 10906
subst 10874 10875 1964 10897 10907
mp 1965 10873 10908
intro 10909
= 1961 0
s 1953
= 10912 0
spec 1411 1953 2483
subst 10913 1957 1959 2483 10914
= 1961 199
refl 1961
law 10917
subst 10916 1955 1953 2483 10918
subst 10911 10912 1959 10915 10919
mp 1962 10910 10920
intro 10921
= 1957 0
+ 1953 7284
= 10924 0
+ 1761 1
* 314 10926
+ 10927 1432
= 10928 0
+ 1947 314
= 10930 0
* 314 1765
+ 10932 1
= 10933 0
= 0 1959
subst 10935 1959 1959 10905 10905
= 1959 10813
subst 10937 1 1 3280 10905
= 10933 2
= 10932 1426
refl 10932
law 10941
subst 10940 1765 1766 2483 10942
refl 10933
law 10944
subst 10939 10932 1958 10943 10945
subst 10934 1959 1959 10938 10946
subst 10934 1959 1959 10936 10947
spec 1430 1761 2483
subst 10931 10933 1959 10948 10949
+ 1947 1432
+ 1947 0
= 10951 10952
refl 10951
law 10954
subst 10953 1432 314 3414 10955
= 10928 7321
= 10927 1426
spec 3 1761 2483
refl 10927
law 10960
subst 10958 10926 1761 10959 10961
refl 10928
law 10963
subst 10957 10927 1947 10962 10964
subst 10929 10951 10930 10956 10965
subst 10929 10930 1959 10950 10966
+ 1953 7333
+ 10927 222
= 10968 10969
+ 1947 8
+ 10971 7333
+ 10927 11
= 10972 10973
all 10974
+ 10971 1416
+ 1761 20
* 314 10977
+ 10978 11
= 10976 10979
all 10980
all 10981
spec 1424 1761 2483
spec 10982 1 10983
spec 10975 57 10984
spec 10970 57 10985
subst 10925 10928 1959 10967 10986
+ 1953 0
= 1957 10988
refl 1957
law 10990
subst 10989 57 7284 7374 10991
= 1957 1410
refl 1953
law 10994
subst 10993 1953 1953 10995 10991
subst 10923 1957 10924 10992 10996
subst 10923 10924 1959 10987 10997
mp 1960 10922 10998
intro 10999
= 1955 0
s 1948
= 11002 0
spec 1411 1948 2483
subst 11003 1952 1953 2483 11004
= 1955 199
refl 1955
law 11007
subst 11006 1950 1948 2483 11008
subst 11001 11002 1953 11005 11009
mp 1956 11000 11010
intro 11011
= 1952 0
+ 1948 7284
= 11014 0
+ 10927 7358
= 11016 0
= 0 1953
subst 11018 1953 1953 10995 10995
+ 1947 7358
= 11020 10952
refl 11020
law 11022
subst 11021 7358 57 7359 11023
= 11016 7410
refl 11016
law 11026
subst 11025 10927 1947 10962 11027
subst 11017 11020 1953 11024 11028
subst 11017 1953 1953 11019 11029
+ 1948 7333
+ 10927 5
= 11031 11032
spec 10975 1 10984
spec 11033 57 11034
subst 11015 11016 1953 11030 11035
+ 1948 0
= 1952 11037
refl 1952
law 11039
subst 11038 57 7284 7374 11040
= 1952 1410
refl 1948
law 11043
subst 11042 1948 1948 11044 11040
subst 11013 1952 11014 11041 11045
subst 11013 11014 1953 11036 11046
mp 1954 11012 11047
intro 11048
= 1950 0
s 1942
= 11051 0
spec 1411 1942 2483
subst 11052 1946 1948 2483 11053
= 1950 199
refl 1950
law 11056
subst 11055 1944 1942 2483 11057
subst 11050 11051 1948 11054 11058
mp 1951 11049 11059
intro 11060
= 1946 0
+ 1942 7284
= 11063 0
+ 1755 1
* 314 11065
+ 11066 1432
= 11067 0
+ 1936 314
= 11069 0
* 314 1759
+ 11071 1
= 11072 0
= 0 1948
subst 11074 1948 1948 11044 11044
= 1948 10952
subst 11076 1 1 3280 11044
= 11072 2
= 11071 1426
refl 11071
law 11080
subst 11079 1759 1761 2483 11081
refl 11072
law 11083
subst 11078 11071 1947 11082 11084
subst 11073 1948 1948 11077 11085
subst 11073 1948 1948 11075 11086
spec 1430 1755 2483
subst 11070 11072 1948 11087 11088
+ 1936 1432
+ 1936 0
= 11090 11091
refl 11090
law 11093
subst 11092 1432 314 3414 11094
= 11067 7321
= 11066 1426
spec 3 1755 2483
refl 11066
law 11099
subst 11097 11065 1755 11098 11100
refl 11067
law 11102
subst 11096 11066 1936 11101 11103
subst 11068 11090 11069 11095 11104
subst 11068 11069 1948 11089 11105
+ 1942 7333
+ 11066 222
= 11107 11108
+ 1936 8
+ 11110 7333
+ 11066 11
= 11111 11112
all 11113
+ 11110 1416
+ 1755 20
* 314 11116
+ 11117 11
= 11115 11118
all 11119
all 11120
spec 1424 1755 2483
spec 11121 1 11122
spec 11114 57 11123
spec 11109 57 11124
subst 11064 11067 1948 11106 11125
+ 1942 0
= 1946 11127
refl 1946
law 11129
subst 11128 57 7284 7374 11130
= 1946 1410
refl 1942
law 11133
subst 11132 1942 1942 11134 11130
subst 11062 1946 11063 11131 11135
subst 11062 11063 1948 11126 11136
mp 1949 11061 11137
intro 11138
= 1944 0
s 1937
= 11141 0
spec 1411 1937 2483
subst 11142 1941 1942 2483 11143
= 1944 199
refl 1944
law 11146
subst 11145 1939 1937 2483 11147
subst 11140 11141 1942 11144 11148
mp 1945 11139 11149
intro 11150
= 1941 0
+ 1937 7284
= 11153 0
+ 11066 7358
= 11155 0
= 0 1942
subst 11157 1942 1942 11134 11134
+ 1936 7358
= 11159 11091
refl 11159
law 11161
subst 11160 7358 57 7359 11162
= 11155 7410
refl 11155
law 11165
subst 11164 11066 1936 11101 11166
subst 11156 11159 1942 11163 11167
subst 11156 1942 1942 11158 11168
+ 1937 7333
+ 11066 5
= 11170 11171
spec 11114 1 11123
spec 11172 57 11173
subst 11154 11155 1942 11169 11174
+ 1937 0
= 1941 11176
refl 1941
law 11178
subst 11177 57 7284 7374 11179
= 1941 1410
refl 1937
law 11182
subst 11181 1937 1937 11183 11179
subst 11152 1941 11153 11180 11184
subst 11152 11153 1942 11175 11185
mp 1943 11151 11186
intro 11187
= 1939 0
s 1931
= 11190 0
spec 1411 1931 2483
subst 11191 1935 1937 2483 11192
= 1939 199
refl 1939
law 11195
subst 11194 1933 1931 2483 11196
subst 11189 11190 1937 11193 11197
mp 1940 11188 11198
intro 11199
= 1935 0
+ 1931 7284
= 11202 0
+ 1750 1
* 314 11204
+ 11205 1432
= 11206 0
+ 1925 314
= 11208 0
* 314 1754
+ 11210 1
= 11211 0
= 0 1937
subst 11213 1937 1937 11183 11183
= 1937 11091
subst 11215 1 1 3280 11183
= 11211 2
= 11210 1426
refl 11210
law 11219
subst 11218 1754 1755 2483 11220
refl 11211
law 11222
subst 11217 11210 1936 11221 11223
subst 11212 1937 1937 11216 11224
subst 11212 1937 1937 11214 11225
spec 1430 1750 2483
subst 11209 11211 1937 11226 11227
+ 1925 1432
+ 1925 0
= 11229 11230
refl 11229
law 11232
subst 11231 1432 314 3414 11233
= 11206 7321
= 11205 1426
spec 3 1750 2483
refl 11205
law 11238
subst 11236 11204 1750 11237 11239
refl 11206
law 11241
subst 11235 11205 1925 11240 11242
subst 11207 11229 11208 11234 11243
subst 11207 11208 1937 11228 11244
+ 1931 7333
+ 11205 222
= 11246 11247
+ 1925 8
+ 11249 7333
+ 11205 11
= 11250 11251
all 11252
+ 11249 1416
+ 1750 20
* 314 11255
+ 11256 11
= 11254 11257
all 11258
all 11259
spec 1424 1750 2483
spec 11260 1 11261
spec 11253 57 11262
spec 11248 57 11263
subst 11203 11206 1937 11245 11264
+ 1931 0
= 1935 11266
refl 1935
law 11268
subst 11267 57 7284 7374 11269
= 1935 1410
refl 1931
law 11272
subst 11271 1931 1931 11273 11269
subst 11201 1935 11202 11270 11274
subst 11201 11202 1937 11265 11275
mp 1938 11200 11276
intro 11277
= 1933 0
s 1926
= 11280 0
spec 1411 1926 2483
subst 11281 1930 1931 2483 11282
= 1933 199
refl 1933
law 11285
subst 11284 1928 1926 2483 11286
subst 11279 11280 1931 11283 11287
mp 1934 11278 11288
intro 11289
= 1930 0
+ 1926 7284
= 11292 0
+ 11205 7358
= 11294 0
= 0 1931
subst 11296 1931 1931 11273 11273
+ 1925 7358
= 11298 11230
refl 11298
law 11300
subst 11299 7358 57 7359 11301
= 11294 7410
refl 11294
law 11304
subst 11303 11205 1925 11240 11305
subst 11295 11298 1931 11302 11306
subst 11295 1931 1931 11297 11307
+ 1926 7333
+ 11205 5
= 11309 11310
spec 11253 1 11262
spec 11311 57 11312
subst 11293 11294 1931 11308 11313
+ 1926 0
= 1930 11315
refl 1930
law 11317
subst 11316 57 7284 7374 11318
= 1930 1410
refl 1926
law 11321
subst 11320 1926 1926 11322 11318
subst 11291 1930 11292 11319 11323
subst 11291 11292 1931 11314 11324
mp 1932 11290 11325
intro 11326
= 1928 0
s 1920
= 11329 0
spec 1411 1920 2483
subst 11330 1924 1926 2483 11331
= 1928 199
refl 1928
law 11334
subst 11333 1922 1920 2483 11335
subst 11328 11329 1926 11332 11336
mp 1929 11327 11337
intro 11338
= 1924 0
+ 1920 7284
= 11341 0
+ 1744 1
* 314 11343
+ 11344 1432
= 11345 0
+ 1914 314
= 11347 0
* 314 1748
+ 11349 1
= 11350 0
= 0 1926
subst 11352 1926 1926 11322 11322
= 1926 11230
subst 11354 1 1 3280 11322
= 11350 2
= 11349 1426
refl 11349
law 11358
subst 11357 1748 1750 2483 11359
refl 11350
law 11361
subst 11356 11349 1925 11360 11362
subst 11351 1926 1926 11355 11363
subst 11351 1926 1926 11353 11364
spec 1430 1744 2483
subst 11348 11350 1926 11365 11366
+ 1914 1432
+ 1914 0
= 11368 11369
refl 11368
law 11371
subst 11370 1432 314 3414 11372
= 11345 7321
= 11344 1426
spec 3 1744 2483
refl 11344
law 11377
subst 11375 11343 1744 11376 11378
refl 11345
law 11380
subst 11374 11344 1914 11379 11381
subst 11346 11368 11347 11373 11382
subst 11346 11347 1926 11367 11383
+ 1920 7333
+ 11344 222
= 11385 11386
+ 1914 8
+ 11388 7333
+ 11344 11
= 11389 11390
all 11391
+ 11388 1416
+ 1744 20
* 314 11394
+ 11395 11
= 11393 11396
all 11397
all 11398
spec 1424 1744 2483
spec 11399 1 11400
spec 11392 57 11401
spec 11387 57 11402
subst 11342 11345 1926 11384 11403
+ 1920 0
= 1924 11405
refl 1924
law 11407
subst 11406 57 7284 7374 11408
= 1924 1410
refl 1920
law 11411
subst 11410 1920 1920 11412 11408
subst 11340 1924 11341 11409 11413
subst 11340 11341 1926 11404 11414
mp 1927 11339 11415
intro 11416
= 1922 0
s 1915
= 11419 0
spec 1411 1915 2483
subst 11420 1919 1920 2483 11421
= 1922 199
refl 1922
law 11424
subst 11423 1917 1915 2483 11425
subst 11418 11419 1920 11422 11426
mp 1923 11417 11427
intro 11428
= 1919 0
+ 1915 7284
= 11431 0
+ 11344 7358
= 11433 0
= 0 1920
subst 11435 1920 1920 11412 11412
+ 1914 7358
= 11437 11369
refl 11437
law 11439
subst 11438 7358 57 7359 11440
= 11433 7410
refl 11433
law 11443
subst 11442 11344 1914 11379 11444
subst 11434 11437 1920 11441 11445
subst 11434 1920 1920 11436 11446
+ 1915 7333
+ 11344 5
= 11448 11449
spec 11392 1 11401
spec 11450 57 11451
subst 11432 11433 1920 11447 11452
+ 1915 0
= 1919 11454
refl 1919
law 11456
subst 11455 57 7284 7374 11457
= 1919 1410
refl 1915
law 11460
subst 11459 1915 1915 11461 11457
subst 11430 1919 11431 11458 11462
subst 11430 11431 1920 11453 11463
mp 1921 11429 11464
intro 11465
= 1917 0
s 1909
= 11468 0
spec 1411 1909 2483
subst 11469 1913 1915 2483 11470
= 1917 199
refl 1917
law 11473
subst 11472 1911 1909 2483 11474
subst 11467 11468 1915 11471 11475
mp 1918 11466 11476
intro 11477
= 1913 0
+ 1909 7284
= 11480 0
+ 1582 1
* 314 11482
+ 11483 1432
= 11484 0
+ 1585 314
= 11486 0
* 314 1743
+ 11488 1
= 11489 0
= 0 1915
subst 11491 1915 1915 11461 11461
= 1915 11369
subst 11493 1 1 3280 11461
= 11489 2
= 11488 1426
refl 11488
law 11497
subst 11496 1743 1744 2483 11498
refl 11489
law 11500
subst 11495 11488 1914 11499 11501
subst 11490 1915 1915 11494 11502
subst 11490 1915 1915 11492 11503
spec 1430 1582 2483
subst 11487 11489 1915 11504 11505
+ 1585 1432
= 11507 6956
refl 11507
law 11509
subst 11508 1432 314 3414 11510
= 11484 7321
= 11483 1426
spec 3 1582 2483
refl 11483
law 11515
subst 11513 11482 1582 11514 11516
refl 11484
law 11518
subst 11512 11483 1585 11517 11519
subst 11485 11507 11486 11511 11520
subst 11485 11486 1915 11506 11521
+ 1909 7333
+ 11483 222
= 11523 11524
+ 1585 8
+ 11526 7333
+ 11483 11
= 11527 11528
all 11529
+ 11526 1416
+ 1582 20
* 314 11532
+ 11533 11
= 11531 11534
all 11535
all 11536
spec 1424 1582 2483
spec 11537 1 11538
spec 11530 57 11539
spec 11525 57 11540
subst 11481 11484 1915 11522 11541
+ 1909 0
= 1913 11543
refl 1913
law 11545
subst 11544 57 7284 7374 11546
= 1913 1410
refl 1909
law 11549
subst 11548 1909 1909 11550 11546
subst 11479 1913 11480 11547 11551
subst 11479 11480 1915 11542 11552
mp 1916 11478 11553
intro 11554
= 1911 0
s 1586
= 11557 0
spec 1411 1586 2483
subst 11558 1908 1909 2483 11559
= 1911 199
refl 1911
law 11562
subst 11561 1906 1586 2483 11563
subst 11556 11557 1909 11560 11564
mp 1912 11555 11565
intro 11566
= 1908 0
+ 1586 7284
= 11569 0
+ 11483 7358
= 11571 0
= 0 1909
subst 11573 1909 1909 11550 11550
+ 1585 7358
= 11575 6956
refl 11575
law 11577
subst 11576 7358 57 7359 11578
= 11571 7410
refl 11571
law 11581
subst 11580 11483 1585 11517 11582
subst 11572 11575 1909 11579 11583
subst 11572 1909 1909 11574 11584
+ 1586 7333
+ 11483 5
= 11586 11587
spec 11530 1 11539
spec 11588 57 11589
subst 11570 11571 1909 11585 11590
+ 1586 0
= 1908 11592
refl 1908
law 11594
subst 11593 57 7284 7374 11595
= 1908 1410
subst 11597 1586 1586 6972 11595
subst 11568 1908 11569 11596 11598
subst 11568 11569 1909 11591 11599
mp 1910 11567 11600
intro 11601
= 1906 0
s 1491
= 11604 0
spec 1411 1491 2483
subst 11605 1584 1586 2483 11606
= 1906 199
refl 1906
law 11609
subst 11608 1904 1491 2483 11610
subst 11603 11604 1586 11607 11611
mp 1907 11602 11612
intro 11613
= 1904 0
s 1486
= 11616 0
spec 1411 1486 2483
subst 11617 1490 1491 2483 11618
= 1904 199
refl 1904
law 11621
subst 11620 1902 1486 2483 11622
subst 11615 11616 1491 11619 11623
mp 1905 11614 11624
intro 11625
= 1902 0
s 1896
= 11628 0
spec 1411 1896 2483
subst 11629 1900 1486 2483 11630
= 1902 199
refl 1902
law 11633
subst 11632 1898 1896 2483 11634
subst 11627 11628 1486 11631 11635
mp 1903 11626 11636
intro 11637
= 1900 0
+ 1896 7284
= 11640 0
+ 1475 1
* 314 11642
+ 11643 1432
= 11644 0
+ 1482 314
= 11646 0
* 314 1479
+ 11648 1
= 11649 0
= 0 1486
refl 1486
law 11652
subst 11651 1486 1486 11653 11653
+ 1485 0
= 1486 11655
subst 11656 1 1 3280 11653
= 11649 2
= 11648 1426
refl 11648
law 11660
subst 11659 1479 1480 2483 11661
refl 11649
law 11663
subst 11658 11648 1485 11662 11664
subst 11650 1486 1486 11657 11665
subst 11650 1486 1486 11654 11666
spec 1430 1475 2483
subst 11647 11649 1486 11667 11668
+ 1482 1432
+ 1482 0
= 11670 11671
refl 11670
law 11673
subst 11672 1432 314 3414 11674
= 11644 7321
= 11643 1426
spec 3 1475 2483
refl 11643
law 11679
subst 11677 11642 1475 11678 11680
refl 11644
law 11682
subst 11676 11643 1482 11681 11683
subst 11645 11670 11646 11675 11684
subst 11645 11646 1486 11669 11685
+ 1896 7333
+ 11643 222
= 11687 11688
+ 1482 8
+ 11690 7333
+ 11643 11
= 11691 11692
all 11693
+ 11690 1416
+ 1475 20
* 314 11696
+ 11697 11
= 11695 11698
all 11699
all 11700
spec 1424 1475 2483
spec 11701 1 11702
spec 11694 57 11703
spec 11689 57 11704
subst 11641 11644 1486 11686 11705
+ 1896 0
= 1900 11707
refl 1900
law 11709
subst 11708 57 7284 7374 11710
= 1900 1410
refl 1896
law 11713
subst 11712 1896 1896 11714 11710
subst 11639 1900 11640 11711 11715
subst 11639 11640 1486 11706 11716
mp 1901 11638 11717
intro 11718
= 1898 0
s 1483
= 11721 0
spec 1411 1483 2483
subst 11722 1895 1896 2483 11723
= 1898 199
refl 1898
law 11726
subst 11725 1893 1483 2483 11727
subst 11720 11721 1896 11724 11728
mp 1899 11719 11729
intro 11730
= 1895 0
+ 1483 7284
= 11733 0
+ 11643 7358
= 11735 0
= 0 1896
subst 11737 1896 1896 11714 11714
+ 1482 7358
= 11739 11671
refl 11739
law 11741
subst 11740 7358 57 7359 11742
= 11735 7410
refl 11735
law 11745
subst 11744 11643 1482 11681 11746
subst 11736 11739 1896 11743 11747
subst 11736 1896 1896 11738 11748
+ 1483 7333
+ 11643 5
= 11750 11751
spec 11694 1 11703
spec 11752 57 11753
subst 11734 11735 1896 11749 11754
+ 1483 0
= 1895 11756
refl 1895
law 11758
subst 11757 57 7284 7374 11759
= 1895 1410
refl 1483
law 11762
subst 11761 1483 1483 11763 11759
subst 11732 1895 11733 11760 11764
subst 11732 11733 1896 11755 11765
mp 1897 11731 11766
intro 11767
= 1893 0
s 1887
= 11770 0
spec 1411 1887 2483
subst 11771 1891 1483 2483 11772
= 1893 199
refl 1893
law 11775
subst 11774 1889 1887 2483 11776
subst 11769 11770 1483 11773 11777
mp 1894 11768 11778
intro 11779
= 1891 0
+ 1887 7284
= 11782 0
+ 1731 1
* 314 11784
+ 11785 1432
= 11786 0
+ 1881 314
= 11788 0
* 314 1735
+ 11790 1
= 11791 0
= 0 1483
subst 11793 1483 1483 11763 11763
= 1483 11671
subst 11795 1 1 3280 11763
= 11791 2
= 11790 1426
refl 11790
law 11799
subst 11798 1735 1475 2483 11800
refl 11791
law 11802
subst 11797 11790 1482 11801 11803
subst 11792 1483 1483 11796 11804
subst 11792 1483 1483 11794 11805
spec 1430 1731 2483
subst 11789 11791 1483 11806 11807
+ 1881 1432
+ 1881 0
= 11809 11810
refl 11809
law 11812
subst 11811 1432 314 3414 11813
= 11786 7321
= 11785 1426
spec 3 1731 2483
refl 11785
law 11818
subst 11816 11784 1731 11817 11819
refl 11786
law 11821
subst 11815 11785 1881 11820 11822
subst 11787 11809 11788 11814 11823
subst 11787 11788 1483 11808 11824
+ 1887 7333
+ 11785 222
= 11826 11827
+ 1881 8
+ 11829 7333
+ 11785 11
= 11830 11831
all 11832
+ 11829 1416
+ 1731 20
* 314 11835
+ 11836 11
= 11834 11837
all 11838
all 11839
spec 1424 1731 2483
spec 11840 1 11841
spec 11833 57 11842
spec 11828 57 11843
subst 11783 11786 1483 11825 11844
+ 1887 0
= 1891 11846
refl 1891
law 11848
subst 11847 57 7284 7374 11849
= 1891 1410
refl 1887
law 11852
subst 11851 1887 1887 11853 11849
subst 11781 1891 11782 11850 11854
subst 11781 11782 1483 11845 11855
mp 1892 11780 11856
intro 11857
= 1889 0
s 1882
= 11860 0
spec 1411 1882 2483
subst 11861 1886 1887 2483 11862
= 1889 199
refl 1889
law 11865
subst 11864 1884 1882 2483 11866
subst 11859 11860 1887 11863 11867
mp 1890 11858 11868
intro 11869
= 1886 0
+ 1882 7284
= 11872 0
+ 11785 7358
= 11874 0
= 0 1887
subst 11876 1887 1887 11853 11853
+ 1881 7358
= 11878 11810
refl 11878
law 11880
subst 11879 7358 57 7359 11881
= 11874 7410
refl 11874
law 11884
subst 11883 11785 1881 11820 11885
subst 11875 11878 1887 11882 11886
subst 11875 1887 1887 11877 11887
+ 1882 7333
+ 11785 5
= 11889 11890
spec 11833 1 11842
spec 11891 57 11892
subst 11873 11874 1887 11888 11893
+ 1882 0
= 1886 11895
refl 1886
law 11897
subst 11896 57 7284 7374 11898
= 1886 1410
refl 1882
law 11901
subst 11900 1882 1882 11902 11898
subst 11871 1886 11872 11899 11903
subst 11871 11872 1887 11894 11904
mp 1888 11870 11905
intro 11906
= 1884 0
s 1876
= 11909 0
spec 1411 1876 2483
subst 11910 1880 1882 2483 11911
= 1884 199
refl 1884
law 11914
subst 11913 1878 1876 2483 11915
subst 11908 11909 1882 11912 11916
mp 1885 11907 11917
intro 11918
= 1880 0
+ 1876 7284
= 11921 0
+ 1472 1
* 314 11923
+ 11924 1432
= 11925 0
+ 1870 314
= 11927 0
* 314 1730
+ 11929 1
= 11930 0
= 0 1882
subst 11932 1882 1882 11902 11902
= 1882 11810
subst 11934 1 1 3280 11902
= 11930 2
= 11929 1426
refl 11929
law 11938
subst 11937 1730 1731 2483 11939
refl 11930
law 11941
subst 11936 11929 1881 11940 11942
subst 11931 1882 1882 11935 11943
subst 11931 1882 1882 11933 11944
spec 1430 1472 2483
subst 11928 11930 1882 11945 11946
+ 1870 1432
+ 1870 0
= 11948 11949
refl 11948
law 11951
subst 11950 1432 314 3414 11952
= 11925 7321
= 11924 1426
spec 3 1472 2483
refl 11924
law 11957
subst 11955 11923 1472 11956 11958
refl 11925
law 11960
subst 11954 11924 1870 11959 11961
subst 11926 11948 11927 11953 11962
subst 11926 11927 1882 11947 11963
+ 1876 7333
+ 11924 222
= 11965 11966
+ 1870 8
+ 11968 7333
+ 11924 11
= 11969 11970
all 11971
+ 11968 1416
+ 1472 20
* 314 11974
+ 11975 11
= 11973 11976
all 11977
all 11978
spec 1424 1472 2483
spec 11979 1 11980
spec 11972 57 11981
spec 11967 57 11982
subst 11922 11925 1882 11964 11983
+ 1876 0
= 1880 11985
refl 1880
law 11987
subst 11986 57 7284 7374 11988
= 1880 1410
refl 1876
law 11991
subst 11990 1876 1876 11992 11988
subst 11920 1880 11921 11989 11993
subst 11920 11921 1882 11984 11994
mp 1883 11919 11995
intro 11996
= 1878 0
s 1871
= 11999 0
spec 1411 1871 2483
subst 12000 1875 1876 2483 12001
= 1878 199
refl 1878
law 12004
subst 12003 1873 1871 2483 12005
subst 11998 11999 1876 12002 12006
mp 1879 11997 12007
intro 12008
= 1875 0
+ 1871 7284
= 12011 0
+ 11924 7358
= 12013 0
= 0 1876
subst 12015 1876 1876 11992 11992
+ 1870 7358
= 12017 11949
refl 12017
law 12019
subst 12018 7358 57 7359 12020
= 12013 7410
refl 12013
law 12023
subst 12022 11924 1870 11959 12024
subst 12014 12017 1876 12021 12025
subst 12014 1876 1876 12016 12026
+ 1871 7333
+ 11924 5
= 12028 12029
spec 11972 1 11981
spec 12030 57 12031
subst 12012 12013 1876 12027 12032
+ 1871 0
= 1875 12034
refl 1875
law 12036
subst 12035 57 7284 7374 12037
= 1875 1410
refl 1871
law 12040
subst 12039 1871 1871 12041 12037
subst 12010 1875 12011 12038 12042
subst 12010 12011 1876 12033 12043
mp 1877 12009 12044
intro 12045
= 1873 0
s 1865
= 12048 0
spec 1411 1865 2483
subst 12049 1869 1871 2483 12050
= 1873 199
refl 1873
law 12053
subst 12052 1867 1865 2483 12054
subst 12047 12048 1871 12051 12055
mp 1874 12046 12056
intro 12057
= 1869 0
+ 1865 7284
= 12060 0
+ 1722 1
* 314 12062
+ 12063 1432
= 12064 0
+ 1859 314
= 12066 0
* 314 1726
+ 12068 1
= 12069 0
= 0 1871
subst 12071 1871 1871 12041 12041
= 1871 11949
subst 12073 1 1 3280 12041
= 12069 2
= 12068 1426
refl 12068
law 12077
subst 12076 1726 1472 2483 12078
refl 12069
law 12080
subst 12075 12068 1870 12079 12081
subst 12070 1871 1871 12074 12082
subst 12070 1871 1871 12072 12083
spec 1430 1722 2483
subst 12067 12069 1871 12084 12085
+ 1859 1432
+ 1859 0
= 12087 12088
refl 12087
law 12090
subst 12089 1432 314 3414 12091
= 12064 7321
= 12063 1426
spec 3 1722 2483
refl 12063
law 12096
subst 12094 12062 1722 12095 12097
refl 12064
law 12099
subst 12093 12063 1859 12098 12100
subst 12065 12087 12066 12092 12101
subst 12065 12066 1871 12086 12102
+ 1865 7333
+ 12063 222
= 12104 12105
+ 1859 8
+ 12107 7333
+ 12063 11
= 12108 12109
all 12110
+ 12107 1416
+ 1722 20
* 314 12113
+ 12114 11
= 12112 12115
all 12116
all 12117
spec 1424 1722 2483
spec 12118 1 12119
spec 12111 57 12120
spec 12106 57 12121
subst 12061 12064 1871 12103 12122
+ 1865 0
= 1869 12124
refl 1869
law 12126
subst 12125 57 7284 7374 12127
= 1869 1410
refl 1865
law 12130
subst 12129 1865 1865 12131 12127
subst 12059 1869 12060 12128 12132
subst 12059 12060 1871 12123 12133
mp 1872 12058 12134
intro 12135
= 1867 0
s 1860
= 12138 0
spec 1411 1860 2483
subst 12139 1864 1865 2483 12140
= 1867 199
refl 1867
law 12143
subst 12142 1862 1860 2483 12144
subst 12137 12138 1865 12141 12145
mp 1868 12136 12146
intro 12147
= 1864 0
+ 1860 7284
= 12150 0
+ 12063 7358
= 12152 0
= 0 1865
subst 12154 1865 1865 12131 12131
+ 1859 7358
= 12156 12088
refl 12156
law 12158
subst 12157 7358 57 7359 12159
= 12152 7410
refl 12152
law 12162
subst 12161 12063 1859 12098 12163
subst 12153 12156 1865 12160 12164
subst 12153 1865 1865 12155 12165
+ 1860 7333
+ 12063 5
= 12167 12168
spec 12111 1 12120
spec 12169 57 12170
subst 12151 12152 1865 12166 12171
+ 1860 0
= 1864 12173
refl 1864
law 12175
subst 12174 57 7284 7374 12176
= 1864 1410
refl 1860
law 12179
subst 12178 1860 1860 12180 12176
subst 12149 1864 12150 12177 12181
subst 12149 12150 1865 12172 12182
mp 1866 12148 12183
intro 12184
= 1862 0
s 1854
= 12187 0
spec 1411 1854 2483
subst 12188 1858 1860 2483 12189
= 1862 199
refl 1862
law 12192
subst 12191 1856 1854 2483 12193
subst 12186 12187 1860 12190 12194
mp 1863 12185 12195
intro 12196
= 1858 0
+ 1854 7284
= 12199 0
+ 1717 1
* 314 12201
+ 12202 1432
= 12203 0
+ 1848 314
= 12205 0
* 314 1721
+ 12207 1
= 12208 0
= 0 1860
subst 12210 1860 1860 12180 12180
= 1860 12088
subst 12212 1 1 3280 12180
= 12208 2
= 12207 1426
refl 12207
law 12216
subst 12215 1721 1722 2483 12217
refl 12208
law 12219
subst 12214 12207 1859 12218 12220
subst 12209 1860 1860 12213 12221
subst 12209 1860 1860 12211 12222
spec 1430 1717 2483
subst 12206 12208 1860 12223 12224
+ 1848 1432
+ 1848 0
= 12226 12227
refl 12226
law 12229
subst 12228 1432 314 3414 12230
= 12203 7321
= 12202 1426
spec 3 1717 2483
refl 12202
law 12235
subst 12233 12201 1717 12234 12236
refl 12203
law 12238
subst 12232 12202 1848 12237 12239
subst 12204 12226 12205 12231 12240
subst 12204 12205 1860 12225 12241
+ 1854 7333
+ 12202 222
= 12243 12244
+ 1848 8
+ 12246 7333
+ 12202 11
= 12247 12248
all 12249
+ 12246 1416
+ 1717 20
* 314 12252
+ 12253 11
= 12251 12254
all 12255
all 12256
spec 1424 1717 2483
spec 12257 1 12258
spec 12250 57 12259
spec 12245 57 12260
subst 12200 12203 1860 12242 12261
+ 1854 0
= 1858 12263
refl 1858
law 12265
subst 12264 57 7284 7374 12266
= 1858 1410
refl 1854
law 12269
subst 12268 1854 1854 12270 12266
subst 12198 1858 12199 12267 12271
subst 12198 12199 1860 12262 12272
mp 1861 12197 12273
intro 12274
= 1856 0
s 1849
= 12277 0
spec 1411 1849 2483
subst 12278 1853 1854 2483 12279
= 1856 199
refl 1856
law 12282
subst 12281 1851 1849 2483 12283
subst 12276 12277 1854 12280 12284
mp 1857 12275 12285
intro 12286
= 1853 0
+ 1849 7284
= 12289 0
+ 12202 7358
= 12291 0
= 0 1854
subst 12293 1854 1854 12270 12270
+ 1848 7358
= 12295 12227
refl 12295
law 12297
subst 12296 7358 57 7359 12298
= 12291 7410
refl 12291
law 12301
subst 12300 12202 1848 12237 12302
subst 12292 12295 1854 12299 12303
subst 12292 1854 1854 12294 12304
+ 1849 7333
+ 12202 5
= 12306 12307
spec 12250 1 12259
spec 12308 57 12309
subst 12290 12291 1854 12305 12310
+ 1849 0
= 1853 12312
refl 1853
law 12314
subst 12313 57 7284 7374 12315
= 1853 1410
refl 1849
law 12318
subst 12317 1849 1849 12319 12315
subst 12288 1853 12289 12316 12320
subst 12288 12289 1854 12311 12321
mp 1855 12287 12322
intro 12323
= 1851 0
s 1843
= 12326 0
spec 1411 1843 2483
subst 12327 1847 1849 2483 12328
= 1851 199
refl 1851
law 12331
subst 12330 1845 1843 2483 12332
subst 12325 12326 1849 12329 12333
mp 1852 12324 12334
intro 12335
= 1847 0
+ 1843 7284
= 12338 0
+ 1711 1
* 314 12340
+ 12341 1432
= 12342 0
+ 1837 314
= 12344 0
* 314 1715
+ 12346 1
= 12347 0
= 0 1849
subst 12349 1849 1849 12319 12319
= 1849 12227
subst 12351 1 1 3280 12319
= 12347 2
= 12346 1426
refl 12346
law 12355
subst 12354 1715 1717 2483 12356
refl 12347
law 12358
subst 12353 12346 1848 12357 12359
subst 12348 1849 1849 12352 12360
subst 12348 1849 1849 12350 12361
spec 1430 1711 2483
subst 12345 12347 1849 12362 12363
+ 1837 1432
+ 1837 0
= 12365 12366
refl 12365
law 12368
subst 12367 1432 314 3414 12369
= 12342 7321
= 12341 1426
spec 3 1711 2483
refl 12341
law 12374
subst 12372 12340 1711 12373 12375
refl 12342
law 12377
subst 12371 12341 1837 12376 12378
subst 12343 12365 12344 12370 12379
subst 12343 12344 1849 12364 12380
+ 1843 7333
+ 12341 222
= 12382 12383
+ 1837 8
+ 12385 7333
+ 12341 11
= 12386 12387
all 12388
+ 12385 1416
+ 1711 20
* 314 12391
+ 12392 11
= 12390 12393
all 12394
all 12395
spec 1424 1711 2483
spec 12396 1 12397
spec 12389 57 12398
spec 12384 57 12399
subst 12339 12342 1849 12381 12400
+ 1843 0
= 1847 12402
refl 1847
law 12404
subst 12403 57 7284 7374 12405
= 1847 1410
refl 1843
law 12408
subst 12407 1843 1843 12409 12405
subst 12337 1847 12338 12406 12410
subst 12337 12338 1849 12401 12411
mp 1850 12336 12412
intro 12413
= 1845 0
s 1838
= 12416 0
spec 1411 1838 2483
subst 12417 1842 1843 2483 12418
= 1845 199
refl 1845
law 12421
subst 12420 1840 1838 2483 12422
subst 12415 12416 1843 12419 12423
mp 1846 12414 12424
intro 12425
= 1842 0
+ 1838 7284
= 12428 0
+ 12341 7358
= 12430 0
= 0 1843
subst 12432 1843 1843 12409 12409
+ 1837 7358
= 12434 12366
refl 12434
law 12436
subst 12435 7358 57 7359 12437
= 12430 7410
refl 12430
law 12440
subst 12439 12341 1837 12376 12441
subst 12431 12434 1843 12438 12442
subst 12431 1843 1843 12433 12443
+ 1838 7333
+ 12341 5
= 12445 12446
spec 12389 1 12398
spec 12447 57 12448
subst 12429 12430 1843 12444 12449
+ 1838 0
= 1842 12451
refl 1842
law 12453
subst 12452 57 7284 7374 12454
= 1842 1410
refl 1838
law 12457
subst 12456 1838 1838 12458 12454
subst 12427 1842 12428 12455 12459
subst 12427 12428 1843 12450 12460
mp 1844 12426 12461
intro 12462
= 1840 0
s 1832
= 12465 0
spec 1411 1832 2483
subst 12466 1836 1838 2483 12467
= 1840 199
refl 1840
law 12470
subst 12469 1834 1832 2483 12471
subst 12464 12465 1838 12468 12472
mp 1841 12463 12473
intro 12474
= 1836 0
+ 1832 7284
= 12477 0
+ 1706 1
* 314 12479
+ 12480 1432
= 12481 0
+ 1826 314
= 12483 0
* 314 1710
+ 12485 1
= 12486 0
= 0 1838
subst 12488 1838 1838 12458 12458
= 1838 12366
subst 12490 1 1 3280 12458
= 12486 2
= 12485 1426
refl 12485
law 12494
subst 12493 1710 1711 2483 12495
refl 12486
law 12497
subst 12492 12485 1837 12496 12498
subst 12487 1838 1838 12491 12499
subst 12487 1838 1838 12489 12500
spec 1430 1706 2483
subst 12484 12486 1838 12501 12502
+ 1826 1432
+ 1826 0
= 12504 12505
refl 12504
law 12507
subst 12506 1432 314 3414 12508
= 12481 7321
= 12480 1426
spec 3 1706 2483
refl 12480
law 12513
subst 12511 12479 1706 12512 12514
refl 12481
law 12516
subst 12510 12480 1826 12515 12517
subst 12482 12504 12483 12509 12518
subst 12482 12483 1838 12503 12519
+ 1832 7333
+ 12480 222
= 12521 12522
+ 1826 8
+ 12524 7333
+ 12480 11
= 12525 12526
all 12527
+ 12524 1416
+ 1706 20
* 314 12530
+ 12531 11
= 12529 12532
all 12533
all 12534
spec 1424 1706 2483
spec 12535 1 12536
spec 12528 57 12537
spec 12523 57 12538
subst 12478 12481 1838 12520 12539
+ 1832 0
= 1836 12541
refl 1836
law 12543
subst 12542 57 7284 7374 12544
= 1836 1410
refl 1832
law 12547
subst 12546 1832 1832 12548 12544
subst 12476 1836 12477 12545 12549
subst 12476 12477 1838 12540 12550
mp 1839 12475 12551
intro 12552
= 1834 0
s 1827
= 12555 0
spec 1411 1827 2483
subst 12556 1831 1832 2483 12557
= 1834 199
refl 1834
law 12560
subst 12559 1829 1827 2483 12561
subst 12554 12555 1832 12558 12562
mp 1835 12553 12563
intro 12564
= 1831 0
+ 1827 7284
= 12567 0
+ 12480 7358
= 12569 0
= 0 1832
subst 12571 1832 1832 12548 12548
+ 1826 7358
= 12573 12505
refl 12573
law 12575
subst 12574 7358 57 7359 12576
= 12569 7410
refl 12569
law 12579
subst 12578 12480 1826 12515 12580
subst 12570 12573 1832 12577 12581
subst 12570 1832 1832 12572 12582
+ 1827 7333
+ 12480 5
= 12584 12585
spec 12528 1 12537
spec 12586 57 12587
subst 12568 12569 1832 12583 12588
+ 1827 0
= 1831 12590
refl 1831
law 12592
subst 12591 57 7284 7374 12593
= 1831 1410
refl 1827
law 12596
subst 12595 1827 1827 12597 12593
subst 12566 1831 12567 12594 12598
subst 12566 12567 1832 12589 12599
mp 1833 12565 12600
intro 12601
= 1829 0
s 1821
= 12604 0
spec 1411 1821 2483
subst 12605 1825 1827 2483 12606
= 1829 199
refl 1829
law 12609
subst 12608 1823 1821 2483 12610
subst 12603 12604 1827 12607 12611
mp 1830 12602 12612
intro 12613
= 1825 0
+ 1821 7284
= 12616 0
+ 1700 1
* 314 12618
+ 12619 1432
= 12620 0
+ 1815 314
= 12622 0
* 314 1704
+ 12624 1
= 12625 0
= 0 1827
subst 12627 1827 1827 12597 12597
= 1827 12505
subst 12629 1 1 3280 12597
= 12625 2
= 12624 1426
refl 12624
law 12633
subst 12632 1704 1706 2483 12634
refl 12625
law 12636
subst 12631 12624 1826 12635 12637
subst 12626 1827 1827 12630 12638
subst 12626 1827 1827 12628 12639
spec 1430 1700 2483
subst 12623 12625 1827 12640 12641
+ 1815 1432
+ 1815 0
= 12643 12644
refl 12643
law 12646
subst 12645 1432 314 3414 12647
= 12620 7321
= 12619 1426
spec 3 1700 2483
refl 12619
law 12652
subst 12650 12618 1700 12651 12653
refl 12620
law 12655
subst 12649 12619 1815 12654 12656
subst 12621 12643 12622 12648 12657
subst 12621 12622 1827 12642 12658
+ 1821 7333
+ 12619 222
= 12660 12661
+ 1815 8
+ 12663 7333
+ 12619 11
= 12664 12665
all 12666
+ 12663 1416
+ 1700 20
* 314 12669
+ 12670 11
= 12668 12671
all 12672
all 12673
spec 1424 1700 2483
spec 12674 1 12675
spec 12667 57 12676
spec 12662 57 12677
subst 12617 12620 1827 12659 12678
+ 1821 0
= 1825 12680
refl 1825
law 12682
subst 12681 57 7284 7374 12683
= 1825 1410
refl 1821
law 12686
subst 12685 1821 1821 12687 12683
subst 12615 1825 12616 12684 12688
subst 12615 12616 1827 12679 12689
mp 1828 12614 12690
intro 12691
= 1823 0
s 1816
= 12694 0
spec 1411 1816 2483
subst 12695 1820 1821 2483 12696
= 1823 199
refl 1823
law 12699
subst 12698 1818 1816 2483 12700
subst 12693 12694 1821 12697 12701
mp 1824 12692 12702
intro 12703
= 1820 0
+ 1816 7284
= 12706 0
+ 12619 7358
= 12708 0
= 0 1821
subst 12710 1821 1821 12687 12687
+ 1815 7358
= 12712 12644
refl 12712
law 12714
subst 12713 7358 57 7359 12715
= 12708 7410
refl 12708
law 12718
subst 12717 12619 1815 12654 12719
subst 12709 12712 1821 12716 12720
subst 12709 1821 1821 12711 12721
+ 1816 7333
+ 12619 5
= 12723 12724
spec 12667 1 12676
spec 12725 57 12726
subst 12707 12708 1821 12722 12727
+ 1816 0
= 1820 12729
refl 1820
law 12731
subst 12730 57 7284 7374 12732
= 1820 1410
refl 1816
law 12735
subst 12734 1816 1816 12736 12732
subst 12705 1820 12706 12733 12737
subst 12705 12706 1821 12728 12738
mp 1822 12704 12739
intro 12740
= 1818 0
s 1810
= 12743 0
spec 1411 1810 2483
subst 12744 1814 1816 2483 12745
= 1818 199
refl 1818
law 12748
subst 12747 1812 1810 2483 12749
subst 12742 12743 1816 12746 12750
mp 1819 12741 12751
intro 12752
= 1814 0
+ 1810 7284
= 12755 0
+ 1695 1
* 314 12757
+ 12758 1432
= 12759 0
+ 1804 314
= 12761 0
* 314 1699
+ 12763 1
= 12764 0
= 0 1816
subst 12766 1816 1816 12736 12736
= 1816 12644
subst 12768 1 1 3280 12736
= 12764 2
= 12763 1426
refl 12763
law 12772
subst 12771 1699 1700 2483 12773
refl 12764
law 12775
subst 12770 12763 1815 12774 12776
subst 12765 1816 1816 12769 12777
subst 12765 1816 1816 12767 12778
spec 1430 1695 2483
subst 12762 12764 1816 12779 12780
+ 1804 1432
+ 1804 0
= 12782 12783
refl 12782
law 12785
subst 12784 1432 314 3414 12786
= 12759 7321
= 12758 1426
spec 3 1695 2483
refl 12758
law 12791
subst 12789 12757 1695 12790 12792
refl 12759
law 12794
subst 12788 12758 1804 12793 12795
subst 12760 12782 12761 12787 12796
subst 12760 12761 1816 12781 12797
+ 1810 7333
+ 12758 222
= 12799 12800
+ 1804 8
+ 12802 7333
+ 12758 11
= 12803 12804
all 12805
+ 12802 1416
+ 1695 20
* 314 12808
+ 12809 11
= 12807 12810
all 12811
all 12812
spec 1424 1695 2483
spec 12813 1 12814
spec 12806 57 12815
spec 12801 57 12816
subst 12756 12759 1816 12798 12817
+ 1810 0
= 1814 12819
refl 1814
law 12821
subst 12820 57 7284 7374 12822
= 1814 1410
refl 1810
law 12825
subst 12824 1810 1810 12826 12822
subst 12754 1814 12755 12823 12827
subst 12754 12755 1816 12818 12828
mp 1817 12753 12829
intro 12830
= 1812 0
s 1805
= 12833 0
spec 1411 1805 2483
subst 12834 1809 1810 2483 12835
= 1812 199
refl 1812
law 12838
subst 12837 1807 1805 2483 12839
subst 12832 12833 1810 12836 12840
mp 1813 12831 12841
intro 12842
= 1809 0
+ 1805 7284
= 12845 0
+ 12758 7358
= 12847 0
= 0 1810
subst 12849 1810 1810 12826 12826
+ 1804 7358
= 12851 12783
refl 12851
law 12853
subst 12852 7358 57 7359 12854
= 12847 7410
refl 12847
law 12857
subst 12856 12758 1804 12793 12858
subst 12848 12851 1810 12855 12859
subst 12848 1810 1810 12850 12860
+ 1805 7333
+ 12758 5
= 12862 12863
spec 12806 1 12815
spec 12864 57 12865
subst 12846 12847 1810 12861 12866
+ 1805 0
= 1809 12868
refl 1809
law 12870
subst 12869 57 7284 7374 12871
= 1809 1410
refl 1805
law 12874
subst 12873 1805 1805 12875 12871
subst 12844 1809 12845 12872 12876
subst 12844 12845 1810 12867 12877
mp 1811 12843 12878
intro 12879
= 1807 0
s 1799
= 12882 0
spec 1411 1799 2483
subst 12883 1803 1805 2483 12884
= 1807 199
refl 1807
law 12887
subst 12886 1801 1799 2483 12888
subst 12881 12882 1805 12885 12889
mp 1808 12880 12890
intro 12891
= 1803 0
+ 1799 7284
= 12894 0
+ 1689 1
* 314 12896
+ 12897 1432
= 12898 0
+ 1793 314
= 12900 0
* 314 1693
+ 12902 1
= 12903 0
= 0 1805
subst 12905 1805 1805 12875 12875
= 1805 12783
subst 12907 1 1 3280 12875
= 12903 2
= 12902 1426
refl 12902
law 12911
subst 12910 1693 1695 2483 12912
refl 12903
law 12914
subst 12909 12902 1804 12913 12915
subst 12904 1805 1805 12908 12916
subst 12904 1805 1805 12906 12917
spec 1430 1689 2483
subst 12901 12903 1805 12918 12919
+ 1793 1432
+ 1793 0
= 12921 12922
refl 12921
law 12924
subst 12923 1432 314 3414 12925
= 12898 7321
= 12897 1426
spec 3 1689 2483
refl 12897
law 12930
subst 12928 12896 1689 12929 12931
refl 12898
law 12933
subst 12927 12897 1793 12932 12934
subst 12899 12921 12900 12926 12935
subst 12899 12900 1805 12920 12936
+ 1799 7333
+ 12897 222
= 12938 12939
+ 1793 8
+ 12941 7333
+ 12897 11
= 12942 12943
all 12944
+ 12941 1416
+ 1689 20
* 314 12947
+ 12948 11
= 12946 12949
all 12950
all 12951
spec 1424 1689 2483
spec 12952 1 12953
spec 12945 57 12954
spec 12940 57 12955
subst 12895 12898 1805 12937 12956
+ 1799 0
= 1803 12958
refl 1803
law 12960
subst 12959 57 7284 7374 12961
= 1803 1410
refl 1799
law 12964
subst 12963 1799 1799 12965 12961
subst 12893 1803 12894 12962 12966
subst 12893 12894 1805 12957 12967
mp 1806 12892 12968
intro 12969
= 1801 0
s 1794
= 12972 0
spec 1411 1794 2483
subst 12973 1798 1799 2483 12974
= 1801 199
refl 1801
law 12977
subst 12976 1796 1794 2483 12978
subst 12971 12972 1799 12975 12979
mp 1802 12970 12980
intro 12981
= 1798 0
+ 1794 7284
= 12984 0
+ 12897 7358
= 12986 0
= 0 1799
subst 12988 1799 1799 12965 12965
+ 1793 7358
= 12990 12922
refl 12990
law 12992
subst 12991 7358 57 7359 12993
= 12986 7410
refl 12986
law 12996
subst 12995 12897 1793 12932 12997
subst 12987 12990 1799 12994 12998
subst 12987 1799 1799 12989 12999
+ 1794 7333
+ 12897 5
= 13001 13002
spec 12945 1 12954
spec 13003 57 13004
subst 12985 12986 1799 13000 13005
+ 1794 0
= 1798 13007
refl 1798
law 13009
subst 13008 57 7284 7374 13010
= 1798 1410
refl 1794
law 13013
subst 13012 1794 1794 13014 13010
subst 12983 1798 12984 13011 13015
subst 12983 12984 1799 13006 13016
mp 1800 12982 13017
intro 13018
= 1796 0
s 1788
= 13021 0
spec 1411 1788 2483
subst 13022 1792 1794 2483 13023
= 1796 199
refl 1796
law 13026
subst 13025 1790 1788 2483 13027
subst 13020 13021 1794 13024 13028
mp 1797 13019 13029
intro 13030
= 1792 0
+ 1788 7284
= 13033 0
+ 1684 1
* 314 13035
+ 13036 1432
= 13037 0
+ 1782 314
= 13039 0
* 314 1688
+ 13041 1
= 13042 0
= 0 1794
subst 13044 1794 1794 13014 13014
= 1794 12922
subst 13046 1 1 3280 13014
= 13042 2
= 13041 1426
refl 13041
law 13050
subst 13049 1688 1689 2483 13051
refl 13042
law 13053
subst 13048 13041 1793 13052 13054
subst 13043 1794 1794 13047 13055
subst 13043 1794 1794 13045 13056
spec 1430 1684 2483
subst 13040 13042 1794 13057 13058
+ 1782 1432
+ 1782 0
= 13060 13061
refl 13060
law 13063
subst 13062 1432 314 3414 13064
= 13037 7321
= 13036 1426
spec 3 1684 2483
refl 13036
law 13069
subst 13067 13035 1684 13068 13070
refl 13037
law 13072
subst 13066 13036 1782 13071 13073
subst 13038 13060 13039 13065 13074
subst 13038 13039 1794 13059 13075
+ 1788 7333
+ 13036 222
= 13077 13078
+ 1782 8
+ 13080 7333
+ 13036 11
= 13081 13082
all 13083
+ 13080 1416
+ 1684 20
* 314 13086
+ 13087 11
= 13085 13088
all 13089
all 13090
spec 1424 1684 2483
spec 13091 1 13092
spec 13084 57 13093
spec 13079 57 13094
subst 13034 13037 1794 13076 13095
+ 1788 0
= 1792 13097
refl 1792
law 13099
subst 13098 57 7284 7374 13100
= 1792 1410
refl 1788
law 13103
subst 13102 1788 1788 13104 13100
subst 13032 1792 13033 13101 13105
subst 13032 13033 1794 13096 13106
mp 1795 13031 13107
intro 13108
= 1790 0
s 1783
= 13111 0
spec 1411 1783 2483
subst 13112 1787 1788 2483 13113
= 1790 199
refl 1790
law 13116
subst 13115 1785 1783 2483 13117
subst 13110 13111 1788 13114 13118
mp 1791 13109 13119
intro 13120
= 1787 0
+ 1783 7284
= 13123 0
+ 13036 7358
= 13125 0
= 0 1788
subst 13127 1788 1788 13104 13104
+ 1782 7358
= 13129 13061
refl 13129
law 13131
subst 13130 7358 57 7359 13132
= 13125 7410
refl 13125
law 13135
subst 13134 13036 1782 13071 13136
subst 13126 13129 1788 13133 13137
subst 13126 1788 1788 13128 13138
+ 1783 7333
+ 13036 5
= 13140 13141
spec 13084 1 13093
spec 13142 57 13143
subst 13124 13125 1788 13139 13144
+ 1783 0
= 1787 13146
refl 1787
law 13148
subst 13147 57 7284 7374 13149
= 1787 1410
refl 1783
law 13152
subst 13151 1783 1783 13153 13149
subst 13122 1787 13123 13150 13154
subst 13122 13123 1788 13145 13155
mp 1789 13121 13156
intro 13157
= 1785 0
s 1777
= 13160 0
spec 1411 1777 2483
subst 13161 1781 1783 2483 13162
= 1785 199
refl 1785
law 13165
subst 13164 1779 1777 2483 13166
subst 13159 13160 1783 13163 13167
mp 1786 13158 13168
intro 13169
= 1781 0
+ 1777 7284
= 13172 0
+ 1678 1
* 314 13174
+ 13175 1432
= 13176 0
+ 1771 314
= 13178 0
* 314 1682
+ 13180 1
= 13181 0
= 0 1783
subst 13183 1783 1783 13153 13153
= 1783 13061
subst 13185 1 1 3280 13153
= 13181 2
= 13180 1426
refl 13180
law 13189
subst 13188 1682 1684 2483 13190
refl 13181
law 13192
subst 13187 13180 1782 13191 13193
subst 13182 1783 1783 13186 13194
subst 13182 1783 1783 13184 13195
spec 1430 1678 2483
subst 13179 13181 1783 13196 13197
+ 1771 1432
+ 1771 0
= 13199 13200
refl 13199
law 13202
subst 13201 1432 314 3414 13203
= 13176 7321
= 13175 1426
spec 3 1678 2483
refl 13175
law 13208
subst 13206 13174 1678 13207 13209
refl 13176
law 13211
subst 13205 13175 1771 13210 13212
subst 13177 13199 13178 13204 13213
subst 13177 13178 1783 13198 13214
+ 1777 7333
+ 13175 222
= 13216 13217
+ 1771 8
+ 13219 7333
+ 13175 11
= 13220 13221
all 13222
+ 13219 1416
+ 1678 20
* 314 13225
+ 13226 11
= 13224 13227
all 13228
all 13229
spec 1424 1678 2483
spec 13230 1 13231
spec 13223 57 13232
spec 13218 57 13233
subst 13173 13176 1783 13215 13234
+ 1777 0
= 1781 13236
refl 1781
law 13238
subst 13237 57 7284 7374 13239
= 1781 1410
refl 1777
law 13242
subst 13241 1777 1777 13243 13239
subst 13171 1781 13172 13240 13244
subst 13171 13172 1783 13235 13245
mp 1784 13170 13246
intro 13247
= 1779 0
s 1772
= 13250 0
spec 1411 1772 2483
subst 13251 1776 1777 2483 13252
= 1779 199
refl 1779
law 13255
subst 13254 1774 1772 2483 13256
subst 13249 13250 1777 13253 13257
mp 1780 13248 13258
intro 13259
= 1776 0
+ 1772 7284
= 13262 0
+ 13175 7358
= 13264 0
= 0 1777
subst 13266 1777 1777 13243 13243
+ 1771 7358
= 13268 13200
refl 13268
law 13270
subst 13269 7358 57 7359 13271
= 13264 7410
refl 13264
law 13274
subst 13273 13175 1771 13210 13275
subst 13265 13268 1777 13272 13276
subst 13265 1777 1777 13267 13277
+ 1772 7333
+ 13175 5
= 13279 13280
spec 13223 1 13232
spec 13281 57 13282
subst 13263 13264 1777 13278 13283
+ 1772 0
= 1776 13285
refl 1776
law 13287
subst 13286 57 7284 7374 13288
= 1776 1410
refl 1772
law 13291
subst 13290 1772 1772 13292 13288
subst 13261 1776 13262 13289 13293
subst 13261 13262 1777 13284 13294
mp 1778 13260 13295
intro 13296
= 1774 0
s 1766
= 13299 0
spec 1411 1766 2483
subst 13300 1770 1772 2483 13301
= 1774 199
refl 1774
law 13304
subst 13303 1768 1766 2483 13305
subst 13298 13299 1772 13302 13306
mp 1775 13297 13307
intro 13308
= 1770 0
+ 1766 7284
= 13311 0
+ 1673 1
* 314 13313
+ 13314 1432
= 13315 0
+ 1760 314
= 13317 0
* 314 1677
+ 13319 1
= 13320 0
= 0 1772
subst 13322 1772 1772 13292 13292
= 1772 13200
subst 13324 1 1 3280 13292
= 13320 2
= 13319 1426
refl 13319
law 13328
subst 13327 1677 1678 2483 13329
refl 13320
law 13331
subst 13326 13319 1771 13330 13332
subst 13321 1772 1772 13325 13333
subst 13321 1772 1772 13323 13334
spec 1430 1673 2483
subst 13318 13320 1772 13335 13336
+ 1760 1432
+ 1760 0
= 13338 13339
refl 13338
law 13341
subst 13340 1432 314 3414 13342
= 13315 7321
= 13314 1426
spec 3 1673 2483
refl 13314
law 13347
subst 13345 13313 1673 13346 13348
refl 13315
law 13350
subst 13344 13314 1760 13349 13351
subst 13316 13338 13317 13343 13352
subst 13316 13317 1772 13337 13353
+ 1766 7333
+ 13314 222
= 13355 13356
+ 1760 8
+ 13358 7333
+ 13314 11
= 13359 13360
all 13361
+ 13358 1416
+ 1673 20
* 314 13364
+ 13365 11
= 13363 13366
all 13367
all 13368
spec 1424 1673 2483
spec 13369 1 13370
spec 13362 57 13371
spec 13357 57 13372
subst 13312 13315 1772 13354 13373
+ 1766 0
= 1770 13375
refl 1770
law 13377
subst 13376 57 7284 7374 13378
= 1770 1410
refl 1766
law 13381
subst 13380 1766 1766 13382 13378
subst 13310 1770 13311 13379 13383
subst 13310 13311 1772 13374 13384
mp 1773 13309 13385
intro 13386
= 1768 0
s 1761
= 13389 0
spec 1411 1761 2483
subst 13390 1765 1766 2483 13391
= 1768 199
refl 1768
law 13394
subst 13393 1763 1761 2483 13395
subst 13388 13389 1766 13392 13396
mp 1769 13387 13397
intro 13398
= 1765 0
+ 1761 7284
= 13401 0
+ 13314 7358
= 13403 0
= 0 1766
subst 13405 1766 1766 13382 13382
+ 1760 7358
= 13407 13339
refl 13407
law 13409
subst 13408 7358 57 7359 13410
= 13403 7410
refl 13403
law 13413
subst 13412 13314 1760 13349 13414
subst 13404 13407 1766 13411 13415
subst 13404 1766 1766 13406 13416
+ 1761 7333
+ 13314 5
= 13418 13419
spec 13362 1 13371
spec 13420 57 13421
subst 13402 13403 1766 13417 13422
+ 1761 0
= 1765 13424
refl 1765
law 13426
subst 13425 57 7284 7374 13427
= 1765 1410
refl 1761
law 13430
subst 13429 1761 1761 13431 13427
subst 13400 1765 13401 13428 13432
subst 13400 13401 1766 13423 13433
mp 1767 13399 13434
intro 13435
= 1763 0
s 1755
= 13438 0
spec 1411 1755 2483
subst 13439 1759 1761 2483 13440
= 1763 199
refl 1763
law 13443
subst 13442 1757 1755 2483 13444
subst 13437 13438 1761 13441 13445
mp 1764 13436 13446
intro 13447
= 1759 0
+ 1755 7284
= 13450 0
+ 1667 1
* 314 13452
+ 13453 1432
= 13454 0
+ 1749 314
= 13456 0
* 314 1671
+ 13458 1
= 13459 0
= 0 1761
subst 13461 1761 1761 13431 13431
= 1761 13339
subst 13463 1 1 3280 13431
= 13459 2
= 13458 1426
refl 13458
law 13467
subst 13466 1671 1673 2483 13468
refl 13459
law 13470
subst 13465 13458 1760 13469 13471
subst 13460 1761 1761 13464 13472
subst 13460 1761 1761 13462 13473
spec 1430 1667 2483
subst 13457 13459 1761 13474 13475
+ 1749 1432
+ 1749 0
= 13477 13478
refl 13477
law 13480
subst 13479 1432 314 3414 13481
= 13454 7321
= 13453 1426
spec 3 1667 2483
refl 13453
law 13486
subst 13484 13452 1667 13485 13487
refl 13454
law 13489
subst 13483 13453 1749 13488 13490
subst 13455 13477 13456 13482 13491
subst 13455 13456 1761 13476 13492
+ 1755 7333
+ 13453 222
= 13494 13495
+ 1749 8
+ 13497 7333
+ 13453 11
= 13498 13499
all 13500
+ 13497 1416
+ 1667 20
* 314 13503
+ 13504 11
= 13502 13505
all 13506
all 13507
spec 1424 1667 2483
spec 13508 1 13509
spec 13501 57 13510
spec 13496 57 13511
subst 13451 13454 1761 13493 13512
+ 1755 0
= 1759 13514
refl 1759
law 13516
subst 13515 57 7284 7374 13517
= 1759 1410
refl 1755
law 13520
subst 13519 1755 1755 13521 13517
subst 13449 1759 13450 13518 13522
subst 13449 13450 1761 13513 13523
mp 1762 13448 13524
intro 13525
= 1757 0
s 1750
= 13528 0
spec 1411 1750 2483
subst 13529 1754 1755 2483 13530
= 1757 199
refl 1757
law 13533
subst 13532 1752 1750 2483 13534
subst 13527 13528 1755 13531 13535
mp 1758 13526 13536
intro 13537
= 1754 0
+ 1750 7284
= 13540 0
+ 13453 7358
= 13542 0
= 0 1755
subst 13544 1755 1755 13521 13521
+ 1749 7358
= 13546 13478
refl 13546
law 13548
subst 13547 7358 57 7359 13549
= 13542 7410
refl 13542
law 13552
subst 13551 13453 1749 13488 13553
subst 13543 13546 1755 13550 13554
subst 13543 1755 1755 13545 13555
+ 1750 7333
+ 13453 5
= 13557 13558
spec 13501 1 13510
spec 13559 57 13560
subst 13541 13542 1755 13556 13561
+ 1750 0
= 1754 13563
refl 1754
law 13565
subst 13564 57 7284 7374 13566
= 1754 1410
refl 1750
law 13569
subst 13568 1750 1750 13570 13566
subst 13539 1754 13540 13567 13571
subst 13539 13540 1755 13562 13572
mp 1756 13538 13573
intro 13574
= 1752 0
s 1744
= 13577 0
spec 1411 1744 2483
subst 13578 1748 1750 2483 13579
= 1752 199
refl 1752
law 13582
subst 13581 1746 1744 2483 13583
subst 13576 13577 1750 13580 13584
mp 1753 13575 13585
intro 13586
= 1748 0
+ 1744 7284
= 13589 0
+ 1578 1
* 314 13591
+ 13592 1432
= 13593 0
+ 1581 314
= 13595 0
* 314 1666
+ 13597 1
= 13598 0
= 0 1750
subst 13600 1750 1750 13570 13570
= 1750 13478
subst 13602 1 1 3280 13570
= 13598 2
= 13597 1426
refl 13597
law 13606
subst 13605 1666 1667 2483 13607
refl 13598
law 13609
subst 13604 13597 1749 13608 13610
subst 13599 1750 1750 13603 13611
subst 13599 1750 1750 13601 13612
spec 1430 1578 2483
subst 13596 13598 1750 13613 13614
+ 1581 1432
= 13616 7016
refl 13616
law 13618
subst 13617 1432 314 3414 13619
= 13593 7321
= 13592 1426
spec 3 1578 2483
refl 13592
law 13624
subst 13622 13591 1578 13623 13625
refl 13593
law 13627
subst 13621 13592 1581 13626 13628
subst 13594 13616 13595 13620 13629
subst 13594 13595 1750 13615 13630
+ 1744 7333
+ 13592 222
= 13632 13633
+ 1581 8
+ 13635 7333
+ 13592 11
= 13636 13637
all 13638
+ 13635 1416
+ 1578 20
* 314 13641
+ 13642 11
= 13640 13643
all 13644
all 13645
spec 1424 1578 2483
spec 13646 1 13647
spec 13639 57 13648
spec 13634 57 13649
subst 13590 13593 1750 13631 13650
+ 1744 0
= 1748 13652
refl 1748
law 13654
subst 13653 57 7284 7374 13655
= 1748 1410
refl 1744
law 13658
subst 13657 1744 1744 13659 13655
subst 13588 1748 13589 13656 13660
subst 13588 13589 1750 13651 13661
mp 1751 13587 13662
intro 13663
= 1746 0
s 1582
= 13666 0
spec 1411 1582 2483
subst 13667 1743 1744 2483 13668
= 1746 199
refl 1746
law 13671
subst 13670 1741 1582 2483 13672
subst 13665 13666 1744 13669 13673
mp 1747 13664 13674
intro 13675
= 1743 0
+ 1582 7284
= 13678 0
+ 13592 7358
= 13680 0
= 0 1744
subst 13682 1744 1744 13659 13659
+ 1581 7358
= 13684 7016
refl 13684
law 13686
subst 13685 7358 57 7359 13687
= 13680 7410
refl 13680
law 13690
subst 13689 13592 1581 13626 13691
subst 13681 13684 1744 13688 13692
subst 13681 1744 1744 13683 13693
+ 1582 7333
+ 13592 5
= 13695 13696
spec 13639 1 13648
spec 13697 57 13698
subst 13679 13680 1744 13694 13699
+ 1582 0
= 1743 13701
refl 1743
law 13703
subst 13702 57 7284 7374 13704
= 1743 1410
subst 13706 1582 1582 7025 13704
subst 13677 1743 13678 13705 13707
subst 13677 13678 1744 13700 13708
mp 1745 13676 13709
intro 13710
= 1741 0
s 1480
= 13713 0
spec 1411 1480 2483
subst 13714 1580 1582 2483 13715
= 1741 199
refl 1741
law 13718
subst 13717 1739 1480 2483 13719
subst 13712 13713 1582 13716 13720
mp 1742 13711 13721
intro 13722
= 1739 0
s 1475
= 13725 0
spec 1411 1475 2483
subst 13726 1479 1480 2483 13727
= 1739 199
refl 1739
law 13730
subst 13729 1737 1475 2483 13731
subst 13724 13725 1480 13728 13732
mp 1740 13723 13733
intro 13734
= 1737 0
s 1731
= 13737 0
spec 1411 1731 2483
subst 13738 1735 1475 2483 13739
= 1737 199
refl 1737
law 13742
subst 13741 1733 1731 2483 13743
subst 13736 13737 1475 13740 13744
mp 1738 13735 13745
intro 13746
= 1735 0
+ 1731 7284
= 13749 0
+ 1464 1
* 314 13751
+ 13752 1432
= 13753 0
+ 1471 314
= 13755 0
* 314 1468
+ 13757 1
= 13758 0
= 0 1475
refl 1475
law 13761
subst 13760 1475 1475 13762 13762
+ 1474 0
= 1475 13764
subst 13765 1 1 3280 13762
= 13758 2
= 13757 1426
refl 13757
law 13769
subst 13768 1468 1469 2483 13770
refl 13758
law 13772
subst 13767 13757 1474 13771 13773
subst 13759 1475 1475 13766 13774
subst 13759 1475 1475 13763 13775
spec 1430 1464 2483
subst 13756 13758 1475 13776 13777
+ 1471 1432
+ 1471 0
= 13779 13780
refl 13779
law 13782
subst 13781 1432 314 3414 13783
= 13753 7321
= 13752 1426
spec 3 1464 2483
refl 13752
law 13788
subst 13786 13751 1464 13787 13789
refl 13753
law 13791
subst 13785 13752 1471 13790 13792
subst 13754 13779 13755 13784 13793
subst 13754 13755 1475 13778 13794
+ 1731 7333
+ 13752 222
= 13796 13797
+ 1471 8
+ 13799 7333
+ 13752 11
= 13800 13801
all 13802
+ 13799 1416
+ 1464 20
* 314 13805
+ 13806 11
= 13804 13807
all 13808
all 13809
spec 1424 1464 2483
spec 13810 1 13811
spec 13803 57 13812
spec 13798 57 13813
subst 13750 13753 1475 13795 13814
+ 1731 0
= 1735 13816
refl 1735
law 13818
subst 13817 57 7284 7374 13819
= 1735 1410
refl 1731
law 13822
subst 13821 1731 1731 13823 13819
subst 13748 1735 13749 13820 13824
subst 13748 13749 1475 13815 13825
mp 1736 13747 13826
intro 13827
= 1733 0
s 1472
= 13830 0
spec 1411 1472 2483
subst 13831 1730 1731 2483 13832
= 1733 199
refl 1733
law 13835
subst 13834 1728 1472 2483 13836
subst 13829 13830 1731 13833 13837
mp 1734 13828 13838
intro 13839
= 1730 0
+ 1472 7284
= 13842 0
+ 13752 7358
= 13844 0
= 0 1731
subst 13846 1731 1731 13823 13823
+ 1471 7358
= 13848 13780
refl 13848
law 13850
subst 13849 7358 57 7359 13851
= 13844 7410
refl 13844
law 13854
subst 13853 13752 1471 13790 13855
subst 13845 13848 1731 13852 13856
subst 13845 1731 1731 13847 13857
+ 1472 7333
+ 13752 5
= 13859 13860
spec 13803 1 13812
spec 13861 57 13862
subst 13843 13844 1731 13858 13863
+ 1472 0
= 1730 13865
refl 1730
law 13867
subst 13866 57 7284 7374 13868
= 1730 1410
refl 1472
law 13871
subst 13870 1472 1472 13872 13868
subst 13841 1730 13842 13869 13873
subst 13841 13842 1731 13864 13874
mp 1732 13840 13875
intro 13876
= 1728 0
s 1722
= 13879 0
spec 1411 1722 2483
subst 13880 1726 1472 2483 13881
= 1728 199
refl 1728
law 13884
subst 13883 1724 1722 2483 13885
subst 13878 13879 1472 13882 13886
mp 1729 13877 13887
intro 13888
= 1726 0
+ 1722 7284
= 13891 0
+ 1654 1
* 314 13893
+ 13894 1432
= 13895 0
+ 1716 314
= 13897 0
* 314 1658
+ 13899 1
= 13900 0
= 0 1472
subst 13902 1472 1472 13872 13872
= 1472 13780
subst 13904 1 1 3280 13872
= 13900 2
= 13899 1426
refl 13899
law 13908
subst 13907 1658 1464 2483 13909
refl 13900
law 13911
subst 13906 13899 1471 13910 13912
subst 13901 1472 1472 13905 13913
subst 13901 1472 1472 13903 13914
spec 1430 1654 2483
subst 13898 13900 1472 13915 13916
+ 1716 1432
+ 1716 0
= 13918 13919
refl 13918
law 13921
subst 13920 1432 314 3414 13922
= 13895 7321
= 13894 1426
spec 3 1654 2483
refl 13894
law 13927
subst 13925 13893 1654 13926 13928
refl 13895
law 13930
subst 13924 13894 1716 13929 13931
subst 13896 13918 13897 13923 13932
subst 13896 13897 1472 13917 13933
+ 1722 7333
+ 13894 222
= 13935 13936
+ 1716 8
+ 13938 7333
+ 13894 11
= 13939 13940
all 13941
+ 13938 1416
+ 1654 20
* 314 13944
+ 13945 11
= 13943 13946
all 13947
all 13948
spec 1424 1654 2483
spec 13949 1 13950
spec 13942 57 13951
spec 13937 57 13952
subst 13892 13895 1472 13934 13953
+ 1722 0
= 1726 13955
refl 1726
law 13957
subst 13956 57 7284 7374 13958
= 1726 1410
refl 1722
law 13961
subst 13960 1722 1722 13962 13958
subst 13890 1726 13891 13959 13963
subst 13890 13891 1472 13954 13964
mp 1727 13889 13965
intro 13966
= 1724 0
s 1717
= 13969 0
spec 1411 1717 2483
subst 13970 1721 1722 2483 13971
= 1724 199
refl 1724
law 13974
subst 13973 1719 1717 2483 13975
subst 13968 13969 1722 13972 13976
mp 1725 13967 13977
intro 13978
= 1721 0
+ 1717 7284
= 13981 0
+ 13894 7358
= 13983 0
= 0 1722
subst 13985 1722 1722 13962 13962
+ 1716 7358
= 13987 13919
refl 13987
law 13989
subst 13988 7358 57 7359 13990
= 13983 7410
refl 13983
law 13993
subst 13992 13894 1716 13929 13994
subst 13984 13987 1722 13991 13995
subst 13984 1722 1722 13986 13996
+ 1717 7333
+ 13894 5
= 13998 13999
spec 13942 1 13951
spec 14000 57 14001
subst 13982 13983 1722 13997 14002
+ 1717 0
= 1721 14004
refl 1721
law 14006
subst 14005 57 7284 7374 14007
= 1721 1410
refl 1717
law 14010
subst 14009 1717 1717 14011 14007
subst 13980 1721 13981 14008 14012
subst 13980 13981 1722 14003 14013
mp 1723 13979 14014
intro 14015
= 1719 0
s 1711
= 14018 0
spec 1411 1711 2483
subst 14019 1715 1717 2483 14020
= 1719 199
refl 1719
law 14023
subst 14022 1713 1711 2483 14024
subst 14017 14018 1717 14021 14025
mp 1720 14016 14026
intro 14027
= 1715 0
+ 1711 7284
= 14030 0
+ 1461 1
* 314 14032
+ 14033 1432
= 14034 0
+ 1705 314
= 14036 0
* 314 1653
+ 14038 1
= 14039 0
= 0 1717
subst 14041 1717 1717 14011 14011
= 1717 13919
subst 14043 1 1 3280 14011
= 14039 2
= 14038 1426
refl 14038
law 14047
subst 14046 1653 1654 2483 14048
refl 14039
law 14050
subst 14045 14038 1716 14049 14051
subst 14040 1717 1717 14044 14052
subst 14040 1717 1717 14042 14053
spec 1430 1461 2483
subst 14037 14039 1717 14054 14055
+ 1705 1432
+ 1705 0
= 14057 14058
refl 14057
law 14060
subst 14059 1432 314 3414 14061
= 14034 7321
= 14033 1426
spec 3 1461 2483
refl 14033
law 14066
subst 14064 14032 1461 14065 14067
refl 14034
law 14069
subst 14063 14033 1705 14068 14070
subst 14035 14057 14036 14062 14071
subst 14035 14036 1717 14056 14072
+ 1711 7333
+ 14033 222
= 14074 14075
+ 1705 8
+ 14077 7333
+ 14033 11
= 14078 14079
all 14080
+ 14077 1416
+ 1461 20
* 314 14083
+ 14084 11
= 14082 14085
all 14086
all 14087
spec 1424 1461 2483
spec 14088 1 14089
spec 14081 57 14090
spec 14076 57 14091
subst 14031 14034 1717 14073 14092
+ 1711 0
= 1715 14094
refl 1715
law 14096
subst 14095 57 7284 7374 14097
= 1715 1410
refl 1711
law 14100
subst 14099 1711 1711 14101 14097
subst 14029 1715 14030 14098 14102
subst 14029 14030 1717 14093 14103
mp 1718 14028 14104
intro 14105
= 1713 0
s 1706
= 14108 0
spec 1411 1706 2483
subst 14109 1710 1711 2483 14110
= 1713 199
refl 1713
law 14113
subst 14112 1708 1706 2483 14114
subst 14107 14108 1711 14111 14115
mp 1714 14106 14116
intro 14117
= 1710 0
+ 1706 7284
= 14120 0
+ 14033 7358
= 14122 0
= 0 1711
subst 14124 1711 1711 14101 14101
+ 1705 7358
= 14126 14058
refl 14126
law 14128
subst 14127 7358 57 7359 14129
= 14122 7410
refl 14122
law 14132
subst 14131 14033 1705 14068 14133
subst 14123 14126 1711 14130 14134
subst 14123 1711 1711 14125 14135
+ 1706 7333
+ 14033 5
= 14137 14138
spec 14081 1 14090
spec 14139 57 14140
subst 14121 14122 1711 14136 14141
+ 1706 0
= 1710 14143
refl 1710
law 14145
subst 14144 57 7284 7374 14146
= 1710 1410
refl 1706
law 14149
subst 14148 1706 1706 14150 14146
subst 14119 1710 14120 14147 14151
subst 14119 14120 1711 14142 14152
mp 1712 14118 14153
intro 14154
= 1708 0
s 1700
= 14157 0
spec 1411 1700 2483
subst 14158 1704 1706 2483 14159
= 1708 199
refl 1708
law 14162
subst 14161 1702 1700 2483 14163
subst 14156 14157 1706 14160 14164
mp 1709 14155 14165
intro 14166
= 1704 0
+ 1700 7284
= 14169 0
+ 1645 1
* 314 14171
+ 14172 1432
= 14173 0
+ 1694 314
= 14175 0
* 314 1649
+ 14177 1
= 14178 0
= 0 1706
subst 14180 1706 1706 14150 14150
= 1706 14058
subst 14182 1 1 3280 14150
= 14178 2
= 14177 1426
refl 14177
law 14186
subst 14185 1649 1461 2483 14187
refl 14178
law 14189
subst 14184 14177 1705 14188 14190
subst 14179 1706 1706 14183 14191
subst 14179 1706 1706 14181 14192
spec 1430 1645 2483
subst 14176 14178 1706 14193 14194
+ 1694 1432
+ 1694 0
= 14196 14197
refl 14196
law 14199
subst 14198 1432 314 3414 14200
= 14173 7321
= 14172 1426
spec 3 1645 2483
refl 14172
law 14205
subst 14203 14171 1645 14204 14206
refl 14173
law 14208
subst 14202 14172 1694 14207 14209
subst 14174 14196 14175 14201 14210
subst 14174 14175 1706 14195 14211
+ 1700 7333
+ 14172 222
= 14213 14214
+ 1694 8
+ 14216 7333
+ 14172 11
= 14217 14218
all 14219
+ 14216 1416
+ 1645 20
* 314 14222
+ 14223 11
= 14221 14224
all 14225
all 14226
spec 1424 1645 2483
spec 14227 1 14228
spec 14220 57 14229
spec 14215 57 14230
subst 14170 14173 1706 14212 14231
+ 1700 0
= 1704 14233
refl 1704
law 14235
subst 14234 57 7284 7374 14236
= 1704 1410
refl 1700
law 14239
subst 14238 1700 1700 14240 14236
subst 14168 1704 14169 14237 14241
subst 14168 14169 1706 14232 14242
mp 1707 14167 14243
intro 14244
= 1702 0
s 1695
= 14247 0
spec 1411 1695 2483
subst 14248 1699 1700 2483 14249
= 1702 199
refl 1702
law 14252
subst 14251 1697 1695 2483 14253
subst 14246 14247 1700 14250 14254
mp 1703 14245 14255
intro 14256
= 1699 0
+ 1695 7284
= 14259 0
+ 14172 7358
= 14261 0
= 0 1700
subst 14263 1700 1700 14240 14240
+ 1694 7358
= 14265 14197
refl 14265
law 14267
subst 14266 7358 57 7359 14268
= 14261 7410
refl 14261
law 14271
subst 14270 14172 1694 14207 14272
subst 14262 14265 1700 14269 14273
subst 14262 1700 1700 14264 14274
+ 1695 7333
+ 14172 5
= 14276 14277
spec 14220 1 14229
spec 14278 57 14279
subst 14260 14261 1700 14275 14280
+ 1695 0
= 1699 14282
refl 1699
law 14284
subst 14283 57 7284 7374 14285
= 1699 1410
refl 1695
law 14288
subst 14287 1695 1695 14289 14285
subst 14258 1699 14259 14286 14290
subst 14258 14259 1700 14281 14291
mp 1701 14257 14292
intro 14293
= 1697 0
s 1689
= 14296 0
spec 1411 1689 2483
subst 14297 1693 1695 2483 14298
= 1697 199
refl 1697
law 14301
subst 14300 1691 1689 2483 14302
subst 14295 14296 1695 14299 14303
mp 1698 14294 14304
intro 14305
= 1693 0
+ 1689 7284
= 14308 0
+ 1640 1
* 314 14310
+ 14311 1432
= 14312 0
+ 1683 314
= 14314 0
* 314 1644
+ 14316 1
= 14317 0
= 0 1695
subst 14319 1695 1695 14289 14289
= 1695 14197
subst 14321 1 1 3280 14289
= 14317 2
= 14316 1426
refl 14316
law 14325
subst 14324 1644 1645 2483 14326
refl 14317
law 14328
subst 14323 14316 1694 14327 14329
subst 14318 1695 1695 14322 14330
subst 14318 1695 1695 14320 14331
spec 1430 1640 2483
subst 14315 14317 1695 14332 14333
+ 1683 1432
+ 1683 0
= 14335 14336
refl 14335
law 14338
subst 14337 1432 314 3414 14339
= 14312 7321
= 14311 1426
spec 3 1640 2483
refl 14311
law 14344
subst 14342 14310 1640 14343 14345
refl 14312
law 14347
subst 14341 14311 1683 14346 14348
subst 14313 14335 14314 14340 14349
subst 14313 14314 1695 14334 14350
+ 1689 7333
+ 14311 222
= 14352 14353
+ 1683 8
+ 14355 7333
+ 14311 11
= 14356 14357
all 14358
+ 14355 1416
+ 1640 20
* 314 14361
+ 14362 11
= 14360 14363
all 14364
all 14365
spec 1424 1640 2483
spec 14366 1 14367
spec 14359 57 14368
spec 14354 57 14369
subst 14309 14312 1695 14351 14370
+ 1689 0
= 1693 14372
refl 1693
law 14374
subst 14373 57 7284 7374 14375
= 1693 1410
refl 1689
law 14378
subst 14377 1689 1689 14379 14375
subst 14307 1693 14308 14376 14380
subst 14307 14308 1695 14371 14381
mp 1696 14306 14382
intro 14383
= 1691 0
s 1684
= 14386 0
spec 1411 1684 2483
subst 14387 1688 1689 2483 14388
= 1691 199
refl 1691
law 14391
subst 14390 1686 1684 2483 14392
subst 14385 14386 1689 14389 14393
mp 1692 14384 14394
intro 14395
= 1688 0
+ 1684 7284
= 14398 0
+ 14311 7358
= 14400 0
= 0 1689
subst 14402 1689 1689 14379 14379
+ 1683 7358
= 14404 14336
refl 14404
law 14406
subst 14405 7358 57 7359 14407
= 14400 7410
refl 14400
law 14410
subst 14409 14311 1683 14346 14411
subst 14401 14404 1689 14408 14412
subst 14401 1689 1689 14403 14413
+ 1684 7333
+ 14311 5
= 14415 14416
spec 14359 1 14368
spec 14417 57 14418
subst 14399 14400 1689 14414 14419
+ 1684 0
= 1688 14421
refl 1688
law 14423
subst 14422 57 7284 7374 14424
= 1688 1410
refl 1684
law 14427
subst 14426 1684 1684 14428 14424
subst 14397 1688 14398 14425 14429
subst 14397 14398 1689 14420 14430
mp 1690 14396 14431
intro 14432
= 1686 0
s 1678
= 14435 0
spec 1411 1678 2483
subst 14436 1682 1684 2483 14437
= 1686 199
refl 1686
law 14440
subst 14439 1680 1678 2483 14441
subst 14434 14435 1684 14438 14442
mp 1687 14433 14443
intro 14444
= 1682 0
+ 1678 7284
= 14447 0
+ 1634 1
* 314 14449
+ 14450 1432
= 14451 0
+ 1672 314
= 14453 0
* 314 1638
+ 14455 1
= 14456 0
= 0 1684
subst 14458 1684 1684 14428 14428
= 1684 14336
subst 14460 1 1 3280 14428
= 14456 2
= 14455 1426
refl 14455
law 14464
subst 14463 1638 1640 2483 14465
refl 14456
law 14467
subst 14462 14455 1683 14466 14468
subst 14457 1684 1684 14461 14469
subst 14457 1684 1684 14459 14470
spec 1430 1634 2483
subst 14454 14456 1684 14471 14472
+ 1672 1432
+ 1672 0
= 14474 14475
refl 14474
law 14477
subst 14476 1432 314 3414 14478
= 14451 7321
= 14450 1426
spec 3 1634 2483
refl 14450
law 14483
subst 14481 14449 1634 14482 14484
refl 14451
law 14486
subst 14480 14450 1672 14485 14487
subst 14452 14474 14453 14479 14488
subst 14452 14453 1684 14473 14489
+ 1678 7333
+ 14450 222
= 14491 14492
+ 1672 8
+ 14494 7333
+ 14450 11
= 14495 14496
all 14497
+ 14494 1416
+ 1634 20
* 314 14500
+ 14501 11
= 14499 14502
all 14503
all 14504
spec 1424 1634 2483
spec 14505 1 14506
spec 14498 57 14507
spec 14493 57 14508
subst 14448 14451 1684 14490 14509
+ 1678 0
= 1682 14511
refl 1682
law 14513
subst 14512 57 7284 7374 14514
= 1682 1410
refl 1678
law 14517
subst 14516 1678 1678 14518 14514
subst 14446 1682 14447 14515 14519
subst 14446 14447 1684 14510 14520
mp 1685 14445 14521
intro 14522
= 1680 0
s 1673
= 14525 0
spec 1411 1673 2483
subst 14526 1677 1678 2483 14527
= 1680 199
refl 1680
law 14530
subst 14529 1675 1673 2483 14531
subst 14524 14525 1678 14528 14532
mp 1681 14523 14533
intro 14534
= 1677 0
+ 1673 7284
= 14537 0
+ 14450 7358
= 14539 0
= 0 1678
subst 14541 1678 1678 14518 14518
+ 1672 7358
= 14543 14475
refl 14543
law 14545
subst 14544 7358 57 7359 14546
= 14539 7410
refl 14539
law 14549
subst 14548 14450 1672 14485 14550
subst 14540 14543 1678 14547 14551
subst 14540 1678 1678 14542 14552
+ 1673 7333
+ 14450 5
= 14554 14555
spec 14498 1 14507
spec 14556 57 14557
subst 14538 14539 1678 14553 14558
+ 1673 0
= 1677 14560
refl 1677
law 14562
subst 14561 57 7284 7374 14563
= 1677 1410
refl 1673
law 14566
subst 14565 1673 1673 14567 14563
subst 14536 1677 14537 14564 14568
subst 14536 14537 1678 14559 14569
mp 1679 14535 14570
intro 14571
= 1675 0
s 1667
= 14574 0
spec 1411 1667 2483
subst 14575 1671 1673 2483 14576
= 1675 199
refl 1675
law 14579
subst 14578 1669 1667 2483 14580
subst 14573 14574 1673 14577 14581
mp 1676 14572 14582
intro 14583
= 1671 0
+ 1667 7284
= 14586 0
+ 1574 1
* 314 14588
+ 14589 1432
= 14590 0
+ 1577 314
= 14592 0
* 314 1633
+ 14594 1
= 14595 0
= 0 1673
subst 14597 1673 1673 14567 14567
= 1673 14475
subst 14599 1 1 3280 14567
= 14595 2
= 14594 1426
refl 14594
law 14603
subst 14602 1633 1634 2483 14604
refl 14595
law 14606
subst 14601 14594 1672 14605 14607
subst 14596 1673 1673 14600 14608
subst 14596 1673 1673 14598 14609
spec 1430 1574 2483
subst 14593 14595 1673 14610 14611
+ 1577 1432
= 14613 7069
refl 14613
law 14615
subst 14614 1432 314 3414 14616
= 14590 7321
= 14589 1426
spec 3 1574 2483
refl 14589
law 14621
subst 14619 14588 1574 14620 14622
refl 14590
law 14624
subst 14618 14589 1577 14623 14625
subst 14591 14613 14592 14617 14626
subst 14591 14592 1673 14612 14627
+ 1667 7333
+ 14589 222
= 14629 14630
+ 1577 8
+ 14632 7333
+ 14589 11
= 14633 14634
all 14635
+ 14632 1416
+ 1574 20
* 314 14638
+ 14639 11
= 14637 14640
all 14641
all 14642
spec 1424 1574 2483
spec 14643 1 14644
spec 14636 57 14645
spec 14631 57 14646
subst 14587 14590 1673 14628 14647
+ 1667 0
= 1671 14649
refl 1671
law 14651
subst 14650 57 7284 7374 14652
= 1671 1410
refl 1667
law 14655
subst 14654 1667 1667 14656 14652
subst 14585 1671 14586 14653 14657
subst 14585 14586 1673 14648 14658
mp 1674 14584 14659
intro 14660
= 1669 0
s 1578
= 14663 0
spec 1411 1578 2483
subst 14664 1666 1667 2483 14665
= 1669 199
refl 1669
law 14668
subst 14667 1664 1578 2483 14669
subst 14662 14663 1667 14666 14670
mp 1670 14661 14671
intro 14672
= 1666 0
+ 1578 7284
= 14675 0
+ 14589 7358
= 14677 0
= 0 1667
subst 14679 1667 1667 14656 14656
+ 1577 7358
= 14681 7069
refl 14681
law 14683
subst 14682 7358 57 7359 14684
= 14677 7410
refl 14677
law 14687
subst 14686 14589 1577 14623 14688
subst 14678 14681 1667 14685 14689
subst 14678 1667 1667 14680 14690
+ 1578 7333
+ 14589 5
= 14692 14693
spec 14636 1 14645
spec 14694 57 14695
subst 14676 14677 1667 14691 14696
+ 1578 0
= 1666 14698
refl 1666
law 14700
subst 14699 57 7284 7374 14701
= 1666 1410
subst 14703 1578 1578 7078 14701
subst 14674 1666 14675 14702 14704
subst 14674 14675 1667 14697 14705
mp 1668 14673 14706
intro 14707
= 1664 0
s 1469
= 14710 0
spec 1411 1469 2483
subst 14711 1576 1578 2483 14712
= 1664 199
refl 1664
law 14715
subst 14714 1662 1469 2483 14716
subst 14709 14710 1578 14713 14717
mp 1665 14708 14718
intro 14719
= 1662 0
s 1464
= 14722 0
spec 1411 1464 2483
subst 14723 1468 1469 2483 14724
= 1662 199
refl 1662
law 14727
subst 14726 1660 1464 2483 14728
subst 14721 14722 1469 14725 14729
mp 1663 14720 14730
intro 14731
= 1660 0
s 1654
= 14734 0
spec 1411 1654 2483
subst 14735 1658 1464 2483 14736
= 1660 199
refl 1660
law 14739
subst 14738 1656 1654 2483 14740
subst 14733 14734 1464 14737 14741
mp 1661 14732 14742
intro 14743
= 1658 0
+ 1654 7284
= 14746 0
+ 1453 1
* 314 14748
+ 14749 1432
= 14750 0
+ 1460 314
= 14752 0
* 314 1457
+ 14754 1
= 14755 0
= 0 1464
refl 1464
law 14758
subst 14757 1464 1464 14759 14759
+ 1463 0
= 1464 14761
subst 14762 1 1 3280 14759
= 14755 2
= 14754 1426
refl 14754
law 14766
subst 14765 1457 1458 2483 14767
refl 14755
law 14769
subst 14764 14754 1463 14768 14770
subst 14756 1464 1464 14763 14771
subst 14756 1464 1464 14760 14772
spec 1430 1453 2483
subst 14753 14755 1464 14773 14774
+ 1460 1432
+ 1460 0
= 14776 14777
refl 14776
law 14779
subst 14778 1432 314 3414 14780
= 14750 7321
= 14749 1426
spec 3 1453 2483
refl 14749
law 14785
subst 14783 14748 1453 14784 14786
refl 14750
law 14788
subst 14782 14749 1460 14787 14789
subst 14751 14776 14752 14781 14790
subst 14751 14752 1464 14775 14791
+ 1654 7333
+ 14749 222
= 14793 14794
+ 1460 8
+ 14796 7333
+ 14749 11
= 14797 14798
all 14799
+ 14796 1416
+ 1453 20
* 314 14802
+ 14803 11
= 14801 14804
all 14805
all 14806
spec 1424 1453 2483
spec 14807 1 14808
spec 14800 57 14809
spec 14795 57 14810
subst 14747 14750 1464 14792 14811
+ 1654 0
= 1658 14813
refl 1658
law 14815
subst 14814 57 7284 7374 14816
= 1658 1410
refl 1654
law 14819
subst 14818 1654 1654 14820 14816
subst 14745 1658 14746 14817 14821
subst 14745 14746 1464 14812 14822
mp 1659 14744 14823
intro 14824
= 1656 0
s 1461
= 14827 0
spec 1411 1461 2483
subst 14828 1653 1654 2483 14829
= 1656 199
refl 1656
law 14832
subst 14831 1651 1461 2483 14833
subst 14826 14827 1654 14830 14834
mp 1657 14825 14835
intro 14836
= 1653 0
+ 1461 7284
= 14839 0
+ 14749 7358
= 14841 0
= 0 1654
subst 14843 1654 1654 14820 14820
+ 1460 7358
= 14845 14777
refl 14845
law 14847
subst 14846 7358 57 7359 14848
= 14841 7410
refl 14841
law 14851
subst 14850 14749 1460 14787 14852
subst 14842 14845 1654 14849 14853
subst 14842 1654 1654 14844 14854
+ 1461 7333
+ 14749 5
= 14856 14857
spec 14800 1 14809
spec 14858 57 14859
subst 14840 14841 1654 14855 14860
+ 1461 0
= 1653 14862
refl 1653
law 14864
subst 14863 57 7284 7374 14865
= 1653 1410
refl 1461
law 14868
subst 14867 1461 1461 14869 14865
subst 14838 1653 14839 14866 14870
subst 14838 14839 1654 14861 14871
mp 1655 14837 14872
intro 14873
= 1651 0
s 1645
= 14876 0
spec 1411 1645 2483
subst 14877 1649 1461 2483 14878
= 1651 199
refl 1651
law 14881
subst 14880 1647 1645 2483 14882
subst 14875 14876 1461 14879 14883
mp 1652 14874 14884
intro 14885
= 1649 0
+ 1645 7284
= 14888 0
+ 1621 1
* 314 14890
+ 14891 1432
= 14892 0
+ 1639 314
= 14894 0
* 314 1625
+ 14896 1
= 14897 0
= 0 1461
subst 14899 1461 1461 14869 14869
= 1461 14777
subst 14901 1 1 3280 14869
= 14897 2
= 14896 1426
refl 14896
law 14905
subst 14904 1625 1453 2483 14906
refl 14897
law 14908
subst 14903 14896 1460 14907 14909
subst 14898 1461 1461 14902 14910
subst 14898 1461 1461 14900 14911
spec 1430 1621 2483
subst 14895 14897 1461 14912 14913
+ 1639 1432
+ 1639 0
= 14915 14916
refl 14915
law 14918
subst 14917 1432 314 3414 14919
= 14892 7321
= 14891 1426
spec 3 1621 2483
refl 14891
law 14924
subst 14922 14890 1621 14923 14925
refl 14892
law 14927
subst 14921 14891 1639 14926 14928
subst 14893 14915 14894 14920 14929
subst 14893 14894 1461 14914 14930
+ 1645 7333
+ 14891 222
= 14932 14933
+ 1639 8
+ 14935 7333
+ 14891 11
= 14936 14937
all 14938
+ 14935 1416
+ 1621 20
* 314 14941
+ 14942 11
= 14940 14943
all 14944
all 14945
spec 1424 1621 2483
spec 14946 1 14947
spec 14939 57 14948
spec 14934 57 14949
subst 14889 14892 1461 14931 14950
+ 1645 0
= 1649 14952
refl 1649
law 14954
subst 14953 57 7284 7374 14955
= 1649 1410
refl 1645
law 14958
subst 14957 1645 1645 14959 14955
subst 14887 1649 14888 14956 14960
subst 14887 14888 1461 14951 14961
mp 1650 14886 14962
intro 14963
= 1647 0
s 1640
= 14966 0
spec 1411 1640 2483
subst 14967 1644 1645 2483 14968
= 1647 199
refl 1647
law 14971
subst 14970 1642 1640 2483 14972
subst 14965 14966 1645 14969 14973
mp 1648 14964 14974
intro 14975
= 1644 0
+ 1640 7284
= 14978 0
+ 14891 7358
= 14980 0
= 0 1645
subst 14982 1645 1645 14959 14959
+ 1639 7358
= 14984 14916
refl 14984
law 14986
subst 14985 7358 57 7359 14987
= 14980 7410
refl 14980
law 14990
subst 14989 14891 1639 14926 14991
subst 14981 14984 1645 14988 14992
subst 14981 1645 1645 14983 14993
+ 1640 7333
+ 14891 5
= 14995 14996
spec 14939 1 14948
spec 14997 57 14998
subst 14979 14980 1645 14994 14999
+ 1640 0
= 1644 15001
refl 1644
law 15003
subst 15002 57 7284 7374 15004
= 1644 1410
refl 1640
law 15007
subst 15006 1640 1640 15008 15004
subst 14977 1644 14978 15005 15009
subst 14977 14978 1645 15000 15010
mp 1646 14976 15011
intro 15012
= 1642 0
s 1634
= 15015 0
spec 1411 1634 2483
subst 15016 1638 1640 2483 15017
= 1642 199
refl 1642
law 15020
subst 15019 1636 1634 2483 15021
subst 15014 15015 1640 15018 15022
mp 1643 15013 15023
intro 15024
= 1638 0
+ 1634 7284
= 15027 0
+ 1450 1
* 314 15029
+ 15030 1432
= 15031 0
+ 1573 314
= 15033 0
* 314 1620
+ 15035 1
= 15036 0
= 0 1640
subst 15038 1640 1640 15008 15008
= 1640 14916
subst 15040 1 1 3280 15008
= 15036 2
= 15035 1426
refl 15035
law 15044
subst 15043 1620 1621 2483 15045
refl 15036
law 15047
subst 15042 15035 1639 15046 15048
subst 15037 1640 1640 15041 15049
subst 15037 1640 1640 15039 15050
spec 1430 1450 2483
subst 15034 15036 1640 15051 15052
+ 1573 1432
= 15054 7122
refl 15054
law 15056
subst 15055 1432 314 3414 15057
= 15031 7321
= 15030 1426
spec 3 1450 2483
refl 15030
law 15062
subst 15060 15029 1450 15061 15063
refl 15031
law 15065
subst 15059 15030 1573 15064 15066
subst 15032 15054 15033 15058 15067
subst 15032 15033 1640 15053 15068
+ 1634 7333
+ 15030 222
= 15070 15071
+ 1573 8
+ 15073 7333
+ 15030 11
= 15074 15075
all 15076
+ 15073 1416
+ 1450 20
* 314 15079
+ 15080 11
= 15078 15081
all 15082
all 15083
spec 1424 1450 2483
spec 15084 1 15085
spec 15077 57 15086
spec 15072 57 15087
subst 15028 15031 1640 15069 15088
+ 1634 0
= 1638 15090
refl 1638
law 15092
subst 15091 57 7284 7374 15093
= 1638 1410
refl 1634
law 15096
subst 15095 1634 1634 15097 15093
subst 15026 1638 15027 15094 15098
subst 15026 15027 1640 15089 15099
mp 1641 15025 15100
intro 15101
= 1636 0
s 1574
= 15104 0
spec 1411 1574 2483
subst 15105 1633 1634 2483 15106
= 1636 199
refl 1636
law 15109
subst 15108 1631 1574 2483 15110
subst 15103 15104 1634 15107 15111
mp 1637 15102 15112
intro 15113
= 1633 0
+ 1574 7284
= 15116 0
+ 15030 7358
= 15118 0
= 0 1634
subst 15120 1634 1634 15097 15097
+ 1573 7358
= 15122 7122
refl 15122
law 15124
subst 15123 7358 57 7359 15125
= 15118 7410
refl 15118
law 15128
subst 15127 15030 1573 15064 15129
subst 15119 15122 1634 15126 15130
subst 15119 1634 1634 15121 15131
+ 1574 7333
+ 15030 5
= 15133 15134
spec 15077 1 15086
spec 15135 57 15136
subst 15117 15118 1634 15132 15137
+ 1574 0
= 1633 15139
refl 1633
law 15141
subst 15140 57 7284 7374 15142
= 1633 1410
subst 15144 1574 1574 7131 15142
subst 15115 1633 15116 15143 15145
subst 15115 15116 1634 15138 15146
mp 1635 15114 15147
intro 15148
= 1631 0
s 1458
= 15151 0
spec 1411 1458 2483
subst 15152 1572 1574 2483 15153
= 1631 199
refl 1631
law 15156
subst 15155 1629 1458 2483 15157
subst 15150 15151 1574 15154 15158
mp 1632 15149 15159
intro 15160
= 1629 0
s 1453
= 15163 0
spec 1411 1453 2483
subst 15164 1457 1458 2483 15165
= 1629 199
refl 1629
law 15168
subst 15167 1627 1453 2483 15169
subst 15162 15163 1458 15166 15170
mp 1630 15161 15171
intro 15172
= 1627 0
s 1621
= 15175 0
spec 1411 1621 2483
subst 15176 1625 1453 2483 15177
= 1627 199
refl 1627
law 15180
subst 15179 1623 1621 2483 15181
subst 15174 15175 1453 15178 15182
mp 1628 15173 15183
intro 15184
= 1625 0
+ 1621 7284
= 15187 0
+ 1434 1
* 314 15189
+ 15190 1432
= 15191 0
+ 1449 314
= 15193 0
* 314 1437
+ 15195 1
= 15196 0
= 0 1453
refl 1453
law 15199
subst 15198 1453 1453 15200 15200
+ 1452 0
= 1453 15202
subst 15203 1 1 3280 15200
= 15196 2
= 15195 1426
refl 15195
law 15207
subst 15206 1437 1438 2483 15208
refl 15196
law 15210
subst 15205 15195 1452 15209 15211
subst 15197 1453 1453 15204 15212
subst 15197 1453 1453 15201 15213
spec 1430 1434 2483
subst 15194 15196 1453 15214 15215
+ 1449 1432
= 15217 7175
refl 15217
law 15219
subst 15218 1432 314 3414 15220
= 15191 7321
= 15190 1426
spec 3 1434 2483
refl 15190
law 15225
subst 15223 15189 1434 15224 15226
refl 15191
law 15228
subst 15222 15190 1449 15227 15229
subst 15192 15217 15193 15221 15230
subst 15192 15193 1453 15216 15231
+ 1621 7333
+ 15190 222
= 15233 15234
+ 1449 8
+ 15236 7333
+ 15190 11
= 15237 15238
all 15239
+ 15236 1416
+ 1434 20
* 314 15242
+ 15243 11
= 15241 15244
all 15245
all 15246
spec 1424 1434 2483
spec 15247 1 15248
spec 15240 57 15249
spec 15235 57 15250
subst 15188 15191 1453 15232 15251
+ 1621 0
= 1625 15253
refl 1625
law 15255
subst 15254 57 7284 7374 15256
= 1625 1410
refl 1621
law 15259
subst 15258 1621 1621 15260 15256
subst 15186 1625 15187 15257 15261
subst 15186 15187 1453 15252 15262
mp 1626 15185 15263
intro 15264
= 1623 0
s 1450
= 15267 0
spec 1411 1450 2483
subst 15268 1620 1621 2483 15269
= 1623 199
refl 1623
law 15272
subst 15271 1618 1450 2483 15273
subst 15266 15267 1621 15270 15274
mp 1624 15265 15275
intro 15276
= 1620 0
+ 1450 7284
= 15279 0
+ 15190 7358
= 15281 0
= 0 1621
subst 15283 1621 1621 15260 15260
+ 1449 7358
= 15285 7175
refl 15285
law 15287
subst 15286 7358 57 7359 15288
= 15281 7410
refl 15281
law 15291
subst 15290 15190 1449 15227 15292
subst 15282 15285 1621 15289 15293
subst 15282 1621 1621 15284 15294
+ 1450 7333
+ 15190 5
= 15296 15297
spec 15240 1 15249
spec 15298 57 15299
subst 15280 15281 1621 15295 15300
+ 1450 0
= 1620 15302
refl 1620
law 15304
subst 15303 57 7284 7374 15305
= 1620 1410
subst 15307 1450 1450 7184 15305
subst 15278 1620 15279 15306 15308
subst 15278 15279 1621 15301 15309
mp 1622 15277 15310
intro 15311
s 1438
= 15313 0
spec 1411 1438 2483
subst 15314 1570 1450 2483 15315
subst 2714 1616 1438 2483 2756
subst 2672 15313 1450 15316 15317
mp 1619 15312 15318
intro 15319
s 1434
= 15321 0
spec 1411 1434 2483
subst 15322 1437 1438 2483 15323
subst 2733 314 1434 2483 2751
subst 2715 15321 1438 15324 15325
mp 1617 15320 15326
intro 15327
+ 7284 1568
= 15329 0
+ 1 1557
* 314 15331
+ 15332 1432
= 15333 0
+ 1562 314
= 15335 0
* 314 1608
+ 15337 1
= 15338 0
subst 6930 1614 1614 6933 6933
= 1614 6939
subst 15341 1 1 3280 6933
= 15338 2
= 15337 1426
refl 15337
law 15345
subst 15344 1608 1610 2483 15346
refl 15338
law 15348
subst 15343 15337 1613 15347 15349
subst 15339 1614 1614 15342 15350
subst 15339 1614 1614 15340 15351
spec 1430 1557 2483
subst 15336 15338 1614 15352 15353
+ 1562 1432
+ 1562 0
= 15355 15356
refl 15355
law 15358
subst 15357 1432 314 3414 15359
= 15333 7321
= 15332 1426
spec 6 1557 2483
refl 15332
law 15364
subst 15362 15331 1557 15363 15365
refl 15333
law 15367
subst 15361 15332 1562 15366 15368
subst 15334 15355 15335 15360 15369
subst 15334 15335 1614 15354 15370
+ 7284 15356
+ 15332 222
= 15372 15373
+ 7283 8
+ 15375 15356
+ 15332 11
= 15376 15377
all 15378
+ 15375 1416
+ 1 20
* 314 15381
+ 15382 11
= 15380 15383
all 15384
all 15385
spec 1424 1 2483
spec 15386 1557 15387
spec 15379 57 15388
spec 15374 57 15389
subst 15330 15333 1614 15371 15390
+ 7284 0
= 15329 15392
refl 15329
law 15394
subst 15393 1568 1568 3241 15395
subst 3249 57 7284 7374 3246
subst 2935 15329 15329 15396 15397
subst 2935 15329 1614 15391 15398
mp 1615 15328 15399
intro 15400
= 1608 0
+ 1557 7284
= 15403 0
+ 1546 1
* 314 15405
+ 15406 1432
= 15407 0
+ 1551 314
= 15409 0
* 314 1604
+ 15411 1
= 15412 0
subst 6992 1610 1610 6995 6995
= 1610 7001
subst 15415 1 1 3280 6995
= 15412 2
= 15411 1426
refl 15411
law 15419
subst 15418 1604 1606 2483 15420
refl 15412
law 15422
subst 15417 15411 1609 15421 15423
subst 15413 1610 1610 15416 15424
subst 15413 1610 1610 15414 15425
spec 1430 1546 2483
subst 15410 15412 1610 15426 15427
+ 1551 1432
+ 1551 0
= 15429 15430
refl 15429
law 15432
subst 15431 1432 314 3414 15433
= 15407 7321
= 15406 1426
spec 3 1546 2483
refl 15406
law 15438
subst 15436 15405 1546 15437 15439
refl 15407
law 15441
subst 15435 15406 1551 15440 15442
subst 15408 15429 15409 15434 15443
subst 15408 15409 1610 15428 15444
+ 1557 7333
+ 15406 222
= 15446 15447
+ 1551 8
+ 15449 7333
+ 15406 11
= 15450 15451
all 15452
+ 15449 1416
+ 1546 20
* 314 15455
+ 15456 11
= 15454 15457
all 15458
all 15459
spec 1424 1546 2483
spec 15460 1 15461
spec 15453 57 15462
spec 15448 57 15463
subst 15404 15407 1610 15445 15464
+ 1557 0
= 1608 15466
refl 1608
law 15468
subst 15467 57 7284 7374 15469
= 1608 1410
subst 15471 1557 1557 3226 15469
subst 15402 1608 15403 15470 15472
subst 15402 15403 1610 15465 15473
mp 1611 15401 15474
intro 15475
= 1604 0
+ 1546 7284
= 15478 0
+ 1535 1
* 314 15480
+ 15481 1432
= 15482 0
+ 1540 314
= 15484 0
* 314 1600
+ 15486 1
= 15487 0
subst 7045 1606 1606 7048 7048
= 1606 7054
subst 15490 1 1 3280 7048
= 15487 2
= 15486 1426
refl 15486
law 15494
subst 15493 1600 1602 2483 15495
refl 15487
law 15497
subst 15492 15486 1605 15496 15498
subst 15488 1606 1606 15491 15499
subst 15488 1606 1606 15489 15500
spec 1430 1535 2483
subst 15485 15487 1606 15501 15502
+ 1540 1432
+ 1540 0
= 15504 15505
refl 15504
law 15507
subst 15506 1432 314 3414 15508
= 15482 7321
= 15481 1426
spec 3 1535 2483
refl 15481
law 15513
subst 15511 15480 1535 15512 15514
refl 15482
law 15516
subst 15510 15481 1540 15515 15517
subst 15483 15504 15484 15509 15518
subst 15483 15484 1606 15503 15519
+ 1546 7333
+ 15481 222
= 15521 15522
+ 1540 8
+ 15524 7333
+ 15481 11
= 15525 15526
all 15527
+ 15524 1416
+ 1535 20
* 314 15530
+ 15531 11
= 15529 15532
all 15533
all 15534
spec 1424 1535 2483
spec 15535 1 15536
spec 15528 57 15537
spec 15523 57 15538
subst 15479 15482 1606 15520 15539
+ 1546 0
= 1604 15541
refl 1604
law 15543
subst 15542 57 7284 7374 15544
= 1604 1410
subst 15546 1546 1546 3211 15544
subst 15477 1604 15478 15545 15547
subst 15477 15478 1606 15540 15548
mp 1607 15476 15549
intro 15550
= 1600 0
+ 1535 7284
= 15553 0
+ 1524 1
* 314 15555
+ 15556 1432
= 15557 0
+ 1529 314
= 15559 0
* 314 1596
+ 15561 1
= 15562 0
subst 7098 1602 1602 7101 7101
= 1602 7107
subst 15565 1 1 3280 7101
= 15562 2
= 15561 1426
refl 15561
law 15569
subst 15568 1596 1598 2483 15570
refl 15562
law 15572
subst 15567 15561 1601 15571 15573
subst 15563 1602 1602 15566 15574
subst 15563 1602 1602 15564 15575
spec 1430 1524 2483
subst 15560 15562 1602 15576 15577
+ 1529 1432
+ 1529 0
= 15579 15580
refl 15579
law 15582
subst 15581 1432 314 3414 15583
= 15557 7321
= 15556 1426
spec 3 1524 2483
refl 15556
law 15588
subst 15586 15555 1524 15587 15589
refl 15557
law 15591
subst 15585 15556 1529 15590 15592
subst 15558 15579 15559 15584 15593
subst 15558 15559 1602 15578 15594
+ 1535 7333
+ 15556 222
= 15596 15597
+ 1529 8
+ 15599 7333
+ 15556 11
= 15600 15601
all 15602
+ 15599 1416
+ 1524 20
* 314 15605
+ 15606 11
= 15604 15607
all 15608
all 15609
spec 1424 1524 2483
spec 15610 1 15611
spec 15603 57 15612
spec 15598 57 15613
subst 15554 15557 1602 15595 15614
+ 1535 0
= 1600 15616
refl 1600
law 15618
subst 15617 57 7284 7374 15619
= 1600 1410
subst 15621 1535 1535 3196 15619
subst 15552 1600 15553 15620 15622
subst 15552 15553 1602 15615 15623
mp 1603 15551 15624
intro 15625
= 1596 0
+ 1524 7284
= 15628 0
+ 1513 1
* 314 15630
+ 15631 1432
= 15632 0
+ 1518 314
= 15634 0
* 314 1592
+ 15636 1
= 15637 0
subst 7151 1598 1598 7154 7154
= 1598 7160
subst 15640 1 1 3280 7154
= 15637 2
= 15636 1426
refl 15636
law 15644
subst 15643 1592 1594 2483 15645
refl 15637
law 15647
subst 15642 15636 1597 15646 15648
subst 15638 1598 1598 15641 15649
subst 15638 1598 1598 15639 15650
spec 1430 1513 2483
subst 15635 15637 1598 15651 15652
+ 1518 1432
+ 1518 0
= 15654 15655
refl 15654
law 15657
subst 15656 1432 314 3414 15658
= 15632 7321
= 15631 1426
spec 3 1513 2483
refl 15631
law 15663
subst 15661 15630 1513 15662 15664
refl 15632
law 15666
subst 15660 15631 1518 15665 15667
subst 15633 15654 15634 15659 15668
subst 15633 15634 1598 15653 15669
+ 1524 7333
+ 15631 222
= 15671 15672
+ 1518 8
+ 15674 7333
+ 15631 11
= 15675 15676
all 15677
+ 15674 1416
+ 1513 20
* 314 15680
+ 15681 11
= 15679 15682
all 15683
all 15684
spec 1424 1513 2483
spec 15685 1 15686
spec 15678 57 15687
spec 15673 57 15688
subst 15629 15632 1598 15670 15689
+ 1524 0
= 1596 15691
refl 1596
law 15693
subst 15692 57 7284 7374 15694
= 1596 1410
subst 15696 1524 1524 3181 15694
subst 15627 1596 15628 15695 15697
subst 15627 15628 1598 15690 15698
mp 1599 15626 15699
intro 15700
= 1592 0
+ 1513 7284
= 15703 0
+ 1502 1
* 314 15705
+ 15706 1432
= 15707 0
+ 1507 314
= 15709 0
* 314 1588
+ 15711 1
= 15712 0
subst 7205 1594 1594 7208 7208
= 1594 7214
subst 15715 1 1 3280 7208
= 15712 2
= 15711 1426
refl 15711
law 15719
subst 15718 1588 1590 2483 15720
refl 15712
law 15722
subst 15717 15711 1593 15721 15723
subst 15713 1594 1594 15716 15724
subst 15713 1594 1594 15714 15725
spec 1430 1502 2483
subst 15710 15712 1594 15726 15727
+ 1507 1432
+ 1507 0
= 15729 15730
refl 15729
law 15732
subst 15731 1432 314 3414 15733
= 15707 7321
= 15706 1426
spec 3 1502 2483
refl 15706
law 15738
subst 15736 15705 1502 15737 15739
refl 15707
law 15741
subst 15735 15706 1507 15740 15742
subst 15708 15729 15709 15734 15743
subst 15708 15709 1594 15728 15744
+ 1513 7333
+ 15706 222
= 15746 15747
+ 1507 8
+ 15749 7333
+ 15706 11
= 15750 15751
all 15752
+ 15749 1416
+ 1502 20
* 314 15755
+ 15756 11
= 15754 15757
all 15758
all 15759
spec 1424 1502 2483
spec 15760 1 15761
spec 15753 57 15762
spec 15748 57 15763
subst 15704 15707 1594 15745 15764
+ 1513 0
= 1592 15766
refl 1592
law 15768
subst 15767 57 7284 7374 15769
= 1592 1410
subst 15771 1513 1513 3166 15769
subst 15702 1592 15703 15770 15772
subst 15702 15703 1594 15765 15773
mp 1595 15701 15774
intro 15775
= 1588 0
+ 1502 7284
= 15778 0
+ 1491 1
* 314 15780
+ 15781 1432
= 15782 0
+ 1496 314
= 15784 0
* 314 1584
+ 15786 1
= 15787 0
= 0 1590
refl 1590
law 15790
subst 15789 1590 1590 15791 15791
+ 1589 0
= 1590 15793
subst 15794 1 1 3280 15791
= 15787 2
= 15786 1426
refl 15786
law 15798
subst 15797 1584 1586 2483 15799
refl 15787
law 15801
subst 15796 15786 1589 15800 15802
subst 15788 1590 1590 15795 15803
subst 15788 1590 1590 15792 15804
spec 1430 1491 2483
subst 15785 15787 1590 15805 15806
+ 1496 1432
= 15808 7300
refl 15808
law 15810
subst 15809 1432 314 3414 15811
= 15782 7321
= 15781 1426
spec 3 1491 2483
refl 15781
law 15816
subst 15814 15780 1491 15815 15817
refl 15782
law 15819
subst 15813 15781 1496 15818 15820
subst 15783 15808 15784 15812 15821
subst 15783 15784 1590 15807 15822
+ 1502 7333
+ 15781 222
= 15824 15825
+ 1496 8
+ 15827 7333
+ 15781 11
= 15828 15829
all 15830
+ 15827 1416
+ 1491 20
* 314 15833
+ 15834 11
= 15832 15835
all 15836
all 15837
spec 1424 1491 2483
spec 15838 1 15839
spec 15831 57 15840
spec 15826 57 15841
subst 15779 15782 1590 15823 15842
+ 1502 0
= 1588 15844
refl 1588
law 15846
subst 15845 57 7284 7374 15847
= 1588 1410
subst 15849 1502 1502 3151 15847
subst 15777 1588 15778 15848 15850
subst 15777 15778 1590 15843 15851
mp 1591 15776 15852
intro 15853
= 1584 0
+ 1491 7284
= 15856 0
+ 1480 1
* 314 15858
+ 15859 1432
= 15860 0
+ 1485 314
= 15862 0
* 314 1580
+ 15864 1
= 15865 0
= 0 1586
subst 15867 1586 1586 6972 6972
= 1586 6956
subst 15869 1 1 3280 6972
= 15865 2
= 15864 1426
refl 15864
law 15873
subst 15872 1580 1582 2483 15874
refl 15865
law 15876
subst 15871 15864 1585 15875 15877
subst 15866 1586 1586 15870 15878
subst 15866 1586 1586 15868 15879
spec 1430 1480 2483
subst 15863 15865 1586 15880 15881
+ 1485 1432
= 15883 11655
refl 15883
law 15885
subst 15884 1432 314 3414 15886
= 15860 7321
= 15859 1426
spec 3 1480 2483
refl 15859
law 15891
subst 15889 15858 1480 15890 15892
refl 15860
law 15894
subst 15888 15859 1485 15893 15895
subst 15861 15883 15862 15887 15896
subst 15861 15862 1586 15882 15897
+ 1491 7333
+ 15859 222
= 15899 15900
+ 1485 8
+ 15902 7333
+ 15859 11
= 15903 15904
all 15905
+ 15902 1416
+ 1480 20
* 314 15908
+ 15909 11
= 15907 15910
all 15911
all 15912
spec 1424 1480 2483
spec 15913 1 15914
spec 15906 57 15915
spec 15901 57 15916
subst 15857 15860 1586 15898 15917
+ 1491 0
= 1584 15919
refl 1584
law 15921
subst 15920 57 7284 7374 15922
= 1584 1410
subst 15924 1491 1491 3136 15922
subst 15855 1584 15856 15923 15925
subst 15855 15856 1586 15918 15926
mp 1587 15854 15927
intro 15928
= 1580 0
+ 1480 7284
= 15931 0
+ 1469 1
* 314 15933
+ 15934 1432
= 15935 0
+ 1474 314
= 15937 0
* 314 1576
+ 15939 1
= 15940 0
= 0 1582
subst 15942 1582 1582 7025 7025
= 1582 7016
subst 15944 1 1 3280 7025
= 15940 2
= 15939 1426
refl 15939
law 15948
subst 15947 1576 1578 2483 15949
refl 15940
law 15951
subst 15946 15939 1581 15950 15952
subst 15941 1582 1582 15945 15953
subst 15941 1582 1582 15943 15954
spec 1430 1469 2483
subst 15938 15940 1582 15955 15956
+ 1474 1432
= 15958 13764
refl 15958
law 15960
subst 15959 1432 314 3414 15961
= 15935 7321
= 15934 1426
spec 3 1469 2483
refl 15934
law 15966
subst 15964 15933 1469 15965 15967
refl 15935
law 15969
subst 15963 15934 1474 15968 15970
subst 15936 15958 15937 15962 15971
subst 15936 15937 1582 15957 15972
+ 1480 7333
+ 15934 222
= 15974 15975
+ 1474 8
+ 15977 7333
+ 15934 11
= 15978 15979
all 15980
+ 15977 1416
+ 1469 20
* 314 15983
+ 15984 11
= 15982 15985
all 15986
all 15987
spec 1424 1469 2483
spec 15988 1 15989
spec 15981 57 15990
spec 15976 57 15991
subst 15932 15935 1582 15973 15992
+ 1480 0
= 1580 15994
refl 1580
law 15996
subst 15995 57 7284 7374 15997
= 1580 1410
subst 15999 1480 1480 3121 15997
subst 15930 1580 15931 15998 16000
subst 15930 15931 1582 15993 16001
mp 1583 15929 16002
intro 16003
= 1576 0
+ 1469 7284
= 16006 0
+ 1458 1
* 314 16008
+ 16009 1432
= 16010 0
+ 1463 314
= 16012 0
* 314 1572
+ 16014 1
= 16015 0
= 0 1578
subst 16017 1578 1578 7078 7078
= 1578 7069
subst 16019 1 1 3280 7078
= 16015 2
= 16014 1426
refl 16014
law 16023
subst 16022 1572 1574 2483 16024
refl 16015
law 16026
subst 16021 16014 1577 16025 16027
subst 16016 1578 1578 16020 16028
subst 16016 1578 1578 16018 16029
spec 1430 1458 2483
subst 16013 16015 1578 16030 16031
+ 1463 1432
= 16033 14761
refl 16033
law 16035
subst 16034 1432 314 3414 16036
= 16010 7321
= 16009 1426
spec 3 1458 2483
refl 16009
law 16041
subst 16039 16008 1458 16040 16042
refl 16010
law 16044
subst 16038 16009 1463 16043 16045
subst 16011 16033 16012 16037 16046
subst 16011 16012 1578 16032 16047
+ 1469 7333
+ 16009 222
= 16049 16050
+ 1463 8
+ 16052 7333
+ 16009 11
= 16053 16054
all 16055
+ 16052 1416
+ 1458 20
* 314 16058
+ 16059 11
= 16057 16060
all 16061
all 16062
spec 1424 1458 2483
spec 16063 1 16064
spec 16056 57 16065
spec 16051 57 16066
subst 16007 16010 1578 16048 16067
+ 1469 0
= 1576 16069
refl 1576
law 16071
subst 16070 57 7284 7374 16072
= 1576 1410
subst 16074 1469 1469 3106 16072
subst 16005 1576 16006 16073 16075
subst 16005 16006 1578 16068 16076
mp 1579 16004 16077
intro 16078
= 1572 0
+ 1458 7284
= 16081 0
+ 1438 1
* 314 16083
+ 16084 1432
= 16085 0
+ 1452 314
= 16087 0
* 314 1570
+ 16089 1
= 16090 0
= 0 1574
subst 16092 1574 1574 7131 7131
= 1574 7122
subst 16094 1 1 3280 7131
= 16090 2
= 16089 1426
refl 16089
law 16098
subst 16097 1570 1450 2483 16099
refl 16090
law 16101
subst 16096 16089 1573 16100 16102
subst 16091 1574 1574 16095 16103
subst 16091 1574 1574 16093 16104
spec 1430 1438 2483
subst 16088 16090 1574 16105 16106
+ 1452 1432
= 16108 15202
refl 16108
law 16110
subst 16109 1432 314 3414 16111
= 16085 7321
= 16084 1426
spec 3 1438 2483
refl 16084
law 16116
subst 16114 16083 1438 16115 16117
refl 16085
law 16119
subst 16113 16084 1452 16118 16120
subst 16086 16108 16087 16112 16121
subst 16086 16087 1574 16107 16122
+ 1458 7333
+ 16084 222
= 16124 16125
+ 1452 8
+ 16127 7333
+ 16084 11
= 16128 16129
all 16130
+ 16127 1416
+ 1438 20
* 314 16133
+ 16134 11
= 16132 16135
all 16136
all 16137
spec 1424 1438 2483
spec 16138 1 16139
spec 16131 57 16140
spec 16126 57 16141
subst 16082 16085 1574 16123 16142
+ 1458 0
= 1572 16144
refl 1572
law 16146
subst 16145 57 7284 7374 16147
= 1572 1410
subst 16149 1458 1458 3091 16147
subst 16080 1572 16081 16148 16150
subst 16080 16081 1574 16143 16151
mp 1575 16079 16152
intro 16153
= 1570 0
+ 1438 7284
= 16156 0
* 314 2736
+ 16158 1432
= 16159 0
+ 1433 314
= 16161 0
* 314 1432
+ 16163 1
= 16164 0
= 0 1450
subst 16166 1450 1450 7184 7184
= 1450 7175
subst 16168 1 1 3280 7184
= 16164 2
= 16163 1426
refl 16163
law 16172
subst 16171 1432 1434 2483 16173
refl 16164
law 16175
subst 16170 16163 1449 16174 16176
subst 16165 1450 1450 16169 16177
subst 16165 1450 1450 16167 16178
spec 1430 57 2483
subst 16162 16164 1450 16179 16180
+ 1433 1432
= 16182 7230
refl 16182
law 16184
subst 16183 1432 314 3414 16185
= 16159 7321
= 16158 1426
spec 3 57 2483
refl 16158
law 16190
subst 16188 2736 57 16189 16191
refl 16159
law 16193
subst 16187 16158 1433 16192 16194
subst 16160 16182 16161 16186 16195
subst 16160 16161 1450 16181 16196
+ 1438 7333
+ 16158 222
= 16198 16199
+ 1433 8
+ 16201 7333
+ 16158 11
= 16202 16203
all 16204
+ 16201 1416
+ 57 20
* 314 16207
+ 16208 11
= 16206 16209
all 16210
all 16211
spec 1424 57 2483
spec 16212 1 16213
spec 16205 57 16214
spec 16200 57 16215
subst 16157 16159 1450 16197 16216
+ 1438 0
= 1570 16218
refl 1570
law 16220
subst 16219 57 7284 7374 16221
= 1570 1410
subst 16223 1438 1438 3076 16221
subst 16155 1570 16156 16222 16224
subst 16155 16156 1450 16217 16225
mp 1571 16154 16226
intro 16227
= 1567 0
+ 1563 7284
= 16230 0
+ 1557 1
* 314 16232
+ 16233 7358
= 16234 0
= 0 1568
subst 16236 1568 1568 3241 3241
+ 1562 7358
= 16238 15356
refl 16238
law 16240
subst 16239 7358 57 7359 16241
= 16234 7410
= 16233 1426
spec 3 1557 2483
refl 16233
law 16246
subst 16244 16232 1557 16245 16247
refl 16234
law 16249
subst 16243 16233 1562 16248 16250
subst 16235 16238 1568 16242 16251
subst 16235 1568 1568 16237 16252
+ 1563 7333
+ 16233 5
= 16254 16255
+ 1562 8
+ 16257 7333
+ 16233 11
= 16258 16259
all 16260
+ 16257 1416
+ 1557 20
* 314 16263
+ 16264 11
= 16262 16265
all 16266
all 16267
spec 1424 1557 2483
spec 16268 1 16269
spec 16261 1 16270
spec 16256 57 16271
subst 16231 16234 1568 16253 16272
subst 2955 57 7284 7374 2959
= 1567 1410
refl 1563
law 16276
subst 16275 1563 1563 16277 2959
subst 16229 1567 16230 16274 16278
subst 16229 16230 1568 16273 16279
mp 1569 16228 16280
intro 16281
= 1565 0
* 314 1554
+ 16284 3063
= 16285 0
+ 1559 1434
= 16287 0
+ 1560 0
= 1561 16289
refl 1561
law 16291
subst 16290 1434 1434 7239 16292
+ 0 1434
= 16287 16294
= 0 1560
spec 3 1559 2483
refl 1560
law 16298
subst 16296 1560 1559 16297 16299
refl 16287
law 16301
subst 16295 1559 1560 16300 16302
subst 16288 1561 1561 16293 16303
subst 16288 1561 1563 2483 16304
+ 1559 3063
+ 1559 0
= 16306 16307
refl 16306
law 16309
subst 16308 3063 1434 3064 16310
+ 0 3063
= 16285 16312
= 16284 1426
refl 16284
law 16315
subst 16314 1554 1552 2483 16316
refl 16285
law 16318
subst 16313 16284 1559 16317 16319
subst 16286 16306 16287 16311 16320
subst 16286 16287 1563 16305 16321
* 1434 15430
+ 16284 2963
= 16323 16324
* 1434 1441
* 1434 8
* 314 16327
+ 16328 2963
= 16326 16329
all 16330
spec 1447 1434 2483
spec 16331 1546 16332
spec 16325 57 16333
subst 16283 16285 1563 16322 16334
subst 2964 1557 1557 3226 3231
subst 16283 1565 1563 16335 16336
mp 1566 16282 16337
intro 16338
= 1561 0
* 314 1556
+ 1 1
+ 16341 16342
= 16343 0
= 0 1563
subst 16345 1563 1563 16277 16277
+ 1562 16342
= 16347 15356
add0 1
law 16349
refl 16347
law 16351
subst 16348 16342 1 16350 16352
+ 0 16342
= 16343 16354
= 16341 1426
refl 16341
law 16357
subst 16356 1556 1557 2483 16358
refl 16343
law 16360
subst 16355 16341 1562 16359 16361
subst 16344 16347 1563 16353 16362
subst 16344 1563 1563 16346 16363
+ 1560 7230
+ 16341 5
= 16365 16366
+ 1559 8
+ 16368 7230
+ 16341 11
= 16369 16370
all 16371
+ 16368 1416
+ 1552 20
* 314 16374
+ 16375 11
= 16373 16376
all 16377
all 16378
spec 1424 1552 2483
spec 16379 57 16380
spec 16372 1 16381
spec 16367 1 16382
subst 16340 16343 1563 16364 16383
= 1561 16294
subst 16385 1560 1560 16299 16292
subst 16340 1561 1561 16293 16386
subst 16340 1561 1563 16384 16387
mp 1564 16339 16388
intro 16389
= 1556 0
+ 1552 7284
= 16392 0
+ 15406 7358
= 16394 0
= 0 1557
subst 16396 1557 1557 3226 3226
+ 1551 7358
= 16398 15430
refl 16398
law 16400
subst 16399 7358 57 7359 16401
= 16394 7410
refl 16394
law 16404
subst 16403 15406 1551 15440 16405
subst 16395 16398 1557 16402 16406
subst 16395 1557 1557 16397 16407
+ 1552 7333
+ 15406 5
= 16409 16410
spec 15453 1 15462
spec 16411 57 16412
subst 16393 16394 1557 16408 16413
subst 2967 57 7284 7374 2969
= 1556 1410
refl 1552
law 16417
subst 16416 1552 1552 16418 2969
subst 16391 1556 16392 16415 16419
subst 16391 16392 1557 16414 16420
mp 1558 16390 16421
intro 16422
= 1554 0
* 314 1543
+ 16425 3063
= 16426 0
+ 1548 1434
= 16428 0
+ 1549 0
= 1550 16430
refl 1550
law 16432
subst 16431 1434 1434 7239 16433
= 16428 16294
= 0 1549
spec 3 1548 2483
refl 1549
law 16438
subst 16436 1549 1548 16437 16439
refl 16428
law 16441
subst 16435 1548 1549 16440 16442
subst 16429 1550 1550 16434 16443
subst 16429 1550 1552 2483 16444
+ 1548 3063
+ 1548 0
= 16446 16447
refl 16446
law 16449
subst 16448 3063 1434 3064 16450
= 16426 16312
= 16425 1426
refl 16425
law 16454
subst 16453 1543 1541 2483 16455
refl 16426
law 16457
subst 16452 16425 1548 16456 16458
subst 16427 16446 16428 16451 16459
subst 16427 16428 1552 16445 16460
* 1434 15505
+ 16425 2963
= 16462 16463
spec 16331 1535 16332
spec 16464 57 16465
subst 16424 16426 1552 16461 16466
subst 2973 1546 1546 3211 3216
subst 16424 1554 1552 16467 16468
mp 1555 16423 16469
intro 16470
= 1550 0
* 314 1545
+ 16473 16342
= 16474 0
= 0 1552
subst 16476 1552 1552 16418 16418
+ 1551 16342
= 16478 15430
refl 16478
law 16480
subst 16479 16342 1 16350 16481
= 16474 16354
= 16473 1426
refl 16473
law 16485
subst 16484 1545 1546 2483 16486
refl 16474
law 16488
subst 16483 16473 1551 16487 16489
subst 16475 16478 1552 16482 16490
subst 16475 1552 1552 16477 16491
+ 1549 7230
+ 16473 5
= 16493 16494
+ 1548 8
+ 16496 7230
+ 16473 11
= 16497 16498
all 16499
+ 16496 1416
+ 1541 20
* 314 16502
+ 16503 11
= 16501 16504
all 16505
all 16506
spec 1424 1541 2483
spec 16507 57 16508
spec 16500 1 16509
spec 16495 1 16510
subst 16472 16474 1552 16492 16511
= 1550 16294
subst 16513 1549 1549 16439 16433
subst 16472 1550 1550 16434 16514
subst 16472 1550 1552 16512 16515
mp 1553 16471 16516
intro 16517
= 1545 0
+ 1541 7284
= 16520 0
+ 15481 7358
= 16522 0
= 0 1546
subst 16524 1546 1546 3211 3211
+ 1540 7358
= 16526 15505
refl 16526
law 16528
subst 16527 7358 57 7359 16529
= 16522 7410
refl 16522
law 16532
subst 16531 15481 1540 15515 16533
subst 16523 16526 1546 16530 16534
subst 16523 1546 1546 16525 16535
+ 1541 7333
+ 15481 5
= 16537 16538
spec 15528 1 15537
spec 16539 57 16540
subst 16521 16522 1546 16536 16541
subst 2976 57 7284 7374 2978
= 1545 1410
refl 1541
law 16545
subst 16544 1541 1541 16546 2978
subst 16519 1545 16520 16543 16547
subst 16519 16520 1546 16542 16548
mp 1547 16518 16549
intro 16550
= 1543 0
* 314 1532
+ 16553 3063
= 16554 0
+ 1537 1434
= 16556 0
+ 1538 0
= 1539 16558
refl 1539
law 16560
subst 16559 1434 1434 7239 16561
= 16556 16294
= 0 1538
spec 3 1537 2483
refl 1538
law 16566
subst 16564 1538 1537 16565 16567
refl 16556
law 16569
subst 16563 1537 1538 16568 16570
subst 16557 1539 1539 16562 16571
subst 16557 1539 1541 2483 16572
+ 1537 3063
+ 1537 0
= 16574 16575
refl 16574
law 16577
subst 16576 3063 1434 3064 16578
= 16554 16312
= 16553 1426
refl 16553
law 16582
subst 16581 1532 1530 2483 16583
refl 16554
law 16585
subst 16580 16553 1537 16584 16586
subst 16555 16574 16556 16579 16587
subst 16555 16556 1541 16573 16588
* 1434 15580
+ 16553 2963
= 16590 16591
spec 16331 1524 16332
spec 16592 57 16593
subst 16552 16554 1541 16589 16594
subst 2982 1535 1535 3196 3201
subst 16552 1543 1541 16595 16596
mp 1544 16551 16597
intro 16598
= 1539 0
* 314 1534
+ 16601 16342
= 16602 0
= 0 1541
subst 16604 1541 1541 16546 16546
+ 1540 16342
= 16606 15505
refl 16606
law 16608
subst 16607 16342 1 16350 16609
= 16602 16354
= 16601 1426
refl 16601
law 16613
subst 16612 1534 1535 2483 16614
refl 16602
law 16616
subst 16611 16601 1540 16615 16617
subst 16603 16606 1541 16610 16618
subst 16603 1541 1541 16605 16619
+ 1538 7230
+ 16601 5
= 16621 16622
+ 1537 8
+ 16624 7230
+ 16601 11
= 16625 16626
all 16627
+ 16624 1416
+ 1530 20
* 314 16630
+ 16631 11
= 16629 16632
all 16633
all 16634
spec 1424 1530 2483
spec 16635 57 16636
spec 16628 1 16637
spec 16623 1 16638
subst 16600 16602 1541 16620 16639
= 1539 16294
subst 16641 1538 1538 16567 16561
subst 16600 1539 1539 16562 16642
subst 16600 1539 1541 16640 16643
mp 1542 16599 16644
intro 16645
= 1534 0
+ 1530 7284
= 16648 0
+ 15556 7358
= 16650 0
= 0 1535
subst 16652 1535 1535 3196 3196
+ 1529 7358
= 16654 15580
refl 16654
law 16656
subst 16655 7358 57 7359 16657
= 16650 7410
refl 16650
law 16660
subst 16659 15556 1529 15590 16661
subst 16651 16654 1535 16658 16662
subst 16651 1535 1535 16653 16663
+ 1530 7333
+ 15556 5
= 16665 16666
spec 15603 1 15612
spec 16667 57 16668
subst 16649 16650 1535 16664 16669
subst 2985 57 7284 7374 2987
= 1534 1410
refl 1530
law 16673
subst 16672 1530 1530 16674 2987
subst 16647 1534 16648 16671 16675
subst 16647 16648 1535 16670 16676
mp 1536 16646 16677
intro 16678
= 1532 0
* 314 1521
+ 16681 3063
= 16682 0
+ 1526 1434
= 16684 0
+ 1527 0
= 1528 16686
refl 1528
law 16688
subst 16687 1434 1434 7239 16689
= 16684 16294
= 0 1527
spec 3 1526 2483
refl 1527
law 16694
subst 16692 1527 1526 16693 16695
refl 16684
law 16697
subst 16691 1526 1527 16696 16698
subst 16685 1528 1528 16690 16699
subst 16685 1528 1530 2483 16700
+ 1526 3063
+ 1526 0
= 16702 16703
refl 16702
law 16705
subst 16704 3063 1434 3064 16706
= 16682 16312
= 16681 1426
refl 16681
law 16710
subst 16709 1521 1519 2483 16711
refl 16682
law 16713
subst 16708 16681 1526 16712 16714
subst 16683 16702 16684 16707 16715
subst 16683 16684 1530 16701 16716
* 1434 15655
+ 16681 2963
= 16718 16719
spec 16331 1513 16332
spec 16720 57 16721
subst 16680 16682 1530 16717 16722
subst 2991 1524 1524 3181 3186
subst 16680 1532 1530 16723 16724
mp 1533 16679 16725
intro 16726
= 1528 0
* 314 1523
+ 16729 16342
= 16730 0
= 0 1530
subst 16732 1530 1530 16674 16674
+ 1529 16342
= 16734 15580
refl 16734
law 16736
subst 16735 16342 1 16350 16737
= 16730 16354
= 16729 1426
refl 16729
law 16741
subst 16740 1523 1524 2483 16742
refl 16730
law 16744
subst 16739 16729 1529 16743 16745
subst 16731 16734 1530 16738 16746
subst 16731 1530 1530 16733 16747
+ 1527 7230
+ 16729 5
= 16749 16750
+ 1526 8
+ 16752 7230
+ 16729 11
= 16753 16754
all 16755
+ 16752 1416
+ 1519 20
* 314 16758
+ 16759 11
= 16757 16760
all 16761
all 16762
spec 1424 1519 2483
spec 16763 57 16764
spec 16756 1 16765
spec 16751 1 16766
subst 16728 16730 1530 16748 16767
= 1528 16294
subst 16769 1527 1527 16695 16689
subst 16728 1528 1528 16690 16770
subst 16728 1528 1530 16768 16771
mp 1531 16727 16772
intro 16773
= 1523 0
+ 1519 7284
= 16776 0
+ 15631 7358
= 16778 0
= 0 1524
subst 16780 1524 1524 3181 3181
+ 1518 7358
= 16782 15655
refl 16782
law 16784
subst 16783 7358 57 7359 16785
= 16778 7410
refl 16778
law 16788
subst 16787 15631 1518 15665 16789
subst 16779 16782 1524 16786 16790
subst 16779 1524 1524 16781 16791
+ 1519 7333
+ 15631 5
= 16793 16794
spec 15678 1 15687
spec 16795 57 16796
subst 16777 16778 1524 16792 16797
subst 2994 57 7284 7374 2996
= 1523 1410
refl 1519
law 16801
subst 16800 1519 1519 16802 2996
subst 16775 1523 16776 16799 16803
subst 16775 16776 1524 16798 16804
mp 1525 16774 16805
intro 16806
= 1521 0
* 314 1510
+ 16809 3063
= 16810 0
+ 1515 1434
= 16812 0
+ 1516 0
= 1517 16814
refl 1517
law 16816
subst 16815 1434 1434 7239 16817
= 16812 16294
= 0 1516
spec 3 1515 2483
refl 1516
law 16822
subst 16820 1516 1515 16821 16823
refl 16812
law 16825
subst 16819 1515 1516 16824 16826
subst 16813 1517 1517 16818 16827
subst 16813 1517 1519 2483 16828
+ 1515 3063
+ 1515 0
= 16830 16831
refl 16830
law 16833
subst 16832 3063 1434 3064 16834
= 16810 16312
= 16809 1426
refl 16809
law 16838
subst 16837 1510 1508 2483 16839
refl 16810
law 16841
subst 16836 16809 1515 16840 16842
subst 16811 16830 16812 16835 16843
subst 16811 16812 1519 16829 16844
* 1434 15730
+ 16809 2963
= 16846 16847
spec 16331 1502 16332
spec 16848 57 16849
subst 16808 16810 1519 16845 16850
subst 3000 1513 1513 3166 3171
subst 16808 1521 1519 16851 16852
mp 1522 16807 16853
intro 16854
= 1517 0
* 314 1512
+ 16857 16342
= 16858 0
= 0 1519
subst 16860 1519 1519 16802 16802
+ 1518 16342
= 16862 15655
refl 16862
law 16864
subst 16863 16342 1 16350 16865
= 16858 16354
= 16857 1426
refl 16857
law 16869
subst 16868 1512 1513 2483 16870
refl 16858
law 16872
subst 16867 16857 1518 16871 16873
subst 16859 16862 1519 16866 16874
subst 16859 1519 1519 16861 16875
+ 1516 7230
+ 16857 5
= 16877 16878
+ 1515 8
+ 16880 7230
+ 16857 11
= 16881 16882
all 16883
+ 16880 1416
+ 1508 20
* 314 16886
+ 16887 11
= 16885 16888
all 16889
all 16890
spec 1424 1508 2483
spec 16891 57 16892
spec 16884 1 16893
spec 16879 1 16894
subst 16856 16858 1519 16876 16895
= 1517 16294
subst 16897 1516 1516 16823 16817
subst 16856 1517 1517 16818 16898
subst 16856 1517 1519 16896 16899
mp 1520 16855 16900
intro 16901
= 1512 0
+ 1508 7284
= 16904 0
+ 15706 7358
= 16906 0
= 0 1513
subst 16908 1513 1513 3166 3166
+ 1507 7358
= 16910 15730
refl 16910
law 16912
subst 16911 7358 57 7359 16913
= 16906 7410
refl 16906
law 16916
subst 16915 15706 1507 15740 16917
subst 16907 16910 1513 16914 16918
subst 16907 1513 1513 16909 16919
+ 1508 7333
+ 15706 5
= 16921 16922
spec 15753 1 15762
spec 16923 57 16924
subst 16905 16906 1513 16920 16925
subst 3003 57 7284 7374 3005
= 1512 1410
refl 1508
law 16929
subst 16928 1508 1508 16930 3005
subst 16903 1512 16904 16927 16931
subst 16903 16904 1513 16926 16932
mp 1514 16902 16933
intro 16934
= 1510 0
* 314 1499
+ 16937 3063
= 16938 0
+ 1504 1434
= 16940 0
+ 1505 0
= 1506 16942
refl 1506
law 16944
subst 16943 1434 1434 7239 16945
= 16940 16294
= 0 1505
spec 3 1504 2483
refl 1505
law 16950
subst 16948 1505 1504 16949 16951
refl 16940
law 16953
subst 16947 1504 1505 16952 16954
subst 16941 1506 1506 16946 16955
subst 16941 1506 1508 2483 16956
+ 1504 3063
+ 1504 0
= 16958 16959
refl 16958
law 16961
subst 16960 3063 1434 3064 16962
= 16938 16312
= 16937 1426
refl 16937
law 16966
subst 16965 1499 1497 2483 16967
refl 16938
law 16969
subst 16964 16937 1504 16968 16970
subst 16939 16958 16940 16963 16971
subst 16939 16940 1508 16957 16972
* 1434 7300
+ 16937 2963
= 16974 16975
spec 16331 1491 16332
spec 16976 57 16977
subst 16936 16938 1508 16973 16978
subst 3009 1502 1502 3151 3156
subst 16936 1510 1508 16979 16980
mp 1511 16935 16981
intro 16982
= 1506 0
* 314 1501
+ 16985 16342
= 16986 0
= 0 1508
subst 16988 1508 1508 16930 16930
+ 1507 16342
= 16990 15730
refl 16990
law 16992
subst 16991 16342 1 16350 16993
= 16986 16354
= 16985 1426
refl 16985
law 16997
subst 16996 1501 1502 2483 16998
refl 16986
law 17000
subst 16995 16985 1507 16999 17001
subst 16987 16990 1508 16994 17002
subst 16987 1508 1508 16989 17003
+ 1505 7230
+ 16985 5
= 17005 17006
+ 1504 8
+ 17008 7230
+ 16985 11
= 17009 17010
all 17011
+ 17008 1416
+ 1497 20
* 314 17014
+ 17015 11
= 17013 17016
all 17017
all 17018
spec 1424 1497 2483
spec 17019 57 17020
spec 17012 1 17021
spec 17007 1 17022
subst 16984 16986 1508 17004 17023
= 1506 16294
subst 17025 1505 1505 16951 16945
subst 16984 1506 1506 16946 17026
subst 16984 1506 1508 17024 17027
mp 1509 16983 17028
intro 17029
= 1501 0
+ 1497 7284
= 17032 0
+ 15781 7358
= 17034 0
= 0 1502
subst 17036 1502 1502 3151 3151
+ 1496 7358
= 17038 7300
refl 17038
law 17040
subst 17039 7358 57 7359 17041
= 17034 7410
refl 17034
law 17044
subst 17043 15781 1496 15818 17045
subst 17035 17038 1502 17042 17046
subst 17035 1502 1502 17037 17047
+ 1497 7333
+ 15781 5
= 17049 17050
spec 15831 1 15840
spec 17051 57 17052
subst 17033 17034 1502 17048 17053
subst 3012 57 7284 7374 3014
= 1501 1410
subst 17056 1497 1497 7298 3014
subst 17031 1501 17032 17055 17057
subst 17031 17032 1502 17054 17058
mp 1503 17030 17059
intro 17060
= 1499 0
* 314 1488
+ 17063 3063
= 17064 0
+ 1493 1434
= 17066 0
= 1495 7423
refl 1495
law 17069
subst 17068 1434 1434 7239 17070
= 17066 16294
spec 3 1493 2483
subst 7460 1494 1493 17073 7430
refl 17066
law 17075
subst 17072 1493 1494 17074 17076
subst 17067 1495 1495 17071 17077
subst 17067 1495 1497 2483 17078
+ 1493 3063
= 17080 7316
refl 17080
law 17082
subst 17081 3063 1434 3064 17083
= 17064 16312
= 17063 1426
refl 17063
law 17087
subst 17086 1488 1486 2483 17088
refl 17064
law 17090
subst 17085 17063 1493 17089 17091
subst 17065 17080 17066 17084 17092
subst 17065 17066 1497 17079 17093
* 1434 11655
+ 17063 2963
= 17095 17096
spec 16331 1480 16332
spec 17097 57 17098
subst 17062 17064 1497 17094 17099
subst 3018 1491 1491 3136 3141
subst 17062 1499 1497 17100 17101
mp 1500 17061 17102
intro 17103
= 1495 0
+ 7293 16342
= 17106 0
+ 1496 16342
= 17108 7300
refl 17108
law 17110
subst 17109 16342 1 16350 17111
= 17106 16354
refl 17106
law 17114
subst 17113 7293 1496 7307 17115
subst 17107 17108 1497 17112 17116
subst 17107 1497 1497 7299 17117
+ 1494 7230
+ 7293 5
= 17119 17120
+ 7337 7230
+ 7293 11
= 17122 17123
all 17124
spec 7348 57 7349
spec 17125 1 17126
spec 17121 1 17127
subst 17105 17106 1497 17118 17128
= 1495 16294
subst 17130 1494 1494 7430 17070
subst 17105 1495 1495 17071 17131
subst 17105 1495 1497 17129 17132
mp 1498 17104 17133
intro 17134
= 1490 0
+ 1486 7284
= 17137 0
+ 15859 7358
= 17139 0
= 0 1491
subst 17141 1491 1491 3136 3136
+ 1485 7358
= 17143 11655
refl 17143
law 17145
subst 17144 7358 57 7359 17146
= 17139 7410
refl 17139
law 17149
subst 17148 15859 1485 15893 17150
subst 17140 17143 1491 17147 17151
subst 17140 1491 1491 17142 17152
+ 1486 7333
+ 15859 5
= 17154 17155
spec 15906 1 15915
spec 17156 57 17157
subst 17138 17139 1491 17153 17158
subst 3021 57 7284 7374 3023
= 1490 1410
subst 17161 1486 1486 11653 3023
subst 17136 1490 17137 17160 17162
subst 17136 17137 1491 17159 17163
mp 1492 17135 17164
intro 17165
= 1488 0
* 314 1477
+ 17168 3063
= 17169 0
+ 1482 1434
= 17171 0
= 1484 11756
refl 1484
law 17174
subst 17173 1434 1434 7239 17175
= 17171 16294
spec 3 1482 2483
subst 11793 1483 1482 17178 11763
refl 17171
law 17180
subst 17177 1482 1483 17179 17181
subst 17172 1484 1484 17176 17182
subst 17172 1484 1486 2483 17183
+ 1482 3063
= 17185 11671
refl 17185
law 17187
subst 17186 3063 1434 3064 17188
= 17169 16312
= 17168 1426
refl 17168
law 17192
subst 17191 1477 1475 2483 17193
refl 17169
law 17195
subst 17190 17168 1482 17194 17196
subst 17170 17185 17171 17189 17197
subst 17170 17171 1486 17184 17198
* 1434 13764
+ 17168 2963
= 17200 17201
spec 16331 1469 16332
spec 17202 57 17203
subst 17167 17169 1486 17199 17204
subst 3027 1480 1480 3121 3126
subst 17167 1488 1486 17205 17206
mp 1489 17166 17207
intro 17208
= 1484 0
+ 11648 16342
= 17211 0
+ 1485 16342
= 17213 11655
refl 17213
law 17215
subst 17214 16342 1 16350 17216
= 17211 16354
refl 17211
law 17219
subst 17218 11648 1485 11662 17220
subst 17212 17213 1486 17217 17221
subst 17212 1486 1486 11654 17222
+ 1483 7230
+ 11648 5
= 17224 17225
+ 11690 7230
+ 11648 11
= 17227 17228
all 17229
spec 11701 57 11702
spec 17230 1 17231
spec 17226 1 17232
subst 17210 17211 1486 17223 17233
= 1484 16294
subst 17235 1483 1483 11763 17175
subst 17210 1484 1484 17176 17236
subst 17210 1484 1486 17234 17237
mp 1487 17209 17238
intro 17239
= 1479 0
+ 1475 7284
= 17242 0
+ 15934 7358
= 17244 0
= 0 1480
subst 17246 1480 1480 3121 3121
+ 1474 7358
= 17248 13764
refl 17248
law 17250
subst 17249 7358 57 7359 17251
= 17244 7410
refl 17244
law 17254
subst 17253 15934 1474 15968 17255
subst 17245 17248 1480 17252 17256
subst 17245 1480 1480 17247 17257
+ 1475 7333
+ 15934 5
= 17259 17260
spec 15981 1 15990
spec 17261 57 17262
subst 17243 17244 1480 17258 17263
subst 3030 57 7284 7374 3032
= 1479 1410
subst 17266 1475 1475 13762 3032
subst 17241 1479 17242 17265 17267
subst 17241 17242 1480 17264 17268
mp 1481 17240 17269
intro 17270
= 1477 0
* 314 1466
+ 17273 3063
= 17274 0
+ 1471 1434
= 17276 0
= 1473 13865
refl 1473
law 17279
subst 17278 1434 1434 7239 17280
= 17276 16294
spec 3 1471 2483
subst 13902 1472 1471 17283 13872
refl 17276
law 17285
subst 17282 1471 1472 17284 17286
subst 17277 1473 1473 17281 17287
subst 17277 1473 1475 2483 17288
+ 1471 3063
= 17290 13780
refl 17290
law 17292
subst 17291 3063 1434 3064 17293
= 17274 16312
= 17273 1426
refl 17273
law 17297
subst 17296 1466 1464 2483 17298
refl 17274
law 17300
subst 17295 17273 1471 17299 17301
subst 17275 17290 17276 17294 17302
subst 17275 17276 1475 17289 17303
* 1434 14761
+ 17273 2963
= 17305 17306
spec 16331 1458 16332
spec 17307 57 17308
subst 17272 17274 1475 17304 17309
subst 3036 1469 1469 3106 3111
subst 17272 1477 1475 17310 17311
mp 1478 17271 17312
intro 17313
= 1473 0
+ 13757 16342
= 17316 0
+ 1474 16342
= 17318 13764
refl 17318
law 17320
subst 17319 16342 1 16350 17321
= 17316 16354
refl 17316
law 17324
subst 17323 13757 1474 13771 17325
subst 17317 17318 1475 17322 17326
subst 17317 1475 1475 13763 17327
+ 1472 7230
+ 13757 5
= 17329 17330
+ 13799 7230
+ 13757 11
= 17332 17333
all 17334
spec 13810 57 13811
spec 17335 1 17336
spec 17331 1 17337
subst 17315 17316 1475 17328 17338
= 1473 16294
subst 17340 1472 1472 13872 17280
subst 17315 1473 1473 17281 17341
subst 17315 1473 1475 17339 17342
mp 1476 17314 17343
intro 17344
= 1468 0
+ 1464 7284
= 17347 0
+ 16009 7358
= 17349 0
= 0 1469
subst 17351 1469 1469 3106 3106
+ 1463 7358
= 17353 14761
refl 17353
law 17355
subst 17354 7358 57 7359 17356
= 17349 7410
refl 17349
law 17359
subst 17358 16009 1463 16043 17360
subst 17350 17353 1469 17357 17361
subst 17350 1469 1469 17352 17362
+ 1464 7333
+ 16009 5
= 17364 17365
spec 16056 1 16065
spec 17366 57 17367
subst 17348 17349 1469 17363 17368
subst 3039 57 7284 7374 3041
= 1468 1410
subst 17371 1464 1464 14759 3041
subst 17346 1468 17347 17370 17372
subst 17346 17347 1469 17369 17373
mp 1470 17345 17374
intro 17375
= 1466 0
* 314 1455
+ 17378 3063
= 17379 0
+ 1460 1434
= 17381 0
= 1462 14862
refl 1462
law 17384
subst 17383 1434 1434 7239 17385
= 17381 16294
spec 3 1460 2483
subst 14899 1461 1460 17388 14869
refl 17381
law 17390
subst 17387 1460 1461 17389 17391
subst 17382 1462 1462 17386 17392
subst 17382 1462 1464 2483 17393
+ 1460 3063
= 17395 14777
refl 17395
law 17397
subst 17396 3063 1434 3064 17398
= 17379 16312
= 17378 1426
refl 17378
law 17402
subst 17401 1455 1453 2483 17403
refl 17379
law 17405
subst 17400 17378 1460 17404 17406
subst 17380 17395 17381 17399 17407
subst 17380 17381 1464 17394 17408
* 1434 15202
+ 17378 2963
= 17410 17411
spec 16331 1438 16332
spec 17412 57 17413
subst 17377 17379 1464 17409 17414
subst 3045 1458 1458 3091 3096
subst 17377 1466 1464 17415 17416
mp 1467 17376 17417
intro 17418
= 1462 0
+ 14754 16342
= 17421 0
+ 1463 16342
= 17423 14761
refl 17423
law 17425
subst 17424 16342 1 16350 17426
= 17421 16354
refl 17421
law 17429
subst 17428 14754 1463 14768 17430
subst 17422 17423 1464 17427 17431
subst 17422 1464 1464 14760 17432
+ 1461 7230
+ 14754 5
= 17434 17435
+ 14796 7230
+ 14754 11
= 17437 17438
all 17439
spec 14807 57 14808
spec 17440 1 17441
spec 17436 1 17442
subst 17420 17421 1464 17433 17443
= 1462 16294
subst 17445 1461 1461 14869 17385
subst 17420 1462 1462 17386 17446
subst 17420 1462 1464 17444 17447
mp 1465 17419 17448
intro 17449
= 1457 0
+ 1453 7284
= 17452 0
+ 16084 7358
= 17454 0
= 0 1458
subst 17456 1458 1458 3091 3091
+ 1452 7358
= 17458 15202
refl 17458
law 17460
subst 17459 7358 57 7359 17461
= 17454 7410
refl 17454
law 17464
subst 17463 16084 1452 16118 17465
subst 17455 17458 1458 17462 17466
subst 17455 1458 1458 17457 17467
+ 1453 7333
+ 16084 5
= 17469 17470
spec 16131 1 16140
spec 17471 57 17472
subst 17453 17454 1458 17468 17473
subst 3048 57 7284 7374 3050
= 1457 1410
subst 17476 1453 1453 15200 3050
subst 17451 1457 17452 17475 17477
subst 17451 17452 1458 17474 17478
mp 1459 17450 17479
intro 17480
= 1455 0
* 314 3063
+ 17483 3063
= 17484 0
+ 1449 1434
= 17486 0
= 1451 15302
refl 1451
law 17489
subst 17488 1434 1434 7239 17490
= 17486 16294
spec 3 1449 2483
subst 16166 1450 1449 17493 7184
refl 17486
law 17495
subst 17492 1449 1450 17494 17496
subst 17487 1451 1451 17491 17497
subst 17487 1451 1453 2483 17498
+ 1449 3063
= 17500 7175
refl 17500
law 17502
subst 17501 3063 1434 3064 17503
= 17484 16312
= 17483 1426
refl 17483
law 17507
subst 17506 3063 1434 3064 17508
refl 17484
law 17510
subst 17505 17483 1449 17509 17511
subst 17485 17500 17486 17504 17512
subst 17485 17486 1453 17499 17513
* 1434 7230
+ 17483 2963
= 17515 17516
spec 16331 57 16332
spec 17517 57 17518
subst 17482 17484 1453 17514 17519
subst 3054 1438 1438 3076 3081
subst 17482 1455 1453 17520 17521
mp 1456 17481 17522
intro 17523
= 1451 0
+ 15195 16342
= 17526 0
+ 1452 16342
= 17528 15202
refl 17528
law 17530
subst 17529 16342 1 16350 17531
= 17526 16354
refl 17526
law 17534
subst 17533 15195 1452 15209 17535
subst 17527 17528 1453 17532 17536
subst 17527 1453 1453 15201 17537
+ 1450 7230
+ 15195 5
= 17539 17540
+ 15236 7230
+ 15195 11
= 17542 17543
all 17544
spec 15247 57 15248
spec 17545 1 17546
spec 17541 1 17547
subst 17525 17526 1453 17538 17548
= 1451 16294
subst 17550 1450 1450 7184 17490
subst 17525 1451 1451 17491 17551
subst 17525 1451 1453 17549 17552
mp 1454 17524 17553
intro 17554
+ 1415 8
* 118 17556
= 17557 0
+ 1357 1357
+ 4280 17559
* 314 282
+ 17561 154
= 0 17562
= 17562 0
+ 17559 4280
* 20 118
+ 17566 17566
+ 17567 447
= 17568 0
+ 4280 1357
+ 1357 17570
+ 447 0
+ 17566 17572
+ 17566 0
+ 447 17574
= 17573 17575
* 118 133
+ 17577 11
+ 17577 0
+ 8 17579
= 17578 17580
all 17581
spec 37 1357 2483
spec 17582 4280 17583
spec 17576 1357 17584
+ 1357 4280
+ 1357 17586
+ 17566 447
+ 17566 17588
= 17589 17574
+ 0 17566
= 17574 17591
spec 18 1357 2483
spec 17592 4280 17593
refl 17587
law 17595
subst 17590 17586 17570 17594 17596
+ 17567 0
+ 17566 17574
= 17598 17599
+ 17577 8
+ 17601 0
= 17602 17578
all 17603
spec 26 1357 2483
spec 17604 1357 17605
spec 17600 4280 17606
subst 17569 17587 17571 17597 17607
subst 17569 17571 17560 17585 17608
+ 17559 76
+ 17567 154
= 17611 17598
= 939 855
spec 72 20 2483
spec 17613 0 17614
refl 17610
law 17616
subst 17612 76 4280 17615 17617
+ 0 154
= 17562 17619
= 17561 0
* 1432 1357
* 1432 17566
= 17623 0
* 57 1357
+ 17625 17625
* 57 17566
+ 17627 17627
= 17628 0
+ 1357 17625
+ 17566 17627
= 17631 17574
spec 62 1357 2483
refl 17630
law 17634
subst 17632 17625 1357 17633 17635
+ 0 17627
= 17628 17637
refl 17626
law 17639
subst 17638 17625 1357 17633 17640
subst 17629 17630 17559 17636 17641
spec 3666 1357 3672
subst 17624 17626 17559 17642 17643
* 1432 75
* 1432 282
= 17646 3664
spec 17613 8 17614
refl 17645
law 17649
subst 17647 75 1357 17648 17650
* 0 282
= 17561 17652
refl 1443
law 17654
subst 17653 314 1432 2749 17655
subst 17621 17645 17622 17651 17656
subst 17621 17622 17559 17644 17657
refl 1444
law 17659
subst 17620 1443 17559 17658 17660
subst 17564 17610 17565 17618 17661
subst 17564 17565 17560 17609 17662
subst 17563 1444 17560 17663 17660
+ 0 4246
* 20 17665
+ 8 4250
* 118 17667
= 17668 0
+ 76 4433
* 118 4250
+ 154 17671
= 17672 0
+ 4280 4433
+ 447 17671
= 17675 17572
= 17671 0
+ 282 282
= 17678 0
+ 17566 282
= 17680 17574
refl 4278
law 17682
subst 17681 75 1357 17648 17683
+ 0 282
= 17678 17685
refl 4275
law 17687
subst 17686 75 1357 17648 17688
subst 17679 4278 17559 17684 17689
* 118 28
+ 282 939
= 17691 17692
* 133 11
+ 2412 4590
= 17694 17695
all 17696
spec 80 20 2483
spec 17697 8 17698
spec 17693 8 17699
subst 17677 4275 17559 17690 17700
refl 17674
law 17702
subst 17676 4433 17559 17701 17703
+ 0 17671
= 17672 17705
refl 17670
law 17707
subst 17706 76 4280 17615 17708
subst 17673 17674 17560 17704 17709
spec 17697 0 17698
spec 4442 4246 17711
subst 17669 17670 17560 17710 17712
= 17557 939
= 17556 0
+ 4246 0
+ 4250 8
= 17717 0
+ 8 16
+ 118 11
+ 8 119
= 17720 17721
all 17722
spec 37 8 2483
spec 17723 0 17724
spec 35 8 17725
+ 8 11
+ 20 21
= 17728 28
= 28 45
spec 18 8 2483
spec 17730 0 17731
refl 17727
law 17733
subst 17729 11 16 17732 17734
+ 4250 0
+ 20 28
= 17736 17737
= 165 17720
all 17739
spec 26 8 2483
spec 17740 8 17741
spec 17738 0 17742
subst 17718 17727 17719 17735 17743
subst 17718 17719 17665 17726 17744
= 17556 16
= 1415 0
= 1415 4280
refl 1440
law 17749
subst 17748 314 1432 2749 17750
subst 17747 4349 4246 4375 17751
refl 1441
law 17753
subst 17746 1440 4246 17752 17754
subst 17715 17716 17665 17745 17755
refl 1442
law 17757
subst 17714 1441 17665 17756 17758
subst 17558 17666 17560 17713 17759
subst 17558 17560 1444 17664 17760
gen 17761
gen 17762
gen 17763
mp 1448 17555 17764
intro 17765
= 1437 0
+ 1434 7284
= 17768 0
+ 16158 7358
= 17770 0
= 0 1438
subst 17772 1438 1438 3076 3076
+ 1433 7358
= 17774 7230
refl 17774
law 17776
subst 17775 7358 57 7359 17777
= 17770 7410
refl 17770
law 17780
subst 17779 16158 1433 16192 17781
subst 17771 17774 1438 17778 17782
subst 17771 1438 1438 17773 17783
+ 1434 7333
+ 16158 5
= 17785 17786
spec 16205 1 16214
spec 17787 57 17788
subst 17769 17770 1438 17784 17789
subst 3057 57 7284 7374 3059
= 1437 1410
subst 17792 1434 1434 7239 3059
subst 17767 1437 17768 17791 17793
subst 17767 17768 1438 17790 17794
mp 1439 17766 17795
intro 17796
= 314 0
spec 1411 57 2483
subst 17798 1432 1434 2483 17799
= 314 199
subst 17801 57 57 2957 3413
subst 17798 314 1434 17800 17802
mp 1436 17797 17803
intro 17804
+ 7284 7284
= 17806 0
* 314 16342
+ 17808 1432
= 17809 0
+ 7283 314
= 17811 0
* 314 7358
+ 17813 1
= 17814 0
= 0 1434
subst 17816 1434 1434 7239 7239
= 1434 7230
subst 17818 1 1 3280 7239
= 17814 2
= 17813 1426
refl 17813
law 17822
subst 17821 7358 57 7359 17823
refl 17814
law 17825
subst 17820 17813 1433 17824 17826
subst 17815 1434 1434 17819 17827
subst 17815 1434 1434 17817 17828
spec 1430 1 2483
subst 17812 17814 1434 17829 17830
+ 7283 1432
= 17832 7333
refl 17832
law 17834
subst 17833 1432 314 3414 17835
= 17809 7321
= 17808 1426
spec 6 1 2483
refl 17808
law 17840
subst 17838 16342 1 17839 17841
refl 17809
law 17843
subst 17837 17808 7283 17842 17844
subst 17810 17832 17811 17836 17845
subst 17810 17811 1434 17831 17846
+ 7284 7333
+ 17808 222
= 17848 17849
+ 15375 7333
+ 17808 11
= 17851 17852
all 17853
spec 15386 1 15387
spec 17854 57 17855
spec 17850 57 17856
subst 17807 17809 1434 17847 17857
+ 7284 57
= 17859 15392
refl 17859
law 17861
subst 17860 57 7284 7374 17862
= 1432 1410
subst 17864 57 7284 7374 2748
subst 2735 17859 17806 17863 17865
subst 2735 17806 1434 17858 17866
mp 1435 17805 17867
intro 17868
+ 1440 314
= 17870 0
+ 57 4416
+ 57 17872
+ 8 57
* 314 17874
+ 17875 1
= 0 17876
= 17876 0
+ 17873 1
add0 17873
law 17880
= 17876 2
= 17875 0
* 1432 222
* 1432 2681
= 17885 0
+ 222 222
+ 2681 2681
= 17888 0
+ 0 222
+ 57 17890
+ 8 2681
+ 57 17892
= 17893 222
+ 8 222
= 17895 2683
spec 37 0 2483
spec 36 57 17897
spec 17896 0 17898
refl 17891
law 17900
subst 17894 17890 17872 17899 17901
spec 2685 0 2686
spec 2684 222 17903
subst 17889 17891 17873 17902 17904
+ 3644 3644
* 57 2681
+ 17907 17907
= 17908 0
+ 222 3644
+ 2681 17907
= 17911 2682
= 17907 0
+ 3629 316
= 17914 0
+ 57 61
+ 57 316
= 17917 222
spec 62 0 2483
refl 17916
law 17920
subst 17918 61 0 17919 17921
+ 0 316
= 17914 17923
refl 3645
law 17925
subst 17924 3629 57 3634 17926
subst 17915 17916 222 17922 17927
spec 3646 0 3652
subst 17913 3645 222 17928 17929
refl 17910
law 17931
subst 17912 3644 222 17930 17932
+ 0 17907
= 17908 17934
refl 17906
law 17936
subst 17935 3644 222 17930 17937
subst 17909 17910 17887 17933 17938
spec 3666 222 3672
subst 17886 17906 17887 17939 17940
subst 17886 17887 17873 17905 17941
* 1432 1410
* 1432 17874
= 17944 3664
spec 18 0 2483
spec 17 57 17946
refl 17943
law 17948
subst 17945 1410 222 17947 17949
* 0 17874
= 17875 17951
refl 1428
law 17953
subst 17952 314 1432 2749 17954
subst 17883 17943 17884 17950 17955
subst 17883 17884 17873 17942 17956
refl 1429
law 17958
subst 17882 1428 17873 17957 17959
subst 17878 17879 17873 17881 17960
subst 17877 1429 17873 17961 17959
+ 4416 1432
+ 4246 1432
= 17964 0
+ 0 2679
+ 57 2681
+ 8 17967
= 17968 0
spec 17896 222 17898
subst 17969 17891 17873 17902 17970
+ 0 7321
+ 8 1432
+ 8 17973
= 17974 11
= 17973 0
+ 57 1410
+ 57 17874
= 17978 222
refl 17977
law 17980
subst 17979 1410 222 17947 17981
spec 17896 57 17898
subst 17976 17977 2679 17982 17983
refl 17972
law 17985
subst 17975 7321 2679 17984 17986
= 17716 17727
spec 26 0 2483
spec 25 0 17989
spec 17988 1432 17990
subst 17965 17972 17966 17987 17991
subst 17965 17966 17873 17971 17992
+ 4416 314
+ 4246 314
= 17995 17716
refl 17994
law 17997
subst 17996 314 1432 2749 17998
= 17870 2768
= 1440 0
= 4349 0
= 4358 0
+ 0 61
= 4361 11
refl 18004
law 18006
subst 18005 61 0 17919 18007
= 4358 17923
refl 3665
law 18010
subst 18009 61 0 17919 18011
subst 18003 18004 4416 18008 18012
spec 3666 0 3672
subst 18002 3665 4416 18013 18014
= 1440 70
refl 1426
law 18017
subst 18016 314 1432 2749 18018
subst 18001 3664 4416 18015 18019
refl 1427
law 18021
subst 18000 1426 4416 18020 18022
subst 17871 17994 17963 17999 18023
subst 17871 17963 17873 17993 18024
subst 17871 17873 1429 17962 18025
gen 18026
mp 1431 17869 18027
intro 18028
* 314 133
+ 18030 20
+ 18031 1414
= 18032 0
+ 118 118
+ 20 18034
+ 20 18035
+ 8 18036
+ 0 18037
+ 133 118
* 314 18039
+ 18040 21
= 0 18041
= 18041 0
+ 18036 16
+ 133 133
+ 118 18045
+ 118 18046
+ 8 20
+ 18047 18048
= 18049 0
+ 8 18035
+ 0 18051
+ 20 18052
+ 20 18046
+ 8 18054
+ 118 18055
= 18056 0
+ 20 18051
+ 0 18058
+ 118 18054
+ 8 18060
= 18061 11
+ 118 28
+ 20 119
= 18063 18064
+ 133 11
+ 8 134
= 18066 18067
all 18068
spec 37 20 2483
spec 18069 8 18070
spec 18065 18035 18071
refl 18059
law 18073
subst 18062 18058 18037 18072 18074
spec 18069 0 18070
spec 17722 18051 18076
subst 18057 18059 18038 18075 18077
+ 18035 16
+ 20 18079
+ 18046 18048
+ 118 18081
= 18082 119
= 18081 0
+ 8 18034
+ 0 18085
+ 20 18086
+ 20 18045
+ 8 18088
+ 118 18089
= 18090 0
+ 20 18085
+ 0 18092
+ 118 18088
+ 8 18094
= 18095 11
spec 18065 18034 18071
refl 18093
law 18098
subst 18096 18092 18051 18097 18099
spec 17722 18085 18076
subst 18091 18093 18052 18100 18101
+ 18034 16
+ 20 18103
+ 18045 18048
+ 118 18105
= 18106 119
= 18105 0
+ 8 118
+ 0 18109
+ 118 18110
+ 20 133
+ 8 18112
+ 133 18113
= 18114 0
+ 118 18109
+ 0 18116
+ 133 18112
+ 8 18118
= 18119 11
+ 133 28
+ 20 134
= 18121 18122
+ 350 11
+ 8 5074
= 18124 18125
all 18126
spec 37 118 2483
spec 18127 8 18128
spec 18123 118 18129
refl 18117
law 18131
subst 18120 18116 18085 18130 18132
spec 18127 0 18128
spec 18068 18109 18134
subst 18115 18117 18086 18133 18135
+ 118 16
+ 118 18137
+ 133 18048
+ 133 18139
= 18140 134
= 18139 0
+ 0 141
+ 8 139
= 18144 11
= 134 5205
spec 18 118 2483
spec 18146 8 18147
refl 18143
law 18149
subst 18145 141 18109 18148 18150
spec 18068 8 18134
subst 18142 18143 18110 18151 18152
refl 18138
law 18154
subst 18141 18137 18110 18153 18155
+ 18045 0
+ 133 134
= 18157 18158
+ 1087 0
= 18160 18124
all 18161
spec 26 118 2483
spec 18162 118 18163
spec 18159 16 18164
subst 18108 18138 18111 18156 18165
subst 18108 18111 18086 18136 18166
refl 18104
law 18168
subst 18107 18103 18086 18167 18169
+ 18046 0
+ 118 18157
= 18171 18172
+ 133 8
+ 18174 0
= 18175 18066
all 18176
spec 26 20 2483
spec 18177 18034 18178
spec 18173 16 18179
subst 18084 18104 18087 18170 18180
subst 18084 18087 18052 18102 18181
refl 18080
law 18183
subst 18083 18079 18052 18182 18184
+ 18047 0
+ 118 18171
= 18186 18187
spec 18177 18035 18178
spec 18188 16 18189
subst 18050 18080 18053 18185 18190
subst 18050 18053 18038 18078 18191
+ 18036 11
+ 18047 21
= 18194 18186
refl 18193
law 18196
subst 18195 11 16 17732 18197
+ 0 21
= 18041 18199
= 18040 0
+ 20 118
* 1432 18202
+ 118 133
* 1432 18204
= 18205 0
+ 18202 18202
+ 18204 18204
= 18208 0
+ 118 18202
+ 20 18210
+ 133 18204
+ 118 18212
= 18213 119
+ 133 119
+ 118 134
= 18215 18216
spec 18127 20 18128
spec 18217 118 18218
refl 18211
law 18220
subst 18214 18210 18035 18219 18221
+ 18204 0
= 18223 18216
spec 18177 118 18178
spec 18224 18202 18225
subst 18209 18211 18036 18222 18226
* 57 18202
+ 18228 18228
* 57 18204
+ 18230 18230
= 18231 0
+ 18202 18228
+ 18204 18230
= 18234 18223
= 18230 0
* 57 118
+ 4341 18237
* 57 133
+ 18237 18239
= 18240 0
+ 20 18237
+ 118 18239
= 18243 119
spec 62 118 2483
refl 18242
law 18246
subst 18244 18237 118 18245 18247
+ 0 18239
= 18240 18249
spec 62 20 2483
refl 18238
law 18252
subst 18250 4341 20 18251 18253
subst 18241 18242 18202 18248 18254
* 57 119
+ 18237 61
= 18256 18257
spec 3650 20 3651
spec 18258 118 18259
subst 18236 18238 18202 18255 18260
refl 18233
law 18262
subst 18235 18228 18202 18261 18263
+ 0 18230
= 18231 18265
refl 18229
law 18267
subst 18266 18228 18202 18261 18268
subst 18232 18233 18207 18264 18269
spec 3666 18202 3672
subst 18206 18229 18207 18270 18271
subst 18206 18207 18036 18227 18272
* 1432 1418
* 1432 18039
= 18275 3664
spec 18146 20 18147
refl 18274
law 18278
subst 18276 1418 18202 18277 18279
* 0 18039
= 18040 18281
refl 1419
law 18283
subst 18282 314 1432 2749 18284
subst 18201 18274 18203 18280 18285
subst 18201 18203 18036 18273 18286
refl 1420
law 18288
subst 18200 1419 18036 18287 18289
subst 18043 18193 18044 18198 18290
subst 18043 18044 18038 18192 18291
subst 18042 1420 18038 18292 18289
+ 0 4250
+ 18085 18294
+ 18088 18085
= 18296 0
+ 0 18036
+ 8 18298
spec 35 18036 17725
+ 18034 18294
+ 8 18301
+ 18045 18085
+ 20 18303
= 18304 28
= 18303 0
+ 20 18202
+ 0 18307
+ 118 18308
+ 118 18204
+ 8 18310
+ 133 18311
= 18312 0
+ 118 18307
+ 0 18314
+ 133 18310
+ 8 18316
= 18317 11
= 18316 0
spec 18217 18202 18218
subst 18319 18211 18036 18222 18320
refl 18315
law 18322
subst 18318 18314 18036 18321 18323
spec 18068 18307 18134
subst 18313 18315 18298 18324 18325
+ 118 18294
+ 118 18327
+ 133 18085
+ 133 18329
= 18330 134
= 18329 0
+ 118 4250
+ 0 18333
+ 133 18034
+ 8 18335
= 18336 11
= 18335 0
+ 20 1418
+ 118 18039
= 18340 119
refl 18339
law 18342
subst 18341 1418 18202 18277 18343
spec 18217 20 18218
subst 18338 18339 18307 18344 18345
refl 18334
law 18347
subst 18337 18333 18307 18346 18348
spec 18068 4250 18134
subst 18332 18334 18308 18349 18350
refl 18328
law 18352
subst 18331 18327 18308 18351 18353
spec 18159 18294 18164
subst 18306 18328 18309 18354 18355
subst 18306 18309 18298 18326 18356
refl 18302
law 18358
subst 18305 18301 18298 18357 18359
+ 18088 0
+ 20 18157
= 18361 18362
spec 17740 18034 17741
spec 18363 18294 18364
subst 18297 18302 18299 18360 18365
subst 18297 18299 18038 18300 18366
+ 18085 1416
+ 18088 1414
= 18369 18361
= 1414 0
+ 18034 8
= 18372 0
+ 20 45
spec 17722 20 18076
+ 118 141
= 18376 119
+ 0 118
= 119 18378
spec 18 20 2483
spec 18379 0 18380
refl 17737
law 18382
subst 18377 28 45 18381 18383
+ 18034 0
+ 118 119
= 18385 18386
spec 18177 20 18178
spec 18387 0 18388
subst 18373 17737 18374 18384 18389
subst 18373 18374 18294 18375 18390
= 1414 16
= 1413 0
* 1432 118
= 18394 0
+ 18237 18237
= 18396 0
+ 118 18237
= 18398 119
refl 4362
law 18400
subst 18399 4341 20 18251 18401
+ 0 18237
= 18396 18403
refl 4359
law 18405
subst 18404 4341 20 18251 18406
subst 18397 4362 4250 18402 18407
spec 3666 20 3672
subst 18395 4359 4250 18408 18409
= 1413 855
refl 1415
law 18412
subst 18411 314 1432 2749 18413
subst 18393 4351 4250 18410 18414
refl 1416
law 18416
subst 18392 1415 4250 18415 18417
subst 18371 17736 18294 18391 18418
refl 18368
law 18420
subst 18370 1416 18294 18419 18421
+ 0 1414
= 18032 18423
= 18031 0
+ 18045 20
= 18426 0
+ 133 139
= 18428 134
refl 18376
law 18430
subst 18429 141 18109 18148 18431
spec 18159 8 18164
subst 18427 18376 18116 18432 18433
subst 18427 18116 18085 18130 18434
= 18031 45
= 18030 0
* 1432 133
= 18438 0
+ 18239 18239
= 18440 0
+ 133 18239
= 18442 134
refl 18398
law 18444
subst 18443 18237 118 18245 18445
= 18440 18249
refl 18396
law 18448
subst 18447 18237 118 18245 18449
subst 18441 18398 18034 18446 18450
spec 3666 118 3672
subst 18439 18396 18034 18451 18452
= 18030 6651
refl 1413
law 18455
subst 18454 314 1432 2749 18456
subst 18437 18394 18034 18453 18457
refl 1414
law 18459
subst 18436 1413 18034 18458 18460
subst 18425 18372 18085 18435 18461
refl 1417
law 18463
subst 18424 1414 18085 18462 18464
subst 18033 18368 18295 18422 18465
subst 18033 18295 18038 18367 18466
subst 18033 18038 1420 18293 18467
gen 18468
gen 18469
gen 18470
gen 18471
mp 1425 18029 18472
intro 18473
= 9 0
= 0 17874
refl 1410
law 18477
subst 18476 1410 222 17947 18478
= 17874 0
s 2
+ 8 1
s 18482
= 18483 199
add0 0
law 18485
refl 18481
law 18487
subst 18484 2 0 18486 18488
addS 0 1
law 18490
subst 18480 18481 199 18489 18491
subst 18476 1410 199 18492 18478
subst 18475 1410 222 17947 18493
subst 18475 222 1410 18479 18494
gen 18495
mp 1412 18474 18496
intro 18497
mp 305 2483 2483
intro 18499
intro 18500
mp 307 2483 18501
intro 18502
dne 18503
mp 304 18504 2483
* 118 174
= 638 18506
imp 18507 95
all 18508
imp 18509 95
+ 8 282
s 18511
+ 18512 0
= 18513 18506
imp 18514 95
all 18515
imp 18516 95
= 638 18512
imp 18518 95
all 18519
imp 18520 95
+ 20 2327
s 18522
= 2613 18523
imp 18524 95
all 18525
imp 18526 95
+ 18523 0
= 18528 8
imp 18529 95
all 18530
imp 18531 95
imp 18532 2828
imp 18527 18533
= 3291 20
imp 18535 95
all 18536
imp 18537 95
imp 114 4038
imp 18538 18539
all 18540
s 4287
spec 131 234 2483
spec 18541 18542 18543
spec 18534 1400 18544
= 234 18542
= 506 0
imp 18547 2828
spec 116 234 2483
spec 18548 18542 18549
= 506 199
+ 0 1357
= 0 18511
= 18511 11
refl 4287
law 18555
subst 18554 75 1357 17648 18556
subst 18553 4287 18552 18557 18556
spec 17592 0 17593
subst 4748 75 1357 17648 4758
subst 4739 4262 18552 18559 18560
subst 4739 18552 4287 18558 18561
= 0 1070
subst 18563 257 118 2483 4758
subst 6717 257 4287 18562 18564
refl 234
law 18566
subst 18551 118 4287 18565 18567
mp 18546 18550 18568
mp 18521 18545 18569
+ 118 282
+ 18571 0
= 18572 18506
imp 18573 95
all 18574
imp 18575 95
= 18513 18571
imp 18577 95
all 18578
imp 18579 95
+ 133 2327
= 18528 18581
imp 18582 95
all 18583
imp 18584 95
+ 18581 0
= 18586 8
imp 18587 95
all 18588
imp 18589 95
imp 18590 18532
imp 18585 18591
+ 118 4800
s 18593
+ 18594 0
= 18595 20
imp 18596 95
all 18597
imp 18598 95
= 18595 8
imp 18600 95
all 18601
imp 18602 95
imp 114 18603
imp 18599 18604
all 18605
+ 20 75
spec 131 18542 2483
spec 18606 18607 18608
spec 18592 1400 18609
= 283 282
imp 18611 95
all 18612
imp 18613 95
= 4577 8
imp 18615 95
all 18616
imp 18617 95
= 18528 18174
imp 18619 95
all 18620
imp 18621 95
imp 18618 18622
imp 4785 18623
s 1418
+ 18625 0
= 18626 1087
imp 18627 95
all 18628
imp 18629 95
imp 114 18630
imp 2402 18631
all 18632
spec 1398 0 2483
spec 1397 20 18634
spec 18633 75 18635
spec 18624 75 18636
mp 256 18637 2483
spec 98 75 2483
mp 18614 18638 18639
mp 18580 18610 18640
= 18607 1400
= 18571 0
imp 18643 18590
spec 116 18607 2483
spec 18644 1400 18645
+ 1357 20
= 0 18506
= 18506 0
* 20 2681
* 118 16207
= 18651 0
+ 20 1357
spec 18379 1357 18380
* 20 57
+ 18655 75
* 118 57
+ 18657 282
= 18658 0
= 18571 119
refl 18607
law 18661
subst 18660 75 1357 17648 18662
= 18658 17685
spec 59 20 2483
refl 18656
law 18666
subst 18664 18655 20 18665 18667
subst 18659 18607 18653 18663 18668
* 118 222
+ 18657 939
= 18670 18671
spec 17697 57 17698
spec 18672 8 18673
subst 18652 18656 18653 18669 18674
subst 18652 18653 18647 18654 18675
= 18506 939
= 174 0
spec 17730 57 17731
+ 20 57
= 0 18680
= 18680 0
+ 20 1
s 18683
= 18684 199
add0 8
law 18686
refl 18483
law 18688
subst 18685 18482 8 18687 18689
addS 8 1
law 18691
subst 18682 18483 9 18690 18692
refl 17874
law 18694
subst 18681 17874 9 18693 18695
subst 18678 17874 2681 18679 18696
refl 1400
law 18698
subst 18677 9 2681 18697 18699
subst 18649 18650 18647 18676 18700
subst 18648 1400 18647 18701 18699
subst 18643 18653 18647 18654 18663
subst 18643 18647 1400 18702 18703
mp 18642 18646 18704
mp 18576 18641 18705
mp 18517 18570 18706
intro 18707
mp 258 18708 5425
intro 18709
mp 256 18710 5410
intro 18711
mp 261 18712 2483
mp 18510 2483 18713
intro 18714
gen 18715
mp 263 18505 18716
intro 18717
dne 18718
intro 18719
intro 18720
gen 18721
gen 18722
gen 18723
mp 1409 18498 18724
intro 18725
+ 506 20
+ 18727 0
= 18728 141
imp 18729 95
all 18730
imp 18731 95
= 1389 18727
imp 18733 95
all 18734
imp 18735 95
+ 350 118
s 18737
+ 18738 0
+ 606 118
= 18739 18740
imp 18741 95
all 18742
imp 18743 95
+ 18740 0
= 18745 8
imp 18746 95
all 18747
imp 18748 95
= 18739 8
imp 18750 95
all 18751
imp 18752 95
imp 18749 18753
imp 18744 18754
+ 481 133
s 18756
+ 18757 0
= 18758 20
imp 18759 95
all 18760
imp 18761 95
= 18758 8
imp 18763 95
all 18764
imp 18765 95
imp 114 18766
imp 18762 18767
all 18768
+ 234 8
s 141
spec 131 18771 2483
spec 18769 18770 18772
spec 18755 28 18773
= 18771 18770
= 1388 0
imp 18776 18753
spec 116 18771 2483
spec 18777 18770 18778
= 0 18727
s 134
= 638 18781
spec 14 118 2483
spec 18782 8 18783
refl 18770
law 18785
subst 18780 18770 18771 18784 18786
mp 18775 18779 18787
mp 18736 18774 18788
= 2613 133
imp 18790 95
all 18791
imp 18792 95
= 18745 18174
imp 18794 95
all 18795
imp 18796 95
imp 127 18797
imp 18793 18798
= 3291 350
imp 18800 95
all 18801
imp 18802 95
+ 805 20
+ 18804 0
= 18805 1087
imp 18806 95
all 18807
imp 18808 95
imp 114 18809
imp 18803 18810
all 18811
= 3337 118
imp 18813 95
all 18814
imp 18815 95
+ 3336 20
+ 18817 0
= 18818 141
imp 18819 95
all 18820
imp 18821 95
imp 114 18822
imp 18816 18823
all 18824
all 18825
spec 150 234 2483
spec 18826 20 18827
spec 18812 8 18828
spec 18799 0 18829
mp 897 18830 2483
mp 114 18831 2483
mp 18732 18789 18832
intro 18833
intro 18834
gen 18835
gen 18836
gen 18837
gen 18838
mp 1399 18726 18839
intro 18840
imp 394 95
spec 204 0 2483
mp 198 18843 2483
imp 580 197
imp 6865 646
imp 18846 95
imp 18847 95
all 18848
imp 18849 95
imp 277 18850
imp 576 18851
imp 18852 95
imp 2633 18853
imp 18854 95
imp 18855 95
imp 18845 18856
imp 18857 95
imp 18858 95
all 18859
imp 18860 95
= 5074 57
imp 18862 95
all 18863
imp 18864 95
imp 18865 197
= 315 350
imp 18867 95
all 18868
imp 18869 95
imp 485 5690
all 18871
all 18872
imp 18873 522
imp 18874 95
imp 18875 95
imp 330 18876
imp 18877 95
imp 18878 95
all 18879
imp 18880 95
imp 18881 95
all 18882
imp 18883 95
= 422 760
imp 18885 95
all 18886
imp 18887 95
imp 18888 95
imp 537 18889
imp 18890 95
imp 18891 95
imp 18884 18892
imp 18893 95
imp 18894 95
all 18895
imp 18896 95
imp 304 18897
imp 18870 18898
imp 18899 95
imp 300 18900
imp 18901 95
imp 18902 95
imp 18866 18903
imp 18904 95
imp 18905 95
all 18906
imp 18907 95
subst 2380 8 199 2483 5369
= 1315 760
imp 18910 95
all 18911
imp 18912 95
imp 18913 95
imp 1313 18914
imp 18915 95
imp 18916 95
imp 18884 18917
imp 18918 95
imp 18919 95
all 18920
imp 18921 95
imp 1309 18922
imp 18870 18923
imp 18924 95
imp 1305 18925
imp 18926 95
imp 18927 95
imp 18866 18928
imp 18929 95
imp 18930 95
all 18931
imp 18932 95
spec 1341 20 2483
imp 479 95
imp 1167 95
imp 18936 281
spec 567 20 2483
spec 18937 57 18938
mp 18935 18939 2483
mp 475 18934 18940
spec 18933 0 18941
subst 18908 199 8 18909 18942
mp 18861 2483 18943
intro 18944
gen 18945
mp 202 18844 18946
intro 18947
dne 18948
mp 1385 2483 18949
intro 18950
spec 1383 1 2483
imp 479 395
imp 5657 920
imp 18954 95
imp 18955 95
all 18956
imp 18957 95
imp 226 18958
imp 475 18959
imp 18960 95
imp 397 18961
imp 18962 95
imp 18963 95
imp 18953 18964
imp 18965 95
spec 1378 8 2483
subst 18966 1 0 5379 18967
mp 468 18952 18968
intro 18969
mp 1385 2483 18970
intro 18971
mp 198 18951 18972
intro 18973
dne 18974
mp 1385 2483 18975
intro 18976
imp 479 18966
spec 1381 8 2483
spec 18978 0 18979
mp 394 18980 2483
mp 468 18952 18981
intro 18982
mp 1385 2483 18983
intro 18984
mp 18842 18977 18985
intro 18986
dne 18987
gen 18988
gen 18989
mp 1387 18841 18990
intro 18991
intro 3280
mp 396 2483 18993
mp 397 2483 18993
= 315 57
imp 18996 95
all 18997
imp 18998 95
spec 187 57 2483
imp 127 1303
imp 475 19001
imp 114 1303
imp 401 19003
all 19004
spec 131 314 2483
spec 19005 8 19006
spec 19002 57 19007
mp 401 19008 2483
mp 394 19009 2483
mp 18999 19000 19010
intro 19011
dne 19012
intro 19013
intro 19014
mp 462 18995 19015
intro 19016
mp 465 18994 19017
intro 19018
intro 19019
gen 19020
gen 19021
mp 1382 18992 19022
intro 19023
mp 1347 2483 18993
mp 1348 2483 18993
spec 187 1 2483
= 5 1
imp 19028 95
all 19029
imp 19030 95
imp 103 226
imp 1352 19032
spec 5034 1 5035
spec 19033 1 19034
mp 1352 19035 2483
spec 98 1 2483
mp 19031 19036 19037
mp 1352 19027 19038
intro 19039
dne 19040
intro 19041
intro 19042
mp 1372 19026 19043
intro 19044
mp 1375 19025 19045
intro 19046
gen 19047
mp 1379 19024 19048
intro 19049
s 9
= 19051 1
imp 19052 197
= 222 354
imp 19054 95
all 19055
imp 19056 95
= 11 1314
imp 19058 95
all 19059
imp 19060 95
s 1314
+ 19062 0
= 19063 538
imp 19064 95
all 19065
imp 19066 95
imp 19067 95
imp 19061 19068
imp 19069 95
imp 19070 95
imp 533 19071
imp 19072 95
imp 19073 95
all 19074
imp 19075 95
imp 19057 19076
imp 475 19077
imp 19078 95
imp 19053 19079
imp 19080 95
imp 19081 95
imp 480 19082
imp 19083 95
imp 19084 95
all 19085
imp 19086 95
imp 1339 19087
all 19088
imp 394 197
= 57 1
imp 19091 197
= 222 57
imp 19093 95
all 19094
imp 19095 95
= 315 447
imp 19097 95
all 19098
imp 19099 95
imp 19100 95
imp 1346 19101
imp 19102 95
imp 19103 95
imp 888 19104
imp 19105 95
imp 19106 95
all 19107
imp 19108 95
imp 19096 19109
imp 401 19110
imp 19111 95
imp 19092 19112
imp 19113 95
imp 19114 95
imp 19090 19115
imp 19116 95
imp 19117 95
all 19118
imp 19119 95
ind 1339
imp 19091 395
= 315 1357
imp 19123 95
all 19124
imp 19125 95
imp 19126 95
imp 1346 19127
imp 19128 95
imp 19129 95
imp 789 19130
imp 19131 95
imp 19132 95
all 19133
imp 19134 95
imp 19096 19135
imp 1303 19136
imp 19137 95
imp 19122 19138
imp 19139 95
imp 19140 95
imp 1347 19141
imp 19142 95
spec 19118 1 2483
spec 470 0 2483
spec 469 57 19145
mp 1303 19146 2483
mp 19143 19144 19147
intro 19148
mp 19120 19121 19149
= 354 1
imp 19151 197
= 222 1314
imp 19153 95
all 19154
imp 19155 95
= 11 813
imp 19157 95
all 19158
imp 19159 95
s 813
+ 19161 0
= 19162 351
imp 19163 95
all 19164
imp 19165 95
imp 19166 95
imp 19160 19167
imp 19168 95
imp 19169 95
imp 6865 19170
imp 19171 95
imp 19172 95
all 19173
imp 19174 95
imp 19156 19175
imp 576 19176
imp 19177 95
imp 19152 19178
imp 19179 95
imp 19180 95
imp 18845 19181
imp 19182 95
imp 19183 95
all 19184
imp 19185 95
= 174 1
imp 19187 197
= 11 506
imp 19189 95
all 19190
imp 19191 95
+ 813 0
= 19193 351
imp 19194 95
all 19195
imp 19196 95
imp 19197 95
imp 19192 19198
imp 19199 95
imp 19200 95
imp 6865 19201
imp 19202 95
imp 19203 95
all 19204
imp 19205 95
imp 5025 19206
imp 576 19207
imp 19208 95
imp 19188 19209
imp 19210 95
imp 19211 95
imp 18845 19212
imp 19213 95
imp 19214 19206
imp 5025 19215
imp 576 19216
imp 18905 18897
imp 304 19218
imp 18870 19219
all 19220
spec 564 20 2483
spec 19221 9 19222
spec 19217 0 19223
mp 475 19224 2483
spec 232 8 2483
mp 1309 19225 19226
mp 1336 19227 2483
= 1314 1
imp 19229 197
= 222 813
imp 19231 95
all 19232
imp 19233 95
= 11 5447
imp 19235 95
all 19236
imp 19237 95
s 5447
+ 19239 0
= 19240 760
imp 19241 95
all 19242
imp 19243 95
imp 19244 95
imp 19238 19245
imp 19246 95
imp 19247 95
imp 18884 19248
imp 19249 95
imp 19250 95
all 19251
imp 19252 95
imp 19234 19253
imp 18870 19254
imp 19255 95
imp 19230 19256
imp 19257 95
imp 19258 95
imp 18866 19259
imp 19260 95
imp 19261 95
all 19262
imp 19263 95
imp 580 1304
imp 19151 1304
imp 5446 5490
imp 19267 95
imp 19268 95
imp 330 19269
imp 19270 95
imp 19271 95
all 19272
imp 19273 95
imp 19274 95
all 19275
imp 19276 95
imp 19277 19170
imp 19278 95
imp 19279 95
all 19280
imp 19281 95
imp 19156 19282
imp 576 19283
imp 19284 95
imp 19266 19285
imp 19286 95
imp 19287 95
imp 19265 19288
imp 19289 95
spec 19262 9 2483
imp 18865 19187
imp 197 19187
= 175 760
imp 19294 95
all 19295
imp 19296 95
imp 19297 95
imp 210 19298
imp 19299 95
imp 19300 95
imp 5746 19301
imp 19302 95
imp 19303 95
all 19304
imp 19305 95
imp 226 19306
imp 18870 19307
imp 19308 95
imp 19293 19309
imp 19310 95
imp 19311 95
imp 19292 19312
imp 19313 95
+ 538 0
= 19315 1314
imp 19316 95
all 19317
imp 19318 95
* 20 350
+ 19320 0
= 19321 8
imp 19322 95
all 19323
imp 19324 95
= 11 19320
imp 19326 95
all 19327
imp 19328 95
= 538 0
imp 19329 19330
imp 19325 19331
spec 220 855 2483
spec 19332 354 19333
= 19162 8
imp 19335 95
all 19336
imp 19337 95
imp 19338 95
imp 19339 19160
spec 571 354 2483
spec 19340 855 19341
mp 19068 19342 2483
mp 19319 19334 19343
mp 1319 19344 2483
imp 809 502
all 19346
all 19347
= 6826 815
imp 19349 95
all 19350
imp 19351 95
+ 820 6824
= 20 19353
imp 19354 95
all 19355
imp 19356 95
imp 19357 95
imp 19352 19358
imp 19359 95
imp 19360 95
imp 19348 19361
imp 19362 95
imp 19363 95
imp 330 19364
imp 19365 95
imp 19366 95
all 19367
imp 19368 95
imp 19369 95
all 19370
imp 19371 95
imp 19277 19314
imp 18870 19373
= 315 481
imp 19375 95
all 19376
imp 19377 95
= 5079 57
imp 19379 95
all 19380
imp 19381 95
imp 19382 272
= 175 403
imp 19384 95
all 19385
imp 19386 95
imp 19387 95
imp 210 19388
imp 19389 95
imp 19390 95
imp 6704 19391
imp 19392 95
imp 19393 95
all 19394
imp 19395 95
imp 226 19396
imp 19378 19397
imp 19398 95
imp 912 19399
imp 19400 95
imp 19401 95
imp 19383 19402
imp 19403 95
imp 18884 19404
imp 19378 19405
all 19406
spec 937 118 2483
spec 19407 9 19408
spec 19374 855 19409
mp 576 19410 2483
= 6871 5449
imp 19412 95
all 19413
imp 19414 95
+ 5454 6869
= 20 19416
imp 19417 95
all 19418
imp 19419 95
imp 19420 95
imp 19415 19421
imp 19422 95
imp 19423 95
imp 5446 19424
imp 19425 95
imp 19426 95
imp 330 19427
imp 19428 95
imp 19429 95
all 19430
imp 19431 95
imp 19432 95
all 19433
imp 19434 95
imp 633 19435
* 118 486
s 19437
+ 19438 0
= 19439 815
imp 19440 95
all 19441
imp 19442 95
+ 820 19437
= 20 19444
imp 19445 95
all 19446
imp 19447 95
imp 19448 95
imp 19443 19449
imp 19450 95
imp 19451 95
imp 6679 19452
imp 19453 95
imp 19454 95
imp 330 19455
imp 19456 95
imp 19457 95
all 19458
imp 19459 95
imp 19460 95
all 19461
imp 19462 95
imp 18884 19463
all 19464
spec 1298 118 2483
spec 19465 8 19466
spec 19436 0 19467
mp 533 19468 2483
mp 19372 19411 19469
subst 19314 855 354 19345 19470
mp 19290 19291 19471
intro 19472
mp 19264 2483 19473
intro 19474
imp 19151 272
imp 633 19170
imp 19477 95
imp 19478 95
all 19479
imp 19480 95
imp 19156 19481
imp 576 19482
imp 19483 95
imp 19476 19484
imp 19485 95
imp 19486 95
imp 581 19487
imp 19488 95
spec 19262 8 2483
imp 18865 271
imp 19229 271
imp 5704 19248
imp 19493 95
imp 19494 95
all 19495
imp 19496 95
imp 19234 19497
imp 18870 19498
imp 19499 95
imp 19492 19500
imp 19501 95
imp 19502 95
imp 19491 19503
imp 19504 95
imp 19166 19505
imp 19160 19506
imp 633 19507
imp 19234 19508
imp 18870 19509
= 222 5447
imp 19511 95
all 19512
imp 19513 95
= 813 1
imp 19515 272
= 11 5719
imp 19517 95
all 19518
imp 19519 95
s 5719
+ 19521 0
= 19522 403
imp 19523 95
all 19524
imp 19525 95
imp 19526 95
imp 19520 19527
imp 19528 95
imp 19529 95
imp 6704 19530
imp 19531 95
imp 19532 95
all 19533
imp 19534 95
imp 19514 19535
imp 19378 19536
imp 19537 95
imp 19516 19538
imp 19539 95
imp 19540 95
imp 19383 19541
imp 19542 95
imp 19244 19543
imp 19238 19544
imp 18884 19545
imp 19514 19546
imp 19378 19547
all 19548
= 315 402
imp 19550 95
all 19551
imp 19552 95
imp 485 5762
all 19554
all 19555
imp 19556 522
imp 19557 95
imp 19558 95
imp 330 19559
imp 19560 95
imp 19561 95
all 19562
imp 19563 95
imp 19564 95
all 19565
imp 19566 95
= 422 403
imp 19568 95
all 19569
imp 19570 95
+ 402 0
= 19572 57
imp 19573 95
all 19574
imp 19575 95
imp 19576 272
= 638 487
imp 19578 95
all 19579
imp 19580 95
imp 19581 95
imp 637 19582
imp 19583 95
imp 19584 95
imp 5830 19585
imp 19586 95
imp 19587 95
all 19588
imp 19589 95
imp 277 19590
imp 19553 19591
imp 19592 95
imp 273 19593
imp 19594 95
imp 19595 95
imp 19577 19596
imp 19597 95
imp 19571 19598
imp 537 19599
imp 19567 19600
imp 277 19601
imp 19553 19602
all 19603
all 19604
spec 667 118 2483
spec 19605 354 19606
spec 19549 8 19607
spec 19510 0 19608
mp 576 19609 2483
spec 232 174 2483
mp 19156 19610 19611
mp 533 19612 2483
= 422 1314
imp 19614 95
all 19615
imp 19616 95
= 28 506
imp 19618 95
all 19619
imp 19620 95
imp 2818 114
imp 19621 19622
spec 131 0 2483
spec 130 174 19624
spec 19623 354 19625
mp 1313 19626 2483
spec 108 174 2483
mp 19617 19627 19628
mp 19061 19613 19629
mp 19067 19630 2483
mp 19489 19490 19631
intro 19632
mp 19264 2483 19633
intro 19634
mp 19068 19475 19635
intro 19636
dne 19637
intro 19638
mp 1319 2483 2483
intro 19640
intro 19641
mp 1321 2483 19642
intro 19643
dne 19644
mp 1319 19639 19645
intro 19646
mp 1313 2483 2483
intro 19648
intro 19649
mp 1321 2483 19650
intro 19651
dne 19652
mp 1313 19647 19653
intro 19654
mp 1322 2483 2483
intro 19656
intro 19657
mp 1324 2483 19658
intro 19659
dne 19660
mp 1322 19655 19661
intro 19662
mp 533 2483 2483
intro 19664
intro 19665
mp 1324 2483 19666
intro 19667
dne 19668
mp 533 19663 19669
intro 19670
mp 1325 19671 2483
mp 19264 2483 19672
intro 19673
gen 19674
mp 1327 19228 19675
intro 19676
dne 19677
mp 19186 2483 19678
intro 19679
gen 19680
mp 1338 2483 19681
intro 19682
dne 19683
intro 19684
gen 19685
mp 19089 19150 19686
intro 19687
gen 19688
mp 1342 19050 19689
intro 19690
* 133 481
s 19692
+ 19693 0
= 19694 5449
imp 19695 95
all 19696
imp 19697 95
+ 5454 19692
= 20 19699
imp 19700 95
all 19701
imp 19702 95
imp 19703 95
imp 19698 19704
imp 19705 95
imp 19706 95
imp 5477 19707
imp 19708 95
imp 19709 95
imp 330 19710
imp 19711 95
imp 19712 95
all 19713
imp 19714 95
imp 19715 95
all 19716
imp 19717 95
* 350 402
s 19719
+ 19720 0
= 19721 5721
imp 19722 95
all 19723
imp 19724 95
+ 5726 19719
= 20 19726
imp 19727 95
all 19728
imp 19729 95
imp 19730 95
imp 19725 19731
imp 19732 95
imp 19733 95
imp 5911 19734
imp 19735 95
imp 19736 95
imp 330 19737
imp 19738 95
imp 19739 95
all 19740
imp 19741 95
imp 19742 95
all 19743
imp 19744 95
= 10 1012
imp 19746 95
all 19747
imp 19748 95
* 0 1012
+ 19750 8
= 481 19751
imp 19752 95
all 19753
imp 19754 95
imp 19755 95
imp 19749 19756
imp 19757 95
imp 19758 349
imp 5715 19759
all 19760
all 19761
imp 19762 95
imp 19733 19763
imp 19764 95
imp 19765 95
all 19766
imp 19767 95
imp 19768 95
all 19769
imp 1134 349
imp 5940 19771
all 19772
all 19773
imp 19774 95
imp 5959 19775
imp 19776 95
imp 19777 95
all 19778
imp 19779 95
imp 19780 95
all 19781
imp 19782 95
* 20 133
= 586 1204
imp 19785 95
all 19786
imp 19787 95
imp 19788 95
imp 1202 19789
imp 19790 95
imp 19791 349
imp 485 19792
all 19793
all 19794
imp 19795 95
imp 521 19796
imp 19797 95
imp 19798 95
all 19799
imp 19800 95
imp 19801 95
all 19802
imp 19803 95
all 19804
all 19805
spec 1227 8 2483
spec 19806 0 19807
spec 1225 234 19808
spec 19783 19784 19809
* 481 486
s 19811
+ 19812 0
= 19813 5946
imp 19814 95
all 19815
imp 19816 95
+ 5951 19811
= 20 19818
imp 19819 95
all 19820
imp 19821 95
imp 19822 95
imp 19817 19823
imp 19824 95
imp 19825 95
imp 5943 19826
imp 19827 95
imp 19828 95
imp 330 19829
imp 19830 95
imp 19831 95
all 19832
imp 19833 95
imp 19834 95
all 19835
imp 19836 95
imp 6065 5762
all 19838
all 19839
* 402 586
s 19841
+ 19842 0
= 19843 6088
imp 19844 95
all 19845
imp 19846 95
+ 6093 19841
= 20 19848
imp 19849 95
all 19850
imp 19851 95
imp 19852 95
imp 19847 19853
imp 19854 95
imp 19855 95
imp 19840 19856
imp 19857 95
imp 19858 95
imp 330 19859
imp 19860 95
imp 19861 95
all 19862
imp 19863 95
imp 19864 95
all 19865
imp 19866 95
= 118 323
imp 19868 95
all 19869
imp 19870 95
imp 19871 95
imp 321 19872
imp 19873 95
= 350 342
imp 19875 95
all 19876
imp 19877 95
imp 19878 95
imp 340 19879
imp 19880 95
= 350 5682
imp 19882 95
all 19883
imp 19884 95
imp 19885 95
imp 5681 19886
imp 19887 95
imp 19881 19888
imp 5940 19889
all 19890
all 19891
= 118 19818
imp 19893 95
all 19894
imp 19895 95
imp 19896 95
imp 19817 19897
imp 19898 95
imp 19899 95
imp 19892 19900
imp 19901 95
imp 19902 95
imp 19874 19903
imp 19904 95
imp 19905 95
all 19906
imp 19907 95
spec 19865 8 2483
spec 19906 0 2483
s 18237
= 315 19911
imp 19912 95
all 19913
imp 19914 95
* 0 19911
+ 19916 57
= 133 19917
imp 19918 95
all 19919
imp 19920 95
imp 19921 95
imp 19915 19922
imp 19923 95
= 222 805
imp 19925 95
all 19926
imp 19927 95
= 222 3336
imp 19929 95
all 19930
imp 19931 95
s 18239
= 10 19933
imp 19934 95
all 19935
imp 19936 95
* 0 19933
+ 19938 8
= 350 19939
imp 19940 95
all 19941
imp 19942 95
imp 19943 95
imp 19937 19944
imp 19945 95
s 4341
= 10 19947
imp 19948 95
all 19949
imp 19950 95
* 0 19947
+ 19952 8
= 118 19953
imp 19954 95
all 19955
imp 19956 95
imp 19957 95
imp 19951 19958
imp 19959 95
imp 19946 19960
imp 19932 19961
spec 19761 1 2483
spec 19962 57 19963
spec 232 350 2483
mp 19928 19964 19965
mp 19924 19966 2483
mp 330 2483 19967
= 8 402
imp 19969 95
* 354 350
s 19971
= 589 19972
imp 19973 95
all 19974
imp 19975 95
* 0 19972
+ 19977 587
= 481 19978
imp 19979 95
all 19980
imp 19981 95
imp 19982 95
imp 19976 19983
imp 19984 95
+ 354 0
= 19986 5711
imp 19987 95
all 19988
imp 19989 95
= 1315 5936
imp 19991 95
all 19992
imp 19993 95
* 1314 481
s 19995
= 10 19996
imp 19997 95
all 19998
imp 19999 95
* 0 19996
+ 20001 8
= 402 20002
imp 20003 95
all 20004
imp 20005 95
imp 20006 95
imp 20000 20007
imp 20008 95
* 1314 133
s 20010
= 10 20011
imp 20012 95
all 20013
imp 20014 95
* 0 20011
+ 20016 8
= 350 20017
imp 20018 95
all 20019
imp 20020 95
imp 20021 95
imp 20015 20022
imp 20023 95
imp 20009 20024
imp 19994 20025
* 0 486
imp 1211 19758
imp 6065 20028
all 20029
spec 20030 9 2483
spec 20026 20027 20031
= 1315 9
imp 20033 95
all 20034
imp 20035 95
imp 5251 20036
spec 181 9 2483
spec 20037 402 20038
mp 3360 20039 2483
mp 19990 20032 20040
* 234 481
s 20042
= 10 20043
imp 20044 95
all 20045
imp 20046 95
* 0 20043
+ 20048 8
= 402 20049
imp 20050 95
all 20051
imp 20052 95
imp 20053 95
imp 20047 20054
imp 20055 95
= 5677 19996
imp 20057 95
all 20058
imp 20059 95
+ 20001 5675
= 402 20061
imp 20062 95
all 20063
imp 20064 95
imp 20065 95
imp 20060 20066
imp 20067 95
imp 20056 20068
imp 4892 20069
* 354 402
s 20071
= 5749 20072
imp 20073 95
all 20074
imp 20075 95
* 0 20072
+ 20077 5747
= 486 20078
imp 20079 95
all 20080
imp 20081 95
imp 20082 95
imp 20076 20083
imp 20084 95
imp 1211 20085
imp 5975 20086
all 20087
spec 20088 8 2483
spec 20070 0 20089
mp 3360 20090 2483
all 20030
s 5140
= 175 20093
imp 20094 95
all 20095
imp 20096 95
imp 20097 1244
all 20098
all 20099
= 422 5936
imp 20101 95
all 20102
imp 20103 95
imp 752 20056
imp 20104 20105
imp 20100 20106
s 5800
= 175 20108
imp 20109 95
all 20110
imp 20111 95
* 174 586
s 20113
= 10 20114
imp 20115 95
all 20116
imp 20117 95
* 0 20114
+ 20119 8
= 4914 20120
imp 20121 95
all 20122
imp 20123 95
imp 20124 95
imp 20118 20125
imp 20126 95
imp 20127 1211
imp 20112 20128
all 20129
all 20130
imp 19758 1211
imp 6065 20132
imp 20131 20133
all 20134
* 174 4914
s 20136
= 10 20137
imp 20138 95
all 20139
imp 20140 95
* 0 20137
+ 20142 8
= 5140 20143
imp 20144 95
all 20145
imp 20146 95
imp 20147 95
imp 20141 20148
imp 20149 95
imp 20150 1243
imp 1119 20151
all 20152
all 20153
imp 1134 1243
imp 1251 20155
imp 20154 20156
all 20157
all 20158
* 174 5140
s 20160
= 10 20161
imp 20162 95
all 20163
imp 20164 95
* 0 20161
+ 20166 8
= 5800 20167
imp 20168 95
all 20169
imp 20170 95
imp 20171 95
imp 20165 20172
imp 20173 95
= 4914 1127
imp 20175 95
all 20176
imp 20177 95
imp 20178 95
imp 1125 20179
imp 20180 95
imp 20174 20181
imp 1119 20182
all 20183
all 20184
= 486 1175
imp 20186 95
all 20187
imp 20188 95
imp 20189 95
imp 1173 20190
imp 20191 95
imp 20192 20127
imp 1251 20193
imp 20185 20194
all 20195
all 20196
all 20197
* 174 5800
s 20199
= 10 20200
imp 20201 95
all 20202
imp 20203 95
* 0 20200
+ 20205 8
= 6293 20206
imp 20207 95
all 20208
imp 20209 95
imp 20210 95
imp 20204 20211
imp 20212 95
imp 20213 1134
imp 1119 20214
all 20215
all 20216
imp 1258 20150
imp 1251 20218
imp 20217 20219
all 20220
all 20221
all 20222
all 20223
v n14
= 20225 1236
imp 20226 95
all 20227
imp 20228 95
imp 20229 95
imp 1234 20230
imp 20231 95
imp 20232 1134
imp 1119 20233
all 20234
all 20235
= 5800 1127
imp 20237 95
all 20238
imp 20239 95
imp 20240 95
imp 1125 20241
imp 20242 95
imp 1258 20243
imp 1251 20244
imp 20236 20245
all 20246
all 20247
all 20248
all 20249
all 20250
spec 1267 350 2483
spec 20251 133 20252
spec 20224 118 20253
spec 20198 20 20254
spec 20159 3336 20255
spec 20135 8 20256
spec 20107 0 20257
mp 20092 20258 2483
mp 5715 20259 2483
mp 349 20260 2483
mp 19758 20091 20261
mp 19985 20041 20262
intro 20263
= 28 486
imp 20265 95
all 20266
imp 20267 95
imp 2420 5251
imp 127 20269
spec 216 8 2483
spec 20270 402 20271
= 422 9
imp 20273 95
all 20274
imp 20275 95
imp 20276 127
spec 953 8 2483
spec 20277 402 20278
mp 5715 20279 2483
mp 20268 20272 20280
mp 19970 20281 2483
mp 3360 20264 20282
mp 601 2483 20283
intro 20284
* 20 4914
s 20286
+ 20287 0
* 19051 133
s 20289
= 20288 20290
imp 20291 95
all 20292
imp 20293 95
* 0 20290
+ 20295 20286
= 350 20296
imp 20297 95
all 20298
imp 20299 95
imp 20300 95
imp 20294 20301
imp 20302 95
subst 2380 8 402 2483 5369
s 5936
* 20305 133
s 20306
= 5677 20307
imp 20308 95
all 20309
imp 20310 95
* 0 20307
+ 20312 5675
= 350 20313
imp 20314 95
all 20315
imp 20316 95
imp 20317 95
imp 20311 20318
imp 20319 95
* 5711 118
s 20321
= 10 20322
imp 20323 95
all 20324
imp 20325 95
* 0 20322
+ 20327 8
= 133 20328
imp 20329 95
all 20330
imp 20331 95
imp 20332 95
imp 20326 20333
imp 20334 95
= 3337 20322
imp 20336 95
all 20337
imp 20338 95
+ 20327 402
= 133 20340
imp 20341 95
all 20342
imp 20343 95
imp 20344 95
imp 20339 20345
imp 20346 95
+ 5711 0
* 5936 133
s 20349
= 20348 20350
imp 20351 95
all 20352
imp 20353 95
* 0 20350
+ 20355 486
= 350 20356
imp 20357 95
all 20358
imp 20359 95
imp 20360 95
imp 20354 20361
imp 20362 95
= 10 20350
imp 20364 95
all 20365
imp 20366 95
+ 20355 8
= 350 20368
imp 20369 95
all 20370
imp 20371 95
imp 20372 95
imp 20367 20373
imp 20374 95
imp 20375 5216
imp 20363 20376
* 6061 350
s 20378
= 175 20379
imp 20380 95
all 20381
imp 20382 95
* 0 20379
+ 20384 20
= 481 20385
imp 20386 95
all 20387
imp 20388 95
imp 20389 95
imp 20383 20390
imp 20391 95
= 10 20379
imp 20393 95
all 20394
imp 20395 95
+ 20384 8
= 481 20397
imp 20398 95
all 20399
imp 20400 95
imp 20401 95
imp 20396 20402
imp 20403 95
imp 20404 110
imp 20392 20405
all 20406
= 175 20043
imp 20408 95
all 20409
imp 20410 95
+ 20048 20
= 402 20412
imp 20413 95
all 20414
imp 20415 95
imp 20416 95
imp 20411 20417
imp 20418 95
imp 20056 110
imp 20419 20420
all 20421
all 20422
= 486 733
imp 20424 95
all 20425
imp 20426 95
imp 20427 95
imp 731 20428
imp 20429 95
= 486 745
imp 20431 95
all 20432
imp 20433 95
imp 20434 95
imp 744 20435
imp 20436 95
imp 20437 110
imp 20430 20438
all 20439
all 20440
all 20441
spec 758 118 2483
spec 20442 20 20443
spec 20423 402 20444
spec 20407 481 20445
spec 20377 0 20446
* 5711 350
s 20448
= 3337 20449
imp 20450 95
all 20451
imp 20452 95
* 0 20449
+ 20454 402
= 481 20455
imp 20456 95
all 20457
imp 20458 95
imp 20459 95
imp 20453 20460
imp 20461 95
= 20348 5711
imp 20463 95
all 20464
imp 20465 95
+ 5936 0
= 20467 5936
imp 20468 95
all 20469
imp 20470 95
* 5936 481
s 20472
= 10 20473
imp 20474 95
all 20475
imp 20476 95
* 0 20473
+ 20478 8
= 402 20479
imp 20480 95
all 20481
imp 20482 95
imp 20483 95
imp 20477 20484
imp 20485 95
imp 20486 20375
imp 20471 20487
spec 20030 402 2483
spec 20488 481 20489
spec 98 3336 2483
mp 20466 20490 20491
mp 20462 20492 2483
mp 20347 20447 20493
= 175 1052
imp 20495 95
all 20496
imp 20497 95
* 0 1052
+ 20499 20
= 350 20500
imp 20501 95
all 20502
imp 20503 95
imp 20504 95
imp 20498 20505
imp 20506 95
subst 20507 8 402 2483 2483
mp 20335 20494 20508
subst 20320 481 0 20509 2483
subst 20303 402 8 20304 20510
mp 601 2483 20511
intro 20512
mp 19970 20285 20513
intro 20514
dne 20515
intro 20516
intro 20517
gen 20518
gen 20519
mp 5911 2483 20520
mp 19733 20521 2483
intro 20522
mp 19736 19968 20523
intro 20524
mp 19739 19910 20525
intro 20526
mp 19908 19909 20527
intro 20528
intro 20529
mp 19762 2483 2483
intro 20531
intro 20532
mp 19764 2483 20533
intro 20534
dne 20535
mp 19762 20530 20536
intro 20537
mp 19733 2483 2483
intro 20539
intro 20540
mp 19764 2483 20541
intro 20542
dne 20543
mp 19733 20538 20544
intro 20545
mp 19765 20546 2483
mp 19867 2483 20547
intro 20548
gen 20549
mp 19767 2483 20550
intro 20551
dne 20552
mp 19837 2483 20553
intro 20554
gen 20555
mp 19770 19810 20556
intro 20557
dne 20558
intro 20559
mp 521 2483 2483
intro 20561
intro 20562
mp 878 2483 20563
intro 20564
dne 20565
mp 521 20560 20566
intro 20567
mp 877 2483 2483
intro 20569
intro 20570
mp 878 2483 20571
intro 20572
dne 20573
mp 877 20568 20574
intro 20575
mp 879 2483 2483
intro 20577
intro 20578
mp 881 2483 20579
intro 20580
dne 20581
mp 879 20576 20582
intro 20583
mp 330 2483 2483
intro 20585
intro 20586
mp 881 2483 20587
intro 20588
dne 20589
mp 330 20584 20590
intro 20591
mp 882 20592 2483
mp 19745 2483 20593
intro 20594
gen 20595
mp 884 2483 20596
intro 20597
dne 20598
mp 19718 2483 20599
intro 20600
gen 20601
mp 887 2483 20602
intro 20603
dne 20604
intro 20605
gen 20606
gen 20607
gen 20608
mp 1299 19691 20609
intro 20610
* 234 402
s 20612
= 10 20613
imp 20614 95
all 20615
imp 20616 95
* 0 20613
+ 20618 8
= 486 20619
imp 20620 95
all 20621
imp 20622 95
imp 20623 95
imp 20617 20624
imp 20625 95
imp 20626 95
all 20627
imp 1243 95
all 20629
imp 20630 95
= 4914 342
imp 20632 95
all 20633
imp 20634 95
imp 20635 95
imp 340 20636
imp 20637 95
imp 20638 95
all 20639
imp 20640 95
all 20641
spec 803 481 2483
spec 20642 350 20643
spec 20631 8 20644
= 175 20613
imp 20646 95
all 20647
imp 20648 95
+ 20618 20
= 486 20650
imp 20651 95
all 20652
imp 20653 95
imp 20654 95
imp 20649 20655
imp 20656 95
* 506 486
s 20658
= 10 20659
imp 20660 95
all 20661
imp 20662 95
* 0 20659
+ 20664 8
= 586 20665
imp 20666 95
all 20667
imp 20668 95
imp 20669 95
imp 20663 20670
imp 20671 95
= 175 1015
imp 20673 95
all 20674
imp 20675 95
* 0 1015
+ 20677 20
= 481 20678
imp 20679 95
all 20680
imp 20681 95
imp 20682 95
imp 20676 20683
imp 20684 95
= 10 1015
imp 20686 95
all 20687
imp 20688 95
+ 20677 8
= 481 20690
imp 20691 95
all 20692
imp 20693 95
imp 20694 95
imp 20689 20695
imp 20696 95
* 506 481
s 20698
= 175 20699
imp 20700 95
all 20701
imp 20702 95
* 0 20699
+ 20704 20
= 402 20705
imp 20706 95
all 20707
imp 20708 95
imp 20709 95
imp 20703 20710
imp 20711 95
= 10 20699
imp 20713 95
all 20714
imp 20715 95
+ 20704 8
= 402 20717
imp 20718 95
all 20719
imp 20720 95
imp 20721 95
imp 20716 20722
imp 20723 95
imp 20724 110
imp 20712 20725
* 606 402
s 20727
= 175 20728
imp 20729 95
all 20730
imp 20731 95
* 0 20728
+ 20733 20
= 486 20734
imp 20735 95
all 20736
imp 20737 95
imp 20738 95
imp 20732 20739
imp 20740 95
= 10 20728
imp 20742 95
all 20743
imp 20744 95
+ 20733 8
= 486 20746
imp 20747 95
all 20748
imp 20749 95
imp 20750 95
imp 20745 20751
imp 20752 95
imp 20753 110
imp 20741 20754
all 20755
* 234 486
s 20757
= 175 20758
imp 20759 95
all 20760
imp 20761 95
* 0 20758
+ 20763 20
= 586 20764
imp 20765 95
all 20766
imp 20767 95
imp 20768 95
imp 20762 20769
imp 20770 95
= 10 20758
imp 20772 95
all 20773
imp 20774 95
+ 20763 8
= 586 20776
imp 20777 95
all 20778
imp 20779 95
imp 20780 95
imp 20775 20781
imp 20782 95
imp 20783 110
imp 20771 20784
all 20785
all 20786
= 4914 733
imp 20788 95
all 20789
imp 20790 95
imp 20791 95
imp 731 20792
imp 20793 95
= 4914 745
imp 20795 95
all 20796
imp 20797 95
imp 20798 95
imp 744 20799
imp 20800 95
imp 20801 110
imp 20794 20802
all 20803
all 20804
all 20805
spec 758 350 2483
spec 20806 133 20807
spec 20787 20 20808
spec 20756 0 20809
spec 20726 8 20810
= 422 133
imp 20812 95
all 20813
imp 20814 95
= 638 350
imp 20816 95
all 20817
imp 20818 95
imp 20672 20724
imp 20819 20820
imp 485 20128
all 20822
spec 20823 20 2483
spec 20821 0 20824
mp 20815 20825 2483
mp 20626 20826 2483
mp 20697 20811 20827
mp 20685 20828 2483
subst 20672 0 8 20829 2483
mp 20657 2483 20830
intro 20831
gen 20832
mp 20628 20645 20833
intro 20834
dne 20835
intro 20836
intro 20837
intro 20838
gen 20839
gen 20840
gen 20841
gen 20842
gen 20843
gen 20844
gen 20845
mp 1268 20611 20846
intro 20847
imp 637 965
imp 226 20849
all 20850
+ 350 20
+ 20852 0
= 20853 8
imp 20854 95
all 20855
imp 20856 95
imp 20857 95
imp 20851 20858
imp 20859 95
imp 20860 95
imp 226 20861
imp 20862 95
imp 20863 95
all 20864
+ 481 118
+ 20866 0
= 20867 8
imp 20868 95
all 20869
imp 20870 95
imp 20871 95
imp 968 20872
imp 20873 95
imp 20874 95
imp 226 20875
imp 20876 95
imp 20877 95
all 20878
imp 20879 95
spec 978 119 2483
spec 20880 8 20881
imp 1243 349
imp 585 20883
all 20884
all 20885
imp 20886 95
imp 2277 20887
imp 20888 95
imp 20889 95
all 20890
imp 20891 95
imp 20892 95
all 20893
imp 20894 95
imp 1211 1182
imp 485 20896
all 20897
all 20898
imp 20899 95
all 20900
= 5074 8
imp 20902 95
all 20903
imp 20904 95
= 11 350
imp 20906 95
all 20907
imp 20908 95
imp 20909 965
imp 226 20910
all 20911
imp 1243 1182
imp 585 20913
all 20914
all 20915
imp 20916 95
all 20917
imp 20918 95
imp 5083 20919
imp 20912 20920
imp 226 20921
= 19572 8
imp 20923 95
all 20924
imp 20925 95
imp 20127 1182
imp 1119 20927
all 20928
all 20929
imp 20930 95
all 20931
imp 20932 95
imp 20926 20933
imp 968 20934
imp 226 20935
all 20936
+ 486 0
= 20938 8
imp 20939 95
all 20940
imp 20941 95
= 5140 1127
imp 20943 95
all 20944
imp 20945 95
imp 20946 95
imp 1125 20947
imp 20948 95
imp 20949 1182
imp 1119 20950
all 20951
all 20952
imp 20953 95
all 20954
imp 20955 95
imp 20942 20956
imp 968 20957
imp 226 20958
all 20959
all 20960
spec 1195 133 2483
spec 20961 118 20962
spec 20937 20 20963
spec 20922 0 20964
mp 226 20965 2483
mp 20851 20966 2483
= 5074 20852
imp 20968 95
all 20969
imp 20970 95
= 5079 20866
imp 20972 95
all 20973
imp 20974 95
imp 20871 5083
imp 20975 20976
= 19572 20
imp 20978 95
all 20979
imp 20980 95
imp 114 20926
imp 20981 20982
all 20983
spec 131 133 2483
spec 20984 18174 20985
spec 20977 0 20986
= 18174 18174
spec 20969 8 2483
refl 18174
law 20990
mp 20988 20989 20991
intro 20992
mp 20971 20987 20993
mp 20857 20994 2483
mp 20905 20967 20995
imp 20127 349
imp 3360 20997
all 20998
all 20999
imp 21000 95
imp 3482 21001
imp 21002 95
imp 21003 95
all 21004
imp 21005 95
imp 21006 95
all 21007
imp 21008 95
* 606 118
s 21010
= 638 21011
imp 21012 95
all 21013
imp 21014 95
* 0 21011
+ 21016 133
= 8 21017
imp 21018 95
all 21019
imp 21020 95
imp 21021 95
imp 21015 21022
imp 21023 95
= 133 19751
imp 21025 95
all 21026
imp 21027 95
imp 21028 95
imp 19749 21029
imp 21030 95
= 118 19751
imp 21032 95
all 21033
imp 21034 95
imp 21035 95
imp 19749 21036
imp 21037 95
imp 21031 21038
imp 585 21039
all 21040
all 21041
imp 21042 95
imp 21024 21043
imp 21044 95
imp 21045 95
all 21046
imp 20909 1047
imp 226 21048
all 21049
imp 5087 1105
imp 226 21051
all 21052
* 805 133
s 21054
= 175 21055
imp 21056 95
all 21057
imp 21058 95
* 0 21055
+ 21060 20
= 8 21061
imp 21062 95
all 21063
imp 21064 95
imp 21065 95
imp 21059 21066
imp 21067 95
= 350 1127
imp 21069 95
all 21070
imp 21071 95
imp 21072 95
imp 1125 21073
imp 21074 95
imp 21075 1141
imp 3360 21076
all 21077
all 21078
imp 21079 95
imp 21068 21080
imp 21081 95
imp 21082 95
all 21083
imp 21084 95
imp 537 21085
imp 21053 21086
imp 277 21087
imp 537 1003
imp 226 21089
all 21090
= 8 20678
imp 21092 95
all 21093
imp 21094 95
imp 21095 95
imp 20676 21096
imp 21097 95
= 481 1204
imp 21099 95
all 21100
imp 21101 95
imp 21102 95
imp 1202 21103
imp 21104 95
= 118 1204
imp 21106 95
all 21107
imp 21108 95
imp 21109 95
imp 1202 21110
imp 21111 95
imp 21105 21112
imp 1119 21113
all 21114
all 21115
imp 21116 95
imp 21098 21117
imp 21118 95
imp 21119 95
all 21120
imp 21121 95
imp 637 21122
imp 21091 21123
imp 999 21124
all 21125
spec 1157 0 2483
spec 1156 8 21127
spec 21126 118 21128
spec 21088 20 21129
mp 304 21130 2483
mp 21050 21131 2483
= 20867 20
imp 21133 95
all 21134
imp 21135 95
= 119 20866
imp 21137 95
all 21138
imp 21139 95
+ 402 133
= 134 21141
imp 21142 95
all 21143
imp 21144 95
+ 21141 0
= 21146 8
imp 21147 95
all 21148
imp 21149 95
imp 21150 1167
imp 21145 21151
= 5074 20
imp 21153 95
all 21154
imp 21155 95
imp 114 20905
imp 21156 21157
all 21158
spec 131 20 2483
spec 21159 20852 21160
spec 21152 8 21161
+ 20 350
= 21163 20852
spec 21138 350 2483
spec 18379 350 18380
mp 21164 21165 21166
intro 21167
mp 21140 21162 21168
mp 21136 21169 2483
mp 123 21132 21170
= 3291 3516
imp 21172 95
all 21173
imp 21174 95
+ 3521 481
= 20 21176
imp 21177 95
all 21178
imp 21179 95
imp 21180 95
imp 21175 21181
imp 21182 95
imp 20150 349
imp 3511 21184
all 21185
all 21186
imp 21187 95
imp 21183 21188
imp 21189 95
imp 21190 95
all 21191
imp 21192 95
imp 21193 95
all 21194
imp 21195 95
spec 21194 0 2483
imp 1243 21038
imp 585 21198
all 21199
all 21200
imp 21201 95
imp 21024 21202
imp 21203 95
spec 21004 20 2483
mp 21024 2483 2483
= 350 20049
imp 21207 95
all 21208
imp 21209 95
imp 21210 95
imp 20047 21211
imp 21212 95
= 133 20049
imp 21214 95
all 21215
imp 21216 95
imp 21217 95
imp 20047 21218
imp 21219 95
imp 21213 21220
imp 4865 21221
= 350 1204
imp 21223 95
all 21224
imp 21225 95
imp 21226 95
imp 1202 21227
imp 21228 95
imp 21105 21229
imp 3511 21230
all 21231
spec 21232 8 2483
spec 21222 0 21233
mp 585 21234 2483
* 234 586
s 21236
= 10 21237
imp 21238 95
all 21239
imp 21240 95
* 0 21237
+ 21242 8
= 4914 21243
imp 21244 95
all 21245
imp 21246 95
imp 21247 95
imp 21241 21248
imp 21249 95
imp 21250 21213
imp 4865 21251
imp 20150 21105
imp 3511 21253
all 21254
spec 21255 8 2483
spec 21252 0 21256
mp 585 21257 2483
mp 1243 21258 2483
mp 21031 21235 21259
intro 21260
intro 21261
gen 21262
gen 21263
mp 21201 21206 21264
intro 21265
mp 21204 21205 21266
intro 21267
mp 21006 21197 21268
intro 21269
intro 21270
mp 21042 2483 2483
intro 21272
intro 21273
mp 21044 2483 21274
intro 21275
dne 21276
mp 21042 21271 21277
intro 21278
intro 21206
intro 21280
mp 21044 2483 21281
intro 21282
dne 21283
mp 21024 21279 21284
intro 21285
mp 21045 21286 2483
mp 21196 2483 21287
intro 21288
gen 21289
mp 21047 21171 21290
intro 21291
dne 21292
mp 21009 2483 21293
intro 21294
gen 21295
mp 20901 20996 21296
intro 21297
dne 21298
intro 21299
mp 20857 2483 2483
intro 21301
intro 21302
mp 20859 2483 21303
intro 21304
dne 21305
mp 20857 21300 21306
intro 21307
mp 20851 2483 2483
intro 21309
intro 21310
mp 20859 2483 21311
intro 21312
dne 21313
mp 20851 21308 21314
intro 21315
mp 20860 2483 2483
intro 21317
intro 21318
mp 20862 2483 21319
intro 21320
dne 21321
mp 20860 21316 21322
intro 21323
mp 226 2483 2483
intro 21325
intro 21326
mp 20862 2483 21327
intro 21328
dne 21329
mp 226 21324 21330
intro 21331
mp 20863 21332 2483
mp 20895 2483 21333
intro 21334
gen 21335
mp 20865 20882 21336
intro 21337
dne 21338
gen 21339
gen 21340
gen 21341
gen 21342
mp 1228 20848 21343
intro 21344
imp 1211 21038
imp 4785 21346
all 21347
all 21348
imp 21349 95
all 21350
imp 21351 95
imp 537 21352
all 21353
= 28 20
imp 21355 95
all 21356
imp 21357 95
spec 21353 8 2483
spec 98 8 2483
mp 21358 21359 21360
intro 21361
= 175 506
imp 21363 95
all 21364
imp 21365 95
imp 21366 21346
all 21367
all 21368
imp 21369 95
all 21370
imp 21371 95
imp 256 21372
imp 21353 21373
all 21374
imp 334 1183
all 21376
all 21377
imp 21378 95
all 21379
imp 21380 95
imp 2784 21381
ind 21353
= 1 342
imp 21384 95
all 21385
imp 21386 95
imp 21387 95
imp 340 21388
imp 21389 95
imp 19758 21390
imp 334 21391
all 21392
all 21393
spec 21379 1 2483
= 175 20
imp 21396 95
all 21397
imp 21398 95
spec 187 8 2483
= 422 1
imp 21401 95
all 21402
imp 21403 95
imp 103 5251
imp 21404 21405
= 638 20
imp 21407 95
all 21408
imp 21409 95
imp 114 2818
imp 21410 21411
all 21412
spec 131 9 2483
spec 21413 1 21414
spec 21406 8 21415
mp 334 21416 2483
mp 2784 21417 2791
mp 21399 21400 21418
intro 21419
dne 21420
intro 21421
intro 21422
gen 21423
gen 21424
mp 21394 21395 21425
intro 21426
intro 21427
mp 21382 21383 21428
= 175 606
imp 21430 95
all 21431
imp 21432 95
imp 1243 1141
imp 21433 21434
all 21435
all 21436
imp 21437 95
all 21438
imp 21439 95
imp 20056 95
all 21441
imp 1211 95
all 21443
imp 21444 95
= 586 342
imp 21446 95
all 21447
imp 21448 95
imp 21449 95
imp 340 21450
imp 21451 95
imp 21452 95
all 21453
imp 21454 95
all 21455
spec 803 350 2483
spec 21456 133 21457
spec 21445 8 21458
imp 20127 21112
imp 809 21460
all 21461
all 21462
imp 21463 95
all 21464
imp 21465 95
* 506 350
s 21467
= 175 21468
imp 21469 95
all 21470
imp 21471 95
* 0 21468
+ 21473 20
= 8 21474
imp 21475 95
all 21476
imp 21477 95
imp 21478 95
imp 21472 21479
imp 21480 95
imp 21229 21112
imp 485 21482
all 21483
all 21484
imp 21485 95
imp 21481 21486
imp 21487 95
imp 21488 95
all 21489
= 65 481
imp 21491 95
all 21492
imp 21493 95
imp 20909 21494
imp 226 21495
all 21496
* 606 481
s 21498
= 175 21499
imp 21500 95
all 21501
imp 21502 95
* 0 21499
+ 21504 20
= 8 21505
imp 21506 95
all 21507
imp 21508 95
imp 21509 95
imp 21503 21510
imp 21511 95
= 481 1236
imp 21513 95
all 21514
imp 21515 95
imp 21516 95
imp 1234 21517
imp 21518 95
= 118 1236
imp 21520 95
all 21521
imp 21522 95
imp 21523 95
imp 1234 21524
imp 21525 95
imp 21519 21526
imp 585 21527
all 21528
all 21529
imp 21530 95
imp 21512 21531
imp 21532 95
imp 21533 95
all 21534
imp 21535 95
imp 20909 21536
imp 21497 21537
imp 4610 21538
= 222 481
imp 21540 95
all 21541
imp 21542 95
= 65 402
imp 21544 95
all 21545
imp 21546 95
imp 537 21547
imp 226 21548
all 21549
= 8 20650
imp 21551 95
all 21552
imp 21553 95
imp 21554 95
imp 20649 21555
imp 21556 95
= 402 20120
imp 21558 95
all 21559
imp 21560 95
imp 21561 95
imp 20118 21562
imp 21563 95
= 118 20120
imp 21565 95
all 21566
imp 21567 95
imp 21568 95
imp 20118 21569
imp 21570 95
imp 21564 21571
imp 1119 21572
all 21573
all 21574
imp 21575 95
imp 21557 21576
imp 21577 95
imp 21578 95
all 21579
imp 21580 95
imp 5087 21581
imp 21550 21582
imp 21543 21583
all 21584
= 486 1127
imp 21586 95
all 21587
imp 21588 95
imp 21589 95
imp 1125 21590
imp 21591 95
imp 21592 1141
imp 1119 21593
all 21594
all 21595
imp 21596 95
imp 1115 21597
imp 21598 95
imp 21599 95
all 21600
imp 21601 95
imp 537 21602
imp 1108 21603
imp 277 21604
all 21605
all 21606
spec 1157 8 2483
spec 21607 118 21608
spec 21585 20 21609
spec 21539 0 21610
mp 999 21611 2483
= 11 402
imp 21613 95
all 21614
imp 21615 95
imp 21616 21494
imp 226 21617
spec 21618 0 2483
mp 226 21619 2483
= 134 481
imp 21621 95
all 21622
imp 21623 95
= 28 350
imp 21625 95
all 21626
imp 21627 95
imp 20905 114
imp 21628 21629
spec 130 118 19624
spec 21630 350 21631
mp 637 21632 2483
mp 21624 21633 2483
mp 5087 21620 21634
intro 21635
intro 21636
gen 21637
mp 1006 21612 21638
= 19572 133
imp 21640 95
all 21641
imp 21642 95
imp 20942 114
imp 20268 21644
spec 130 481 19624
spec 21645 118 21646
* 506 402
s 21648
= 10 21649
imp 21650 95
all 21651
imp 21652 95
* 0 21649
+ 21654 8
= 486 21655
imp 21656 95
all 21657
imp 21658 95
imp 21659 95
imp 21653 21660
imp 21661 95
= 11 486
imp 21663 95
all 21664
imp 21665 95
imp 21662 21666
= 11 586
imp 21668 95
all 21669
imp 21670 95
imp 1243 21671
all 21672
= 11 4914
imp 21674 95
all 21675
imp 21676 95
imp 20638 21677
all 21678
all 21679
spec 1162 481 2483
spec 21680 350 21681
spec 21673 20 21682
spec 21667 0 21683
mp 20056 21684 2483
mp 21616 21647 21685
mp 21643 21686 2483
mp 637 21639 21687
imp 20150 21526
imp 5443 21689
all 21690
all 21691
imp 21692 95
all 21693
imp 21694 95
spec 21693 0 2483
= 8 350
imp 21697 95
= 422 402
imp 21699 95
all 21700
imp 21701 95
= 481 20776
imp 21703 95
all 21704
imp 21705 95
imp 21706 95
imp 20775 21707
imp 21708 95
= 133 20776
imp 21710 95
all 21711
imp 21712 95
imp 21713 95
imp 20775 21714
imp 21715 95
imp 21709 21716
imp 21702 21717
= 350 20120
imp 21719 95
all 21720
imp 21721 95
imp 21722 95
imp 20118 21723
imp 21724 95
imp 21564 21725
imp 3360 21726
all 21727
spec 21728 8 2483
spec 21718 0 21729
mp 485 21730 2483
* 234 4914
s 21732
= 10 21733
imp 21734 95
all 21735
imp 21736 95
* 0 21733
+ 21738 8
= 5140 21739
imp 21740 95
all 21741
imp 21742 95
imp 21743 95
imp 21737 21744
imp 21745 95
imp 21746 21709
imp 21702 21747
imp 20174 21564
imp 3360 21749
all 21750
spec 21751 8 2483
spec 21748 0 21752
mp 485 21753 2483
mp 20127 21754 2483
mp 21229 21731 21755
intro 21756
= 28 481
imp 21758 95
all 21759
imp 21760 95
spec 20270 350 20271
spec 20277 350 20278
mp 809 21763 2483
mp 21761 21762 21764
mp 21698 21765 2483
mp 485 21757 21766
mp 21112 2483 21767
intro 21768
* 9 486
s 21770
= 175 21771
imp 21772 95
all 21773
imp 21774 95
* 0 21771
+ 21776 20
= 133 21777
imp 21778 95
all 21779
imp 21780 95
imp 21781 95
imp 21775 21782
imp 21783 95
subst 2380 8 350 2483 5369
* 805 586
s 21786
= 10 21787
imp 21788 95
all 21789
imp 21790 95
* 0 21787
+ 21792 8
= 4914 21793
imp 21794 95
all 21795
imp 21796 95
imp 21797 95
imp 21791 21798
imp 21799 95
* 3336 486
s 21801
= 10 21802
imp 21803 95
all 21804
imp 21805 95
* 0 21802
+ 21807 8
= 133 21808
imp 21809 95
all 21810
imp 21811 95
imp 21812 95
imp 21806 21813
imp 21814 95
= 638 21787
imp 21816 95
all 21817
imp 21818 95
+ 21792 133
= 4914 21820
imp 21821 95
all 21822
imp 21823 95
imp 21824 95
imp 21819 21825
imp 21826 95
* 3336 4914
s 21828
= 2613 21829
imp 21830 95
all 21831
imp 21832 95
* 0 21829
+ 21834 350
= 5140 21835
imp 21836 95
all 21837
imp 21838 95
imp 21839 95
imp 21833 21840
imp 21841 95
= 10 21829
imp 21843 95
all 21844
imp 21845 95
+ 21834 8
= 5140 21847
imp 21848 95
all 21849
imp 21850 95
imp 21851 95
imp 21846 21852
imp 21853 95
imp 21854 6717
imp 21842 21855
* 5711 5140
s 21857
= 175 21858
imp 21859 95
all 21860
imp 21861 95
* 0 21858
+ 21863 20
= 5800 21864
imp 21865 95
all 21866
imp 21867 95
imp 21868 95
imp 21862 21869
imp 21870 95
= 10 21858
imp 21872 95
all 21873
imp 21874 95
+ 21863 8
= 5800 21876
imp 21877 95
all 21878
imp 21879 95
imp 21880 95
imp 21875 21881
imp 21882 95
imp 21883 110
imp 21871 21884
all 21885
* 234 5800
s 21887
= 175 21888
imp 21889 95
all 21890
imp 21891 95
* 0 21888
+ 21893 20
= 6293 21894
imp 21895 95
all 21896
imp 21897 95
imp 21898 95
imp 21892 21899
imp 21900 95
= 10 21888
imp 21902 95
all 21903
imp 21904 95
+ 21893 8
= 6293 21906
imp 21907 95
all 21908
imp 21909 95
imp 21910 95
imp 21905 21911
imp 21912 95
imp 21913 110
imp 21901 21914
all 21915
all 21916
= 20225 733
imp 21918 95
all 21919
imp 21920 95
imp 21921 95
imp 731 21922
imp 21923 95
= 20225 745
imp 21925 95
all 21926
imp 21927 95
imp 21928 95
imp 744 21929
imp 21930 95
imp 21931 110
imp 21924 21932
all 21933
all 21934
all 21935
spec 758 586 2483
spec 21936 486 21937
spec 21917 350 21938
spec 21886 118 21939
spec 21856 0 21940
mp 21827 21941 2483
mp 21800 21942 2483
subst 21815 118 0 21943 2483
intro 21944
* 9 4914
s 21946
= 175 21947
imp 21948 95
all 21949
imp 21950 95
* 0 21947
+ 21952 20
= 5140 21953
imp 21954 95
all 21955
imp 21956 95
imp 21957 95
imp 21951 21958
imp 21959 95
refl 350
law 21961
subst 4657 350 8 21785 21962
subst 21960 8 350 21963 2483
mp 21800 21945 21964
subst 21784 350 8 21785 21965
mp 21112 2483 21966
intro 21967
mp 21698 21769 21968
intro 21969
dne 21970
intro 21971
intro 21972
gen 21973
gen 21974
mp 21463 21696 21975
intro 21976
intro 21977
mp 21485 2483 2483
intro 21979
intro 21980
mp 21487 2483 21981
intro 21982
dne 21983
mp 21485 21978 21984
intro 21985
mp 21481 2483 2483
intro 21987
intro 21988
mp 21487 2483 21989
intro 21990
dne 21991
mp 21481 21986 21992
intro 21993
mp 21488 21994 2483
mp 21695 2483 21995
intro 21996
gen 21997
mp 21490 21688 21998
intro 21999
dne 22000
mp 21466 2483 22001
intro 22002
gen 22003
mp 21442 21459 22004
intro 22005
dne 22006
mp 21440 2483 22007
intro 22008
gen 22009
mp 21351 4191 22010
intro 22011
dne 22012
intro 22013
= 28 174
imp 22015 95
all 22016
imp 22017 95
imp 192 114
imp 22018 22019
spec 130 199 19624
spec 22020 20 22021
spec 108 0 2483
mp 108 22022 22023
mp 256 22024 2483
mp 537 22014 22025
intro 22026
intro 22027
gen 22028
mp 21375 21429 22029
mp 21354 21362 22030
intro 22031
intro 22032
intro 22033
gen 22034
gen 22035
gen 22036
gen 22037
mp 1196 21345 22038
intro 22039
mp 346 2483 2483
intro 22041
intro 22042
mp 348 2483 22043
intro 22044
dne 22045
+ 8 341
= 22047 133
spec 21626 341 2483
* 8 727
+ 20 22050
= 22051 0
subst 4628 133 342 2483 5219
spec 17730 341 17731
subst 22052 342 133 22053 22054
mp 22048 22049 22055
intro 22056
mp 21628 2483 22057
intro 22058
gen 22059
mp 345 22046 22060
intro 22061
dne 22062
intro 22063
gen 22064
gen 22065
gen 22066
gen 22067
mp 1163 22040 22068
intro 22069
s 5164
* 22071 0
* 21468 20
s 22073
= 22072 22074
imp 22075 95
all 22076
imp 22077 95
imp 281 22078
all 22079
imp 22080 95
all 22081
imp 210 1003
imp 226 22083
all 22084
* 9 481
s 22086
* 22087 0
* 20043 20
s 22089
= 22088 22090
imp 22091 95
all 22092
imp 22093 95
imp 256 22094
all 22095
imp 22096 95
all 22097
imp 22098 95
imp 22085 22099
imp 999 22100
spec 1067 20 2483
spec 22101 8 22102
mp 277 22103 2483
mp 1108 22104 2483
= 422 21468
imp 22106 95
all 22107
imp 22108 95
+ 21473 118
= 8 22110
imp 22111 95
all 22112
imp 22113 95
imp 22114 95
imp 22109 22115
imp 22116 95
imp 1211 21112
imp 485 22118
all 22119
all 22120
imp 22121 95
imp 22117 22122
imp 22123 95
imp 22124 95
all 22125
imp 22126 95
* 727 8
s 22128
* 726 350
+ 22130 20
* 22129 22131
+ 350 22132
= 22133 733
imp 22134 95
all 22135
imp 22136 95
imp 22137 95
imp 731 22138
imp 22139 95
* 21499 118
s 22141
* 21498 402
+ 22143 133
* 22142 22144
+ 402 22145
= 22146 1127
imp 22147 95
all 22148
imp 22149 95
imp 22150 95
imp 1125 22151
imp 22152 95
imp 1134 22153
imp 1119 22154
all 22155
all 22156
imp 22157 95
imp 22140 22158
imp 22159 95
s 712
* 335 133
+ 22162 8
* 22161 22163
+ 133 22164
spec 22125 22165 2483
= 28 726
imp 22167 95
all 22168
imp 22169 95
imp 127 20276
spec 181 8 2483
spec 22171 335 22172
= 134 726
imp 22174 95
all 22175
imp 22176 95
imp 20905 127
imp 5073 22178
= 134 20
imp 22180 95
all 22181
imp 22182 95
imp 114 1167
imp 22183 22184
all 22185
spec 131 8 2483
spec 22186 118 22187
spec 22179 335 22188
mp 3932 22189 2483
+ 18239 0
= 22191 726
imp 22192 95
all 22193
imp 22194 95
= 134 18239
imp 22196 95
all 22197
imp 22198 95
* 57 350
= 5074 22200
imp 22201 95
all 22202
imp 22203 95
+ 22200 0
= 22205 8
imp 22206 95
all 22207
imp 22208 95
imp 22209 20905
imp 22204 22210
= 5079 20
imp 22212 95
all 22213
imp 22214 95
imp 114 5083
imp 22215 22216
all 22217
spec 131 118 2483
spec 22218 18237 22219
spec 22211 335 22220
= 118 18237
imp 6717 20905
spec 116 118 2483
spec 22223 18237 22224
= 0 18239
refl 18237
law 22227
subst 22226 18237 118 18245 22228
mp 22222 22225 22229
mp 22199 22221 22230
= 134 133
imp 22232 95
all 22233
imp 22234 95
= 22205 507
imp 22236 95
all 22237
imp 22238 95
imp 20905 22239
imp 5029 22240
= 222 606
imp 22242 95
all 22243
imp 22244 95
+ 4341 0
= 22246 607
imp 22247 95
all 22248
imp 22249 95
imp 114 22250
imp 22245 22251
all 22252
= 22246 154
imp 22254 95
all 22255
imp 22256 95
imp 114 22257
imp 277 22258
all 22259
all 22260
spec 163 57 2483
spec 22261 174 22262
spec 22253 118 22263
spec 22241 118 22264
spec 232 20 2483
mp 5025 22265 22266
spec 98 118 2483
mp 22235 22267 22268
mp 22195 22231 22269
mp 22177 22190 22270
mp 22170 22173 22271
mp 731 2483 22272
* 0 22163
+ 22274 133
* 22275 336
+ 22276 8
= 22165 22277
spec 22135 22275 2483
s 1082
* 22280 22131
+ 350 22281
* 0 22131
+ 22283 350
* 22284 727
+ 22285 20
= 22282 22286
* 21468 0
s 22288
* 21467 481
+ 22290 8
* 22289 22291
+ 481 22292
* 0 22291
+ 22294 481
* 22295 21468
+ 22296 8
= 22293 22297
all 22298
* 21499 0
s 22300
* 21498 20
+ 22302 8
* 22301 22303
+ 20 22304
* 0 22303
+ 22306 20
* 22307 21499
+ 22308 8
= 22305 22309
all 22310
all 22311
spec 1080 335 2483
spec 22312 133 22313
spec 22299 8 22314
spec 22287 0 22315
mp 22278 22279 22316
intro 22317
mp 22137 22273 22318
intro 22319
mp 22140 2483 22320
* 1121 0
= 22322 22145
imp 22323 95
all 22324
imp 22325 95
* 20613 0
= 22327 8
imp 22328 95
all 22329
imp 22330 95
+ 486 8
= 22332 20650
imp 22333 95
all 22334
imp 22335 95
imp 22336 95
imp 20649 22337
imp 22338 95
imp 22331 22339
imp 20657 22340
+ 22290 118
* 22074 22342
= 175 20659
imp 22344 95
all 22345
imp 22346 95
+ 20664 20
= 586 22348
imp 22349 95
all 22350
imp 22351 95
imp 22352 95
imp 22347 22353
imp 22354 95
* 20659 0
= 22356 8
imp 22357 95
all 22358
imp 22359 95
+ 586 8
= 22361 22348
imp 22362 95
all 22363
imp 22364 95
imp 22365 95
imp 22347 22366
imp 22367 95
imp 22360 22368
imp 22355 22369
all 22370
= 175 21237
imp 22372 95
all 22373
imp 22374 95
+ 21242 20
= 4914 22376
imp 22377 95
all 22378
imp 22379 95
imp 22380 95
imp 22375 22381
imp 22382 95
* 21237 0
= 22384 8
imp 22385 95
all 22386
imp 22387 95
+ 4914 8
= 22389 22376
imp 22390 95
all 22391
imp 22392 95
imp 22393 95
imp 22375 22394
imp 22395 95
imp 22388 22396
imp 22383 22397
all 22398
all 22399
= 5140 733
imp 22401 95
all 22402
imp 22403 95
imp 22404 95
imp 731 22405
imp 22406 95
+ 5140 8
= 22408 733
imp 22409 95
all 22410
imp 22411 95
imp 22412 95
imp 731 22413
imp 22414 95
imp 1086 22415
imp 22407 22416
all 22417
all 22418
all 22419
spec 1100 481 2483
spec 22420 350 22421
spec 22400 8 22422
spec 22371 0 22423
spec 22341 22343 22424
mp 1134 22425 2483
= 22322 22142
imp 22427 95
all 22428
imp 22429 95
* 805 402
s 22431
* 22432 133
s 22433
= 22327 22434
imp 22435 95
all 22436
imp 22437 95
* 22434 8
= 22327 22439
imp 22440 95
all 22441
imp 22442 95
imp 22438 22443
= 22356 20
imp 22445 95
all 22446
imp 22447 95
= 22356 75
imp 22449 95
all 22450
imp 22451 95
imp 22448 22452
all 22453
spec 950 22071 2483
spec 22454 22074 22455
spec 22444 22342 22456
* 9 402
s 22458
* 22459 0
= 22460 22434
imp 22461 95
all 22462
imp 22463 95
imp 4614 22464
spec 22465 8 2483
mp 1119 22466 2483
mp 22430 22457 22467
mp 22326 22426 22468
intro 22469
intro 22470
gen 22471
gen 22472
mp 22157 22321 22473
intro 22474
mp 22160 22166 22475
intro 22476
mp 22127 2483 22477
intro 22478
gen 22479
mp 22082 22105 22480
intro 22481
dne 22482
intro 22483
intro 22484
intro 22485
gen 22486
gen 22487
gen 22488
gen 22489
mp 1158 22070 22490
intro 22491
mp 731 2483 2483
intro 22493
intro 22494
mp 739 2483 22495
intro 22496
dne 22497
mp 731 2483 22498
mp 737 2483 2483
intro 22500
intro 22501
mp 739 2483 22502
intro 22503
dne 22504
+ 481 20
= 22506 22110
imp 22507 95
all 22508
imp 22509 95
= 22288 20
imp 22511 95
all 22512
+ 402 118
+ 21504 133
= 22514 22515
imp 22516 95
all 22517
imp 22518 95
* 11 21468
+ 22520 118
= 22506 22521
spec 22517 11 2483
* 21 21499
+ 22524 133
= 18378 22525
* 8 21468
+ 22527 118
= 0 402
refl 481
law 22530
subst 22529 481 22528 2483 22531
* 20 21499
+ 22533 133
+ 22534 0
= 22535 22525
* 21499 8
= 0 22537
refl 22288
law 22539
subst 22538 22288 20 2483 22540
subst 2361 20 22288 22541 5414
+ 22534 22537
= 22543 0
* 133 350
* 0 22545
* 8 22545
+ 351 118
+ 22547 22548
+ 8 22549
+ 5276 22550
+ 22546 22551
+ 0 22552
= 0 22525
= 22525 0
+ 22547 351
+ 8 22556
+ 5276 22557
+ 22546 22558
+ 0 22559
+ 22560 118
* 20 6127
+ 22562 6718
+ 20 22563
+ 760 22564
+ 6128 22565
+ 8 22566
+ 22567 133
= 22568 0
+ 22559 118
+ 0 22570
+ 22566 133
+ 8 22572
= 22573 11
= 22572 0
+ 22558 118
+ 22546 22576
+ 22565 133
+ 6128 22578
+ 6128 0
= 22579 22580
= 22578 0
+ 22557 118
+ 5276 22583
+ 22564 133
+ 760 22585
+ 760 0
= 22586 22587
= 22585 0
+ 22556 118
+ 8 22590
+ 22563 133
+ 20 22592
= 22593 28
+ 22563 0
+ 6718 0
+ 22562 22596
= 22595 22597
* 118 6159
+ 22599 8
+ 22600 0
+ 22599 11
= 22601 22602
all 22603
spec 26 22547 2483
spec 22604 351 22605
spec 22598 118 22606
refl 22591
law 22608
subst 22594 22590 22549 22607 22609
+ 22564 0
+ 20 22595
= 22611 22612
spec 17740 22556 17741
spec 22613 118 22614
subst 22589 22591 22550 22610 22615
refl 22584
law 22617
subst 22588 22583 22550 22616 22618
+ 22565 0
+ 760 22611
= 22620 22621
+ 6121 8
+ 22623 0
+ 6121 11
= 22624 22625
all 22626
spec 26 5276 2483
spec 22627 22557 22628
spec 22622 118 22629
subst 22582 22584 22551 22619 22630
refl 22577
law 22632
subst 22581 22576 22551 22631 22633
+ 22566 0
+ 6128 22620
= 22635 22636
* 20 6159
+ 22638 8
+ 22639 0
+ 22638 11
= 22640 22641
all 22642
spec 26 22546 2483
spec 22643 22558 22644
spec 22637 118 22645
subst 22575 22577 22552 22634 22646
refl 22571
law 22648
subst 22574 22570 22552 22647 22649
+ 22567 0
+ 8 22635
= 22651 22652
spec 25 22559 17989
spec 22653 118 22654
subst 22569 22571 22553 22650 22655
= 22525 5205
= 22524 0
+ 22545 350
+ 57 22659
* 16 22660
+ 6127 481
+ 57 22662
* 18048 22663
= 22664 0
+ 22546 5276
+ 0 22666
+ 22667 22557
+ 6128 760
+ 8 22669
+ 22670 22564
= 22671 0
+ 22666 22557
+ 0 22673
+ 22669 22564
+ 8 22675
= 22676 11
+ 22669 0
+ 6128 22587
= 22678 22679
spec 22643 5276 22644
spec 22680 22557 22681
refl 22674
law 22683
subst 22677 22673 22559 22682 22684
+ 22670 0
+ 8 22678
= 22686 22687
spec 25 22666 17989
spec 22688 22557 22689
subst 22672 22674 22560 22685 22690
* 0 22660
* 8 22660
+ 22692 22693
* 8 22663
* 20 22663
+ 22695 22696
= 22697 0
+ 22667 22693
+ 22670 22696
= 22700 22686
= 22696 0
* 8 22659
+ 4477 22703
* 20 22662
+ 18655 22705
= 22706 0
+ 8 22703
+ 20 22705
= 22709 28
+ 6127 0
* 20 22711
+ 22562 76
= 22712 22713
spec 4443 22545 4444
spec 22714 350 22715
refl 22708
law 22717
subst 22710 22703 22556 22716 22718
+ 0 22705
= 22706 22720
spec 59 8 2483
refl 22704
law 22723
subst 22721 4477 8 22722 22724
subst 22707 22708 22557 22719 22725
* 20 222
+ 18655 76
= 22727 22728
spec 4443 57 4444
spec 22729 22659 22730
subst 22702 22704 22557 22726 22731
refl 22699
law 22733
subst 22701 22693 22557 22732 22734
+ 0 22696
= 22697 22736
= 22695 0
* 0 22659
+ 58 22739
* 8 22662
+ 4477 22741
= 22742 0
+ 0 22739
+ 8 22741
= 22745 11
* 8 22711
+ 6128 65
= 22747 22748
spec 79 22545 4513
spec 22749 350 22750
refl 22744
law 22752
subst 22746 22739 22666 22751 22753
+ 0 22741
= 22742 22755
refl 22740
law 22757
subst 22756 58 0 4500 22758
subst 22743 22744 22667 22754 22759
spec 4512 22659 4514
subst 22738 22740 22667 22760 22761
refl 22694
law 22763
subst 22737 22692 22667 22762 22764
subst 22698 22699 22668 22735 22765
* 18048 0
+ 65 76
= 22767 22768
spec 86 0 2483
spec 85 8 22770
spec 22769 22660 22771
subst 22665 22694 22668 22766 22772
subst 22665 22668 22560 22691 22773
* 16 21468
* 18048 21499
= 22776 22767
= 21499 0
+ 22659 57
+ 22662 57
= 22780 0
+ 57 350
+ 22545 22782
+ 6127 222
+ 57 22711
= 22784 22785
+ 6159 11
+ 6159 0
+ 8 22788
= 22787 22789
all 22790
spec 37 22545 2483
spec 22791 57 22792
spec 22786 350 22793
+ 350 57
+ 22545 22795
+ 481 57
+ 6127 22797
= 22798 22711
+ 0 481
= 5079 22800
spec 18 350 2483
spec 22801 57 22802
refl 22796
law 22804
subst 22799 22795 22782 22803 22805
+ 22662 0
+ 6127 5079
= 22807 22808
+ 6159 8
+ 22810 0
= 22811 22787
all 22812
spec 26 22545 2483
spec 22813 350 22814
spec 22809 57 22815
subst 22781 22796 22783 22806 22816
subst 22781 22783 22660 22794 22817
s 22659
= 0 22780
+ 22659 1
s 22821
+ 22662 1
s 22823
= 22824 199
add0 22659
law 22826
refl 22822
law 22828
subst 22825 22821 22659 22827 22829
addS 22659 1
law 22831
subst 22781 22822 22819 22830 22832
refl 22779
law 22834
subst 22820 22779 22819 22833 22835
= 21499 199
= 21498 0
+ 57 133
* 22839 350
* 22782 481
= 22841 0
+ 350 22545
spec 22801 22545 22802
+ 22200 22545
* 57 481
+ 22846 6127
+ 0 6127
= 22847 22848
spec 62 350 2483
refl 22845
law 22851
subst 22849 22200 350 22850 22852
* 22782 0
+ 61 4630
= 22854 22855
spec 3670 133 3671
spec 22856 350 22857
subst 22842 22845 22843 22853 22858
subst 22842 22843 22659 22844 22859
= 21498 5777
= 606 0
+ 133 57
= 5074 5208
spec 18 133 2483
spec 22864 57 22865
= 0 22795
= 22795 0
+ 133 1
s 22869
+ 350 1
s 22871
= 22872 199
add0 133
law 22874
refl 22870
law 22876
subst 22873 22869 133 22875 22877
addS 133 1
law 22879
subst 22868 22870 506 22878 22880
refl 22863
law 22882
subst 22867 22863 506 22881 22883
subst 22862 22863 22839 22866 22884
refl 21467
law 22886
subst 22861 506 22839 22885 22887
subst 22838 22840 22659 22860 22888
refl 21468
law 22890
subst 22837 21467 22659 22889 22891
subst 22778 22819 22779 22836 22892
subst 22778 22779 22660 22818 22893
refl 22775
law 22895
subst 22777 21468 22660 22894 22896
= 22524 21504
refl 22520
law 22899
subst 22898 11 16 17732 22900
subst 22658 22775 22661 22897 22901
subst 22658 22661 22560 22774 22902
refl 22521
law 22904
subst 22657 22520 22560 22903 22905
subst 22555 22561 22553 22656 22906
subst 22554 22521 22553 22907 22905
+ 22550 22667
+ 6718 133
+ 22562 22910
+ 20 22911
+ 22912 22670
= 22913 0
+ 5276 22549
+ 22546 22915
+ 0 22916
+ 8 22917
+ 760 22911
+ 6128 22919
+ 8 22920
+ 20 22921
= 22922 0
+ 8 22916
+ 0 22924
+ 20 22920
+ 8 22926
= 22927 11
= 22926 0
+ 8 22915
+ 22546 22930
+ 20 22919
+ 6128 22932
= 22933 22580
+ 20 22587
+ 760 28
= 22935 22936
spec 17723 5276 17724
spec 22937 22549 22938
refl 22931
law 22940
subst 22934 22930 22551 22939 22941
+ 20 22580
+ 6128 28
= 22943 22944
spec 17723 22546 17724
spec 22945 22915 22946
subst 22929 22931 22552 22942 22947
refl 22925
law 22949
subst 22928 22924 22552 22948 22950
spec 35 22916 17725
subst 22923 22925 22553 22951 22952
+ 22549 22667
+ 8 22954
+ 22911 22670
+ 20 22956
= 22957 28
= 22956 0
+ 5276 22548
+ 22546 22960
+ 0 22961
+ 22547 22962
+ 760 22910
+ 6128 22964
+ 8 22965
+ 22562 22966
= 22967 0
+ 22547 22961
+ 0 22969
+ 22562 22965
+ 8 22971
= 22972 11
= 22971 0
+ 22547 22960
+ 22546 22975
+ 22562 22964
+ 6128 22977
= 22978 22580
+ 22562 22587
+ 22562 0
+ 760 22981
= 22980 22982
+ 22599 0
+ 8 22984
= 22602 22985
all 22986
spec 37 22547 2483
spec 22987 5276 22988
spec 22983 22548 22989
refl 22976
law 22991
subst 22979 22975 22915 22990 22992
+ 22562 22580
+ 6128 22981
= 22994 22995
spec 22987 22546 22988
spec 22996 22960 22997
subst 22974 22976 22916 22993 22998
refl 22970
law 23000
subst 22973 22969 22916 22999 23001
+ 22562 11
+ 8 22981
= 23003 23004
spec 22987 0 22988
spec 23005 22961 23006
subst 22968 22970 22917 23002 23007
+ 22548 22667
+ 22547 23009
+ 22910 22670
+ 22562 23011
= 23012 22981
= 23011 0
+ 5276 118
+ 22546 23015
+ 0 23016
+ 351 23017
+ 760 133
+ 6128 23019
+ 8 23020
+ 6718 23021
= 23022 0
+ 351 23016
+ 0 23024
+ 6718 23020
+ 8 23026
= 23027 11
= 23026 0
+ 351 23015
+ 22546 23030
+ 6718 23019
+ 6128 23032
= 23033 22580
+ 6718 22587
+ 760 22596
= 23035 23036
+ 6869 11
+ 6869 0
+ 8 23039
= 23038 23040
all 23041
spec 37 351 2483
spec 23042 5276 23043
spec 23037 118 23044
refl 23031
law 23046
subst 23034 23030 22960 23045 23047
+ 6718 22580
+ 6128 22596
= 23049 23050
spec 23042 22546 23043
spec 23051 23015 23052
subst 23029 23031 22961 23048 23053
refl 23025
law 23055
subst 23028 23024 22961 23054 23056
+ 6718 11
+ 8 22596
= 23058 23059
spec 23042 0 23043
spec 23060 23016 23061
subst 23023 23025 22962 23057 23062
+ 118 22667
+ 351 23064
+ 133 22670
+ 6718 23066
= 23067 22596
= 23066 0
+ 118 22666
+ 0 23070
+ 133 22669
+ 8 23072
= 23073 11
= 23072 0
+ 118 5276
+ 22546 23076
+ 133 760
+ 6128 23078
= 23079 22580
spec 18146 5276 18147
refl 23077
law 23082
subst 23080 23076 23015 23081 23083
+ 133 22580
+ 6128 134
= 23085 23086
spec 18127 22546 18128
spec 23087 5276 23088
subst 23075 23077 23016 23084 23089
refl 23071
law 23091
subst 23074 23070 23016 23090 23092
spec 18068 22666 18134
subst 23069 23071 23017 23093 23094
refl 23065
law 23096
subst 23068 23064 23017 23095 23097
+ 22910 0
+ 6718 134
= 23099 23100
+ 6869 8
+ 23102 0
= 23103 23038
all 23104
spec 26 351 2483
spec 23105 118 23106
spec 23101 22667 23107
subst 23014 23065 23018 23098 23108
subst 23014 23018 22962 23063 23109
refl 23010
law 23111
subst 23013 23009 22962 23110 23112
+ 22911 0
+ 22562 23099
= 23114 23115
spec 22604 22548 22605
spec 23116 22667 23117
subst 22959 23010 22963 23113 23118
subst 22959 22963 22917 23008 23119
refl 22955
law 23121
subst 22958 22954 22917 23120 23122
+ 22912 0
+ 20 23114
= 23124 23125
spec 17740 22549 17741
spec 23126 22667 23127
subst 22914 22955 22918 23123 23128
subst 22914 22918 22553 22953 23129
+ 22550 22288
+ 22912 22537
= 23132 23124
= 22537 0
* 22660 0
* 22663 8
= 23136 0
* 22659 0
+ 61 23138
* 22662 8
+ 316 23140
= 23141 0
+ 0 23138
+ 8 23140
= 23144 11
= 23140 0
* 22545 0
+ 23147 4630
* 6127 8
+ 23149 4849
= 23150 0
+ 22546 4630
+ 6128 4849
= 23153 22580
= 6199 5777
spec 72 350 2483
spec 23155 0 23156
refl 23152
law 23158
subst 23154 4630 5276 23157 23159
+ 0 4849
= 23150 23161
= 23149 0
* 133 5276
* 350 760
= 23165 0
* 6651 350
* 351 0
* 8 4630
= 23168 23169
spec 91 133 6136
spec 23170 350 23171
* 4590 350
* 4824 481
= 23174 5777
= 4630 5276
spec 72 133 2483
spec 23176 0 23177
refl 23173
law 23179
subst 23175 4590 6651 23178 23180
= 0 23174
* 4824 0
* 350 65
= 23183 23184
* 4849 0
* 481 65
= 23186 23187
all 23188
spec 92 133 2483
spec 23189 0 23190
spec 23185 350 23191
subst 23182 23173 23164 23192 23180
subst 23166 23173 23167 23181 23193
subst 23166 23167 22546 23172 23194
* 133 4630
* 350 4849
= 23197 4630
refl 23196
law 23199
subst 23198 4630 5276 23157 23200
* 6127 0
* 350 6199
= 23202 23203
spec 23189 350 23190
spec 23204 0 23205
subst 23163 23196 23164 23201 23206
subst 23163 23164 22546 23195 23207
refl 23148
law 23209
subst 23162 23147 22546 23208 23210
subst 23151 23152 22666 23160 23211
* 22662 0
+ 23202 6199
= 23213 23214
* 22810 0
* 6159 0
+ 23217 65
= 23216 23218
all 23219
spec 86 22545 2483
spec 23220 350 23221
spec 23215 0 23222
subst 23146 23148 22666 23212 23223
refl 23143
law 23225
subst 23145 23138 22666 23224 23226
+ 0 23140
= 23141 23228
refl 23139
law 23230
subst 23229 61 0 17919 23231
subst 23142 23143 22667 23227 23232
* 22663 0
+ 61 23213
= 23234 23235
spec 3670 22659 3671
spec 23236 0 23237
subst 23137 23139 22667 23233 23238
= 22537 70
subst 23240 21468 22660 22894 22540
subst 23134 23135 22667 23239 23241
refl 23131
law 23243
subst 23133 22288 22667 23242 23244
+ 0 22537
= 22543 23246
= 22534 0
= 22534 5205
= 22533 0
= 22533 76
refl 22527
law 23252
subst 23251 21468 22660 22894 23253
subst 23250 22693 22557 22732 23254
refl 22528
law 23256
subst 23249 22527 22557 23255 23257
subst 23248 22583 22550 22616 23258
+ 22528 22288
refl 23260
law 23261
subst 23247 22528 22550 23259 23262
subst 22544 23131 22909 23245 23263
subst 22544 22909 22553 23130 23264
subst 22544 22553 22521 22908 23265
subst 22536 22288 20 22542 23266
subst 22526 22528 481 22532 23267
mp 22522 22523 23268
intro 23269
mp 22519 2483 23270
intro 23271
gen 23272
mp 22513 2483 23273
intro 23274
dne 23275
mp 22510 2483 23276
intro 23277
gen 23278
mp 736 22505 23279
intro 23280
dne 23281
mp 1091 22499 23282
intro 23283
intro 23284
intro 23285
gen 23286
gen 23287
gen 23288
gen 23289
gen 23290
mp 1101 22492 23291
intro 23292
* 508 2403
+ 118 23294
= 23295 0
* 0 447
* 0 17566
* 20 3430
* 0 23299
+ 20 17566
+ 8 23301
+ 23300 23302
+ 23298 23303
+ 23297 23304
+ 70 23305
* 8 2403
+ 23307 118
* 23308 506
+ 23309 20
= 0 23310
= 23310 0
+ 23300 23301
+ 23298 23313
+ 23297 23314
+ 70 23315
+ 23316 8
* 8 19784
* 8 17577
* 118 3592
* 8 23320
+ 118 17577
+ 23321 23322
+ 23319 23323
+ 23318 23324
+ 1357 23325
+ 23326 20
= 23327 0
+ 23315 8
+ 70 23329
+ 23325 20
+ 1357 23331
= 23332 4262
= 23331 0
+ 23314 8
+ 23297 23335
+ 23324 20
+ 23318 23337
+ 23318 0
= 23338 23339
= 23337 0
+ 23313 8
+ 23298 23342
+ 23323 20
+ 23319 23344
+ 23319 0
= 23345 23346
= 23344 0
+ 23301 8
+ 23300 23349
+ 23322 20
+ 23321 23351
+ 23321 0
= 23352 23353
= 23351 0
+ 8 17566
+ 20 23356
spec 18065 17566 18071
+ 17566 8
+ 20 23359
+ 17577 20
+ 118 23361
= 23362 119
+ 0 17577
= 17579 23364
spec 18 17566 2483
spec 23365 8 23366
refl 23360
law 23368
subst 23363 23359 23356 23367 23369
+ 23322 0
+ 118 17579
= 23371 23372
spec 18177 17566 18178
spec 23373 8 23374
subst 23355 23360 23357 23370 23375
subst 23355 23357 23302 23358 23376
refl 23350
law 23378
subst 23354 23349 23302 23377 23379
+ 23323 0
+ 23321 23371
= 23381 23382
* 350 350
* 133 23384
* 20 23385
+ 23386 8
+ 23387 0
+ 23386 11
= 23388 23389
all 23390
spec 26 23300 2483
spec 23391 23301 23392
spec 23383 8 23393
subst 23348 23350 23303 23380 23394
refl 23343
law 23396
subst 23347 23342 23303 23395 23397
+ 23324 0
+ 23319 23381
= 23399 23400
* 20 22545
+ 23402 8
+ 23403 0
+ 23402 11
= 23404 23405
all 23406
spec 26 23298 2483
spec 23407 23313 23408
spec 23401 8 23409
subst 23341 23343 23304 23398 23410
refl 23336
law 23412
subst 23340 23335 23304 23411 23413
+ 23325 0
+ 23318 23399
= 23415 23416
* 20 1269
+ 23418 8
+ 23419 0
+ 23418 11
= 23420 23421
all 23422
spec 26 23297 2483
spec 23423 23314 23424
spec 23417 8 23425
subst 23334 23336 23305 23414 23426
refl 23330
law 23428
subst 23333 23329 23305 23427 23429
+ 23326 0
+ 1357 23415
= 23431 23432
+ 23359 0
+ 17566 11
= 23434 23435
all 23436
spec 26 70 2483
spec 23437 23315 23438
spec 23433 8 23439
subst 23328 23330 23306 23430 23440
= 23310 45
= 23309 0
+ 23298 20
+ 70 23444
+ 57 118
* 23445 23446
+ 23319 118
+ 1357 23448
* 23449 22839
= 23450 0
+ 70 23297
+ 23452 23314
+ 1357 23318
+ 23454 0
+ 1357 23339
= 23455 23456
spec 23437 23297 23438
spec 23457 23314 23458
* 70 23446
* 23444 23446
+ 23460 23461
* 1357 22839
* 23448 22839
+ 23463 23464
= 23465 0
+ 23452 23461
+ 23454 23464
= 23468 23455
= 23464 0
+ 23298 23300
+ 23471 23301
+ 23319 23321
+ 23473 0
+ 23319 23353
= 23474 23475
spec 23407 23300 23408
spec 23476 23301 23477
* 23298 23446
* 20 23446
+ 23479 23480
* 23319 22839
* 118 22839
+ 23482 23483
= 23484 0
+ 23471 23480
+ 23473 23483
= 23487 23474
= 23483 0
+ 18655 17566
+ 18657 17577
= 23491 23364
refl 23490
law 23493
subst 23492 18655 20 18665 23494
spec 18672 118 18673
subst 23489 23490 23301 23495 23496
refl 23486
law 23498
subst 23488 23480 23301 23497 23499
+ 0 23483
= 23484 23501
= 23482 0
* 23298 57
* 23298 118
+ 23504 23505
* 23319 57
* 23319 133
+ 23507 23508
= 23509 0
+ 23298 23505
+ 23319 23508
= 23512 23346
= 23508 0
* 17566 118
* 0 23515
* 17577 133
* 8 23517
= 23518 65
* 17577 0
* 118 4590
= 23520 23521
* 2412 0
* 133 65
= 23523 23524
all 23525
spec 92 20 2483
spec 23526 118 23527
spec 23522 118 23528
refl 23516
law 23530
subst 23519 23515 23299 23529 23531
* 23319 0
* 8 23520
= 23533 23534
spec 91 17566 6136
spec 23535 118 23536
subst 23514 23516 23300 23532 23537
refl 23511
law 23539
subst 23513 23505 23300 23538 23540
+ 0 23508
= 23509 23542
spec 59 23298 2483
refl 23506
law 23545
subst 23543 23504 23298 23544 23546
subst 23510 23511 23471 23541 23547
* 23319 222
+ 23507 23533
= 23549 23550
* 23402 11
* 23402 8
* 23402 0
+ 23553 23554
= 23552 23555
all 23556
spec 80 23298 2483
spec 23557 57 23558
spec 23551 118 23559
subst 23503 23506 23471 23548 23560
refl 23481
law 23562
subst 23502 23479 23471 23561 23563
subst 23485 23486 23472 23500 23564
* 23448 0
+ 23533 939
= 23566 23567
* 23403 0
+ 23554 65
= 23569 23570
all 23571
spec 86 23298 2483
spec 23572 20 23573
spec 23568 23446 23574
subst 23470 23481 23472 23565 23575
subst 23470 23472 23314 23478 23576
refl 23467
law 23578
subst 23469 23461 23314 23577 23579
+ 0 23464
= 23465 23581
= 23463 0
* 70 57
* 70 118
+ 23584 23585
* 1357 57
* 1357 133
+ 23587 23588
= 23589 0
+ 70 23585
+ 1357 23588
= 23592 4262
spec 6135 118 6137
refl 23591
law 23595
subst 23593 23585 23297 23594 23596
+ 0 23588
= 23589 23598
spec 59 70 2483
refl 23586
law 23601
subst 23599 23584 70 23600 23602
subst 23590 23591 23452 23597 23603
* 1357 222
+ 23587 6133
= 23605 23606
* 17566 11
* 17566 8
* 17566 0
+ 23609 23610
= 23608 23611
all 23612
spec 80 70 2483
spec 23613 57 23614
spec 23607 118 23615
subst 23583 23586 23452 23604 23616
refl 23462
law 23618
subst 23582 23460 23452 23617 23619
subst 23466 23467 23453 23580 23620
* 23449 0
+ 6133 23566
= 23622 23623
* 23359 0
+ 23610 65
= 23625 23626
all 23627
spec 86 70 2483
spec 23628 23444 23629
spec 23624 23446 23630
subst 23451 23462 23453 23621 23631
subst 23451 23453 23316 23459 23632
* 23445 234
* 23449 506
= 23635 23622
+ 118 57
spec 18146 57 18147
= 0 22863
= 22863 0
+ 118 1
s 23641
= 22870 199
add0 118
law 23644
refl 23642
law 23646
subst 23643 23641 118 23645 23647
addS 118 1
law 23649
subst 23640 23642 234 23648 23650
refl 23637
law 23652
subst 23639 23637 234 23651 23653
subst 18547 23637 23446 23638 23654
refl 23634
law 23656
subst 23636 234 23446 23655 23657
* 0 506
= 23309 23659
= 23308 0
+ 70 23298
+ 23662 20
+ 1357 23319
+ 23664 0
+ 1357 23346
= 23665 23666
spec 23437 23298 23438
spec 23667 20 23668
= 23308 18378
= 23307 0
* 0 23356
* 8 28
+ 1357 65
= 23673 23674
spec 79 8 4513
spec 23675 17566 23676
= 23307 65
= 2403 0
= 2403 45
= 4590 6651
spec 72 118 2483
spec 23681 20 23682
refl 1070
law 23684
subst 23680 282 17566 23683 23685
subst 23679 23359 23356 23367 23686
refl 1073
law 23688
subst 23678 1070 23356 23687 23689
subst 23671 23672 23662 23677 23690
refl 1074
law 23692
subst 23670 1073 23662 23691 23693
subst 23661 23663 23445 23669 23694
refl 1075
law 23696
subst 23660 1074 23445 23695 23697
subst 23443 23634 23447 23658 23698
subst 23443 23447 23316 23633 23699
refl 1076
law 23701
subst 23442 1075 23316 23700 23702
subst 23312 23317 23306 23441 23703
subst 23311 1076 23306 23704 23702
+ 23300 23356
+ 23298 23706
+ 23297 23707
+ 70 23708
+ 20 23709
+ 20 17577
+ 23321 23711
+ 23319 23712
+ 23318 23713
+ 1357 23714
+ 118 23715
= 23716 0
+ 20 23708
+ 70 23718
+ 118 23714
+ 1357 23720
= 23721 4262
= 23720 0
+ 20 23707
+ 23297 23724
+ 118 23713
+ 23318 23726
= 23727 23339
= 23726 0
+ 20 23706
+ 23298 23730
+ 118 23712
+ 23319 23732
= 23733 23346
= 23732 0
+ 23300 23357
+ 118 23711
+ 23321 23737
= 23738 23353
refl 23736
law 23740
subst 23739 23357 23302 23358 23741
+ 118 23353
+ 23321 119
= 23743 23744
spec 18069 23300 18070
spec 23745 23356 23746
subst 23735 23736 23303 23742 23747
refl 23731
law 23749
subst 23734 23730 23303 23748 23750
+ 118 23346
+ 23319 119
= 23752 23753
spec 18069 23298 18070
spec 23754 23706 23755
subst 23729 23731 23304 23751 23756
refl 23725
law 23758
subst 23728 23724 23304 23757 23759
+ 118 23339
+ 23318 119
= 23761 23762
spec 18069 23297 18070
spec 23763 23707 23764
subst 23723 23725 23305 23760 23765
refl 23719
law 23767
subst 23722 23718 23305 23766 23768
+ 118 4262
+ 1357 119
= 23770 23771
spec 18069 70 18070
spec 23772 23708 23773
subst 23717 23719 23306 23769 23774
= 23295 119
= 23294 0
+ 0 855
+ 57 23778
* 23779 23356
+ 8 538
+ 57 23781
* 23782 23711
= 23783 0
+ 23297 23471
+ 70 23785
+ 23356 23786
+ 23318 23473
+ 1357 23788
+ 23711 23789
= 23790 0
+ 23300 17566
+ 23298 23792
+ 23297 23793
+ 70 23794
+ 8 23795
+ 23321 17577
+ 23319 23797
+ 23318 23798
+ 1357 23799
+ 20 23800
= 23801 0
+ 8 23794
+ 70 23803
+ 20 23799
+ 1357 23805
= 23806 4262
= 23805 0
+ 8 23793
+ 23297 23809
+ 20 23798
+ 23318 23811
= 23812 23339
= 23811 0
+ 8 23792
+ 23298 23815
+ 20 23797
+ 23319 23817
= 23818 23346
+ 20 23353
+ 23321 28
= 23820 23821
spec 17723 23300 17724
spec 23822 17566 23823
refl 23816
law 23825
subst 23819 23815 23706 23824 23826
+ 20 23346
+ 23319 28
= 23828 23829
spec 17723 23298 17724
spec 23830 23792 23831
subst 23814 23816 23707 23827 23832
refl 23810
law 23834
subst 23813 23809 23707 23833 23835
+ 20 23339
+ 23318 28
= 23837 23838
spec 17723 23297 17724
spec 23839 23793 23840
subst 23808 23810 23708 23836 23841
refl 23804
law 23843
subst 23807 23803 23708 23842 23844
+ 20 4262
+ 1357 28
= 23846 23847
spec 17723 70 17724
spec 23848 23794 23849
subst 23802 23804 23709 23845 23850
+ 17566 23786
+ 8 23852
+ 17577 23789
+ 20 23854
= 23855 28
= 23854 0
+ 17566 23785
+ 70 23858
+ 17577 23788
+ 1357 23860
= 23861 4262
= 23860 0
+ 17566 23471
+ 23297 23864
+ 17577 23473
+ 23318 23866
= 23867 23339
= 23866 0
+ 17566 23300
+ 23298 23870
+ 17577 23321
+ 23319 23872
= 23873 23346
spec 23365 23300 23366
refl 23871
law 23876
subst 23874 23870 23792 23875 23877
+ 17577 23346
+ 23319 17579
= 23879 23880
+ 22545 11
+ 22545 0
+ 8 23883
= 23882 23884
all 23885
spec 37 17566 2483
spec 23886 23298 23887
spec 23881 23300 23888
subst 23869 23871 23793 23878 23889
refl 23865
law 23891
subst 23868 23864 23793 23890 23892
+ 17577 23339
+ 23318 17579
= 23894 23895
spec 23886 23297 23887
spec 23896 23471 23897
subst 23863 23865 23794 23893 23898
refl 23859
law 23900
subst 23862 23858 23794 23899 23901
+ 17577 4262
+ 1357 17579
= 23903 23904
spec 23886 70 23887
spec 23905 23785 23906
subst 23857 23859 23795 23902 23907
refl 23853
law 23909
subst 23856 23852 23795 23908 23910
+ 23711 0
+ 20 17579
= 23912 23913
spec 17740 17566 17741
spec 23914 23786 23915
subst 23791 23853 23796 23911 23916
subst 23791 23796 23709 23851 23917
* 57 23356
* 23778 23356
+ 23919 23920
* 57 23711
* 23781 23711
+ 23922 23923
= 23924 0
+ 23356 23920
+ 23711 23923
= 23927 23912
= 23923 0
+ 23297 23300
+ 23662 23930
+ 23318 23321
+ 23664 23932
= 23933 0
+ 23298 23930
+ 70 23935
+ 23319 23932
+ 1357 23937
= 23938 4262
+ 23319 23339
+ 23318 23346
= 23940 23941
+ 23402 0
+ 8 23943
= 23405 23944
all 23945
spec 37 23298 2483
spec 23946 23297 23947
spec 23942 23300 23948
refl 23936
law 23950
subst 23939 23935 23785 23949 23951
spec 23667 23930 23668
subst 23934 23936 23786 23952 23953
* 855 23356
+ 23672 23955
* 8 23711
* 538 23711
+ 23957 23958
= 23959 0
+ 23662 23955
+ 23664 23958
= 23962 23665
= 23958 0
* 855 8
* 855 17566
+ 23965 23966
* 538 20
* 538 17577
+ 23968 23969
= 23970 0
+ 23297 23966
+ 23318 23969
= 23973 23339
= 23969 0
* 118 17566
* 0 23976
* 133 17577
* 8 23978
= 23979 65
= 23978 0
* 282 118
* 2327 133
= 23983 6651
refl 23982
law 23985
subst 23984 282 17566 23683 23986
= 0 23983
* 2327 0
* 133 939
= 23989 23990
all 23185
spec 92 118 2483
spec 23992 20 23993
spec 23991 118 23994
subst 23988 23982 23976 23995 23986
subst 23981 23982 23515 23987 23996
subst 23981 23515 23299 23529 23997
refl 23977
law 23999
subst 23980 23976 23299 23998 24000
* 538 0
* 8 4590
= 24002 24003
spec 91 118 6136
spec 24004 17566 24005
subst 23975 23977 23300 24001 24006
refl 23972
law 24008
subst 23974 23966 23300 24007 24009
+ 0 23969
= 23970 24011
= 23968 0
* 0 154
* 8 152
= 24015 65
spec 23681 8 23682
refl 24014
law 24018
subst 24016 154 447 24017 24019
spec 24004 8 24005
subst 24013 24014 23297 24020 24021
refl 23967
law 24023
subst 24012 23965 23297 24022 24024
subst 23971 23972 23930 24010 24025
* 538 28
+ 23968 24002
= 24027 24028
* 19320 11
* 19320 8
* 19320 0
+ 24031 24032
= 24030 24033
all 24034
spec 80 855 2483
spec 24035 8 24036
spec 24029 17566 24037
subst 23964 23967 23930 24026 24038
refl 23961
law 24040
subst 23963 23955 23930 24039 24041
+ 0 23958
= 23959 24043
refl 23956
law 24045
subst 24044 23672 23662 23677 24046
subst 23960 23961 23931 24042 24047
* 23781 0
+ 65 24002
= 24049 24050
spec 85 855 22770
spec 24051 23356 24052
subst 23929 23956 23931 24048 24053
subst 23929 23931 23786 23954 24054
refl 23926
law 24056
subst 23928 23920 23786 24055 24057
+ 0 23923
= 23924 24059
= 23922 0
+ 316 17627
* 57 17577
+ 4341 24063
= 24064 0
+ 8 17627
+ 20 24063
= 24067 28
spec 62 17566 2483
refl 24066
law 24070
subst 24068 17627 17566 24069 24071
+ 0 24063
= 24064 24073
refl 24062
law 24075
subst 24074 316 8 4364 24076
subst 24065 24066 23356 24072 24077
* 57 28
+ 4341 61
= 24079 24080
spec 3650 8 3651
spec 24081 17566 24082
subst 24061 24062 23356 24078 24083
refl 23921
law 24085
subst 24060 23919 23356 24084 24086
subst 23925 23926 23787 24058 24087
* 23782 0
+ 61 24049
= 24089 24090
spec 3670 23778 3671
spec 24091 23356 24092
subst 23784 23921 23787 24088 24093
subst 23784 23787 23709 23918 24094
* 23779 1070
* 23782 2403
= 24097 24089
refl 24096
law 24099
subst 24098 1070 23356 23687 24100
* 0 2403
= 23294 24102
= 508 0
+ 23778 57
+ 23781 57
= 24106 0
+ 57 855
+ 0 24108
spec 17896 855 17898
+ 855 57
+ 0 24111
+ 538 57
+ 8 24113
= 24114 11
+ 0 538
= 19315 24116
spec 18 855 2483
spec 24117 57 24118
refl 24112
law 24120
subst 24115 24111 24108 24119 24121
+ 23781 0
+ 8 19315
= 24123 24124
spec 25 855 17989
spec 24125 57 24126
subst 24107 24112 24109 24122 24127
subst 24107 24109 23779 24110 24128
s 23778
= 0 24106
+ 23778 1
s 24132
+ 23781 1
s 24134
= 24135 199
add0 23778
law 24137
refl 24133
law 24139
subst 24136 24132 23778 24138 24140
addS 23778 1
law 24142
subst 24107 24133 24130 24141 24143
refl 24105
law 24145
subst 24131 24105 24130 24144 24146
= 508 199
= 507 0
* 23446 0
* 22839 8
= 24151 0
+ 61 939
+ 316 2412
= 24154 0
+ 0 939
+ 8 2412
= 24157 11
spec 23681 0 23682
refl 24156
law 24160
subst 24158 939 855 24159 24161
+ 0 2412
= 24154 24163
refl 24153
law 24165
subst 24164 61 0 17919 24166
subst 24155 24156 23778 24162 24167
* 22839 0
+ 61 4590
= 24169 24170
spec 3670 118 3671
spec 24171 0 24172
subst 24152 24153 23778 24168 24173
= 507 70
refl 239
law 24176
subst 24175 234 23446 23655 24177
subst 24149 24150 23778 24174 24178
refl 1069
law 24180
subst 24148 239 23778 24179 24181
subst 24104 24130 24105 24147 24182
subst 24104 24105 23779 24129 24183
refl 1071
law 24185
subst 24103 1069 23779 24184 24186
subst 23777 24096 23780 24101 24187
subst 23777 23780 23709 24095 24188
refl 1072
law 24190
subst 23776 1071 23709 24189 24191
subst 23296 23710 23306 23775 24192
subst 23296 23306 1076 23705 24193
gen 24194
gen 24195
gen 24196
gen 24197
mp 1081 23293 24198
intro 24199
imp 256 22078
all 24201
imp 24202 95
all 24203
imp 24204 95
imp 210 24205
all 24206
spec 24206 0 2483
spec 98 0 2483
mp 98 24208 24209
intro 24210
imp 238 22078
all 24212
imp 24213 95
all 24214
imp 24215 95
imp 390 24216
imp 24206 24217
all 24218
= 10 1
imp 24220 95
all 24221
imp 24222 95
imp 24223 1059
all 24224
imp 24225 95
all 24226
imp 24227 95
imp 103 24228
ind 24206
s 5097
* 24231 0
* 336 1
s 24233
= 24232 24234
imp 24235 95
all 24236
imp 24237 95
imp 24223 24238
all 24239
spec 24226 1 2483
spec 187 0 2483
imp 103 192
imp 334 24243
= 422 20
imp 24245 95
all 24246
imp 24247 95
imp 114 5251
imp 24248 24249
all 24250
spec 131 199 2483
spec 24251 1 24252
spec 24244 0 24253
mp 24223 24254 2483
mp 103 24255 5314
mp 186 24242 24256
intro 24257
dne 24258
intro 24259
gen 24260
mp 24240 24241 24261
intro 24262
intro 24263
mp 24229 24230 24264
spec 22020 8 22021
mp 108 24266 22023
mp 390 24267 2483
mp 210 2483 24268
= 10 506
imp 24270 95
all 24271
imp 24272 95
* 21499 20
s 24274
= 22088 24275
imp 24276 95
all 24277
imp 24278 95
imp 24273 24279
all 24280
imp 24281 95
all 24282
imp 24283 95
* 1015 8
= 24285 22289
imp 24286 95
all 24287
imp 24288 95
imp 24289 95
all 24290
= 119 118
imp 24292 95
all 24293
imp 24294 95
* 1121 8
= 24296 22301
imp 24297 95
all 24298
imp 24299 95
imp 24300 95
all 24301
imp 24302 95
imp 281 24303
imp 22235 24304
imp 21497 24305
imp 4610 24306
imp 5087 21547
imp 226 24308
all 24309
* 1198 8
s 22327
= 24311 24312
imp 24313 95
all 24314
imp 24315 95
imp 24316 95
all 24317
imp 24318 95
imp 390 24319
imp 21628 24320
imp 24310 24321
imp 21543 24322
all 24323
= 222 402
imp 24325 95
all 24326
imp 24327 95
= 65 486
imp 24329 95
all 24330
imp 24331 95
imp 637 24332
imp 226 24333
all 24334
* 1230 8
* 20758 0
s 24337
= 24336 24338
imp 24339 95
all 24340
imp 24341 95
imp 24342 95
all 24343
imp 24344 95
imp 390 24345
imp 1010 24346
imp 24335 24347
imp 24328 24348
all 24349
all 24350
spec 1031 118 2483
spec 24351 20 24352
spec 24324 20 24353
spec 24307 8 24354
mp 999 24355 2483
mp 1006 24356 2483
spec 98 20 2483
mp 24295 24357 24358
mp 1251 24359 2483
= 10 606
imp 24361 95
all 24362
imp 24363 95
* 22432 20
s 24365
= 22460 24366
imp 24367 95
all 24368
imp 24369 95
imp 24364 24370
all 24371
imp 24372 95
all 24373
imp 24374 95
= 10 805
imp 24376 95
all 24377
imp 24378 95
* 21771 0
* 21802 20
s 24381
= 24380 24382
imp 24383 95
all 24384
imp 24385 95
imp 24379 24386
all 24387
imp 24388 95
all 24389
imp 24390 95
* 133 24366
+ 24392 20
* 22432 24393
s 24394
= 22460 24395
imp 24396 95
all 24397
imp 24398 95
imp 24364 24399
all 24400
* 20 22289
+ 24402 0
spec 24389 24403 2483
* 1230 0
= 24405 8
imp 24406 95
all 24407
imp 24408 95
s 22537
* 22142 24410
* 118 24410
+ 24412 8
* 21499 24413
s 24414
= 0 24395
* 22432 0
s 24417
* 133 24418
+ 24419 0
* 22432 24420
s 24421
* 22434 24418
= 24422 24423
* 21802 0
s 24425
* 8 24426
+ 24427 0
* 21802 24428
s 24429
* 21802 8
s 24431
* 24432 24426
= 24430 24433
all 24434
spec 1042 21499 2483
spec 24435 118 24436
spec 24424 8 24437
refl 24415
law 24439
subst 24416 24415 24411 24438 24440
imp 4555 95
* 22434 24366
= 22460 24443
imp 24444 95
all 24445
imp 24446 95
* 21802 350
s 24448
= 24405 24449
imp 24450 95
all 24451
imp 24452 95
* 24449 8
= 24405 24454
imp 24455 95
all 24456
imp 24457 95
imp 24453 24458
= 22384 20
imp 24460 95
all 24461
imp 24462 95
= 22384 75
imp 24464 95
all 24465
imp 24466 95
imp 24463 24467
all 24468
* 199 481
s 24470
spec 950 24471 2483
spec 24469 22142 24472
spec 24459 24410 24473
= 24380 24449
imp 24475 95
all 24476
imp 24477 95
imp 4614 24478
spec 24479 0 2483
spec 216 0 2483
spec 215 133 24481
spec 953 0 2483
spec 952 133 24483
mp 24364 24484 2483
mp 20909 24482 24485
mp 24442 24486 2483
mp 2411 24480 24487
mp 22464 24474 24488
mp 24447 2483 24489
intro 24490
* 21802 118
s 24492
* 24449 24493
= 24380 24494
imp 24495 95
all 24496
imp 24497 95
subst 5376 0 133 2483 5378
* 805 486
s 24500
* 24501 0
= 24502 8
imp 24503 95
all 24504
imp 24505 95
* 24410 22142
= 0 24443
* 22434 0
* 0 22434
= 24509 24510
spec 72 22142 2483
spec 24511 24410 24512
refl 24411
law 24514
subst 24508 24411 24507 24513 24515
* 20728 0
= 24517 24366
imp 24518 95
all 24519
imp 24520 95
= 24502 24493
imp 24522 95
all 24523
imp 24524 95
* 24493 8
= 24502 24526
imp 24527 95
all 24528
imp 24529 95
imp 24525 24530
* 3336 586
s 24532
* 24533 0
= 24534 20
imp 24535 95
all 24536
imp 24537 95
= 24534 75
imp 24539 95
all 24540
imp 24541 95
imp 24538 24542
all 24543
spec 950 20699 2483
spec 24544 24410 24545
spec 24531 22142 24546
* 20699 20
= 24548 24410
spec 24519 20 2483
mp 24549 24550 2483
intro 24551
mp 24521 24547 24552
subst 24506 24507 24411 24516 24553
subst 24498 133 0 24499 24554
mp 24447 2483 24555
intro 24556
mp 24442 24491 24557
intro 24558
dne 24559
subst 24409 24411 24415 24441 24560
intro 24561
gen 24562
mp 24401 24404 24563
intro 24564
mp 24391 2483 24565
intro 24566
gen 24567
mp 24288 2483 24568
intro 24569
dne 24570
mp 24375 2483 24571
intro 24572
gen 24573
mp 24291 24360 24574
intro 24575
dne 24576
mp 24284 2483 24577
intro 24578
gen 24579
mp 24204 24269 24580
intro 24581
dne 24582
intro 24583
intro 24584
gen 24585
mp 24219 24265 24586
mp 24207 24211 24587
intro 24588
intro 24589
gen 24590
gen 24591
mp 1068 24200 24592
intro 24593
s 154
* 20 24595
+ 24596 8
* 118 24597
s 24598
= 24599 0
* 20 20
* 8 24601
* 0 24602
+ 24603 17570
+ 57 24604
s 282
* 24606 24595
= 0 24607
= 24607 0
+ 57 1357
+ 57 4280
* 24610 24611
+ 57 17566
+ 57 447
* 24613 24614
= 24615 0
+ 24603 1357
+ 24611 24617
* 8 23299
+ 24619 17566
+ 24614 24620
= 24621 0
+ 4280 24617
+ 57 24623
+ 447 24620
+ 57 24625
= 24626 222
+ 24619 0
+ 447 24628
+ 24619 17572
= 24629 24630
+ 19784 11
+ 19784 0
+ 8 24633
= 24632 24634
all 24635
spec 37 4280 2483
spec 24636 24603 24637
spec 24631 1357 24638
refl 24624
law 24640
subst 24627 24623 24604 24639 24641
+ 24614 0
+ 57 17572
= 24643 24644
spec 2685 4280 2686
spec 24645 24617 24646
subst 24622 24624 24605 24642 24647
* 57 24611
* 1357 24611
+ 24649 24650
* 57 24614
* 17566 24614
+ 24652 24653
= 24654 0
+ 24611 24650
+ 24614 24653
= 24657 24643
= 24653 0
+ 1357 24603
spec 17592 24603 17593
* 1357 4280
+ 23587 24662
* 17566 57
* 17566 447
+ 24664 24665
= 24666 0
+ 1357 24662
+ 17566 24665
= 24669 17574
= 24665 0
* 0 24601
* 8 24672
* 8 3430
* 20 24674
= 24675 0
* 70 24601
spec 6135 24601 6137
* 65 24601
* 75 3430
* 0 3430
= 24680 24681
refl 24679
law 24683
subst 24682 65 70 4283 24684
= 0 24680
spec 90 24601 6176
subst 24686 24679 24673 24687 24684
subst 24676 24679 24677 24685 24688
subst 24676 24677 24603 24678 24689
* 20 4280
* 8 24691
* 118 447
* 20 24693
= 24694 76
= 24693 0
* 4280 20
* 447 0
* 8 939
= 24698 24699
spec 91 20 6136
spec 24700 20 24701
* 76 20
* 154 118
= 24704 855
refl 24703
law 24706
subst 24705 76 4280 17615 24707
= 0 24704
spec 23526 0 23527
spec 6173 20 24710
subst 24709 24703 24691 24711 24707
subst 24696 24703 24697 24708 24712
subst 24696 24697 24672 24702 24713
refl 24692
law 24715
subst 24695 24691 24672 24714 24716
* 20 939
= 23610 24718
spec 6174 20 6175
spec 24719 4280 24720
subst 24671 24692 24673 24717 24721
subst 24671 24673 24603 24690 24722
refl 24668
law 24724
subst 24670 24662 24603 24723 24725
+ 0 24665
= 24666 24727
spec 59 1357 2483
refl 24663
law 24730
subst 24728 23587 1357 24729 24731
subst 24667 24668 24660 24726 24732
* 17566 222
+ 24664 23610
= 24734 24735
* 17577 11
* 17577 8
+ 24738 23520
= 24737 24739
all 24740
spec 80 1357 2483
spec 24741 57 24742
spec 24736 4280 24743
subst 24659 24663 24660 24733 24744
subst 24659 24660 24617 24661 24745
refl 24656
law 24747
subst 24658 24650 24617 24746 24748
+ 0 24653
= 24654 24750
= 24652 0
* 57 4280
+ 3629 24753
* 57 447
+ 3629 24755
= 24756 0
+ 57 24753
+ 57 24755
= 24759 222
spec 62 4280 2483
refl 24758
law 24762
subst 24760 24753 4280 24761 24763
+ 0 24755
= 24756 24765
refl 24754
law 24767
subst 24766 3629 57 3634 24768
subst 24757 24758 24611 24764 24769
spec 3646 4280 3652
subst 24752 24754 24611 24770 24771
refl 24651
law 24773
subst 24751 24649 24611 24772 24774
subst 24655 24656 24618 24749 24775
* 24613 0
+ 61 23610
= 24777 24778
spec 3670 1357 3671
spec 24779 24611 24780
subst 24616 24651 24618 24776 24781
subst 24616 24618 24605 24648 24782
* 24610 1033
* 24613 24595
= 24785 24777
= 24595 0
+ 4280 57
+ 0 447
= 17572 24789
spec 18 4280 2483
spec 24790 57 24791
s 4280
+ 447 57
= 0 24794
= 24794 0
+ 4280 1
s 24797
+ 447 1
s 24799
= 24800 199
add0 4280
law 24802
refl 24798
law 24804
subst 24801 24797 4280 24803 24805
addS 4280 1
law 24807
subst 24796 24798 24793 24806 24808
refl 24788
law 24810
subst 24795 24788 24793 24809 24811
= 24595 199
refl 1033
law 24814
subst 24813 76 4280 17615 24815
subst 24787 24793 24788 24812 24816
subst 24787 24788 24611 24792 24817
refl 24784
law 24819
subst 24786 1033 24611 24818 24820
* 0 24595
= 24607 24822
= 24606 0
+ 1357 57
spec 17592 57 17593
s 1357
+ 17566 57
= 0 24828
= 24828 0
+ 1357 1
s 24831
+ 17566 1
s 24833
= 24834 199
add0 1357
law 24836
refl 24832
law 24838
subst 24835 24831 1357 24837 24839
addS 1357 1
law 24841
subst 24830 24832 24827 24840 24842
refl 24825
law 24844
subst 24829 24825 24827 24843 24845
= 24606 199
refl 1038
law 24848
subst 24847 75 1357 17648 24849
subst 24824 24827 24825 24846 24850
subst 24824 24825 24610 24826 24851
refl 1039
law 24853
subst 24823 1038 24610 24852 24854
subst 24609 24784 24612 24821 24855
subst 24609 24612 24605 24783 24856
subst 24608 1039 24605 24857 24854
+ 24604 57
+ 447 17566
+ 24619 24860
+ 24861 57
= 24862 0
+ 57 17570
+ 24603 24864
+ 24619 222
+ 57 24628
= 24866 24867
* 20 23320
+ 24869 11
+ 24869 0
+ 8 24871
= 24870 24872
all 24873
spec 37 24603 2483
spec 24874 57 24875
spec 24868 17570 24876
+ 17570 57
+ 24603 24878
+ 24860 57
+ 24619 24880
= 24881 24628
= 24880 0
+ 4280 24610
+ 447 222
= 24885 24644
spec 24636 57 24637
spec 24886 1357 24887
+ 4280 24825
+ 447 24828
= 24890 17572
refl 24889
law 24892
subst 24891 24825 24610 24826 24893
+ 24860 0
= 24895 17575
+ 19784 8
+ 24897 0
= 24898 24632
all 24899
spec 26 4280 2483
spec 24900 1357 24901
spec 24896 57 24902
subst 24883 24889 24884 24894 24903
subst 24883 24884 24864 24888 24904
refl 24879
law 24906
subst 24882 24878 24864 24905 24907
+ 24861 0
+ 24619 24895
= 24909 24910
+ 24869 8
+ 24912 0
= 24913 24870
all 24914
spec 26 24603 2483
spec 24915 17570 24916
spec 24911 57 24917
subst 24863 24879 24865 24908 24918
subst 24863 24865 24605 24877 24919
s 24604
= 0 24862
+ 24604 1
s 24923
+ 24861 1
s 24925
= 24926 199
add0 24604
law 24928
refl 24924
law 24930
subst 24927 24923 24604 24929 24931
addS 24604 1
law 24933
subst 24863 24924 24921 24932 24934
refl 24859
law 24936
subst 24922 24859 24921 24935 24937
= 24599 199
= 24598 0
* 0 1357
+ 24941 8
+ 0 24942
* 20 24943
* 8 17566
+ 24945 20
+ 8 24946
* 118 24947
= 24948 0
* 20 24942
+ 76 24950
* 118 24946
+ 154 24952
= 24953 0
+ 4280 24950
+ 447 24952
= 24956 17572
= 24952 0
* 20 24941
+ 24959 75
* 118 24945
+ 24961 282
= 24962 0
+ 24603 75
+ 24619 282
= 24965 24628
refl 24964
law 24967
subst 24966 75 1357 17648 24968
= 24962 17685
= 24961 0
* 20 1357
* 0 24972
* 8 23976
= 24974 65
= 23976 0
* 1357 20
spec 24719 20 24720
* 75 20
= 23982 855
refl 24979
law 24981
subst 24980 75 1357 17648 24982
= 0 23982
* 282 0
* 118 76
= 24985 24986
spec 23526 8 23527
spec 24987 20 24988
subst 24984 24979 24972 24989 24982
subst 24976 24979 24977 24983 24990
subst 24976 24977 24602 24978 24991
refl 24973
law 24993
subst 24975 24972 24602 24992 24994
* 4280 1357
spec 24700 1357 24701
* 76 1357
* 154 17566
= 24999 23298
refl 24998
law 25001
subst 25000 76 4280 17615 25002
= 0 24999
spec 6173 1357 24710
subst 25004 24998 24959 25005 25002
subst 24971 24998 24996 25003 25006
subst 24971 24996 24973 24997 25007
subst 24971 24973 24603 24995 25008
refl 24960
law 25010
subst 24970 24959 24603 25009 25011
subst 24963 24964 24617 24969 25012
+ 24945 0
* 118 25014
+ 24961 939
= 25015 25016
spec 17697 24941 17698
spec 25017 8 25018
subst 24958 24960 24617 25013 25019
refl 24955
law 25021
subst 24957 24950 24617 25020 25022
+ 0 24952
= 24953 25024
refl 24951
law 25026
subst 25025 76 4280 17615 25027
subst 24954 24955 24623 25023 25028
spec 4442 24942 17711
subst 24949 24951 24623 25029 25030
subst 24949 24623 24604 24639 25031
= 24598 939
= 24597 0
+ 24942 0
+ 24946 8
= 25036 0
+ 24941 16
+ 24945 11
+ 8 25014
= 25039 25040
* 20 17577
+ 25042 11
+ 25042 0
+ 8 25044
= 25043 25045
all 25046
spec 37 24941 2483
spec 25047 0 25048
spec 25041 8 25049
+ 24941 11
+ 24945 21
= 25052 25014
refl 25051
law 25054
subst 25053 11 16 17732 25055
+ 24946 0
+ 24945 28
= 25057 25058
+ 25042 8
+ 25060 0
= 25061 25043
all 25062
spec 26 24941 2483
spec 25063 8 25064
spec 25059 0 25065
subst 25037 25051 25038 25056 25066
subst 25037 25038 24943 25050 25067
= 24597 16
= 24596 0
* 8 24611
* 20 24614
= 25072 0
+ 8 24941
spec 17730 24941 17731
* 8 4280
+ 4477 25076
* 20 447
+ 18655 25078
= 25079 0
+ 8 25076
+ 20 25078
= 25082 28
= 25078 0
* 70 20
spec 6135 20 6137
* 65 20
* 75 118
= 25088 855
refl 25087
law 25090
subst 25089 65 70 4283 25091
= 0 25088
spec 90 20 6176
subst 25093 25087 25076 25094 25091
subst 25084 25087 25085 25092 25095
subst 25084 25085 24941 25086 25096
refl 25081
law 25098
subst 25083 25076 24941 25097 25099
+ 0 25078
= 25079 25101
refl 25077
law 25103
subst 25102 4477 8 22722 25104
subst 25080 25081 25074 25100 25105
spec 22729 4280 22730
subst 25073 25077 25074 25106 25107
subst 25073 25074 24942 25075 25108
= 24596 76
refl 1034
law 25111
subst 25110 1033 24611 24818 25112
subst 25070 25071 24942 25109 25113
refl 1035
law 25115
subst 25069 1034 24942 25114 25116
subst 25034 25035 24943 25068 25117
refl 1036
law 25119
subst 25033 1035 24943 25118 25120
subst 24940 24944 24604 25032 25121
refl 1037
law 25123
subst 24939 1036 24604 25122 25124
subst 24600 24921 24859 24938 25125
subst 24600 24859 24605 24920 25126
subst 24600 24605 1039 24858 25127
gen 25128
gen 25129
gen 25130
mp 1043 24594 25131
intro 25132
* 20043 8
* 20699 0
s 25135
= 25134 25136
imp 25137 95
all 25138
imp 25139 95
imp 25140 95
all 25141
imp 25142 95
= 64 350
imp 25144 95
all 25145
spec 21496 199 2483
spec 232 0 2483
mp 232 25147 25148
= 119 133
imp 25150 95
all 25151
imp 25152 95
imp 1167 192
imp 4785 25154
spec 24251 20 24252
spec 25155 118 25156
+ 199 8
= 25158 20
spec 254 8 2483
+ 9 20
= 25161 0
+ 57 16
+ 174 8
= 0 25164
= 25164 0
+ 16207 8
= 25167 0
+ 57 21
= 25169 222
refl 2683
law 25171
subst 25170 11 16 17732 25172
+ 16207 0
+ 57 28
= 25174 25175
spec 2685 8 2686
spec 25176 0 25177
subst 25168 2683 25163 25173 25178
= 25164 16
refl 10
law 25181
subst 25180 9 2681 18697 25182
subst 25166 2682 25163 25179 25183
subst 25165 10 25163 25184 25182
+ 222 8
spec 2684 8 17903
= 25161 45
refl 25158
law 25189
subst 25188 199 222 18494 25190
subst 25162 25186 25163 25187 25191
subst 25162 25163 10 25185 25192
subst 25162 10 20 2483 25193
mp 25159 25160 25194
intro 25195
mp 256 25157 25196
mp 25153 25197 2483
mp 281 25149 25198
* 21649 8
s 24517
= 25200 25201
imp 25202 95
all 25203
imp 25204 95
imp 25205 95
all 25206
imp 25207 95
* 20043 0
* 20042 20042
* 20042 25210
s 25211
= 25209 25212
imp 25213 95
all 25214
= 222 20042
imp 25216 95
all 25217
imp 25218 95
spec 987 1011 2483
= 222 507
imp 25221 95
all 25222
imp 25223 95
imp 226 25224
imp 5029 25225
spec 873 174 2483
spec 25226 350 25227
mp 5025 25228 22266
mp 21543 25229 2483
mp 25219 25220 25230
* 606 486
s 25232
* 25233 8
s 24502
= 25234 25235
imp 25236 95
all 25237
imp 25238 95
imp 25239 95
all 25240
imp 25241 95
* 506 20
* 506 21648
* 25243 25244
+ 25245 8
* 21649 25246
= 25247 25201
imp 25248 95
all 25249
imp 25250 95
* 234 20042
* 5123 25252
+ 25253 0
spec 25240 25254 2483
* 20043 25254
* 20699 25253
s 25257
= 25256 25258
spec 25249 25253 2483
= 25247 0
* 20043 25253
+ 25262 25209
* 21649 25245
+ 25264 25200
= 25265 0
+ 25262 25212
* 21648 21648
* 21648 25268
s 25269
+ 25264 25270
= 25271 0
* 1120 25253
s 25273
+ 25262 25274
* 20612 25245
s 25276
+ 25264 25277
= 25278 0
+ 20043 1120
* 25280 25253
s 25281
+ 21649 20612
* 25283 25245
s 25284
* 0 25245
s 25286
= 25285 25287
= 0 20728
= 20728 0
+ 234 174
* 25291 481
s 25292
+ 506 234
* 25294 402
s 25295
= 25296 0
+ 20042 1120
s 25298
= 0 25283
+ 21649 0
+ 21648 0
s 25302
= 25301 25303
spec 14 20042 2483
spec 25304 1120 25305
refl 25280
law 25307
subst 25300 25280 25299 25306 25308
= 25296 199
* 25294 0
+ 675 239
= 25311 25312
+ 606 8
* 25314 0
* 606 0
+ 25316 65
= 25315 25317
all 25318
spec 86 234 2483
spec 25319 174 25320
spec 25313 481 25321
refl 25293
law 25323
subst 25310 25292 25298 25322 25324
subst 25297 25299 25280 25309 25325
s 5831
= 20728 25327
+ 234 20
s 25329
= 0 25294
addS 234 20
law 25332
refl 25291
law 25334
subst 25331 25291 25330 25333 25335
= 606 199
+ 506 118
= 0 25338
refl 25329
law 25340
subst 25339 25329 133 2483 25341
refl 506
law 25343
subst 25337 133 25329 25342 25344
subst 22862 25330 25291 25336 25345
refl 20699
law 25347
subst 25328 506 25291 25346 25348
subst 25290 25293 25280 25326 25349
subst 25289 20699 25280 25350 25348
refl 25282
law 25352
subst 25288 25280 20699 25351 25353
+ 25262 25273
s 25355
+ 25264 25276
s 25357
= 25358 199
= 0 25284
* 25283 0
* 21649 0
* 20612 0
+ 25362 25363
= 25361 25364
+ 25233 8
* 25366 0
* 25233 0
+ 25368 65
= 25367 25369
all 25370
spec 86 20043 2483
spec 25371 1120 25372
spec 25365 25253 25373
refl 25281
law 25375
subst 25360 25281 25355 25374 25376
refl 25356
law 25378
subst 25359 25355 25281 25377 25379
addS 25262 25273
law 25381
subst 25279 25356 25282 25380 25382
subst 25279 25282 25258 25354 25383
+ 25264 199
= 25271 25385
= 0 25276
= 25276 0
* 174 5123
* 481 25252
* 25389 25390
* 402 25244
* 0 25392
= 25393 25269
* 234 25243
= 0 25395
= 25395 0
* 234 5109
* 234 20
* 506 25399
= 25400 675
refl 25398
law 25402
subst 25401 5109 481 2483 25403
+ 24945 447
+ 1357 25405
+ 8 25406
= 0 25400
= 25400 0
+ 8 1357
* 23446 25410
* 22839 23301
= 25412 0
+ 25410 25405
+ 23301 0
+ 20 17574
= 25415 25416
spec 17740 1357 17741
spec 25417 25405 25418
* 57 25410
* 118 25410
+ 25420 25421
* 57 23301
* 133 23301
+ 25423 25424
= 25425 0
+ 25410 25421
+ 23301 25424
= 25428 25415
= 25424 0
+ 447 24945
+ 0 19784
= 24633 25432
spec 18 447 2483
spec 25433 24945 25434
* 118 1357
+ 154 25436
* 133 17566
+ 152 25438
= 25439 0
+ 447 25436
+ 19784 25438
= 25442 24633
= 25438 0
* 8 282
* 20 2327
= 25446 76
refl 25445
law 25448
subst 25447 282 17566 23683 25449
* 447 20
* 19784 0
* 20 4590
= 25452 25453
spec 6174 118 6175
spec 25454 20 25455
* 154 20
* 152 118
= 25458 855
refl 25457
law 25460
subst 25459 154 447 24017 25461
= 0 25458
* 152 0
* 133 76
= 25464 25465
spec 23992 8 23993
spec 25466 20 25467
subst 25463 25457 25436 25468 25461
subst 25444 25457 25451 25462 25469
subst 25444 25451 25445 25456 25470
subst 25444 25445 24945 25450 25471
refl 25441
law 25473
subst 25443 25436 24945 25472 25474
+ 0 25438
= 25439 25476
refl 25437
law 25478
subst 25477 154 447 24017 25479
subst 25440 25441 25431 25475 25480
* 133 28
+ 152 4590
= 25482 25483
* 350 11
+ 4824 4630
= 25485 25486
all 25487
spec 80 118 2483
spec 25488 8 25489
spec 25484 1357 25490
subst 25430 25437 25431 25481 25491
subst 25430 25431 25405 25435 25492
refl 25427
law 25494
subst 25429 25421 25405 25493 25495
+ 0 25424
= 25425 25497
= 25423 0
+ 316 17625
+ 4341 17627
= 25501 0
+ 8 17625
+ 20 17627
= 25504 28
refl 25503
law 25506
subst 25505 17625 1357 17633 25507
= 25501 17637
refl 25500
law 25510
subst 25509 316 8 4364 25511
subst 25502 25503 25410 25508 25512
spec 24081 1357 24082
subst 25499 25500 25410 25513 25514
refl 25422
law 25516
subst 25498 25420 25410 25515 25517
subst 25426 25427 25414 25496 25518
spec 24171 25410 24172
subst 25413 25422 25414 25519 25520
subst 25413 25414 25407 25419 25521
* 23446 5109
* 22839 25399
= 25524 24169
= 25399 0
* 16207 8
* 23446 20
= 25528 0
+ 316 75
+ 4341 282
= 25531 0
+ 8 75
+ 20 282
= 25534 28
refl 25533
law 25536
subst 25535 75 1357 17648 25537
= 25531 17685
refl 25530
law 25540
subst 25539 316 8 4364 25541
subst 25532 25533 25410 25538 25542
= 24150 24153
spec 3670 20 3671
spec 25544 8 25545
subst 25529 25530 25410 25543 25546
= 25399 4280
spec 18379 57 18380
= 0 23637
= 23637 0
= 23642 199
add0 20
law 25553
refl 18684
law 25555
subst 25552 18683 20 25554 25556
addS 20 1
law 25558
subst 25551 18684 174 25557 25559
refl 18680
law 25561
subst 25550 18680 174 25560 25562
subst 2848 18680 16207 25549 25563
refl 5109
law 25565
subst 25548 174 16207 25564 25566
subst 25526 25527 25410 25547 25567
refl 25523
law 25569
subst 25525 5109 25410 25568 25570
* 0 25399
= 25400 25572
subst 25573 234 23446 23655 25403
subst 25409 25523 25411 25571 25574
subst 25409 25411 25407 25522 25575
subst 25408 25398 25407 25576 25403
+ 8 447
* 16207 25578
+ 20 19784
* 23446 25580
= 25581 0
+ 1357 24945
+ 25578 25583
+ 17566 25042
+ 25580 25585
= 25586 0
+ 447 25583
+ 8 25588
+ 19784 25585
+ 20 25590
= 25591 28
= 25590 0
+ 1357 25431
+ 19784 25042
+ 17566 25595
= 25596 17574
refl 25594
law 25598
subst 25597 25431 25405 25435 25599
+ 19784 17574
+ 17566 24633
= 25601 25602
+ 1269 11
+ 1269 0
+ 8 25605
= 25604 25606
all 25607
spec 37 447 2483
spec 25608 1357 25609
spec 25603 24945 25610
subst 25593 25594 25406 25600 25611
refl 25589
law 25613
subst 25592 25588 25406 25612 25614
+ 25580 0
+ 20 24633
= 25616 25617
spec 17740 447 17741
spec 25618 25583 25619
subst 25587 25589 25407 25615 25620
* 57 25578
* 20 25578
+ 25622 25623
* 57 25580
* 118 25580
+ 25625 25626
= 25627 0
+ 25578 25623
+ 25580 25626
= 25630 25616
= 25626 0
+ 75 25078
* 118 19784
+ 282 25634
= 25635 0
+ 1357 25078
+ 17566 25634
= 25638 17574
= 25634 0
* 1357 118
spec 24719 118 24720
* 282 133
= 25643 6651
refl 25088
law 25645
subst 25644 75 1357 17648 25646
= 0 25643
spec 24987 118 24988
subst 25648 25088 25078 25649 25646
subst 25640 25088 25641 25647 25650
subst 25640 25641 24945 25642 25651
refl 25637
law 25653
subst 25639 25078 24945 25652 25654
+ 0 25634
= 25635 25656
refl 25633
law 25658
subst 25657 75 1357 17648 25659
subst 25636 25637 25583 25655 25660
spec 17693 447 17699
subst 25632 25633 25583 25661 25662
refl 25629
law 25664
subst 25631 25623 25583 25663 25665
+ 0 25626
= 25627 25667
= 25625 0
+ 316 24755
* 57 19784
+ 4341 25671
= 25672 0
+ 8 24755
+ 20 25671
= 25675 28
spec 62 447 2483
refl 25674
law 25678
subst 25676 24755 447 25677 25679
+ 0 25671
= 25672 25681
refl 25670
law 25683
subst 25682 316 8 4364 25684
subst 25673 25674 25578 25680 25685
spec 24081 447 24082
subst 25669 25670 25578 25686 25687
refl 25624
law 25689
subst 25668 25622 25578 25688 25690
subst 25628 25629 25584 25666 25691
spec 25544 25578 25545
subst 25582 25624 25584 25692 25693
subst 25582 25584 25407 25621 25694
* 16207 5123
* 23446 25243
= 25697 24150
= 25243 0
* 23446 8
* 22839 20
= 25701 0
+ 316 154
+ 4341 152
= 25704 0
+ 8 154
+ 20 152
= 25707 28
refl 25706
law 25709
subst 25708 154 447 24017 25710
+ 0 152
= 25704 25712
refl 25703
law 25714
subst 25713 316 8 4364 25715
subst 25705 25706 25578 25711 25716
spec 24171 8 24172
subst 25702 25703 25578 25717 25718
= 25243 4280
refl 5123
law 25721
subst 25720 234 23446 23655 25722
subst 25699 25700 25578 25719 25723
refl 25696
law 25725
subst 25698 5123 25578 25724 25726
* 0 25243
= 25395 25728
refl 25389
law 25730
subst 25729 174 16207 25564 25731
subst 25397 25696 25579 25727 25732
subst 25397 25579 25407 25695 25733
subst 25397 25407 25398 25577 25734
subst 25397 25398 20042 25404 25735
subst 25396 25389 20042 25736 25731
* 21648 0
= 25738 25269
= 0 25392
= 25392 0
* 481 234
* 25742 20042
* 402 506
* 25744 21648
* 0 21648
= 25745 25746
spec 6143 234 6144
refl 25743
law 25749
subst 25747 25742 20042 25748 25750
= 0 25745
* 25744 0
* 402 675
= 25753 25754
spec 6214 234 6215
spec 25755 20042 25756
subst 25752 25743 25390 25757 25750
subst 25741 25743 25210 25751 25758
refl 25390
law 25760
subst 25740 25390 25210 25759 25761
refl 25211
law 25763
subst 25739 25210 25390 25762 25764
subst 25394 20042 25389 25737 25765
* 25243 0
* 20612 25767
* 25395 6142
= 25768 25769
* 20658 65
* 486 0
* 507 25772
= 25771 25773
all 25774
* 606 20
* 25776 65
* 607 76
= 25777 25778
all 25779
all 25780
spec 994 174 2483
spec 25781 481 25782
spec 25775 5123 25783
spec 25770 25252 25784
subst 25388 25391 25211 25766 25785
refl 25273
law 25787
subst 25387 25273 25211 25786 25788
refl 25267
law 25790
subst 25386 25211 25273 25789 25791
subst 25272 25275 25258 25384 25792
+ 25264 0
= 25265 25794
refl 25263
law 25796
subst 25795 25209 25212 2483 25797
subst 25266 25267 25258 25793 25798
+ 25245 0
* 21649 25800
+ 25264 25362
= 25801 25802
* 25233 11
+ 25234 25368
= 25804 25805
all 25806
spec 80 20043 2483
spec 25807 25253 25808
spec 25803 0 25809
subst 25261 25263 25258 25799 25810
mp 25259 25260 25811
intro 25812
mp 25251 25255 25813
intro 25814
mp 25242 2483 25815
intro 25816
gen 25817
mp 25215 25231 25818
intro 25819
dne 25820
mp 25208 2483 25821
intro 25822
gen 25823
mp 25146 25199 25824
intro 25825
dne 25826
mp 25143 2483 25827
intro 25828
gen 25829
mp 389 2483 25830
intro 25831
dne 25832
intro 25833
intro 25834
intro 25835
intro 25836
gen 25837
gen 25838
gen 25839
gen 25840
mp 1032 25133 25841
intro 25842
* 2327 75
= 25844 0
* 118 89
* 118 75
* 133 25847
= 25848 0
* 118 6134
* 152 154
= 0 25851
spec 25466 76 25467
refl 990
law 25854
subst 25852 990 25850 25853 25855
= 25848 4590
= 25847 0
* 20 154
= 0 25859
= 25859 0
= 25859 76
refl 6134
law 25863
subst 25862 76 4280 17615 25864
subst 25861 25076 24941 25097 25865
subst 25860 6134 24941 25866 25864
* 20 70
= 25436 0
* 0 75
= 25445 65
refl 25870
law 25872
subst 25871 75 1357 17648 25873
* 4280 8
spec 24700 8 24701
* 76 8
= 25457 4280
refl 25877
law 25879
subst 25878 76 4280 17615 25880
= 0 25457
spec 6173 8 24710
subst 25882 25877 25868 25883 25880
subst 25869 25877 25875 25881 25884
subst 25869 25875 25870 25876 25885
subst 25869 25870 24941 25874 25886
= 25847 939
refl 89
law 25889
subst 25888 65 70 4283 25890
subst 25858 25868 24941 25887 25891
subst 25858 24941 6134 25867 25892
refl 25846
law 25894
subst 25857 89 6134 25893 25895
subst 25849 25850 990 25856 25896
spec 23991 65 23994
subst 25845 25846 990 25897 25898
gen 25899
gen 25900
gen 25901
gen 25902
mp 995 25843 25903
intro 25904
spec 227 0 2483
mp 226 25906 2483
* 20 24601
s 25908
= 5112 25909
imp 25910 95
all 25911
imp 25912 95
s 65
* 9 25914
= 25915 982
spec 25911 25914 2483
s 70
* 199 25918
* 0 3426
s 25920
= 25919 25921
* 9 8
s 25923
* 19051 25924
= 25925 0
+ 3426 25920
+ 3426 25927
+ 3426 25928
+ 0 25929
+ 0 25930
+ 0 25931
+ 57 25932
+ 57 25933
* 199 199
* 199 25935
s 25936
* 9 9
* 9 25938
s 25939
= 0 25940
= 25940 0
+ 25933 57
+ 980 981
+ 980 25944
+ 980 25945
+ 8 25946
+ 8 25947
+ 8 25948
+ 57 25949
+ 25950 57
= 25951 0
+ 25932 57
+ 57 25953
+ 25949 57
+ 57 25955
= 25956 222
= 25955 0
+ 57 25931
+ 0 25959
spec 17896 25931 17898
+ 25931 57
+ 0 25962
+ 25948 57
+ 8 25964
= 25965 11
= 25964 0
+ 57 25930
+ 0 25968
spec 17896 25930 17898
+ 25930 57
+ 0 25971
+ 25947 57
+ 8 25973
= 25974 11
= 25973 0
+ 57 25929
+ 0 25977
spec 17896 25929 17898
+ 25929 57
+ 0 25980
+ 25946 57
+ 8 25982
= 25983 11
= 25982 0
+ 57 25928
+ 3426 25986
+ 980 222
+ 980 0
+ 57 25989
= 25988 25990
+ 24601 11
+ 24601 0
+ 8 25993
= 25992 25994
all 25995
spec 37 3426 2483
spec 25996 57 25997
spec 25991 25928 25998
+ 25928 57
+ 3426 26000
+ 25945 57
+ 980 26002
= 26003 25989
= 26002 0
+ 57 25927
+ 3426 26006
spec 25991 25927 25998
+ 25927 57
+ 3426 26009
+ 25944 57
+ 980 26011
= 26012 25989
= 26011 0
+ 57 25920
+ 3426 26015
spec 25991 25920 25998
+ 25920 57
+ 3426 26018
+ 981 57
+ 980 26020
= 26021 25989
+ 981 0
+ 0 981
= 26023 26024
spec 18 25920 2483
spec 26025 57 26026
refl 26019
law 26028
subst 26022 26018 26015 26027 26029
+ 25944 0
+ 980 26023
= 26031 26032
+ 24601 8
+ 26034 0
= 26035 25992
all 26036
spec 26 3426 2483
spec 26037 25920 26038
spec 26033 57 26039
subst 26014 26019 26016 26030 26040
subst 26014 26016 26006 26017 26041
refl 26010
law 26043
subst 26013 26009 26006 26042 26044
+ 25945 0
+ 980 26031
= 26046 26047
spec 26037 25927 26038
spec 26048 57 26049
subst 26005 26010 26007 26045 26050
subst 26005 26007 25986 26008 26051
refl 26001
law 26053
subst 26004 26000 25986 26052 26054
+ 25946 0
+ 980 26046
= 26056 26057
spec 26037 25928 26038
spec 26058 57 26059
subst 25985 26001 25987 26055 26060
subst 25985 25987 25977 25999 26061
refl 25981
law 26063
subst 25984 25980 25977 26062 26064
+ 25947 0
+ 8 26056
= 26066 26067
spec 25 25929 17989
spec 26068 57 26069
subst 25976 25981 25978 26065 26070
subst 25976 25978 25968 25979 26071
refl 25972
law 26073
subst 25975 25971 25968 26072 26074
+ 25948 0
+ 8 26066
= 26076 26077
spec 25 25930 17989
spec 26078 57 26079
subst 25967 25972 25969 26075 26080
subst 25967 25969 25959 25970 26081
refl 25963
law 26083
subst 25966 25962 25959 26082 26084
+ 25949 0
+ 8 26076
= 26086 26087
spec 25 25931 17989
spec 26088 57 26089
subst 25958 25963 25960 26085 26090
subst 25958 25960 25933 25961 26091
refl 25954
law 26093
subst 25957 25953 25933 26092 26094
+ 25950 0
+ 57 26086
= 26096 26097
spec 2685 25932 2686
spec 26098 57 26099
subst 25952 25954 25934 26095 26100
s 25933
= 0 25951
+ 25933 1
s 26104
+ 25950 1
s 26106
= 26107 199
add0 25933
law 26109
refl 26105
law 26111
subst 26108 26104 25933 26110 26112
addS 25933 1
law 26114
subst 25952 26105 26102 26113 26115
refl 25943
law 26117
subst 26103 25943 26102 26116 26118
= 25940 199
= 25939 0
+ 0 3426
+ 0 26122
+ 57 26123
* 222 26124
+ 8 980
+ 8 26126
+ 57 26127
* 2681 26128
= 26129 0
+ 0 25928
+ 26124 26131
+ 8 25945
+ 26128 26133
= 26134 0
+ 26123 26131
+ 57 26136
+ 26127 26133
+ 57 26138
= 26139 222
= 26138 0
+ 26122 26131
+ 0 26142
+ 26126 26133
+ 8 26144
= 26145 11
= 26144 0
+ 3426 26131
+ 0 26148
+ 980 26133
+ 8 26150
= 26151 11
+ 980 11
+ 8 25989
= 26153 26154
spec 25996 0 25997
spec 26155 25928 26156
refl 26149
law 26158
subst 26152 26148 25930 26157 26159
+ 26126 0
= 26161 26154
spec 25 3426 17989
spec 26162 26131 26163
subst 26147 26149 25931 26160 26164
refl 26143
law 26166
subst 26146 26142 25931 26165 26167
+ 26127 0
+ 8 26161
= 26169 26170
spec 25 26122 17989
spec 26171 26131 26172
subst 26141 26143 25932 26168 26173
refl 26137
law 26175
subst 26140 26136 25932 26174 26176
+ 26128 0
+ 57 26169
= 26178 26179
spec 2685 26123 2686
spec 26180 26131 26181
subst 26135 26137 25933 26177 26182
* 57 26124
* 0 26124
+ 26184 26185
* 57 26128
* 8 26128
+ 26187 26188
= 26189 0
+ 26124 26185
+ 26128 26188
= 26192 26178
= 26188 0
* 0 26123
+ 58 26195
* 8 26127
+ 4477 26197
= 26198 0
+ 0 26195
+ 8 26197
= 26201 11
= 26197 0
* 0 26122
+ 3426 26204
* 8 26126
+ 980 26206
= 26207 25989
* 8 11
+ 980 65
= 26209 26210
spec 79 0 4513
spec 26211 3426 26212
refl 26205
law 26214
subst 26208 26204 25927 26213 26215
spec 26211 26122 26212
subst 26203 26205 25928 26216 26217
refl 26200
law 26219
subst 26202 26195 25928 26218 26220
+ 0 26197
= 26198 26222
refl 26196
law 26224
subst 26223 58 0 4500 26225
subst 26199 26200 26131 26221 26226
spec 4512 26123 4514
subst 26194 26196 26131 26227 26228
refl 26191
law 26230
subst 26193 26185 26131 26229 26231
+ 0 26188
= 26189 26233
= 26187 0
* 57 26123
+ 3629 26236
* 57 26127
+ 3629 26238
= 26239 0
+ 57 26236
+ 57 26238
= 26242 222
= 26238 0
* 57 26122
+ 61 26245
* 57 26126
+ 316 26247
= 26248 0
+ 0 26245
+ 8 26247
= 26251 11
= 26247 0
* 57 3426
+ 61 26254
* 57 980
+ 316 26256
= 26257 0
+ 0 26254
+ 8 26256
= 26260 11
spec 62 3426 2483
refl 26259
law 26263
subst 26261 26254 3426 26262 26264
+ 0 26256
= 26257 26266
refl 26255
law 26268
subst 26267 61 0 17919 26269
subst 26258 26259 26122 26265 26270
spec 3650 0 3651
spec 3649 3426 26272
subst 26253 26255 26122 26271 26273
refl 26250
law 26275
subst 26252 26245 26122 26274 26276
+ 0 26247
= 26248 26278
refl 26246
law 26280
subst 26279 61 0 17919 26281
subst 26249 26250 26123 26277 26282
spec 3649 26122 26272
subst 26244 26246 26123 26283 26284
refl 26241
law 26286
subst 26243 26236 26123 26285 26287
+ 0 26238
= 26239 26289
refl 26237
law 26291
subst 26290 3629 57 3634 26292
subst 26240 26241 26124 26288 26293
spec 3646 26123 3652
subst 26235 26237 26124 26294 26295
refl 26186
law 26297
subst 26234 26184 26124 26296 26298
subst 26190 26191 26132 26232 26299
spec 3670 0 3671
spec 3669 26124 26301
subst 26130 26186 26132 26300 26302
subst 26130 26132 25933 26183 26303
* 222 25935
* 2681 25938
= 26306 3667
= 25938 0
* 222 222
* 2681 2681
= 26310 0
+ 222 26122
spec 2684 26122 17903
* 0 222
+ 3644 26314
* 8 2681
+ 17907 26316
= 26317 0
+ 222 26314
+ 2681 26316
= 26320 2682
= 26316 0
+ 58 3426
+ 4477 980
+ 0 980
= 26324 26325
refl 26323
law 26327
subst 26326 58 0 4500 26328
spec 4512 0 4514
subst 26322 26323 26122 26329 26330
refl 26319
law 26332
subst 26321 26314 26122 26331 26333
+ 0 26316
= 26317 26335
refl 26315
law 26337
subst 26336 3644 222 17930 26338
subst 26318 26319 26312 26334 26339
spec 3669 222 26301
subst 26311 26315 26312 26340 26341
subst 26311 26312 26124 26313 26342
* 222 199
* 2681 9
= 26345 3667
refl 26344
law 26347
subst 26346 199 222 18494 26348
* 0 9
= 25938 26350
refl 25935
law 26352
subst 26351 199 222 18494 26353
subst 26308 26344 26309 26349 26354
subst 26308 26309 26124 26343 26355
refl 26305
law 26357
subst 26307 25935 26124 26356 26358
* 0 25938
= 25939 26360
refl 25936
law 26362
subst 26361 199 222 18494 26363
subst 26121 26305 26125 26359 26364
subst 26121 26125 25933 26304 26365
refl 25937
law 26367
subst 26120 25936 25933 26366 26368
subst 25942 26102 25943 26119 26369
subst 25942 25943 25934 26101 26370
subst 25941 25937 25934 26371 26368
+ 57 26122
* 2679 26373
+ 57 26126
* 17967 26375
= 26376 0
+ 0 26131
+ 57 26378
+ 26373 26379
+ 8 26133
+ 57 26381
+ 26375 26382
= 26383 0
+ 26122 26379
+ 57 26385
+ 26126 26382
+ 57 26387
= 26388 222
= 26387 0
+ 3426 26379
+ 0 26391
+ 980 26382
+ 8 26393
= 26394 11
= 26393 0
+ 3426 26378
+ 57 26397
+ 980 26381
+ 57 26399
= 26400 222
= 26399 0
spec 26155 26131 26156
subst 26402 26149 25931 26160 26403
refl 26398
law 26405
subst 26401 26397 25931 26404 26406
spec 25991 26378 25998
subst 26396 26398 25959 26407 26408
refl 26392
law 26410
subst 26395 26391 25959 26409 26411
spec 26162 26379 26163
subst 26390 26392 25960 26412 26413
subst 26390 25960 25933 25961 26414
refl 26386
law 26416
subst 26389 26385 25933 26415 26417
+ 26375 0
+ 57 26161
= 26419 26420
spec 2685 26122 2686
spec 26421 26379 26422
subst 26384 26386 25934 26418 26423
* 57 26373
* 222 26373
+ 26425 26426
* 57 26375
* 2681 26375
+ 26428 26429
= 26430 0
+ 26373 26426
+ 26375 26429
= 26433 26419
= 26429 0
+ 0 25927
+ 26373 26436
+ 8 25944
+ 26375 26438
= 26439 0
+ 26122 26436
+ 57 26441
+ 26126 26438
+ 57 26443
= 26444 222
= 26443 0
+ 3426 26436
+ 0 26447
+ 980 26438
+ 8 26449
= 26450 11
spec 26155 25927 26156
refl 26448
law 26453
subst 26451 26447 26131 26452 26454
spec 26162 26436 26163
subst 26446 26448 26378 26455 26456
refl 26442
law 26458
subst 26445 26441 26378 26457 26459
spec 26421 26436 26422
subst 26440 26442 26379 26460 26461
* 0 26373
+ 26425 26463
* 8 26375
+ 26428 26465
= 26466 0
+ 26373 26463
+ 26375 26465
= 26469 26419
= 26465 0
+ 58 26204
+ 4477 26206
= 26473 0
+ 0 26204
+ 8 26206
= 26476 11
refl 26475
law 26478
subst 26477 26204 25927 26213 26479
+ 0 26206
= 26473 26481
refl 26472
law 26483
subst 26482 58 0 4500 26484
subst 26474 26475 26436 26480 26485
spec 4512 26122 4514
subst 26471 26472 26436 26486 26487
refl 26468
law 26489
subst 26470 26463 26436 26488 26490
+ 0 26465
= 26466 26492
= 26428 0
+ 3629 26245
+ 3629 26247
= 26496 0
+ 57 26245
+ 57 26247
= 26499 222
refl 26498
law 26501
subst 26500 26245 26122 26274 26502
= 26496 26278
refl 26495
law 26505
subst 26504 3629 57 3634 26506
subst 26497 26498 26373 26503 26507
spec 3646 26122 3652
subst 26494 26495 26373 26508 26509
refl 26464
law 26511
subst 26493 26425 26373 26510 26512
subst 26467 26468 26437 26491 26513
spec 3669 26373 26301
subst 26435 26464 26437 26514 26515
subst 26435 26437 26379 26462 26516
refl 26432
law 26518
subst 26434 26426 26379 26517 26519
+ 0 26429
= 26430 26521
refl 26427
law 26523
subst 26522 26425 26373 26510 26524
subst 26431 26432 26380 26520 26525
* 17967 0
+ 61 3667
= 26527 26528
spec 3670 222 3671
spec 26529 26373 26530
subst 26377 26427 26380 26526 26531
subst 26377 26380 25934 26424 26532
* 199 0
s 26534
* 2679 26535
* 17967 25924
= 26537 26527
= 25924 0
+ 26122 57
+ 26126 57
= 26541 0
+ 57 3426
+ 0 26543
spec 17896 3426 17898
+ 3426 57
+ 0 26546
+ 980 57
+ 8 26548
= 26549 11
= 25989 26325
spec 18 3426 2483
spec 26551 57 26552
refl 26547
law 26554
subst 26550 26546 26543 26553 26555
spec 26162 57 26163
subst 26542 26547 26544 26556 26557
subst 26542 26544 26373 26545 26558
s 26122
= 0 26541
+ 26122 1
s 26562
+ 26126 1
s 26564
= 26565 199
add0 26122
law 26567
refl 26563
law 26569
subst 26566 26562 26122 26568 26570
addS 26122 1
law 26572
subst 26542 26563 26560 26571 26573
refl 26540
law 26575
subst 26561 26540 26560 26574 26576
= 25924 199
= 25923 0
* 222 0
* 2681 8
= 26581 0
+ 61 3426
+ 316 980
= 26584 26325
refl 26583
law 26586
subst 26585 61 0 17919 26587
spec 3669 0 26301
subst 26582 26583 26122 26588 26589
= 25923 70
refl 26534
law 26592
subst 26591 199 222 18494 26593
subst 26579 26580 26122 26590 26594
refl 26535
law 26596
subst 26578 26534 26122 26595 26597
subst 26539 26560 26540 26577 26598
subst 26539 26540 26373 26559 26599
refl 26536
law 26601
subst 26538 26535 26373 26600 26602
* 0 25924
= 25925 26604
s 199
= 19051 0
+ 222 57
+ 2681 57
= 26609 0
spec 2684 57 17903
subst 26610 17977 2679 17982 26611
s 222
= 0 26609
+ 222 1
s 26615
+ 2681 1
s 26617
= 26618 199
add0 222
law 26620
refl 26616
law 26622
subst 26619 26615 222 26621 26623
addS 222 1
law 26625
subst 26610 26616 26613 26624 26626
refl 26608
law 26628
subst 26614 26608 26613 26627 26629
= 19051 199
refl 26606
law 26632
subst 26631 199 222 18494 26633
subst 26607 26613 26608 26630 26634
subst 26607 26608 2679 26612 26635
* 26606 26535
refl 26637
law 26638
subst 26605 26606 2679 26636 26639
subst 25926 26536 26374 26603 26640
subst 25926 26374 25934 26533 26641
subst 25926 25934 25937 26372 26642
subst 25922 199 8 18909 26643
mp 25916 25917 26644
intro 26645
mp 25913 2483 26646
intro 26647
gen 26648
mp 202 25907 26649
intro 26650
dne 26651
intro 26652
gen 26653
mp 988 25905 26654
intro 26655
imp 1313 965
imp 226 26657
all 26658
imp 26659 969
imp 26660 95
imp 26661 95
imp 226 26662
imp 26663 95
imp 26664 95
all 26665
imp 26666 95
imp 977 26667
all 26668
imp 1356 965
imp 226 26670
all 26671
imp 26672 206
imp 26673 95
imp 26674 95
imp 226 26675
imp 26676 95
imp 26677 95
all 26678
imp 26679 95
ind 977
= 65 174
imp 26682 95
all 26683
imp 26684 95
imp 1356 26685
imp 226 26686
all 26687
imp 108 95
imp 26688 26689
imp 26690 95
imp 26691 95
imp 232 26692
imp 26693 95
spec 26678 199 2483
mp 232 2483 25148
spec 5034 0 5035
spec 5033 1 26697
mp 226 26698 2483
mp 1356 26699 2483
mp 1352 19027 26700
intro 26701
dne 26702
intro 26703
intro 26704
gen 26705
mp 26688 2483 26706
mp 108 26707 22023
intro 26708
mp 26691 26696 26709
intro 26710
mp 26694 26695 26711
intro 26712
mp 26680 26681 26713
imp 19192 965
imp 226 26715
all 26716
imp 26717 18936
imp 26718 95
imp 26719 95
imp 226 26720
imp 26721 95
imp 26722 95
all 26723
imp 26724 95
* 8 174
= 222 26726
imp 26727 95
all 26728
imp 26729 95
* 20 234
= 65 26731
imp 26732 95
all 26733
imp 26734 95
imp 1313 26735
imp 226 26736
all 26737
= 119 26726
imp 26739 95
all 26740
imp 26741 95
imp 26742 95
imp 26738 26743
imp 26744 95
imp 26745 95
imp 26730 26746
imp 26747 95
spec 26723 26350 2483
spec 873 0 2483
spec 872 9 26750
mp 226 26751 2483
mp 1309 26752 19226
mp 26730 2483 26753
= 0 174
imp 26755 95
= 76 118
imp 26757 95
all 26758
imp 26759 95
= 76 154
imp 26761 95
all 26762
imp 26763 95
imp 26760 26764
spec 950 0 2483
spec 949 8 26766
spec 26765 174 26767
imp 637 1047
imp 226 26769
spec 26770 0 2483
mp 226 26771 2483
spec 952 20 24483
spec 215 174 24481
mp 1313 26774 2483
mp 26756 26775 2483
mp 238 26773 26776
mp 537 26772 26777
mp 965 26768 26778
mp 26735 2483 26779
intro 26780
= 70 26726
spec 26733 8 2483
= 4280 26731
subst 5376 0 174 2483 5378
* 0 234
= 239 26786
spec 72 174 2483
spec 26787 8 26788
subst 26784 174 0 26785 26789
mp 26782 26783 26790
intro 26791
mp 26735 2483 26792
intro 26793
mp 26756 26781 26794
intro 26795
dne 26796
intro 26797
intro 26798
gen 26799
mp 26738 2483 26800
= 11 26726
imp 26802 95
all 26803
imp 26804 95
spec 21159 0 21160
spec 22185 26350 26806
mp 127 26807 2483
spec 960 0 2483
spec 959 9 26809
mp 1309 26810 19226
mp 26805 26808 26811
mp 26742 26801 26812
intro 26813
mp 26745 26754 26814
intro 26815
mp 26748 26749 26816
intro 26817
intro 26818
mp 127 2483 2483
intro 26820
intro 26821
mp 970 2483 26822
intro 26823
dne 26824
mp 127 26819 26825
intro 26826
mp 968 2483 2483
intro 26828
intro 26829
mp 970 2483 26830
intro 26831
dne 26832
mp 968 26827 26833
intro 26834
mp 971 2483 2483
intro 26836
intro 26837
mp 973 2483 26838
intro 26839
dne 26840
mp 971 26835 26841
intro 26842
mp 973 2483 21327
intro 26844
dne 26845
mp 226 26843 26846
intro 26847
mp 974 26848 2483
mp 26725 2483 26849
intro 26850
gen 26851
mp 976 2483 26852
intro 26853
dne 26854
intro 26855
gen 26856
mp 26669 26714 26857
gen 26858
mp 979 26656 26859
intro 26860
+ 18655 0
= 26862 75
imp 26863 95
all 26864
imp 26865 95
= 28 18655
imp 26867 95
all 26868
imp 26869 95
= 119 18657
imp 26871 95
all 26872
imp 26873 95
+ 18657 0
= 26875 8
imp 26876 95
all 26877
imp 26878 95
imp 26879 127
imp 26874 26880
spec 22186 4477 22187
spec 26881 65 26882
= 8 4477
imp 2419 127
spec 116 8 2483
spec 26885 4477 26886
= 0 18655
refl 4477
law 26889
subst 26888 4477 8 22722 26890
mp 26884 26887 26891
mp 26870 26883 26892
= 26875 154
imp 26894 95
all 26895
imp 26896 95
imp 226 26897
imp 24295 26898
= 153 2412
imp 26900 95
all 26901
imp 26902 95
imp 114 26903
imp 22235 26904
all 26905
= 4616 154
imp 26907 95
all 26908
imp 26909 95
imp 114 26910
imp 5078 26911
all 26912
all 26913
spec 163 8 2483
spec 26914 8 26915
spec 26906 57 26916
spec 26899 0 26917
mp 21358 26918 21360
mp 226 26919 2483
mp 26866 26893 26920
intro 26921
gen 26922
gen 26923
mp 961 26861 26924
intro 26925
+ 18680 0
= 26927 17874
imp 26928 95
all 26929
imp 26930 95
= 18175 21
imp 26932 95
all 26933
imp 26934 95
imp 26935 22183
all 26936
spec 172 8 2483
spec 26937 0 26938
spec 170 57 26939
= 175 17874
imp 26941 95
all 26942
imp 26943 95
= 26927 174
imp 26945 95
all 26946
imp 26947 95
+ 23637 0
= 26949 234
imp 26950 95
all 26951
imp 26952 95
= 26949 8
imp 26954 95
all 26955
imp 26956 95
imp 5251 26957
imp 26953 26958
+ 22863 0
= 26960 20
imp 26961 95
all 26962
imp 26963 95
= 26960 8
imp 26965 95
all 26966
imp 26967 95
imp 114 26968
imp 26964 26969
all 26970
spec 131 17874 2483
spec 26971 9 26972
spec 26959 1410 26973
= 17874 9
imp 18682 26957
spec 116 17874 2483
spec 26976 9 26977
refl 9
law 26979
subst 26755 9 2681 18697 26980
subst 18682 2681 9 26981 18679
mp 26975 26978 26982
mp 26948 26974 26983
= 10 17874
imp 26985 95
all 26986
imp 26987 95
imp 192 5251
imp 5096 26989
spec 21413 199 21414
spec 26990 1410 26991
mp 179 26992 2483
imp 18475 192
spec 116 199 2483
spec 26994 1410 26995
mp 1411 26996 18495
mp 26988 26993 26997
mp 26944 26984 26998
mp 26931 26940 26999
intro 27000
gen 27001
gen 27002
mp 954 26926 27003
intro 27004
= 4590 282
imp 27006 95
all 27007
imp 27008 95
* 118 70
= 27010 75
spec 27007 70 2483
* 133 1357
= 27013 0
* 939 8
* 2412 20
= 27016 4280
refl 27015
law 27018
subst 27017 939 20 2483 27019
= 0 27016
spec 23992 0 23993
spec 23525 8 27022
subst 27021 27015 27010 27023 27019
subst 27014 27015 75 27020 27024
mp 27011 27012 27025
intro 27026
mp 27009 2483 27027
intro 27028
gen 27029
mp 942 2483 27030
intro 27031
dne 27032
intro 27033
gen 27034
gen 27035
gen 27036
mp 951 27005 27037
intro 27038
= 10 447
imp 27040 95
all 27041
imp 27042 95
imp 580 271
imp 272 271
= 422 351
imp 27046 95
all 27047
imp 27048 95
imp 27049 95
imp 537 27050
imp 27051 95
imp 27052 95
imp 6650 27053
imp 27054 95
imp 27055 95
all 27056
imp 27057 95
imp 304 27058
imp 576 27059
imp 27060 95
imp 27045 27061
imp 27062 95
imp 27063 95
imp 27044 27064
imp 27065 95
imp 916 27066
imp 210 27067
imp 854 27068
imp 304 27069
imp 576 27070
imp 18865 272
imp 585 5690
all 27073
all 27074
imp 27075 622
imp 27076 95
imp 27077 95
imp 330 27078
imp 27079 95
imp 27080 95
all 27081
imp 27082 95
imp 27083 95
all 27084
imp 27085 95
= 638 760
imp 27087 95
all 27088
imp 27089 95
imp 27090 95
imp 637 27091
imp 27092 95
imp 27093 95
imp 27086 27094
imp 27095 95
imp 27096 95
all 27097
imp 27098 95
imp 277 27099
imp 18870 27100
imp 27101 95
imp 273 27102
imp 27103 95
imp 27104 95
imp 27072 27105
imp 27106 95
imp 27049 27107
imp 537 27108
imp 6865 27109
imp 277 27110
imp 18870 27111
all 27112
= 638 403
imp 27114 95
all 27115
imp 27116 95
imp 27117 95
imp 637 27118
imp 27119 95
imp 27120 95
imp 6704 27121
imp 27122 95
imp 27123 95
all 27124
imp 27125 95
imp 277 27126
imp 19378 27127
imp 27128 95
imp 273 27129
imp 27130 95
imp 27131 95
imp 19383 27132
imp 27133 95
imp 18888 27134
imp 537 27135
imp 18884 27136
imp 277 27137
imp 19378 27138
all 27139
all 27140
spec 667 20 2483
spec 27141 0 27142
spec 27113 8 27143
spec 27071 0 27144
mp 475 27145 2483
imp 854 226
imp 6865 226
all 27148
spec 892 20 2483
imp 1303 226
imp 3407 27151
spec 5034 314 5035
spec 27152 20 27153
spec 108 57 2483
mp 3407 27154 27155
mp 475 27156 2483
mp 277 27150 27157
spec 27149 8 27158
spec 27147 0 27159
mp 888 27160 2483
mp 226 27146 27161
mp 888 27162 2483
mp 98 27163 24209
+ 317 0
= 27165 447
imp 27166 95
all 27167
imp 27168 95
= 10 317
imp 27170 95
all 27171
imp 27172 95
= 175 19947
imp 27174 95
all 27175
imp 27176 95
+ 19947 0
= 27178 8
imp 27179 95
all 27180
imp 27181 95
imp 27182 192
imp 27177 27183
s 61
spec 24251 27185 24252
spec 27184 4280 27186
= 199 27185
spec 26994 27185 26995
= 0 317
= 317 0
= 317 199
refl 27185
law 27193
subst 27192 61 0 17919 27194
subst 27191 199 1410 18493 27195
subst 27191 1410 222 17947 27196
subst 27190 27185 222 27197 27194
subst 18475 222 27185 27198 18494
mp 27188 27189 27199
mp 27173 27187 27200
+ 154 0
= 27202 447
imp 27203 95
all 27204
imp 27205 95
= 27165 154
imp 27207 95
all 27208
imp 27209 95
= 27178 152
imp 27211 95
all 27212
imp 27213 95
= 153 8
imp 27215 95
all 27216
imp 27217 95
imp 27218 27182
imp 27214 27219
+ 19911 0
= 27221 20
imp 27222 95
all 27223
imp 27224 95
= 27221 8
imp 27226 95
all 27227
imp 27228 95
imp 114 27229
imp 27225 27230
all 27231
spec 131 27185 2483
spec 27232 76 27233
spec 27220 4280 27234
= 27178 2412
imp 27236 95
all 27237
imp 27238 95
imp 114 27239
imp 304 27240
imp 576 27241
= 27178 4824
imp 27243 95
all 27244
imp 27245 95
imp 114 27246
imp 304 27247
imp 18870 27248
all 27249
= 27178 154
imp 27251 95
all 27252
imp 27253 95
imp 114 27254
imp 304 27255
imp 475 27256
all 27257
all 27258
spec 909 57 2483
spec 27259 20 27260
spec 27250 0 27261
spec 27242 0 27262
mp 475 27263 2483
mp 226 27264 27161
mp 98 27265 24209
mp 27210 27235 27266
= 154 0
imp 27268 27218
spec 116 76 2483
spec 27269 4280 27270
mp 4281 27271 17615
mp 27206 27267 27272
mp 27169 27201 27273
mp 27043 27164 27274
intro 27275
intro 27276
gen 27277
gen 27278
gen 27279
mp 938 27039 27280
intro 27281
+ 25243 0
= 27283 154
imp 27284 95
all 27285
imp 27286 95
= 899 25243
imp 27288 95
all 27289
imp 27290 95
= 6400 21010
imp 27292 95
all 27293
imp 27294 95
+ 21010 0
= 27296 8
imp 27297 95
all 27298
imp 27299 95
= 6400 8
imp 27301 95
all 27302
imp 27303 95
imp 27300 27304
imp 27295 27305
* 481 133
s 27307
+ 27308 0
= 27309 20
imp 27310 95
all 27311
imp 27312 95
= 27309 8
imp 27314 95
all 27315
imp 27316 95
imp 114 27317
imp 27313 27318
all 27319
spec 131 24595 2483
spec 27320 5123 27321
spec 27306 76 27322
+ 152 57
+ 27324 0
= 27325 25243
imp 27326 95
all 27327
imp 27328 95
= 899 27324
imp 27330 95
all 27331
imp 27332 95
+ 6398 57
= 6400 27334
imp 27335 95
all 27336
imp 27337 95
+ 27334 0
= 27339 8
imp 27340 95
all 27341
imp 27342 95
imp 27343 27304
imp 27338 27344
+ 154 57
spec 27320 27346 27321
spec 27345 5123 27347
= 24595 27346
= 898 0
imp 27350 27304
spec 116 24595 2483
spec 27351 27346 27352
= 0 27324
= 27324 0
spec 25433 57 25434
= 27324 1410
refl 27346
law 27358
subst 27357 154 447 24017 27359
subst 27355 24794 24614 27356 27360
subst 27354 27346 24614 27361 27359
s 447
+ 19784 57
= 0 27364
= 27364 0
+ 19784 1
s 27367
= 27368 199
add0 447
law 27370
refl 24800
law 27372
subst 27369 24799 447 27371 27373
addS 447 1
law 27375
subst 27366 24800 27363 27374 27376
refl 24794
law 27378
subst 27365 24794 27363 27377 27379
= 898 199
refl 24595
law 27382
subst 27381 154 447 24017 27383
subst 27350 27363 24794 27380 27384
subst 27350 24794 24614 27356 27385
subst 27350 24614 27346 27362 27386
mp 27349 27353 27387
mp 27333 27348 27388
+ 152 20
+ 27390 0
= 27391 25243
imp 27392 95
all 27393
imp 27394 95
= 27325 27390
imp 27396 95
all 27397
imp 27398 95
+ 6398 118
= 27339 27400
imp 27401 95
all 27402
imp 27403 95
+ 27400 0
= 27405 8
imp 27406 95
all 27407
imp 27408 95
imp 27409 27343
imp 27404 27410
+ 27307 57
+ 27412 0
= 27413 20
imp 27414 95
all 27415
imp 27416 95
= 27413 8
imp 27418 95
all 27419
imp 27420 95
imp 114 27421
imp 27417 27422
all 27423
+ 154 8
spec 131 27346 2483
spec 27424 27425 27426
spec 27411 5123 27427
= 153 152
imp 27429 95
all 27430
imp 27431 95
+ 6398 0
= 27433 6398
imp 27434 95
all 27435
imp 27436 95
+ 6398 8
= 27339 27438
imp 27439 95
all 27440
imp 27441 95
imp 226 27442
imp 27437 27443
+ 27307 0
= 27445 27307
imp 27446 95
all 27447
imp 27448 95
+ 27307 20
+ 27450 0
+ 27307 8
= 27451 27452
imp 27453 95
all 27454
imp 27455 95
imp 114 27456
imp 27449 27457
all 27458
* 402 350
+ 27460 0
= 27461 118
imp 27462 95
all 27463
imp 27464 95
+ 27460 20
+ 27466 0
= 27467 141
imp 27468 95
all 27469
imp 27470 95
imp 114 27471
imp 27465 27472
all 27473
all 27474
spec 150 154 2483
spec 27475 154 27476
spec 27459 57 27477
spec 27444 8 27478
spec 98 154 2483
mp 27432 27479 27480
mp 304 27481 2483
mp 27399 27428 27482
= 27425 5123
= 27390 0
imp 27485 27409
spec 116 27425 2483
spec 27486 5123 27487
= 0 25243
subst 27489 5123 25578 25724 25722
+ 447 8
spec 25433 8 25434
= 27390 45
refl 27425
law 27494
subst 27493 154 447 24017 27495
subst 27485 27491 25578 27492 27496
subst 27485 25578 5123 27490 27497
mp 27484 27488 27498
mp 27395 27483 27499
mp 27329 27389 27500
mp 27291 27323 27501
= 27296 2412
imp 27503 95
all 27504
imp 27505 95
imp 127 27506
imp 18793 27507
* 805 20
+ 27509 0
= 27510 4824
imp 27511 95
all 27512
imp 27513 95
imp 114 27514
imp 18803 27515
all 27516
* 3336 20
+ 27518 0
= 27519 154
imp 27520 95
all 27521
imp 27522 95
imp 114 27523
imp 18816 27524
all 27525
all 27526
spec 163 234 2483
spec 27527 20 27528
spec 27517 8 27529
spec 27508 0 27530
mp 897 27531 2483
mp 114 27532 2483
mp 27287 27502 27533
intro 27534
intro 27535
intro 27536
gen 27537
gen 27538
gen 27539
gen 27540
mp 910 27282 27541
intro 27542
imp 840 226
all 27544
imp 890 27545
all 27546
imp 789 226
all 27548
ind 890
imp 446 790
spec 792 8 2483
spec 27551 0 27552
mp 789 27553 2483
subst 5376 0 57 27554 5378
spec 98 57 2483
subst 226 57 0 27555 27556
intro 27557
gen 27558
mp 27549 27550 27559
= 8 6651
imp 27561 95
imp 6650 27562
imp 27563 95
imp 27564 95
all 27565
imp 27566 95
imp 5501 27567
imp 6868 829
imp 27569 95
imp 27570 95
imp 330 27571
imp 27572 95
imp 27573 95
all 27574
imp 27575 95
imp 27576 95
all 27577
imp 27578 95
imp 27086 6670
imp 27580 95
imp 27581 95
all 27582
imp 27583 95
imp 27579 27584
all 27585
spec 865 20 2483
spec 27586 8 27587
spec 27568 0 27588
mp 840 27589 2483
mp 856 2483 2483
intro 27591
intro 27592
mp 858 2483 27593
intro 27594
dne 27595
subst 2380 8 855 27596 5369
spec 872 118 26750
imp 6650 226
spec 27599 0 2483
mp 854 2483 2483
intro 27601
intro 27602
mp 858 2483 27603
intro 27604
dne 27605
mp 854 27600 27606
mp 226 27598 27607
mp 999 27608 2483
subst 226 855 8 27597 27609
mp 304 2483 27610
intro 27611
gen 27612
mp 861 27590 27613
intro 27614
dne 27615
intro 27616
gen 27617
intro 27618
gen 27619
mp 27547 27560 27620
intro 27621
gen 27622
mp 893 27543 27623
intro 27624
+ 3629 0
= 27626 75
imp 27627 95
all 27628
imp 27629 95
= 222 3629
imp 27631 95
all 27632
imp 27633 95
= 27626 8
imp 27635 95
all 27636
imp 27637 95
imp 27638 226
imp 27634 27639
spec 5034 3629 5035
spec 27640 65 27641
= 57 3629
= 57 0
imp 27644 226
spec 116 57 2483
spec 27645 3629 27646
= 0 3629
refl 3629
law 27649
subst 27648 3629 57 3634 27650
mp 27643 27647 27651
mp 27634 27642 27652
= 27626 154
imp 27654 95
all 27655
imp 27656 95
imp 226 27657
imp 277 27658
= 22246 2412
imp 27660 95
all 27661
imp 27662 95
imp 114 27663
imp 999 27664
all 27665
spec 22261 8 22262
spec 27666 57 27667
spec 27659 0 27668
mp 304 27669 2483
mp 226 27670 2483
mp 27630 27653 27671
intro 27672
intro 27673
gen 27674
gen 27675
mp 874 27625 27676
intro 27677
imp 6657 95
= 118 5276
imp 27680 95
imp 5904 27681
imp 27682 95
imp 27683 95
all 27684
imp 27685 95
s 25776
= 10 27687
imp 27688 95
all 27689
imp 27690 95
* 0 27687
+ 27692 8
= 118 27693
imp 27694 95
all 27695
imp 27696 95
imp 27697 95
imp 27691 27698
imp 27699 95
imp 27700 95
all 27701
imp 19881 95
all 27703
imp 27704 95
all 27705
spec 803 8 2483
spec 27706 0 27707
spec 801 118 27708
= 133 5777
imp 27710 95
imp 6005 27711
imp 27712 95
imp 27713 95
all 27714
imp 27715 95
spec 27714 0 2483
= 133 323
imp 27718 95
all 27719
imp 27720 95
imp 27721 95
imp 321 27722
imp 27723 95
= 481 342
imp 27725 95
all 27726
imp 27727 95
imp 27728 95
imp 340 27729
imp 27730 95
= 481 594
imp 27732 95
all 27733
imp 27734 95
imp 27735 95
imp 593 27736
imp 27737 95
imp 27731 27738
imp 3360 27739
all 27740
all 27741
= 175 3365
imp 27743 95
all 27744
imp 27745 95
+ 3370 20
= 133 27747
imp 27748 95
all 27749
imp 27750 95
imp 27751 95
imp 27746 27752
imp 27753 95
imp 27754 95
imp 27742 27755
imp 27756 95
imp 27757 95
imp 27724 27758
imp 27759 95
imp 27760 95
all 27761
imp 27762 95
spec 5902 20 2483
= 315 19947
imp 27765 95
all 27766
imp 27767 95
+ 19952 57
= 118 27769
imp 27770 95
all 27771
imp 27772 95
imp 27773 95
imp 27768 27774
imp 27775 95
* 354 133
s 27777
= 489 27778
imp 27779 95
all 27780
imp 27781 95
* 0 27778
+ 27783 487
= 350 27784
imp 27785 95
all 27786
imp 27787 95
imp 27788 95
imp 27782 27789
imp 27790 95
imp 1258 27791
imp 585 27792
all 27793
all 27794
imp 27795 27701
imp 27796 95
imp 27797 95
imp 27776 27798
imp 27799 95
spec 27761 8 2483
mp 27776 2483 2483
= 422 5711
imp 27803 95
all 27804
imp 27805 95
* 1314 350
s 27807
= 589 27808
imp 27809 95
all 27810
imp 27811 95
* 0 27808
+ 27813 587
= 481 27814
imp 27815 95
all 27816
imp 27817 95
imp 27818 95
imp 27812 27819
imp 27820 95
imp 20697 27821
imp 27806 27822
* 354 481
s 27824
= 5677 27825
imp 27826 95
all 27827
imp 27828 95
* 0 27825
+ 27830 5675
= 402 27831
imp 27832 95
all 27833
imp 27834 95
imp 27835 95
imp 27829 27836
imp 27837 95
imp 1134 27838
imp 5940 27839
all 27840
spec 27841 8 2483
spec 27823 0 27842
= 19572 3336
imp 27844 95
all 27845
imp 27846 95
imp 20942 5251
imp 4865 27848
spec 21413 481 21414
spec 27849 805 27850
mp 585 27851 2483
spec 108 481 2483
mp 27847 27852 27853
mp 5443 27843 27854
mp 1258 27855 2483
intro 27856
intro 27857
gen 27858
gen 27859
mp 27795 2483 27860
mp 27700 27861 2483
intro 27862
mp 27797 27802 27863
intro 27864
mp 27800 27801 27865
intro 27866
mp 27763 27764 27867
intro 27868
mp 5904 2483 27869
* 5447 20
s 27871
= 762 27872
imp 27873 95
all 27874
imp 27875 95
* 0 27872
+ 27877 760
= 118 27878
imp 27879 95
all 27880
imp 27881 95
imp 27882 95
imp 27876 27883
imp 27884 95
= 638 27872
imp 27886 95
all 27887
imp 27888 95
+ 27877 133
= 118 27890
imp 27891 95
all 27892
imp 27893 95
imp 27894 95
imp 27889 27895
imp 27896 95
* 5719 118
s 27898
= 2613 27899
imp 27900 95
all 27901
imp 27902 95
* 0 27899
+ 27904 350
= 133 27905
imp 27906 95
all 27907
imp 27908 95
imp 27909 95
imp 27903 27910
imp 27911 95
= 10 27899
imp 27913 95
all 27914
imp 27915 95
+ 27904 8
= 133 27917
imp 27918 95
all 27919
imp 27920 95
imp 27921 95
imp 27916 27922
imp 27923 95
imp 27924 6717
imp 27912 27925
* 5944 133
s 27927
= 175 27928
imp 27929 95
all 27930
imp 27931 95
* 0 27928
+ 27933 20
= 350 27934
imp 27935 95
all 27936
imp 27937 95
imp 27938 95
imp 27932 27939
imp 27940 95
= 10 27928
imp 27942 95
all 27943
imp 27944 95
+ 27933 8
= 350 27946
imp 27947 95
all 27948
imp 27949 95
imp 27950 95
imp 27945 27951
imp 27952 95
imp 27953 110
imp 27941 27954
all 27955
imp 20697 110
imp 20685 27957
all 27958
all 27959
= 402 733
imp 27961 95
all 27962
imp 27963 95
imp 27964 95
imp 731 27965
imp 27966 95
= 402 745
imp 27968 95
all 27969
imp 27970 95
imp 27971 95
imp 744 27972
imp 27973 95
imp 27974 110
imp 27967 27975
all 27976
all 27977
all 27978
spec 758 20 2483
spec 27979 8 27980
spec 27960 506 27981
spec 27956 118 27982
spec 27926 5276 27983
mp 27897 27984 2483
= 2613 606
imp 27986 95
all 27987
imp 27988 95
= 3291 805
imp 27990 95
all 27991
imp 27992 95
* 805 118
s 27994
= 10 27995
imp 27996 95
all 27997
imp 27998 95
* 0 27995
+ 28000 8
= 133 28001
imp 28002 95
all 28003
imp 28004 95
imp 28005 95
imp 27999 28006
imp 28007 95
= 405 27899
imp 28009 95
all 28010
imp 28011 95
+ 27904 403
= 133 28013
imp 28014 95
all 28015
imp 28016 95
imp 28017 95
imp 28012 28018
imp 28019 95
imp 28008 28020
imp 27993 28021
imp 5443 27792
all 28023
spec 28024 133 2483
spec 28022 0 28025
spec 98 506 2483
mp 27989 28026 28027
mp 27700 28028 2483
mp 27885 27985 28029
mp 27680 27870 28030
intro 28031
mp 27683 27717 28032
intro 28033
mp 27716 2483 28034
intro 28035
gen 28036
mp 27702 27709 28037
intro 28038
dne 28039
intro 28040
mp 828 2483 2483
intro 28042
intro 28043
mp 830 2483 28044
intro 28045
dne 28046
mp 828 28041 28047
intro 28048
mp 812 2483 2483
intro 28050
intro 28051
mp 830 2483 28052
intro 28053
dne 28054
mp 812 28049 28055
intro 28056
mp 831 2483 2483
intro 28058
intro 28059
mp 833 2483 28060
intro 28061
dne 28062
mp 831 28057 28063
intro 28064
mp 833 2483 20587
intro 28066
dne 28067
mp 330 28065 28068
intro 28069
mp 834 28070 2483
mp 27686 2483 28071
intro 28072
gen 28073
mp 836 2483 28074
intro 28075
dne 28076
mp 27679 2483 28077
intro 28078
gen 28079
mp 839 2483 28080
intro 28081
dne 28082
intro 28083
gen 28084
gen 28085
gen 28086
mp 866 27678 28087
intro 28088
imp 720 95
all 28090
+ 1082 8
= 28092 20
imp 28093 95
all 28094
imp 28095 95
imp 28096 95
imp 744 28097
imp 28098 95
imp 28099 95
all 28100
imp 28101 95
* 199 8
spec 251 28103 2483
spec 28102 20 28104
imp 752 95
all 28106
imp 28107 95
spec 28106 0 2483
= 28092 350
imp 28110 95
all 28111
imp 28112 95
imp 28113 95
imp 744 28114
imp 28115 95
imp 28116 752
* 1012 0
+ 28118 8
= 28119 481
imp 28120 95
all 28121
imp 28122 95
imp 28123 95
imp 19749 28124
imp 28125 95
imp 28126 19758
all 28127
= 713 402
imp 28129 95
all 28130
imp 28131 95
imp 28132 95
imp 340 28133
imp 28134 95
= 402 342
imp 28136 95
all 28137
imp 28138 95
imp 28139 95
imp 340 28140
imp 28141 95
imp 28135 28142
all 28143
all 28144
spec 797 118 2483
spec 28145 20 28146
spec 28128 8 28147
spec 28117 0 28148
mp 720 28149 2483
mp 349 28109 28150
intro 28151
mp 28108 2483 28152
intro 28153
gen 28154
mp 28091 28105 28155
intro 28156
dne 28157
gen 28158
gen 28159
gen 28160
mp 804 28089 28161
intro 28162
mp 340 2483 2483
intro 28164
intro 28165
mp 719 2483 28166
intro 28167
dne 28168
mp 340 2483 28169
mp 717 2483 2483
intro 28171
intro 28172
mp 719 2483 28173
intro 28174
dne 28175
spec 735 0 2483
+ 22128 20
= 28178 45
= 1082 732
spec 72 336 2483
spec 28180 0 28181
refl 713
law 28183
subst 28179 712 341 28182 28184
= 0 28178
subst 28186 713 133 2483 28184
subst 5088 713 342 28185 28187
mp 343 28177 28188
intro 28189
mp 737 2483 28190
intro 28191
gen 28192
mp 716 28176 28193
intro 28194
dne 28195
mp 346 28170 28196
intro 28197
intro 28198
gen 28199
gen 28200
gen 28201
gen 28202
mp 798 28163 28203
intro 28204
= 8 57
= 20 57
= 638 19947
imp 28208 95
all 28209
imp 28210 95
+ 19952 133
= 118 28212
imp 28213 95
all 28214
imp 28215 95
imp 28216 95
imp 28211 28217
imp 28218 95
imp 19960 4806
imp 28219 28220
= 175 19911
imp 28222 95
all 28223
imp 28224 95
+ 19916 20
= 133 28226
imp 28227 95
all 28228
imp 28229 95
imp 28230 95
imp 28225 28231
imp 28232 95
= 10 19911
imp 28234 95
all 28235
imp 28236 95
+ 19916 8
= 133 28238
imp 28239 95
all 28240
imp 28241 95
imp 28242 95
imp 28237 28243
imp 28244 95
imp 28245 110
imp 28233 28246
all 28247
= 481 733
imp 28249 95
all 28250
imp 28251 95
imp 28252 95
imp 731 28253
imp 28254 95
= 481 745
imp 28256 95
all 28257
imp 28258 95
imp 28259 95
imp 744 28260
imp 28261 95
imp 28262 110
imp 28255 28263
all 28264
all 28265
all 28266
spec 758 8 2483
spec 28267 0 28268
spec 756 1 28269
spec 28248 20 28270
spec 28221 57 28271
mp 434 28272 2483
mp 330 28273 2483
intro 28274
mp 434 2483 2483
intro 28276
intro 28277
mp 779 2483 28278
intro 28279
dne 28280
mp 434 28275 28281
intro 28282
mp 778 2483 2483
intro 28284
intro 28285
mp 779 2483 28286
intro 28287
dne 28288
mp 778 28283 28289
intro 28290
mp 780 2483 2483
intro 28292
intro 28293
mp 782 2483 28294
intro 28295
dne 28296
mp 780 28291 28297
intro 28298
mp 782 2483 20587
intro 28300
dne 28301
mp 330 28299 28302
intro 28303
mp 783 28304 2483
mp 28207 2483 28305
intro 28306
gen 28307
mp 785 2483 28308
intro 28309
dne 28310
mp 28206 2483 28311
intro 28312
gen 28313
mp 788 2483 28314
intro 28315
dne 28316
intro 28317
gen 28318
gen 28319
mp 793 28205 28320
intro 28321
+ 1082 20
= 28323 350
imp 28324 95
all 28325
imp 28326 95
imp 28327 95
imp 731 28328
imp 28329 95
+ 22288 118
= 28331 481
imp 28332 95
all 28333
imp 28334 95
imp 28335 95
imp 22109 28336
imp 28337 95
= 10 21468
imp 28339 95
all 28340
imp 28341 95
+ 22288 8
= 28343 481
imp 28344 95
all 28345
imp 28346 95
imp 28347 95
imp 28342 28348
imp 28349 95
imp 28350 2419
imp 28338 28351
+ 22300 20
= 28353 402
imp 28354 95
all 28355
imp 28356 95
imp 28357 95
imp 21503 28358
imp 28359 95
= 10 21499
imp 28361 95
all 28362
imp 28363 95
+ 22300 8
= 28365 402
imp 28366 95
all 28367
imp 28368 95
imp 28369 95
imp 28364 28370
imp 28371 95
imp 28372 110
imp 28360 28373
all 28374
= 691 486
imp 28376 95
all 28377
imp 28378 95
imp 28379 95
imp 690 28380
imp 28381 95
= 240 486
imp 28383 95
all 28384
imp 28385 95
imp 28386 95
imp 238 28387
imp 28388 95
imp 28389 110
imp 28382 28390
all 28391
all 28392
spec 710 133 2483
spec 28393 335 28394
spec 28375 8 28395
spec 28352 0 28396
+ 21473 8
= 481 28398
imp 28399 95
all 28400
imp 28401 95
imp 28402 95
imp 28342 28403
imp 28404 95
imp 28405 28350
+ 22322 8
= 28407 402
imp 28408 95
all 28409
imp 28410 95
imp 28411 95
imp 1125 28412
imp 28413 95
imp 1134 28414
all 28415
= 486 342
imp 28417 95
all 28418
imp 28419 95
imp 28420 95
imp 340 28421
imp 28422 95
= 713 486
imp 28424 95
all 28425
imp 28426 95
imp 28427 95
imp 340 28428
imp 28429 95
imp 28423 28430
all 28431
all 28432
spec 724 133 2483
spec 28433 118 28434
spec 28416 20 28435
spec 28406 8 28436
mp 740 28437 2483
mp 28330 28397 28438
spec 28406 0 28436
mp 752 28440 2483
mp 28116 28439 28441
intro 28442
intro 28443
gen 28444
gen 28445
gen 28446
gen 28447
gen 28448
mp 759 28322 28449
intro 28450
mp 348 2483 28166
intro 28452
dne 28453
mp 340 2483 28454
spec 28325 0 2483
= 28178 0
subst 28457 342 133 22053 28185
mp 714 28456 28458
intro 28459
mp 28327 2483 28460
intro 28461
gen 28462
mp 345 22046 28463
intro 28464
dne 28465
mp 717 28455 28466
intro 28467
intro 28468
gen 28469
gen 28470
gen 28471
gen 28472
mp 725 28451 28473
intro 28474
imp 677 95
all 28476
+ 507 20
= 673 28478
= 5205 18378
= 133 118
imp 28480 28481
spec 5211 20 5212
spec 28482 507 28483
+ 25776 133
= 28485 0
= 481 0
+ 25316 118
+ 25776 118
= 28488 28489
imp 537 2419
imp 127 28491
spec 220 8 2483
spec 28492 0 28493
= 422 606
imp 28495 95
all 28496
imp 28497 95
= 638 805
imp 28499 95
all 28500
imp 28501 95
+ 607 118
= 28503 481
+ 25316 133
= 28505 481
imp 28506 210
imp 28504 28507
imp 28502 28508
= 2613 3336
imp 28510 95
all 28511
imp 28512 95
+ 3364 133
= 28514 402
* 805 0
+ 28516 350
= 28517 402
imp 28518 210
imp 28515 28519
imp 28513 28520
all 28521
= 3291 5711
imp 28523 95
all 28524
imp 28525 95
+ 3515 350
= 28527 486
* 3336 0
+ 28529 20
= 28530 486
imp 28531 210
imp 28528 28532
imp 28526 28533
all 28534
all 28535
= 638 5936
imp 28537 95
all 28538
imp 28539 95
+ 5979 118
= 28541 586
* 5711 0
+ 28543 20
= 28544 586
imp 28545 210
imp 28542 28546
imp 28540 28547
all 28548
all 28549
all 28550
all 5139
spec 685 350 2483
spec 28552 133 28553
spec 28551 20 28554
spec 28536 118 28555
spec 28522 0 28556
spec 28509 8 28557
mp 28498 28558 2483
mp 677 28559 2483
mp 674 28560 2483
mp 114 28494 28561
= 2613 805
imp 28563 95
all 28564
imp 28565 95
= 28485 481
= 28488 481
imp 28568 537
imp 28567 28569
imp 28566 28570
= 3291 3336
imp 28572 95
all 28573
imp 28574 95
+ 3364 350
= 28576 402
+ 28516 133
= 28578 402
imp 28579 210
imp 28577 28580
imp 28575 28581
all 28582
= 3337 5711
imp 28584 95
all 28585
imp 28586 95
+ 3515 481
= 28588 486
imp 28589 28532
imp 28587 28590
all 28591
all 28592
spec 28551 118 28554
spec 28593 20 28594
spec 28583 8 28595
spec 28571 0 28596
mp 672 28597 2483
mp 674 28598 2483
mp 677 28599 2483
mp 210 28562 28600
subst 2380 8 0 28601 5369
subst 5376 0 8 28602 5378
refl 28478
law 28604
subst 28490 8 0 28603 28605
= 0 28503
refl 676
law 28608
subst 28607 676 350 2483 28609
subst 28487 676 28478 28606 28610
subst 28486 350 28478 28611 2483
mp 28479 28484 28612
mp 6716 2483 28613
intro 28614
gen 28615
mp 28477 2483 28616
intro 28617
dne 28618
mp 40 2483 28619
intro 28620
gen 28621
mp 694 2483 28622
intro 28623
dne 28624
intro 28625
mp 702 2483 2483
intro 28627
intro 28628
mp 704 2483 28629
intro 28630
dne 28631
mp 702 28626 28632
intro 28633
mp 238 2483 2483
intro 28635
intro 28636
mp 704 2483 28637
intro 28638
dne 28639
mp 238 28634 28640
intro 28641
mp 705 28642 2483
intro 28643
mp 695 2483 2483
intro 28645
intro 28646
mp 697 2483 28647
intro 28648
dne 28649
mp 695 28644 28650
intro 28651
mp 690 2483 2483
intro 28653
intro 28654
mp 697 2483 28655
intro 28656
dne 28657
mp 690 28652 28658
intro 28659
mp 698 28660 2483
intro 28661
intro 28662
gen 28663
gen 28664
gen 28665
gen 28666
mp 711 28475 28667
intro 28668
s 28485
+ 28670 0
= 28671 28485
imp 28672 95
all 28673
imp 28674 95
spec 187 673 2483
+ 28503 0
= 28677 28485
imp 28678 95
all 28679
imp 28680 95
= 28671 28503
imp 28682 95
all 28683
imp 28684 95
+ 27994 350
s 28686
+ 28687 0
+ 27509 133
= 28688 28689
imp 28690 95
all 28691
imp 28692 95
+ 28689 0
= 28694 8
imp 28695 95
all 28696
imp 28697 95
= 28688 8
imp 28699 95
all 28700
imp 28701 95
imp 28698 28702
imp 28693 28703
* 3336 133
+ 28705 481
s 28706
+ 28707 0
= 28708 20
imp 28709 95
all 28710
imp 28711 95
= 28708 8
imp 28713 95
all 28714
imp 28715 95
imp 114 28716
imp 28712 28717
all 28718
s 673
spec 131 28720 2483
spec 28719 676 28721
spec 28704 673 28722
+ 25776 606
+ 28724 0
= 28725 28503
imp 28726 95
all 28727
imp 28728 95
= 28671 28724
imp 28730 95
all 28731
imp 28732 95
+ 27994 805
= 28688 28734
imp 28735 95
all 28736
imp 28737 95
+ 28734 0
= 28739 8
imp 28740 95
all 28741
imp 28742 95
imp 28743 28702
imp 28738 28744
+ 507 506
spec 28719 28746 28721
spec 28745 676 28747
+ 25776 506
+ 28749 0
= 28750 28724
imp 28751 95
all 28752
imp 28753 95
= 28671 28749
imp 28755 95
all 28756
imp 28757 95
+ 27994 606
= 28688 28759
imp 28760 95
all 28761
imp 28762 95
+ 28759 0
= 28764 8
imp 28765 95
all 28766
imp 28767 95
imp 28768 28702
imp 28763 28769
+ 507 234
spec 28719 28771 28721
spec 28770 28746 28772
= 28720 28771
= 28670 0
imp 28775 28702
spec 116 28720 2483
spec 28776 28771 28777
= 0 28749
addS 507 118
law 28780
refl 28771
law 28782
subst 28779 28771 28720 28781 28783
mp 28774 28778 28784
mp 28758 28773 28785
+ 25776 0
= 28787 25776
imp 28788 95
all 28789
imp 28790 95
+ 27994 0
= 28792 27994
imp 28793 95
all 28794
imp 28795 95
+ 27994 8
= 28764 28797
imp 28798 95
all 28799
imp 28800 95
imp 2828 28801
imp 28796 28802
+ 28705 0
= 28804 28705
imp 28805 95
all 28806
imp 28807 95
+ 28705 20
+ 28809 0
+ 28705 8
= 28810 28811
imp 28812 95
all 28813
imp 28814 95
imp 114 28815
imp 28808 28816
all 28817
+ 20448 0
= 28819 118
imp 28820 95
all 28821
imp 28822 95
+ 20448 20
+ 28824 0
= 28825 141
imp 28826 95
all 28827
imp 28828 95
imp 114 28829
imp 28823 28830
all 28831
all 28832
spec 150 507 2483
spec 28833 507 28834
spec 28818 234 28835
spec 28803 506 28836
spec 98 507 2483
mp 28791 28837 28838
mp 672 28839 2483
mp 28754 28786 28840
mp 28733 28748 28841
+ 607 0
= 28843 28503
imp 28844 95
all 28845
imp 28846 95
= 28725 607
imp 28848 95
all 28849
imp 28850 95
= 28739 27509
imp 28852 95
all 28853
imp 28854 95
= 27510 8
imp 28856 95
all 28857
imp 28858 95
imp 28859 28743
imp 28855 28860
+ 28705 3336
+ 28862 0
= 28863 20
imp 28864 95
all 28865
imp 28866 95
= 28863 8
imp 28868 95
all 28869
imp 28870 95
imp 114 28871
imp 28867 28872
all 28873
spec 131 28746 2483
spec 28874 675 28875
spec 28861 676 28876
* 606 174
+ 28878 0
= 28879 607
imp 28880 95
all 28881
imp 28882 95
= 28725 28878
imp 28884 95
all 28885
imp 28886 95
* 805 234
= 28739 28888
imp 28889 95
all 28890
imp 28891 95
+ 28888 0
= 28893 8
imp 28894 95
all 28895
imp 28896 95
imp 28897 28743
imp 28892 28898
* 506 9
spec 28874 28900 28875
spec 28899 675 28901
= 28746 28900
= 28724 0
imp 28904 28743
spec 116 28746 2483
spec 28905 28900 28906
= 0 28878
mulS 506 8
law 28909
refl 28900
law 28911
subst 28908 28900 28746 28910 28912
mp 28903 28907 28913
mp 28887 28902 28914
= 28893 3364
imp 28916 95
all 28917
imp 28918 95
imp 5251 28919
imp 27993 28920
= 3337 3336
imp 28922 95
all 28923
imp 28924 95
= 27519 3515
imp 28926 95
all 28927
imp 28928 95
imp 114 28929
imp 28925 28930
all 28931
= 20348 118
imp 28933 95
all 28934
imp 28935 95
* 5711 20
+ 28937 0
= 28938 154
imp 28939 95
all 28940
imp 28941 95
imp 114 28942
imp 28936 28943
all 28944
all 28945
spec 163 506 2483
spec 28946 506 28947
spec 28932 9 28948
spec 28921 0 28949
mp 27989 28950 28027
mp 192 28951 2483
mp 28883 28915 28952
mp 28851 28877 28953
= 676 676
spec 28845 20 2483
mp 28955 28956 28609
intro 28957
mp 28847 28954 28958
mp 28729 28842 28959
mp 28685 28723 28960
= 676 673
= 28503 0
imp 28963 28698
spec 116 676 2483
spec 28964 673 28965
= 0 28485
refl 673
law 28968
subst 28967 673 350 2483 28969
subst 28963 350 673 28970 2483
mp 28962 28966 28971
mp 28681 28961 28972
mp 28675 28676 28973
intro 28974
imp 210 95
spec 567 0 2483
spec 566 8 28977
mp 28976 28978 2483
mp 192 28975 28979
intro 28980
dne 28981
intro 28982
intro 28983
intro 28984
gen 28985
gen 28986
gen 28987
gen 28988
gen 28989
gen 28990
mp 686 28669 28991
intro 28992
imp 20905 1303
imp 18870 28994
spec 19005 118 19006
spec 28995 57 28996
mp 576 28997 2483
mp 580 28998 2483
mp 18999 19000 28999
intro 29000
dne 29001
intro 29002
mp 581 2483 29003
= 119 1
imp 29005 95
all 29006
imp 29007 95
imp 1167 226
imp 999 29009
spec 5034 20 5035
spec 29010 1 29011
mp 277 29012 2483
imp 4806 1167
spec 116 20 2483
spec 29014 1 29015
mp 271 29016 2483
mp 29008 29013 29017
mp 1352 19027 29018
intro 29019
dne 29020
intro 29021
mp 273 2483 29022
spec 649 0 2483
mp 542 4191 2483
intro 29025
mp 545 19664 29026
intro 29027
mp 548 29024 29028
intro 29029
intro 29030
intro 29031
mp 653 29023 29032
intro 29033
mp 656 29004 29034
intro 29035
intro 29036
intro 29037
intro 29038
intro 29039
intro 29040
gen 29041
gen 29042
gen 29043
gen 29044
mp 668 28993 29045
intro 29046
mp 192 2483 28979
intro 29048
dne 29049
intro 29050
gen 29051
gen 29052
mp 572 29047 29053
intro 29054
imp 5376 95
spec 215 8 24481
imp 969 537
spec 212 8 2483
spec 29058 0 29059
mp 206 29060 2483
mp 210 29057 29061
spec 26885 0 26886
subst 5376 0 8 2483 5378
mp 110 29063 29064
mp 114 2483 29065
intro 29066
mp 29056 29062 29067
intro 29068
gen 29069
gen 29070
mp 568 29055 29071
intro 29072
mp 556 2483 2483
intro 29074
intro 29075
mp 558 2483 29076
intro 29077
dne 29078
mp 553 2483 2483
intro 29080
intro 29081
mp 555 29079 29082
intro 29083
dne 29084
mp 475 29085 2483
mp 304 29086 2483
intro 29087
intro 29088
intro 29089
gen 29090
gen 29091
gen 29092
mp 565 29073 29093
intro 29094
imp 778 374
imp 29096 95
imp 29097 95
imp 330 29098
imp 29099 95
imp 29100 95
all 29101
imp 29102 95
imp 29103 95
all 29104
imp 29105 95
= 10 4341
imp 29107 95
all 29108
imp 29109 95
imp 29110 95
imp 226 29111
imp 29112 95
imp 29113 95
imp 29106 29114
imp 29115 95
spec 458 57 2483
spec 385 8 2483
mp 29106 2483 29118
= 0 4341
refl 316
law 29121
subst 29120 316 8 4364 29122
subst 192 8 316 29123 2483
mp 29110 21325 29124
intro 29125
mp 29113 29119 29126
intro 29127
mp 29116 29117 29128
intro 29129
intro 29130
intro 29131
mp 462 18995 29132
intro 29133
mp 465 18994 29134
intro 29135
intro 29136
gen 29137
gen 29138
mp 471 29095 29139
intro 29140
= 57 323
imp 29142 95
all 29143
imp 29144 95
imp 29145 95
imp 321 29146
imp 29147 95
= 57 342
imp 29149 95
all 29150
imp 29151 95
imp 29152 95
imp 340 29153
imp 29154 95
s 538
+ 29156 0
= 29157 356
imp 29158 95
all 29159
imp 29160 95
+ 361 538
= 57 29162
imp 29163 95
all 29164
imp 29165 95
imp 29166 95
imp 29161 29167
imp 29168 95
imp 29155 29169
imp 334 29170
all 29171
all 29172
imp 29148 95
imp 29173 29174
imp 29175 95
imp 29176 95
imp 29148 29177
imp 29178 95
imp 29179 95
all 29180
imp 29181 95
spec 383 57 2483
s 3629
= 315 29184
imp 29185 95
all 29186
imp 29187 95
* 0 29184
+ 29189 57
= 57 29190
imp 29191 95
all 29192
imp 29193 95
imp 29194 95
imp 29188 29195
imp 29196 95
* 174 57
s 29198
= 10 29199
imp 29200 95
all 29201
imp 29202 95
* 0 29199
+ 29204 8
= 57 29205
imp 29206 95
all 29207
imp 29208 95
imp 29209 95
imp 29203 29210
imp 29211 95
+ 27363 0
* 354 57
s 29214
= 29213 29215
imp 29216 95
all 29217
imp 29218 95
* 0 29215
+ 29220 447
= 57 29221
imp 29222 95
all 29223
imp 29224 95
imp 29225 95
imp 29219 29226
imp 29227 95
imp 29212 29228
imp 334 29229
all 29230
all 29231
imp 29197 95
imp 29232 29233
imp 29234 95
imp 29235 95
imp 29197 29236
imp 29237 95
spec 29180 57 2483
+ 314 1
= 29240 29184
spec 29186 1 2483
= 29240 0
= 0 29184
= 29184 0
= 29184 199
refl 29184
law 29247
subst 29246 3629 57 3634 29248
subst 29245 314 1432 2749 29249
subst 29244 29184 1432 29250 29248
= 29240 2
refl 29240
law 29253
subst 29252 314 1432 2749 29254
subst 29243 2719 1432 2723 29255
subst 29243 1432 29184 29251 29256
mp 29241 29242 29257
intro 29258
mp 29188 2483 29259
* 1 29184
+ 29261 57
= 57 29262
spec 29192 1 2483
= 0 29262
= 29262 0
= 29262 1410
= 29261 0
* 1 1432
spec 55 1432 2483
= 29261 54
refl 29261
law 29272
subst 29271 29184 1432 29250 29273
subst 29268 29269 1 29270 29274
refl 29262
law 29276
subst 29267 29261 1 29275 29277
subst 29266 7358 57 7359 29278
subst 29265 29262 57 29279 29277
mp 29263 29264 29280
intro 29281
mp 29194 29260 29282
intro 29283
mp 29197 2483 29284
mp 29232 2483 21425
mp 29197 29286 29284
intro 29287
mp 29235 29285 29288
intro 29289
mp 29238 29239 29290
intro 29291
mp 29182 29183 29292
intro 29293
gen 29294
mp 386 29141 29295
intro 29296
= 27202 133
imp 29298 95
imp 281 29299
imp 29300 95
imp 29301 95
all 29302
imp 29303 95
imp 277 29304
imp 29305 95
imp 2633 29306
imp 29307 95
imp 29308 95
all 29309
imp 29310 95
imp 3966 197
imp 2417 95
all 29313
imp 29314 95
imp 999 29315
imp 29316 95
imp 29312 29317
imp 29318 95
imp 29319 95
all 29320
imp 29321 95
spec 29320 8 2483
imp 287 4588
imp 2417 4627
all 29325
imp 4705 4656
all 29327
all 29328
spec 298 118 2483
spec 29329 20 29330
spec 29326 8 29331
spec 29324 0 29332
mp 261 29333 2483
mp 294 29323 29334
intro 29335
mp 29322 2483 29336
intro 29337
gen 29338
mp 263 2483 29339
intro 29340
dne 29341
mp 29311 2483 29342
intro 29343
gen 29344
mp 266 5320 29345
intro 29346
dne 29347
mp 311 2483 29348
intro 29349
* 8 1
+ 29351 0
= 29352 20
imp 29353 95
imp 390 29354
imp 29355 95
imp 29356 95
all 29357
imp 29358 95
imp 226 29359
imp 29360 95
imp 397 29361
imp 29362 95
spec 309 1 2483
mp 29360 18995 5383
intro 29365
mp 29363 29364 29366
intro 29367
mp 311 2483 29368
intro 29369
mp 198 29350 29370
intro 29371
dne 29372
gen 29373
gen 29374
mp 313 29297 29375
intro 29376
mp 273 2483 5419
spec 288 0 2483
mp 261 29379 2483
intro 29380
intro 29381
mp 291 29378 29382
intro 29383
intro 29384
gen 29385
gen 29386
gen 29387
gen 29388
mp 299 29377 29389
intro 29390
imp 29304 95
all 29392
imp 29393 95
imp 2918 95
all 29395
imp 29396 95
= 10 174
imp 29398 95
all 29399
imp 29400 95
+ 5112 8
= 29402 133
imp 29403 95
all 29404
imp 29405 95
imp 29406 95
imp 29401 29407
imp 29408 95
imp 29409 95
all 29410
spec 251 0 2483
spec 250 20 29412
+ 5123 0
= 29414 350
imp 29415 95
imp 24273 29416
imp 29417 95
imp 29418 95
all 29419
imp 29420 95
imp 29421 95
all 29422
imp 29423 95
+ 507 0
= 29425 481
imp 29426 95
imp 24364 29427
imp 29428 95
imp 29429 95
all 29430
imp 29431 95
imp 29432 95
all 29433
imp 29434 95
spec 29433 0 2483
imp 690 29404
imp 29437 95
spec 29419 8 2483
mp 29403 28653 2483
intro 29440
mp 29438 29439 29441
intro 29442
mp 29421 29436 29443
intro 29444
mp 29435 2483 29445
intro 29446
gen 29447
mp 29405 2483 29448
intro 29449
dne 29450
intro 29451
mp 29406 2483 2483
intro 29453
intro 29454
mp 29408 2483 29455
intro 29456
dne 29457
mp 29406 29452 29458
intro 29459
mp 29401 2483 2483
intro 29461
intro 29462
mp 29408 2483 29463
intro 29464
dne 29465
mp 29401 29460 29466
intro 29467
mp 29409 29468 2483
mp 29424 2483 29469
intro 29470
gen 29471
mp 29411 29413 29472
intro 29473
dne 29474
subst 29397 199 8 18909 29475
mp 29394 2483 29476
intro 29477
gen 29478
mp 202 25907 29479
intro 29480
dne 29481
intro 29482
gen 29483
gen 29484
mp 270 29391 29485
intro 29486
= 240 174
imp 29488 95
all 29489
imp 29490 95
imp 29491 95
imp 238 29492
imp 29493 95
imp 29494 95
all 29495
imp 29496 95
imp 250 29497
all 29498
= 29402 1
imp 29500 95
all 29501
imp 29502 95
imp 29503 95
imp 29401 29504
imp 29505 95
imp 29506 95
all 29507
imp 29508 95
ind 250
+ 64 1
= 29511 1
imp 29512 95
all 29513
imp 29514 95
imp 29515 95
imp 232 29516
imp 29517 95
spec 29507 1 2483
* 199 1
+ 29520 1
= 29521 1
spec 29513 1 2483
* 9 1
+ 29524 1
= 29525 0
mul0 199
law 29527
add0 29520
law 29529
subst 29526 29520 1 29528 29530
mp 29522 29523 29531
intro 29532
mp 29515 26696 29533
intro 29534
mp 29518 29519 29535
intro 29536
mp 29509 29510 29537
+ 675 8
= 29539 234
imp 29540 95
all 29541
imp 29542 95
imp 29543 95
imp 24273 29544
imp 29545 95
imp 29546 95
all 29547
imp 29548 95
mp 244 2483 2483
intro 29550
intro 29551
mp 246 2483 29552
intro 29553
dne 29554
+ 25316 8
= 29556 506
imp 29557 95
all 29558
imp 29559 95
imp 29560 95
imp 24364 29561
imp 29562 95
imp 29563 95
all 29564
imp 29565 95
= 9 234
imp 29567 95
= 19986 506
imp 29569 95
all 29570
imp 29571 95
+ 675 174
= 29573 234
imp 29574 95
all 29575
imp 29576 95
imp 29577 95
imp 29572 29578
imp 29579 95
spec 29564 9 2483
imp 18678 95
= 1315 8
imp 29583 95
all 29584
imp 29585 95
imp 29582 29586
imp 5251 29587
spec 216 9 2483
spec 29588 234 29589
mp 21366 29590 2483
mp 29568 29591 2483
mp 29572 2483 29592
+ 239 9
= 29594 174
spec 29575 0 2483
+ 507 174
= 29597 0
s 240
s 28478
= 29600 199
refl 29599
law 29602
subst 29601 240 20 2483 29603
addS 239 8
law 29605
subst 29598 29599 174 29604 29606
mp 29595 29596 29607
intro 29608
mp 29577 29593 29609
intro 29610
mp 29580 29581 29611
intro 29612
mp 29566 2483 29613
intro 29614
+ 675 1
= 29616 234
imp 29617 95
all 29618
imp 29619 95
imp 29620 95
imp 5029 29621
imp 29622 95
spec 29564 1 2483
spec 232 118 2483
mp 5029 2483 29625
* 234 199
+ 29627 1
= 29628 174
spec 29618 199 2483
+ 28900 1
= 29631 0
+ 239 234
= 28746 0
+ 70 0
+ 70 174
= 29635 29636
= 0 506
subst 26755 9 234 2483 26980
subst 29638 234 9 29639 18567
+ 64 9
refl 29641
law 29642
subst 29637 9 234 29640 29643
subst 29634 29594 174 29607 29644
mulS 234 0
law 29646
add0 29627
law 29648
subst 29632 29627 29633 29647 29649
subst 29632 29633 174 29645 29650
mp 29629 29630 29651
intro 29652
mp 29620 29626 29653
intro 29654
mp 29623 29624 29655
intro 29656
mp 29566 2483 29657
intro 29658
mp 29568 29615 29659
intro 29660
dne 29661
mp 29566 2483 29662
intro 29663
gen 29664
mp 243 29555 29665
intro 29666
dne 29667
intro 29668
mp 246 2483 28637
intro 29670
dne 29671
mp 238 29669 29672
mp 29549 2483 29673
intro 29674
gen 29675
mp 249 2483 29676
intro 29677
dne 29678
intro 29679
gen 29680
mp 29499 29538 29681
gen 29682
mp 252 29487 29683
intro 29684
gen 5403
mp 233 29685 29686
intro 29687
mp 198 18843 5381
intro 29689
gen 29690
mp 228 29688 29691
intro 29692
spec 21413 0 21414
spec 24250 8 29694
spec 20270 0 20271
mp 114 29696 2483
mp 193 29697 2483
mp 192 29695 29698
mp 210 29699 2483
mp 21399 21400 29700
intro 29701
dne 29702
intro 29703
intro 29704
gen 29705
gen 29706
mp 221 29693 29707
intro 29708
spec 895 0 2483
+ 506 8
= 29711 0
= 0 139
refl 141
law 29714
subst 29713 141 20 2483 29715
subst 2361 20 141 29716 5414
= 29711 134
+ 57 18378
+ 118 199
+ 133 9
= 0 29721
= 29721 0
+ 118 222
+ 133 2681
= 29725 0
+ 57 119
+ 57 18174
= 29728 222
spec 18146 0 18147
refl 29727
law 29731
subst 29729 119 18378 29730 29732
+ 133 222
+ 57 134
= 29734 29735
spec 18127 57 18128
spec 29736 0 29737
subst 29726 29727 29719 29733 29738
= 29721 134
refl 29720
law 29741
subst 29740 199 222 18494 29742
subst 29723 29724 29719 29739 29743
subst 29722 29720 29719 29744 29742
+ 23446 0
+ 22839 8
= 29747 0
+ 22839 0
= 29749 29735
spec 2685 118 2686
spec 29750 0 29751
subst 29748 29727 29719 29733 29752
= 29711 16
refl 422
law 29755
subst 29754 234 23446 23655 29756
subst 29712 29746 29719 29753 29757
subst 29712 29719 29720 29745 29758
subst 29718 199 8 18909 29759
subst 29712 141 20 29717 29760
mp 24245 29710 29761
intro 29762
mp 897 2483 29763
intro 29764
gen 29765
mp 202 18844 29766
intro 29767
dne 29768
mp 24248 2483 29769
intro 29770
= 118 119
= 0 23641
refl 18683
law 29774
subst 29773 18683 20 25554 29775
subst 29772 1 0 5379 29776
subst 4806 28 8 2483 29777
mp 40 2483 29778
intro 29779
dne 29780
mp 24248 2483 29781
intro 29782
mp 198 29771 29783
intro 29784
dne 29785
mp 24248 2483 29786
intro 29787
gen 29788
mp 113 2483 29789
intro 29790
dne 29791
intro 29792
intro 29793
gen 29794
gen 29795
mp 217 29709 29796
intro 29797
= 11 174
imp 29799 95
all 29800
imp 29801 95
imp 569 29802
all 29803
imp 212 29804
all 29805
imp 103 95
imp 29807 1356
all 29808
ind 212
mp 103 2483 5314
intro 29811
dne 29812
intro 29813
gen 29814
mp 29809 29810 29815
= 28 234
imp 29817 95
all 29818
imp 29819 95
spec 181 0 2483
spec 180 20 29821
imp 18936 637
spec 29823 0 2483
imp 1167 5057
spec 181 20 2483
spec 29825 0 29826
mp 127 29827 2483
subst 2818 199 8 18909 29828
mp 24248 2483 29829
intro 29830
mp 969 29824 29831
mp 537 29822 29832
subst 19192 199 8 18909 29833
mp 29820 2483 29834
intro 29835
gen 29836
mp 202 18844 29837
intro 29838
dne 29839
mp 29802 2483 29840
intro 29841
spec 103 9 2483
subst 1313 1 0 5379 29843
mp 29802 2483 29844
intro 29845
mp 198 29842 29846
intro 29847
dne 29848
intro 29849
gen 29850
intro 29851
gen 29852
mp 29806 29816 29853
mp 213 29798 29854
intro 29855
= 199 1
imp 29857 95
= 9 199
imp 29859 95
all 29860
imp 29861 95
imp 29858 29862
imp 204 29863
all 29864
imp 395 95
= 1 199
imp 29867 95
all 29868
imp 29869 95
imp 29866 29870
ind 204
mp 395 2483 3280
intro 29873
dne 29874
intro 29875
mp 29871 29872 29876
= 199 199
spec 29860 0 2483
refl 199
law 29880
mp 29878 29879 29881
intro 29882
intro 29883
intro 29884
gen 29885
mp 29865 29877 29886
mp 205 29856 29887
intro 29888
mp 192 29695 2483
spec 116 0 2483
spec 115 8 29891
subst 2380 8 0 2483 5369
mp 5376 29892 29893
mp 210 29890 29894
mp 21399 21400 29895
intro 29896
intro 29897
gen 29898
gen 29899
mp 196 29889 29900
intro 29901
nz 0
law 29903
+ 8 199
= 29905 18482
+ 0 9
= 29907 2
imp 29908 1304
+ 0 174
= 29910 16
= 174 8
imp 29911 29912
all 29913
spec 49 199 2483
spec 29914 1 29915
spec 29909 8 29916
+ 20 9
= 29918 0
= 0 18683
refl 18482
law 29921
subst 29920 18482 8 18687 29922
subst 25166 8 18482 29923 2483
+ 20 2681
= 29925 0
+ 20 222
= 29927 25175
spec 17723 57 17724
spec 29928 0 29929
subst 29926 2683 25163 25173 29930
= 29918 28
refl 29905
law 29933
subst 29932 199 222 18494 29934
subst 29919 17895 25163 29931 29935
subst 29919 25163 10 25185 29936
subst 29919 10 18482 29924 29937
mp 29906 29917 29938
mp 29857 29904 29939
mp 95 2483 29940
intro 29941
gen 29942
mp 185 2483 29943
intro 29944
dne 29945
intro 29946
gen 29947
mp 188 29902 29948
intro 29949
spec 5094 0 2483
= 18770 199
= 0 141
refl 28
law 29954
subst 29953 28 8 2483 29955
subst 2380 8 28 29956 5369
= 18770 0
+ 57 45
s 28
= 0 18771
= 18771 0
+ 45 57
+ 18109 57
= 29964 0
+ 0 16207
spec 17896 20 17898
+ 0 18680
+ 8 23637
= 29969 11
refl 29968
law 29971
subst 29970 18680 16207 25549 29972
+ 18109 0
= 29974 17721
spec 25 20 17989
spec 29975 57 29976
subst 29965 29968 29966 29973 29977
subst 29965 29966 29959 29967 29978
s 45
= 0 29964
+ 45 1
s 29982
+ 18109 1
s 29984
= 29985 199
add0 45
law 29987
refl 29983
law 29989
subst 29986 29982 45 29988 29990
addS 45 1
law 29992
subst 29965 29983 29980 29991 29993
refl 29963
law 29995
subst 29981 29963 29980 29994 29996
= 18771 199
refl 29960
law 29999
subst 29998 28 45 18381 30000
subst 29962 29980 29963 29997 30001
subst 29962 29963 29959 29979 30002
subst 29961 29960 29959 30003 30000
+ 23446 8
= 30005 0
+ 57 141
= 30007 222
refl 25175
law 30009
subst 30008 28 45 18381 30010
= 29746 29727
spec 2685 20 2686
spec 30012 0 30013
subst 30006 25175 29959 30011 30014
= 18770 16
refl 175
law 30017
subst 30016 174 16207 25564 30018
subst 29958 25174 29959 30015 30019
subst 29958 29959 29960 30004 30020
subst 29952 28 8 29957 30021
mp 176 29951 30022
intro 30023
mp 5096 2483 30024
intro 30025
gen 30026
mp 113 2483 30027
intro 30028
dne 30029
intro 30030
gen 30031
gen 30032
mp 182 29950 30033
intro 30034
spec 136 0 2483
+ 119 8
= 30037 21
= 18175 119
= 18174 118
imp 30039 30040
= 20853 11
= 20852 8
imp 30042 30043
all 30044
spec 43 119 2483
spec 30045 20 30046
spec 30041 8 30047
+ 18174 20
= 30049 0
+ 139 8
= 0 30051
= 30051 0
+ 18112 8
= 30054 0
+ 8 18378
spec 35 118 17725
+ 20 18174
= 30058 28
refl 17721
law 30060
subst 30059 119 18378 29730 30061
+ 18112 0
= 30063 18122
spec 17740 118 17741
spec 30064 0 30065
subst 30055 17721 30056 30062 30066
subst 30055 30056 18110 30057 30067
= 30051 16
refl 165
law 30070
subst 30069 141 18109 18148 30071
subst 30053 29974 18110 30068 30072
subst 30052 165 18110 30073 30071
+ 18378 8
+ 8 133
+ 30076 20
= 30077 0
+ 30076 0
= 30079 18067
spec 25 118 17989
spec 30080 8 30081
subst 30078 18143 18110 18151 30082
= 30049 45
refl 30037
law 30085
subst 30084 119 18378 29730 30086
subst 30050 30075 18110 30083 30087
subst 30050 18110 165 30074 30088
subst 30050 165 21 2483 30089
mp 30038 30048 30090
mp 120 30036 30091
intro 30092
mp 138 2483 30093
intro 30094
gen 30095
mp 168 2483 30096
intro 30097
dne 30098
intro 30099
gen 30100
gen 30101
gen 30102
mp 173 30035 30103
intro 30104
= 27433 152
imp 30106 95
all 30107
imp 30108 95
= 27445 6398
imp 30110 95
all 30111
imp 30112 95
+ 447 4590
+ 6398 30114
= 30115 152
spec 30111 30114 2483
+ 19784 70
+ 27307 30118
= 30119 855
= 0 22506
refl 1087
law 30122
subst 30121 1087 133 2483 30123
subst 4628 133 1087 30124 5219
* 22506 8
+ 19784 30126
+ 27307 30127
* 22506 0
= 30128 30129
= 0 18174
refl 119
law 30132
subst 30131 119 20 2483 30133
subst 2361 20 119 30134 5414
= 30128 0
+ 447 1269
+ 5276 30137
+ 70 30138
* 1087 119
* 22506 18174
= 0 30141
= 30141 0
+ 8 350
* 30144 18378
+ 20 481
* 30146 30076
= 30147 0
+ 70 447
+ 5276 1269
+ 30149 30150
+ 1357 19784
+ 760 19692
+ 30152 30153
= 30154 0
+ 447 30150
+ 70 30156
+ 19784 30153
+ 1357 30158
= 30159 4262
+ 19784 22587
+ 760 24633
= 30161 30162
spec 25608 5276 25609
spec 30163 1269 30164
refl 30157
law 30166
subst 30160 30156 30138 30165 30167
+ 30152 0
+ 1357 24633
= 30169 30170
spec 23437 447 23438
spec 30171 30150 30172
subst 30155 30157 30139 30168 30173
* 8 18378
* 350 18378
+ 30175 30176
* 20 30076
* 481 30076
+ 30178 30179
= 30180 0
+ 30149 30176
+ 30152 30179
= 30183 30169
= 30179 0
+ 4630 6398
+ 4849 27307
= 30187 0
+ 5276 6398
+ 760 27307
= 30190 22587
spec 23155 118 23156
refl 30189
law 30193
subst 30191 6398 1269 30192 30194
+ 0 27307
= 30187 30196
refl 30186
law 30198
subst 30197 4630 5276 23157 30199
subst 30188 30189 30150 30195 30200
* 481 11
+ 4849 6199
= 30202 30203
* 402 11
+ 4876 6142
= 30205 30206
all 30207
spec 80 350 2483
spec 30208 0 30209
spec 30204 118 30210
subst 30185 30186 30150 30201 30211
refl 30182
law 30213
subst 30184 30176 30150 30212 30214
+ 0 30179
= 30180 30216
= 30178 0
+ 65 447
+ 75 19784
= 30220 25432
refl 30219
law 30222
subst 30221 65 70 4283 30223
spec 78 118 4445
subst 30218 30219 30149 30224 30225
refl 30177
law 30227
subst 30217 30175 30149 30226 30228
subst 30181 30182 30151 30215 30229
* 30146 0
+ 76 6199
= 30231 30232
spec 4299 350 4300
spec 30233 18378 30234
subst 30148 30177 30151 30230 30235
subst 30148 30151 30139 30174 30236
* 30144 119
* 30146 18174
= 30239 30231
refl 30238
law 30241
subst 30240 119 18378 29730 30242
* 0 18174
= 30141 30244
spec 22801 8 22802
refl 30140
law 30247
subst 30245 1087 30144 30246 30248
subst 30143 30238 30145 30243 30249
subst 30143 30145 30139 30237 30250
subst 30142 30140 30139 30251 30248
+ 5276 447
+ 70 30253
+ 1269 30254
+ 760 19784
+ 1357 30256
+ 19692 30257
= 30258 0
+ 1269 30253
+ 70 30260
+ 19692 30256
+ 1357 30262
= 30263 4262
= 30262 0
+ 1269 447
+ 5276 30266
+ 19692 19784
+ 760 30268
= 30269 22587
+ 19692 0
+ 0 19692
= 30271 30272
spec 18 1269 2483
spec 30273 447 30274
refl 30267
law 30276
subst 30270 30266 30137 30275 30277
+ 19692 22587
+ 760 30271
= 30279 30280
+ 19719 11
+ 19719 0
+ 8 30283
= 30282 30284
all 30285
spec 37 1269 2483
spec 30286 5276 30287
spec 30281 447 30288
subst 30265 30267 30138 30278 30289
refl 30261
law 30291
subst 30264 30260 30138 30290 30292
+ 19692 4262
+ 1357 30271
= 30294 30295
spec 30286 70 30287
spec 30296 30253 30297
subst 30259 30261 30139 30293 30298
* 1087 0
+ 447 30300
+ 1269 30301
+ 19692 30127
= 30303 30271
= 30127 0
+ 70 5276
+ 447 30306
+ 1357 760
+ 19784 30308
= 30309 0
+ 447 5276
+ 70 30311
+ 19784 760
+ 1357 30313
= 30314 4262
spec 25433 5276 25434
refl 30312
law 30317
subst 30315 30311 30253 30316 30318
+ 19784 4262
= 30320 30170
spec 25608 70 25609
spec 30321 5276 30322
subst 30310 30312 30254 30319 30323
= 30127 24633
= 30126 0
* 30144 0
* 30146 8
= 30328 0
+ 65 4630
+ 75 4849
= 30331 0
+ 70 4630
+ 1357 4849
= 30334 4262
refl 30333
law 30336
subst 30335 4630 5276 23157 30337
= 30331 23161
refl 30330
law 30340
subst 30339 65 70 4283 30341
subst 30332 30333 30306 30338 30342
spec 30233 0 30234
subst 30329 30330 30306 30343 30344
= 30126 70
refl 30300
law 30347
subst 30346 1087 30144 30246 30348
subst 30326 30327 30306 30345 30349
refl 30301
law 30351
subst 30325 30300 30306 30350 30352
subst 30305 30307 30254 30324 30353
refl 30302
law 30355
subst 30304 30301 30254 30354 30356
+ 0 30127
= 30128 30358
+ 6398 30301
refl 30360
law 30361
subst 30359 6398 1269 30192 30362
subst 30136 30302 30255 30357 30363
subst 30136 30255 30139 30299 30364
subst 30136 30139 30140 30252 30365
subst 30130 119 20 30135 30366
subst 30120 1087 133 30125 30367
mp 30116 30117 30368
intro 30369
mp 30113 2483 30370
intro 30371
gen 30372
mp 122 2483 30373
intro 30374
dne 30375
mp 30109 2483 30376
intro 30377
gen 30378
mp 137 2483 30379
intro 30380
dne 30381
intro 30382
intro 30383
gen 30384
gen 30385
gen 30386
gen 30387
mp 164 30105 30388
intro 30389
+ 18737 0
= 30391 139
imp 30392 95
all 30393
imp 30394 95
+ 18756 0
= 30396 18737
imp 30397 95
all 30398
imp 30399 95
+ 18737 11
= 30401 139
spec 30398 11 2483
+ 18756 21
= 30404 18378
+ 22506 0
= 30404 30406
= 30404 0
+ 118 350
+ 8 30409
+ 0 30410
+ 1087 119
+ 22506 18174
= 0 30413
= 30413 0
+ 30144 18378
+ 30146 30076
= 30417 0
+ 0 30409
+ 8 30419
spec 35 30409 17725
+ 350 18378
+ 8 30422
+ 481 30076
+ 20 30424
= 30425 28
= 30424 0
+ 0 18737
+ 8 18756
= 30429 11
spec 22801 118 22802
refl 30428
law 30432
subst 30430 18737 30409 30431 30433
+ 481 11
+ 8 5079
= 30435 30436
+ 402 11
+ 8 19572
= 30438 30439
all 30440
spec 37 350 2483
spec 30441 0 30442
spec 30437 118 30443
subst 30427 30428 30419 30434 30444
refl 30423
law 30446
subst 30426 30422 30419 30445 30447
+ 30146 0
+ 20 5079
= 30449 30450
spec 17740 350 17741
spec 30451 18378 30452
subst 30418 30423 30420 30448 30453
subst 30418 30420 30411 30421 30454
+ 30144 119
+ 30146 18174
= 30457 30449
refl 30456
law 30459
subst 30458 119 18378 29730 30460
+ 0 18174
= 30413 30462
refl 30412
law 30464
subst 30463 1087 30144 30246 30465
subst 30415 30456 30416 30461 30466
subst 30415 30416 30411 30455 30467
subst 30414 30412 30411 30468 30465
+ 30409 16
+ 133 481
+ 30471 18048
= 30472 0
+ 0 30144
+ 118 30474
+ 8 30146
+ 133 30476
= 30477 0
+ 118 30144
+ 0 30479
+ 133 30146
+ 8 30481
= 30482 11
spec 18123 350 18129
refl 30480
law 30485
subst 30483 30479 30410 30484 30486
spec 18068 30144 18134
subst 30478 30480 30411 30487 30488
+ 350 16
+ 118 30490
+ 481 18048
+ 133 30492
= 30493 134
= 30492 0
+ 0 1087
+ 8 22506
= 30497 11
refl 30496
law 30499
subst 30498 1087 30144 30246 30500
spec 30437 8 30443
subst 30495 30496 30474 30501 30502
refl 30491
law 30504
subst 30494 30490 30474 30503 30505
+ 30471 0
+ 133 5079
= 30507 30508
spec 18162 350 18163
spec 30509 16 30510
subst 30473 30491 30475 30506 30511
subst 30473 30475 30411 30489 30512
+ 30409 11
+ 30471 21
= 30515 30507
refl 30514
law 30517
subst 30516 11 16 17732 30518
= 30404 18199
refl 30401
law 30521
subst 30520 18737 30409 30431 30522
subst 30408 30514 30470 30519 30523
subst 30408 30470 30411 30513 30524
subst 30408 30411 30412 30469 30525
subst 30407 119 20 30135 30526
subst 30405 1087 133 30125 30527
mp 30402 30403 30528
intro 30529
mp 30400 2483 30530
intro 30531
gen 30532
mp 122 2483 30533
intro 30534
dne 30535
mp 30395 2483 30536
intro 30537
gen 30538
mp 137 2483 30539
intro 30540
dne 30541
intro 30542
intro 30543
gen 30544
gen 30545
gen 30546
gen 30547
mp 151 30390 30548
intro 30549
= 18066 20
spec 5076 11 2483
+ 350 21
= 30553 0
= 30553 16
= 0 20852
subst 30556 18174 118 2483 20991
subst 4555 118 18174 30557 6119
+ 0 30076
+ 20852 8
= 0 30560
= 30560 0
+ 21163 8
= 30563 0
+ 8 5205
spec 35 133 17725
+ 20 1087
= 30567 28
spec 22864 0 22865
refl 18067
law 30570
subst 30568 134 5205 30569 30571
+ 21163 0
+ 20 5074
= 30573 30574
spec 17740 133 17741
spec 30575 0 30576
subst 30564 18067 30565 30572 30577
subst 30564 30565 30559 30566 30578
= 30560 16
spec 22864 8 22865
refl 18175
law 30582
subst 30580 18174 30076 30581 30583
subst 30562 30079 30559 30579 30584
subst 30561 18175 30559 30585 30583
+ 133 16
+ 350 18048
= 30588 0
+ 8 20852
= 30590 11
refl 30462
law 30592
subst 30591 18174 30076 30581 30593
all 30437
spec 37 133 2483
spec 30595 0 30596
spec 18126 8 30597
subst 30589 30462 30559 30594 30598
= 30553 5074
refl 18066
law 30601
subst 30600 11 16 17732 30602
subst 30554 30587 30559 30599 30603
subst 30554 30559 18175 30586 30604
subst 30555 18174 118 30558 30605
subst 30554 119 20 30135 30606
mp 30551 30552 30607
intro 30608
mp 5078 2483 30609
intro 30610
gen 30611
mp 122 2483 30612
intro 30613
dne 30614
mp 22183 2483 30615
intro 30616
gen 30617
mp 122 2483 30618
intro 30619
dne 30620
intro 30621
intro 30622
gen 30623
gen 30624
gen 30625
mp 132 30550 30626
intro 30627
= 18482 0
spec 112 1 2483
= 18683 0
subst 30631 8 0 2483 18687
mp 30629 30630 30632
intro 30633
intro 30634
gen 30635
gen 30636
mp 117 30628 30637
intro 30638
= 1410 199
spec 106 57 2483
= 0 9
subst 30642 199 222 18494 29881
subst 18480 222 199 30643 17947
mp 30640 30641 30644
intro 30645
gen 30646
mp 109 30639 30647
intro 30648
spec 101 0 2483
mp 6 30650 4747
intro 30651
gen 30652
mp 104 30649 30653
intro 30654
spec 96 1 2483
mp 3 30656 18486
intro 30657
gen 30658
mp 99 30655 30659
intro 30660
* 75 199
* 8 199
* 20 30663
= 30662 30664
imp 90 30665
all 30666
* 65 1
* 8 51
= 30668 30669
ind 90
* 75 1
= 30672 0
* 20 1
= 30674 76
= 0 29351
mul0 0
law 30677
refl 51
law 30679
subst 30676 51 1 30678 30680
refl 29351
law 30682
subst 30675 1 51 30681 30683
= 0 30674
mul0 8
law 30686
subst 30685 29351 1 30687 30683
subst 2785 29351 30669 30684 30688
mul0 65
law 30690
subst 30673 1 30669 30689 30691
mp 30670 30671 30692
* 282 9
= 30694 0
+ 88 75
* 282 8
+ 30697 282
= 30698 0
+ 89 75
+ 25847 282
= 30701 0
+ 65 8
* 20 30703
+ 75 20
* 118 30705
= 30706 939
= 0 1400
mulS 8 0
law 30709
refl 30663
law 30711
subst 30708 30663 30703 30710 30712
refl 30704
law 30714
subst 30707 30703 30663 30713 30715
= 0 30706
* 118 257
+ 25847 939
= 30718 30719
spec 17697 65 17698
spec 30720 8 30721
subst 30717 30704 30700 30722 30715
subst 30702 30704 30664 30716 30723
= 30698 17685
refl 30696
law 30726
subst 30725 88 89 2483 30727
subst 30699 30700 30664 30724 30728
mulS 75 0
law 30730
subst 30695 30696 30664 30729 30731
intro 30732
gen 30733
mp 30667 30693 30734
gen 30735
gen 30736
mp 93 30661 30737
intro 30738
* 1418 8
= 30740 0
* 0 21
* 8 1418
= 30743 0
+ 4280 70
+ 447 1357
= 30746 0
+ 76 70
+ 154 1357
= 30749 27202
spec 72 0 2483
spec 71 8 30751
refl 30748
law 30753
subst 30750 70 65 30752 30754
= 30746 18552
spec 71 20 30751
refl 30745
law 30758
subst 30756 4280 76 30757 30759
subst 30747 30748 83 30755 30760
* 8 119
+ 447 65
= 30762 30763
spec 79 20 4513
spec 30764 8 30765
subst 30744 30745 83 30761 30766
* 1418 0
* 0 1418
= 30768 30769
spec 72 21 2483
spec 30770 0 30771
subst 30741 30742 83 30767 30772
gen 30773
gen 30774
gen 30775
mp 87 30739 30776
intro 30777
* 20 29905
* 20 199
+ 75 30780
= 30779 30781
imp 78 30782
all 30783
* 8 2
+ 65 29351
= 30785 30786
ind 78
* 20 18482
= 30789 0
= 75 0
+ 65 1
+ 75 1
= 30793 257
refl 30792
law 30795
subst 30794 1 29351 30688 30796
= 0 30793
add0 65
law 30799
subst 30798 30792 65 30800 30796
subst 30791 30792 30786 30797 30801
= 30789 76
refl 30785
law 30804
subst 30803 2 0 18486 30805
subst 30790 65 30786 30802 30806
mp 30787 30788 30807
* 118 29918
= 30809 0
* 20 12
s 21
* 118 30812
= 30813 0
+ 74 20
* 118 21
+ 30816 118
= 30817 0
+ 77 20
+ 282 154
+ 30820 118
= 30821 0
+ 76 20
+ 75 30823
+ 154 118
+ 282 30825
= 30826 283
* 118 9
= 0 30828
mulS 20 0
law 30830
refl 30780
law 30832
subst 30829 30780 30823 30831 30833
refl 30824
law 30835
subst 30827 30823 30780 30834 30836
+ 30820 0
+ 282 27202
= 30838 30839
+ 4810 0
+ 2327 11
= 30841 30842
all 30843
spec 26 75 2483
spec 30844 76 30845
spec 30840 20 30846
subst 30822 30824 30781 30837 30847
= 30817 18378
refl 30815
law 30850
subst 30849 74 77 2483 30851
subst 30818 30819 30781 30848 30852
mulS 20 11
law 30854
subst 30814 30815 30781 30853 30855
= 30809 939
addS 8 0
law 30858
refl 30779
law 30860
subst 30857 29905 12 30859 30861
subst 30810 30811 30781 30856 30862
intro 30863
gen 30864
mp 30784 30808 30865
gen 30866
gen 30867
mp 81 30778 30868
intro 30869
= 30663 28103
imp 71 30871
all 30872
= 51 54
ind 71
= 29351 0
= 0 4750
spec 55 0 2483
refl 54
law 30879
subst 30877 54 1 30878 30880
subst 30876 1 54 30881 30678
mp 30874 30875 30882
= 1400 0
= 30705 0
+ 70 8
* 9 20
= 0 30887
spec 68 0 2483
spec 67 8 30889
refl 28103
law 30891
subst 30888 28103 30886 30890 30892
= 30705 45
refl 30703
law 30895
subst 30894 65 70 2483 30896
subst 30885 30886 28103 30893 30897
subst 30884 30703 28103 30898 30710
intro 30899
gen 30900
mp 30873 30883 30901
gen 30902
mp 73 30870 30903
intro 30904
* 9 199
+ 30663 199
= 30906 30907
imp 67 30908
all 30909
+ 51 1
= 29520 30911
ind 67
= 29524 0
+ 29351 1
= 0 30915
add0 51
law 30917
refl 30911
law 30919
subst 30916 30911 51 30918 30920
subst 2785 51 30911 30921 30681
subst 30914 1 30911 30922 29528
mp 30912 30913 30923
* 174 9
= 30925 0
+ 5109 174
= 30927 0
+ 66 9
+ 75 8
+ 30930 174
= 30931 0
+ 66 8
s 30933
+ 30930 20
s 30935
= 30936 0
+ 30703 0
s 30938
+ 30705 8
s 30940
= 30941 0
+ 30703 199
+ 30705 9
= 30944 29907
refl 30943
law 30946
subst 30945 30703 30663 30713 30947
= 0 30944
addS 30703 0
law 30950
subst 30949 30943 30939 30951 30947
subst 30942 30943 30907 30948 30952
= 30936 199
+ 30930 0
+ 257 8
= 30955 30956
+ 1070 0
+ 283 8
= 30958 30959
all 30960
spec 32 65 2483
spec 30961 0 30962
spec 30957 8 30963
refl 30934
law 30965
subst 30954 30933 30938 30964 30966
subst 30937 30939 30907 30953 30967
addS 66 8
law 30969
subst 30932 30934 30907 30968 30970
= 30927 29910
subst 30972 64 66 2483 29643
subst 30928 30929 30907 30971 30973
mulS 9 0
law 30975
subst 30926 29641 30907 30974 30976
intro 30977
gen 30978
mp 30910 30924 30979
gen 30980
mp 69 30905 30981
intro 30982
* 57 199
= 30984 199
imp 62 30985
all 30986
* 57 1
= 30988 1
ind 62
mul0 57
law 30991
mp 30989 30990 30992
* 57 9
= 30994 0
+ 61 57
+ 316 57
= 30997 0
+ 61 1
s 30999
+ 316 1
s 31001
= 31002 0
subst 27192 61 0 2483 27194
= 31002 199
add0 61
law 31006
refl 31000
law 31008
subst 31005 30999 61 31007 31009
subst 31003 27185 199 31004 31010
addS 61 1
law 31012
subst 30998 31000 199 31011 31013
mulS 57 0
law 31015
subst 30995 30996 199 31014 31016
intro 31017
gen 31018
mp 30987 30993 31019
mp 63 30983 31020
intro 31021
= 4477 0
+ 51 0
+ 29351 8
= 31025 0
= 31025 16
refl 31024
law 31028
subst 31027 51 1 30678 31029
subst 31026 5 0 4747 31030
mulS 0 1
law 31032
subst 31023 31024 0 31031 31033
gen 31034
mp 60 31022 31035
intro 31036
* 1 199
= 31038 1
imp 55 31039
all 31040
* 1 1
= 31042 1
ind 55
mul0 1
law 31045
mp 31043 31044 31046
* 1 9
= 31048 0
+ 54 1
+ 4750 1
= 31051 0
add0 54
law 31053
subst 31052 54 1 2483 31054
mulS 1 0
law 31056
subst 31049 31050 1 31055 31057
intro 31058
gen 31059
mp 31041 31047 31060
mp 56 31037 31061
intro 31062
gen 30678
mp 53 31063 31064
intro 31065
= 119 28
imp 31067 6716
= 134 11
imp 31069 4830
all 31070
spec 43 20 2483
spec 31071 8 31072
spec 31068 0 31073
= 141 0
= 18109 0
spec 17 8 17946
subst 31076 16 11 31077 2483
subst 31075 45 11 31078 18381
mp 39 31074 31079
intro 31080
gen 31081
gen 31082
gen 31083
mp 50 31066 31084
intro 31085
+ 20 199
= 31087 29905
imp 31088 40
imp 41 31089
all 31090
= 18482 2
imp 31092 110
ind 41
subst 30631 2 0 18486 2483
subst 2419 18482 0 31095 29923
intro 31096
mp 31093 31094 31097
= 29960 12
inj 28 11
law 31100
+ 118 9
= 31102 0
subst 31103 29905 12 30859 2483
= 0 31102
addS 20 0
law 31106
refl 31087
law 31108
subst 31105 31087 29960 31107 31109
subst 29962 31087 12 31104 31110
mp 31099 31101 31111
mp 39 2483 31112
intro 31113
intro 31114
gen 31115
mp 31091 31098 31116
gen 31117
gen 31118
mp 44 31086 31119
intro 31120
+ 118 21
= 31122 0
+ 1418 8
= 31124 0
+ 18048 0
+ 18202 0
= 31127 18064
spec 17740 20 17741
spec 31128 0 31129
= 31124 16
spec 18379 8 18380
refl 22
law 31133
subst 31131 21 18048 31132 31134
subst 31125 31126 34 31130 31135
= 0 31124
+ 1418 0
= 31138 18063
spec 18177 8 18178
spec 31139 0 31140
subst 31137 22 23 31141 31134
subst 31123 22 34 31136 31142
gen 31143
gen 31144
gen 31145
mp 38 31121 31146
intro 31147
+ 20 16
+ 141 20
= 0 31150
spec 18177 0 18178
spec 17739 8 31152
refl 29
law 31154
subst 31151 29 31149 31153 31155
= 31122 119
refl 23
law 31158
subst 31157 11 16 17732 31159
subst 31123 31149 29 31156 31160
subst 31125 23 29 31161 31141
gen 31162
gen 31163
gen 31164
mp 33 31148 31165
intro 31166
+ 21 199
+ 20 29905
= 31168 31169
imp 24 31170
all 31171
+ 11 1
+ 8 2
= 31173 31174
ind 24
+ 21 1
= 31177 0
= 21 28
= 0 18482
refl 2
law 31181
subst 31180 2 0 18486 31182
refl 11
law 31184
subst 31179 0 2 31183 31185
add0 11
law 31187
subst 31178 11 31174 31186 31188
mp 31175 31176 31189
+ 1418 9
= 31191 0
s 22
s 31124
= 31194 0
s 23
s 31122
= 31197 0
+ 20 12
+ 118 30812
= 31200 119
= 0 29918
subst 31202 29905 12 30859 29934
refl 31199
law 31204
subst 31201 12 29905 31203 31205
= 0 31200
addS 20 11
law 31208
subst 31207 31199 31196 31209 31205
subst 31198 31199 31169 31206 31210
= 31194 199
refl 31193
law 31213
subst 31212 22 23 2483 31214
subst 31195 31196 31169 31211 31215
addS 21 0
law 31217
subst 31192 31193 31169 31216 31218
intro 31219
gen 31220
mp 31172 31190 31221
gen 31222
gen 31223
mp 27 31167 31224
intro 31225
= 29905 25158
imp 17 31227
all 31228
= 2 5
ind 17
+ 1 8
= 0 31232
refl 5
law 31234
subst 31233 5 0 4747 31235
subst 30629 0 5 31236 18486
mp 31230 31231 31237
= 30812 0
s 16
= 0 25161
spec 14 0 2483
spec 13 8 31242
subst 31241 25158 31240 31243 25190
= 30812 199
refl 12
law 31246
subst 31245 11 16 2483 31247
subst 31239 31240 25158 31244 31248
subst 29919 12 25158 31249 30859
intro 31250
gen 31251
mp 31229 31238 31252
gen 31253
mp 19 31226 31254
intro 31255
+ 9 199
s 29905
= 31257 31258
imp 13 31259
all 31260
+ 199 1
= 31262 18481
ind 13
+ 9 1
= 31265 0
subst 29859 0 2 31183 29881
add0 199
law 31268
subst 31266 199 18481 31267 31269
mp 31263 31264 31270
+ 174 9
= 31272 0
s 10
s 25164
= 31275 0
s 12
s 30812
= 31278 199
refl 31277
law 31280
subst 31279 12 29905 31203 31281
= 31275 199
refl 31274
law 31284
subst 31283 10 12 2483 31285
subst 31276 31277 31258 31282 31286
addS 9 0
law 31288
subst 31273 31274 31258 31287 31289
intro 31290
gen 31291
mp 31261 31271 31292
gen 31293
mp 15 31256 31294
intro 31295
+ 1 199
= 31297 199
imp 6 31298
all 31299
= 16342 1
ind 6
mp 31301 31302 16350
+ 1 9
= 31304 0
s 5
s 31232
= 31307 199
refl 31306
law 31309
subst 31308 5 0 2483 31310
addS 1 0
law 31312
subst 31305 31306 199 31311 31313
intro 31314
gen 31315
mp 31300 31303 31316
mp 7 31296 31317
intro 31318
gen 18486
mp 4 31319 31320"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) + n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n5) + n7) = n1) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n7 : Nat, ((n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → (((((∀ n3 : Nat, ((((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (n2 * n2)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (n2 * n2))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) + n1) = n0)) → (∃ n1 : Nat, (∃ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + (Nat.succ 0))))) ∧ ((∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n5) + n7) = n1)) → (((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) → ((∃ n7 : Nat, (((Nat.succ (n6 * (Nat.succ (Nat.succ 0)))) + n7) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n7 : Nat, (n3 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ n1) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ n1) * n4))) + n2)))))))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) ∧ ((∃ n3 : Nat, (((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (n2 * n2)) + n3) = n0)) ∧ (∃ n3 : Nat, (((Nat.succ n0) + n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (n2 * n2))))))))))) :=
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
