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
  peanis_table% "v n3
s 0
v n0
+ 1 2
z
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
s 128
s 129
s 130
s 131
* 132 68
* 8 133
v n2
* 135 135
* 134 136
= 3 137
bot
imp 138 139
all 140
imp 141 139
v n1
* 143 143
+ 144 2
* 6 0
= 145 146
imp 147 139
all 148
imp 149 139
s 146
+ 151 2
s 143
* 153 153
= 152 154
imp 155 139
all 156
imp 157 139
imp 158 139
imp 150 159
imp 160 139
+ 153 2
* 20 20
* 163 135
= 162 164
imp 165 139
all 166
imp 167 139
imp 161 168
imp 142 169
all 170
all 171
all 172"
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
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 0 1
imp 175 95
s 0
= 8 177
imp 178 95
all 179
imp 180 95
imp 176 181
all 182
imp 109 95
= 11 20
imp 185 95
all 186
imp 187 95
imp 184 188
all 189
all 190
imp 105 95
= 161 8
imp 193 95
all 194
imp 195 95
imp 192 196
imp 109 197
all 198
all 199
= 10 20
imp 201 95
all 202
imp 203 95
imp 184 204
all 205
all 206
* 65 65
* 8 8
* 0 0
* 209 210
= 208 211
all 212
all 213
+ 0 57
= 177 215
all 216
s 57
* 218 113
+ 219 8
* 218 20
+ 221 0
+ 220 222
+ 113 20
* 218 224
+ 225 11
= 223 226
all 227
all 228
all 229
all 230
* 218 0
+ 232 218
* 218 215
+ 234 1
= 233 235
all 236
+ 57 57
* 218 57
+ 239 1
= 238 240
= 218 240
+ 240 57
+ 239 57
= 243 244
s 218
= 246 244
+ 244 57
* 218 240
+ 249 1
= 248 250
s 246
= 252 250
+ 250 57
+ 249 57
= 254 255
s 252
= 257 255
+ 255 57
* 218 244
+ 260 1
= 259 261
s 257
= 263 261
+ 261 57
+ 260 57
= 265 266
s 263
= 268 266
+ 266 57
* 218 250
+ 271 1
= 270 272
s 268
= 274 272
+ 272 57
+ 271 57
= 276 277
s 274
= 279 277
+ 277 57
* 218 255
+ 282 1
= 281 283
s 279
= 285 283
+ 283 57
+ 282 57
= 287 288
s 285
= 290 288
+ 288 57
* 218 261
+ 293 1
= 292 294
s 290
= 296 294
+ 294 57
+ 293 57
= 298 299
s 296
= 301 299
+ 299 57
* 218 266
+ 304 1
= 303 305
s 301
= 307 305
+ 305 57
+ 304 57
= 309 310
s 307
= 312 310
+ 310 57
* 218 272
+ 315 1
= 314 316
s 312
= 318 316
* 218 8
+ 320 0
* 20 321
* 218 75
+ 323 76
= 322 324
all 325
all 326
all 327
* 316 240
* 218 316
+ 330 1
= 329 331
* 316 250
* 218 331
+ 334 1
= 333 335
* 316 272
* 218 335
+ 338 1
= 337 339
* 316 316
* 218 339
+ 342 1
= 341 343
* 343 240
* 218 343
+ 346 1
= 345 347
* 343 250
* 218 347
+ 350 1
= 349 351
* 343 272
* 218 351
+ 354 1
= 353 355
* 343 316
* 218 355
+ 358 1
= 357 359
* 343 331
* 218 359
+ 362 1
= 361 363
* 343 335
* 218 363
+ 366 1
= 365 367
* 343 339
* 218 367
+ 370 1
= 369 371
* 343 343
* 218 371
+ 374 1
= 373 375
+ 316 57
+ 315 57
= 377 378
s 318
= 380 378
+ 378 57
* 218 277
+ 383 1
= 382 384
s 380
= 386 384
+ 384 57
+ 383 57
= 388 389
s 386
= 391 389
+ 389 57
* 218 283
+ 394 1
= 393 395
s 391
= 397 395
+ 395 57
+ 394 57
= 399 400
s 397
= 402 400
+ 400 57
* 218 288
+ 405 1
= 404 406
s 402
= 408 406
+ 406 57
+ 405 57
= 410 411
s 408
= 413 411
+ 411 57
* 218 294
+ 416 1
= 415 417
s 413
= 419 417
+ 417 57
+ 416 57
= 421 422
s 419
= 424 422
+ 422 57
* 218 299
+ 427 1
= 426 428
s 424
= 430 428
+ 428 57
+ 427 57
= 432 433
s 430
= 435 433
+ 433 57
* 218 305
+ 438 1
= 437 439
s 435
= 441 439
+ 439 57
+ 438 57
= 443 444
s 441
= 446 444
+ 444 57
* 218 310
+ 449 1
= 448 450
s 446
= 452 450
+ 450 57
+ 449 57
= 454 455
s 452
= 457 455
+ 455 57
= 459 331
s 457
= 461 331
+ 331 57
+ 330 57
= 463 464
s 461
= 466 464
+ 464 57
* 218 378
+ 469 1
= 468 470
s 466
= 472 470
+ 470 57
+ 469 57
= 474 475
s 472
= 477 475
+ 475 57
* 218 384
+ 480 1
= 479 481
s 477
= 483 481
+ 481 57
+ 480 57
= 485 486
s 483
= 488 486
+ 486 57
* 218 389
+ 491 1
= 490 492
s 488
= 494 492
+ 492 57
+ 491 57
= 496 497
s 494
= 499 497
+ 497 57
* 218 395
+ 502 1
= 501 503
s 499
= 505 503
+ 503 57
+ 502 57
= 507 508
s 505
= 510 508
+ 508 57
* 218 400
+ 513 1
= 512 514
s 510
= 516 514
+ 514 57
+ 513 57
= 518 519
s 516
= 521 519
+ 519 57
* 218 406
+ 524 1
= 523 525
s 521
= 527 525
+ 525 57
+ 524 57
= 529 530
s 527
= 532 530
+ 530 57
* 218 411
+ 535 1
= 534 536
s 532
= 538 536
+ 536 57
+ 535 57
= 540 541
s 538
= 543 541
+ 541 57
* 218 417
+ 546 1
= 545 547
s 543
= 549 547
+ 547 57
+ 546 57
= 551 552
s 549
= 554 552
+ 552 57
* 218 422
+ 557 1
= 556 558
s 554
= 560 558
+ 558 57
+ 557 57
= 562 563
s 560
= 565 563
+ 563 57
* 218 428
+ 568 1
= 567 569
s 565
= 571 569
+ 569 57
+ 568 57
= 573 574
s 571
= 576 574
+ 574 57
* 218 433
+ 579 1
= 578 580
s 576
= 582 580
+ 580 57
+ 579 57
= 584 585
s 582
= 587 585
+ 585 57
* 218 439
+ 590 1
= 589 591
s 587
= 593 591
+ 591 57
+ 590 57
= 595 596
s 593
= 598 596
+ 596 57
* 218 444
+ 601 1
= 600 602
s 598
= 604 602
+ 602 57
+ 601 57
= 606 607
s 604
= 609 607
+ 607 57
* 218 450
+ 612 1
= 611 613
s 609
= 615 613
+ 613 57
+ 612 57
= 617 618
s 615
= 620 618
+ 618 57
* 218 455
+ 623 1
= 622 624
s 620
= 626 624
+ 624 57
+ 623 57
= 628 629
s 626
= 631 629
+ 629 57
= 633 335
s 631
= 635 335
+ 335 57
+ 334 57
= 637 638
s 635
= 640 638
+ 638 57
* 218 464
+ 643 1
= 642 644
s 640
= 646 644
+ 644 57
+ 643 57
= 648 649
s 646
= 651 649
+ 649 57
* 218 470
+ 654 1
= 653 655
s 651
= 657 655
+ 655 57
+ 654 57
= 659 660
s 657
= 662 660
+ 660 57
* 218 475
+ 665 1
= 664 666
s 662
= 668 666
+ 666 57
+ 665 57
= 670 671
s 668
= 673 671
+ 671 57
* 218 481
+ 676 1
= 675 677
s 673
= 679 677
+ 677 57
+ 676 57
= 681 682
s 679
= 684 682
+ 682 57
* 218 486
+ 687 1
= 686 688
s 684
= 690 688
+ 688 57
+ 687 57
= 692 693
s 690
= 695 693
+ 693 57
* 218 492
+ 698 1
= 697 699
s 695
= 701 699
+ 699 57
+ 698 57
= 703 704
s 701
= 706 704
+ 704 57
* 218 497
+ 709 1
= 708 710
s 706
= 712 710
+ 710 57
+ 709 57
= 714 715
s 712
= 717 715
+ 715 57
* 218 503
+ 720 1
= 719 721
s 717
= 723 721
+ 721 57
+ 720 57
= 725 726
s 723
= 728 726
+ 726 57
* 218 508
+ 731 1
= 730 732
s 728
= 734 732
+ 732 57
+ 731 57
= 736 737
s 734
= 739 737
+ 737 57
* 218 514
+ 742 1
= 741 743
s 739
= 745 743
+ 743 57
+ 742 57
= 747 748
s 745
= 750 748
+ 748 57
* 218 519
+ 753 1
= 752 754
s 750
= 756 754
+ 754 57
+ 753 57
= 758 759
s 756
= 761 759
+ 759 57
* 218 525
+ 764 1
= 763 765
s 761
= 767 765
+ 765 57
+ 764 57
= 769 770
s 767
= 772 770
+ 770 57
* 218 530
+ 775 1
= 774 776
s 772
= 778 776
+ 776 57
+ 775 57
= 780 781
s 778
= 783 781
+ 781 57
* 218 536
+ 786 1
= 785 787
s 783
= 789 787
+ 787 57
+ 786 57
= 791 792
s 789
= 794 792
+ 792 57
* 218 541
+ 797 1
= 796 798
s 794
= 800 798
+ 798 57
+ 797 57
= 802 803
s 800
= 805 803
+ 803 57
* 218 547
+ 808 1
= 807 809
s 805
= 811 809
+ 809 57
+ 808 57
= 813 814
s 811
= 816 814
+ 814 57
* 218 552
+ 819 1
= 818 820
s 816
= 822 820
+ 820 57
+ 819 57
= 824 825
s 822
= 827 825
+ 825 57
* 218 558
+ 830 1
= 829 831
s 827
= 833 831
+ 831 57
+ 830 57
= 835 836
s 833
= 838 836
+ 836 57
* 218 563
+ 841 1
= 840 842
s 838
= 844 842
+ 842 57
+ 841 57
= 846 847
s 844
= 849 847
+ 847 57
* 218 569
+ 852 1
= 851 853
s 849
= 855 853
+ 853 57
+ 852 57
= 857 858
s 855
= 860 858
+ 858 57
* 218 574
+ 863 1
= 862 864
s 860
= 866 864
+ 864 57
+ 863 57
= 868 869
s 866
= 871 869
+ 869 57
* 218 580
+ 874 1
= 873 875
s 871
= 877 875
+ 875 57
+ 874 57
= 879 880
s 877
= 882 880
+ 880 57
* 218 585
+ 885 1
= 884 886
s 882
= 888 886
+ 886 57
+ 885 57
= 890 891
s 888
= 893 891
+ 891 57
* 218 591
+ 896 1
= 895 897
s 893
= 899 897
+ 897 57
+ 896 57
= 901 902
s 899
= 904 902
+ 902 57
* 218 596
+ 907 1
= 906 908
s 904
= 910 908
+ 908 57
+ 907 57
= 912 913
s 910
= 915 913
+ 913 57
* 218 602
+ 918 1
= 917 919
s 915
= 921 919
+ 919 57
+ 918 57
= 923 924
s 921
= 926 924
+ 924 57
* 218 607
+ 929 1
= 928 930
s 926
= 932 930
+ 930 57
+ 929 57
= 934 935
s 932
= 937 935
+ 935 57
* 218 613
+ 940 1
= 939 941
s 937
= 943 941
+ 941 57
+ 940 57
= 945 946
s 943
= 948 946
+ 946 57
* 218 618
+ 951 1
= 950 952
s 948
= 954 952
+ 952 57
+ 951 57
= 956 957
s 954
= 959 957
+ 957 57
* 218 624
+ 962 1
= 961 963
s 959
= 965 963
+ 963 57
+ 962 57
= 967 968
s 965
= 970 968
+ 968 57
* 218 629
+ 973 1
= 972 974
s 970
= 976 974
+ 974 57
+ 973 57
= 978 979
s 976
= 981 979
+ 979 57
= 983 339
s 981
= 985 339
* 339 240
= 987 343
* 339 250
= 989 347
* 339 272
= 991 351
* 339 316
= 993 355
* 339 331
= 995 359
* 339 335
= 997 363
* 250 240
= 999 272
* 250 250
= 1001 316
* 250 272
= 1003 331
* 250 316
= 1005 335
* 250 331
= 1007 339
* 250 335
= 1009 343
* 250 339
= 1011 347
* 250 343
= 1013 351
* 250 347
= 1015 355
* 250 351
= 1017 359
* 250 355
= 1019 363
* 250 359
= 1021 367
* 250 363
= 1023 371
* 240 240
= 1025 250
* 240 250
= 1027 272
* 240 272
= 1029 316
* 240 316
= 1031 331
* 240 331
= 1033 335
* 240 335
= 1035 339
* 240 339
= 1037 343
* 240 343
= 1039 347
* 240 347
= 1041 351
* 240 351
= 1043 355
* 240 355
= 1045 359
* 240 359
= 1047 363
* 240 363
= 1049 367
* 240 367
= 1051 371
* 240 371
= 1053 375
s 128
+ 1055 0
= 1056 113
imp 1057 95
all 1058
imp 1059 95
+ 57 0
= 1061 20
imp 1062 95
all 1063
imp 1064 95
s 147
+ 1066 0
= 1067 149
imp 1068 95
all 1069
imp 1070 95
imp 109 1071
imp 1065 1072
imp 1060 1073
all 1074
all 1075
all 1076
all 1077
* 318 318
* 1079 20
+ 1080 0
= 1081 8
imp 1082 95
all 1083
imp 1084 95
imp 1085 95
* 1079 113
+ 1087 0
= 1088 8
imp 1089 95
all 1090
imp 1091 95
imp 1092 95
= 10 1087
imp 1094 95
all 1095
imp 1096 95
imp 1093 1097
* 1079 8
hyp
spec 206 1099 1100
spec 1098 0 1101
s 219
+ 1103 0
= 1104 219
imp 1105 95
all 1106
imp 1107 95
spec 173 221 1100
* 1080 1080
+ 1110 0
= 1111 219
imp 1112 95
all 1113
imp 1114 95
= 1104 1110
imp 1116 95
all 1117
imp 1118 95
* 218 128
s 1120
+ 1121 0
* 1087 1087
= 1122 1123
imp 1124 95
all 1125
imp 1126 95
+ 1123 0
= 1128 8
imp 1129 95
all 1130
imp 1131 95
= 1122 8
imp 1133 95
all 1134
imp 1135 95
imp 1132 1136
imp 1127 1137
v n5
* 218 1139
s 1140
+ 1141 0
= 1142 20
imp 1143 95
all 1144
imp 1145 95
= 1142 8
imp 1147 95
all 1148
imp 1149 95
imp 109 1150
imp 1146 1151
all 1152
* 1099 1099
s 221
spec 126 1155 1100
spec 1153 1154 1156
spec 1138 221 1157
* 1079 1079
* 1159 209
= 0 1110
* 1079 0
* 1162 1162
* 1159 210
= 1163 1164
spec 213 1079 1100
spec 1165 8 1166
refl 1154
law 1168
subst 1161 1154 1160 1167 1169
* 113 113
* 8 1171
= 1122 1172
imp 1173 95
all 1174
imp 1175 95
* 985 635
* 252 1177
* 218 1178
= 0 1159
= 1159 0
= 0 1179
= 1179 0
* 240 1178
* 240 0
= 1184 1185
= 1178 0
* 250 1177
* 250 0
= 1188 1189
= 1177 0
* 339 635
* 339 0
= 1192 1193
refl 1192
law 1195
subst 1194 635 335 1100 1196
* 0 635
= 1177 1198
refl 1177
law 1200
subst 1199 985 339 1100 1201
subst 1191 1192 997 1197 1202
subst 1191 997 363 1100 1203
refl 1188
law 1205
subst 1190 1177 363 1204 1206
* 0 1177
= 1178 1208
refl 1178
law 1210
subst 1209 252 250 1100 1211
subst 1187 1188 1023 1207 1212
subst 1187 1023 371 1100 1213
refl 1184
law 1215
subst 1186 1178 371 1214 1216
* 0 1178
= 1179 1218
refl 1179
law 1220
subst 1219 218 240 1100 1221
subst 1183 1184 1053 1217 1222
subst 1183 1053 375 1100 1223
subst 1182 1179 375 1224 1221
* 343 1079
* 343 0
= 1226 1227
= 1079 0
* 316 318
* 316 0
= 1230 1231
refl 1230
law 1233
subst 1232 318 316 1100 1234
* 0 318
= 1079 1236
refl 1079
law 1238
subst 1237 318 316 1100 1239
subst 1229 1230 341 1235 1240
subst 1229 341 343 1100 1241
refl 1226
law 1243
subst 1228 1079 343 1242 1244
* 0 1079
= 1159 1246
refl 1159
law 1248
subst 1247 1079 343 1242 1249
subst 1181 1226 373 1245 1250
subst 1181 373 375 1100 1251
subst 1181 375 1179 1225 1252
subst 1180 1159 1179 1253 1249
* 1178 209
* 218 1255
* 1179 209
* 20 20
* 1179 1258
= 0 1259
* 1179 0
* 1178 0
* 218 1262
= 1261 1263
* 320 0
* 218 65
= 1265 1266
all 1267
spec 92 218 1100
spec 1268 1178 1269
spec 1264 209 1270
refl 1257
law 1272
subst 1260 1257 1256 1271 1273
* 113 218
s 1275
+ 1276 0
* 1178 1258
* 218 1278
= 1277 1279
imp 1280 95
all 1281
imp 1282 95
= 1104 1276
imp 1284 95
all 1285
imp 1286 95
* 128 218
s 1288
= 1122 1289
imp 1290 95
all 1291
imp 1292 95
+ 1289 0
= 1294 8
imp 1295 95
all 1296
imp 1297 95
imp 1298 1136
imp 1293 1299
* 20 218
s 1301
spec 1153 1302 1156
spec 1300 1256 1303
= 1155 1302
= 1103 0
imp 1306 1136
spec 111 1155 1100
spec 1307 1302 1308
= 1103 177
* 0 218
= 232 1311
spec 72 218 1100
spec 1312 20 1313
refl 1155
law 1315
subst 1310 221 1301 1314 1316
mp 1305 1309 1317
mp 1287 1304 1318
* 1278 218
+ 1320 0
= 1321 1279
imp 1322 95
all 1323
imp 1324 95
= 1277 1320
imp 1326 95
all 1327
imp 1328 95
* 1178 1171
* 1330 218
= 1294 1331
imp 1332 95
all 1333
imp 1334 95
+ 1331 0
= 1336 8
imp 1337 95
all 1338
imp 1339 95
imp 1340 1298
imp 1335 1341
* 1139 218
s 1343
+ 1344 0
= 1345 20
imp 1346 95
all 1347
imp 1348 95
= 1345 8
imp 1350 95
all 1351
imp 1352 95
imp 109 1353
imp 1349 1354
all 1355
* 1255 218
spec 126 1302 1100
spec 1356 1357 1358
spec 1342 1256 1359
+ 218 0
= 1361 218
imp 1362 95
all 1363
imp 1364 95
= 1061 218
imp 1366 95
all 1367
imp 1368 95
s 113
+ 1370 0
= 1371 1278
imp 1372 95
all 1373
imp 1374 95
= 1056 1330
imp 1376 95
all 1377
imp 1378 95
= 1361 8
imp 1380 95
all 1381
imp 1382 95
* 1330 8
= 1294 1384
imp 1385 95
all 1386
imp 1387 95
imp 1383 1388
imp 1369 1389
imp 1379 1390
s 1139
+ 1392 0
* 128 128
* 1178 1394
= 1393 1395
imp 1396 95
all 1397
imp 1398 95
* 1139 20
s 1400
+ 1401 0
* 1395 8
= 1402 1403
imp 1404 95
all 1405
imp 1406 95
imp 109 1407
imp 1065 1408
imp 1399 1409
all 1410
v n6
s 1412
+ 1413 0
= 1414 113
imp 1415 95
all 1416
imp 1417 95
* 1412 20
s 1419
+ 1420 0
= 1421 149
imp 1422 95
all 1423
imp 1424 95
imp 109 1425
imp 1065 1426
imp 1418 1427
all 1428
all 1429
spec 1077 20 1100
spec 1430 1255 1431
spec 1411 218 1432
spec 1391 218 1433
mp 1375 1434 1100
= 238 218
spec 1367 57 1100
= 0 218
= 0 238
= 238 0
+ 57 1
s 1441
= 1442 177
add0 57
law 1444
refl 1442
law 1446
subst 1443 1441 57 1445 1447
addS 57 1
law 1449
subst 1440 1442 218 1448 1450
refl 238
law 1452
subst 1439 238 218 1451 1453
refl 218
law 1455
subst 1438 218 238 1454 1456
mp 1436 1437 1457
intro 1458
mp 1369 1435 1459
spec 98 218 1100
mp 1365 1460 1461
mp 1329 1360 1462
= 1357 1256
= 1320 0
imp 1465 1340
spec 111 1357 1100
spec 1466 1256 1467
* 1278 0
* 0 1278
= 1469 1470
spec 72 1255 1100
spec 1471 218 1472
mp 1464 1468 1473
mp 1325 1463 1474
mp 1283 1319 1475
subst 1136 1256 1257 1274 1476
subst 1176 1179 1159 1254 1477
subst 1136 1160 1154 1170 1478
mp 1119 1158 1479
+ 209 0
= 1481 219
imp 1482 95
all 1483
imp 1484 95
= 1111 209
imp 1486 95
all 1487
imp 1488 95
= 1128 1258
imp 1490 95
all 1491
imp 1492 95
+ 1258 0
= 1494 8
imp 1495 95
all 1496
imp 1497 95
imp 1498 1132
imp 1493 1499
* 1079 128
* 1501 1501
+ 1502 0
= 1503 20
imp 1504 95
all 1505
imp 1506 95
= 1503 8
imp 1508 95
all 1509
imp 1510 95
imp 109 1511
imp 1507 1512
all 1513
spec 126 1154 1100
spec 1514 210 1515
spec 1500 221 1516
= 1088 20
imp 1518 95
all 1519
imp 1520 95
= 1128 75
imp 1522 95
all 1523
imp 1524 95
imp 1092 1525
imp 1521 1526
+ 1501 0
= 1528 113
imp 1529 95
all 1530
imp 1531 95
* 1501 20
+ 1533 0
= 1534 149
imp 1535 95
all 1536
imp 1537 95
imp 109 1538
imp 1532 1539
all 1540
* 1079 1139
+ 1542 0
= 1543 113
imp 1544 95
all 1545
imp 1546 95
* 1542 20
+ 1548 0
= 1549 149
imp 1550 95
all 1551
imp 1552 95
imp 109 1553
imp 1547 1554
all 1555
all 1556
spec 158 1099 1100
spec 1557 0 1558
spec 1541 1099 1559
spec 1527 0 1560
mp 1085 1561 1100
mp 1085 1562 1100
mp 1489 1517 1563
* 9 9
= 1104 1565
imp 1566 95
all 1567
imp 1568 95
imp 1569 95
imp 1485 1570
mp 1485 1100 1100
intro 1572
intro 1573
mp 1571 1100 1574
intro 1575
dne 1576
mp 1485 1564 1577
mp 1115 1480 1578
mp 1108 1109 1579
intro 1580
mp 1086 1102 1581
intro 1582
intro 1583
gen 1584
gen 1585
gen 1586
intro 1587
* 1055 20
+ 1589 0
= 1590 149
imp 1591 95
all 1592
imp 1593 95
= 1067 1589
imp 1595 95
all 1596
imp 1597 95
* 1139 113
s 1599
+ 1600 0
* 1392 113
= 1601 1602
imp 1603 95
all 1604
imp 1605 95
+ 1602 0
= 1607 8
imp 1608 95
all 1609
imp 1610 95
= 1601 8
imp 1612 95
all 1613
imp 1614 95
imp 1611 1615
imp 1606 1616
* 1412 128
s 1618
+ 1619 0
= 1620 20
imp 1621 95
all 1622
imp 1623 95
= 1620 8
imp 1625 95
all 1626
imp 1627 95
imp 109 1628
imp 1624 1629
all 1630
* 1370 8
s 149
spec 126 1633 1100
spec 1631 1632 1634
spec 1617 76 1635
+ 147 57
+ 1637 0
= 1638 1589
imp 1639 95
all 1640
imp 1641 95
= 1067 1637
imp 1643 95
all 1644
imp 1645 95
+ 1599 57
= 1601 1647
imp 1648 95
all 1649
imp 1650 95
+ 1647 0
= 1652 8
imp 1653 95
all 1654
imp 1655 95
imp 1656 1615
imp 1651 1657
+ 149 57
spec 1631 1659 1634
spec 1658 1632 1660
= 1633 1659
= 1066 0
imp 1663 1615
spec 111 1633 1100
spec 1664 1659 1665
* 8 113
+ 57 1667
= 0 1637
= 1637 0
+ 1667 57
* 20 128
+ 1672 0
+ 0 1672
= 1673 1674
spec 18 1667 1100
spec 1675 57 1676
= 1637 215
* 128 0
* 0 128
= 1679 1680
spec 72 113 1100
spec 1681 8 1682
refl 1659
law 1684
subst 1678 149 1667 1683 1685
subst 1670 1671 1668 1677 1686
subst 1669 1659 1668 1687 1685
s 1667
+ 1672 57
= 0 1690
= 1690 0
+ 1667 1
s 1693
+ 1672 1
s 1695
= 1696 177
add0 1667
law 1698
refl 1694
law 1700
subst 1697 1693 1667 1699 1701
addS 1667 1
law 1703
subst 1692 1694 1689 1702 1704
refl 1671
law 1706
subst 1691 1671 1689 1705 1707
= 1066 177
refl 1633
law 1710
subst 1709 149 1667 1683 1711
subst 1663 1689 1671 1708 1712
subst 1663 1671 1668 1677 1713
subst 1663 1668 1659 1688 1714
mp 1662 1666 1715
mp 1646 1661 1716
+ 147 20
+ 1718 0
= 1719 1589
imp 1720 95
all 1721
imp 1722 95
= 1638 1718
imp 1724 95
all 1725
imp 1726 95
+ 1599 113
= 1652 1728
imp 1729 95
all 1730
imp 1731 95
+ 1728 0
= 1733 8
imp 1734 95
all 1735
imp 1736 95
imp 1737 1656
imp 1732 1738
+ 1618 57
+ 1740 0
= 1741 20
imp 1742 95
all 1743
imp 1744 95
= 1741 8
imp 1746 95
all 1747
imp 1748 95
imp 109 1749
imp 1745 1750
all 1751
+ 149 8
spec 126 1659 1100
spec 1752 1753 1754
spec 1739 1632 1755
= 148 147
imp 1757 95
all 1758
imp 1759 95
+ 1599 0
= 1761 1599
imp 1762 95
all 1763
imp 1764 95
= 1061 8
imp 1766 95
all 1767
imp 1768 95
+ 1599 8
= 1652 1770
imp 1771 95
all 1772
imp 1773 95
imp 1769 1774
imp 1765 1775
+ 1618 0
= 1777 1618
imp 1778 95
all 1779
imp 1780 95
+ 1618 20
+ 1782 0
+ 1618 8
= 1783 1784
imp 1785 95
all 1786
imp 1787 95
imp 109 1788
imp 1781 1789
all 1790
v n7
* 1792 1139
+ 1793 0
= 1794 113
imp 1795 95
all 1796
imp 1797 95
+ 1793 20
+ 1799 0
= 1800 136
imp 1801 95
all 1802
imp 1803 95
imp 109 1804
imp 1798 1805
all 1806
all 1807
spec 145 149 1100
spec 1808 149 1809
spec 1791 57 1810
spec 1776 8 1811
spec 98 149 1100
mp 1760 1812 1813
mp 1065 1814 1100
mp 1727 1756 1815
= 1753 1632
= 1718 0
imp 1818 1737
spec 111 1753 1100
spec 1819 1632 1820
+ 8 1667
= 0 1589
= 1589 0
+ 57 113
* 1825 8
+ 57 128
* 1827 20
= 1828 0
* 57 8
+ 1830 149
* 57 20
+ 1832 147
= 1833 0
+ 8 149
+ 20 147
= 1836 28
refl 1835
law 1838
subst 1837 149 1667 1683 1839
+ 0 147
= 1833 1841
spec 62 8 1100
refl 1831
law 1844
subst 1842 1830 8 1843 1845
subst 1834 1835 1822 1840 1846
* 1827 0
+ 61 1679
= 1848 1849
+ 57 8
* 1851 0
+ 61 65
= 1852 1853
all 1854
spec 86 57 1100
spec 1855 113 1856
spec 1850 8 1857
subst 1829 1831 1822 1847 1858
* 0 20
= 1589 1860
= 1055 0
+ 113 57
+ 0 128
= 129 1864
spec 18 113 1100
spec 1865 57 1866
+ 128 57
= 0 1868
= 1868 0
+ 113 1
s 1871
+ 128 1
s 1873
= 1874 177
add0 113
law 1876
refl 1872
law 1878
subst 1875 1871 113 1877 1879
addS 113 1
law 1881
subst 1870 1872 1370 1880 1882
refl 1863
law 1884
subst 1869 1863 1370 1883 1885
subst 1862 1863 1825 1867 1886
refl 1632
law 1888
subst 1861 1370 1825 1887 1889
subst 1824 1826 1822 1859 1890
subst 1823 1632 1822 1891 1889
+ 1667 8
spec 1675 8 1676
= 1718 45
refl 1753
law 1896
subst 1895 149 1667 1683 1897
subst 1818 1893 1822 1894 1898
subst 1818 1822 1632 1892 1899
mp 1817 1821 1900
mp 1723 1816 1901
mp 1642 1717 1902
mp 1598 1636 1903
= 1393 128
imp 1905 95
all 1906
imp 1907 95
* 128 8
= 1607 1909
imp 1910 95
all 1911
imp 1912 95
imp 122 1913
imp 1908 1914
= 1414 1139
imp 1916 95
all 1917
imp 1918 95
* 1413 20
+ 1920 0
* 1139 8
= 1921 1922
imp 1923 95
all 1924
imp 1925 95
imp 109 1926
imp 1919 1927
all 1928
s 1792
+ 1930 0
= 1931 113
imp 1932 95
all 1933
imp 1934 95
* 1930 20
+ 1936 0
= 1937 149
imp 1938 95
all 1939
imp 1940 95
imp 109 1941
imp 1935 1942
all 1943
all 1944
spec 158 1370 1100
spec 1945 20 1946
spec 1929 8 1947
spec 1915 0 1948
mp 1060 1949 1100
mp 109 1950 1100
mp 1594 1904 1951
intro 1952
intro 1953
intro 1954
gen 1955
gen 1956
gen 1957
gen 1958
mp 1078 1588 1959
intro 1960
= 1053 0
* 218 1051
* 240 1
+ 1963 1964
= 1965 0
= 375 0
+ 375 1
spec 3 375 1100
+ 375 0
= 1968 1970
refl 1
law 1972
refl 1968
law 1974
subst 1971 1 1 1973 1975
= 375 2
= 0 375
spec 3 374 1100
refl 375
law 1980
subst 1978 375 374 1979 1981
subst 1977 374 375 1982 1981
subst 1967 1968 1968 1976 1983
subst 1967 1968 375 1969 1984
+ 374 1964
+ 374 0
= 1986 1987
spec 52 240 1100
refl 1986
law 1990
subst 1988 1964 1 1989 1991
+ 0 1964
= 1965 1993
= 1963 232
refl 1963
law 1996
subst 1995 1051 371 1100 1997
refl 1965
law 1999
subst 1994 1963 374 1998 2000
subst 1966 1986 375 1992 2001
subst 1966 375 375 1985 2002
+ 370 0
* 240 2004
+ 1963 1185
= 2005 2006
* 240 321
* 240 8
* 218 2009
+ 2010 1185
= 2008 2011
all 2012
spec 327 240 1100
spec 2013 367 2014
spec 2007 1 2015
subst 1962 1965 375 2003 2016
= 1053 1185
refl 371
law 2019
refl 1053
law 2021
subst 2018 371 371 2020 2022
subst 1962 1053 375 2017 2023
mp 1054 1961 2024
intro 2025
= 1051 0
* 218 1049
+ 2028 1964
= 2029 0
= 371 0
+ 371 1
spec 3 371 1100
+ 371 0
= 2032 2034
refl 2032
law 2036
subst 2035 1 1 1973 2037
= 371 2
= 0 371
spec 3 370 1100
subst 2040 371 370 2041 2020
subst 2039 370 371 2042 2020
subst 2031 2032 2032 2038 2043
subst 2031 2032 371 2033 2044
+ 370 1964
= 2046 2004
refl 2046
law 2048
subst 2047 1964 1 1989 2049
= 2029 1993
= 2028 232
refl 2028
law 2053
subst 2052 1049 367 1100 2054
refl 2029
law 2056
subst 2051 2028 370 2055 2057
subst 2030 2046 371 2050 2058
subst 2030 371 371 2045 2059
+ 366 0
* 240 2061
+ 2028 1185
= 2062 2063
spec 2013 363 2014
spec 2064 1 2065
subst 2027 2029 371 2060 2066
= 1051 1185
refl 367
law 2069
refl 1051
law 2071
subst 2068 367 367 2070 2072
subst 2027 1051 371 2067 2073
mp 1052 2026 2074
intro 2075
= 1049 0
* 218 1047
+ 2078 1964
= 2079 0
= 367 0
+ 367 1
spec 3 367 1100
+ 367 0
= 2082 2084
refl 2082
law 2086
subst 2085 1 1 1973 2087
= 367 2
= 0 367
spec 3 366 1100
subst 2090 367 366 2091 2070
subst 2089 366 367 2092 2070
subst 2081 2082 2082 2088 2093
subst 2081 2082 367 2083 2094
+ 366 1964
= 2096 2061
refl 2096
law 2098
subst 2097 1964 1 1989 2099
= 2079 1993
= 2078 232
refl 2078
law 2103
subst 2102 1047 363 1100 2104
refl 2079
law 2106
subst 2101 2078 366 2105 2107
subst 2080 2096 367 2100 2108
subst 2080 367 367 2095 2109
+ 362 0
* 240 2111
+ 2078 1185
= 2112 2113
spec 2013 359 2014
spec 2114 1 2115
subst 2077 2079 367 2110 2116
= 1049 1185
refl 363
law 2119
refl 1049
law 2121
subst 2118 363 363 2120 2122
subst 2077 1049 367 2117 2123
mp 1050 2076 2124
intro 2125
= 1047 0
* 218 1045
+ 2128 1964
= 2129 0
= 363 0
+ 363 1
spec 3 363 1100
+ 363 0
= 2132 2134
refl 2132
law 2136
subst 2135 1 1 1973 2137
= 363 2
= 0 363
spec 3 362 1100
subst 2140 363 362 2141 2120
subst 2139 362 363 2142 2120
subst 2131 2132 2132 2138 2143
subst 2131 2132 363 2133 2144
+ 362 1964
= 2146 2111
refl 2146
law 2148
subst 2147 1964 1 1989 2149
= 2129 1993
= 2128 232
refl 2128
law 2153
subst 2152 1045 359 1100 2154
refl 2129
law 2156
subst 2151 2128 362 2155 2157
subst 2130 2146 363 2150 2158
subst 2130 363 363 2145 2159
+ 358 0
* 240 2161
+ 2128 1185
= 2162 2163
spec 2013 355 2014
spec 2164 1 2165
subst 2127 2129 363 2160 2166
= 1047 1185
refl 359
law 2169
refl 1047
law 2171
subst 2168 359 359 2170 2172
subst 2127 1047 363 2167 2173
mp 1048 2126 2174
intro 2175
= 1045 0
* 218 1043
+ 2178 1964
= 2179 0
= 359 0
+ 359 1
spec 3 359 1100
+ 359 0
= 2182 2184
refl 2182
law 2186
subst 2185 1 1 1973 2187
= 359 2
= 0 359
spec 3 358 1100
subst 2190 359 358 2191 2170
subst 2189 358 359 2192 2170
subst 2181 2182 2182 2188 2193
subst 2181 2182 359 2183 2194
+ 358 1964
= 2196 2161
refl 2196
law 2198
subst 2197 1964 1 1989 2199
= 2179 1993
= 2178 232
refl 2178
law 2203
subst 2202 1043 355 1100 2204
refl 2179
law 2206
subst 2201 2178 358 2205 2207
subst 2180 2196 359 2200 2208
subst 2180 359 359 2195 2209
+ 354 0
* 240 2211
+ 2178 1185
= 2212 2213
spec 2013 351 2014
spec 2214 1 2215
subst 2177 2179 359 2210 2216
= 1045 1185
refl 355
law 2219
refl 1045
law 2221
subst 2218 355 355 2220 2222
subst 2177 1045 359 2217 2223
mp 1046 2176 2224
intro 2225
= 1043 0
* 218 1041
+ 2228 1964
= 2229 0
= 355 0
+ 355 1
spec 3 355 1100
+ 355 0
= 2232 2234
refl 2232
law 2236
subst 2235 1 1 1973 2237
= 355 2
= 0 355
spec 3 354 1100
subst 2240 355 354 2241 2220
subst 2239 354 355 2242 2220
subst 2231 2232 2232 2238 2243
subst 2231 2232 355 2233 2244
+ 354 1964
= 2246 2211
refl 2246
law 2248
subst 2247 1964 1 1989 2249
= 2229 1993
= 2228 232
refl 2228
law 2253
subst 2252 1041 351 1100 2254
refl 2229
law 2256
subst 2251 2228 354 2255 2257
subst 2230 2246 355 2250 2258
subst 2230 355 355 2245 2259
+ 350 0
* 240 2261
+ 2228 1185
= 2262 2263
spec 2013 347 2014
spec 2264 1 2265
subst 2227 2229 355 2260 2266
= 1043 1185
refl 351
law 2269
refl 1043
law 2271
subst 2268 351 351 2270 2272
subst 2227 1043 355 2267 2273
mp 1044 2226 2274
intro 2275
= 1041 0
* 218 1039
+ 2278 1964
= 2279 0
= 351 0
+ 351 1
spec 3 351 1100
+ 351 0
= 2282 2284
refl 2282
law 2286
subst 2285 1 1 1973 2287
= 351 2
= 0 351
spec 3 350 1100
subst 2290 351 350 2291 2270
subst 2289 350 351 2292 2270
subst 2281 2282 2282 2288 2293
subst 2281 2282 351 2283 2294
+ 350 1964
= 2296 2261
refl 2296
law 2298
subst 2297 1964 1 1989 2299
= 2279 1993
= 2278 232
refl 2278
law 2303
subst 2302 1039 347 1100 2304
refl 2279
law 2306
subst 2301 2278 350 2305 2307
subst 2280 2296 351 2300 2308
subst 2280 351 351 2295 2309
+ 346 0
* 240 2311
+ 2278 1185
= 2312 2313
spec 2013 343 2014
spec 2314 1 2315
subst 2277 2279 351 2310 2316
= 1041 1185
refl 347
law 2319
refl 1041
law 2321
subst 2318 347 347 2320 2322
subst 2277 1041 351 2317 2323
mp 1042 2276 2324
intro 2325
= 1039 0
* 218 1037
+ 2328 1964
= 2329 0
= 347 0
+ 347 1
spec 3 347 1100
+ 347 0
= 2332 2334
refl 2332
law 2336
subst 2335 1 1 1973 2337
= 347 2
= 0 347
spec 3 346 1100
subst 2340 347 346 2341 2320
subst 2339 346 347 2342 2320
subst 2331 2332 2332 2338 2343
subst 2331 2332 347 2333 2344
+ 346 1964
= 2346 2311
refl 2346
law 2348
subst 2347 1964 1 1989 2349
= 2329 1993
= 2328 232
refl 2328
law 2353
subst 2352 1037 343 1100 2354
refl 2329
law 2356
subst 2351 2328 346 2355 2357
subst 2330 2346 347 2350 2358
subst 2330 347 347 2345 2359
+ 342 0
* 240 2361
+ 2328 1185
= 2362 2363
spec 2013 339 2014
spec 2364 1 2365
subst 2327 2329 347 2360 2366
= 1039 1185
refl 343
law 2369
refl 1039
law 2371
subst 2368 343 343 2370 2372
subst 2327 1039 347 2367 2373
mp 1040 2326 2374
intro 2375
= 1037 0
* 218 1035
+ 2378 1964
= 2379 0
= 343 0
+ 343 1
spec 3 343 1100
+ 343 0
= 2382 2384
refl 2382
law 2386
subst 2385 1 1 1973 2387
= 343 2
= 0 343
spec 3 342 1100
subst 2390 343 342 2391 2370
subst 2389 342 343 2392 2370
subst 2381 2382 2382 2388 2393
subst 2381 2382 343 2383 2394
+ 342 1964
= 2396 2361
refl 2396
law 2398
subst 2397 1964 1 1989 2399
= 2379 1993
= 2378 232
refl 2378
law 2403
subst 2402 1035 339 1100 2404
refl 2379
law 2406
subst 2401 2378 342 2405 2407
subst 2380 2396 343 2400 2408
subst 2380 343 343 2395 2409
+ 338 0
* 240 2411
+ 2378 1185
= 2412 2413
spec 2013 335 2014
spec 2414 1 2415
subst 2377 2379 343 2410 2416
= 1037 1185
refl 339
law 2419
refl 1037
law 2421
subst 2418 339 339 2420 2422
subst 2377 1037 343 2417 2423
mp 1038 2376 2424
intro 2425
= 1035 0
* 218 1033
+ 2428 1964
= 2429 0
= 339 0
+ 339 1
spec 3 339 1100
+ 339 0
= 2432 2434
refl 2432
law 2436
subst 2435 1 1 1973 2437
= 339 2
= 0 339
spec 3 338 1100
subst 2440 339 338 2441 2420
subst 2439 338 339 2442 2420
subst 2431 2432 2432 2438 2443
subst 2431 2432 339 2433 2444
+ 338 1964
= 2446 2411
refl 2446
law 2448
subst 2447 1964 1 1989 2449
= 2429 1993
= 2428 232
refl 2428
law 2453
subst 2452 1033 335 1100 2454
refl 2429
law 2456
subst 2451 2428 338 2455 2457
subst 2430 2446 339 2450 2458
subst 2430 339 339 2445 2459
+ 334 0
* 240 2461
+ 2428 1185
= 2462 2463
spec 2013 331 2014
spec 2464 1 2465
subst 2427 2429 339 2460 2466
= 1035 1185
refl 335
law 2469
refl 1035
law 2471
subst 2468 335 335 2470 2472
subst 2427 1035 339 2467 2473
mp 1036 2426 2474
intro 2475
= 1033 0
* 218 1031
+ 2478 1964
= 2479 0
= 335 0
+ 335 1
spec 3 335 1100
+ 335 0
= 2482 2484
refl 2482
law 2486
subst 2485 1 1 1973 2487
= 335 2
= 0 335
spec 3 334 1100
subst 2490 335 334 2491 2470
subst 2489 334 335 2492 2470
subst 2481 2482 2482 2488 2493
subst 2481 2482 335 2483 2494
+ 334 1964
= 2496 2461
refl 2496
law 2498
subst 2497 1964 1 1989 2499
= 2479 1993
= 2478 232
refl 2478
law 2503
subst 2502 1031 331 1100 2504
refl 2479
law 2506
subst 2501 2478 334 2505 2507
subst 2480 2496 335 2500 2508
subst 2480 335 335 2495 2509
+ 330 0
* 240 2511
+ 2478 1185
= 2512 2513
spec 2013 316 2014
spec 2514 1 2515
subst 2477 2479 335 2510 2516
= 1033 1185
refl 331
law 2519
refl 1033
law 2521
subst 2518 331 331 2520 2522
subst 2477 1033 335 2517 2523
mp 1034 2476 2524
intro 2525
= 1031 0
* 218 1029
+ 2528 1964
= 2529 0
= 331 0
+ 331 1
spec 3 331 1100
+ 331 0
= 2532 2534
refl 2532
law 2536
subst 2535 1 1 1973 2537
= 331 2
= 0 331
spec 3 330 1100
subst 2540 331 330 2541 2520
subst 2539 330 331 2542 2520
subst 2531 2532 2532 2538 2543
subst 2531 2532 331 2533 2544
+ 330 1964
= 2546 2511
refl 2546
law 2548
subst 2547 1964 1 1989 2549
= 2529 1993
= 2528 232
refl 2528
law 2553
subst 2552 1029 316 1100 2554
refl 2529
law 2556
subst 2551 2528 330 2555 2557
subst 2530 2546 331 2550 2558
subst 2530 331 331 2545 2559
+ 315 0
* 240 2561
+ 2528 1185
= 2562 2563
spec 2013 272 2014
spec 2564 1 2565
subst 2527 2529 331 2560 2566
= 1031 1185
refl 316
law 2569
refl 1031
law 2571
subst 2568 316 316 2570 2572
subst 2527 1031 331 2567 2573
mp 1032 2526 2574
intro 2575
= 1029 0
* 218 1027
+ 2578 1964
= 2579 0
= 316 0
+ 316 1
spec 3 316 1100
+ 316 0
= 2582 2584
refl 2582
law 2586
subst 2585 1 1 1973 2587
= 316 2
= 0 316
spec 3 315 1100
subst 2590 316 315 2591 2570
subst 2589 315 316 2592 2570
subst 2581 2582 2582 2588 2593
subst 2581 2582 316 2583 2594
+ 315 1964
= 2596 2561
refl 2596
law 2598
subst 2597 1964 1 1989 2599
= 2579 1993
= 2578 232
refl 2578
law 2603
subst 2602 1027 272 1100 2604
refl 2579
law 2606
subst 2601 2578 315 2605 2607
subst 2580 2596 316 2600 2608
subst 2580 316 316 2595 2609
+ 271 0
* 240 2611
+ 2578 1185
= 2612 2613
spec 2013 250 2014
spec 2614 1 2615
subst 2577 2579 316 2610 2616
= 1029 1185
refl 272
law 2619
refl 1029
law 2621
subst 2618 272 272 2620 2622
subst 2577 1029 316 2617 2623
mp 1030 2576 2624
intro 2625
= 1027 0
* 218 1025
+ 2628 1964
= 2629 0
= 272 0
+ 272 1
spec 3 272 1100
+ 272 0
= 2632 2634
refl 2632
law 2636
subst 2635 1 1 1973 2637
= 272 2
= 0 272
spec 3 271 1100
subst 2640 272 271 2641 2620
subst 2639 271 272 2642 2620
subst 2631 2632 2632 2638 2643
subst 2631 2632 272 2633 2644
+ 271 1964
= 2646 2611
refl 2646
law 2648
subst 2647 1964 1 1989 2649
= 2629 1993
= 2628 232
refl 2628
law 2653
subst 2652 1025 250 1100 2654
refl 2629
law 2656
subst 2651 2628 271 2655 2657
subst 2630 2646 272 2650 2658
subst 2630 272 272 2645 2659
+ 249 0
* 240 2661
+ 2628 1185
= 2662 2663
spec 2013 240 2014
spec 2664 1 2665
subst 2627 2629 272 2660 2666
= 1027 1185
refl 250
law 2669
refl 1027
law 2671
subst 2668 250 250 2670 2672
subst 2627 1027 272 2667 2673
mp 1028 2626 2674
intro 2675
= 1025 0
* 240 57
* 218 2678
+ 2679 1964
= 2680 0
= 250 0
+ 250 1
spec 3 250 1100
+ 250 0
= 2683 2685
refl 2683
law 2687
subst 2686 1 1 1973 2688
= 250 2
= 0 250
spec 3 249 1100
subst 2691 250 249 2692 2670
subst 2690 249 250 2693 2670
subst 2682 2683 2683 2689 2694
subst 2682 2683 250 2684 2695
+ 249 1964
= 2697 2661
refl 2697
law 2699
subst 2698 1964 1 1989 2700
= 2680 1993
= 2679 232
spec 59 240 1100
refl 2679
law 2705
subst 2703 2678 240 2704 2706
refl 2680
law 2708
subst 2702 2679 249 2707 2709
subst 2681 2697 250 2701 2710
subst 2681 250 250 2696 2711
+ 239 0
* 240 2713
+ 2679 1185
= 2714 2715
spec 2013 57 2014
spec 2716 1 2717
subst 2677 2680 250 2712 2718
= 1025 1185
refl 240
law 2721
refl 1025
law 2723
subst 2720 240 240 2722 2724
subst 2677 1025 250 2719 2725
mp 1026 2676 2726
intro 2727
= 1023 0
* 218 1021
* 250 1
+ 2730 2731
= 2732 0
+ 370 2731
= 2734 2004
spec 52 250 1100
refl 2734
law 2737
subst 2735 2731 1 2736 2738
+ 0 2731
= 2732 2740
= 2730 232
refl 2730
law 2743
subst 2742 1021 367 1100 2744
refl 2732
law 2746
subst 2741 2730 370 2745 2747
subst 2733 2734 371 2739 2748
subst 2733 371 371 2045 2749
* 250 2111
+ 2730 1189
= 2751 2752
* 250 321
* 250 8
* 218 2755
+ 2756 1189
= 2754 2757
all 2758
spec 327 250 1100
spec 2759 359 2760
spec 2753 1 2761
subst 2729 2732 371 2750 2762
= 1023 1189
refl 1023
law 2765
subst 2764 363 363 2120 2766
subst 2729 1023 371 2763 2767
mp 1024 2728 2768
intro 2769
= 1021 0
* 218 1019
+ 2772 2731
= 2773 0
+ 366 2731
= 2775 2061
refl 2775
law 2777
subst 2776 2731 1 2736 2778
= 2773 2740
= 2772 232
refl 2772
law 2782
subst 2781 1019 363 1100 2783
refl 2773
law 2785
subst 2780 2772 366 2784 2786
subst 2774 2775 367 2779 2787
subst 2774 367 367 2095 2788
* 250 2161
+ 2772 1189
= 2790 2791
spec 2759 355 2760
spec 2792 1 2793
subst 2771 2773 367 2789 2794
= 1021 1189
refl 1021
law 2797
subst 2796 359 359 2170 2798
subst 2771 1021 367 2795 2799
mp 1022 2770 2800
intro 2801
= 1019 0
* 218 1017
+ 2804 2731
= 2805 0
+ 362 2731
= 2807 2111
refl 2807
law 2809
subst 2808 2731 1 2736 2810
= 2805 2740
= 2804 232
refl 2804
law 2814
subst 2813 1017 359 1100 2815
refl 2805
law 2817
subst 2812 2804 362 2816 2818
subst 2806 2807 363 2811 2819
subst 2806 363 363 2145 2820
* 250 2211
+ 2804 1189
= 2822 2823
spec 2759 351 2760
spec 2824 1 2825
subst 2803 2805 363 2821 2826
= 1019 1189
refl 1019
law 2829
subst 2828 355 355 2220 2830
subst 2803 1019 363 2827 2831
mp 1020 2802 2832
intro 2833
= 1017 0
* 218 1015
+ 2836 2731
= 2837 0
+ 358 2731
= 2839 2161
refl 2839
law 2841
subst 2840 2731 1 2736 2842
= 2837 2740
= 2836 232
refl 2836
law 2846
subst 2845 1015 355 1100 2847
refl 2837
law 2849
subst 2844 2836 358 2848 2850
subst 2838 2839 359 2843 2851
subst 2838 359 359 2195 2852
* 250 2261
+ 2836 1189
= 2854 2855
spec 2759 347 2760
spec 2856 1 2857
subst 2835 2837 359 2853 2858
= 1017 1189
refl 1017
law 2861
subst 2860 351 351 2270 2862
subst 2835 1017 359 2859 2863
mp 1018 2834 2864
intro 2865
= 1015 0
* 218 1013
+ 2868 2731
= 2869 0
+ 354 2731
= 2871 2211
refl 2871
law 2873
subst 2872 2731 1 2736 2874
= 2869 2740
= 2868 232
refl 2868
law 2878
subst 2877 1013 351 1100 2879
refl 2869
law 2881
subst 2876 2868 354 2880 2882
subst 2870 2871 355 2875 2883
subst 2870 355 355 2245 2884
* 250 2311
+ 2868 1189
= 2886 2887
spec 2759 343 2760
spec 2888 1 2889
subst 2867 2869 355 2885 2890
= 1015 1189
refl 1015
law 2893
subst 2892 347 347 2320 2894
subst 2867 1015 355 2891 2895
mp 1016 2866 2896
intro 2897
= 1013 0
* 218 1011
+ 2900 2731
= 2901 0
+ 350 2731
= 2903 2261
refl 2903
law 2905
subst 2904 2731 1 2736 2906
= 2901 2740
= 2900 232
refl 2900
law 2910
subst 2909 1011 347 1100 2911
refl 2901
law 2913
subst 2908 2900 350 2912 2914
subst 2902 2903 351 2907 2915
subst 2902 351 351 2295 2916
* 250 2361
+ 2900 1189
= 2918 2919
spec 2759 339 2760
spec 2920 1 2921
subst 2899 2901 351 2917 2922
= 1013 1189
refl 1013
law 2925
subst 2924 343 343 2370 2926
subst 2899 1013 351 2923 2927
mp 1014 2898 2928
intro 2929
= 1011 0
* 218 1009
+ 2932 2731
= 2933 0
+ 346 2731
= 2935 2311
refl 2935
law 2937
subst 2936 2731 1 2736 2938
= 2933 2740
= 2932 232
refl 2932
law 2942
subst 2941 1009 343 1100 2943
refl 2933
law 2945
subst 2940 2932 346 2944 2946
subst 2934 2935 347 2939 2947
subst 2934 347 347 2345 2948
* 250 2411
+ 2932 1189
= 2950 2951
spec 2759 335 2760
spec 2952 1 2953
subst 2931 2933 347 2949 2954
= 1011 1189
refl 1011
law 2957
subst 2956 339 339 2420 2958
subst 2931 1011 347 2955 2959
mp 1012 2930 2960
intro 2961
= 1009 0
* 218 1007
+ 2964 2731
= 2965 0
+ 342 2731
= 2967 2361
refl 2967
law 2969
subst 2968 2731 1 2736 2970
= 2965 2740
= 2964 232
refl 2964
law 2974
subst 2973 1007 339 1100 2975
refl 2965
law 2977
subst 2972 2964 342 2976 2978
subst 2966 2967 343 2971 2979
subst 2966 343 343 2395 2980
* 250 2461
+ 2964 1189
= 2982 2983
spec 2759 331 2760
spec 2984 1 2985
subst 2963 2965 343 2981 2986
= 1009 1189
refl 1009
law 2989
subst 2988 335 335 2470 2990
subst 2963 1009 343 2987 2991
mp 1010 2962 2992
intro 2993
= 1007 0
* 218 1005
+ 2996 2731
= 2997 0
+ 338 2731
= 2999 2411
refl 2999
law 3001
subst 3000 2731 1 2736 3002
= 2997 2740
= 2996 232
refl 2996
law 3006
subst 3005 1005 335 1100 3007
refl 2997
law 3009
subst 3004 2996 338 3008 3010
subst 2998 2999 339 3003 3011
subst 2998 339 339 2445 3012
* 250 2511
+ 2996 1189
= 3014 3015
spec 2759 316 2760
spec 3016 1 3017
subst 2995 2997 339 3013 3018
= 1007 1189
refl 1007
law 3021
subst 3020 331 331 2520 3022
subst 2995 1007 339 3019 3023
mp 1008 2994 3024
intro 3025
= 1005 0
* 218 1003
+ 3028 2731
= 3029 0
+ 334 2731
= 3031 2461
refl 3031
law 3033
subst 3032 2731 1 2736 3034
= 3029 2740
= 3028 232
refl 3028
law 3038
subst 3037 1003 331 1100 3039
refl 3029
law 3041
subst 3036 3028 334 3040 3042
subst 3030 3031 335 3035 3043
subst 3030 335 335 2495 3044
* 250 2561
+ 3028 1189
= 3046 3047
spec 2759 272 2760
spec 3048 1 3049
subst 3027 3029 335 3045 3050
= 1005 1189
refl 1005
law 3053
subst 3052 316 316 2570 3054
subst 3027 1005 335 3051 3055
mp 1006 3026 3056
intro 3057
= 1003 0
* 218 1001
+ 3060 2731
= 3061 0
+ 330 2731
= 3063 2511
refl 3063
law 3065
subst 3064 2731 1 2736 3066
= 3061 2740
= 3060 232
refl 3060
law 3070
subst 3069 1001 316 1100 3071
refl 3061
law 3073
subst 3068 3060 330 3072 3074
subst 3062 3063 331 3067 3075
subst 3062 331 331 2545 3076
* 250 2611
+ 3060 1189
= 3078 3079
spec 2759 250 2760
spec 3080 1 3081
subst 3059 3061 331 3077 3082
= 1003 1189
refl 1003
law 3085
subst 3084 272 272 2620 3086
subst 3059 1003 331 3083 3087
mp 1004 3058 3088
intro 3089
= 1001 0
* 218 999
+ 3092 2731
= 3093 0
+ 315 2731
= 3095 2561
refl 3095
law 3097
subst 3096 2731 1 2736 3098
= 3093 2740
= 3092 232
refl 3092
law 3102
subst 3101 999 272 1100 3103
refl 3093
law 3105
subst 3100 3092 315 3104 3106
subst 3094 3095 316 3099 3107
subst 3094 316 316 2595 3108
* 250 2661
+ 3092 1189
= 3110 3111
spec 2759 240 2760
spec 3112 1 3113
subst 3091 3093 316 3109 3114
= 1001 1189
refl 1001
law 3117
subst 3116 250 250 2670 3118
subst 3091 1001 316 3115 3119
mp 1002 3090 3120
intro 3121
= 999 0
* 250 57
* 218 3124
+ 3125 2731
= 3126 0
+ 271 2731
= 3128 2611
refl 3128
law 3130
subst 3129 2731 1 2736 3131
= 3126 2740
= 3125 232
spec 59 250 1100
refl 3125
law 3136
subst 3134 3124 250 3135 3137
refl 3126
law 3139
subst 3133 3125 271 3138 3140
subst 3127 3128 272 3132 3141
subst 3127 272 272 2645 3142
* 250 2713
+ 3125 1189
= 3144 3145
spec 2759 57 2760
spec 3146 1 3147
subst 3123 3126 272 3143 3148
= 999 1189
refl 999
law 3151
subst 3150 240 240 2722 3152
subst 3123 999 272 3149 3153
mp 1000 3122 3154
intro 3155
= 997 0
* 218 995
* 339 1
+ 3158 3159
= 3160 0
+ 362 3159
= 3162 2111
spec 52 339 1100
refl 3162
law 3165
subst 3163 3159 1 3164 3166
+ 0 3159
= 3160 3168
= 3158 232
refl 3158
law 3171
subst 3170 995 359 1100 3172
refl 3160
law 3174
subst 3169 3158 362 3173 3175
subst 3161 3162 363 3167 3176
subst 3161 363 363 2145 3177
* 339 2461
+ 3158 1193
= 3179 3180
* 339 321
* 339 8
* 218 3183
+ 3184 1193
= 3182 3185
all 3186
spec 327 339 1100
spec 3187 331 3188
spec 3181 1 3189
subst 3157 3160 363 3178 3190
= 997 1193
refl 997
law 3193
subst 3192 335 335 2470 3194
subst 3157 997 363 3191 3195
mp 998 3156 3196
intro 3197
= 995 0
* 218 993
+ 3200 3159
= 3201 0
+ 358 3159
= 3203 2161
refl 3203
law 3205
subst 3204 3159 1 3164 3206
= 3201 3168
= 3200 232
refl 3200
law 3210
subst 3209 993 355 1100 3211
refl 3201
law 3213
subst 3208 3200 358 3212 3214
subst 3202 3203 359 3207 3215
subst 3202 359 359 2195 3216
* 339 2511
+ 3200 1193
= 3218 3219
spec 3187 316 3188
spec 3220 1 3221
subst 3199 3201 359 3217 3222
= 995 1193
refl 995
law 3225
subst 3224 331 331 2520 3226
subst 3199 995 359 3223 3227
mp 996 3198 3228
intro 3229
= 993 0
* 218 991
+ 3232 3159
= 3233 0
+ 354 3159
= 3235 2211
refl 3235
law 3237
subst 3236 3159 1 3164 3238
= 3233 3168
= 3232 232
refl 3232
law 3242
subst 3241 991 351 1100 3243
refl 3233
law 3245
subst 3240 3232 354 3244 3246
subst 3234 3235 355 3239 3247
subst 3234 355 355 2245 3248
* 339 2561
+ 3232 1193
= 3250 3251
spec 3187 272 3188
spec 3252 1 3253
subst 3231 3233 355 3249 3254
= 993 1193
refl 993
law 3257
subst 3256 316 316 2570 3258
subst 3231 993 355 3255 3259
mp 994 3230 3260
intro 3261
= 991 0
* 218 989
+ 3264 3159
= 3265 0
+ 350 3159
= 3267 2261
refl 3267
law 3269
subst 3268 3159 1 3164 3270
= 3265 3168
= 3264 232
refl 3264
law 3274
subst 3273 989 347 1100 3275
refl 3265
law 3277
subst 3272 3264 350 3276 3278
subst 3266 3267 351 3271 3279
subst 3266 351 351 2295 3280
* 339 2611
+ 3264 1193
= 3282 3283
spec 3187 250 3188
spec 3284 1 3285
subst 3263 3265 351 3281 3286
= 991 1193
refl 991
law 3289
subst 3288 272 272 2620 3290
subst 3263 991 351 3287 3291
mp 992 3262 3292
intro 3293
= 989 0
* 218 987
+ 3296 3159
= 3297 0
+ 346 3159
= 3299 2311
refl 3299
law 3301
subst 3300 3159 1 3164 3302
= 3297 3168
= 3296 232
refl 3296
law 3306
subst 3305 987 343 1100 3307
refl 3297
law 3309
subst 3304 3296 346 3308 3310
subst 3298 3299 347 3303 3311
subst 3298 347 347 2345 3312
* 339 2661
+ 3296 1193
= 3314 3315
spec 3187 240 3188
spec 3316 1 3317
subst 3295 3297 347 3313 3318
= 989 1193
refl 989
law 3321
subst 3320 250 250 2670 3322
subst 3295 989 347 3319 3323
mp 990 3294 3324
intro 3325
= 987 0
* 339 57
* 218 3328
+ 3329 3159
= 3330 0
+ 342 3159
= 3332 2361
refl 3332
law 3334
subst 3333 3159 1 3164 3335
= 3330 3168
= 3329 232
spec 59 339 1100
refl 3329
law 3340
subst 3338 3328 339 3339 3341
refl 3330
law 3343
subst 3337 3329 342 3342 3344
subst 3331 3332 343 3336 3345
subst 3331 343 343 2395 3346
* 339 2713
+ 3329 1193
= 3348 3349
spec 3187 57 3188
spec 3350 1 3351
subst 3327 3330 343 3347 3352
= 987 1193
refl 987
law 3355
subst 3354 240 240 2722 3356
subst 3327 987 343 3353 3357
mp 988 3326 3358
intro 3359
= 985 0
s 979
= 3362 0
spec 216 979 1100
subst 3363 983 339 1100 3364
= 985 177
refl 985
law 3367
subst 3366 981 979 1100 3368
subst 3361 3362 339 3365 3369
mp 986 3360 3370
intro 3371
= 983 0
* 218 1
+ 3374 57
+ 979 3375
= 3376 0
+ 629 1
* 218 3378
+ 3379 238
= 3380 0
+ 973 218
= 3382 0
* 218 633
+ 3384 1
= 3385 0
subst 2440 339 339 2420 2420
= 339 2411
subst 3388 1 1 1973 2420
= 3385 2
= 3384 232
refl 3384
law 3392
subst 3391 633 335 1100 3393
refl 3385
law 3395
subst 3390 3384 338 3394 3396
subst 3386 339 339 3389 3397
subst 3386 339 339 3387 3398
spec 236 629 1100
subst 3383 3385 339 3399 3400
+ 973 238
+ 973 0
= 3402 3403
refl 3402
law 3405
subst 3404 238 218 1457 3406
+ 0 238
= 3380 3408
= 3379 232
spec 3 629 1100
refl 3379
law 3412
subst 3410 3378 629 3411 3413
refl 3380
law 3415
subst 3409 3379 973 3414 3416
subst 3381 3402 3382 3407 3417
subst 3381 3382 339 3401 3418
+ 3374 0
+ 979 3420
+ 3379 1061
= 3421 3422
+ 973 8
+ 3424 3420
+ 3379 11
= 3425 3426
all 3427
+ 3424 222
+ 629 20
* 218 3430
+ 3431 11
= 3429 3432
all 3433
all 3434
spec 230 629 1100
spec 3435 1 3436
spec 3428 57 3437
spec 3423 57 3438
subst 3377 3380 339 3419 3439
+ 979 0
= 983 3441
= 0 3375
= 3375 0
+ 1 57
spec 6 57 1100
= 3375 215
= 3374 0
* 238 1
mul0 238
law 3450
= 3374 51
refl 3374
law 3453
subst 3452 218 238 1454 3454
subst 3448 3449 1 3451 3455
refl 3375
law 3457
subst 3447 3374 1 3456 3458
subst 3444 3445 57 3446 3459
subst 3443 3375 57 3460 3458
refl 983
law 3462
subst 3442 57 3375 3461 3463
= 983 215
refl 979
law 3466
subst 3465 979 979 3467 3463
subst 3373 983 3376 3464 3468
subst 3373 3376 339 3440 3469
mp 984 3372 3470
intro 3471
= 981 0
s 974
= 3474 0
spec 216 974 1100
subst 3475 978 979 1100 3476
= 981 177
refl 981
law 3479
subst 3478 976 974 1100 3480
subst 3473 3474 979 3477 3481
mp 982 3472 3482
intro 3483
= 978 0
+ 974 3375
= 3486 0
+ 3379 3445
= 3488 0
= 0 979
subst 3490 979 979 3467 3467
+ 973 3445
= 3492 3403
refl 3492
law 3494
subst 3493 3445 57 3446 3495
+ 0 3445
= 3488 3497
refl 3488
law 3499
subst 3498 3379 973 3414 3500
subst 3489 3492 979 3496 3501
subst 3489 979 979 3491 3502
+ 974 3420
+ 3379 5
= 3504 3505
spec 3428 1 3437
spec 3506 57 3507
subst 3487 3488 979 3503 3508
+ 974 0
= 978 3510
refl 978
law 3512
subst 3511 57 3375 3461 3513
= 978 215
refl 974
law 3516
subst 3515 974 974 3517 3513
subst 3485 978 3486 3514 3518
subst 3485 3486 979 3509 3519
mp 980 3484 3520
intro 3521
= 976 0
s 968
= 3524 0
spec 216 968 1100
subst 3525 972 974 1100 3526
= 976 177
refl 976
law 3529
subst 3528 970 968 1100 3530
subst 3523 3524 974 3527 3531
mp 977 3522 3532
intro 3533
= 972 0
+ 968 3375
= 3536 0
+ 624 1
* 218 3538
+ 3539 238
= 3540 0
+ 962 218
= 3542 0
* 218 628
+ 3544 1
= 3545 0
= 0 974
subst 3547 974 974 3517 3517
= 974 3403
subst 3549 1 1 1973 3517
= 3545 2
= 3544 232
refl 3544
law 3553
subst 3552 628 629 1100 3554
refl 3545
law 3556
subst 3551 3544 973 3555 3557
subst 3546 974 974 3550 3558
subst 3546 974 974 3548 3559
spec 236 624 1100
subst 3543 3545 974 3560 3561
+ 962 238
+ 962 0
= 3563 3564
refl 3563
law 3566
subst 3565 238 218 1457 3567
= 3540 3408
= 3539 232
spec 3 624 1100
refl 3539
law 3572
subst 3570 3538 624 3571 3573
refl 3540
law 3575
subst 3569 3539 962 3574 3576
subst 3541 3563 3542 3568 3577
subst 3541 3542 974 3562 3578
+ 968 3420
+ 3539 1061
= 3580 3581
+ 962 8
+ 3583 3420
+ 3539 11
= 3584 3585
all 3586
+ 3583 222
+ 624 20
* 218 3589
+ 3590 11
= 3588 3591
all 3592
all 3593
spec 230 624 1100
spec 3594 1 3595
spec 3587 57 3596
spec 3582 57 3597
subst 3537 3540 974 3579 3598
+ 968 0
= 972 3600
refl 972
law 3602
subst 3601 57 3375 3461 3603
= 972 215
refl 968
law 3606
subst 3605 968 968 3607 3603
subst 3535 972 3536 3604 3608
subst 3535 3536 974 3599 3609
mp 975 3534 3610
intro 3611
= 970 0
s 963
= 3614 0
spec 216 963 1100
subst 3615 967 968 1100 3616
= 970 177
refl 970
law 3619
subst 3618 965 963 1100 3620
subst 3613 3614 968 3617 3621
mp 971 3612 3622
intro 3623
= 967 0
+ 963 3375
= 3626 0
+ 3539 3445
= 3628 0
= 0 968
subst 3630 968 968 3607 3607
+ 962 3445
= 3632 3564
refl 3632
law 3634
subst 3633 3445 57 3446 3635
= 3628 3497
refl 3628
law 3638
subst 3637 3539 962 3574 3639
subst 3629 3632 968 3636 3640
subst 3629 968 968 3631 3641
+ 963 3420
+ 3539 5
= 3643 3644
spec 3587 1 3596
spec 3645 57 3646
subst 3627 3628 968 3642 3647
+ 963 0
= 967 3649
refl 967
law 3651
subst 3650 57 3375 3461 3652
= 967 215
refl 963
law 3655
subst 3654 963 963 3656 3652
subst 3625 967 3626 3653 3657
subst 3625 3626 968 3648 3658
mp 969 3624 3659
intro 3660
= 965 0
s 957
= 3663 0
spec 216 957 1100
subst 3664 961 963 1100 3665
= 965 177
refl 965
law 3668
subst 3667 959 957 1100 3669
subst 3662 3663 963 3666 3670
mp 966 3661 3671
intro 3672
= 961 0
+ 957 3375
= 3675 0
+ 618 1
* 218 3677
+ 3678 238
= 3679 0
+ 951 218
= 3681 0
* 218 622
+ 3683 1
= 3684 0
= 0 963
subst 3686 963 963 3656 3656
= 963 3564
subst 3688 1 1 1973 3656
= 3684 2
= 3683 232
refl 3683
law 3692
subst 3691 622 624 1100 3693
refl 3684
law 3695
subst 3690 3683 962 3694 3696
subst 3685 963 963 3689 3697
subst 3685 963 963 3687 3698
spec 236 618 1100
subst 3682 3684 963 3699 3700
+ 951 238
+ 951 0
= 3702 3703
refl 3702
law 3705
subst 3704 238 218 1457 3706
= 3679 3408
= 3678 232
spec 3 618 1100
refl 3678
law 3711
subst 3709 3677 618 3710 3712
refl 3679
law 3714
subst 3708 3678 951 3713 3715
subst 3680 3702 3681 3707 3716
subst 3680 3681 963 3701 3717
+ 957 3420
+ 3678 1061
= 3719 3720
+ 951 8
+ 3722 3420
+ 3678 11
= 3723 3724
all 3725
+ 3722 222
+ 618 20
* 218 3728
+ 3729 11
= 3727 3730
all 3731
all 3732
spec 230 618 1100
spec 3733 1 3734
spec 3726 57 3735
spec 3721 57 3736
subst 3676 3679 963 3718 3737
+ 957 0
= 961 3739
refl 961
law 3741
subst 3740 57 3375 3461 3742
= 961 215
refl 957
law 3745
subst 3744 957 957 3746 3742
subst 3674 961 3675 3743 3747
subst 3674 3675 963 3738 3748
mp 964 3673 3749
intro 3750
= 959 0
s 952
= 3753 0
spec 216 952 1100
subst 3754 956 957 1100 3755
= 959 177
refl 959
law 3758
subst 3757 954 952 1100 3759
subst 3752 3753 957 3756 3760
mp 960 3751 3761
intro 3762
= 956 0
+ 952 3375
= 3765 0
+ 3678 3445
= 3767 0
= 0 957
subst 3769 957 957 3746 3746
+ 951 3445
= 3771 3703
refl 3771
law 3773
subst 3772 3445 57 3446 3774
= 3767 3497
refl 3767
law 3777
subst 3776 3678 951 3713 3778
subst 3768 3771 957 3775 3779
subst 3768 957 957 3770 3780
+ 952 3420
+ 3678 5
= 3782 3783
spec 3726 1 3735
spec 3784 57 3785
subst 3766 3767 957 3781 3786
+ 952 0
= 956 3788
refl 956
law 3790
subst 3789 57 3375 3461 3791
= 956 215
refl 952
law 3794
subst 3793 952 952 3795 3791
subst 3764 956 3765 3792 3796
subst 3764 3765 957 3787 3797
mp 958 3763 3798
intro 3799
= 954 0
s 946
= 3802 0
spec 216 946 1100
subst 3803 950 952 1100 3804
= 954 177
refl 954
law 3807
subst 3806 948 946 1100 3808
subst 3801 3802 952 3805 3809
mp 955 3800 3810
intro 3811
= 950 0
+ 946 3375
= 3814 0
+ 613 1
* 218 3816
+ 3817 238
= 3818 0
+ 940 218
= 3820 0
* 218 617
+ 3822 1
= 3823 0
= 0 952
subst 3825 952 952 3795 3795
= 952 3703
subst 3827 1 1 1973 3795
= 3823 2
= 3822 232
refl 3822
law 3831
subst 3830 617 618 1100 3832
refl 3823
law 3834
subst 3829 3822 951 3833 3835
subst 3824 952 952 3828 3836
subst 3824 952 952 3826 3837
spec 236 613 1100
subst 3821 3823 952 3838 3839
+ 940 238
+ 940 0
= 3841 3842
refl 3841
law 3844
subst 3843 238 218 1457 3845
= 3818 3408
= 3817 232
spec 3 613 1100
refl 3817
law 3850
subst 3848 3816 613 3849 3851
refl 3818
law 3853
subst 3847 3817 940 3852 3854
subst 3819 3841 3820 3846 3855
subst 3819 3820 952 3840 3856
+ 946 3420
+ 3817 1061
= 3858 3859
+ 940 8
+ 3861 3420
+ 3817 11
= 3862 3863
all 3864
+ 3861 222
+ 613 20
* 218 3867
+ 3868 11
= 3866 3869
all 3870
all 3871
spec 230 613 1100
spec 3872 1 3873
spec 3865 57 3874
spec 3860 57 3875
subst 3815 3818 952 3857 3876
+ 946 0
= 950 3878
refl 950
law 3880
subst 3879 57 3375 3461 3881
= 950 215
refl 946
law 3884
subst 3883 946 946 3885 3881
subst 3813 950 3814 3882 3886
subst 3813 3814 952 3877 3887
mp 953 3812 3888
intro 3889
= 948 0
s 941
= 3892 0
spec 216 941 1100
subst 3893 945 946 1100 3894
= 948 177
refl 948
law 3897
subst 3896 943 941 1100 3898
subst 3891 3892 946 3895 3899
mp 949 3890 3900
intro 3901
= 945 0
+ 941 3375
= 3904 0
+ 3817 3445
= 3906 0
= 0 946
subst 3908 946 946 3885 3885
+ 940 3445
= 3910 3842
refl 3910
law 3912
subst 3911 3445 57 3446 3913
= 3906 3497
refl 3906
law 3916
subst 3915 3817 940 3852 3917
subst 3907 3910 946 3914 3918
subst 3907 946 946 3909 3919
+ 941 3420
+ 3817 5
= 3921 3922
spec 3865 1 3874
spec 3923 57 3924
subst 3905 3906 946 3920 3925
+ 941 0
= 945 3927
refl 945
law 3929
subst 3928 57 3375 3461 3930
= 945 215
refl 941
law 3933
subst 3932 941 941 3934 3930
subst 3903 945 3904 3931 3935
subst 3903 3904 946 3926 3936
mp 947 3902 3937
intro 3938
= 943 0
s 935
= 3941 0
spec 216 935 1100
subst 3942 939 941 1100 3943
= 943 177
refl 943
law 3946
subst 3945 937 935 1100 3947
subst 3940 3941 941 3944 3948
mp 944 3939 3949
intro 3950
= 939 0
+ 935 3375
= 3953 0
+ 607 1
* 218 3955
+ 3956 238
= 3957 0
+ 929 218
= 3959 0
* 218 611
+ 3961 1
= 3962 0
= 0 941
subst 3964 941 941 3934 3934
= 941 3842
subst 3966 1 1 1973 3934
= 3962 2
= 3961 232
refl 3961
law 3970
subst 3969 611 613 1100 3971
refl 3962
law 3973
subst 3968 3961 940 3972 3974
subst 3963 941 941 3967 3975
subst 3963 941 941 3965 3976
spec 236 607 1100
subst 3960 3962 941 3977 3978
+ 929 238
+ 929 0
= 3980 3981
refl 3980
law 3983
subst 3982 238 218 1457 3984
= 3957 3408
= 3956 232
spec 3 607 1100
refl 3956
law 3989
subst 3987 3955 607 3988 3990
refl 3957
law 3992
subst 3986 3956 929 3991 3993
subst 3958 3980 3959 3985 3994
subst 3958 3959 941 3979 3995
+ 935 3420
+ 3956 1061
= 3997 3998
+ 929 8
+ 4000 3420
+ 3956 11
= 4001 4002
all 4003
+ 4000 222
+ 607 20
* 218 4006
+ 4007 11
= 4005 4008
all 4009
all 4010
spec 230 607 1100
spec 4011 1 4012
spec 4004 57 4013
spec 3999 57 4014
subst 3954 3957 941 3996 4015
+ 935 0
= 939 4017
refl 939
law 4019
subst 4018 57 3375 3461 4020
= 939 215
refl 935
law 4023
subst 4022 935 935 4024 4020
subst 3952 939 3953 4021 4025
subst 3952 3953 941 4016 4026
mp 942 3951 4027
intro 4028
= 937 0
s 930
= 4031 0
spec 216 930 1100
subst 4032 934 935 1100 4033
= 937 177
refl 937
law 4036
subst 4035 932 930 1100 4037
subst 4030 4031 935 4034 4038
mp 938 4029 4039
intro 4040
= 934 0
+ 930 3375
= 4043 0
+ 3956 3445
= 4045 0
= 0 935
subst 4047 935 935 4024 4024
+ 929 3445
= 4049 3981
refl 4049
law 4051
subst 4050 3445 57 3446 4052
= 4045 3497
refl 4045
law 4055
subst 4054 3956 929 3991 4056
subst 4046 4049 935 4053 4057
subst 4046 935 935 4048 4058
+ 930 3420
+ 3956 5
= 4060 4061
spec 4004 1 4013
spec 4062 57 4063
subst 4044 4045 935 4059 4064
+ 930 0
= 934 4066
refl 934
law 4068
subst 4067 57 3375 3461 4069
= 934 215
refl 930
law 4072
subst 4071 930 930 4073 4069
subst 4042 934 4043 4070 4074
subst 4042 4043 935 4065 4075
mp 936 4041 4076
intro 4077
= 932 0
s 924
= 4080 0
spec 216 924 1100
subst 4081 928 930 1100 4082
= 932 177
refl 932
law 4085
subst 4084 926 924 1100 4086
subst 4079 4080 930 4083 4087
mp 933 4078 4088
intro 4089
= 928 0
+ 924 3375
= 4092 0
+ 602 1
* 218 4094
+ 4095 238
= 4096 0
+ 918 218
= 4098 0
* 218 606
+ 4100 1
= 4101 0
= 0 930
subst 4103 930 930 4073 4073
= 930 3981
subst 4105 1 1 1973 4073
= 4101 2
= 4100 232
refl 4100
law 4109
subst 4108 606 607 1100 4110
refl 4101
law 4112
subst 4107 4100 929 4111 4113
subst 4102 930 930 4106 4114
subst 4102 930 930 4104 4115
spec 236 602 1100
subst 4099 4101 930 4116 4117
+ 918 238
+ 918 0
= 4119 4120
refl 4119
law 4122
subst 4121 238 218 1457 4123
= 4096 3408
= 4095 232
spec 3 602 1100
refl 4095
law 4128
subst 4126 4094 602 4127 4129
refl 4096
law 4131
subst 4125 4095 918 4130 4132
subst 4097 4119 4098 4124 4133
subst 4097 4098 930 4118 4134
+ 924 3420
+ 4095 1061
= 4136 4137
+ 918 8
+ 4139 3420
+ 4095 11
= 4140 4141
all 4142
+ 4139 222
+ 602 20
* 218 4145
+ 4146 11
= 4144 4147
all 4148
all 4149
spec 230 602 1100
spec 4150 1 4151
spec 4143 57 4152
spec 4138 57 4153
subst 4093 4096 930 4135 4154
+ 924 0
= 928 4156
refl 928
law 4158
subst 4157 57 3375 3461 4159
= 928 215
refl 924
law 4162
subst 4161 924 924 4163 4159
subst 4091 928 4092 4160 4164
subst 4091 4092 930 4155 4165
mp 931 4090 4166
intro 4167
= 926 0
s 919
= 4170 0
spec 216 919 1100
subst 4171 923 924 1100 4172
= 926 177
refl 926
law 4175
subst 4174 921 919 1100 4176
subst 4169 4170 924 4173 4177
mp 927 4168 4178
intro 4179
= 923 0
+ 919 3375
= 4182 0
+ 4095 3445
= 4184 0
= 0 924
subst 4186 924 924 4163 4163
+ 918 3445
= 4188 4120
refl 4188
law 4190
subst 4189 3445 57 3446 4191
= 4184 3497
refl 4184
law 4194
subst 4193 4095 918 4130 4195
subst 4185 4188 924 4192 4196
subst 4185 924 924 4187 4197
+ 919 3420
+ 4095 5
= 4199 4200
spec 4143 1 4152
spec 4201 57 4202
subst 4183 4184 924 4198 4203
+ 919 0
= 923 4205
refl 923
law 4207
subst 4206 57 3375 3461 4208
= 923 215
refl 919
law 4211
subst 4210 919 919 4212 4208
subst 4181 923 4182 4209 4213
subst 4181 4182 924 4204 4214
mp 925 4180 4215
intro 4216
= 921 0
s 913
= 4219 0
spec 216 913 1100
subst 4220 917 919 1100 4221
= 921 177
refl 921
law 4224
subst 4223 915 913 1100 4225
subst 4218 4219 919 4222 4226
mp 922 4217 4227
intro 4228
= 917 0
+ 913 3375
= 4231 0
+ 596 1
* 218 4233
+ 4234 238
= 4235 0
+ 907 218
= 4237 0
* 218 600
+ 4239 1
= 4240 0
= 0 919
subst 4242 919 919 4212 4212
= 919 4120
subst 4244 1 1 1973 4212
= 4240 2
= 4239 232
refl 4239
law 4248
subst 4247 600 602 1100 4249
refl 4240
law 4251
subst 4246 4239 918 4250 4252
subst 4241 919 919 4245 4253
subst 4241 919 919 4243 4254
spec 236 596 1100
subst 4238 4240 919 4255 4256
+ 907 238
+ 907 0
= 4258 4259
refl 4258
law 4261
subst 4260 238 218 1457 4262
= 4235 3408
= 4234 232
spec 3 596 1100
refl 4234
law 4267
subst 4265 4233 596 4266 4268
refl 4235
law 4270
subst 4264 4234 907 4269 4271
subst 4236 4258 4237 4263 4272
subst 4236 4237 919 4257 4273
+ 913 3420
+ 4234 1061
= 4275 4276
+ 907 8
+ 4278 3420
+ 4234 11
= 4279 4280
all 4281
+ 4278 222
+ 596 20
* 218 4284
+ 4285 11
= 4283 4286
all 4287
all 4288
spec 230 596 1100
spec 4289 1 4290
spec 4282 57 4291
spec 4277 57 4292
subst 4232 4235 919 4274 4293
+ 913 0
= 917 4295
refl 917
law 4297
subst 4296 57 3375 3461 4298
= 917 215
refl 913
law 4301
subst 4300 913 913 4302 4298
subst 4230 917 4231 4299 4303
subst 4230 4231 919 4294 4304
mp 920 4229 4305
intro 4306
= 915 0
s 908
= 4309 0
spec 216 908 1100
subst 4310 912 913 1100 4311
= 915 177
refl 915
law 4314
subst 4313 910 908 1100 4315
subst 4308 4309 913 4312 4316
mp 916 4307 4317
intro 4318
= 912 0
+ 908 3375
= 4321 0
+ 4234 3445
= 4323 0
= 0 913
subst 4325 913 913 4302 4302
+ 907 3445
= 4327 4259
refl 4327
law 4329
subst 4328 3445 57 3446 4330
= 4323 3497
refl 4323
law 4333
subst 4332 4234 907 4269 4334
subst 4324 4327 913 4331 4335
subst 4324 913 913 4326 4336
+ 908 3420
+ 4234 5
= 4338 4339
spec 4282 1 4291
spec 4340 57 4341
subst 4322 4323 913 4337 4342
+ 908 0
= 912 4344
refl 912
law 4346
subst 4345 57 3375 3461 4347
= 912 215
refl 908
law 4350
subst 4349 908 908 4351 4347
subst 4320 912 4321 4348 4352
subst 4320 4321 913 4343 4353
mp 914 4319 4354
intro 4355
= 910 0
s 902
= 4358 0
spec 216 902 1100
subst 4359 906 908 1100 4360
= 910 177
refl 910
law 4363
subst 4362 904 902 1100 4364
subst 4357 4358 908 4361 4365
mp 911 4356 4366
intro 4367
= 906 0
+ 902 3375
= 4370 0
+ 591 1
* 218 4372
+ 4373 238
= 4374 0
+ 896 218
= 4376 0
* 218 595
+ 4378 1
= 4379 0
= 0 908
subst 4381 908 908 4351 4351
= 908 4259
subst 4383 1 1 1973 4351
= 4379 2
= 4378 232
refl 4378
law 4387
subst 4386 595 596 1100 4388
refl 4379
law 4390
subst 4385 4378 907 4389 4391
subst 4380 908 908 4384 4392
subst 4380 908 908 4382 4393
spec 236 591 1100
subst 4377 4379 908 4394 4395
+ 896 238
+ 896 0
= 4397 4398
refl 4397
law 4400
subst 4399 238 218 1457 4401
= 4374 3408
= 4373 232
spec 3 591 1100
refl 4373
law 4406
subst 4404 4372 591 4405 4407
refl 4374
law 4409
subst 4403 4373 896 4408 4410
subst 4375 4397 4376 4402 4411
subst 4375 4376 908 4396 4412
+ 902 3420
+ 4373 1061
= 4414 4415
+ 896 8
+ 4417 3420
+ 4373 11
= 4418 4419
all 4420
+ 4417 222
+ 591 20
* 218 4423
+ 4424 11
= 4422 4425
all 4426
all 4427
spec 230 591 1100
spec 4428 1 4429
spec 4421 57 4430
spec 4416 57 4431
subst 4371 4374 908 4413 4432
+ 902 0
= 906 4434
refl 906
law 4436
subst 4435 57 3375 3461 4437
= 906 215
refl 902
law 4440
subst 4439 902 902 4441 4437
subst 4369 906 4370 4438 4442
subst 4369 4370 908 4433 4443
mp 909 4368 4444
intro 4445
= 904 0
s 897
= 4448 0
spec 216 897 1100
subst 4449 901 902 1100 4450
= 904 177
refl 904
law 4453
subst 4452 899 897 1100 4454
subst 4447 4448 902 4451 4455
mp 905 4446 4456
intro 4457
= 901 0
+ 897 3375
= 4460 0
+ 4373 3445
= 4462 0
= 0 902
subst 4464 902 902 4441 4441
+ 896 3445
= 4466 4398
refl 4466
law 4468
subst 4467 3445 57 3446 4469
= 4462 3497
refl 4462
law 4472
subst 4471 4373 896 4408 4473
subst 4463 4466 902 4470 4474
subst 4463 902 902 4465 4475
+ 897 3420
+ 4373 5
= 4477 4478
spec 4421 1 4430
spec 4479 57 4480
subst 4461 4462 902 4476 4481
+ 897 0
= 901 4483
refl 901
law 4485
subst 4484 57 3375 3461 4486
= 901 215
refl 897
law 4489
subst 4488 897 897 4490 4486
subst 4459 901 4460 4487 4491
subst 4459 4460 902 4482 4492
mp 903 4458 4493
intro 4494
= 899 0
s 891
= 4497 0
spec 216 891 1100
subst 4498 895 897 1100 4499
= 899 177
refl 899
law 4502
subst 4501 893 891 1100 4503
subst 4496 4497 897 4500 4504
mp 900 4495 4505
intro 4506
= 895 0
+ 891 3375
= 4509 0
+ 585 1
* 218 4511
+ 4512 238
= 4513 0
+ 885 218
= 4515 0
* 218 589
+ 4517 1
= 4518 0
= 0 897
subst 4520 897 897 4490 4490
= 897 4398
subst 4522 1 1 1973 4490
= 4518 2
= 4517 232
refl 4517
law 4526
subst 4525 589 591 1100 4527
refl 4518
law 4529
subst 4524 4517 896 4528 4530
subst 4519 897 897 4523 4531
subst 4519 897 897 4521 4532
spec 236 585 1100
subst 4516 4518 897 4533 4534
+ 885 238
+ 885 0
= 4536 4537
refl 4536
law 4539
subst 4538 238 218 1457 4540
= 4513 3408
= 4512 232
spec 3 585 1100
refl 4512
law 4545
subst 4543 4511 585 4544 4546
refl 4513
law 4548
subst 4542 4512 885 4547 4549
subst 4514 4536 4515 4541 4550
subst 4514 4515 897 4535 4551
+ 891 3420
+ 4512 1061
= 4553 4554
+ 885 8
+ 4556 3420
+ 4512 11
= 4557 4558
all 4559
+ 4556 222
+ 585 20
* 218 4562
+ 4563 11
= 4561 4564
all 4565
all 4566
spec 230 585 1100
spec 4567 1 4568
spec 4560 57 4569
spec 4555 57 4570
subst 4510 4513 897 4552 4571
+ 891 0
= 895 4573
refl 895
law 4575
subst 4574 57 3375 3461 4576
= 895 215
refl 891
law 4579
subst 4578 891 891 4580 4576
subst 4508 895 4509 4577 4581
subst 4508 4509 897 4572 4582
mp 898 4507 4583
intro 4584
= 893 0
s 886
= 4587 0
spec 216 886 1100
subst 4588 890 891 1100 4589
= 893 177
refl 893
law 4592
subst 4591 888 886 1100 4593
subst 4586 4587 891 4590 4594
mp 894 4585 4595
intro 4596
= 890 0
+ 886 3375
= 4599 0
+ 4512 3445
= 4601 0
= 0 891
subst 4603 891 891 4580 4580
+ 885 3445
= 4605 4537
refl 4605
law 4607
subst 4606 3445 57 3446 4608
= 4601 3497
refl 4601
law 4611
subst 4610 4512 885 4547 4612
subst 4602 4605 891 4609 4613
subst 4602 891 891 4604 4614
+ 886 3420
+ 4512 5
= 4616 4617
spec 4560 1 4569
spec 4618 57 4619
subst 4600 4601 891 4615 4620
+ 886 0
= 890 4622
refl 890
law 4624
subst 4623 57 3375 3461 4625
= 890 215
refl 886
law 4628
subst 4627 886 886 4629 4625
subst 4598 890 4599 4626 4630
subst 4598 4599 891 4621 4631
mp 892 4597 4632
intro 4633
= 888 0
s 880
= 4636 0
spec 216 880 1100
subst 4637 884 886 1100 4638
= 888 177
refl 888
law 4641
subst 4640 882 880 1100 4642
subst 4635 4636 886 4639 4643
mp 889 4634 4644
intro 4645
= 884 0
+ 880 3375
= 4648 0
+ 580 1
* 218 4650
+ 4651 238
= 4652 0
+ 874 218
= 4654 0
* 218 584
+ 4656 1
= 4657 0
= 0 886
subst 4659 886 886 4629 4629
= 886 4537
subst 4661 1 1 1973 4629
= 4657 2
= 4656 232
refl 4656
law 4665
subst 4664 584 585 1100 4666
refl 4657
law 4668
subst 4663 4656 885 4667 4669
subst 4658 886 886 4662 4670
subst 4658 886 886 4660 4671
spec 236 580 1100
subst 4655 4657 886 4672 4673
+ 874 238
+ 874 0
= 4675 4676
refl 4675
law 4678
subst 4677 238 218 1457 4679
= 4652 3408
= 4651 232
spec 3 580 1100
refl 4651
law 4684
subst 4682 4650 580 4683 4685
refl 4652
law 4687
subst 4681 4651 874 4686 4688
subst 4653 4675 4654 4680 4689
subst 4653 4654 886 4674 4690
+ 880 3420
+ 4651 1061
= 4692 4693
+ 874 8
+ 4695 3420
+ 4651 11
= 4696 4697
all 4698
+ 4695 222
+ 580 20
* 218 4701
+ 4702 11
= 4700 4703
all 4704
all 4705
spec 230 580 1100
spec 4706 1 4707
spec 4699 57 4708
spec 4694 57 4709
subst 4649 4652 886 4691 4710
+ 880 0
= 884 4712
refl 884
law 4714
subst 4713 57 3375 3461 4715
= 884 215
refl 880
law 4718
subst 4717 880 880 4719 4715
subst 4647 884 4648 4716 4720
subst 4647 4648 886 4711 4721
mp 887 4646 4722
intro 4723
= 882 0
s 875
= 4726 0
spec 216 875 1100
subst 4727 879 880 1100 4728
= 882 177
refl 882
law 4731
subst 4730 877 875 1100 4732
subst 4725 4726 880 4729 4733
mp 883 4724 4734
intro 4735
= 879 0
+ 875 3375
= 4738 0
+ 4651 3445
= 4740 0
= 0 880
subst 4742 880 880 4719 4719
+ 874 3445
= 4744 4676
refl 4744
law 4746
subst 4745 3445 57 3446 4747
= 4740 3497
refl 4740
law 4750
subst 4749 4651 874 4686 4751
subst 4741 4744 880 4748 4752
subst 4741 880 880 4743 4753
+ 875 3420
+ 4651 5
= 4755 4756
spec 4699 1 4708
spec 4757 57 4758
subst 4739 4740 880 4754 4759
+ 875 0
= 879 4761
refl 879
law 4763
subst 4762 57 3375 3461 4764
= 879 215
refl 875
law 4767
subst 4766 875 875 4768 4764
subst 4737 879 4738 4765 4769
subst 4737 4738 880 4760 4770
mp 881 4736 4771
intro 4772
= 877 0
s 869
= 4775 0
spec 216 869 1100
subst 4776 873 875 1100 4777
= 877 177
refl 877
law 4780
subst 4779 871 869 1100 4781
subst 4774 4775 875 4778 4782
mp 878 4773 4783
intro 4784
= 873 0
+ 869 3375
= 4787 0
+ 574 1
* 218 4789
+ 4790 238
= 4791 0
+ 863 218
= 4793 0
* 218 578
+ 4795 1
= 4796 0
= 0 875
subst 4798 875 875 4768 4768
= 875 4676
subst 4800 1 1 1973 4768
= 4796 2
= 4795 232
refl 4795
law 4804
subst 4803 578 580 1100 4805
refl 4796
law 4807
subst 4802 4795 874 4806 4808
subst 4797 875 875 4801 4809
subst 4797 875 875 4799 4810
spec 236 574 1100
subst 4794 4796 875 4811 4812
+ 863 238
+ 863 0
= 4814 4815
refl 4814
law 4817
subst 4816 238 218 1457 4818
= 4791 3408
= 4790 232
spec 3 574 1100
refl 4790
law 4823
subst 4821 4789 574 4822 4824
refl 4791
law 4826
subst 4820 4790 863 4825 4827
subst 4792 4814 4793 4819 4828
subst 4792 4793 875 4813 4829
+ 869 3420
+ 4790 1061
= 4831 4832
+ 863 8
+ 4834 3420
+ 4790 11
= 4835 4836
all 4837
+ 4834 222
+ 574 20
* 218 4840
+ 4841 11
= 4839 4842
all 4843
all 4844
spec 230 574 1100
spec 4845 1 4846
spec 4838 57 4847
spec 4833 57 4848
subst 4788 4791 875 4830 4849
+ 869 0
= 873 4851
refl 873
law 4853
subst 4852 57 3375 3461 4854
= 873 215
refl 869
law 4857
subst 4856 869 869 4858 4854
subst 4786 873 4787 4855 4859
subst 4786 4787 875 4850 4860
mp 876 4785 4861
intro 4862
= 871 0
s 864
= 4865 0
spec 216 864 1100
subst 4866 868 869 1100 4867
= 871 177
refl 871
law 4870
subst 4869 866 864 1100 4871
subst 4864 4865 869 4868 4872
mp 872 4863 4873
intro 4874
= 868 0
+ 864 3375
= 4877 0
+ 4790 3445
= 4879 0
= 0 869
subst 4881 869 869 4858 4858
+ 863 3445
= 4883 4815
refl 4883
law 4885
subst 4884 3445 57 3446 4886
= 4879 3497
refl 4879
law 4889
subst 4888 4790 863 4825 4890
subst 4880 4883 869 4887 4891
subst 4880 869 869 4882 4892
+ 864 3420
+ 4790 5
= 4894 4895
spec 4838 1 4847
spec 4896 57 4897
subst 4878 4879 869 4893 4898
+ 864 0
= 868 4900
refl 868
law 4902
subst 4901 57 3375 3461 4903
= 868 215
refl 864
law 4906
subst 4905 864 864 4907 4903
subst 4876 868 4877 4904 4908
subst 4876 4877 869 4899 4909
mp 870 4875 4910
intro 4911
= 866 0
s 858
= 4914 0
spec 216 858 1100
subst 4915 862 864 1100 4916
= 866 177
refl 866
law 4919
subst 4918 860 858 1100 4920
subst 4913 4914 864 4917 4921
mp 867 4912 4922
intro 4923
= 862 0
+ 858 3375
= 4926 0
+ 569 1
* 218 4928
+ 4929 238
= 4930 0
+ 852 218
= 4932 0
* 218 573
+ 4934 1
= 4935 0
= 0 864
subst 4937 864 864 4907 4907
= 864 4815
subst 4939 1 1 1973 4907
= 4935 2
= 4934 232
refl 4934
law 4943
subst 4942 573 574 1100 4944
refl 4935
law 4946
subst 4941 4934 863 4945 4947
subst 4936 864 864 4940 4948
subst 4936 864 864 4938 4949
spec 236 569 1100
subst 4933 4935 864 4950 4951
+ 852 238
+ 852 0
= 4953 4954
refl 4953
law 4956
subst 4955 238 218 1457 4957
= 4930 3408
= 4929 232
spec 3 569 1100
refl 4929
law 4962
subst 4960 4928 569 4961 4963
refl 4930
law 4965
subst 4959 4929 852 4964 4966
subst 4931 4953 4932 4958 4967
subst 4931 4932 864 4952 4968
+ 858 3420
+ 4929 1061
= 4970 4971
+ 852 8
+ 4973 3420
+ 4929 11
= 4974 4975
all 4976
+ 4973 222
+ 569 20
* 218 4979
+ 4980 11
= 4978 4981
all 4982
all 4983
spec 230 569 1100
spec 4984 1 4985
spec 4977 57 4986
spec 4972 57 4987
subst 4927 4930 864 4969 4988
+ 858 0
= 862 4990
refl 862
law 4992
subst 4991 57 3375 3461 4993
= 862 215
refl 858
law 4996
subst 4995 858 858 4997 4993
subst 4925 862 4926 4994 4998
subst 4925 4926 864 4989 4999
mp 865 4924 5000
intro 5001
= 860 0
s 853
= 5004 0
spec 216 853 1100
subst 5005 857 858 1100 5006
= 860 177
refl 860
law 5009
subst 5008 855 853 1100 5010
subst 5003 5004 858 5007 5011
mp 861 5002 5012
intro 5013
= 857 0
+ 853 3375
= 5016 0
+ 4929 3445
= 5018 0
= 0 858
subst 5020 858 858 4997 4997
+ 852 3445
= 5022 4954
refl 5022
law 5024
subst 5023 3445 57 3446 5025
= 5018 3497
refl 5018
law 5028
subst 5027 4929 852 4964 5029
subst 5019 5022 858 5026 5030
subst 5019 858 858 5021 5031
+ 853 3420
+ 4929 5
= 5033 5034
spec 4977 1 4986
spec 5035 57 5036
subst 5017 5018 858 5032 5037
+ 853 0
= 857 5039
refl 857
law 5041
subst 5040 57 3375 3461 5042
= 857 215
refl 853
law 5045
subst 5044 853 853 5046 5042
subst 5015 857 5016 5043 5047
subst 5015 5016 858 5038 5048
mp 859 5014 5049
intro 5050
= 855 0
s 847
= 5053 0
spec 216 847 1100
subst 5054 851 853 1100 5055
= 855 177
refl 855
law 5058
subst 5057 849 847 1100 5059
subst 5052 5053 853 5056 5060
mp 856 5051 5061
intro 5062
= 851 0
+ 847 3375
= 5065 0
+ 563 1
* 218 5067
+ 5068 238
= 5069 0
+ 841 218
= 5071 0
* 218 567
+ 5073 1
= 5074 0
= 0 853
subst 5076 853 853 5046 5046
= 853 4954
subst 5078 1 1 1973 5046
= 5074 2
= 5073 232
refl 5073
law 5082
subst 5081 567 569 1100 5083
refl 5074
law 5085
subst 5080 5073 852 5084 5086
subst 5075 853 853 5079 5087
subst 5075 853 853 5077 5088
spec 236 563 1100
subst 5072 5074 853 5089 5090
+ 841 238
+ 841 0
= 5092 5093
refl 5092
law 5095
subst 5094 238 218 1457 5096
= 5069 3408
= 5068 232
spec 3 563 1100
refl 5068
law 5101
subst 5099 5067 563 5100 5102
refl 5069
law 5104
subst 5098 5068 841 5103 5105
subst 5070 5092 5071 5097 5106
subst 5070 5071 853 5091 5107
+ 847 3420
+ 5068 1061
= 5109 5110
+ 841 8
+ 5112 3420
+ 5068 11
= 5113 5114
all 5115
+ 5112 222
+ 563 20
* 218 5118
+ 5119 11
= 5117 5120
all 5121
all 5122
spec 230 563 1100
spec 5123 1 5124
spec 5116 57 5125
spec 5111 57 5126
subst 5066 5069 853 5108 5127
+ 847 0
= 851 5129
refl 851
law 5131
subst 5130 57 3375 3461 5132
= 851 215
refl 847
law 5135
subst 5134 847 847 5136 5132
subst 5064 851 5065 5133 5137
subst 5064 5065 853 5128 5138
mp 854 5063 5139
intro 5140
= 849 0
s 842
= 5143 0
spec 216 842 1100
subst 5144 846 847 1100 5145
= 849 177
refl 849
law 5148
subst 5147 844 842 1100 5149
subst 5142 5143 847 5146 5150
mp 850 5141 5151
intro 5152
= 846 0
+ 842 3375
= 5155 0
+ 5068 3445
= 5157 0
= 0 847
subst 5159 847 847 5136 5136
+ 841 3445
= 5161 5093
refl 5161
law 5163
subst 5162 3445 57 3446 5164
= 5157 3497
refl 5157
law 5167
subst 5166 5068 841 5103 5168
subst 5158 5161 847 5165 5169
subst 5158 847 847 5160 5170
+ 842 3420
+ 5068 5
= 5172 5173
spec 5116 1 5125
spec 5174 57 5175
subst 5156 5157 847 5171 5176
+ 842 0
= 846 5178
refl 846
law 5180
subst 5179 57 3375 3461 5181
= 846 215
refl 842
law 5184
subst 5183 842 842 5185 5181
subst 5154 846 5155 5182 5186
subst 5154 5155 847 5177 5187
mp 848 5153 5188
intro 5189
= 844 0
s 836
= 5192 0
spec 216 836 1100
subst 5193 840 842 1100 5194
= 844 177
refl 844
law 5197
subst 5196 838 836 1100 5198
subst 5191 5192 842 5195 5199
mp 845 5190 5200
intro 5201
= 840 0
+ 836 3375
= 5204 0
+ 558 1
* 218 5206
+ 5207 238
= 5208 0
+ 830 218
= 5210 0
* 218 562
+ 5212 1
= 5213 0
= 0 842
subst 5215 842 842 5185 5185
= 842 5093
subst 5217 1 1 1973 5185
= 5213 2
= 5212 232
refl 5212
law 5221
subst 5220 562 563 1100 5222
refl 5213
law 5224
subst 5219 5212 841 5223 5225
subst 5214 842 842 5218 5226
subst 5214 842 842 5216 5227
spec 236 558 1100
subst 5211 5213 842 5228 5229
+ 830 238
+ 830 0
= 5231 5232
refl 5231
law 5234
subst 5233 238 218 1457 5235
= 5208 3408
= 5207 232
spec 3 558 1100
refl 5207
law 5240
subst 5238 5206 558 5239 5241
refl 5208
law 5243
subst 5237 5207 830 5242 5244
subst 5209 5231 5210 5236 5245
subst 5209 5210 842 5230 5246
+ 836 3420
+ 5207 1061
= 5248 5249
+ 830 8
+ 5251 3420
+ 5207 11
= 5252 5253
all 5254
+ 5251 222
+ 558 20
* 218 5257
+ 5258 11
= 5256 5259
all 5260
all 5261
spec 230 558 1100
spec 5262 1 5263
spec 5255 57 5264
spec 5250 57 5265
subst 5205 5208 842 5247 5266
+ 836 0
= 840 5268
refl 840
law 5270
subst 5269 57 3375 3461 5271
= 840 215
refl 836
law 5274
subst 5273 836 836 5275 5271
subst 5203 840 5204 5272 5276
subst 5203 5204 842 5267 5277
mp 843 5202 5278
intro 5279
= 838 0
s 831
= 5282 0
spec 216 831 1100
subst 5283 835 836 1100 5284
= 838 177
refl 838
law 5287
subst 5286 833 831 1100 5288
subst 5281 5282 836 5285 5289
mp 839 5280 5290
intro 5291
= 835 0
+ 831 3375
= 5294 0
+ 5207 3445
= 5296 0
= 0 836
subst 5298 836 836 5275 5275
+ 830 3445
= 5300 5232
refl 5300
law 5302
subst 5301 3445 57 3446 5303
= 5296 3497
refl 5296
law 5306
subst 5305 5207 830 5242 5307
subst 5297 5300 836 5304 5308
subst 5297 836 836 5299 5309
+ 831 3420
+ 5207 5
= 5311 5312
spec 5255 1 5264
spec 5313 57 5314
subst 5295 5296 836 5310 5315
+ 831 0
= 835 5317
refl 835
law 5319
subst 5318 57 3375 3461 5320
= 835 215
refl 831
law 5323
subst 5322 831 831 5324 5320
subst 5293 835 5294 5321 5325
subst 5293 5294 836 5316 5326
mp 837 5292 5327
intro 5328
= 833 0
s 825
= 5331 0
spec 216 825 1100
subst 5332 829 831 1100 5333
= 833 177
refl 833
law 5336
subst 5335 827 825 1100 5337
subst 5330 5331 831 5334 5338
mp 834 5329 5339
intro 5340
= 829 0
+ 825 3375
= 5343 0
+ 552 1
* 218 5345
+ 5346 238
= 5347 0
+ 819 218
= 5349 0
* 218 556
+ 5351 1
= 5352 0
= 0 831
subst 5354 831 831 5324 5324
= 831 5232
subst 5356 1 1 1973 5324
= 5352 2
= 5351 232
refl 5351
law 5360
subst 5359 556 558 1100 5361
refl 5352
law 5363
subst 5358 5351 830 5362 5364
subst 5353 831 831 5357 5365
subst 5353 831 831 5355 5366
spec 236 552 1100
subst 5350 5352 831 5367 5368
+ 819 238
+ 819 0
= 5370 5371
refl 5370
law 5373
subst 5372 238 218 1457 5374
= 5347 3408
= 5346 232
spec 3 552 1100
refl 5346
law 5379
subst 5377 5345 552 5378 5380
refl 5347
law 5382
subst 5376 5346 819 5381 5383
subst 5348 5370 5349 5375 5384
subst 5348 5349 831 5369 5385
+ 825 3420
+ 5346 1061
= 5387 5388
+ 819 8
+ 5390 3420
+ 5346 11
= 5391 5392
all 5393
+ 5390 222
+ 552 20
* 218 5396
+ 5397 11
= 5395 5398
all 5399
all 5400
spec 230 552 1100
spec 5401 1 5402
spec 5394 57 5403
spec 5389 57 5404
subst 5344 5347 831 5386 5405
+ 825 0
= 829 5407
refl 829
law 5409
subst 5408 57 3375 3461 5410
= 829 215
refl 825
law 5413
subst 5412 825 825 5414 5410
subst 5342 829 5343 5411 5415
subst 5342 5343 831 5406 5416
mp 832 5341 5417
intro 5418
= 827 0
s 820
= 5421 0
spec 216 820 1100
subst 5422 824 825 1100 5423
= 827 177
refl 827
law 5426
subst 5425 822 820 1100 5427
subst 5420 5421 825 5424 5428
mp 828 5419 5429
intro 5430
= 824 0
+ 820 3375
= 5433 0
+ 5346 3445
= 5435 0
= 0 825
subst 5437 825 825 5414 5414
+ 819 3445
= 5439 5371
refl 5439
law 5441
subst 5440 3445 57 3446 5442
= 5435 3497
refl 5435
law 5445
subst 5444 5346 819 5381 5446
subst 5436 5439 825 5443 5447
subst 5436 825 825 5438 5448
+ 820 3420
+ 5346 5
= 5450 5451
spec 5394 1 5403
spec 5452 57 5453
subst 5434 5435 825 5449 5454
+ 820 0
= 824 5456
refl 824
law 5458
subst 5457 57 3375 3461 5459
= 824 215
refl 820
law 5462
subst 5461 820 820 5463 5459
subst 5432 824 5433 5460 5464
subst 5432 5433 825 5455 5465
mp 826 5431 5466
intro 5467
= 822 0
s 814
= 5470 0
spec 216 814 1100
subst 5471 818 820 1100 5472
= 822 177
refl 822
law 5475
subst 5474 816 814 1100 5476
subst 5469 5470 820 5473 5477
mp 823 5468 5478
intro 5479
= 818 0
+ 814 3375
= 5482 0
+ 547 1
* 218 5484
+ 5485 238
= 5486 0
+ 808 218
= 5488 0
* 218 551
+ 5490 1
= 5491 0
= 0 820
subst 5493 820 820 5463 5463
= 820 5371
subst 5495 1 1 1973 5463
= 5491 2
= 5490 232
refl 5490
law 5499
subst 5498 551 552 1100 5500
refl 5491
law 5502
subst 5497 5490 819 5501 5503
subst 5492 820 820 5496 5504
subst 5492 820 820 5494 5505
spec 236 547 1100
subst 5489 5491 820 5506 5507
+ 808 238
+ 808 0
= 5509 5510
refl 5509
law 5512
subst 5511 238 218 1457 5513
= 5486 3408
= 5485 232
spec 3 547 1100
refl 5485
law 5518
subst 5516 5484 547 5517 5519
refl 5486
law 5521
subst 5515 5485 808 5520 5522
subst 5487 5509 5488 5514 5523
subst 5487 5488 820 5508 5524
+ 814 3420
+ 5485 1061
= 5526 5527
+ 808 8
+ 5529 3420
+ 5485 11
= 5530 5531
all 5532
+ 5529 222
+ 547 20
* 218 5535
+ 5536 11
= 5534 5537
all 5538
all 5539
spec 230 547 1100
spec 5540 1 5541
spec 5533 57 5542
spec 5528 57 5543
subst 5483 5486 820 5525 5544
+ 814 0
= 818 5546
refl 818
law 5548
subst 5547 57 3375 3461 5549
= 818 215
refl 814
law 5552
subst 5551 814 814 5553 5549
subst 5481 818 5482 5550 5554
subst 5481 5482 820 5545 5555
mp 821 5480 5556
intro 5557
= 816 0
s 809
= 5560 0
spec 216 809 1100
subst 5561 813 814 1100 5562
= 816 177
refl 816
law 5565
subst 5564 811 809 1100 5566
subst 5559 5560 814 5563 5567
mp 817 5558 5568
intro 5569
= 813 0
+ 809 3375
= 5572 0
+ 5485 3445
= 5574 0
= 0 814
subst 5576 814 814 5553 5553
+ 808 3445
= 5578 5510
refl 5578
law 5580
subst 5579 3445 57 3446 5581
= 5574 3497
refl 5574
law 5584
subst 5583 5485 808 5520 5585
subst 5575 5578 814 5582 5586
subst 5575 814 814 5577 5587
+ 809 3420
+ 5485 5
= 5589 5590
spec 5533 1 5542
spec 5591 57 5592
subst 5573 5574 814 5588 5593
+ 809 0
= 813 5595
refl 813
law 5597
subst 5596 57 3375 3461 5598
= 813 215
refl 809
law 5601
subst 5600 809 809 5602 5598
subst 5571 813 5572 5599 5603
subst 5571 5572 814 5594 5604
mp 815 5570 5605
intro 5606
= 811 0
s 803
= 5609 0
spec 216 803 1100
subst 5610 807 809 1100 5611
= 811 177
refl 811
law 5614
subst 5613 805 803 1100 5615
subst 5608 5609 809 5612 5616
mp 812 5607 5617
intro 5618
= 807 0
+ 803 3375
= 5621 0
+ 541 1
* 218 5623
+ 5624 238
= 5625 0
+ 797 218
= 5627 0
* 218 545
+ 5629 1
= 5630 0
= 0 809
subst 5632 809 809 5602 5602
= 809 5510
subst 5634 1 1 1973 5602
= 5630 2
= 5629 232
refl 5629
law 5638
subst 5637 545 547 1100 5639
refl 5630
law 5641
subst 5636 5629 808 5640 5642
subst 5631 809 809 5635 5643
subst 5631 809 809 5633 5644
spec 236 541 1100
subst 5628 5630 809 5645 5646
+ 797 238
+ 797 0
= 5648 5649
refl 5648
law 5651
subst 5650 238 218 1457 5652
= 5625 3408
= 5624 232
spec 3 541 1100
refl 5624
law 5657
subst 5655 5623 541 5656 5658
refl 5625
law 5660
subst 5654 5624 797 5659 5661
subst 5626 5648 5627 5653 5662
subst 5626 5627 809 5647 5663
+ 803 3420
+ 5624 1061
= 5665 5666
+ 797 8
+ 5668 3420
+ 5624 11
= 5669 5670
all 5671
+ 5668 222
+ 541 20
* 218 5674
+ 5675 11
= 5673 5676
all 5677
all 5678
spec 230 541 1100
spec 5679 1 5680
spec 5672 57 5681
spec 5667 57 5682
subst 5622 5625 809 5664 5683
+ 803 0
= 807 5685
refl 807
law 5687
subst 5686 57 3375 3461 5688
= 807 215
refl 803
law 5691
subst 5690 803 803 5692 5688
subst 5620 807 5621 5689 5693
subst 5620 5621 809 5684 5694
mp 810 5619 5695
intro 5696
= 805 0
s 798
= 5699 0
spec 216 798 1100
subst 5700 802 803 1100 5701
= 805 177
refl 805
law 5704
subst 5703 800 798 1100 5705
subst 5698 5699 803 5702 5706
mp 806 5697 5707
intro 5708
= 802 0
+ 798 3375
= 5711 0
+ 5624 3445
= 5713 0
= 0 803
subst 5715 803 803 5692 5692
+ 797 3445
= 5717 5649
refl 5717
law 5719
subst 5718 3445 57 3446 5720
= 5713 3497
refl 5713
law 5723
subst 5722 5624 797 5659 5724
subst 5714 5717 803 5721 5725
subst 5714 803 803 5716 5726
+ 798 3420
+ 5624 5
= 5728 5729
spec 5672 1 5681
spec 5730 57 5731
subst 5712 5713 803 5727 5732
+ 798 0
= 802 5734
refl 802
law 5736
subst 5735 57 3375 3461 5737
= 802 215
refl 798
law 5740
subst 5739 798 798 5741 5737
subst 5710 802 5711 5738 5742
subst 5710 5711 803 5733 5743
mp 804 5709 5744
intro 5745
= 800 0
s 792
= 5748 0
spec 216 792 1100
subst 5749 796 798 1100 5750
= 800 177
refl 800
law 5753
subst 5752 794 792 1100 5754
subst 5747 5748 798 5751 5755
mp 801 5746 5756
intro 5757
= 796 0
+ 792 3375
= 5760 0
+ 536 1
* 218 5762
+ 5763 238
= 5764 0
+ 786 218
= 5766 0
* 218 540
+ 5768 1
= 5769 0
= 0 798
subst 5771 798 798 5741 5741
= 798 5649
subst 5773 1 1 1973 5741
= 5769 2
= 5768 232
refl 5768
law 5777
subst 5776 540 541 1100 5778
refl 5769
law 5780
subst 5775 5768 797 5779 5781
subst 5770 798 798 5774 5782
subst 5770 798 798 5772 5783
spec 236 536 1100
subst 5767 5769 798 5784 5785
+ 786 238
+ 786 0
= 5787 5788
refl 5787
law 5790
subst 5789 238 218 1457 5791
= 5764 3408
= 5763 232
spec 3 536 1100
refl 5763
law 5796
subst 5794 5762 536 5795 5797
refl 5764
law 5799
subst 5793 5763 786 5798 5800
subst 5765 5787 5766 5792 5801
subst 5765 5766 798 5786 5802
+ 792 3420
+ 5763 1061
= 5804 5805
+ 786 8
+ 5807 3420
+ 5763 11
= 5808 5809
all 5810
+ 5807 222
+ 536 20
* 218 5813
+ 5814 11
= 5812 5815
all 5816
all 5817
spec 230 536 1100
spec 5818 1 5819
spec 5811 57 5820
spec 5806 57 5821
subst 5761 5764 798 5803 5822
+ 792 0
= 796 5824
refl 796
law 5826
subst 5825 57 3375 3461 5827
= 796 215
refl 792
law 5830
subst 5829 792 792 5831 5827
subst 5759 796 5760 5828 5832
subst 5759 5760 798 5823 5833
mp 799 5758 5834
intro 5835
= 794 0
s 787
= 5838 0
spec 216 787 1100
subst 5839 791 792 1100 5840
= 794 177
refl 794
law 5843
subst 5842 789 787 1100 5844
subst 5837 5838 792 5841 5845
mp 795 5836 5846
intro 5847
= 791 0
+ 787 3375
= 5850 0
+ 5763 3445
= 5852 0
= 0 792
subst 5854 792 792 5831 5831
+ 786 3445
= 5856 5788
refl 5856
law 5858
subst 5857 3445 57 3446 5859
= 5852 3497
refl 5852
law 5862
subst 5861 5763 786 5798 5863
subst 5853 5856 792 5860 5864
subst 5853 792 792 5855 5865
+ 787 3420
+ 5763 5
= 5867 5868
spec 5811 1 5820
spec 5869 57 5870
subst 5851 5852 792 5866 5871
+ 787 0
= 791 5873
refl 791
law 5875
subst 5874 57 3375 3461 5876
= 791 215
refl 787
law 5879
subst 5878 787 787 5880 5876
subst 5849 791 5850 5877 5881
subst 5849 5850 792 5872 5882
mp 793 5848 5883
intro 5884
= 789 0
s 781
= 5887 0
spec 216 781 1100
subst 5888 785 787 1100 5889
= 789 177
refl 789
law 5892
subst 5891 783 781 1100 5893
subst 5886 5887 787 5890 5894
mp 790 5885 5895
intro 5896
= 785 0
+ 781 3375
= 5899 0
+ 530 1
* 218 5901
+ 5902 238
= 5903 0
+ 775 218
= 5905 0
* 218 534
+ 5907 1
= 5908 0
= 0 787
subst 5910 787 787 5880 5880
= 787 5788
subst 5912 1 1 1973 5880
= 5908 2
= 5907 232
refl 5907
law 5916
subst 5915 534 536 1100 5917
refl 5908
law 5919
subst 5914 5907 786 5918 5920
subst 5909 787 787 5913 5921
subst 5909 787 787 5911 5922
spec 236 530 1100
subst 5906 5908 787 5923 5924
+ 775 238
+ 775 0
= 5926 5927
refl 5926
law 5929
subst 5928 238 218 1457 5930
= 5903 3408
= 5902 232
spec 3 530 1100
refl 5902
law 5935
subst 5933 5901 530 5934 5936
refl 5903
law 5938
subst 5932 5902 775 5937 5939
subst 5904 5926 5905 5931 5940
subst 5904 5905 787 5925 5941
+ 781 3420
+ 5902 1061
= 5943 5944
+ 775 8
+ 5946 3420
+ 5902 11
= 5947 5948
all 5949
+ 5946 222
+ 530 20
* 218 5952
+ 5953 11
= 5951 5954
all 5955
all 5956
spec 230 530 1100
spec 5957 1 5958
spec 5950 57 5959
spec 5945 57 5960
subst 5900 5903 787 5942 5961
+ 781 0
= 785 5963
refl 785
law 5965
subst 5964 57 3375 3461 5966
= 785 215
refl 781
law 5969
subst 5968 781 781 5970 5966
subst 5898 785 5899 5967 5971
subst 5898 5899 787 5962 5972
mp 788 5897 5973
intro 5974
= 783 0
s 776
= 5977 0
spec 216 776 1100
subst 5978 780 781 1100 5979
= 783 177
refl 783
law 5982
subst 5981 778 776 1100 5983
subst 5976 5977 781 5980 5984
mp 784 5975 5985
intro 5986
= 780 0
+ 776 3375
= 5989 0
+ 5902 3445
= 5991 0
= 0 781
subst 5993 781 781 5970 5970
+ 775 3445
= 5995 5927
refl 5995
law 5997
subst 5996 3445 57 3446 5998
= 5991 3497
refl 5991
law 6001
subst 6000 5902 775 5937 6002
subst 5992 5995 781 5999 6003
subst 5992 781 781 5994 6004
+ 776 3420
+ 5902 5
= 6006 6007
spec 5950 1 5959
spec 6008 57 6009
subst 5990 5991 781 6005 6010
+ 776 0
= 780 6012
refl 780
law 6014
subst 6013 57 3375 3461 6015
= 780 215
refl 776
law 6018
subst 6017 776 776 6019 6015
subst 5988 780 5989 6016 6020
subst 5988 5989 781 6011 6021
mp 782 5987 6022
intro 6023
= 778 0
s 770
= 6026 0
spec 216 770 1100
subst 6027 774 776 1100 6028
= 778 177
refl 778
law 6031
subst 6030 772 770 1100 6032
subst 6025 6026 776 6029 6033
mp 779 6024 6034
intro 6035
= 774 0
+ 770 3375
= 6038 0
+ 525 1
* 218 6040
+ 6041 238
= 6042 0
+ 764 218
= 6044 0
* 218 529
+ 6046 1
= 6047 0
= 0 776
subst 6049 776 776 6019 6019
= 776 5927
subst 6051 1 1 1973 6019
= 6047 2
= 6046 232
refl 6046
law 6055
subst 6054 529 530 1100 6056
refl 6047
law 6058
subst 6053 6046 775 6057 6059
subst 6048 776 776 6052 6060
subst 6048 776 776 6050 6061
spec 236 525 1100
subst 6045 6047 776 6062 6063
+ 764 238
+ 764 0
= 6065 6066
refl 6065
law 6068
subst 6067 238 218 1457 6069
= 6042 3408
= 6041 232
spec 3 525 1100
refl 6041
law 6074
subst 6072 6040 525 6073 6075
refl 6042
law 6077
subst 6071 6041 764 6076 6078
subst 6043 6065 6044 6070 6079
subst 6043 6044 776 6064 6080
+ 770 3420
+ 6041 1061
= 6082 6083
+ 764 8
+ 6085 3420
+ 6041 11
= 6086 6087
all 6088
+ 6085 222
+ 525 20
* 218 6091
+ 6092 11
= 6090 6093
all 6094
all 6095
spec 230 525 1100
spec 6096 1 6097
spec 6089 57 6098
spec 6084 57 6099
subst 6039 6042 776 6081 6100
+ 770 0
= 774 6102
refl 774
law 6104
subst 6103 57 3375 3461 6105
= 774 215
refl 770
law 6108
subst 6107 770 770 6109 6105
subst 6037 774 6038 6106 6110
subst 6037 6038 776 6101 6111
mp 777 6036 6112
intro 6113
= 772 0
s 765
= 6116 0
spec 216 765 1100
subst 6117 769 770 1100 6118
= 772 177
refl 772
law 6121
subst 6120 767 765 1100 6122
subst 6115 6116 770 6119 6123
mp 773 6114 6124
intro 6125
= 769 0
+ 765 3375
= 6128 0
+ 6041 3445
= 6130 0
= 0 770
subst 6132 770 770 6109 6109
+ 764 3445
= 6134 6066
refl 6134
law 6136
subst 6135 3445 57 3446 6137
= 6130 3497
refl 6130
law 6140
subst 6139 6041 764 6076 6141
subst 6131 6134 770 6138 6142
subst 6131 770 770 6133 6143
+ 765 3420
+ 6041 5
= 6145 6146
spec 6089 1 6098
spec 6147 57 6148
subst 6129 6130 770 6144 6149
+ 765 0
= 769 6151
refl 769
law 6153
subst 6152 57 3375 3461 6154
= 769 215
refl 765
law 6157
subst 6156 765 765 6158 6154
subst 6127 769 6128 6155 6159
subst 6127 6128 770 6150 6160
mp 771 6126 6161
intro 6162
= 767 0
s 759
= 6165 0
spec 216 759 1100
subst 6166 763 765 1100 6167
= 767 177
refl 767
law 6170
subst 6169 761 759 1100 6171
subst 6164 6165 765 6168 6172
mp 768 6163 6173
intro 6174
= 763 0
+ 759 3375
= 6177 0
+ 519 1
* 218 6179
+ 6180 238
= 6181 0
+ 753 218
= 6183 0
* 218 523
+ 6185 1
= 6186 0
= 0 765
subst 6188 765 765 6158 6158
= 765 6066
subst 6190 1 1 1973 6158
= 6186 2
= 6185 232
refl 6185
law 6194
subst 6193 523 525 1100 6195
refl 6186
law 6197
subst 6192 6185 764 6196 6198
subst 6187 765 765 6191 6199
subst 6187 765 765 6189 6200
spec 236 519 1100
subst 6184 6186 765 6201 6202
+ 753 238
+ 753 0
= 6204 6205
refl 6204
law 6207
subst 6206 238 218 1457 6208
= 6181 3408
= 6180 232
spec 3 519 1100
refl 6180
law 6213
subst 6211 6179 519 6212 6214
refl 6181
law 6216
subst 6210 6180 753 6215 6217
subst 6182 6204 6183 6209 6218
subst 6182 6183 765 6203 6219
+ 759 3420
+ 6180 1061
= 6221 6222
+ 753 8
+ 6224 3420
+ 6180 11
= 6225 6226
all 6227
+ 6224 222
+ 519 20
* 218 6230
+ 6231 11
= 6229 6232
all 6233
all 6234
spec 230 519 1100
spec 6235 1 6236
spec 6228 57 6237
spec 6223 57 6238
subst 6178 6181 765 6220 6239
+ 759 0
= 763 6241
refl 763
law 6243
subst 6242 57 3375 3461 6244
= 763 215
refl 759
law 6247
subst 6246 759 759 6248 6244
subst 6176 763 6177 6245 6249
subst 6176 6177 765 6240 6250
mp 766 6175 6251
intro 6252
= 761 0
s 754
= 6255 0
spec 216 754 1100
subst 6256 758 759 1100 6257
= 761 177
refl 761
law 6260
subst 6259 756 754 1100 6261
subst 6254 6255 759 6258 6262
mp 762 6253 6263
intro 6264
= 758 0
+ 754 3375
= 6267 0
+ 6180 3445
= 6269 0
= 0 759
subst 6271 759 759 6248 6248
+ 753 3445
= 6273 6205
refl 6273
law 6275
subst 6274 3445 57 3446 6276
= 6269 3497
refl 6269
law 6279
subst 6278 6180 753 6215 6280
subst 6270 6273 759 6277 6281
subst 6270 759 759 6272 6282
+ 754 3420
+ 6180 5
= 6284 6285
spec 6228 1 6237
spec 6286 57 6287
subst 6268 6269 759 6283 6288
+ 754 0
= 758 6290
refl 758
law 6292
subst 6291 57 3375 3461 6293
= 758 215
refl 754
law 6296
subst 6295 754 754 6297 6293
subst 6266 758 6267 6294 6298
subst 6266 6267 759 6289 6299
mp 760 6265 6300
intro 6301
= 756 0
s 748
= 6304 0
spec 216 748 1100
subst 6305 752 754 1100 6306
= 756 177
refl 756
law 6309
subst 6308 750 748 1100 6310
subst 6303 6304 754 6307 6311
mp 757 6302 6312
intro 6313
= 752 0
+ 748 3375
= 6316 0
+ 514 1
* 218 6318
+ 6319 238
= 6320 0
+ 742 218
= 6322 0
* 218 518
+ 6324 1
= 6325 0
= 0 754
subst 6327 754 754 6297 6297
= 754 6205
subst 6329 1 1 1973 6297
= 6325 2
= 6324 232
refl 6324
law 6333
subst 6332 518 519 1100 6334
refl 6325
law 6336
subst 6331 6324 753 6335 6337
subst 6326 754 754 6330 6338
subst 6326 754 754 6328 6339
spec 236 514 1100
subst 6323 6325 754 6340 6341
+ 742 238
+ 742 0
= 6343 6344
refl 6343
law 6346
subst 6345 238 218 1457 6347
= 6320 3408
= 6319 232
spec 3 514 1100
refl 6319
law 6352
subst 6350 6318 514 6351 6353
refl 6320
law 6355
subst 6349 6319 742 6354 6356
subst 6321 6343 6322 6348 6357
subst 6321 6322 754 6342 6358
+ 748 3420
+ 6319 1061
= 6360 6361
+ 742 8
+ 6363 3420
+ 6319 11
= 6364 6365
all 6366
+ 6363 222
+ 514 20
* 218 6369
+ 6370 11
= 6368 6371
all 6372
all 6373
spec 230 514 1100
spec 6374 1 6375
spec 6367 57 6376
spec 6362 57 6377
subst 6317 6320 754 6359 6378
+ 748 0
= 752 6380
refl 752
law 6382
subst 6381 57 3375 3461 6383
= 752 215
refl 748
law 6386
subst 6385 748 748 6387 6383
subst 6315 752 6316 6384 6388
subst 6315 6316 754 6379 6389
mp 755 6314 6390
intro 6391
= 750 0
s 743
= 6394 0
spec 216 743 1100
subst 6395 747 748 1100 6396
= 750 177
refl 750
law 6399
subst 6398 745 743 1100 6400
subst 6393 6394 748 6397 6401
mp 751 6392 6402
intro 6403
= 747 0
+ 743 3375
= 6406 0
+ 6319 3445
= 6408 0
= 0 748
subst 6410 748 748 6387 6387
+ 742 3445
= 6412 6344
refl 6412
law 6414
subst 6413 3445 57 3446 6415
= 6408 3497
refl 6408
law 6418
subst 6417 6319 742 6354 6419
subst 6409 6412 748 6416 6420
subst 6409 748 748 6411 6421
+ 743 3420
+ 6319 5
= 6423 6424
spec 6367 1 6376
spec 6425 57 6426
subst 6407 6408 748 6422 6427
+ 743 0
= 747 6429
refl 747
law 6431
subst 6430 57 3375 3461 6432
= 747 215
refl 743
law 6435
subst 6434 743 743 6436 6432
subst 6405 747 6406 6433 6437
subst 6405 6406 748 6428 6438
mp 749 6404 6439
intro 6440
= 745 0
s 737
= 6443 0
spec 216 737 1100
subst 6444 741 743 1100 6445
= 745 177
refl 745
law 6448
subst 6447 739 737 1100 6449
subst 6442 6443 743 6446 6450
mp 746 6441 6451
intro 6452
= 741 0
+ 737 3375
= 6455 0
+ 508 1
* 218 6457
+ 6458 238
= 6459 0
+ 731 218
= 6461 0
* 218 512
+ 6463 1
= 6464 0
= 0 743
subst 6466 743 743 6436 6436
= 743 6344
subst 6468 1 1 1973 6436
= 6464 2
= 6463 232
refl 6463
law 6472
subst 6471 512 514 1100 6473
refl 6464
law 6475
subst 6470 6463 742 6474 6476
subst 6465 743 743 6469 6477
subst 6465 743 743 6467 6478
spec 236 508 1100
subst 6462 6464 743 6479 6480
+ 731 238
+ 731 0
= 6482 6483
refl 6482
law 6485
subst 6484 238 218 1457 6486
= 6459 3408
= 6458 232
spec 3 508 1100
refl 6458
law 6491
subst 6489 6457 508 6490 6492
refl 6459
law 6494
subst 6488 6458 731 6493 6495
subst 6460 6482 6461 6487 6496
subst 6460 6461 743 6481 6497
+ 737 3420
+ 6458 1061
= 6499 6500
+ 731 8
+ 6502 3420
+ 6458 11
= 6503 6504
all 6505
+ 6502 222
+ 508 20
* 218 6508
+ 6509 11
= 6507 6510
all 6511
all 6512
spec 230 508 1100
spec 6513 1 6514
spec 6506 57 6515
spec 6501 57 6516
subst 6456 6459 743 6498 6517
+ 737 0
= 741 6519
refl 741
law 6521
subst 6520 57 3375 3461 6522
= 741 215
refl 737
law 6525
subst 6524 737 737 6526 6522
subst 6454 741 6455 6523 6527
subst 6454 6455 743 6518 6528
mp 744 6453 6529
intro 6530
= 739 0
s 732
= 6533 0
spec 216 732 1100
subst 6534 736 737 1100 6535
= 739 177
refl 739
law 6538
subst 6537 734 732 1100 6539
subst 6532 6533 737 6536 6540
mp 740 6531 6541
intro 6542
= 736 0
+ 732 3375
= 6545 0
+ 6458 3445
= 6547 0
= 0 737
subst 6549 737 737 6526 6526
+ 731 3445
= 6551 6483
refl 6551
law 6553
subst 6552 3445 57 3446 6554
= 6547 3497
refl 6547
law 6557
subst 6556 6458 731 6493 6558
subst 6548 6551 737 6555 6559
subst 6548 737 737 6550 6560
+ 732 3420
+ 6458 5
= 6562 6563
spec 6506 1 6515
spec 6564 57 6565
subst 6546 6547 737 6561 6566
+ 732 0
= 736 6568
refl 736
law 6570
subst 6569 57 3375 3461 6571
= 736 215
refl 732
law 6574
subst 6573 732 732 6575 6571
subst 6544 736 6545 6572 6576
subst 6544 6545 737 6567 6577
mp 738 6543 6578
intro 6579
= 734 0
s 726
= 6582 0
spec 216 726 1100
subst 6583 730 732 1100 6584
= 734 177
refl 734
law 6587
subst 6586 728 726 1100 6588
subst 6581 6582 732 6585 6589
mp 735 6580 6590
intro 6591
= 730 0
+ 726 3375
= 6594 0
+ 503 1
* 218 6596
+ 6597 238
= 6598 0
+ 720 218
= 6600 0
* 218 507
+ 6602 1
= 6603 0
= 0 732
subst 6605 732 732 6575 6575
= 732 6483
subst 6607 1 1 1973 6575
= 6603 2
= 6602 232
refl 6602
law 6611
subst 6610 507 508 1100 6612
refl 6603
law 6614
subst 6609 6602 731 6613 6615
subst 6604 732 732 6608 6616
subst 6604 732 732 6606 6617
spec 236 503 1100
subst 6601 6603 732 6618 6619
+ 720 238
+ 720 0
= 6621 6622
refl 6621
law 6624
subst 6623 238 218 1457 6625
= 6598 3408
= 6597 232
spec 3 503 1100
refl 6597
law 6630
subst 6628 6596 503 6629 6631
refl 6598
law 6633
subst 6627 6597 720 6632 6634
subst 6599 6621 6600 6626 6635
subst 6599 6600 732 6620 6636
+ 726 3420
+ 6597 1061
= 6638 6639
+ 720 8
+ 6641 3420
+ 6597 11
= 6642 6643
all 6644
+ 6641 222
+ 503 20
* 218 6647
+ 6648 11
= 6646 6649
all 6650
all 6651
spec 230 503 1100
spec 6652 1 6653
spec 6645 57 6654
spec 6640 57 6655
subst 6595 6598 732 6637 6656
+ 726 0
= 730 6658
refl 730
law 6660
subst 6659 57 3375 3461 6661
= 730 215
refl 726
law 6664
subst 6663 726 726 6665 6661
subst 6593 730 6594 6662 6666
subst 6593 6594 732 6657 6667
mp 733 6592 6668
intro 6669
= 728 0
s 721
= 6672 0
spec 216 721 1100
subst 6673 725 726 1100 6674
= 728 177
refl 728
law 6677
subst 6676 723 721 1100 6678
subst 6671 6672 726 6675 6679
mp 729 6670 6680
intro 6681
= 725 0
+ 721 3375
= 6684 0
+ 6597 3445
= 6686 0
= 0 726
subst 6688 726 726 6665 6665
+ 720 3445
= 6690 6622
refl 6690
law 6692
subst 6691 3445 57 3446 6693
= 6686 3497
refl 6686
law 6696
subst 6695 6597 720 6632 6697
subst 6687 6690 726 6694 6698
subst 6687 726 726 6689 6699
+ 721 3420
+ 6597 5
= 6701 6702
spec 6645 1 6654
spec 6703 57 6704
subst 6685 6686 726 6700 6705
+ 721 0
= 725 6707
refl 725
law 6709
subst 6708 57 3375 3461 6710
= 725 215
refl 721
law 6713
subst 6712 721 721 6714 6710
subst 6683 725 6684 6711 6715
subst 6683 6684 726 6706 6716
mp 727 6682 6717
intro 6718
= 723 0
s 715
= 6721 0
spec 216 715 1100
subst 6722 719 721 1100 6723
= 723 177
refl 723
law 6726
subst 6725 717 715 1100 6727
subst 6720 6721 721 6724 6728
mp 724 6719 6729
intro 6730
= 719 0
+ 715 3375
= 6733 0
+ 497 1
* 218 6735
+ 6736 238
= 6737 0
+ 709 218
= 6739 0
* 218 501
+ 6741 1
= 6742 0
= 0 721
subst 6744 721 721 6714 6714
= 721 6622
subst 6746 1 1 1973 6714
= 6742 2
= 6741 232
refl 6741
law 6750
subst 6749 501 503 1100 6751
refl 6742
law 6753
subst 6748 6741 720 6752 6754
subst 6743 721 721 6747 6755
subst 6743 721 721 6745 6756
spec 236 497 1100
subst 6740 6742 721 6757 6758
+ 709 238
+ 709 0
= 6760 6761
refl 6760
law 6763
subst 6762 238 218 1457 6764
= 6737 3408
= 6736 232
spec 3 497 1100
refl 6736
law 6769
subst 6767 6735 497 6768 6770
refl 6737
law 6772
subst 6766 6736 709 6771 6773
subst 6738 6760 6739 6765 6774
subst 6738 6739 721 6759 6775
+ 715 3420
+ 6736 1061
= 6777 6778
+ 709 8
+ 6780 3420
+ 6736 11
= 6781 6782
all 6783
+ 6780 222
+ 497 20
* 218 6786
+ 6787 11
= 6785 6788
all 6789
all 6790
spec 230 497 1100
spec 6791 1 6792
spec 6784 57 6793
spec 6779 57 6794
subst 6734 6737 721 6776 6795
+ 715 0
= 719 6797
refl 719
law 6799
subst 6798 57 3375 3461 6800
= 719 215
refl 715
law 6803
subst 6802 715 715 6804 6800
subst 6732 719 6733 6801 6805
subst 6732 6733 721 6796 6806
mp 722 6731 6807
intro 6808
= 717 0
s 710
= 6811 0
spec 216 710 1100
subst 6812 714 715 1100 6813
= 717 177
refl 717
law 6816
subst 6815 712 710 1100 6817
subst 6810 6811 715 6814 6818
mp 718 6809 6819
intro 6820
= 714 0
+ 710 3375
= 6823 0
+ 6736 3445
= 6825 0
= 0 715
subst 6827 715 715 6804 6804
+ 709 3445
= 6829 6761
refl 6829
law 6831
subst 6830 3445 57 3446 6832
= 6825 3497
refl 6825
law 6835
subst 6834 6736 709 6771 6836
subst 6826 6829 715 6833 6837
subst 6826 715 715 6828 6838
+ 710 3420
+ 6736 5
= 6840 6841
spec 6784 1 6793
spec 6842 57 6843
subst 6824 6825 715 6839 6844
+ 710 0
= 714 6846
refl 714
law 6848
subst 6847 57 3375 3461 6849
= 714 215
refl 710
law 6852
subst 6851 710 710 6853 6849
subst 6822 714 6823 6850 6854
subst 6822 6823 715 6845 6855
mp 716 6821 6856
intro 6857
= 712 0
s 704
= 6860 0
spec 216 704 1100
subst 6861 708 710 1100 6862
= 712 177
refl 712
law 6865
subst 6864 706 704 1100 6866
subst 6859 6860 710 6863 6867
mp 713 6858 6868
intro 6869
= 708 0
+ 704 3375
= 6872 0
+ 492 1
* 218 6874
+ 6875 238
= 6876 0
+ 698 218
= 6878 0
* 218 496
+ 6880 1
= 6881 0
= 0 710
subst 6883 710 710 6853 6853
= 710 6761
subst 6885 1 1 1973 6853
= 6881 2
= 6880 232
refl 6880
law 6889
subst 6888 496 497 1100 6890
refl 6881
law 6892
subst 6887 6880 709 6891 6893
subst 6882 710 710 6886 6894
subst 6882 710 710 6884 6895
spec 236 492 1100
subst 6879 6881 710 6896 6897
+ 698 238
+ 698 0
= 6899 6900
refl 6899
law 6902
subst 6901 238 218 1457 6903
= 6876 3408
= 6875 232
spec 3 492 1100
refl 6875
law 6908
subst 6906 6874 492 6907 6909
refl 6876
law 6911
subst 6905 6875 698 6910 6912
subst 6877 6899 6878 6904 6913
subst 6877 6878 710 6898 6914
+ 704 3420
+ 6875 1061
= 6916 6917
+ 698 8
+ 6919 3420
+ 6875 11
= 6920 6921
all 6922
+ 6919 222
+ 492 20
* 218 6925
+ 6926 11
= 6924 6927
all 6928
all 6929
spec 230 492 1100
spec 6930 1 6931
spec 6923 57 6932
spec 6918 57 6933
subst 6873 6876 710 6915 6934
+ 704 0
= 708 6936
refl 708
law 6938
subst 6937 57 3375 3461 6939
= 708 215
refl 704
law 6942
subst 6941 704 704 6943 6939
subst 6871 708 6872 6940 6944
subst 6871 6872 710 6935 6945
mp 711 6870 6946
intro 6947
= 706 0
s 699
= 6950 0
spec 216 699 1100
subst 6951 703 704 1100 6952
= 706 177
refl 706
law 6955
subst 6954 701 699 1100 6956
subst 6949 6950 704 6953 6957
mp 707 6948 6958
intro 6959
= 703 0
+ 699 3375
= 6962 0
+ 6875 3445
= 6964 0
= 0 704
subst 6966 704 704 6943 6943
+ 698 3445
= 6968 6900
refl 6968
law 6970
subst 6969 3445 57 3446 6971
= 6964 3497
refl 6964
law 6974
subst 6973 6875 698 6910 6975
subst 6965 6968 704 6972 6976
subst 6965 704 704 6967 6977
+ 699 3420
+ 6875 5
= 6979 6980
spec 6923 1 6932
spec 6981 57 6982
subst 6963 6964 704 6978 6983
+ 699 0
= 703 6985
refl 703
law 6987
subst 6986 57 3375 3461 6988
= 703 215
refl 699
law 6991
subst 6990 699 699 6992 6988
subst 6961 703 6962 6989 6993
subst 6961 6962 704 6984 6994
mp 705 6960 6995
intro 6996
= 701 0
s 693
= 6999 0
spec 216 693 1100
subst 7000 697 699 1100 7001
= 701 177
refl 701
law 7004
subst 7003 695 693 1100 7005
subst 6998 6999 699 7002 7006
mp 702 6997 7007
intro 7008
= 697 0
+ 693 3375
= 7011 0
+ 486 1
* 218 7013
+ 7014 238
= 7015 0
+ 687 218
= 7017 0
* 218 490
+ 7019 1
= 7020 0
= 0 699
subst 7022 699 699 6992 6992
= 699 6900
subst 7024 1 1 1973 6992
= 7020 2
= 7019 232
refl 7019
law 7028
subst 7027 490 492 1100 7029
refl 7020
law 7031
subst 7026 7019 698 7030 7032
subst 7021 699 699 7025 7033
subst 7021 699 699 7023 7034
spec 236 486 1100
subst 7018 7020 699 7035 7036
+ 687 238
+ 687 0
= 7038 7039
refl 7038
law 7041
subst 7040 238 218 1457 7042
= 7015 3408
= 7014 232
spec 3 486 1100
refl 7014
law 7047
subst 7045 7013 486 7046 7048
refl 7015
law 7050
subst 7044 7014 687 7049 7051
subst 7016 7038 7017 7043 7052
subst 7016 7017 699 7037 7053
+ 693 3420
+ 7014 1061
= 7055 7056
+ 687 8
+ 7058 3420
+ 7014 11
= 7059 7060
all 7061
+ 7058 222
+ 486 20
* 218 7064
+ 7065 11
= 7063 7066
all 7067
all 7068
spec 230 486 1100
spec 7069 1 7070
spec 7062 57 7071
spec 7057 57 7072
subst 7012 7015 699 7054 7073
+ 693 0
= 697 7075
refl 697
law 7077
subst 7076 57 3375 3461 7078
= 697 215
refl 693
law 7081
subst 7080 693 693 7082 7078
subst 7010 697 7011 7079 7083
subst 7010 7011 699 7074 7084
mp 700 7009 7085
intro 7086
= 695 0
s 688
= 7089 0
spec 216 688 1100
subst 7090 692 693 1100 7091
= 695 177
refl 695
law 7094
subst 7093 690 688 1100 7095
subst 7088 7089 693 7092 7096
mp 696 7087 7097
intro 7098
= 692 0
+ 688 3375
= 7101 0
+ 7014 3445
= 7103 0
= 0 693
subst 7105 693 693 7082 7082
+ 687 3445
= 7107 7039
refl 7107
law 7109
subst 7108 3445 57 3446 7110
= 7103 3497
refl 7103
law 7113
subst 7112 7014 687 7049 7114
subst 7104 7107 693 7111 7115
subst 7104 693 693 7106 7116
+ 688 3420
+ 7014 5
= 7118 7119
spec 7062 1 7071
spec 7120 57 7121
subst 7102 7103 693 7117 7122
+ 688 0
= 692 7124
refl 692
law 7126
subst 7125 57 3375 3461 7127
= 692 215
refl 688
law 7130
subst 7129 688 688 7131 7127
subst 7100 692 7101 7128 7132
subst 7100 7101 693 7123 7133
mp 694 7099 7134
intro 7135
= 690 0
s 682
= 7138 0
spec 216 682 1100
subst 7139 686 688 1100 7140
= 690 177
refl 690
law 7143
subst 7142 684 682 1100 7144
subst 7137 7138 688 7141 7145
mp 691 7136 7146
intro 7147
= 686 0
+ 682 3375
= 7150 0
+ 481 1
* 218 7152
+ 7153 238
= 7154 0
+ 676 218
= 7156 0
* 218 485
+ 7158 1
= 7159 0
= 0 688
subst 7161 688 688 7131 7131
= 688 7039
subst 7163 1 1 1973 7131
= 7159 2
= 7158 232
refl 7158
law 7167
subst 7166 485 486 1100 7168
refl 7159
law 7170
subst 7165 7158 687 7169 7171
subst 7160 688 688 7164 7172
subst 7160 688 688 7162 7173
spec 236 481 1100
subst 7157 7159 688 7174 7175
+ 676 238
+ 676 0
= 7177 7178
refl 7177
law 7180
subst 7179 238 218 1457 7181
= 7154 3408
= 7153 232
spec 3 481 1100
refl 7153
law 7186
subst 7184 7152 481 7185 7187
refl 7154
law 7189
subst 7183 7153 676 7188 7190
subst 7155 7177 7156 7182 7191
subst 7155 7156 688 7176 7192
+ 682 3420
+ 7153 1061
= 7194 7195
+ 676 8
+ 7197 3420
+ 7153 11
= 7198 7199
all 7200
+ 7197 222
+ 481 20
* 218 7203
+ 7204 11
= 7202 7205
all 7206
all 7207
spec 230 481 1100
spec 7208 1 7209
spec 7201 57 7210
spec 7196 57 7211
subst 7151 7154 688 7193 7212
+ 682 0
= 686 7214
refl 686
law 7216
subst 7215 57 3375 3461 7217
= 686 215
refl 682
law 7220
subst 7219 682 682 7221 7217
subst 7149 686 7150 7218 7222
subst 7149 7150 688 7213 7223
mp 689 7148 7224
intro 7225
= 684 0
s 677
= 7228 0
spec 216 677 1100
subst 7229 681 682 1100 7230
= 684 177
refl 684
law 7233
subst 7232 679 677 1100 7234
subst 7227 7228 682 7231 7235
mp 685 7226 7236
intro 7237
= 681 0
+ 677 3375
= 7240 0
+ 7153 3445
= 7242 0
= 0 682
subst 7244 682 682 7221 7221
+ 676 3445
= 7246 7178
refl 7246
law 7248
subst 7247 3445 57 3446 7249
= 7242 3497
refl 7242
law 7252
subst 7251 7153 676 7188 7253
subst 7243 7246 682 7250 7254
subst 7243 682 682 7245 7255
+ 677 3420
+ 7153 5
= 7257 7258
spec 7201 1 7210
spec 7259 57 7260
subst 7241 7242 682 7256 7261
+ 677 0
= 681 7263
refl 681
law 7265
subst 7264 57 3375 3461 7266
= 681 215
refl 677
law 7269
subst 7268 677 677 7270 7266
subst 7239 681 7240 7267 7271
subst 7239 7240 682 7262 7272
mp 683 7238 7273
intro 7274
= 679 0
s 671
= 7277 0
spec 216 671 1100
subst 7278 675 677 1100 7279
= 679 177
refl 679
law 7282
subst 7281 673 671 1100 7283
subst 7276 7277 677 7280 7284
mp 680 7275 7285
intro 7286
= 675 0
+ 671 3375
= 7289 0
+ 475 1
* 218 7291
+ 7292 238
= 7293 0
+ 665 218
= 7295 0
* 218 479
+ 7297 1
= 7298 0
= 0 677
subst 7300 677 677 7270 7270
= 677 7178
subst 7302 1 1 1973 7270
= 7298 2
= 7297 232
refl 7297
law 7306
subst 7305 479 481 1100 7307
refl 7298
law 7309
subst 7304 7297 676 7308 7310
subst 7299 677 677 7303 7311
subst 7299 677 677 7301 7312
spec 236 475 1100
subst 7296 7298 677 7313 7314
+ 665 238
+ 665 0
= 7316 7317
refl 7316
law 7319
subst 7318 238 218 1457 7320
= 7293 3408
= 7292 232
spec 3 475 1100
refl 7292
law 7325
subst 7323 7291 475 7324 7326
refl 7293
law 7328
subst 7322 7292 665 7327 7329
subst 7294 7316 7295 7321 7330
subst 7294 7295 677 7315 7331
+ 671 3420
+ 7292 1061
= 7333 7334
+ 665 8
+ 7336 3420
+ 7292 11
= 7337 7338
all 7339
+ 7336 222
+ 475 20
* 218 7342
+ 7343 11
= 7341 7344
all 7345
all 7346
spec 230 475 1100
spec 7347 1 7348
spec 7340 57 7349
spec 7335 57 7350
subst 7290 7293 677 7332 7351
+ 671 0
= 675 7353
refl 675
law 7355
subst 7354 57 3375 3461 7356
= 675 215
refl 671
law 7359
subst 7358 671 671 7360 7356
subst 7288 675 7289 7357 7361
subst 7288 7289 677 7352 7362
mp 678 7287 7363
intro 7364
= 673 0
s 666
= 7367 0
spec 216 666 1100
subst 7368 670 671 1100 7369
= 673 177
refl 673
law 7372
subst 7371 668 666 1100 7373
subst 7366 7367 671 7370 7374
mp 674 7365 7375
intro 7376
= 670 0
+ 666 3375
= 7379 0
+ 7292 3445
= 7381 0
= 0 671
subst 7383 671 671 7360 7360
+ 665 3445
= 7385 7317
refl 7385
law 7387
subst 7386 3445 57 3446 7388
= 7381 3497
refl 7381
law 7391
subst 7390 7292 665 7327 7392
subst 7382 7385 671 7389 7393
subst 7382 671 671 7384 7394
+ 666 3420
+ 7292 5
= 7396 7397
spec 7340 1 7349
spec 7398 57 7399
subst 7380 7381 671 7395 7400
+ 666 0
= 670 7402
refl 670
law 7404
subst 7403 57 3375 3461 7405
= 670 215
refl 666
law 7408
subst 7407 666 666 7409 7405
subst 7378 670 7379 7406 7410
subst 7378 7379 671 7401 7411
mp 672 7377 7412
intro 7413
= 668 0
s 660
= 7416 0
spec 216 660 1100
subst 7417 664 666 1100 7418
= 668 177
refl 668
law 7421
subst 7420 662 660 1100 7422
subst 7415 7416 666 7419 7423
mp 669 7414 7424
intro 7425
= 664 0
+ 660 3375
= 7428 0
+ 470 1
* 218 7430
+ 7431 238
= 7432 0
+ 654 218
= 7434 0
* 218 474
+ 7436 1
= 7437 0
= 0 666
subst 7439 666 666 7409 7409
= 666 7317
subst 7441 1 1 1973 7409
= 7437 2
= 7436 232
refl 7436
law 7445
subst 7444 474 475 1100 7446
refl 7437
law 7448
subst 7443 7436 665 7447 7449
subst 7438 666 666 7442 7450
subst 7438 666 666 7440 7451
spec 236 470 1100
subst 7435 7437 666 7452 7453
+ 654 238
+ 654 0
= 7455 7456
refl 7455
law 7458
subst 7457 238 218 1457 7459
= 7432 3408
= 7431 232
spec 3 470 1100
refl 7431
law 7464
subst 7462 7430 470 7463 7465
refl 7432
law 7467
subst 7461 7431 654 7466 7468
subst 7433 7455 7434 7460 7469
subst 7433 7434 666 7454 7470
+ 660 3420
+ 7431 1061
= 7472 7473
+ 654 8
+ 7475 3420
+ 7431 11
= 7476 7477
all 7478
+ 7475 222
+ 470 20
* 218 7481
+ 7482 11
= 7480 7483
all 7484
all 7485
spec 230 470 1100
spec 7486 1 7487
spec 7479 57 7488
spec 7474 57 7489
subst 7429 7432 666 7471 7490
+ 660 0
= 664 7492
refl 664
law 7494
subst 7493 57 3375 3461 7495
= 664 215
refl 660
law 7498
subst 7497 660 660 7499 7495
subst 7427 664 7428 7496 7500
subst 7427 7428 666 7491 7501
mp 667 7426 7502
intro 7503
= 662 0
s 655
= 7506 0
spec 216 655 1100
subst 7507 659 660 1100 7508
= 662 177
refl 662
law 7511
subst 7510 657 655 1100 7512
subst 7505 7506 660 7509 7513
mp 663 7504 7514
intro 7515
= 659 0
+ 655 3375
= 7518 0
+ 7431 3445
= 7520 0
= 0 660
subst 7522 660 660 7499 7499
+ 654 3445
= 7524 7456
refl 7524
law 7526
subst 7525 3445 57 3446 7527
= 7520 3497
refl 7520
law 7530
subst 7529 7431 654 7466 7531
subst 7521 7524 660 7528 7532
subst 7521 660 660 7523 7533
+ 655 3420
+ 7431 5
= 7535 7536
spec 7479 1 7488
spec 7537 57 7538
subst 7519 7520 660 7534 7539
+ 655 0
= 659 7541
refl 659
law 7543
subst 7542 57 3375 3461 7544
= 659 215
refl 655
law 7547
subst 7546 655 655 7548 7544
subst 7517 659 7518 7545 7549
subst 7517 7518 660 7540 7550
mp 661 7516 7551
intro 7552
= 657 0
s 649
= 7555 0
spec 216 649 1100
subst 7556 653 655 1100 7557
= 657 177
refl 657
law 7560
subst 7559 651 649 1100 7561
subst 7554 7555 655 7558 7562
mp 658 7553 7563
intro 7564
= 653 0
+ 649 3375
= 7567 0
+ 464 1
* 218 7569
+ 7570 238
= 7571 0
+ 643 218
= 7573 0
* 218 468
+ 7575 1
= 7576 0
= 0 655
subst 7578 655 655 7548 7548
= 655 7456
subst 7580 1 1 1973 7548
= 7576 2
= 7575 232
refl 7575
law 7584
subst 7583 468 470 1100 7585
refl 7576
law 7587
subst 7582 7575 654 7586 7588
subst 7577 655 655 7581 7589
subst 7577 655 655 7579 7590
spec 236 464 1100
subst 7574 7576 655 7591 7592
+ 643 238
+ 643 0
= 7594 7595
refl 7594
law 7597
subst 7596 238 218 1457 7598
= 7571 3408
= 7570 232
spec 3 464 1100
refl 7570
law 7603
subst 7601 7569 464 7602 7604
refl 7571
law 7606
subst 7600 7570 643 7605 7607
subst 7572 7594 7573 7599 7608
subst 7572 7573 655 7593 7609
+ 649 3420
+ 7570 1061
= 7611 7612
+ 643 8
+ 7614 3420
+ 7570 11
= 7615 7616
all 7617
+ 7614 222
+ 464 20
* 218 7620
+ 7621 11
= 7619 7622
all 7623
all 7624
spec 230 464 1100
spec 7625 1 7626
spec 7618 57 7627
spec 7613 57 7628
subst 7568 7571 655 7610 7629
+ 649 0
= 653 7631
refl 653
law 7633
subst 7632 57 3375 3461 7634
= 653 215
refl 649
law 7637
subst 7636 649 649 7638 7634
subst 7566 653 7567 7635 7639
subst 7566 7567 655 7630 7640
mp 656 7565 7641
intro 7642
= 651 0
s 644
= 7645 0
spec 216 644 1100
subst 7646 648 649 1100 7647
= 651 177
refl 651
law 7650
subst 7649 646 644 1100 7651
subst 7644 7645 649 7648 7652
mp 652 7643 7653
intro 7654
= 648 0
+ 644 3375
= 7657 0
+ 7570 3445
= 7659 0
= 0 649
subst 7661 649 649 7638 7638
+ 643 3445
= 7663 7595
refl 7663
law 7665
subst 7664 3445 57 3446 7666
= 7659 3497
refl 7659
law 7669
subst 7668 7570 643 7605 7670
subst 7660 7663 649 7667 7671
subst 7660 649 649 7662 7672
+ 644 3420
+ 7570 5
= 7674 7675
spec 7618 1 7627
spec 7676 57 7677
subst 7658 7659 649 7673 7678
+ 644 0
= 648 7680
refl 648
law 7682
subst 7681 57 3375 3461 7683
= 648 215
refl 644
law 7686
subst 7685 644 644 7687 7683
subst 7656 648 7657 7684 7688
subst 7656 7657 649 7679 7689
mp 650 7655 7690
intro 7691
= 646 0
s 638
= 7694 0
spec 216 638 1100
subst 7695 642 644 1100 7696
= 646 177
refl 646
law 7699
subst 7698 640 638 1100 7700
subst 7693 7694 644 7697 7701
mp 647 7692 7702
intro 7703
= 642 0
+ 638 3375
= 7706 0
* 218 2532
+ 7708 238
= 7709 0
+ 334 218
= 7711 0
* 218 463
+ 7713 1
= 7714 0
= 0 644
subst 7716 644 644 7687 7687
= 644 7595
subst 7718 1 1 1973 7687
= 7714 2
= 7713 232
refl 7713
law 7722
subst 7721 463 464 1100 7723
refl 7714
law 7725
subst 7720 7713 643 7724 7726
subst 7715 644 644 7719 7727
subst 7715 644 644 7717 7728
spec 236 331 1100
subst 7712 7714 644 7729 7730
+ 334 238
= 7732 2461
refl 7732
law 7734
subst 7733 238 218 1457 7735
= 7709 3408
= 7708 232
refl 7708
law 7739
subst 7738 2532 331 2533 7740
refl 7709
law 7742
subst 7737 7708 334 7741 7743
subst 7710 7732 7711 7736 7744
subst 7710 7711 644 7731 7745
+ 638 3420
+ 7708 1061
= 7747 7748
+ 334 8
+ 7750 3420
+ 7708 11
= 7751 7752
all 7753
+ 7750 222
+ 331 20
* 218 7756
+ 7757 11
= 7755 7758
all 7759
all 7760
spec 230 331 1100
spec 7761 1 7762
spec 7754 57 7763
spec 7749 57 7764
subst 7707 7709 644 7746 7765
+ 638 0
= 642 7767
refl 642
law 7769
subst 7768 57 3375 3461 7770
= 642 215
refl 638
law 7773
subst 7772 638 638 7774 7770
subst 7705 642 7706 7771 7775
subst 7705 7706 644 7766 7776
mp 645 7704 7777
intro 7778
= 640 0
s 335
= 7781 0
spec 216 335 1100
subst 7782 637 638 1100 7783
= 640 177
refl 640
law 7786
subst 7785 635 335 1100 7787
subst 7780 7781 638 7784 7788
mp 641 7779 7789
intro 7790
= 637 0
+ 335 3375
= 7793 0
+ 7708 3445
= 7795 0
= 0 638
subst 7797 638 638 7774 7774
+ 334 3445
= 7799 2461
refl 7799
law 7801
subst 7800 3445 57 3446 7802
= 7795 3497
refl 7795
law 7805
subst 7804 7708 334 7741 7806
subst 7796 7799 638 7803 7807
subst 7796 638 638 7798 7808
+ 335 3420
+ 7708 5
= 7810 7811
spec 7754 1 7763
spec 7812 57 7813
subst 7794 7795 638 7809 7814
= 637 2484
refl 637
law 7817
subst 7816 57 3375 3461 7818
= 637 215
subst 7820 335 335 2470 7818
subst 7792 637 7793 7819 7821
subst 7792 7793 638 7815 7822
mp 639 7791 7823
intro 7824
= 635 0
s 629
= 7827 0
spec 216 629 1100
subst 7828 633 335 1100 7829
= 635 177
refl 635
law 7832
subst 7831 631 629 1100 7833
subst 7826 7827 335 7830 7834
mp 636 7825 7835
intro 7836
= 633 0
+ 629 3375
= 7839 0
+ 455 1
* 218 7841
+ 7842 238
= 7843 0
+ 623 218
= 7845 0
* 218 459
+ 7847 1
= 7848 0
subst 2490 335 335 2470 2470
= 335 2461
subst 7851 1 1 1973 2470
= 7848 2
= 7847 232
refl 7847
law 7855
subst 7854 459 331 1100 7856
refl 7848
law 7858
subst 7853 7847 334 7857 7859
subst 7849 335 335 7852 7860
subst 7849 335 335 7850 7861
spec 236 455 1100
subst 7846 7848 335 7862 7863
+ 623 238
+ 623 0
= 7865 7866
refl 7865
law 7868
subst 7867 238 218 1457 7869
= 7843 3408
= 7842 232
spec 3 455 1100
refl 7842
law 7874
subst 7872 7841 455 7873 7875
refl 7843
law 7877
subst 7871 7842 623 7876 7878
subst 7844 7865 7845 7870 7879
subst 7844 7845 335 7864 7880
+ 629 3420
+ 7842 1061
= 7882 7883
+ 623 8
+ 7885 3420
+ 7842 11
= 7886 7887
all 7888
+ 7885 222
+ 455 20
* 218 7891
+ 7892 11
= 7890 7893
all 7894
all 7895
spec 230 455 1100
spec 7896 1 7897
spec 7889 57 7898
spec 7884 57 7899
subst 7840 7843 335 7881 7900
+ 629 0
= 633 7902
refl 633
law 7904
subst 7903 57 3375 3461 7905
= 633 215
refl 629
law 7908
subst 7907 629 629 7909 7905
subst 7838 633 7839 7906 7910
subst 7838 7839 335 7901 7911
mp 634 7837 7912
intro 7913
= 631 0
s 624
= 7916 0
spec 216 624 1100
subst 7917 628 629 1100 7918
= 631 177
refl 631
law 7921
subst 7920 626 624 1100 7922
subst 7915 7916 629 7919 7923
mp 632 7914 7924
intro 7925
= 628 0
+ 624 3375
= 7928 0
+ 7842 3445
= 7930 0
= 0 629
subst 7932 629 629 7909 7909
+ 623 3445
= 7934 7866
refl 7934
law 7936
subst 7935 3445 57 3446 7937
= 7930 3497
refl 7930
law 7940
subst 7939 7842 623 7876 7941
subst 7931 7934 629 7938 7942
subst 7931 629 629 7933 7943
+ 624 3420
+ 7842 5
= 7945 7946
spec 7889 1 7898
spec 7947 57 7948
subst 7929 7930 629 7944 7949
+ 624 0
= 628 7951
refl 628
law 7953
subst 7952 57 3375 3461 7954
= 628 215
refl 624
law 7957
subst 7956 624 624 7958 7954
subst 7927 628 7928 7955 7959
subst 7927 7928 629 7950 7960
mp 630 7926 7961
intro 7962
= 626 0
s 618
= 7965 0
spec 216 618 1100
subst 7966 622 624 1100 7967
= 626 177
refl 626
law 7970
subst 7969 620 618 1100 7971
subst 7964 7965 624 7968 7972
mp 627 7963 7973
intro 7974
= 622 0
+ 618 3375
= 7977 0
+ 450 1
* 218 7979
+ 7980 238
= 7981 0
+ 612 218
= 7983 0
* 218 454
+ 7985 1
= 7986 0
= 0 624
subst 7988 624 624 7958 7958
= 624 7866
subst 7990 1 1 1973 7958
= 7986 2
= 7985 232
refl 7985
law 7994
subst 7993 454 455 1100 7995
refl 7986
law 7997
subst 7992 7985 623 7996 7998
subst 7987 624 624 7991 7999
subst 7987 624 624 7989 8000
spec 236 450 1100
subst 7984 7986 624 8001 8002
+ 612 238
+ 612 0
= 8004 8005
refl 8004
law 8007
subst 8006 238 218 1457 8008
= 7981 3408
= 7980 232
spec 3 450 1100
refl 7980
law 8013
subst 8011 7979 450 8012 8014
refl 7981
law 8016
subst 8010 7980 612 8015 8017
subst 7982 8004 7983 8009 8018
subst 7982 7983 624 8003 8019
+ 618 3420
+ 7980 1061
= 8021 8022
+ 612 8
+ 8024 3420
+ 7980 11
= 8025 8026
all 8027
+ 8024 222
+ 450 20
* 218 8030
+ 8031 11
= 8029 8032
all 8033
all 8034
spec 230 450 1100
spec 8035 1 8036
spec 8028 57 8037
spec 8023 57 8038
subst 7978 7981 624 8020 8039
+ 618 0
= 622 8041
refl 622
law 8043
subst 8042 57 3375 3461 8044
= 622 215
refl 618
law 8047
subst 8046 618 618 8048 8044
subst 7976 622 7977 8045 8049
subst 7976 7977 624 8040 8050
mp 625 7975 8051
intro 8052
= 620 0
s 613
= 8055 0
spec 216 613 1100
subst 8056 617 618 1100 8057
= 620 177
refl 620
law 8060
subst 8059 615 613 1100 8061
subst 8054 8055 618 8058 8062
mp 621 8053 8063
intro 8064
= 617 0
+ 613 3375
= 8067 0
+ 7980 3445
= 8069 0
= 0 618
subst 8071 618 618 8048 8048
+ 612 3445
= 8073 8005
refl 8073
law 8075
subst 8074 3445 57 3446 8076
= 8069 3497
refl 8069
law 8079
subst 8078 7980 612 8015 8080
subst 8070 8073 618 8077 8081
subst 8070 618 618 8072 8082
+ 613 3420
+ 7980 5
= 8084 8085
spec 8028 1 8037
spec 8086 57 8087
subst 8068 8069 618 8083 8088
+ 613 0
= 617 8090
refl 617
law 8092
subst 8091 57 3375 3461 8093
= 617 215
refl 613
law 8096
subst 8095 613 613 8097 8093
subst 8066 617 8067 8094 8098
subst 8066 8067 618 8089 8099
mp 619 8065 8100
intro 8101
= 615 0
s 607
= 8104 0
spec 216 607 1100
subst 8105 611 613 1100 8106
= 615 177
refl 615
law 8109
subst 8108 609 607 1100 8110
subst 8103 8104 613 8107 8111
mp 616 8102 8112
intro 8113
= 611 0
+ 607 3375
= 8116 0
+ 444 1
* 218 8118
+ 8119 238
= 8120 0
+ 601 218
= 8122 0
* 218 448
+ 8124 1
= 8125 0
= 0 613
subst 8127 613 613 8097 8097
= 613 8005
subst 8129 1 1 1973 8097
= 8125 2
= 8124 232
refl 8124
law 8133
subst 8132 448 450 1100 8134
refl 8125
law 8136
subst 8131 8124 612 8135 8137
subst 8126 613 613 8130 8138
subst 8126 613 613 8128 8139
spec 236 444 1100
subst 8123 8125 613 8140 8141
+ 601 238
+ 601 0
= 8143 8144
refl 8143
law 8146
subst 8145 238 218 1457 8147
= 8120 3408
= 8119 232
spec 3 444 1100
refl 8119
law 8152
subst 8150 8118 444 8151 8153
refl 8120
law 8155
subst 8149 8119 601 8154 8156
subst 8121 8143 8122 8148 8157
subst 8121 8122 613 8142 8158
+ 607 3420
+ 8119 1061
= 8160 8161
+ 601 8
+ 8163 3420
+ 8119 11
= 8164 8165
all 8166
+ 8163 222
+ 444 20
* 218 8169
+ 8170 11
= 8168 8171
all 8172
all 8173
spec 230 444 1100
spec 8174 1 8175
spec 8167 57 8176
spec 8162 57 8177
subst 8117 8120 613 8159 8178
+ 607 0
= 611 8180
refl 611
law 8182
subst 8181 57 3375 3461 8183
= 611 215
refl 607
law 8186
subst 8185 607 607 8187 8183
subst 8115 611 8116 8184 8188
subst 8115 8116 613 8179 8189
mp 614 8114 8190
intro 8191
= 609 0
s 602
= 8194 0
spec 216 602 1100
subst 8195 606 607 1100 8196
= 609 177
refl 609
law 8199
subst 8198 604 602 1100 8200
subst 8193 8194 607 8197 8201
mp 610 8192 8202
intro 8203
= 606 0
+ 602 3375
= 8206 0
+ 8119 3445
= 8208 0
= 0 607
subst 8210 607 607 8187 8187
+ 601 3445
= 8212 8144
refl 8212
law 8214
subst 8213 3445 57 3446 8215
= 8208 3497
refl 8208
law 8218
subst 8217 8119 601 8154 8219
subst 8209 8212 607 8216 8220
subst 8209 607 607 8211 8221
+ 602 3420
+ 8119 5
= 8223 8224
spec 8167 1 8176
spec 8225 57 8226
subst 8207 8208 607 8222 8227
+ 602 0
= 606 8229
refl 606
law 8231
subst 8230 57 3375 3461 8232
= 606 215
refl 602
law 8235
subst 8234 602 602 8236 8232
subst 8205 606 8206 8233 8237
subst 8205 8206 607 8228 8238
mp 608 8204 8239
intro 8240
= 604 0
s 596
= 8243 0
spec 216 596 1100
subst 8244 600 602 1100 8245
= 604 177
refl 604
law 8248
subst 8247 598 596 1100 8249
subst 8242 8243 602 8246 8250
mp 605 8241 8251
intro 8252
= 600 0
+ 596 3375
= 8255 0
+ 439 1
* 218 8257
+ 8258 238
= 8259 0
+ 590 218
= 8261 0
* 218 443
+ 8263 1
= 8264 0
= 0 602
subst 8266 602 602 8236 8236
= 602 8144
subst 8268 1 1 1973 8236
= 8264 2
= 8263 232
refl 8263
law 8272
subst 8271 443 444 1100 8273
refl 8264
law 8275
subst 8270 8263 601 8274 8276
subst 8265 602 602 8269 8277
subst 8265 602 602 8267 8278
spec 236 439 1100
subst 8262 8264 602 8279 8280
+ 590 238
+ 590 0
= 8282 8283
refl 8282
law 8285
subst 8284 238 218 1457 8286
= 8259 3408
= 8258 232
spec 3 439 1100
refl 8258
law 8291
subst 8289 8257 439 8290 8292
refl 8259
law 8294
subst 8288 8258 590 8293 8295
subst 8260 8282 8261 8287 8296
subst 8260 8261 602 8281 8297
+ 596 3420
+ 8258 1061
= 8299 8300
+ 590 8
+ 8302 3420
+ 8258 11
= 8303 8304
all 8305
+ 8302 222
+ 439 20
* 218 8308
+ 8309 11
= 8307 8310
all 8311
all 8312
spec 230 439 1100
spec 8313 1 8314
spec 8306 57 8315
spec 8301 57 8316
subst 8256 8259 602 8298 8317
+ 596 0
= 600 8319
refl 600
law 8321
subst 8320 57 3375 3461 8322
= 600 215
refl 596
law 8325
subst 8324 596 596 8326 8322
subst 8254 600 8255 8323 8327
subst 8254 8255 602 8318 8328
mp 603 8253 8329
intro 8330
= 598 0
s 591
= 8333 0
spec 216 591 1100
subst 8334 595 596 1100 8335
= 598 177
refl 598
law 8338
subst 8337 593 591 1100 8339
subst 8332 8333 596 8336 8340
mp 599 8331 8341
intro 8342
= 595 0
+ 591 3375
= 8345 0
+ 8258 3445
= 8347 0
= 0 596
subst 8349 596 596 8326 8326
+ 590 3445
= 8351 8283
refl 8351
law 8353
subst 8352 3445 57 3446 8354
= 8347 3497
refl 8347
law 8357
subst 8356 8258 590 8293 8358
subst 8348 8351 596 8355 8359
subst 8348 596 596 8350 8360
+ 591 3420
+ 8258 5
= 8362 8363
spec 8306 1 8315
spec 8364 57 8365
subst 8346 8347 596 8361 8366
+ 591 0
= 595 8368
refl 595
law 8370
subst 8369 57 3375 3461 8371
= 595 215
refl 591
law 8374
subst 8373 591 591 8375 8371
subst 8344 595 8345 8372 8376
subst 8344 8345 596 8367 8377
mp 597 8343 8378
intro 8379
= 593 0
s 585
= 8382 0
spec 216 585 1100
subst 8383 589 591 1100 8384
= 593 177
refl 593
law 8387
subst 8386 587 585 1100 8388
subst 8381 8382 591 8385 8389
mp 594 8380 8390
intro 8391
= 589 0
+ 585 3375
= 8394 0
+ 433 1
* 218 8396
+ 8397 238
= 8398 0
+ 579 218
= 8400 0
* 218 437
+ 8402 1
= 8403 0
= 0 591
subst 8405 591 591 8375 8375
= 591 8283
subst 8407 1 1 1973 8375
= 8403 2
= 8402 232
refl 8402
law 8411
subst 8410 437 439 1100 8412
refl 8403
law 8414
subst 8409 8402 590 8413 8415
subst 8404 591 591 8408 8416
subst 8404 591 591 8406 8417
spec 236 433 1100
subst 8401 8403 591 8418 8419
+ 579 238
+ 579 0
= 8421 8422
refl 8421
law 8424
subst 8423 238 218 1457 8425
= 8398 3408
= 8397 232
spec 3 433 1100
refl 8397
law 8430
subst 8428 8396 433 8429 8431
refl 8398
law 8433
subst 8427 8397 579 8432 8434
subst 8399 8421 8400 8426 8435
subst 8399 8400 591 8420 8436
+ 585 3420
+ 8397 1061
= 8438 8439
+ 579 8
+ 8441 3420
+ 8397 11
= 8442 8443
all 8444
+ 8441 222
+ 433 20
* 218 8447
+ 8448 11
= 8446 8449
all 8450
all 8451
spec 230 433 1100
spec 8452 1 8453
spec 8445 57 8454
spec 8440 57 8455
subst 8395 8398 591 8437 8456
+ 585 0
= 589 8458
refl 589
law 8460
subst 8459 57 3375 3461 8461
= 589 215
refl 585
law 8464
subst 8463 585 585 8465 8461
subst 8393 589 8394 8462 8466
subst 8393 8394 591 8457 8467
mp 592 8392 8468
intro 8469
= 587 0
s 580
= 8472 0
spec 216 580 1100
subst 8473 584 585 1100 8474
= 587 177
refl 587
law 8477
subst 8476 582 580 1100 8478
subst 8471 8472 585 8475 8479
mp 588 8470 8480
intro 8481
= 584 0
+ 580 3375
= 8484 0
+ 8397 3445
= 8486 0
= 0 585
subst 8488 585 585 8465 8465
+ 579 3445
= 8490 8422
refl 8490
law 8492
subst 8491 3445 57 3446 8493
= 8486 3497
refl 8486
law 8496
subst 8495 8397 579 8432 8497
subst 8487 8490 585 8494 8498
subst 8487 585 585 8489 8499
+ 580 3420
+ 8397 5
= 8501 8502
spec 8445 1 8454
spec 8503 57 8504
subst 8485 8486 585 8500 8505
+ 580 0
= 584 8507
refl 584
law 8509
subst 8508 57 3375 3461 8510
= 584 215
refl 580
law 8513
subst 8512 580 580 8514 8510
subst 8483 584 8484 8511 8515
subst 8483 8484 585 8506 8516
mp 586 8482 8517
intro 8518
= 582 0
s 574
= 8521 0
spec 216 574 1100
subst 8522 578 580 1100 8523
= 582 177
refl 582
law 8526
subst 8525 576 574 1100 8527
subst 8520 8521 580 8524 8528
mp 583 8519 8529
intro 8530
= 578 0
+ 574 3375
= 8533 0
+ 428 1
* 218 8535
+ 8536 238
= 8537 0
+ 568 218
= 8539 0
* 218 432
+ 8541 1
= 8542 0
= 0 580
subst 8544 580 580 8514 8514
= 580 8422
subst 8546 1 1 1973 8514
= 8542 2
= 8541 232
refl 8541
law 8550
subst 8549 432 433 1100 8551
refl 8542
law 8553
subst 8548 8541 579 8552 8554
subst 8543 580 580 8547 8555
subst 8543 580 580 8545 8556
spec 236 428 1100
subst 8540 8542 580 8557 8558
+ 568 238
+ 568 0
= 8560 8561
refl 8560
law 8563
subst 8562 238 218 1457 8564
= 8537 3408
= 8536 232
spec 3 428 1100
refl 8536
law 8569
subst 8567 8535 428 8568 8570
refl 8537
law 8572
subst 8566 8536 568 8571 8573
subst 8538 8560 8539 8565 8574
subst 8538 8539 580 8559 8575
+ 574 3420
+ 8536 1061
= 8577 8578
+ 568 8
+ 8580 3420
+ 8536 11
= 8581 8582
all 8583
+ 8580 222
+ 428 20
* 218 8586
+ 8587 11
= 8585 8588
all 8589
all 8590
spec 230 428 1100
spec 8591 1 8592
spec 8584 57 8593
spec 8579 57 8594
subst 8534 8537 580 8576 8595
+ 574 0
= 578 8597
refl 578
law 8599
subst 8598 57 3375 3461 8600
= 578 215
refl 574
law 8603
subst 8602 574 574 8604 8600
subst 8532 578 8533 8601 8605
subst 8532 8533 580 8596 8606
mp 581 8531 8607
intro 8608
= 576 0
s 569
= 8611 0
spec 216 569 1100
subst 8612 573 574 1100 8613
= 576 177
refl 576
law 8616
subst 8615 571 569 1100 8617
subst 8610 8611 574 8614 8618
mp 577 8609 8619
intro 8620
= 573 0
+ 569 3375
= 8623 0
+ 8536 3445
= 8625 0
= 0 574
subst 8627 574 574 8604 8604
+ 568 3445
= 8629 8561
refl 8629
law 8631
subst 8630 3445 57 3446 8632
= 8625 3497
refl 8625
law 8635
subst 8634 8536 568 8571 8636
subst 8626 8629 574 8633 8637
subst 8626 574 574 8628 8638
+ 569 3420
+ 8536 5
= 8640 8641
spec 8584 1 8593
spec 8642 57 8643
subst 8624 8625 574 8639 8644
+ 569 0
= 573 8646
refl 573
law 8648
subst 8647 57 3375 3461 8649
= 573 215
refl 569
law 8652
subst 8651 569 569 8653 8649
subst 8622 573 8623 8650 8654
subst 8622 8623 574 8645 8655
mp 575 8621 8656
intro 8657
= 571 0
s 563
= 8660 0
spec 216 563 1100
subst 8661 567 569 1100 8662
= 571 177
refl 571
law 8665
subst 8664 565 563 1100 8666
subst 8659 8660 569 8663 8667
mp 572 8658 8668
intro 8669
= 567 0
+ 563 3375
= 8672 0
+ 422 1
* 218 8674
+ 8675 238
= 8676 0
+ 557 218
= 8678 0
* 218 426
+ 8680 1
= 8681 0
= 0 569
subst 8683 569 569 8653 8653
= 569 8561
subst 8685 1 1 1973 8653
= 8681 2
= 8680 232
refl 8680
law 8689
subst 8688 426 428 1100 8690
refl 8681
law 8692
subst 8687 8680 568 8691 8693
subst 8682 569 569 8686 8694
subst 8682 569 569 8684 8695
spec 236 422 1100
subst 8679 8681 569 8696 8697
+ 557 238
+ 557 0
= 8699 8700
refl 8699
law 8702
subst 8701 238 218 1457 8703
= 8676 3408
= 8675 232
spec 3 422 1100
refl 8675
law 8708
subst 8706 8674 422 8707 8709
refl 8676
law 8711
subst 8705 8675 557 8710 8712
subst 8677 8699 8678 8704 8713
subst 8677 8678 569 8698 8714
+ 563 3420
+ 8675 1061
= 8716 8717
+ 557 8
+ 8719 3420
+ 8675 11
= 8720 8721
all 8722
+ 8719 222
+ 422 20
* 218 8725
+ 8726 11
= 8724 8727
all 8728
all 8729
spec 230 422 1100
spec 8730 1 8731
spec 8723 57 8732
spec 8718 57 8733
subst 8673 8676 569 8715 8734
+ 563 0
= 567 8736
refl 567
law 8738
subst 8737 57 3375 3461 8739
= 567 215
refl 563
law 8742
subst 8741 563 563 8743 8739
subst 8671 567 8672 8740 8744
subst 8671 8672 569 8735 8745
mp 570 8670 8746
intro 8747
= 565 0
s 558
= 8750 0
spec 216 558 1100
subst 8751 562 563 1100 8752
= 565 177
refl 565
law 8755
subst 8754 560 558 1100 8756
subst 8749 8750 563 8753 8757
mp 566 8748 8758
intro 8759
= 562 0
+ 558 3375
= 8762 0
+ 8675 3445
= 8764 0
= 0 563
subst 8766 563 563 8743 8743
+ 557 3445
= 8768 8700
refl 8768
law 8770
subst 8769 3445 57 3446 8771
= 8764 3497
refl 8764
law 8774
subst 8773 8675 557 8710 8775
subst 8765 8768 563 8772 8776
subst 8765 563 563 8767 8777
+ 558 3420
+ 8675 5
= 8779 8780
spec 8723 1 8732
spec 8781 57 8782
subst 8763 8764 563 8778 8783
+ 558 0
= 562 8785
refl 562
law 8787
subst 8786 57 3375 3461 8788
= 562 215
refl 558
law 8791
subst 8790 558 558 8792 8788
subst 8761 562 8762 8789 8793
subst 8761 8762 563 8784 8794
mp 564 8760 8795
intro 8796
= 560 0
s 552
= 8799 0
spec 216 552 1100
subst 8800 556 558 1100 8801
= 560 177
refl 560
law 8804
subst 8803 554 552 1100 8805
subst 8798 8799 558 8802 8806
mp 561 8797 8807
intro 8808
= 556 0
+ 552 3375
= 8811 0
+ 417 1
* 218 8813
+ 8814 238
= 8815 0
+ 546 218
= 8817 0
* 218 421
+ 8819 1
= 8820 0
= 0 558
subst 8822 558 558 8792 8792
= 558 8700
subst 8824 1 1 1973 8792
= 8820 2
= 8819 232
refl 8819
law 8828
subst 8827 421 422 1100 8829
refl 8820
law 8831
subst 8826 8819 557 8830 8832
subst 8821 558 558 8825 8833
subst 8821 558 558 8823 8834
spec 236 417 1100
subst 8818 8820 558 8835 8836
+ 546 238
+ 546 0
= 8838 8839
refl 8838
law 8841
subst 8840 238 218 1457 8842
= 8815 3408
= 8814 232
spec 3 417 1100
refl 8814
law 8847
subst 8845 8813 417 8846 8848
refl 8815
law 8850
subst 8844 8814 546 8849 8851
subst 8816 8838 8817 8843 8852
subst 8816 8817 558 8837 8853
+ 552 3420
+ 8814 1061
= 8855 8856
+ 546 8
+ 8858 3420
+ 8814 11
= 8859 8860
all 8861
+ 8858 222
+ 417 20
* 218 8864
+ 8865 11
= 8863 8866
all 8867
all 8868
spec 230 417 1100
spec 8869 1 8870
spec 8862 57 8871
spec 8857 57 8872
subst 8812 8815 558 8854 8873
+ 552 0
= 556 8875
refl 556
law 8877
subst 8876 57 3375 3461 8878
= 556 215
refl 552
law 8881
subst 8880 552 552 8882 8878
subst 8810 556 8811 8879 8883
subst 8810 8811 558 8874 8884
mp 559 8809 8885
intro 8886
= 554 0
s 547
= 8889 0
spec 216 547 1100
subst 8890 551 552 1100 8891
= 554 177
refl 554
law 8894
subst 8893 549 547 1100 8895
subst 8888 8889 552 8892 8896
mp 555 8887 8897
intro 8898
= 551 0
+ 547 3375
= 8901 0
+ 8814 3445
= 8903 0
= 0 552
subst 8905 552 552 8882 8882
+ 546 3445
= 8907 8839
refl 8907
law 8909
subst 8908 3445 57 3446 8910
= 8903 3497
refl 8903
law 8913
subst 8912 8814 546 8849 8914
subst 8904 8907 552 8911 8915
subst 8904 552 552 8906 8916
+ 547 3420
+ 8814 5
= 8918 8919
spec 8862 1 8871
spec 8920 57 8921
subst 8902 8903 552 8917 8922
+ 547 0
= 551 8924
refl 551
law 8926
subst 8925 57 3375 3461 8927
= 551 215
refl 547
law 8930
subst 8929 547 547 8931 8927
subst 8900 551 8901 8928 8932
subst 8900 8901 552 8923 8933
mp 553 8899 8934
intro 8935
= 549 0
s 541
= 8938 0
spec 216 541 1100
subst 8939 545 547 1100 8940
= 549 177
refl 549
law 8943
subst 8942 543 541 1100 8944
subst 8937 8938 547 8941 8945
mp 550 8936 8946
intro 8947
= 545 0
+ 541 3375
= 8950 0
+ 411 1
* 218 8952
+ 8953 238
= 8954 0
+ 535 218
= 8956 0
* 218 415
+ 8958 1
= 8959 0
= 0 547
subst 8961 547 547 8931 8931
= 547 8839
subst 8963 1 1 1973 8931
= 8959 2
= 8958 232
refl 8958
law 8967
subst 8966 415 417 1100 8968
refl 8959
law 8970
subst 8965 8958 546 8969 8971
subst 8960 547 547 8964 8972
subst 8960 547 547 8962 8973
spec 236 411 1100
subst 8957 8959 547 8974 8975
+ 535 238
+ 535 0
= 8977 8978
refl 8977
law 8980
subst 8979 238 218 1457 8981
= 8954 3408
= 8953 232
spec 3 411 1100
refl 8953
law 8986
subst 8984 8952 411 8985 8987
refl 8954
law 8989
subst 8983 8953 535 8988 8990
subst 8955 8977 8956 8982 8991
subst 8955 8956 547 8976 8992
+ 541 3420
+ 8953 1061
= 8994 8995
+ 535 8
+ 8997 3420
+ 8953 11
= 8998 8999
all 9000
+ 8997 222
+ 411 20
* 218 9003
+ 9004 11
= 9002 9005
all 9006
all 9007
spec 230 411 1100
spec 9008 1 9009
spec 9001 57 9010
spec 8996 57 9011
subst 8951 8954 547 8993 9012
+ 541 0
= 545 9014
refl 545
law 9016
subst 9015 57 3375 3461 9017
= 545 215
refl 541
law 9020
subst 9019 541 541 9021 9017
subst 8949 545 8950 9018 9022
subst 8949 8950 547 9013 9023
mp 548 8948 9024
intro 9025
= 543 0
s 536
= 9028 0
spec 216 536 1100
subst 9029 540 541 1100 9030
= 543 177
refl 543
law 9033
subst 9032 538 536 1100 9034
subst 9027 9028 541 9031 9035
mp 544 9026 9036
intro 9037
= 540 0
+ 536 3375
= 9040 0
+ 8953 3445
= 9042 0
= 0 541
subst 9044 541 541 9021 9021
+ 535 3445
= 9046 8978
refl 9046
law 9048
subst 9047 3445 57 3446 9049
= 9042 3497
refl 9042
law 9052
subst 9051 8953 535 8988 9053
subst 9043 9046 541 9050 9054
subst 9043 541 541 9045 9055
+ 536 3420
+ 8953 5
= 9057 9058
spec 9001 1 9010
spec 9059 57 9060
subst 9041 9042 541 9056 9061
+ 536 0
= 540 9063
refl 540
law 9065
subst 9064 57 3375 3461 9066
= 540 215
refl 536
law 9069
subst 9068 536 536 9070 9066
subst 9039 540 9040 9067 9071
subst 9039 9040 541 9062 9072
mp 542 9038 9073
intro 9074
= 538 0
s 530
= 9077 0
spec 216 530 1100
subst 9078 534 536 1100 9079
= 538 177
refl 538
law 9082
subst 9081 532 530 1100 9083
subst 9076 9077 536 9080 9084
mp 539 9075 9085
intro 9086
= 534 0
+ 530 3375
= 9089 0
+ 406 1
* 218 9091
+ 9092 238
= 9093 0
+ 524 218
= 9095 0
* 218 410
+ 9097 1
= 9098 0
= 0 536
subst 9100 536 536 9070 9070
= 536 8978
subst 9102 1 1 1973 9070
= 9098 2
= 9097 232
refl 9097
law 9106
subst 9105 410 411 1100 9107
refl 9098
law 9109
subst 9104 9097 535 9108 9110
subst 9099 536 536 9103 9111
subst 9099 536 536 9101 9112
spec 236 406 1100
subst 9096 9098 536 9113 9114
+ 524 238
+ 524 0
= 9116 9117
refl 9116
law 9119
subst 9118 238 218 1457 9120
= 9093 3408
= 9092 232
spec 3 406 1100
refl 9092
law 9125
subst 9123 9091 406 9124 9126
refl 9093
law 9128
subst 9122 9092 524 9127 9129
subst 9094 9116 9095 9121 9130
subst 9094 9095 536 9115 9131
+ 530 3420
+ 9092 1061
= 9133 9134
+ 524 8
+ 9136 3420
+ 9092 11
= 9137 9138
all 9139
+ 9136 222
+ 406 20
* 218 9142
+ 9143 11
= 9141 9144
all 9145
all 9146
spec 230 406 1100
spec 9147 1 9148
spec 9140 57 9149
spec 9135 57 9150
subst 9090 9093 536 9132 9151
+ 530 0
= 534 9153
refl 534
law 9155
subst 9154 57 3375 3461 9156
= 534 215
refl 530
law 9159
subst 9158 530 530 9160 9156
subst 9088 534 9089 9157 9161
subst 9088 9089 536 9152 9162
mp 537 9087 9163
intro 9164
= 532 0
s 525
= 9167 0
spec 216 525 1100
subst 9168 529 530 1100 9169
= 532 177
refl 532
law 9172
subst 9171 527 525 1100 9173
subst 9166 9167 530 9170 9174
mp 533 9165 9175
intro 9176
= 529 0
+ 525 3375
= 9179 0
+ 9092 3445
= 9181 0
= 0 530
subst 9183 530 530 9160 9160
+ 524 3445
= 9185 9117
refl 9185
law 9187
subst 9186 3445 57 3446 9188
= 9181 3497
refl 9181
law 9191
subst 9190 9092 524 9127 9192
subst 9182 9185 530 9189 9193
subst 9182 530 530 9184 9194
+ 525 3420
+ 9092 5
= 9196 9197
spec 9140 1 9149
spec 9198 57 9199
subst 9180 9181 530 9195 9200
+ 525 0
= 529 9202
refl 529
law 9204
subst 9203 57 3375 3461 9205
= 529 215
refl 525
law 9208
subst 9207 525 525 9209 9205
subst 9178 529 9179 9206 9210
subst 9178 9179 530 9201 9211
mp 531 9177 9212
intro 9213
= 527 0
s 519
= 9216 0
spec 216 519 1100
subst 9217 523 525 1100 9218
= 527 177
refl 527
law 9221
subst 9220 521 519 1100 9222
subst 9215 9216 525 9219 9223
mp 528 9214 9224
intro 9225
= 523 0
+ 519 3375
= 9228 0
+ 400 1
* 218 9230
+ 9231 238
= 9232 0
+ 513 218
= 9234 0
* 218 404
+ 9236 1
= 9237 0
= 0 525
subst 9239 525 525 9209 9209
= 525 9117
subst 9241 1 1 1973 9209
= 9237 2
= 9236 232
refl 9236
law 9245
subst 9244 404 406 1100 9246
refl 9237
law 9248
subst 9243 9236 524 9247 9249
subst 9238 525 525 9242 9250
subst 9238 525 525 9240 9251
spec 236 400 1100
subst 9235 9237 525 9252 9253
+ 513 238
+ 513 0
= 9255 9256
refl 9255
law 9258
subst 9257 238 218 1457 9259
= 9232 3408
= 9231 232
spec 3 400 1100
refl 9231
law 9264
subst 9262 9230 400 9263 9265
refl 9232
law 9267
subst 9261 9231 513 9266 9268
subst 9233 9255 9234 9260 9269
subst 9233 9234 525 9254 9270
+ 519 3420
+ 9231 1061
= 9272 9273
+ 513 8
+ 9275 3420
+ 9231 11
= 9276 9277
all 9278
+ 9275 222
+ 400 20
* 218 9281
+ 9282 11
= 9280 9283
all 9284
all 9285
spec 230 400 1100
spec 9286 1 9287
spec 9279 57 9288
spec 9274 57 9289
subst 9229 9232 525 9271 9290
+ 519 0
= 523 9292
refl 523
law 9294
subst 9293 57 3375 3461 9295
= 523 215
refl 519
law 9298
subst 9297 519 519 9299 9295
subst 9227 523 9228 9296 9300
subst 9227 9228 525 9291 9301
mp 526 9226 9302
intro 9303
= 521 0
s 514
= 9306 0
spec 216 514 1100
subst 9307 518 519 1100 9308
= 521 177
refl 521
law 9311
subst 9310 516 514 1100 9312
subst 9305 9306 519 9309 9313
mp 522 9304 9314
intro 9315
= 518 0
+ 514 3375
= 9318 0
+ 9231 3445
= 9320 0
= 0 519
subst 9322 519 519 9299 9299
+ 513 3445
= 9324 9256
refl 9324
law 9326
subst 9325 3445 57 3446 9327
= 9320 3497
refl 9320
law 9330
subst 9329 9231 513 9266 9331
subst 9321 9324 519 9328 9332
subst 9321 519 519 9323 9333
+ 514 3420
+ 9231 5
= 9335 9336
spec 9279 1 9288
spec 9337 57 9338
subst 9319 9320 519 9334 9339
+ 514 0
= 518 9341
refl 518
law 9343
subst 9342 57 3375 3461 9344
= 518 215
refl 514
law 9347
subst 9346 514 514 9348 9344
subst 9317 518 9318 9345 9349
subst 9317 9318 519 9340 9350
mp 520 9316 9351
intro 9352
= 516 0
s 508
= 9355 0
spec 216 508 1100
subst 9356 512 514 1100 9357
= 516 177
refl 516
law 9360
subst 9359 510 508 1100 9361
subst 9354 9355 514 9358 9362
mp 517 9353 9363
intro 9364
= 512 0
+ 508 3375
= 9367 0
+ 395 1
* 218 9369
+ 9370 238
= 9371 0
+ 502 218
= 9373 0
* 218 399
+ 9375 1
= 9376 0
= 0 514
subst 9378 514 514 9348 9348
= 514 9256
subst 9380 1 1 1973 9348
= 9376 2
= 9375 232
refl 9375
law 9384
subst 9383 399 400 1100 9385
refl 9376
law 9387
subst 9382 9375 513 9386 9388
subst 9377 514 514 9381 9389
subst 9377 514 514 9379 9390
spec 236 395 1100
subst 9374 9376 514 9391 9392
+ 502 238
+ 502 0
= 9394 9395
refl 9394
law 9397
subst 9396 238 218 1457 9398
= 9371 3408
= 9370 232
spec 3 395 1100
refl 9370
law 9403
subst 9401 9369 395 9402 9404
refl 9371
law 9406
subst 9400 9370 502 9405 9407
subst 9372 9394 9373 9399 9408
subst 9372 9373 514 9393 9409
+ 508 3420
+ 9370 1061
= 9411 9412
+ 502 8
+ 9414 3420
+ 9370 11
= 9415 9416
all 9417
+ 9414 222
+ 395 20
* 218 9420
+ 9421 11
= 9419 9422
all 9423
all 9424
spec 230 395 1100
spec 9425 1 9426
spec 9418 57 9427
spec 9413 57 9428
subst 9368 9371 514 9410 9429
+ 508 0
= 512 9431
refl 512
law 9433
subst 9432 57 3375 3461 9434
= 512 215
refl 508
law 9437
subst 9436 508 508 9438 9434
subst 9366 512 9367 9435 9439
subst 9366 9367 514 9430 9440
mp 515 9365 9441
intro 9442
= 510 0
s 503
= 9445 0
spec 216 503 1100
subst 9446 507 508 1100 9447
= 510 177
refl 510
law 9450
subst 9449 505 503 1100 9451
subst 9444 9445 508 9448 9452
mp 511 9443 9453
intro 9454
= 507 0
+ 503 3375
= 9457 0
+ 9370 3445
= 9459 0
= 0 508
subst 9461 508 508 9438 9438
+ 502 3445
= 9463 9395
refl 9463
law 9465
subst 9464 3445 57 3446 9466
= 9459 3497
refl 9459
law 9469
subst 9468 9370 502 9405 9470
subst 9460 9463 508 9467 9471
subst 9460 508 508 9462 9472
+ 503 3420
+ 9370 5
= 9474 9475
spec 9418 1 9427
spec 9476 57 9477
subst 9458 9459 508 9473 9478
+ 503 0
= 507 9480
refl 507
law 9482
subst 9481 57 3375 3461 9483
= 507 215
refl 503
law 9486
subst 9485 503 503 9487 9483
subst 9456 507 9457 9484 9488
subst 9456 9457 508 9479 9489
mp 509 9455 9490
intro 9491
= 505 0
s 497
= 9494 0
spec 216 497 1100
subst 9495 501 503 1100 9496
= 505 177
refl 505
law 9499
subst 9498 499 497 1100 9500
subst 9493 9494 503 9497 9501
mp 506 9492 9502
intro 9503
= 501 0
+ 497 3375
= 9506 0
+ 389 1
* 218 9508
+ 9509 238
= 9510 0
+ 491 218
= 9512 0
* 218 393
+ 9514 1
= 9515 0
= 0 503
subst 9517 503 503 9487 9487
= 503 9395
subst 9519 1 1 1973 9487
= 9515 2
= 9514 232
refl 9514
law 9523
subst 9522 393 395 1100 9524
refl 9515
law 9526
subst 9521 9514 502 9525 9527
subst 9516 503 503 9520 9528
subst 9516 503 503 9518 9529
spec 236 389 1100
subst 9513 9515 503 9530 9531
+ 491 238
+ 491 0
= 9533 9534
refl 9533
law 9536
subst 9535 238 218 1457 9537
= 9510 3408
= 9509 232
spec 3 389 1100
refl 9509
law 9542
subst 9540 9508 389 9541 9543
refl 9510
law 9545
subst 9539 9509 491 9544 9546
subst 9511 9533 9512 9538 9547
subst 9511 9512 503 9532 9548
+ 497 3420
+ 9509 1061
= 9550 9551
+ 491 8
+ 9553 3420
+ 9509 11
= 9554 9555
all 9556
+ 9553 222
+ 389 20
* 218 9559
+ 9560 11
= 9558 9561
all 9562
all 9563
spec 230 389 1100
spec 9564 1 9565
spec 9557 57 9566
spec 9552 57 9567
subst 9507 9510 503 9549 9568
+ 497 0
= 501 9570
refl 501
law 9572
subst 9571 57 3375 3461 9573
= 501 215
refl 497
law 9576
subst 9575 497 497 9577 9573
subst 9505 501 9506 9574 9578
subst 9505 9506 503 9569 9579
mp 504 9504 9580
intro 9581
= 499 0
s 492
= 9584 0
spec 216 492 1100
subst 9585 496 497 1100 9586
= 499 177
refl 499
law 9589
subst 9588 494 492 1100 9590
subst 9583 9584 497 9587 9591
mp 500 9582 9592
intro 9593
= 496 0
+ 492 3375
= 9596 0
+ 9509 3445
= 9598 0
= 0 497
subst 9600 497 497 9577 9577
+ 491 3445
= 9602 9534
refl 9602
law 9604
subst 9603 3445 57 3446 9605
= 9598 3497
refl 9598
law 9608
subst 9607 9509 491 9544 9609
subst 9599 9602 497 9606 9610
subst 9599 497 497 9601 9611
+ 492 3420
+ 9509 5
= 9613 9614
spec 9557 1 9566
spec 9615 57 9616
subst 9597 9598 497 9612 9617
+ 492 0
= 496 9619
refl 496
law 9621
subst 9620 57 3375 3461 9622
= 496 215
refl 492
law 9625
subst 9624 492 492 9626 9622
subst 9595 496 9596 9623 9627
subst 9595 9596 497 9618 9628
mp 498 9594 9629
intro 9630
= 494 0
s 486
= 9633 0
spec 216 486 1100
subst 9634 490 492 1100 9635
= 494 177
refl 494
law 9638
subst 9637 488 486 1100 9639
subst 9632 9633 492 9636 9640
mp 495 9631 9641
intro 9642
= 490 0
+ 486 3375
= 9645 0
+ 384 1
* 218 9647
+ 9648 238
= 9649 0
+ 480 218
= 9651 0
* 218 388
+ 9653 1
= 9654 0
= 0 492
subst 9656 492 492 9626 9626
= 492 9534
subst 9658 1 1 1973 9626
= 9654 2
= 9653 232
refl 9653
law 9662
subst 9661 388 389 1100 9663
refl 9654
law 9665
subst 9660 9653 491 9664 9666
subst 9655 492 492 9659 9667
subst 9655 492 492 9657 9668
spec 236 384 1100
subst 9652 9654 492 9669 9670
+ 480 238
+ 480 0
= 9672 9673
refl 9672
law 9675
subst 9674 238 218 1457 9676
= 9649 3408
= 9648 232
spec 3 384 1100
refl 9648
law 9681
subst 9679 9647 384 9680 9682
refl 9649
law 9684
subst 9678 9648 480 9683 9685
subst 9650 9672 9651 9677 9686
subst 9650 9651 492 9671 9687
+ 486 3420
+ 9648 1061
= 9689 9690
+ 480 8
+ 9692 3420
+ 9648 11
= 9693 9694
all 9695
+ 9692 222
+ 384 20
* 218 9698
+ 9699 11
= 9697 9700
all 9701
all 9702
spec 230 384 1100
spec 9703 1 9704
spec 9696 57 9705
spec 9691 57 9706
subst 9646 9649 492 9688 9707
+ 486 0
= 490 9709
refl 490
law 9711
subst 9710 57 3375 3461 9712
= 490 215
refl 486
law 9715
subst 9714 486 486 9716 9712
subst 9644 490 9645 9713 9717
subst 9644 9645 492 9708 9718
mp 493 9643 9719
intro 9720
= 488 0
s 481
= 9723 0
spec 216 481 1100
subst 9724 485 486 1100 9725
= 488 177
refl 488
law 9728
subst 9727 483 481 1100 9729
subst 9722 9723 486 9726 9730
mp 489 9721 9731
intro 9732
= 485 0
+ 481 3375
= 9735 0
+ 9648 3445
= 9737 0
= 0 486
subst 9739 486 486 9716 9716
+ 480 3445
= 9741 9673
refl 9741
law 9743
subst 9742 3445 57 3446 9744
= 9737 3497
refl 9737
law 9747
subst 9746 9648 480 9683 9748
subst 9738 9741 486 9745 9749
subst 9738 486 486 9740 9750
+ 481 3420
+ 9648 5
= 9752 9753
spec 9696 1 9705
spec 9754 57 9755
subst 9736 9737 486 9751 9756
+ 481 0
= 485 9758
refl 485
law 9760
subst 9759 57 3375 3461 9761
= 485 215
refl 481
law 9764
subst 9763 481 481 9765 9761
subst 9734 485 9735 9762 9766
subst 9734 9735 486 9757 9767
mp 487 9733 9768
intro 9769
= 483 0
s 475
= 9772 0
spec 216 475 1100
subst 9773 479 481 1100 9774
= 483 177
refl 483
law 9777
subst 9776 477 475 1100 9778
subst 9771 9772 481 9775 9779
mp 484 9770 9780
intro 9781
= 479 0
+ 475 3375
= 9784 0
+ 378 1
* 218 9786
+ 9787 238
= 9788 0
+ 469 218
= 9790 0
* 218 382
+ 9792 1
= 9793 0
= 0 481
subst 9795 481 481 9765 9765
= 481 9673
subst 9797 1 1 1973 9765
= 9793 2
= 9792 232
refl 9792
law 9801
subst 9800 382 384 1100 9802
refl 9793
law 9804
subst 9799 9792 480 9803 9805
subst 9794 481 481 9798 9806
subst 9794 481 481 9796 9807
spec 236 378 1100
subst 9791 9793 481 9808 9809
+ 469 238
+ 469 0
= 9811 9812
refl 9811
law 9814
subst 9813 238 218 1457 9815
= 9788 3408
= 9787 232
spec 3 378 1100
refl 9787
law 9820
subst 9818 9786 378 9819 9821
refl 9788
law 9823
subst 9817 9787 469 9822 9824
subst 9789 9811 9790 9816 9825
subst 9789 9790 481 9810 9826
+ 475 3420
+ 9787 1061
= 9828 9829
+ 469 8
+ 9831 3420
+ 9787 11
= 9832 9833
all 9834
+ 9831 222
+ 378 20
* 218 9837
+ 9838 11
= 9836 9839
all 9840
all 9841
spec 230 378 1100
spec 9842 1 9843
spec 9835 57 9844
spec 9830 57 9845
subst 9785 9788 481 9827 9846
+ 475 0
= 479 9848
refl 479
law 9850
subst 9849 57 3375 3461 9851
= 479 215
refl 475
law 9854
subst 9853 475 475 9855 9851
subst 9783 479 9784 9852 9856
subst 9783 9784 481 9847 9857
mp 482 9782 9858
intro 9859
= 477 0
s 470
= 9862 0
spec 216 470 1100
subst 9863 474 475 1100 9864
= 477 177
refl 477
law 9867
subst 9866 472 470 1100 9868
subst 9861 9862 475 9865 9869
mp 478 9860 9870
intro 9871
= 474 0
+ 470 3375
= 9874 0
+ 9787 3445
= 9876 0
= 0 475
subst 9878 475 475 9855 9855
+ 469 3445
= 9880 9812
refl 9880
law 9882
subst 9881 3445 57 3446 9883
= 9876 3497
refl 9876
law 9886
subst 9885 9787 469 9822 9887
subst 9877 9880 475 9884 9888
subst 9877 475 475 9879 9889
+ 470 3420
+ 9787 5
= 9891 9892
spec 9835 1 9844
spec 9893 57 9894
subst 9875 9876 475 9890 9895
+ 470 0
= 474 9897
refl 474
law 9899
subst 9898 57 3375 3461 9900
= 474 215
refl 470
law 9903
subst 9902 470 470 9904 9900
subst 9873 474 9874 9901 9905
subst 9873 9874 475 9896 9906
mp 476 9872 9907
intro 9908
= 472 0
s 464
= 9911 0
spec 216 464 1100
subst 9912 468 470 1100 9913
= 472 177
refl 472
law 9916
subst 9915 466 464 1100 9917
subst 9910 9911 470 9914 9918
mp 473 9909 9919
intro 9920
= 468 0
+ 464 3375
= 9923 0
* 218 2582
+ 9925 238
= 9926 0
+ 330 218
= 9928 0
* 218 377
+ 9930 1
= 9931 0
= 0 470
subst 9933 470 470 9904 9904
= 470 9812
subst 9935 1 1 1973 9904
= 9931 2
= 9930 232
refl 9930
law 9939
subst 9938 377 378 1100 9940
refl 9931
law 9942
subst 9937 9930 469 9941 9943
subst 9932 470 470 9936 9944
subst 9932 470 470 9934 9945
spec 236 316 1100
subst 9929 9931 470 9946 9947
+ 330 238
= 9949 2511
refl 9949
law 9951
subst 9950 238 218 1457 9952
= 9926 3408
= 9925 232
refl 9925
law 9956
subst 9955 2582 316 2583 9957
refl 9926
law 9959
subst 9954 9925 330 9958 9960
subst 9927 9949 9928 9953 9961
subst 9927 9928 470 9948 9962
+ 464 3420
+ 9925 1061
= 9964 9965
+ 330 8
+ 9967 3420
+ 9925 11
= 9968 9969
all 9970
+ 9967 222
+ 316 20
* 218 9973
+ 9974 11
= 9972 9975
all 9976
all 9977
spec 230 316 1100
spec 9978 1 9979
spec 9971 57 9980
spec 9966 57 9981
subst 9924 9926 470 9963 9982
+ 464 0
= 468 9984
refl 468
law 9986
subst 9985 57 3375 3461 9987
= 468 215
refl 464
law 9990
subst 9989 464 464 9991 9987
subst 9922 468 9923 9988 9992
subst 9922 9923 470 9983 9993
mp 471 9921 9994
intro 9995
= 466 0
s 331
= 9998 0
spec 216 331 1100
subst 9999 463 464 1100 10000
= 466 177
refl 466
law 10003
subst 10002 461 331 1100 10004
subst 9997 9998 464 10001 10005
mp 467 9996 10006
intro 10007
= 463 0
+ 331 3375
= 10010 0
+ 9925 3445
= 10012 0
= 0 464
subst 10014 464 464 9991 9991
+ 330 3445
= 10016 2511
refl 10016
law 10018
subst 10017 3445 57 3446 10019
= 10012 3497
refl 10012
law 10022
subst 10021 9925 330 9958 10023
subst 10013 10016 464 10020 10024
subst 10013 464 464 10015 10025
+ 331 3420
+ 9925 5
= 10027 10028
spec 9971 1 9980
spec 10029 57 10030
subst 10011 10012 464 10026 10031
= 463 2534
refl 463
law 10034
subst 10033 57 3375 3461 10035
= 463 215
subst 10037 331 331 2520 10035
subst 10009 463 10010 10036 10038
subst 10009 10010 464 10032 10039
mp 465 10008 10040
intro 10041
= 461 0
s 455
= 10044 0
spec 216 455 1100
subst 10045 459 331 1100 10046
= 461 177
refl 461
law 10049
subst 10048 457 455 1100 10050
subst 10043 10044 331 10047 10051
mp 462 10042 10052
intro 10053
= 459 0
+ 455 3375
= 10056 0
+ 310 1
* 218 10058
+ 10059 238
= 10060 0
+ 449 218
= 10062 0
* 218 314
+ 10064 1
= 10065 0
subst 2540 331 331 2520 2520
= 331 2511
subst 10068 1 1 1973 2520
= 10065 2
= 10064 232
refl 10064
law 10072
subst 10071 314 316 1100 10073
refl 10065
law 10075
subst 10070 10064 330 10074 10076
subst 10066 331 331 10069 10077
subst 10066 331 331 10067 10078
spec 236 310 1100
subst 10063 10065 331 10079 10080
+ 449 238
+ 449 0
= 10082 10083
refl 10082
law 10085
subst 10084 238 218 1457 10086
= 10060 3408
= 10059 232
spec 3 310 1100
refl 10059
law 10091
subst 10089 10058 310 10090 10092
refl 10060
law 10094
subst 10088 10059 449 10093 10095
subst 10061 10082 10062 10087 10096
subst 10061 10062 331 10081 10097
+ 455 3420
+ 10059 1061
= 10099 10100
+ 449 8
+ 10102 3420
+ 10059 11
= 10103 10104
all 10105
+ 10102 222
+ 310 20
* 218 10108
+ 10109 11
= 10107 10110
all 10111
all 10112
spec 230 310 1100
spec 10113 1 10114
spec 10106 57 10115
spec 10101 57 10116
subst 10057 10060 331 10098 10117
+ 455 0
= 459 10119
refl 459
law 10121
subst 10120 57 3375 3461 10122
= 459 215
refl 455
law 10125
subst 10124 455 455 10126 10122
subst 10055 459 10056 10123 10127
subst 10055 10056 331 10118 10128
mp 460 10054 10129
intro 10130
= 457 0
s 450
= 10133 0
spec 216 450 1100
subst 10134 454 455 1100 10135
= 457 177
refl 457
law 10138
subst 10137 452 450 1100 10139
subst 10132 10133 455 10136 10140
mp 458 10131 10141
intro 10142
= 454 0
+ 450 3375
= 10145 0
+ 10059 3445
= 10147 0
= 0 455
subst 10149 455 455 10126 10126
+ 449 3445
= 10151 10083
refl 10151
law 10153
subst 10152 3445 57 3446 10154
= 10147 3497
refl 10147
law 10157
subst 10156 10059 449 10093 10158
subst 10148 10151 455 10155 10159
subst 10148 455 455 10150 10160
+ 450 3420
+ 10059 5
= 10162 10163
spec 10106 1 10115
spec 10164 57 10165
subst 10146 10147 455 10161 10166
+ 450 0
= 454 10168
refl 454
law 10170
subst 10169 57 3375 3461 10171
= 454 215
refl 450
law 10174
subst 10173 450 450 10175 10171
subst 10144 454 10145 10172 10176
subst 10144 10145 455 10167 10177
mp 456 10143 10178
intro 10179
= 452 0
s 444
= 10182 0
spec 216 444 1100
subst 10183 448 450 1100 10184
= 452 177
refl 452
law 10187
subst 10186 446 444 1100 10188
subst 10181 10182 450 10185 10189
mp 453 10180 10190
intro 10191
= 448 0
+ 444 3375
= 10194 0
+ 305 1
* 218 10196
+ 10197 238
= 10198 0
+ 438 218
= 10200 0
* 218 309
+ 10202 1
= 10203 0
= 0 450
subst 10205 450 450 10175 10175
= 450 10083
subst 10207 1 1 1973 10175
= 10203 2
= 10202 232
refl 10202
law 10211
subst 10210 309 310 1100 10212
refl 10203
law 10214
subst 10209 10202 449 10213 10215
subst 10204 450 450 10208 10216
subst 10204 450 450 10206 10217
spec 236 305 1100
subst 10201 10203 450 10218 10219
+ 438 238
+ 438 0
= 10221 10222
refl 10221
law 10224
subst 10223 238 218 1457 10225
= 10198 3408
= 10197 232
spec 3 305 1100
refl 10197
law 10230
subst 10228 10196 305 10229 10231
refl 10198
law 10233
subst 10227 10197 438 10232 10234
subst 10199 10221 10200 10226 10235
subst 10199 10200 450 10220 10236
+ 444 3420
+ 10197 1061
= 10238 10239
+ 438 8
+ 10241 3420
+ 10197 11
= 10242 10243
all 10244
+ 10241 222
+ 305 20
* 218 10247
+ 10248 11
= 10246 10249
all 10250
all 10251
spec 230 305 1100
spec 10252 1 10253
spec 10245 57 10254
spec 10240 57 10255
subst 10195 10198 450 10237 10256
+ 444 0
= 448 10258
refl 448
law 10260
subst 10259 57 3375 3461 10261
= 448 215
refl 444
law 10264
subst 10263 444 444 10265 10261
subst 10193 448 10194 10262 10266
subst 10193 10194 450 10257 10267
mp 451 10192 10268
intro 10269
= 446 0
s 439
= 10272 0
spec 216 439 1100
subst 10273 443 444 1100 10274
= 446 177
refl 446
law 10277
subst 10276 441 439 1100 10278
subst 10271 10272 444 10275 10279
mp 447 10270 10280
intro 10281
= 443 0
+ 439 3375
= 10284 0
+ 10197 3445
= 10286 0
= 0 444
subst 10288 444 444 10265 10265
+ 438 3445
= 10290 10222
refl 10290
law 10292
subst 10291 3445 57 3446 10293
= 10286 3497
refl 10286
law 10296
subst 10295 10197 438 10232 10297
subst 10287 10290 444 10294 10298
subst 10287 444 444 10289 10299
+ 439 3420
+ 10197 5
= 10301 10302
spec 10245 1 10254
spec 10303 57 10304
subst 10285 10286 444 10300 10305
+ 439 0
= 443 10307
refl 443
law 10309
subst 10308 57 3375 3461 10310
= 443 215
refl 439
law 10313
subst 10312 439 439 10314 10310
subst 10283 443 10284 10311 10315
subst 10283 10284 444 10306 10316
mp 445 10282 10317
intro 10318
= 441 0
s 433
= 10321 0
spec 216 433 1100
subst 10322 437 439 1100 10323
= 441 177
refl 441
law 10326
subst 10325 435 433 1100 10327
subst 10320 10321 439 10324 10328
mp 442 10319 10329
intro 10330
= 437 0
+ 433 3375
= 10333 0
+ 299 1
* 218 10335
+ 10336 238
= 10337 0
+ 427 218
= 10339 0
* 218 303
+ 10341 1
= 10342 0
= 0 439
subst 10344 439 439 10314 10314
= 439 10222
subst 10346 1 1 1973 10314
= 10342 2
= 10341 232
refl 10341
law 10350
subst 10349 303 305 1100 10351
refl 10342
law 10353
subst 10348 10341 438 10352 10354
subst 10343 439 439 10347 10355
subst 10343 439 439 10345 10356
spec 236 299 1100
subst 10340 10342 439 10357 10358
+ 427 238
+ 427 0
= 10360 10361
refl 10360
law 10363
subst 10362 238 218 1457 10364
= 10337 3408
= 10336 232
spec 3 299 1100
refl 10336
law 10369
subst 10367 10335 299 10368 10370
refl 10337
law 10372
subst 10366 10336 427 10371 10373
subst 10338 10360 10339 10365 10374
subst 10338 10339 439 10359 10375
+ 433 3420
+ 10336 1061
= 10377 10378
+ 427 8
+ 10380 3420
+ 10336 11
= 10381 10382
all 10383
+ 10380 222
+ 299 20
* 218 10386
+ 10387 11
= 10385 10388
all 10389
all 10390
spec 230 299 1100
spec 10391 1 10392
spec 10384 57 10393
spec 10379 57 10394
subst 10334 10337 439 10376 10395
+ 433 0
= 437 10397
refl 437
law 10399
subst 10398 57 3375 3461 10400
= 437 215
refl 433
law 10403
subst 10402 433 433 10404 10400
subst 10332 437 10333 10401 10405
subst 10332 10333 439 10396 10406
mp 440 10331 10407
intro 10408
= 435 0
s 428
= 10411 0
spec 216 428 1100
subst 10412 432 433 1100 10413
= 435 177
refl 435
law 10416
subst 10415 430 428 1100 10417
subst 10410 10411 433 10414 10418
mp 436 10409 10419
intro 10420
= 432 0
+ 428 3375
= 10423 0
+ 10336 3445
= 10425 0
= 0 433
subst 10427 433 433 10404 10404
+ 427 3445
= 10429 10361
refl 10429
law 10431
subst 10430 3445 57 3446 10432
= 10425 3497
refl 10425
law 10435
subst 10434 10336 427 10371 10436
subst 10426 10429 433 10433 10437
subst 10426 433 433 10428 10438
+ 428 3420
+ 10336 5
= 10440 10441
spec 10384 1 10393
spec 10442 57 10443
subst 10424 10425 433 10439 10444
+ 428 0
= 432 10446
refl 432
law 10448
subst 10447 57 3375 3461 10449
= 432 215
refl 428
law 10452
subst 10451 428 428 10453 10449
subst 10422 432 10423 10450 10454
subst 10422 10423 433 10445 10455
mp 434 10421 10456
intro 10457
= 430 0
s 422
= 10460 0
spec 216 422 1100
subst 10461 426 428 1100 10462
= 430 177
refl 430
law 10465
subst 10464 424 422 1100 10466
subst 10459 10460 428 10463 10467
mp 431 10458 10468
intro 10469
= 426 0
+ 422 3375
= 10472 0
+ 294 1
* 218 10474
+ 10475 238
= 10476 0
+ 416 218
= 10478 0
* 218 298
+ 10480 1
= 10481 0
= 0 428
subst 10483 428 428 10453 10453
= 428 10361
subst 10485 1 1 1973 10453
= 10481 2
= 10480 232
refl 10480
law 10489
subst 10488 298 299 1100 10490
refl 10481
law 10492
subst 10487 10480 427 10491 10493
subst 10482 428 428 10486 10494
subst 10482 428 428 10484 10495
spec 236 294 1100
subst 10479 10481 428 10496 10497
+ 416 238
+ 416 0
= 10499 10500
refl 10499
law 10502
subst 10501 238 218 1457 10503
= 10476 3408
= 10475 232
spec 3 294 1100
refl 10475
law 10508
subst 10506 10474 294 10507 10509
refl 10476
law 10511
subst 10505 10475 416 10510 10512
subst 10477 10499 10478 10504 10513
subst 10477 10478 428 10498 10514
+ 422 3420
+ 10475 1061
= 10516 10517
+ 416 8
+ 10519 3420
+ 10475 11
= 10520 10521
all 10522
+ 10519 222
+ 294 20
* 218 10525
+ 10526 11
= 10524 10527
all 10528
all 10529
spec 230 294 1100
spec 10530 1 10531
spec 10523 57 10532
spec 10518 57 10533
subst 10473 10476 428 10515 10534
+ 422 0
= 426 10536
refl 426
law 10538
subst 10537 57 3375 3461 10539
= 426 215
refl 422
law 10542
subst 10541 422 422 10543 10539
subst 10471 426 10472 10540 10544
subst 10471 10472 428 10535 10545
mp 429 10470 10546
intro 10547
= 424 0
s 417
= 10550 0
spec 216 417 1100
subst 10551 421 422 1100 10552
= 424 177
refl 424
law 10555
subst 10554 419 417 1100 10556
subst 10549 10550 422 10553 10557
mp 425 10548 10558
intro 10559
= 421 0
+ 417 3375
= 10562 0
+ 10475 3445
= 10564 0
= 0 422
subst 10566 422 422 10543 10543
+ 416 3445
= 10568 10500
refl 10568
law 10570
subst 10569 3445 57 3446 10571
= 10564 3497
refl 10564
law 10574
subst 10573 10475 416 10510 10575
subst 10565 10568 422 10572 10576
subst 10565 422 422 10567 10577
+ 417 3420
+ 10475 5
= 10579 10580
spec 10523 1 10532
spec 10581 57 10582
subst 10563 10564 422 10578 10583
+ 417 0
= 421 10585
refl 421
law 10587
subst 10586 57 3375 3461 10588
= 421 215
refl 417
law 10591
subst 10590 417 417 10592 10588
subst 10561 421 10562 10589 10593
subst 10561 10562 422 10584 10594
mp 423 10560 10595
intro 10596
= 419 0
s 411
= 10599 0
spec 216 411 1100
subst 10600 415 417 1100 10601
= 419 177
refl 419
law 10604
subst 10603 413 411 1100 10605
subst 10598 10599 417 10602 10606
mp 420 10597 10607
intro 10608
= 415 0
+ 411 3375
= 10611 0
+ 288 1
* 218 10613
+ 10614 238
= 10615 0
+ 405 218
= 10617 0
* 218 292
+ 10619 1
= 10620 0
= 0 417
subst 10622 417 417 10592 10592
= 417 10500
subst 10624 1 1 1973 10592
= 10620 2
= 10619 232
refl 10619
law 10628
subst 10627 292 294 1100 10629
refl 10620
law 10631
subst 10626 10619 416 10630 10632
subst 10621 417 417 10625 10633
subst 10621 417 417 10623 10634
spec 236 288 1100
subst 10618 10620 417 10635 10636
+ 405 238
+ 405 0
= 10638 10639
refl 10638
law 10641
subst 10640 238 218 1457 10642
= 10615 3408
= 10614 232
spec 3 288 1100
refl 10614
law 10647
subst 10645 10613 288 10646 10648
refl 10615
law 10650
subst 10644 10614 405 10649 10651
subst 10616 10638 10617 10643 10652
subst 10616 10617 417 10637 10653
+ 411 3420
+ 10614 1061
= 10655 10656
+ 405 8
+ 10658 3420
+ 10614 11
= 10659 10660
all 10661
+ 10658 222
+ 288 20
* 218 10664
+ 10665 11
= 10663 10666
all 10667
all 10668
spec 230 288 1100
spec 10669 1 10670
spec 10662 57 10671
spec 10657 57 10672
subst 10612 10615 417 10654 10673
+ 411 0
= 415 10675
refl 415
law 10677
subst 10676 57 3375 3461 10678
= 415 215
refl 411
law 10681
subst 10680 411 411 10682 10678
subst 10610 415 10611 10679 10683
subst 10610 10611 417 10674 10684
mp 418 10609 10685
intro 10686
= 413 0
s 406
= 10689 0
spec 216 406 1100
subst 10690 410 411 1100 10691
= 413 177
refl 413
law 10694
subst 10693 408 406 1100 10695
subst 10688 10689 411 10692 10696
mp 414 10687 10697
intro 10698
= 410 0
+ 406 3375
= 10701 0
+ 10614 3445
= 10703 0
= 0 411
subst 10705 411 411 10682 10682
+ 405 3445
= 10707 10639
refl 10707
law 10709
subst 10708 3445 57 3446 10710
= 10703 3497
refl 10703
law 10713
subst 10712 10614 405 10649 10714
subst 10704 10707 411 10711 10715
subst 10704 411 411 10706 10716
+ 406 3420
+ 10614 5
= 10718 10719
spec 10662 1 10671
spec 10720 57 10721
subst 10702 10703 411 10717 10722
+ 406 0
= 410 10724
refl 410
law 10726
subst 10725 57 3375 3461 10727
= 410 215
refl 406
law 10730
subst 10729 406 406 10731 10727
subst 10700 410 10701 10728 10732
subst 10700 10701 411 10723 10733
mp 412 10699 10734
intro 10735
= 408 0
s 400
= 10738 0
spec 216 400 1100
subst 10739 404 406 1100 10740
= 408 177
refl 408
law 10743
subst 10742 402 400 1100 10744
subst 10737 10738 406 10741 10745
mp 409 10736 10746
intro 10747
= 404 0
+ 400 3375
= 10750 0
+ 283 1
* 218 10752
+ 10753 238
= 10754 0
+ 394 218
= 10756 0
* 218 287
+ 10758 1
= 10759 0
= 0 406
subst 10761 406 406 10731 10731
= 406 10639
subst 10763 1 1 1973 10731
= 10759 2
= 10758 232
refl 10758
law 10767
subst 10766 287 288 1100 10768
refl 10759
law 10770
subst 10765 10758 405 10769 10771
subst 10760 406 406 10764 10772
subst 10760 406 406 10762 10773
spec 236 283 1100
subst 10757 10759 406 10774 10775
+ 394 238
+ 394 0
= 10777 10778
refl 10777
law 10780
subst 10779 238 218 1457 10781
= 10754 3408
= 10753 232
spec 3 283 1100
refl 10753
law 10786
subst 10784 10752 283 10785 10787
refl 10754
law 10789
subst 10783 10753 394 10788 10790
subst 10755 10777 10756 10782 10791
subst 10755 10756 406 10776 10792
+ 400 3420
+ 10753 1061
= 10794 10795
+ 394 8
+ 10797 3420
+ 10753 11
= 10798 10799
all 10800
+ 10797 222
+ 283 20
* 218 10803
+ 10804 11
= 10802 10805
all 10806
all 10807
spec 230 283 1100
spec 10808 1 10809
spec 10801 57 10810
spec 10796 57 10811
subst 10751 10754 406 10793 10812
+ 400 0
= 404 10814
refl 404
law 10816
subst 10815 57 3375 3461 10817
= 404 215
refl 400
law 10820
subst 10819 400 400 10821 10817
subst 10749 404 10750 10818 10822
subst 10749 10750 406 10813 10823
mp 407 10748 10824
intro 10825
= 402 0
s 395
= 10828 0
spec 216 395 1100
subst 10829 399 400 1100 10830
= 402 177
refl 402
law 10833
subst 10832 397 395 1100 10834
subst 10827 10828 400 10831 10835
mp 403 10826 10836
intro 10837
= 399 0
+ 395 3375
= 10840 0
+ 10753 3445
= 10842 0
= 0 400
subst 10844 400 400 10821 10821
+ 394 3445
= 10846 10778
refl 10846
law 10848
subst 10847 3445 57 3446 10849
= 10842 3497
refl 10842
law 10852
subst 10851 10753 394 10788 10853
subst 10843 10846 400 10850 10854
subst 10843 400 400 10845 10855
+ 395 3420
+ 10753 5
= 10857 10858
spec 10801 1 10810
spec 10859 57 10860
subst 10841 10842 400 10856 10861
+ 395 0
= 399 10863
refl 399
law 10865
subst 10864 57 3375 3461 10866
= 399 215
refl 395
law 10869
subst 10868 395 395 10870 10866
subst 10839 399 10840 10867 10871
subst 10839 10840 400 10862 10872
mp 401 10838 10873
intro 10874
= 397 0
s 389
= 10877 0
spec 216 389 1100
subst 10878 393 395 1100 10879
= 397 177
refl 397
law 10882
subst 10881 391 389 1100 10883
subst 10876 10877 395 10880 10884
mp 398 10875 10885
intro 10886
= 393 0
+ 389 3375
= 10889 0
+ 277 1
* 218 10891
+ 10892 238
= 10893 0
+ 383 218
= 10895 0
* 218 281
+ 10897 1
= 10898 0
= 0 395
subst 10900 395 395 10870 10870
= 395 10778
subst 10902 1 1 1973 10870
= 10898 2
= 10897 232
refl 10897
law 10906
subst 10905 281 283 1100 10907
refl 10898
law 10909
subst 10904 10897 394 10908 10910
subst 10899 395 395 10903 10911
subst 10899 395 395 10901 10912
spec 236 277 1100
subst 10896 10898 395 10913 10914
+ 383 238
+ 383 0
= 10916 10917
refl 10916
law 10919
subst 10918 238 218 1457 10920
= 10893 3408
= 10892 232
spec 3 277 1100
refl 10892
law 10925
subst 10923 10891 277 10924 10926
refl 10893
law 10928
subst 10922 10892 383 10927 10929
subst 10894 10916 10895 10921 10930
subst 10894 10895 395 10915 10931
+ 389 3420
+ 10892 1061
= 10933 10934
+ 383 8
+ 10936 3420
+ 10892 11
= 10937 10938
all 10939
+ 10936 222
+ 277 20
* 218 10942
+ 10943 11
= 10941 10944
all 10945
all 10946
spec 230 277 1100
spec 10947 1 10948
spec 10940 57 10949
spec 10935 57 10950
subst 10890 10893 395 10932 10951
+ 389 0
= 393 10953
refl 393
law 10955
subst 10954 57 3375 3461 10956
= 393 215
refl 389
law 10959
subst 10958 389 389 10960 10956
subst 10888 393 10889 10957 10961
subst 10888 10889 395 10952 10962
mp 396 10887 10963
intro 10964
= 391 0
s 384
= 10967 0
spec 216 384 1100
subst 10968 388 389 1100 10969
= 391 177
refl 391
law 10972
subst 10971 386 384 1100 10973
subst 10966 10967 389 10970 10974
mp 392 10965 10975
intro 10976
= 388 0
+ 384 3375
= 10979 0
+ 10892 3445
= 10981 0
= 0 389
subst 10983 389 389 10960 10960
+ 383 3445
= 10985 10917
refl 10985
law 10987
subst 10986 3445 57 3446 10988
= 10981 3497
refl 10981
law 10991
subst 10990 10892 383 10927 10992
subst 10982 10985 389 10989 10993
subst 10982 389 389 10984 10994
+ 384 3420
+ 10892 5
= 10996 10997
spec 10940 1 10949
spec 10998 57 10999
subst 10980 10981 389 10995 11000
+ 384 0
= 388 11002
refl 388
law 11004
subst 11003 57 3375 3461 11005
= 388 215
refl 384
law 11008
subst 11007 384 384 11009 11005
subst 10978 388 10979 11006 11010
subst 10978 10979 389 11001 11011
mp 390 10977 11012
intro 11013
= 386 0
s 378
= 11016 0
spec 216 378 1100
subst 11017 382 384 1100 11018
= 386 177
refl 386
law 11021
subst 11020 380 378 1100 11022
subst 11015 11016 384 11019 11023
mp 387 11014 11024
intro 11025
= 382 0
+ 378 3375
= 11028 0
* 218 2632
+ 11030 238
= 11031 0
+ 315 218
= 11033 0
* 218 276
+ 11035 1
= 11036 0
= 0 384
subst 11038 384 384 11009 11009
= 384 10917
subst 11040 1 1 1973 11009
= 11036 2
= 11035 232
refl 11035
law 11044
subst 11043 276 277 1100 11045
refl 11036
law 11047
subst 11042 11035 383 11046 11048
subst 11037 384 384 11041 11049
subst 11037 384 384 11039 11050
spec 236 272 1100
subst 11034 11036 384 11051 11052
+ 315 238
= 11054 2561
refl 11054
law 11056
subst 11055 238 218 1457 11057
= 11031 3408
= 11030 232
refl 11030
law 11061
subst 11060 2632 272 2633 11062
refl 11031
law 11064
subst 11059 11030 315 11063 11065
subst 11032 11054 11033 11058 11066
subst 11032 11033 384 11053 11067
+ 378 3420
+ 11030 1061
= 11069 11070
+ 315 8
+ 11072 3420
+ 11030 11
= 11073 11074
all 11075
+ 11072 222
+ 272 20
* 218 11078
+ 11079 11
= 11077 11080
all 11081
all 11082
spec 230 272 1100
spec 11083 1 11084
spec 11076 57 11085
spec 11071 57 11086
subst 11029 11031 384 11068 11087
+ 378 0
= 382 11089
refl 382
law 11091
subst 11090 57 3375 3461 11092
= 382 215
refl 378
law 11095
subst 11094 378 378 11096 11092
subst 11027 382 11028 11093 11097
subst 11027 11028 384 11088 11098
mp 385 11026 11099
intro 11100
= 380 0
s 316
= 11103 0
spec 216 316 1100
subst 11104 377 378 1100 11105
= 380 177
refl 380
law 11108
subst 11107 318 316 1100 11109
subst 11102 11103 378 11106 11110
mp 381 11101 11111
intro 11112
= 377 0
+ 316 3375
= 11115 0
+ 11030 3445
= 11117 0
= 0 378
subst 11119 378 378 11096 11096
+ 315 3445
= 11121 2561
refl 11121
law 11123
subst 11122 3445 57 3446 11124
= 11117 3497
refl 11117
law 11127
subst 11126 11030 315 11063 11128
subst 11118 11121 378 11125 11129
subst 11118 378 378 11120 11130
+ 316 3420
+ 11030 5
= 11132 11133
spec 11076 1 11085
spec 11134 57 11135
subst 11116 11117 378 11131 11136
= 377 2584
refl 377
law 11139
subst 11138 57 3375 3461 11140
= 377 215
subst 11142 316 316 2570 11140
subst 11114 377 11115 11141 11143
subst 11114 11115 378 11137 11144
mp 379 11113 11145
intro 11146
= 373 0
* 218 369
* 343 1
+ 11149 11150
= 11151 0
+ 374 11150
= 11153 1987
spec 52 343 1100
refl 11153
law 11156
subst 11154 11150 1 11155 11157
+ 0 11150
= 11151 11159
= 11149 232
refl 11149
law 11162
subst 11161 369 371 1100 11163
refl 11151
law 11165
subst 11160 11149 374 11164 11166
subst 11152 11153 375 11158 11167
subst 11152 375 375 1985 11168
* 343 2361
+ 11149 1227
= 11170 11171
* 343 321
* 343 8
* 218 11174
+ 11175 1227
= 11173 11176
all 11177
spec 327 343 1100
spec 11178 339 11179
spec 11172 1 11180
subst 11148 11151 375 11169 11181
= 373 1227
refl 373
law 11184
subst 11183 343 343 2370 11185
subst 11148 373 375 11182 11186
mp 376 11147 11187
intro 11188
= 369 0
* 218 365
+ 11191 11150
= 11192 0
+ 370 11150
= 11194 2004
refl 11194
law 11196
subst 11195 11150 1 11155 11197
= 11192 11159
= 11191 232
refl 11191
law 11201
subst 11200 365 367 1100 11202
refl 11192
law 11204
subst 11199 11191 370 11203 11205
subst 11193 11194 371 11198 11206
subst 11193 371 371 2045 11207
* 343 2411
+ 11191 1227
= 11209 11210
spec 11178 335 11179
spec 11211 1 11212
subst 11190 11192 371 11208 11213
= 369 1227
refl 369
law 11216
subst 11215 339 339 2420 11217
subst 11190 369 371 11214 11218
mp 372 11189 11219
intro 11220
= 365 0
* 218 361
+ 11223 11150
= 11224 0
+ 366 11150
= 11226 2061
refl 11226
law 11228
subst 11227 11150 1 11155 11229
= 11224 11159
= 11223 232
refl 11223
law 11233
subst 11232 361 363 1100 11234
refl 11224
law 11236
subst 11231 11223 366 11235 11237
subst 11225 11226 367 11230 11238
subst 11225 367 367 2095 11239
* 343 2461
+ 11223 1227
= 11241 11242
spec 11178 331 11179
spec 11243 1 11244
subst 11222 11224 367 11240 11245
= 365 1227
refl 365
law 11248
subst 11247 335 335 2470 11249
subst 11222 365 367 11246 11250
mp 368 11221 11251
intro 11252
= 361 0
* 218 357
+ 11255 11150
= 11256 0
+ 362 11150
= 11258 2111
refl 11258
law 11260
subst 11259 11150 1 11155 11261
= 11256 11159
= 11255 232
refl 11255
law 11265
subst 11264 357 359 1100 11266
refl 11256
law 11268
subst 11263 11255 362 11267 11269
subst 11257 11258 363 11262 11270
subst 11257 363 363 2145 11271
* 343 2511
+ 11255 1227
= 11273 11274
spec 11178 316 11179
spec 11275 1 11276
subst 11254 11256 363 11272 11277
= 361 1227
refl 361
law 11280
subst 11279 331 331 2520 11281
subst 11254 361 363 11278 11282
mp 364 11253 11283
intro 11284
= 357 0
* 218 353
+ 11287 11150
= 11288 0
+ 358 11150
= 11290 2161
refl 11290
law 11292
subst 11291 11150 1 11155 11293
= 11288 11159
= 11287 232
refl 11287
law 11297
subst 11296 353 355 1100 11298
refl 11288
law 11300
subst 11295 11287 358 11299 11301
subst 11289 11290 359 11294 11302
subst 11289 359 359 2195 11303
* 343 2561
+ 11287 1227
= 11305 11306
spec 11178 272 11179
spec 11307 1 11308
subst 11286 11288 359 11304 11309
= 357 1227
refl 357
law 11312
subst 11311 316 316 2570 11313
subst 11286 357 359 11310 11314
mp 360 11285 11315
intro 11316
= 353 0
* 218 349
+ 11319 11150
= 11320 0
+ 354 11150
= 11322 2211
refl 11322
law 11324
subst 11323 11150 1 11155 11325
= 11320 11159
= 11319 232
refl 11319
law 11329
subst 11328 349 351 1100 11330
refl 11320
law 11332
subst 11327 11319 354 11331 11333
subst 11321 11322 355 11326 11334
subst 11321 355 355 2245 11335
* 343 2611
+ 11319 1227
= 11337 11338
spec 11178 250 11179
spec 11339 1 11340
subst 11318 11320 355 11336 11341
= 353 1227
refl 353
law 11344
subst 11343 272 272 2620 11345
subst 11318 353 355 11342 11346
mp 356 11317 11347
intro 11348
= 349 0
* 218 345
+ 11351 11150
= 11352 0
+ 350 11150
= 11354 2261
refl 11354
law 11356
subst 11355 11150 1 11155 11357
= 11352 11159
= 11351 232
refl 11351
law 11361
subst 11360 345 347 1100 11362
refl 11352
law 11364
subst 11359 11351 350 11363 11365
subst 11353 11354 351 11358 11366
subst 11353 351 351 2295 11367
* 343 2661
+ 11351 1227
= 11369 11370
spec 11178 240 11179
spec 11371 1 11372
subst 11350 11352 351 11368 11373
= 349 1227
refl 349
law 11376
subst 11375 250 250 2670 11377
subst 11350 349 351 11374 11378
mp 352 11349 11379
intro 11380
= 345 0
* 343 57
* 218 11383
+ 11384 11150
= 11385 0
+ 346 11150
= 11387 2311
refl 11387
law 11389
subst 11388 11150 1 11155 11390
= 11385 11159
= 11384 232
spec 59 343 1100
refl 11384
law 11395
subst 11393 11383 343 11394 11396
refl 11385
law 11398
subst 11392 11384 346 11397 11399
subst 11386 11387 347 11391 11400
subst 11386 347 347 2345 11401
* 343 2713
+ 11384 1227
= 11403 11404
spec 11178 57 11179
spec 11405 1 11406
subst 11382 11385 347 11402 11407
= 345 1227
refl 345
law 11410
subst 11409 240 240 2722 11411
subst 11382 345 347 11408 11412
mp 348 11381 11413
intro 11414
= 341 0
* 218 337
* 316 1
+ 11417 11418
= 11419 0
+ 342 11418
= 11421 2361
spec 52 316 1100
refl 11421
law 11424
subst 11422 11418 1 11423 11425
+ 0 11418
= 11419 11427
= 11417 232
refl 11417
law 11430
subst 11429 337 339 1100 11431
refl 11419
law 11433
subst 11428 11417 342 11432 11434
subst 11420 11421 343 11426 11435
subst 11420 343 343 2395 11436
* 316 2561
+ 11417 1231
= 11438 11439
* 316 321
* 316 8
* 218 11442
+ 11443 1231
= 11441 11444
all 11445
spec 327 316 1100
spec 11446 272 11447
spec 11440 1 11448
subst 11416 11419 343 11437 11449
= 341 1231
refl 341
law 11452
subst 11451 316 316 2570 11453
subst 11416 341 343 11450 11454
mp 344 11415 11455
intro 11456
= 337 0
* 218 333
+ 11459 11418
= 11460 0
+ 338 11418
= 11462 2411
refl 11462
law 11464
subst 11463 11418 1 11423 11465
= 11460 11427
= 11459 232
refl 11459
law 11469
subst 11468 333 335 1100 11470
refl 11460
law 11472
subst 11467 11459 338 11471 11473
subst 11461 11462 339 11466 11474
subst 11461 339 339 2445 11475
* 316 2611
+ 11459 1231
= 11477 11478
spec 11446 250 11447
spec 11479 1 11480
subst 11458 11460 339 11476 11481
= 337 1231
refl 337
law 11484
subst 11483 272 272 2620 11485
subst 11458 337 339 11482 11486
mp 340 11457 11487
intro 11488
= 333 0
* 218 329
+ 11491 11418
= 11492 0
+ 334 11418
= 11494 2461
refl 11494
law 11496
subst 11495 11418 1 11423 11497
= 11492 11427
= 11491 232
refl 11491
law 11501
subst 11500 329 331 1100 11502
refl 11492
law 11504
subst 11499 11491 334 11503 11505
subst 11493 11494 335 11498 11506
subst 11493 335 335 2495 11507
* 316 2661
+ 11491 1231
= 11509 11510
spec 11446 240 11447
spec 11511 1 11512
subst 11490 11492 335 11508 11513
= 333 1231
refl 333
law 11516
subst 11515 250 250 2670 11517
subst 11490 333 335 11514 11518
mp 336 11489 11519
intro 11520
= 329 0
* 316 57
* 218 11523
+ 11524 11418
= 11525 0
+ 330 11418
= 11527 2511
refl 11527
law 11529
subst 11528 11418 1 11423 11530
= 11525 11427
= 11524 232
spec 59 316 1100
refl 11524
law 11535
subst 11533 11523 316 11534 11536
refl 11525
law 11538
subst 11532 11524 330 11537 11539
subst 11526 11527 331 11531 11540
subst 11526 331 331 2545 11541
* 316 2713
+ 11524 1231
= 11543 11544
spec 11446 57 11447
spec 11545 1 11546
subst 11522 11525 331 11542 11547
= 329 1231
refl 329
law 11550
subst 11549 240 240 2722 11551
subst 11522 329 331 11548 11552
mp 332 11521 11553
intro 11554
+ 221 8
* 113 11556
= 11557 0
* 8 20
+ 11559 11559
+ 1860 11560
* 113 20
* 218 11562
+ 11563 149
= 0 11564
= 11564 0
+ 11560 1860
* 20 113
+ 11568 11568
+ 11569 1667
= 11570 0
+ 1860 11559
+ 11559 11572
+ 1667 0
+ 11568 11574
+ 11568 0
+ 1667 11576
= 11575 11577
* 113 128
+ 11579 11
+ 11579 0
+ 8 11581
= 11580 11582
all 11583
spec 37 11559 1100
spec 11584 1860 11585
spec 11578 11559 11586
+ 11559 1860
+ 11559 11588
+ 11568 1667
+ 11568 11590
= 11591 11576
+ 0 11568
= 11576 11593
spec 18 11559 1100
spec 11594 1860 11595
refl 11589
law 11597
subst 11592 11588 11572 11596 11598
+ 11569 0
+ 11568 11576
= 11600 11601
+ 11579 8
+ 11603 0
= 11604 11580
all 11605
spec 26 11559 1100
spec 11606 11559 11607
spec 11602 1860 11608
subst 11571 11589 11573 11599 11609
subst 11571 11573 11561 11587 11610
+ 11560 76
+ 11569 149
= 11613 11600
* 113 0
* 0 113
= 11615 11616
spec 72 20 1100
spec 11617 0 11618
refl 11612
law 11620
subst 11614 76 1860 11619 11621
+ 0 149
= 11564 11623
= 11563 0
* 238 11559
* 238 11568
= 11627 0
* 57 11559
+ 11629 11629
* 57 11568
+ 11631 11631
= 11632 0
+ 11559 11629
+ 11568 11631
= 11635 11576
spec 62 11559 1100
refl 11634
law 11638
subst 11636 11629 11559 11637 11639
+ 0 11631
= 11632 11641
refl 11630
law 11643
subst 11642 11629 11559 11637 11644
subst 11633 11634 11560 11640 11645
* 238 0
+ 61 61
= 11647 11648
spec 1855 57 1856
spec 11649 11559 11650
subst 11628 11630 11560 11646 11651
* 238 75
* 238 11562
= 11654 11647
spec 11617 8 11618
refl 11653
law 11657
subst 11655 75 11559 11656 11658
* 0 11562
= 11563 11660
refl 323
law 11662
subst 11661 218 238 1454 11663
subst 11625 11653 11626 11659 11664
subst 11625 11626 11560 11652 11665
refl 324
law 11667
subst 11624 323 11560 11666 11668
subst 11566 11612 11567 11622 11669
subst 11566 11567 11561 11611 11670
subst 11565 324 11561 11671 11668
+ 8 8
+ 0 11673
* 20 11674
+ 20 20
+ 8 11676
* 113 11677
= 11678 0
* 20 11673
+ 76 11680
* 113 11676
+ 149 11682
= 11683 0
+ 1860 11680
+ 1667 11682
= 11686 11574
= 11682 0
+ 75 75
+ 11562 11562
= 11690 0
+ 11559 75
+ 11568 11562
= 11693 11576
refl 11692
law 11695
subst 11694 75 11559 11656 11696
+ 0 11562
= 11690 11698
refl 11689
law 11700
subst 11699 75 11559 11656 11701
subst 11691 11692 11560 11697 11702
* 113 28
+ 11562 11615
= 11704 11705
* 128 11
+ 1909 1679
= 11707 11708
all 11709
spec 80 20 1100
spec 11710 8 11711
spec 11706 8 11712
subst 11688 11689 11560 11703 11713
refl 11685
law 11715
subst 11687 11680 11560 11714 11716
+ 0 11682
= 11683 11718
refl 11681
law 11720
subst 11719 76 1860 11619 11721
subst 11684 11685 11561 11717 11722
* 113 11
+ 149 11615
= 11724 11725
spec 11710 0 11711
spec 11726 11673 11727
subst 11679 11681 11561 11723 11728
= 11557 11615
= 11556 0
+ 11673 0
+ 11676 8
= 11733 0
+ 8 16
+ 113 11
+ 8 114
= 11736 11737
all 11738
spec 37 8 1100
spec 11739 0 11740
spec 35 8 11741
+ 8 11
+ 20 21
= 11744 28
= 28 45
spec 18 8 1100
spec 11746 0 11747
refl 11743
law 11749
subst 11745 11 16 11748 11750
+ 11676 0
+ 20 28
= 11752 11753
+ 136 0
= 11755 11736
all 11756
spec 26 8 1100
spec 11757 8 11758
spec 11754 0 11759
subst 11734 11743 11735 11751 11760
subst 11734 11735 11674 11742 11761
= 11556 16
= 221 0
* 238 8
* 238 20
= 11766 0
+ 1830 1830
+ 1832 1832
= 11769 0
+ 8 1830
+ 20 1832
= 11772 28
refl 11771
law 11774
subst 11773 1830 8 1843 11775
+ 0 1832
= 11769 11777
refl 11768
law 11779
subst 11778 1830 8 1843 11780
subst 11770 11771 11673 11776 11781
spec 11649 8 11650
subst 11767 11768 11673 11782 11783
= 221 1860
refl 320
law 11786
subst 11785 218 238 1454 11787
subst 11764 11765 11673 11784 11788
refl 321
law 11790
subst 11763 320 11673 11789 11791
subst 11731 11732 11674 11762 11792
refl 322
law 11794
subst 11730 321 11674 11793 11795
subst 11558 11675 11561 11729 11796
subst 11558 11561 324 11672 11797
gen 11798
gen 11799
gen 11800
mp 328 11555 11801
intro 11802
= 318 0
s 310
= 11805 0
spec 216 310 1100
subst 11806 314 316 1100 11807
= 318 177
refl 318
law 11810
subst 11809 312 310 1100 11811
subst 11804 11805 316 11808 11812
mp 319 11803 11813
intro 11814
= 314 0
+ 310 3375
= 11817 0
+ 266 1
* 218 11819
+ 11820 238
= 11821 0
+ 304 218
= 11823 0
* 218 270
+ 11825 1
= 11826 0
subst 2590 316 316 2570 2570
= 316 2561
subst 11829 1 1 1973 2570
= 11826 2
= 11825 232
refl 11825
law 11833
subst 11832 270 272 1100 11834
refl 11826
law 11836
subst 11831 11825 315 11835 11837
subst 11827 316 316 11830 11838
subst 11827 316 316 11828 11839
spec 236 266 1100
subst 11824 11826 316 11840 11841
+ 304 238
+ 304 0
= 11843 11844
refl 11843
law 11846
subst 11845 238 218 1457 11847
= 11821 3408
= 11820 232
spec 3 266 1100
refl 11820
law 11852
subst 11850 11819 266 11851 11853
refl 11821
law 11855
subst 11849 11820 304 11854 11856
subst 11822 11843 11823 11848 11857
subst 11822 11823 316 11842 11858
+ 310 3420
+ 11820 1061
= 11860 11861
+ 304 8
+ 11863 3420
+ 11820 11
= 11864 11865
all 11866
+ 11863 222
+ 266 20
* 218 11869
+ 11870 11
= 11868 11871
all 11872
all 11873
spec 230 266 1100
spec 11874 1 11875
spec 11867 57 11876
spec 11862 57 11877
subst 11818 11821 316 11859 11878
+ 310 0
= 314 11880
refl 314
law 11882
subst 11881 57 3375 3461 11883
= 314 215
refl 310
law 11886
subst 11885 310 310 11887 11883
subst 11816 314 11817 11884 11888
subst 11816 11817 316 11879 11889
mp 317 11815 11890
intro 11891
= 312 0
s 305
= 11894 0
spec 216 305 1100
subst 11895 309 310 1100 11896
= 312 177
refl 312
law 11899
subst 11898 307 305 1100 11900
subst 11893 11894 310 11897 11901
mp 313 11892 11902
intro 11903
= 309 0
+ 305 3375
= 11906 0
+ 11820 3445
= 11908 0
= 0 310
subst 11910 310 310 11887 11887
+ 304 3445
= 11912 11844
refl 11912
law 11914
subst 11913 3445 57 3446 11915
= 11908 3497
refl 11908
law 11918
subst 11917 11820 304 11854 11919
subst 11909 11912 310 11916 11920
subst 11909 310 310 11911 11921
+ 305 3420
+ 11820 5
= 11923 11924
spec 11867 1 11876
spec 11925 57 11926
subst 11907 11908 310 11922 11927
+ 305 0
= 309 11929
refl 309
law 11931
subst 11930 57 3375 3461 11932
= 309 215
refl 305
law 11935
subst 11934 305 305 11936 11932
subst 11905 309 11906 11933 11937
subst 11905 11906 310 11928 11938
mp 311 11904 11939
intro 11940
= 307 0
s 299
= 11943 0
spec 216 299 1100
subst 11944 303 305 1100 11945
= 307 177
refl 307
law 11948
subst 11947 301 299 1100 11949
subst 11942 11943 305 11946 11950
mp 308 11941 11951
intro 11952
= 303 0
+ 299 3375
= 11955 0
+ 261 1
* 218 11957
+ 11958 238
= 11959 0
+ 293 218
= 11961 0
* 218 265
+ 11963 1
= 11964 0
= 0 305
subst 11966 305 305 11936 11936
= 305 11844
subst 11968 1 1 1973 11936
= 11964 2
= 11963 232
refl 11963
law 11972
subst 11971 265 266 1100 11973
refl 11964
law 11975
subst 11970 11963 304 11974 11976
subst 11965 305 305 11969 11977
subst 11965 305 305 11967 11978
spec 236 261 1100
subst 11962 11964 305 11979 11980
+ 293 238
+ 293 0
= 11982 11983
refl 11982
law 11985
subst 11984 238 218 1457 11986
= 11959 3408
= 11958 232
spec 3 261 1100
refl 11958
law 11991
subst 11989 11957 261 11990 11992
refl 11959
law 11994
subst 11988 11958 293 11993 11995
subst 11960 11982 11961 11987 11996
subst 11960 11961 305 11981 11997
+ 299 3420
+ 11958 1061
= 11999 12000
+ 293 8
+ 12002 3420
+ 11958 11
= 12003 12004
all 12005
+ 12002 222
+ 261 20
* 218 12008
+ 12009 11
= 12007 12010
all 12011
all 12012
spec 230 261 1100
spec 12013 1 12014
spec 12006 57 12015
spec 12001 57 12016
subst 11956 11959 305 11998 12017
+ 299 0
= 303 12019
refl 303
law 12021
subst 12020 57 3375 3461 12022
= 303 215
refl 299
law 12025
subst 12024 299 299 12026 12022
subst 11954 303 11955 12023 12027
subst 11954 11955 305 12018 12028
mp 306 11953 12029
intro 12030
= 301 0
s 294
= 12033 0
spec 216 294 1100
subst 12034 298 299 1100 12035
= 301 177
refl 301
law 12038
subst 12037 296 294 1100 12039
subst 12032 12033 299 12036 12040
mp 302 12031 12041
intro 12042
= 298 0
+ 294 3375
= 12045 0
+ 11958 3445
= 12047 0
= 0 299
subst 12049 299 299 12026 12026
+ 293 3445
= 12051 11983
refl 12051
law 12053
subst 12052 3445 57 3446 12054
= 12047 3497
refl 12047
law 12057
subst 12056 11958 293 11993 12058
subst 12048 12051 299 12055 12059
subst 12048 299 299 12050 12060
+ 294 3420
+ 11958 5
= 12062 12063
spec 12006 1 12015
spec 12064 57 12065
subst 12046 12047 299 12061 12066
+ 294 0
= 298 12068
refl 298
law 12070
subst 12069 57 3375 3461 12071
= 298 215
refl 294
law 12074
subst 12073 294 294 12075 12071
subst 12044 298 12045 12072 12076
subst 12044 12045 299 12067 12077
mp 300 12043 12078
intro 12079
= 296 0
s 288
= 12082 0
spec 216 288 1100
subst 12083 292 294 1100 12084
= 296 177
refl 296
law 12087
subst 12086 290 288 1100 12088
subst 12081 12082 294 12085 12089
mp 297 12080 12090
intro 12091
= 292 0
+ 288 3375
= 12094 0
+ 255 1
* 218 12096
+ 12097 238
= 12098 0
+ 282 218
= 12100 0
* 218 259
+ 12102 1
= 12103 0
= 0 294
subst 12105 294 294 12075 12075
= 294 11983
subst 12107 1 1 1973 12075
= 12103 2
= 12102 232
refl 12102
law 12111
subst 12110 259 261 1100 12112
refl 12103
law 12114
subst 12109 12102 293 12113 12115
subst 12104 294 294 12108 12116
subst 12104 294 294 12106 12117
spec 236 255 1100
subst 12101 12103 294 12118 12119
+ 282 238
+ 282 0
= 12121 12122
refl 12121
law 12124
subst 12123 238 218 1457 12125
= 12098 3408
= 12097 232
spec 3 255 1100
refl 12097
law 12130
subst 12128 12096 255 12129 12131
refl 12098
law 12133
subst 12127 12097 282 12132 12134
subst 12099 12121 12100 12126 12135
subst 12099 12100 294 12120 12136
+ 288 3420
+ 12097 1061
= 12138 12139
+ 282 8
+ 12141 3420
+ 12097 11
= 12142 12143
all 12144
+ 12141 222
+ 255 20
* 218 12147
+ 12148 11
= 12146 12149
all 12150
all 12151
spec 230 255 1100
spec 12152 1 12153
spec 12145 57 12154
spec 12140 57 12155
subst 12095 12098 294 12137 12156
+ 288 0
= 292 12158
refl 292
law 12160
subst 12159 57 3375 3461 12161
= 292 215
refl 288
law 12164
subst 12163 288 288 12165 12161
subst 12093 292 12094 12162 12166
subst 12093 12094 294 12157 12167
mp 295 12092 12168
intro 12169
= 290 0
s 283
= 12172 0
spec 216 283 1100
subst 12173 287 288 1100 12174
= 290 177
refl 290
law 12177
subst 12176 285 283 1100 12178
subst 12171 12172 288 12175 12179
mp 291 12170 12180
intro 12181
= 287 0
+ 283 3375
= 12184 0
+ 12097 3445
= 12186 0
= 0 288
subst 12188 288 288 12165 12165
+ 282 3445
= 12190 12122
refl 12190
law 12192
subst 12191 3445 57 3446 12193
= 12186 3497
refl 12186
law 12196
subst 12195 12097 282 12132 12197
subst 12187 12190 288 12194 12198
subst 12187 288 288 12189 12199
+ 283 3420
+ 12097 5
= 12201 12202
spec 12145 1 12154
spec 12203 57 12204
subst 12185 12186 288 12200 12205
+ 283 0
= 287 12207
refl 287
law 12209
subst 12208 57 3375 3461 12210
= 287 215
refl 283
law 12213
subst 12212 283 283 12214 12210
subst 12183 287 12184 12211 12215
subst 12183 12184 288 12206 12216
mp 289 12182 12217
intro 12218
= 285 0
s 277
= 12221 0
spec 216 277 1100
subst 12222 281 283 1100 12223
= 285 177
refl 285
law 12226
subst 12225 279 277 1100 12227
subst 12220 12221 283 12224 12228
mp 286 12219 12229
intro 12230
= 281 0
+ 277 3375
= 12233 0
* 218 2683
+ 12235 238
= 12236 0
+ 271 218
= 12238 0
* 218 254
+ 12240 1
= 12241 0
= 0 283
subst 12243 283 283 12214 12214
= 283 12122
subst 12245 1 1 1973 12214
= 12241 2
= 12240 232
refl 12240
law 12249
subst 12248 254 255 1100 12250
refl 12241
law 12252
subst 12247 12240 282 12251 12253
subst 12242 283 283 12246 12254
subst 12242 283 283 12244 12255
spec 236 250 1100
subst 12239 12241 283 12256 12257
+ 271 238
= 12259 2611
refl 12259
law 12261
subst 12260 238 218 1457 12262
= 12236 3408
= 12235 232
refl 12235
law 12266
subst 12265 2683 250 2684 12267
refl 12236
law 12269
subst 12264 12235 271 12268 12270
subst 12237 12259 12238 12263 12271
subst 12237 12238 283 12258 12272
+ 277 3420
+ 12235 1061
= 12274 12275
+ 271 8
+ 12277 3420
+ 12235 11
= 12278 12279
all 12280
+ 12277 222
+ 250 20
* 218 12283
+ 12284 11
= 12282 12285
all 12286
all 12287
spec 230 250 1100
spec 12288 1 12289
spec 12281 57 12290
spec 12276 57 12291
subst 12234 12236 283 12273 12292
+ 277 0
= 281 12294
refl 281
law 12296
subst 12295 57 3375 3461 12297
= 281 215
refl 277
law 12300
subst 12299 277 277 12301 12297
subst 12232 281 12233 12298 12302
subst 12232 12233 283 12293 12303
mp 284 12231 12304
intro 12305
= 279 0
s 272
= 12308 0
spec 216 272 1100
subst 12309 276 277 1100 12310
= 279 177
refl 279
law 12313
subst 12312 274 272 1100 12314
subst 12307 12308 277 12311 12315
mp 280 12306 12316
intro 12317
= 276 0
+ 272 3375
= 12320 0
+ 12235 3445
= 12322 0
= 0 277
subst 12324 277 277 12301 12301
+ 271 3445
= 12326 2611
refl 12326
law 12328
subst 12327 3445 57 3446 12329
= 12322 3497
refl 12322
law 12332
subst 12331 12235 271 12268 12333
subst 12323 12326 277 12330 12334
subst 12323 277 277 12325 12335
+ 272 3420
+ 12235 5
= 12337 12338
spec 12281 1 12290
spec 12339 57 12340
subst 12321 12322 277 12336 12341
= 276 2634
refl 276
law 12344
subst 12343 57 3375 3461 12345
= 276 215
subst 12347 272 272 2620 12345
subst 12319 276 12320 12346 12348
subst 12319 12320 277 12342 12349
mp 278 12318 12350
intro 12351
= 274 0
s 266
= 12354 0
spec 216 266 1100
subst 12355 270 272 1100 12356
= 274 177
refl 274
law 12359
subst 12358 268 266 1100 12360
subst 12353 12354 272 12357 12361
mp 275 12352 12362
intro 12363
= 270 0
+ 266 3375
= 12366 0
+ 244 1
* 218 12368
+ 12369 238
= 12370 0
+ 260 218
= 12372 0
* 218 248
+ 12374 1
= 12375 0
subst 2640 272 272 2620 2620
= 272 2611
subst 12378 1 1 1973 2620
= 12375 2
= 12374 232
refl 12374
law 12382
subst 12381 248 250 1100 12383
refl 12375
law 12385
subst 12380 12374 271 12384 12386
subst 12376 272 272 12379 12387
subst 12376 272 272 12377 12388
spec 236 244 1100
subst 12373 12375 272 12389 12390
+ 260 238
+ 260 0
= 12392 12393
refl 12392
law 12395
subst 12394 238 218 1457 12396
= 12370 3408
= 12369 232
spec 3 244 1100
refl 12369
law 12401
subst 12399 12368 244 12400 12402
refl 12370
law 12404
subst 12398 12369 260 12403 12405
subst 12371 12392 12372 12397 12406
subst 12371 12372 272 12391 12407
+ 266 3420
+ 12369 1061
= 12409 12410
+ 260 8
+ 12412 3420
+ 12369 11
= 12413 12414
all 12415
+ 12412 222
+ 244 20
* 218 12418
+ 12419 11
= 12417 12420
all 12421
all 12422
spec 230 244 1100
spec 12423 1 12424
spec 12416 57 12425
spec 12411 57 12426
subst 12367 12370 272 12408 12427
+ 266 0
= 270 12429
refl 270
law 12431
subst 12430 57 3375 3461 12432
= 270 215
refl 266
law 12435
subst 12434 266 266 12436 12432
subst 12365 270 12366 12433 12437
subst 12365 12366 272 12428 12438
mp 273 12364 12439
intro 12440
= 268 0
s 261
= 12443 0
spec 216 261 1100
subst 12444 265 266 1100 12445
= 268 177
refl 268
law 12448
subst 12447 263 261 1100 12449
subst 12442 12443 266 12446 12450
mp 269 12441 12451
intro 12452
= 265 0
+ 261 3375
= 12455 0
+ 12369 3445
= 12457 0
= 0 266
subst 12459 266 266 12436 12436
+ 260 3445
= 12461 12393
refl 12461
law 12463
subst 12462 3445 57 3446 12464
= 12457 3497
refl 12457
law 12467
subst 12466 12369 260 12403 12468
subst 12458 12461 266 12465 12469
subst 12458 266 266 12460 12470
+ 261 3420
+ 12369 5
= 12472 12473
spec 12416 1 12425
spec 12474 57 12475
subst 12456 12457 266 12471 12476
+ 261 0
= 265 12478
refl 265
law 12480
subst 12479 57 3375 3461 12481
= 265 215
refl 261
law 12484
subst 12483 261 261 12485 12481
subst 12454 265 12455 12482 12486
subst 12454 12455 266 12477 12487
mp 267 12453 12488
intro 12489
= 263 0
s 255
= 12492 0
spec 216 255 1100
subst 12493 259 261 1100 12494
= 263 177
refl 263
law 12497
subst 12496 257 255 1100 12498
subst 12491 12492 261 12495 12499
mp 264 12490 12500
intro 12501
= 259 0
+ 255 3375
= 12504 0
+ 240 1
* 218 12506
+ 12507 238
= 12508 0
+ 249 218
= 12510 0
* 218 243
+ 12512 1
= 12513 0
= 0 261
subst 12515 261 261 12485 12485
= 261 12393
subst 12517 1 1 1973 12485
= 12513 2
= 12512 232
refl 12512
law 12521
subst 12520 243 244 1100 12522
refl 12513
law 12524
subst 12519 12512 260 12523 12525
subst 12514 261 261 12518 12526
subst 12514 261 261 12516 12527
spec 236 240 1100
subst 12511 12513 261 12528 12529
+ 249 238
= 12531 2661
refl 12531
law 12533
subst 12532 238 218 1457 12534
= 12508 3408
= 12507 232
spec 3 240 1100
refl 12507
law 12539
subst 12537 12506 240 12538 12540
refl 12508
law 12542
subst 12536 12507 249 12541 12543
subst 12509 12531 12510 12535 12544
subst 12509 12510 261 12530 12545
+ 255 3420
+ 12507 1061
= 12547 12548
+ 249 8
+ 12550 3420
+ 12507 11
= 12551 12552
all 12553
+ 12550 222
+ 240 20
* 218 12556
+ 12557 11
= 12555 12558
all 12559
all 12560
spec 230 240 1100
spec 12561 1 12562
spec 12554 57 12563
spec 12549 57 12564
subst 12505 12508 261 12546 12565
+ 255 0
= 259 12567
refl 259
law 12569
subst 12568 57 3375 3461 12570
= 259 215
refl 255
law 12573
subst 12572 255 255 12574 12570
subst 12503 259 12504 12571 12575
subst 12503 12504 261 12566 12576
mp 262 12502 12577
intro 12578
= 257 0
s 250
= 12581 0
spec 216 250 1100
subst 12582 254 255 1100 12583
= 257 177
refl 257
law 12586
subst 12585 252 250 1100 12587
subst 12580 12581 255 12584 12588
mp 258 12579 12589
intro 12590
= 254 0
+ 250 3375
= 12593 0
+ 12507 3445
= 12595 0
= 0 255
subst 12597 255 255 12574 12574
+ 249 3445
= 12599 2661
refl 12599
law 12601
subst 12600 3445 57 3446 12602
= 12595 3497
refl 12595
law 12605
subst 12604 12507 249 12541 12606
subst 12596 12599 255 12603 12607
subst 12596 255 255 12598 12608
+ 250 3420
+ 12507 5
= 12610 12611
spec 12554 1 12563
spec 12612 57 12613
subst 12594 12595 255 12609 12614
= 254 2685
refl 254
law 12617
subst 12616 57 3375 3461 12618
= 254 215
subst 12620 250 250 2670 12618
subst 12592 254 12593 12619 12621
subst 12592 12593 255 12615 12622
mp 256 12591 12623
intro 12624
= 252 0
s 244
= 12627 0
spec 216 244 1100
subst 12628 248 250 1100 12629
= 252 177
refl 252
law 12632
subst 12631 246 244 1100 12633
subst 12626 12627 250 12630 12634
mp 253 12625 12635
intro 12636
= 248 0
+ 244 3375
= 12639 0
* 218 1441
+ 12641 238
= 12642 0
+ 239 218
= 12644 0
* 218 238
+ 12646 1
= 12647 0
subst 2691 250 250 2670 2670
= 250 2661
subst 12650 1 1 1973 2670
= 12647 2
= 12646 232
refl 12646
law 12654
subst 12653 238 240 1100 12655
refl 12647
law 12657
subst 12652 12646 249 12656 12658
subst 12648 250 250 12651 12659
subst 12648 250 250 12649 12660
spec 236 57 1100
subst 12645 12647 250 12661 12662
+ 239 238
= 12664 2713
refl 12664
law 12666
subst 12665 238 218 1457 12667
= 12642 3408
= 12641 232
spec 3 57 1100
refl 12641
law 12672
subst 12670 1441 57 12671 12673
refl 12642
law 12675
subst 12669 12641 239 12674 12676
subst 12643 12664 12644 12668 12677
subst 12643 12644 250 12663 12678
+ 244 3420
+ 12641 1061
= 12680 12681
+ 239 8
+ 12683 3420
+ 12641 11
= 12684 12685
all 12686
+ 12683 222
+ 57 20
* 218 12689
+ 12690 11
= 12688 12691
all 12692
all 12693
spec 230 57 1100
spec 12694 1 12695
spec 12687 57 12696
spec 12682 57 12697
subst 12640 12642 250 12679 12698
+ 244 0
= 248 12700
refl 248
law 12702
subst 12701 57 3375 3461 12703
= 248 215
refl 244
law 12706
subst 12705 244 244 12707 12703
subst 12638 248 12639 12704 12708
subst 12638 12639 250 12699 12709
mp 251 12637 12710
intro 12711
= 246 0
s 240
= 12714 0
spec 216 240 1100
subst 12715 243 244 1100 12716
= 246 177
refl 246
law 12719
subst 12718 218 240 1100 12720
subst 12713 12714 244 12717 12721
mp 247 12712 12722
intro 12723
= 243 0
+ 240 3375
= 12726 0
+ 12641 3445
= 12728 0
= 0 244
subst 12730 244 244 12707 12707
+ 239 3445
= 12732 2713
refl 12732
law 12734
subst 12733 3445 57 3446 12735
= 12728 3497
refl 12728
law 12738
subst 12737 12641 239 12674 12739
subst 12729 12732 244 12736 12740
subst 12729 244 244 12731 12741
+ 240 3420
+ 12641 5
= 12743 12744
spec 12687 1 12696
spec 12745 57 12746
subst 12727 12728 244 12742 12747
+ 240 0
= 243 12749
refl 243
law 12751
subst 12750 57 3375 3461 12752
= 243 215
subst 12754 240 240 2722 12752
subst 12725 243 12726 12753 12755
subst 12725 12726 244 12748 12756
mp 245 12724 12757
intro 12758
= 218 0
spec 216 57 1100
subst 12760 238 240 1100 12761
= 218 177
refl 57
law 12764
subst 12763 57 57 12765 1456
subst 12760 218 240 12762 12766
mp 242 12759 12767
intro 12768
+ 3375 3375
= 12770 0
+ 1 1
* 218 12772
+ 12773 238
= 12774 0
+ 3374 218
= 12776 0
* 218 3445
+ 12778 1
= 12779 0
= 0 240
subst 12781 240 240 2722 2722
= 240 2713
subst 12783 1 1 1973 2722
= 12779 2
= 12778 232
refl 12778
law 12787
subst 12786 3445 57 3446 12788
refl 12779
law 12790
subst 12785 12778 239 12789 12791
subst 12780 240 240 12784 12792
subst 12780 240 240 12782 12793
spec 236 1 1100
subst 12777 12779 240 12794 12795
+ 3374 238
= 12797 3420
refl 12797
law 12799
subst 12798 238 218 1457 12800
= 12774 3408
= 12773 232
spec 6 1 1100
refl 12773
law 12805
subst 12803 12772 1 12804 12806
refl 12774
law 12808
subst 12802 12773 3374 12807 12809
subst 12775 12797 12776 12801 12810
subst 12775 12776 240 12796 12811
+ 3375 3420
+ 12773 1061
= 12813 12814
+ 3374 8
+ 12816 3420
+ 12773 11
= 12817 12818
all 12819
+ 12816 222
+ 1 20
* 218 12822
+ 12823 11
= 12821 12824
all 12825
all 12826
spec 230 1 1100
spec 12827 1 12828
spec 12820 57 12829
spec 12815 57 12830
subst 12771 12774 240 12812 12831
+ 3375 57
+ 3375 0
= 12833 12834
refl 12833
law 12836
subst 12835 57 3375 3461 12837
= 238 215
subst 12839 57 3375 3461 1453
subst 1440 12833 12770 12838 12840
subst 1440 12770 240 12832 12841
mp 241 12769 12842
intro 12843
+ 320 218
= 12845 0
+ 0 0
+ 57 12847
+ 57 12848
+ 8 57
* 218 12850
+ 12851 1
= 0 12852
= 12852 0
+ 12849 1
add0 12849
law 12856
= 12852 2
= 12851 0
* 238 1061
* 238 1851
= 12861 0
+ 1061 1061
+ 1851 1851
= 12864 0
+ 0 1061
+ 57 12866
+ 8 1851
+ 57 12868
= 12869 1061
+ 8 1061
+ 57 11
= 12871 12872
spec 37 0 1100
spec 36 57 12874
spec 12873 0 12875
refl 12867
law 12877
subst 12870 12866 12848 12876 12878
+ 1851 0
= 12880 12872
all 12881
spec 26 57 1100
spec 12882 0 12883
spec 12881 1061 12884
subst 12865 12867 12849 12879 12885
* 57 1061
+ 12887 12887
* 57 1851
+ 12889 12889
= 12890 0
+ 1061 12887
+ 1851 12889
= 12893 12880
= 12889 0
* 57 57
+ 12896 61
+ 12896 1830
= 12898 0
+ 57 61
+ 57 1830
= 12901 1061
spec 62 0 1100
refl 12900
law 12904
subst 12902 61 0 12903 12905
+ 0 1830
= 12898 12907
spec 62 57 1100
refl 12897
law 12910
subst 12908 12896 57 12909 12911
subst 12899 12900 1061 12906 12912
= 12887 12897
* 57 11
+ 1830 61
= 12915 12916
all 12917
spec 80 57 1100
spec 12918 57 12919
spec 12914 0 12920
subst 12895 12897 1061 12913 12921
refl 12892
law 12923
subst 12894 12887 1061 12922 12924
+ 0 12889
= 12890 12926
refl 12888
law 12928
subst 12927 12887 1061 12922 12929
subst 12891 12892 12863 12925 12930
spec 11649 1061 11650
subst 12862 12888 12863 12931 12932
subst 12862 12863 12849 12886 12933
* 238 215
* 238 12850
= 12936 11647
spec 18 0 1100
spec 17 57 12938
refl 12935
law 12940
subst 12937 215 1061 12939 12941
* 0 12850
= 12851 12943
refl 234
law 12945
subst 12944 218 238 1454 12946
subst 12859 12935 12860 12942 12947
subst 12859 12860 12849 12934 12948
refl 235
law 12950
subst 12858 234 12849 12949 12951
subst 12854 12855 12849 12857 12952
subst 12853 235 12849 12953 12951
+ 12847 238
+ 11673 238
= 12956 0
+ 57 1061
+ 0 12958
+ 57 1851
+ 8 12960
= 12961 0
spec 12873 1061 12875
subst 12962 12867 12849 12879 12963
+ 0 3408
+ 8 238
+ 8 12966
= 12967 11
= 12966 0
+ 57 215
+ 57 12850
= 12971 1061
refl 12970
law 12973
subst 12972 215 1061 12939 12974
spec 12873 57 12875
subst 12969 12970 12958 12975 12976
refl 12965
law 12978
subst 12968 3408 12958 12977 12979
= 11732 11743
spec 26 0 1100
spec 25 0 12982
spec 12981 238 12983
subst 12957 12965 12959 12980 12984
subst 12957 12959 12849 12964 12985
+ 12847 218
+ 11673 218
= 12988 11732
refl 12987
law 12990
subst 12989 218 238 1454 12991
+ 0 218
= 12845 12993
= 320 0
= 11765 0
= 11768 0
+ 0 61
= 11771 11
refl 12998
law 13000
subst 12999 61 0 12903 13001
= 11768 12907
refl 11648
law 13004
subst 13003 61 0 12903 13005
subst 12997 12998 12847 13002 13006
spec 11649 0 11650
subst 12996 11648 12847 13007 13008
= 320 70
refl 232
law 13011
subst 13010 218 238 1454 13012
subst 12995 11647 12847 13009 13013
refl 233
law 13015
subst 12994 232 12847 13014 13016
subst 12846 12987 12955 12992 13017
subst 12846 12955 12849 12986 13018
subst 12846 12849 235 12954 13019
gen 13020
mp 237 12844 13021
intro 13022
+ 1120 20
+ 13024 220
= 13025 0
+ 113 113
+ 20 13027
+ 20 13028
+ 8 13029
+ 0 13030
+ 128 113
* 218 13032
+ 13033 21
= 0 13034
= 13034 0
+ 13029 16
+ 128 128
+ 113 13038
+ 113 13039
+ 8 20
+ 13040 13041
= 13042 0
+ 8 13028
+ 0 13044
+ 20 13045
+ 20 13039
+ 8 13047
+ 113 13048
= 13049 0
+ 20 13044
+ 0 13051
+ 113 13047
+ 8 13053
= 13054 11
+ 113 28
+ 20 114
= 13056 13057
+ 128 11
+ 8 129
= 13059 13060
all 13061
spec 37 20 1100
spec 13062 8 13063
spec 13058 13028 13064
refl 13052
law 13066
subst 13055 13051 13030 13065 13067
spec 13062 0 13063
spec 11738 13044 13069
subst 13050 13052 13031 13068 13070
+ 13028 16
+ 20 13072
+ 13039 13041
+ 113 13074
= 13075 114
= 13074 0
+ 8 13027
+ 0 13078
+ 20 13079
+ 20 13038
+ 8 13081
+ 113 13082
= 13083 0
+ 20 13078
+ 0 13085
+ 113 13081
+ 8 13087
= 13088 11
spec 13058 13027 13064
refl 13086
law 13091
subst 13089 13085 13044 13090 13092
spec 11738 13078 13069
subst 13084 13086 13045 13093 13094
+ 13027 16
+ 20 13096
+ 13038 13041
+ 113 13098
= 13099 114
= 13098 0
+ 8 113
+ 0 13102
+ 113 13103
+ 20 128
+ 8 13105
+ 128 13106
= 13107 0
+ 113 13102
+ 0 13109
+ 128 13105
+ 8 13111
= 13112 11
+ 128 28
+ 20 129
= 13114 13115
+ 1139 11
+ 1139 0
+ 8 13118
= 13117 13119
all 13120
spec 37 113 1100
spec 13121 8 13122
spec 13116 113 13123
refl 13110
law 13125
subst 13113 13109 13078 13124 13126
spec 13121 0 13122
spec 13061 13102 13128
subst 13108 13110 13079 13127 13129
+ 113 16
+ 113 13131
+ 128 13041
+ 128 13133
= 13134 129
= 13133 0
+ 0 136
+ 8 134
= 13138 11
spec 1865 8 1866
refl 13137
law 13141
subst 13139 136 13102 13140 13142
spec 13061 8 13128
subst 13136 13137 13103 13143 13144
refl 13132
law 13146
subst 13135 13131 13103 13145 13147
+ 13038 0
+ 128 129
= 13149 13150
+ 1139 8
+ 13152 0
= 13153 13117
all 13154
spec 26 113 1100
spec 13155 113 13156
spec 13151 16 13157
subst 13101 13132 13104 13148 13158
subst 13101 13104 13079 13130 13159
refl 13097
law 13161
subst 13100 13096 13079 13160 13162
+ 13039 0
+ 113 13149
= 13164 13165
+ 128 8
+ 13167 0
= 13168 13059
all 13169
spec 26 20 1100
spec 13170 13027 13171
spec 13166 16 13172
subst 13077 13097 13080 13163 13173
subst 13077 13080 13045 13095 13174
refl 13073
law 13176
subst 13076 13072 13045 13175 13177
+ 13040 0
+ 113 13164
= 13179 13180
spec 13170 13028 13171
spec 13181 16 13182
subst 13043 13073 13046 13178 13183
subst 13043 13046 13031 13071 13184
+ 13029 11
+ 13040 21
= 13187 13179
refl 13186
law 13189
subst 13188 11 16 11748 13190
+ 0 21
= 13034 13192
= 13033 0
+ 20 113
* 238 13195
+ 113 128
* 238 13197
= 13198 0
+ 13195 13195
+ 13197 13197
= 13201 0
+ 113 13195
+ 20 13203
+ 128 13197
+ 113 13205
= 13206 114
+ 128 114
+ 113 129
= 13208 13209
spec 13121 20 13122
spec 13210 113 13211
refl 13204
law 13213
subst 13207 13203 13028 13212 13214
+ 13197 0
= 13216 13209
spec 13170 113 13171
spec 13217 13195 13218
subst 13202 13204 13029 13215 13219
* 57 13195
+ 13221 13221
* 57 13197
+ 13223 13223
= 13224 0
+ 13195 13221
+ 13197 13223
= 13227 13216
= 13223 0
* 57 113
+ 1832 13230
* 57 128
+ 13230 13232
= 13233 0
+ 20 13230
+ 113 13232
= 13236 114
spec 62 113 1100
refl 13235
law 13239
subst 13237 13230 113 13238 13240
+ 0 13232
= 13233 13242
spec 62 20 1100
refl 13231
law 13245
subst 13243 1832 20 13244 13246
subst 13234 13235 13195 13241 13247
* 57 114
+ 13230 61
= 13249 13250
spec 12918 20 12919
spec 13251 113 13252
subst 13229 13231 13195 13248 13253
refl 13226
law 13255
subst 13228 13221 13195 13254 13256
+ 0 13223
= 13224 13258
refl 13222
law 13260
subst 13259 13221 13195 13254 13261
subst 13225 13226 13200 13257 13262
spec 11649 13195 11650
subst 13199 13222 13200 13263 13264
subst 13199 13200 13029 13220 13265
* 238 224
* 238 13032
= 13268 11647
spec 1865 20 1866
refl 13267
law 13271
subst 13269 224 13195 13270 13272
* 0 13032
= 13033 13274
refl 225
law 13276
subst 13275 218 238 1454 13277
subst 13194 13267 13196 13273 13278
subst 13194 13196 13029 13266 13279
refl 226
law 13281
subst 13193 225 13029 13280 13282
subst 13036 13186 13037 13191 13283
subst 13036 13037 13031 13185 13284
subst 13035 226 13031 13285 13282
+ 0 11676
+ 13078 13287
+ 13081 13078
= 13289 0
+ 0 13029
+ 8 13291
spec 35 13029 11741
+ 13027 13287
+ 8 13294
+ 13038 13078
+ 20 13296
= 13297 28
= 13296 0
+ 20 13195
+ 0 13300
+ 113 13301
+ 113 13197
+ 8 13303
+ 128 13304
= 13305 0
+ 113 13300
+ 0 13307
+ 128 13303
+ 8 13309
= 13310 11
= 13309 0
spec 13210 13195 13211
subst 13312 13204 13029 13215 13313
refl 13308
law 13315
subst 13311 13307 13029 13314 13316
spec 13061 13300 13128
subst 13306 13308 13291 13317 13318
+ 113 13287
+ 113 13320
+ 128 13078
+ 128 13322
= 13323 129
= 13322 0
+ 113 11676
+ 0 13326
+ 128 13027
+ 8 13328
= 13329 11
= 13328 0
+ 20 224
+ 113 13032
= 13333 114
refl 13332
law 13335
subst 13334 224 13195 13270 13336
spec 13210 20 13211
subst 13331 13332 13300 13337 13338
refl 13327
law 13340
subst 13330 13326 13300 13339 13341
spec 13061 11676 13128
subst 13325 13327 13301 13342 13343
refl 13321
law 13345
subst 13324 13320 13301 13344 13346
spec 13151 13287 13157
subst 13299 13321 13302 13347 13348
subst 13299 13302 13291 13319 13349
refl 13295
law 13351
subst 13298 13294 13291 13350 13352
+ 13081 0
+ 20 13149
= 13354 13355
spec 11757 13027 11758
spec 13356 13287 13357
subst 13290 13295 13292 13353 13358
subst 13290 13292 13031 13293 13359
+ 13078 222
+ 13081 220
= 13362 13354
= 220 0
+ 13027 8
= 13365 0
+ 20 45
spec 11738 20 13069
+ 113 136
= 13369 114
+ 0 113
= 114 13371
spec 18 20 1100
spec 13372 0 13373
refl 11753
law 13375
subst 13370 28 45 13374 13376
+ 13027 0
+ 113 114
= 13378 13379
spec 13170 20 13171
spec 13380 0 13381
subst 13366 11753 13367 13377 13382
subst 13366 13367 13287 13368 13383
= 220 16
= 219 0
* 238 113
= 13387 0
+ 13230 13230
= 13389 0
+ 113 13230
= 13391 114
refl 11772
law 13393
subst 13392 1832 20 13244 13394
+ 0 13230
= 13389 13396
refl 11769
law 13398
subst 13397 1832 20 13244 13399
subst 13390 11772 11676 13395 13400
spec 11649 20 11650
subst 13388 11769 11676 13401 13402
= 219 11616
refl 221
law 13405
subst 13404 218 238 1454 13406
subst 13386 11766 11676 13403 13407
refl 222
law 13409
subst 13385 221 11676 13408 13410
subst 13364 11752 13287 13384 13411
refl 13361
law 13413
subst 13363 222 13287 13412 13414
+ 0 220
= 13025 13416
= 13024 0
+ 13038 20
= 13419 0
+ 128 134
= 13421 129
refl 13369
law 13423
subst 13422 136 13102 13140 13424
spec 13151 8 13157
subst 13420 13369 13109 13425 13426
subst 13420 13109 13078 13124 13427
= 13024 45
= 1120 0
* 238 128
= 13431 0
+ 13232 13232
= 13433 0
+ 128 13232
= 13435 129
refl 13391
law 13437
subst 13436 13230 113 13238 13438
= 13433 13242
refl 13389
law 13441
subst 13440 13230 113 13238 13442
subst 13434 13391 13027 13439 13443
spec 11649 113 11650
subst 13432 13389 13027 13444 13445
= 1120 1680
refl 219
law 13448
subst 13447 218 238 1454 13449
subst 13430 13387 13027 13446 13450
refl 220
law 13452
subst 13429 219 13027 13451 13453
subst 13418 13365 13078 13428 13454
refl 223
law 13456
subst 13417 220 13078 13455 13457
subst 13026 13361 13288 13415 13458
subst 13026 13288 13031 13360 13459
subst 13026 13031 226 13286 13460
gen 13461
gen 13462
gen 13463
gen 13464
mp 231 13023 13465
intro 13466
= 9 0
= 0 12850
refl 215
law 13470
subst 13469 215 1061 12939 13471
= 12850 0
s 2
+ 8 1
s 13475
= 13476 177
add0 0
law 13478
refl 13474
law 13480
subst 13477 2 0 13479 13481
addS 0 1
law 13483
subst 13473 13474 177 13482 13484
subst 13469 215 177 13485 13471
subst 13468 215 1061 12939 13486
subst 13468 1061 215 13472 13487
gen 13488
mp 217 13467 13489
intro 13490
* 75 75
= 13492 0
* 0 209
* 0 13494
* 1258 209
= 0 13496
= 13496 0
* 0 70
* 8 13499
* 8 11559
* 20 13501
= 13502 0
* 8 70
* 0 13504
* 20 11559
* 8 13506
= 13507 65
= 13506 0
* 70 8
* 11559 0
* 8 76
= 13511 13512
spec 92 0 1100
spec 91 8 13514
spec 13513 8 13515
* 65 8
* 75 20
= 13518 1860
= 76 1860
spec 72 8 1100
spec 13520 0 13521
refl 13517
law 13523
subst 13519 65 70 13522 13524
= 0 13518
* 149 0
* 113 65
= 13527 13528
all 13529
spec 92 8 1100
spec 13530 0 13531
spec 90 8 13532
subst 13526 13517 13504 13533 13524
subst 13509 13517 13510 13525 13534
subst 13509 13510 13494 13516 13535
refl 13505
law 13537
subst 13508 13504 13494 13536 13538
* 70 70
spec 13513 70 13515
* 65 70
* 75 11559
* 0 11559
= 13543 13544
refl 13542
law 13546
subst 13545 65 70 13522 13547
= 0 13543
spec 90 70 13532
subst 13549 13542 13500 13550 13547
subst 13503 13542 13540 13548 13551
subst 13503 13540 13505 13541 13552
subst 13503 13505 13495 13539 13553
* 8 210
* 8 13555
* 20 209
* 20 13557
= 13558 76
= 13557 0
* 0 65
* 8 75
= 13562 65
refl 13561
law 13564
subst 13563 65 70 13522 13565
* 70 0
spec 13513 0 13515
* 65 0
* 75 8
= 13570 70
refl 13569
law 13572
subst 13571 65 70 13522 13573
= 0 13570
spec 90 0 13532
subst 13575 13569 13555 13576 13573
subst 13560 13569 13567 13574 13577
subst 13560 13567 13561 13568 13578
subst 13560 13561 13499 13566 13579
refl 13556
law 13581
subst 13559 13555 13499 13580 13582
* 1258 0
* 20 76
= 13584 13585
spec 13530 8 13531
spec 13586 210 13587
subst 13498 13556 13500 13583 13588
subst 13498 13500 13495 13554 13589
refl 211
law 13591
subst 13497 211 13495 13590 13592
* 11559 11559
= 13594 0
subst 13595 13505 13495 13539 13541
* 70 65
* 11559 75
= 13598 13511
refl 13597
law 13600
subst 13599 65 70 13522 13601
* 0 75
= 13492 13603
refl 208
law 13605
subst 13604 65 70 13522 13606
subst 13493 13597 13540 13602 13607
subst 13493 13540 13495 13596 13608
subst 13493 13495 211 13593 13609
gen 13610
gen 13611
mp 214 13491 13612
intro 13613
= 0 8
imp 13615 95
spec 199 0 1100
spec 198 8 13617
imp 122 95
= 11 113
imp 13620 95
all 13621
imp 13622 95
imp 13619 13623
spec 190 8 1100
spec 13624 0 13625
mp 184 13626 1100
mp 188 13618 13627
= 20 0
imp 13629 122
spec 111 8 1100
spec 13630 0 13631
refl 0
law 13633
subst 13615 0 8 1100 13634
mp 105 13632 13635
mp 109 1100 13636
intro 13637
mp 13616 13628 13638
intro 13639
gen 13640
gen 13641
mp 207 13614 13642
intro 13643
= 1371 20
imp 13645 95
all 13646
imp 13647 95
spec 182 0 1100
mp 176 13649 1100
spec 1058 0 1100
+ 1055 8
= 13652 0
= 0 113
= 0 134
refl 136
law 13656
subst 13655 136 20 1100 13657
refl 20
law 13659
subst 13654 20 136 13658 13660
= 13652 129
= 0 20
refl 8
law 13664
subst 13663 8 177 1100 13665
+ 57 13371
+ 113 177
+ 128 9
= 0 13669
= 13669 0
+ 113 1061
+ 128 1851
= 13673 0
+ 57 114
+ 57 13167
= 13676 1061
spec 1865 0 1866
refl 13675
law 13679
subst 13677 114 13371 13678 13680
+ 128 1061
+ 57 129
= 13682 13683
spec 13121 57 13122
spec 13684 0 13685
subst 13674 13675 13667 13681 13686
= 13669 129
refl 13668
law 13689
subst 13688 177 1061 13487 13690
subst 13671 13672 13667 13687 13691
subst 13670 13668 13667 13692 13690
+ 1825 0
+ 1827 8
= 13695 0
+ 1827 0
= 13697 13683
spec 12882 113 12883
spec 13698 0 13699
subst 13696 13675 13667 13681 13700
= 13652 16
refl 1371
law 13703
subst 13702 1370 1825 1887 13704
subst 13653 13694 13667 13701 13705
subst 13653 13667 13668 13693 13706
subst 13662 177 8 13666 13707
subst 13653 136 20 13661 13708
mp 13645 13651 13709
intro 13710
mp 1060 1100 13711
intro 13712
gen 13713
mp 180 13650 13714
intro 13715
dne 13716
mp 13648 1100 13717
intro 13718
= 113 0
= 113 114
subst 13615 0 1 1100 13634
= 0 1871
+ 20 1
add0 20
law 13725
refl 13724
law 13727
subst 13723 13724 20 13726 13728
subst 13721 1 0 13722 13729
subst 13720 28 8 1100 13730
mp 40 1100 13731
intro 13732
dne 13733
mp 13648 1100 13734
intro 13735
mp 176 13719 13736
intro 13737
dne 13738
mp 13648 1100 13739
intro 13740
gen 13741
mp 108 1100 13742
intro 13743
dne 13744
intro 13745
intro 13746
gen 13747
gen 13748
mp 200 13644 13749
intro 13750
imp 196 95
= 11 160
imp 13753 95
all 13754
imp 13755 95
imp 13752 13756
all 13757
imp 190 13758
all 13759
imp 103 95
= 11 1
imp 13762 95
all 13763
imp 13764 95
imp 13761 13765
all 13766
ind 190
spec 103 0 1100
mp 103 1100 13769
intro 13770
dne 13771
intro 13772
gen 13773
mp 13767 13768 13774
= 28 1370
imp 13776 95
all 13777
imp 13778 95
= 11 1055
imp 13780 95
all 13781
imp 13782 95
spec 167 0 1100
spec 166 20 13784
= 129 8
imp 13786 95
all 13787
imp 13788 95
imp 13789 95
= 11 128
imp 13791 95
all 13792
imp 13793 95
imp 13790 13794
spec 13795 0 1100
= 1056 8
imp 13797 95
all 13798
imp 13799 95
= 1056 9
imp 13801 95
all 13802
imp 13803 95
imp 13789 13804
spec 167 20 1100
spec 13805 0 13806
mp 122 13807 1100
subst 13800 177 8 13666 13808
mp 13648 1100 13809
intro 13810
mp 13619 13796 13811
mp 13623 13785 13812
subst 13783 177 8 13666 13813
mp 13779 1100 13814
intro 13815
gen 13816
mp 180 13650 13817
intro 13818
dne 13819
mp 13756 1100 13820
intro 13821
= 11 1370
imp 13823 95
all 13824
imp 13825 95
spec 103 9 1100
subst 13826 1 0 13722 13827
mp 13756 1100 13828
intro 13829
mp 176 13822 13830
intro 13831
dne 13832
intro 13833
gen 13834
intro 13835
gen 13836
mp 13760 13775 13837
mp 191 13751 13838
intro 13839
= 177 1
imp 13841 95
= 9 177
imp 13843 95
all 13844
imp 13845 95
imp 13842 13846
imp 182 13847
all 13848
= 1 1
imp 13850 95
= 1 177
imp 13852 95
all 13853
imp 13854 95
imp 13851 13855
ind 182
mp 13850 1100 1973
intro 13858
dne 13859
intro 13860
mp 13856 13857 13861
= 177 177
spec 13844 0 1100
refl 177
law 13865
mp 13863 13864 13866
intro 13867
intro 13868
intro 13869
gen 13870
mp 13849 13862 13871
mp 183 13840 13872
intro 13873
nz 0
law 13875
+ 8 177
= 13877 13475
+ 0 9
= 13879 2
= 9 1
imp 13880 13881
+ 0 160
= 13883 16
= 160 8
imp 13884 13885
all 13886
spec 49 177 1100
spec 13887 1 13888
spec 13882 8 13889
+ 20 9
= 13891 0
+ 160 8
= 13893 0
= 0 13724
add0 8
law 13896
refl 13475
law 13898
subst 13895 13475 8 13897 13899
subst 13894 8 13475 13900 1100
+ 57 16
= 0 13893
+ 12689 8
= 13904 0
+ 57 21
= 13906 1061
refl 12872
law 13908
subst 13907 11 16 11748 13909
+ 12689 0
+ 57 28
= 13911 13912
spec 12882 8 12883
spec 13913 0 13914
subst 13905 12872 13902 13910 13915
= 13893 16
= 160 0
spec 11746 57 11747
+ 20 57
= 0 13920
= 13920 0
s 13724
= 13923 177
refl 13476
law 13925
subst 13924 13475 8 13897 13926
addS 8 1
law 13928
subst 13922 13476 9 13927 13929
refl 12850
law 13931
subst 13921 12850 9 13930 13932
subst 13918 12850 1851 13919 13933
refl 10
law 13935
subst 13917 9 1851 13934 13936
subst 13894 12880 13902 13916 13937
subst 13903 10 13902 13938 13936
+ 20 1851
= 13940 0
+ 20 1061
= 13942 13912
spec 11739 57 11740
spec 13943 0 13944
subst 13941 12872 13902 13910 13945
= 13891 28
refl 13877
law 13948
subst 13947 177 1061 13487 13949
subst 13892 12871 13902 13946 13950
subst 13892 13902 10 13939 13951
subst 13892 10 13475 13901 13952
mp 13878 13890 13953
mp 13841 13876 13954
mp 95 1100 13955
intro 13956
gen 13957
mp 171 1100 13958
intro 13959
dne 13960
intro 13961
gen 13962
mp 174 13874 13963
intro 13964
= 1371 160
imp 13966 95
all 13967
imp 13968 95
spec 13967 0 1100
+ 1370 8
= 13971 177
= 0 136
refl 28
law 13974
subst 13973 28 8 1100 13975
subst 13663 8 28 13976 13665
= 13971 0
+ 57 45
s 28
s 136
= 0 13981
= 13981 0
+ 45 57
+ 13102 57
= 13985 0
+ 0 12689
spec 12873 20 12875
+ 0 13920
+ 8 1863
= 13990 11
spec 13372 57 13373
refl 13989
law 13993
subst 13991 13920 12689 13992 13994
+ 13102 0
= 13996 11737
spec 25 20 12982
spec 13997 57 13998
subst 13986 13989 13987 13995 13999
subst 13986 13987 13979 13988 14000
s 45
= 0 13985
+ 45 1
s 14004
+ 13102 1
s 14006
= 14007 177
add0 45
law 14009
refl 14005
law 14011
subst 14008 14004 45 14010 14012
addS 45 1
law 14014
subst 13986 14005 14002 14013 14015
refl 13984
law 14017
subst 14003 13984 14002 14016 14018
= 13981 177
refl 13980
law 14021
subst 14020 28 45 13374 14022
subst 13983 14002 13984 14019 14023
subst 13983 13984 13979 14001 14024
subst 13982 13980 13979 14025 14022
+ 1825 8
= 14027 0
+ 57 136
= 14029 1061
refl 13912
law 14031
subst 14030 28 45 13374 14032
= 13694 13675
spec 12882 20 12883
spec 14034 0 14035
subst 14028 13912 13979 14033 14036
= 13971 16
= 1370 0
= 0 1863
= 1863 0
= 1872 177
refl 13923
law 14043
subst 14042 13724 20 13726 14044
addS 20 1
law 14046
subst 14041 13923 160 14045 14047
refl 13920
law 14049
subst 14040 13920 160 14048 14050
subst 14039 13920 12689 13992 14051
refl 161
law 14053
subst 14038 160 12689 14052 14054
subst 13978 13911 13979 14037 14055
subst 13978 13979 13980 14026 14056
subst 13972 28 8 13977 14057
mp 162 13970 14058
intro 14059
mp 13969 1100 14060
intro 14061
gen 14062
mp 108 1100 14063
intro 14064
dne 14065
intro 14066
gen 14067
gen 14068
mp 168 13965 14069
intro 14070
= 1761 147
imp 14072 95
all 14073
imp 14074 95
= 1777 1599
imp 14076 95
all 14077
imp 14078 95
+ 1667 1679
+ 1599 14080
= 14081 147
spec 14077 14080 1100
+ 1672 70
+ 1618 14084
= 14085 11616
= 0 1139
+ 1412 20
= 0 14088
refl 13152
law 14090
subst 14089 13152 128 1100 14091
refl 128
law 14093
subst 14087 128 13152 14092 14094
* 14088 8
+ 1672 14096
+ 1618 14097
* 14088 0
= 14098 14099
= 0 13167
refl 114
law 14102
subst 14101 114 20 1100 14103
subst 13654 20 114 14104 13660
= 14098 0
* 0 1139
* 113 1139
+ 1667 14108
+ 14107 14109
+ 70 14110
* 13152 114
* 14088 13167
= 0 14113
= 14113 0
+ 8 1139
* 14116 13371
+ 20 1412
+ 8 128
* 14118 14119
= 14120 0
+ 70 1667
+ 14107 14108
+ 14122 14123
+ 11559 1672
* 8 1412
* 128 1412
+ 14126 14127
+ 14125 14128
= 14129 0
+ 1667 14123
+ 70 14131
+ 1672 14128
+ 11559 14133
+ 11559 0
= 14134 14135
+ 14126 0
+ 1672 14137
+ 14126 1673
= 14138 14139
+ 14108 11
+ 14108 0
+ 8 14142
= 14141 14143
all 14144
spec 37 1667 1100
spec 14145 14107 14146
spec 14140 14108 14147
refl 14132
law 14149
subst 14136 14131 14110 14148 14150
+ 14125 0
+ 11559 1673
= 14152 14153
+ 11568 8
+ 14155 0
+ 11568 11
= 14156 14157
all 14158
spec 26 70 1100
spec 14159 1667 14160
spec 14154 14123 14161
subst 14130 14132 14111 14151 14162
* 8 13371
* 1139 13371
+ 14164 14165
* 20 14119
* 1412 14119
+ 14167 14168
= 14169 0
+ 14122 14165
+ 14125 14168
= 14172 14152
= 14168 0
* 1139 0
+ 14175 1599
* 1412 8
+ 14177 1618
= 14178 0
+ 14107 1599
+ 14126 1618
= 14181 14137
* 1412 0
* 0 1412
= 14183 14184
spec 72 1139 1100
spec 14185 113 14186
refl 14180
law 14188
subst 14182 1599 14108 14187 14189
+ 0 1618
= 14178 14191
spec 14185 0 14186
refl 14176
law 14194
subst 14192 14175 14107 14193 14195
subst 14179 14180 14123 14190 14196
* 1412 11
+ 14177 14183
= 14198 14199
* 1792 11
* 1792 8
* 1792 0
+ 14202 14203
= 14201 14204
all 14205
spec 80 1139 1100
spec 14206 0 14207
spec 14200 113 14208
subst 14174 14176 14123 14197 14209
refl 14171
law 14211
subst 14173 14165 14123 14210 14212
+ 0 14168
= 14169 14214
= 14167 0
+ 65 1667
+ 75 1672
= 14218 1674
refl 14217
law 14220
subst 14219 65 70 13522 14221
all 11726
spec 80 8 1100
spec 14223 0 14224
spec 78 113 14225
subst 14216 14217 14122 14222 14226
refl 14166
law 14228
subst 14215 14164 14122 14227 14229
subst 14170 14171 14124 14213 14230
* 14118 0
+ 76 14183
= 14232 14233
* 136 0
+ 11615 65
= 14235 14236
all 14237
spec 86 8 1100
spec 14238 1139 14239
spec 14234 13371 14240
subst 14121 14166 14124 14231 14241
subst 14121 14124 14111 14163 14242
* 14116 114
* 14118 13167
= 14245 14232
refl 14244
law 14247
subst 14246 114 13371 13678 14248
* 0 13167
= 14113 14250
+ 1412 0
+ 0 1412
= 14252 14253
spec 18 1139 1100
spec 14254 8 14255
refl 14112
law 14257
subst 14251 13152 14116 14256 14258
subst 14115 14244 14117 14249 14259
subst 14115 14117 14111 14243 14260
subst 14114 14112 14111 14261 14258
+ 14107 1667
+ 70 14263
+ 14108 14264
+ 14126 1672
+ 11559 14266
+ 14127 14267
= 14268 0
+ 14108 14263
+ 70 14270
+ 14127 14266
+ 11559 14272
= 14273 14135
= 14272 0
+ 14108 1667
+ 14107 14276
+ 14127 1672
+ 14126 14278
= 14279 14137
+ 14127 0
+ 0 14127
= 14281 14282
spec 18 14108 1100
spec 14283 1667 14284
refl 14277
law 14286
subst 14280 14276 14109 14285 14287
+ 14127 14137
+ 14126 14281
= 14289 14290
* 1139 1792
+ 14292 11
+ 14292 0
+ 8 14294
= 14293 14295
all 14296
spec 37 14108 1100
spec 14297 14107 14298
spec 14291 1667 14299
subst 14275 14277 14110 14288 14300
refl 14271
law 14302
subst 14274 14270 14110 14301 14303
+ 14127 14135
+ 11559 14281
= 14305 14306
spec 14297 70 14298
spec 14307 14263 14308
subst 14269 14271 14111 14304 14309
* 13152 0
+ 1667 14311
+ 14108 14312
+ 14127 14097
= 14314 14281
= 14097 0
+ 70 14107
+ 1667 14317
+ 11559 14126
+ 1672 14319
= 14320 0
+ 1667 14107
+ 70 14322
+ 1672 14126
+ 11559 14324
= 14325 14135
spec 1675 14107 1676
refl 14323
law 14328
subst 14326 14322 14263 14327 14329
+ 1672 14135
= 14331 14153
spec 14145 70 14146
spec 14332 14107 14333
subst 14321 14323 14264 14330 14334
= 14097 1673
= 14096 0
* 14116 0
* 14118 8
= 14339 0
+ 65 14175
+ 75 14177
= 14342 0
+ 70 14175
+ 11559 14177
= 14345 14135
refl 14344
law 14347
subst 14346 14175 14107 14193 14348
+ 0 14177
= 14342 14350
refl 14341
law 14352
subst 14351 65 70 13522 14353
subst 14343 14344 14317 14349 14354
spec 14234 0 14240
subst 14340 14341 14317 14355 14356
= 14096 70
refl 14311
law 14359
subst 14358 13152 14116 14256 14360
subst 14337 14338 14317 14357 14361
refl 14312
law 14363
subst 14336 14311 14317 14362 14364
subst 14316 14318 14264 14335 14365
refl 14313
law 14367
subst 14315 14312 14264 14366 14368
+ 0 14097
= 14098 14370
+ 1599 14312
refl 14372
law 14373
subst 14371 1599 14108 14187 14374
subst 14106 14313 14265 14369 14375
subst 14106 14265 14111 14310 14376
subst 14106 14111 14112 14262 14377
subst 14100 114 20 14105 14378
subst 14086 13152 128 14095 14379
mp 14082 14083 14380
intro 14381
mp 14079 1100 14382
intro 14383
gen 14384
mp 117 1100 14385
intro 14386
dne 14387
mp 14075 1100 14388
intro 14389
gen 14390
mp 132 1100 14391
intro 14392
dne 14393
intro 14394
intro 14395
gen 14396
gen 14397
gen 14398
gen 14399
mp 159 14071 14400
intro 14401
+ 1139 113
+ 14403 0
= 14404 134
imp 14405 95
all 14406
imp 14407 95
+ 1412 128
+ 14409 0
= 14410 14403
imp 14411 95
all 14412
imp 14413 95
+ 14403 11
= 14415 134
spec 14412 11 1100
+ 14409 21
= 14418 13371
+ 14088 0
= 14418 14420
= 14418 0
+ 113 1139
+ 8 14423
+ 0 14424
+ 13152 114
+ 14088 13167
= 0 14427
= 14427 0
+ 14116 13371
+ 14118 14119
= 14431 0
+ 0 14423
+ 8 14433
spec 35 14423 11741
+ 1139 13371
+ 8 14436
+ 1412 14119
+ 20 14438
= 14439 28
= 14438 0
+ 0 14403
+ 8 14409
= 14443 11
spec 14254 113 14255
refl 14442
law 14446
subst 14444 14403 14423 14445 14447
+ 1412 11
+ 8 14252
= 14449 14450
+ 1792 11
+ 1792 0
+ 8 14453
= 14452 14454
all 14455
spec 37 1139 1100
spec 14456 0 14457
spec 14451 113 14458
subst 14441 14442 14433 14448 14459
refl 14437
law 14461
subst 14440 14436 14433 14460 14462
+ 14118 0
+ 20 14252
= 14464 14465
spec 11757 1139 11758
spec 14466 13371 14467
subst 14432 14437 14434 14463 14468
subst 14432 14434 14425 14435 14469
+ 14116 114
+ 14118 13167
= 14472 14464
refl 14471
law 14474
subst 14473 114 13371 13678 14475
+ 0 13167
= 14427 14477
refl 14426
law 14479
subst 14478 13152 14116 14256 14480
subst 14429 14471 14430 14476 14481
subst 14429 14430 14425 14470 14482
subst 14428 14426 14425 14483 14480
+ 14423 16
+ 128 1412
+ 14486 13041
= 14487 0
+ 0 14116
+ 113 14489
+ 8 14118
+ 128 14491
= 14492 0
+ 113 14116
+ 0 14494
+ 128 14118
+ 8 14496
= 14497 11
spec 13116 1139 13123
refl 14495
law 14500
subst 14498 14494 14424 14499 14501
spec 13061 14116 13128
subst 14493 14495 14425 14502 14503
+ 1139 16
+ 113 14505
+ 1412 13041
+ 128 14507
= 14508 129
= 14507 0
+ 0 13152
+ 8 14088
= 14512 11
refl 14511
law 14514
subst 14513 13152 14116 14256 14515
spec 14451 8 14458
subst 14510 14511 14489 14516 14517
refl 14506
law 14519
subst 14509 14505 14489 14518 14520
+ 14486 0
+ 128 14252
= 14522 14523
spec 13155 1139 13156
spec 14524 16 14525
subst 14488 14506 14490 14521 14526
subst 14488 14490 14425 14504 14527
+ 14423 11
+ 14486 21
= 14530 14522
refl 14529
law 14532
subst 14531 11 16 11748 14533
= 14418 13192
refl 14415
law 14536
subst 14535 14403 14423 14445 14537
subst 14422 14529 14485 14534 14538
subst 14422 14485 14425 14528 14539
subst 14422 14425 14426 14484 14540
subst 14421 114 20 14105 14541
subst 14419 13152 128 14095 14542
mp 14416 14417 14543
intro 14544
mp 14414 1100 14545
intro 14546
gen 14547
mp 117 1100 14548
intro 14549
dne 14550
mp 14408 1100 14551
intro 14552
gen 14553
mp 132 1100 14554
intro 14555
dne 14556
intro 14557
intro 14558
gen 14559
gen 14560
gen 14561
gen 14562
mp 146 14402 14563
intro 14564
= 129 20
imp 14566 95
all 14567
imp 14568 95
= 13118 113
imp 14570 95
all 14571
imp 14572 95
= 13059 20
spec 14571 11 1100
+ 1139 21
= 14576 0
= 14576 16
= 0 128
+ 1139 20
= 0 14580
refl 13167
law 14582
subst 14581 13167 113 1100 14583
refl 113
law 14585
subst 14579 113 13167 14584 14586
+ 0 14119
+ 14580 8
= 0 14589
= 14589 0
+ 14119 0
+ 20 1139
+ 14593 8
= 14594 0
+ 8 1864
spec 35 128 11741
+ 20 13152
= 14598 28
+ 0 1139
= 13118 14600
spec 18 128 1100
spec 14601 0 14602
refl 13060
law 14604
subst 14599 129 1864 14603 14605
+ 14593 0
+ 20 13118
= 14607 14608
spec 11757 128 11758
spec 14609 0 14610
subst 14595 13060 14596 14606 14611
subst 14595 14596 14588 14597 14612
= 14589 16
spec 14601 8 14602
refl 13168
law 14616
subst 14614 13167 14119 14615 14617
subst 14591 14592 14588 14613 14618
subst 14590 13168 14588 14619 14617
+ 128 16
+ 1139 13041
= 14622 0
+ 8 14580
= 14624 11
refl 14477
law 14626
subst 14625 13167 14119 14615 14627
all 14451
spec 37 128 1100
spec 14629 0 14630
spec 13120 8 14631
subst 14623 14477 14588 14628 14632
= 14576 13118
refl 13059
law 14635
subst 14634 11 16 11748 14636
subst 14577 14621 14588 14633 14637
subst 14577 14588 13168 14620 14638
subst 14578 13167 113 14587 14639
subst 14577 114 20 14105 14640
mp 14574 14575 14641
intro 14642
mp 14573 1100 14643
intro 14644
gen 14645
mp 117 1100 14646
intro 14647
dne 14648
mp 14569 1100 14649
intro 14650
gen 14651
mp 117 1100 14652
intro 14653
dne 14654
intro 14655
intro 14656
gen 14657
gen 14658
gen 14659
mp 127 14565 14660
intro 14661
= 13475 0
spec 107 1 1100
= 13724 0
subst 14665 8 0 1100 13897
mp 14663 14664 14666
intro 14667
intro 14668
gen 14669
gen 14670
mp 112 14662 14671
intro 14672
spec 101 0 1100
spec 6 0 1100
mp 6 14674 14675
intro 14676
gen 14677
mp 104 14673 14678
intro 14679
spec 96 1 1100
mp 3 14681 13479
intro 14682
gen 14683
mp 99 14680 14684
intro 14685
* 75 177
* 8 177
* 20 14688
= 14687 14689
imp 90 14690
all 14691
* 65 1
* 8 51
= 14693 14694
ind 90
* 75 1
= 14697 0
= 1 0
* 8 1
* 20 1
= 14701 76
= 0 14700
mul0 0
law 14704
refl 51
law 14706
subst 14703 51 1 14705 14707
refl 14700
law 14709
subst 14702 1 51 14708 14710
= 0 14701
mul0 8
law 14713
subst 14712 14700 1 14714 14710
subst 14699 14700 14694 14711 14715
mul0 65
law 14717
subst 14698 1 14694 14716 14718
mp 14695 14696 14719
* 11562 9
= 14721 0
+ 88 75
* 11562 8
+ 14724 11562
= 14725 0
+ 89 75
* 113 75
+ 14728 11562
= 14729 0
+ 65 8
* 20 14731
+ 75 20
* 113 14733
= 14734 11615
* 20 9
= 0 14736
mulS 8 0
law 14738
refl 14688
law 14740
subst 14737 14688 14731 14739 14741
refl 14732
law 14743
subst 14735 14731 14688 14742 14744
= 0 14734
+ 75 0
* 113 14747
+ 14728 11615
= 14748 14749
spec 11710 65 11711
spec 14750 8 14751
subst 14746 14732 14727 14752 14744
subst 14730 14732 14689 14745 14753
= 14725 11698
refl 14723
law 14756
subst 14755 88 89 1100 14757
subst 14726 14727 14689 14754 14758
mulS 75 0
law 14760
subst 14722 14723 14689 14759 14761
intro 14762
gen 14763
mp 14692 14720 14764
gen 14765
gen 14766
mp 93 14686 14767
intro 14768
* 224 8
= 14770 0
* 0 21
* 8 224
= 14773 0
+ 1860 70
+ 1667 11559
= 14776 0
+ 76 70
+ 149 11559
+ 149 0
= 14779 14780
spec 72 0 1100
spec 71 8 14782
refl 14778
law 14784
subst 14781 70 65 14783 14785
+ 0 11559
= 14776 14787
spec 71 20 14782
refl 14775
law 14790
subst 14788 1860 76 14789 14791
subst 14777 14778 83 14786 14792
* 8 114
+ 1667 65
= 14794 14795
spec 80 0 1100
spec 79 20 14797
spec 14796 8 14798
subst 14774 14775 83 14793 14799
* 224 0
* 0 224
= 14801 14802
spec 72 21 1100
spec 14803 0 14804
subst 14771 14772 83 14800 14805
gen 14806
gen 14807
gen 14808
mp 87 14769 14809
intro 14810
* 20 13877
* 20 177
+ 75 14813
= 14812 14814
imp 78 14815
all 14816
* 8 2
+ 65 14700
= 14818 14819
ind 78
* 20 13475
= 14822 0
= 75 0
+ 65 1
+ 75 1
= 14826 14747
refl 14825
law 14828
subst 14827 1 14700 14715 14829
= 0 14826
add0 65
law 14832
subst 14831 14825 65 14833 14829
subst 14824 14825 14819 14830 14834
= 14822 76
refl 14818
law 14837
subst 14836 2 0 13479 14838
subst 14823 65 14819 14835 14839
mp 14820 14821 14840
* 113 13891
= 14842 0
* 20 12
s 21
* 113 14845
= 14846 0
+ 74 20
* 113 21
+ 14849 113
= 14850 0
+ 77 20
+ 11562 149
+ 14853 113
= 14854 0
+ 76 20
+ 75 14856
+ 149 113
+ 11562 14858
+ 11562 0
= 14859 14860
* 113 9
= 0 14862
mulS 20 0
law 14864
refl 14813
law 14866
subst 14863 14813 14856 14865 14867
refl 14857
law 14869
subst 14861 14856 14813 14868 14870
+ 14853 0
+ 11562 14780
= 14872 14873
* 128 113
+ 14875 8
+ 14876 0
+ 14875 11
= 14877 14878
all 14879
spec 26 75 1100
spec 14880 76 14881
spec 14874 20 14882
subst 14855 14857 14814 14871 14883
= 14850 13371
refl 14848
law 14886
subst 14885 74 77 1100 14887
subst 14851 14852 14814 14884 14888
mulS 20 11
law 14890
subst 14847 14848 14814 14889 14891
= 14842 11615
addS 8 0
law 14894
refl 14812
law 14896
subst 14893 13877 12 14895 14897
subst 14843 14844 14814 14892 14898
intro 14899
gen 14900
mp 14817 14841 14901
gen 14902
gen 14903
mp 81 14811 14904
intro 14905
* 177 8
= 14688 14907
imp 71 14908
all 14909
= 51 54
ind 71
= 14700 0
* 1 8
= 0 14914
spec 55 0 1100
refl 54
law 14917
subst 14915 54 1 14916 14918
subst 14913 1 54 14919 14705
mp 14911 14912 14920
= 14736 0
= 14733 0
+ 70 8
* 9 20
= 0 14925
spec 68 0 1100
spec 67 8 14927
refl 14907
law 14929
subst 14926 14907 14924 14928 14930
= 14733 45
refl 14731
law 14933
subst 14932 65 70 1100 14934
subst 14923 14924 14907 14931 14935
subst 14922 14731 14907 14936 14739
intro 14937
gen 14938
mp 14910 14921 14939
gen 14940
mp 73 14906 14941
intro 14942
* 9 177
+ 14688 177
= 14944 14945
imp 67 14946
all 14947
* 177 1
+ 51 1
= 14949 14950
ind 67
* 9 1
= 14953 0
+ 14700 1
= 0 14955
add0 51
law 14957
refl 14950
law 14959
subst 14956 14950 51 14958 14960
subst 14699 51 14950 14961 14708
mul0 177
law 14963
subst 14954 1 14950 14962 14964
mp 14951 14952 14965
* 160 9
= 14967 0
+ 64 9
* 160 8
+ 14970 160
= 14971 0
+ 66 9
+ 75 8
+ 14974 160
= 14975 0
+ 66 8
s 14977
+ 14974 20
s 14979
= 14980 0
+ 14731 0
s 14982
+ 14733 8
s 14984
= 14985 0
+ 14731 177
+ 14733 9
= 14988 13879
refl 14987
law 14990
subst 14989 14731 14688 14742 14991
= 0 14988
addS 14731 0
law 14994
subst 14993 14987 14983 14995 14991
subst 14986 14987 14945 14992 14996
= 14980 177
+ 14974 0
+ 14747 8
= 14999 15000
+ 11562 8
+ 15002 0
+ 14860 8
= 15003 15004
all 15005
spec 32 65 1100
spec 15006 0 15007
spec 15001 8 15008
refl 14978
law 15010
subst 14998 14977 14982 15009 15011
subst 14981 14983 14945 14997 15012
addS 66 8
law 15014
subst 14976 14978 14945 15013 15015
= 14971 13883
refl 14969
law 15018
subst 15017 64 66 1100 15019
subst 14972 14973 14945 15016 15020
mulS 9 0
law 15022
subst 14968 14969 14945 15021 15023
intro 15024
gen 15025
mp 14948 14966 15026
gen 15027
mp 69 14943 15028
intro 15029
* 57 177
= 15031 177
imp 62 15032
all 15033
* 57 1
= 15035 1
ind 62
mul0 57
law 15038
mp 15036 15037 15039
* 57 9
= 15041 0
+ 61 57
+ 1830 57
= 15044 0
+ 61 1
s 15046
+ 1830 1
s 15048
= 15049 0
s 61
s 1830
= 15052 177
refl 15051
law 15054
subst 15053 61 0 1100 15055
= 15049 177
add0 61
law 15058
refl 15047
law 15060
subst 15057 15046 61 15059 15061
subst 15050 15051 177 15056 15062
addS 61 1
law 15064
subst 15045 15047 177 15063 15065
mulS 57 0
law 15067
subst 15042 15043 177 15066 15068
intro 15069
gen 15070
mp 15034 15040 15071
mp 63 15030 15072
intro 15073
* 8 57
= 15075 0
+ 51 0
+ 14700 8
= 15078 0
= 15078 16
refl 15077
law 15081
subst 15080 51 1 14705 15082
subst 15079 5 0 14675 15083
mulS 0 1
law 15085
subst 15076 15077 0 15084 15086
gen 15087
mp 60 15074 15088
intro 15089
* 1 177
= 15091 1
imp 55 15092
all 15093
* 1 1
= 15095 1
ind 55
mul0 1
law 15098
mp 15096 15097 15099
* 1 9
= 15101 0
+ 54 1
+ 14914 1
= 15104 0
add0 54
law 15106
subst 15105 54 1 1100 15107
mulS 1 0
law 15109
subst 15102 15103 1 15108 15110
intro 15111
gen 15112
mp 15094 15100 15113
mp 56 15090 15114
intro 15115
gen 14705
mp 53 15116 15117
intro 15118
= 114 28
= 113 20
imp 15120 15121
= 129 11
= 128 8
imp 15123 15124
all 15125
spec 43 20 1100
spec 15126 8 15127
spec 15122 0 15128
= 136 0
= 13102 0
spec 17 8 12938
subst 15131 16 11 15132 1100
subst 15130 45 11 15133 13374
mp 39 15129 15134
intro 15135
gen 15136
gen 15137
gen 15138
mp 50 15119 15139
intro 15140
+ 20 177
= 15142 13877
imp 15143 40
imp 41 15144
all 15145
= 13475 2
imp 15147 105
ind 41
subst 14665 2 0 13479 1100
subst 13629 13475 0 15150 13900
intro 15151
mp 15148 15149 15152
= 13980 12
inj 28 11
law 15155
+ 113 9
= 15157 0
subst 15158 13877 12 14895 1100
= 0 15157
addS 20 0
law 15161
refl 15142
law 15163
subst 15160 15142 13980 15162 15164
subst 13983 15142 12 15159 15165
mp 15154 15156 15166
mp 39 1100 15167
intro 15168
intro 15169
gen 15170
mp 15146 15153 15171
gen 15172
gen 15173
mp 44 15141 15174
intro 15175
+ 113 21
= 15177 0
+ 224 8
= 15179 0
+ 13041 0
+ 13195 0
= 15182 13057
spec 11757 20 11758
spec 15183 0 15184
= 15179 16
spec 13372 8 13373
refl 22
law 15188
subst 15186 21 13041 15187 15189
subst 15180 15181 34 15185 15190
= 0 15179
+ 224 0
= 15193 13056
spec 13170 8 13171
spec 15194 0 15195
subst 15192 22 23 15196 15189
subst 15178 22 34 15191 15197
gen 15198
gen 15199
gen 15200
mp 38 15176 15201
intro 15202
+ 20 16
+ 136 20
= 0 15205
spec 13170 0 13171
spec 11756 8 15207
refl 29
law 15209
subst 15206 29 15204 15208 15210
= 15177 114
refl 23
law 15213
subst 15212 11 16 11748 15214
subst 15178 15204 29 15211 15215
subst 15180 23 29 15216 15196
gen 15217
gen 15218
gen 15219
mp 33 15203 15220
intro 15221
+ 21 177
+ 20 13877
= 15223 15224
imp 24 15225
all 15226
+ 11 1
+ 8 2
= 15228 15229
ind 24
+ 21 1
= 15232 0
= 21 28
= 0 13475
refl 2
law 15236
subst 15235 2 0 13479 15237
refl 11
law 15239
subst 15234 0 2 15238 15240
add0 11
law 15242
subst 15233 11 15229 15241 15243
mp 15230 15231 15244
+ 224 9
= 15246 0
s 22
s 15179
= 15249 0
s 23
s 15177
= 15252 0
+ 20 12
+ 113 14845
= 15255 114
= 0 13891
subst 15257 13877 12 14895 13949
refl 15254
law 15259
subst 15256 12 13877 15258 15260
= 0 15255
addS 20 11
law 15263
subst 15262 15254 15251 15264 15260
subst 15253 15254 15224 15261 15265
= 15249 177
refl 15248
law 15268
subst 15267 22 23 1100 15269
subst 15250 15251 15224 15266 15270
addS 21 0
law 15272
subst 15247 15248 15224 15271 15273
intro 15274
gen 15275
mp 15227 15245 15276
gen 15277
gen 15278
mp 27 15222 15279
intro 15280
+ 177 8
= 13877 15282
imp 17 15283
all 15284
= 2 5
ind 17
+ 1 8
= 0 15288
refl 5
law 15290
subst 15289 5 0 14675 15291
subst 14663 0 5 15292 13479
mp 15286 15287 15293
= 14845 0
s 16
+ 9 20
= 0 15297
spec 14 0 1100
spec 13 8 15299
refl 15282
law 15301
subst 15298 15282 15296 15300 15302
= 14845 177
refl 12
law 15305
subst 15304 11 16 1100 15306
subst 15295 15296 15282 15303 15307
subst 13892 12 15282 15308 14895
intro 15309
gen 15310
mp 15285 15294 15311
gen 15312
mp 19 15281 15313
intro 15314
+ 9 177
s 13877
= 15316 15317
imp 13 15318
all 15319
+ 177 1
= 15321 13474
ind 13
+ 9 1
= 15324 0
subst 13843 0 2 15238 13866
add0 177
law 15327
subst 15325 177 13474 15326 15328
mp 15322 15323 15329
+ 160 9
= 15331 0
s 10
s 13893
= 15334 0
s 12
s 14845
= 15337 177
refl 15336
law 15339
subst 15338 12 13877 15258 15340
= 15334 177
refl 15333
law 15343
subst 15342 10 12 1100 15344
subst 15335 15336 15317 15341 15345
addS 9 0
law 15347
subst 15332 15333 15317 15346 15348
intro 15349
gen 15350
mp 15320 15330 15351
gen 15352
mp 15 15315 15353
intro 15354
+ 1 177
= 15356 177
imp 6 15357
all 15358
= 12772 1
ind 6
add0 1
law 15362
mp 15360 15361 15363
+ 1 9
= 15365 0
s 5
s 15288
= 15368 177
refl 15367
law 15370
subst 15369 5 0 1100 15371
addS 1 0
law 15373
subst 15366 15367 177 15372 15374
intro 15375
gen 15376
mp 15359 15364 15377
mp 7 15355 15378
intro 15379
gen 13479
mp 4 15380 15381"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n0) + n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (n1 * n1))) → False)) → False) → (((((∀ n3 : Nat, ((((n2 * n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = ((Nat.succ n2) * (Nat.succ n2))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) * n1)) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n0) + n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) * ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) * (n1 * n1)))) → (((∃ n3 : Nat, (((n2 * n2) + n3) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n3 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n3) = ((Nat.succ n2) * (Nat.succ n2))))) → (∃ n3 : Nat, (((Nat.succ n2) + n3) = (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))) * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))) * n1)))))))) :=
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
