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
s 2
s 25
= 24 26
imp 27 9
all 28
imp 29 9
s 5
+ 31 3
v n3
* 23 33
s 34
= 32 35
imp 36 9
all 37
imp 38 9
v n4
* 3 35
+ 41 5
= 40 42
imp 43 9
all 44
imp 45 9
imp 46 9
imp 39 47
imp 48 9
s 26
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
* 5 62
s 63
+ 64 3
s 23
* 66 33
s 67
= 65 68
imp 69 9
all 70
imp 71 9
* 3 68
+ 73 63
= 40 74
imp 75 9
all 76
imp 77 9
imp 78 9
imp 72 79
imp 80 9
imp 49 81
imp 30 82
all 83
all 84
s 40
+ 86 3
* 50 5
s 88
= 87 89
imp 90 9
all 91
imp 92 9
* 3 89
+ 94 40
= 13 95
imp 96 9
all 97
imp 98 9
imp 99 9
imp 93 100
imp 101 9
imp 102 9
imp 85 103
imp 104 9
imp 105 9
imp 22 106
imp 107 9
imp 108 9
all 109
imp 110 9
imp 111 9
all 112
imp 113 9
= 24 62
imp 115 9
all 116
imp 117 9
* 5 2
s 119
+ 120 3
= 121 68
imp 122 9
all 123
imp 124 9
+ 73 119
= 40 126
imp 127 9
all 128
imp 129 9
imp 130 9
imp 125 131
imp 132 9
imp 49 133
imp 118 134
all 135
all 136
s 33
+ 138 3
s 62
* 140 5
s 141
= 139 142
imp 143 9
all 144
imp 145 9
* 3 142
+ 147 33
= 13 148
imp 149 9
all 150
imp 151 9
imp 152 9
imp 146 153
imp 154 9
imp 155 9
imp 137 156
imp 157 9
imp 158 9
imp 22 159
imp 160 9
imp 161 9
all 162
imp 163 9
imp 164 9
all 165
imp 166 9
+ 13 3
= 168 5
imp 169 9
all 170
imp 171 9
imp 167 172
imp 114 173
all 174
all 175
* 2 1
+ 177 0
* 2 178
+ 179 0
* 2 180
+ 181 0
* 2 182
+ 183 0
* 2 184
+ 185 0
* 2 186
+ 187 0
* 2 188
+ 189 0
* 2 190
+ 191 0
* 2 192
+ 193 0
+ 194 3
v n6
= 195 196
imp 197 9
all 198
imp 199 9
v n5
* 201 201
+ 202 3
* 2 196
= 203 204
imp 205 9
all 206
imp 207 9
s 204
+ 209 3
s 201
* 211 211
= 210 212
imp 213 9
all 214
imp 215 9
imp 216 9
imp 208 217
imp 218 9
= 25 0
= 33 0
imp 220 221
+ 1 3
= 223 25
imp 224 9
all 225
imp 226 9
= 32 25
imp 228 9
all 229
imp 230 9
* 25 40
+ 232 3
= 233 204
imp 234 9
imp 231 235
imp 236 9
imp 237 9
all 238
imp 239 9
imp 227 240
imp 241 9
imp 222 242
imp 243 9
v n9
= 24 245
imp 246 9
all 247
imp 248 9
v n10
* 2 250
* 5 251
s 252
+ 253 3
= 254 68
imp 255 9
all 256
imp 257 9
+ 73 252
= 40 259
imp 260 9
all 261
imp 262 9
imp 263 9
imp 258 264
imp 265 9
imp 49 266
imp 249 267
all 268
all 269
+ 211 3
v n7
s 272
* 273 5
s 274
= 271 275
imp 276 9
all 277
imp 278 9
* 3 275
+ 280 201
= 13 281
imp 282 9
all 283
imp 284 9
imp 285 9
imp 279 286
imp 287 9
imp 288 9
imp 270 289
imp 290 9
imp 291 9
imp 22 292
imp 293 9
imp 294 9
all 295
imp 296 9
imp 297 9
all 298
imp 299 9
v n8
= 24 301
imp 302 9
all 303
imp 304 9
* 5 26
s 306
+ 307 3
= 308 68
imp 309 9
all 310
imp 311 9
+ 73 306
= 40 313
imp 314 9
all 315
imp 316 9
imp 317 9
imp 312 318
imp 319 9
imp 49 320
imp 305 321
all 322
all 323
s 196
* 325 5
s 326
= 87 327
imp 328 9
all 329
imp 330 9
* 3 327
+ 332 40
= 13 333
imp 334 9
all 335
imp 336 9
imp 337 9
imp 331 338
imp 339 9
imp 340 9
imp 324 341
imp 342 9
imp 343 9
imp 22 344
imp 345 9
imp 346 9
all 347
imp 348 9
imp 349 9
all 350
imp 351 9
= 24 250
imp 353 9
all 354
imp 355 9
imp 356 321
all 357
all 358
s 301
* 360 5
s 361
= 139 362
imp 363 9
all 364
imp 365 9
* 3 362
+ 367 33
= 13 368
imp 369 9
all 370
imp 371 9
imp 372 9
imp 366 373
imp 374 9
imp 375 9
imp 359 376
imp 377 9
imp 378 9
imp 22 379
imp 380 9
imp 381 9
all 382
imp 383 9
imp 384 9
all 385
imp 386 9
s 140
s 388
s 389
s 390
s 391
s 392
s 393
s 394
s 395
s 396
s 397
s 398
s 399
s 400
= 40 401
* 196 33
* 403 13
+ 404 3
= 405 5
imp 406 9
all 407
imp 408 9
imp 402 409
imp 387 410
imp 352 411
imp 300 412
imp 244 413
imp 219 414
imp 200 415
all 416
all 417
all 418
all 419
all 420
all 421
imp 176 422"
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
s 57
+ 222 0
* 57 8
s 224
= 223 225
imp 226 95
all 227
imp 228 95
* 0 225
+ 230 57
= 20 231
imp 232 95
all 233
imp 234 95
imp 235 95
imp 229 236
imp 237 95
= 175 1
imp 239 95
all 240
imp 241 95
* 174 118
s 243
= 10 244
imp 245 95
all 246
imp 247 95
* 0 244
+ 249 8
= 133 250
imp 251 95
all 252
imp 253 95
imp 254 95
imp 248 255
imp 256 95
v n5
* 8 258
s 259
+ 260 0
s 174
* 262 118
s 263
= 261 264
imp 265 95
all 266
imp 267 95
* 0 264
+ 269 259
= 133 270
imp 271 95
all 272
imp 273 95
imp 274 95
imp 268 275
imp 276 95
imp 257 277
imp 242 278
all 279
all 280
imp 238 95
imp 281 282
imp 283 95
imp 284 95
imp 238 285
imp 286 95
imp 287 95
all 288
imp 289 95
imp 290 95
all 291
imp 292 95
all 293
+ 57 0
= 295 9
imp 296 95
all 297
imp 298 95
all 299
= 295 20
imp 301 95
all 302
imp 303 95
= 295 8
imp 305 95
all 306
imp 307 95
= 295 75
imp 309 95
all 310
imp 311 95
imp 308 312
imp 304 313
all 314
all 315
* 118 0
= 317 20
imp 318 95
all 319
imp 320 95
= 317 75
imp 322 95
all 323
imp 324 95
imp 321 325
all 326
all 327
all 328
imp 179 114
all 330
all 331
= 28 75
imp 333 95
all 334
imp 335 95
imp 308 336
all 337
all 338
= 11 118
imp 340 95
all 341
imp 342 95
= 65 20
imp 344 95
all 345
imp 346 95
imp 343 347
imp 308 348
all 349
imp 127 95
imp 350 351
imp 352 95
imp 353 95
imp 308 354
imp 355 95
imp 356 95
all 357
imp 358 95
all 359
all 360
s 118
= 10 362
imp 363 95
all 364
imp 365 95
* 362 0
+ 367 8
= 368 20
imp 369 95
all 370
imp 371 95
imp 372 95
imp 366 373
imp 374 95
imp 375 95
all 376
imp 377 95
all 378
all 379
* 244 0
+ 381 8
= 382 133
imp 383 95
all 384
imp 385 95
imp 386 95
imp 248 387
imp 388 95
imp 389 257
all 390
all 391
all 392
all 393
imp 257 95
all 395
imp 396 95
all 397
all 398
all 399
imp 308 203
all 401
* 8 8
* 8 403
s 404
= 64 405
imp 406 95
all 407
imp 408 95
imp 308 409
all 410
* 118 20
* 412 65
* 154 76
= 413 414
all 415
all 416
all 417
all 418
= 295 133
imp 420 95
all 421
imp 422 95
= 11 133
imp 424 95
all 425
imp 426 95
= 65 258
imp 428 95
all 429
imp 430 95
imp 427 431
imp 308 432
all 433
= 28 118
imp 435 95
all 436
imp 437 95
= 10 20
imp 439 95
all 440
imp 441 95
* 174 258
s 443
* 444 8
* 362 258
s 446
* 447 0
s 448
= 445 449
imp 450 95
all 451
imp 452 95
imp 453 95
all 454
imp 455 95
imp 442 456
imp 438 457
imp 434 458
imp 423 459
all 460
all 461
all 462
all 463
s 76
* 8 465
+ 466 0
* 20 467
s 468
s 75
* 470 465
= 469 471
all 472
all 473
all 474
= 65 118
imp 476 95
all 477
imp 478 95
imp 210 479
imp 308 480
all 481
= 10 118
imp 483 95
all 484
imp 485 95
* 9 133
s 487
* 488 0
* 362 133
s 490
* 491 20
s 492
= 489 493
imp 494 95
all 495
imp 496 95
imp 486 497
all 498
imp 499 95
all 500
imp 501 95
imp 482 502
imp 304 503
all 504
all 505
s 367
+ 412 8
* 507 508
+ 20 509
* 0 508
+ 511 20
* 512 362
+ 513 8
= 510 514
all 515
all 516
all 517
all 518
= 175 491
imp 520 95
all 521
imp 522 95
* 0 491
+ 524 20
= 258 525
imp 526 95
all 527
imp 528 95
imp 529 95
imp 523 530
imp 531 95
* 491 0
= 533 8
imp 534 95
all 535
imp 536 95
+ 258 8
= 538 525
imp 539 95
all 540
imp 541 95
imp 542 95
imp 523 543
imp 544 95
imp 537 545
imp 532 546
all 547
all 548
all 549
all 550
all 551
= 295 118
imp 553 95
all 554
imp 555 95
= 65 133
imp 557 95
all 558
imp 559 95
imp 343 560
imp 308 561
all 562
= 8 525
imp 564 95
all 565
imp 566 95
imp 567 95
imp 523 568
imp 569 95
= 175 258
imp 571 95
all 572
imp 573 95
v n6
* 174 575
s 576
= 10 577
imp 578 95
all 579
imp 580 95
v n7
* 0 577
+ 583 8
= 582 584
imp 585 95
all 586
imp 587 95
imp 588 95
imp 581 589
imp 590 95
= 118 584
imp 592 95
all 593
imp 594 95
imp 595 95
imp 581 596
imp 597 95
imp 591 598
imp 574 599
all 600
all 601
imp 602 95
imp 570 603
imp 604 95
imp 605 95
all 606
imp 607 95
imp 343 608
imp 563 609
imp 556 610
all 611
all 612
all 613
all 614
imp 257 427
all 616
all 617
all 618
all 619
imp 206 442
all 621
all 622
s 133
+ 624 0
s 258
= 625 626
imp 627 95
all 628
imp 629 95
* 624 8
+ 631 118
= 632 258
* 624 0
+ 634 20
= 635 258
imp 636 210
imp 633 637
imp 630 638
all 639
all 640
all 641
all 642
all 643
all 644
= 175 362
imp 646 95
all 647
imp 648 95
+ 367 20
= 650 133
imp 651 95
all 652
imp 653 95
imp 654 95
imp 649 655
imp 656 95
= 368 133
imp 658 95
all 659
imp 660 95
imp 661 95
imp 366 662
imp 663 95
imp 664 110
imp 657 665
all 666
all 667
all 668
all 669
imp 257 389
all 671
all 672
all 673
all 674
= 10 491
imp 676 95
all 677
imp 678 95
+ 524 8
= 258 680
imp 681 95
all 682
imp 683 95
imp 684 95
imp 679 685
imp 686 95
imp 687 110
imp 532 688
all 689
all 690
all 691
all 692
all 693
= 134 8
imp 695 95
all 696
imp 697 95
* 174 133
s 699
= 10 700
imp 701 95
all 702
imp 703 95
* 0 700
+ 705 8
= 118 706
imp 707 95
all 708
imp 709 95
imp 710 95
imp 704 711
imp 712 95
imp 591 713
imp 574 714
all 715
all 716
imp 717 95
all 718
imp 719 95
imp 698 720
imp 350 721
imp 308 722
all 723
all 724
all 725
all 726
+ 362 0
s 631
= 728 729
imp 730 95
all 731
imp 732 95
* 0 729
+ 734 118
= 20 735
imp 736 95
all 737
imp 738 95
imp 739 95
imp 733 740
imp 741 95
= 175 575
imp 743 95
all 744
imp 745 95
* 174 582
s 747
= 10 748
imp 749 95
all 750
imp 751 95
v n8
* 0 748
+ 754 8
= 753 755
imp 756 95
all 757
imp 758 95
imp 759 95
imp 752 760
imp 761 95
imp 762 257
imp 746 763
all 764
all 765
imp 766 95
imp 742 767
imp 768 95
imp 769 95
all 770
imp 771 95
imp 772 95
all 773
imp 774 95
all 775
all 776
all 777
all 778
* 174 753
s 780
= 10 781
imp 782 95
all 783
imp 784 95
v n9
* 0 781
+ 787 8
= 786 788
imp 789 95
all 790
imp 791 95
imp 792 95
imp 785 793
imp 794 95
imp 795 591
imp 574 796
all 797
all 798
= 175 118
imp 800 95
all 801
imp 802 95
= 258 706
imp 804 95
all 805
imp 806 95
imp 807 95
imp 704 808
imp 809 95
imp 810 591
imp 803 811
imp 799 812
all 813
all 814
all 815
all 816
all 817
all 818
all 819
* 8 582
s 821
+ 822 0
= 823 264
imp 824 95
all 825
imp 826 95
+ 269 821
= 133 828
imp 829 95
all 830
imp 831 95
imp 832 95
imp 827 833
imp 834 95
imp 257 835
imp 746 836
all 837
all 838
imp 742 95
imp 839 840
imp 841 95
imp 842 95
imp 238 843
imp 844 95
imp 845 95
all 846
imp 847 95
imp 848 95
all 849
imp 850 95
s 575
= 175 852
imp 853 95
all 854
imp 855 95
imp 856 836
all 857
all 858
* 118 258
s 860
+ 861 0
s 624
* 863 8
s 864
= 862 865
imp 866 95
all 867
imp 868 95
* 0 865
+ 870 860
= 20 871
imp 872 95
all 873
imp 874 95
imp 875 95
imp 869 876
imp 877 95
imp 878 95
imp 859 879
imp 880 95
imp 881 95
imp 238 882
imp 883 95
imp 884 95
all 885
imp 886 95
imp 887 95
all 888
imp 889 95
imp 851 890
all 891
all 892
all 893
imp 851 95
all 895
imp 896 95
all 897
all 898
* 8 575
s 900
+ 901 0
= 902 264
imp 903 95
all 904
imp 905 95
+ 269 900
= 133 907
imp 908 95
all 909
imp 910 95
imp 911 95
imp 906 912
imp 913 95
imp 257 914
imp 242 915
all 916
all 917
= 728 225
imp 919 95
all 920
imp 921 95
+ 230 118
= 20 923
imp 924 95
all 925
imp 926 95
imp 927 95
imp 922 928
imp 929 95
imp 930 95
imp 918 931
imp 932 95
imp 933 95
imp 238 934
imp 935 95
imp 936 95
all 937
imp 938 95
imp 939 95
all 940
imp 941 95
= 0 57
imp 942 943
all 944
all 945
= 728 865
imp 947 95
all 948
imp 949 95
+ 870 118
= 20 951
imp 952 95
all 953
imp 954 95
imp 955 95
imp 950 956
imp 957 95
imp 958 95
imp 859 959
imp 960 95
imp 961 95
imp 238 962
imp 963 95
imp 964 95
all 965
imp 966 95
imp 967 95
all 968
imp 969 95
= 175 582
imp 971 95
all 972
imp 973 95
* 8 753
s 975
+ 976 0
= 977 264
imp 978 95
all 979
imp 980 95
+ 269 975
= 133 982
imp 983 95
all 984
imp 985 95
imp 986 95
imp 981 987
imp 988 95
imp 257 989
imp 974 990
all 991
all 992
* 626 8
s 994
= 728 995
imp 996 95
all 997
imp 998 95
* 0 995
+ 1000 118
= 20 1001
imp 1002 95
all 1003
imp 1004 95
imp 1005 95
imp 999 1006
imp 1007 95
imp 1008 95
imp 993 1009
imp 1010 95
imp 1011 95
imp 238 1012
imp 1013 95
imp 1014 95
all 1015
imp 1016 95
imp 1017 95
all 1018
imp 1019 95
* 0 118
= 8 1021
imp 1022 95
imp 1020 1023
imp 1024 95
imp 1025 95
all 1026
imp 1027 95
imp 970 1028
all 1029
all 1030
all 1031
* 8 786
s 1033
+ 1034 0
= 1035 264
imp 1036 95
all 1037
imp 1038 95
+ 269 1033
= 133 1040
imp 1041 95
all 1042
imp 1043 95
imp 1044 95
imp 1039 1045
imp 1046 95
imp 257 1047
imp 746 1048
all 1049
all 1050
imp 1051 840
imp 1052 95
imp 1053 95
imp 238 1054
imp 1055 95
imp 1056 95
all 1057
imp 1058 95
imp 1059 95
all 1060
imp 1061 95
+ 753 575
= 175 1063
imp 1064 95
all 1065
imp 1066 95
imp 1067 1048
all 1068
all 1069
* 258 118
s 1071
+ 1072 0
+ 575 133
s 1074
* 1075 8
s 1076
= 1073 1077
imp 1078 95
all 1079
imp 1080 95
* 0 1077
+ 1082 1071
= 20 1083
imp 1084 95
all 1085
imp 1086 95
imp 1087 95
imp 1081 1088
imp 1089 95
imp 1090 95
imp 1070 1091
imp 1092 95
imp 1093 95
imp 238 1094
imp 1095 95
imp 1096 95
all 1097
imp 1098 95
imp 1099 95
all 1100
imp 1101 95
imp 1062 1102
all 1103
all 1104
imp 851 1105
all 1106
all 1107
all 1108
* 753 575
= 175 1110
imp 1111 95
all 1112
imp 1113 95
imp 1114 1048
all 1115
all 1116
* 575 133
s 1118
* 1119 8
s 1120
= 728 1121
imp 1122 95
all 1123
imp 1124 95
* 0 1121
+ 1126 118
= 20 1127
imp 1128 95
all 1129
imp 1130 95
imp 1131 95
imp 1125 1132
imp 1133 95
imp 1134 95
imp 1117 1135
imp 1136 95
imp 1137 95
imp 238 1138
imp 1139 95
imp 1140 95
all 1141
imp 1142 95
imp 1143 95
all 1144
imp 1145 95
imp 851 1146
all 1147
all 1148
imp 851 1149
all 1150
all 1151
all 1152
imp 974 1048
all 1154
all 1155
= 625 995
imp 1157 95
all 1158
imp 1159 95
+ 1000 133
= 20 1161
imp 1162 95
all 1163
imp 1164 95
imp 1165 95
imp 1160 1166
imp 1167 95
imp 1168 95
imp 1156 1169
imp 1170 95
imp 1171 95
imp 238 1172
imp 1173 95
imp 1174 95
all 1175
imp 1176 95
imp 1177 95
all 1178
imp 1179 95
imp 1020 114
imp 1180 1181
all 1182
all 1183
all 1184
imp 114 1185
all 1186
all 1187
* 786 753
* 8 1189
s 1190
+ 1191 0
= 1192 264
imp 1193 95
all 1194
imp 1195 95
+ 269 1190
= 133 1197
imp 1198 95
all 1199
imp 1200 95
imp 1201 95
imp 1196 1202
imp 1203 95
imp 257 1204
imp 974 1205
all 1206
all 1207
* 133 118
s 1209
+ 1210 0
= 1211 995
imp 1212 95
all 1213
imp 1214 95
+ 1000 1209
= 20 1216
imp 1217 95
all 1218
imp 1219 95
imp 1220 95
imp 1215 1221
imp 1222 95
imp 1223 95
imp 1208 1224
imp 1225 95
imp 1226 95
imp 238 1227
imp 1228 95
imp 1229 95
all 1230
imp 1231 95
imp 1232 95
all 1233
imp 1234 95
imp 1020 1235
imp 1180 1236
all 1237
all 1238
all 1239
all 1240
all 1241
v n16
= 175 1243
imp 1244 95
all 1245
imp 1246 95
v n17
* 222 1248
* 8 1249
s 1250
+ 1251 0
= 1252 264
imp 1253 95
all 1254
imp 1255 95
+ 269 1250
= 133 1257
imp 1258 95
all 1259
imp 1260 95
imp 1261 95
imp 1256 1262
imp 1263 95
imp 257 1264
imp 1247 1265
all 1266
all 1267
v n13
s 1269
+ 1270 0
v n14
s 1272
* 1273 8
s 1274
= 1271 1275
imp 1276 95
all 1277
imp 1278 95
* 0 1275
+ 1280 1269
= 20 1281
imp 1282 95
all 1283
imp 1284 95
imp 1285 95
imp 1279 1286
imp 1287 95
imp 1288 95
imp 1268 1289
imp 1290 95
imp 1291 95
imp 238 1292
imp 1293 95
imp 1294 95
all 1295
imp 1296 95
imp 1297 95
all 1298
imp 1299 95
v n11
* 753 582
= 1301 1302
= 175 1269
imp 1304 95
all 1305
imp 1306 95
* 8 1272
s 1308
+ 1309 0
= 1310 264
imp 1311 95
all 1312
imp 1313 95
+ 269 1308
= 133 1315
imp 1316 95
all 1317
imp 1318 95
imp 1319 95
imp 1314 1320
imp 1321 95
imp 257 1322
imp 1307 1323
all 1324
all 1325
+ 852 0
s 1301
* 1328 8
s 1329
= 1327 1330
imp 1331 95
all 1332
imp 1333 95
* 0 1330
+ 1335 575
= 20 1336
imp 1337 95
all 1338
imp 1339 95
imp 1340 95
imp 1334 1341
imp 1342 95
imp 1343 95
imp 1326 1344
imp 1345 95
imp 1346 95
imp 238 1347
imp 1348 95
imp 1349 95
all 1350
imp 1351 95
imp 1352 95
all 1353
imp 1354 95
v n10
= 175 1356
imp 1357 95
all 1358
imp 1359 95
* 8 222
s 1361
+ 1362 0
= 1363 264
imp 1364 95
all 1365
imp 1366 95
+ 269 1361
= 133 1368
imp 1369 95
all 1370
imp 1371 95
imp 1372 95
imp 1367 1373
imp 1374 95
imp 257 1375
imp 1360 1376
all 1377
all 1378
+ 626 0
s 753
* 1381 8
s 1382
= 1380 1383
imp 1384 95
all 1385
imp 1386 95
* 0 1383
+ 1388 258
= 20 1389
imp 1390 95
all 1391
imp 1392 95
imp 1393 95
imp 1387 1394
imp 1395 95
imp 1396 95
imp 1379 1397
imp 1398 95
imp 1399 95
imp 238 1400
imp 1401 95
imp 1402 95
all 1403
imp 1404 95
imp 1405 95
all 1406
imp 1407 95
= 175 1301
imp 1409 95
all 1410
imp 1411 95
imp 1412 1376
all 1413
all 1414
s 786
* 1416 8
s 1417
= 625 1418
imp 1419 95
all 1420
imp 1421 95
* 0 1418
+ 1423 133
= 20 1424
imp 1425 95
all 1426
imp 1427 95
imp 1428 95
imp 1422 1429
imp 1430 95
imp 1431 95
imp 1415 1432
imp 1433 95
imp 1434 95
imp 238 1435
imp 1436 95
imp 1437 95
all 1438
imp 1439 95
imp 1440 95
all 1441
imp 1442 95
* 222 1269
+ 1444 0
* 1356 20
= 1445 1446
imp 1447 95
all 1448
imp 1449 95
= 175 786
imp 1451 95
all 1452
imp 1453 95
imp 1454 1376
all 1455
all 1456
s 582
* 1458 8
s 1459
= 728 1460
imp 1461 95
all 1462
imp 1463 95
* 0 1460
+ 1465 118
= 20 1466
imp 1467 95
all 1468
imp 1469 95
imp 1470 95
imp 1464 1471
imp 1472 95
imp 1473 95
imp 1457 1474
imp 1475 95
imp 1476 95
imp 238 1477
imp 1478 95
imp 1479 95
all 1480
imp 1481 95
imp 1482 95
all 1483
imp 1484 95
+ 1269 0
= 1486 8
imp 1487 95
all 1488
imp 1489 95
* 1301 1269
v n12
* 1492 1248
+ 1491 1493
+ 1356 1494
= 175 1495
imp 1496 95
all 1497
imp 1498 95
imp 1499 1376
all 1500
all 1501
* 786 1301
v n15
* 1356 1504
+ 1503 1505
+ 753 1506
s 1507
* 1508 8
s 1509
= 728 1510
imp 1511 95
all 1512
imp 1513 95
* 0 1510
+ 1515 118
= 20 1516
imp 1517 95
all 1518
imp 1519 95
imp 1520 95
imp 1514 1521
imp 1522 95
imp 1523 95
imp 1502 1524
imp 1525 95
imp 1526 95
imp 238 1527
imp 1528 95
imp 1529 95
all 1530
imp 1531 95
imp 1532 95
all 1533
imp 1534 95
* 1272 1492
+ 1536 0
= 1537 8
imp 1538 95
all 1539
imp 1540 95
imp 1541 95
imp 1535 1542
imp 1543 95
imp 1544 95
all 1545
imp 1546 95
imp 1490 1547
imp 1485 1548
imp 1450 1549
imp 1443 1550
imp 138 1551
imp 1408 1552
imp 1355 1553
imp 1303 1554
imp 1300 1555
all 1556
all 1557
all 1558
all 1559
all 1560
all 1561
all 1562
all 1563
all 1564
all 1565
all 1566
all 1567
all 1568
+ 0 57
= 199 1570
all 1571
* 222 118
+ 1573 8
* 222 20
+ 1575 0
+ 1574 1576
+ 118 20
* 222 1578
+ 1579 11
= 1577 1580
all 1581
all 1582
all 1583
all 1584
* 222 0
+ 1586 222
* 222 1570
+ 1588 1
= 1587 1589
all 1590
+ 57 57
* 222 57
+ 1593 1
= 1592 1594
= 222 1594
+ 1594 57
+ 1593 57
= 1597 1598
s 222
= 1600 1598
+ 1598 57
* 222 1594
+ 1603 1
= 1602 1604
s 1600
= 1606 1604
+ 1604 57
+ 1603 57
= 1608 1609
s 1606
= 1611 1609
+ 1609 57
* 222 1598
+ 1614 1
= 1613 1615
s 1611
= 1617 1615
+ 1615 57
+ 1614 57
= 1619 1620
s 1617
= 1622 1620
+ 1620 57
* 222 1604
+ 1625 1
= 1624 1626
s 1622
= 1628 1626
+ 1626 57
+ 1625 57
= 1630 1631
s 1628
= 1633 1631
+ 1631 57
* 222 1609
+ 1636 1
= 1635 1637
s 1633
= 1639 1637
+ 1637 57
+ 1636 57
= 1641 1642
s 1639
= 1644 1642
+ 1642 57
* 222 1615
+ 1647 1
= 1646 1648
s 1644
= 1650 1648
+ 1648 57
+ 1647 57
= 1652 1653
s 1650
= 1655 1653
+ 1653 57
* 222 1620
+ 1658 1
= 1657 1659
s 1655
= 1661 1659
+ 1659 57
+ 1658 57
= 1663 1664
s 1661
= 1666 1664
+ 1664 57
* 222 1626
+ 1669 1
= 1668 1670
s 1666
= 1672 1670
+ 1670 57
+ 1669 57
= 1674 1675
s 1672
= 1677 1675
+ 1675 57
* 222 1631
+ 1680 1
= 1679 1681
s 1677
= 1683 1681
+ 1681 57
+ 1680 57
= 1685 1686
s 1683
= 1688 1686
+ 1686 57
* 222 1637
+ 1691 1
= 1690 1692
s 1688
= 1694 1692
+ 1692 57
+ 1691 57
= 1696 1697
s 1694
= 1699 1697
+ 1697 57
* 222 1642
+ 1702 1
= 1701 1703
s 1699
= 1705 1703
+ 1703 57
+ 1702 57
= 1707 1708
s 1705
= 1710 1708
+ 1708 57
* 222 1648
+ 1713 1
= 1712 1714
s 1710
= 1716 1714
+ 1714 57
+ 1713 57
= 1718 1719
s 1716
= 1721 1719
+ 1719 57
* 222 1653
+ 1724 1
= 1723 1725
s 1721
= 1727 1725
+ 1725 57
+ 1724 57
= 1729 1730
s 1727
= 1732 1730
+ 1730 57
* 222 1659
+ 1735 1
= 1734 1736
s 1732
= 1738 1736
+ 1736 57
+ 1735 57
= 1740 1741
s 1738
= 1743 1741
+ 1741 57
* 222 1664
+ 1746 1
= 1745 1747
s 1743
= 1749 1747
+ 1747 57
+ 1746 57
= 1751 1752
s 1749
= 1754 1752
+ 1752 57
* 222 1670
+ 1757 1
= 1756 1758
s 1754
= 1760 1758
* 222 8
+ 1762 0
* 20 1763
* 222 75
+ 1765 76
= 1764 1766
all 1767
all 1768
all 1769
* 1604 1594
= 1771 1626
* 1604 1604
= 1773 1670
* 1604 1626
= 1775 1758
* 1594 1594
= 1777 1604
* 1594 1604
= 1779 1626
* 1594 1626
= 1781 1670
* 1594 1670
= 1783 1758
* 1594 1758
* 222 1758
+ 1786 1
= 1785 1787
+ 1604 1594
= 1789 1615
* 1594 1598
= 1791 1615
* 1758 1594
= 1793 1787
* 1670 1594
= 1795 1758
* 1626 1594
= 1797 1670
* 57 1594
= 1799 1594
+ 1758 57
+ 1757 57
= 1801 1802
s 1760
= 1804 1802
* 1802 1594
* 222 1802
+ 1807 1
= 1806 1808
* 1802 1604
* 222 1808
+ 1811 1
= 1810 1812
* 1802 1626
* 222 1812
+ 1815 1
= 1814 1816
* 1802 1670
* 222 1816
+ 1819 1
= 1818 1820
+ 1802 57
* 222 1675
+ 1823 1
= 1822 1824
+ 1808 1594
* 222 1824
+ 1827 1
= 1826 1828
+ 1812 1604
* 222 1828
+ 1831 1
= 1830 1832
+ 1816 1626
* 222 1832
+ 1835 1
= 1834 1836
+ 1820 1670
* 222 1836
+ 1839 1
= 1838 1840
* 222 1820
+ 1842 1
+ 1843 1802
* 222 1840
+ 1845 57
= 1844 1846
* 1802 1802
= 1848 1846
* 1675 1594
= 1850 1824
* 1675 1604
= 1852 1828
* 1675 1626
= 1854 1832
* 1675 1670
= 1856 1836
* 1675 1758
= 1858 1840
* 1675 1787
+ 1845 1
= 1860 1861
+ 1861 57
= 1863 1846
+ 403 0
= 1865 20
imp 1866 95
all 1867
imp 1868 95
* 9 9
= 175 1870
imp 1871 95
all 1872
imp 1873 95
imp 1874 95
imp 1869 1875
imp 1876 95
imp 1877 1874
all 1878
all 1879
* 1594 1787
* 222 1787
+ 1882 1
= 1881 1883
* 1594 1883
* 222 1883
+ 1886 1
= 1885 1887
* 1594 1887
* 222 1887
+ 1890 1
= 1889 1891
* 1594 1891
* 222 1891
+ 1894 1
= 1893 1895
+ 1626 1594
= 1897 1637
* 1594 1609
= 1899 1637
* 1891 1594
= 1901 1895
* 1887 1594
= 1903 1891
* 1883 1594
= 1905 1887
* 1787 1594
= 1907 1883
imp 192 95
imp 1909 210
all 1910
all 1911
= 625 118
imp 1913 95
all 1914
imp 1915 95
s 152
+ 1917 0
= 1918 154
imp 1919 95
all 1920
imp 1921 95
imp 114 1922
imp 304 1923
imp 1916 1924
all 1925
all 1926
all 1927
all 1928
+ 412 0
= 1930 154
imp 1931 95
all 1932
imp 1933 95
imp 1934 114
imp 556 1935
all 1936
all 1937
all 1938
+ 1648 1594
= 1940 1659
* 1594 1620
= 1942 1659
+ 1736 1594
= 1944 1747
* 1594 1664
= 1946 1747
* 1594 1747
* 222 1747
+ 1949 1
= 1948 1950
* 1594 1950
* 222 1950
+ 1953 1
= 1952 1954
* 1594 1954
* 222 1954
+ 1957 1
= 1956 1958
* 1594 1958
* 222 1958
+ 1961 1
= 1960 1962
* 1594 1962
* 222 1962
+ 1965 1
= 1964 1966
+ 1604 1598
= 1968 1620
+ 1626 1620
= 1970 1664
+ 1675 1664
= 1972 1758
+ 1824 1747
= 1974 1787
+ 1828 1950
= 1976 1883
+ 1832 1954
= 1978 1887
+ 1836 1958
= 1980 1891
+ 1840 1962
= 1982 1895
+ 1861 1966
* 222 1895
+ 1985 1
= 1984 1986
* 1594 1895
= 1988 1986
= 76 8
imp 1990 95
all 1991
imp 1992 95
imp 198 114
imp 1993 1994
all 1995
all 1996
imp 993 1169
imp 1998 95
imp 1999 95
imp 238 2000
imp 2001 95
imp 2002 95
all 2003
imp 2004 95
imp 2005 95
all 2006
imp 2007 95
imp 1020 110
imp 2008 2009
all 2010
all 2011
all 2012
all 2013
= 175 753
imp 2015 95
all 2016
imp 2017 95
imp 2018 1048
all 2019
all 2020
* 852 8
s 2022
= 625 2023
imp 2024 95
all 2025
imp 2026 95
* 0 2023
+ 2028 133
= 20 2029
imp 2030 95
all 2031
imp 2032 95
imp 2033 95
imp 2027 2034
imp 2035 95
imp 2036 95
imp 2021 2037
imp 2038 95
imp 2039 95
imp 238 2040
imp 2041 95
imp 2042 95
all 2043
imp 2044 95
imp 2045 95
all 2046
imp 2047 95
imp 1156 1009
imp 2049 95
imp 2050 95
imp 238 2051
imp 2052 95
imp 2053 95
all 2054
imp 2055 95
imp 2056 95
all 2057
imp 2058 95
imp 2059 1993
imp 2048 2060
imp 138 2061
all 2062
all 2063
all 2064
all 2065
all 2066
imp 851 308
all 2068
all 2069
imp 308 2070
all 2071
= 295 258
imp 2073 95
all 2074
imp 2075 95
imp 2059 114
imp 2048 2077
imp 138 2078
imp 2076 2079
all 2080
all 2081
all 2082
all 2083
all 2084
+ 75 0
= 2086 118
imp 2087 95
imp 486 2088
imp 2089 95
imp 2090 95
all 2091
imp 2092 95
imp 2093 95
all 2094
imp 2095 95
imp 308 2096
all 2097
all 2098
= 20 1
= 0 118
imp 2100 2101
+ 317 8
= 2103 133
imp 2104 95
all 2105
imp 2106 95
imp 2107 95
imp 486 2108
imp 2109 95
imp 556 2110
imp 2111 95
imp 2102 2112
imp 2113 95
imp 2090 2114
all 2115
all 2116
all 2117
all 2118
= 8 1
= 0 20
imp 2120 2121
+ 76 8
= 2123 118
imp 2124 95
all 2125
imp 2126 95
imp 2127 95
imp 442 2128
imp 2129 95
imp 304 2130
imp 2131 95
imp 2122 2132
imp 2133 95
imp 2134 95
all 2135
imp 2136 95
all 2137
all 2138
= 728 258
imp 2140 95
all 2141
imp 2142 95
+ 1209 20
= 2144 258
imp 2145 95
imp 2143 2146
imp 2147 95
= 10 258
imp 2149 95
all 2150
imp 2151 95
* 133 8
+ 2153 0
= 2154 258
imp 2155 95
imp 2152 2156
imp 2157 95
= 118 8
= 20 0
imp 2160 95
imp 2159 2161
imp 2162 95
imp 2158 2163
imp 2148 2164
all 2165
all 2166
all 2167
all 2168
all 2169
all 2170
imp 2100 2120
= 10 133
imp 2173 95
all 2174
imp 2175 95
= 1930 133
imp 2177 95
imp 2176 2178
imp 2179 95
imp 2180 95
all 2181
imp 2182 95
imp 556 2183
imp 2184 95
imp 2172 2185
imp 2186 95
imp 2114 2090
imp 2187 2188
imp 556 2189
all 2190
all 2191
all 2192
all 2193
imp 2114 2087
imp 2187 2195
all 2196
all 2197
all 2198
all 2199
imp 2120 197
imp 304 2093
imp 2202 95
imp 2201 2203
imp 2204 95
all 2088
imp 2206 95
imp 2205 2207
all 2208
all 2209
all 2210
= 1600 1
= 133 1
imp 2212 2213
= 295 1600
imp 2215 95
all 2216
imp 2217 95
= 10 1600
imp 2219 95
all 2220
imp 2221 95
* 1600 258
+ 2223 0
* 222 753
= 2224 2225
imp 2226 95
imp 2222 2227
imp 2228 95
imp 2229 95
all 2230
imp 2231 95
imp 2218 2232
imp 2233 95
imp 2214 2234
imp 2235 95
* 8 1606
s 2237
+ 2238 0
= 2239 264
imp 2240 95
all 2241
imp 2242 95
+ 269 2237
= 133 2244
imp 2245 95
all 2246
imp 2247 95
imp 2248 95
imp 2243 2249
imp 2250 95
imp 257 2251
imp 1454 2252
all 2253
all 2254
= 1327 1460
imp 2256 95
all 2257
imp 2258 95
+ 1465 575
= 20 2260
imp 2261 95
all 2262
imp 2263 95
imp 2264 95
imp 2259 2265
imp 2266 95
imp 2267 95
imp 2255 2268
imp 2269 95
imp 2270 95
imp 238 2271
imp 2272 95
imp 2273 95
all 2274
imp 2275 95
imp 2276 95
all 2277
imp 2278 95
= 175 1492
imp 2280 95
all 2281
imp 2282 95
imp 2283 2252
all 2284
all 2285
s 1356
* 2287 8
s 2288
= 1380 2289
imp 2290 95
all 2291
imp 2292 95
* 0 2289
+ 2294 258
= 20 2295
imp 2296 95
all 2297
imp 2298 95
imp 2299 95
imp 2293 2300
imp 2301 95
imp 2302 95
imp 2286 2303
imp 2304 95
imp 2305 95
imp 238 2306
imp 2307 95
imp 2308 95
all 2309
imp 2310 95
imp 2311 95
all 2312
imp 2313 95
imp 746 1376
all 2315
all 2316
imp 2317 840
imp 2318 95
imp 2319 95
imp 238 2320
imp 2321 95
imp 2322 95
all 2323
imp 2324 95
imp 2325 95
all 2326
imp 2327 95
+ 1110 0
= 2329 8
imp 2330 95
all 2331
imp 2332 95
* 1600 20
+ 2334 0
= 2335 2225
imp 2336 95
all 2337
imp 2338 95
* 1110 133
+ 2340 0
= 2341 118
imp 2342 95
all 2343
imp 2344 95
imp 2339 2345
imp 2333 2346
imp 2328 2347
imp 2314 2348
imp 2279 2349
imp 2236 2350
all 2351
all 2352
all 2353
all 2354
all 2355
all 2356
all 2357
all 2358
* 1615 1594
= 2360 1648
* 1615 1604
= 2362 1714
* 1615 1626
* 222 1714
+ 2365 1
= 2364 2366
* 1615 1670
* 222 2366
+ 2369 1
= 2368 2370
* 1615 1758
* 222 2370
+ 2373 1
= 2372 2374
+ 1594 1598
= 2376 1609
+ 1604 1615
= 2378 1637
+ 1626 1648
= 2380 1692
+ 1675 1714
* 222 1692
+ 2383 57
= 2382 2384
+ 1824 2366
* 222 2384
+ 2387 1
= 2386 2388
+ 1828 2370
* 222 2388
+ 2391 1
= 2390 2392
+ 1832 2374
* 222 2392
+ 2395 1
= 2394 2396
+ 57 2384
* 222 1697
+ 2399 1
= 2398 2400
+ 1594 2388
* 222 2400
+ 2403 1
= 2402 2404
+ 1609 2392
* 222 2404
+ 2407 57
= 2406 2408
+ 1637 2396
* 222 2408
+ 2411 1
= 2410 2412
* 1598 1594
= 2414 1615
+ 1648 1598
= 2416 1664
* 1598 1609
= 2418 1664
* 1598 1637
= 2420 1747
+ 1950 1598
* 222 1752
+ 2423 57
= 2422 2424
* 1598 1697
= 2426 2424
* 1598 2400
* 222 2424
+ 2429 1
= 2428 2430
* 1598 2404
* 222 2430
+ 2433 1
= 2432 2434
+ 2434 57
+ 2433 57
= 2436 2437
* 222 2434
+ 2439 1
+ 2440 1598
* 222 2437
+ 2442 57
= 2441 2443
* 1598 2408
= 2445 2443
* 1598 2412
* 222 2443
+ 2448 1
= 2447 2449
+ 2430 57
+ 2429 57
= 2451 2452
+ 2437 1594
* 222 2452
+ 2455 57
= 2454 2456
+ 2424 57
= 2458 1787
+ 2452 57
= 2460 1883
+ 2456 57
= 2462 1887
+ 2443 1609
= 2464 1891
+ 2449 1637
= 2466 1895
= 175 1606
imp 2468 95
all 2469
imp 2470 95
* 8 1677
s 2472
+ 2473 0
= 2474 264
imp 2475 95
all 2476
imp 2477 95
+ 269 2472
= 133 2479
imp 2480 95
all 2481
imp 2482 95
imp 2483 95
imp 2478 2484
imp 2485 95
imp 257 2486
imp 2471 2487
all 2488
all 2489
* 1611 8
s 2491
= 728 2492
imp 2493 95
all 2494
imp 2495 95
* 0 2492
+ 2497 118
= 20 2498
imp 2499 95
all 2500
imp 2501 95
imp 2502 95
imp 2496 2503
imp 2504 95
imp 2505 95
imp 2490 2506
imp 2507 95
imp 2508 95
imp 238 2509
imp 2510 95
imp 2511 95
all 2512
imp 2513 95
imp 2514 95
all 2515
imp 2516 95
imp 2517 95
all 2518
imp 746 2487
all 2520
all 2521
imp 2522 840
imp 2523 95
imp 2524 95
imp 238 2525
imp 2526 95
imp 2527 95
all 2528
imp 2529 95
imp 2530 95
all 2531
imp 2532 95
imp 2533 95
all 2534
imp 2535 95
hyp
spec 898 1677 2537
spec 2536 1606 2538
* 582 133
* 2540 118
+ 2541 0
= 2542 20
imp 2543 95
all 2544
imp 2545 95
= 175 1677
imp 2547 95
all 2548
imp 2549 95
imp 2550 1376
all 2551
all 2552
* 1683 8
s 2554
= 728 2555
imp 2556 95
all 2557
imp 2558 95
* 0 2555
+ 2560 118
= 20 2561
imp 2562 95
all 2563
imp 2564 95
imp 2565 95
imp 2559 2566
imp 2567 95
imp 2568 95
imp 2553 2569
imp 2570 95
imp 2571 95
imp 238 2572
imp 2573 95
imp 2574 95
all 2575
imp 2576 95
imp 2577 95
all 2578
imp 2579 95
imp 2580 95
all 2581
imp 2328 95
all 2583
imp 2584 95
spec 898 222 2537
spec 2585 1677 2586
* 753 258
* 2588 133
+ 2589 0
= 2590 118
imp 2591 95
all 2592
imp 2593 95
* 1677 1628
* 1617 1492
+ 2595 2596
+ 1639 2597
= 175 2598
imp 2599 95
all 2600
imp 2601 95
imp 2602 1376
all 2603
all 2604
* 1617 1356
+ 2595 2606
+ 1639 2607
s 2608
* 2609 8
s 2610
= 728 2611
imp 2612 95
all 2613
imp 2614 95
* 0 2611
+ 2616 118
= 20 2617
imp 2618 95
all 2619
imp 2620 95
imp 2621 95
imp 2615 2622
imp 2623 95
imp 2624 95
imp 2605 2625
imp 2626 95
imp 2627 95
imp 238 2628
imp 2629 95
imp 2630 95
all 2631
imp 2632 95
imp 2633 95
all 2634
imp 2635 95
* 786 575
+ 2637 0
= 2638 8
imp 2639 95
all 2640
imp 2641 95
imp 2642 95
imp 2636 2643
imp 2644 95
imp 2645 95
all 2646
+ 753 0
= 2648 1895
imp 2649 95
all 2650
imp 2651 95
= 175 1639
imp 2653 95
all 2654
imp 2655 95
imp 2656 1376
all 2657
all 2658
s 1895
+ 2660 0
* 1644 8
s 2662
= 2661 2663
imp 2664 95
all 2665
imp 2666 95
* 0 2663
+ 2668 1895
= 20 2669
imp 2670 95
all 2671
imp 2672 95
imp 2673 95
imp 2667 2674
imp 2675 95
imp 2676 95
imp 2659 2677
imp 2678 95
imp 2679 95
imp 238 2680
imp 2681 95
imp 2682 95
all 2683
imp 2684 95
imp 2685 95
all 2686
imp 2687 95
+ 2225 0
* 1677 1787
= 2689 2690
imp 2691 95
all 2692
imp 2693 95
= 175 1617
imp 2695 95
all 2696
imp 2697 95
imp 2698 1376
all 2699
all 2700
s 1787
+ 2702 0
* 1622 8
s 2704
= 2703 2705
imp 2706 95
all 2707
imp 2708 95
* 0 2705
+ 2710 1787
= 20 2711
imp 2712 95
all 2713
imp 2714 95
imp 2715 95
imp 2709 2716
imp 2717 95
imp 2718 95
imp 2701 2719
imp 2720 95
imp 2721 95
imp 238 2722
imp 2723 95
imp 2724 95
all 2725
imp 2726 95
imp 2727 95
all 2728
imp 2729 95
= 625 2492
imp 2731 95
all 2732
imp 2733 95
+ 2497 133
= 20 2735
imp 2736 95
all 2737
imp 2738 95
imp 2739 95
imp 2734 2740
imp 2741 95
imp 2742 95
imp 2490 2743
imp 2744 95
imp 2745 95
imp 238 2746
imp 2747 95
imp 2748 95
all 2749
imp 2750 95
imp 2751 95
all 2752
imp 2753 95
* 1606 1628
= 575 2755
* 222 1492
* 8 2757
s 2758
+ 2759 0
= 2760 264
imp 2761 95
all 2762
imp 2763 95
+ 269 2758
= 133 2765
imp 2766 95
all 2767
imp 2768 95
imp 2769 95
imp 2764 2770
imp 2771 95
imp 257 2772
imp 1412 2773
all 2774
all 2775
+ 1458 0
= 2777 1418
imp 2778 95
all 2779
imp 2780 95
+ 1423 582
= 20 2782
imp 2783 95
all 2784
imp 2785 95
imp 2786 95
imp 2781 2787
imp 2788 95
imp 2789 95
imp 2776 2790
imp 2791 95
imp 2792 95
imp 238 2793
imp 2794 95
imp 2795 95
all 2796
imp 2797 95
imp 2798 95
all 2799
imp 2800 95
* 8 1444
s 2802
+ 2803 0
= 2804 264
imp 2805 95
all 2806
imp 2807 95
+ 269 2802
= 133 2809
imp 2810 95
all 2811
imp 2812 95
imp 2813 95
imp 2808 2814
imp 2815 95
imp 257 2816
imp 2283 2817
all 2818
all 2819
+ 1381 0
= 2821 2289
imp 2822 95
all 2823
imp 2824 95
+ 2294 753
= 20 2826
imp 2827 95
all 2828
imp 2829 95
imp 2830 95
imp 2825 2831
imp 2832 95
imp 2833 95
imp 2820 2834
imp 2835 95
imp 2836 95
imp 238 2837
imp 2838 95
imp 2839 95
all 2840
imp 2841 95
imp 2842 95
all 2843
imp 2844 95
= 582 2755
= 1380 2492
imp 2847 95
all 2848
imp 2849 95
+ 2497 258
= 20 2851
imp 2852 95
all 2853
imp 2854 95
imp 2855 95
imp 2850 2856
imp 2857 95
imp 2858 95
imp 2490 2859
imp 2860 95
imp 2861 95
imp 238 2862
imp 2863 95
imp 2864 95
all 2865
imp 2866 95
imp 2867 95
all 2868
imp 2869 95
= 625 2555
imp 2871 95
all 2872
imp 2873 95
+ 2560 133
= 20 2875
imp 2876 95
all 2877
imp 2878 95
imp 2879 95
imp 2874 2880
imp 2881 95
imp 2882 95
imp 2553 2883
imp 2884 95
imp 2885 95
imp 238 2886
imp 2887 95
imp 2888 95
all 2889
imp 2890 95
imp 2891 95
all 2892
imp 2893 95
* 222 786
+ 2895 0
= 2896 2690
imp 2897 95
all 2898
imp 2899 95
= 728 2663
imp 2901 95
all 2902
imp 2903 95
+ 2668 118
= 20 2905
imp 2906 95
all 2907
imp 2908 95
imp 2909 95
imp 2904 2910
imp 2911 95
imp 2912 95
imp 2659 2913
imp 2914 95
imp 2915 95
imp 238 2916
imp 2917 95
imp 2918 95
all 2919
imp 2920 95
imp 2921 95
all 2922
imp 2923 95
+ 786 0
= 2925 8
imp 2926 95
all 2927
imp 2928 95
* 1617 1269
+ 2595 2930
+ 1639 2931
= 175 2932
imp 2933 95
all 2934
imp 2935 95
imp 2936 1376
all 2937
all 2938
* 1617 1301
+ 2595 2940
+ 1639 2941
s 2942
* 2943 8
s 2944
= 728 2945
imp 2946 95
all 2947
imp 2948 95
* 0 2945
+ 2950 118
= 20 2951
imp 2952 95
all 2953
imp 2954 95
imp 2955 95
imp 2949 2956
imp 2957 95
imp 2958 95
imp 2939 2959
imp 2960 95
imp 2961 95
imp 238 2962
imp 2963 95
imp 2964 95
all 2965
imp 2966 95
imp 2967 95
all 2968
imp 2969 95
* 1356 582
+ 2971 0
= 2972 8
imp 2973 95
all 2974
imp 2975 95
imp 2976 95
imp 2970 2977
imp 2978 95
imp 2979 95
all 2980
imp 2981 95
imp 2929 2982
imp 2924 2983
imp 2900 2984
imp 2730 2985
imp 123 2986
imp 2894 2987
imp 2870 2988
imp 2846 2989
imp 2845 2990
* 222 1272
* 8 2992
s 2993
+ 2994 0
= 2995 264
imp 2996 95
all 2997
imp 2998 95
+ 269 2993
= 133 3000
imp 3001 95
all 3002
imp 3003 95
imp 3004 95
imp 2999 3005
imp 3006 95
imp 257 3007
imp 1307 3008
all 3009
all 3010
+ 1416 0
= 3012 1330
imp 3013 95
all 3014
imp 3015 95
+ 1335 786
= 20 3017
imp 3018 95
all 3019
imp 3020 95
imp 3021 95
imp 3016 3022
imp 3023 95
imp 3024 95
imp 3011 3025
imp 3026 95
imp 3027 95
imp 238 3028
imp 3029 95
imp 3030 95
all 3031
imp 3032 95
imp 3033 95
all 3034
imp 3035 95
= 753 2755
= 1327 2492
imp 3038 95
all 3039
imp 3040 95
+ 2497 575
= 20 3042
imp 3043 95
all 3044
imp 3045 95
imp 3046 95
imp 3041 3047
imp 3048 95
imp 3049 95
imp 2490 3050
imp 3051 95
imp 3052 95
imp 238 3053
imp 3054 95
imp 3055 95
all 3056
imp 3057 95
imp 3058 95
all 3059
imp 3060 95
= 1380 2555
imp 3062 95
all 3063
imp 3064 95
+ 2560 258
= 20 3066
imp 3067 95
all 3068
imp 3069 95
imp 3070 95
imp 3065 3071
imp 3072 95
imp 3073 95
imp 2553 3074
imp 3075 95
imp 3076 95
imp 238 3077
imp 3078 95
imp 3079 95
all 3080
imp 3081 95
imp 3082 95
all 3083
imp 3084 95
= 625 2705
imp 3086 95
all 3087
imp 3088 95
+ 2710 133
= 20 3090
imp 3091 95
all 3092
imp 3093 95
imp 3094 95
imp 3089 3095
imp 3096 95
imp 3097 95
imp 2701 3098
imp 3099 95
imp 3100 95
imp 238 3101
imp 3102 95
imp 3103 95
all 3104
imp 3105 95
imp 3106 95
all 3107
imp 3108 95
* 222 1356
+ 3110 0
* 1677 20
= 3111 3112
imp 3113 95
all 3114
imp 3115 95
+ 1356 0
= 3117 8
imp 3118 95
all 3119
imp 3120 95
* 1617 1272
+ 2595 3122
+ 1639 3123
= 175 3124
imp 3125 95
all 3126
imp 3127 95
imp 3128 1376
all 3129
all 3130
s 2598
* 3132 8
s 3133
= 728 3134
imp 3135 95
all 3136
imp 3137 95
* 0 3134
+ 3139 118
= 20 3140
imp 3141 95
all 3142
imp 3143 95
imp 3144 95
imp 3138 3145
imp 3146 95
imp 3147 95
imp 3131 3148
imp 3149 95
imp 3150 95
imp 238 3151
imp 3152 95
imp 3153 95
all 3154
imp 3155 95
imp 3156 95
all 3157
imp 3158 95
* 1301 753
+ 3160 0
= 3161 8
imp 3162 95
all 3163
imp 3164 95
imp 3165 95
imp 3159 3166
imp 3167 95
imp 3168 95
all 3169
imp 3170 95
imp 3121 3171
imp 2924 3172
imp 3116 3173
imp 3109 3174
imp 138 3175
imp 3085 3176
imp 3061 3177
imp 3037 3178
imp 3036 3179
all 3180
= 175 1272
imp 3182 95
all 3183
imp 3184 95
* 222 1504
* 8 3186
s 3187
+ 3188 0
= 3189 264
imp 3190 95
all 3191
imp 3192 95
+ 269 3187
= 133 3194
imp 3195 95
all 3196
imp 3197 95
imp 3198 95
imp 3193 3199
imp 3200 95
imp 257 3201
imp 3185 3202
all 3203
all 3204
+ 2287 0
s 1492
* 3207 8
s 3208
= 3206 3209
imp 3210 95
all 3211
imp 3212 95
* 0 3209
+ 3214 1356
= 20 3215
imp 3216 95
all 3217
imp 3218 95
imp 3219 95
imp 3213 3220
imp 3221 95
imp 3222 95
imp 3205 3223
imp 3224 95
imp 3225 95
imp 238 3226
imp 3227 95
imp 3228 95
all 3229
imp 3230 95
imp 3231 95
all 3232
imp 3233 95
= 786 2755
= 2777 2492
imp 3236 95
all 3237
imp 3238 95
+ 2497 582
= 20 3240
imp 3241 95
all 3242
imp 3243 95
imp 3244 95
imp 3239 3245
imp 3246 95
imp 3247 95
imp 2490 3248
imp 3249 95
imp 3250 95
imp 238 3251
imp 3252 95
imp 3253 95
all 3254
imp 3255 95
imp 3256 95
all 3257
imp 3258 95
+ 258 0
= 3260 118
imp 3261 95
all 3262
imp 3263 95
* 222 1301
+ 3265 0
= 3266 3112
imp 3267 95
all 3268
imp 3269 95
+ 1301 0
= 3271 8
imp 3272 95
all 3273
imp 3274 95
* 1617 1504
+ 2595 3276
+ 1639 3277
= 175 3278
imp 3279 95
all 3280
imp 3281 95
imp 3282 1376
all 3283
all 3284
s 2932
* 3286 8
s 3287
= 728 3288
imp 3289 95
all 3290
imp 3291 95
* 0 3288
+ 3293 118
= 20 3294
imp 3295 95
all 3296
imp 3297 95
imp 3298 95
imp 3292 3299
imp 3300 95
imp 3301 95
imp 3285 3302
imp 3303 95
imp 3304 95
imp 238 3305
imp 3306 95
imp 3307 95
all 3308
imp 3309 95
imp 3310 95
all 3311
imp 3312 95
* 1492 786
+ 3314 0
= 3315 8
imp 3316 95
all 3317
imp 3318 95
imp 3319 95
imp 3313 3320
imp 3321 95
imp 3322 95
all 3323
imp 3324 95
imp 3275 3325
imp 2924 3326
imp 3270 3327
imp 3109 3328
imp 3264 3329
imp 3085 3330
imp 3259 3331
imp 3235 3332
imp 3234 3333
all 3334
all 3335
= 175 1504
imp 3337 95
all 3338
imp 3339 95
* 222 1243
* 8 3341
s 3342
+ 3343 0
= 3344 264
imp 3345 95
all 3346
imp 3347 95
+ 269 3342
= 133 3349
imp 3350 95
all 3351
imp 3352 95
imp 3353 95
imp 3348 3354
imp 3355 95
imp 257 3356
imp 3340 3357
all 3358
all 3359
+ 1328 0
* 1270 8
s 3362
= 3361 3363
imp 3364 95
all 3365
imp 3366 95
* 0 3363
+ 3368 1301
= 20 3369
imp 3370 95
all 3371
imp 3372 95
imp 3373 95
imp 3367 3374
imp 3375 95
imp 3376 95
imp 3360 3377
imp 3378 95
imp 3379 95
imp 238 3380
imp 3381 95
imp 3382 95
all 3383
imp 3384 95
imp 3385 95
all 3386
imp 3387 95
= 1356 2755
+ 2757 0
= 3390 3112
imp 3391 95
all 3392
imp 3393 95
+ 1492 0
= 3395 8
imp 3396 95
all 3397
imp 3398 95
* 1617 1243
+ 2595 3400
+ 1639 3401
= 175 3402
imp 3403 95
all 3404
imp 3405 95
imp 3406 1376
all 3407
all 3408
s 3124
* 3410 8
s 3411
= 728 3412
imp 3413 95
all 3414
imp 3415 95
* 0 3412
+ 3417 118
= 20 3418
imp 3419 95
all 3420
imp 3421 95
imp 3422 95
imp 3416 3423
imp 3424 95
imp 3425 95
imp 3409 3426
imp 3427 95
imp 3428 95
imp 238 3429
imp 3430 95
imp 3431 95
all 3432
imp 3433 95
imp 3434 95
all 3435
imp 3436 95
* 1269 1356
+ 3438 0
= 3439 8
imp 3440 95
all 3441
imp 3442 95
imp 3443 95
imp 3437 3444
imp 3445 95
imp 3446 95
all 3447
imp 3448 95
imp 3399 3449
imp 2924 3450
imp 3394 3451
imp 3109 3452
imp 138 3453
imp 3085 3454
imp 3061 3455
imp 3389 3456
imp 3388 3457
all 3458
all 3459
all 3460
+ 3207 0
= 3462 1275
imp 3463 95
all 3464
imp 3465 95
+ 1280 1492
= 20 3467
imp 3468 95
all 3469
imp 3470 95
imp 3471 95
imp 3466 3472
imp 3473 95
imp 3474 95
imp 1268 3475
imp 3476 95
imp 3477 95
imp 238 3478
imp 3479 95
imp 3480 95
all 3481
imp 3482 95
imp 3483 95
all 3484
imp 3485 95
= 1301 2755
= 1445 3112
imp 3488 95
all 3489
imp 3490 95
* 1617 1248
+ 2595 3492
+ 1356 3493
= 175 3494
imp 3495 95
all 3496
imp 3497 95
imp 3498 1376
all 3499
all 3500
+ 753 3277
s 3502
* 3503 8
s 3504
= 728 3505
imp 3506 95
all 3507
imp 3508 95
* 0 3505
+ 3510 118
= 20 3511
imp 3512 95
all 3513
imp 3514 95
imp 3515 95
imp 3509 3516
imp 3517 95
imp 3518 95
imp 3501 3519
imp 3520 95
imp 3521 95
imp 238 3522
imp 3523 95
imp 3524 95
all 3525
imp 3526 95
imp 3527 95
all 3528
imp 3529 95
* 1272 1301
+ 3531 0
= 3532 8
imp 3533 95
all 3534
imp 3535 95
imp 3536 95
imp 3530 3537
imp 3538 95
imp 3539 95
all 3540
imp 3541 95
imp 1490 3542
imp 1485 3543
imp 3491 3544
imp 3109 3545
imp 138 3546
imp 3085 3547
imp 3061 3548
imp 3487 3549
imp 3486 3550
all 3551
all 3552
all 3553
all 3554
= 175 1248
imp 3556 95
all 3557
imp 3558 95
v n18
* 222 3560
* 8 3561
s 3562
+ 3563 0
= 3564 264
imp 3565 95
all 3566
imp 3567 95
+ 269 3562
= 133 3569
imp 3570 95
all 3571
imp 3572 95
imp 3573 95
imp 3568 3574
imp 3575 95
imp 257 3576
imp 3559 3577
all 3578
all 3579
s 1504
* 3581 8
s 3582
= 1271 3583
imp 3584 95
all 3585
imp 3586 95
* 0 3583
+ 3588 1269
= 20 3589
imp 3590 95
all 3591
imp 3592 95
imp 3593 95
imp 3587 3594
imp 3595 95
imp 3596 95
imp 3580 3597
imp 3598 95
imp 3599 95
imp 238 3600
imp 3601 95
imp 3602 95
all 3603
imp 3604 95
imp 3605 95
all 3606
imp 3607 95
= 1492 2755
+ 2992 0
= 3610 3112
imp 3611 95
all 3612
imp 3613 95
+ 1272 0
= 3615 8
imp 3616 95
all 3617
imp 3618 95
* 1301 1628
* 1617 3560
+ 3620 3621
+ 1356 3622
= 175 3623
imp 3624 95
all 3625
imp 3626 95
imp 3627 1376
all 3628
all 3629
* 786 1628
+ 3631 3400
+ 753 3632
s 3633
* 3634 8
s 3635
= 728 3636
imp 3637 95
all 3638
imp 3639 95
* 0 3636
+ 3641 118
= 20 3642
imp 3643 95
all 3644
imp 3645 95
imp 3646 95
imp 3640 3647
imp 3648 95
imp 3649 95
imp 3630 3650
imp 3651 95
imp 3652 95
imp 238 3653
imp 3654 95
imp 3655 95
all 3656
imp 3657 95
imp 3658 95
all 3659
imp 3660 95
* 1504 1492
+ 3662 0
= 3663 8
imp 3664 95
all 3665
imp 3666 95
imp 3667 95
imp 3661 3668
imp 3669 95
imp 3670 95
all 3671
imp 3672 95
imp 3619 3673
imp 1485 3674
imp 3614 3675
imp 3109 3676
imp 138 3677
imp 1408 3678
imp 3061 3679
imp 3609 3680
imp 3608 3681
all 3682
all 3683
all 3684
all 3685
all 3686
= 175 3560
imp 3688 95
all 3689
imp 3690 95
v n19
* 222 3692
* 8 3693
s 3694
+ 3695 0
= 3696 264
imp 3697 95
all 3698
imp 3699 95
+ 269 3694
= 133 3701
imp 3702 95
all 3703
imp 3704 95
imp 3705 95
imp 3700 3706
imp 3707 95
imp 257 3708
imp 3691 3709
all 3710
all 3711
+ 1273 0
s 1243
* 3714 8
s 3715
= 3713 3716
imp 3717 95
all 3718
imp 3719 95
* 0 3716
+ 3721 1272
= 20 3722
imp 3723 95
all 3724
imp 3725 95
imp 3726 95
imp 3720 3727
imp 3728 95
imp 3729 95
imp 3712 3730
imp 3731 95
imp 3732 95
imp 238 3733
imp 3734 95
imp 3735 95
all 3736
imp 3737 95
imp 3738 95
all 3739
imp 3740 95
= 1269 2755
+ 3186 0
= 3743 3112
imp 3744 95
all 3745
imp 3746 95
+ 1504 0
= 3748 8
imp 3749 95
all 3750
imp 3751 95
* 1492 3692
+ 3620 3753
+ 1356 3754
= 175 3755
imp 3756 95
all 3757
imp 3758 95
imp 3759 1376
all 3760
all 3761
* 1356 1248
+ 3631 3763
+ 753 3764
s 3765
* 3766 8
s 3767
= 728 3768
imp 3769 95
all 3770
imp 3771 95
* 0 3768
+ 3773 118
= 20 3774
imp 3775 95
all 3776
imp 3777 95
imp 3778 95
imp 3772 3779
imp 3780 95
imp 3781 95
imp 3762 3782
imp 3783 95
imp 3784 95
imp 238 3785
imp 3786 95
imp 3787 95
all 3788
imp 3789 95
imp 3790 95
all 3791
imp 3792 95
* 1243 1269
+ 3794 0
= 3795 8
imp 3796 95
all 3797
imp 3798 95
imp 3799 95
imp 3793 3800
imp 3801 95
imp 3802 95
all 3803
imp 3804 95
imp 3752 3805
imp 1485 3806
imp 3747 3807
imp 1443 3808
imp 138 3809
imp 1408 3810
imp 3061 3811
imp 3742 3812
imp 3741 3813
all 3814
all 3815
all 3816
all 3817
all 3818
all 3819
= 175 3692
imp 3821 95
all 3822
imp 3823 95
v n20
* 222 3825
* 8 3826
s 3827
+ 3828 0
= 3829 264
imp 3830 95
all 3831
imp 3832 95
+ 269 3827
= 133 3834
imp 3835 95
all 3836
imp 3837 95
imp 3838 95
imp 3833 3839
imp 3840 95
imp 257 3841
imp 3824 3842
all 3843
all 3844
+ 3581 0
s 1248
* 3847 8
s 3848
= 3846 3849
imp 3850 95
all 3851
imp 3852 95
* 0 3849
+ 3854 1504
= 20 3855
imp 3856 95
all 3857
imp 3858 95
imp 3859 95
imp 3853 3860
imp 3861 95
imp 3862 95
imp 3845 3863
imp 3864 95
imp 3865 95
imp 238 3866
imp 3867 95
imp 3868 95
all 3869
imp 3870 95
imp 3871 95
all 3872
imp 3873 95
* 1606 582
= 1272 3875
+ 3341 0
= 3877 3112
imp 3878 95
all 3879
imp 3880 95
+ 1243 0
= 3882 8
imp 3883 95
all 3884
imp 3885 95
* 1492 3825
+ 1491 3887
+ 1356 3888
= 175 3889
imp 3890 95
all 3891
imp 3892 95
imp 3893 1376
all 3894
all 3895
* 1356 3560
+ 1503 3897
+ 753 3898
s 3899
* 3900 8
s 3901
= 728 3902
imp 3903 95
all 3904
imp 3905 95
* 0 3902
+ 3907 118
= 20 3908
imp 3909 95
all 3910
imp 3911 95
imp 3912 95
imp 3906 3913
imp 3914 95
imp 3915 95
imp 3896 3916
imp 3917 95
imp 3918 95
imp 238 3919
imp 3920 95
imp 3921 95
all 3922
imp 3923 95
imp 3924 95
all 3925
imp 3926 95
* 1248 1272
+ 3928 0
= 3929 8
imp 3930 95
all 3931
imp 3932 95
imp 3933 95
imp 3927 3934
imp 3935 95
imp 3936 95
all 3937
imp 3938 95
imp 3886 3939
imp 1485 3940
imp 3881 3941
imp 1443 3942
imp 138 3943
imp 1408 3944
imp 3061 3945
imp 3876 3946
imp 3874 3947
all 3948
all 3949
all 3950
all 3951
all 3952
all 3953
all 3954
= 175 3825
imp 3956 95
all 3957
imp 3958 95
v n21
* 222 3960
* 8 3961
s 3962
+ 3963 0
= 3964 264
imp 3965 95
all 3966
imp 3967 95
+ 269 3962
= 133 3969
imp 3970 95
all 3971
imp 3972 95
imp 3973 95
imp 3968 3974
imp 3975 95
imp 257 3976
imp 3959 3977
all 3978
all 3979
+ 3714 0
s 3560
* 3982 8
s 3983
= 3981 3984
imp 3985 95
all 3986
imp 3987 95
* 0 3984
+ 3989 1243
= 20 3990
imp 3991 95
all 3992
imp 3993 95
imp 3994 95
imp 3988 3995
imp 3996 95
imp 3997 95
imp 3980 3998
imp 3999 95
imp 4000 95
imp 238 4001
imp 4002 95
imp 4003 95
all 4004
imp 4005 95
imp 4006 95
all 4007
imp 4008 95
= 1504 1302
imp 1307 2487
all 4011
all 4012
imp 4013 1344
imp 4014 95
imp 4015 95
imp 238 4016
imp 4017 95
imp 4018 95
all 4019
imp 4020 95
imp 4021 95
all 4022
imp 4023 95
+ 1249 0
= 4025 3112
imp 4026 95
all 4027
imp 4028 95
+ 1248 0
= 4030 8
imp 4031 95
all 4032
imp 4033 95
* 1492 3960
+ 1491 4035
+ 1356 4036
= 175 4037
imp 4038 95
all 4039
imp 4040 95
imp 4041 1376
all 4042
all 4043
* 1356 3692
+ 1503 4045
+ 753 4046
s 4047
* 4048 8
s 4049
= 728 4050
imp 4051 95
all 4052
imp 4053 95
* 0 4050
+ 4055 118
= 20 4056
imp 4057 95
all 4058
imp 4059 95
imp 4060 95
imp 4054 4061
imp 4062 95
imp 4063 95
imp 4044 4064
imp 4065 95
imp 4066 95
imp 238 4067
imp 4068 95
imp 4069 95
all 4070
imp 4071 95
imp 4072 95
all 4073
imp 4074 95
* 3560 1504
+ 4076 0
= 4077 8
imp 4078 95
all 4079
imp 4080 95
imp 4081 95
imp 4075 4082
imp 4083 95
imp 4084 95
all 4085
imp 4086 95
imp 4034 4087
imp 1485 4088
imp 4029 4089
imp 1443 4090
imp 138 4091
imp 1408 4092
imp 4024 4093
imp 4010 4094
imp 4009 4095
all 4096
all 4097
all 4098
all 4099
all 4100
all 4101
all 4102
all 4103
= 175 3960
imp 4105 95
all 4106
imp 4107 95
v n22
* 222 4109
* 8 4110
s 4111
+ 4112 0
= 4113 264
imp 4114 95
all 4115
imp 4116 95
+ 269 4111
= 133 4118
imp 4119 95
all 4120
imp 4121 95
imp 4122 95
imp 4117 4123
imp 4124 95
imp 257 4125
imp 4108 4126
all 4127
all 4128
+ 3847 0
s 3692
* 4131 8
s 4132
= 4130 4133
imp 4134 95
all 4135
imp 4136 95
* 0 4133
+ 4138 1248
= 20 4139
imp 4140 95
all 4141
imp 4142 95
imp 4143 95
imp 4137 4144
imp 4145 95
imp 4146 95
imp 4129 4147
imp 4148 95
imp 4149 95
imp 238 4150
imp 4151 95
imp 4152 95
all 4153
imp 4154 95
imp 4155 95
all 4156
imp 4157 95
= 1243 1302
+ 3561 0
= 4160 1446
imp 4161 95
all 4162
imp 4163 95
+ 3560 0
= 4165 8
imp 4166 95
all 4167
imp 4168 95
* 1492 4109
+ 1491 4170
+ 1356 4171
= 175 4172
imp 4173 95
all 4174
imp 4175 95
imp 4176 1376
all 4177
all 4178
* 1356 3825
+ 1503 4180
+ 753 4181
s 4182
* 4183 8
s 4184
= 728 4185
imp 4186 95
all 4187
imp 4188 95
* 0 4185
+ 4190 118
= 20 4191
imp 4192 95
all 4193
imp 4194 95
imp 4195 95
imp 4189 4196
imp 4197 95
imp 4198 95
imp 4179 4199
imp 4200 95
imp 4201 95
imp 238 4202
imp 4203 95
imp 4204 95
all 4205
imp 4206 95
imp 4207 95
all 4208
imp 4209 95
* 3692 1243
+ 4211 0
= 4212 8
imp 4213 95
all 4214
imp 4215 95
imp 4216 95
imp 4210 4217
imp 4218 95
imp 4219 95
all 4220
imp 4221 95
imp 4169 4222
imp 1485 4223
imp 4164 4224
imp 1443 4225
imp 138 4226
imp 1408 4227
imp 1355 4228
imp 4159 4229
imp 4158 4230
all 4231
all 4232
all 4233
all 4234
all 4235
all 4236
all 4237
all 4238
all 4239
= 175 4109
imp 4241 95
all 4242
imp 4243 95
v n23
* 222 4245
* 8 4246
s 4247
+ 4248 0
= 4249 264
imp 4250 95
all 4251
imp 4252 95
+ 269 4247
= 133 4254
imp 4255 95
all 4256
imp 4257 95
imp 4258 95
imp 4253 4259
imp 4260 95
imp 257 4261
imp 4244 4262
all 4263
all 4264
s 3825
* 4266 8
s 4267
= 1271 4268
imp 4269 95
all 4270
imp 4271 95
* 0 4268
+ 4273 1269
= 20 4274
imp 4275 95
all 4276
imp 4277 95
imp 4278 95
imp 4272 4279
imp 4280 95
imp 4281 95
imp 4265 4282
imp 4283 95
imp 4284 95
imp 238 4285
imp 4286 95
imp 4287 95
all 4288
imp 4289 95
imp 4290 95
all 4291
imp 4292 95
= 1248 1302
+ 3693 0
= 4295 1446
imp 4296 95
all 4297
imp 4298 95
+ 3692 0
= 4300 8
imp 4301 95
all 4302
imp 4303 95
* 1492 4245
+ 1491 4305
+ 1356 4306
= 175 4307
imp 4308 95
all 4309
imp 4310 95
imp 4311 1376
all 4312
all 4313
* 1356 3960
+ 1503 4315
+ 753 4316
s 4317
* 4318 8
s 4319
= 728 4320
imp 4321 95
all 4322
imp 4323 95
* 0 4320
+ 4325 118
= 20 4326
imp 4327 95
all 4328
imp 4329 95
imp 4330 95
imp 4324 4331
imp 4332 95
imp 4333 95
imp 4314 4334
imp 4335 95
imp 4336 95
imp 238 4337
imp 4338 95
imp 4339 95
all 4340
imp 4341 95
imp 4342 95
all 4343
imp 4344 95
* 3825 1492
+ 4346 0
= 4347 8
imp 4348 95
all 4349
imp 4350 95
imp 4351 95
imp 4345 4352
imp 4353 95
imp 4354 95
all 4355
imp 4356 95
imp 4304 4357
imp 1485 4358
imp 4299 4359
imp 1443 4360
imp 138 4361
imp 1408 4362
imp 1355 4363
imp 4294 4364
imp 4293 4365
all 4366
all 4367
all 4368
all 4369
all 4370
all 4371
all 4372
all 4373
all 4374
all 4375
v n24
* 222 4377
* 8 4378
s 4379
+ 4380 0
= 4381 264
imp 4382 95
all 4383
imp 4384 95
+ 269 4379
= 133 4386
imp 4387 95
all 4388
imp 4389 95
imp 4390 95
imp 4385 4391
imp 4392 95
imp 257 4393
imp 1247 4394
all 4395
all 4396
imp 4397 1289
imp 4398 95
imp 4399 95
imp 238 4400
imp 4401 95
imp 4402 95
all 4403
imp 4404 95
imp 4405 95
all 4406
imp 4407 95
+ 3826 0
= 4409 1446
imp 4410 95
all 4411
imp 4412 95
+ 3825 0
= 4414 8
imp 4415 95
all 4416
imp 4417 95
* 3960 1492
+ 4419 0
= 4420 8
imp 4421 95
all 4422
imp 4423 95
imp 4424 95
imp 1535 4425
imp 4426 95
imp 4427 95
all 4428
imp 4429 95
imp 4418 4430
imp 1485 4431
imp 4413 4432
imp 1443 4433
imp 138 4434
imp 1408 4435
imp 1355 4436
imp 1303 4437
imp 4408 4438
all 4439
all 4440
all 4441
all 4442
all 4443
all 4444
all 4445
all 4446
all 4447
all 4448
all 4449
spec 1568 582 2537
spec 4450 575 4451
spec 4376 133 4452
spec 4240 1677 4453
spec 4104 1606 4454
spec 3955 1628 4455
spec 3820 1617 4456
spec 3687 1677 4457
spec 3555 1639 4458
spec 3461 8 4459
spec 3336 0 4460
spec 3181 1787 4461
spec 2991 1895 4462
mp 2801 4463 2537
= 582 0
= 1760 0
= 0 2755
= 2755 0
* 1604 1628
* 1604 0
= 4469 4470
refl 4469
law 4472
subst 4471 1628 1626 2537 4473
* 0 1628
= 2755 4475
refl 2755
law 4477
subst 4476 1606 1604 2537 4478
subst 4468 4469 1775 4474 4479
subst 4468 1775 1758 2537 4480
subst 4467 2755 1758 4481 4478
subst 4466 1758 2755 4482 2537
subst 4465 1760 2755 4483 2537
mp 2756 4464 4484
mp 2754 4485 2537
mp 2580 4486 2537
imp 2580 127
imp 2870 4488
imp 2580 114
imp 2754 4490
all 4491
spec 4492 8 2537
spec 4489 0 4493
mp 2754 4494 2537
mp 2580 4495 2537
mp 114 4487 4496
= 728 2705
imp 4498 95
all 4499
imp 4500 95
+ 2710 118
= 20 4502
imp 4503 95
all 4504
imp 4505 95
imp 4506 95
imp 4501 4507
imp 4508 95
imp 4509 95
imp 2701 4510
imp 4511 95
imp 4512 95
imp 238 4513
imp 4514 95
imp 4515 95
all 4516
imp 4517 95
imp 4518 95
all 4519
imp 4520 95
= 1787 0
= 0 1787
+ 1787 1
spec 3 1787 2537
+ 1787 0
= 4524 4526
refl 1
law 4528
refl 4524
law 4530
subst 4527 1 1 4529 4531
= 1787 2
= 1786 0
* 1594 0
= 1785 4535
= 1758 0
+ 1758 1
spec 3 1758 2537
+ 1758 0
= 4538 4540
refl 4538
law 4542
subst 4541 1 1 4529 4543
= 1758 2
= 1757 0
= 1783 4535
= 1670 0
+ 1670 1
spec 3 1670 2537
+ 1670 0
= 4549 4551
refl 4549
law 4553
subst 4552 1 1 4529 4554
= 1670 2
= 1669 0
= 1781 4535
= 1626 0
+ 1626 1
spec 3 1626 2537
+ 1626 0
= 4560 4562
refl 4560
law 4564
subst 4563 1 1 4529 4565
= 1626 2
= 1625 0
= 1779 4535
= 1604 0
+ 1604 1
spec 3 1604 2537
+ 1604 0
= 4571 4573
refl 4571
law 4575
subst 4574 1 1 4529 4576
= 1604 2
= 1603 0
= 1777 4535
= 1594 0
+ 1594 1
spec 3 1594 2537
+ 1594 0
= 4582 4584
refl 4582
law 4586
subst 4585 1 1 4529 4587
= 1594 2
= 1593 0
* 1594 57
spec 59 1594 2537
= 4591 4535
refl 57
law 4594
refl 4591
law 4596
subst 4593 57 57 4595 4597
= 1593 58
refl 1593
law 4600
subst 4599 222 1594 2537 4601
subst 4590 4591 4591 4598 4602
subst 4590 4591 1594 4592 4603
refl 1594
law 4605
subst 4589 1593 1594 4604 4606
subst 4581 4582 4582 4588 4607
subst 4581 4582 1594 4583 4608
refl 1777
law 4610
subst 4580 1594 1594 4609 4611
* 0 1594
= 1603 4613
refl 1603
law 4615
subst 4614 222 1594 2537 4616
subst 4579 1777 1777 4612 4617
subst 4579 1777 1604 2537 4618
refl 1604
law 4620
subst 4578 1603 1604 4619 4621
subst 4570 4571 4571 4577 4622
subst 4570 4571 1604 4572 4623
refl 1779
law 4625
subst 4569 1604 1604 4624 4626
* 0 1604
= 1625 4628
refl 1625
law 4630
subst 4629 222 1594 2537 4631
subst 4568 1779 1779 4627 4632
subst 4568 1779 1626 2537 4633
refl 1626
law 4635
subst 4567 1625 1626 4634 4636
subst 4559 4560 4560 4566 4637
subst 4559 4560 1626 4561 4638
refl 1781
law 4640
subst 4558 1626 1626 4639 4641
* 0 1626
= 1669 4643
refl 1669
law 4645
subst 4644 222 1594 2537 4646
subst 4557 1781 1781 4642 4647
subst 4557 1781 1670 2537 4648
refl 1670
law 4650
subst 4556 1669 1670 4649 4651
subst 4548 4549 4549 4555 4652
subst 4548 4549 1670 4550 4653
refl 1783
law 4655
subst 4547 1670 1670 4654 4656
* 0 1670
= 1757 4658
refl 1757
law 4660
subst 4659 222 1594 2537 4661
subst 4546 1783 1783 4657 4662
subst 4546 1783 1758 2537 4663
refl 1758
law 4665
subst 4545 1757 1758 4664 4666
subst 4537 4538 4538 4544 4667
subst 4537 4538 1758 4539 4668
refl 1785
law 4670
subst 4536 1758 1758 4669 4671
* 0 1758
= 1786 4673
refl 1786
law 4675
subst 4674 222 1594 2537 4676
subst 4534 1785 1785 4672 4677
subst 4534 1785 1787 2537 4678
refl 1787
law 4680
subst 4533 1786 1787 4679 4681
subst 4522 4524 4524 4532 4682
subst 4522 4524 1787 4525 4683
subst 4523 1787 1787 4684 4681
subst 4522 1787 1787 4685 4684
imp 574 1376
all 4687
all 4688
* 362 8
s 4690
= 2703 4691
imp 4692 95
all 4693
imp 4694 95
* 0 4691
+ 4696 1787
= 20 4697
imp 4698 95
all 4699
imp 4700 95
imp 4701 95
imp 4695 4702
imp 4703 95
imp 4704 95
imp 4689 4705
imp 4706 95
imp 4707 95
imp 238 4708
imp 4709 95
imp 4710 95
all 4711
imp 4712 95
imp 4713 95
all 4714
imp 4715 95
= 1615 0
= 0 1617
refl 1617
law 4719
subst 4718 1617 1615 2537 4720
+ 1615 1
spec 3 1615 2537
+ 1615 0
= 4722 4724
refl 4722
law 4726
subst 4725 1 1 4529 4727
= 1615 2
= 1614 0
= 1791 4535
= 1598 0
= 1597 4584
refl 1597
law 4734
subst 4733 57 57 4595 4735
= 1598 1570
refl 1598
law 4738
subst 4737 1593 1594 4604 4739
subst 4732 1597 1597 4736 4740
subst 4732 1597 1598 2537 4741
refl 1791
law 4743
subst 4731 1598 1598 4742 4744
* 0 1598
= 1614 4746
refl 1614
law 4748
subst 4747 222 1594 2537 4749
subst 4730 1791 1791 4745 4750
subst 4730 1791 1615 2537 4751
refl 1615
law 4753
subst 4729 1614 1615 4752 4754
subst 4717 4722 4722 4728 4755
subst 4717 4722 1615 4723 4756
subst 4717 1615 1617 4721 4757
= 175 1615
imp 4759 95
all 4760
imp 4761 95
imp 4762 278
all 4763
all 4764
s 1615
* 4766 8
s 4767
= 2703 4768
imp 4769 95
all 4770
imp 4771 95
* 0 4768
+ 4773 1787
= 20 4774
imp 4775 95
all 4776
imp 4777 95
imp 4778 95
imp 4772 4779
imp 4780 95
imp 4781 95
imp 4765 4782
imp 4783 95
imp 4784 95
imp 238 4785
imp 4786 95
imp 4787 95
all 4788
imp 4789 95
imp 4790 95
all 4791
imp 4792 95
= 0 222
refl 222
law 4795
subst 4794 222 1594 2537 4796
subst 4581 1594 222 4797 4609
* 8 1594
s 4799
+ 4800 0
= 4801 264
imp 4802 95
all 4803
imp 4804 95
+ 269 4799
= 133 4806
imp 4807 95
all 4808
imp 4809 95
imp 4810 95
imp 4805 4811
imp 4812 95
imp 257 4813
imp 574 4814
all 4815
all 4816
imp 4817 4705
imp 4818 95
imp 4819 95
imp 238 4820
imp 4821 95
imp 4822 95
all 4823
imp 4824 95
imp 4825 95
all 4826
imp 4827 95
s 1609
= 4829 0
= 0 1615
subst 4831 1615 1615 4757 4754
spec 1571 1609 2537
subst 4830 1613 1615 2537 4833
= 4829 199
= 1609 0
= 1608 4573
refl 1608
law 4838
subst 4837 57 57 4595 4839
= 1609 1570
refl 1609
law 4842
subst 4841 1603 1604 4619 4843
subst 4836 1608 1608 4840 4844
subst 4836 1608 1609 2537 4845
refl 4829
law 4847
subst 4835 1609 1609 4846 4848
subst 4830 4829 1615 4834 4849
subst 4830 1615 1615 4832 4850
= 175 4829
imp 4852 95
all 4853
imp 4854 95
imp 4855 4814
all 4856
all 4857
s 4829
* 4859 8
s 4860
= 728 4861
imp 4862 95
all 4863
imp 4864 95
* 0 4861
+ 4866 118
= 20 4867
imp 4868 95
all 4869
imp 4870 95
imp 4871 95
imp 4865 4872
imp 4873 95
imp 4874 95
imp 4858 4875
imp 4876 95
imp 4877 95
imp 238 4878
imp 4879 95
imp 4880 95
all 4881
imp 4882 95
imp 4883 95
all 4884
imp 4885 95
= 1793 0
* 1758 0
= 1793 4888
refl 1793
law 4890
subst 4889 1594 1594 4609 4891
= 1793 4613
subst 4893 1758 1758 4669 4891
subst 4887 1793 1793 4892 4894
subst 4887 1793 1787 2537 4895
subst 4887 1787 1787 4685 4896
= 175 1609
imp 4898 95
all 4899
imp 4900 95
imp 4901 4814
all 4902
all 4903
s 1758
+ 4905 0
* 4829 8
s 4907
= 4906 4908
imp 4909 95
all 4910
imp 4911 95
* 0 4908
+ 4913 1758
= 20 4914
imp 4915 95
all 4916
imp 4917 95
imp 4918 95
imp 4912 4919
imp 4920 95
imp 4921 95
imp 4904 4922
imp 4923 95
imp 4924 95
imp 238 4925
imp 4926 95
imp 4927 95
all 4928
imp 4929 95
imp 4930 95
all 4931
imp 4932 95
= 728 4908
imp 4934 95
all 4935
imp 4936 95
+ 4913 118
= 20 4938
imp 4939 95
all 4940
imp 4941 95
imp 4942 95
imp 4937 4943
imp 4944 95
imp 4945 95
imp 4904 4946
imp 4947 95
imp 4948 95
imp 238 4949
imp 4950 95
imp 4951 95
all 4952
imp 4953 95
imp 4954 95
all 4955
imp 4956 95
* 118 1594
s 4958
+ 4959 0
= 4960 4861
imp 4961 95
all 4962
imp 4963 95
+ 4866 4958
= 20 4965
imp 4966 95
all 4967
imp 4968 95
imp 4969 95
imp 4964 4970
imp 4971 95
imp 4972 95
imp 4858 4973
imp 4974 95
imp 4975 95
imp 238 4976
imp 4977 95
imp 4978 95
all 4979
imp 4980 95
imp 4981 95
all 4982
imp 4983 95
imp 4957 4984
imp 746 4814
all 4986
all 4987
imp 4988 840
imp 4989 95
imp 4990 95
imp 238 4991
imp 4992 95
imp 4993 95
all 4994
imp 4995 95
imp 4996 95
all 4997
imp 4998 95
imp 856 4814
all 5000
all 5001
= 4960 865
imp 5003 95
all 5004
imp 5005 95
+ 870 4958
= 20 5007
imp 5008 95
all 5009
imp 5010 95
imp 5011 95
imp 5006 5012
imp 5013 95
imp 5014 95
imp 5002 5015
imp 5016 95
imp 5017 95
imp 238 5018
imp 5019 95
imp 5020 95
all 5021
imp 5022 95
imp 5023 95
all 5024
imp 5025 95
imp 4999 5026
all 5027
spec 893 1594 2537
spec 5028 1609 5029
spec 4985 1758 5030
= 4906 4691
imp 5032 95
all 5033
imp 5034 95
+ 4696 1758
= 20 5036
imp 5037 95
all 5038
imp 5039 95
imp 5040 95
imp 5035 5041
imp 5042 95
imp 5043 95
imp 4817 5044
imp 5045 95
imp 5046 95
imp 238 5047
imp 5048 95
imp 5049 95
all 5050
imp 5051 95
imp 5052 95
all 5053
imp 5054 95
s 1604
= 5056 0
= 0 1609
subst 5058 1609 1609 4846 4843
spec 1571 1604 2537
subst 5057 1608 1609 2537 5060
= 5056 199
refl 5056
law 5063
subst 5062 1604 1604 4624 5064
subst 5057 5056 1609 5061 5065
subst 5057 1609 1609 5059 5066
= 175 5056
imp 5068 95
all 5069
imp 5070 95
imp 5071 4814
all 5072
all 5073
s 5056
* 5075 8
s 5076
= 728 5077
imp 5078 95
all 5079
imp 5080 95
* 0 5077
+ 5082 118
= 20 5083
imp 5084 95
all 5085
imp 5086 95
imp 5087 95
imp 5081 5088
imp 5089 95
imp 5090 95
imp 5074 5091
imp 5092 95
imp 5093 95
imp 238 5094
imp 5095 95
imp 5096 95
all 5097
imp 5098 95
imp 5099 95
all 5100
imp 5101 95
= 1795 0
= 0 1758
subst 5104 1758 1758 4669 4666
* 1670 0
= 1795 5106
refl 1795
law 5108
subst 5107 1594 1594 4609 5109
= 1795 4613
subst 5111 1670 1670 4654 5109
subst 5103 1795 1795 5110 5112
subst 5103 1795 1758 2537 5113
subst 5103 1758 1758 5105 5114
= 175 1604
imp 5116 95
all 5117
imp 5118 95
imp 5119 4814
all 5120
all 5121
s 1670
+ 5123 0
* 5056 8
s 5125
= 5124 5126
imp 5127 95
all 5128
imp 5129 95
* 0 5126
+ 5131 1670
= 20 5132
imp 5133 95
all 5134
imp 5135 95
imp 5136 95
imp 5130 5137
imp 5138 95
imp 5139 95
imp 5122 5140
imp 5141 95
imp 5142 95
imp 238 5143
imp 5144 95
imp 5145 95
all 5146
imp 5147 95
imp 5148 95
all 5149
imp 5150 95
= 728 5126
imp 5152 95
all 5153
imp 5154 95
+ 5131 118
= 20 5156
imp 5157 95
all 5158
imp 5159 95
imp 5160 95
imp 5155 5161
imp 5162 95
imp 5163 95
imp 5122 5164
imp 5165 95
imp 5166 95
imp 238 5167
imp 5168 95
imp 5169 95
all 5170
imp 5171 95
imp 5172 95
all 5173
imp 5174 95
= 4960 5077
imp 5176 95
all 5177
imp 5178 95
+ 5082 4958
= 20 5180
imp 5181 95
all 5182
imp 5183 95
imp 5184 95
imp 5179 5185
imp 5186 95
imp 5187 95
imp 5074 5188
imp 5189 95
imp 5190 95
imp 238 5191
imp 5192 95
imp 5193 95
all 5194
imp 5195 95
imp 5196 95
all 5197
imp 5198 95
imp 5175 5199
spec 5028 1604 5029
spec 5200 1670 5201
= 5124 4691
imp 5203 95
all 5204
imp 5205 95
+ 4696 1670
= 20 5207
imp 5208 95
all 5209
imp 5210 95
imp 5211 95
imp 5206 5212
imp 5213 95
imp 5214 95
imp 4817 5215
imp 5216 95
imp 5217 95
imp 238 5218
imp 5219 95
imp 5220 95
all 5221
imp 5222 95
imp 5223 95
all 5224
imp 5225 95
s 1598
= 5227 0
= 0 1604
subst 5229 1604 1604 4624 4621
spec 1571 1598 2537
subst 5228 1602 1604 2537 5231
= 5227 199
refl 5227
law 5234
subst 5233 1598 1598 4742 5235
subst 5228 5227 1604 5232 5236
subst 5228 1604 1604 5230 5237
= 175 5227
imp 5239 95
all 5240
imp 5241 95
imp 5242 4814
all 5243
all 5244
s 5227
* 5246 8
s 5247
= 728 5248
imp 5249 95
all 5250
imp 5251 95
* 0 5248
+ 5253 118
= 20 5254
imp 5255 95
all 5256
imp 5257 95
imp 5258 95
imp 5252 5259
imp 5260 95
imp 5261 95
imp 5245 5262
imp 5263 95
imp 5264 95
imp 238 5265
imp 5266 95
imp 5267 95
all 5268
imp 5269 95
imp 5270 95
all 5271
imp 5272 95
= 1797 0
= 0 1670
subst 5275 1670 1670 4654 4651
* 1626 0
= 1797 5277
refl 1797
law 5279
subst 5278 1594 1594 4609 5280
= 1797 4613
subst 5282 1626 1626 4639 5280
subst 5274 1797 1797 5281 5283
subst 5274 1797 1670 2537 5284
subst 5274 1670 1670 5276 5285
= 175 1598
imp 5287 95
all 5288
imp 5289 95
imp 5290 4814
all 5291
all 5292
s 1626
+ 5294 0
* 5227 8
s 5296
= 5295 5297
imp 5298 95
all 5299
imp 5300 95
* 0 5297
+ 5302 1626
= 20 5303
imp 5304 95
all 5305
imp 5306 95
imp 5307 95
imp 5301 5308
imp 5309 95
imp 5310 95
imp 5293 5311
imp 5312 95
imp 5313 95
imp 238 5314
imp 5315 95
imp 5316 95
all 5317
imp 5318 95
imp 5319 95
all 5320
imp 5321 95
= 728 5297
imp 5323 95
all 5324
imp 5325 95
+ 5302 118
= 20 5327
imp 5328 95
all 5329
imp 5330 95
imp 5331 95
imp 5326 5332
imp 5333 95
imp 5334 95
imp 5293 5335
imp 5336 95
imp 5337 95
imp 238 5338
imp 5339 95
imp 5340 95
all 5341
imp 5342 95
imp 5343 95
all 5344
imp 5345 95
= 4960 5248
imp 5347 95
all 5348
imp 5349 95
+ 5253 4958
= 20 5351
imp 5352 95
all 5353
imp 5354 95
imp 5355 95
imp 5350 5356
imp 5357 95
imp 5358 95
imp 5245 5359
imp 5360 95
imp 5361 95
imp 238 5362
imp 5363 95
imp 5364 95
all 5365
imp 5366 95
imp 5367 95
all 5368
imp 5369 95
imp 5346 5370
spec 5028 1598 5029
spec 5371 1626 5372
= 5295 4691
imp 5374 95
all 5375
imp 5376 95
+ 4696 1626
= 20 5378
imp 5379 95
all 5380
imp 5381 95
imp 5382 95
imp 5377 5383
imp 5384 95
imp 5385 95
imp 4817 5386
imp 5387 95
imp 5388 95
imp 238 5389
imp 5390 95
imp 5391 95
all 5392
imp 5393 95
imp 5394 95
all 5395
imp 5396 95
s 1594
= 5398 0
= 0 1598
subst 5400 1598 1598 4742 4739
spec 1571 1594 2537
subst 5399 1597 1598 2537 5402
= 5398 199
refl 5398
law 5405
subst 5404 1594 1594 4609 5406
subst 5399 5398 1598 5403 5407
subst 5399 1598 1598 5401 5408
= 175 5398
imp 5410 95
all 5411
imp 5412 95
imp 5413 4814
all 5414
all 5415
s 5398
* 5417 8
s 5418
= 728 5419
imp 5420 95
all 5421
imp 5422 95
* 0 5419
+ 5424 118
= 20 5425
imp 5426 95
all 5427
imp 5428 95
imp 5429 95
imp 5423 5430
imp 5431 95
imp 5432 95
imp 5416 5433
imp 5434 95
imp 5435 95
imp 238 5436
imp 5437 95
imp 5438 95
all 5439
imp 5440 95
imp 5441 95
all 5442
imp 5443 95
= 1771 0
= 0 1626
subst 5446 1626 1626 4639 4636
= 1771 4470
refl 1771
law 5449
subst 5448 1594 1594 4609 5450
= 1771 4613
subst 5452 1604 1604 4624 5450
subst 5445 1771 1771 5451 5453
subst 5445 1771 1626 2537 5454
subst 5445 1626 1626 5447 5455
= 175 1594
imp 5457 95
all 5458
imp 5459 95
imp 5460 4814
all 5461
all 5462
+ 5056 0
* 5398 8
s 5465
= 5464 5466
imp 5467 95
all 5468
imp 5469 95
* 0 5466
+ 5471 1604
= 20 5472
imp 5473 95
all 5474
imp 5475 95
imp 5476 95
imp 5470 5477
imp 5478 95
imp 5479 95
imp 5463 5480
imp 5481 95
imp 5482 95
imp 238 5483
imp 5484 95
imp 5485 95
all 5486
imp 5487 95
imp 5488 95
all 5489
imp 5490 95
= 728 5466
imp 5492 95
all 5493
imp 5494 95
+ 5471 118
= 20 5496
imp 5497 95
all 5498
imp 5499 95
imp 5500 95
imp 5495 5501
imp 5502 95
imp 5503 95
imp 5463 5504
imp 5505 95
imp 5506 95
imp 238 5507
imp 5508 95
imp 5509 95
all 5510
imp 5511 95
imp 5512 95
all 5513
imp 5514 95
= 4960 5419
imp 5516 95
all 5517
imp 5518 95
+ 5424 4958
= 20 5520
imp 5521 95
all 5522
imp 5523 95
imp 5524 95
imp 5519 5525
imp 5526 95
imp 5527 95
imp 5416 5528
imp 5529 95
imp 5530 95
imp 238 5531
imp 5532 95
imp 5533 95
all 5534
imp 5535 95
imp 5536 95
all 5537
imp 5538 95
imp 5515 5539
spec 5028 1594 5029
spec 5540 1604 5541
= 5464 4691
imp 5543 95
all 5544
imp 5545 95
+ 4696 1604
= 20 5547
imp 5548 95
all 5549
imp 5550 95
imp 5551 95
imp 5546 5552
imp 5553 95
imp 5554 95
imp 4817 5555
imp 5556 95
imp 5557 95
imp 238 5558
imp 5559 95
imp 5560 95
all 5561
imp 5562 95
imp 5563 95
all 5564
imp 5565 95
= 222 0
= 0 1594
subst 5568 1594 1594 4609 4606
spec 1571 57 2537
subst 5567 1592 1594 2537 5570
= 222 199
subst 5572 57 57 4595 4796
subst 5567 222 1594 5571 5573
subst 5567 1594 1594 5569 5574
= 175 222
imp 5576 95
all 5577
imp 5578 95
imp 5579 4814
all 5580
all 5581
* 1600 8
s 5583
= 728 5584
imp 5585 95
all 5586
imp 5587 95
* 0 5584
+ 5589 118
= 20 5590
imp 5591 95
all 5592
imp 5593 95
imp 5594 95
imp 5588 5595
imp 5596 95
imp 5597 95
imp 5582 5598
imp 5599 95
imp 5600 95
imp 238 5601
imp 5602 95
imp 5603 95
all 5604
imp 5605 95
imp 5606 95
all 5607
imp 5608 95
= 1777 0
= 1777 4613
subst 5611 1594 1594 4609 4611
subst 5610 1777 1777 4612 5612
subst 5610 1777 1604 2537 5613
subst 5610 1604 1604 5230 5614
= 175 57
imp 5616 95
all 5617
imp 5618 95
imp 5619 4814
all 5620
all 5621
+ 5398 0
s 1762
= 5623 5624
imp 5625 95
all 5626
imp 5627 95
* 0 5624
+ 5629 1594
= 20 5630
imp 5631 95
all 5632
imp 5633 95
imp 5634 95
imp 5628 5635
imp 5636 95
imp 5637 95
imp 5622 5638
imp 5639 95
imp 5640 95
imp 238 5641
imp 5642 95
imp 5643 95
all 5644
imp 5645 95
imp 5646 95
all 5647
imp 5648 95
= 728 5624
imp 5650 95
all 5651
imp 5652 95
+ 5629 118
= 20 5654
imp 5655 95
all 5656
imp 5657 95
imp 5658 95
imp 5653 5659
imp 5660 95
imp 5661 95
imp 5622 5662
imp 5663 95
imp 5664 95
imp 238 5665
imp 5666 95
imp 5667 95
all 5668
imp 5669 95
imp 5670 95
all 5671
imp 5672 95
= 4960 5584
imp 5674 95
all 5675
imp 5676 95
+ 5589 4958
= 20 5678
imp 5679 95
all 5680
imp 5681 95
imp 5682 95
imp 5677 5683
imp 5684 95
imp 5685 95
imp 5582 5686
imp 5687 95
imp 5688 95
imp 238 5689
imp 5690 95
imp 5691 95
all 5692
imp 5693 95
imp 5694 95
all 5695
imp 5696 95
imp 5673 5697
spec 5028 57 5029
spec 5698 1594 5699
= 5623 4691
imp 5701 95
all 5702
imp 5703 95
+ 4696 1594
= 20 5705
imp 5706 95
all 5707
imp 5708 95
imp 5709 95
imp 5704 5710
imp 5711 95
imp 5712 95
imp 4817 5713
imp 5714 95
imp 5715 95
imp 238 5716
imp 5717 95
imp 5718 95
all 5719
imp 5720 95
imp 5721 95
all 5722
imp 5723 95
= 57 0
subst 943 57 57 4595 4595
+ 1 57
spec 6 57 2537
spec 1571 1 2537
subst 5725 5727 57 5728 5729
= 57 199
subst 5731 1 1 4529 4595
subst 5725 57 57 5730 5732
subst 5725 57 57 5726 5733
= 1799 0
= 1799 61
refl 1799
law 5737
subst 5736 1594 1594 4609 5738
= 1799 4613
subst 5740 57 57 4595 5738
subst 5735 1799 1799 5739 5741
subst 5735 1799 1594 2537 5742
subst 5735 1594 1594 5569 5743
imp 242 4814
all 5745
all 5746
imp 5747 282
imp 5748 95
imp 5749 95
imp 238 5750
imp 5751 95
imp 5752 95
all 5753
imp 5754 95
imp 5755 95
all 5756
imp 5757 95
imp 5747 931
imp 5759 95
imp 5760 95
imp 238 5761
imp 5762 95
imp 5763 95
all 5764
imp 5765 95
imp 5766 95
all 5767
imp 5768 95
= 4960 5624
imp 5770 95
all 5771
imp 5772 95
+ 5629 4958
= 20 5774
imp 5775 95
all 5776
imp 5777 95
imp 5778 95
imp 5773 5779
imp 5780 95
imp 5781 95
imp 5622 5782
imp 5783 95
imp 5784 95
imp 238 5785
imp 5786 95
imp 5787 95
all 5788
imp 5789 95
imp 5790 95
all 5791
imp 5792 95
imp 5769 5793
spec 5028 1 5029
spec 5794 57 5795
spec 293 1594 2537
mp 5758 5796 5797
subst 5673 1799 1594 5744 5798
subst 5724 57 57 5734 5799
mp 5649 5700 5800
subst 5609 1777 1604 5615 5801
subst 5566 222 1594 5575 5802
mp 5491 5542 5803
subst 5444 1771 1626 5456 5804
subst 5397 5398 1598 5409 5805
mp 5322 5373 5806
subst 5273 1797 1670 5286 5807
subst 5226 5227 1604 5238 5808
mp 5151 5202 5809
subst 5102 1795 1758 5115 5810
subst 5055 5056 1609 5067 5811
mp 4933 5031 5812
subst 4886 1793 1787 4897 5813
subst 4828 4829 1615 4851 5814
subst 4793 1594 222 4798 5815
subst 4716 1615 1617 4758 5816
subst 4521 1787 1787 4686 5817
mp 2730 4497 5818
s 2225
+ 5820 0
s 2690
= 5821 5822
imp 5823 95
all 5824
imp 5825 95
s 2895
+ 5827 0
= 5828 9
imp 5829 95
all 5830
imp 5831 95
= 2896 8
imp 5833 95
all 5834
imp 5835 95
imp 5832 5836
* 222 582
spec 331 5838 2537
spec 5837 2690 5839
= 5828 8
imp 5841 95
all 5842
imp 5843 95
* 852 852
* 1458 1458
= 5846 0
* 1804 1804
= 5848 0
= 0 5822
= 5822 0
s 1861
= 5852 0
spec 1571 1861 2537
subst 5853 1863 1846 2537 5854
= 5822 199
= 2690 0
* 1675 0
= 1860 5858
refl 1860
law 5860
subst 5859 1787 1787 4684 5861
* 0 1787
= 2690 5863
refl 2690
law 5865
subst 5864 1677 1675 2537 5866
subst 5857 1860 1860 5862 5867
subst 5857 1860 1861 2537 5868
refl 5822
law 5870
subst 5856 2690 1861 5869 5871
subst 5851 5852 1846 5855 5872
subst 5850 5822 1846 5873 5871
* 1802 1804
* 1802 0
= 5875 5876
refl 5875
law 5878
subst 5877 1804 1802 2537 5879
* 0 1804
= 5848 5881
refl 5848
law 5883
subst 5882 1804 1802 2537 5884
subst 5849 5875 1848 5880 5885
subst 5849 1848 1846 2537 5886
subst 5849 1846 5822 5874 5887
* 199 199
= 5846 5889
refl 5845
law 5891
subst 5890 575 1760 2537 5892
subst 5847 5848 5822 5888 5893
* 582 582
+ 5895 0
= 5896 2225
imp 5897 95
all 5898
imp 5899 95
= 5821 5846
imp 5901 95
all 5902
imp 5903 95
imp 5904 95
imp 5900 5905
imp 5906 95
= 1865 2895
imp 5908 95
all 5909
imp 5910 95
= 5828 1870
imp 5912 95
all 5913
imp 5914 95
imp 5915 95
imp 5911 5916
imp 5917 95
imp 5918 5915
spec 1879 5838 2537
spec 5919 575 5920
mp 5907 5921 2537
subst 5844 5845 5822 5894 5922
mp 5826 5840 5923
mp 2694 5819 5924
= 1895 0
= 0 1895
+ 1895 1
spec 3 1895 2537
+ 1895 0
= 5928 5930
refl 5928
law 5932
subst 5931 1 1 4529 5933
= 1895 2
= 1894 0
= 1893 4535
= 1891 0
+ 1891 1
spec 3 1891 2537
+ 1891 0
= 5939 5941
refl 5939
law 5943
subst 5942 1 1 4529 5944
= 1891 2
= 1890 0
= 1889 4535
= 1887 0
+ 1887 1
spec 3 1887 2537
+ 1887 0
= 5950 5952
refl 5950
law 5954
subst 5953 1 1 4529 5955
= 1887 2
= 1886 0
= 1885 4535
= 1883 0
+ 1883 1
spec 3 1883 2537
+ 1883 0
= 5961 5963
refl 5961
law 5965
subst 5964 1 1 4529 5966
= 1883 2
= 1882 0
= 1881 4535
refl 1881
law 5971
subst 5970 1787 1787 4684 5972
= 1882 5863
refl 1882
law 5975
subst 5974 222 1594 2537 5976
subst 5969 1881 1881 5973 5977
subst 5969 1881 1883 2537 5978
refl 1883
law 5980
subst 5968 1882 1883 5979 5981
subst 5960 5961 5961 5967 5982
subst 5960 5961 1883 5962 5983
refl 1885
law 5985
subst 5959 1883 1883 5984 5986
* 0 1883
= 1886 5988
refl 1886
law 5990
subst 5989 222 1594 2537 5991
subst 5958 1885 1885 5987 5992
subst 5958 1885 1887 2537 5993
refl 1887
law 5995
subst 5957 1886 1887 5994 5996
subst 5949 5950 5950 5956 5997
subst 5949 5950 1887 5951 5998
refl 1889
law 6000
subst 5948 1887 1887 5999 6001
* 0 1887
= 1890 6003
refl 1890
law 6005
subst 6004 222 1594 2537 6006
subst 5947 1889 1889 6002 6007
subst 5947 1889 1891 2537 6008
refl 1891
law 6010
subst 5946 1890 1891 6009 6011
subst 5938 5939 5939 5945 6012
subst 5938 5939 1891 5940 6013
refl 1893
law 6015
subst 5937 1891 1891 6014 6016
* 0 1891
= 1894 6018
refl 1894
law 6020
subst 6019 222 1594 2537 6021
subst 5936 1893 1893 6017 6022
subst 5936 1893 1895 2537 6023
refl 1895
law 6025
subst 5935 1894 1895 6024 6026
subst 5926 5928 5928 5934 6027
subst 5926 5928 1895 5929 6028
subst 5927 1895 1895 6029 6026
subst 5926 1895 1895 6030 6029
= 2661 4691
imp 6032 95
all 6033
imp 6034 95
+ 4696 1895
= 20 6036
imp 6037 95
all 6038
imp 6039 95
imp 6040 95
imp 6035 6041
imp 6042 95
imp 6043 95
imp 4689 6044
imp 6045 95
imp 6046 95
imp 238 6047
imp 6048 95
imp 6049 95
all 6050
imp 6051 95
imp 6052 95
all 6053
imp 6054 95
= 1637 0
= 0 1639
refl 1639
law 6058
subst 6057 1639 1637 2537 6059
+ 1637 1
spec 3 1637 2537
+ 1637 0
= 6061 6063
refl 6061
law 6065
subst 6064 1 1 4529 6066
= 1637 2
= 1636 0
= 1899 4535
refl 1899
law 6071
subst 6070 1609 1609 4846 6072
* 0 1609
= 1636 6074
refl 1636
law 6076
subst 6075 222 1594 2537 6077
subst 6069 1899 1899 6073 6078
subst 6069 1899 1637 2537 6079
refl 1637
law 6081
subst 6068 1636 1637 6080 6082
subst 6056 6061 6061 6067 6083
subst 6056 6061 1637 6062 6084
subst 6056 1637 1639 6060 6085
= 175 1637
imp 6087 95
all 6088
imp 6089 95
imp 6090 278
all 6091
all 6092
s 1637
* 6094 8
s 6095
= 2661 6096
imp 6097 95
all 6098
imp 6099 95
* 0 6096
+ 6101 1895
= 20 6102
imp 6103 95
all 6104
imp 6105 95
imp 6106 95
imp 6100 6107
imp 6108 95
imp 6109 95
imp 6093 6110
imp 6111 95
imp 6112 95
imp 238 6113
imp 6114 95
imp 6115 95
all 6116
imp 6117 95
imp 6118 95
all 6119
imp 6120 95
imp 4817 6044
imp 6122 95
imp 6123 95
imp 238 6124
imp 6125 95
imp 6126 95
all 6127
imp 6128 95
imp 6129 95
all 6130
imp 6131 95
s 1631
= 6133 0
= 0 1637
subst 6135 1637 1637 6085 6082
spec 1571 1631 2537
subst 6134 1635 1637 2537 6137
= 6133 199
= 1631 0
= 1630 4562
refl 1630
law 6142
subst 6141 57 57 4595 6143
= 1631 1570
refl 1631
law 6146
subst 6145 1625 1626 4634 6147
subst 6140 1630 1630 6144 6148
subst 6140 1630 1631 2537 6149
refl 6133
law 6151
subst 6139 1631 1631 6150 6152
subst 6134 6133 1637 6138 6153
subst 6134 1637 1637 6136 6154
= 175 6133
imp 6156 95
all 6157
imp 6158 95
imp 6159 4814
all 6160
all 6161
s 6133
* 6163 8
s 6164
= 728 6165
imp 6166 95
all 6167
imp 6168 95
* 0 6165
+ 6170 118
= 20 6171
imp 6172 95
all 6173
imp 6174 95
imp 6175 95
imp 6169 6176
imp 6177 95
imp 6178 95
imp 6162 6179
imp 6180 95
imp 6181 95
imp 238 6182
imp 6183 95
imp 6184 95
all 6185
imp 6186 95
imp 6187 95
all 6188
imp 6189 95
= 1901 0
* 1891 0
= 1901 6192
refl 1901
law 6194
subst 6193 1594 1594 4609 6195
= 1901 4613
subst 6197 1891 1891 6014 6195
subst 6191 1901 1901 6196 6198
subst 6191 1901 1895 2537 6199
subst 6191 1895 1895 6030 6200
= 175 1631
imp 6202 95
all 6203
imp 6204 95
imp 6205 4814
all 6206
all 6207
s 1891
+ 6209 0
* 6133 8
s 6211
= 6210 6212
imp 6213 95
all 6214
imp 6215 95
* 0 6212
+ 6217 1891
= 20 6218
imp 6219 95
all 6220
imp 6221 95
imp 6222 95
imp 6216 6223
imp 6224 95
imp 6225 95
imp 6208 6226
imp 6227 95
imp 6228 95
imp 238 6229
imp 6230 95
imp 6231 95
all 6232
imp 6233 95
imp 6234 95
all 6235
imp 6236 95
= 728 6212
imp 6238 95
all 6239
imp 6240 95
+ 6217 118
= 20 6242
imp 6243 95
all 6244
imp 6245 95
imp 6246 95
imp 6241 6247
imp 6248 95
imp 6249 95
imp 6208 6250
imp 6251 95
imp 6252 95
imp 238 6253
imp 6254 95
imp 6255 95
all 6256
imp 6257 95
imp 6258 95
all 6259
imp 6260 95
= 4960 6165
imp 6262 95
all 6263
imp 6264 95
+ 6170 4958
= 20 6266
imp 6267 95
all 6268
imp 6269 95
imp 6270 95
imp 6265 6271
imp 6272 95
imp 6273 95
imp 6162 6274
imp 6275 95
imp 6276 95
imp 238 6277
imp 6278 95
imp 6279 95
all 6280
imp 6281 95
imp 6282 95
all 6283
imp 6284 95
imp 6261 6285
spec 5028 1631 5029
spec 6286 1891 6287
= 6210 4691
imp 6289 95
all 6290
imp 6291 95
+ 4696 1891
= 20 6293
imp 6294 95
all 6295
imp 6296 95
imp 6297 95
imp 6292 6298
imp 6299 95
imp 6300 95
imp 4817 6301
imp 6302 95
imp 6303 95
imp 238 6304
imp 6305 95
imp 6306 95
all 6307
imp 6308 95
imp 6309 95
all 6310
imp 6311 95
= 5294 0
= 0 1631
subst 6314 1631 1631 6150 6147
spec 1571 1626 2537
subst 6313 1630 1631 2537 6316
= 5294 199
refl 5294
law 6319
subst 6318 1626 1626 4639 6320
subst 6313 5294 1631 6317 6321
subst 6313 1631 1631 6315 6322
= 175 5294
imp 6324 95
all 6325
imp 6326 95
imp 6327 4814
all 6328
all 6329
s 5294
* 6331 8
s 6332
= 728 6333
imp 6334 95
all 6335
imp 6336 95
* 0 6333
+ 6338 118
= 20 6339
imp 6340 95
all 6341
imp 6342 95
imp 6343 95
imp 6337 6344
imp 6345 95
imp 6346 95
imp 6330 6347
imp 6348 95
imp 6349 95
imp 238 6350
imp 6351 95
imp 6352 95
all 6353
imp 6354 95
imp 6355 95
all 6356
imp 6357 95
= 1903 0
= 0 1891
subst 6360 1891 1891 6014 6011
* 1887 0
= 1903 6362
refl 1903
law 6364
subst 6363 1594 1594 4609 6365
= 1903 4613
subst 6367 1887 1887 5999 6365
subst 6359 1903 1903 6366 6368
subst 6359 1903 1891 2537 6369
subst 6359 1891 1891 6361 6370
= 175 1626
imp 6372 95
all 6373
imp 6374 95
imp 6375 4814
all 6376
all 6377
s 1887
+ 6379 0
* 5294 8
s 6381
= 6380 6382
imp 6383 95
all 6384
imp 6385 95
* 0 6382
+ 6387 1887
= 20 6388
imp 6389 95
all 6390
imp 6391 95
imp 6392 95
imp 6386 6393
imp 6394 95
imp 6395 95
imp 6378 6396
imp 6397 95
imp 6398 95
imp 238 6399
imp 6400 95
imp 6401 95
all 6402
imp 6403 95
imp 6404 95
all 6405
imp 6406 95
= 728 6382
imp 6408 95
all 6409
imp 6410 95
+ 6387 118
= 20 6412
imp 6413 95
all 6414
imp 6415 95
imp 6416 95
imp 6411 6417
imp 6418 95
imp 6419 95
imp 6378 6420
imp 6421 95
imp 6422 95
imp 238 6423
imp 6424 95
imp 6425 95
all 6426
imp 6427 95
imp 6428 95
all 6429
imp 6430 95
= 4960 6333
imp 6432 95
all 6433
imp 6434 95
+ 6338 4958
= 20 6436
imp 6437 95
all 6438
imp 6439 95
imp 6440 95
imp 6435 6441
imp 6442 95
imp 6443 95
imp 6330 6444
imp 6445 95
imp 6446 95
imp 238 6447
imp 6448 95
imp 6449 95
all 6450
imp 6451 95
imp 6452 95
all 6453
imp 6454 95
imp 6431 6455
spec 5028 1626 5029
spec 6456 1887 6457
= 6380 4691
imp 6459 95
all 6460
imp 6461 95
+ 4696 1887
= 20 6463
imp 6464 95
all 6465
imp 6466 95
imp 6467 95
imp 6462 6468
imp 6469 95
imp 6470 95
imp 4817 6471
imp 6472 95
imp 6473 95
imp 238 6474
imp 6475 95
imp 6476 95
all 6477
imp 6478 95
imp 6479 95
all 6480
imp 6481 95
s 1620
= 6483 0
spec 1571 1620 2537
subst 6484 1624 1626 2537 6485
= 6483 199
= 1620 0
= 1619 4724
refl 1619
law 6490
subst 6489 57 57 4595 6491
= 1620 1570
refl 1620
law 6494
subst 6493 1614 1615 4752 6495
subst 6488 1619 1619 6492 6496
subst 6488 1619 1620 2537 6497
refl 6483
law 6499
subst 6487 1620 1620 6498 6500
subst 6484 6483 1626 6486 6501
subst 6484 1626 1626 5447 6502
= 175 6483
imp 6504 95
all 6505
imp 6506 95
imp 6507 4814
all 6508
all 6509
s 6483
* 6511 8
s 6512
= 728 6513
imp 6514 95
all 6515
imp 6516 95
* 0 6513
+ 6518 118
= 20 6519
imp 6520 95
all 6521
imp 6522 95
imp 6523 95
imp 6517 6524
imp 6525 95
imp 6526 95
imp 6510 6527
imp 6528 95
imp 6529 95
imp 238 6530
imp 6531 95
imp 6532 95
all 6533
imp 6534 95
imp 6535 95
all 6536
imp 6537 95
= 1905 0
= 0 1887
subst 6540 1887 1887 5999 5996
* 1883 0
= 1905 6542
refl 1905
law 6544
subst 6543 1594 1594 4609 6545
= 1905 4613
subst 6547 1883 1883 5984 6545
subst 6539 1905 1905 6546 6548
subst 6539 1905 1887 2537 6549
subst 6539 1887 1887 6541 6550
= 175 1620
imp 6552 95
all 6553
imp 6554 95
imp 6555 4814
all 6556
all 6557
s 1883
+ 6559 0
* 6483 8
s 6561
= 6560 6562
imp 6563 95
all 6564
imp 6565 95
* 0 6562
+ 6567 1883
= 20 6568
imp 6569 95
all 6570
imp 6571 95
imp 6572 95
imp 6566 6573
imp 6574 95
imp 6575 95
imp 6558 6576
imp 6577 95
imp 6578 95
imp 238 6579
imp 6580 95
imp 6581 95
all 6582
imp 6583 95
imp 6584 95
all 6585
imp 6586 95
= 728 6562
imp 6588 95
all 6589
imp 6590 95
+ 6567 118
= 20 6592
imp 6593 95
all 6594
imp 6595 95
imp 6596 95
imp 6591 6597
imp 6598 95
imp 6599 95
imp 6558 6600
imp 6601 95
imp 6602 95
imp 238 6603
imp 6604 95
imp 6605 95
all 6606
imp 6607 95
imp 6608 95
all 6609
imp 6610 95
= 4960 6513
imp 6612 95
all 6613
imp 6614 95
+ 6518 4958
= 20 6616
imp 6617 95
all 6618
imp 6619 95
imp 6620 95
imp 6615 6621
imp 6622 95
imp 6623 95
imp 6510 6624
imp 6625 95
imp 6626 95
imp 238 6627
imp 6628 95
imp 6629 95
all 6630
imp 6631 95
imp 6632 95
all 6633
imp 6634 95
imp 6611 6635
spec 5028 1620 5029
spec 6636 1883 6637
= 6560 4691
imp 6639 95
all 6640
imp 6641 95
+ 4696 1883
= 20 6643
imp 6644 95
all 6645
imp 6646 95
imp 6647 95
imp 6642 6648
imp 6649 95
imp 6650 95
imp 4817 6651
imp 6652 95
imp 6653 95
imp 238 6654
imp 6655 95
imp 6656 95
all 6657
imp 6658 95
imp 6659 95
all 6660
imp 6661 95
= 4766 0
= 0 1620
subst 6664 1620 1620 6498 6495
spec 1571 1615 2537
subst 6663 1619 1620 2537 6666
= 4766 199
refl 4766
law 6669
subst 6668 1615 1615 4757 6670
subst 6663 4766 1620 6667 6671
subst 6663 1620 1620 6665 6672
= 175 4766
imp 6674 95
all 6675
imp 6676 95
imp 6677 4814
all 6678
all 6679
s 4766
* 6681 8
s 6682
= 728 6683
imp 6684 95
all 6685
imp 6686 95
* 0 6683
+ 6688 118
= 20 6689
imp 6690 95
all 6691
imp 6692 95
imp 6693 95
imp 6687 6694
imp 6695 95
imp 6696 95
imp 6680 6697
imp 6698 95
imp 6699 95
imp 238 6700
imp 6701 95
imp 6702 95
all 6703
imp 6704 95
imp 6705 95
all 6706
imp 6707 95
= 1907 0
= 0 1883
subst 6710 1883 1883 5984 5981
* 1787 0
= 1907 6712
refl 1907
law 6714
subst 6713 1594 1594 4609 6715
= 1907 4613
subst 6717 1787 1787 4684 6715
subst 6709 1907 1907 6716 6718
subst 6709 1907 1883 2537 6719
subst 6709 1883 1883 6711 6720
imp 4762 4814
all 6722
all 6723
imp 6724 4782
imp 6725 95
imp 6726 95
imp 238 6727
imp 6728 95
imp 6729 95
all 6730
imp 6731 95
imp 6732 95
all 6733
imp 6734 95
= 728 4768
imp 6736 95
all 6737
imp 6738 95
+ 4773 118
= 20 6740
imp 6741 95
all 6742
imp 6743 95
imp 6744 95
imp 6739 6745
imp 6746 95
imp 6747 95
imp 6724 6748
imp 6749 95
imp 6750 95
imp 238 6751
imp 6752 95
imp 6753 95
all 6754
imp 6755 95
imp 6756 95
all 6757
imp 6758 95
= 4960 6683
imp 6760 95
all 6761
imp 6762 95
+ 6688 4958
= 20 6764
imp 6765 95
all 6766
imp 6767 95
imp 6768 95
imp 6763 6769
imp 6770 95
imp 6771 95
imp 6680 6772
imp 6773 95
imp 6774 95
imp 238 6775
imp 6776 95
imp 6777 95
all 6778
imp 6779 95
imp 6780 95
all 6781
imp 6782 95
imp 6759 6783
spec 5028 1615 5029
spec 6784 1787 6785
mp 6735 6786 5815
subst 6708 1907 1883 6721 6787
subst 6662 4766 1620 6673 6788
mp 6587 6638 6789
subst 6538 1905 1887 6551 6790
subst 6482 6483 1626 6503 6791
mp 6407 6458 6792
subst 6358 1903 1891 6371 6793
subst 6312 5294 1631 6323 6794
mp 6237 6288 6795
subst 6190 1901 1895 6201 6796
subst 6132 6133 1637 6155 6797
subst 6121 1594 222 4798 6798
subst 6055 1637 1639 6086 6799
subst 2924 1895 1895 6031 6800
mp 2688 5925 6801
= 2689 1985
imp 6803 95
all 6804
imp 6805 95
= 295 222
imp 6807 95
all 6808
imp 6809 95
= 2896 1762
imp 6811 95
all 6812
imp 6813 95
imp 6814 2929
imp 6810 6815
= 1576 1762
imp 6817 95
all 6818
imp 6819 95
imp 6820 114
imp 6810 6821
all 6822
spec 1938 222 2537
spec 6823 582 6824
spec 6816 1895 6825
spec 299 57 2537
mp 6810 6826 6827
+ 2690 0
= 6829 1985
imp 6830 95
all 6831
imp 6832 95
= 6829 8
imp 6834 95
all 6835
imp 6836 95
imp 6837 5836
imp 2900 6838
= 3111 20
imp 6840 95
all 6841
imp 6842 95
= 3111 8
imp 6844 95
all 6845
imp 6846 95
imp 114 6847
imp 6843 6848
all 6849
spec 131 5838 2537
spec 6850 2690 6851
spec 6839 1985 6852
mp 2694 6853 5924
+ 2690 1966
= 6855 1985
spec 6831 1966 2537
= 6855 0
= 0 1985
= 1985 0
= 1988 4535
refl 1988
law 6862
subst 6861 1895 1895 6029 6863
* 0 1895
= 1985 6865
refl 1985
law 6867
subst 6866 222 1594 2537 6868
subst 6860 1988 1988 6864 6869
subst 6860 1988 1986 2537 6870
subst 6859 1985 1986 6871 6868
+ 1861 0
= 1984 6873
= 1966 0
+ 1966 1
spec 3 1966 2537
+ 1966 0
= 6876 6878
refl 6876
law 6880
subst 6879 1 1 4529 6881
= 1966 2
= 1965 0
= 1964 4535
= 1962 0
+ 1962 1
spec 3 1962 2537
+ 1962 0
= 6887 6889
refl 6887
law 6891
subst 6890 1 1 4529 6892
= 1962 2
= 1961 0
= 1960 4535
= 1958 0
+ 1958 1
spec 3 1958 2537
+ 1958 0
= 6898 6900
refl 6898
law 6902
subst 6901 1 1 4529 6903
= 1958 2
= 1957 0
= 1956 4535
= 1954 0
+ 1954 1
spec 3 1954 2537
+ 1954 0
= 6909 6911
refl 6909
law 6913
subst 6912 1 1 4529 6914
= 1954 2
= 1953 0
= 1952 4535
= 1950 0
+ 1950 1
spec 3 1950 2537
+ 1950 0
= 6920 6922
refl 6920
law 6924
subst 6923 1 1 4529 6925
= 1950 2
= 1949 0
= 1948 4535
= 1747 0
+ 1747 1
spec 3 1747 2537
+ 1747 0
= 6931 6933
refl 6931
law 6935
subst 6934 1 1 4529 6936
= 1747 2
= 1746 0
= 1946 4535
= 1664 0
+ 1659 0
= 1663 6942
refl 1663
law 6944
subst 6943 57 57 4595 6945
= 1664 1570
= 1658 0
= 1942 4535
refl 1942
law 6950
subst 6949 1620 1620 6498 6951
* 0 1620
= 1658 6953
refl 1658
law 6955
subst 6954 222 1594 2537 6956
subst 6948 1942 1942 6952 6957
subst 6948 1942 1659 2537 6958
refl 1664
law 6960
subst 6947 1658 1659 6959 6961
subst 6941 1663 1663 6946 6962
subst 6941 1663 1664 2537 6963
refl 1946
law 6965
subst 6940 1664 1664 6964 6966
* 0 1664
= 1746 6968
refl 1746
law 6970
subst 6969 222 1594 2537 6971
subst 6939 1946 1946 6967 6972
subst 6939 1946 1747 2537 6973
refl 1747
law 6975
subst 6938 1746 1747 6974 6976
subst 6930 6931 6931 6937 6977
subst 6930 6931 1747 6932 6978
refl 1948
law 6980
subst 6929 1747 1747 6979 6981
* 0 1747
= 1949 6983
refl 1949
law 6985
subst 6984 222 1594 2537 6986
subst 6928 1948 1948 6982 6987
subst 6928 1948 1950 2537 6988
refl 1950
law 6990
subst 6927 1949 1950 6989 6991
subst 6919 6920 6920 6926 6992
subst 6919 6920 1950 6921 6993
refl 1952
law 6995
subst 6918 1950 1950 6994 6996
* 0 1950
= 1953 6998
refl 1953
law 7000
subst 6999 222 1594 2537 7001
subst 6917 1952 1952 6997 7002
subst 6917 1952 1954 2537 7003
refl 1954
law 7005
subst 6916 1953 1954 7004 7006
subst 6908 6909 6909 6915 7007
subst 6908 6909 1954 6910 7008
refl 1956
law 7010
subst 6907 1954 1954 7009 7011
* 0 1954
= 1957 7013
refl 1957
law 7015
subst 7014 222 1594 2537 7016
subst 6906 1956 1956 7012 7017
subst 6906 1956 1958 2537 7018
refl 1958
law 7020
subst 6905 1957 1958 7019 7021
subst 6897 6898 6898 6904 7022
subst 6897 6898 1958 6899 7023
refl 1960
law 7025
subst 6896 1958 1958 7024 7026
* 0 1958
= 1961 7028
refl 1961
law 7030
subst 7029 222 1594 2537 7031
subst 6895 1960 1960 7027 7032
subst 6895 1960 1962 2537 7033
refl 1962
law 7035
subst 6894 1961 1962 7034 7036
subst 6886 6887 6887 6893 7037
subst 6886 6887 1962 6888 7038
refl 1964
law 7040
subst 6885 1962 1962 7039 7041
* 0 1962
= 1965 7043
refl 1965
law 7045
subst 7044 222 1594 2537 7046
subst 6884 1964 1964 7042 7047
subst 6884 1964 1966 2537 7048
refl 1966
law 7050
subst 6883 1965 1966 7049 7051
subst 6875 6876 6876 6882 7052
subst 6875 6876 1966 6877 7053
refl 1984
law 7055
subst 6874 1966 1966 7054 7056
+ 0 1966
= 6855 7058
refl 6855
law 7060
subst 7059 2690 1861 5869 7061
subst 6858 1984 1984 7057 7062
subst 6858 1984 1986 2537 7063
subst 6858 1986 1985 6872 7064
mp 6856 6857 7065
intro 7066
mp 6833 6854 7067
mp 6806 6828 7068
mp 2652 6802 7069
* 2637 258
+ 7071 0
= 7072 133
imp 7073 95
all 7074
imp 7075 95
* 1617 753
+ 2595 7077
+ 1639 7078
* 1600 7079
+ 7080 0
= 7081 2895
imp 7082 95
all 7083
imp 7084 95
imp 1307 2252
all 7086
all 7087
imp 7088 1344
imp 7089 95
imp 7090 95
imp 238 7091
imp 7092 95
imp 7093 95
all 7094
imp 7095 95
imp 7096 95
all 7097
imp 7098 95
imp 1412 2252
all 7100
all 7101
imp 7102 2790
imp 7103 95
imp 7104 95
imp 238 7105
imp 7106 95
imp 7107 95
all 7108
imp 7109 95
imp 7110 95
all 7111
imp 7112 95
= 575 1
imp 2212 7114
* 1600 582
+ 7116 0
= 7117 2895
imp 7118 95
imp 2222 7119
imp 7120 95
imp 7121 95
all 7122
imp 7123 95
imp 2218 7124
imp 7125 95
imp 7115 7126
imp 7127 95
= 582 1
imp 2212 7129
* 1600 753
+ 7131 0
= 7132 3110
imp 7133 95
imp 2222 7134
imp 7135 95
imp 7136 95
all 7137
imp 7138 95
imp 2218 7139
imp 7140 95
imp 7130 7141
imp 7142 95
imp 2286 2834
imp 7144 95
imp 7145 95
imp 238 7146
imp 7147 95
imp 7148 95
all 7149
imp 7150 95
imp 7151 95
all 7152
imp 7153 95
imp 3185 2252
all 7155
all 7156
= 2777 3209
imp 7158 95
all 7159
imp 7160 95
+ 3214 582
= 20 7162
imp 7163 95
all 7164
imp 7165 95
imp 7166 95
imp 7161 7167
imp 7168 95
imp 7169 95
imp 7157 7170
imp 7171 95
imp 7172 95
imp 238 7173
imp 7174 95
imp 7175 95
all 7176
imp 7177 95
imp 7178 95
all 7179
imp 7180 95
* 1617 786
+ 2595 7182
+ 1639 7183
* 1600 7184
+ 7185 0
= 7186 3110
imp 7187 95
all 7188
imp 7189 95
* 2971 575
+ 7191 0
= 7192 258
imp 7193 95
all 7194
imp 7195 95
imp 7190 7196
imp 2976 7197
imp 2970 7198
imp 7181 7199
imp 7154 7200
imp 7143 7201
= 753 1
imp 2212 7203
* 1600 786
+ 7205 0
= 7206 3265
imp 7207 95
imp 2222 7208
imp 7209 95
imp 7210 95
all 7211
imp 7212 95
imp 2218 7213
imp 7214 95
imp 7204 7215
imp 7216 95
imp 7088 3025
imp 7218 95
imp 7219 95
imp 238 7220
imp 7221 95
imp 7222 95
all 7223
imp 7224 95
imp 7225 95
all 7226
imp 7227 95
imp 3340 2252
all 7229
all 7230
= 2821 3363
imp 7232 95
all 7233
imp 7234 95
+ 3368 753
= 20 7236
imp 7237 95
all 7238
imp 7239 95
imp 7240 95
imp 7235 7241
imp 7242 95
imp 7243 95
imp 7231 7244
imp 7245 95
imp 7246 95
imp 238 7247
imp 7248 95
imp 7249 95
all 7250
imp 7251 95
imp 7252 95
all 7253
imp 7254 95
= 2335 3265
imp 7256 95
all 7257
imp 7258 95
* 3160 582
+ 7260 0
= 7261 575
imp 7262 95
all 7263
imp 7264 95
imp 7259 7265
imp 3165 7266
imp 2328 7267
imp 7255 7268
imp 7228 7269
imp 7217 7270
all 7271
* 1617 582
+ 2595 7273
+ 1639 7274
= 786 1
imp 2212 7276
* 1600 1356
+ 7278 0
= 7279 2757
imp 7280 95
imp 2222 7281
imp 7282 95
imp 7283 95
all 7284
imp 7285 95
imp 2218 7286
imp 7287 95
imp 7277 7288
imp 7289 95
imp 7157 3223
imp 7291 95
imp 7292 95
imp 238 7293
imp 7294 95
imp 7295 95
all 7296
imp 7297 95
imp 7298 95
all 7299
imp 7300 95
imp 1247 2252
all 7302
all 7303
= 1380 1275
imp 7305 95
all 7306
imp 7307 95
+ 1280 258
= 20 7309
imp 7310 95
all 7311
imp 7312 95
imp 7313 95
imp 7308 7314
imp 7315 95
imp 7316 95
imp 7304 7317
imp 7318 95
imp 7319 95
imp 238 7320
imp 7321 95
imp 7322 95
all 7323
imp 7324 95
imp 7325 95
all 7326
imp 7327 95
= 2335 2757
imp 7329 95
all 7330
imp 7331 95
* 3314 753
+ 7333 0
= 7334 118
imp 7335 95
all 7336
imp 7337 95
imp 7332 7338
imp 3319 7339
imp 2328 7340
imp 7328 7341
imp 7301 7342
imp 7290 7343
all 7344
all 7345
= 1356 1
imp 2212 7347
* 1600 1301
+ 7349 0
= 7350 1444
imp 7351 95
imp 2222 7352
imp 7353 95
imp 7354 95
all 7355
imp 7356 95
imp 2218 7357
imp 7358 95
imp 7348 7359
imp 7360 95
= 1327 3363
imp 7362 95
all 7363
imp 7364 95
+ 3368 575
= 20 7366
imp 7367 95
all 7368
imp 7369 95
imp 7370 95
imp 7365 7371
imp 7372 95
imp 7373 95
imp 7231 7374
imp 7375 95
imp 7376 95
imp 238 7377
imp 7378 95
imp 7379 95
all 7380
imp 7381 95
imp 7382 95
all 7383
imp 7384 95
imp 3559 2252
all 7386
all 7387
= 1380 3583
imp 7389 95
all 7390
imp 7391 95
+ 3588 258
= 20 7393
imp 7394 95
all 7395
imp 7396 95
imp 7397 95
imp 7392 7398
imp 7399 95
imp 7400 95
imp 7388 7401
imp 7402 95
imp 7403 95
imp 238 7404
imp 7405 95
imp 7406 95
all 7407
imp 7408 95
imp 7409 95
all 7410
imp 7411 95
= 2335 1444
imp 7413 95
all 7414
imp 7415 95
* 3438 133
+ 7417 0
= 7418 118
imp 7419 95
all 7420
imp 7421 95
imp 7416 7422
imp 3443 7423
imp 2328 7424
imp 7412 7425
imp 7385 7426
imp 7361 7427
all 7428
all 7429
all 7430
= 2224 2992
imp 7432 95
imp 2222 7433
imp 7434 95
imp 7435 95
all 7436
imp 7437 95
imp 2218 7438
imp 7439 95
imp 2214 7440
imp 7441 95
imp 3691 2252
all 7443
all 7444
= 1380 3716
imp 7446 95
all 7447
imp 7448 95
+ 3721 258
= 20 7450
imp 7451 95
all 7452
imp 7453 95
imp 7454 95
imp 7449 7455
imp 7456 95
imp 7457 95
imp 7445 7458
imp 7459 95
imp 7460 95
imp 238 7461
imp 7462 95
imp 7463 95
all 7464
imp 7465 95
imp 7466 95
all 7467
imp 7468 95
= 2335 2992
imp 7470 95
all 7471
imp 7472 95
* 3531 133
+ 7474 0
= 7475 118
imp 7476 95
all 7477
imp 7478 95
imp 7473 7479
imp 3536 7480
imp 2328 7481
imp 7469 7482
imp 2279 7483
imp 7442 7484
all 7485
all 7486
all 7487
all 7488
= 2224 3186
imp 7490 95
imp 2222 7491
imp 7492 95
imp 7493 95
all 7494
imp 7495 95
imp 2218 7496
imp 7497 95
imp 2214 7498
imp 7499 95
imp 3824 2252
all 7501
all 7502
= 1380 3849
imp 7504 95
all 7505
imp 7506 95
+ 3854 258
= 20 7508
imp 7509 95
all 7510
imp 7511 95
imp 7512 95
imp 7507 7513
imp 7514 95
imp 7515 95
imp 7503 7516
imp 7517 95
imp 7518 95
imp 238 7519
imp 7520 95
imp 7521 95
all 7522
imp 7523 95
imp 7524 95
all 7525
imp 7526 95
* 1504 575
+ 7528 0
= 7529 8
imp 7530 95
all 7531
imp 7532 95
= 2335 3186
imp 7534 95
all 7535
imp 7536 95
* 7528 133
+ 7538 0
= 7539 118
imp 7540 95
all 7541
imp 7542 95
imp 7537 7543
imp 7533 7544
imp 2328 7545
imp 7527 7546
imp 2279 7547
imp 7500 7548
all 7549
all 7550
all 7551
all 7552
all 7553
= 2224 3341
imp 7555 95
imp 2222 7556
imp 7557 95
imp 7558 95
all 7559
imp 7560 95
imp 2218 7561
imp 7562 95
imp 2214 7563
imp 7564 95
imp 3959 2252
all 7566
all 7567
= 1380 3984
imp 7569 95
all 7570
imp 7571 95
+ 3989 258
= 20 7573
imp 7574 95
all 7575
imp 7576 95
imp 7577 95
imp 7572 7578
imp 7579 95
imp 7580 95
imp 7568 7581
imp 7582 95
imp 7583 95
imp 238 7584
imp 7585 95
imp 7586 95
all 7587
imp 7588 95
imp 7589 95
all 7590
imp 7591 95
* 1243 575
+ 7593 0
= 7594 8
imp 7595 95
all 7596
imp 7597 95
= 2335 3341
imp 7599 95
all 7600
imp 7601 95
* 7593 133
+ 7603 0
= 7604 118
imp 7605 95
all 7606
imp 7607 95
imp 7602 7608
imp 7598 7609
imp 2328 7610
imp 7592 7611
imp 2279 7612
imp 7565 7613
all 7614
all 7615
all 7616
all 7617
all 7618
all 7619
spec 2358 753 2537
spec 7620 582 7621
spec 7554 258 7622
spec 7489 575 7623
spec 7431 133 7624
spec 7346 118 7625
spec 7272 7275 7626
spec 7202 0 7627
mp 7128 7628 2537
mp 7113 7629 2537
mp 7099 7630 2537
mp 2636 7631 2537
mp 2642 7632 2537
* 1617 8
+ 2595 7634
+ 1639 7635
* 1600 7636
+ 7637 0
= 7638 3110
imp 7639 95
all 7640
imp 7641 95
= 0 753
refl 582
law 7644
subst 7643 582 1760 2537 7645
+ 1894 0
= 7647 2895
imp 7648 95
all 7649
imp 7650 95
* 1617 1760
+ 2595 7652
+ 1639 7653
* 1600 7654
+ 7655 0
= 7656 1894
imp 7657 95
all 7658
imp 7659 95
= 7647 8
imp 7661 95
all 7662
imp 7663 95
= 7656 8
imp 7665 95
all 7666
imp 7667 95
imp 7664 7668
imp 7660 7669
= 7656 20
imp 7671 95
all 7672
imp 7673 95
imp 114 7668
imp 7674 7675
all 7676
spec 131 7655 2537
spec 7677 1894 7678
spec 7670 2225 7679
+ 7655 1637
= 7681 1894
spec 7658 1637 2537
= 7681 0
= 0 1894
subst 7685 1894 1895 6024 6021
+ 2449 0
= 2466 7687
refl 2466
law 7689
subst 7688 1637 1637 6085 7690
+ 0 1637
= 7681 7692
= 7655 0
* 1598 7654
* 1598 0
= 7695 7696
= 7654 0
+ 1637 7653
= 7699 6063
= 7653 0
+ 1832 7652
+ 1832 0
= 7702 7703
= 7652 0
* 1615 1760
* 1615 0
= 7706 7707
refl 7706
law 7709
subst 7708 1760 1758 2537 7710
* 0 1760
= 7652 7712
refl 7652
law 7714
subst 7713 1617 1615 2537 7715
subst 7705 7706 2372 7711 7716
subst 7705 2372 2374 2537 7717
refl 7702
law 7719
subst 7704 7652 2374 7718 7720
+ 0 7652
= 7653 7722
= 2595 0
* 1675 1628
= 7725 5858
refl 7725
law 7727
subst 7726 1628 1626 2537 7728
= 2595 4475
refl 2595
law 7731
subst 7730 1677 1675 2537 7732
subst 7724 7725 1854 7729 7733
subst 7724 1854 1832 2537 7734
refl 7653
law 7736
subst 7723 2595 1832 7735 7737
subst 7701 7702 2394 7721 7738
subst 7701 2394 2396 2537 7739
refl 7699
law 7741
subst 7700 7653 2396 7740 7742
+ 0 7653
= 7654 7744
refl 7654
law 7746
subst 7745 1639 1637 2537 7747
subst 7698 7699 2410 7743 7748
subst 7698 2410 2412 2537 7749
refl 7695
law 7751
subst 7697 7654 2412 7750 7752
* 0 7654
= 7655 7754
refl 7655
law 7756
subst 7755 1600 1598 2537 7757
subst 7694 7695 2447 7753 7758
subst 7694 2447 2449 2537 7759
refl 7681
law 7761
subst 7693 7655 2449 7760 7762
subst 7684 2466 2466 7691 7763
subst 7684 2466 1895 2537 7764
subst 7684 1895 1894 7686 7765
mp 7682 7683 7766
intro 7767
mp 7660 7680 7768
= 5941 786
imp 7770 95
all 7771
imp 7772 95
= 223 222
imp 7774 95
all 7775
imp 7776 95
= 5941 8
imp 7778 95
all 7779
imp 7780 95
= 7647 1762
imp 7782 95
all 7783
imp 7784 95
imp 7781 7785
imp 7777 7786
imp 114 6820
imp 7777 7788
all 7789
= 223 118
imp 7791 95
all 7792
imp 7793 95
= 1576 154
imp 7795 95
all 7796
imp 7797 95
imp 114 7798
imp 7794 7799
all 7800
all 7801
spec 163 222 2537
spec 7802 222 7803
spec 7790 1891 7804
spec 7787 753 7805
spec 98 222 2537
mp 7777 7806 7807
mp 7773 7808 2537
mp 7651 7769 7809
subst 7642 1760 582 7646 7810
mp 7085 7633 7811
intro 7812
mp 2642 2537 2537
intro 7814
intro 7815
mp 2644 2537 7816
intro 7817
dne 7818
mp 2642 7813 7819
intro 7820
mp 2636 2537 2537
intro 7822
intro 7823
mp 2644 2537 7824
intro 7825
dne 7826
mp 2636 7821 7827
intro 7828
mp 2645 7829 2537
mp 7076 2537 7830
intro 7831
gen 7832
mp 2647 7070 7833
intro 7834
dne 7835
mp 2594 2537 7836
intro 7837
gen 7838
mp 2582 2587 7839
intro 7840
dne 7841
mp 2546 2537 7842
intro 7843
gen 7844
mp 2519 2539 7845
intro 7846
dne 7847
intro 7848
intro 7849
intro 7850
intro 7851
intro 7852
intro 7853
intro 7854
gen 7855
gen 7856
gen 7857
gen 7858
gen 7859
gen 7860
intro 7861
intro 7862
= 2466 0
* 222 2464
+ 1 1
+ 7865 7866
= 7867 0
subst 5927 1895 1895 6026 6026
+ 1894 7866
= 7870 7647
add0 1
law 7872
refl 7870
law 7874
subst 7871 7866 1 7873 7875
+ 0 7866
= 7867 7877
= 7865 1586
refl 7865
law 7880
subst 7879 2464 1891 2537 7881
refl 7867
law 7883
subst 7878 7865 1894 7882 7884
subst 7868 7870 1895 7876 7885
subst 7868 1895 1895 7869 7886
+ 1636 0
+ 2449 7888
+ 7865 5
= 7889 7890
+ 2448 8
+ 7892 7888
+ 7865 11
= 7893 7894
all 7895
+ 7892 1576
+ 2443 20
* 222 7898
+ 7899 11
= 7897 7900
all 7901
all 7902
spec 1584 2443 2537
spec 7903 1609 7904
spec 7896 1 7905
spec 7891 1 7906
subst 7864 7867 1895 7887 7907
subst 7688 1637 1637 6082 7690
= 2466 7692
refl 2449
law 7911
subst 7910 2449 2449 7912 7690
subst 7864 2466 2466 7909 7913
subst 7864 2466 1895 7908 7914
mp 2467 7863 7915
intro 7916
= 2464 0
* 222 2454
+ 7919 1592
= 7920 0
* 222 2456
+ 7922 222
= 7923 0
* 222 2462
+ 7925 1
= 7926 0
subst 6360 1891 1891 6011 6011
+ 1890 0
= 1891 7929
subst 7930 1 1 4529 6011
= 7926 2
= 7925 1586
refl 7925
law 7934
subst 7933 2462 1887 2537 7935
refl 7926
law 7937
subst 7932 7925 1890 7936 7938
subst 7927 1891 1891 7931 7939
subst 7927 1891 1891 7928 7940
spec 1590 2456 2537
subst 7924 7926 1891 7941 7942
+ 7922 1592
+ 7922 0
= 7944 7945
= 0 1592
= 1592 0
+ 57 1
s 7949
= 7950 199
add0 57
law 7952
refl 7950
law 7954
subst 7951 7949 57 7953 7955
addS 57 1
law 7957
subst 7948 7950 222 7956 7958
refl 1592
law 7960
subst 7947 1592 222 7959 7961
subst 4794 222 1592 7962 4796
refl 7944
law 7964
subst 7946 1592 222 7963 7965
+ 0 1592
= 7920 7967
= 7919 1586
refl 7919
law 7970
subst 7969 2454 2456 2537 7971
refl 7920
law 7973
subst 7968 7919 7922 7972 7974
subst 7921 7944 7923 7966 7975
subst 7921 7923 1891 7943 7976
+ 1603 0
+ 2443 7978
+ 7919 295
= 7979 7980
+ 2442 8
+ 7982 7978
+ 7919 11
= 7983 7984
all 7985
+ 7982 1576
+ 2437 20
* 222 7988
+ 7989 11
= 7987 7990
all 7991
all 7992
spec 1584 2437 2537
spec 7993 1594 7994
spec 7986 57 7995
spec 7981 57 7996
subst 7918 7920 1891 7977 7997
+ 2443 0
= 2464 7999
refl 2464
law 8001
subst 8000 1609 1609 4843 8002
+ 0 1609
= 2464 8004
refl 2443
law 8006
subst 8005 2443 2443 8007 8002
subst 7918 2464 2464 8003 8008
subst 7918 2464 1891 7998 8009
mp 2465 7917 8010
intro 8011
= 2462 0
* 222 1
+ 8014 57
+ 2456 8015
= 8016 0
+ 2452 1
* 222 8018
+ 8019 1592
= 8020 0
+ 2455 222
= 8022 0
* 222 2460
+ 8024 1
= 8025 0
subst 6540 1887 1887 5996 5996
+ 1886 0
= 1887 8028
subst 8029 1 1 4529 5996
= 8025 2
= 8024 1586
refl 8024
law 8033
subst 8032 2460 1883 2537 8034
refl 8025
law 8036
subst 8031 8024 1886 8035 8037
subst 8026 1887 1887 8030 8038
subst 8026 1887 1887 8027 8039
spec 1590 2452 2537
subst 8023 8025 1887 8040 8041
+ 2455 1592
+ 2455 0
= 8043 8044
refl 8043
law 8046
subst 8045 1592 222 7963 8047
= 8020 7967
= 8019 1586
spec 3 2452 2537
refl 8019
law 8052
subst 8050 8018 2452 8051 8053
refl 8020
law 8055
subst 8049 8019 2455 8054 8056
subst 8021 8043 8022 8048 8057
subst 8021 8022 1887 8042 8058
+ 8014 0
+ 2456 8060
+ 8019 295
= 8061 8062
+ 2455 8
+ 8064 8060
+ 8019 11
= 8065 8066
all 8067
+ 8064 1576
+ 2452 20
* 222 8070
+ 8071 11
= 8069 8072
all 8073
all 8074
spec 1584 2452 2537
spec 8075 1 8076
spec 8068 57 8077
spec 8063 57 8078
subst 8017 8020 1887 8059 8079
+ 2456 0
= 2462 8081
= 0 8015
= 8015 0
= 8015 1570
= 8014 0
* 1592 1
mul0 1592
law 8088
= 8014 51
refl 8014
law 8091
subst 8090 222 1592 7962 8092
subst 8086 8087 1 8089 8093
refl 8015
law 8095
subst 8085 8014 1 8094 8096
subst 8084 5727 57 5728 8097
subst 8083 8015 57 8098 8096
refl 2462
law 8100
subst 8082 57 8015 8099 8101
= 2462 1570
refl 2456
law 8104
subst 8103 2456 2456 8105 8101
subst 8013 2462 8016 8102 8106
subst 8013 8016 1887 8080 8107
mp 2463 8012 8108
intro 8109
= 2460 0
+ 2452 8015
= 8112 0
+ 2424 1
* 222 8114
+ 8115 1592
= 8116 0
+ 2429 222
= 8118 0
* 222 2458
+ 8120 1
= 8121 0
subst 6710 1883 1883 5981 5981
+ 1882 0
= 1883 8124
subst 8125 1 1 4529 5981
= 8121 2
= 8120 1586
refl 8120
law 8129
subst 8128 2458 1787 2537 8130
refl 8121
law 8132
subst 8127 8120 1882 8131 8133
subst 8122 1883 1883 8126 8134
subst 8122 1883 1883 8123 8135
spec 1590 2424 2537
subst 8119 8121 1883 8136 8137
+ 2429 1592
+ 2429 0
= 8139 8140
refl 8139
law 8142
subst 8141 1592 222 7963 8143
= 8116 7967
= 8115 1586
spec 3 2424 2537
refl 8115
law 8148
subst 8146 8114 2424 8147 8149
refl 8116
law 8151
subst 8145 8115 2429 8150 8152
subst 8117 8139 8118 8144 8153
subst 8117 8118 1883 8138 8154
+ 2452 8060
+ 8115 295
= 8156 8157
+ 2429 8
+ 8159 8060
+ 8115 11
= 8160 8161
all 8162
+ 8159 1576
+ 2424 20
* 222 8165
+ 8166 11
= 8164 8167
all 8168
all 8169
spec 1584 2424 2537
spec 8170 1 8171
spec 8163 57 8172
spec 8158 57 8173
subst 8113 8116 1883 8155 8174
+ 2452 0
= 2460 8176
refl 2460
law 8178
subst 8177 57 8015 8099 8179
= 2460 1570
refl 2452
law 8182
subst 8181 2452 2452 8183 8179
subst 8111 2460 8112 8180 8184
subst 8111 8112 1883 8175 8185
mp 2461 8110 8186
intro 8187
= 2458 0
+ 2424 8015
= 8190 0
+ 1752 1
* 222 8192
+ 8193 1592
= 8194 0
+ 2423 222
= 8196 0
* 222 1756
+ 8198 1
= 8199 0
subst 4523 1787 1787 4681 4681
+ 1786 0
= 1787 8202
subst 8203 1 1 4529 4681
= 8199 2
= 8198 1586
refl 8198
law 8207
subst 8206 1756 1758 2537 8208
refl 8199
law 8210
subst 8205 8198 1786 8209 8211
subst 8200 1787 1787 8204 8212
subst 8200 1787 1787 8201 8213
spec 1590 1752 2537
subst 8197 8199 1787 8214 8215
+ 2423 1592
+ 2423 0
= 8217 8218
refl 8217
law 8220
subst 8219 1592 222 7963 8221
= 8194 7967
= 8193 1586
spec 3 1752 2537
refl 8193
law 8226
subst 8224 8192 1752 8225 8227
refl 8194
law 8229
subst 8223 8193 2423 8228 8230
subst 8195 8217 8196 8222 8231
subst 8195 8196 1787 8216 8232
+ 2424 8060
+ 8193 295
= 8234 8235
+ 2423 8
+ 8237 8060
+ 8193 11
= 8238 8239
all 8240
+ 8237 1576
+ 1752 20
* 222 8243
+ 8244 11
= 8242 8245
all 8246
all 8247
spec 1584 1752 2537
spec 8248 1 8249
spec 8241 57 8250
spec 8236 57 8251
subst 8191 8194 1787 8233 8252
+ 2424 0
= 2458 8254
refl 2458
law 8256
subst 8255 57 8015 8099 8257
= 2458 1570
refl 2424
law 8260
subst 8259 2424 2424 8261 8257
subst 8189 2458 8190 8258 8262
subst 8189 8190 1787 8253 8263
mp 2459 8188 8264
intro 8265
= 2454 0
* 222 2451
+ 8268 7949
= 8269 0
= 0 2456
subst 8271 2456 2456 8105 8105
+ 2455 7949
= 8273 8044
refl 8273
law 8275
subst 8274 7949 57 7953 8276
+ 0 7949
= 8269 8278
= 8268 1586
refl 8268
law 8281
subst 8280 2451 2452 2537 8282
refl 8269
law 8284
subst 8279 8268 2455 8283 8285
subst 8270 8273 2456 8277 8286
subst 8270 2456 2456 8272 8287
+ 1593 0
+ 2437 8289
+ 8268 295
= 8290 8291
+ 2433 8
+ 8293 8289
+ 8268 11
= 8294 8295
all 8296
+ 8293 1576
+ 2430 20
* 222 8299
+ 8300 11
= 8298 8301
all 8302
all 8303
spec 1584 2430 2537
spec 8304 57 8305
spec 8297 57 8306
spec 8292 1 8307
subst 8267 8269 2456 8288 8308
+ 2437 0
= 2454 8310
refl 2454
law 8312
subst 8311 1594 1594 4606 8313
+ 0 1594
= 2454 8315
refl 2437
law 8317
subst 8316 2437 2437 8318 8313
subst 8267 2454 2454 8314 8319
subst 8267 2454 2456 8309 8320
mp 2457 8266 8321
intro 8322
= 2451 0
+ 2430 8015
= 8325 0
+ 8115 5727
= 8327 0
= 0 2452
subst 8329 2452 2452 8183 8183
+ 2429 5727
= 8331 8140
refl 8331
law 8333
subst 8332 5727 57 5728 8334
+ 0 5727
= 8327 8336
refl 8327
law 8338
subst 8337 8115 2429 8150 8339
subst 8328 8331 2452 8335 8340
subst 8328 2452 2452 8330 8341
+ 2430 8060
+ 8115 5
= 8343 8344
spec 8163 1 8172
spec 8345 57 8346
subst 8326 8327 2452 8342 8347
+ 2430 0
= 2451 8349
refl 2451
law 8351
subst 8350 57 8015 8099 8352
= 2451 1570
refl 2430
law 8355
subst 8354 2430 2430 8356 8352
subst 8324 2451 8325 8353 8357
subst 8324 8325 2452 8348 8358
mp 2453 8323 8359
intro 8360
= 2447 0
* 222 2445
* 1598 1
+ 8363 8364
= 8365 0
= 2449 0
+ 2449 1
spec 3 2449 2537
= 8368 7687
refl 8368
law 8371
subst 8370 1 1 4529 8372
= 2449 2
= 0 2449
spec 3 2448 2537
subst 8375 2449 2448 8376 7912
subst 8374 2448 2449 8377 7912
subst 8367 8368 8368 8373 8378
subst 8367 8368 2449 8369 8379
+ 2448 8364
+ 2448 0
= 8381 8382
spec 52 1598 2537
refl 8381
law 8385
subst 8383 8364 1 8384 8386
+ 0 8364
= 8365 8388
= 8363 1586
refl 8363
law 8391
subst 8390 2445 2443 2537 8392
refl 8365
law 8394
subst 8389 8363 2448 8393 8395
subst 8366 8381 2449 8387 8396
subst 8366 2449 2449 8380 8397
+ 2411 0
* 1598 8399
+ 8363 7696
= 8400 8401
* 1598 1763
* 1598 8
* 222 8404
+ 8405 7696
= 8403 8406
all 8407
spec 1769 1598 2537
spec 8408 2408 8409
spec 8402 1 8410
subst 8362 8365 2449 8398 8411
= 2447 7696
refl 2412
law 8414
refl 2447
law 8416
subst 8413 2412 2412 8415 8417
subst 8362 2447 2449 8412 8418
mp 2450 8361 8419
intro 8420
= 2445 0
* 222 2432
* 1598 57
+ 8423 8424
= 8425 0
+ 2439 1598
= 8427 0
+ 2440 0
= 2441 8429
refl 2441
law 8431
subst 8430 1598 1598 4739 8432
+ 0 1598
= 8427 8434
= 0 2440
spec 3 2439 2537
refl 2440
law 8438
subst 8436 2440 2439 8437 8439
refl 8427
law 8441
subst 8435 2439 2440 8440 8442
subst 8428 2441 2441 8433 8443
subst 8428 2441 2443 2537 8444
+ 2439 8424
+ 2439 0
= 8446 8447
spec 59 1598 2537
refl 8446
law 8450
subst 8448 8424 1598 8449 8451
+ 0 8424
= 8425 8453
= 8423 1586
refl 8423
law 8456
subst 8455 2432 2434 2537 8457
refl 8425
law 8459
subst 8454 8423 2439 8458 8460
subst 8426 8446 8427 8452 8461
subst 8426 8427 2443 8445 8462
+ 2407 0
* 1598 8464
+ 8423 7696
= 8465 8466
spec 8408 2404 8409
spec 8467 57 8468
subst 8422 8425 2443 8463 8469
= 2445 7696
refl 2408
law 8472
refl 2445
law 8474
subst 8471 2408 2408 8473 8475
subst 8422 2445 2443 8470 8476
mp 2446 8421 8477
intro 8478
= 2441 0
* 222 2436
+ 8481 5727
= 8482 0
= 0 2443
subst 8484 2443 2443 8007 8007
+ 2442 5727
+ 2442 0
= 8486 8487
refl 8486
law 8489
subst 8488 5727 57 5728 8490
= 8482 8336
= 8481 1586
refl 8481
law 8494
subst 8493 2436 2437 2537 8495
refl 8482
law 8497
subst 8492 8481 2442 8496 8498
subst 8483 8486 2443 8491 8499
subst 8483 2443 2443 8485 8500
+ 2440 8289
+ 8481 5
= 8502 8503
+ 2439 8
+ 8505 8289
+ 8481 11
= 8506 8507
all 8508
+ 8505 1576
+ 2434 20
* 222 8511
+ 8512 11
= 8510 8513
all 8514
all 8515
spec 1584 2434 2537
spec 8516 57 8517
spec 8509 1 8518
spec 8504 57 8519
subst 8480 8482 2443 8501 8520
= 2441 8434
subst 8522 2440 2440 8439 8432
subst 8480 2441 2441 8433 8523
subst 8480 2441 2443 8521 8524
mp 2444 8479 8525
intro 8526
= 2436 0
+ 2434 8015
= 8529 0
+ 2430 1
* 222 8531
+ 8532 5727
= 8533 0
= 0 2437
subst 8535 2437 2437 8318 8318
+ 2433 5727
+ 2433 0
= 8537 8538
refl 8537
law 8540
subst 8539 5727 57 5728 8541
= 8533 8336
= 8532 1586
spec 3 2430 2537
refl 8532
law 8546
subst 8544 8531 2430 8545 8547
refl 8533
law 8549
subst 8543 8532 2433 8548 8550
subst 8534 8537 2437 8542 8551
subst 8534 2437 2437 8536 8552
+ 2434 8060
+ 8532 5
= 8554 8555
+ 8293 8060
+ 8532 11
= 8557 8558
all 8559
spec 8304 1 8305
spec 8560 1 8561
spec 8556 57 8562
subst 8530 8533 2437 8553 8563
+ 2434 0
= 2436 8565
refl 2436
law 8567
subst 8566 57 8015 8099 8568
= 2436 1570
refl 2434
law 8571
subst 8570 2434 2434 8572 8568
subst 8528 2436 8529 8569 8573
subst 8528 8529 2437 8564 8574
mp 2438 8527 8575
intro 8576
= 2432 0
* 222 2428
+ 8579 8364
= 8580 0
= 2434 0
+ 2434 1
spec 3 2434 2537
= 8583 8565
refl 8583
law 8586
subst 8585 1 1 4529 8587
= 2434 2
= 0 2434
spec 3 2433 2537
subst 8590 2434 2433 8591 8572
subst 8589 2433 2434 8592 8572
subst 8582 8583 8583 8588 8593
subst 8582 8583 2434 8584 8594
+ 2433 8364
= 8596 8538
refl 8596
law 8598
subst 8597 8364 1 8384 8599
= 8580 8388
= 8579 1586
refl 8579
law 8603
subst 8602 2428 2430 2537 8604
refl 8580
law 8606
subst 8601 8579 2433 8605 8607
subst 8581 8596 2434 8600 8608
subst 8581 2434 2434 8595 8609
+ 2403 0
* 1598 8611
+ 8579 7696
= 8612 8613
spec 8408 2400 8409
spec 8614 1 8615
subst 8578 8580 2434 8610 8616
= 2432 7696
refl 2404
law 8619
refl 2432
law 8621
subst 8618 2404 2404 8620 8622
subst 8578 2432 2434 8617 8623
mp 2435 8577 8624
intro 8625
= 2428 0
* 222 2426
+ 8628 8364
= 8629 0
= 2430 0
= 8531 8349
refl 8531
law 8633
subst 8632 1 1 4529 8634
= 2430 2
= 0 2430
spec 3 2429 2537
subst 8637 2430 2429 8638 8356
subst 8636 2429 2430 8639 8356
subst 8631 8531 8531 8635 8640
subst 8631 8531 2430 8545 8641
+ 2429 8364
= 8643 8140
refl 8643
law 8645
subst 8644 8364 1 8384 8646
= 8629 8388
= 8628 1586
refl 8628
law 8650
subst 8649 2426 2424 2537 8651
refl 8629
law 8653
subst 8648 8628 2429 8652 8654
subst 8630 8643 2430 8647 8655
subst 8630 2430 2430 8642 8656
+ 2399 0
* 1598 8658
+ 8628 7696
= 8659 8660
spec 8408 1697 8409
spec 8661 1 8662
subst 8627 8629 2430 8657 8663
= 2428 7696
refl 2400
law 8666
refl 2428
law 8668
subst 8665 2400 2400 8667 8669
subst 8627 2428 2430 8664 8670
mp 2431 8626 8671
intro 8672
= 2426 0
* 222 2420
+ 8675 8424
= 8676 0
+ 1949 1598
= 8678 0
= 2422 6922
refl 2422
law 8681
subst 8680 1598 1598 4739 8682
= 8678 8434
= 0 1950
spec 3 1949 2537
subst 8685 1950 1949 8686 6991
refl 8678
law 8688
subst 8684 1949 1950 8687 8689
subst 8679 2422 2422 8683 8690
subst 8679 2422 2424 2537 8691
+ 1949 8424
+ 1949 0
= 8693 8694
refl 8693
law 8696
subst 8695 8424 1598 8449 8697
= 8676 8453
= 8675 1586
refl 8675
law 8701
subst 8700 2420 1747 2537 8702
refl 8676
law 8704
subst 8699 8675 1949 8703 8705
subst 8677 8693 8678 8698 8706
subst 8677 8678 2424 8692 8707
+ 1691 0
* 1598 8709
+ 8675 7696
= 8710 8711
spec 8408 1637 8409
spec 8712 57 8713
subst 8674 8676 2424 8708 8714
= 2426 7696
refl 1697
law 8717
refl 2426
law 8719
subst 8716 1697 1697 8718 8720
subst 8674 2426 2424 8715 8721
mp 2427 8673 8722
intro 8723
= 2422 0
* 222 1751
+ 8726 5727
= 8727 0
= 0 2424
subst 8729 2424 2424 8261 8261
+ 2423 5727
= 8731 8218
refl 8731
law 8733
subst 8732 5727 57 5728 8734
= 8727 8336
= 8726 1586
refl 8726
law 8738
subst 8737 1751 1752 2537 8739
refl 8727
law 8741
subst 8736 8726 2423 8740 8742
subst 8728 8731 2424 8735 8743
subst 8728 2424 2424 8730 8744
+ 1950 8289
+ 8726 5
= 8746 8747
+ 1949 8
+ 8749 8289
+ 8726 11
= 8750 8751
all 8752
+ 8749 1576
+ 1747 20
* 222 8755
+ 8756 11
= 8754 8757
all 8758
all 8759
spec 1584 1747 2537
spec 8760 57 8761
spec 8753 1 8762
spec 8748 57 8763
subst 8725 8727 2424 8745 8764
= 2422 8434
subst 8766 1950 1950 6991 8682
subst 8725 2422 2422 8683 8767
subst 8725 2422 2424 8765 8768
mp 2425 8724 8769
intro 8770
= 2420 0
* 222 2418
+ 8773 8364
= 8774 0
= 0 1747
spec 3 1746 2537
subst 8776 1747 1746 8777 6976
subst 6938 1746 1747 8778 6976
subst 6930 6931 6931 6937 8779
subst 6930 6931 1747 6932 8780
+ 1746 8364
+ 1746 0
= 8782 8783
refl 8782
law 8785
subst 8784 8364 1 8384 8786
= 8774 8388
= 8773 1586
refl 8773
law 8790
subst 8789 2418 1664 2537 8791
refl 8774
law 8793
subst 8788 8773 1746 8792 8794
subst 8775 8782 1747 8787 8795
subst 8775 1747 1747 8781 8796
* 1598 7888
+ 8773 7696
= 8798 8799
spec 8408 1609 8409
spec 8800 1 8801
subst 8772 8774 1747 8797 8802
= 2420 7696
refl 2420
law 8805
subst 8804 1637 1637 6082 8806
subst 8772 2420 1747 8803 8807
mp 2421 8771 8808
intro 8809
= 2418 0
* 222 2414
+ 8812 8424
= 8813 0
+ 1647 1598
= 8815 0
+ 1648 0
= 2416 8817
refl 2416
law 8819
subst 8818 1598 1598 4739 8820
= 8815 8434
= 0 1648
spec 3 1647 2537
refl 1648
law 8825
subst 8823 1648 1647 8824 8826
refl 8815
law 8828
subst 8822 1647 1648 8827 8829
subst 8816 2416 2416 8821 8830
subst 8816 2416 1664 2537 8831
+ 1647 8424
+ 1647 0
= 8833 8834
refl 8833
law 8836
subst 8835 8424 1598 8449 8837
= 8813 8453
= 8812 1586
refl 8812
law 8841
subst 8840 2414 1615 2537 8842
refl 8813
law 8844
subst 8839 8812 1647 8843 8845
subst 8814 8833 8815 8838 8846
subst 8814 8815 1664 8832 8847
* 1598 7978
+ 8812 7696
= 8849 8850
spec 8408 1594 8409
spec 8851 57 8852
subst 8811 8813 1664 8848 8853
= 2418 7696
refl 2418
law 8856
subst 8855 1609 1609 4843 8857
subst 8811 2418 1664 8854 8858
mp 2419 8810 8859
intro 8860
= 2416 0
* 222 1619
+ 8863 5727
= 8864 0
= 0 1664
subst 8866 1664 1664 6961 6961
+ 1658 5727
+ 1658 0
= 8868 8869
refl 8868
law 8871
subst 8870 5727 57 5728 8872
= 8864 8336
= 8863 1586
refl 8863
law 8876
subst 8875 1619 1620 2537 8877
refl 8864
law 8879
subst 8874 8863 1658 8878 8880
subst 8865 8868 1664 8873 8881
subst 8865 1664 1664 8867 8882
+ 1648 8289
+ 8863 5
= 8884 8885
+ 1647 8
+ 8887 8289
+ 8863 11
= 8888 8889
all 8890
+ 8887 1576
+ 1615 20
* 222 8893
+ 8894 11
= 8892 8895
all 8896
all 8897
spec 1584 1615 2537
spec 8898 57 8899
spec 8891 1 8900
spec 8886 57 8901
subst 8862 8864 1664 8883 8902
= 2416 8434
subst 8904 1648 1648 8826 8820
subst 8862 2416 2416 8821 8905
subst 8862 2416 1664 8903 8906
mp 2417 8861 8907
intro 8908
= 2414 0
* 222 8424
+ 8911 8364
= 8912 0
spec 3 1614 2537
subst 4831 1615 1614 8914 4754
subst 4729 1614 1615 8915 4754
subst 4717 4722 4722 4728 8916
subst 4717 4722 1615 4723 8917
+ 1614 8364
+ 1614 0
= 8919 8920
refl 8919
law 8922
subst 8921 8364 1 8384 8923
= 8912 8388
= 8911 1586
refl 8911
law 8927
subst 8926 8424 1598 8449 8928
refl 8912
law 8930
subst 8925 8911 1614 8929 8931
subst 8913 8919 1615 8924 8932
subst 8913 1615 1615 8918 8933
* 1598 8289
+ 8911 7696
= 8935 8936
spec 8408 57 8409
spec 8937 1 8938
subst 8910 8912 1615 8934 8939
= 2414 7696
refl 2414
law 8942
subst 8941 1594 1594 4606 8943
subst 8910 2414 1615 8940 8944
mp 2415 8909 8945
intro 8946
= 2410 0
* 222 2406
+ 8949 7866
= 8950 0
= 0 2412
subst 8952 2412 2412 8415 8415
+ 2411 7866
= 8954 8399
refl 8954
law 8956
subst 8955 7866 1 7873 8957
= 8950 7877
= 8949 1586
refl 8949
law 8961
subst 8960 2406 2408 2537 8962
refl 8950
law 8964
subst 8959 8949 2411 8963 8965
subst 8951 8954 2412 8958 8966
subst 8951 2412 2412 8953 8967
+ 2395 0
+ 1637 8969
+ 8949 5
= 8970 8971
+ 1636 8
+ 8973 8969
+ 8949 11
= 8974 8975
all 8976
+ 8973 1576
+ 1609 20
* 222 8979
+ 8980 11
= 8978 8981
all 8982
all 8983
spec 1584 1609 2537
spec 8984 2392 8985
spec 8977 1 8986
spec 8972 1 8987
subst 8948 8950 2412 8968 8988
= 2410 6063
refl 2396
law 8991
refl 2410
law 8993
subst 8990 2396 2396 8992 8994
+ 0 2396
= 2410 8996
subst 8997 1637 1637 6082 8994
subst 8948 2410 2410 8995 8998
subst 8948 2410 2412 8989 8999
mp 2413 8947 9000
intro 9001
= 2406 0
* 222 2402
+ 9004 7949
= 9005 0
= 0 2408
subst 9007 2408 2408 8473 8473
+ 2407 7949
= 9009 8464
refl 9009
law 9011
subst 9010 7949 57 7953 9012
= 9005 8278
= 9004 1586
refl 9004
law 9016
subst 9015 2402 2404 2537 9017
refl 9005
law 9019
subst 9014 9004 2407 9018 9020
subst 9006 9009 2408 9013 9021
subst 9006 2408 2408 9008 9022
+ 2391 0
+ 1609 9024
+ 9004 295
= 9025 9026
+ 1603 8
+ 9028 9024
+ 9004 11
= 9029 9030
all 9031
+ 9028 1576
+ 1594 20
* 222 9034
+ 9035 11
= 9033 9036
all 9037
all 9038
spec 1584 1594 2537
spec 9039 2388 9040
spec 9032 57 9041
spec 9027 1 9042
subst 9003 9005 2408 9023 9043
+ 1609 0
= 2406 9045
refl 2392
law 9047
refl 2406
law 9049
subst 9046 2392 2392 9048 9050
+ 0 2392
= 2406 9052
subst 9053 1609 1609 4843 9050
subst 9003 2406 2406 9051 9054
subst 9003 2406 2408 9044 9055
mp 2409 9002 9056
intro 9057
= 2402 0
* 222 2398
+ 9060 7866
= 9061 0
= 0 2404
subst 9063 2404 2404 8620 8620
+ 2403 7866
= 9065 8611
refl 9065
law 9067
subst 9066 7866 1 7873 9068
= 9061 7877
= 9060 1586
refl 9060
law 9072
subst 9071 2398 2400 2537 9073
refl 9061
law 9075
subst 9070 9060 2403 9074 9076
subst 9062 9065 2404 9069 9077
subst 9062 2404 2404 9064 9078
+ 2387 0
+ 1594 9080
+ 9060 5
= 9081 9082
+ 1593 8
+ 9084 9080
+ 9060 11
= 9085 9086
all 9087
+ 9084 1576
+ 57 20
* 222 9090
+ 9091 11
= 9089 9092
all 9093
all 9094
spec 1584 57 2537
spec 9095 2384 9096
spec 9088 1 9097
spec 9083 1 9098
subst 9059 9061 2404 9079 9099
= 2402 4584
refl 2388
law 9102
refl 2402
law 9104
subst 9101 2388 2388 9103 9105
+ 0 2388
= 2402 9107
subst 9108 1594 1594 4606 9105
subst 9059 2402 2402 9106 9109
subst 9059 2402 2404 9100 9110
mp 2405 9058 9111
intro 9112
= 2398 0
+ 8015 2384
= 9115 0
+ 1 1692
* 222 9117
+ 9118 1592
= 9119 0
+ 2383 222
= 9121 0
* 222 1696
+ 9123 1
= 9124 0
= 0 2400
subst 9126 2400 2400 8667 8667
= 2400 8658
subst 9128 1 1 4529 8667
= 9124 2
= 9123 1586
refl 9123
law 9132
subst 9131 1696 1697 2537 9133
refl 9124
law 9135
subst 9130 9123 2399 9134 9136
subst 9125 2400 2400 9129 9137
subst 9125 2400 2400 9127 9138
spec 1590 1692 2537
subst 9122 9124 2400 9139 9140
+ 2383 1592
+ 2383 0
= 9142 9143
refl 9142
law 9145
subst 9144 1592 222 7963 9146
= 9119 7967
= 9118 1586
spec 6 1692 2537
refl 9118
law 9151
subst 9149 9117 1692 9150 9152
refl 9119
law 9154
subst 9148 9118 2383 9153 9155
subst 9120 9142 9121 9147 9156
subst 9120 9121 2400 9141 9157
+ 8015 9143
+ 9118 295
= 9159 9160
+ 8014 8
+ 9162 9143
+ 9118 11
= 9163 9164
all 9165
+ 9162 1576
+ 1 20
* 222 9168
+ 9169 11
= 9167 9170
all 9171
all 9172
spec 1584 1 2537
spec 9173 1692 9174
spec 9166 57 9175
spec 9161 57 9176
subst 9116 9119 2400 9158 9177
+ 8015 0
= 9115 9179
refl 2384
law 9181
refl 9115
law 9183
subst 9180 2384 2384 9182 9184
+ 0 2384
= 2398 9186
refl 2398
law 9188
subst 9187 57 8015 8099 9189
subst 9114 9115 9115 9185 9190
subst 9114 9115 2400 9178 9191
mp 2401 9113 9192
intro 9193
= 2394 0
* 222 2390
+ 9196 7866
= 9197 0
= 0 2396
subst 9199 2396 2396 8992 8992
+ 2395 7866
= 9201 8969
refl 9201
law 9203
subst 9202 7866 1 7873 9204
= 9197 7877
= 9196 1586
refl 9196
law 9208
subst 9207 2390 2392 2537 9209
refl 9197
law 9211
subst 9206 9196 2395 9210 9212
subst 9198 9201 2396 9205 9213
subst 9198 2396 2396 9200 9214
+ 2373 0
+ 1832 9216
+ 9196 5
= 9217 9218
+ 1831 8
+ 9220 9216
+ 9196 11
= 9221 9222
all 9223
+ 9220 1576
+ 1828 20
* 222 9226
+ 9227 11
= 9225 9228
all 9229
all 9230
spec 1584 1828 2537
spec 9231 2370 9232
spec 9224 1 9233
spec 9219 1 9234
subst 9195 9197 2396 9215 9235
= 2394 7703
refl 2374
law 9238
refl 2394
law 9240
subst 9237 2374 2374 9239 9241
+ 0 2374
= 2394 9243
refl 1832
law 9245
subst 9244 1832 1832 9246 9241
subst 9195 2394 2394 9242 9247
subst 9195 2394 2396 9236 9248
mp 2397 9194 9249
intro 9250
= 2390 0
* 222 2386
+ 9253 7866
= 9254 0
= 0 2392
subst 9256 2392 2392 9048 9048
+ 2391 7866
= 9258 9024
refl 9258
law 9260
subst 9259 7866 1 7873 9261
= 9254 7877
= 9253 1586
refl 9253
law 9265
subst 9264 2386 2388 2537 9266
refl 9254
law 9268
subst 9263 9253 2391 9267 9269
subst 9255 9258 2392 9262 9270
subst 9255 2392 2392 9257 9271
+ 2369 0
+ 1828 9273
+ 9253 5
= 9274 9275
+ 1827 8
+ 9277 9273
+ 9253 11
= 9278 9279
all 9280
+ 9277 1576
+ 1824 20
* 222 9283
+ 9284 11
= 9282 9285
all 9286
all 9287
spec 1584 1824 2537
spec 9288 2366 9289
spec 9281 1 9290
spec 9276 1 9291
subst 9252 9254 2392 9272 9292
+ 1828 0
= 2390 9294
refl 2370
law 9296
refl 2390
law 9298
subst 9295 2370 2370 9297 9299
+ 0 2370
= 2390 9301
refl 1828
law 9303
subst 9302 1828 1828 9304 9299
subst 9252 2390 2390 9300 9305
subst 9252 2390 2392 9293 9306
mp 2393 9251 9307
intro 9308
= 2386 0
* 222 2382
+ 9311 7866
= 9312 0
= 0 2388
subst 9314 2388 2388 9103 9103
+ 2387 7866
= 9316 9080
refl 9316
law 9318
subst 9317 7866 1 7873 9319
= 9312 7877
= 9311 1586
refl 9311
law 9323
subst 9322 2382 2384 2537 9324
refl 9312
law 9326
subst 9321 9311 2387 9325 9327
subst 9313 9316 2388 9320 9328
subst 9313 2388 2388 9315 9329
+ 2365 0
+ 1824 9331
+ 9311 5
= 9332 9333
+ 1823 8
+ 9335 9331
+ 9311 11
= 9336 9337
all 9338
+ 9335 1576
+ 1675 20
* 222 9341
+ 9342 11
= 9340 9343
all 9344
all 9345
spec 1584 1675 2537
spec 9346 1714 9347
spec 9339 1 9348
spec 9334 1 9349
subst 9310 9312 2388 9330 9350
+ 1824 0
= 2386 9352
refl 2366
law 9354
refl 2386
law 9356
subst 9353 2366 2366 9355 9357
+ 0 2366
= 2386 9359
refl 1824
law 9361
subst 9360 1824 1824 9362 9357
subst 9310 2386 2386 9358 9363
subst 9310 2386 2388 9351 9364
mp 2389 9309 9365
intro 9366
= 2382 0
* 222 2380
+ 9369 7949
= 9370 0
= 0 2384
subst 9372 2384 2384 9182 9182
+ 2383 7949
= 9374 9143
refl 9374
law 9376
subst 9375 7949 57 7953 9377
= 9370 8278
= 9369 1586
refl 9369
law 9381
subst 9380 2380 1692 2537 9382
refl 9370
law 9384
subst 9379 9369 2383 9383 9385
subst 9371 9374 2384 9378 9386
subst 9371 2384 2384 9373 9387
+ 1713 0
+ 1675 9389
+ 9369 295
= 9390 9391
+ 1669 8
+ 9393 9389
+ 9369 11
= 9394 9395
all 9396
+ 9393 1576
+ 1626 20
* 222 9399
+ 9400 11
= 9398 9401
all 9402
all 9403
spec 1584 1626 2537
spec 9404 1648 9405
spec 9397 57 9406
spec 9392 1 9407
subst 9368 9370 2384 9388 9408
+ 1675 0
= 2382 9410
refl 1714
law 9412
refl 2382
law 9414
subst 9411 1714 1714 9413 9415
+ 0 1714
= 2382 9417
refl 1675
law 9419
subst 9418 1675 1675 9420 9415
subst 9368 2382 2382 9416 9421
subst 9368 2382 2384 9409 9422
mp 2385 9367 9423
intro 9424
= 2380 0
* 222 2378
+ 9427 7866
= 9428 0
= 0 1692
refl 1692
law 9431
subst 9430 1692 1692 9432 9432
+ 1691 7866
= 9434 8709
refl 9434
law 9436
subst 9435 7866 1 7873 9437
= 9428 7877
= 9427 1586
refl 9427
law 9441
subst 9440 2378 1637 2537 9442
refl 9428
law 9444
subst 9439 9427 1691 9443 9445
subst 9429 9434 1692 9438 9446
subst 9429 1692 1692 9433 9447
+ 1626 8834
+ 9427 5
= 9449 9450
+ 1625 8
+ 9452 8834
+ 9427 11
= 9453 9454
all 9455
+ 9452 1576
+ 1604 20
* 222 9458
+ 9459 11
= 9457 9460
all 9461
all 9462
spec 1584 1604 2537
spec 9463 1615 9464
spec 9456 1 9465
spec 9451 1 9466
subst 9426 9428 1692 9448 9467
= 2380 4562
refl 2380
law 9470
subst 9469 1648 1648 8826 9471
+ 0 1648
= 2380 9473
subst 9474 1626 1626 4636 9471
subst 9426 2380 2380 9472 9475
subst 9426 2380 1692 9468 9476
mp 2381 9425 9477
intro 9478
= 2378 0
* 222 2376
+ 9481 7866
= 9482 0
subst 6135 1637 1637 6082 6082
+ 1636 7866
= 9485 7888
refl 9485
law 9487
subst 9486 7866 1 7873 9488
= 9482 7877
= 9481 1586
refl 9481
law 9492
subst 9491 2376 1609 2537 9493
refl 9482
law 9495
subst 9490 9481 1636 9494 9496
subst 9483 9485 1637 9489 9497
subst 9483 1637 1637 9484 9498
+ 1604 8920
+ 9481 5
= 9500 9501
+ 9028 8920
+ 9481 11
= 9503 9504
all 9505
spec 9039 1598 9040
spec 9506 1 9507
spec 9502 1 9508
subst 9480 9482 1637 9499 9509
= 2378 4573
refl 2378
law 9512
subst 9511 1615 1615 4754 9513
+ 0 1615
= 2378 9515
subst 9516 1604 1604 4621 9513
subst 9480 2378 2378 9514 9517
subst 9480 2378 1637 9510 9518
mp 2379 9479 9519
intro 9520
= 2376 0
* 222 1592
+ 9523 5727
= 9524 0
subst 5058 1609 1609 4843 4843
+ 1603 5727
= 9527 7978
refl 9527
law 9529
subst 9528 5727 57 5728 9530
= 9524 8336
= 9523 1586
refl 9523
law 9534
subst 9533 1592 1594 2537 9535
refl 9524
law 9537
subst 9532 9523 1603 9536 9538
subst 9525 9527 1609 9531 9539
subst 9525 1609 1609 9526 9540
+ 1594 8289
+ 9523 5
= 9542 9543
+ 9084 8289
+ 9523 11
= 9545 9546
all 9547
spec 9095 57 9096
spec 9548 1 9549
spec 9544 57 9550
subst 9522 9524 1609 9541 9551
= 2376 4584
refl 2376
law 9554
subst 9553 1598 1598 4739 9555
= 2376 8434
subst 9557 1594 1594 4606 9555
subst 9522 2376 2376 9556 9558
subst 9522 2376 1609 9552 9559
mp 2377 9521 9560
intro 9561
= 2372 0
* 222 2368
* 1615 1
+ 9564 9565
= 9566 0
= 2374 0
+ 2374 1
spec 3 2374 2537
+ 2374 0
= 9569 9571
refl 9569
law 9573
subst 9572 1 1 4529 9574
= 2374 2
= 0 2374
spec 3 2373 2537
subst 9577 2374 2373 9578 9239
subst 9576 2373 2374 9579 9239
subst 9568 9569 9569 9575 9580
subst 9568 9569 2374 9570 9581
+ 2373 9565
= 9583 9216
spec 52 1615 2537
refl 9583
law 9586
subst 9584 9565 1 9585 9587
+ 0 9565
= 9566 9589
= 9564 1586
refl 9564
law 9592
subst 9591 2368 2370 2537 9593
refl 9566
law 9595
subst 9590 9564 2373 9594 9596
subst 9567 9583 2374 9588 9597
subst 9567 2374 2374 9582 9598
+ 1757 0
* 1615 9600
+ 9564 7707
= 9601 9602
* 1615 1763
* 1615 8
* 222 9605
+ 9606 7707
= 9604 9607
all 9608
spec 1769 1615 2537
spec 9609 1670 9610
spec 9603 1 9611
subst 9563 9566 2374 9599 9612
= 2372 7707
refl 2372
law 9615
subst 9614 1758 1758 4666 9616
subst 9563 2372 2374 9613 9617
mp 2375 9562 9618
intro 9619
= 2368 0
* 222 2364
+ 9622 9565
= 9623 0
= 2370 0
+ 2370 1
spec 3 2370 2537
+ 2370 0
= 9626 9628
refl 9626
law 9630
subst 9629 1 1 4529 9631
= 2370 2
= 0 2370
spec 3 2369 2537
subst 9634 2370 2369 9635 9297
subst 9633 2369 2370 9636 9297
subst 9625 9626 9626 9632 9637
subst 9625 9626 2370 9627 9638
+ 2369 9565
= 9640 9273
refl 9640
law 9642
subst 9641 9565 1 9585 9643
= 9623 9589
= 9622 1586
refl 9622
law 9647
subst 9646 2364 2366 2537 9648
refl 9623
law 9650
subst 9645 9622 2369 9649 9651
subst 9624 9640 2370 9644 9652
subst 9624 2370 2370 9639 9653
+ 1669 0
* 1615 9655
+ 9622 7707
= 9656 9657
spec 9609 1626 9610
spec 9658 1 9659
subst 9621 9623 2370 9654 9660
= 2368 7707
refl 2368
law 9663
subst 9662 1670 1670 4651 9664
subst 9621 2368 2370 9661 9665
mp 2371 9620 9666
intro 9667
= 2364 0
* 222 2362
+ 9670 9565
= 9671 0
= 2366 0
+ 2366 1
spec 3 2366 2537
+ 2366 0
= 9674 9676
refl 9674
law 9678
subst 9677 1 1 4529 9679
= 2366 2
= 0 2366
spec 3 2365 2537
subst 9682 2366 2365 9683 9355
subst 9681 2365 2366 9684 9355
subst 9673 9674 9674 9680 9685
subst 9673 9674 2366 9675 9686
+ 2365 9565
= 9688 9331
refl 9688
law 9690
subst 9689 9565 1 9585 9691
= 9671 9589
= 9670 1586
refl 9670
law 9695
subst 9694 2362 1714 2537 9696
refl 9671
law 9698
subst 9693 9670 2365 9697 9699
subst 9672 9688 2366 9692 9700
subst 9672 2366 2366 9687 9701
+ 1625 0
* 1615 9703
+ 9670 7707
= 9704 9705
spec 9609 1604 9610
spec 9706 1 9707
subst 9669 9671 2366 9702 9708
= 2364 7707
refl 2364
law 9711
subst 9710 1626 1626 4636 9712
subst 9669 2364 2366 9709 9713
mp 2367 9668 9714
intro 9715
= 2362 0
* 222 2360
+ 9718 9565
= 9719 0
= 1714 0
+ 1714 1
spec 3 1714 2537
+ 1714 0
= 9722 9724
refl 9722
law 9726
subst 9725 1 1 4529 9727
= 1714 2
= 0 1714
spec 3 1713 2537
subst 9730 1714 1713 9731 9413
subst 9729 1713 1714 9732 9413
subst 9721 9722 9722 9728 9733
subst 9721 9722 1714 9723 9734
+ 1713 9565
= 9736 9389
refl 9736
law 9738
subst 9737 9565 1 9585 9739
= 9719 9589
= 9718 1586
refl 9718
law 9743
subst 9742 2360 1648 2537 9744
refl 9719
law 9746
subst 9741 9718 1713 9745 9747
subst 9720 9736 1714 9740 9748
subst 9720 1714 1714 9735 9749
* 1615 7978
+ 9718 7707
= 9751 9752
spec 9609 1594 9610
spec 9753 1 9754
subst 9717 9719 1714 9750 9755
= 2362 7707
refl 2362
law 9758
subst 9757 1604 1604 4621 9759
subst 9717 2362 1714 9756 9760
mp 2363 9716 9761
intro 9762
= 2360 0
* 1615 57
* 222 9765
+ 9766 9565
= 9767 0
= 1648 0
+ 1648 1
spec 3 1648 2537
= 9770 8817
refl 9770
law 9773
subst 9772 1 1 4529 9774
= 1648 2
subst 9776 1647 1648 8827 8826
subst 9769 9770 9770 9775 9777
subst 9769 9770 1648 9771 9778
+ 1647 9565
= 9780 8834
refl 9780
law 9782
subst 9781 9565 1 9585 9783
= 9767 9589
= 9766 1586
spec 59 1615 2537
refl 9766
law 9788
subst 9786 9765 1615 9787 9789
refl 9767
law 9791
subst 9785 9766 1647 9790 9792
subst 9768 9780 1648 9784 9793
subst 9768 1648 1648 9779 9794
* 1615 8289
+ 9766 7707
= 9796 9797
spec 9609 57 9610
spec 9798 1 9799
subst 9764 9767 1648 9795 9800
= 2360 7707
refl 2360
law 9803
subst 9802 1594 1594 4606 9804
subst 9764 2360 1648 9801 9805
mp 2361 9763 9806
intro 9807
* 8 133
+ 9809 0
= 9810 118
imp 9811 95
all 9812
imp 9813 95
= 2341 9809
imp 9815 95
all 9816
imp 9817 95
* 786 582
* 9819 258
+ 9820 0
* 20 258
= 9821 9822
imp 9823 95
all 9824
imp 9825 95
+ 9822 0
= 9827 8
imp 9828 95
all 9829
imp 9830 95
= 9821 8
imp 9832 95
all 9833
imp 9834 95
imp 9831 9835
imp 9826 9836
* 1356 753
* 9838 575
+ 9839 0
= 9840 20
imp 9841 95
all 9842
imp 9843 95
= 9840 8
imp 9845 95
all 9846
imp 9847 95
imp 114 9848
imp 9844 9849
all 9850
* 582 258
* 9852 118
spec 131 9853 2537
spec 9851 1021 9854
spec 9837 20 9855
= 134 133
imp 9857 95
all 9858
imp 9859 95
+ 9819 0
= 9861 20
imp 9862 95
all 9863
imp 9864 95
= 3260 8
imp 9866 95
all 9867
imp 9868 95
= 9821 75
imp 9870 95
all 9871
imp 9872 95
imp 9869 9873
imp 9865 9874
+ 9838 0
= 9876 118
imp 9877 95
all 9878
imp 9879 95
* 9838 20
+ 9881 0
= 9882 154
imp 9883 95
all 9884
imp 9885 95
imp 114 9886
imp 9880 9887
all 9888
* 1301 786
+ 9890 0
= 9891 118
imp 9892 95
all 9893
imp 9894 95
* 9890 20
+ 9896 0
= 9897 154
imp 9898 95
all 9899
imp 9900 95
imp 114 9901
imp 9895 9902
all 9903
all 9904
spec 163 9852 2537
spec 9905 0 9906
spec 9889 118 9907
spec 9875 118 9908
mp 2333 9909 2537
spec 98 118 2537
mp 9860 9910 9911
mp 9818 9856 9912
= 175 2757
imp 9914 95
all 9915
imp 9916 95
imp 9917 1376
all 9918
all 9919
s 3110
* 9921 8
s 9922
= 1380 9923
imp 9924 95
all 9925
imp 9926 95
* 0 9923
+ 9928 258
= 20 9929
imp 9930 95
all 9931
imp 9932 95
imp 9933 95
imp 9927 9934
imp 9935 95
imp 9936 95
imp 9920 9937
imp 9938 95
imp 9939 95
imp 238 9940
imp 9941 95
imp 9942 95
all 9943
imp 9944 95
imp 9945 95
all 9946
imp 9947 95
+ 575 2895
= 175 9949
imp 9950 95
all 9951
imp 9952 95
imp 9953 1376
all 9954
all 9955
* 118 575
s 9957
+ 9958 0
+ 133 5838
s 9960
* 9961 8
s 9962
= 9959 9963
imp 9964 95
all 9965
imp 9966 95
* 0 9963
+ 9968 9957
= 20 9969
imp 9970 95
all 9971
imp 9972 95
imp 9973 95
imp 9967 9974
imp 9975 95
imp 9976 95
imp 9956 9977
imp 9978 95
imp 9979 95
imp 238 9980
imp 9981 95
imp 9982 95
all 9983
imp 9984 95
imp 9985 95
all 9986
imp 9987 95
* 222 258
+ 20 9989
+ 9990 0
= 9991 2225
imp 9992 95
all 9993
imp 9994 95
* 222 575
+ 118 9996
+ 9997 0
= 9998 2895
imp 9999 95
all 10000
imp 10001 95
+ 582 3110
= 175 10003
imp 10004 95
all 10005
imp 10006 95
imp 10007 1376
all 10008
all 10009
* 133 582
s 10011
+ 10012 0
+ 258 2225
s 10014
* 10015 8
s 10016
= 10013 10017
imp 10018 95
all 10019
imp 10020 95
* 0 10017
+ 10022 10011
= 20 10023
imp 10024 95
all 10025
imp 10026 95
imp 10027 95
imp 10021 10028
imp 10029 95
imp 10030 95
imp 10010 10031
imp 10032 95
imp 10033 95
imp 238 10034
imp 10035 95
imp 10036 95
all 10037
imp 10038 95
imp 10039 95
all 10040
imp 10041 95
= 175 1444
imp 10043 95
all 10044
imp 10045 95
imp 10046 1376
all 10047
all 10048
s 3265
* 10050 8
s 10051
= 728 10052
imp 10053 95
all 10054
imp 10055 95
* 0 10052
+ 10057 118
= 20 10058
imp 10059 95
all 10060
imp 10061 95
imp 10062 95
imp 10056 10063
imp 10064 95
imp 10065 95
imp 10049 10066
imp 10067 95
imp 10068 95
imp 238 10069
imp 10070 95
imp 10071 95
all 10072
imp 10073 95
imp 10074 95
all 10075
imp 10076 95
imp 10077 9831
imp 10042 10078
imp 10002 10079
imp 6810 10080
+ 9960 0
= 10082 3110
imp 10083 95
all 10084
imp 10085 95
+ 753 3265
= 175 10087
imp 10088 95
all 10089
imp 10090 95
imp 10091 1376
all 10092
all 10093
s 9949
* 10095 8
s 10096
= 625 10097
imp 10098 95
all 10099
imp 10100 95
* 0 10097
+ 10102 133
= 20 10103
imp 10104 95
all 10105
imp 10106 95
imp 10107 95
imp 10101 10108
imp 10109 95
imp 10110 95
imp 10094 10111
imp 10112 95
imp 10113 95
imp 238 10114
imp 10115 95
imp 10116 95
all 10117
imp 10118 95
imp 10119 95
all 10120
imp 10121 95
= 175 2992
imp 10123 95
all 10124
imp 10125 95
imp 10126 1376
all 10127
all 10128
s 2757
* 10130 8
s 10131
= 728 10132
imp 10133 95
all 10134
imp 10135 95
* 0 10132
+ 10137 118
= 20 10138
imp 10139 95
all 10140
imp 10141 95
imp 10142 95
imp 10136 10143
imp 10144 95
imp 10145 95
imp 10129 10146
imp 10147 95
imp 10148 95
imp 238 10149
imp 10150 95
imp 10151 95
all 10152
imp 10153 95
imp 10154 95
all 10155
imp 10156 95
imp 10157 114
imp 10122 10158
imp 10086 10159
imp 6810 10160
all 10161
+ 10014 0
= 10163 118
imp 10164 95
all 10165
imp 10166 95
+ 786 2757
= 175 10168
imp 10169 95
all 10170
imp 10171 95
imp 10172 1376
all 10173
all 10174
s 10003
* 10176 8
s 10177
= 625 10178
imp 10179 95
all 10180
imp 10181 95
* 0 10178
+ 10183 133
= 20 10184
imp 10185 95
all 10186
imp 10187 95
imp 10188 95
imp 10182 10189
imp 10190 95
imp 10191 95
imp 10175 10192
imp 10193 95
imp 10194 95
imp 238 10195
imp 10196 95
imp 10197 95
all 10198
imp 10199 95
imp 10200 95
all 10201
imp 10202 95
imp 974 1376
all 10204
all 10205
imp 10206 1009
imp 10207 95
imp 10208 95
imp 238 10209
imp 10210 95
imp 10211 95
all 10212
imp 10213 95
imp 10214 95
all 10215
imp 10216 95
imp 10217 114
imp 10203 10218
imp 10167 10219
imp 6810 10220
all 10221
all 10222
imp 2018 1376
all 10224
all 10225
imp 10226 2037
imp 10227 95
imp 10228 95
imp 238 10229
imp 10230 95
imp 10231 95
all 10232
imp 10233 95
imp 10234 95
all 10235
imp 10236 95
imp 10237 10218
imp 138 10238
imp 6810 10239
all 10240
all 10241
all 10242
* 222 133
+ 8 10244
spec 2084 222 2537
spec 10243 10245 10246
spec 10223 5838 10247
spec 10162 1021 10248
spec 10081 20 10249
mp 6810 10250 6827
* 1600 9990
+ 10252 0
* 1600 2225
= 10253 10254
imp 10255 95
all 10256
imp 10257 95
* 1600 9997
+ 10259 0
= 10260 5583
imp 10261 95
all 10262
imp 10263 95
= 9998 8
imp 10265 95
all 10266
imp 10267 95
imp 10264 10268
imp 2218 10269
= 2335 5583
imp 10271 95
all 10272
imp 10273 95
imp 10274 114
imp 2218 10275
all 10276
spec 1938 1600 2537
spec 10277 10245 10278
spec 10270 5838 10279
spec 299 222 2537
mp 2218 10280 10281
* 222 2223
+ 2334 10283
+ 10284 0
= 10285 10254
imp 10286 95
all 10287
imp 10288 95
= 10253 10284
imp 10290 95
all 10291
imp 10292 95
* 1600 118
* 1600 575
* 222 10295
+ 10294 10296
= 10260 10297
imp 10298 95
all 10299
imp 10300 95
+ 10297 0
= 10302 8
imp 10303 95
all 10304
imp 10305 95
= 10260 8
imp 10307 95
all 10308
imp 10309 95
imp 10306 10310
imp 10301 10311
* 1600 5838
* 1600 9960
+ 10314 0
= 10315 20
imp 10316 95
all 10317
imp 10318 95
= 10315 8
imp 10320 95
all 10321
imp 10322 95
imp 114 10323
imp 10319 10324
all 10325
* 1600 133
* 222 10327
+ 5583 10328
* 1600 10245
spec 131 10330 2537
spec 10326 10329 10331
spec 10312 10313 10332
= 10330 10329
= 10252 0
imp 10335 10310
spec 116 10330 2537
spec 10336 10329 10337
+ 133 133
+ 133 10339
+ 133 10340
+ 133 10341
+ 133 10342
+ 8 10343
+ 8 10344
+ 8 10345
= 0 10284
= 10284 0
+ 8 8
+ 8 10349
+ 10350 10343
+ 20 20
+ 20 10352
+ 258 258
+ 258 10354
+ 258 10355
+ 258 10356
+ 258 10357
+ 10353 10358
= 10359 0
+ 10349 10343
+ 8 10361
+ 10352 10358
+ 20 10363
= 10364 28
+ 10352 0
+ 20 28
= 10366 10367
+ 118 11
= 165 10369
all 10370
spec 26 8 2537
spec 10371 8 10372
spec 10368 10343 10373
refl 10362
law 10375
subst 10365 10361 10345 10374 10376
+ 10353 0
+ 20 10366
= 10378 10379
spec 10371 10349 10372
spec 10380 10343 10381
subst 10360 10362 10346 10377 10382
+ 10350 10328
+ 10353 10283
= 10385 10378
= 10283 0
* 1592 10340
* 1592 10355
= 10389 0
+ 10340 10340
+ 10355 10355
= 10392 0
+ 10339 10340
+ 133 10394
+ 10354 10355
+ 258 10396
= 10397 3260
+ 10354 0
+ 258 3260
= 10399 10400
+ 575 8
+ 10402 0
+ 575 11
= 10403 10404
all 10405
spec 26 133 2537
spec 10406 133 10407
spec 10401 10340 10408
refl 10395
law 10410
subst 10398 10394 10342 10409 10411
+ 10355 0
+ 258 10399
= 10413 10414
spec 10406 10339 10407
spec 10415 10340 10416
subst 10393 10395 10343 10412 10417
* 57 10340
+ 10419 10419
* 57 10355
+ 10421 10421
= 10422 0
+ 10340 10419
+ 10355 10421
= 10425 10413
= 10421 0
* 57 133
* 57 10339
+ 10428 10429
* 57 258
* 57 10354
+ 10431 10432
= 10433 0
+ 133 10429
+ 258 10432
= 10436 3260
= 10432 0
+ 10428 10428
+ 10431 10431
= 10440 0
+ 133 10428
+ 258 10431
= 10443 3260
spec 62 133 2537
refl 10442
law 10446
subst 10444 10428 133 10445 10447
+ 0 10431
= 10440 10449
refl 10439
law 10451
subst 10450 10428 133 10445 10452
subst 10441 10442 10339 10448 10453
* 57 3260
+ 10431 61
= 10455 10456
* 57 11
+ 224 61
= 10458 10459
all 10460
spec 80 57 2537
spec 10461 133 10462
spec 10457 133 10463
subst 10438 10439 10339 10454 10464
refl 10435
law 10466
subst 10437 10429 10339 10465 10467
+ 0 10432
= 10433 10469
refl 10430
law 10471
subst 10470 10428 133 10445 10472
subst 10434 10435 10340 10468 10473
spec 10457 10339 10463
subst 10427 10430 10340 10474 10475
refl 10424
law 10477
subst 10426 10419 10340 10476 10478
+ 0 10421
= 10422 10480
refl 10420
law 10482
subst 10481 10419 10340 10476 10483
subst 10423 10424 10391 10479 10484
* 1592 0
+ 61 61
= 10486 10487
+ 57 8
* 10489 0
+ 61 65
= 10490 10491
all 10492
spec 86 57 2537
spec 10493 57 10494
spec 10488 10340 10495
subst 10390 10420 10391 10485 10496
subst 10390 10391 10343 10418 10497
* 1592 10327
* 1592 2223
= 10500 10486
= 2223 0
+ 57 1592
* 10503 133
* 10503 258
= 10505 0
* 1592 133
+ 10428 10507
* 1592 258
+ 10431 10509
= 10510 0
+ 133 10507
+ 258 10509
= 10513 3260
= 10509 0
spec 10488 133 10495
subst 10515 10439 10339 10454 10516
refl 10512
law 10518
subst 10514 10507 10339 10517 10519
+ 0 10509
= 10510 10521
refl 10508
law 10523
subst 10522 10428 133 10445 10524
subst 10511 10512 10340 10520 10525
* 10503 0
+ 61 10486
= 10527 10528
spec 10493 1592 10494
spec 10529 133 10530
subst 10506 10508 10340 10526 10531
* 0 258
= 2223 10533
= 1600 0
+ 1592 57
+ 1592 0
+ 57 295
= 10537 10538
+ 10489 0
+ 57 11
= 10540 10541
all 10542
spec 26 57 2537
spec 10543 57 10544
spec 10539 57 10545
s 1592
= 0 10536
= 10536 0
+ 1592 1
s 10550
= 10551 199
add0 1592
law 10553
refl 10551
law 10555
subst 10552 10550 1592 10554 10556
addS 1592 1
law 10558
subst 10549 10551 10547 10557 10559
refl 10536
law 10561
subst 10548 10536 10547 10560 10562
= 1600 199
refl 1600
law 10565
subst 10564 222 1592 7962 10566
subst 10535 10547 10536 10563 10567
subst 10535 10536 10503 10546 10568
refl 10327
law 10570
subst 10534 1600 10503 10569 10571
subst 10502 10504 10340 10532 10572
refl 10499
law 10574
subst 10501 10327 10340 10573 10575
* 0 2223
= 10283 10577
refl 10328
law 10579
subst 10578 222 1592 7962 10580
subst 10387 10499 10388 10576 10581
subst 10387 10388 10343 10498 10582
refl 10384
law 10584
subst 10386 10328 10343 10583 10585
+ 0 10283
= 10284 10587
= 2334 0
* 10503 8
* 10503 20
= 10591 0
* 1592 8
+ 224 10593
* 57 20
* 1592 20
+ 10595 10596
= 10597 0
+ 8 10593
+ 20 10596
= 10600 28
= 10596 0
+ 224 224
+ 10595 10595
= 10604 0
+ 8 224
+ 20 10595
= 10607 28
spec 62 8 2537
refl 10606
law 10610
subst 10608 224 8 10609 10611
+ 0 10595
= 10604 10613
refl 10603
law 10615
subst 10614 224 8 10609 10616
subst 10605 10606 10349 10612 10617
spec 10488 8 10495
subst 10602 10603 10349 10618 10619
refl 10599
law 10621
subst 10601 10593 10349 10620 10622
+ 0 10596
= 10597 10624
refl 10594
law 10626
subst 10625 224 8 10609 10627
subst 10598 10599 10350 10623 10628
spec 10529 8 10530
subst 10592 10594 10350 10629 10630
* 0 20
= 2334 10632
refl 5583
law 10634
subst 10633 1600 10503 10569 10635
subst 10589 10590 10350 10631 10636
refl 10329
law 10638
subst 10588 5583 10350 10637 10639
subst 10348 10384 10351 10586 10640
subst 10348 10351 10346 10383 10641
subst 10347 10329 10346 10642 10639
+ 8 10339
* 10503 10644
+ 20 10354
* 10503 10646
= 10647 0
+ 8 10341
+ 8 10649
+ 10644 10650
+ 20 10356
+ 20 10652
+ 10646 10653
= 10654 0
+ 10339 10650
+ 8 10656
+ 10354 10653
+ 20 10658
= 10659 28
= 10658 0
+ 8 10342
+ 8 10662
+ 133 10663
+ 20 10357
+ 20 10665
+ 258 10666
= 10667 0
+ 133 10662
+ 8 10669
+ 258 10665
+ 20 10671
= 10672 28
+ 258 28
+ 20 3260
= 10674 10675
+ 575 0
+ 8 10677
= 10404 10678
all 10679
spec 37 133 2537
spec 10680 8 10681
spec 10676 10342 10682
refl 10670
law 10684
subst 10673 10669 10344 10683 10685
spec 10676 10662 10682
subst 10668 10670 10345 10686 10687
+ 133 10650
+ 133 10689
+ 258 10653
+ 258 10691
= 10692 3260
= 10691 0
+ 133 10649
+ 8 10695
+ 258 10652
+ 20 10697
= 10698 28
spec 10676 10341 10682
refl 10696
law 10701
subst 10699 10695 10662 10700 10702
spec 10676 10649 10682
subst 10694 10696 10663 10703 10704
refl 10690
law 10706
subst 10693 10689 10663 10705 10707
spec 10401 10650 10408
subst 10661 10690 10664 10708 10709
subst 10661 10664 10345 10688 10710
refl 10657
law 10712
subst 10660 10656 10345 10711 10713
+ 10646 0
+ 20 10399
= 10715 10716
spec 10371 10339 10372
spec 10717 10650 10718
subst 10655 10657 10346 10714 10719
* 57 10644
* 1592 10644
+ 10721 10722
* 57 10646
* 1592 10646
+ 10724 10725
= 10726 0
+ 10644 10722
+ 10646 10725
= 10729 10715
= 10725 0
+ 10644 10644
+ 10646 10646
= 10733 0
+ 10339 10644
+ 8 10735
+ 10354 10646
+ 20 10737
= 10738 28
= 10737 0
+ 8 10340
+ 133 10741
spec 10676 10340 10682
+ 133 10644
+ 133 10744
+ 258 10646
+ 258 10746
= 10747 3260
spec 10676 10339 10682
refl 10745
law 10750
subst 10748 10744 10741 10749 10751
spec 10401 10644 10408
subst 10740 10745 10742 10752 10753
subst 10740 10742 10649 10743 10754
refl 10736
law 10756
subst 10739 10735 10649 10755 10757
spec 10717 10644 10718
subst 10734 10736 10650 10758 10759
+ 10721 10721
+ 10724 10724
= 10762 0
+ 10644 10721
+ 10646 10724
= 10765 10715
= 10724 0
+ 224 10429
+ 10595 10432
= 10769 0
+ 8 10429
+ 20 10432
= 10772 28
refl 10771
law 10774
subst 10773 10429 10339 10465 10775
= 10769 10469
refl 10768
law 10778
subst 10777 224 8 10609 10779
subst 10770 10771 10644 10776 10780
* 57 28
+ 10595 61
= 10782 10783
spec 10461 8 10462
spec 10784 10339 10785
subst 10767 10768 10644 10781 10786
refl 10764
law 10788
subst 10766 10721 10644 10787 10789
+ 0 10724
= 10762 10791
refl 10761
law 10793
subst 10792 10721 10644 10787 10794
subst 10763 10764 10732 10790 10795
spec 10488 10644 10495
subst 10731 10761 10732 10796 10797
subst 10731 10732 10650 10760 10798
refl 10728
law 10800
subst 10730 10722 10650 10799 10801
+ 0 10725
= 10726 10803
refl 10723
law 10805
subst 10804 10721 10644 10787 10806
subst 10727 10728 10651 10802 10807
spec 10529 10644 10530
subst 10648 10723 10651 10808 10809
subst 10648 10651 10346 10720 10810
* 10503 10245
* 10503 9990
= 10813 10527
= 9990 28
= 9989 0
= 9989 10533
refl 10244
law 10818
subst 10817 222 1592 7962 10819
subst 10816 10507 10339 10517 10820
refl 10245
law 10822
subst 10815 10244 10339 10821 10823
refl 10812
law 10825
subst 10814 10245 10644 10824 10826
* 0 9990
= 10252 10828
refl 10330
law 10830
subst 10829 1600 10503 10569 10831
subst 10335 10812 10645 10827 10832
subst 10335 10645 10346 10811 10833
subst 10335 10346 10329 10643 10834
mp 10334 10338 10835
mp 10293 10333 10836
* 222 2225
+ 2225 10838
+ 10839 0
= 10840 10254
imp 10841 95
all 10842
imp 10843 95
= 10285 10839
imp 10845 95
all 10846
imp 10847 95
* 222 2895
+ 2895 10849
= 10302 10850
imp 10851 95
all 10852
imp 10853 95
+ 10850 0
= 10855 8
imp 10856 95
all 10857
imp 10858 95
imp 10859 10306
imp 10854 10860
* 222 7116
+ 10327 10862
+ 10863 0
= 10864 20
imp 10865 95
all 10866
imp 10867 95
= 10864 8
imp 10869 95
all 10870
imp 10871 95
imp 114 10872
imp 10868 10873
all 10874
* 222 5838
+ 5838 10876
spec 131 10329 2537
spec 10875 10877 10878
spec 10861 10313 10879
+ 10283 0
= 10881 10838
imp 10882 95
all 10883
imp 10884 95
+ 10294 0
= 10886 2895
imp 10887 95
all 10888
imp 10889 95
+ 10296 0
= 10891 8
imp 10892 95
all 10893
imp 10894 95
+ 2895 8
= 10302 10896
imp 10897 95
all 10898
imp 10899 95
imp 10895 10900
imp 10890 10901
+ 10327 0
= 10903 3110
imp 10904 95
all 10905
imp 10906 95
+ 10327 20
+ 10908 0
+ 3110 8
= 10909 10910
imp 10911 95
all 10912
imp 10913 95
imp 114 10914
imp 10907 10915
all 10916
= 2224 118
imp 10918 95
all 10919
imp 10920 95
+ 2223 20
+ 10922 0
= 10923 141
imp 10924 95
all 10925
imp 10926 95
imp 114 10927
imp 10921 10928
all 10929
all 10930
spec 150 5583 2537
spec 10931 5838 10932
spec 10917 10328 10933
spec 10902 10876 10934
mp 2339 10935 2537
all 2227
imp 10937 95
+ 10295 0
= 10939 8
imp 10940 95
all 10941
imp 10942 95
= 10891 1762
imp 10944 95
all 10945
imp 10946 95
imp 10943 10947
imp 7777 10948
spec 7790 10327 7804
spec 10949 5838 10950
mp 7777 10951 7807
imp 2212 197
+ 5583 0
= 10954 2895
imp 10955 95
imp 2222 10956
imp 10957 95
imp 10958 95
all 10959
imp 10960 95
imp 2218 10961
imp 10962 95
imp 10953 10963
imp 10964 95
all 10956
imp 10966 95
imp 10965 10967
= 2086 3110
imp 10969 95
imp 486 10970
imp 10971 95
imp 10972 95
all 10973
imp 10974 95
imp 304 10975
imp 10976 95
imp 2201 10977
imp 10978 95
all 10970
imp 10980 95
imp 10979 10981
all 10982
spec 2210 5838 2537
spec 10983 1600 10984
spec 10968 133 10985
mp 2236 10986 2537
mp 10938 10952 10987
mp 10885 10936 10988
mp 10848 10880 10989
= 10877 10313
= 10839 0
imp 10992 10859
spec 116 10877 2537
spec 10993 10313 10994
+ 582 582
+ 582 10996
+ 582 10997
+ 582 10998
+ 582 10999
= 0 10254
= 10254 0
* 10503 10996
+ 753 753
* 10503 11004
= 11005 0
+ 10996 10998
+ 11004 0
+ 753 2648
= 11008 11009
+ 786 8
+ 11011 0
+ 786 11
= 11012 11013
all 11014
spec 26 582 2537
spec 11015 582 11016
spec 11010 10998 11017
* 57 10996
* 1592 10996
+ 11019 11020
* 57 11004
* 1592 11004
+ 11022 11023
= 11024 0
+ 10996 11020
+ 11004 11023
= 11027 11008
= 11023 0
+ 10996 10996
spec 11010 10996 11017
+ 11019 11019
+ 11022 11022
= 11033 0
+ 10996 11019
+ 11004 11022
= 11036 11008
= 11022 0
* 57 582
+ 11039 11039
* 57 753
+ 11041 11041
= 11042 0
+ 582 11039
+ 753 11041
= 11045 2648
spec 62 582 2537
refl 11044
law 11048
subst 11046 11039 582 11047 11049
+ 0 11041
= 11042 11051
refl 11040
law 11053
subst 11052 11039 582 11047 11054
subst 11043 11044 10996 11050 11055
* 57 2648
+ 11041 61
= 11057 11058
spec 10461 582 10462
spec 11059 582 11060
subst 11038 11040 10996 11056 11061
refl 11035
law 11063
subst 11037 11019 10996 11062 11064
+ 0 11022
= 11033 11066
refl 11032
law 11068
subst 11067 11019 10996 11062 11069
subst 11034 11035 11030 11065 11070
spec 10488 10996 10495
subst 11029 11032 11030 11071 11072
subst 11029 11030 10998 11031 11073
refl 11026
law 11075
subst 11028 11020 10998 11074 11076
+ 0 11023
= 11024 11078
refl 11021
law 11080
subst 11079 11019 10996 11062 11081
subst 11025 11026 11007 11077 11082
spec 10529 10996 10530
subst 11006 11021 11007 11083 11084
subst 11006 11007 11000 11018 11085
* 10503 5838
* 10503 2225
= 11088 10527
= 2225 0
* 1592 582
* 1592 753
= 11092 0
spec 10488 582 10495
subst 11093 11040 10996 11056 11094
* 0 753
= 2225 11096
refl 5838
law 11098
subst 11097 222 1592 7962 11099
subst 11090 11091 10996 11095 11100
refl 11087
law 11102
subst 11089 5838 10996 11101 11103
* 0 2225
= 10254 11105
refl 10313
law 11107
subst 11106 1600 10503 10569 11108
subst 11002 11087 11003 11104 11109
subst 11002 11003 11000 11086 11110
subst 11001 10313 11000 11111 11108
+ 10996 10876
+ 11004 10838
= 11114 11008
= 10838 0
* 1592 5838
* 1592 2225
= 11118 10486
refl 11117
law 11120
subst 11119 5838 10996 11101 11121
= 10838 11105
refl 10876
law 11124
subst 11123 222 1592 7962 11125
subst 11116 11117 11020 11122 11126
subst 11116 11020 10998 11074 11127
refl 11113
law 11129
subst 11115 10876 10998 11128 11130
+ 0 10838
= 10839 11132
refl 10877
law 11134
subst 11133 5838 10996 11101 11135
subst 10992 11113 11007 11131 11136
subst 10992 11007 11000 11018 11137
subst 10992 11000 10313 11112 11138
mp 10991 10995 11139
mp 10844 10990 11140
mp 10289 10837 11141
mp 10258 10282 11142
mp 9995 10251 11143
= 175 2895
imp 11145 95
all 11146
imp 11147 95
imp 11148 1376
all 11149
all 11150
s 5838
* 11152 8
s 11153
= 1327 11154
imp 11155 95
all 11156
imp 11157 95
* 0 11154
+ 11159 575
= 20 11160
imp 11161 95
all 11162
imp 11163 95
imp 11164 95
imp 11158 11165
imp 11166 95
imp 11167 95
imp 11151 11168
imp 11169 95
imp 11170 95
imp 238 11171
imp 11172 95
imp 11173 95
all 11174
imp 11175 95
imp 11176 95
all 11177
imp 11178 95
= 175 3110
imp 11180 95
all 11181
imp 11182 95
imp 11183 1376
all 11184
all 11185
* 5820 8
s 11187
= 728 11188
imp 11189 95
all 11190
imp 11191 95
* 0 11188
+ 11193 118
= 20 11194
imp 11195 95
all 11196
imp 11197 95
imp 11198 95
imp 11192 11199
imp 11200 95
imp 11201 95
imp 11186 11202
imp 11203 95
imp 11204 95
imp 238 11205
imp 11206 95
imp 11207 95
all 11208
imp 11209 95
imp 11210 95
all 11211
imp 11212 95
= 1211 10017
imp 11214 95
all 11215
imp 11216 95
+ 10022 1209
= 20 11218
imp 11219 95
all 11220
imp 11221 95
imp 11222 95
imp 11217 11223
imp 11224 95
imp 11225 95
imp 10010 11226
imp 11227 95
imp 11228 95
imp 238 11229
imp 11230 95
imp 11231 95
all 11232
imp 11233 95
imp 11234 95
all 11235
imp 11236 95
imp 11213 11237
imp 1067 1376
all 11239
all 11240
imp 11241 1091
imp 11242 95
imp 11243 95
imp 238 11244
imp 11245 95
imp 11246 95
all 11247
imp 11248 95
imp 11249 95
all 11250
imp 11251 95
imp 2328 11252
all 11253
+ 786 575
= 175 11255
imp 11256 95
all 11257
imp 11258 95
imp 11259 1376
all 11260
all 11261
+ 582 133
s 11263
* 11264 8
s 11265
= 1073 11266
imp 11267 95
all 11268
imp 11269 95
* 0 11266
+ 11271 1071
= 20 11272
imp 11273 95
all 11274
imp 11275 95
imp 11276 95
imp 11270 11277
imp 11278 95
imp 11279 95
imp 11262 11280
imp 11281 95
imp 11282 95
imp 238 11283
imp 11284 95
imp 11285 95
all 11286
imp 11287 95
imp 11288 95
all 11289
imp 11290 95
imp 2328 11291
all 11292
all 11293
imp 10217 11294
all 11254
imp 2328 11296
all 11297
spec 1108 222 2537
spec 11298 8 11299
spec 11295 0 11300
mp 2328 11301 2537
spec 11254 10244 11302
spec 11238 118 11303
imp 1360 2252
all 11305
all 11306
= 728 1383
imp 11308 95
all 11309
imp 11310 95
+ 1388 118
= 20 11312
imp 11313 95
all 11314
imp 11315 95
imp 11316 95
imp 11311 11317
imp 11318 95
imp 11319 95
imp 11307 11320
imp 11321 95
imp 11322 95
imp 238 11323
imp 11324 95
imp 11325 95
all 11326
imp 11327 95
imp 11328 95
all 11329
imp 11330 95
imp 11331 11213
imp 746 2252
all 11333
all 11334
imp 11335 840
imp 11336 95
imp 11337 95
imp 238 11338
imp 11339 95
imp 11340 95
all 11341
imp 11342 95
imp 11343 95
all 11344
imp 11345 95
= 175 9996
imp 11347 95
all 11348
imp 11349 95
imp 11350 1376
all 11351
all 11352
s 10244
* 11354 8
s 11355
= 728 11356
imp 11357 95
all 11358
imp 11359 95
* 0 11356
+ 11361 118
= 20 11362
imp 11363 95
all 11364
imp 11365 95
imp 11366 95
imp 11360 11367
imp 11368 95
imp 11369 95
imp 11353 11370
imp 11371 95
imp 11372 95
imp 238 11373
imp 11374 95
imp 11375 95
all 11376
imp 11377 95
imp 11378 95
all 11379
imp 11380 95
imp 11346 11381
all 11382
imp 5579 1376
all 11384
all 11385
+ 1611 0
= 11387 5584
imp 11388 95
all 11389
imp 11390 95
+ 5589 1606
= 20 11392
imp 11393 95
all 11394
imp 11395 95
imp 11396 95
imp 11391 11397
imp 11398 95
imp 11399 95
imp 11386 11400
imp 11401 95
imp 11402 95
imp 238 11403
imp 11404 95
imp 11405 95
all 11406
imp 11407 95
imp 11408 95
all 11409
imp 11410 95
imp 11386 5598
imp 11412 95
imp 11413 95
imp 238 11414
imp 11415 95
imp 11416 95
all 11417
imp 11418 95
imp 11419 95
all 11420
imp 11421 95
imp 851 11381
all 11423
all 11424
imp 11422 11425
imp 1114 1376
all 11427
all 11428
imp 11429 1135
imp 11430 95
imp 11431 95
imp 238 11432
imp 11433 95
imp 11434 95
all 11435
imp 11436 95
imp 11437 95
all 11438
imp 11439 95
imp 851 11440
all 11441
all 11442
imp 2328 11443
all 11444
spec 1152 222 2537
spec 11445 222 11446
spec 11426 1606 11447
= 0 1606
refl 1606
law 11450
subst 11449 1606 1604 2537 11451
subst 4570 1604 1606 11452 4624
imp 4689 5555
imp 11454 95
imp 11455 95
imp 238 11456
imp 11457 95
imp 11458 95
all 11459
imp 11460 95
imp 11461 95
all 11462
imp 11463 95
imp 5460 278
all 11465
all 11466
imp 11467 5480
imp 11468 95
imp 11469 95
imp 238 11470
imp 11471 95
imp 11472 95
all 11473
imp 11474 95
imp 11475 95
all 11476
imp 11477 95
subst 11478 1594 222 4798 5803
subst 11464 1594 222 4798 11479
subst 11422 1604 1606 11453 11480
mp 11411 11448 11481
spec 11383 133 11482
spec 11332 118 11483
mp 2279 11484 2537
mp 11179 11304 11485
mp 9988 11144 11486
= 728 1330
imp 11488 95
all 11489
imp 11490 95
+ 1335 118
= 20 11492
imp 11493 95
all 11494
imp 11495 95
imp 11496 95
imp 11491 11497
imp 11498 95
imp 11499 95
imp 7088 11500
imp 11501 95
imp 11502 95
imp 238 11503
imp 11504 95
imp 11505 95
all 11506
imp 11507 95
imp 11508 95
all 11509
imp 11510 95
imp 11511 10077
spec 11383 582 11482
spec 11512 20 11513
mp 2314 11514 2537
mp 9948 11487 11515
mp 9814 9913 11516
intro 11517
intro 11518
intro 11519
intro 11520
intro 11521
intro 11522
gen 11523
gen 11524
gen 11525
gen 11526
gen 11527
gen 11528
gen 11529
gen 11530
mp 2359 9808 11531
intro 11532
imp 2114 95
all 11534
= 0 133
imp 2120 11536
= 2123 258
imp 11538 95
all 11539
imp 11540 95
imp 11541 95
imp 442 11542
imp 11543 95
imp 304 11544
imp 11545 95
imp 11537 11546
imp 11547 95
imp 11548 95
all 11549
imp 11550 95
spec 2138 20 2537
spec 11551 8 11552
all 2178
imp 11554 95
spec 2178 0 2537
= 118 1
imp 11557 2100
+ 1209 0
= 11559 258
imp 11560 95
imp 2152 11561
imp 11562 95
imp 11563 95
all 11564
imp 11565 95
imp 423 11566
imp 11567 95
imp 11558 11568
imp 11569 95
imp 11557 11536
* 133 0
+ 11572 8
= 11573 258
imp 11574 95
all 11575
imp 11576 95
imp 11577 95
imp 2176 11578
imp 11579 95
imp 423 11580
imp 11581 95
imp 11571 11582
imp 11583 95
imp 11584 2177
imp 11570 11585
imp 2213 2120
= 10 575
imp 11588 95
all 11589
imp 11590 95
* 258 20
+ 11592 0
= 11593 575
imp 11594 95
imp 11591 11595
imp 11596 95
imp 11597 95
all 11598
imp 11599 95
imp 2076 11600
imp 11601 95
imp 11587 11602
imp 11603 95
= 0 258
imp 2213 11605
* 258 0
+ 11607 8
= 11608 575
imp 11609 95
all 11610
imp 11611 95
imp 11612 95
imp 2152 11613
imp 11614 95
imp 2076 11615
imp 11616 95
imp 11606 11617
imp 11618 95
imp 11619 2155
imp 11604 11620
all 11621
= 1930 582
imp 11623 95
imp 2176 11624
imp 11625 95
imp 11626 95
all 11627
imp 11628 95
imp 556 11629
imp 11630 95
imp 2172 11631
imp 11632 95
= 0 575
imp 2100 11634
= 2103 582
imp 11636 95
all 11637
imp 11638 95
imp 11639 95
imp 486 11640
imp 11641 95
imp 556 11642
imp 11643 95
imp 11635 11644
imp 11645 95
= 2086 575
imp 11646 11647
imp 11633 11648
all 11649
all 11650
spec 2199 118 2537
spec 11651 20 11652
spec 11622 8 11653
spec 11586 0 11654
mp 2187 11655 2537
mp 2114 11656 2537
mp 2087 11556 11657
intro 11658
mp 11555 2537 11659
intro 11660
gen 11661
mp 11535 11553 11662
intro 11663
dne 11664
intro 11665
gen 11666
gen 11667
gen 11668
mp 2211 11533 11669
intro 11670
imp 2100 95
imp 11584 2180
imp 11570 11673
imp 423 11674
imp 11619 2158
imp 11604 11676
imp 2076 11677
all 11678
imp 11647 95
imp 486 11680
imp 11681 95
imp 11646 11682
imp 11633 11683
imp 556 11684
all 11685
all 11686
spec 2193 118 2537
spec 11687 20 11688
spec 11679 8 11689
spec 11675 0 11690
= 1 20
imp 11692 95
= 5 118
imp 11694 95
all 11695
imp 11696 95
= 1 0
imp 11698 95
imp 11699 308
imp 103 11700
spec 216 1 2537
spec 11701 20 11702
spec 103 20 2537
mp 11697 11703 11704
subst 197 1 20 2537 4529
mp 2100 2537 11706
intro 11707
mp 11693 11705 11708
mp 556 11691 11709
mp 2187 11710 2537
mp 2114 11711 2537
mp 2087 2537 2537
intro 11713
intro 11714
mp 2089 11712 11715
intro 11716
dne 11717
mp 2087 2537 11718
intro 11719
= 508 0
mp 2102 2537 2537
intro 11722
intro 11723
mp 2113 2537 11724
intro 11725
dne 11726
mp 2100 11727 2537
spec 6 0 2537
= 508 16
= 412 0
* 1 8
spec 55 8 2537
= 412 10632
refl 75
law 11735
subst 11734 20 1 2537 11736
subst 11731 11732 1 11733 11737
refl 2086
law 11739
subst 11730 75 1 11738 11740
subst 11721 5 0 11729 11741
subst 11721 0 118 11728 11742
mp 2087 2537 11743
intro 11744
mp 11672 11720 11745
intro 11746
dne 11747
intro 11748
intro 11749
gen 11750
gen 11751
gen 11752
gen 11753
mp 2200 11671 11754
intro 11755
mp 2184 2537 2537
intro 11757
intro 11758
mp 2186 2537 11759
intro 11760
dne 11761
mp 556 11762 2537
= 175 133
imp 11764 95
all 11765
imp 11766 95
= 508 133
imp 11768 95
imp 11767 11769
imp 11770 95
+ 11572 20
= 11772 258
imp 11773 95
all 11774
imp 11775 95
imp 11776 95
imp 11767 11777
imp 11778 95
imp 2143 11774
imp 11780 95
* 258 133
+ 11782 0
= 11783 575
imp 11784 95
imp 11591 11785
imp 11786 95
= 118 0
= 8 20
imp 11789 95
imp 11788 11790
+ 1209 8
= 11792 258
imp 11793 95
imp 574 11794
imp 11795 95
= 728 575
imp 11797 95
all 11798
imp 11799 95
+ 11782 20
= 11801 575
imp 11802 95
imp 11800 11803
imp 11804 95
* 258 8
+ 11806 0
= 11807 575
imp 11808 95
imp 11591 11809
imp 11810 95
= 133 8
imp 11812 2161
imp 11813 95
imp 11811 11814
imp 11805 11815
= 625 582
imp 11817 95
all 11818
imp 11819 95
* 575 258
+ 11821 118
= 11822 582
imp 11823 95
imp 11820 11824
imp 11825 95
= 10 582
imp 11827 95
all 11828
imp 11829 95
* 575 8
+ 11831 0
= 11832 582
imp 11833 95
imp 11830 11834
imp 11835 95
= 258 8
imp 11788 95
imp 11837 11838
imp 11839 95
imp 11836 11840
imp 11826 11841
all 11842
= 728 753
imp 11844 95
all 11845
imp 11846 95
* 582 575
+ 11848 20
= 11849 753
imp 11850 95
imp 11847 11851
imp 11852 95
= 10 753
imp 11854 95
all 11855
imp 11856 95
* 582 8
+ 11858 0
= 11859 753
imp 11860 95
imp 11857 11861
imp 11862 95
= 575 8
imp 11864 2161
imp 11865 95
imp 11863 11866
imp 11853 11867
all 11868
all 11869
= 728 786
imp 11871 95
all 11872
imp 11873 95
* 753 118
+ 11875 20
= 11876 786
imp 11877 95
imp 11874 11878
imp 11879 95
= 10 786
imp 11881 95
all 11882
imp 11883 95
* 753 8
+ 11885 0
= 11886 786
imp 11887 95
imp 11884 11888
imp 11889 95
imp 11890 2163
imp 11880 11891
all 11892
all 11893
all 11894
= 2144 1356
imp 11896 95
imp 2143 11897
imp 11898 95
= 2154 1356
imp 11900 95
imp 2152 11901
imp 11902 95
imp 11903 2163
imp 11899 11904
all 11905
all 11906
all 11907
all 11908
spec 2170 258 2537
spec 11909 133 11910
spec 11895 118 11911
spec 11870 8 11912
spec 11843 0 11913
spec 11816 20 11914
mp 11796 11915 2537
mp 11781 11916 2537
mp 11789 2537 2537
intro 11918
intro 11919
mp 11791 11917 11920
intro 11921
dne 11922
subst 11787 8 20 11923 2537
intro 11924
mp 2143 2537 2537
mp 11773 11926 2537
intro 11927
mp 11781 11925 11928
mp 2148 2537 11929
intro 11930
gen 11931
mp 11775 2537 11932
intro 11933
dne 11934
intro 11935
mp 11776 2537 2537
intro 11937
intro 11938
mp 11778 2537 11939
intro 11940
dne 11941
mp 11776 11936 11942
intro 11943
mp 11767 2537 2537
intro 11945
intro 11946
mp 11778 2537 11947
intro 11948
dne 11949
mp 11767 11944 11950
intro 11951
= 8 133
imp 11557 11953
imp 423 11779
imp 11955 95
imp 11954 11956
mp 11955 2537 2537
intro 11958
intro 11959
mp 11957 2537 11960
intro 11961
dne 11962
mp 423 11963 2537
mp 11779 11952 11964
intro 11965
mp 2177 2537 2537
intro 11967
intro 11968
mp 2179 2537 11969
intro 11970
dne 11971
mp 2177 11966 11972
intro 11973
mp 2176 2537 2537
intro 11975
intro 11976
mp 2179 2537 11977
intro 11978
dne 11979
mp 2176 11974 11980
intro 11981
mp 2180 11982 2537
mp 11771 2537 11983
intro 11984
gen 11985
mp 2182 11763 11986
intro 11987
dne 11988
intro 11989
intro 11990
intro 11991
gen 11992
gen 11993
gen 11994
gen 11995
mp 2194 11756 11996
intro 11997
= 258 199
imp 11999 95
all 12000
spec 401 133 2537
= 295 362
imp 12003 95
all 12004
imp 12005 95
= 295 624
imp 12007 95
all 12008
imp 12009 95
= 625 8
imp 12011 95
all 12012
imp 12013 95
imp 12014 308
imp 12010 12015
imp 114 308
imp 304 12017
all 12018
spec 131 57 2537
spec 12019 174 12020
spec 12016 133 12021
imp 103 299
spec 181 1 2537
spec 12023 20 12024
mp 11697 12025 11704
mp 12006 12022 12026
intro 11926
intro 12028
mp 2147 2537 12029
intro 12030
dne 12031
mp 2143 12027 12032
mp 2076 12002 12033
= 133 20
imp 2159 95
imp 12035 12036
imp 12037 95
= 625 9
imp 12039 95
all 12040
imp 12041 95
* 199 133
+ 12043 118
= 12044 575
imp 12045 95
imp 12042 12046
imp 12047 95
* 199 20
+ 12049 8
= 12050 575
imp 12051 95
imp 179 12052
imp 12053 95
= 119 258
imp 12055 95
all 12056
imp 12057 95
= 10677 8
imp 12059 95
all 12060
imp 12061 95
= 11 575
imp 12063 95
all 12064
imp 12065 95
= 258 0
imp 12066 12067
imp 12062 12068
spec 220 133 2537
spec 12069 20 12070
= 728 174
imp 12072 95
all 12073
imp 12074 95
* 9 118
+ 12076 20
= 12077 582
+ 64 133
= 12079 582
imp 12080 427
imp 12078 12081
imp 12075 12082
= 625 362
imp 12084 95
all 12085
imp 12086 95
* 174 8
+ 12088 118
= 12089 753
* 174 0
+ 12091 258
= 12092 753
imp 12093 210
imp 12090 12094
imp 12087 12095
all 12096
= 1380 624
imp 12098 95
all 12099
imp 12100 95
+ 4690 133
= 12102 786
= 650 786
imp 12104 210
imp 12103 12105
imp 12101 12106
all 12107
all 12108
= 632 1356
= 635 1356
imp 12111 210
imp 12110 12112
imp 630 12113
all 12114
all 12115
all 12116
= 632 1301
= 635 1301
imp 12119 210
imp 12118 12120
imp 630 12121
all 12122
all 12123
all 12124
all 12125
spec 644 575 2537
spec 12126 0 12127
spec 12117 8 12128
spec 12109 118 12129
spec 12097 20 12130
spec 12083 133 12131
mp 179 12132 2537
mp 12051 12133 2537
mp 12045 12134 2537
mp 3264 12071 12135
= 1380 174
imp 12137 95
all 12138
imp 12139 95
* 9 258
+ 12141 133
= 12142 582
+ 64 20
= 12144 582
imp 12145 12066
imp 12143 12146
imp 12140 12147
= 1327 362
imp 12149 95
all 12150
imp 12151 95
+ 12088 258
= 12153 753
+ 12091 118
= 12155 753
imp 12156 210
imp 12154 12157
imp 12152 12158
all 12159
= 2777 624
imp 12161 95
all 12162
imp 12163 95
+ 4690 575
= 12165 786
imp 12166 12105
imp 12164 12167
all 12168
all 12169
spec 12117 118 12128
spec 12170 8 12171
spec 12160 133 12172
spec 12148 20 12173
mp 12042 12174 2537
mp 12045 12175 2537
mp 12051 12176 2537
mp 12058 12136 12177
mp 12035 2537 12178
+ 12043 8
= 12044 12180
+ 0 133
= 12182 45
imp 12183 12035
+ 0 258
= 12185 16
imp 12186 11837
all 12187
spec 49 118 2537
spec 12188 8 12189
spec 12184 12043 12190
= 12142 0
= 12077 12144
refl 133
law 12194
subst 11605 133 20 12178 12195
refl 12050
law 12197
subst 12193 20 133 12196 12198
= 0 12077
subst 12200 12050 575 2537 12198
subst 4465 12050 12180 12199 12201
subst 12192 575 12180 12202 2537
mp 12181 12191 12203
mp 2159 12179 12204
intro 12205
intro 12206
mp 12051 2537 2537
intro 12208
intro 12209
mp 12053 2537 12210
intro 12211
dne 12212
mp 12051 12207 12213
intro 12214
mp 179 2537 2537
intro 12216
intro 12217
mp 12053 2537 12218
intro 12219
dne 12220
mp 179 12215 12221
intro 12222
= 728 8
imp 12224 95
all 12225
imp 12226 95
+ 1021 20
= 12228 582
imp 12229 95
imp 12227 12230
imp 12231 95
subst 12232 258 199 2537 2537
mp 12054 12223 12233
intro 12234
mp 12045 2537 2537
intro 12236
intro 12237
mp 12047 2537 12238
intro 12239
dne 12240
mp 12045 12235 12241
intro 12242
mp 12042 2537 2537
intro 12244
intro 12245
mp 12047 2537 12246
intro 12247
dne 12248
mp 12042 12243 12249
intro 12250
= 1380 8
imp 12252 95
all 12253
imp 12254 95
+ 10533 133
= 12256 582
imp 12257 95
imp 12255 12258
imp 12259 95
subst 12260 258 199 2537 2537
mp 12048 12251 12261
mp 12038 2537 12262
intro 12263
gen 12264
mp 12001 12034 12265
intro 12266
dne 12267
intro 12268
intro 12269
gen 12270
gen 12271
gen 12272
gen 12273
gen 12274
gen 12275
mp 2171 11998 12276
intro 12277
= 2086 133
imp 12279 95
imp 486 12280
imp 12281 95
imp 12282 95
all 12283
imp 12284 95
imp 12285 95
all 12286
imp 12287 95
imp 308 12288
spec 2098 8 2537
spec 12289 0 12290
spec 11701 0 11702
spec 103 0 2537
mp 103 12292 12293
subst 197 1 0 2537 4529
mp 197 2537 12295
intro 12296
mp 11699 12294 12297
mp 308 12291 12298
imp 11535 95
imp 11584 95
all 12301
imp 12302 95
spec 12301 0 2537
imp 2180 11584
imp 2158 11619
all 12306
imp 11682 11646
all 12308
all 12309
spec 2118 118 2537
spec 12310 20 12311
spec 12307 8 12312
spec 12305 0 12313
mp 2090 12314 2537
mp 2114 12304 12315
intro 12316
mp 12303 2537 12317
intro 12318
gen 12319
mp 2092 2537 12320
intro 12321
dne 12322
mp 12300 2537 12323
intro 12324
gen 12325
mp 2095 12299 12326
intro 12327
dne 12328
mp 2137 2537 12329
intro 12330
= 8 8
imp 197 12332
+ 65 20
= 12334 20
imp 12335 95
all 12336
imp 12337 95
imp 12338 95
imp 192 12339
imp 12340 95
imp 308 12341
imp 12342 95
imp 12333 12343
imp 12344 95
spec 2135 8 2537
refl 8
law 12347
intro 12348
mp 12333 2537 12349
imp 308 11699
spec 195 1 2537
spec 12351 0 12352
mp 308 12353 2537
= 0 8
refl 0
law 12356
subst 12355 0 1 2537 12357
mp 11698 12354 12358
intro 12359
dne 12360
intro 12361
mp 12342 12350 12362
intro 12363
mp 12345 12346 12364
intro 12365
mp 2137 2537 12366
intro 12367
mp 198 12331 12368
intro 12369
dne 12370
gen 12371
gen 12372
mp 2139 12278 12373
intro 12374
spec 12351 20 12352
= 295 174
imp 12377 95
all 12378
imp 12379 95
imp 192 308
imp 12380 12381
spec 12019 199 12020
spec 12382 20 12383
spec 12023 0 12024
mp 103 12385 12293
mp 299 12384 12386
mp 486 2537 2537
intro 12388
intro 12389
mp 2089 2537 12390
intro 12391
dne 12392
mp 486 12387 12393
mp 556 12376 12394
refl 20
law 12396
subst 2101 20 1 2537 12397
mp 11692 12395 12398
intro 12399
dne 12400
intro 12401
mp 2102 2537 12402
mp 486 2537 12393
spec 2105 8 2537
mp 2089 2537 11715
intro 12406
dne 12407
mp 2087 12405 12408
intro 12409
mp 2107 12404 12410
intro 12411
intro 12412
mp 2111 12403 12413
intro 12414
intro 12415
gen 12416
gen 12417
gen 12418
gen 12419
mp 2119 12375 12420
intro 12421
spec 401 0 2537
mp 308 12423 2537
+ 154 0
= 12425 133
imp 12426 95
imp 2176 12427
imp 12428 95
imp 12429 95
all 12430
imp 12431 95
imp 12432 95
all 12433
imp 12434 95
= 2086 258
imp 12436 95
imp 486 12437
imp 12438 95
imp 12439 95
all 12440
imp 12441 95
imp 12442 95
all 12443
imp 12444 95
subst 2121 8 199 2537 12348
= 10 174
imp 12447 95
all 12448
imp 12449 95
+ 12091 8
= 12451 133
imp 12452 95
all 12453
imp 12454 95
imp 12455 95
imp 12450 12456
imp 12457 95
imp 12458 95
all 12459
spec 379 0 2537
spec 378 20 12461
= 10 624
imp 12463 95
all 12464
imp 12465 95
+ 4690 0
= 12467 258
imp 12468 95
imp 12466 12469
imp 12470 95
imp 12471 95
all 12472
imp 12473 95
imp 12474 95
all 12475
imp 12476 95
= 10 626
imp 12478 95
all 12479
imp 12480 95
+ 631 0
= 12482 575
imp 12483 95
imp 12481 12484
imp 12485 95
imp 12486 95
all 12487
imp 12488 95
imp 12489 95
all 12490
imp 12491 95
spec 12490 0 2537
imp 649 12453
imp 12494 95
spec 12472 8 2537
mp 649 2537 2537
mp 12452 12497 2537
intro 12498
mp 12495 12496 12499
intro 12500
mp 12474 12493 12501
intro 12502
mp 12492 2537 12503
intro 12504
gen 12505
mp 12454 2537 12506
intro 12507
dne 12508
intro 12509
mp 12455 2537 2537
intro 12511
intro 12512
mp 12457 2537 12513
intro 12514
dne 12515
mp 12455 12510 12516
intro 12517
mp 12450 2537 2537
intro 12519
intro 12520
mp 12457 2537 12521
intro 12522
dne 12523
mp 12450 12518 12524
intro 12525
mp 12458 12526 2537
mp 12477 2537 12527
intro 12528
gen 12529
mp 12460 12462 12530
intro 12531
dne 12532
subst 12445 199 8 12446 12533
mp 12435 2537 12534
intro 12535
gen 12536
mp 202 12424 12537
intro 12538
dne 12539
intro 12540
gen 12541
gen 12542
mp 2099 12422 12543
intro 12544
= 317 8
imp 12546 95
all 12547
imp 12548 95
imp 198 127
imp 12549 12550
spec 1996 8 2537
spec 12551 0 12552
= 3260 133
imp 12554 95
all 12555
imp 12556 95
* 8 1356
s 12558
+ 12559 0
= 12560 264
imp 12561 95
all 12562
imp 12563 95
+ 269 12558
= 133 12565
imp 12566 95
all 12567
imp 12568 95
imp 12569 95
imp 12564 12570
imp 12571 95
imp 257 12572
imp 1454 12573
all 12574
all 12575
= 1380 1460
imp 12577 95
all 12578
imp 12579 95
+ 1465 258
= 20 12581
imp 12582 95
all 12583
imp 12584 95
imp 12585 95
imp 12580 12586
imp 12587 95
imp 12588 95
imp 12576 12589
imp 12590 95
imp 12591 95
imp 238 12592
imp 12593 95
imp 12594 95
all 12595
imp 12596 95
imp 12597 95
all 12598
imp 12599 95
imp 2018 12573
all 12601
all 12602
= 728 2023
imp 12604 95
all 12605
imp 12606 95
+ 2028 118
= 20 12608
imp 12609 95
all 12610
imp 12611 95
imp 12612 95
imp 12607 12613
imp 12614 95
imp 12615 95
imp 12603 12616
imp 12617 95
imp 12618 95
imp 238 12619
imp 12620 95
imp 12621 95
all 12622
imp 12623 95
imp 12624 95
all 12625
imp 12626 95
imp 12627 12549
imp 12600 12628
imp 12557 12629
= 10677 258
imp 12631 95
all 12632
imp 12633 95
* 8 1301
s 12635
+ 12636 0
= 12637 264
imp 12638 95
all 12639
imp 12640 95
+ 269 12635
= 133 12642
imp 12643 95
all 12644
imp 12645 95
imp 12646 95
imp 12641 12647
imp 12648 95
imp 257 12649
imp 1360 12650
all 12651
all 12652
= 625 1383
imp 12654 95
all 12655
imp 12656 95
+ 1388 133
= 20 12658
imp 12659 95
all 12660
imp 12661 95
imp 12662 95
imp 12657 12663
imp 12664 95
imp 12665 95
imp 12653 12666
imp 12667 95
imp 12668 95
imp 238 12669
imp 12670 95
imp 12671 95
all 12672
imp 12673 95
imp 12674 95
all 12675
imp 12676 95
imp 1454 12650
all 12678
all 12679
imp 12680 1474
imp 12681 95
imp 12682 95
imp 238 12683
imp 12684 95
imp 12685 95
all 12686
imp 12687 95
imp 12688 95
all 12689
imp 12690 95
imp 12691 1993
imp 12677 12692
imp 12634 12693
all 12694
+ 582 0
= 12696 118
imp 12697 95
all 12698
imp 12699 95
* 8 1492
s 12701
+ 12702 0
= 12703 264
imp 12704 95
all 12705
imp 12706 95
+ 269 12701
= 133 12708
imp 12709 95
all 12710
imp 12711 95
imp 12712 95
imp 12707 12713
imp 12714 95
imp 257 12715
imp 1412 12716
all 12717
all 12718
imp 12719 1432
imp 12720 95
imp 12721 95
imp 238 12722
imp 12723 95
imp 12724 95
all 12725
imp 12726 95
imp 12727 95
all 12728
imp 12729 95
imp 974 12716
all 12731
all 12732
imp 12733 1009
imp 12734 95
imp 12735 95
imp 238 12736
imp 12737 95
imp 12738 95
all 12739
imp 12740 95
imp 12741 95
all 12742
imp 12743 95
imp 12744 1993
imp 12730 12745
imp 12700 12746
all 12747
all 12748
* 8 1269
s 12750
+ 12751 0
= 12752 264
imp 12753 95
all 12754
imp 12755 95
+ 269 12750
= 133 12757
imp 12758 95
all 12759
imp 12760 95
imp 12761 95
imp 12756 12762
imp 12763 95
imp 257 12764
imp 2018 12765
all 12766
all 12767
imp 12768 2037
imp 12769 95
imp 12770 95
imp 238 12771
imp 12772 95
imp 12773 95
all 12774
imp 12775 95
imp 12776 95
all 12777
imp 12778 95
imp 974 12765
all 12780
all 12781
imp 12782 1009
imp 12783 95
imp 12784 95
imp 238 12785
imp 12786 95
imp 12787 95
all 12788
imp 12789 95
imp 12790 95
all 12791
imp 12792 95
imp 12793 1993
imp 12779 12794
imp 138 12795
all 12796
all 12797
all 12798
spec 2066 133 2537
spec 12799 118 12800
spec 12749 20 12801
spec 12695 8 12802
spec 12630 0 12803
mp 138 12804 2537
mp 2048 12805 2537
mp 2059 12806 2537
mp 1993 12553 12807
imp 12627 308
imp 746 12650
all 12810
all 12811
imp 12812 840
imp 12813 95
imp 12814 95
imp 238 12815
imp 12816 95
imp 12817 95
all 12818
imp 12819 95
imp 12820 95
all 12821
imp 12822 95
imp 12823 308
all 12824
spec 2071 133 2537
mp 2076 12826 2537
spec 12825 20 12827
spec 12809 0 12828
mp 2059 12829 2537
mp 308 12353 12830
mp 11698 12831 12358
intro 12832
mp 198 12808 12833
intro 12834
intro 12835
intro 12836
intro 12837
gen 12838
gen 12839
gen 12840
gen 12841
gen 12842
mp 2085 12545 12843
intro 12844
imp 970 308
all 12846
imp 2069 12847
all 12848
imp 942 308
all 12850
ind 2069
imp 242 836
all 12853
all 12854
imp 12855 931
imp 12856 95
imp 12857 95
imp 238 12858
imp 12859 95
imp 12860 95
all 12861
imp 12862 95
imp 12863 95
all 12864
imp 12865 95
imp 12866 943
spec 945 8 2537
spec 12867 0 12868
mp 942 12869 2537
subst 12355 0 57 12870 12357
spec 98 57 2537
subst 308 57 0 12871 12872
intro 12873
gen 12874
mp 12851 12852 12875
= 175 1458
imp 12877 95
all 12878
imp 12879 95
imp 12880 990
all 12881
all 12882
s 626
* 12884 8
s 12885
= 728 12886
imp 12887 95
all 12888
imp 12889 95
* 0 12886
+ 12891 118
= 20 12892
imp 12893 95
all 12894
imp 12895 95
imp 12896 95
imp 12890 12897
imp 12898 95
imp 12899 95
imp 12883 12900
imp 12901 95
imp 12902 95
imp 238 12903
imp 12904 95
imp 12905 95
all 12906
imp 12907 95
imp 12908 95
all 12909
imp 12910 95
imp 2021 12616
imp 12912 95
imp 12913 95
imp 238 12914
imp 12915 95
imp 12916 95
all 12917
imp 12918 95
imp 12919 95
all 12920
imp 12921 95
* 0 133
= 8 12923
imp 12924 95
imp 12922 12925
imp 12926 95
imp 12927 95
all 12928
imp 12929 95
imp 12911 12930
imp 856 1048
all 12932
all 12933
imp 12934 959
imp 12935 95
imp 12936 95
imp 238 12937
imp 12938 95
imp 12939 95
all 12940
imp 12941 95
imp 12942 95
all 12943
imp 12944 95
imp 974 12573
all 12946
all 12947
imp 12948 1009
imp 12949 95
imp 12950 95
imp 238 12951
imp 12952 95
imp 12953 95
all 12954
imp 12955 95
imp 12956 95
all 12957
imp 12958 95
= 8 10533
imp 12960 95
imp 12959 12961
imp 12962 95
imp 12963 95
all 12964
imp 12965 95
imp 12945 12966
all 12967
spec 1031 20 2537
spec 12968 8 12969
spec 12931 0 12970
mp 970 12971 2537
mp 1022 2537 2537
intro 12973
intro 12974
mp 1024 2537 12975
intro 12976
dne 12977
subst 2121 8 1021 12978 12348
spec 315 0 2537
spec 314 118 12980
imp 12922 308
spec 12982 0 2537
mp 1020 2537 2537
intro 12984
intro 12985
mp 1024 2537 12986
intro 12987
dne 12988
mp 1020 12983 12989
mp 308 12981 12990
mp 423 12991 2537
subst 308 1021 8 12979 12992
mp 304 2537 12993
intro 12994
gen 12995
mp 1027 12972 12996
intro 12997
dne 12998
intro 12999
gen 13000
intro 13001
gen 13002
mp 12849 12876 13003
intro 13004
gen 13005
mp 2072 12845 13006
intro 13007
imp 12823 95
all 13009
imp 746 12716
all 13011
all 13012
imp 13013 840
imp 13014 95
imp 13015 95
imp 238 13016
imp 13017 95
imp 13018 95
all 13019
imp 13020 95
imp 13021 95
all 13022
imp 13023 95
imp 13024 95
all 13025
imp 13026 95
spec 898 258 2537
spec 13027 0 13028
= 11572 118
imp 13030 95
all 13031
imp 13032 95
= 11607 8
imp 13034 95
all 13035
imp 13036 95
imp 12680 12589
imp 13038 95
imp 13039 95
imp 238 13040
imp 13041 95
imp 13042 95
all 13043
imp 13044 95
imp 13045 95
all 13046
imp 13047 95
* 575 118
s 13049
+ 13050 0
= 13051 1460
imp 13052 95
all 13053
imp 13054 95
+ 1465 13049
= 20 13056
imp 13057 95
all 13058
imp 13059 95
imp 13060 95
imp 13055 13061
imp 13062 95
imp 13063 95
imp 12680 13064
imp 13065 95
imp 13066 95
imp 238 13067
imp 13068 95
imp 13069 95
all 13070
imp 13071 95
imp 13072 95
all 13073
imp 13074 95
imp 1360 12716
all 13076
all 13077
s 2540
+ 13079 0
= 13080 1383
imp 13081 95
all 13082
imp 13083 95
+ 1388 2540
= 20 13085
imp 13086 95
all 13087
imp 13088 95
imp 13089 95
imp 13084 13090
imp 13091 95
imp 13092 95
imp 13078 13093
imp 13094 95
imp 13095 95
imp 238 13096
imp 13097 95
imp 13098 95
all 13099
imp 13100 95
imp 13101 95
all 13102
imp 13103 95
imp 13078 11320
imp 13105 95
imp 13106 95
imp 238 13107
imp 13108 95
imp 13109 95
all 13110
imp 13111 95
imp 13112 95
all 13113
imp 13114 95
= 2153 0
imp 13115 13116
imp 13104 13117
imp 1412 12765
all 13119
all 13120
imp 13121 1432
imp 13122 95
imp 13123 95
imp 238 13124
imp 13125 95
imp 13126 95
all 13127
imp 13128 95
imp 13129 95
all 13130
imp 13131 95
= 728 1418
imp 13133 95
all 13134
imp 13135 95
+ 1423 118
= 20 13137
imp 13138 95
all 13139
imp 13140 95
imp 13141 95
imp 13136 13142
imp 13143 95
imp 13144 95
imp 13121 13145
imp 13146 95
imp 13147 95
imp 238 13148
imp 13149 95
imp 13150 95
all 13151
imp 13152 95
imp 13153 95
all 13154
imp 13155 95
imp 13156 110
imp 13132 13157
all 13158
imp 974 1323
all 13160
all 13161
imp 13162 1169
imp 13163 95
imp 13164 95
imp 238 13165
imp 13166 95
imp 13167 95
all 13168
imp 13169 95
imp 13170 95
all 13171
imp 13172 95
imp 13162 1009
imp 13174 95
imp 13175 95
imp 238 13176
imp 13177 95
imp 13178 95
all 13179
imp 13180 95
imp 13181 95
all 13182
imp 13183 95
imp 13184 110
imp 13173 13185
all 13186
all 13187
spec 2013 575 2537
spec 13188 133 13189
spec 13159 317 13190
spec 13118 20 13191
imp 574 12716
all 13193
all 13194
= 13080 4691
imp 13196 95
all 13197
imp 13198 95
+ 4696 2540
= 20 13200
imp 13201 95
all 13202
imp 13203 95
imp 13204 95
imp 13199 13205
imp 13206 95
imp 13207 95
imp 13195 13208
imp 13209 95
imp 13210 95
imp 238 13211
imp 13212 95
imp 13213 95
all 13214
imp 13215 95
imp 13216 95
all 13217
imp 13218 95
+ 1301 582
= 175 13220
imp 13221 95
all 13222
imp 13223 95
imp 13224 12716
all 13225
all 13226
* 582 118
s 13228
+ 13229 0
+ 786 258
s 13231
* 13232 8
s 13233
= 13230 13234
imp 13235 95
all 13236
imp 13237 95
* 0 13234
+ 13239 13228
= 20 13240
imp 13241 95
all 13242
imp 13243 95
imp 13244 95
imp 13238 13245
imp 13246 95
imp 13247 95
imp 13227 13248
imp 13249 95
imp 13250 95
imp 238 13251
imp 13252 95
imp 13253 95
all 13254
imp 13255 95
imp 13256 95
all 13257
imp 13258 95
imp 12744 13259
imp 746 12765
all 13261
all 13262
imp 13263 840
imp 13264 95
imp 13265 95
imp 238 13266
imp 13267 95
imp 13268 95
all 13269
imp 13270 95
imp 13271 95
all 13272
imp 13273 95
+ 1492 575
= 175 13275
imp 13276 95
all 13277
imp 13278 95
imp 13279 12765
all 13280
all 13281
s 11875
+ 13283 0
+ 1356 133
s 13285
* 13286 8
s 13287
= 13284 13288
imp 13289 95
all 13290
imp 13291 95
* 0 13288
+ 13293 11875
= 20 13294
imp 13295 95
all 13296
imp 13297 95
imp 13298 95
imp 13292 13299
imp 13300 95
imp 13301 95
imp 13282 13302
imp 13303 95
imp 13304 95
imp 238 13305
imp 13306 95
imp 13307 95
all 13308
imp 13309 95
imp 13310 95
all 13311
imp 13312 95
imp 13274 13313
all 13314
= 1327 1383
imp 13316 95
all 13317
imp 13318 95
+ 1388 575
= 20 13320
imp 13321 95
all 13322
imp 13323 95
imp 13324 95
imp 13319 13325
imp 13326 95
imp 13327 95
imp 12653 13328
imp 13329 95
imp 13330 95
imp 238 13331
imp 13332 95
imp 13333 95
all 13334
imp 13335 95
imp 13336 95
all 13337
imp 13338 95
imp 12719 13145
imp 13340 95
imp 13341 95
imp 238 13342
imp 13343 95
imp 13344 95
all 13345
imp 13346 95
imp 13347 95
all 13348
imp 13349 95
imp 746 1323
all 13351
all 13352
imp 13353 840
imp 13354 95
imp 13355 95
imp 238 13356
imp 13357 95
imp 13358 95
all 13359
imp 13360 95
imp 13361 95
all 13362
imp 13363 95
+ 1269 575
= 175 13365
imp 13366 95
all 13367
imp 13368 95
imp 13369 1323
all 13370
all 13371
+ 1301 133
s 13373
* 13374 8
s 13375
= 1073 13376
imp 13377 95
all 13378
imp 13379 95
* 0 13376
+ 13381 1071
= 20 13382
imp 13383 95
all 13384
imp 13385 95
imp 13386 95
imp 13380 13387
imp 13388 95
imp 13389 95
imp 13372 13390
imp 13391 95
imp 13392 95
imp 238 13393
imp 13394 95
imp 13395 95
all 13396
imp 13397 95
imp 13398 95
all 13399
imp 13400 95
imp 13364 13401
all 13402
all 13403
imp 13350 13404
* 8 1504
s 13406
+ 13407 0
= 13408 264
imp 13409 95
all 13410
imp 13411 95
+ 269 13406
= 133 13413
imp 13414 95
all 13415
imp 13416 95
imp 13417 95
imp 13412 13418
imp 13419 95
imp 257 13420
imp 746 13421
all 13422
all 13423
imp 13424 840
imp 13425 95
imp 13426 95
imp 238 13427
imp 13428 95
imp 13429 95
all 13430
imp 13431 95
imp 13432 95
all 13433
imp 13434 95
imp 1067 13421
all 13436
all 13437
imp 13438 1091
imp 13439 95
imp 13440 95
imp 238 13441
imp 13442 95
imp 13443 95
all 13444
imp 13445 95
imp 13446 95
all 13447
imp 13448 95
imp 13435 13449
all 13450
all 13451
imp 13274 13452
all 13453
spec 1108 575 2537
spec 13454 258 13455
spec 13405 118 13456
mp 13339 13457 2537
spec 13315 8 13458
spec 13260 0 13459
mp 12823 13460 2537
subst 13219 538 133 2537 13461
mp 13075 13192 13462
mp 13048 13463 2537
= 317 317
= 11572 2153
imp 13466 95
spec 13467 0 2537
refl 317
law 13469
mp 13465 13468 13470
intro 13471
subst 13037 317 20 13464 13472
mp 13033 2537 13473
intro 13474
gen 13475
mp 13010 13029 13476
intro 13477
dne 13478
mp 321 2537 13479
intro 13480
gen 13481
mp 137 2537 13482
intro 13483
dne 13484
intro 13485
intro 13486
intro 13487
gen 13488
gen 13489
gen 13490
gen 13491
gen 13492
mp 2067 13008 13493
intro 13494
= 625 12886
imp 13496 95
all 13497
imp 13498 95
+ 12891 133
= 20 13500
imp 13501 95
all 13502
imp 13503 95
imp 13504 95
imp 13499 13505
imp 13506 95
imp 13507 95
imp 12883 13508
imp 13509 95
imp 13510 95
imp 238 13511
imp 13512 95
imp 13513 95
all 13514
imp 13515 95
imp 13516 95
all 13517
imp 13518 95
imp 12911 110
imp 13519 13520
all 13521
all 13522
imp 2012 13523
all 13524
= 625 225
imp 13526 95
all 13527
imp 13528 95
+ 230 133
= 20 13530
imp 13531 95
all 13532
imp 13533 95
imp 13534 95
imp 13529 13535
imp 13536 95
imp 13537 95
imp 12855 13538
imp 13539 95
imp 13540 95
imp 238 13541
imp 13542 95
imp 13543 95
all 13544
imp 13545 95
imp 13546 95
all 13547
imp 13548 95
imp 12866 110
imp 13549 13550
all 13551
all 13552
ind 2012
imp 242 990
all 13555
all 13556
imp 13557 931
imp 13558 95
imp 13559 95
imp 238 13560
imp 13561 95
imp 13562 95
all 13563
imp 13564 95
imp 13565 95
all 13566
imp 13567 95
imp 13568 943
spec 945 20 2537
spec 13569 0 13570
mp 12866 13571 2537
subst 12355 0 57 13572 12357
spec 13569 8 13570
mp 13549 13574 2537
subst 2160 57 0 13573 13575
intro 13576
intro 13577
gen 13578
gen 13579
mp 13553 13554 13580
= 20 12923
imp 13582 95
imp 12922 13583
imp 13584 95
imp 13585 95
all 13586
= 175 1381
imp 13588 95
all 13589
imp 13590 95
imp 13591 1048
all 13592
all 13593
s 852
* 13595 8
s 13596
= 728 13597
imp 13598 95
all 13599
imp 13600 95
* 0 13597
+ 13602 118
= 20 13603
imp 13604 95
all 13605
imp 13606 95
imp 13607 95
imp 13601 13608
imp 13609 95
imp 13610 95
imp 13594 13611
imp 13612 95
imp 13613 95
imp 238 13614
imp 13615 95
imp 13616 95
all 13617
imp 13618 95
imp 13619 95
all 13620
imp 13621 95
imp 12576 1474
imp 13623 95
imp 13624 95
imp 238 13625
imp 13626 95
imp 13627 95
all 13628
imp 13629 95
imp 13630 95
all 13631
imp 13632 95
imp 13633 12961
imp 13634 95
imp 13635 95
all 13636
imp 13637 95
imp 13622 13638
imp 856 12573
all 13640
all 13641
imp 13642 959
imp 13643 95
imp 13644 95
imp 238 13645
imp 13646 95
imp 13647 95
all 13648
imp 13649 95
imp 13650 95
all 13651
imp 13652 95
imp 974 12650
all 13654
all 13655
imp 13656 1009
imp 13657 95
imp 13658 95
imp 238 13659
imp 13660 95
imp 13661 95
all 13662
imp 13663 95
imp 13664 95
all 13665
imp 13666 95
* 0 575
= 8 13668
imp 13669 95
imp 13667 13670
imp 13671 95
imp 13672 95
all 13673
imp 13674 95
imp 13653 13675
all 13676
spec 1031 118 2537
spec 13677 20 13678
spec 13639 8 13679
mp 13519 13680 2537
= 20 10533
imp 13682 95
imp 13633 13683
imp 13684 95
imp 13685 95
all 13686
= 625 13597
imp 13688 95
all 13689
imp 13690 95
+ 13602 133
= 20 13692
imp 13693 95
all 13694
imp 13695 95
imp 13696 95
imp 13691 13697
imp 13698 95
imp 13699 95
imp 13594 13700
imp 13701 95
imp 13702 95
imp 238 13703
imp 13704 95
imp 13705 95
all 13706
imp 13707 95
imp 13708 95
all 13709
imp 13710 95
= 175 1416
imp 13712 95
all 13713
imp 13714 95
imp 13715 12573
all 13716
all 13717
s 1458
* 13719 8
s 13720
= 728 13721
imp 13722 95
all 13723
imp 13724 95
* 0 13721
+ 13726 118
= 20 13727
imp 13728 95
all 13729
imp 13730 95
imp 13731 95
imp 13725 13732
imp 13733 95
imp 13734 95
imp 13718 13735
imp 13736 95
imp 13737 95
imp 238 13738
imp 13739 95
imp 13740 95
all 13741
imp 13742 95
imp 13743 95
all 13744
imp 13745 95
imp 12653 11320
imp 13747 95
imp 13748 95
imp 238 13749
imp 13750 95
imp 13751 95
all 13752
imp 13753 95
imp 13754 95
all 13755
imp 13756 95
imp 13757 13670
imp 13758 95
imp 13759 95
all 13760
imp 13761 95
imp 13746 13762
imp 856 12650
all 13764
all 13765
imp 13766 959
imp 13767 95
imp 13768 95
imp 238 13769
imp 13770 95
imp 13771 95
all 13772
imp 13773 95
imp 13774 95
all 13775
imp 13776 95
* 0 582
= 8 13778
imp 13779 95
imp 12744 13780
imp 13781 95
imp 13782 95
all 13783
imp 13784 95
imp 13777 13785
all 13786
spec 1031 133 2537
spec 13787 118 13788
spec 13763 8 13789
mp 13711 13790 2537
= 118 20
= 133 0
* 20 575
= 13794 0
mp 13682 2537 2537
intro 13796
intro 13797
mp 13684 2537 13798
intro 13799
dne 13800
subst 2101 20 10533 13801 12397
= 13794 13668
= 625 1460
imp 13804 95
all 13805
imp 13806 95
+ 1465 133
= 20 13808
imp 13809 95
all 13810
imp 13811 95
imp 13812 95
imp 13807 13813
imp 13814 95
imp 13815 95
imp 12576 13816
imp 13817 95
imp 13818 95
imp 238 13819
imp 13820 95
imp 13821 95
all 13822
imp 13823 95
imp 13824 95
all 13825
imp 13826 95
imp 12653 1397
imp 13828 95
imp 13829 95
imp 238 13830
imp 13831 95
imp 13832 95
all 13833
imp 13834 95
imp 13835 95
all 13836
imp 13837 95
imp 13757 2160
imp 13838 13839
imp 13350 110
imp 12730 13841
all 13842
spec 13843 8 2537
spec 13840 0 13844
= 118 259
imp 13846 95
imp 13827 13847
mp 13827 2537 2537
intro 13849
intro 13850
mp 13848 2537 13851
intro 13852
dne 13853
mp 13827 13845 13854
mp 13633 2537 2537
intro 13856
intro 13857
mp 13684 2537 13858
intro 13859
dne 13860
mp 13633 13855 13861
refl 259
law 13863
subst 13803 8 0 13862 13864
subst 13795 10533 20 13802 13865
mp 13846 2537 2537
intro 13867
intro 13868
mp 13848 2537 13869
intro 13870
dne 13871
subst 13793 259 20 13866 13872
mp 13792 2537 13873
intro 13874
gen 13875
mp 13687 13791 13876
intro 13877
dne 13878
mp 40 2537 13879
intro 13880
gen 13881
mp 13587 13681 13882
intro 13883
dne 13884
intro 13885
intro 13886
gen 13887
gen 13888
intro 13889
gen 13890
mp 13525 13581 13891
gen 13892
mp 2014 13495 13893
intro 13894
= 12425 20
imp 13896 95
all 13897
imp 13898 95
= 119 154
imp 13900 95
all 13901
imp 13902 95
= 134 152
imp 13904 95
all 13905
imp 13906 95
= 153 8
imp 13908 95
all 13909
imp 13910 95
imp 13911 698
imp 13907 13912
= 3260 20
imp 13914 95
all 13915
imp 13916 95
imp 114 9869
imp 13917 13918
all 13919
spec 131 20 2537
spec 13920 76 13921
spec 13913 8 13922
= 134 2153
imp 13924 95
all 13925
imp 13926 95
imp 308 13927
spec 338 20 2537
spec 13928 0 13929
mp 308 13930 12298
mp 13903 13923 13931
= 154 0
imp 13933 13911
spec 116 76 2537
spec 13934 8 13935
mp 1990 13936 2537
mp 13899 13932 13937
intro 13938
* 20 1
mul0 20
law 13941
= 154 317
refl 76
law 13944
subst 13943 0 1 2537 13945
subst 13933 13940 1 13942 13946
= 0 154
subst 13948 76 8 2537 13945
subst 2160 76 1 13947 13949
mp 2120 2537 13950
intro 13951
mp 198 13939 13952
mp 123 2537 13953
intro 13954
gen 13955
mp 1992 2537 13956
intro 13957
dne 13958
intro 13959
intro 13960
gen 13961
gen 13962
mp 1997 13895 13963
intro 13964
= 1988 0
* 222 1893
* 1594 1
+ 13967 13968
= 13969 0
= 1986 0
+ 1986 1
spec 3 1986 2537
+ 1986 0
= 13972 13974
refl 13972
law 13976
subst 13975 1 1 4529 13977
= 1986 2
= 0 1986
spec 3 1985 2537
refl 1986
law 13982
subst 13980 1986 1985 13981 13983
subst 13979 1985 1986 13984 13983
subst 13971 13972 13972 13978 13985
subst 13971 13972 1986 13973 13986
+ 1985 13968
+ 1985 0
= 13988 13989
spec 52 1594 2537
refl 13988
law 13992
subst 13990 13968 1 13991 13993
+ 0 13968
= 13969 13995
= 13967 1586
refl 13967
law 13998
subst 13997 1893 1895 2537 13999
refl 13969
law 14001
subst 13996 13967 1985 14000 14002
subst 13970 13988 1986 13994 14003
subst 13970 1986 1986 13987 14004
* 1594 7647
+ 13967 4535
= 14006 14007
* 1594 1763
* 1594 8
* 222 14010
+ 14011 4535
= 14009 14012
all 14013
spec 1769 1594 2537
spec 14014 1891 14015
spec 14008 1 14016
subst 13966 13969 1986 14005 14017
subst 6861 1895 1895 6026 6863
subst 13966 1988 1986 14018 14019
mp 1989 13965 14020
intro 14021
= 1984 0
* 222 1982
+ 14024 7866
= 14025 0
subst 13980 1986 1986 13983 13983
+ 1985 7866
= 14028 13989
refl 14028
law 14030
subst 14029 7866 1 7873 14031
= 14025 7877
= 14024 1586
refl 14024
law 14035
subst 14034 1982 1895 2537 14036
refl 14025
law 14038
subst 14033 14024 1985 14037 14039
subst 14026 14028 1986 14032 14040
subst 14026 1986 1986 14027 14041
+ 1965 0
+ 1861 14043
+ 14024 5
= 14044 14045
+ 1845 8
+ 14047 14043
+ 14024 11
= 14048 14049
all 14050
+ 14047 1576
+ 1840 20
* 222 14053
+ 14054 11
= 14052 14055
all 14056
all 14057
spec 1584 1840 2537
spec 14058 1962 14059
spec 14051 1 14060
spec 14046 1 14061
subst 14023 14025 1986 14042 14062
subst 6874 1966 1966 7051 7056
= 1984 7058
refl 1861
law 14066
subst 14065 1861 1861 14067 7056
subst 14023 1984 1984 14064 14068
subst 14023 1984 1986 14063 14069
mp 1987 14022 14070
intro 14071
= 1982 0
* 222 1980
+ 14074 7866
= 14075 0
= 14075 7877
= 14074 1586
refl 14074
law 14079
subst 14078 1980 1891 2537 14080
refl 14075
law 14082
subst 14077 14074 1894 14081 14083
subst 14076 7870 1895 7876 14084
subst 14076 1895 1895 7869 14085
+ 1961 0
+ 1840 14087
+ 14074 5
= 14088 14089
+ 1839 8
+ 14091 14087
+ 14074 11
= 14092 14093
all 14094
+ 14091 1576
+ 1836 20
* 222 14097
+ 14098 11
= 14096 14099
all 14100
all 14101
spec 1584 1836 2537
spec 14102 1958 14103
spec 14095 1 14104
spec 14090 1 14105
subst 14073 14075 1895 14086 14106
+ 1840 0
= 1982 14108
refl 1982
law 14110
subst 14109 1962 1962 7036 14111
+ 0 1962
= 1982 14113
refl 1840
law 14115
subst 14114 1840 1840 14116 14111
subst 14073 1982 1982 14112 14117
subst 14073 1982 1895 14107 14118
mp 1983 14072 14119
intro 14120
= 1980 0
* 222 1978
+ 14123 7866
= 14124 0
+ 1890 7866
= 14126 7929
refl 14126
law 14128
subst 14127 7866 1 7873 14129
= 14124 7877
= 14123 1586
refl 14123
law 14133
subst 14132 1978 1887 2537 14134
refl 14124
law 14136
subst 14131 14123 1890 14135 14137
subst 14125 14126 1891 14130 14138
subst 14125 1891 1891 7928 14139
+ 1957 0
+ 1836 14141
+ 14123 5
= 14142 14143
+ 1835 8
+ 14145 14141
+ 14123 11
= 14146 14147
all 14148
+ 14145 1576
+ 1832 20
* 222 14151
+ 14152 11
= 14150 14153
all 14154
all 14155
spec 1584 1832 2537
spec 14156 1954 14157
spec 14149 1 14158
spec 14144 1 14159
subst 14122 14124 1891 14140 14160
+ 1836 0
= 1980 14162
refl 1980
law 14164
subst 14163 1958 1958 7021 14165
+ 0 1958
= 1980 14167
refl 1836
law 14169
subst 14168 1836 1836 14170 14165
subst 14122 1980 1980 14166 14171
subst 14122 1980 1891 14161 14172
mp 1981 14121 14173
intro 14174
= 1978 0
* 222 1976
+ 14177 7866
= 14178 0
+ 1886 7866
= 14180 8028
refl 14180
law 14182
subst 14181 7866 1 7873 14183
= 14178 7877
= 14177 1586
refl 14177
law 14187
subst 14186 1976 1883 2537 14188
refl 14178
law 14190
subst 14185 14177 1886 14189 14191
subst 14179 14180 1887 14184 14192
subst 14179 1887 1887 8027 14193
+ 1953 0
+ 1832 14195
+ 14177 5
= 14196 14197
+ 9220 14195
+ 14177 11
= 14199 14200
all 14201
spec 9231 1950 9232
spec 14202 1 14203
spec 14198 1 14204
subst 14176 14178 1887 14194 14205
= 1978 7703
refl 1978
law 14208
subst 14207 1954 1954 7006 14209
+ 0 1954
= 1978 14211
subst 14212 1832 1832 9246 14209
subst 14176 1978 1978 14210 14213
subst 14176 1978 1887 14206 14214
mp 1979 14175 14215
intro 14216
= 1976 0
* 222 1974
+ 14219 7866
= 14220 0
+ 1882 7866
= 14222 8124
refl 14222
law 14224
subst 14223 7866 1 7873 14225
= 14220 7877
= 14219 1586
refl 14219
law 14229
subst 14228 1974 1787 2537 14230
refl 14220
law 14232
subst 14227 14219 1882 14231 14233
subst 14221 14222 1883 14226 14234
subst 14221 1883 1883 8123 14235
+ 1828 8694
+ 14219 5
= 14237 14238
+ 9277 8694
+ 14219 11
= 14240 14241
all 14242
spec 9288 1747 9289
spec 14243 1 14244
spec 14239 1 14245
subst 14218 14220 1883 14236 14246
= 1976 9294
refl 1976
law 14249
subst 14248 1950 1950 6991 14250
+ 0 1950
= 1976 14252
subst 14253 1828 1828 9304 14250
subst 14218 1976 1976 14251 14254
subst 14218 1976 1883 14247 14255
mp 1977 14217 14256
intro 14257
= 1974 0
* 222 1972
+ 14260 7866
= 14261 0
+ 1786 7866
= 14263 8202
refl 14263
law 14265
subst 14264 7866 1 7873 14266
= 14261 7877
= 14260 1586
refl 14260
law 14270
subst 14269 1972 1758 2537 14271
refl 14261
law 14273
subst 14268 14260 1786 14272 14274
subst 14262 14263 1787 14267 14275
subst 14262 1787 1787 8201 14276
+ 1824 8783
+ 14260 5
= 14278 14279
+ 9335 8783
+ 14260 11
= 14281 14282
all 14283
spec 9346 1664 9347
spec 14284 1 14285
spec 14280 1 14286
subst 14259 14261 1787 14277 14287
= 1974 9352
refl 1974
law 14290
subst 14289 1747 1747 6976 14291
+ 0 1747
= 1974 14293
subst 14294 1824 1824 9362 14291
subst 14259 1974 1974 14292 14295
subst 14259 1974 1787 14288 14296
mp 1975 14258 14297
intro 14298
= 1972 0
* 222 1970
+ 14301 1592
= 14302 0
+ 1746 222
= 14304 0
* 222 1668
+ 14306 1
= 14307 0
subst 5104 1758 1758 4666 4666
= 1758 9600
subst 14310 1 1 4529 4666
= 14307 2
= 14306 1586
refl 14306
law 14314
subst 14313 1668 1670 2537 14315
refl 14307
law 14317
subst 14312 14306 1757 14316 14318
subst 14308 1758 1758 14311 14319
subst 14308 1758 1758 14309 14320
spec 1590 1664 2537
subst 14305 14307 1758 14321 14322
+ 1746 1592
= 14324 8783
refl 14324
law 14326
subst 14325 1592 222 7963 14327
= 14302 7967
= 14301 1586
refl 14301
law 14331
subst 14330 1970 1664 2537 14332
refl 14302
law 14334
subst 14329 14301 1746 14333 14335
subst 14303 14324 14304 14328 14336
subst 14303 14304 1758 14323 14337
+ 1675 8869
+ 14301 295
= 14339 14340
+ 9393 8869
+ 14301 11
= 14342 14343
all 14344
spec 9404 1620 9405
spec 14345 57 14346
spec 14341 57 14347
subst 14300 14302 1758 14338 14348
= 1972 9410
refl 1972
law 14351
subst 14350 1664 1664 6961 14352
+ 0 1664
= 1972 14354
subst 14355 1675 1675 9420 14352
subst 14300 1972 1972 14353 14356
subst 14300 1972 1758 14349 14357
mp 1973 14299 14358
intro 14359
= 1970 0
* 222 1968
+ 14362 5727
= 14363 0
= 14363 8336
= 14362 1586
refl 14362
law 14367
subst 14366 1968 1620 2537 14368
refl 14363
law 14370
subst 14365 14362 1658 14369 14371
subst 14364 8868 1664 8873 14372
subst 14364 1664 1664 8867 14373
+ 1626 8920
+ 14362 5
= 14375 14376
+ 9452 8920
+ 14362 11
= 14378 14379
all 14380
spec 9463 1598 9464
spec 14381 1 14382
spec 14377 57 14383
subst 14361 14363 1664 14374 14384
= 1970 4562
refl 1970
law 14387
subst 14386 1620 1620 6495 14388
+ 0 1620
= 1970 14390
subst 14391 1626 1626 4636 14388
subst 14361 1970 1970 14389 14392
subst 14361 1970 1664 14385 14393
mp 1971 14360 14394
intro 14395
= 1968 0
* 222 1597
+ 14398 5727
= 14399 0
subst 6664 1620 1620 6495 6495
+ 1614 5727
= 14402 8920
refl 14402
law 14404
subst 14403 5727 57 5728 14405
= 14399 8336
= 14398 1586
refl 14398
law 14409
subst 14408 1597 1598 2537 14410
refl 14399
law 14412
subst 14407 14398 1614 14411 14413
subst 14400 14402 1620 14406 14414
subst 14400 1620 1620 14401 14415
+ 1604 8289
+ 14398 5
= 14417 14418
+ 9028 8289
+ 14398 11
= 14420 14421
all 14422
spec 9039 57 9040
spec 14423 1 14424
spec 14419 57 14425
subst 14397 14399 1620 14416 14426
= 1968 4573
refl 1968
law 14429
subst 14428 1598 1598 4739 14430
= 1968 8434
subst 14432 1604 1604 4621 14430
subst 14397 1968 1968 14431 14433
subst 14397 1968 1620 14427 14434
mp 1969 14396 14435
intro 14436
= 1964 0
* 222 1960
+ 14439 13968
= 14440 0
= 0 1966
spec 3 1965 2537
subst 14442 1966 1965 14443 7051
subst 6883 1965 1966 14444 7051
subst 6875 6876 6876 6882 14445
subst 6875 6876 1966 6877 14446
+ 1965 13968
= 14448 14043
refl 14448
law 14450
subst 14449 13968 1 13991 14451
= 14440 13995
= 14439 1586
refl 14439
law 14455
subst 14454 1960 1962 2537 14456
refl 14440
law 14458
subst 14453 14439 1965 14457 14459
subst 14441 14448 1966 14452 14460
subst 14441 1966 1966 14447 14461
* 1594 14087
+ 14439 4535
= 14463 14464
spec 14014 1958 14015
spec 14465 1 14466
subst 14438 14440 1966 14462 14467
subst 6885 1962 1962 7036 7041
subst 14438 1964 1966 14468 14469
mp 1967 14437 14470
intro 14471
= 1960 0
* 222 1956
+ 14474 13968
= 14475 0
= 0 1962
spec 3 1961 2537
subst 14477 1962 1961 14478 7036
subst 6894 1961 1962 14479 7036
subst 6886 6887 6887 6893 14480
subst 6886 6887 1962 6888 14481
+ 1961 13968
= 14483 14087
refl 14483
law 14485
subst 14484 13968 1 13991 14486
= 14475 13995
= 14474 1586
refl 14474
law 14490
subst 14489 1956 1958 2537 14491
refl 14475
law 14493
subst 14488 14474 1961 14492 14494
subst 14476 14483 1962 14487 14495
subst 14476 1962 1962 14482 14496
* 1594 14141
+ 14474 4535
= 14498 14499
spec 14014 1954 14015
spec 14500 1 14501
subst 14473 14475 1962 14497 14502
subst 6896 1958 1958 7021 7026
subst 14473 1960 1962 14503 14504
mp 1963 14472 14505
intro 14506
= 1956 0
* 222 1952
+ 14509 13968
= 14510 0
= 0 1958
spec 3 1957 2537
subst 14512 1958 1957 14513 7021
subst 6905 1957 1958 14514 7021
subst 6897 6898 6898 6904 14515
subst 6897 6898 1958 6899 14516
+ 1957 13968
= 14518 14141
refl 14518
law 14520
subst 14519 13968 1 13991 14521
= 14510 13995
= 14509 1586
refl 14509
law 14525
subst 14524 1952 1954 2537 14526
refl 14510
law 14528
subst 14523 14509 1957 14527 14529
subst 14511 14518 1958 14522 14530
subst 14511 1958 1958 14517 14531
* 1594 14195
+ 14509 4535
= 14533 14534
spec 14014 1950 14015
spec 14535 1 14536
subst 14508 14510 1958 14532 14537
subst 6907 1954 1954 7006 7011
subst 14508 1956 1958 14538 14539
mp 1959 14507 14540
intro 14541
= 1952 0
* 222 1948
+ 14544 13968
= 14545 0
= 0 1954
spec 3 1953 2537
subst 14547 1954 1953 14548 7006
subst 6916 1953 1954 14549 7006
subst 6908 6909 6909 6915 14550
subst 6908 6909 1954 6910 14551
+ 1953 13968
= 14553 14195
refl 14553
law 14555
subst 14554 13968 1 13991 14556
= 14545 13995
= 14544 1586
refl 14544
law 14560
subst 14559 1948 1950 2537 14561
refl 14545
law 14563
subst 14558 14544 1953 14562 14564
subst 14546 14553 1954 14557 14565
subst 14546 1954 1954 14552 14566
* 1594 8694
+ 14544 4535
= 14568 14569
spec 14014 1747 14015
spec 14570 1 14571
subst 14543 14545 1954 14567 14572
subst 6918 1950 1950 6991 6996
subst 14543 1952 1954 14573 14574
mp 1955 14542 14575
intro 14576
= 1948 0
* 222 1946
+ 14579 13968
= 14580 0
subst 6927 1949 1950 8687 6991
subst 6919 6920 6920 6926 14582
subst 6919 6920 1950 6921 14583
+ 1949 13968
= 14585 8694
refl 14585
law 14587
subst 14586 13968 1 13991 14588
= 14580 13995
= 14579 1586
refl 14579
law 14592
subst 14591 1946 1747 2537 14593
refl 14580
law 14595
subst 14590 14579 1949 14594 14596
subst 14581 14585 1950 14589 14597
subst 14581 1950 1950 14584 14598
* 1594 8783
+ 14579 4535
= 14600 14601
spec 14014 1664 14015
spec 14602 1 14603
subst 14578 14580 1950 14599 14604
subst 6929 1747 1747 6976 6981
subst 14578 1948 1950 14605 14606
mp 1951 14577 14607
intro 14608
= 1946 0
* 222 1942
+ 14611 4591
= 14612 0
+ 1735 1594
= 14614 0
+ 1736 0
= 1944 14616
refl 1944
law 14618
subst 14617 1594 1594 4606 14619
= 14614 8315
= 0 1736
spec 3 1735 2537
refl 1736
law 14624
subst 14622 1736 1735 14623 14625
refl 14614
law 14627
subst 14621 1735 1736 14626 14628
subst 14615 1944 1944 14620 14629
subst 14615 1944 1747 2537 14630
+ 1735 4591
+ 1735 0
= 14632 14633
refl 14632
law 14635
subst 14634 4591 1594 4592 14636
+ 0 4591
= 14612 14638
= 14611 1586
refl 14611
law 14641
subst 14640 1942 1659 2537 14642
refl 14612
law 14644
subst 14639 14611 1735 14643 14645
subst 14613 14632 14614 14637 14646
subst 14613 14614 1747 14631 14647
* 1594 8869
+ 14611 4535
= 14649 14650
spec 14014 1620 14015
spec 14651 57 14652
subst 14610 14612 1747 14648 14653
subst 6940 1664 1664 6961 6966
subst 14610 1946 1747 14654 14655
mp 1947 14609 14656
intro 14657
= 1944 0
* 222 1663
+ 14660 7866
= 14661 0
subst 8776 1747 1747 6976 6976
+ 1746 7866
= 14664 8783
refl 14664
law 14666
subst 14665 7866 1 7873 14667
= 14661 7877
= 14660 1586
refl 14660
law 14671
subst 14670 1663 1664 2537 14672
refl 14661
law 14674
subst 14669 14660 1746 14673 14675
subst 14662 14664 1747 14668 14676
subst 14662 1747 1747 14663 14677
+ 1736 8289
+ 14660 5
= 14679 14680
+ 1735 8
+ 14682 8289
+ 14660 11
= 14683 14684
all 14685
+ 14682 1576
+ 1659 20
* 222 14688
+ 14689 11
= 14687 14690
all 14691
all 14692
spec 1584 1659 2537
spec 14693 57 14694
spec 14686 1 14695
spec 14681 1 14696
subst 14659 14661 1747 14678 14697
= 1944 8315
subst 14699 1736 1736 14625 14619
subst 14659 1944 1944 14620 14700
subst 14659 1944 1747 14698 14701
mp 1945 14658 14702
intro 14703
= 1942 0
* 222 1791
+ 14706 4591
= 14707 0
+ 1647 1594
= 14709 0
= 1940 8817
refl 1940
law 14712
subst 14711 1594 1594 4606 14713
= 14709 8315
refl 14709
law 14716
subst 14715 1647 1648 8827 14717
subst 14710 1940 1940 14714 14718
subst 14710 1940 1659 2537 14719
+ 1647 4591
= 14721 8834
refl 14721
law 14723
subst 14722 4591 1594 4592 14724
= 14707 14638
= 14706 1586
refl 14706
law 14728
subst 14727 1791 1615 2537 14729
refl 14707
law 14731
subst 14726 14706 1647 14730 14732
subst 14708 14721 14709 14725 14733
subst 14708 14709 1659 14720 14734
* 1594 8920
+ 14706 4535
= 14736 14737
spec 14014 1598 14015
spec 14738 57 14739
subst 14705 14707 1659 14735 14740
subst 6949 1620 1620 6495 6951
subst 14705 1942 1659 14741 14742
mp 1943 14704 14743
intro 14744
= 1940 0
+ 8863 7866
= 14747 0
= 0 1659
refl 1659
law 14750
subst 14749 1659 1659 14751 14751
+ 1658 7866
= 14753 8869
refl 14753
law 14755
subst 14754 7866 1 7873 14756
= 14747 7877
refl 14747
law 14759
subst 14758 8863 1658 8878 14760
subst 14748 14753 1659 14757 14761
subst 14748 1659 1659 14752 14762
spec 8886 1 8901
subst 14746 14747 1659 14763 14764
= 1940 8315
subst 14766 1648 1648 8826 14713
subst 14746 1940 1940 14714 14767
subst 14746 1940 1659 14765 14768
mp 1941 14745 14769
intro 14770
imp 442 95
spec 1911 0 2537
spec 1910 8 14773
* 8 118
s 14775
+ 14776 0
= 14777 14775
imp 14778 95
all 14779
imp 14780 95
spec 187 10632 2537
* 20 118
+ 14783 0
= 14784 14775
imp 14785 95
all 14786
imp 14787 95
= 14777 14783
imp 14789 95
all 14790
imp 14791 95
* 20 133
s 14793
+ 14794 0
* 118 133
= 14795 14796
imp 14797 95
all 14798
imp 14799 95
+ 14796 0
= 14801 8
imp 14802 95
all 14803
imp 14804 95
= 14795 8
imp 14806 95
all 14807
imp 14808 95
imp 14805 14809
imp 14800 14810
= 862 20
imp 14812 95
all 14813
imp 14814 95
= 862 8
imp 14816 95
all 14817
imp 14818 95
imp 114 14819
imp 14815 14820
all 14821
* 8 20
s 10632
spec 131 14824 2537
spec 14822 14823 14825
spec 14811 10632 14826
= 119 118
imp 14828 95
all 14829
imp 14830 95
= 14795 154
imp 14832 95
all 14833
imp 14834 95
imp 698 14835
imp 423 14836
imp 803 14837
= 728 133
imp 14839 95
all 14840
imp 14841 95
s 412
+ 14843 0
= 14844 2153
imp 14845 95
all 14846
imp 14847 95
imp 114 14848
imp 304 14849
imp 14842 14850
all 14851
spec 1928 0 2537
spec 1927 8 14853
spec 14852 20 14854
spec 14838 20 14855
mp 442 14856 2537
mp 556 14857 2537
spec 98 20 2537
mp 14831 14858 14859
mp 14792 14827 14860
= 1930 14775
imp 14862 95
all 14863
imp 14864 95
= 14784 412
imp 14866 95
all 14867
imp 14868 95
= 14801 1209
imp 14870 95
all 14871
imp 14872 95
= 11559 8
imp 14874 95
all 14875
imp 14876 95
imp 14877 14805
imp 14873 14878
* 133 258
+ 14880 0
= 14881 20
imp 14882 95
all 14883
imp 14884 95
= 14881 8
imp 14886 95
all 14887
imp 14888 95
imp 114 14889
imp 14885 14890
all 14891
spec 131 14823 2537
spec 14892 75 14893
spec 14879 10632 14894
= 14823 75
= 14783 0
imp 14897 14805
spec 116 14823 2537
spec 14898 75 14899
= 0 412
= 317 1021
spec 72 20 2537
spec 14902 8 14903
subst 14901 75 14823 14904 11736
mp 14896 14900 14905
mp 14869 14895 14906
= 12425 14775
imp 14908 95
all 14909
imp 14910 95
= 11559 152
imp 14912 95
all 14913
imp 14914 95
imp 13911 14877
imp 14915 14916
= 11783 20
imp 14918 95
all 14919
imp 14920 95
= 11783 8
imp 14922 95
all 14923
imp 14924 95
imp 114 14925
imp 14921 14926
all 14927
spec 131 75 2537
spec 14928 76 14929
spec 14917 10632 14930
mp 1934 14931 2537
= 76 10632
spec 13934 10632 13935
spec 14902 0 14903
mp 14933 14934 14935
mp 14911 14932 14936
mp 14865 14907 14937
mp 14788 14861 14938
mp 14781 14782 14939
intro 14940
mp 14772 14774 14941
intro 14942
intro 14943
gen 14944
gen 14945
gen 14946
mp 1939 14771 14947
intro 14948
* 624 20
+ 14950 0
= 14951 154
imp 14952 95
all 14953
imp 14954 95
= 1918 14950
imp 14956 95
all 14957
imp 14958 95
* 626 118
= 1073 14960
imp 14961 95
all 14962
imp 14963 95
+ 14960 0
= 14965 8
imp 14966 95
all 14967
imp 14968 95
= 1073 8
imp 14970 95
all 14971
imp 14972 95
imp 14969 14973
imp 14964 14974
+ 1119 0
= 14976 20
imp 14977 95
all 14978
imp 14979 95
= 14976 8
imp 14981 95
all 14982
imp 14983 95
imp 114 14984
imp 14980 14985
all 14986
s 154
spec 131 14988 2537
spec 14987 4690 14989
spec 14975 76 14990
+ 152 57
+ 14992 0
= 14993 14950
imp 14994 95
all 14995
imp 14996 95
= 1918 14992
imp 14998 95
all 14999
imp 15000 95
+ 1071 57
= 1073 15002
imp 15003 95
all 15004
imp 15005 95
+ 15002 0
= 15007 8
imp 15008 95
all 15009
imp 15010 95
imp 15011 14973
imp 15006 15012
+ 154 57
spec 14987 15014 14989
spec 15013 4690 15015
= 14988 15014
= 1917 0
imp 15018 14973
spec 116 14988 2537
spec 15019 15014 15020
+ 57 14775
= 0 14992
= 14992 0
+ 14775 57
+ 14793 0
+ 0 14793
= 15026 15027
spec 18 14775 2537
spec 15028 57 15029
= 14992 1570
= 11572 12923
spec 72 118 2537
spec 15032 8 15033
refl 15014
law 15035
subst 15031 154 14775 15034 15036
subst 15024 15025 15022 15030 15037
subst 15023 15014 15022 15038 15036
+ 14793 57
= 0 15040
= 15040 0
+ 14775 1
s 15043
+ 14793 1
s 15045
= 15046 199
add0 14775
law 15048
refl 15044
law 15050
subst 15047 15043 14775 15049 15051
addS 14775 1
law 15053
subst 15042 15044 14776 15052 15054
refl 15025
law 15056
subst 15041 15025 14776 15055 15057
= 1917 199
refl 14988
law 15060
subst 15059 154 14775 15034 15061
subst 15018 14776 15025 15058 15062
subst 15018 15025 15022 15030 15063
subst 15018 15022 15014 15039 15064
mp 15017 15021 15065
mp 15001 15016 15066
+ 152 20
+ 15068 0
= 15069 14950
imp 15070 95
all 15071
imp 15072 95
= 14993 15068
imp 15074 95
all 15075
imp 15076 95
+ 1071 118
= 15007 15078
imp 15079 95
all 15080
imp 15081 95
+ 15078 0
= 15083 8
imp 15084 95
all 15085
imp 15086 95
imp 15087 15011
imp 15082 15088
+ 1118 57
+ 15090 0
= 15091 20
imp 15092 95
all 15093
imp 15094 95
= 15091 8
imp 15096 95
all 15097
imp 15098 95
imp 114 15099
imp 15095 15100
all 15101
+ 154 8
spec 131 15014 2537
spec 15102 15103 15104
spec 15089 4690 15105
= 153 152
imp 15107 95
all 15108
imp 15109 95
+ 1071 0
= 15111 1071
imp 15112 95
all 15113
imp 15114 95
+ 1071 8
= 15007 15116
imp 15117 95
all 15118
imp 15119 95
imp 308 15120
imp 15115 15121
+ 1118 0
= 15123 1118
imp 15124 95
all 15125
imp 15126 95
+ 1118 20
+ 15128 0
+ 1118 8
= 15129 15130
imp 15131 95
all 15132
imp 15133 95
imp 114 15134
imp 15127 15135
all 15136
+ 9852 0
= 15138 118
imp 15139 95
all 15140
imp 15141 95
+ 9852 20
+ 15143 0
= 15144 141
imp 15145 95
all 15146
imp 15147 95
imp 114 15148
imp 15142 15149
all 15150
all 15151
spec 150 154 2537
spec 15152 154 15153
spec 15137 57 15154
spec 15122 8 15155
spec 98 154 2537
mp 15110 15156 15157
mp 304 15158 2537
mp 15077 15106 15159
= 15103 4690
= 15068 0
imp 15162 15087
spec 116 15103 2537
spec 15163 4690 15164
+ 8 14775
= 0 14950
= 14950 0
+ 57 118
* 15169 8
+ 57 133
* 15171 20
= 15172 0
+ 224 154
+ 10595 152
= 15175 0
+ 8 154
+ 20 152
= 15178 28
refl 15177
law 15180
subst 15179 154 14775 15034 15181
+ 0 152
= 15175 15183
refl 15174
law 15185
subst 15184 224 8 10609 15186
subst 15176 15177 15166 15182 15187
* 15171 0
+ 61 11572
= 15189 15190
spec 10493 118 10494
spec 15191 8 15192
subst 15173 15174 15166 15188 15193
= 14950 10632
= 624 0
+ 118 57
= 134 12182
spec 18 118 2537
spec 15198 57 15199
+ 133 57
= 0 15201
= 15201 0
+ 118 1
s 15204
+ 133 1
s 15206
= 15207 199
add0 118
law 15209
refl 15205
law 15211
subst 15208 15204 118 15210 15212
addS 118 1
law 15214
subst 15203 15205 362 15213 15215
refl 15197
law 15217
subst 15202 15197 362 15216 15218
subst 15196 15197 15169 15200 15219
refl 4690
law 15221
subst 15195 362 15169 15220 15222
subst 15168 15170 15166 15194 15223
subst 15167 4690 15166 15224 15222
+ 14775 8
spec 15028 8 15029
= 15068 45
refl 15103
law 15229
subst 15228 154 14775 15034 15230
subst 15162 15226 15166 15227 15231
subst 15162 15166 4690 15225 15232
mp 15161 15165 15233
mp 15073 15160 15234
mp 14997 15067 15235
mp 14959 14991 15236
= 1380 133
imp 15238 95
all 15239
imp 15240 95
= 14965 2153
imp 15242 95
all 15243
imp 15244 95
imp 127 15245
imp 15241 15246
= 1327 258
imp 15248 95
all 15249
imp 15250 95
* 852 20
+ 15252 0
= 15253 11806
imp 15254 95
all 15255
imp 15256 95
imp 114 15257
imp 15251 15258
all 15259
= 2777 118
imp 15261 95
all 15262
imp 15263 95
* 1458 20
+ 15265 0
= 15266 154
imp 15267 95
all 15268
imp 15269 95
imp 114 15270
imp 15264 15271
all 15272
all 15273
spec 163 362 2537
spec 15274 20 15275
spec 15260 8 15276
spec 15247 0 15277
mp 1916 15278 2537
mp 114 15279 2537
mp 14955 15237 15280
intro 15281
intro 15282
intro 15283
gen 15284
gen 15285
gen 15286
gen 15287
mp 1929 14949 15288
intro 15289
imp 210 95
spec 622 0 2537
spec 621 8 15292
mp 15291 15293 2537
mp 192 2537 15294
intro 15295
dne 15296
intro 15297
gen 15298
gen 15299
mp 1912 15290 15300
intro 15301
* 1787 57
* 222 15303
* 1787 1
+ 15304 15305
= 15306 0
spec 3 1882 2537
subst 6710 1883 1882 15308 5981
subst 5968 1882 1883 15309 5981
subst 5960 5961 5961 5967 15310
subst 5960 5961 1883 5962 15311
+ 1882 15305
= 15313 8124
spec 52 1787 2537
refl 15313
law 15316
subst 15314 15305 1 15315 15317
+ 0 15305
= 15306 15319
= 15304 1586
spec 59 1787 2537
refl 15304
law 15323
subst 15321 15303 1787 15322 15324
refl 15306
law 15326
subst 15320 15304 1882 15325 15327
subst 15307 15313 1883 15318 15328
subst 15307 1883 1883 15312 15329
* 1787 8289
+ 15304 6712
= 15331 15332
* 1787 1763
* 1787 8
* 222 15335
+ 15336 6712
= 15334 15337
all 15338
spec 1769 1787 2537
spec 15339 57 15340
spec 15333 1 15341
subst 6709 15306 1883 15330 15342
subst 6713 1594 1594 4606 6715
subst 6709 1907 1883 15343 15344
mp 1908 15302 15345
intro 15346
* 1883 57
* 222 15348
* 1883 1
+ 15349 15350
= 15351 0
spec 3 1886 2537
subst 6540 1887 1886 15353 5996
subst 5957 1886 1887 15354 5996
subst 5949 5950 5950 5956 15355
subst 5949 5950 1887 5951 15356
+ 1886 15350
= 15358 8028
spec 52 1883 2537
refl 15358
law 15361
subst 15359 15350 1 15360 15362
+ 0 15350
= 15351 15364
= 15349 1586
spec 59 1883 2537
refl 15349
law 15368
subst 15366 15348 1883 15367 15369
refl 15351
law 15371
subst 15365 15349 1886 15370 15372
subst 15352 15358 1887 15363 15373
subst 15352 1887 1887 15357 15374
* 1883 8289
+ 15349 6542
= 15376 15377
* 1883 1763
* 1883 8
* 222 15380
+ 15381 6542
= 15379 15382
all 15383
spec 1769 1883 2537
spec 15384 57 15385
spec 15378 1 15386
subst 6539 15351 1887 15375 15387
subst 6543 1594 1594 4606 6545
subst 6539 1905 1887 15388 15389
mp 1906 15347 15390
intro 15391
* 1887 57
* 222 15393
* 1887 1
+ 15394 15395
= 15396 0
spec 3 1890 2537
subst 6360 1891 1890 15398 6011
subst 5946 1890 1891 15399 6011
subst 5938 5939 5939 5945 15400
subst 5938 5939 1891 5940 15401
+ 1890 15395
= 15403 7929
spec 52 1887 2537
refl 15403
law 15406
subst 15404 15395 1 15405 15407
+ 0 15395
= 15396 15409
= 15394 1586
spec 59 1887 2537
refl 15394
law 15413
subst 15411 15393 1887 15412 15414
refl 15396
law 15416
subst 15410 15394 1890 15415 15417
subst 15397 15403 1891 15408 15418
subst 15397 1891 1891 15402 15419
* 1887 8289
+ 15394 6362
= 15421 15422
* 1887 1763
* 1887 8
* 222 15425
+ 15426 6362
= 15424 15427
all 15428
spec 1769 1887 2537
spec 15429 57 15430
spec 15423 1 15431
subst 6359 15396 1891 15420 15432
subst 6363 1594 1594 4606 6365
subst 6359 1903 1891 15433 15434
mp 1904 15392 15435
intro 15436
* 1891 57
* 222 15438
* 1891 1
+ 15439 15440
= 15441 0
spec 3 1894 2537
subst 5927 1895 1894 15443 6026
subst 5935 1894 1895 15444 6026
subst 5926 5928 5928 5934 15445
subst 5926 5928 1895 5929 15446
+ 1894 15440
= 15448 7647
spec 52 1891 2537
refl 15448
law 15451
subst 15449 15440 1 15450 15452
+ 0 15440
= 15441 15454
= 15439 1586
spec 59 1891 2537
refl 15439
law 15458
subst 15456 15438 1891 15457 15459
refl 15441
law 15461
subst 15455 15439 1894 15460 15462
subst 15442 15448 1895 15453 15463
subst 15442 1895 1895 15447 15464
* 1891 8289
+ 15439 6192
= 15466 15467
* 1891 1763
* 1891 8
* 222 15470
+ 15471 6192
= 15469 15472
all 15473
spec 1769 1891 2537
spec 15474 57 15475
spec 15468 1 15476
subst 6191 15441 1895 15465 15477
subst 6193 1594 1594 4606 6195
subst 6191 1901 1895 15478 15479
mp 1902 15437 15480
intro 15481
= 1899 0
* 222 1777
+ 15484 4591
= 15485 0
+ 1625 1594
= 15487 0
= 1897 4562
refl 1897
law 15490
subst 15489 1594 1594 4606 15491
= 15487 8315
spec 3 1625 2537
subst 5446 1626 1625 15494 4636
refl 15487
law 15496
subst 15493 1625 1626 15495 15497
subst 15488 1897 1897 15492 15498
subst 15488 1897 1637 2537 15499
+ 1625 4591
= 15501 9703
refl 15501
law 15503
subst 15502 4591 1594 4592 15504
= 15485 14638
= 15484 1586
refl 15484
law 15508
subst 15507 1777 1604 2537 15509
refl 15485
law 15511
subst 15506 15484 1625 15510 15512
subst 15486 15501 15487 15505 15513
subst 15486 15487 1637 15500 15514
* 1594 7978
+ 15484 4535
= 15516 15517
spec 14014 1594 14015
spec 15518 57 15519
subst 15483 15485 1637 15515 15520
subst 6070 1609 1609 4843 6072
subst 15483 1899 1637 15521 15522
mp 1900 15482 15523
intro 15524
= 1897 0
* 222 1608
+ 15527 7866
= 15528 0
= 15528 7877
= 15527 1586
refl 15527
law 15532
subst 15531 1608 1609 2537 15533
refl 15528
law 15535
subst 15530 15527 1636 15534 15536
subst 15529 9485 1637 9489 15537
subst 15529 1637 1637 9484 15538
+ 1626 8289
+ 15527 5
= 15540 15541
+ 9452 8289
+ 15527 11
= 15543 15544
all 15545
spec 9463 57 9464
spec 15546 1 15547
spec 15542 1 15548
subst 15526 15528 1637 15539 15549
= 1897 8315
subst 15551 1626 1626 4636 15491
subst 15526 1897 1897 15492 15552
subst 15526 1897 1637 15550 15553
mp 1898 15525 15554
intro 15555
= 1893 0
* 222 1889
+ 15558 13968
= 15559 0
+ 1894 13968
= 15561 7647
refl 15561
law 15563
subst 15562 13968 1 13991 15564
= 15559 13995
= 15558 1586
refl 15558
law 15568
subst 15567 1889 1891 2537 15569
refl 15559
law 15571
subst 15566 15558 1894 15570 15572
subst 15560 15561 1895 15565 15573
subst 15560 1895 1895 15447 15574
* 1594 7929
+ 15558 4535
= 15576 15577
spec 14014 1887 14015
spec 15578 1 15579
subst 15557 15559 1895 15575 15580
subst 5937 1891 1891 6011 6016
subst 15557 1893 1895 15581 15582
mp 1896 15556 15583
intro 15584
= 1889 0
* 222 1885
+ 15587 13968
= 15588 0
+ 1890 13968
= 15590 7929
refl 15590
law 15592
subst 15591 13968 1 13991 15593
= 15588 13995
= 15587 1586
refl 15587
law 15597
subst 15596 1885 1887 2537 15598
refl 15588
law 15600
subst 15595 15587 1890 15599 15601
subst 15589 15590 1891 15594 15602
subst 15589 1891 1891 15402 15603
* 1594 8028
+ 15587 4535
= 15605 15606
spec 14014 1883 14015
spec 15607 1 15608
subst 15586 15588 1891 15604 15609
subst 5948 1887 1887 5996 6001
subst 15586 1889 1891 15610 15611
mp 1892 15585 15612
intro 15613
= 1885 0
* 222 1881
+ 15616 13968
= 15617 0
+ 1886 13968
= 15619 8028
refl 15619
law 15621
subst 15620 13968 1 13991 15622
= 15617 13995
= 15616 1586
refl 15616
law 15626
subst 15625 1881 1883 2537 15627
refl 15617
law 15629
subst 15624 15616 1886 15628 15630
subst 15618 15619 1887 15623 15631
subst 15618 1887 1887 15357 15632
* 1594 8124
+ 15616 4535
= 15634 15635
spec 14014 1787 14015
spec 15636 1 15637
subst 15615 15617 1887 15633 15638
subst 5959 1883 1883 5981 5986
subst 15615 1885 1887 15639 15640
mp 1888 15614 15641
intro 15642
= 1881 0
* 222 1785
+ 15645 13968
= 15646 0
+ 1882 13968
= 15648 8124
refl 15648
law 15650
subst 15649 13968 1 13991 15651
= 15646 13995
= 15645 1586
refl 15645
law 15655
subst 15654 1785 1787 2537 15656
refl 15646
law 15658
subst 15653 15645 1882 15657 15659
subst 15647 15648 1883 15652 15660
subst 15647 1883 1883 15312 15661
* 1594 8202
+ 15645 4535
= 15663 15664
spec 14014 1758 14015
spec 15665 1 15666
subst 15644 15646 1883 15662 15667
subst 5970 1787 1787 4681 5972
subst 15644 1881 1883 15668 15669
mp 1884 15643 15670
intro 15671
mp 1874 2537 2537
intro 15673
intro 15674
mp 1876 2537 15675
intro 15676
dne 15677
intro 15678
gen 15679
gen 15680
mp 1880 15672 15681
intro 15682
= 1863 0
+ 1861 8015
= 15685 0
+ 1840 1
* 222 15687
+ 15688 5727
= 15689 0
= 0 1846
refl 1846
law 15692
subst 15691 1846 1846 15693 15693
+ 1845 5727
+ 1845 0
= 15695 15696
refl 15695
law 15698
subst 15697 5727 57 5728 15699
= 15689 8336
= 15688 1586
spec 3 1840 2537
refl 15688
law 15704
subst 15702 15687 1840 15703 15705
refl 15689
law 15707
subst 15701 15688 1845 15706 15708
subst 15690 15695 1846 15700 15709
subst 15690 1846 1846 15694 15710
+ 1861 8060
+ 15688 5
= 15712 15713
+ 14047 8060
+ 15688 11
= 15715 15716
all 15717
spec 14058 1 14059
spec 15718 1 15719
spec 15714 57 15720
subst 15686 15689 1846 15711 15721
= 1863 6873
refl 1863
law 15724
subst 15723 57 8015 8099 15725
= 1863 1570
subst 15727 1861 1861 14067 15725
subst 15684 1863 15685 15726 15728
subst 15684 15685 1846 15722 15729
mp 1864 15683 15730
intro 15731
= 1860 0
* 222 1858
* 1675 1
+ 15734 15735
= 15736 0
= 1861 0
+ 1861 1
spec 3 1861 2537
= 15739 6873
refl 15739
law 15742
subst 15741 1 1 4529 15743
= 1861 2
= 0 1861
spec 3 1845 2537
subst 15746 1861 1845 15747 14067
subst 15745 1845 1861 15748 14067
subst 15738 15739 15739 15744 15749
subst 15738 15739 1861 15740 15750
+ 1845 15735
= 15752 15696
spec 52 1675 2537
refl 15752
law 15755
subst 15753 15735 1 15754 15756
+ 0 15735
= 15736 15758
= 15734 1586
refl 15734
law 15761
subst 15760 1858 1840 2537 15762
refl 15736
law 15764
subst 15759 15734 1845 15763 15765
subst 15737 15752 1861 15757 15766
subst 15737 1861 1861 15751 15767
* 1675 8202
+ 15734 5858
= 15769 15770
* 1675 1763
* 1675 8
* 222 15773
+ 15774 5858
= 15772 15775
all 15776
spec 1769 1675 2537
spec 15777 1758 15778
spec 15771 1 15779
subst 15733 15736 1861 15768 15780
subst 5859 1787 1787 4681 5861
subst 15733 1860 1861 15781 15782
mp 1862 15732 15783
intro 15784
= 1858 0
* 222 1856
+ 15787 15735
= 15788 0
= 1840 0
= 15687 14108
refl 15687
law 15792
subst 15791 1 1 4529 15793
= 1840 2
= 0 1840
spec 3 1839 2537
subst 15796 1840 1839 15797 14116
subst 15795 1839 1840 15798 14116
subst 15790 15687 15687 15794 15799
subst 15790 15687 1840 15703 15800
+ 1839 15735
+ 1839 0
= 15802 15803
refl 15802
law 15805
subst 15804 15735 1 15754 15806
= 15788 15758
= 15787 1586
refl 15787
law 15810
subst 15809 1856 1836 2537 15811
refl 15788
law 15813
subst 15808 15787 1839 15812 15814
subst 15789 15802 1840 15807 15815
subst 15789 1840 1840 15801 15816
* 1675 9600
+ 15787 5858
= 15818 15819
spec 15777 1670 15778
spec 15820 1 15821
subst 15786 15788 1840 15817 15822
= 1858 5858
refl 1858
law 15825
subst 15824 1758 1758 4666 15826
subst 15786 1858 1840 15823 15827
mp 1859 15785 15828
intro 15829
= 1856 0
* 222 1854
+ 15832 15735
= 15833 0
= 1836 0
+ 1836 1
spec 3 1836 2537
= 15836 14162
refl 15836
law 15839
subst 15838 1 1 4529 15840
= 1836 2
= 0 1836
spec 3 1835 2537
subst 15843 1836 1835 15844 14170
subst 15842 1835 1836 15845 14170
subst 15835 15836 15836 15841 15846
subst 15835 15836 1836 15837 15847
+ 1835 15735
+ 1835 0
= 15849 15850
refl 15849
law 15852
subst 15851 15735 1 15754 15853
= 15833 15758
= 15832 1586
refl 15832
law 15857
subst 15856 1854 1832 2537 15858
refl 15833
law 15860
subst 15855 15832 1835 15859 15861
subst 15834 15849 1836 15854 15862
subst 15834 1836 1836 15848 15863
* 1675 9655
+ 15832 5858
= 15865 15866
spec 15777 1626 15778
spec 15867 1 15868
subst 15831 15833 1836 15864 15869
= 1856 5858
refl 1856
law 15872
subst 15871 1670 1670 4651 15873
subst 15831 1856 1836 15870 15874
mp 1857 15830 15875
intro 15876
= 1854 0
* 222 1852
+ 15879 15735
= 15880 0
= 1832 0
+ 1832 1
spec 3 1832 2537
= 15883 7703
refl 15883
law 15886
subst 15885 1 1 4529 15887
= 1832 2
= 0 1832
spec 3 1831 2537
subst 15890 1832 1831 15891 9246
subst 15889 1831 1832 15892 9246
subst 15882 15883 15883 15888 15893
subst 15882 15883 1832 15884 15894
+ 1831 15735
+ 1831 0
= 15896 15897
refl 15896
law 15899
subst 15898 15735 1 15754 15900
= 15880 15758
= 15879 1586
refl 15879
law 15904
subst 15903 1852 1828 2537 15905
refl 15880
law 15907
subst 15902 15879 1831 15906 15908
subst 15881 15896 1832 15901 15909
subst 15881 1832 1832 15895 15910
* 1675 9703
+ 15879 5858
= 15912 15913
spec 15777 1604 15778
spec 15914 1 15915
subst 15878 15880 1832 15911 15916
= 1854 5858
refl 1854
law 15919
subst 15918 1626 1626 4636 15920
subst 15878 1854 1832 15917 15921
mp 1855 15877 15922
intro 15923
= 1852 0
* 222 1850
+ 15926 15735
= 15927 0
= 1828 0
+ 1828 1
spec 3 1828 2537
= 15930 9294
refl 15930
law 15933
subst 15932 1 1 4529 15934
= 1828 2
= 0 1828
spec 3 1827 2537
subst 15937 1828 1827 15938 9304
subst 15936 1827 1828 15939 9304
subst 15929 15930 15930 15935 15940
subst 15929 15930 1828 15931 15941
+ 1827 15735
+ 1827 0
= 15943 15944
refl 15943
law 15946
subst 15945 15735 1 15754 15947
= 15927 15758
= 15926 1586
refl 15926
law 15951
subst 15950 1850 1824 2537 15952
refl 15927
law 15954
subst 15949 15926 1827 15953 15955
subst 15928 15943 1828 15948 15956
subst 15928 1828 1828 15942 15957
* 1675 7978
+ 15926 5858
= 15959 15960
spec 15777 1594 15778
spec 15961 1 15962
subst 15925 15927 1828 15958 15963
= 1852 5858
refl 1852
law 15966
subst 15965 1604 1604 4621 15967
subst 15925 1852 1828 15964 15968
mp 1853 15924 15969
intro 15970
= 1850 0
* 1675 57
* 222 15973
+ 15974 15735
= 15975 0
= 1824 0
+ 1824 1
spec 3 1824 2537
= 15978 9352
refl 15978
law 15981
subst 15980 1 1 4529 15982
= 1824 2
= 0 1824
spec 3 1823 2537
subst 15985 1824 1823 15986 9362
subst 15984 1823 1824 15987 9362
subst 15977 15978 15978 15983 15988
subst 15977 15978 1824 15979 15989
+ 1823 15735
+ 1823 0
= 15991 15992
refl 15991
law 15994
subst 15993 15735 1 15754 15995
= 15975 15758
= 15974 1586
spec 59 1675 2537
refl 15974
law 16000
subst 15998 15973 1675 15999 16001
refl 15975
law 16003
subst 15997 15974 1823 16002 16004
subst 15976 15991 1824 15996 16005
subst 15976 1824 1824 15990 16006
* 1675 8289
+ 15974 5858
= 16008 16009
spec 15777 57 15778
spec 16010 1 16011
subst 15972 15975 1824 16007 16012
= 1850 5858
refl 1850
law 16015
subst 16014 1594 1594 4606 16016
subst 15972 1850 1824 16013 16017
mp 1851 15971 16018
intro 16019
= 1848 0
* 222 1818
* 1802 57
+ 16022 16023
= 16024 0
+ 1842 1802
= 16026 0
+ 1843 0
= 1844 16028
refl 1802
law 16030
refl 1844
law 16032
subst 16029 1802 1802 16031 16033
+ 0 1802
= 16026 16035
= 0 1843
spec 3 1842 2537
refl 1843
law 16039
subst 16037 1843 1842 16038 16040
refl 16026
law 16042
subst 16036 1842 1843 16041 16043
subst 16027 1844 1844 16034 16044
subst 16027 1844 1846 2537 16045
+ 1842 16023
+ 1842 0
= 16047 16048
spec 59 1802 2537
refl 16047
law 16051
subst 16049 16023 1802 16050 16052
+ 0 16023
= 16024 16054
= 16022 1586
refl 16022
law 16057
subst 16056 1818 1820 2537 16058
refl 16024
law 16060
subst 16055 16022 1842 16059 16061
subst 16025 16047 16026 16053 16062
subst 16025 16026 1846 16046 16063
* 1802 9600
+ 16022 5876
= 16065 16066
* 1802 1763
* 1802 8
* 222 16069
+ 16070 5876
= 16068 16071
all 16072
spec 1769 1802 2537
spec 16073 1670 16074
spec 16067 57 16075
subst 16021 16024 1846 16064 16076
= 1848 5876
refl 1848
law 16079
subst 16078 1802 1802 16031 16080
subst 16021 1848 1846 16077 16081
mp 1849 16020 16082
intro 16083
= 1844 0
* 222 1838
+ 16086 5727
= 16087 0
= 16087 8336
= 16086 1586
refl 16086
law 16091
subst 16090 1838 1840 2537 16092
refl 16087
law 16094
subst 16089 16086 1845 16093 16095
subst 16088 15695 1846 15700 16096
subst 16088 1846 1846 15694 16097
+ 1843 9600
+ 16086 5
= 16099 16100
+ 1842 8
+ 16102 9600
+ 16086 11
= 16103 16104
all 16105
+ 16102 1576
+ 1820 20
* 222 16108
+ 16109 11
= 16107 16110
all 16111
all 16112
spec 1584 1820 2537
spec 16113 1670 16114
spec 16106 1 16115
spec 16101 57 16116
subst 16085 16087 1846 16098 16117
= 1844 16035
subst 16119 1843 1843 16040 16033
subst 16085 1844 1844 16034 16120
subst 16085 1844 1846 16118 16121
mp 1847 16084 16122
intro 16123
= 1838 0
* 222 1834
+ 16126 7866
= 16127 0
subst 15796 1840 1840 14116 14116
+ 1839 7866
= 16130 15803
refl 16130
law 16132
subst 16131 7866 1 7873 16133
= 16127 7877
= 16126 1586
refl 16126
law 16137
subst 16136 1834 1836 2537 16138
refl 16127
law 16140
subst 16135 16126 1839 16139 16141
subst 16128 16130 1840 16134 16142
subst 16128 1840 1840 16129 16143
+ 1820 9655
+ 16126 5
= 16145 16146
+ 1819 8
+ 16148 9655
+ 16126 11
= 16149 16150
all 16151
+ 16148 1576
+ 1816 20
* 222 16154
+ 16155 11
= 16153 16156
all 16157
all 16158
spec 1584 1816 2537
spec 16159 1626 16160
spec 16152 1 16161
spec 16147 1 16162
subst 16125 16127 1840 16144 16163
+ 1820 0
= 1838 16165
refl 1838
law 16167
subst 16166 1670 1670 4651 16168
+ 0 1670
= 1838 16170
refl 1820
law 16172
subst 16171 1820 1820 16173 16168
subst 16125 1838 1838 16169 16174
subst 16125 1838 1840 16164 16175
mp 1841 16124 16176
intro 16177
= 1834 0
* 222 1830
+ 16180 7866
= 16181 0
subst 15843 1836 1836 14170 14170
+ 1835 7866
= 16184 15850
refl 16184
law 16186
subst 16185 7866 1 7873 16187
= 16181 7877
= 16180 1586
refl 16180
law 16191
subst 16190 1830 1832 2537 16192
refl 16181
law 16194
subst 16189 16180 1835 16193 16195
subst 16182 16184 1836 16188 16196
subst 16182 1836 1836 16183 16197
+ 1816 9703
+ 16180 5
= 16199 16200
+ 1815 8
+ 16202 9703
+ 16180 11
= 16203 16204
all 16205
+ 16202 1576
+ 1812 20
* 222 16208
+ 16209 11
= 16207 16210
all 16211
all 16212
spec 1584 1812 2537
spec 16213 1604 16214
spec 16206 1 16215
spec 16201 1 16216
subst 16179 16181 1836 16198 16217
+ 1816 0
= 1834 16219
refl 1834
law 16221
subst 16220 1626 1626 4636 16222
+ 0 1626
= 1834 16224
refl 1816
law 16226
subst 16225 1816 1816 16227 16222
subst 16179 1834 1834 16223 16228
subst 16179 1834 1836 16218 16229
mp 1837 16178 16230
intro 16231
= 1830 0
* 222 1826
+ 16234 7866
= 16235 0
subst 15890 1832 1832 9246 9246
+ 1831 7866
= 16238 15897
refl 16238
law 16240
subst 16239 7866 1 7873 16241
= 16235 7877
= 16234 1586
refl 16234
law 16245
subst 16244 1826 1828 2537 16246
refl 16235
law 16248
subst 16243 16234 1831 16247 16249
subst 16236 16238 1832 16242 16250
subst 16236 1832 1832 16237 16251
+ 1812 7978
+ 16234 5
= 16253 16254
+ 1811 8
+ 16256 7978
+ 16234 11
= 16257 16258
all 16259
+ 16256 1576
+ 1808 20
* 222 16262
+ 16263 11
= 16261 16264
all 16265
all 16266
spec 1584 1808 2537
spec 16267 1594 16268
spec 16260 1 16269
spec 16255 1 16270
subst 16233 16235 1832 16252 16271
+ 1812 0
= 1830 16273
refl 1830
law 16275
subst 16274 1604 1604 4621 16276
+ 0 1604
= 1830 16278
refl 1812
law 16280
subst 16279 1812 1812 16281 16276
subst 16233 1830 1830 16277 16282
subst 16233 1830 1832 16272 16283
mp 1833 16232 16284
intro 16285
= 1826 0
* 222 1822
+ 16288 7866
= 16289 0
subst 15937 1828 1828 9304 9304
+ 1827 7866
= 16292 15944
refl 16292
law 16294
subst 16293 7866 1 7873 16295
= 16289 7877
= 16288 1586
refl 16288
law 16299
subst 16298 1822 1824 2537 16300
refl 16289
law 16302
subst 16297 16288 1827 16301 16303
subst 16290 16292 1828 16296 16304
subst 16290 1828 1828 16291 16305
+ 1808 8289
+ 16288 5
= 16307 16308
+ 1807 8
+ 16310 8289
+ 16288 11
= 16311 16312
all 16313
+ 16310 1576
+ 1802 20
* 222 16316
+ 16317 11
= 16315 16318
all 16319
all 16320
spec 1584 1802 2537
spec 16321 57 16322
spec 16314 1 16323
spec 16309 1 16324
subst 16287 16289 1828 16306 16325
+ 1808 0
= 1826 16327
refl 1826
law 16329
subst 16328 1594 1594 4606 16330
= 1826 8315
refl 1808
law 16333
subst 16332 1808 1808 16334 16330
subst 16287 1826 1826 16331 16335
subst 16287 1826 1828 16326 16336
mp 1829 16286 16337
intro 16338
= 1822 0
+ 1802 8015
= 16341 0
* 222 4549
+ 16343 1592
= 16344 0
+ 1757 222
= 16346 0
* 222 1674
+ 16348 1
= 16349 0
subst 15985 1824 1824 9362 9362
= 1824 15992
subst 16352 1 1 4529 9362
= 16349 2
= 16348 1586
refl 16348
law 16356
subst 16355 1674 1675 2537 16357
refl 16349
law 16359
subst 16354 16348 1823 16358 16360
subst 16350 1824 1824 16353 16361
subst 16350 1824 1824 16351 16362
spec 1590 1670 2537
subst 16347 16349 1824 16363 16364
+ 1757 1592
= 16366 9600
refl 16366
law 16368
subst 16367 1592 222 7963 16369
= 16344 7967
= 16343 1586
refl 16343
law 16373
subst 16372 4549 1670 4550 16374
refl 16344
law 16376
subst 16371 16343 1757 16375 16377
subst 16345 16366 16346 16370 16378
subst 16345 16346 1824 16365 16379
+ 1802 8060
+ 16343 295
= 16381 16382
+ 1757 8
+ 16384 8060
+ 16343 11
= 16385 16386
all 16387
+ 16384 1576
+ 1670 20
* 222 16390
+ 16391 11
= 16389 16392
all 16393
all 16394
spec 1584 1670 2537
spec 16395 1 16396
spec 16388 57 16397
spec 16383 57 16398
subst 16342 16344 1824 16380 16399
+ 1802 0
= 1822 16401
refl 1822
law 16403
subst 16402 57 8015 8099 16404
= 1822 1570
subst 16406 1802 1802 16031 16404
subst 16340 1822 16341 16405 16407
subst 16340 16341 1824 16400 16408
mp 1825 16339 16409
intro 16410
= 1818 0
* 222 1814
* 1802 1
+ 16413 16414
= 16415 0
= 1820 0
+ 1820 1
spec 3 1820 2537
= 16418 16165
refl 16418
law 16421
subst 16420 1 1 4529 16422
= 1820 2
= 0 1820
spec 3 1819 2537
subst 16425 1820 1819 16426 16173
subst 16424 1819 1820 16427 16173
subst 16417 16418 16418 16423 16428
subst 16417 16418 1820 16419 16429
+ 1819 16414
+ 1819 0
= 16431 16432
spec 52 1802 2537
refl 16431
law 16435
subst 16433 16414 1 16434 16436
+ 0 16414
= 16415 16438
= 16413 1586
refl 16413
law 16441
subst 16440 1814 1816 2537 16442
refl 16415
law 16444
subst 16439 16413 1819 16443 16445
subst 16416 16431 1820 16437 16446
subst 16416 1820 1820 16430 16447
* 1802 9655
+ 16413 5876
= 16449 16450
spec 16073 1626 16074
spec 16451 1 16452
subst 16412 16415 1820 16448 16453
= 1818 5876
refl 1818
law 16456
subst 16455 1670 1670 4651 16457
subst 16412 1818 1820 16454 16458
mp 1821 16411 16459
intro 16460
= 1814 0
* 222 1810
+ 16463 16414
= 16464 0
= 1816 0
+ 1816 1
spec 3 1816 2537
= 16467 16219
refl 16467
law 16470
subst 16469 1 1 4529 16471
= 1816 2
= 0 1816
spec 3 1815 2537
subst 16474 1816 1815 16475 16227
subst 16473 1815 1816 16476 16227
subst 16466 16467 16467 16472 16477
subst 16466 16467 1816 16468 16478
+ 1815 16414
+ 1815 0
= 16480 16481
refl 16480
law 16483
subst 16482 16414 1 16434 16484
= 16464 16438
= 16463 1586
refl 16463
law 16488
subst 16487 1810 1812 2537 16489
refl 16464
law 16491
subst 16486 16463 1815 16490 16492
subst 16465 16480 1816 16485 16493
subst 16465 1816 1816 16479 16494
* 1802 9703
+ 16463 5876
= 16496 16497
spec 16073 1604 16074
spec 16498 1 16499
subst 16462 16464 1816 16495 16500
= 1814 5876
refl 1814
law 16503
subst 16502 1626 1626 4636 16504
subst 16462 1814 1816 16501 16505
mp 1817 16461 16506
intro 16507
= 1810 0
* 222 1806
+ 16510 16414
= 16511 0
= 1812 0
+ 1812 1
spec 3 1812 2537
= 16514 16273
refl 16514
law 16517
subst 16516 1 1 4529 16518
= 1812 2
= 0 1812
spec 3 1811 2537
subst 16521 1812 1811 16522 16281
subst 16520 1811 1812 16523 16281
subst 16513 16514 16514 16519 16524
subst 16513 16514 1812 16515 16525
+ 1811 16414
+ 1811 0
= 16527 16528
refl 16527
law 16530
subst 16529 16414 1 16434 16531
= 16511 16438
= 16510 1586
refl 16510
law 16535
subst 16534 1806 1808 2537 16536
refl 16511
law 16538
subst 16533 16510 1811 16537 16539
subst 16512 16527 1812 16532 16540
subst 16512 1812 1812 16526 16541
* 1802 7978
+ 16510 5876
= 16543 16544
spec 16073 1594 16074
spec 16545 1 16546
subst 16509 16511 1812 16542 16547
= 1810 5876
refl 1810
law 16550
subst 16549 1604 1604 4621 16551
subst 16509 1810 1812 16548 16552
mp 1813 16508 16553
intro 16554
= 1806 0
* 222 16023
+ 16557 16414
= 16558 0
= 1808 0
+ 1808 1
spec 3 1808 2537
= 16561 16327
refl 16561
law 16564
subst 16563 1 1 4529 16565
= 1808 2
= 0 1808
spec 3 1807 2537
subst 16568 1808 1807 16569 16334
subst 16567 1807 1808 16570 16334
subst 16560 16561 16561 16566 16571
subst 16560 16561 1808 16562 16572
+ 1807 16414
+ 1807 0
= 16574 16575
refl 16574
law 16577
subst 16576 16414 1 16434 16578
= 16558 16438
= 16557 1586
refl 16557
law 16582
subst 16581 16023 1802 16050 16583
refl 16558
law 16585
subst 16580 16557 1807 16584 16586
subst 16559 16574 1808 16579 16587
subst 16559 1808 1808 16573 16588
* 1802 8289
+ 16557 5876
= 16590 16591
spec 16073 57 16074
spec 16592 1 16593
subst 16556 16558 1808 16589 16594
= 1806 5876
refl 1806
law 16597
subst 16596 1594 1594 4606 16598
subst 16556 1806 1808 16595 16599
mp 1809 16555 16600
intro 16601
= 1804 0
= 4905 0
spec 1571 1758 2537
subst 16604 1801 1802 2537 16605
= 1804 199
refl 1804
law 16608
subst 16607 1760 1758 2537 16609
subst 16603 4905 1802 16606 16610
mp 1805 16602 16611
intro 16612
= 1801 0
+ 1758 8015
= 16615 0
+ 16343 5727
= 16617 0
= 0 1802
subst 16619 1802 1802 16031 16031
+ 1757 5727
= 16621 9600
refl 16621
law 16623
subst 16622 5727 57 5728 16624
= 16617 8336
refl 16617
law 16627
subst 16626 16343 1757 16375 16628
subst 16618 16621 1802 16625 16629
subst 16618 1802 1802 16620 16630
+ 1758 8060
+ 16343 5
= 16632 16633
spec 16388 1 16397
spec 16634 57 16635
subst 16616 16617 1802 16631 16636
= 1801 4540
refl 1801
law 16639
subst 16638 57 8015 8099 16640
= 1801 1570
subst 16642 1758 1758 4666 16640
subst 16614 1801 16615 16641 16643
subst 16614 16615 1802 16637 16644
mp 1803 16613 16645
intro 16646
* 57 57
* 222 16648
* 57 1
+ 16649 16650
= 16651 0
spec 3 1593 2537
subst 5568 1594 1593 16653 4606
subst 4589 1593 1594 16654 4606
subst 4581 4582 4582 4588 16655
subst 4581 4582 1594 4583 16656
+ 1593 16650
= 16658 8289
spec 52 57 2537
refl 16658
law 16661
subst 16659 16650 1 16660 16662
+ 0 16650
= 16651 16664
= 16649 1586
spec 59 57 2537
refl 16649
law 16668
subst 16666 16648 57 16667 16669
refl 16651
law 16671
subst 16665 16649 1593 16670 16672
subst 16652 16658 1594 16663 16673
subst 16652 1594 1594 16657 16674
* 57 8289
+ 16649 61
= 16676 16677
* 57 1763
* 222 224
+ 16680 61
= 16679 16681
all 16682
spec 1769 57 2537
spec 16683 57 16684
spec 16678 1 16685
subst 5735 16651 1594 16675 16686
subst 5736 1594 1594 4606 5738
subst 5735 1799 1594 16687 16688
mp 1800 16647 16689
intro 16690
* 1626 57
* 222 16692
* 1626 1
+ 16693 16694
= 16695 0
spec 3 1669 2537
subst 5275 1670 1669 16697 4651
subst 4556 1669 1670 16698 4651
subst 4548 4549 4549 4555 16699
subst 4548 4549 1670 4550 16700
+ 1669 16694
= 16702 9655
spec 52 1626 2537
refl 16702
law 16705
subst 16703 16694 1 16704 16706
+ 0 16694
= 16695 16708
= 16693 1586
spec 59 1626 2537
refl 16693
law 16712
subst 16710 16692 1626 16711 16713
refl 16695
law 16715
subst 16709 16693 1669 16714 16716
subst 16696 16702 1670 16707 16717
subst 16696 1670 1670 16701 16718
* 1626 8289
+ 16693 5277
= 16720 16721
* 1626 1763
* 1626 8
* 222 16724
+ 16725 5277
= 16723 16726
all 16727
spec 1769 1626 2537
spec 16728 57 16729
spec 16722 1 16730
subst 5274 16695 1670 16719 16731
subst 5278 1594 1594 4606 5280
subst 5274 1797 1670 16732 16733
mp 1798 16691 16734
intro 16735
* 1670 57
* 222 16737
* 1670 1
+ 16738 16739
= 16740 0
spec 3 1757 2537
subst 5104 1758 1757 16742 4666
subst 4545 1757 1758 16743 4666
subst 4537 4538 4538 4544 16744
subst 4537 4538 1758 4539 16745
+ 1757 16739
= 16747 9600
spec 52 1670 2537
refl 16747
law 16750
subst 16748 16739 1 16749 16751
+ 0 16739
= 16740 16753
= 16738 1586
spec 59 1670 2537
refl 16738
law 16757
subst 16755 16737 1670 16756 16758
refl 16740
law 16760
subst 16754 16738 1757 16759 16761
subst 16741 16747 1758 16752 16762
subst 16741 1758 1758 16746 16763
* 1670 8289
+ 16738 5106
= 16765 16766
* 1670 1763
* 1670 8
* 222 16769
+ 16770 5106
= 16768 16771
all 16772
spec 1769 1670 2537
spec 16773 57 16774
spec 16767 1 16775
subst 5103 16740 1758 16764 16776
subst 5107 1594 1594 4606 5109
subst 5103 1795 1758 16777 16778
mp 1796 16736 16779
intro 16780
* 1758 57
* 222 16782
* 1758 1
+ 16783 16784
= 16785 0
spec 3 1786 2537
subst 4523 1787 1786 16787 4681
subst 4533 1786 1787 16788 4681
subst 4522 4524 4524 4532 16789
subst 4522 4524 1787 4525 16790
+ 1786 16784
= 16792 8202
spec 52 1758 2537
refl 16792
law 16795
subst 16793 16784 1 16794 16796
+ 0 16784
= 16785 16798
= 16783 1586
spec 59 1758 2537
refl 16783
law 16802
subst 16800 16782 1758 16801 16803
refl 16785
law 16805
subst 16799 16783 1786 16804 16806
subst 16786 16792 1787 16797 16807
subst 16786 1787 1787 16791 16808
* 1758 8289
+ 16783 4888
= 16810 16811
* 1758 1763
* 1758 8
* 222 16814
+ 16815 4888
= 16813 16816
all 16817
spec 1769 1758 2537
spec 16818 57 16819
spec 16812 1 16820
subst 4887 16785 1787 16809 16821
subst 4889 1594 1594 4606 4891
subst 4887 1793 1787 16822 16823
mp 1794 16781 16824
intro 16825
= 1791 0
* 222 4591
+ 16828 4591
= 16829 0
+ 1603 1594
= 16831 0
= 1789 4573
refl 1789
law 16834
subst 16833 1594 1594 4606 16835
= 16831 8315
spec 3 1603 2537
subst 5229 1604 1603 16838 4621
refl 16831
law 16840
subst 16837 1603 1604 16839 16841
subst 16832 1789 1789 16836 16842
subst 16832 1789 1615 2537 16843
+ 1603 4591
= 16845 7978
refl 16845
law 16847
subst 16846 4591 1594 4592 16848
= 16829 14638
= 16828 1586
refl 16828
law 16852
subst 16851 4591 1594 4592 16853
refl 16829
law 16855
subst 16850 16828 1603 16854 16856
subst 16830 16845 16831 16849 16857
subst 16830 16831 1615 16844 16858
* 1594 8289
+ 16828 4535
= 16860 16861
spec 14014 57 14015
spec 16862 57 16863
subst 16827 16829 1615 16859 16864
subst 4731 1598 1598 4739 4744
subst 16827 1791 1615 16865 16866
mp 1792 16826 16867
intro 16868
= 1789 0
+ 14398 7866
= 16871 0
subst 4831 1615 1615 4754 4754
+ 1614 7866
= 16874 8920
refl 16874
law 16876
subst 16875 7866 1 7873 16877
= 16871 7877
refl 16871
law 16880
subst 16879 14398 1614 14411 16881
subst 16872 16874 1615 16878 16882
subst 16872 1615 1615 16873 16883
spec 14419 1 14425
subst 16870 16871 1615 16884 16885
= 1789 8315
subst 16887 1604 1604 4621 16835
subst 16870 1789 1789 16836 16888
subst 16870 1789 1615 16886 16889
mp 1790 16869 16890
intro 16891
= 1785 0
* 222 1783
+ 16894 13968
= 16895 0
+ 1786 13968
= 16897 8202
refl 16897
law 16899
subst 16898 13968 1 13991 16900
= 16895 13995
= 16894 1586
refl 16894
law 16904
subst 16903 1783 1758 2537 16905
refl 16895
law 16907
subst 16902 16894 1786 16906 16908
subst 16896 16897 1787 16901 16909
subst 16896 1787 1787 16791 16910
* 1594 9600
+ 16894 4535
= 16912 16913
spec 14014 1670 14015
spec 16914 1 16915
subst 16893 16895 1787 16911 16916
subst 4536 1758 1758 4666 4671
subst 16893 1785 1787 16917 16918
mp 1788 16892 16919
intro 16920
= 1783 0
* 222 1781
+ 16923 13968
= 16924 0
+ 1757 13968
= 16926 9600
refl 16926
law 16928
subst 16927 13968 1 13991 16929
= 16924 13995
= 16923 1586
refl 16923
law 16933
subst 16932 1781 1670 2537 16934
refl 16924
law 16936
subst 16931 16923 1757 16935 16937
subst 16925 16926 1758 16930 16938
subst 16925 1758 1758 16746 16939
* 1594 9655
+ 16923 4535
= 16941 16942
spec 14014 1626 14015
spec 16943 1 16944
subst 16922 16924 1758 16940 16945
subst 4547 1670 1670 4651 4656
subst 16922 1783 1758 16946 16947
mp 1784 16921 16948
intro 16949
= 1781 0
* 222 1779
+ 16952 13968
= 16953 0
+ 1669 13968
= 16955 9655
refl 16955
law 16957
subst 16956 13968 1 13991 16958
= 16953 13995
= 16952 1586
refl 16952
law 16962
subst 16961 1779 1626 2537 16963
refl 16953
law 16965
subst 16960 16952 1669 16964 16966
subst 16954 16955 1670 16959 16967
subst 16954 1670 1670 16701 16968
* 1594 9703
+ 16952 4535
= 16970 16971
spec 14014 1604 14015
spec 16972 1 16973
subst 16951 16953 1670 16969 16974
subst 4558 1626 1626 4636 4641
subst 16951 1781 1670 16975 16976
mp 1782 16950 16977
intro 16978
= 1779 0
+ 15484 13968
= 16981 0
subst 4567 1625 1626 15495 4636
subst 4559 4560 4560 4566 16983
subst 4559 4560 1626 4561 16984
+ 1625 13968
= 16986 9703
refl 16986
law 16988
subst 16987 13968 1 13991 16989
= 16981 13995
refl 16981
law 16992
subst 16991 15484 1625 15510 16993
subst 16982 16986 1626 16990 16994
subst 16982 1626 1626 16985 16995
spec 15518 1 15519
subst 16980 16981 1626 16996 16997
subst 4569 1604 1604 4621 4626
subst 16980 1779 1626 16998 16999
mp 1780 16979 17000
intro 17001
+ 16828 13968
= 17003 0
subst 4578 1603 1604 16839 4621
subst 4570 4571 4571 4577 17005
subst 4570 4571 1604 4572 17006
+ 1603 13968
= 17008 7978
refl 17008
law 17010
subst 17009 13968 1 13991 17011
= 17003 13995
refl 17003
law 17014
subst 17013 16828 1603 16854 17015
subst 17004 17008 1604 17012 17016
subst 17004 1604 1604 17007 17017
spec 16862 1 16863
subst 5610 17003 1604 17018 17019
subst 4580 1594 1594 4606 4611
subst 5610 1777 1604 17020 17021
mp 1778 17002 17022
intro 17023
= 1775 0
* 222 1773
* 1604 1
+ 17026 17027
= 17028 0
+ 1757 17027
= 17030 9600
spec 52 1604 2537
refl 17030
law 17033
subst 17031 17027 1 17032 17034
+ 0 17027
= 17028 17036
= 17026 1586
refl 17026
law 17039
subst 17038 1773 1670 2537 17040
refl 17028
law 17042
subst 17037 17026 1757 17041 17043
subst 17029 17030 1758 17035 17044
subst 17029 1758 1758 16746 17045
* 1604 9703
+ 17026 4470
= 17047 17048
* 1604 1763
* 1604 8
* 222 17051
+ 17052 4470
= 17050 17053
all 17054
spec 1769 1604 2537
spec 17055 1604 17056
spec 17049 1 17057
subst 17025 17028 1758 17046 17058
= 1775 4470
refl 1775
law 17061
subst 17060 1626 1626 4636 17062
subst 17025 1775 1758 17059 17063
mp 1776 17024 17064
intro 17065
= 1773 0
* 222 1771
+ 17068 17027
= 17069 0
+ 1669 17027
= 17071 9655
refl 17071
law 17073
subst 17072 17027 1 17032 17074
= 17069 17036
= 17068 1586
refl 17068
law 17078
subst 17077 1771 1626 2537 17079
refl 17069
law 17081
subst 17076 17068 1669 17080 17082
subst 17070 17071 1670 17075 17083
subst 17070 1670 1670 16701 17084
* 1604 7978
+ 17068 4470
= 17086 17087
spec 17055 1594 17056
spec 17088 1 17089
subst 17067 17069 1670 17085 17090
= 1773 4470
refl 1773
law 17093
subst 17092 1604 1604 4621 17094
subst 17067 1773 1670 17091 17095
mp 1774 17066 17096
intro 17097
* 1604 57
* 222 17099
+ 17100 17027
= 17101 0
+ 1625 17027
= 17103 9703
refl 17103
law 17105
subst 17104 17027 1 17032 17106
= 17101 17036
= 17100 1586
spec 59 1604 2537
refl 17100
law 17111
subst 17109 17099 1604 17110 17112
refl 17101
law 17114
subst 17108 17100 1625 17113 17115
subst 17102 17103 1626 17107 17116
subst 17102 1626 1626 16985 17117
* 1604 8289
+ 17100 4470
= 17119 17120
spec 17055 57 17056
spec 17121 1 17122
subst 5445 17101 1626 17118 17123
subst 5448 1594 1594 4606 5450
subst 5445 1771 1626 17124 17125
mp 1772 17098 17126
intro 17127
+ 1575 8
* 118 17129
= 17130 0
+ 14823 14823
+ 10632 17132
* 222 412
+ 17134 154
= 0 17135
= 17135 0
+ 17132 10632
+ 14783 14783
+ 17139 14775
= 17140 0
+ 10632 14823
+ 14823 17142
+ 14775 0
+ 14783 17144
+ 14775 14784
= 17145 17146
+ 14796 11
+ 8 14801
= 17148 17149
all 17150
spec 37 14823 2537
spec 17151 10632 17152
spec 17147 14823 17153
+ 14823 10632
+ 14823 17155
+ 14783 14775
+ 14783 17157
= 17158 14784
+ 0 14783
= 14784 17160
spec 18 14823 2537
spec 17161 10632 17162
refl 17156
law 17164
subst 17159 17155 17142 17163 17165
+ 17139 0
+ 14783 14784
= 17167 17168
+ 14796 8
+ 17170 0
= 17171 17148
all 17172
spec 26 14823 2537
spec 17173 14823 17174
spec 17169 10632 17175
subst 17141 17156 17143 17166 17176
subst 17141 17143 17133 17154 17177
+ 17132 76
+ 17139 154
= 17180 17167
refl 17179
law 17182
subst 17181 76 10632 14935 17183
+ 0 154
= 17135 17185
= 17134 0
* 1592 14823
* 1592 14783
= 17189 0
* 57 14823
+ 17191 17191
* 57 14783
+ 17193 17193
= 17194 0
+ 14823 17191
+ 14783 17193
= 17197 14784
spec 62 14823 2537
refl 17196
law 17200
subst 17198 17191 14823 17199 17201
+ 0 17193
= 17194 17203
refl 17192
law 17205
subst 17204 17191 14823 17199 17206
subst 17195 17196 17132 17202 17207
spec 10488 14823 10495
subst 17190 17192 17132 17208 17209
* 1592 75
* 1592 412
= 17212 10486
refl 17211
law 17214
subst 17213 75 14823 14904 17215
* 0 412
= 17134 17217
refl 1765
law 17219
subst 17218 222 1592 7962 17220
subst 17187 17211 17188 17216 17221
subst 17187 17188 17132 17210 17222
refl 1766
law 17224
subst 17186 1765 17132 17223 17225
subst 17137 17179 17138 17184 17226
subst 17137 17138 17133 17178 17227
subst 17136 1766 17133 17228 17225
+ 0 10349
* 20 17230
+ 8 10352
* 118 17232
= 17233 0
* 20 10349
+ 76 17235
* 118 10352
+ 154 17237
= 17238 0
+ 10632 17235
+ 14775 17237
= 17241 17144
= 17237 0
+ 75 75
+ 412 412
= 17245 0
+ 14823 75
+ 14783 412
= 17248 14784
refl 17247
law 17250
subst 17249 75 14823 14904 17251
+ 0 412
= 17245 17253
refl 17244
law 17255
subst 17254 75 14823 14904 17256
subst 17246 17247 17132 17252 17257
* 118 28
+ 412 317
= 17259 17260
* 133 11
+ 2153 11572
= 17262 17263
all 17264
spec 80 20 2537
spec 17265 8 17266
spec 17261 8 17267
subst 17243 17244 17132 17258 17268
refl 17240
law 17270
subst 17242 17235 17132 17269 17271
+ 0 17237
= 17238 17273
refl 17236
law 17275
subst 17274 76 10632 14935 17276
subst 17239 17240 17133 17272 17277
* 118 11
+ 154 317
= 17279 17280
spec 17265 0 17266
spec 17281 10349 17282
subst 17234 17236 17133 17278 17283
= 17130 317
= 17129 0
+ 10349 0
+ 10352 8
= 17288 0
+ 8 16
+ 8 119
= 10369 17291
all 17292
spec 37 8 2537
spec 17293 0 17294
spec 35 8 17295
+ 8 11
+ 20 21
= 17298 28
= 28 45
spec 18 8 2537
spec 17300 0 17301
refl 17297
law 17303
subst 17299 11 16 17302 17304
spec 10368 0 10373
subst 17289 17297 17290 17305 17306
subst 17289 17290 17230 17296 17307
= 17129 16
= 1575 0
= 1575 10632
refl 1762
law 17312
subst 17311 222 1592 7962 17313
subst 17310 10593 10349 10620 17314
refl 1763
law 17316
subst 17309 1762 10349 17315 17317
subst 17286 17287 17230 17308 17318
refl 1764
law 17320
subst 17285 1763 17230 17319 17321
subst 17131 17231 17133 17284 17322
subst 17131 17133 1766 17229 17323
gen 17324
gen 17325
gen 17326
mp 1770 17128 17327
intro 17328
s 1752
= 17330 0
spec 1571 1752 2537
subst 17331 1756 1758 2537 17332
= 1760 199
refl 1760
law 17335
subst 17334 1754 1752 2537 17336
subst 4466 17330 1758 17333 17337
mp 1761 17329 17338
intro 17339
= 1756 0
+ 1752 8015
= 17342 0
+ 1664 1
* 222 17344
+ 17345 1592
= 17346 0
= 17346 7967
= 17345 1586
spec 3 1664 2537
refl 17345
law 17351
subst 17349 17344 1664 17350 17352
refl 17346
law 17354
subst 17348 17345 1746 17353 17355
subst 17347 14324 14304 14328 17356
subst 17347 14304 1758 14323 17357
+ 1752 8060
+ 17345 295
= 17359 17360
+ 1746 8
+ 17362 8060
+ 17345 11
= 17363 17364
all 17365
+ 17362 1576
+ 1664 20
* 222 17368
+ 17369 11
= 17367 17370
all 17371
all 17372
spec 1584 1664 2537
spec 17373 1 17374
spec 17366 57 17375
spec 17361 57 17376
subst 17343 17346 1758 17358 17377
+ 1752 0
= 1756 17379
refl 1756
law 17381
subst 17380 57 8015 8099 17382
= 1756 1570
refl 1752
law 17385
subst 17384 1752 1752 17386 17382
subst 17341 1756 17342 17383 17387
subst 17341 17342 1758 17378 17388
mp 1759 17340 17389
intro 17390
= 1754 0
s 1747
= 17393 0
spec 1571 1747 2537
subst 17394 1751 1752 2537 17395
= 1754 199
refl 1754
law 17398
subst 17397 1749 1747 2537 17399
subst 17392 17393 1752 17396 17400
mp 1755 17391 17401
intro 17402
= 1751 0
+ 1747 8015
= 17405 0
+ 17345 5727
= 17407 0
= 0 1752
subst 17409 1752 1752 17386 17386
+ 1746 5727
= 17411 8783
refl 17411
law 17413
subst 17412 5727 57 5728 17414
= 17407 8336
refl 17407
law 17417
subst 17416 17345 1746 17353 17418
subst 17408 17411 1752 17415 17419
subst 17408 1752 1752 17410 17420
+ 1747 8060
+ 17345 5
= 17422 17423
spec 17366 1 17375
spec 17424 57 17425
subst 17406 17407 1752 17421 17426
= 1751 6933
refl 1751
law 17429
subst 17428 57 8015 8099 17430
= 1751 1570
subst 17432 1747 1747 6976 17430
subst 17404 1751 17405 17431 17433
subst 17404 17405 1752 17427 17434
mp 1753 17403 17435
intro 17436
= 1749 0
s 1741
= 17439 0
spec 1571 1741 2537
subst 17440 1745 1747 2537 17441
= 1749 199
refl 1749
law 17444
subst 17443 1743 1741 2537 17445
subst 17438 17439 1747 17442 17446
mp 1750 17437 17447
intro 17448
= 1745 0
+ 1741 8015
= 17451 0
+ 1659 1
* 222 17453
+ 17454 1592
= 17455 0
+ 1735 222
= 17457 0
+ 14660 1
= 17459 0
= 1747 8783
subst 17461 1 1 4529 6976
= 17459 2
refl 17459
law 17464
subst 17463 14660 1746 14673 17465
subst 17460 1747 1747 17462 17466
subst 17460 1747 1747 14663 17467
spec 1590 1659 2537
subst 17458 17459 1747 17468 17469
+ 1735 1592
= 17471 14633
refl 17471
law 17473
subst 17472 1592 222 7963 17474
= 17455 7967
= 17454 1586
spec 3 1659 2537
refl 17454
law 17479
subst 17477 17453 1659 17478 17480
refl 17455
law 17482
subst 17476 17454 1735 17481 17483
subst 17456 17471 17457 17475 17484
subst 17456 17457 1747 17470 17485
+ 1741 8060
+ 17454 295
= 17487 17488
+ 14682 8060
+ 17454 11
= 17490 17491
all 17492
spec 14693 1 14694
spec 17493 57 17494
spec 17489 57 17495
subst 17452 17455 1747 17486 17496
+ 1741 0
= 1745 17498
refl 1745
law 17500
subst 17499 57 8015 8099 17501
= 1745 1570
refl 1741
law 17504
subst 17503 1741 1741 17505 17501
subst 17450 1745 17451 17502 17506
subst 17450 17451 1747 17497 17507
mp 1748 17449 17508
intro 17509
= 1743 0
s 1736
= 17512 0
spec 1571 1736 2537
subst 17513 1740 1741 2537 17514
= 1743 199
refl 1743
law 17517
subst 17516 1738 1736 2537 17518
subst 17511 17512 1741 17515 17519
mp 1744 17510 17520
intro 17521
= 1740 0
+ 1736 8015
= 17524 0
+ 17454 5727
= 17526 0
= 0 1741
subst 17528 1741 1741 17505 17505
+ 1735 5727
= 17530 14633
refl 17530
law 17532
subst 17531 5727 57 5728 17533
= 17526 8336
refl 17526
law 17536
subst 17535 17454 1735 17481 17537
subst 17527 17530 1741 17534 17538
subst 17527 1741 1741 17529 17539
+ 1736 8060
+ 17454 5
= 17541 17542
spec 17493 1 17494
spec 17543 57 17544
subst 17525 17526 1741 17540 17545
= 1740 14616
refl 1740
law 17548
subst 17547 57 8015 8099 17549
= 1740 1570
subst 17551 1736 1736 14625 17549
subst 17523 1740 17524 17550 17552
subst 17523 17524 1741 17546 17553
mp 1742 17522 17554
intro 17555
= 1738 0
s 1730
= 17558 0
spec 1571 1730 2537
subst 17559 1734 1736 2537 17560
= 1738 199
refl 1738
law 17563
subst 17562 1732 1730 2537 17564
subst 17557 17558 1736 17561 17565
mp 1739 17556 17566
intro 17567
= 1734 0
+ 1730 8015
= 17570 0
+ 1653 1
* 222 17572
+ 17573 1592
= 17574 0
+ 1724 222
= 17576 0
* 222 1657
+ 17578 1
= 17579 0
subst 14622 1736 1736 14625 14625
= 1736 14633
subst 17582 1 1 4529 14625
= 17579 2
= 17578 1586
refl 17578
law 17586
subst 17585 1657 1659 2537 17587
refl 17579
law 17589
subst 17584 17578 1735 17588 17590
subst 17580 1736 1736 17583 17591
subst 17580 1736 1736 17581 17592
spec 1590 1653 2537
subst 17577 17579 1736 17593 17594
+ 1724 1592
+ 1724 0
= 17596 17597
refl 17596
law 17599
subst 17598 1592 222 7963 17600
= 17574 7967
= 17573 1586
spec 3 1653 2537
refl 17573
law 17605
subst 17603 17572 1653 17604 17606
refl 17574
law 17608
subst 17602 17573 1724 17607 17609
subst 17575 17596 17576 17601 17610
subst 17575 17576 1736 17595 17611
+ 1730 8060
+ 17573 295
= 17613 17614
+ 1724 8
+ 17616 8060
+ 17573 11
= 17617 17618
all 17619
+ 17616 1576
+ 1653 20
* 222 17622
+ 17623 11
= 17621 17624
all 17625
all 17626
spec 1584 1653 2537
spec 17627 1 17628
spec 17620 57 17629
spec 17615 57 17630
subst 17571 17574 1736 17612 17631
+ 1730 0
= 1734 17633
refl 1734
law 17635
subst 17634 57 8015 8099 17636
= 1734 1570
refl 1730
law 17639
subst 17638 1730 1730 17640 17636
subst 17569 1734 17570 17637 17641
subst 17569 17570 1736 17632 17642
mp 1737 17568 17643
intro 17644
= 1732 0
s 1725
= 17647 0
spec 1571 1725 2537
subst 17648 1729 1730 2537 17649
= 1732 199
refl 1732
law 17652
subst 17651 1727 1725 2537 17653
subst 17646 17647 1730 17650 17654
mp 1733 17645 17655
intro 17656
= 1729 0
+ 1725 8015
= 17659 0
+ 17573 5727
= 17661 0
= 0 1730
subst 17663 1730 1730 17640 17640
+ 1724 5727
= 17665 17597
refl 17665
law 17667
subst 17666 5727 57 5728 17668
= 17661 8336
refl 17661
law 17671
subst 17670 17573 1724 17607 17672
subst 17662 17665 1730 17669 17673
subst 17662 1730 1730 17664 17674
+ 1725 8060
+ 17573 5
= 17676 17677
spec 17620 1 17629
spec 17678 57 17679
subst 17660 17661 1730 17675 17680
+ 1725 0
= 1729 17682
refl 1729
law 17684
subst 17683 57 8015 8099 17685
= 1729 1570
refl 1725
law 17688
subst 17687 1725 1725 17689 17685
subst 17658 1729 17659 17686 17690
subst 17658 17659 1730 17681 17691
mp 1731 17657 17692
intro 17693
= 1727 0
s 1719
= 17696 0
spec 1571 1719 2537
subst 17697 1723 1725 2537 17698
= 1727 199
refl 1727
law 17701
subst 17700 1721 1719 2537 17702
subst 17695 17696 1725 17699 17703
mp 1728 17694 17704
intro 17705
= 1723 0
+ 1719 8015
= 17708 0
* 222 9770
+ 17710 1592
= 17711 0
+ 1713 222
= 17713 0
* 222 1652
+ 17715 1
= 17716 0
= 0 1725
subst 17718 1725 1725 17689 17689
= 1725 17597
subst 17720 1 1 4529 17689
= 17716 2
= 17715 1586
refl 17715
law 17724
subst 17723 1652 1653 2537 17725
refl 17716
law 17727
subst 17722 17715 1724 17726 17728
subst 17717 1725 1725 17721 17729
subst 17717 1725 1725 17719 17730
spec 1590 1648 2537
subst 17714 17716 1725 17731 17732
+ 1713 1592
= 17734 9389
refl 17734
law 17736
subst 17735 1592 222 7963 17737
= 17711 7967
= 17710 1586
refl 17710
law 17741
subst 17740 9770 1648 9771 17742
refl 17711
law 17744
subst 17739 17710 1713 17743 17745
subst 17712 17734 17713 17738 17746
subst 17712 17713 1725 17733 17747
+ 1719 8060
+ 17710 295
= 17749 17750
+ 1713 8
+ 17752 8060
+ 17710 11
= 17753 17754
all 17755
+ 17752 1576
+ 1648 20
* 222 17758
+ 17759 11
= 17757 17760
all 17761
all 17762
spec 1584 1648 2537
spec 17763 1 17764
spec 17756 57 17765
spec 17751 57 17766
subst 17709 17711 1725 17748 17767
+ 1719 0
= 1723 17769
refl 1723
law 17771
subst 17770 57 8015 8099 17772
= 1723 1570
refl 1719
law 17775
subst 17774 1719 1719 17776 17772
subst 17707 1723 17708 17773 17777
subst 17707 17708 1725 17768 17778
mp 1726 17706 17779
intro 17780
= 1721 0
s 1714
= 17783 0
spec 1571 1714 2537
subst 17784 1718 1719 2537 17785
= 1721 199
refl 1721
law 17788
subst 17787 1716 1714 2537 17789
subst 17782 17783 1719 17786 17790
mp 1722 17781 17791
intro 17792
= 1718 0
+ 1714 8015
= 17795 0
+ 17710 5727
= 17797 0
= 0 1719
subst 17799 1719 1719 17776 17776
+ 1713 5727
= 17801 9389
refl 17801
law 17803
subst 17802 5727 57 5728 17804
= 17797 8336
refl 17797
law 17807
subst 17806 17710 1713 17743 17808
subst 17798 17801 1719 17805 17809
subst 17798 1719 1719 17800 17810
+ 1714 8060
+ 17710 5
= 17812 17813
spec 17756 1 17765
spec 17814 57 17815
subst 17796 17797 1719 17811 17816
= 1718 9724
refl 1718
law 17819
subst 17818 57 8015 8099 17820
= 1718 1570
subst 17822 1714 1714 9413 17820
subst 17794 1718 17795 17821 17823
subst 17794 17795 1719 17817 17824
mp 1720 17793 17825
intro 17826
= 1716 0
s 1708
= 17829 0
spec 1571 1708 2537
subst 17830 1712 1714 2537 17831
= 1716 199
refl 1716
law 17834
subst 17833 1710 1708 2537 17835
subst 17828 17829 1714 17832 17836
mp 1717 17827 17837
intro 17838
= 1712 0
+ 1708 8015
= 17841 0
+ 1642 1
* 222 17843
+ 17844 1592
= 17845 0
+ 1702 222
= 17847 0
* 222 1646
+ 17849 1
= 17850 0
subst 9730 1714 1714 9413 9413
= 1714 9389
subst 17853 1 1 4529 9413
= 17850 2
= 17849 1586
refl 17849
law 17857
subst 17856 1646 1648 2537 17858
refl 17850
law 17860
subst 17855 17849 1713 17859 17861
subst 17851 1714 1714 17854 17862
subst 17851 1714 1714 17852 17863
spec 1590 1642 2537
subst 17848 17850 1714 17864 17865
+ 1702 1592
+ 1702 0
= 17867 17868
refl 17867
law 17870
subst 17869 1592 222 7963 17871
= 17845 7967
= 17844 1586
spec 3 1642 2537
refl 17844
law 17876
subst 17874 17843 1642 17875 17877
refl 17845
law 17879
subst 17873 17844 1702 17878 17880
subst 17846 17867 17847 17872 17881
subst 17846 17847 1714 17866 17882
+ 1708 8060
+ 17844 295
= 17884 17885
+ 1702 8
+ 17887 8060
+ 17844 11
= 17888 17889
all 17890
+ 17887 1576
+ 1642 20
* 222 17893
+ 17894 11
= 17892 17895
all 17896
all 17897
spec 1584 1642 2537
spec 17898 1 17899
spec 17891 57 17900
spec 17886 57 17901
subst 17842 17845 1714 17883 17902
+ 1708 0
= 1712 17904
refl 1712
law 17906
subst 17905 57 8015 8099 17907
= 1712 1570
refl 1708
law 17910
subst 17909 1708 1708 17911 17907
subst 17840 1712 17841 17908 17912
subst 17840 17841 1714 17903 17913
mp 1715 17839 17914
intro 17915
= 1710 0
s 1703
= 17918 0
spec 1571 1703 2537
subst 17919 1707 1708 2537 17920
= 1710 199
refl 1710
law 17923
subst 17922 1705 1703 2537 17924
subst 17917 17918 1708 17921 17925
mp 1711 17916 17926
intro 17927
= 1707 0
+ 1703 8015
= 17930 0
+ 17844 5727
= 17932 0
= 0 1708
subst 17934 1708 1708 17911 17911
+ 1702 5727
= 17936 17868
refl 17936
law 17938
subst 17937 5727 57 5728 17939
= 17932 8336
refl 17932
law 17942
subst 17941 17844 1702 17878 17943
subst 17933 17936 1708 17940 17944
subst 17933 1708 1708 17935 17945
+ 1703 8060
+ 17844 5
= 17947 17948
spec 17891 1 17900
spec 17949 57 17950
subst 17931 17932 1708 17946 17951
+ 1703 0
= 1707 17953
refl 1707
law 17955
subst 17954 57 8015 8099 17956
= 1707 1570
refl 1703
law 17959
subst 17958 1703 1703 17960 17956
subst 17929 1707 17930 17957 17961
subst 17929 17930 1708 17952 17962
mp 1709 17928 17963
intro 17964
= 1705 0
s 1697
= 17967 0
spec 1571 1697 2537
subst 17968 1701 1703 2537 17969
= 1705 199
refl 1705
law 17972
subst 17971 1699 1697 2537 17973
subst 17966 17967 1703 17970 17974
mp 1706 17965 17975
intro 17976
= 1701 0
+ 1697 8015
= 17979 0
* 222 6061
+ 17981 1592
= 17982 0
+ 1691 222
= 17984 0
* 222 1641
+ 17986 1
= 17987 0
= 0 1703
subst 17989 1703 1703 17960 17960
= 1703 17868
subst 17991 1 1 4529 17960
= 17987 2
= 17986 1586
refl 17986
law 17995
subst 17994 1641 1642 2537 17996
refl 17987
law 17998
subst 17993 17986 1702 17997 17999
subst 17988 1703 1703 17992 18000
subst 17988 1703 1703 17990 18001
spec 1590 1637 2537
subst 17985 17987 1703 18002 18003
+ 1691 1592
= 18005 8709
refl 18005
law 18007
subst 18006 1592 222 7963 18008
= 17982 7967
= 17981 1586
refl 17981
law 18012
subst 18011 6061 1637 6062 18013
refl 17982
law 18015
subst 18010 17981 1691 18014 18016
subst 17983 18005 17984 18009 18017
subst 17983 17984 1703 18004 18018
+ 1697 8060
+ 17981 295
= 18020 18021
+ 1691 8
+ 18023 8060
+ 17981 11
= 18024 18025
all 18026
+ 18023 1576
+ 1637 20
* 222 18029
+ 18030 11
= 18028 18031
all 18032
all 18033
spec 1584 1637 2537
spec 18034 1 18035
spec 18027 57 18036
spec 18022 57 18037
subst 17980 17982 1703 18019 18038
+ 1697 0
= 1701 18040
refl 1701
law 18042
subst 18041 57 8015 8099 18043
= 1701 1570
subst 18045 1697 1697 8718 18043
subst 17978 1701 17979 18044 18046
subst 17978 17979 1703 18039 18047
mp 1704 17977 18048
intro 18049
= 1699 0
s 1692
= 18052 0
spec 1571 1692 2537
subst 18053 1696 1697 2537 18054
= 1699 199
refl 1699
law 18057
subst 18056 1694 1692 2537 18058
subst 18051 18052 1697 18055 18059
mp 1700 18050 18060
intro 18061
= 1696 0
+ 1692 8015
= 18064 0
+ 17981 5727
= 18066 0
= 0 1697
subst 18068 1697 1697 8718 8718
+ 1691 5727
= 18070 8709
refl 18070
law 18072
subst 18071 5727 57 5728 18073
= 18066 8336
refl 18066
law 18076
subst 18075 17981 1691 18014 18077
subst 18067 18070 1697 18074 18078
subst 18067 1697 1697 18069 18079
+ 1692 8060
+ 17981 5
= 18081 18082
spec 18027 1 18036
spec 18083 57 18084
subst 18065 18066 1697 18080 18085
+ 1692 0
= 1696 18087
refl 1696
law 18089
subst 18088 57 8015 8099 18090
= 1696 1570
subst 18092 1692 1692 9432 18090
subst 18063 1696 18064 18091 18093
subst 18063 18064 1697 18086 18094
mp 1698 18062 18095
intro 18096
= 1694 0
s 1686
= 18099 0
spec 1571 1686 2537
subst 18100 1690 1692 2537 18101
= 1694 199
refl 1694
law 18104
subst 18103 1688 1686 2537 18105
subst 18098 18099 1692 18102 18106
mp 1695 18097 18107
intro 18108
= 1690 0
+ 1686 8015
= 18111 0
+ 1631 1
* 222 18113
+ 18114 1592
= 18115 0
+ 1680 222
= 18117 0
* 222 1635
+ 18119 1
= 18120 0
= 1692 8709
subst 18122 1 1 4529 9432
= 18120 2
= 18119 1586
refl 18119
law 18126
subst 18125 1635 1637 2537 18127
refl 18120
law 18129
subst 18124 18119 1691 18128 18130
subst 18121 1692 1692 18123 18131
subst 18121 1692 1692 9433 18132
spec 1590 1631 2537
subst 18118 18120 1692 18133 18134
+ 1680 1592
+ 1680 0
= 18136 18137
refl 18136
law 18139
subst 18138 1592 222 7963 18140
= 18115 7967
= 18114 1586
spec 3 1631 2537
refl 18114
law 18145
subst 18143 18113 1631 18144 18146
refl 18115
law 18148
subst 18142 18114 1680 18147 18149
subst 18116 18136 18117 18141 18150
subst 18116 18117 1692 18135 18151
+ 1686 8060
+ 18114 295
= 18153 18154
+ 1680 8
+ 18156 8060
+ 18114 11
= 18157 18158
all 18159
+ 18156 1576
+ 1631 20
* 222 18162
+ 18163 11
= 18161 18164
all 18165
all 18166
spec 1584 1631 2537
spec 18167 1 18168
spec 18160 57 18169
spec 18155 57 18170
subst 18112 18115 1692 18152 18171
+ 1686 0
= 1690 18173
refl 1690
law 18175
subst 18174 57 8015 8099 18176
= 1690 1570
refl 1686
law 18179
subst 18178 1686 1686 18180 18176
subst 18110 1690 18111 18177 18181
subst 18110 18111 1692 18172 18182
mp 1693 18109 18183
intro 18184
= 1688 0
s 1681
= 18187 0
spec 1571 1681 2537
subst 18188 1685 1686 2537 18189
= 1688 199
refl 1688
law 18192
subst 18191 1683 1681 2537 18193
subst 18186 18187 1686 18190 18194
mp 1689 18185 18195
intro 18196
= 1685 0
+ 1681 8015
= 18199 0
+ 18114 5727
= 18201 0
= 0 1686
subst 18203 1686 1686 18180 18180
+ 1680 5727
= 18205 18137
refl 18205
law 18207
subst 18206 5727 57 5728 18208
= 18201 8336
refl 18201
law 18211
subst 18210 18114 1680 18147 18212
subst 18202 18205 1686 18209 18213
subst 18202 1686 1686 18204 18214
+ 1681 8060
+ 18114 5
= 18216 18217
spec 18160 1 18169
spec 18218 57 18219
subst 18200 18201 1686 18215 18220
+ 1681 0
= 1685 18222
refl 1685
law 18224
subst 18223 57 8015 8099 18225
= 1685 1570
refl 1681
law 18228
subst 18227 1681 1681 18229 18225
subst 18198 1685 18199 18226 18230
subst 18198 18199 1686 18221 18231
mp 1687 18197 18232
intro 18233
= 1683 0
s 1675
= 18236 0
spec 1571 1675 2537
subst 18237 1679 1681 2537 18238
= 1683 199
refl 1683
law 18241
subst 18240 1677 1675 2537 18242
subst 18235 18236 1681 18239 18243
mp 1684 18234 18244
intro 18245
= 1679 0
+ 1675 8015
= 18248 0
* 222 4560
+ 18250 1592
= 18251 0
+ 1669 222
= 18253 0
* 222 1630
+ 18255 1
= 18256 0
= 0 1681
subst 18258 1681 1681 18229 18229
= 1681 18137
subst 18260 1 1 4529 18229
= 18256 2
= 18255 1586
refl 18255
law 18264
subst 18263 1630 1631 2537 18265
refl 18256
law 18267
subst 18262 18255 1680 18266 18268
subst 18257 1681 1681 18261 18269
subst 18257 1681 1681 18259 18270
spec 1590 1626 2537
subst 18254 18256 1681 18271 18272
+ 1669 1592
= 18274 9655
refl 18274
law 18276
subst 18275 1592 222 7963 18277
= 18251 7967
= 18250 1586
refl 18250
law 18281
subst 18280 4560 1626 4561 18282
refl 18251
law 18284
subst 18279 18250 1669 18283 18285
subst 18252 18274 18253 18278 18286
subst 18252 18253 1681 18273 18287
+ 1675 8060
+ 18250 295
= 18289 18290
+ 9393 8060
+ 18250 11
= 18292 18293
all 18294
spec 9404 1 9405
spec 18295 57 18296
spec 18291 57 18297
subst 18249 18251 1681 18288 18298
= 1679 9410
refl 1679
law 18301
subst 18300 57 8015 8099 18302
= 1679 1570
subst 18304 1675 1675 9420 18302
subst 18247 1679 18248 18303 18305
subst 18247 18248 1681 18299 18306
mp 1682 18246 18307
intro 18308
= 1677 0
= 5123 0
spec 1571 1670 2537
subst 18311 1674 1675 2537 18312
= 1677 199
refl 1677
law 18315
subst 18314 1672 1670 2537 18316
subst 18310 5123 1675 18313 18317
mp 1678 18309 18318
intro 18319
= 1674 0
+ 1670 8015
= 18322 0
+ 18250 5727
= 18324 0
= 0 1675
subst 18326 1675 1675 9420 9420
+ 1669 5727
= 18328 9655
refl 18328
law 18330
subst 18329 5727 57 5728 18331
= 18324 8336
refl 18324
law 18334
subst 18333 18250 1669 18283 18335
subst 18325 18328 1675 18332 18336
subst 18325 1675 1675 18327 18337
+ 1670 8060
+ 18250 5
= 18339 18340
spec 18295 1 18296
spec 18341 57 18342
subst 18323 18324 1675 18338 18343
= 1674 4551
refl 1674
law 18346
subst 18345 57 8015 8099 18347
= 1674 1570
subst 18349 1670 1670 4651 18347
subst 18321 1674 18322 18348 18350
subst 18321 18322 1675 18344 18351
mp 1676 18320 18352
intro 18353
= 1672 0
s 1664
= 18356 0
spec 1571 1664 2537
subst 18357 1668 1670 2537 18358
= 1672 199
refl 1672
law 18361
subst 18360 1666 1664 2537 18362
subst 18355 18356 1670 18359 18363
mp 1673 18354 18364
intro 18365
= 1668 0
+ 1664 8015
= 18368 0
+ 1620 1
* 222 18370
+ 18371 1592
= 18372 0
+ 1658 222
= 18374 0
* 222 1624
+ 18376 1
= 18377 0
subst 5275 1670 1670 4651 4651
= 1670 9655
subst 18380 1 1 4529 4651
= 18377 2
= 18376 1586
refl 18376
law 18384
subst 18383 1624 1626 2537 18385
refl 18377
law 18387
subst 18382 18376 1669 18386 18388
subst 18378 1670 1670 18381 18389
subst 18378 1670 1670 18379 18390
spec 1590 1620 2537
subst 18375 18377 1670 18391 18392
+ 1658 1592
= 18394 8869
refl 18394
law 18396
subst 18395 1592 222 7963 18397
= 18372 7967
= 18371 1586
spec 3 1620 2537
refl 18371
law 18402
subst 18400 18370 1620 18401 18403
refl 18372
law 18405
subst 18399 18371 1658 18404 18406
subst 18373 18394 18374 18398 18407
subst 18373 18374 1670 18393 18408
+ 1664 8060
+ 18371 295
= 18410 18411
+ 1658 8
+ 18413 8060
+ 18371 11
= 18414 18415
all 18416
+ 18413 1576
+ 1620 20
* 222 18419
+ 18420 11
= 18418 18421
all 18422
all 18423
spec 1584 1620 2537
spec 18424 1 18425
spec 18417 57 18426
spec 18412 57 18427
subst 18369 18372 1670 18409 18428
+ 1664 0
= 1668 18430
refl 1668
law 18432
subst 18431 57 8015 8099 18433
= 1668 1570
subst 18435 1664 1664 6961 18433
subst 18367 1668 18368 18434 18436
subst 18367 18368 1670 18429 18437
mp 1671 18366 18438
intro 18439
= 1666 0
s 1659
= 18442 0
spec 1571 1659 2537
subst 18443 1663 1664 2537 18444
= 1666 199
refl 1666
law 18447
subst 18446 1661 1659 2537 18448
subst 18441 18442 1664 18445 18449
mp 1667 18440 18450
intro 18451
= 1663 0
+ 1659 8015
= 18454 0
+ 18371 5727
= 18456 0
= 18456 8336
refl 18456
law 18459
subst 18458 18371 1658 18404 18460
subst 18457 8868 1664 8873 18461
subst 18457 1664 1664 8867 18462
+ 1659 8060
+ 18371 5
= 18464 18465
spec 18417 1 18426
spec 18466 57 18467
subst 18455 18456 1664 18463 18468
subst 6943 57 8015 8099 6945
= 1663 1570
subst 18471 1659 1659 14751 6945
subst 18453 1663 18454 18470 18472
subst 18453 18454 1664 18469 18473
mp 1665 18452 18474
intro 18475
= 1661 0
s 1653
= 18478 0
spec 1571 1653 2537
subst 18479 1657 1659 2537 18480
= 1661 199
refl 1661
law 18483
subst 18482 1655 1653 2537 18484
subst 18477 18478 1659 18481 18485
mp 1662 18476 18486
intro 18487
= 1657 0
+ 1653 8015
= 18490 0
* 222 4722
+ 18492 1592
= 18493 0
+ 1647 222
= 18495 0
+ 8863 1
= 18497 0
= 1659 8869
subst 18499 1 1 4529 14751
= 18497 2
refl 18497
law 18502
subst 18501 8863 1658 8878 18503
subst 18498 1659 1659 18500 18504
subst 18498 1659 1659 14752 18505
spec 1590 1615 2537
subst 18496 18497 1659 18506 18507
+ 1647 1592
= 18509 8834
refl 18509
law 18511
subst 18510 1592 222 7963 18512
= 18493 7967
= 18492 1586
refl 18492
law 18516
subst 18515 4722 1615 4723 18517
refl 18493
law 18519
subst 18514 18492 1647 18518 18520
subst 18494 18509 18495 18513 18521
subst 18494 18495 1659 18508 18522
+ 1653 8060
+ 18492 295
= 18524 18525
+ 8887 8060
+ 18492 11
= 18527 18528
all 18529
spec 8898 1 8899
spec 18530 57 18531
spec 18526 57 18532
subst 18491 18493 1659 18523 18533
+ 1653 0
= 1657 18535
refl 1657
law 18537
subst 18536 57 8015 8099 18538
= 1657 1570
refl 1653
law 18541
subst 18540 1653 1653 18542 18538
subst 18489 1657 18490 18539 18543
subst 18489 18490 1659 18534 18544
mp 1660 18488 18545
intro 18546
= 1655 0
s 1648
= 18549 0
spec 1571 1648 2537
subst 18550 1652 1653 2537 18551
= 1655 199
refl 1655
law 18554
subst 18553 1650 1648 2537 18555
subst 18548 18549 1653 18552 18556
mp 1656 18547 18557
intro 18558
= 1652 0
+ 1648 8015
= 18561 0
+ 18492 5727
= 18563 0
= 0 1653
subst 18565 1653 1653 18542 18542
+ 1647 5727
= 18567 8834
refl 18567
law 18569
subst 18568 5727 57 5728 18570
= 18563 8336
refl 18563
law 18573
subst 18572 18492 1647 18518 18574
subst 18564 18567 1653 18571 18575
subst 18564 1653 1653 18566 18576
+ 1648 8060
+ 18492 5
= 18578 18579
spec 18530 1 18531
spec 18580 57 18581
subst 18562 18563 1653 18577 18582
= 1652 8817
refl 1652
law 18585
subst 18584 57 8015 8099 18586
= 1652 1570
subst 18588 1648 1648 8826 18586
subst 18560 1652 18561 18587 18589
subst 18560 18561 1653 18583 18590
mp 1654 18559 18591
intro 18592
= 1650 0
s 1642
= 18595 0
spec 1571 1642 2537
subst 18596 1646 1648 2537 18597
= 1650 199
refl 1650
law 18600
subst 18599 1644 1642 2537 18601
subst 18594 18595 1648 18598 18602
mp 1651 18593 18603
intro 18604
= 1646 0
+ 1642 8015
= 18607 0
+ 1609 1
* 222 18609
+ 18610 1592
= 18611 0
+ 1636 222
= 18613 0
* 222 1613
+ 18615 1
= 18616 0
subst 8823 1648 1648 8826 8826
= 1648 8834
subst 18619 1 1 4529 8826
= 18616 2
= 18615 1586
refl 18615
law 18623
subst 18622 1613 1615 2537 18624
refl 18616
law 18626
subst 18621 18615 1647 18625 18627
subst 18617 1648 1648 18620 18628
subst 18617 1648 1648 18618 18629
spec 1590 1609 2537
subst 18614 18616 1648 18630 18631
+ 1636 1592
= 18633 7888
refl 18633
law 18635
subst 18634 1592 222 7963 18636
= 18611 7967
= 18610 1586
spec 3 1609 2537
refl 18610
law 18641
subst 18639 18609 1609 18640 18642
refl 18611
law 18644
subst 18638 18610 1636 18643 18645
subst 18612 18633 18613 18637 18646
subst 18612 18613 1648 18632 18647
+ 1642 8060
+ 18610 295
= 18649 18650
+ 8973 8060
+ 18610 11
= 18652 18653
all 18654
spec 8984 1 8985
spec 18655 57 18656
spec 18651 57 18657
subst 18608 18611 1648 18648 18658
+ 1642 0
= 1646 18660
refl 1646
law 18662
subst 18661 57 8015 8099 18663
= 1646 1570
refl 1642
law 18666
subst 18665 1642 1642 18667 18663
subst 18606 1646 18607 18664 18668
subst 18606 18607 1648 18659 18669
mp 1649 18605 18670
intro 18671
= 1644 0
= 6094 0
spec 1571 1637 2537
subst 18674 1641 1642 2537 18675
= 1644 199
refl 1644
law 18678
subst 18677 1639 1637 2537 18679
subst 18673 6094 1642 18676 18680
mp 1645 18672 18681
intro 18682
= 1641 0
+ 1637 8015
= 18685 0
+ 18610 5727
= 18687 0
= 0 1642
subst 18689 1642 1642 18667 18667
+ 1636 5727
= 18691 7888
refl 18691
law 18693
subst 18692 5727 57 5728 18694
= 18687 8336
refl 18687
law 18697
subst 18696 18610 1636 18643 18698
subst 18688 18691 1642 18695 18699
subst 18688 1642 1642 18690 18700
+ 1637 8060
+ 18610 5
= 18702 18703
spec 18655 1 18656
spec 18704 57 18705
subst 18686 18687 1642 18701 18706
= 1641 6063
refl 1641
law 18709
subst 18708 57 8015 8099 18710
= 1641 1570
subst 18712 1637 1637 6082 18710
subst 18684 1641 18685 18711 18713
subst 18684 18685 1642 18707 18714
mp 1643 18683 18715
intro 18716
= 1639 0
= 1639 199
subst 18719 1633 1631 2537 6059
subst 18718 6133 1637 6138 18720
mp 1640 18717 18721
intro 18722
= 1635 0
+ 1631 8015
= 18725 0
* 222 4571
+ 18727 1592
= 18728 0
+ 1625 222
= 18730 0
+ 15527 1
= 18732 0
= 1637 7888
subst 18734 1 1 4529 6082
= 18732 2
refl 18732
law 18737
subst 18736 15527 1636 15534 18738
subst 18733 1637 1637 18735 18739
subst 18733 1637 1637 9484 18740
spec 1590 1604 2537
subst 18731 18732 1637 18741 18742
+ 1625 1592
= 18744 9703
refl 18744
law 18746
subst 18745 1592 222 7963 18747
= 18728 7967
= 18727 1586
refl 18727
law 18751
subst 18750 4571 1604 4572 18752
refl 18728
law 18754
subst 18749 18727 1625 18753 18755
subst 18729 18744 18730 18748 18756
subst 18729 18730 1637 18743 18757
+ 1631 8060
+ 18727 295
= 18759 18760
+ 9452 8060
+ 18727 11
= 18762 18763
all 18764
spec 9463 1 9464
spec 18765 57 18766
spec 18761 57 18767
subst 18726 18728 1637 18758 18768
+ 1631 0
= 1635 18770
refl 1635
law 18772
subst 18771 57 8015 8099 18773
= 1635 1570
subst 18775 1631 1631 6147 18773
subst 18724 1635 18725 18774 18776
subst 18724 18725 1637 18769 18777
mp 1638 18723 18778
intro 18779
= 1633 0
= 1633 199
refl 1633
law 18783
subst 18782 1628 1626 2537 18784
subst 18781 5294 1631 6317 18785
mp 1634 18780 18786
intro 18787
= 1630 0
+ 1626 8015
= 18790 0
+ 18727 5727
= 18792 0
subst 6314 1631 1631 6147 6147
+ 1625 5727
= 18795 9703
refl 18795
law 18797
subst 18796 5727 57 5728 18798
= 18792 8336
refl 18792
law 18801
subst 18800 18727 1625 18753 18802
subst 18793 18795 1631 18799 18803
subst 18793 1631 1631 18794 18804
+ 1626 8060
+ 18727 5
= 18806 18807
spec 18765 1 18766
spec 18808 57 18809
subst 18791 18792 1631 18805 18810
subst 6141 57 8015 8099 6143
= 1630 1570
subst 18813 1626 1626 4636 6143
subst 18789 1630 18790 18812 18814
subst 18789 18790 1631 18811 18815
mp 1632 18788 18816
intro 18817
= 1628 0
= 1628 199
refl 1628
law 18821
subst 18820 1622 1620 2537 18822
subst 18819 6483 1626 6486 18823
mp 1629 18818 18824
intro 18825
= 1624 0
+ 1620 8015
= 18828 0
+ 1598 1
* 222 18830
+ 18831 1592
= 18832 0
+ 1614 222
= 18834 0
* 222 1602
+ 18836 1
= 18837 0
subst 5446 1626 1626 4636 4636
= 1626 9703
subst 18840 1 1 4529 4636
= 18837 2
= 18836 1586
refl 18836
law 18844
subst 18843 1602 1604 2537 18845
refl 18837
law 18847
subst 18842 18836 1625 18846 18848
subst 18838 1626 1626 18841 18849
subst 18838 1626 1626 18839 18850
spec 1590 1598 2537
subst 18835 18837 1626 18851 18852
+ 1614 1592
= 18854 8920
refl 18854
law 18856
subst 18855 1592 222 7963 18857
= 18832 7967
= 18831 1586
spec 3 1598 2537
refl 18831
law 18862
subst 18860 18830 1598 18861 18863
refl 18832
law 18865
subst 18859 18831 1614 18864 18866
subst 18833 18854 18834 18858 18867
subst 18833 18834 1626 18853 18868
+ 1620 8060
+ 18831 295
= 18870 18871
+ 1614 8
+ 18873 8060
+ 18831 11
= 18874 18875
all 18876
+ 18873 1576
+ 1598 20
* 222 18879
+ 18880 11
= 18878 18881
all 18882
all 18883
spec 1584 1598 2537
spec 18884 1 18885
spec 18877 57 18886
spec 18872 57 18887
subst 18829 18832 1626 18869 18888
+ 1620 0
= 1624 18890
refl 1624
law 18892
subst 18891 57 8015 8099 18893
= 1624 1570
subst 18895 1620 1620 6495 18893
subst 18827 1624 18828 18894 18896
subst 18827 18828 1626 18889 18897
mp 1627 18826 18898
intro 18899
= 1622 0
= 1622 199
refl 1622
law 18903
subst 18902 1617 1615 2537 18904
subst 18901 4766 1620 6667 18905
mp 1623 18900 18906
intro 18907
= 1619 0
+ 1615 8015
= 18910 0
+ 18831 5727
= 18912 0
= 18912 8336
refl 18912
law 18915
subst 18914 18831 1614 18864 18916
subst 18913 14402 1620 14406 18917
subst 18913 1620 1620 14401 18918
+ 1615 8060
+ 18831 5
= 18920 18921
spec 18877 1 18886
spec 18922 57 18923
subst 18911 18912 1620 18919 18924
subst 6489 57 8015 8099 6491
= 1619 1570
subst 18927 1615 1615 4754 6491
subst 18909 1619 18910 18926 18928
subst 18909 18910 1620 18925 18929
mp 1621 18908 18930
intro 18931
= 1617 0
= 1617 199
subst 18934 1611 1609 2537 4720
subst 18933 4829 1615 4834 18935
mp 1618 18932 18936
intro 18937
= 1613 0
+ 1609 8015
= 18940 0
* 222 4582
+ 18942 1592
= 18943 0
+ 1603 222
= 18945 0
+ 14398 1
= 18947 0
= 1615 8920
subst 18949 1 1 4529 4754
= 18947 2
refl 18947
law 18952
subst 18951 14398 1614 14411 18953
subst 18948 1615 1615 18950 18954
subst 18948 1615 1615 16873 18955
spec 1590 1594 2537
subst 18946 18947 1615 18956 18957
+ 1603 1592
= 18959 7978
refl 18959
law 18961
subst 18960 1592 222 7963 18962
= 18943 7967
= 18942 1586
refl 18942
law 18966
subst 18965 4582 1594 4583 18967
refl 18943
law 18969
subst 18964 18942 1603 18968 18970
subst 18944 18959 18945 18963 18971
subst 18944 18945 1615 18958 18972
+ 1609 8060
+ 18942 295
= 18974 18975
+ 9028 8060
+ 18942 11
= 18977 18978
all 18979
spec 9039 1 9040
spec 18980 57 18981
spec 18976 57 18982
subst 18941 18943 1615 18973 18983
= 1613 9045
refl 1613
law 18986
subst 18985 57 8015 8099 18987
= 1613 1570
subst 18989 1609 1609 4843 18987
subst 18939 1613 18940 18988 18990
subst 18939 18940 1615 18984 18991
mp 1616 18938 18992
intro 18993
= 1611 0
= 1611 199
refl 1611
law 18997
subst 18996 1606 1604 2537 18998
subst 18995 5056 1609 5061 18999
mp 1612 18994 19000
intro 19001
= 1608 0
+ 1604 8015
= 19004 0
+ 18942 5727
= 19006 0
= 19006 8336
refl 19006
law 19009
subst 19008 18942 1603 18968 19010
subst 19007 9527 1609 9531 19011
subst 19007 1609 1609 9526 19012
+ 1604 8060
+ 18942 5
= 19014 19015
spec 18980 1 18981
spec 19016 57 19017
subst 19005 19006 1609 19013 19018
subst 4837 57 8015 8099 4839
= 1608 1570
subst 19021 1604 1604 4621 4839
subst 19003 1608 19004 19020 19022
subst 19003 19004 1609 19019 19023
mp 1610 19002 19024
intro 19025
= 1606 0
= 1606 199
subst 19028 1600 1598 2537 11451
subst 19027 5227 1604 5232 19029
mp 1607 19026 19030
intro 19031
= 1602 0
+ 1598 8015
= 19034 0
* 222 7949
+ 19036 1592
= 19037 0
+ 1593 222
= 19039 0
+ 9523 1
= 19041 0
subst 5229 1604 1604 4621 4621
= 1604 7978
subst 19044 1 1 4529 4621
= 19041 2
refl 19041
law 19047
subst 19046 9523 1603 9536 19048
subst 19042 1604 1604 19045 19049
subst 19042 1604 1604 19043 19050
spec 1590 57 2537
subst 19040 19041 1604 19051 19052
+ 1593 1592
= 19054 8289
refl 19054
law 19056
subst 19055 1592 222 7963 19057
= 19037 7967
= 19036 1586
spec 3 57 2537
refl 19036
law 19062
subst 19060 7949 57 19061 19063
refl 19037
law 19065
subst 19059 19036 1593 19064 19066
subst 19038 19054 19039 19058 19067
subst 19038 19039 1604 19053 19068
+ 1598 8060
+ 19036 295
= 19070 19071
+ 9084 8060
+ 19036 11
= 19073 19074
all 19075
spec 9095 1 9096
spec 19076 57 19077
spec 19072 57 19078
subst 19035 19037 1604 19069 19079
+ 1598 0
= 1602 19081
refl 1602
law 19083
subst 19082 57 8015 8099 19084
= 1602 1570
subst 19086 1598 1598 4739 19084
subst 19033 1602 19034 19085 19087
subst 19033 19034 1604 19080 19088
mp 1605 19032 19089
intro 19090
subst 10564 222 1594 2537 10566
subst 10535 5398 1598 5403 19092
mp 1601 19091 19093
intro 19094
= 1597 0
+ 1594 8015
= 19097 0
+ 19036 5727
= 19099 0
subst 5400 1598 1598 4739 4739
+ 1593 5727
= 19102 8289
refl 19102
law 19104
subst 19103 5727 57 5728 19105
= 19099 8336
refl 19099
law 19108
subst 19107 19036 1593 19064 19109
subst 19100 19102 1598 19106 19110
subst 19100 1598 1598 19101 19111
+ 1594 8060
+ 19036 5
= 19113 19114
spec 19076 1 19077
spec 19115 57 19116
subst 19098 19099 1598 19112 19117
subst 4733 57 8015 8099 4735
= 1597 1570
subst 19120 1594 1594 4606 4735
subst 19096 1597 19097 19119 19121
subst 19096 19097 1598 19118 19122
mp 1599 19095 19123
intro 19124
mp 1596 19125 5574
intro 19126
+ 8015 8015
= 19128 0
* 222 7866
+ 19130 1592
= 19131 0
+ 8014 222
= 19133 0
* 222 5727
+ 19135 1
= 19136 0
subst 5568 1594 1594 4606 4606
= 1594 8289
subst 19139 1 1 4529 4606
= 19136 2
= 19135 1586
refl 19135
law 19143
subst 19142 5727 57 5728 19144
refl 19136
law 19146
subst 19141 19135 1593 19145 19147
subst 19137 1594 1594 19140 19148
subst 19137 1594 1594 19138 19149
spec 1590 1 2537
subst 19134 19136 1594 19150 19151
+ 8014 1592
= 19153 8060
refl 19153
law 19155
subst 19154 1592 222 7963 19156
= 19131 7967
= 19130 1586
spec 6 1 2537
refl 19130
law 19161
subst 19159 7866 1 19160 19162
refl 19131
law 19164
subst 19158 19130 8014 19163 19165
subst 19132 19153 19133 19157 19166
subst 19132 19133 1594 19152 19167
+ 8015 8060
+ 19130 295
= 19169 19170
+ 9162 8060
+ 19130 11
= 19172 19173
all 19174
spec 9173 1 9174
spec 19175 57 19176
spec 19171 57 19177
subst 19129 19131 1594 19168 19178
+ 8015 57
= 19180 9179
refl 19180
law 19182
subst 19181 57 8015 8099 19183
= 1592 1570
subst 19185 57 8015 8099 7961
subst 7948 19180 19128 19184 19186
subst 7948 19128 1594 19179 19187
mp 1595 19127 19188
intro 19189
+ 1762 222
= 19191 0
+ 0 0
+ 57 19193
+ 57 19194
+ 8 57
* 222 19196
+ 19197 1
= 0 19198
= 19198 0
+ 19195 1
add0 19195
law 19202
= 19198 2
= 19197 0
* 1592 295
* 1592 10489
= 19207 0
+ 295 295
+ 10489 10489
= 19210 0
+ 0 295
+ 57 19212
+ 8 10489
+ 57 19214
= 19215 295
+ 8 295
= 19217 10541
spec 37 0 2537
spec 36 57 19219
spec 19218 0 19220
refl 19213
law 19222
subst 19216 19212 19194 19221 19223
spec 10543 0 10544
spec 10542 295 19225
subst 19211 19213 19195 19224 19226
* 57 295
+ 19228 19228
* 57 10489
+ 19230 19230
= 19231 0
+ 295 19228
+ 10489 19230
= 19234 10540
= 19230 0
+ 16648 61
+ 16648 224
= 19238 0
+ 57 61
+ 57 224
= 19241 295
spec 62 0 2537
refl 19240
law 19244
subst 19242 61 0 19243 19245
+ 0 224
= 19238 19247
spec 62 57 2537
refl 19237
law 19250
subst 19248 16648 57 19249 19251
subst 19239 19240 295 19246 19252
= 19228 19237
spec 10461 57 10462
spec 19254 0 19255
subst 19236 19237 295 19253 19256
refl 19233
law 19258
subst 19235 19228 295 19257 19259
+ 0 19230
= 19231 19261
refl 19229
law 19263
subst 19262 19228 295 19257 19264
subst 19232 19233 19209 19260 19265
spec 10488 295 10495
subst 19208 19229 19209 19266 19267
subst 19208 19209 19195 19227 19268
* 1592 1570
* 1592 19196
= 19271 10486
spec 18 0 2537
spec 17 57 19273
refl 19270
law 19275
subst 19272 1570 295 19274 19276
* 0 19196
= 19197 19278
refl 1588
law 19280
subst 19279 222 1592 7962 19281
subst 19205 19270 19206 19277 19282
subst 19205 19206 19195 19269 19283
refl 1589
law 19285
subst 19204 1588 19195 19284 19286
subst 19200 19201 19195 19203 19287
subst 19199 1589 19195 19288 19286
+ 19193 1592
+ 10349 1592
= 19291 0
+ 0 10538
+ 57 10489
+ 8 19294
= 19295 0
spec 19218 295 19220
subst 19296 19213 19195 19224 19297
+ 0 7967
+ 8 1592
+ 8 19300
= 19301 11
= 19300 0
+ 57 1570
+ 57 19196
= 19305 295
refl 19304
law 19307
subst 19306 1570 295 19274 19308
spec 19218 57 19220
subst 19303 19304 10538 19309 19310
refl 19299
law 19312
subst 19302 7967 10538 19311 19313
= 17287 17297
spec 26 0 2537
spec 25 0 19316
spec 19315 1592 19317
subst 19292 19299 19293 19314 19318
subst 19292 19293 19195 19298 19319
+ 19193 222
+ 10349 222
= 19322 17287
refl 19321
law 19324
subst 19323 222 1592 7962 19325
+ 0 222
= 19191 19327
= 1762 0
= 10593 0
= 10603 0
+ 0 61
= 10606 11
refl 19332
law 19334
subst 19333 61 0 19243 19335
= 10603 19247
refl 10487
law 19338
subst 19337 61 0 19243 19339
subst 19331 19332 19193 19336 19340
spec 10488 0 10495
subst 19330 10487 19193 19341 19342
= 1762 70
refl 1586
law 19345
subst 19344 222 1592 7962 19346
subst 19329 10486 19193 19343 19347
refl 1587
law 19349
subst 19328 1586 19193 19348 19350
subst 19192 19321 19290 19326 19351
subst 19192 19290 19195 19320 19352
subst 19192 19195 1589 19289 19353
gen 19354
mp 1591 19190 19355
intro 19356
+ 10244 20
+ 19358 1574
= 19359 0
+ 118 118
+ 20 19361
+ 20 19362
+ 8 19363
+ 0 19364
+ 133 118
* 222 19366
+ 19367 21
= 0 19368
= 19368 0
+ 19363 16
+ 118 10339
+ 118 19372
+ 8 20
+ 19373 19374
= 19375 0
+ 8 19362
+ 0 19377
+ 20 19378
+ 20 19372
+ 8 19380
+ 118 19381
= 19382 0
+ 20 19377
+ 0 19384
+ 118 19380
+ 8 19386
= 19387 11
+ 118 28
+ 20 119
= 19389 19390
+ 133 11
+ 8 134
= 19392 19393
all 19394
spec 37 20 2537
spec 19395 8 19396
spec 19391 19362 19397
refl 19385
law 19399
subst 19388 19384 19364 19398 19400
spec 19395 0 19396
spec 17292 19377 19402
subst 19383 19385 19365 19401 19403
+ 19362 16
+ 20 19405
+ 19372 19374
+ 118 19407
= 19408 119
= 19407 0
+ 8 19361
+ 0 19411
+ 20 19412
+ 20 10339
+ 8 19414
+ 118 19415
= 19416 0
+ 20 19411
+ 0 19418
+ 118 19414
+ 8 19420
= 19421 11
spec 19391 19361 19397
refl 19419
law 19424
subst 19422 19418 19377 19423 19425
spec 17292 19411 19402
subst 19417 19419 19378 19426 19427
+ 19361 16
+ 20 19429
+ 10339 19374
+ 118 19431
= 19432 119
= 19431 0
+ 8 118
+ 0 19435
+ 118 19436
+ 20 133
+ 8 19438
+ 133 19439
= 19440 0
+ 118 19435
+ 0 19442
+ 133 19438
+ 8 19444
= 19445 11
+ 133 28
+ 20 134
= 19447 19448
+ 258 11
+ 8 3260
= 19450 19451
all 19452
spec 37 118 2537
spec 19453 8 19454
spec 19449 118 19455
refl 19443
law 19457
subst 19446 19442 19411 19456 19458
spec 19453 0 19454
spec 19394 19435 19460
subst 19441 19443 19412 19459 19461
+ 118 16
+ 118 19463
+ 133 19374
+ 133 19465
= 19466 134
= 19465 0
+ 0 141
+ 8 139
= 19470 11
spec 15198 8 15199
refl 19469
law 19473
subst 19471 141 19435 19472 19474
spec 19394 8 19460
subst 19468 19469 19436 19475 19476
refl 19464
law 19478
subst 19467 19463 19436 19477 19479
+ 10339 0
+ 133 134
= 19481 19482
+ 538 0
= 19484 19450
all 19485
spec 26 118 2537
spec 19486 118 19487
spec 19483 16 19488
subst 19434 19464 19437 19480 19489
subst 19434 19437 19412 19462 19490
refl 19430
law 19492
subst 19433 19429 19412 19491 19493
+ 19372 0
+ 118 19481
= 19495 19496
+ 133 8
+ 19498 0
= 19499 19392
all 19500
spec 26 20 2537
spec 19501 19361 19502
spec 19497 16 19503
subst 19410 19430 19413 19494 19504
subst 19410 19413 19378 19428 19505
refl 19406
law 19507
subst 19409 19405 19378 19506 19508
+ 19373 0
+ 118 19495
= 19510 19511
spec 19501 19362 19502
spec 19512 16 19513
subst 19376 19406 19379 19509 19514
subst 19376 19379 19365 19404 19515
+ 19363 11
+ 19373 21
= 19518 19510
refl 19517
law 19520
subst 19519 11 16 17302 19521
+ 0 21
= 19368 19523
= 19367 0
+ 20 118
* 1592 19526
+ 118 133
* 1592 19528
= 19529 0
+ 19526 19526
+ 19528 19528
= 19532 0
+ 118 19526
+ 20 19534
+ 133 19528
+ 118 19536
= 19537 119
+ 133 119
+ 118 134
= 19539 19540
spec 19453 20 19454
spec 19541 118 19542
refl 19535
law 19544
subst 19538 19534 19362 19543 19545
+ 19528 0
= 19547 19540
spec 19501 118 19502
spec 19548 19526 19549
subst 19533 19535 19363 19546 19550
* 57 19526
+ 19552 19552
* 57 19528
+ 19554 19554
= 19555 0
+ 19526 19552
+ 19528 19554
= 19558 19547
= 19554 0
* 57 118
+ 10595 19561
+ 19561 10428
= 19563 0
+ 20 19561
+ 118 10428
= 19566 119
spec 62 118 2537
refl 19565
law 19569
subst 19567 19561 118 19568 19570
+ 0 10428
= 19563 19572
spec 62 20 2537
refl 19562
law 19575
subst 19573 10595 20 19574 19576
subst 19564 19565 19526 19571 19577
* 57 119
+ 19561 61
= 19579 19580
spec 10461 20 10462
spec 19581 118 19582
subst 19560 19562 19526 19578 19583
refl 19557
law 19585
subst 19559 19552 19526 19584 19586
+ 0 19554
= 19555 19588
refl 19553
law 19590
subst 19589 19552 19526 19584 19591
subst 19556 19557 19531 19587 19592
spec 10488 19526 10495
subst 19530 19553 19531 19593 19594
subst 19530 19531 19363 19551 19595
* 1592 1578
* 1592 19366
= 19598 10486
spec 15198 20 15199
refl 19597
law 19601
subst 19599 1578 19526 19600 19602
* 0 19366
= 19367 19604
refl 1579
law 19606
subst 19605 222 1592 7962 19607
subst 19525 19597 19527 19603 19608
subst 19525 19527 19363 19596 19609
refl 1580
law 19611
subst 19524 1579 19363 19610 19612
subst 19370 19517 19371 19522 19613
subst 19370 19371 19365 19516 19614
subst 19369 1580 19365 19615 19612
+ 0 10352
+ 19411 19617
+ 19414 19411
= 19619 0
+ 0 19363
+ 8 19621
spec 35 19363 17295
+ 19361 19617
+ 8 19624
+ 10339 19411
+ 20 19626
= 19627 28
= 19626 0
+ 20 19526
+ 0 19630
+ 118 19631
+ 118 19528
+ 8 19633
+ 133 19634
= 19635 0
+ 118 19630
+ 0 19637
+ 133 19633
+ 8 19639
= 19640 11
= 19639 0
spec 19541 19526 19542
subst 19642 19535 19363 19546 19643
refl 19638
law 19645
subst 19641 19637 19363 19644 19646
spec 19394 19630 19460
subst 19636 19638 19621 19647 19648
+ 118 19617
+ 118 19650
+ 133 19411
+ 133 19652
= 19653 134
= 19652 0
+ 118 10352
+ 0 19656
+ 133 19361
+ 8 19658
= 19659 11
= 19658 0
+ 20 1578
+ 118 19366
= 19663 119
refl 19662
law 19665
subst 19664 1578 19526 19600 19666
spec 19541 20 19542
subst 19661 19662 19630 19667 19668
refl 19657
law 19670
subst 19660 19656 19630 19669 19671
spec 19394 10352 19460
subst 19655 19657 19631 19672 19673
refl 19651
law 19675
subst 19654 19650 19631 19674 19676
spec 19483 19617 19488
subst 19629 19651 19632 19677 19678
subst 19629 19632 19621 19649 19679
refl 19625
law 19681
subst 19628 19624 19621 19680 19682
+ 19414 0
+ 20 19481
= 19684 19685
spec 10371 19361 10372
spec 19686 19617 19687
subst 19620 19625 19622 19683 19688
subst 19620 19622 19365 19623 19689
+ 19411 1576
+ 19414 1574
= 19692 19684
= 1574 0
+ 19361 8
= 19695 0
+ 20 45
spec 17292 20 19402
+ 118 141
= 19699 119
+ 0 118
= 119 19701
spec 18 20 2537
spec 19702 0 19703
refl 10367
law 19705
subst 19700 28 45 19704 19706
+ 19361 0
+ 118 119
= 19708 19709
spec 19501 20 19502
spec 19710 0 19711
subst 19696 10367 19697 19707 19712
subst 19696 19697 19617 19698 19713
= 1574 16
= 1573 0
* 1592 118
= 19717 0
+ 19561 19561
= 19719 0
+ 118 19561
= 19721 119
refl 10607
law 19723
subst 19722 10595 20 19574 19724
+ 0 19561
= 19719 19726
refl 10604
law 19728
subst 19727 10595 20 19574 19729
subst 19720 10607 10352 19725 19730
spec 10488 20 10495
subst 19718 10604 10352 19731 19732
= 1573 1021
refl 1575
law 19735
subst 19734 222 1592 7962 19736
subst 19716 10596 10352 19733 19737
refl 1576
law 19739
subst 19715 1575 10352 19738 19740
subst 19694 10366 19617 19714 19741
refl 19691
law 19743
subst 19693 1576 19617 19742 19744
+ 0 1574
= 19359 19746
= 19358 0
+ 10339 20
= 19749 0
+ 133 139
= 19751 134
refl 19699
law 19753
subst 19752 141 19435 19472 19754
spec 19483 8 19488
subst 19750 19699 19442 19755 19756
subst 19750 19442 19411 19456 19757
= 19358 45
= 10244 0
= 10507 0
= 10439 0
= 10442 134
refl 19721
law 19764
subst 19763 19561 118 19568 19765
= 10439 19572
refl 19719
law 19768
subst 19767 19561 118 19568 19769
subst 19762 19721 19361 19766 19770
spec 10488 118 10495
subst 19761 19719 19361 19771 19772
= 10244 12923
refl 1573
law 19775
subst 19774 222 1592 7962 19776
subst 19760 19717 19361 19773 19777
refl 1574
law 19779
subst 19759 1573 19361 19778 19780
subst 19748 19695 19411 19758 19781
refl 1577
law 19783
subst 19747 1574 19411 19782 19784
subst 19360 19691 19618 19745 19785
subst 19360 19618 19365 19690 19786
subst 19360 19365 1580 19616 19787
gen 19788
gen 19789
gen 19790
gen 19791
mp 1585 19357 19792
intro 19793
= 9 0
= 0 19196
refl 1570
law 19797
subst 19796 1570 295 19274 19798
= 19196 0
s 2
+ 8 1
s 19802
= 19803 199
add0 0
law 19805
refl 19801
law 19807
subst 19804 2 0 19806 19808
addS 0 1
law 19810
subst 19800 19801 199 19809 19811
subst 19796 1570 199 19812 19798
subst 19795 1570 295 19274 19813
subst 19795 295 1570 19799 19814
gen 19815
mp 1572 19794 19816
intro 19817
imp 1307 1048
all 19819
all 19820
imp 19821 11500
imp 19822 95
imp 19823 95
imp 238 19824
imp 19825 95
imp 19826 95
all 19827
imp 19828 95
imp 19829 95
all 19830
imp 19831 95
imp 19832 95
all 19833
imp 746 12573
all 19835
all 19836
imp 19837 840
imp 19838 95
imp 19839 95
imp 238 19840
imp 19841 95
imp 19842 95
all 19843
imp 19844 95
imp 19845 95
all 19846
imp 19847 95
imp 19848 95
all 19849
imp 19850 95
spec 898 118 2537
spec 19851 582 19852
* 1492 1272
* 1269 3560
+ 19854 19855
+ 1301 19856
= 175 19857
imp 19858 95
all 19859
imp 19860 95
imp 19861 1376
all 19862
all 19863
* 1356 1492
* 1301 1243
+ 19865 19866
+ 786 19867
s 19868
* 19869 8
s 19870
= 728 19871
imp 19872 95
all 19873
imp 19874 95
* 0 19871
+ 19876 118
= 20 19877
imp 19878 95
all 19879
imp 19880 95
imp 19881 95
imp 19875 19882
imp 19883 95
imp 19884 95
imp 19864 19885
imp 19886 95
imp 19887 95
imp 238 19888
imp 19889 95
imp 19890 95
all 19891
imp 19892 95
imp 19893 95
all 19894
imp 19895 95
* 1504 1269
+ 19897 0
= 19898 8
imp 19899 95
all 19900
imp 19901 95
imp 19902 95
imp 19896 19903
imp 19904 95
imp 19905 95
all 19906
imp 19907 95
imp 3185 1048
all 19909
all 19910
= 728 3209
imp 19912 95
all 19913
imp 19914 95
+ 3214 118
= 20 19916
imp 19917 95
all 19918
imp 19919 95
imp 19920 95
imp 19915 19921
imp 19922 95
imp 19923 95
imp 19911 19924
imp 19925 95
imp 19926 95
imp 238 19927
imp 19928 95
imp 19929 95
all 19930
imp 19931 95
imp 19932 95
all 19933
imp 19934 95
imp 19935 95
all 19936
spec 19851 753 19852
* 1269 1504
* 1272 3692
+ 19939 19940
+ 1492 19941
= 175 19942
imp 19943 95
all 19944
imp 19945 95
imp 19946 1376
all 19947
all 19948
s 1495
* 19950 8
s 19951
= 728 19952
imp 19953 95
all 19954
imp 19955 95
* 0 19952
+ 19957 118
= 20 19958
imp 19959 95
all 19960
imp 19961 95
imp 19962 95
imp 19956 19963
imp 19964 95
imp 19965 95
imp 19949 19966
imp 19967 95
imp 19968 95
imp 238 19969
imp 19970 95
imp 19971 95
all 19972
imp 19973 95
imp 19974 95
all 19975
imp 19976 95
* 1243 1272
+ 19978 0
= 19979 8
imp 19980 95
all 19981
imp 19982 95
imp 19983 95
imp 19977 19984
imp 19985 95
imp 19986 95
all 19987
imp 19988 95
imp 3824 1048
all 19990
all 19991
= 728 3849
imp 19993 95
all 19994
imp 19995 95
+ 3854 118
= 20 19997
imp 19998 95
all 19999
imp 20000 95
imp 20001 95
imp 19996 20002
imp 20003 95
imp 20004 95
imp 19992 20005
imp 20006 95
imp 20007 95
imp 238 20008
imp 20009 95
imp 20010 95
all 20011
imp 20012 95
imp 20013 95
all 20014
imp 20015 95
imp 20016 95
all 20017
spec 19851 1269 19852
* 1272 1243
* 1504 3825
+ 20020 20021
+ 1269 20022
= 175 20023
imp 20024 95
all 20025
imp 20026 95
imp 20027 1376
all 20028
all 20029
s 19857
* 20031 8
s 20032
= 728 20033
imp 20034 95
all 20035
imp 20036 95
* 0 20033
+ 20038 118
= 20 20039
imp 20040 95
all 20041
imp 20042 95
imp 20043 95
imp 20037 20044
imp 20045 95
imp 20046 95
imp 20030 20047
imp 20048 95
imp 20049 95
imp 238 20050
imp 20051 95
imp 20052 95
all 20053
imp 20054 95
imp 20055 95
all 20056
imp 20057 95
* 1248 1504
+ 20059 0
= 20060 8
imp 20061 95
all 20062
imp 20063 95
imp 20064 95
imp 20058 20065
imp 20066 95
imp 20067 95
all 20068
imp 20069 95
* 575 1209
s 20071
+ 20072 0
= 20073 19952
imp 20074 95
all 20075
imp 20076 95
+ 19957 20071
= 20 20078
imp 20079 95
all 20080
imp 20081 95
imp 20082 95
imp 20077 20083
imp 20084 95
imp 20085 95
imp 19949 20086
imp 20087 95
imp 20088 95
imp 238 20089
imp 20090 95
imp 20091 95
all 20092
imp 20093 95
imp 20094 95
all 20095
imp 20096 95
* 133 75
= 19979 20098
imp 20099 95
all 20100
imp 20101 95
imp 20102 95
imp 20097 20103
imp 20104 95
* 118 65
spec 20068 20106 2537
= 175 19941
imp 20108 95
all 20109
imp 20110 95
imp 20111 1376
all 20112
all 20113
s 1494
* 20115 8
s 20116
= 1211 20117
imp 20118 95
all 20119
imp 20120 95
* 0 20117
+ 20122 1209
= 20 20123
imp 20124 95
all 20125
imp 20126 95
imp 20127 95
imp 20121 20128
imp 20129 95
imp 20130 95
imp 20114 20131
imp 20132 95
imp 20133 95
imp 238 20134
imp 20135 95
imp 20136 95
all 20137
imp 20138 95
imp 20139 95
all 20140
imp 20141 95
= 175 20022
imp 20143 95
all 20144
imp 20145 95
imp 20146 1376
all 20147
all 20148
s 19856
* 20150 8
s 20151
= 728 20152
imp 20153 95
all 20154
imp 20155 95
* 0 20152
+ 20157 118
= 20 20158
imp 20159 95
all 20160
imp 20161 95
imp 20162 95
imp 20156 20163
imp 20164 95
imp 20165 95
imp 20149 20166
imp 20167 95
imp 20168 95
imp 238 20169
imp 20170 95
imp 20171 95
all 20172
imp 20173 95
imp 20174 95
all 20175
imp 20176 95
= 13230 20033
imp 20178 95
all 20179
imp 20180 95
+ 20038 13228
= 20 20182
imp 20183 95
all 20184
imp 20185 95
imp 20186 95
imp 20181 20187
imp 20188 95
imp 20189 95
imp 20030 20190
imp 20191 95
imp 20192 95
imp 238 20193
imp 20194 95
imp 20195 95
all 20196
imp 20197 95
imp 20198 95
all 20199
imp 20200 95
imp 20177 20201
+ 1272 575
= 175 20203
imp 20204 95
all 20205
imp 20206 95
imp 20207 1376
all 20208
all 20209
+ 1492 133
s 20211
* 20212 8
s 20213
= 13284 20214
imp 20215 95
all 20216
imp 20217 95
* 0 20214
+ 20219 11875
= 20 20220
imp 20221 95
all 20222
imp 20223 95
imp 20224 95
imp 20218 20225
imp 20226 95
imp 20227 95
imp 20210 20228
imp 20229 95
imp 20230 95
imp 238 20231
imp 20232 95
imp 20233 95
all 20234
imp 20235 95
imp 20236 95
all 20237
imp 20238 95
imp 2328 20239
all 20240
* 753 1356
* 786 1272
+ 20242 20243
imp 2283 1376
all 20245
all 20246
= 1327 2289
imp 20248 95
all 20249
imp 20250 95
+ 2294 575
= 20 20252
imp 20253 95
all 20254
imp 20255 95
imp 20256 95
imp 20251 20257
imp 20258 95
imp 20259 95
imp 20247 20260
imp 20261 95
imp 20262 95
imp 238 20263
imp 20264 95
imp 20265 95
all 20266
imp 20267 95
imp 20268 95
all 20269
imp 20270 95
imp 1307 1376
all 20272
all 20273
imp 20274 11500
imp 20275 95
imp 20276 95
imp 238 20277
imp 20278 95
imp 20279 95
all 20280
imp 20281 95
imp 20282 95
all 20283
imp 20284 95
+ 1504 575
= 175 20286
imp 20287 95
all 20288
imp 20289 95
imp 20290 1376
all 20291
all 20292
+ 1269 133
s 20294
* 20295 8
s 20296
= 1073 20297
imp 20298 95
all 20299
imp 20300 95
* 0 20297
+ 20302 1071
= 20 20303
imp 20304 95
all 20305
imp 20306 95
imp 20307 95
imp 20301 20308
imp 20309 95
imp 20310 95
imp 20293 20311
imp 20312 95
imp 20313 95
imp 238 20314
imp 20315 95
imp 20316 95
all 20317
imp 20318 95
imp 20319 95
all 20320
imp 20321 95
imp 2328 20322
all 20323
all 20324
imp 20285 20325
spec 11298 582 11299
spec 20326 118 20327
mp 20271 20328 2537
spec 20241 20244 20329
spec 20202 65 20330
= 175 19940
imp 20332 95
all 20333
imp 20334 95
imp 20335 1376
all 20336
all 20337
s 1493
* 20339 8
s 20340
= 728 20341
imp 20342 95
all 20343
imp 20344 95
* 0 20341
+ 20346 118
= 20 20347
imp 20348 95
all 20349
imp 20350 95
imp 20351 95
imp 20345 20352
imp 20353 95
imp 20354 95
imp 20338 20355
imp 20356 95
imp 20357 95
imp 238 20358
imp 20359 95
imp 20360 95
all 20361
imp 20362 95
imp 20363 95
all 20364
imp 20365 95
= 175 20021
imp 20367 95
all 20368
imp 20369 95
imp 20370 1376
all 20371
all 20372
s 19855
* 20374 8
s 20375
= 728 20376
imp 20377 95
all 20378
imp 20379 95
* 0 20376
+ 20381 118
= 20 20382
imp 20383 95
all 20384
imp 20385 95
imp 20386 95
imp 20380 20387
imp 20388 95
imp 20389 95
imp 20373 20390
imp 20391 95
imp 20392 95
imp 238 20393
imp 20394 95
imp 20395 95
all 20396
imp 20397 95
imp 20398 95
all 20399
imp 20400 95
= 1073 20152
imp 20402 95
all 20403
imp 20404 95
+ 20157 1071
= 20 20406
imp 20407 95
all 20408
imp 20409 95
imp 20410 95
imp 20405 20411
imp 20412 95
imp 20413 95
imp 20149 20414
imp 20415 95
imp 20416 95
imp 238 20417
imp 20418 95
imp 20419 95
all 20420
imp 20421 95
imp 20422 95
all 20423
imp 20424 95
imp 20401 20425
* 1504 1248
+ 20427 575
= 175 20428
imp 20429 95
all 20430
imp 20431 95
imp 20432 1376
all 20433
all 20434
+ 19939 133
s 20436
* 20437 8
s 20438
= 13051 20439
imp 20440 95
all 20441
imp 20442 95
* 0 20439
+ 20444 13049
= 20 20445
imp 20446 95
all 20447
imp 20448 95
imp 20449 95
imp 20443 20450
imp 20451 95
imp 20452 95
imp 20435 20453
imp 20454 95
imp 20455 95
imp 238 20456
imp 20457 95
imp 20458 95
all 20459
imp 20460 95
imp 20461 95
all 20462
imp 20463 95
imp 2328 20464
all 20465
= 175 19939
imp 20467 95
all 20468
imp 20469 95
imp 20470 1376
all 20471
all 20472
s 1491
* 20474 8
s 20475
= 625 20476
imp 20477 95
all 20478
imp 20479 95
* 0 20476
+ 20481 133
= 20 20482
imp 20483 95
all 20484
imp 20485 95
imp 20486 95
imp 20480 20487
imp 20488 95
imp 20489 95
imp 20473 20490
imp 20491 95
imp 20492 95
imp 238 20493
imp 20494 95
imp 20495 95
all 20496
imp 20497 95
imp 20498 95
all 20499
imp 20500 95
= 175 20020
imp 20502 95
all 20503
imp 20504 95
imp 20505 1376
all 20506
all 20507
s 19854
* 20509 8
s 20510
= 728 20511
imp 20512 95
all 20513
imp 20514 95
* 0 20511
+ 20516 118
= 20 20517
imp 20518 95
all 20519
imp 20520 95
imp 20521 95
imp 20515 20522
imp 20523 95
imp 20524 95
imp 20508 20525
imp 20526 95
imp 20527 95
imp 238 20528
imp 20529 95
imp 20530 95
all 20531
imp 20532 95
imp 20533 95
all 20534
imp 20535 95
* 1243 3560
+ 20537 575
= 175 20538
imp 20539 95
all 20540
imp 20541 95
imp 20542 1376
all 20543
all 20544
+ 20020 133
s 20546
* 20547 8
s 20548
= 1073 20549
imp 20550 95
all 20551
imp 20552 95
* 0 20549
+ 20554 1071
= 20 20555
imp 20556 95
all 20557
imp 20558 95
imp 20559 95
imp 20553 20560
imp 20561 95
imp 20562 95
imp 20545 20563
imp 20564 95
imp 20565 95
imp 238 20566
imp 20567 95
imp 20568 95
all 20569
imp 20570 95
imp 20571 95
all 20572
imp 20573 95
imp 2328 20574
all 20575
all 20576
imp 20536 20577
spec 11298 20242 11299
spec 20578 8 20579
imp 3340 12573
all 20581
all 20582
= 625 3363
imp 20584 95
all 20585
imp 20586 95
+ 3368 133
= 20 20588
imp 20589 95
all 20590
imp 20591 95
imp 20592 95
imp 20587 20593
imp 20594 95
imp 20595 95
imp 20583 20596
imp 20597 95
imp 20598 95
imp 238 20599
imp 20600 95
imp 20601 95
all 20602
imp 20603 95
imp 20604 95
all 20605
imp 20606 95
imp 1247 12650
all 20608
all 20609
= 728 1275
imp 20611 95
all 20612
imp 20613 95
+ 1280 118
= 20 20615
imp 20616 95
all 20617
imp 20618 95
imp 20619 95
imp 20614 20620
imp 20621 95
imp 20622 95
imp 20610 20623
imp 20624 95
imp 20625 95
imp 238 20626
imp 20627 95
imp 20628 95
all 20629
imp 20630 95
imp 20631 95
all 20632
imp 20633 95
imp 20634 20536
= 175 7528
imp 20636 95
all 20637
imp 20638 95
imp 20639 1376
all 20640
all 20641
* 1269 133
s 20643
* 20644 8
s 20645
= 728 20646
imp 20647 95
all 20648
imp 20649 95
* 0 20646
+ 20651 118
= 20 20652
imp 20653 95
all 20654
imp 20655 95
imp 20656 95
imp 20650 20657
imp 20658 95
imp 20659 95
imp 20642 20660
imp 20661 95
imp 20662 95
imp 238 20663
imp 20664 95
imp 20665 95
all 20666
imp 20667 95
imp 20668 95
all 20669
imp 20670 95
imp 13024 20671
all 20672
= 2821 1330
imp 20674 95
all 20675
imp 20676 95
+ 1335 753
= 20 20678
imp 20679 95
all 20680
imp 20681 95
imp 20682 95
imp 20677 20683
imp 20684 95
imp 20685 95
imp 20274 20686
imp 20687 95
imp 20688 95
imp 238 20689
imp 20690 95
imp 20691 95
all 20692
imp 20693 95
imp 20694 95
all 20695
imp 20696 95
imp 3185 1376
all 20698
all 20699
imp 20700 19924
imp 20701 95
imp 20702 95
imp 238 20703
imp 20704 95
imp 20705 95
all 20706
imp 20707 95
imp 20708 95
all 20709
imp 20710 95
= 175 7593
imp 20712 95
all 20713
imp 20714 95
imp 20715 1376
all 20716
all 20717
* 1272 133
s 20719
* 20720 8
s 20721
= 728 20722
imp 20723 95
all 20724
imp 20725 95
* 0 20722
+ 20727 118
= 20 20728
imp 20729 95
all 20730
imp 20731 95
imp 20732 95
imp 20726 20733
imp 20734 95
imp 20735 95
imp 20718 20736
imp 20737 95
imp 20738 95
imp 238 20739
imp 20740 95
imp 20741 95
all 20742
imp 20743 95
imp 20744 95
all 20745
imp 20746 95
imp 851 20747
all 20748
all 20749
imp 20711 20750
spec 11445 753 11446
spec 20751 258 20752
mp 20697 20753 2537
spec 20673 1356 20754
spec 20635 8 20755
mp 20607 20756 2537
mp 20501 20580 20757
spec 20466 20243 20758
spec 20426 0 20759
imp 3959 12573
all 20761
all 20762
= 728 3984
imp 20764 95
all 20765
imp 20766 95
+ 3989 118
= 20 20768
imp 20769 95
all 20770
imp 20771 95
imp 20772 95
imp 20767 20773
imp 20774 95
imp 20775 95
imp 20763 20776
imp 20777 95
imp 20778 95
imp 238 20779
imp 20780 95
imp 20781 95
all 20782
imp 20783 95
imp 20784 95
all 20785
imp 20786 95
imp 20787 20401
imp 12823 20747
all 20789
imp 20700 7170
imp 20791 95
imp 20792 95
imp 238 20793
imp 20794 95
imp 20795 95
all 20796
imp 20797 95
imp 20798 95
all 20799
imp 20800 95
imp 3340 1376
all 20802
all 20803
= 728 3363
imp 20805 95
all 20806
imp 20807 95
+ 3368 118
= 20 20809
imp 20810 95
all 20811
imp 20812 95
imp 20813 95
imp 20808 20814
imp 20815 95
imp 20816 95
imp 20804 20817
imp 20818 95
imp 20819 95
imp 238 20820
imp 20821 95
imp 20822 95
all 20823
imp 20824 95
imp 20825 95
all 20826
imp 20827 95
* 1248 575
= 175 20829
imp 20830 95
all 20831
imp 20832 95
imp 20833 1376
all 20834
all 20835
* 1504 133
s 20837
* 20838 8
s 20839
= 728 20840
imp 20841 95
all 20842
imp 20843 95
* 0 20840
+ 20845 118
= 20 20846
imp 20847 95
all 20848
imp 20849 95
imp 20850 95
imp 20844 20851
imp 20852 95
imp 20853 95
imp 20836 20854
imp 20855 95
imp 20856 95
imp 238 20857
imp 20858 95
imp 20859 95
all 20860
imp 20861 95
imp 20862 95
all 20863
imp 20864 95
imp 851 20865
all 20866
all 20867
imp 20828 20868
spec 11445 786 11446
spec 20869 133 20870
mp 20801 20871 2537
spec 20790 1272 20872
spec 20788 0 20873
mp 20016 20874 2537
mp 20366 20760 20875
mp 20142 20331 20876
mp 20097 2537 20877
= 3615 75
imp 20879 95
all 20880
imp 20881 95
= 3882 133
imp 20883 95
all 20884
imp 20885 95
= 4030 258
imp 20887 95
all 20888
imp 20889 95
= 20060 11806
imp 20891 95
all 20892
imp 20893 95
imp 3752 20894
imp 20890 20895
= 4165 575
imp 20897 95
all 20898
imp 20899 95
* 3560 20
+ 20901 0
= 20902 11831
imp 20903 95
all 20904
imp 20905 95
imp 114 20906
imp 20900 20907
all 20908
= 4300 118
imp 20910 95
all 20911
imp 20912 95
* 3692 20
+ 20914 0
= 20915 154
imp 20916 95
all 20917
imp 20918 95
imp 114 20919
imp 20913 20920
all 20921
all 20922
spec 163 1504 2537
spec 20923 118 20924
spec 20909 1269 20925
spec 20896 65 20926
mp 20886 20927 2537
= 12425 75
imp 20929 95
all 20930
imp 20931 95
= 3615 154
imp 20933 95
all 20934
imp 20935 95
= 3748 152
imp 20937 95
all 20938
imp 20939 95
imp 13911 3752
imp 20940 20941
= 3882 20
imp 20943 95
all 20944
imp 20945 95
imp 114 3886
imp 20946 20947
all 20948
spec 131 1269 2537
spec 20949 76 20950
spec 20942 65 20951
* 1248 786
* 8 20953
s 20954
+ 20955 0
= 20956 264
imp 20957 95
all 20958
imp 20959 95
+ 269 20954
= 133 20961
imp 20962 95
all 20963
imp 20964 95
imp 20965 95
imp 20960 20966
imp 20967 95
imp 257 20968
imp 3824 20969
all 20970
all 20971
= 1073 3849
imp 20973 95
all 20974
imp 20975 95
+ 3854 1071
= 20 20977
imp 20978 95
all 20979
imp 20980 95
imp 20981 95
imp 20976 20982
imp 20983 95
imp 20984 95
imp 20972 20985
imp 20986 95
imp 20987 95
imp 238 20988
imp 20989 95
imp 20990 95
all 20991
imp 20992 95
imp 20993 95
all 20994
imp 20995 95
= 3981 3849
imp 20997 95
all 20998
imp 20999 95
+ 3854 1243
= 20 21001
imp 21002 95
all 21003
imp 21004 95
imp 21005 95
imp 21000 21006
imp 21007 95
imp 21008 95
imp 3845 21009
imp 21010 95
imp 21011 95
imp 238 21012
imp 21013 95
imp 21014 95
all 21015
imp 21016 95
imp 21017 95
all 21018
imp 21019 95
= 4130 3984
imp 21021 95
all 21022
imp 21023 95
+ 3989 1248
= 20 21025
imp 21026 95
all 21027
imp 21028 95
imp 21029 95
imp 21024 21030
imp 21031 95
imp 21032 95
imp 3980 21033
imp 21034 95
imp 21035 95
imp 238 21036
imp 21037 95
imp 21038 95
all 21039
imp 21040 95
imp 21041 95
all 21042
imp 21043 95
* 3560 1356
* 8 21045
s 21046
+ 21047 0
= 21048 264
imp 21049 95
all 21050
imp 21051 95
+ 269 21046
= 133 21053
imp 21054 95
all 21055
imp 21056 95
imp 21057 95
imp 21052 21058
imp 21059 95
imp 257 21060
imp 3959 21061
all 21062
all 21063
imp 21064 20776
imp 21065 95
imp 21066 95
imp 238 21067
imp 21068 95
imp 21069 95
all 21070
imp 21071 95
imp 21072 95
all 21073
imp 21074 95
imp 21075 3752
imp 21044 21076
= 625 4133
imp 21078 95
all 21079
imp 21080 95
+ 4138 133
= 20 21082
imp 21083 95
all 21084
imp 21085 95
imp 21086 95
imp 21081 21087
imp 21088 95
imp 21089 95
imp 4129 21090
imp 21091 95
imp 21092 95
imp 238 21093
imp 21094 95
imp 21095 95
all 21096
imp 21097 95
imp 21098 95
all 21099
imp 21100 95
* 3692 1301
* 8 21102
s 21103
+ 21104 0
= 21105 264
imp 21106 95
all 21107
imp 21108 95
+ 269 21103
= 133 21110
imp 21111 95
all 21112
imp 21113 95
imp 21114 95
imp 21109 21115
imp 21116 95
imp 257 21117
imp 4108 21118
all 21119
all 21120
= 728 4133
imp 21122 95
all 21123
imp 21124 95
+ 4138 118
= 20 21126
imp 21127 95
all 21128
imp 21129 95
imp 21130 95
imp 21125 21131
imp 21132 95
imp 21133 95
imp 21121 21134
imp 21135 95
imp 21136 95
imp 238 21137
imp 21138 95
imp 21139 95
all 21140
imp 21141 95
imp 21142 95
all 21143
imp 21144 95
imp 21145 114
imp 21101 21146
all 21147
imp 974 4262
all 21149
all 21150
imp 21151 1169
imp 21152 95
imp 21153 95
imp 238 21154
imp 21155 95
imp 21156 95
all 21157
imp 21158 95
imp 21159 95
all 21160
imp 21161 95
* 8 4346
s 21163
+ 21164 0
= 21165 264
imp 21166 95
all 21167
imp 21168 95
+ 269 21163
= 133 21170
imp 21171 95
all 21172
imp 21173 95
imp 21174 95
imp 21169 21175
imp 21176 95
imp 257 21177
imp 974 21178
all 21179
all 21180
imp 21181 1009
imp 21182 95
imp 21183 95
imp 238 21184
imp 21185 95
imp 21186 95
all 21187
imp 21188 95
imp 21189 95
all 21190
imp 21191 95
imp 21192 114
imp 21162 21193
all 21194
all 21195
* 1269 258
= 3877 21197
imp 21198 95
all 21199
imp 21200 95
= 4025 8
imp 21202 95
all 21203
imp 21204 95
imp 974 4394
all 21206
all 21207
imp 21208 1169
imp 21209 95
imp 21210 95
imp 238 21211
imp 21212 95
imp 21213 95
all 21214
imp 21215 95
imp 21216 95
all 21217
imp 21218 95
imp 21219 1181
all 21220
all 21221
all 21222
imp 21205 21223
* 1492 133
spec 1187 3186 2537
spec 21224 21225 21226
mp 21201 21227 2537
spec 21196 1272 21228
spec 21148 1269 21229
spec 21077 76 21230
mp 21020 21231 2537
* 8 1248
s 21233
+ 21234 0
= 21235 264
imp 21236 95
all 21237
imp 21238 95
+ 269 21233
= 133 21240
imp 21241 95
all 21242
imp 21243 95
imp 21244 95
imp 21239 21245
imp 21246 95
imp 257 21247
imp 3824 21248
all 21249
all 21250
imp 21251 7516
imp 21252 95
imp 21253 95
imp 238 21254
imp 21255 95
imp 21256 95
all 21257
imp 21258 95
imp 21259 95
all 21260
imp 21261 95
* 8 3560
s 21263
+ 21264 0
= 21265 264
imp 21266 95
all 21267
imp 21268 95
+ 269 21263
= 133 21270
imp 21271 95
all 21272
imp 21273 95
imp 21274 95
imp 21269 21275
imp 21276 95
imp 257 21277
imp 3959 21278
all 21279
all 21280
= 1327 3984
imp 21282 95
all 21283
imp 21284 95
+ 3989 575
= 20 21286
imp 21287 95
all 21288
imp 21289 95
imp 21290 95
imp 21285 21291
imp 21292 95
imp 21293 95
imp 21281 21294
imp 21295 95
imp 21296 95
imp 238 21297
imp 21298 95
imp 21299 95
all 21300
imp 21301 95
imp 21302 95
all 21303
imp 21304 95
= 13051 3984
imp 21306 95
all 21307
imp 21308 95
+ 3989 13049
= 20 21310
imp 21311 95
all 21312
imp 21313 95
imp 21314 95
imp 21309 21315
imp 21316 95
imp 21317 95
imp 21064 21318
imp 21319 95
imp 21320 95
imp 238 21321
imp 21322 95
imp 21323 95
all 21324
imp 21325 95
imp 21326 95
all 21327
imp 21328 95
imp 20787 21329
imp 21305 21330
* 8 3692
s 21332
+ 21333 0
= 21334 264
imp 21335 95
all 21336
imp 21337 95
+ 269 21332
= 133 21339
imp 21340 95
all 21341
imp 21342 95
imp 21343 95
imp 21338 21344
imp 21345 95
imp 257 21346
imp 4108 21347
all 21348
all 21349
imp 21350 21090
imp 21351 95
imp 21352 95
imp 238 21353
imp 21354 95
imp 21355 95
all 21356
imp 21357 95
imp 21358 95
all 21359
imp 21360 95
imp 4108 12650
all 21362
all 21363
imp 21364 21134
imp 21365 95
imp 21366 95
imp 238 21367
imp 21368 95
imp 21369 95
all 21370
imp 21371 95
imp 21372 95
all 21373
imp 21374 95
= 1211 4133
imp 21376 95
all 21377
imp 21378 95
+ 4138 1209
= 20 21380
imp 21381 95
all 21382
imp 21383 95
imp 21384 95
imp 21379 21385
imp 21386 95
imp 21387 95
imp 21121 21388
imp 21389 95
imp 21390 95
imp 238 21391
imp 21392 95
imp 21393 95
all 21394
imp 21395 95
imp 21396 95
all 21397
imp 21398 95
imp 21375 21399
imp 21361 21400
all 21401
* 8 3825
s 21403
+ 21404 0
= 21405 264
imp 21406 95
all 21407
imp 21408 95
+ 269 21403
= 133 21410
imp 21411 95
all 21412
imp 21413 95
imp 21414 95
imp 21409 21415
imp 21416 95
imp 257 21417
imp 974 21418
all 21419
all 21420
imp 21421 1169
imp 21422 95
imp 21423 95
imp 238 21424
imp 21425 95
imp 21426 95
all 21427
imp 21428 95
imp 21429 95
all 21430
imp 21431 95
imp 21181 1224
imp 21433 95
imp 21434 95
imp 238 21435
imp 21436 95
imp 21437 95
all 21438
imp 21439 95
imp 21440 95
all 21441
imp 21442 95
imp 12744 21443
imp 21432 21444
all 21445
all 21446
* 8 3960
s 21448
+ 21449 0
= 21450 264
imp 21451 95
all 21452
imp 21453 95
+ 269 21448
= 133 21455
imp 21456 95
all 21457
imp 21458 95
imp 21459 95
imp 21454 21460
imp 21461 95
imp 257 21462
imp 974 21463
all 21464
all 21465
imp 21466 1169
imp 21467 95
imp 21468 95
imp 238 21469
imp 21470 95
imp 21471 95
all 21472
imp 21473 95
imp 21474 95
all 21475
imp 21476 95
* 3960 753
* 8 21478
s 21479
+ 21480 0
= 21481 264
imp 21482 95
all 21483
imp 21484 95
+ 269 21479
= 133 21486
imp 21487 95
all 21488
imp 21489 95
imp 21490 95
imp 21485 21491
imp 21492 95
imp 257 21493
imp 974 21494
all 21495
all 21496
imp 21497 1224
imp 21498 95
imp 21499 95
imp 238 21500
imp 21501 95
imp 21502 95
all 21503
imp 21504 95
imp 21505 95
all 21506
imp 21507 95
imp 1020 21508
imp 21477 21509
all 21510
all 21511
all 21512
spec 1241 1492 2537
spec 21513 133 21514
spec 21447 1272 21515
spec 21402 20 21516
spec 21331 0 21517
imp 574 21278
all 21519
all 21520
= 1327 4691
imp 21522 95
all 21523
imp 21524 95
+ 4696 575
= 20 21526
imp 21527 95
all 21528
imp 21529 95
imp 21530 95
imp 21525 21531
imp 21532 95
imp 21533 95
imp 21521 21534
imp 21535 95
imp 21536 95
imp 238 21537
imp 21538 95
imp 21539 95
all 21540
imp 21541 95
imp 21542 95
all 21543
imp 21544 95
* 1301 1356
= 0 1504
refl 1272
law 21548
subst 21547 1272 21546 2537 21549
imp 3340 12650
all 21551
all 21552
= 1380 3363
imp 21554 95
all 21555
imp 21556 95
+ 3368 258
= 20 21558
imp 21559 95
all 21560
imp 21561 95
imp 21562 95
imp 21557 21563
imp 21564 95
imp 21565 95
imp 21553 21566
imp 21567 95
imp 21568 95
imp 238 21569
imp 21570 95
imp 21571 95
all 21572
imp 21573 95
imp 21574 95
all 21575
imp 21576 95
imp 1247 12716
all 21578
all 21579
imp 21580 20623
imp 21581 95
imp 21582 95
imp 238 21583
imp 21584 95
imp 21585 95
all 21586
imp 21587 95
imp 21588 95
all 21589
imp 21590 95
* 1248 1243
= 175 21592
imp 21593 95
all 21594
imp 21595 95
imp 21596 21278
all 21597
all 21598
* 1504 1272
s 21600
* 21601 8
s 21602
= 728 21603
imp 21604 95
all 21605
imp 21606 95
* 0 21603
+ 21608 118
= 20 21609
imp 21610 95
all 21611
imp 21612 95
imp 21613 95
imp 21607 21614
imp 21615 95
imp 21616 95
imp 21599 21617
imp 21618 95
imp 21619 95
imp 238 21620
imp 21621 95
imp 21622 95
all 21623
imp 21624 95
imp 21625 95
all 21626
imp 21627 95
imp 21591 21628
* 3560 575
= 175 21630
imp 21631 95
all 21632
imp 21633 95
imp 21634 21347
all 21635
all 21636
* 1243 133
s 21638
* 21639 8
s 21640
= 728 21641
imp 21642 95
all 21643
imp 21644 95
* 0 21641
+ 21646 118
= 20 21647
imp 21648 95
all 21649
imp 21650 95
imp 21651 95
imp 21645 21652
imp 21653 95
imp 21654 95
imp 21637 21655
imp 21656 95
imp 21657 95
imp 238 21658
imp 21659 95
imp 21660 95
all 21661
imp 21662 95
imp 21663 95
all 21664
imp 21665 95
imp 13274 21666
all 21667
imp 1247 21248
all 21669
all 21670
= 3012 1275
imp 21672 95
all 21673
imp 21674 95
+ 1280 786
= 20 21676
imp 21677 95
all 21678
imp 21679 95
imp 21680 95
imp 21675 21681
imp 21682 95
imp 21683 95
imp 21671 21684
imp 21685 95
imp 21686 95
imp 238 21687
imp 21688 95
imp 21689 95
all 21690
imp 21691 95
imp 21692 95
all 21693
imp 21694 95
imp 3559 21278
all 21696
all 21697
= 728 3583
imp 21699 95
all 21700
imp 21701 95
+ 3588 118
= 20 21703
imp 21704 95
all 21705
imp 21706 95
imp 21707 95
imp 21702 21708
imp 21709 95
imp 21710 95
imp 21698 21711
imp 21712 95
imp 21713 95
imp 238 21714
imp 21715 95
imp 21716 95
all 21717
imp 21718 95
imp 21719 95
all 21720
imp 21721 95
* 3692 575
= 175 21723
imp 21724 95
all 21725
imp 21726 95
imp 21727 21418
all 21728
all 21729
* 1248 133
s 21731
* 21732 8
s 21733
= 728 21734
imp 21735 95
all 21736
imp 21737 95
* 0 21734
+ 21739 118
= 20 21740
imp 21741 95
all 21742
imp 21743 95
imp 21744 95
imp 21738 21745
imp 21746 95
imp 21747 95
imp 21730 21748
imp 21749 95
imp 21750 95
imp 238 21751
imp 21752 95
imp 21753 95
all 21754
imp 21755 95
imp 21756 95
all 21757
imp 21758 95
imp 851 21759
all 21760
all 21761
imp 21722 21762
imp 746 21347
all 21764
all 21765
imp 21766 840
imp 21767 95
imp 21768 95
imp 238 21769
imp 21770 95
imp 21771 95
all 21772
imp 21773 95
imp 21774 95
all 21775
imp 21776 95
imp 1114 21463
all 21778
all 21779
imp 21780 1135
imp 21781 95
imp 21782 95
imp 238 21783
imp 21784 95
imp 21785 95
all 21786
imp 21787 95
imp 21788 95
all 21789
imp 21790 95
imp 851 21791
all 21792
all 21793
imp 21777 21794
all 21795
spec 1152 1492 2537
spec 21796 1301 21797
spec 21763 575 21798
mp 21695 21799 2537
spec 21668 1356 21800
spec 21629 20 21801
mp 21577 21802 2537
subst 21545 21546 1272 21550 21803
mp 21262 21518 21804
mp 20016 21805 2537
mp 20996 21232 21806
mp 20936 20952 21807
= 11593 2153
imp 21809 95
all 21810
imp 21811 95
imp 114 21812
imp 12557 21813
all 21814
= 10677 118
imp 21816 95
all 21817
imp 21818 95
* 575 20
+ 21820 0
= 21821 154
imp 21822 95
all 21823
imp 21824 95
imp 114 21825
imp 21819 21826
all 21827
all 21828
spec 163 20 2537
spec 21829 8 21830
spec 21815 0 21831
spec 160 0 21832
= 1327 1275
imp 21834 95
all 21835
imp 21836 95
+ 1280 575
= 20 21838
imp 21839 95
all 21840
imp 21841 95
imp 21842 95
imp 21837 21843
imp 21844 95
imp 21845 95
imp 21580 21846
imp 21847 95
imp 21848 95
imp 238 21849
imp 21850 95
imp 21851 95
all 21852
imp 21853 95
imp 21854 95
all 21855
imp 21856 95
imp 20634 698
imp 21857 21858
imp 3559 12765
all 21860
all 21861
= 625 3583
imp 21863 95
all 21864
imp 21865 95
+ 3588 133
= 20 21867
imp 21868 95
all 21869
imp 21870 95
imp 21871 95
imp 21866 21872
imp 21873 95
imp 21874 95
imp 21862 21875
imp 21876 95
imp 21877 95
imp 238 21878
imp 21879 95
imp 21880 95
all 21881
imp 21882 95
imp 21883 95
all 21884
imp 21885 95
imp 3559 12716
all 21887
all 21888
imp 21889 21711
imp 21890 95
imp 21891 95
imp 238 21892
imp 21893 95
imp 21894 95
all 21895
imp 21896 95
imp 21897 95
all 21898
imp 21899 95
imp 21900 114
imp 21886 21901
all 21902
imp 12793 114
imp 13173 21904
all 21905
all 21906
= 12696 575
imp 21908 95
all 21909
imp 21910 95
= 2648 8
imp 21912 95
all 21913
imp 21914 95
imp 974 13421
all 21916
all 21917
imp 21918 1169
imp 21919 95
imp 21920 95
imp 238 21921
imp 21922 95
imp 21923 95
all 21924
imp 21925 95
imp 21926 95
all 21927
imp 21928 95
imp 21929 1181
all 21930
all 21931
all 21932
imp 21915 21933
spec 1187 575 2537
spec 21934 258 21935
mp 21911 21936 2537
spec 21907 1356 21937
spec 21903 20 21938
spec 21859 8 21939
mp 21577 21940 2537
mp 20607 21941 2537
mp 123 21833 21942
spec 98 0 2537
mp 98 21943 21944
mp 20932 21808 21945
mp 20882 20928 21946
mp 20102 20878 21947
intro 21948
mp 20105 20107 21949
intro 21950
mp 20070 2537 21951
intro 21952
gen 21953
mp 20018 20019 21954
intro 21955
dne 21956
mp 19989 2537 21957
intro 21958
gen 21959
mp 19937 19938 21960
intro 21961
dne 21962
mp 19908 2537 21963
intro 21964
gen 21965
mp 19834 19853 21966
intro 21967
dne 21968
intro 21969
intro 21970
intro 21971
intro 21972
intro 21973
intro 21974
intro 21975
intro 21976
intro 21977
gen 21978
gen 21979
gen 21980
gen 21981
gen 21982
gen 21983
gen 21984
gen 21985
gen 21986
gen 21987
gen 21988
gen 21989
gen 21990
mp 1569 19818 21991
intro 21992
imp 12880 1048
all 21994
all 21995
imp 21996 13508
imp 21997 95
imp 21998 95
imp 238 21999
imp 22000 95
imp 22001 95
all 22002
imp 22003 95
imp 22004 95
all 22005
imp 22006 95
imp 12880 1205
all 22008
all 22009
= 1211 12886
imp 22011 95
all 22012
imp 22013 95
+ 12891 1209
= 20 22015
imp 22016 95
all 22017
imp 22018 95
imp 22019 95
imp 22014 22020
imp 22021 95
imp 22022 95
imp 22010 22023
imp 22024 95
imp 22025 95
imp 238 22026
imp 22027 95
imp 22028 95
all 22029
imp 22030 95
imp 22031 95
all 22032
imp 22033 95
imp 12911 22034
imp 22007 22035
all 22036
all 22037
imp 1239 22038
all 22039
imp 13557 13538
imp 22041 95
imp 22042 95
imp 238 22043
imp 22044 95
imp 22045 95
all 22046
imp 22047 95
imp 22048 95
all 22049
imp 22050 95
* 8 1302
s 22052
+ 22053 0
= 22054 264
imp 22055 95
all 22056
imp 22057 95
+ 269 22052
= 133 22059
imp 22060 95
all 22061
imp 22062 95
imp 22063 95
imp 22058 22064
imp 22065 95
imp 257 22066
imp 242 22067
all 22068
all 22069
= 1211 225
imp 22071 95
all 22072
imp 22073 95
+ 230 1209
= 20 22075
imp 22076 95
all 22077
imp 22078 95
imp 22079 95
imp 22074 22080
imp 22081 95
imp 22082 95
imp 22070 22083
imp 22084 95
imp 22085 95
imp 238 22086
imp 22087 95
imp 22088 95
all 22089
imp 22090 95
imp 22091 95
all 22092
imp 22093 95
imp 12866 22094
imp 22051 22095
all 22096
all 22097
ind 1239
imp 242 1205
all 22100
all 22101
imp 22102 931
imp 22103 95
imp 22104 95
imp 238 22105
imp 22106 95
imp 22107 95
all 22108
imp 22109 95
imp 22110 95
all 22111
imp 22112 95
= 0 75
= 70 57
imp 242 1048
all 22116
all 22117
imp 22118 931
imp 22119 95
imp 22120 95
imp 238 22121
imp 22122 95
imp 22123 95
all 22124
imp 22125 95
imp 22126 95
all 22127
imp 22128 95
imp 22129 943
spec 945 118 2537
spec 22130 8 22131
mp 22051 22132 2537
subst 2121 8 57 22133 12348
= 61 57
subst 22135 57 0 13573 19249
subst 22115 57 8 22134 22136
refl 65
law 22138
subst 22114 65 57 22137 22139
spec 293 412 2537
subst 22113 57 65 22140 22141
intro 22142
intro 22143
gen 22144
gen 22145
mp 22098 22099 22146
imp 12627 13683
imp 22148 95
imp 22149 95
all 22150
imp 13591 12573
all 22152
all 22153
imp 22154 13611
imp 22155 95
imp 22156 95
imp 238 22157
imp 22158 95
imp 22159 95
all 22160
imp 22161 95
imp 22162 95
all 22163
imp 22164 95
imp 12691 13670
imp 22166 95
imp 22167 95
all 22168
imp 22169 95
imp 22165 22170
spec 13787 20 13788
spec 22171 8 22172
mp 22007 22173 2537
* 1356 786
* 8 22175
s 22176
+ 22177 0
= 22178 264
imp 22179 95
all 22180
imp 22181 95
+ 269 22176
= 133 22183
imp 22184 95
all 22185
imp 22186 95
imp 22187 95
imp 22182 22188
imp 22189 95
imp 257 22190
imp 13591 22191
all 22192
all 22193
s 11782
+ 22195 0
= 22196 13597
imp 22197 95
all 22198
imp 22199 95
+ 13602 11782
= 20 22201
imp 22202 95
all 22203
imp 22204 95
imp 22205 95
imp 22200 22206
imp 22207 95
imp 22208 95
imp 22194 22209
imp 22210 95
imp 22211 95
imp 238 22212
imp 22213 95
imp 22214 95
all 22215
imp 22216 95
imp 22217 95
all 22218
imp 22219 95
* 8 21546
s 22221
+ 22222 0
= 22223 264
imp 22224 95
all 22225
imp 22226 95
+ 269 22221
= 133 22228
imp 22229 95
all 22230
imp 22231 95
imp 22232 95
imp 22227 22233
imp 22234 95
imp 257 22235
imp 13715 22236
all 22237
all 22238
s 11821
+ 22240 0
= 22241 13721
imp 22242 95
all 22243
imp 22244 95
+ 13726 11821
= 20 22246
imp 22247 95
all 22248
imp 22249 95
imp 22250 95
imp 22245 22251
imp 22252 95
imp 22253 95
imp 22239 22254
imp 22255 95
imp 22256 95
imp 238 22257
imp 22258 95
imp 22259 95
all 22260
imp 22261 95
imp 22262 95
all 22263
imp 22264 95
= 175 2287
imp 22266 95
all 22267
imp 22268 95
* 1492 1301
* 8 22270
s 22271
+ 22272 0
= 22273 264
imp 22274 95
all 22275
imp 22276 95
+ 269 22271
= 133 22278
imp 22279 95
all 22280
imp 22281 95
imp 22282 95
imp 22277 22283
imp 22284 95
imp 257 22285
imp 22269 22286
all 22287
all 22288
s 1381
* 22290 8
s 22291
= 728 22292
imp 22293 95
all 22294
imp 22295 95
* 0 22292
+ 22297 118
= 20 22298
imp 22299 95
all 22300
imp 22301 95
imp 22302 95
imp 22296 22303
imp 22304 95
imp 22305 95
imp 22289 22306
imp 22307 95
imp 22308 95
imp 238 22309
imp 22310 95
imp 22311 95
all 22312
imp 22313 95
imp 22314 95
all 22315
imp 22316 95
* 65 11821
= 0 1209
* 75 11848
= 1021 22320
refl 118
law 22322
subst 11536 118 900 2537 22323
* 20 582
* 22325 0
= 22326 22320
subst 2101 20 10533 2537 12397
* 22325 900
= 22329 0
* 258 575
* 8 22331
* 0 22332
= 0 22320
= 22320 0
* 70 22331
* 14823 0
* 8 76
= 22337 22338
spec 92 0 2537
spec 91 8 22340
spec 22339 22331 22341
* 70 11821
* 14823 11848
= 22344 22337
* 582 0
= 22346 13778
spec 72 575 2537
spec 22347 258 22348
refl 22343
law 22350
subst 22345 11821 22331 22349 22351
* 0 11848
= 22320 22353
spec 72 8 2537
spec 14933 0 22355
refl 22318
law 22357
subst 22354 65 70 22356 22358
subst 22335 22343 22336 22352 22359
subst 22335 22336 22333 22342 22360
subst 22334 22318 22333 22361 22358
* 0 22331
* 8 22363
* 575 582
* 8 22365
* 20 22366
= 22367 0
* 65 22331
* 75 22365
* 0 22365
= 22370 22371
refl 22369
law 22373
subst 22372 65 70 22356 22374
= 0 22370
* 154 0
= 22377 20106
all 22378
spec 92 8 2537
spec 22379 0 22380
spec 90 22331 22381
subst 22376 22369 22364 22382 22374
subst 22368 22369 22336 22375 22383
subst 22368 22336 22333 22342 22384
* 575 10533
* 8 22386
* 582 900
* 20 22388
= 22389 76
= 22388 0
* 0 11821
* 8 11848
= 22393 65
refl 22392
law 22395
subst 22394 11821 22331 22349 22396
* 13668 258
* 821 0
* 8 22346
= 22399 22400
spec 91 575 22340
spec 22401 258 22402
* 575 0
* 22404 258
* 11858 575
= 22406 13668
spec 22347 0 22348
refl 22405
law 22409
subst 22407 22404 13668 22408 22410
= 0 22406
* 11858 0
* 582 65
= 22413 22414
* 11885 0
* 753 65
= 22416 22417
all 22418
spec 92 575 2537
spec 22419 0 22420
spec 22415 258 22421
subst 22412 22405 22386 22422 22410
subst 22391 22405 22398 22411 22423
subst 22391 22398 22392 22403 22424
subst 22391 22392 22363 22397 22425
refl 22387
law 22427
subst 22390 22386 22363 22426 22428
* 20 22346
= 22326 22430
spec 22379 575 22380
spec 22431 10533 22432
subst 22330 22387 22364 22429 22433
subst 22330 22364 22333 22385 22434
subst 22330 22333 22318 22362 22435
subst 22327 10533 20 22328 22436
subst 22321 900 118 22324 22437
refl 412
law 22439
subst 22319 412 22318 22438 22440
imp 1454 22236
all 22442
all 22443
= 1211 1460
imp 22445 95
all 22446
imp 22447 95
+ 1465 1209
= 20 22449
imp 22450 95
all 22451
imp 22452 95
imp 22453 95
imp 22448 22454
imp 22455 95
imp 22456 95
imp 22444 22457
imp 22458 95
imp 22459 95
imp 238 22460
imp 22461 95
imp 22462 95
all 22463
imp 22464 95
imp 22465 95
all 22466
imp 22467 95
imp 1360 22286
all 22469
all 22470
imp 22471 11320
imp 22472 95
imp 22473 95
imp 238 22474
imp 22475 95
imp 22476 95
all 22477
imp 22478 95
imp 22479 95
all 22480
imp 22481 95
* 118 22175
s 22483
+ 22484 0
= 22485 22292
imp 22486 95
all 22487
imp 22488 95
+ 22297 22483
= 20 22490
imp 22491 95
all 22492
imp 22493 95
imp 22494 95
imp 22489 22495
imp 22496 95
imp 22497 95
imp 22289 22498
imp 22499 95
imp 22500 95
imp 238 22501
imp 22502 95
imp 22503 95
all 22504
imp 22505 95
imp 22506 95
all 22507
imp 22508 95
imp 22482 22509
* 1269 1492
* 8 22511
s 22512
+ 22513 0
= 22514 264
imp 22515 95
all 22516
imp 22517 95
+ 269 22512
= 133 22519
imp 22520 95
all 22521
imp 22522 95
imp 22523 95
imp 22518 22524
imp 22525 95
imp 257 22526
imp 746 22527
all 22528
all 22529
imp 22530 840
imp 22531 95
imp 22532 95
imp 238 22533
imp 22534 95
imp 22535 95
all 22536
imp 22537 95
imp 22538 95
all 22539
imp 22540 95
imp 856 22527
all 22542
all 22543
* 118 21546
s 22545
+ 22546 0
= 22547 865
imp 22548 95
all 22549
imp 22550 95
+ 870 22545
= 20 22552
imp 22553 95
all 22554
imp 22555 95
imp 22556 95
imp 22551 22557
imp 22558 95
imp 22559 95
imp 22544 22560
imp 22561 95
imp 22562 95
imp 238 22563
imp 22564 95
imp 22565 95
all 22566
imp 22567 95
imp 22568 95
all 22569
imp 22570 95
imp 22541 22571
all 22572
spec 893 11821 2537
spec 22573 133 22574
spec 22510 65 22575
imp 12680 13816
imp 22577 95
imp 22578 95
imp 238 22579
imp 22580 95
imp 22581 95
all 22582
imp 22583 95
imp 22584 95
all 22585
imp 22586 95
imp 13078 1397
imp 22588 95
imp 22589 95
imp 238 22590
imp 22591 95
imp 22592 95
all 22593
imp 22594 95
imp 22595 95
all 22596
imp 22597 95
= 1073 1383
imp 22599 95
all 22600
imp 22601 95
+ 1388 1071
= 20 22603
imp 22604 95
all 22605
imp 22606 95
imp 22607 95
imp 22602 22608
imp 22609 95
imp 22610 95
imp 22471 22611
imp 22612 95
imp 22613 95
imp 238 22614
imp 22615 95
imp 22616 95
all 22617
imp 22618 95
imp 22619 95
all 22620
imp 22621 95
imp 13757 22622
imp 22598 22623
imp 1412 22527
all 22625
all 22626
= 1211 1418
imp 22628 95
all 22629
imp 22630 95
+ 1423 1209
= 20 22632
imp 22633 95
all 22634
imp 22635 95
imp 22636 95
imp 22631 22637
imp 22638 95
imp 22639 95
imp 22627 22640
imp 22641 95
imp 22642 95
imp 238 22643
imp 22644 95
imp 22645 95
all 22646
imp 22647 95
imp 22648 95
all 22649
imp 22650 95
imp 13350 22651
imp 13132 22652
all 22653
spec 22654 8 2537
spec 22624 0 22655
mp 22587 22656 2537
mp 13633 22657 2537
mp 22468 22576 22658
subst 22317 22318 412 22441 22659
intro 22660
mp 13682 22661 13801
intro 22662
mp 13633 22663 13861
intro 22664
mp 13685 22665 2537
mp 22265 2537 22666
intro 22667
gen 22668
mp 13687 13791 22669
intro 22670
dne 22671
intro 22672
mp 22148 2537 13798
intro 22674
dne 22675
mp 13682 22673 22676
intro 22677
mp 12627 2537 2537
intro 22679
intro 22680
mp 22148 2537 22681
intro 22682
dne 22683
mp 12627 22678 22684
intro 22685
mp 22149 22686 2537
mp 22220 2537 22687
intro 22688
gen 22689
mp 22151 22174 22690
intro 22691
dne 22692
intro 22693
intro 22694
gen 22695
gen 22696
intro 22697
gen 22698
mp 22040 22147 22699
gen 22700
gen 22701
mp 1242 21993 22702
intro 22703
imp 12911 114
imp 22007 22705
all 22706
all 22707
imp 1184 22708
all 22709
imp 12866 114
imp 22051 22711
all 22712
all 22713
ind 1184
imp 2160 127
spec 116 8 2537
spec 22716 0 22717
subst 5725 57 0 13573 4595
subst 12355 57 8 22134 22719
mp 110 22718 22720
intro 22721
intro 22722
gen 22723
gen 22724
mp 22714 22715 22725
+ 22325 0
= 22727 118
imp 22728 95
all 22729
imp 22730 95
= 134 22325
imp 22732 95
all 22733
imp 22734 95
* 118 753
= 3260 22736
imp 22737 95
all 22738
imp 22739 95
+ 22736 0
= 22741 8
imp 22742 95
all 22743
imp 22744 95
imp 22745 9869
imp 22740 22746
= 10677 20
imp 22748 95
all 22749
imp 22750 95
imp 114 12062
imp 22751 22752
all 22753
spec 131 118 2537
spec 22754 900 22755
spec 22747 20 22756
= 118 900
imp 13793 9869
spec 116 118 2537
spec 22759 900 22760
mp 22758 22761 2537
mp 22735 22757 22762
+ 900 0
= 22764 118
imp 22765 95
all 22766
imp 22767 95
= 22727 900
imp 22769 95
all 22770
imp 22771 95
= 22741 22325
imp 22773 95
all 22774
imp 22775 95
= 22727 8
imp 22777 95
all 22778
imp 22779 95
imp 22780 22745
imp 22776 22781
* 133 786
+ 22783 0
= 22784 20
imp 22785 95
all 22786
imp 22787 95
= 22784 8
imp 22789 95
all 22790
imp 22791 95
imp 114 22792
imp 22788 22793
all 22794
spec 131 900 2537
spec 22795 10533 22796
spec 22782 20 22797
= 22741 75
imp 22799 95
all 22800
imp 22801 95
imp 21915 22802
imp 123 22803
= 11593 154
imp 22805 95
all 22806
imp 22807 95
imp 114 22808
imp 3264 22809
all 22810
all 22811
spec 163 8 2537
spec 22812 0 22813
spec 161 575 22814
spec 22804 258 22815
imp 13757 127
imp 22598 22817
imp 13350 114
imp 13132 22819
all 22820
spec 22821 8 2537
spec 22818 0 22822
mp 22587 22823 2537
mp 13633 22824 2537
mp 114 22816 22825
mp 21911 22826 2537
mp 22772 22798 22827
= 10533 20
= 900 0
imp 22830 22780
spec 116 10533 2537
spec 22831 20 22832
mp 22829 22833 22328
mp 22768 22828 22834
mp 22731 22763 22835
intro 22836
mp 13682 22837 13801
intro 22838
mp 13633 22839 13861
intro 22840
mp 13685 22841 2537
mp 138 2537 22842
intro 22843
gen 22844
mp 13687 13791 22845
intro 22846
dne 22847
intro 22848
mp 13682 22849 22676
intro 22850
mp 12627 22851 22684
intro 22852
mp 22149 22853 2537
mp 123 2537 22854
intro 22855
gen 22856
mp 22151 22174 22857
intro 22858
dne 22859
intro 22860
intro 22861
gen 22862
gen 22863
intro 22864
gen 22865
mp 22710 22726 22866
intro 22867
gen 22868
gen 22869
mp 1188 22704 22870
intro 22871
* 753 852
= 175 22873
imp 22874 95
all 22875
imp 22876 95
imp 22877 1048
all 22878
all 22879
* 575 624
s 22881
* 22882 8
s 22883
= 728 22884
imp 22885 95
all 22886
imp 22887 95
* 0 22884
+ 22889 118
= 20 22890
imp 22891 95
all 22892
imp 22893 95
imp 22894 95
imp 22888 22895
imp 22896 95
imp 22897 95
imp 22880 22898
imp 22899 95
imp 22900 95
imp 238 22901
imp 22902 95
imp 22903 95
all 22904
imp 22905 95
imp 22906 95
all 22907
imp 22908 95
imp 970 22909
all 22910
imp 1148 22911
all 22912
* 582 1
= 175 22914
imp 22915 95
all 22916
imp 22917 95
imp 22918 990
all 22919
all 22920
* 258 1
s 22922
* 22923 8
s 22924
= 728 22925
imp 22926 95
all 22927
imp 22928 95
* 0 22925
+ 22930 118
= 20 22931
imp 22932 95
all 22933
imp 22934 95
imp 22935 95
imp 22929 22936
imp 22937 95
imp 22938 95
imp 22921 22939
imp 22940 95
imp 22941 95
imp 238 22942
imp 22943 95
imp 22944 95
all 22945
imp 22946 95
imp 22947 95
all 22948
imp 22949 95
imp 942 22950
all 22951
ind 1148
* 753 1
= 175 22954
imp 22955 95
all 22956
imp 22957 95
imp 22958 1048
all 22959
all 22960
* 575 1
s 22962
* 22963 8
s 22964
= 728 22965
imp 22966 95
all 22967
imp 22968 95
* 0 22965
+ 22970 118
= 20 22971
imp 22972 95
all 22973
imp 22974 95
imp 22975 95
imp 22969 22976
imp 22977 95
imp 22978 95
imp 22961 22979
imp 22980 95
imp 22981 95
imp 238 22982
imp 22983 95
imp 22984 95
all 22985
imp 22986 95
imp 22987 95
all 22988
imp 22989 95
imp 574 1048
all 22991
all 22992
= 223 4691
imp 22994 95
all 22995
imp 22996 95
+ 4696 57
= 20 22998
imp 22999 95
all 23000
imp 23001 95
imp 23002 95
imp 22997 23003
imp 23004 95
imp 23005 95
imp 22993 23006
imp 23007 95
imp 23008 95
imp 238 23009
imp 23010 95
imp 23011 95
all 23012
imp 23013 95
imp 23014 95
all 23015
imp 23016 95
* 118 1
= 0 23018
refl 13940
law 23020
subst 23019 13940 1 13942 23021
spec 293 118 2537
subst 23017 1 13940 23022 23023
subst 22990 57 0 12871 23024
intro 23025
gen 23026
mp 22952 22953 23027
* 786 1458
= 175 23029
imp 23030 95
all 23031
imp 23032 95
imp 23033 12573
all 23034
all 23035
* 582 626
s 23037
* 23038 8
s 23039
= 625 23040
imp 23041 95
all 23042
imp 23043 95
* 0 23040
+ 23045 133
= 20 23046
imp 23047 95
all 23048
imp 23049 95
imp 23050 95
imp 23044 23051
imp 23052 95
imp 23053 95
imp 23036 23054
imp 23055 95
imp 23056 95
imp 238 23057
imp 23058 95
imp 23059 95
all 23060
imp 23061 95
imp 23062 95
all 23063
imp 23064 95
* 1356 1381
= 175 23066
imp 23067 95
all 23068
imp 23069 95
imp 23070 12650
all 23071
all 23072
s 22873
* 23074 8
s 23075
= 728 23076
imp 23077 95
all 23078
imp 23079 95
* 0 23076
+ 23081 118
= 20 23082
imp 23083 95
all 23084
imp 23085 95
imp 23086 95
imp 23080 23087
imp 23088 95
imp 23089 95
imp 23073 23090
imp 23091 95
imp 23092 95
imp 238 23093
imp 23094 95
imp 23095 95
all 23096
imp 23097 95
imp 23098 95
all 23099
imp 23100 95
subst 2121 8 1021 2537 12348
imp 574 12650
all 23103
all 23104
= 10013 4691
imp 23106 95
all 23107
imp 23108 95
+ 4696 10011
= 20 23110
imp 23111 95
all 23112
imp 23113 95
imp 23114 95
imp 23109 23115
imp 23116 95
imp 23117 95
imp 23105 23118
imp 23119 95
imp 23120 95
imp 238 23121
imp 23122 95
imp 23123 95
all 23124
imp 23125 95
imp 23126 95
all 23127
imp 23128 95
+ 152 133
* 133 174
+ 1071 258
= 23132 0
+ 14793 133
* 258 362
= 0 23135
= 23135 0
* 133 9090
* 258 15169
= 23139 0
+ 133 14793
= 3260 12185
spec 18 133 2537
spec 23142 14793 23143
* 133 57
+ 23145 152
* 258 57
+ 23147 1071
= 23148 0
+ 133 152
+ 258 1071
= 23151 3260
= 11607 10533
spec 72 133 2537
spec 23153 20 23154
refl 23150
law 23156
subst 23152 152 14793 23155 23157
+ 0 1071
= 23148 23159
spec 59 133 2537
refl 23146
law 23162
subst 23160 23145 133 23161 23163
subst 23149 23150 23141 23158 23164
* 258 295
+ 23147 11607
= 23166 23167
* 575 11
+ 11831 22404
= 23169 23170
all 23171
spec 80 133 2537
spec 23172 57 23173
spec 23168 20 23174
subst 23140 23146 23141 23165 23175
subst 23140 23141 23134 23144 23176
= 23135 11607
= 362 0
+ 20 57
spec 19702 57 19703
= 0 15197
= 15197 0
+ 20 1
s 23184
= 15205 199
add0 20
law 23187
refl 23185
law 23189
subst 23186 23184 20 23188 23190
addS 20 1
law 23192
subst 23183 23185 174 23191 23193
refl 23180
law 23195
subst 23182 23180 174 23194 23196
subst 23179 23180 9090 23181 23197
refl 23131
law 23199
subst 23178 174 9090 23198 23200
subst 23137 23138 23134 23177 23201
subst 23136 23131 23134 23202 23200
= 23132 12185
refl 23130
law 23205
subst 23204 152 14793 23155 23206
subst 23133 23134 23131 23203 23207
imp 12576 2268
imp 23209 95
imp 23210 95
imp 238 23211
imp 23212 95
imp 23213 95
all 23214
imp 23215 95
imp 23216 95
all 23217
imp 23218 95
+ 9838 1356
= 175 23220
imp 23221 95
all 23222
imp 23223 95
imp 23224 12650
all 23225
all 23226
+ 1110 753
s 23228
* 23229 8
s 23230
= 1211 23231
imp 23232 95
all 23233
imp 23234 95
* 0 23231
+ 23236 1209
= 20 23237
imp 23238 95
all 23239
imp 23240 95
imp 23241 95
imp 23235 23242
imp 23243 95
imp 23244 95
imp 23227 23245
imp 23246 95
imp 23247 95
imp 238 23248
imp 23249 95
imp 23250 95
all 23251
imp 23252 95
imp 23253 95
all 23254
imp 23255 95
imp 13757 23256
+ 9890 575
= 175 23258
imp 23259 95
all 23260
imp 23261 95
imp 23262 12716
all 23263
all 23264
+ 9819 133
s 23266
* 23267 8
s 23268
= 1073 23269
imp 23270 95
all 23271
imp 23272 95
* 0 23269
+ 23274 1071
= 20 23275
imp 23276 95
all 23277
imp 23278 95
imp 23279 95
imp 23273 23280
imp 23281 95
imp 23282 95
imp 23265 23283
imp 23284 95
imp 23285 95
imp 238 23286
imp 23287 95
imp 23288 95
all 23289
imp 23290 95
imp 23291 95
all 23292
imp 23293 95
imp 13024 23294
all 23295
= 175 9819
imp 23297 95
all 23298
imp 23299 95
imp 23300 12573
all 23301
all 23302
s 9852
* 23304 8
s 23305
= 728 23306
imp 23307 95
all 23308
imp 23309 95
* 0 23306
+ 23311 118
= 20 23312
imp 23313 95
all 23314
imp 23315 95
imp 23316 95
imp 23310 23317
imp 23318 95
imp 23319 95
imp 23303 23320
imp 23321 95
imp 23322 95
imp 238 23323
imp 23324 95
imp 23325 95
all 23326
imp 23327 95
imp 23328 95
all 23329
imp 23330 95
= 175 9838
imp 23332 95
all 23333
imp 23334 95
imp 23335 12650
all 23336
all 23337
s 1110
* 23339 8
s 23340
= 728 23341
imp 23342 95
all 23343
imp 23344 95
* 0 23341
+ 23346 118
= 20 23347
imp 23348 95
all 23349
imp 23350 95
imp 23351 95
imp 23345 23352
imp 23353 95
imp 23354 95
imp 23338 23355
imp 23356 95
imp 23357 95
imp 238 23358
imp 23359 95
imp 23360 95
all 23361
imp 23362 95
imp 23363 95
all 23364
imp 23365 95
* 1492 1356
+ 23367 575
= 175 23368
imp 23369 95
all 23370
imp 23371 95
imp 23372 12765
all 23373
all 23374
+ 9838 133
s 23376
* 23377 8
s 23378
= 1073 23379
imp 23380 95
all 23381
imp 23382 95
* 0 23379
+ 23384 1071
= 20 23385
imp 23386 95
all 23387
imp 23388 95
imp 23389 95
imp 23383 23390
imp 23391 95
imp 23392 95
imp 23375 23393
imp 23394 95
imp 23395 95
imp 238 23396
imp 23397 95
imp 23398 95
all 23399
imp 23400 95
imp 23401 95
all 23402
imp 23403 95
imp 13274 23404
all 23405
all 23406
imp 23366 23407
imp 1067 1323
all 23409
all 23410
imp 23411 1091
imp 23412 95
imp 23413 95
imp 238 23414
imp 23415 95
imp 23416 95
all 23417
imp 23418 95
imp 23419 95
all 23420
imp 23421 95
imp 13364 23422
all 23423
all 23424
imp 13024 23425
all 23426
spec 1108 258 2537
spec 23427 152 23428
spec 23408 0 23429
imp 12922 23366
spec 23431 0 2537
mp 1020 23432 2537
mp 23331 23430 23433
spec 23296 133 23434
spec 23257 118 23435
mp 23219 23436 2537
subst 23129 23130 23131 23208 23437
subst 23101 1021 8 23102 23438
intro 23439
mp 1022 23440 12978
intro 23441
mp 1020 23442 12989
intro 23443
mp 1025 23444 2537
mp 23065 2537 23445
intro 23446
gen 23447
mp 1027 12972 23448
intro 23449
dne 23450
intro 23451
gen 23452
intro 23453
gen 23454
mp 22913 23028 23455
intro 23456
gen 23457
gen 23458
gen 23459
mp 1153 22872 23460
intro 23461
+ 753 852
= 175 23463
imp 23464 95
all 23465
imp 23466 95
imp 23467 1048
all 23468
all 23469
+ 575 624
s 23471
* 23472 8
s 23473
= 1073 23474
imp 23475 95
all 23476
imp 23477 95
* 0 23474
+ 23479 1071
= 20 23480
imp 23481 95
all 23482
imp 23483 95
imp 23484 95
imp 23478 23485
imp 23486 95
imp 23487 95
imp 23470 23488
imp 23489 95
imp 23490 95
imp 238 23491
imp 23492 95
imp 23493 95
all 23494
imp 23495 95
imp 23496 95
all 23497
imp 23498 95
imp 12945 23499
all 23500
imp 1104 23501
all 23502
+ 582 1
= 175 23504
imp 23505 95
all 23506
imp 23507 95
imp 23508 990
all 23509
all 23510
+ 258 1
s 23512
* 23513 8
s 23514
= 1211 23515
imp 23516 95
all 23517
imp 23518 95
* 0 23515
+ 23520 1209
= 20 23521
imp 23522 95
all 23523
imp 23524 95
imp 23525 95
imp 23519 23526
imp 23527 95
imp 23528 95
imp 23511 23529
imp 23530 95
imp 23531 95
imp 238 23532
imp 23533 95
imp 23534 95
all 23535
imp 23536 95
imp 23537 95
all 23538
imp 23539 95
imp 13568 23540
all 23541
ind 1104
+ 753 1
= 175 23544
imp 23545 95
all 23546
imp 23547 95
imp 23548 1048
all 23549
all 23550
+ 575 1
s 23552
* 23553 8
s 23554
= 728 23555
imp 23556 95
all 23557
imp 23558 95
* 0 23555
+ 23560 118
= 20 23561
imp 23562 95
all 23563
imp 23564 95
imp 23565 95
imp 23559 23566
imp 23567 95
imp 23568 95
imp 23551 23569
imp 23570 95
imp 23571 95
imp 238 23572
imp 23573 95
imp 23574 95
all 23575
imp 23576 95
imp 23577 95
all 23578
imp 23579 95
= 76 20
spec 22130 0 22131
mp 13568 23582 2537
subst 12355 0 57 23583 12357
spec 59 8 2537
subst 23581 57 0 23584 23585
subst 22114 65 8 23586 22139
= 1380 4691
imp 23588 95
all 23589
imp 23590 95
+ 4696 258
= 20 23592
imp 23593 95
all 23594
imp 23595 95
imp 23596 95
imp 23591 23597
imp 23598 95
imp 23599 95
imp 22993 23600
imp 23601 95
imp 23602 95
imp 238 23603
imp 23604 95
imp 23605 95
all 23606
imp 23607 95
imp 23608 95
all 23609
imp 23610 95
= 0 15204
refl 23184
law 23613
subst 23612 23184 20 23188 23614
subst 23611 20 23184 23615 2537
subst 23580 8 65 23587 23616
intro 23617
gen 23618
mp 23542 23543 23619
imp 12880 12573
all 23621
all 23622
imp 23623 12900
imp 23624 95
imp 23625 95
imp 238 23626
imp 23627 95
imp 23628 95
all 23629
imp 23630 95
imp 23631 95
all 23632
imp 23633 95
imp 2018 12650
all 23635
all 23636
imp 23637 12616
imp 23638 95
imp 23639 95
imp 238 23640
imp 23641 95
imp 23642 95
all 23643
imp 23644 95
imp 23645 95
all 23646
imp 23647 95
imp 23648 13670
imp 23649 95
imp 23650 95
all 23651
imp 23652 95
imp 23634 23653
spec 13787 8 13788
spec 23654 0 23655
mp 12945 23656 2537
+ 786 1458
= 175 23658
imp 23659 95
all 23660
imp 23661 95
imp 23662 12573
all 23663
all 23664
+ 582 626
s 23666
* 23667 8
s 23668
= 14976 23669
imp 23670 95
all 23671
imp 23672 95
* 0 23669
+ 23674 1118
= 20 23675
imp 23676 95
all 23677
imp 23678 95
imp 23679 95
imp 23673 23680
imp 23681 95
imp 23682 95
imp 23665 23683
imp 23684 95
imp 23685 95
imp 238 23686
imp 23687 95
imp 23688 95
all 23689
imp 23690 95
imp 23691 95
all 23692
imp 23693 95
+ 1356 1381
= 175 23695
imp 23696 95
all 23697
imp 23698 95
imp 23699 12650
all 23700
all 23701
s 23463
* 23703 8
s 23704
= 728 23705
imp 23706 95
all 23707
imp 23708 95
* 0 23705
+ 23710 118
= 20 23711
imp 23712 95
all 23713
imp 23714 95
imp 23715 95
imp 23709 23716
imp 23717 95
imp 23718 95
imp 23702 23719
imp 23720 95
imp 23721 95
imp 238 23722
imp 23723 95
imp 23724 95
all 23725
imp 23726 95
imp 23727 95
all 23728
imp 23729 95
* 317 258
* 2153 575
= 23732 0
* 118 10533
* 133 900
= 23735 11572
subst 2121 8 10533 2537 12348
refl 23734
law 23738
subst 23736 10533 8 23737 23739
* 0 860
= 0 23735
= 23735 0
* 1021 258
* 9809 0
* 8 11572
= 23745 23746
spec 91 118 22340
spec 23747 258 23748
= 23732 13668
spec 15032 0 15033
refl 23731
law 23752
subst 23750 317 1021 23751 23753
= 0 23732
* 2153 0
* 133 65
= 23756 23757
* 11806 0
* 258 65
= 23759 23760
all 23761
spec 92 118 2537
spec 23762 0 23763
spec 23758 258 23764
subst 23755 23731 23734 23765 23753
subst 23743 23731 23744 23754 23766
subst 23743 23744 23741 23749 23767
subst 23742 23734 23741 23768 23739
subst 23733 23744 23741 23749 23754
subst 23733 23741 23734 23769 23770
subst 23733 23734 154 23740 23771
* 2540 786
s 23773
+ 23774 0
= 23775 4691
imp 23776 95
all 23777
imp 23778 95
+ 4696 23773
= 20 23780
imp 23781 95
all 23782
imp 23783 95
imp 23784 95
imp 23779 23785
imp 23786 95
imp 23787 95
imp 23105 23788
imp 23789 95
imp 23790 95
imp 238 23791
imp 23792 95
imp 23793 95
all 23794
imp 23795 95
imp 23796 95
all 23797
imp 23798 95
s 139
+ 133 174
+ 258 118
s 23802
= 23803 0
+ 57 19438
+ 258 362
= 0 23806
= 23806 0
+ 133 9090
+ 258 15169
= 23810 0
+ 57 139
+ 57 23802
= 23813 295
spec 23142 20 23143
refl 23812
law 23816
subst 23814 139 19438 23815 23817
+ 258 295
+ 57 3260
= 23819 23820
spec 10680 57 10681
spec 23821 20 23822
subst 23811 23812 23805 23818 23823
= 23806 3260
refl 23801
law 23826
subst 23825 174 9090 23198 23827
subst 23808 23809 23805 23824 23828
subst 23807 23801 23805 23829 23827
+ 19438 57
+ 118 258
+ 23832 57
= 23833 0
+ 20 15171
+ 118 295
+ 57 119
= 23836 23837
spec 19395 57 19396
spec 23838 133 23839
+ 20 15201
+ 258 57
+ 118 23842
= 23843 119
spec 23142 57 23143
refl 23841
law 23846
subst 23844 15201 15171 23845 23847
+ 23832 0
+ 118 3260
= 23849 23850
spec 19501 133 19502
spec 23851 57 23852
subst 23834 23841 23835 23848 23853
subst 23834 23835 23805 23840 23854
s 19438
= 0 23833
+ 19438 1
s 23858
+ 23832 1
s 23860
= 23861 199
add0 19438
law 23863
refl 23859
law 23865
subst 23862 23858 19438 23864 23866
addS 19438 1
law 23868
subst 23834 23859 23856 23867 23869
refl 23831
law 23871
subst 23857 23831 23856 23870 23872
= 23803 199
refl 23800
law 23875
subst 23874 139 19438 23815 23876
subst 23804 23856 23831 23873 23877
subst 23804 23831 23805 23855 23878
subst 23804 23805 23801 23830 23879
+ 786 582
= 175 23881
imp 23882 95
all 23883
imp 23884 95
imp 23885 12573
all 23886
all 23887
+ 582 258
s 23889
* 23890 8
s 23891
= 13051 23892
imp 23893 95
all 23894
imp 23895 95
* 0 23892
+ 23897 13049
= 20 23898
imp 23899 95
all 23900
imp 23901 95
imp 23902 95
imp 23896 23903
imp 23904 95
imp 23905 95
imp 23888 23906
imp 23907 95
imp 23908 95
imp 238 23909
imp 23910 95
imp 23911 95
all 23912
imp 23913 95
imp 23914 95
all 23915
imp 23916 95
+ 1356 753
= 175 23918
imp 23919 95
all 23920
imp 23921 95
imp 23922 12650
all 23923
all 23924
s 1063
* 23926 8
s 23927
= 728 23928
imp 23929 95
all 23930
imp 23931 95
* 0 23928
+ 23933 118
= 20 23934
imp 23935 95
all 23936
imp 23937 95
imp 23938 95
imp 23932 23939
imp 23940 95
imp 23941 95
imp 23925 23942
imp 23943 95
imp 23944 95
imp 238 23945
imp 23946 95
imp 23947 95
all 23948
imp 23949 95
imp 23950 95
all 23951
imp 23952 95
s 23918
= 175 23954
imp 23955 95
all 23956
imp 23957 95
imp 23958 12650
all 23959
all 23960
* 118 786
s 23962
+ 23963 0
s 23926
* 23965 8
s 23966
= 23964 23967
imp 23968 95
all 23969
imp 23970 95
* 0 23967
+ 23972 23962
= 20 23973
imp 23974 95
all 23975
imp 23976 95
imp 23977 95
imp 23971 23978
imp 23979 95
imp 23980 95
imp 23961 23981
imp 23982 95
imp 23983 95
imp 238 23984
imp 23985 95
imp 23986 95
all 23987
imp 23988 95
imp 23989 95
all 23990
imp 23991 95
imp 23953 23992
imp 856 12716
all 23994
all 23995
* 118 1356
s 23997
+ 23998 0
= 23999 865
imp 24000 95
all 24001
imp 24002 95
+ 870 23997
= 20 24004
imp 24005 95
all 24006
imp 24007 95
imp 24008 95
imp 24003 24009
imp 24010 95
imp 24011 95
imp 23996 24012
imp 24013 95
imp 24014 95
imp 238 24015
imp 24016 95
imp 24017 95
all 24018
imp 24019 95
imp 24020 95
all 24021
imp 24022 95
imp 13024 24023
all 24024
spec 893 258 2537
spec 24025 139 24026
spec 23993 317 24027
= 13230 23928
imp 24029 95
all 24030
imp 24031 95
+ 23933 13228
= 20 24033
imp 24034 95
all 24035
imp 24036 95
imp 24037 95
imp 24032 24038
imp 24039 95
imp 24040 95
imp 23925 24041
imp 24042 95
imp 24043 95
imp 238 24044
imp 24045 95
imp 24046 95
all 24047
imp 24048 95
imp 24049 95
all 24050
imp 24051 95
imp 23648 24052
spec 24053 0 2537
mp 12959 24054 2537
mp 23917 24028 24055
subst 23799 23800 23801 23880 24056
subst 23730 23731 154 23772 24057
intro 24058
mp 12960 2537 2537
intro 24060
intro 24061
mp 12962 2537 24062
intro 24063
dne 24064
mp 12960 24059 24065
intro 24066
mp 12959 2537 2537
intro 24068
intro 24069
mp 12962 2537 24070
intro 24071
dne 24072
mp 12959 24067 24073
intro 24074
mp 12963 24075 2537
mp 23694 2537 24076
intro 24077
gen 24078
mp 12965 23657 24079
intro 24080
dne 24081
intro 24082
gen 24083
intro 24084
gen 24085
mp 23503 23620 24086
intro 24087
gen 24088
gen 24089
gen 24090
mp 1109 23462 24091
intro 24092
imp 13587 95
= 118 10533
imp 24095 95
imp 13633 24096
imp 24097 95
imp 24098 95
all 24099
imp 24100 95
* 626 20
s 24102
= 10 24103
imp 24104 95
all 24105
imp 24106 95
* 0 24103
+ 24108 8
= 118 24109
imp 24110 95
all 24111
imp 24112 95
imp 24113 95
imp 24107 24114
imp 24115 95
imp 24116 95
all 24117
= 258 250
imp 24119 95
all 24120
imp 24121 95
imp 24122 95
imp 248 24123
imp 24124 95
imp 24125 95
all 24126
imp 24127 95
all 24128
spec 399 8 2537
spec 24129 0 24130
spec 397 118 24131
= 133 13668
imp 24133 95
imp 13757 24134
imp 24135 95
imp 24136 95
all 24137
imp 24138 95
spec 24137 0 2537
= 133 231
imp 24141 95
all 24142
imp 24143 95
imp 24144 95
imp 229 24145
imp 24146 95
= 575 250
imp 24148 95
all 24149
imp 24150 95
imp 24151 95
imp 248 24152
imp 24153 95
= 575 1040
imp 24155 95
all 24156
imp 24157 95
imp 24158 95
imp 1039 24159
imp 24160 95
imp 24154 24161
imp 2018 24162
all 24163
all 24164
= 175 2023
imp 24166 95
all 24167
imp 24168 95
+ 2028 20
= 133 24170
imp 24171 95
all 24172
imp 24173 95
imp 24174 95
imp 24169 24175
imp 24176 95
imp 24177 95
imp 24165 24178
imp 24179 95
imp 24180 95
imp 24147 24181
imp 24182 95
imp 24183 95
all 24184
imp 24185 95
spec 13631 20 2537
s 10595
= 223 24188
imp 24189 95
all 24190
imp 24191 95
* 0 24188
+ 24193 57
= 118 24194
imp 24195 95
all 24196
imp 24197 95
imp 24198 95
imp 24192 24199
imp 24200 95
* 262 133
s 24202
= 977 24203
imp 24204 95
all 24205
imp 24206 95
* 0 24203
+ 24208 975
= 258 24209
imp 24210 95
all 24211
imp 24212 95
imp 24213 95
imp 24207 24214
imp 24215 95
imp 810 24216
imp 974 24217
all 24218
all 24219
imp 24220 24117
imp 24221 95
imp 24222 95
imp 24201 24223
imp 24224 95
spec 24184 8 2537
mp 24201 2537 2537
= 728 1381
imp 24228 95
all 24229
imp 24230 95
= 10 447
imp 24232 95
all 24233
imp 24234 95
* 0 447
+ 24236 8
= 575 24237
imp 24238 95
all 24239
imp 24240 95
imp 24241 95
imp 24235 24242
imp 24243 95
s 362
* 24245 258
s 24246
= 1035 24247
imp 24248 95
all 24249
imp 24250 95
* 0 24247
+ 24252 1033
= 575 24253
imp 24254 95
all 24255
imp 24256 95
imp 24257 95
imp 24251 24258
imp 24259 95
imp 24244 24260
imp 24231 24261
* 262 575
s 24263
= 12560 24264
imp 24265 95
all 24266
imp 24267 95
* 0 24264
+ 24269 12558
= 582 24270
imp 24271 95
all 24272
imp 24273 95
imp 24274 95
imp 24268 24275
imp 24276 95
imp 591 24277
imp 13715 24278
all 24279
spec 24280 8 2537
spec 24262 0 24281
= 12696 1458
imp 24283 95
all 24284
imp 24285 95
imp 21915 12227
imp 11847 24287
= 625 20
imp 24289 95
all 24290
imp 24291 95
imp 114 12014
imp 24292 24293
all 24294
spec 131 9 2537
spec 24295 575 24296
spec 24288 852 24297
mp 974 24298 2537
spec 108 575 2537
mp 24286 24299 24300
mp 12880 24282 24301
mp 810 24302 2537
intro 24303
intro 24304
gen 24305
gen 24306
mp 24220 2537 24307
mp 24116 24308 2537
intro 24309
mp 24222 24227 24310
intro 24311
mp 24225 24226 24312
intro 24313
mp 24186 24187 24314
intro 24315
mp 13633 2537 24316
* 12884 20
s 24318
= 902 24319
imp 24320 95
all 24321
imp 24322 95
* 0 24319
+ 24324 900
= 118 24325
imp 24326 95
all 24327
imp 24328 95
imp 24329 95
imp 24323 24330
imp 24331 95
= 625 24319
imp 24333 95
all 24334
imp 24335 95
+ 24324 133
= 118 24337
imp 24338 95
all 24339
imp 24340 95
imp 24341 95
imp 24336 24342
imp 24343 95
* 13595 118
s 24345
= 1380 24346
imp 24347 95
all 24348
imp 24349 95
* 0 24346
+ 24351 258
= 133 24352
imp 24353 95
all 24354
imp 24355 95
imp 24356 95
imp 24350 24357
imp 24358 95
= 10 24346
imp 24360 95
all 24361
imp 24362 95
+ 24351 8
= 133 24364
imp 24365 95
all 24366
imp 24367 95
imp 24368 95
imp 24363 24369
imp 24370 95
imp 24371 13793
imp 24359 24372
* 13719 133
s 24374
= 175 24375
imp 24376 95
all 24377
imp 24378 95
* 0 24375
+ 24380 20
= 258 24381
imp 24382 95
all 24383
imp 24384 95
imp 24385 95
imp 24379 24386
imp 24387 95
= 10 24375
imp 24389 95
all 24390
imp 24391 95
+ 24380 8
= 258 24393
imp 24394 95
all 24395
imp 24396 95
imp 24397 95
imp 24392 24398
imp 24399 95
imp 24400 110
imp 24388 24401
all 24402
= 175 447
imp 24404 95
all 24405
imp 24406 95
+ 24236 20
= 575 24408
imp 24409 95
all 24410
imp 24411 95
imp 24412 95
imp 24407 24413
imp 24414 95
imp 24244 110
imp 24415 24416
all 24417
all 24418
= 582 525
imp 24420 95
all 24421
imp 24422 95
imp 24423 95
imp 523 24424
imp 24425 95
= 582 680
imp 24427 95
all 24428
imp 24429 95
imp 24430 95
imp 679 24431
imp 24432 95
imp 24433 110
imp 24426 24434
all 24435
all 24436
all 24437
spec 693 20 2537
spec 24438 8 24439
spec 24419 624 24440
spec 24403 118 24441
spec 24373 10533 24442
mp 24344 24443 2537
= 1380 626
imp 24445 95
all 24446
imp 24447 95
= 1327 852
imp 24449 95
all 24450
imp 24451 95
* 852 118
s 24453
= 10 24454
imp 24455 95
all 24456
imp 24457 95
* 0 24454
+ 24459 8
= 133 24460
imp 24461 95
all 24462
imp 24463 95
imp 24464 95
imp 24458 24465
imp 24466 95
= 823 24346
imp 24468 95
all 24469
imp 24470 95
+ 24351 821
= 133 24472
imp 24473 95
all 24474
imp 24475 95
imp 24476 95
imp 24471 24477
imp 24478 95
imp 24467 24479
imp 24452 24480
imp 12880 24217
all 24482
spec 24483 133 2537
spec 24481 0 24484
spec 98 624 2537
mp 24448 24485 24486
mp 24116 24487 2537
mp 24332 24444 24488
mp 24095 24317 24489
intro 24490
mp 24098 24140 24491
intro 24492
mp 24139 2537 24493
intro 24494
gen 24495
mp 24118 24132 24496
intro 24497
dne 24498
intro 24499
mp 958 2537 2537
intro 24501
intro 24502
mp 960 2537 24503
intro 24504
dne 24505
mp 958 24500 24506
intro 24507
mp 859 2537 2537
intro 24509
intro 24510
mp 960 2537 24511
intro 24512
dne 24513
mp 859 24508 24514
intro 24515
mp 961 2537 2537
intro 24517
intro 24518
mp 963 2537 24519
intro 24520
dne 24521
mp 961 24516 24522
intro 24523
mp 238 2537 2537
intro 24525
intro 24526
mp 963 2537 24527
intro 24528
dne 24529
mp 238 24524 24530
intro 24531
mp 964 24532 2537
mp 24101 2537 24533
intro 24534
gen 24535
mp 966 2537 24536
intro 24537
dne 24538
mp 24094 2537 24539
intro 24540
gen 24541
mp 969 2537 24542
intro 24543
dne 24544
intro 24545
gen 24546
gen 24547
gen 24548
mp 1032 24093 24549
intro 24550
= 8 57
= 20 57
= 625 24188
imp 24554 95
all 24555
imp 24556 95
+ 24193 133
= 118 24558
imp 24559 95
all 24560
imp 24561 95
imp 24562 95
imp 24557 24563
imp 24564 95
= 10 24188
imp 24566 95
all 24567
imp 24568 95
+ 24193 8
= 118 24570
imp 24571 95
all 24572
imp 24573 95
imp 24574 95
imp 24569 24575
imp 24576 95
imp 24577 11788
imp 24565 24578
s 19561
= 175 24580
imp 24581 95
all 24582
imp 24583 95
* 0 24580
+ 24585 20
= 133 24586
imp 24587 95
all 24588
imp 24589 95
imp 24590 95
imp 24584 24591
imp 24592 95
= 10 24580
imp 24594 95
all 24595
imp 24596 95
+ 24585 8
= 133 24598
imp 24599 95
all 24600
imp 24601 95
imp 24602 95
imp 24597 24603
imp 24604 95
imp 24605 110
imp 24593 24606
all 24607
= 575 525
imp 24609 95
all 24610
imp 24611 95
imp 24612 95
imp 523 24613
imp 24614 95
= 575 680
imp 24616 95
all 24617
imp 24618 95
imp 24619 95
imp 679 24620
imp 24621 95
imp 24622 110
imp 24615 24623
all 24624
all 24625
all 24626
spec 693 8 2537
spec 24627 0 24628
spec 691 1 24629
spec 24608 20 24630
spec 24579 57 24631
mp 930 24632 2537
mp 238 24633 2537
intro 24634
mp 930 2537 2537
intro 24636
intro 24637
mp 932 2537 24638
intro 24639
dne 24640
mp 930 24635 24641
intro 24642
mp 918 2537 2537
intro 24644
intro 24645
mp 932 2537 24646
intro 24647
dne 24648
mp 918 24643 24649
intro 24650
mp 933 2537 2537
intro 24652
intro 24653
mp 935 2537 24654
intro 24655
dne 24656
mp 933 24651 24657
intro 24658
mp 935 2537 24527
intro 24660
dne 24661
mp 238 24659 24662
intro 24663
mp 936 24664 2537
mp 24553 2537 24665
intro 24666
gen 24667
mp 938 2537 24668
intro 24669
dne 24670
mp 24552 2537 24671
intro 24672
gen 24673
mp 941 2537 24674
intro 24675
dne 24676
intro 24677
gen 24678
gen 24679
mp 946 24551 24680
intro 24681
imp 970 95
all 24683
imp 24684 95
imp 897 24685
all 24686
imp 942 95
all 24688
imp 24689 95
ind 897
spec 24688 57 2537
spec 293 0 2537
mp 293 24692 24693
intro 24694
mp 24690 24691 24695
imp 12911 95
all 24697
imp 24698 95
spec 24697 10632 2537
= 9959 12886
imp 24701 95
all 24702
imp 24703 95
+ 12891 9957
= 20 24705
imp 24706 95
all 24707
imp 24708 95
imp 24709 95
imp 24704 24710
imp 24711 95
imp 24712 95
imp 12883 24713
imp 24714 95
imp 24715 95
imp 238 24716
imp 24717 95
imp 24718 95
all 24719
imp 24720 95
imp 24721 95
all 24722
imp 24723 95
imp 1020 24724
* 118 582
s 24726
+ 24727 0
= 24728 865
imp 24729 95
all 24730
imp 24731 95
+ 870 24726
= 20 24733
imp 24734 95
all 24735
imp 24736 95
imp 24737 95
imp 24732 24738
imp 24739 95
imp 24740 95
imp 12934 24741
imp 24742 95
imp 24743 95
imp 238 24744
imp 24745 95
imp 24746 95
all 24747
imp 24748 95
imp 24749 95
all 24750
imp 24751 95
imp 1062 24752
all 24753
spec 893 20 2537
spec 24754 8 24755
spec 24725 0 24756
mp 851 24757 2537
mp 890 24700 24758
intro 24759
mp 24699 2537 24760
intro 24761
gen 24762
mp 896 2537 24763
intro 24764
dne 24765
intro 24766
gen 24767
mp 24687 24696 24768
gen 24769
mp 899 24682 24770
intro 24771
* 133 575
s 24773
+ 24774 0
= 24775 12886
imp 24776 95
all 24777
imp 24778 95
+ 12891 24773
= 20 24780
imp 24781 95
all 24782
imp 24783 95
imp 24784 95
imp 24779 24785
imp 24786 95
imp 24787 95
imp 12883 24788
imp 24789 95
imp 24790 95
imp 238 24791
imp 24792 95
imp 24793 95
all 24794
imp 24795 95
imp 24796 95
all 24797
imp 24798 95
* 258 582
s 24800
+ 24801 0
= 24802 13597
imp 24803 95
all 24804
imp 24805 95
+ 13602 24800
= 20 24807
imp 24808 95
all 24809
imp 24810 95
imp 24811 95
imp 24806 24812
imp 24813 95
imp 24814 95
imp 13594 24815
imp 24816 95
imp 24817 95
imp 238 24818
imp 24819 95
imp 24820 95
all 24821
imp 24822 95
imp 24823 95
all 24824
imp 24825 95
= 10 444
imp 24827 95
all 24828
imp 24829 95
* 0 444
+ 24831 8
= 575 24832
imp 24833 95
all 24834
imp 24835 95
imp 24836 95
imp 24830 24837
imp 24838 95
imp 24839 257
imp 13591 24840
all 24841
all 24842
imp 24843 95
imp 24814 24844
imp 24845 95
imp 24846 95
all 24847
imp 24848 95
imp 24849 95
all 24850
imp 591 257
imp 13715 24852
all 24853
all 24854
imp 24855 95
imp 13734 24856
imp 24857 95
imp 24858 95
all 24859
imp 24860 95
imp 24861 95
all 24862
imp 24863 95
= 786 755
imp 24865 95
all 24866
imp 24867 95
imp 24868 95
imp 752 24869
imp 24870 95
imp 24871 257
imp 746 24872
all 24873
all 24874
imp 24875 95
imp 742 24876
imp 24877 95
imp 24878 95
all 24879
imp 24880 95
imp 24881 95
all 24882
imp 24883 95
all 24884
all 24885
spec 778 8 2537
spec 24886 0 24887
spec 776 362 24888
spec 24864 14793 24889
* 575 753
s 24891
+ 24892 0
= 24893 13721
imp 24894 95
all 24895
imp 24896 95
+ 13726 24891
= 20 24898
imp 24899 95
all 24900
imp 24901 95
imp 24902 95
imp 24897 24903
imp 24904 95
imp 24905 95
imp 13718 24906
imp 24907 95
imp 24908 95
imp 238 24909
imp 24910 95
imp 24911 95
all 24912
imp 24913 95
imp 24914 95
all 24915
imp 24916 95
imp 22269 12650
all 24918
all 24919
* 582 786
s 24921
+ 24922 0
= 24923 22292
imp 24924 95
all 24925
imp 24926 95
+ 22297 24921
= 20 24928
imp 24929 95
all 24930
imp 24931 95
imp 24932 95
imp 24927 24933
imp 24934 95
imp 24935 95
imp 24920 24936
imp 24937 95
imp 24938 95
imp 238 24939
imp 24940 95
imp 24941 95
all 24942
imp 24943 95
imp 24944 95
all 24945
imp 24946 95
= 118 231
imp 24948 95
all 24949
imp 24950 95
imp 24951 95
imp 229 24952
imp 24953 95
= 258 12565
imp 24955 95
all 24956
imp 24957 95
imp 24958 95
imp 12564 24959
imp 24960 95
imp 24125 24961
imp 13715 24962
all 24963
all 24964
= 118 24898
imp 24966 95
all 24967
imp 24968 95
imp 24969 95
imp 24897 24970
imp 24971 95
imp 24972 95
imp 24965 24973
imp 24974 95
imp 24975 95
imp 24954 24976
imp 24977 95
imp 24978 95
all 24979
imp 24980 95
spec 24945 8 2537
spec 24979 0 2537
= 223 24580
imp 24984 95
all 24985
imp 24986 95
+ 24585 57
= 133 24988
imp 24989 95
all 24990
imp 24991 95
imp 24992 95
imp 24987 24993
imp 24994 95
= 295 852
imp 24996 95
all 24997
imp 24998 95
= 295 1458
imp 25000 95
all 25001
imp 25002 95
s 10428
= 10 25004
imp 25005 95
all 25006
imp 25007 95
* 0 25004
+ 25009 8
= 258 25010
imp 25011 95
all 25012
imp 25013 95
imp 25014 95
imp 25008 25015
imp 25016 95
imp 25017 24577
imp 25003 25018
spec 24842 1 2537
spec 25019 57 25020
spec 299 258 2537
mp 24999 25021 25022
mp 24995 25023 2537
mp 238 2537 25024
= 8 582
imp 25026 95
* 262 258
s 25028
= 1035 25029
imp 25030 95
all 25031
imp 25032 95
* 0 25029
+ 25034 1033
= 575 25035
imp 25036 95
all 25037
imp 25038 95
imp 25039 95
imp 25033 25040
imp 25041 95
+ 262 0
= 25043 1381
imp 25044 95
all 25045
imp 25046 95
+ 24245 0
= 25048 1416
imp 25049 95
all 25050
imp 25051 95
* 24245 575
s 25053
= 10 25054
imp 25055 95
all 25056
imp 25057 95
* 0 25054
+ 25059 8
= 582 25060
imp 25061 95
all 25062
imp 25063 95
imp 25064 95
imp 25058 25065
imp 25066 95
* 24245 133
s 25068
= 10 25069
imp 25070 95
all 25071
imp 25072 95
* 0 25069
+ 25074 8
= 258 25075
imp 25076 95
all 25077
imp 25078 95
imp 25079 95
imp 25073 25080
imp 25081 95
imp 25067 25082
imp 25052 25083
imp 762 24839
imp 22269 25085
all 25086
spec 25087 9 2537
spec 25084 11096 25088
= 25048 9
imp 25090 95
all 25091
imp 25092 95
imp 12227 25093
spec 181 9 2537
spec 25094 582 25095
mp 2018 25096 2537
mp 25047 25089 25097
* 362 575
s 25099
= 10 25100
imp 25101 95
all 25102
imp 25103 95
* 0 25100
+ 25105 8
= 582 25106
imp 25107 95
all 25108
imp 25109 95
imp 25110 95
imp 25104 25111
imp 25112 95
= 12560 25054
imp 25114 95
all 25115
imp 25116 95
+ 25059 12558
= 582 25118
imp 25119 95
all 25120
imp 25121 95
imp 25122 95
imp 25117 25123
imp 25124 95
imp 25113 25125
imp 11874 25126
* 262 582
s 25128
= 12637 25129
imp 25130 95
all 25131
imp 25132 95
* 0 25129
+ 25134 12635
= 753 25135
imp 25136 95
all 25137
imp 25138 95
imp 25139 95
imp 25133 25140
imp 25141 95
imp 762 25142
imp 1360 25143
all 25144
spec 25145 8 2537
spec 25127 0 25146
mp 2018 25147 2537
all 25087
= 175 1328
imp 25150 95
all 25151
imp 25152 95
imp 25153 796
all 25154
all 25155
= 728 1416
imp 25157 95
all 25158
imp 25159 95
imp 687 25113
imp 25160 25161
imp 25156 25162
= 175 3207
imp 25164 95
all 25165
imp 25166 95
* 174 786
s 25168
= 10 25169
imp 25170 95
all 25171
imp 25172 95
* 0 25169
+ 25174 8
= 1356 25175
imp 25176 95
all 25177
imp 25178 95
imp 25179 95
imp 25173 25180
imp 25181 95
imp 25182 762
imp 25167 25183
all 25184
all 25185
imp 24839 762
imp 22269 25187
imp 25186 25188
all 25189
* 174 1356
s 25191
= 10 25192
imp 25193 95
all 25194
imp 25195 95
* 0 25192
+ 25197 8
= 1301 25198
imp 25199 95
all 25200
imp 25201 95
imp 25202 95
imp 25196 25203
imp 25204 95
imp 25205 795
imp 574 25206
all 25207
all 25208
imp 591 795
imp 803 25210
imp 25209 25211
all 25212
all 25213
* 174 1301
s 25215
= 10 25216
imp 25217 95
all 25218
imp 25219 95
* 0 25216
+ 25221 8
= 1492 25222
imp 25223 95
all 25224
imp 25225 95
imp 25226 95
imp 25220 25227
imp 25228 95
= 1356 584
imp 25230 95
all 25231
imp 25232 95
imp 25233 95
imp 581 25234
imp 25235 95
imp 25229 25236
imp 574 25237
all 25238
all 25239
= 753 706
imp 25241 95
all 25242
imp 25243 95
imp 25244 95
imp 704 25245
imp 25246 95
imp 25247 25182
imp 803 25248
imp 25240 25249
all 25250
all 25251
all 25252
* 174 1492
s 25254
= 10 25255
imp 25256 95
all 25257
imp 25258 95
* 0 25255
+ 25260 8
= 1269 25261
imp 25262 95
all 25263
imp 25264 95
imp 25265 95
imp 25259 25266
imp 25267 95
imp 25268 591
imp 574 25269
all 25270
all 25271
imp 810 25205
imp 803 25273
imp 25272 25274
all 25275
all 25276
all 25277
all 25278
= 1272 788
imp 25280 95
all 25281
imp 25282 95
imp 25283 95
imp 785 25284
imp 25285 95
imp 25286 591
imp 574 25287
all 25288
all 25289
= 1492 584
imp 25291 95
all 25292
imp 25293 95
imp 25294 95
imp 581 25295
imp 25296 95
imp 810 25297
imp 803 25298
imp 25290 25299
all 25300
all 25301
all 25302
all 25303
all 25304
spec 819 258 2537
spec 25305 133 25306
spec 25279 118 25307
spec 25253 20 25308
spec 25214 1458 25309
spec 25190 8 25310
spec 25163 0 25311
mp 25149 25312 2537
mp 13591 25313 2537
mp 257 25314 2537
mp 24839 25148 25315
mp 25042 25098 25316
intro 25317
= 28 753
imp 25319 95
all 25320
imp 25321 95
imp 2161 12227
imp 127 25323
spec 216 8 2537
spec 25324 582 25325
= 728 9
imp 25327 95
all 25328
imp 25329 95
imp 25330 127
spec 331 8 2537
spec 25331 582 25332
mp 13591 25333 2537
mp 25322 25326 25334
mp 25027 25335 2537
mp 2018 25318 25336
mp 1047 2537 25337
intro 25338
* 20 1356
s 25340
+ 25341 0
s 9
* 25343 133
s 25344
= 25342 25345
imp 25346 95
all 25347
imp 25348 95
* 0 25345
+ 25350 25340
= 258 25351
imp 25352 95
all 25353
imp 25354 95
imp 25355 95
imp 25349 25356
imp 25357 95
subst 2121 8 582 2537 12348
s 1416
* 25360 133
s 25361
= 12560 25362
imp 25363 95
all 25364
imp 25365 95
* 0 25362
+ 25367 12558
= 258 25368
imp 25369 95
all 25370
imp 25371 95
imp 25372 95
imp 25366 25373
imp 25374 95
* 1381 118
s 25376
= 10 25377
imp 25378 95
all 25379
imp 25380 95
* 0 25377
+ 25382 8
= 133 25383
imp 25384 95
all 25385
imp 25386 95
imp 25387 95
imp 25381 25388
imp 25389 95
= 2777 25377
imp 25391 95
all 25392
imp 25393 95
+ 25382 582
= 133 25395
imp 25396 95
all 25397
imp 25398 95
imp 25399 95
imp 25394 25400
imp 25401 95
* 1416 133
s 25403
= 2821 25404
imp 25405 95
all 25406
imp 25407 95
* 0 25404
+ 25409 753
= 258 25410
imp 25411 95
all 25412
imp 25413 95
imp 25414 95
imp 25408 25415
imp 25416 95
= 10 25404
imp 25418 95
all 25419
imp 25420 95
+ 25409 8
= 258 25422
imp 25423 95
all 25424
imp 25425 95
imp 25426 95
imp 25421 25427
imp 25428 95
imp 25429 4465
imp 25417 25430
* 2287 258
s 25432
= 175 25433
imp 25434 95
all 25435
imp 25436 95
* 0 25433
+ 25438 20
= 575 25439
imp 25440 95
all 25441
imp 25442 95
imp 25443 95
imp 25437 25444
imp 25445 95
= 10 25433
imp 25447 95
all 25448
imp 25449 95
+ 25438 8
= 575 25451
imp 25452 95
all 25453
imp 25454 95
imp 25455 95
imp 25450 25456
imp 25457 95
imp 25458 110
imp 25446 25459
all 25460
= 175 25100
imp 25462 95
all 25463
imp 25464 95
+ 25105 20
= 582 25466
imp 25467 95
all 25468
imp 25469 95
imp 25470 95
imp 25465 25471
imp 25472 95
imp 25113 110
imp 25473 25474
all 25475
all 25476
= 753 525
imp 25478 95
all 25479
imp 25480 95
imp 25481 95
imp 523 25482
imp 25483 95
= 753 680
imp 25485 95
all 25486
imp 25487 95
imp 25488 95
imp 679 25489
imp 25490 95
imp 25491 110
imp 25484 25492
all 25493
all 25494
all 25495
spec 693 118 2537
spec 25496 20 25497
spec 25477 582 25498
spec 25461 575 25499
spec 25431 0 25500
* 1381 258
s 25502
= 2777 25503
imp 25504 95
all 25505
imp 25506 95
* 0 25503
+ 25508 582
= 575 25509
imp 25510 95
all 25511
imp 25512 95
imp 25513 95
imp 25507 25514
imp 25515 95
= 2821 1381
imp 25517 95
all 25518
imp 25519 95
= 3012 1416
imp 25521 95
all 25522
imp 25523 95
* 1416 575
s 25525
= 10 25526
imp 25527 95
all 25528
imp 25529 95
* 0 25526
+ 25531 8
= 582 25532
imp 25533 95
all 25534
imp 25535 95
imp 25536 95
imp 25530 25537
imp 25538 95
imp 25539 25429
imp 25524 25540
spec 25087 582 2537
spec 25541 575 25542
spec 98 1458 2537
mp 25520 25543 25544
mp 25516 25545 2537
mp 25402 25501 25546
= 175 488
imp 25548 95
all 25549
imp 25550 95
* 0 488
+ 25552 20
= 258 25553
imp 25554 95
all 25555
imp 25556 95
imp 25557 95
imp 25551 25558
imp 25559 95
subst 25560 8 582 2537 2537
mp 25390 25547 25561
subst 25375 575 0 25562 2537
subst 25358 582 8 25359 25563
mp 1047 2537 25564
intro 25565
mp 25027 25339 25566
intro 25567
dne 25568
intro 25569
intro 25570
gen 25571
gen 25572
mp 13594 2537 25573
mp 24814 25574 2537
intro 25575
mp 24817 25025 25576
intro 25577
mp 24820 24983 25578
intro 25579
mp 24981 24982 25580
intro 25581
intro 25582
mp 24843 2537 2537
intro 25584
intro 25585
mp 24845 2537 25586
intro 25587
dne 25588
mp 24843 25583 25589
intro 25590
mp 24814 2537 2537
intro 25592
intro 25593
mp 24845 2537 25594
intro 25595
dne 25596
mp 24814 25591 25597
intro 25598
mp 24846 25599 2537
mp 24947 2537 25600
intro 25601
gen 25602
mp 24848 2537 25603
intro 25604
dne 25605
mp 24917 2537 25606
intro 25607
gen 25608
mp 24851 24890 25609
intro 25610
dne 25611
intro 25612
mp 742 2537 2537
intro 25614
intro 25615
mp 841 2537 25616
intro 25617
dne 25618
mp 742 25613 25619
intro 25620
mp 839 2537 2537
intro 25622
intro 25623
mp 841 2537 25624
intro 25625
dne 25626
mp 839 25621 25627
intro 25628
mp 842 2537 2537
intro 25630
intro 25631
mp 844 2537 25632
intro 25633
dne 25634
mp 842 25629 25635
intro 25636
mp 844 2537 24527
intro 25638
dne 25639
mp 238 25637 25640
intro 25641
mp 845 25642 2537
mp 24826 2537 25643
intro 25644
gen 25645
mp 847 2537 25646
intro 25647
dne 25648
mp 24799 2537 25649
intro 25650
gen 25651
mp 850 2537 25652
intro 25653
dne 25654
intro 25655
gen 25656
gen 25657
gen 25658
mp 894 24772 25659
intro 25660
* 362 582
s 25662
= 10 25663
imp 25664 95
all 25665
imp 25666 95
* 0 25663
+ 25668 8
= 753 25669
imp 25670 95
all 25671
imp 25672 95
imp 25673 95
imp 25667 25674
imp 25675 95
imp 25676 95
all 25677
imp 795 95
all 25679
imp 25680 95
= 1356 250
imp 25682 95
all 25683
imp 25684 95
imp 25685 95
imp 248 25686
imp 25687 95
imp 25688 95
all 25689
imp 25690 95
all 25691
spec 399 575 2537
spec 25692 258 25693
spec 25681 8 25694
= 175 25663
imp 25696 95
all 25697
imp 25698 95
+ 25668 20
= 753 25700
imp 25701 95
all 25702
imp 25703 95
imp 25704 95
imp 25699 25705
imp 25706 95
* 624 753
s 25708
= 10 25709
imp 25710 95
all 25711
imp 25712 95
* 0 25709
+ 25714 8
= 786 25715
imp 25716 95
all 25717
imp 25718 95
imp 25719 95
imp 25713 25720
imp 25721 95
* 624 575
s 25723
= 175 25724
imp 25725 95
all 25726
imp 25727 95
* 0 25724
+ 25729 20
= 582 25730
imp 25731 95
all 25732
imp 25733 95
imp 25734 95
imp 25728 25735
imp 25736 95
= 10 25724
imp 25738 95
all 25739
imp 25740 95
+ 25729 8
= 582 25742
imp 25743 95
all 25744
imp 25745 95
imp 25746 95
imp 25741 25747
imp 25748 95
imp 25749 110
imp 25737 25750
* 626 582
s 25752
= 175 25753
imp 25754 95
all 25755
imp 25756 95
* 0 25753
+ 25758 20
= 753 25759
imp 25760 95
all 25761
imp 25762 95
imp 25763 95
imp 25757 25764
imp 25765 95
= 10 25753
imp 25767 95
all 25768
imp 25769 95
+ 25758 8
= 753 25771
imp 25772 95
all 25773
imp 25774 95
imp 25775 95
imp 25770 25776
imp 25777 95
imp 25778 110
imp 25766 25779
all 25780
* 362 753
s 25782
= 175 25783
imp 25784 95
all 25785
imp 25786 95
* 0 25783
+ 25788 20
= 786 25789
imp 25790 95
all 25791
imp 25792 95
imp 25793 95
imp 25787 25794
imp 25795 95
= 10 25783
imp 25797 95
all 25798
imp 25799 95
+ 25788 8
= 786 25801
imp 25802 95
all 25803
imp 25804 95
imp 25805 95
imp 25800 25806
imp 25807 95
imp 25808 110
imp 25796 25809
all 25810
all 25811
= 1356 525
imp 25813 95
all 25814
imp 25815 95
imp 25816 95
imp 523 25817
imp 25818 95
= 1356 680
imp 25820 95
all 25821
imp 25822 95
imp 25823 95
imp 679 25824
imp 25825 95
imp 25826 110
imp 25819 25827
all 25828
all 25829
all 25830
spec 693 258 2537
spec 25831 133 25832
spec 25812 20 25833
spec 25781 0 25834
spec 25751 8 25835
= 625 258
imp 25837 95
all 25838
imp 25839 95
imp 25722 25749
imp 25840 25841
imp 746 25183
all 25843
spec 25844 20 2537
spec 25842 0 25845
mp 14842 25846 2537
mp 25676 25847 2537
mp 24244 25836 25848
mp 24415 25849 2537
subst 25722 0 8 25850 2537
mp 25707 2537 25851
intro 25852
gen 25853
mp 25678 25695 25854
intro 25855
dne 25856
intro 25857
intro 25858
intro 25859
gen 25860
gen 25861
gen 25862
gen 25863
gen 25864
gen 25865
gen 25866
mp 820 25661 25867
intro 25868
imp 427 347
imp 308 25870
all 25871
+ 258 20
+ 25873 0
= 25874 8
imp 25875 95
all 25876
imp 25877 95
imp 25878 95
imp 25872 25879
imp 25880 95
imp 25881 95
imp 308 25882
imp 25883 95
imp 25884 95
all 25885
+ 575 118
+ 25887 0
= 25888 8
imp 25889 95
all 25890
imp 25891 95
imp 25892 95
imp 350 25893
imp 25894 95
imp 25895 95
imp 308 25896
imp 25897 95
imp 25898 95
all 25899
imp 25900 95
spec 360 119 2537
spec 25901 8 25902
imp 795 257
imp 974 25904
all 25905
all 25906
imp 25907 95
imp 1168 25908
imp 25909 95
imp 25910 95
all 25911
imp 25912 95
imp 25913 95
all 25914
imp 25915 95
imp 762 713
imp 746 25917
all 25918
all 25919
imp 25920 95
all 25921
= 11 258
imp 25923 95
all 25924
imp 25925 95
imp 25926 347
imp 308 25927
all 25928
imp 795 713
imp 974 25930
all 25931
all 25932
imp 25933 95
all 25934
imp 25935 95
imp 12062 25936
imp 25929 25937
imp 308 25938
= 12696 8
imp 25940 95
all 25941
imp 25942 95
imp 25182 713
imp 574 25944
all 25945
all 25946
imp 25947 95
all 25948
imp 25949 95
imp 25943 25950
imp 350 25951
imp 308 25952
all 25953
= 1301 584
imp 25955 95
all 25956
imp 25957 95
imp 25958 95
imp 581 25959
imp 25960 95
imp 25961 713
imp 574 25962
all 25963
all 25964
imp 25965 95
all 25966
imp 25967 95
imp 21915 25968
imp 350 25969
imp 308 25970
all 25971
all 25972
spec 726 133 2537
spec 25973 118 25974
spec 25954 20 25975
spec 25939 0 25976
mp 308 25977 2537
mp 25872 25978 2537
= 3260 25873
imp 25980 95
all 25981
imp 25982 95
= 10677 25887
imp 25984 95
all 25985
imp 25986 95
imp 25892 12062
imp 25987 25988
= 12696 20
imp 25990 95
all 25991
imp 25992 95
imp 114 25943
imp 25993 25994
all 25995
spec 131 133 2537
spec 25996 19498 25997
spec 25989 0 25998
= 19498 19498
spec 25981 8 2537
refl 19498
law 26002
mp 26000 26001 26003
intro 26004
mp 25983 25999 26005
mp 25878 26006 2537
mp 9869 25979 26007
= 1380 2023
imp 26009 95
all 26010
imp 26011 95
+ 2028 258
= 20 26013
imp 26014 95
all 26015
imp 26016 95
imp 26017 95
imp 26012 26018
imp 26019 95
imp 25182 257
imp 2018 26021
all 26022
all 26023
imp 26024 95
imp 26020 26025
imp 26026 95
imp 26027 95
all 26028
imp 26029 95
imp 26030 95
all 26031
imp 26032 95
s 14960
= 625 26034
imp 26035 95
all 26036
imp 26037 95
* 0 26034
+ 26039 133
= 8 26040
imp 26041 95
all 26042
imp 26043 95
imp 26044 95
imp 26038 26045
imp 26046 95
= 133 24832
imp 26048 95
all 26049
imp 26050 95
imp 26051 95
imp 24830 26052
imp 26053 95
= 118 24832
imp 26055 95
all 26056
imp 26057 95
imp 26058 95
imp 24830 26059
imp 26060 95
imp 26054 26061
imp 974 26062
all 26063
all 26064
imp 26065 95
imp 26047 26066
imp 26067 95
imp 26068 95
all 26069
imp 25926 479
imp 308 26071
all 26072
imp 12066 560
imp 308 26074
all 26075
* 852 133
s 26077
= 175 26078
imp 26079 95
all 26080
imp 26081 95
* 0 26078
+ 26083 20
= 8 26084
imp 26085 95
all 26086
imp 26087 95
imp 26088 95
imp 26082 26089
imp 26090 95
= 258 584
imp 26092 95
all 26093
imp 26094 95
imp 26095 95
imp 581 26096
imp 26097 95
imp 26098 598
imp 2018 26099
all 26100
all 26101
imp 26102 95
imp 26091 26103
imp 26104 95
imp 26105 95
all 26106
imp 26107 95
imp 343 26108
imp 26076 26109
imp 556 26110
imp 343 431
imp 308 26112
all 26113
= 8 24408
imp 26115 95
all 26116
imp 26117 95
imp 26118 95
imp 24407 26119
imp 26120 95
= 575 755
imp 26122 95
all 26123
imp 26124 95
imp 26125 95
imp 752 26126
imp 26127 95
= 118 755
imp 26129 95
all 26130
imp 26131 95
imp 26132 95
imp 752 26133
imp 26134 95
imp 26128 26135
imp 574 26136
all 26137
all 26138
imp 26139 95
imp 26121 26140
imp 26141 95
imp 26142 95
all 26143
imp 26144 95
imp 427 26145
imp 26114 26146
imp 423 26147
all 26148
spec 614 0 2537
spec 613 8 26150
spec 26149 118 26151
spec 26111 20 26152
mp 304 26153 2537
mp 26073 26154 2537
= 25888 20
imp 26156 95
all 26157
imp 26158 95
= 119 25887
imp 26160 95
all 26161
imp 26162 95
= 134 11263
imp 26164 95
all 26165
imp 26166 95
+ 11263 0
= 26168 8
imp 26169 95
all 26170
imp 26171 95
imp 26172 698
imp 26167 26173
spec 13920 25873 13921
spec 26174 8 26175
+ 20 258
= 26177 25873
spec 26161 258 2537
spec 19702 258 19703
mp 26178 26179 26180
intro 26181
mp 26163 26176 26182
mp 26159 26183 2537
mp 123 26155 26184
imp 25205 257
imp 1454 26186
all 26187
all 26188
imp 26189 95
imp 2267 26190
imp 26191 95
imp 26192 95
all 26193
imp 26194 95
imp 26195 95
all 26196
imp 26197 95
spec 26196 0 2537
imp 795 26061
imp 974 26200
all 26201
all 26202
imp 26203 95
imp 26047 26204
imp 26205 95
spec 26028 20 2537
mp 26047 2537 2537
= 258 25106
imp 26209 95
all 26210
imp 26211 95
imp 26212 95
imp 25104 26213
imp 26214 95
= 133 25106
imp 26216 95
all 26217
imp 26218 95
imp 26219 95
imp 25104 26220
imp 26221 95
imp 26215 26222
imp 11847 26223
= 258 755
imp 26225 95
all 26226
imp 26227 95
imp 26228 95
imp 752 26229
imp 26230 95
imp 26128 26231
imp 1454 26232
all 26233
spec 26234 8 2537
spec 26224 0 26235
mp 974 26236 2537
* 362 786
s 26238
= 10 26239
imp 26240 95
all 26241
imp 26242 95
* 0 26239
+ 26244 8
= 1356 26245
imp 26246 95
all 26247
imp 26248 95
imp 26249 95
imp 26243 26250
imp 26251 95
imp 26252 26215
imp 11847 26253
imp 25205 26128
imp 1454 26255
all 26256
spec 26257 8 2537
spec 26254 0 26258
mp 974 26259 2537
mp 795 26260 2537
mp 26054 26237 26261
intro 26262
intro 26263
gen 26264
gen 26265
mp 26203 26208 26266
intro 26267
mp 26206 26207 26268
intro 26269
mp 26030 26199 26270
intro 26271
intro 26272
mp 26065 2537 2537
intro 26274
intro 26275
mp 26067 2537 26276
intro 26277
dne 26278
mp 26065 26273 26279
intro 26280
intro 26208
intro 26282
mp 26067 2537 26283
intro 26284
dne 26285
mp 26047 26281 26286
intro 26287
mp 26068 26288 2537
mp 26198 2537 26289
intro 26290
gen 26291
mp 26070 26185 26292
intro 26293
dne 26294
mp 26033 2537 26295
intro 26296
gen 26297
mp 25922 26008 26298
intro 26299
dne 26300
intro 26301
mp 25878 2537 2537
intro 26303
intro 26304
mp 25880 2537 26305
intro 26306
dne 26307
mp 25878 26302 26308
intro 26309
mp 25872 2537 2537
intro 26311
intro 26312
mp 25880 2537 26313
intro 26314
dne 26315
mp 25872 26310 26316
intro 26317
mp 25881 2537 2537
intro 26319
intro 26320
mp 25883 2537 26321
intro 26322
dne 26323
mp 25881 26318 26324
intro 26325
mp 308 2537 2537
intro 26327
intro 26328
mp 25883 2537 26329
intro 26330
dne 26331
mp 308 26326 26332
intro 26333
mp 25884 26334 2537
mp 25916 2537 26335
intro 26336
gen 26337
mp 25886 25903 26338
intro 26339
dne 26340
gen 26341
gen 26342
gen 26343
gen 26344
mp 779 25869 26345
intro 26346
imp 762 26061
imp 11767 26348
all 26349
all 26350
imp 26351 95
all 26352
imp 26353 95
imp 343 26354
all 26355
= 28 20
imp 26357 95
all 26358
imp 26359 95
spec 26355 8 2537
spec 98 8 2537
mp 26360 26361 26362
intro 26363
= 175 624
imp 26365 95
all 26366
imp 26367 95
imp 26368 26348
all 26369
all 26370
imp 26371 95
all 26372
imp 26373 95
imp 486 26374
imp 26355 26375
all 26376
= 5 20
imp 26378 95
all 26379
imp 26380 95
imp 242 714
all 26382
all 26383
imp 26384 95
all 26385
imp 26386 95
imp 26381 26387
ind 26355
= 1 250
imp 26390 95
all 26391
imp 26392 95
imp 26393 95
imp 248 26394
imp 26395 95
imp 24839 26396
imp 242 26397
all 26398
all 26399
spec 26385 1 2537
= 175 20
imp 26402 95
all 26403
imp 26404 95
spec 187 8 2537
= 728 1
imp 26407 95
all 26408
imp 26409 95
imp 103 12227
imp 26410 26411
spec 24295 1 24296
spec 26412 8 26413
mp 242 26414 2537
spec 103 8 2537
mp 26381 26415 26416
mp 26405 26406 26417
intro 26418
dne 26419
intro 26420
intro 26421
gen 26422
gen 26423
mp 26400 26401 26424
intro 26425
intro 26426
mp 26388 26389 26427
mp 343 2537 2537
= 175 626
imp 26430 95
all 26431
imp 26432 95
imp 795 598
imp 26433 26434
all 26435
all 26436
imp 26437 95
all 26438
imp 26439 95
imp 25113 95
all 26441
imp 762 95
all 26443
imp 26444 95
= 786 250
imp 26446 95
all 26447
imp 26448 95
imp 26449 95
imp 248 26450
imp 26451 95
imp 26452 95
all 26453
imp 26454 95
all 26455
spec 399 258 2537
spec 26456 133 26457
spec 26445 8 26458
imp 25182 26135
imp 856 26460
all 26461
all 26462
imp 26463 95
all 26464
imp 26465 95
* 624 258
s 26467
= 175 26468
imp 26469 95
all 26470
imp 26471 95
* 0 26468
+ 26473 20
= 8 26474
imp 26475 95
all 26476
imp 26477 95
imp 26478 95
imp 26472 26479
imp 26480 95
imp 26231 26135
imp 746 26482
all 26483
all 26484
imp 26485 95
imp 26481 26486
imp 26487 95
imp 26488 95
all 26489
= 65 575
imp 26491 95
all 26492
imp 26493 95
imp 25926 26494
imp 308 26495
all 26496
* 626 575
s 26498
= 175 26499
imp 26500 95
all 26501
imp 26502 95
* 0 26499
+ 26504 20
= 8 26505
imp 26506 95
all 26507
imp 26508 95
imp 26509 95
imp 26503 26510
imp 26511 95
= 575 788
imp 26513 95
all 26514
imp 26515 95
imp 26516 95
imp 785 26517
imp 26518 95
= 118 788
imp 26520 95
all 26521
imp 26522 95
imp 26523 95
imp 785 26524
imp 26525 95
imp 26519 26526
imp 974 26527
all 26528
all 26529
imp 26530 95
imp 26512 26531
imp 26532 95
imp 26533 95
all 26534
imp 26535 95
imp 25926 26536
imp 26497 26537
imp 2076 26538
= 295 575
imp 26540 95
all 26541
imp 26542 95
= 65 582
imp 26544 95
all 26545
imp 26546 95
imp 343 26547
imp 308 26548
all 26549
= 8 25700
imp 26551 95
all 26552
imp 26553 95
imp 26554 95
imp 25699 26555
imp 26556 95
= 582 25175
imp 26558 95
all 26559
imp 26560 95
imp 26561 95
imp 25173 26562
imp 26563 95
= 118 25175
imp 26565 95
all 26566
imp 26567 95
imp 26568 95
imp 25173 26569
imp 26570 95
imp 26564 26571
imp 574 26572
all 26573
all 26574
imp 26575 95
imp 26557 26576
imp 26577 95
imp 26578 95
all 26579
imp 26580 95
imp 12066 26581
imp 26550 26582
imp 26543 26583
all 26584
= 753 584
imp 26586 95
all 26587
imp 26588 95
imp 26589 95
imp 581 26590
imp 26591 95
imp 26592 598
imp 574 26593
all 26594
all 26595
imp 26596 95
imp 570 26597
imp 26598 95
imp 26599 95
all 26600
imp 26601 95
imp 343 26602
imp 563 26603
imp 556 26604
all 26605
all 26606
spec 614 8 2537
spec 26607 118 26608
spec 26585 20 26609
spec 26539 0 26610
mp 423 26611 2537
= 11 582
imp 26613 95
all 26614
imp 26615 95
imp 26616 26494
imp 308 26617
spec 26618 0 2537
mp 308 26619 2537
= 134 575
imp 26621 95
all 26622
imp 26623 95
= 28 258
imp 26625 95
all 26626
imp 26627 95
imp 9869 114
imp 26628 26629
spec 131 0 2537
spec 130 118 26631
spec 26630 258 26632
mp 427 26633 2537
mp 26624 26634 2537
mp 12066 26620 26635
intro 26636
intro 26637
gen 26638
mp 434 26612 26639
= 12696 133
imp 26641 95
all 26642
imp 26643 95
imp 21915 114
imp 25322 26645
spec 130 575 26631
spec 26646 118 26647
* 624 582
s 26649
= 10 26650
imp 26651 95
all 26652
imp 26653 95
* 0 26650
+ 26655 8
= 753 26656
imp 26657 95
all 26658
imp 26659 95
imp 26660 95
imp 26654 26661
imp 26662 95
= 11 753
imp 26664 95
all 26665
imp 26666 95
imp 26663 26667
= 11 786
imp 26669 95
all 26670
imp 26671 95
imp 795 26672
all 26673
= 11 1356
imp 26675 95
all 26676
imp 26677 95
imp 25688 26678
all 26679
all 26680
spec 619 575 2537
spec 26681 258 26682
spec 26674 20 26683
spec 26668 0 26684
mp 25113 26685 2537
mp 26616 26648 26686
mp 26644 26687 2537
mp 427 26640 26688
imp 25205 26526
imp 12880 26690
all 26691
all 26692
imp 26693 95
all 26694
imp 26695 95
spec 26694 0 2537
= 8 258
imp 26698 95
= 728 582
imp 26700 95
all 26701
imp 26702 95
= 575 25801
imp 26704 95
all 26705
imp 26706 95
imp 26707 95
imp 25800 26708
imp 26709 95
= 133 25801
imp 26711 95
all 26712
imp 26713 95
imp 26714 95
imp 25800 26715
imp 26716 95
imp 26710 26717
imp 26703 26718
= 258 25175
imp 26720 95
all 26721
imp 26722 95
imp 26723 95
imp 25173 26724
imp 26725 95
imp 26564 26726
imp 2018 26727
all 26728
spec 26729 8 2537
spec 26719 0 26730
mp 746 26731 2537
* 362 1356
s 26733
= 10 26734
imp 26735 95
all 26736
imp 26737 95
* 0 26734
+ 26739 8
= 1301 26740
imp 26741 95
all 26742
imp 26743 95
imp 26744 95
imp 26738 26745
imp 26746 95
imp 26747 26710
imp 26703 26748
imp 25229 26564
imp 2018 26750
all 26751
spec 26752 8 2537
spec 26749 0 26753
mp 746 26754 2537
mp 25182 26755 2537
mp 26231 26732 26756
intro 26757
= 28 575
imp 26759 95
all 26760
imp 26761 95
spec 25324 258 25325
spec 25331 258 25332
mp 856 26764 2537
mp 26762 26763 26765
mp 26699 26766 2537
mp 746 26758 26767
mp 26135 2537 26768
intro 26769
* 9 753
s 26771
= 175 26772
imp 26773 95
all 26774
imp 26775 95
* 0 26772
+ 26777 20
= 133 26778
imp 26779 95
all 26780
imp 26781 95
imp 26782 95
imp 26776 26783
imp 26784 95
subst 2121 8 258 2537 12348
* 852 786
s 26787
= 10 26788
imp 26789 95
all 26790
imp 26791 95
* 0 26788
+ 26793 8
= 1356 26794
imp 26795 95
all 26796
imp 26797 95
imp 26798 95
imp 26792 26799
imp 26800 95
* 1458 753
s 26802
= 10 26803
imp 26804 95
all 26805
imp 26806 95
* 0 26803
+ 26808 8
= 133 26809
imp 26810 95
all 26811
imp 26812 95
imp 26813 95
imp 26807 26814
imp 26815 95
= 625 26788
imp 26817 95
all 26818
imp 26819 95
+ 26793 133
= 1356 26821
imp 26822 95
all 26823
imp 26824 95
imp 26825 95
imp 26820 26826
imp 26827 95
* 1458 1356
s 26829
= 1380 26830
imp 26831 95
all 26832
imp 26833 95
* 0 26830
+ 26835 258
= 1301 26836
imp 26837 95
all 26838
imp 26839 95
imp 26840 95
imp 26834 26841
imp 26842 95
= 10 26830
imp 26844 95
all 26845
imp 26846 95
+ 26835 8
= 1301 26848
imp 26849 95
all 26850
imp 26851 95
imp 26852 95
imp 26847 26853
imp 26854 95
imp 26855 13793
imp 26843 26856
* 1381 1301
s 26858
= 175 26859
imp 26860 95
all 26861
imp 26862 95
* 0 26859
+ 26864 20
= 1492 26865
imp 26866 95
all 26867
imp 26868 95
imp 26869 95
imp 26863 26870
imp 26871 95
= 10 26859
imp 26873 95
all 26874
imp 26875 95
+ 26864 8
= 1492 26877
imp 26878 95
all 26879
imp 26880 95
imp 26881 95
imp 26876 26882
imp 26883 95
imp 26884 110
imp 26872 26885
all 26886
* 362 1492
s 26888
= 175 26889
imp 26890 95
all 26891
imp 26892 95
* 0 26889
+ 26894 20
= 1269 26895
imp 26896 95
all 26897
imp 26898 95
imp 26899 95
imp 26893 26900
imp 26901 95
= 10 26889
imp 26903 95
all 26904
imp 26905 95
+ 26894 8
= 1269 26907
imp 26908 95
all 26909
imp 26910 95
imp 26911 95
imp 26906 26912
imp 26913 95
imp 26914 110
imp 26902 26915
all 26916
all 26917
= 1272 525
imp 26919 95
all 26920
imp 26921 95
imp 26922 95
imp 523 26923
imp 26924 95
= 1272 680
imp 26926 95
all 26927
imp 26928 95
imp 26929 95
imp 679 26930
imp 26931 95
imp 26932 110
imp 26925 26933
all 26934
all 26935
all 26936
spec 693 786 2537
spec 26937 753 26938
spec 26918 258 26939
spec 26887 118 26940
spec 26857 0 26941
mp 26828 26942 2537
mp 26801 26943 2537
subst 26816 118 0 26944 2537
intro 26945
* 9 1356
s 26947
= 175 26948
imp 26949 95
all 26950
imp 26951 95
* 0 26948
+ 26953 20
= 1301 26954
imp 26955 95
all 26956
imp 26957 95
imp 26958 95
imp 26952 26959
imp 26960 95
refl 258
law 26962
subst 11634 258 8 26786 26963
subst 26961 8 258 26964 2537
mp 26801 26946 26965
subst 26785 258 8 26786 26966
mp 26135 2537 26967
intro 26968
mp 26699 26770 26969
intro 26970
dne 26971
intro 26972
intro 26973
gen 26974
gen 26975
mp 26463 26697 26976
intro 26977
intro 26978
mp 26485 2537 2537
intro 26980
intro 26981
mp 26487 2537 26982
intro 26983
dne 26984
mp 26485 26979 26985
intro 26986
mp 26481 2537 2537
intro 26988
intro 26989
mp 26487 2537 26990
intro 26991
dne 26992
mp 26481 26987 26993
intro 26994
mp 26488 26995 2537
mp 26696 2537 26996
intro 26997
gen 26998
mp 26490 26689 26999
intro 27000
dne 27001
mp 26466 2537 27002
intro 27003
gen 27004
mp 26442 26459 27005
intro 27006
dne 27007
mp 26440 2537 27008
intro 27009
gen 27010
mp 26353 26429 27011
intro 27012
dne 27013
intro 27014
= 28 174
imp 27016 95
all 27017
imp 27018 95
imp 192 114
imp 27019 27020
spec 130 199 26631
spec 27021 20 27022
spec 108 0 2537
mp 108 27023 27024
mp 486 27025 2537
mp 343 27015 27026
intro 27027
intro 27028
gen 27029
mp 26377 26428 27030
mp 26356 26364 27031
intro 27032
intro 27033
intro 27034
gen 27035
gen 27036
gen 27037
gen 27038
mp 727 26347 27039
intro 27040
+ 533 8
= 27042 258
imp 27043 95
all 27044
imp 27045 95
imp 27046 95
imp 679 27047
imp 27048 95
+ 533 20
= 27050 258
imp 27051 95
all 27052
imp 27053 95
imp 27054 95
imp 523 27055
imp 27056 95
= 728 26468
imp 27058 95
all 27059
imp 27060 95
* 26468 0
+ 27062 118
= 27063 575
imp 27064 95
all 27065
imp 27066 95
imp 27067 95
imp 27061 27068
imp 27069 95
= 10 26468
imp 27071 95
all 27072
imp 27073 95
+ 27062 8
= 27075 575
imp 27076 95
all 27077
imp 27078 95
imp 27079 95
imp 27074 27080
imp 27081 95
imp 27082 2160
imp 27070 27083
* 26499 0
+ 27085 20
= 27086 582
imp 27087 95
all 27088
imp 27089 95
imp 27090 95
imp 26503 27091
imp 27092 95
= 10 26499
imp 27094 95
all 27095
imp 27096 95
+ 27085 8
= 27098 582
imp 27099 95
all 27100
imp 27101 95
imp 27102 95
imp 27097 27103
imp 27104 95
imp 27105 110
imp 27093 27106
all 27107
= 650 753
imp 27109 95
all 27110
imp 27111 95
imp 27112 95
imp 649 27113
imp 27114 95
= 368 753
imp 27116 95
all 27117
imp 27118 95
imp 27119 95
imp 366 27120
imp 27121 95
imp 27122 110
imp 27115 27123
all 27124
all 27125
spec 669 133 2537
spec 27126 243 27127
spec 27108 8 27128
spec 27084 0 27129
+ 26473 8
= 575 27131
imp 27132 95
all 27133
imp 27134 95
imp 27135 95
imp 27074 27136
imp 27137 95
imp 27138 27082
* 577 0
+ 27140 8
= 27141 582
imp 27142 95
all 27143
imp 27144 95
imp 27145 95
imp 581 27146
imp 27147 95
imp 591 27148
all 27149
= 753 250
imp 27151 95
all 27152
imp 27153 95
imp 27154 95
imp 248 27155
imp 27156 95
= 382 753
imp 27158 95
all 27159
imp 27160 95
imp 27161 95
imp 248 27162
imp 27163 95
imp 27157 27164
all 27165
all 27166
spec 674 133 2537
spec 27167 118 27168
spec 27150 20 27169
spec 27139 8 27170
mp 532 27171 2537
mp 27057 27130 27172
spec 27139 0 27170
mp 687 27174 2537
mp 27049 27173 27175
intro 27176
intro 27177
gen 27178
gen 27179
gen 27180
gen 27181
gen 27182
mp 694 27041 27183
intro 27184
mp 248 2537 2537
intro 27186
intro 27187
mp 256 2537 27188
intro 27189
dne 27190
mp 248 2537 27191
mp 254 2537 2537
intro 27193
intro 27194
mp 256 2537 27195
intro 27196
dne 27197
spec 27052 0 2537
* 491 8
+ 27200 20
= 27201 0
subst 11605 133 250 2537 12195
= 27201 45
= 533 524
spec 72 244 2537
spec 27205 0 27206
refl 382
law 27208
subst 27204 381 249 27207 27209
subst 27202 250 133 27203 27210
mp 383 27199 27211
intro 27212
mp 27054 2537 27213
intro 27214
gen 27215
mp 253 27198 27216
intro 27217
dne 27218
mp 386 27192 27219
intro 27220
intro 27221
gen 27222
gen 27223
gen 27224
gen 27225
mp 675 27185 27226
intro 27227
imp 636 95
all 27229
+ 631 20
= 632 27231
= 12182 19701
= 133 118
imp 27233 27234
spec 12188 20 12189
spec 27235 631 27236
+ 24102 133
= 27238 0
= 575 0
* 626 0
+ 27241 118
+ 24102 118
= 27242 27243
imp 343 2160
imp 127 27245
spec 220 8 2537
spec 27246 0 27247
= 728 626
imp 27249 95
all 27250
imp 27251 95
= 625 852
imp 27253 95
all 27254
imp 27255 95
+ 994 118
= 27257 575
+ 27241 133
= 27259 575
imp 27260 210
imp 27258 27261
imp 27256 27262
= 1380 1458
imp 27264 95
all 27265
imp 27266 95
+ 2022 133
= 27268 582
* 852 0
+ 27270 258
= 27271 582
imp 27272 210
imp 27269 27273
imp 27267 27274
all 27275
= 1327 1381
imp 27277 95
all 27278
imp 27279 95
+ 1459 258
= 27281 753
* 1458 0
+ 27283 20
= 27284 753
imp 27285 210
imp 27282 27286
imp 27280 27287
all 27288
all 27289
= 625 1416
imp 27291 95
all 27292
imp 27293 95
+ 1382 118
= 27295 786
* 1381 0
+ 27297 20
= 27298 786
imp 27299 210
imp 27296 27300
imp 27294 27301
all 27302
all 27303
all 27304
all 12117
spec 644 258 2537
spec 27306 133 27307
spec 27305 20 27308
spec 27290 118 27309
spec 27276 0 27310
spec 27263 8 27311
mp 27252 27312 2537
mp 636 27313 2537
mp 633 27314 2537
mp 114 27248 27315
= 1380 852
imp 27317 95
all 27318
imp 27319 95
= 27238 575
= 27242 575
imp 27322 343
imp 27321 27323
imp 27320 27324
= 1327 1458
imp 27326 95
all 27327
imp 27328 95
+ 2022 258
= 27330 582
+ 27270 133
= 27332 582
imp 27333 210
imp 27331 27334
imp 27329 27335
all 27336
= 2777 1381
imp 27338 95
all 27339
imp 27340 95
+ 1459 575
= 27342 753
imp 27343 27286
imp 27341 27344
all 27345
all 27346
spec 27305 118 27308
spec 27347 20 27348
spec 27337 8 27349
spec 27325 0 27350
mp 630 27351 2537
mp 633 27352 2537
mp 636 27353 2537
mp 210 27316 27354
subst 2121 8 0 27355 12348
subst 12355 0 8 27356 12357
refl 27231
law 27358
subst 27244 8 0 27357 27359
= 0 27257
refl 635
law 27362
subst 27361 635 258 2537 27363
subst 27240 635 27231 27360 27364
subst 27239 258 27231 27365 2537
mp 27232 27237 27366
mp 13792 2537 27367
intro 27368
gen 27369
mp 27230 2537 27370
intro 27371
dne 27372
mp 40 2537 27373
intro 27374
gen 27375
mp 653 2537 27376
intro 27377
dne 27378
intro 27379
mp 661 2537 2537
intro 27381
intro 27382
mp 663 2537 27383
intro 27384
dne 27385
mp 661 27380 27386
intro 27387
mp 366 2537 2537
intro 27389
intro 27390
mp 663 2537 27391
intro 27392
dne 27393
mp 366 27388 27394
intro 27395
mp 664 27396 2537
intro 27397
mp 654 2537 2537
intro 27399
intro 27400
mp 656 2537 27401
intro 27402
dne 27403
mp 654 27398 27404
intro 27405
intro 12497
intro 27407
mp 656 2537 27408
intro 27409
dne 27410
mp 649 27406 27411
intro 27412
mp 657 27413 2537
intro 27414
intro 27415
gen 27416
gen 27417
gen 27418
gen 27419
mp 670 27228 27420
intro 27421
s 27238
+ 27423 0
= 27424 27238
imp 27425 95
all 27426
imp 27427 95
spec 187 632 2537
+ 27257 0
= 27430 27238
imp 27431 95
all 27432
imp 27433 95
= 27424 27257
imp 27435 95
all 27436
imp 27437 95
+ 24453 258
s 27439
+ 27440 0
+ 15252 133
= 27441 27442
imp 27443 95
all 27444
imp 27445 95
+ 27442 0
= 27447 8
imp 27448 95
all 27449
imp 27450 95
= 27441 8
imp 27452 95
all 27453
imp 27454 95
imp 27451 27455
imp 27446 27456
* 1458 133
+ 27458 575
s 27459
+ 27460 0
= 27461 20
imp 27462 95
all 27463
imp 27464 95
= 27461 8
imp 27466 95
all 27467
imp 27468 95
imp 114 27469
imp 27465 27470
all 27471
s 632
spec 131 27473 2537
spec 27472 635 27474
spec 27457 632 27475
+ 24102 626
+ 27477 0
= 27478 27257
imp 27479 95
all 27480
imp 27481 95
= 27424 27477
imp 27483 95
all 27484
imp 27485 95
+ 24453 852
= 27441 27487
imp 27488 95
all 27489
imp 27490 95
+ 27487 0
= 27492 8
imp 27493 95
all 27494
imp 27495 95
imp 27496 27455
imp 27491 27497
+ 631 624
spec 27472 27499 27474
spec 27498 635 27500
+ 24102 624
+ 27502 0
= 27503 27477
imp 27504 95
all 27505
imp 27506 95
= 27424 27502
imp 27508 95
all 27509
imp 27510 95
+ 24453 626
= 27441 27512
imp 27513 95
all 27514
imp 27515 95
+ 27512 0
= 27517 8
imp 27518 95
all 27519
imp 27520 95
imp 27521 27455
imp 27516 27522
+ 631 362
spec 27472 27524 27474
spec 27523 27499 27525
= 27473 27524
= 27423 0
imp 27528 27455
spec 116 27473 2537
spec 27529 27524 27530
= 0 27502
addS 631 118
law 27533
refl 27524
law 27535
subst 27532 27524 27473 27534 27536
mp 27527 27531 27537
mp 27511 27526 27538
+ 24102 0
= 27540 24102
imp 27541 95
all 27542
imp 27543 95
+ 24453 0
= 27545 24453
imp 27546 95
all 27547
imp 27548 95
+ 24453 8
= 27517 27550
imp 27551 95
all 27552
imp 27553 95
imp 12255 27554
imp 27549 27555
+ 27458 0
= 27557 27458
imp 27558 95
all 27559
imp 27560 95
+ 27458 20
+ 27562 0
+ 27458 8
= 27563 27564
imp 27565 95
all 27566
imp 27567 95
imp 114 27568
imp 27561 27569
all 27570
+ 25502 0
= 27572 118
imp 27573 95
all 27574
imp 27575 95
+ 25502 20
+ 27577 0
= 27578 141
imp 27579 95
all 27580
imp 27581 95
imp 114 27582
imp 27576 27583
all 27584
all 27585
spec 150 631 2537
spec 27586 631 27587
spec 27571 362 27588
spec 27556 624 27589
spec 98 631 2537
mp 27544 27590 27591
mp 630 27592 2537
mp 27507 27539 27593
mp 27486 27501 27594
+ 994 0
= 27596 27257
imp 27597 95
all 27598
imp 27599 95
= 27478 994
imp 27601 95
all 27602
imp 27603 95
= 27492 15252
imp 27605 95
all 27606
imp 27607 95
= 15253 8
imp 27609 95
all 27610
imp 27611 95
imp 27612 27496
imp 27608 27613
+ 27458 1458
+ 27615 0
= 27616 20
imp 27617 95
all 27618
imp 27619 95
= 27616 8
imp 27621 95
all 27622
imp 27623 95
imp 114 27624
imp 27620 27625
all 27626
spec 131 27499 2537
spec 27627 634 27628
spec 27614 635 27629
* 626 174
+ 27631 0
= 27632 994
imp 27633 95
all 27634
imp 27635 95
= 27478 27631
imp 27637 95
all 27638
imp 27639 95
* 852 362
= 27492 27641
imp 27642 95
all 27643
imp 27644 95
+ 27641 0
= 27646 8
imp 27647 95
all 27648
imp 27649 95
imp 27650 27496
imp 27645 27651
* 624 9
spec 27627 27653 27628
spec 27652 634 27654
= 27499 27653
= 27477 0
imp 27657 27496
spec 116 27499 2537
spec 27658 27653 27659
= 0 27631
mulS 624 8
law 27662
refl 27653
law 27664
subst 27661 27653 27499 27663 27665
mp 27656 27660 27666
mp 27640 27655 27667
= 27646 2022
imp 27669 95
all 27670
imp 27671 95
imp 12227 27672
imp 24452 27673
= 2777 1458
imp 27675 95
all 27676
imp 27677 95
= 15266 1459
imp 27679 95
all 27680
imp 27681 95
imp 114 27682
imp 27678 27683
all 27684
= 2821 118
imp 27686 95
all 27687
imp 27688 95
* 1381 20
+ 27690 0
= 27691 154
imp 27692 95
all 27693
imp 27694 95
imp 114 27695
imp 27689 27696
all 27697
all 27698
spec 163 624 2537
spec 27699 624 27700
spec 27685 9 27701
spec 27674 0 27702
mp 24448 27703 24486
mp 192 27704 2537
mp 27636 27668 27705
mp 27604 27630 27706
= 635 635
spec 27598 20 2537
mp 27708 27709 27363
intro 27710
mp 27600 27707 27711
mp 27482 27595 27712
mp 27438 27476 27713
= 635 632
= 27257 0
imp 27716 27451
spec 116 635 2537
spec 27717 632 27718
= 0 27238
refl 632
law 27721
subst 27720 632 258 2537 27722
subst 27716 258 632 27723 2537
mp 27715 27719 27724
mp 27434 27714 27725
mp 27428 27429 27726
intro 27727
mp 192 27728 15294
intro 27729
dne 27730
intro 27731
intro 27732
intro 27733
gen 27734
gen 27735
gen 27736
gen 27737
gen 27738
gen 27739
mp 645 27422 27740
intro 27741
imp 12355 95
spec 216 0 2537
spec 215 8 27744
imp 351 343
spec 212 8 2537
spec 27746 0 27747
mp 206 27748 2537
mp 210 27745 27749
subst 12355 0 8 2537 12357
mp 110 22718 27751
mp 114 2537 27752
intro 27753
mp 27743 27750 27754
intro 27755
gen 27756
gen 27757
mp 623 27742 27758
intro 27759
+ 8 249
= 27761 133
spec 26626 249 2537
* 8 491
+ 20 27764
= 27765 0
spec 17300 249 17301
subst 27766 250 133 27203 27767
mp 27762 27763 27768
intro 27769
mp 26628 2537 27770
intro 27771
gen 27772
mp 253 27198 27773
intro 27774
dne 27775
intro 27776
gen 27777
gen 27778
gen 27779
gen 27780
mp 620 27760 27781
intro 27782
s 12141
* 27784 0
* 26468 20
s 27786
= 27785 27787
imp 27788 95
all 27789
imp 27790 95
imp 2176 27791
all 27792
imp 27793 95
all 27794
imp 210 431
imp 308 27796
all 27797
* 9 575
s 27799
* 27800 0
* 25100 20
s 27802
= 27801 27803
imp 27804 95
all 27805
imp 27806 95
imp 486 27807
all 27808
imp 27809 95
all 27810
imp 27811 95
imp 27798 27812
imp 423 27813
spec 505 20 2537
spec 27814 8 27815
mp 556 27816 2537
mp 563 27817 2537
+ 26473 118
= 8 27819
imp 27820 95
all 27821
imp 27822 95
imp 27823 95
imp 27061 27824
imp 27825 95
imp 762 26135
imp 746 27827
all 27828
all 27829
imp 27830 95
imp 27826 27831
imp 27832 95
imp 27833 95
all 27834
imp 27835 95
s 27200
* 490 258
+ 27838 20
* 27837 27839
+ 258 27840
= 27841 525
imp 27842 95
all 27843
imp 27844 95
imp 27845 95
imp 523 27846
imp 27847 95
* 26499 118
s 27849
* 26498 582
+ 27851 133
* 27850 27852
+ 582 27853
= 27854 584
imp 27855 95
all 27856
imp 27857 95
imp 27858 95
imp 581 27859
imp 27860 95
imp 591 27861
imp 574 27862
all 27863
all 27864
imp 27865 95
imp 27848 27866
imp 27867 95
s 381
* 243 133
+ 27870 8
* 27869 27871
+ 133 27872
spec 27834 27873 2537
= 28 490
imp 27875 95
all 27876
imp 27877 95
imp 127 25330
spec 181 8 2537
spec 27879 243 27880
= 134 490
imp 27882 95
all 27883
imp 27884 95
= 28 133
imp 27886 95
all 27887
imp 27888 95
imp 9869 127
imp 12058 27890
= 134 20
imp 27892 95
all 27893
imp 27894 95
imp 114 698
imp 27895 27896
all 27897
spec 131 8 2537
spec 27898 118 27899
spec 27891 243 27900
mp 27889 27901 2537
+ 10428 0
= 27903 490
imp 27904 95
all 27905
imp 27906 95
= 134 10428
imp 27908 95
all 27909
imp 27910 95
= 3260 10431
imp 27912 95
all 27913
imp 27914 95
+ 10431 0
= 27916 8
imp 27917 95
all 27918
imp 27919 95
imp 27920 9869
imp 27915 27921
spec 22754 19561 22755
spec 27922 243 27923
= 118 19561
spec 22759 19561 22760
= 0 10428
refl 19561
law 27928
subst 27927 19561 118 19568 27929
mp 27925 27926 27930
mp 27911 27924 27931
= 27916 631
imp 27933 95
all 27934
imp 27935 95
imp 9869 27936
imp 12010 27937
= 295 626
imp 27939 95
all 27940
imp 27941 95
+ 10595 0
= 27943 994
imp 27944 95
all 27945
imp 27946 95
imp 114 27947
imp 27942 27948
all 27949
= 27943 154
imp 27951 95
all 27952
imp 27953 95
imp 114 27954
imp 556 27955
all 27956
all 27957
spec 163 57 2537
spec 27958 174 27959
spec 27950 118 27960
spec 27938 118 27961
spec 299 20 2537
mp 12006 27962 27963
mp 9860 27964 9911
mp 27907 27932 27965
mp 27885 27902 27966
mp 27878 27881 27967
mp 523 2537 27968
* 0 27871
+ 27970 133
* 27971 244
+ 27972 8
= 27873 27973
spec 27843 27971 2537
s 533
* 27976 27839
+ 258 27977
* 0 27839
+ 27979 258
* 27980 491
+ 27981 20
= 27978 27982
s 27062
* 26467 575
+ 27985 8
* 27984 27986
+ 575 27987
* 0 27986
+ 27989 575
* 27990 26468
+ 27991 8
= 27988 27992
all 27993
s 27085
* 26498 20
+ 27996 8
* 27995 27997
+ 20 27998
* 0 27997
+ 28000 20
* 28001 26499
+ 28002 8
= 27999 28003
all 28004
all 28005
spec 518 243 2537
spec 28006 133 28007
spec 27994 8 28008
spec 27983 0 28009
mp 27974 27975 28010
intro 28011
mp 27845 27969 28012
intro 28013
mp 27848 2537 28014
= 27140 27853
imp 28016 95
all 28017
imp 28018 95
* 25663 0
= 28020 8
imp 28021 95
all 28022
imp 28023 95
+ 753 8
= 28025 25700
imp 28026 95
all 28027
imp 28028 95
imp 28029 95
imp 25699 28030
imp 28031 95
imp 28024 28032
imp 25707 28033
+ 27985 118
* 27787 28035
= 175 25709
imp 28037 95
all 28038
imp 28039 95
+ 25714 20
= 786 28041
imp 28042 95
all 28043
imp 28044 95
imp 28045 95
imp 28040 28046
imp 28047 95
* 25709 0
= 28049 8
imp 28050 95
all 28051
imp 28052 95
= 11011 28041
imp 28054 95
all 28055
imp 28056 95
imp 28057 95
imp 28040 28058
imp 28059 95
imp 28053 28060
imp 28048 28061
all 28062
= 175 26239
imp 28064 95
all 28065
imp 28066 95
+ 26244 20
= 1356 28068
imp 28069 95
all 28070
imp 28071 95
imp 28072 95
imp 28067 28073
imp 28074 95
* 26239 0
= 28076 8
imp 28077 95
all 28078
imp 28079 95
+ 1356 8
= 28081 28068
imp 28082 95
all 28083
imp 28084 95
imp 28085 95
imp 28067 28086
imp 28087 95
imp 28080 28088
imp 28075 28089
all 28090
all 28091
= 1301 525
imp 28093 95
all 28094
imp 28095 95
imp 28096 95
imp 523 28097
imp 28098 95
+ 1301 8
= 28100 525
imp 28101 95
all 28102
imp 28103 95
imp 28104 95
imp 523 28105
imp 28106 95
imp 537 28107
imp 28099 28108
all 28109
all 28110
all 28111
spec 551 575 2537
spec 28112 258 28113
spec 28092 8 28114
spec 28063 0 28115
spec 28034 28036 28116
mp 591 28117 2537
= 27140 27850
imp 28119 95
all 28120
imp 28121 95
* 852 582
s 28123
* 28124 133
s 28125
= 28020 28126
imp 28127 95
all 28128
imp 28129 95
* 28126 8
= 28020 28131
imp 28132 95
all 28133
imp 28134 95
imp 28130 28135
= 28049 20
imp 28137 95
all 28138
imp 28139 95
= 28049 75
imp 28141 95
all 28142
imp 28143 95
imp 28140 28144
all 28145
spec 328 27784 2537
spec 28146 27787 28147
spec 28136 28035 28148
* 9 582
s 28150
* 28151 0
= 28152 28126
imp 28153 95
all 28154
imp 28155 95
imp 11591 28156
spec 28157 8 2537
mp 574 28158 2537
mp 28122 28149 28159
mp 28019 28118 28160
intro 28161
intro 28162
gen 28163
gen 28164
mp 27865 28015 28165
intro 28166
mp 27868 27874 28167
intro 28168
mp 27836 2537 28169
intro 28170
gen 28171
mp 27795 27818 28172
intro 28173
dne 28174
intro 28175
intro 28176
intro 28177
gen 28178
gen 28179
gen 28180
gen 28181
mp 615 27783 28182
intro 28183
mp 523 2537 2537
intro 28185
intro 28186
mp 531 2537 28187
intro 28188
dne 28189
mp 523 2537 28190
mp 529 2537 2537
intro 28192
intro 28193
mp 531 2537 28194
intro 28195
dne 28196
+ 575 20
= 28198 27819
imp 28199 95
all 28200
imp 28201 95
= 27062 20
imp 28203 95
all 28204
+ 582 118
+ 26504 133
= 28206 28207
imp 28208 95
all 28209
imp 28210 95
* 11 26468
+ 28212 118
= 28198 28213
spec 28209 11 2537
* 21 26499
+ 28216 133
= 19701 28217
* 8 26468
+ 28219 118
= 0 582
refl 575
law 28222
subst 28221 575 28220 2537 28223
* 20 26499
+ 28225 133
+ 28226 0
= 28227 28217
* 26499 8
= 0 28229
refl 27062
law 28231
subst 28230 27062 20 2537 28232
subst 2101 20 27062 28233 12397
+ 28226 28229
= 28235 0
* 0 14880
* 8 14880
+ 259 118
+ 28238 28239
+ 8 28240
+ 10533 28241
+ 28237 28242
+ 0 28243
= 0 28217
= 28217 0
+ 28238 259
+ 8 28247
+ 10533 28248
+ 28237 28249
+ 0 28250
+ 28251 118
* 20 22331
+ 28253 13794
+ 20 28254
+ 900 28255
+ 22332 28256
+ 8 28257
+ 28258 133
= 28259 0
+ 28250 118
+ 0 28261
+ 28257 133
+ 8 28263
= 28264 11
= 28263 0
+ 28249 118
+ 28237 28267
+ 28256 133
+ 22332 28269
+ 22332 0
= 28270 28271
= 28269 0
+ 28248 118
+ 10533 28274
+ 28255 133
+ 900 28276
= 28277 22764
= 28276 0
+ 28247 118
+ 8 28280
+ 28254 133
+ 20 28282
= 28283 28
+ 28254 0
+ 13794 0
+ 28253 28286
= 28285 28287
* 118 22365
+ 28289 8
+ 28290 0
+ 28289 11
= 28291 28292
all 28293
spec 26 28238 2537
spec 28294 259 28295
spec 28288 118 28296
refl 28281
law 28298
subst 28284 28280 28240 28297 28299
+ 28255 0
+ 20 28285
= 28301 28302
spec 10371 28247 10372
spec 28303 118 28304
subst 28279 28281 28241 28300 28305
refl 28275
law 28307
subst 28278 28274 28241 28306 28308
+ 28256 0
+ 900 28301
= 28310 28311
+ 22325 8
+ 28313 0
+ 22325 11
= 28314 28315
all 28316
spec 26 10533 2537
spec 28317 28248 28318
spec 28312 118 28319
subst 28273 28275 28242 28309 28320
refl 28268
law 28322
subst 28272 28267 28242 28321 28323
+ 28257 0
+ 22332 28310
= 28325 28326
* 20 22365
+ 28328 8
+ 28329 0
+ 28328 11
= 28330 28331
all 28332
spec 26 28237 2537
spec 28333 28249 28334
spec 28327 118 28335
subst 28266 28268 28243 28324 28336
refl 28262
law 28338
subst 28265 28261 28243 28337 28339
+ 28258 0
+ 8 28325
= 28341 28342
spec 25 28250 19316
spec 28343 118 28344
subst 28260 28262 28244 28340 28345
= 28217 12182
= 28216 0
+ 14880 258
+ 57 28349
* 16 28350
+ 22331 575
+ 57 28352
* 19374 28353
= 28354 0
+ 28237 10533
+ 0 28356
+ 28357 28248
+ 22332 900
+ 8 28359
+ 28360 28255
= 28361 0
+ 28356 28248
+ 0 28363
+ 28359 28255
+ 8 28365
= 28366 11
+ 28359 0
+ 22332 22764
= 28368 28369
spec 28333 10533 28334
spec 28370 28248 28371
refl 28364
law 28373
subst 28367 28363 28250 28372 28374
+ 28360 0
+ 8 28368
= 28376 28377
spec 25 28356 19316
spec 28378 28248 28379
subst 28362 28364 28251 28375 28380
* 0 28350
* 8 28350
+ 28382 28383
* 8 28353
* 20 28353
+ 28385 28386
= 28387 0
+ 28357 28383
+ 28360 28386
= 28390 28376
= 28386 0
* 8 57
* 8 28349
+ 28393 28394
* 20 57
* 20 28352
+ 28396 28397
= 28398 0
+ 8 28394
+ 20 28397
= 28401 28
+ 22331 0
* 20 28403
+ 28253 76
= 28404 28405
all 17281
spec 80 8 2537
spec 28407 14880 28408
spec 28406 258 28409
refl 28400
law 28411
subst 28402 28394 28247 28410 28412
+ 0 28397
= 28398 28414
refl 28395
law 28416
subst 28415 28393 8 23585 28417
subst 28399 28400 28248 28413 28418
* 20 295
+ 28396 76
= 28420 28421
spec 28407 57 28408
spec 28422 28349 28423
subst 28392 28395 28248 28419 28424
refl 28389
law 28426
subst 28391 28383 28248 28425 28427
+ 0 28386
= 28387 28429
= 28385 0
* 0 28349
+ 58 28432
* 8 28352
+ 28393 28434
= 28435 0
+ 0 28432
+ 8 28434
= 28438 11
* 8 28403
+ 22332 65
= 28440 28441
spec 80 0 2537
spec 79 14880 28443
spec 28442 258 28444
refl 28437
law 28446
subst 28439 28432 28356 28445 28447
+ 0 28434
= 28435 28449
spec 59 0 2537
refl 28433
law 28452
subst 28450 58 0 28451 28453
subst 28436 28437 28357 28448 28454
* 8 295
+ 28393 65
= 28456 28457
spec 79 57 28443
spec 28458 28349 28459
subst 28431 28433 28357 28455 28460
refl 28384
law 28462
subst 28430 28382 28357 28461 28463
subst 28388 28389 28358 28428 28464
* 19374 0
+ 65 76
= 28466 28467
spec 86 0 2537
spec 85 8 28469
spec 28468 28350 28470
subst 28355 28384 28358 28465 28471
subst 28355 28358 28251 28381 28472
* 16 26468
* 19374 26499
= 28475 28466
= 26499 0
+ 28349 57
+ 28352 57
= 28479 0
+ 57 258
+ 14880 28481
+ 22331 295
+ 57 28403
= 28483 28484
+ 22365 11
+ 22365 0
+ 8 28487
= 28486 28488
all 28489
spec 37 14880 2537
spec 28490 57 28491
spec 28485 258 28492
+ 14880 23842
+ 575 57
+ 22331 28495
= 28496 28403
+ 0 575
= 10677 28498
spec 18 258 2537
spec 28499 57 28500
refl 28494
law 28502
subst 28497 23842 28481 28501 28503
+ 28352 0
+ 22331 10677
= 28505 28506
+ 22365 8
+ 28508 0
= 28509 28486
all 28510
spec 26 14880 2537
spec 28511 258 28512
spec 28507 57 28513
subst 28480 28494 28482 28504 28514
subst 28480 28482 28350 28493 28515
s 28349
= 0 28479
+ 28349 1
s 28519
+ 28352 1
s 28521
= 28522 199
add0 28349
law 28524
refl 28520
law 28526
subst 28523 28519 28349 28525 28527
addS 28349 1
law 28529
subst 28480 28520 28517 28528 28530
refl 28478
law 28532
subst 28518 28478 28517 28531 28533
= 26499 199
= 26498 0
* 15171 258
* 28481 575
= 28538 0
+ 258 14880
spec 28499 14880 28500
+ 10431 14880
* 57 575
+ 28543 22331
+ 0 22331
= 28544 28545
spec 62 258 2537
refl 28542
law 28548
subst 28546 10431 258 28547 28549
* 28481 0
+ 61 11607
= 28551 28552
spec 10493 133 10494
spec 28553 258 28554
subst 28539 28542 28540 28550 28555
subst 28539 28540 28349 28541 28556
= 26498 13668
= 626 0
= 0 23842
= 23842 0
= 23513 199
add0 133
law 28563
refl 15207
law 28565
subst 28562 15206 133 28564 28566
addS 133 1
law 28568
subst 28561 15207 624 28567 28569
refl 15201
law 28571
subst 28560 15201 624 28570 28572
subst 28559 15201 15171 23845 28573
refl 26467
law 28575
subst 28558 624 15171 28574 28576
subst 28536 28537 28349 28557 28577
refl 26468
law 28579
subst 28535 26467 28349 28578 28580
subst 28477 28517 28478 28534 28581
subst 28477 28478 28350 28516 28582
refl 28474
law 28584
subst 28476 26468 28350 28583 28585
= 28216 26504
refl 28212
law 28588
subst 28587 11 16 17302 28589
subst 28348 28474 28351 28586 28590
subst 28348 28351 28251 28473 28591
refl 28213
law 28593
subst 28347 28212 28251 28592 28594
subst 28246 28252 28244 28346 28595
subst 28245 28213 28244 28596 28594
+ 28241 28357
+ 13794 133
+ 28253 28599
+ 20 28600
+ 28601 28360
= 28602 0
+ 10533 28240
+ 28237 28604
+ 0 28605
+ 8 28606
+ 900 28600
+ 22332 28608
+ 8 28609
+ 20 28610
= 28611 0
+ 8 28605
+ 0 28613
+ 20 28609
+ 8 28615
= 28616 11
= 28615 0
+ 8 28604
+ 28237 28619
+ 20 28608
+ 22332 28621
= 28622 28271
+ 20 22764
+ 900 28
= 28624 28625
spec 17293 10533 17294
spec 28626 28240 28627
refl 28620
law 28629
subst 28623 28619 28242 28628 28630
+ 20 28271
+ 22332 28
= 28632 28633
spec 17293 28237 17294
spec 28634 28604 28635
subst 28618 28620 28243 28631 28636
refl 28614
law 28638
subst 28617 28613 28243 28637 28639
spec 35 28605 17295
subst 28612 28614 28244 28640 28641
+ 28240 28357
+ 8 28643
+ 28600 28360
+ 20 28645
= 28646 28
= 28645 0
+ 10533 28239
+ 28237 28649
+ 0 28650
+ 28238 28651
+ 900 28599
+ 22332 28653
+ 8 28654
+ 28253 28655
= 28656 0
+ 28238 28650
+ 0 28658
+ 28253 28654
+ 8 28660
= 28661 11
= 28660 0
+ 28238 28649
+ 28237 28664
+ 28253 28653
+ 22332 28666
= 28667 28271
+ 28253 22764
+ 28253 0
+ 900 28670
= 28669 28671
+ 28289 0
+ 8 28673
= 28292 28674
all 28675
spec 37 28238 2537
spec 28676 10533 28677
spec 28672 28239 28678
refl 28665
law 28680
subst 28668 28664 28604 28679 28681
+ 28253 28271
+ 22332 28670
= 28683 28684
spec 28676 28237 28677
spec 28685 28649 28686
subst 28663 28665 28605 28682 28687
refl 28659
law 28689
subst 28662 28658 28605 28688 28690
+ 28253 11
+ 8 28670
= 28692 28693
spec 28676 0 28677
spec 28694 28650 28695
subst 28657 28659 28606 28691 28696
+ 28239 28357
+ 28238 28698
+ 28599 28360
+ 28253 28700
= 28701 28670
= 28700 0
+ 10533 118
+ 28237 28704
+ 0 28705
+ 259 28706
+ 900 133
+ 22332 28708
+ 8 28709
+ 13794 28710
= 28711 0
+ 259 28705
+ 0 28713
+ 13794 28709
+ 8 28715
= 28716 11
= 28715 0
+ 259 28704
+ 28237 28719
+ 13794 28708
+ 22332 28721
= 28722 28271
+ 13794 22764
+ 900 28286
= 28724 28725
+ 24726 11
+ 24726 0
+ 8 28728
= 28727 28729
all 28730
spec 37 259 2537
spec 28731 10533 28732
spec 28726 118 28733
refl 28720
law 28735
subst 28723 28719 28649 28734 28736
+ 13794 28271
+ 22332 28286
= 28738 28739
spec 28731 28237 28732
spec 28740 28704 28741
subst 28718 28720 28650 28737 28742
refl 28714
law 28744
subst 28717 28713 28650 28743 28745
+ 13794 11
+ 8 28286
= 28747 28748
spec 28731 0 28732
spec 28749 28705 28750
subst 28712 28714 28651 28746 28751
+ 118 28357
+ 259 28753
+ 133 28360
+ 13794 28755
= 28756 28286
= 28755 0
+ 118 28356
+ 0 28759
+ 133 28359
+ 8 28761
= 28762 11
= 28761 0
+ 118 10533
+ 28237 28765
+ 133 900
+ 22332 28767
= 28768 28271
spec 15198 10533 15199
refl 28766
law 28771
subst 28769 28765 28704 28770 28772
+ 133 28271
+ 22332 134
= 28774 28775
spec 19453 28237 19454
spec 28776 10533 28777
subst 28764 28766 28705 28773 28778
refl 28760
law 28780
subst 28763 28759 28705 28779 28781
spec 19394 28356 19460
subst 28758 28760 28706 28782 28783
refl 28754
law 28785
subst 28757 28753 28706 28784 28786
+ 28599 0
+ 13794 134
= 28788 28789
+ 24726 8
+ 28791 0
= 28792 28727
all 28793
spec 26 259 2537
spec 28794 118 28795
spec 28790 28357 28796
subst 28703 28754 28707 28787 28797
subst 28703 28707 28651 28752 28798
refl 28699
law 28800
subst 28702 28698 28651 28799 28801
+ 28600 0
+ 28253 28788
= 28803 28804
spec 28294 28239 28295
spec 28805 28357 28806
subst 28648 28699 28652 28802 28807
subst 28648 28652 28606 28697 28808
refl 28644
law 28810
subst 28647 28643 28606 28809 28811
+ 28601 0
+ 20 28803
= 28813 28814
spec 10371 28240 10372
spec 28815 28357 28816
subst 28603 28644 28607 28812 28817
subst 28603 28607 28244 28642 28818
+ 28241 27062
+ 28601 28229
= 28821 28813
= 28229 0
* 28350 0
* 28353 8
= 28825 0
* 28349 0
+ 61 28827
* 28352 8
+ 224 28829
= 28830 0
+ 0 28827
+ 8 28829
= 28833 11
= 28829 0
* 14880 0
+ 28836 11607
* 22331 8
+ 28838 11831
= 28839 0
+ 28237 11607
+ 22332 11831
= 28842 28271
= 22404 13668
spec 72 258 2537
spec 28844 0 28845
refl 28841
law 28847
subst 28843 11607 10533 28846 28848
+ 0 11831
= 28839 28850
= 28838 0
* 133 10533
* 258 900
= 28854 0
* 12923 258
* 259 0
* 8 11607
= 28857 28858
spec 91 133 22340
spec 28859 258 28860
* 11572 258
* 11806 575
= 28863 13668
spec 23153 0 23154
refl 28862
law 28866
subst 28864 11572 12923 28865 28867
= 0 28863
* 11831 0
* 575 65
= 28870 28871
all 28872
spec 92 133 2537
spec 28873 0 28874
spec 23761 258 28875
subst 28869 28862 28853 28876 28867
subst 28855 28862 28856 28868 28877
subst 28855 28856 28237 28861 28878
* 133 11607
* 258 11831
= 28881 11607
refl 28880
law 28883
subst 28882 11607 10533 28846 28884
* 22331 0
* 258 22404
= 28886 28887
spec 28873 258 28874
spec 28888 0 28889
subst 28852 28880 28853 28885 28890
subst 28852 28853 28237 28879 28891
refl 28837
law 28893
subst 28851 28836 28237 28892 28894
subst 28840 28841 28356 28849 28895
* 28352 0
+ 28886 22404
= 28897 28898
* 28508 0
* 22365 0
+ 28901 65
= 28900 28902
all 28903
spec 86 14880 2537
spec 28904 258 28905
spec 28899 0 28906
subst 28835 28837 28356 28896 28907
refl 28832
law 28909
subst 28834 28827 28356 28908 28910
+ 0 28829
= 28830 28912
refl 28828
law 28914
subst 28913 61 0 19243 28915
subst 28831 28832 28357 28911 28916
* 28353 0
+ 61 28897
= 28918 28919
spec 10493 28349 10494
spec 28920 0 28921
subst 28826 28828 28357 28917 28922
= 28229 70
subst 28924 26468 28350 28583 28232
subst 28823 28824 28357 28923 28925
refl 28820
law 28927
subst 28822 27062 28357 28926 28928
+ 0 28229
= 28235 28930
= 28226 0
= 28226 12182
= 28225 0
= 28225 76
refl 28219
law 28936
subst 28935 26468 28350 28583 28937
subst 28934 28383 28248 28425 28938
refl 28220
law 28940
subst 28933 28219 28248 28939 28941
subst 28932 28274 28241 28306 28942
+ 28220 27062
refl 28944
law 28945
subst 28931 28220 28241 28943 28946
subst 28236 28820 28598 28929 28947
subst 28236 28598 28244 28819 28948
subst 28236 28244 28213 28597 28949
subst 28228 27062 20 28234 28950
subst 28218 28220 575 28224 28951
mp 28214 28215 28952
intro 28953
mp 28211 2537 28954
intro 28955
gen 28956
mp 28205 2537 28957
intro 28958
dne 28959
mp 28202 2537 28960
intro 28961
gen 28962
mp 528 28197 28963
intro 28964
dne 28965
mp 542 28191 28966
intro 28967
intro 28968
intro 28969
gen 28970
gen 28971
gen 28972
gen 28973
gen 28974
mp 552 28184 28975
intro 28976
* 729 2144
+ 118 28978
= 28979 0
* 0 14775
* 0 14783
* 118 118
* 20 28983
* 0 28984
+ 20 14783
+ 8 28986
+ 28985 28987
+ 28982 28988
+ 28981 28989
+ 70 28990
* 8 2144
+ 28992 118
* 28993 624
+ 28994 20
= 0 28995
= 28995 0
+ 28985 28986
+ 28982 28998
+ 28981 28999
+ 70 29000
+ 29001 8
* 8 14793
* 8 14796
* 133 133
* 118 29005
* 8 29006
+ 118 14796
+ 29007 29008
+ 29004 29009
+ 29003 29010
+ 14823 29011
+ 29012 20
= 29013 0
+ 29000 8
+ 70 29015
+ 29011 20
+ 14823 29017
+ 14823 0
= 29018 29019
= 29017 0
+ 28999 8
+ 28981 29022
+ 29010 20
+ 29003 29024
+ 29003 0
= 29025 29026
= 29024 0
+ 28998 8
+ 28982 29029
+ 29009 20
+ 29004 29031
+ 29004 0
= 29032 29033
= 29031 0
+ 28986 8
+ 28985 29036
+ 29008 20
+ 29007 29038
+ 29007 0
= 29039 29040
= 29038 0
+ 8 14783
+ 20 29043
spec 19391 14783 19397
+ 14783 8
+ 20 29046
+ 14796 20
+ 118 29048
= 29049 119
+ 0 14796
= 14801 29051
spec 18 14783 2537
spec 29052 8 29053
refl 29047
law 29055
subst 29050 29046 29043 29054 29056
+ 29008 0
+ 118 14801
= 29058 29059
spec 19501 14783 19502
spec 29060 8 29061
subst 29042 29047 29044 29057 29062
subst 29042 29044 28987 29045 29063
refl 29037
law 29065
subst 29041 29036 28987 29064 29066
+ 29009 0
+ 29007 29058
= 29068 29069
* 258 258
* 133 29071
* 20 29072
+ 29073 8
+ 29074 0
+ 29073 11
= 29075 29076
all 29077
spec 26 28985 2537
spec 29078 28986 29079
spec 29070 8 29080
subst 29035 29037 28988 29067 29081
refl 29030
law 29083
subst 29034 29029 28988 29082 29084
+ 29010 0
+ 29004 29068
= 29086 29087
* 20 14880
+ 29089 8
+ 29090 0
+ 29089 11
= 29091 29092
all 29093
spec 26 28982 2537
spec 29094 28998 29095
spec 29088 8 29096
subst 29028 29030 28989 29085 29097
refl 29023
law 29099
subst 29027 29022 28989 29098 29100
+ 29011 0
+ 29003 29086
= 29102 29103
* 20 860
+ 29105 8
+ 29106 0
+ 29105 11
= 29107 29108
all 29109
spec 26 28981 2537
spec 29110 28999 29111
spec 29104 8 29112
subst 29021 29023 28990 29101 29113
refl 29016
law 29115
subst 29020 29015 28990 29114 29116
+ 29012 0
+ 14823 29102
= 29118 29119
+ 29046 0
+ 14783 11
= 29121 29122
all 29123
spec 26 70 2537
spec 29124 29000 29125
spec 29120 8 29126
subst 29014 29016 28991 29117 29127
= 28995 45
= 28994 0
+ 28982 20
+ 70 29131
* 29132 15169
+ 29004 118
+ 14823 29134
* 29135 15171
= 29136 0
+ 70 28981
+ 29138 28999
+ 14823 29003
+ 29140 0
+ 14823 29026
= 29141 29142
spec 29124 28981 29125
spec 29143 28999 29144
* 70 15169
* 29131 15169
+ 29146 29147
* 14823 15171
* 29134 15171
+ 29149 29150
= 29151 0
+ 29138 29147
+ 29140 29150
= 29154 29141
= 29150 0
+ 28982 28985
+ 29157 28986
+ 29004 29007
+ 29159 0
+ 29004 29040
= 29160 29161
spec 29094 28985 29095
spec 29162 28986 29163
* 28982 15169
* 20 15169
+ 29165 29166
* 29004 15171
* 118 15171
+ 29168 29169
= 29170 0
+ 29157 29166
+ 29159 29169
= 29173 29160
= 29169 0
+ 28396 14783
* 118 57
+ 29177 14796
= 29178 29051
spec 59 20 2537
refl 29176
law 29181
subst 29179 28396 20 29180 29182
* 118 295
+ 29177 317
= 29184 29185
spec 17265 57 17266
spec 29186 118 29187
subst 29175 29176 28986 29183 29188
refl 29172
law 29190
subst 29174 29166 28986 29189 29191
+ 0 29169
= 29170 29193
= 29168 0
* 28982 57
* 28982 118
+ 29196 29197
* 29004 57
* 29004 133
+ 29199 29200
= 29201 0
+ 28982 29197
+ 29004 29200
= 29204 29033
= 29200 0
* 14783 118
* 0 29207
* 14796 133
* 8 29209
= 29210 65
* 14796 0
* 118 11572
= 29212 29213
all 23758
spec 92 20 2537
spec 29215 118 29216
spec 29214 118 29217
refl 29208
law 29219
subst 29211 29207 28984 29218 29220
* 29004 0
* 8 29212
= 29222 29223
spec 91 14783 22340
spec 29224 118 29225
subst 29206 29208 28985 29221 29226
refl 29203
law 29228
subst 29205 29197 28985 29227 29229
+ 0 29200
= 29201 29231
spec 59 28982 2537
refl 29198
law 29234
subst 29232 29196 28982 29233 29235
subst 29202 29203 29157 29230 29236
* 29004 295
+ 29199 29222
= 29238 29239
* 29089 11
* 29089 8
* 29089 0
+ 29242 29243
= 29241 29244
all 29245
spec 80 28982 2537
spec 29246 57 29247
spec 29240 118 29248
subst 29195 29198 29157 29237 29249
refl 29167
law 29251
subst 29194 29165 29157 29250 29252
subst 29171 29172 29158 29192 29253
* 29134 0
+ 29222 317
= 29255 29256
* 29090 0
+ 29243 65
= 29258 29259
all 29260
spec 86 28982 2537
spec 29261 20 29262
spec 29257 15169 29263
subst 29156 29167 29158 29254 29264
subst 29156 29158 28999 29164 29265
refl 29153
law 29267
subst 29155 29147 28999 29266 29268
+ 0 29150
= 29151 29270
= 29149 0
* 70 57
* 70 118
+ 29273 29274
* 14823 57
* 14823 133
+ 29276 29277
= 29278 0
+ 70 29274
+ 14823 29277
= 29281 29019
spec 22339 118 22341
refl 29280
law 29284
subst 29282 29274 28981 29283 29285
+ 0 29277
= 29278 29287
spec 59 70 2537
refl 29275
law 29290
subst 29288 29273 70 29289 29291
subst 29279 29280 29138 29286 29292
* 14823 295
+ 29276 22337
= 29294 29295
* 14783 11
* 14783 8
* 14783 0
+ 29298 29299
= 29297 29300
all 29301
spec 80 70 2537
spec 29302 57 29303
spec 29296 118 29304
subst 29272 29275 29138 29293 29305
refl 29148
law 29307
subst 29271 29146 29138 29306 29308
subst 29152 29153 29139 29269 29309
* 29135 0
+ 22337 29255
= 29311 29312
* 29046 0
+ 29299 65
= 29314 29315
all 29316
spec 86 70 2537
spec 29317 29131 29318
spec 29313 15169 29319
subst 29137 29148 29139 29310 29320
subst 29137 29139 29001 29145 29321
* 29132 362
* 29135 624
= 29324 29311
refl 29323
law 29326
subst 29325 362 15169 15220 29327
* 0 624
= 28994 29329
= 28993 0
+ 70 28982
+ 29332 20
+ 14823 29004
+ 29334 0
+ 14823 29033
= 29335 29336
spec 29124 28982 29125
spec 29337 20 29338
= 28993 19701
= 28992 0
* 0 29043
* 8 28
+ 14823 65
= 29343 29344
spec 79 8 28443
spec 29345 14783 29346
= 28992 65
= 2144 0
= 2144 45
spec 15032 20 15033
refl 508
law 29352
subst 29350 412 14783 29351 29353
subst 29349 29046 29043 29054 29354
refl 511
law 29356
subst 29348 508 29043 29355 29357
subst 29341 29342 29332 29347 29358
refl 512
law 29360
subst 29340 511 29332 29359 29361
subst 29331 29333 29132 29339 29362
refl 513
law 29364
subst 29330 512 29132 29363 29365
subst 29130 29323 29133 29328 29366
subst 29130 29133 29001 29322 29367
refl 514
law 29369
subst 29129 513 29001 29368 29370
subst 28997 29002 28991 29128 29371
subst 28996 514 28991 29372 29370
+ 28985 29043
+ 28982 29374
+ 28981 29375
+ 70 29376
+ 20 29377
+ 20 14796
+ 29007 29379
+ 29004 29380
+ 29003 29381
+ 14823 29382
+ 118 29383
= 29384 0
+ 20 29376
+ 70 29386
+ 118 29382
+ 14823 29388
= 29389 29019
= 29388 0
+ 20 29375
+ 28981 29392
+ 118 29381
+ 29003 29394
= 29395 29026
= 29394 0
+ 20 29374
+ 28982 29398
+ 118 29380
+ 29004 29400
= 29401 29033
= 29400 0
+ 28985 29044
+ 118 29379
+ 29007 29405
= 29406 29040
refl 29404
law 29408
subst 29407 29044 28987 29045 29409
+ 118 29040
+ 29007 119
= 29411 29412
spec 19395 28985 19396
spec 29413 29043 29414
subst 29403 29404 28988 29410 29415
refl 29399
law 29417
subst 29402 29398 28988 29416 29418
+ 118 29033
+ 29004 119
= 29420 29421
spec 19395 28982 19396
spec 29422 29374 29423
subst 29397 29399 28989 29419 29424
refl 29393
law 29426
subst 29396 29392 28989 29425 29427
+ 118 29026
+ 29003 119
= 29429 29430
spec 19395 28981 19396
spec 29431 29375 29432
subst 29391 29393 28990 29428 29433
refl 29387
law 29435
subst 29390 29386 28990 29434 29436
+ 118 29019
+ 14823 119
= 29438 29439
spec 19395 70 19396
spec 29440 29376 29441
subst 29385 29387 28991 29437 29442
= 28979 119
= 28978 0
+ 0 1021
+ 57 29446
* 29447 29043
+ 8 9809
+ 57 29449
* 29450 29379
= 29451 0
+ 28981 29157
+ 70 29453
+ 29043 29454
+ 29003 29159
+ 14823 29456
+ 29379 29457
= 29458 0
+ 28985 14783
+ 28982 29460
+ 28981 29461
+ 70 29462
+ 8 29463
+ 29007 14796
+ 29004 29465
+ 29003 29466
+ 14823 29467
+ 20 29468
= 29469 0
+ 8 29462
+ 70 29471
+ 20 29467
+ 14823 29473
= 29474 29019
= 29473 0
+ 8 29461
+ 28981 29477
+ 20 29466
+ 29003 29479
= 29480 29026
= 29479 0
+ 8 29460
+ 28982 29483
+ 20 29465
+ 29004 29485
= 29486 29033
+ 20 29040
+ 29007 28
= 29488 29489
spec 17293 28985 17294
spec 29490 14783 29491
refl 29484
law 29493
subst 29487 29483 29374 29492 29494
+ 20 29033
+ 29004 28
= 29496 29497
spec 17293 28982 17294
spec 29498 29460 29499
subst 29482 29484 29375 29495 29500
refl 29478
law 29502
subst 29481 29477 29375 29501 29503
+ 20 29026
+ 29003 28
= 29505 29506
spec 17293 28981 17294
spec 29507 29461 29508
subst 29476 29478 29376 29504 29509
refl 29472
law 29511
subst 29475 29471 29376 29510 29512
+ 20 29019
+ 14823 28
= 29514 29515
spec 17293 70 17294
spec 29516 29462 29517
subst 29470 29472 29377 29513 29518
+ 14783 29454
+ 8 29520
+ 14796 29457
+ 20 29522
= 29523 28
= 29522 0
+ 14783 29453
+ 70 29526
+ 14796 29456
+ 14823 29528
= 29529 29019
= 29528 0
+ 14783 29157
+ 28981 29532
+ 14796 29159
+ 29003 29534
= 29535 29026
= 29534 0
+ 14783 28985
+ 28982 29538
+ 14796 29007
+ 29004 29540
= 29541 29033
spec 29052 28985 29053
refl 29539
law 29544
subst 29542 29538 29460 29543 29545
+ 14796 29033
+ 29004 14801
= 29547 29548
+ 14880 11
+ 8 14881
= 29550 29551
all 29552
spec 37 14783 2537
spec 29553 28982 29554
spec 29549 28985 29555
subst 29537 29539 29461 29546 29556
refl 29533
law 29558
subst 29536 29532 29461 29557 29559
+ 14796 29026
+ 29003 14801
= 29561 29562
spec 29553 28981 29554
spec 29563 29157 29564
subst 29531 29533 29462 29560 29565
refl 29527
law 29567
subst 29530 29526 29462 29566 29568
+ 14796 29019
+ 14823 14801
= 29570 29571
spec 29553 70 29554
spec 29572 29453 29573
subst 29525 29527 29463 29569 29574
refl 29521
law 29576
subst 29524 29520 29463 29575 29577
+ 29379 0
+ 20 14801
= 29579 29580
spec 10371 14783 10372
spec 29581 29454 29582
subst 29459 29521 29464 29578 29583
subst 29459 29464 29377 29519 29584
* 57 29043
* 29446 29043
+ 29586 29587
* 57 29379
* 29449 29379
+ 29589 29590
= 29591 0
+ 29043 29587
+ 29379 29590
= 29594 29579
= 29590 0
+ 28981 28985
+ 29332 29597
+ 29003 29007
+ 29334 29599
= 29600 0
+ 28982 29597
+ 70 29602
+ 29004 29599
+ 14823 29604
= 29605 29019
+ 29004 29026
+ 29003 29033
= 29607 29608
+ 29089 0
+ 8 29610
= 29092 29611
all 29612
spec 37 28982 2537
spec 29613 28981 29614
spec 29609 28985 29615
refl 29603
law 29617
subst 29606 29602 29453 29616 29618
spec 29337 29597 29338
subst 29601 29603 29454 29619 29620
* 1021 29043
+ 29342 29622
* 8 29379
* 9809 29379
+ 29624 29625
= 29626 0
+ 29332 29622
+ 29334 29625
= 29629 29335
= 29625 0
* 1021 8
* 1021 14783
+ 29632 29633
* 9809 20
* 9809 14796
+ 29635 29636
= 29637 0
+ 28981 29633
+ 29003 29636
= 29640 29026
= 29636 0
* 118 14783
* 0 29643
* 133 14796
* 8 29645
= 29646 65
= 29645 0
* 412 118
* 1209 133
= 29650 12923
refl 29649
law 29652
subst 29651 412 14783 29351 29653
= 0 29650
* 1209 0
* 133 317
= 29656 29657
spec 23762 20 23763
spec 29658 118 29659
subst 29655 29649 29643 29660 29653
subst 29648 29649 29207 29654 29661
subst 29648 29207 28984 29218 29662
refl 29644
law 29664
subst 29647 29643 28984 29663 29665
spec 23747 14783 23748
subst 29642 29644 28985 29666 29667
refl 29639
law 29669
subst 29641 29633 28985 29668 29670
+ 0 29636
= 29637 29672
= 29635 0
* 0 154
* 8 152
= 29676 65
refl 29675
law 29678
subst 29677 154 14775 15034 29679
spec 23747 8 23748
subst 29674 29675 28981 29680 29681
refl 29634
law 29683
subst 29673 29632 28981 29682 29684
subst 29638 29639 29597 29671 29685
* 9809 28
+ 29635 23745
= 29687 29688
* 9822 11
* 9822 8
* 9822 0
+ 29691 29692
= 29690 29693
all 29694
spec 80 1021 2537
spec 29695 8 29696
spec 29689 14783 29697
subst 29631 29634 29597 29686 29698
refl 29628
law 29700
subst 29630 29622 29597 29699 29701
+ 0 29625
= 29626 29703
refl 29623
law 29705
subst 29704 29342 29332 29347 29706
subst 29627 29628 29598 29702 29707
* 29449 0
+ 65 23745
= 29709 29710
spec 85 1021 28469
spec 29711 29043 29712
subst 29596 29623 29598 29708 29713
subst 29596 29598 29454 29621 29714
refl 29593
law 29716
subst 29595 29587 29454 29715 29717
+ 0 29590
= 29591 29719
= 29589 0
+ 224 17193
* 57 14796
+ 10595 29723
= 29724 0
+ 8 17193
+ 20 29723
= 29727 28
spec 62 14783 2537
refl 29726
law 29730
subst 29728 17193 14783 29729 29731
+ 0 29723
= 29724 29733
refl 29722
law 29735
subst 29734 224 8 10609 29736
subst 29725 29726 29043 29732 29737
spec 10784 14783 10785
subst 29721 29722 29043 29738 29739
refl 29588
law 29741
subst 29720 29586 29043 29740 29742
subst 29592 29593 29455 29718 29743
* 29450 0
+ 61 29709
= 29745 29746
spec 10493 29446 10494
spec 29747 29043 29748
subst 29452 29588 29455 29744 29749
subst 29452 29455 29377 29585 29750
* 29447 508
* 29450 2144
= 29753 29745
refl 29752
law 29755
subst 29754 508 29043 29355 29756
* 0 2144
= 28978 29758
= 729 0
+ 29446 57
+ 29449 57
= 29762 0
+ 57 1021
+ 0 29764
spec 19218 1021 19220
+ 1021 57
+ 0 29767
+ 9809 57
+ 8 29769
= 29770 11
+ 0 9809
= 9810 29772
spec 18 1021 2537
spec 29773 57 29774
refl 29768
law 29776
subst 29771 29767 29764 29775 29777
+ 29449 0
+ 8 9810
= 29779 29780
spec 25 1021 19316
spec 29781 57 29782
subst 29763 29768 29765 29778 29783
subst 29763 29765 29447 29766 29784
s 29446
= 0 29762
+ 29446 1
s 29788
+ 29449 1
s 29790
= 29791 199
add0 29446
law 29793
refl 29789
law 29795
subst 29792 29788 29446 29794 29796
addS 29446 1
law 29798
subst 29763 29789 29786 29797 29799
refl 29761
law 29801
subst 29787 29761 29786 29800 29802
= 729 199
= 631 0
* 15169 0
* 15171 8
= 29807 0
+ 61 317
+ 224 2153
= 29810 0
+ 0 317
+ 8 2153
= 29813 11
refl 29812
law 29815
subst 29814 317 1021 23751 29816
+ 0 2153
= 29810 29818
refl 29809
law 29820
subst 29819 61 0 19243 29821
subst 29811 29812 29446 29817 29822
spec 15191 0 15192
subst 29808 29809 29446 29823 29824
= 631 70
refl 367
law 29827
subst 29826 362 15169 15220 29828
subst 29805 29806 29446 29825 29829
refl 507
law 29831
subst 29804 367 29446 29830 29832
subst 29760 29786 29761 29803 29833
subst 29760 29761 29447 29785 29834
refl 509
law 29836
subst 29759 507 29447 29835 29837
subst 29445 29752 29448 29757 29838
subst 29445 29448 29377 29751 29839
refl 510
law 29841
subst 29444 509 29377 29840 29842
subst 28980 29378 28991 29443 29843
subst 28980 28991 514 29373 29844
gen 29845
gen 29846
gen 29847
gen 29848
mp 519 28977 29849
intro 29850
imp 486 27791
all 29852
imp 29853 95
all 29854
imp 29855 95
imp 210 29856
all 29857
spec 29857 0 2537
mp 98 29859 21944
intro 29860
imp 366 27791
all 29862
imp 29863 95
all 29864
imp 29865 95
imp 442 29866
imp 29857 29867
all 29868
= 10 1
imp 29870 95
all 29871
imp 29872 95
imp 29873 497
all 29874
imp 29875 95
all 29876
imp 29877 95
imp 103 29878
ind 29857
s 12076
* 29881 0
* 244 1
s 29883
= 29882 29884
imp 29885 95
all 29886
imp 29887 95
imp 29873 29888
all 29889
spec 29876 1 2537
spec 187 0 2537
imp 103 192
imp 242 29893
= 728 20
imp 29895 95
all 29896
imp 29897 95
imp 114 12227
imp 29898 29899
all 29900
spec 131 199 2537
spec 29901 1 29902
spec 29894 0 29903
mp 29873 29904 2537
mp 103 29905 12293
mp 186 29892 29906
intro 29907
dne 29908
intro 29909
gen 29910
mp 29890 29891 29911
intro 29912
intro 29913
mp 29879 29880 29914
spec 27021 8 27022
mp 108 29916 27024
mp 442 29917 2537
mp 210 2537 29918
* 26499 20
s 29920
= 27801 29921
imp 29922 95
all 29923
imp 29924 95
imp 12466 29925
all 29926
imp 29927 95
all 29928
imp 29929 95
* 447 8
= 29931 27984
imp 29932 95
all 29933
imp 29934 95
imp 29935 95
all 29936
* 577 8
= 29938 27995
imp 29939 95
all 29940
imp 29941 95
imp 29942 95
all 29943
imp 29944 95
imp 2176 29945
imp 9860 29946
imp 26497 29947
imp 2076 29948
imp 12066 26547
imp 308 29950
all 29951
* 748 8
s 28020
= 29953 29954
imp 29955 95
all 29956
imp 29957 95
imp 29958 95
all 29959
imp 29960 95
imp 442 29961
imp 26628 29962
imp 29952 29963
imp 26543 29964
all 29965
= 295 582
imp 29967 95
all 29968
imp 29969 95
= 65 753
imp 29971 95
all 29972
imp 29973 95
imp 427 29974
imp 308 29975
all 29976
* 781 8
* 25783 0
s 29979
= 29978 29980
imp 29981 95
all 29982
imp 29983 95
imp 29984 95
all 29985
imp 29986 95
imp 442 29987
imp 438 29988
imp 29977 29989
imp 29970 29990
all 29991
all 29992
spec 463 118 2537
spec 29993 20 29994
spec 29966 20 29995
spec 29949 8 29996
mp 423 29997 2537
mp 434 29998 2537
mp 14831 29999 14859
mp 803 30000 2537
* 28124 20
s 30002
= 28152 30003
imp 30004 95
all 30005
imp 30006 95
imp 12481 30007
all 30008
imp 30009 95
all 30010
imp 30011 95
= 10 852
imp 30013 95
all 30014
imp 30015 95
* 26772 0
* 26803 20
s 30018
= 30017 30019
imp 30020 95
all 30021
imp 30022 95
imp 30016 30023
all 30024
imp 30025 95
all 30026
imp 30027 95
* 133 30003
+ 30029 20
* 28124 30030
s 30031
= 28152 30032
imp 30033 95
all 30034
imp 30035 95
imp 12481 30036
all 30037
* 20 27984
+ 30039 0
spec 30026 30040 2537
* 781 0
= 30042 8
imp 30043 95
all 30044
imp 30045 95
s 28229
* 27850 30047
* 118 30047
+ 30049 8
* 26499 30050
s 30051
= 0 30032
* 28124 0
s 30054
* 133 30055
+ 30056 0
* 28124 30057
s 30058
* 28126 30055
= 30059 30060
* 26803 0
s 30062
* 8 30063
+ 30064 0
* 26803 30065
s 30066
* 26803 8
s 30068
* 30069 30063
= 30067 30070
all 30071
spec 474 26499 2537
spec 30072 118 30073
spec 30061 8 30074
refl 30052
law 30076
subst 30053 30052 30048 30075 30077
imp 11536 95
* 28126 30003
= 28152 30080
imp 30081 95
all 30082
imp 30083 95
* 26803 258
s 30085
= 30042 30086
imp 30087 95
all 30088
imp 30089 95
* 30086 8
= 30042 30091
imp 30092 95
all 30093
imp 30094 95
imp 30090 30095
= 28076 20
imp 30097 95
all 30098
imp 30099 95
= 28076 75
imp 30101 95
all 30102
imp 30103 95
imp 30100 30104
all 30105
* 199 575
s 30107
spec 328 30108 2537
spec 30106 27850 30109
spec 30096 30047 30110
= 30017 30086
imp 30112 95
all 30113
imp 30114 95
imp 11591 30115
spec 30116 0 2537
spec 215 133 27744
spec 331 0 2537
spec 330 133 30119
mp 12481 30120 2537
mp 25926 30118 30121
mp 30079 30122 2537
mp 2152 30117 30123
mp 28156 30111 30124
mp 30084 2537 30125
intro 30126
* 26803 118
s 30128
* 30086 30129
= 30017 30130
imp 30131 95
all 30132
imp 30133 95
subst 12355 0 133 2537 12357
* 852 753
s 30136
* 30137 0
= 30138 8
imp 30139 95
all 30140
imp 30141 95
* 30047 27850
= 0 30080
* 28126 0
* 0 28126
= 30145 30146
spec 72 27850 2537
spec 30147 30047 30148
refl 30048
law 30150
subst 30144 30048 30143 30149 30151
* 25753 0
= 30153 30003
imp 30154 95
all 30155
imp 30156 95
= 30138 30129
imp 30158 95
all 30159
imp 30160 95
* 30129 8
= 30138 30162
imp 30163 95
all 30164
imp 30165 95
imp 30161 30166
* 1458 786
s 30168
* 30169 0
= 30170 20
imp 30171 95
all 30172
imp 30173 95
= 30170 75
imp 30175 95
all 30176
imp 30177 95
imp 30174 30178
all 30179
spec 328 25724 2537
spec 30180 30047 30181
spec 30167 27850 30182
* 25724 20
= 30184 30047
spec 30155 20 2537
mp 30185 30186 2537
intro 30187
mp 30157 30183 30188
subst 30142 30143 30048 30152 30189
subst 30134 133 0 30135 30190
mp 30084 2537 30191
intro 30192
mp 30079 30127 30193
intro 30194
dne 30195
subst 30046 30048 30052 30078 30196
intro 30197
gen 30198
mp 30038 30041 30199
intro 30200
mp 30028 2537 30201
intro 30202
gen 30203
mp 29934 2537 30204
intro 30205
dne 30206
mp 30012 2537 30207
intro 30208
gen 30209
mp 29937 30001 30210
intro 30211
dne 30212
mp 29930 2537 30213
intro 30214
gen 30215
mp 29855 29919 30216
intro 30217
dne 30218
intro 30219
intro 30220
gen 30221
mp 29869 29915 30222
mp 29858 29861 30223
intro 30224
intro 30225
gen 30226
gen 30227
mp 506 29851 30228
intro 30229
* 20 14988
+ 30231 8
* 118 30232
s 30233
= 30234 0
* 20 20
* 8 30236
* 0 30237
+ 30238 17142
+ 57 30239
* 14843 14988
= 0 30241
= 30241 0
+ 57 14823
+ 57 10632
* 30244 30245
+ 57 14783
* 30247 15022
= 30248 0
+ 30238 14823
+ 30245 30250
* 8 28984
+ 30252 14783
+ 15022 30253
= 30254 0
+ 10632 30250
+ 57 30256
+ 14775 30253
+ 57 30258
= 30259 295
+ 30252 0
+ 14775 30261
+ 30252 17144
= 30262 30263
+ 14793 11
+ 8 15026
= 30265 30266
all 30267
spec 37 10632 2537
spec 30268 30238 30269
spec 30264 14823 30270
refl 30257
law 30272
subst 30260 30256 30239 30271 30273
+ 15022 0
+ 57 17144
= 30275 30276
spec 10543 10632 10544
spec 30277 30250 30278
subst 30255 30257 30240 30274 30279
* 57 30245
* 14823 30245
+ 30281 30282
* 57 15022
* 14783 15022
+ 30284 30285
= 30286 0
+ 30245 30282
+ 15022 30285
= 30289 30275
= 30285 0
+ 14823 30238
spec 17161 30238 17162
* 14823 10632
+ 29276 30294
* 14783 57
* 14783 14775
+ 30296 30297
= 30298 0
+ 14823 30294
+ 14783 30297
= 30301 14784
= 30297 0
* 0 30236
* 8 30304
* 8 28983
* 20 30306
= 30307 0
* 70 30236
spec 22339 30236 22341
* 65 30236
* 75 28983
* 0 28983
= 30312 30313
refl 30311
law 30315
subst 30314 65 70 22356 30316
= 0 30312
spec 90 30236 22381
subst 30318 30311 30305 30319 30316
subst 30308 30311 30309 30317 30320
subst 30308 30309 30238 30310 30321
* 20 10632
* 8 30323
* 118 14775
* 20 30325
= 30326 76
= 30325 0
* 10632 20
* 14775 0
* 8 317
= 30330 30331
spec 91 20 22340
spec 30332 20 30333
* 76 20
* 154 118
= 30336 1021
refl 30335
law 30338
subst 30337 76 10632 14935 30339
= 0 30336
spec 29215 0 29216
spec 22378 20 30342
subst 30341 30335 30323 30343 30339
subst 30328 30335 30329 30340 30344
subst 30328 30329 30304 30334 30345
refl 30324
law 30347
subst 30327 30323 30304 30346 30348
* 20 317
= 29299 30350
spec 22379 20 22380
spec 30351 10632 30352
subst 30303 30324 30305 30349 30353
subst 30303 30305 30238 30322 30354
refl 30300
law 30356
subst 30302 30294 30238 30355 30357
+ 0 30297
= 30298 30359
spec 59 14823 2537
refl 30295
law 30362
subst 30360 29276 14823 30361 30363
subst 30299 30300 30292 30358 30364
* 14783 295
+ 30296 29299
= 30366 30367
* 14796 11
* 14796 8
+ 30370 29212
= 30369 30371
all 30372
spec 80 14823 2537
spec 30373 57 30374
spec 30368 10632 30375
subst 30291 30295 30292 30365 30376
subst 30291 30292 30250 30293 30377
refl 30288
law 30379
subst 30290 30282 30250 30378 30380
+ 0 30285
= 30286 30382
= 30284 0
* 57 10632
+ 16648 30385
* 57 14775
+ 16648 30387
= 30388 0
+ 57 30385
+ 57 30387
= 30391 295
spec 62 10632 2537
refl 30390
law 30394
subst 30392 30385 10632 30393 30395
+ 0 30387
= 30388 30397
refl 30386
law 30399
subst 30398 16648 57 19249 30400
subst 30389 30390 30245 30396 30401
spec 19254 10632 19255
subst 30384 30386 30245 30402 30403
refl 30283
law 30405
subst 30383 30281 30245 30404 30406
subst 30287 30288 30251 30381 30407
* 30247 0
+ 61 29299
= 30409 30410
spec 10493 14823 10494
spec 30411 30245 30412
subst 30249 30283 30251 30408 30413
subst 30249 30251 30240 30280 30414
* 30244 465
* 30247 14988
= 30417 30409
= 14988 0
+ 10632 57
+ 0 14775
= 17144 30421
spec 18 10632 2537
spec 30422 57 30423
= 0 15025
= 15025 0
+ 10632 1
s 30427
= 15044 199
add0 10632
law 30430
refl 30428
law 30432
subst 30429 30427 10632 30431 30433
addS 10632 1
law 30435
subst 30426 30428 14824 30434 30436
refl 30420
law 30438
subst 30425 30420 14824 30437 30439
= 14988 199
refl 465
law 30442
subst 30441 76 10632 14935 30443
subst 30419 14824 30420 30440 30444
subst 30419 30420 30245 30424 30445
refl 30416
law 30447
subst 30418 465 30245 30446 30448
* 0 14988
= 30241 30450
= 14843 0
+ 14823 57
spec 17161 57 17162
s 14823
+ 14783 57
= 0 30456
= 30456 0
+ 14823 1
s 30459
+ 14783 1
s 30461
= 30462 199
add0 14823
law 30464
refl 30460
law 30466
subst 30463 30459 14823 30465 30467
addS 14823 1
law 30469
subst 30458 30460 30455 30468 30470
refl 30453
law 30472
subst 30457 30453 30455 30471 30473
= 14843 199
refl 470
law 30476
subst 30475 75 14823 14904 30477
subst 30452 30455 30453 30474 30478
subst 30452 30453 30244 30454 30479
refl 471
law 30481
subst 30451 470 30244 30480 30482
subst 30243 30416 30246 30449 30483
subst 30243 30246 30240 30415 30484
subst 30242 471 30240 30485 30482
+ 30239 57
+ 14775 14783
+ 30252 30488
+ 30489 57
= 30490 0
+ 57 17142
+ 30238 30492
+ 30252 295
+ 57 30261
= 30494 30495
* 20 29006
+ 30497 11
+ 30497 0
+ 8 30499
= 30498 30500
all 30501
spec 37 30238 2537
spec 30502 57 30503
spec 30496 17142 30504
+ 17142 57
+ 30238 30506
+ 30488 57
+ 30252 30508
= 30509 30261
= 30508 0
+ 10632 30244
+ 14775 295
= 30513 30276
spec 30268 57 30269
spec 30514 14823 30515
+ 10632 30453
+ 14775 30456
= 30518 17144
refl 30517
law 30520
subst 30519 30453 30244 30454 30521
+ 30488 0
= 30523 17146
+ 14793 8
+ 30525 0
= 30526 30265
all 30527
spec 26 10632 2537
spec 30528 14823 30529
spec 30524 57 30530
subst 30511 30517 30512 30522 30531
subst 30511 30512 30492 30516 30532
refl 30507
law 30534
subst 30510 30506 30492 30533 30535
+ 30489 0
+ 30252 30523
= 30537 30538
+ 30497 8
+ 30540 0
= 30541 30498
all 30542
spec 26 30238 2537
spec 30543 17142 30544
spec 30539 57 30545
subst 30491 30507 30493 30536 30546
subst 30491 30493 30240 30505 30547
s 30239
= 0 30490
+ 30239 1
s 30551
+ 30489 1
s 30553
= 30554 199
add0 30239
law 30556
refl 30552
law 30558
subst 30555 30551 30239 30557 30559
addS 30239 1
law 30561
subst 30491 30552 30549 30560 30562
refl 30487
law 30564
subst 30550 30487 30549 30563 30565
= 30234 199
= 30233 0
* 0 14823
+ 30569 8
+ 0 30570
* 20 30571
* 8 14783
+ 30573 20
+ 8 30574
* 118 30575
= 30576 0
* 20 30570
+ 76 30578
* 118 30574
+ 154 30580
= 30581 0
+ 10632 30578
+ 14775 30580
= 30584 17144
= 30580 0
* 20 30569
+ 30587 75
* 118 30573
+ 30589 412
= 30590 0
+ 30238 75
+ 30252 412
= 30593 30261
refl 30592
law 30595
subst 30594 75 14823 14904 30596
= 30590 17253
= 30589 0
* 20 14823
* 0 30600
* 8 29643
= 30602 65
= 29643 0
* 14823 20
spec 30351 20 30352
* 75 20
= 29649 1021
refl 30607
law 30609
subst 30608 75 14823 14904 30610
= 0 29649
* 412 0
* 118 76
= 30613 30614
spec 29215 8 29216
spec 30615 20 30616
subst 30612 30607 30600 30617 30610
subst 30604 30607 30605 30611 30618
subst 30604 30605 30237 30606 30619
refl 30601
law 30621
subst 30603 30600 30237 30620 30622
* 10632 14823
spec 30332 14823 30333
* 76 14823
* 154 14783
= 30627 28982
refl 30626
law 30629
subst 30628 76 10632 14935 30630
= 0 30627
spec 22378 14823 30342
subst 30632 30626 30587 30633 30630
subst 30599 30626 30624 30631 30634
subst 30599 30624 30601 30625 30635
subst 30599 30601 30238 30623 30636
refl 30588
law 30638
subst 30598 30587 30238 30637 30639
subst 30591 30592 30250 30597 30640
+ 30573 0
* 118 30642
+ 30589 317
= 30643 30644
spec 17265 30569 17266
spec 30645 8 30646
subst 30586 30588 30250 30641 30647
refl 30583
law 30649
subst 30585 30578 30250 30648 30650
+ 0 30580
= 30581 30652
refl 30579
law 30654
subst 30653 76 10632 14935 30655
subst 30582 30583 30256 30651 30656
spec 17281 30570 17282
subst 30577 30579 30256 30657 30658
subst 30577 30256 30239 30271 30659
= 30233 317
= 30232 0
+ 30570 0
+ 30574 8
= 30664 0
+ 30569 16
+ 30573 11
+ 8 30642
= 30667 30668
* 20 14796
+ 30670 11
+ 30670 0
+ 8 30672
= 30671 30673
all 30674
spec 37 30569 2537
spec 30675 0 30676
spec 30669 8 30677
+ 30569 11
+ 30573 21
= 30680 30642
refl 30679
law 30682
subst 30681 11 16 17302 30683
+ 30574 0
+ 30573 28
= 30685 30686
+ 30670 8
+ 30688 0
= 30689 30671
all 30690
spec 26 30569 2537
spec 30691 8 30692
spec 30687 0 30693
subst 30665 30679 30666 30684 30694
subst 30665 30666 30571 30678 30695
= 30232 16
= 30231 0
* 8 30245
* 20 15022
= 30700 0
+ 8 30569
spec 17300 30569 17301
* 8 10632
+ 28393 30704
* 20 14775
+ 28396 30706
= 30707 0
+ 8 30704
+ 20 30706
= 30710 28
= 30706 0
* 70 20
spec 22339 20 22341
* 65 20
* 75 118
= 30716 1021
refl 30715
law 30718
subst 30717 65 70 22356 30719
= 0 30716
spec 90 20 22381
subst 30721 30715 30704 30722 30719
subst 30712 30715 30713 30720 30723
subst 30712 30713 30569 30714 30724
refl 30709
law 30726
subst 30711 30704 30569 30725 30727
+ 0 30706
= 30707 30729
refl 30705
law 30731
subst 30730 28393 8 23585 30732
subst 30708 30709 30702 30728 30733
spec 28422 10632 28423
subst 30701 30705 30702 30734 30735
subst 30701 30702 30570 30703 30736
= 30231 76
refl 466
law 30739
subst 30738 465 30245 30446 30740
subst 30698 30699 30570 30737 30741
refl 467
law 30743
subst 30697 466 30570 30742 30744
subst 30662 30663 30571 30696 30745
refl 468
law 30747
subst 30661 467 30571 30746 30748
subst 30568 30572 30239 30660 30749
refl 469
law 30751
subst 30567 468 30239 30750 30752
subst 30235 30549 30487 30566 30753
subst 30235 30487 30240 30548 30754
subst 30235 30240 471 30486 30755
gen 30756
gen 30757
gen 30758
mp 475 30230 30759
intro 30760
* 25100 8
* 25724 0
s 30763
= 30762 30764
imp 30765 95
all 30766
imp 30767 95
imp 30768 95
all 30769
imp 30770 95
= 64 258
imp 30772 95
all 30773
spec 26496 199 2537
spec 299 0 2537
mp 299 30775 30776
= 119 133
imp 30778 95
all 30779
imp 30780 95
imp 698 192
imp 11767 30782
spec 29901 20 29902
spec 30783 118 30784
+ 199 8
= 30786 20
spec 484 8 2537
+ 9 20
= 30789 0
+ 57 16
+ 174 8
= 0 30792
= 30792 0
+ 9090 8
= 30795 0
+ 57 21
= 30797 295
refl 10541
law 30799
subst 30798 11 16 17302 30800
+ 9090 0
+ 57 28
= 30802 30803
spec 10543 8 10544
spec 30804 0 30805
subst 30796 10541 30791 30801 30806
= 30792 16
= 174 0
spec 17300 57 17301
= 0 23180
= 23180 0
= 23185 199
add0 8
law 30814
refl 19803
law 30816
subst 30813 19802 8 30815 30817
addS 8 1
law 30819
subst 30812 19803 9 30818 30820
refl 19196
law 30822
subst 30811 19196 9 30821 30823
subst 30809 19196 10489 30810 30824
refl 10
law 30826
subst 30808 9 10489 30825 30827
subst 30794 10540 30791 30807 30828
subst 30793 10 30791 30829 30827
+ 295 8
spec 10542 8 19225
= 30789 45
refl 30786
law 30834
subst 30833 199 295 19814 30835
subst 30790 30831 30791 30832 30836
subst 30790 30791 10 30830 30837
subst 30790 10 20 2537 30838
mp 30787 30788 30839
intro 30840
mp 486 30785 30841
mp 30781 30842 2537
mp 2176 30777 30843
* 26650 8
s 30153
= 30845 30846
imp 30847 95
all 30848
imp 30849 95
imp 30850 95
all 30851
imp 30852 95
* 25100 0
* 25099 25099
* 25099 30855
s 30856
= 30854 30857
imp 30858 95
all 30859
= 295 25099
imp 30861 95
all 30862
imp 30863 95
spec 410 443 2537
= 295 631
imp 30866 95
all 30867
imp 30868 95
imp 308 30869
imp 12010 30870
spec 315 174 2537
spec 30871 258 30872
mp 12006 30873 27963
mp 26543 30874 2537
mp 30864 30865 30875
* 626 753
s 30877
* 30878 8
s 30138
= 30879 30880
imp 30881 95
all 30882
imp 30883 95
imp 30884 95
all 30885
imp 30886 95
* 624 26649
* 14950 30888
+ 30889 8
* 26650 30890
= 30891 30846
imp 30892 95
all 30893
imp 30894 95
* 362 25099
* 4690 30896
+ 30897 0
spec 30885 30898 2537
* 25100 30898
* 25724 30897
s 30901
= 30900 30902
spec 30893 30897 2537
= 30891 0
* 25100 30897
+ 30906 30854
* 26650 30889
+ 30908 30845
= 30909 0
+ 30906 30857
* 26649 26649
* 26649 30912
s 30913
+ 30908 30914
= 30915 0
* 576 30897
s 30917
+ 30906 30918
* 25662 30889
s 30920
+ 30908 30921
= 30922 0
+ 25100 576
* 30924 30897
s 30925
+ 26650 25662
* 30927 30889
s 30928
* 0 30889
s 30930
= 30929 30931
= 0 25753
= 25753 0
+ 362 174
* 30935 575
s 30936
+ 624 362
* 30938 582
s 30939
= 30940 0
+ 25099 576
s 30942
= 0 30927
+ 26650 0
+ 26649 0
s 30946
= 30945 30947
spec 14 25099 2537
spec 30948 576 30949
refl 30924
law 30951
subst 30944 30924 30943 30950 30952
= 30940 199
* 30938 0
+ 634 367
= 30955 30956
+ 626 8
* 30958 0
+ 27241 65
= 30959 30960
all 30961
spec 86 362 2537
spec 30962 174 30963
spec 30957 575 30964
refl 30937
law 30966
subst 30954 30936 30942 30965 30967
subst 30941 30943 30924 30953 30968
s 13778
= 25753 30970
+ 362 20
s 30972
= 0 30938
addS 362 20
law 30975
refl 30935
law 30977
subst 30974 30935 30973 30976 30978
= 626 199
+ 624 118
= 0 30981
refl 30972
law 30983
subst 30982 30972 133 2537 30984
refl 624
law 30986
subst 30980 133 30972 30985 30987
subst 28559 30973 30935 30979 30988
refl 25724
law 30990
subst 30971 624 30935 30989 30991
subst 30934 30937 30924 30969 30992
subst 30933 25724 30924 30993 30991
refl 30926
law 30995
subst 30932 30924 25724 30994 30996
+ 30906 30917
s 30998
+ 30908 30920
s 31000
= 31001 199
= 0 30928
* 30927 0
* 26650 0
* 25662 0
+ 31005 31006
= 31004 31007
+ 30878 8
* 31009 0
* 30878 0
+ 31011 65
= 31010 31012
all 31013
spec 86 25100 2537
spec 31014 576 31015
spec 31008 30897 31016
refl 30925
law 31018
subst 31003 30925 30998 31017 31019
refl 30999
law 31021
subst 31002 30998 30925 31020 31022
addS 30906 30917
law 31024
subst 30923 30999 30926 31023 31025
subst 30923 30926 30902 30997 31026
+ 30908 199
= 30915 31028
= 0 30920
= 30920 0
* 174 4690
* 575 30896
* 31032 31033
* 582 30888
* 0 31035
= 31036 30913
* 362 14950
= 0 31038
= 31038 0
* 362 12088
* 362 20
* 624 31042
= 31043 634
refl 31041
law 31045
subst 31044 12088 575 2537 31046
+ 30573 14775
+ 14823 31048
+ 8 31049
= 0 31043
= 31043 0
+ 8 14823
* 15169 31053
* 15171 28986
= 31055 0
+ 31053 31048
+ 28986 0
+ 20 14784
= 31058 31059
spec 10371 14823 10372
spec 31060 31048 31061
* 57 31053
* 118 31053
+ 31063 31064
* 57 28986
* 133 28986
+ 31066 31067
= 31068 0
+ 31053 31064
+ 28986 31067
= 31071 31058
= 31067 0
+ 14775 30573
spec 15028 30573 15029
* 118 14823
+ 154 31076
* 133 14783
+ 152 31078
= 31079 0
+ 14775 31076
+ 14793 31078
= 31082 15026
= 31078 0
* 8 412
* 20 1209
= 31086 76
refl 31085
law 31088
subst 31087 412 14783 29351 31089
* 14775 20
* 14793 0
* 20 11572
= 31092 31093
spec 22379 118 22380
spec 31094 20 31095
* 154 20
* 152 118
= 31098 1021
refl 31097
law 31100
subst 31099 154 14775 15034 31101
= 0 31098
* 152 0
* 133 76
= 31104 31105
spec 23762 8 23763
spec 31106 20 31107
subst 31103 31097 31076 31108 31101
subst 31084 31097 31091 31102 31109
subst 31084 31091 31085 31096 31110
subst 31084 31085 30573 31090 31111
refl 31081
law 31113
subst 31083 31076 30573 31112 31114
+ 0 31078
= 31079 31116
refl 31077
law 31118
subst 31117 154 14775 15034 31119
subst 31080 31081 31074 31115 31120
* 133 28
+ 152 11572
= 31122 31123
* 258 11
+ 11806 11607
= 31125 31126
all 31127
spec 80 118 2537
spec 31128 8 31129
spec 31124 14823 31130
subst 31073 31077 31074 31121 31131
subst 31073 31074 31048 31075 31132
refl 31070
law 31134
subst 31072 31064 31048 31133 31135
+ 0 31067
= 31068 31137
= 31066 0
+ 224 17191
+ 10595 17193
= 31141 0
+ 8 17191
+ 20 17193
= 31144 28
refl 31143
law 31146
subst 31145 17191 14823 17199 31147
= 31141 17203
refl 31140
law 31150
subst 31149 224 8 10609 31151
subst 31142 31143 31053 31148 31152
spec 10784 14823 10785
subst 31139 31140 31053 31153 31154
refl 31065
law 31156
subst 31138 31063 31053 31155 31157
subst 31069 31070 31057 31136 31158
spec 15191 31053 15192
subst 31056 31065 31057 31159 31160
subst 31056 31057 31050 31062 31161
* 15169 12088
* 15171 31042
= 31164 15189
= 31042 0
* 9090 8
* 15169 20
= 31168 0
+ 224 75
+ 10595 412
= 31171 0
+ 8 75
+ 20 412
= 31174 28
refl 31173
law 31176
subst 31175 75 14823 14904 31177
= 31171 17253
refl 31170
law 31180
subst 31179 224 8 10609 31181
subst 31172 31173 31053 31178 31182
= 29806 29809
spec 10493 20 10494
spec 31184 8 31185
subst 31169 31170 31053 31183 31186
= 31042 10632
refl 12088
law 31189
subst 31188 174 9090 23198 31190
subst 31166 31167 31053 31187 31191
refl 31163
law 31193
subst 31165 12088 31053 31192 31194
* 0 31042
= 31043 31196
subst 31197 362 15169 15220 31046
subst 31052 31163 31054 31195 31198
subst 31052 31054 31050 31162 31199
subst 31051 31041 31050 31200 31046
* 9090 15166
+ 20 14793
* 15169 31203
= 31204 0
+ 14823 30573
+ 15166 31206
+ 14783 30670
+ 31203 31208
= 31209 0
+ 14775 31206
+ 8 31211
+ 14793 31208
+ 20 31213
= 31214 28
= 31213 0
+ 14823 31074
+ 14793 30670
+ 14783 31218
= 31219 14784
refl 31217
law 31221
subst 31220 31074 31048 31075 31222
+ 14793 14784
+ 14783 15026
= 31224 31225
+ 860 11
+ 860 0
+ 8 31228
= 31227 31229
all 31230
spec 37 14775 2537
spec 31231 14823 31232
spec 31226 30573 31233
subst 31216 31217 31049 31223 31234
refl 31212
law 31236
subst 31215 31211 31049 31235 31237
+ 31203 0
+ 20 15026
= 31239 31240
spec 10371 14775 10372
spec 31241 31206 31242
subst 31210 31212 31050 31238 31243
* 57 15166
* 20 15166
+ 31245 31246
* 57 31203
* 118 31203
+ 31248 31249
= 31250 0
+ 15166 31246
+ 31203 31249
= 31253 31239
= 31249 0
+ 75 30706
* 118 14793
+ 412 31257
= 31258 0
+ 14823 30706
+ 14783 31257
= 31261 14784
= 31257 0
* 14823 118
spec 30351 118 30352
* 412 133
= 31266 12923
refl 30716
law 31268
subst 31267 75 14823 14904 31269
= 0 31266
spec 30615 118 30616
subst 31271 30716 30706 31272 31269
subst 31263 30716 31264 31270 31273
subst 31263 31264 30573 31265 31274
refl 31260
law 31276
subst 31262 30706 30573 31275 31277
+ 0 31257
= 31258 31279
refl 31256
law 31281
subst 31280 75 14823 14904 31282
subst 31259 31260 31206 31278 31283
spec 17261 14775 17267
subst 31255 31256 31206 31284 31285
refl 31252
law 31287
subst 31254 31246 31206 31286 31288
+ 0 31249
= 31250 31290
= 31248 0
+ 224 30387
* 57 14793
+ 10595 31294
= 31295 0
+ 8 30387
+ 20 31294
= 31298 28
spec 62 14775 2537
refl 31297
law 31301
subst 31299 30387 14775 31300 31302
+ 0 31294
= 31295 31304
refl 31293
law 31306
subst 31305 224 8 10609 31307
subst 31296 31297 15166 31303 31308
spec 10784 14775 10785
subst 31292 31293 15166 31309 31310
refl 31247
law 31312
subst 31291 31245 15166 31311 31313
subst 31251 31252 31207 31289 31314
spec 31184 15166 31185
subst 31205 31247 31207 31315 31316
subst 31205 31207 31050 31244 31317
* 9090 4690
* 15169 14950
= 31320 29806
refl 31319
law 31322
subst 31321 4690 15166 15224 31323
* 0 14950
= 31038 31325
refl 31032
law 31327
subst 31326 174 9090 23198 31328
subst 31040 31319 31202 31324 31329
subst 31040 31202 31050 31318 31330
subst 31040 31050 31041 31201 31331
subst 31040 31041 25099 31047 31332
subst 31039 31032 25099 31333 31328
* 26649 0
= 31335 30913
= 0 31035
= 31035 0
* 575 362
* 31339 25099
* 582 624
* 31341 26649
* 0 26649
= 31342 31343
spec 22347 362 22348
refl 31340
law 31346
subst 31344 31339 25099 31345 31347
= 0 31342
* 31341 0
* 582 634
= 31350 31351
spec 22419 362 22420
spec 31352 25099 31353
subst 31349 31340 31033 31354 31347
subst 31338 31340 30855 31348 31355
refl 31033
law 31357
subst 31337 31033 30855 31356 31358
refl 30856
law 31360
subst 31336 30855 31033 31359 31361
subst 31037 25099 31032 31334 31362
* 14950 0
* 25662 31364
* 31038 22346
= 31365 31366
* 25708 65
* 753 0
* 631 31369
= 31368 31370
all 31371
* 24102 65
* 994 76
= 31373 31374
all 31375
all 31376
spec 418 174 2537
spec 31377 575 31378
spec 31372 4690 31379
spec 31367 30896 31380
subst 31031 31034 30856 31363 31381
refl 30917
law 31383
subst 31030 30917 30856 31382 31384
refl 30911
law 31386
subst 31029 30856 30917 31385 31387
subst 30916 30919 30902 31027 31388
+ 30908 0
= 30909 31390
refl 30907
law 31392
subst 31391 30854 30857 2537 31393
subst 30910 30911 30902 31389 31394
+ 30889 0
* 26650 31396
+ 30908 31005
= 31397 31398
* 30878 11
+ 30879 31011
= 31400 31401
all 31402
spec 80 25100 2537
spec 31403 30897 31404
spec 31399 0 31405
subst 30905 30907 30902 31395 31406
mp 30903 30904 31407
intro 31408
mp 30895 30899 31409
intro 31410
mp 30887 2537 31411
intro 31412
gen 31413
mp 30860 30876 31414
intro 31415
dne 31416
mp 30853 2537 31417
intro 31418
gen 31419
mp 30774 30844 31420
intro 31421
dne 31422
mp 30771 2537 31423
intro 31424
gen 31425
mp 441 2537 31426
intro 31427
dne 31428
intro 31429
intro 31430
intro 31431
intro 31432
gen 31433
gen 31434
gen 31435
gen 31436
mp 464 30761 31437
intro 31438
* 1209 75
= 31440 0
* 118 89
* 118 75
* 133 31443
= 31444 0
* 118 22338
* 152 154
= 0 31447
spec 31106 76 31107
refl 414
law 31450
subst 31448 414 31446 31449 31451
= 31444 11572
= 31443 0
* 20 154
= 0 31455
= 31455 0
= 31455 76
refl 22338
law 31459
subst 31458 76 10632 14935 31460
subst 31457 30704 30569 30725 31461
subst 31456 22338 30569 31462 31460
* 20 70
= 31076 0
* 0 75
= 31085 65
refl 31466
law 31468
subst 31467 75 14823 14904 31469
* 10632 8
spec 30332 8 30333
* 76 8
= 31097 10632
refl 31473
law 31475
subst 31474 76 10632 14935 31476
= 0 31097
spec 22378 8 30342
subst 31478 31473 31464 31479 31476
subst 31465 31473 31471 31477 31480
subst 31465 31471 31466 31472 31481
subst 31465 31466 30569 31470 31482
= 31443 317
refl 89
law 31485
subst 31484 65 70 22356 31486
subst 31454 31464 30569 31483 31487
subst 31454 30569 22338 31463 31488
refl 31442
law 31490
subst 31453 89 22338 31489 31491
subst 31445 31446 414 31452 31492
spec 29658 65 29659
subst 31441 31442 414 31493 31494
gen 31495
gen 31496
gen 31497
gen 31498
mp 419 31439 31499
intro 31500
* 20 30236
s 31502
= 12091 31503
imp 31504 95
all 31505
imp 31506 95
s 65
* 9 31508
= 31509 405
spec 31505 31508 2537
s 70
* 199 31512
* 0 0
* 0 31514
s 31515
= 31513 31516
* 9 8
s 31518
* 25343 31519
= 31520 0
+ 31514 31515
+ 31514 31522
+ 31514 31523
+ 0 31524
+ 0 31525
+ 0 31526
+ 57 31527
+ 57 31528
* 199 5889
s 31530
* 9 1870
s 31532
= 0 31533
= 31533 0
+ 31528 57
+ 403 404
+ 403 31537
+ 403 31538
+ 8 31539
+ 8 31540
+ 8 31541
+ 57 31542
+ 31543 57
= 31544 0
+ 31527 57
+ 57 31546
+ 31542 57
+ 57 31548
= 31549 295
= 31548 0
+ 57 31526
+ 0 31552
spec 19218 31526 19220
+ 31526 57
+ 0 31555
+ 31541 57
+ 8 31557
= 31558 11
= 31557 0
+ 57 31525
+ 0 31561
spec 19218 31525 19220
+ 31525 57
+ 0 31564
+ 31540 57
+ 8 31566
= 31567 11
= 31566 0
+ 57 31524
+ 0 31570
spec 19218 31524 19220
+ 31524 57
+ 0 31573
+ 31539 57
+ 8 31575
= 31576 11
= 31575 0
+ 57 31523
+ 31514 31579
+ 403 295
+ 57 1865
= 31581 31582
+ 30236 11
+ 30236 0
+ 8 31585
= 31584 31586
all 31587
spec 37 31514 2537
spec 31588 57 31589
spec 31583 31523 31590
+ 31523 57
+ 31514 31592
+ 31538 57
+ 403 31594
= 31595 1865
= 31594 0
+ 57 31522
+ 31514 31598
spec 31583 31522 31590
+ 31522 57
+ 31514 31601
+ 31537 57
+ 403 31603
= 31604 1865
= 31603 0
+ 57 31515
+ 31514 31607
spec 31583 31515 31590
+ 31515 57
+ 31514 31610
+ 404 57
+ 403 31612
= 31613 1865
+ 404 0
+ 0 404
= 31615 31616
spec 18 31515 2537
spec 31617 57 31618
refl 31611
law 31620
subst 31614 31610 31607 31619 31621
+ 31537 0
+ 403 31615
= 31623 31624
+ 30236 8
+ 31626 0
= 31627 31584
all 31628
spec 26 31514 2537
spec 31629 31515 31630
spec 31625 57 31631
subst 31606 31611 31608 31622 31632
subst 31606 31608 31598 31609 31633
refl 31602
law 31635
subst 31605 31601 31598 31634 31636
+ 31538 0
+ 403 31623
= 31638 31639
spec 31629 31522 31630
spec 31640 57 31641
subst 31597 31602 31599 31637 31642
subst 31597 31599 31579 31600 31643
refl 31593
law 31645
subst 31596 31592 31579 31644 31646
+ 31539 0
+ 403 31638
= 31648 31649
spec 31629 31523 31630
spec 31650 57 31651
subst 31578 31593 31580 31647 31652
subst 31578 31580 31570 31591 31653
refl 31574
law 31655
subst 31577 31573 31570 31654 31656
+ 31540 0
+ 8 31648
= 31658 31659
spec 25 31524 19316
spec 31660 57 31661
subst 31569 31574 31571 31657 31662
subst 31569 31571 31561 31572 31663
refl 31565
law 31665
subst 31568 31564 31561 31664 31666
+ 31541 0
+ 8 31658
= 31668 31669
spec 25 31525 19316
spec 31670 57 31671
subst 31560 31565 31562 31667 31672
subst 31560 31562 31552 31563 31673
refl 31556
law 31675
subst 31559 31555 31552 31674 31676
+ 31542 0
+ 8 31668
= 31678 31679
spec 25 31526 19316
spec 31680 57 31681
subst 31551 31556 31553 31677 31682
subst 31551 31553 31528 31554 31683
refl 31547
law 31685
subst 31550 31546 31528 31684 31686
+ 31543 0
+ 57 31678
= 31688 31689
spec 10543 31527 10544
spec 31690 57 31691
subst 31545 31547 31529 31687 31692
s 31528
= 0 31544
+ 31528 1
s 31696
+ 31543 1
s 31698
= 31699 199
add0 31528
law 31701
refl 31697
law 31703
subst 31700 31696 31528 31702 31704
addS 31528 1
law 31706
subst 31545 31697 31694 31705 31707
refl 31536
law 31709
subst 31695 31536 31694 31708 31710
= 31533 199
= 31532 0
+ 0 31514
+ 0 31714
+ 57 31715
* 295 31716
+ 8 403
+ 8 31718
+ 57 31719
* 10489 31720
= 31721 0
+ 0 31523
+ 31716 31723
+ 8 31538
+ 31720 31725
= 31726 0
+ 31715 31723
+ 57 31728
+ 31719 31725
+ 57 31730
= 31731 295
= 31730 0
+ 31714 31723
+ 0 31734
+ 31718 31725
+ 8 31736
= 31737 11
= 31736 0
+ 31514 31723
+ 0 31740
+ 403 31725
+ 8 31742
= 31743 11
+ 403 11
+ 8 1865
= 31745 31746
spec 31588 0 31589
spec 31747 31523 31748
refl 31741
law 31750
subst 31744 31740 31525 31749 31751
+ 31718 0
= 31753 31746
spec 25 31514 19316
spec 31754 31723 31755
subst 31739 31741 31526 31752 31756
refl 31735
law 31758
subst 31738 31734 31526 31757 31759
+ 31719 0
+ 8 31753
= 31761 31762
spec 25 31714 19316
spec 31763 31723 31764
subst 31733 31735 31527 31760 31765
refl 31729
law 31767
subst 31732 31728 31527 31766 31768
+ 31720 0
+ 57 31761
= 31770 31771
spec 10543 31715 10544
spec 31772 31723 31773
subst 31727 31729 31528 31769 31774
* 57 31716
* 0 31716
+ 31776 31777
* 57 31720
* 8 31720
+ 31779 31780
= 31781 0
+ 31716 31777
+ 31720 31780
= 31784 31770
= 31780 0
* 0 31715
+ 58 31787
* 8 31719
+ 28393 31789
= 31790 0
+ 0 31787
+ 8 31789
= 31793 11
= 31789 0
* 0 31714
+ 31514 31796
* 8 31718
+ 403 31798
= 31799 1865
* 8 11
+ 403 65
= 31801 31802
spec 79 0 28443
spec 31803 31514 31804
refl 31797
law 31806
subst 31800 31796 31522 31805 31807
spec 31803 31714 31804
subst 31795 31797 31523 31808 31809
refl 31792
law 31811
subst 31794 31787 31523 31810 31812
+ 0 31789
= 31790 31814
refl 31788
law 31816
subst 31815 58 0 28451 31817
subst 31791 31792 31723 31813 31818
spec 28458 31715 28459
subst 31786 31788 31723 31819 31820
refl 31783
law 31822
subst 31785 31777 31723 31821 31823
+ 0 31780
= 31781 31825
= 31779 0
* 57 31715
+ 16648 31828
* 57 31719
+ 16648 31830
= 31831 0
+ 57 31828
+ 57 31830
= 31834 295
= 31830 0
* 57 31714
+ 61 31837
* 57 31718
+ 224 31839
= 31840 0
+ 0 31837
+ 8 31839
= 31843 11
= 31839 0
* 57 31514
+ 61 31846
* 57 403
+ 224 31848
= 31849 0
+ 0 31846
+ 8 31848
= 31852 11
spec 62 31514 2537
refl 31851
law 31855
subst 31853 31846 31514 31854 31856
+ 0 31848
= 31849 31858
refl 31847
law 31860
subst 31859 61 0 19243 31861
subst 31850 31851 31714 31857 31862
spec 10461 0 10462
spec 10460 31514 31864
subst 31845 31847 31714 31863 31865
refl 31842
law 31867
subst 31844 31837 31714 31866 31868
+ 0 31839
= 31840 31870
refl 31838
law 31872
subst 31871 61 0 19243 31873
subst 31841 31842 31715 31869 31874
spec 10460 31714 31864
subst 31836 31838 31715 31875 31876
refl 31833
law 31878
subst 31835 31828 31715 31877 31879
+ 0 31830
= 31831 31881
refl 31829
law 31883
subst 31882 16648 57 19249 31884
subst 31832 31833 31716 31880 31885
spec 19254 31715 19255
subst 31827 31829 31716 31886 31887
refl 31778
law 31889
subst 31826 31776 31716 31888 31890
subst 31782 31783 31724 31824 31891
spec 10493 0 10494
spec 10492 31716 31893
subst 31722 31778 31724 31892 31894
subst 31722 31724 31528 31775 31895
* 295 5889
* 10489 1870
= 31898 10490
= 1870 0
* 295 295
* 10489 10489
= 31902 0
+ 295 31714
spec 10542 31714 19225
* 0 295
+ 19228 31906
* 8 10489
+ 19230 31908
= 31909 0
+ 295 31906
+ 10489 31908
= 31912 10540
= 31908 0
+ 58 31514
+ 28393 403
+ 0 403
= 31916 31917
refl 31915
law 31919
subst 31918 58 0 28451 31920
spec 28458 0 28459
subst 31914 31915 31714 31921 31922
refl 31911
law 31924
subst 31913 31906 31714 31923 31925
+ 0 31908
= 31909 31927
refl 31907
law 31929
subst 31928 19228 295 19257 31930
subst 31910 31911 31904 31926 31931
spec 10492 295 31893
subst 31903 31907 31904 31932 31933
subst 31903 31904 31716 31905 31934
* 295 199
* 10489 9
= 31937 10490
refl 31936
law 31939
subst 31938 199 295 19814 31940
* 0 9
= 1870 31942
refl 5889
law 31944
subst 31943 199 295 19814 31945
subst 31900 31936 31901 31941 31946
subst 31900 31901 31716 31935 31947
refl 31897
law 31949
subst 31899 5889 31716 31948 31950
* 0 1870
= 31532 31952
refl 31530
law 31954
subst 31953 199 295 19814 31955
subst 31713 31897 31717 31951 31956
subst 31713 31717 31528 31896 31957
refl 31531
law 31959
subst 31712 31530 31528 31958 31960
subst 31535 31694 31536 31711 31961
subst 31535 31536 31529 31693 31962
subst 31534 31531 31529 31963 31960
+ 57 31714
* 10538 31965
+ 57 31718
* 19294 31967
= 31968 0
+ 0 31723
+ 57 31970
+ 31965 31971
+ 8 31725
+ 57 31973
+ 31967 31974
= 31975 0
+ 31714 31971
+ 57 31977
+ 31718 31974
+ 57 31979
= 31980 295
= 31979 0
+ 31514 31971
+ 0 31983
+ 403 31974
+ 8 31985
= 31986 11
= 31985 0
+ 31514 31970
+ 57 31989
+ 403 31973
+ 57 31991
= 31992 295
= 31991 0
spec 31747 31723 31748
subst 31994 31741 31526 31752 31995
refl 31990
law 31997
subst 31993 31989 31526 31996 31998
spec 31583 31970 31590
subst 31988 31990 31552 31999 32000
refl 31984
law 32002
subst 31987 31983 31552 32001 32003
spec 31754 31971 31755
subst 31982 31984 31553 32004 32005
subst 31982 31553 31528 31554 32006
refl 31978
law 32008
subst 31981 31977 31528 32007 32009
+ 31967 0
+ 57 31753
= 32011 32012
spec 10543 31714 10544
spec 32013 31971 32014
subst 31976 31978 31529 32010 32015
* 57 31965
* 295 31965
+ 32017 32018
* 57 31967
* 10489 31967
+ 32020 32021
= 32022 0
+ 31965 32018
+ 31967 32021
= 32025 32011
= 32021 0
+ 0 31522
+ 31965 32028
+ 8 31537
+ 31967 32030
= 32031 0
+ 31714 32028
+ 57 32033
+ 31718 32030
+ 57 32035
= 32036 295
= 32035 0
+ 31514 32028
+ 0 32039
+ 403 32030
+ 8 32041
= 32042 11
spec 31747 31522 31748
refl 32040
law 32045
subst 32043 32039 31723 32044 32046
spec 31754 32028 31755
subst 32038 32040 31970 32047 32048
refl 32034
law 32050
subst 32037 32033 31970 32049 32051
spec 32013 32028 32014
subst 32032 32034 31971 32052 32053
* 0 31965
+ 32017 32055
* 8 31967
+ 32020 32057
= 32058 0
+ 31965 32055
+ 31967 32057
= 32061 32011
= 32057 0
+ 58 31796
+ 28393 31798
= 32065 0
+ 0 31796
+ 8 31798
= 32068 11
refl 32067
law 32070
subst 32069 31796 31522 31805 32071
+ 0 31798
= 32065 32073
refl 32064
law 32075
subst 32074 58 0 28451 32076
subst 32066 32067 32028 32072 32077
spec 28458 31714 28459
subst 32063 32064 32028 32078 32079
refl 32060
law 32081
subst 32062 32055 32028 32080 32082
+ 0 32057
= 32058 32084
= 32020 0
+ 16648 31837
+ 16648 31839
= 32088 0
+ 57 31837
+ 57 31839
= 32091 295
refl 32090
law 32093
subst 32092 31837 31714 31866 32094
= 32088 31870
refl 32087
law 32097
subst 32096 16648 57 19249 32098
subst 32089 32090 31965 32095 32099
spec 19254 31714 19255
subst 32086 32087 31965 32100 32101
refl 32056
law 32103
subst 32085 32017 31965 32102 32104
subst 32059 32060 32029 32083 32105
spec 10492 31965 31893
subst 32027 32056 32029 32106 32107
subst 32027 32029 31971 32054 32108
refl 32024
law 32110
subst 32026 32018 31971 32109 32111
+ 0 32021
= 32022 32113
refl 32019
law 32115
subst 32114 32017 31965 32102 32116
subst 32023 32024 31972 32112 32117
* 19294 0
+ 61 10490
= 32119 32120
spec 10493 295 10494
spec 32121 31965 32122
subst 31969 32019 31972 32118 32123
subst 31969 31972 31529 32016 32124
* 199 0
s 32126
* 10538 32127
* 19294 31519
= 32129 32119
= 31519 0
+ 31714 57
+ 31718 57
= 32133 0
+ 57 31514
+ 0 32135
spec 19218 31514 19220
+ 31514 57
+ 0 32138
+ 403 57
+ 8 32140
= 32141 11
= 1865 31917
spec 18 31514 2537
spec 32143 57 32144
refl 32139
law 32146
subst 32142 32138 32135 32145 32147
spec 31754 57 31755
subst 32134 32139 32136 32148 32149
subst 32134 32136 31965 32137 32150
s 31714
= 0 32133
+ 31714 1
s 32154
+ 31718 1
s 32156
= 32157 199
add0 31714
law 32159
refl 32155
law 32161
subst 32158 32154 31714 32160 32162
addS 31714 1
law 32164
subst 32134 32155 32152 32163 32165
refl 32132
law 32167
subst 32153 32132 32152 32166 32168
= 31519 199
= 31518 0
* 295 0
* 10489 8
= 32173 0
+ 61 31514
+ 224 403
= 32176 31917
refl 32175
law 32178
subst 32177 61 0 19243 32179
spec 10492 0 31893
subst 32174 32175 31714 32180 32181
= 31518 70
refl 32126
law 32184
subst 32183 199 295 19814 32185
subst 32171 32172 31714 32182 32186
refl 32127
law 32188
subst 32170 32126 31714 32187 32189
subst 32131 32152 32132 32169 32190
subst 32131 32132 31965 32151 32191
refl 32128
law 32193
subst 32130 32127 31965 32192 32194
* 0 31519
= 31520 32196
s 199
= 25343 0
+ 295 57
+ 10489 57
= 32201 0
spec 10542 57 19225
subst 32202 19304 10538 19309 32203
s 295
= 0 32201
+ 295 1
s 32207
+ 10489 1
s 32209
= 32210 199
add0 295
law 32212
refl 32208
law 32214
subst 32211 32207 295 32213 32215
addS 295 1
law 32217
subst 32202 32208 32205 32216 32218
refl 32200
law 32220
subst 32206 32200 32205 32219 32221
= 25343 199
refl 32198
law 32224
subst 32223 199 295 19814 32225
subst 32199 32205 32200 32222 32226
subst 32199 32200 10538 32204 32227
* 32198 32127
refl 32229
law 32230
subst 32197 32198 10538 32228 32231
subst 31521 32128 31966 32195 32232
subst 31521 31966 31529 32125 32233
subst 31521 31529 31531 31964 32234
subst 31517 199 8 12446 32235
mp 31510 31511 32236
intro 32237
mp 31507 2537 32238
intro 32239
gen 32240
mp 202 12424 32241
intro 32242
dne 32243
intro 32244
gen 32245
mp 411 31501 32246
intro 32247
spec 204 0 2537
mp 198 32249 12360
intro 32250
gen 32251
mp 402 32248 32252
intro 32253
imp 389 95
all 32255
= 27042 20
imp 32257 95
all 32258
imp 32259 95
imp 32260 95
imp 679 32261
imp 32262 95
imp 32263 95
all 32264
imp 32265 95
* 199 8
spec 379 32267 2537
spec 32266 20 32268
imp 687 95
all 32270
imp 32271 95
spec 32270 0 2537
imp 27049 687
* 444 0
+ 32275 8
= 32276 575
imp 32277 95
all 32278
imp 32279 95
imp 32280 95
imp 24830 32281
imp 32282 95
imp 32283 24839
all 32284
= 382 582
imp 32286 95
all 32287
imp 32288 95
imp 32289 95
imp 248 32290
imp 32291 95
= 582 250
imp 32293 95
all 32294
imp 32295 95
imp 32296 95
imp 248 32297
imp 32298 95
imp 32292 32299
all 32300
all 32301
spec 393 118 2537
spec 32302 20 32303
spec 32285 8 32304
spec 32274 0 32305
mp 389 32306 2537
mp 257 32273 32307
intro 32308
mp 32272 2537 32309
intro 32310
gen 32311
mp 32256 32269 32312
intro 32313
dne 32314
gen 32315
gen 32316
gen 32317
mp 400 32254 32318
intro 32319
mp 388 2537 27188
intro 32321
dne 32322
mp 248 2537 32323
mp 386 2537 2537
intro 32325
intro 32326
mp 388 2537 32327
intro 32328
dne 32329
spec 527 0 2537
= 0 27201
subst 32332 382 133 2537 27209
subst 12067 382 250 27210 32333
mp 251 32331 32334
intro 32335
mp 529 2537 32336
intro 32337
gen 32338
mp 385 32330 32339
intro 32340
dne 32341
mp 254 32324 32342
intro 32343
intro 32344
gen 32345
gen 32346
gen 32347
gen 32348
mp 394 32320 32349
intro 32350
= 368 174
imp 32352 95
all 32353
imp 32354 95
imp 32355 95
imp 366 32356
imp 32357 95
imp 32358 95
all 32359
imp 32360 95
imp 378 32361
all 32362
= 12451 1
imp 32364 95
all 32365
imp 32366 95
imp 32367 95
imp 12450 32368
imp 32369 95
imp 32370 95
all 32371
imp 32372 95
ind 378
+ 64 1
= 32375 1
imp 32376 95
all 32377
imp 32378 95
imp 32379 95
imp 299 32380
imp 32381 95
spec 32371 1 2537
mp 299 2537 30776
* 199 1
+ 32385 1
= 32386 1
spec 32377 1 2537
* 9 1
+ 32389 1
= 32390 0
mul0 199
law 32392
add0 32385
law 32394
subst 32391 32385 1 32393 32395
mp 32387 32388 32396
intro 32397
mp 32379 32384 32398
intro 32399
mp 32382 32383 32400
intro 32401
mp 32373 32374 32402
+ 634 8
= 32404 362
imp 32405 95
all 32406
imp 32407 95
imp 32408 95
imp 12466 32409
imp 32410 95
imp 32411 95
all 32412
imp 32413 95
mp 372 2537 2537
intro 32415
intro 32416
mp 374 2537 32417
intro 32418
dne 32419
+ 27241 8
= 32421 624
imp 32422 95
all 32423
imp 32424 95
imp 32425 95
imp 12481 32426
imp 32427 95
imp 32428 95
all 32429
imp 32430 95
= 9 362
imp 32432 95
= 25043 624
imp 32434 95
all 32435
imp 32436 95
+ 634 174
= 32438 362
imp 32439 95
all 32440
imp 32441 95
imp 32442 95
imp 32437 32443
imp 32444 95
spec 32429 9 2537
imp 30809 95
= 25048 8
imp 32448 95
all 32449
imp 32450 95
imp 32447 32451
imp 12227 32452
spec 216 9 2537
spec 32453 362 32454
mp 26368 32455 2537
mp 32433 32456 2537
mp 32437 2537 32457
+ 367 9
= 32459 174
spec 32440 0 2537
+ 631 174
= 32462 0
s 368
s 27231
= 32465 199
refl 32464
law 32467
subst 32466 368 20 2537 32468
addS 367 8
law 32470
subst 32463 32464 174 32469 32471
mp 32460 32461 32472
intro 32473
mp 32442 32458 32474
intro 32475
mp 32445 32446 32476
intro 32477
mp 32431 2537 32478
intro 32479
+ 634 1
= 32481 362
imp 32482 95
all 32483
imp 32484 95
imp 32485 95
imp 12010 32486
imp 32487 95
spec 32429 1 2537
spec 299 118 2537
mp 12010 2537 32490
* 362 199
+ 32492 1
= 32493 174
spec 32483 199 2537
+ 27653 1
= 32496 0
+ 367 362
= 27499 0
+ 70 0
+ 70 174
= 32500 32501
= 0 624
= 0 174
refl 9
law 32505
subst 32504 9 362 2537 32506
refl 362
law 32508
subst 32503 362 9 32507 32509
+ 64 9
refl 32511
law 32512
subst 32502 9 362 32510 32513
subst 32499 32459 174 32472 32514
mulS 362 0
law 32516
add0 32492
law 32518
subst 32497 32492 32498 32517 32519
subst 32497 32498 174 32515 32520
mp 32494 32495 32521
intro 32522
mp 32485 32491 32523
intro 32524
mp 32488 32489 32525
intro 32526
mp 32431 2537 32527
intro 32528
mp 32433 32480 32529
intro 32530
dne 32531
mp 32431 2537 32532
intro 32533
gen 32534
mp 371 32420 32535
intro 32536
dne 32537
intro 32538
mp 374 2537 27391
intro 32540
dne 32541
mp 366 32539 32542
mp 32414 2537 32543
intro 32544
gen 32545
mp 377 2537 32546
intro 32547
dne 32548
intro 32549
gen 32550
mp 32363 32403 32551
gen 32552
mp 380 32351 32553
intro 32554
= 11 362
imp 32556 95
all 32557
imp 32558 95
imp 32559 347
imp 308 32560
all 32561
imp 32562 351
imp 32563 95
imp 32564 95
imp 308 32565
imp 32566 95
imp 32567 95
all 32568
imp 32569 95
imp 359 32570
all 32571
= 11 1
imp 32573 95
all 32574
imp 32575 95
imp 32576 347
imp 308 32577
all 32578
imp 32579 206
imp 32580 95
imp 32581 95
imp 308 32582
imp 32583 95
imp 32584 95
all 32585
imp 32586 95
ind 359
= 65 174
imp 32589 95
all 32590
imp 32591 95
imp 32576 32592
imp 308 32593
all 32594
imp 108 95
imp 32595 32596
imp 32597 95
imp 32598 95
imp 299 32599
imp 32600 95
spec 32585 199 2537
= 295 1
imp 32603 95
all 32604
imp 32605 95
spec 187 1 2537
spec 12019 0 12020
spec 12018 1 32608
mp 308 32609 2537
mp 32576 32610 2537
mp 32606 32607 32611
intro 32612
dne 32613
intro 32614
intro 32615
gen 32616
mp 32595 2537 32617
mp 108 32618 27024
intro 32619
mp 32598 32384 32620
intro 32621
mp 32601 32602 32622
intro 32623
mp 32587 32588 32624
= 11 624
imp 32626 95
all 32627
imp 32628 95
imp 32629 347
imp 308 32630
all 32631
imp 698 95
imp 32632 32633
imp 32634 95
imp 32635 95
imp 308 32636
imp 32637 95
imp 32638 95
all 32639
imp 32640 95
* 8 174
= 295 32642
imp 32643 95
all 32644
imp 32645 95
* 20 362
= 65 32647
imp 32648 95
all 32649
imp 32650 95
imp 32559 32651
imp 308 32652
all 32653
= 119 32642
imp 32655 95
all 32656
imp 32657 95
imp 32658 95
imp 32654 32659
imp 32660 95
imp 32661 95
imp 32646 32662
imp 32663 95
spec 32639 31942 2537
spec 314 9 12980
mp 308 32666 2537
spec 299 8 2537
mp 12380 32667 32668
mp 32646 2537 32669
imp 32504 95
= 76 118
imp 32672 95
all 32673
imp 32674 95
= 76 154
imp 32676 95
all 32677
imp 32678 95
imp 32675 32679
spec 328 0 2537
spec 327 8 32681
spec 32680 174 32682
imp 427 479
imp 308 32684
spec 32685 0 2537
mp 308 32686 2537
spec 330 20 30119
spec 215 174 27744
mp 32559 32689 2537
mp 32671 32690 2537
mp 366 32688 32691
mp 343 32687 32692
mp 347 32683 32693
mp 32651 2537 32694
intro 32695
= 70 32642
spec 32649 8 2537
= 10632 32647
subst 12355 0 174 2537 12357
* 0 362
= 367 32701
spec 72 174 2537
spec 32702 8 32703
subst 32699 174 0 32700 32704
mp 32697 32698 32705
intro 32706
mp 32651 2537 32707
intro 32708
mp 32671 32696 32709
intro 32710
dne 32711
intro 32712
intro 32713
gen 32714
mp 32654 2537 32715
= 11 32642
imp 32717 95
all 32718
imp 32719 95
spec 13920 0 13921
spec 27897 31942 32721
mp 127 32722 2537
spec 338 0 2537
spec 337 9 32724
mp 12380 32725 32668
mp 32720 32723 32726
mp 32658 32716 32727
intro 32728
mp 32661 32670 32729
intro 32730
mp 32664 32665 32731
intro 32732
intro 32733
mp 127 2537 2537
intro 32735
intro 32736
mp 352 2537 32737
intro 32738
dne 32739
mp 127 32734 32740
intro 32741
mp 350 2537 2537
intro 32743
intro 32744
mp 352 2537 32745
intro 32746
dne 32747
mp 350 32742 32748
intro 32749
mp 353 2537 2537
intro 32751
intro 32752
mp 355 2537 32753
intro 32754
dne 32755
mp 353 32750 32756
intro 32757
mp 355 2537 26329
intro 32759
dne 32760
mp 308 32758 32761
intro 32762
mp 356 32763 2537
mp 32641 2537 32764
intro 32765
gen 32766
mp 358 2537 32767
intro 32768
dne 32769
intro 32770
gen 32771
mp 32572 32625 32772
gen 32773
mp 361 32555 32774
intro 32775
+ 28396 0
= 32777 75
imp 32778 95
all 32779
imp 32780 95
= 28 28396
imp 32782 95
all 32783
imp 32784 95
= 119 29177
imp 32786 95
all 32787
imp 32788 95
+ 29177 0
= 32790 8
imp 32791 95
all 32792
imp 32793 95
imp 32794 127
imp 32789 32795
spec 27898 28393 27899
spec 32796 65 32797
= 8 28393
spec 22716 28393 22717
= 0 28396
refl 28393
law 32802
subst 32801 28393 8 23585 32803
mp 32799 32800 32804
mp 32785 32798 32805
= 32790 154
imp 32807 95
all 32808
imp 32809 95
imp 308 32810
imp 14831 32811
= 153 2153
imp 32813 95
all 32814
imp 32815 95
imp 114 32816
imp 9860 32817
all 32818
spec 22812 8 22813
spec 32819 57 32820
spec 32812 0 32821
mp 26360 32822 26362
mp 308 32823 2537
mp 32781 32806 32824
intro 32825
gen 32826
gen 32827
mp 339 32776 32828
intro 32829
+ 23180 0
= 32831 19196
imp 32832 95
all 32833
imp 32834 95
= 19499 21
imp 32836 95
all 32837
imp 32838 95
imp 32839 27895
all 32840
spec 172 8 2537
spec 32841 0 32842
spec 170 57 32843
= 175 19196
imp 32845 95
all 32846
imp 32847 95
= 32831 174
imp 32849 95
all 32850
imp 32851 95
+ 15197 0
= 32853 362
imp 32854 95
all 32855
imp 32856 95
= 32853 8
imp 32858 95
all 32859
imp 32860 95
imp 12227 32861
imp 32857 32862
+ 15201 0
= 32864 20
imp 32865 95
all 32866
imp 32867 95
= 32864 8
imp 32869 95
all 32870
imp 32871 95
imp 114 32872
imp 32868 32873
all 32874
spec 131 19196 2537
spec 32875 9 32876
spec 32863 1570 32877
= 19196 9
imp 30812 32861
spec 116 19196 2537
spec 32880 9 32881
subst 32504 9 10489 30825 32506
subst 30812 10489 9 32883 30810
mp 32879 32882 32884
mp 32852 32878 32885
= 10 19196
imp 32887 95
all 32888
imp 32889 95
imp 192 12227
imp 12075 32891
spec 24295 199 24296
spec 32892 1570 32893
mp 179 32894 2537
imp 19795 192
spec 116 199 2537
spec 32896 1570 32897
mp 1571 32898 19815
mp 32890 32895 32899
mp 32848 32886 32900
mp 32835 32844 32901
intro 32902
gen 32903
gen 32904
mp 332 32830 32905
intro 32906
= 11572 412
imp 32908 95
all 32909
imp 32910 95
* 118 70
= 32912 75
spec 32909 70 2537
* 133 14823
= 32915 0
* 317 8
* 2153 20
= 32918 10632
refl 32917
law 32920
subst 32919 317 20 2537 32921
= 0 32918
spec 23758 8 23764
subst 32923 32917 32912 32924 32921
subst 32916 32917 75 32922 32925
mp 32913 32914 32926
intro 32927
mp 32911 2537 32928
intro 32929
gen 32930
mp 320 2537 32931
intro 32932
dne 32933
intro 32934
gen 32935
gen 32936
gen 32937
mp 329 32907 32938
intro 32939
+ 16648 0
= 32941 75
imp 32942 95
all 32943
imp 32944 95
= 295 16648
imp 32946 95
all 32947
imp 32948 95
= 32941 8
imp 32950 95
all 32951
imp 32952 95
imp 32953 308
imp 32949 32954
spec 12019 16648 12020
spec 32955 65 32956
= 57 16648
imp 5725 308
spec 116 57 2537
spec 32959 16648 32960
= 0 16648
refl 16648
law 32963
subst 32962 16648 57 19249 32964
mp 32958 32961 32965
mp 32949 32957 32966
= 32941 154
imp 32968 95
all 32969
imp 32970 95
imp 308 32971
imp 556 32972
= 27943 2153
imp 32974 95
all 32975
imp 32976 95
imp 114 32977
imp 423 32978
all 32979
spec 27958 8 27959
spec 32980 57 32981
spec 32973 0 32982
mp 304 32983 2537
mp 308 32984 2537
mp 32945 32967 32985
intro 32986
intro 32987
gen 32988
gen 32989
mp 316 32940 32990
intro 32991
gen 12386
mp 300 32992 32993
intro 32994
= 57 231
imp 32996 95
all 32997
imp 32998 95
imp 32999 95
imp 229 33000
imp 33001 95
= 57 250
imp 33003 95
all 33004
imp 33005 95
imp 33006 95
imp 248 33007
imp 33008 95
s 9809
+ 33010 0
= 33011 264
imp 33012 95
all 33013
imp 33014 95
+ 269 9809
= 57 33016
imp 33017 95
all 33018
imp 33019 95
imp 33020 95
imp 33015 33021
imp 33022 95
imp 33009 33023
imp 242 33024
all 33025
all 33026
imp 33002 95
imp 33027 33028
imp 33029 95
imp 33030 95
imp 33002 33031
imp 33032 95
imp 33033 95
all 33034
imp 33035 95
spec 291 57 2537
s 16648
= 223 33038
imp 33039 95
all 33040
imp 33041 95
* 0 33038
+ 33043 57
= 57 33044
imp 33045 95
all 33046
imp 33047 95
imp 33048 95
imp 33042 33049
imp 33050 95
* 174 57
s 33052
= 10 33053
imp 33054 95
all 33055
imp 33056 95
* 0 33053
+ 33058 8
= 57 33059
imp 33060 95
all 33061
imp 33062 95
imp 33063 95
imp 33057 33064
imp 33065 95
* 262 57
s 33067
= 14777 33068
imp 33069 95
all 33070
imp 33071 95
* 0 33068
+ 33073 14775
= 57 33074
imp 33075 95
all 33076
imp 33077 95
imp 33078 95
imp 33072 33079
imp 33080 95
imp 33066 33081
imp 242 33082
all 33083
all 33084
imp 33051 95
imp 33085 33086
imp 33087 95
imp 33088 95
imp 33051 33089
imp 33090 95
spec 33034 57 2537
+ 222 1
= 33093 33038
spec 33040 1 2537
= 33093 0
= 0 33038
= 33038 0
= 33038 199
refl 33038
law 33100
subst 33099 16648 57 19249 33101
subst 33098 222 1592 7962 33102
subst 33097 33038 1592 33103 33101
= 33093 2
refl 33093
law 33106
subst 33105 222 1592 7962 33107
subst 33096 10550 1592 10554 33108
subst 33096 1592 33038 33104 33109
mp 33094 33095 33110
intro 33111
mp 33042 2537 33112
* 1 33038
+ 33114 57
= 57 33115
spec 33046 1 2537
= 0 33115
= 33115 0
= 33115 1570
= 33114 0
* 1 1592
spec 55 1592 2537
= 33114 54
refl 33114
law 33125
subst 33124 33038 1592 33103 33126
subst 33121 33122 1 33123 33127
refl 33115
law 33129
subst 33120 33114 1 33128 33130
subst 33119 5727 57 5728 33131
subst 33118 33115 57 33132 33130
mp 33116 33117 33133
intro 33134
mp 33048 33113 33135
intro 33136
mp 33051 2537 33137
mp 33085 2537 26424
mp 33051 33139 33137
intro 33140
mp 33088 33138 33141
intro 33142
mp 33091 33092 33143
intro 33144
mp 33036 33037 33145
intro 33146
gen 33147
mp 294 32995 33148
intro 33149
spec 24295 0 24296
spec 29900 8 33151
spec 25324 0 25325
mp 114 33153 2537
mp 193 33154 2537
mp 192 33152 33155
mp 210 33156 2537
mp 26405 26406 33157
intro 33158
dne 33159
intro 33160
intro 33161
gen 33162
gen 33163
mp 221 33150 33164
intro 33165
mp 198 32249 2537
spec 1914 0 2537
+ 624 8
= 33169 0
= 0 139
refl 141
law 33172
subst 33171 141 20 2537 33173
subst 2101 20 141 33174 12397
= 33169 134
+ 57 19701
+ 118 199
+ 133 9
= 0 33179
= 33179 0
+ 133 10489
= 33182 0
+ 57 19498
= 33184 295
spec 15198 0 15199
refl 23837
law 33187
subst 33185 119 19701 33186 33188
+ 133 295
+ 57 134
= 33190 33191
spec 19453 57 19454
spec 33192 0 33193
subst 33183 23837 33177 33189 33194
= 33179 134
refl 33178
law 33197
subst 33196 199 295 19814 33198
subst 33181 23836 33177 33195 33199
subst 33180 33178 33177 33200 33198
+ 15169 0
+ 15171 8
= 33203 0
+ 15171 0
= 33205 33191
spec 10543 118 10544
spec 33206 0 33207
subst 33204 23837 33177 33189 33208
= 33169 16
refl 728
law 33211
subst 33210 362 15169 15220 33212
subst 33170 33202 33177 33209 33213
subst 33170 33177 33178 33201 33214
subst 33176 199 8 12446 33215
subst 33170 141 20 33175 33216
mp 29895 33168 33217
intro 33218
mp 1916 2537 33219
intro 33220
gen 33221
mp 202 33167 33222
intro 33223
dne 33224
mp 29898 2537 33225
intro 33226
= 118 119
subst 33228 1 0 12358 23615
subst 11788 28 8 2537 33229
mp 40 2537 33230
intro 33231
dne 33232
mp 29898 2537 33233
intro 33234
mp 198 33227 33235
intro 33236
dne 33237
mp 29898 2537 33238
intro 33239
gen 33240
mp 113 2537 33241
intro 33242
dne 33243
intro 33244
intro 33245
gen 33246
gen 33247
mp 217 33166 33248
intro 33249
= 11 174
imp 33251 95
all 33252
imp 33253 95
imp 1909 33254
all 33255
imp 212 33256
all 33257
imp 103 95
imp 33259 32576
all 33260
ind 212
mp 103 2537 12293
intro 33263
dne 33264
intro 33265
gen 33266
mp 33261 33262 33267
= 28 362
imp 33269 95
all 33270
imp 33271 95
spec 181 0 2537
spec 180 20 33273
imp 32633 427
spec 33275 0 2537
imp 698 12042
spec 181 20 2537
spec 33277 0 33278
mp 127 33279 2537
subst 12014 199 8 12446 33280
mp 29898 2537 33281
intro 33282
mp 351 33276 33283
mp 343 33274 33284
subst 32629 199 8 12446 33285
mp 33272 2537 33286
intro 33287
gen 33288
mp 202 33167 33289
intro 33290
dne 33291
mp 33254 2537 33292
intro 33293
spec 103 9 2537
subst 32559 1 0 12358 33295
mp 33254 2537 33296
intro 33297
mp 198 33294 33298
intro 33299
dne 33300
intro 33301
gen 33302
intro 33303
gen 33304
mp 33258 33268 33305
mp 213 33250 33306
intro 33307
= 199 1
imp 33309 95
= 9 199
imp 33311 95
all 33312
imp 33313 95
imp 33310 33314
imp 204 33315
all 33316
= 1 1
imp 33318 95
= 1 199
imp 33320 95
all 33321
imp 33322 95
imp 33319 33323
ind 204
mp 33318 2537 4529
intro 33326
dne 33327
intro 33328
mp 33324 33325 33329
= 199 199
spec 33312 0 2537
refl 199
law 33333
mp 33331 33332 33334
intro 33335
intro 33336
intro 33337
gen 33338
mp 33317 33330 33339
mp 205 33308 33340
intro 33341
mp 192 33152 2537
spec 116 0 2537
spec 115 8 33344
subst 2121 8 0 2537 12348
mp 12355 33345 33346
mp 210 33343 33347
mp 26405 26406 33348
intro 33349
intro 33350
gen 33351
gen 33352
mp 196 33342 33353
intro 33354
nz 0
law 33356
+ 8 199
= 33358 19802
+ 0 9
= 33360 2
= 9 1
imp 33361 33362
+ 0 174
= 33364 16
= 174 8
imp 33365 33366
all 33367
spec 49 199 2537
spec 33368 1 33369
spec 33363 8 33370
+ 20 9
= 33372 0
= 0 23184
refl 19802
law 33375
subst 33374 19802 8 30815 33376
subst 30794 8 19802 33377 2537
+ 20 10489
= 33379 0
+ 20 295
= 33381 30803
spec 17293 57 17294
spec 33382 0 33383
subst 33380 10541 30791 30801 33384
= 33372 28
refl 33358
law 33387
subst 33386 199 295 19814 33388
subst 33373 19217 30791 33385 33389
subst 33373 30791 10 30830 33390
subst 33373 10 19802 33378 33391
mp 33359 33371 33392
mp 33309 33357 33393
mp 95 2537 33394
intro 33395
gen 33396
mp 185 2537 33397
intro 33398
dne 33399
intro 33400
gen 33401
mp 188 33355 33402
intro 33403
spec 12073 0 2537
+ 362 8
= 33406 199
= 0 141
refl 28
law 33409
subst 33408 28 8 2537 33410
subst 2121 8 28 33411 12348
= 33406 0
+ 57 45
s 28
s 141
= 0 33416
= 33416 0
+ 45 57
+ 19435 57
= 33420 0
+ 0 9090
spec 19218 20 19220
+ 0 23180
+ 8 15197
= 33425 11
refl 33424
law 33427
subst 33426 23180 9090 23181 33428
+ 19435 0
= 33430 17291
spec 25 20 19316
spec 33431 57 33432
subst 33421 33424 33422 33429 33433
subst 33421 33422 33414 33423 33434
s 45
= 0 33420
+ 45 1
s 33438
+ 19435 1
s 33440
= 33441 199
add0 45
law 33443
refl 33439
law 33445
subst 33442 33438 45 33444 33446
addS 45 1
law 33448
subst 33421 33439 33436 33447 33449
refl 33419
law 33451
subst 33437 33419 33436 33450 33452
= 33416 199
refl 33415
law 33455
subst 33454 28 45 19704 33456
subst 33418 33436 33419 33453 33457
subst 33418 33419 33414 33435 33458
subst 33417 33415 33414 33459 33456
+ 15169 8
= 33461 0
+ 57 141
= 33463 295
refl 30803
law 33465
subst 33464 28 45 19704 33466
= 33202 23837
spec 10543 20 10544
spec 33468 0 33469
subst 33462 30803 33414 33467 33470
= 33406 16
refl 175
law 33473
subst 33472 174 9090 23198 33474
subst 33413 30802 33414 33471 33475
subst 33413 33414 33415 33460 33476
subst 33407 28 8 33412 33477
mp 176 33405 33478
intro 33479
mp 12075 2537 33480
intro 33481
gen 33482
mp 113 2537 33483
intro 33484
dne 33485
intro 33486
gen 33487
gen 33488
mp 182 33404 33489
intro 33490
spec 136 0 2537
+ 119 8
= 33493 21
= 19499 119
= 19498 118
imp 33495 33496
= 25874 11
= 25873 8
imp 33498 33499
all 33500
spec 43 119 2537
spec 33501 20 33502
spec 33497 8 33503
+ 19498 20
= 33505 0
+ 139 8
= 0 33507
= 33507 0
+ 19438 8
= 33510 0
+ 8 19701
spec 35 118 17295
+ 20 19498
= 33514 28
refl 17291
law 33516
subst 33515 119 19701 33186 33517
+ 19438 0
= 33519 19448
spec 10371 118 10372
spec 33520 0 33521
subst 33511 17291 33512 33518 33522
subst 33511 33512 19436 33513 33523
= 33507 16
refl 165
law 33526
subst 33525 141 19435 19472 33527
subst 33509 33430 19436 33524 33528
subst 33508 165 19436 33529 33527
+ 19701 8
+ 8 133
+ 33532 20
= 33533 0
+ 33532 0
= 33535 19393
spec 25 118 19316
spec 33536 8 33537
subst 33534 19469 19436 19475 33538
= 33505 45
refl 33493
law 33541
subst 33540 119 19701 33186 33542
subst 33506 33531 19436 33539 33543
subst 33506 19436 165 33530 33544
subst 33506 165 21 2537 33545
mp 33494 33504 33546
mp 120 33492 33547
intro 33548
mp 138 2537 33549
intro 33550
gen 33551
mp 168 2537 33552
intro 33553
dne 33554
intro 33555
gen 33556
gen 33557
gen 33558
mp 173 33491 33559
intro 33560
= 15111 152
imp 33562 95
all 33563
imp 33564 95
= 15123 1071
imp 33566 95
all 33567
imp 33568 95
+ 14775 11572
+ 1071 33570
= 33571 152
spec 33567 33570 2537
+ 14793 70
+ 1118 33574
= 33575 1021
= 0 28198
refl 538
law 33578
subst 33577 538 133 2537 33579
subst 11605 133 538 33580 12195
* 28198 8
+ 14793 33582
+ 1118 33583
* 28198 0
= 33584 33585
= 0 19498
refl 119
law 33588
subst 33587 119 20 2537 33589
subst 2101 20 119 33590 12397
= 33584 0
+ 14775 860
+ 10533 33593
+ 70 33594
* 538 119
* 28198 19498
= 0 33597
= 33597 0
+ 8 258
* 33600 19701
+ 20 575
* 33602 33532
= 33603 0
+ 70 14775
+ 10533 860
+ 33605 33606
+ 14823 14793
+ 900 24773
+ 33608 33609
= 33610 0
+ 14775 33606
+ 70 33612
+ 14793 33609
+ 14823 33614
= 33615 29019
+ 14793 22764
+ 900 15026
= 33617 33618
spec 31231 10533 31232
spec 33619 860 33620
refl 33613
law 33622
subst 33616 33612 33594 33621 33623
+ 33608 0
+ 14823 15026
= 33625 33626
spec 29124 14775 29125
spec 33627 33606 33628
subst 33611 33613 33595 33624 33629
* 8 19701
* 258 19701
+ 33631 33632
* 20 33532
* 575 33532
+ 33634 33635
= 33636 0
+ 33605 33632
+ 33608 33635
= 33639 33625
= 33635 0
+ 11607 1071
+ 11831 1118
= 33643 0
+ 10533 1071
+ 900 1118
= 33646 22764
spec 28844 118 28845
refl 33645
law 33649
subst 33647 1071 860 33648 33650
+ 0 1118
= 33643 33652
refl 33642
law 33654
subst 33653 11607 10533 28846 33655
subst 33644 33645 33606 33651 33656
* 582 11
+ 11858 22346
= 33658 33659
all 33660
spec 80 258 2537
spec 33661 0 33662
spec 23171 118 33663
subst 33641 33642 33606 33657 33664
refl 33638
law 33666
subst 33640 33632 33606 33665 33667
+ 0 33635
= 33636 33669
= 33634 0
+ 65 14775
+ 75 14793
= 33673 15027
refl 33672
law 33675
subst 33674 65 70 22356 33676
spec 28407 0 28408
spec 78 118 33678
subst 33671 33672 33605 33677 33679
refl 33633
law 33681
subst 33670 33631 33605 33680 33682
subst 33637 33638 33607 33668 33683
* 33602 0
+ 76 22404
= 33685 33686
* 141 0
+ 317 65
= 33688 33689
all 33690
spec 86 8 2537
spec 33691 258 33692
spec 33687 19701 33693
subst 33604 33633 33607 33684 33694
subst 33604 33607 33595 33630 33695
* 33600 119
* 33602 19498
= 33698 33685
refl 33697
law 33700
subst 33699 119 19701 33186 33701
* 0 19498
= 33597 33703
spec 28499 8 28500
refl 33596
law 33706
subst 33704 538 33600 33705 33707
subst 33599 33697 33601 33702 33708
subst 33599 33601 33595 33696 33709
subst 33598 33596 33595 33710 33707
+ 10533 14775
+ 70 33712
+ 860 33713
+ 900 14793
+ 14823 33715
+ 24773 33716
= 33717 0
+ 860 33712
+ 70 33719
+ 24773 33715
+ 14823 33721
= 33722 29019
= 33721 0
+ 860 14775
+ 10533 33725
+ 24773 14793
+ 900 33727
= 33728 22764
+ 24773 0
+ 0 24773
= 33730 33731
spec 18 860 2537
spec 33732 14775 33733
refl 33726
law 33735
subst 33729 33725 33593 33734 33736
+ 24773 22764
+ 900 33730
= 33738 33739
+ 24800 11
+ 24800 0
+ 8 33742
= 33741 33743
all 33744
spec 37 860 2537
spec 33745 10533 33746
spec 33740 14775 33747
subst 33724 33726 33594 33737 33748
refl 33720
law 33750
subst 33723 33719 33594 33749 33751
+ 24773 29019
+ 14823 33730
= 33753 33754
spec 33745 70 33746
spec 33755 33712 33756
subst 33718 33720 33595 33752 33757
* 538 0
+ 14775 33759
+ 860 33760
+ 24773 33583
= 33762 33730
= 33583 0
+ 70 10533
+ 14775 33765
+ 14823 900
+ 14793 33767
= 33768 0
+ 14775 10533
+ 70 33770
+ 14793 900
+ 14823 33772
= 33773 29019
spec 15028 10533 15029
refl 33771
law 33776
subst 33774 33770 33712 33775 33777
+ 14793 29019
= 33779 33626
spec 31231 70 31232
spec 33780 10533 33781
subst 33769 33771 33713 33778 33782
= 33583 15026
= 33582 0
* 33600 0
* 33602 8
= 33787 0
+ 65 11607
+ 75 11831
= 33790 0
+ 70 11607
+ 14823 11831
= 33793 29019
refl 33792
law 33795
subst 33794 11607 10533 28846 33796
= 33790 28850
refl 33789
law 33799
subst 33798 65 70 22356 33800
subst 33791 33792 33765 33797 33801
spec 33687 0 33693
subst 33788 33789 33765 33802 33803
= 33582 70
refl 33759
law 33806
subst 33805 538 33600 33705 33807
subst 33785 33786 33765 33804 33808
refl 33760
law 33810
subst 33784 33759 33765 33809 33811
subst 33764 33766 33713 33783 33812
refl 33761
law 33814
subst 33763 33760 33713 33813 33815
+ 0 33583
= 33584 33817
+ 1071 33760
refl 33819
law 33820
subst 33818 1071 860 33648 33821
subst 33592 33761 33714 33816 33822
subst 33592 33714 33595 33758 33823
subst 33592 33595 33596 33711 33824
subst 33586 119 20 33591 33825
subst 33576 538 133 33581 33826
mp 33572 33573 33827
intro 33828
mp 33569 2537 33829
intro 33830
gen 33831
mp 122 2537 33832
intro 33833
dne 33834
mp 33565 2537 33835
intro 33836
gen 33837
mp 137 2537 33838
intro 33839
dne 33840
intro 33841
intro 33842
gen 33843
gen 33844
gen 33845
gen 33846
mp 164 33561 33847
intro 33848
+ 23802 0
= 33850 139
imp 33851 95
all 33852
imp 33853 95
+ 1074 0
= 33855 23802
imp 33856 95
all 33857
imp 33858 95
+ 23802 11
= 33860 139
spec 33857 11 2537
+ 1074 21
= 33863 19701
+ 28198 0
= 33863 33865
= 33863 0
+ 8 23832
+ 0 33868
+ 538 119
+ 28198 19498
= 0 33871
= 33871 0
+ 33600 19701
+ 33602 33532
= 33875 0
+ 0 23832
+ 8 33877
spec 35 23832 17295
+ 258 19701
+ 8 33880
+ 575 33532
+ 20 33882
= 33883 28
= 33882 0
+ 0 23802
+ 8 1074
= 33887 11
spec 28499 118 28500
refl 33886
law 33890
subst 33888 23802 23832 33889 33891
+ 582 11
+ 8 12696
= 33893 33894
all 33895
spec 37 258 2537
spec 33896 0 33897
spec 10679 118 33898
subst 33885 33886 33877 33892 33899
refl 33881
law 33901
subst 33884 33880 33877 33900 33902
+ 33602 0
+ 20 10677
= 33904 33905
spec 10371 258 10372
spec 33906 19701 33907
subst 33876 33881 33878 33903 33908
subst 33876 33878 33869 33879 33909
+ 33600 119
+ 33602 19498
= 33912 33904
refl 33911
law 33914
subst 33913 119 19701 33186 33915
+ 0 19498
= 33871 33917
refl 33870
law 33919
subst 33918 538 33600 33705 33920
subst 33873 33911 33874 33916 33921
subst 33873 33874 33869 33910 33922
subst 33872 33870 33869 33923 33920
+ 23832 16
+ 133 575
+ 33926 19374
= 33927 0
+ 0 33600
+ 118 33929
+ 8 33602
+ 133 33931
= 33932 0
+ 118 33600
+ 0 33934
+ 133 33602
+ 8 33936
= 33937 11
spec 19449 258 19455
refl 33935
law 33940
subst 33938 33934 33868 33939 33941
spec 19394 33600 19460
subst 33933 33935 33869 33942 33943
+ 258 16
+ 118 33945
+ 575 19374
+ 133 33947
= 33948 134
= 33947 0
+ 0 538
+ 8 28198
= 33952 11
refl 33951
law 33954
subst 33953 538 33600 33705 33955
spec 10679 8 33898
subst 33950 33951 33929 33956 33957
refl 33946
law 33959
subst 33949 33945 33929 33958 33960
+ 33926 0
+ 133 10677
= 33962 33963
spec 19486 258 19487
spec 33964 16 33965
subst 33928 33946 33930 33961 33966
subst 33928 33930 33869 33944 33967
+ 23832 11
+ 33926 21
= 33970 33962
refl 33969
law 33972
subst 33971 11 16 17302 33973
= 33863 19523
refl 33860
law 33976
subst 33975 23802 23832 33889 33977
subst 33867 33969 33925 33974 33978
subst 33867 33925 33869 33968 33979
subst 33867 33869 33870 33924 33980
subst 33866 119 20 33591 33981
subst 33864 538 133 33581 33982
mp 33861 33862 33983
intro 33984
mp 33859 2537 33985
intro 33986
gen 33987
mp 122 2537 33988
intro 33989
dne 33990
mp 33854 2537 33991
intro 33992
gen 33993
mp 137 2537 33994
intro 33995
dne 33996
intro 33997
intro 33998
gen 33999
gen 34000
gen 34001
gen 34002
mp 151 33849 34003
intro 34004
= 19392 20
spec 3262 11 2537
+ 258 21
= 34008 0
= 34008 16
= 0 25873
subst 34011 19498 118 2537 26003
subst 11536 118 19498 34012 22323
+ 0 33532
+ 25873 8
= 0 34015
= 34015 0
+ 26177 8
= 34018 0
+ 8 12182
spec 35 133 17295
+ 20 538
= 34022 28
spec 23142 0 23143
refl 19393
law 34025
subst 34023 134 12182 34024 34026
+ 26177 0
= 34028 10675
spec 10371 133 10372
spec 34029 0 34030
subst 34019 19393 34020 34027 34031
subst 34019 34020 34014 34021 34032
= 34015 16
spec 23142 8 23143
refl 19499
law 34036
subst 34034 19498 33532 34035 34037
subst 34017 33535 34014 34033 34038
subst 34016 19499 34014 34039 34037
+ 133 16
+ 258 19374
= 34042 0
+ 8 25873
= 34044 11
refl 33917
law 34046
subst 34045 19498 33532 34035 34047
spec 10680 0 10681
spec 19452 8 34049
subst 34043 33917 34014 34048 34050
= 34008 3260
refl 19392
law 34053
subst 34052 11 16 17302 34054
subst 34009 34041 34014 34051 34055
subst 34009 34014 19499 34040 34056
subst 34010 19498 118 34013 34057
subst 34009 119 20 33591 34058
mp 34006 34007 34059
intro 34060
mp 3264 2537 34061
intro 34062
gen 34063
mp 122 2537 34064
intro 34065
dne 34066
mp 27895 2537 34067
intro 34068
gen 34069
mp 122 2537 34070
intro 34071
dne 34072
intro 34073
intro 34074
gen 34075
gen 34076
gen 34077
mp 132 34005 34078
intro 34079
= 19802 0
spec 112 1 2537
= 23184 0
subst 34083 8 0 2537 30815
mp 34081 34082 34084
intro 34085
intro 34086
gen 34087
gen 34088
mp 117 34080 34089
intro 34090
= 1570 199
spec 106 57 2537
= 0 9
subst 34094 199 295 19814 33334
subst 19800 295 199 34095 19274
mp 34092 34093 34096
intro 34097
gen 34098
mp 109 34091 34099
intro 34100
spec 101 0 2537
mp 6 34102 11729
intro 34103
gen 34104
mp 104 34101 34105
intro 34106
spec 96 1 2537
mp 3 34108 19806
intro 34109
gen 34110
mp 99 34107 34111
intro 34112
* 75 199
* 8 199
* 20 34115
= 34114 34116
imp 90 34117
all 34118
* 65 1
* 8 51
= 34120 34121
ind 90
* 75 1
= 34124 0
* 8 1
= 13940 76
= 0 34126
mul0 0
law 34129
refl 51
law 34131
subst 34128 51 1 34130 34132
refl 34126
law 34134
subst 34127 1 51 34133 34135
= 0 13940
mul0 8
law 34138
subst 34137 34126 1 34139 34135
subst 11698 34126 34121 34136 34140
mul0 65
law 34142
subst 34125 1 34121 34141 34143
mp 34122 34123 34144
* 412 9
= 34146 0
+ 88 75
* 412 8
+ 34149 412
= 34150 0
+ 89 75
+ 31443 412
= 34153 0
+ 65 8
* 20 34155
+ 75 20
* 118 34157
= 34158 317
* 20 9
= 0 34160
mulS 8 0
law 34162
refl 34115
law 34164
subst 34161 34115 34155 34163 34165
refl 34156
law 34167
subst 34159 34155 34115 34166 34168
= 0 34158
* 118 2086
+ 31443 317
= 34171 34172
spec 17265 65 17266
spec 34173 8 34174
subst 34170 34156 34152 34175 34168
subst 34154 34156 34116 34169 34176
= 34150 17253
refl 34148
law 34179
subst 34178 88 89 2537 34180
subst 34151 34152 34116 34177 34181
mulS 75 0
law 34183
subst 34147 34148 34116 34182 34184
intro 34185
gen 34186
mp 34119 34145 34187
gen 34188
gen 34189
mp 93 34113 34190
intro 34191
* 1578 8
= 34193 0
* 0 21
* 8 1578
= 34196 0
+ 10632 70
+ 14775 14823
= 34199 0
+ 76 70
+ 154 14823
= 34202 12425
spec 72 0 2537
spec 71 8 34204
refl 34201
law 34206
subst 34203 70 65 34205 34207
+ 0 14823
= 34199 34209
spec 71 20 34204
refl 34198
law 34212
subst 34210 10632 76 34211 34213
subst 34200 34201 83 34208 34214
* 8 119
+ 14775 65
= 34216 34217
spec 79 20 28443
spec 34218 8 34219
subst 34197 34198 83 34215 34220
* 1578 0
* 0 1578
= 34222 34223
spec 72 21 2537
spec 34224 0 34225
subst 34194 34195 83 34221 34226
gen 34227
gen 34228
gen 34229
mp 87 34192 34230
intro 34231
* 20 33358
* 20 199
+ 75 34234
= 34233 34235
imp 78 34236
all 34237
* 8 2
+ 65 34126
= 34239 34240
ind 78
* 20 19802
= 34243 0
= 75 0
+ 65 1
+ 75 1
= 34247 2086
refl 34246
law 34249
subst 34248 1 34126 34140 34250
= 0 34247
add0 65
law 34253
subst 34252 34246 65 34254 34250
subst 34245 34246 34240 34251 34255
= 34243 76
refl 34239
law 34258
subst 34257 2 0 19806 34259
subst 34244 65 34240 34256 34260
mp 34241 34242 34261
* 118 33372
= 34263 0
* 20 12
s 21
* 118 34266
= 34267 0
+ 74 20
* 118 21
+ 34270 118
= 34271 0
+ 77 20
+ 412 154
+ 34274 118
= 34275 0
+ 76 20
+ 75 34277
+ 154 118
+ 412 34279
= 34280 1930
* 118 9
= 0 34282
mulS 20 0
law 34284
refl 34234
law 34286
subst 34283 34234 34277 34285 34287
refl 34278
law 34289
subst 34281 34277 34234 34288 34290
+ 34274 0
+ 412 12425
= 34292 34293
+ 11792 0
+ 1209 11
= 34295 34296
all 34297
spec 26 75 2537
spec 34298 76 34299
spec 34294 20 34300
subst 34276 34278 34235 34291 34301
= 34271 19701
refl 34269
law 34304
subst 34303 74 77 2537 34305
subst 34272 34273 34235 34302 34306
mulS 20 11
law 34308
subst 34268 34269 34235 34307 34309
= 34263 317
addS 8 0
law 34312
refl 34233
law 34314
subst 34311 33358 12 34313 34315
subst 34264 34265 34235 34310 34316
intro 34317
gen 34318
mp 34238 34262 34319
gen 34320
gen 34321
mp 81 34232 34322
intro 34323
= 34115 32267
imp 71 34325
all 34326
= 51 54
ind 71
= 34126 0
= 0 11732
spec 55 0 2537
refl 54
law 34333
subst 34331 54 1 34332 34334
subst 34330 1 54 34335 34130
mp 34328 34329 34336
= 34160 0
= 34157 0
+ 70 8
* 9 20
= 0 34341
spec 68 0 2537
spec 67 8 34343
refl 32267
law 34345
subst 34342 32267 34340 34344 34346
= 34157 45
refl 34155
law 34349
subst 34348 65 70 2537 34350
subst 34339 34340 32267 34347 34351
subst 34338 34155 32267 34352 34163
intro 34353
gen 34354
mp 34327 34337 34355
gen 34356
mp 73 34324 34357
intro 34358
* 9 199
+ 34115 199
= 34360 34361
imp 67 34362
all 34363
+ 51 1
= 32385 34365
ind 67
= 32389 0
+ 34126 1
= 0 34369
add0 51
law 34371
refl 34365
law 34373
subst 34370 34365 51 34372 34374
subst 11698 51 34365 34375 34133
subst 34368 1 34365 34376 32393
mp 34366 34367 34377
* 174 9
= 34379 0
+ 12088 174
= 34381 0
+ 66 9
+ 75 8
+ 34384 174
= 34385 0
+ 66 8
s 34387
+ 34384 20
s 34389
= 34390 0
+ 34155 0
s 34392
+ 34157 8
s 34394
= 34395 0
+ 34155 199
+ 34157 9
= 34398 33360
refl 34397
law 34400
subst 34399 34155 34115 34166 34401
= 0 34398
addS 34155 0
law 34404
subst 34403 34397 34393 34405 34401
subst 34396 34397 34361 34402 34406
= 34390 199
+ 34384 0
+ 2086 8
= 34409 34410
+ 508 0
+ 1930 8
= 34412 34413
all 34414
spec 32 65 2537
spec 34415 0 34416
spec 34411 8 34417
refl 34388
law 34419
subst 34408 34387 34392 34418 34420
subst 34391 34393 34361 34407 34421
addS 66 8
law 34423
subst 34386 34388 34361 34422 34424
= 34381 33364
subst 34426 64 66 2537 32513
subst 34382 34383 34361 34425 34427
mulS 9 0
law 34429
subst 34380 32511 34361 34428 34430
intro 34431
gen 34432
mp 34364 34378 34433
gen 34434
mp 69 34359 34435
intro 34436
* 57 199
= 34438 199
imp 62 34439
all 34440
= 16650 1
ind 62
mul0 57
law 34444
mp 34442 34443 34445
* 57 9
= 34447 0
+ 61 57
+ 224 57
= 34450 0
+ 61 1
s 34452
+ 224 1
s 34454
= 34455 0
s 61
= 225 199
refl 34457
law 34459
subst 34458 61 0 2537 34460
= 34455 199
add0 61
law 34463
refl 34453
law 34465
subst 34462 34452 61 34464 34466
subst 34456 34457 199 34461 34467
addS 61 1
law 34469
subst 34451 34453 199 34468 34470
mulS 57 0
law 34472
subst 34448 34449 199 34471 34473
intro 34474
gen 34475
mp 34441 34446 34476
mp 63 34437 34477
intro 34478
= 28393 0
+ 51 0
+ 34126 8
= 34482 0
= 34482 16
refl 34481
law 34485
subst 34484 51 1 34130 34486
subst 34483 5 0 11729 34487
mulS 0 1
law 34489
subst 34480 34481 0 34488 34490
gen 34491
mp 60 34479 34492
intro 34493
* 1 199
= 34495 1
imp 55 34496
all 34497
* 1 1
= 34499 1
ind 55
mul0 1
law 34502
mp 34500 34501 34503
* 1 9
= 34505 0
+ 54 1
+ 11732 1
= 34508 0
add0 54
law 34510
subst 34509 54 1 2537 34511
mulS 1 0
law 34513
subst 34506 34507 1 34512 34514
intro 34515
gen 34516
mp 34498 34504 34517
mp 56 34494 34518
intro 34519
gen 34130
mp 53 34520 34521
intro 34522
= 119 28
imp 34524 13792
= 134 11
imp 34526 11812
all 34527
spec 43 20 2537
spec 34528 8 34529
spec 34525 0 34530
= 141 0
= 19435 0
spec 17 8 19273
subst 34533 16 11 34534 2537
subst 34532 45 11 34535 19704
mp 39 34531 34536
intro 34537
gen 34538
gen 34539
gen 34540
mp 50 34523 34541
intro 34542
+ 20 199
= 34544 33358
imp 34545 40
imp 41 34546
all 34547
= 19802 2
imp 34549 110
ind 41
subst 34083 2 0 19806 2537
subst 2160 19802 0 34552 33377
intro 34553
mp 34550 34551 34554
= 33415 12
inj 28 11
law 34557
+ 118 9
= 34559 0
subst 34560 33358 12 34313 2537
= 0 34559
addS 20 0
law 34563
refl 34544
law 34565
subst 34562 34544 33415 34564 34566
subst 33418 34544 12 34561 34567
mp 34556 34558 34568
mp 39 2537 34569
intro 34570
intro 34571
gen 34572
mp 34548 34555 34573
gen 34574
gen 34575
mp 44 34543 34576
intro 34577
+ 118 21
= 34579 0
+ 1578 8
= 34581 0
+ 19374 0
+ 19526 0
= 34584 19390
spec 10371 20 10372
spec 34585 0 34586
= 34581 16
spec 19702 8 19703
refl 22
law 34590
subst 34588 21 19374 34589 34591
subst 34582 34583 34 34587 34592
= 0 34581
+ 1578 0
= 34595 19389
spec 19501 8 19502
spec 34596 0 34597
subst 34594 22 23 34598 34591
subst 34580 22 34 34593 34599
gen 34600
gen 34601
gen 34602
mp 38 34578 34603
intro 34604
+ 20 16
+ 141 20
= 0 34607
spec 19501 0 19502
spec 10370 8 34609
refl 29
law 34611
subst 34608 29 34606 34610 34612
= 34579 119
refl 23
law 34615
subst 34614 11 16 17302 34616
subst 34580 34606 29 34613 34617
subst 34582 23 29 34618 34598
gen 34619
gen 34620
gen 34621
mp 33 34605 34622
intro 34623
+ 21 199
+ 20 33358
= 34625 34626
imp 24 34627
all 34628
+ 11 1
+ 8 2
= 34630 34631
ind 24
+ 21 1
= 34634 0
= 21 28
= 0 19802
refl 2
law 34638
subst 34637 2 0 19806 34639
refl 11
law 34641
subst 34636 0 2 34640 34642
add0 11
law 34644
subst 34635 11 34631 34643 34645
mp 34632 34633 34646
+ 1578 9
= 34648 0
s 22
s 34581
= 34651 0
s 23
s 34579
= 34654 0
+ 20 12
+ 118 34266
= 34657 119
= 0 33372
subst 34659 33358 12 34313 33388
refl 34656
law 34661
subst 34658 12 33358 34660 34662
= 0 34657
addS 20 11
law 34665
subst 34664 34656 34653 34666 34662
subst 34655 34656 34626 34663 34667
= 34651 199
refl 34650
law 34670
subst 34669 22 23 2537 34671
subst 34652 34653 34626 34668 34672
addS 21 0
law 34674
subst 34649 34650 34626 34673 34675
intro 34676
gen 34677
mp 34629 34647 34678
gen 34679
gen 34680
mp 27 34624 34681
intro 34682
= 33358 30786
imp 17 34684
all 34685
= 2 5
ind 17
+ 1 8
= 0 34689
refl 5
law 34691
subst 34690 5 0 11729 34692
subst 34081 0 5 34693 19806
mp 34687 34688 34694
= 34266 0
s 16
= 0 30789
spec 14 0 2537
spec 13 8 34699
subst 34698 30786 34697 34700 30835
= 34266 199
refl 12
law 34703
subst 34702 11 16 2537 34704
subst 34696 34697 30786 34701 34705
subst 33373 12 30786 34706 34313
intro 34707
gen 34708
mp 34686 34695 34709
gen 34710
mp 19 34683 34711
intro 34712
+ 9 199
s 33358
= 34714 34715
imp 13 34716
all 34717
+ 199 1
= 34719 19801
ind 13
+ 9 1
= 34722 0
subst 33311 0 2 34640 33334
add0 199
law 34725
subst 34723 199 19801 34724 34726
mp 34720 34721 34727
+ 174 9
= 34729 0
s 10
s 30792
= 34732 0
s 12
s 34266
= 34735 199
refl 34734
law 34737
subst 34736 12 33358 34660 34738
= 34732 199
refl 34731
law 34741
subst 34740 10 12 2537 34742
subst 34733 34734 34715 34739 34743
addS 9 0
law 34745
subst 34730 34731 34715 34744 34746
intro 34747
gen 34748
mp 34718 34728 34749
gen 34750
mp 15 34713 34751
intro 34752
+ 1 199
= 34754 199
imp 6 34755
all 34756
= 7866 1
ind 6
mp 34758 34759 7873
+ 1 9
= 34761 0
s 5
s 34689
= 34764 199
refl 34763
law 34766
subst 34765 5 0 2537 34767
addS 1 0
law 34769
subst 34762 34763 199 34768 34770
intro 34771
gen 34772
mp 34757 34760 34773
mp 7 34753 34774
intro 34775
gen 19806
mp 4 34776 34777"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))) → ((∀ n6 : Nat, (((((n0 * n3) * n4) + n6) = n5) → False)) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3))) + n0)))))))) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) * n3))) + n1)))))))) → (∃ n2 : Nat, ((n0 + n2) = n1)))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0)) → (((∃ n6 : Nat, (((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → ((n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))) → (∃ n6 : Nat, ((((n0 * n3) * n4) + n6) = n5)))))))))))))))) :=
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
