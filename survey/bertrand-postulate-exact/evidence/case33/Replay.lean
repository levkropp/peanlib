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
* 2 1
+ 3 0
* 2 4
+ 5 0
* 2 6
+ 7 0
* 2 8
+ 9 0
* 2 10
+ 11 0
* 2 12
+ 13 0
* 2 14
+ 15 0
* 2 16
+ 17 0
* 2 18
+ 19 0
v n0
+ 20 21
v n6
= 22 23
bot
imp 24 25
all 26
imp 27 25
v n5
* 29 29
+ 30 21
* 2 23
= 31 32
imp 33 25
all 34
imp 35 25
s 32
+ 37 21
s 29
* 39 39
= 38 40
imp 41 25
all 42
imp 43 25
imp 44 25
imp 36 45
imp 46 25
s 2
= 48 0
v n3
= 50 0
imp 49 51
+ 1 21
= 53 48
imp 54 25
all 55
imp 56 25
v n1
s 58
+ 59 21
= 60 48
imp 61 25
all 62
imp 63 25
v n4
* 48 65
+ 66 21
= 67 32
imp 68 25
imp 64 69
imp 70 25
imp 71 25
all 72
imp 73 25
imp 57 74
imp 75 25
imp 52 76
imp 77 25
+ 2 21
* 1 58
s 80
= 79 81
imp 82 25
all 83
imp 84 25
v n2
* 21 81
+ 87 1
= 86 88
imp 89 25
all 90
imp 91 25
imp 92 25
imp 85 93
imp 94 25
s 86
+ 96 21
v n9
= 97 98
imp 99 25
all 100
imp 101 25
* 96 50
s 103
= 60 104
imp 105 25
all 106
imp 107 25
* 21 104
+ 109 58
= 65 110
imp 111 25
all 112
imp 113 25
imp 114 25
imp 108 115
imp 116 25
v n10
* 2 118
* 58 119
s 120
+ 121 21
s 96
* 123 50
s 124
= 122 125
imp 126 25
all 127
imp 128 25
* 21 125
+ 130 120
= 65 131
imp 132 25
all 133
imp 134 25
imp 135 25
imp 129 136
imp 137 25
imp 117 138
imp 102 139
all 140
all 141
+ 39 21
v n7
s 144
* 145 58
s 146
= 143 147
imp 148 25
all 149
imp 150 25
* 21 147
+ 152 29
= 86 153
imp 154 25
all 155
imp 156 25
imp 157 25
imp 151 158
imp 159 25
imp 160 25
imp 142 161
imp 162 25
imp 163 25
imp 95 164
imp 165 25
imp 166 25
all 167
imp 168 25
imp 169 25
all 170
imp 171 25
v n8
= 97 173
imp 174 25
all 175
imp 176 25
s 48
* 58 178
s 179
+ 180 21
= 181 125
imp 182 25
all 183
imp 184 25
+ 130 179
= 65 186
imp 187 25
all 188
imp 189 25
imp 190 25
imp 185 191
imp 192 25
imp 117 193
imp 177 194
all 195
all 196
s 65
+ 198 21
s 23
* 200 58
s 201
= 199 202
imp 203 25
all 204
imp 205 25
* 21 202
+ 207 65
= 86 208
imp 209 25
all 210
imp 211 25
imp 212 25
imp 206 213
imp 214 25
imp 215 25
imp 197 216
imp 217 25
imp 218 25
imp 95 219
imp 220 25
imp 221 25
all 222
imp 223 25
imp 224 25
all 225
imp 226 25
= 97 118
imp 228 25
all 229
imp 230 25
imp 231 194
all 232
all 233
s 50
+ 235 21
s 173
* 237 58
s 238
= 236 239
imp 240 25
all 241
imp 242 25
* 21 239
+ 244 50
= 86 245
imp 246 25
all 247
imp 248 25
imp 249 25
imp 243 250
imp 251 25
imp 252 25
imp 234 253
imp 254 25
imp 255 25
imp 95 256
imp 257 25
imp 258 25
all 259
imp 260 25
imp 261 25
all 262
imp 263 25
s 178
s 265
s 266
s 267
s 268
s 269
s 270
s 271
s 272
s 273
s 274
s 275
s 276
s 277
s 278
s 279
s 280
s 281
s 282
s 283
s 284
s 285
s 286
s 287
s 288
s 289
s 290
s 291
s 292
= 65 293
* 23 50
* 295 86
+ 296 21
= 297 58
imp 298 25
all 299
imp 300 25
imp 294 301
imp 264 302
imp 227 303
imp 172 304
imp 78 305
imp 47 306
imp 28 307
all 308
all 309
all 310
all 311
all 312
all 313"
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
+ 1758 57
+ 1757 57
= 1762 1763
s 1760
= 1765 1763
* 222 8
+ 1767 0
* 20 1768
* 222 75
+ 1770 76
= 1769 1771
all 1772
all 1773
all 1774
* 1598 1594
= 1776 1615
+ 1648 1598
= 1778 1664
* 1598 1609
= 1780 1664
+ 1747 1598
= 1782 1763
* 1598 1642
= 1784 1763
+ 1604 1594
= 1786 1615
* 1594 1598
= 1788 1615
+ 1648 1594
= 1790 1659
* 1594 1620
= 1792 1659
+ 1736 1594
= 1794 1747
* 1594 1664
= 1796 1747
* 222 1747
+ 1798 1
+ 1799 1594
* 222 1752
+ 1801 1
= 1800 1802
* 1594 1752
= 1804 1802
* 1594 1802
* 222 1802
+ 1807 1
= 1806 1808
+ 1808 57
+ 1807 57
= 1810 1811
* 1594 1594
= 1813 1604
* 1594 1615
= 1815 1648
* 1594 1648
= 1817 1714
* 1719 1594
* 222 1719
+ 1820 1
= 1819 1821
+ 1719 1615
= 1823 1752
+ 1821 1648
= 1825 1802
* 222 1821
+ 1827 1
+ 1828 1719
= 1829 1811
* 1719 1609
= 1831 1811
* 1609 1594
= 1833 1637
+ 1637 1594
= 1835 1648
+ 1692 1609
= 1837 1719
* 1609 1609
= 1839 1719
* 57 1594
= 1841 1594
* 57 1609
= 1843 1609
* 1594 1604
= 1845 1626
* 1594 1626
= 1847 1670
* 1594 1670
= 1849 1758
* 1594 1758
* 222 1758
+ 1852 1
= 1851 1853
* 1594 1853
* 222 1853
+ 1856 1
= 1855 1857
* 1853 1594
= 1859 1857
* 1758 1594
= 1861 1853
* 1670 1594
= 1863 1758
* 1626 1594
= 1865 1670
* 1604 1594
= 1867 1626
+ 1802 57
+ 1801 57
= 1869 1870
+ 1870 57
= 1872 1853
+ 1811 1598
= 1874 1857
* 1594 1857
* 222 1857
+ 1877 1
= 1876 1878
* 1857 1594
= 1880 1878
+ 403 0
= 1882 20
imp 1883 95
all 1884
imp 1885 95
* 9 9
= 175 1887
imp 1888 95
all 1889
imp 1890 95
imp 1891 95
imp 1886 1892
imp 1893 95
imp 1894 1891
all 1895
all 1896
+ 1763 57
* 222 1675
+ 1899 1
= 1898 1900
s 1765
= 1902 1900
* 1900 1594
* 222 1900
+ 1905 1
= 1904 1906
* 1900 1604
* 222 1906
+ 1909 1
= 1908 1910
* 1900 1626
* 222 1910
+ 1913 1
= 1912 1914
+ 1900 1594
* 222 1681
+ 1917 1
= 1916 1918
+ 1906 1604
* 222 1918
+ 1921 1
= 1920 1922
+ 1910 1626
* 222 1922
+ 1925 1
= 1924 1926
+ 1914 1675
* 222 1926
+ 1929 57
= 1928 1930
* 222 1914
+ 1932 1
+ 1933 1900
* 222 1930
+ 1935 1
= 1934 1936
* 1900 1675
= 1938 1936
* 1900 1900
* 222 1936
+ 1941 1
= 1940 1942
+ 1918 1598
* 222 1686
+ 1945 57
= 1944 1946
+ 1922 1620
* 222 1946
+ 1949 57
= 1948 1950
+ 1926 1664
* 222 1950
+ 1953 57
= 1952 1954
+ 1946 57
* 222 1692
+ 1957 1
= 1956 1958
+ 1950 57
* 222 1958
+ 1961 1
= 1960 1962
+ 1954 57
* 222 1962
+ 1965 1
= 1964 1966
+ 1930 1752
* 222 1966
+ 1969 1
= 1968 1970
+ 1936 1802
* 222 1970
+ 1973 1
= 1972 1974
+ 1942 1808
* 222 1974
+ 1977 1
= 1976 1978
* 1609 1604
= 1980 1692
* 1609 1626
= 1982 1958
* 1609 1670
= 1984 1962
* 1609 1758
= 1986 1966
* 1609 1853
= 1988 1970
* 1609 1857
= 1990 1974
* 1609 1878
= 1992 1978
* 1594 1878
* 222 1878
+ 1995 1
= 1994 1996
* 1594 1996
* 222 1996
+ 1999 1
= 1998 2000
+ 1626 1594
= 2002 1637
* 1594 1609
= 2004 1637
* 1996 1594
= 2006 2000
* 1878 1594
= 2008 1996
imp 192 95
imp 2010 210
all 2011
all 2012
= 625 118
imp 2014 95
all 2015
imp 2016 95
s 152
+ 2018 0
= 2019 154
imp 2020 95
all 2021
imp 2022 95
imp 114 2023
imp 304 2024
imp 2017 2025
all 2026
all 2027
all 2028
all 2029
+ 412 0
= 2031 154
imp 2032 95
all 2033
imp 2034 95
imp 2035 114
imp 556 2036
all 2037
all 2038
all 2039
* 1594 1714
* 222 1714
+ 2042 1
= 2041 2043
* 1594 2043
* 222 2043
+ 2046 1
= 2045 2047
* 1594 2047
* 222 2047
+ 2050 1
= 2049 2051
* 1594 2051
* 222 2051
+ 2054 1
= 2053 2055
* 1594 2055
* 222 2055
+ 2058 1
= 2057 2059
+ 1609 1598
= 2061 1626
+ 1637 1615
= 2063 1670
+ 1692 1648
= 2065 1758
+ 1958 1714
= 2067 1853
+ 1962 2043
= 2069 1857
+ 1966 2047
= 2071 1878
+ 1970 2051
= 2073 1996
+ 1974 2055
= 2075 2000
+ 1978 2059
* 222 2000
+ 2078 1
= 2077 2079
* 1594 2000
= 2081 2079
= 76 8
imp 2083 95
all 2084
imp 2085 95
imp 198 114
imp 2086 2087
all 2088
all 2089
imp 993 1169
imp 2091 95
imp 2092 95
imp 238 2093
imp 2094 95
imp 2095 95
all 2096
imp 2097 95
imp 2098 95
all 2099
imp 2100 95
imp 1020 110
imp 2101 2102
all 2103
all 2104
all 2105
all 2106
= 175 753
imp 2108 95
all 2109
imp 2110 95
imp 2111 1048
all 2112
all 2113
* 852 8
s 2115
= 625 2116
imp 2117 95
all 2118
imp 2119 95
* 0 2116
+ 2121 133
= 20 2122
imp 2123 95
all 2124
imp 2125 95
imp 2126 95
imp 2120 2127
imp 2128 95
imp 2129 95
imp 2114 2130
imp 2131 95
imp 2132 95
imp 238 2133
imp 2134 95
imp 2135 95
all 2136
imp 2137 95
imp 2138 95
all 2139
imp 2140 95
imp 1156 1009
imp 2142 95
imp 2143 95
imp 238 2144
imp 2145 95
imp 2146 95
all 2147
imp 2148 95
imp 2149 95
all 2150
imp 2151 95
imp 2152 2086
imp 2141 2153
imp 138 2154
all 2155
all 2156
all 2157
all 2158
all 2159
imp 851 308
all 2161
all 2162
imp 308 2163
all 2164
= 295 258
imp 2166 95
all 2167
imp 2168 95
imp 2152 114
imp 2141 2170
imp 138 2171
imp 2169 2172
all 2173
all 2174
all 2175
all 2176
all 2177
+ 75 0
= 2179 118
imp 2180 95
imp 486 2181
imp 2182 95
imp 2183 95
all 2184
imp 2185 95
imp 2186 95
all 2187
imp 2188 95
imp 308 2189
all 2190
all 2191
= 20 1
= 0 118
imp 2193 2194
+ 317 8
= 2196 133
imp 2197 95
all 2198
imp 2199 95
imp 2200 95
imp 486 2201
imp 2202 95
imp 556 2203
imp 2204 95
imp 2195 2205
imp 2206 95
imp 2183 2207
all 2208
all 2209
all 2210
all 2211
= 8 1
= 0 20
imp 2213 2214
+ 76 8
= 2216 118
imp 2217 95
all 2218
imp 2219 95
imp 2220 95
imp 442 2221
imp 2222 95
imp 304 2223
imp 2224 95
imp 2215 2225
imp 2226 95
imp 2227 95
all 2228
imp 2229 95
all 2230
all 2231
= 728 258
imp 2233 95
all 2234
imp 2235 95
+ 1209 20
= 2237 258
imp 2238 95
imp 2236 2239
imp 2240 95
= 10 258
imp 2242 95
all 2243
imp 2244 95
* 133 8
+ 2246 0
= 2247 258
imp 2248 95
imp 2245 2249
imp 2250 95
= 118 8
= 20 0
imp 2253 95
imp 2252 2254
imp 2255 95
imp 2251 2256
imp 2241 2257
all 2258
all 2259
all 2260
all 2261
all 2262
all 2263
imp 2193 2213
= 10 133
imp 2266 95
all 2267
imp 2268 95
= 2031 133
imp 2270 95
imp 2269 2271
imp 2272 95
imp 2273 95
all 2274
imp 2275 95
imp 556 2276
imp 2277 95
imp 2265 2278
imp 2279 95
imp 2207 2183
imp 2280 2281
imp 556 2282
all 2283
all 2284
all 2285
all 2286
imp 2207 2180
imp 2280 2288
all 2289
all 2290
all 2291
all 2292
imp 2213 197
imp 304 2186
imp 2295 95
imp 2294 2296
imp 2297 95
all 2181
imp 2299 95
imp 2298 2300
all 2301
all 2302
all 2303
= 1600 1
= 133 1
imp 2305 2306
= 295 1600
imp 2308 95
all 2309
imp 2310 95
= 10 1600
imp 2312 95
all 2313
imp 2314 95
* 1600 258
+ 2316 0
* 222 753
= 2317 2318
imp 2319 95
imp 2315 2320
imp 2321 95
imp 2322 95
all 2323
imp 2324 95
imp 2311 2325
imp 2326 95
imp 2307 2327
imp 2328 95
* 8 1606
s 2330
+ 2331 0
= 2332 264
imp 2333 95
all 2334
imp 2335 95
+ 269 2330
= 133 2337
imp 2338 95
all 2339
imp 2340 95
imp 2341 95
imp 2336 2342
imp 2343 95
imp 257 2344
imp 1454 2345
all 2346
all 2347
= 1327 1460
imp 2349 95
all 2350
imp 2351 95
+ 1465 575
= 20 2353
imp 2354 95
all 2355
imp 2356 95
imp 2357 95
imp 2352 2358
imp 2359 95
imp 2360 95
imp 2348 2361
imp 2362 95
imp 2363 95
imp 238 2364
imp 2365 95
imp 2366 95
all 2367
imp 2368 95
imp 2369 95
all 2370
imp 2371 95
= 175 1492
imp 2373 95
all 2374
imp 2375 95
imp 2376 2345
all 2377
all 2378
s 1356
* 2380 8
s 2381
= 1380 2382
imp 2383 95
all 2384
imp 2385 95
* 0 2382
+ 2387 258
= 20 2388
imp 2389 95
all 2390
imp 2391 95
imp 2392 95
imp 2386 2393
imp 2394 95
imp 2395 95
imp 2379 2396
imp 2397 95
imp 2398 95
imp 238 2399
imp 2400 95
imp 2401 95
all 2402
imp 2403 95
imp 2404 95
all 2405
imp 2406 95
imp 746 1376
all 2408
all 2409
imp 2410 840
imp 2411 95
imp 2412 95
imp 238 2413
imp 2414 95
imp 2415 95
all 2416
imp 2417 95
imp 2418 95
all 2419
imp 2420 95
+ 1110 0
= 2422 8
imp 2423 95
all 2424
imp 2425 95
* 1600 20
+ 2427 0
= 2428 2318
imp 2429 95
all 2430
imp 2431 95
* 1110 133
+ 2433 0
= 2434 118
imp 2435 95
all 2436
imp 2437 95
imp 2432 2438
imp 2426 2439
imp 2421 2440
imp 2407 2441
imp 2372 2442
imp 2329 2443
all 2444
all 2445
all 2446
all 2447
all 2448
all 2449
all 2450
all 2451
* 1620 1594
= 2453 1659
+ 1659 1598
= 2455 1675
+ 1736 1620
+ 1899 57
= 2457 2458
* 1620 1609
= 2460 2458
+ 2458 1598
+ 1945 1
= 2462 2463
* 222 2458
+ 2465 1
+ 2466 1620
* 222 2463
+ 2468 57
= 2467 2469
* 1620 1642
= 2471 2469
* 1626 1604
= 2473 1758
* 1626 1626
= 2475 1853
* 1626 1670
= 2477 1857
+ 1853 1594
* 222 1763
+ 2480 1
= 2479 2481
+ 1857 1604
* 222 2481
+ 2484 1
= 2483 2485
+ 1878 1626
* 222 2485
+ 2488 1
= 2487 2489
* 1626 1763
= 2491 2489
+ 57 1604
= 2493 1609
+ 1594 1626
= 2495 1637
+ 1604 1670
= 2497 1692
+ 1631 1763
* 222 1697
+ 2500 1
= 2499 2501
+ 1686 2481
* 222 2501
+ 2504 57
= 2503 2505
+ 2463 2485
* 222 2505
+ 2508 1
= 2507 2509
+ 2469 2489
* 222 2509
+ 2512 57
= 2511 2513
+ 57 2501
+ 2500 57
= 2515 2516
+ 1594 2505
* 222 2516
+ 2519 57
= 2518 2520
+ 1609 2509
* 222 2520
+ 2523 57
= 2522 2524
+ 1637 2513
* 222 2524
+ 2527 57
= 2526 2528
* 1598 1637
= 2530 1747
+ 1799 1598
= 2532 1870
* 1598 1697
= 2534 1870
* 222 1870
+ 2536 1
+ 2537 1598
+ 1856 57
= 2538 2539
* 1598 2516
= 2541 2539
+ 1853 57
+ 1852 57
= 2543 2544
+ 2539 57
* 222 2544
+ 2547 1
= 2546 2548
* 222 2539
+ 2550 1
+ 2551 1598
* 222 2548
+ 2553 57
= 2552 2554
* 1598 2520
= 2556 2554
+ 2548 57
+ 2547 57
= 2558 2559
+ 2554 57
* 222 2559
+ 2562 1
= 2561 2563
* 222 2554
+ 2565 1
+ 2566 1598
* 222 2563
+ 2568 57
= 2567 2569
* 1598 2524
= 2571 2569
+ 2563 57
+ 2562 57
= 2573 2574
+ 2569 57
* 222 2574
+ 2577 1
= 2576 2578
* 222 2569
+ 2580 1
+ 2581 1598
* 222 2578
+ 2583 57
= 2582 2584
* 1598 2528
= 2586 2584
+ 1670 1594
= 2588 1681
* 1594 1631
= 2590 1681
* 1594 1681
= 2592 1918
+ 2544 1594
+ 2480 57
= 2594 2595
+ 2559 1604
* 222 2595
+ 2598 57
= 2597 2599
+ 2595 57
= 2601 1906
+ 2599 57
= 2603 1910
+ 2574 1631
= 2605 1914
+ 2578 1681
= 2607 1933
+ 2584 1918
* 222 1933
+ 2610 57
= 2609 2611
* 1763 1594
= 2613 2481
* 1763 1604
= 2615 2485
* 1763 1626
= 2617 2489
* 1763 1670
* 222 2489
+ 2620 1
= 2619 2621
+ 2481 1594
= 2623 1906
+ 2485 1604
= 2625 1910
+ 2489 1626
= 2627 1914
+ 2621 1670
= 2629 1933
* 222 2621
+ 2631 1
+ 2632 1763
= 2633 2611
* 1763 1763
= 2635 2611
imp 1894 1886
all 2637
all 2638
* 1622 1644
* 1628 1356
+ 2640 2641
+ 1639 2642
= 175 2643
imp 2644 95
all 2645
imp 2646 95
imp 2647 1376
all 2648
all 2649
* 1628 753
+ 2640 2651
+ 1639 2652
s 2653
* 2654 8
s 2655
= 728 2656
imp 2657 95
all 2658
imp 2659 95
* 0 2656
+ 2661 118
= 20 2662
imp 2663 95
all 2664
imp 2665 95
imp 2666 95
imp 2660 2667
imp 2668 95
imp 2669 95
imp 2650 2670
imp 2671 95
imp 2672 95
imp 238 2673
imp 2674 95
imp 2675 95
all 2676
imp 2677 95
imp 2678 95
all 2679
imp 2680 95
* 582 133
+ 2682 0
= 2683 8
imp 2684 95
all 2685
imp 2686 95
imp 2687 95
imp 2681 2688
imp 2689 95
imp 2690 95
all 2691
+ 575 0
= 2693 2000
imp 2694 95
all 2695
imp 2696 95
= 175 1639
imp 2698 95
all 2699
imp 2700 95
imp 2701 1376
all 2702
all 2703
s 2000
+ 2705 0
* 1644 8
s 2707
= 2706 2708
imp 2709 95
all 2710
imp 2711 95
* 0 2708
+ 2713 2000
= 20 2714
imp 2715 95
all 2716
imp 2717 95
imp 2718 95
imp 2712 2719
imp 2720 95
imp 2721 95
imp 2704 2722
imp 2723 95
imp 2724 95
imp 238 2725
imp 2726 95
imp 2727 95
all 2728
imp 2729 95
imp 2730 95
all 2731
imp 2732 95
* 222 575
+ 2734 0
* 1611 1878
= 2735 2736
imp 2737 95
all 2738
imp 2739 95
= 175 1628
imp 2741 95
all 2742
imp 2743 95
imp 2744 1376
all 2745
all 2746
s 1878
+ 2748 0
* 1633 8
s 2750
= 2749 2751
imp 2752 95
all 2753
imp 2754 95
* 0 2751
+ 2756 1878
= 20 2757
imp 2758 95
all 2759
imp 2760 95
imp 2761 95
imp 2755 2762
imp 2763 95
imp 2764 95
imp 2747 2765
imp 2766 95
imp 2767 95
imp 238 2768
imp 2769 95
imp 2770 95
all 2771
imp 2772 95
imp 2773 95
all 2774
imp 2775 95
+ 1811 0
= 2777 1857
imp 2778 95
all 2779
imp 2780 95
= 175 1622
imp 2782 95
all 2783
imp 2784 95
imp 2785 1376
all 2786
all 2787
s 1857
+ 2789 0
* 1628 8
s 2791
= 2790 2792
imp 2793 95
all 2794
imp 2795 95
* 0 2792
+ 2797 1857
= 20 2798
imp 2799 95
all 2800
imp 2801 95
imp 2802 95
imp 2796 2803
imp 2804 95
imp 2805 95
imp 2788 2806
imp 2807 95
imp 2808 95
imp 238 2809
imp 2810 95
imp 2811 95
all 2812
imp 2813 95
imp 2814 95
all 2815
imp 2816 95
= 175 1600
imp 2818 95
all 2819
imp 2820 95
* 8 1611
s 2822
+ 2823 0
= 2824 264
imp 2825 95
all 2826
imp 2827 95
+ 269 2822
= 133 2829
imp 2830 95
all 2831
imp 2832 95
imp 2833 95
imp 2828 2834
imp 2835 95
imp 257 2836
imp 2821 2837
all 2838
all 2839
s 1811
+ 2841 0
* 1606 8
s 2843
= 2842 2844
imp 2845 95
all 2846
imp 2847 95
* 0 2844
+ 2849 1811
= 20 2850
imp 2851 95
all 2852
imp 2853 95
imp 2854 95
imp 2848 2855
imp 2856 95
imp 2857 95
imp 2840 2858
imp 2859 95
imp 2860 95
imp 238 2861
imp 2862 95
imp 2863 95
all 2864
imp 2865 95
imp 2866 95
all 2867
imp 2868 95
* 1600 1644
= 133 2870
* 222 1356
* 8 2872
s 2873
+ 2874 0
= 2875 264
imp 2876 95
all 2877
imp 2878 95
+ 269 2873
= 133 2880
imp 2881 95
all 2882
imp 2883 95
imp 2884 95
imp 2879 2885
imp 2886 95
imp 257 2887
imp 1454 2888
all 2889
all 2890
= 1380 1460
imp 2892 95
all 2893
imp 2894 95
+ 1465 258
= 20 2896
imp 2897 95
all 2898
imp 2899 95
imp 2900 95
imp 2895 2901
imp 2902 95
imp 2903 95
imp 2891 2904
imp 2905 95
imp 2906 95
imp 238 2907
imp 2908 95
imp 2909 95
all 2910
imp 2911 95
imp 2912 95
all 2913
imp 2914 95
* 222 1301
* 8 2916
s 2917
+ 2918 0
= 2919 264
imp 2920 95
all 2921
imp 2922 95
+ 269 2917
= 133 2924
imp 2925 95
all 2926
imp 2927 95
imp 2928 95
imp 2923 2929
imp 2930 95
imp 257 2931
imp 1360 2932
all 2933
all 2934
= 1327 1383
imp 2936 95
all 2937
imp 2938 95
+ 1388 575
= 20 2940
imp 2941 95
all 2942
imp 2943 95
imp 2944 95
imp 2939 2945
imp 2946 95
imp 2947 95
imp 2935 2948
imp 2949 95
imp 2950 95
imp 238 2951
imp 2952 95
imp 2953 95
all 2954
imp 2955 95
imp 2956 95
all 2957
imp 2958 95
= 258 2870
* 222 582
+ 2961 0
= 2962 2736
imp 2963 95
all 2964
imp 2965 95
= 728 2708
imp 2967 95
all 2968
imp 2969 95
+ 2713 118
= 20 2971
imp 2972 95
all 2973
imp 2974 95
imp 2975 95
imp 2970 2976
imp 2977 95
imp 2978 95
imp 2704 2979
imp 2980 95
imp 2981 95
imp 238 2982
imp 2983 95
imp 2984 95
all 2985
imp 2986 95
imp 2987 95
all 2988
imp 2989 95
+ 582 0
= 2991 8
imp 2992 95
all 2993
imp 2994 95
* 1628 1301
+ 2640 2996
+ 1639 2997
= 175 2998
imp 2999 95
all 3000
imp 3001 95
imp 3002 1376
all 3003
all 3004
* 1628 786
+ 2640 3006
+ 1639 3007
s 3008
* 3009 8
s 3010
= 728 3011
imp 3012 95
all 3013
imp 3014 95
* 0 3011
+ 3016 118
= 20 3017
imp 3018 95
all 3019
imp 3020 95
imp 3021 95
imp 3015 3022
imp 3023 95
imp 3024 95
imp 3005 3025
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
* 753 258
+ 3037 0
= 3038 8
imp 3039 95
all 3040
imp 3041 95
imp 3042 95
imp 3036 3043
imp 3044 95
imp 3045 95
all 3046
imp 3047 95
imp 2995 3048
imp 2990 3049
imp 2966 3050
imp 2776 3051
imp 2781 3052
imp 2817 3053
imp 2869 3054
imp 2960 3055
imp 2959 3056
* 222 1492
* 8 3058
s 3059
+ 3060 0
= 3061 264
imp 3062 95
all 3063
imp 3064 95
+ 269 3059
= 133 3066
imp 3067 95
all 3068
imp 3069 95
imp 3070 95
imp 3065 3071
imp 3072 95
imp 257 3073
imp 1412 3074
all 3075
all 3076
+ 1458 0
= 3078 1418
imp 3079 95
all 3080
imp 3081 95
+ 1423 582
= 20 3083
imp 3084 95
all 3085
imp 3086 95
imp 3087 95
imp 3082 3088
imp 3089 95
imp 3090 95
imp 3077 3091
imp 3092 95
imp 3093 95
imp 238 3094
imp 3095 95
imp 3096 95
all 3097
imp 3098 95
imp 3099 95
all 3100
imp 3101 95
= 575 2870
= 625 2751
imp 3104 95
all 3105
imp 3106 95
+ 2756 133
= 20 3108
imp 3109 95
all 3110
imp 3111 95
imp 3112 95
imp 3107 3113
imp 3114 95
imp 3115 95
imp 2747 3116
imp 3117 95
imp 3118 95
imp 238 3119
imp 3120 95
imp 3121 95
all 3122
imp 3123 95
imp 3124 95
all 3125
imp 3126 95
+ 2318 0
* 1611 20
= 3128 3129
imp 3130 95
all 3131
imp 3132 95
+ 753 0
= 3134 8
imp 3135 95
all 3136
imp 3137 95
* 1628 1492
+ 2640 3139
+ 1639 3140
= 175 3141
imp 3142 95
all 3143
imp 3144 95
imp 3145 1376
all 3146
all 3147
s 2643
* 3149 8
s 3150
= 728 3151
imp 3152 95
all 3153
imp 3154 95
* 0 3151
+ 3156 118
= 20 3157
imp 3158 95
all 3159
imp 3160 95
imp 3161 95
imp 3155 3162
imp 3163 95
imp 3164 95
imp 3148 3165
imp 3166 95
imp 3167 95
imp 238 3168
imp 3169 95
imp 3170 95
all 3171
imp 3172 95
imp 3173 95
all 3174
imp 3175 95
* 786 575
+ 3177 0
= 3178 8
imp 3179 95
all 3180
imp 3181 95
imp 3182 95
imp 3176 3183
imp 3184 95
imp 3185 95
all 3186
imp 3187 95
imp 3138 3188
imp 2990 3189
imp 3133 3190
imp 3127 3191
imp 2781 3192
imp 2817 3193
imp 2869 3194
imp 3103 3195
imp 3102 3196
all 3197
* 8 1444
s 3199
+ 3200 0
= 3201 264
imp 3202 95
all 3203
imp 3204 95
+ 269 3199
= 133 3206
imp 3207 95
all 3208
imp 3209 95
imp 3210 95
imp 3205 3211
imp 3212 95
imp 257 3213
imp 2376 3214
all 3215
all 3216
+ 1381 0
= 3218 2382
imp 3219 95
all 3220
imp 3221 95
+ 2387 753
= 20 3223
imp 3224 95
all 3225
imp 3226 95
imp 3227 95
imp 3222 3228
imp 3229 95
imp 3230 95
imp 3217 3231
imp 3232 95
imp 3233 95
imp 238 3234
imp 3235 95
imp 3236 95
all 3237
imp 3238 95
imp 3239 95
all 3240
imp 3241 95
= 582 2870
= 1380 2792
imp 3244 95
all 3245
imp 3246 95
+ 2797 258
= 20 3248
imp 3249 95
all 3250
imp 3251 95
imp 3252 95
imp 3247 3253
imp 3254 95
imp 3255 95
imp 2788 3256
imp 3257 95
imp 3258 95
imp 238 3259
imp 3260 95
imp 3261 95
all 3262
imp 3263 95
imp 3264 95
all 3265
imp 3266 95
= 2777 118
imp 3268 95
all 3269
imp 3270 95
* 222 786
+ 3272 0
= 3273 3129
imp 3274 95
all 3275
imp 3276 95
+ 786 0
= 3278 8
imp 3279 95
all 3280
imp 3281 95
* 1628 1269
+ 2640 3283
+ 1639 3284
= 175 3285
imp 3286 95
all 3287
imp 3288 95
imp 3289 1376
all 3290
all 3291
s 2998
* 3293 8
s 3294
= 728 3295
imp 3296 95
all 3297
imp 3298 95
* 0 3295
+ 3300 118
= 20 3301
imp 3302 95
all 3303
imp 3304 95
imp 3305 95
imp 3299 3306
imp 3307 95
imp 3308 95
imp 3292 3309
imp 3310 95
imp 3311 95
imp 238 3312
imp 3313 95
imp 3314 95
all 3315
imp 3316 95
imp 3317 95
all 3318
imp 3319 95
* 1356 582
+ 3321 0
= 3322 8
imp 3323 95
all 3324
imp 3325 95
imp 3326 95
imp 3320 3327
imp 3328 95
imp 3329 95
all 3330
imp 3331 95
imp 3282 3332
imp 2990 3333
imp 3277 3334
imp 3127 3335
imp 3271 3336
imp 3267 3337
imp 2869 3338
imp 3243 3339
imp 3242 3340
all 3341
all 3342
* 222 1272
* 8 3344
s 3345
+ 3346 0
= 3347 264
imp 3348 95
all 3349
imp 3350 95
+ 269 3345
= 133 3352
imp 3353 95
all 3354
imp 3355 95
imp 3356 95
imp 3351 3357
imp 3358 95
imp 257 3359
imp 1307 3360
all 3361
all 3362
+ 1416 0
= 3364 1330
imp 3365 95
all 3366
imp 3367 95
+ 1335 786
= 20 3369
imp 3370 95
all 3371
imp 3372 95
imp 3373 95
imp 3368 3374
imp 3375 95
imp 3376 95
imp 3363 3377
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
= 753 2870
= 1327 2844
imp 3390 95
all 3391
imp 3392 95
+ 2849 575
= 20 3394
imp 3395 95
all 3396
imp 3397 95
imp 3398 95
imp 3393 3399
imp 3400 95
imp 3401 95
imp 2840 3402
imp 3403 95
imp 3404 95
imp 238 3405
imp 3406 95
imp 3407 95
all 3408
imp 3409 95
imp 3410 95
all 3411
imp 3412 95
+ 2872 0
= 3414 3129
imp 3415 95
all 3416
imp 3417 95
+ 1356 0
= 3419 8
imp 3420 95
all 3421
imp 3422 95
* 1628 1272
+ 2640 3424
+ 1639 3425
= 175 3426
imp 3427 95
all 3428
imp 3429 95
imp 3430 1376
all 3431
all 3432
s 3141
* 3434 8
s 3435
= 728 3436
imp 3437 95
all 3438
imp 3439 95
* 0 3436
+ 3441 118
= 20 3442
imp 3443 95
all 3444
imp 3445 95
imp 3446 95
imp 3440 3447
imp 3448 95
imp 3449 95
imp 3433 3450
imp 3451 95
imp 3452 95
imp 238 3453
imp 3454 95
imp 3455 95
all 3456
imp 3457 95
imp 3458 95
all 3459
imp 3460 95
* 1301 753
+ 3462 0
= 3463 8
imp 3464 95
all 3465
imp 3466 95
imp 3467 95
imp 3461 3468
imp 3469 95
imp 3470 95
all 3471
imp 3472 95
imp 3423 3473
imp 2990 3474
imp 3418 3475
imp 3127 3476
imp 138 3477
imp 3267 3478
imp 3413 3479
imp 3389 3480
imp 3388 3481
all 3482
all 3483
all 3484
= 175 1272
imp 3486 95
all 3487
imp 3488 95
* 222 1504
* 8 3490
s 3491
+ 3492 0
= 3493 264
imp 3494 95
all 3495
imp 3496 95
+ 269 3491
= 133 3498
imp 3499 95
all 3500
imp 3501 95
imp 3502 95
imp 3497 3503
imp 3504 95
imp 257 3505
imp 3489 3506
all 3507
all 3508
+ 2380 0
s 1492
* 3511 8
s 3512
= 3510 3513
imp 3514 95
all 3515
imp 3516 95
* 0 3513
+ 3518 1356
= 20 3519
imp 3520 95
all 3521
imp 3522 95
imp 3523 95
imp 3517 3524
imp 3525 95
imp 3526 95
imp 3509 3527
imp 3528 95
imp 3529 95
imp 238 3530
imp 3531 95
imp 3532 95
all 3533
imp 3534 95
imp 3535 95
all 3536
imp 3537 95
= 786 2870
+ 2916 0
= 3540 3129
imp 3541 95
all 3542
imp 3543 95
+ 1301 0
= 3545 8
imp 3546 95
all 3547
imp 3548 95
* 1628 1504
+ 2640 3550
+ 1356 3551
= 175 3552
imp 3553 95
all 3554
imp 3555 95
imp 3556 1376
all 3557
all 3558
+ 753 3284
s 3560
* 3561 8
s 3562
= 728 3563
imp 3564 95
all 3565
imp 3566 95
* 0 3563
+ 3568 118
= 20 3569
imp 3570 95
all 3571
imp 3572 95
imp 3573 95
imp 3567 3574
imp 3575 95
imp 3576 95
imp 3559 3577
imp 3578 95
imp 3579 95
imp 238 3580
imp 3581 95
imp 3582 95
all 3583
imp 3584 95
imp 3585 95
all 3586
imp 3587 95
* 1492 786
+ 3589 0
= 3590 8
imp 3591 95
all 3592
imp 3593 95
imp 3594 95
imp 3588 3595
imp 3596 95
imp 3597 95
all 3598
imp 3599 95
imp 3549 3600
imp 1485 3601
imp 3544 3602
imp 3127 3603
imp 138 3604
imp 3267 3605
imp 3413 3606
imp 3539 3607
imp 3538 3608
all 3609
all 3610
all 3611
all 3612
= 175 1504
imp 3614 95
all 3615
imp 3616 95
* 222 1243
* 8 3618
s 3619
+ 3620 0
= 3621 264
imp 3622 95
all 3623
imp 3624 95
+ 269 3619
= 133 3626
imp 3627 95
all 3628
imp 3629 95
imp 3630 95
imp 3625 3631
imp 3632 95
imp 257 3633
imp 3617 3634
all 3635
all 3636
+ 1328 0
* 1270 8
s 3639
= 3638 3640
imp 3641 95
all 3642
imp 3643 95
* 0 3640
+ 3645 1301
= 20 3646
imp 3647 95
all 3648
imp 3649 95
imp 3650 95
imp 3644 3651
imp 3652 95
imp 3653 95
imp 3637 3654
imp 3655 95
imp 3656 95
imp 238 3657
imp 3658 95
imp 3659 95
all 3660
imp 3661 95
imp 3662 95
all 3663
imp 3664 95
= 1356 2870
+ 3058 0
= 3667 3129
imp 3668 95
all 3669
imp 3670 95
+ 1492 0
= 3672 8
imp 3673 95
all 3674
imp 3675 95
* 1301 1644
* 1628 1243
+ 3677 3678
+ 1356 3679
= 175 3680
imp 3681 95
all 3682
imp 3683 95
imp 3684 1376
all 3685
all 3686
* 786 1644
+ 3688 3424
+ 753 3689
s 3690
* 3691 8
s 3692
= 728 3693
imp 3694 95
all 3695
imp 3696 95
* 0 3693
+ 3698 118
= 20 3699
imp 3700 95
all 3701
imp 3702 95
imp 3703 95
imp 3697 3704
imp 3705 95
imp 3706 95
imp 3687 3707
imp 3708 95
imp 3709 95
imp 238 3710
imp 3711 95
imp 3712 95
all 3713
imp 3714 95
imp 3715 95
all 3716
imp 3717 95
* 1269 1356
+ 3719 0
= 3720 8
imp 3721 95
all 3722
imp 3723 95
imp 3724 95
imp 3718 3725
imp 3726 95
imp 3727 95
all 3728
imp 3729 95
imp 3676 3730
imp 1485 3731
imp 3671 3732
imp 3127 3733
imp 138 3734
imp 1408 3735
imp 3413 3736
imp 3666 3737
imp 3665 3738
all 3739
all 3740
all 3741
all 3742
all 3743
+ 3511 0
= 3745 1275
imp 3746 95
all 3747
imp 3748 95
+ 1280 1492
= 20 3750
imp 3751 95
all 3752
imp 3753 95
imp 3754 95
imp 3749 3755
imp 3756 95
imp 3757 95
imp 1268 3758
imp 3759 95
imp 3760 95
imp 238 3761
imp 3762 95
imp 3763 95
all 3764
imp 3765 95
imp 3766 95
all 3767
imp 3768 95
= 1301 2870
= 1445 3129
imp 3771 95
all 3772
imp 3773 95
+ 3677 1493
+ 1356 3775
= 175 3776
imp 3777 95
all 3778
imp 3779 95
imp 3780 1376
all 3781
all 3782
+ 3688 1505
+ 753 3784
s 3785
* 3786 8
s 3787
= 728 3788
imp 3789 95
all 3790
imp 3791 95
* 0 3788
+ 3793 118
= 20 3794
imp 3795 95
all 3796
imp 3797 95
imp 3798 95
imp 3792 3799
imp 3800 95
imp 3801 95
imp 3783 3802
imp 3803 95
imp 3804 95
imp 238 3805
imp 3806 95
imp 3807 95
all 3808
imp 3809 95
imp 3810 95
all 3811
imp 3812 95
* 1272 1301
+ 3814 0
= 3815 8
imp 3816 95
all 3817
imp 3818 95
imp 3819 95
imp 3813 3820
imp 3821 95
imp 3822 95
all 3823
imp 3824 95
imp 1490 3825
imp 1485 3826
imp 3774 3827
imp 1443 3828
imp 138 3829
imp 1408 3830
imp 3413 3831
imp 3770 3832
imp 3769 3833
all 3834
all 3835
all 3836
all 3837
all 3838
all 3839
= 175 1248
imp 3841 95
all 3842
imp 3843 95
v n18
* 222 3845
* 8 3846
s 3847
+ 3848 0
= 3849 264
imp 3850 95
all 3851
imp 3852 95
+ 269 3847
= 133 3854
imp 3855 95
all 3856
imp 3857 95
imp 3858 95
imp 3853 3859
imp 3860 95
imp 257 3861
imp 3844 3862
all 3863
all 3864
s 1504
* 3866 8
s 3867
= 1271 3868
imp 3869 95
all 3870
imp 3871 95
* 0 3868
+ 3873 1269
= 20 3874
imp 3875 95
all 3876
imp 3877 95
imp 3878 95
imp 3872 3879
imp 3880 95
imp 3881 95
imp 3865 3882
imp 3883 95
imp 3884 95
imp 238 3885
imp 3886 95
imp 3887 95
all 3888
imp 3889 95
imp 3890 95
all 3891
imp 3892 95
* 1600 582
= 1492 3894
+ 3344 0
= 3896 3129
imp 3897 95
all 3898
imp 3899 95
+ 1272 0
= 3901 8
imp 3902 95
all 3903
imp 3904 95
* 1492 3845
+ 1491 3906
+ 1356 3907
= 175 3908
imp 3909 95
all 3910
imp 3911 95
imp 3912 1376
all 3913
all 3914
* 1356 1243
+ 1503 3916
+ 753 3917
s 3918
* 3919 8
s 3920
= 728 3921
imp 3922 95
all 3923
imp 3924 95
* 0 3921
+ 3926 118
= 20 3927
imp 3928 95
all 3929
imp 3930 95
imp 3931 95
imp 3925 3932
imp 3933 95
imp 3934 95
imp 3915 3935
imp 3936 95
imp 3937 95
imp 238 3938
imp 3939 95
imp 3940 95
all 3941
imp 3942 95
imp 3943 95
all 3944
imp 3945 95
* 1504 1492
+ 3947 0
= 3948 8
imp 3949 95
all 3950
imp 3951 95
imp 3952 95
imp 3946 3953
imp 3954 95
imp 3955 95
all 3956
imp 3957 95
imp 3905 3958
imp 1485 3959
imp 3900 3960
imp 1443 3961
imp 138 3962
imp 1408 3963
imp 3413 3964
imp 3895 3965
imp 3893 3966
all 3967
all 3968
all 3969
all 3970
all 3971
all 3972
all 3973
= 175 3845
imp 3975 95
all 3976
imp 3977 95
v n19
* 222 3979
* 8 3980
s 3981
+ 3982 0
= 3983 264
imp 3984 95
all 3985
imp 3986 95
+ 269 3981
= 133 3988
imp 3989 95
all 3990
imp 3991 95
imp 3992 95
imp 3987 3993
imp 3994 95
imp 257 3995
imp 3978 3996
all 3997
all 3998
+ 1273 0
s 1243
* 4001 8
s 4002
= 4000 4003
imp 4004 95
all 4005
imp 4006 95
* 0 4003
+ 4008 1272
= 20 4009
imp 4010 95
all 4011
imp 4012 95
imp 4013 95
imp 4007 4014
imp 4015 95
imp 4016 95
imp 3999 4017
imp 4018 95
imp 4019 95
imp 238 4020
imp 4021 95
imp 4022 95
all 4023
imp 4024 95
imp 4025 95
all 4026
imp 4027 95
= 1269 1302
imp 1307 2837
all 4030
all 4031
imp 4032 1344
imp 4033 95
imp 4034 95
imp 238 4035
imp 4036 95
imp 4037 95
all 4038
imp 4039 95
imp 4040 95
all 4041
imp 4042 95
+ 3490 0
= 4044 3129
imp 4045 95
all 4046
imp 4047 95
+ 1504 0
= 4049 8
imp 4050 95
all 4051
imp 4052 95
* 1492 3979
+ 1491 4054
+ 1356 4055
= 175 4056
imp 4057 95
all 4058
imp 4059 95
imp 4060 1376
all 4061
all 4062
* 1356 1248
+ 1503 4064
+ 753 4065
s 4066
* 4067 8
s 4068
= 728 4069
imp 4070 95
all 4071
imp 4072 95
* 0 4069
+ 4074 118
= 20 4075
imp 4076 95
all 4077
imp 4078 95
imp 4079 95
imp 4073 4080
imp 4081 95
imp 4082 95
imp 4063 4083
imp 4084 95
imp 4085 95
imp 238 4086
imp 4087 95
imp 4088 95
all 4089
imp 4090 95
imp 4091 95
all 4092
imp 4093 95
* 1243 1269
+ 4095 0
= 4096 8
imp 4097 95
all 4098
imp 4099 95
imp 4100 95
imp 4094 4101
imp 4102 95
imp 4103 95
all 4104
imp 4105 95
imp 4053 4106
imp 1485 4107
imp 4048 4108
imp 1443 4109
imp 138 4110
imp 1408 4111
imp 4043 4112
imp 4029 4113
imp 4028 4114
all 4115
all 4116
all 4117
all 4118
all 4119
all 4120
all 4121
all 4122
= 175 3979
imp 4124 95
all 4125
imp 4126 95
v n20
* 222 4128
* 8 4129
s 4130
+ 4131 0
= 4132 264
imp 4133 95
all 4134
imp 4135 95
+ 269 4130
= 133 4137
imp 4138 95
all 4139
imp 4140 95
imp 4141 95
imp 4136 4142
imp 4143 95
imp 257 4144
imp 4127 4145
all 4146
all 4147
+ 3866 0
s 1248
* 4150 8
s 4151
= 4149 4152
imp 4153 95
all 4154
imp 4155 95
* 0 4152
+ 4157 1504
= 20 4158
imp 4159 95
all 4160
imp 4161 95
imp 4162 95
imp 4156 4163
imp 4164 95
imp 4165 95
imp 4148 4166
imp 4167 95
imp 4168 95
imp 238 4169
imp 4170 95
imp 4171 95
all 4172
imp 4173 95
imp 4174 95
all 4175
imp 4176 95
= 1272 1302
+ 3618 0
= 4179 1446
imp 4180 95
all 4181
imp 4182 95
+ 1243 0
= 4184 8
imp 4185 95
all 4186
imp 4187 95
* 1492 4128
+ 1491 4189
+ 1356 4190
= 175 4191
imp 4192 95
all 4193
imp 4194 95
imp 4195 1376
all 4196
all 4197
* 1356 3845
+ 1503 4199
+ 753 4200
s 4201
* 4202 8
s 4203
= 728 4204
imp 4205 95
all 4206
imp 4207 95
* 0 4204
+ 4209 118
= 20 4210
imp 4211 95
all 4212
imp 4213 95
imp 4214 95
imp 4208 4215
imp 4216 95
imp 4217 95
imp 4198 4218
imp 4219 95
imp 4220 95
imp 238 4221
imp 4222 95
imp 4223 95
all 4224
imp 4225 95
imp 4226 95
all 4227
imp 4228 95
* 1248 1272
+ 4230 0
= 4231 8
imp 4232 95
all 4233
imp 4234 95
imp 4235 95
imp 4229 4236
imp 4237 95
imp 4238 95
all 4239
imp 4240 95
imp 4188 4241
imp 1485 4242
imp 4183 4243
imp 1443 4244
imp 138 4245
imp 1408 4246
imp 1355 4247
imp 4178 4248
imp 4177 4249
all 4250
all 4251
all 4252
all 4253
all 4254
all 4255
all 4256
all 4257
all 4258
= 175 4128
imp 4260 95
all 4261
imp 4262 95
v n21
* 222 4264
* 8 4265
s 4266
+ 4267 0
= 4268 264
imp 4269 95
all 4270
imp 4271 95
+ 269 4266
= 133 4273
imp 4274 95
all 4275
imp 4276 95
imp 4277 95
imp 4272 4278
imp 4279 95
imp 257 4280
imp 4263 4281
all 4282
all 4283
s 3845
* 4285 8
s 4286
= 1271 4287
imp 4288 95
all 4289
imp 4290 95
* 0 4287
+ 4292 1269
= 20 4293
imp 4294 95
all 4295
imp 4296 95
imp 4297 95
imp 4291 4298
imp 4299 95
imp 4300 95
imp 4284 4301
imp 4302 95
imp 4303 95
imp 238 4304
imp 4305 95
imp 4306 95
all 4307
imp 4308 95
imp 4309 95
all 4310
imp 4311 95
= 1504 1302
+ 1249 0
= 4314 1446
imp 4315 95
all 4316
imp 4317 95
+ 1248 0
= 4319 8
imp 4320 95
all 4321
imp 4322 95
* 1492 4264
+ 1491 4324
+ 1356 4325
= 175 4326
imp 4327 95
all 4328
imp 4329 95
imp 4330 1376
all 4331
all 4332
* 1356 3979
+ 1503 4334
+ 753 4335
s 4336
* 4337 8
s 4338
= 728 4339
imp 4340 95
all 4341
imp 4342 95
* 0 4339
+ 4344 118
= 20 4345
imp 4346 95
all 4347
imp 4348 95
imp 4349 95
imp 4343 4350
imp 4351 95
imp 4352 95
imp 4333 4353
imp 4354 95
imp 4355 95
imp 238 4356
imp 4357 95
imp 4358 95
all 4359
imp 4360 95
imp 4361 95
all 4362
imp 4363 95
* 3845 1492
+ 4365 0
= 4366 8
imp 4367 95
all 4368
imp 4369 95
imp 4370 95
imp 4364 4371
imp 4372 95
imp 4373 95
all 4374
imp 4375 95
imp 4323 4376
imp 1485 4377
imp 4318 4378
imp 1443 4379
imp 138 4380
imp 1408 4381
imp 1355 4382
imp 4313 4383
imp 4312 4384
all 4385
all 4386
all 4387
all 4388
all 4389
all 4390
all 4391
all 4392
all 4393
all 4394
v n22
* 222 4396
* 8 4397
s 4398
+ 4399 0
= 4400 264
imp 4401 95
all 4402
imp 4403 95
+ 269 4398
= 133 4405
imp 4406 95
all 4407
imp 4408 95
imp 4409 95
imp 4404 4410
imp 4411 95
imp 257 4412
imp 1247 4413
all 4414
all 4415
imp 4416 1289
imp 4417 95
imp 4418 95
imp 238 4419
imp 4420 95
imp 4421 95
all 4422
imp 4423 95
imp 4424 95
all 4425
imp 4426 95
+ 3846 0
= 4428 1446
imp 4429 95
all 4430
imp 4431 95
+ 3845 0
= 4433 8
imp 4434 95
all 4435
imp 4436 95
* 3979 1492
+ 4438 0
= 4439 8
imp 4440 95
all 4441
imp 4442 95
imp 4443 95
imp 1535 4444
imp 4445 95
imp 4446 95
all 4447
imp 4448 95
imp 4437 4449
imp 1485 4450
imp 4432 4451
imp 1443 4452
imp 138 4453
imp 1408 4454
imp 1355 4455
imp 1303 4456
imp 4427 4457
all 4458
all 4459
all 4460
all 4461
all 4462
all 4463
all 4464
all 4465
all 4466
all 4467
all 4468
hyp
spec 1568 258 4470
spec 4469 133 4471
spec 4395 20 4472
spec 4259 1611 4473
spec 4123 1600 4474
spec 3974 1644 4475
spec 3840 1628 4476
spec 3744 1622 4477
spec 3613 1639 4478
spec 3485 1811 4479
spec 3343 1857 4480
spec 3198 1878 4481
spec 3057 2000 4482
mp 2915 4483 4470
= 258 0
= 1765 0
= 0 2870
= 2870 0
* 1598 1644
* 1598 0
= 4489 4490
refl 4489
law 4492
subst 4491 1644 1642 4470 4493
* 0 1644
= 2870 4495
refl 2870
law 4497
subst 4496 1600 1598 4470 4498
subst 4488 4489 1784 4494 4499
subst 4488 1784 1763 4470 4500
subst 4487 2870 1763 4501 4498
subst 4486 1763 2870 4502 4470
subst 4485 1765 2870 4503 4470
mp 2871 4484 4504
= 728 2844
imp 4506 95
all 4507
imp 4508 95
+ 2849 118
= 20 4510
imp 4511 95
all 4512
imp 4513 95
imp 4514 95
imp 4509 4515
imp 4516 95
imp 4517 95
imp 2840 4518
imp 4519 95
imp 4520 95
imp 238 4521
imp 4522 95
imp 4523 95
all 4524
imp 4525 95
imp 4526 95
all 4527
imp 4528 95
= 1811 0
= 0 1811
+ 1808 0
= 1810 4532
refl 57
law 4534
refl 1810
law 4536
subst 4533 57 57 4535 4537
= 1811 1570
= 1807 0
* 1594 0
= 1806 4541
= 1802 0
+ 1802 1
spec 3 1802 4470
+ 1802 0
= 4544 4546
refl 1
law 4548
refl 4544
law 4550
subst 4547 1 1 4549 4551
= 1802 2
= 1801 0
= 1804 4541
= 1752 0
+ 1747 0
= 1751 4557
refl 1751
law 4559
subst 4558 57 57 4535 4560
= 1752 1570
= 1746 0
= 1796 4541
= 1664 0
+ 1659 0
= 1663 4566
refl 1663
law 4568
subst 4567 57 57 4535 4569
= 1664 1570
= 1658 0
= 1792 4541
= 1620 0
+ 1615 0
= 1619 4575
refl 1619
law 4577
subst 4576 57 57 4535 4578
= 1620 1570
= 1614 0
= 1788 4541
= 1598 0
+ 1594 0
= 1597 4584
refl 1597
law 4586
subst 4585 57 57 4535 4587
= 1598 1570
= 1593 0
* 1594 57
spec 59 1594 4470
= 4591 4541
refl 4591
law 4594
subst 4593 57 57 4535 4595
= 1593 58
refl 1593
law 4598
subst 4597 222 1594 4470 4599
subst 4590 4591 4591 4596 4600
subst 4590 4591 1594 4592 4601
refl 1598
law 4603
subst 4589 1593 1594 4602 4604
subst 4583 1597 1597 4588 4605
subst 4583 1597 1598 4470 4606
refl 1788
law 4608
subst 4582 1598 1598 4607 4609
* 0 1598
= 1614 4611
refl 1614
law 4613
subst 4612 222 1594 4470 4614
subst 4581 1788 1788 4610 4615
subst 4581 1788 1615 4470 4616
refl 1620
law 4618
subst 4580 1614 1615 4617 4619
subst 4574 1619 1619 4579 4620
subst 4574 1619 1620 4470 4621
refl 1792
law 4623
subst 4573 1620 1620 4622 4624
* 0 1620
= 1658 4626
refl 1658
law 4628
subst 4627 222 1594 4470 4629
subst 4572 1792 1792 4625 4630
subst 4572 1792 1659 4470 4631
refl 1664
law 4633
subst 4571 1658 1659 4632 4634
subst 4565 1663 1663 4570 4635
subst 4565 1663 1664 4470 4636
refl 1796
law 4638
subst 4564 1664 1664 4637 4639
* 0 1664
= 1746 4641
refl 1746
law 4643
subst 4642 222 1594 4470 4644
subst 4563 1796 1796 4640 4645
subst 4563 1796 1747 4470 4646
refl 1752
law 4648
subst 4562 1746 1747 4647 4649
subst 4556 1751 1751 4561 4650
subst 4556 1751 1752 4470 4651
refl 1804
law 4653
subst 4555 1752 1752 4652 4654
* 0 1752
= 1801 4656
refl 1801
law 4658
subst 4657 222 1594 4470 4659
subst 4554 1804 1804 4655 4660
subst 4554 1804 1802 4470 4661
refl 1802
law 4663
subst 4553 1801 1802 4662 4664
subst 4543 4544 4544 4552 4665
subst 4543 4544 1802 4545 4666
refl 1806
law 4668
subst 4542 1802 1802 4667 4669
* 0 1802
= 1807 4671
refl 1807
law 4673
subst 4672 222 1594 4470 4674
subst 4540 1806 1806 4670 4675
subst 4540 1806 1808 4470 4676
refl 1811
law 4678
subst 4539 1807 1808 4677 4679
subst 4530 1810 1810 4538 4680
subst 4530 1810 1811 4470 4681
subst 4531 1811 1811 4682 4679
subst 4530 1811 1811 4683 4682
imp 574 2837
all 4685
all 4686
* 362 8
s 4688
= 2842 4689
imp 4690 95
all 4691
imp 4692 95
* 0 4689
+ 4694 1811
= 20 4695
imp 4696 95
all 4697
imp 4698 95
imp 4699 95
imp 4693 4700
imp 4701 95
imp 4702 95
imp 4687 4703
imp 4704 95
imp 4705 95
imp 238 4706
imp 4707 95
imp 4708 95
all 4709
imp 4710 95
imp 4711 95
all 4712
imp 4713 95
= 0 1600
refl 1600
law 4716
subst 4715 1600 1598 4470 4717
subst 4583 1598 1600 4718 4607
= 175 1598
imp 4720 95
all 4721
imp 4722 95
imp 4723 278
all 4724
all 4725
s 1598
* 4727 8
s 4728
= 2842 4729
imp 4730 95
all 4731
imp 4732 95
* 0 4729
+ 4734 1811
= 20 4735
imp 4736 95
all 4737
imp 4738 95
imp 4739 95
imp 4733 4740
imp 4741 95
imp 4742 95
imp 4726 4743
imp 4744 95
imp 4745 95
imp 238 4746
imp 4747 95
imp 4748 95
all 4749
imp 4750 95
imp 4751 95
all 4752
imp 4753 95
= 1609 0
= 0 1611
refl 1611
law 4757
subst 4756 1611 1609 4470 4758
+ 1604 0
= 1608 4760
refl 1608
law 4762
subst 4761 57 57 4535 4763
= 1609 1570
= 1603 0
= 1813 4541
= 1594 0
+ 1594 1
spec 3 1594 4470
= 4769 4584
refl 4769
law 4772
subst 4771 1 1 4549 4773
= 1594 2
refl 1594
law 4776
subst 4775 1593 1594 4602 4777
subst 4768 4769 4769 4774 4778
subst 4768 4769 1594 4770 4779
refl 1813
law 4781
subst 4767 1594 1594 4780 4782
* 0 1594
= 1603 4784
refl 1603
law 4786
subst 4785 222 1594 4470 4787
subst 4766 1813 1813 4783 4788
subst 4766 1813 1604 4470 4789
refl 1609
law 4791
subst 4765 1603 1604 4790 4792
subst 4755 1608 1608 4764 4793
subst 4755 1608 1609 4470 4794
subst 4755 1609 1611 4759 4795
* 8 1609
s 4797
+ 4798 0
= 4799 264
imp 4800 95
all 4801
imp 4802 95
+ 269 4797
= 133 4804
imp 4805 95
all 4806
imp 4807 95
imp 4808 95
imp 4803 4809
imp 4810 95
imp 257 4811
imp 574 4812
all 4813
all 4814
imp 4815 4703
imp 4816 95
imp 4817 95
imp 238 4818
imp 4819 95
imp 4820 95
all 4821
imp 4822 95
imp 4823 95
all 4824
imp 4825 95
s 1594
= 4827 0
= 0 1598
subst 4829 1598 1598 4607 4604
spec 1571 1594 4470
subst 4828 1597 1598 4470 4831
= 4827 199
refl 4827
law 4834
subst 4833 1594 1594 4780 4835
subst 4828 4827 1598 4832 4836
subst 4828 1598 1598 4830 4837
= 175 4827
imp 4839 95
all 4840
imp 4841 95
imp 4842 4812
all 4843
all 4844
s 4827
* 4846 8
s 4847
= 728 4848
imp 4849 95
all 4850
imp 4851 95
* 0 4848
+ 4853 118
= 20 4854
imp 4855 95
all 4856
imp 4857 95
imp 4858 95
imp 4852 4859
imp 4860 95
imp 4861 95
imp 4845 4862
imp 4863 95
imp 4864 95
imp 238 4865
imp 4866 95
imp 4867 95
all 4868
imp 4869 95
imp 4870 95
all 4871
imp 4872 95
= 1831 0
* 1719 0
= 1831 4875
refl 1831
law 4877
subst 4876 1609 1609 4795 4878
* 0 1609
= 1831 4880
= 1719 0
+ 1714 0
= 1718 4883
refl 1718
law 4885
subst 4884 57 57 4535 4886
= 1719 1570
= 1713 0
= 1817 4541
= 1648 0
+ 1648 1
spec 3 1648 4470
+ 1648 0
= 4892 4894
refl 4892
law 4896
subst 4895 1 1 4549 4897
= 1648 2
= 1647 0
= 1815 4541
= 1615 0
+ 1615 1
spec 3 1615 4470
= 4903 4575
refl 4903
law 4906
subst 4905 1 1 4549 4907
= 1615 2
refl 1615
law 4910
subst 4909 1614 1615 4617 4911
subst 4902 4903 4903 4908 4912
subst 4902 4903 1615 4904 4913
refl 1815
law 4915
subst 4901 1615 1615 4914 4916
* 0 1615
= 1647 4918
refl 1647
law 4920
subst 4919 222 1594 4470 4921
subst 4900 1815 1815 4917 4922
subst 4900 1815 1648 4470 4923
refl 1648
law 4925
subst 4899 1647 1648 4924 4926
subst 4891 4892 4892 4898 4927
subst 4891 4892 1648 4893 4928
refl 1817
law 4930
subst 4890 1648 1648 4929 4931
* 0 1648
= 1713 4933
refl 1713
law 4935
subst 4934 222 1594 4470 4936
subst 4889 1817 1817 4932 4937
subst 4889 1817 1714 4470 4938
refl 1719
law 4940
subst 4888 1713 1714 4939 4941
subst 4882 1718 1718 4887 4942
subst 4882 1718 1719 4470 4943
subst 4881 1719 1719 4944 4878
subst 4874 1831 1831 4879 4945
subst 4874 1831 1811 4470 4946
subst 4874 1811 1811 4683 4947
= 175 1594
imp 4949 95
all 4950
imp 4951 95
imp 4952 4812
all 4953
all 4954
s 1719
+ 4956 0
* 4827 8
s 4958
= 4957 4959
imp 4960 95
all 4961
imp 4962 95
* 0 4959
+ 4964 1719
= 20 4965
imp 4966 95
all 4967
imp 4968 95
imp 4969 95
imp 4963 4970
imp 4971 95
imp 4972 95
imp 4955 4973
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
= 728 4959
imp 4985 95
all 4986
imp 4987 95
+ 4964 118
= 20 4989
imp 4990 95
all 4991
imp 4992 95
imp 4993 95
imp 4988 4994
imp 4995 95
imp 4996 95
imp 4955 4997
imp 4998 95
imp 4999 95
imp 238 5000
imp 5001 95
imp 5002 95
all 5003
imp 5004 95
imp 5005 95
all 5006
imp 5007 95
* 118 1609
s 5009
+ 5010 0
= 5011 4848
imp 5012 95
all 5013
imp 5014 95
+ 4853 5009
= 20 5016
imp 5017 95
all 5018
imp 5019 95
imp 5020 95
imp 5015 5021
imp 5022 95
imp 5023 95
imp 4845 5024
imp 5025 95
imp 5026 95
imp 238 5027
imp 5028 95
imp 5029 95
all 5030
imp 5031 95
imp 5032 95
all 5033
imp 5034 95
imp 5008 5035
imp 746 4812
all 5037
all 5038
imp 5039 840
imp 5040 95
imp 5041 95
imp 238 5042
imp 5043 95
imp 5044 95
all 5045
imp 5046 95
imp 5047 95
all 5048
imp 5049 95
imp 856 4812
all 5051
all 5052
= 5011 865
imp 5054 95
all 5055
imp 5056 95
+ 870 5009
= 20 5058
imp 5059 95
all 5060
imp 5061 95
imp 5062 95
imp 5057 5063
imp 5064 95
imp 5065 95
imp 5053 5066
imp 5067 95
imp 5068 95
imp 238 5069
imp 5070 95
imp 5071 95
all 5072
imp 5073 95
imp 5074 95
all 5075
imp 5076 95
imp 5050 5077
all 5078
spec 893 1609 4470
spec 5079 1594 5080
spec 5036 1719 5081
= 4957 4689
imp 5083 95
all 5084
imp 5085 95
+ 4694 1719
= 20 5087
imp 5088 95
all 5089
imp 5090 95
imp 5091 95
imp 5086 5092
imp 5093 95
imp 5094 95
imp 4815 5095
imp 5096 95
imp 5097 95
imp 238 5098
imp 5099 95
imp 5100 95
all 5101
imp 5102 95
imp 5103 95
all 5104
imp 5105 95
= 222 0
= 0 1594
subst 5108 1594 1594 4780 4777
spec 1571 57 4470
subst 5107 1592 1594 4470 5110
= 222 199
refl 222
law 5113
subst 5112 57 57 4535 5114
subst 5107 222 1594 5111 5115
subst 5107 1594 1594 5109 5116
= 175 222
imp 5118 95
all 5119
imp 5120 95
imp 5121 4812
all 5122
all 5123
* 1600 8
s 5125
= 728 5126
imp 5127 95
all 5128
imp 5129 95
* 0 5126
+ 5131 118
= 20 5132
imp 5133 95
all 5134
imp 5135 95
imp 5136 95
imp 5130 5137
imp 5138 95
imp 5139 95
imp 5124 5140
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
= 1839 0
= 0 1719
subst 5153 1719 1719 4944 4941
* 1609 0
= 1839 5155
refl 1839
law 5157
subst 5156 1609 1609 4795 5158
= 1839 4880
subst 5160 1609 1609 4795 5158
subst 5152 1839 1839 5159 5161
subst 5152 1839 1719 4470 5162
subst 5152 1719 1719 5154 5163
= 175 57
imp 5165 95
all 5166
imp 5167 95
imp 5168 4812
all 5169
all 5170
s 1609
+ 5172 0
s 1767
= 5173 5174
imp 5175 95
all 5176
imp 5177 95
* 0 5174
+ 5179 1609
= 20 5180
imp 5181 95
all 5182
imp 5183 95
imp 5184 95
imp 5178 5185
imp 5186 95
imp 5187 95
imp 5171 5188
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
= 728 5174
imp 5200 95
all 5201
imp 5202 95
+ 5179 118
= 20 5204
imp 5205 95
all 5206
imp 5207 95
imp 5208 95
imp 5203 5209
imp 5210 95
imp 5211 95
imp 5171 5212
imp 5213 95
imp 5214 95
imp 238 5215
imp 5216 95
imp 5217 95
all 5218
imp 5219 95
imp 5220 95
all 5221
imp 5222 95
= 5011 5126
imp 5224 95
all 5225
imp 5226 95
+ 5131 5009
= 20 5228
imp 5229 95
all 5230
imp 5231 95
imp 5232 95
imp 5227 5233
imp 5234 95
imp 5235 95
imp 5124 5236
imp 5237 95
imp 5238 95
imp 238 5239
imp 5240 95
imp 5241 95
all 5242
imp 5243 95
imp 5244 95
all 5245
imp 5246 95
imp 5223 5247
spec 5079 57 5080
spec 5248 1609 5249
= 5173 4689
imp 5251 95
all 5252
imp 5253 95
+ 4694 1609
= 20 5255
imp 5256 95
all 5257
imp 5258 95
imp 5259 95
imp 5254 5260
imp 5261 95
imp 5262 95
imp 4815 5263
imp 5264 95
imp 5265 95
imp 238 5266
imp 5267 95
imp 5268 95
all 5269
imp 5270 95
imp 5271 95
all 5272
imp 5273 95
= 57 0
subst 943 57 57 4535 4535
+ 1 57
spec 6 57 4470
spec 1571 1 4470
subst 5275 5277 57 5278 5279
= 57 199
subst 5281 1 1 4549 4535
subst 5275 57 57 5280 5282
subst 5275 57 57 5276 5283
= 1843 0
= 0 1609
subst 5286 1609 1609 4795 4792
= 1843 61
refl 1843
law 5289
subst 5288 1609 1609 4795 5290
= 1843 4880
subst 5292 57 57 4535 5290
subst 5285 1843 1843 5291 5293
subst 5285 1843 1609 4470 5294
subst 5285 1609 1609 5287 5295
imp 242 4812
all 5297
all 5298
imp 5299 282
imp 5300 95
imp 5301 95
imp 238 5302
imp 5303 95
imp 5304 95
all 5305
imp 5306 95
imp 5307 95
all 5308
imp 5309 95
imp 5299 931
imp 5311 95
imp 5312 95
imp 238 5313
imp 5314 95
imp 5315 95
all 5316
imp 5317 95
imp 5318 95
all 5319
imp 5320 95
= 5011 5174
imp 5322 95
all 5323
imp 5324 95
+ 5179 5009
= 20 5326
imp 5327 95
all 5328
imp 5329 95
imp 5330 95
imp 5325 5331
imp 5332 95
imp 5333 95
imp 5171 5334
imp 5335 95
imp 5336 95
imp 238 5337
imp 5338 95
imp 5339 95
all 5340
imp 5341 95
imp 5342 95
all 5343
imp 5344 95
imp 5321 5345
spec 5079 1 5080
spec 5346 57 5347
spec 293 1609 4470
mp 5310 5348 5349
subst 5223 1843 1609 5296 5350
subst 5274 57 57 5284 5351
mp 5199 5250 5352
subst 5151 1839 1719 5164 5353
subst 5106 222 1594 5117 5354
mp 4984 5082 5355
subst 4873 1831 1811 4948 5356
subst 4826 4827 1598 4838 5357
subst 4754 1609 1611 4796 5358
subst 4714 1598 1600 4719 5359
subst 4529 1811 1811 4684 5360
mp 2869 4505 5361
= 728 2792
imp 5363 95
all 5364
imp 5365 95
+ 2797 118
= 20 5367
imp 5368 95
all 5369
imp 5370 95
imp 5371 95
imp 5366 5372
imp 5373 95
imp 5374 95
imp 2788 5375
imp 5376 95
imp 5377 95
imp 238 5378
imp 5379 95
imp 5380 95
all 5381
imp 5382 95
imp 5383 95
all 5384
imp 5385 95
= 1857 0
= 0 1857
+ 1857 1
spec 3 1857 4470
+ 1857 0
= 5389 5391
refl 5389
law 5393
subst 5392 1 1 4549 5394
= 1857 2
= 1856 0
= 1855 4541
= 1853 0
+ 1853 1
spec 3 1853 4470
+ 1853 0
= 5400 5402
refl 5400
law 5404
subst 5403 1 1 4549 5405
= 1853 2
= 1852 0
= 1851 4541
= 1758 0
+ 1758 1
spec 3 1758 4470
+ 1758 0
= 5411 5413
refl 5411
law 5415
subst 5414 1 1 4549 5416
= 1758 2
= 1757 0
= 1849 4541
= 1670 0
+ 1670 1
spec 3 1670 4470
+ 1670 0
= 5422 5424
refl 5422
law 5426
subst 5425 1 1 4549 5427
= 1670 2
= 1669 0
= 1847 4541
= 1626 0
+ 1626 1
spec 3 1626 4470
+ 1626 0
= 5433 5435
refl 5433
law 5437
subst 5436 1 1 4549 5438
= 1626 2
= 1625 0
= 1845 4541
= 1604 0
+ 1604 1
spec 3 1604 4470
= 5444 4760
refl 5444
law 5447
subst 5446 1 1 4549 5448
= 1604 2
refl 1604
law 5451
subst 5450 1603 1604 4790 5452
subst 5443 5444 5444 5449 5453
subst 5443 5444 1604 5445 5454
refl 1845
law 5456
subst 5442 1604 1604 5455 5457
* 0 1604
= 1625 5459
refl 1625
law 5461
subst 5460 222 1594 4470 5462
subst 5441 1845 1845 5458 5463
subst 5441 1845 1626 4470 5464
refl 1626
law 5466
subst 5440 1625 1626 5465 5467
subst 5432 5433 5433 5439 5468
subst 5432 5433 1626 5434 5469
refl 1847
law 5471
subst 5431 1626 1626 5470 5472
* 0 1626
= 1669 5474
refl 1669
law 5476
subst 5475 222 1594 4470 5477
subst 5430 1847 1847 5473 5478
subst 5430 1847 1670 4470 5479
refl 1670
law 5481
subst 5429 1669 1670 5480 5482
subst 5421 5422 5422 5428 5483
subst 5421 5422 1670 5423 5484
refl 1849
law 5486
subst 5420 1670 1670 5485 5487
* 0 1670
= 1757 5489
refl 1757
law 5491
subst 5490 222 1594 4470 5492
subst 5419 1849 1849 5488 5493
subst 5419 1849 1758 4470 5494
refl 1758
law 5496
subst 5418 1757 1758 5495 5497
subst 5410 5411 5411 5417 5498
subst 5410 5411 1758 5412 5499
refl 1851
law 5501
subst 5409 1758 1758 5500 5502
* 0 1758
= 1852 5504
refl 1852
law 5506
subst 5505 222 1594 4470 5507
subst 5408 1851 1851 5503 5508
subst 5408 1851 1853 4470 5509
refl 1853
law 5511
subst 5407 1852 1853 5510 5512
subst 5399 5400 5400 5406 5513
subst 5399 5400 1853 5401 5514
refl 1855
law 5516
subst 5398 1853 1853 5515 5517
* 0 1853
= 1856 5519
refl 1856
law 5521
subst 5520 222 1594 4470 5522
subst 5397 1855 1855 5518 5523
subst 5397 1855 1857 4470 5524
refl 1857
law 5526
subst 5396 1856 1857 5525 5527
subst 5387 5389 5389 5395 5528
subst 5387 5389 1857 5390 5529
subst 5388 1857 1857 5530 5527
subst 5387 1857 1857 5531 5530
imp 574 1376
all 5533
all 5534
= 2790 4689
imp 5536 95
all 5537
imp 5538 95
+ 4694 1857
= 20 5540
imp 5541 95
all 5542
imp 5543 95
imp 5544 95
imp 5539 5545
imp 5546 95
imp 5547 95
imp 5535 5548
imp 5549 95
imp 5550 95
imp 238 5551
imp 5552 95
imp 5553 95
all 5554
imp 5555 95
imp 5556 95
all 5557
imp 5558 95
= 0 1622
refl 1622
law 5561
subst 5560 1622 1620 4470 5562
subst 4574 1620 1622 5563 4622
= 175 1620
imp 5565 95
all 5566
imp 5567 95
imp 5568 278
all 5569
all 5570
s 1620
* 5572 8
s 5573
= 2790 5574
imp 5575 95
all 5576
imp 5577 95
* 0 5574
+ 5579 1857
= 20 5580
imp 5581 95
all 5582
imp 5583 95
imp 5584 95
imp 5578 5585
imp 5586 95
imp 5587 95
imp 5571 5588
imp 5589 95
imp 5590 95
imp 238 5591
imp 5592 95
imp 5593 95
all 5594
imp 5595 95
imp 5596 95
all 5597
imp 5598 95
= 0 222
subst 5600 222 1594 4470 5114
subst 4768 1594 222 5601 4780
* 8 1594
s 5603
+ 5604 0
= 5605 264
imp 5606 95
all 5607
imp 5608 95
+ 269 5603
= 133 5610
imp 5611 95
all 5612
imp 5613 95
imp 5614 95
imp 5609 5615
imp 5616 95
imp 257 5617
imp 574 5618
all 5619
all 5620
imp 5621 5548
imp 5622 95
imp 5623 95
imp 238 5624
imp 5625 95
imp 5626 95
all 5627
imp 5628 95
imp 5629 95
all 5630
imp 5631 95
s 1615
= 5633 0
= 0 1620
subst 5635 1620 1620 4622 4619
spec 1571 1615 4470
subst 5634 1619 1620 4470 5637
= 5633 199
refl 5633
law 5640
subst 5639 1615 1615 4914 5641
subst 5634 5633 1620 5638 5642
subst 5634 1620 1620 5636 5643
= 175 5633
imp 5645 95
all 5646
imp 5647 95
imp 5648 5618
all 5649
all 5650
s 5633
* 5652 8
s 5653
= 728 5654
imp 5655 95
all 5656
imp 5657 95
* 0 5654
+ 5659 118
= 20 5660
imp 5661 95
all 5662
imp 5663 95
imp 5664 95
imp 5658 5665
imp 5666 95
imp 5667 95
imp 5651 5668
imp 5669 95
imp 5670 95
imp 238 5671
imp 5672 95
imp 5673 95
all 5674
imp 5675 95
imp 5676 95
all 5677
imp 5678 95
= 1859 0
* 1853 0
= 1859 5681
refl 1859
law 5683
subst 5682 1594 1594 4780 5684
= 1859 4784
subst 5686 1853 1853 5515 5684
subst 5680 1859 1859 5685 5687
subst 5680 1859 1857 4470 5688
subst 5680 1857 1857 5531 5689
= 175 1615
imp 5691 95
all 5692
imp 5693 95
imp 5694 5618
all 5695
all 5696
s 1853
+ 5698 0
* 5633 8
s 5700
= 5699 5701
imp 5702 95
all 5703
imp 5704 95
* 0 5701
+ 5706 1853
= 20 5707
imp 5708 95
all 5709
imp 5710 95
imp 5711 95
imp 5705 5712
imp 5713 95
imp 5714 95
imp 5697 5715
imp 5716 95
imp 5717 95
imp 238 5718
imp 5719 95
imp 5720 95
all 5721
imp 5722 95
imp 5723 95
all 5724
imp 5725 95
= 728 5701
imp 5727 95
all 5728
imp 5729 95
+ 5706 118
= 20 5731
imp 5732 95
all 5733
imp 5734 95
imp 5735 95
imp 5730 5736
imp 5737 95
imp 5738 95
imp 5697 5739
imp 5740 95
imp 5741 95
imp 238 5742
imp 5743 95
imp 5744 95
all 5745
imp 5746 95
imp 5747 95
all 5748
imp 5749 95
* 118 1594
s 5751
+ 5752 0
= 5753 5654
imp 5754 95
all 5755
imp 5756 95
+ 5659 5751
= 20 5758
imp 5759 95
all 5760
imp 5761 95
imp 5762 95
imp 5757 5763
imp 5764 95
imp 5765 95
imp 5651 5766
imp 5767 95
imp 5768 95
imp 238 5769
imp 5770 95
imp 5771 95
all 5772
imp 5773 95
imp 5774 95
all 5775
imp 5776 95
imp 5750 5777
imp 746 5618
all 5779
all 5780
imp 5781 840
imp 5782 95
imp 5783 95
imp 238 5784
imp 5785 95
imp 5786 95
all 5787
imp 5788 95
imp 5789 95
all 5790
imp 5791 95
imp 856 5618
all 5793
all 5794
= 5753 865
imp 5796 95
all 5797
imp 5798 95
+ 870 5751
= 20 5800
imp 5801 95
all 5802
imp 5803 95
imp 5804 95
imp 5799 5805
imp 5806 95
imp 5807 95
imp 5795 5808
imp 5809 95
imp 5810 95
imp 238 5811
imp 5812 95
imp 5813 95
all 5814
imp 5815 95
imp 5816 95
all 5817
imp 5818 95
imp 5792 5819
all 5820
spec 893 1594 4470
spec 5821 1615 5822
spec 5778 1853 5823
= 5699 4689
imp 5825 95
all 5826
imp 5827 95
+ 4694 1853
= 20 5829
imp 5830 95
all 5831
imp 5832 95
imp 5833 95
imp 5828 5834
imp 5835 95
imp 5836 95
imp 5621 5837
imp 5838 95
imp 5839 95
imp 238 5840
imp 5841 95
imp 5842 95
all 5843
imp 5844 95
imp 5845 95
all 5846
imp 5847 95
= 5172 0
= 0 1615
subst 5850 1615 1615 4914 4911
spec 1571 1609 4470
subst 5849 1613 1615 4470 5852
= 5172 199
refl 5172
law 5855
subst 5854 1609 1609 4795 5856
subst 5849 5172 1615 5853 5857
subst 5849 1615 1615 5851 5858
= 175 5172
imp 5860 95
all 5861
imp 5862 95
imp 5863 5618
all 5864
all 5865
s 5172
* 5867 8
s 5868
= 728 5869
imp 5870 95
all 5871
imp 5872 95
* 0 5869
+ 5874 118
= 20 5875
imp 5876 95
all 5877
imp 5878 95
imp 5879 95
imp 5873 5880
imp 5881 95
imp 5882 95
imp 5866 5883
imp 5884 95
imp 5885 95
imp 238 5886
imp 5887 95
imp 5888 95
all 5889
imp 5890 95
imp 5891 95
all 5892
imp 5893 95
= 1861 0
= 0 1853
subst 5896 1853 1853 5515 5512
* 1758 0
= 1861 5898
refl 1861
law 5900
subst 5899 1594 1594 4780 5901
= 1861 4784
subst 5903 1758 1758 5500 5901
subst 5895 1861 1861 5902 5904
subst 5895 1861 1853 4470 5905
subst 5895 1853 1853 5897 5906
= 175 1609
imp 5908 95
all 5909
imp 5910 95
imp 5911 5618
all 5912
all 5913
s 1758
+ 5915 0
* 5172 8
s 5917
= 5916 5918
imp 5919 95
all 5920
imp 5921 95
* 0 5918
+ 5923 1758
= 20 5924
imp 5925 95
all 5926
imp 5927 95
imp 5928 95
imp 5922 5929
imp 5930 95
imp 5931 95
imp 5914 5932
imp 5933 95
imp 5934 95
imp 238 5935
imp 5936 95
imp 5937 95
all 5938
imp 5939 95
imp 5940 95
all 5941
imp 5942 95
= 728 5918
imp 5944 95
all 5945
imp 5946 95
+ 5923 118
= 20 5948
imp 5949 95
all 5950
imp 5951 95
imp 5952 95
imp 5947 5953
imp 5954 95
imp 5955 95
imp 5914 5956
imp 5957 95
imp 5958 95
imp 238 5959
imp 5960 95
imp 5961 95
all 5962
imp 5963 95
imp 5964 95
all 5965
imp 5966 95
= 5753 5869
imp 5968 95
all 5969
imp 5970 95
+ 5874 5751
= 20 5972
imp 5973 95
all 5974
imp 5975 95
imp 5976 95
imp 5971 5977
imp 5978 95
imp 5979 95
imp 5866 5980
imp 5981 95
imp 5982 95
imp 238 5983
imp 5984 95
imp 5985 95
all 5986
imp 5987 95
imp 5988 95
all 5989
imp 5990 95
imp 5967 5991
spec 5821 1609 5822
spec 5992 1758 5993
= 5916 4689
imp 5995 95
all 5996
imp 5997 95
+ 4694 1758
= 20 5999
imp 6000 95
all 6001
imp 6002 95
imp 6003 95
imp 5998 6004
imp 6005 95
imp 6006 95
imp 5621 6007
imp 6008 95
imp 6009 95
imp 238 6010
imp 6011 95
imp 6012 95
all 6013
imp 6014 95
imp 6015 95
all 6016
imp 6017 95
s 1604
= 6019 0
spec 1571 1604 4470
subst 6020 1608 1609 4470 6021
= 6019 199
refl 6019
law 6024
subst 6023 1604 1604 5455 6025
subst 6020 6019 1609 6022 6026
subst 6020 1609 1609 5287 6027
= 175 6019
imp 6029 95
all 6030
imp 6031 95
imp 6032 5618
all 6033
all 6034
s 6019
* 6036 8
s 6037
= 728 6038
imp 6039 95
all 6040
imp 6041 95
* 0 6038
+ 6043 118
= 20 6044
imp 6045 95
all 6046
imp 6047 95
imp 6048 95
imp 6042 6049
imp 6050 95
imp 6051 95
imp 6035 6052
imp 6053 95
imp 6054 95
imp 238 6055
imp 6056 95
imp 6057 95
all 6058
imp 6059 95
imp 6060 95
all 6061
imp 6062 95
= 1863 0
= 0 1758
subst 6065 1758 1758 5500 5497
* 1670 0
= 1863 6067
refl 1863
law 6069
subst 6068 1594 1594 4780 6070
= 1863 4784
subst 6072 1670 1670 5485 6070
subst 6064 1863 1863 6071 6073
subst 6064 1863 1758 4470 6074
subst 6064 1758 1758 6066 6075
= 175 1604
imp 6077 95
all 6078
imp 6079 95
imp 6080 5618
all 6081
all 6082
s 1670
+ 6084 0
* 6019 8
s 6086
= 6085 6087
imp 6088 95
all 6089
imp 6090 95
* 0 6087
+ 6092 1670
= 20 6093
imp 6094 95
all 6095
imp 6096 95
imp 6097 95
imp 6091 6098
imp 6099 95
imp 6100 95
imp 6083 6101
imp 6102 95
imp 6103 95
imp 238 6104
imp 6105 95
imp 6106 95
all 6107
imp 6108 95
imp 6109 95
all 6110
imp 6111 95
= 728 6087
imp 6113 95
all 6114
imp 6115 95
+ 6092 118
= 20 6117
imp 6118 95
all 6119
imp 6120 95
imp 6121 95
imp 6116 6122
imp 6123 95
imp 6124 95
imp 6083 6125
imp 6126 95
imp 6127 95
imp 238 6128
imp 6129 95
imp 6130 95
all 6131
imp 6132 95
imp 6133 95
all 6134
imp 6135 95
= 5753 6038
imp 6137 95
all 6138
imp 6139 95
+ 6043 5751
= 20 6141
imp 6142 95
all 6143
imp 6144 95
imp 6145 95
imp 6140 6146
imp 6147 95
imp 6148 95
imp 6035 6149
imp 6150 95
imp 6151 95
imp 238 6152
imp 6153 95
imp 6154 95
all 6155
imp 6156 95
imp 6157 95
all 6158
imp 6159 95
imp 6136 6160
spec 5821 1604 5822
spec 6161 1670 6162
= 6085 4689
imp 6164 95
all 6165
imp 6166 95
+ 4694 1670
= 20 6168
imp 6169 95
all 6170
imp 6171 95
imp 6172 95
imp 6167 6173
imp 6174 95
imp 6175 95
imp 5621 6176
imp 6177 95
imp 6178 95
imp 238 6179
imp 6180 95
imp 6181 95
all 6182
imp 6183 95
imp 6184 95
all 6185
imp 6186 95
= 4727 0
= 0 1604
subst 6189 1604 1604 5455 5452
spec 1571 1598 4470
subst 6188 1602 1604 4470 6191
= 4727 199
refl 4727
law 6194
subst 6193 1598 1598 4607 6195
subst 6188 4727 1604 6192 6196
subst 6188 1604 1604 6190 6197
= 175 4727
imp 6199 95
all 6200
imp 6201 95
imp 6202 5618
all 6203
all 6204
s 4727
* 6206 8
s 6207
= 728 6208
imp 6209 95
all 6210
imp 6211 95
* 0 6208
+ 6213 118
= 20 6214
imp 6215 95
all 6216
imp 6217 95
imp 6218 95
imp 6212 6219
imp 6220 95
imp 6221 95
imp 6205 6222
imp 6223 95
imp 6224 95
imp 238 6225
imp 6226 95
imp 6227 95
all 6228
imp 6229 95
imp 6230 95
all 6231
imp 6232 95
= 1865 0
= 0 1670
subst 6235 1670 1670 5485 5482
* 1626 0
= 1865 6237
refl 1865
law 6239
subst 6238 1594 1594 4780 6240
= 1865 4784
subst 6242 1626 1626 5470 6240
subst 6234 1865 1865 6241 6243
subst 6234 1865 1670 4470 6244
subst 6234 1670 1670 6236 6245
imp 4723 5618
all 6247
all 6248
s 1626
+ 6250 0
= 6251 4729
imp 6252 95
all 6253
imp 6254 95
+ 4734 1626
= 20 6256
imp 6257 95
all 6258
imp 6259 95
imp 6260 95
imp 6255 6261
imp 6262 95
imp 6263 95
imp 6249 6264
imp 6265 95
imp 6266 95
imp 238 6267
imp 6268 95
imp 6269 95
all 6270
imp 6271 95
imp 6272 95
all 6273
imp 6274 95
= 728 4729
imp 6276 95
all 6277
imp 6278 95
+ 4734 118
= 20 6280
imp 6281 95
all 6282
imp 6283 95
imp 6284 95
imp 6279 6285
imp 6286 95
imp 6287 95
imp 6249 6288
imp 6289 95
imp 6290 95
imp 238 6291
imp 6292 95
imp 6293 95
all 6294
imp 6295 95
imp 6296 95
all 6297
imp 6298 95
= 5753 6208
imp 6300 95
all 6301
imp 6302 95
+ 6213 5751
= 20 6304
imp 6305 95
all 6306
imp 6307 95
imp 6308 95
imp 6303 6309
imp 6310 95
imp 6311 95
imp 6205 6312
imp 6313 95
imp 6314 95
imp 238 6315
imp 6316 95
imp 6317 95
all 6318
imp 6319 95
imp 6320 95
all 6321
imp 6322 95
imp 6299 6323
spec 5821 1598 5822
spec 6324 1626 6325
= 6251 4689
imp 6327 95
all 6328
imp 6329 95
+ 4694 1626
= 20 6331
imp 6332 95
all 6333
imp 6334 95
imp 6335 95
imp 6330 6336
imp 6337 95
imp 6338 95
imp 5621 6339
imp 6340 95
imp 6341 95
imp 238 6342
imp 6343 95
imp 6344 95
all 6345
imp 6346 95
imp 6347 95
all 6348
imp 6349 95
imp 4842 5618
all 6351
all 6352
imp 6353 4862
imp 6354 95
imp 6355 95
imp 238 6356
imp 6357 95
imp 6358 95
all 6359
imp 6360 95
imp 6361 95
all 6362
imp 6363 95
= 1867 0
= 0 1626
subst 6366 1626 1626 5470 5467
* 1604 0
= 1867 6368
refl 1867
law 6370
subst 6369 1594 1594 4780 6371
= 1867 4784
subst 6373 1604 1604 5455 6371
subst 6365 1867 1867 6372 6374
subst 6365 1867 1626 4470 6375
subst 6365 1626 1626 6367 6376
imp 4952 5618
all 6378
all 6379
+ 6019 0
= 6381 4959
imp 6382 95
all 6383
imp 6384 95
+ 4964 1604
= 20 6386
imp 6387 95
all 6388
imp 6389 95
imp 6390 95
imp 6385 6391
imp 6392 95
imp 6393 95
imp 6380 6394
imp 6395 95
imp 6396 95
imp 238 6397
imp 6398 95
imp 6399 95
all 6400
imp 6401 95
imp 6402 95
all 6403
imp 6404 95
imp 6380 4997
imp 6406 95
imp 6407 95
imp 238 6408
imp 6409 95
imp 6410 95
all 6411
imp 6412 95
imp 6413 95
all 6414
imp 6415 95
= 5753 4848
imp 6417 95
all 6418
imp 6419 95
+ 4853 5751
= 20 6421
imp 6422 95
all 6423
imp 6424 95
imp 6425 95
imp 6420 6426
imp 6427 95
imp 6428 95
imp 6353 6429
imp 6430 95
imp 6431 95
imp 238 6432
imp 6433 95
imp 6434 95
all 6435
imp 6436 95
imp 6437 95
all 6438
imp 6439 95
imp 6416 6440
spec 5821 1594 5822
spec 6441 1604 6442
= 6381 4689
imp 6444 95
all 6445
imp 6446 95
+ 4694 1604
= 20 6448
imp 6449 95
all 6450
imp 6451 95
imp 6452 95
imp 6447 6453
imp 6454 95
imp 6455 95
imp 5621 6456
imp 6457 95
imp 6458 95
imp 238 6459
imp 6460 95
imp 6461 95
all 6462
imp 6463 95
imp 6464 95
all 6465
imp 6466 95
imp 5121 5618
all 6468
all 6469
imp 6470 5140
imp 6471 95
imp 6472 95
imp 238 6473
imp 6474 95
imp 6475 95
all 6476
imp 6477 95
imp 6478 95
all 6479
imp 6480 95
= 1813 0
= 1813 4784
subst 6483 1594 1594 4780 4782
subst 6482 1813 1813 4783 6484
subst 6482 1813 1604 4470 6485
subst 6482 1604 1604 6190 6486
imp 5168 5618
all 6488
all 6489
+ 4827 0
= 6491 5174
imp 6492 95
all 6493
imp 6494 95
+ 5179 1594
= 20 6496
imp 6497 95
all 6498
imp 6499 95
imp 6500 95
imp 6495 6501
imp 6502 95
imp 6503 95
imp 6490 6504
imp 6505 95
imp 6506 95
imp 238 6507
imp 6508 95
imp 6509 95
all 6510
imp 6511 95
imp 6512 95
all 6513
imp 6514 95
imp 6490 5212
imp 6516 95
imp 6517 95
imp 238 6518
imp 6519 95
imp 6520 95
all 6521
imp 6522 95
imp 6523 95
all 6524
imp 6525 95
= 5753 5126
imp 6527 95
all 6528
imp 6529 95
+ 5131 5751
= 20 6531
imp 6532 95
all 6533
imp 6534 95
imp 6535 95
imp 6530 6536
imp 6537 95
imp 6538 95
imp 6470 6539
imp 6540 95
imp 6541 95
imp 238 6542
imp 6543 95
imp 6544 95
all 6545
imp 6546 95
imp 6547 95
all 6548
imp 6549 95
imp 6526 6550
spec 5821 57 5822
spec 6551 1594 6552
= 6491 4689
imp 6554 95
all 6555
imp 6556 95
+ 4694 1594
= 20 6558
imp 6559 95
all 6560
imp 6561 95
imp 6562 95
imp 6557 6563
imp 6564 95
imp 6565 95
imp 5621 6566
imp 6567 95
imp 6568 95
imp 238 6569
imp 6570 95
imp 6571 95
all 6572
imp 6573 95
imp 6574 95
all 6575
imp 6576 95
= 1841 0
= 1841 61
refl 1841
law 6580
subst 6579 1594 1594 4780 6581
= 1841 4784
subst 6583 57 57 4535 6581
subst 6578 1841 1841 6582 6584
subst 6578 1841 1594 4470 6585
subst 6578 1594 1594 5109 6586
imp 242 5618
all 6588
all 6589
imp 6590 282
imp 6591 95
imp 6592 95
imp 238 6593
imp 6594 95
imp 6595 95
all 6596
imp 6597 95
imp 6598 95
all 6599
imp 6600 95
imp 6590 931
imp 6602 95
imp 6603 95
imp 238 6604
imp 6605 95
imp 6606 95
all 6607
imp 6608 95
imp 6609 95
all 6610
imp 6611 95
= 5753 5174
imp 6613 95
all 6614
imp 6615 95
+ 5179 5751
= 20 6617
imp 6618 95
all 6619
imp 6620 95
imp 6621 95
imp 6616 6622
imp 6623 95
imp 6624 95
imp 6490 6625
imp 6626 95
imp 6627 95
imp 238 6628
imp 6629 95
imp 6630 95
all 6631
imp 6632 95
imp 6633 95
all 6634
imp 6635 95
imp 6612 6636
spec 5821 1 5822
spec 6637 57 6638
spec 293 1594 4470
mp 6601 6639 6640
subst 6526 1841 1594 6587 6641
subst 6577 57 57 5284 6642
mp 6515 6553 6643
subst 6481 1813 1604 6487 6644
subst 6467 222 1594 5117 6645
mp 6405 6443 6646
subst 6364 1867 1626 6377 6647
subst 6350 4827 1598 4838 6648
mp 6275 6326 6649
subst 6233 1865 1670 6246 6650
subst 6187 4727 1604 6198 6651
mp 6112 6163 6652
subst 6063 1863 1758 6076 6653
subst 6018 6019 1609 6028 6654
mp 5943 5994 6655
subst 5894 1861 1853 5907 6656
subst 5848 5172 1615 5859 6657
mp 5726 5824 6658
subst 5679 1859 1857 5690 6659
subst 5632 5633 1620 5644 6660
subst 5599 1594 222 5602 6661
subst 5559 1620 1622 5564 6662
subst 5386 1857 1857 5532 6663
mp 2817 5362 6664
spec 2779 1598 4470
= 1874 0
= 1874 2777
refl 1874
law 6669
subst 6668 1598 1598 4607 6670
+ 0 1598
= 1874 6672
subst 6673 1811 1811 4682 6670
subst 6667 1874 1874 6671 6674
subst 6667 1874 1857 4470 6675
subst 6667 1857 1857 5531 6676
mp 1875 6666 6677
intro 6678
mp 2781 6665 6679
= 728 2751
imp 6681 95
all 6682
imp 6683 95
+ 2756 118
= 20 6685
imp 6686 95
all 6687
imp 6688 95
imp 6689 95
imp 6684 6690
imp 6691 95
imp 6692 95
imp 2747 6693
imp 6694 95
imp 6695 95
imp 238 6696
imp 6697 95
imp 6698 95
all 6699
imp 6700 95
imp 6701 95
all 6702
imp 6703 95
= 1878 0
= 0 1878
+ 1878 1
spec 3 1878 4470
+ 1878 0
= 6707 6709
refl 6707
law 6711
subst 6710 1 1 4549 6712
= 1878 2
= 1877 0
= 1876 4541
refl 1876
law 6717
subst 6716 1857 1857 5530 6718
* 0 1857
= 1877 6720
refl 1877
law 6722
subst 6721 222 1594 4470 6723
subst 6715 1876 1876 6719 6724
subst 6715 1876 1878 4470 6725
refl 1878
law 6727
subst 6714 1877 1878 6726 6728
subst 6705 6707 6707 6713 6729
subst 6705 6707 1878 6708 6730
subst 6706 1878 1878 6731 6728
subst 6705 1878 1878 6732 6731
= 2749 4689
imp 6734 95
all 6735
imp 6736 95
+ 4694 1878
= 20 6738
imp 6739 95
all 6740
imp 6741 95
imp 6742 95
imp 6737 6743
imp 6744 95
imp 6745 95
imp 5535 6746
imp 6747 95
imp 6748 95
imp 238 6749
imp 6750 95
imp 6751 95
all 6752
imp 6753 95
imp 6754 95
all 6755
imp 6756 95
= 0 1628
refl 1628
law 6759
subst 6758 1628 1626 4470 6760
subst 5432 1626 1628 6761 5470
= 175 1626
imp 6763 95
all 6764
imp 6765 95
imp 6766 278
all 6767
all 6768
* 6250 8
s 6770
= 2749 6771
imp 6772 95
all 6773
imp 6774 95
* 0 6771
+ 6776 1878
= 20 6777
imp 6778 95
all 6779
imp 6780 95
imp 6781 95
imp 6775 6782
imp 6783 95
imp 6784 95
imp 6769 6785
imp 6786 95
imp 6787 95
imp 238 6788
imp 6789 95
imp 6790 95
all 6791
imp 6792 95
imp 6793 95
all 6794
imp 6795 95
imp 5621 6746
imp 6797 95
imp 6798 95
imp 238 6799
imp 6800 95
imp 6801 95
all 6802
imp 6803 95
imp 6804 95
all 6805
imp 6806 95
= 5572 0
spec 1571 1620 4470
subst 6808 1624 1626 4470 6809
= 5572 199
refl 5572
law 6812
subst 6811 1620 1620 4622 6813
subst 6808 5572 1626 6810 6814
subst 6808 1626 1626 6367 6815
= 175 5572
imp 6817 95
all 6818
imp 6819 95
imp 6820 5618
all 6821
all 6822
s 5572
* 6824 8
s 6825
= 728 6826
imp 6827 95
all 6828
imp 6829 95
* 0 6826
+ 6831 118
= 20 6832
imp 6833 95
all 6834
imp 6835 95
imp 6836 95
imp 6830 6837
imp 6838 95
imp 6839 95
imp 6823 6840
imp 6841 95
imp 6842 95
imp 238 6843
imp 6844 95
imp 6845 95
all 6846
imp 6847 95
imp 6848 95
all 6849
imp 6850 95
= 1880 0
* 1857 0
= 1880 6853
refl 1880
law 6855
subst 6854 1594 1594 4780 6856
= 1880 4784
subst 6858 1857 1857 5530 6856
subst 6852 1880 1880 6857 6859
subst 6852 1880 1878 4470 6860
subst 6852 1878 1878 6732 6861
imp 5568 5618
all 6863
all 6864
imp 6865 5588
imp 6866 95
imp 6867 95
imp 238 6868
imp 6869 95
imp 6870 95
all 6871
imp 6872 95
imp 6873 95
all 6874
imp 6875 95
= 728 5574
imp 6877 95
all 6878
imp 6879 95
+ 5579 118
= 20 6881
imp 6882 95
all 6883
imp 6884 95
imp 6885 95
imp 6880 6886
imp 6887 95
imp 6888 95
imp 6865 6889
imp 6890 95
imp 6891 95
imp 238 6892
imp 6893 95
imp 6894 95
all 6895
imp 6896 95
imp 6897 95
all 6898
imp 6899 95
= 5753 6826
imp 6901 95
all 6902
imp 6903 95
+ 6831 5751
= 20 6905
imp 6906 95
all 6907
imp 6908 95
imp 6909 95
imp 6904 6910
imp 6911 95
imp 6912 95
imp 6823 6913
imp 6914 95
imp 6915 95
imp 238 6916
imp 6917 95
imp 6918 95
all 6919
imp 6920 95
imp 6921 95
all 6922
imp 6923 95
imp 6900 6924
spec 5821 1620 5822
spec 6925 1857 6926
mp 6876 6927 6661
subst 6851 1880 1878 6862 6928
subst 6807 5572 1626 6816 6929
subst 6796 1594 222 5602 6930
subst 6757 1626 1628 6762 6931
subst 6704 1878 1878 6733 6932
mp 2776 6680 6933
* 1902 1902
+ 6935 0
= 6936 2736
imp 6937 95
all 6938
imp 6939 95
= 2735 6935
imp 6941 95
all 6942
imp 6943 95
= 2962 6935
imp 6945 95
all 6946
imp 6947 95
= 6936 8
imp 6949 95
all 6950
imp 6951 95
= 2962 8
imp 6953 95
all 6954
imp 6955 95
imp 6952 6956
imp 6948 6957
= 3128 20
imp 6959 95
all 6960
imp 6961 95
= 3128 8
imp 6963 95
all 6964
imp 6965 95
imp 114 6966
imp 6962 6967
all 6968
* 222 258
spec 131 6970 4470
spec 6969 6935 6971
spec 6958 2736 6972
s 2734
+ 6974 0
= 6975 6935
imp 6976 95
all 6977
imp 6978 95
= 2735 6974
imp 6980 95
all 6981
imp 6982 95
s 2961
= 2962 6984
imp 6985 95
all 6986
imp 6987 95
+ 6984 0
= 6989 8
imp 6990 95
all 6991
imp 6992 95
imp 6993 6956
imp 6988 6994
s 6970
spec 6969 6996 6971
spec 6995 6935 6997
spec 108 6970 4470
mp 6983 6998 6999
* 624 624
* 626 626
* 199 199
= 7002 7003
refl 7001
law 7005
subst 7004 133 1765 4470 7006
* 258 258
+ 7008 0
= 7009 2734
imp 7010 95
all 7011
imp 7012 95
= 6975 7002
imp 7014 95
all 7015
imp 7016 95
imp 7017 95
imp 7013 7018
imp 7019 95
= 1882 2961
imp 7021 95
all 7022
imp 7023 95
= 6989 1887
imp 7025 95
all 7026
imp 7027 95
imp 7028 95
imp 7024 7029
imp 7030 95
imp 7031 7028
spec 1896 6970 4470
spec 7032 133 7033
mp 7020 7034 4470
subst 6993 7001 6935 7007 7035
mp 6979 7000 7036
mp 6944 6973 7037
+ 6935 1808
= 7039 2736
spec 6938 1808 4470
= 7039 0
= 0 2736
= 2736 0
= 1992 5155
refl 1992
law 7046
subst 7045 1878 1878 6731 7047
* 0 1878
= 2736 7049
refl 2736
law 7051
subst 7050 1611 1609 4470 7052
subst 7044 1992 1992 7048 7053
subst 7044 1992 1978 4470 7054
subst 7043 2736 1978 7055 7052
+ 1942 0
= 1976 7057
= 1808 0
+ 1808 1
spec 3 1808 4470
= 7060 4532
refl 7060
law 7063
subst 7062 1 1 4549 7064
= 1808 2
refl 1808
law 7067
subst 7066 1807 1808 4677 7068
subst 7059 7060 7060 7065 7069
subst 7059 7060 1808 7061 7070
refl 1976
law 7072
subst 7058 1808 1808 7071 7073
+ 0 1808
= 7039 7075
= 6935 0
* 1900 1902
* 1900 0
= 7078 7079
refl 7078
law 7081
subst 7080 1902 1900 4470 7082
* 0 1902
= 6935 7084
refl 6935
law 7086
subst 7085 1902 1900 4470 7087
subst 7077 7078 1940 7083 7088
subst 7077 1940 1942 4470 7089
refl 7039
law 7091
subst 7076 6935 1942 7090 7092
subst 7042 1976 1976 7074 7093
subst 7042 1976 1978 4470 7094
subst 7042 1978 2736 7056 7095
mp 7040 7041 7096
intro 7097
mp 6940 7038 7098
mp 2740 6934 7099
= 2000 0
= 0 2000
+ 2000 1
spec 3 2000 4470
+ 2000 0
= 7103 7105
refl 7103
law 7107
subst 7106 1 1 4549 7108
= 2000 2
= 1999 0
= 1998 4541
= 1996 0
+ 1996 1
spec 3 1996 4470
+ 1996 0
= 7114 7116
refl 7114
law 7118
subst 7117 1 1 4549 7119
= 1996 2
= 1995 0
= 1994 4541
refl 1994
law 7124
subst 7123 1878 1878 6731 7125
= 1995 7049
refl 1995
law 7128
subst 7127 222 1594 4470 7129
subst 7122 1994 1994 7126 7130
subst 7122 1994 1996 4470 7131
refl 1996
law 7133
subst 7121 1995 1996 7132 7134
subst 7113 7114 7114 7120 7135
subst 7113 7114 1996 7115 7136
refl 1998
law 7138
subst 7112 1996 1996 7137 7139
* 0 1996
= 1999 7141
refl 1999
law 7143
subst 7142 222 1594 4470 7144
subst 7111 1998 1998 7140 7145
subst 7111 1998 2000 4470 7146
refl 2000
law 7148
subst 7110 1999 2000 7147 7149
subst 7101 7103 7103 7109 7150
subst 7101 7103 2000 7104 7151
subst 7102 2000 2000 7152 7149
subst 7101 2000 2000 7153 7152
= 2706 4689
imp 7155 95
all 7156
imp 7157 95
+ 4694 2000
= 20 7159
imp 7160 95
all 7161
imp 7162 95
imp 7163 95
imp 7158 7164
imp 7165 95
imp 7166 95
imp 5535 7167
imp 7168 95
imp 7169 95
imp 238 7170
imp 7171 95
imp 7172 95
all 7173
imp 7174 95
imp 7175 95
all 7176
imp 7177 95
= 1637 0
= 0 1639
refl 1639
law 7181
subst 7180 1639 1637 4470 7182
+ 1637 1
spec 3 1637 4470
+ 1637 0
= 7184 7186
refl 7184
law 7188
subst 7187 1 1 4549 7189
= 1637 2
= 1636 0
= 2004 4541
refl 2004
law 7194
subst 7193 1609 1609 4795 7195
= 1636 4880
refl 1636
law 7198
subst 7197 222 1594 4470 7199
subst 7192 2004 2004 7196 7200
subst 7192 2004 1637 4470 7201
refl 1637
law 7203
subst 7191 1636 1637 7202 7204
subst 7179 7184 7184 7190 7205
subst 7179 7184 1637 7185 7206
subst 7179 1637 1639 7183 7207
= 175 1637
imp 7209 95
all 7210
imp 7211 95
imp 7212 278
all 7213
all 7214
s 1637
* 7216 8
s 7217
= 2706 7218
imp 7219 95
all 7220
imp 7221 95
* 0 7218
+ 7223 2000
= 20 7224
imp 7225 95
all 7226
imp 7227 95
imp 7228 95
imp 7222 7229
imp 7230 95
imp 7231 95
imp 7215 7232
imp 7233 95
imp 7234 95
imp 238 7235
imp 7236 95
imp 7237 95
all 7238
imp 7239 95
imp 7240 95
all 7241
imp 7242 95
imp 5621 7167
imp 7244 95
imp 7245 95
imp 238 7246
imp 7247 95
imp 7248 95
all 7249
imp 7250 95
imp 7251 95
all 7252
imp 7253 95
s 1631
= 7255 0
= 0 1637
subst 7257 1637 1637 7207 7204
spec 1571 1631 4470
subst 7256 1635 1637 4470 7259
= 7255 199
= 1631 0
= 1630 5435
refl 1630
law 7264
subst 7263 57 57 4535 7265
= 1631 1570
refl 1631
law 7268
subst 7267 1625 1626 5465 7269
subst 7262 1630 1630 7266 7270
subst 7262 1630 1631 4470 7271
refl 7255
law 7273
subst 7261 1631 1631 7272 7274
subst 7256 7255 1637 7260 7275
subst 7256 1637 1637 7258 7276
= 175 7255
imp 7278 95
all 7279
imp 7280 95
imp 7281 5618
all 7282
all 7283
s 7255
* 7285 8
s 7286
= 728 7287
imp 7288 95
all 7289
imp 7290 95
* 0 7287
+ 7292 118
= 20 7293
imp 7294 95
all 7295
imp 7296 95
imp 7297 95
imp 7291 7298
imp 7299 95
imp 7300 95
imp 7284 7301
imp 7302 95
imp 7303 95
imp 238 7304
imp 7305 95
imp 7306 95
all 7307
imp 7308 95
imp 7309 95
all 7310
imp 7311 95
= 2006 0
* 1996 0
= 2006 7314
refl 2006
law 7316
subst 7315 1594 1594 4780 7317
= 2006 4784
subst 7319 1996 1996 7137 7317
subst 7313 2006 2006 7318 7320
subst 7313 2006 2000 4470 7321
subst 7313 2000 2000 7153 7322
= 175 1631
imp 7324 95
all 7325
imp 7326 95
imp 7327 5618
all 7328
all 7329
s 1996
+ 7331 0
* 7255 8
s 7333
= 7332 7334
imp 7335 95
all 7336
imp 7337 95
* 0 7334
+ 7339 1996
= 20 7340
imp 7341 95
all 7342
imp 7343 95
imp 7344 95
imp 7338 7345
imp 7346 95
imp 7347 95
imp 7330 7348
imp 7349 95
imp 7350 95
imp 238 7351
imp 7352 95
imp 7353 95
all 7354
imp 7355 95
imp 7356 95
all 7357
imp 7358 95
= 728 7334
imp 7360 95
all 7361
imp 7362 95
+ 7339 118
= 20 7364
imp 7365 95
all 7366
imp 7367 95
imp 7368 95
imp 7363 7369
imp 7370 95
imp 7371 95
imp 7330 7372
imp 7373 95
imp 7374 95
imp 238 7375
imp 7376 95
imp 7377 95
all 7378
imp 7379 95
imp 7380 95
all 7381
imp 7382 95
= 5753 7287
imp 7384 95
all 7385
imp 7386 95
+ 7292 5751
= 20 7388
imp 7389 95
all 7390
imp 7391 95
imp 7392 95
imp 7387 7393
imp 7394 95
imp 7395 95
imp 7284 7396
imp 7397 95
imp 7398 95
imp 238 7399
imp 7400 95
imp 7401 95
all 7402
imp 7403 95
imp 7404 95
all 7405
imp 7406 95
imp 7383 7407
spec 5821 1631 5822
spec 7408 1996 7409
= 7332 4689
imp 7411 95
all 7412
imp 7413 95
+ 4694 1996
= 20 7415
imp 7416 95
all 7417
imp 7418 95
imp 7419 95
imp 7414 7420
imp 7421 95
imp 7422 95
imp 5621 7423
imp 7424 95
imp 7425 95
imp 238 7426
imp 7427 95
imp 7428 95
all 7429
imp 7430 95
imp 7431 95
all 7432
imp 7433 95
= 6250 0
= 0 1631
subst 7436 1631 1631 7272 7269
spec 1571 1626 4470
subst 7435 1630 1631 4470 7438
= 6250 199
refl 6250
law 7441
subst 7440 1626 1626 5470 7442
subst 7435 6250 1631 7439 7443
subst 7435 1631 1631 7437 7444
= 175 6250
imp 7446 95
all 7447
imp 7448 95
imp 7449 5618
all 7450
all 7451
s 6250
* 7453 8
s 7454
= 728 7455
imp 7456 95
all 7457
imp 7458 95
* 0 7455
+ 7460 118
= 20 7461
imp 7462 95
all 7463
imp 7464 95
imp 7465 95
imp 7459 7466
imp 7467 95
imp 7468 95
imp 7452 7469
imp 7470 95
imp 7471 95
imp 238 7472
imp 7473 95
imp 7474 95
all 7475
imp 7476 95
imp 7477 95
all 7478
imp 7479 95
= 2008 0
= 0 1996
subst 7482 1996 1996 7137 7134
* 1878 0
= 2008 7484
refl 2008
law 7486
subst 7485 1594 1594 4780 7487
= 2008 4784
subst 7489 1878 1878 6731 7487
subst 7481 2008 2008 7488 7490
subst 7481 2008 1996 4470 7491
subst 7481 1996 1996 7483 7492
imp 6766 5618
all 7494
all 7495
imp 7496 6785
imp 7497 95
imp 7498 95
imp 238 7499
imp 7500 95
imp 7501 95
all 7502
imp 7503 95
imp 7504 95
all 7505
imp 7506 95
= 728 6771
imp 7508 95
all 7509
imp 7510 95
+ 6776 118
= 20 7512
imp 7513 95
all 7514
imp 7515 95
imp 7516 95
imp 7511 7517
imp 7518 95
imp 7519 95
imp 7496 7520
imp 7521 95
imp 7522 95
imp 238 7523
imp 7524 95
imp 7525 95
all 7526
imp 7527 95
imp 7528 95
all 7529
imp 7530 95
= 5753 7455
imp 7532 95
all 7533
imp 7534 95
+ 7460 5751
= 20 7536
imp 7537 95
all 7538
imp 7539 95
imp 7540 95
imp 7535 7541
imp 7542 95
imp 7543 95
imp 7452 7544
imp 7545 95
imp 7546 95
imp 238 7547
imp 7548 95
imp 7549 95
all 7550
imp 7551 95
imp 7552 95
all 7553
imp 7554 95
imp 7531 7555
spec 5821 1626 5822
spec 7556 1878 7557
mp 7507 7558 6930
subst 7480 2008 1996 7493 7559
subst 7434 6250 1631 7445 7560
mp 7359 7410 7561
subst 7312 2006 2000 7323 7562
subst 7254 7255 1637 7277 7563
subst 7243 1594 222 5602 7564
subst 7178 1637 1639 7208 7565
subst 2990 2000 2000 7154 7566
mp 2733 7100 7567
= 2735 2078
imp 7569 95
all 7570
imp 7571 95
= 295 222
imp 7573 95
all 7574
imp 7575 95
= 2962 1767
imp 7577 95
all 7578
imp 7579 95
imp 7580 2995
imp 7576 7581
= 1576 1767
imp 7583 95
all 7584
imp 7585 95
imp 7586 114
imp 7576 7587
all 7588
spec 2039 222 4470
spec 7589 258 7590
spec 7582 2000 7591
spec 299 57 4470
mp 7576 7592 7593
+ 2736 0
= 7595 2078
imp 7596 95
all 7597
imp 7598 95
= 7595 8
imp 7600 95
all 7601
imp 7602 95
imp 7603 6956
imp 2966 7604
spec 6969 2736 6971
spec 7605 2078 7606
mp 2740 7607 7099
+ 2736 2059
= 7609 2078
spec 7597 2059 4470
= 7609 0
= 0 2078
= 2078 0
= 2081 4541
refl 2081
law 7616
subst 7615 2000 2000 7152 7617
* 0 2000
= 2078 7619
refl 2078
law 7621
subst 7620 222 1594 4470 7622
subst 7614 2081 2081 7618 7623
subst 7614 2081 2079 4470 7624
subst 7613 2078 2079 7625 7622
+ 1978 0
= 2077 7627
= 2059 0
+ 2059 1
spec 3 2059 4470
+ 2059 0
= 7630 7632
refl 7630
law 7634
subst 7633 1 1 4549 7635
= 2059 2
= 2058 0
= 2057 4541
= 2055 0
+ 2055 1
spec 3 2055 4470
+ 2055 0
= 7641 7643
refl 7641
law 7645
subst 7644 1 1 4549 7646
= 2055 2
= 2054 0
= 2053 4541
= 2051 0
+ 2051 1
spec 3 2051 4470
+ 2051 0
= 7652 7654
refl 7652
law 7656
subst 7655 1 1 4549 7657
= 2051 2
= 2050 0
= 2049 4541
= 2047 0
+ 2047 1
spec 3 2047 4470
+ 2047 0
= 7663 7665
refl 7663
law 7667
subst 7666 1 1 4549 7668
= 2047 2
= 2046 0
= 2045 4541
= 2043 0
+ 2043 1
spec 3 2043 4470
+ 2043 0
= 7674 7676
refl 7674
law 7678
subst 7677 1 1 4549 7679
= 2043 2
= 2042 0
= 2041 4541
= 1714 0
+ 1714 1
spec 3 1714 4470
= 7685 4883
refl 7685
law 7688
subst 7687 1 1 4549 7689
= 1714 2
refl 1714
law 7692
subst 7691 1713 1714 4939 7693
subst 7684 7685 7685 7690 7694
subst 7684 7685 1714 7686 7695
refl 2041
law 7697
subst 7683 1714 1714 7696 7698
* 0 1714
= 2042 7700
refl 2042
law 7702
subst 7701 222 1594 4470 7703
subst 7682 2041 2041 7699 7704
subst 7682 2041 2043 4470 7705
refl 2043
law 7707
subst 7681 2042 2043 7706 7708
subst 7673 7674 7674 7680 7709
subst 7673 7674 2043 7675 7710
refl 2045
law 7712
subst 7672 2043 2043 7711 7713
* 0 2043
= 2046 7715
refl 2046
law 7717
subst 7716 222 1594 4470 7718
subst 7671 2045 2045 7714 7719
subst 7671 2045 2047 4470 7720
refl 2047
law 7722
subst 7670 2046 2047 7721 7723
subst 7662 7663 7663 7669 7724
subst 7662 7663 2047 7664 7725
refl 2049
law 7727
subst 7661 2047 2047 7726 7728
* 0 2047
= 2050 7730
refl 2050
law 7732
subst 7731 222 1594 4470 7733
subst 7660 2049 2049 7729 7734
subst 7660 2049 2051 4470 7735
refl 2051
law 7737
subst 7659 2050 2051 7736 7738
subst 7651 7652 7652 7658 7739
subst 7651 7652 2051 7653 7740
refl 2053
law 7742
subst 7650 2051 2051 7741 7743
* 0 2051
= 2054 7745
refl 2054
law 7747
subst 7746 222 1594 4470 7748
subst 7649 2053 2053 7744 7749
subst 7649 2053 2055 4470 7750
refl 2055
law 7752
subst 7648 2054 2055 7751 7753
subst 7640 7641 7641 7647 7754
subst 7640 7641 2055 7642 7755
refl 2057
law 7757
subst 7639 2055 2055 7756 7758
* 0 2055
= 2058 7760
refl 2058
law 7762
subst 7761 222 1594 4470 7763
subst 7638 2057 2057 7759 7764
subst 7638 2057 2059 4470 7765
refl 2059
law 7767
subst 7637 2058 2059 7766 7768
subst 7629 7630 7630 7636 7769
subst 7629 7630 2059 7631 7770
refl 2077
law 7772
subst 7628 2059 2059 7771 7773
+ 0 2059
= 7609 7775
refl 7609
law 7777
subst 7776 2736 1978 7055 7778
subst 7612 2077 2077 7774 7779
subst 7612 2077 2079 4470 7780
subst 7612 2079 2078 7626 7781
mp 7610 7611 7782
intro 7783
mp 7599 7608 7784
mp 7572 7594 7785
mp 2697 7568 7786
* 2682 118
+ 7788 0
= 7789 20
imp 7790 95
all 7791
imp 7792 95
* 1628 575
+ 2640 7794
+ 1639 7795
* 1600 7796
+ 7797 0
= 7798 2961
imp 7799 95
all 7800
imp 7801 95
imp 1412 2345
all 7803
all 7804
imp 7805 1432
imp 7806 95
imp 7807 95
imp 238 7808
imp 7809 95
imp 7810 95
all 7811
imp 7812 95
imp 7813 95
all 7814
imp 7815 95
imp 2348 2904
imp 7817 95
imp 7818 95
imp 238 7819
imp 7820 95
imp 7821 95
all 7822
imp 7823 95
imp 7824 95
all 7825
imp 7826 95
= 2317 2961
imp 7828 95
imp 2315 7829
imp 7830 95
imp 7831 95
all 7832
imp 7833 95
imp 2311 7834
imp 7835 95
imp 2307 7836
imp 7837 95
= 258 1
imp 2305 7839
* 1600 575
+ 7841 0
= 7842 2318
imp 7843 95
imp 2315 7844
imp 7845 95
imp 7846 95
all 7847
imp 7848 95
imp 2311 7849
imp 7850 95
imp 7840 7851
imp 7852 95
imp 1360 2345
all 7854
all 7855
imp 7856 2948
imp 7857 95
imp 7858 95
imp 238 7859
imp 7860 95
imp 7861 95
all 7862
imp 7863 95
imp 7864 95
all 7865
imp 7866 95
* 1628 582
+ 2640 7868
+ 1639 7869
* 1600 7870
+ 7871 0
= 7872 2318
imp 7873 95
all 7874
imp 7875 95
* 3037 133
+ 7877 0
= 7878 118
imp 7879 95
all 7880
imp 7881 95
imp 7876 7882
imp 3042 7883
imp 3036 7884
imp 2407 7885
imp 7867 7886
imp 7853 7887
= 575 1
imp 2305 7889
+ 3894 0
= 7891 3272
imp 7892 95
imp 2315 7893
imp 7894 95
imp 7895 95
all 7896
imp 7897 95
imp 2311 7898
imp 7899 95
imp 7890 7900
imp 7901 95
imp 7805 3091
imp 7903 95
imp 7904 95
imp 238 7905
imp 7906 95
imp 7907 95
all 7908
imp 7909 95
imp 7910 95
all 7911
imp 7912 95
imp 1307 2345
all 7914
all 7915
imp 7916 1344
imp 7917 95
imp 7918 95
imp 238 7919
imp 7920 95
imp 7921 95
all 7922
imp 7923 95
imp 7924 95
all 7925
imp 7926 95
= 2428 3272
imp 7928 95
all 7929
imp 7930 95
* 3177 258
+ 7932 0
= 7933 133
imp 7934 95
all 7935
imp 7936 95
imp 7931 7937
imp 3182 7938
imp 2421 7939
imp 7927 7940
imp 7913 7941
imp 7902 7942
all 7943
* 1628 258
+ 2640 7945
+ 1639 7946
= 582 1
imp 2305 7948
* 1600 753
+ 7950 0
= 7951 2872
imp 7952 95
imp 2315 7953
imp 7954 95
imp 7955 95
all 7956
imp 7957 95
imp 2311 7958
imp 7959 95
imp 7949 7960
imp 7961 95
imp 2379 3231
imp 7963 95
imp 7964 95
imp 238 7965
imp 7966 95
imp 7967 95
all 7968
imp 7969 95
imp 7970 95
all 7971
imp 7972 95
imp 3489 2345
all 7974
all 7975
= 1380 3513
imp 7977 95
all 7978
imp 7979 95
+ 3518 258
= 20 7981
imp 7982 95
all 7983
imp 7984 95
imp 7985 95
imp 7980 7986
imp 7987 95
imp 7988 95
imp 7976 7989
imp 7990 95
imp 7991 95
imp 238 7992
imp 7993 95
imp 7994 95
all 7995
imp 7996 95
imp 7997 95
all 7998
imp 7999 95
= 2428 2872
imp 8001 95
all 8002
imp 8003 95
* 3321 575
+ 8005 0
= 8006 118
imp 8007 95
all 8008
imp 8009 95
imp 8004 8010
imp 3326 8011
imp 2421 8012
imp 8000 8013
imp 7973 8014
imp 7962 8015
all 8016
all 8017
= 753 1
imp 2305 8019
* 1600 786
+ 8021 0
= 8022 2916
imp 8023 95
imp 2315 8024
imp 8025 95
imp 8026 95
all 8027
imp 8028 95
imp 2311 8029
imp 8030 95
imp 8020 8031
imp 8032 95
imp 3617 2345
all 8034
all 8035
= 1380 3640
imp 8037 95
all 8038
imp 8039 95
+ 3645 258
= 20 8041
imp 8042 95
all 8043
imp 8044 95
imp 8045 95
imp 8040 8046
imp 8047 95
imp 8048 95
imp 8036 8049
imp 8050 95
imp 8051 95
imp 238 8052
imp 8053 95
imp 8054 95
all 8055
imp 8056 95
imp 8057 95
all 8058
imp 8059 95
= 2428 2916
imp 8061 95
all 8062
imp 8063 95
* 3462 133
+ 8065 0
= 8066 118
imp 8067 95
all 8068
imp 8069 95
imp 8064 8070
imp 3467 8071
imp 2421 8072
imp 8060 8073
imp 7927 8074
imp 8033 8075
all 8076
all 8077
all 8078
= 2317 3058
imp 8080 95
imp 2315 8081
imp 8082 95
imp 8083 95
all 8084
imp 8085 95
imp 2311 8086
imp 8087 95
imp 2307 8088
imp 8089 95
imp 1247 2345
all 8091
all 8092
= 1380 1275
imp 8094 95
all 8095
imp 8096 95
+ 1280 258
= 20 8098
imp 8099 95
all 8100
imp 8101 95
imp 8102 95
imp 8097 8103
imp 8104 95
imp 8105 95
imp 8093 8106
imp 8107 95
imp 8108 95
imp 238 8109
imp 8110 95
imp 8111 95
all 8112
imp 8113 95
imp 8114 95
all 8115
imp 8116 95
= 2428 3058
imp 8118 95
all 8119
imp 8120 95
* 3589 133
+ 8122 0
= 8123 118
imp 8124 95
all 8125
imp 8126 95
imp 8121 8127
imp 3594 8128
imp 2421 8129
imp 8117 8130
imp 2372 8131
imp 8090 8132
all 8133
all 8134
all 8135
all 8136
= 2317 1444
imp 8138 95
imp 2315 8139
imp 8140 95
imp 8141 95
all 8142
imp 8143 95
imp 2311 8144
imp 8145 95
imp 2307 8146
imp 8147 95
imp 3844 2345
all 8149
all 8150
= 1380 3868
imp 8152 95
all 8153
imp 8154 95
+ 3873 258
= 20 8156
imp 8157 95
all 8158
imp 8159 95
imp 8160 95
imp 8155 8161
imp 8162 95
imp 8163 95
imp 8151 8164
imp 8165 95
imp 8166 95
imp 238 8167
imp 8168 95
imp 8169 95
all 8170
imp 8171 95
imp 8172 95
all 8173
imp 8174 95
* 1269 575
+ 8176 0
= 8177 8
imp 8178 95
all 8179
imp 8180 95
= 2428 1444
imp 8182 95
all 8183
imp 8184 95
* 8176 133
+ 8186 0
= 8187 118
imp 8188 95
all 8189
imp 8190 95
imp 8185 8191
imp 8181 8192
imp 2421 8193
imp 8175 8194
imp 2372 8195
imp 8148 8196
all 8197
all 8198
all 8199
all 8200
all 8201
= 2317 3344
imp 8203 95
imp 2315 8204
imp 8205 95
imp 8206 95
all 8207
imp 8208 95
imp 2311 8209
imp 8210 95
imp 2307 8211
imp 8212 95
imp 3978 2345
all 8214
all 8215
= 1380 4003
imp 8217 95
all 8218
imp 8219 95
+ 4008 258
= 20 8221
imp 8222 95
all 8223
imp 8224 95
imp 8225 95
imp 8220 8226
imp 8227 95
imp 8228 95
imp 8216 8229
imp 8230 95
imp 8231 95
imp 238 8232
imp 8233 95
imp 8234 95
all 8235
imp 8236 95
imp 8237 95
all 8238
imp 8239 95
* 1272 575
+ 8241 0
= 8242 8
imp 8243 95
all 8244
imp 8245 95
= 2428 3344
imp 8247 95
all 8248
imp 8249 95
* 8241 133
+ 8251 0
= 8252 118
imp 8253 95
all 8254
imp 8255 95
imp 8250 8256
imp 8246 8257
imp 2421 8258
imp 8240 8259
imp 2372 8260
imp 8213 8261
all 8262
all 8263
all 8264
all 8265
all 8266
all 8267
spec 2451 575 4470
spec 8268 258 8269
spec 8202 118 8270
spec 8137 133 8271
spec 8079 20 8272
spec 8018 8 8273
spec 7944 7947 8274
spec 7888 0 8275
mp 7838 8276 4470
mp 7827 8277 4470
mp 7816 8278 4470
mp 2681 8279 4470
mp 2687 8280 4470
* 575 575
+ 8282 0
= 8283 2961
imp 8284 95
all 8285
imp 8286 95
= 7798 8282
imp 8288 95
all 8289
imp 8290 95
* 582 582
= 7872 8292
imp 8293 95
all 8294
imp 8295 95
+ 8292 0
= 8297 8
imp 8298 95
all 8299
imp 8300 95
= 7872 8
imp 8302 95
all 8303
imp 8304 95
imp 8301 8305
imp 8296 8306
* 1600 2653
+ 8308 0
= 8309 20
imp 8310 95
all 8311
imp 8312 95
= 8309 8
imp 8314 95
all 8315
imp 8316 95
imp 114 8317
imp 8313 8318
all 8319
* 1600 7947
spec 131 8321 4470
spec 8320 7008 8322
spec 8307 2734 8323
+ 2640 2791
+ 1639 8325
* 1600 8326
+ 8327 0
= 8328 403
imp 8329 95
all 8330
imp 8331 95
= 0 575
refl 258
law 8334
subst 8333 258 1765 4470 8335
* 1628 1765
+ 2640 8337
+ 1639 8338
* 1600 8339
+ 8340 1918
* 1765 1765
= 8341 8342
+ 8340 0
= 8344 8342
imp 8345 95
spec 8346 1918 4470
= 8341 0
= 0 8342
= 8342 0
* 1763 1765
* 1763 0
= 8351 8352
refl 8351
law 8354
subst 8353 1765 1763 4470 8355
* 0 1765
= 8342 8357
refl 8342
law 8359
subst 8358 1765 1763 4470 8360
subst 8350 8351 2635 8356 8361
subst 8350 2635 2611 4470 8362
subst 8349 8342 2611 8363 8360
+ 2584 0
= 2609 8365
= 1918 0
+ 1918 1
spec 3 1918 4470
+ 1918 0
= 8368 8370
refl 8368
law 8372
subst 8371 1 1 4549 8373
= 1918 2
= 1917 0
= 2592 4541
= 1681 0
+ 1681 1
spec 3 1681 4470
+ 1681 0
= 8379 8381
refl 8379
law 8383
subst 8382 1 1 4549 8384
= 1681 2
= 1680 0
= 2590 4541
refl 2590
law 8389
subst 8388 1631 1631 7272 8390
* 0 1631
= 1680 8392
refl 1680
law 8394
subst 8393 222 1594 4470 8395
subst 8387 2590 2590 8391 8396
subst 8387 2590 1681 4470 8397
refl 1681
law 8399
subst 8386 1680 1681 8398 8400
subst 8378 8379 8379 8385 8401
subst 8378 8379 1681 8380 8402
refl 2592
law 8404
subst 8377 1681 1681 8403 8405
* 0 1681
= 1917 8407
refl 1917
law 8409
subst 8408 222 1594 4470 8410
subst 8376 2592 2592 8406 8411
subst 8376 2592 1918 4470 8412
refl 1918
law 8414
subst 8375 1917 1918 8413 8415
subst 8367 8368 8368 8374 8416
subst 8367 8368 1918 8369 8417
refl 2609
law 8419
subst 8366 1918 1918 8418 8420
+ 0 1918
= 8341 8422
= 8340 0
* 1598 8339
= 8425 4490
= 8339 0
+ 1637 8338
= 8428 7186
= 8338 0
+ 2469 8337
+ 2469 0
= 8431 8432
= 8337 0
* 1626 1765
= 8435 6237
refl 8435
law 8437
subst 8436 1765 1763 4470 8438
= 8337 8357
refl 8337
law 8441
subst 8440 1628 1626 4470 8442
subst 8434 8435 2491 8439 8443
subst 8434 2491 2489 4470 8444
refl 8431
law 8446
subst 8433 8337 2489 8445 8447
+ 0 8337
= 8338 8449
= 2640 0
* 1620 1644
* 1620 0
= 8452 8453
refl 8452
law 8455
subst 8454 1644 1642 4470 8456
= 2640 4495
refl 2640
law 8459
subst 8458 1622 1620 4470 8460
subst 8451 8452 2471 8457 8461
subst 8451 2471 2469 4470 8462
refl 8338
law 8464
subst 8450 2640 2469 8463 8465
subst 8430 8431 2511 8448 8466
subst 8430 2511 2513 4470 8467
refl 8428
law 8469
subst 8429 8338 2513 8468 8470
+ 0 8338
= 8339 8472
refl 8339
law 8474
subst 8473 1639 1637 4470 8475
subst 8427 8428 2526 8471 8476
subst 8427 2526 2528 4470 8477
refl 8425
law 8479
subst 8426 8339 2528 8478 8480
* 0 8339
= 8340 8482
refl 8340
law 8484
subst 8483 1600 1598 4470 8485
subst 8424 8425 2586 8481 8486
subst 8424 2586 2584 4470 8487
refl 8341
law 8489
subst 8423 8340 2584 8488 8490
subst 8348 2609 2609 8421 8491
subst 8348 2609 2611 4470 8492
subst 8348 2611 8342 8364 8493
mp 8343 8347 8494
intro 8495
subst 8332 1765 258 8336 8496
mp 8291 8324 8497
* 852 852
= 6989 8499
imp 8500 95
all 8501
imp 8502 95
imp 8503 95
imp 8287 8504
imp 8505 95
= 1882 2318
imp 8507 95
all 8508
imp 8509 95
s 2318
+ 8511 0
= 8512 1887
imp 8513 95
all 8514
imp 8515 95
imp 8516 95
imp 8510 8517
imp 8518 95
imp 8519 8510
spec 2638 2734 4470
spec 8520 258 8521
mp 8506 8522 4470
mp 8287 8498 8523
mp 7802 8281 8524
intro 8525
mp 2687 4470 4470
intro 8527
intro 8528
mp 2689 4470 8529
intro 8530
dne 8531
mp 2687 8526 8532
intro 8533
mp 2681 4470 4470
intro 8535
intro 8536
mp 2689 4470 8537
intro 8538
dne 8539
mp 2681 8534 8540
intro 8541
mp 2690 8542 4470
mp 7793 4470 8543
intro 8544
gen 8545
mp 2692 7787 8546
intro 8547
dne 8548
intro 8549
intro 8550
intro 8551
intro 8552
intro 8553
intro 8554
intro 8555
gen 8556
gen 8557
gen 8558
gen 8559
gen 8560
gen 8561
intro 8562
mp 1886 4470 4470
intro 8564
intro 8565
mp 1893 4470 8566
intro 8567
dne 8568
intro 8569
gen 8570
gen 8571
mp 2639 8563 8572
intro 8573
= 2635 0
* 222 2619
* 1763 57
+ 8576 8577
= 8578 0
+ 2631 1763
= 8580 0
+ 2632 0
= 2633 8582
refl 1763
law 8584
refl 2633
law 8586
subst 8583 1763 1763 8585 8587
+ 0 1763
= 8580 8589
= 0 2632
spec 3 2631 4470
refl 2632
law 8593
subst 8591 2632 2631 8592 8594
refl 8580
law 8596
subst 8590 2631 2632 8595 8597
subst 8581 2633 2633 8588 8598
subst 8581 2633 2611 4470 8599
+ 2631 8577
+ 2631 0
= 8601 8602
spec 59 1763 4470
refl 8601
law 8605
subst 8603 8577 1763 8604 8606
+ 0 8577
= 8578 8608
= 8576 1586
refl 8576
law 8611
subst 8610 2619 2621 4470 8612
refl 8578
law 8614
subst 8609 8576 2631 8613 8615
subst 8579 8601 8580 8607 8616
subst 8579 8580 2611 8600 8617
+ 1757 0
* 1763 8619
+ 8576 8352
= 8620 8621
* 1763 1768
* 1763 8
* 222 8624
+ 8625 8352
= 8623 8626
all 8627
spec 1774 1763 4470
spec 8628 1670 8629
spec 8622 57 8630
subst 8575 8578 2611 8618 8631
= 2635 8352
refl 2635
law 8634
subst 8633 1763 1763 8585 8635
subst 8575 2635 2611 8632 8636
mp 2636 8574 8637
intro 8638
= 2633 0
* 222 2629
+ 8641 5277
= 8642 0
= 0 2611
refl 2611
law 8645
subst 8644 2611 2611 8646 8646
+ 2610 5277
+ 2610 0
= 8648 8649
refl 8648
law 8651
subst 8650 5277 57 5278 8652
+ 0 5277
= 8642 8654
= 8641 1586
refl 8641
law 8657
subst 8656 2629 1933 4470 8658
refl 8642
law 8660
subst 8655 8641 2610 8659 8661
subst 8643 8648 2611 8653 8662
subst 8643 2611 2611 8647 8663
+ 2632 8619
+ 8641 5
= 8665 8666
+ 2631 8
+ 8668 8619
+ 8641 11
= 8669 8670
all 8671
+ 8668 1576
+ 2621 20
* 222 8674
+ 8675 11
= 8673 8676
all 8677
all 8678
spec 1584 2621 4470
spec 8679 1670 8680
spec 8672 1 8681
spec 8667 57 8682
subst 8640 8642 2611 8664 8683
= 2633 8589
subst 8685 2632 2632 8594 8587
subst 8640 2633 2633 8588 8686
subst 8640 2633 2611 8684 8687
mp 2634 8639 8688
intro 8689
= 2629 0
* 222 2627
+ 1 1
+ 8692 8693
= 8694 0
= 0 1933
refl 1933
law 8697
subst 8696 1933 1933 8698 8698
+ 1932 8693
+ 1932 0
= 8700 8701
add0 1
law 8703
refl 8700
law 8705
subst 8702 8693 1 8704 8706
+ 0 8693
= 8694 8708
= 8692 1586
refl 8692
law 8711
subst 8710 2627 1914 4470 8712
refl 8694
law 8714
subst 8709 8692 1932 8713 8715
subst 8695 8700 1933 8707 8716
subst 8695 1933 1933 8699 8717
+ 1669 0
+ 2621 8719
+ 8692 5
= 8720 8721
+ 2620 8
+ 8723 8719
+ 8692 11
= 8724 8725
all 8726
+ 8723 1576
+ 2489 20
* 222 8729
+ 8730 11
= 8728 8731
all 8732
all 8733
spec 1584 2489 4470
spec 8734 1626 8735
spec 8727 1 8736
spec 8722 1 8737
subst 8691 8694 1933 8718 8738
+ 2621 0
= 2629 8740
refl 2629
law 8742
subst 8741 1670 1670 5482 8743
+ 0 1670
= 2629 8745
refl 2621
law 8747
subst 8746 2621 2621 8748 8743
subst 8691 2629 2629 8744 8749
subst 8691 2629 1933 8739 8750
mp 2630 8690 8751
intro 8752
= 2627 0
* 222 2625
+ 8755 8693
= 8756 0
= 0 1914
refl 1914
law 8759
subst 8758 1914 1914 8760 8760
+ 1913 8693
+ 1913 0
= 8762 8763
refl 8762
law 8765
subst 8764 8693 1 8704 8766
= 8756 8708
= 8755 1586
refl 8755
law 8770
subst 8769 2625 1910 4470 8771
refl 8756
law 8773
subst 8768 8755 1913 8772 8774
subst 8757 8762 1914 8767 8775
subst 8757 1914 1914 8761 8776
+ 1625 0
+ 2489 8778
+ 8755 5
= 8779 8780
+ 2488 8
+ 8782 8778
+ 8755 11
= 8783 8784
all 8785
+ 8782 1576
+ 2485 20
* 222 8788
+ 8789 11
= 8787 8790
all 8791
all 8792
spec 1584 2485 4470
spec 8793 1604 8794
spec 8786 1 8795
spec 8781 1 8796
subst 8754 8756 1914 8777 8797
+ 2489 0
= 2627 8799
refl 2627
law 8801
subst 8800 1626 1626 5467 8802
+ 0 1626
= 2627 8804
refl 2489
law 8806
subst 8805 2489 2489 8807 8802
subst 8754 2627 2627 8803 8808
subst 8754 2627 1914 8798 8809
mp 2628 8753 8810
intro 8811
= 2625 0
* 222 2623
+ 8814 8693
= 8815 0
= 0 1910
refl 1910
law 8818
subst 8817 1910 1910 8819 8819
+ 1909 8693
+ 1909 0
= 8821 8822
refl 8821
law 8824
subst 8823 8693 1 8704 8825
= 8815 8708
= 8814 1586
refl 8814
law 8829
subst 8828 2623 1906 4470 8830
refl 8815
law 8832
subst 8827 8814 1909 8831 8833
subst 8816 8821 1910 8826 8834
subst 8816 1910 1910 8820 8835
+ 1603 0
+ 2485 8837
+ 8814 5
= 8838 8839
+ 2484 8
+ 8841 8837
+ 8814 11
= 8842 8843
all 8844
+ 8841 1576
+ 2481 20
* 222 8847
+ 8848 11
= 8846 8849
all 8850
all 8851
spec 1584 2481 4470
spec 8852 1594 8853
spec 8845 1 8854
spec 8840 1 8855
subst 8813 8815 1910 8836 8856
+ 2485 0
= 2625 8858
refl 2625
law 8860
subst 8859 1604 1604 5452 8861
+ 0 1604
= 2625 8863
refl 2485
law 8865
subst 8864 2485 2485 8866 8861
subst 8813 2625 2625 8862 8867
subst 8813 2625 1910 8857 8868
mp 2626 8812 8869
intro 8870
= 2623 0
* 222 1898
+ 8873 8693
= 8874 0
= 0 1906
refl 1906
law 8877
subst 8876 1906 1906 8878 8878
+ 1905 8693
+ 1905 0
= 8880 8881
refl 8880
law 8883
subst 8882 8693 1 8704 8884
= 8874 8708
= 8873 1586
refl 8873
law 8888
subst 8887 1898 1900 4470 8889
refl 8874
law 8891
subst 8886 8873 1905 8890 8892
subst 8875 8880 1906 8885 8893
subst 8875 1906 1906 8879 8894
+ 1593 0
+ 2481 8896
+ 8873 5
= 8897 8898
+ 2480 8
+ 8900 8896
+ 8873 11
= 8901 8902
all 8903
+ 8900 1576
+ 1763 20
* 222 8906
+ 8907 11
= 8905 8908
all 8909
all 8910
spec 1584 1763 4470
spec 8911 57 8912
spec 8904 1 8913
spec 8899 1 8914
subst 8872 8874 1906 8895 8915
+ 2481 0
= 2623 8917
refl 2623
law 8919
subst 8918 1594 1594 4777 8920
+ 0 1594
= 2623 8922
refl 2481
law 8924
subst 8923 2481 2481 8925 8920
subst 8872 2623 2623 8921 8926
subst 8872 2623 1906 8916 8927
mp 2624 8871 8928
intro 8929
= 2619 0
* 222 2617
* 1763 1
+ 8932 8933
= 8934 0
= 2621 0
+ 2621 1
spec 3 2621 4470
= 8937 8740
refl 8937
law 8940
subst 8939 1 1 4549 8941
= 2621 2
= 0 2621
spec 3 2620 4470
subst 8944 2621 2620 8945 8748
subst 8943 2620 2621 8946 8748
subst 8936 8937 8937 8942 8947
subst 8936 8937 2621 8938 8948
+ 2620 8933
+ 2620 0
= 8950 8951
spec 52 1763 4470
refl 8950
law 8954
subst 8952 8933 1 8953 8955
+ 0 8933
= 8934 8957
= 8932 1586
refl 8932
law 8960
subst 8959 2617 2489 4470 8961
refl 8934
law 8963
subst 8958 8932 2620 8962 8964
subst 8935 8950 2621 8956 8965
subst 8935 2621 2621 8949 8966
* 1763 8719
+ 8932 8352
= 8968 8969
spec 8628 1626 8629
spec 8970 1 8971
subst 8931 8934 2621 8967 8972
= 2619 8352
refl 2619
law 8975
subst 8974 1670 1670 5482 8976
subst 8931 2619 2621 8973 8977
mp 2622 8930 8978
intro 8979
= 2617 0
* 222 2615
+ 8982 8933
= 8983 0
= 2489 0
+ 2489 1
spec 3 2489 4470
= 8986 8799
refl 8986
law 8989
subst 8988 1 1 4549 8990
= 2489 2
= 0 2489
spec 3 2488 4470
subst 8993 2489 2488 8994 8807
subst 8992 2488 2489 8995 8807
subst 8985 8986 8986 8991 8996
subst 8985 8986 2489 8987 8997
+ 2488 8933
+ 2488 0
= 8999 9000
refl 8999
law 9002
subst 9001 8933 1 8953 9003
= 8983 8957
= 8982 1586
refl 8982
law 9007
subst 9006 2615 2485 4470 9008
refl 8983
law 9010
subst 9005 8982 2488 9009 9011
subst 8984 8999 2489 9004 9012
subst 8984 2489 2489 8998 9013
* 1763 8778
+ 8982 8352
= 9015 9016
spec 8628 1604 8629
spec 9017 1 9018
subst 8981 8983 2489 9014 9019
= 2617 8352
refl 2617
law 9022
subst 9021 1626 1626 5467 9023
subst 8981 2617 2489 9020 9024
mp 2618 8980 9025
intro 9026
= 2615 0
* 222 2613
+ 9029 8933
= 9030 0
= 2485 0
+ 2485 1
spec 3 2485 4470
= 9033 8858
refl 9033
law 9036
subst 9035 1 1 4549 9037
= 2485 2
= 0 2485
spec 3 2484 4470
subst 9040 2485 2484 9041 8866
subst 9039 2484 2485 9042 8866
subst 9032 9033 9033 9038 9043
subst 9032 9033 2485 9034 9044
+ 2484 8933
+ 2484 0
= 9046 9047
refl 9046
law 9049
subst 9048 8933 1 8953 9050
= 9030 8957
= 9029 1586
refl 9029
law 9054
subst 9053 2613 2481 4470 9055
refl 9030
law 9057
subst 9052 9029 2484 9056 9058
subst 9031 9046 2485 9051 9059
subst 9031 2485 2485 9045 9060
* 1763 8837
+ 9029 8352
= 9062 9063
spec 8628 1594 8629
spec 9064 1 9065
subst 9028 9030 2485 9061 9066
= 2615 8352
refl 2615
law 9069
subst 9068 1604 1604 5452 9070
subst 9028 2615 2485 9067 9071
mp 2616 9027 9072
intro 9073
= 2613 0
* 222 8577
+ 9076 8933
= 9077 0
= 2481 0
+ 2481 1
spec 3 2481 4470
= 9080 8917
refl 9080
law 9083
subst 9082 1 1 4549 9084
= 2481 2
= 0 2481
spec 3 2480 4470
subst 9087 2481 2480 9088 8925
subst 9086 2480 2481 9089 8925
subst 9079 9080 9080 9085 9090
subst 9079 9080 2481 9081 9091
+ 2480 8933
+ 2480 0
= 9093 9094
refl 9093
law 9096
subst 9095 8933 1 8953 9097
= 9077 8957
= 9076 1586
refl 9076
law 9101
subst 9100 8577 1763 8604 9102
refl 9077
law 9104
subst 9099 9076 2480 9103 9105
subst 9078 9093 2481 9098 9106
subst 9078 2481 2481 9092 9107
* 1763 8896
+ 9076 8352
= 9109 9110
spec 8628 57 8629
spec 9111 1 9112
subst 9075 9077 2481 9108 9113
= 2613 8352
refl 2613
law 9116
subst 9115 1594 1594 4777 9117
subst 9075 2613 2481 9114 9118
mp 2614 9074 9119
intro 9120
= 2609 0
* 222 2607
+ 57 1
+ 9123 9124
= 9125 0
+ 2610 9124
= 9127 8649
add0 57
law 9129
refl 9127
law 9131
subst 9128 9124 57 9130 9132
+ 0 9124
= 9125 9134
= 9123 1586
refl 9123
law 9137
subst 9136 2607 1933 4470 9138
refl 9125
law 9140
subst 9135 9123 2610 9139 9141
subst 9126 9127 2611 9133 9142
subst 9126 2611 2611 8647 9143
+ 1917 0
+ 2584 9145
+ 9123 295
= 9146 9147
+ 2583 8
+ 9149 9145
+ 9123 11
= 9150 9151
all 9152
+ 9149 1576
+ 2578 20
* 222 9155
+ 9156 11
= 9154 9157
all 9158
all 9159
spec 1584 2578 4470
spec 9160 1681 9161
spec 9153 57 9162
spec 9148 1 9163
subst 9122 9125 2611 9144 9164
subst 8366 1918 1918 8415 8420
= 2609 8422
refl 2584
law 9168
subst 9167 2584 2584 9169 8420
subst 9122 2609 2609 9166 9170
subst 9122 2609 2611 9165 9171
mp 2612 9121 9172
intro 9173
= 2607 0
* 222 2605
+ 9176 8693
= 9177 0
= 9177 8708
= 9176 1586
refl 9176
law 9181
subst 9180 2605 1914 4470 9182
refl 9177
law 9184
subst 9179 9176 1932 9183 9185
subst 9178 8700 1933 8707 9186
subst 9178 1933 1933 8699 9187
+ 1680 0
+ 2578 9189
+ 9176 5
= 9190 9191
+ 2577 8
+ 9193 9189
+ 9176 11
= 9194 9195
all 9196
+ 9193 1576
+ 2574 20
* 222 9199
+ 9200 11
= 9198 9201
all 9202
all 9203
spec 1584 2574 4470
spec 9204 1631 9205
spec 9197 1 9206
spec 9192 1 9207
subst 9175 9177 1933 9188 9208
+ 2578 0
= 2607 9210
refl 2607
law 9212
subst 9211 1681 1681 8400 9213
+ 0 1681
= 2607 9215
refl 2578
law 9217
subst 9216 2578 2578 9218 9213
subst 9175 2607 2607 9214 9219
subst 9175 2607 1933 9209 9220
mp 2608 9174 9221
intro 9222
= 2605 0
* 222 2597
+ 9225 1592
= 9226 0
* 222 2599
+ 9228 222
= 9229 0
* 222 2603
+ 9231 1
= 9232 0
= 1914 8763
subst 9234 1 1 4549 8760
= 9232 2
= 9231 1586
refl 9231
law 9238
subst 9237 2603 1910 4470 9239
refl 9232
law 9241
subst 9236 9231 1913 9240 9242
subst 9233 1914 1914 9235 9243
subst 9233 1914 1914 8761 9244
spec 1590 2599 4470
subst 9230 9232 1914 9245 9246
+ 9228 1592
+ 9228 0
= 9248 9249
= 0 1592
= 1592 0
s 9124
= 9253 199
refl 9253
law 9255
subst 9254 9124 57 9130 9256
addS 57 1
law 9258
subst 9252 9253 222 9257 9259
refl 1592
law 9261
subst 9251 1592 222 9260 9262
subst 5600 222 1592 9263 5114
refl 9248
law 9265
subst 9250 1592 222 9264 9266
+ 0 1592
= 9226 9268
= 9225 1586
refl 9225
law 9271
subst 9270 2597 2599 4470 9272
refl 9226
law 9274
subst 9269 9225 9228 9273 9275
subst 9227 9248 9229 9267 9276
subst 9227 9229 1914 9247 9277
+ 2574 8778
+ 9225 295
= 9279 9280
+ 2562 8
+ 9282 8778
+ 9225 11
= 9283 9284
all 9285
+ 9282 1576
+ 2559 20
* 222 9288
+ 9289 11
= 9287 9290
all 9291
all 9292
spec 1584 2559 4470
spec 9293 1604 9294
spec 9286 57 9295
spec 9281 57 9296
subst 9224 9226 1914 9278 9297
+ 2574 0
= 2605 9299
refl 2605
law 9301
subst 9300 1631 1631 7269 9302
+ 0 1631
= 2605 9304
refl 2574
law 9306
subst 9305 2574 2574 9307 9302
subst 9224 2605 2605 9303 9308
subst 9224 2605 1914 9298 9309
mp 2606 9223 9310
intro 9311
= 2603 0
* 222 1
+ 9314 57
+ 2599 9315
= 9316 0
+ 2595 1
* 222 9318
+ 9319 1592
= 9320 0
+ 2598 222
= 9322 0
* 222 2601
+ 9324 1
= 9325 0
= 1910 8822
subst 9327 1 1 4549 8819
= 9325 2
= 9324 1586
refl 9324
law 9331
subst 9330 2601 1906 4470 9332
refl 9325
law 9334
subst 9329 9324 1909 9333 9335
subst 9326 1910 1910 9328 9336
subst 9326 1910 1910 8820 9337
spec 1590 2595 4470
subst 9323 9325 1910 9338 9339
+ 2598 1592
+ 2598 0
= 9341 9342
refl 9341
law 9344
subst 9343 1592 222 9264 9345
= 9320 9268
= 9319 1586
spec 3 2595 4470
refl 9319
law 9350
subst 9348 9318 2595 9349 9351
refl 9320
law 9353
subst 9347 9319 2598 9352 9354
subst 9321 9341 9322 9346 9355
subst 9321 9322 1910 9340 9356
+ 9314 0
+ 2599 9358
+ 9319 295
= 9359 9360
+ 2598 8
+ 9362 9358
+ 9319 11
= 9363 9364
all 9365
+ 9362 1576
+ 2595 20
* 222 9368
+ 9369 11
= 9367 9370
all 9371
all 9372
spec 1584 2595 4470
spec 9373 1 9374
spec 9366 57 9375
spec 9361 57 9376
subst 9317 9320 1910 9357 9377
+ 2599 0
= 2603 9379
= 0 9315
= 9315 0
= 9315 1570
= 9314 0
* 1592 1
mul0 1592
law 9386
= 9314 51
refl 9314
law 9389
subst 9388 222 1592 9263 9390
subst 9384 9385 1 9387 9391
refl 9315
law 9393
subst 9383 9314 1 9392 9394
subst 9382 5277 57 5278 9395
subst 9381 9315 57 9396 9394
refl 2603
law 9398
subst 9380 57 9315 9397 9399
= 2603 1570
refl 2599
law 9402
subst 9401 2599 2599 9403 9399
subst 9313 2603 9316 9400 9404
subst 9313 9316 1910 9378 9405
mp 2604 9312 9406
intro 9407
= 2601 0
+ 2595 9315
= 9410 0
+ 1763 1
* 222 9412
+ 9413 1592
= 9414 0
+ 2480 222
= 9416 0
+ 8873 1
= 9418 0
= 1906 8881
subst 9420 1 1 4549 8878
= 9418 2
refl 9418
law 9423
subst 9422 8873 1905 8890 9424
subst 9419 1906 1906 9421 9425
subst 9419 1906 1906 8879 9426
spec 1590 1763 4470
subst 9417 9418 1906 9427 9428
+ 2480 1592
= 9430 9094
refl 9430
law 9432
subst 9431 1592 222 9264 9433
= 9414 9268
= 9413 1586
spec 3 1763 4470
refl 9413
law 9438
subst 9436 9412 1763 9437 9439
refl 9414
law 9441
subst 9435 9413 2480 9440 9442
subst 9415 9430 9416 9434 9443
subst 9415 9416 1906 9429 9444
+ 2595 9358
+ 9413 295
= 9446 9447
+ 8900 9358
+ 9413 11
= 9449 9450
all 9451
spec 8911 1 8912
spec 9452 57 9453
spec 9448 57 9454
subst 9411 9414 1906 9445 9455
+ 2595 0
= 2601 9457
refl 2601
law 9459
subst 9458 57 9315 9397 9460
= 2601 1570
refl 2595
law 9463
subst 9462 2595 2595 9464 9460
subst 9409 2601 9410 9461 9465
subst 9409 9410 1906 9456 9466
mp 2602 9408 9467
intro 9468
= 2597 0
* 222 2594
+ 9471 9124
= 9472 0
= 0 2599
subst 9474 2599 2599 9403 9403
+ 2598 9124
= 9476 9342
refl 9476
law 9478
subst 9477 9124 57 9130 9479
= 9472 9134
= 9471 1586
refl 9471
law 9483
subst 9482 2594 2595 4470 9484
refl 9472
law 9486
subst 9481 9471 2598 9485 9487
subst 9473 9476 2599 9480 9488
subst 9473 2599 2599 9475 9489
+ 2559 8837
+ 9471 295
= 9491 9492
+ 2547 8
+ 9494 8837
+ 9471 11
= 9495 9496
all 9497
+ 9494 1576
+ 2544 20
* 222 9500
+ 9501 11
= 9499 9502
all 9503
all 9504
spec 1584 2544 4470
spec 9505 1594 9506
spec 9498 57 9507
spec 9493 1 9508
subst 9470 9472 2599 9490 9509
+ 2559 0
= 2597 9511
refl 2597
law 9513
subst 9512 1604 1604 5452 9514
= 2597 8863
refl 2559
law 9517
subst 9516 2559 2559 9518 9514
subst 9470 2597 2597 9515 9519
subst 9470 2597 2599 9510 9520
mp 2600 9469 9521
intro 9522
= 2594 0
* 222 1762
+ 9525 9124
= 9526 0
= 0 2595
subst 9528 2595 2595 9464 9464
+ 2480 9124
= 9530 9094
refl 9530
law 9532
subst 9531 9124 57 9130 9533
= 9526 9134
= 9525 1586
refl 9525
law 9537
subst 9536 1762 1763 4470 9538
refl 9526
law 9540
subst 9535 9525 2480 9539 9541
subst 9527 9530 2595 9534 9542
subst 9527 2595 2595 9529 9543
+ 2544 8896
+ 9525 295
= 9545 9546
+ 1852 8
+ 9548 8896
+ 9525 11
= 9549 9550
all 9551
+ 9548 1576
+ 1758 20
* 222 9554
+ 9555 11
= 9553 9556
all 9557
all 9558
spec 1584 1758 4470
spec 9559 57 9560
spec 9552 57 9561
spec 9547 1 9562
subst 9524 9526 2595 9544 9563
+ 2544 0
= 2594 9565
refl 2594
law 9567
subst 9566 1594 1594 4777 9568
= 2594 8922
refl 2544
law 9571
subst 9570 2544 2544 9572 9568
subst 9524 2594 2594 9569 9573
subst 9524 2594 2595 9564 9574
mp 2596 9523 9575
intro 9576
= 2592 0
* 222 2590
* 1594 1
+ 9579 9580
= 9581 0
= 0 1918
spec 3 1917 4470
subst 9583 1918 1917 9584 8415
subst 8375 1917 1918 9585 8415
subst 8367 8368 8368 8374 9586
subst 8367 8368 1918 8369 9587
+ 1917 9580
= 9589 9145
spec 52 1594 4470
refl 9589
law 9592
subst 9590 9580 1 9591 9593
+ 0 9580
= 9581 9595
= 9579 1586
refl 9579
law 9598
subst 9597 2590 1681 4470 9599
refl 9581
law 9601
subst 9596 9579 1917 9600 9602
subst 9582 9589 1918 9594 9603
subst 9582 1918 1918 9588 9604
* 1594 9189
+ 9579 4541
= 9606 9607
* 1594 1768
* 1594 8
* 222 9610
+ 9611 4541
= 9609 9612
all 9613
spec 1774 1594 4470
spec 9614 1631 9615
spec 9608 1 9616
subst 9578 9581 1918 9605 9617
subst 8377 1681 1681 8400 8405
subst 9578 2592 1918 9618 9619
mp 2593 9577 9620
intro 9621
= 2590 0
* 222 1845
+ 9624 4591
= 9625 0
+ 1669 1594
= 9627 0
= 2588 5424
refl 2588
law 9630
subst 9629 1594 1594 4777 9631
= 9627 8922
spec 3 1669 4470
subst 6235 1670 1669 9634 5482
refl 9627
law 9636
subst 9633 1669 1670 9635 9637
subst 9628 2588 2588 9632 9638
subst 9628 2588 1681 4470 9639
+ 1669 4591
= 9641 8719
refl 9641
law 9643
subst 9642 4591 1594 4592 9644
+ 0 4591
= 9625 9646
= 9624 1586
refl 9624
law 9649
subst 9648 1845 1626 4470 9650
refl 9625
law 9652
subst 9647 9624 1669 9651 9653
subst 9626 9641 9627 9645 9654
subst 9626 9627 1681 9640 9655
* 1594 8778
+ 9624 4541
= 9657 9658
spec 9614 1604 9615
spec 9659 57 9660
subst 9623 9625 1681 9656 9661
subst 8388 1631 1631 7269 8390
subst 9623 2590 1681 9662 9663
mp 2591 9622 9664
intro 9665
= 2588 0
* 222 1630
+ 9668 8693
= 9669 0
= 0 1681
subst 9671 1681 1681 8400 8400
+ 1680 8693
= 9673 9189
refl 9673
law 9675
subst 9674 8693 1 8704 9676
= 9669 8708
= 9668 1586
refl 9668
law 9680
subst 9679 1630 1631 4470 9681
refl 9669
law 9683
subst 9678 9668 1680 9682 9684
subst 9670 9673 1681 9677 9685
subst 9670 1681 1681 9672 9686
+ 1670 8896
+ 9668 5
= 9688 9689
+ 1669 8
+ 9691 8896
+ 9668 11
= 9692 9693
all 9694
+ 9691 1576
+ 1626 20
* 222 9697
+ 9698 11
= 9696 9699
all 9700
all 9701
spec 1584 1626 4470
spec 9702 57 9703
spec 9695 1 9704
spec 9690 1 9705
subst 9667 9669 1681 9687 9706
= 2588 8922
subst 9708 1670 1670 5482 9631
subst 9667 2588 2588 9632 9709
subst 9667 2588 1681 9707 9710
mp 2589 9666 9711
intro 9712
= 2586 0
* 222 2571
* 1598 57
+ 9715 9716
= 9717 0
+ 2580 1598
= 9719 0
+ 2581 0
= 2582 9721
refl 2582
law 9723
subst 9722 1598 1598 4604 9724
= 9719 6672
= 0 2581
spec 3 2580 4470
refl 2581
law 9729
subst 9727 2581 2580 9728 9730
refl 9719
law 9732
subst 9726 2580 2581 9731 9733
subst 9720 2582 2582 9725 9734
subst 9720 2582 2584 4470 9735
+ 2580 9716
+ 2580 0
= 9737 9738
spec 59 1598 4470
refl 9737
law 9741
subst 9739 9716 1598 9740 9742
+ 0 9716
= 9717 9744
= 9715 1586
refl 9715
law 9747
subst 9746 2571 2569 4470 9748
refl 9717
law 9750
subst 9745 9715 2580 9749 9751
subst 9718 9737 9719 9743 9752
subst 9718 9719 2584 9736 9753
+ 2527 0
* 1598 9755
+ 9715 4490
= 9756 9757
* 1598 1768
* 1598 8
* 222 9760
+ 9761 4490
= 9759 9762
all 9763
spec 1774 1598 4470
spec 9764 2524 9765
spec 9758 57 9766
subst 9714 9717 2584 9754 9767
= 2586 4490
refl 2528
law 9770
refl 2586
law 9772
subst 9769 2528 2528 9771 9773
subst 9714 2586 2584 9768 9774
mp 2587 9713 9775
intro 9776
= 2582 0
* 222 2576
+ 9779 5277
= 9780 0
= 0 2584
subst 9782 2584 2584 9169 9169
+ 2583 5277
+ 2583 0
= 9784 9785
refl 9784
law 9787
subst 9786 5277 57 5278 9788
= 9780 8654
= 9779 1586
refl 9779
law 9792
subst 9791 2576 2578 4470 9793
refl 9780
law 9795
subst 9790 9779 2583 9794 9796
subst 9781 9784 2584 9789 9797
subst 9781 2584 2584 9783 9798
+ 2581 8896
+ 9779 5
= 9800 9801
+ 2580 8
+ 9803 8896
+ 9779 11
= 9804 9805
all 9806
+ 9803 1576
+ 2569 20
* 222 9809
+ 9810 11
= 9808 9811
all 9812
all 9813
spec 1584 2569 4470
spec 9814 57 9815
spec 9807 1 9816
spec 9802 57 9817
subst 9778 9780 2584 9799 9818
= 2582 6672
subst 9820 2581 2581 9730 9724
subst 9778 2582 2582 9725 9821
subst 9778 2582 2584 9819 9822
mp 2585 9777 9823
intro 9824
= 2576 0
+ 2569 9315
= 9827 0
+ 2563 1
* 222 9829
+ 9830 1592
= 9831 0
+ 2568 222
= 9833 0
* 222 2573
+ 9835 1
= 9836 0
= 0 2578
subst 9838 2578 2578 9218 9218
+ 2577 0
= 2578 9840
subst 9841 1 1 4549 9218
= 9836 2
= 9835 1586
refl 9835
law 9845
subst 9844 2573 2574 4470 9846
refl 9836
law 9848
subst 9843 9835 2577 9847 9849
subst 9837 2578 2578 9842 9850
subst 9837 2578 2578 9839 9851
spec 1590 2563 4470
subst 9834 9836 2578 9852 9853
+ 2568 1592
+ 2568 0
= 9855 9856
refl 9855
law 9858
subst 9857 1592 222 9264 9859
= 9831 9268
= 9830 1586
spec 3 2563 4470
refl 9830
law 9864
subst 9862 9829 2563 9863 9865
refl 9831
law 9867
subst 9861 9830 2568 9866 9868
subst 9832 9855 9833 9860 9869
subst 9832 9833 2578 9854 9870
+ 2569 9358
+ 9830 295
= 9872 9873
+ 2568 8
+ 9875 9358
+ 9830 11
= 9876 9877
all 9878
+ 9875 1576
+ 2563 20
* 222 9881
+ 9882 11
= 9880 9883
all 9884
all 9885
spec 1584 2563 4470
spec 9886 1 9887
spec 9879 57 9888
spec 9874 57 9889
subst 9828 9831 2578 9871 9890
+ 2569 0
= 2576 9892
refl 2576
law 9894
subst 9893 57 9315 9397 9895
= 2576 1570
refl 2569
law 9898
subst 9897 2569 2569 9899 9895
subst 9826 2576 9827 9896 9900
subst 9826 9827 2578 9891 9901
mp 2579 9825 9902
intro 9903
= 2573 0
+ 2563 9315
= 9906 0
+ 2559 1
* 222 9908
+ 9909 5277
= 9910 0
= 0 2574
subst 9912 2574 2574 9307 9307
+ 2562 5277
+ 2562 0
= 9914 9915
refl 9914
law 9917
subst 9916 5277 57 5278 9918
= 9910 8654
= 9909 1586
spec 3 2559 4470
refl 9909
law 9923
subst 9921 9908 2559 9922 9924
refl 9910
law 9926
subst 9920 9909 2562 9925 9927
subst 9911 9914 2574 9919 9928
subst 9911 2574 2574 9913 9929
+ 2563 9358
+ 9909 5
= 9931 9932
+ 9282 9358
+ 9909 11
= 9934 9935
all 9936
spec 9293 1 9294
spec 9937 1 9938
spec 9933 57 9939
subst 9907 9910 2574 9930 9940
+ 2563 0
= 2573 9942
refl 2573
law 9944
subst 9943 57 9315 9397 9945
= 2573 1570
refl 2563
law 9948
subst 9947 2563 2563 9949 9945
subst 9905 2573 9906 9946 9950
subst 9905 9906 2574 9941 9951
mp 2575 9904 9952
intro 9953
= 2571 0
* 222 2556
+ 9956 9716
= 9957 0
+ 2565 1598
= 9959 0
+ 2566 0
= 2567 9961
refl 2567
law 9963
subst 9962 1598 1598 4604 9964
= 9959 6672
= 0 2566
spec 3 2565 4470
refl 2566
law 9969
subst 9967 2566 2565 9968 9970
refl 9959
law 9972
subst 9966 2565 2566 9971 9973
subst 9960 2567 2567 9965 9974
subst 9960 2567 2569 4470 9975
+ 2565 9716
+ 2565 0
= 9977 9978
refl 9977
law 9980
subst 9979 9716 1598 9740 9981
= 9957 9744
= 9956 1586
refl 9956
law 9985
subst 9984 2556 2554 4470 9986
refl 9957
law 9988
subst 9983 9956 2565 9987 9989
subst 9958 9977 9959 9982 9990
subst 9958 9959 2569 9976 9991
+ 2523 0
* 1598 9993
+ 9956 4490
= 9994 9995
spec 9764 2520 9765
spec 9996 57 9997
subst 9955 9957 2569 9992 9998
= 2571 4490
refl 2524
law 10001
refl 2571
law 10003
subst 10000 2524 2524 10002 10004
subst 9955 2571 2569 9999 10005
mp 2572 9954 10006
intro 10007
= 2567 0
* 222 2561
+ 10010 5277
= 10011 0
= 0 2569
subst 10013 2569 2569 9899 9899
+ 2568 5277
= 10015 9856
refl 10015
law 10017
subst 10016 5277 57 5278 10018
= 10011 8654
= 10010 1586
refl 10010
law 10022
subst 10021 2561 2563 4470 10023
refl 10011
law 10025
subst 10020 10010 2568 10024 10026
subst 10012 10015 2569 10019 10027
subst 10012 2569 2569 10014 10028
+ 2566 8896
+ 10010 5
= 10030 10031
+ 2565 8
+ 10033 8896
+ 10010 11
= 10034 10035
all 10036
+ 10033 1576
+ 2554 20
* 222 10039
+ 10040 11
= 10038 10041
all 10042
all 10043
spec 1584 2554 4470
spec 10044 57 10045
spec 10037 1 10046
spec 10032 57 10047
subst 10009 10011 2569 10029 10048
= 2567 6672
subst 10050 2566 2566 9970 9964
subst 10009 2567 2567 9965 10051
subst 10009 2567 2569 10049 10052
mp 2570 10008 10053
intro 10054
= 2561 0
+ 2554 9315
= 10057 0
+ 2548 1
* 222 10059
+ 10060 1592
= 10061 0
+ 2553 222
= 10063 0
* 222 2558
+ 10065 1
= 10066 0
= 0 2563
subst 10068 2563 2563 9949 9949
= 2563 9915
subst 10070 1 1 4549 9949
= 10066 2
= 10065 1586
refl 10065
law 10074
subst 10073 2558 2559 4470 10075
refl 10066
law 10077
subst 10072 10065 2562 10076 10078
subst 10067 2563 2563 10071 10079
subst 10067 2563 2563 10069 10080
spec 1590 2548 4470
subst 10064 10066 2563 10081 10082
+ 2553 1592
+ 2553 0
= 10084 10085
refl 10084
law 10087
subst 10086 1592 222 9264 10088
= 10061 9268
= 10060 1586
spec 3 2548 4470
refl 10060
law 10093
subst 10091 10059 2548 10092 10094
refl 10061
law 10096
subst 10090 10060 2553 10095 10097
subst 10062 10084 10063 10089 10098
subst 10062 10063 2563 10083 10099
+ 2554 9358
+ 10060 295
= 10101 10102
+ 2553 8
+ 10104 9358
+ 10060 11
= 10105 10106
all 10107
+ 10104 1576
+ 2548 20
* 222 10110
+ 10111 11
= 10109 10112
all 10113
all 10114
spec 1584 2548 4470
spec 10115 1 10116
spec 10108 57 10117
spec 10103 57 10118
subst 10058 10061 2563 10100 10119
+ 2554 0
= 2561 10121
refl 2561
law 10123
subst 10122 57 9315 9397 10124
= 2561 1570
refl 2554
law 10127
subst 10126 2554 2554 10128 10124
subst 10056 2561 10057 10125 10129
subst 10056 10057 2563 10120 10130
mp 2564 10055 10131
intro 10132
= 2558 0
+ 2548 9315
= 10135 0
+ 2544 1
* 222 10137
+ 10138 5277
= 10139 0
= 0 2559
subst 10141 2559 2559 9518 9518
+ 2547 5277
+ 2547 0
= 10143 10144
refl 10143
law 10146
subst 10145 5277 57 5278 10147
= 10139 8654
= 10138 1586
spec 3 2544 4470
refl 10138
law 10152
subst 10150 10137 2544 10151 10153
refl 10139
law 10155
subst 10149 10138 2547 10154 10156
subst 10140 10143 2559 10148 10157
subst 10140 2559 2559 10142 10158
+ 2548 9358
+ 10138 5
= 10160 10161
+ 9494 9358
+ 10138 11
= 10163 10164
all 10165
spec 9505 1 9506
spec 10166 1 10167
spec 10162 57 10168
subst 10136 10139 2559 10159 10169
+ 2548 0
= 2558 10171
refl 2558
law 10173
subst 10172 57 9315 9397 10174
= 2558 1570
refl 2548
law 10177
subst 10176 2548 2548 10178 10174
subst 10134 2558 10135 10175 10179
subst 10134 10135 2559 10170 10180
mp 2560 10133 10181
intro 10182
= 2556 0
* 222 2541
+ 10185 9716
= 10186 0
+ 2550 1598
= 10188 0
+ 2551 0
= 2552 10190
refl 2552
law 10192
subst 10191 1598 1598 4604 10193
= 10188 6672
= 0 2551
spec 3 2550 4470
refl 2551
law 10198
subst 10196 2551 2550 10197 10199
refl 10188
law 10201
subst 10195 2550 2551 10200 10202
subst 10189 2552 2552 10194 10203
subst 10189 2552 2554 4470 10204
+ 2550 9716
+ 2550 0
= 10206 10207
refl 10206
law 10209
subst 10208 9716 1598 9740 10210
= 10186 9744
= 10185 1586
refl 10185
law 10214
subst 10213 2541 2539 4470 10215
refl 10186
law 10217
subst 10212 10185 2550 10216 10218
subst 10187 10206 10188 10211 10219
subst 10187 10188 2554 10205 10220
+ 2519 0
* 1598 10222
+ 10185 4490
= 10223 10224
spec 9764 2516 9765
spec 10225 57 10226
subst 10184 10186 2554 10221 10227
= 2556 4490
refl 2520
law 10230
refl 2556
law 10232
subst 10229 2520 2520 10231 10233
subst 10184 2556 2554 10228 10234
mp 2557 10183 10235
intro 10236
= 2552 0
* 222 2546
+ 10239 5277
= 10240 0
= 0 2554
subst 10242 2554 2554 10128 10128
+ 2553 5277
= 10244 10085
refl 10244
law 10246
subst 10245 5277 57 5278 10247
= 10240 8654
= 10239 1586
refl 10239
law 10251
subst 10250 2546 2548 4470 10252
refl 10240
law 10254
subst 10249 10239 2553 10253 10255
subst 10241 10244 2554 10248 10256
subst 10241 2554 2554 10243 10257
+ 2551 8896
+ 10239 5
= 10259 10260
+ 2550 8
+ 10262 8896
+ 10239 11
= 10263 10264
all 10265
+ 10262 1576
+ 2539 20
* 222 10268
+ 10269 11
= 10267 10270
all 10271
all 10272
spec 1584 2539 4470
spec 10273 57 10274
spec 10266 1 10275
spec 10261 57 10276
subst 10238 10240 2554 10258 10277
= 2552 6672
subst 10279 2551 2551 10199 10193
subst 10238 2552 2552 10194 10280
subst 10238 2552 2554 10278 10281
mp 2555 10237 10282
intro 10283
= 2546 0
+ 2539 9315
= 10286 0
* 222 5400
+ 10288 1592
= 10289 0
+ 1856 222
= 10291 0
* 222 2543
+ 10293 1
= 10294 0
= 0 2548
subst 10296 2548 2548 10178 10178
= 2548 10144
subst 10298 1 1 4549 10178
= 10294 2
= 10293 1586
refl 10293
law 10302
subst 10301 2543 2544 4470 10303
refl 10294
law 10305
subst 10300 10293 2547 10304 10306
subst 10295 2548 2548 10299 10307
subst 10295 2548 2548 10297 10308
spec 1590 1853 4470
subst 10292 10294 2548 10309 10310
+ 1856 1592
+ 1856 0
= 10312 10313
refl 10312
law 10315
subst 10314 1592 222 9264 10316
= 10289 9268
= 10288 1586
refl 10288
law 10320
subst 10319 5400 1853 5401 10321
refl 10289
law 10323
subst 10318 10288 1856 10322 10324
subst 10290 10312 10291 10317 10325
subst 10290 10291 2548 10311 10326
+ 2539 9358
+ 10288 295
= 10328 10329
+ 1856 8
+ 10331 9358
+ 10288 11
= 10332 10333
all 10334
+ 10331 1576
+ 1853 20
* 222 10337
+ 10338 11
= 10336 10339
all 10340
all 10341
spec 1584 1853 4470
spec 10342 1 10343
spec 10335 57 10344
spec 10330 57 10345
subst 10287 10289 2548 10327 10346
+ 2539 0
= 2546 10348
refl 2546
law 10350
subst 10349 57 9315 9397 10351
= 2546 1570
refl 2539
law 10354
subst 10353 2539 2539 10355 10351
subst 10285 2546 10286 10352 10356
subst 10285 10286 2548 10347 10357
mp 2549 10284 10358
intro 10359
= 2543 0
+ 1853 9315
= 10362 0
* 222 5411
+ 10364 5277
= 10365 0
= 0 2544
subst 10367 2544 2544 9572 9572
+ 1852 5277
+ 1852 0
= 10369 10370
refl 10369
law 10372
subst 10371 5277 57 5278 10373
= 10365 8654
= 10364 1586
refl 10364
law 10377
subst 10376 5411 1758 5412 10378
refl 10365
law 10380
subst 10375 10364 1852 10379 10381
subst 10366 10369 2544 10374 10382
subst 10366 2544 2544 10368 10383
+ 1853 9358
+ 10364 5
= 10385 10386
+ 9548 9358
+ 10364 11
= 10388 10389
all 10390
spec 9559 1 9560
spec 10391 1 10392
spec 10387 57 10393
subst 10363 10365 2544 10384 10394
= 2543 5402
refl 2543
law 10397
subst 10396 57 9315 9397 10398
= 2543 1570
subst 10400 1853 1853 5512 10398
subst 10361 2543 10362 10399 10401
subst 10361 10362 2544 10395 10402
mp 2545 10360 10403
intro 10404
= 2541 0
* 222 2534
+ 10407 9716
= 10408 0
+ 2536 1598
= 10410 0
+ 2537 0
= 2538 10412
refl 2538
law 10414
subst 10413 1598 1598 4604 10415
= 10410 6672
= 0 2537
spec 3 2536 4470
refl 2537
law 10420
subst 10418 2537 2536 10419 10421
refl 10410
law 10423
subst 10417 2536 2537 10422 10424
subst 10411 2538 2538 10416 10425
subst 10411 2538 2539 4470 10426
+ 2536 9716
+ 2536 0
= 10428 10429
refl 10428
law 10431
subst 10430 9716 1598 9740 10432
= 10408 9744
= 10407 1586
refl 10407
law 10436
subst 10435 2534 1870 4470 10437
refl 10408
law 10439
subst 10434 10407 2536 10438 10440
subst 10409 10428 10410 10433 10441
subst 10409 10410 2539 10427 10442
+ 2500 0
* 1598 10444
+ 10407 4490
= 10445 10446
spec 9764 1697 9765
spec 10447 57 10448
subst 10406 10408 2539 10443 10449
= 2541 4490
refl 2516
law 10452
refl 2541
law 10454
subst 10451 2516 2516 10453 10455
subst 10406 2541 2539 10450 10456
mp 2542 10405 10457
intro 10458
= 2538 0
* 222 1872
+ 10461 5277
= 10462 0
= 0 2539
subst 10464 2539 2539 10355 10355
+ 1856 5277
= 10466 10313
refl 10466
law 10468
subst 10467 5277 57 5278 10469
= 10462 8654
= 10461 1586
refl 10461
law 10473
subst 10472 1872 1853 4470 10474
refl 10462
law 10476
subst 10471 10461 1856 10475 10477
subst 10463 10466 2539 10470 10478
subst 10463 2539 2539 10465 10479
+ 2537 8896
+ 10461 5
= 10481 10482
+ 2536 8
+ 10484 8896
+ 10461 11
= 10485 10486
all 10487
+ 10484 1576
+ 1870 20
* 222 10490
+ 10491 11
= 10489 10492
all 10493
all 10494
spec 1584 1870 4470
spec 10495 57 10496
spec 10488 1 10497
spec 10483 57 10498
subst 10460 10462 2539 10480 10499
= 2538 6672
subst 10501 2537 2537 10421 10415
subst 10460 2538 2538 10416 10502
subst 10460 2538 2539 10500 10503
mp 2540 10459 10504
intro 10505
= 2534 0
* 222 2530
+ 10508 9716
= 10509 0
+ 1798 1598
= 10511 0
+ 1799 0
= 2532 10513
refl 2532
law 10515
subst 10514 1598 1598 4604 10516
= 10511 6672
= 0 1799
spec 3 1798 4470
refl 1799
law 10521
subst 10519 1799 1798 10520 10522
refl 10511
law 10524
subst 10518 1798 1799 10523 10525
subst 10512 2532 2532 10517 10526
subst 10512 2532 1870 4470 10527
+ 1798 9716
+ 1798 0
= 10529 10530
refl 10529
law 10532
subst 10531 9716 1598 9740 10533
= 10509 9744
= 10508 1586
refl 10508
law 10537
subst 10536 2530 1747 4470 10538
refl 10509
law 10540
subst 10535 10508 1798 10539 10541
subst 10510 10529 10511 10534 10542
subst 10510 10511 1870 10528 10543
+ 1691 0
* 1598 10545
+ 10508 4490
= 10546 10547
spec 9764 1637 9765
spec 10548 57 10549
subst 10507 10509 1870 10544 10550
= 2534 4490
refl 1697
law 10553
refl 2534
law 10555
subst 10552 1697 1697 10554 10556
subst 10507 2534 1870 10551 10557
mp 2535 10506 10558
intro 10559
= 2532 0
* 222 1751
+ 10562 5277
= 10563 0
= 0 1870
refl 1870
law 10566
subst 10565 1870 1870 10567 10567
+ 1801 5277
+ 1801 0
= 10569 10570
refl 10569
law 10572
subst 10571 5277 57 5278 10573
= 10563 8654
= 10562 1586
refl 10562
law 10577
subst 10576 1751 1752 4470 10578
refl 10563
law 10580
subst 10575 10562 1801 10579 10581
subst 10564 10569 1870 10574 10582
subst 10564 1870 1870 10568 10583
+ 1799 8896
+ 10562 5
= 10585 10586
+ 1798 8
+ 10588 8896
+ 10562 11
= 10589 10590
all 10591
+ 10588 1576
+ 1747 20
* 222 10594
+ 10595 11
= 10593 10596
all 10597
all 10598
spec 1584 1747 4470
spec 10599 57 10600
spec 10592 1 10601
spec 10587 57 10602
subst 10561 10563 1870 10584 10603
= 2532 6672
subst 10605 1799 1799 10522 10516
subst 10561 2532 2532 10517 10606
subst 10561 2532 1870 10604 10607
mp 2533 10560 10608
intro 10609
= 2530 0
* 222 1780
* 1598 1
+ 10612 10613
= 10614 0
= 1747 0
+ 1747 1
spec 3 1747 4470
= 10617 4557
refl 10617
law 10620
subst 10619 1 1 4549 10621
= 1747 2
= 0 1747
spec 3 1746 4470
refl 1747
law 10626
subst 10624 1747 1746 10625 10627
subst 10623 1746 1747 10628 10627
subst 10616 10617 10617 10622 10629
subst 10616 10617 1747 10618 10630
+ 1746 10613
+ 1746 0
= 10632 10633
spec 52 1598 4470
refl 10632
law 10636
subst 10634 10613 1 10635 10637
+ 0 10613
= 10614 10639
= 10612 1586
refl 10612
law 10642
subst 10641 1780 1664 4470 10643
refl 10614
law 10645
subst 10640 10612 1746 10644 10646
subst 10615 10632 1747 10638 10647
subst 10615 1747 1747 10631 10648
+ 1636 0
* 1598 10650
+ 10612 4490
= 10651 10652
spec 9764 1609 9765
spec 10653 1 10654
subst 10611 10614 1747 10649 10655
= 2530 4490
refl 2530
law 10658
subst 10657 1637 1637 7204 10659
subst 10611 2530 1747 10656 10660
mp 2531 10610 10661
intro 10662
= 2526 0
* 222 2522
+ 10665 5277
= 10666 0
= 0 2528
subst 10668 2528 2528 9771 9771
+ 2527 5277
= 10670 9755
refl 10670
law 10672
subst 10671 5277 57 5278 10673
= 10666 8654
= 10665 1586
refl 10665
law 10677
subst 10676 2522 2524 4470 10678
refl 10666
law 10680
subst 10675 10665 2527 10679 10681
subst 10667 10670 2528 10674 10682
subst 10667 2528 2528 10669 10683
+ 2512 0
+ 1637 10685
+ 10665 5
= 10686 10687
+ 1636 8
+ 10689 10685
+ 10665 11
= 10690 10691
all 10692
+ 10689 1576
+ 1609 20
* 222 10695
+ 10696 11
= 10694 10697
all 10698
all 10699
spec 1584 1609 4470
spec 10700 2509 10701
spec 10693 1 10702
spec 10688 57 10703
subst 10664 10666 2528 10684 10704
= 2526 7186
refl 2513
law 10707
refl 2526
law 10709
subst 10706 2513 2513 10708 10710
+ 0 2513
= 2526 10712
subst 10713 1637 1637 7204 10710
subst 10664 2526 2526 10711 10714
subst 10664 2526 2528 10705 10715
mp 2529 10663 10716
intro 10717
= 2522 0
* 222 2518
+ 10720 9124
= 10721 0
= 0 2524
subst 10723 2524 2524 10002 10002
+ 2523 9124
= 10725 9993
refl 10725
law 10727
subst 10726 9124 57 9130 10728
= 10721 9134
= 10720 1586
refl 10720
law 10732
subst 10731 2518 2520 4470 10733
refl 10721
law 10735
subst 10730 10720 2523 10734 10736
subst 10722 10725 2524 10729 10737
subst 10722 2524 2524 10724 10738
+ 2508 0
+ 1609 10740
+ 10720 295
= 10741 10742
+ 1603 8
+ 10744 10740
+ 10720 11
= 10745 10746
all 10747
+ 10744 1576
+ 1594 20
* 222 10750
+ 10751 11
= 10749 10752
all 10753
all 10754
spec 1584 1594 4470
spec 10755 2505 10756
spec 10748 57 10757
spec 10743 1 10758
subst 10719 10721 2524 10739 10759
+ 1609 0
= 2522 10761
refl 2509
law 10763
refl 2522
law 10765
subst 10762 2509 2509 10764 10766
+ 0 2509
= 2522 10768
subst 10769 1609 1609 4792 10766
subst 10719 2522 2522 10767 10770
subst 10719 2522 2524 10760 10771
mp 2525 10718 10772
intro 10773
= 2518 0
* 222 2515
+ 10776 5277
= 10777 0
= 0 2520
subst 10779 2520 2520 10231 10231
+ 2519 5277
= 10781 10222
refl 10781
law 10783
subst 10782 5277 57 5278 10784
= 10777 8654
= 10776 1586
refl 10776
law 10788
subst 10787 2515 2516 4470 10789
refl 10777
law 10791
subst 10786 10776 2519 10790 10792
subst 10778 10781 2520 10785 10793
subst 10778 2520 2520 10780 10794
+ 2504 0
+ 1594 10796
+ 10776 5
= 10797 10798
+ 1593 8
+ 10800 10796
+ 10776 11
= 10801 10802
all 10803
+ 10800 1576
+ 57 20
* 222 10806
+ 10807 11
= 10805 10808
all 10809
all 10810
spec 1584 57 4470
spec 10811 2501 10812
spec 10804 1 10813
spec 10799 57 10814
subst 10775 10777 2520 10795 10815
= 2518 4584
refl 2505
law 10818
refl 2518
law 10820
subst 10817 2505 2505 10819 10821
+ 0 2505
= 2518 10823
subst 10824 1594 1594 4777 10821
subst 10775 2518 2518 10822 10825
subst 10775 2518 2520 10816 10826
mp 2521 10774 10827
intro 10828
= 2515 0
+ 9315 2501
= 10831 0
+ 1 1697
* 222 10833
+ 10834 9124
= 10835 0
= 0 2516
subst 10837 2516 2516 10453 10453
+ 2500 9124
= 10839 10444
refl 10839
law 10841
subst 10840 9124 57 9130 10842
= 10835 9134
= 10834 1586
spec 6 1697 4470
refl 10834
law 10847
subst 10845 10833 1697 10846 10848
refl 10835
law 10850
subst 10844 10834 2500 10849 10851
subst 10836 10839 2516 10843 10852
subst 10836 2516 2516 10838 10853
+ 9315 10444
+ 10834 295
= 10855 10856
+ 9314 8
+ 10858 10444
+ 10834 11
= 10859 10860
all 10861
+ 10858 1576
+ 1 20
* 222 10864
+ 10865 11
= 10863 10866
all 10867
all 10868
spec 1584 1 4470
spec 10869 1697 10870
spec 10862 57 10871
spec 10857 1 10872
subst 10832 10835 2516 10854 10873
+ 9315 0
= 10831 10875
refl 2501
law 10877
refl 10831
law 10879
subst 10876 2501 2501 10878 10880
+ 0 2501
= 2515 10882
refl 2515
law 10884
subst 10883 57 9315 9397 10885
subst 10830 10831 10831 10881 10886
subst 10830 10831 2516 10874 10887
mp 2517 10829 10888
intro 10889
= 2511 0
* 222 2507
+ 10892 9124
= 10893 0
= 0 2513
subst 10895 2513 2513 10708 10708
+ 2512 9124
= 10897 10685
refl 10897
law 10899
subst 10898 9124 57 9130 10900
= 10893 9134
= 10892 1586
refl 10892
law 10904
subst 10903 2507 2509 4470 10905
refl 10893
law 10907
subst 10902 10892 2512 10906 10908
subst 10894 10897 2513 10901 10909
subst 10894 2513 2513 10896 10910
+ 2469 9000
+ 10892 295
= 10912 10913
+ 2468 8
+ 10915 9000
+ 10892 11
= 10916 10917
all 10918
+ 10915 1576
+ 2463 20
* 222 10921
+ 10922 11
= 10920 10923
all 10924
all 10925
spec 1584 2463 4470
spec 10926 2485 10927
spec 10919 57 10928
spec 10914 1 10929
subst 10891 10893 2513 10911 10930
= 2511 8432
refl 2511
law 10933
subst 10932 2489 2489 8807 10934
+ 0 2489
= 2511 10936
refl 2469
law 10938
subst 10937 2469 2469 10939 10934
subst 10891 2511 2511 10935 10940
subst 10891 2511 2513 10931 10941
mp 2514 10890 10942
intro 10943
= 2507 0
* 222 2503
+ 10946 8693
= 10947 0
= 0 2509
subst 10949 2509 2509 10764 10764
+ 2508 8693
= 10951 10740
refl 10951
law 10953
subst 10952 8693 1 8704 10954
= 10947 8708
= 10946 1586
refl 10946
law 10958
subst 10957 2503 2505 4470 10959
refl 10947
law 10961
subst 10956 10946 2508 10960 10962
subst 10948 10951 2509 10955 10963
subst 10948 2509 2509 10950 10964
+ 2463 9047
+ 10946 5
= 10966 10967
+ 1945 8
+ 10969 9047
+ 10946 11
= 10970 10971
all 10972
+ 10969 1576
+ 1686 20
* 222 10975
+ 10976 11
= 10974 10977
all 10978
all 10979
spec 1584 1686 4470
spec 10980 2481 10981
spec 10973 1 10982
spec 10968 1 10983
subst 10945 10947 2509 10965 10984
+ 2463 0
= 2507 10986
refl 2507
law 10988
subst 10987 2485 2485 8866 10989
+ 0 2485
= 2507 10991
refl 2463
law 10993
subst 10992 2463 2463 10994 10989
subst 10945 2507 2507 10990 10995
subst 10945 2507 2509 10985 10996
mp 2510 10944 10997
intro 10998
= 2503 0
* 222 2499
+ 11001 9124
= 11002 0
= 0 2505
subst 11004 2505 2505 10819 10819
+ 2504 9124
= 11006 10796
refl 11006
law 11008
subst 11007 9124 57 9130 11009
= 11002 9134
= 11001 1586
refl 11001
law 11013
subst 11012 2499 2501 4470 11014
refl 11002
law 11016
subst 11011 11001 2504 11015 11017
subst 11003 11006 2505 11010 11018
subst 11003 2505 2505 11005 11019
+ 1686 9094
+ 11001 295
= 11021 11022
+ 1680 8
+ 11024 9094
+ 11001 11
= 11025 11026
all 11027
+ 11024 1576
+ 1631 20
* 222 11030
+ 11031 11
= 11029 11032
all 11033
all 11034
spec 1584 1631 4470
spec 11035 1763 11036
spec 11028 57 11037
spec 11023 1 11038
subst 11000 11002 2505 11020 11039
+ 1686 0
= 2503 11041
refl 2503
law 11043
subst 11042 2481 2481 8925 11044
+ 0 2481
= 2503 11046
refl 1686
law 11048
subst 11047 1686 1686 11049 11044
subst 11000 2503 2503 11045 11050
subst 11000 2503 2505 11040 11051
mp 2506 10999 11052
intro 11053
= 2499 0
* 222 2497
+ 11056 1592
= 11057 0
+ 1957 222
= 11059 0
* 222 1696
+ 11061 1
= 11062 0
= 0 2501
subst 11064 2501 2501 10878 10878
= 2501 10444
subst 11066 1 1 4549 10878
= 11062 2
= 11061 1586
refl 11061
law 11070
subst 11069 1696 1697 4470 11071
refl 11062
law 11073
subst 11068 11061 2500 11072 11074
subst 11063 2501 2501 11067 11075
subst 11063 2501 2501 11065 11076
spec 1590 1692 4470
subst 11060 11062 2501 11077 11078
+ 1957 1592
+ 1957 0
= 11080 11081
refl 11080
law 11083
subst 11082 1592 222 9264 11084
= 11057 9268
= 11056 1586
refl 11056
law 11088
subst 11087 2497 1692 4470 11089
refl 11057
law 11091
subst 11086 11056 1957 11090 11092
subst 11058 11080 11059 11085 11093
subst 11058 11059 2501 11079 11094
+ 1631 8619
+ 11056 295
= 11096 11097
+ 1625 8
+ 11099 8619
+ 11056 11
= 11100 11101
all 11102
+ 11099 1576
+ 1604 20
* 222 11105
+ 11106 11
= 11104 11107
all 11108
all 11109
spec 1584 1604 4470
spec 11110 1670 11111
spec 11103 57 11112
spec 11098 57 11113
subst 11055 11057 2501 11095 11114
+ 1631 0
= 2499 11116
refl 2499
law 11118
subst 11117 1763 1763 8585 11119
= 2499 8589
subst 11121 1631 1631 7269 11119
subst 11055 2499 2499 11120 11122
subst 11055 2499 2501 11115 11123
mp 2502 11054 11124
intro 11125
= 2497 0
* 222 2495
+ 11128 8693
= 11129 0
= 0 1692
refl 1692
law 11132
subst 11131 1692 1692 11133 11133
+ 1691 8693
= 11135 10545
refl 11135
law 11137
subst 11136 8693 1 8704 11138
= 11129 8708
= 11128 1586
refl 11128
law 11142
subst 11141 2495 1637 4470 11143
refl 11129
law 11145
subst 11140 11128 1691 11144 11146
subst 11130 11135 1692 11139 11147
subst 11130 1692 1692 11134 11148
+ 1604 8719
+ 11128 5
= 11150 11151
+ 10744 8719
+ 11128 11
= 11153 11154
all 11155
spec 10755 1626 10756
spec 11156 1 11157
spec 11152 1 11158
subst 11127 11129 1692 11149 11159
= 2497 4760
refl 2497
law 11162
subst 11161 1670 1670 5482 11163
= 2497 8745
subst 11165 1604 1604 5452 11163
subst 11127 2497 2497 11164 11166
subst 11127 2497 1692 11160 11167
mp 2498 11126 11168
intro 11169
= 2495 0
* 222 2493
+ 11172 8693
= 11173 0
subst 7257 1637 1637 7204 7204
+ 1636 8693
= 11176 10650
refl 11176
law 11178
subst 11177 8693 1 8704 11179
= 11173 8708
= 11172 1586
refl 11172
law 11183
subst 11182 2493 1609 4470 11184
refl 11173
law 11186
subst 11181 11172 1636 11185 11187
subst 11174 11176 1637 11180 11188
subst 11174 1637 1637 11175 11189
+ 1594 8778
+ 11172 5
= 11191 11192
+ 10800 8778
+ 11172 11
= 11194 11195
all 11196
spec 10811 1604 10812
spec 11197 1 11198
spec 11193 1 11199
subst 11171 11173 1637 11190 11200
= 2495 4584
refl 2495
law 11203
subst 11202 1626 1626 5467 11204
= 2495 8804
subst 11206 1594 1594 4777 11204
subst 11171 2495 2495 11205 11207
subst 11171 2495 1637 11201 11208
mp 2496 11170 11209
intro 11210
= 2493 0
+ 9315 1604
= 11213 0
+ 1 1594
* 222 11215
+ 11216 9124
= 11217 0
subst 5286 1609 1609 4792 4792
+ 1603 9124
= 11220 8837
refl 11220
law 11222
subst 11221 9124 57 9130 11223
= 11217 9134
= 11216 1586
spec 6 1594 4470
refl 11216
law 11228
subst 11226 11215 1594 11227 11229
refl 11217
law 11231
subst 11225 11216 1603 11230 11232
subst 11218 11220 1609 11224 11233
subst 11218 1609 1609 11219 11234
+ 9315 8837
+ 11216 295
= 11236 11237
+ 10858 8837
+ 11216 11
= 11239 11240
all 11241
spec 10869 1594 10870
spec 11242 57 11243
spec 11238 1 11244
subst 11214 11217 1609 11235 11245
= 11213 10875
refl 11213
law 11248
subst 11247 1604 1604 5452 11249
= 2493 8863
refl 2493
law 11252
subst 11251 57 9315 9397 11253
subst 11212 11213 11213 11250 11254
subst 11212 11213 1609 11246 11255
mp 2494 11211 11256
intro 11257
= 2491 0
* 222 2477
* 1626 57
+ 11260 11261
= 11262 0
+ 1877 1626
= 11264 0
= 2487 6709
refl 2487
law 11267
subst 11266 1626 1626 5467 11268
= 11264 8804
spec 3 1877 4470
subst 6706 1878 1877 11271 6728
refl 11264
law 11273
subst 11270 1877 1878 11272 11274
subst 11265 2487 2487 11269 11275
subst 11265 2487 2489 4470 11276
+ 1877 11261
+ 1877 0
= 11278 11279
spec 59 1626 4470
refl 11278
law 11282
subst 11280 11261 1626 11281 11283
+ 0 11261
= 11262 11285
= 11260 1586
refl 11260
law 11288
subst 11287 2477 1857 4470 11289
refl 11262
law 11291
subst 11286 11260 1877 11290 11292
subst 11263 11278 11264 11284 11293
subst 11263 11264 2489 11277 11294
* 1626 8619
+ 11260 6237
= 11296 11297
* 1626 1768
* 1626 8
* 222 11300
+ 11301 6237
= 11299 11302
all 11303
spec 1774 1626 4470
spec 11304 1670 11305
spec 11298 57 11306
subst 11259 11262 2489 11295 11307
= 2491 6237
refl 2491
law 11310
subst 11309 1763 1763 8585 11311
subst 11259 2491 2489 11308 11312
mp 2492 11258 11313
intro 11314
= 2487 0
* 222 2483
+ 11317 8693
= 11318 0
subst 8993 2489 2489 8807 8807
+ 2488 8693
= 11321 9000
refl 11321
law 11323
subst 11322 8693 1 8704 11324
= 11318 8708
= 11317 1586
refl 11317
law 11328
subst 11327 2483 2485 4470 11329
refl 11318
law 11331
subst 11326 11317 2488 11330 11332
subst 11319 11321 2489 11325 11333
subst 11319 2489 2489 11320 11334
+ 1878 8778
+ 11317 5
= 11336 11337
+ 1877 8
+ 11339 8778
+ 11317 11
= 11340 11341
all 11342
+ 11339 1576
+ 1857 20
* 222 11345
+ 11346 11
= 11344 11347
all 11348
all 11349
spec 1584 1857 4470
spec 11350 1604 11351
spec 11343 1 11352
spec 11338 1 11353
subst 11316 11318 2489 11335 11354
= 2487 8804
subst 11356 1878 1878 6728 11268
subst 11316 2487 2487 11269 11357
subst 11316 2487 2489 11355 11358
mp 2490 11315 11359
intro 11360
= 2483 0
* 222 2479
+ 11363 8693
= 11364 0
subst 9040 2485 2485 8866 8866
+ 2484 8693
= 11367 9047
refl 11367
law 11369
subst 11368 8693 1 8704 11370
= 11364 8708
= 11363 1586
refl 11363
law 11374
subst 11373 2479 2481 4470 11375
refl 11364
law 11377
subst 11372 11363 2484 11376 11378
subst 11365 11367 2485 11371 11379
subst 11365 2485 2485 11366 11380
+ 1857 8837
+ 11363 5
= 11382 11383
+ 10331 8837
+ 11363 11
= 11385 11386
all 11387
spec 10342 1594 10343
spec 11388 1 11389
spec 11384 1 11390
subst 11362 11364 2485 11381 11391
= 2483 5391
refl 2483
law 11394
subst 11393 1604 1604 5452 11395
= 2483 8863
subst 11397 1857 1857 5527 11395
subst 11362 2483 2483 11396 11398
subst 11362 2483 2485 11392 11399
mp 2486 11361 11400
intro 11401
= 2479 0
+ 9525 8693
= 11404 0
subst 9087 2481 2481 8925 8925
+ 2480 8693
= 11407 9094
refl 11407
law 11409
subst 11408 8693 1 8704 11410
= 11404 8708
refl 11404
law 11413
subst 11412 9525 2480 9539 11414
subst 11405 11407 2481 11411 11415
subst 11405 2481 2481 11406 11416
+ 1853 8896
+ 9525 5
= 11418 11419
spec 9552 1 9561
spec 11420 1 11421
subst 11403 11404 2481 11417 11422
= 2479 5402
refl 2479
law 11425
subst 11424 1594 1594 4777 11426
= 2479 8922
subst 11428 1853 1853 5512 11426
subst 11403 2479 2479 11427 11429
subst 11403 2479 2481 11423 11430
mp 2482 11402 11431
intro 11432
= 2477 0
* 222 2475
* 1626 1
+ 11435 11436
= 11437 0
spec 3 1856 4470
subst 5388 1857 1856 11439 5527
subst 5396 1856 1857 11440 5527
subst 5387 5389 5389 5395 11441
subst 5387 5389 1857 5390 11442
+ 1856 11436
= 11444 10313
spec 52 1626 4470
refl 11444
law 11447
subst 11445 11436 1 11446 11448
+ 0 11436
= 11437 11450
= 11435 1586
refl 11435
law 11453
subst 11452 2475 1853 4470 11454
refl 11437
law 11456
subst 11451 11435 1856 11455 11457
subst 11438 11444 1857 11449 11458
subst 11438 1857 1857 11443 11459
* 1626 8719
+ 11435 6237
= 11461 11462
spec 11304 1626 11305
spec 11463 1 11464
subst 11434 11437 1857 11460 11465
= 2477 6237
refl 2477
law 11468
subst 11467 1670 1670 5482 11469
subst 11434 2477 1857 11466 11470
mp 2478 11433 11471
intro 11472
= 2475 0
* 222 2473
+ 11475 11436
= 11476 0
spec 3 1852 4470
subst 5896 1853 1852 11478 5512
subst 5407 1852 1853 11479 5512
subst 5399 5400 5400 5406 11480
subst 5399 5400 1853 5401 11481
+ 1852 11436
= 11483 10370
refl 11483
law 11485
subst 11484 11436 1 11446 11486
= 11476 11450
= 11475 1586
refl 11475
law 11490
subst 11489 2473 1758 4470 11491
refl 11476
law 11493
subst 11488 11475 1852 11492 11494
subst 11477 11483 1853 11487 11495
subst 11477 1853 1853 11482 11496
* 1626 8778
+ 11475 6237
= 11498 11499
spec 11304 1604 11305
spec 11500 1 11501
subst 11474 11476 1853 11497 11502
= 2475 6237
refl 2475
law 11505
subst 11504 1626 1626 5467 11506
subst 11474 2475 1853 11503 11507
mp 2476 11473 11508
intro 11509
= 2473 0
* 222 1865
+ 11512 11436
= 11513 0
spec 3 1757 4470
subst 6065 1758 1757 11515 5497
subst 5418 1757 1758 11516 5497
subst 5410 5411 5411 5417 11517
subst 5410 5411 1758 5412 11518
+ 1757 11436
= 11520 8619
refl 11520
law 11522
subst 11521 11436 1 11446 11523
= 11513 11450
= 11512 1586
refl 11512
law 11527
subst 11526 1865 1670 4470 11528
refl 11513
law 11530
subst 11525 11512 1757 11529 11531
subst 11514 11520 1758 11524 11532
subst 11514 1758 1758 11519 11533
* 1626 8837
+ 11512 6237
= 11535 11536
spec 11304 1594 11305
spec 11537 1 11538
subst 11511 11513 1758 11534 11539
= 2473 6237
refl 2473
law 11542
subst 11541 1604 1604 5452 11543
subst 11511 2473 1758 11540 11544
mp 2474 11510 11545
intro 11546
= 2471 0
* 222 2460
* 1620 57
+ 11549 11550
= 11551 0
+ 2465 1620
= 11553 0
+ 2466 0
= 2467 11555
refl 2467
law 11557
subst 11556 1620 1620 4619 11558
+ 0 1620
= 11553 11560
= 0 2466
spec 3 2465 4470
refl 2466
law 11564
subst 11562 2466 2465 11563 11565
refl 11553
law 11567
subst 11561 2465 2466 11566 11568
subst 11554 2467 2467 11559 11569
subst 11554 2467 2469 4470 11570
+ 2465 11550
+ 2465 0
= 11572 11573
spec 59 1620 4470
refl 11572
law 11576
subst 11574 11550 1620 11575 11577
+ 0 11550
= 11551 11579
= 11549 1586
refl 11549
law 11582
subst 11581 2460 2458 4470 11583
refl 11551
law 11585
subst 11580 11549 2465 11584 11586
subst 11552 11572 11553 11578 11587
subst 11552 11553 2469 11571 11588
* 1620 10650
+ 11549 8453
= 11590 11591
* 1620 1768
* 1620 8
* 222 11594
+ 11595 8453
= 11593 11596
all 11597
spec 1774 1620 4470
spec 11598 1609 11599
spec 11592 57 11600
subst 11548 11551 2469 11589 11601
= 2471 8453
refl 1642
law 11604
refl 2471
law 11606
subst 11603 1642 1642 11605 11607
subst 11548 2471 2469 11602 11608
mp 2472 11547 11609
intro 11610
= 2467 0
* 222 2462
+ 11613 5277
= 11614 0
= 0 2469
subst 11616 2469 2469 10939 10939
+ 2468 5277
+ 2468 0
= 11618 11619
refl 11618
law 11621
subst 11620 5277 57 5278 11622
= 11614 8654
= 11613 1586
refl 11613
law 11626
subst 11625 2462 2463 4470 11627
refl 11614
law 11629
subst 11624 11613 2468 11628 11630
subst 11615 11618 2469 11623 11631
subst 11615 2469 2469 11617 11632
+ 1614 0
+ 2466 11634
+ 11613 5
= 11635 11636
+ 2465 8
+ 11638 11634
+ 11613 11
= 11639 11640
all 11641
+ 11638 1576
+ 2458 20
* 222 11644
+ 11645 11
= 11643 11646
all 11647
all 11648
spec 1584 2458 4470
spec 11649 1598 11650
spec 11642 1 11651
spec 11637 57 11652
subst 11612 11614 2469 11633 11653
= 2467 11560
subst 11655 2466 2466 11565 11558
subst 11612 2467 2467 11559 11656
subst 11612 2467 2469 11654 11657
mp 2470 11611 11658
intro 11659
= 2462 0
* 222 1679
+ 11662 1592
= 11663 0
+ 1917 222
= 11665 0
* 222 1685
+ 11667 1
= 11668 0
= 0 2463
subst 11670 2463 2463 10994 10994
+ 1945 0
= 2463 11672
subst 11673 1 1 4549 10994
= 11668 2
= 11667 1586
refl 11667
law 11677
subst 11676 1685 1686 4470 11678
refl 11668
law 11680
subst 11675 11667 1945 11679 11681
subst 11669 2463 2463 11674 11682
subst 11669 2463 2463 11671 11683
spec 1590 1681 4470
subst 11666 11668 2463 11684 11685
+ 1917 1592
= 11687 9145
refl 11687
law 11689
subst 11688 1592 222 9264 11690
= 11663 9268
= 11662 1586
refl 11662
law 11694
subst 11693 1679 1681 4470 11695
refl 11663
law 11697
subst 11692 11662 1917 11696 11698
subst 11664 11687 11665 11691 11699
subst 11664 11665 2463 11686 11700
+ 2458 8896
+ 11662 295
= 11702 11703
+ 1899 8
+ 11705 8896
+ 11662 11
= 11706 11707
all 11708
+ 11705 1576
+ 1675 20
* 222 11711
+ 11712 11
= 11710 11713
all 11714
all 11715
spec 1584 1675 4470
spec 11716 57 11717
spec 11709 57 11718
spec 11704 57 11719
subst 11661 11663 2463 11701 11720
+ 2458 0
= 2462 11722
refl 2462
law 11724
subst 11723 1598 1598 4604 11725
= 2462 6672
refl 2458
law 11728
subst 11727 2458 2458 11729 11725
subst 11661 2462 2462 11726 11730
subst 11661 2462 2463 11721 11731
mp 2464 11660 11732
intro 11733
= 2460 0
* 222 2453
+ 11736 11550
= 11737 0
+ 1735 1620
= 11739 0
+ 1736 0
= 2457 11741
refl 2457
law 11743
subst 11742 1620 1620 4619 11744
= 11739 11560
= 0 1736
spec 3 1735 4470
refl 1736
law 11749
subst 11747 1736 1735 11748 11750
refl 11739
law 11752
subst 11746 1735 1736 11751 11753
subst 11740 2457 2457 11745 11754
subst 11740 2457 2458 4470 11755
+ 1735 11550
+ 1735 0
= 11757 11758
refl 11757
law 11760
subst 11759 11550 1620 11575 11761
= 11737 11579
= 11736 1586
refl 11736
law 11765
subst 11764 2453 1659 4470 11766
refl 11737
law 11768
subst 11763 11736 1735 11767 11769
subst 11738 11757 11739 11762 11770
subst 11738 11739 2458 11756 11771
* 1620 8837
+ 11736 8453
= 11773 11774
spec 11598 1594 11599
spec 11775 57 11776
subst 11735 11737 2458 11772 11777
= 2460 8453
refl 2460
law 11780
subst 11779 1609 1609 4792 11781
subst 11735 2460 2458 11778 11782
mp 2461 11734 11783
intro 11784
= 2457 0
* 222 2455
+ 11787 5277
= 11788 0
= 0 2458
subst 11790 2458 2458 11729 11729
+ 1899 5277
+ 1899 0
= 11792 11793
refl 11792
law 11795
subst 11794 5277 57 5278 11796
= 11788 8654
= 11787 1586
refl 11787
law 11800
subst 11799 2455 1675 4470 11801
refl 11788
law 11803
subst 11798 11787 1899 11802 11804
subst 11789 11792 2458 11797 11805
subst 11789 2458 2458 11791 11806
+ 1736 11634
+ 11787 5
= 11808 11809
+ 1735 8
+ 11811 11634
+ 11787 11
= 11812 11813
all 11814
+ 11811 1576
+ 1659 20
* 222 11817
+ 11818 11
= 11816 11819
all 11820
all 11821
spec 1584 1659 4470
spec 11822 1598 11823
spec 11815 1 11824
spec 11810 57 11825
subst 11786 11788 2458 11807 11826
= 2457 11560
subst 11828 1736 1736 11750 11744
subst 11786 2457 2457 11745 11829
subst 11786 2457 2458 11827 11830
mp 2459 11785 11831
intro 11832
= 2455 0
* 222 1624
+ 11835 5277
= 11836 0
= 0 1675
refl 1675
law 11839
subst 11838 1675 1675 11840 11840
+ 1669 5277
= 11842 8719
refl 11842
law 11844
subst 11843 5277 57 5278 11845
= 11836 8654
= 11835 1586
refl 11835
law 11849
subst 11848 1624 1626 4470 11850
refl 11836
law 11852
subst 11847 11835 1669 11851 11853
subst 11837 11842 1675 11846 11854
subst 11837 1675 1675 11841 11855
+ 1659 8896
+ 11835 5
= 11857 11858
+ 1658 8
+ 11860 8896
+ 11835 11
= 11861 11862
all 11863
+ 11860 1576
+ 1620 20
* 222 11866
+ 11867 11
= 11865 11868
all 11869
all 11870
spec 1584 1620 4470
spec 11871 57 11872
spec 11864 1 11873
spec 11859 57 11874
subst 11834 11836 1675 11856 11875
= 2455 4566
refl 2455
law 11878
subst 11877 1598 1598 4604 11879
= 2455 6672
refl 1659
law 11882
subst 11881 1659 1659 11883 11879
subst 11834 2455 2455 11880 11884
subst 11834 2455 1675 11876 11885
mp 2456 11833 11886
intro 11887
= 2453 0
* 222 11550
* 1620 1
+ 11890 11891
= 11892 0
= 1659 0
+ 1659 1
spec 3 1659 4470
= 11895 4566
refl 11895
law 11898
subst 11897 1 1 4549 11899
= 1659 2
= 0 1659
spec 3 1658 4470
subst 11902 1659 1658 11903 11883
subst 11901 1658 1659 11904 11883
subst 11894 11895 11895 11900 11905
subst 11894 11895 1659 11896 11906
+ 1658 11891
+ 1658 0
= 11908 11909
spec 52 1620 4470
refl 11908
law 11912
subst 11910 11891 1 11911 11913
+ 0 11891
= 11892 11915
= 11890 1586
refl 11890
law 11918
subst 11917 11550 1620 11575 11919
refl 11892
law 11921
subst 11916 11890 1658 11920 11922
subst 11893 11908 1659 11914 11923
subst 11893 1659 1659 11907 11924
* 1620 8896
+ 11890 8453
= 11926 11927
spec 11598 57 11599
spec 11928 1 11929
subst 11889 11892 1659 11925 11930
= 2453 8453
refl 2453
law 11933
subst 11932 1594 1594 4777 11934
subst 11889 2453 1659 11931 11935
mp 2454 11888 11936
intro 11937
* 8 133
+ 11939 0
= 11940 118
imp 11941 95
all 11942
imp 11943 95
= 2434 11939
imp 11945 95
all 11946
imp 11947 95
* 786 582
* 11949 258
+ 11950 0
* 20 258
= 11951 11952
imp 11953 95
all 11954
imp 11955 95
+ 11952 0
= 11957 8
imp 11958 95
all 11959
imp 11960 95
= 11951 8
imp 11962 95
all 11963
imp 11964 95
imp 11961 11965
imp 11956 11966
* 1356 753
* 11968 575
+ 11969 0
= 11970 20
imp 11971 95
all 11972
imp 11973 95
= 11970 8
imp 11975 95
all 11976
imp 11977 95
imp 114 11978
imp 11974 11979
all 11980
* 582 258
* 11982 118
spec 131 11983 4470
spec 11981 1021 11984
spec 11967 20 11985
= 134 133
imp 11987 95
all 11988
imp 11989 95
+ 11949 0
= 11991 20
imp 11992 95
all 11993
imp 11994 95
+ 258 0
= 11996 8
imp 11997 95
all 11998
imp 11999 95
= 11951 75
imp 12001 95
all 12002
imp 12003 95
imp 12000 12004
imp 11995 12005
+ 11968 0
= 12007 118
imp 12008 95
all 12009
imp 12010 95
* 11968 20
+ 12012 0
= 12013 154
imp 12014 95
all 12015
imp 12016 95
imp 114 12017
imp 12011 12018
all 12019
* 1301 786
+ 12021 0
= 12022 118
imp 12023 95
all 12024
imp 12025 95
* 12021 20
+ 12027 0
= 12028 154
imp 12029 95
all 12030
imp 12031 95
imp 114 12032
imp 12026 12033
all 12034
all 12035
spec 163 11982 4470
spec 12036 0 12037
spec 12020 118 12038
spec 12006 118 12039
mp 2426 12040 4470
spec 98 118 4470
mp 11990 12041 12042
mp 11948 11986 12043
= 175 3058
imp 12045 95
all 12046
imp 12047 95
imp 12048 1376
all 12049
all 12050
s 2872
* 12052 8
s 12053
= 1380 12054
imp 12055 95
all 12056
imp 12057 95
* 0 12054
+ 12059 258
= 20 12060
imp 12061 95
all 12062
imp 12063 95
imp 12064 95
imp 12058 12065
imp 12066 95
imp 12067 95
imp 12051 12068
imp 12069 95
imp 12070 95
imp 238 12071
imp 12072 95
imp 12073 95
all 12074
imp 12075 95
imp 12076 95
all 12077
imp 12078 95
+ 575 3272
= 175 12080
imp 12081 95
all 12082
imp 12083 95
imp 12084 1376
all 12085
all 12086
* 118 575
s 12088
+ 12089 0
+ 133 2961
s 12091
* 12092 8
s 12093
= 12090 12094
imp 12095 95
all 12096
imp 12097 95
* 0 12094
+ 12099 12088
= 20 12100
imp 12101 95
all 12102
imp 12103 95
imp 12104 95
imp 12098 12105
imp 12106 95
imp 12107 95
imp 12087 12108
imp 12109 95
imp 12110 95
imp 238 12111
imp 12112 95
imp 12113 95
all 12114
imp 12115 95
imp 12116 95
all 12117
imp 12118 95
+ 20 6970
+ 12120 0
= 12121 2318
imp 12122 95
all 12123
imp 12124 95
+ 118 2734
+ 12126 0
= 12127 3272
imp 12128 95
all 12129
imp 12130 95
+ 582 2872
= 175 12132
imp 12133 95
all 12134
imp 12135 95
imp 12136 1376
all 12137
all 12138
* 133 582
s 12140
+ 12141 0
+ 258 2318
s 12143
* 12144 8
s 12145
= 12142 12146
imp 12147 95
all 12148
imp 12149 95
* 0 12146
+ 12151 12140
= 20 12152
imp 12153 95
all 12154
imp 12155 95
imp 12156 95
imp 12150 12157
imp 12158 95
imp 12159 95
imp 12139 12160
imp 12161 95
imp 12162 95
imp 238 12163
imp 12164 95
imp 12165 95
all 12166
imp 12167 95
imp 12168 95
all 12169
imp 12170 95
= 175 1444
imp 12172 95
all 12173
imp 12174 95
imp 12175 1376
all 12176
all 12177
s 2916
* 12179 8
s 12180
= 728 12181
imp 12182 95
all 12183
imp 12184 95
* 0 12181
+ 12186 118
= 20 12187
imp 12188 95
all 12189
imp 12190 95
imp 12191 95
imp 12185 12192
imp 12193 95
imp 12194 95
imp 12178 12195
imp 12196 95
imp 12197 95
imp 238 12198
imp 12199 95
imp 12200 95
all 12201
imp 12202 95
imp 12203 95
all 12204
imp 12205 95
imp 12206 11961
imp 12171 12207
imp 12131 12208
imp 7576 12209
+ 12091 0
= 12211 2872
imp 12212 95
all 12213
imp 12214 95
+ 753 2916
= 175 12216
imp 12217 95
all 12218
imp 12219 95
imp 12220 1376
all 12221
all 12222
s 12080
* 12224 8
s 12225
= 625 12226
imp 12227 95
all 12228
imp 12229 95
* 0 12226
+ 12231 133
= 20 12232
imp 12233 95
all 12234
imp 12235 95
imp 12236 95
imp 12230 12237
imp 12238 95
imp 12239 95
imp 12223 12240
imp 12241 95
imp 12242 95
imp 238 12243
imp 12244 95
imp 12245 95
all 12246
imp 12247 95
imp 12248 95
all 12249
imp 12250 95
= 175 3344
imp 12252 95
all 12253
imp 12254 95
imp 12255 1376
all 12256
all 12257
s 3058
* 12259 8
s 12260
= 728 12261
imp 12262 95
all 12263
imp 12264 95
* 0 12261
+ 12266 118
= 20 12267
imp 12268 95
all 12269
imp 12270 95
imp 12271 95
imp 12265 12272
imp 12273 95
imp 12274 95
imp 12258 12275
imp 12276 95
imp 12277 95
imp 238 12278
imp 12279 95
imp 12280 95
all 12281
imp 12282 95
imp 12283 95
all 12284
imp 12285 95
imp 12286 114
imp 12251 12287
imp 12215 12288
imp 7576 12289
all 12290
+ 12143 0
= 12292 118
imp 12293 95
all 12294
imp 12295 95
+ 786 3058
= 175 12297
imp 12298 95
all 12299
imp 12300 95
imp 12301 1376
all 12302
all 12303
s 12132
* 12305 8
s 12306
= 625 12307
imp 12308 95
all 12309
imp 12310 95
* 0 12307
+ 12312 133
= 20 12313
imp 12314 95
all 12315
imp 12316 95
imp 12317 95
imp 12311 12318
imp 12319 95
imp 12320 95
imp 12304 12321
imp 12322 95
imp 12323 95
imp 238 12324
imp 12325 95
imp 12326 95
all 12327
imp 12328 95
imp 12329 95
all 12330
imp 12331 95
imp 974 1376
all 12333
all 12334
imp 12335 1009
imp 12336 95
imp 12337 95
imp 238 12338
imp 12339 95
imp 12340 95
all 12341
imp 12342 95
imp 12343 95
all 12344
imp 12345 95
imp 12346 114
imp 12332 12347
imp 12296 12348
imp 7576 12349
all 12350
all 12351
imp 2111 1376
all 12353
all 12354
imp 12355 2130
imp 12356 95
imp 12357 95
imp 238 12358
imp 12359 95
imp 12360 95
all 12361
imp 12362 95
imp 12363 95
all 12364
imp 12365 95
imp 12366 12347
imp 138 12367
imp 7576 12368
all 12369
all 12370
all 12371
* 222 133
+ 8 12373
spec 2177 222 4470
spec 12372 12374 12375
spec 12352 2961 12376
spec 12291 1021 12377
spec 12210 20 12378
mp 7576 12379 7593
* 1600 12120
+ 12381 0
* 1600 2318
= 12382 12383
imp 12384 95
all 12385
imp 12386 95
* 1600 12126
+ 12388 0
= 12389 5125
imp 12390 95
all 12391
imp 12392 95
= 12127 8
imp 12394 95
all 12395
imp 12396 95
imp 12393 12397
imp 2311 12398
= 2428 5125
imp 12400 95
all 12401
imp 12402 95
imp 12403 114
imp 2311 12404
all 12405
spec 2039 1600 4470
spec 12406 12374 12407
spec 12399 2961 12408
spec 299 222 4470
mp 2311 12409 12410
* 222 2316
+ 2427 12412
+ 12413 0
= 12414 12383
imp 12415 95
all 12416
imp 12417 95
= 12382 12413
imp 12419 95
all 12420
imp 12421 95
* 1600 118
* 222 7841
+ 12423 12424
= 12389 12425
imp 12426 95
all 12427
imp 12428 95
+ 12425 0
= 12430 8
imp 12431 95
all 12432
imp 12433 95
= 12389 8
imp 12435 95
all 12436
imp 12437 95
imp 12434 12438
imp 12429 12439
* 1600 2961
* 1600 12091
+ 12442 0
= 12443 20
imp 12444 95
all 12445
imp 12446 95
= 12443 8
imp 12448 95
all 12449
imp 12450 95
imp 114 12451
imp 12447 12452
all 12453
* 1600 133
* 222 12455
+ 5125 12456
* 1600 12374
spec 131 12458 4470
spec 12454 12457 12459
spec 12440 12441 12460
= 12458 12457
= 12381 0
imp 12463 12438
spec 116 12458 4470
spec 12464 12457 12465
+ 133 133
+ 133 12467
+ 133 12468
+ 133 12469
+ 133 12470
+ 8 12471
+ 8 12472
+ 8 12473
= 0 12413
= 12413 0
+ 8 8
+ 8 12477
+ 12478 12471
+ 20 20
+ 20 12480
+ 258 258
+ 258 12482
+ 258 12483
+ 258 12484
+ 258 12485
+ 12481 12486
= 12487 0
+ 12477 12471
+ 8 12489
+ 12480 12486
+ 20 12491
= 12492 28
+ 12480 0
+ 20 28
= 12494 12495
+ 118 11
= 165 12497
all 12498
spec 26 8 4470
spec 12499 8 12500
spec 12496 12471 12501
refl 12490
law 12503
subst 12493 12489 12473 12502 12504
+ 12481 0
+ 20 12494
= 12506 12507
spec 12499 12477 12500
spec 12508 12471 12509
subst 12488 12490 12474 12505 12510
+ 12478 12456
+ 12481 12412
= 12513 12506
= 12412 0
* 1592 12468
* 1592 12483
= 12517 0
+ 12468 12468
+ 12483 12483
= 12520 0
+ 12467 12468
+ 133 12522
+ 12482 12483
+ 258 12524
= 12525 11996
+ 12482 0
+ 258 11996
= 12527 12528
+ 575 8
+ 12530 0
+ 575 11
= 12531 12532
all 12533
spec 26 133 4470
spec 12534 133 12535
spec 12529 12468 12536
refl 12523
law 12538
subst 12526 12522 12470 12537 12539
+ 12483 0
+ 258 12527
= 12541 12542
spec 12534 12467 12535
spec 12543 12468 12544
subst 12521 12523 12471 12540 12545
* 57 12468
+ 12547 12547
* 57 12483
+ 12549 12549
= 12550 0
+ 12468 12547
+ 12483 12549
= 12553 12541
= 12549 0
* 57 133
* 57 12467
+ 12556 12557
* 57 258
* 57 12482
+ 12559 12560
= 12561 0
+ 133 12557
+ 258 12560
= 12564 11996
= 12560 0
+ 12556 12556
+ 12559 12559
= 12568 0
+ 133 12556
+ 258 12559
= 12571 11996
spec 62 133 4470
refl 12570
law 12574
subst 12572 12556 133 12573 12575
+ 0 12559
= 12568 12577
refl 12567
law 12579
subst 12578 12556 133 12573 12580
subst 12569 12570 12467 12576 12581
* 57 11996
+ 12559 61
= 12583 12584
* 57 11
+ 224 61
= 12586 12587
all 12588
spec 80 57 4470
spec 12589 133 12590
spec 12585 133 12591
subst 12566 12567 12467 12582 12592
refl 12563
law 12594
subst 12565 12557 12467 12593 12595
+ 0 12560
= 12561 12597
refl 12558
law 12599
subst 12598 12556 133 12573 12600
subst 12562 12563 12468 12596 12601
spec 12585 12467 12591
subst 12555 12558 12468 12602 12603
refl 12552
law 12605
subst 12554 12547 12468 12604 12606
+ 0 12549
= 12550 12608
refl 12548
law 12610
subst 12609 12547 12468 12604 12611
subst 12551 12552 12519 12607 12612
* 1592 0
+ 61 61
= 12614 12615
+ 57 8
* 12617 0
+ 61 65
= 12618 12619
all 12620
spec 86 57 4470
spec 12621 57 12622
spec 12616 12468 12623
subst 12518 12548 12519 12613 12624
subst 12518 12519 12471 12546 12625
* 1592 12455
* 1592 2316
= 12628 12614
= 2316 0
+ 57 1592
* 12631 133
* 12631 258
= 12633 0
* 1592 133
+ 12556 12635
* 1592 258
+ 12559 12637
= 12638 0
+ 133 12635
+ 258 12637
= 12641 11996
= 12637 0
spec 12616 133 12623
subst 12643 12567 12467 12582 12644
refl 12640
law 12646
subst 12642 12635 12467 12645 12647
+ 0 12637
= 12638 12649
refl 12636
law 12651
subst 12650 12556 133 12573 12652
subst 12639 12640 12468 12648 12653
* 12631 0
+ 61 12614
= 12655 12656
spec 12621 1592 12622
spec 12657 133 12658
subst 12634 12636 12468 12654 12659
* 0 258
= 2316 12661
= 1600 0
+ 1592 57
+ 1592 0
+ 57 295
= 12665 12666
+ 12617 0
+ 57 11
= 12668 12669
all 12670
spec 26 57 4470
spec 12671 57 12672
spec 12667 57 12673
s 1592
= 0 12664
= 12664 0
+ 1592 1
s 12678
= 12679 199
add0 1592
law 12681
refl 12679
law 12683
subst 12680 12678 1592 12682 12684
addS 1592 1
law 12686
subst 12677 12679 12675 12685 12687
refl 12664
law 12689
subst 12676 12664 12675 12688 12690
= 1600 199
subst 12692 222 1592 9263 4717
subst 12663 12675 12664 12691 12693
subst 12663 12664 12631 12674 12694
refl 12455
law 12696
subst 12662 1600 12631 12695 12697
subst 12630 12632 12468 12660 12698
refl 12627
law 12700
subst 12629 12455 12468 12699 12701
* 0 2316
= 12412 12703
refl 12456
law 12705
subst 12704 222 1592 9263 12706
subst 12515 12627 12516 12702 12707
subst 12515 12516 12471 12626 12708
refl 12512
law 12710
subst 12514 12456 12471 12709 12711
+ 0 12412
= 12413 12713
= 2427 0
* 12631 8
* 12631 20
= 12717 0
* 1592 8
+ 224 12719
* 57 20
* 1592 20
+ 12721 12722
= 12723 0
+ 8 12719
+ 20 12722
= 12726 28
= 12722 0
+ 224 224
+ 12721 12721
= 12730 0
+ 8 224
+ 20 12721
= 12733 28
spec 62 8 4470
refl 12732
law 12736
subst 12734 224 8 12735 12737
+ 0 12721
= 12730 12739
refl 12729
law 12741
subst 12740 224 8 12735 12742
subst 12731 12732 12477 12738 12743
spec 12616 8 12623
subst 12728 12729 12477 12744 12745
refl 12725
law 12747
subst 12727 12719 12477 12746 12748
+ 0 12722
= 12723 12750
refl 12720
law 12752
subst 12751 224 8 12735 12753
subst 12724 12725 12478 12749 12754
spec 12657 8 12658
subst 12718 12720 12478 12755 12756
* 0 20
= 2427 12758
refl 5125
law 12760
subst 12759 1600 12631 12695 12761
subst 12715 12716 12478 12757 12762
refl 12457
law 12764
subst 12714 5125 12478 12763 12765
subst 12476 12512 12479 12712 12766
subst 12476 12479 12474 12511 12767
subst 12475 12457 12474 12768 12765
+ 8 12467
* 12631 12770
+ 20 12482
* 12631 12772
= 12773 0
+ 8 12469
+ 8 12775
+ 12770 12776
+ 20 12484
+ 20 12778
+ 12772 12779
= 12780 0
+ 12467 12776
+ 8 12782
+ 12482 12779
+ 20 12784
= 12785 28
= 12784 0
+ 8 12470
+ 8 12788
+ 133 12789
+ 20 12485
+ 20 12791
+ 258 12792
= 12793 0
+ 133 12788
+ 8 12795
+ 258 12791
+ 20 12797
= 12798 28
+ 258 28
+ 20 11996
= 12800 12801
+ 8 2693
= 12532 12803
all 12804
spec 37 133 4470
spec 12805 8 12806
spec 12802 12470 12807
refl 12796
law 12809
subst 12799 12795 12472 12808 12810
spec 12802 12788 12807
subst 12794 12796 12473 12811 12812
+ 133 12776
+ 133 12814
+ 258 12779
+ 258 12816
= 12817 11996
= 12816 0
+ 133 12775
+ 8 12820
+ 258 12778
+ 20 12822
= 12823 28
spec 12802 12469 12807
refl 12821
law 12826
subst 12824 12820 12788 12825 12827
spec 12802 12775 12807
subst 12819 12821 12789 12828 12829
refl 12815
law 12831
subst 12818 12814 12789 12830 12832
spec 12529 12776 12536
subst 12787 12815 12790 12833 12834
subst 12787 12790 12473 12813 12835
refl 12783
law 12837
subst 12786 12782 12473 12836 12838
+ 12772 0
+ 20 12527
= 12840 12841
spec 12499 12467 12500
spec 12842 12776 12843
subst 12781 12783 12474 12839 12844
* 57 12770
* 1592 12770
+ 12846 12847
* 57 12772
* 1592 12772
+ 12849 12850
= 12851 0
+ 12770 12847
+ 12772 12850
= 12854 12840
= 12850 0
+ 12770 12770
+ 12772 12772
= 12858 0
+ 12467 12770
+ 8 12860
+ 12482 12772
+ 20 12862
= 12863 28
= 12862 0
+ 8 12468
+ 133 12866
spec 12802 12468 12807
+ 133 12770
+ 133 12869
+ 258 12772
+ 258 12871
= 12872 11996
spec 12802 12467 12807
refl 12870
law 12875
subst 12873 12869 12866 12874 12876
spec 12529 12770 12536
subst 12865 12870 12867 12877 12878
subst 12865 12867 12775 12868 12879
refl 12861
law 12881
subst 12864 12860 12775 12880 12882
spec 12842 12770 12843
subst 12859 12861 12776 12883 12884
+ 12846 12846
+ 12849 12849
= 12887 0
+ 12770 12846
+ 12772 12849
= 12890 12840
= 12849 0
+ 224 12557
+ 12721 12560
= 12894 0
+ 8 12557
+ 20 12560
= 12897 28
refl 12896
law 12899
subst 12898 12557 12467 12593 12900
= 12894 12597
refl 12893
law 12903
subst 12902 224 8 12735 12904
subst 12895 12896 12770 12901 12905
* 57 28
+ 12721 61
= 12907 12908
spec 12589 8 12590
spec 12909 12467 12910
subst 12892 12893 12770 12906 12911
refl 12889
law 12913
subst 12891 12846 12770 12912 12914
+ 0 12849
= 12887 12916
refl 12886
law 12918
subst 12917 12846 12770 12912 12919
subst 12888 12889 12857 12915 12920
spec 12616 12770 12623
subst 12856 12886 12857 12921 12922
subst 12856 12857 12776 12885 12923
refl 12853
law 12925
subst 12855 12847 12776 12924 12926
+ 0 12850
= 12851 12928
refl 12848
law 12930
subst 12929 12846 12770 12912 12931
subst 12852 12853 12777 12927 12932
spec 12657 12770 12658
subst 12774 12848 12777 12933 12934
subst 12774 12777 12474 12845 12935
* 12631 12374
* 12631 12120
= 12938 12655
= 12120 28
= 6970 0
= 6970 12661
refl 12373
law 12943
subst 12942 222 1592 9263 12944
subst 12941 12635 12467 12645 12945
refl 12374
law 12947
subst 12940 12373 12467 12946 12948
refl 12937
law 12950
subst 12939 12374 12770 12949 12951
* 0 12120
= 12381 12953
refl 12458
law 12955
subst 12954 1600 12631 12695 12956
subst 12463 12937 12771 12952 12957
subst 12463 12771 12474 12936 12958
subst 12463 12474 12457 12769 12959
mp 12462 12466 12960
mp 12422 12461 12961
* 222 2318
+ 2318 12963
+ 12964 0
= 12965 12383
imp 12966 95
all 12967
imp 12968 95
= 12414 12964
imp 12970 95
all 12971
imp 12972 95
* 222 3272
+ 3272 12974
= 12430 12975
imp 12976 95
all 12977
imp 12978 95
+ 12975 0
= 12980 8
imp 12981 95
all 12982
imp 12983 95
imp 12984 12434
imp 12979 12985
* 222 3894
+ 12455 12987
+ 12988 0
= 12989 20
imp 12990 95
all 12991
imp 12992 95
= 12989 8
imp 12994 95
all 12995
imp 12996 95
imp 114 12997
imp 12993 12998
all 12999
* 222 2961
+ 2961 13001
spec 131 12457 4470
spec 13000 13002 13003
spec 12986 12441 13004
+ 12412 0
= 13006 12963
imp 13007 95
all 13008
imp 13009 95
+ 12423 0
= 13011 3272
imp 13012 95
all 13013
imp 13014 95
+ 12424 0
= 13016 8
imp 13017 95
all 13018
imp 13019 95
+ 3272 8
= 12430 13021
imp 13022 95
all 13023
imp 13024 95
imp 13020 13025
imp 13015 13026
+ 12455 0
= 13028 2872
imp 13029 95
all 13030
imp 13031 95
+ 12455 20
+ 13033 0
+ 2872 8
= 13034 13035
imp 13036 95
all 13037
imp 13038 95
imp 114 13039
imp 13032 13040
all 13041
= 2317 118
imp 13043 95
all 13044
imp 13045 95
+ 2316 20
+ 13047 0
= 13048 141
imp 13049 95
all 13050
imp 13051 95
imp 114 13052
imp 13046 13053
all 13054
all 13055
spec 150 5125 4470
spec 13056 2961 13057
spec 13042 12456 13058
spec 13027 13001 13059
mp 2432 13060 4470
all 2320
imp 13062 95
= 223 222
imp 13064 95
all 13065
imp 13066 95
= 7842 8
imp 13068 95
all 13069
imp 13070 95
= 13016 1767
imp 13072 95
all 13073
imp 13074 95
imp 13071 13075
imp 13067 13076
imp 114 7586
imp 13067 13078
all 13079
= 223 118
imp 13081 95
all 13082
imp 13083 95
= 1576 154
imp 13085 95
all 13086
imp 13087 95
imp 114 13088
imp 13084 13089
all 13090
all 13091
spec 163 222 4470
spec 13092 222 13093
spec 13080 12455 13094
spec 13077 2961 13095
spec 98 222 4470
mp 13067 13096 13097
imp 2305 197
+ 5125 0
= 13100 3272
imp 13101 95
imp 2315 13102
imp 13103 95
imp 13104 95
all 13105
imp 13106 95
imp 2311 13107
imp 13108 95
imp 13099 13109
imp 13110 95
all 13102
imp 13112 95
imp 13111 13113
= 2179 2872
imp 13115 95
imp 486 13116
imp 13117 95
imp 13118 95
all 13119
imp 13120 95
imp 304 13121
imp 13122 95
imp 2294 13123
imp 13124 95
all 13116
imp 13126 95
imp 13125 13127
all 13128
spec 2303 2961 4470
spec 13129 1600 13130
spec 13114 133 13131
mp 2329 13132 4470
mp 13063 13098 13133
mp 13010 13061 13134
mp 12973 13005 13135
= 13002 12441
= 12964 0
imp 13138 12984
spec 116 13002 4470
spec 13139 12441 13140
+ 582 582
+ 582 13142
+ 582 13143
+ 582 13144
+ 582 13145
= 0 12383
= 12383 0
* 12631 13142
+ 753 753
* 12631 13150
= 13151 0
+ 13142 13144
+ 13150 0
+ 753 3134
= 13154 13155
+ 786 8
+ 13157 0
+ 786 11
= 13158 13159
all 13160
spec 26 582 4470
spec 13161 582 13162
spec 13156 13144 13163
* 57 13142
* 1592 13142
+ 13165 13166
* 57 13150
* 1592 13150
+ 13168 13169
= 13170 0
+ 13142 13166
+ 13150 13169
= 13173 13154
= 13169 0
+ 13142 13142
spec 13156 13142 13163
+ 13165 13165
+ 13168 13168
= 13179 0
+ 13142 13165
+ 13150 13168
= 13182 13154
= 13168 0
* 57 582
+ 13185 13185
* 57 753
+ 13187 13187
= 13188 0
+ 582 13185
+ 753 13187
= 13191 3134
spec 62 582 4470
refl 13190
law 13194
subst 13192 13185 582 13193 13195
+ 0 13187
= 13188 13197
refl 13186
law 13199
subst 13198 13185 582 13193 13200
subst 13189 13190 13142 13196 13201
* 57 3134
+ 13187 61
= 13203 13204
spec 12589 582 12590
spec 13205 582 13206
subst 13184 13186 13142 13202 13207
refl 13181
law 13209
subst 13183 13165 13142 13208 13210
+ 0 13168
= 13179 13212
refl 13178
law 13214
subst 13213 13165 13142 13208 13215
subst 13180 13181 13176 13211 13216
spec 12616 13142 12623
subst 13175 13178 13176 13217 13218
subst 13175 13176 13144 13177 13219
refl 13172
law 13221
subst 13174 13166 13144 13220 13222
+ 0 13169
= 13170 13224
refl 13167
law 13226
subst 13225 13165 13142 13208 13227
subst 13171 13172 13153 13223 13228
spec 12657 13142 12658
subst 13152 13167 13153 13229 13230
subst 13152 13153 13146 13164 13231
* 12631 2961
* 12631 2318
= 13234 12655
= 2318 0
* 1592 582
* 1592 753
= 13238 0
spec 12616 582 12623
subst 13239 13186 13142 13202 13240
* 0 753
= 2318 13242
refl 2961
law 13244
subst 13243 222 1592 9263 13245
subst 13236 13237 13142 13241 13246
refl 13233
law 13248
subst 13235 2961 13142 13247 13249
* 0 2318
= 12383 13251
refl 12441
law 13253
subst 13252 1600 12631 12695 13254
subst 13148 13233 13149 13250 13255
subst 13148 13149 13146 13232 13256
subst 13147 12441 13146 13257 13254
+ 13142 13001
+ 13150 12963
= 13260 13154
= 12963 0
* 1592 2961
* 1592 2318
= 13264 12614
refl 13263
law 13266
subst 13265 2961 13142 13247 13267
= 12963 13251
refl 13001
law 13270
subst 13269 222 1592 9263 13271
subst 13262 13263 13166 13268 13272
subst 13262 13166 13144 13220 13273
refl 13259
law 13275
subst 13261 13001 13144 13274 13276
+ 0 12963
= 12964 13278
refl 13002
law 13280
subst 13279 2961 13142 13247 13281
subst 13138 13259 13153 13277 13282
subst 13138 13153 13146 13164 13283
subst 13138 13146 12441 13258 13284
mp 13137 13141 13285
mp 12969 13136 13286
mp 12418 12962 13287
mp 12387 12411 13288
mp 12125 12380 13289
= 175 3272
imp 13291 95
all 13292
imp 13293 95
imp 13294 1376
all 13295
all 13296
* 6984 8
s 13298
= 1327 13299
imp 13300 95
all 13301
imp 13302 95
* 0 13299
+ 13304 575
= 20 13305
imp 13306 95
all 13307
imp 13308 95
imp 13309 95
imp 13303 13310
imp 13311 95
imp 13312 95
imp 13297 13313
imp 13314 95
imp 13315 95
imp 238 13316
imp 13317 95
imp 13318 95
all 13319
imp 13320 95
imp 13321 95
all 13322
imp 13323 95
= 175 2872
imp 13325 95
all 13326
imp 13327 95
imp 13328 1376
all 13329
all 13330
* 8511 8
s 13332
= 728 13333
imp 13334 95
all 13335
imp 13336 95
* 0 13333
+ 13338 118
= 20 13339
imp 13340 95
all 13341
imp 13342 95
imp 13343 95
imp 13337 13344
imp 13345 95
imp 13346 95
imp 13331 13347
imp 13348 95
imp 13349 95
imp 238 13350
imp 13351 95
imp 13352 95
all 13353
imp 13354 95
imp 13355 95
all 13356
imp 13357 95
= 1211 12146
imp 13359 95
all 13360
imp 13361 95
+ 12151 1209
= 20 13363
imp 13364 95
all 13365
imp 13366 95
imp 13367 95
imp 13362 13368
imp 13369 95
imp 13370 95
imp 12139 13371
imp 13372 95
imp 13373 95
imp 238 13374
imp 13375 95
imp 13376 95
all 13377
imp 13378 95
imp 13379 95
all 13380
imp 13381 95
imp 13358 13382
imp 1067 1376
all 13384
all 13385
imp 13386 1091
imp 13387 95
imp 13388 95
imp 238 13389
imp 13390 95
imp 13391 95
all 13392
imp 13393 95
imp 13394 95
all 13395
imp 13396 95
imp 2421 13397
all 13398
+ 786 575
= 175 13400
imp 13401 95
all 13402
imp 13403 95
imp 13404 1376
all 13405
all 13406
+ 582 133
s 13408
* 13409 8
s 13410
= 1073 13411
imp 13412 95
all 13413
imp 13414 95
* 0 13411
+ 13416 1071
= 20 13417
imp 13418 95
all 13419
imp 13420 95
imp 13421 95
imp 13415 13422
imp 13423 95
imp 13424 95
imp 13407 13425
imp 13426 95
imp 13427 95
imp 238 13428
imp 13429 95
imp 13430 95
all 13431
imp 13432 95
imp 13433 95
all 13434
imp 13435 95
imp 2421 13436
all 13437
all 13438
imp 12346 13439
all 13399
imp 2421 13441
all 13442
spec 1108 222 4470
spec 13443 8 13444
spec 13440 0 13445
mp 2421 13446 4470
spec 13399 12373 13447
spec 13383 118 13448
= 728 1383
imp 13450 95
all 13451
imp 13452 95
+ 1388 118
= 20 13454
imp 13455 95
all 13456
imp 13457 95
imp 13458 95
imp 13453 13459
imp 13460 95
imp 13461 95
imp 7856 13462
imp 13463 95
imp 13464 95
imp 238 13465
imp 13466 95
imp 13467 95
all 13468
imp 13469 95
imp 13470 95
all 13471
imp 13472 95
imp 13473 13358
imp 746 2345
all 13475
all 13476
imp 13477 840
imp 13478 95
imp 13479 95
imp 238 13480
imp 13481 95
imp 13482 95
all 13483
imp 13484 95
imp 13485 95
all 13486
imp 13487 95
= 175 2734
imp 13489 95
all 13490
imp 13491 95
imp 13492 1376
all 13493
all 13494
s 12373
* 13496 8
s 13497
= 728 13498
imp 13499 95
all 13500
imp 13501 95
* 0 13498
+ 13503 118
= 20 13504
imp 13505 95
all 13506
imp 13507 95
imp 13508 95
imp 13502 13509
imp 13510 95
imp 13511 95
imp 13495 13512
imp 13513 95
imp 13514 95
imp 238 13515
imp 13516 95
imp 13517 95
all 13518
imp 13519 95
imp 13520 95
all 13521
imp 13522 95
imp 13488 13523
all 13524
imp 5121 1376
all 13526
all 13527
+ 1611 0
= 13529 5126
imp 13530 95
all 13531
imp 13532 95
+ 5131 1606
= 20 13534
imp 13535 95
all 13536
imp 13537 95
imp 13538 95
imp 13533 13539
imp 13540 95
imp 13541 95
imp 13528 13542
imp 13543 95
imp 13544 95
imp 238 13545
imp 13546 95
imp 13547 95
all 13548
imp 13549 95
imp 13550 95
all 13551
imp 13552 95
imp 13528 5140
imp 13554 95
imp 13555 95
imp 238 13556
imp 13557 95
imp 13558 95
all 13559
imp 13560 95
imp 13561 95
all 13562
imp 13563 95
imp 851 13523
all 13565
all 13566
imp 13564 13567
imp 1114 1376
all 13569
all 13570
imp 13571 1135
imp 13572 95
imp 13573 95
imp 238 13574
imp 13575 95
imp 13576 95
all 13577
imp 13578 95
imp 13579 95
all 13580
imp 13581 95
imp 851 13582
all 13583
all 13584
imp 2421 13585
all 13586
spec 1152 222 4470
spec 13587 222 13588
spec 13568 1606 13589
= 0 1606
refl 1606
law 13592
subst 13591 1606 1604 4470 13593
subst 5443 1604 1606 13594 5455
imp 5535 6456
imp 13596 95
imp 13597 95
imp 238 13598
imp 13599 95
imp 13600 95
all 13601
imp 13602 95
imp 13603 95
all 13604
imp 13605 95
imp 4952 278
all 13607
all 13608
imp 13609 6394
imp 13610 95
imp 13611 95
imp 238 13612
imp 13613 95
imp 13614 95
all 13615
imp 13616 95
imp 13617 95
all 13618
imp 13619 95
subst 13620 1594 222 5602 6646
subst 13606 1594 222 5602 13621
subst 13564 1604 1606 13595 13622
mp 13553 13590 13623
spec 13525 133 13624
spec 13474 118 13625
mp 2372 13626 4470
mp 13324 13449 13627
mp 12119 13290 13628
= 728 1330
imp 13630 95
all 13631
imp 13632 95
+ 1335 118
= 20 13634
imp 13635 95
all 13636
imp 13637 95
imp 13638 95
imp 13633 13639
imp 13640 95
imp 13641 95
imp 7916 13642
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
imp 13653 12206
spec 13525 582 13624
spec 13654 20 13655
mp 2407 13656 4470
mp 12079 13629 13657
mp 11944 12044 13658
intro 13659
intro 13660
intro 13661
intro 13662
intro 13663
intro 13664
gen 13665
gen 13666
gen 13667
gen 13668
gen 13669
gen 13670
gen 13671
gen 13672
mp 2452 11938 13673
intro 13674
imp 2207 95
all 13676
= 0 133
imp 2213 13678
= 2216 258
imp 13680 95
all 13681
imp 13682 95
imp 13683 95
imp 442 13684
imp 13685 95
imp 304 13686
imp 13687 95
imp 13679 13688
imp 13689 95
imp 13690 95
all 13691
imp 13692 95
spec 2231 20 4470
spec 13693 8 13694
all 2271
imp 13696 95
spec 2271 0 4470
= 118 1
imp 13699 2193
+ 1209 0
= 13701 258
imp 13702 95
imp 2245 13703
imp 13704 95
imp 13705 95
all 13706
imp 13707 95
imp 423 13708
imp 13709 95
imp 13700 13710
imp 13711 95
imp 13699 13678
* 133 0
+ 13714 8
= 13715 258
imp 13716 95
all 13717
imp 13718 95
imp 13719 95
imp 2269 13720
imp 13721 95
imp 423 13722
imp 13723 95
imp 13713 13724
imp 13725 95
imp 13726 2270
imp 13712 13727
imp 2306 2213
= 10 575
imp 13730 95
all 13731
imp 13732 95
* 258 20
+ 13734 0
= 13735 575
imp 13736 95
imp 13733 13737
imp 13738 95
imp 13739 95
all 13740
imp 13741 95
imp 2169 13742
imp 13743 95
imp 13729 13744
imp 13745 95
= 0 258
imp 2306 13747
* 258 0
+ 13749 8
= 13750 575
imp 13751 95
all 13752
imp 13753 95
imp 13754 95
imp 2245 13755
imp 13756 95
imp 2169 13757
imp 13758 95
imp 13748 13759
imp 13760 95
imp 13761 2248
imp 13746 13762
all 13763
= 2031 582
imp 13765 95
imp 2269 13766
imp 13767 95
imp 13768 95
all 13769
imp 13770 95
imp 556 13771
imp 13772 95
imp 2265 13773
imp 13774 95
imp 2193 8333
= 2196 582
imp 13777 95
all 13778
imp 13779 95
imp 13780 95
imp 486 13781
imp 13782 95
imp 556 13783
imp 13784 95
imp 13776 13785
imp 13786 95
= 2179 575
imp 13787 13788
imp 13775 13789
all 13790
all 13791
spec 2292 118 4470
spec 13792 20 13793
spec 13764 8 13794
spec 13728 0 13795
mp 2280 13796 4470
mp 2207 13797 4470
mp 2180 13698 13798
intro 13799
mp 13697 4470 13800
intro 13801
gen 13802
mp 13677 13695 13803
intro 13804
dne 13805
intro 13806
gen 13807
gen 13808
gen 13809
mp 2304 13675 13810
intro 13811
imp 2193 95
imp 13726 2273
imp 13712 13814
imp 423 13815
imp 13761 2251
imp 13746 13817
imp 2169 13818
all 13819
imp 13788 95
imp 486 13821
imp 13822 95
imp 13787 13823
imp 13775 13824
imp 556 13825
all 13826
all 13827
spec 2286 118 4470
spec 13828 20 13829
spec 13820 8 13830
spec 13816 0 13831
= 1 20
imp 13833 95
= 5 118
imp 13835 95
all 13836
imp 13837 95
= 1 0
imp 13839 95
imp 13840 308
imp 103 13841
spec 216 1 4470
spec 13842 20 13843
spec 103 20 4470
mp 13838 13844 13845
subst 197 1 20 4470 4549
mp 2193 4470 13847
intro 13848
mp 13834 13846 13849
mp 556 13832 13850
mp 2280 13851 4470
mp 2207 13852 4470
mp 2180 4470 4470
intro 13854
intro 13855
mp 2182 13853 13856
intro 13857
dne 13858
mp 2180 4470 13859
intro 13860
= 508 0
mp 2195 4470 4470
intro 13863
intro 13864
mp 2206 4470 13865
intro 13866
dne 13867
mp 2193 13868 4470
spec 6 0 4470
= 508 16
= 412 0
* 1 8
spec 55 8 4470
= 412 12758
refl 75
law 13876
subst 13875 20 1 4470 13877
subst 13872 13873 1 13874 13878
refl 2179
law 13880
subst 13871 75 1 13879 13881
subst 13862 5 0 13870 13882
subst 13862 0 118 13869 13883
mp 2180 4470 13884
intro 13885
mp 13813 13861 13886
intro 13887
dne 13888
intro 13889
intro 13890
gen 13891
gen 13892
gen 13893
gen 13894
mp 2293 13812 13895
intro 13896
mp 2277 4470 4470
intro 13898
intro 13899
mp 2279 4470 13900
intro 13901
dne 13902
mp 556 13903 4470
= 175 133
imp 13905 95
all 13906
imp 13907 95
= 508 133
imp 13909 95
imp 13908 13910
imp 13911 95
+ 13714 20
= 13913 258
imp 13914 95
all 13915
imp 13916 95
imp 13917 95
imp 13908 13918
imp 13919 95
imp 2236 13915
imp 13921 95
* 258 133
+ 13923 0
= 13924 575
imp 13925 95
imp 13733 13926
imp 13927 95
= 118 0
= 8 20
imp 13930 95
imp 13929 13931
+ 1209 8
= 13933 258
imp 13934 95
imp 574 13935
imp 13936 95
= 728 575
imp 13938 95
all 13939
imp 13940 95
+ 13923 20
= 13942 575
imp 13943 95
imp 13941 13944
imp 13945 95
* 258 8
+ 13947 0
= 13948 575
imp 13949 95
imp 13733 13950
imp 13951 95
= 133 8
imp 13953 2254
imp 13954 95
imp 13952 13955
imp 13946 13956
= 625 582
imp 13958 95
all 13959
imp 13960 95
* 575 258
+ 13962 118
= 13963 582
imp 13964 95
imp 13961 13965
imp 13966 95
= 10 582
imp 13968 95
all 13969
imp 13970 95
* 575 8
+ 13972 0
= 13973 582
imp 13974 95
imp 13971 13975
imp 13976 95
= 258 8
imp 13929 95
imp 13978 13979
imp 13980 95
imp 13977 13981
imp 13967 13982
all 13983
= 728 753
imp 13985 95
all 13986
imp 13987 95
* 582 575
+ 13989 20
= 13990 753
imp 13991 95
imp 13988 13992
imp 13993 95
= 10 753
imp 13995 95
all 13996
imp 13997 95
* 582 8
+ 13999 0
= 14000 753
imp 14001 95
imp 13998 14002
imp 14003 95
= 575 8
imp 14005 2254
imp 14006 95
imp 14004 14007
imp 13994 14008
all 14009
all 14010
= 728 786
imp 14012 95
all 14013
imp 14014 95
* 753 118
+ 14016 20
= 14017 786
imp 14018 95
imp 14015 14019
imp 14020 95
= 10 786
imp 14022 95
all 14023
imp 14024 95
* 753 8
+ 14026 0
= 14027 786
imp 14028 95
imp 14025 14029
imp 14030 95
imp 14031 2256
imp 14021 14032
all 14033
all 14034
all 14035
= 2237 1356
imp 14037 95
imp 2236 14038
imp 14039 95
= 2247 1356
imp 14041 95
imp 2245 14042
imp 14043 95
imp 14044 2256
imp 14040 14045
all 14046
all 14047
all 14048
all 14049
spec 2263 258 4470
spec 14050 133 14051
spec 14036 118 14052
spec 14011 8 14053
spec 13984 0 14054
spec 13957 20 14055
mp 13937 14056 4470
mp 13922 14057 4470
mp 13930 4470 4470
intro 14059
intro 14060
mp 13932 14058 14061
intro 14062
dne 14063
subst 13928 8 20 14064 4470
intro 14065
mp 2236 4470 4470
mp 13914 14067 4470
intro 14068
mp 13922 14066 14069
mp 2241 4470 14070
intro 14071
gen 14072
mp 13916 4470 14073
intro 14074
dne 14075
intro 14076
mp 13917 4470 4470
intro 14078
intro 14079
mp 13919 4470 14080
intro 14081
dne 14082
mp 13917 14077 14083
intro 14084
mp 13908 4470 4470
intro 14086
intro 14087
mp 13919 4470 14088
intro 14089
dne 14090
mp 13908 14085 14091
intro 14092
= 8 133
imp 13699 14094
imp 423 13920
imp 14096 95
imp 14095 14097
mp 14096 4470 4470
intro 14099
intro 14100
mp 14098 4470 14101
intro 14102
dne 14103
mp 423 14104 4470
mp 13920 14093 14105
intro 14106
mp 2270 4470 4470
intro 14108
intro 14109
mp 2272 4470 14110
intro 14111
dne 14112
mp 2270 14107 14113
intro 14114
mp 2269 4470 4470
intro 14116
intro 14117
mp 2272 4470 14118
intro 14119
dne 14120
mp 2269 14115 14121
intro 14122
mp 2273 14123 4470
mp 13912 4470 14124
intro 14125
gen 14126
mp 2275 13904 14127
intro 14128
dne 14129
intro 14130
intro 14131
intro 14132
gen 14133
gen 14134
gen 14135
gen 14136
mp 2287 13897 14137
intro 14138
= 258 199
imp 14140 95
all 14141
spec 401 133 4470
= 295 362
imp 14144 95
all 14145
imp 14146 95
= 295 624
imp 14148 95
all 14149
imp 14150 95
= 625 8
imp 14152 95
all 14153
imp 14154 95
imp 14155 308
imp 14151 14156
imp 114 308
imp 304 14158
all 14159
spec 131 57 4470
spec 14160 174 14161
spec 14157 133 14162
imp 103 299
spec 181 1 4470
spec 14164 20 14165
mp 13838 14166 13845
mp 14147 14163 14167
intro 14067
intro 14169
mp 2240 4470 14170
intro 14171
dne 14172
mp 2236 14168 14173
mp 2169 14143 14174
= 133 20
imp 2252 95
imp 14176 14177
imp 14178 95
= 625 9
imp 14180 95
all 14181
imp 14182 95
* 199 133
+ 14184 118
= 14185 575
imp 14186 95
imp 14183 14187
imp 14188 95
* 199 20
+ 14190 8
= 14191 575
imp 14192 95
imp 179 14193
imp 14194 95
= 119 258
imp 14196 95
all 14197
imp 14198 95
= 11996 118
imp 14200 95
all 14201
imp 14202 95
= 2693 8
imp 14204 95
all 14205
imp 14206 95
= 11 575
imp 14208 95
all 14209
imp 14210 95
imp 14211 4485
imp 14207 14212
spec 220 133 4470
spec 14213 20 14214
= 728 174
imp 14216 95
all 14217
imp 14218 95
* 9 118
+ 14220 20
= 14221 582
+ 64 133
= 14223 582
imp 14224 427
imp 14222 14225
imp 14219 14226
= 625 362
imp 14228 95
all 14229
imp 14230 95
* 174 8
+ 14232 118
= 14233 753
* 174 0
+ 14235 258
= 14236 753
imp 14237 210
imp 14234 14238
imp 14231 14239
all 14240
= 1380 624
imp 14242 95
all 14243
imp 14244 95
+ 4688 133
= 14246 786
= 650 786
imp 14248 210
imp 14247 14249
imp 14245 14250
all 14251
all 14252
= 632 1356
= 635 1356
imp 14255 210
imp 14254 14256
imp 630 14257
all 14258
all 14259
all 14260
= 632 1301
= 635 1301
imp 14263 210
imp 14262 14264
imp 630 14265
all 14266
all 14267
all 14268
all 14269
spec 644 575 4470
spec 14270 0 14271
spec 14261 8 14272
spec 14253 118 14273
spec 14241 20 14274
spec 14227 133 14275
mp 179 14276 4470
mp 14192 14277 4470
mp 14186 14278 4470
mp 14203 14215 14279
= 1380 174
imp 14281 95
all 14282
imp 14283 95
* 9 258
+ 14285 133
= 14286 582
+ 64 20
= 14288 582
imp 14289 14211
imp 14287 14290
imp 14284 14291
= 1327 362
imp 14293 95
all 14294
imp 14295 95
+ 14232 258
= 14297 753
+ 14235 118
= 14299 753
imp 14300 210
imp 14298 14301
imp 14296 14302
all 14303
= 3078 624
imp 14305 95
all 14306
imp 14307 95
+ 4688 575
= 14309 786
imp 14310 14249
imp 14308 14311
all 14312
all 14313
spec 14261 118 14272
spec 14314 8 14315
spec 14304 133 14316
spec 14292 20 14317
mp 14183 14318 4470
mp 14186 14319 4470
mp 14192 14320 4470
mp 14199 14280 14321
mp 14176 4470 14322
+ 14184 8
= 14185 14324
+ 0 133
= 14326 45
imp 14327 14176
+ 0 258
= 14329 16
imp 14330 13978
all 14331
spec 49 118 4470
spec 14332 8 14333
spec 14328 14184 14334
= 14286 0
= 582 0
= 14221 14288
refl 133
law 14339
subst 13747 133 20 14322 14340
refl 14191
law 14342
subst 14338 20 133 14341 14343
= 0 14221
subst 14345 14191 575 4470 14343
subst 14337 14191 14324 14344 14346
subst 14336 575 14324 14347 4470
mp 14325 14335 14348
mp 2252 14323 14349
intro 14350
intro 14351
mp 14192 4470 4470
intro 14353
intro 14354
mp 14194 4470 14355
intro 14356
dne 14357
mp 14192 14352 14358
intro 14359
mp 179 4470 4470
intro 14361
intro 14362
mp 14194 4470 14363
intro 14364
dne 14365
mp 179 14360 14366
intro 14367
= 728 8
imp 14369 95
all 14370
imp 14371 95
+ 1021 20
= 14373 582
imp 14374 95
imp 14372 14375
imp 14376 95
subst 14377 258 199 4470 4470
mp 14195 14368 14378
intro 14379
mp 14186 4470 4470
intro 14381
intro 14382
mp 14188 4470 14383
intro 14384
dne 14385
mp 14186 14380 14386
intro 14387
mp 14183 4470 4470
intro 14389
intro 14390
mp 14188 4470 14391
intro 14392
dne 14393
mp 14183 14388 14394
intro 14395
= 1380 8
imp 14397 95
all 14398
imp 14399 95
+ 12661 133
= 14401 582
imp 14402 95
imp 14400 14403
imp 14404 95
subst 14405 258 199 4470 4470
mp 14189 14396 14406
mp 14179 4470 14407
intro 14408
gen 14409
mp 14142 14175 14410
intro 14411
dne 14412
intro 14413
intro 14414
gen 14415
gen 14416
gen 14417
gen 14418
gen 14419
gen 14420
mp 2264 14139 14421
intro 14422
= 2179 133
imp 14424 95
imp 486 14425
imp 14426 95
imp 14427 95
all 14428
imp 14429 95
imp 14430 95
all 14431
imp 14432 95
imp 308 14433
spec 2191 8 4470
spec 14434 0 14435
spec 13842 0 13843
spec 103 0 4470
mp 103 14437 14438
subst 197 1 0 4470 4549
mp 197 4470 14440
intro 14441
mp 13840 14439 14442
mp 308 14436 14443
imp 13677 95
imp 13726 95
all 14446
imp 14447 95
spec 14446 0 4470
imp 2273 13726
imp 2251 13761
all 14451
imp 13823 13787
all 14453
all 14454
spec 2211 118 4470
spec 14455 20 14456
spec 14452 8 14457
spec 14450 0 14458
mp 2183 14459 4470
mp 2207 14449 14460
intro 14461
mp 14448 4470 14462
intro 14463
gen 14464
mp 2185 4470 14465
intro 14466
dne 14467
mp 14445 4470 14468
intro 14469
gen 14470
mp 2188 14444 14471
intro 14472
dne 14473
mp 2230 4470 14474
intro 14475
= 8 8
imp 197 14477
+ 65 20
= 14479 20
imp 14480 95
all 14481
imp 14482 95
imp 14483 95
imp 192 14484
imp 14485 95
imp 308 14486
imp 14487 95
imp 14478 14488
imp 14489 95
spec 2228 8 4470
refl 8
law 14492
intro 14493
mp 14478 4470 14494
imp 308 13840
spec 195 1 4470
spec 14496 0 14497
mp 308 14498 4470
= 0 8
refl 0
law 14501
subst 14500 0 1 4470 14502
mp 13839 14499 14503
intro 14504
dne 14505
intro 14506
mp 14487 14495 14507
intro 14508
mp 14490 14491 14509
intro 14510
mp 2230 4470 14511
intro 14512
mp 198 14476 14513
intro 14514
dne 14515
gen 14516
gen 14517
mp 2232 14423 14518
intro 14519
spec 14496 20 14497
= 295 174
imp 14522 95
all 14523
imp 14524 95
imp 192 308
imp 14525 14526
spec 14160 199 14161
spec 14527 20 14528
spec 14164 0 14165
mp 103 14530 14438
mp 299 14529 14531
mp 486 4470 4470
intro 14533
intro 14534
mp 2182 4470 14535
intro 14536
dne 14537
mp 486 14532 14538
mp 556 14521 14539
refl 20
law 14541
subst 2194 20 1 4470 14542
mp 13833 14540 14543
intro 14544
dne 14545
intro 14546
mp 2195 4470 14547
mp 486 4470 14538
spec 2198 8 4470
mp 2182 4470 13856
intro 14551
dne 14552
mp 2180 14550 14553
intro 14554
mp 2200 14549 14555
intro 14556
intro 14557
mp 2204 14548 14558
intro 14559
intro 14560
gen 14561
gen 14562
gen 14563
gen 14564
mp 2212 14520 14565
intro 14566
spec 401 0 4470
mp 308 14568 4470
+ 154 0
= 14570 133
imp 14571 95
imp 2269 14572
imp 14573 95
imp 14574 95
all 14575
imp 14576 95
imp 14577 95
all 14578
imp 14579 95
= 2179 258
imp 14581 95
imp 486 14582
imp 14583 95
imp 14584 95
all 14585
imp 14586 95
imp 14587 95
all 14588
imp 14589 95
subst 2214 8 199 4470 14493
= 10 174
imp 14592 95
all 14593
imp 14594 95
+ 14235 8
= 14596 133
imp 14597 95
all 14598
imp 14599 95
imp 14600 95
imp 14595 14601
imp 14602 95
imp 14603 95
all 14604
spec 379 0 4470
spec 378 20 14606
= 10 624
imp 14608 95
all 14609
imp 14610 95
+ 4688 0
= 14612 258
imp 14613 95
imp 14611 14614
imp 14615 95
imp 14616 95
all 14617
imp 14618 95
imp 14619 95
all 14620
imp 14621 95
= 10 626
imp 14623 95
all 14624
imp 14625 95
+ 631 0
= 14627 575
imp 14628 95
imp 14626 14629
imp 14630 95
imp 14631 95
all 14632
imp 14633 95
imp 14634 95
all 14635
imp 14636 95
spec 14635 0 4470
imp 649 14598
imp 14639 95
spec 14617 8 4470
mp 649 4470 4470
mp 14597 14642 4470
intro 14643
mp 14640 14641 14644
intro 14645
mp 14619 14638 14646
intro 14647
mp 14637 4470 14648
intro 14649
gen 14650
mp 14599 4470 14651
intro 14652
dne 14653
intro 14654
mp 14600 4470 4470
intro 14656
intro 14657
mp 14602 4470 14658
intro 14659
dne 14660
mp 14600 14655 14661
intro 14662
mp 14595 4470 4470
intro 14664
intro 14665
mp 14602 4470 14666
intro 14667
dne 14668
mp 14595 14663 14669
intro 14670
mp 14603 14671 4470
mp 14622 4470 14672
intro 14673
gen 14674
mp 14605 14607 14675
intro 14676
dne 14677
subst 14590 199 8 14591 14678
mp 14580 4470 14679
intro 14680
gen 14681
mp 202 14569 14682
intro 14683
dne 14684
intro 14685
gen 14686
gen 14687
mp 2192 14567 14688
intro 14689
= 317 8
imp 14691 95
all 14692
imp 14693 95
imp 198 127
imp 14694 14695
spec 2089 8 4470
spec 14696 0 14697
= 11996 133
imp 14699 95
all 14700
imp 14701 95
* 8 1356
s 14703
+ 14704 0
= 14705 264
imp 14706 95
all 14707
imp 14708 95
+ 269 14703
= 133 14710
imp 14711 95
all 14712
imp 14713 95
imp 14714 95
imp 14709 14715
imp 14716 95
imp 257 14717
imp 1454 14718
all 14719
all 14720
imp 14721 2904
imp 14722 95
imp 14723 95
imp 238 14724
imp 14725 95
imp 14726 95
all 14727
imp 14728 95
imp 14729 95
all 14730
imp 14731 95
imp 2111 14718
all 14733
all 14734
= 728 2116
imp 14736 95
all 14737
imp 14738 95
+ 2121 118
= 20 14740
imp 14741 95
all 14742
imp 14743 95
imp 14744 95
imp 14739 14745
imp 14746 95
imp 14747 95
imp 14735 14748
imp 14749 95
imp 14750 95
imp 238 14751
imp 14752 95
imp 14753 95
all 14754
imp 14755 95
imp 14756 95
all 14757
imp 14758 95
imp 14759 14694
imp 14732 14760
imp 14702 14761
= 2693 258
imp 14763 95
all 14764
imp 14765 95
* 8 1301
s 14767
+ 14768 0
= 14769 264
imp 14770 95
all 14771
imp 14772 95
+ 269 14767
= 133 14774
imp 14775 95
all 14776
imp 14777 95
imp 14778 95
imp 14773 14779
imp 14780 95
imp 257 14781
imp 1360 14782
all 14783
all 14784
= 625 1383
imp 14786 95
all 14787
imp 14788 95
+ 1388 133
= 20 14790
imp 14791 95
all 14792
imp 14793 95
imp 14794 95
imp 14789 14795
imp 14796 95
imp 14797 95
imp 14785 14798
imp 14799 95
imp 14800 95
imp 238 14801
imp 14802 95
imp 14803 95
all 14804
imp 14805 95
imp 14806 95
all 14807
imp 14808 95
imp 1454 14782
all 14810
all 14811
imp 14812 1474
imp 14813 95
imp 14814 95
imp 238 14815
imp 14816 95
imp 14817 95
all 14818
imp 14819 95
imp 14820 95
all 14821
imp 14822 95
imp 14823 2086
imp 14809 14824
imp 14766 14825
all 14826
= 2991 118
imp 14828 95
all 14829
imp 14830 95
* 8 1492
s 14832
+ 14833 0
= 14834 264
imp 14835 95
all 14836
imp 14837 95
+ 269 14832
= 133 14839
imp 14840 95
all 14841
imp 14842 95
imp 14843 95
imp 14838 14844
imp 14845 95
imp 257 14846
imp 1412 14847
all 14848
all 14849
imp 14850 1432
imp 14851 95
imp 14852 95
imp 238 14853
imp 14854 95
imp 14855 95
all 14856
imp 14857 95
imp 14858 95
all 14859
imp 14860 95
imp 974 14847
all 14862
all 14863
imp 14864 1009
imp 14865 95
imp 14866 95
imp 238 14867
imp 14868 95
imp 14869 95
all 14870
imp 14871 95
imp 14872 95
all 14873
imp 14874 95
imp 14875 2086
imp 14861 14876
imp 14831 14877
all 14878
all 14879
* 8 1269
s 14881
+ 14882 0
= 14883 264
imp 14884 95
all 14885
imp 14886 95
+ 269 14881
= 133 14888
imp 14889 95
all 14890
imp 14891 95
imp 14892 95
imp 14887 14893
imp 14894 95
imp 257 14895
imp 2111 14896
all 14897
all 14898
imp 14899 2130
imp 14900 95
imp 14901 95
imp 238 14902
imp 14903 95
imp 14904 95
all 14905
imp 14906 95
imp 14907 95
all 14908
imp 14909 95
imp 974 14896
all 14911
all 14912
imp 14913 1009
imp 14914 95
imp 14915 95
imp 238 14916
imp 14917 95
imp 14918 95
all 14919
imp 14920 95
imp 14921 95
all 14922
imp 14923 95
imp 14924 2086
imp 14910 14925
imp 138 14926
all 14927
all 14928
all 14929
spec 2159 133 4470
spec 14930 118 14931
spec 14880 20 14932
spec 14827 8 14933
spec 14762 0 14934
mp 138 14935 4470
mp 2141 14936 4470
mp 2152 14937 4470
mp 2086 14698 14938
imp 14759 308
imp 746 14782
all 14941
all 14942
imp 14943 840
imp 14944 95
imp 14945 95
imp 238 14946
imp 14947 95
imp 14948 95
all 14949
imp 14950 95
imp 14951 95
all 14952
imp 14953 95
imp 14954 308
all 14955
spec 2164 133 4470
mp 2169 14957 4470
spec 14956 20 14958
spec 14940 0 14959
mp 2152 14960 4470
mp 308 14498 14961
mp 13839 14962 14503
intro 14963
mp 198 14939 14964
intro 14965
intro 14966
intro 14967
intro 14968
gen 14969
gen 14970
gen 14971
gen 14972
gen 14973
mp 2178 14690 14974
intro 14975
imp 970 308
all 14977
imp 2162 14978
all 14979
imp 942 308
all 14981
ind 2162
imp 242 836
all 14984
all 14985
imp 14986 931
imp 14987 95
imp 14988 95
imp 238 14989
imp 14990 95
imp 14991 95
all 14992
imp 14993 95
imp 14994 95
all 14995
imp 14996 95
imp 14997 943
spec 945 8 4470
spec 14998 0 14999
mp 942 15000 4470
subst 14500 0 57 15001 14502
spec 98 57 4470
subst 308 57 0 15002 15003
intro 15004
gen 15005
mp 14982 14983 15006
= 175 1458
imp 15008 95
all 15009
imp 15010 95
imp 15011 990
all 15012
all 15013
s 626
* 15015 8
s 15016
= 728 15017
imp 15018 95
all 15019
imp 15020 95
* 0 15017
+ 15022 118
= 20 15023
imp 15024 95
all 15025
imp 15026 95
imp 15027 95
imp 15021 15028
imp 15029 95
imp 15030 95
imp 15014 15031
imp 15032 95
imp 15033 95
imp 238 15034
imp 15035 95
imp 15036 95
all 15037
imp 15038 95
imp 15039 95
all 15040
imp 15041 95
imp 2114 14748
imp 15043 95
imp 15044 95
imp 238 15045
imp 15046 95
imp 15047 95
all 15048
imp 15049 95
imp 15050 95
all 15051
imp 15052 95
* 0 133
= 8 15054
imp 15055 95
imp 15053 15056
imp 15057 95
imp 15058 95
all 15059
imp 15060 95
imp 15042 15061
imp 856 1048
all 15063
all 15064
imp 15065 959
imp 15066 95
imp 15067 95
imp 238 15068
imp 15069 95
imp 15070 95
all 15071
imp 15072 95
imp 15073 95
all 15074
imp 15075 95
imp 974 14718
all 15077
all 15078
imp 15079 1009
imp 15080 95
imp 15081 95
imp 238 15082
imp 15083 95
imp 15084 95
all 15085
imp 15086 95
imp 15087 95
all 15088
imp 15089 95
= 8 12661
imp 15091 95
imp 15090 15092
imp 15093 95
imp 15094 95
all 15095
imp 15096 95
imp 15076 15097
all 15098
spec 1031 20 4470
spec 15099 8 15100
spec 15062 0 15101
mp 970 15102 4470
mp 1022 4470 4470
intro 15104
intro 15105
mp 1024 4470 15106
intro 15107
dne 15108
subst 2214 8 1021 15109 14493
spec 315 0 4470
spec 314 118 15111
imp 15053 308
spec 15113 0 4470
mp 1020 4470 4470
intro 15115
intro 15116
mp 1024 4470 15117
intro 15118
dne 15119
mp 1020 15114 15120
mp 308 15112 15121
mp 423 15122 4470
subst 308 1021 8 15110 15123
mp 304 4470 15124
intro 15125
gen 15126
mp 1027 15103 15127
intro 15128
dne 15129
intro 15130
gen 15131
intro 15132
gen 15133
mp 14980 15007 15134
intro 15135
gen 15136
mp 2165 14976 15137
intro 15138
imp 14954 95
all 15140
imp 746 14847
all 15142
all 15143
imp 15144 840
imp 15145 95
imp 15146 95
imp 238 15147
imp 15148 95
imp 15149 95
all 15150
imp 15151 95
imp 15152 95
all 15153
imp 15154 95
imp 15155 95
all 15156
imp 15157 95
spec 898 258 4470
spec 15158 0 15159
= 13714 118
imp 15161 95
all 15162
imp 15163 95
= 13749 8
imp 15165 95
all 15166
imp 15167 95
imp 14812 2904
imp 15169 95
imp 15170 95
imp 238 15171
imp 15172 95
imp 15173 95
all 15174
imp 15175 95
imp 15176 95
all 15177
imp 15178 95
* 575 118
s 15180
+ 15181 0
= 15182 1460
imp 15183 95
all 15184
imp 15185 95
+ 1465 15180
= 20 15187
imp 15188 95
all 15189
imp 15190 95
imp 15191 95
imp 15186 15192
imp 15193 95
imp 15194 95
imp 14812 15195
imp 15196 95
imp 15197 95
imp 238 15198
imp 15199 95
imp 15200 95
all 15201
imp 15202 95
imp 15203 95
all 15204
imp 15205 95
imp 1360 14847
all 15207
all 15208
s 2682
+ 15210 0
= 15211 1383
imp 15212 95
all 15213
imp 15214 95
+ 1388 2682
= 20 15216
imp 15217 95
all 15218
imp 15219 95
imp 15220 95
imp 15215 15221
imp 15222 95
imp 15223 95
imp 15209 15224
imp 15225 95
imp 15226 95
imp 238 15227
imp 15228 95
imp 15229 95
all 15230
imp 15231 95
imp 15232 95
all 15233
imp 15234 95
imp 15209 13462
imp 15236 95
imp 15237 95
imp 238 15238
imp 15239 95
imp 15240 95
all 15241
imp 15242 95
imp 15243 95
all 15244
imp 15245 95
= 2246 0
imp 15246 15247
imp 15235 15248
imp 1412 14896
all 15250
all 15251
imp 15252 1432
imp 15253 95
imp 15254 95
imp 238 15255
imp 15256 95
imp 15257 95
all 15258
imp 15259 95
imp 15260 95
all 15261
imp 15262 95
= 728 1418
imp 15264 95
all 15265
imp 15266 95
+ 1423 118
= 20 15268
imp 15269 95
all 15270
imp 15271 95
imp 15272 95
imp 15267 15273
imp 15274 95
imp 15275 95
imp 15252 15276
imp 15277 95
imp 15278 95
imp 238 15279
imp 15280 95
imp 15281 95
all 15282
imp 15283 95
imp 15284 95
all 15285
imp 15286 95
imp 15287 110
imp 15263 15288
all 15289
imp 974 1323
all 15291
all 15292
imp 15293 1169
imp 15294 95
imp 15295 95
imp 238 15296
imp 15297 95
imp 15298 95
all 15299
imp 15300 95
imp 15301 95
all 15302
imp 15303 95
imp 15293 1009
imp 15305 95
imp 15306 95
imp 238 15307
imp 15308 95
imp 15309 95
all 15310
imp 15311 95
imp 15312 95
all 15313
imp 15314 95
imp 15315 110
imp 15304 15316
all 15317
all 15318
spec 2106 575 4470
spec 15319 133 15320
spec 15290 317 15321
spec 15249 20 15322
imp 574 14847
all 15324
all 15325
= 15211 4689
imp 15327 95
all 15328
imp 15329 95
+ 4694 2682
= 20 15331
imp 15332 95
all 15333
imp 15334 95
imp 15335 95
imp 15330 15336
imp 15337 95
imp 15338 95
imp 15326 15339
imp 15340 95
imp 15341 95
imp 238 15342
imp 15343 95
imp 15344 95
all 15345
imp 15346 95
imp 15347 95
all 15348
imp 15349 95
+ 1301 582
= 175 15351
imp 15352 95
all 15353
imp 15354 95
imp 15355 14847
all 15356
all 15357
* 582 118
s 15359
+ 15360 0
+ 786 258
s 15362
* 15363 8
s 15364
= 15361 15365
imp 15366 95
all 15367
imp 15368 95
* 0 15365
+ 15370 15359
= 20 15371
imp 15372 95
all 15373
imp 15374 95
imp 15375 95
imp 15369 15376
imp 15377 95
imp 15378 95
imp 15358 15379
imp 15380 95
imp 15381 95
imp 238 15382
imp 15383 95
imp 15384 95
all 15385
imp 15386 95
imp 15387 95
all 15388
imp 15389 95
imp 14875 15390
imp 746 14896
all 15392
all 15393
imp 15394 840
imp 15395 95
imp 15396 95
imp 238 15397
imp 15398 95
imp 15399 95
all 15400
imp 15401 95
imp 15402 95
all 15403
imp 15404 95
+ 1492 575
= 175 15406
imp 15407 95
all 15408
imp 15409 95
imp 15410 14896
all 15411
all 15412
s 14016
+ 15414 0
+ 1356 133
s 15416
* 15417 8
s 15418
= 15415 15419
imp 15420 95
all 15421
imp 15422 95
* 0 15419
+ 15424 14016
= 20 15425
imp 15426 95
all 15427
imp 15428 95
imp 15429 95
imp 15423 15430
imp 15431 95
imp 15432 95
imp 15413 15433
imp 15434 95
imp 15435 95
imp 238 15436
imp 15437 95
imp 15438 95
all 15439
imp 15440 95
imp 15441 95
all 15442
imp 15443 95
imp 15405 15444
all 15445
imp 14785 2948
imp 15447 95
imp 15448 95
imp 238 15449
imp 15450 95
imp 15451 95
all 15452
imp 15453 95
imp 15454 95
all 15455
imp 15456 95
imp 14850 15276
imp 15458 95
imp 15459 95
imp 238 15460
imp 15461 95
imp 15462 95
all 15463
imp 15464 95
imp 15465 95
all 15466
imp 15467 95
imp 746 1323
all 15469
all 15470
imp 15471 840
imp 15472 95
imp 15473 95
imp 238 15474
imp 15475 95
imp 15476 95
all 15477
imp 15478 95
imp 15479 95
all 15480
imp 15481 95
+ 1269 575
= 175 15483
imp 15484 95
all 15485
imp 15486 95
imp 15487 1323
all 15488
all 15489
+ 1301 133
s 15491
* 15492 8
s 15493
= 1073 15494
imp 15495 95
all 15496
imp 15497 95
* 0 15494
+ 15499 1071
= 20 15500
imp 15501 95
all 15502
imp 15503 95
imp 15504 95
imp 15498 15505
imp 15506 95
imp 15507 95
imp 15490 15508
imp 15509 95
imp 15510 95
imp 238 15511
imp 15512 95
imp 15513 95
all 15514
imp 15515 95
imp 15516 95
all 15517
imp 15518 95
imp 15482 15519
all 15520
all 15521
imp 15468 15522
* 8 1504
s 15524
+ 15525 0
= 15526 264
imp 15527 95
all 15528
imp 15529 95
+ 269 15524
= 133 15531
imp 15532 95
all 15533
imp 15534 95
imp 15535 95
imp 15530 15536
imp 15537 95
imp 257 15538
imp 746 15539
all 15540
all 15541
imp 15542 840
imp 15543 95
imp 15544 95
imp 238 15545
imp 15546 95
imp 15547 95
all 15548
imp 15549 95
imp 15550 95
all 15551
imp 15552 95
imp 1067 15539
all 15554
all 15555
imp 15556 1091
imp 15557 95
imp 15558 95
imp 238 15559
imp 15560 95
imp 15561 95
all 15562
imp 15563 95
imp 15564 95
all 15565
imp 15566 95
imp 15553 15567
all 15568
all 15569
imp 15405 15570
all 15571
spec 1108 575 4470
spec 15572 258 15573
spec 15523 118 15574
mp 15457 15575 4470
spec 15446 8 15576
spec 15391 0 15577
mp 14954 15578 4470
subst 15350 538 133 4470 15579
mp 15206 15323 15580
mp 15179 15581 4470
= 317 317
= 13714 2246
imp 15584 95
spec 15585 0 4470
refl 317
law 15587
mp 15583 15586 15588
intro 15589
subst 15168 317 20 15582 15590
mp 15164 4470 15591
intro 15592
gen 15593
mp 15141 15160 15594
intro 15595
dne 15596
mp 321 4470 15597
intro 15598
gen 15599
mp 137 4470 15600
intro 15601
dne 15602
intro 15603
intro 15604
intro 15605
gen 15606
gen 15607
gen 15608
gen 15609
gen 15610
mp 2160 15139 15611
intro 15612
= 625 15017
imp 15614 95
all 15615
imp 15616 95
+ 15022 133
= 20 15618
imp 15619 95
all 15620
imp 15621 95
imp 15622 95
imp 15617 15623
imp 15624 95
imp 15625 95
imp 15014 15626
imp 15627 95
imp 15628 95
imp 238 15629
imp 15630 95
imp 15631 95
all 15632
imp 15633 95
imp 15634 95
all 15635
imp 15636 95
imp 15042 110
imp 15637 15638
all 15639
all 15640
imp 2105 15641
all 15642
= 625 225
imp 15644 95
all 15645
imp 15646 95
+ 230 133
= 20 15648
imp 15649 95
all 15650
imp 15651 95
imp 15652 95
imp 15647 15653
imp 15654 95
imp 15655 95
imp 14986 15656
imp 15657 95
imp 15658 95
imp 238 15659
imp 15660 95
imp 15661 95
all 15662
imp 15663 95
imp 15664 95
all 15665
imp 15666 95
imp 14997 110
imp 15667 15668
all 15669
all 15670
ind 2105
imp 242 990
all 15673
all 15674
imp 15675 931
imp 15676 95
imp 15677 95
imp 238 15678
imp 15679 95
imp 15680 95
all 15681
imp 15682 95
imp 15683 95
all 15684
imp 15685 95
imp 15686 943
spec 945 20 4470
spec 15687 0 15688
mp 14997 15689 4470
subst 14500 0 57 15690 14502
spec 15687 8 15688
mp 15667 15692 4470
subst 2253 57 0 15691 15693
intro 15694
intro 15695
gen 15696
gen 15697
mp 15671 15672 15698
= 20 15054
imp 15700 95
imp 15053 15701
imp 15702 95
imp 15703 95
all 15704
= 175 1381
imp 15706 95
all 15707
imp 15708 95
imp 15709 1048
all 15710
all 15711
s 852
* 15713 8
s 15714
= 728 15715
imp 15716 95
all 15717
imp 15718 95
* 0 15715
+ 15720 118
= 20 15721
imp 15722 95
all 15723
imp 15724 95
imp 15725 95
imp 15719 15726
imp 15727 95
imp 15728 95
imp 15712 15729
imp 15730 95
imp 15731 95
imp 238 15732
imp 15733 95
imp 15734 95
all 15735
imp 15736 95
imp 15737 95
all 15738
imp 15739 95
imp 14721 1474
imp 15741 95
imp 15742 95
imp 238 15743
imp 15744 95
imp 15745 95
all 15746
imp 15747 95
imp 15748 95
all 15749
imp 15750 95
imp 15751 15092
imp 15752 95
imp 15753 95
all 15754
imp 15755 95
imp 15740 15756
imp 856 14718
all 15758
all 15759
imp 15760 959
imp 15761 95
imp 15762 95
imp 238 15763
imp 15764 95
imp 15765 95
all 15766
imp 15767 95
imp 15768 95
all 15769
imp 15770 95
imp 974 14782
all 15772
all 15773
imp 15774 1009
imp 15775 95
imp 15776 95
imp 238 15777
imp 15778 95
imp 15779 95
all 15780
imp 15781 95
imp 15782 95
all 15783
imp 15784 95
* 0 575
= 8 15786
imp 15787 95
imp 15785 15788
imp 15789 95
imp 15790 95
all 15791
imp 15792 95
imp 15771 15793
all 15794
spec 1031 118 4470
spec 15795 20 15796
spec 15757 8 15797
mp 15637 15798 4470
= 20 12661
imp 15800 95
imp 15751 15801
imp 15802 95
imp 15803 95
all 15804
= 625 15715
imp 15806 95
all 15807
imp 15808 95
+ 15720 133
= 20 15810
imp 15811 95
all 15812
imp 15813 95
imp 15814 95
imp 15809 15815
imp 15816 95
imp 15817 95
imp 15712 15818
imp 15819 95
imp 15820 95
imp 238 15821
imp 15822 95
imp 15823 95
all 15824
imp 15825 95
imp 15826 95
all 15827
imp 15828 95
= 175 1416
imp 15830 95
all 15831
imp 15832 95
imp 15833 14718
all 15834
all 15835
s 1458
* 15837 8
s 15838
= 728 15839
imp 15840 95
all 15841
imp 15842 95
* 0 15839
+ 15844 118
= 20 15845
imp 15846 95
all 15847
imp 15848 95
imp 15849 95
imp 15843 15850
imp 15851 95
imp 15852 95
imp 15836 15853
imp 15854 95
imp 15855 95
imp 238 15856
imp 15857 95
imp 15858 95
all 15859
imp 15860 95
imp 15861 95
all 15862
imp 15863 95
imp 14785 13462
imp 15865 95
imp 15866 95
imp 238 15867
imp 15868 95
imp 15869 95
all 15870
imp 15871 95
imp 15872 95
all 15873
imp 15874 95
imp 15875 15788
imp 15876 95
imp 15877 95
all 15878
imp 15879 95
imp 15864 15880
imp 856 14782
all 15882
all 15883
imp 15884 959
imp 15885 95
imp 15886 95
imp 238 15887
imp 15888 95
imp 15889 95
all 15890
imp 15891 95
imp 15892 95
all 15893
imp 15894 95
* 0 582
= 8 15896
imp 15897 95
imp 14875 15898
imp 15899 95
imp 15900 95
all 15901
imp 15902 95
imp 15895 15903
all 15904
spec 1031 133 4470
spec 15905 118 15906
spec 15881 8 15907
mp 15829 15908 4470
= 118 20
= 133 0
* 20 575
= 15912 0
mp 15800 4470 4470
intro 15914
intro 15915
mp 15802 4470 15916
intro 15917
dne 15918
subst 2194 20 12661 15919 14542
= 15912 15786
= 625 1460
imp 15922 95
all 15923
imp 15924 95
+ 1465 133
= 20 15926
imp 15927 95
all 15928
imp 15929 95
imp 15930 95
imp 15925 15931
imp 15932 95
imp 15933 95
imp 14721 15934
imp 15935 95
imp 15936 95
imp 238 15937
imp 15938 95
imp 15939 95
all 15940
imp 15941 95
imp 15942 95
all 15943
imp 15944 95
imp 14785 1397
imp 15946 95
imp 15947 95
imp 238 15948
imp 15949 95
imp 15950 95
all 15951
imp 15952 95
imp 15953 95
all 15954
imp 15955 95
imp 15875 2253
imp 15956 15957
imp 15468 110
imp 14861 15959
all 15960
spec 15961 8 4470
spec 15958 0 15962
= 118 259
imp 15964 95
imp 15945 15965
mp 15945 4470 4470
intro 15967
intro 15968
mp 15966 4470 15969
intro 15970
dne 15971
mp 15945 15963 15972
mp 15751 4470 4470
intro 15974
intro 15975
mp 15802 4470 15976
intro 15977
dne 15978
mp 15751 15973 15979
refl 259
law 15981
subst 15921 8 0 15980 15982
subst 15913 12661 20 15920 15983
mp 15964 4470 4470
intro 15985
intro 15986
mp 15966 4470 15987
intro 15988
dne 15989
subst 15911 259 20 15984 15990
mp 15910 4470 15991
intro 15992
gen 15993
mp 15805 15909 15994
intro 15995
dne 15996
mp 40 4470 15997
intro 15998
gen 15999
mp 15705 15799 16000
intro 16001
dne 16002
intro 16003
intro 16004
gen 16005
gen 16006
intro 16007
gen 16008
mp 15643 15699 16009
gen 16010
mp 2107 15613 16011
intro 16012
= 14570 20
imp 16014 95
all 16015
imp 16016 95
= 119 154
imp 16018 95
all 16019
imp 16020 95
= 134 152
imp 16022 95
all 16023
imp 16024 95
= 153 8
imp 16026 95
all 16027
imp 16028 95
imp 16029 698
imp 16025 16030
= 11996 20
imp 16032 95
all 16033
imp 16034 95
imp 114 12000
imp 16035 16036
all 16037
spec 131 20 4470
spec 16038 76 16039
spec 16031 8 16040
= 134 2246
imp 16042 95
all 16043
imp 16044 95
imp 308 16045
spec 338 20 4470
spec 16046 0 16047
mp 308 16048 14443
mp 16021 16041 16049
= 154 0
imp 16051 16029
spec 116 76 4470
spec 16052 8 16053
mp 2083 16054 4470
mp 16017 16050 16055
intro 16056
* 20 1
mul0 20
law 16059
= 154 317
refl 76
law 16062
subst 16061 0 1 4470 16063
subst 16051 16058 1 16060 16064
= 0 154
subst 16066 76 8 4470 16063
subst 2253 76 1 16065 16067
mp 2213 4470 16068
intro 16069
mp 198 16057 16070
mp 123 4470 16071
intro 16072
gen 16073
mp 2085 4470 16074
intro 16075
dne 16076
intro 16077
intro 16078
gen 16079
gen 16080
mp 2090 16013 16081
intro 16082
= 2081 0
* 222 1998
+ 16085 9580
= 16086 0
= 2079 0
+ 2079 1
spec 3 2079 4470
+ 2079 0
= 16089 16091
refl 16089
law 16093
subst 16092 1 1 4549 16094
= 2079 2
= 0 2079
spec 3 2078 4470
refl 2079
law 16099
subst 16097 2079 2078 16098 16100
subst 16096 2078 2079 16101 16100
subst 16088 16089 16089 16095 16102
subst 16088 16089 2079 16090 16103
+ 2078 9580
+ 2078 0
= 16105 16106
refl 16105
law 16108
subst 16107 9580 1 9591 16109
= 16086 9595
= 16085 1586
refl 16085
law 16113
subst 16112 1998 2000 4470 16114
refl 16086
law 16116
subst 16111 16085 2078 16115 16117
subst 16087 16105 2079 16110 16118
subst 16087 2079 2079 16104 16119
+ 1999 0
* 1594 16121
+ 16085 4541
= 16122 16123
spec 9614 1996 9615
spec 16124 1 16125
subst 16084 16086 2079 16120 16126
subst 7615 2000 2000 7149 7617
subst 16084 2081 2079 16127 16128
mp 2082 16083 16129
intro 16130
= 2077 0
* 222 2075
+ 16133 8693
= 16134 0
subst 16097 2079 2079 16100 16100
+ 2078 8693
= 16137 16106
refl 16137
law 16139
subst 16138 8693 1 8704 16140
= 16134 8708
= 16133 1586
refl 16133
law 16144
subst 16143 2075 2000 4470 16145
refl 16134
law 16147
subst 16142 16133 2078 16146 16148
subst 16135 16137 2079 16141 16149
subst 16135 2079 2079 16136 16150
+ 2058 0
+ 1978 16152
+ 16133 5
= 16153 16154
+ 1977 8
+ 16156 16152
+ 16133 11
= 16157 16158
all 16159
+ 16156 1576
+ 1974 20
* 222 16162
+ 16163 11
= 16161 16164
all 16165
all 16166
spec 1584 1974 4470
spec 16167 2055 16168
spec 16160 1 16169
spec 16155 1 16170
subst 16132 16134 2079 16151 16171
subst 7628 2059 2059 7768 7773
= 2077 7775
refl 1978
law 16175
subst 16174 1978 1978 16176 7773
subst 16132 2077 2077 16173 16177
subst 16132 2077 2079 16172 16178
mp 2080 16131 16179
intro 16180
= 2075 0
* 222 2073
+ 16183 8693
= 16184 0
subst 7102 2000 2000 7149 7149
+ 1999 8693
= 16187 16121
refl 16187
law 16189
subst 16188 8693 1 8704 16190
= 16184 8708
= 16183 1586
refl 16183
law 16194
subst 16193 2073 1996 4470 16195
refl 16184
law 16197
subst 16192 16183 1999 16196 16198
subst 16185 16187 2000 16191 16199
subst 16185 2000 2000 16186 16200
+ 2054 0
+ 1974 16202
+ 16183 5
= 16203 16204
+ 1973 8
+ 16206 16202
+ 16183 11
= 16207 16208
all 16209
+ 16206 1576
+ 1970 20
* 222 16212
+ 16213 11
= 16211 16214
all 16215
all 16216
spec 1584 1970 4470
spec 16217 2051 16218
spec 16210 1 16219
spec 16205 1 16220
subst 16182 16184 2000 16201 16221
+ 1974 0
= 2075 16223
refl 2075
law 16225
subst 16224 2055 2055 7753 16226
+ 0 2055
= 2075 16228
refl 1974
law 16230
subst 16229 1974 1974 16231 16226
subst 16182 2075 2075 16227 16232
subst 16182 2075 2000 16222 16233
mp 2076 16181 16234
intro 16235
= 2073 0
* 222 2071
+ 16238 8693
= 16239 0
subst 7482 1996 1996 7134 7134
+ 1995 8693
+ 1995 0
= 16242 16243
refl 16242
law 16245
subst 16244 8693 1 8704 16246
= 16239 8708
= 16238 1586
refl 16238
law 16250
subst 16249 2071 1878 4470 16251
refl 16239
law 16253
subst 16248 16238 1995 16252 16254
subst 16240 16242 1996 16247 16255
subst 16240 1996 1996 16241 16256
+ 2050 0
+ 1970 16258
+ 16238 5
= 16259 16260
+ 1969 8
+ 16262 16258
+ 16238 11
= 16263 16264
all 16265
+ 16262 1576
+ 1966 20
* 222 16268
+ 16269 11
= 16267 16270
all 16271
all 16272
spec 1584 1966 4470
spec 16273 2047 16274
spec 16266 1 16275
spec 16261 1 16276
subst 16237 16239 1996 16257 16277
+ 1970 0
= 2073 16279
refl 2073
law 16281
subst 16280 2051 2051 7738 16282
+ 0 2051
= 2073 16284
refl 1970
law 16286
subst 16285 1970 1970 16287 16282
subst 16237 2073 2073 16283 16288
subst 16237 2073 1996 16278 16289
mp 2074 16236 16290
intro 16291
= 2071 0
* 222 2069
+ 16294 8693
= 16295 0
subst 6706 1878 1878 6728 6728
+ 1877 8693
= 16298 11279
refl 16298
law 16300
subst 16299 8693 1 8704 16301
= 16295 8708
= 16294 1586
refl 16294
law 16305
subst 16304 2069 1857 4470 16306
refl 16295
law 16308
subst 16303 16294 1877 16307 16309
subst 16296 16298 1878 16302 16310
subst 16296 1878 1878 16297 16311
+ 2046 0
+ 1966 16313
+ 16294 5
= 16314 16315
+ 1965 8
+ 16317 16313
+ 16294 11
= 16318 16319
all 16320
+ 16317 1576
+ 1962 20
* 222 16323
+ 16324 11
= 16322 16325
all 16326
all 16327
spec 1584 1962 4470
spec 16328 2043 16329
spec 16321 1 16330
spec 16316 1 16331
subst 16293 16295 1878 16312 16332
+ 1966 0
= 2071 16334
refl 2071
law 16336
subst 16335 2047 2047 7723 16337
+ 0 2047
= 2071 16339
refl 1966
law 16341
subst 16340 1966 1966 16342 16337
subst 16293 2071 2071 16338 16343
subst 16293 2071 1878 16333 16344
mp 2072 16292 16345
intro 16346
= 2069 0
* 222 2067
+ 16349 8693
= 16350 0
subst 5388 1857 1857 5527 5527
+ 1856 8693
= 16353 10313
refl 16353
law 16355
subst 16354 8693 1 8704 16356
= 16350 8708
= 16349 1586
refl 16349
law 16360
subst 16359 2067 1853 4470 16361
refl 16350
law 16363
subst 16358 16349 1856 16362 16364
subst 16351 16353 1857 16357 16365
subst 16351 1857 1857 16352 16366
+ 2042 0
+ 1962 16368
+ 16349 5
= 16369 16370
+ 1961 8
+ 16372 16368
+ 16349 11
= 16373 16374
all 16375
+ 16372 1576
+ 1958 20
* 222 16378
+ 16379 11
= 16377 16380
all 16381
all 16382
spec 1584 1958 4470
spec 16383 1714 16384
spec 16376 1 16385
spec 16371 1 16386
subst 16348 16350 1857 16367 16387
+ 1962 0
= 2069 16389
refl 2069
law 16391
subst 16390 2043 2043 7708 16392
+ 0 2043
= 2069 16394
refl 1962
law 16396
subst 16395 1962 1962 16397 16392
subst 16348 2069 2069 16393 16398
subst 16348 2069 1857 16388 16399
mp 2070 16347 16400
intro 16401
= 2067 0
* 222 2065
+ 16404 8693
= 16405 0
subst 5896 1853 1853 5512 5512
+ 1852 8693
= 16408 10370
refl 16408
law 16410
subst 16409 8693 1 8704 16411
= 16405 8708
= 16404 1586
refl 16404
law 16415
subst 16414 2065 1758 4470 16416
refl 16405
law 16418
subst 16413 16404 1852 16417 16419
subst 16406 16408 1853 16412 16420
subst 16406 1853 1853 16407 16421
+ 1713 0
+ 1958 16423
+ 16404 5
= 16424 16425
+ 1957 8
+ 16427 16423
+ 16404 11
= 16428 16429
all 16430
+ 16427 1576
+ 1692 20
* 222 16433
+ 16434 11
= 16432 16435
all 16436
all 16437
spec 1584 1692 4470
spec 16438 1648 16439
spec 16431 1 16440
spec 16426 1 16441
subst 16403 16405 1853 16422 16442
+ 1958 0
= 2067 16444
refl 2067
law 16446
subst 16445 1714 1714 7693 16447
+ 0 1714
= 2067 16449
refl 1958
law 16451
subst 16450 1958 1958 16452 16447
subst 16403 2067 2067 16448 16453
subst 16403 2067 1853 16443 16454
mp 2068 16402 16455
intro 16456
= 2065 0
* 222 2063
+ 16459 8693
= 16460 0
subst 6065 1758 1758 5497 5497
+ 1757 8693
= 16463 8619
refl 16463
law 16465
subst 16464 8693 1 8704 16466
= 16460 8708
= 16459 1586
refl 16459
law 16470
subst 16469 2063 1670 4470 16471
refl 16460
law 16473
subst 16468 16459 1757 16472 16474
subst 16461 16463 1758 16467 16475
subst 16461 1758 1758 16462 16476
+ 1647 0
+ 1692 16478
+ 16459 5
= 16479 16480
+ 1691 8
+ 16482 16478
+ 16459 11
= 16483 16484
all 16485
+ 16482 1576
+ 1637 20
* 222 16488
+ 16489 11
= 16487 16490
all 16491
all 16492
spec 1584 1637 4470
spec 16493 1615 16494
spec 16486 1 16495
spec 16481 1 16496
subst 16458 16460 1758 16477 16497
+ 1692 0
= 2065 16499
refl 2065
law 16501
subst 16500 1648 1648 4926 16502
+ 0 1648
= 2065 16504
subst 16505 1692 1692 11133 16502
subst 16458 2065 2065 16503 16506
subst 16458 2065 1758 16498 16507
mp 2066 16457 16508
intro 16509
= 2063 0
* 222 2061
+ 16512 8693
= 16513 0
subst 6235 1670 1670 5482 5482
+ 1669 8693
= 16516 8719
refl 16516
law 16518
subst 16517 8693 1 8704 16519
= 16513 8708
= 16512 1586
refl 16512
law 16523
subst 16522 2061 1626 4470 16524
refl 16513
law 16526
subst 16521 16512 1669 16525 16527
subst 16514 16516 1670 16520 16528
subst 16514 1670 1670 16515 16529
+ 1637 11634
+ 16512 5
= 16531 16532
+ 10689 11634
+ 16512 11
= 16534 16535
all 16536
spec 10700 1598 10701
spec 16537 1 16538
spec 16533 1 16539
subst 16511 16513 1670 16530 16540
= 2063 7186
refl 2063
law 16543
subst 16542 1615 1615 4911 16544
+ 0 1615
= 2063 16546
subst 16547 1637 1637 7204 16544
subst 16511 2063 2063 16545 16548
subst 16511 2063 1670 16541 16549
mp 2064 16510 16550
intro 16551
= 2061 0
* 222 1597
+ 16554 1592
= 16555 0
+ 1614 222
= 16557 0
* 222 1602
+ 16559 1
= 16560 0
subst 6366 1626 1626 5467 5467
= 1626 8778
subst 16563 1 1 4549 5467
= 16560 2
= 16559 1586
refl 16559
law 16567
subst 16566 1602 1604 4470 16568
refl 16560
law 16570
subst 16565 16559 1625 16569 16571
subst 16561 1626 1626 16564 16572
subst 16561 1626 1626 16562 16573
spec 1590 1598 4470
subst 16558 16560 1626 16574 16575
+ 1614 1592
= 16577 11634
refl 16577
law 16579
subst 16578 1592 222 9264 16580
= 16555 9268
= 16554 1586
refl 16554
law 16584
subst 16583 1597 1598 4470 16585
refl 16555
law 16587
subst 16582 16554 1614 16586 16588
subst 16556 16577 16557 16581 16589
subst 16556 16557 1626 16576 16590
+ 1609 8896
+ 16554 295
= 16592 16593
+ 10744 8896
+ 16554 11
= 16595 16596
all 16597
spec 10755 57 10756
spec 16598 57 16599
spec 16594 57 16600
subst 16553 16555 1626 16591 16601
= 2061 10761
refl 2061
law 16604
subst 16603 1598 1598 4604 16605
= 2061 6672
subst 16607 1609 1609 4792 16605
subst 16553 2061 2061 16606 16608
subst 16553 2061 1626 16602 16609
mp 2062 16552 16610
intro 16611
= 2057 0
* 222 2053
+ 16614 9580
= 16615 0
= 0 2059
spec 3 2058 4470
subst 16617 2059 2058 16618 7768
subst 7637 2058 2059 16619 7768
subst 7629 7630 7630 7636 16620
subst 7629 7630 2059 7631 16621
+ 2058 9580
= 16623 16152
refl 16623
law 16625
subst 16624 9580 1 9591 16626
= 16615 9595
= 16614 1586
refl 16614
law 16630
subst 16629 2053 2055 4470 16631
refl 16615
law 16633
subst 16628 16614 2058 16632 16634
subst 16616 16623 2059 16627 16635
subst 16616 2059 2059 16622 16636
* 1594 16202
+ 16614 4541
= 16638 16639
spec 9614 2051 9615
spec 16640 1 16641
subst 16613 16615 2059 16637 16642
subst 7639 2055 2055 7753 7758
subst 16613 2057 2059 16643 16644
mp 2060 16612 16645
intro 16646
= 2053 0
* 222 2049
+ 16649 9580
= 16650 0
= 0 2055
spec 3 2054 4470
subst 16652 2055 2054 16653 7753
subst 7648 2054 2055 16654 7753
subst 7640 7641 7641 7647 16655
subst 7640 7641 2055 7642 16656
+ 2054 9580
= 16658 16202
refl 16658
law 16660
subst 16659 9580 1 9591 16661
= 16650 9595
= 16649 1586
refl 16649
law 16665
subst 16664 2049 2051 4470 16666
refl 16650
law 16668
subst 16663 16649 2054 16667 16669
subst 16651 16658 2055 16662 16670
subst 16651 2055 2055 16657 16671
* 1594 16258
+ 16649 4541
= 16673 16674
spec 9614 2047 9615
spec 16675 1 16676
subst 16648 16650 2055 16672 16677
subst 7650 2051 2051 7738 7743
subst 16648 2053 2055 16678 16679
mp 2056 16647 16680
intro 16681
= 2049 0
* 222 2045
+ 16684 9580
= 16685 0
= 0 2051
spec 3 2050 4470
subst 16687 2051 2050 16688 7738
subst 7659 2050 2051 16689 7738
subst 7651 7652 7652 7658 16690
subst 7651 7652 2051 7653 16691
+ 2050 9580
= 16693 16258
refl 16693
law 16695
subst 16694 9580 1 9591 16696
= 16685 9595
= 16684 1586
refl 16684
law 16700
subst 16699 2045 2047 4470 16701
refl 16685
law 16703
subst 16698 16684 2050 16702 16704
subst 16686 16693 2051 16697 16705
subst 16686 2051 2051 16692 16706
* 1594 16313
+ 16684 4541
= 16708 16709
spec 9614 2043 9615
spec 16710 1 16711
subst 16683 16685 2051 16707 16712
subst 7661 2047 2047 7723 7728
subst 16683 2049 2051 16713 16714
mp 2052 16682 16715
intro 16716
= 2045 0
* 222 2041
+ 16719 9580
= 16720 0
= 0 2047
spec 3 2046 4470
subst 16722 2047 2046 16723 7723
subst 7670 2046 2047 16724 7723
subst 7662 7663 7663 7669 16725
subst 7662 7663 2047 7664 16726
+ 2046 9580
= 16728 16313
refl 16728
law 16730
subst 16729 9580 1 9591 16731
= 16720 9595
= 16719 1586
refl 16719
law 16735
subst 16734 2041 2043 4470 16736
refl 16720
law 16738
subst 16733 16719 2046 16737 16739
subst 16721 16728 2047 16732 16740
subst 16721 2047 2047 16727 16741
* 1594 16368
+ 16719 4541
= 16743 16744
spec 9614 1714 9615
spec 16745 1 16746
subst 16718 16720 2047 16742 16747
subst 7672 2043 2043 7708 7713
subst 16718 2045 2047 16748 16749
mp 2048 16717 16750
intro 16751
= 2041 0
* 222 1817
+ 16754 9580
= 16755 0
= 0 2043
spec 3 2042 4470
subst 16757 2043 2042 16758 7708
subst 7681 2042 2043 16759 7708
subst 7673 7674 7674 7680 16760
subst 7673 7674 2043 7675 16761
+ 2042 9580
= 16763 16368
refl 16763
law 16765
subst 16764 9580 1 9591 16766
= 16755 9595
= 16754 1586
refl 16754
law 16770
subst 16769 1817 1714 4470 16771
refl 16755
law 16773
subst 16768 16754 2042 16772 16774
subst 16756 16763 2043 16767 16775
subst 16756 2043 2043 16762 16776
* 1594 16423
+ 16754 4541
= 16778 16779
spec 9614 1648 9615
spec 16780 1 16781
subst 16753 16755 2043 16777 16782
subst 7683 1714 1714 7693 7698
subst 16753 2041 2043 16783 16784
mp 2044 16752 16785
intro 16786
imp 442 95
spec 2012 0 4470
spec 2011 8 16789
* 8 118
s 16791
+ 16792 0
= 16793 16791
imp 16794 95
all 16795
imp 16796 95
spec 187 12758 4470
* 20 118
+ 16799 0
= 16800 16791
imp 16801 95
all 16802
imp 16803 95
= 16793 16799
imp 16805 95
all 16806
imp 16807 95
* 20 133
s 16809
+ 16810 0
* 118 133
= 16811 16812
imp 16813 95
all 16814
imp 16815 95
+ 16812 0
= 16817 8
imp 16818 95
all 16819
imp 16820 95
= 16811 8
imp 16822 95
all 16823
imp 16824 95
imp 16821 16825
imp 16816 16826
= 862 20
imp 16828 95
all 16829
imp 16830 95
= 862 8
imp 16832 95
all 16833
imp 16834 95
imp 114 16835
imp 16831 16836
all 16837
* 8 20
s 12758
spec 131 16840 4470
spec 16838 16839 16841
spec 16827 12758 16842
= 119 118
imp 16844 95
all 16845
imp 16846 95
= 16811 154
imp 16848 95
all 16849
imp 16850 95
imp 698 16851
imp 423 16852
imp 803 16853
= 728 133
imp 16855 95
all 16856
imp 16857 95
s 412
+ 16859 0
= 16860 2246
imp 16861 95
all 16862
imp 16863 95
imp 114 16864
imp 304 16865
imp 16858 16866
all 16867
spec 2029 0 4470
spec 2028 8 16869
spec 16868 20 16870
spec 16854 20 16871
mp 442 16872 4470
mp 556 16873 4470
spec 98 20 4470
mp 16847 16874 16875
mp 16808 16843 16876
= 2031 16791
imp 16878 95
all 16879
imp 16880 95
= 16800 412
imp 16882 95
all 16883
imp 16884 95
= 16817 1209
imp 16886 95
all 16887
imp 16888 95
= 13701 8
imp 16890 95
all 16891
imp 16892 95
imp 16893 16821
imp 16889 16894
* 133 258
+ 16896 0
= 16897 20
imp 16898 95
all 16899
imp 16900 95
= 16897 8
imp 16902 95
all 16903
imp 16904 95
imp 114 16905
imp 16901 16906
all 16907
spec 131 16839 4470
spec 16908 75 16909
spec 16895 12758 16910
= 16839 75
= 16799 0
imp 16913 16821
spec 116 16839 4470
spec 16914 75 16915
= 0 412
= 317 1021
spec 72 20 4470
spec 16918 8 16919
subst 16917 75 16839 16920 13877
mp 16912 16916 16921
mp 16885 16911 16922
= 14570 16791
imp 16924 95
all 16925
imp 16926 95
= 13701 152
imp 16928 95
all 16929
imp 16930 95
imp 16029 16893
imp 16931 16932
= 13924 20
imp 16934 95
all 16935
imp 16936 95
= 13924 8
imp 16938 95
all 16939
imp 16940 95
imp 114 16941
imp 16937 16942
all 16943
spec 131 75 4470
spec 16944 76 16945
spec 16933 12758 16946
mp 2035 16947 4470
= 76 12758
spec 16052 12758 16053
spec 16918 0 16919
mp 16949 16950 16951
mp 16927 16948 16952
mp 16881 16923 16953
mp 16804 16877 16954
mp 16797 16798 16955
intro 16956
mp 16788 16790 16957
intro 16958
intro 16959
gen 16960
gen 16961
gen 16962
mp 2040 16787 16963
intro 16964
* 624 20
+ 16966 0
= 16967 154
imp 16968 95
all 16969
imp 16970 95
= 2019 16966
imp 16972 95
all 16973
imp 16974 95
* 626 118
= 1073 16976
imp 16977 95
all 16978
imp 16979 95
+ 16976 0
= 16981 8
imp 16982 95
all 16983
imp 16984 95
= 1073 8
imp 16986 95
all 16987
imp 16988 95
imp 16985 16989
imp 16980 16990
+ 1119 0
= 16992 20
imp 16993 95
all 16994
imp 16995 95
= 16992 8
imp 16997 95
all 16998
imp 16999 95
imp 114 17000
imp 16996 17001
all 17002
s 154
spec 131 17004 4470
spec 17003 4688 17005
spec 16991 76 17006
+ 152 57
+ 17008 0
= 17009 16966
imp 17010 95
all 17011
imp 17012 95
= 2019 17008
imp 17014 95
all 17015
imp 17016 95
+ 1071 57
= 1073 17018
imp 17019 95
all 17020
imp 17021 95
+ 17018 0
= 17023 8
imp 17024 95
all 17025
imp 17026 95
imp 17027 16989
imp 17022 17028
+ 154 57
spec 17003 17030 17005
spec 17029 4688 17031
= 17004 17030
= 2018 0
imp 17034 16989
spec 116 17004 4470
spec 17035 17030 17036
+ 57 16791
= 0 17008
= 17008 0
+ 16791 57
+ 16809 0
+ 0 16809
= 17042 17043
spec 18 16791 4470
spec 17044 57 17045
= 17008 1570
= 13714 15054
spec 72 118 4470
spec 17048 8 17049
refl 17030
law 17051
subst 17047 154 16791 17050 17052
subst 17040 17041 17038 17046 17053
subst 17039 17030 17038 17054 17052
+ 16809 57
= 0 17056
= 17056 0
+ 16791 1
s 17059
+ 16809 1
s 17061
= 17062 199
add0 16791
law 17064
refl 17060
law 17066
subst 17063 17059 16791 17065 17067
addS 16791 1
law 17069
subst 17058 17060 16792 17068 17070
refl 17041
law 17072
subst 17057 17041 16792 17071 17073
= 2018 199
refl 17004
law 17076
subst 17075 154 16791 17050 17077
subst 17034 16792 17041 17074 17078
subst 17034 17041 17038 17046 17079
subst 17034 17038 17030 17055 17080
mp 17033 17037 17081
mp 17017 17032 17082
+ 152 20
+ 17084 0
= 17085 16966
imp 17086 95
all 17087
imp 17088 95
= 17009 17084
imp 17090 95
all 17091
imp 17092 95
+ 1071 118
= 17023 17094
imp 17095 95
all 17096
imp 17097 95
+ 17094 0
= 17099 8
imp 17100 95
all 17101
imp 17102 95
imp 17103 17027
imp 17098 17104
+ 1118 57
+ 17106 0
= 17107 20
imp 17108 95
all 17109
imp 17110 95
= 17107 8
imp 17112 95
all 17113
imp 17114 95
imp 114 17115
imp 17111 17116
all 17117
+ 154 8
spec 131 17030 4470
spec 17118 17119 17120
spec 17105 4688 17121
= 153 152
imp 17123 95
all 17124
imp 17125 95
+ 1071 0
= 17127 1071
imp 17128 95
all 17129
imp 17130 95
+ 1071 8
= 17023 17132
imp 17133 95
all 17134
imp 17135 95
imp 308 17136
imp 17131 17137
+ 1118 0
= 17139 1118
imp 17140 95
all 17141
imp 17142 95
+ 1118 20
+ 17144 0
+ 1118 8
= 17145 17146
imp 17147 95
all 17148
imp 17149 95
imp 114 17150
imp 17143 17151
all 17152
+ 11982 0
= 17154 118
imp 17155 95
all 17156
imp 17157 95
+ 11982 20
+ 17159 0
= 17160 141
imp 17161 95
all 17162
imp 17163 95
imp 114 17164
imp 17158 17165
all 17166
all 17167
spec 150 154 4470
spec 17168 154 17169
spec 17153 57 17170
spec 17138 8 17171
spec 98 154 4470
mp 17126 17172 17173
mp 304 17174 4470
mp 17093 17122 17175
= 17119 4688
= 17084 0
imp 17178 17103
spec 116 17119 4470
spec 17179 4688 17180
+ 8 16791
= 0 16966
= 16966 0
+ 57 118
* 17185 8
+ 57 133
* 17187 20
= 17188 0
+ 224 154
+ 12721 152
= 17191 0
+ 8 154
+ 20 152
= 17194 28
refl 17193
law 17196
subst 17195 154 16791 17050 17197
+ 0 152
= 17191 17199
refl 17190
law 17201
subst 17200 224 8 12735 17202
subst 17192 17193 17182 17198 17203
* 17187 0
+ 61 13714
= 17205 17206
spec 12621 118 12622
spec 17207 8 17208
subst 17189 17190 17182 17204 17209
= 16966 12758
= 624 0
+ 118 57
= 134 14326
spec 18 118 4470
spec 17214 57 17215
+ 133 57
= 0 17217
= 17217 0
+ 118 1
s 17220
+ 133 1
s 17222
= 17223 199
add0 118
law 17225
refl 17221
law 17227
subst 17224 17220 118 17226 17228
addS 118 1
law 17230
subst 17219 17221 362 17229 17231
refl 17213
law 17233
subst 17218 17213 362 17232 17234
subst 17212 17213 17185 17216 17235
refl 4688
law 17237
subst 17211 362 17185 17236 17238
subst 17184 17186 17182 17210 17239
subst 17183 4688 17182 17240 17238
+ 16791 8
spec 17044 8 17045
= 17084 45
refl 17119
law 17245
subst 17244 154 16791 17050 17246
subst 17178 17242 17182 17243 17247
subst 17178 17182 4688 17241 17248
mp 17177 17181 17249
mp 17089 17176 17250
mp 17013 17083 17251
mp 16975 17007 17252
= 1380 133
imp 17254 95
all 17255
imp 17256 95
= 16981 2246
imp 17258 95
all 17259
imp 17260 95
imp 127 17261
imp 17257 17262
= 1327 258
imp 17264 95
all 17265
imp 17266 95
* 852 20
+ 17268 0
= 17269 13947
imp 17270 95
all 17271
imp 17272 95
imp 114 17273
imp 17267 17274
all 17275
= 3078 118
imp 17277 95
all 17278
imp 17279 95
* 1458 20
+ 17281 0
= 17282 154
imp 17283 95
all 17284
imp 17285 95
imp 114 17286
imp 17280 17287
all 17288
all 17289
spec 163 362 4470
spec 17290 20 17291
spec 17276 8 17292
spec 17263 0 17293
mp 2017 17294 4470
mp 114 17295 4470
mp 16971 17253 17296
intro 17297
intro 17298
intro 17299
gen 17300
gen 17301
gen 17302
gen 17303
mp 2030 16965 17304
intro 17305
imp 210 95
spec 622 0 4470
spec 621 8 17308
mp 17307 17309 4470
mp 192 4470 17310
intro 17311
dne 17312
intro 17313
gen 17314
gen 17315
mp 2013 17306 17316
intro 17317
* 1878 57
* 222 17319
* 1878 1
+ 17320 17321
= 17322 0
spec 3 1995 4470
subst 7482 1996 1995 17324 7134
subst 7121 1995 1996 17325 7134
subst 7113 7114 7114 7120 17326
subst 7113 7114 1996 7115 17327
+ 1995 17321
= 17329 16243
spec 52 1878 4470
refl 17329
law 17332
subst 17330 17321 1 17331 17333
+ 0 17321
= 17322 17335
= 17320 1586
spec 59 1878 4470
refl 17320
law 17339
subst 17337 17319 1878 17338 17340
refl 17322
law 17342
subst 17336 17320 1995 17341 17343
subst 17323 17329 1996 17334 17344
subst 17323 1996 1996 17328 17345
* 1878 8896
+ 17320 7484
= 17347 17348
* 1878 1768
* 1878 8
* 222 17351
+ 17352 7484
= 17350 17353
all 17354
spec 1774 1878 4470
spec 17355 57 17356
spec 17349 1 17357
subst 7481 17322 1996 17346 17358
subst 7485 1594 1594 4777 7487
subst 7481 2008 1996 17359 17360
mp 2009 17318 17361
intro 17362
* 1996 57
* 222 17364
* 1996 1
+ 17365 17366
= 17367 0
spec 3 1999 4470
subst 7102 2000 1999 17369 7149
subst 7110 1999 2000 17370 7149
subst 7101 7103 7103 7109 17371
subst 7101 7103 2000 7104 17372
+ 1999 17366
= 17374 16121
spec 52 1996 4470
refl 17374
law 17377
subst 17375 17366 1 17376 17378
+ 0 17366
= 17367 17380
= 17365 1586
spec 59 1996 4470
refl 17365
law 17384
subst 17382 17364 1996 17383 17385
refl 17367
law 17387
subst 17381 17365 1999 17386 17388
subst 17368 17374 2000 17379 17389
subst 17368 2000 2000 17373 17390
* 1996 8896
+ 17365 7314
= 17392 17393
* 1996 1768
* 1996 8
* 222 17396
+ 17397 7314
= 17395 17398
all 17399
spec 1774 1996 4470
spec 17400 57 17401
spec 17394 1 17402
subst 7313 17367 2000 17391 17403
subst 7315 1594 1594 4777 7317
subst 7313 2006 2000 17404 17405
mp 2007 17363 17406
intro 17407
= 2004 0
* 222 1813
+ 17410 4591
= 17411 0
+ 1625 1594
= 17413 0
= 2002 5435
refl 2002
law 17416
subst 17415 1594 1594 4777 17417
= 17413 8922
spec 3 1625 4470
subst 6366 1626 1625 17420 5467
refl 17413
law 17422
subst 17419 1625 1626 17421 17423
subst 17414 2002 2002 17418 17424
subst 17414 2002 1637 4470 17425
+ 1625 4591
= 17427 8778
refl 17427
law 17429
subst 17428 4591 1594 4592 17430
= 17411 9646
= 17410 1586
refl 17410
law 17434
subst 17433 1813 1604 4470 17435
refl 17411
law 17437
subst 17432 17410 1625 17436 17438
subst 17412 17427 17413 17431 17439
subst 17412 17413 1637 17426 17440
* 1594 8837
+ 17410 4541
= 17442 17443
spec 9614 1594 9615
spec 17444 57 17445
subst 17409 17411 1637 17441 17446
subst 7193 1609 1609 4792 7195
subst 17409 2004 1637 17447 17448
mp 2005 17408 17449
intro 17450
= 2002 0
* 222 1608
+ 17453 8693
= 17454 0
= 17454 8708
= 17453 1586
refl 17453
law 17458
subst 17457 1608 1609 4470 17459
refl 17454
law 17461
subst 17456 17453 1636 17460 17462
subst 17455 11176 1637 11180 17463
subst 17455 1637 1637 11175 17464
+ 1626 8896
+ 17453 5
= 17466 17467
+ 11099 8896
+ 17453 11
= 17469 17470
all 17471
spec 11110 57 11111
spec 17472 1 17473
spec 17468 1 17474
subst 17452 17454 1637 17465 17475
= 2002 8922
subst 17477 1626 1626 5467 17417
subst 17452 2002 2002 17418 17478
subst 17452 2002 1637 17476 17479
mp 2003 17451 17480
intro 17481
= 1998 0
* 222 1994
+ 17484 9580
= 17485 0
+ 1999 9580
= 17487 16121
refl 17487
law 17489
subst 17488 9580 1 9591 17490
= 17485 9595
= 17484 1586
refl 17484
law 17494
subst 17493 1994 1996 4470 17495
refl 17485
law 17497
subst 17492 17484 1999 17496 17498
subst 17486 17487 2000 17491 17499
subst 17486 2000 2000 17373 17500
* 1594 16243
+ 17484 4541
= 17502 17503
spec 9614 1878 9615
spec 17504 1 17505
subst 17483 17485 2000 17501 17506
subst 7112 1996 1996 7134 7139
subst 17483 1998 2000 17507 17508
mp 2001 17482 17509
intro 17510
= 1994 0
* 222 1876
+ 17513 9580
= 17514 0
+ 1995 9580
= 17516 16243
refl 17516
law 17518
subst 17517 9580 1 9591 17519
= 17514 9595
= 17513 1586
refl 17513
law 17523
subst 17522 1876 1878 4470 17524
refl 17514
law 17526
subst 17521 17513 1995 17525 17527
subst 17515 17516 1996 17520 17528
subst 17515 1996 1996 17328 17529
* 1594 11279
+ 17513 4541
= 17531 17532
spec 9614 1857 9615
spec 17533 1 17534
subst 17512 17514 1996 17530 17535
subst 7123 1878 1878 6728 7125
subst 17512 1994 1996 17536 17537
mp 1997 17511 17538
intro 17539
= 1992 0
* 222 1990
* 1609 1
+ 17542 17543
= 17544 0
= 1978 0
+ 1978 1
spec 3 1978 4470
= 17547 7627
refl 17547
law 17550
subst 17549 1 1 4549 17551
= 1978 2
= 0 1978
spec 3 1977 4470
subst 17554 1978 1977 17555 16176
subst 17553 1977 1978 17556 16176
subst 17546 17547 17547 17552 17557
subst 17546 17547 1978 17548 17558
+ 1977 17543
+ 1977 0
= 17560 17561
spec 52 1609 4470
refl 17560
law 17564
subst 17562 17543 1 17563 17565
+ 0 17543
= 17544 17567
= 17542 1586
refl 17542
law 17570
subst 17569 1990 1974 4470 17571
refl 17544
law 17573
subst 17568 17542 1977 17572 17574
subst 17545 17560 1978 17566 17575
subst 17545 1978 1978 17559 17576
* 1609 11279
+ 17542 5155
= 17578 17579
* 1609 1768
* 1609 8
* 222 17582
+ 17583 5155
= 17581 17584
all 17585
spec 1774 1609 4470
spec 17586 1857 17587
spec 17580 1 17588
subst 17541 17544 1978 17577 17589
subst 7045 1878 1878 6728 7047
subst 17541 1992 1978 17590 17591
mp 1993 17540 17592
intro 17593
= 1990 0
* 222 1988
+ 17596 17543
= 17597 0
= 1974 0
+ 1974 1
spec 3 1974 4470
= 17600 16223
refl 17600
law 17603
subst 17602 1 1 4549 17604
= 1974 2
= 0 1974
spec 3 1973 4470
subst 17607 1974 1973 17608 16231
subst 17606 1973 1974 17609 16231
subst 17599 17600 17600 17605 17610
subst 17599 17600 1974 17601 17611
+ 1973 17543
+ 1973 0
= 17613 17614
refl 17613
law 17616
subst 17615 17543 1 17563 17617
= 17597 17567
= 17596 1586
refl 17596
law 17621
subst 17620 1988 1970 4470 17622
refl 17597
law 17624
subst 17619 17596 1973 17623 17625
subst 17598 17613 1974 17618 17626
subst 17598 1974 1974 17612 17627
* 1609 10313
+ 17596 5155
= 17629 17630
spec 17586 1853 17587
spec 17631 1 17632
subst 17595 17597 1974 17628 17633
= 1990 5155
refl 1990
law 17636
subst 17635 1857 1857 5527 17637
subst 17595 1990 1974 17634 17638
mp 1991 17594 17639
intro 17640
= 1988 0
* 222 1986
+ 17643 17543
= 17644 0
= 1970 0
+ 1970 1
spec 3 1970 4470
= 17647 16279
refl 17647
law 17650
subst 17649 1 1 4549 17651
= 1970 2
= 0 1970
spec 3 1969 4470
subst 17654 1970 1969 17655 16287
subst 17653 1969 1970 17656 16287
subst 17646 17647 17647 17652 17657
subst 17646 17647 1970 17648 17658
+ 1969 17543
+ 1969 0
= 17660 17661
refl 17660
law 17663
subst 17662 17543 1 17563 17664
= 17644 17567
= 17643 1586
refl 17643
law 17668
subst 17667 1986 1966 4470 17669
refl 17644
law 17671
subst 17666 17643 1969 17670 17672
subst 17645 17660 1970 17665 17673
subst 17645 1970 1970 17659 17674
* 1609 10370
+ 17643 5155
= 17676 17677
spec 17586 1758 17587
spec 17678 1 17679
subst 17642 17644 1970 17675 17680
= 1988 5155
refl 1988
law 17683
subst 17682 1853 1853 5512 17684
subst 17642 1988 1970 17681 17685
mp 1989 17641 17686
intro 17687
= 1986 0
* 222 1984
+ 17690 17543
= 17691 0
= 1966 0
+ 1966 1
spec 3 1966 4470
= 17694 16334
refl 17694
law 17697
subst 17696 1 1 4549 17698
= 1966 2
= 0 1966
spec 3 1965 4470
subst 17701 1966 1965 17702 16342
subst 17700 1965 1966 17703 16342
subst 17693 17694 17694 17699 17704
subst 17693 17694 1966 17695 17705
+ 1965 17543
+ 1965 0
= 17707 17708
refl 17707
law 17710
subst 17709 17543 1 17563 17711
= 17691 17567
= 17690 1586
refl 17690
law 17715
subst 17714 1984 1962 4470 17716
refl 17691
law 17718
subst 17713 17690 1965 17717 17719
subst 17692 17707 1966 17712 17720
subst 17692 1966 1966 17706 17721
* 1609 8619
+ 17690 5155
= 17723 17724
spec 17586 1670 17587
spec 17725 1 17726
subst 17689 17691 1966 17722 17727
= 1986 5155
refl 1986
law 17730
subst 17729 1758 1758 5497 17731
subst 17689 1986 1966 17728 17732
mp 1987 17688 17733
intro 17734
= 1984 0
* 222 1982
+ 17737 17543
= 17738 0
= 1962 0
+ 1962 1
spec 3 1962 4470
= 17741 16389
refl 17741
law 17744
subst 17743 1 1 4549 17745
= 1962 2
= 0 1962
spec 3 1961 4470
subst 17748 1962 1961 17749 16397
subst 17747 1961 1962 17750 16397
subst 17740 17741 17741 17746 17751
subst 17740 17741 1962 17742 17752
+ 1961 17543
+ 1961 0
= 17754 17755
refl 17754
law 17757
subst 17756 17543 1 17563 17758
= 17738 17567
= 17737 1586
refl 17737
law 17762
subst 17761 1982 1958 4470 17763
refl 17738
law 17765
subst 17760 17737 1961 17764 17766
subst 17739 17754 1962 17759 17767
subst 17739 1962 1962 17753 17768
* 1609 8719
+ 17737 5155
= 17770 17771
spec 17586 1626 17587
spec 17772 1 17773
subst 17736 17738 1962 17769 17774
= 1984 5155
refl 1984
law 17777
subst 17776 1670 1670 5482 17778
subst 17736 1984 1962 17775 17779
mp 1985 17735 17780
intro 17781
= 1982 0
* 222 1980
+ 17784 17543
= 17785 0
= 1958 0
+ 1958 1
spec 3 1958 4470
= 17788 16444
refl 17788
law 17791
subst 17790 1 1 4549 17792
= 1958 2
= 0 1958
spec 3 1957 4470
subst 17795 1958 1957 17796 16452
subst 17794 1957 1958 17797 16452
subst 17787 17788 17788 17793 17798
subst 17787 17788 1958 17789 17799
+ 1957 17543
= 17801 11081
refl 17801
law 17803
subst 17802 17543 1 17563 17804
= 17785 17567
= 17784 1586
refl 17784
law 17808
subst 17807 1980 1692 4470 17809
refl 17785
law 17811
subst 17806 17784 1957 17810 17812
subst 17786 17801 1958 17805 17813
subst 17786 1958 1958 17800 17814
* 1609 8778
+ 17784 5155
= 17816 17817
spec 17586 1604 17587
spec 17818 1 17819
subst 17783 17785 1958 17815 17820
= 1982 5155
refl 1982
law 17823
subst 17822 1626 1626 5467 17824
subst 17783 1982 1958 17821 17825
mp 1983 17782 17826
intro 17827
= 1980 0
* 222 1833
+ 17830 17543
= 17831 0
= 1692 0
+ 1692 1
spec 3 1692 4470
= 17834 16499
refl 17834
law 17837
subst 17836 1 1 4549 17838
= 1692 2
spec 3 1691 4470
subst 11131 1692 1691 17841 11133
subst 17840 1691 1692 17842 11133
subst 17833 17834 17834 17839 17843
subst 17833 17834 1692 17835 17844
+ 1691 17543
= 17846 10545
refl 17846
law 17848
subst 17847 17543 1 17563 17849
= 17831 17567
= 17830 1586
refl 17830
law 17853
subst 17852 1833 1637 4470 17854
refl 17831
law 17856
subst 17851 17830 1691 17855 17857
subst 17832 17846 1692 17850 17858
subst 17832 1692 1692 17845 17859
* 1609 8837
+ 17830 5155
= 17861 17862
spec 17586 1594 17587
spec 17863 1 17864
subst 17829 17831 1692 17860 17865
= 1980 5155
refl 1980
law 17868
subst 17867 1604 1604 5452 17869
subst 17829 1980 1692 17866 17870
mp 1981 17828 17871
intro 17872
= 1976 0
* 222 1972
+ 17875 8693
= 17876 0
subst 17554 1978 1978 16176 16176
+ 1977 8693
= 17879 17561
refl 17879
law 17881
subst 17880 8693 1 8704 17882
= 17876 8708
= 17875 1586
refl 17875
law 17886
subst 17885 1972 1974 4470 17887
refl 17876
law 17889
subst 17884 17875 1977 17888 17890
subst 17877 17879 1978 17883 17891
subst 17877 1978 1978 17878 17892
+ 1807 0
+ 1942 17894
+ 17875 5
= 17895 17896
+ 1941 8
+ 17898 17894
+ 17875 11
= 17899 17900
all 17901
+ 17898 1576
+ 1936 20
* 222 17904
+ 17905 11
= 17903 17906
all 17907
all 17908
spec 1584 1936 4470
spec 17909 1802 17910
spec 17902 1 17911
spec 17897 1 17912
subst 17874 17876 1978 17893 17913
subst 7058 1808 1808 7068 7073
= 1976 7075
refl 1942
law 17917
subst 17916 1942 1942 17918 7073
subst 17874 1976 1976 17915 17919
subst 17874 1976 1978 17914 17920
mp 1979 17873 17921
intro 17922
= 1972 0
* 222 1968
+ 17925 8693
= 17926 0
subst 17607 1974 1974 16231 16231
+ 1973 8693
= 17929 17614
refl 17929
law 17931
subst 17930 8693 1 8704 17932
= 17926 8708
= 17925 1586
refl 17925
law 17936
subst 17935 1968 1970 4470 17937
refl 17926
law 17939
subst 17934 17925 1973 17938 17940
subst 17927 17929 1974 17933 17941
subst 17927 1974 1974 17928 17942
+ 1936 10570
+ 17925 5
= 17944 17945
+ 1935 8
+ 17947 10570
+ 17925 11
= 17948 17949
all 17950
+ 17947 1576
+ 1930 20
* 222 17953
+ 17954 11
= 17952 17955
all 17956
all 17957
spec 1584 1930 4470
spec 17958 1752 17959
spec 17951 1 17960
spec 17946 1 17961
subst 17924 17926 1974 17943 17962
+ 1936 0
= 1972 17964
refl 1972
law 17966
subst 17965 1802 1802 4664 17967
+ 0 1802
= 1972 17969
refl 1936
law 17971
subst 17970 1936 1936 17972 17967
subst 17924 1972 1972 17968 17973
subst 17924 1972 1974 17963 17974
mp 1975 17923 17975
intro 17976
= 1968 0
* 222 1952
+ 17979 1592
= 17980 0
* 222 1954
+ 17982 222
= 17983 0
* 222 1964
+ 17985 1
= 17986 0
subst 17654 1970 1970 16287 16287
= 1970 17661
subst 17989 1 1 4549 16287
= 17986 2
= 17985 1586
refl 17985
law 17993
subst 17992 1964 1966 4470 17994
refl 17986
law 17996
subst 17991 17985 1969 17995 17997
subst 17987 1970 1970 17990 17998
subst 17987 1970 1970 17988 17999
spec 1590 1954 4470
subst 17984 17986 1970 18000 18001
+ 17982 1592
+ 17982 0
= 18003 18004
refl 18003
law 18006
subst 18005 1592 222 9264 18007
= 17980 9268
= 17979 1586
refl 17979
law 18011
subst 18010 1952 1954 4470 18012
refl 17980
law 18014
subst 18009 17979 17982 18013 18015
subst 17981 18003 17983 18008 18016
subst 17981 17983 1970 18002 18017
+ 1930 10633
+ 17979 295
= 18019 18020
+ 1929 8
+ 18022 10633
+ 17979 11
= 18023 18024
all 18025
+ 18022 1576
+ 1926 20
* 222 18028
+ 18029 11
= 18027 18030
all 18031
all 18032
spec 1584 1926 4470
spec 18033 1664 18034
spec 18026 57 18035
spec 18021 57 18036
subst 17978 17980 1970 18018 18037
+ 1930 0
= 1968 18039
refl 1968
law 18041
subst 18040 1752 1752 4649 18042
+ 0 1752
= 1968 18044
refl 1930
law 18046
subst 18045 1930 1930 18047 18042
subst 17978 1968 1968 18043 18048
subst 17978 1968 1970 18038 18049
mp 1971 17977 18050
intro 18051
= 1964 0
+ 1954 9315
= 18054 0
+ 1950 1
* 222 18056
+ 18057 1592
= 18058 0
+ 1953 222
= 18060 0
* 222 1960
+ 18062 1
= 18063 0
subst 17701 1966 1966 16342 16342
= 1966 17708
subst 18066 1 1 4549 16342
= 18063 2
= 18062 1586
refl 18062
law 18070
subst 18069 1960 1962 4470 18071
refl 18063
law 18073
subst 18068 18062 1965 18072 18074
subst 18064 1966 1966 18067 18075
subst 18064 1966 1966 18065 18076
spec 1590 1950 4470
subst 18061 18063 1966 18077 18078
+ 1953 1592
+ 1953 0
= 18080 18081
refl 18080
law 18083
subst 18082 1592 222 9264 18084
= 18058 9268
= 18057 1586
spec 3 1950 4470
refl 18057
law 18089
subst 18087 18056 1950 18088 18090
refl 18058
law 18092
subst 18086 18057 1953 18091 18093
subst 18059 18080 18060 18085 18094
subst 18059 18060 1966 18079 18095
+ 1954 9358
+ 18057 295
= 18097 18098
+ 1953 8
+ 18100 9358
+ 18057 11
= 18101 18102
all 18103
+ 18100 1576
+ 1950 20
* 222 18106
+ 18107 11
= 18105 18108
all 18109
all 18110
spec 1584 1950 4470
spec 18111 1 18112
spec 18104 57 18113
spec 18099 57 18114
subst 18055 18058 1966 18096 18115
+ 1954 0
= 1964 18117
refl 1964
law 18119
subst 18118 57 9315 9397 18120
= 1964 1570
refl 1954
law 18123
subst 18122 1954 1954 18124 18120
subst 18053 1964 18054 18121 18125
subst 18053 18054 1966 18116 18126
mp 1967 18052 18127
intro 18128
= 1960 0
+ 1950 9315
= 18131 0
+ 1946 1
* 222 18133
+ 18134 1592
= 18135 0
+ 1949 222
= 18137 0
* 222 1956
+ 18139 1
= 18140 0
subst 17748 1962 1962 16397 16397
= 1962 17755
subst 18143 1 1 4549 16397
= 18140 2
= 18139 1586
refl 18139
law 18147
subst 18146 1956 1958 4470 18148
refl 18140
law 18150
subst 18145 18139 1961 18149 18151
subst 18141 1962 1962 18144 18152
subst 18141 1962 1962 18142 18153
spec 1590 1946 4470
subst 18138 18140 1962 18154 18155
+ 1949 1592
+ 1949 0
= 18157 18158
refl 18157
law 18160
subst 18159 1592 222 9264 18161
= 18135 9268
= 18134 1586
spec 3 1946 4470
refl 18134
law 18166
subst 18164 18133 1946 18165 18167
refl 18135
law 18169
subst 18163 18134 1949 18168 18170
subst 18136 18157 18137 18162 18171
subst 18136 18137 1962 18156 18172
+ 1950 9358
+ 18134 295
= 18174 18175
+ 1949 8
+ 18177 9358
+ 18134 11
= 18178 18179
all 18180
+ 18177 1576
+ 1946 20
* 222 18183
+ 18184 11
= 18182 18185
all 18186
all 18187
spec 1584 1946 4470
spec 18188 1 18189
spec 18181 57 18190
spec 18176 57 18191
subst 18132 18135 1962 18173 18192
+ 1950 0
= 1960 18194
refl 1960
law 18196
subst 18195 57 9315 9397 18197
= 1960 1570
refl 1950
law 18200
subst 18199 1950 1950 18201 18197
subst 18130 1960 18131 18198 18202
subst 18130 18131 1962 18193 18203
mp 1963 18129 18204
intro 18205
= 1956 0
+ 1946 9315
= 18208 0
+ 1686 1
* 222 18210
+ 18211 1592
= 18212 0
+ 1945 222
= 18214 0
* 222 1690
+ 18216 1
= 18217 0
subst 17795 1958 1958 16452 16452
= 1958 11081
subst 18220 1 1 4549 16452
= 18217 2
= 18216 1586
refl 18216
law 18224
subst 18223 1690 1692 4470 18225
refl 18217
law 18227
subst 18222 18216 1957 18226 18228
subst 18218 1958 1958 18221 18229
subst 18218 1958 1958 18219 18230
spec 1590 1686 4470
subst 18215 18217 1958 18231 18232
+ 1945 1592
= 18234 11672
refl 18234
law 18236
subst 18235 1592 222 9264 18237
= 18212 9268
= 18211 1586
spec 3 1686 4470
refl 18211
law 18242
subst 18240 18210 1686 18241 18243
refl 18212
law 18245
subst 18239 18211 1945 18244 18246
subst 18213 18234 18214 18238 18247
subst 18213 18214 1958 18233 18248
+ 1946 9358
+ 18211 295
= 18250 18251
+ 10969 9358
+ 18211 11
= 18253 18254
all 18255
spec 10980 1 10981
spec 18256 57 18257
spec 18252 57 18258
subst 18209 18212 1958 18249 18259
+ 1946 0
= 1956 18261
refl 1956
law 18263
subst 18262 57 9315 9397 18264
= 1956 1570
refl 1946
law 18267
subst 18266 1946 1946 18268 18264
subst 18207 1956 18208 18265 18269
subst 18207 18208 1958 18260 18270
mp 1959 18206 18271
intro 18272
= 1952 0
* 222 1948
+ 18275 5277
= 18276 0
= 0 1954
subst 18278 1954 1954 18124 18124
+ 1953 5277
= 18280 18081
refl 18280
law 18282
subst 18281 5277 57 5278 18283
= 18276 8654
= 18275 1586
refl 18275
law 18287
subst 18286 1948 1950 4470 18288
refl 18276
law 18290
subst 18285 18275 1953 18289 18291
subst 18277 18280 1954 18284 18292
subst 18277 1954 1954 18279 18293
+ 1926 11909
+ 18275 5
= 18295 18296
+ 1925 8
+ 18298 11909
+ 18275 11
= 18299 18300
all 18301
+ 18298 1576
+ 1922 20
* 222 18304
+ 18305 11
= 18303 18306
all 18307
all 18308
spec 1584 1922 4470
spec 18309 1620 18310
spec 18302 1 18311
spec 18297 57 18312
subst 18274 18276 1954 18294 18313
+ 1926 0
= 1952 18315
refl 1952
law 18317
subst 18316 1664 1664 4634 18318
+ 0 1664
= 1952 18320
refl 1926
law 18322
subst 18321 1926 1926 18323 18318
subst 18274 1952 1952 18319 18324
subst 18274 1952 1954 18314 18325
mp 1955 18273 18326
intro 18327
= 1948 0
* 222 1944
+ 18330 5277
= 18331 0
= 0 1950
subst 18333 1950 1950 18201 18201
+ 1949 5277
= 18335 18158
refl 18335
law 18337
subst 18336 5277 57 5278 18338
= 18331 8654
= 18330 1586
refl 18330
law 18342
subst 18341 1944 1946 4470 18343
refl 18331
law 18345
subst 18340 18330 1949 18344 18346
subst 18332 18335 1950 18339 18347
subst 18332 1950 1950 18334 18348
+ 1922 11634
+ 18330 5
= 18350 18351
+ 1921 8
+ 18353 11634
+ 18330 11
= 18354 18355
all 18356
+ 18353 1576
+ 1918 20
* 222 18359
+ 18360 11
= 18358 18361
all 18362
all 18363
spec 1584 1918 4470
spec 18364 1598 18365
spec 18357 1 18366
spec 18352 57 18367
subst 18329 18331 1950 18349 18368
+ 1922 0
= 1948 18370
refl 1948
law 18372
subst 18371 1620 1620 4619 18373
= 1948 11560
refl 1922
law 18376
subst 18375 1922 1922 18377 18373
subst 18329 1948 1948 18374 18378
subst 18329 1948 1950 18369 18379
mp 1951 18328 18380
intro 18381
= 1944 0
+ 11667 5277
= 18384 0
= 0 1946
subst 18386 1946 1946 18268 18268
+ 1945 5277
= 18388 11672
refl 18388
law 18390
subst 18389 5277 57 5278 18391
= 18384 8654
refl 18384
law 18394
subst 18393 11667 1945 11679 18395
subst 18385 18388 1946 18392 18396
subst 18385 1946 1946 18387 18397
+ 1918 8896
+ 11667 5
= 18399 18400
+ 1917 8
+ 18402 8896
+ 11667 11
= 18403 18404
all 18405
+ 18402 1576
+ 1681 20
* 222 18408
+ 18409 11
= 18407 18410
all 18411
all 18412
spec 1584 1681 4470
spec 18413 57 18414
spec 18406 1 18415
spec 18401 57 18416
subst 18383 18384 1946 18398 18417
= 1944 8370
refl 1944
law 18420
subst 18419 1598 1598 4604 18421
= 1944 6672
subst 18423 1918 1918 8415 18421
subst 18383 1944 1944 18422 18424
subst 18383 1944 1946 18418 18425
mp 1947 18382 18426
intro 18427
= 1940 0
* 222 1938
* 1900 1
+ 18430 18431
= 18432 0
= 1942 0
+ 1942 1
spec 3 1942 4470
= 18435 7057
refl 18435
law 18438
subst 18437 1 1 4549 18439
= 1942 2
= 0 1942
spec 3 1941 4470
subst 18442 1942 1941 18443 17918
subst 18441 1941 1942 18444 17918
subst 18434 18435 18435 18440 18445
subst 18434 18435 1942 18436 18446
+ 1941 18431
+ 1941 0
= 18448 18449
spec 52 1900 4470
refl 18448
law 18452
subst 18450 18431 1 18451 18453
+ 0 18431
= 18432 18455
= 18430 1586
refl 18430
law 18458
subst 18457 1938 1936 4470 18459
refl 18432
law 18461
subst 18456 18430 1941 18460 18462
subst 18433 18448 1942 18454 18463
subst 18433 1942 1942 18447 18464
* 1900 11793
+ 18430 7079
= 18466 18467
* 1900 1768
* 1900 8
* 222 18470
+ 18471 7079
= 18469 18472
all 18473
spec 1774 1900 4470
spec 18474 1675 18475
spec 18468 1 18476
subst 18429 18432 1942 18465 18477
= 1940 7079
refl 1900
law 18480
refl 1940
law 18482
subst 18479 1900 1900 18481 18483
subst 18429 1940 1942 18478 18484
mp 1943 18428 18485
intro 18486
= 1938 0
* 222 1912
* 1900 57
+ 18489 18490
= 18491 0
+ 1932 1900
= 18493 0
+ 1933 0
= 1934 18495
refl 1934
law 18497
subst 18496 1900 1900 18481 18498
+ 0 1900
= 18493 18500
spec 3 1932 4470
subst 8696 1933 1932 18502 8698
refl 18493
law 18504
subst 18501 1932 1933 18503 18505
subst 18494 1934 1934 18499 18506
subst 18494 1934 1936 4470 18507
+ 1932 18490
= 18509 8701
spec 59 1900 4470
refl 18509
law 18512
subst 18510 18490 1900 18511 18513
+ 0 18490
= 18491 18515
= 18489 1586
refl 18489
law 18518
subst 18517 1912 1914 4470 18519
refl 18491
law 18521
subst 18516 18489 1932 18520 18522
subst 18492 18509 18493 18514 18523
subst 18492 18493 1936 18508 18524
* 1900 8719
+ 18489 7079
= 18526 18527
spec 18474 1626 18475
spec 18528 57 18529
subst 18488 18491 1936 18525 18530
= 1938 7079
refl 1938
law 18533
subst 18532 1675 1675 11840 18534
subst 18488 1938 1936 18531 18535
mp 1939 18487 18536
intro 18537
= 1934 0
* 222 1928
+ 18540 8693
= 18541 0
= 0 1936
subst 18543 1936 1936 17972 17972
+ 1935 8693
+ 1935 0
= 18545 18546
refl 18545
law 18548
subst 18547 8693 1 8704 18549
= 18541 8708
= 18540 1586
refl 18540
law 18553
subst 18552 1928 1930 4470 18554
refl 18541
law 18556
subst 18551 18540 1935 18555 18557
subst 18542 18545 1936 18550 18558
subst 18542 1936 1936 18544 18559
+ 1933 11793
+ 18540 5
= 18561 18562
+ 1932 8
+ 18564 11793
+ 18540 11
= 18565 18566
all 18567
+ 18564 1576
+ 1914 20
* 222 18570
+ 18571 11
= 18569 18572
all 18573
all 18574
spec 1584 1914 4470
spec 18575 1675 18576
spec 18568 1 18577
spec 18563 1 18578
subst 18539 18541 1936 18560 18579
= 1934 18500
subst 18581 1933 1933 8698 18498
subst 18539 1934 1934 18499 18582
subst 18539 1934 1936 18580 18583
mp 1937 18538 18584
intro 18585
= 1928 0
* 222 1924
+ 18588 5277
= 18589 0
= 0 1930
subst 18591 1930 1930 18047 18047
+ 1929 5277
+ 1929 0
= 18593 18594
refl 18593
law 18596
subst 18595 5277 57 5278 18597
= 18589 8654
= 18588 1586
refl 18588
law 18601
subst 18600 1924 1926 4470 18602
refl 18589
law 18604
subst 18599 18588 1929 18603 18605
subst 18590 18593 1930 18598 18606
subst 18590 1930 1930 18592 18607
+ 1914 8719
+ 18588 5
= 18609 18610
+ 1913 8
+ 18612 8719
+ 18588 11
= 18613 18614
all 18615
+ 18612 1576
+ 1910 20
* 222 18618
+ 18619 11
= 18617 18620
all 18621
all 18622
spec 1584 1910 4470
spec 18623 1626 18624
spec 18616 1 18625
spec 18611 57 18626
subst 18587 18589 1930 18608 18627
+ 1914 0
= 1928 18629
refl 1928
law 18631
subst 18630 1675 1675 11840 18632
+ 0 1675
= 1928 18634
subst 18635 1914 1914 8760 18632
subst 18587 1928 1928 18633 18636
subst 18587 1928 1930 18628 18637
mp 1931 18586 18638
intro 18639
= 1924 0
* 222 1920
+ 18642 8693
= 18643 0
= 0 1926
subst 18645 1926 1926 18323 18323
+ 1925 8693
+ 1925 0
= 18647 18648
refl 18647
law 18650
subst 18649 8693 1 8704 18651
= 18643 8708
= 18642 1586
refl 18642
law 18655
subst 18654 1920 1922 4470 18656
refl 18643
law 18658
subst 18653 18642 1925 18657 18659
subst 18644 18647 1926 18652 18660
subst 18644 1926 1926 18646 18661
+ 1910 8778
+ 18642 5
= 18663 18664
+ 1909 8
+ 18666 8778
+ 18642 11
= 18667 18668
all 18669
+ 18666 1576
+ 1906 20
* 222 18672
+ 18673 11
= 18671 18674
all 18675
all 18676
spec 1584 1906 4470
spec 18677 1604 18678
spec 18670 1 18679
spec 18665 1 18680
subst 18641 18643 1926 18662 18681
+ 1910 0
= 1924 18683
refl 1924
law 18685
subst 18684 1626 1626 5467 18686
= 1924 8804
subst 18688 1910 1910 8819 18686
subst 18641 1924 1924 18687 18689
subst 18641 1924 1926 18682 18690
mp 1927 18640 18691
intro 18692
= 1920 0
* 222 1916
+ 18695 8693
= 18696 0
= 0 1922
subst 18698 1922 1922 18377 18377
+ 1921 8693
+ 1921 0
= 18700 18701
refl 18700
law 18703
subst 18702 8693 1 8704 18704
= 18696 8708
= 18695 1586
refl 18695
law 18708
subst 18707 1916 1918 4470 18709
refl 18696
law 18711
subst 18706 18695 1921 18710 18712
subst 18697 18700 1922 18705 18713
subst 18697 1922 1922 18699 18714
+ 1906 8837
+ 18695 5
= 18716 18717
+ 1905 8
+ 18719 8837
+ 18695 11
= 18720 18721
all 18722
+ 18719 1576
+ 1900 20
* 222 18725
+ 18726 11
= 18724 18727
all 18728
all 18729
spec 1584 1900 4470
spec 18730 1594 18731
spec 18723 1 18732
spec 18718 1 18733
subst 18694 18696 1922 18715 18734
+ 1906 0
= 1920 18736
refl 1920
law 18738
subst 18737 1604 1604 5452 18739
= 1920 8863
subst 18741 1906 1906 8878 18739
subst 18694 1920 1920 18740 18742
subst 18694 1920 1922 18735 18743
mp 1923 18693 18744
intro 18745
= 1916 0
+ 11662 8693
= 18748 0
subst 9583 1918 1918 8415 8415
+ 1917 8693
= 18751 9145
refl 18751
law 18753
subst 18752 8693 1 8704 18754
= 18748 8708
refl 18748
law 18757
subst 18756 11662 1917 11696 18758
subst 18749 18751 1918 18755 18759
subst 18749 1918 1918 18750 18760
+ 1900 8896
+ 11662 5
= 18762 18763
spec 11709 1 11718
spec 18764 1 18765
subst 18747 18748 1918 18761 18766
+ 1900 0
= 1916 18768
refl 1916
law 18770
subst 18769 1594 1594 4777 18771
= 1916 8922
subst 18773 1900 1900 18481 18771
subst 18747 1916 1916 18772 18774
subst 18747 1916 1918 18767 18775
mp 1919 18746 18776
intro 18777
= 1912 0
* 222 1908
+ 18780 18431
= 18781 0
= 1914 0
+ 1914 1
spec 3 1914 4470
= 18784 18629
refl 18784
law 18787
subst 18786 1 1 4549 18788
= 1914 2
spec 3 1913 4470
subst 8758 1914 1913 18791 8760
subst 18790 1913 1914 18792 8760
subst 18783 18784 18784 18789 18793
subst 18783 18784 1914 18785 18794
+ 1913 18431
= 18796 8763
refl 18796
law 18798
subst 18797 18431 1 18451 18799
= 18781 18455
= 18780 1586
refl 18780
law 18803
subst 18802 1908 1910 4470 18804
refl 18781
law 18806
subst 18801 18780 1913 18805 18807
subst 18782 18796 1914 18800 18808
subst 18782 1914 1914 18795 18809
* 1900 8778
+ 18780 7079
= 18811 18812
spec 18474 1604 18475
spec 18813 1 18814
subst 18779 18781 1914 18810 18815
= 1912 7079
refl 1912
law 18818
subst 18817 1626 1626 5467 18819
subst 18779 1912 1914 18816 18820
mp 1915 18778 18821
intro 18822
= 1908 0
* 222 1904
+ 18825 18431
= 18826 0
= 1910 0
+ 1910 1
spec 3 1910 4470
= 18829 18683
refl 18829
law 18832
subst 18831 1 1 4549 18833
= 1910 2
spec 3 1909 4470
subst 8817 1910 1909 18836 8819
subst 18835 1909 1910 18837 8819
subst 18828 18829 18829 18834 18838
subst 18828 18829 1910 18830 18839
+ 1909 18431
= 18841 8822
refl 18841
law 18843
subst 18842 18431 1 18451 18844
= 18826 18455
= 18825 1586
refl 18825
law 18848
subst 18847 1904 1906 4470 18849
refl 18826
law 18851
subst 18846 18825 1909 18850 18852
subst 18827 18841 1910 18845 18853
subst 18827 1910 1910 18840 18854
* 1900 8837
+ 18825 7079
= 18856 18857
spec 18474 1594 18475
spec 18858 1 18859
subst 18824 18826 1910 18855 18860
= 1908 7079
refl 1908
law 18863
subst 18862 1604 1604 5452 18864
subst 18824 1908 1910 18861 18865
mp 1911 18823 18866
intro 18867
= 1904 0
* 222 18490
+ 18870 18431
= 18871 0
= 1906 0
+ 1906 1
spec 3 1906 4470
= 18874 18736
refl 18874
law 18877
subst 18876 1 1 4549 18878
= 1906 2
spec 3 1905 4470
subst 8876 1906 1905 18881 8878
subst 18880 1905 1906 18882 8878
subst 18873 18874 18874 18879 18883
subst 18873 18874 1906 18875 18884
+ 1905 18431
= 18886 8881
refl 18886
law 18888
subst 18887 18431 1 18451 18889
= 18871 18455
= 18870 1586
refl 18870
law 18893
subst 18892 18490 1900 18511 18894
refl 18871
law 18896
subst 18891 18870 1905 18895 18897
subst 18872 18886 1906 18890 18898
subst 18872 1906 1906 18885 18899
* 1900 8896
+ 18870 7079
= 18901 18902
spec 18474 57 18475
spec 18903 1 18904
subst 18869 18871 1906 18900 18905
= 1904 7079
refl 1904
law 18908
subst 18907 1594 1594 4777 18909
subst 18869 1904 1906 18906 18910
mp 1907 18868 18911
intro 18912
= 1902 0
s 1763
= 18915 0
spec 1571 1763 4470
subst 18916 1898 1900 4470 18917
= 1902 199
refl 1902
law 18920
subst 18919 1765 1763 4470 18921
subst 18914 18915 1900 18918 18922
mp 1903 18913 18923
intro 18924
= 1898 0
+ 1763 9315
= 18927 0
* 222 5422
+ 18929 1592
= 18930 0
+ 1757 222
= 18932 0
* 222 1674
+ 18934 1
= 18935 0
= 0 1900
subst 18937 1900 1900 18481 18481
= 1900 11793
subst 18939 1 1 4549 18481
= 18935 2
= 18934 1586
refl 18934
law 18943
subst 18942 1674 1675 4470 18944
refl 18935
law 18946
subst 18941 18934 1899 18945 18947
subst 18936 1900 1900 18940 18948
subst 18936 1900 1900 18938 18949
spec 1590 1670 4470
subst 18933 18935 1900 18950 18951
+ 1757 1592
= 18953 8619
refl 18953
law 18955
subst 18954 1592 222 9264 18956
= 18930 9268
= 18929 1586
refl 18929
law 18960
subst 18959 5422 1670 5423 18961
refl 18930
law 18963
subst 18958 18929 1757 18962 18964
subst 18931 18953 18932 18957 18965
subst 18931 18932 1900 18952 18966
+ 1763 9358
+ 18929 295
= 18968 18969
+ 1757 8
+ 18971 9358
+ 18929 11
= 18972 18973
all 18974
+ 18971 1576
+ 1670 20
* 222 18977
+ 18978 11
= 18976 18979
all 18980
all 18981
spec 1584 1670 4470
spec 18982 1 18983
spec 18975 57 18984
spec 18970 57 18985
subst 18928 18930 1900 18967 18986
+ 1763 0
= 1898 18988
refl 1898
law 18990
subst 18989 57 9315 9397 18991
= 1898 1570
subst 18993 1763 1763 8585 18991
subst 18926 1898 18927 18992 18994
subst 18926 18927 1900 18987 18995
mp 1901 18925 18996
intro 18997
mp 1891 4470 4470
intro 18999
intro 19000
mp 1893 4470 19001
intro 19002
dne 19003
intro 19004
gen 19005
gen 19006
mp 1897 18998 19007
intro 19008
* 1857 57
* 222 19010
* 1857 1
+ 19011 19012
= 19013 0
subst 6714 1877 1878 11272 6728
subst 6705 6707 6707 6713 19015
subst 6705 6707 1878 6708 19016
+ 1877 19012
= 19018 11279
spec 52 1857 4470
refl 19018
law 19021
subst 19019 19012 1 19020 19022
+ 0 19012
= 19013 19024
= 19011 1586
spec 59 1857 4470
refl 19011
law 19028
subst 19026 19010 1857 19027 19029
refl 19013
law 19031
subst 19025 19011 1877 19030 19032
subst 19014 19018 1878 19023 19033
subst 19014 1878 1878 19017 19034
* 1857 8896
+ 19011 6853
= 19036 19037
* 1857 1768
* 1857 8
* 222 19040
+ 19041 6853
= 19039 19042
all 19043
spec 1774 1857 4470
spec 19044 57 19045
spec 19038 1 19046
subst 6852 19013 1878 19035 19047
subst 6854 1594 1594 4777 6856
subst 6852 1880 1878 19048 19049
mp 1881 19009 19050
intro 19051
= 1876 0
* 222 1855
+ 19054 9580
= 19055 0
+ 1877 9580
= 19057 11279
refl 19057
law 19059
subst 19058 9580 1 9591 19060
= 19055 9595
= 19054 1586
refl 19054
law 19064
subst 19063 1855 1857 4470 19065
refl 19055
law 19067
subst 19062 19054 1877 19066 19068
subst 19056 19057 1878 19061 19069
subst 19056 1878 1878 19017 19070
* 1594 10313
+ 19054 4541
= 19072 19073
spec 9614 1853 9615
spec 19074 1 19075
subst 19053 19055 1878 19071 19076
subst 6716 1857 1857 5527 6718
subst 19053 1876 1878 19077 19078
mp 1879 19052 19079
intro 19080
* 222 1869
+ 19082 1592
= 19083 0
+ 2536 222
= 19085 0
+ 10461 1
= 19087 0
= 1857 10313
subst 19089 1 1 4549 5527
= 19087 2
refl 19087
law 19092
subst 19091 10461 1856 10475 19093
subst 19088 1857 1857 19090 19094
subst 19088 1857 1857 16352 19095
spec 1590 1870 4470
subst 19086 19087 1857 19096 19097
+ 2536 1592
= 19099 10429
refl 19099
law 19101
subst 19100 1592 222 9264 19102
= 19083 9268
= 19082 1586
refl 19082
law 19106
subst 19105 1869 1870 4470 19107
refl 19083
law 19109
subst 19104 19082 2536 19108 19110
subst 19084 19099 19085 19103 19111
subst 19084 19085 1857 19098 19112
+ 1811 8896
+ 19082 295
= 19114 19115
+ 1807 8
+ 19117 8896
+ 19082 11
= 19118 19119
all 19120
+ 19117 1576
+ 1802 20
* 222 19123
+ 19124 11
= 19122 19125
all 19126
all 19127
spec 1584 1802 4470
spec 19128 57 19129
spec 19121 57 19130
spec 19116 57 19131
subst 6667 19083 1857 19113 19132
subst 6668 1598 1598 4604 6670
subst 6673 1811 1811 4679 6670
subst 6667 1874 1874 19134 19135
subst 6667 1874 1857 19133 19136
mp 1875 19081 19137
intro 19138
= 1872 0
+ 1870 9315
= 19141 0
+ 1752 1
* 222 19143
+ 19144 1592
= 19145 0
+ 1801 222
= 19147 0
* 222 1756
+ 19149 1
= 19150 0
= 1853 10370
subst 19152 1 1 4549 5512
= 19150 2
= 19149 1586
refl 19149
law 19156
subst 19155 1756 1758 4470 19157
refl 19150
law 19159
subst 19154 19149 1852 19158 19160
subst 19151 1853 1853 19153 19161
subst 19151 1853 1853 16407 19162
spec 1590 1752 4470
subst 19148 19150 1853 19163 19164
+ 1801 1592
= 19166 10570
refl 19166
law 19168
subst 19167 1592 222 9264 19169
= 19145 9268
= 19144 1586
spec 3 1752 4470
refl 19144
law 19174
subst 19172 19143 1752 19173 19175
refl 19145
law 19177
subst 19171 19144 1801 19176 19178
subst 19146 19166 19147 19170 19179
subst 19146 19147 1853 19165 19180
+ 1870 9358
+ 19144 295
= 19182 19183
+ 1801 8
+ 19185 9358
+ 19144 11
= 19186 19187
all 19188
+ 19185 1576
+ 1752 20
* 222 19191
+ 19192 11
= 19190 19193
all 19194
all 19195
spec 1584 1752 4470
spec 19196 1 19197
spec 19189 57 19198
spec 19184 57 19199
subst 19142 19145 1853 19181 19200
+ 1870 0
= 1872 19202
refl 1872
law 19204
subst 19203 57 9315 9397 19205
= 1872 1570
subst 19207 1870 1870 10567 19205
subst 19140 1872 19141 19206 19208
subst 19140 19141 1853 19201 19209
mp 1873 19139 19210
intro 19211
= 1869 0
+ 1802 9315
= 19214 0
+ 19144 5277
= 19216 0
= 19216 8654
refl 19216
law 19219
subst 19218 19144 1801 19176 19220
subst 19217 10569 1870 10574 19221
subst 19217 1870 1870 10568 19222
+ 1802 9358
+ 19144 5
= 19224 19225
spec 19189 1 19198
spec 19226 57 19227
subst 19215 19216 1870 19223 19228
= 1869 4546
refl 1869
law 19231
subst 19230 57 9315 9397 19232
= 1869 1570
subst 19234 1802 1802 4664 19232
subst 19213 1869 19214 19233 19235
subst 19213 19214 1870 19229 19236
mp 1871 19212 19237
intro 19238
* 1604 57
* 222 19240
* 1604 1
+ 19241 19242
= 19243 0
subst 5440 1625 1626 17421 5467
subst 5432 5433 5433 5439 19245
subst 5432 5433 1626 5434 19246
+ 1625 19242
= 19248 8778
spec 52 1604 4470
refl 19248
law 19251
subst 19249 19242 1 19250 19252
+ 0 19242
= 19243 19254
= 19241 1586
spec 59 1604 4470
refl 19241
law 19258
subst 19256 19240 1604 19257 19259
refl 19243
law 19261
subst 19255 19241 1625 19260 19262
subst 19244 19248 1626 19253 19263
subst 19244 1626 1626 19247 19264
* 1604 8896
+ 19241 6368
= 19266 19267
* 1604 1768
* 1604 8
* 222 19270
+ 19271 6368
= 19269 19272
all 19273
spec 1774 1604 4470
spec 19274 57 19275
spec 19268 1 19276
subst 6365 19243 1626 19265 19277
subst 6369 1594 1594 4777 6371
subst 6365 1867 1626 19278 19279
mp 1868 19239 19280
intro 19281
* 222 11261
+ 19283 11436
= 19284 0
subst 5429 1669 1670 9635 5482
subst 5421 5422 5422 5428 19286
subst 5421 5422 1670 5423 19287
+ 1669 11436
= 19289 8719
refl 19289
law 19291
subst 19290 11436 1 11446 19292
= 19284 11450
= 19283 1586
refl 19283
law 19296
subst 19295 11261 1626 11281 19297
refl 19284
law 19299
subst 19294 19283 1669 19298 19300
subst 19285 19289 1670 19293 19301
subst 19285 1670 1670 19288 19302
* 1626 8896
+ 19283 6237
= 19304 19305
spec 11304 57 11305
spec 19306 1 19307
subst 6234 19284 1670 19303 19308
subst 6238 1594 1594 4777 6240
subst 6234 1865 1670 19309 19310
mp 1866 19282 19311
intro 19312
* 1670 57
* 222 19314
* 1670 1
+ 19315 19316
= 19317 0
+ 1757 19316
= 19319 8619
spec 52 1670 4470
refl 19319
law 19322
subst 19320 19316 1 19321 19323
+ 0 19316
= 19317 19325
= 19315 1586
spec 59 1670 4470
refl 19315
law 19329
subst 19327 19314 1670 19328 19330
refl 19317
law 19332
subst 19326 19315 1757 19331 19333
subst 19318 19319 1758 19324 19334
subst 19318 1758 1758 11519 19335
* 1670 8896
+ 19315 6067
= 19337 19338
* 1670 1768
* 1670 8
* 222 19341
+ 19342 6067
= 19340 19343
all 19344
spec 1774 1670 4470
spec 19345 57 19346
spec 19339 1 19347
subst 6064 19317 1758 19336 19348
subst 6068 1594 1594 4777 6070
subst 6064 1863 1758 19349 19350
mp 1864 19313 19351
intro 19352
* 1758 57
* 222 19354
* 1758 1
+ 19355 19356
= 19357 0
+ 1852 19356
= 19359 10370
spec 52 1758 4470
refl 19359
law 19362
subst 19360 19356 1 19361 19363
+ 0 19356
= 19357 19365
= 19355 1586
spec 59 1758 4470
refl 19355
law 19369
subst 19367 19354 1758 19368 19370
refl 19357
law 19372
subst 19366 19355 1852 19371 19373
subst 19358 19359 1853 19364 19374
subst 19358 1853 1853 11482 19375
* 1758 8896
+ 19355 5898
= 19377 19378
* 1758 1768
* 1758 8
* 222 19381
+ 19382 5898
= 19380 19383
all 19384
spec 1774 1758 4470
spec 19385 57 19386
spec 19379 1 19387
subst 5895 19357 1853 19376 19388
subst 5899 1594 1594 4777 5901
subst 5895 1861 1853 19389 19390
mp 1862 19353 19391
intro 19392
* 1853 57
* 222 19394
* 1853 1
+ 19395 19396
= 19397 0
+ 1856 19396
= 19399 10313
spec 52 1853 4470
refl 19399
law 19402
subst 19400 19396 1 19401 19403
+ 0 19396
= 19397 19405
= 19395 1586
spec 59 1853 4470
refl 19395
law 19409
subst 19407 19394 1853 19408 19410
refl 19397
law 19412
subst 19406 19395 1856 19411 19413
subst 19398 19399 1857 19404 19414
subst 19398 1857 1857 11443 19415
* 1853 8896
+ 19395 5681
= 19417 19418
* 1853 1768
* 1853 8
* 222 19421
+ 19422 5681
= 19420 19423
all 19424
spec 1774 1853 4470
spec 19425 57 19426
spec 19419 1 19427
subst 5680 19397 1857 19416 19428
subst 5682 1594 1594 4777 5684
subst 5680 1859 1857 19429 19430
mp 1860 19393 19431
intro 19432
= 1855 0
* 222 1851
+ 19435 9580
= 19436 0
+ 1856 9580
= 19438 10313
refl 19438
law 19440
subst 19439 9580 1 9591 19441
= 19436 9595
= 19435 1586
refl 19435
law 19445
subst 19444 1851 1853 4470 19446
refl 19436
law 19448
subst 19443 19435 1856 19447 19449
subst 19437 19438 1857 19442 19450
subst 19437 1857 1857 11443 19451
* 1594 10370
+ 19435 4541
= 19453 19454
spec 9614 1758 9615
spec 19455 1 19456
subst 19434 19436 1857 19452 19457
subst 5398 1853 1853 5512 5517
subst 19434 1855 1857 19458 19459
mp 1858 19433 19460
intro 19461
= 1851 0
* 222 1849
+ 19464 9580
= 19465 0
+ 1852 9580
= 19467 10370
refl 19467
law 19469
subst 19468 9580 1 9591 19470
= 19465 9595
= 19464 1586
refl 19464
law 19474
subst 19473 1849 1758 4470 19475
refl 19465
law 19477
subst 19472 19464 1852 19476 19478
subst 19466 19467 1853 19471 19479
subst 19466 1853 1853 11482 19480
* 1594 8619
+ 19464 4541
= 19482 19483
spec 9614 1670 9615
spec 19484 1 19485
subst 19463 19465 1853 19481 19486
subst 5409 1758 1758 5497 5502
subst 19463 1851 1853 19487 19488
mp 1854 19462 19489
intro 19490
= 1849 0
* 222 1847
+ 19493 9580
= 19494 0
+ 1757 9580
= 19496 8619
refl 19496
law 19498
subst 19497 9580 1 9591 19499
= 19494 9595
= 19493 1586
refl 19493
law 19503
subst 19502 1847 1670 4470 19504
refl 19494
law 19506
subst 19501 19493 1757 19505 19507
subst 19495 19496 1758 19500 19508
subst 19495 1758 1758 11519 19509
* 1594 8719
+ 19493 4541
= 19511 19512
spec 9614 1626 9615
spec 19513 1 19514
subst 19492 19494 1758 19510 19515
subst 5420 1670 1670 5482 5487
subst 19492 1849 1758 19516 19517
mp 1850 19491 19518
intro 19519
= 1847 0
+ 9624 9580
= 19522 0
+ 1669 9580
= 19524 8719
refl 19524
law 19526
subst 19525 9580 1 9591 19527
= 19522 9595
refl 19522
law 19530
subst 19529 9624 1669 9651 19531
subst 19523 19524 1670 19528 19532
subst 19523 1670 1670 19288 19533
spec 9659 1 9660
subst 19521 19522 1670 19534 19535
subst 5431 1626 1626 5467 5472
subst 19521 1847 1670 19536 19537
mp 1848 19520 19538
intro 19539
= 1845 0
+ 17410 9580
= 19542 0
+ 1625 9580
= 19544 8778
refl 19544
law 19546
subst 19545 9580 1 9591 19547
= 19542 9595
refl 19542
law 19550
subst 19549 17410 1625 17436 19551
subst 19543 19544 1626 19548 19552
subst 19543 1626 1626 19247 19553
spec 17444 1 17445
subst 19541 19542 1626 19554 19555
subst 5442 1604 1604 5452 5457
subst 19541 1845 1626 19556 19557
mp 1846 19540 19558
intro 19559
* 222 1841
* 57 57
+ 19561 19562
= 19563 0
spec 3 1603 4470
subst 6189 1604 1603 19565 5452
subst 4765 1603 1604 19566 4792
subst 4755 1608 1608 4764 19567
subst 4755 1608 1609 4470 19568
+ 1603 19562
= 19570 8837
spec 59 57 4470
refl 19570
law 19573
subst 19571 19562 57 19572 19574
+ 0 19562
= 19563 19576
= 19561 1586
refl 19561
law 19579
subst 19578 1841 1594 4470 19580
refl 19563
law 19582
subst 19577 19561 1603 19581 19583
subst 19564 19570 1609 19575 19584
subst 19564 1609 1609 19569 19585
* 57 8837
+ 19561 61
= 19587 19588
* 57 1768
* 222 224
+ 19591 61
= 19590 19592
all 19593
spec 1774 57 4470
spec 19594 1594 19595
spec 19589 57 19596
subst 5285 19563 1609 19586 19597
subst 5288 1609 1609 4792 5290
subst 5285 1843 1609 19598 19599
mp 1844 19560 19600
intro 19601
* 222 19562
* 57 1
+ 19603 19604
= 19605 0
spec 3 1593 4470
subst 5108 1594 1593 19607 4777
subst 4775 1593 1594 19608 4777
subst 4768 4769 4769 4774 19609
subst 4768 4769 1594 4770 19610
+ 1593 19604
= 19612 8896
spec 52 57 4470
refl 19612
law 19615
subst 19613 19604 1 19614 19616
+ 0 19604
= 19605 19618
= 19603 1586
refl 19603
law 19621
subst 19620 19562 57 19572 19622
refl 19605
law 19624
subst 19619 19603 1593 19623 19625
subst 19606 19612 1594 19617 19626
subst 19606 1594 1594 19611 19627
* 57 8896
+ 19603 61
= 19629 19630
spec 19594 57 19595
spec 19631 1 19632
subst 6578 19605 1594 19628 19633
subst 6579 1594 1594 4777 6581
subst 6578 1841 1594 19634 19635
mp 1842 19602 19636
intro 19637
* 1609 57
+ 17830 19639
= 19640 0
+ 1691 1609
= 19642 0
= 1837 16499
refl 1837
law 19645
subst 19644 1609 1609 4792 19646
+ 0 1609
= 19642 19648
refl 19642
law 19650
subst 19649 1691 1692 17842 19651
subst 19643 1837 1837 19647 19652
subst 19643 1837 1719 4470 19653
+ 1691 19639
= 19655 10545
spec 59 1609 4470
refl 19655
law 19658
subst 19656 19639 1609 19657 19659
+ 0 19639
= 19640 19661
refl 19640
law 19663
subst 19662 17830 1691 17855 19664
subst 19641 19655 19642 19660 19665
subst 19641 19642 1719 19654 19666
spec 17863 57 17864
subst 5152 19640 1719 19667 19668
subst 5156 1609 1609 4792 5158
subst 5152 1839 1719 19669 19670
mp 1840 19638 19671
intro 19672
= 1837 0
* 222 1835
+ 19675 5277
= 19676 0
subst 5153 1719 1719 4941 4941
+ 1713 5277
= 19679 16423
refl 19679
law 19681
subst 19680 5277 57 5278 19682
= 19676 8654
= 19675 1586
refl 19675
law 19686
subst 19685 1835 1648 4470 19687
refl 19676
law 19689
subst 19684 19675 1713 19688 19690
subst 19677 19679 1719 19683 19691
subst 19677 1719 1719 19678 19692
+ 1692 8837
+ 19675 5
= 19694 19695
+ 16482 8837
+ 19675 11
= 19697 19698
all 19699
spec 16493 1594 16494
spec 19700 1 19701
spec 19696 57 19702
subst 19674 19676 1719 19693 19703
= 1837 19648
subst 19705 1692 1692 11133 19646
subst 19674 1837 1837 19647 19706
subst 19674 1837 1719 19704 19707
mp 1838 19673 19708
intro 19709
= 1835 0
* 222 1613
+ 19712 8693
= 19713 0
= 0 1648
subst 19715 1648 1648 4926 4926
+ 1647 8693
= 19717 16478
refl 19717
law 19719
subst 19718 8693 1 8704 19720
= 19713 8708
= 19712 1586
refl 19712
law 19724
subst 19723 1613 1615 4470 19725
refl 19713
law 19727
subst 19722 19712 1647 19726 19728
subst 19714 19717 1648 19721 19729
subst 19714 1648 1648 19716 19730
+ 1637 8896
+ 19712 5
= 19732 19733
+ 10689 8896
+ 19712 11
= 19735 19736
all 19737
spec 10700 57 10701
spec 19738 1 19739
spec 19734 1 19740
subst 19711 19713 1648 19731 19741
= 1835 7186
refl 1835
law 19744
subst 19743 1594 1594 4777 19745
= 1835 8922
subst 19747 1637 1637 7204 19745
subst 19711 1835 1835 19746 19748
subst 19711 1835 1648 19742 19749
mp 1836 19710 19750
intro 19751
= 1833 0
* 222 19639
+ 19754 17543
= 19755 0
spec 3 1636 4470
subst 7257 1637 1636 19757 7204
subst 7191 1636 1637 19758 7204
subst 7179 7184 7184 7190 19759
subst 7179 7184 1637 7185 19760
+ 1636 17543
= 19762 10650
refl 19762
law 19764
subst 19763 17543 1 17563 19765
= 19755 17567
= 19754 1586
refl 19754
law 19769
subst 19768 19639 1609 19657 19770
refl 19755
law 19772
subst 19767 19754 1636 19771 19773
subst 19756 19762 1637 19766 19774
subst 19756 1637 1637 19761 19775
* 1609 8896
+ 19754 5155
= 19777 19778
spec 17586 57 17587
spec 19779 1 19780
subst 19753 19755 1637 19776 19781
= 1833 5155
refl 1833
law 19784
subst 19783 1594 1594 4777 19785
subst 19753 1833 1637 19782 19786
mp 1834 19752 19787
intro 19788
* 222 1819
* 1719 57
+ 19790 19791
= 19792 0
+ 1827 1719
= 19794 0
+ 1828 0
= 1829 19796
refl 1829
law 19798
subst 19797 1719 1719 4941 19799
+ 0 1719
= 19794 19801
= 0 1828
spec 3 1827 4470
refl 1828
law 19805
subst 19803 1828 1827 19804 19806
refl 19794
law 19808
subst 19802 1827 1828 19807 19809
subst 19795 1829 1829 19800 19810
subst 19795 1829 1811 4470 19811
+ 1827 19791
+ 1827 0
= 19813 19814
spec 59 1719 4470
refl 19813
law 19817
subst 19815 19791 1719 19816 19818
+ 0 19791
= 19792 19820
= 19790 1586
refl 19790
law 19823
subst 19822 1819 1821 4470 19824
refl 19792
law 19826
subst 19821 19790 1827 19825 19827
subst 19793 19813 19794 19819 19828
subst 19793 19794 1811 19812 19829
* 1719 8837
+ 19790 4875
= 19831 19832
* 1719 1768
* 1719 8
* 222 19835
+ 19836 4875
= 19834 19837
all 19838
spec 1774 1719 4470
spec 19839 1594 19840
spec 19833 57 19841
subst 4874 19792 1811 19830 19842
subst 4876 1609 1609 4792 4878
subst 4874 1831 1811 19843 19844
mp 1832 19789 19845
intro 19846
= 1829 0
* 222 1825
+ 19849 5277
= 19850 0
subst 4531 1811 1811 4679 4679
+ 1807 5277
= 19853 17894
refl 19853
law 19855
subst 19854 5277 57 5278 19856
= 19850 8654
= 19849 1586
refl 19849
law 19860
subst 19859 1825 1802 4470 19861
refl 19850
law 19863
subst 19858 19849 1807 19862 19864
subst 19851 19853 1811 19857 19865
subst 19851 1811 1811 19852 19866
+ 1828 16423
+ 19849 5
= 19868 19869
+ 1827 8
+ 19871 16423
+ 19849 11
= 19872 19873
all 19874
+ 19871 1576
+ 1821 20
* 222 19877
+ 19878 11
= 19876 19879
all 19880
all 19881
spec 1584 1821 4470
spec 19882 1648 19883
spec 19875 1 19884
spec 19870 57 19885
subst 19848 19850 1811 19867 19886
= 1829 19801
subst 19888 1828 1828 19806 19799
subst 19848 1829 1829 19800 19889
subst 19848 1829 1811 19887 19890
mp 1830 19847 19891
intro 19892
= 1825 0
* 222 1823
+ 19895 8693
= 19896 0
= 0 1802
subst 19898 1802 1802 4664 4664
+ 1801 8693
= 19900 10570
refl 19900
law 19902
subst 19901 8693 1 8704 19903
= 19896 8708
= 19895 1586
refl 19895
law 19907
subst 19906 1823 1752 4470 19908
refl 19896
law 19910
subst 19905 19895 1801 19909 19911
subst 19897 19900 1802 19904 19912
subst 19897 1802 1802 19899 19913
+ 1821 16478
+ 19895 5
= 19915 19916
+ 1820 8
+ 19918 16478
+ 19895 11
= 19919 19920
all 19921
+ 19918 1576
+ 1719 20
* 222 19924
+ 19925 11
= 19923 19926
all 19927
all 19928
spec 1584 1719 4470
spec 19929 1615 19930
spec 19922 1 19931
spec 19917 1 19932
subst 19894 19896 1802 19914 19933
+ 1821 0
= 1825 19935
refl 1825
law 19937
subst 19936 1648 1648 4926 19938
= 1825 16504
refl 1821
law 19941
subst 19940 1821 1821 19942 19938
subst 19894 1825 1825 19939 19943
subst 19894 1825 1802 19934 19944
mp 1826 19893 19945
intro 19946
= 1823 0
* 222 1778
+ 19949 9124
= 19950 0
= 0 1752
subst 19952 1752 1752 4649 4649
+ 1746 9124
= 19954 10633
refl 19954
law 19956
subst 19955 9124 57 9130 19957
= 19950 9134
= 19949 1586
refl 19949
law 19961
subst 19960 1778 1664 4470 19962
refl 19950
law 19964
subst 19959 19949 1746 19963 19965
subst 19951 19954 1752 19958 19966
subst 19951 1752 1752 19953 19967
+ 1719 11634
+ 19949 295
= 19969 19970
+ 1713 8
+ 19972 11634
+ 19949 11
= 19973 19974
all 19975
+ 19972 1576
+ 1648 20
* 222 19978
+ 19979 11
= 19977 19980
all 19981
all 19982
spec 1584 1648 4470
spec 19983 1598 19984
spec 19976 57 19985
spec 19971 1 19986
subst 19948 19950 1752 19968 19987
+ 1719 0
= 1823 19989
refl 1823
law 19991
subst 19990 1615 1615 4911 19992
= 1823 16546
subst 19994 1719 1719 4941 19992
subst 19948 1823 1823 19993 19995
subst 19948 1823 1752 19988 19996
mp 1824 19947 19997
intro 19998
= 1819 0
* 222 19791
* 1719 1
+ 20001 20002
= 20003 0
= 1821 0
+ 1821 1
spec 3 1821 4470
= 20006 19935
refl 20006
law 20009
subst 20008 1 1 4549 20010
= 1821 2
= 0 1821
spec 3 1820 4470
subst 20013 1821 1820 20014 19942
subst 20012 1820 1821 20015 19942
subst 20005 20006 20006 20011 20016
subst 20005 20006 1821 20007 20017
+ 1820 20002
+ 1820 0
= 20019 20020
spec 52 1719 4470
refl 20019
law 20023
subst 20021 20002 1 20022 20024
+ 0 20002
= 20003 20026
= 20001 1586
refl 20001
law 20029
subst 20028 19791 1719 19816 20030
refl 20003
law 20032
subst 20027 20001 1820 20031 20033
subst 20004 20019 1821 20025 20034
subst 20004 1821 1821 20018 20035
* 1719 8896
+ 20001 4875
= 20037 20038
spec 19839 57 19840
spec 20039 1 20040
subst 20000 20003 1821 20036 20041
= 1819 4875
refl 1819
law 20044
subst 20043 1594 1594 4777 20045
subst 20000 1819 1821 20042 20046
mp 1822 19999 20047
intro 20048
= 1817 0
* 222 1815
+ 20051 9580
= 20052 0
= 0 1714
spec 3 1713 4470
subst 20054 1714 1713 20055 7693
subst 7691 1713 1714 20056 7693
subst 7684 7685 7685 7690 20057
subst 7684 7685 1714 7686 20058
+ 1713 9580
= 20060 16423
refl 20060
law 20062
subst 20061 9580 1 9591 20063
= 20052 9595
= 20051 1586
refl 20051
law 20067
subst 20066 1815 1648 4470 20068
refl 20052
law 20070
subst 20065 20051 1713 20069 20071
subst 20053 20060 1714 20064 20072
subst 20053 1714 1714 20059 20073
* 1594 16478
+ 20051 4541
= 20075 20076
spec 9614 1615 9615
spec 20077 1 20078
subst 20050 20052 1714 20074 20079
subst 4890 1648 1648 4926 4931
subst 20050 1817 1714 20080 20081
mp 1818 20049 20082
intro 20083
= 1815 0
* 222 1788
+ 20086 9580
= 20087 0
spec 3 1647 4470
subst 19715 1648 1647 20089 4926
subst 4899 1647 1648 20090 4926
subst 4891 4892 4892 4898 20091
subst 4891 4892 1648 4893 20092
+ 1647 9580
= 20094 16478
refl 20094
law 20096
subst 20095 9580 1 9591 20097
= 20087 9595
= 20086 1586
refl 20086
law 20101
subst 20100 1788 1615 4470 20102
refl 20087
law 20104
subst 20099 20086 1647 20103 20105
subst 20088 20094 1648 20098 20106
subst 20088 1648 1648 20093 20107
* 1594 11634
+ 20086 4541
= 20109 20110
spec 9614 1598 9615
spec 20111 1 20112
subst 20085 20087 1648 20108 20113
subst 4901 1615 1615 4911 4916
subst 20085 1815 1648 20114 20115
mp 1816 20084 20116
intro 20117
* 222 4591
+ 20119 9580
= 20120 0
subst 5450 1603 1604 19566 5452
subst 5443 5444 5444 5449 20122
subst 5443 5444 1604 5445 20123
+ 1603 9580
= 20125 8837
refl 20125
law 20127
subst 20126 9580 1 9591 20128
= 20120 9595
= 20119 1586
refl 20119
law 20132
subst 20131 4591 1594 4592 20133
refl 20120
law 20135
subst 20130 20119 1603 20134 20136
subst 20121 20125 1604 20129 20137
subst 20121 1604 1604 20124 20138
* 1594 8896
+ 20119 4541
= 20140 20141
spec 9614 57 9615
spec 20142 1 20143
subst 6482 20120 1604 20139 20144
subst 4767 1594 1594 4777 4782
subst 6482 1813 1604 20145 20146
mp 1814 20118 20147
intro 20148
= 1810 0
+ 1808 9315
= 20151 0
* 222 4544
+ 20153 5277
= 20154 0
= 20154 8654
= 20153 1586
refl 20153
law 20158
subst 20157 4544 1802 4545 20159
refl 20154
law 20161
subst 20156 20153 1807 20160 20162
subst 20155 19853 1811 19857 20163
subst 20155 1811 1811 19852 20164
+ 1808 9358
+ 20153 5
= 20166 20167
+ 19117 9358
+ 20153 11
= 20169 20170
all 20171
spec 19128 1 19129
spec 20172 1 20173
spec 20168 57 20174
subst 20152 20154 1811 20165 20175
subst 4533 57 9315 9397 4537
= 1810 1570
subst 20178 1808 1808 7068 4537
subst 20150 1810 20151 20177 20179
subst 20150 20151 1811 20176 20180
mp 1812 20149 20181
intro 20182
= 1806 0
* 222 1804
+ 20185 9580
= 20186 0
= 0 1808
spec 3 1807 4470
subst 20188 1808 1807 20189 7068
subst 7066 1807 1808 20190 7068
subst 7059 7060 7060 7065 20191
subst 7059 7060 1808 7061 20192
+ 1807 9580
= 20194 17894
refl 20194
law 20196
subst 20195 9580 1 9591 20197
= 20186 9595
= 20185 1586
refl 20185
law 20201
subst 20200 1804 1802 4470 20202
refl 20186
law 20204
subst 20199 20185 1807 20203 20205
subst 20187 20194 1808 20198 20206
subst 20187 1808 1808 20193 20207
* 1594 10570
+ 20185 4541
= 20209 20210
spec 9614 1752 9615
spec 20211 1 20212
subst 20184 20186 1808 20208 20213
subst 4542 1802 1802 4664 4669
subst 20184 1806 1808 20214 20215
mp 1809 20183 20216
intro 20217
= 1804 0
* 222 1796
+ 20220 4591
= 20221 0
+ 1798 1594
= 20223 0
= 1800 10513
refl 1800
law 20226
subst 20225 1594 1594 4777 20227
= 20223 8922
refl 20223
law 20230
subst 20229 1798 1799 10523 20231
subst 20224 1800 1800 20228 20232
subst 20224 1800 1802 4470 20233
+ 1798 4591
= 20235 10530
refl 20235
law 20237
subst 20236 4591 1594 4592 20238
= 20221 9646
= 20220 1586
refl 20220
law 20242
subst 20241 1796 1747 4470 20243
refl 20221
law 20245
subst 20240 20220 1798 20244 20246
subst 20222 20235 20223 20239 20247
subst 20222 20223 1802 20234 20248
* 1594 10633
+ 20220 4541
= 20250 20251
spec 9614 1664 9615
spec 20252 57 20253
subst 20219 20221 1802 20249 20254
subst 4555 1752 1752 4649 4654
subst 20219 1804 1802 20255 20256
mp 1805 20218 20257
intro 20258
= 1800 0
+ 10562 8693
= 20261 0
= 20261 8708
refl 20261
law 20264
subst 20263 10562 1801 10579 20265
subst 20262 19900 1802 19904 20266
subst 20262 1802 1802 19899 20267
spec 10587 1 10602
subst 20260 20261 1802 20268 20269
= 1800 8922
subst 20271 1799 1799 10522 20227
subst 20260 1800 1800 20228 20272
subst 20260 1800 1802 20270 20273
mp 1803 20259 20274
intro 20275
= 1796 0
* 222 1792
+ 20278 4591
= 20279 0
+ 1735 1594
= 20281 0
= 1794 11741
refl 1794
law 20284
subst 20283 1594 1594 4777 20285
= 20281 8922
refl 20281
law 20288
subst 20287 1735 1736 11751 20289
subst 20282 1794 1794 20286 20290
subst 20282 1794 1747 4470 20291
+ 1735 4591
= 20293 11758
refl 20293
law 20295
subst 20294 4591 1594 4592 20296
= 20279 9646
= 20278 1586
refl 20278
law 20300
subst 20299 1792 1659 4470 20301
refl 20279
law 20303
subst 20298 20278 1735 20302 20304
subst 20280 20293 20281 20297 20305
subst 20280 20281 1747 20292 20306
* 1594 11909
+ 20278 4541
= 20308 20309
spec 9614 1620 9615
spec 20310 57 20311
subst 20277 20279 1747 20307 20312
subst 4564 1664 1664 4634 4639
subst 20277 1796 1747 20313 20314
mp 1797 20276 20315
intro 20316
= 1794 0
* 222 1663
+ 20319 8693
= 20320 0
subst 10624 1747 1747 10627 10627
+ 1746 8693
= 20323 10633
refl 20323
law 20325
subst 20324 8693 1 8704 20326
= 20320 8708
= 20319 1586
refl 20319
law 20330
subst 20329 1663 1664 4470 20331
refl 20320
law 20333
subst 20328 20319 1746 20332 20334
subst 20321 20323 1747 20327 20335
subst 20321 1747 1747 20322 20336
+ 1736 8896
+ 20319 5
= 20338 20339
+ 11811 8896
+ 20319 11
= 20341 20342
all 20343
spec 11822 57 11823
spec 20344 1 20345
spec 20340 1 20346
subst 20318 20320 1747 20337 20347
= 1794 8922
subst 20349 1736 1736 11750 20285
subst 20318 1794 1794 20286 20350
subst 20318 1794 1747 20348 20351
mp 1795 20317 20352
intro 20353
= 1792 0
+ 20086 4591
= 20356 0
+ 1647 1594
= 20358 0
= 1790 4894
refl 1790
law 20361
subst 20360 1594 1594 4777 20362
= 20358 8922
refl 20358
law 20365
subst 20364 1647 1648 20090 20366
subst 20359 1790 1790 20363 20367
subst 20359 1790 1659 4470 20368
+ 1647 4591
= 20370 16478
refl 20370
law 20372
subst 20371 4591 1594 4592 20373
= 20356 9646
refl 20356
law 20376
subst 20375 20086 1647 20103 20377
subst 20357 20370 20358 20374 20378
subst 20357 20358 1659 20369 20379
spec 20111 57 20112
subst 20355 20356 1659 20380 20381
subst 4573 1620 1620 4619 4624
subst 20355 1792 1659 20382 20383
mp 1793 20354 20384
intro 20385
= 1790 0
* 222 1619
+ 20388 8693
= 20389 0
subst 11902 1659 1659 11883 11883
+ 1658 8693
= 20392 11909
refl 20392
law 20394
subst 20393 8693 1 8704 20395
= 20389 8708
= 20388 1586
refl 20388
law 20399
subst 20398 1619 1620 4470 20400
refl 20389
law 20402
subst 20397 20388 1658 20401 20403
subst 20390 20392 1659 20396 20404
subst 20390 1659 1659 20391 20405
+ 1648 8896
+ 20388 5
= 20407 20408
+ 1647 8
+ 20410 8896
+ 20388 11
= 20411 20412
all 20413
+ 20410 1576
+ 1615 20
* 222 20416
+ 20417 11
= 20415 20418
all 20419
all 20420
spec 1584 1615 4470
spec 20421 57 20422
spec 20414 1 20423
spec 20409 1 20424
subst 20387 20389 1659 20406 20425
= 1790 8922
subst 20427 1648 1648 4926 20362
subst 20387 1790 1790 20363 20428
subst 20387 1790 1659 20426 20429
mp 1791 20386 20430
intro 20431
= 1788 0
+ 20119 4591
= 20434 0
+ 1603 1594
= 20436 0
= 1786 4760
refl 1786
law 20439
subst 20438 1594 1594 4777 20440
= 20436 8922
refl 20436
law 20443
subst 20442 1603 1604 19566 20444
subst 20437 1786 1786 20441 20445
subst 20437 1786 1615 4470 20446
+ 1603 4591
= 20448 8837
refl 20448
law 20450
subst 20449 4591 1594 4592 20451
= 20434 9646
refl 20434
law 20454
subst 20453 20119 1603 20134 20455
subst 20435 20448 20436 20452 20456
subst 20435 20436 1615 20447 20457
spec 20142 57 20143
subst 20433 20434 1615 20458 20459
subst 4582 1598 1598 4604 4609
subst 20433 1788 1615 20460 20461
mp 1789 20432 20462
intro 20463
= 1786 0
+ 16554 8693
= 20466 0
subst 5850 1615 1615 4911 4911
+ 1614 8693
= 20469 11634
refl 20469
law 20471
subst 20470 8693 1 8704 20472
= 20466 8708
refl 20466
law 20475
subst 20474 16554 1614 16586 20476
subst 20467 20469 1615 20473 20477
subst 20467 1615 1615 20468 20478
+ 1604 8896
+ 16554 5
= 20480 20481
spec 16598 1 16599
spec 20482 1 20483
subst 20465 20466 1615 20479 20484
= 1786 8922
subst 20486 1604 1604 5452 20440
subst 20465 1786 1786 20441 20487
subst 20465 1786 1615 20485 20488
mp 1787 20464 20489
intro 20490
= 1784 0
+ 10612 9716
= 20493 0
+ 1746 1598
= 20495 0
= 1782 4557
refl 1782
law 20498
subst 20497 1598 1598 4604 20499
= 20495 6672
refl 20495
law 20502
subst 20501 1746 1747 10628 20503
subst 20496 1782 1782 20500 20504
subst 20496 1782 1763 4470 20505
+ 1746 9716
= 20507 10633
refl 20507
law 20509
subst 20508 9716 1598 9740 20510
= 20493 9744
refl 20493
law 20513
subst 20512 10612 1746 10644 20514
subst 20494 20507 20495 20511 20515
subst 20494 20495 1763 20506 20516
spec 10653 57 10654
subst 20492 20493 1763 20517 20518
= 1784 4490
refl 1784
law 20521
subst 20520 1642 1642 11605 20522
subst 20492 1784 1763 20519 20523
mp 1785 20491 20524
intro 20525
= 1782 0
* 222 1668
+ 20528 5277
= 20529 0
= 0 1763
subst 20531 1763 1763 8585 8585
+ 1757 5277
= 20533 8619
refl 20533
law 20535
subst 20534 5277 57 5278 20536
= 20529 8654
= 20528 1586
refl 20528
law 20540
subst 20539 1668 1670 4470 20541
refl 20529
law 20543
subst 20538 20528 1757 20542 20544
subst 20530 20533 1763 20537 20545
subst 20530 1763 1763 20532 20546
+ 1747 8896
+ 20528 5
= 20548 20549
+ 1746 8
+ 20551 8896
+ 20528 11
= 20552 20553
all 20554
+ 20551 1576
+ 1664 20
* 222 20557
+ 20558 11
= 20556 20559
all 20560
all 20561
spec 1584 1664 4470
spec 20562 57 20563
spec 20555 1 20564
spec 20550 57 20565
subst 20527 20529 1763 20547 20566
= 1782 6672
subst 20568 1747 1747 10627 20499
subst 20527 1782 1782 20500 20569
subst 20527 1782 1763 20567 20570
mp 1783 20526 20571
intro 20572
= 1780 0
* 222 1776
+ 20575 9716
= 20576 0
+ 1647 1598
= 20578 0
= 1778 4894
refl 1778
law 20581
subst 20580 1598 1598 4604 20582
= 20578 6672
refl 20578
law 20585
subst 20584 1647 1648 20090 20586
subst 20579 1778 1778 20583 20587
subst 20579 1778 1664 4470 20588
+ 1647 9716
= 20590 16478
refl 20590
law 20592
subst 20591 9716 1598 9740 20593
= 20576 9744
= 20575 1586
refl 20575
law 20597
subst 20596 1776 1615 4470 20598
refl 20576
law 20600
subst 20595 20575 1647 20599 20601
subst 20577 20590 20578 20594 20602
subst 20577 20578 1664 20589 20603
* 1598 8837
+ 20575 4490
= 20605 20606
spec 9764 1594 9765
spec 20607 57 20608
subst 20574 20576 1664 20604 20609
= 1780 4490
refl 1780
law 20612
subst 20611 1609 1609 4792 20613
subst 20574 1780 1664 20610 20614
mp 1781 20573 20615
intro 20616
= 1778 0
+ 20388 5277
= 20619 0
= 0 1664
subst 20621 1664 1664 4634 4634
+ 1658 5277
= 20623 11909
refl 20623
law 20625
subst 20624 5277 57 5278 20626
= 20619 8654
refl 20619
law 20629
subst 20628 20388 1658 20401 20630
subst 20620 20623 1664 20627 20631
subst 20620 1664 1664 20622 20632
spec 20409 57 20424
subst 20618 20619 1664 20633 20634
= 1778 6672
subst 20636 1648 1648 4926 20582
subst 20618 1778 1778 20583 20637
subst 20618 1778 1664 20635 20638
mp 1779 20617 20639
intro 20640
= 1776 0
* 222 9716
+ 20643 10613
= 20644 0
spec 3 1614 4470
subst 5850 1615 1614 20646 4911
subst 4909 1614 1615 20647 4911
subst 4902 4903 4903 4908 20648
subst 4902 4903 1615 4904 20649
+ 1614 10613
= 20651 11634
refl 20651
law 20653
subst 20652 10613 1 10635 20654
= 20644 10639
= 20643 1586
refl 20643
law 20658
subst 20657 9716 1598 9740 20659
refl 20644
law 20661
subst 20656 20643 1614 20660 20662
subst 20645 20651 1615 20655 20663
subst 20645 1615 1615 20650 20664
* 1598 8896
+ 20643 4490
= 20666 20667
spec 9764 57 9765
spec 20668 1 20669
subst 20642 20644 1615 20665 20670
= 1776 4490
refl 1776
law 20673
subst 20672 1594 1594 4777 20674
subst 20642 1776 1615 20671 20675
mp 1777 20641 20676
intro 20677
+ 1575 8
* 118 20679
= 20680 0
+ 16839 16839
+ 12758 20682
* 222 412
+ 20684 154
= 0 20685
= 20685 0
+ 20682 12758
+ 16799 16799
+ 20689 16791
= 20690 0
+ 12758 16839
+ 16839 20692
+ 16791 0
+ 16799 20694
+ 16791 16800
= 20695 20696
+ 16812 11
+ 8 16817
= 20698 20699
all 20700
spec 37 16839 4470
spec 20701 12758 20702
spec 20697 16839 20703
+ 16839 12758
+ 16839 20705
+ 16799 16791
+ 16799 20707
= 20708 16800
+ 0 16799
= 16800 20710
spec 18 16839 4470
spec 20711 12758 20712
refl 20706
law 20714
subst 20709 20705 20692 20713 20715
+ 20689 0
+ 16799 16800
= 20717 20718
+ 16812 8
+ 20720 0
= 20721 20698
all 20722
spec 26 16839 4470
spec 20723 16839 20724
spec 20719 12758 20725
subst 20691 20706 20693 20716 20726
subst 20691 20693 20683 20704 20727
+ 20682 76
+ 20689 154
= 20730 20717
refl 20729
law 20732
subst 20731 76 12758 16951 20733
+ 0 154
= 20685 20735
= 20684 0
* 1592 16839
* 1592 16799
= 20739 0
* 57 16839
+ 20741 20741
* 57 16799
+ 20743 20743
= 20744 0
+ 16839 20741
+ 16799 20743
= 20747 16800
spec 62 16839 4470
refl 20746
law 20750
subst 20748 20741 16839 20749 20751
+ 0 20743
= 20744 20753
refl 20742
law 20755
subst 20754 20741 16839 20749 20756
subst 20745 20746 20682 20752 20757
spec 12616 16839 12623
subst 20740 20742 20682 20758 20759
* 1592 75
* 1592 412
= 20762 12614
refl 20761
law 20764
subst 20763 75 16839 16920 20765
* 0 412
= 20684 20767
refl 1770
law 20769
subst 20768 222 1592 9263 20770
subst 20737 20761 20738 20766 20771
subst 20737 20738 20682 20760 20772
refl 1771
law 20774
subst 20736 1770 20682 20773 20775
subst 20687 20729 20688 20734 20776
subst 20687 20688 20683 20728 20777
subst 20686 1771 20683 20778 20775
+ 0 12477
* 20 20780
+ 8 12480
* 118 20782
= 20783 0
* 20 12477
+ 76 20785
* 118 12480
+ 154 20787
= 20788 0
+ 12758 20785
+ 16791 20787
= 20791 20694
= 20787 0
+ 75 75
+ 412 412
= 20795 0
+ 16839 75
+ 16799 412
= 20798 16800
refl 20797
law 20800
subst 20799 75 16839 16920 20801
+ 0 412
= 20795 20803
refl 20794
law 20805
subst 20804 75 16839 16920 20806
subst 20796 20797 20682 20802 20807
* 118 28
+ 412 317
= 20809 20810
* 133 11
+ 2246 13714
= 20812 20813
all 20814
spec 80 20 4470
spec 20815 8 20816
spec 20811 8 20817
subst 20793 20794 20682 20808 20818
refl 20790
law 20820
subst 20792 20785 20682 20819 20821
+ 0 20787
= 20788 20823
refl 20786
law 20825
subst 20824 76 12758 16951 20826
subst 20789 20790 20683 20822 20827
* 118 11
+ 154 317
= 20829 20830
spec 20815 0 20816
spec 20831 12477 20832
subst 20784 20786 20683 20828 20833
= 20680 317
= 20679 0
+ 12477 0
+ 12480 8
= 20838 0
+ 8 16
+ 8 119
= 12497 20841
all 20842
spec 37 8 4470
spec 20843 0 20844
spec 35 8 20845
+ 8 11
+ 20 21
= 20848 28
= 28 45
spec 18 8 4470
spec 20850 0 20851
refl 20847
law 20853
subst 20849 11 16 20852 20854
spec 12496 0 12501
subst 20839 20847 20840 20855 20856
subst 20839 20840 20780 20846 20857
= 20679 16
= 1575 0
= 1575 12758
refl 1767
law 20862
subst 20861 222 1592 9263 20863
subst 20860 12719 12477 12746 20864
refl 1768
law 20866
subst 20859 1767 12477 20865 20867
subst 20836 20837 20780 20858 20868
refl 1769
law 20870
subst 20835 1768 20780 20869 20871
subst 20681 20781 20683 20834 20872
subst 20681 20683 1771 20779 20873
gen 20874
gen 20875
gen 20876
mp 1775 20678 20877
intro 20878
= 5915 0
spec 1571 1758 4470
subst 20880 1762 1763 4470 20881
= 1765 199
refl 1765
law 20884
subst 20883 1760 1758 4470 20885
subst 4486 5915 1763 20882 20886
mp 1766 20879 20887
intro 20888
= 1762 0
+ 1758 9315
= 20891 0
+ 18929 5277
= 20893 0
= 20893 8654
refl 20893
law 20896
subst 20895 18929 1757 18962 20897
subst 20894 20533 1763 20537 20898
subst 20894 1763 1763 20532 20899
+ 1758 9358
+ 18929 5
= 20901 20902
spec 18975 1 18984
spec 20903 57 20904
subst 20892 20893 1763 20900 20905
= 1762 5413
refl 1762
law 20908
subst 20907 57 9315 9397 20909
= 1762 1570
subst 20911 1758 1758 5497 20909
subst 20890 1762 20891 20910 20912
subst 20890 20891 1763 20906 20913
mp 1764 20889 20914
intro 20915
= 1760 0
s 1752
= 20918 0
spec 1571 1752 4470
subst 20919 1756 1758 4470 20920
= 1760 199
refl 1760
law 20923
subst 20922 1754 1752 4470 20924
subst 20917 20918 1758 20921 20925
mp 1761 20916 20926
intro 20927
= 1756 0
+ 1752 9315
= 20930 0
+ 1664 1
* 222 20932
+ 20933 1592
= 20934 0
+ 1746 222
= 20936 0
+ 20528 1
= 20938 0
= 1758 8619
subst 20940 1 1 4549 5497
= 20938 2
refl 20938
law 20943
subst 20942 20528 1757 20542 20944
subst 20939 1758 1758 20941 20945
subst 20939 1758 1758 16462 20946
spec 1590 1664 4470
subst 20937 20938 1758 20947 20948
+ 1746 1592
= 20950 10633
refl 20950
law 20952
subst 20951 1592 222 9264 20953
= 20934 9268
= 20933 1586
spec 3 1664 4470
refl 20933
law 20958
subst 20956 20932 1664 20957 20959
refl 20934
law 20961
subst 20955 20933 1746 20960 20962
subst 20935 20950 20936 20954 20963
subst 20935 20936 1758 20949 20964
+ 1752 9358
+ 20933 295
= 20966 20967
+ 20551 9358
+ 20933 11
= 20969 20970
all 20971
spec 20562 1 20563
spec 20972 57 20973
spec 20968 57 20974
subst 20931 20934 1758 20965 20975
+ 1752 0
= 1756 20977
refl 1756
law 20979
subst 20978 57 9315 9397 20980
= 1756 1570
subst 20982 1752 1752 4649 20980
subst 20929 1756 20930 20981 20983
subst 20929 20930 1758 20976 20984
mp 1759 20928 20985
intro 20986
= 1754 0
s 1747
= 20989 0
spec 1571 1747 4470
subst 20990 1751 1752 4470 20991
= 1754 199
refl 1754
law 20994
subst 20993 1749 1747 4470 20995
subst 20988 20989 1752 20992 20996
mp 1755 20987 20997
intro 20998
= 1751 0
+ 1747 9315
= 21001 0
+ 20933 5277
= 21003 0
+ 1746 5277
= 21005 10633
refl 21005
law 21007
subst 21006 5277 57 5278 21008
= 21003 8654
refl 21003
law 21011
subst 21010 20933 1746 20960 21012
subst 21004 21005 1752 21009 21013
subst 21004 1752 1752 19953 21014
+ 1747 9358
+ 20933 5
= 21016 21017
spec 20972 1 20973
spec 21018 57 21019
subst 21002 21003 1752 21015 21020
subst 4558 57 9315 9397 4560
= 1751 1570
subst 21023 1747 1747 10627 4560
subst 21000 1751 21001 21022 21024
subst 21000 21001 1752 21021 21025
mp 1753 20999 21026
intro 21027
= 1749 0
s 1741
= 21030 0
spec 1571 1741 4470
subst 21031 1745 1747 4470 21032
= 1749 199
refl 1749
law 21035
subst 21034 1743 1741 4470 21036
subst 21029 21030 1747 21033 21037
mp 1750 21028 21038
intro 21039
= 1745 0
+ 1741 9315
= 21042 0
* 222 11895
+ 21044 1592
= 21045 0
+ 1735 222
= 21047 0
+ 20319 1
= 21049 0
= 1747 10633
subst 21051 1 1 4549 10627
= 21049 2
refl 21049
law 21054
subst 21053 20319 1746 20332 21055
subst 21050 1747 1747 21052 21056
subst 21050 1747 1747 20322 21057
spec 1590 1659 4470
subst 21048 21049 1747 21058 21059
+ 1735 1592
= 21061 11758
refl 21061
law 21063
subst 21062 1592 222 9264 21064
= 21045 9268
= 21044 1586
refl 21044
law 21068
subst 21067 11895 1659 11896 21069
refl 21045
law 21071
subst 21066 21044 1735 21070 21072
subst 21046 21061 21047 21065 21073
subst 21046 21047 1747 21060 21074
+ 1741 9358
+ 21044 295
= 21076 21077
+ 11811 9358
+ 21044 11
= 21079 21080
all 21081
spec 11822 1 11823
spec 21082 57 21083
spec 21078 57 21084
subst 21043 21045 1747 21075 21085
+ 1741 0
= 1745 21087
refl 1745
law 21089
subst 21088 57 9315 9397 21090
= 1745 1570
refl 1741
law 21093
subst 21092 1741 1741 21094 21090
subst 21041 1745 21042 21091 21095
subst 21041 21042 1747 21086 21096
mp 1748 21040 21097
intro 21098
= 1743 0
s 1736
= 21101 0
spec 1571 1736 4470
subst 21102 1740 1741 4470 21103
= 1743 199
refl 1743
law 21106
subst 21105 1738 1736 4470 21107
subst 21100 21101 1741 21104 21108
mp 1744 21099 21109
intro 21110
= 1740 0
+ 1736 9315
= 21113 0
+ 21044 5277
= 21115 0
= 0 1741
subst 21117 1741 1741 21094 21094
+ 1735 5277
= 21119 11758
refl 21119
law 21121
subst 21120 5277 57 5278 21122
= 21115 8654
refl 21115
law 21125
subst 21124 21044 1735 21070 21126
subst 21116 21119 1741 21123 21127
subst 21116 1741 1741 21118 21128
+ 1736 9358
+ 21044 5
= 21130 21131
spec 21082 1 21083
spec 21132 57 21133
subst 21114 21115 1741 21129 21134
= 1740 11741
refl 1740
law 21137
subst 21136 57 9315 9397 21138
= 1740 1570
subst 21140 1736 1736 11750 21138
subst 21112 1740 21113 21139 21141
subst 21112 21113 1741 21135 21142
mp 1742 21111 21143
intro 21144
= 1738 0
s 1730
= 21147 0
spec 1571 1730 4470
subst 21148 1734 1736 4470 21149
= 1738 199
refl 1738
law 21152
subst 21151 1732 1730 4470 21153
subst 21146 21147 1736 21150 21154
mp 1739 21145 21155
intro 21156
= 1734 0
+ 1730 9315
= 21159 0
+ 1653 1
* 222 21161
+ 21162 1592
= 21163 0
+ 1724 222
= 21165 0
* 222 1657
+ 21167 1
= 21168 0
subst 11747 1736 1736 11750 11750
= 1736 11758
subst 21171 1 1 4549 11750
= 21168 2
= 21167 1586
refl 21167
law 21175
subst 21174 1657 1659 4470 21176
refl 21168
law 21178
subst 21173 21167 1735 21177 21179
subst 21169 1736 1736 21172 21180
subst 21169 1736 1736 21170 21181
spec 1590 1653 4470
subst 21166 21168 1736 21182 21183
+ 1724 1592
+ 1724 0
= 21185 21186
refl 21185
law 21188
subst 21187 1592 222 9264 21189
= 21163 9268
= 21162 1586
spec 3 1653 4470
refl 21162
law 21194
subst 21192 21161 1653 21193 21195
refl 21163
law 21197
subst 21191 21162 1724 21196 21198
subst 21164 21185 21165 21190 21199
subst 21164 21165 1736 21184 21200
+ 1730 9358
+ 21162 295
= 21202 21203
+ 1724 8
+ 21205 9358
+ 21162 11
= 21206 21207
all 21208
+ 21205 1576
+ 1653 20
* 222 21211
+ 21212 11
= 21210 21213
all 21214
all 21215
spec 1584 1653 4470
spec 21216 1 21217
spec 21209 57 21218
spec 21204 57 21219
subst 21160 21163 1736 21201 21220
+ 1730 0
= 1734 21222
refl 1734
law 21224
subst 21223 57 9315 9397 21225
= 1734 1570
refl 1730
law 21228
subst 21227 1730 1730 21229 21225
subst 21158 1734 21159 21226 21230
subst 21158 21159 1736 21221 21231
mp 1737 21157 21232
intro 21233
= 1732 0
s 1725
= 21236 0
spec 1571 1725 4470
subst 21237 1729 1730 4470 21238
= 1732 199
refl 1732
law 21241
subst 21240 1727 1725 4470 21242
subst 21235 21236 1730 21239 21243
mp 1733 21234 21244
intro 21245
= 1729 0
+ 1725 9315
= 21248 0
+ 21162 5277
= 21250 0
= 0 1730
subst 21252 1730 1730 21229 21229
+ 1724 5277
= 21254 21186
refl 21254
law 21256
subst 21255 5277 57 5278 21257
= 21250 8654
refl 21250
law 21260
subst 21259 21162 1724 21196 21261
subst 21251 21254 1730 21258 21262
subst 21251 1730 1730 21253 21263
+ 1725 9358
+ 21162 5
= 21265 21266
spec 21209 1 21218
spec 21267 57 21268
subst 21249 21250 1730 21264 21269
+ 1725 0
= 1729 21271
refl 1729
law 21273
subst 21272 57 9315 9397 21274
= 1729 1570
refl 1725
law 21277
subst 21276 1725 1725 21278 21274
subst 21247 1729 21248 21275 21279
subst 21247 21248 1730 21270 21280
mp 1731 21246 21281
intro 21282
= 1727 0
= 4956 0
spec 1571 1719 4470
subst 21285 1723 1725 4470 21286
= 1727 199
refl 1727
law 21289
subst 21288 1721 1719 4470 21290
subst 21284 4956 1725 21287 21291
mp 1728 21283 21292
intro 21293
= 1723 0
+ 1719 9315
= 21296 0
* 222 4892
+ 21298 1592
= 21299 0
+ 1713 222
= 21301 0
* 222 1652
+ 21303 1
= 21304 0
= 0 1725
subst 21306 1725 1725 21278 21278
= 1725 21186
subst 21308 1 1 4549 21278
= 21304 2
= 21303 1586
refl 21303
law 21312
subst 21311 1652 1653 4470 21313
refl 21304
law 21315
subst 21310 21303 1724 21314 21316
subst 21305 1725 1725 21309 21317
subst 21305 1725 1725 21307 21318
spec 1590 1648 4470
subst 21302 21304 1725 21319 21320
+ 1713 1592
= 21322 16423
refl 21322
law 21324
subst 21323 1592 222 9264 21325
= 21299 9268
= 21298 1586
refl 21298
law 21329
subst 21328 4892 1648 4893 21330
refl 21299
law 21332
subst 21327 21298 1713 21331 21333
subst 21300 21322 21301 21326 21334
subst 21300 21301 1725 21321 21335
+ 1719 9358
+ 21298 295
= 21337 21338
+ 19972 9358
+ 21298 11
= 21340 21341
all 21342
spec 19983 1 19984
spec 21343 57 21344
spec 21339 57 21345
subst 21297 21299 1725 21336 21346
= 1723 19989
refl 1723
law 21349
subst 21348 57 9315 9397 21350
= 1723 1570
subst 21352 1719 1719 4941 21350
subst 21295 1723 21296 21351 21353
subst 21295 21296 1725 21347 21354
mp 1726 21294 21355
intro 21356
= 1721 0
s 1714
= 21359 0
spec 1571 1714 4470
subst 21360 1718 1719 4470 21361
= 1721 199
refl 1721
law 21364
subst 21363 1716 1714 4470 21365
subst 21358 21359 1719 21362 21366
mp 1722 21357 21367
intro 21368
= 1718 0
+ 1714 9315
= 21371 0
+ 21298 5277
= 21373 0
= 21373 8654
refl 21373
law 21376
subst 21375 21298 1713 21331 21377
subst 21374 19679 1719 19683 21378
subst 21374 1719 1719 19678 21379
+ 1714 9358
+ 21298 5
= 21381 21382
spec 21343 1 21344
spec 21383 57 21384
subst 21372 21373 1719 21380 21385
subst 4884 57 9315 9397 4886
= 1718 1570
subst 21388 1714 1714 7693 4886
subst 21370 1718 21371 21387 21389
subst 21370 21371 1719 21386 21390
mp 1720 21369 21391
intro 21392
= 1716 0
s 1708
= 21395 0
spec 1571 1708 4470
subst 21396 1712 1714 4470 21397
= 1716 199
refl 1716
law 21400
subst 21399 1710 1708 4470 21401
subst 21394 21395 1714 21398 21402
mp 1717 21393 21403
intro 21404
= 1712 0
+ 1708 9315
= 21407 0
+ 1642 1
* 222 21409
+ 21410 1592
= 21411 0
+ 1702 222
= 21413 0
* 222 1646
+ 21415 1
= 21416 0
subst 20054 1714 1714 7693 7693
= 1714 16423
subst 21419 1 1 4549 7693
= 21416 2
= 21415 1586
refl 21415
law 21423
subst 21422 1646 1648 4470 21424
refl 21416
law 21426
subst 21421 21415 1713 21425 21427
subst 21417 1714 1714 21420 21428
subst 21417 1714 1714 21418 21429
spec 1590 1642 4470
subst 21414 21416 1714 21430 21431
+ 1702 1592
+ 1702 0
= 21433 21434
refl 21433
law 21436
subst 21435 1592 222 9264 21437
= 21411 9268
= 21410 1586
spec 3 1642 4470
refl 21410
law 21442
subst 21440 21409 1642 21441 21443
refl 21411
law 21445
subst 21439 21410 1702 21444 21446
subst 21412 21433 21413 21438 21447
subst 21412 21413 1714 21432 21448
+ 1708 9358
+ 21410 295
= 21450 21451
+ 1702 8
+ 21453 9358
+ 21410 11
= 21454 21455
all 21456
+ 21453 1576
+ 1642 20
* 222 21459
+ 21460 11
= 21458 21461
all 21462
all 21463
spec 1584 1642 4470
spec 21464 1 21465
spec 21457 57 21466
spec 21452 57 21467
subst 21408 21411 1714 21449 21468
+ 1708 0
= 1712 21470
refl 1712
law 21472
subst 21471 57 9315 9397 21473
= 1712 1570
refl 1708
law 21476
subst 21475 1708 1708 21477 21473
subst 21406 1712 21407 21474 21478
subst 21406 21407 1714 21469 21479
mp 1715 21405 21480
intro 21481
= 1710 0
s 1703
= 21484 0
spec 1571 1703 4470
subst 21485 1707 1708 4470 21486
= 1710 199
refl 1710
law 21489
subst 21488 1705 1703 4470 21490
subst 21483 21484 1708 21487 21491
mp 1711 21482 21492
intro 21493
= 1707 0
+ 1703 9315
= 21496 0
+ 21410 5277
= 21498 0
= 0 1708
subst 21500 1708 1708 21477 21477
+ 1702 5277
= 21502 21434
refl 21502
law 21504
subst 21503 5277 57 5278 21505
= 21498 8654
refl 21498
law 21508
subst 21507 21410 1702 21444 21509
subst 21499 21502 1708 21506 21510
subst 21499 1708 1708 21501 21511
+ 1703 9358
+ 21410 5
= 21513 21514
spec 21457 1 21466
spec 21515 57 21516
subst 21497 21498 1708 21512 21517
+ 1703 0
= 1707 21519
refl 1707
law 21521
subst 21520 57 9315 9397 21522
= 1707 1570
refl 1703
law 21525
subst 21524 1703 1703 21526 21522
subst 21495 1707 21496 21523 21527
subst 21495 21496 1708 21518 21528
mp 1709 21494 21529
intro 21530
= 1705 0
s 1697
= 21533 0
spec 1571 1697 4470
subst 21534 1701 1703 4470 21535
= 1705 199
refl 1705
law 21538
subst 21537 1699 1697 4470 21539
subst 21532 21533 1703 21536 21540
mp 1706 21531 21541
intro 21542
= 1701 0
+ 1697 9315
= 21545 0
* 222 7184
+ 21547 1592
= 21548 0
+ 1691 222
= 21550 0
* 222 1641
+ 21552 1
= 21553 0
= 0 1703
subst 21555 1703 1703 21526 21526
= 1703 21434
subst 21557 1 1 4549 21526
= 21553 2
= 21552 1586
refl 21552
law 21561
subst 21560 1641 1642 4470 21562
refl 21553
law 21564
subst 21559 21552 1702 21563 21565
subst 21554 1703 1703 21558 21566
subst 21554 1703 1703 21556 21567
spec 1590 1637 4470
subst 21551 21553 1703 21568 21569
+ 1691 1592
= 21571 10545
refl 21571
law 21573
subst 21572 1592 222 9264 21574
= 21548 9268
= 21547 1586
refl 21547
law 21578
subst 21577 7184 1637 7185 21579
refl 21548
law 21581
subst 21576 21547 1691 21580 21582
subst 21549 21571 21550 21575 21583
subst 21549 21550 1703 21570 21584
+ 1697 9358
+ 21547 295
= 21586 21587
+ 16482 9358
+ 21547 11
= 21589 21590
all 21591
spec 16493 1 16494
spec 21592 57 21593
spec 21588 57 21594
subst 21546 21548 1703 21585 21595
+ 1697 0
= 1701 21597
refl 1701
law 21599
subst 21598 57 9315 9397 21600
= 1701 1570
subst 21602 1697 1697 10554 21600
subst 21544 1701 21545 21601 21603
subst 21544 21545 1703 21596 21604
mp 1704 21543 21605
intro 21606
= 1699 0
s 1692
= 21609 0
spec 1571 1692 4470
subst 21610 1696 1697 4470 21611
= 1699 199
refl 1699
law 21614
subst 21613 1694 1692 4470 21615
subst 21608 21609 1697 21612 21616
mp 1700 21607 21617
intro 21618
= 1696 0
+ 1692 9315
= 21621 0
+ 21547 5277
= 21623 0
= 0 1697
subst 21625 1697 1697 10554 10554
+ 1691 5277
= 21627 10545
refl 21627
law 21629
subst 21628 5277 57 5278 21630
= 21623 8654
refl 21623
law 21633
subst 21632 21547 1691 21580 21634
subst 21624 21627 1697 21631 21635
subst 21624 1697 1697 21626 21636
+ 1692 9358
+ 21547 5
= 21638 21639
spec 21592 1 21593
spec 21640 57 21641
subst 21622 21623 1697 21637 21642
= 1696 16499
refl 1696
law 21645
subst 21644 57 9315 9397 21646
= 1696 1570
subst 21648 1692 1692 11133 21646
subst 21620 1696 21621 21647 21649
subst 21620 21621 1697 21643 21650
mp 1698 21619 21651
intro 21652
= 1694 0
s 1686
= 21655 0
spec 1571 1686 4470
subst 21656 1690 1692 4470 21657
= 1694 199
refl 1694
law 21660
subst 21659 1688 1686 4470 21661
subst 21654 21655 1692 21658 21662
mp 1695 21653 21663
intro 21664
= 1690 0
+ 1686 9315
= 21667 0
+ 1631 1
* 222 21669
+ 21670 1592
= 21671 0
+ 1680 222
= 21673 0
* 222 1635
+ 21675 1
= 21676 0
= 1692 10545
subst 21678 1 1 4549 11133
= 21676 2
= 21675 1586
refl 21675
law 21682
subst 21681 1635 1637 4470 21683
refl 21676
law 21685
subst 21680 21675 1691 21684 21686
subst 21677 1692 1692 21679 21687
subst 21677 1692 1692 11134 21688
spec 1590 1631 4470
subst 21674 21676 1692 21689 21690
+ 1680 1592
= 21692 9189
refl 21692
law 21694
subst 21693 1592 222 9264 21695
= 21671 9268
= 21670 1586
spec 3 1631 4470
refl 21670
law 21700
subst 21698 21669 1631 21699 21701
refl 21671
law 21703
subst 21697 21670 1680 21702 21704
subst 21672 21692 21673 21696 21705
subst 21672 21673 1692 21691 21706
+ 1686 9358
+ 21670 295
= 21708 21709
+ 11024 9358
+ 21670 11
= 21711 21712
all 21713
spec 11035 1 11036
spec 21714 57 21715
spec 21710 57 21716
subst 21668 21671 1692 21707 21717
= 1690 11041
refl 1690
law 21720
subst 21719 57 9315 9397 21721
= 1690 1570
subst 21723 1686 1686 11049 21721
subst 21666 1690 21667 21722 21724
subst 21666 21667 1692 21718 21725
mp 1693 21665 21726
intro 21727
= 1688 0
s 1681
= 21730 0
spec 1571 1681 4470
subst 21731 1685 1686 4470 21732
= 1688 199
refl 1688
law 21735
subst 21734 1683 1681 4470 21736
subst 21729 21730 1686 21733 21737
mp 1689 21728 21738
intro 21739
= 1685 0
+ 1681 9315
= 21742 0
+ 21670 5277
= 21744 0
= 0 1686
subst 21746 1686 1686 11049 11049
+ 1680 5277
= 21748 9189
refl 21748
law 21750
subst 21749 5277 57 5278 21751
= 21744 8654
refl 21744
law 21754
subst 21753 21670 1680 21702 21755
subst 21745 21748 1686 21752 21756
subst 21745 1686 1686 21747 21757
+ 1681 9358
+ 21670 5
= 21759 21760
spec 21714 1 21715
spec 21761 57 21762
subst 21743 21744 1686 21758 21763
= 1685 8381
refl 1685
law 21766
subst 21765 57 9315 9397 21767
= 1685 1570
subst 21769 1681 1681 8400 21767
subst 21741 1685 21742 21768 21770
subst 21741 21742 1686 21764 21771
mp 1687 21740 21772
intro 21773
= 1683 0
s 1675
= 21776 0
spec 1571 1675 4470
subst 21777 1679 1681 4470 21778
= 1683 199
refl 1683
law 21781
subst 21780 1677 1675 4470 21782
subst 21775 21776 1681 21779 21783
mp 1684 21774 21784
intro 21785
= 1679 0
+ 1675 9315
= 21788 0
* 222 5433
+ 21790 1592
= 21791 0
+ 1669 222
= 21793 0
+ 9668 1
= 21795 0
= 1681 9189
subst 21797 1 1 4549 8400
= 21795 2
refl 21795
law 21800
subst 21799 9668 1680 9682 21801
subst 21796 1681 1681 21798 21802
subst 21796 1681 1681 9672 21803
spec 1590 1626 4470
subst 21794 21795 1681 21804 21805
+ 1669 1592
= 21807 8719
refl 21807
law 21809
subst 21808 1592 222 9264 21810
= 21791 9268
= 21790 1586
refl 21790
law 21814
subst 21813 5433 1626 5434 21815
refl 21791
law 21817
subst 21812 21790 1669 21816 21818
subst 21792 21807 21793 21811 21819
subst 21792 21793 1681 21806 21820
+ 1675 9358
+ 21790 295
= 21822 21823
+ 9691 9358
+ 21790 11
= 21825 21826
all 21827
spec 9702 1 9703
spec 21828 57 21829
spec 21824 57 21830
subst 21789 21791 1681 21821 21831
+ 1675 0
= 1679 21833
refl 1679
law 21835
subst 21834 57 9315 9397 21836
= 1679 1570
subst 21838 1675 1675 11840 21836
subst 21787 1679 21788 21837 21839
subst 21787 21788 1681 21832 21840
mp 1682 21786 21841
intro 21842
= 1677 0
= 6084 0
spec 1571 1670 4470
subst 21845 1674 1675 4470 21846
= 1677 199
refl 1677
law 21849
subst 21848 1672 1670 4470 21850
subst 21844 6084 1675 21847 21851
mp 1678 21843 21852
intro 21853
= 1674 0
+ 1670 9315
= 21856 0
+ 21790 5277
= 21858 0
= 21858 8654
refl 21858
law 21861
subst 21860 21790 1669 21816 21862
subst 21859 11842 1675 11846 21863
subst 21859 1675 1675 11841 21864
+ 1670 9358
+ 21790 5
= 21866 21867
spec 21828 1 21829
spec 21868 57 21869
subst 21857 21858 1675 21865 21870
= 1674 5424
refl 1674
law 21873
subst 21872 57 9315 9397 21874
= 1674 1570
subst 21876 1670 1670 5482 21874
subst 21855 1674 21856 21875 21877
subst 21855 21856 1675 21871 21878
mp 1676 21854 21879
intro 21880
= 1672 0
s 1664
= 21883 0
spec 1571 1664 4470
subst 21884 1668 1670 4470 21885
= 1672 199
refl 1672
law 21888
subst 21887 1666 1664 4470 21889
subst 21882 21883 1670 21886 21890
mp 1673 21881 21891
intro 21892
= 1668 0
+ 1664 9315
= 21895 0
+ 1620 1
* 222 21897
+ 21898 1592
= 21899 0
+ 1658 222
= 21901 0
+ 11835 1
= 21903 0
= 1670 8719
subst 21905 1 1 4549 5482
= 21903 2
refl 21903
law 21908
subst 21907 11835 1669 11851 21909
subst 21904 1670 1670 21906 21910
subst 21904 1670 1670 16515 21911
spec 1590 1620 4470
subst 21902 21903 1670 21912 21913
+ 1658 1592
= 21915 11909
refl 21915
law 21917
subst 21916 1592 222 9264 21918
= 21899 9268
= 21898 1586
spec 3 1620 4470
refl 21898
law 21923
subst 21921 21897 1620 21922 21924
refl 21899
law 21926
subst 21920 21898 1658 21925 21927
subst 21900 21915 21901 21919 21928
subst 21900 21901 1670 21914 21929
+ 1664 9358
+ 21898 295
= 21931 21932
+ 11860 9358
+ 21898 11
= 21934 21935
all 21936
spec 11871 1 11872
spec 21937 57 21938
spec 21933 57 21939
subst 21896 21899 1670 21930 21940
+ 1664 0
= 1668 21942
refl 1668
law 21944
subst 21943 57 9315 9397 21945
= 1668 1570
subst 21947 1664 1664 4634 21945
subst 21894 1668 21895 21946 21948
subst 21894 21895 1670 21941 21949
mp 1671 21893 21950
intro 21951
= 1666 0
s 1659
= 21954 0
spec 1571 1659 4470
subst 21955 1663 1664 4470 21956
= 1666 199
refl 1666
law 21959
subst 21958 1661 1659 4470 21960
subst 21953 21954 1664 21957 21961
mp 1667 21952 21962
intro 21963
= 1663 0
+ 1659 9315
= 21966 0
+ 21898 5277
= 21968 0
= 21968 8654
refl 21968
law 21971
subst 21970 21898 1658 21925 21972
subst 21969 20623 1664 20627 21973
subst 21969 1664 1664 20622 21974
+ 1659 9358
+ 21898 5
= 21976 21977
spec 21937 1 21938
spec 21978 57 21979
subst 21967 21968 1664 21975 21980
subst 4567 57 9315 9397 4569
= 1663 1570
subst 21983 1659 1659 11883 4569
subst 21965 1663 21966 21982 21984
subst 21965 21966 1664 21981 21985
mp 1665 21964 21986
intro 21987
= 1661 0
s 1653
= 21990 0
spec 1571 1653 4470
subst 21991 1657 1659 4470 21992
= 1661 199
refl 1661
law 21995
subst 21994 1655 1653 4470 21996
subst 21989 21990 1659 21993 21997
mp 1662 21988 21998
intro 21999
= 1657 0
+ 1653 9315
= 22002 0
* 222 4903
+ 22004 1592
= 22005 0
+ 1647 222
= 22007 0
+ 20388 1
= 22009 0
= 1659 11909
subst 22011 1 1 4549 11883
= 22009 2
refl 22009
law 22014
subst 22013 20388 1658 20401 22015
subst 22010 1659 1659 22012 22016
subst 22010 1659 1659 20391 22017
spec 1590 1615 4470
subst 22008 22009 1659 22018 22019
+ 1647 1592
= 22021 16478
refl 22021
law 22023
subst 22022 1592 222 9264 22024
= 22005 9268
= 22004 1586
refl 22004
law 22028
subst 22027 4903 1615 4904 22029
refl 22005
law 22031
subst 22026 22004 1647 22030 22032
subst 22006 22021 22007 22025 22033
subst 22006 22007 1659 22020 22034
+ 1653 9358
+ 22004 295
= 22036 22037
+ 20410 9358
+ 22004 11
= 22039 22040
all 22041
spec 20421 1 20422
spec 22042 57 22043
spec 22038 57 22044
subst 22003 22005 1659 22035 22045
+ 1653 0
= 1657 22047
refl 1657
law 22049
subst 22048 57 9315 9397 22050
= 1657 1570
refl 1653
law 22053
subst 22052 1653 1653 22054 22050
subst 22001 1657 22002 22051 22055
subst 22001 22002 1659 22046 22056
mp 1660 22000 22057
intro 22058
= 1655 0
s 1648
= 22061 0
spec 1571 1648 4470
subst 22062 1652 1653 4470 22063
= 1655 199
refl 1655
law 22066
subst 22065 1650 1648 4470 22067
subst 22060 22061 1653 22064 22068
mp 1656 22059 22069
intro 22070
= 1652 0
+ 1648 9315
= 22073 0
+ 22004 5277
= 22075 0
= 0 1653
subst 22077 1653 1653 22054 22054
+ 1647 5277
= 22079 16478
refl 22079
law 22081
subst 22080 5277 57 5278 22082
= 22075 8654
refl 22075
law 22085
subst 22084 22004 1647 22030 22086
subst 22076 22079 1653 22083 22087
subst 22076 1653 1653 22078 22088
+ 1648 9358
+ 22004 5
= 22090 22091
spec 22042 1 22043
spec 22092 57 22093
subst 22074 22075 1653 22089 22094
= 1652 4894
refl 1652
law 22097
subst 22096 57 9315 9397 22098
= 1652 1570
subst 22100 1648 1648 4926 22098
subst 22072 1652 22073 22099 22101
subst 22072 22073 1653 22095 22102
mp 1654 22071 22103
intro 22104
= 1650 0
s 1642
= 22107 0
spec 1571 1642 4470
subst 22108 1646 1648 4470 22109
= 1650 199
refl 1650
law 22112
subst 22111 1644 1642 4470 22113
subst 22106 22107 1648 22110 22114
mp 1651 22105 22115
intro 22116
= 1646 0
+ 1642 9315
= 22119 0
+ 1609 1
* 222 22121
+ 22122 1592
= 22123 0
+ 1636 222
= 22125 0
+ 19712 1
= 22127 0
= 1648 16478
subst 22129 1 1 4549 4926
= 22127 2
refl 22127
law 22132
subst 22131 19712 1647 19726 22133
subst 22128 1648 1648 22130 22134
subst 22128 1648 1648 19716 22135
spec 1590 1609 4470
subst 22126 22127 1648 22136 22137
+ 1636 1592
= 22139 10650
refl 22139
law 22141
subst 22140 1592 222 9264 22142
= 22123 9268
= 22122 1586
spec 3 1609 4470
refl 22122
law 22147
subst 22145 22121 1609 22146 22148
refl 22123
law 22150
subst 22144 22122 1636 22149 22151
subst 22124 22139 22125 22143 22152
subst 22124 22125 1648 22138 22153
+ 1642 9358
+ 22122 295
= 22155 22156
+ 10689 9358
+ 22122 11
= 22158 22159
all 22160
spec 10700 1 10701
spec 22161 57 22162
spec 22157 57 22163
subst 22120 22123 1648 22154 22164
+ 1642 0
= 1646 22166
refl 1646
law 22168
subst 22167 57 9315 9397 22169
= 1646 1570
subst 22171 1642 1642 11605 22169
subst 22118 1646 22119 22170 22172
subst 22118 22119 1648 22165 22173
mp 1649 22117 22174
intro 22175
= 1644 0
= 7216 0
spec 1571 1637 4470
subst 22178 1641 1642 4470 22179
= 1644 199
refl 1644
law 22182
subst 22181 1639 1637 4470 22183
subst 22177 7216 1642 22180 22184
mp 1645 22176 22185
intro 22186
= 1641 0
+ 1637 9315
= 22189 0
+ 22122 5277
= 22191 0
= 0 1642
subst 22193 1642 1642 11605 11605
+ 1636 5277
= 22195 10650
refl 22195
law 22197
subst 22196 5277 57 5278 22198
= 22191 8654
refl 22191
law 22201
subst 22200 22122 1636 22149 22202
subst 22192 22195 1642 22199 22203
subst 22192 1642 1642 22194 22204
+ 1637 9358
+ 22122 5
= 22206 22207
spec 22161 1 22162
spec 22208 57 22209
subst 22190 22191 1642 22205 22210
= 1641 7186
refl 1641
law 22213
subst 22212 57 9315 9397 22214
= 1641 1570
subst 22216 1637 1637 7204 22214
subst 22188 1641 22189 22215 22217
subst 22188 22189 1642 22211 22218
mp 1643 22187 22219
intro 22220
= 1639 0
= 1639 199
subst 22223 1633 1631 4470 7182
subst 22222 7255 1637 7260 22224
mp 1640 22221 22225
intro 22226
= 1635 0
+ 1631 9315
= 22229 0
* 222 5444
+ 22231 1592
= 22232 0
+ 1625 222
= 22234 0
+ 17453 1
= 22236 0
= 1637 10650
subst 22238 1 1 4549 7204
= 22236 2
refl 22236
law 22241
subst 22240 17453 1636 17460 22242
subst 22237 1637 1637 22239 22243
subst 22237 1637 1637 11175 22244
spec 1590 1604 4470
subst 22235 22236 1637 22245 22246
+ 1625 1592
= 22248 8778
refl 22248
law 22250
subst 22249 1592 222 9264 22251
= 22232 9268
= 22231 1586
refl 22231
law 22255
subst 22254 5444 1604 5445 22256
refl 22232
law 22258
subst 22253 22231 1625 22257 22259
subst 22233 22248 22234 22252 22260
subst 22233 22234 1637 22247 22261
+ 1631 9358
+ 22231 295
= 22263 22264
+ 11099 9358
+ 22231 11
= 22266 22267
all 22268
spec 11110 1 11111
spec 22269 57 22270
spec 22265 57 22271
subst 22230 22232 1637 22262 22272
= 1635 11116
refl 1635
law 22275
subst 22274 57 9315 9397 22276
= 1635 1570
subst 22278 1631 1631 7269 22276
subst 22228 1635 22229 22277 22279
subst 22228 22229 1637 22273 22280
mp 1638 22227 22281
intro 22282
= 1633 0
= 1633 199
refl 1633
law 22286
subst 22285 1628 1626 4470 22287
subst 22284 6250 1631 7439 22288
mp 1634 22283 22289
intro 22290
= 1630 0
+ 1626 9315
= 22293 0
+ 22231 5277
= 22295 0
subst 7436 1631 1631 7269 7269
+ 1625 5277
= 22298 8778
refl 22298
law 22300
subst 22299 5277 57 5278 22301
= 22295 8654
refl 22295
law 22304
subst 22303 22231 1625 22257 22305
subst 22296 22298 1631 22302 22306
subst 22296 1631 1631 22297 22307
+ 1626 9358
+ 22231 5
= 22309 22310
spec 22269 1 22270
spec 22311 57 22312
subst 22294 22295 1631 22308 22313
subst 7263 57 9315 9397 7265
= 1630 1570
subst 22316 1626 1626 5467 7265
subst 22292 1630 22293 22315 22317
subst 22292 22293 1631 22314 22318
mp 1632 22291 22319
intro 22320
= 1628 0
= 1628 199
subst 22323 1622 1620 4470 6760
subst 22322 5572 1626 6810 22324
mp 1629 22321 22325
intro 22326
= 1624 0
+ 1620 9315
= 22329 0
+ 1598 1
* 222 22331
+ 22332 1592
= 22333 0
= 22333 9268
= 22332 1586
spec 3 1598 4470
refl 22332
law 22338
subst 22336 22331 1598 22337 22339
refl 22333
law 22341
subst 22335 22332 1614 22340 22342
subst 22334 16577 16557 16581 22343
subst 22334 16557 1626 16576 22344
+ 1620 9358
+ 22332 295
= 22346 22347
+ 1614 8
+ 22349 9358
+ 22332 11
= 22350 22351
all 22352
+ 22349 1576
+ 1598 20
* 222 22355
+ 22356 11
= 22354 22357
all 22358
all 22359
spec 1584 1598 4470
spec 22360 1 22361
spec 22353 57 22362
spec 22348 57 22363
subst 22330 22333 1626 22345 22364
+ 1620 0
= 1624 22366
refl 1624
law 22368
subst 22367 57 9315 9397 22369
= 1624 1570
subst 22371 1620 1620 4619 22369
subst 22328 1624 22329 22370 22372
subst 22328 22329 1626 22365 22373
mp 1627 22327 22374
intro 22375
= 1622 0
= 1622 199
subst 22378 1617 1615 4470 5562
subst 22377 5633 1620 5638 22379
mp 1623 22376 22380
intro 22381
= 1619 0
+ 1615 9315
= 22384 0
+ 22332 5277
= 22386 0
subst 5635 1620 1620 4619 4619
+ 1614 5277
= 22389 11634
refl 22389
law 22391
subst 22390 5277 57 5278 22392
= 22386 8654
refl 22386
law 22395
subst 22394 22332 1614 22340 22396
subst 22387 22389 1620 22393 22397
subst 22387 1620 1620 22388 22398
+ 1615 9358
+ 22332 5
= 22400 22401
spec 22353 1 22362
spec 22402 57 22403
subst 22385 22386 1620 22399 22404
subst 4576 57 9315 9397 4578
= 1619 1570
subst 22407 1615 1615 4911 4578
subst 22383 1619 22384 22406 22408
subst 22383 22384 1620 22405 22409
mp 1621 22382 22410
intro 22411
= 1617 0
= 1617 199
refl 1617
law 22415
subst 22414 1611 1609 4470 22416
subst 22413 5172 1615 5853 22417
mp 1618 22412 22418
intro 22419
= 1613 0
+ 1609 9315
= 22422 0
* 222 4769
+ 22424 1592
= 22425 0
+ 1603 222
= 22427 0
+ 16554 1
= 22429 0
= 1615 11634
subst 22431 1 1 4549 4911
= 22429 2
refl 22429
law 22434
subst 22433 16554 1614 16586 22435
subst 22430 1615 1615 22432 22436
subst 22430 1615 1615 20468 22437
spec 1590 1594 4470
subst 22428 22429 1615 22438 22439
+ 1603 1592
= 22441 8837
refl 22441
law 22443
subst 22442 1592 222 9264 22444
= 22425 9268
= 22424 1586
refl 22424
law 22448
subst 22447 4769 1594 4770 22449
refl 22425
law 22451
subst 22446 22424 1603 22450 22452
subst 22426 22441 22427 22445 22453
subst 22426 22427 1615 22440 22454
+ 1609 9358
+ 22424 295
= 22456 22457
+ 10744 9358
+ 22424 11
= 22459 22460
all 22461
spec 10755 1 10756
spec 22462 57 22463
spec 22458 57 22464
subst 22423 22425 1615 22455 22465
= 1613 10761
refl 1613
law 22468
subst 22467 57 9315 9397 22469
= 1613 1570
subst 22471 1609 1609 4792 22469
subst 22421 1613 22422 22470 22472
subst 22421 22422 1615 22466 22473
mp 1616 22420 22474
intro 22475
= 1611 0
= 1611 199
subst 22478 1606 1604 4470 4758
subst 22477 6019 1609 6022 22479
mp 1612 22476 22480
intro 22481
= 1608 0
+ 1604 9315
= 22484 0
+ 22424 5277
= 22486 0
+ 1603 5277
= 22488 8837
refl 22488
law 22490
subst 22489 5277 57 5278 22491
= 22486 8654
refl 22486
law 22494
subst 22493 22424 1603 22450 22495
subst 22487 22488 1609 22492 22496
subst 22487 1609 1609 11219 22497
+ 1604 9358
+ 22424 5
= 22499 22500
spec 22462 1 22463
spec 22501 57 22502
subst 22485 22486 1609 22498 22503
subst 4761 57 9315 9397 4763
= 1608 1570
subst 22506 1604 1604 5452 4763
subst 22483 1608 22484 22505 22507
subst 22483 22484 1609 22504 22508
mp 1610 22482 22509
intro 22510
= 1606 0
= 1606 199
subst 22513 1600 1598 4470 13593
subst 22512 4727 1604 6192 22514
mp 1607 22511 22515
intro 22516
= 1602 0
+ 1598 9315
= 22519 0
* 222 9124
+ 22521 1592
= 22522 0
+ 1593 222
= 22524 0
* 222 1592
+ 22526 1
= 22527 0
subst 6189 1604 1604 5452 5452
= 1604 8837
subst 22530 1 1 4549 5452
= 22527 2
= 22526 1586
refl 22526
law 22534
subst 22533 1592 1594 4470 22535
refl 22527
law 22537
subst 22532 22526 1603 22536 22538
subst 22528 1604 1604 22531 22539
subst 22528 1604 1604 22529 22540
spec 1590 57 4470
subst 22525 22527 1604 22541 22542
+ 1593 1592
= 22544 8896
refl 22544
law 22546
subst 22545 1592 222 9264 22547
= 22522 9268
= 22521 1586
spec 3 57 4470
refl 22521
law 22552
subst 22550 9124 57 22551 22553
refl 22522
law 22555
subst 22549 22521 1593 22554 22556
subst 22523 22544 22524 22548 22557
subst 22523 22524 1604 22543 22558
+ 1598 9358
+ 22521 295
= 22560 22561
+ 10800 9358
+ 22521 11
= 22563 22564
all 22565
spec 10811 1 10812
spec 22566 57 22567
spec 22562 57 22568
subst 22520 22522 1604 22559 22569
+ 1598 0
= 1602 22571
refl 1602
law 22573
subst 22572 57 9315 9397 22574
= 1602 1570
subst 22576 1598 1598 4604 22574
subst 22518 1602 22519 22575 22577
subst 22518 22519 1604 22570 22578
mp 1605 22517 22579
intro 22580
subst 12692 222 1594 4470 4717
subst 12663 4827 1598 4832 22582
mp 1601 22581 22583
intro 22584
= 1597 0
+ 1594 9315
= 22587 0
+ 22521 5277
= 22589 0
subst 4829 1598 1598 4604 4604
+ 1593 5277
= 22592 8896
refl 22592
law 22594
subst 22593 5277 57 5278 22595
= 22589 8654
refl 22589
law 22598
subst 22597 22521 1593 22554 22599
subst 22590 22592 1598 22596 22600
subst 22590 1598 1598 22591 22601
+ 1594 9358
+ 22521 5
= 22603 22604
spec 22566 1 22567
spec 22605 57 22606
subst 22588 22589 1598 22602 22607
subst 4585 57 9315 9397 4587
= 1597 1570
subst 22610 1594 1594 4777 4587
subst 22586 1597 22587 22609 22611
subst 22586 22587 1598 22608 22612
mp 1599 22585 22613
intro 22614
mp 1596 22615 5116
intro 22616
+ 9315 9315
= 22618 0
* 222 8693
+ 22620 1592
= 22621 0
+ 9314 222
= 22623 0
* 222 5277
+ 22625 1
= 22626 0
subst 5108 1594 1594 4777 4777
= 1594 8896
subst 22629 1 1 4549 4777
= 22626 2
= 22625 1586
refl 22625
law 22633
subst 22632 5277 57 5278 22634
refl 22626
law 22636
subst 22631 22625 1593 22635 22637
subst 22627 1594 1594 22630 22638
subst 22627 1594 1594 22628 22639
spec 1590 1 4470
subst 22624 22626 1594 22640 22641
+ 9314 1592
= 22643 9358
refl 22643
law 22645
subst 22644 1592 222 9264 22646
= 22621 9268
= 22620 1586
spec 6 1 4470
refl 22620
law 22651
subst 22649 8693 1 22650 22652
refl 22621
law 22654
subst 22648 22620 9314 22653 22655
subst 22622 22643 22623 22647 22656
subst 22622 22623 1594 22642 22657
+ 9315 9358
+ 22620 295
= 22659 22660
+ 10858 9358
+ 22620 11
= 22662 22663
all 22664
spec 10869 1 10870
spec 22665 57 22666
spec 22661 57 22667
subst 22619 22621 1594 22658 22668
+ 9315 57
= 22670 10875
refl 22670
law 22672
subst 22671 57 9315 9397 22673
= 1592 1570
subst 22675 57 9315 9397 9262
subst 9252 22670 22618 22674 22676
subst 9252 22618 1594 22669 22677
mp 1595 22617 22678
intro 22679
+ 1767 222
= 22681 0
+ 0 0
+ 57 22683
+ 57 22684
+ 8 57
* 222 22686
+ 22687 1
= 0 22688
= 22688 0
+ 22685 1
add0 22685
law 22692
= 22688 2
= 22687 0
* 1592 295
* 1592 12617
= 22697 0
+ 295 295
+ 12617 12617
= 22700 0
+ 0 295
+ 57 22702
+ 8 12617
+ 57 22704
= 22705 295
+ 8 295
= 22707 12669
spec 37 0 4470
spec 36 57 22709
spec 22708 0 22710
refl 22703
law 22712
subst 22706 22702 22684 22711 22713
spec 12671 0 12672
spec 12670 295 22715
subst 22701 22703 22685 22714 22716
* 57 295
+ 22718 22718
* 57 12617
+ 22720 22720
= 22721 0
+ 295 22718
+ 12617 22720
= 22724 12668
= 22720 0
+ 19562 61
+ 19562 224
= 22728 0
+ 57 61
+ 57 224
= 22731 295
spec 62 0 4470
refl 22730
law 22734
subst 22732 61 0 22733 22735
+ 0 224
= 22728 22737
spec 62 57 4470
refl 22727
law 22740
subst 22738 19562 57 22739 22741
subst 22729 22730 295 22736 22742
= 22718 22727
spec 12589 57 12590
spec 22744 0 22745
subst 22726 22727 295 22743 22746
refl 22723
law 22748
subst 22725 22718 295 22747 22749
+ 0 22720
= 22721 22751
refl 22719
law 22753
subst 22752 22718 295 22747 22754
subst 22722 22723 22699 22750 22755
spec 12616 295 12623
subst 22698 22719 22699 22756 22757
subst 22698 22699 22685 22717 22758
* 1592 1570
* 1592 22686
= 22761 12614
spec 18 0 4470
spec 17 57 22763
refl 22760
law 22765
subst 22762 1570 295 22764 22766
* 0 22686
= 22687 22768
refl 1588
law 22770
subst 22769 222 1592 9263 22771
subst 22695 22760 22696 22767 22772
subst 22695 22696 22685 22759 22773
refl 1589
law 22775
subst 22694 1588 22685 22774 22776
subst 22690 22691 22685 22693 22777
subst 22689 1589 22685 22778 22776
+ 22683 1592
+ 12477 1592
= 22781 0
+ 0 12666
+ 57 12617
+ 8 22784
= 22785 0
spec 22708 295 22710
subst 22786 22703 22685 22714 22787
+ 0 9268
+ 8 1592
+ 8 22790
= 22791 11
= 22790 0
+ 57 1570
+ 57 22686
= 22795 295
refl 22794
law 22797
subst 22796 1570 295 22764 22798
spec 22708 57 22710
subst 22793 22794 12666 22799 22800
refl 22789
law 22802
subst 22792 9268 12666 22801 22803
= 20837 20847
spec 26 0 4470
spec 25 0 22806
spec 22805 1592 22807
subst 22782 22789 22783 22804 22808
subst 22782 22783 22685 22788 22809
+ 22683 222
+ 12477 222
= 22812 20837
refl 22811
law 22814
subst 22813 222 1592 9263 22815
+ 0 222
= 22681 22817
= 1767 0
= 12719 0
= 12729 0
+ 0 61
= 12732 11
refl 22822
law 22824
subst 22823 61 0 22733 22825
= 12729 22737
refl 12615
law 22828
subst 22827 61 0 22733 22829
subst 22821 22822 22683 22826 22830
spec 12616 0 12623
subst 22820 12615 22683 22831 22832
= 1767 70
refl 1586
law 22835
subst 22834 222 1592 9263 22836
subst 22819 12614 22683 22833 22837
refl 1587
law 22839
subst 22818 1586 22683 22838 22840
subst 22682 22811 22780 22816 22841
subst 22682 22780 22685 22810 22842
subst 22682 22685 1589 22779 22843
gen 22844
mp 1591 22680 22845
intro 22846
+ 12373 20
+ 22848 1574
= 22849 0
+ 118 118
+ 20 22851
+ 20 22852
+ 8 22853
+ 0 22854
+ 133 118
* 222 22856
+ 22857 21
= 0 22858
= 22858 0
+ 22853 16
+ 118 12467
+ 118 22862
+ 8 20
+ 22863 22864
= 22865 0
+ 8 22852
+ 0 22867
+ 20 22868
+ 20 22862
+ 8 22870
+ 118 22871
= 22872 0
+ 20 22867
+ 0 22874
+ 118 22870
+ 8 22876
= 22877 11
+ 118 28
+ 20 119
= 22879 22880
+ 133 11
+ 8 134
= 22882 22883
all 22884
spec 37 20 4470
spec 22885 8 22886
spec 22881 22852 22887
refl 22875
law 22889
subst 22878 22874 22854 22888 22890
spec 22885 0 22886
spec 20842 22867 22892
subst 22873 22875 22855 22891 22893
+ 22852 16
+ 20 22895
+ 22862 22864
+ 118 22897
= 22898 119
= 22897 0
+ 8 22851
+ 0 22901
+ 20 22902
+ 20 12467
+ 8 22904
+ 118 22905
= 22906 0
+ 20 22901
+ 0 22908
+ 118 22904
+ 8 22910
= 22911 11
spec 22881 22851 22887
refl 22909
law 22914
subst 22912 22908 22867 22913 22915
spec 20842 22901 22892
subst 22907 22909 22868 22916 22917
+ 22851 16
+ 20 22919
+ 12467 22864
+ 118 22921
= 22922 119
= 22921 0
+ 8 118
+ 0 22925
+ 118 22926
+ 20 133
+ 8 22928
+ 133 22929
= 22930 0
+ 118 22925
+ 0 22932
+ 133 22928
+ 8 22934
= 22935 11
+ 133 28
+ 20 134
= 22937 22938
+ 258 11
+ 8 11996
= 22940 22941
all 22942
spec 37 118 4470
spec 22943 8 22944
spec 22939 118 22945
refl 22933
law 22947
subst 22936 22932 22901 22946 22948
spec 22943 0 22944
spec 22884 22925 22950
subst 22931 22933 22902 22949 22951
+ 118 16
+ 118 22953
+ 133 22864
+ 133 22955
= 22956 134
= 22955 0
+ 0 141
+ 8 139
= 22960 11
spec 17214 8 17215
refl 22959
law 22963
subst 22961 141 22925 22962 22964
spec 22884 8 22950
subst 22958 22959 22926 22965 22966
refl 22954
law 22968
subst 22957 22953 22926 22967 22969
+ 12467 0
+ 133 134
= 22971 22972
+ 538 0
= 22974 22940
all 22975
spec 26 118 4470
spec 22976 118 22977
spec 22973 16 22978
subst 22924 22954 22927 22970 22979
subst 22924 22927 22902 22952 22980
refl 22920
law 22982
subst 22923 22919 22902 22981 22983
+ 22862 0
+ 118 22971
= 22985 22986
+ 133 8
+ 22988 0
= 22989 22882
all 22990
spec 26 20 4470
spec 22991 22851 22992
spec 22987 16 22993
subst 22900 22920 22903 22984 22994
subst 22900 22903 22868 22918 22995
refl 22896
law 22997
subst 22899 22895 22868 22996 22998
+ 22863 0
+ 118 22985
= 23000 23001
spec 22991 22852 22992
spec 23002 16 23003
subst 22866 22896 22869 22999 23004
subst 22866 22869 22855 22894 23005
+ 22853 11
+ 22863 21
= 23008 23000
refl 23007
law 23010
subst 23009 11 16 20852 23011
+ 0 21
= 22858 23013
= 22857 0
+ 20 118
* 1592 23016
+ 118 133
* 1592 23018
= 23019 0
+ 23016 23016
+ 23018 23018
= 23022 0
+ 118 23016
+ 20 23024
+ 133 23018
+ 118 23026
= 23027 119
+ 133 119
+ 118 134
= 23029 23030
spec 22943 20 22944
spec 23031 118 23032
refl 23025
law 23034
subst 23028 23024 22852 23033 23035
+ 23018 0
= 23037 23030
spec 22991 118 22992
spec 23038 23016 23039
subst 23023 23025 22853 23036 23040
* 57 23016
+ 23042 23042
* 57 23018
+ 23044 23044
= 23045 0
+ 23016 23042
+ 23018 23044
= 23048 23037
= 23044 0
* 57 118
+ 12721 23051
+ 23051 12556
= 23053 0
+ 20 23051
+ 118 12556
= 23056 119
spec 62 118 4470
refl 23055
law 23059
subst 23057 23051 118 23058 23060
+ 0 12556
= 23053 23062
spec 62 20 4470
refl 23052
law 23065
subst 23063 12721 20 23064 23066
subst 23054 23055 23016 23061 23067
* 57 119
+ 23051 61
= 23069 23070
spec 12589 20 12590
spec 23071 118 23072
subst 23050 23052 23016 23068 23073
refl 23047
law 23075
subst 23049 23042 23016 23074 23076
+ 0 23044
= 23045 23078
refl 23043
law 23080
subst 23079 23042 23016 23074 23081
subst 23046 23047 23021 23077 23082
spec 12616 23016 12623
subst 23020 23043 23021 23083 23084
subst 23020 23021 22853 23041 23085
* 1592 1578
* 1592 22856
= 23088 12614
spec 17214 20 17215
refl 23087
law 23091
subst 23089 1578 23016 23090 23092
* 0 22856
= 22857 23094
refl 1579
law 23096
subst 23095 222 1592 9263 23097
subst 23015 23087 23017 23093 23098
subst 23015 23017 22853 23086 23099
refl 1580
law 23101
subst 23014 1579 22853 23100 23102
subst 22860 23007 22861 23012 23103
subst 22860 22861 22855 23006 23104
subst 22859 1580 22855 23105 23102
+ 0 12480
+ 22901 23107
+ 22904 22901
= 23109 0
+ 0 22853
+ 8 23111
spec 35 22853 20845
+ 22851 23107
+ 8 23114
+ 12467 22901
+ 20 23116
= 23117 28
= 23116 0
+ 20 23016
+ 0 23120
+ 118 23121
+ 118 23018
+ 8 23123
+ 133 23124
= 23125 0
+ 118 23120
+ 0 23127
+ 133 23123
+ 8 23129
= 23130 11
= 23129 0
spec 23031 23016 23032
subst 23132 23025 22853 23036 23133
refl 23128
law 23135
subst 23131 23127 22853 23134 23136
spec 22884 23120 22950
subst 23126 23128 23111 23137 23138
+ 118 23107
+ 118 23140
+ 133 22901
+ 133 23142
= 23143 134
= 23142 0
+ 118 12480
+ 0 23146
+ 133 22851
+ 8 23148
= 23149 11
= 23148 0
+ 20 1578
+ 118 22856
= 23153 119
refl 23152
law 23155
subst 23154 1578 23016 23090 23156
spec 23031 20 23032
subst 23151 23152 23120 23157 23158
refl 23147
law 23160
subst 23150 23146 23120 23159 23161
spec 22884 12480 22950
subst 23145 23147 23121 23162 23163
refl 23141
law 23165
subst 23144 23140 23121 23164 23166
spec 22973 23107 22978
subst 23119 23141 23122 23167 23168
subst 23119 23122 23111 23139 23169
refl 23115
law 23171
subst 23118 23114 23111 23170 23172
+ 22904 0
+ 20 22971
= 23174 23175
spec 12499 22851 12500
spec 23176 23107 23177
subst 23110 23115 23112 23173 23178
subst 23110 23112 22855 23113 23179
+ 22901 1576
+ 22904 1574
= 23182 23174
= 1574 0
+ 22851 8
= 23185 0
+ 20 45
spec 20842 20 22892
+ 118 141
= 23189 119
+ 0 118
= 119 23191
spec 18 20 4470
spec 23192 0 23193
refl 12495
law 23195
subst 23190 28 45 23194 23196
+ 22851 0
+ 118 119
= 23198 23199
spec 22991 20 22992
spec 23200 0 23201
subst 23186 12495 23187 23197 23202
subst 23186 23187 23107 23188 23203
= 1574 16
= 1573 0
* 1592 118
= 23207 0
+ 23051 23051
= 23209 0
+ 118 23051
= 23211 119
refl 12733
law 23213
subst 23212 12721 20 23064 23214
+ 0 23051
= 23209 23216
refl 12730
law 23218
subst 23217 12721 20 23064 23219
subst 23210 12733 12480 23215 23220
spec 12616 20 12623
subst 23208 12730 12480 23221 23222
= 1573 1021
refl 1575
law 23225
subst 23224 222 1592 9263 23226
subst 23206 12722 12480 23223 23227
refl 1576
law 23229
subst 23205 1575 12480 23228 23230
subst 23184 12494 23107 23204 23231
refl 23181
law 23233
subst 23183 1576 23107 23232 23234
+ 0 1574
= 22849 23236
= 22848 0
+ 12467 20
= 23239 0
+ 133 139
= 23241 134
refl 23189
law 23243
subst 23242 141 22925 22962 23244
spec 22973 8 22978
subst 23240 23189 22932 23245 23246
subst 23240 22932 22901 22946 23247
= 22848 45
= 12373 0
= 12635 0
= 12567 0
= 12570 134
refl 23211
law 23254
subst 23253 23051 118 23058 23255
= 12567 23062
refl 23209
law 23258
subst 23257 23051 118 23058 23259
subst 23252 23211 22851 23256 23260
spec 12616 118 12623
subst 23251 23209 22851 23261 23262
= 12373 15054
refl 1573
law 23265
subst 23264 222 1592 9263 23266
subst 23250 23207 22851 23263 23267
refl 1574
law 23269
subst 23249 1573 22851 23268 23270
subst 23238 23185 22901 23248 23271
refl 1577
law 23273
subst 23237 1574 22901 23272 23274
subst 22850 23181 23108 23235 23275
subst 22850 23108 22855 23180 23276
subst 22850 22855 1580 23106 23277
gen 23278
gen 23279
gen 23280
gen 23281
mp 1585 22847 23282
intro 23283
= 9 0
= 0 22686
refl 1570
law 23287
subst 23286 1570 295 22764 23288
= 22686 0
s 2
+ 8 1
s 23292
= 23293 199
add0 0
law 23295
refl 23291
law 23297
subst 23294 2 0 23296 23298
addS 0 1
law 23300
subst 23290 23291 199 23299 23301
subst 23286 1570 199 23302 23288
subst 23285 1570 295 22764 23303
subst 23285 295 1570 23289 23304
gen 23305
mp 1572 23284 23306
intro 23307
imp 1307 1048
all 23309
all 23310
imp 23311 13642
imp 23312 95
imp 23313 95
imp 238 23314
imp 23315 95
imp 23316 95
all 23317
imp 23318 95
imp 23319 95
all 23320
imp 23321 95
imp 23322 95
all 23323
imp 746 14718
all 23325
all 23326
imp 23327 840
imp 23328 95
imp 23329 95
imp 238 23330
imp 23331 95
imp 23332 95
all 23333
imp 23334 95
imp 23335 95
all 23336
imp 23337 95
imp 23338 95
all 23339
imp 23340 95
spec 898 118 4470
spec 23341 582 23342
* 1492 1272
* 1269 3845
+ 23344 23345
+ 1301 23346
= 175 23347
imp 23348 95
all 23349
imp 23350 95
imp 23351 1376
all 23352
all 23353
* 1356 1492
* 1301 1243
+ 23355 23356
+ 786 23357
s 23358
* 23359 8
s 23360
= 728 23361
imp 23362 95
all 23363
imp 23364 95
* 0 23361
+ 23366 118
= 20 23367
imp 23368 95
all 23369
imp 23370 95
imp 23371 95
imp 23365 23372
imp 23373 95
imp 23374 95
imp 23354 23375
imp 23376 95
imp 23377 95
imp 238 23378
imp 23379 95
imp 23380 95
all 23381
imp 23382 95
imp 23383 95
all 23384
imp 23385 95
* 1504 1269
+ 23387 0
= 23388 8
imp 23389 95
all 23390
imp 23391 95
imp 23392 95
imp 23386 23393
imp 23394 95
imp 23395 95
all 23396
imp 23397 95
imp 3489 1048
all 23399
all 23400
= 728 3513
imp 23402 95
all 23403
imp 23404 95
+ 3518 118
= 20 23406
imp 23407 95
all 23408
imp 23409 95
imp 23410 95
imp 23405 23411
imp 23412 95
imp 23413 95
imp 23401 23414
imp 23415 95
imp 23416 95
imp 238 23417
imp 23418 95
imp 23419 95
all 23420
imp 23421 95
imp 23422 95
all 23423
imp 23424 95
imp 23425 95
all 23426
spec 23341 753 23342
* 1269 1504
* 1272 3979
+ 23429 23430
+ 1492 23431
= 175 23432
imp 23433 95
all 23434
imp 23435 95
imp 23436 1376
all 23437
all 23438
s 1495
* 23440 8
s 23441
= 728 23442
imp 23443 95
all 23444
imp 23445 95
* 0 23442
+ 23447 118
= 20 23448
imp 23449 95
all 23450
imp 23451 95
imp 23452 95
imp 23446 23453
imp 23454 95
imp 23455 95
imp 23439 23456
imp 23457 95
imp 23458 95
imp 238 23459
imp 23460 95
imp 23461 95
all 23462
imp 23463 95
imp 23464 95
all 23465
imp 23466 95
* 1243 1272
+ 23468 0
= 23469 8
imp 23470 95
all 23471
imp 23472 95
imp 23473 95
imp 23467 23474
imp 23475 95
imp 23476 95
all 23477
imp 23478 95
imp 4127 1048
all 23480
all 23481
= 728 4152
imp 23483 95
all 23484
imp 23485 95
+ 4157 118
= 20 23487
imp 23488 95
all 23489
imp 23490 95
imp 23491 95
imp 23486 23492
imp 23493 95
imp 23494 95
imp 23482 23495
imp 23496 95
imp 23497 95
imp 238 23498
imp 23499 95
imp 23500 95
all 23501
imp 23502 95
imp 23503 95
all 23504
imp 23505 95
imp 23506 95
all 23507
spec 23341 1269 23342
* 1272 1243
* 1504 4128
+ 23510 23511
+ 1269 23512
= 175 23513
imp 23514 95
all 23515
imp 23516 95
imp 23517 1376
all 23518
all 23519
s 23347
* 23521 8
s 23522
= 728 23523
imp 23524 95
all 23525
imp 23526 95
* 0 23523
+ 23528 118
= 20 23529
imp 23530 95
all 23531
imp 23532 95
imp 23533 95
imp 23527 23534
imp 23535 95
imp 23536 95
imp 23520 23537
imp 23538 95
imp 23539 95
imp 238 23540
imp 23541 95
imp 23542 95
all 23543
imp 23544 95
imp 23545 95
all 23546
imp 23547 95
* 1248 1504
+ 23549 0
= 23550 8
imp 23551 95
all 23552
imp 23553 95
imp 23554 95
imp 23548 23555
imp 23556 95
imp 23557 95
all 23558
imp 23559 95
* 575 1209
s 23561
+ 23562 0
= 23563 23442
imp 23564 95
all 23565
imp 23566 95
+ 23447 23561
= 20 23568
imp 23569 95
all 23570
imp 23571 95
imp 23572 95
imp 23567 23573
imp 23574 95
imp 23575 95
imp 23439 23576
imp 23577 95
imp 23578 95
imp 238 23579
imp 23580 95
imp 23581 95
all 23582
imp 23583 95
imp 23584 95
all 23585
imp 23586 95
* 133 75
= 23469 23588
imp 23589 95
all 23590
imp 23591 95
imp 23592 95
imp 23587 23593
imp 23594 95
* 118 65
spec 23558 23596 4470
= 175 23431
imp 23598 95
all 23599
imp 23600 95
imp 23601 1376
all 23602
all 23603
s 1494
* 23605 8
s 23606
= 1211 23607
imp 23608 95
all 23609
imp 23610 95
* 0 23607
+ 23612 1209
= 20 23613
imp 23614 95
all 23615
imp 23616 95
imp 23617 95
imp 23611 23618
imp 23619 95
imp 23620 95
imp 23604 23621
imp 23622 95
imp 23623 95
imp 238 23624
imp 23625 95
imp 23626 95
all 23627
imp 23628 95
imp 23629 95
all 23630
imp 23631 95
= 175 23512
imp 23633 95
all 23634
imp 23635 95
imp 23636 1376
all 23637
all 23638
s 23346
* 23640 8
s 23641
= 728 23642
imp 23643 95
all 23644
imp 23645 95
* 0 23642
+ 23647 118
= 20 23648
imp 23649 95
all 23650
imp 23651 95
imp 23652 95
imp 23646 23653
imp 23654 95
imp 23655 95
imp 23639 23656
imp 23657 95
imp 23658 95
imp 238 23659
imp 23660 95
imp 23661 95
all 23662
imp 23663 95
imp 23664 95
all 23665
imp 23666 95
= 15361 23523
imp 23668 95
all 23669
imp 23670 95
+ 23528 15359
= 20 23672
imp 23673 95
all 23674
imp 23675 95
imp 23676 95
imp 23671 23677
imp 23678 95
imp 23679 95
imp 23520 23680
imp 23681 95
imp 23682 95
imp 238 23683
imp 23684 95
imp 23685 95
all 23686
imp 23687 95
imp 23688 95
all 23689
imp 23690 95
imp 23667 23691
+ 1272 575
= 175 23693
imp 23694 95
all 23695
imp 23696 95
imp 23697 1376
all 23698
all 23699
+ 1492 133
s 23701
* 23702 8
s 23703
= 15415 23704
imp 23705 95
all 23706
imp 23707 95
* 0 23704
+ 23709 14016
= 20 23710
imp 23711 95
all 23712
imp 23713 95
imp 23714 95
imp 23708 23715
imp 23716 95
imp 23717 95
imp 23700 23718
imp 23719 95
imp 23720 95
imp 238 23721
imp 23722 95
imp 23723 95
all 23724
imp 23725 95
imp 23726 95
all 23727
imp 23728 95
imp 2421 23729
all 23730
* 753 1356
* 786 1272
+ 23732 23733
imp 2376 1376
all 23735
all 23736
= 1327 2382
imp 23738 95
all 23739
imp 23740 95
+ 2387 575
= 20 23742
imp 23743 95
all 23744
imp 23745 95
imp 23746 95
imp 23741 23747
imp 23748 95
imp 23749 95
imp 23737 23750
imp 23751 95
imp 23752 95
imp 238 23753
imp 23754 95
imp 23755 95
all 23756
imp 23757 95
imp 23758 95
all 23759
imp 23760 95
imp 1307 1376
all 23762
all 23763
imp 23764 13642
imp 23765 95
imp 23766 95
imp 238 23767
imp 23768 95
imp 23769 95
all 23770
imp 23771 95
imp 23772 95
all 23773
imp 23774 95
+ 1504 575
= 175 23776
imp 23777 95
all 23778
imp 23779 95
imp 23780 1376
all 23781
all 23782
+ 1269 133
s 23784
* 23785 8
s 23786
= 1073 23787
imp 23788 95
all 23789
imp 23790 95
* 0 23787
+ 23792 1071
= 20 23793
imp 23794 95
all 23795
imp 23796 95
imp 23797 95
imp 23791 23798
imp 23799 95
imp 23800 95
imp 23783 23801
imp 23802 95
imp 23803 95
imp 238 23804
imp 23805 95
imp 23806 95
all 23807
imp 23808 95
imp 23809 95
all 23810
imp 23811 95
imp 2421 23812
all 23813
all 23814
imp 23775 23815
spec 13443 582 13444
spec 23816 118 23817
mp 23761 23818 4470
spec 23731 23734 23819
spec 23692 65 23820
= 175 23430
imp 23822 95
all 23823
imp 23824 95
imp 23825 1376
all 23826
all 23827
s 1493
* 23829 8
s 23830
= 728 23831
imp 23832 95
all 23833
imp 23834 95
* 0 23831
+ 23836 118
= 20 23837
imp 23838 95
all 23839
imp 23840 95
imp 23841 95
imp 23835 23842
imp 23843 95
imp 23844 95
imp 23828 23845
imp 23846 95
imp 23847 95
imp 238 23848
imp 23849 95
imp 23850 95
all 23851
imp 23852 95
imp 23853 95
all 23854
imp 23855 95
= 175 23511
imp 23857 95
all 23858
imp 23859 95
imp 23860 1376
all 23861
all 23862
s 23345
* 23864 8
s 23865
= 728 23866
imp 23867 95
all 23868
imp 23869 95
* 0 23866
+ 23871 118
= 20 23872
imp 23873 95
all 23874
imp 23875 95
imp 23876 95
imp 23870 23877
imp 23878 95
imp 23879 95
imp 23863 23880
imp 23881 95
imp 23882 95
imp 238 23883
imp 23884 95
imp 23885 95
all 23886
imp 23887 95
imp 23888 95
all 23889
imp 23890 95
= 1073 23642
imp 23892 95
all 23893
imp 23894 95
+ 23647 1071
= 20 23896
imp 23897 95
all 23898
imp 23899 95
imp 23900 95
imp 23895 23901
imp 23902 95
imp 23903 95
imp 23639 23904
imp 23905 95
imp 23906 95
imp 238 23907
imp 23908 95
imp 23909 95
all 23910
imp 23911 95
imp 23912 95
all 23913
imp 23914 95
imp 23891 23915
* 1504 1248
+ 23917 575
= 175 23918
imp 23919 95
all 23920
imp 23921 95
imp 23922 1376
all 23923
all 23924
+ 23429 133
s 23926
* 23927 8
s 23928
= 15182 23929
imp 23930 95
all 23931
imp 23932 95
* 0 23929
+ 23934 15180
= 20 23935
imp 23936 95
all 23937
imp 23938 95
imp 23939 95
imp 23933 23940
imp 23941 95
imp 23942 95
imp 23925 23943
imp 23944 95
imp 23945 95
imp 238 23946
imp 23947 95
imp 23948 95
all 23949
imp 23950 95
imp 23951 95
all 23952
imp 23953 95
imp 2421 23954
all 23955
= 175 23429
imp 23957 95
all 23958
imp 23959 95
imp 23960 1376
all 23961
all 23962
s 1491
* 23964 8
s 23965
= 625 23966
imp 23967 95
all 23968
imp 23969 95
* 0 23966
+ 23971 133
= 20 23972
imp 23973 95
all 23974
imp 23975 95
imp 23976 95
imp 23970 23977
imp 23978 95
imp 23979 95
imp 23963 23980
imp 23981 95
imp 23982 95
imp 238 23983
imp 23984 95
imp 23985 95
all 23986
imp 23987 95
imp 23988 95
all 23989
imp 23990 95
= 175 23510
imp 23992 95
all 23993
imp 23994 95
imp 23995 1376
all 23996
all 23997
s 23344
* 23999 8
s 24000
= 728 24001
imp 24002 95
all 24003
imp 24004 95
* 0 24001
+ 24006 118
= 20 24007
imp 24008 95
all 24009
imp 24010 95
imp 24011 95
imp 24005 24012
imp 24013 95
imp 24014 95
imp 23998 24015
imp 24016 95
imp 24017 95
imp 238 24018
imp 24019 95
imp 24020 95
all 24021
imp 24022 95
imp 24023 95
all 24024
imp 24025 95
* 1243 3845
+ 24027 575
= 175 24028
imp 24029 95
all 24030
imp 24031 95
imp 24032 1376
all 24033
all 24034
+ 23510 133
s 24036
* 24037 8
s 24038
= 1073 24039
imp 24040 95
all 24041
imp 24042 95
* 0 24039
+ 24044 1071
= 20 24045
imp 24046 95
all 24047
imp 24048 95
imp 24049 95
imp 24043 24050
imp 24051 95
imp 24052 95
imp 24035 24053
imp 24054 95
imp 24055 95
imp 238 24056
imp 24057 95
imp 24058 95
all 24059
imp 24060 95
imp 24061 95
all 24062
imp 24063 95
imp 2421 24064
all 24065
all 24066
imp 24026 24067
spec 13443 23732 13444
spec 24068 8 24069
imp 3617 14718
all 24071
all 24072
= 625 3640
imp 24074 95
all 24075
imp 24076 95
+ 3645 133
= 20 24078
imp 24079 95
all 24080
imp 24081 95
imp 24082 95
imp 24077 24083
imp 24084 95
imp 24085 95
imp 24073 24086
imp 24087 95
imp 24088 95
imp 238 24089
imp 24090 95
imp 24091 95
all 24092
imp 24093 95
imp 24094 95
all 24095
imp 24096 95
imp 1247 14782
all 24098
all 24099
= 728 1275
imp 24101 95
all 24102
imp 24103 95
+ 1280 118
= 20 24105
imp 24106 95
all 24107
imp 24108 95
imp 24109 95
imp 24104 24110
imp 24111 95
imp 24112 95
imp 24100 24113
imp 24114 95
imp 24115 95
imp 238 24116
imp 24117 95
imp 24118 95
all 24119
imp 24120 95
imp 24121 95
all 24122
imp 24123 95
imp 24124 24026
* 1504 575
= 175 24126
imp 24127 95
all 24128
imp 24129 95
imp 24130 1376
all 24131
all 24132
* 1269 133
s 24134
* 24135 8
s 24136
= 728 24137
imp 24138 95
all 24139
imp 24140 95
* 0 24137
+ 24142 118
= 20 24143
imp 24144 95
all 24145
imp 24146 95
imp 24147 95
imp 24141 24148
imp 24149 95
imp 24150 95
imp 24133 24151
imp 24152 95
imp 24153 95
imp 238 24154
imp 24155 95
imp 24156 95
all 24157
imp 24158 95
imp 24159 95
all 24160
imp 24161 95
imp 15155 24162
all 24163
= 3218 1330
imp 24165 95
all 24166
imp 24167 95
+ 1335 753
= 20 24169
imp 24170 95
all 24171
imp 24172 95
imp 24173 95
imp 24168 24174
imp 24175 95
imp 24176 95
imp 23764 24177
imp 24178 95
imp 24179 95
imp 238 24180
imp 24181 95
imp 24182 95
all 24183
imp 24184 95
imp 24185 95
all 24186
imp 24187 95
imp 3489 1376
all 24189
all 24190
imp 24191 23414
imp 24192 95
imp 24193 95
imp 238 24194
imp 24195 95
imp 24196 95
all 24197
imp 24198 95
imp 24199 95
all 24200
imp 24201 95
* 1243 575
= 175 24203
imp 24204 95
all 24205
imp 24206 95
imp 24207 1376
all 24208
all 24209
* 1272 133
s 24211
* 24212 8
s 24213
= 728 24214
imp 24215 95
all 24216
imp 24217 95
* 0 24214
+ 24219 118
= 20 24220
imp 24221 95
all 24222
imp 24223 95
imp 24224 95
imp 24218 24225
imp 24226 95
imp 24227 95
imp 24210 24228
imp 24229 95
imp 24230 95
imp 238 24231
imp 24232 95
imp 24233 95
all 24234
imp 24235 95
imp 24236 95
all 24237
imp 24238 95
imp 851 24239
all 24240
all 24241
imp 24202 24242
spec 13587 753 13588
spec 24243 258 24244
mp 24188 24245 4470
spec 24164 1356 24246
spec 24125 8 24247
mp 24097 24248 4470
mp 23991 24070 24249
spec 23956 23733 24250
spec 23916 0 24251
imp 4263 14718
all 24253
all 24254
= 728 4287
imp 24256 95
all 24257
imp 24258 95
+ 4292 118
= 20 24260
imp 24261 95
all 24262
imp 24263 95
imp 24264 95
imp 24259 24265
imp 24266 95
imp 24267 95
imp 24255 24268
imp 24269 95
imp 24270 95
imp 238 24271
imp 24272 95
imp 24273 95
all 24274
imp 24275 95
imp 24276 95
all 24277
imp 24278 95
imp 24279 23891
imp 14954 24239
all 24281
= 3078 3513
imp 24283 95
all 24284
imp 24285 95
+ 3518 582
= 20 24287
imp 24288 95
all 24289
imp 24290 95
imp 24291 95
imp 24286 24292
imp 24293 95
imp 24294 95
imp 24191 24295
imp 24296 95
imp 24297 95
imp 238 24298
imp 24299 95
imp 24300 95
all 24301
imp 24302 95
imp 24303 95
all 24304
imp 24305 95
imp 3617 1376
all 24307
all 24308
= 728 3640
imp 24310 95
all 24311
imp 24312 95
+ 3645 118
= 20 24314
imp 24315 95
all 24316
imp 24317 95
imp 24318 95
imp 24313 24319
imp 24320 95
imp 24321 95
imp 24309 24322
imp 24323 95
imp 24324 95
imp 238 24325
imp 24326 95
imp 24327 95
all 24328
imp 24329 95
imp 24330 95
all 24331
imp 24332 95
* 1248 575
= 175 24334
imp 24335 95
all 24336
imp 24337 95
imp 24338 1376
all 24339
all 24340
* 1504 133
s 24342
* 24343 8
s 24344
= 728 24345
imp 24346 95
all 24347
imp 24348 95
* 0 24345
+ 24350 118
= 20 24351
imp 24352 95
all 24353
imp 24354 95
imp 24355 95
imp 24349 24356
imp 24357 95
imp 24358 95
imp 24341 24359
imp 24360 95
imp 24361 95
imp 238 24362
imp 24363 95
imp 24364 95
all 24365
imp 24366 95
imp 24367 95
all 24368
imp 24369 95
imp 851 24370
all 24371
all 24372
imp 24333 24373
spec 13587 786 13588
spec 24374 133 24375
mp 24306 24376 4470
spec 24282 1272 24377
spec 24280 0 24378
mp 23506 24379 4470
mp 23856 24252 24380
mp 23632 23821 24381
mp 23587 4470 24382
= 3901 75
imp 24384 95
all 24385
imp 24386 95
= 4184 133
imp 24388 95
all 24389
imp 24390 95
= 4319 258
imp 24392 95
all 24393
imp 24394 95
= 23550 13947
imp 24396 95
all 24397
imp 24398 95
imp 4053 24399
imp 24395 24400
= 4433 575
imp 24402 95
all 24403
imp 24404 95
* 3845 20
+ 24406 0
= 24407 13972
imp 24408 95
all 24409
imp 24410 95
imp 114 24411
imp 24405 24412
all 24413
+ 3979 0
= 24415 118
imp 24416 95
all 24417
imp 24418 95
* 3979 20
+ 24420 0
= 24421 154
imp 24422 95
all 24423
imp 24424 95
imp 114 24425
imp 24419 24426
all 24427
all 24428
spec 163 1504 4470
spec 24429 118 24430
spec 24414 1269 24431
spec 24401 65 24432
mp 24391 24433 4470
= 14570 75
imp 24435 95
all 24436
imp 24437 95
= 3901 154
imp 24439 95
all 24440
imp 24441 95
= 4049 152
imp 24443 95
all 24444
imp 24445 95
imp 16029 4053
imp 24446 24447
= 4184 20
imp 24449 95
all 24450
imp 24451 95
imp 114 4188
imp 24452 24453
all 24454
spec 131 1269 4470
spec 24455 76 24456
spec 24448 65 24457
* 1248 786
* 8 24459
s 24460
+ 24461 0
= 24462 264
imp 24463 95
all 24464
imp 24465 95
+ 269 24460
= 133 24467
imp 24468 95
all 24469
imp 24470 95
imp 24471 95
imp 24466 24472
imp 24473 95
imp 257 24474
imp 4127 24475
all 24476
all 24477
= 1073 4152
imp 24479 95
all 24480
imp 24481 95
+ 4157 1071
= 20 24483
imp 24484 95
all 24485
imp 24486 95
imp 24487 95
imp 24482 24488
imp 24489 95
imp 24490 95
imp 24478 24491
imp 24492 95
imp 24493 95
imp 238 24494
imp 24495 95
imp 24496 95
all 24497
imp 24498 95
imp 24499 95
all 24500
imp 24501 95
+ 4001 0
= 24503 4152
imp 24504 95
all 24505
imp 24506 95
+ 4157 1243
= 20 24508
imp 24509 95
all 24510
imp 24511 95
imp 24512 95
imp 24507 24513
imp 24514 95
imp 24515 95
imp 4148 24516
imp 24517 95
imp 24518 95
imp 238 24519
imp 24520 95
imp 24521 95
all 24522
imp 24523 95
imp 24524 95
all 24525
imp 24526 95
+ 4150 0
= 24528 4287
imp 24529 95
all 24530
imp 24531 95
+ 4292 1248
= 20 24533
imp 24534 95
all 24535
imp 24536 95
imp 24537 95
imp 24532 24538
imp 24539 95
imp 24540 95
imp 4284 24541
imp 24542 95
imp 24543 95
imp 238 24544
imp 24545 95
imp 24546 95
all 24547
imp 24548 95
imp 24549 95
all 24550
imp 24551 95
* 3845 1356
* 8 24553
s 24554
+ 24555 0
= 24556 264
imp 24557 95
all 24558
imp 24559 95
+ 269 24554
= 133 24561
imp 24562 95
all 24563
imp 24564 95
imp 24565 95
imp 24560 24566
imp 24567 95
imp 257 24568
imp 4263 24569
all 24570
all 24571
imp 24572 24268
imp 24573 95
imp 24574 95
imp 238 24575
imp 24576 95
imp 24577 95
all 24578
imp 24579 95
imp 24580 95
all 24581
imp 24582 95
imp 24583 4053
imp 24552 24584
= 175 4264
imp 24586 95
all 24587
imp 24588 95
imp 24589 4413
all 24590
all 24591
s 3979
* 24593 8
s 24594
= 625 24595
imp 24596 95
all 24597
imp 24598 95
* 0 24595
+ 24600 133
= 20 24601
imp 24602 95
all 24603
imp 24604 95
imp 24605 95
imp 24599 24606
imp 24607 95
imp 24608 95
imp 24592 24609
imp 24610 95
imp 24611 95
imp 238 24612
imp 24613 95
imp 24614 95
all 24615
imp 24616 95
imp 24617 95
all 24618
imp 24619 95
* 3979 1301
* 8 24621
s 24622
+ 24623 0
= 24624 264
imp 24625 95
all 24626
imp 24627 95
+ 269 24622
= 133 24629
imp 24630 95
all 24631
imp 24632 95
imp 24633 95
imp 24628 24634
imp 24635 95
imp 257 24636
imp 24589 24637
all 24638
all 24639
= 728 24595
imp 24641 95
all 24642
imp 24643 95
+ 24600 118
= 20 24645
imp 24646 95
all 24647
imp 24648 95
imp 24649 95
imp 24644 24650
imp 24651 95
imp 24652 95
imp 24640 24653
imp 24654 95
imp 24655 95
imp 238 24656
imp 24657 95
imp 24658 95
all 24659
imp 24660 95
imp 24661 95
all 24662
imp 24663 95
imp 24664 114
imp 24620 24665
all 24666
v n23
* 222 24668
* 8 24669
s 24670
+ 24671 0
= 24672 264
imp 24673 95
all 24674
imp 24675 95
+ 269 24670
= 133 24677
imp 24678 95
all 24679
imp 24680 95
imp 24681 95
imp 24676 24682
imp 24683 95
imp 257 24684
imp 974 24685
all 24686
all 24687
imp 24688 1169
imp 24689 95
imp 24690 95
imp 238 24691
imp 24692 95
imp 24693 95
all 24694
imp 24695 95
imp 24696 95
all 24697
imp 24698 95
* 4128 1492
* 8 24700
s 24701
+ 24702 0
= 24703 264
imp 24704 95
all 24705
imp 24706 95
+ 269 24701
= 133 24708
imp 24709 95
all 24710
imp 24711 95
imp 24712 95
imp 24707 24713
imp 24714 95
imp 257 24715
imp 974 24716
all 24717
all 24718
imp 24719 1009
imp 24720 95
imp 24721 95
imp 238 24722
imp 24723 95
imp 24724 95
all 24725
imp 24726 95
imp 24727 95
all 24728
imp 24729 95
imp 24730 114
imp 24699 24731
all 24732
all 24733
* 1269 258
= 4179 24735
imp 24736 95
all 24737
imp 24738 95
= 4314 8
imp 24740 95
all 24741
imp 24742 95
v n24
* 222 24744
* 8 24745
s 24746
+ 24747 0
= 24748 264
imp 24749 95
all 24750
imp 24751 95
+ 269 24746
= 133 24753
imp 24754 95
all 24755
imp 24756 95
imp 24757 95
imp 24752 24758
imp 24759 95
imp 257 24760
imp 974 24761
all 24762
all 24763
imp 24764 1169
imp 24765 95
imp 24766 95
imp 238 24767
imp 24768 95
imp 24769 95
all 24770
imp 24771 95
imp 24772 95
all 24773
imp 24774 95
imp 24775 1181
all 24776
all 24777
all 24778
imp 24743 24779
* 1492 133
spec 1187 3490 4470
spec 24780 24781 24782
mp 24739 24783 4470
spec 24734 1272 24784
spec 24667 1269 24785
spec 24585 76 24786
mp 24527 24787 4470
* 8 1248
s 24789
+ 24790 0
= 24791 264
imp 24792 95
all 24793
imp 24794 95
+ 269 24789
= 133 24796
imp 24797 95
all 24798
imp 24799 95
imp 24800 95
imp 24795 24801
imp 24802 95
imp 257 24803
imp 4127 24804
all 24805
all 24806
= 1380 4152
imp 24808 95
all 24809
imp 24810 95
+ 4157 258
= 20 24812
imp 24813 95
all 24814
imp 24815 95
imp 24816 95
imp 24811 24817
imp 24818 95
imp 24819 95
imp 24807 24820
imp 24821 95
imp 24822 95
imp 238 24823
imp 24824 95
imp 24825 95
all 24826
imp 24827 95
imp 24828 95
all 24829
imp 24830 95
* 8 3845
s 24832
+ 24833 0
= 24834 264
imp 24835 95
all 24836
imp 24837 95
+ 269 24832
= 133 24839
imp 24840 95
all 24841
imp 24842 95
imp 24843 95
imp 24838 24844
imp 24845 95
imp 257 24846
imp 4263 24847
all 24848
all 24849
= 1327 4287
imp 24851 95
all 24852
imp 24853 95
+ 4292 575
= 20 24855
imp 24856 95
all 24857
imp 24858 95
imp 24859 95
imp 24854 24860
imp 24861 95
imp 24862 95
imp 24850 24863
imp 24864 95
imp 24865 95
imp 238 24866
imp 24867 95
imp 24868 95
all 24869
imp 24870 95
imp 24871 95
all 24872
imp 24873 95
= 15182 4287
imp 24875 95
all 24876
imp 24877 95
+ 4292 15180
= 20 24879
imp 24880 95
all 24881
imp 24882 95
imp 24883 95
imp 24878 24884
imp 24885 95
imp 24886 95
imp 24572 24887
imp 24888 95
imp 24889 95
imp 238 24890
imp 24891 95
imp 24892 95
all 24893
imp 24894 95
imp 24895 95
all 24896
imp 24897 95
imp 24279 24898
imp 24874 24899
* 8 3979
s 24901
+ 24902 0
= 24903 264
imp 24904 95
all 24905
imp 24906 95
+ 269 24901
= 133 24908
imp 24909 95
all 24910
imp 24911 95
imp 24912 95
imp 24907 24913
imp 24914 95
imp 257 24915
imp 24589 24916
all 24917
all 24918
imp 24919 24609
imp 24920 95
imp 24921 95
imp 238 24922
imp 24923 95
imp 24924 95
all 24925
imp 24926 95
imp 24927 95
all 24928
imp 24929 95
imp 24589 14782
all 24931
all 24932
imp 24933 24653
imp 24934 95
imp 24935 95
imp 238 24936
imp 24937 95
imp 24938 95
all 24939
imp 24940 95
imp 24941 95
all 24942
imp 24943 95
= 1211 24595
imp 24945 95
all 24946
imp 24947 95
+ 24600 1209
= 20 24949
imp 24950 95
all 24951
imp 24952 95
imp 24953 95
imp 24948 24954
imp 24955 95
imp 24956 95
imp 24640 24957
imp 24958 95
imp 24959 95
imp 238 24960
imp 24961 95
imp 24962 95
all 24963
imp 24964 95
imp 24965 95
all 24966
imp 24967 95
imp 24944 24968
imp 24930 24969
all 24970
* 8 4128
s 24972
+ 24973 0
= 24974 264
imp 24975 95
all 24976
imp 24977 95
+ 269 24972
= 133 24979
imp 24980 95
all 24981
imp 24982 95
imp 24983 95
imp 24978 24984
imp 24985 95
imp 257 24986
imp 974 24987
all 24988
all 24989
imp 24990 1169
imp 24991 95
imp 24992 95
imp 238 24993
imp 24994 95
imp 24995 95
all 24996
imp 24997 95
imp 24998 95
all 24999
imp 25000 95
imp 24719 1224
imp 25002 95
imp 25003 95
imp 238 25004
imp 25005 95
imp 25006 95
all 25007
imp 25008 95
imp 25009 95
all 25010
imp 25011 95
imp 14875 25012
imp 25001 25013
all 25014
all 25015
* 8 4264
s 25017
+ 25018 0
= 25019 264
imp 25020 95
all 25021
imp 25022 95
+ 269 25017
= 133 25024
imp 25025 95
all 25026
imp 25027 95
imp 25028 95
imp 25023 25029
imp 25030 95
imp 257 25031
imp 974 25032
all 25033
all 25034
imp 25035 1169
imp 25036 95
imp 25037 95
imp 238 25038
imp 25039 95
imp 25040 95
all 25041
imp 25042 95
imp 25043 95
all 25044
imp 25045 95
* 4264 753
* 8 25047
s 25048
+ 25049 0
= 25050 264
imp 25051 95
all 25052
imp 25053 95
+ 269 25048
= 133 25055
imp 25056 95
all 25057
imp 25058 95
imp 25059 95
imp 25054 25060
imp 25061 95
imp 257 25062
imp 974 25063
all 25064
all 25065
imp 25066 1224
imp 25067 95
imp 25068 95
imp 238 25069
imp 25070 95
imp 25071 95
all 25072
imp 25073 95
imp 25074 95
all 25075
imp 25076 95
imp 1020 25077
imp 25046 25078
all 25079
all 25080
all 25081
spec 1241 1492 4470
spec 25082 133 25083
spec 25016 1272 25084
spec 24971 20 25085
spec 24900 0 25086
imp 574 24847
all 25088
all 25089
= 1327 4689
imp 25091 95
all 25092
imp 25093 95
+ 4694 575
= 20 25095
imp 25096 95
all 25097
imp 25098 95
imp 25099 95
imp 25094 25100
imp 25101 95
imp 25102 95
imp 25090 25103
imp 25104 95
imp 25105 95
imp 238 25106
imp 25107 95
imp 25108 95
all 25109
imp 25110 95
imp 25111 95
all 25112
imp 25113 95
* 1301 1356
= 0 1504
refl 1272
law 25117
subst 25116 1272 25115 4470 25118
imp 3617 14782
all 25120
all 25121
imp 25122 8049
imp 25123 95
imp 25124 95
imp 238 25125
imp 25126 95
imp 25127 95
all 25128
imp 25129 95
imp 25130 95
all 25131
imp 25132 95
imp 1247 14847
all 25134
all 25135
imp 25136 24113
imp 25137 95
imp 25138 95
imp 238 25139
imp 25140 95
imp 25141 95
all 25142
imp 25143 95
imp 25144 95
all 25145
imp 25146 95
* 1248 1243
= 175 25148
imp 25149 95
all 25150
imp 25151 95
imp 25152 24847
all 25153
all 25154
* 1504 1272
s 25156
* 25157 8
s 25158
= 728 25159
imp 25160 95
all 25161
imp 25162 95
* 0 25159
+ 25164 118
= 20 25165
imp 25166 95
all 25167
imp 25168 95
imp 25169 95
imp 25163 25170
imp 25171 95
imp 25172 95
imp 25155 25173
imp 25174 95
imp 25175 95
imp 238 25176
imp 25177 95
imp 25178 95
all 25179
imp 25180 95
imp 25181 95
all 25182
imp 25183 95
imp 25147 25184
* 3845 575
= 175 25186
imp 25187 95
all 25188
imp 25189 95
imp 25190 24916
all 25191
all 25192
* 1243 133
s 25194
* 25195 8
s 25196
= 728 25197
imp 25198 95
all 25199
imp 25200 95
* 0 25197
+ 25202 118
= 20 25203
imp 25204 95
all 25205
imp 25206 95
imp 25207 95
imp 25201 25208
imp 25209 95
imp 25210 95
imp 25193 25211
imp 25212 95
imp 25213 95
imp 238 25214
imp 25215 95
imp 25216 95
all 25217
imp 25218 95
imp 25219 95
all 25220
imp 25221 95
imp 15405 25222
all 25223
imp 1247 24804
all 25225
all 25226
= 3364 1275
imp 25228 95
all 25229
imp 25230 95
+ 1280 786
= 20 25232
imp 25233 95
all 25234
imp 25235 95
imp 25236 95
imp 25231 25237
imp 25238 95
imp 25239 95
imp 25227 25240
imp 25241 95
imp 25242 95
imp 238 25243
imp 25244 95
imp 25245 95
all 25246
imp 25247 95
imp 25248 95
all 25249
imp 25250 95
imp 3844 24847
all 25252
all 25253
= 728 3868
imp 25255 95
all 25256
imp 25257 95
+ 3873 118
= 20 25259
imp 25260 95
all 25261
imp 25262 95
imp 25263 95
imp 25258 25264
imp 25265 95
imp 25266 95
imp 25254 25267
imp 25268 95
imp 25269 95
imp 238 25270
imp 25271 95
imp 25272 95
all 25273
imp 25274 95
imp 25275 95
all 25276
imp 25277 95
* 3979 575
= 175 25279
imp 25280 95
all 25281
imp 25282 95
imp 25283 24987
all 25284
all 25285
* 1248 133
s 25287
* 25288 8
s 25289
= 728 25290
imp 25291 95
all 25292
imp 25293 95
* 0 25290
+ 25295 118
= 20 25296
imp 25297 95
all 25298
imp 25299 95
imp 25300 95
imp 25294 25301
imp 25302 95
imp 25303 95
imp 25286 25304
imp 25305 95
imp 25306 95
imp 238 25307
imp 25308 95
imp 25309 95
all 25310
imp 25311 95
imp 25312 95
all 25313
imp 25314 95
imp 851 25315
all 25316
all 25317
imp 25278 25318
imp 746 24916
all 25320
all 25321
imp 25322 840
imp 25323 95
imp 25324 95
imp 238 25325
imp 25326 95
imp 25327 95
all 25328
imp 25329 95
imp 25330 95
all 25331
imp 25332 95
imp 1114 25032
all 25334
all 25335
imp 25336 1135
imp 25337 95
imp 25338 95
imp 238 25339
imp 25340 95
imp 25341 95
all 25342
imp 25343 95
imp 25344 95
all 25345
imp 25346 95
imp 851 25347
all 25348
all 25349
imp 25333 25350
all 25351
spec 1152 1492 4470
spec 25352 1301 25353
spec 25319 575 25354
mp 25251 25355 4470
spec 25224 1356 25356
spec 25185 20 25357
mp 25133 25358 4470
subst 25114 25115 1272 25119 25359
mp 24831 25087 25360
mp 23506 25361 4470
mp 24502 24788 25362
mp 24442 24458 25363
= 13735 2246
imp 25365 95
all 25366
imp 25367 95
imp 114 25368
imp 14702 25369
all 25370
= 2693 118
imp 25372 95
all 25373
imp 25374 95
* 575 20
+ 25376 0
= 25377 154
imp 25378 95
all 25379
imp 25380 95
imp 114 25381
imp 25375 25382
all 25383
all 25384
spec 163 20 4470
spec 25385 8 25386
spec 25371 0 25387
spec 160 0 25388
= 1327 1275
imp 25390 95
all 25391
imp 25392 95
+ 1280 575
= 20 25394
imp 25395 95
all 25396
imp 25397 95
imp 25398 95
imp 25393 25399
imp 25400 95
imp 25401 95
imp 25136 25402
imp 25403 95
imp 25404 95
imp 238 25405
imp 25406 95
imp 25407 95
all 25408
imp 25409 95
imp 25410 95
all 25411
imp 25412 95
imp 24124 698
imp 25413 25414
imp 3844 14896
all 25416
all 25417
= 625 3868
imp 25419 95
all 25420
imp 25421 95
+ 3873 133
= 20 25423
imp 25424 95
all 25425
imp 25426 95
imp 25427 95
imp 25422 25428
imp 25429 95
imp 25430 95
imp 25418 25431
imp 25432 95
imp 25433 95
imp 238 25434
imp 25435 95
imp 25436 95
all 25437
imp 25438 95
imp 25439 95
all 25440
imp 25441 95
imp 3844 14847
all 25443
all 25444
imp 25445 25267
imp 25446 95
imp 25447 95
imp 238 25448
imp 25449 95
imp 25450 95
all 25451
imp 25452 95
imp 25453 95
all 25454
imp 25455 95
imp 25456 114
imp 25442 25457
all 25458
imp 14924 114
imp 15304 25460
all 25461
all 25462
= 2991 575
imp 25464 95
all 25465
imp 25466 95
imp 974 15539
all 25468
all 25469
imp 25470 1169
imp 25471 95
imp 25472 95
imp 238 25473
imp 25474 95
imp 25475 95
all 25476
imp 25477 95
imp 25478 95
all 25479
imp 25480 95
imp 25481 1181
all 25482
all 25483
all 25484
imp 3138 25485
spec 1187 575 4470
spec 25486 258 25487
mp 25467 25488 4470
spec 25463 1356 25489
spec 25459 20 25490
spec 25415 8 25491
mp 25133 25492 4470
mp 24097 25493 4470
mp 123 25389 25494
spec 98 0 4470
mp 98 25495 25496
mp 24438 25364 25497
mp 24387 24434 25498
mp 23592 24383 25499
intro 25500
mp 23595 23597 25501
intro 25502
mp 23560 4470 25503
intro 25504
gen 25505
mp 23508 23509 25506
intro 25507
dne 25508
mp 23479 4470 25509
intro 25510
gen 25511
mp 23427 23428 25512
intro 25513
dne 25514
mp 23398 4470 25515
intro 25516
gen 25517
mp 23324 23343 25518
intro 25519
dne 25520
intro 25521
intro 25522
intro 25523
intro 25524
intro 25525
intro 25526
intro 25527
intro 25528
intro 25529
gen 25530
gen 25531
gen 25532
gen 25533
gen 25534
gen 25535
gen 25536
gen 25537
gen 25538
gen 25539
gen 25540
gen 25541
gen 25542
mp 1569 23308 25543
intro 25544
imp 15011 1048
all 25546
all 25547
imp 25548 15626
imp 25549 95
imp 25550 95
imp 238 25551
imp 25552 95
imp 25553 95
all 25554
imp 25555 95
imp 25556 95
all 25557
imp 25558 95
imp 15011 1205
all 25560
all 25561
= 1211 15017
imp 25563 95
all 25564
imp 25565 95
+ 15022 1209
= 20 25567
imp 25568 95
all 25569
imp 25570 95
imp 25571 95
imp 25566 25572
imp 25573 95
imp 25574 95
imp 25562 25575
imp 25576 95
imp 25577 95
imp 238 25578
imp 25579 95
imp 25580 95
all 25581
imp 25582 95
imp 25583 95
all 25584
imp 25585 95
imp 15042 25586
imp 25559 25587
all 25588
all 25589
imp 1239 25590
all 25591
imp 15675 15656
imp 25593 95
imp 25594 95
imp 238 25595
imp 25596 95
imp 25597 95
all 25598
imp 25599 95
imp 25600 95
all 25601
imp 25602 95
* 8 1302
s 25604
+ 25605 0
= 25606 264
imp 25607 95
all 25608
imp 25609 95
+ 269 25604
= 133 25611
imp 25612 95
all 25613
imp 25614 95
imp 25615 95
imp 25610 25616
imp 25617 95
imp 257 25618
imp 242 25619
all 25620
all 25621
= 1211 225
imp 25623 95
all 25624
imp 25625 95
+ 230 1209
= 20 25627
imp 25628 95
all 25629
imp 25630 95
imp 25631 95
imp 25626 25632
imp 25633 95
imp 25634 95
imp 25622 25635
imp 25636 95
imp 25637 95
imp 238 25638
imp 25639 95
imp 25640 95
all 25641
imp 25642 95
imp 25643 95
all 25644
imp 25645 95
imp 14997 25646
imp 25603 25647
all 25648
all 25649
ind 1239
imp 242 1205
all 25652
all 25653
imp 25654 931
imp 25655 95
imp 25656 95
imp 238 25657
imp 25658 95
imp 25659 95
all 25660
imp 25661 95
imp 25662 95
all 25663
imp 25664 95
= 0 75
= 70 57
imp 242 1048
all 25668
all 25669
imp 25670 931
imp 25671 95
imp 25672 95
imp 238 25673
imp 25674 95
imp 25675 95
all 25676
imp 25677 95
imp 25678 95
all 25679
imp 25680 95
imp 25681 943
spec 945 118 4470
spec 25682 8 25683
mp 25603 25684 4470
subst 2214 8 57 25685 14493
= 61 57
subst 25687 57 0 15691 22739
subst 25667 57 8 25686 25688
refl 65
law 25690
subst 25666 65 57 25689 25691
spec 293 412 4470
subst 25665 57 65 25692 25693
intro 25694
intro 25695
gen 25696
gen 25697
mp 25650 25651 25698
imp 14759 15801
imp 25700 95
imp 25701 95
all 25702
imp 15709 14718
all 25704
all 25705
imp 25706 15729
imp 25707 95
imp 25708 95
imp 238 25709
imp 25710 95
imp 25711 95
all 25712
imp 25713 95
imp 25714 95
all 25715
imp 25716 95
imp 14823 15788
imp 25718 95
imp 25719 95
all 25720
imp 25721 95
imp 25717 25722
spec 15905 20 15906
spec 25723 8 25724
mp 25559 25725 4470
* 1356 786
* 8 25727
s 25728
+ 25729 0
= 25730 264
imp 25731 95
all 25732
imp 25733 95
+ 269 25728
= 133 25735
imp 25736 95
all 25737
imp 25738 95
imp 25739 95
imp 25734 25740
imp 25741 95
imp 257 25742
imp 15709 25743
all 25744
all 25745
s 13923
+ 25747 0
= 25748 15715
imp 25749 95
all 25750
imp 25751 95
+ 15720 13923
= 20 25753
imp 25754 95
all 25755
imp 25756 95
imp 25757 95
imp 25752 25758
imp 25759 95
imp 25760 95
imp 25746 25761
imp 25762 95
imp 25763 95
imp 238 25764
imp 25765 95
imp 25766 95
all 25767
imp 25768 95
imp 25769 95
all 25770
imp 25771 95
* 8 25115
s 25773
+ 25774 0
= 25775 264
imp 25776 95
all 25777
imp 25778 95
+ 269 25773
= 133 25780
imp 25781 95
all 25782
imp 25783 95
imp 25784 95
imp 25779 25785
imp 25786 95
imp 257 25787
imp 15833 25788
all 25789
all 25790
s 13962
+ 25792 0
= 25793 15839
imp 25794 95
all 25795
imp 25796 95
+ 15844 13962
= 20 25798
imp 25799 95
all 25800
imp 25801 95
imp 25802 95
imp 25797 25803
imp 25804 95
imp 25805 95
imp 25791 25806
imp 25807 95
imp 25808 95
imp 238 25809
imp 25810 95
imp 25811 95
all 25812
imp 25813 95
imp 25814 95
all 25815
imp 25816 95
= 175 2380
imp 25818 95
all 25819
imp 25820 95
* 1492 1301
* 8 25822
s 25823
+ 25824 0
= 25825 264
imp 25826 95
all 25827
imp 25828 95
+ 269 25823
= 133 25830
imp 25831 95
all 25832
imp 25833 95
imp 25834 95
imp 25829 25835
imp 25836 95
imp 257 25837
imp 25821 25838
all 25839
all 25840
s 1381
* 25842 8
s 25843
= 728 25844
imp 25845 95
all 25846
imp 25847 95
* 0 25844
+ 25849 118
= 20 25850
imp 25851 95
all 25852
imp 25853 95
imp 25854 95
imp 25848 25855
imp 25856 95
imp 25857 95
imp 25841 25858
imp 25859 95
imp 25860 95
imp 238 25861
imp 25862 95
imp 25863 95
all 25864
imp 25865 95
imp 25866 95
all 25867
imp 25868 95
* 65 13962
= 0 1209
* 75 13989
= 1021 25872
refl 118
law 25874
subst 13678 118 900 4470 25875
* 20 582
* 25877 0
= 25878 25872
subst 2194 20 12661 4470 14542
* 25877 900
= 25881 0
* 258 575
* 8 25883
* 0 25884
= 0 25872
= 25872 0
* 70 25883
* 16839 0
* 8 76
= 25889 25890
spec 92 0 4470
spec 91 8 25892
spec 25891 25883 25893
* 70 13962
* 16839 13989
= 25896 25889
* 582 0
= 25898 15896
spec 72 575 4470
spec 25899 258 25900
refl 25895
law 25902
subst 25897 13962 25883 25901 25903
* 0 13989
= 25872 25905
spec 72 8 4470
spec 16949 0 25907
refl 25870
law 25909
subst 25906 65 70 25908 25910
subst 25887 25895 25888 25904 25911
subst 25887 25888 25885 25894 25912
subst 25886 25870 25885 25913 25910
* 0 25883
* 8 25915
* 575 582
* 8 25917
* 20 25918
= 25919 0
* 65 25883
* 75 25917
* 0 25917
= 25922 25923
refl 25921
law 25925
subst 25924 65 70 25908 25926
= 0 25922
* 154 0
= 25929 23596
all 25930
spec 92 8 4470
spec 25931 0 25932
spec 90 25883 25933
subst 25928 25921 25916 25934 25926
subst 25920 25921 25888 25927 25935
subst 25920 25888 25885 25894 25936
* 575 12661
* 8 25938
* 582 900
* 20 25940
= 25941 76
= 25940 0
* 0 13962
* 8 13989
= 25945 65
refl 25944
law 25947
subst 25946 13962 25883 25901 25948
* 15786 258
* 821 0
* 8 25898
= 25951 25952
spec 91 575 25892
spec 25953 258 25954
* 575 0
* 25956 258
* 13999 575
= 25958 15786
spec 25899 0 25900
refl 25957
law 25961
subst 25959 25956 15786 25960 25962
= 0 25958
* 13999 0
* 582 65
= 25965 25966
* 14026 0
* 753 65
= 25968 25969
all 25970
spec 92 575 4470
spec 25971 0 25972
spec 25967 258 25973
subst 25964 25957 25938 25974 25962
subst 25943 25957 25950 25963 25975
subst 25943 25950 25944 25955 25976
subst 25943 25944 25915 25949 25977
refl 25939
law 25979
subst 25942 25938 25915 25978 25980
* 20 25898
= 25878 25982
spec 25931 575 25932
spec 25983 12661 25984
subst 25882 25939 25916 25981 25985
subst 25882 25916 25885 25937 25986
subst 25882 25885 25870 25914 25987
subst 25879 12661 20 25880 25988
subst 25873 900 118 25876 25989
refl 412
law 25991
subst 25871 412 25870 25990 25992
imp 1454 25788
all 25994
all 25995
= 1211 1460
imp 25997 95
all 25998
imp 25999 95
+ 1465 1209
= 20 26001
imp 26002 95
all 26003
imp 26004 95
imp 26005 95
imp 26000 26006
imp 26007 95
imp 26008 95
imp 25996 26009
imp 26010 95
imp 26011 95
imp 238 26012
imp 26013 95
imp 26014 95
all 26015
imp 26016 95
imp 26017 95
all 26018
imp 26019 95
imp 1360 25838
all 26021
all 26022
imp 26023 13462
imp 26024 95
imp 26025 95
imp 238 26026
imp 26027 95
imp 26028 95
all 26029
imp 26030 95
imp 26031 95
all 26032
imp 26033 95
* 118 25727
s 26035
+ 26036 0
= 26037 25844
imp 26038 95
all 26039
imp 26040 95
+ 25849 26035
= 20 26042
imp 26043 95
all 26044
imp 26045 95
imp 26046 95
imp 26041 26047
imp 26048 95
imp 26049 95
imp 25841 26050
imp 26051 95
imp 26052 95
imp 238 26053
imp 26054 95
imp 26055 95
all 26056
imp 26057 95
imp 26058 95
all 26059
imp 26060 95
imp 26034 26061
* 1269 1492
* 8 26063
s 26064
+ 26065 0
= 26066 264
imp 26067 95
all 26068
imp 26069 95
+ 269 26064
= 133 26071
imp 26072 95
all 26073
imp 26074 95
imp 26075 95
imp 26070 26076
imp 26077 95
imp 257 26078
imp 746 26079
all 26080
all 26081
imp 26082 840
imp 26083 95
imp 26084 95
imp 238 26085
imp 26086 95
imp 26087 95
all 26088
imp 26089 95
imp 26090 95
all 26091
imp 26092 95
imp 856 26079
all 26094
all 26095
* 118 25115
s 26097
+ 26098 0
= 26099 865
imp 26100 95
all 26101
imp 26102 95
+ 870 26097
= 20 26104
imp 26105 95
all 26106
imp 26107 95
imp 26108 95
imp 26103 26109
imp 26110 95
imp 26111 95
imp 26096 26112
imp 26113 95
imp 26114 95
imp 238 26115
imp 26116 95
imp 26117 95
all 26118
imp 26119 95
imp 26120 95
all 26121
imp 26122 95
imp 26093 26123
all 26124
spec 893 13962 4470
spec 26125 133 26126
spec 26062 65 26127
imp 14812 15934
imp 26129 95
imp 26130 95
imp 238 26131
imp 26132 95
imp 26133 95
all 26134
imp 26135 95
imp 26136 95
all 26137
imp 26138 95
imp 15209 1397
imp 26140 95
imp 26141 95
imp 238 26142
imp 26143 95
imp 26144 95
all 26145
imp 26146 95
imp 26147 95
all 26148
imp 26149 95
= 1073 1383
imp 26151 95
all 26152
imp 26153 95
+ 1388 1071
= 20 26155
imp 26156 95
all 26157
imp 26158 95
imp 26159 95
imp 26154 26160
imp 26161 95
imp 26162 95
imp 26023 26163
imp 26164 95
imp 26165 95
imp 238 26166
imp 26167 95
imp 26168 95
all 26169
imp 26170 95
imp 26171 95
all 26172
imp 26173 95
imp 15875 26174
imp 26150 26175
imp 1412 26079
all 26177
all 26178
= 1211 1418
imp 26180 95
all 26181
imp 26182 95
+ 1423 1209
= 20 26184
imp 26185 95
all 26186
imp 26187 95
imp 26188 95
imp 26183 26189
imp 26190 95
imp 26191 95
imp 26179 26192
imp 26193 95
imp 26194 95
imp 238 26195
imp 26196 95
imp 26197 95
all 26198
imp 26199 95
imp 26200 95
all 26201
imp 26202 95
imp 15468 26203
imp 15263 26204
all 26205
spec 26206 8 4470
spec 26176 0 26207
mp 26139 26208 4470
mp 15751 26209 4470
mp 26020 26128 26210
subst 25869 25870 412 25993 26211
intro 26212
mp 15800 26213 15919
intro 26214
mp 15751 26215 15979
intro 26216
mp 15803 26217 4470
mp 25817 4470 26218
intro 26219
gen 26220
mp 15805 15909 26221
intro 26222
dne 26223
intro 26224
mp 25700 4470 15916
intro 26226
dne 26227
mp 15800 26225 26228
intro 26229
mp 14759 4470 4470
intro 26231
intro 26232
mp 25700 4470 26233
intro 26234
dne 26235
mp 14759 26230 26236
intro 26237
mp 25701 26238 4470
mp 25772 4470 26239
intro 26240
gen 26241
mp 25703 25726 26242
intro 26243
dne 26244
intro 26245
intro 26246
gen 26247
gen 26248
intro 26249
gen 26250
mp 25592 25699 26251
gen 26252
gen 26253
mp 1242 25545 26254
intro 26255
imp 15042 114
imp 25559 26257
all 26258
all 26259
imp 1184 26260
all 26261
imp 14997 114
imp 25603 26263
all 26264
all 26265
ind 1184
imp 2253 127
spec 116 8 4470
spec 26268 0 26269
subst 5275 57 0 15691 4535
subst 14500 57 8 25686 26271
mp 110 26270 26272
intro 26273
intro 26274
gen 26275
gen 26276
mp 26266 26267 26277
+ 25877 0
= 26279 118
imp 26280 95
all 26281
imp 26282 95
= 134 25877
imp 26284 95
all 26285
imp 26286 95
* 118 753
= 11996 26288
imp 26289 95
all 26290
imp 26291 95
+ 26288 0
= 26293 8
imp 26294 95
all 26295
imp 26296 95
imp 26297 12000
imp 26292 26298
= 2693 20
imp 26300 95
all 26301
imp 26302 95
imp 114 14207
imp 26303 26304
all 26305
spec 131 118 4470
spec 26306 900 26307
spec 26299 20 26308
= 118 900
imp 15911 12000
spec 116 118 4470
spec 26311 900 26312
mp 26310 26313 4470
mp 26287 26309 26314
+ 900 0
= 26316 118
imp 26317 95
all 26318
imp 26319 95
= 26279 900
imp 26321 95
all 26322
imp 26323 95
= 26293 25877
imp 26325 95
all 26326
imp 26327 95
= 26279 8
imp 26329 95
all 26330
imp 26331 95
imp 26332 26297
imp 26328 26333
* 133 786
+ 26335 0
= 26336 20
imp 26337 95
all 26338
imp 26339 95
= 26336 8
imp 26341 95
all 26342
imp 26343 95
imp 114 26344
imp 26340 26345
all 26346
spec 131 900 4470
spec 26347 12661 26348
spec 26334 20 26349
= 26293 75
imp 26351 95
all 26352
imp 26353 95
imp 3138 26354
imp 123 26355
= 13735 154
imp 26357 95
all 26358
imp 26359 95
imp 114 26360
imp 14203 26361
all 26362
all 26363
spec 163 8 4470
spec 26364 0 26365
spec 161 575 26366
spec 26356 258 26367
imp 15875 127
imp 26150 26369
imp 15468 114
imp 15263 26371
all 26372
spec 26373 8 4470
spec 26370 0 26374
mp 26139 26375 4470
mp 15751 26376 4470
mp 114 26368 26377
mp 25467 26378 4470
mp 26324 26350 26379
= 12661 20
= 900 0
imp 26382 26332
spec 116 12661 4470
spec 26383 20 26384
mp 26381 26385 25880
mp 26320 26380 26386
mp 26283 26315 26387
intro 26388
mp 15800 26389 15919
intro 26390
mp 15751 26391 15979
intro 26392
mp 15803 26393 4470
mp 138 4470 26394
intro 26395
gen 26396
mp 15805 15909 26397
intro 26398
dne 26399
intro 26400
mp 15800 26401 26228
intro 26402
mp 14759 26403 26236
intro 26404
mp 25701 26405 4470
mp 123 4470 26406
intro 26407
gen 26408
mp 25703 25726 26409
intro 26410
dne 26411
intro 26412
intro 26413
gen 26414
gen 26415
intro 26416
gen 26417
mp 26262 26278 26418
intro 26419
gen 26420
gen 26421
mp 1188 26256 26422
intro 26423
* 753 852
= 175 26425
imp 26426 95
all 26427
imp 26428 95
imp 26429 1048
all 26430
all 26431
* 575 624
s 26433
* 26434 8
s 26435
= 728 26436
imp 26437 95
all 26438
imp 26439 95
* 0 26436
+ 26441 118
= 20 26442
imp 26443 95
all 26444
imp 26445 95
imp 26446 95
imp 26440 26447
imp 26448 95
imp 26449 95
imp 26432 26450
imp 26451 95
imp 26452 95
imp 238 26453
imp 26454 95
imp 26455 95
all 26456
imp 26457 95
imp 26458 95
all 26459
imp 26460 95
imp 970 26461
all 26462
imp 1148 26463
all 26464
* 582 1
= 175 26466
imp 26467 95
all 26468
imp 26469 95
imp 26470 990
all 26471
all 26472
* 258 1
s 26474
* 26475 8
s 26476
= 728 26477
imp 26478 95
all 26479
imp 26480 95
* 0 26477
+ 26482 118
= 20 26483
imp 26484 95
all 26485
imp 26486 95
imp 26487 95
imp 26481 26488
imp 26489 95
imp 26490 95
imp 26473 26491
imp 26492 95
imp 26493 95
imp 238 26494
imp 26495 95
imp 26496 95
all 26497
imp 26498 95
imp 26499 95
all 26500
imp 26501 95
imp 942 26502
all 26503
ind 1148
* 753 1
= 175 26506
imp 26507 95
all 26508
imp 26509 95
imp 26510 1048
all 26511
all 26512
* 575 1
s 26514
* 26515 8
s 26516
= 728 26517
imp 26518 95
all 26519
imp 26520 95
* 0 26517
+ 26522 118
= 20 26523
imp 26524 95
all 26525
imp 26526 95
imp 26527 95
imp 26521 26528
imp 26529 95
imp 26530 95
imp 26513 26531
imp 26532 95
imp 26533 95
imp 238 26534
imp 26535 95
imp 26536 95
all 26537
imp 26538 95
imp 26539 95
all 26540
imp 26541 95
imp 574 1048
all 26543
all 26544
= 223 4689
imp 26546 95
all 26547
imp 26548 95
+ 4694 57
= 20 26550
imp 26551 95
all 26552
imp 26553 95
imp 26554 95
imp 26549 26555
imp 26556 95
imp 26557 95
imp 26545 26558
imp 26559 95
imp 26560 95
imp 238 26561
imp 26562 95
imp 26563 95
all 26564
imp 26565 95
imp 26566 95
all 26567
imp 26568 95
* 118 1
= 0 26570
refl 16058
law 26572
subst 26571 16058 1 16060 26573
spec 293 118 4470
subst 26569 1 16058 26574 26575
subst 26542 57 0 15002 26576
intro 26577
gen 26578
mp 26504 26505 26579
* 786 1458
= 175 26581
imp 26582 95
all 26583
imp 26584 95
imp 26585 14718
all 26586
all 26587
* 582 626
s 26589
* 26590 8
s 26591
= 625 26592
imp 26593 95
all 26594
imp 26595 95
* 0 26592
+ 26597 133
= 20 26598
imp 26599 95
all 26600
imp 26601 95
imp 26602 95
imp 26596 26603
imp 26604 95
imp 26605 95
imp 26588 26606
imp 26607 95
imp 26608 95
imp 238 26609
imp 26610 95
imp 26611 95
all 26612
imp 26613 95
imp 26614 95
all 26615
imp 26616 95
* 1356 1381
= 175 26618
imp 26619 95
all 26620
imp 26621 95
imp 26622 14782
all 26623
all 26624
s 26425
* 26626 8
s 26627
= 728 26628
imp 26629 95
all 26630
imp 26631 95
* 0 26628
+ 26633 118
= 20 26634
imp 26635 95
all 26636
imp 26637 95
imp 26638 95
imp 26632 26639
imp 26640 95
imp 26641 95
imp 26625 26642
imp 26643 95
imp 26644 95
imp 238 26645
imp 26646 95
imp 26647 95
all 26648
imp 26649 95
imp 26650 95
all 26651
imp 26652 95
subst 2214 8 1021 4470 14493
imp 574 14782
all 26655
all 26656
= 12142 4689
imp 26658 95
all 26659
imp 26660 95
+ 4694 12140
= 20 26662
imp 26663 95
all 26664
imp 26665 95
imp 26666 95
imp 26661 26667
imp 26668 95
imp 26669 95
imp 26657 26670
imp 26671 95
imp 26672 95
imp 238 26673
imp 26674 95
imp 26675 95
all 26676
imp 26677 95
imp 26678 95
all 26679
imp 26680 95
+ 152 133
* 133 174
+ 1071 258
= 26684 0
+ 16809 133
* 258 362
= 0 26687
= 26687 0
* 133 10806
* 258 17185
= 26691 0
+ 133 16809
= 11996 14329
spec 18 133 4470
spec 26694 16809 26695
* 133 57
+ 26697 152
* 258 57
+ 26699 1071
= 26700 0
+ 133 152
+ 258 1071
= 26703 11996
= 13749 12661
spec 72 133 4470
spec 26705 20 26706
refl 26702
law 26708
subst 26704 152 16809 26707 26709
+ 0 1071
= 26700 26711
spec 59 133 4470
refl 26698
law 26714
subst 26712 26697 133 26713 26715
subst 26701 26702 26693 26710 26716
* 258 295
+ 26699 13749
= 26718 26719
* 575 11
+ 13972 25956
= 26721 26722
all 26723
spec 80 133 4470
spec 26724 57 26725
spec 26720 20 26726
subst 26692 26698 26693 26717 26727
subst 26692 26693 26686 26696 26728
= 26687 13749
= 362 0
+ 20 57
spec 23192 57 23193
= 0 17213
= 17213 0
+ 20 1
s 26736
= 17221 199
add0 20
law 26739
refl 26737
law 26741
subst 26738 26736 20 26740 26742
addS 20 1
law 26744
subst 26735 26737 174 26743 26745
refl 26732
law 26747
subst 26734 26732 174 26746 26748
subst 26731 26732 10806 26733 26749
refl 26683
law 26751
subst 26730 174 10806 26750 26752
subst 26689 26690 26686 26729 26753
subst 26688 26683 26686 26754 26752
= 26684 14329
refl 26682
law 26757
subst 26756 152 16809 26707 26758
subst 26685 26686 26683 26755 26759
imp 14721 2361
imp 26761 95
imp 26762 95
imp 238 26763
imp 26764 95
imp 26765 95
all 26766
imp 26767 95
imp 26768 95
all 26769
imp 26770 95
+ 11968 1356
= 175 26772
imp 26773 95
all 26774
imp 26775 95
imp 26776 14782
all 26777
all 26778
+ 1110 753
s 26780
* 26781 8
s 26782
= 1211 26783
imp 26784 95
all 26785
imp 26786 95
* 0 26783
+ 26788 1209
= 20 26789
imp 26790 95
all 26791
imp 26792 95
imp 26793 95
imp 26787 26794
imp 26795 95
imp 26796 95
imp 26779 26797
imp 26798 95
imp 26799 95
imp 238 26800
imp 26801 95
imp 26802 95
all 26803
imp 26804 95
imp 26805 95
all 26806
imp 26807 95
imp 15875 26808
+ 12021 575
= 175 26810
imp 26811 95
all 26812
imp 26813 95
imp 26814 14847
all 26815
all 26816
+ 11949 133
s 26818
* 26819 8
s 26820
= 1073 26821
imp 26822 95
all 26823
imp 26824 95
* 0 26821
+ 26826 1071
= 20 26827
imp 26828 95
all 26829
imp 26830 95
imp 26831 95
imp 26825 26832
imp 26833 95
imp 26834 95
imp 26817 26835
imp 26836 95
imp 26837 95
imp 238 26838
imp 26839 95
imp 26840 95
all 26841
imp 26842 95
imp 26843 95
all 26844
imp 26845 95
imp 15155 26846
all 26847
= 175 11949
imp 26849 95
all 26850
imp 26851 95
imp 26852 14718
all 26853
all 26854
s 11982
* 26856 8
s 26857
= 728 26858
imp 26859 95
all 26860
imp 26861 95
* 0 26858
+ 26863 118
= 20 26864
imp 26865 95
all 26866
imp 26867 95
imp 26868 95
imp 26862 26869
imp 26870 95
imp 26871 95
imp 26855 26872
imp 26873 95
imp 26874 95
imp 238 26875
imp 26876 95
imp 26877 95
all 26878
imp 26879 95
imp 26880 95
all 26881
imp 26882 95
= 175 11968
imp 26884 95
all 26885
imp 26886 95
imp 26887 14782
all 26888
all 26889
s 1110
* 26891 8
s 26892
= 728 26893
imp 26894 95
all 26895
imp 26896 95
* 0 26893
+ 26898 118
= 20 26899
imp 26900 95
all 26901
imp 26902 95
imp 26903 95
imp 26897 26904
imp 26905 95
imp 26906 95
imp 26890 26907
imp 26908 95
imp 26909 95
imp 238 26910
imp 26911 95
imp 26912 95
all 26913
imp 26914 95
imp 26915 95
all 26916
imp 26917 95
* 1492 1356
+ 26919 575
= 175 26920
imp 26921 95
all 26922
imp 26923 95
imp 26924 14896
all 26925
all 26926
+ 11968 133
s 26928
* 26929 8
s 26930
= 1073 26931
imp 26932 95
all 26933
imp 26934 95
* 0 26931
+ 26936 1071
= 20 26937
imp 26938 95
all 26939
imp 26940 95
imp 26941 95
imp 26935 26942
imp 26943 95
imp 26944 95
imp 26927 26945
imp 26946 95
imp 26947 95
imp 238 26948
imp 26949 95
imp 26950 95
all 26951
imp 26952 95
imp 26953 95
all 26954
imp 26955 95
imp 15405 26956
all 26957
all 26958
imp 26918 26959
imp 1067 1323
all 26961
all 26962
imp 26963 1091
imp 26964 95
imp 26965 95
imp 238 26966
imp 26967 95
imp 26968 95
all 26969
imp 26970 95
imp 26971 95
all 26972
imp 26973 95
imp 15482 26974
all 26975
all 26976
imp 15155 26977
all 26978
spec 1108 258 4470
spec 26979 152 26980
spec 26960 0 26981
imp 15053 26918
spec 26983 0 4470
mp 1020 26984 4470
mp 26883 26982 26985
spec 26848 133 26986
spec 26809 118 26987
mp 26771 26988 4470
subst 26681 26682 26683 26760 26989
subst 26653 1021 8 26654 26990
intro 26991
mp 1022 26992 15109
intro 26993
mp 1020 26994 15120
intro 26995
mp 1025 26996 4470
mp 26617 4470 26997
intro 26998
gen 26999
mp 1027 15103 27000
intro 27001
dne 27002
intro 27003
gen 27004
intro 27005
gen 27006
mp 26465 26580 27007
intro 27008
gen 27009
gen 27010
gen 27011
mp 1153 26424 27012
intro 27013
+ 753 852
= 175 27015
imp 27016 95
all 27017
imp 27018 95
imp 27019 1048
all 27020
all 27021
+ 575 624
s 27023
* 27024 8
s 27025
= 1073 27026
imp 27027 95
all 27028
imp 27029 95
* 0 27026
+ 27031 1071
= 20 27032
imp 27033 95
all 27034
imp 27035 95
imp 27036 95
imp 27030 27037
imp 27038 95
imp 27039 95
imp 27022 27040
imp 27041 95
imp 27042 95
imp 238 27043
imp 27044 95
imp 27045 95
all 27046
imp 27047 95
imp 27048 95
all 27049
imp 27050 95
imp 15076 27051
all 27052
imp 1104 27053
all 27054
+ 582 1
= 175 27056
imp 27057 95
all 27058
imp 27059 95
imp 27060 990
all 27061
all 27062
+ 258 1
s 27064
* 27065 8
s 27066
= 1211 27067
imp 27068 95
all 27069
imp 27070 95
* 0 27067
+ 27072 1209
= 20 27073
imp 27074 95
all 27075
imp 27076 95
imp 27077 95
imp 27071 27078
imp 27079 95
imp 27080 95
imp 27063 27081
imp 27082 95
imp 27083 95
imp 238 27084
imp 27085 95
imp 27086 95
all 27087
imp 27088 95
imp 27089 95
all 27090
imp 27091 95
imp 15686 27092
all 27093
ind 1104
+ 753 1
= 175 27096
imp 27097 95
all 27098
imp 27099 95
imp 27100 1048
all 27101
all 27102
+ 575 1
s 27104
* 27105 8
s 27106
= 728 27107
imp 27108 95
all 27109
imp 27110 95
* 0 27107
+ 27112 118
= 20 27113
imp 27114 95
all 27115
imp 27116 95
imp 27117 95
imp 27111 27118
imp 27119 95
imp 27120 95
imp 27103 27121
imp 27122 95
imp 27123 95
imp 238 27124
imp 27125 95
imp 27126 95
all 27127
imp 27128 95
imp 27129 95
all 27130
imp 27131 95
= 76 20
spec 25682 0 25683
mp 15686 27134 4470
subst 14500 0 57 27135 14502
spec 59 8 4470
subst 27133 57 0 27136 27137
subst 25666 65 8 27138 25691
= 1380 4689
imp 27140 95
all 27141
imp 27142 95
+ 4694 258
= 20 27144
imp 27145 95
all 27146
imp 27147 95
imp 27148 95
imp 27143 27149
imp 27150 95
imp 27151 95
imp 26545 27152
imp 27153 95
imp 27154 95
imp 238 27155
imp 27156 95
imp 27157 95
all 27158
imp 27159 95
imp 27160 95
all 27161
imp 27162 95
= 0 17220
refl 26736
law 27165
subst 27164 26736 20 26740 27166
subst 27163 20 26736 27167 4470
subst 27132 8 65 27139 27168
intro 27169
gen 27170
mp 27094 27095 27171
imp 15011 14718
all 27173
all 27174
imp 27175 15031
imp 27176 95
imp 27177 95
imp 238 27178
imp 27179 95
imp 27180 95
all 27181
imp 27182 95
imp 27183 95
all 27184
imp 27185 95
imp 2111 14782
all 27187
all 27188
imp 27189 14748
imp 27190 95
imp 27191 95
imp 238 27192
imp 27193 95
imp 27194 95
all 27195
imp 27196 95
imp 27197 95
all 27198
imp 27199 95
imp 27200 15788
imp 27201 95
imp 27202 95
all 27203
imp 27204 95
imp 27186 27205
spec 15905 8 15906
spec 27206 0 27207
mp 15076 27208 4470
+ 786 1458
= 175 27210
imp 27211 95
all 27212
imp 27213 95
imp 27214 14718
all 27215
all 27216
+ 582 626
s 27218
* 27219 8
s 27220
= 16992 27221
imp 27222 95
all 27223
imp 27224 95
* 0 27221
+ 27226 1118
= 20 27227
imp 27228 95
all 27229
imp 27230 95
imp 27231 95
imp 27225 27232
imp 27233 95
imp 27234 95
imp 27217 27235
imp 27236 95
imp 27237 95
imp 238 27238
imp 27239 95
imp 27240 95
all 27241
imp 27242 95
imp 27243 95
all 27244
imp 27245 95
+ 1356 1381
= 175 27247
imp 27248 95
all 27249
imp 27250 95
imp 27251 14782
all 27252
all 27253
s 27015
* 27255 8
s 27256
= 728 27257
imp 27258 95
all 27259
imp 27260 95
* 0 27257
+ 27262 118
= 20 27263
imp 27264 95
all 27265
imp 27266 95
imp 27267 95
imp 27261 27268
imp 27269 95
imp 27270 95
imp 27254 27271
imp 27272 95
imp 27273 95
imp 238 27274
imp 27275 95
imp 27276 95
all 27277
imp 27278 95
imp 27279 95
all 27280
imp 27281 95
* 317 258
* 2246 575
= 27284 0
* 118 12661
* 133 900
= 27287 13714
subst 2214 8 12661 4470 14493
refl 27286
law 27290
subst 27288 12661 8 27289 27291
* 0 860
= 0 27287
= 27287 0
* 1021 258
* 11939 0
* 8 13714
= 27297 27298
spec 91 118 25892
spec 27299 258 27300
= 27284 15786
spec 17048 0 17049
refl 27283
law 27304
subst 27302 317 1021 27303 27305
= 0 27284
* 2246 0
* 133 65
= 27308 27309
* 13947 0
* 258 65
= 27311 27312
all 27313
spec 92 118 4470
spec 27314 0 27315
spec 27310 258 27316
subst 27307 27283 27286 27317 27305
subst 27295 27283 27296 27306 27318
subst 27295 27296 27293 27301 27319
subst 27294 27286 27293 27320 27291
subst 27285 27296 27293 27301 27306
subst 27285 27293 27286 27321 27322
subst 27285 27286 154 27292 27323
* 2682 786
s 27325
+ 27326 0
= 27327 4689
imp 27328 95
all 27329
imp 27330 95
+ 4694 27325
= 20 27332
imp 27333 95
all 27334
imp 27335 95
imp 27336 95
imp 27331 27337
imp 27338 95
imp 27339 95
imp 26657 27340
imp 27341 95
imp 27342 95
imp 238 27343
imp 27344 95
imp 27345 95
all 27346
imp 27347 95
imp 27348 95
all 27349
imp 27350 95
s 139
+ 133 174
+ 258 118
s 27354
= 27355 0
+ 57 22928
+ 258 362
= 0 27358
= 27358 0
+ 133 10806
+ 258 17185
= 27362 0
+ 57 139
+ 57 27354
= 27365 295
spec 26694 20 26695
refl 27364
law 27368
subst 27366 139 22928 27367 27369
+ 258 295
+ 57 11996
= 27371 27372
spec 12805 57 12806
spec 27373 20 27374
subst 27363 27364 27357 27370 27375
= 27358 11996
refl 27353
law 27378
subst 27377 174 10806 26750 27379
subst 27360 27361 27357 27376 27380
subst 27359 27353 27357 27381 27379
+ 22928 57
+ 118 258
+ 27384 57
= 27385 0
+ 20 17187
+ 118 295
+ 57 119
= 27388 27389
spec 22885 57 22886
spec 27390 133 27391
+ 20 17217
+ 258 57
+ 118 27394
= 27395 119
spec 26694 57 26695
refl 27393
law 27398
subst 27396 17217 17187 27397 27399
+ 27384 0
+ 118 11996
= 27401 27402
spec 22991 133 22992
spec 27403 57 27404
subst 27386 27393 27387 27400 27405
subst 27386 27387 27357 27392 27406
s 22928
= 0 27385
+ 22928 1
s 27410
+ 27384 1
s 27412
= 27413 199
add0 22928
law 27415
refl 27411
law 27417
subst 27414 27410 22928 27416 27418
addS 22928 1
law 27420
subst 27386 27411 27408 27419 27421
refl 27383
law 27423
subst 27409 27383 27408 27422 27424
= 27355 199
refl 27352
law 27427
subst 27426 139 22928 27367 27428
subst 27356 27408 27383 27425 27429
subst 27356 27383 27357 27407 27430
subst 27356 27357 27353 27382 27431
+ 786 582
= 175 27433
imp 27434 95
all 27435
imp 27436 95
imp 27437 14718
all 27438
all 27439
+ 582 258
s 27441
* 27442 8
s 27443
= 15182 27444
imp 27445 95
all 27446
imp 27447 95
* 0 27444
+ 27449 15180
= 20 27450
imp 27451 95
all 27452
imp 27453 95
imp 27454 95
imp 27448 27455
imp 27456 95
imp 27457 95
imp 27440 27458
imp 27459 95
imp 27460 95
imp 238 27461
imp 27462 95
imp 27463 95
all 27464
imp 27465 95
imp 27466 95
all 27467
imp 27468 95
+ 1356 753
= 175 27470
imp 27471 95
all 27472
imp 27473 95
imp 27474 14782
all 27475
all 27476
s 1063
* 27478 8
s 27479
= 728 27480
imp 27481 95
all 27482
imp 27483 95
* 0 27480
+ 27485 118
= 20 27486
imp 27487 95
all 27488
imp 27489 95
imp 27490 95
imp 27484 27491
imp 27492 95
imp 27493 95
imp 27477 27494
imp 27495 95
imp 27496 95
imp 238 27497
imp 27498 95
imp 27499 95
all 27500
imp 27501 95
imp 27502 95
all 27503
imp 27504 95
s 27470
= 175 27506
imp 27507 95
all 27508
imp 27509 95
imp 27510 14782
all 27511
all 27512
* 118 786
s 27514
+ 27515 0
s 27478
* 27517 8
s 27518
= 27516 27519
imp 27520 95
all 27521
imp 27522 95
* 0 27519
+ 27524 27514
= 20 27525
imp 27526 95
all 27527
imp 27528 95
imp 27529 95
imp 27523 27530
imp 27531 95
imp 27532 95
imp 27513 27533
imp 27534 95
imp 27535 95
imp 238 27536
imp 27537 95
imp 27538 95
all 27539
imp 27540 95
imp 27541 95
all 27542
imp 27543 95
imp 27505 27544
imp 856 14847
all 27546
all 27547
* 118 1356
s 27549
+ 27550 0
= 27551 865
imp 27552 95
all 27553
imp 27554 95
+ 870 27549
= 20 27556
imp 27557 95
all 27558
imp 27559 95
imp 27560 95
imp 27555 27561
imp 27562 95
imp 27563 95
imp 27548 27564
imp 27565 95
imp 27566 95
imp 238 27567
imp 27568 95
imp 27569 95
all 27570
imp 27571 95
imp 27572 95
all 27573
imp 27574 95
imp 15155 27575
all 27576
spec 893 258 4470
spec 27577 139 27578
spec 27545 317 27579
= 15361 27480
imp 27581 95
all 27582
imp 27583 95
+ 27485 15359
= 20 27585
imp 27586 95
all 27587
imp 27588 95
imp 27589 95
imp 27584 27590
imp 27591 95
imp 27592 95
imp 27477 27593
imp 27594 95
imp 27595 95
imp 238 27596
imp 27597 95
imp 27598 95
all 27599
imp 27600 95
imp 27601 95
all 27602
imp 27603 95
imp 27200 27604
spec 27605 0 4470
mp 15090 27606 4470
mp 27469 27580 27607
subst 27351 27352 27353 27432 27608
subst 27282 27283 154 27324 27609
intro 27610
mp 15091 4470 4470
intro 27612
intro 27613
mp 15093 4470 27614
intro 27615
dne 27616
mp 15091 27611 27617
intro 27618
mp 15090 4470 4470
intro 27620
intro 27621
mp 15093 4470 27622
intro 27623
dne 27624
mp 15090 27619 27625
intro 27626
mp 15094 27627 4470
mp 27246 4470 27628
intro 27629
gen 27630
mp 15096 27209 27631
intro 27632
dne 27633
intro 27634
gen 27635
intro 27636
gen 27637
mp 27055 27172 27638
intro 27639
gen 27640
gen 27641
gen 27642
mp 1109 27014 27643
intro 27644
imp 15705 95
= 118 12661
imp 27647 95
imp 15751 27648
imp 27649 95
imp 27650 95
all 27651
imp 27652 95
* 626 20
s 27654
= 10 27655
imp 27656 95
all 27657
imp 27658 95
* 0 27655
+ 27660 8
= 118 27661
imp 27662 95
all 27663
imp 27664 95
imp 27665 95
imp 27659 27666
imp 27667 95
imp 27668 95
all 27669
= 258 250
imp 27671 95
all 27672
imp 27673 95
imp 27674 95
imp 248 27675
imp 27676 95
imp 27677 95
all 27678
imp 27679 95
all 27680
spec 399 8 4470
spec 27681 0 27682
spec 397 118 27683
= 133 15786
imp 27685 95
imp 15875 27686
imp 27687 95
imp 27688 95
all 27689
imp 27690 95
spec 27689 0 4470
= 133 231
imp 27693 95
all 27694
imp 27695 95
imp 27696 95
imp 229 27697
imp 27698 95
= 575 250
imp 27700 95
all 27701
imp 27702 95
imp 27703 95
imp 248 27704
imp 27705 95
= 575 1040
imp 27707 95
all 27708
imp 27709 95
imp 27710 95
imp 1039 27711
imp 27712 95
imp 27706 27713
imp 2111 27714
all 27715
all 27716
= 175 2116
imp 27718 95
all 27719
imp 27720 95
+ 2121 20
= 133 27722
imp 27723 95
all 27724
imp 27725 95
imp 27726 95
imp 27721 27727
imp 27728 95
imp 27729 95
imp 27717 27730
imp 27731 95
imp 27732 95
imp 27699 27733
imp 27734 95
imp 27735 95
all 27736
imp 27737 95
spec 15749 20 4470
s 12721
= 223 27740
imp 27741 95
all 27742
imp 27743 95
* 0 27740
+ 27745 57
= 118 27746
imp 27747 95
all 27748
imp 27749 95
imp 27750 95
imp 27744 27751
imp 27752 95
* 262 133
s 27754
= 977 27755
imp 27756 95
all 27757
imp 27758 95
* 0 27755
+ 27760 975
= 258 27761
imp 27762 95
all 27763
imp 27764 95
imp 27765 95
imp 27759 27766
imp 27767 95
imp 810 27768
imp 974 27769
all 27770
all 27771
imp 27772 27669
imp 27773 95
imp 27774 95
imp 27753 27775
imp 27776 95
spec 27736 8 4470
mp 27753 4470 4470
= 728 1381
imp 27780 95
all 27781
imp 27782 95
= 10 447
imp 27784 95
all 27785
imp 27786 95
* 0 447
+ 27788 8
= 575 27789
imp 27790 95
all 27791
imp 27792 95
imp 27793 95
imp 27787 27794
imp 27795 95
s 362
* 27797 258
s 27798
= 1035 27799
imp 27800 95
all 27801
imp 27802 95
* 0 27799
+ 27804 1033
= 575 27805
imp 27806 95
all 27807
imp 27808 95
imp 27809 95
imp 27803 27810
imp 27811 95
imp 27796 27812
imp 27783 27813
* 262 575
s 27815
= 14705 27816
imp 27817 95
all 27818
imp 27819 95
* 0 27816
+ 27821 14703
= 582 27822
imp 27823 95
all 27824
imp 27825 95
imp 27826 95
imp 27820 27827
imp 27828 95
imp 591 27829
imp 15833 27830
all 27831
spec 27832 8 4470
spec 27814 0 27833
= 2991 1458
imp 27835 95
all 27836
imp 27837 95
imp 3138 14372
imp 13988 27839
= 625 20
imp 27841 95
all 27842
imp 27843 95
imp 114 14155
imp 27844 27845
all 27846
spec 131 9 4470
spec 27847 575 27848
spec 27840 852 27849
mp 974 27850 4470
spec 108 575 4470
mp 27838 27851 27852
mp 15011 27834 27853
mp 810 27854 4470
intro 27855
intro 27856
gen 27857
gen 27858
mp 27772 4470 27859
mp 27668 27860 4470
intro 27861
mp 27774 27779 27862
intro 27863
mp 27777 27778 27864
intro 27865
mp 27738 27739 27866
intro 27867
mp 15751 4470 27868
* 15015 20
s 27870
= 902 27871
imp 27872 95
all 27873
imp 27874 95
* 0 27871
+ 27876 900
= 118 27877
imp 27878 95
all 27879
imp 27880 95
imp 27881 95
imp 27875 27882
imp 27883 95
= 625 27871
imp 27885 95
all 27886
imp 27887 95
+ 27876 133
= 118 27889
imp 27890 95
all 27891
imp 27892 95
imp 27893 95
imp 27888 27894
imp 27895 95
* 15713 118
s 27897
= 1380 27898
imp 27899 95
all 27900
imp 27901 95
* 0 27898
+ 27903 258
= 133 27904
imp 27905 95
all 27906
imp 27907 95
imp 27908 95
imp 27902 27909
imp 27910 95
= 10 27898
imp 27912 95
all 27913
imp 27914 95
+ 27903 8
= 133 27916
imp 27917 95
all 27918
imp 27919 95
imp 27920 95
imp 27915 27921
imp 27922 95
imp 27923 15911
imp 27911 27924
* 15837 133
s 27926
= 175 27927
imp 27928 95
all 27929
imp 27930 95
* 0 27927
+ 27932 20
= 258 27933
imp 27934 95
all 27935
imp 27936 95
imp 27937 95
imp 27931 27938
imp 27939 95
= 10 27927
imp 27941 95
all 27942
imp 27943 95
+ 27932 8
= 258 27945
imp 27946 95
all 27947
imp 27948 95
imp 27949 95
imp 27944 27950
imp 27951 95
imp 27952 110
imp 27940 27953
all 27954
= 175 447
imp 27956 95
all 27957
imp 27958 95
+ 27788 20
= 575 27960
imp 27961 95
all 27962
imp 27963 95
imp 27964 95
imp 27959 27965
imp 27966 95
imp 27796 110
imp 27967 27968
all 27969
all 27970
= 582 525
imp 27972 95
all 27973
imp 27974 95
imp 27975 95
imp 523 27976
imp 27977 95
= 582 680
imp 27979 95
all 27980
imp 27981 95
imp 27982 95
imp 679 27983
imp 27984 95
imp 27985 110
imp 27978 27986
all 27987
all 27988
all 27989
spec 693 20 4470
spec 27990 8 27991
spec 27971 624 27992
spec 27955 118 27993
spec 27925 12661 27994
mp 27896 27995 4470
= 1380 626
imp 27997 95
all 27998
imp 27999 95
= 1327 852
imp 28001 95
all 28002
imp 28003 95
* 852 118
s 28005
= 10 28006
imp 28007 95
all 28008
imp 28009 95
* 0 28006
+ 28011 8
= 133 28012
imp 28013 95
all 28014
imp 28015 95
imp 28016 95
imp 28010 28017
imp 28018 95
= 823 27898
imp 28020 95
all 28021
imp 28022 95
+ 27903 821
= 133 28024
imp 28025 95
all 28026
imp 28027 95
imp 28028 95
imp 28023 28029
imp 28030 95
imp 28019 28031
imp 28004 28032
imp 15011 27769
all 28034
spec 28035 133 4470
spec 28033 0 28036
spec 98 624 4470
mp 28000 28037 28038
mp 27668 28039 4470
mp 27884 27996 28040
mp 27647 27869 28041
intro 28042
mp 27650 27692 28043
intro 28044
mp 27691 4470 28045
intro 28046
gen 28047
mp 27670 27684 28048
intro 28049
dne 28050
intro 28051
mp 958 4470 4470
intro 28053
intro 28054
mp 960 4470 28055
intro 28056
dne 28057
mp 958 28052 28058
intro 28059
mp 859 4470 4470
intro 28061
intro 28062
mp 960 4470 28063
intro 28064
dne 28065
mp 859 28060 28066
intro 28067
mp 961 4470 4470
intro 28069
intro 28070
mp 963 4470 28071
intro 28072
dne 28073
mp 961 28068 28074
intro 28075
mp 238 4470 4470
intro 28077
intro 28078
mp 963 4470 28079
intro 28080
dne 28081
mp 238 28076 28082
intro 28083
mp 964 28084 4470
mp 27653 4470 28085
intro 28086
gen 28087
mp 966 4470 28088
intro 28089
dne 28090
mp 27646 4470 28091
intro 28092
gen 28093
mp 969 4470 28094
intro 28095
dne 28096
intro 28097
gen 28098
gen 28099
gen 28100
mp 1032 27645 28101
intro 28102
= 8 57
= 20 57
= 625 27740
imp 28106 95
all 28107
imp 28108 95
+ 27745 133
= 118 28110
imp 28111 95
all 28112
imp 28113 95
imp 28114 95
imp 28109 28115
imp 28116 95
= 10 27740
imp 28118 95
all 28119
imp 28120 95
+ 27745 8
= 118 28122
imp 28123 95
all 28124
imp 28125 95
imp 28126 95
imp 28121 28127
imp 28128 95
imp 28129 13929
imp 28117 28130
s 23051
= 175 28132
imp 28133 95
all 28134
imp 28135 95
* 0 28132
+ 28137 20
= 133 28138
imp 28139 95
all 28140
imp 28141 95
imp 28142 95
imp 28136 28143
imp 28144 95
= 10 28132
imp 28146 95
all 28147
imp 28148 95
+ 28137 8
= 133 28150
imp 28151 95
all 28152
imp 28153 95
imp 28154 95
imp 28149 28155
imp 28156 95
imp 28157 110
imp 28145 28158
all 28159
= 575 525
imp 28161 95
all 28162
imp 28163 95
imp 28164 95
imp 523 28165
imp 28166 95
= 575 680
imp 28168 95
all 28169
imp 28170 95
imp 28171 95
imp 679 28172
imp 28173 95
imp 28174 110
imp 28167 28175
all 28176
all 28177
all 28178
spec 693 8 4470
spec 28179 0 28180
spec 691 1 28181
spec 28160 20 28182
spec 28131 57 28183
mp 930 28184 4470
mp 238 28185 4470
intro 28186
mp 930 4470 4470
intro 28188
intro 28189
mp 932 4470 28190
intro 28191
dne 28192
mp 930 28187 28193
intro 28194
mp 918 4470 4470
intro 28196
intro 28197
mp 932 4470 28198
intro 28199
dne 28200
mp 918 28195 28201
intro 28202
mp 933 4470 4470
intro 28204
intro 28205
mp 935 4470 28206
intro 28207
dne 28208
mp 933 28203 28209
intro 28210
mp 935 4470 28079
intro 28212
dne 28213
mp 238 28211 28214
intro 28215
mp 936 28216 4470
mp 28105 4470 28217
intro 28218
gen 28219
mp 938 4470 28220
intro 28221
dne 28222
mp 28104 4470 28223
intro 28224
gen 28225
mp 941 4470 28226
intro 28227
dne 28228
intro 28229
gen 28230
gen 28231
mp 946 28103 28232
intro 28233
imp 970 95
all 28235
imp 28236 95
imp 897 28237
all 28238
imp 942 95
all 28240
imp 28241 95
ind 897
spec 28240 57 4470
spec 293 0 4470
mp 293 28244 28245
intro 28246
mp 28242 28243 28247
imp 15042 95
all 28249
imp 28250 95
spec 28249 12758 4470
= 12090 15017
imp 28253 95
all 28254
imp 28255 95
+ 15022 12088
= 20 28257
imp 28258 95
all 28259
imp 28260 95
imp 28261 95
imp 28256 28262
imp 28263 95
imp 28264 95
imp 15014 28265
imp 28266 95
imp 28267 95
imp 238 28268
imp 28269 95
imp 28270 95
all 28271
imp 28272 95
imp 28273 95
all 28274
imp 28275 95
imp 1020 28276
* 118 582
s 28278
+ 28279 0
= 28280 865
imp 28281 95
all 28282
imp 28283 95
+ 870 28278
= 20 28285
imp 28286 95
all 28287
imp 28288 95
imp 28289 95
imp 28284 28290
imp 28291 95
imp 28292 95
imp 15065 28293
imp 28294 95
imp 28295 95
imp 238 28296
imp 28297 95
imp 28298 95
all 28299
imp 28300 95
imp 28301 95
all 28302
imp 28303 95
imp 1062 28304
all 28305
spec 893 20 4470
spec 28306 8 28307
spec 28277 0 28308
mp 851 28309 4470
mp 890 28252 28310
intro 28311
mp 28251 4470 28312
intro 28313
gen 28314
mp 896 4470 28315
intro 28316
dne 28317
intro 28318
gen 28319
mp 28239 28248 28320
gen 28321
mp 899 28234 28322
intro 28323
* 133 575
s 28325
+ 28326 0
= 28327 15017
imp 28328 95
all 28329
imp 28330 95
+ 15022 28325
= 20 28332
imp 28333 95
all 28334
imp 28335 95
imp 28336 95
imp 28331 28337
imp 28338 95
imp 28339 95
imp 15014 28340
imp 28341 95
imp 28342 95
imp 238 28343
imp 28344 95
imp 28345 95
all 28346
imp 28347 95
imp 28348 95
all 28349
imp 28350 95
* 258 582
s 28352
+ 28353 0
= 28354 15715
imp 28355 95
all 28356
imp 28357 95
+ 15720 28352
= 20 28359
imp 28360 95
all 28361
imp 28362 95
imp 28363 95
imp 28358 28364
imp 28365 95
imp 28366 95
imp 15712 28367
imp 28368 95
imp 28369 95
imp 238 28370
imp 28371 95
imp 28372 95
all 28373
imp 28374 95
imp 28375 95
all 28376
imp 28377 95
= 10 444
imp 28379 95
all 28380
imp 28381 95
* 0 444
+ 28383 8
= 575 28384
imp 28385 95
all 28386
imp 28387 95
imp 28388 95
imp 28382 28389
imp 28390 95
imp 28391 257
imp 15709 28392
all 28393
all 28394
imp 28395 95
imp 28366 28396
imp 28397 95
imp 28398 95
all 28399
imp 28400 95
imp 28401 95
all 28402
imp 591 257
imp 15833 28404
all 28405
all 28406
imp 28407 95
imp 15852 28408
imp 28409 95
imp 28410 95
all 28411
imp 28412 95
imp 28413 95
all 28414
imp 28415 95
= 786 755
imp 28417 95
all 28418
imp 28419 95
imp 28420 95
imp 752 28421
imp 28422 95
imp 28423 257
imp 746 28424
all 28425
all 28426
imp 28427 95
imp 742 28428
imp 28429 95
imp 28430 95
all 28431
imp 28432 95
imp 28433 95
all 28434
imp 28435 95
all 28436
all 28437
spec 778 8 4470
spec 28438 0 28439
spec 776 362 28440
spec 28416 16809 28441
* 575 753
s 28443
+ 28444 0
= 28445 15839
imp 28446 95
all 28447
imp 28448 95
+ 15844 28443
= 20 28450
imp 28451 95
all 28452
imp 28453 95
imp 28454 95
imp 28449 28455
imp 28456 95
imp 28457 95
imp 15836 28458
imp 28459 95
imp 28460 95
imp 238 28461
imp 28462 95
imp 28463 95
all 28464
imp 28465 95
imp 28466 95
all 28467
imp 28468 95
imp 25821 14782
all 28470
all 28471
* 582 786
s 28473
+ 28474 0
= 28475 25844
imp 28476 95
all 28477
imp 28478 95
+ 25849 28473
= 20 28480
imp 28481 95
all 28482
imp 28483 95
imp 28484 95
imp 28479 28485
imp 28486 95
imp 28487 95
imp 28472 28488
imp 28489 95
imp 28490 95
imp 238 28491
imp 28492 95
imp 28493 95
all 28494
imp 28495 95
imp 28496 95
all 28497
imp 28498 95
= 118 231
imp 28500 95
all 28501
imp 28502 95
imp 28503 95
imp 229 28504
imp 28505 95
= 258 14710
imp 28507 95
all 28508
imp 28509 95
imp 28510 95
imp 14709 28511
imp 28512 95
imp 27677 28513
imp 15833 28514
all 28515
all 28516
= 118 28450
imp 28518 95
all 28519
imp 28520 95
imp 28521 95
imp 28449 28522
imp 28523 95
imp 28524 95
imp 28517 28525
imp 28526 95
imp 28527 95
imp 28506 28528
imp 28529 95
imp 28530 95
all 28531
imp 28532 95
spec 28497 8 4470
spec 28531 0 4470
= 223 28132
imp 28536 95
all 28537
imp 28538 95
+ 28137 57
= 133 28540
imp 28541 95
all 28542
imp 28543 95
imp 28544 95
imp 28539 28545
imp 28546 95
= 295 852
imp 28548 95
all 28549
imp 28550 95
= 295 1458
imp 28552 95
all 28553
imp 28554 95
s 12556
= 10 28556
imp 28557 95
all 28558
imp 28559 95
* 0 28556
+ 28561 8
= 258 28562
imp 28563 95
all 28564
imp 28565 95
imp 28566 95
imp 28560 28567
imp 28568 95
imp 28569 28129
imp 28555 28570
spec 28394 1 4470
spec 28571 57 28572
spec 299 258 4470
mp 28551 28573 28574
mp 28547 28575 4470
mp 238 4470 28576
= 8 582
imp 28578 95
* 262 258
s 28580
= 1035 28581
imp 28582 95
all 28583
imp 28584 95
* 0 28581
+ 28586 1033
= 575 28587
imp 28588 95
all 28589
imp 28590 95
imp 28591 95
imp 28585 28592
imp 28593 95
+ 262 0
= 28595 1381
imp 28596 95
all 28597
imp 28598 95
+ 27797 0
= 28600 1416
imp 28601 95
all 28602
imp 28603 95
* 27797 575
s 28605
= 10 28606
imp 28607 95
all 28608
imp 28609 95
* 0 28606
+ 28611 8
= 582 28612
imp 28613 95
all 28614
imp 28615 95
imp 28616 95
imp 28610 28617
imp 28618 95
* 27797 133
s 28620
= 10 28621
imp 28622 95
all 28623
imp 28624 95
* 0 28621
+ 28626 8
= 258 28627
imp 28628 95
all 28629
imp 28630 95
imp 28631 95
imp 28625 28632
imp 28633 95
imp 28619 28634
imp 28604 28635
imp 762 28391
imp 25821 28637
all 28638
spec 28639 9 4470
spec 28636 13242 28640
= 28600 9
imp 28642 95
all 28643
imp 28644 95
imp 14372 28645
spec 181 9 4470
spec 28646 582 28647
mp 2111 28648 4470
mp 28599 28641 28649
* 362 575
s 28651
= 10 28652
imp 28653 95
all 28654
imp 28655 95
* 0 28652
+ 28657 8
= 582 28658
imp 28659 95
all 28660
imp 28661 95
imp 28662 95
imp 28656 28663
imp 28664 95
= 14705 28606
imp 28666 95
all 28667
imp 28668 95
+ 28611 14703
= 582 28670
imp 28671 95
all 28672
imp 28673 95
imp 28674 95
imp 28669 28675
imp 28676 95
imp 28665 28677
imp 14015 28678
* 262 582
s 28680
= 14769 28681
imp 28682 95
all 28683
imp 28684 95
* 0 28681
+ 28686 14767
= 753 28687
imp 28688 95
all 28689
imp 28690 95
imp 28691 95
imp 28685 28692
imp 28693 95
imp 762 28694
imp 1360 28695
all 28696
spec 28697 8 4470
spec 28679 0 28698
mp 2111 28699 4470
all 28639
= 175 1328
imp 28702 95
all 28703
imp 28704 95
imp 28705 796
all 28706
all 28707
= 728 1416
imp 28709 95
all 28710
imp 28711 95
imp 687 28665
imp 28712 28713
imp 28708 28714
= 175 3511
imp 28716 95
all 28717
imp 28718 95
* 174 786
s 28720
= 10 28721
imp 28722 95
all 28723
imp 28724 95
* 0 28721
+ 28726 8
= 1356 28727
imp 28728 95
all 28729
imp 28730 95
imp 28731 95
imp 28725 28732
imp 28733 95
imp 28734 762
imp 28719 28735
all 28736
all 28737
imp 28391 762
imp 25821 28739
imp 28738 28740
all 28741
* 174 1356
s 28743
= 10 28744
imp 28745 95
all 28746
imp 28747 95
* 0 28744
+ 28749 8
= 1301 28750
imp 28751 95
all 28752
imp 28753 95
imp 28754 95
imp 28748 28755
imp 28756 95
imp 28757 795
imp 574 28758
all 28759
all 28760
imp 591 795
imp 803 28762
imp 28761 28763
all 28764
all 28765
* 174 1301
s 28767
= 10 28768
imp 28769 95
all 28770
imp 28771 95
* 0 28768
+ 28773 8
= 1492 28774
imp 28775 95
all 28776
imp 28777 95
imp 28778 95
imp 28772 28779
imp 28780 95
= 1356 584
imp 28782 95
all 28783
imp 28784 95
imp 28785 95
imp 581 28786
imp 28787 95
imp 28781 28788
imp 574 28789
all 28790
all 28791
= 753 706
imp 28793 95
all 28794
imp 28795 95
imp 28796 95
imp 704 28797
imp 28798 95
imp 28799 28734
imp 803 28800
imp 28792 28801
all 28802
all 28803
all 28804
* 174 1492
s 28806
= 10 28807
imp 28808 95
all 28809
imp 28810 95
* 0 28807
+ 28812 8
= 1269 28813
imp 28814 95
all 28815
imp 28816 95
imp 28817 95
imp 28811 28818
imp 28819 95
imp 28820 591
imp 574 28821
all 28822
all 28823
imp 810 28757
imp 803 28825
imp 28824 28826
all 28827
all 28828
all 28829
all 28830
= 1272 788
imp 28832 95
all 28833
imp 28834 95
imp 28835 95
imp 785 28836
imp 28837 95
imp 28838 591
imp 574 28839
all 28840
all 28841
= 1492 584
imp 28843 95
all 28844
imp 28845 95
imp 28846 95
imp 581 28847
imp 28848 95
imp 810 28849
imp 803 28850
imp 28842 28851
all 28852
all 28853
all 28854
all 28855
all 28856
spec 819 258 4470
spec 28857 133 28858
spec 28831 118 28859
spec 28805 20 28860
spec 28766 1458 28861
spec 28742 8 28862
spec 28715 0 28863
mp 28701 28864 4470
mp 15709 28865 4470
mp 257 28866 4470
mp 28391 28700 28867
mp 28594 28650 28868
intro 28869
= 28 753
imp 28871 95
all 28872
imp 28873 95
imp 2254 14372
imp 127 28875
spec 216 8 4470
spec 28876 582 28877
= 728 9
imp 28879 95
all 28880
imp 28881 95
imp 28882 127
spec 331 8 4470
spec 28883 582 28884
mp 15709 28885 4470
mp 28874 28878 28886
mp 28579 28887 4470
mp 2111 28870 28888
mp 1047 4470 28889
intro 28890
* 20 1356
s 28892
+ 28893 0
s 9
* 28895 133
s 28896
= 28894 28897
imp 28898 95
all 28899
imp 28900 95
* 0 28897
+ 28902 28892
= 258 28903
imp 28904 95
all 28905
imp 28906 95
imp 28907 95
imp 28901 28908
imp 28909 95
subst 2214 8 582 4470 14493
s 1416
* 28912 133
s 28913
= 14705 28914
imp 28915 95
all 28916
imp 28917 95
* 0 28914
+ 28919 14703
= 258 28920
imp 28921 95
all 28922
imp 28923 95
imp 28924 95
imp 28918 28925
imp 28926 95
* 1381 118
s 28928
= 10 28929
imp 28930 95
all 28931
imp 28932 95
* 0 28929
+ 28934 8
= 133 28935
imp 28936 95
all 28937
imp 28938 95
imp 28939 95
imp 28933 28940
imp 28941 95
= 3078 28929
imp 28943 95
all 28944
imp 28945 95
+ 28934 582
= 133 28947
imp 28948 95
all 28949
imp 28950 95
imp 28951 95
imp 28946 28952
imp 28953 95
* 1416 133
s 28955
= 3218 28956
imp 28957 95
all 28958
imp 28959 95
* 0 28956
+ 28961 753
= 258 28962
imp 28963 95
all 28964
imp 28965 95
imp 28966 95
imp 28960 28967
imp 28968 95
= 10 28956
imp 28970 95
all 28971
imp 28972 95
+ 28961 8
= 258 28974
imp 28975 95
all 28976
imp 28977 95
imp 28978 95
imp 28973 28979
imp 28980 95
imp 28981 14337
imp 28969 28982
* 2380 258
s 28984
= 175 28985
imp 28986 95
all 28987
imp 28988 95
* 0 28985
+ 28990 20
= 575 28991
imp 28992 95
all 28993
imp 28994 95
imp 28995 95
imp 28989 28996
imp 28997 95
= 10 28985
imp 28999 95
all 29000
imp 29001 95
+ 28990 8
= 575 29003
imp 29004 95
all 29005
imp 29006 95
imp 29007 95
imp 29002 29008
imp 29009 95
imp 29010 110
imp 28998 29011
all 29012
= 175 28652
imp 29014 95
all 29015
imp 29016 95
+ 28657 20
= 582 29018
imp 29019 95
all 29020
imp 29021 95
imp 29022 95
imp 29017 29023
imp 29024 95
imp 28665 110
imp 29025 29026
all 29027
all 29028
= 753 525
imp 29030 95
all 29031
imp 29032 95
imp 29033 95
imp 523 29034
imp 29035 95
= 753 680
imp 29037 95
all 29038
imp 29039 95
imp 29040 95
imp 679 29041
imp 29042 95
imp 29043 110
imp 29036 29044
all 29045
all 29046
all 29047
spec 693 118 4470
spec 29048 20 29049
spec 29029 582 29050
spec 29013 575 29051
spec 28983 0 29052
* 1381 258
s 29054
= 3078 29055
imp 29056 95
all 29057
imp 29058 95
* 0 29055
+ 29060 582
= 575 29061
imp 29062 95
all 29063
imp 29064 95
imp 29065 95
imp 29059 29066
imp 29067 95
= 3218 1381
imp 29069 95
all 29070
imp 29071 95
= 3364 1416
imp 29073 95
all 29074
imp 29075 95
* 1416 575
s 29077
= 10 29078
imp 29079 95
all 29080
imp 29081 95
* 0 29078
+ 29083 8
= 582 29084
imp 29085 95
all 29086
imp 29087 95
imp 29088 95
imp 29082 29089
imp 29090 95
imp 29091 28981
imp 29076 29092
spec 28639 582 4470
spec 29093 575 29094
spec 98 1458 4470
mp 29072 29095 29096
mp 29068 29097 4470
mp 28954 29053 29098
= 175 488
imp 29100 95
all 29101
imp 29102 95
* 0 488
+ 29104 20
= 258 29105
imp 29106 95
all 29107
imp 29108 95
imp 29109 95
imp 29103 29110
imp 29111 95
subst 29112 8 582 4470 4470
mp 28942 29099 29113
subst 28927 575 0 29114 4470
subst 28910 582 8 28911 29115
mp 1047 4470 29116
intro 29117
mp 28579 28891 29118
intro 29119
dne 29120
intro 29121
intro 29122
gen 29123
gen 29124
mp 15712 4470 29125
mp 28366 29126 4470
intro 29127
mp 28369 28577 29128
intro 29129
mp 28372 28535 29130
intro 29131
mp 28533 28534 29132
intro 29133
intro 29134
mp 28395 4470 4470
intro 29136
intro 29137
mp 28397 4470 29138
intro 29139
dne 29140
mp 28395 29135 29141
intro 29142
mp 28366 4470 4470
intro 29144
intro 29145
mp 28397 4470 29146
intro 29147
dne 29148
mp 28366 29143 29149
intro 29150
mp 28398 29151 4470
mp 28499 4470 29152
intro 29153
gen 29154
mp 28400 4470 29155
intro 29156
dne 29157
mp 28469 4470 29158
intro 29159
gen 29160
mp 28403 28442 29161
intro 29162
dne 29163
intro 29164
mp 742 4470 4470
intro 29166
intro 29167
mp 841 4470 29168
intro 29169
dne 29170
mp 742 29165 29171
intro 29172
mp 839 4470 4470
intro 29174
intro 29175
mp 841 4470 29176
intro 29177
dne 29178
mp 839 29173 29179
intro 29180
mp 842 4470 4470
intro 29182
intro 29183
mp 844 4470 29184
intro 29185
dne 29186
mp 842 29181 29187
intro 29188
mp 844 4470 28079
intro 29190
dne 29191
mp 238 29189 29192
intro 29193
mp 845 29194 4470
mp 28378 4470 29195
intro 29196
gen 29197
mp 847 4470 29198
intro 29199
dne 29200
mp 28351 4470 29201
intro 29202
gen 29203
mp 850 4470 29204
intro 29205
dne 29206
intro 29207
gen 29208
gen 29209
gen 29210
mp 894 28324 29211
intro 29212
* 362 582
s 29214
= 10 29215
imp 29216 95
all 29217
imp 29218 95
* 0 29215
+ 29220 8
= 753 29221
imp 29222 95
all 29223
imp 29224 95
imp 29225 95
imp 29219 29226
imp 29227 95
imp 29228 95
all 29229
imp 795 95
all 29231
imp 29232 95
= 1356 250
imp 29234 95
all 29235
imp 29236 95
imp 29237 95
imp 248 29238
imp 29239 95
imp 29240 95
all 29241
imp 29242 95
all 29243
spec 399 575 4470
spec 29244 258 29245
spec 29233 8 29246
= 175 29215
imp 29248 95
all 29249
imp 29250 95
+ 29220 20
= 753 29252
imp 29253 95
all 29254
imp 29255 95
imp 29256 95
imp 29251 29257
imp 29258 95
* 624 753
s 29260
= 10 29261
imp 29262 95
all 29263
imp 29264 95
* 0 29261
+ 29266 8
= 786 29267
imp 29268 95
all 29269
imp 29270 95
imp 29271 95
imp 29265 29272
imp 29273 95
* 624 575
s 29275
= 175 29276
imp 29277 95
all 29278
imp 29279 95
* 0 29276
+ 29281 20
= 582 29282
imp 29283 95
all 29284
imp 29285 95
imp 29286 95
imp 29280 29287
imp 29288 95
= 10 29276
imp 29290 95
all 29291
imp 29292 95
+ 29281 8
= 582 29294
imp 29295 95
all 29296
imp 29297 95
imp 29298 95
imp 29293 29299
imp 29300 95
imp 29301 110
imp 29289 29302
* 626 582
s 29304
= 175 29305
imp 29306 95
all 29307
imp 29308 95
* 0 29305
+ 29310 20
= 753 29311
imp 29312 95
all 29313
imp 29314 95
imp 29315 95
imp 29309 29316
imp 29317 95
= 10 29305
imp 29319 95
all 29320
imp 29321 95
+ 29310 8
= 753 29323
imp 29324 95
all 29325
imp 29326 95
imp 29327 95
imp 29322 29328
imp 29329 95
imp 29330 110
imp 29318 29331
all 29332
* 362 753
s 29334
= 175 29335
imp 29336 95
all 29337
imp 29338 95
* 0 29335
+ 29340 20
= 786 29341
imp 29342 95
all 29343
imp 29344 95
imp 29345 95
imp 29339 29346
imp 29347 95
= 10 29335
imp 29349 95
all 29350
imp 29351 95
+ 29340 8
= 786 29353
imp 29354 95
all 29355
imp 29356 95
imp 29357 95
imp 29352 29358
imp 29359 95
imp 29360 110
imp 29348 29361
all 29362
all 29363
= 1356 525
imp 29365 95
all 29366
imp 29367 95
imp 29368 95
imp 523 29369
imp 29370 95
= 1356 680
imp 29372 95
all 29373
imp 29374 95
imp 29375 95
imp 679 29376
imp 29377 95
imp 29378 110
imp 29371 29379
all 29380
all 29381
all 29382
spec 693 258 4470
spec 29383 133 29384
spec 29364 20 29385
spec 29333 0 29386
spec 29303 8 29387
= 625 258
imp 29389 95
all 29390
imp 29391 95
imp 29274 29301
imp 29392 29393
imp 746 28735
all 29395
spec 29396 20 4470
spec 29394 0 29397
mp 16858 29398 4470
mp 29228 29399 4470
mp 27796 29388 29400
mp 27967 29401 4470
subst 29274 0 8 29402 4470
mp 29259 4470 29403
intro 29404
gen 29405
mp 29230 29247 29406
intro 29407
dne 29408
intro 29409
intro 29410
intro 29411
gen 29412
gen 29413
gen 29414
gen 29415
gen 29416
gen 29417
gen 29418
mp 820 29213 29419
intro 29420
imp 427 347
imp 308 29422
all 29423
+ 258 20
+ 29425 0
= 29426 8
imp 29427 95
all 29428
imp 29429 95
imp 29430 95
imp 29424 29431
imp 29432 95
imp 29433 95
imp 308 29434
imp 29435 95
imp 29436 95
all 29437
+ 575 118
+ 29439 0
= 29440 8
imp 29441 95
all 29442
imp 29443 95
imp 29444 95
imp 350 29445
imp 29446 95
imp 29447 95
imp 308 29448
imp 29449 95
imp 29450 95
all 29451
imp 29452 95
spec 360 119 4470
spec 29453 8 29454
imp 795 257
imp 974 29456
all 29457
all 29458
imp 29459 95
imp 1168 29460
imp 29461 95
imp 29462 95
all 29463
imp 29464 95
imp 29465 95
all 29466
imp 29467 95
imp 762 713
imp 746 29469
all 29470
all 29471
imp 29472 95
all 29473
= 11 258
imp 29475 95
all 29476
imp 29477 95
imp 29478 347
imp 308 29479
all 29480
imp 795 713
imp 974 29482
all 29483
all 29484
imp 29485 95
all 29486
imp 29487 95
imp 14207 29488
imp 29481 29489
imp 308 29490
imp 28734 713
imp 574 29492
all 29493
all 29494
imp 29495 95
all 29496
imp 29497 95
imp 2995 29498
imp 350 29499
imp 308 29500
all 29501
= 1301 584
imp 29503 95
all 29504
imp 29505 95
imp 29506 95
imp 581 29507
imp 29508 95
imp 29509 713
imp 574 29510
all 29511
all 29512
imp 29513 95
all 29514
imp 29515 95
imp 3138 29516
imp 350 29517
imp 308 29518
all 29519
all 29520
spec 726 133 4470
spec 29521 118 29522
spec 29502 20 29523
spec 29491 0 29524
mp 308 29525 4470
mp 29424 29526 4470
= 11996 29425
imp 29528 95
all 29529
imp 29530 95
= 2693 29439
imp 29532 95
all 29533
imp 29534 95
imp 29444 14207
imp 29535 29536
= 2991 20
imp 29538 95
all 29539
imp 29540 95
imp 114 2995
imp 29541 29542
all 29543
spec 131 133 4470
spec 29544 22988 29545
spec 29537 0 29546
= 22988 22988
spec 29529 8 4470
refl 22988
law 29550
mp 29548 29549 29551
intro 29552
mp 29531 29547 29553
mp 29430 29554 4470
mp 12000 29527 29555
= 1380 2116
imp 29557 95
all 29558
imp 29559 95
+ 2121 258
= 20 29561
imp 29562 95
all 29563
imp 29564 95
imp 29565 95
imp 29560 29566
imp 29567 95
imp 28734 257
imp 2111 29569
all 29570
all 29571
imp 29572 95
imp 29568 29573
imp 29574 95
imp 29575 95
all 29576
imp 29577 95
imp 29578 95
all 29579
imp 29580 95
s 16976
= 625 29582
imp 29583 95
all 29584
imp 29585 95
* 0 29582
+ 29587 133
= 8 29588
imp 29589 95
all 29590
imp 29591 95
imp 29592 95
imp 29586 29593
imp 29594 95
= 133 28384
imp 29596 95
all 29597
imp 29598 95
imp 29599 95
imp 28382 29600
imp 29601 95
= 118 28384
imp 29603 95
all 29604
imp 29605 95
imp 29606 95
imp 28382 29607
imp 29608 95
imp 29602 29609
imp 974 29610
all 29611
all 29612
imp 29613 95
imp 29595 29614
imp 29615 95
imp 29616 95
all 29617
imp 29478 479
imp 308 29619
all 29620
imp 14211 560
imp 308 29622
all 29623
* 852 133
s 29625
= 175 29626
imp 29627 95
all 29628
imp 29629 95
* 0 29626
+ 29631 20
= 8 29632
imp 29633 95
all 29634
imp 29635 95
imp 29636 95
imp 29630 29637
imp 29638 95
= 258 584
imp 29640 95
all 29641
imp 29642 95
imp 29643 95
imp 581 29644
imp 29645 95
imp 29646 598
imp 2111 29647
all 29648
all 29649
imp 29650 95
imp 29639 29651
imp 29652 95
imp 29653 95
all 29654
imp 29655 95
imp 343 29656
imp 29624 29657
imp 556 29658
imp 343 431
imp 308 29660
all 29661
= 8 27960
imp 29663 95
all 29664
imp 29665 95
imp 29666 95
imp 27959 29667
imp 29668 95
= 575 755
imp 29670 95
all 29671
imp 29672 95
imp 29673 95
imp 752 29674
imp 29675 95
= 118 755
imp 29677 95
all 29678
imp 29679 95
imp 29680 95
imp 752 29681
imp 29682 95
imp 29676 29683
imp 574 29684
all 29685
all 29686
imp 29687 95
imp 29669 29688
imp 29689 95
imp 29690 95
all 29691
imp 29692 95
imp 427 29693
imp 29662 29694
imp 423 29695
all 29696
spec 614 0 4470
spec 613 8 29698
spec 29697 118 29699
spec 29659 20 29700
mp 304 29701 4470
mp 29621 29702 4470
= 29440 20
imp 29704 95
all 29705
imp 29706 95
= 119 29439
imp 29708 95
all 29709
imp 29710 95
= 134 13408
imp 29712 95
all 29713
imp 29714 95
+ 13408 0
= 29716 8
imp 29717 95
all 29718
imp 29719 95
imp 29720 698
imp 29715 29721
spec 16038 29425 16039
spec 29722 8 29723
+ 20 258
= 29725 29425
spec 29709 258 4470
spec 23192 258 23193
mp 29726 29727 29728
intro 29729
mp 29711 29724 29730
mp 29707 29731 4470
mp 123 29703 29732
imp 28757 257
imp 1454 29734
all 29735
all 29736
imp 29737 95
imp 2360 29738
imp 29739 95
imp 29740 95
all 29741
imp 29742 95
imp 29743 95
all 29744
imp 29745 95
spec 29744 0 4470
imp 795 29609
imp 974 29748
all 29749
all 29750
imp 29751 95
imp 29595 29752
imp 29753 95
spec 29576 20 4470
mp 29595 4470 4470
= 258 28658
imp 29757 95
all 29758
imp 29759 95
imp 29760 95
imp 28656 29761
imp 29762 95
= 133 28658
imp 29764 95
all 29765
imp 29766 95
imp 29767 95
imp 28656 29768
imp 29769 95
imp 29763 29770
imp 13988 29771
= 258 755
imp 29773 95
all 29774
imp 29775 95
imp 29776 95
imp 752 29777
imp 29778 95
imp 29676 29779
imp 1454 29780
all 29781
spec 29782 8 4470
spec 29772 0 29783
mp 974 29784 4470
* 362 786
s 29786
= 10 29787
imp 29788 95
all 29789
imp 29790 95
* 0 29787
+ 29792 8
= 1356 29793
imp 29794 95
all 29795
imp 29796 95
imp 29797 95
imp 29791 29798
imp 29799 95
imp 29800 29763
imp 13988 29801
imp 28757 29676
imp 1454 29803
all 29804
spec 29805 8 4470
spec 29802 0 29806
mp 974 29807 4470
mp 795 29808 4470
mp 29602 29785 29809
intro 29810
intro 29811
gen 29812
gen 29813
mp 29751 29756 29814
intro 29815
mp 29754 29755 29816
intro 29817
mp 29578 29747 29818
intro 29819
intro 29820
mp 29613 4470 4470
intro 29822
intro 29823
mp 29615 4470 29824
intro 29825
dne 29826
mp 29613 29821 29827
intro 29828
intro 29756
intro 29830
mp 29615 4470 29831
intro 29832
dne 29833
mp 29595 29829 29834
intro 29835
mp 29616 29836 4470
mp 29746 4470 29837
intro 29838
gen 29839
mp 29618 29733 29840
intro 29841
dne 29842
mp 29581 4470 29843
intro 29844
gen 29845
mp 29474 29556 29846
intro 29847
dne 29848
intro 29849
mp 29430 4470 4470
intro 29851
intro 29852
mp 29432 4470 29853
intro 29854
dne 29855
mp 29430 29850 29856
intro 29857
mp 29424 4470 4470
intro 29859
intro 29860
mp 29432 4470 29861
intro 29862
dne 29863
mp 29424 29858 29864
intro 29865
mp 29433 4470 4470
intro 29867
intro 29868
mp 29435 4470 29869
intro 29870
dne 29871
mp 29433 29866 29872
intro 29873
mp 308 4470 4470
intro 29875
intro 29876
mp 29435 4470 29877
intro 29878
dne 29879
mp 308 29874 29880
intro 29881
mp 29436 29882 4470
mp 29468 4470 29883
intro 29884
gen 29885
mp 29438 29455 29886
intro 29887
dne 29888
gen 29889
gen 29890
gen 29891
gen 29892
mp 779 29421 29893
intro 29894
imp 762 29609
imp 13908 29896
all 29897
all 29898
imp 29899 95
all 29900
imp 29901 95
imp 343 29902
all 29903
= 28 20
imp 29905 95
all 29906
imp 29907 95
spec 29903 8 4470
spec 98 8 4470
mp 29908 29909 29910
intro 29911
= 175 624
imp 29913 95
all 29914
imp 29915 95
imp 29916 29896
all 29917
all 29918
imp 29919 95
all 29920
imp 29921 95
imp 486 29922
imp 29903 29923
all 29924
= 5 20
imp 29926 95
all 29927
imp 29928 95
imp 242 714
all 29930
all 29931
imp 29932 95
all 29933
imp 29934 95
imp 29929 29935
ind 29903
= 1 250
imp 29938 95
all 29939
imp 29940 95
imp 29941 95
imp 248 29942
imp 29943 95
imp 28391 29944
imp 242 29945
all 29946
all 29947
spec 29933 1 4470
= 175 20
imp 29950 95
all 29951
imp 29952 95
spec 187 8 4470
= 728 1
imp 29955 95
all 29956
imp 29957 95
imp 103 14372
imp 29958 29959
spec 27847 1 27848
spec 29960 8 29961
mp 242 29962 4470
spec 103 8 4470
mp 29929 29963 29964
mp 29953 29954 29965
intro 29966
dne 29967
intro 29968
intro 29969
gen 29970
gen 29971
mp 29948 29949 29972
intro 29973
intro 29974
mp 29936 29937 29975
mp 343 4470 4470
= 175 626
imp 29978 95
all 29979
imp 29980 95
imp 795 598
imp 29981 29982
all 29983
all 29984
imp 29985 95
all 29986
imp 29987 95
imp 28665 95
all 29989
imp 762 95
all 29991
imp 29992 95
= 786 250
imp 29994 95
all 29995
imp 29996 95
imp 29997 95
imp 248 29998
imp 29999 95
imp 30000 95
all 30001
imp 30002 95
all 30003
spec 399 258 4470
spec 30004 133 30005
spec 29993 8 30006
imp 28734 29683
imp 856 30008
all 30009
all 30010
imp 30011 95
all 30012
imp 30013 95
* 624 258
s 30015
= 175 30016
imp 30017 95
all 30018
imp 30019 95
* 0 30016
+ 30021 20
= 8 30022
imp 30023 95
all 30024
imp 30025 95
imp 30026 95
imp 30020 30027
imp 30028 95
imp 29779 29683
imp 746 30030
all 30031
all 30032
imp 30033 95
imp 30029 30034
imp 30035 95
imp 30036 95
all 30037
= 65 575
imp 30039 95
all 30040
imp 30041 95
imp 29478 30042
imp 308 30043
all 30044
* 626 575
s 30046
= 175 30047
imp 30048 95
all 30049
imp 30050 95
* 0 30047
+ 30052 20
= 8 30053
imp 30054 95
all 30055
imp 30056 95
imp 30057 95
imp 30051 30058
imp 30059 95
= 575 788
imp 30061 95
all 30062
imp 30063 95
imp 30064 95
imp 785 30065
imp 30066 95
= 118 788
imp 30068 95
all 30069
imp 30070 95
imp 30071 95
imp 785 30072
imp 30073 95
imp 30067 30074
imp 974 30075
all 30076
all 30077
imp 30078 95
imp 30060 30079
imp 30080 95
imp 30081 95
all 30082
imp 30083 95
imp 29478 30084
imp 30045 30085
imp 2169 30086
= 295 575
imp 30088 95
all 30089
imp 30090 95
= 65 582
imp 30092 95
all 30093
imp 30094 95
imp 343 30095
imp 308 30096
all 30097
= 8 29252
imp 30099 95
all 30100
imp 30101 95
imp 30102 95
imp 29251 30103
imp 30104 95
= 582 28727
imp 30106 95
all 30107
imp 30108 95
imp 30109 95
imp 28725 30110
imp 30111 95
= 118 28727
imp 30113 95
all 30114
imp 30115 95
imp 30116 95
imp 28725 30117
imp 30118 95
imp 30112 30119
imp 574 30120
all 30121
all 30122
imp 30123 95
imp 30105 30124
imp 30125 95
imp 30126 95
all 30127
imp 30128 95
imp 14211 30129
imp 30098 30130
imp 30091 30131
all 30132
= 753 584
imp 30134 95
all 30135
imp 30136 95
imp 30137 95
imp 581 30138
imp 30139 95
imp 30140 598
imp 574 30141
all 30142
all 30143
imp 30144 95
imp 570 30145
imp 30146 95
imp 30147 95
all 30148
imp 30149 95
imp 343 30150
imp 563 30151
imp 556 30152
all 30153
all 30154
spec 614 8 4470
spec 30155 118 30156
spec 30133 20 30157
spec 30087 0 30158
mp 423 30159 4470
= 11 582
imp 30161 95
all 30162
imp 30163 95
imp 30164 30042
imp 308 30165
spec 30166 0 4470
mp 308 30167 4470
= 134 575
imp 30169 95
all 30170
imp 30171 95
= 28 258
imp 30173 95
all 30174
imp 30175 95
imp 12000 114
imp 30176 30177
spec 131 0 4470
spec 130 118 30179
spec 30178 258 30180
mp 427 30181 4470
mp 30172 30182 4470
mp 14211 30168 30183
intro 30184
intro 30185
gen 30186
mp 434 30160 30187
= 2991 133
imp 30189 95
all 30190
imp 30191 95
imp 3138 114
imp 28874 30193
spec 130 575 30179
spec 30194 118 30195
* 624 582
s 30197
= 10 30198
imp 30199 95
all 30200
imp 30201 95
* 0 30198
+ 30203 8
= 753 30204
imp 30205 95
all 30206
imp 30207 95
imp 30208 95
imp 30202 30209
imp 30210 95
= 11 753
imp 30212 95
all 30213
imp 30214 95
imp 30211 30215
= 11 786
imp 30217 95
all 30218
imp 30219 95
imp 795 30220
all 30221
= 11 1356
imp 30223 95
all 30224
imp 30225 95
imp 29240 30226
all 30227
all 30228
spec 619 575 4470
spec 30229 258 30230
spec 30222 20 30231
spec 30216 0 30232
mp 28665 30233 4470
mp 30164 30196 30234
mp 30192 30235 4470
mp 427 30188 30236
imp 28757 30074
imp 15011 30238
all 30239
all 30240
imp 30241 95
all 30242
imp 30243 95
spec 30242 0 4470
= 8 258
imp 30246 95
= 728 582
imp 30248 95
all 30249
imp 30250 95
= 575 29353
imp 30252 95
all 30253
imp 30254 95
imp 30255 95
imp 29352 30256
imp 30257 95
= 133 29353
imp 30259 95
all 30260
imp 30261 95
imp 30262 95
imp 29352 30263
imp 30264 95
imp 30258 30265
imp 30251 30266
= 258 28727
imp 30268 95
all 30269
imp 30270 95
imp 30271 95
imp 28725 30272
imp 30273 95
imp 30112 30274
imp 2111 30275
all 30276
spec 30277 8 4470
spec 30267 0 30278
mp 746 30279 4470
* 362 1356
s 30281
= 10 30282
imp 30283 95
all 30284
imp 30285 95
* 0 30282
+ 30287 8
= 1301 30288
imp 30289 95
all 30290
imp 30291 95
imp 30292 95
imp 30286 30293
imp 30294 95
imp 30295 30258
imp 30251 30296
imp 28781 30112
imp 2111 30298
all 30299
spec 30300 8 4470
spec 30297 0 30301
mp 746 30302 4470
mp 28734 30303 4470
mp 29779 30280 30304
intro 30305
= 28 575
imp 30307 95
all 30308
imp 30309 95
spec 28876 258 28877
spec 28883 258 28884
mp 856 30312 4470
mp 30310 30311 30313
mp 30247 30314 4470
mp 746 30306 30315
mp 29683 4470 30316
intro 30317
* 9 753
s 30319
= 175 30320
imp 30321 95
all 30322
imp 30323 95
* 0 30320
+ 30325 20
= 133 30326
imp 30327 95
all 30328
imp 30329 95
imp 30330 95
imp 30324 30331
imp 30332 95
subst 2214 8 258 4470 14493
* 852 786
s 30335
= 10 30336
imp 30337 95
all 30338
imp 30339 95
* 0 30336
+ 30341 8
= 1356 30342
imp 30343 95
all 30344
imp 30345 95
imp 30346 95
imp 30340 30347
imp 30348 95
* 1458 753
s 30350
= 10 30351
imp 30352 95
all 30353
imp 30354 95
* 0 30351
+ 30356 8
= 133 30357
imp 30358 95
all 30359
imp 30360 95
imp 30361 95
imp 30355 30362
imp 30363 95
= 625 30336
imp 30365 95
all 30366
imp 30367 95
+ 30341 133
= 1356 30369
imp 30370 95
all 30371
imp 30372 95
imp 30373 95
imp 30368 30374
imp 30375 95
* 1458 1356
s 30377
= 1380 30378
imp 30379 95
all 30380
imp 30381 95
* 0 30378
+ 30383 258
= 1301 30384
imp 30385 95
all 30386
imp 30387 95
imp 30388 95
imp 30382 30389
imp 30390 95
= 10 30378
imp 30392 95
all 30393
imp 30394 95
+ 30383 8
= 1301 30396
imp 30397 95
all 30398
imp 30399 95
imp 30400 95
imp 30395 30401
imp 30402 95
imp 30403 15911
imp 30391 30404
* 1381 1301
s 30406
= 175 30407
imp 30408 95
all 30409
imp 30410 95
* 0 30407
+ 30412 20
= 1492 30413
imp 30414 95
all 30415
imp 30416 95
imp 30417 95
imp 30411 30418
imp 30419 95
= 10 30407
imp 30421 95
all 30422
imp 30423 95
+ 30412 8
= 1492 30425
imp 30426 95
all 30427
imp 30428 95
imp 30429 95
imp 30424 30430
imp 30431 95
imp 30432 110
imp 30420 30433
all 30434
* 362 1492
s 30436
= 175 30437
imp 30438 95
all 30439
imp 30440 95
* 0 30437
+ 30442 20
= 1269 30443
imp 30444 95
all 30445
imp 30446 95
imp 30447 95
imp 30441 30448
imp 30449 95
= 10 30437
imp 30451 95
all 30452
imp 30453 95
+ 30442 8
= 1269 30455
imp 30456 95
all 30457
imp 30458 95
imp 30459 95
imp 30454 30460
imp 30461 95
imp 30462 110
imp 30450 30463
all 30464
all 30465
= 1272 525
imp 30467 95
all 30468
imp 30469 95
imp 30470 95
imp 523 30471
imp 30472 95
= 1272 680
imp 30474 95
all 30475
imp 30476 95
imp 30477 95
imp 679 30478
imp 30479 95
imp 30480 110
imp 30473 30481
all 30482
all 30483
all 30484
spec 693 786 4470
spec 30485 753 30486
spec 30466 258 30487
spec 30435 118 30488
spec 30405 0 30489
mp 30376 30490 4470
mp 30349 30491 4470
subst 30364 118 0 30492 4470
intro 30493
* 9 1356
s 30495
= 175 30496
imp 30497 95
all 30498
imp 30499 95
* 0 30496
+ 30501 20
= 1301 30502
imp 30503 95
all 30504
imp 30505 95
imp 30506 95
imp 30500 30507
imp 30508 95
subst 8333 258 8 30334 8335
subst 30509 8 258 30510 4470
mp 30349 30494 30511
subst 30333 258 8 30334 30512
mp 29683 4470 30513
intro 30514
mp 30247 30318 30515
intro 30516
dne 30517
intro 30518
intro 30519
gen 30520
gen 30521
mp 30011 30245 30522
intro 30523
intro 30524
mp 30033 4470 4470
intro 30526
intro 30527
mp 30035 4470 30528
intro 30529
dne 30530
mp 30033 30525 30531
intro 30532
mp 30029 4470 4470
intro 30534
intro 30535
mp 30035 4470 30536
intro 30537
dne 30538
mp 30029 30533 30539
intro 30540
mp 30036 30541 4470
mp 30244 4470 30542
intro 30543
gen 30544
mp 30038 30237 30545
intro 30546
dne 30547
mp 30014 4470 30548
intro 30549
gen 30550
mp 29990 30007 30551
intro 30552
dne 30553
mp 29988 4470 30554
intro 30555
gen 30556
mp 29901 29977 30557
intro 30558
dne 30559
intro 30560
= 28 174
imp 30562 95
all 30563
imp 30564 95
imp 192 114
imp 30565 30566
spec 130 199 30179
spec 30567 20 30568
spec 108 0 4470
mp 108 30569 30570
mp 486 30571 4470
mp 343 30561 30572
intro 30573
intro 30574
gen 30575
mp 29925 29976 30576
mp 29904 29912 30577
intro 30578
intro 30579
intro 30580
gen 30581
gen 30582
gen 30583
gen 30584
mp 727 29895 30585
intro 30586
+ 533 8
= 30588 258
imp 30589 95
all 30590
imp 30591 95
imp 30592 95
imp 679 30593
imp 30594 95
+ 533 20
= 30596 258
imp 30597 95
all 30598
imp 30599 95
imp 30600 95
imp 523 30601
imp 30602 95
= 728 30016
imp 30604 95
all 30605
imp 30606 95
* 30016 0
+ 30608 118
= 30609 575
imp 30610 95
all 30611
imp 30612 95
imp 30613 95
imp 30607 30614
imp 30615 95
= 10 30016
imp 30617 95
all 30618
imp 30619 95
+ 30608 8
= 30621 575
imp 30622 95
all 30623
imp 30624 95
imp 30625 95
imp 30620 30626
imp 30627 95
imp 30628 2253
imp 30616 30629
* 30047 0
+ 30631 20
= 30632 582
imp 30633 95
all 30634
imp 30635 95
imp 30636 95
imp 30051 30637
imp 30638 95
= 10 30047
imp 30640 95
all 30641
imp 30642 95
+ 30631 8
= 30644 582
imp 30645 95
all 30646
imp 30647 95
imp 30648 95
imp 30643 30649
imp 30650 95
imp 30651 110
imp 30639 30652
all 30653
= 650 753
imp 30655 95
all 30656
imp 30657 95
imp 30658 95
imp 649 30659
imp 30660 95
= 368 753
imp 30662 95
all 30663
imp 30664 95
imp 30665 95
imp 366 30666
imp 30667 95
imp 30668 110
imp 30661 30669
all 30670
all 30671
spec 669 133 4470
spec 30672 243 30673
spec 30654 8 30674
spec 30630 0 30675
+ 30021 8
= 575 30677
imp 30678 95
all 30679
imp 30680 95
imp 30681 95
imp 30620 30682
imp 30683 95
imp 30684 30628
* 577 0
+ 30686 8
= 30687 582
imp 30688 95
all 30689
imp 30690 95
imp 30691 95
imp 581 30692
imp 30693 95
imp 591 30694
all 30695
= 753 250
imp 30697 95
all 30698
imp 30699 95
imp 30700 95
imp 248 30701
imp 30702 95
= 382 753
imp 30704 95
all 30705
imp 30706 95
imp 30707 95
imp 248 30708
imp 30709 95
imp 30703 30710
all 30711
all 30712
spec 674 133 4470
spec 30713 118 30714
spec 30696 20 30715
spec 30685 8 30716
mp 532 30717 4470
mp 30603 30676 30718
spec 30685 0 30716
mp 687 30720 4470
mp 30595 30719 30721
intro 30722
intro 30723
gen 30724
gen 30725
gen 30726
gen 30727
gen 30728
mp 694 30587 30729
intro 30730
mp 248 4470 4470
intro 30732
intro 30733
mp 256 4470 30734
intro 30735
dne 30736
mp 248 4470 30737
mp 254 4470 4470
intro 30739
intro 30740
mp 256 4470 30741
intro 30742
dne 30743
spec 30598 0 4470
* 491 8
+ 30746 20
= 30747 0
subst 13747 133 250 4470 14340
= 30747 45
= 533 524
spec 72 244 4470
spec 30751 0 30752
refl 382
law 30754
subst 30750 381 249 30753 30755
subst 30748 250 133 30749 30756
mp 383 30745 30757
intro 30758
mp 30600 4470 30759
intro 30760
gen 30761
mp 253 30744 30762
intro 30763
dne 30764
mp 386 30738 30765
intro 30766
intro 30767
gen 30768
gen 30769
gen 30770
gen 30771
mp 675 30731 30772
intro 30773
imp 636 95
all 30775
+ 631 20
= 632 30777
= 14326 23191
= 133 118
imp 30779 30780
spec 14332 20 14333
spec 30781 631 30782
+ 27654 133
= 30784 0
= 575 0
* 626 0
+ 30787 118
+ 27654 118
= 30788 30789
imp 343 2253
imp 127 30791
spec 220 8 4470
spec 30792 0 30793
= 728 626
imp 30795 95
all 30796
imp 30797 95
= 625 852
imp 30799 95
all 30800
imp 30801 95
+ 994 118
= 30803 575
+ 30787 133
= 30805 575
imp 30806 210
imp 30804 30807
imp 30802 30808
= 1380 1458
imp 30810 95
all 30811
imp 30812 95
+ 2115 133
= 30814 582
* 852 0
+ 30816 258
= 30817 582
imp 30818 210
imp 30815 30819
imp 30813 30820
all 30821
= 1327 1381
imp 30823 95
all 30824
imp 30825 95
+ 1459 258
= 30827 753
* 1458 0
+ 30829 20
= 30830 753
imp 30831 210
imp 30828 30832
imp 30826 30833
all 30834
all 30835
= 625 1416
imp 30837 95
all 30838
imp 30839 95
+ 1382 118
= 30841 786
* 1381 0
+ 30843 20
= 30844 786
imp 30845 210
imp 30842 30846
imp 30840 30847
all 30848
all 30849
all 30850
all 14261
spec 644 258 4470
spec 30852 133 30853
spec 30851 20 30854
spec 30836 118 30855
spec 30822 0 30856
spec 30809 8 30857
mp 30798 30858 4470
mp 636 30859 4470
mp 633 30860 4470
mp 114 30794 30861
= 1380 852
imp 30863 95
all 30864
imp 30865 95
= 30784 575
= 30788 575
imp 30868 343
imp 30867 30869
imp 30866 30870
= 1327 1458
imp 30872 95
all 30873
imp 30874 95
+ 2115 258
= 30876 582
+ 30816 133
= 30878 582
imp 30879 210
imp 30877 30880
imp 30875 30881
all 30882
= 3078 1381
imp 30884 95
all 30885
imp 30886 95
+ 1459 575
= 30888 753
imp 30889 30832
imp 30887 30890
all 30891
all 30892
spec 30851 118 30854
spec 30893 20 30894
spec 30883 8 30895
spec 30871 0 30896
mp 630 30897 4470
mp 633 30898 4470
mp 636 30899 4470
mp 210 30862 30900
subst 2214 8 0 30901 14493
subst 14500 0 8 30902 14502
refl 30777
law 30904
subst 30790 8 0 30903 30905
= 0 30803
refl 635
law 30908
subst 30907 635 258 4470 30909
subst 30786 635 30777 30906 30910
subst 30785 258 30777 30911 4470
mp 30778 30783 30912
mp 15910 4470 30913
intro 30914
gen 30915
mp 30776 4470 30916
intro 30917
dne 30918
mp 40 4470 30919
intro 30920
gen 30921
mp 653 4470 30922
intro 30923
dne 30924
intro 30925
mp 661 4470 4470
intro 30927
intro 30928
mp 663 4470 30929
intro 30930
dne 30931
mp 661 30926 30932
intro 30933
mp 366 4470 4470
intro 30935
intro 30936
mp 663 4470 30937
intro 30938
dne 30939
mp 366 30934 30940
intro 30941
mp 664 30942 4470
intro 30943
mp 654 4470 4470
intro 30945
intro 30946
mp 656 4470 30947
intro 30948
dne 30949
mp 654 30944 30950
intro 30951
intro 14642
intro 30953
mp 656 4470 30954
intro 30955
dne 30956
mp 649 30952 30957
intro 30958
mp 657 30959 4470
intro 30960
intro 30961
gen 30962
gen 30963
gen 30964
gen 30965
mp 670 30774 30966
intro 30967
s 30784
+ 30969 0
= 30970 30784
imp 30971 95
all 30972
imp 30973 95
spec 187 632 4470
+ 30803 0
= 30976 30784
imp 30977 95
all 30978
imp 30979 95
= 30970 30803
imp 30981 95
all 30982
imp 30983 95
+ 28005 258
s 30985
+ 30986 0
+ 17268 133
= 30987 30988
imp 30989 95
all 30990
imp 30991 95
+ 30988 0
= 30993 8
imp 30994 95
all 30995
imp 30996 95
= 30987 8
imp 30998 95
all 30999
imp 31000 95
imp 30997 31001
imp 30992 31002
* 1458 133
+ 31004 575
s 31005
+ 31006 0
= 31007 20
imp 31008 95
all 31009
imp 31010 95
= 31007 8
imp 31012 95
all 31013
imp 31014 95
imp 114 31015
imp 31011 31016
all 31017
s 632
spec 131 31019 4470
spec 31018 635 31020
spec 31003 632 31021
+ 27654 626
+ 31023 0
= 31024 30803
imp 31025 95
all 31026
imp 31027 95
= 30970 31023
imp 31029 95
all 31030
imp 31031 95
+ 28005 852
= 30987 31033
imp 31034 95
all 31035
imp 31036 95
+ 31033 0
= 31038 8
imp 31039 95
all 31040
imp 31041 95
imp 31042 31001
imp 31037 31043
+ 631 624
spec 31018 31045 31020
spec 31044 635 31046
+ 27654 624
+ 31048 0
= 31049 31023
imp 31050 95
all 31051
imp 31052 95
= 30970 31048
imp 31054 95
all 31055
imp 31056 95
+ 28005 626
= 30987 31058
imp 31059 95
all 31060
imp 31061 95
+ 31058 0
= 31063 8
imp 31064 95
all 31065
imp 31066 95
imp 31067 31001
imp 31062 31068
+ 631 362
spec 31018 31070 31020
spec 31069 31045 31071
= 31019 31070
= 30969 0
imp 31074 31001
spec 116 31019 4470
spec 31075 31070 31076
= 0 31048
addS 631 118
law 31079
refl 31070
law 31081
subst 31078 31070 31019 31080 31082
mp 31073 31077 31083
mp 31057 31072 31084
+ 27654 0
= 31086 27654
imp 31087 95
all 31088
imp 31089 95
+ 28005 0
= 31091 28005
imp 31092 95
all 31093
imp 31094 95
+ 28005 8
= 31063 31096
imp 31097 95
all 31098
imp 31099 95
imp 14400 31100
imp 31095 31101
+ 31004 0
= 31103 31004
imp 31104 95
all 31105
imp 31106 95
+ 31004 20
+ 31108 0
+ 31004 8
= 31109 31110
imp 31111 95
all 31112
imp 31113 95
imp 114 31114
imp 31107 31115
all 31116
+ 29054 0
= 31118 118
imp 31119 95
all 31120
imp 31121 95
+ 29054 20
+ 31123 0
= 31124 141
imp 31125 95
all 31126
imp 31127 95
imp 114 31128
imp 31122 31129
all 31130
all 31131
spec 150 631 4470
spec 31132 631 31133
spec 31117 362 31134
spec 31102 624 31135
spec 98 631 4470
mp 31090 31136 31137
mp 630 31138 4470
mp 31053 31085 31139
mp 31032 31047 31140
+ 994 0
= 31142 30803
imp 31143 95
all 31144
imp 31145 95
= 31024 994
imp 31147 95
all 31148
imp 31149 95
= 31038 17268
imp 31151 95
all 31152
imp 31153 95
= 17269 8
imp 31155 95
all 31156
imp 31157 95
imp 31158 31042
imp 31154 31159
+ 31004 1458
+ 31161 0
= 31162 20
imp 31163 95
all 31164
imp 31165 95
= 31162 8
imp 31167 95
all 31168
imp 31169 95
imp 114 31170
imp 31166 31171
all 31172
spec 131 31045 4470
spec 31173 634 31174
spec 31160 635 31175
* 626 174
+ 31177 0
= 31178 994
imp 31179 95
all 31180
imp 31181 95
= 31024 31177
imp 31183 95
all 31184
imp 31185 95
* 852 362
= 31038 31187
imp 31188 95
all 31189
imp 31190 95
+ 31187 0
= 31192 8
imp 31193 95
all 31194
imp 31195 95
imp 31196 31042
imp 31191 31197
* 624 9
spec 31173 31199 31174
spec 31198 634 31200
= 31045 31199
= 31023 0
imp 31203 31042
spec 116 31045 4470
spec 31204 31199 31205
= 0 31177
mulS 624 8
law 31208
refl 31199
law 31210
subst 31207 31199 31045 31209 31211
mp 31202 31206 31212
mp 31186 31201 31213
= 31192 2115
imp 31215 95
all 31216
imp 31217 95
imp 14372 31218
imp 28004 31219
= 3078 1458
imp 31221 95
all 31222
imp 31223 95
= 17282 1459
imp 31225 95
all 31226
imp 31227 95
imp 114 31228
imp 31224 31229
all 31230
= 3218 118
imp 31232 95
all 31233
imp 31234 95
* 1381 20
+ 31236 0
= 31237 154
imp 31238 95
all 31239
imp 31240 95
imp 114 31241
imp 31235 31242
all 31243
all 31244
spec 163 624 4470
spec 31245 624 31246
spec 31231 9 31247
spec 31220 0 31248
mp 28000 31249 28038
mp 192 31250 4470
mp 31182 31214 31251
mp 31150 31176 31252
= 635 635
spec 31144 20 4470
mp 31254 31255 30909
intro 31256
mp 31146 31253 31257
mp 31028 31141 31258
mp 30984 31022 31259
= 635 632
= 30803 0
imp 31262 30997
spec 116 635 4470
spec 31263 632 31264
= 0 30784
refl 632
law 31267
subst 31266 632 258 4470 31268
subst 31262 258 632 31269 4470
mp 31261 31265 31270
mp 30980 31260 31271
mp 30974 30975 31272
intro 31273
mp 192 31274 17310
intro 31275
dne 31276
intro 31277
intro 31278
intro 31279
gen 31280
gen 31281
gen 31282
gen 31283
gen 31284
gen 31285
mp 645 30968 31286
intro 31287
imp 14500 95
spec 216 0 4470
spec 215 8 31290
imp 351 343
spec 212 8 4470
spec 31292 0 31293
mp 206 31294 4470
mp 210 31291 31295
subst 14500 0 8 4470 14502
mp 110 26270 31297
mp 114 4470 31298
intro 31299
mp 31289 31296 31300
intro 31301
gen 31302
gen 31303
mp 623 31288 31304
intro 31305
+ 8 249
= 31307 133
spec 30174 249 4470
* 8 491
+ 20 31310
= 31311 0
spec 20850 249 20851
subst 31312 250 133 30749 31313
mp 31308 31309 31314
intro 31315
mp 30176 4470 31316
intro 31317
gen 31318
mp 253 30744 31319
intro 31320
dne 31321
intro 31322
gen 31323
gen 31324
gen 31325
gen 31326
mp 620 31306 31327
intro 31328
s 14285
* 31330 0
* 30016 20
s 31332
= 31331 31333
imp 31334 95
all 31335
imp 31336 95
imp 2269 31337
all 31338
imp 31339 95
all 31340
imp 210 431
imp 308 31342
all 31343
* 9 575
s 31345
* 31346 0
* 28652 20
s 31348
= 31347 31349
imp 31350 95
all 31351
imp 31352 95
imp 486 31353
all 31354
imp 31355 95
all 31356
imp 31357 95
imp 31344 31358
imp 423 31359
spec 505 20 4470
spec 31360 8 31361
mp 556 31362 4470
mp 563 31363 4470
+ 30021 118
= 8 31365
imp 31366 95
all 31367
imp 31368 95
imp 31369 95
imp 30607 31370
imp 31371 95
imp 762 29683
imp 746 31373
all 31374
all 31375
imp 31376 95
imp 31372 31377
imp 31378 95
imp 31379 95
all 31380
imp 31381 95
s 30746
* 490 258
+ 31384 20
* 31383 31385
+ 258 31386
= 31387 525
imp 31388 95
all 31389
imp 31390 95
imp 31391 95
imp 523 31392
imp 31393 95
* 30047 118
s 31395
* 30046 582
+ 31397 133
* 31396 31398
+ 582 31399
= 31400 584
imp 31401 95
all 31402
imp 31403 95
imp 31404 95
imp 581 31405
imp 31406 95
imp 591 31407
imp 574 31408
all 31409
all 31410
imp 31411 95
imp 31394 31412
imp 31413 95
s 381
* 243 133
+ 31416 8
* 31415 31417
+ 133 31418
spec 31380 31419 4470
= 28 490
imp 31421 95
all 31422
imp 31423 95
imp 127 28882
spec 181 8 4470
spec 31425 243 31426
= 134 490
imp 31428 95
all 31429
imp 31430 95
= 28 133
imp 31432 95
all 31433
imp 31434 95
imp 12000 127
imp 14199 31436
= 134 20
imp 31438 95
all 31439
imp 31440 95
imp 114 698
imp 31441 31442
all 31443
spec 131 8 4470
spec 31444 118 31445
spec 31437 243 31446
mp 31435 31447 4470
+ 12556 0
= 31449 490
imp 31450 95
all 31451
imp 31452 95
= 134 12556
imp 31454 95
all 31455
imp 31456 95
= 11996 12559
imp 31458 95
all 31459
imp 31460 95
+ 12559 0
= 31462 8
imp 31463 95
all 31464
imp 31465 95
imp 31466 12000
imp 31461 31467
spec 26306 23051 26307
spec 31468 243 31469
= 118 23051
spec 26311 23051 26312
= 0 12556
refl 23051
law 31474
subst 31473 23051 118 23058 31475
mp 31471 31472 31476
mp 31457 31470 31477
= 31462 631
imp 31479 95
all 31480
imp 31481 95
imp 12000 31482
imp 14151 31483
= 295 626
imp 31485 95
all 31486
imp 31487 95
+ 12721 0
= 31489 994
imp 31490 95
all 31491
imp 31492 95
imp 114 31493
imp 31488 31494
all 31495
= 31489 154
imp 31497 95
all 31498
imp 31499 95
imp 114 31500
imp 556 31501
all 31502
all 31503
spec 163 57 4470
spec 31504 174 31505
spec 31496 118 31506
spec 31484 118 31507
spec 299 20 4470
mp 14147 31508 31509
mp 11990 31510 12042
mp 31453 31478 31511
mp 31431 31448 31512
mp 31424 31427 31513
mp 523 4470 31514
* 0 31417
+ 31516 133
* 31517 244
+ 31518 8
= 31419 31519
spec 31389 31517 4470
s 533
* 31522 31385
+ 258 31523
* 0 31385
+ 31525 258
* 31526 491
+ 31527 20
= 31524 31528
s 30608
* 30015 575
+ 31531 8
* 31530 31532
+ 575 31533
* 0 31532
+ 31535 575
* 31536 30016
+ 31537 8
= 31534 31538
all 31539
s 30631
* 30046 20
+ 31542 8
* 31541 31543
+ 20 31544
* 0 31543
+ 31546 20
* 31547 30047
+ 31548 8
= 31545 31549
all 31550
all 31551
spec 518 243 4470
spec 31552 133 31553
spec 31540 8 31554
spec 31529 0 31555
mp 31520 31521 31556
intro 31557
mp 31391 31515 31558
intro 31559
mp 31394 4470 31560
= 30686 31399
imp 31562 95
all 31563
imp 31564 95
* 29215 0
= 31566 8
imp 31567 95
all 31568
imp 31569 95
+ 753 8
= 31571 29252
imp 31572 95
all 31573
imp 31574 95
imp 31575 95
imp 29251 31576
imp 31577 95
imp 31570 31578
imp 29259 31579
+ 31531 118
* 31333 31581
= 175 29261
imp 31583 95
all 31584
imp 31585 95
+ 29266 20
= 786 31587
imp 31588 95
all 31589
imp 31590 95
imp 31591 95
imp 31586 31592
imp 31593 95
* 29261 0
= 31595 8
imp 31596 95
all 31597
imp 31598 95
= 13157 31587
imp 31600 95
all 31601
imp 31602 95
imp 31603 95
imp 31586 31604
imp 31605 95
imp 31599 31606
imp 31594 31607
all 31608
= 175 29787
imp 31610 95
all 31611
imp 31612 95
+ 29792 20
= 1356 31614
imp 31615 95
all 31616
imp 31617 95
imp 31618 95
imp 31613 31619
imp 31620 95
* 29787 0
= 31622 8
imp 31623 95
all 31624
imp 31625 95
+ 1356 8
= 31627 31614
imp 31628 95
all 31629
imp 31630 95
imp 31631 95
imp 31613 31632
imp 31633 95
imp 31626 31634
imp 31621 31635
all 31636
all 31637
= 1301 525
imp 31639 95
all 31640
imp 31641 95
imp 31642 95
imp 523 31643
imp 31644 95
+ 1301 8
= 31646 525
imp 31647 95
all 31648
imp 31649 95
imp 31650 95
imp 523 31651
imp 31652 95
imp 537 31653
imp 31645 31654
all 31655
all 31656
all 31657
spec 551 575 4470
spec 31658 258 31659
spec 31638 8 31660
spec 31609 0 31661
spec 31580 31582 31662
mp 591 31663 4470
= 30686 31396
imp 31665 95
all 31666
imp 31667 95
* 852 582
s 31669
* 31670 133
s 31671
= 31566 31672
imp 31673 95
all 31674
imp 31675 95
* 31672 8
= 31566 31677
imp 31678 95
all 31679
imp 31680 95
imp 31676 31681
= 31595 20
imp 31683 95
all 31684
imp 31685 95
= 31595 75
imp 31687 95
all 31688
imp 31689 95
imp 31686 31690
all 31691
spec 328 31330 4470
spec 31692 31333 31693
spec 31682 31581 31694
* 9 582
s 31696
* 31697 0
= 31698 31672
imp 31699 95
all 31700
imp 31701 95
imp 13733 31702
spec 31703 8 4470
mp 574 31704 4470
mp 31668 31695 31705
mp 31565 31664 31706
intro 31707
intro 31708
gen 31709
gen 31710
mp 31411 31561 31711
intro 31712
mp 31414 31420 31713
intro 31714
mp 31382 4470 31715
intro 31716
gen 31717
mp 31341 31364 31718
intro 31719
dne 31720
intro 31721
intro 31722
intro 31723
gen 31724
gen 31725
gen 31726
gen 31727
mp 615 31329 31728
intro 31729
mp 523 4470 4470
intro 31731
intro 31732
mp 531 4470 31733
intro 31734
dne 31735
mp 523 4470 31736
mp 529 4470 4470
intro 31738
intro 31739
mp 531 4470 31740
intro 31741
dne 31742
+ 575 20
= 31744 31365
imp 31745 95
all 31746
imp 31747 95
= 30608 20
imp 31749 95
all 31750
+ 582 118
+ 30052 133
= 31752 31753
imp 31754 95
all 31755
imp 31756 95
* 11 30016
+ 31758 118
= 31744 31759
spec 31755 11 4470
* 21 30047
+ 31762 133
= 23191 31763
* 8 30016
+ 31765 118
= 0 582
refl 575
law 31768
subst 31767 575 31766 4470 31769
* 20 30047
+ 31771 133
+ 31772 0
= 31773 31763
* 30047 8
= 0 31775
refl 30608
law 31777
subst 31776 30608 20 4470 31778
subst 2194 20 30608 31779 14542
+ 31772 31775
= 31781 0
* 0 16896
* 8 16896
+ 259 118
+ 31784 31785
+ 8 31786
+ 12661 31787
+ 31783 31788
+ 0 31789
= 0 31763
= 31763 0
+ 31784 259
+ 8 31793
+ 12661 31794
+ 31783 31795
+ 0 31796
+ 31797 118
* 20 25883
+ 31799 15912
+ 20 31800
+ 900 31801
+ 25884 31802
+ 8 31803
+ 31804 133
= 31805 0
+ 31796 118
+ 0 31807
+ 31803 133
+ 8 31809
= 31810 11
= 31809 0
+ 31795 118
+ 31783 31813
+ 31802 133
+ 25884 31815
+ 25884 0
= 31816 31817
= 31815 0
+ 31794 118
+ 12661 31820
+ 31801 133
+ 900 31822
= 31823 26316
= 31822 0
+ 31793 118
+ 8 31826
+ 31800 133
+ 20 31828
= 31829 28
+ 31800 0
+ 15912 0
+ 31799 31832
= 31831 31833
* 118 25917
+ 31835 8
+ 31836 0
+ 31835 11
= 31837 31838
all 31839
spec 26 31784 4470
spec 31840 259 31841
spec 31834 118 31842
refl 31827
law 31844
subst 31830 31826 31786 31843 31845
+ 31801 0
+ 20 31831
= 31847 31848
spec 12499 31793 12500
spec 31849 118 31850
subst 31825 31827 31787 31846 31851
refl 31821
law 31853
subst 31824 31820 31787 31852 31854
+ 31802 0
+ 900 31847
= 31856 31857
+ 25877 8
+ 31859 0
+ 25877 11
= 31860 31861
all 31862
spec 26 12661 4470
spec 31863 31794 31864
spec 31858 118 31865
subst 31819 31821 31788 31855 31866
refl 31814
law 31868
subst 31818 31813 31788 31867 31869
+ 31803 0
+ 25884 31856
= 31871 31872
* 20 25917
+ 31874 8
+ 31875 0
+ 31874 11
= 31876 31877
all 31878
spec 26 31783 4470
spec 31879 31795 31880
spec 31873 118 31881
subst 31812 31814 31789 31870 31882
refl 31808
law 31884
subst 31811 31807 31789 31883 31885
+ 31804 0
+ 8 31871
= 31887 31888
spec 25 31796 22806
spec 31889 118 31890
subst 31806 31808 31790 31886 31891
= 31763 14326
= 31762 0
+ 16896 258
+ 57 31895
* 16 31896
+ 25883 575
+ 57 31898
* 22864 31899
= 31900 0
+ 31783 12661
+ 0 31902
+ 31903 31794
+ 25884 900
+ 8 31905
+ 31906 31801
= 31907 0
+ 31902 31794
+ 0 31909
+ 31905 31801
+ 8 31911
= 31912 11
+ 31905 0
+ 25884 26316
= 31914 31915
spec 31879 12661 31880
spec 31916 31794 31917
refl 31910
law 31919
subst 31913 31909 31796 31918 31920
+ 31906 0
+ 8 31914
= 31922 31923
spec 25 31902 22806
spec 31924 31794 31925
subst 31908 31910 31797 31921 31926
* 0 31896
* 8 31896
+ 31928 31929
* 8 31899
* 20 31899
+ 31931 31932
= 31933 0
+ 31903 31929
+ 31906 31932
= 31936 31922
= 31932 0
* 8 57
* 8 31895
+ 31939 31940
* 20 57
* 20 31898
+ 31942 31943
= 31944 0
+ 8 31940
+ 20 31943
= 31947 28
+ 25883 0
* 20 31949
+ 31799 76
= 31950 31951
all 20831
spec 80 8 4470
spec 31953 16896 31954
spec 31952 258 31955
refl 31946
law 31957
subst 31948 31940 31793 31956 31958
+ 0 31943
= 31944 31960
refl 31941
law 31962
subst 31961 31939 8 27137 31963
subst 31945 31946 31794 31959 31964
* 20 295
+ 31942 76
= 31966 31967
spec 31953 57 31954
spec 31968 31895 31969
subst 31938 31941 31794 31965 31970
refl 31935
law 31972
subst 31937 31929 31794 31971 31973
+ 0 31932
= 31933 31975
= 31931 0
* 0 31895
+ 58 31978
* 8 31898
+ 31939 31980
= 31981 0
+ 0 31978
+ 8 31980
= 31984 11
* 8 31949
+ 25884 65
= 31986 31987
spec 80 0 4470
spec 79 16896 31989
spec 31988 258 31990
refl 31983
law 31992
subst 31985 31978 31902 31991 31993
+ 0 31980
= 31981 31995
spec 59 0 4470
refl 31979
law 31998
subst 31996 58 0 31997 31999
subst 31982 31983 31903 31994 32000
* 8 295
+ 31939 65
= 32002 32003
spec 79 57 31989
spec 32004 31895 32005
subst 31977 31979 31903 32001 32006
refl 31930
law 32008
subst 31976 31928 31903 32007 32009
subst 31934 31935 31904 31974 32010
* 22864 0
+ 65 76
= 32012 32013
spec 86 0 4470
spec 85 8 32015
spec 32014 31896 32016
subst 31901 31930 31904 32011 32017
subst 31901 31904 31797 31927 32018
* 16 30016
* 22864 30047
= 32021 32012
= 30047 0
+ 31895 57
+ 31898 57
= 32025 0
+ 57 258
+ 16896 32027
+ 25883 295
+ 57 31949
= 32029 32030
+ 25917 11
+ 25917 0
+ 8 32033
= 32032 32034
all 32035
spec 37 16896 4470
spec 32036 57 32037
spec 32031 258 32038
+ 16896 27394
+ 575 57
+ 25883 32041
= 32042 31949
+ 0 575
= 2693 32044
spec 18 258 4470
spec 32045 57 32046
refl 32040
law 32048
subst 32043 27394 32027 32047 32049
+ 31898 0
+ 25883 2693
= 32051 32052
+ 25917 8
+ 32054 0
= 32055 32032
all 32056
spec 26 16896 4470
spec 32057 258 32058
spec 32053 57 32059
subst 32026 32040 32028 32050 32060
subst 32026 32028 31896 32039 32061
s 31895
= 0 32025
+ 31895 1
s 32065
+ 31898 1
s 32067
= 32068 199
add0 31895
law 32070
refl 32066
law 32072
subst 32069 32065 31895 32071 32073
addS 31895 1
law 32075
subst 32026 32066 32063 32074 32076
refl 32024
law 32078
subst 32064 32024 32063 32077 32079
= 30047 199
= 30046 0
* 17187 258
* 32027 575
= 32084 0
+ 258 16896
spec 32045 16896 32046
+ 12559 16896
* 57 575
+ 32089 25883
+ 0 25883
= 32090 32091
spec 62 258 4470
refl 32088
law 32094
subst 32092 12559 258 32093 32095
* 32027 0
+ 61 13749
= 32097 32098
spec 12621 133 12622
spec 32099 258 32100
subst 32085 32088 32086 32096 32101
subst 32085 32086 31895 32087 32102
= 30046 15786
= 626 0
= 0 27394
= 27394 0
= 27065 199
add0 133
law 32109
refl 17223
law 32111
subst 32108 17222 133 32110 32112
addS 133 1
law 32114
subst 32107 17223 624 32113 32115
refl 17217
law 32117
subst 32106 17217 624 32116 32118
subst 32105 17217 17187 27397 32119
refl 30015
law 32121
subst 32104 624 17187 32120 32122
subst 32082 32083 31895 32103 32123
refl 30016
law 32125
subst 32081 30015 31895 32124 32126
subst 32023 32063 32024 32080 32127
subst 32023 32024 31896 32062 32128
refl 32020
law 32130
subst 32022 30016 31896 32129 32131
= 31762 30052
refl 31758
law 32134
subst 32133 11 16 20852 32135
subst 31894 32020 31897 32132 32136
subst 31894 31897 31797 32019 32137
refl 31759
law 32139
subst 31893 31758 31797 32138 32140
subst 31792 31798 31790 31892 32141
subst 31791 31759 31790 32142 32140
+ 31787 31903
+ 15912 133
+ 31799 32145
+ 20 32146
+ 32147 31906
= 32148 0
+ 12661 31786
+ 31783 32150
+ 0 32151
+ 8 32152
+ 900 32146
+ 25884 32154
+ 8 32155
+ 20 32156
= 32157 0
+ 8 32151
+ 0 32159
+ 20 32155
+ 8 32161
= 32162 11
= 32161 0
+ 8 32150
+ 31783 32165
+ 20 32154
+ 25884 32167
= 32168 31817
+ 20 26316
+ 900 28
= 32170 32171
spec 20843 12661 20844
spec 32172 31786 32173
refl 32166
law 32175
subst 32169 32165 31788 32174 32176
+ 20 31817
+ 25884 28
= 32178 32179
spec 20843 31783 20844
spec 32180 32150 32181
subst 32164 32166 31789 32177 32182
refl 32160
law 32184
subst 32163 32159 31789 32183 32185
spec 35 32151 20845
subst 32158 32160 31790 32186 32187
+ 31786 31903
+ 8 32189
+ 32146 31906
+ 20 32191
= 32192 28
= 32191 0
+ 12661 31785
+ 31783 32195
+ 0 32196
+ 31784 32197
+ 900 32145
+ 25884 32199
+ 8 32200
+ 31799 32201
= 32202 0
+ 31784 32196
+ 0 32204
+ 31799 32200
+ 8 32206
= 32207 11
= 32206 0
+ 31784 32195
+ 31783 32210
+ 31799 32199
+ 25884 32212
= 32213 31817
+ 31799 26316
+ 31799 0
+ 900 32216
= 32215 32217
+ 31835 0
+ 8 32219
= 31838 32220
all 32221
spec 37 31784 4470
spec 32222 12661 32223
spec 32218 31785 32224
refl 32211
law 32226
subst 32214 32210 32150 32225 32227
+ 31799 31817
+ 25884 32216
= 32229 32230
spec 32222 31783 32223
spec 32231 32195 32232
subst 32209 32211 32151 32228 32233
refl 32205
law 32235
subst 32208 32204 32151 32234 32236
+ 31799 11
+ 8 32216
= 32238 32239
spec 32222 0 32223
spec 32240 32196 32241
subst 32203 32205 32152 32237 32242
+ 31785 31903
+ 31784 32244
+ 32145 31906
+ 31799 32246
= 32247 32216
= 32246 0
+ 12661 118
+ 31783 32250
+ 0 32251
+ 259 32252
+ 900 133
+ 25884 32254
+ 8 32255
+ 15912 32256
= 32257 0
+ 259 32251
+ 0 32259
+ 15912 32255
+ 8 32261
= 32262 11
= 32261 0
+ 259 32250
+ 31783 32265
+ 15912 32254
+ 25884 32267
= 32268 31817
+ 15912 26316
+ 900 31832
= 32270 32271
+ 28278 11
+ 28278 0
+ 8 32274
= 32273 32275
all 32276
spec 37 259 4470
spec 32277 12661 32278
spec 32272 118 32279
refl 32266
law 32281
subst 32269 32265 32195 32280 32282
+ 15912 31817
+ 25884 31832
= 32284 32285
spec 32277 31783 32278
spec 32286 32250 32287
subst 32264 32266 32196 32283 32288
refl 32260
law 32290
subst 32263 32259 32196 32289 32291
+ 15912 11
+ 8 31832
= 32293 32294
spec 32277 0 32278
spec 32295 32251 32296
subst 32258 32260 32197 32292 32297
+ 118 31903
+ 259 32299
+ 133 31906
+ 15912 32301
= 32302 31832
= 32301 0
+ 118 31902
+ 0 32305
+ 133 31905
+ 8 32307
= 32308 11
= 32307 0
+ 118 12661
+ 31783 32311
+ 133 900
+ 25884 32313
= 32314 31817
spec 17214 12661 17215
refl 32312
law 32317
subst 32315 32311 32250 32316 32318
+ 133 31817
+ 25884 134
= 32320 32321
spec 22943 31783 22944
spec 32322 12661 32323
subst 32310 32312 32251 32319 32324
refl 32306
law 32326
subst 32309 32305 32251 32325 32327
spec 22884 31902 22950
subst 32304 32306 32252 32328 32329
refl 32300
law 32331
subst 32303 32299 32252 32330 32332
+ 32145 0
+ 15912 134
= 32334 32335
+ 28278 8
+ 32337 0
= 32338 32273
all 32339
spec 26 259 4470
spec 32340 118 32341
spec 32336 31903 32342
subst 32249 32300 32253 32333 32343
subst 32249 32253 32197 32298 32344
refl 32245
law 32346
subst 32248 32244 32197 32345 32347
+ 32146 0
+ 31799 32334
= 32349 32350
spec 31840 31785 31841
spec 32351 31903 32352
subst 32194 32245 32198 32348 32353
subst 32194 32198 32152 32243 32354
refl 32190
law 32356
subst 32193 32189 32152 32355 32357
+ 32147 0
+ 20 32349
= 32359 32360
spec 12499 31786 12500
spec 32361 31903 32362
subst 32149 32190 32153 32358 32363
subst 32149 32153 31790 32188 32364
+ 31787 30608
+ 32147 31775
= 32367 32359
= 31775 0
* 31896 0
* 31899 8
= 32371 0
* 31895 0
+ 61 32373
* 31898 8
+ 224 32375
= 32376 0
+ 0 32373
+ 8 32375
= 32379 11
= 32375 0
* 16896 0
+ 32382 13749
* 25883 8
+ 32384 13972
= 32385 0
+ 31783 13749
+ 25884 13972
= 32388 31817
= 25956 15786
spec 72 258 4470
spec 32390 0 32391
refl 32387
law 32393
subst 32389 13749 12661 32392 32394
+ 0 13972
= 32385 32396
= 32384 0
* 133 12661
* 258 900
= 32400 0
* 15054 258
* 259 0
* 8 13749
= 32403 32404
spec 91 133 25892
spec 32405 258 32406
* 13714 258
* 13947 575
= 32409 15786
spec 26705 0 26706
refl 32408
law 32412
subst 32410 13714 15054 32411 32413
= 0 32409
* 13972 0
* 575 65
= 32416 32417
all 32418
spec 92 133 4470
spec 32419 0 32420
spec 27313 258 32421
subst 32415 32408 32399 32422 32413
subst 32401 32408 32402 32414 32423
subst 32401 32402 31783 32407 32424
* 133 13749
* 258 13972
= 32427 13749
refl 32426
law 32429
subst 32428 13749 12661 32392 32430
* 25883 0
* 258 25956
= 32432 32433
spec 32419 258 32420
spec 32434 0 32435
subst 32398 32426 32399 32431 32436
subst 32398 32399 31783 32425 32437
refl 32383
law 32439
subst 32397 32382 31783 32438 32440
subst 32386 32387 31902 32395 32441
* 31898 0
+ 32432 25956
= 32443 32444
* 32054 0
* 25917 0
+ 32447 65
= 32446 32448
all 32449
spec 86 16896 4470
spec 32450 258 32451
spec 32445 0 32452
subst 32381 32383 31902 32442 32453
refl 32378
law 32455
subst 32380 32373 31902 32454 32456
+ 0 32375
= 32376 32458
refl 32374
law 32460
subst 32459 61 0 22733 32461
subst 32377 32378 31903 32457 32462
* 31899 0
+ 61 32443
= 32464 32465
spec 12621 31895 12622
spec 32466 0 32467
subst 32372 32374 31903 32463 32468
= 31775 70
subst 32470 30016 31896 32129 31778
subst 32369 32370 31903 32469 32471
refl 32366
law 32473
subst 32368 30608 31903 32472 32474
+ 0 31775
= 31781 32476
= 31772 0
= 31772 14326
= 31771 0
= 31771 76
refl 31765
law 32482
subst 32481 30016 31896 32129 32483
subst 32480 31929 31794 31971 32484
refl 31766
law 32486
subst 32479 31765 31794 32485 32487
subst 32478 31820 31787 31852 32488
+ 31766 30608
refl 32490
law 32491
subst 32477 31766 31787 32489 32492
subst 31782 32366 32144 32475 32493
subst 31782 32144 31790 32365 32494
subst 31782 31790 31759 32143 32495
subst 31774 30608 20 31780 32496
subst 31764 31766 575 31770 32497
mp 31760 31761 32498
intro 32499
mp 31757 4470 32500
intro 32501
gen 32502
mp 31751 4470 32503
intro 32504
dne 32505
mp 31748 4470 32506
intro 32507
gen 32508
mp 528 31743 32509
intro 32510
dne 32511
mp 542 31737 32512
intro 32513
intro 32514
intro 32515
gen 32516
gen 32517
gen 32518
gen 32519
gen 32520
mp 552 31730 32521
intro 32522
* 729 2237
+ 118 32524
= 32525 0
* 0 16791
* 0 16799
* 118 118
* 20 32529
* 0 32530
+ 20 16799
+ 8 32532
+ 32531 32533
+ 32528 32534
+ 32527 32535
+ 70 32536
* 8 2237
+ 32538 118
* 32539 624
+ 32540 20
= 0 32541
= 32541 0
+ 32531 32532
+ 32528 32544
+ 32527 32545
+ 70 32546
+ 32547 8
* 8 16809
* 8 16812
* 133 133
* 118 32551
* 8 32552
+ 118 16812
+ 32553 32554
+ 32550 32555
+ 32549 32556
+ 16839 32557
+ 32558 20
= 32559 0
+ 32546 8
+ 70 32561
+ 32557 20
+ 16839 32563
+ 16839 0
= 32564 32565
= 32563 0
+ 32545 8
+ 32527 32568
+ 32556 20
+ 32549 32570
+ 32549 0
= 32571 32572
= 32570 0
+ 32544 8
+ 32528 32575
+ 32555 20
+ 32550 32577
+ 32550 0
= 32578 32579
= 32577 0
+ 32532 8
+ 32531 32582
+ 32554 20
+ 32553 32584
+ 32553 0
= 32585 32586
= 32584 0
+ 8 16799
+ 20 32589
spec 22881 16799 22887
+ 16799 8
+ 20 32592
+ 16812 20
+ 118 32594
= 32595 119
+ 0 16812
= 16817 32597
spec 18 16799 4470
spec 32598 8 32599
refl 32593
law 32601
subst 32596 32592 32589 32600 32602
+ 32554 0
+ 118 16817
= 32604 32605
spec 22991 16799 22992
spec 32606 8 32607
subst 32588 32593 32590 32603 32608
subst 32588 32590 32533 32591 32609
refl 32583
law 32611
subst 32587 32582 32533 32610 32612
+ 32555 0
+ 32553 32604
= 32614 32615
* 133 7008
* 20 32617
+ 32618 8
+ 32619 0
+ 32618 11
= 32620 32621
all 32622
spec 26 32531 4470
spec 32623 32532 32624
spec 32616 8 32625
subst 32581 32583 32534 32613 32626
refl 32576
law 32628
subst 32580 32575 32534 32627 32629
+ 32556 0
+ 32550 32614
= 32631 32632
* 20 16896
+ 32634 8
+ 32635 0
+ 32634 11
= 32636 32637
all 32638
spec 26 32528 4470
spec 32639 32544 32640
spec 32633 8 32641
subst 32574 32576 32535 32630 32642
refl 32569
law 32644
subst 32573 32568 32535 32643 32645
+ 32557 0
+ 32549 32631
= 32647 32648
* 20 860
+ 32650 8
+ 32651 0
+ 32650 11
= 32652 32653
all 32654
spec 26 32527 4470
spec 32655 32545 32656
spec 32649 8 32657
subst 32567 32569 32536 32646 32658
refl 32562
law 32660
subst 32566 32561 32536 32659 32661
+ 32558 0
+ 16839 32647
= 32663 32664
+ 32592 0
+ 16799 11
= 32666 32667
all 32668
spec 26 70 4470
spec 32669 32546 32670
spec 32665 8 32671
subst 32560 32562 32537 32662 32672
= 32541 45
= 32540 0
+ 32528 20
+ 70 32676
* 32677 17185
+ 32550 118
+ 16839 32679
* 32680 17187
= 32681 0
+ 70 32527
+ 32683 32545
+ 16839 32549
+ 32685 0
+ 16839 32572
= 32686 32687
spec 32669 32527 32670
spec 32688 32545 32689
* 70 17185
* 32676 17185
+ 32691 32692
* 16839 17187
* 32679 17187
+ 32694 32695
= 32696 0
+ 32683 32692
+ 32685 32695
= 32699 32686
= 32695 0
+ 32528 32531
+ 32702 32532
+ 32550 32553
+ 32704 0
+ 32550 32586
= 32705 32706
spec 32639 32531 32640
spec 32707 32532 32708
* 32528 17185
* 20 17185
+ 32710 32711
* 32550 17187
* 118 17187
+ 32713 32714
= 32715 0
+ 32702 32711
+ 32704 32714
= 32718 32705
= 32714 0
+ 31942 16799
* 118 57
+ 32722 16812
= 32723 32597
spec 59 20 4470
refl 32721
law 32726
subst 32724 31942 20 32725 32727
* 118 295
+ 32722 317
= 32729 32730
spec 20815 57 20816
spec 32731 118 32732
subst 32720 32721 32532 32728 32733
refl 32717
law 32735
subst 32719 32711 32532 32734 32736
+ 0 32714
= 32715 32738
= 32713 0
* 32528 57
* 32528 118
+ 32741 32742
* 32550 57
* 32550 133
+ 32744 32745
= 32746 0
+ 32528 32742
+ 32550 32745
= 32749 32579
= 32745 0
* 16799 118
* 0 32752
* 16812 133
* 8 32754
= 32755 65
* 16812 0
* 118 13714
= 32757 32758
all 27310
spec 92 20 4470
spec 32760 118 32761
spec 32759 118 32762
refl 32753
law 32764
subst 32756 32752 32530 32763 32765
* 32550 0
* 8 32757
= 32767 32768
spec 91 16799 25892
spec 32769 118 32770
subst 32751 32753 32531 32766 32771
refl 32748
law 32773
subst 32750 32742 32531 32772 32774
+ 0 32745
= 32746 32776
spec 59 32528 4470
refl 32743
law 32779
subst 32777 32741 32528 32778 32780
subst 32747 32748 32702 32775 32781
* 32550 295
+ 32744 32767
= 32783 32784
* 32634 11
* 32634 8
* 32634 0
+ 32787 32788
= 32786 32789
all 32790
spec 80 32528 4470
spec 32791 57 32792
spec 32785 118 32793
subst 32740 32743 32702 32782 32794
refl 32712
law 32796
subst 32739 32710 32702 32795 32797
subst 32716 32717 32703 32737 32798
* 32679 0
+ 32767 317
= 32800 32801
* 32635 0
+ 32788 65
= 32803 32804
all 32805
spec 86 32528 4470
spec 32806 20 32807
spec 32802 17185 32808
subst 32701 32712 32703 32799 32809
subst 32701 32703 32545 32709 32810
refl 32698
law 32812
subst 32700 32692 32545 32811 32813
+ 0 32695
= 32696 32815
= 32694 0
* 70 57
* 70 118
+ 32818 32819
* 16839 57
* 16839 133
+ 32821 32822
= 32823 0
+ 70 32819
+ 16839 32822
= 32826 32565
spec 25891 118 25893
refl 32825
law 32829
subst 32827 32819 32527 32828 32830
+ 0 32822
= 32823 32832
spec 59 70 4470
refl 32820
law 32835
subst 32833 32818 70 32834 32836
subst 32824 32825 32683 32831 32837
* 16839 295
+ 32821 25889
= 32839 32840
* 16799 11
* 16799 8
* 16799 0
+ 32843 32844
= 32842 32845
all 32846
spec 80 70 4470
spec 32847 57 32848
spec 32841 118 32849
subst 32817 32820 32683 32838 32850
refl 32693
law 32852
subst 32816 32691 32683 32851 32853
subst 32697 32698 32684 32814 32854
* 32680 0
+ 25889 32800
= 32856 32857
* 32592 0
+ 32844 65
= 32859 32860
all 32861
spec 86 70 4470
spec 32862 32676 32863
spec 32858 17185 32864
subst 32682 32693 32684 32855 32865
subst 32682 32684 32547 32690 32866
* 32677 362
* 32680 624
= 32869 32856
refl 32868
law 32871
subst 32870 362 17185 17236 32872
* 0 624
= 32540 32874
= 32539 0
+ 70 32528
+ 32877 20
+ 16839 32550
+ 32879 0
+ 16839 32579
= 32880 32881
spec 32669 32528 32670
spec 32882 20 32883
= 32539 23191
= 32538 0
* 0 32589
* 8 28
+ 16839 65
= 32888 32889
spec 79 8 31989
spec 32890 16799 32891
= 32538 65
= 2237 0
= 2237 45
spec 17048 20 17049
refl 508
law 32897
subst 32895 412 16799 32896 32898
subst 32894 32592 32589 32600 32899
refl 511
law 32901
subst 32893 508 32589 32900 32902
subst 32886 32887 32877 32892 32903
refl 512
law 32905
subst 32885 511 32877 32904 32906
subst 32876 32878 32677 32884 32907
refl 513
law 32909
subst 32875 512 32677 32908 32910
subst 32675 32868 32678 32873 32911
subst 32675 32678 32547 32867 32912
refl 514
law 32914
subst 32674 513 32547 32913 32915
subst 32543 32548 32537 32673 32916
subst 32542 514 32537 32917 32915
+ 32531 32589
+ 32528 32919
+ 32527 32920
+ 70 32921
+ 20 32922
+ 20 16812
+ 32553 32924
+ 32550 32925
+ 32549 32926
+ 16839 32927
+ 118 32928
= 32929 0
+ 20 32921
+ 70 32931
+ 118 32927
+ 16839 32933
= 32934 32565
= 32933 0
+ 20 32920
+ 32527 32937
+ 118 32926
+ 32549 32939
= 32940 32572
= 32939 0
+ 20 32919
+ 32528 32943
+ 118 32925
+ 32550 32945
= 32946 32579
= 32945 0
+ 32531 32590
+ 118 32924
+ 32553 32950
= 32951 32586
refl 32949
law 32953
subst 32952 32590 32533 32591 32954
+ 118 32586
+ 32553 119
= 32956 32957
spec 22885 32531 22886
spec 32958 32589 32959
subst 32948 32949 32534 32955 32960
refl 32944
law 32962
subst 32947 32943 32534 32961 32963
+ 118 32579
+ 32550 119
= 32965 32966
spec 22885 32528 22886
spec 32967 32919 32968
subst 32942 32944 32535 32964 32969
refl 32938
law 32971
subst 32941 32937 32535 32970 32972
+ 118 32572
+ 32549 119
= 32974 32975
spec 22885 32527 22886
spec 32976 32920 32977
subst 32936 32938 32536 32973 32978
refl 32932
law 32980
subst 32935 32931 32536 32979 32981
+ 118 32565
+ 16839 119
= 32983 32984
spec 22885 70 22886
spec 32985 32921 32986
subst 32930 32932 32537 32982 32987
= 32525 119
= 32524 0
+ 0 1021
+ 57 32991
* 32992 32589
+ 8 11939
+ 57 32994
* 32995 32924
= 32996 0
+ 32527 32702
+ 70 32998
+ 32589 32999
+ 32549 32704
+ 16839 33001
+ 32924 33002
= 33003 0
+ 32531 16799
+ 32528 33005
+ 32527 33006
+ 70 33007
+ 8 33008
+ 32553 16812
+ 32550 33010
+ 32549 33011
+ 16839 33012
+ 20 33013
= 33014 0
+ 8 33007
+ 70 33016
+ 20 33012
+ 16839 33018
= 33019 32565
= 33018 0
+ 8 33006
+ 32527 33022
+ 20 33011
+ 32549 33024
= 33025 32572
= 33024 0
+ 8 33005
+ 32528 33028
+ 20 33010
+ 32550 33030
= 33031 32579
+ 20 32586
+ 32553 28
= 33033 33034
spec 20843 32531 20844
spec 33035 16799 33036
refl 33029
law 33038
subst 33032 33028 32919 33037 33039
+ 20 32579
+ 32550 28
= 33041 33042
spec 20843 32528 20844
spec 33043 33005 33044
subst 33027 33029 32920 33040 33045
refl 33023
law 33047
subst 33026 33022 32920 33046 33048
+ 20 32572
+ 32549 28
= 33050 33051
spec 20843 32527 20844
spec 33052 33006 33053
subst 33021 33023 32921 33049 33054
refl 33017
law 33056
subst 33020 33016 32921 33055 33057
+ 20 32565
+ 16839 28
= 33059 33060
spec 20843 70 20844
spec 33061 33007 33062
subst 33015 33017 32922 33058 33063
+ 16799 32999
+ 8 33065
+ 16812 33002
+ 20 33067
= 33068 28
= 33067 0
+ 16799 32998
+ 70 33071
+ 16812 33001
+ 16839 33073
= 33074 32565
= 33073 0
+ 16799 32702
+ 32527 33077
+ 16812 32704
+ 32549 33079
= 33080 32572
= 33079 0
+ 16799 32531
+ 32528 33083
+ 16812 32553
+ 32550 33085
= 33086 32579
spec 32598 32531 32599
refl 33084
law 33089
subst 33087 33083 33005 33088 33090
+ 16812 32579
+ 32550 16817
= 33092 33093
+ 16896 11
+ 8 16897
= 33095 33096
all 33097
spec 37 16799 4470
spec 33098 32528 33099
spec 33094 32531 33100
subst 33082 33084 33006 33091 33101
refl 33078
law 33103
subst 33081 33077 33006 33102 33104
+ 16812 32572
+ 32549 16817
= 33106 33107
spec 33098 32527 33099
spec 33108 32702 33109
subst 33076 33078 33007 33105 33110
refl 33072
law 33112
subst 33075 33071 33007 33111 33113
+ 16812 32565
+ 16839 16817
= 33115 33116
spec 33098 70 33099
spec 33117 32998 33118
subst 33070 33072 33008 33114 33119
refl 33066
law 33121
subst 33069 33065 33008 33120 33122
+ 32924 0
+ 20 16817
= 33124 33125
spec 12499 16799 12500
spec 33126 32999 33127
subst 33004 33066 33009 33123 33128
subst 33004 33009 32922 33064 33129
* 57 32589
* 32991 32589
+ 33131 33132
* 57 32924
* 32994 32924
+ 33134 33135
= 33136 0
+ 32589 33132
+ 32924 33135
= 33139 33124
= 33135 0
+ 32527 32531
+ 32877 33142
+ 32549 32553
+ 32879 33144
= 33145 0
+ 32528 33142
+ 70 33147
+ 32550 33144
+ 16839 33149
= 33150 32565
+ 32550 32572
+ 32549 32579
= 33152 33153
+ 32634 0
+ 8 33155
= 32637 33156
all 33157
spec 37 32528 4470
spec 33158 32527 33159
spec 33154 32531 33160
refl 33148
law 33162
subst 33151 33147 32998 33161 33163
spec 32882 33142 32883
subst 33146 33148 32999 33164 33165
* 1021 32589
+ 32887 33167
* 8 32924
* 11939 32924
+ 33169 33170
= 33171 0
+ 32877 33167
+ 32879 33170
= 33174 32880
= 33170 0
* 1021 8
* 1021 16799
+ 33177 33178
* 11939 20
* 11939 16812
+ 33180 33181
= 33182 0
+ 32527 33178
+ 32549 33181
= 33185 32572
= 33181 0
* 118 16799
* 0 33188
* 133 16812
* 8 33190
= 33191 65
= 33190 0
* 412 118
* 1209 133
= 33195 15054
refl 33194
law 33197
subst 33196 412 16799 32896 33198
= 0 33195
* 1209 0
* 133 317
= 33201 33202
spec 27314 20 27315
spec 33203 118 33204
subst 33200 33194 33188 33205 33198
subst 33193 33194 32752 33199 33206
subst 33193 32752 32530 32763 33207
refl 33189
law 33209
subst 33192 33188 32530 33208 33210
spec 27299 16799 27300
subst 33187 33189 32531 33211 33212
refl 33184
law 33214
subst 33186 33178 32531 33213 33215
+ 0 33181
= 33182 33217
= 33180 0
* 0 154
* 8 152
= 33221 65
refl 33220
law 33223
subst 33222 154 16791 17050 33224
spec 27299 8 27300
subst 33219 33220 32527 33225 33226
refl 33179
law 33228
subst 33218 33177 32527 33227 33229
subst 33183 33184 33142 33216 33230
* 11939 28
+ 33180 27297
= 33232 33233
* 11952 11
* 11952 8
* 11952 0
+ 33236 33237
= 33235 33238
all 33239
spec 80 1021 4470
spec 33240 8 33241
spec 33234 16799 33242
subst 33176 33179 33142 33231 33243
refl 33173
law 33245
subst 33175 33167 33142 33244 33246
+ 0 33170
= 33171 33248
refl 33168
law 33250
subst 33249 32887 32877 32892 33251
subst 33172 33173 33143 33247 33252
* 32994 0
+ 65 27297
= 33254 33255
spec 85 1021 32015
spec 33256 32589 33257
subst 33141 33168 33143 33253 33258
subst 33141 33143 32999 33166 33259
refl 33138
law 33261
subst 33140 33132 32999 33260 33262
+ 0 33135
= 33136 33264
= 33134 0
+ 224 20743
* 57 16812
+ 12721 33268
= 33269 0
+ 8 20743
+ 20 33268
= 33272 28
spec 62 16799 4470
refl 33271
law 33275
subst 33273 20743 16799 33274 33276
+ 0 33268
= 33269 33278
refl 33267
law 33280
subst 33279 224 8 12735 33281
subst 33270 33271 32589 33277 33282
spec 12909 16799 12910
subst 33266 33267 32589 33283 33284
refl 33133
law 33286
subst 33265 33131 32589 33285 33287
subst 33137 33138 33000 33263 33288
* 32995 0
+ 61 33254
= 33290 33291
spec 12621 32991 12622
spec 33292 32589 33293
subst 32997 33133 33000 33289 33294
subst 32997 33000 32922 33130 33295
* 32992 508
* 32995 2237
= 33298 33290
refl 33297
law 33300
subst 33299 508 32589 32900 33301
* 0 2237
= 32524 33303
= 729 0
+ 32991 57
+ 32994 57
= 33307 0
+ 57 1021
+ 0 33309
spec 22708 1021 22710
+ 1021 57
+ 0 33312
+ 11939 57
+ 8 33314
= 33315 11
+ 0 11939
= 11940 33317
spec 18 1021 4470
spec 33318 57 33319
refl 33313
law 33321
subst 33316 33312 33309 33320 33322
+ 32994 0
+ 8 11940
= 33324 33325
spec 25 1021 22806
spec 33326 57 33327
subst 33308 33313 33310 33323 33328
subst 33308 33310 32992 33311 33329
s 32991
= 0 33307
+ 32991 1
s 33333
+ 32994 1
s 33335
= 33336 199
add0 32991
law 33338
refl 33334
law 33340
subst 33337 33333 32991 33339 33341
addS 32991 1
law 33343
subst 33308 33334 33331 33342 33344
refl 33306
law 33346
subst 33332 33306 33331 33345 33347
= 729 199
= 631 0
* 17185 0
* 17187 8
= 33352 0
+ 61 317
+ 224 2246
= 33355 0
+ 0 317
+ 8 2246
= 33358 11
refl 33357
law 33360
subst 33359 317 1021 27303 33361
+ 0 2246
= 33355 33363
refl 33354
law 33365
subst 33364 61 0 22733 33366
subst 33356 33357 32991 33362 33367
spec 17207 0 17208
subst 33353 33354 32991 33368 33369
= 631 70
refl 367
law 33372
subst 33371 362 17185 17236 33373
subst 33350 33351 32991 33370 33374
refl 507
law 33376
subst 33349 367 32991 33375 33377
subst 33305 33331 33306 33348 33378
subst 33305 33306 32992 33330 33379
refl 509
law 33381
subst 33304 507 32992 33380 33382
subst 32990 33297 32993 33302 33383
subst 32990 32993 32922 33296 33384
refl 510
law 33386
subst 32989 509 32922 33385 33387
subst 32526 32923 32537 32988 33388
subst 32526 32537 514 32918 33389
gen 33390
gen 33391
gen 33392
gen 33393
mp 519 32523 33394
intro 33395
imp 486 31337
all 33397
imp 33398 95
all 33399
imp 33400 95
imp 210 33401
all 33402
spec 33402 0 4470
mp 98 33404 25496
intro 33405
imp 366 31337
all 33407
imp 33408 95
all 33409
imp 33410 95
imp 442 33411
imp 33402 33412
all 33413
= 10 1
imp 33415 95
all 33416
imp 33417 95
imp 33418 497
all 33419
imp 33420 95
all 33421
imp 33422 95
imp 103 33423
ind 33402
s 14220
* 33426 0
* 244 1
s 33428
= 33427 33429
imp 33430 95
all 33431
imp 33432 95
imp 33418 33433
all 33434
spec 33421 1 4470
spec 187 0 4470
imp 103 192
imp 242 33438
= 728 20
imp 33440 95
all 33441
imp 33442 95
imp 114 14372
imp 33443 33444
all 33445
spec 131 199 4470
spec 33446 1 33447
spec 33439 0 33448
mp 33418 33449 4470
mp 103 33450 14438
mp 186 33437 33451
intro 33452
dne 33453
intro 33454
gen 33455
mp 33435 33436 33456
intro 33457
intro 33458
mp 33424 33425 33459
spec 30567 8 30568
mp 108 33461 30570
mp 442 33462 4470
mp 210 4470 33463
* 30047 20
s 33465
= 31347 33466
imp 33467 95
all 33468
imp 33469 95
imp 14611 33470
all 33471
imp 33472 95
all 33473
imp 33474 95
* 447 8
= 33476 31530
imp 33477 95
all 33478
imp 33479 95
imp 33480 95
all 33481
* 577 8
= 33483 31541
imp 33484 95
all 33485
imp 33486 95
imp 33487 95
all 33488
imp 33489 95
imp 2269 33490
imp 11990 33491
imp 30045 33492
imp 2169 33493
imp 14211 30095
imp 308 33495
all 33496
* 748 8
s 31566
= 33498 33499
imp 33500 95
all 33501
imp 33502 95
imp 33503 95
all 33504
imp 33505 95
imp 442 33506
imp 30176 33507
imp 33497 33508
imp 30091 33509
all 33510
= 295 582
imp 33512 95
all 33513
imp 33514 95
= 65 753
imp 33516 95
all 33517
imp 33518 95
imp 427 33519
imp 308 33520
all 33521
* 781 8
* 29335 0
s 33524
= 33523 33525
imp 33526 95
all 33527
imp 33528 95
imp 33529 95
all 33530
imp 33531 95
imp 442 33532
imp 438 33533
imp 33522 33534
imp 33515 33535
all 33536
all 33537
spec 463 118 4470
spec 33538 20 33539
spec 33511 20 33540
spec 33494 8 33541
mp 423 33542 4470
mp 434 33543 4470
mp 16847 33544 16875
mp 803 33545 4470
* 31670 20
s 33547
= 31698 33548
imp 33549 95
all 33550
imp 33551 95
imp 14626 33552
all 33553
imp 33554 95
all 33555
imp 33556 95
= 10 852
imp 33558 95
all 33559
imp 33560 95
* 30320 0
* 30351 20
s 33563
= 33562 33564
imp 33565 95
all 33566
imp 33567 95
imp 33561 33568
all 33569
imp 33570 95
all 33571
imp 33572 95
* 133 33548
+ 33574 20
* 31670 33575
s 33576
= 31698 33577
imp 33578 95
all 33579
imp 33580 95
imp 14626 33581
all 33582
* 20 31530
+ 33584 0
spec 33571 33585 4470
* 781 0
= 33587 8
imp 33588 95
all 33589
imp 33590 95
s 31775
* 31396 33592
* 118 33592
+ 33594 8
* 30047 33595
s 33596
= 0 33577
* 31670 0
s 33599
* 133 33600
+ 33601 0
* 31670 33602
s 33603
* 31672 33600
= 33604 33605
* 30351 0
s 33607
* 8 33608
+ 33609 0
* 30351 33610
s 33611
* 30351 8
s 33613
* 33614 33608
= 33612 33615
all 33616
spec 474 30047 4470
spec 33617 118 33618
spec 33606 8 33619
refl 33597
law 33621
subst 33598 33597 33593 33620 33622
imp 13678 95
* 31672 33548
= 31698 33625
imp 33626 95
all 33627
imp 33628 95
* 30351 258
s 33630
= 33587 33631
imp 33632 95
all 33633
imp 33634 95
* 33631 8
= 33587 33636
imp 33637 95
all 33638
imp 33639 95
imp 33635 33640
= 31622 20
imp 33642 95
all 33643
imp 33644 95
= 31622 75
imp 33646 95
all 33647
imp 33648 95
imp 33645 33649
all 33650
* 199 575
s 33652
spec 328 33653 4470
spec 33651 31396 33654
spec 33641 33592 33655
= 33562 33631
imp 33657 95
all 33658
imp 33659 95
imp 13733 33660
spec 33661 0 4470
spec 215 133 31290
spec 331 0 4470
spec 330 133 33664
mp 14626 33665 4470
mp 29478 33663 33666
mp 33624 33667 4470
mp 2245 33662 33668
mp 31702 33656 33669
mp 33629 4470 33670
intro 33671
* 30351 118
s 33673
* 33631 33674
= 33562 33675
imp 33676 95
all 33677
imp 33678 95
subst 14500 0 133 4470 14502
* 852 753
s 33681
* 33682 0
= 33683 8
imp 33684 95
all 33685
imp 33686 95
* 33592 31396
= 0 33625
* 31672 0
* 0 31672
= 33690 33691
spec 72 31396 4470
spec 33692 33592 33693
refl 33593
law 33695
subst 33689 33593 33688 33694 33696
* 29305 0
= 33698 33548
imp 33699 95
all 33700
imp 33701 95
= 33683 33674
imp 33703 95
all 33704
imp 33705 95
* 33674 8
= 33683 33707
imp 33708 95
all 33709
imp 33710 95
imp 33706 33711
* 1458 786
s 33713
* 33714 0
= 33715 20
imp 33716 95
all 33717
imp 33718 95
= 33715 75
imp 33720 95
all 33721
imp 33722 95
imp 33719 33723
all 33724
spec 328 29276 4470
spec 33725 33592 33726
spec 33712 31396 33727
* 29276 20
= 33729 33592
spec 33700 20 4470
mp 33730 33731 4470
intro 33732
mp 33702 33728 33733
subst 33687 33688 33593 33697 33734
subst 33679 133 0 33680 33735
mp 33629 4470 33736
intro 33737
mp 33624 33672 33738
intro 33739
dne 33740
subst 33591 33593 33597 33623 33741
intro 33742
gen 33743
mp 33583 33586 33744
intro 33745
mp 33573 4470 33746
intro 33747
gen 33748
mp 33479 4470 33749
intro 33750
dne 33751
mp 33557 4470 33752
intro 33753
gen 33754
mp 33482 33546 33755
intro 33756
dne 33757
mp 33475 4470 33758
intro 33759
gen 33760
mp 33400 33464 33761
intro 33762
dne 33763
intro 33764
intro 33765
gen 33766
mp 33414 33460 33767
mp 33403 33406 33768
intro 33769
intro 33770
gen 33771
gen 33772
mp 506 33396 33773
intro 33774
* 20 17004
+ 33776 8
* 118 33777
s 33778
= 33779 0
* 20 20
* 8 33781
* 0 33782
+ 33783 20692
+ 57 33784
* 16859 17004
= 0 33786
= 33786 0
+ 57 16839
+ 57 12758
* 33789 33790
+ 57 16799
* 33792 17038
= 33793 0
+ 33783 16839
+ 33790 33795
* 8 32530
+ 33797 16799
+ 17038 33798
= 33799 0
+ 12758 33795
+ 57 33801
+ 16791 33798
+ 57 33803
= 33804 295
+ 33797 0
+ 16791 33806
+ 33797 20694
= 33807 33808
+ 16809 11
+ 8 17042
= 33810 33811
all 33812
spec 37 12758 4470
spec 33813 33783 33814
spec 33809 16839 33815
refl 33802
law 33817
subst 33805 33801 33784 33816 33818
+ 17038 0
+ 57 20694
= 33820 33821
spec 12671 12758 12672
spec 33822 33795 33823
subst 33800 33802 33785 33819 33824
* 57 33790
* 16839 33790
+ 33826 33827
* 57 17038
* 16799 17038
+ 33829 33830
= 33831 0
+ 33790 33827
+ 17038 33830
= 33834 33820
= 33830 0
+ 16839 33783
spec 20711 33783 20712
* 16839 12758
+ 32821 33839
* 16799 57
* 16799 16791
+ 33841 33842
= 33843 0
+ 16839 33839
+ 16799 33842
= 33846 16800
= 33842 0
* 0 33781
* 8 33849
* 8 32529
* 20 33851
= 33852 0
* 70 33781
spec 25891 33781 25893
* 65 33781
* 75 32529
* 0 32529
= 33857 33858
refl 33856
law 33860
subst 33859 65 70 25908 33861
= 0 33857
spec 90 33781 25933
subst 33863 33856 33850 33864 33861
subst 33853 33856 33854 33862 33865
subst 33853 33854 33783 33855 33866
* 20 12758
* 8 33868
* 118 16791
* 20 33870
= 33871 76
= 33870 0
* 12758 20
* 16791 0
* 8 317
= 33875 33876
spec 91 20 25892
spec 33877 20 33878
* 76 20
* 154 118
= 33881 1021
refl 33880
law 33883
subst 33882 76 12758 16951 33884
= 0 33881
spec 32760 0 32761
spec 25930 20 33887
subst 33886 33880 33868 33888 33884
subst 33873 33880 33874 33885 33889
subst 33873 33874 33849 33879 33890
refl 33869
law 33892
subst 33872 33868 33849 33891 33893
* 20 317
= 32844 33895
spec 25931 20 25932
spec 33896 12758 33897
subst 33848 33869 33850 33894 33898
subst 33848 33850 33783 33867 33899
refl 33845
law 33901
subst 33847 33839 33783 33900 33902
+ 0 33842
= 33843 33904
spec 59 16839 4470
refl 33840
law 33907
subst 33905 32821 16839 33906 33908
subst 33844 33845 33837 33903 33909
* 16799 295
+ 33841 32844
= 33911 33912
* 16812 11
* 16812 8
+ 33915 32757
= 33914 33916
all 33917
spec 80 16839 4470
spec 33918 57 33919
spec 33913 12758 33920
subst 33836 33840 33837 33910 33921
subst 33836 33837 33795 33838 33922
refl 33833
law 33924
subst 33835 33827 33795 33923 33925
+ 0 33830
= 33831 33927
= 33829 0
* 57 12758
+ 19562 33930
* 57 16791
+ 19562 33932
= 33933 0
+ 57 33930
+ 57 33932
= 33936 295
spec 62 12758 4470
refl 33935
law 33939
subst 33937 33930 12758 33938 33940
+ 0 33932
= 33933 33942
refl 33931
law 33944
subst 33943 19562 57 22739 33945
subst 33934 33935 33790 33941 33946
spec 22744 12758 22745
subst 33929 33931 33790 33947 33948
refl 33828
law 33950
subst 33928 33826 33790 33949 33951
subst 33832 33833 33796 33926 33952
* 33792 0
+ 61 32844
= 33954 33955
spec 12621 16839 12622
spec 33956 33790 33957
subst 33794 33828 33796 33953 33958
subst 33794 33796 33785 33825 33959
* 33789 465
* 33792 17004
= 33962 33954
= 17004 0
+ 12758 57
+ 0 16791
= 20694 33966
spec 18 12758 4470
spec 33967 57 33968
= 0 17041
= 17041 0
+ 12758 1
s 33972
= 17060 199
add0 12758
law 33975
refl 33973
law 33977
subst 33974 33972 12758 33976 33978
addS 12758 1
law 33980
subst 33971 33973 16840 33979 33981
refl 33965
law 33983
subst 33970 33965 16840 33982 33984
= 17004 199
refl 465
law 33987
subst 33986 76 12758 16951 33988
subst 33964 16840 33965 33985 33989
subst 33964 33965 33790 33969 33990
refl 33961
law 33992
subst 33963 465 33790 33991 33993
* 0 17004
= 33786 33995
= 16859 0
+ 16839 57
spec 20711 57 20712
s 16839
+ 16799 57
= 0 34001
= 34001 0
+ 16839 1
s 34004
+ 16799 1
s 34006
= 34007 199
add0 16839
law 34009
refl 34005
law 34011
subst 34008 34004 16839 34010 34012
addS 16839 1
law 34014
subst 34003 34005 34000 34013 34015
refl 33998
law 34017
subst 34002 33998 34000 34016 34018
= 16859 199
refl 470
law 34021
subst 34020 75 16839 16920 34022
subst 33997 34000 33998 34019 34023
subst 33997 33998 33789 33999 34024
refl 471
law 34026
subst 33996 470 33789 34025 34027
subst 33788 33961 33791 33994 34028
subst 33788 33791 33785 33960 34029
subst 33787 471 33785 34030 34027
+ 33784 57
+ 16791 16799
+ 33797 34033
+ 34034 57
= 34035 0
+ 57 20692
+ 33783 34037
+ 33797 295
+ 57 33806
= 34039 34040
* 20 32552
+ 34042 11
+ 34042 0
+ 8 34044
= 34043 34045
all 34046
spec 37 33783 4470
spec 34047 57 34048
spec 34041 20692 34049
+ 20692 57
+ 33783 34051
+ 34033 57
+ 33797 34053
= 34054 33806
= 34053 0
+ 12758 33789
+ 16791 295
= 34058 33821
spec 33813 57 33814
spec 34059 16839 34060
+ 12758 33998
+ 16791 34001
= 34063 20694
refl 34062
law 34065
subst 34064 33998 33789 33999 34066
+ 34033 0
= 34068 20696
+ 16809 8
+ 34070 0
= 34071 33810
all 34072
spec 26 12758 4470
spec 34073 16839 34074
spec 34069 57 34075
subst 34056 34062 34057 34067 34076
subst 34056 34057 34037 34061 34077
refl 34052
law 34079
subst 34055 34051 34037 34078 34080
+ 34034 0
+ 33797 34068
= 34082 34083
+ 34042 8
+ 34085 0
= 34086 34043
all 34087
spec 26 33783 4470
spec 34088 20692 34089
spec 34084 57 34090
subst 34036 34052 34038 34081 34091
subst 34036 34038 33785 34050 34092
s 33784
= 0 34035
+ 33784 1
s 34096
+ 34034 1
s 34098
= 34099 199
add0 33784
law 34101
refl 34097
law 34103
subst 34100 34096 33784 34102 34104
addS 33784 1
law 34106
subst 34036 34097 34094 34105 34107
refl 34032
law 34109
subst 34095 34032 34094 34108 34110
= 33779 199
= 33778 0
* 0 16839
+ 34114 8
+ 0 34115
* 20 34116
* 8 16799
+ 34118 20
+ 8 34119
* 118 34120
= 34121 0
* 20 34115
+ 76 34123
* 118 34119
+ 154 34125
= 34126 0
+ 12758 34123
+ 16791 34125
= 34129 20694
= 34125 0
* 20 34114
+ 34132 75
* 118 34118
+ 34134 412
= 34135 0
+ 33783 75
+ 33797 412
= 34138 33806
refl 34137
law 34140
subst 34139 75 16839 16920 34141
= 34135 20803
= 34134 0
* 20 16839
* 0 34145
* 8 33188
= 34147 65
= 33188 0
* 16839 20
spec 33896 20 33897
* 75 20
= 33194 1021
refl 34152
law 34154
subst 34153 75 16839 16920 34155
= 0 33194
* 412 0
* 118 76
= 34158 34159
spec 32760 8 32761
spec 34160 20 34161
subst 34157 34152 34145 34162 34155
subst 34149 34152 34150 34156 34163
subst 34149 34150 33782 34151 34164
refl 34146
law 34166
subst 34148 34145 33782 34165 34167
* 12758 16839
spec 33877 16839 33878
* 76 16839
* 154 16799
= 34172 32528
refl 34171
law 34174
subst 34173 76 12758 16951 34175
= 0 34172
spec 25930 16839 33887
subst 34177 34171 34132 34178 34175
subst 34144 34171 34169 34176 34179
subst 34144 34169 34146 34170 34180
subst 34144 34146 33783 34168 34181
refl 34133
law 34183
subst 34143 34132 33783 34182 34184
subst 34136 34137 33795 34142 34185
+ 34118 0
* 118 34187
+ 34134 317
= 34188 34189
spec 20815 34114 20816
spec 34190 8 34191
subst 34131 34133 33795 34186 34192
refl 34128
law 34194
subst 34130 34123 33795 34193 34195
+ 0 34125
= 34126 34197
refl 34124
law 34199
subst 34198 76 12758 16951 34200
subst 34127 34128 33801 34196 34201
spec 20831 34115 20832
subst 34122 34124 33801 34202 34203
subst 34122 33801 33784 33816 34204
= 33778 317
= 33777 0
+ 34115 0
+ 34119 8
= 34209 0
+ 34114 16
+ 34118 11
+ 8 34187
= 34212 34213
* 20 16812
+ 34215 11
+ 34215 0
+ 8 34217
= 34216 34218
all 34219
spec 37 34114 4470
spec 34220 0 34221
spec 34214 8 34222
+ 34114 11
+ 34118 21
= 34225 34187
refl 34224
law 34227
subst 34226 11 16 20852 34228
+ 34119 0
+ 34118 28
= 34230 34231
+ 34215 8
+ 34233 0
= 34234 34216
all 34235
spec 26 34114 4470
spec 34236 8 34237
spec 34232 0 34238
subst 34210 34224 34211 34229 34239
subst 34210 34211 34116 34223 34240
= 33777 16
= 33776 0
* 8 33790
* 20 17038
= 34245 0
+ 8 34114
spec 20850 34114 20851
* 8 12758
+ 31939 34249
* 20 16791
+ 31942 34251
= 34252 0
+ 8 34249
+ 20 34251
= 34255 28
= 34251 0
* 70 20
spec 25891 20 25893
* 65 20
* 75 118
= 34261 1021
refl 34260
law 34263
subst 34262 65 70 25908 34264
= 0 34261
spec 90 20 25933
subst 34266 34260 34249 34267 34264
subst 34257 34260 34258 34265 34268
subst 34257 34258 34114 34259 34269
refl 34254
law 34271
subst 34256 34249 34114 34270 34272
+ 0 34251
= 34252 34274
refl 34250
law 34276
subst 34275 31939 8 27137 34277
subst 34253 34254 34247 34273 34278
spec 31968 12758 31969
subst 34246 34250 34247 34279 34280
subst 34246 34247 34115 34248 34281
= 33776 76
refl 466
law 34284
subst 34283 465 33790 33991 34285
subst 34243 34244 34115 34282 34286
refl 467
law 34288
subst 34242 466 34115 34287 34289
subst 34207 34208 34116 34241 34290
refl 468
law 34292
subst 34206 467 34116 34291 34293
subst 34113 34117 33784 34205 34294
refl 469
law 34296
subst 34112 468 33784 34295 34297
subst 33780 34094 34032 34111 34298
subst 33780 34032 33785 34093 34299
subst 33780 33785 471 34031 34300
gen 34301
gen 34302
gen 34303
mp 475 33775 34304
intro 34305
* 28652 8
* 29276 0
s 34308
= 34307 34309
imp 34310 95
all 34311
imp 34312 95
imp 34313 95
all 34314
imp 34315 95
= 64 258
imp 34317 95
all 34318
spec 30044 199 4470
spec 299 0 4470
mp 299 34320 34321
= 119 133
imp 34323 95
all 34324
imp 34325 95
imp 698 192
imp 13908 34327
spec 33446 20 33447
spec 34328 118 34329
+ 199 8
= 34331 20
spec 484 8 4470
+ 9 20
= 34334 0
+ 57 16
+ 174 8
= 0 34337
= 34337 0
+ 10806 8
= 34340 0
+ 57 21
= 34342 295
refl 12669
law 34344
subst 34343 11 16 20852 34345
+ 10806 0
+ 57 28
= 34347 34348
spec 12671 8 12672
spec 34349 0 34350
subst 34341 12669 34336 34346 34351
= 34337 16
= 174 0
spec 20850 57 20851
= 0 26732
= 26732 0
= 26737 199
add0 8
law 34359
refl 23293
law 34361
subst 34358 23292 8 34360 34362
addS 8 1
law 34364
subst 34357 23293 9 34363 34365
refl 22686
law 34367
subst 34356 22686 9 34366 34368
subst 34354 22686 12617 34355 34369
refl 10
law 34371
subst 34353 9 12617 34370 34372
subst 34339 12668 34336 34352 34373
subst 34338 10 34336 34374 34372
+ 295 8
spec 12670 8 22715
= 34334 45
refl 34331
law 34379
subst 34378 199 295 23304 34380
subst 34335 34376 34336 34377 34381
subst 34335 34336 10 34375 34382
subst 34335 10 20 4470 34383
mp 34332 34333 34384
intro 34385
mp 486 34330 34386
mp 34326 34387 4470
mp 2269 34322 34388
* 30198 8
s 33698
= 34390 34391
imp 34392 95
all 34393
imp 34394 95
imp 34395 95
all 34396
imp 34397 95
* 28652 0
* 28651 28651
* 28651 34400
s 34401
= 34399 34402
imp 34403 95
all 34404
= 295 28651
imp 34406 95
all 34407
imp 34408 95
spec 410 443 4470
= 295 631
imp 34411 95
all 34412
imp 34413 95
imp 308 34414
imp 14151 34415
spec 315 174 4470
spec 34416 258 34417
mp 14147 34418 31509
mp 30091 34419 4470
mp 34409 34410 34420
* 626 753
s 34422
* 34423 8
s 33683
= 34424 34425
imp 34426 95
all 34427
imp 34428 95
imp 34429 95
all 34430
imp 34431 95
* 624 30197
* 16966 34433
+ 34434 8
* 30198 34435
= 34436 34391
imp 34437 95
all 34438
imp 34439 95
* 362 28651
* 4688 34441
+ 34442 0
spec 34430 34443 4470
* 28652 34443
* 29276 34442
s 34446
= 34445 34447
spec 34438 34442 4470
= 34436 0
* 28652 34442
+ 34451 34399
* 30198 34434
+ 34453 34390
= 34454 0
+ 34451 34402
* 30197 30197
* 30197 34457
s 34458
+ 34453 34459
= 34460 0
* 576 34442
s 34462
+ 34451 34463
* 29214 34434
s 34465
+ 34453 34466
= 34467 0
+ 28652 576
* 34469 34442
s 34470
+ 30198 29214
* 34472 34434
s 34473
* 0 34434
s 34475
= 34474 34476
= 0 29305
= 29305 0
+ 362 174
* 34480 575
s 34481
+ 624 362
* 34483 582
s 34484
= 34485 0
+ 28651 576
s 34487
= 0 34472
+ 30198 0
+ 30197 0
s 34491
= 34490 34492
spec 14 28651 4470
spec 34493 576 34494
refl 34469
law 34496
subst 34489 34469 34488 34495 34497
= 34485 199
* 34483 0
+ 634 367
= 34500 34501
+ 626 8
* 34503 0
+ 30787 65
= 34504 34505
all 34506
spec 86 362 4470
spec 34507 174 34508
spec 34502 575 34509
refl 34482
law 34511
subst 34499 34481 34487 34510 34512
subst 34486 34488 34469 34498 34513
s 15896
= 29305 34515
+ 362 20
s 34517
= 0 34483
addS 362 20
law 34520
refl 34480
law 34522
subst 34519 34480 34518 34521 34523
= 626 199
+ 624 118
= 0 34526
refl 34517
law 34528
subst 34527 34517 133 4470 34529
refl 624
law 34531
subst 34525 133 34517 34530 34532
subst 32105 34518 34480 34524 34533
refl 29276
law 34535
subst 34516 624 34480 34534 34536
subst 34479 34482 34469 34514 34537
subst 34478 29276 34469 34538 34536
refl 34471
law 34540
subst 34477 34469 29276 34539 34541
+ 34451 34462
s 34543
+ 34453 34465
s 34545
= 34546 199
= 0 34473
* 34472 0
* 30198 0
* 29214 0
+ 34550 34551
= 34549 34552
+ 34423 8
* 34554 0
* 34423 0
+ 34556 65
= 34555 34557
all 34558
spec 86 28652 4470
spec 34559 576 34560
spec 34553 34442 34561
refl 34470
law 34563
subst 34548 34470 34543 34562 34564
refl 34544
law 34566
subst 34547 34543 34470 34565 34567
addS 34451 34462
law 34569
subst 34468 34544 34471 34568 34570
subst 34468 34471 34447 34542 34571
+ 34453 199
= 34460 34573
= 0 34465
= 34465 0
* 174 4688
* 575 34441
* 34577 34578
* 582 34433
* 0 34580
= 34581 34458
* 362 16966
= 0 34583
= 34583 0
* 362 14232
* 362 20
* 624 34587
= 34588 634
refl 34586
law 34590
subst 34589 14232 575 4470 34591
+ 34118 16791
+ 16839 34593
+ 8 34594
= 0 34588
= 34588 0
+ 8 16839
* 17185 34598
* 17187 32532
= 34600 0
+ 34598 34593
+ 32532 0
+ 20 16800
= 34603 34604
spec 12499 16839 12500
spec 34605 34593 34606
* 57 34598
* 118 34598
+ 34608 34609
* 57 32532
* 133 32532
+ 34611 34612
= 34613 0
+ 34598 34609
+ 32532 34612
= 34616 34603
= 34612 0
+ 16791 34118
spec 17044 34118 17045
* 118 16839
+ 154 34621
* 133 16799
+ 152 34623
= 34624 0
+ 16791 34621
+ 16809 34623
= 34627 17042
= 34623 0
* 8 412
* 20 1209
= 34631 76
refl 34630
law 34633
subst 34632 412 16799 32896 34634
* 16791 20
* 16809 0
* 20 13714
= 34637 34638
spec 25931 118 25932
spec 34639 20 34640
* 154 20
* 152 118
= 34643 1021
refl 34642
law 34645
subst 34644 154 16791 17050 34646
= 0 34643
* 152 0
* 133 76
= 34649 34650
spec 27314 8 27315
spec 34651 20 34652
subst 34648 34642 34621 34653 34646
subst 34629 34642 34636 34647 34654
subst 34629 34636 34630 34641 34655
subst 34629 34630 34118 34635 34656
refl 34626
law 34658
subst 34628 34621 34118 34657 34659
+ 0 34623
= 34624 34661
refl 34622
law 34663
subst 34662 154 16791 17050 34664
subst 34625 34626 34619 34660 34665
* 133 28
+ 152 13714
= 34667 34668
* 258 11
+ 13947 13749
= 34670 34671
all 34672
spec 80 118 4470
spec 34673 8 34674
spec 34669 16839 34675
subst 34618 34622 34619 34666 34676
subst 34618 34619 34593 34620 34677
refl 34615
law 34679
subst 34617 34609 34593 34678 34680
+ 0 34612
= 34613 34682
= 34611 0
+ 224 20741
+ 12721 20743
= 34686 0
+ 8 20741
+ 20 20743
= 34689 28
refl 34688
law 34691
subst 34690 20741 16839 20749 34692
= 34686 20753
refl 34685
law 34695
subst 34694 224 8 12735 34696
subst 34687 34688 34598 34693 34697
spec 12909 16839 12910
subst 34684 34685 34598 34698 34699
refl 34610
law 34701
subst 34683 34608 34598 34700 34702
subst 34614 34615 34602 34681 34703
spec 17207 34598 17208
subst 34601 34610 34602 34704 34705
subst 34601 34602 34595 34607 34706
* 17185 14232
* 17187 34587
= 34709 17205
= 34587 0
* 10806 8
* 17185 20
= 34713 0
+ 224 75
+ 12721 412
= 34716 0
+ 8 75
+ 20 412
= 34719 28
refl 34718
law 34721
subst 34720 75 16839 16920 34722
= 34716 20803
refl 34715
law 34725
subst 34724 224 8 12735 34726
subst 34717 34718 34598 34723 34727
= 33351 33354
spec 12621 20 12622
spec 34729 8 34730
subst 34714 34715 34598 34728 34731
= 34587 12758
refl 14232
law 34734
subst 34733 174 10806 26750 34735
subst 34711 34712 34598 34732 34736
refl 34708
law 34738
subst 34710 14232 34598 34737 34739
* 0 34587
= 34588 34741
subst 34742 362 17185 17236 34591
subst 34597 34708 34599 34740 34743
subst 34597 34599 34595 34707 34744
subst 34596 34586 34595 34745 34591
* 10806 17182
+ 20 16809
* 17185 34748
= 34749 0
+ 16839 34118
+ 17182 34751
+ 16799 34215
+ 34748 34753
= 34754 0
+ 16791 34751
+ 8 34756
+ 16809 34753
+ 20 34758
= 34759 28
= 34758 0
+ 16839 34619
+ 16809 34215
+ 16799 34763
= 34764 16800
refl 34762
law 34766
subst 34765 34619 34593 34620 34767
+ 16809 16800
+ 16799 17042
= 34769 34770
+ 860 11
+ 860 0
+ 8 34773
= 34772 34774
all 34775
spec 37 16791 4470
spec 34776 16839 34777
spec 34771 34118 34778
subst 34761 34762 34594 34768 34779
refl 34757
law 34781
subst 34760 34756 34594 34780 34782
+ 34748 0
+ 20 17042
= 34784 34785
spec 12499 16791 12500
spec 34786 34751 34787
subst 34755 34757 34595 34783 34788
* 57 17182
* 20 17182
+ 34790 34791
* 57 34748
* 118 34748
+ 34793 34794
= 34795 0
+ 17182 34791
+ 34748 34794
= 34798 34784
= 34794 0
+ 75 34251
* 118 16809
+ 412 34802
= 34803 0
+ 16839 34251
+ 16799 34802
= 34806 16800
= 34802 0
* 16839 118
spec 33896 118 33897
* 412 133
= 34811 15054
refl 34261
law 34813
subst 34812 75 16839 16920 34814
= 0 34811
spec 34160 118 34161
subst 34816 34261 34251 34817 34814
subst 34808 34261 34809 34815 34818
subst 34808 34809 34118 34810 34819
refl 34805
law 34821
subst 34807 34251 34118 34820 34822
+ 0 34802
= 34803 34824
refl 34801
law 34826
subst 34825 75 16839 16920 34827
subst 34804 34805 34751 34823 34828
spec 20811 16791 20817
subst 34800 34801 34751 34829 34830
refl 34797
law 34832
subst 34799 34791 34751 34831 34833
+ 0 34794
= 34795 34835
= 34793 0
+ 224 33932
* 57 16809
+ 12721 34839
= 34840 0
+ 8 33932
+ 20 34839
= 34843 28
spec 62 16791 4470
refl 34842
law 34846
subst 34844 33932 16791 34845 34847
+ 0 34839
= 34840 34849
refl 34838
law 34851
subst 34850 224 8 12735 34852
subst 34841 34842 17182 34848 34853
spec 12909 16791 12910
subst 34837 34838 17182 34854 34855
refl 34792
law 34857
subst 34836 34790 17182 34856 34858
subst 34796 34797 34752 34834 34859
spec 34729 17182 34730
subst 34750 34792 34752 34860 34861
subst 34750 34752 34595 34789 34862
* 10806 4688
* 17185 16966
= 34865 33351
refl 34864
law 34867
subst 34866 4688 17182 17240 34868
* 0 16966
= 34583 34870
refl 34577
law 34872
subst 34871 174 10806 26750 34873
subst 34585 34864 34747 34869 34874
subst 34585 34747 34595 34863 34875
subst 34585 34595 34586 34746 34876
subst 34585 34586 28651 34592 34877
subst 34584 34577 28651 34878 34873
* 30197 0
= 34880 34458
= 0 34580
= 34580 0
* 575 362
* 34884 28651
* 582 624
* 34886 30197
* 0 30197
= 34887 34888
spec 25899 362 25900
refl 34885
law 34891
subst 34889 34884 28651 34890 34892
= 0 34887
* 34886 0
* 582 634
= 34895 34896
spec 25971 362 25972
spec 34897 28651 34898
subst 34894 34885 34578 34899 34892
subst 34883 34885 34400 34893 34900
refl 34578
law 34902
subst 34882 34578 34400 34901 34903
refl 34401
law 34905
subst 34881 34400 34578 34904 34906
subst 34582 28651 34577 34879 34907
* 16966 0
* 29214 34909
* 34583 25898
= 34910 34911
* 29260 65
* 753 0
* 631 34914
= 34913 34915
all 34916
* 27654 65
* 994 76
= 34918 34919
all 34920
all 34921
spec 418 174 4470
spec 34922 575 34923
spec 34917 4688 34924
spec 34912 34441 34925
subst 34576 34579 34401 34908 34926
refl 34462
law 34928
subst 34575 34462 34401 34927 34929
refl 34456
law 34931
subst 34574 34401 34462 34930 34932
subst 34461 34464 34447 34572 34933
+ 34453 0
= 34454 34935
refl 34452
law 34937
subst 34936 34399 34402 4470 34938
subst 34455 34456 34447 34934 34939
+ 34434 0
* 30198 34941
+ 34453 34550
= 34942 34943
* 34423 11
+ 34424 34556
= 34945 34946
all 34947
spec 80 28652 4470
spec 34948 34442 34949
spec 34944 0 34950
subst 34450 34452 34447 34940 34951
mp 34448 34449 34952
intro 34953
mp 34440 34444 34954
intro 34955
mp 34432 4470 34956
intro 34957
gen 34958
mp 34405 34421 34959
intro 34960
dne 34961
mp 34398 4470 34962
intro 34963
gen 34964
mp 34319 34389 34965
intro 34966
dne 34967
mp 34316 4470 34968
intro 34969
gen 34970
mp 441 4470 34971
intro 34972
dne 34973
intro 34974
intro 34975
intro 34976
intro 34977
gen 34978
gen 34979
gen 34980
gen 34981
mp 464 34306 34982
intro 34983
* 1209 75
= 34985 0
* 118 89
* 118 75
* 133 34988
= 34989 0
* 118 25890
* 152 154
= 0 34992
spec 34651 76 34652
refl 414
law 34995
subst 34993 414 34991 34994 34996
= 34989 13714
= 34988 0
* 20 154
= 0 35000
= 35000 0
= 35000 76
refl 25890
law 35004
subst 35003 76 12758 16951 35005
subst 35002 34249 34114 34270 35006
subst 35001 25890 34114 35007 35005
* 20 70
= 34621 0
* 0 75
= 34630 65
refl 35011
law 35013
subst 35012 75 16839 16920 35014
* 12758 8
spec 33877 8 33878
* 76 8
= 34642 12758
refl 35018
law 35020
subst 35019 76 12758 16951 35021
= 0 34642
spec 25930 8 33887
subst 35023 35018 35009 35024 35021
subst 35010 35018 35016 35022 35025
subst 35010 35016 35011 35017 35026
subst 35010 35011 34114 35015 35027
= 34988 317
refl 89
law 35030
subst 35029 65 70 25908 35031
subst 34999 35009 34114 35028 35032
subst 34999 34114 25890 35008 35033
refl 34987
law 35035
subst 34998 89 25890 35034 35036
subst 34990 34991 414 34997 35037
spec 33203 65 33204
subst 34986 34987 414 35038 35039
gen 35040
gen 35041
gen 35042
gen 35043
mp 419 34984 35044
intro 35045
* 20 33781
s 35047
= 14235 35048
imp 35049 95
all 35050
imp 35051 95
s 65
* 9 35053
= 35054 405
spec 35050 35053 4470
s 70
* 199 35057
* 0 0
* 0 35059
s 35060
= 35058 35061
* 9 8
s 35063
* 28895 35064
= 35065 0
+ 35059 35060
+ 35059 35067
+ 35059 35068
+ 0 35069
+ 0 35070
+ 0 35071
+ 57 35072
+ 57 35073
* 199 7003
s 35075
* 9 1887
s 35077
= 0 35078
= 35078 0
+ 35073 57
+ 403 404
+ 403 35082
+ 403 35083
+ 8 35084
+ 8 35085
+ 8 35086
+ 57 35087
+ 35088 57
= 35089 0
+ 35072 57
+ 57 35091
+ 35087 57
+ 57 35093
= 35094 295
= 35093 0
+ 57 35071
+ 0 35097
spec 22708 35071 22710
+ 35071 57
+ 0 35100
+ 35086 57
+ 8 35102
= 35103 11
= 35102 0
+ 57 35070
+ 0 35106
spec 22708 35070 22710
+ 35070 57
+ 0 35109
+ 35085 57
+ 8 35111
= 35112 11
= 35111 0
+ 57 35069
+ 0 35115
spec 22708 35069 22710
+ 35069 57
+ 0 35118
+ 35084 57
+ 8 35120
= 35121 11
= 35120 0
+ 57 35068
+ 35059 35124
+ 403 295
+ 57 1882
= 35126 35127
+ 33781 11
+ 33781 0
+ 8 35130
= 35129 35131
all 35132
spec 37 35059 4470
spec 35133 57 35134
spec 35128 35068 35135
+ 35068 57
+ 35059 35137
+ 35083 57
+ 403 35139
= 35140 1882
= 35139 0
+ 57 35067
+ 35059 35143
spec 35128 35067 35135
+ 35067 57
+ 35059 35146
+ 35082 57
+ 403 35148
= 35149 1882
= 35148 0
+ 57 35060
+ 35059 35152
spec 35128 35060 35135
+ 35060 57
+ 35059 35155
+ 404 57
+ 403 35157
= 35158 1882
+ 404 0
+ 0 404
= 35160 35161
spec 18 35060 4470
spec 35162 57 35163
refl 35156
law 35165
subst 35159 35155 35152 35164 35166
+ 35082 0
+ 403 35160
= 35168 35169
+ 33781 8
+ 35171 0
= 35172 35129
all 35173
spec 26 35059 4470
spec 35174 35060 35175
spec 35170 57 35176
subst 35151 35156 35153 35167 35177
subst 35151 35153 35143 35154 35178
refl 35147
law 35180
subst 35150 35146 35143 35179 35181
+ 35083 0
+ 403 35168
= 35183 35184
spec 35174 35067 35175
spec 35185 57 35186
subst 35142 35147 35144 35182 35187
subst 35142 35144 35124 35145 35188
refl 35138
law 35190
subst 35141 35137 35124 35189 35191
+ 35084 0
+ 403 35183
= 35193 35194
spec 35174 35068 35175
spec 35195 57 35196
subst 35123 35138 35125 35192 35197
subst 35123 35125 35115 35136 35198
refl 35119
law 35200
subst 35122 35118 35115 35199 35201
+ 35085 0
+ 8 35193
= 35203 35204
spec 25 35069 22806
spec 35205 57 35206
subst 35114 35119 35116 35202 35207
subst 35114 35116 35106 35117 35208
refl 35110
law 35210
subst 35113 35109 35106 35209 35211
+ 35086 0
+ 8 35203
= 35213 35214
spec 25 35070 22806
spec 35215 57 35216
subst 35105 35110 35107 35212 35217
subst 35105 35107 35097 35108 35218
refl 35101
law 35220
subst 35104 35100 35097 35219 35221
+ 35087 0
+ 8 35213
= 35223 35224
spec 25 35071 22806
spec 35225 57 35226
subst 35096 35101 35098 35222 35227
subst 35096 35098 35073 35099 35228
refl 35092
law 35230
subst 35095 35091 35073 35229 35231
+ 35088 0
+ 57 35223
= 35233 35234
spec 12671 35072 12672
spec 35235 57 35236
subst 35090 35092 35074 35232 35237
s 35073
= 0 35089
+ 35073 1
s 35241
+ 35088 1
s 35243
= 35244 199
add0 35073
law 35246
refl 35242
law 35248
subst 35245 35241 35073 35247 35249
addS 35073 1
law 35251
subst 35090 35242 35239 35250 35252
refl 35081
law 35254
subst 35240 35081 35239 35253 35255
= 35078 199
= 35077 0
+ 0 35059
+ 0 35259
+ 57 35260
* 295 35261
+ 8 403
+ 8 35263
+ 57 35264
* 12617 35265
= 35266 0
+ 0 35068
+ 35261 35268
+ 8 35083
+ 35265 35270
= 35271 0
+ 35260 35268
+ 57 35273
+ 35264 35270
+ 57 35275
= 35276 295
= 35275 0
+ 35259 35268
+ 0 35279
+ 35263 35270
+ 8 35281
= 35282 11
= 35281 0
+ 35059 35268
+ 0 35285
+ 403 35270
+ 8 35287
= 35288 11
+ 403 11
+ 8 1882
= 35290 35291
spec 35133 0 35134
spec 35292 35068 35293
refl 35286
law 35295
subst 35289 35285 35070 35294 35296
+ 35263 0
= 35298 35291
spec 25 35059 22806
spec 35299 35268 35300
subst 35284 35286 35071 35297 35301
refl 35280
law 35303
subst 35283 35279 35071 35302 35304
+ 35264 0
+ 8 35298
= 35306 35307
spec 25 35259 22806
spec 35308 35268 35309
subst 35278 35280 35072 35305 35310
refl 35274
law 35312
subst 35277 35273 35072 35311 35313
+ 35265 0
+ 57 35306
= 35315 35316
spec 12671 35260 12672
spec 35317 35268 35318
subst 35272 35274 35073 35314 35319
* 57 35261
* 0 35261
+ 35321 35322
* 57 35265
* 8 35265
+ 35324 35325
= 35326 0
+ 35261 35322
+ 35265 35325
= 35329 35315
= 35325 0
* 0 35260
+ 58 35332
* 8 35264
+ 31939 35334
= 35335 0
+ 0 35332
+ 8 35334
= 35338 11
= 35334 0
* 0 35259
+ 35059 35341
* 8 35263
+ 403 35343
= 35344 1882
* 8 11
+ 403 65
= 35346 35347
spec 79 0 31989
spec 35348 35059 35349
refl 35342
law 35351
subst 35345 35341 35067 35350 35352
spec 35348 35259 35349
subst 35340 35342 35068 35353 35354
refl 35337
law 35356
subst 35339 35332 35068 35355 35357
+ 0 35334
= 35335 35359
refl 35333
law 35361
subst 35360 58 0 31997 35362
subst 35336 35337 35268 35358 35363
spec 32004 35260 32005
subst 35331 35333 35268 35364 35365
refl 35328
law 35367
subst 35330 35322 35268 35366 35368
+ 0 35325
= 35326 35370
= 35324 0
* 57 35260
+ 19562 35373
* 57 35264
+ 19562 35375
= 35376 0
+ 57 35373
+ 57 35375
= 35379 295
= 35375 0
* 57 35259
+ 61 35382
* 57 35263
+ 224 35384
= 35385 0
+ 0 35382
+ 8 35384
= 35388 11
= 35384 0
* 57 35059
+ 61 35391
* 57 403
+ 224 35393
= 35394 0
+ 0 35391
+ 8 35393
= 35397 11
spec 62 35059 4470
refl 35396
law 35400
subst 35398 35391 35059 35399 35401
+ 0 35393
= 35394 35403
refl 35392
law 35405
subst 35404 61 0 22733 35406
subst 35395 35396 35259 35402 35407
spec 12589 0 12590
spec 12588 35059 35409
subst 35390 35392 35259 35408 35410
refl 35387
law 35412
subst 35389 35382 35259 35411 35413
+ 0 35384
= 35385 35415
refl 35383
law 35417
subst 35416 61 0 22733 35418
subst 35386 35387 35260 35414 35419
spec 12588 35259 35409
subst 35381 35383 35260 35420 35421
refl 35378
law 35423
subst 35380 35373 35260 35422 35424
+ 0 35375
= 35376 35426
refl 35374
law 35428
subst 35427 19562 57 22739 35429
subst 35377 35378 35261 35425 35430
spec 22744 35260 22745
subst 35372 35374 35261 35431 35432
refl 35323
law 35434
subst 35371 35321 35261 35433 35435
subst 35327 35328 35269 35369 35436
spec 12621 0 12622
spec 12620 35261 35438
subst 35267 35323 35269 35437 35439
subst 35267 35269 35073 35320 35440
* 295 7003
* 12617 1887
= 35443 12618
= 1887 0
* 295 295
* 12617 12617
= 35447 0
+ 295 35259
spec 12670 35259 22715
* 0 295
+ 22718 35451
* 8 12617
+ 22720 35453
= 35454 0
+ 295 35451
+ 12617 35453
= 35457 12668
= 35453 0
+ 58 35059
+ 31939 403
+ 0 403
= 35461 35462
refl 35460
law 35464
subst 35463 58 0 31997 35465
spec 32004 0 32005
subst 35459 35460 35259 35466 35467
refl 35456
law 35469
subst 35458 35451 35259 35468 35470
+ 0 35453
= 35454 35472
refl 35452
law 35474
subst 35473 22718 295 22747 35475
subst 35455 35456 35449 35471 35476
spec 12620 295 35438
subst 35448 35452 35449 35477 35478
subst 35448 35449 35261 35450 35479
* 295 199
* 12617 9
= 35482 12618
refl 35481
law 35484
subst 35483 199 295 23304 35485
* 0 9
= 1887 35487
refl 7003
law 35489
subst 35488 199 295 23304 35490
subst 35445 35481 35446 35486 35491
subst 35445 35446 35261 35480 35492
refl 35442
law 35494
subst 35444 7003 35261 35493 35495
* 0 1887
= 35077 35497
refl 35075
law 35499
subst 35498 199 295 23304 35500
subst 35258 35442 35262 35496 35501
subst 35258 35262 35073 35441 35502
refl 35076
law 35504
subst 35257 35075 35073 35503 35505
subst 35080 35239 35081 35256 35506
subst 35080 35081 35074 35238 35507
subst 35079 35076 35074 35508 35505
+ 57 35259
* 12666 35510
+ 57 35263
* 22784 35512
= 35513 0
+ 0 35268
+ 57 35515
+ 35510 35516
+ 8 35270
+ 57 35518
+ 35512 35519
= 35520 0
+ 35259 35516
+ 57 35522
+ 35263 35519
+ 57 35524
= 35525 295
= 35524 0
+ 35059 35516
+ 0 35528
+ 403 35519
+ 8 35530
= 35531 11
= 35530 0
+ 35059 35515
+ 57 35534
+ 403 35518
+ 57 35536
= 35537 295
= 35536 0
spec 35292 35268 35293
subst 35539 35286 35071 35297 35540
refl 35535
law 35542
subst 35538 35534 35071 35541 35543
spec 35128 35515 35135
subst 35533 35535 35097 35544 35545
refl 35529
law 35547
subst 35532 35528 35097 35546 35548
spec 35299 35516 35300
subst 35527 35529 35098 35549 35550
subst 35527 35098 35073 35099 35551
refl 35523
law 35553
subst 35526 35522 35073 35552 35554
+ 35512 0
+ 57 35298
= 35556 35557
spec 12671 35259 12672
spec 35558 35516 35559
subst 35521 35523 35074 35555 35560
* 57 35510
* 295 35510
+ 35562 35563
* 57 35512
* 12617 35512
+ 35565 35566
= 35567 0
+ 35510 35563
+ 35512 35566
= 35570 35556
= 35566 0
+ 0 35067
+ 35510 35573
+ 8 35082
+ 35512 35575
= 35576 0
+ 35259 35573
+ 57 35578
+ 35263 35575
+ 57 35580
= 35581 295
= 35580 0
+ 35059 35573
+ 0 35584
+ 403 35575
+ 8 35586
= 35587 11
spec 35292 35067 35293
refl 35585
law 35590
subst 35588 35584 35268 35589 35591
spec 35299 35573 35300
subst 35583 35585 35515 35592 35593
refl 35579
law 35595
subst 35582 35578 35515 35594 35596
spec 35558 35573 35559
subst 35577 35579 35516 35597 35598
* 0 35510
+ 35562 35600
* 8 35512
+ 35565 35602
= 35603 0
+ 35510 35600
+ 35512 35602
= 35606 35556
= 35602 0
+ 58 35341
+ 31939 35343
= 35610 0
+ 0 35341
+ 8 35343
= 35613 11
refl 35612
law 35615
subst 35614 35341 35067 35350 35616
+ 0 35343
= 35610 35618
refl 35609
law 35620
subst 35619 58 0 31997 35621
subst 35611 35612 35573 35617 35622
spec 32004 35259 32005
subst 35608 35609 35573 35623 35624
refl 35605
law 35626
subst 35607 35600 35573 35625 35627
+ 0 35602
= 35603 35629
= 35565 0
+ 19562 35382
+ 19562 35384
= 35633 0
+ 57 35382
+ 57 35384
= 35636 295
refl 35635
law 35638
subst 35637 35382 35259 35411 35639
= 35633 35415
refl 35632
law 35642
subst 35641 19562 57 22739 35643
subst 35634 35635 35510 35640 35644
spec 22744 35259 22745
subst 35631 35632 35510 35645 35646
refl 35601
law 35648
subst 35630 35562 35510 35647 35649
subst 35604 35605 35574 35628 35650
spec 12620 35510 35438
subst 35572 35601 35574 35651 35652
subst 35572 35574 35516 35599 35653
refl 35569
law 35655
subst 35571 35563 35516 35654 35656
+ 0 35566
= 35567 35658
refl 35564
law 35660
subst 35659 35562 35510 35647 35661
subst 35568 35569 35517 35657 35662
* 22784 0
+ 61 12618
= 35664 35665
spec 12621 295 12622
spec 35666 35510 35667
subst 35514 35564 35517 35663 35668
subst 35514 35517 35074 35561 35669
* 199 0
s 35671
* 12666 35672
* 22784 35064
= 35674 35664
= 35064 0
+ 35259 57
+ 35263 57
= 35678 0
+ 57 35059
+ 0 35680
spec 22708 35059 22710
+ 35059 57
+ 0 35683
+ 403 57
+ 8 35685
= 35686 11
= 1882 35462
spec 18 35059 4470
spec 35688 57 35689
refl 35684
law 35691
subst 35687 35683 35680 35690 35692
spec 35299 57 35300
subst 35679 35684 35681 35693 35694
subst 35679 35681 35510 35682 35695
s 35259
= 0 35678
+ 35259 1
s 35699
+ 35263 1
s 35701
= 35702 199
add0 35259
law 35704
refl 35700
law 35706
subst 35703 35699 35259 35705 35707
addS 35259 1
law 35709
subst 35679 35700 35697 35708 35710
refl 35677
law 35712
subst 35698 35677 35697 35711 35713
= 35064 199
= 35063 0
* 295 0
* 12617 8
= 35718 0
+ 61 35059
+ 224 403
= 35721 35462
refl 35720
law 35723
subst 35722 61 0 22733 35724
spec 12620 0 35438
subst 35719 35720 35259 35725 35726
= 35063 70
refl 35671
law 35729
subst 35728 199 295 23304 35730
subst 35716 35717 35259 35727 35731
refl 35672
law 35733
subst 35715 35671 35259 35732 35734
subst 35676 35697 35677 35714 35735
subst 35676 35677 35510 35696 35736
refl 35673
law 35738
subst 35675 35672 35510 35737 35739
* 0 35064
= 35065 35741
s 199
= 28895 0
+ 295 57
+ 12617 57
= 35746 0
spec 12670 57 22715
subst 35747 22794 12666 22799 35748
s 295
= 0 35746
+ 295 1
s 35752
+ 12617 1
s 35754
= 35755 199
add0 295
law 35757
refl 35753
law 35759
subst 35756 35752 295 35758 35760
addS 295 1
law 35762
subst 35747 35753 35750 35761 35763
refl 35745
law 35765
subst 35751 35745 35750 35764 35766
= 28895 199
refl 35743
law 35769
subst 35768 199 295 23304 35770
subst 35744 35750 35745 35767 35771
subst 35744 35745 12666 35749 35772
* 35743 35672
refl 35774
law 35775
subst 35742 35743 12666 35773 35776
subst 35066 35673 35511 35740 35777
subst 35066 35511 35074 35670 35778
subst 35066 35074 35076 35509 35779
subst 35062 199 8 14591 35780
mp 35055 35056 35781
intro 35782
mp 35052 4470 35783
intro 35784
gen 35785
mp 202 14569 35786
intro 35787
dne 35788
intro 35789
gen 35790
mp 411 35046 35791
intro 35792
spec 204 0 4470
mp 198 35794 14505
intro 35795
gen 35796
mp 402 35793 35797
intro 35798
imp 389 95
all 35800
= 30588 20
imp 35802 95
all 35803
imp 35804 95
imp 35805 95
imp 679 35806
imp 35807 95
imp 35808 95
all 35809
imp 35810 95
* 199 8
spec 379 35812 4470
spec 35811 20 35813
imp 687 95
all 35815
imp 35816 95
spec 35815 0 4470
imp 30595 687
* 444 0
+ 35820 8
= 35821 575
imp 35822 95
all 35823
imp 35824 95
imp 35825 95
imp 28382 35826
imp 35827 95
imp 35828 28391
all 35829
= 382 582
imp 35831 95
all 35832
imp 35833 95
imp 35834 95
imp 248 35835
imp 35836 95
= 582 250
imp 35838 95
all 35839
imp 35840 95
imp 35841 95
imp 248 35842
imp 35843 95
imp 35837 35844
all 35845
all 35846
spec 393 118 4470
spec 35847 20 35848
spec 35830 8 35849
spec 35819 0 35850
mp 389 35851 4470
mp 257 35818 35852
intro 35853
mp 35817 4470 35854
intro 35855
gen 35856
mp 35801 35814 35857
intro 35858
dne 35859
gen 35860
gen 35861
gen 35862
mp 400 35799 35863
intro 35864
mp 388 4470 30734
intro 35866
dne 35867
mp 248 4470 35868
mp 386 4470 4470
intro 35870
intro 35871
mp 388 4470 35872
intro 35873
dne 35874
spec 527 0 4470
= 0 30747
subst 35877 382 133 4470 30755
subst 4485 382 250 30756 35878
mp 251 35876 35879
intro 35880
mp 529 4470 35881
intro 35882
gen 35883
mp 385 35875 35884
intro 35885
dne 35886
mp 254 35869 35887
intro 35888
intro 35889
gen 35890
gen 35891
gen 35892
gen 35893
mp 394 35865 35894
intro 35895
= 368 174
imp 35897 95
all 35898
imp 35899 95
imp 35900 95
imp 366 35901
imp 35902 95
imp 35903 95
all 35904
imp 35905 95
imp 378 35906
all 35907
= 14596 1
imp 35909 95
all 35910
imp 35911 95
imp 35912 95
imp 14595 35913
imp 35914 95
imp 35915 95
all 35916
imp 35917 95
ind 378
+ 64 1
= 35920 1
imp 35921 95
all 35922
imp 35923 95
imp 35924 95
imp 299 35925
imp 35926 95
spec 35916 1 4470
mp 299 4470 34321
* 199 1
+ 35930 1
= 35931 1
spec 35922 1 4470
* 9 1
+ 35934 1
= 35935 0
mul0 199
law 35937
add0 35930
law 35939
subst 35936 35930 1 35938 35940
mp 35932 35933 35941
intro 35942
mp 35924 35929 35943
intro 35944
mp 35927 35928 35945
intro 35946
mp 35918 35919 35947
+ 634 8
= 35949 362
imp 35950 95
all 35951
imp 35952 95
imp 35953 95
imp 14611 35954
imp 35955 95
imp 35956 95
all 35957
imp 35958 95
mp 372 4470 4470
intro 35960
intro 35961
mp 374 4470 35962
intro 35963
dne 35964
+ 30787 8
= 35966 624
imp 35967 95
all 35968
imp 35969 95
imp 35970 95
imp 14626 35971
imp 35972 95
imp 35973 95
all 35974
imp 35975 95
= 9 362
imp 35977 95
= 28595 624
imp 35979 95
all 35980
imp 35981 95
+ 634 174
= 35983 362
imp 35984 95
all 35985
imp 35986 95
imp 35987 95
imp 35982 35988
imp 35989 95
spec 35974 9 4470
imp 34354 95
= 28600 8
imp 35993 95
all 35994
imp 35995 95
imp 35992 35996
imp 14372 35997
spec 216 9 4470
spec 35998 362 35999
mp 29916 36000 4470
mp 35978 36001 4470
mp 35982 4470 36002
+ 367 9
= 36004 174
spec 35985 0 4470
+ 631 174
= 36007 0
s 368
s 30777
= 36010 199
refl 36009
law 36012
subst 36011 368 20 4470 36013
addS 367 8
law 36015
subst 36008 36009 174 36014 36016
mp 36005 36006 36017
intro 36018
mp 35987 36003 36019
intro 36020
mp 35990 35991 36021
intro 36022
mp 35976 4470 36023
intro 36024
+ 634 1
= 36026 362
imp 36027 95
all 36028
imp 36029 95
imp 36030 95
imp 14151 36031
imp 36032 95
spec 35974 1 4470
spec 299 118 4470
mp 14151 4470 36035
* 362 199
+ 36037 1
= 36038 174
spec 36028 199 4470
+ 31199 1
= 36041 0
+ 367 362
= 31045 0
+ 70 0
+ 70 174
= 36045 36046
= 0 624
= 0 174
refl 9
law 36050
subst 36049 9 362 4470 36051
refl 362
law 36053
subst 36048 362 9 36052 36054
+ 64 9
refl 36056
law 36057
subst 36047 9 362 36055 36058
subst 36044 36004 174 36017 36059
mulS 362 0
law 36061
add0 36037
law 36063
subst 36042 36037 36043 36062 36064
subst 36042 36043 174 36060 36065
mp 36039 36040 36066
intro 36067
mp 36030 36036 36068
intro 36069
mp 36033 36034 36070
intro 36071
mp 35976 4470 36072
intro 36073
mp 35978 36025 36074
intro 36075
dne 36076
mp 35976 4470 36077
intro 36078
gen 36079
mp 371 35965 36080
intro 36081
dne 36082
intro 36083
mp 374 4470 30937
intro 36085
dne 36086
mp 366 36084 36087
mp 35959 4470 36088
intro 36089
gen 36090
mp 377 4470 36091
intro 36092
dne 36093
intro 36094
gen 36095
mp 35908 35948 36096
gen 36097
mp 380 35896 36098
intro 36099
= 11 362
imp 36101 95
all 36102
imp 36103 95
imp 36104 347
imp 308 36105
all 36106
imp 36107 351
imp 36108 95
imp 36109 95
imp 308 36110
imp 36111 95
imp 36112 95
all 36113
imp 36114 95
imp 359 36115
all 36116
= 11 1
imp 36118 95
all 36119
imp 36120 95
imp 36121 347
imp 308 36122
all 36123
imp 36124 206
imp 36125 95
imp 36126 95
imp 308 36127
imp 36128 95
imp 36129 95
all 36130
imp 36131 95
ind 359
= 65 174
imp 36134 95
all 36135
imp 36136 95
imp 36121 36137
imp 308 36138
all 36139
imp 108 95
imp 36140 36141
imp 36142 95
imp 36143 95
imp 299 36144
imp 36145 95
spec 36130 199 4470
= 295 1
imp 36148 95
all 36149
imp 36150 95
spec 187 1 4470
spec 14160 0 14161
spec 14159 1 36153
mp 308 36154 4470
mp 36121 36155 4470
mp 36151 36152 36156
intro 36157
dne 36158
intro 36159
intro 36160
gen 36161
mp 36140 4470 36162
mp 108 36163 30570
intro 36164
mp 36143 35929 36165
intro 36166
mp 36146 36147 36167
intro 36168
mp 36132 36133 36169
= 11 624
imp 36171 95
all 36172
imp 36173 95
imp 36174 347
imp 308 36175
all 36176
imp 698 95
imp 36177 36178
imp 36179 95
imp 36180 95
imp 308 36181
imp 36182 95
imp 36183 95
all 36184
imp 36185 95
* 8 174
= 295 36187
imp 36188 95
all 36189
imp 36190 95
* 20 362
= 65 36192
imp 36193 95
all 36194
imp 36195 95
imp 36104 36196
imp 308 36197
all 36198
= 119 36187
imp 36200 95
all 36201
imp 36202 95
imp 36203 95
imp 36199 36204
imp 36205 95
imp 36206 95
imp 36191 36207
imp 36208 95
spec 36184 35487 4470
spec 314 9 15111
mp 308 36211 4470
spec 299 8 4470
mp 14525 36212 36213
mp 36191 4470 36214
imp 36049 95
= 76 118
imp 36217 95
all 36218
imp 36219 95
= 76 154
imp 36221 95
all 36222
imp 36223 95
imp 36220 36224
spec 328 0 4470
spec 327 8 36226
spec 36225 174 36227
imp 427 479
imp 308 36229
spec 36230 0 4470
mp 308 36231 4470
spec 330 20 33664
spec 215 174 31290
mp 36104 36234 4470
mp 36216 36235 4470
mp 366 36233 36236
mp 343 36232 36237
mp 347 36228 36238
mp 36196 4470 36239
intro 36240
= 70 36187
spec 36194 8 4470
= 12758 36192
subst 14500 0 174 4470 14502
* 0 362
= 367 36246
spec 72 174 4470
spec 36247 8 36248
subst 36244 174 0 36245 36249
mp 36242 36243 36250
intro 36251
mp 36196 4470 36252
intro 36253
mp 36216 36241 36254
intro 36255
dne 36256
intro 36257
intro 36258
gen 36259
mp 36199 4470 36260
= 11 36187
imp 36262 95
all 36263
imp 36264 95
spec 16038 0 16039
spec 31443 35487 36266
mp 127 36267 4470
spec 338 0 4470
spec 337 9 36269
mp 14525 36270 36213
mp 36265 36268 36271
mp 36203 36261 36272
intro 36273
mp 36206 36215 36274
intro 36275
mp 36209 36210 36276
intro 36277
intro 36278
mp 127 4470 4470
intro 36280
intro 36281
mp 352 4470 36282
intro 36283
dne 36284
mp 127 36279 36285
intro 36286
mp 350 4470 4470
intro 36288
intro 36289
mp 352 4470 36290
intro 36291
dne 36292
mp 350 36287 36293
intro 36294
mp 353 4470 4470
intro 36296
intro 36297
mp 355 4470 36298
intro 36299
dne 36300
mp 353 36295 36301
intro 36302
mp 355 4470 29877
intro 36304
dne 36305
mp 308 36303 36306
intro 36307
mp 356 36308 4470
mp 36186 4470 36309
intro 36310
gen 36311
mp 358 4470 36312
intro 36313
dne 36314
intro 36315
gen 36316
mp 36117 36170 36317
gen 36318
mp 361 36100 36319
intro 36320
+ 31942 0
= 36322 75
imp 36323 95
all 36324
imp 36325 95
= 28 31942
imp 36327 95
all 36328
imp 36329 95
= 119 32722
imp 36331 95
all 36332
imp 36333 95
+ 32722 0
= 36335 8
imp 36336 95
all 36337
imp 36338 95
imp 36339 127
imp 36334 36340
spec 31444 31939 31445
spec 36341 65 36342
= 8 31939
spec 26268 31939 26269
= 0 31942
refl 31939
law 36347
subst 36346 31939 8 27137 36348
mp 36344 36345 36349
mp 36330 36343 36350
= 36335 154
imp 36352 95
all 36353
imp 36354 95
imp 308 36355
imp 16847 36356
= 153 2246
imp 36358 95
all 36359
imp 36360 95
imp 114 36361
imp 11990 36362
all 36363
spec 26364 8 26365
spec 36364 57 36365
spec 36357 0 36366
mp 29908 36367 29910
mp 308 36368 4470
mp 36326 36351 36369
intro 36370
gen 36371
gen 36372
mp 339 36321 36373
intro 36374
+ 26732 0
= 36376 22686
imp 36377 95
all 36378
imp 36379 95
= 22989 21
imp 36381 95
all 36382
imp 36383 95
imp 36384 31441
all 36385
spec 172 8 4470
spec 36386 0 36387
spec 170 57 36388
= 175 22686
imp 36390 95
all 36391
imp 36392 95
= 36376 174
imp 36394 95
all 36395
imp 36396 95
+ 17213 0
= 36398 362
imp 36399 95
all 36400
imp 36401 95
= 36398 8
imp 36403 95
all 36404
imp 36405 95
imp 14372 36406
imp 36402 36407
+ 17217 0
= 36409 20
imp 36410 95
all 36411
imp 36412 95
= 36409 8
imp 36414 95
all 36415
imp 36416 95
imp 114 36417
imp 36413 36418
all 36419
spec 131 22686 4470
spec 36420 9 36421
spec 36408 1570 36422
= 22686 9
imp 34357 36406
spec 116 22686 4470
spec 36425 9 36426
subst 36049 9 12617 34370 36051
subst 34357 12617 9 36428 34355
mp 36424 36427 36429
mp 36397 36423 36430
= 10 22686
imp 36432 95
all 36433
imp 36434 95
imp 192 14372
imp 14219 36436
spec 27847 199 27848
spec 36437 1570 36438
mp 179 36439 4470
imp 23285 192
spec 116 199 4470
spec 36441 1570 36442
mp 1571 36443 23305
mp 36435 36440 36444
mp 36393 36431 36445
mp 36380 36389 36446
intro 36447
gen 36448
gen 36449
mp 332 36375 36450
intro 36451
= 13714 412
imp 36453 95
all 36454
imp 36455 95
* 118 70
= 36457 75
spec 36454 70 4470
* 133 16839
= 36460 0
* 317 8
* 2246 20
= 36463 12758
refl 36462
law 36465
subst 36464 317 20 4470 36466
= 0 36463
spec 27310 8 27316
subst 36468 36462 36457 36469 36466
subst 36461 36462 75 36467 36470
mp 36458 36459 36471
intro 36472
mp 36456 4470 36473
intro 36474
gen 36475
mp 320 4470 36476
intro 36477
dne 36478
intro 36479
gen 36480
gen 36481
gen 36482
mp 329 36452 36483
intro 36484
+ 19562 0
= 36486 75
imp 36487 95
all 36488
imp 36489 95
= 295 19562
imp 36491 95
all 36492
imp 36493 95
= 36486 8
imp 36495 95
all 36496
imp 36497 95
imp 36498 308
imp 36494 36499
spec 14160 19562 14161
spec 36500 65 36501
= 57 19562
imp 5275 308
spec 116 57 4470
spec 36504 19562 36505
= 0 19562
refl 19562
law 36508
subst 36507 19562 57 22739 36509
mp 36503 36506 36510
mp 36494 36502 36511
= 36486 154
imp 36513 95
all 36514
imp 36515 95
imp 308 36516
imp 556 36517
= 31489 2246
imp 36519 95
all 36520
imp 36521 95
imp 114 36522
imp 423 36523
all 36524
spec 31504 8 31505
spec 36525 57 36526
spec 36518 0 36527
mp 304 36528 4470
mp 308 36529 4470
mp 36490 36512 36530
intro 36531
intro 36532
gen 36533
gen 36534
mp 316 36485 36535
intro 36536
gen 14531
mp 300 36537 36538
intro 36539
= 57 231
imp 36541 95
all 36542
imp 36543 95
imp 36544 95
imp 229 36545
imp 36546 95
= 57 250
imp 36548 95
all 36549
imp 36550 95
imp 36551 95
imp 248 36552
imp 36553 95
s 11939
+ 36555 0
= 36556 264
imp 36557 95
all 36558
imp 36559 95
+ 269 11939
= 57 36561
imp 36562 95
all 36563
imp 36564 95
imp 36565 95
imp 36560 36566
imp 36567 95
imp 36554 36568
imp 242 36569
all 36570
all 36571
imp 36547 95
imp 36572 36573
imp 36574 95
imp 36575 95
imp 36547 36576
imp 36577 95
imp 36578 95
all 36579
imp 36580 95
spec 291 57 4470
s 19562
= 223 36583
imp 36584 95
all 36585
imp 36586 95
* 0 36583
+ 36588 57
= 57 36589
imp 36590 95
all 36591
imp 36592 95
imp 36593 95
imp 36587 36594
imp 36595 95
* 174 57
s 36597
= 10 36598
imp 36599 95
all 36600
imp 36601 95
* 0 36598
+ 36603 8
= 57 36604
imp 36605 95
all 36606
imp 36607 95
imp 36608 95
imp 36602 36609
imp 36610 95
* 262 57
s 36612
= 16793 36613
imp 36614 95
all 36615
imp 36616 95
* 0 36613
+ 36618 16791
= 57 36619
imp 36620 95
all 36621
imp 36622 95
imp 36623 95
imp 36617 36624
imp 36625 95
imp 36611 36626
imp 242 36627
all 36628
all 36629
imp 36596 95
imp 36630 36631
imp 36632 95
imp 36633 95
imp 36596 36634
imp 36635 95
spec 36579 57 4470
+ 222 1
= 36638 36583
spec 36585 1 4470
= 36638 0
= 0 36583
= 36583 0
= 36583 199
refl 36583
law 36645
subst 36644 19562 57 22739 36646
subst 36643 222 1592 9263 36647
subst 36642 36583 1592 36648 36646
= 36638 2
refl 36638
law 36651
subst 36650 222 1592 9263 36652
subst 36641 12678 1592 12682 36653
subst 36641 1592 36583 36649 36654
mp 36639 36640 36655
intro 36656
mp 36587 4470 36657
* 1 36583
+ 36659 57
= 57 36660
spec 36591 1 4470
= 0 36660
= 36660 0
= 36660 1570
= 36659 0
* 1 1592
spec 55 1592 4470
= 36659 54
refl 36659
law 36670
subst 36669 36583 1592 36648 36671
subst 36666 36667 1 36668 36672
refl 36660
law 36674
subst 36665 36659 1 36673 36675
subst 36664 5277 57 5278 36676
subst 36663 36660 57 36677 36675
mp 36661 36662 36678
intro 36679
mp 36593 36658 36680
intro 36681
mp 36596 4470 36682
mp 36630 4470 29972
mp 36596 36684 36682
intro 36685
mp 36633 36683 36686
intro 36687
mp 36636 36637 36688
intro 36689
mp 36581 36582 36690
intro 36691
gen 36692
mp 294 36540 36693
intro 36694
spec 27847 0 27848
spec 33445 8 36696
spec 28876 0 28877
mp 114 36698 4470
mp 193 36699 4470
mp 192 36697 36700
mp 210 36701 4470
mp 29953 29954 36702
intro 36703
dne 36704
intro 36705
intro 36706
gen 36707
gen 36708
mp 221 36695 36709
intro 36710
mp 198 35794 4470
spec 2015 0 4470
+ 624 8
= 36714 0
= 0 139
refl 141
law 36717
subst 36716 141 20 4470 36718
subst 2194 20 141 36719 14542
= 36714 134
+ 57 23191
+ 118 199
+ 133 9
= 0 36724
= 36724 0
+ 133 12617
= 36727 0
+ 57 22988
= 36729 295
spec 17214 0 17215
refl 27389
law 36732
subst 36730 119 23191 36731 36733
+ 133 295
+ 57 134
= 36735 36736
spec 22943 57 22944
spec 36737 0 36738
subst 36728 27389 36722 36734 36739
= 36724 134
refl 36723
law 36742
subst 36741 199 295 23304 36743
subst 36726 27388 36722 36740 36744
subst 36725 36723 36722 36745 36743
+ 17185 0
+ 17187 8
= 36748 0
+ 17187 0
= 36750 36736
spec 12671 118 12672
spec 36751 0 36752
subst 36749 27389 36722 36734 36753
= 36714 16
refl 728
law 36756
subst 36755 362 17185 17236 36757
subst 36715 36747 36722 36754 36758
subst 36715 36722 36723 36746 36759
subst 36721 199 8 14591 36760
subst 36715 141 20 36720 36761
mp 33440 36713 36762
intro 36763
mp 2017 4470 36764
intro 36765
gen 36766
mp 202 36712 36767
intro 36768
dne 36769
mp 33443 4470 36770
intro 36771
= 118 119
subst 36773 1 0 14503 27167
subst 13929 28 8 4470 36774
mp 40 4470 36775
intro 36776
dne 36777
mp 33443 4470 36778
intro 36779
mp 198 36772 36780
intro 36781
dne 36782
mp 33443 4470 36783
intro 36784
gen 36785
mp 113 4470 36786
intro 36787
dne 36788
intro 36789
intro 36790
gen 36791
gen 36792
mp 217 36711 36793
intro 36794
= 11 174
imp 36796 95
all 36797
imp 36798 95
imp 2010 36799
all 36800
imp 212 36801
all 36802
imp 103 95
imp 36804 36121
all 36805
ind 212
mp 103 4470 14438
intro 36808
dne 36809
intro 36810
gen 36811
mp 36806 36807 36812
= 28 362
imp 36814 95
all 36815
imp 36816 95
spec 181 0 4470
spec 180 20 36818
imp 36178 427
spec 36820 0 4470
imp 698 14183
spec 181 20 4470
spec 36822 0 36823
mp 127 36824 4470
subst 14155 199 8 14591 36825
mp 33443 4470 36826
intro 36827
mp 351 36821 36828
mp 343 36819 36829
subst 36174 199 8 14591 36830
mp 36817 4470 36831
intro 36832
gen 36833
mp 202 36712 36834
intro 36835
dne 36836
mp 36799 4470 36837
intro 36838
spec 103 9 4470
subst 36104 1 0 14503 36840
mp 36799 4470 36841
intro 36842
mp 198 36839 36843
intro 36844
dne 36845
intro 36846
gen 36847
intro 36848
gen 36849
mp 36803 36813 36850
mp 213 36795 36851
intro 36852
= 199 1
imp 36854 95
= 9 199
imp 36856 95
all 36857
imp 36858 95
imp 36855 36859
imp 204 36860
all 36861
= 1 1
imp 36863 95
= 1 199
imp 36865 95
all 36866
imp 36867 95
imp 36864 36868
ind 204
mp 36863 4470 4549
intro 36871
dne 36872
intro 36873
mp 36869 36870 36874
= 199 199
spec 36857 0 4470
refl 199
law 36878
mp 36876 36877 36879
intro 36880
intro 36881
intro 36882
gen 36883
mp 36862 36875 36884
mp 205 36853 36885
intro 36886
mp 192 36697 4470
spec 116 0 4470
spec 115 8 36889
subst 2214 8 0 4470 14493
mp 14500 36890 36891
mp 210 36888 36892
mp 29953 29954 36893
intro 36894
intro 36895
gen 36896
gen 36897
mp 196 36887 36898
intro 36899
nz 0
law 36901
+ 8 199
= 36903 23292
+ 0 9
= 36905 2
= 9 1
imp 36906 36907
+ 0 174
= 36909 16
= 174 8
imp 36910 36911
all 36912
spec 49 199 4470
spec 36913 1 36914
spec 36908 8 36915
+ 20 9
= 36917 0
= 0 26736
refl 23292
law 36920
subst 36919 23292 8 34360 36921
subst 34339 8 23292 36922 4470
+ 20 12617
= 36924 0
+ 20 295
= 36926 34348
spec 20843 57 20844
spec 36927 0 36928
subst 36925 12669 34336 34346 36929
= 36917 28
refl 36903
law 36932
subst 36931 199 295 23304 36933
subst 36918 22707 34336 36930 36934
subst 36918 34336 10 34375 36935
subst 36918 10 23292 36923 36936
mp 36904 36916 36937
mp 36854 36902 36938
mp 95 4470 36939
intro 36940
gen 36941
mp 185 4470 36942
intro 36943
dne 36944
intro 36945
gen 36946
mp 188 36900 36947
intro 36948
spec 14217 0 4470
+ 362 8
= 36951 199
= 0 141
refl 28
law 36954
subst 36953 28 8 4470 36955
subst 2214 8 28 36956 14493
= 36951 0
+ 57 45
s 28
s 141
= 0 36961
= 36961 0
+ 45 57
+ 22925 57
= 36965 0
+ 0 10806
spec 22708 20 22710
+ 0 26732
+ 8 17213
= 36970 11
refl 36969
law 36972
subst 36971 26732 10806 26733 36973
+ 22925 0
= 36975 20841
spec 25 20 22806
spec 36976 57 36977
subst 36966 36969 36967 36974 36978
subst 36966 36967 36959 36968 36979
s 45
= 0 36965
+ 45 1
s 36983
+ 22925 1
s 36985
= 36986 199
add0 45
law 36988
refl 36984
law 36990
subst 36987 36983 45 36989 36991
addS 45 1
law 36993
subst 36966 36984 36981 36992 36994
refl 36964
law 36996
subst 36982 36964 36981 36995 36997
= 36961 199
refl 36960
law 37000
subst 36999 28 45 23194 37001
subst 36963 36981 36964 36998 37002
subst 36963 36964 36959 36980 37003
subst 36962 36960 36959 37004 37001
+ 17185 8
= 37006 0
+ 57 141
= 37008 295
refl 34348
law 37010
subst 37009 28 45 23194 37011
= 36747 27389
spec 12671 20 12672
spec 37013 0 37014
subst 37007 34348 36959 37012 37015
= 36951 16
refl 175
law 37018
subst 37017 174 10806 26750 37019
subst 36958 34347 36959 37016 37020
subst 36958 36959 36960 37005 37021
subst 36952 28 8 36957 37022
mp 176 36950 37023
intro 37024
mp 14219 4470 37025
intro 37026
gen 37027
mp 113 4470 37028
intro 37029
dne 37030
intro 37031
gen 37032
gen 37033
mp 182 36949 37034
intro 37035
spec 136 0 4470
+ 119 8
= 37038 21
= 22989 119
= 22988 118
imp 37040 37041
= 29426 11
= 29425 8
imp 37043 37044
all 37045
spec 43 119 4470
spec 37046 20 37047
spec 37042 8 37048
+ 22988 20
= 37050 0
+ 139 8
= 0 37052
= 37052 0
+ 22928 8
= 37055 0
+ 8 23191
spec 35 118 20845
+ 20 22988
= 37059 28
refl 20841
law 37061
subst 37060 119 23191 36731 37062
+ 22928 0
= 37064 22938
spec 12499 118 12500
spec 37065 0 37066
subst 37056 20841 37057 37063 37067
subst 37056 37057 22926 37058 37068
= 37052 16
refl 165
law 37071
subst 37070 141 22925 22962 37072
subst 37054 36975 22926 37069 37073
subst 37053 165 22926 37074 37072
+ 23191 8
+ 8 133
+ 37077 20
= 37078 0
+ 37077 0
= 37080 22883
spec 25 118 22806
spec 37081 8 37082
subst 37079 22959 22926 22965 37083
= 37050 45
refl 37038
law 37086
subst 37085 119 23191 36731 37087
subst 37051 37076 22926 37084 37088
subst 37051 22926 165 37075 37089
subst 37051 165 21 4470 37090
mp 37039 37049 37091
mp 120 37037 37092
intro 37093
mp 138 4470 37094
intro 37095
gen 37096
mp 168 4470 37097
intro 37098
dne 37099
intro 37100
gen 37101
gen 37102
gen 37103
mp 173 37036 37104
intro 37105
= 17127 152
imp 37107 95
all 37108
imp 37109 95
= 17139 1071
imp 37111 95
all 37112
imp 37113 95
+ 16791 13714
+ 1071 37115
= 37116 152
spec 37112 37115 4470
+ 16809 70
+ 1118 37119
= 37120 1021
= 0 31744
refl 538
law 37123
subst 37122 538 133 4470 37124
subst 13747 133 538 37125 14340
* 31744 8
+ 16809 37127
+ 1118 37128
* 31744 0
= 37129 37130
= 0 22988
refl 119
law 37133
subst 37132 119 20 4470 37134
subst 2194 20 119 37135 14542
= 37129 0
+ 16791 860
+ 12661 37138
+ 70 37139
* 538 119
* 31744 22988
= 0 37142
= 37142 0
+ 8 258
* 37145 23191
+ 20 575
* 37147 37077
= 37148 0
+ 70 16791
+ 12661 860
+ 37150 37151
+ 16839 16809
+ 900 28325
+ 37153 37154
= 37155 0
+ 16791 37151
+ 70 37157
+ 16809 37154
+ 16839 37159
= 37160 32565
+ 16809 26316
+ 900 17042
= 37162 37163
spec 34776 12661 34777
spec 37164 860 37165
refl 37158
law 37167
subst 37161 37157 37139 37166 37168
+ 37153 0
+ 16839 17042
= 37170 37171
spec 32669 16791 32670
spec 37172 37151 37173
subst 37156 37158 37140 37169 37174
* 8 23191
* 258 23191
+ 37176 37177
* 20 37077
* 575 37077
+ 37179 37180
= 37181 0
+ 37150 37177
+ 37153 37180
= 37184 37170
= 37180 0
+ 13749 1071
+ 13972 1118
= 37188 0
+ 12661 1071
+ 900 1118
= 37191 26316
spec 32390 118 32391
refl 37190
law 37194
subst 37192 1071 860 37193 37195
+ 0 1118
= 37188 37197
refl 37187
law 37199
subst 37198 13749 12661 32392 37200
subst 37189 37190 37151 37196 37201
* 582 11
+ 13999 25898
= 37203 37204
all 37205
spec 80 258 4470
spec 37206 0 37207
spec 26723 118 37208
subst 37186 37187 37151 37202 37209
refl 37183
law 37211
subst 37185 37177 37151 37210 37212
+ 0 37180
= 37181 37214
= 37179 0
+ 65 16791
+ 75 16809
= 37218 17043
refl 37217
law 37220
subst 37219 65 70 25908 37221
spec 31953 0 31954
spec 78 118 37223
subst 37216 37217 37150 37222 37224
refl 37178
law 37226
subst 37215 37176 37150 37225 37227
subst 37182 37183 37152 37213 37228
* 37147 0
+ 76 25956
= 37230 37231
* 141 0
+ 317 65
= 37233 37234
all 37235
spec 86 8 4470
spec 37236 258 37237
spec 37232 23191 37238
subst 37149 37178 37152 37229 37239
subst 37149 37152 37140 37175 37240
* 37145 119
* 37147 22988
= 37243 37230
refl 37242
law 37245
subst 37244 119 23191 36731 37246
* 0 22988
= 37142 37248
spec 32045 8 32046
refl 37141
law 37251
subst 37249 538 37145 37250 37252
subst 37144 37242 37146 37247 37253
subst 37144 37146 37140 37241 37254
subst 37143 37141 37140 37255 37252
+ 12661 16791
+ 70 37257
+ 860 37258
+ 900 16809
+ 16839 37260
+ 28325 37261
= 37262 0
+ 860 37257
+ 70 37264
+ 28325 37260
+ 16839 37266
= 37267 32565
= 37266 0
+ 860 16791
+ 12661 37270
+ 28325 16809
+ 900 37272
= 37273 26316
+ 28325 0
+ 0 28325
= 37275 37276
spec 18 860 4470
spec 37277 16791 37278
refl 37271
law 37280
subst 37274 37270 37138 37279 37281
+ 28325 26316
+ 900 37275
= 37283 37284
+ 28352 11
+ 28352 0
+ 8 37287
= 37286 37288
all 37289
spec 37 860 4470
spec 37290 12661 37291
spec 37285 16791 37292
subst 37269 37271 37139 37282 37293
refl 37265
law 37295
subst 37268 37264 37139 37294 37296
+ 28325 32565
+ 16839 37275
= 37298 37299
spec 37290 70 37291
spec 37300 37257 37301
subst 37263 37265 37140 37297 37302
* 538 0
+ 16791 37304
+ 860 37305
+ 28325 37128
= 37307 37275
= 37128 0
+ 70 12661
+ 16791 37310
+ 16839 900
+ 16809 37312
= 37313 0
+ 16791 12661
+ 70 37315
+ 16809 900
+ 16839 37317
= 37318 32565
spec 17044 12661 17045
refl 37316
law 37321
subst 37319 37315 37257 37320 37322
+ 16809 32565
= 37324 37171
spec 34776 70 34777
spec 37325 12661 37326
subst 37314 37316 37258 37323 37327
= 37128 17042
= 37127 0
* 37145 0
* 37147 8
= 37332 0
+ 65 13749
+ 75 13972
= 37335 0
+ 70 13749
+ 16839 13972
= 37338 32565
refl 37337
law 37340
subst 37339 13749 12661 32392 37341
= 37335 32396
refl 37334
law 37344
subst 37343 65 70 25908 37345
subst 37336 37337 37310 37342 37346
spec 37232 0 37238
subst 37333 37334 37310 37347 37348
= 37127 70
refl 37304
law 37351
subst 37350 538 37145 37250 37352
subst 37330 37331 37310 37349 37353
refl 37305
law 37355
subst 37329 37304 37310 37354 37356
subst 37309 37311 37258 37328 37357
refl 37306
law 37359
subst 37308 37305 37258 37358 37360
+ 0 37128
= 37129 37362
+ 1071 37305
refl 37364
law 37365
subst 37363 1071 860 37193 37366
subst 37137 37306 37259 37361 37367
subst 37137 37259 37140 37303 37368
subst 37137 37140 37141 37256 37369
subst 37131 119 20 37136 37370
subst 37121 538 133 37126 37371
mp 37117 37118 37372
intro 37373
mp 37114 4470 37374
intro 37375
gen 37376
mp 122 4470 37377
intro 37378
dne 37379
mp 37110 4470 37380
intro 37381
gen 37382
mp 137 4470 37383
intro 37384
dne 37385
intro 37386
intro 37387
gen 37388
gen 37389
gen 37390
gen 37391
mp 164 37106 37392
intro 37393
+ 27354 0
= 37395 139
imp 37396 95
all 37397
imp 37398 95
+ 1074 0
= 37400 27354
imp 37401 95
all 37402
imp 37403 95
+ 27354 11
= 37405 139
spec 37402 11 4470
+ 1074 21
= 37408 23191
+ 31744 0
= 37408 37410
= 37408 0
+ 8 27384
+ 0 37413
+ 538 119
+ 31744 22988
= 0 37416
= 37416 0
+ 37145 23191
+ 37147 37077
= 37420 0
+ 0 27384
+ 8 37422
spec 35 27384 20845
+ 258 23191
+ 8 37425
+ 575 37077
+ 20 37427
= 37428 28
= 37427 0
+ 0 27354
+ 8 1074
= 37432 11
spec 32045 118 32046
refl 37431
law 37435
subst 37433 27354 27384 37434 37436
+ 582 11
+ 8 2991
= 37438 37439
all 37440
spec 37 258 4470
spec 37441 0 37442
spec 12804 118 37443
subst 37430 37431 37422 37437 37444
refl 37426
law 37446
subst 37429 37425 37422 37445 37447
+ 37147 0
+ 20 2693
= 37449 37450
spec 12499 258 12500
spec 37451 23191 37452
subst 37421 37426 37423 37448 37453
subst 37421 37423 37414 37424 37454
+ 37145 119
+ 37147 22988
= 37457 37449
refl 37456
law 37459
subst 37458 119 23191 36731 37460
+ 0 22988
= 37416 37462
refl 37415
law 37464
subst 37463 538 37145 37250 37465
subst 37418 37456 37419 37461 37466
subst 37418 37419 37414 37455 37467
subst 37417 37415 37414 37468 37465
+ 27384 16
+ 133 575
+ 37471 22864
= 37472 0
+ 0 37145
+ 118 37474
+ 8 37147
+ 133 37476
= 37477 0
+ 118 37145
+ 0 37479
+ 133 37147
+ 8 37481
= 37482 11
spec 22939 258 22945
refl 37480
law 37485
subst 37483 37479 37413 37484 37486
spec 22884 37145 22950
subst 37478 37480 37414 37487 37488
+ 258 16
+ 118 37490
+ 575 22864
+ 133 37492
= 37493 134
= 37492 0
+ 0 538
+ 8 31744
= 37497 11
refl 37496
law 37499
subst 37498 538 37145 37250 37500
spec 12804 8 37443
subst 37495 37496 37474 37501 37502
refl 37491
law 37504
subst 37494 37490 37474 37503 37505
+ 37471 0
+ 133 2693
= 37507 37508
spec 22976 258 22977
spec 37509 16 37510
subst 37473 37491 37475 37506 37511
subst 37473 37475 37414 37489 37512
+ 27384 11
+ 37471 21
= 37515 37507
refl 37514
law 37517
subst 37516 11 16 20852 37518
= 37408 23013
refl 37405
law 37521
subst 37520 27354 27384 37434 37522
subst 37412 37514 37470 37519 37523
subst 37412 37470 37414 37513 37524
subst 37412 37414 37415 37469 37525
subst 37411 119 20 37136 37526
subst 37409 538 133 37126 37527
mp 37406 37407 37528
intro 37529
mp 37404 4470 37530
intro 37531
gen 37532
mp 122 4470 37533
intro 37534
dne 37535
mp 37399 4470 37536
intro 37537
gen 37538
mp 137 4470 37539
intro 37540
dne 37541
intro 37542
intro 37543
gen 37544
gen 37545
gen 37546
gen 37547
mp 151 37394 37548
intro 37549
= 22882 20
spec 14201 11 4470
+ 258 21
= 37553 0
= 37553 16
= 0 29425
subst 37556 22988 118 4470 29551
subst 13678 118 22988 37557 25875
+ 0 37077
+ 29425 8
= 0 37560
= 37560 0
+ 29725 8
= 37563 0
+ 8 14326
spec 35 133 20845
+ 20 538
= 37567 28
spec 26694 0 26695
refl 22883
law 37570
subst 37568 134 14326 37569 37571
+ 29725 0
= 37573 12801
spec 12499 133 12500
spec 37574 0 37575
subst 37564 22883 37565 37572 37576
subst 37564 37565 37559 37566 37577
= 37560 16
spec 26694 8 26695
refl 22989
law 37581
subst 37579 22988 37077 37580 37582
subst 37562 37080 37559 37578 37583
subst 37561 22989 37559 37584 37582
+ 133 16
+ 258 22864
= 37587 0
+ 8 29425
= 37589 11
refl 37462
law 37591
subst 37590 22988 37077 37580 37592
spec 12805 0 12806
spec 22942 8 37594
subst 37588 37462 37559 37593 37595
= 37553 11996
refl 22882
law 37598
subst 37597 11 16 20852 37599
subst 37554 37586 37559 37596 37600
subst 37554 37559 22989 37585 37601
subst 37555 22988 118 37558 37602
subst 37554 119 20 37136 37603
mp 37551 37552 37604
intro 37605
mp 14203 4470 37606
intro 37607
gen 37608
mp 122 4470 37609
intro 37610
dne 37611
mp 31441 4470 37612
intro 37613
gen 37614
mp 122 4470 37615
intro 37616
dne 37617
intro 37618
intro 37619
gen 37620
gen 37621
gen 37622
mp 132 37550 37623
intro 37624
= 23292 0
spec 112 1 4470
= 26736 0
subst 37628 8 0 4470 34360
mp 37626 37627 37629
intro 37630
intro 37631
gen 37632
gen 37633
mp 117 37625 37634
intro 37635
= 1570 199
spec 106 57 4470
= 0 9
subst 37639 199 295 23304 36879
subst 23290 295 199 37640 22764
mp 37637 37638 37641
intro 37642
gen 37643
mp 109 37636 37644
intro 37645
spec 101 0 4470
mp 6 37647 13870
intro 37648
gen 37649
mp 104 37646 37650
intro 37651
spec 96 1 4470
mp 3 37653 23296
intro 37654
gen 37655
mp 99 37652 37656
intro 37657
* 75 199
* 8 199
* 20 37660
= 37659 37661
imp 90 37662
all 37663
* 65 1
* 8 51
= 37665 37666
ind 90
* 75 1
= 37669 0
* 8 1
= 16058 76
= 0 37671
mul0 0
law 37674
refl 51
law 37676
subst 37673 51 1 37675 37677
refl 37671
law 37679
subst 37672 1 51 37678 37680
= 0 16058
mul0 8
law 37683
subst 37682 37671 1 37684 37680
subst 13839 37671 37666 37681 37685
mul0 65
law 37687
subst 37670 1 37666 37686 37688
mp 37667 37668 37689
* 412 9
= 37691 0
+ 88 75
* 412 8
+ 37694 412
= 37695 0
+ 89 75
+ 34988 412
= 37698 0
+ 65 8
* 20 37700
+ 75 20
* 118 37702
= 37703 317
* 20 9
= 0 37705
mulS 8 0
law 37707
refl 37660
law 37709
subst 37706 37660 37700 37708 37710
refl 37701
law 37712
subst 37704 37700 37660 37711 37713
= 0 37703
* 118 2179
+ 34988 317
= 37716 37717
spec 20815 65 20816
spec 37718 8 37719
subst 37715 37701 37697 37720 37713
subst 37699 37701 37661 37714 37721
= 37695 20803
refl 37693
law 37724
subst 37723 88 89 4470 37725
subst 37696 37697 37661 37722 37726
mulS 75 0
law 37728
subst 37692 37693 37661 37727 37729
intro 37730
gen 37731
mp 37664 37690 37732
gen 37733
gen 37734
mp 93 37658 37735
intro 37736
* 1578 8
= 37738 0
* 0 21
* 8 1578
= 37741 0
+ 12758 70
+ 16791 16839
= 37744 0
+ 76 70
+ 154 16839
= 37747 14570
spec 72 0 4470
spec 71 8 37749
refl 37746
law 37751
subst 37748 70 65 37750 37752
+ 0 16839
= 37744 37754
spec 71 20 37749
refl 37743
law 37757
subst 37755 12758 76 37756 37758
subst 37745 37746 83 37753 37759
* 8 119
+ 16791 65
= 37761 37762
spec 79 20 31989
spec 37763 8 37764
subst 37742 37743 83 37760 37765
* 1578 0
* 0 1578
= 37767 37768
spec 72 21 4470
spec 37769 0 37770
subst 37739 37740 83 37766 37771
gen 37772
gen 37773
gen 37774
mp 87 37737 37775
intro 37776
* 20 36903
* 20 199
+ 75 37779
= 37778 37780
imp 78 37781
all 37782
* 8 2
+ 65 37671
= 37784 37785
ind 78
* 20 23292
= 37788 0
= 75 0
+ 65 1
+ 75 1
= 37792 2179
refl 37791
law 37794
subst 37793 1 37671 37685 37795
= 0 37792
add0 65
law 37798
subst 37797 37791 65 37799 37795
subst 37790 37791 37785 37796 37800
= 37788 76
refl 37784
law 37803
subst 37802 2 0 23296 37804
subst 37789 65 37785 37801 37805
mp 37786 37787 37806
* 118 36917
= 37808 0
* 20 12
s 21
* 118 37811
= 37812 0
+ 74 20
* 118 21
+ 37815 118
= 37816 0
+ 77 20
+ 412 154
+ 37819 118
= 37820 0
+ 76 20
+ 75 37822
+ 154 118
+ 412 37824
= 37825 2031
* 118 9
= 0 37827
mulS 20 0
law 37829
refl 37779
law 37831
subst 37828 37779 37822 37830 37832
refl 37823
law 37834
subst 37826 37822 37779 37833 37835
+ 37819 0
+ 412 14570
= 37837 37838
+ 13933 0
+ 1209 11
= 37840 37841
all 37842
spec 26 75 4470
spec 37843 76 37844
spec 37839 20 37845
subst 37821 37823 37780 37836 37846
= 37816 23191
refl 37814
law 37849
subst 37848 74 77 4470 37850
subst 37817 37818 37780 37847 37851
mulS 20 11
law 37853
subst 37813 37814 37780 37852 37854
= 37808 317
addS 8 0
law 37857
refl 37778
law 37859
subst 37856 36903 12 37858 37860
subst 37809 37810 37780 37855 37861
intro 37862
gen 37863
mp 37783 37807 37864
gen 37865
gen 37866
mp 81 37777 37867
intro 37868
= 37660 35812
imp 71 37870
all 37871
= 51 54
ind 71
= 37671 0
= 0 13873
spec 55 0 4470
refl 54
law 37878
subst 37876 54 1 37877 37879
subst 37875 1 54 37880 37675
mp 37873 37874 37881
= 37705 0
= 37702 0
+ 70 8
* 9 20
= 0 37886
spec 68 0 4470
spec 67 8 37888
refl 35812
law 37890
subst 37887 35812 37885 37889 37891
= 37702 45
refl 37700
law 37894
subst 37893 65 70 4470 37895
subst 37884 37885 35812 37892 37896
subst 37883 37700 35812 37897 37708
intro 37898
gen 37899
mp 37872 37882 37900
gen 37901
mp 73 37869 37902
intro 37903
* 9 199
+ 37660 199
= 37905 37906
imp 67 37907
all 37908
+ 51 1
= 35930 37910
ind 67
= 35934 0
+ 37671 1
= 0 37914
add0 51
law 37916
refl 37910
law 37918
subst 37915 37910 51 37917 37919
subst 13839 51 37910 37920 37678
subst 37913 1 37910 37921 35938
mp 37911 37912 37922
* 174 9
= 37924 0
+ 14232 174
= 37926 0
+ 66 9
+ 75 8
+ 37929 174
= 37930 0
+ 66 8
s 37932
+ 37929 20
s 37934
= 37935 0
+ 37700 0
s 37937
+ 37702 8
s 37939
= 37940 0
+ 37700 199
+ 37702 9
= 37943 36905
refl 37942
law 37945
subst 37944 37700 37660 37711 37946
= 0 37943
addS 37700 0
law 37949
subst 37948 37942 37938 37950 37946
subst 37941 37942 37906 37947 37951
= 37935 199
+ 37929 0
+ 2179 8
= 37954 37955
+ 508 0
+ 2031 8
= 37957 37958
all 37959
spec 32 65 4470
spec 37960 0 37961
spec 37956 8 37962
refl 37933
law 37964
subst 37953 37932 37937 37963 37965
subst 37936 37938 37906 37952 37966
addS 66 8
law 37968
subst 37931 37933 37906 37967 37969
= 37926 36909
subst 37971 64 66 4470 36058
subst 37927 37928 37906 37970 37972
mulS 9 0
law 37974
subst 37925 36056 37906 37973 37975
intro 37976
gen 37977
mp 37909 37923 37978
gen 37979
mp 69 37904 37980
intro 37981
* 57 199
= 37983 199
imp 62 37984
all 37985
= 19604 1
ind 62
mul0 57
law 37989
mp 37987 37988 37990
* 57 9
= 37992 0
+ 61 57
+ 224 57
= 37995 0
+ 61 1
s 37997
+ 224 1
s 37999
= 38000 0
s 61
= 225 199
refl 38002
law 38004
subst 38003 61 0 4470 38005
= 38000 199
add0 61
law 38008
refl 37998
law 38010
subst 38007 37997 61 38009 38011
subst 38001 38002 199 38006 38012
addS 61 1
law 38014
subst 37996 37998 199 38013 38015
mulS 57 0
law 38017
subst 37993 37994 199 38016 38018
intro 38019
gen 38020
mp 37986 37991 38021
mp 63 37982 38022
intro 38023
= 31939 0
+ 51 0
+ 37671 8
= 38027 0
= 38027 16
refl 38026
law 38030
subst 38029 51 1 37675 38031
subst 38028 5 0 13870 38032
mulS 0 1
law 38034
subst 38025 38026 0 38033 38035
gen 38036
mp 60 38024 38037
intro 38038
* 1 199
= 38040 1
imp 55 38041
all 38042
* 1 1
= 38044 1
ind 55
mul0 1
law 38047
mp 38045 38046 38048
* 1 9
= 38050 0
+ 54 1
+ 13873 1
= 38053 0
add0 54
law 38055
subst 38054 54 1 4470 38056
mulS 1 0
law 38058
subst 38051 38052 1 38057 38059
intro 38060
gen 38061
mp 38043 38049 38062
mp 56 38039 38063
intro 38064
gen 37675
mp 53 38065 38066
intro 38067
= 119 28
imp 38069 15910
= 134 11
imp 38071 13953
all 38072
spec 43 20 4470
spec 38073 8 38074
spec 38070 0 38075
= 141 0
= 22925 0
spec 17 8 22763
subst 38078 16 11 38079 4470
subst 38077 45 11 38080 23194
mp 39 38076 38081
intro 38082
gen 38083
gen 38084
gen 38085
mp 50 38068 38086
intro 38087
+ 20 199
= 38089 36903
imp 38090 40
imp 41 38091
all 38092
= 23292 2
imp 38094 110
ind 41
subst 37628 2 0 23296 4470
subst 2253 23292 0 38097 36922
intro 38098
mp 38095 38096 38099
= 36960 12
inj 28 11
law 38102
+ 118 9
= 38104 0
subst 38105 36903 12 37858 4470
= 0 38104
addS 20 0
law 38108
refl 38089
law 38110
subst 38107 38089 36960 38109 38111
subst 36963 38089 12 38106 38112
mp 38101 38103 38113
mp 39 4470 38114
intro 38115
intro 38116
gen 38117
mp 38093 38100 38118
gen 38119
gen 38120
mp 44 38088 38121
intro 38122
+ 118 21
= 38124 0
+ 1578 8
= 38126 0
+ 22864 0
+ 23016 0
= 38129 22880
spec 12499 20 12500
spec 38130 0 38131
= 38126 16
spec 23192 8 23193
refl 22
law 38135
subst 38133 21 22864 38134 38136
subst 38127 38128 34 38132 38137
= 0 38126
+ 1578 0
= 38140 22879
spec 22991 8 22992
spec 38141 0 38142
subst 38139 22 23 38143 38136
subst 38125 22 34 38138 38144
gen 38145
gen 38146
gen 38147
mp 38 38123 38148
intro 38149
+ 20 16
+ 141 20
= 0 38152
spec 22991 0 22992
spec 12498 8 38154
refl 29
law 38156
subst 38153 29 38151 38155 38157
= 38124 119
refl 23
law 38160
subst 38159 11 16 20852 38161
subst 38125 38151 29 38158 38162
subst 38127 23 29 38163 38143
gen 38164
gen 38165
gen 38166
mp 33 38150 38167
intro 38168
+ 21 199
+ 20 36903
= 38170 38171
imp 24 38172
all 38173
+ 11 1
+ 8 2
= 38175 38176
ind 24
+ 21 1
= 38179 0
= 21 28
= 0 23292
refl 2
law 38183
subst 38182 2 0 23296 38184
refl 11
law 38186
subst 38181 0 2 38185 38187
add0 11
law 38189
subst 38180 11 38176 38188 38190
mp 38177 38178 38191
+ 1578 9
= 38193 0
s 22
s 38126
= 38196 0
s 23
s 38124
= 38199 0
+ 20 12
+ 118 37811
= 38202 119
= 0 36917
subst 38204 36903 12 37858 36933
refl 38201
law 38206
subst 38203 12 36903 38205 38207
= 0 38202
addS 20 11
law 38210
subst 38209 38201 38198 38211 38207
subst 38200 38201 38171 38208 38212
= 38196 199
refl 38195
law 38215
subst 38214 22 23 4470 38216
subst 38197 38198 38171 38213 38217
addS 21 0
law 38219
subst 38194 38195 38171 38218 38220
intro 38221
gen 38222
mp 38174 38192 38223
gen 38224
gen 38225
mp 27 38169 38226
intro 38227
= 36903 34331
imp 17 38229
all 38230
= 2 5
ind 17
+ 1 8
= 0 38234
refl 5
law 38236
subst 38235 5 0 13870 38237
subst 37626 0 5 38238 23296
mp 38232 38233 38239
= 37811 0
s 16
= 0 34334
spec 14 0 4470
spec 13 8 38244
subst 38243 34331 38242 38245 34380
= 37811 199
refl 12
law 38248
subst 38247 11 16 4470 38249
subst 38241 38242 34331 38246 38250
subst 36918 12 34331 38251 37858
intro 38252
gen 38253
mp 38231 38240 38254
gen 38255
mp 19 38228 38256
intro 38257
+ 9 199
s 36903
= 38259 38260
imp 13 38261
all 38262
+ 199 1
= 38264 23291
ind 13
+ 9 1
= 38267 0
subst 36856 0 2 38185 36879
add0 199
law 38270
subst 38268 199 23291 38269 38271
mp 38265 38266 38272
+ 174 9
= 38274 0
s 10
s 34337
= 38277 0
s 12
s 37811
= 38280 199
refl 38279
law 38282
subst 38281 12 36903 38205 38283
= 38277 199
refl 38276
law 38286
subst 38285 10 12 4470 38287
subst 38278 38279 38260 38284 38288
addS 9 0
law 38290
subst 38275 38276 38260 38289 38291
intro 38292
gen 38293
mp 38263 38273 38294
gen 38295
mp 15 38258 38296
intro 38297
+ 1 199
= 38299 199
imp 6 38300
all 38301
= 8693 1
ind 6
mp 38303 38304 8704
+ 1 9
= 38306 0
s 5
s 38234
= 38309 199
refl 38308
law 38311
subst 38310 5 0 4470 38312
addS 1 0
law 38314
subst 38307 38308 199 38313 38315
intro 38316
gen 38317
mp 38302 38305 38318
mp 7 38298 38319
intro 38320
gen 23296
mp 4 38321 38322"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))) → ((∀ n6 : Nat, (((((n0 * n3) * n4) + n6) = n5) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0)) → (((∃ n6 : Nat, (((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → ((n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))) → (∃ n6 : Nat, ((((n0 * n3) * n4) + n6) = n5))))))))))))))) :=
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
