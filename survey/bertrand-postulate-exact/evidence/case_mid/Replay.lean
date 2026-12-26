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
s 293
+ 294 21
= 295 29
imp 296 25
all 297
imp 298 25
s 294
s 300
s 301
s 302
s 303
s 304
= 143 305
imp 306 25
all 307
imp 308 25
* 23 50
* 310 86
+ 311 21
= 312 58
imp 313 25
all 314
imp 315 25
imp 309 316
imp 299 317
imp 264 318
imp 227 319
imp 172 320
imp 78 321
imp 47 322
imp 28 323
all 324
all 325
all 326
all 327
all 328
all 329"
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
= 175 753
imp 1189 95
all 1190
imp 1191 95
* 222 786
* 8 1193
s 1194
+ 1195 0
= 1196 264
imp 1197 95
all 1198
imp 1199 95
+ 269 1194
= 133 1201
imp 1202 95
all 1203
imp 1204 95
imp 1205 95
imp 1200 1206
imp 1207 95
imp 257 1208
imp 1192 1209
all 1210
all 1211
+ 626 0
* 852 8
s 1214
= 1213 1215
imp 1216 95
all 1217
imp 1218 95
* 0 1215
+ 1220 258
= 20 1221
imp 1222 95
all 1223
imp 1224 95
imp 1225 95
imp 1219 1226
imp 1227 95
imp 1228 95
imp 1212 1229
imp 1230 95
imp 1231 95
imp 238 1232
imp 1233 95
imp 1234 95
all 1235
imp 1236 95
imp 1237 95
all 1238
imp 1239 95
* 8 222
s 1241
+ 1242 0
= 1243 264
imp 1244 95
all 1245
imp 1246 95
+ 269 1241
= 133 1248
imp 1249 95
all 1250
imp 1251 95
imp 1252 95
imp 1247 1253
imp 1254 95
imp 257 1255
imp 746 1256
all 1257
all 1258
imp 1259 840
imp 1260 95
imp 1261 95
imp 238 1262
imp 1263 95
imp 1264 95
all 1265
imp 1266 95
imp 1267 95
all 1268
imp 1269 95
* 222 258
+ 1271 0
= 1272 8
imp 1273 95
all 1274
imp 1275 95
s 786
* 582 1277
= 175 1278
imp 1279 95
all 1280
imp 1281 95
imp 1282 1256
all 1283
all 1284
s 582
* 258 1286
s 1287
* 1288 8
s 1289
= 728 1290
imp 1291 95
all 1292
imp 1293 95
* 0 1290
+ 1295 118
= 20 1296
imp 1297 95
all 1298
imp 1299 95
imp 1300 95
imp 1294 1301
imp 1302 95
imp 1303 95
imp 1285 1304
imp 1305 95
imp 1306 95
imp 238 1307
imp 1308 95
imp 1309 95
all 1310
imp 1311 95
imp 1312 95
all 1313
imp 1314 95
+ 1118 0
= 1316 8
imp 1317 95
all 1318
imp 1319 95
imp 1320 95
imp 1315 1321
imp 1322 95
imp 1323 95
all 1324
imp 1325 95
imp 1276 1326
imp 1270 1327
imp 1240 1328
all 1329
all 1330
all 1331
all 1332
all 1333
+ 0 57
= 199 1335
all 1336
* 222 118
+ 1338 8
* 222 20
+ 1340 0
+ 1339 1341
+ 118 20
* 222 1343
+ 1344 11
= 1342 1345
all 1346
all 1347
all 1348
all 1349
* 222 0
+ 1351 222
* 222 1335
+ 1353 1
= 1352 1354
all 1355
+ 57 57
* 222 57
+ 1358 1
= 1357 1359
= 222 1359
* 222 8
+ 1362 0
* 20 1363
* 222 75
+ 1365 76
= 1364 1366
all 1367
all 1368
all 1369
* 1359 1359
* 222 1359
+ 1372 1
= 1371 1373
* 1359 1373
* 222 1373
+ 1376 1
= 1375 1377
* 1359 1377
* 222 1377
+ 1380 1
= 1379 1381
* 1359 1381
* 222 1381
+ 1384 1
= 1383 1385
* 1359 1385
* 222 1385
+ 1388 1
= 1387 1389
* 1359 1389
* 222 1389
+ 1392 1
= 1391 1393
* 1359 1393
* 222 1393
+ 1396 1
= 1395 1397
* 1359 1397
* 222 1397
+ 1400 1
= 1399 1401
* 1359 1401
* 222 1401
+ 1404 1
= 1403 1405
* 1359 1405
* 222 1405
+ 1408 1
= 1407 1409
+ 1373 57
+ 1372 57
= 1411 1412
+ 1377 1359
* 222 1412
+ 1415 1
= 1414 1416
* 1359 1412
= 1418 1416
+ 1416 57
+ 1415 57
= 1420 1421
+ 1359 57
+ 1358 57
= 1423 1424
s 222
= 1426 1424
+ 1424 57
= 1428 1373
s 1426
= 1430 1373
s 1430
= 1432 1412
+ 1412 57
* 222 1424
+ 1435 1
= 1434 1436
s 1432
= 1438 1436
+ 1436 57
+ 1435 57
= 1440 1441
s 1438
= 1443 1441
+ 1441 57
= 1445 1377
s 1443
= 1447 1377
+ 1377 57
+ 1376 57
= 1449 1450
s 1447
= 1452 1450
+ 1450 57
= 1454 1416
s 1452
= 1456 1416
s 1456
= 1458 1421
* 1405 1359
= 1460 1409
* 1401 1359
= 1462 1405
* 1397 1359
= 1464 1401
+ 1373 1359
= 1466 1436
* 1359 1424
= 1468 1436
* 1393 1359
= 1470 1397
* 1389 1359
= 1472 1393
* 1385 1359
= 1474 1389
* 1381 1359
= 1476 1385
* 1377 1359
= 1478 1381
* 1373 1359
= 1480 1377
* 57 1359
= 1482 1359
+ 403 0
= 1484 20
imp 1485 95
all 1486
imp 1487 95
* 9 9
= 175 1489
imp 1490 95
all 1491
imp 1492 95
imp 1493 95
imp 1488 1494
imp 1495 95
imp 1496 1493
all 1497
all 1498
+ 1421 57
* 222 1436
+ 1501 1
= 1500 1502
s 1458
= 1504 1502
+ 1502 57
+ 1501 57
= 1506 1507
s 1504
= 1509 1507
+ 1507 57
* 222 1441
+ 1512 1
= 1511 1513
s 1509
= 1515 1513
+ 1513 57
+ 1512 57
= 1517 1518
s 1515
= 1520 1518
+ 1518 57
= 1522 1381
s 1520
= 1524 1381
+ 1381 57
+ 1380 57
= 1526 1527
s 1524
= 1529 1527
+ 1527 57
* 222 1450
+ 1532 1
= 1531 1533
s 1529
= 1535 1533
+ 1533 57
+ 1532 57
= 1537 1538
s 1535
= 1540 1538
+ 1538 57
* 222 1416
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
* 222 1421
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
* 222 1502
+ 1565 1
= 1564 1566
s 1562
= 1568 1566
+ 1566 57
+ 1565 57
= 1570 1571
s 1568
= 1573 1571
+ 1571 57
* 222 1507
+ 1576 1
= 1575 1577
s 1573
= 1579 1577
+ 1577 57
+ 1576 57
= 1581 1582
s 1579
= 1584 1582
+ 1582 57
* 222 1513
+ 1587 1
= 1586 1588
s 1584
= 1590 1588
+ 1588 57
+ 1587 57
= 1592 1593
s 1590
= 1595 1593
+ 1593 57
* 222 1518
+ 1598 1
= 1597 1599
s 1595
= 1601 1599
+ 1599 57
+ 1598 57
= 1603 1604
s 1601
= 1606 1604
+ 1604 57
= 1608 1385
s 1606
= 1610 1385
+ 1385 57
+ 1384 57
= 1612 1613
s 1610
= 1615 1613
+ 1613 57
* 222 1527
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
* 222 1533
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
* 222 1538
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
* 222 1544
+ 1651 1
= 1650 1652
s 1648
= 1654 1652
* 1652 1359
* 222 1652
+ 1657 1
= 1656 1658
+ 1416 1359
= 1660 1502
+ 1544 1412
= 1662 1571
+ 1652 1416
* 222 1571
+ 1665 1
= 1664 1666
+ 1658 1544
* 222 1666
+ 1669 1
= 1668 1670
* 222 1658
+ 1672 1
+ 1673 1652
* 222 1670
+ 1675 1
= 1674 1676
* 1652 1412
= 1678 1676
* 1652 1416
* 222 1676
+ 1681 1
= 1680 1682
* 1652 1544
* 222 1682
+ 1685 1
= 1684 1686
* 1652 1652
* 222 1686
+ 1689 1
= 1688 1690
+ 1502 1359
= 1692 1513
* 1359 1441
= 1694 1513
* 1359 1513
= 1696 1588
* 1359 1588
* 222 1588
+ 1699 1
= 1698 1700
* 1359 1700
* 222 1700
+ 1703 1
= 1702 1704
* 1359 1704
* 222 1704
+ 1707 1
= 1706 1708
* 1359 1708
* 222 1708
+ 1711 1
= 1710 1712
+ 1502 1424
= 1714 1518
+ 1571 1441
= 1716 1385
+ 1666 1513
= 1718 1389
+ 1670 1588
= 1720 1393
+ 1676 1700
= 1722 1397
+ 1682 1704
= 1724 1401
+ 1686 1708
= 1726 1405
+ 1690 1712
= 1728 1409
= 76 8
imp 1730 95
all 1731
imp 1732 95
imp 198 114
imp 1733 1734
all 1735
all 1736
imp 993 1169
imp 1738 95
imp 1739 95
imp 238 1740
imp 1741 95
imp 1742 95
all 1743
imp 1744 95
imp 1745 95
all 1746
imp 1747 95
imp 1020 110
imp 1748 1749
all 1750
all 1751
all 1752
all 1753
imp 1192 1048
all 1755
all 1756
= 625 1215
imp 1758 95
all 1759
imp 1760 95
+ 1220 133
= 20 1762
imp 1763 95
all 1764
imp 1765 95
imp 1766 95
imp 1761 1767
imp 1768 95
imp 1769 95
imp 1757 1770
imp 1771 95
imp 1772 95
imp 238 1773
imp 1774 95
imp 1775 95
all 1776
imp 1777 95
imp 1778 95
all 1779
imp 1780 95
imp 1156 1009
imp 1782 95
imp 1783 95
imp 238 1784
imp 1785 95
imp 1786 95
all 1787
imp 1788 95
imp 1789 95
all 1790
imp 1791 95
imp 1792 1733
imp 1781 1793
imp 138 1794
all 1795
all 1796
all 1797
all 1798
all 1799
imp 851 308
all 1801
all 1802
imp 308 1803
all 1804
= 295 258
imp 1806 95
all 1807
imp 1808 95
imp 1792 114
imp 1781 1810
imp 138 1811
imp 1809 1812
all 1813
all 1814
all 1815
all 1816
all 1817
imp 192 95
imp 1819 210
all 1820
all 1821
= 625 118
imp 1823 95
all 1824
imp 1825 95
s 152
+ 1827 0
= 1828 154
imp 1829 95
all 1830
imp 1831 95
imp 114 1832
imp 304 1833
imp 1826 1834
all 1835
all 1836
all 1837
all 1838
+ 412 0
= 1840 154
imp 1841 95
all 1842
imp 1843 95
imp 1844 114
imp 556 1845
all 1846
all 1847
all 1848
+ 75 0
= 1850 118
imp 1851 95
imp 486 1852
imp 1853 95
imp 1854 95
all 1855
imp 1856 95
imp 1857 95
all 1858
imp 1859 95
imp 308 1860
all 1861
all 1862
= 20 1
= 0 118
imp 1864 1865
+ 317 8
= 1867 133
imp 1868 95
all 1869
imp 1870 95
imp 1871 95
imp 486 1872
imp 1873 95
imp 556 1874
imp 1875 95
imp 1866 1876
imp 1877 95
imp 1854 1878
all 1879
all 1880
all 1881
all 1882
= 8 1
= 0 20
imp 1884 1885
+ 76 8
= 1887 118
imp 1888 95
all 1889
imp 1890 95
imp 1891 95
imp 442 1892
imp 1893 95
imp 304 1894
imp 1895 95
imp 1886 1896
imp 1897 95
imp 1898 95
all 1899
imp 1900 95
all 1901
all 1902
= 728 258
imp 1904 95
all 1905
imp 1906 95
* 133 118
+ 1908 20
= 1909 258
imp 1910 95
imp 1907 1911
imp 1912 95
= 10 258
imp 1914 95
all 1915
imp 1916 95
* 133 8
+ 1918 0
= 1919 258
imp 1920 95
imp 1917 1921
imp 1922 95
= 118 8
= 20 0
imp 1925 95
imp 1924 1926
imp 1927 95
imp 1923 1928
imp 1913 1929
all 1930
all 1931
all 1932
all 1933
all 1934
all 1935
imp 1864 1884
= 10 133
imp 1938 95
all 1939
imp 1940 95
= 1840 133
imp 1942 95
imp 1941 1943
imp 1944 95
imp 1945 95
all 1946
imp 1947 95
imp 556 1948
imp 1949 95
imp 1937 1950
imp 1951 95
imp 1878 1854
imp 1952 1953
imp 556 1954
all 1955
all 1956
all 1957
all 1958
imp 1878 1851
imp 1952 1960
all 1961
all 1962
all 1963
all 1964
imp 1884 197
imp 304 1857
imp 1967 95
imp 1966 1968
imp 1969 95
all 1852
imp 1971 95
imp 1970 1972
all 1973
all 1974
all 1975
= 1426 1
= 133 1
imp 1977 1978
= 295 1426
imp 1980 95
all 1981
imp 1982 95
= 10 1426
imp 1984 95
all 1985
imp 1986 95
* 1426 258
+ 1988 0
* 222 753
= 1989 1990
imp 1991 95
imp 1987 1992
imp 1993 95
imp 1994 95
all 1995
imp 1996 95
imp 1983 1997
imp 1998 95
imp 1979 1999
imp 2000 95
= 175 786
imp 2002 95
all 2003
imp 2004 95
* 8 1430
s 2006
+ 2007 0
= 2008 264
imp 2009 95
all 2010
imp 2011 95
+ 269 2006
= 133 2013
imp 2014 95
all 2015
imp 2016 95
imp 2017 95
imp 2012 2018
imp 2019 95
imp 257 2020
imp 2005 2021
all 2022
all 2023
+ 852 0
* 1286 8
s 2026
= 2025 2027
imp 2028 95
all 2029
imp 2030 95
* 0 2027
+ 2032 575
= 20 2033
imp 2034 95
all 2035
imp 2036 95
imp 2037 95
imp 2031 2038
imp 2039 95
imp 2040 95
imp 2024 2041
imp 2042 95
imp 2043 95
imp 238 2044
imp 2045 95
imp 2046 95
all 2047
imp 2048 95
imp 2049 95
all 2050
imp 2051 95
v n12
= 175 2053
imp 2054 95
all 2055
imp 2056 95
imp 2057 2021
all 2058
all 2059
v n10
s 2061
* 2062 8
s 2063
= 1213 2064
imp 2065 95
all 2066
imp 2067 95
* 0 2064
+ 2069 258
= 20 2070
imp 2071 95
all 2072
imp 2073 95
imp 2074 95
imp 2068 2075
imp 2076 95
imp 2077 95
imp 2060 2078
imp 2079 95
imp 2080 95
imp 238 2081
imp 2082 95
imp 2083 95
all 2084
imp 2085 95
imp 2086 95
all 2087
imp 2088 95
+ 1110 0
= 2090 8
imp 2091 95
all 2092
imp 2093 95
* 1426 20
+ 2095 0
= 2096 1990
imp 2097 95
all 2098
imp 2099 95
* 1110 133
+ 2101 0
= 2102 118
imp 2103 95
all 2104
imp 2105 95
imp 2100 2106
imp 2094 2107
imp 1270 2108
imp 2089 2109
imp 2052 2110
imp 2001 2111
all 2112
all 2113
all 2114
all 2115
all 2116
all 2117
all 2118
all 2119
* 1424 1359
= 2121 1436
* 1424 1412
= 2123 1518
+ 1599 1424
= 2125 1613
* 1424 1421
= 2127 1613
* 8 199
+ 65 8
= 2129 2130
all 2131
all 2132
imp 1496 1488
all 2134
all 2135
* 1458 2062
= 175 2137
imp 2138 95
all 2139
imp 2140 95
imp 2141 1256
all 2142
all 2143
s 753
* 1458 2145
s 2146
* 2147 8
s 2148
= 728 2149
imp 2150 95
all 2151
imp 2152 95
* 0 2149
+ 2154 118
= 20 2155
imp 2156 95
all 2157
imp 2158 95
imp 2159 95
imp 2153 2160
imp 2161 95
imp 2162 95
imp 2144 2163
imp 2164 95
imp 2165 95
imp 238 2166
imp 2167 95
imp 2168 95
all 2169
imp 2170 95
imp 2171 95
all 2172
imp 2173 95
* 582 133
+ 2175 0
= 2176 8
imp 2177 95
all 2178
imp 2179 95
imp 2180 95
imp 2174 2181
imp 2182 95
imp 2183 95
all 2184
* 222 575
+ 2186 0
= 2187 1409
imp 2188 95
all 2189
imp 2190 95
= 175 1458
imp 2192 95
all 2193
imp 2194 95
imp 2195 1256
all 2196
all 2197
s 1409
+ 2199 0
* 1504 8
s 2201
= 2200 2202
imp 2203 95
all 2204
imp 2205 95
* 0 2202
+ 2207 1409
= 20 2208
imp 2209 95
all 2210
imp 2211 95
imp 2212 95
imp 2206 2213
imp 2214 95
imp 2215 95
imp 2198 2216
imp 2217 95
imp 2218 95
imp 238 2219
imp 2220 95
imp 2221 95
all 2222
imp 2223 95
imp 2224 95
all 2225
imp 2226 95
* 222 2061
* 8 2228
s 2229
+ 2230 0
= 2231 264
imp 2232 95
all 2233
imp 2234 95
+ 269 2229
= 133 2236
imp 2237 95
all 2238
imp 2239 95
imp 2240 95
imp 2235 2241
imp 2242 95
imp 257 2243
imp 2005 2244
all 2245
all 2246
= 1213 2027
imp 2248 95
all 2249
imp 2250 95
+ 2032 258
= 20 2252
imp 2253 95
all 2254
imp 2255 95
imp 2256 95
imp 2251 2257
imp 2258 95
imp 2259 95
imp 2247 2260
imp 2261 95
imp 2262 95
imp 238 2263
imp 2264 95
imp 2265 95
all 2266
imp 2267 95
imp 2268 95
all 2269
imp 2270 95
= 175 2061
imp 2272 95
all 2273
imp 2274 95
v n11
* 222 2276
* 8 2277
s 2278
+ 2279 0
= 2280 264
imp 2281 95
all 2282
imp 2283 95
+ 269 2278
= 133 2285
imp 2286 95
all 2287
imp 2288 95
imp 2289 95
imp 2284 2290
imp 2291 95
imp 257 2292
imp 2275 2293
all 2294
all 2295
* 2145 8
s 2297
= 2025 2298
imp 2299 95
all 2300
imp 2301 95
* 0 2298
+ 2303 575
= 20 2304
imp 2305 95
all 2306
imp 2307 95
imp 2308 95
imp 2302 2309
imp 2310 95
imp 2311 95
imp 2296 2312
imp 2313 95
imp 2314 95
imp 238 2315
imp 2316 95
imp 2317 95
all 2318
imp 2319 95
imp 2320 95
all 2321
imp 2322 95
= 728 2202
imp 2324 95
all 2325
imp 2326 95
+ 2207 118
= 20 2328
imp 2329 95
all 2330
imp 2331 95
imp 2332 95
imp 2327 2333
imp 2334 95
imp 2335 95
imp 2198 2336
imp 2337 95
imp 2338 95
imp 238 2339
imp 2340 95
imp 2341 95
all 2342
imp 2343 95
imp 2344 95
all 2345
imp 2346 95
* 222 582
+ 2348 0
= 2349 8
imp 2350 95
all 2351
imp 2352 95
s 2276
* 1458 2354
= 175 2355
imp 2356 95
all 2357
imp 2358 95
imp 2359 1256
all 2360
all 2361
* 1458 1277
s 2363
* 2364 8
s 2365
= 728 2366
imp 2367 95
all 2368
imp 2369 95
* 0 2366
+ 2371 118
= 20 2372
imp 2373 95
all 2374
imp 2375 95
imp 2376 95
imp 2370 2377
imp 2378 95
imp 2379 95
imp 2362 2380
imp 2381 95
imp 2382 95
imp 238 2383
imp 2384 95
imp 2385 95
all 2386
imp 2387 95
imp 2388 95
all 2389
imp 2390 95
* 753 258
+ 2392 0
= 2393 8
imp 2394 95
all 2395
imp 2396 95
imp 2397 95
imp 2391 2398
imp 2399 95
imp 2400 95
all 2401
imp 2402 95
imp 2353 2403
imp 2347 2404
imp 2323 2405
= 175 2276
imp 2407 95
all 2408
imp 2409 95
* 222 2053
* 8 2411
s 2412
+ 2413 0
= 2414 264
imp 2415 95
all 2416
imp 2417 95
+ 269 2412
= 133 2419
imp 2420 95
all 2421
imp 2422 95
imp 2423 95
imp 2418 2424
imp 2425 95
imp 257 2426
imp 2410 2427
all 2428
all 2429
+ 1286 0
* 1277 8
s 2432
= 2431 2433
imp 2434 95
all 2435
imp 2436 95
* 0 2433
+ 2438 582
= 20 2439
imp 2440 95
all 2441
imp 2442 95
imp 2443 95
imp 2437 2444
imp 2445 95
imp 2446 95
imp 2430 2447
imp 2448 95
imp 2449 95
imp 238 2450
imp 2451 95
imp 2452 95
all 2453
imp 2454 95
imp 2455 95
all 2456
imp 2457 95
+ 1990 0
= 2459 8
imp 2460 95
all 2461
imp 2462 95
s 2053
* 582 2464
= 175 2465
imp 2466 95
all 2467
imp 2468 95
imp 2469 1256
all 2470
all 2471
* 258 2062
s 2473
* 2474 8
s 2475
= 728 2476
imp 2477 95
all 2478
imp 2479 95
* 0 2476
+ 2481 118
= 20 2482
imp 2483 95
all 2484
imp 2485 95
imp 2486 95
imp 2480 2487
imp 2488 95
imp 2489 95
imp 2472 2490
imp 2491 95
imp 2492 95
imp 238 2493
imp 2494 95
imp 2495 95
all 2496
imp 2497 95
imp 2498 95
all 2499
imp 2500 95
* 786 575
+ 2502 0
= 2503 8
imp 2504 95
all 2505
imp 2506 95
imp 2507 95
imp 2501 2508
imp 2509 95
imp 2510 95
all 2511
imp 2512 95
imp 2463 2513
imp 1270 2514
imp 2458 2515
all 2516
v n13
* 222 2518
* 8 2519
s 2520
+ 2521 0
= 2522 264
imp 2523 95
all 2524
imp 2525 95
+ 269 2520
= 133 2527
imp 2528 95
all 2529
imp 2530 95
imp 2531 95
imp 2526 2532
imp 2533 95
imp 257 2534
imp 2057 2535
all 2536
all 2537
imp 2538 2078
imp 2539 95
imp 2540 95
imp 238 2541
imp 2542 95
imp 2543 95
all 2544
imp 2545 95
imp 2546 95
all 2547
imp 2548 95
+ 1193 0
= 2550 8
imp 2551 95
all 2552
imp 2553 95
s 2518
* 582 2555
= 175 2556
imp 2557 95
all 2558
imp 2559 95
imp 2560 1256
all 2561
all 2562
* 258 2354
s 2564
* 2565 8
s 2566
= 728 2567
imp 2568 95
all 2569
imp 2570 95
* 0 2567
+ 2572 118
= 20 2573
imp 2574 95
all 2575
imp 2576 95
imp 2577 95
imp 2571 2578
imp 2579 95
imp 2580 95
imp 2563 2581
imp 2582 95
imp 2583 95
imp 238 2584
imp 2585 95
imp 2586 95
all 2587
imp 2588 95
imp 2589 95
all 2590
imp 2591 95
* 2061 133
+ 2593 0
= 2594 8
imp 2595 95
all 2596
imp 2597 95
imp 2598 95
imp 2592 2599
imp 2600 95
imp 2601 95
all 2602
imp 2603 95
imp 2554 2604
imp 1270 2605
imp 2549 2606
all 2607
all 2608
v n14
* 222 2610
* 8 2611
s 2612
+ 2613 0
= 2614 264
imp 2615 95
all 2616
imp 2617 95
+ 269 2612
= 133 2619
imp 2620 95
all 2621
imp 2622 95
imp 2623 95
imp 2618 2624
imp 2625 95
imp 257 2626
imp 1192 2627
all 2628
all 2629
imp 2630 1229
imp 2631 95
imp 2632 95
imp 238 2633
imp 2634 95
imp 2635 95
all 2636
imp 2637 95
imp 2638 95
all 2639
imp 2640 95
+ 2228 0
= 2642 8
imp 2643 95
all 2644
imp 2645 95
* 2276 133
+ 2647 0
= 2648 8
imp 2649 95
all 2650
imp 2651 95
imp 2652 95
imp 1315 2653
imp 2654 95
imp 2655 95
all 2656
imp 2657 95
imp 2646 2658
imp 1270 2659
imp 2641 2660
all 2661
all 2662
all 2663
hyp
spec 1333 258 2665
spec 2664 133 2666
spec 2609 20 2667
spec 2517 1458 2668
spec 2406 1409 2669
mp 2271 2670 2665
= 1409 0
= 0 1409
+ 1409 1
spec 3 1409 2665
+ 1409 0
= 2674 2676
refl 1
law 2678
refl 2674
law 2680
subst 2677 1 1 2679 2681
= 1409 2
= 1408 0
* 1359 0
= 1407 2685
= 1405 0
+ 1405 1
spec 3 1405 2665
+ 1405 0
= 2688 2690
refl 2688
law 2692
subst 2691 1 1 2679 2693
= 1405 2
= 1404 0
= 1403 2685
= 1401 0
+ 1401 1
spec 3 1401 2665
+ 1401 0
= 2699 2701
refl 2699
law 2703
subst 2702 1 1 2679 2704
= 1401 2
= 1400 0
= 1399 2685
= 1397 0
+ 1397 1
spec 3 1397 2665
+ 1397 0
= 2710 2712
refl 2710
law 2714
subst 2713 1 1 2679 2715
= 1397 2
= 1396 0
= 1395 2685
= 1393 0
+ 1393 1
spec 3 1393 2665
+ 1393 0
= 2721 2723
refl 2721
law 2725
subst 2724 1 1 2679 2726
= 1393 2
= 1392 0
= 1391 2685
= 1389 0
+ 1389 1
spec 3 1389 2665
+ 1389 0
= 2732 2734
refl 2732
law 2736
subst 2735 1 1 2679 2737
= 1389 2
= 1388 0
= 1387 2685
= 1385 0
+ 1385 1
spec 3 1385 2665
+ 1385 0
= 2743 2745
refl 2743
law 2747
subst 2746 1 1 2679 2748
= 1385 2
= 1384 0
= 1383 2685
= 1381 0
+ 1381 1
spec 3 1381 2665
+ 1381 0
= 2754 2756
refl 2754
law 2758
subst 2757 1 1 2679 2759
= 1381 2
= 1380 0
= 1379 2685
= 1377 0
+ 1377 1
spec 3 1377 2665
+ 1377 0
= 2765 2767
refl 2765
law 2769
subst 2768 1 1 2679 2770
= 1377 2
= 1376 0
= 1375 2685
= 1373 0
+ 1373 1
spec 3 1373 2665
+ 1373 0
= 2776 2778
refl 2776
law 2780
subst 2779 1 1 2679 2781
= 1373 2
= 1372 0
= 1371 2685
= 1359 0
+ 1359 1
spec 3 1359 2665
+ 1359 0
= 2787 2789
refl 2787
law 2791
subst 2790 1 1 2679 2792
= 1359 2
= 1358 0
* 1359 57
spec 59 1359 2665
= 2796 2685
refl 57
law 2799
refl 2796
law 2801
subst 2798 57 57 2800 2802
= 1358 58
refl 1358
law 2805
subst 2804 222 1359 2665 2806
subst 2795 2796 2796 2803 2807
subst 2795 2796 1359 2797 2808
refl 1359
law 2810
subst 2794 1358 1359 2809 2811
subst 2786 2787 2787 2793 2812
subst 2786 2787 1359 2788 2813
refl 1371
law 2815
subst 2785 1359 1359 2814 2816
* 0 1359
= 1372 2818
refl 1372
law 2820
subst 2819 222 1359 2665 2821
subst 2784 1371 1371 2817 2822
subst 2784 1371 1373 2665 2823
refl 1373
law 2825
subst 2783 1372 1373 2824 2826
subst 2775 2776 2776 2782 2827
subst 2775 2776 1373 2777 2828
refl 1375
law 2830
subst 2774 1373 1373 2829 2831
* 0 1373
= 1376 2833
refl 1376
law 2835
subst 2834 222 1359 2665 2836
subst 2773 1375 1375 2832 2837
subst 2773 1375 1377 2665 2838
refl 1377
law 2840
subst 2772 1376 1377 2839 2841
subst 2764 2765 2765 2771 2842
subst 2764 2765 1377 2766 2843
refl 1379
law 2845
subst 2763 1377 1377 2844 2846
* 0 1377
= 1380 2848
refl 1380
law 2850
subst 2849 222 1359 2665 2851
subst 2762 1379 1379 2847 2852
subst 2762 1379 1381 2665 2853
refl 1381
law 2855
subst 2761 1380 1381 2854 2856
subst 2753 2754 2754 2760 2857
subst 2753 2754 1381 2755 2858
refl 1383
law 2860
subst 2752 1381 1381 2859 2861
* 0 1381
= 1384 2863
refl 1384
law 2865
subst 2864 222 1359 2665 2866
subst 2751 1383 1383 2862 2867
subst 2751 1383 1385 2665 2868
refl 1385
law 2870
subst 2750 1384 1385 2869 2871
subst 2742 2743 2743 2749 2872
subst 2742 2743 1385 2744 2873
refl 1387
law 2875
subst 2741 1385 1385 2874 2876
* 0 1385
= 1388 2878
refl 1388
law 2880
subst 2879 222 1359 2665 2881
subst 2740 1387 1387 2877 2882
subst 2740 1387 1389 2665 2883
refl 1389
law 2885
subst 2739 1388 1389 2884 2886
subst 2731 2732 2732 2738 2887
subst 2731 2732 1389 2733 2888
refl 1391
law 2890
subst 2730 1389 1389 2889 2891
* 0 1389
= 1392 2893
refl 1392
law 2895
subst 2894 222 1359 2665 2896
subst 2729 1391 1391 2892 2897
subst 2729 1391 1393 2665 2898
refl 1393
law 2900
subst 2728 1392 1393 2899 2901
subst 2720 2721 2721 2727 2902
subst 2720 2721 1393 2722 2903
refl 1395
law 2905
subst 2719 1393 1393 2904 2906
* 0 1393
= 1396 2908
refl 1396
law 2910
subst 2909 222 1359 2665 2911
subst 2718 1395 1395 2907 2912
subst 2718 1395 1397 2665 2913
refl 1397
law 2915
subst 2717 1396 1397 2914 2916
subst 2709 2710 2710 2716 2917
subst 2709 2710 1397 2711 2918
refl 1399
law 2920
subst 2708 1397 1397 2919 2921
* 0 1397
= 1400 2923
refl 1400
law 2925
subst 2924 222 1359 2665 2926
subst 2707 1399 1399 2922 2927
subst 2707 1399 1401 2665 2928
refl 1401
law 2930
subst 2706 1400 1401 2929 2931
subst 2698 2699 2699 2705 2932
subst 2698 2699 1401 2700 2933
refl 1403
law 2935
subst 2697 1401 1401 2934 2936
* 0 1401
= 1404 2938
refl 1404
law 2940
subst 2939 222 1359 2665 2941
subst 2696 1403 1403 2937 2942
subst 2696 1403 1405 2665 2943
refl 1405
law 2945
subst 2695 1404 1405 2944 2946
subst 2687 2688 2688 2694 2947
subst 2687 2688 1405 2689 2948
refl 1407
law 2950
subst 2686 1405 1405 2949 2951
* 0 1405
= 1408 2953
refl 1408
law 2955
subst 2954 222 1359 2665 2956
subst 2684 1407 1407 2952 2957
subst 2684 1407 1409 2665 2958
refl 1409
law 2960
subst 2683 1408 1409 2959 2961
subst 2672 2674 2674 2682 2962
subst 2672 2674 1409 2675 2963
subst 2673 1409 1409 2964 2961
subst 2672 1409 1409 2965 2964
imp 574 1256
all 2967
all 2968
* 362 8
s 2970
= 2200 2971
imp 2972 95
all 2973
imp 2974 95
* 0 2971
+ 2976 1409
= 20 2977
imp 2978 95
all 2979
imp 2980 95
imp 2981 95
imp 2975 2982
imp 2983 95
imp 2984 95
imp 2969 2985
imp 2986 95
imp 2987 95
imp 238 2988
imp 2989 95
imp 2990 95
all 2991
imp 2992 95
imp 2993 95
all 2994
imp 2995 95
= 1421 0
= 0 1458
refl 1458
law 2999
subst 2998 1458 1421 2665 3000
+ 1416 0
= 1420 3002
refl 1420
law 3004
subst 3003 57 57 2800 3005
= 1421 1335
= 1415 0
= 1418 2685
= 1412 0
= 1411 2778
refl 1411
law 3012
subst 3011 57 57 2800 3013
= 1412 1335
refl 1412
law 3016
subst 3015 1372 1373 2824 3017
subst 3010 1411 1411 3014 3018
subst 3010 1411 1412 2665 3019
refl 1418
law 3021
subst 3009 1412 1412 3020 3022
* 0 1412
= 1415 3024
refl 1415
law 3026
subst 3025 222 1359 2665 3027
subst 3008 1418 1418 3023 3028
subst 3008 1418 1416 2665 3029
refl 1421
law 3031
subst 3007 1415 1416 3030 3032
subst 2997 1420 1420 3006 3033
subst 2997 1420 1421 2665 3034
subst 2997 1421 1458 3001 3035
= 175 1421
imp 3037 95
all 3038
imp 3039 95
imp 3040 278
all 3041
all 3042
s 1421
* 3044 8
s 3045
= 2200 3046
imp 3047 95
all 3048
imp 3049 95
* 0 3046
+ 3051 1409
= 20 3052
imp 3053 95
all 3054
imp 3055 95
imp 3056 95
imp 3050 3057
imp 3058 95
imp 3059 95
imp 3043 3060
imp 3061 95
imp 3062 95
imp 238 3063
imp 3064 95
imp 3065 95
all 3066
imp 3067 95
imp 3068 95
all 3069
imp 3070 95
= 0 222
refl 222
law 3073
subst 3072 222 1359 2665 3074
subst 2786 1359 222 3075 2814
* 8 1359
s 3077
+ 3078 0
= 3079 264
imp 3080 95
all 3081
imp 3082 95
+ 269 3077
= 133 3084
imp 3085 95
all 3086
imp 3087 95
imp 3088 95
imp 3083 3089
imp 3090 95
imp 257 3091
imp 574 3092
all 3093
all 3094
imp 3095 2985
imp 3096 95
imp 3097 95
imp 238 3098
imp 3099 95
imp 3100 95
all 3101
imp 3102 95
imp 3103 95
all 3104
imp 3105 95
s 1416
= 3107 0
= 0 1421
subst 3109 1421 1421 3035 3032
spec 1336 1416 2665
subst 3108 1420 1421 2665 3111
= 3107 199
= 1416 0
+ 1416 1
spec 3 1416 2665
= 3115 3002
refl 3115
law 3118
subst 3117 1 1 2679 3119
= 1416 2
refl 1416
law 3122
subst 3121 1415 1416 3030 3123
subst 3114 3115 3115 3120 3124
subst 3114 3115 1416 3116 3125
refl 3107
law 3127
subst 3113 1416 1416 3126 3128
subst 3108 3107 1421 3112 3129
subst 3108 1421 1421 3110 3130
= 175 3107
imp 3132 95
all 3133
imp 3134 95
imp 3135 3092
all 3136
all 3137
s 3107
* 3139 8
s 3140
= 728 3141
imp 3142 95
all 3143
imp 3144 95
* 0 3141
+ 3146 118
= 20 3147
imp 3148 95
all 3149
imp 3150 95
imp 3151 95
imp 3145 3152
imp 3153 95
imp 3154 95
imp 3138 3155
imp 3156 95
imp 3157 95
imp 238 3158
imp 3159 95
imp 3160 95
all 3161
imp 3162 95
imp 3163 95
all 3164
imp 3165 95
= 1460 0
* 1405 0
= 1460 3168
refl 1460
law 3170
subst 3169 1359 1359 2814 3171
= 1460 2818
subst 3173 1405 1405 2949 3171
subst 3167 1460 1460 3172 3174
subst 3167 1460 1409 2665 3175
subst 3167 1409 1409 2965 3176
= 175 1416
imp 3178 95
all 3179
imp 3180 95
imp 3181 3092
all 3182
all 3183
s 1405
+ 3185 0
* 3107 8
s 3187
= 3186 3188
imp 3189 95
all 3190
imp 3191 95
* 0 3188
+ 3193 1405
= 20 3194
imp 3195 95
all 3196
imp 3197 95
imp 3198 95
imp 3192 3199
imp 3200 95
imp 3201 95
imp 3184 3202
imp 3203 95
imp 3204 95
imp 238 3205
imp 3206 95
imp 3207 95
all 3208
imp 3209 95
imp 3210 95
all 3211
imp 3212 95
= 728 3188
imp 3214 95
all 3215
imp 3216 95
+ 3193 118
= 20 3218
imp 3219 95
all 3220
imp 3221 95
imp 3222 95
imp 3217 3223
imp 3224 95
imp 3225 95
imp 3184 3226
imp 3227 95
imp 3228 95
imp 238 3229
imp 3230 95
imp 3231 95
all 3232
imp 3233 95
imp 3234 95
all 3235
imp 3236 95
* 118 1359
s 3238
+ 3239 0
= 3240 3141
imp 3241 95
all 3242
imp 3243 95
+ 3146 3238
= 20 3245
imp 3246 95
all 3247
imp 3248 95
imp 3249 95
imp 3244 3250
imp 3251 95
imp 3252 95
imp 3138 3253
imp 3254 95
imp 3255 95
imp 238 3256
imp 3257 95
imp 3258 95
all 3259
imp 3260 95
imp 3261 95
all 3262
imp 3263 95
imp 3237 3264
imp 746 3092
all 3266
all 3267
imp 3268 840
imp 3269 95
imp 3270 95
imp 238 3271
imp 3272 95
imp 3273 95
all 3274
imp 3275 95
imp 3276 95
all 3277
imp 3278 95
imp 856 3092
all 3280
all 3281
= 3240 865
imp 3283 95
all 3284
imp 3285 95
+ 870 3238
= 20 3287
imp 3288 95
all 3289
imp 3290 95
imp 3291 95
imp 3286 3292
imp 3293 95
imp 3294 95
imp 3282 3295
imp 3296 95
imp 3297 95
imp 238 3298
imp 3299 95
imp 3300 95
all 3301
imp 3302 95
imp 3303 95
all 3304
imp 3305 95
imp 3279 3306
all 3307
spec 893 1359 2665
spec 3308 1416 3309
spec 3265 1405 3310
= 3186 2971
imp 3312 95
all 3313
imp 3314 95
+ 2976 1405
= 20 3316
imp 3317 95
all 3318
imp 3319 95
imp 3320 95
imp 3315 3321
imp 3322 95
imp 3323 95
imp 3095 3324
imp 3325 95
imp 3326 95
imp 238 3327
imp 3328 95
imp 3329 95
all 3330
imp 3331 95
imp 3332 95
all 3333
imp 3334 95
s 1450
= 3336 0
= 0 1416
subst 3338 1416 1416 3126 3123
spec 1336 1450 2665
subst 3337 1454 1416 2665 3340
= 3336 199
= 1450 0
= 1449 2767
refl 1449
law 3345
subst 3344 57 57 2800 3346
= 1450 1335
refl 1450
law 3349
subst 3348 1376 1377 2839 3350
subst 3343 1449 1449 3347 3351
subst 3343 1449 1450 2665 3352
refl 3336
law 3354
subst 3342 1450 1450 3353 3355
subst 3337 3336 1416 3341 3356
subst 3337 1416 1416 3339 3357
= 175 3336
imp 3359 95
all 3360
imp 3361 95
imp 3362 3092
all 3363
all 3364
s 3336
* 3366 8
s 3367
= 728 3368
imp 3369 95
all 3370
imp 3371 95
* 0 3368
+ 3373 118
= 20 3374
imp 3375 95
all 3376
imp 3377 95
imp 3378 95
imp 3372 3379
imp 3380 95
imp 3381 95
imp 3365 3382
imp 3383 95
imp 3384 95
imp 238 3385
imp 3386 95
imp 3387 95
all 3388
imp 3389 95
imp 3390 95
all 3391
imp 3392 95
= 1462 0
= 0 1405
subst 3395 1405 1405 2949 2946
* 1401 0
= 1462 3397
refl 1462
law 3399
subst 3398 1359 1359 2814 3400
= 1462 2818
subst 3402 1401 1401 2934 3400
subst 3394 1462 1462 3401 3403
subst 3394 1462 1405 2665 3404
subst 3394 1405 1405 3396 3405
= 175 1450
imp 3407 95
all 3408
imp 3409 95
imp 3410 3092
all 3411
all 3412
s 1401
+ 3414 0
* 3336 8
s 3416
= 3415 3417
imp 3418 95
all 3419
imp 3420 95
* 0 3417
+ 3422 1401
= 20 3423
imp 3424 95
all 3425
imp 3426 95
imp 3427 95
imp 3421 3428
imp 3429 95
imp 3430 95
imp 3413 3431
imp 3432 95
imp 3433 95
imp 238 3434
imp 3435 95
imp 3436 95
all 3437
imp 3438 95
imp 3439 95
all 3440
imp 3441 95
= 728 3417
imp 3443 95
all 3444
imp 3445 95
+ 3422 118
= 20 3447
imp 3448 95
all 3449
imp 3450 95
imp 3451 95
imp 3446 3452
imp 3453 95
imp 3454 95
imp 3413 3455
imp 3456 95
imp 3457 95
imp 238 3458
imp 3459 95
imp 3460 95
all 3461
imp 3462 95
imp 3463 95
all 3464
imp 3465 95
= 3240 3368
imp 3467 95
all 3468
imp 3469 95
+ 3373 3238
= 20 3471
imp 3472 95
all 3473
imp 3474 95
imp 3475 95
imp 3470 3476
imp 3477 95
imp 3478 95
imp 3365 3479
imp 3480 95
imp 3481 95
imp 238 3482
imp 3483 95
imp 3484 95
all 3485
imp 3486 95
imp 3487 95
all 3488
imp 3489 95
imp 3466 3490
spec 3308 1450 3309
spec 3491 1401 3492
= 3415 2971
imp 3494 95
all 3495
imp 3496 95
+ 2976 1401
= 20 3498
imp 3499 95
all 3500
imp 3501 95
imp 3502 95
imp 3497 3503
imp 3504 95
imp 3505 95
imp 3095 3506
imp 3507 95
imp 3508 95
imp 238 3509
imp 3510 95
imp 3511 95
all 3512
imp 3513 95
imp 3514 95
all 3515
imp 3516 95
s 1377
= 3518 0
= 0 1450
subst 3520 1450 1450 3353 3350
spec 1336 1377 2665
subst 3519 1449 1450 2665 3522
= 3518 199
refl 3518
law 3525
subst 3524 1377 1377 2844 3526
subst 3519 3518 1450 3523 3527
subst 3519 1450 1450 3521 3528
= 175 3518
imp 3530 95
all 3531
imp 3532 95
imp 3533 3092
all 3534
all 3535
s 3518
* 3537 8
s 3538
= 728 3539
imp 3540 95
all 3541
imp 3542 95
* 0 3539
+ 3544 118
= 20 3545
imp 3546 95
all 3547
imp 3548 95
imp 3549 95
imp 3543 3550
imp 3551 95
imp 3552 95
imp 3536 3553
imp 3554 95
imp 3555 95
imp 238 3556
imp 3557 95
imp 3558 95
all 3559
imp 3560 95
imp 3561 95
all 3562
imp 3563 95
= 1464 0
= 0 1401
subst 3566 1401 1401 2934 2931
* 1397 0
= 1464 3568
refl 1464
law 3570
subst 3569 1359 1359 2814 3571
= 1464 2818
subst 3573 1397 1397 2919 3571
subst 3565 1464 1464 3572 3574
subst 3565 1464 1401 2665 3575
subst 3565 1401 1401 3567 3576
= 175 1377
imp 3578 95
all 3579
imp 3580 95
imp 3581 3092
all 3582
all 3583
s 1397
+ 3585 0
* 3518 8
s 3587
= 3586 3588
imp 3589 95
all 3590
imp 3591 95
* 0 3588
+ 3593 1397
= 20 3594
imp 3595 95
all 3596
imp 3597 95
imp 3598 95
imp 3592 3599
imp 3600 95
imp 3601 95
imp 3584 3602
imp 3603 95
imp 3604 95
imp 238 3605
imp 3606 95
imp 3607 95
all 3608
imp 3609 95
imp 3610 95
all 3611
imp 3612 95
= 728 3588
imp 3614 95
all 3615
imp 3616 95
+ 3593 118
= 20 3618
imp 3619 95
all 3620
imp 3621 95
imp 3622 95
imp 3617 3623
imp 3624 95
imp 3625 95
imp 3584 3626
imp 3627 95
imp 3628 95
imp 238 3629
imp 3630 95
imp 3631 95
all 3632
imp 3633 95
imp 3634 95
all 3635
imp 3636 95
= 3240 3539
imp 3638 95
all 3639
imp 3640 95
+ 3544 3238
= 20 3642
imp 3643 95
all 3644
imp 3645 95
imp 3646 95
imp 3641 3647
imp 3648 95
imp 3649 95
imp 3536 3650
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
imp 3637 3661
spec 3308 1377 3309
spec 3662 1397 3663
= 3586 2971
imp 3665 95
all 3666
imp 3667 95
+ 2976 1397
= 20 3669
imp 3670 95
all 3671
imp 3672 95
imp 3673 95
imp 3668 3674
imp 3675 95
imp 3676 95
imp 3095 3677
imp 3678 95
imp 3679 95
imp 238 3680
imp 3681 95
imp 3682 95
all 3683
imp 3684 95
imp 3685 95
all 3686
imp 3687 95
s 1441
= 3689 0
= 0 1377
subst 3691 1377 1377 2844 2841
spec 1336 1441 2665
subst 3690 1445 1377 2665 3693
= 3689 199
= 1441 0
+ 1436 0
= 1440 3697
refl 1440
law 3699
subst 3698 57 57 2800 3700
= 1441 1335
= 1435 0
= 1468 2685
= 1424 0
= 1423 2789
refl 1423
law 3707
subst 3706 57 57 2800 3708
= 1424 1335
refl 1424
law 3711
subst 3710 1358 1359 2809 3712
subst 3705 1423 1423 3709 3713
subst 3705 1423 1424 2665 3714
refl 1468
law 3716
subst 3704 1424 1424 3715 3717
* 0 1424
= 1435 3719
refl 1435
law 3721
subst 3720 222 1359 2665 3722
subst 3703 1468 1468 3718 3723
subst 3703 1468 1436 2665 3724
refl 1441
law 3726
subst 3702 1435 1436 3725 3727
subst 3696 1440 1440 3701 3728
subst 3696 1440 1441 2665 3729
refl 3689
law 3731
subst 3695 1441 1441 3730 3732
subst 3690 3689 1377 3694 3733
subst 3690 1377 1377 3692 3734
= 175 3689
imp 3736 95
all 3737
imp 3738 95
imp 3739 3092
all 3740
all 3741
s 3689
* 3743 8
s 3744
= 728 3745
imp 3746 95
all 3747
imp 3748 95
* 0 3745
+ 3750 118
= 20 3751
imp 3752 95
all 3753
imp 3754 95
imp 3755 95
imp 3749 3756
imp 3757 95
imp 3758 95
imp 3742 3759
imp 3760 95
imp 3761 95
imp 238 3762
imp 3763 95
imp 3764 95
all 3765
imp 3766 95
imp 3767 95
all 3768
imp 3769 95
= 1470 0
= 0 1397
subst 3772 1397 1397 2919 2916
* 1393 0
= 1470 3774
refl 1470
law 3776
subst 3775 1359 1359 2814 3777
= 1470 2818
subst 3779 1393 1393 2904 3777
subst 3771 1470 1470 3778 3780
subst 3771 1470 1397 2665 3781
subst 3771 1397 1397 3773 3782
= 175 1441
imp 3784 95
all 3785
imp 3786 95
imp 3787 3092
all 3788
all 3789
s 1393
+ 3791 0
* 3689 8
s 3793
= 3792 3794
imp 3795 95
all 3796
imp 3797 95
* 0 3794
+ 3799 1393
= 20 3800
imp 3801 95
all 3802
imp 3803 95
imp 3804 95
imp 3798 3805
imp 3806 95
imp 3807 95
imp 3790 3808
imp 3809 95
imp 3810 95
imp 238 3811
imp 3812 95
imp 3813 95
all 3814
imp 3815 95
imp 3816 95
all 3817
imp 3818 95
= 728 3794
imp 3820 95
all 3821
imp 3822 95
+ 3799 118
= 20 3824
imp 3825 95
all 3826
imp 3827 95
imp 3828 95
imp 3823 3829
imp 3830 95
imp 3831 95
imp 3790 3832
imp 3833 95
imp 3834 95
imp 238 3835
imp 3836 95
imp 3837 95
all 3838
imp 3839 95
imp 3840 95
all 3841
imp 3842 95
= 3240 3745
imp 3844 95
all 3845
imp 3846 95
+ 3750 3238
= 20 3848
imp 3849 95
all 3850
imp 3851 95
imp 3852 95
imp 3847 3853
imp 3854 95
imp 3855 95
imp 3742 3856
imp 3857 95
imp 3858 95
imp 238 3859
imp 3860 95
imp 3861 95
all 3862
imp 3863 95
imp 3864 95
all 3865
imp 3866 95
imp 3843 3867
spec 3308 1441 3309
spec 3868 1393 3869
= 3792 2971
imp 3871 95
all 3872
imp 3873 95
+ 2976 1393
= 20 3875
imp 3876 95
all 3877
imp 3878 95
imp 3879 95
imp 3874 3880
imp 3881 95
imp 3882 95
imp 3095 3883
imp 3884 95
imp 3885 95
imp 238 3886
imp 3887 95
imp 3888 95
all 3889
imp 3890 95
imp 3891 95
all 3892
imp 3893 95
s 1436
= 3895 0
= 0 1441
subst 3897 1441 1441 3730 3727
spec 1336 1436 2665
subst 3896 1440 1441 2665 3899
= 3895 199
= 1436 0
+ 1436 1
spec 3 1436 2665
= 3903 3697
refl 3903
law 3906
subst 3905 1 1 2679 3907
= 1436 2
refl 1436
law 3910
subst 3909 1435 1436 3725 3911
subst 3902 3903 3903 3908 3912
subst 3902 3903 1436 3904 3913
refl 3895
law 3915
subst 3901 1436 1436 3914 3916
subst 3896 3895 1441 3900 3917
subst 3896 1441 1441 3898 3918
= 175 3895
imp 3920 95
all 3921
imp 3922 95
imp 3923 3092
all 3924
all 3925
s 3895
* 3927 8
s 3928
= 728 3929
imp 3930 95
all 3931
imp 3932 95
* 0 3929
+ 3934 118
= 20 3935
imp 3936 95
all 3937
imp 3938 95
imp 3939 95
imp 3933 3940
imp 3941 95
imp 3942 95
imp 3926 3943
imp 3944 95
imp 3945 95
imp 238 3946
imp 3947 95
imp 3948 95
all 3949
imp 3950 95
imp 3951 95
all 3952
imp 3953 95
= 1472 0
= 0 1393
subst 3956 1393 1393 2904 2901
* 1389 0
= 1472 3958
refl 1472
law 3960
subst 3959 1359 1359 2814 3961
= 1472 2818
subst 3963 1389 1389 2889 3961
subst 3955 1472 1472 3962 3964
subst 3955 1472 1393 2665 3965
subst 3955 1393 1393 3957 3966
= 175 1436
imp 3968 95
all 3969
imp 3970 95
imp 3971 3092
all 3972
all 3973
s 1389
+ 3975 0
* 3895 8
s 3977
= 3976 3978
imp 3979 95
all 3980
imp 3981 95
* 0 3978
+ 3983 1389
= 20 3984
imp 3985 95
all 3986
imp 3987 95
imp 3988 95
imp 3982 3989
imp 3990 95
imp 3991 95
imp 3974 3992
imp 3993 95
imp 3994 95
imp 238 3995
imp 3996 95
imp 3997 95
all 3998
imp 3999 95
imp 4000 95
all 4001
imp 4002 95
= 728 3978
imp 4004 95
all 4005
imp 4006 95
+ 3983 118
= 20 4008
imp 4009 95
all 4010
imp 4011 95
imp 4012 95
imp 4007 4013
imp 4014 95
imp 4015 95
imp 3974 4016
imp 4017 95
imp 4018 95
imp 238 4019
imp 4020 95
imp 4021 95
all 4022
imp 4023 95
imp 4024 95
all 4025
imp 4026 95
= 3240 3929
imp 4028 95
all 4029
imp 4030 95
+ 3934 3238
= 20 4032
imp 4033 95
all 4034
imp 4035 95
imp 4036 95
imp 4031 4037
imp 4038 95
imp 4039 95
imp 3926 4040
imp 4041 95
imp 4042 95
imp 238 4043
imp 4044 95
imp 4045 95
all 4046
imp 4047 95
imp 4048 95
all 4049
imp 4050 95
imp 4027 4051
spec 3308 1436 3309
spec 4052 1389 4053
= 3976 2971
imp 4055 95
all 4056
imp 4057 95
+ 2976 1389
= 20 4059
imp 4060 95
all 4061
imp 4062 95
imp 4063 95
imp 4058 4064
imp 4065 95
imp 4066 95
imp 3095 4067
imp 4068 95
imp 4069 95
imp 238 4070
imp 4071 95
imp 4072 95
all 4073
imp 4074 95
imp 4075 95
all 4076
imp 4077 95
s 1412
= 4079 0
= 0 1436
subst 4081 1436 1436 3914 3911
spec 1336 1412 2665
subst 4080 1434 1436 2665 4083
= 4079 199
refl 4079
law 4086
subst 4085 1412 1412 3020 4087
subst 4080 4079 1436 4084 4088
subst 4080 1436 1436 4082 4089
= 175 4079
imp 4091 95
all 4092
imp 4093 95
imp 4094 3092
all 4095
all 4096
s 4079
* 4098 8
s 4099
= 728 4100
imp 4101 95
all 4102
imp 4103 95
* 0 4100
+ 4105 118
= 20 4106
imp 4107 95
all 4108
imp 4109 95
imp 4110 95
imp 4104 4111
imp 4112 95
imp 4113 95
imp 4097 4114
imp 4115 95
imp 4116 95
imp 238 4117
imp 4118 95
imp 4119 95
all 4120
imp 4121 95
imp 4122 95
all 4123
imp 4124 95
= 1474 0
= 0 1389
subst 4127 1389 1389 2889 2886
* 1385 0
= 1474 4129
refl 1474
law 4131
subst 4130 1359 1359 2814 4132
= 1474 2818
subst 4134 1385 1385 2874 4132
subst 4126 1474 1474 4133 4135
subst 4126 1474 1389 2665 4136
subst 4126 1389 1389 4128 4137
= 175 1412
imp 4139 95
all 4140
imp 4141 95
imp 4142 3092
all 4143
all 4144
s 1385
+ 4146 0
* 4079 8
s 4148
= 4147 4149
imp 4150 95
all 4151
imp 4152 95
* 0 4149
+ 4154 1385
= 20 4155
imp 4156 95
all 4157
imp 4158 95
imp 4159 95
imp 4153 4160
imp 4161 95
imp 4162 95
imp 4145 4163
imp 4164 95
imp 4165 95
imp 238 4166
imp 4167 95
imp 4168 95
all 4169
imp 4170 95
imp 4171 95
all 4172
imp 4173 95
= 728 4149
imp 4175 95
all 4176
imp 4177 95
+ 4154 118
= 20 4179
imp 4180 95
all 4181
imp 4182 95
imp 4183 95
imp 4178 4184
imp 4185 95
imp 4186 95
imp 4145 4187
imp 4188 95
imp 4189 95
imp 238 4190
imp 4191 95
imp 4192 95
all 4193
imp 4194 95
imp 4195 95
all 4196
imp 4197 95
= 3240 4100
imp 4199 95
all 4200
imp 4201 95
+ 4105 3238
= 20 4203
imp 4204 95
all 4205
imp 4206 95
imp 4207 95
imp 4202 4208
imp 4209 95
imp 4210 95
imp 4097 4211
imp 4212 95
imp 4213 95
imp 238 4214
imp 4215 95
imp 4216 95
all 4217
imp 4218 95
imp 4219 95
all 4220
imp 4221 95
imp 4198 4222
spec 3308 1412 3309
spec 4223 1385 4224
= 4147 2971
imp 4226 95
all 4227
imp 4228 95
+ 2976 1385
= 20 4230
imp 4231 95
all 4232
imp 4233 95
imp 4234 95
imp 4229 4235
imp 4236 95
imp 4237 95
imp 3095 4238
imp 4239 95
imp 4240 95
imp 238 4241
imp 4242 95
imp 4243 95
all 4244
imp 4245 95
imp 4246 95
all 4247
imp 4248 95
s 1373
= 4250 0
= 0 1412
subst 4252 1412 1412 3020 3017
spec 1336 1373 2665
subst 4251 1411 1412 2665 4254
= 4250 199
refl 4250
law 4257
subst 4256 1373 1373 2829 4258
subst 4251 4250 1412 4255 4259
subst 4251 1412 1412 4253 4260
= 175 4250
imp 4262 95
all 4263
imp 4264 95
imp 4265 3092
all 4266
all 4267
s 4250
* 4269 8
s 4270
= 728 4271
imp 4272 95
all 4273
imp 4274 95
* 0 4271
+ 4276 118
= 20 4277
imp 4278 95
all 4279
imp 4280 95
imp 4281 95
imp 4275 4282
imp 4283 95
imp 4284 95
imp 4268 4285
imp 4286 95
imp 4287 95
imp 238 4288
imp 4289 95
imp 4290 95
all 4291
imp 4292 95
imp 4293 95
all 4294
imp 4295 95
= 1476 0
= 0 1385
subst 4298 1385 1385 2874 2871
* 1381 0
= 1476 4300
refl 1476
law 4302
subst 4301 1359 1359 2814 4303
= 1476 2818
subst 4305 1381 1381 2859 4303
subst 4297 1476 1476 4304 4306
subst 4297 1476 1385 2665 4307
subst 4297 1385 1385 4299 4308
= 175 1373
imp 4310 95
all 4311
imp 4312 95
imp 4313 3092
all 4314
all 4315
s 1381
+ 4317 0
* 4250 8
s 4319
= 4318 4320
imp 4321 95
all 4322
imp 4323 95
* 0 4320
+ 4325 1381
= 20 4326
imp 4327 95
all 4328
imp 4329 95
imp 4330 95
imp 4324 4331
imp 4332 95
imp 4333 95
imp 4316 4334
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
= 728 4320
imp 4346 95
all 4347
imp 4348 95
+ 4325 118
= 20 4350
imp 4351 95
all 4352
imp 4353 95
imp 4354 95
imp 4349 4355
imp 4356 95
imp 4357 95
imp 4316 4358
imp 4359 95
imp 4360 95
imp 238 4361
imp 4362 95
imp 4363 95
all 4364
imp 4365 95
imp 4366 95
all 4367
imp 4368 95
= 3240 4271
imp 4370 95
all 4371
imp 4372 95
+ 4276 3238
= 20 4374
imp 4375 95
all 4376
imp 4377 95
imp 4378 95
imp 4373 4379
imp 4380 95
imp 4381 95
imp 4268 4382
imp 4383 95
imp 4384 95
imp 238 4385
imp 4386 95
imp 4387 95
all 4388
imp 4389 95
imp 4390 95
all 4391
imp 4392 95
imp 4369 4393
spec 3308 1373 3309
spec 4394 1381 4395
= 4318 2971
imp 4397 95
all 4398
imp 4399 95
+ 2976 1381
= 20 4401
imp 4402 95
all 4403
imp 4404 95
imp 4405 95
imp 4400 4406
imp 4407 95
imp 4408 95
imp 3095 4409
imp 4410 95
imp 4411 95
imp 238 4412
imp 4413 95
imp 4414 95
all 4415
imp 4416 95
imp 4417 95
all 4418
imp 4419 95
s 1424
= 4421 0
= 0 1373
subst 4423 1373 1373 2829 2826
spec 1336 1424 2665
subst 4422 1428 1373 2665 4425
= 4421 199
refl 4421
law 4428
subst 4427 1424 1424 3715 4429
subst 4422 4421 1373 4426 4430
subst 4422 1373 1373 4424 4431
= 175 4421
imp 4433 95
all 4434
imp 4435 95
imp 4436 3092
all 4437
all 4438
s 4421
* 4440 8
s 4441
= 728 4442
imp 4443 95
all 4444
imp 4445 95
* 0 4442
+ 4447 118
= 20 4448
imp 4449 95
all 4450
imp 4451 95
imp 4452 95
imp 4446 4453
imp 4454 95
imp 4455 95
imp 4439 4456
imp 4457 95
imp 4458 95
imp 238 4459
imp 4460 95
imp 4461 95
all 4462
imp 4463 95
imp 4464 95
all 4465
imp 4466 95
= 1478 0
= 0 1381
subst 4469 1381 1381 2859 2856
* 1377 0
= 1478 4471
refl 1478
law 4473
subst 4472 1359 1359 2814 4474
= 1478 2818
subst 4476 1377 1377 2844 4474
subst 4468 1478 1478 4475 4477
subst 4468 1478 1381 2665 4478
subst 4468 1381 1381 4470 4479
= 175 1424
imp 4481 95
all 4482
imp 4483 95
imp 4484 3092
all 4485
all 4486
+ 3518 0
* 4421 8
s 4489
= 4488 4490
imp 4491 95
all 4492
imp 4493 95
* 0 4490
+ 4495 1377
= 20 4496
imp 4497 95
all 4498
imp 4499 95
imp 4500 95
imp 4494 4501
imp 4502 95
imp 4503 95
imp 4487 4504
imp 4505 95
imp 4506 95
imp 238 4507
imp 4508 95
imp 4509 95
all 4510
imp 4511 95
imp 4512 95
all 4513
imp 4514 95
= 728 4490
imp 4516 95
all 4517
imp 4518 95
+ 4495 118
= 20 4520
imp 4521 95
all 4522
imp 4523 95
imp 4524 95
imp 4519 4525
imp 4526 95
imp 4527 95
imp 4487 4528
imp 4529 95
imp 4530 95
imp 238 4531
imp 4532 95
imp 4533 95
all 4534
imp 4535 95
imp 4536 95
all 4537
imp 4538 95
= 3240 4442
imp 4540 95
all 4541
imp 4542 95
+ 4447 3238
= 20 4544
imp 4545 95
all 4546
imp 4547 95
imp 4548 95
imp 4543 4549
imp 4550 95
imp 4551 95
imp 4439 4552
imp 4553 95
imp 4554 95
imp 238 4555
imp 4556 95
imp 4557 95
all 4558
imp 4559 95
imp 4560 95
all 4561
imp 4562 95
imp 4539 4563
spec 3308 1424 3309
spec 4564 1377 4565
= 4488 2971
imp 4567 95
all 4568
imp 4569 95
+ 2976 1377
= 20 4571
imp 4572 95
all 4573
imp 4574 95
imp 4575 95
imp 4570 4576
imp 4577 95
imp 4578 95
imp 3095 4579
imp 4580 95
imp 4581 95
imp 238 4582
imp 4583 95
imp 4584 95
all 4585
imp 4586 95
imp 4587 95
all 4588
imp 4589 95
s 1359
= 4591 0
= 0 1424
subst 4593 1424 1424 3715 3712
spec 1336 1359 2665
subst 4592 1423 1424 2665 4595
= 4591 199
refl 4591
law 4598
subst 4597 1359 1359 2814 4599
subst 4592 4591 1424 4596 4600
subst 4592 1424 1424 4594 4601
= 175 4591
imp 4603 95
all 4604
imp 4605 95
imp 4606 3092
all 4607
all 4608
s 4591
* 4610 8
s 4611
= 728 4612
imp 4613 95
all 4614
imp 4615 95
* 0 4612
+ 4617 118
= 20 4618
imp 4619 95
all 4620
imp 4621 95
imp 4622 95
imp 4616 4623
imp 4624 95
imp 4625 95
imp 4609 4626
imp 4627 95
imp 4628 95
imp 238 4629
imp 4630 95
imp 4631 95
all 4632
imp 4633 95
imp 4634 95
all 4635
imp 4636 95
= 1480 0
* 1373 0
= 1480 4639
refl 1480
law 4641
subst 4640 1359 1359 2814 4642
= 1480 2818
subst 4644 1373 1373 2829 4642
subst 4638 1480 1480 4643 4645
subst 4638 1480 1377 2665 4646
subst 4638 1377 1377 3692 4647
= 175 1359
imp 4649 95
all 4650
imp 4651 95
imp 4652 3092
all 4653
all 4654
+ 4250 0
* 4591 8
s 4657
= 4656 4658
imp 4659 95
all 4660
imp 4661 95
* 0 4658
+ 4663 1373
= 20 4664
imp 4665 95
all 4666
imp 4667 95
imp 4668 95
imp 4662 4669
imp 4670 95
imp 4671 95
imp 4655 4672
imp 4673 95
imp 4674 95
imp 238 4675
imp 4676 95
imp 4677 95
all 4678
imp 4679 95
imp 4680 95
all 4681
imp 4682 95
= 728 4658
imp 4684 95
all 4685
imp 4686 95
+ 4663 118
= 20 4688
imp 4689 95
all 4690
imp 4691 95
imp 4692 95
imp 4687 4693
imp 4694 95
imp 4695 95
imp 4655 4696
imp 4697 95
imp 4698 95
imp 238 4699
imp 4700 95
imp 4701 95
all 4702
imp 4703 95
imp 4704 95
all 4705
imp 4706 95
= 3240 4612
imp 4708 95
all 4709
imp 4710 95
+ 4617 3238
= 20 4712
imp 4713 95
all 4714
imp 4715 95
imp 4716 95
imp 4711 4717
imp 4718 95
imp 4719 95
imp 4609 4720
imp 4721 95
imp 4722 95
imp 238 4723
imp 4724 95
imp 4725 95
all 4726
imp 4727 95
imp 4728 95
all 4729
imp 4730 95
imp 4707 4731
spec 3308 1359 3309
spec 4732 1373 4733
= 4656 2971
imp 4735 95
all 4736
imp 4737 95
+ 2976 1373
= 20 4739
imp 4740 95
all 4741
imp 4742 95
imp 4743 95
imp 4738 4744
imp 4745 95
imp 4746 95
imp 3095 4747
imp 4748 95
imp 4749 95
imp 238 4750
imp 4751 95
imp 4752 95
all 4753
imp 4754 95
imp 4755 95
all 4756
imp 4757 95
= 222 0
= 0 1359
subst 4760 1359 1359 2814 2811
spec 1336 57 2665
subst 4759 1357 1359 2665 4762
= 222 199
subst 4764 57 57 2800 3074
subst 4759 222 1359 4763 4765
subst 4759 1359 1359 4761 4766
= 175 222
imp 4768 95
all 4769
imp 4770 95
imp 4771 3092
all 4772
all 4773
* 1426 8
s 4775
= 728 4776
imp 4777 95
all 4778
imp 4779 95
* 0 4776
+ 4781 118
= 20 4782
imp 4783 95
all 4784
imp 4785 95
imp 4786 95
imp 4780 4787
imp 4788 95
imp 4789 95
imp 4774 4790
imp 4791 95
imp 4792 95
imp 238 4793
imp 4794 95
imp 4795 95
all 4796
imp 4797 95
imp 4798 95
all 4799
imp 4800 95
= 1371 0
= 1371 2818
subst 4803 1359 1359 2814 2816
subst 4802 1371 1371 2817 4804
subst 4802 1371 1373 2665 4805
subst 4802 1373 1373 4424 4806
= 175 57
imp 4808 95
all 4809
imp 4810 95
imp 4811 3092
all 4812
all 4813
+ 4591 0
s 1362
= 4815 4816
imp 4817 95
all 4818
imp 4819 95
* 0 4816
+ 4821 1359
= 20 4822
imp 4823 95
all 4824
imp 4825 95
imp 4826 95
imp 4820 4827
imp 4828 95
imp 4829 95
imp 4814 4830
imp 4831 95
imp 4832 95
imp 238 4833
imp 4834 95
imp 4835 95
all 4836
imp 4837 95
imp 4838 95
all 4839
imp 4840 95
= 728 4816
imp 4842 95
all 4843
imp 4844 95
+ 4821 118
= 20 4846
imp 4847 95
all 4848
imp 4849 95
imp 4850 95
imp 4845 4851
imp 4852 95
imp 4853 95
imp 4814 4854
imp 4855 95
imp 4856 95
imp 238 4857
imp 4858 95
imp 4859 95
all 4860
imp 4861 95
imp 4862 95
all 4863
imp 4864 95
= 3240 4776
imp 4866 95
all 4867
imp 4868 95
+ 4781 3238
= 20 4870
imp 4871 95
all 4872
imp 4873 95
imp 4874 95
imp 4869 4875
imp 4876 95
imp 4877 95
imp 4774 4878
imp 4879 95
imp 4880 95
imp 238 4881
imp 4882 95
imp 4883 95
all 4884
imp 4885 95
imp 4886 95
all 4887
imp 4888 95
imp 4865 4889
spec 3308 57 3309
spec 4890 1359 4891
= 4815 2971
imp 4893 95
all 4894
imp 4895 95
+ 2976 1359
= 20 4897
imp 4898 95
all 4899
imp 4900 95
imp 4901 95
imp 4896 4902
imp 4903 95
imp 4904 95
imp 3095 4905
imp 4906 95
imp 4907 95
imp 238 4908
imp 4909 95
imp 4910 95
all 4911
imp 4912 95
imp 4913 95
all 4914
imp 4915 95
= 57 0
subst 943 57 57 2800 2800
+ 1 57
spec 6 57 2665
spec 1336 1 2665
subst 4917 4919 57 4920 4921
= 57 199
subst 4923 1 1 2679 2800
subst 4917 57 57 4922 4924
subst 4917 57 57 4918 4925
= 1482 0
= 1482 61
refl 1482
law 4929
subst 4928 1359 1359 2814 4930
= 1482 2818
subst 4932 57 57 2800 4930
subst 4927 1482 1482 4931 4933
subst 4927 1482 1359 2665 4934
subst 4927 1359 1359 4761 4935
imp 242 3092
all 4937
all 4938
imp 4939 282
imp 4940 95
imp 4941 95
imp 238 4942
imp 4943 95
imp 4944 95
all 4945
imp 4946 95
imp 4947 95
all 4948
imp 4949 95
imp 4939 931
imp 4951 95
imp 4952 95
imp 238 4953
imp 4954 95
imp 4955 95
all 4956
imp 4957 95
imp 4958 95
all 4959
imp 4960 95
= 3240 4816
imp 4962 95
all 4963
imp 4964 95
+ 4821 3238
= 20 4966
imp 4967 95
all 4968
imp 4969 95
imp 4970 95
imp 4965 4971
imp 4972 95
imp 4973 95
imp 4814 4974
imp 4975 95
imp 4976 95
imp 238 4977
imp 4978 95
imp 4979 95
all 4980
imp 4981 95
imp 4982 95
all 4983
imp 4984 95
imp 4961 4985
spec 3308 1 3309
spec 4986 57 4987
spec 293 1359 2665
mp 4950 4988 4989
subst 4865 1482 1359 4936 4990
subst 4916 57 57 4926 4991
mp 4841 4892 4992
subst 4801 1371 1373 4807 4993
subst 4758 222 1359 4767 4994
mp 4683 4734 4995
subst 4637 1480 1377 4648 4996
subst 4590 4591 1424 4602 4997
mp 4515 4566 4998
subst 4467 1478 1381 4480 4999
subst 4420 4421 1373 4432 5000
mp 4345 4396 5001
subst 4296 1476 1385 4309 5002
subst 4249 4250 1412 4261 5003
mp 4174 4225 5004
subst 4125 1474 1389 4138 5005
subst 4078 4079 1436 4090 5006
mp 4003 4054 5007
subst 3954 1472 1393 3967 5008
subst 3894 3895 1441 3919 5009
mp 3819 3870 5010
subst 3770 1470 1397 3783 5011
subst 3688 3689 1377 3735 5012
mp 3613 3664 5013
subst 3564 1464 1401 3577 5014
subst 3517 3518 1450 3529 5015
mp 3442 3493 5016
subst 3393 1462 1405 3406 5017
subst 3335 3336 1416 3358 5018
mp 3213 3311 5019
subst 3166 1460 1409 3177 5020
subst 3106 3107 1421 3131 5021
subst 3071 1359 222 3076 5022
subst 2996 1421 1458 3036 5023
subst 2347 1409 1409 2966 5024
mp 2227 2671 5025
* 1654 1654
+ 5027 0
= 5028 1409
imp 5029 95
all 5030
imp 5031 95
= 2187 5027
imp 5033 95
all 5034
imp 5035 95
= 2349 5027
imp 5037 95
all 5038
imp 5039 95
= 5028 8
imp 5041 95
all 5042
imp 5043 95
imp 5044 2353
imp 5040 5045
= 2459 20
imp 5047 95
all 5048
imp 5049 95
imp 114 2463
imp 5050 5051
all 5052
spec 131 1271 2665
spec 5053 5027 5054
spec 5046 1409 5055
s 2186
+ 5057 0
= 5058 5027
imp 5059 95
all 5060
imp 5061 95
= 2187 5057
imp 5063 95
all 5064
imp 5065 95
s 2348
= 2349 5067
imp 5068 95
all 5069
imp 5070 95
+ 5067 0
= 5072 8
imp 5073 95
all 5074
imp 5075 95
imp 5076 2353
imp 5071 5077
s 1271
spec 5053 5079 5054
spec 5078 5027 5080
spec 108 1271 2665
mp 5066 5081 5082
* 626 626
+ 5084 0
= 5085 5027
imp 5086 95
all 5087
imp 5088 95
= 5058 5084
imp 5090 95
all 5091
imp 5092 95
* 852 852
= 5072 5094
imp 5095 95
all 5096
imp 5097 95
+ 5094 0
= 5099 8
imp 5100 95
all 5101
imp 5102 95
imp 5103 5076
imp 5098 5104
s 1990
+ 5106 0
= 5107 20
imp 5108 95
all 5109
imp 5110 95
= 5107 8
imp 5112 95
all 5113
imp 5114 95
imp 114 5115
imp 5111 5116
all 5117
* 624 624
spec 131 5079 2665
spec 5118 5119 5120
spec 5105 5027 5121
* 258 258
+ 5123 0
= 5124 2186
imp 5125 95
all 5126
imp 5127 95
imp 5093 95
imp 5128 5129
imp 5130 95
= 1484 2348
imp 5132 95
all 5133
imp 5134 95
= 5072 1489
imp 5136 95
all 5137
imp 5138 95
imp 5139 95
imp 5135 5140
imp 5141 95
imp 5142 5139
spec 1498 1271 2665
spec 5143 133 5144
mp 5131 5145 2665
mp 5093 5122 5146
= 1213 1654
imp 5148 95
all 5149
imp 5150 95
= 2025 1654
imp 5152 95
all 5153
imp 5154 95
= 2025 8
imp 5156 95
all 5157
imp 5158 95
* 1654 8
= 5099 5160
imp 5161 95
all 5162
imp 5163 95
imp 5159 5164
imp 5155 5165
= 2431 1654
imp 5167 95
all 5168
imp 5169 95
* 1286 20
+ 5171 0
= 5172 5160
imp 5173 95
all 5174
imp 5175 95
imp 114 5176
imp 5170 5177
all 5178
+ 2145 0
= 5180 118
imp 5181 95
all 5182
imp 5183 95
* 2145 20
+ 5185 0
= 5186 154
imp 5187 95
all 5188
imp 5189 95
imp 114 5190
imp 5184 5191
all 5192
all 5193
spec 163 624 2665
spec 5194 1654 5195
spec 5179 624 5196
spec 5166 1654 5197
mp 5151 5198 2665
mp 5151 5199 2665
mp 5089 5147 5200
mp 5062 5083 5201
mp 5036 5056 5202
+ 5027 1712
= 5204 1409
spec 5030 1712 2665
= 5204 0
+ 1690 0
= 1728 5208
= 1712 0
+ 1712 1
spec 3 1712 2665
+ 1712 0
= 5211 5213
refl 5211
law 5215
subst 5214 1 1 2679 5216
= 1712 2
= 1711 0
= 1710 2685
= 1708 0
+ 1708 1
spec 3 1708 2665
+ 1708 0
= 5222 5224
refl 5222
law 5226
subst 5225 1 1 2679 5227
= 1708 2
= 1707 0
= 1706 2685
= 1704 0
+ 1704 1
spec 3 1704 2665
+ 1704 0
= 5233 5235
refl 5233
law 5237
subst 5236 1 1 2679 5238
= 1704 2
= 1703 0
= 1702 2685
= 1700 0
+ 1700 1
spec 3 1700 2665
+ 1700 0
= 5244 5246
refl 5244
law 5248
subst 5247 1 1 2679 5249
= 1700 2
= 1699 0
= 1698 2685
= 1588 0
+ 1588 1
spec 3 1588 2665
+ 1588 0
= 5255 5257
refl 5255
law 5259
subst 5258 1 1 2679 5260
= 1588 2
= 1587 0
= 1696 2685
= 1513 0
+ 1513 1
spec 3 1513 2665
+ 1513 0
= 5266 5268
refl 5266
law 5270
subst 5269 1 1 2679 5271
= 1513 2
= 1512 0
= 1694 2685
refl 1694
law 5276
subst 5275 1441 1441 3730 5277
* 0 1441
= 1512 5279
refl 1512
law 5281
subst 5280 222 1359 2665 5282
subst 5274 1694 1694 5278 5283
subst 5274 1694 1513 2665 5284
refl 1513
law 5286
subst 5273 1512 1513 5285 5287
subst 5265 5266 5266 5272 5288
subst 5265 5266 1513 5267 5289
refl 1696
law 5291
subst 5264 1513 1513 5290 5292
* 0 1513
= 1587 5294
refl 1587
law 5296
subst 5295 222 1359 2665 5297
subst 5263 1696 1696 5293 5298
subst 5263 1696 1588 2665 5299
refl 1588
law 5301
subst 5262 1587 1588 5300 5302
subst 5254 5255 5255 5261 5303
subst 5254 5255 1588 5256 5304
refl 1698
law 5306
subst 5253 1588 1588 5305 5307
* 0 1588
= 1699 5309
refl 1699
law 5311
subst 5310 222 1359 2665 5312
subst 5252 1698 1698 5308 5313
subst 5252 1698 1700 2665 5314
refl 1700
law 5316
subst 5251 1699 1700 5315 5317
subst 5243 5244 5244 5250 5318
subst 5243 5244 1700 5245 5319
refl 1702
law 5321
subst 5242 1700 1700 5320 5322
* 0 1700
= 1703 5324
refl 1703
law 5326
subst 5325 222 1359 2665 5327
subst 5241 1702 1702 5323 5328
subst 5241 1702 1704 2665 5329
refl 1704
law 5331
subst 5240 1703 1704 5330 5332
subst 5232 5233 5233 5239 5333
subst 5232 5233 1704 5234 5334
refl 1706
law 5336
subst 5231 1704 1704 5335 5337
* 0 1704
= 1707 5339
refl 1707
law 5341
subst 5340 222 1359 2665 5342
subst 5230 1706 1706 5338 5343
subst 5230 1706 1708 2665 5344
refl 1708
law 5346
subst 5229 1707 1708 5345 5347
subst 5221 5222 5222 5228 5348
subst 5221 5222 1708 5223 5349
refl 1710
law 5351
subst 5220 1708 1708 5350 5352
* 0 1708
= 1711 5354
refl 1711
law 5356
subst 5355 222 1359 2665 5357
subst 5219 1710 1710 5353 5358
subst 5219 1710 1712 2665 5359
refl 1712
law 5361
subst 5218 1711 1712 5360 5362
subst 5210 5211 5211 5217 5363
subst 5210 5211 1712 5212 5364
refl 1728
law 5366
subst 5209 1712 1712 5365 5367
+ 0 1712
= 5204 5369
= 5027 0
* 1652 1654
* 1652 0
= 5372 5373
refl 5372
law 5375
subst 5374 1654 1652 2665 5376
* 0 1654
= 5027 5378
refl 5027
law 5380
subst 5379 1654 1652 2665 5381
subst 5371 5372 1688 5377 5382
subst 5371 1688 1690 2665 5383
refl 5204
law 5385
subst 5370 5027 1690 5384 5386
subst 5207 1728 1728 5368 5387
subst 5207 1728 1409 2665 5388
subst 5207 1409 1409 2965 5389
mp 5205 5206 5390
intro 5391
mp 5032 5203 5392
mp 2191 5026 5393
* 2175 118
+ 5395 0
= 5396 20
imp 5397 95
all 5398
imp 5399 95
* 1458 852
* 1426 5401
+ 5402 0
= 5403 2348
imp 5404 95
all 5405
imp 5406 95
imp 2410 2021
all 5408
all 5409
= 625 2433
imp 5411 95
all 5412
imp 5413 95
+ 2438 133
= 20 5415
imp 5416 95
all 5417
imp 5418 95
imp 5419 95
imp 5414 5420
imp 5421 95
imp 5422 95
imp 5410 5423
imp 5424 95
imp 5425 95
imp 238 5426
imp 5427 95
imp 5428 95
all 5429
imp 5430 95
imp 5431 95
all 5432
imp 5433 95
imp 2024 2260
imp 5435 95
imp 5436 95
imp 238 5437
imp 5438 95
imp 5439 95
all 5440
imp 5441 95
imp 5442 95
all 5443
imp 5444 95
= 1989 2348
imp 5446 95
imp 1987 5447
imp 5448 95
imp 5449 95
all 5450
imp 5451 95
imp 1983 5452
imp 5453 95
imp 1979 5454
imp 5455 95
= 258 1
imp 1977 5457
* 1426 575
+ 5459 0
= 5460 1990
imp 5461 95
imp 1987 5462
imp 5463 95
imp 5464 95
all 5465
imp 5466 95
imp 1983 5467
imp 5468 95
imp 5458 5469
imp 5470 95
imp 2275 2021
all 5472
all 5473
imp 5474 2312
imp 5475 95
imp 5476 95
imp 238 5477
imp 5478 95
imp 5479 95
all 5480
imp 5481 95
imp 5482 95
all 5483
imp 5484 95
* 1458 1286
* 1426 5486
+ 5487 0
= 5488 1990
imp 5489 95
all 5490
imp 5491 95
* 2392 133
+ 5493 0
= 5494 118
imp 5495 95
all 5496
imp 5497 95
imp 5492 5498
imp 2397 5499
imp 2391 5500
imp 2089 5501
imp 5485 5502
imp 5471 5503
= 575 1
imp 1977 5505
* 1426 582
+ 5507 0
= 5508 1193
imp 5509 95
imp 1987 5510
imp 5511 95
imp 5512 95
all 5513
imp 5514 95
imp 1983 5515
imp 5516 95
imp 5506 5517
imp 5518 95
imp 5410 2447
imp 5520 95
imp 5521 95
imp 238 5522
imp 5523 95
imp 5524 95
all 5525
imp 5526 95
imp 5527 95
all 5528
imp 5529 95
= 175 2518
imp 5531 95
all 5532
imp 5533 95
imp 5534 2021
all 5535
all 5536
* 2354 8
s 5538
= 2025 5539
imp 5540 95
all 5541
imp 5542 95
* 0 5539
+ 5544 575
= 20 5545
imp 5546 95
all 5547
imp 5548 95
imp 5549 95
imp 5543 5550
imp 5551 95
imp 5552 95
imp 5537 5553
imp 5554 95
imp 5555 95
imp 238 5556
imp 5557 95
imp 5558 95
all 5559
imp 5560 95
imp 5561 95
all 5562
imp 5563 95
= 2096 1193
imp 5565 95
all 5566
imp 5567 95
* 2502 258
+ 5569 0
= 5570 133
imp 5571 95
all 5572
imp 5573 95
imp 5568 5574
imp 2507 5575
imp 1270 5576
imp 5564 5577
imp 5530 5578
imp 5519 5579
all 5580
* 1458 626
= 582 1
imp 1977 5583
* 1426 753
+ 5585 0
= 5586 2228
imp 5587 95
imp 1987 5588
imp 5589 95
imp 5590 95
all 5591
imp 5592 95
imp 1983 5593
imp 5594 95
imp 5584 5595
imp 5596 95
= 5180 2064
imp 5598 95
all 5599
imp 5600 95
+ 2069 753
= 20 5602
imp 5603 95
all 5604
imp 5605 95
imp 5606 95
imp 5601 5607
imp 5608 95
imp 5609 95
imp 2060 5610
imp 5611 95
imp 5612 95
imp 238 5613
imp 5614 95
imp 5615 95
all 5616
imp 5617 95
imp 5618 95
all 5619
imp 5620 95
= 175 2610
imp 5622 95
all 5623
imp 5624 95
imp 5625 2021
all 5626
all 5627
* 2464 8
s 5629
= 1213 5630
imp 5631 95
all 5632
imp 5633 95
* 0 5630
+ 5635 258
= 20 5636
imp 5637 95
all 5638
imp 5639 95
imp 5640 95
imp 5634 5641
imp 5642 95
imp 5643 95
imp 5628 5644
imp 5645 95
imp 5646 95
imp 238 5647
imp 5648 95
imp 5649 95
all 5650
imp 5651 95
imp 5652 95
all 5653
imp 5654 95
* 2061 582
+ 5656 0
= 5657 8
imp 5658 95
all 5659
imp 5660 95
= 2096 2228
imp 5662 95
all 5663
imp 5664 95
* 5656 575
+ 5666 0
= 5667 118
imp 5668 95
all 5669
imp 5670 95
imp 5665 5671
imp 5661 5672
imp 1270 5673
imp 5655 5674
imp 5621 5675
imp 5597 5676
all 5677
all 5678
= 753 1
imp 1977 5680
* 1426 786
+ 5682 0
= 5683 2277
imp 5684 95
imp 1987 5685
imp 5686 95
imp 5687 95
all 5688
imp 5689 95
imp 1983 5690
imp 5691 95
imp 5681 5692
imp 5693 95
v n15
= 175 5695
imp 5696 95
all 5697
imp 5698 95
imp 5699 2021
all 5700
all 5701
* 2555 8
s 5703
= 1213 5704
imp 5705 95
all 5706
imp 5707 95
* 0 5704
+ 5709 258
= 20 5710
imp 5711 95
all 5712
imp 5713 95
imp 5714 95
imp 5708 5715
imp 5716 95
imp 5717 95
imp 5702 5718
imp 5719 95
imp 5720 95
imp 238 5721
imp 5722 95
imp 5723 95
all 5724
imp 5725 95
imp 5726 95
all 5727
imp 5728 95
* 2276 753
+ 5730 0
= 5731 8
imp 5732 95
all 5733
imp 5734 95
= 2096 2277
imp 5736 95
all 5737
imp 5738 95
* 5730 133
+ 5740 0
= 5741 118
imp 5742 95
all 5743
imp 5744 95
imp 5739 5745
imp 5735 5746
imp 1270 5747
imp 5729 5748
imp 5564 5749
imp 5694 5750
all 5751
all 5752
all 5753
= 1989 2411
imp 5755 95
imp 1987 5756
imp 5757 95
imp 5758 95
all 5759
imp 5760 95
imp 1983 5761
imp 5762 95
imp 1979 5763
imp 5764 95
v n16
= 175 5766
imp 5767 95
all 5768
imp 5769 95
imp 5770 2021
all 5771
all 5772
s 2610
* 5774 8
s 5775
= 1213 5776
imp 5777 95
all 5778
imp 5779 95
* 0 5776
+ 5781 258
= 20 5782
imp 5783 95
all 5784
imp 5785 95
imp 5786 95
imp 5780 5787
imp 5788 95
imp 5789 95
imp 5773 5790
imp 5791 95
imp 5792 95
imp 238 5793
imp 5794 95
imp 5795 95
all 5796
imp 5797 95
imp 5798 95
all 5799
imp 5800 95
* 2053 786
+ 5802 0
= 5803 8
imp 5804 95
all 5805
imp 5806 95
= 2096 2411
imp 5808 95
all 5809
imp 5810 95
* 5802 133
+ 5812 0
= 5813 118
imp 5814 95
all 5815
imp 5816 95
imp 5811 5817
imp 5807 5818
imp 1270 5819
imp 5801 5820
imp 2052 5821
imp 5765 5822
all 5823
all 5824
all 5825
all 5826
= 1989 2519
imp 5828 95
imp 1987 5829
imp 5830 95
imp 5831 95
all 5832
imp 5833 95
imp 1983 5834
imp 5835 95
imp 1979 5836
imp 5837 95
v n17
= 175 5839
imp 5840 95
all 5841
imp 5842 95
imp 5843 2021
all 5844
all 5845
s 5695
* 5847 8
s 5848
= 1213 5849
imp 5850 95
all 5851
imp 5852 95
* 0 5849
+ 5854 258
= 20 5855
imp 5856 95
all 5857
imp 5858 95
imp 5859 95
imp 5853 5860
imp 5861 95
imp 5862 95
imp 5846 5863
imp 5864 95
imp 5865 95
imp 238 5866
imp 5867 95
imp 5868 95
all 5869
imp 5870 95
imp 5871 95
all 5872
imp 5873 95
* 2518 575
+ 5875 0
= 5876 8
imp 5877 95
all 5878
imp 5879 95
= 2096 2519
imp 5881 95
all 5882
imp 5883 95
* 5875 133
+ 5885 0
= 5886 118
imp 5887 95
all 5888
imp 5889 95
imp 5884 5890
imp 5880 5891
imp 1270 5892
imp 5874 5893
imp 2052 5894
imp 5838 5895
all 5896
all 5897
all 5898
all 5899
all 5900
= 1989 2611
imp 5902 95
imp 1987 5903
imp 5904 95
imp 5905 95
all 5906
imp 5907 95
imp 1983 5908
imp 5909 95
imp 1979 5910
imp 5911 95
v n18
= 175 5913
imp 5914 95
all 5915
imp 5916 95
imp 5917 2021
all 5918
all 5919
s 5766
* 5921 8
s 5922
= 1213 5923
imp 5924 95
all 5925
imp 5926 95
* 0 5923
+ 5928 258
= 20 5929
imp 5930 95
all 5931
imp 5932 95
imp 5933 95
imp 5927 5934
imp 5935 95
imp 5936 95
imp 5920 5937
imp 5938 95
imp 5939 95
imp 238 5940
imp 5941 95
imp 5942 95
all 5943
imp 5944 95
imp 5945 95
all 5946
imp 5947 95
* 2610 575
+ 5949 0
= 5950 8
imp 5951 95
all 5952
imp 5953 95
= 2096 2611
imp 5955 95
all 5956
imp 5957 95
* 5949 133
+ 5959 0
= 5960 118
imp 5961 95
all 5962
imp 5963 95
imp 5958 5964
imp 5954 5965
imp 1270 5966
imp 5948 5967
imp 2052 5968
imp 5912 5969
all 5970
all 5971
all 5972
all 5973
all 5974
all 5975
spec 2119 575 2665
spec 5976 258 5977
spec 5901 118 5978
spec 5827 133 5979
spec 5754 20 5980
spec 5679 8 5981
spec 5581 5582 5982
spec 5504 0 5983
mp 5456 5984 2665
mp 5445 5985 2665
mp 5434 5986 2665
mp 2174 5987 2665
mp 2180 5988 2665
* 575 575
+ 5990 0
= 5991 2348
imp 5992 95
all 5993
imp 5994 95
= 5403 5990
imp 5996 95
all 5997
imp 5998 95
* 582 582
= 5488 6000
imp 6001 95
all 6002
imp 6003 95
+ 6000 0
= 6005 8
imp 6006 95
all 6007
imp 6008 95
= 5488 8
imp 6010 95
all 6011
imp 6012 95
imp 6009 6013
imp 6004 6014
* 1426 2146
+ 6016 0
= 6017 20
imp 6018 95
all 6019
imp 6020 95
= 6017 8
imp 6022 95
all 6023
imp 6024 95
imp 114 6025
imp 6021 6026
all 6027
* 1426 5582
spec 131 6029 2665
spec 6028 5123 6030
spec 6015 2186 6031
* 1615 575
+ 6033 1615
+ 6034 0
= 6035 5990
imp 6036 95
all 6037
imp 6038 95
= 5403 6034
imp 6040 95
all 6041
imp 6042 95
* 1615 582
+ 6044 1615
= 5488 6045
imp 6046 95
all 6047
imp 6048 95
+ 6045 0
= 6050 8
imp 6051 95
all 6052
imp 6053 95
imp 6054 6013
imp 6049 6055
* 1615 258
+ 6057 1615
spec 6028 6058 6030
spec 6056 5123 6059
= 6029 6058
= 5402 0
imp 6062 6013
spec 116 6029 2665
spec 6063 6058 6064
* 1426 1458
* 6066 626
* 6066 852
= 6068 0
* 1615 626
* 1615 199
* 1615 0
+ 6072 1615
= 6071 6073
spec 2132 1615 2665
spec 6074 258 6075
* 0 852
= 6068 6077
= 6066 0
= 0 1615
refl 1615
law 6081
subst 6080 1615 1613 2665 6082
* 1424 1458
* 1424 0
= 6084 6085
refl 6084
law 6087
subst 6086 1458 1421 2665 6088
* 0 1458
= 6066 6090
refl 6066
law 6092
subst 6091 1426 1424 2665 6093
subst 6079 6084 2127 6089 6094
subst 6079 2127 1613 2665 6095
subst 6079 1613 1615 6083 6096
refl 6067
law 6098
subst 6078 6066 1615 6097 6099
subst 6069 6070 6058 6076 6100
= 0 6068
* 6066 0
* 1458 0
* 1426 6104
= 6103 6105
* 4775 0
* 1426 65
= 6107 6108
all 6109
spec 92 1426 2665
spec 6110 1458 6111
spec 6106 626 6112
subst 6102 6067 6029 6113 6099
subst 6062 6067 6058 6101 6114
mp 6061 6065 6115
mp 6043 6060 6116
= 5991 5990
imp 6118 95
all 6119
imp 6120 95
= 6050 6000
imp 6122 95
all 6123
imp 6124 95
imp 6009 6054
imp 6125 6126
* 1615 753
+ 6128 1615
+ 6129 0
= 6130 20
imp 6131 95
all 6132
imp 6133 95
= 6130 8
imp 6135 95
all 6136
imp 6137 95
imp 114 6138
imp 6134 6139
all 6140
spec 131 6058 2665
spec 6141 5123 6142
spec 6127 5123 6143
* 1621 575
+ 6145 0
= 6146 5990
imp 6147 95
all 6148
imp 6149 95
= 6035 6145
imp 6151 95
all 6152
imp 6153 95
* 1621 582
= 6050 6155
imp 6156 95
all 6157
imp 6158 95
+ 6155 0
= 6160 8
imp 6161 95
all 6162
imp 6163 95
imp 6164 6054
imp 6159 6165
* 1621 258
spec 6141 6167 6142
spec 6166 5123 6168
= 6035 6034
imp 6170 95
all 6171
imp 6172 95
= 6050 6045
imp 6174 95
all 6175
imp 6176 95
imp 6054 6054
imp 6177 6178
spec 6141 6058 6142
spec 6179 6167 6180
= 6058 6058
= 6034 0
imp 6183 6054
spec 116 6058 2665
spec 6184 6058 6185
refl 6058
law 6187
mp 6182 6186 6188
mp 6173 6181 6189
+ 6033 575
+ 6191 0
= 6192 6145
imp 6193 95
all 6194
imp 6195 95
= 6035 6191
imp 6197 95
all 6198
imp 6199 95
+ 6044 582
= 6050 6201
imp 6202 95
all 6203
imp 6204 95
+ 6201 0
= 6206 8
imp 6207 95
all 6208
imp 6209 95
imp 6210 6054
imp 6205 6211
+ 6057 258
spec 6141 6213 6142
spec 6212 6167 6214
+ 1615 0
= 6216 575
imp 6217 95
all 6218
imp 6219 95
+ 6033 0
= 6221 6033
imp 6222 95
all 6223
imp 6224 95
+ 6044 0
= 6226 6044
imp 6227 95
all 6228
imp 6229 95
= 6216 8
imp 6231 95
all 6232
imp 6233 95
+ 6044 8
= 6050 6235
imp 6236 95
all 6237
imp 6238 95
imp 6234 6239
imp 6230 6240
+ 6128 0
= 6242 6128
imp 6243 95
all 6244
imp 6245 95
+ 6128 20
+ 6247 0
+ 6128 8
= 6248 6249
imp 6250 95
all 6251
imp 6252 95
imp 114 6253
imp 6246 6254
all 6255
* 1615 786
+ 6257 0
= 6258 118
imp 6259 95
all 6260
imp 6261 95
+ 6257 20
+ 6263 0
= 6264 141
imp 6265 95
all 6266
imp 6267 95
imp 114 6268
imp 6262 6269
all 6270
all 6271
spec 150 6057 2665
spec 6272 6057 6273
spec 6256 1615 6274
spec 6241 258 6275
spec 98 6057 2665
mp 6225 6276 6277
+ 1621 0
= 6279 575
imp 6280 95
all 6281
imp 6282 95
= 6216 1621
imp 6284 95
all 6285
imp 6286 95
= 6279 8
imp 6288 95
all 6289
imp 6290 95
imp 6291 6234
imp 6287 6292
= 6216 20
imp 6294 95
all 6295
imp 6296 95
imp 114 6234
imp 6297 6298
all 6299
spec 131 1615 2665
spec 6300 1621 6301
spec 6293 258 6302
+ 1615 57
= 6304 1621
spec 6285 57 2665
= 6304 0
= 0 1621
refl 1621
law 6309
subst 6308 1621 1619 2665 6310
+ 1613 0
= 1617 6312
refl 1617
law 6314
subst 6313 57 57 2800 6315
= 6304 1335
refl 6304
law 6318
subst 6317 1615 1613 2665 6319
subst 6307 1617 1617 6316 6320
subst 6307 1617 1619 2665 6321
subst 6307 1619 1621 6311 6322
mp 6305 6306 6323
intro 6324
mp 6287 6303 6325
mp 6283 6326 2665
mp 6220 6278 6327
mp 6200 6215 6328
= 6213 6167
= 6191 0
imp 6331 6210
spec 116 6213 2665
spec 6332 6167 6333
+ 258 258
+ 258 6335
+ 258 6336
+ 258 6337
+ 258 6338
+ 258 6339
+ 258 6340
+ 258 6341
+ 258 6342
+ 258 6343
+ 258 6344
+ 258 6345
+ 258 6346
+ 258 6347
+ 258 6348
+ 258 6349
+ 258 6350
+ 258 6351
+ 258 6352
+ 258 6353
+ 258 6354
+ 258 6355
+ 258 6356
+ 258 6357
+ 258 6358
+ 258 6359
+ 258 6360
+ 258 6361
+ 258 6362
+ 258 6363
+ 258 6364
+ 258 6365
+ 258 6366
= 0 6145
= 6145 0
+ 57 1357
+ 57 6370
+ 57 6371
+ 57 6372
+ 57 6373
+ 57 6374
+ 57 6375
+ 57 6376
+ 57 6377
+ 57 6378
+ 57 6379
+ 57 6380
+ 57 6381
+ 57 6382
+ 57 6383
+ 57 6384
+ 57 6385
+ 57 6386
+ 57 6387
+ 57 6388
+ 57 6389
+ 57 6390
+ 57 6391
+ 57 6392
+ 57 6393
+ 57 6394
+ 57 6395
+ 57 6396
+ 57 6397
+ 57 6398
+ 57 6399
+ 57 6400
* 6401 258
* 6401 575
= 6403 0
* 57 258
* 6400 258
+ 6405 6406
* 57 575
* 6400 575
+ 6408 6409
= 6410 0
+ 258 6406
+ 575 6409
+ 575 0
= 6413 6414
= 6409 0
* 6399 258
+ 6405 6417
* 6399 575
+ 6408 6419
= 6420 0
+ 258 6417
+ 575 6419
= 6423 6414
= 6419 0
* 6398 258
+ 6405 6426
* 6398 575
+ 6408 6428
= 6429 0
+ 258 6426
+ 575 6428
= 6432 6414
= 6428 0
* 6397 258
+ 6405 6435
* 6397 575
+ 6408 6437
= 6438 0
+ 258 6435
+ 575 6437
= 6441 6414
= 6437 0
* 6396 258
+ 6405 6444
* 6396 575
+ 6408 6446
= 6447 0
+ 258 6444
+ 575 6446
= 6450 6414
= 6446 0
* 6395 258
+ 6405 6453
* 6395 575
+ 6408 6455
= 6456 0
+ 258 6453
+ 575 6455
= 6459 6414
= 6455 0
* 6394 258
+ 6405 6462
* 6394 575
+ 6408 6464
= 6465 0
+ 258 6462
+ 575 6464
= 6468 6414
= 6464 0
* 6393 258
+ 6405 6471
* 6393 575
+ 6408 6473
= 6474 0
+ 258 6471
+ 575 6473
= 6477 6414
= 6473 0
* 6392 258
+ 6405 6480
* 6392 575
+ 6408 6482
= 6483 0
+ 258 6480
+ 575 6482
= 6486 6414
= 6482 0
* 6391 258
+ 6405 6489
* 6391 575
+ 6408 6491
= 6492 0
+ 258 6489
+ 575 6491
= 6495 6414
= 6491 0
* 6390 258
+ 6405 6498
* 6390 575
+ 6408 6500
= 6501 0
+ 258 6498
+ 575 6500
= 6504 6414
= 6500 0
* 6389 258
+ 6405 6507
* 6389 575
+ 6408 6509
= 6510 0
+ 258 6507
+ 575 6509
= 6513 6414
= 6509 0
* 6388 258
+ 6405 6516
* 6388 575
+ 6408 6518
= 6519 0
+ 258 6516
+ 575 6518
= 6522 6414
= 6518 0
* 6387 258
+ 6405 6525
* 6387 575
+ 6408 6527
= 6528 0
+ 258 6525
+ 575 6527
= 6531 6414
= 6527 0
* 6386 258
+ 6405 6534
* 6386 575
+ 6408 6536
= 6537 0
+ 258 6534
+ 575 6536
= 6540 6414
= 6536 0
* 6385 258
+ 6405 6543
* 6385 575
+ 6408 6545
= 6546 0
+ 258 6543
+ 575 6545
= 6549 6414
= 6545 0
* 6384 258
+ 6405 6552
* 6384 575
+ 6408 6554
= 6555 0
+ 258 6552
+ 575 6554
= 6558 6414
= 6554 0
* 6383 258
+ 6405 6561
* 6383 575
+ 6408 6563
= 6564 0
+ 258 6561
+ 575 6563
= 6567 6414
= 6563 0
* 6382 258
+ 6405 6570
* 6382 575
+ 6408 6572
= 6573 0
+ 258 6570
+ 575 6572
= 6576 6414
= 6572 0
* 6381 258
+ 6405 6579
* 6381 575
+ 6408 6581
= 6582 0
+ 258 6579
+ 575 6581
= 6585 6414
= 6581 0
* 6380 258
+ 6405 6588
* 6380 575
+ 6408 6590
= 6591 0
+ 258 6588
+ 575 6590
= 6594 6414
= 6590 0
* 6379 258
+ 6405 6597
* 6379 575
+ 6408 6599
= 6600 0
+ 258 6597
+ 575 6599
= 6603 6414
= 6599 0
* 6378 258
+ 6405 6606
* 6378 575
+ 6408 6608
= 6609 0
+ 258 6606
+ 575 6608
= 6612 6414
= 6608 0
* 6377 258
+ 6405 6615
* 6377 575
+ 6408 6617
= 6618 0
+ 258 6615
+ 575 6617
= 6621 6414
= 6617 0
* 6376 258
+ 6405 6624
* 6376 575
+ 6408 6626
= 6627 0
+ 258 6624
+ 575 6626
= 6630 6414
= 6626 0
* 6375 258
+ 6405 6633
* 6375 575
+ 6408 6635
= 6636 0
+ 258 6633
+ 575 6635
= 6639 6414
= 6635 0
* 6374 258
+ 6405 6642
* 6374 575
+ 6408 6644
= 6645 0
+ 258 6642
+ 575 6644
= 6648 6414
= 6644 0
* 6373 258
+ 6405 6651
* 6373 575
+ 6408 6653
= 6654 0
+ 258 6651
+ 575 6653
= 6657 6414
= 6653 0
* 6372 258
+ 6405 6660
* 6372 575
+ 6408 6662
= 6663 0
+ 258 6660
+ 575 6662
= 6666 6414
= 6662 0
* 6371 258
+ 6405 6669
* 6371 575
+ 6408 6671
= 6672 0
+ 258 6669
+ 575 6671
= 6675 6414
= 6671 0
* 6370 258
+ 6405 6678
* 6370 575
+ 6408 6680
= 6681 0
+ 258 6678
+ 575 6680
= 6684 6414
= 6680 0
* 1357 258
+ 6405 6687
* 1357 575
+ 6408 6689
= 6690 0
+ 258 6687
+ 575 6689
= 6693 6414
= 6689 0
+ 6405 6405
+ 6408 6408
= 6697 0
+ 258 6405
+ 575 6408
= 6700 6414
spec 62 258 2665
refl 6699
law 6703
subst 6701 6405 258 6702 6704
+ 0 6408
= 6697 6706
refl 6696
law 6708
subst 6707 6405 258 6702 6709
subst 6698 6699 6335 6705 6710
* 1357 0
+ 61 61
= 6712 6713
+ 57 8
* 6715 0
+ 61 65
= 6716 6717
all 6718
spec 86 57 2665
spec 6719 57 6720
spec 6714 258 6721
subst 6695 6696 6335 6711 6722
refl 6692
law 6724
subst 6694 6687 6335 6723 6725
+ 0 6689
= 6690 6727
refl 6688
law 6729
subst 6728 6405 258 6702 6730
subst 6691 6692 6336 6726 6731
* 6370 0
+ 61 6712
= 6733 6734
spec 6719 1357 6720
spec 6735 258 6736
subst 6686 6688 6336 6732 6737
refl 6683
law 6739
subst 6685 6678 6336 6738 6740
+ 0 6680
= 6681 6742
refl 6679
law 6744
subst 6743 6405 258 6702 6745
subst 6682 6683 6337 6741 6746
* 6371 0
+ 61 6733
= 6748 6749
spec 6719 6370 6720
spec 6750 258 6751
subst 6677 6679 6337 6747 6752
refl 6674
law 6754
subst 6676 6669 6337 6753 6755
+ 0 6671
= 6672 6757
refl 6670
law 6759
subst 6758 6405 258 6702 6760
subst 6673 6674 6338 6756 6761
* 6372 0
+ 61 6748
= 6763 6764
spec 6719 6371 6720
spec 6765 258 6766
subst 6668 6670 6338 6762 6767
refl 6665
law 6769
subst 6667 6660 6338 6768 6770
+ 0 6662
= 6663 6772
refl 6661
law 6774
subst 6773 6405 258 6702 6775
subst 6664 6665 6339 6771 6776
* 6373 0
+ 61 6763
= 6778 6779
spec 6719 6372 6720
spec 6780 258 6781
subst 6659 6661 6339 6777 6782
refl 6656
law 6784
subst 6658 6651 6339 6783 6785
+ 0 6653
= 6654 6787
refl 6652
law 6789
subst 6788 6405 258 6702 6790
subst 6655 6656 6340 6786 6791
* 6374 0
+ 61 6778
= 6793 6794
spec 6719 6373 6720
spec 6795 258 6796
subst 6650 6652 6340 6792 6797
refl 6647
law 6799
subst 6649 6642 6340 6798 6800
+ 0 6644
= 6645 6802
refl 6643
law 6804
subst 6803 6405 258 6702 6805
subst 6646 6647 6341 6801 6806
* 6375 0
+ 61 6793
= 6808 6809
spec 6719 6374 6720
spec 6810 258 6811
subst 6641 6643 6341 6807 6812
refl 6638
law 6814
subst 6640 6633 6341 6813 6815
+ 0 6635
= 6636 6817
refl 6634
law 6819
subst 6818 6405 258 6702 6820
subst 6637 6638 6342 6816 6821
* 6376 0
+ 61 6808
= 6823 6824
spec 6719 6375 6720
spec 6825 258 6826
subst 6632 6634 6342 6822 6827
refl 6629
law 6829
subst 6631 6624 6342 6828 6830
+ 0 6626
= 6627 6832
refl 6625
law 6834
subst 6833 6405 258 6702 6835
subst 6628 6629 6343 6831 6836
* 6377 0
+ 61 6823
= 6838 6839
spec 6719 6376 6720
spec 6840 258 6841
subst 6623 6625 6343 6837 6842
refl 6620
law 6844
subst 6622 6615 6343 6843 6845
+ 0 6617
= 6618 6847
refl 6616
law 6849
subst 6848 6405 258 6702 6850
subst 6619 6620 6344 6846 6851
* 6378 0
+ 61 6838
= 6853 6854
spec 6719 6377 6720
spec 6855 258 6856
subst 6614 6616 6344 6852 6857
refl 6611
law 6859
subst 6613 6606 6344 6858 6860
+ 0 6608
= 6609 6862
refl 6607
law 6864
subst 6863 6405 258 6702 6865
subst 6610 6611 6345 6861 6866
* 6379 0
+ 61 6853
= 6868 6869
spec 6719 6378 6720
spec 6870 258 6871
subst 6605 6607 6345 6867 6872
refl 6602
law 6874
subst 6604 6597 6345 6873 6875
+ 0 6599
= 6600 6877
refl 6598
law 6879
subst 6878 6405 258 6702 6880
subst 6601 6602 6346 6876 6881
* 6380 0
+ 61 6868
= 6883 6884
spec 6719 6379 6720
spec 6885 258 6886
subst 6596 6598 6346 6882 6887
refl 6593
law 6889
subst 6595 6588 6346 6888 6890
+ 0 6590
= 6591 6892
refl 6589
law 6894
subst 6893 6405 258 6702 6895
subst 6592 6593 6347 6891 6896
* 6381 0
+ 61 6883
= 6898 6899
spec 6719 6380 6720
spec 6900 258 6901
subst 6587 6589 6347 6897 6902
refl 6584
law 6904
subst 6586 6579 6347 6903 6905
+ 0 6581
= 6582 6907
refl 6580
law 6909
subst 6908 6405 258 6702 6910
subst 6583 6584 6348 6906 6911
* 6382 0
+ 61 6898
= 6913 6914
spec 6719 6381 6720
spec 6915 258 6916
subst 6578 6580 6348 6912 6917
refl 6575
law 6919
subst 6577 6570 6348 6918 6920
+ 0 6572
= 6573 6922
refl 6571
law 6924
subst 6923 6405 258 6702 6925
subst 6574 6575 6349 6921 6926
* 6383 0
+ 61 6913
= 6928 6929
spec 6719 6382 6720
spec 6930 258 6931
subst 6569 6571 6349 6927 6932
refl 6566
law 6934
subst 6568 6561 6349 6933 6935
+ 0 6563
= 6564 6937
refl 6562
law 6939
subst 6938 6405 258 6702 6940
subst 6565 6566 6350 6936 6941
* 6384 0
+ 61 6928
= 6943 6944
spec 6719 6383 6720
spec 6945 258 6946
subst 6560 6562 6350 6942 6947
refl 6557
law 6949
subst 6559 6552 6350 6948 6950
+ 0 6554
= 6555 6952
refl 6553
law 6954
subst 6953 6405 258 6702 6955
subst 6556 6557 6351 6951 6956
* 6385 0
+ 61 6943
= 6958 6959
spec 6719 6384 6720
spec 6960 258 6961
subst 6551 6553 6351 6957 6962
refl 6548
law 6964
subst 6550 6543 6351 6963 6965
+ 0 6545
= 6546 6967
refl 6544
law 6969
subst 6968 6405 258 6702 6970
subst 6547 6548 6352 6966 6971
* 6386 0
+ 61 6958
= 6973 6974
spec 6719 6385 6720
spec 6975 258 6976
subst 6542 6544 6352 6972 6977
refl 6539
law 6979
subst 6541 6534 6352 6978 6980
+ 0 6536
= 6537 6982
refl 6535
law 6984
subst 6983 6405 258 6702 6985
subst 6538 6539 6353 6981 6986
* 6387 0
+ 61 6973
= 6988 6989
spec 6719 6386 6720
spec 6990 258 6991
subst 6533 6535 6353 6987 6992
refl 6530
law 6994
subst 6532 6525 6353 6993 6995
+ 0 6527
= 6528 6997
refl 6526
law 6999
subst 6998 6405 258 6702 7000
subst 6529 6530 6354 6996 7001
* 6388 0
+ 61 6988
= 7003 7004
spec 6719 6387 6720
spec 7005 258 7006
subst 6524 6526 6354 7002 7007
refl 6521
law 7009
subst 6523 6516 6354 7008 7010
+ 0 6518
= 6519 7012
refl 6517
law 7014
subst 7013 6405 258 6702 7015
subst 6520 6521 6355 7011 7016
* 6389 0
+ 61 7003
= 7018 7019
spec 6719 6388 6720
spec 7020 258 7021
subst 6515 6517 6355 7017 7022
refl 6512
law 7024
subst 6514 6507 6355 7023 7025
+ 0 6509
= 6510 7027
refl 6508
law 7029
subst 7028 6405 258 6702 7030
subst 6511 6512 6356 7026 7031
* 6390 0
+ 61 7018
= 7033 7034
spec 6719 6389 6720
spec 7035 258 7036
subst 6506 6508 6356 7032 7037
refl 6503
law 7039
subst 6505 6498 6356 7038 7040
+ 0 6500
= 6501 7042
refl 6499
law 7044
subst 7043 6405 258 6702 7045
subst 6502 6503 6357 7041 7046
* 6391 0
+ 61 7033
= 7048 7049
spec 6719 6390 6720
spec 7050 258 7051
subst 6497 6499 6357 7047 7052
refl 6494
law 7054
subst 6496 6489 6357 7053 7055
+ 0 6491
= 6492 7057
refl 6490
law 7059
subst 7058 6405 258 6702 7060
subst 6493 6494 6358 7056 7061
* 6392 0
+ 61 7048
= 7063 7064
spec 6719 6391 6720
spec 7065 258 7066
subst 6488 6490 6358 7062 7067
refl 6485
law 7069
subst 6487 6480 6358 7068 7070
+ 0 6482
= 6483 7072
refl 6481
law 7074
subst 7073 6405 258 6702 7075
subst 6484 6485 6359 7071 7076
* 6393 0
+ 61 7063
= 7078 7079
spec 6719 6392 6720
spec 7080 258 7081
subst 6479 6481 6359 7077 7082
refl 6476
law 7084
subst 6478 6471 6359 7083 7085
+ 0 6473
= 6474 7087
refl 6472
law 7089
subst 7088 6405 258 6702 7090
subst 6475 6476 6360 7086 7091
* 6394 0
+ 61 7078
= 7093 7094
spec 6719 6393 6720
spec 7095 258 7096
subst 6470 6472 6360 7092 7097
refl 6467
law 7099
subst 6469 6462 6360 7098 7100
+ 0 6464
= 6465 7102
refl 6463
law 7104
subst 7103 6405 258 6702 7105
subst 6466 6467 6361 7101 7106
* 6395 0
+ 61 7093
= 7108 7109
spec 6719 6394 6720
spec 7110 258 7111
subst 6461 6463 6361 7107 7112
refl 6458
law 7114
subst 6460 6453 6361 7113 7115
+ 0 6455
= 6456 7117
refl 6454
law 7119
subst 7118 6405 258 6702 7120
subst 6457 6458 6362 7116 7121
* 6396 0
+ 61 7108
= 7123 7124
spec 6719 6395 6720
spec 7125 258 7126
subst 6452 6454 6362 7122 7127
refl 6449
law 7129
subst 6451 6444 6362 7128 7130
+ 0 6446
= 6447 7132
refl 6445
law 7134
subst 7133 6405 258 6702 7135
subst 6448 6449 6363 7131 7136
* 6397 0
+ 61 7123
= 7138 7139
spec 6719 6396 6720
spec 7140 258 7141
subst 6443 6445 6363 7137 7142
refl 6440
law 7144
subst 6442 6435 6363 7143 7145
+ 0 6437
= 6438 7147
refl 6436
law 7149
subst 7148 6405 258 6702 7150
subst 6439 6440 6364 7146 7151
* 6398 0
+ 61 7138
= 7153 7154
spec 6719 6397 6720
spec 7155 258 7156
subst 6434 6436 6364 7152 7157
refl 6431
law 7159
subst 6433 6426 6364 7158 7160
+ 0 6428
= 6429 7162
refl 6427
law 7164
subst 7163 6405 258 6702 7165
subst 6430 6431 6365 7161 7166
* 6399 0
+ 61 7153
= 7168 7169
spec 6719 6398 6720
spec 7170 258 7171
subst 6425 6427 6365 7167 7172
refl 6422
law 7174
subst 6424 6417 6365 7173 7175
+ 0 6419
= 6420 7177
refl 6418
law 7179
subst 7178 6405 258 6702 7180
subst 6421 6422 6366 7176 7181
* 6400 0
+ 61 7168
= 7183 7184
spec 6719 6399 6720
spec 7185 258 7186
subst 6416 6418 6366 7182 7187
refl 6412
law 7189
subst 6415 6406 6366 7188 7190
+ 0 6409
= 6410 7192
refl 6407
law 7194
subst 7193 6405 258 6702 7195
subst 6411 6412 6367 7191 7196
* 6401 0
+ 61 7183
= 7198 7199
spec 6719 6400 6720
spec 7200 258 7201
subst 6404 6407 6367 7197 7202
* 0 575
= 6145 7204
= 1621 0
+ 6400 57
= 7207 0
+ 6399 57
+ 57 7209
= 7210 295
= 7209 0
+ 6398 57
+ 57 7213
= 7214 295
= 7213 0
+ 6397 57
+ 57 7217
= 7218 295
= 7217 0
+ 6396 57
+ 57 7221
= 7222 295
= 7221 0
+ 6395 57
+ 57 7225
= 7226 295
= 7225 0
+ 6394 57
+ 57 7229
= 7230 295
= 7229 0
+ 6393 57
+ 57 7233
= 7234 295
= 7233 0
+ 6392 57
+ 57 7237
= 7238 295
= 7237 0
+ 6391 57
+ 57 7241
= 7242 295
= 7241 0
+ 6390 57
+ 57 7245
= 7246 295
= 7245 0
+ 6389 57
+ 57 7249
= 7250 295
= 7249 0
+ 6388 57
+ 57 7253
= 7254 295
= 7253 0
+ 6387 57
+ 57 7257
= 7258 295
= 7257 0
+ 6386 57
+ 57 7261
= 7262 295
= 7261 0
+ 6385 57
+ 57 7265
= 7266 295
= 7265 0
+ 6384 57
+ 57 7269
= 7270 295
= 7269 0
+ 6383 57
+ 57 7273
= 7274 295
= 7273 0
+ 6382 57
+ 57 7277
= 7278 295
= 7277 0
+ 6381 57
+ 57 7281
= 7282 295
= 7281 0
+ 6380 57
+ 57 7285
= 7286 295
= 7285 0
+ 6379 57
+ 57 7289
= 7290 295
= 7289 0
+ 6378 57
+ 57 7293
= 7294 295
= 7293 0
+ 6377 57
+ 57 7297
= 7298 295
= 7297 0
+ 6376 57
+ 57 7301
= 7302 295
= 7301 0
+ 6375 57
+ 57 7305
= 7306 295
= 7305 0
+ 6374 57
+ 57 7309
= 7310 295
= 7309 0
+ 6373 57
+ 57 7313
= 7314 295
= 7313 0
+ 6372 57
+ 57 7317
= 7318 295
= 7317 0
+ 6371 57
+ 57 7321
= 7322 295
= 7321 0
+ 6370 57
+ 57 7325
= 7326 295
= 7325 0
+ 1357 57
+ 57 7329
= 7330 295
+ 1357 0
+ 57 295
= 7332 7333
+ 6715 0
+ 57 11
= 7335 7336
all 7337
spec 26 57 2665
spec 7338 57 7339
spec 7334 57 7340
refl 7330
law 7342
subst 7331 7329 6370 7341 7343
+ 6370 0
+ 57 7332
= 7345 7346
spec 7338 1357 7339
spec 7347 57 7348
subst 7328 7330 6371 7344 7349
refl 7326
law 7351
subst 7327 7325 6371 7350 7352
+ 6371 0
+ 57 7345
= 7354 7355
spec 7338 6370 7339
spec 7356 57 7357
subst 7324 7326 6372 7353 7358
refl 7322
law 7360
subst 7323 7321 6372 7359 7361
+ 6372 0
+ 57 7354
= 7363 7364
spec 7338 6371 7339
spec 7365 57 7366
subst 7320 7322 6373 7362 7367
refl 7318
law 7369
subst 7319 7317 6373 7368 7370
+ 6373 0
+ 57 7363
= 7372 7373
spec 7338 6372 7339
spec 7374 57 7375
subst 7316 7318 6374 7371 7376
refl 7314
law 7378
subst 7315 7313 6374 7377 7379
+ 6374 0
+ 57 7372
= 7381 7382
spec 7338 6373 7339
spec 7383 57 7384
subst 7312 7314 6375 7380 7385
refl 7310
law 7387
subst 7311 7309 6375 7386 7388
+ 6375 0
+ 57 7381
= 7390 7391
spec 7338 6374 7339
spec 7392 57 7393
subst 7308 7310 6376 7389 7394
refl 7306
law 7396
subst 7307 7305 6376 7395 7397
+ 6376 0
+ 57 7390
= 7399 7400
spec 7338 6375 7339
spec 7401 57 7402
subst 7304 7306 6377 7398 7403
refl 7302
law 7405
subst 7303 7301 6377 7404 7406
+ 6377 0
+ 57 7399
= 7408 7409
spec 7338 6376 7339
spec 7410 57 7411
subst 7300 7302 6378 7407 7412
refl 7298
law 7414
subst 7299 7297 6378 7413 7415
+ 6378 0
+ 57 7408
= 7417 7418
spec 7338 6377 7339
spec 7419 57 7420
subst 7296 7298 6379 7416 7421
refl 7294
law 7423
subst 7295 7293 6379 7422 7424
+ 6379 0
+ 57 7417
= 7426 7427
spec 7338 6378 7339
spec 7428 57 7429
subst 7292 7294 6380 7425 7430
refl 7290
law 7432
subst 7291 7289 6380 7431 7433
+ 6380 0
+ 57 7426
= 7435 7436
spec 7338 6379 7339
spec 7437 57 7438
subst 7288 7290 6381 7434 7439
refl 7286
law 7441
subst 7287 7285 6381 7440 7442
+ 6381 0
+ 57 7435
= 7444 7445
spec 7338 6380 7339
spec 7446 57 7447
subst 7284 7286 6382 7443 7448
refl 7282
law 7450
subst 7283 7281 6382 7449 7451
+ 6382 0
+ 57 7444
= 7453 7454
spec 7338 6381 7339
spec 7455 57 7456
subst 7280 7282 6383 7452 7457
refl 7278
law 7459
subst 7279 7277 6383 7458 7460
+ 6383 0
+ 57 7453
= 7462 7463
spec 7338 6382 7339
spec 7464 57 7465
subst 7276 7278 6384 7461 7466
refl 7274
law 7468
subst 7275 7273 6384 7467 7469
+ 6384 0
+ 57 7462
= 7471 7472
spec 7338 6383 7339
spec 7473 57 7474
subst 7272 7274 6385 7470 7475
refl 7270
law 7477
subst 7271 7269 6385 7476 7478
+ 6385 0
+ 57 7471
= 7480 7481
spec 7338 6384 7339
spec 7482 57 7483
subst 7268 7270 6386 7479 7484
refl 7266
law 7486
subst 7267 7265 6386 7485 7487
+ 6386 0
+ 57 7480
= 7489 7490
spec 7338 6385 7339
spec 7491 57 7492
subst 7264 7266 6387 7488 7493
refl 7262
law 7495
subst 7263 7261 6387 7494 7496
+ 6387 0
+ 57 7489
= 7498 7499
spec 7338 6386 7339
spec 7500 57 7501
subst 7260 7262 6388 7497 7502
refl 7258
law 7504
subst 7259 7257 6388 7503 7505
+ 6388 0
+ 57 7498
= 7507 7508
spec 7338 6387 7339
spec 7509 57 7510
subst 7256 7258 6389 7506 7511
refl 7254
law 7513
subst 7255 7253 6389 7512 7514
+ 6389 0
+ 57 7507
= 7516 7517
spec 7338 6388 7339
spec 7518 57 7519
subst 7252 7254 6390 7515 7520
refl 7250
law 7522
subst 7251 7249 6390 7521 7523
+ 6390 0
+ 57 7516
= 7525 7526
spec 7338 6389 7339
spec 7527 57 7528
subst 7248 7250 6391 7524 7529
refl 7246
law 7531
subst 7247 7245 6391 7530 7532
+ 6391 0
+ 57 7525
= 7534 7535
spec 7338 6390 7339
spec 7536 57 7537
subst 7244 7246 6392 7533 7538
refl 7242
law 7540
subst 7243 7241 6392 7539 7541
+ 6392 0
+ 57 7534
= 7543 7544
spec 7338 6391 7339
spec 7545 57 7546
subst 7240 7242 6393 7542 7547
refl 7238
law 7549
subst 7239 7237 6393 7548 7550
+ 6393 0
+ 57 7543
= 7552 7553
spec 7338 6392 7339
spec 7554 57 7555
subst 7236 7238 6394 7551 7556
refl 7234
law 7558
subst 7235 7233 6394 7557 7559
+ 6394 0
+ 57 7552
= 7561 7562
spec 7338 6393 7339
spec 7563 57 7564
subst 7232 7234 6395 7560 7565
refl 7230
law 7567
subst 7231 7229 6395 7566 7568
+ 6395 0
+ 57 7561
= 7570 7571
spec 7338 6394 7339
spec 7572 57 7573
subst 7228 7230 6396 7569 7574
refl 7226
law 7576
subst 7227 7225 6396 7575 7577
+ 6396 0
+ 57 7570
= 7579 7580
spec 7338 6395 7339
spec 7581 57 7582
subst 7224 7226 6397 7578 7583
refl 7222
law 7585
subst 7223 7221 6397 7584 7586
+ 6397 0
+ 57 7579
= 7588 7589
spec 7338 6396 7339
spec 7590 57 7591
subst 7220 7222 6398 7587 7592
refl 7218
law 7594
subst 7219 7217 6398 7593 7595
+ 6398 0
+ 57 7588
= 7597 7598
spec 7338 6397 7339
spec 7599 57 7600
subst 7216 7218 6399 7596 7601
refl 7214
law 7603
subst 7215 7213 6399 7602 7604
+ 6399 0
+ 57 7597
= 7606 7607
spec 7338 6398 7339
spec 7608 57 7609
subst 7212 7214 6400 7605 7610
refl 7210
law 7612
subst 7211 7209 6400 7611 7613
+ 6400 0
+ 57 7606
= 7615 7616
spec 7338 6399 7339
spec 7617 57 7618
subst 7208 7210 6401 7614 7619
s 6400
= 0 7207
+ 6400 1
s 7623
= 7624 199
add0 6400
law 7626
refl 7624
law 7628
subst 7625 7623 6400 7627 7629
addS 6400 1
law 7631
subst 7208 7624 7621 7630 7632
refl 7207
law 7634
subst 7622 7207 7621 7633 7635
= 1621 199
= 1615 0
s 6399
= 0 7209
+ 6399 1
s 7641
= 7642 199
add0 6399
law 7644
refl 7642
law 7646
subst 7643 7641 6399 7645 7647
addS 6399 1
law 7649
subst 7212 7642 7639 7648 7650
refl 7209
law 7652
subst 7640 7209 7639 7651 7653
= 1615 199
= 1610 0
s 6398
= 0 7213
+ 6398 1
s 7659
= 7660 199
add0 6398
law 7662
refl 7660
law 7664
subst 7661 7659 6398 7663 7665
addS 6398 1
law 7667
subst 7216 7660 7657 7666 7668
refl 7213
law 7670
subst 7658 7213 7657 7669 7671
= 1610 199
= 1606 0
s 6397
= 0 7217
+ 6397 1
s 7677
= 7678 199
add0 6397
law 7680
refl 7678
law 7682
subst 7679 7677 6397 7681 7683
addS 6397 1
law 7685
subst 7220 7678 7675 7684 7686
refl 7217
law 7688
subst 7676 7217 7675 7687 7689
= 1606 199
= 1601 0
s 6396
= 0 7221
+ 6396 1
s 7695
= 7696 199
add0 6396
law 7698
refl 7696
law 7700
subst 7697 7695 6396 7699 7701
addS 6396 1
law 7703
subst 7224 7696 7693 7702 7704
refl 7221
law 7706
subst 7694 7221 7693 7705 7707
= 1601 199
= 1595 0
s 6395
= 0 7225
+ 6395 1
s 7713
= 7714 199
add0 6395
law 7716
refl 7714
law 7718
subst 7715 7713 6395 7717 7719
addS 6395 1
law 7721
subst 7228 7714 7711 7720 7722
refl 7225
law 7724
subst 7712 7225 7711 7723 7725
= 1595 199
= 1590 0
s 6394
= 0 7229
+ 6394 1
s 7731
= 7732 199
add0 6394
law 7734
refl 7732
law 7736
subst 7733 7731 6394 7735 7737
addS 6394 1
law 7739
subst 7232 7732 7729 7738 7740
refl 7229
law 7742
subst 7730 7229 7729 7741 7743
= 1590 199
= 1584 0
s 6393
= 0 7233
+ 6393 1
s 7749
= 7750 199
add0 6393
law 7752
refl 7750
law 7754
subst 7751 7749 6393 7753 7755
addS 6393 1
law 7757
subst 7236 7750 7747 7756 7758
refl 7233
law 7760
subst 7748 7233 7747 7759 7761
= 1584 199
= 1579 0
s 6392
= 0 7237
+ 6392 1
s 7767
= 7768 199
add0 6392
law 7770
refl 7768
law 7772
subst 7769 7767 6392 7771 7773
addS 6392 1
law 7775
subst 7240 7768 7765 7774 7776
refl 7237
law 7778
subst 7766 7237 7765 7777 7779
= 1579 199
= 1573 0
s 6391
= 0 7241
+ 6391 1
s 7785
= 7786 199
add0 6391
law 7788
refl 7786
law 7790
subst 7787 7785 6391 7789 7791
addS 6391 1
law 7793
subst 7244 7786 7783 7792 7794
refl 7241
law 7796
subst 7784 7241 7783 7795 7797
= 1573 199
= 1568 0
s 6390
= 0 7245
+ 6390 1
s 7803
= 7804 199
add0 6390
law 7806
refl 7804
law 7808
subst 7805 7803 6390 7807 7809
addS 6390 1
law 7811
subst 7248 7804 7801 7810 7812
refl 7245
law 7814
subst 7802 7245 7801 7813 7815
= 1568 199
= 1562 0
s 6389
= 0 7249
+ 6389 1
s 7821
= 7822 199
add0 6389
law 7824
refl 7822
law 7826
subst 7823 7821 6389 7825 7827
addS 6389 1
law 7829
subst 7252 7822 7819 7828 7830
refl 7249
law 7832
subst 7820 7249 7819 7831 7833
= 1562 199
= 1557 0
s 6388
= 0 7253
+ 6388 1
s 7839
= 7840 199
add0 6388
law 7842
refl 7840
law 7844
subst 7841 7839 6388 7843 7845
addS 6388 1
law 7847
subst 7256 7840 7837 7846 7848
refl 7253
law 7850
subst 7838 7253 7837 7849 7851
= 1557 199
= 1551 0
s 6387
= 0 7257
+ 6387 1
s 7857
= 7858 199
add0 6387
law 7860
refl 7858
law 7862
subst 7859 7857 6387 7861 7863
addS 6387 1
law 7865
subst 7260 7858 7855 7864 7866
refl 7257
law 7868
subst 7856 7257 7855 7867 7869
= 1551 199
= 1546 0
s 6386
= 0 7261
+ 6386 1
s 7875
= 7876 199
add0 6386
law 7878
refl 7876
law 7880
subst 7877 7875 6386 7879 7881
addS 6386 1
law 7883
subst 7264 7876 7873 7882 7884
refl 7261
law 7886
subst 7874 7261 7873 7885 7887
= 1546 199
= 1540 0
s 6385
= 0 7265
+ 6385 1
s 7893
= 7894 199
add0 6385
law 7896
refl 7894
law 7898
subst 7895 7893 6385 7897 7899
addS 6385 1
law 7901
subst 7268 7894 7891 7900 7902
refl 7265
law 7904
subst 7892 7265 7891 7903 7905
= 1540 199
= 1535 0
s 6384
= 0 7269
+ 6384 1
s 7911
= 7912 199
add0 6384
law 7914
refl 7912
law 7916
subst 7913 7911 6384 7915 7917
addS 6384 1
law 7919
subst 7272 7912 7909 7918 7920
refl 7269
law 7922
subst 7910 7269 7909 7921 7923
= 1535 199
= 1529 0
s 6383
= 0 7273
+ 6383 1
s 7929
= 7930 199
add0 6383
law 7932
refl 7930
law 7934
subst 7931 7929 6383 7933 7935
addS 6383 1
law 7937
subst 7276 7930 7927 7936 7938
refl 7273
law 7940
subst 7928 7273 7927 7939 7941
= 1529 199
= 1524 0
s 6382
= 0 7277
+ 6382 1
s 7947
= 7948 199
add0 6382
law 7950
refl 7948
law 7952
subst 7949 7947 6382 7951 7953
addS 6382 1
law 7955
subst 7280 7948 7945 7954 7956
refl 7277
law 7958
subst 7946 7277 7945 7957 7959
= 1524 199
= 1520 0
s 6381
= 0 7281
+ 6381 1
s 7965
= 7966 199
add0 6381
law 7968
refl 7966
law 7970
subst 7967 7965 6381 7969 7971
addS 6381 1
law 7973
subst 7284 7966 7963 7972 7974
refl 7281
law 7976
subst 7964 7281 7963 7975 7977
= 1520 199
= 1515 0
s 6380
= 0 7285
+ 6380 1
s 7983
= 7984 199
add0 6380
law 7986
refl 7984
law 7988
subst 7985 7983 6380 7987 7989
addS 6380 1
law 7991
subst 7288 7984 7981 7990 7992
refl 7285
law 7994
subst 7982 7285 7981 7993 7995
= 1515 199
= 1509 0
s 6379
= 0 7289
+ 6379 1
s 8001
= 8002 199
add0 6379
law 8004
refl 8002
law 8006
subst 8003 8001 6379 8005 8007
addS 6379 1
law 8009
subst 7292 8002 7999 8008 8010
refl 7289
law 8012
subst 8000 7289 7999 8011 8013
= 1509 199
= 1504 0
s 6378
= 0 7293
+ 6378 1
s 8019
= 8020 199
add0 6378
law 8022
refl 8020
law 8024
subst 8021 8019 6378 8023 8025
addS 6378 1
law 8027
subst 7296 8020 8017 8026 8028
refl 7293
law 8030
subst 8018 7293 8017 8029 8031
= 1504 199
= 1458 0
s 6377
= 0 7297
+ 6377 1
s 8037
= 8038 199
add0 6377
law 8040
refl 8038
law 8042
subst 8039 8037 6377 8041 8043
addS 6377 1
law 8045
subst 7300 8038 8035 8044 8046
refl 7297
law 8048
subst 8036 7297 8035 8047 8049
= 1458 199
= 1456 0
s 6376
= 0 7301
+ 6376 1
s 8055
= 8056 199
add0 6376
law 8058
refl 8056
law 8060
subst 8057 8055 6376 8059 8061
addS 6376 1
law 8063
subst 7304 8056 8053 8062 8064
refl 7301
law 8066
subst 8054 7301 8053 8065 8067
= 1456 199
= 1452 0
s 6375
= 0 7305
+ 6375 1
s 8073
= 8074 199
add0 6375
law 8076
refl 8074
law 8078
subst 8075 8073 6375 8077 8079
addS 6375 1
law 8081
subst 7308 8074 8071 8080 8082
refl 7305
law 8084
subst 8072 7305 8071 8083 8085
= 1452 199
= 1447 0
s 6374
= 0 7309
+ 6374 1
s 8091
= 8092 199
add0 6374
law 8094
refl 8092
law 8096
subst 8093 8091 6374 8095 8097
addS 6374 1
law 8099
subst 7312 8092 8089 8098 8100
refl 7309
law 8102
subst 8090 7309 8089 8101 8103
= 1447 199
= 1443 0
s 6373
= 0 7313
+ 6373 1
s 8109
= 8110 199
add0 6373
law 8112
refl 8110
law 8114
subst 8111 8109 6373 8113 8115
addS 6373 1
law 8117
subst 7316 8110 8107 8116 8118
refl 7313
law 8120
subst 8108 7313 8107 8119 8121
= 1443 199
= 1438 0
s 6372
= 0 7317
+ 6372 1
s 8127
= 8128 199
add0 6372
law 8130
refl 8128
law 8132
subst 8129 8127 6372 8131 8133
addS 6372 1
law 8135
subst 7320 8128 8125 8134 8136
refl 7317
law 8138
subst 8126 7317 8125 8137 8139
= 1438 199
= 1432 0
s 6371
= 0 7321
+ 6371 1
s 8145
= 8146 199
add0 6371
law 8148
refl 8146
law 8150
subst 8147 8145 6371 8149 8151
addS 6371 1
law 8153
subst 7324 8146 8143 8152 8154
refl 7321
law 8156
subst 8144 7321 8143 8155 8157
= 1432 199
= 1430 0
s 6370
= 0 7325
+ 6370 1
s 8163
= 8164 199
add0 6370
law 8166
refl 8164
law 8168
subst 8165 8163 6370 8167 8169
addS 6370 1
law 8171
subst 7328 8164 8161 8170 8172
refl 7325
law 8174
subst 8162 7325 8161 8173 8175
= 1430 199
= 1426 0
s 1357
= 0 7329
= 7329 0
+ 1357 1
s 8182
= 8183 199
add0 1357
law 8185
refl 8183
law 8187
subst 8184 8182 1357 8186 8188
addS 1357 1
law 8190
subst 8181 8183 8179 8189 8191
refl 7329
law 8193
subst 8180 7329 8179 8192 8194
= 1426 199
= 0 1357
= 1357 0
+ 57 1
s 8199
= 8200 199
add0 57
law 8202
refl 8200
law 8204
subst 8201 8199 57 8203 8205
addS 57 1
law 8207
subst 8198 8200 222 8206 8208
refl 1357
law 8210
subst 8197 1357 222 8209 8211
refl 1426
law 8213
subst 8196 222 1357 8212 8214
subst 8178 8179 7329 8195 8215
subst 8178 7329 6370 7341 8216
refl 1430
law 8218
subst 8177 1426 6370 8217 8219
subst 8160 8161 7325 8176 8220
subst 8160 7325 6371 7350 8221
refl 1432
law 8223
subst 8159 1430 6371 8222 8224
subst 8142 8143 7321 8158 8225
subst 8142 7321 6372 7359 8226
refl 1438
law 8228
subst 8141 1432 6372 8227 8229
subst 8124 8125 7317 8140 8230
subst 8124 7317 6373 7368 8231
refl 1443
law 8233
subst 8123 1438 6373 8232 8234
subst 8106 8107 7313 8122 8235
subst 8106 7313 6374 7377 8236
refl 1447
law 8238
subst 8105 1443 6374 8237 8239
subst 8088 8089 7309 8104 8240
subst 8088 7309 6375 7386 8241
refl 1452
law 8243
subst 8087 1447 6375 8242 8244
subst 8070 8071 7305 8086 8245
subst 8070 7305 6376 7395 8246
refl 1456
law 8248
subst 8069 1452 6376 8247 8249
subst 8052 8053 7301 8068 8250
subst 8052 7301 6377 7404 8251
subst 8051 1456 6377 8252 3000
subst 8034 8035 7297 8050 8253
subst 8034 7297 6378 7413 8254
refl 1504
law 8256
subst 8033 1458 6378 8255 8257
subst 8016 8017 7293 8032 8258
subst 8016 7293 6379 7422 8259
refl 1509
law 8261
subst 8015 1504 6379 8260 8262
subst 7998 7999 7289 8014 8263
subst 7998 7289 6380 7431 8264
refl 1515
law 8266
subst 7997 1509 6380 8265 8267
subst 7980 7981 7285 7996 8268
subst 7980 7285 6381 7440 8269
refl 1520
law 8271
subst 7979 1515 6381 8270 8272
subst 7962 7963 7281 7978 8273
subst 7962 7281 6382 7449 8274
refl 1524
law 8276
subst 7961 1520 6382 8275 8277
subst 7944 7945 7277 7960 8278
subst 7944 7277 6383 7458 8279
refl 1529
law 8281
subst 7943 1524 6383 8280 8282
subst 7926 7927 7273 7942 8283
subst 7926 7273 6384 7467 8284
refl 1535
law 8286
subst 7925 1529 6384 8285 8287
subst 7908 7909 7269 7924 8288
subst 7908 7269 6385 7476 8289
refl 1540
law 8291
subst 7907 1535 6385 8290 8292
subst 7890 7891 7265 7906 8293
subst 7890 7265 6386 7485 8294
refl 1546
law 8296
subst 7889 1540 6386 8295 8297
subst 7872 7873 7261 7888 8298
subst 7872 7261 6387 7494 8299
refl 1551
law 8301
subst 7871 1546 6387 8300 8302
subst 7854 7855 7257 7870 8303
subst 7854 7257 6388 7503 8304
refl 1557
law 8306
subst 7853 1551 6388 8305 8307
subst 7836 7837 7253 7852 8308
subst 7836 7253 6389 7512 8309
refl 1562
law 8311
subst 7835 1557 6389 8310 8312
subst 7818 7819 7249 7834 8313
subst 7818 7249 6390 7521 8314
refl 1568
law 8316
subst 7817 1562 6390 8315 8317
subst 7800 7801 7245 7816 8318
subst 7800 7245 6391 7530 8319
refl 1573
law 8321
subst 7799 1568 6391 8320 8322
subst 7782 7783 7241 7798 8323
subst 7782 7241 6392 7539 8324
refl 1579
law 8326
subst 7781 1573 6392 8325 8327
subst 7764 7765 7237 7780 8328
subst 7764 7237 6393 7548 8329
refl 1584
law 8331
subst 7763 1579 6393 8330 8332
subst 7746 7747 7233 7762 8333
subst 7746 7233 6394 7557 8334
refl 1590
law 8336
subst 7745 1584 6394 8335 8337
subst 7728 7729 7229 7744 8338
subst 7728 7229 6395 7566 8339
refl 1595
law 8341
subst 7727 1590 6395 8340 8342
subst 7710 7711 7225 7726 8343
subst 7710 7225 6396 7575 8344
refl 1601
law 8346
subst 7709 1595 6396 8345 8347
subst 7692 7693 7221 7708 8348
subst 7692 7221 6397 7584 8349
refl 1606
law 8351
subst 7691 1601 6397 8350 8352
subst 7674 7675 7217 7690 8353
subst 7674 7217 6398 7593 8354
refl 1610
law 8356
subst 7673 1606 6398 8355 8357
subst 7656 7657 7213 7672 8358
subst 7656 7213 6399 7602 8359
subst 7655 1610 6399 8360 6082
subst 7638 7639 7209 7654 8361
subst 7638 7209 6400 7611 8362
subst 7637 1615 6400 8363 6310
subst 7206 7621 7207 7636 8364
subst 7206 7207 6401 7620 8365
refl 6167
law 8367
subst 7205 1621 6401 8366 8368
subst 6369 6402 6367 7203 8369
subst 6368 6167 6367 8370 8368
+ 6366 258
+ 575 575
+ 575 8373
+ 575 8374
+ 575 8375
+ 575 8376
+ 575 8377
+ 575 8378
+ 575 8379
+ 575 8380
+ 575 8381
+ 575 8382
+ 575 8383
+ 575 8384
+ 575 8385
+ 575 8386
+ 575 8387
+ 575 8388
+ 575 8389
+ 575 8390
+ 575 8391
+ 575 8392
+ 575 8393
+ 575 8394
+ 575 8395
+ 575 8396
+ 575 8397
+ 575 8398
+ 575 8399
+ 575 8400
+ 575 8401
+ 575 8402
+ 575 8403
+ 8404 575
= 8405 0
+ 6365 258
+ 258 8407
+ 8403 575
+ 575 8409
= 8410 6414
= 8409 0
+ 6364 258
+ 258 8413
+ 8402 575
+ 575 8415
= 8416 6414
= 8415 0
+ 6363 258
+ 258 8419
+ 8401 575
+ 575 8421
= 8422 6414
= 8421 0
+ 6362 258
+ 258 8425
+ 8400 575
+ 575 8427
= 8428 6414
= 8427 0
+ 6361 258
+ 258 8431
+ 8399 575
+ 575 8433
= 8434 6414
= 8433 0
+ 6360 258
+ 258 8437
+ 8398 575
+ 575 8439
= 8440 6414
= 8439 0
+ 6359 258
+ 258 8443
+ 8397 575
+ 575 8445
= 8446 6414
= 8445 0
+ 6358 258
+ 258 8449
+ 8396 575
+ 575 8451
= 8452 6414
= 8451 0
+ 6357 258
+ 258 8455
+ 8395 575
+ 575 8457
= 8458 6414
= 8457 0
+ 6356 258
+ 258 8461
+ 8394 575
+ 575 8463
= 8464 6414
= 8463 0
+ 6355 258
+ 258 8467
+ 8393 575
+ 575 8469
= 8470 6414
= 8469 0
+ 6354 258
+ 258 8473
+ 8392 575
+ 575 8475
= 8476 6414
= 8475 0
+ 6353 258
+ 258 8479
+ 8391 575
+ 575 8481
= 8482 6414
= 8481 0
+ 6352 258
+ 258 8485
+ 8390 575
+ 575 8487
= 8488 6414
= 8487 0
+ 6351 258
+ 258 8491
+ 8389 575
+ 575 8493
= 8494 6414
= 8493 0
+ 6350 258
+ 258 8497
+ 8388 575
+ 575 8499
= 8500 6414
= 8499 0
+ 6349 258
+ 258 8503
+ 8387 575
+ 575 8505
= 8506 6414
= 8505 0
+ 6348 258
+ 258 8509
+ 8386 575
+ 575 8511
= 8512 6414
= 8511 0
+ 6347 258
+ 258 8515
+ 8385 575
+ 575 8517
= 8518 6414
= 8517 0
+ 6346 258
+ 258 8521
+ 8384 575
+ 575 8523
= 8524 6414
= 8523 0
+ 6345 258
+ 258 8527
+ 8383 575
+ 575 8529
= 8530 6414
= 8529 0
+ 6344 258
+ 258 8533
+ 8382 575
+ 575 8535
= 8536 6414
= 8535 0
+ 6343 258
+ 258 8539
+ 8381 575
+ 575 8541
= 8542 6414
= 8541 0
+ 6342 258
+ 258 8545
+ 8380 575
+ 575 8547
= 8548 6414
= 8547 0
+ 6341 258
+ 258 8551
+ 8379 575
+ 575 8553
= 8554 6414
= 8553 0
+ 6340 258
+ 258 8557
+ 8378 575
+ 575 8559
= 8560 6414
= 8559 0
+ 6339 258
+ 258 8563
+ 8377 575
+ 575 8565
= 8566 6414
= 8565 0
+ 6338 258
+ 258 8569
+ 8376 575
+ 575 8571
= 8572 6414
= 8571 0
+ 6337 258
+ 258 8575
+ 8375 575
+ 575 8577
= 8578 6414
= 8577 0
+ 6336 258
+ 258 8581
+ 8374 575
+ 575 8583
= 8584 6414
= 8583 0
+ 6335 258
+ 258 8587
+ 8373 575
+ 575 8589
= 8590 6414
+ 8373 0
+ 575 6414
= 8592 8593
+ 582 8
+ 8595 0
+ 582 11
= 8596 8597
all 8598
spec 26 258 2665
spec 8599 258 8600
spec 8594 258 8601
refl 8588
law 8603
subst 8591 8587 6336 8602 8604
+ 8374 0
+ 575 8592
= 8606 8607
spec 8599 6335 8600
spec 8608 258 8609
subst 8586 8588 6337 8605 8610
refl 8582
law 8612
subst 8585 8581 6337 8611 8613
+ 8375 0
+ 575 8606
= 8615 8616
spec 8599 6336 8600
spec 8617 258 8618
subst 8580 8582 6338 8614 8619
refl 8576
law 8621
subst 8579 8575 6338 8620 8622
+ 8376 0
+ 575 8615
= 8624 8625
spec 8599 6337 8600
spec 8626 258 8627
subst 8574 8576 6339 8623 8628
refl 8570
law 8630
subst 8573 8569 6339 8629 8631
+ 8377 0
+ 575 8624
= 8633 8634
spec 8599 6338 8600
spec 8635 258 8636
subst 8568 8570 6340 8632 8637
refl 8564
law 8639
subst 8567 8563 6340 8638 8640
+ 8378 0
+ 575 8633
= 8642 8643
spec 8599 6339 8600
spec 8644 258 8645
subst 8562 8564 6341 8641 8646
refl 8558
law 8648
subst 8561 8557 6341 8647 8649
+ 8379 0
+ 575 8642
= 8651 8652
spec 8599 6340 8600
spec 8653 258 8654
subst 8556 8558 6342 8650 8655
refl 8552
law 8657
subst 8555 8551 6342 8656 8658
+ 8380 0
+ 575 8651
= 8660 8661
spec 8599 6341 8600
spec 8662 258 8663
subst 8550 8552 6343 8659 8664
refl 8546
law 8666
subst 8549 8545 6343 8665 8667
+ 8381 0
+ 575 8660
= 8669 8670
spec 8599 6342 8600
spec 8671 258 8672
subst 8544 8546 6344 8668 8673
refl 8540
law 8675
subst 8543 8539 6344 8674 8676
+ 8382 0
+ 575 8669
= 8678 8679
spec 8599 6343 8600
spec 8680 258 8681
subst 8538 8540 6345 8677 8682
refl 8534
law 8684
subst 8537 8533 6345 8683 8685
+ 8383 0
+ 575 8678
= 8687 8688
spec 8599 6344 8600
spec 8689 258 8690
subst 8532 8534 6346 8686 8691
refl 8528
law 8693
subst 8531 8527 6346 8692 8694
+ 8384 0
+ 575 8687
= 8696 8697
spec 8599 6345 8600
spec 8698 258 8699
subst 8526 8528 6347 8695 8700
refl 8522
law 8702
subst 8525 8521 6347 8701 8703
+ 8385 0
+ 575 8696
= 8705 8706
spec 8599 6346 8600
spec 8707 258 8708
subst 8520 8522 6348 8704 8709
refl 8516
law 8711
subst 8519 8515 6348 8710 8712
+ 8386 0
+ 575 8705
= 8714 8715
spec 8599 6347 8600
spec 8716 258 8717
subst 8514 8516 6349 8713 8718
refl 8510
law 8720
subst 8513 8509 6349 8719 8721
+ 8387 0
+ 575 8714
= 8723 8724
spec 8599 6348 8600
spec 8725 258 8726
subst 8508 8510 6350 8722 8727
refl 8504
law 8729
subst 8507 8503 6350 8728 8730
+ 8388 0
+ 575 8723
= 8732 8733
spec 8599 6349 8600
spec 8734 258 8735
subst 8502 8504 6351 8731 8736
refl 8498
law 8738
subst 8501 8497 6351 8737 8739
+ 8389 0
+ 575 8732
= 8741 8742
spec 8599 6350 8600
spec 8743 258 8744
subst 8496 8498 6352 8740 8745
refl 8492
law 8747
subst 8495 8491 6352 8746 8748
+ 8390 0
+ 575 8741
= 8750 8751
spec 8599 6351 8600
spec 8752 258 8753
subst 8490 8492 6353 8749 8754
refl 8486
law 8756
subst 8489 8485 6353 8755 8757
+ 8391 0
+ 575 8750
= 8759 8760
spec 8599 6352 8600
spec 8761 258 8762
subst 8484 8486 6354 8758 8763
refl 8480
law 8765
subst 8483 8479 6354 8764 8766
+ 8392 0
+ 575 8759
= 8768 8769
spec 8599 6353 8600
spec 8770 258 8771
subst 8478 8480 6355 8767 8772
refl 8474
law 8774
subst 8477 8473 6355 8773 8775
+ 8393 0
+ 575 8768
= 8777 8778
spec 8599 6354 8600
spec 8779 258 8780
subst 8472 8474 6356 8776 8781
refl 8468
law 8783
subst 8471 8467 6356 8782 8784
+ 8394 0
+ 575 8777
= 8786 8787
spec 8599 6355 8600
spec 8788 258 8789
subst 8466 8468 6357 8785 8790
refl 8462
law 8792
subst 8465 8461 6357 8791 8793
+ 8395 0
+ 575 8786
= 8795 8796
spec 8599 6356 8600
spec 8797 258 8798
subst 8460 8462 6358 8794 8799
refl 8456
law 8801
subst 8459 8455 6358 8800 8802
+ 8396 0
+ 575 8795
= 8804 8805
spec 8599 6357 8600
spec 8806 258 8807
subst 8454 8456 6359 8803 8808
refl 8450
law 8810
subst 8453 8449 6359 8809 8811
+ 8397 0
+ 575 8804
= 8813 8814
spec 8599 6358 8600
spec 8815 258 8816
subst 8448 8450 6360 8812 8817
refl 8444
law 8819
subst 8447 8443 6360 8818 8820
+ 8398 0
+ 575 8813
= 8822 8823
spec 8599 6359 8600
spec 8824 258 8825
subst 8442 8444 6361 8821 8826
refl 8438
law 8828
subst 8441 8437 6361 8827 8829
+ 8399 0
+ 575 8822
= 8831 8832
spec 8599 6360 8600
spec 8833 258 8834
subst 8436 8438 6362 8830 8835
refl 8432
law 8837
subst 8435 8431 6362 8836 8838
+ 8400 0
+ 575 8831
= 8840 8841
spec 8599 6361 8600
spec 8842 258 8843
subst 8430 8432 6363 8839 8844
refl 8426
law 8846
subst 8429 8425 6363 8845 8847
+ 8401 0
+ 575 8840
= 8849 8850
spec 8599 6362 8600
spec 8851 258 8852
subst 8424 8426 6364 8848 8853
refl 8420
law 8855
subst 8423 8419 6364 8854 8856
+ 8402 0
+ 575 8849
= 8858 8859
spec 8599 6363 8600
spec 8860 258 8861
subst 8418 8420 6365 8857 8862
refl 8414
law 8864
subst 8417 8413 6365 8863 8865
+ 8403 0
+ 575 8858
= 8867 8868
spec 8599 6364 8600
spec 8869 258 8870
subst 8412 8414 6366 8866 8871
refl 8408
law 8873
subst 8411 8407 6366 8872 8874
+ 8404 0
+ 575 8867
= 8876 8877
spec 8599 6365 8600
spec 8878 258 8879
subst 8406 8408 6367 8875 8880
+ 0 575
= 6191 8882
= 6033 0
= 6033 7204
refl 6057
law 8886
subst 8885 1615 6400 8363 8887
subst 8884 6406 6366 7188 8888
refl 6213
law 8890
subst 8883 6057 6366 8889 8891
subst 6331 8372 6367 8881 8892
subst 6331 6367 6167 8371 8893
mp 6330 6334 8894
mp 6196 6329 8895
mp 6154 6190 8896
mp 6154 6169 8897
= 6414 575
imp 8899 95
all 8900
imp 8901 95
= 6279 582
imp 8903 95
all 8904
imp 8905 95
+ 582 0
= 8907 8
imp 8908 95
all 8909
imp 8910 95
* 582 8
= 6160 8912
imp 8913 95
all 8914
imp 8915 95
imp 8911 8916
imp 8906 8917
= 6279 753
imp 8919 95
all 8920
imp 8921 95
* 1621 20
+ 8923 0
* 753 8
= 8924 8925
imp 8926 95
all 8927
imp 8928 95
imp 114 8929
imp 8922 8930
all 8931
= 6279 118
imp 8933 95
all 8934
imp 8935 95
= 8924 154
imp 8937 95
all 8938
imp 8939 95
imp 114 8940
imp 8936 8941
all 8942
all 8943
spec 163 1621 2665
spec 8944 258 8945
spec 8932 258 8946
spec 8918 258 8947
mp 6283 8948 2665
spec 98 258 2665
mp 8902 8949 8950
mp 6150 8898 8951
mp 6039 6144 8952
= 5123 5123
= 5990 0
imp 8955 6009
spec 116 5123 2665
spec 8956 5123 8957
refl 5123
law 8959
mp 8954 8958 8960
mp 6121 8953 8961
mp 6039 6117 8962
mp 5999 6032 8963
imp 5098 95
imp 5995 8965
imp 8966 95
= 1484 1990
imp 8968 95
all 8969
imp 8970 95
= 5107 1489
imp 8972 95
all 8973
imp 8974 95
imp 8975 95
imp 8971 8976
imp 8977 95
imp 8978 8971
spec 2135 2186 2665
spec 8979 258 8980
mp 8967 8981 2665
mp 5995 8964 8982
mp 5407 5989 8983
intro 8984
mp 2180 2665 2665
intro 8986
intro 8987
mp 2182 2665 8988
intro 8989
dne 8990
mp 2180 8985 8991
intro 8992
mp 2174 2665 2665
intro 8994
intro 8995
mp 2182 2665 8996
intro 8997
dne 8998
mp 2174 8993 8999
intro 9000
mp 2183 9001 2665
mp 5400 2665 9002
intro 9003
gen 9004
mp 2185 5394 9005
intro 9006
dne 9007
intro 9008
intro 9009
intro 9010
intro 9011
intro 9012
intro 9013
intro 9014
intro 9015
gen 9016
gen 9017
gen 9018
gen 9019
gen 9020
gen 9021
intro 9022
mp 1488 2665 2665
intro 9024
intro 9025
mp 1495 2665 9026
intro 9027
dne 9028
intro 9029
gen 9030
gen 9031
mp 2136 9023 9032
intro 9033
* 20 9
= 9035 0
+ 70 8
+ 75 20
= 0 9038
= 9038 45
* 0 20
= 76 9041
spec 72 8 2665
spec 9042 0 9043
refl 2130
law 9045
subst 9040 65 70 9044 9046
subst 9039 2130 9037 9047 9046
* 8 295
* 20 6715
= 9050 0
+ 8 70
= 28 45
spec 18 8 2665
spec 9053 70 9054
* 8 57
+ 9056 65
* 20 57
+ 9058 75
= 9059 0
+ 8 65
+ 20 75
= 9062 28
refl 9061
law 9064
subst 9063 65 70 9044 9065
+ 0 75
= 9059 9067
spec 59 8 2665
refl 9057
law 9070
subst 9068 9056 8 9069 9071
subst 9060 9061 9052 9066 9072
* 20 295
+ 9058 76
= 9074 9075
* 118 11
+ 154 317
= 9077 9078
all 9079
spec 80 8 2665
spec 9080 57 9081
spec 9076 0 9082
subst 9051 9057 9052 9073 9083
subst 9051 9052 9037 9055 9084
= 9035 76
= 9 0
spec 18 0 2665
spec 17 57 9088
+ 8 57
= 0 9090
= 9090 0
s 2
+ 8 1
s 9094
= 9095 199
add0 0
law 9097
refl 9093
law 9099
subst 9096 2 0 9098 9100
addS 0 1
law 9102
subst 9092 9093 199 9101 9103
refl 1335
law 9105
subst 9091 1335 199 9104 9106
subst 9087 1335 295 9089 9107
refl 2129
law 9109
subst 9086 199 295 9108 9110
subst 9036 9049 9037 9085 9111
subst 9036 9037 2130 9048 9112
gen 9113
gen 9114
mp 2133 9034 9115
intro 9116
= 2127 0
* 222 2123
* 1424 57
+ 9119 9120
= 9121 0
+ 1598 1424
= 9123 0
+ 1599 0
= 2125 9125
refl 2125
law 9127
subst 9126 1424 1424 3712 9128
+ 0 1424
= 9123 9130
= 0 1599
spec 3 1598 2665
refl 1599
law 9134
subst 9132 1599 1598 9133 9135
refl 9123
law 9137
subst 9131 1598 1599 9136 9138
subst 9124 2125 2125 9129 9139
subst 9124 2125 1613 2665 9140
+ 1598 9120
+ 1598 0
= 9142 9143
spec 59 1424 2665
refl 9142
law 9146
subst 9144 9120 1424 9145 9147
+ 0 9120
= 9121 9149
= 9119 1351
refl 9119
law 9152
subst 9151 2123 1518 2665 9153
refl 9121
law 9155
subst 9150 9119 1598 9154 9156
subst 9122 9142 9123 9148 9157
subst 9122 9123 1613 9141 9158
+ 1415 0
* 1424 9160
+ 9119 6085
= 9161 9162
* 1424 1363
* 1424 8
* 222 9165
+ 9166 6085
= 9164 9167
all 9168
spec 1369 1424 2665
spec 9169 1412 9170
spec 9163 57 9171
subst 9118 9121 1613 9159 9172
= 2127 6085
refl 2127
law 9175
subst 9174 1421 1421 3032 9176
subst 9118 2127 1613 9173 9177
mp 2128 9117 9178
intro 9179
= 2125 0
* 222 1522
+ 9182 4919
= 9183 0
= 0 1613
refl 1613
law 9186
subst 9185 1613 1613 9187 9187
+ 1384 4919
+ 1384 0
= 9189 9190
refl 9189
law 9192
subst 9191 4919 57 4920 9193
+ 0 4919
= 9183 9195
= 9182 1351
refl 9182
law 9198
subst 9197 1522 1381 2665 9199
refl 9183
law 9201
subst 9196 9182 1384 9200 9202
subst 9184 9189 1613 9194 9203
subst 9184 1613 1613 9188 9204
+ 1358 0
+ 1599 9206
+ 9182 5
= 9207 9208
+ 1598 8
+ 9210 9206
+ 9182 11
= 9211 9212
all 9213
+ 9210 1341
+ 1518 20
* 222 9216
+ 9217 11
= 9215 9218
all 9219
all 9220
spec 1349 1518 2665
spec 9221 57 9222
spec 9214 1 9223
spec 9209 57 9224
subst 9181 9183 1613 9205 9225
= 2125 9130
subst 9227 1599 1599 9135 9128
subst 9181 2125 2125 9129 9228
subst 9181 2125 1613 9226 9229
mp 2126 9180 9230
intro 9231
= 2123 0
* 222 2121
+ 9234 9120
= 9235 0
+ 1501 1424
= 9237 0
+ 1502 0
= 1714 9239
refl 1714
law 9241
subst 9240 1424 1424 3712 9242
= 9237 9130
= 0 1502
spec 3 1501 2665
refl 1502
law 9247
subst 9245 1502 1501 9246 9248
refl 9237
law 9250
subst 9244 1501 1502 9249 9251
subst 9238 1714 1714 9243 9252
subst 9238 1714 1518 2665 9253
+ 1501 9120
+ 1501 0
= 9255 9256
refl 9255
law 9258
subst 9257 9120 1424 9145 9259
= 9235 9149
= 9234 1351
refl 9234
law 9263
subst 9262 2121 1436 2665 9264
refl 9235
law 9266
subst 9261 9234 1501 9265 9267
subst 9236 9255 9237 9260 9268
subst 9236 9237 1518 9254 9269
+ 1372 0
* 1424 9271
+ 9234 6085
= 9272 9273
spec 9169 1359 9170
spec 9274 57 9275
subst 9233 9235 1518 9270 9276
= 2123 6085
refl 2123
law 9279
subst 9278 1412 1412 3017 9280
subst 9233 2123 1518 9277 9281
mp 2124 9232 9282
intro 9283
= 2121 0
* 222 9120
* 1424 1
+ 9286 9287
= 9288 0
spec 3 1435 2665
subst 4081 1436 1435 9290 3911
subst 3909 1435 1436 9291 3911
subst 3902 3903 3903 3908 9292
subst 3902 3903 1436 3904 9293
+ 1435 9287
+ 1435 0
= 9295 9296
spec 52 1424 2665
refl 9295
law 9299
subst 9297 9287 1 9298 9300
+ 0 9287
= 9288 9302
= 9286 1351
refl 9286
law 9305
subst 9304 9120 1424 9145 9306
refl 9288
law 9308
subst 9303 9286 1435 9307 9309
subst 9289 9295 1436 9301 9310
subst 9289 1436 1436 9294 9311
* 1424 9206
+ 9286 6085
= 9313 9314
spec 9169 57 9170
spec 9315 1 9316
subst 9285 9288 1436 9312 9317
= 2121 6085
refl 2121
law 9320
subst 9319 1359 1359 2811 9321
subst 9285 2121 1436 9318 9322
mp 2122 9284 9323
intro 9324
* 8 133
+ 9326 0
= 9327 118
imp 9328 95
all 9329
imp 9330 95
= 2102 9326
imp 9332 95
all 9333
imp 9334 95
* 786 582
* 9336 258
+ 9337 0
* 20 258
= 9338 9339
imp 9340 95
all 9341
imp 9342 95
+ 9339 0
= 9344 8
imp 9345 95
all 9346
imp 9347 95
= 9338 8
imp 9349 95
all 9350
imp 9351 95
imp 9348 9352
imp 9343 9353
* 2061 753
* 9355 575
+ 9356 0
= 9357 20
imp 9358 95
all 9359
imp 9360 95
= 9357 8
imp 9362 95
all 9363
imp 9364 95
imp 114 9365
imp 9361 9366
all 9367
* 582 258
* 9369 118
spec 131 9370 2665
spec 9368 1021 9371
spec 9354 20 9372
= 134 133
imp 9374 95
all 9375
imp 9376 95
+ 9336 0
= 9378 20
imp 9379 95
all 9380
imp 9381 95
+ 258 0
= 9383 8
imp 9384 95
all 9385
imp 9386 95
= 9338 75
imp 9388 95
all 9389
imp 9390 95
imp 9387 9391
imp 9382 9392
+ 9355 0
= 9394 118
imp 9395 95
all 9396
imp 9397 95
* 9355 20
+ 9399 0
= 9400 154
imp 9401 95
all 9402
imp 9403 95
imp 114 9404
imp 9398 9405
all 9406
* 2276 786
+ 9408 0
= 9409 118
imp 9410 95
all 9411
imp 9412 95
* 9408 20
+ 9414 0
= 9415 154
imp 9416 95
all 9417
imp 9418 95
imp 114 9419
imp 9413 9420
all 9421
all 9422
spec 163 9369 2665
spec 9423 0 9424
spec 9407 118 9425
spec 9393 118 9426
mp 2094 9427 2665
spec 98 118 2665
mp 9377 9428 9429
mp 9335 9373 9430
= 175 2411
imp 9432 95
all 9433
imp 9434 95
imp 9435 1256
all 9436
all 9437
s 2228
* 9439 8
s 9440
= 1213 9441
imp 9442 95
all 9443
imp 9444 95
* 0 9441
+ 9446 258
= 20 9447
imp 9448 95
all 9449
imp 9450 95
imp 9451 95
imp 9445 9452
imp 9453 95
imp 9454 95
imp 9438 9455
imp 9456 95
imp 9457 95
imp 238 9458
imp 9459 95
imp 9460 95
all 9461
imp 9462 95
imp 9463 95
all 9464
imp 9465 95
+ 575 1193
= 175 9467
imp 9468 95
all 9469
imp 9470 95
imp 9471 1256
all 9472
all 9473
* 118 575
s 9475
+ 9476 0
+ 133 2348
s 9478
* 9479 8
s 9480
= 9477 9481
imp 9482 95
all 9483
imp 9484 95
* 0 9481
+ 9486 9475
= 20 9487
imp 9488 95
all 9489
imp 9490 95
imp 9491 95
imp 9485 9492
imp 9493 95
imp 9494 95
imp 9474 9495
imp 9496 95
imp 9497 95
imp 238 9498
imp 9499 95
imp 9500 95
all 9501
imp 9502 95
imp 9503 95
all 9504
imp 9505 95
+ 20 1271
+ 9507 0
= 9508 1990
imp 9509 95
all 9510
imp 9511 95
= 295 222
imp 9513 95
all 9514
imp 9515 95
+ 118 2186
+ 9517 0
= 9518 1193
imp 9519 95
all 9520
imp 9521 95
+ 582 2228
= 175 9523
imp 9524 95
all 9525
imp 9526 95
imp 9527 1256
all 9528
all 9529
* 133 582
s 9531
+ 9532 0
+ 258 1990
s 9534
* 9535 8
s 9536
= 9533 9537
imp 9538 95
all 9539
imp 9540 95
* 0 9537
+ 9542 9531
= 20 9543
imp 9544 95
all 9545
imp 9546 95
imp 9547 95
imp 9541 9548
imp 9549 95
imp 9550 95
imp 9530 9551
imp 9552 95
imp 9553 95
imp 238 9554
imp 9555 95
imp 9556 95
all 9557
imp 9558 95
imp 9559 95
all 9560
imp 9561 95
= 175 2519
imp 9563 95
all 9564
imp 9565 95
imp 9566 1256
all 9567
all 9568
s 2277
* 9570 8
s 9571
= 728 9572
imp 9573 95
all 9574
imp 9575 95
* 0 9572
+ 9577 118
= 20 9578
imp 9579 95
all 9580
imp 9581 95
imp 9582 95
imp 9576 9583
imp 9584 95
imp 9585 95
imp 9569 9586
imp 9587 95
imp 9588 95
imp 238 9589
imp 9590 95
imp 9591 95
all 9592
imp 9593 95
imp 9594 95
all 9595
imp 9596 95
imp 9597 9348
imp 9562 9598
imp 9522 9599
imp 9516 9600
+ 9478 0
= 9602 2228
imp 9603 95
all 9604
imp 9605 95
+ 753 2277
= 175 9607
imp 9608 95
all 9609
imp 9610 95
imp 9611 1256
all 9612
all 9613
s 9467
* 9615 8
s 9616
= 625 9617
imp 9618 95
all 9619
imp 9620 95
* 0 9617
+ 9622 133
= 20 9623
imp 9624 95
all 9625
imp 9626 95
imp 9627 95
imp 9621 9628
imp 9629 95
imp 9630 95
imp 9614 9631
imp 9632 95
imp 9633 95
imp 238 9634
imp 9635 95
imp 9636 95
all 9637
imp 9638 95
imp 9639 95
all 9640
imp 9641 95
= 175 2611
imp 9643 95
all 9644
imp 9645 95
imp 9646 1256
all 9647
all 9648
s 2411
* 9650 8
s 9651
= 728 9652
imp 9653 95
all 9654
imp 9655 95
* 0 9652
+ 9657 118
= 20 9658
imp 9659 95
all 9660
imp 9661 95
imp 9662 95
imp 9656 9663
imp 9664 95
imp 9665 95
imp 9649 9666
imp 9667 95
imp 9668 95
imp 238 9669
imp 9670 95
imp 9671 95
all 9672
imp 9673 95
imp 9674 95
all 9675
imp 9676 95
imp 9677 114
imp 9642 9678
imp 9606 9679
imp 9516 9680
all 9681
+ 9534 0
= 9683 118
imp 9684 95
all 9685
imp 9686 95
+ 786 2411
= 175 9688
imp 9689 95
all 9690
imp 9691 95
imp 9692 1256
all 9693
all 9694
s 9523
* 9696 8
s 9697
= 625 9698
imp 9699 95
all 9700
imp 9701 95
* 0 9698
+ 9703 133
= 20 9704
imp 9705 95
all 9706
imp 9707 95
imp 9708 95
imp 9702 9709
imp 9710 95
imp 9711 95
imp 9695 9712
imp 9713 95
imp 9714 95
imp 238 9715
imp 9716 95
imp 9717 95
all 9718
imp 9719 95
imp 9720 95
all 9721
imp 9722 95
imp 974 1256
all 9724
all 9725
imp 9726 1009
imp 9727 95
imp 9728 95
imp 238 9729
imp 9730 95
imp 9731 95
all 9732
imp 9733 95
imp 9734 95
all 9735
imp 9736 95
imp 9737 114
imp 9723 9738
imp 9687 9739
imp 9516 9740
all 9741
all 9742
imp 1192 1256
all 9744
all 9745
imp 9746 1770
imp 9747 95
imp 9748 95
imp 238 9749
imp 9750 95
imp 9751 95
all 9752
imp 9753 95
imp 9754 95
all 9755
imp 9756 95
imp 9757 9738
imp 138 9758
imp 9516 9759
all 9760
all 9761
all 9762
* 222 133
+ 8 9764
spec 1817 222 2665
spec 9763 9765 9766
spec 9743 2348 9767
spec 9682 1021 9768
spec 9601 20 9769
spec 299 57 2665
mp 9516 9770 9771
* 1426 9507
+ 9773 0
* 1426 1990
= 9774 9775
imp 9776 95
all 9777
imp 9778 95
* 1426 9517
+ 9780 0
= 9781 4775
imp 9782 95
all 9783
imp 9784 95
= 9518 8
imp 9786 95
all 9787
imp 9788 95
imp 9785 9789
imp 1983 9790
= 2096 4775
imp 9792 95
all 9793
imp 9794 95
imp 9795 114
imp 1983 9796
all 9797
spec 1848 1426 2665
spec 9798 9765 9799
spec 9791 2348 9800
spec 299 222 2665
mp 1983 9801 9802
* 222 1988
+ 2095 9804
+ 9805 0
= 9806 9775
imp 9807 95
all 9808
imp 9809 95
= 9774 9805
imp 9811 95
all 9812
imp 9813 95
* 1426 118
* 222 5459
+ 9815 9816
= 9781 9817
imp 9818 95
all 9819
imp 9820 95
+ 9817 0
= 9822 8
imp 9823 95
all 9824
imp 9825 95
= 9781 8
imp 9827 95
all 9828
imp 9829 95
imp 9826 9830
imp 9821 9831
* 1426 2348
* 1426 9478
+ 9834 0
= 9835 20
imp 9836 95
all 9837
imp 9838 95
= 9835 8
imp 9840 95
all 9841
imp 9842 95
imp 114 9843
imp 9839 9844
all 9845
* 1426 133
* 222 9847
+ 4775 9848
* 1426 9765
spec 131 9850 2665
spec 9846 9849 9851
spec 9832 9833 9852
= 9850 9849
= 9773 0
imp 9855 9830
spec 116 9850 2665
spec 9856 9849 9857
+ 133 133
+ 133 9859
+ 133 9860
+ 133 9861
+ 133 9862
+ 8 9863
+ 8 9864
+ 8 9865
= 0 9805
= 9805 0
+ 8 8
+ 8 9869
+ 9870 9863
+ 20 20
+ 20 9872
+ 9873 6339
= 9874 0
+ 9869 9863
+ 8 9876
+ 9872 6339
+ 20 9878
= 9879 28
+ 9872 0
+ 20 28
= 9881 9882
+ 118 11
= 165 9884
all 9885
spec 26 8 2665
spec 9886 8 9887
spec 9883 9863 9888
refl 9877
law 9890
subst 9880 9876 9865 9889 9891
+ 9873 0
+ 20 9881
= 9893 9894
spec 9886 9869 9887
spec 9895 9863 9896
subst 9875 9877 9866 9892 9897
+ 9870 9848
+ 9873 9804
= 9900 9893
= 9804 0
* 1357 9860
* 1357 6336
= 9904 0
+ 9860 9860
+ 6336 6336
= 9907 0
+ 9859 9860
+ 133 9909
+ 6335 6336
+ 258 9911
= 9912 9383
+ 6335 0
+ 258 9383
= 9914 9915
+ 575 8
+ 9917 0
+ 575 11
= 9918 9919
all 9920
spec 26 133 2665
spec 9921 133 9922
spec 9916 9860 9923
refl 9910
law 9925
subst 9913 9909 9862 9924 9926
+ 6336 0
+ 258 9914
= 9928 9929
spec 9921 9859 9922
spec 9930 9860 9931
subst 9908 9910 9863 9927 9932
* 57 9860
+ 9934 9934
* 57 6336
+ 9936 9936
= 9937 0
+ 9860 9934
+ 6336 9936
= 9940 9928
= 9936 0
* 57 133
* 57 9859
+ 9943 9944
* 57 6335
+ 6405 9946
= 9947 0
+ 133 9944
+ 258 9946
= 9950 9383
= 9946 0
+ 9943 9943
= 6696 0
+ 133 9943
= 6699 9383
spec 62 133 2665
refl 9955
law 9958
subst 9956 9943 133 9957 9959
+ 0 6405
= 6696 9961
refl 9953
law 9963
subst 9962 9943 133 9957 9964
subst 9954 9955 9859 9960 9965
* 57 9383
+ 6405 61
= 9967 9968
* 57 11
+ 224 61
= 9970 9971
all 9972
spec 80 57 2665
spec 9973 133 9974
spec 9969 133 9975
subst 9952 9953 9859 9966 9976
refl 9949
law 9978
subst 9951 9944 9859 9977 9979
+ 0 9946
= 9947 9981
refl 9945
law 9983
subst 9982 9943 133 9957 9984
subst 9948 9949 9860 9980 9985
spec 9969 9859 9975
subst 9942 9945 9860 9986 9987
refl 9939
law 9989
subst 9941 9934 9860 9988 9990
+ 0 9936
= 9937 9992
refl 9935
law 9994
subst 9993 9934 9860 9988 9995
subst 9938 9939 9906 9991 9996
spec 6714 9860 6721
subst 9905 9935 9906 9997 9998
subst 9905 9906 9863 9933 9999
* 1357 9847
* 1357 1988
= 10002 6712
= 1988 0
* 6370 133
= 6678 0
* 1357 133
+ 9943 10007
= 6688 0
+ 133 10007
= 6692 9383
= 6687 0
spec 6714 133 6721
subst 10012 9953 9859 9966 10013
refl 10010
law 10015
subst 10011 10007 9859 10014 10016
+ 0 6687
= 6688 10018
refl 10008
law 10020
subst 10019 9943 133 9957 10021
subst 10009 10010 9860 10017 10022
spec 6735 133 6736
subst 10006 10008 9860 10023 10024
* 0 258
= 1988 10026
refl 9847
law 10028
subst 10027 1426 6370 8217 10029
subst 10004 10005 9860 10025 10030
refl 10001
law 10032
subst 10003 9847 9860 10031 10033
* 0 1988
= 9804 10035
refl 9848
law 10037
subst 10036 222 1357 8212 10038
subst 9902 10001 9903 10034 10039
subst 9902 9903 9863 10000 10040
refl 9899
law 10042
subst 9901 9848 9863 10041 10043
+ 0 9804
= 9805 10045
= 2095 0
* 6370 8
* 6370 20
= 10049 0
* 1357 8
+ 224 10051
* 57 20
* 1357 20
+ 10053 10054
= 10055 0
+ 8 10051
+ 20 10054
= 10058 28
= 10054 0
+ 224 224
+ 10053 10053
= 10062 0
+ 8 224
+ 20 10053
= 10065 28
spec 62 8 2665
refl 10064
law 10068
subst 10066 224 8 10067 10069
+ 0 10053
= 10062 10071
refl 10061
law 10073
subst 10072 224 8 10067 10074
subst 10063 10064 9869 10070 10075
spec 6714 8 6721
subst 10060 10061 9869 10076 10077
refl 10057
law 10079
subst 10059 10051 9869 10078 10080
+ 0 10054
= 10055 10082
refl 10052
law 10084
subst 10083 224 8 10067 10085
subst 10056 10057 9870 10081 10086
spec 6735 8 6736
subst 10050 10052 9870 10087 10088
= 2095 9041
refl 4775
law 10091
subst 10090 1426 6370 8217 10092
subst 10047 10048 9870 10089 10093
refl 9849
law 10095
subst 10046 4775 9870 10094 10096
subst 9868 9899 9871 10044 10097
subst 9868 9871 9866 9898 10098
subst 9867 9849 9866 10099 10096
+ 8 9859
* 6370 10101
+ 20 6335
* 6370 10103
= 10104 0
+ 8 9861
+ 8 10106
+ 10101 10107
+ 20 6337
+ 20 10109
+ 10103 10110
= 10111 0
+ 9859 10107
+ 8 10113
+ 6335 10110
+ 20 10115
= 10116 28
= 10115 0
+ 8 9862
+ 8 10119
+ 133 10120
+ 20 6338
+ 20 10122
+ 258 10123
= 10124 0
+ 133 10119
+ 8 10126
+ 258 10122
+ 20 10128
= 10129 28
+ 258 28
+ 20 9383
= 10131 10132
+ 8 6414
= 9919 10134
all 10135
spec 37 133 2665
spec 10136 8 10137
spec 10133 9862 10138
refl 10127
law 10140
subst 10130 10126 9864 10139 10141
spec 10133 10119 10138
subst 10125 10127 9865 10142 10143
+ 133 10107
+ 133 10145
+ 258 10110
+ 258 10147
= 10148 9383
= 10147 0
+ 133 10106
+ 8 10151
+ 258 10109
+ 20 10153
= 10154 28
spec 10133 9861 10138
refl 10152
law 10157
subst 10155 10151 10119 10156 10158
spec 10133 10106 10138
subst 10150 10152 10120 10159 10160
refl 10146
law 10162
subst 10149 10145 10120 10161 10163
spec 9916 10107 9923
subst 10118 10146 10121 10164 10165
subst 10118 10121 9865 10144 10166
refl 10114
law 10168
subst 10117 10113 9865 10167 10169
+ 10103 0
+ 20 9914
= 10171 10172
spec 9886 9859 9887
spec 10173 10107 10174
subst 10112 10114 9866 10170 10175
* 57 10101
* 1357 10101
+ 10177 10178
* 57 10103
* 1357 10103
+ 10180 10181
= 10182 0
+ 10101 10178
+ 10103 10181
= 10185 10171
= 10181 0
+ 10101 10101
+ 10103 10103
= 10189 0
+ 9859 10101
+ 8 10191
+ 6335 10103
+ 20 10193
= 10194 28
= 10193 0
+ 8 9860
+ 133 10197
spec 10133 9860 10138
+ 133 10101
+ 133 10200
+ 258 10103
+ 258 10202
= 10203 9383
spec 10133 9859 10138
refl 10201
law 10206
subst 10204 10200 10197 10205 10207
spec 9916 10101 9923
subst 10196 10201 10198 10208 10209
subst 10196 10198 10106 10199 10210
refl 10192
law 10212
subst 10195 10191 10106 10211 10213
spec 10173 10101 10174
subst 10190 10192 10107 10214 10215
+ 10177 10177
+ 10180 10180
= 10218 0
+ 10101 10177
+ 10103 10180
= 10221 10171
= 10180 0
+ 224 9944
+ 10053 9946
= 10225 0
+ 8 9944
+ 20 9946
= 10228 28
refl 10227
law 10230
subst 10229 9944 9859 9977 10231
= 10225 9981
refl 10224
law 10234
subst 10233 224 8 10067 10235
subst 10226 10227 10101 10232 10236
* 57 28
+ 10053 61
= 10238 10239
spec 9973 8 9974
spec 10240 9859 10241
subst 10223 10224 10101 10237 10242
refl 10220
law 10244
subst 10222 10177 10101 10243 10245
+ 0 10180
= 10218 10247
refl 10217
law 10249
subst 10248 10177 10101 10243 10250
subst 10219 10220 10188 10246 10251
spec 6714 10101 6721
subst 10187 10217 10188 10252 10253
subst 10187 10188 10107 10216 10254
refl 10184
law 10256
subst 10186 10178 10107 10255 10257
+ 0 10181
= 10182 10259
refl 10179
law 10261
subst 10260 10177 10101 10243 10262
subst 10183 10184 10108 10258 10263
spec 6735 10101 6736
subst 10105 10179 10108 10264 10265
subst 10105 10108 9866 10176 10266
* 6370 9765
* 6370 9507
= 10269 6733
= 9507 28
= 1271 0
= 1271 10026
refl 9764
law 10274
subst 10273 222 1357 8212 10275
subst 10272 10007 9859 10014 10276
refl 9765
law 10278
subst 10271 9764 9859 10277 10279
refl 10268
law 10281
subst 10270 9765 10101 10280 10282
* 0 9507
= 9773 10284
refl 9850
law 10286
subst 10285 1426 6370 8217 10287
subst 9855 10268 10102 10283 10288
subst 9855 10102 9866 10267 10289
subst 9855 9866 9849 10100 10290
mp 9854 9858 10291
mp 9814 9853 10292
* 222 1990
+ 1990 10294
+ 10295 0
= 10296 9775
imp 10297 95
all 10298
imp 10299 95
= 9806 10295
imp 10301 95
all 10302
imp 10303 95
* 222 1193
+ 1193 10305
= 9822 10306
imp 10307 95
all 10308
imp 10309 95
+ 10306 0
= 10311 8
imp 10312 95
all 10313
imp 10314 95
imp 10315 9826
imp 10310 10316
* 222 5507
+ 9847 10318
+ 10319 0
= 10320 20
imp 10321 95
all 10322
imp 10323 95
= 10320 8
imp 10325 95
all 10326
imp 10327 95
imp 114 10328
imp 10324 10329
all 10330
* 222 2348
+ 2348 10332
spec 131 9849 2665
spec 10331 10333 10334
spec 10317 9833 10335
+ 9804 0
= 10337 10294
imp 10338 95
all 10339
imp 10340 95
+ 9815 0
= 10342 1193
imp 10343 95
all 10344
imp 10345 95
+ 9816 0
= 10347 8
imp 10348 95
all 10349
imp 10350 95
+ 1193 8
= 9822 10352
imp 10353 95
all 10354
imp 10355 95
imp 10351 10356
imp 10346 10357
+ 9847 0
= 10359 2228
imp 10360 95
all 10361
imp 10362 95
+ 9847 20
+ 10364 0
+ 2228 8
= 10365 10366
imp 10367 95
all 10368
imp 10369 95
imp 114 10370
imp 10363 10371
all 10372
= 1989 118
imp 10374 95
all 10375
imp 10376 95
+ 1988 20
+ 10378 0
= 10379 141
imp 10380 95
all 10381
imp 10382 95
imp 114 10383
imp 10377 10384
all 10385
all 10386
spec 150 4775 2665
spec 10387 2348 10388
spec 10373 9848 10389
spec 10358 10332 10390
mp 2100 10391 2665
all 1992
imp 10393 95
= 223 222
imp 10395 95
all 10396
imp 10397 95
= 5460 8
imp 10399 95
all 10400
imp 10401 95
= 10347 1362
imp 10403 95
all 10404
imp 10405 95
imp 10402 10406
imp 10398 10407
= 1341 1362
imp 10409 95
all 10410
imp 10411 95
imp 114 10412
imp 10398 10413
all 10414
= 223 118
imp 10416 95
all 10417
imp 10418 95
= 1341 154
imp 10420 95
all 10421
imp 10422 95
imp 114 10423
imp 10419 10424
all 10425
all 10426
spec 163 222 2665
spec 10427 222 10428
spec 10415 9847 10429
spec 10408 2348 10430
spec 98 222 2665
mp 10398 10431 10432
imp 1977 197
+ 4775 0
= 10435 1193
imp 10436 95
imp 1987 10437
imp 10438 95
imp 10439 95
all 10440
imp 10441 95
imp 1983 10442
imp 10443 95
imp 10434 10444
imp 10445 95
all 10437
imp 10447 95
imp 10446 10448
= 1850 2228
imp 10450 95
imp 486 10451
imp 10452 95
imp 10453 95
all 10454
imp 10455 95
imp 304 10456
imp 10457 95
imp 1966 10458
imp 10459 95
all 10451
imp 10461 95
imp 10460 10462
all 10463
spec 1975 2348 2665
spec 10464 1426 10465
spec 10449 133 10466
mp 2001 10467 2665
mp 10394 10433 10468
mp 10341 10392 10469
mp 10304 10336 10470
= 10333 9833
= 10295 0
imp 10473 10315
spec 116 10333 2665
spec 10474 9833 10475
+ 582 582
+ 582 10477
+ 582 10478
+ 582 10479
+ 582 10480
= 0 9775
= 9775 0
* 6370 10477
+ 753 753
* 6370 10485
= 10486 0
+ 10477 10479
+ 10485 0
+ 753 0
+ 753 10490
= 10489 10491
+ 786 8
+ 10493 0
+ 786 11
= 10494 10495
all 10496
spec 26 582 2665
spec 10497 582 10498
spec 10492 10479 10499
* 57 10477
* 1357 10477
+ 10501 10502
* 57 10485
* 1357 10485
+ 10504 10505
= 10506 0
+ 10477 10502
+ 10485 10505
= 10509 10489
= 10505 0
+ 10477 10477
spec 10492 10477 10499
+ 10501 10501
+ 10504 10504
= 10515 0
+ 10477 10501
+ 10485 10504
= 10518 10489
= 10504 0
* 57 582
+ 10521 10521
* 57 753
+ 10523 10523
= 10524 0
+ 582 10521
+ 753 10523
= 10527 10490
spec 62 582 2665
refl 10526
law 10530
subst 10528 10521 582 10529 10531
+ 0 10523
= 10524 10533
refl 10522
law 10535
subst 10534 10521 582 10529 10536
subst 10525 10526 10477 10532 10537
* 57 10490
+ 10523 61
= 10539 10540
spec 9973 582 9974
spec 10541 582 10542
subst 10520 10522 10477 10538 10543
refl 10517
law 10545
subst 10519 10501 10477 10544 10546
+ 0 10504
= 10515 10548
refl 10514
law 10550
subst 10549 10501 10477 10544 10551
subst 10516 10517 10512 10547 10552
spec 6714 10477 6721
subst 10511 10514 10512 10553 10554
subst 10511 10512 10479 10513 10555
refl 10508
law 10557
subst 10510 10502 10479 10556 10558
+ 0 10505
= 10506 10560
refl 10503
law 10562
subst 10561 10501 10477 10544 10563
subst 10507 10508 10488 10559 10564
spec 6735 10477 6736
subst 10487 10503 10488 10565 10566
subst 10487 10488 10481 10500 10567
* 6370 2348
* 6370 1990
= 10570 6733
= 1990 0
* 1357 582
* 1357 753
= 10574 0
spec 6714 582 6721
subst 10575 10522 10477 10538 10576
* 0 753
= 1990 10578
refl 2348
law 10580
subst 10579 222 1357 8212 10581
subst 10572 10573 10477 10577 10582
refl 10569
law 10584
subst 10571 2348 10477 10583 10585
* 0 1990
= 9775 10587
refl 9833
law 10589
subst 10588 1426 6370 8217 10590
subst 10483 10569 10484 10586 10591
subst 10483 10484 10481 10568 10592
subst 10482 9833 10481 10593 10590
+ 10477 10332
+ 10485 10294
= 10596 10489
= 10294 0
* 1357 2348
* 1357 1990
= 10600 6712
refl 10599
law 10602
subst 10601 2348 10477 10583 10603
= 10294 10587
refl 10332
law 10606
subst 10605 222 1357 8212 10607
subst 10598 10599 10502 10604 10608
subst 10598 10502 10479 10556 10609
refl 10595
law 10611
subst 10597 10332 10479 10610 10612
+ 0 10294
= 10295 10614
refl 10333
law 10616
subst 10615 2348 10477 10583 10617
subst 10473 10595 10488 10613 10618
subst 10473 10488 10481 10500 10619
subst 10473 10481 9833 10594 10620
mp 10472 10476 10621
mp 10300 10471 10622
mp 9810 10293 10623
mp 9779 9803 10624
mp 9512 9772 10625
= 175 1193
imp 10627 95
all 10628
imp 10629 95
imp 10630 1256
all 10631
all 10632
* 5067 8
s 10634
= 2025 10635
imp 10636 95
all 10637
imp 10638 95
* 0 10635
+ 10640 575
= 20 10641
imp 10642 95
all 10643
imp 10644 95
imp 10645 95
imp 10639 10646
imp 10647 95
imp 10648 95
imp 10633 10649
imp 10650 95
imp 10651 95
imp 238 10652
imp 10653 95
imp 10654 95
all 10655
imp 10656 95
imp 10657 95
all 10658
imp 10659 95
= 175 2228
imp 10661 95
all 10662
imp 10663 95
imp 10664 1256
all 10665
all 10666
* 5106 8
s 10668
= 728 10669
imp 10670 95
all 10671
imp 10672 95
* 0 10669
+ 10674 118
= 20 10675
imp 10676 95
all 10677
imp 10678 95
imp 10679 95
imp 10673 10680
imp 10681 95
imp 10682 95
imp 10667 10683
imp 10684 95
imp 10685 95
imp 238 10686
imp 10687 95
imp 10688 95
all 10689
imp 10690 95
imp 10691 95
all 10692
imp 10693 95
s 1908
+ 10695 0
= 10696 9537
imp 10697 95
all 10698
imp 10699 95
+ 9542 1908
= 20 10701
imp 10702 95
all 10703
imp 10704 95
imp 10705 95
imp 10700 10706
imp 10707 95
imp 10708 95
imp 9530 10709
imp 10710 95
imp 10711 95
imp 238 10712
imp 10713 95
imp 10714 95
all 10715
imp 10716 95
imp 10717 95
all 10718
imp 10719 95
imp 10694 10720
imp 1067 1256
all 10722
all 10723
imp 10724 1091
imp 10725 95
imp 10726 95
imp 238 10727
imp 10728 95
imp 10729 95
all 10730
imp 10731 95
imp 10732 95
all 10733
imp 10734 95
imp 1270 10735
all 10736
+ 786 575
= 175 10738
imp 10739 95
all 10740
imp 10741 95
imp 10742 1256
all 10743
all 10744
+ 582 133
s 10746
* 10747 8
s 10748
= 1073 10749
imp 10750 95
all 10751
imp 10752 95
* 0 10749
+ 10754 1071
= 20 10755
imp 10756 95
all 10757
imp 10758 95
imp 10759 95
imp 10753 10760
imp 10761 95
imp 10762 95
imp 10745 10763
imp 10764 95
imp 10765 95
imp 238 10766
imp 10767 95
imp 10768 95
all 10769
imp 10770 95
imp 10771 95
all 10772
imp 10773 95
imp 1270 10774
all 10775
all 10776
imp 9737 10777
all 10737
imp 1270 10779
all 10780
spec 1108 222 2665
spec 10781 8 10782
spec 10778 0 10783
mp 1270 10784 2665
spec 10737 9764 10785
spec 10721 118 10786
= 728 2298
imp 10788 95
all 10789
imp 10790 95
+ 2303 118
= 20 10792
imp 10793 95
all 10794
imp 10795 95
imp 10796 95
imp 10791 10797
imp 10798 95
imp 10799 95
imp 5474 10800
imp 10801 95
imp 10802 95
imp 238 10803
imp 10804 95
imp 10805 95
all 10806
imp 10807 95
imp 10808 95
all 10809
imp 10810 95
imp 10811 10694
imp 746 2021
all 10813
all 10814
imp 10815 840
imp 10816 95
imp 10817 95
imp 238 10818
imp 10819 95
imp 10820 95
all 10821
imp 10822 95
imp 10823 95
all 10824
imp 10825 95
= 175 2186
imp 10827 95
all 10828
imp 10829 95
imp 10830 1256
all 10831
all 10832
s 9764
* 10834 8
s 10835
= 728 10836
imp 10837 95
all 10838
imp 10839 95
* 0 10836
+ 10841 118
= 20 10842
imp 10843 95
all 10844
imp 10845 95
imp 10846 95
imp 10840 10847
imp 10848 95
imp 10849 95
imp 10833 10850
imp 10851 95
imp 10852 95
imp 238 10853
imp 10854 95
imp 10855 95
all 10856
imp 10857 95
imp 10858 95
all 10859
imp 10860 95
imp 10826 10861
all 10862
imp 4771 1256
all 10864
all 10865
+ 1432 0
= 10867 4776
imp 10868 95
all 10869
imp 10870 95
+ 4781 1430
= 20 10872
imp 10873 95
all 10874
imp 10875 95
imp 10876 95
imp 10871 10877
imp 10878 95
imp 10879 95
imp 10866 10880
imp 10881 95
imp 10882 95
imp 238 10883
imp 10884 95
imp 10885 95
all 10886
imp 10887 95
imp 10888 95
all 10889
imp 10890 95
imp 10866 4790
imp 10892 95
imp 10893 95
imp 238 10894
imp 10895 95
imp 10896 95
all 10897
imp 10898 95
imp 10899 95
all 10900
imp 10901 95
imp 851 10861
all 10903
all 10904
imp 10902 10905
imp 1114 1256
all 10907
all 10908
imp 10909 1135
imp 10910 95
imp 10911 95
imp 238 10912
imp 10913 95
imp 10914 95
all 10915
imp 10916 95
imp 10917 95
all 10918
imp 10919 95
imp 851 10920
all 10921
all 10922
imp 1270 10923
all 10924
spec 1152 222 2665
spec 10925 222 10926
spec 10906 1430 10927
= 0 1430
subst 10929 1430 1373 2665 8219
subst 2775 1373 1430 10930 2829
imp 2969 4747
imp 10932 95
imp 10933 95
imp 238 10934
imp 10935 95
imp 10936 95
all 10937
imp 10938 95
imp 10939 95
all 10940
imp 10941 95
imp 4652 278
all 10943
all 10944
imp 10945 4672
imp 10946 95
imp 10947 95
imp 238 10948
imp 10949 95
imp 10950 95
all 10951
imp 10952 95
imp 10953 95
all 10954
imp 10955 95
subst 10956 1359 222 3076 4995
subst 10942 1359 222 3076 10957
subst 10902 1373 1430 10931 10958
mp 10891 10928 10959
spec 10863 133 10960
spec 10812 118 10961
mp 2052 10962 2665
mp 10660 10787 10963
mp 9506 10626 10964
= 728 5539
imp 10966 95
all 10967
imp 10968 95
+ 5544 118
= 20 10970
imp 10971 95
all 10972
imp 10973 95
imp 10974 95
imp 10969 10975
imp 10976 95
imp 10977 95
imp 5537 10978
imp 10979 95
imp 10980 95
imp 238 10981
imp 10982 95
imp 10983 95
all 10984
imp 10985 95
imp 10986 95
all 10987
imp 10988 95
imp 10989 9597
spec 10863 582 10960
spec 10990 20 10991
mp 2089 10992 2665
mp 9466 10965 10993
mp 9331 9431 10994
intro 10995
intro 10996
intro 10997
intro 10998
intro 10999
intro 11000
gen 11001
gen 11002
gen 11003
gen 11004
gen 11005
gen 11006
gen 11007
gen 11008
mp 2120 9325 11009
intro 11010
imp 1878 95
all 11012
= 0 133
imp 1884 11014
= 1887 258
imp 11016 95
all 11017
imp 11018 95
imp 11019 95
imp 442 11020
imp 11021 95
imp 304 11022
imp 11023 95
imp 11015 11024
imp 11025 95
imp 11026 95
all 11027
imp 11028 95
spec 1902 20 2665
spec 11029 8 11030
all 1943
imp 11032 95
spec 1943 0 2665
= 118 1
imp 11035 1864
+ 1908 0
= 11037 258
imp 11038 95
imp 1917 11039
imp 11040 95
imp 11041 95
all 11042
imp 11043 95
imp 423 11044
imp 11045 95
imp 11036 11046
imp 11047 95
imp 11035 11014
* 133 0
+ 11050 8
= 11051 258
imp 11052 95
all 11053
imp 11054 95
imp 11055 95
imp 1941 11056
imp 11057 95
imp 423 11058
imp 11059 95
imp 11049 11060
imp 11061 95
imp 11062 1942
imp 11048 11063
imp 1978 1884
= 10 575
imp 11066 95
all 11067
imp 11068 95
* 258 20
+ 11070 0
= 11071 575
imp 11072 95
imp 11069 11073
imp 11074 95
imp 11075 95
all 11076
imp 11077 95
imp 1809 11078
imp 11079 95
imp 11065 11080
imp 11081 95
= 0 258
imp 1978 11083
* 258 0
+ 11085 8
= 11086 575
imp 11087 95
all 11088
imp 11089 95
imp 11090 95
imp 1917 11091
imp 11092 95
imp 1809 11093
imp 11094 95
imp 11084 11095
imp 11096 95
imp 11097 1920
imp 11082 11098
all 11099
= 1840 582
imp 11101 95
imp 1941 11102
imp 11103 95
imp 11104 95
all 11105
imp 11106 95
imp 556 11107
imp 11108 95
imp 1937 11109
imp 11110 95
= 0 575
imp 1864 11112
= 1867 582
imp 11114 95
all 11115
imp 11116 95
imp 11117 95
imp 486 11118
imp 11119 95
imp 556 11120
imp 11121 95
imp 11113 11122
imp 11123 95
= 1850 575
imp 11124 11125
imp 11111 11126
all 11127
all 11128
spec 1964 118 2665
spec 11129 20 11130
spec 11100 8 11131
spec 11064 0 11132
mp 1952 11133 2665
mp 1878 11134 2665
mp 1851 11034 11135
intro 11136
mp 11033 2665 11137
intro 11138
gen 11139
mp 11013 11031 11140
intro 11141
dne 11142
intro 11143
gen 11144
gen 11145
gen 11146
mp 1976 11011 11147
intro 11148
imp 1864 95
imp 11062 1945
imp 11048 11151
imp 423 11152
imp 11097 1923
imp 11082 11154
imp 1809 11155
all 11156
imp 11125 95
imp 486 11158
imp 11159 95
imp 11124 11160
imp 11111 11161
imp 556 11162
all 11163
all 11164
spec 1958 118 2665
spec 11165 20 11166
spec 11157 8 11167
spec 11153 0 11168
= 1 20
imp 11170 95
= 5 118
imp 11172 95
all 11173
imp 11174 95
= 1 0
imp 11176 95
imp 11177 308
imp 103 11178
spec 216 1 2665
spec 11179 20 11180
spec 103 20 2665
mp 11175 11181 11182
subst 197 1 20 2665 2679
mp 1864 2665 11184
intro 11185
mp 11171 11183 11186
mp 556 11169 11187
mp 1952 11188 2665
mp 1878 11189 2665
mp 1851 2665 2665
intro 11191
intro 11192
mp 1853 11190 11193
intro 11194
dne 11195
mp 1851 2665 11196
intro 11197
= 508 0
mp 1866 2665 2665
intro 11200
intro 11201
mp 1877 2665 11202
intro 11203
dne 11204
mp 1864 11205 2665
spec 6 0 2665
= 508 16
= 412 0
* 1 8
spec 55 8 2665
= 412 9041
refl 75
law 11213
subst 11212 20 1 2665 11214
subst 11209 11210 1 11211 11215
refl 1850
law 11217
subst 11208 75 1 11216 11218
subst 11199 5 0 11207 11219
subst 11199 0 118 11206 11220
mp 1851 2665 11221
intro 11222
mp 11150 11198 11223
intro 11224
dne 11225
intro 11226
intro 11227
gen 11228
gen 11229
gen 11230
gen 11231
mp 1965 11149 11232
intro 11233
mp 1949 2665 2665
intro 11235
intro 11236
mp 1951 2665 11237
intro 11238
dne 11239
mp 556 11240 2665
= 175 133
imp 11242 95
all 11243
imp 11244 95
= 508 133
imp 11246 95
imp 11245 11247
imp 11248 95
+ 11050 20
= 11250 258
imp 11251 95
all 11252
imp 11253 95
imp 11254 95
imp 11245 11255
imp 11256 95
imp 1907 11252
imp 11258 95
* 258 133
+ 11260 0
= 11261 575
imp 11262 95
imp 11069 11263
imp 11264 95
= 118 0
= 8 20
imp 11267 95
imp 11266 11268
+ 1908 8
= 11270 258
imp 11271 95
imp 574 11272
imp 11273 95
= 728 575
imp 11275 95
all 11276
imp 11277 95
+ 11260 20
= 11279 575
imp 11280 95
imp 11278 11281
imp 11282 95
* 258 8
+ 11284 0
= 11285 575
imp 11286 95
imp 11069 11287
imp 11288 95
= 133 8
imp 11290 1926
imp 11291 95
imp 11289 11292
imp 11283 11293
= 625 582
imp 11295 95
all 11296
imp 11297 95
* 575 258
+ 11299 118
= 11300 582
imp 11301 95
imp 11298 11302
imp 11303 95
= 10 582
imp 11305 95
all 11306
imp 11307 95
* 575 8
+ 11309 0
= 11310 582
imp 11311 95
imp 11308 11312
imp 11313 95
= 258 8
imp 11266 95
imp 11315 11316
imp 11317 95
imp 11314 11318
imp 11304 11319
all 11320
= 728 753
imp 11322 95
all 11323
imp 11324 95
* 582 575
+ 11326 20
= 11327 753
imp 11328 95
imp 11325 11329
imp 11330 95
= 10 753
imp 11332 95
all 11333
imp 11334 95
+ 8912 0
= 11336 753
imp 11337 95
imp 11335 11338
imp 11339 95
= 575 8
imp 11341 1926
imp 11342 95
imp 11340 11343
imp 11331 11344
all 11345
all 11346
= 728 786
imp 11348 95
all 11349
imp 11350 95
* 753 118
+ 11352 20
= 11353 786
imp 11354 95
imp 11351 11355
imp 11356 95
= 10 786
imp 11358 95
all 11359
imp 11360 95
+ 8925 0
= 11362 786
imp 11363 95
imp 11361 11364
imp 11365 95
imp 11366 1928
imp 11357 11367
all 11368
all 11369
all 11370
= 1909 2061
imp 11372 95
imp 1907 11373
imp 11374 95
= 1919 2061
imp 11376 95
imp 1917 11377
imp 11378 95
imp 11379 1928
imp 11375 11380
all 11381
all 11382
all 11383
all 11384
spec 1935 258 2665
spec 11385 133 11386
spec 11371 118 11387
spec 11347 8 11388
spec 11321 0 11389
spec 11294 20 11390
mp 11274 11391 2665
mp 11259 11392 2665
mp 11267 2665 2665
intro 11394
intro 11395
mp 11269 11393 11396
intro 11397
dne 11398
subst 11265 8 20 11399 2665
intro 11400
mp 1907 2665 2665
mp 11251 11402 2665
intro 11403
mp 11259 11401 11404
mp 1913 2665 11405
intro 11406
gen 11407
mp 11253 2665 11408
intro 11409
dne 11410
intro 11411
mp 11254 2665 2665
intro 11413
intro 11414
mp 11256 2665 11415
intro 11416
dne 11417
mp 11254 11412 11418
intro 11419
mp 11245 2665 2665
intro 11421
intro 11422
mp 11256 2665 11423
intro 11424
dne 11425
mp 11245 11420 11426
intro 11427
= 8 133
imp 11035 11429
imp 423 11257
imp 11431 95
imp 11430 11432
mp 11431 2665 2665
intro 11434
intro 11435
mp 11433 2665 11436
intro 11437
dne 11438
mp 423 11439 2665
mp 11257 11428 11440
intro 11441
mp 1942 2665 2665
intro 11443
intro 11444
mp 1944 2665 11445
intro 11446
dne 11447
mp 1942 11442 11448
intro 11449
mp 1941 2665 2665
intro 11451
intro 11452
mp 1944 2665 11453
intro 11454
dne 11455
mp 1941 11450 11456
intro 11457
mp 1945 11458 2665
mp 11249 2665 11459
intro 11460
gen 11461
mp 1947 11241 11462
intro 11463
dne 11464
intro 11465
intro 11466
intro 11467
gen 11468
gen 11469
gen 11470
gen 11471
mp 1959 11234 11472
intro 11473
= 258 199
imp 11475 95
all 11476
spec 401 133 2665
= 295 362
imp 11479 95
all 11480
imp 11481 95
= 295 624
imp 11483 95
all 11484
imp 11485 95
= 625 8
imp 11487 95
all 11488
imp 11489 95
imp 11490 308
imp 11486 11491
imp 114 308
imp 304 11493
all 11494
spec 131 57 2665
spec 11495 174 11496
spec 11492 133 11497
imp 103 299
spec 181 1 2665
spec 11499 20 11500
mp 11175 11501 11182
mp 11482 11498 11502
intro 11402
intro 11504
mp 1912 2665 11505
intro 11506
dne 11507
mp 1907 11503 11508
mp 1809 11478 11509
= 133 20
imp 1924 95
imp 11511 11512
imp 11513 95
= 625 9
imp 11515 95
all 11516
imp 11517 95
* 199 133
+ 11519 118
= 11520 575
imp 11521 95
imp 11518 11522
imp 11523 95
* 199 20
+ 11525 8
= 11526 575
imp 11527 95
imp 179 11528
imp 11529 95
= 119 258
imp 11531 95
all 11532
imp 11533 95
= 9383 118
imp 11535 95
all 11536
imp 11537 95
= 6414 8
imp 11539 95
all 11540
imp 11541 95
= 11 575
imp 11543 95
all 11544
imp 11545 95
= 258 0
imp 11546 11547
imp 11542 11548
spec 220 133 2665
spec 11549 20 11550
= 728 174
imp 11552 95
all 11553
imp 11554 95
* 9 118
+ 11556 20
= 11557 582
+ 64 133
= 11559 582
imp 11560 427
imp 11558 11561
imp 11555 11562
= 625 362
imp 11564 95
all 11565
imp 11566 95
* 174 8
+ 11568 118
= 11569 753
* 174 0
+ 11571 258
= 11572 753
imp 11573 210
imp 11570 11574
imp 11567 11575
all 11576
= 1213 624
imp 11578 95
all 11579
imp 11580 95
+ 2970 133
= 11582 786
= 650 786
imp 11584 210
imp 11583 11585
imp 11581 11586
all 11587
all 11588
= 632 2061
= 635 2061
imp 11591 210
imp 11590 11592
imp 630 11593
all 11594
all 11595
all 11596
= 632 2276
= 635 2276
imp 11599 210
imp 11598 11600
imp 630 11601
all 11602
all 11603
all 11604
all 11605
spec 644 575 2665
spec 11606 0 11607
spec 11597 8 11608
spec 11589 118 11609
spec 11577 20 11610
spec 11563 133 11611
mp 179 11612 2665
mp 11527 11613 2665
mp 11521 11614 2665
mp 11538 11551 11615
= 1213 174
imp 11617 95
all 11618
imp 11619 95
* 9 258
+ 11621 133
= 11622 582
+ 64 20
= 11624 582
imp 11625 11546
imp 11623 11626
imp 11620 11627
= 2025 362
imp 11629 95
all 11630
imp 11631 95
+ 11568 258
= 11633 753
+ 11571 118
= 11635 753
imp 11636 210
imp 11634 11637
imp 11632 11638
all 11639
= 2431 624
imp 11641 95
all 11642
imp 11643 95
+ 2970 575
= 11645 786
imp 11646 11585
imp 11644 11647
all 11648
all 11649
spec 11597 118 11608
spec 11650 8 11651
spec 11640 133 11652
spec 11628 20 11653
mp 11518 11654 2665
mp 11521 11655 2665
mp 11527 11656 2665
mp 11534 11616 11657
mp 11511 2665 11658
+ 11519 8
= 11520 11660
+ 0 133
= 11662 45
imp 11663 11511
+ 0 258
= 11665 16
imp 11666 11315
all 11667
spec 49 118 2665
spec 11668 8 11669
spec 11664 11519 11670
= 11622 0
= 582 0
= 11557 11624
refl 133
law 11675
subst 11083 133 20 11658 11676
refl 11526
law 11678
subst 11674 20 133 11677 11679
= 0 11557
subst 11681 11526 575 2665 11679
subst 11673 11526 11660 11680 11682
subst 11672 575 11660 11683 2665
mp 11661 11671 11684
mp 1924 11659 11685
intro 11686
intro 11687
mp 11527 2665 2665
intro 11689
intro 11690
mp 11529 2665 11691
intro 11692
dne 11693
mp 11527 11688 11694
intro 11695
mp 179 2665 2665
intro 11697
intro 11698
mp 11529 2665 11699
intro 11700
dne 11701
mp 179 11696 11702
intro 11703
= 728 8
imp 11705 95
all 11706
imp 11707 95
+ 1021 20
= 11709 582
imp 11710 95
imp 11708 11711
imp 11712 95
subst 11713 258 199 2665 2665
mp 11530 11704 11714
intro 11715
mp 11521 2665 2665
intro 11717
intro 11718
mp 11523 2665 11719
intro 11720
dne 11721
mp 11521 11716 11722
intro 11723
mp 11518 2665 2665
intro 11725
intro 11726
mp 11523 2665 11727
intro 11728
dne 11729
mp 11518 11724 11730
intro 11731
= 1213 8
imp 11733 95
all 11734
imp 11735 95
+ 10026 133
= 11737 582
imp 11738 95
imp 11736 11739
imp 11740 95
subst 11741 258 199 2665 2665
mp 11524 11732 11742
mp 11514 2665 11743
intro 11744
gen 11745
mp 11477 11510 11746
intro 11747
dne 11748
intro 11749
intro 11750
gen 11751
gen 11752
gen 11753
gen 11754
gen 11755
gen 11756
mp 1936 11474 11757
intro 11758
= 1850 133
imp 11760 95
imp 486 11761
imp 11762 95
imp 11763 95
all 11764
imp 11765 95
imp 11766 95
all 11767
imp 11768 95
imp 308 11769
spec 1862 8 2665
spec 11770 0 11771
spec 11179 0 11180
spec 103 0 2665
mp 103 11773 11774
subst 197 1 0 2665 2679
mp 197 2665 11776
intro 11777
mp 11177 11775 11778
mp 308 11772 11779
imp 11013 95
imp 11062 95
all 11782
imp 11783 95
spec 11782 0 2665
imp 1945 11062
imp 1923 11097
all 11787
imp 11160 11124
all 11789
all 11790
spec 1882 118 2665
spec 11791 20 11792
spec 11788 8 11793
spec 11786 0 11794
mp 1854 11795 2665
mp 1878 11785 11796
intro 11797
mp 11784 2665 11798
intro 11799
gen 11800
mp 1856 2665 11801
intro 11802
dne 11803
mp 11781 2665 11804
intro 11805
gen 11806
mp 1859 11780 11807
intro 11808
dne 11809
mp 1901 2665 11810
intro 11811
= 8 8
imp 197 11813
+ 65 20
= 11815 20
imp 11816 95
all 11817
imp 11818 95
imp 11819 95
imp 192 11820
imp 11821 95
imp 308 11822
imp 11823 95
imp 11814 11824
imp 11825 95
spec 1899 8 2665
refl 8
law 11828
intro 11829
mp 11814 2665 11830
imp 308 11177
spec 195 1 2665
spec 11832 0 11833
mp 308 11834 2665
= 0 8
refl 0
law 11837
subst 11836 0 1 2665 11838
mp 11176 11835 11839
intro 11840
dne 11841
intro 11842
mp 11823 11831 11843
intro 11844
mp 11826 11827 11845
intro 11846
mp 1901 2665 11847
intro 11848
mp 198 11812 11849
intro 11850
dne 11851
gen 11852
gen 11853
mp 1903 11759 11854
intro 11855
spec 11832 20 11833
= 295 174
imp 11858 95
all 11859
imp 11860 95
imp 192 308
imp 11861 11862
spec 11495 199 11496
spec 11863 20 11864
spec 11499 0 11500
mp 103 11866 11774
mp 299 11865 11867
mp 486 2665 2665
intro 11869
intro 11870
mp 1853 2665 11871
intro 11872
dne 11873
mp 486 11868 11874
mp 556 11857 11875
refl 20
law 11877
subst 1865 20 1 2665 11878
mp 11170 11876 11879
intro 11880
dne 11881
intro 11882
mp 1866 2665 11883
mp 486 2665 11874
spec 1869 8 2665
mp 1853 2665 11193
intro 11887
dne 11888
mp 1851 11886 11889
intro 11890
mp 1871 11885 11891
intro 11892
intro 11893
mp 1875 11884 11894
intro 11895
intro 11896
gen 11897
gen 11898
gen 11899
gen 11900
mp 1883 11856 11901
intro 11902
spec 401 0 2665
mp 308 11904 2665
+ 154 0
= 11906 133
imp 11907 95
imp 1941 11908
imp 11909 95
imp 11910 95
all 11911
imp 11912 95
imp 11913 95
all 11914
imp 11915 95
= 1850 258
imp 11917 95
imp 486 11918
imp 11919 95
imp 11920 95
all 11921
imp 11922 95
imp 11923 95
all 11924
imp 11925 95
subst 1885 8 199 2665 11829
= 10 174
imp 11928 95
all 11929
imp 11930 95
+ 11571 8
= 11932 133
imp 11933 95
all 11934
imp 11935 95
imp 11936 95
imp 11931 11937
imp 11938 95
imp 11939 95
all 11940
spec 379 0 2665
spec 378 20 11942
= 10 624
imp 11944 95
all 11945
imp 11946 95
+ 2970 0
= 11948 258
imp 11949 95
imp 11947 11950
imp 11951 95
imp 11952 95
all 11953
imp 11954 95
imp 11955 95
all 11956
imp 11957 95
= 10 626
imp 11959 95
all 11960
imp 11961 95
+ 631 0
= 11963 575
imp 11964 95
imp 11962 11965
imp 11966 95
imp 11967 95
all 11968
imp 11969 95
imp 11970 95
all 11971
imp 11972 95
spec 11971 0 2665
imp 649 11934
imp 11975 95
spec 11953 8 2665
mp 649 2665 2665
mp 11933 11978 2665
intro 11979
mp 11976 11977 11980
intro 11981
mp 11955 11974 11982
intro 11983
mp 11973 2665 11984
intro 11985
gen 11986
mp 11935 2665 11987
intro 11988
dne 11989
intro 11990
mp 11936 2665 2665
intro 11992
intro 11993
mp 11938 2665 11994
intro 11995
dne 11996
mp 11936 11991 11997
intro 11998
mp 11931 2665 2665
intro 12000
intro 12001
mp 11938 2665 12002
intro 12003
dne 12004
mp 11931 11999 12005
intro 12006
mp 11939 12007 2665
mp 11958 2665 12008
intro 12009
gen 12010
mp 11941 11943 12011
intro 12012
dne 12013
subst 11926 199 8 11927 12014
mp 11916 2665 12015
intro 12016
gen 12017
mp 202 11905 12018
intro 12019
dne 12020
intro 12021
gen 12022
gen 12023
mp 1863 11903 12024
intro 12025
imp 442 95
spec 1821 0 2665
spec 1820 8 12028
* 8 118
s 12030
+ 12031 0
= 12032 12030
imp 12033 95
all 12034
imp 12035 95
spec 187 9041 2665
* 20 118
+ 12038 0
= 12039 12030
imp 12040 95
all 12041
imp 12042 95
= 12032 12038
imp 12044 95
all 12045
imp 12046 95
* 20 133
s 12048
+ 12049 0
* 118 133
= 12050 12051
imp 12052 95
all 12053
imp 12054 95
+ 12051 0
= 12056 8
imp 12057 95
all 12058
imp 12059 95
= 12050 8
imp 12061 95
all 12062
imp 12063 95
imp 12060 12064
imp 12055 12065
= 862 20
imp 12067 95
all 12068
imp 12069 95
= 862 8
imp 12071 95
all 12072
imp 12073 95
imp 114 12074
imp 12070 12075
all 12076
* 8 20
s 9041
spec 131 12079 2665
spec 12077 12078 12080
spec 12066 9041 12081
= 119 118
imp 12083 95
all 12084
imp 12085 95
= 12050 154
imp 12087 95
all 12088
imp 12089 95
imp 698 12090
imp 423 12091
imp 803 12092
= 728 133
imp 12094 95
all 12095
imp 12096 95
s 412
+ 12098 0
= 12099 1918
imp 12100 95
all 12101
imp 12102 95
imp 114 12103
imp 304 12104
imp 12097 12105
all 12106
spec 1838 0 2665
spec 1837 8 12108
spec 12107 20 12109
spec 12093 20 12110
mp 442 12111 2665
mp 556 12112 2665
spec 98 20 2665
mp 12086 12113 12114
mp 12047 12082 12115
= 1840 12030
imp 12117 95
all 12118
imp 12119 95
= 12039 412
imp 12121 95
all 12122
imp 12123 95
= 12056 1908
imp 12125 95
all 12126
imp 12127 95
= 11037 8
imp 12129 95
all 12130
imp 12131 95
imp 12132 12060
imp 12128 12133
* 133 258
+ 12135 0
= 12136 20
imp 12137 95
all 12138
imp 12139 95
= 12136 8
imp 12141 95
all 12142
imp 12143 95
imp 114 12144
imp 12140 12145
all 12146
spec 131 12078 2665
spec 12147 75 12148
spec 12134 9041 12149
= 12078 75
= 12038 0
imp 12152 12060
spec 116 12078 2665
spec 12153 75 12154
= 0 412
= 317 1021
spec 72 20 2665
spec 12157 8 12158
subst 12156 75 12078 12159 11214
mp 12151 12155 12160
mp 12124 12150 12161
= 11906 12030
imp 12163 95
all 12164
imp 12165 95
= 11037 152
imp 12167 95
all 12168
imp 12169 95
= 153 8
imp 12171 95
all 12172
imp 12173 95
imp 12174 12132
imp 12170 12175
= 11261 20
imp 12177 95
all 12178
imp 12179 95
= 11261 8
imp 12181 95
all 12182
imp 12183 95
imp 114 12184
imp 12180 12185
all 12186
spec 131 75 2665
spec 12187 76 12188
spec 12176 9041 12189
mp 1844 12190 2665
= 154 0
imp 12192 12174
spec 116 76 2665
spec 12193 9041 12194
spec 12157 0 12158
mp 9042 12195 12196
mp 12166 12191 12197
mp 12120 12162 12198
mp 12043 12116 12199
mp 12036 12037 12200
intro 12201
mp 12027 12029 12202
intro 12203
intro 12204
gen 12205
gen 12206
gen 12207
mp 1849 12026 12208
intro 12209
* 624 20
+ 12211 0
= 12212 154
imp 12213 95
all 12214
imp 12215 95
= 1828 12211
imp 12217 95
all 12218
imp 12219 95
* 626 118
= 1073 12221
imp 12222 95
all 12223
imp 12224 95
+ 12221 0
= 12226 8
imp 12227 95
all 12228
imp 12229 95
= 1073 8
imp 12231 95
all 12232
imp 12233 95
imp 12230 12234
imp 12225 12235
+ 1119 0
= 12237 20
imp 12238 95
all 12239
imp 12240 95
= 12237 8
imp 12242 95
all 12243
imp 12244 95
imp 114 12245
imp 12241 12246
all 12247
s 154
spec 131 12249 2665
spec 12248 2970 12250
spec 12236 76 12251
+ 152 57
+ 12253 0
= 12254 12211
imp 12255 95
all 12256
imp 12257 95
= 1828 12253
imp 12259 95
all 12260
imp 12261 95
+ 1071 57
= 1073 12263
imp 12264 95
all 12265
imp 12266 95
+ 12263 0
= 12268 8
imp 12269 95
all 12270
imp 12271 95
imp 12272 12234
imp 12267 12273
+ 154 57
spec 12248 12275 12250
spec 12274 2970 12276
= 12249 12275
= 1827 0
imp 12279 12234
spec 116 12249 2665
spec 12280 12275 12281
+ 57 12030
= 0 12253
= 12253 0
+ 12030 57
+ 12048 0
+ 0 12048
= 12287 12288
spec 18 12030 2665
spec 12289 57 12290
= 12253 1335
* 0 133
= 11050 12293
spec 72 118 2665
spec 12294 8 12295
refl 12275
law 12297
subst 12292 154 12030 12296 12298
subst 12285 12286 12283 12291 12299
subst 12284 12275 12283 12300 12298
+ 12048 57
= 0 12302
= 12302 0
+ 12030 1
s 12305
+ 12048 1
s 12307
= 12308 199
add0 12030
law 12310
refl 12306
law 12312
subst 12309 12305 12030 12311 12313
addS 12030 1
law 12315
subst 12304 12306 12031 12314 12316
refl 12286
law 12318
subst 12303 12286 12031 12317 12319
= 1827 199
refl 12249
law 12322
subst 12321 154 12030 12296 12323
subst 12279 12031 12286 12320 12324
subst 12279 12286 12283 12291 12325
subst 12279 12283 12275 12301 12326
mp 12278 12282 12327
mp 12262 12277 12328
+ 152 20
+ 12330 0
= 12331 12211
imp 12332 95
all 12333
imp 12334 95
= 12254 12330
imp 12336 95
all 12337
imp 12338 95
+ 1071 118
= 12268 12340
imp 12341 95
all 12342
imp 12343 95
+ 12340 0
= 12345 8
imp 12346 95
all 12347
imp 12348 95
imp 12349 12272
imp 12344 12350
+ 1118 57
+ 12352 0
= 12353 20
imp 12354 95
all 12355
imp 12356 95
= 12353 8
imp 12358 95
all 12359
imp 12360 95
imp 114 12361
imp 12357 12362
all 12363
+ 154 8
spec 131 12275 2665
spec 12364 12365 12366
spec 12351 2970 12367
= 153 152
imp 12369 95
all 12370
imp 12371 95
+ 1071 0
= 12373 1071
imp 12374 95
all 12375
imp 12376 95
+ 1071 8
= 12268 12378
imp 12379 95
all 12380
imp 12381 95
imp 308 12382
imp 12377 12383
= 1316 1118
imp 12385 95
all 12386
imp 12387 95
+ 1118 20
+ 12389 0
+ 1118 8
= 12390 12391
imp 12392 95
all 12393
imp 12394 95
imp 114 12395
imp 12388 12396
all 12397
+ 9369 0
= 12399 118
imp 12400 95
all 12401
imp 12402 95
+ 9369 20
+ 12404 0
= 12405 141
imp 12406 95
all 12407
imp 12408 95
imp 114 12409
imp 12403 12410
all 12411
all 12412
spec 150 154 2665
spec 12413 154 12414
spec 12398 57 12415
spec 12384 8 12416
spec 98 154 2665
mp 12372 12417 12418
mp 304 12419 2665
mp 12339 12368 12420
= 12365 2970
= 12330 0
imp 12423 12349
spec 116 12365 2665
spec 12424 2970 12425
+ 8 12030
= 0 12211
= 12211 0
+ 57 118
* 12430 8
+ 57 133
* 12432 20
= 12433 0
+ 224 154
+ 10053 152
= 12436 0
+ 8 154
+ 20 152
= 12439 28
refl 12438
law 12441
subst 12440 154 12030 12296 12442
+ 0 152
= 12436 12444
refl 12435
law 12446
subst 12445 224 8 10067 12447
subst 12437 12438 12427 12443 12448
* 12432 0
+ 61 11050
= 12450 12451
spec 6719 118 6720
spec 12452 8 12453
subst 12434 12435 12427 12449 12454
= 12211 9041
= 624 0
+ 118 57
= 134 11662
spec 18 118 2665
spec 12459 57 12460
+ 133 57
= 0 12462
= 12462 0
+ 118 1
s 12465
+ 133 1
s 12467
= 12468 199
add0 118
law 12470
refl 12466
law 12472
subst 12469 12465 118 12471 12473
addS 118 1
law 12475
subst 12464 12466 362 12474 12476
refl 12458
law 12478
subst 12463 12458 362 12477 12479
subst 12457 12458 12430 12461 12480
refl 2970
law 12482
subst 12456 362 12430 12481 12483
subst 12429 12431 12427 12455 12484
subst 12428 2970 12427 12485 12483
+ 12030 8
spec 12289 8 12290
= 12330 45
refl 12365
law 12490
subst 12489 154 12030 12296 12491
subst 12423 12487 12427 12488 12492
subst 12423 12427 2970 12486 12493
mp 12422 12426 12494
mp 12335 12421 12495
mp 12258 12329 12496
mp 12220 12252 12497
= 1213 133
imp 12499 95
all 12500
imp 12501 95
= 12226 1918
imp 12503 95
all 12504
imp 12505 95
imp 127 12506
imp 12502 12507
= 2025 258
imp 12509 95
all 12510
imp 12511 95
* 852 20
+ 12513 0
= 12514 11284
imp 12515 95
all 12516
imp 12517 95
imp 114 12518
imp 12512 12519
all 12520
= 2431 118
imp 12522 95
all 12523
imp 12524 95
= 5172 154
imp 12526 95
all 12527
imp 12528 95
imp 114 12529
imp 12525 12530
all 12531
all 12532
spec 163 362 2665
spec 12533 20 12534
spec 12521 8 12535
spec 12508 0 12536
mp 1826 12537 2665
mp 114 12538 2665
mp 12216 12498 12539
intro 12540
intro 12541
intro 12542
gen 12543
gen 12544
gen 12545
gen 12546
mp 1839 12210 12547
intro 12548
imp 210 95
spec 622 0 2665
spec 621 8 12551
mp 12550 12552 2665
mp 192 2665 12553
intro 12554
dne 12555
intro 12556
gen 12557
gen 12558
mp 1822 12549 12559
intro 12560
= 317 8
imp 12562 95
all 12563
imp 12564 95
imp 198 127
imp 12565 12566
spec 1736 8 2665
spec 12567 0 12568
= 9383 133
imp 12570 95
all 12571
imp 12572 95
* 8 2061
s 12574
+ 12575 0
= 12576 264
imp 12577 95
all 12578
imp 12579 95
+ 269 12574
= 133 12581
imp 12582 95
all 12583
imp 12584 95
imp 12585 95
imp 12580 12586
imp 12587 95
imp 257 12588
imp 2005 12589
all 12590
all 12591
imp 12592 2260
imp 12593 95
imp 12594 95
imp 238 12595
imp 12596 95
imp 12597 95
all 12598
imp 12599 95
imp 12600 95
all 12601
imp 12602 95
imp 1192 12589
all 12604
all 12605
= 728 1215
imp 12607 95
all 12608
imp 12609 95
+ 1220 118
= 20 12611
imp 12612 95
all 12613
imp 12614 95
imp 12615 95
imp 12610 12616
imp 12617 95
imp 12618 95
imp 12606 12619
imp 12620 95
imp 12621 95
imp 238 12622
imp 12623 95
imp 12624 95
all 12625
imp 12626 95
imp 12627 95
all 12628
imp 12629 95
imp 12630 12565
imp 12603 12631
imp 12573 12632
= 6414 258
imp 12634 95
all 12635
imp 12636 95
* 8 2276
s 12638
+ 12639 0
= 12640 264
imp 12641 95
all 12642
imp 12643 95
+ 269 12638
= 133 12645
imp 12646 95
all 12647
imp 12648 95
imp 12649 95
imp 12644 12650
imp 12651 95
imp 257 12652
imp 2275 12653
all 12654
all 12655
= 625 2298
imp 12657 95
all 12658
imp 12659 95
+ 2303 133
= 20 12661
imp 12662 95
all 12663
imp 12664 95
imp 12665 95
imp 12660 12666
imp 12667 95
imp 12668 95
imp 12656 12669
imp 12670 95
imp 12671 95
imp 238 12672
imp 12673 95
imp 12674 95
all 12675
imp 12676 95
imp 12677 95
all 12678
imp 12679 95
imp 2005 12653
all 12681
all 12682
= 728 2027
imp 12684 95
all 12685
imp 12686 95
+ 2032 118
= 20 12688
imp 12689 95
all 12690
imp 12691 95
imp 12692 95
imp 12687 12693
imp 12694 95
imp 12695 95
imp 12683 12696
imp 12697 95
imp 12698 95
imp 238 12699
imp 12700 95
imp 12701 95
all 12702
imp 12703 95
imp 12704 95
all 12705
imp 12706 95
imp 12707 1733
imp 12680 12708
imp 12637 12709
all 12710
= 8907 118
imp 12712 95
all 12713
imp 12714 95
* 8 2053
s 12716
+ 12717 0
= 12718 264
imp 12719 95
all 12720
imp 12721 95
+ 269 12716
= 133 12723
imp 12724 95
all 12725
imp 12726 95
imp 12727 95
imp 12722 12728
imp 12729 95
imp 257 12730
imp 2410 12731
all 12732
all 12733
imp 12734 5423
imp 12735 95
imp 12736 95
imp 238 12737
imp 12738 95
imp 12739 95
all 12740
imp 12741 95
imp 12742 95
all 12743
imp 12744 95
imp 974 12731
all 12746
all 12747
imp 12748 1009
imp 12749 95
imp 12750 95
imp 238 12751
imp 12752 95
imp 12753 95
all 12754
imp 12755 95
imp 12756 95
all 12757
imp 12758 95
imp 12759 1733
imp 12745 12760
imp 12715 12761
all 12762
all 12763
* 8 2518
s 12765
+ 12766 0
= 12767 264
imp 12768 95
all 12769
imp 12770 95
+ 269 12765
= 133 12772
imp 12773 95
all 12774
imp 12775 95
imp 12776 95
imp 12771 12777
imp 12778 95
imp 257 12779
imp 1192 12780
all 12781
all 12782
imp 12783 1770
imp 12784 95
imp 12785 95
imp 238 12786
imp 12787 95
imp 12788 95
all 12789
imp 12790 95
imp 12791 95
all 12792
imp 12793 95
imp 974 12780
all 12795
all 12796
imp 12797 1009
imp 12798 95
imp 12799 95
imp 238 12800
imp 12801 95
imp 12802 95
all 12803
imp 12804 95
imp 12805 95
all 12806
imp 12807 95
imp 12808 1733
imp 12794 12809
imp 138 12810
all 12811
all 12812
all 12813
spec 1799 133 2665
spec 12814 118 12815
spec 12764 20 12816
spec 12711 8 12817
spec 12633 0 12818
mp 138 12819 2665
mp 1781 12820 2665
mp 1792 12821 2665
mp 1733 12569 12822
imp 12630 308
imp 746 12653
all 12825
all 12826
imp 12827 840
imp 12828 95
imp 12829 95
imp 238 12830
imp 12831 95
imp 12832 95
all 12833
imp 12834 95
imp 12835 95
all 12836
imp 12837 95
imp 12838 308
all 12839
spec 1804 133 2665
mp 1809 12841 2665
spec 12840 20 12842
spec 12824 0 12843
mp 1792 12844 2665
mp 308 11834 12845
mp 11176 12846 11839
intro 12847
mp 198 12823 12848
intro 12849
intro 12850
intro 12851
intro 12852
gen 12853
gen 12854
gen 12855
gen 12856
gen 12857
mp 1818 12561 12858
intro 12859
imp 970 308
all 12861
imp 1802 12862
all 12863
imp 942 308
all 12865
ind 1802
imp 242 836
all 12868
all 12869
imp 12870 931
imp 12871 95
imp 12872 95
imp 238 12873
imp 12874 95
imp 12875 95
all 12876
imp 12877 95
imp 12878 95
all 12879
imp 12880 95
imp 12881 943
spec 945 8 2665
spec 12882 0 12883
mp 942 12884 2665
subst 11836 0 57 12885 11838
spec 98 57 2665
subst 308 57 0 12886 12887
intro 12888
gen 12889
mp 12866 12867 12890
= 175 1286
imp 12892 95
all 12893
imp 12894 95
imp 12895 990
all 12896
all 12897
s 626
* 12899 8
s 12900
= 728 12901
imp 12902 95
all 12903
imp 12904 95
* 0 12901
+ 12906 118
= 20 12907
imp 12908 95
all 12909
imp 12910 95
imp 12911 95
imp 12905 12912
imp 12913 95
imp 12914 95
imp 12898 12915
imp 12916 95
imp 12917 95
imp 238 12918
imp 12919 95
imp 12920 95
all 12921
imp 12922 95
imp 12923 95
all 12924
imp 12925 95
imp 1757 12619
imp 12927 95
imp 12928 95
imp 238 12929
imp 12930 95
imp 12931 95
all 12932
imp 12933 95
imp 12934 95
all 12935
imp 12936 95
= 8 12293
imp 12938 95
imp 12937 12939
imp 12940 95
imp 12941 95
all 12942
imp 12943 95
imp 12926 12944
imp 856 1048
all 12946
all 12947
imp 12948 959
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
imp 974 12589
all 12960
all 12961
imp 12962 1009
imp 12963 95
imp 12964 95
imp 238 12965
imp 12966 95
imp 12967 95
all 12968
imp 12969 95
imp 12970 95
all 12971
imp 12972 95
= 8 10026
imp 12974 95
imp 12973 12975
imp 12976 95
imp 12977 95
all 12978
imp 12979 95
imp 12959 12980
all 12981
spec 1031 20 2665
spec 12982 8 12983
spec 12945 0 12984
mp 970 12985 2665
mp 1022 2665 2665
intro 12987
intro 12988
mp 1024 2665 12989
intro 12990
dne 12991
subst 1885 8 1021 12992 11829
spec 315 0 2665
spec 314 118 12994
imp 12937 308
spec 12996 0 2665
mp 1020 2665 2665
intro 12998
intro 12999
mp 1024 2665 13000
intro 13001
dne 13002
mp 1020 12997 13003
mp 308 12995 13004
mp 423 13005 2665
subst 308 1021 8 12993 13006
mp 304 2665 13007
intro 13008
gen 13009
mp 1027 12986 13010
intro 13011
dne 13012
intro 13013
gen 13014
intro 13015
gen 13016
mp 12864 12891 13017
intro 13018
gen 13019
mp 1805 12860 13020
intro 13021
imp 12838 95
all 13023
imp 746 12731
all 13025
all 13026
imp 13027 840
imp 13028 95
imp 13029 95
imp 238 13030
imp 13031 95
imp 13032 95
all 13033
imp 13034 95
imp 13035 95
all 13036
imp 13037 95
imp 13038 95
all 13039
imp 13040 95
spec 898 258 2665
spec 13041 0 13042
= 11050 118
imp 13044 95
all 13045
imp 13046 95
= 11085 8
imp 13048 95
all 13049
imp 13050 95
imp 12683 2260
imp 13052 95
imp 13053 95
imp 238 13054
imp 13055 95
imp 13056 95
all 13057
imp 13058 95
imp 13059 95
all 13060
imp 13061 95
* 575 118
s 13063
+ 13064 0
= 13065 2027
imp 13066 95
all 13067
imp 13068 95
+ 2032 13063
= 20 13070
imp 13071 95
all 13072
imp 13073 95
imp 13074 95
imp 13069 13075
imp 13076 95
imp 13077 95
imp 12683 13078
imp 13079 95
imp 13080 95
imp 238 13081
imp 13082 95
imp 13083 95
all 13084
imp 13085 95
imp 13086 95
all 13087
imp 13088 95
imp 2275 12731
all 13090
all 13091
s 2175
+ 13093 0
= 13094 2298
imp 13095 95
all 13096
imp 13097 95
+ 2303 2175
= 20 13099
imp 13100 95
all 13101
imp 13102 95
imp 13103 95
imp 13098 13104
imp 13105 95
imp 13106 95
imp 13092 13107
imp 13108 95
imp 13109 95
imp 238 13110
imp 13111 95
imp 13112 95
all 13113
imp 13114 95
imp 13115 95
all 13116
imp 13117 95
imp 13092 10800
imp 13119 95
imp 13120 95
imp 238 13121
imp 13122 95
imp 13123 95
all 13124
imp 13125 95
imp 13126 95
all 13127
imp 13128 95
= 1918 0
imp 13129 13130
imp 13118 13131
imp 2410 12780
all 13133
all 13134
imp 13135 5423
imp 13136 95
imp 13137 95
imp 238 13138
imp 13139 95
imp 13140 95
all 13141
imp 13142 95
imp 13143 95
all 13144
imp 13145 95
= 728 2433
imp 13147 95
all 13148
imp 13149 95
+ 2438 118
= 20 13151
imp 13152 95
all 13153
imp 13154 95
imp 13155 95
imp 13150 13156
imp 13157 95
imp 13158 95
imp 13135 13159
imp 13160 95
imp 13161 95
imp 238 13162
imp 13163 95
imp 13164 95
all 13165
imp 13166 95
imp 13167 95
all 13168
imp 13169 95
imp 13170 110
imp 13146 13171
all 13172
* 8 2610
s 13174
+ 13175 0
= 13176 264
imp 13177 95
all 13178
imp 13179 95
+ 269 13174
= 133 13181
imp 13182 95
all 13183
imp 13184 95
imp 13185 95
imp 13180 13186
imp 13187 95
imp 257 13188
imp 974 13189
all 13190
all 13191
imp 13192 1169
imp 13193 95
imp 13194 95
imp 238 13195
imp 13196 95
imp 13197 95
all 13198
imp 13199 95
imp 13200 95
all 13201
imp 13202 95
imp 13192 1009
imp 13204 95
imp 13205 95
imp 238 13206
imp 13207 95
imp 13208 95
all 13209
imp 13210 95
imp 13211 95
all 13212
imp 13213 95
imp 13214 110
imp 13203 13215
all 13216
all 13217
spec 1753 575 2665
spec 13218 133 13219
spec 13173 317 13220
spec 13132 20 13221
imp 574 12731
all 13223
all 13224
= 13094 2971
imp 13226 95
all 13227
imp 13228 95
+ 2976 2175
= 20 13230
imp 13231 95
all 13232
imp 13233 95
imp 13234 95
imp 13229 13235
imp 13236 95
imp 13237 95
imp 13225 13238
imp 13239 95
imp 13240 95
imp 238 13241
imp 13242 95
imp 13243 95
all 13244
imp 13245 95
imp 13246 95
all 13247
imp 13248 95
+ 2276 582
= 175 13250
imp 13251 95
all 13252
imp 13253 95
imp 13254 12731
all 13255
all 13256
* 582 118
s 13258
+ 13259 0
+ 786 258
s 13261
* 13262 8
s 13263
= 13260 13264
imp 13265 95
all 13266
imp 13267 95
* 0 13264
+ 13269 13258
= 20 13270
imp 13271 95
all 13272
imp 13273 95
imp 13274 95
imp 13268 13275
imp 13276 95
imp 13277 95
imp 13257 13278
imp 13279 95
imp 13280 95
imp 238 13281
imp 13282 95
imp 13283 95
all 13284
imp 13285 95
imp 13286 95
all 13287
imp 13288 95
imp 12759 13289
imp 746 12780
all 13291
all 13292
imp 13293 840
imp 13294 95
imp 13295 95
imp 238 13296
imp 13297 95
imp 13298 95
all 13299
imp 13300 95
imp 13301 95
all 13302
imp 13303 95
+ 2053 575
= 175 13305
imp 13306 95
all 13307
imp 13308 95
imp 13309 12780
all 13310
all 13311
s 11352
+ 13313 0
+ 2061 133
s 13315
* 13316 8
s 13317
= 13314 13318
imp 13319 95
all 13320
imp 13321 95
* 0 13318
+ 13323 11352
= 20 13324
imp 13325 95
all 13326
imp 13327 95
imp 13328 95
imp 13322 13329
imp 13330 95
imp 13331 95
imp 13312 13332
imp 13333 95
imp 13334 95
imp 238 13335
imp 13336 95
imp 13337 95
all 13338
imp 13339 95
imp 13340 95
all 13341
imp 13342 95
imp 13304 13343
all 13344
imp 12656 2312
imp 13346 95
imp 13347 95
imp 238 13348
imp 13349 95
imp 13350 95
all 13351
imp 13352 95
imp 13353 95
all 13354
imp 13355 95
imp 12734 13159
imp 13357 95
imp 13358 95
imp 238 13359
imp 13360 95
imp 13361 95
all 13362
imp 13363 95
imp 13364 95
all 13365
imp 13366 95
imp 746 13189
all 13368
all 13369
imp 13370 840
imp 13371 95
imp 13372 95
imp 238 13373
imp 13374 95
imp 13375 95
all 13376
imp 13377 95
imp 13378 95
all 13379
imp 13380 95
+ 2518 575
= 175 13382
imp 13383 95
all 13384
imp 13385 95
imp 13386 13189
all 13387
all 13388
+ 2276 133
s 13390
* 13391 8
s 13392
= 1073 13393
imp 13394 95
all 13395
imp 13396 95
* 0 13393
+ 13398 1071
= 20 13399
imp 13400 95
all 13401
imp 13402 95
imp 13403 95
imp 13397 13404
imp 13405 95
imp 13406 95
imp 13389 13407
imp 13408 95
imp 13409 95
imp 238 13410
imp 13411 95
imp 13412 95
all 13413
imp 13414 95
imp 13415 95
all 13416
imp 13417 95
imp 13381 13418
all 13419
all 13420
imp 13367 13421
* 8 5695
s 13423
+ 13424 0
= 13425 264
imp 13426 95
all 13427
imp 13428 95
+ 269 13423
= 133 13430
imp 13431 95
all 13432
imp 13433 95
imp 13434 95
imp 13429 13435
imp 13436 95
imp 257 13437
imp 746 13438
all 13439
all 13440
imp 13441 840
imp 13442 95
imp 13443 95
imp 238 13444
imp 13445 95
imp 13446 95
all 13447
imp 13448 95
imp 13449 95
all 13450
imp 13451 95
imp 1067 13438
all 13453
all 13454
imp 13455 1091
imp 13456 95
imp 13457 95
imp 238 13458
imp 13459 95
imp 13460 95
all 13461
imp 13462 95
imp 13463 95
all 13464
imp 13465 95
imp 13452 13466
all 13467
all 13468
imp 13304 13469
all 13470
spec 1108 575 2665
spec 13471 258 13472
spec 13422 118 13473
mp 13356 13474 2665
spec 13345 8 13475
spec 13290 0 13476
mp 12838 13477 2665
subst 13249 538 133 2665 13478
mp 13089 13222 13479
mp 13062 13480 2665
= 317 317
= 11050 1918
imp 13483 95
spec 13484 0 2665
refl 317
law 13486
mp 13482 13485 13487
intro 13488
subst 13051 317 20 13481 13489
mp 13047 2665 13490
intro 13491
gen 13492
mp 13024 13043 13493
intro 13494
dne 13495
mp 321 2665 13496
intro 13497
gen 13498
mp 137 2665 13499
intro 13500
dne 13501
intro 13502
intro 13503
intro 13504
gen 13505
gen 13506
gen 13507
gen 13508
gen 13509
mp 1800 13022 13510
intro 13511
= 625 12901
imp 13513 95
all 13514
imp 13515 95
+ 12906 133
= 20 13517
imp 13518 95
all 13519
imp 13520 95
imp 13521 95
imp 13516 13522
imp 13523 95
imp 13524 95
imp 12898 13525
imp 13526 95
imp 13527 95
imp 238 13528
imp 13529 95
imp 13530 95
all 13531
imp 13532 95
imp 13533 95
all 13534
imp 13535 95
imp 12926 110
imp 13536 13537
all 13538
all 13539
imp 1752 13540
all 13541
= 625 225
imp 13543 95
all 13544
imp 13545 95
+ 230 133
= 20 13547
imp 13548 95
all 13549
imp 13550 95
imp 13551 95
imp 13546 13552
imp 13553 95
imp 13554 95
imp 12870 13555
imp 13556 95
imp 13557 95
imp 238 13558
imp 13559 95
imp 13560 95
all 13561
imp 13562 95
imp 13563 95
all 13564
imp 13565 95
imp 12881 110
imp 13566 13567
all 13568
all 13569
ind 1752
imp 242 990
all 13572
all 13573
imp 13574 931
imp 13575 95
imp 13576 95
imp 238 13577
imp 13578 95
imp 13579 95
all 13580
imp 13581 95
imp 13582 95
all 13583
imp 13584 95
imp 13585 943
spec 945 20 2665
spec 13586 0 13587
mp 12881 13588 2665
subst 11836 0 57 13589 11838
spec 13586 8 13587
mp 13566 13591 2665
subst 1925 57 0 13590 13592
intro 13593
intro 13594
gen 13595
gen 13596
mp 13570 13571 13597
= 20 12293
imp 13599 95
imp 12937 13600
imp 13601 95
imp 13602 95
all 13603
= 175 2145
imp 13605 95
all 13606
imp 13607 95
imp 13608 1048
all 13609
all 13610
s 852
* 13612 8
s 13613
= 728 13614
imp 13615 95
all 13616
imp 13617 95
* 0 13614
+ 13619 118
= 20 13620
imp 13621 95
all 13622
imp 13623 95
imp 13624 95
imp 13618 13625
imp 13626 95
imp 13627 95
imp 13611 13628
imp 13629 95
imp 13630 95
imp 238 13631
imp 13632 95
imp 13633 95
all 13634
imp 13635 95
imp 13636 95
all 13637
imp 13638 95
imp 12592 12696
imp 13640 95
imp 13641 95
imp 238 13642
imp 13643 95
imp 13644 95
all 13645
imp 13646 95
imp 13647 95
all 13648
imp 13649 95
imp 13650 12975
imp 13651 95
imp 13652 95
all 13653
imp 13654 95
imp 13639 13655
imp 856 12589
all 13657
all 13658
imp 13659 959
imp 13660 95
imp 13661 95
imp 238 13662
imp 13663 95
imp 13664 95
all 13665
imp 13666 95
imp 13667 95
all 13668
imp 13669 95
imp 974 12653
all 13671
all 13672
imp 13673 1009
imp 13674 95
imp 13675 95
imp 238 13676
imp 13677 95
imp 13678 95
all 13679
imp 13680 95
imp 13681 95
all 13682
imp 13683 95
= 8 7204
imp 13685 95
imp 13684 13686
imp 13687 95
imp 13688 95
all 13689
imp 13690 95
imp 13670 13691
all 13692
spec 1031 118 2665
spec 13693 20 13694
spec 13656 8 13695
mp 13536 13696 2665
= 20 10026
imp 13698 95
imp 13650 13699
imp 13700 95
imp 13701 95
all 13702
= 625 13614
imp 13704 95
all 13705
imp 13706 95
+ 13619 133
= 20 13708
imp 13709 95
all 13710
imp 13711 95
imp 13712 95
imp 13707 13713
imp 13714 95
imp 13715 95
imp 13611 13716
imp 13717 95
imp 13718 95
imp 238 13719
imp 13720 95
imp 13721 95
all 13722
imp 13723 95
imp 13724 95
all 13725
imp 13726 95
= 175 1277
imp 13728 95
all 13729
imp 13730 95
imp 13731 12589
all 13732
all 13733
s 1286
* 13735 8
s 13736
= 728 13737
imp 13738 95
all 13739
imp 13740 95
* 0 13737
+ 13742 118
= 20 13743
imp 13744 95
all 13745
imp 13746 95
imp 13747 95
imp 13741 13748
imp 13749 95
imp 13750 95
imp 13734 13751
imp 13752 95
imp 13753 95
imp 238 13754
imp 13755 95
imp 13756 95
all 13757
imp 13758 95
imp 13759 95
all 13760
imp 13761 95
imp 12656 10800
imp 13763 95
imp 13764 95
imp 238 13765
imp 13766 95
imp 13767 95
all 13768
imp 13769 95
imp 13770 95
all 13771
imp 13772 95
imp 13773 13686
imp 13774 95
imp 13775 95
all 13776
imp 13777 95
imp 13762 13778
imp 856 12653
all 13780
all 13781
imp 13782 959
imp 13783 95
imp 13784 95
imp 238 13785
imp 13786 95
imp 13787 95
all 13788
imp 13789 95
imp 13790 95
all 13791
imp 13792 95
* 0 582
= 8 13794
imp 13795 95
imp 12759 13796
imp 13797 95
imp 13798 95
all 13799
imp 13800 95
imp 13793 13801
all 13802
spec 1031 133 2665
spec 13803 118 13804
spec 13779 8 13805
mp 13727 13806 2665
= 118 20
= 133 0
* 20 575
= 13810 0
mp 13698 2665 2665
intro 13812
intro 13813
mp 13700 2665 13814
intro 13815
dne 13816
subst 1865 20 10026 13817 11878
= 13810 7204
= 625 2027
imp 13820 95
all 13821
imp 13822 95
+ 2032 133
= 20 13824
imp 13825 95
all 13826
imp 13827 95
imp 13828 95
imp 13823 13829
imp 13830 95
imp 13831 95
imp 12592 13832
imp 13833 95
imp 13834 95
imp 238 13835
imp 13836 95
imp 13837 95
all 13838
imp 13839 95
imp 13840 95
all 13841
imp 13842 95
= 1213 2298
imp 13844 95
all 13845
imp 13846 95
+ 2303 258
= 20 13848
imp 13849 95
all 13850
imp 13851 95
imp 13852 95
imp 13847 13853
imp 13854 95
imp 13855 95
imp 12656 13856
imp 13857 95
imp 13858 95
imp 238 13859
imp 13860 95
imp 13861 95
all 13862
imp 13863 95
imp 13864 95
all 13865
imp 13866 95
imp 13773 1925
imp 13867 13868
imp 13367 110
imp 12745 13870
all 13871
spec 13872 8 2665
spec 13869 0 13873
= 118 259
imp 13875 95
imp 13843 13876
mp 13843 2665 2665
intro 13878
intro 13879
mp 13877 2665 13880
intro 13881
dne 13882
mp 13843 13874 13883
mp 13650 2665 2665
intro 13885
intro 13886
mp 13700 2665 13887
intro 13888
dne 13889
mp 13650 13884 13890
refl 259
law 13892
subst 13819 8 0 13891 13893
subst 13811 10026 20 13818 13894
mp 13875 2665 2665
intro 13896
intro 13897
mp 13877 2665 13898
intro 13899
dne 13900
subst 13809 259 20 13895 13901
mp 13808 2665 13902
intro 13903
gen 13904
mp 13703 13807 13905
intro 13906
dne 13907
mp 40 2665 13908
intro 13909
gen 13910
mp 13604 13697 13911
intro 13912
dne 13913
intro 13914
intro 13915
gen 13916
gen 13917
intro 13918
gen 13919
mp 13542 13598 13920
gen 13921
mp 1754 13512 13922
intro 13923
= 11906 20
imp 13925 95
all 13926
imp 13927 95
= 119 154
imp 13929 95
all 13930
imp 13931 95
= 134 152
imp 13933 95
all 13934
imp 13935 95
imp 12174 698
imp 13936 13937
= 9383 20
imp 13939 95
all 13940
imp 13941 95
imp 114 9387
imp 13942 13943
all 13944
spec 131 20 2665
spec 13945 76 13946
spec 13938 8 13947
= 134 1918
imp 13949 95
all 13950
imp 13951 95
imp 308 13952
spec 338 20 2665
spec 13953 0 13954
mp 308 13955 11779
mp 13932 13948 13956
spec 12193 8 12194
mp 1730 13958 2665
mp 13928 13957 13959
intro 13960
* 20 1
mul0 20
law 13963
= 154 317
refl 76
law 13966
subst 13965 0 1 2665 13967
subst 12192 13962 1 13964 13968
= 0 154
subst 13970 76 8 2665 13967
subst 1925 76 1 13969 13971
mp 1884 2665 13972
intro 13973
mp 198 13961 13974
mp 123 2665 13975
intro 13976
gen 13977
mp 1732 2665 13978
intro 13979
dne 13980
intro 13981
intro 13982
gen 13983
gen 13984
mp 1737 13924 13985
intro 13986
= 1728 0
* 222 1726
+ 1 1
+ 13989 13990
= 13991 0
subst 2673 1409 1409 2961 2961
+ 1408 13990
+ 1408 0
= 13994 13995
add0 1
law 13997
refl 13994
law 13999
subst 13996 13990 1 13998 14000
+ 0 13990
= 13991 14002
= 13989 1351
refl 13989
law 14005
subst 14004 1726 1405 2665 14006
refl 13991
law 14008
subst 14003 13989 1408 14007 14009
subst 13992 13994 1409 14001 14010
subst 13992 1409 1409 13993 14011
+ 1711 0
+ 1690 14013
+ 13989 5
= 14014 14015
+ 1689 8
+ 14017 14013
+ 13989 11
= 14018 14019
all 14020
+ 14017 1341
+ 1686 20
* 222 14023
+ 14024 11
= 14022 14025
all 14026
all 14027
spec 1349 1686 2665
spec 14028 1708 14029
spec 14021 1 14030
spec 14016 1 14031
subst 13988 13991 1409 14012 14032
subst 5209 1712 1712 5362 5367
= 1728 5369
refl 1690
law 14036
subst 14035 1690 1690 14037 5367
subst 13988 1728 1728 14034 14038
subst 13988 1728 1409 14033 14039
mp 1729 13987 14040
intro 14041
= 1726 0
* 222 1724
+ 14044 13990
= 14045 0
subst 3395 1405 1405 2946 2946
+ 1404 13990
+ 1404 0
= 14048 14049
refl 14048
law 14051
subst 14050 13990 1 13998 14052
= 14045 14002
= 14044 1351
refl 14044
law 14056
subst 14055 1724 1401 2665 14057
refl 14045
law 14059
subst 14054 14044 1404 14058 14060
subst 14046 14048 1405 14053 14061
subst 14046 1405 1405 14047 14062
+ 1707 0
+ 1686 14064
+ 14044 5
= 14065 14066
+ 1685 8
+ 14068 14064
+ 14044 11
= 14069 14070
all 14071
+ 14068 1341
+ 1682 20
* 222 14074
+ 14075 11
= 14073 14076
all 14077
all 14078
spec 1349 1682 2665
spec 14079 1704 14080
spec 14072 1 14081
spec 14067 1 14082
subst 14043 14045 1405 14063 14083
+ 1686 0
= 1726 14085
refl 1726
law 14087
subst 14086 1708 1708 5347 14088
+ 0 1708
= 1726 14090
refl 1686
law 14092
subst 14091 1686 1686 14093 14088
subst 14043 1726 1726 14089 14094
subst 14043 1726 1405 14084 14095
mp 1727 14042 14096
intro 14097
= 1724 0
* 222 1722
+ 14100 13990
= 14101 0
subst 3566 1401 1401 2931 2931
+ 1400 13990
+ 1400 0
= 14104 14105
refl 14104
law 14107
subst 14106 13990 1 13998 14108
= 14101 14002
= 14100 1351
refl 14100
law 14112
subst 14111 1722 1397 2665 14113
refl 14101
law 14115
subst 14110 14100 1400 14114 14116
subst 14102 14104 1401 14109 14117
subst 14102 1401 1401 14103 14118
+ 1703 0
+ 1682 14120
+ 14100 5
= 14121 14122
+ 1681 8
+ 14124 14120
+ 14100 11
= 14125 14126
all 14127
+ 14124 1341
+ 1676 20
* 222 14130
+ 14131 11
= 14129 14132
all 14133
all 14134
spec 1349 1676 2665
spec 14135 1700 14136
spec 14128 1 14137
spec 14123 1 14138
subst 14099 14101 1401 14119 14139
+ 1682 0
= 1724 14141
refl 1724
law 14143
subst 14142 1704 1704 5332 14144
+ 0 1704
= 1724 14146
refl 1682
law 14148
subst 14147 1682 1682 14149 14144
subst 14099 1724 1724 14145 14150
subst 14099 1724 1401 14140 14151
mp 1725 14098 14152
intro 14153
= 1722 0
* 222 1720
+ 14156 13990
= 14157 0
subst 3772 1397 1397 2916 2916
+ 1396 13990
+ 1396 0
= 14160 14161
refl 14160
law 14163
subst 14162 13990 1 13998 14164
= 14157 14002
= 14156 1351
refl 14156
law 14168
subst 14167 1720 1393 2665 14169
refl 14157
law 14171
subst 14166 14156 1396 14170 14172
subst 14158 14160 1397 14165 14173
subst 14158 1397 1397 14159 14174
+ 1699 0
+ 1676 14176
+ 14156 5
= 14177 14178
+ 1675 8
+ 14180 14176
+ 14156 11
= 14181 14182
all 14183
+ 14180 1341
+ 1670 20
* 222 14186
+ 14187 11
= 14185 14188
all 14189
all 14190
spec 1349 1670 2665
spec 14191 1588 14192
spec 14184 1 14193
spec 14179 1 14194
subst 14155 14157 1397 14175 14195
+ 1676 0
= 1722 14197
refl 1722
law 14199
subst 14198 1700 1700 5317 14200
+ 0 1700
= 1722 14202
refl 1676
law 14204
subst 14203 1676 1676 14205 14200
subst 14155 1722 1722 14201 14206
subst 14155 1722 1397 14196 14207
mp 1723 14154 14208
intro 14209
= 1720 0
* 222 1718
+ 14212 13990
= 14213 0
subst 3956 1393 1393 2901 2901
+ 1392 13990
+ 1392 0
= 14216 14217
refl 14216
law 14219
subst 14218 13990 1 13998 14220
= 14213 14002
= 14212 1351
refl 14212
law 14224
subst 14223 1718 1389 2665 14225
refl 14213
law 14227
subst 14222 14212 1392 14226 14228
subst 14214 14216 1393 14221 14229
subst 14214 1393 1393 14215 14230
+ 1587 0
+ 1670 14232
+ 14212 5
= 14233 14234
+ 1669 8
+ 14236 14232
+ 14212 11
= 14237 14238
all 14239
+ 14236 1341
+ 1666 20
* 222 14242
+ 14243 11
= 14241 14244
all 14245
all 14246
spec 1349 1666 2665
spec 14247 1513 14248
spec 14240 1 14249
spec 14235 1 14250
subst 14211 14213 1393 14231 14251
+ 1670 0
= 1720 14253
refl 1720
law 14255
subst 14254 1588 1588 5302 14256
+ 0 1588
= 1720 14258
refl 1670
law 14260
subst 14259 1670 1670 14261 14256
subst 14211 1720 1720 14257 14262
subst 14211 1720 1393 14252 14263
mp 1721 14210 14264
intro 14265
= 1718 0
* 222 1716
+ 14268 13990
= 14269 0
subst 4127 1389 1389 2886 2886
+ 1388 13990
+ 1388 0
= 14272 14273
refl 14272
law 14275
subst 14274 13990 1 13998 14276
= 14269 14002
= 14268 1351
refl 14268
law 14280
subst 14279 1716 1385 2665 14281
refl 14269
law 14283
subst 14278 14268 1388 14282 14284
subst 14270 14272 1389 14277 14285
subst 14270 1389 1389 14271 14286
+ 1512 0
+ 1666 14288
+ 14268 5
= 14289 14290
+ 1665 8
+ 14292 14288
+ 14268 11
= 14293 14294
all 14295
+ 14292 1341
+ 1571 20
* 222 14298
+ 14299 11
= 14297 14300
all 14301
all 14302
spec 1349 1571 2665
spec 14303 1441 14304
spec 14296 1 14305
spec 14291 1 14306
subst 14267 14269 1389 14287 14307
+ 1666 0
= 1718 14309
refl 1718
law 14311
subst 14310 1513 1513 5287 14312
+ 0 1513
= 1718 14314
refl 1666
law 14316
subst 14315 1666 1666 14317 14312
subst 14267 1718 1718 14313 14318
subst 14267 1718 1389 14308 14319
mp 1719 14266 14320
intro 14321
= 1716 0
* 222 1714
+ 14324 1357
= 14325 0
+ 1598 222
= 14327 0
+ 9182 1
= 14329 0
subst 4298 1385 1385 2871 2871
= 1385 9190
subst 14332 1 1 2679 2871
= 14329 2
refl 14329
law 14335
subst 14334 9182 1384 9200 14336
subst 14330 1385 1385 14333 14337
subst 14330 1385 1385 14331 14338
spec 1355 1518 2665
subst 14328 14329 1385 14339 14340
+ 1598 1357
= 14342 9143
subst 3072 222 1357 8212 3074
refl 14342
law 14345
subst 14343 1357 222 14344 14346
+ 0 1357
= 14325 14348
= 14324 1351
refl 14324
law 14351
subst 14350 1714 1518 2665 14352
refl 14325
law 14354
subst 14349 14324 1598 14353 14355
subst 14326 14342 14327 14347 14356
subst 14326 14327 1385 14341 14357
+ 1571 9296
+ 14324 295
= 14359 14360
+ 1565 8
+ 14362 9296
+ 14324 11
= 14363 14364
all 14365
+ 14362 1341
+ 1502 20
* 222 14368
+ 14369 11
= 14367 14370
all 14371
all 14372
spec 1349 1502 2665
spec 14373 1424 14374
spec 14366 57 14375
spec 14361 57 14376
subst 14323 14325 1385 14358 14377
+ 1571 0
= 1716 14379
refl 1716
law 14381
subst 14380 1441 1441 3727 14382
+ 0 1441
= 1716 14384
refl 1571
law 14386
subst 14385 1571 1571 14387 14382
subst 14323 1716 1716 14383 14388
subst 14323 1716 1385 14378 14389
mp 1717 14322 14390
intro 14391
= 1714 0
* 222 1440
+ 14394 4919
= 14395 0
= 0 1518
refl 1518
law 14398
subst 14397 1518 1518 14399 14399
+ 1512 4919
= 14401 14288
refl 14401
law 14403
subst 14402 4919 57 4920 14404
= 14395 9195
= 14394 1351
refl 14394
law 14408
subst 14407 1440 1441 2665 14409
refl 14395
law 14411
subst 14406 14394 1512 14410 14412
subst 14396 14401 1518 14405 14413
subst 14396 1518 1518 14400 14414
+ 1502 9206
+ 14394 5
= 14416 14417
+ 1501 8
+ 14419 9206
+ 14394 11
= 14420 14421
all 14422
+ 14419 1341
+ 1436 20
* 222 14425
+ 14426 11
= 14424 14427
all 14428
all 14429
spec 1349 1436 2665
spec 14430 57 14431
spec 14423 1 14432
spec 14418 57 14433
subst 14393 14395 1518 14415 14434
= 1714 9130
subst 14436 1502 1502 9248 9242
subst 14393 1714 1714 9243 14437
subst 14393 1714 1518 14435 14438
mp 1715 14392 14439
intro 14440
= 1710 0
* 222 1706
* 1359 1
+ 14443 14444
= 14445 0
= 0 1712
spec 3 1711 2665
subst 14447 1712 1711 14448 5362
subst 5218 1711 1712 14449 5362
subst 5210 5211 5211 5217 14450
subst 5210 5211 1712 5212 14451
+ 1711 14444
= 14453 14013
spec 52 1359 2665
refl 14453
law 14456
subst 14454 14444 1 14455 14457
+ 0 14444
= 14445 14459
= 14443 1351
refl 14443
law 14462
subst 14461 1706 1708 2665 14463
refl 14445
law 14465
subst 14460 14443 1711 14464 14466
subst 14446 14453 1712 14458 14467
subst 14446 1712 1712 14452 14468
* 1359 14064
+ 14443 2685
= 14470 14471
* 1359 1363
* 1359 8
* 222 14474
+ 14475 2685
= 14473 14476
all 14477
spec 1369 1359 2665
spec 14478 1704 14479
spec 14472 1 14480
subst 14442 14445 1712 14469 14481
subst 5220 1708 1708 5347 5352
subst 14442 1710 1712 14482 14483
mp 1713 14441 14484
intro 14485
= 1706 0
* 222 1702
+ 14488 14444
= 14489 0
= 0 1708
spec 3 1707 2665
subst 14491 1708 1707 14492 5347
subst 5229 1707 1708 14493 5347
subst 5221 5222 5222 5228 14494
subst 5221 5222 1708 5223 14495
+ 1707 14444
= 14497 14064
refl 14497
law 14499
subst 14498 14444 1 14455 14500
= 14489 14459
= 14488 1351
refl 14488
law 14504
subst 14503 1702 1704 2665 14505
refl 14489
law 14507
subst 14502 14488 1707 14506 14508
subst 14490 14497 1708 14501 14509
subst 14490 1708 1708 14496 14510
* 1359 14120
+ 14488 2685
= 14512 14513
spec 14478 1700 14479
spec 14514 1 14515
subst 14487 14489 1708 14511 14516
subst 5231 1704 1704 5332 5337
subst 14487 1706 1708 14517 14518
mp 1709 14486 14519
intro 14520
= 1702 0
* 222 1698
+ 14523 14444
= 14524 0
= 0 1704
spec 3 1703 2665
subst 14526 1704 1703 14527 5332
subst 5240 1703 1704 14528 5332
subst 5232 5233 5233 5239 14529
subst 5232 5233 1704 5234 14530
+ 1703 14444
= 14532 14120
refl 14532
law 14534
subst 14533 14444 1 14455 14535
= 14524 14459
= 14523 1351
refl 14523
law 14539
subst 14538 1698 1700 2665 14540
refl 14524
law 14542
subst 14537 14523 1703 14541 14543
subst 14525 14532 1704 14536 14544
subst 14525 1704 1704 14531 14545
* 1359 14176
+ 14523 2685
= 14547 14548
spec 14478 1588 14479
spec 14549 1 14550
subst 14522 14524 1704 14546 14551
subst 5242 1700 1700 5317 5322
subst 14522 1702 1704 14552 14553
mp 1705 14521 14554
intro 14555
= 1698 0
* 222 1696
+ 14558 14444
= 14559 0
= 0 1700
spec 3 1699 2665
subst 14561 1700 1699 14562 5317
subst 5251 1699 1700 14563 5317
subst 5243 5244 5244 5250 14564
subst 5243 5244 1700 5245 14565
+ 1699 14444
= 14567 14176
refl 14567
law 14569
subst 14568 14444 1 14455 14570
= 14559 14459
= 14558 1351
refl 14558
law 14574
subst 14573 1696 1588 2665 14575
refl 14559
law 14577
subst 14572 14558 1699 14576 14578
subst 14560 14567 1700 14571 14579
subst 14560 1700 1700 14566 14580
* 1359 14232
+ 14558 2685
= 14582 14583
spec 14478 1513 14479
spec 14584 1 14585
subst 14557 14559 1700 14581 14586
subst 5253 1588 1588 5302 5307
subst 14557 1698 1700 14587 14588
mp 1701 14556 14589
intro 14590
= 1696 0
* 222 1694
+ 14593 14444
= 14594 0
= 0 1588
spec 3 1587 2665
subst 14596 1588 1587 14597 5302
subst 5262 1587 1588 14598 5302
subst 5254 5255 5255 5261 14599
subst 5254 5255 1588 5256 14600
+ 1587 14444
= 14602 14232
refl 14602
law 14604
subst 14603 14444 1 14455 14605
= 14594 14459
= 14593 1351
refl 14593
law 14609
subst 14608 1694 1513 2665 14610
refl 14594
law 14612
subst 14607 14593 1587 14611 14613
subst 14595 14602 1588 14606 14614
subst 14595 1588 1588 14601 14615
* 1359 14288
+ 14593 2685
= 14617 14618
spec 14478 1441 14479
spec 14619 1 14620
subst 14592 14594 1588 14616 14621
subst 5264 1513 1513 5287 5292
subst 14592 1696 1588 14622 14623
mp 1697 14591 14624
intro 14625
= 1694 0
* 222 1468
+ 14628 2796
= 14629 0
+ 1501 1359
= 14631 0
= 1692 9239
refl 1692
law 14634
subst 14633 1359 1359 2811 14635
+ 0 1359
= 14631 14637
refl 14631
law 14639
subst 14638 1501 1502 9249 14640
subst 14632 1692 1692 14636 14641
subst 14632 1692 1513 2665 14642
+ 1501 2796
= 14644 9256
refl 14644
law 14646
subst 14645 2796 1359 2797 14647
+ 0 2796
= 14629 14649
= 14628 1351
refl 14628
law 14652
subst 14651 1468 1436 2665 14653
refl 14629
law 14655
subst 14650 14628 1501 14654 14656
subst 14630 14644 14631 14648 14657
subst 14630 14631 1513 14643 14658
* 1359 9296
+ 14628 2685
= 14660 14661
spec 14478 1424 14479
spec 14662 57 14663
subst 14627 14629 1513 14659 14664
subst 5275 1441 1441 3727 5277
subst 14627 1694 1513 14665 14666
mp 1695 14626 14667
intro 14668
= 1692 0
+ 14394 13990
= 14671 0
= 0 1513
subst 14673 1513 1513 5287 5287
+ 1512 13990
= 14675 14288
refl 14675
law 14677
subst 14676 13990 1 13998 14678
= 14671 14002
refl 14671
law 14681
subst 14680 14394 1512 14410 14682
subst 14672 14675 1513 14679 14683
subst 14672 1513 1513 14674 14684
spec 14418 1 14433
subst 14670 14671 1513 14685 14686
= 1692 14637
subst 14688 1502 1502 9248 14635
subst 14670 1692 1692 14636 14689
subst 14670 1692 1513 14687 14690
mp 1693 14669 14691
intro 14692
= 1688 0
* 222 1684
* 1652 1
+ 14695 14696
= 14697 0
= 1690 0
+ 1690 1
spec 3 1690 2665
= 14700 5208
refl 14700
law 14703
subst 14702 1 1 2679 14704
= 1690 2
= 0 1690
spec 3 1689 2665
subst 14707 1690 1689 14708 14037
subst 14706 1689 1690 14709 14037
subst 14699 14700 14700 14705 14710
subst 14699 14700 1690 14701 14711
+ 1689 14696
+ 1689 0
= 14713 14714
spec 52 1652 2665
refl 14713
law 14717
subst 14715 14696 1 14716 14718
+ 0 14696
= 14697 14720
= 14695 1351
refl 14695
law 14723
subst 14722 1684 1686 2665 14724
refl 14697
law 14726
subst 14721 14695 1689 14725 14727
subst 14698 14713 1690 14719 14728
subst 14698 1690 1690 14712 14729
+ 1651 0
* 1652 14731
+ 14695 5373
= 14732 14733
* 1652 1363
* 1652 8
* 222 14736
+ 14737 5373
= 14735 14738
all 14739
spec 1369 1652 2665
spec 14740 1544 14741
spec 14734 1 14742
subst 14694 14697 1690 14730 14743
= 1688 5373
refl 1652
law 14746
refl 1688
law 14748
subst 14745 1652 1652 14747 14749
subst 14694 1688 1690 14744 14750
mp 1691 14693 14751
intro 14752
= 1684 0
* 222 1680
+ 14755 14696
= 14756 0
= 1686 0
+ 1686 1
spec 3 1686 2665
= 14759 14085
refl 14759
law 14762
subst 14761 1 1 2679 14763
= 1686 2
= 0 1686
spec 3 1685 2665
subst 14766 1686 1685 14767 14093
subst 14765 1685 1686 14768 14093
subst 14758 14759 14759 14764 14769
subst 14758 14759 1686 14760 14770
+ 1685 14696
+ 1685 0
= 14772 14773
refl 14772
law 14775
subst 14774 14696 1 14716 14776
= 14756 14720
= 14755 1351
refl 14755
law 14780
subst 14779 1680 1682 2665 14781
refl 14756
law 14783
subst 14778 14755 1685 14782 14784
subst 14757 14772 1686 14777 14785
subst 14757 1686 1686 14771 14786
+ 1543 0
* 1652 14788
+ 14755 5373
= 14789 14790
spec 14740 1416 14741
spec 14791 1 14792
subst 14754 14756 1686 14787 14793
= 1684 5373
refl 1544
law 14796
refl 1684
law 14798
subst 14795 1544 1544 14797 14799
subst 14754 1684 1686 14794 14800
mp 1687 14753 14801
intro 14802
= 1680 0
* 222 1678
+ 14805 14696
= 14806 0
= 1682 0
+ 1682 1
spec 3 1682 2665
= 14809 14141
refl 14809
law 14812
subst 14811 1 1 2679 14813
= 1682 2
= 0 1682
spec 3 1681 2665
subst 14816 1682 1681 14817 14149
subst 14815 1681 1682 14818 14149
subst 14808 14809 14809 14814 14819
subst 14808 14809 1682 14810 14820
+ 1681 14696
+ 1681 0
= 14822 14823
refl 14822
law 14825
subst 14824 14696 1 14716 14826
= 14806 14720
= 14805 1351
refl 14805
law 14830
subst 14829 1678 1676 2665 14831
refl 14806
law 14833
subst 14828 14805 1681 14832 14834
subst 14807 14822 1682 14827 14835
subst 14807 1682 1682 14821 14836
* 1652 9160
+ 14805 5373
= 14838 14839
spec 14740 1412 14741
spec 14840 1 14841
subst 14804 14806 1682 14837 14842
= 1680 5373
refl 1680
law 14845
subst 14844 1416 1416 3123 14846
subst 14804 1680 1682 14843 14847
mp 1683 14803 14848
intro 14849
= 1678 0
* 222 1656
* 1652 57
+ 14852 14853
= 14854 0
+ 1672 1652
= 14856 0
+ 1673 0
= 1674 14858
refl 1674
law 14860
subst 14859 1652 1652 14747 14861
+ 0 1652
= 14856 14863
= 0 1673
spec 3 1672 2665
refl 1673
law 14867
subst 14865 1673 1672 14866 14868
refl 14856
law 14870
subst 14864 1672 1673 14869 14871
subst 14857 1674 1674 14862 14872
subst 14857 1674 1676 2665 14873
+ 1672 14853
+ 1672 0
= 14875 14876
spec 59 1652 2665
refl 14875
law 14879
subst 14877 14853 1652 14878 14880
+ 0 14853
= 14854 14882
= 14852 1351
refl 14852
law 14885
subst 14884 1656 1658 2665 14886
refl 14854
law 14888
subst 14883 14852 1672 14887 14889
subst 14855 14875 14856 14881 14890
subst 14855 14856 1676 14874 14891
* 1652 9271
+ 14852 5373
= 14893 14894
spec 14740 1359 14741
spec 14895 57 14896
subst 14851 14854 1676 14892 14897
= 1678 5373
refl 1678
law 14900
subst 14899 1412 1412 3017 14901
subst 14851 1678 1676 14898 14902
mp 1679 14850 14903
intro 14904
= 1674 0
* 222 1668
+ 14907 13990
= 14908 0
= 0 1676
subst 14910 1676 1676 14205 14205
+ 1675 13990
+ 1675 0
= 14912 14913
refl 14912
law 14915
subst 14914 13990 1 13998 14916
= 14908 14002
= 14907 1351
refl 14907
law 14920
subst 14919 1668 1670 2665 14921
refl 14908
law 14923
subst 14918 14907 1675 14922 14924
subst 14909 14912 1676 14917 14925
subst 14909 1676 1676 14911 14926
+ 1673 14731
+ 14907 5
= 14928 14929
+ 1672 8
+ 14931 14731
+ 14907 11
= 14932 14933
all 14934
+ 14931 1341
+ 1658 20
* 222 14937
+ 14938 11
= 14936 14939
all 14940
all 14941
spec 1349 1658 2665
spec 14942 1544 14943
spec 14935 1 14944
spec 14930 1 14945
subst 14906 14908 1676 14927 14946
= 1674 14863
subst 14948 1673 1673 14868 14861
subst 14906 1674 1674 14862 14949
subst 14906 1674 1676 14947 14950
mp 1677 14905 14951
intro 14952
= 1668 0
* 222 1664
+ 14955 13990
= 14956 0
= 0 1670
subst 14958 1670 1670 14261 14261
+ 1669 13990
+ 1669 0
= 14960 14961
refl 14960
law 14963
subst 14962 13990 1 13998 14964
= 14956 14002
= 14955 1351
refl 14955
law 14968
subst 14967 1664 1666 2665 14969
refl 14956
law 14971
subst 14966 14955 1669 14970 14972
subst 14957 14960 1670 14965 14973
subst 14957 1670 1670 14959 14974
+ 1658 14788
+ 14955 5
= 14976 14977
+ 1657 8
+ 14979 14788
+ 14955 11
= 14980 14981
all 14982
+ 14979 1341
+ 1652 20
* 222 14985
+ 14986 11
= 14984 14987
all 14988
all 14989
spec 1349 1652 2665
spec 14990 1416 14991
spec 14983 1 14992
spec 14978 1 14993
subst 14954 14956 1670 14975 14994
+ 1658 0
= 1668 14996
refl 1668
law 14998
subst 14997 1544 1544 14797 14999
+ 0 1544
= 1668 15001
refl 1658
law 15003
subst 15002 1658 1658 15004 14999
subst 14954 1668 1668 15000 15005
subst 14954 1668 1670 14995 15006
mp 1671 14953 15007
intro 15008
= 1664 0
* 222 1662
+ 15011 13990
= 15012 0
= 0 1666
subst 15014 1666 1666 14317 14317
+ 1665 13990
+ 1665 0
= 15016 15017
refl 15016
law 15019
subst 15018 13990 1 13998 15020
= 15012 14002
= 15011 1351
refl 15011
law 15024
subst 15023 1662 1571 2665 15025
refl 15012
law 15027
subst 15022 15011 1665 15026 15028
subst 15013 15016 1666 15021 15029
subst 15013 1666 1666 15015 15030
+ 1652 9160
+ 15011 5
= 15032 15033
+ 1651 8
+ 15035 9160
+ 15011 11
= 15036 15037
all 15038
+ 15035 1341
+ 1544 20
* 222 15041
+ 15042 11
= 15040 15043
all 15044
all 15045
spec 1349 1544 2665
spec 15046 1412 15047
spec 15039 1 15048
spec 15034 1 15049
subst 15010 15012 1666 15031 15050
+ 1652 0
= 1664 15052
refl 1664
law 15054
subst 15053 1416 1416 3123 15055
+ 0 1416
= 1664 15057
subst 15058 1652 1652 14747 15055
subst 15010 1664 1664 15056 15059
subst 15010 1664 1666 15051 15060
mp 1667 15009 15061
intro 15062
= 1662 0
* 222 1660
+ 15065 4919
= 15066 0
= 0 1571
subst 15068 1571 1571 14387 14387
+ 1565 4919
+ 1565 0
= 15070 15071
refl 15070
law 15073
subst 15072 4919 57 4920 15074
= 15066 9195
= 15065 1351
refl 15065
law 15078
subst 15077 1660 1502 2665 15079
refl 15066
law 15081
subst 15076 15065 1565 15080 15082
subst 15067 15070 1571 15075 15083
subst 15067 1571 1571 15069 15084
+ 1544 9271
+ 15065 5
= 15086 15087
+ 1543 8
+ 15089 9271
+ 15065 11
= 15090 15091
all 15092
+ 15089 1341
+ 1416 20
* 222 15095
+ 15096 11
= 15094 15097
all 15098
all 15099
spec 1349 1416 2665
spec 15100 1359 15101
spec 15093 1 15102
spec 15088 57 15103
subst 15064 15066 1571 15085 15104
+ 1544 0
= 1662 15106
refl 1662
law 15108
subst 15107 1412 1412 3017 15109
+ 0 1412
= 1662 15111
subst 15112 1544 1544 14797 15109
subst 15064 1662 1662 15110 15113
subst 15064 1662 1571 15105 15114
mp 1663 15063 15115
intro 15116
= 1660 0
* 222 1434
+ 15119 13990
= 15120 0
subst 9245 1502 1502 9248 9248
+ 1501 13990
= 15123 9256
refl 15123
law 15125
subst 15124 13990 1 13998 15126
= 15120 14002
= 15119 1351
refl 15119
law 15130
subst 15129 1434 1436 2665 15131
refl 15120
law 15133
subst 15128 15119 1501 15132 15134
subst 15121 15123 1502 15127 15135
subst 15121 1502 1502 15122 15136
+ 1416 9206
+ 15119 5
= 15138 15139
+ 1415 8
+ 15141 9206
+ 15119 11
= 15142 15143
all 15144
+ 15141 1341
+ 1412 20
* 222 15147
+ 15148 11
= 15146 15149
all 15150
all 15151
spec 1349 1412 2665
spec 15152 57 15153
spec 15145 1 15154
spec 15140 1 15155
subst 15118 15120 1502 15137 15156
= 1660 3002
refl 1660
law 15159
subst 15158 1359 1359 2811 15160
= 1660 14637
subst 15162 1416 1416 3123 15160
subst 15118 1660 1660 15161 15163
subst 15118 1660 1502 15157 15164
mp 1661 15117 15165
intro 15166
= 1656 0
* 222 14853
+ 15169 14696
= 15170 0
= 1658 0
+ 1658 1
spec 3 1658 2665
= 15173 14996
refl 15173
law 15176
subst 15175 1 1 2679 15177
= 1658 2
= 0 1658
spec 3 1657 2665
subst 15180 1658 1657 15181 15004
subst 15179 1657 1658 15182 15004
subst 15172 15173 15173 15178 15183
subst 15172 15173 1658 15174 15184
+ 1657 14696
+ 1657 0
= 15186 15187
refl 15186
law 15189
subst 15188 14696 1 14716 15190
= 15170 14720
= 15169 1351
refl 15169
law 15194
subst 15193 14853 1652 14878 15195
refl 15170
law 15197
subst 15192 15169 1657 15196 15198
subst 15171 15186 1658 15191 15199
subst 15171 1658 1658 15185 15200
* 1652 9206
+ 15169 5373
= 15202 15203
spec 14740 57 14741
spec 15204 1 15205
subst 15168 15170 1658 15201 15206
= 1656 5373
refl 1656
law 15209
subst 15208 1359 1359 2811 15210
subst 15168 1656 1658 15207 15211
mp 1659 15167 15212
intro 15213
= 1654 0
s 1646
= 15216 0
spec 1336 1646 2665
subst 15217 1650 1652 2665 15218
= 1654 199
refl 1654
law 15221
subst 15220 1648 1646 2665 15222
subst 15215 15216 1652 15219 15223
mp 1655 15214 15224
intro 15225
= 1650 0
* 222 1
+ 15228 57
+ 1646 15229
= 15230 0
+ 1538 1
* 222 15232
+ 15233 1357
= 15234 0
+ 1640 222
= 15236 0
* 222 1542
+ 15238 1
= 15239 0
= 0 1652
subst 15241 1652 1652 14747 14747
= 1652 14731
subst 15243 1 1 2679 14747
= 15239 2
= 15238 1351
refl 15238
law 15247
subst 15246 1542 1544 2665 15248
refl 15239
law 15250
subst 15245 15238 1651 15249 15251
subst 15240 1652 1652 15244 15252
subst 15240 1652 1652 15242 15253
spec 1355 1538 2665
subst 15237 15239 1652 15254 15255
+ 1640 1357
+ 1640 0
= 15257 15258
refl 15257
law 15260
subst 15259 1357 222 14344 15261
= 15234 14348
= 15233 1351
spec 3 1538 2665
refl 15233
law 15266
subst 15264 15232 1538 15265 15267
refl 15234
law 15269
subst 15263 15233 1640 15268 15270
subst 15235 15257 15236 15262 15271
subst 15235 15236 1652 15256 15272
+ 15228 0
+ 1646 15274
+ 15233 295
= 15275 15276
+ 1640 8
+ 15278 15274
+ 15233 11
= 15279 15280
all 15281
+ 15278 1341
+ 1538 20
* 222 15284
+ 15285 11
= 15283 15286
all 15287
all 15288
spec 1349 1538 2665
spec 15289 1 15290
spec 15282 57 15291
spec 15277 57 15292
subst 15231 15234 1652 15273 15293
+ 1646 0
= 1650 15295
= 0 15229
= 15229 0
= 15229 1335
= 15228 0
* 1357 1
mul0 1357
law 15302
= 15228 51
refl 15228
law 15305
subst 15304 222 1357 8212 15306
subst 15300 15301 1 15303 15307
refl 15229
law 15309
subst 15299 15228 1 15308 15310
subst 15298 4919 57 4920 15311
subst 15297 15229 57 15312 15310
refl 1650
law 15314
subst 15296 57 15229 15313 15315
= 1650 1335
refl 1646
law 15318
subst 15317 1646 1646 15319 15315
subst 15227 1650 15230 15316 15320
subst 15227 15230 1652 15294 15321
mp 1653 15226 15322
intro 15323
= 1648 0
s 1641
= 15326 0
spec 1336 1641 2665
subst 15327 1645 1646 2665 15328
= 1648 199
refl 1648
law 15331
subst 15330 1643 1641 2665 15332
subst 15325 15326 1646 15329 15333
mp 1649 15324 15334
intro 15335
= 1645 0
+ 1641 15229
= 15338 0
+ 15233 4919
= 15340 0
= 0 1646
subst 15342 1646 1646 15319 15319
+ 1640 4919
= 15344 15258
refl 15344
law 15346
subst 15345 4919 57 4920 15347
= 15340 9195
refl 15340
law 15350
subst 15349 15233 1640 15268 15351
subst 15341 15344 1646 15348 15352
subst 15341 1646 1646 15343 15353
+ 1641 15274
+ 15233 5
= 15355 15356
spec 15282 1 15291
spec 15357 57 15358
subst 15339 15340 1646 15354 15359
+ 1641 0
= 1645 15361
refl 1645
law 15363
subst 15362 57 15229 15313 15364
= 1645 1335
refl 1641
law 15367
subst 15366 1641 1641 15368 15364
subst 15337 1645 15338 15365 15369
subst 15337 15338 1646 15360 15370
mp 1647 15336 15371
intro 15372
= 1643 0
s 1635
= 15375 0
spec 1336 1635 2665
subst 15376 1639 1641 2665 15377
= 1643 199
refl 1643
law 15380
subst 15379 1637 1635 2665 15381
subst 15374 15375 1641 15378 15382
mp 1644 15373 15383
intro 15384
= 1639 0
+ 1635 15229
= 15387 0
+ 1533 1
* 222 15389
+ 15390 1357
= 15391 0
+ 1629 222
= 15393 0
* 222 1537
+ 15395 1
= 15396 0
= 0 1641
subst 15398 1641 1641 15368 15368
= 1641 15258
subst 15400 1 1 2679 15368
= 15396 2
= 15395 1351
refl 15395
law 15404
subst 15403 1537 1538 2665 15405
refl 15396
law 15407
subst 15402 15395 1640 15406 15408
subst 15397 1641 1641 15401 15409
subst 15397 1641 1641 15399 15410
spec 1355 1533 2665
subst 15394 15396 1641 15411 15412
+ 1629 1357
+ 1629 0
= 15414 15415
refl 15414
law 15417
subst 15416 1357 222 14344 15418
= 15391 14348
= 15390 1351
spec 3 1533 2665
refl 15390
law 15423
subst 15421 15389 1533 15422 15424
refl 15391
law 15426
subst 15420 15390 1629 15425 15427
subst 15392 15414 15393 15419 15428
subst 15392 15393 1641 15413 15429
+ 1635 15274
+ 15390 295
= 15431 15432
+ 1629 8
+ 15434 15274
+ 15390 11
= 15435 15436
all 15437
+ 15434 1341
+ 1533 20
* 222 15440
+ 15441 11
= 15439 15442
all 15443
all 15444
spec 1349 1533 2665
spec 15445 1 15446
spec 15438 57 15447
spec 15433 57 15448
subst 15388 15391 1641 15430 15449
+ 1635 0
= 1639 15451
refl 1639
law 15453
subst 15452 57 15229 15313 15454
= 1639 1335
refl 1635
law 15457
subst 15456 1635 1635 15458 15454
subst 15386 1639 15387 15455 15459
subst 15386 15387 1641 15450 15460
mp 1642 15385 15461
intro 15462
= 1637 0
s 1630
= 15465 0
spec 1336 1630 2665
subst 15466 1634 1635 2665 15467
= 1637 199
refl 1637
law 15470
subst 15469 1632 1630 2665 15471
subst 15464 15465 1635 15468 15472
mp 1638 15463 15473
intro 15474
= 1634 0
+ 1630 15229
= 15477 0
+ 15390 4919
= 15479 0
= 0 1635
subst 15481 1635 1635 15458 15458
+ 1629 4919
= 15483 15415
refl 15483
law 15485
subst 15484 4919 57 4920 15486
= 15479 9195
refl 15479
law 15489
subst 15488 15390 1629 15425 15490
subst 15480 15483 1635 15487 15491
subst 15480 1635 1635 15482 15492
+ 1630 15274
+ 15390 5
= 15494 15495
spec 15438 1 15447
spec 15496 57 15497
subst 15478 15479 1635 15493 15498
+ 1630 0
= 1634 15500
refl 1634
law 15502
subst 15501 57 15229 15313 15503
= 1634 1335
refl 1630
law 15506
subst 15505 1630 1630 15507 15503
subst 15476 1634 15477 15504 15508
subst 15476 15477 1635 15499 15509
mp 1636 15475 15510
intro 15511
= 1632 0
s 1624
= 15514 0
spec 1336 1624 2665
subst 15515 1628 1630 2665 15516
= 1632 199
refl 1632
law 15519
subst 15518 1626 1624 2665 15520
subst 15513 15514 1630 15517 15521
mp 1633 15512 15522
intro 15523
= 1628 0
+ 1624 15229
= 15526 0
+ 1527 1
* 222 15528
+ 15529 1357
= 15530 0
+ 1618 222
= 15532 0
* 222 1531
+ 15534 1
= 15535 0
= 0 1630
subst 15537 1630 1630 15507 15507
= 1630 15415
subst 15539 1 1 2679 15507
= 15535 2
= 15534 1351
refl 15534
law 15543
subst 15542 1531 1533 2665 15544
refl 15535
law 15546
subst 15541 15534 1629 15545 15547
subst 15536 1630 1630 15540 15548
subst 15536 1630 1630 15538 15549
spec 1355 1527 2665
subst 15533 15535 1630 15550 15551
+ 1618 1357
+ 1618 0
= 15553 15554
refl 15553
law 15556
subst 15555 1357 222 14344 15557
= 15530 14348
= 15529 1351
spec 3 1527 2665
refl 15529
law 15562
subst 15560 15528 1527 15561 15563
refl 15530
law 15565
subst 15559 15529 1618 15564 15566
subst 15531 15553 15532 15558 15567
subst 15531 15532 1630 15552 15568
+ 1624 15274
+ 15529 295
= 15570 15571
+ 1618 8
+ 15573 15274
+ 15529 11
= 15574 15575
all 15576
+ 15573 1341
+ 1527 20
* 222 15579
+ 15580 11
= 15578 15581
all 15582
all 15583
spec 1349 1527 2665
spec 15584 1 15585
spec 15577 57 15586
spec 15572 57 15587
subst 15527 15530 1630 15569 15588
+ 1624 0
= 1628 15590
refl 1628
law 15592
subst 15591 57 15229 15313 15593
= 1628 1335
refl 1624
law 15596
subst 15595 1624 1624 15597 15593
subst 15525 1628 15526 15594 15598
subst 15525 15526 1630 15589 15599
mp 1631 15524 15600
intro 15601
= 1626 0
s 1619
= 15604 0
spec 1336 1619 2665
subst 15605 1623 1624 2665 15606
= 1626 199
refl 1626
law 15609
subst 15608 1621 1619 2665 15610
subst 15603 15604 1624 15607 15611
mp 1627 15602 15612
intro 15613
= 1623 0
+ 1619 15229
= 15616 0
+ 15529 4919
= 15618 0
= 0 1624
subst 15620 1624 1624 15597 15597
+ 1618 4919
= 15622 15554
refl 15622
law 15624
subst 15623 4919 57 4920 15625
= 15618 9195
refl 15618
law 15628
subst 15627 15529 1618 15564 15629
subst 15619 15622 1624 15626 15630
subst 15619 1624 1624 15621 15631
+ 1619 15274
+ 15529 5
= 15633 15634
spec 15577 1 15586
spec 15635 57 15636
subst 15617 15618 1624 15632 15637
+ 1619 0
= 1623 15639
refl 1623
law 15641
subst 15640 57 15229 15313 15642
= 1623 1335
refl 1619
law 15645
subst 15644 1619 1619 15646 15642
subst 15615 1623 15616 15643 15647
subst 15615 15616 1624 15638 15648
mp 1625 15614 15649
intro 15650
s 1613
= 15652 0
spec 1336 1613 2665
subst 15653 1617 1619 2665 15654
subst 7637 1615 1613 2665 6310
subst 7206 15652 1619 15655 15656
mp 1622 15651 15657
intro 15658
= 1617 0
+ 1613 15229
= 15661 0
* 222 2754
+ 15663 1357
= 15664 0
+ 1384 222
= 15666 0
* 222 1526
+ 15668 1
= 15669 0
= 0 1619
subst 15671 1619 1619 15646 15646
= 1619 15554
subst 15673 1 1 2679 15646
= 15669 2
= 15668 1351
refl 15668
law 15677
subst 15676 1526 1527 2665 15678
refl 15669
law 15680
subst 15675 15668 1618 15679 15681
subst 15670 1619 1619 15674 15682
subst 15670 1619 1619 15672 15683
spec 1355 1381 2665
subst 15667 15669 1619 15684 15685
+ 1384 1357
= 15687 9190
refl 15687
law 15689
subst 15688 1357 222 14344 15690
= 15664 14348
= 15663 1351
refl 15663
law 15694
subst 15693 2754 1381 2755 15695
refl 15664
law 15697
subst 15692 15663 1384 15696 15698
subst 15665 15687 15666 15691 15699
subst 15665 15666 1619 15686 15700
+ 1613 15274
+ 15663 295
= 15702 15703
+ 1384 8
+ 15705 15274
+ 15663 11
= 15706 15707
all 15708
+ 15705 1341
+ 1381 20
* 222 15711
+ 15712 11
= 15710 15713
all 15714
all 15715
spec 1349 1381 2665
spec 15716 1 15717
spec 15709 57 15718
spec 15704 57 15719
subst 15662 15664 1619 15701 15720
subst 6313 57 15229 15313 6315
= 1617 1335
subst 15723 1613 1613 9187 6315
subst 15660 1617 15661 15722 15724
subst 15660 15661 1619 15721 15725
mp 1620 15659 15726
intro 15727
= 4146 0
spec 1336 1385 2665
subst 15729 1612 1613 2665 15730
subst 7655 1610 1385 2665 6082
subst 7638 4146 1613 15731 15732
mp 1616 15728 15733
intro 15734
= 1612 0
+ 1385 15229
= 15737 0
+ 15663 4919
= 15739 0
= 15739 9195
refl 15739
law 15742
subst 15741 15663 1384 15696 15743
subst 15740 9189 1613 9194 15744
subst 15740 1613 1613 9188 15745
+ 1385 15274
+ 15663 5
= 15747 15748
spec 15709 1 15718
spec 15749 57 15750
subst 15738 15739 1613 15746 15751
= 1612 2745
refl 1612
law 15754
subst 15753 57 15229 15313 15755
= 1612 1335
subst 15757 1385 1385 2871 15755
subst 15736 1612 15737 15756 15758
subst 15736 15737 1613 15752 15759
mp 1614 15735 15760
intro 15761
s 1604
= 15763 0
spec 1336 1604 2665
subst 15764 1608 1385 2665 15765
subst 7673 1606 1604 2665 8357
subst 7656 15763 1385 15766 15767
mp 1611 15762 15768
intro 15769
= 1608 0
+ 1604 15229
= 15772 0
+ 1518 1
* 222 15774
+ 15775 1357
= 15776 0
= 15776 14348
= 15775 1351
spec 3 1518 2665
refl 15775
law 15781
subst 15779 15774 1518 15780 15782
refl 15776
law 15784
subst 15778 15775 1598 15783 15785
subst 15777 14342 14327 14347 15786
subst 15777 14327 1385 14341 15787
+ 1604 15274
+ 15775 295
= 15789 15790
+ 9210 15274
+ 15775 11
= 15792 15793
all 15794
spec 9221 1 9222
spec 15795 57 15796
spec 15791 57 15797
subst 15773 15776 1385 15788 15798
+ 1604 0
= 1608 15800
refl 1608
law 15802
subst 15801 57 15229 15313 15803
= 1608 1335
refl 1604
law 15806
subst 15805 1604 1604 15807 15803
subst 15771 1608 15772 15804 15808
subst 15771 15772 1385 15799 15809
mp 1609 15770 15810
intro 15811
s 1599
= 15813 0
spec 1336 1599 2665
subst 15814 1603 1604 2665 15815
subst 7691 1601 1599 2665 8352
subst 7674 15813 1604 15816 15817
mp 1607 15812 15818
intro 15819
= 1603 0
+ 1599 15229
= 15822 0
+ 15775 4919
= 15824 0
= 0 1604
subst 15826 1604 1604 15807 15807
+ 1598 4919
= 15828 9143
refl 15828
law 15830
subst 15829 4919 57 4920 15831
= 15824 9195
refl 15824
law 15834
subst 15833 15775 1598 15783 15835
subst 15825 15828 1604 15832 15836
subst 15825 1604 1604 15827 15837
+ 1599 15274
+ 15775 5
= 15839 15840
spec 15795 1 15796
spec 15841 57 15842
subst 15823 15824 1604 15838 15843
= 1603 9125
refl 1603
law 15846
subst 15845 57 15229 15313 15847
= 1603 1335
subst 15849 1599 1599 9135 15847
subst 15821 1603 15822 15848 15850
subst 15821 15822 1604 15844 15851
mp 1605 15820 15852
intro 15853
s 1593
= 15855 0
spec 1336 1593 2665
subst 15856 1597 1599 2665 15857
subst 7709 1595 1593 2665 8347
subst 7692 15855 1599 15858 15859
mp 1602 15854 15860
intro 15861
= 1597 0
+ 1593 15229
= 15864 0
* 222 5266
+ 15866 1357
= 15867 0
+ 1587 222
= 15869 0
* 222 1517
+ 15871 1
= 15872 0
subst 9132 1599 1599 9135 9135
= 1599 9143
subst 15875 1 1 2679 9135
= 15872 2
= 15871 1351
refl 15871
law 15879
subst 15878 1517 1518 2665 15880
refl 15872
law 15882
subst 15877 15871 1598 15881 15883
subst 15873 1599 1599 15876 15884
subst 15873 1599 1599 15874 15885
spec 1355 1513 2665
subst 15870 15872 1599 15886 15887
+ 1587 1357
= 15889 14232
refl 15889
law 15891
subst 15890 1357 222 14344 15892
= 15867 14348
= 15866 1351
refl 15866
law 15896
subst 15895 5266 1513 5267 15897
refl 15867
law 15899
subst 15894 15866 1587 15898 15900
subst 15868 15889 15869 15893 15901
subst 15868 15869 1599 15888 15902
+ 1593 15274
+ 15866 295
= 15904 15905
+ 1587 8
+ 15907 15274
+ 15866 11
= 15908 15909
all 15910
+ 15907 1341
+ 1513 20
* 222 15913
+ 15914 11
= 15912 15915
all 15916
all 15917
spec 1349 1513 2665
spec 15918 1 15919
spec 15911 57 15920
spec 15906 57 15921
subst 15865 15867 1599 15903 15922
+ 1593 0
= 1597 15924
refl 1597
law 15926
subst 15925 57 15229 15313 15927
= 1597 1335
refl 1593
law 15930
subst 15929 1593 1593 15931 15927
subst 15863 1597 15864 15928 15932
subst 15863 15864 1599 15923 15933
mp 1600 15862 15934
intro 15935
s 1588
= 15937 0
spec 1336 1588 2665
subst 15938 1592 1593 2665 15939
subst 7727 1590 1588 2665 8342
subst 7710 15937 1593 15940 15941
mp 1596 15936 15942
intro 15943
= 1592 0
+ 1588 15229
= 15946 0
+ 15866 4919
= 15948 0
= 0 1593
subst 15950 1593 1593 15931 15931
+ 1587 4919
= 15952 14232
refl 15952
law 15954
subst 15953 4919 57 4920 15955
= 15948 9195
refl 15948
law 15958
subst 15957 15866 1587 15898 15959
subst 15949 15952 1593 15956 15960
subst 15949 1593 1593 15951 15961
+ 1588 15274
+ 15866 5
= 15963 15964
spec 15911 1 15920
spec 15965 57 15966
subst 15947 15948 1593 15962 15967
= 1592 5257
refl 1592
law 15970
subst 15969 57 15229 15313 15971
= 1592 1335
subst 15973 1588 1588 5302 15971
subst 15945 1592 15946 15972 15974
subst 15945 15946 1593 15968 15975
mp 1594 15944 15976
intro 15977
s 1582
= 15979 0
spec 1336 1582 2665
subst 15980 1586 1588 2665 15981
subst 7745 1584 1582 2665 8337
subst 7728 15979 1588 15982 15983
mp 1591 15978 15984
intro 15985
= 1586 0
+ 1582 15229
= 15988 0
+ 1507 1
* 222 15990
+ 15991 1357
= 15992 0
+ 1576 222
= 15994 0
* 222 1511
+ 15996 1
= 15997 0
subst 14596 1588 1588 5302 5302
= 1588 14232
subst 16000 1 1 2679 5302
= 15997 2
= 15996 1351
refl 15996
law 16004
subst 16003 1511 1513 2665 16005
refl 15997
law 16007
subst 16002 15996 1587 16006 16008
subst 15998 1588 1588 16001 16009
subst 15998 1588 1588 15999 16010
spec 1355 1507 2665
subst 15995 15997 1588 16011 16012
+ 1576 1357
+ 1576 0
= 16014 16015
refl 16014
law 16017
subst 16016 1357 222 14344 16018
= 15992 14348
= 15991 1351
spec 3 1507 2665
refl 15991
law 16023
subst 16021 15990 1507 16022 16024
refl 15992
law 16026
subst 16020 15991 1576 16025 16027
subst 15993 16014 15994 16019 16028
subst 15993 15994 1588 16013 16029
+ 1582 15274
+ 15991 295
= 16031 16032
+ 1576 8
+ 16034 15274
+ 15991 11
= 16035 16036
all 16037
+ 16034 1341
+ 1507 20
* 222 16040
+ 16041 11
= 16039 16042
all 16043
all 16044
spec 1349 1507 2665
spec 16045 1 16046
spec 16038 57 16047
spec 16033 57 16048
subst 15989 15992 1588 16030 16049
+ 1582 0
= 1586 16051
refl 1586
law 16053
subst 16052 57 15229 15313 16054
= 1586 1335
refl 1582
law 16057
subst 16056 1582 1582 16058 16054
subst 15987 1586 15988 16055 16059
subst 15987 15988 1588 16050 16060
mp 1589 15986 16061
intro 16062
s 1577
= 16064 0
spec 1336 1577 2665
subst 16065 1581 1582 2665 16066
subst 7763 1579 1577 2665 8332
subst 7746 16064 1582 16067 16068
mp 1585 16063 16069
intro 16070
= 1581 0
+ 1577 15229
= 16073 0
+ 15991 4919
= 16075 0
= 0 1582
subst 16077 1582 1582 16058 16058
+ 1576 4919
= 16079 16015
refl 16079
law 16081
subst 16080 4919 57 4920 16082
= 16075 9195
refl 16075
law 16085
subst 16084 15991 1576 16025 16086
subst 16076 16079 1582 16083 16087
subst 16076 1582 1582 16078 16088
+ 1577 15274
+ 15991 5
= 16090 16091
spec 16038 1 16047
spec 16092 57 16093
subst 16074 16075 1582 16089 16094
+ 1577 0
= 1581 16096
refl 1581
law 16098
subst 16097 57 15229 15313 16099
= 1581 1335
refl 1577
law 16102
subst 16101 1577 1577 16103 16099
subst 16072 1581 16073 16100 16104
subst 16072 16073 1582 16095 16105
mp 1583 16071 16106
intro 16107
s 1571
= 16109 0
spec 1336 1571 2665
subst 16110 1575 1577 2665 16111
subst 7781 1573 1571 2665 8327
subst 7764 16109 1577 16112 16113
mp 1580 16108 16114
intro 16115
= 1575 0
+ 1571 15229
= 16118 0
+ 1502 1
* 222 16120
+ 16121 1357
= 16122 0
+ 1565 222
= 16124 0
* 222 1506
+ 16126 1
= 16127 0
= 0 1577
subst 16129 1577 1577 16103 16103
= 1577 16015
subst 16131 1 1 2679 16103
= 16127 2
= 16126 1351
refl 16126
law 16135
subst 16134 1506 1507 2665 16136
refl 16127
law 16138
subst 16133 16126 1576 16137 16139
subst 16128 1577 1577 16132 16140
subst 16128 1577 1577 16130 16141
spec 1355 1502 2665
subst 16125 16127 1577 16142 16143
+ 1565 1357
= 16145 15071
refl 16145
law 16147
subst 16146 1357 222 14344 16148
= 16122 14348
= 16121 1351
spec 3 1502 2665
refl 16121
law 16153
subst 16151 16120 1502 16152 16154
refl 16122
law 16156
subst 16150 16121 1565 16155 16157
subst 16123 16145 16124 16149 16158
subst 16123 16124 1577 16144 16159
+ 1571 15274
+ 16121 295
= 16161 16162
+ 14362 15274
+ 16121 11
= 16164 16165
all 16166
spec 14373 1 14374
spec 16167 57 16168
spec 16163 57 16169
subst 16119 16122 1577 16160 16170
= 1575 14379
refl 1575
law 16173
subst 16172 57 15229 15313 16174
= 1575 1335
subst 16176 1571 1571 14387 16174
subst 16117 1575 16118 16175 16177
subst 16117 16118 1577 16171 16178
mp 1578 16116 16179
intro 16180
s 1566
= 16182 0
spec 1336 1566 2665
subst 16183 1570 1571 2665 16184
subst 7799 1568 1566 2665 8322
subst 7782 16182 1571 16185 16186
mp 1574 16181 16187
intro 16188
= 1570 0
+ 1566 15229
= 16191 0
+ 16121 4919
= 16193 0
= 16193 9195
refl 16193
law 16196
subst 16195 16121 1565 16155 16197
subst 16194 15070 1571 15075 16198
subst 16194 1571 1571 15069 16199
+ 1566 15274
+ 16121 5
= 16201 16202
spec 16167 1 16168
spec 16203 57 16204
subst 16192 16193 1571 16200 16205
+ 1566 0
= 1570 16207
refl 1570
law 16209
subst 16208 57 15229 15313 16210
= 1570 1335
refl 1566
law 16213
subst 16212 1566 1566 16214 16210
subst 16190 1570 16191 16211 16215
subst 16190 16191 1571 16206 16216
mp 1572 16189 16217
intro 16218
s 1560
= 16220 0
spec 1336 1560 2665
subst 16221 1564 1566 2665 16222
subst 7817 1562 1560 2665 8317
subst 7800 16220 1566 16223 16224
mp 1569 16219 16225
intro 16226
= 1564 0
+ 1560 15229
= 16229 0
+ 1421 1
* 222 16231
+ 16232 1357
= 16233 0
+ 1554 222
= 16235 0
* 222 1500
+ 16237 1
= 16238 0
= 0 1566
subst 16240 1566 1566 16214 16214
= 1566 15071
subst 16242 1 1 2679 16214
= 16238 2
= 16237 1351
refl 16237
law 16246
subst 16245 1500 1502 2665 16247
refl 16238
law 16249
subst 16244 16237 1565 16248 16250
subst 16239 1566 1566 16243 16251
subst 16239 1566 1566 16241 16252
spec 1355 1421 2665
subst 16236 16238 1566 16253 16254
+ 1554 1357
+ 1554 0
= 16256 16257
refl 16256
law 16259
subst 16258 1357 222 14344 16260
= 16233 14348
= 16232 1351
spec 3 1421 2665
refl 16232
law 16265
subst 16263 16231 1421 16264 16266
refl 16233
law 16268
subst 16262 16232 1554 16267 16269
subst 16234 16256 16235 16261 16270
subst 16234 16235 1566 16255 16271
+ 1560 15274
+ 16232 295
= 16273 16274
+ 1554 8
+ 16276 15274
+ 16232 11
= 16277 16278
all 16279
+ 16276 1341
+ 1421 20
* 222 16282
+ 16283 11
= 16281 16284
all 16285
all 16286
spec 1349 1421 2665
spec 16287 1 16288
spec 16280 57 16289
spec 16275 57 16290
subst 16230 16233 1566 16272 16291
+ 1560 0
= 1564 16293
refl 1564
law 16295
subst 16294 57 15229 15313 16296
= 1564 1335
refl 1560
law 16299
subst 16298 1560 1560 16300 16296
subst 16228 1564 16229 16297 16301
subst 16228 16229 1566 16292 16302
mp 1567 16227 16303
intro 16304
s 1555
= 16306 0
spec 1336 1555 2665
subst 16307 1559 1560 2665 16308
subst 7835 1557 1555 2665 8312
subst 7818 16306 1560 16309 16310
mp 1563 16305 16311
intro 16312
= 1559 0
+ 1555 15229
= 16315 0
+ 16232 4919
= 16317 0
= 0 1560
subst 16319 1560 1560 16300 16300
+ 1554 4919
= 16321 16257
refl 16321
law 16323
subst 16322 4919 57 4920 16324
= 16317 9195
refl 16317
law 16327
subst 16326 16232 1554 16267 16328
subst 16318 16321 1560 16325 16329
subst 16318 1560 1560 16320 16330
+ 1555 15274
+ 16232 5
= 16332 16333
spec 16280 1 16289
spec 16334 57 16335
subst 16316 16317 1560 16331 16336
+ 1555 0
= 1559 16338
refl 1559
law 16340
subst 16339 57 15229 15313 16341
= 1559 1335
refl 1555
law 16344
subst 16343 1555 1555 16345 16341
subst 16314 1559 16315 16342 16346
subst 16314 16315 1560 16337 16347
mp 1561 16313 16348
intro 16349
s 1549
= 16351 0
spec 1336 1549 2665
subst 16352 1553 1555 2665 16353
subst 7853 1551 1549 2665 8307
subst 7836 16351 1555 16354 16355
mp 1558 16350 16356
intro 16357
= 1553 0
+ 1549 15229
= 16360 0
* 222 3115
+ 16362 1357
= 16363 0
+ 1543 222
= 16365 0
* 222 1420
+ 16367 1
= 16368 0
= 0 1555
subst 16370 1555 1555 16345 16345
= 1555 16257
subst 16372 1 1 2679 16345
= 16368 2
= 16367 1351
refl 16367
law 16376
subst 16375 1420 1421 2665 16377
refl 16368
law 16379
subst 16374 16367 1554 16378 16380
subst 16369 1555 1555 16373 16381
subst 16369 1555 1555 16371 16382
spec 1355 1416 2665
subst 16366 16368 1555 16383 16384
+ 1543 1357
= 16386 14788
refl 16386
law 16388
subst 16387 1357 222 14344 16389
= 16363 14348
= 16362 1351
refl 16362
law 16393
subst 16392 3115 1416 3116 16394
refl 16363
law 16396
subst 16391 16362 1543 16395 16397
subst 16364 16386 16365 16390 16398
subst 16364 16365 1555 16385 16399
+ 1549 15274
+ 16362 295
= 16401 16402
+ 15089 15274
+ 16362 11
= 16404 16405
all 16406
spec 15100 1 15101
spec 16407 57 16408
spec 16403 57 16409
subst 16361 16363 1555 16400 16410
+ 1549 0
= 1553 16412
refl 1553
law 16414
subst 16413 57 15229 15313 16415
= 1553 1335
refl 1549
law 16418
subst 16417 1549 1549 16419 16415
subst 16359 1553 16360 16416 16420
subst 16359 16360 1555 16411 16421
mp 1556 16358 16422
intro 16423
s 1544
= 16425 0
spec 1336 1544 2665
subst 16426 1548 1549 2665 16427
subst 7871 1546 1544 2665 8302
subst 7854 16425 1549 16428 16429
mp 1552 16424 16430
intro 16431
= 1548 0
+ 1544 15229
= 16434 0
+ 16362 4919
= 16436 0
= 0 1549
subst 16438 1549 1549 16419 16419
+ 1543 4919
= 16440 14788
refl 16440
law 16442
subst 16441 4919 57 4920 16443
= 16436 9195
refl 16436
law 16446
subst 16445 16362 1543 16395 16447
subst 16437 16440 1549 16444 16448
subst 16437 1549 1549 16439 16449
+ 1544 15274
+ 16362 5
= 16451 16452
spec 16407 1 16408
spec 16453 57 16454
subst 16435 16436 1549 16450 16455
= 1548 15106
refl 1548
law 16458
subst 16457 57 15229 15313 16459
= 1548 1335
subst 16461 1544 1544 14797 16459
subst 16433 1548 16434 16460 16462
subst 16433 16434 1549 16456 16463
mp 1550 16432 16464
intro 16465
s 1538
= 16467 0
spec 1336 1538 2665
subst 16468 1542 1544 2665 16469
subst 7889 1540 1538 2665 8297
subst 7872 16467 1544 16470 16471
mp 1547 16466 16472
intro 16473
= 1542 0
+ 1538 15229
= 16476 0
+ 1450 1
* 222 16478
+ 16479 1357
= 16480 0
+ 1532 222
= 16482 0
* 222 1454
+ 16484 1
= 16485 0
= 0 1544
subst 16487 1544 1544 14797 14797
= 1544 14788
subst 16489 1 1 2679 14797
= 16485 2
= 16484 1351
refl 16484
law 16493
subst 16492 1454 1416 2665 16494
refl 16485
law 16496
subst 16491 16484 1543 16495 16497
subst 16486 1544 1544 16490 16498
subst 16486 1544 1544 16488 16499
spec 1355 1450 2665
subst 16483 16485 1544 16500 16501
+ 1532 1357
+ 1532 0
= 16503 16504
refl 16503
law 16506
subst 16505 1357 222 14344 16507
= 16480 14348
= 16479 1351
spec 3 1450 2665
refl 16479
law 16512
subst 16510 16478 1450 16511 16513
refl 16480
law 16515
subst 16509 16479 1532 16514 16516
subst 16481 16503 16482 16508 16517
subst 16481 16482 1544 16502 16518
+ 1538 15274
+ 16479 295
= 16520 16521
+ 1532 8
+ 16523 15274
+ 16479 11
= 16524 16525
all 16526
+ 16523 1341
+ 1450 20
* 222 16529
+ 16530 11
= 16528 16531
all 16532
all 16533
spec 1349 1450 2665
spec 16534 1 16535
spec 16527 57 16536
spec 16522 57 16537
subst 16477 16480 1544 16519 16538
+ 1538 0
= 1542 16540
refl 1542
law 16542
subst 16541 57 15229 15313 16543
= 1542 1335
refl 1538
law 16546
subst 16545 1538 1538 16547 16543
subst 16475 1542 16476 16544 16548
subst 16475 16476 1544 16539 16549
mp 1545 16474 16550
intro 16551
s 1533
= 16553 0
spec 1336 1533 2665
subst 16554 1537 1538 2665 16555
subst 7907 1535 1533 2665 8292
subst 7890 16553 1538 16556 16557
mp 1541 16552 16558
intro 16559
= 1537 0
+ 1533 15229
= 16562 0
+ 16479 4919
= 16564 0
= 0 1538
subst 16566 1538 1538 16547 16547
+ 1532 4919
= 16568 16504
refl 16568
law 16570
subst 16569 4919 57 4920 16571
= 16564 9195
refl 16564
law 16574
subst 16573 16479 1532 16514 16575
subst 16565 16568 1538 16572 16576
subst 16565 1538 1538 16567 16577
+ 1533 15274
+ 16479 5
= 16579 16580
spec 16527 1 16536
spec 16581 57 16582
subst 16563 16564 1538 16578 16583
+ 1533 0
= 1537 16585
refl 1537
law 16587
subst 16586 57 15229 15313 16588
= 1537 1335
refl 1533
law 16591
subst 16590 1533 1533 16592 16588
subst 16561 1537 16562 16589 16593
subst 16561 16562 1538 16584 16594
mp 1539 16560 16595
intro 16596
s 1527
= 16598 0
spec 1336 1527 2665
subst 16599 1531 1533 2665 16600
subst 7925 1529 1527 2665 8287
subst 7908 16598 1533 16601 16602
mp 1536 16597 16603
intro 16604
= 1531 0
+ 1527 15229
= 16607 0
* 222 2765
+ 16609 1357
= 16610 0
+ 1380 222
= 16612 0
* 222 1449
+ 16614 1
= 16615 0
= 0 1533
subst 16617 1533 1533 16592 16592
= 1533 16504
subst 16619 1 1 2679 16592
= 16615 2
= 16614 1351
refl 16614
law 16623
subst 16622 1449 1450 2665 16624
refl 16615
law 16626
subst 16621 16614 1532 16625 16627
subst 16616 1533 1533 16620 16628
subst 16616 1533 1533 16618 16629
spec 1355 1377 2665
subst 16613 16615 1533 16630 16631
+ 1380 1357
+ 1380 0
= 16633 16634
refl 16633
law 16636
subst 16635 1357 222 14344 16637
= 16610 14348
= 16609 1351
refl 16609
law 16641
subst 16640 2765 1377 2766 16642
refl 16610
law 16644
subst 16639 16609 1380 16643 16645
subst 16611 16633 16612 16638 16646
subst 16611 16612 1533 16632 16647
+ 1527 15274
+ 16609 295
= 16649 16650
+ 1380 8
+ 16652 15274
+ 16609 11
= 16653 16654
all 16655
+ 16652 1341
+ 1377 20
* 222 16658
+ 16659 11
= 16657 16660
all 16661
all 16662
spec 1349 1377 2665
spec 16663 1 16664
spec 16656 57 16665
spec 16651 57 16666
subst 16608 16610 1533 16648 16667
+ 1527 0
= 1531 16669
refl 1531
law 16671
subst 16670 57 15229 15313 16672
= 1531 1335
refl 1527
law 16675
subst 16674 1527 1527 16676 16672
subst 16606 1531 16607 16673 16677
subst 16606 16607 1533 16668 16678
mp 1534 16605 16679
intro 16680
= 4317 0
spec 1336 1381 2665
subst 16682 1526 1527 2665 16683
subst 7943 1524 1381 2665 8282
subst 7926 4317 1527 16684 16685
mp 1530 16681 16686
intro 16687
= 1526 0
+ 1381 15229
= 16690 0
+ 16609 4919
= 16692 0
= 0 1527
subst 16694 1527 1527 16676 16676
+ 1380 4919
= 16696 16634
refl 16696
law 16698
subst 16697 4919 57 4920 16699
= 16692 9195
refl 16692
law 16702
subst 16701 16609 1380 16643 16703
subst 16693 16696 1527 16700 16704
subst 16693 1527 1527 16695 16705
+ 1381 15274
+ 16609 5
= 16707 16708
spec 16656 1 16665
spec 16709 57 16710
subst 16691 16692 1527 16706 16711
= 1526 2756
refl 1526
law 16714
subst 16713 57 15229 15313 16715
= 1526 1335
subst 16717 1381 1381 2856 16715
subst 16689 1526 16690 16716 16718
subst 16689 16690 1527 16712 16719
mp 1528 16688 16720
intro 16721
s 1518
= 16723 0
spec 1336 1518 2665
subst 16724 1522 1381 2665 16725
subst 7961 1520 1518 2665 8277
subst 7944 16723 1381 16726 16727
mp 1525 16722 16728
intro 16729
= 1522 0
+ 1518 15229
= 16732 0
+ 1441 1
* 222 16734
+ 16735 1357
= 16736 0
+ 1512 222
= 16738 0
* 222 1445
+ 16740 1
= 16741 0
subst 4469 1381 1381 2856 2856
= 1381 16634
subst 16744 1 1 2679 2856
= 16741 2
= 16740 1351
refl 16740
law 16748
subst 16747 1445 1377 2665 16749
refl 16741
law 16751
subst 16746 16740 1380 16750 16752
subst 16742 1381 1381 16745 16753
subst 16742 1381 1381 16743 16754
spec 1355 1441 2665
subst 16739 16741 1381 16755 16756
+ 1512 1357
= 16758 14288
refl 16758
law 16760
subst 16759 1357 222 14344 16761
= 16736 14348
= 16735 1351
spec 3 1441 2665
refl 16735
law 16766
subst 16764 16734 1441 16765 16767
refl 16736
law 16769
subst 16763 16735 1512 16768 16770
subst 16737 16758 16738 16762 16771
subst 16737 16738 1381 16757 16772
+ 1518 15274
+ 16735 295
= 16774 16775
+ 1512 8
+ 16777 15274
+ 16735 11
= 16778 16779
all 16780
+ 16777 1341
+ 1441 20
* 222 16783
+ 16784 11
= 16782 16785
all 16786
all 16787
spec 1349 1441 2665
spec 16788 1 16789
spec 16781 57 16790
spec 16776 57 16791
subst 16733 16736 1381 16773 16792
+ 1518 0
= 1522 16794
refl 1522
law 16796
subst 16795 57 15229 15313 16797
= 1522 1335
subst 16799 1518 1518 14399 16797
subst 16731 1522 16732 16798 16800
subst 16731 16732 1381 16793 16801
mp 1523 16730 16802
intro 16803
s 1513
= 16805 0
spec 1336 1513 2665
subst 16806 1517 1518 2665 16807
subst 7979 1515 1513 2665 8272
subst 7962 16805 1518 16808 16809
mp 1521 16804 16810
intro 16811
= 1517 0
+ 1513 15229
= 16814 0
+ 16735 4919
= 16816 0
= 16816 9195
refl 16816
law 16819
subst 16818 16735 1512 16768 16820
subst 16817 14401 1518 14405 16821
subst 16817 1518 1518 14400 16822
+ 1513 15274
+ 16735 5
= 16824 16825
spec 16781 1 16790
spec 16826 57 16827
subst 16815 16816 1518 16823 16828
= 1517 5268
refl 1517
law 16831
subst 16830 57 15229 15313 16832
= 1517 1335
subst 16834 1513 1513 5287 16832
subst 16813 1517 16814 16833 16835
subst 16813 16814 1518 16829 16836
mp 1519 16812 16837
intro 16838
s 1507
= 16840 0
spec 1336 1507 2665
subst 16841 1511 1513 2665 16842
subst 7997 1509 1507 2665 8267
subst 7980 16840 1513 16843 16844
mp 1516 16839 16845
intro 16846
= 1511 0
+ 1507 15229
= 16849 0
* 222 3903
+ 16851 1357
= 16852 0
+ 1501 222
= 16854 0
+ 14394 1
= 16856 0
= 1513 14288
subst 16858 1 1 2679 5287
= 16856 2
refl 16856
law 16861
subst 16860 14394 1512 14410 16862
subst 16857 1513 1513 16859 16863
subst 16857 1513 1513 14674 16864
spec 1355 1436 2665
subst 16855 16856 1513 16865 16866
+ 1501 1357
= 16868 9256
refl 16868
law 16870
subst 16869 1357 222 14344 16871
= 16852 14348
= 16851 1351
refl 16851
law 16875
subst 16874 3903 1436 3904 16876
refl 16852
law 16878
subst 16873 16851 1501 16877 16879
subst 16853 16868 16854 16872 16880
subst 16853 16854 1513 16867 16881
+ 1507 15274
+ 16851 295
= 16883 16884
+ 14419 15274
+ 16851 11
= 16886 16887
all 16888
spec 14430 1 14431
spec 16889 57 16890
spec 16885 57 16891
subst 16850 16852 1513 16882 16892
+ 1507 0
= 1511 16894
refl 1511
law 16896
subst 16895 57 15229 15313 16897
= 1511 1335
refl 1507
law 16900
subst 16899 1507 1507 16901 16897
subst 16848 1511 16849 16898 16902
subst 16848 16849 1513 16893 16903
mp 1514 16847 16904
intro 16905
s 1502
= 16907 0
spec 1336 1502 2665
subst 16908 1506 1507 2665 16909
subst 8015 1504 1502 2665 8262
subst 7998 16907 1507 16910 16911
mp 1510 16906 16912
intro 16913
= 1506 0
+ 1502 15229
= 16916 0
+ 16851 4919
= 16918 0
= 0 1507
subst 16920 1507 1507 16901 16901
+ 1501 4919
= 16922 9256
refl 16922
law 16924
subst 16923 4919 57 4920 16925
= 16918 9195
refl 16918
law 16928
subst 16927 16851 1501 16877 16929
subst 16919 16922 1507 16926 16930
subst 16919 1507 1507 16921 16931
+ 1502 15274
+ 16851 5
= 16933 16934
spec 16889 1 16890
spec 16935 57 16936
subst 16917 16918 1507 16932 16937
= 1506 9239
refl 1506
law 16940
subst 16939 57 15229 15313 16941
= 1506 1335
subst 16943 1502 1502 9248 16941
subst 16915 1506 16916 16942 16944
subst 16915 16916 1507 16938 16945
mp 1508 16914 16946
intro 16947
= 3044 0
spec 1336 1421 2665
subst 16949 1500 1502 2665 16950
subst 8033 1458 1421 2665 8257
subst 8016 3044 1502 16951 16952
mp 1505 16948 16953
intro 16954
= 1500 0
+ 1421 15229
= 16957 0
+ 1412 1
* 222 16959
+ 16960 1357
= 16961 0
+ 1415 222
= 16963 0
+ 15119 1
= 16965 0
= 1502 9256
subst 16967 1 1 2679 9248
= 16965 2
refl 16965
law 16970
subst 16969 15119 1501 15132 16971
subst 16966 1502 1502 16968 16972
subst 16966 1502 1502 15122 16973
spec 1355 1412 2665
subst 16964 16965 1502 16974 16975
+ 1415 1357
= 16977 9160
refl 16977
law 16979
subst 16978 1357 222 14344 16980
= 16961 14348
= 16960 1351
spec 3 1412 2665
refl 16960
law 16985
subst 16983 16959 1412 16984 16986
refl 16961
law 16988
subst 16982 16960 1415 16987 16989
subst 16962 16977 16963 16981 16990
subst 16962 16963 1502 16976 16991
+ 1421 15274
+ 16960 295
= 16993 16994
+ 15141 15274
+ 16960 11
= 16996 16997
all 16998
spec 15152 1 15153
spec 16999 57 17000
spec 16995 57 17001
subst 16958 16961 1502 16992 17002
+ 1421 0
= 1500 17004
refl 1500
law 17006
subst 17005 57 15229 15313 17007
= 1500 1335
subst 17009 1421 1421 3032 17007
subst 16956 1500 16957 17008 17010
subst 16956 16957 1502 17003 17011
mp 1503 16955 17012
intro 17013
mp 1493 2665 2665
intro 17015
intro 17016
mp 1495 2665 17017
intro 17018
dne 17019
intro 17020
gen 17021
gen 17022
mp 1499 17014 17023
intro 17024
* 57 57
* 222 17026
* 57 1
+ 17027 17028
= 17029 0
spec 3 1358 2665
subst 4760 1359 1358 17031 2811
subst 2794 1358 1359 17032 2811
subst 2786 2787 2787 2793 17033
subst 2786 2787 1359 2788 17034
+ 1358 17028
= 17036 9206
spec 52 57 2665
refl 17036
law 17039
subst 17037 17028 1 17038 17040
+ 0 17028
= 17029 17042
= 17027 1351
spec 59 57 2665
refl 17027
law 17046
subst 17044 17026 57 17045 17047
refl 17029
law 17049
subst 17043 17027 1358 17048 17050
subst 17030 17036 1359 17041 17051
subst 17030 1359 1359 17035 17052
* 57 9206
+ 17027 61
= 17054 17055
* 57 1363
* 222 224
+ 17058 61
= 17057 17059
all 17060
spec 1369 57 2665
spec 17061 57 17062
spec 17056 1 17063
subst 4927 17029 1359 17053 17064
subst 4928 1359 1359 2811 4930
subst 4927 1482 1359 17065 17066
mp 1483 17025 17067
intro 17068
* 1373 57
* 222 17070
* 1373 1
+ 17071 17072
= 17073 0
spec 3 1376 2665
subst 3691 1377 1376 17075 2841
subst 2772 1376 1377 17076 2841
subst 2764 2765 2765 2771 17077
subst 2764 2765 1377 2766 17078
+ 1376 17072
+ 1376 0
= 17080 17081
spec 52 1373 2665
refl 17080
law 17084
subst 17082 17072 1 17083 17085
+ 0 17072
= 17073 17087
= 17071 1351
spec 59 1373 2665
refl 17071
law 17091
subst 17089 17070 1373 17090 17092
refl 17073
law 17094
subst 17088 17071 1376 17093 17095
subst 17074 17080 1377 17086 17096
subst 17074 1377 1377 17079 17097
* 1373 9206
+ 17071 4639
= 17099 17100
* 1373 1363
* 1373 8
* 222 17103
+ 17104 4639
= 17102 17105
all 17106
spec 1369 1373 2665
spec 17107 57 17108
spec 17101 1 17109
subst 4638 17073 1377 17098 17110
subst 4640 1359 1359 2811 4642
subst 4638 1480 1377 17111 17112
mp 1481 17069 17113
intro 17114
* 1377 57
* 222 17116
* 1377 1
+ 17117 17118
= 17119 0
spec 3 1380 2665
subst 4469 1381 1380 17121 2856
subst 2761 1380 1381 17122 2856
subst 2753 2754 2754 2760 17123
subst 2753 2754 1381 2755 17124
+ 1380 17118
= 17126 16634
spec 52 1377 2665
refl 17126
law 17129
subst 17127 17118 1 17128 17130
+ 0 17118
= 17119 17132
= 17117 1351
spec 59 1377 2665
refl 17117
law 17136
subst 17134 17116 1377 17135 17137
refl 17119
law 17139
subst 17133 17117 1380 17138 17140
subst 17120 17126 1381 17131 17141
subst 17120 1381 1381 17125 17142
* 1377 9206
+ 17117 4471
= 17144 17145
* 1377 1363
* 1377 8
* 222 17148
+ 17149 4471
= 17147 17150
all 17151
spec 1369 1377 2665
spec 17152 57 17153
spec 17146 1 17154
subst 4468 17119 1381 17143 17155
subst 4472 1359 1359 2811 4474
subst 4468 1478 1381 17156 17157
mp 1479 17115 17158
intro 17159
* 1381 57
* 222 17161
* 1381 1
+ 17162 17163
= 17164 0
spec 3 1384 2665
subst 4298 1385 1384 17166 2871
subst 2750 1384 1385 17167 2871
subst 2742 2743 2743 2749 17168
subst 2742 2743 1385 2744 17169
+ 1384 17163
= 17171 9190
spec 52 1381 2665
refl 17171
law 17174
subst 17172 17163 1 17173 17175
+ 0 17163
= 17164 17177
= 17162 1351
spec 59 1381 2665
refl 17162
law 17181
subst 17179 17161 1381 17180 17182
refl 17164
law 17184
subst 17178 17162 1384 17183 17185
subst 17165 17171 1385 17176 17186
subst 17165 1385 1385 17170 17187
* 1381 9206
+ 17162 4300
= 17189 17190
* 1381 1363
* 1381 8
* 222 17193
+ 17194 4300
= 17192 17195
all 17196
spec 1369 1381 2665
spec 17197 57 17198
spec 17191 1 17199
subst 4297 17164 1385 17188 17200
subst 4301 1359 1359 2811 4303
subst 4297 1476 1385 17201 17202
mp 1477 17160 17203
intro 17204
* 1385 57
* 222 17206
* 1385 1
+ 17207 17208
= 17209 0
spec 3 1388 2665
subst 4127 1389 1388 17211 2886
subst 2739 1388 1389 17212 2886
subst 2731 2732 2732 2738 17213
subst 2731 2732 1389 2733 17214
+ 1388 17208
= 17216 14273
spec 52 1385 2665
refl 17216
law 17219
subst 17217 17208 1 17218 17220
+ 0 17208
= 17209 17222
= 17207 1351
spec 59 1385 2665
refl 17207
law 17226
subst 17224 17206 1385 17225 17227
refl 17209
law 17229
subst 17223 17207 1388 17228 17230
subst 17210 17216 1389 17221 17231
subst 17210 1389 1389 17215 17232
* 1385 9206
+ 17207 4129
= 17234 17235
* 1385 1363
* 1385 8
* 222 17238
+ 17239 4129
= 17237 17240
all 17241
spec 1369 1385 2665
spec 17242 57 17243
spec 17236 1 17244
subst 4126 17209 1389 17233 17245
subst 4130 1359 1359 2811 4132
subst 4126 1474 1389 17246 17247
mp 1475 17205 17248
intro 17249
* 1389 57
* 222 17251
* 1389 1
+ 17252 17253
= 17254 0
spec 3 1392 2665
subst 3956 1393 1392 17256 2901
subst 2728 1392 1393 17257 2901
subst 2720 2721 2721 2727 17258
subst 2720 2721 1393 2722 17259
+ 1392 17253
= 17261 14217
spec 52 1389 2665
refl 17261
law 17264
subst 17262 17253 1 17263 17265
+ 0 17253
= 17254 17267
= 17252 1351
spec 59 1389 2665
refl 17252
law 17271
subst 17269 17251 1389 17270 17272
refl 17254
law 17274
subst 17268 17252 1392 17273 17275
subst 17255 17261 1393 17266 17276
subst 17255 1393 1393 17260 17277
* 1389 9206
+ 17252 3958
= 17279 17280
* 1389 1363
* 1389 8
* 222 17283
+ 17284 3958
= 17282 17285
all 17286
spec 1369 1389 2665
spec 17287 57 17288
spec 17281 1 17289
subst 3955 17254 1393 17278 17290
subst 3959 1359 1359 2811 3961
subst 3955 1472 1393 17291 17292
mp 1473 17250 17293
intro 17294
* 1393 57
* 222 17296
* 1393 1
+ 17297 17298
= 17299 0
spec 3 1396 2665
subst 3772 1397 1396 17301 2916
subst 2717 1396 1397 17302 2916
subst 2709 2710 2710 2716 17303
subst 2709 2710 1397 2711 17304
+ 1396 17298
= 17306 14161
spec 52 1393 2665
refl 17306
law 17309
subst 17307 17298 1 17308 17310
+ 0 17298
= 17299 17312
= 17297 1351
spec 59 1393 2665
refl 17297
law 17316
subst 17314 17296 1393 17315 17317
refl 17299
law 17319
subst 17313 17297 1396 17318 17320
subst 17300 17306 1397 17311 17321
subst 17300 1397 1397 17305 17322
* 1393 9206
+ 17297 3774
= 17324 17325
* 1393 1363
* 1393 8
* 222 17328
+ 17329 3774
= 17327 17330
all 17331
spec 1369 1393 2665
spec 17332 57 17333
spec 17326 1 17334
subst 3771 17299 1397 17323 17335
subst 3775 1359 1359 2811 3777
subst 3771 1470 1397 17336 17337
mp 1471 17295 17338
intro 17339
= 1468 0
* 222 2796
+ 17342 2796
= 17343 0
+ 1372 1359
= 17345 0
= 1466 2778
refl 1466
law 17348
subst 17347 1359 1359 2811 17349
= 17345 14637
spec 3 1372 2665
subst 4423 1373 1372 17352 2826
refl 17345
law 17354
subst 17351 1372 1373 17353 17355
subst 17346 1466 1466 17350 17356
subst 17346 1466 1436 2665 17357
+ 1372 2796
= 17359 9271
refl 17359
law 17361
subst 17360 2796 1359 2797 17362
= 17343 14649
= 17342 1351
refl 17342
law 17366
subst 17365 2796 1359 2797 17367
refl 17343
law 17369
subst 17364 17342 1372 17368 17370
subst 17344 17359 17345 17363 17371
subst 17344 17345 1436 17358 17372
* 1359 9206
+ 17342 2685
= 17374 17375
spec 14478 57 14479
spec 17376 57 17377
subst 17341 17343 1436 17373 17378
subst 3704 1424 1424 3712 3717
subst 17341 1468 1436 17379 17380
mp 1469 17340 17381
intro 17382
= 1466 0
* 222 1423
+ 17385 13990
= 17386 0
subst 4081 1436 1436 3911 3911
+ 1435 13990
= 17389 9296
refl 17389
law 17391
subst 17390 13990 1 13998 17392
= 17386 14002
= 17385 1351
refl 17385
law 17396
subst 17395 1423 1424 2665 17397
refl 17386
law 17399
subst 17394 17385 1435 17398 17400
subst 17387 17389 1436 17393 17401
subst 17387 1436 1436 17388 17402
+ 1373 9206
+ 17385 5
= 17404 17405
+ 1372 8
+ 17407 9206
+ 17385 11
= 17408 17409
all 17410
+ 17407 1341
+ 1359 20
* 222 17413
+ 17414 11
= 17412 17415
all 17416
all 17417
spec 1349 1359 2665
spec 17418 57 17419
spec 17411 1 17420
spec 17406 1 17421
subst 17384 17386 1436 17403 17422
= 1466 14637
subst 17424 1373 1373 2826 17349
subst 17384 1466 1466 17350 17425
subst 17384 1466 1436 17423 17426
mp 1467 17383 17427
intro 17428
* 1397 57
* 222 17430
* 1397 1
+ 17431 17432
= 17433 0
spec 3 1400 2665
subst 3566 1401 1400 17435 2931
subst 2706 1400 1401 17436 2931
subst 2698 2699 2699 2705 17437
subst 2698 2699 1401 2700 17438
+ 1400 17432
= 17440 14105
spec 52 1397 2665
refl 17440
law 17443
subst 17441 17432 1 17442 17444
+ 0 17432
= 17433 17446
= 17431 1351
spec 59 1397 2665
refl 17431
law 17450
subst 17448 17430 1397 17449 17451
refl 17433
law 17453
subst 17447 17431 1400 17452 17454
subst 17434 17440 1401 17445 17455
subst 17434 1401 1401 17439 17456
* 1397 9206
+ 17431 3568
= 17458 17459
* 1397 1363
* 1397 8
* 222 17462
+ 17463 3568
= 17461 17464
all 17465
spec 1369 1397 2665
spec 17466 57 17467
spec 17460 1 17468
subst 3565 17433 1401 17457 17469
subst 3569 1359 1359 2811 3571
subst 3565 1464 1401 17470 17471
mp 1465 17429 17472
intro 17473
* 1401 57
* 222 17475
* 1401 1
+ 17476 17477
= 17478 0
spec 3 1404 2665
subst 3395 1405 1404 17480 2946
subst 2695 1404 1405 17481 2946
subst 2687 2688 2688 2694 17482
subst 2687 2688 1405 2689 17483
+ 1404 17477
= 17485 14049
spec 52 1401 2665
refl 17485
law 17488
subst 17486 17477 1 17487 17489
+ 0 17477
= 17478 17491
= 17476 1351
spec 59 1401 2665
refl 17476
law 17495
subst 17493 17475 1401 17494 17496
refl 17478
law 17498
subst 17492 17476 1404 17497 17499
subst 17479 17485 1405 17490 17500
subst 17479 1405 1405 17484 17501
* 1401 9206
+ 17476 3397
= 17503 17504
* 1401 1363
* 1401 8
* 222 17507
+ 17508 3397
= 17506 17509
all 17510
spec 1369 1401 2665
spec 17511 57 17512
spec 17505 1 17513
subst 3394 17478 1405 17502 17514
subst 3398 1359 1359 2811 3400
subst 3394 1462 1405 17515 17516
mp 1463 17474 17517
intro 17518
* 1405 57
* 222 17520
* 1405 1
+ 17521 17522
= 17523 0
spec 3 1408 2665
subst 2673 1409 1408 17525 2961
subst 2683 1408 1409 17526 2961
subst 2672 2674 2674 2682 17527
subst 2672 2674 1409 2675 17528
+ 1408 17522
= 17530 13995
spec 52 1405 2665
refl 17530
law 17533
subst 17531 17522 1 17532 17534
+ 0 17522
= 17523 17536
= 17521 1351
spec 59 1405 2665
refl 17521
law 17540
subst 17538 17520 1405 17539 17541
refl 17523
law 17543
subst 17537 17521 1408 17542 17544
subst 17524 17530 1409 17535 17545
subst 17524 1409 1409 17529 17546
* 1405 9206
+ 17521 3168
= 17548 17549
* 1405 1363
* 1405 8
* 222 17552
+ 17553 3168
= 17551 17554
all 17555
spec 1369 1405 2665
spec 17556 57 17557
spec 17550 1 17558
subst 3167 17523 1409 17547 17559
subst 3169 1359 1359 2811 3171
subst 3167 1460 1409 17560 17561
mp 1461 17519 17562
intro 17563
subst 8051 1456 1416 2665 3000
subst 8034 3107 1421 3112 17565
mp 1459 17564 17566
intro 17567
subst 8069 1452 1450 2665 8249
subst 8052 3336 1416 3341 17569
mp 1457 17568 17570
intro 17571
= 1454 0
+ 1450 15229
= 17574 0
* 222 2776
+ 17576 1357
= 17577 0
+ 1376 222
= 17579 0
* 222 1411
+ 17581 1
= 17582 0
subst 3338 1416 1416 3123 3123
= 1416 9160
subst 17585 1 1 2679 3123
= 17582 2
= 17581 1351
refl 17581
law 17589
subst 17588 1411 1412 2665 17590
refl 17582
law 17592
subst 17587 17581 1415 17591 17593
subst 17583 1416 1416 17586 17594
subst 17583 1416 1416 17584 17595
spec 1355 1373 2665
subst 17580 17582 1416 17596 17597
+ 1376 1357
= 17599 17081
refl 17599
law 17601
subst 17600 1357 222 14344 17602
= 17577 14348
= 17576 1351
refl 17576
law 17606
subst 17605 2776 1373 2777 17607
refl 17577
law 17609
subst 17604 17576 1376 17608 17610
subst 17578 17599 17579 17603 17611
subst 17578 17579 1416 17598 17612
+ 1450 15274
+ 17576 295
= 17614 17615
+ 1376 8
+ 17617 15274
+ 17576 11
= 17618 17619
all 17620
+ 17617 1341
+ 1373 20
* 222 17623
+ 17624 11
= 17622 17625
all 17626
all 17627
spec 1349 1373 2665
spec 17628 1 17629
spec 17621 57 17630
spec 17616 57 17631
subst 17575 17577 1416 17613 17632
+ 1450 0
= 1454 17634
refl 1454
law 17636
subst 17635 57 15229 15313 17637
= 1454 1335
subst 17639 1450 1450 3350 17637
subst 17573 1454 17574 17638 17640
subst 17573 17574 1416 17633 17641
mp 1455 17572 17642
intro 17643
subst 8087 1447 1377 2665 8244
subst 8070 3518 1450 3523 17645
mp 1453 17644 17646
intro 17647
= 1449 0
+ 1377 15229
= 17650 0
+ 17576 4919
= 17652 0
subst 3520 1450 1450 3350 3350
+ 1376 4919
= 17655 17081
refl 17655
law 17657
subst 17656 4919 57 4920 17658
= 17652 9195
refl 17652
law 17661
subst 17660 17576 1376 17608 17662
subst 17653 17655 1450 17659 17663
subst 17653 1450 1450 17654 17664
+ 1377 15274
+ 17576 5
= 17666 17667
spec 17621 1 17630
spec 17668 57 17669
subst 17651 17652 1450 17665 17670
subst 3344 57 15229 15313 3346
= 1449 1335
subst 17673 1377 1377 2841 3346
subst 17649 1449 17650 17672 17674
subst 17649 17650 1450 17671 17675
mp 1451 17648 17676
intro 17677
subst 8105 1443 1441 2665 8239
subst 8088 3689 1377 3694 17679
mp 1448 17678 17680
intro 17681
= 1445 0
+ 1441 15229
= 17684 0
+ 1424 1
* 222 17686
+ 17687 1357
= 17688 0
+ 1435 222
= 17690 0
* 222 1428
+ 17692 1
= 17693 0
subst 3691 1377 1377 2841 2841
= 1377 17081
subst 17696 1 1 2679 2841
= 17693 2
= 17692 1351
refl 17692
law 17700
subst 17699 1428 1373 2665 17701
refl 17693
law 17703
subst 17698 17692 1376 17702 17704
subst 17694 1377 1377 17697 17705
subst 17694 1377 1377 17695 17706
spec 1355 1424 2665
subst 17691 17693 1377 17707 17708
+ 1435 1357
= 17710 9296
refl 17710
law 17712
subst 17711 1357 222 14344 17713
= 17688 14348
= 17687 1351
spec 3 1424 2665
refl 17687
law 17718
subst 17716 17686 1424 17717 17719
refl 17688
law 17721
subst 17715 17687 1435 17720 17722
subst 17689 17710 17690 17714 17723
subst 17689 17690 1377 17709 17724
+ 1441 15274
+ 17687 295
= 17726 17727
+ 1435 8
+ 17729 15274
+ 17687 11
= 17730 17731
all 17732
+ 17729 1341
+ 1424 20
* 222 17735
+ 17736 11
= 17734 17737
all 17738
all 17739
spec 1349 1424 2665
spec 17740 1 17741
spec 17733 57 17742
spec 17728 57 17743
subst 17685 17688 1377 17725 17744
+ 1441 0
= 1445 17746
refl 1445
law 17748
subst 17747 57 15229 15313 17749
= 1445 1335
subst 17751 1441 1441 3727 17749
subst 17683 1445 17684 17750 17752
subst 17683 17684 1377 17745 17753
mp 1446 17682 17754
intro 17755
subst 8123 1438 1436 2665 8234
subst 8106 3895 1441 3900 17757
mp 1444 17756 17758
intro 17759
= 1440 0
+ 1436 15229
= 17762 0
+ 17687 4919
= 17764 0
subst 3897 1441 1441 3727 3727
+ 1435 4919
= 17767 9296
refl 17767
law 17769
subst 17768 4919 57 4920 17770
= 17764 9195
refl 17764
law 17773
subst 17772 17687 1435 17720 17774
subst 17765 17767 1441 17771 17775
subst 17765 1441 1441 17766 17776
+ 1436 15274
+ 17687 5
= 17778 17779
spec 17733 1 17742
spec 17780 57 17781
subst 17763 17764 1441 17777 17782
subst 3698 57 15229 15313 3700
= 1440 1335
subst 17785 1436 1436 3911 3700
subst 17761 1440 17762 17784 17786
subst 17761 17762 1441 17783 17787
mp 1442 17760 17788
intro 17789
subst 8141 1432 1412 2665 8229
subst 8124 4079 1436 4084 17791
mp 1439 17790 17792
intro 17793
= 1434 0
+ 1412 15229
= 17796 0
* 222 2787
+ 17798 1357
= 17799 0
+ 1372 222
= 17801 0
+ 17385 1
= 17803 0
= 1436 9296
subst 17805 1 1 2679 3911
= 17803 2
refl 17803
law 17808
subst 17807 17385 1435 17398 17809
subst 17804 1436 1436 17806 17810
subst 17804 1436 1436 17388 17811
spec 1355 1359 2665
subst 17802 17803 1436 17812 17813
+ 1372 1357
= 17815 9271
refl 17815
law 17817
subst 17816 1357 222 14344 17818
= 17799 14348
= 17798 1351
refl 17798
law 17822
subst 17821 2787 1359 2788 17823
refl 17799
law 17825
subst 17820 17798 1372 17824 17826
subst 17800 17815 17801 17819 17827
subst 17800 17801 1436 17814 17828
+ 1412 15274
+ 17798 295
= 17830 17831
+ 17407 15274
+ 17798 11
= 17833 17834
all 17835
spec 17418 1 17419
spec 17836 57 17837
spec 17832 57 17838
subst 17797 17799 1436 17829 17839
+ 1412 0
= 1434 17841
refl 1434
law 17843
subst 17842 57 15229 15313 17844
= 1434 1335
subst 17846 1412 1412 3017 17844
subst 17795 1434 17796 17845 17847
subst 17795 17796 1436 17840 17848
mp 1437 17794 17849
intro 17850
subst 8159 1430 1373 2665 8224
subst 8142 4250 1412 4255 17852
mp 1433 17851 17853
intro 17854
subst 8177 1426 1424 2665 8219
subst 8160 4421 1373 4426 17856
mp 1431 17855 17857
intro 17858
= 1428 0
+ 1424 15229
= 17861 0
* 222 8199
+ 17863 1357
= 17864 0
+ 1358 222
= 17866 0
* 222 1357
+ 17868 1
= 17869 0
subst 4423 1373 1373 2826 2826
= 1373 9271
subst 17872 1 1 2679 2826
= 17869 2
= 17868 1351
refl 17868
law 17876
subst 17875 1357 1359 2665 17877
refl 17869
law 17879
subst 17874 17868 1372 17878 17880
subst 17870 1373 1373 17873 17881
subst 17870 1373 1373 17871 17882
spec 1355 57 2665
subst 17867 17869 1373 17883 17884
+ 1358 1357
= 17886 9206
refl 17886
law 17888
subst 17887 1357 222 14344 17889
= 17864 14348
= 17863 1351
spec 3 57 2665
refl 17863
law 17894
subst 17892 8199 57 17893 17895
refl 17864
law 17897
subst 17891 17863 1358 17896 17898
subst 17865 17886 17866 17890 17899
subst 17865 17866 1373 17885 17900
+ 1424 15274
+ 17863 295
= 17902 17903
+ 1358 8
+ 17905 15274
+ 17863 11
= 17906 17907
all 17908
+ 17905 1341
+ 57 20
* 222 17911
+ 17912 11
= 17910 17913
all 17914
all 17915
spec 1349 57 2665
spec 17916 1 17917
spec 17909 57 17918
spec 17904 57 17919
subst 17862 17864 1373 17901 17920
+ 1424 0
= 1428 17922
refl 1428
law 17924
subst 17923 57 15229 15313 17925
= 1428 1335
subst 17927 1424 1424 3712 17925
subst 17860 1428 17861 17926 17928
subst 17860 17861 1373 17921 17929
mp 1429 17859 17930
intro 17931
subst 8196 222 1359 2665 8214
subst 8178 4591 1424 4596 17933
mp 1427 17932 17934
intro 17935
= 1423 0
+ 1359 15229
= 17938 0
+ 17863 4919
= 17940 0
subst 4593 1424 1424 3712 3712
+ 1358 4919
= 17943 9206
refl 17943
law 17945
subst 17944 4919 57 4920 17946
= 17940 9195
refl 17940
law 17949
subst 17948 17863 1358 17896 17950
subst 17941 17943 1424 17947 17951
subst 17941 1424 1424 17942 17952
+ 1359 15274
+ 17863 5
= 17954 17955
spec 17909 1 17918
spec 17956 57 17957
subst 17939 17940 1424 17953 17958
subst 3706 57 15229 15313 3708
= 1423 1335
subst 17961 1359 1359 2811 3708
subst 17937 1423 17938 17960 17962
subst 17937 17938 1424 17959 17963
mp 1425 17936 17964
intro 17965
= 1420 0
+ 1416 15229
= 17968 0
+ 16960 4919
= 17970 0
subst 3109 1421 1421 3032 3032
+ 1415 4919
= 17973 9160
refl 17973
law 17975
subst 17974 4919 57 4920 17976
= 17970 9195
refl 17970
law 17979
subst 17978 16960 1415 16987 17980
subst 17971 17973 1421 17977 17981
subst 17971 1421 1421 17972 17982
+ 1416 15274
+ 16960 5
= 17984 17985
spec 16999 1 17000
spec 17986 57 17987
subst 17969 17970 1421 17983 17988
subst 3003 57 15229 15313 3005
= 1420 1335
subst 17991 1416 1416 3123 3005
subst 17967 1420 17968 17990 17992
subst 17967 17968 1421 17989 17993
mp 1422 17966 17994
intro 17995
= 1418 0
* 222 1371
+ 17998 2796
= 17999 0
+ 1376 1359
= 18001 0
= 1414 2767
refl 1414
law 18004
subst 18003 1359 1359 2811 18005
= 18001 14637
refl 18001
law 18008
subst 18007 1376 1377 17076 18009
subst 18002 1414 1414 18006 18010
subst 18002 1414 1416 2665 18011
+ 1376 2796
= 18013 17081
refl 18013
law 18015
subst 18014 2796 1359 2797 18016
= 17999 14649
= 17998 1351
refl 17998
law 18020
subst 18019 1371 1373 2665 18021
refl 17999
law 18023
subst 18018 17998 1376 18022 18024
subst 18000 18013 18001 18017 18025
subst 18000 18001 1416 18012 18026
* 1359 9271
+ 17998 2685
= 18028 18029
spec 14478 1359 14479
spec 18030 57 18031
subst 17997 17999 1416 18027 18032
subst 3009 1412 1412 3017 3022
subst 17997 1418 1416 18033 18034
mp 1419 17996 18035
intro 18036
= 1414 0
+ 17581 13990
= 18039 0
+ 1415 13990
= 18041 9160
refl 18041
law 18043
subst 18042 13990 1 13998 18044
= 18039 14002
refl 18039
law 18047
subst 18046 17581 1415 17591 18048
subst 18040 18041 1416 18045 18049
subst 18040 1416 1416 17584 18050
+ 1377 9206
+ 17581 5
= 18052 18053
+ 17617 9206
+ 17581 11
= 18055 18056
all 18057
spec 17628 57 17629
spec 18058 1 18059
spec 18054 1 18060
subst 18038 18039 1416 18051 18061
= 1414 14637
subst 18063 1377 1377 2841 18005
subst 18038 1414 1414 18006 18064
subst 18038 1414 1416 18062 18065
mp 1417 18037 18066
intro 18067
= 1411 0
+ 1373 15229
= 18070 0
+ 17798 4919
= 18072 0
subst 4252 1412 1412 3017 3017
+ 1372 4919
= 18075 9271
refl 18075
law 18077
subst 18076 4919 57 4920 18078
= 18072 9195
refl 18072
law 18081
subst 18080 17798 1372 17824 18082
subst 18073 18075 1412 18079 18083
subst 18073 1412 1412 18074 18084
+ 1373 15274
+ 17798 5
= 18086 18087
spec 17836 1 17837
spec 18088 57 18089
subst 18071 18072 1412 18085 18090
subst 3011 57 15229 15313 3013
= 1411 1335
subst 18093 1373 1373 2826 3013
subst 18069 1411 18070 18092 18094
subst 18069 18070 1412 18091 18095
mp 1413 18068 18096
intro 18097
= 1407 0
* 222 1403
+ 18100 14444
= 18101 0
+ 1408 14444
= 18103 13995
refl 18103
law 18105
subst 18104 14444 1 14455 18106
= 18101 14459
= 18100 1351
refl 18100
law 18110
subst 18109 1403 1405 2665 18111
refl 18101
law 18113
subst 18108 18100 1408 18112 18114
subst 18102 18103 1409 18107 18115
subst 18102 1409 1409 17529 18116
* 1359 14049
+ 18100 2685
= 18118 18119
spec 14478 1401 14479
spec 18120 1 18121
subst 18099 18101 1409 18117 18122
subst 2686 1405 1405 2946 2951
subst 18099 1407 1409 18123 18124
mp 1410 18098 18125
intro 18126
= 1403 0
* 222 1399
+ 18129 14444
= 18130 0
+ 1404 14444
= 18132 14049
refl 18132
law 18134
subst 18133 14444 1 14455 18135
= 18130 14459
= 18129 1351
refl 18129
law 18139
subst 18138 1399 1401 2665 18140
refl 18130
law 18142
subst 18137 18129 1404 18141 18143
subst 18131 18132 1405 18136 18144
subst 18131 1405 1405 17484 18145
* 1359 14105
+ 18129 2685
= 18147 18148
spec 14478 1397 14479
spec 18149 1 18150
subst 18128 18130 1405 18146 18151
subst 2697 1401 1401 2931 2936
subst 18128 1403 1405 18152 18153
mp 1406 18127 18154
intro 18155
= 1399 0
* 222 1395
+ 18158 14444
= 18159 0
+ 1400 14444
= 18161 14105
refl 18161
law 18163
subst 18162 14444 1 14455 18164
= 18159 14459
= 18158 1351
refl 18158
law 18168
subst 18167 1395 1397 2665 18169
refl 18159
law 18171
subst 18166 18158 1400 18170 18172
subst 18160 18161 1401 18165 18173
subst 18160 1401 1401 17439 18174
* 1359 14161
+ 18158 2685
= 18176 18177
spec 14478 1393 14479
spec 18178 1 18179
subst 18157 18159 1401 18175 18180
subst 2708 1397 1397 2916 2921
subst 18157 1399 1401 18181 18182
mp 1402 18156 18183
intro 18184
= 1395 0
* 222 1391
+ 18187 14444
= 18188 0
+ 1396 14444
= 18190 14161
refl 18190
law 18192
subst 18191 14444 1 14455 18193
= 18188 14459
= 18187 1351
refl 18187
law 18197
subst 18196 1391 1393 2665 18198
refl 18188
law 18200
subst 18195 18187 1396 18199 18201
subst 18189 18190 1397 18194 18202
subst 18189 1397 1397 17305 18203
* 1359 14217
+ 18187 2685
= 18205 18206
spec 14478 1389 14479
spec 18207 1 18208
subst 18186 18188 1397 18204 18209
subst 2719 1393 1393 2901 2906
subst 18186 1395 1397 18210 18211
mp 1398 18185 18212
intro 18213
= 1391 0
* 222 1387
+ 18216 14444
= 18217 0
+ 1392 14444
= 18219 14217
refl 18219
law 18221
subst 18220 14444 1 14455 18222
= 18217 14459
= 18216 1351
refl 18216
law 18226
subst 18225 1387 1389 2665 18227
refl 18217
law 18229
subst 18224 18216 1392 18228 18230
subst 18218 18219 1393 18223 18231
subst 18218 1393 1393 17260 18232
* 1359 14273
+ 18216 2685
= 18234 18235
spec 14478 1385 14479
spec 18236 1 18237
subst 18215 18217 1393 18233 18238
subst 2730 1389 1389 2886 2891
subst 18215 1391 1393 18239 18240
mp 1394 18214 18241
intro 18242
= 1387 0
* 222 1383
+ 18245 14444
= 18246 0
+ 1388 14444
= 18248 14273
refl 18248
law 18250
subst 18249 14444 1 14455 18251
= 18246 14459
= 18245 1351
refl 18245
law 18255
subst 18254 1383 1385 2665 18256
refl 18246
law 18258
subst 18253 18245 1388 18257 18259
subst 18247 18248 1389 18252 18260
subst 18247 1389 1389 17215 18261
* 1359 9190
+ 18245 2685
= 18263 18264
spec 14478 1381 14479
spec 18265 1 18266
subst 18244 18246 1389 18262 18267
subst 2741 1385 1385 2871 2876
subst 18244 1387 1389 18268 18269
mp 1390 18243 18270
intro 18271
= 1383 0
* 222 1379
+ 18274 14444
= 18275 0
+ 1384 14444
= 18277 9190
refl 18277
law 18279
subst 18278 14444 1 14455 18280
= 18275 14459
= 18274 1351
refl 18274
law 18284
subst 18283 1379 1381 2665 18285
refl 18275
law 18287
subst 18282 18274 1384 18286 18288
subst 18276 18277 1385 18281 18289
subst 18276 1385 1385 17170 18290
* 1359 16634
+ 18274 2685
= 18292 18293
spec 14478 1377 14479
spec 18294 1 18295
subst 18273 18275 1385 18291 18296
subst 2752 1381 1381 2856 2861
subst 18273 1383 1385 18297 18298
mp 1386 18272 18299
intro 18300
= 1379 0
* 222 1375
+ 18303 14444
= 18304 0
+ 1380 14444
= 18306 16634
refl 18306
law 18308
subst 18307 14444 1 14455 18309
= 18304 14459
= 18303 1351
refl 18303
law 18313
subst 18312 1375 1377 2665 18314
refl 18304
law 18316
subst 18311 18303 1380 18315 18317
subst 18305 18306 1381 18310 18318
subst 18305 1381 1381 17125 18319
* 1359 17081
+ 18303 2685
= 18321 18322
spec 14478 1373 14479
spec 18323 1 18324
subst 18302 18304 1381 18320 18325
subst 2763 1377 1377 2841 2846
subst 18302 1379 1381 18326 18327
mp 1382 18301 18328
intro 18329
= 1375 0
+ 17998 14444
= 18332 0
+ 1376 14444
= 18334 17081
refl 18334
law 18336
subst 18335 14444 1 14455 18337
= 18332 14459
refl 18332
law 18340
subst 18339 17998 1376 18022 18341
subst 18333 18334 1377 18338 18342
subst 18333 1377 1377 17079 18343
spec 18030 1 18031
subst 18331 18332 1377 18344 18345
subst 2774 1373 1373 2826 2831
subst 18331 1375 1377 18346 18347
mp 1378 18330 18348
intro 18349
+ 17342 14444
= 18351 0
subst 2783 1372 1373 17353 2826
subst 2775 2776 2776 2782 18353
subst 2775 2776 1373 2777 18354
+ 1372 14444
= 18356 9271
refl 18356
law 18358
subst 18357 14444 1 14455 18359
= 18351 14459
refl 18351
law 18362
subst 18361 17342 1372 17368 18363
subst 18352 18356 1373 18360 18364
subst 18352 1373 1373 18355 18365
spec 17376 1 17377
subst 4802 18351 1373 18366 18367
subst 2785 1359 1359 2811 2816
subst 4802 1371 1373 18368 18369
mp 1374 18350 18370
intro 18371
+ 1340 8
* 118 18373
= 18374 0
+ 12078 12078
+ 9041 18376
* 222 412
+ 18378 154
= 0 18379
= 18379 0
+ 18376 9041
+ 12038 12038
+ 18383 12030
= 18384 0
+ 9041 12078
+ 12078 18386
+ 12030 0
+ 12038 18388
+ 12030 12039
= 18389 18390
+ 12051 11
+ 8 12056
= 18392 18393
all 18394
spec 37 12078 2665
spec 18395 9041 18396
spec 18391 12078 18397
+ 12078 9041
+ 12078 18399
+ 12038 12030
+ 12038 18401
= 18402 12039
+ 0 12038
= 12039 18404
spec 18 12078 2665
spec 18405 9041 18406
refl 18400
law 18408
subst 18403 18399 18386 18407 18409
+ 18383 0
+ 12038 12039
= 18411 18412
+ 12051 8
+ 18414 0
= 18415 18392
all 18416
spec 26 12078 2665
spec 18417 12078 18418
spec 18413 9041 18419
subst 18385 18400 18387 18410 18420
subst 18385 18387 18377 18398 18421
+ 18376 76
+ 18383 154
= 18424 18411
refl 18423
law 18426
subst 18425 76 9041 12196 18427
+ 0 154
= 18379 18429
= 18378 0
* 1357 12078
* 1357 12038
= 18433 0
* 57 12078
+ 18435 18435
* 57 12038
+ 18437 18437
= 18438 0
+ 12078 18435
+ 12038 18437
= 18441 12039
spec 62 12078 2665
refl 18440
law 18444
subst 18442 18435 12078 18443 18445
+ 0 18437
= 18438 18447
refl 18436
law 18449
subst 18448 18435 12078 18443 18450
subst 18439 18440 18376 18446 18451
spec 6714 12078 6721
subst 18434 18436 18376 18452 18453
* 1357 75
* 1357 412
= 18456 6712
refl 18455
law 18458
subst 18457 75 12078 12159 18459
* 0 412
= 18378 18461
refl 1365
law 18463
subst 18462 222 1357 8212 18464
subst 18431 18455 18432 18460 18465
subst 18431 18432 18376 18454 18466
refl 1366
law 18468
subst 18430 1365 18376 18467 18469
subst 18381 18423 18382 18428 18470
subst 18381 18382 18377 18422 18471
subst 18380 1366 18377 18472 18469
+ 0 9869
* 20 18474
+ 8 9872
* 118 18476
= 18477 0
* 20 9869
+ 76 18479
* 118 9872
+ 154 18481
= 18482 0
+ 9041 18479
+ 12030 18481
= 18485 18388
= 18481 0
+ 75 75
+ 412 412
= 18489 0
+ 12078 75
+ 12038 412
= 18492 12039
refl 18491
law 18494
subst 18493 75 12078 12159 18495
+ 0 412
= 18489 18497
refl 18488
law 18499
subst 18498 75 12078 12159 18500
subst 18490 18491 18376 18496 18501
* 118 28
+ 412 317
= 18503 18504
* 133 11
+ 1918 11050
= 18506 18507
all 18508
spec 80 20 2665
spec 18509 8 18510
spec 18505 8 18511
subst 18487 18488 18376 18502 18512
refl 18484
law 18514
subst 18486 18479 18376 18513 18515
+ 0 18481
= 18482 18517
refl 18480
law 18519
subst 18518 76 9041 12196 18520
subst 18483 18484 18377 18516 18521
spec 18509 0 18510
spec 9079 9869 18523
subst 18478 18480 18377 18522 18524
= 18374 317
= 18373 0
+ 9869 0
+ 9872 8
= 18529 0
+ 8 16
+ 8 119
= 9884 18532
all 18533
spec 37 8 2665
spec 18534 0 18535
spec 35 8 18536
+ 8 11
+ 20 21
= 18539 28
spec 9053 0 9054
refl 18538
law 18542
subst 18540 11 16 18541 18543
spec 9883 0 9888
subst 18530 18538 18531 18544 18545
subst 18530 18531 18474 18537 18546
= 18373 16
= 1340 0
= 1340 9041
refl 1362
law 18551
subst 18550 222 1357 8212 18552
subst 18549 10051 9869 10078 18553
refl 1363
law 18555
subst 18548 1362 9869 18554 18556
subst 18527 18528 18474 18547 18557
refl 1364
law 18559
subst 18526 1363 18474 18558 18560
subst 18375 18475 18377 18525 18561
subst 18375 18377 1366 18473 18562
gen 18563
gen 18564
gen 18565
mp 1370 18372 18566
intro 18567
mp 1361 18568 4766
intro 18569
+ 15229 15229
= 18571 0
* 222 13990
+ 18573 1357
= 18574 0
+ 15228 222
= 18576 0
* 222 4919
+ 18578 1
= 18579 0
subst 4760 1359 1359 2811 2811
= 1359 9206
subst 18582 1 1 2679 2811
= 18579 2
= 18578 1351
refl 18578
law 18586
subst 18585 4919 57 4920 18587
refl 18579
law 18589
subst 18584 18578 1358 18588 18590
subst 18580 1359 1359 18583 18591
subst 18580 1359 1359 18581 18592
spec 1355 1 2665
subst 18577 18579 1359 18593 18594
+ 15228 1357
= 18596 15274
refl 18596
law 18598
subst 18597 1357 222 14344 18599
= 18574 14348
= 18573 1351
spec 6 1 2665
refl 18573
law 18604
subst 18602 13990 1 18603 18605
refl 18574
law 18607
subst 18601 18573 15228 18606 18608
subst 18575 18596 18576 18600 18609
subst 18575 18576 1359 18595 18610
+ 15229 15274
+ 18573 295
= 18612 18613
+ 15228 8
+ 18615 15274
+ 18573 11
= 18616 18617
all 18618
+ 18615 1341
+ 1 20
* 222 18621
+ 18622 11
= 18620 18623
all 18624
all 18625
spec 1349 1 2665
spec 18626 1 18627
spec 18619 57 18628
spec 18614 57 18629
subst 18572 18574 1359 18611 18630
+ 15229 57
+ 15229 0
= 18632 18633
refl 18632
law 18635
subst 18634 57 15229 15313 18636
= 1357 1335
subst 18638 57 15229 15313 8211
subst 8198 18632 18571 18637 18639
subst 8198 18571 1359 18631 18640
mp 1360 18570 18641
intro 18642
+ 1362 222
= 18644 0
+ 0 0
+ 57 18646
+ 57 18647
* 222 9090
+ 18649 1
= 0 18650
= 18650 0
+ 18648 1
add0 18648
law 18654
= 18650 2
= 18649 0
* 1357 295
* 1357 6715
= 18659 0
+ 295 295
+ 6715 6715
= 18662 0
+ 0 295
+ 57 18664
+ 8 6715
+ 57 18666
= 18667 295
+ 8 295
= 18669 7336
spec 37 0 2665
spec 36 57 18671
spec 18670 0 18672
refl 18665
law 18674
subst 18668 18664 18647 18673 18675
spec 7338 0 7339
spec 7337 295 18677
subst 18663 18665 18648 18676 18678
* 57 295
+ 18680 18680
* 57 6715
+ 18682 18682
= 18683 0
+ 295 18680
+ 6715 18682
= 18686 7335
= 18682 0
+ 17026 61
+ 17026 224
= 18690 0
+ 57 61
+ 57 224
= 18693 295
spec 62 0 2665
refl 18692
law 18696
subst 18694 61 0 18695 18697
+ 0 224
= 18690 18699
spec 62 57 2665
refl 18689
law 18702
subst 18700 17026 57 18701 18703
subst 18691 18692 295 18698 18704
= 18680 18689
spec 9973 57 9974
spec 18706 0 18707
subst 18688 18689 295 18705 18708
refl 18685
law 18710
subst 18687 18680 295 18709 18711
+ 0 18682
= 18683 18713
refl 18681
law 18715
subst 18714 18680 295 18709 18716
subst 18684 18685 18661 18712 18717
spec 6714 295 6721
subst 18660 18681 18661 18718 18719
subst 18660 18661 18648 18679 18720
* 1357 1335
* 1357 9090
= 18723 6712
refl 18722
law 18725
subst 18724 1335 295 9089 18726
* 0 9090
= 18649 18728
refl 1353
law 18730
subst 18729 222 1357 8212 18731
subst 18657 18722 18658 18727 18732
subst 18657 18658 18648 18721 18733
refl 1354
law 18735
subst 18656 1353 18648 18734 18736
subst 18652 18653 18648 18655 18737
subst 18651 1354 18648 18738 18736
+ 18646 1357
+ 9869 1357
= 18741 0
+ 0 7333
+ 57 6715
+ 8 18744
= 18745 0
spec 18670 295 18672
subst 18746 18665 18648 18676 18747
+ 0 14348
+ 8 1357
+ 8 18750
= 18751 11
= 18750 0
+ 57 1335
+ 57 9090
= 18755 295
refl 18754
law 18757
subst 18756 1335 295 9089 18758
spec 18670 57 18672
subst 18753 18754 7333 18759 18760
refl 18749
law 18762
subst 18752 14348 7333 18761 18763
= 18528 18538
spec 26 0 2665
spec 25 0 18766
spec 18765 1357 18767
subst 18742 18749 18743 18764 18768
subst 18742 18743 18648 18748 18769
+ 18646 222
+ 9869 222
= 18772 18528
refl 18771
law 18774
subst 18773 222 1357 8212 18775
+ 0 222
= 18644 18777
= 1362 0
= 10051 0
= 10061 0
+ 0 61
= 10064 11
refl 18782
law 18784
subst 18783 61 0 18695 18785
= 10061 18699
refl 6713
law 18788
subst 18787 61 0 18695 18789
subst 18781 18782 18646 18786 18790
spec 6714 0 6721
subst 18780 6713 18646 18791 18792
= 1362 70
refl 1351
law 18795
subst 18794 222 1357 8212 18796
subst 18779 6712 18646 18793 18797
refl 1352
law 18799
subst 18778 1351 18646 18798 18800
subst 18645 18771 18740 18776 18801
subst 18645 18740 18648 18770 18802
subst 18645 18648 1354 18739 18803
gen 18804
mp 1356 18643 18805
intro 18806
+ 9764 20
+ 18808 1339
= 18809 0
+ 118 118
+ 20 18811
+ 20 18812
+ 8 18813
+ 0 18814
+ 133 118
* 222 18816
+ 18817 21
= 0 18818
= 18818 0
+ 18813 16
+ 118 9859
+ 118 18822
+ 8 20
+ 18823 18824
= 18825 0
+ 8 18812
+ 0 18827
+ 20 18828
+ 20 18822
+ 8 18830
+ 118 18831
= 18832 0
+ 20 18827
+ 0 18834
+ 118 18830
+ 8 18836
= 18837 11
+ 118 28
+ 20 119
= 18839 18840
+ 133 11
+ 8 134
= 18842 18843
all 18844
spec 37 20 2665
spec 18845 8 18846
spec 18841 18812 18847
refl 18835
law 18849
subst 18838 18834 18814 18848 18850
spec 18845 0 18846
spec 18533 18827 18852
subst 18833 18835 18815 18851 18853
+ 18812 16
+ 20 18855
+ 18822 18824
+ 118 18857
= 18858 119
= 18857 0
+ 8 18811
+ 0 18861
+ 20 18862
+ 20 9859
+ 8 18864
+ 118 18865
= 18866 0
+ 20 18861
+ 0 18868
+ 118 18864
+ 8 18870
= 18871 11
spec 18841 18811 18847
refl 18869
law 18874
subst 18872 18868 18827 18873 18875
spec 18533 18861 18852
subst 18867 18869 18828 18876 18877
+ 18811 16
+ 20 18879
+ 9859 18824
+ 118 18881
= 18882 119
= 18881 0
+ 8 118
+ 0 18885
+ 118 18886
+ 20 133
+ 8 18888
+ 133 18889
= 18890 0
+ 118 18885
+ 0 18892
+ 133 18888
+ 8 18894
= 18895 11
+ 133 28
+ 20 134
= 18897 18898
+ 258 11
+ 8 9383
= 18900 18901
all 18902
spec 37 118 2665
spec 18903 8 18904
spec 18899 118 18905
refl 18893
law 18907
subst 18896 18892 18861 18906 18908
spec 18903 0 18904
spec 18844 18885 18910
subst 18891 18893 18862 18909 18911
+ 118 16
+ 118 18913
+ 133 18824
+ 133 18915
= 18916 134
= 18915 0
+ 0 141
+ 8 139
= 18920 11
spec 12459 8 12460
refl 18919
law 18923
subst 18921 141 18885 18922 18924
spec 18844 8 18910
subst 18918 18919 18886 18925 18926
refl 18914
law 18928
subst 18917 18913 18886 18927 18929
+ 9859 0
+ 133 134
= 18931 18932
+ 538 0
= 18934 18900
all 18935
spec 26 118 2665
spec 18936 118 18937
spec 18933 16 18938
subst 18884 18914 18887 18930 18939
subst 18884 18887 18862 18912 18940
refl 18880
law 18942
subst 18883 18879 18862 18941 18943
+ 18822 0
+ 118 18931
= 18945 18946
+ 133 8
+ 18948 0
= 18949 18842
all 18950
spec 26 20 2665
spec 18951 18811 18952
spec 18947 16 18953
subst 18860 18880 18863 18944 18954
subst 18860 18863 18828 18878 18955
refl 18856
law 18957
subst 18859 18855 18828 18956 18958
+ 18823 0
+ 118 18945
= 18960 18961
spec 18951 18812 18952
spec 18962 16 18963
subst 18826 18856 18829 18959 18964
subst 18826 18829 18815 18854 18965
+ 18813 11
+ 18823 21
= 18968 18960
refl 18967
law 18970
subst 18969 11 16 18541 18971
+ 0 21
= 18818 18973
= 18817 0
+ 20 118
* 1357 18976
+ 118 133
* 1357 18978
= 18979 0
+ 18976 18976
+ 18978 18978
= 18982 0
+ 118 18976
+ 20 18984
+ 133 18978
+ 118 18986
= 18987 119
+ 133 119
+ 118 134
= 18989 18990
spec 18903 20 18904
spec 18991 118 18992
refl 18985
law 18994
subst 18988 18984 18812 18993 18995
+ 18978 0
= 18997 18990
spec 18951 118 18952
spec 18998 18976 18999
subst 18983 18985 18813 18996 19000
* 57 18976
+ 19002 19002
* 57 18978
+ 19004 19004
= 19005 0
+ 18976 19002
+ 18978 19004
= 19008 18997
= 19004 0
* 57 118
+ 10053 19011
+ 19011 9943
= 19013 0
+ 20 19011
+ 118 9943
= 19016 119
spec 62 118 2665
refl 19015
law 19019
subst 19017 19011 118 19018 19020
+ 0 9943
= 19013 19022
spec 62 20 2665
refl 19012
law 19025
subst 19023 10053 20 19024 19026
subst 19014 19015 18976 19021 19027
* 57 119
+ 19011 61
= 19029 19030
spec 9973 20 9974
spec 19031 118 19032
subst 19010 19012 18976 19028 19033
refl 19007
law 19035
subst 19009 19002 18976 19034 19036
+ 0 19004
= 19005 19038
refl 19003
law 19040
subst 19039 19002 18976 19034 19041
subst 19006 19007 18981 19037 19042
spec 6714 18976 6721
subst 18980 19003 18981 19043 19044
subst 18980 18981 18813 19001 19045
* 1357 1343
* 1357 18816
= 19048 6712
spec 12459 20 12460
refl 19047
law 19051
subst 19049 1343 18976 19050 19052
* 0 18816
= 18817 19054
refl 1344
law 19056
subst 19055 222 1357 8212 19057
subst 18975 19047 18977 19053 19058
subst 18975 18977 18813 19046 19059
refl 1345
law 19061
subst 18974 1344 18813 19060 19062
subst 18820 18967 18821 18972 19063
subst 18820 18821 18815 18966 19064
subst 18819 1345 18815 19065 19062
+ 0 9872
+ 18861 19067
+ 18864 18861
= 19069 0
+ 0 18813
+ 8 19071
spec 35 18813 18536
+ 18811 19067
+ 8 19074
+ 9859 18861
+ 20 19076
= 19077 28
= 19076 0
+ 20 18976
+ 0 19080
+ 118 19081
+ 118 18978
+ 8 19083
+ 133 19084
= 19085 0
+ 118 19080
+ 0 19087
+ 133 19083
+ 8 19089
= 19090 11
= 19089 0
spec 18991 18976 18992
subst 19092 18985 18813 18996 19093
refl 19088
law 19095
subst 19091 19087 18813 19094 19096
spec 18844 19080 18910
subst 19086 19088 19071 19097 19098
+ 118 19067
+ 118 19100
+ 133 18861
+ 133 19102
= 19103 134
= 19102 0
+ 118 9872
+ 0 19106
+ 133 18811
+ 8 19108
= 19109 11
= 19108 0
+ 20 1343
+ 118 18816
= 19113 119
refl 19112
law 19115
subst 19114 1343 18976 19050 19116
spec 18991 20 18992
subst 19111 19112 19080 19117 19118
refl 19107
law 19120
subst 19110 19106 19080 19119 19121
spec 18844 9872 18910
subst 19105 19107 19081 19122 19123
refl 19101
law 19125
subst 19104 19100 19081 19124 19126
spec 18933 19067 18938
subst 19079 19101 19082 19127 19128
subst 19079 19082 19071 19099 19129
refl 19075
law 19131
subst 19078 19074 19071 19130 19132
+ 18864 0
+ 20 18931
= 19134 19135
spec 9886 18811 9887
spec 19136 19067 19137
subst 19070 19075 19072 19133 19138
subst 19070 19072 18815 19073 19139
+ 18861 1341
+ 18864 1339
= 19142 19134
= 1339 0
+ 18811 8
= 19145 0
+ 20 45
spec 18533 20 18852
+ 118 141
= 19149 119
+ 0 118
= 119 19151
spec 18 20 2665
spec 19152 0 19153
refl 9882
law 19155
subst 19150 28 45 19154 19156
+ 18811 0
+ 118 119
= 19158 19159
spec 18951 20 18952
spec 19160 0 19161
subst 19146 9882 19147 19157 19162
subst 19146 19147 19067 19148 19163
= 1339 16
= 1338 0
* 1357 118
= 19167 0
+ 19011 19011
= 19169 0
+ 118 19011
= 19171 119
refl 10065
law 19173
subst 19172 10053 20 19024 19174
+ 0 19011
= 19169 19176
refl 10062
law 19178
subst 19177 10053 20 19024 19179
subst 19170 10065 9872 19175 19180
spec 6714 20 6721
subst 19168 10062 9872 19181 19182
= 1338 1021
refl 1340
law 19185
subst 19184 222 1357 8212 19186
subst 19166 10054 9872 19183 19187
refl 1341
law 19189
subst 19165 1340 9872 19188 19190
subst 19144 9881 19067 19164 19191
refl 19141
law 19193
subst 19143 1341 19067 19192 19194
+ 0 1339
= 18809 19196
= 18808 0
+ 9859 20
= 19199 0
+ 133 139
= 19201 134
refl 19149
law 19203
subst 19202 141 18885 18922 19204
spec 18933 8 18938
subst 19200 19149 18892 19205 19206
subst 19200 18892 18861 18906 19207
= 18808 45
= 9764 0
= 10007 0
= 9953 0
= 9955 134
refl 19171
law 19214
subst 19213 19011 118 19018 19215
= 9953 19022
refl 19169
law 19218
subst 19217 19011 118 19018 19219
subst 19212 19171 18811 19216 19220
spec 6714 118 6721
subst 19211 19169 18811 19221 19222
= 9764 12293
refl 1338
law 19225
subst 19224 222 1357 8212 19226
subst 19210 19167 18811 19223 19227
refl 1339
law 19229
subst 19209 1338 18811 19228 19230
subst 19198 19145 18861 19208 19231
refl 1342
law 19233
subst 19197 1339 18861 19232 19234
subst 18810 19141 19068 19195 19235
subst 18810 19068 18815 19140 19236
subst 18810 18815 1345 19066 19237
gen 19238
gen 19239
gen 19240
gen 19241
mp 1350 18807 19242
intro 19243
subst 9091 1335 295 9089 9106
subst 9087 295 1335 19245 9108
gen 19246
mp 1337 19244 19247
intro 19248
imp 2005 915
all 19250
all 19251
imp 19252 12696
imp 19253 95
imp 19254 95
imp 238 19255
imp 19256 95
imp 19257 95
all 19258
imp 19259 95
imp 19260 95
all 19261
imp 19262 95
imp 19263 95
all 19264
spec 898 0 2665
spec 897 118 19266
* 753 2062
= 175 19268
imp 19269 95
all 19270
imp 19271 95
imp 19272 1256
all 19273
all 19274
* 575 2145
s 19276
* 19277 8
s 19278
= 728 19279
imp 19280 95
all 19281
imp 19282 95
* 0 19279
+ 19284 118
= 20 19285
imp 19286 95
all 19287
imp 19288 95
imp 19289 95
imp 19283 19290
imp 19291 95
imp 19292 95
imp 19275 19293
imp 19294 95
imp 19295 95
imp 238 19296
imp 19297 95
imp 19298 95
all 19299
imp 19300 95
imp 19301 95
all 19302
imp 19303 95
= 12399 8
imp 19305 95
all 19306
imp 19307 95
imp 19308 95
imp 19304 19309
imp 19310 95
imp 19311 95
all 19312
imp 19313 95
= 10696 1290
imp 19315 95
all 19316
imp 19317 95
+ 1295 1908
= 20 19319
imp 19320 95
all 19321
imp 19322 95
imp 19323 95
imp 19318 19324
imp 19325 95
imp 19326 95
imp 1285 19327
imp 19328 95
imp 19329 95
imp 238 19330
imp 19331 95
imp 19332 95
all 19333
imp 19334 95
imp 19335 95
all 19336
imp 19337 95
= 1316 75
imp 19339 95
all 19340
imp 19341 95
imp 19342 95
imp 19338 19343
imp 19344 95
spec 19312 65 2665
s 11260
+ 19347 0
= 19348 2971
imp 19349 95
all 19350
imp 19351 95
+ 2976 11260
= 20 19353
imp 19354 95
all 19355
imp 19356 95
imp 19357 95
imp 19352 19358
imp 19359 95
imp 19360 95
imp 2969 19361
imp 19362 95
imp 19363 95
imp 238 19364
imp 19365 95
imp 19366 95
all 19367
imp 19368 95
imp 19369 95
all 19370
imp 19371 95
+ 20 12048
* 20 624
* 118 626
= 0 19375
= 19375 0
* 20 12432
+ 57 258
* 118 19379
= 19380 0
+ 9058 12048
* 118 57
+ 19383 860
+ 0 860
= 19384 19385
spec 59 20 2665
refl 19382
law 19388
subst 19386 9058 20 19387 19389
* 118 295
+ 19383 317
= 19391 19392
spec 18509 57 18510
spec 19393 133 19394
subst 19381 19382 19373 19390 19395
= 19375 317
= 626 0
= 9383 11665
spec 18 133 2665
spec 19399 57 19400
+ 258 57
= 0 19402
= 19402 0
+ 258 1
s 19405
= 19406 199
add0 133
law 19408
refl 12468
law 19410
subst 19407 12467 133 19409 19411
addS 133 1
law 19413
subst 19404 12468 624 19412 19414
refl 12462
law 19416
subst 19403 12462 624 19415 19417
subst 19398 12462 12432 19401 19418
refl 19374
law 19420
subst 19397 624 12432 19419 19421
subst 19377 19378 19373 19396 19422
subst 19376 19374 19373 19423 19421
* 582 786
= 175 19425
imp 19426 95
all 19427
imp 19428 95
imp 19429 1256
all 19430
all 19431
* 258 582
s 19433
* 19434 8
s 19435
= 728 19436
imp 19437 95
all 19438
imp 19439 95
* 0 19436
+ 19441 118
= 20 19442
imp 19443 95
all 19444
imp 19445 95
imp 19446 95
imp 19440 19447
imp 19448 95
imp 19449 95
imp 19432 19450
imp 19451 95
imp 19452 95
imp 238 19453
imp 19454 95
imp 19455 95
all 19456
imp 19457 95
imp 19458 95
all 19459
imp 19460 95
* 753 2061
= 175 19462
imp 19463 95
all 19464
imp 19465 95
imp 19466 1256
all 19467
all 19468
* 575 753
s 19470
* 19471 8
s 19472
= 728 19473
imp 19474 95
all 19475
imp 19476 95
* 0 19473
+ 19478 118
= 20 19479
imp 19480 95
all 19481
imp 19482 95
imp 19483 95
imp 19477 19484
imp 19485 95
imp 19486 95
imp 19469 19487
imp 19488 95
imp 19489 95
imp 238 19490
imp 19491 95
imp 19492 95
all 19493
imp 19494 95
imp 19495 95
all 19496
imp 19497 95
+ 753 19462
= 175 19499
imp 19500 95
all 19501
imp 19502 95
imp 19503 1256
all 19504
all 19505
+ 575 19470
s 19507
* 19508 8
s 19509
= 1073 19510
imp 19511 95
all 19512
imp 19513 95
* 0 19510
+ 19515 1071
= 20 19516
imp 19517 95
all 19518
imp 19519 95
imp 19520 95
imp 19514 19521
imp 19522 95
imp 19523 95
imp 19506 19524
imp 19525 95
imp 19526 95
imp 238 19527
imp 19528 95
imp 19529 95
all 19530
imp 19531 95
imp 19532 95
all 19533
imp 19534 95
imp 19498 19535
= 13065 10749
imp 19537 95
all 19538
imp 19539 95
+ 10754 13063
= 20 19541
imp 19542 95
all 19543
imp 19544 95
imp 19545 95
imp 19540 19546
imp 19547 95
imp 19548 95
imp 10745 19549
imp 19550 95
imp 19551 95
imp 238 19552
imp 19553 95
imp 19554 95
all 19555
imp 19556 95
imp 19557 95
all 19558
imp 19559 95
imp 1270 19560
all 19561
imp 9726 1169
imp 19563 95
imp 19564 95
imp 238 19565
imp 19566 95
imp 19567 95
all 19568
imp 19569 95
imp 19570 95
all 19571
imp 19572 95
imp 9746 12619
imp 19574 95
imp 19575 95
imp 238 19576
imp 19577 95
imp 19578 95
all 19579
imp 19580 95
imp 19581 95
all 19582
imp 19583 95
+ 2061 575
= 175 19585
imp 19586 95
all 19587
imp 19588 95
imp 19589 1256
all 19590
all 19591
+ 753 133
s 19593
* 19594 8
s 19595
= 1073 19596
imp 19597 95
all 19598
imp 19599 95
* 0 19596
+ 19601 1071
= 20 19602
imp 19603 95
all 19604
imp 19605 95
imp 19606 95
imp 19600 19607
imp 19608 95
imp 19609 95
imp 19592 19610
imp 19611 95
imp 19612 95
imp 238 19613
imp 19614 95
imp 19615 95
all 19616
imp 19617 95
imp 19618 95
all 19619
imp 19620 95
imp 1270 19621
all 19622
all 19623
imp 19584 19624
spec 10781 20 10782
spec 19625 8 19626
mp 19573 19627 2665
spec 19562 12048 19628
spec 19536 0 19629
imp 2275 836
all 19631
all 19632
imp 19633 10800
imp 19634 95
imp 19635 95
imp 238 19636
imp 19637 95
imp 19638 95
all 19639
imp 19640 95
imp 19641 95
all 19642
imp 19643 95
imp 19644 19498
imp 746 990
all 19646
all 19647
imp 19648 840
imp 19649 95
imp 19650 95
imp 238 19651
imp 19652 95
imp 19653 95
all 19654
imp 19655 95
imp 19656 95
all 19657
imp 19658 95
= 175 2502
imp 19660 95
all 19661
imp 19662 95
imp 19663 1256
all 19664
all 19665
* 13093 8
s 19667
= 728 19668
imp 19669 95
all 19670
imp 19671 95
* 0 19668
+ 19673 118
= 20 19674
imp 19675 95
all 19676
imp 19677 95
imp 19678 95
imp 19672 19679
imp 19680 95
imp 19681 95
imp 19666 19682
imp 19683 95
imp 19684 95
imp 238 19685
imp 19686 95
imp 19687 95
all 19688
imp 19689 95
imp 19690 95
all 19691
imp 19692 95
imp 19659 19693
all 19694
* 2061 575
= 175 19696
imp 19697 95
all 19698
imp 19699 95
imp 19700 1256
all 19701
all 19702
* 753 133
s 19704
* 19705 8
s 19706
= 728 19707
imp 19708 95
all 19709
imp 19710 95
* 0 19707
+ 19712 118
= 20 19713
imp 19714 95
all 19715
imp 19716 95
imp 19717 95
imp 19711 19718
imp 19719 95
imp 19720 95
imp 19703 19721
imp 19722 95
imp 19723 95
imp 238 19724
imp 19725 95
imp 19726 95
all 19727
imp 19728 95
imp 19729 95
all 19730
imp 19731 95
imp 851 19732
all 19733
all 19734
imp 19584 19735
spec 10925 20 10926
spec 19736 8 19737
mp 19573 19738 2665
spec 19695 133 19739
spec 19645 0 19740
mp 19263 19741 2665
mp 19461 19630 19742
subst 19372 19373 19374 19424 19743
mp 19338 2665 19744
= 6414 20
imp 19746 95
all 19747
imp 19748 95
= 12399 154
imp 19750 95
all 19751
imp 19752 95
imp 9387 19753
imp 12715 19754
= 10490 133
imp 19756 95
all 19757
imp 19758 95
* 753 20
+ 19760 0
= 19761 1918
imp 19762 95
all 19763
imp 19764 95
imp 114 19765
imp 19759 19766
all 19767
+ 786 0
= 19769 118
imp 19770 95
all 19771
imp 19772 95
* 786 20
+ 19774 0
= 19775 154
imp 19776 95
all 19777
imp 19778 95
imp 114 19779
imp 19773 19780
all 19781
all 19782
spec 163 258 2665
spec 19783 8 19784
spec 19768 118 19785
spec 19755 0 19786
= 2187 20
imp 19788 95
all 19789
imp 19790 95
= 6414 2186
imp 19792 95
all 19793
imp 19794 95
= 8907 2348
imp 19796 95
all 19797
imp 19798 95
imp 2353 8911
imp 19799 19800
= 10490 20
imp 19802 95
all 19803
imp 19804 95
= 10490 8
imp 19806 95
all 19807
imp 19808 95
imp 114 19809
imp 19805 19810
all 19811
spec 131 258 2665
spec 19812 1271 19813
spec 19801 8 19814
= 6335 1271
spec 19793 258 2665
= 0 2186
= 2186 0
= 2186 7204
refl 1271
law 19821
subst 19820 222 1357 8212 19822
subst 19819 6687 6335 6723 19823
subst 19818 1271 6335 19824 19822
mp 19816 19817 19825
intro 19826
mp 19795 19815 19827
mp 19791 19828 2665
mp 19749 19787 19829
imp 2247 2041
imp 19831 95
imp 19832 95
imp 238 19833
imp 19834 95
imp 19835 95
all 19836
imp 19837 95
imp 19838 95
all 19839
imp 19840 95
= 2431 2298
imp 19842 95
all 19843
imp 19844 95
+ 2303 582
= 20 19846
imp 19847 95
all 19848
imp 19849 95
imp 19850 95
imp 19845 19851
imp 19852 95
imp 19853 95
imp 2296 19854
imp 19855 95
imp 19856 95
imp 238 19857
imp 19858 95
imp 19859 95
all 19860
imp 19861 95
imp 19862 95
all 19863
imp 19864 95
imp 19644 9387
imp 19865 19866
imp 2430 5423
imp 19868 95
imp 19869 95
imp 238 19870
imp 19871 95
imp 19872 95
all 19873
imp 19874 95
imp 19875 95
all 19876
imp 19877 95
imp 2410 990
all 19879
all 19880
imp 19881 13159
imp 19882 95
imp 19883 95
imp 238 19884
imp 19885 95
imp 19886 95
all 19887
imp 19888 95
imp 19889 95
all 19890
imp 19891 95
imp 19892 114
imp 19878 19893
all 19894
imp 974 2535
all 19896
all 19897
imp 19898 1169
imp 19899 95
imp 19900 95
imp 238 19901
imp 19902 95
imp 19903 95
all 19904
imp 19905 95
imp 19906 95
all 19907
imp 19908 95
imp 19909 1810
all 19910
all 19911
imp 974 2627
all 19913
all 19914
imp 19915 1169
imp 19916 95
imp 19917 95
imp 238 19918
imp 19919 95
imp 19920 95
all 19921
imp 19922 95
imp 19923 95
all 19924
imp 19925 95
imp 19926 1181
all 19927
all 19928
all 19929
imp 2353 19930
spec 1187 1271 2665
spec 19931 8 19932
mp 19791 19933 2665
spec 19912 133 19934
spec 19895 118 19935
spec 19867 0 19936
mp 19841 19937 2665
mp 19263 19938 2665
mp 698 19830 19939
mp 19342 19745 19940
intro 19941
mp 19345 19346 19942
intro 19943
mp 19314 2665 19944
intro 19945
gen 19946
mp 19265 19267 19947
intro 19948
dne 19949
intro 19950
intro 19951
intro 19952
gen 19953
gen 19954
gen 19955
gen 19956
gen 19957
mp 1334 19249 19958
intro 19959
imp 12895 1048
all 19961
all 19962
imp 19963 13525
imp 19964 95
imp 19965 95
imp 238 19966
imp 19967 95
imp 19968 95
all 19969
imp 19970 95
imp 19971 95
all 19972
imp 19973 95
imp 12926 114
imp 19974 19975
all 19976
all 19977
imp 1184 19978
all 19979
imp 13574 13555
imp 19981 95
imp 19982 95
imp 238 19983
imp 19984 95
imp 19985 95
all 19986
imp 19987 95
imp 19988 95
all 19989
imp 19990 95
imp 12881 114
imp 19991 19992
all 19993
all 19994
ind 1184
imp 1925 127
spec 116 8 2665
spec 19997 0 19998
imp 242 1048
all 20000
all 20001
imp 20002 931
imp 20003 95
imp 20004 95
imp 238 20005
imp 20006 95
imp 20007 95
all 20008
imp 20009 95
imp 20010 95
all 20011
imp 20012 95
imp 20013 943
spec 945 118 2665
spec 20014 8 20015
mp 19991 20016 2665
subst 1885 8 57 20017 11829
subst 4917 57 0 13590 2800
subst 11836 57 8 20018 20019
mp 110 19999 20020
intro 20021
intro 20022
gen 20023
gen 20024
mp 19995 19996 20025
imp 12630 13699
imp 20027 95
imp 20028 95
all 20029
imp 13608 12589
all 20031
all 20032
imp 20033 13628
imp 20034 95
imp 20035 95
imp 238 20036
imp 20037 95
imp 20038 95
all 20039
imp 20040 95
imp 20041 95
all 20042
imp 20043 95
imp 12707 13686
imp 20045 95
imp 20046 95
all 20047
imp 20048 95
imp 20044 20049
spec 13803 20 13804
spec 20050 8 20051
mp 19974 20052 2665
* 20 582
+ 20054 0
= 20055 118
imp 20056 95
all 20057
imp 20058 95
= 134 20054
imp 20060 95
all 20061
imp 20062 95
* 118 753
= 9383 20064
imp 20065 95
all 20066
imp 20067 95
+ 20064 0
= 20069 8
imp 20070 95
all 20071
imp 20072 95
imp 20073 9387
imp 20068 20074
imp 114 11542
imp 19749 20076
all 20077
spec 131 118 2665
spec 20078 900 20079
spec 20075 20 20080
= 118 900
imp 13809 9387
spec 116 118 2665
spec 20083 900 20084
mp 20082 20085 2665
mp 20063 20081 20086
+ 900 0
= 20088 118
imp 20089 95
all 20090
imp 20091 95
= 20055 900
imp 20093 95
all 20094
imp 20095 95
= 20069 20054
imp 20097 95
all 20098
imp 20099 95
= 20055 8
imp 20101 95
all 20102
imp 20103 95
imp 20104 20073
imp 20100 20105
* 133 786
+ 20107 0
= 20108 20
imp 20109 95
all 20110
imp 20111 95
= 20108 8
imp 20113 95
all 20114
imp 20115 95
imp 114 20116
imp 20112 20117
all 20118
spec 131 900 2665
spec 20119 10026 20120
spec 20106 20 20121
= 8907 575
imp 20123 95
all 20124
imp 20125 95
= 20069 75
imp 20127 95
all 20128
imp 20129 95
imp 19809 20130
imp 123 20131
= 11071 154
imp 20133 95
all 20134
imp 20135 95
imp 114 20136
imp 11538 20137
all 20138
all 20139
spec 163 8 2665
spec 20140 0 20141
spec 161 575 20142
spec 20132 258 20143
imp 12683 13832
imp 20145 95
imp 20146 95
imp 238 20147
imp 20148 95
imp 20149 95
all 20150
imp 20151 95
imp 20152 95
all 20153
imp 20154 95
imp 13092 13856
imp 20156 95
imp 20157 95
imp 238 20158
imp 20159 95
imp 20160 95
all 20161
imp 20162 95
imp 20163 95
all 20164
imp 20165 95
imp 13773 127
imp 20166 20167
imp 13367 114
imp 13146 20169
all 20170
spec 20171 8 2665
spec 20168 0 20172
mp 20155 20173 2665
mp 13650 20174 2665
mp 114 20144 20175
mp 20126 20176 2665
mp 20096 20122 20177
= 10026 20
= 900 0
imp 20180 20104
spec 116 10026 2665
spec 20181 20 20182
subst 1865 20 10026 2665 11878
mp 20179 20183 20184
mp 20092 20178 20185
mp 20059 20087 20186
intro 20187
mp 13698 20188 13817
intro 20189
mp 13650 20190 13890
intro 20191
mp 13701 20192 2665
mp 138 2665 20193
intro 20194
gen 20195
mp 13703 13807 20196
intro 20197
dne 20198
intro 20199
mp 20027 2665 13814
intro 20201
dne 20202
mp 13698 20200 20203
intro 20204
mp 12630 2665 2665
intro 20206
intro 20207
mp 20027 2665 20208
intro 20209
dne 20210
mp 12630 20205 20211
intro 20212
mp 20028 20213 2665
mp 123 2665 20214
intro 20215
gen 20216
mp 20030 20053 20217
intro 20218
dne 20219
intro 20220
intro 20221
gen 20222
gen 20223
intro 20224
gen 20225
mp 19980 20026 20226
intro 20227
gen 20228
gen 20229
mp 1188 19960 20230
intro 20231
* 753 852
= 175 20233
imp 20234 95
all 20235
imp 20236 95
imp 20237 1048
all 20238
all 20239
* 575 624
s 20241
* 20242 8
s 20243
= 728 20244
imp 20245 95
all 20246
imp 20247 95
* 0 20244
+ 20249 118
= 20 20250
imp 20251 95
all 20252
imp 20253 95
imp 20254 95
imp 20248 20255
imp 20256 95
imp 20257 95
imp 20240 20258
imp 20259 95
imp 20260 95
imp 238 20261
imp 20262 95
imp 20263 95
all 20264
imp 20265 95
imp 20266 95
all 20267
imp 20268 95
imp 970 20269
all 20270
imp 1148 20271
all 20272
* 582 1
= 175 20274
imp 20275 95
all 20276
imp 20277 95
imp 20278 990
all 20279
all 20280
* 258 1
s 20282
* 20283 8
s 20284
= 728 20285
imp 20286 95
all 20287
imp 20288 95
* 0 20285
+ 20290 118
= 20 20291
imp 20292 95
all 20293
imp 20294 95
imp 20295 95
imp 20289 20296
imp 20297 95
imp 20298 95
imp 20281 20299
imp 20300 95
imp 20301 95
imp 238 20302
imp 20303 95
imp 20304 95
all 20305
imp 20306 95
imp 20307 95
all 20308
imp 20309 95
imp 942 20310
all 20311
ind 1148
* 753 1
= 175 20314
imp 20315 95
all 20316
imp 20317 95
imp 20318 1048
all 20319
all 20320
* 575 1
s 20322
* 20323 8
s 20324
= 728 20325
imp 20326 95
all 20327
imp 20328 95
* 0 20325
+ 20330 118
= 20 20331
imp 20332 95
all 20333
imp 20334 95
imp 20335 95
imp 20329 20336
imp 20337 95
imp 20338 95
imp 20321 20339
imp 20340 95
imp 20341 95
imp 238 20342
imp 20343 95
imp 20344 95
all 20345
imp 20346 95
imp 20347 95
all 20348
imp 20349 95
imp 574 1048
all 20351
all 20352
= 223 2971
imp 20354 95
all 20355
imp 20356 95
+ 2976 57
= 20 20358
imp 20359 95
all 20360
imp 20361 95
imp 20362 95
imp 20357 20363
imp 20364 95
imp 20365 95
imp 20353 20366
imp 20367 95
imp 20368 95
imp 238 20369
imp 20370 95
imp 20371 95
all 20372
imp 20373 95
imp 20374 95
all 20375
imp 20376 95
* 118 1
= 0 20378
refl 13962
law 20380
subst 20379 13962 1 13964 20381
spec 293 118 2665
subst 20377 1 13962 20382 20383
subst 20350 57 0 12886 20384
intro 20385
gen 20386
mp 20312 20313 20387
* 786 1286
= 175 20389
imp 20390 95
all 20391
imp 20392 95
imp 20393 12589
all 20394
all 20395
* 582 626
s 20397
* 20398 8
s 20399
= 625 20400
imp 20401 95
all 20402
imp 20403 95
* 0 20400
+ 20405 133
= 20 20406
imp 20407 95
all 20408
imp 20409 95
imp 20410 95
imp 20404 20411
imp 20412 95
imp 20413 95
imp 20396 20414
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
* 2061 2145
= 175 20426
imp 20427 95
all 20428
imp 20429 95
imp 20430 12653
all 20431
all 20432
s 20233
* 20434 8
s 20435
= 728 20436
imp 20437 95
all 20438
imp 20439 95
* 0 20436
+ 20441 118
= 20 20442
imp 20443 95
all 20444
imp 20445 95
imp 20446 95
imp 20440 20447
imp 20448 95
imp 20449 95
imp 20433 20450
imp 20451 95
imp 20452 95
imp 238 20453
imp 20454 95
imp 20455 95
all 20456
imp 20457 95
imp 20458 95
all 20459
imp 20460 95
subst 1885 8 1021 2665 11829
imp 574 12653
all 20463
all 20464
= 9533 2971
imp 20466 95
all 20467
imp 20468 95
+ 2976 9531
= 20 20470
imp 20471 95
all 20472
imp 20473 95
imp 20474 95
imp 20469 20475
imp 20476 95
imp 20477 95
imp 20465 20478
imp 20479 95
imp 20480 95
imp 238 20481
imp 20482 95
imp 20483 95
all 20484
imp 20485 95
imp 20486 95
all 20487
imp 20488 95
+ 152 133
* 133 174
+ 1071 258
= 20492 0
+ 12048 133
* 258 362
= 0 20495
= 20495 0
* 133 17911
* 258 12430
= 20499 0
+ 133 12048
spec 19399 12048 19400
* 133 57
+ 20503 152
* 258 57
+ 20505 1071
= 20506 0
+ 133 152
+ 258 1071
= 20509 9383
= 11085 10026
spec 72 133 2665
spec 20511 20 20512
refl 20508
law 20514
subst 20510 152 12048 20513 20515
+ 0 1071
= 20506 20517
spec 59 133 2665
refl 20504
law 20520
subst 20518 20503 133 20519 20521
subst 20507 20508 20501 20516 20522
* 258 295
+ 20505 11085
= 20524 20525
* 575 11
* 575 0
+ 11309 20528
= 20527 20529
all 20530
spec 80 133 2665
spec 20531 57 20532
spec 20526 20 20533
subst 20500 20504 20501 20523 20534
subst 20500 20501 20494 20502 20535
= 20495 11085
= 362 0
+ 20 57
spec 19152 57 19153
= 0 12458
= 12458 0
+ 20 1
s 20543
= 12466 199
add0 20
law 20546
refl 20544
law 20548
subst 20545 20543 20 20547 20549
addS 20 1
law 20551
subst 20542 20544 174 20550 20552
refl 20539
law 20554
subst 20541 20539 174 20553 20555
subst 20538 20539 17911 20540 20556
refl 20491
law 20558
subst 20537 174 17911 20557 20559
subst 20497 20498 20494 20536 20560
subst 20496 20491 20494 20561 20559
= 20492 11665
refl 20490
law 20564
subst 20563 152 12048 20513 20565
subst 20493 20494 20491 20562 20566
imp 12592 2041
imp 20568 95
imp 20569 95
imp 238 20570
imp 20571 95
imp 20572 95
all 20573
imp 20574 95
imp 20575 95
all 20576
imp 20577 95
+ 9355 2061
= 175 20579
imp 20580 95
all 20581
imp 20582 95
imp 20583 12653
all 20584
all 20585
+ 1110 753
s 20587
* 20588 8
s 20589
= 10696 20590
imp 20591 95
all 20592
imp 20593 95
* 0 20590
+ 20595 1908
= 20 20596
imp 20597 95
all 20598
imp 20599 95
imp 20600 95
imp 20594 20601
imp 20602 95
imp 20603 95
imp 20586 20604
imp 20605 95
imp 20606 95
imp 238 20607
imp 20608 95
imp 20609 95
all 20610
imp 20611 95
imp 20612 95
all 20613
imp 20614 95
imp 13773 20615
+ 9408 575
= 175 20617
imp 20618 95
all 20619
imp 20620 95
imp 20621 12731
all 20622
all 20623
+ 9336 133
s 20625
* 20626 8
s 20627
= 1073 20628
imp 20629 95
all 20630
imp 20631 95
* 0 20628
+ 20633 1071
= 20 20634
imp 20635 95
all 20636
imp 20637 95
imp 20638 95
imp 20632 20639
imp 20640 95
imp 20641 95
imp 20624 20642
imp 20643 95
imp 20644 95
imp 238 20645
imp 20646 95
imp 20647 95
all 20648
imp 20649 95
imp 20650 95
all 20651
imp 20652 95
imp 13038 20653
all 20654
= 175 9336
imp 20656 95
all 20657
imp 20658 95
imp 20659 12589
all 20660
all 20661
s 9369
* 20663 8
s 20664
= 728 20665
imp 20666 95
all 20667
imp 20668 95
* 0 20665
+ 20670 118
= 20 20671
imp 20672 95
all 20673
imp 20674 95
imp 20675 95
imp 20669 20676
imp 20677 95
imp 20678 95
imp 20662 20679
imp 20680 95
imp 20681 95
imp 238 20682
imp 20683 95
imp 20684 95
all 20685
imp 20686 95
imp 20687 95
all 20688
imp 20689 95
= 175 9355
imp 20691 95
all 20692
imp 20693 95
imp 20694 12653
all 20695
all 20696
s 1110
* 20698 8
s 20699
= 728 20700
imp 20701 95
all 20702
imp 20703 95
* 0 20700
+ 20705 118
= 20 20706
imp 20707 95
all 20708
imp 20709 95
imp 20710 95
imp 20704 20711
imp 20712 95
imp 20713 95
imp 20697 20714
imp 20715 95
imp 20716 95
imp 238 20717
imp 20718 95
imp 20719 95
all 20720
imp 20721 95
imp 20722 95
all 20723
imp 20724 95
* 2053 2061
+ 20726 575
= 175 20727
imp 20728 95
all 20729
imp 20730 95
imp 20731 12780
all 20732
all 20733
+ 9355 133
s 20735
* 20736 8
s 20737
= 1073 20738
imp 20739 95
all 20740
imp 20741 95
* 0 20738
+ 20743 1071
= 20 20744
imp 20745 95
all 20746
imp 20747 95
imp 20748 95
imp 20742 20749
imp 20750 95
imp 20751 95
imp 20734 20752
imp 20753 95
imp 20754 95
imp 238 20755
imp 20756 95
imp 20757 95
all 20758
imp 20759 95
imp 20760 95
all 20761
imp 20762 95
imp 13304 20763
all 20764
all 20765
imp 20725 20766
imp 1067 13189
all 20768
all 20769
imp 20770 1091
imp 20771 95
imp 20772 95
imp 238 20773
imp 20774 95
imp 20775 95
all 20776
imp 20777 95
imp 20778 95
all 20779
imp 20780 95
imp 13381 20781
all 20782
all 20783
imp 13038 20784
all 20785
spec 1108 258 2665
spec 20786 152 20787
spec 20767 0 20788
imp 12937 20725
spec 20790 0 2665
mp 1020 20791 2665
mp 20690 20789 20792
spec 20655 133 20793
spec 20616 118 20794
mp 20578 20795 2665
subst 20489 20490 20491 20567 20796
subst 20461 1021 8 20462 20797
intro 20798
mp 1022 20799 12992
intro 20800
mp 1020 20801 13003
intro 20802
mp 1025 20803 2665
mp 20425 2665 20804
intro 20805
gen 20806
mp 1027 12986 20807
intro 20808
dne 20809
intro 20810
gen 20811
intro 20812
gen 20813
mp 20273 20388 20814
intro 20815
gen 20816
gen 20817
gen 20818
mp 1153 20232 20819
intro 20820
+ 753 852
= 175 20822
imp 20823 95
all 20824
imp 20825 95
imp 20826 1048
all 20827
all 20828
+ 575 624
s 20830
* 20831 8
s 20832
= 1073 20833
imp 20834 95
all 20835
imp 20836 95
* 0 20833
+ 20838 1071
= 20 20839
imp 20840 95
all 20841
imp 20842 95
imp 20843 95
imp 20837 20844
imp 20845 95
imp 20846 95
imp 20829 20847
imp 20848 95
imp 20849 95
imp 238 20850
imp 20851 95
imp 20852 95
all 20853
imp 20854 95
imp 20855 95
all 20856
imp 20857 95
imp 12959 20858
all 20859
imp 1104 20860
all 20861
+ 582 1
= 175 20863
imp 20864 95
all 20865
imp 20866 95
imp 20867 990
all 20868
all 20869
* 19406 8
s 20871
= 10696 20872
imp 20873 95
all 20874
imp 20875 95
* 0 20872
+ 20877 1908
= 20 20878
imp 20879 95
all 20880
imp 20881 95
imp 20882 95
imp 20876 20883
imp 20884 95
imp 20885 95
imp 20870 20886
imp 20887 95
imp 20888 95
imp 238 20889
imp 20890 95
imp 20891 95
all 20892
imp 20893 95
imp 20894 95
all 20895
imp 20896 95
imp 13585 20897
all 20898
ind 1104
+ 753 1
= 175 20901
imp 20902 95
all 20903
imp 20904 95
imp 20905 1048
all 20906
all 20907
+ 575 1
s 20909
* 20910 8
s 20911
= 728 20912
imp 20913 95
all 20914
imp 20915 95
* 0 20912
+ 20917 118
= 20 20918
imp 20919 95
all 20920
imp 20921 95
imp 20922 95
imp 20916 20923
imp 20924 95
imp 20925 95
imp 20908 20926
imp 20927 95
imp 20928 95
imp 238 20929
imp 20930 95
imp 20931 95
all 20932
imp 20933 95
imp 20934 95
all 20935
imp 20936 95
= 0 75
= 76 20
spec 20014 0 20015
mp 13585 20940 2665
subst 11836 0 57 20941 11838
subst 20939 57 0 20942 9069
refl 65
law 20944
subst 20938 65 8 20943 20945
= 1213 2971
imp 20947 95
all 20948
imp 20949 95
+ 2976 258
= 20 20951
imp 20952 95
all 20953
imp 20954 95
imp 20955 95
imp 20950 20956
imp 20957 95
imp 20958 95
imp 20353 20959
imp 20960 95
imp 20961 95
imp 238 20962
imp 20963 95
imp 20964 95
all 20965
imp 20966 95
imp 20967 95
all 20968
imp 20969 95
= 0 12465
refl 20543
law 20972
subst 20971 20543 20 20547 20973
subst 20970 20 20543 20974 2665
subst 20937 8 65 20946 20975
intro 20976
gen 20977
mp 20899 20900 20978
imp 12895 12589
all 20980
all 20981
imp 20982 12915
imp 20983 95
imp 20984 95
imp 238 20985
imp 20986 95
imp 20987 95
all 20988
imp 20989 95
imp 20990 95
all 20991
imp 20992 95
imp 1192 12653
all 20994
all 20995
imp 20996 12619
imp 20997 95
imp 20998 95
imp 238 20999
imp 21000 95
imp 21001 95
all 21002
imp 21003 95
imp 21004 95
all 21005
imp 21006 95
imp 21007 13686
imp 21008 95
imp 21009 95
all 21010
imp 21011 95
imp 20993 21012
spec 13803 8 13804
spec 21013 0 21014
mp 12959 21015 2665
+ 786 1286
= 175 21017
imp 21018 95
all 21019
imp 21020 95
imp 21021 12589
all 21022
all 21023
+ 582 626
s 21025
* 21026 8
s 21027
= 12237 21028
imp 21029 95
all 21030
imp 21031 95
* 0 21028
+ 21033 1118
= 20 21034
imp 21035 95
all 21036
imp 21037 95
imp 21038 95
imp 21032 21039
imp 21040 95
imp 21041 95
imp 21024 21042
imp 21043 95
imp 21044 95
imp 238 21045
imp 21046 95
imp 21047 95
all 21048
imp 21049 95
imp 21050 95
all 21051
imp 21052 95
+ 2061 2145
= 175 21054
imp 21055 95
all 21056
imp 21057 95
imp 21058 12653
all 21059
all 21060
s 20822
* 21062 8
s 21063
= 728 21064
imp 21065 95
all 21066
imp 21067 95
* 0 21064
+ 21069 118
= 20 21070
imp 21071 95
all 21072
imp 21073 95
imp 21074 95
imp 21068 21075
imp 21076 95
imp 21077 95
imp 21061 21078
imp 21079 95
imp 21080 95
imp 238 21081
imp 21082 95
imp 21083 95
all 21084
imp 21085 95
imp 21086 95
all 21087
imp 21088 95
* 317 258
* 1918 575
= 21091 0
* 118 10026
* 133 900
= 21094 11050
subst 1885 8 10026 2665 11829
refl 21093
law 21097
subst 21095 10026 8 21096 21098
* 0 860
= 0 21094
= 21094 0
* 1021 258
* 9326 0
* 8 11050
= 21104 21105
spec 92 0 2665
spec 91 118 21107
spec 21106 258 21108
= 21091 7204
spec 12294 0 12295
refl 21090
law 21112
subst 21110 317 1021 21111 21113
= 0 21091
* 1918 0
* 133 65
= 21116 21117
* 11284 0
* 258 65
= 21119 21120
all 21121
spec 92 118 2665
spec 21122 0 21123
spec 21118 258 21124
subst 21115 21090 21093 21125 21113
subst 21102 21090 21103 21114 21126
subst 21102 21103 21100 21109 21127
subst 21101 21093 21100 21128 21098
subst 21092 21103 21100 21109 21114
subst 21092 21100 21093 21129 21130
subst 21092 21093 154 21099 21131
* 2175 786
s 21133
+ 21134 0
= 21135 2971
imp 21136 95
all 21137
imp 21138 95
+ 2976 21133
= 20 21140
imp 21141 95
all 21142
imp 21143 95
imp 21144 95
imp 21139 21145
imp 21146 95
imp 21147 95
imp 20465 21148
imp 21149 95
imp 21150 95
imp 238 21151
imp 21152 95
imp 21153 95
all 21154
imp 21155 95
imp 21156 95
all 21157
imp 21158 95
s 139
+ 133 174
+ 258 118
s 21162
= 21163 0
+ 57 18888
+ 258 362
= 0 21166
= 21166 0
+ 133 17911
+ 258 12430
= 21170 0
+ 57 139
+ 57 21162
= 21173 295
spec 19399 20 19400
refl 21172
law 21176
subst 21174 139 18888 21175 21177
+ 258 295
+ 57 9383
= 21179 21180
spec 10136 57 10137
spec 21181 20 21182
subst 21171 21172 21165 21178 21183
= 21166 9383
refl 21161
law 21186
subst 21185 174 17911 20557 21187
subst 21168 21169 21165 21184 21188
subst 21167 21161 21165 21189 21187
+ 18888 57
+ 118 258
+ 21192 57
= 21193 0
+ 20 12432
+ 118 295
+ 57 119
= 21196 21197
spec 18845 57 18846
spec 21198 133 21199
+ 20 12462
+ 118 19402
= 21202 119
refl 21201
law 21204
subst 21203 12462 12432 19401 21205
+ 21192 0
+ 118 9383
= 21207 21208
spec 18951 133 18952
spec 21209 57 21210
subst 21194 21201 21195 21206 21211
subst 21194 21195 21165 21200 21212
s 18888
= 0 21193
+ 18888 1
s 21216
+ 21192 1
s 21218
= 21219 199
add0 18888
law 21221
refl 21217
law 21223
subst 21220 21216 18888 21222 21224
addS 18888 1
law 21226
subst 21194 21217 21214 21225 21227
refl 21191
law 21229
subst 21215 21191 21214 21228 21230
= 21163 199
refl 21160
law 21233
subst 21232 139 18888 21175 21234
subst 21164 21214 21191 21231 21235
subst 21164 21191 21165 21213 21236
subst 21164 21165 21161 21190 21237
+ 786 582
= 175 21239
imp 21240 95
all 21241
imp 21242 95
imp 21243 12589
all 21244
all 21245
+ 582 258
s 21247
* 21248 8
s 21249
= 13065 21250
imp 21251 95
all 21252
imp 21253 95
* 0 21250
+ 21255 13063
= 20 21256
imp 21257 95
all 21258
imp 21259 95
imp 21260 95
imp 21254 21261
imp 21262 95
imp 21263 95
imp 21246 21264
imp 21265 95
imp 21266 95
imp 238 21267
imp 21268 95
imp 21269 95
all 21270
imp 21271 95
imp 21272 95
all 21273
imp 21274 95
+ 2061 753
= 175 21276
imp 21277 95
all 21278
imp 21279 95
imp 21280 12653
all 21281
all 21282
s 1063
* 21284 8
s 21285
= 728 21286
imp 21287 95
all 21288
imp 21289 95
* 0 21286
+ 21291 118
= 20 21292
imp 21293 95
all 21294
imp 21295 95
imp 21296 95
imp 21290 21297
imp 21298 95
imp 21299 95
imp 21283 21300
imp 21301 95
imp 21302 95
imp 238 21303
imp 21304 95
imp 21305 95
all 21306
imp 21307 95
imp 21308 95
all 21309
imp 21310 95
s 21276
= 175 21312
imp 21313 95
all 21314
imp 21315 95
imp 21316 12653
all 21317
all 21318
* 118 786
s 21320
+ 21321 0
s 21284
* 21323 8
s 21324
= 21322 21325
imp 21326 95
all 21327
imp 21328 95
* 0 21325
+ 21330 21320
= 20 21331
imp 21332 95
all 21333
imp 21334 95
imp 21335 95
imp 21329 21336
imp 21337 95
imp 21338 95
imp 21319 21339
imp 21340 95
imp 21341 95
imp 238 21342
imp 21343 95
imp 21344 95
all 21345
imp 21346 95
imp 21347 95
all 21348
imp 21349 95
imp 21311 21350
imp 856 12731
all 21352
all 21353
* 118 2061
s 21355
+ 21356 0
= 21357 865
imp 21358 95
all 21359
imp 21360 95
+ 870 21355
= 20 21362
imp 21363 95
all 21364
imp 21365 95
imp 21366 95
imp 21361 21367
imp 21368 95
imp 21369 95
imp 21354 21370
imp 21371 95
imp 21372 95
imp 238 21373
imp 21374 95
imp 21375 95
all 21376
imp 21377 95
imp 21378 95
all 21379
imp 21380 95
imp 13038 21381
all 21382
spec 893 258 2665
spec 21383 139 21384
spec 21351 317 21385
= 13260 21286
imp 21387 95
all 21388
imp 21389 95
+ 21291 13258
= 20 21391
imp 21392 95
all 21393
imp 21394 95
imp 21395 95
imp 21390 21396
imp 21397 95
imp 21398 95
imp 21283 21399
imp 21400 95
imp 21401 95
imp 238 21402
imp 21403 95
imp 21404 95
all 21405
imp 21406 95
imp 21407 95
all 21408
imp 21409 95
imp 21007 21410
spec 21411 0 2665
mp 12973 21412 2665
mp 21275 21386 21413
subst 21159 21160 21161 21238 21414
subst 21089 21090 154 21132 21415
intro 21416
mp 12974 2665 2665
intro 21418
intro 21419
mp 12976 2665 21420
intro 21421
dne 21422
mp 12974 21417 21423
intro 21424
mp 12973 2665 2665
intro 21426
intro 21427
mp 12976 2665 21428
intro 21429
dne 21430
mp 12973 21425 21431
intro 21432
mp 12977 21433 2665
mp 21053 2665 21434
intro 21435
gen 21436
mp 12979 21016 21437
intro 21438
dne 21439
intro 21440
gen 21441
intro 21442
gen 21443
mp 20862 20979 21444
intro 21445
gen 21446
gen 21447
gen 21448
mp 1109 20821 21449
intro 21450
imp 13604 95
= 118 10026
imp 21453 95
imp 13650 21454
imp 21455 95
imp 21456 95
all 21457
imp 21458 95
* 626 20
s 21460
= 10 21461
imp 21462 95
all 21463
imp 21464 95
* 0 21461
+ 21466 8
= 118 21467
imp 21468 95
all 21469
imp 21470 95
imp 21471 95
imp 21465 21472
imp 21473 95
imp 21474 95
all 21475
= 258 250
imp 21477 95
all 21478
imp 21479 95
imp 21480 95
imp 248 21481
imp 21482 95
imp 21483 95
all 21484
imp 21485 95
all 21486
spec 399 8 2665
spec 21487 0 21488
spec 397 118 21489
= 133 7204
imp 21491 95
imp 13773 21492
imp 21493 95
imp 21494 95
all 21495
imp 21496 95
spec 21495 0 2665
= 133 231
imp 21499 95
all 21500
imp 21501 95
imp 21502 95
imp 229 21503
imp 21504 95
= 575 250
imp 21506 95
all 21507
imp 21508 95
imp 21509 95
imp 248 21510
imp 21511 95
= 575 1040
imp 21513 95
all 21514
imp 21515 95
imp 21516 95
imp 1039 21517
imp 21518 95
imp 21512 21519
imp 1192 21520
all 21521
all 21522
= 175 1215
imp 21524 95
all 21525
imp 21526 95
+ 1220 20
= 133 21528
imp 21529 95
all 21530
imp 21531 95
imp 21532 95
imp 21527 21533
imp 21534 95
imp 21535 95
imp 21523 21536
imp 21537 95
imp 21538 95
imp 21505 21539
imp 21540 95
imp 21541 95
all 21542
imp 21543 95
spec 13648 20 2665
s 10053
= 223 21546
imp 21547 95
all 21548
imp 21549 95
* 0 21546
+ 21551 57
= 118 21552
imp 21553 95
all 21554
imp 21555 95
imp 21556 95
imp 21550 21557
imp 21558 95
* 262 133
s 21560
= 977 21561
imp 21562 95
all 21563
imp 21564 95
* 0 21561
+ 21566 975
= 258 21567
imp 21568 95
all 21569
imp 21570 95
imp 21571 95
imp 21565 21572
imp 21573 95
imp 810 21574
imp 974 21575
all 21576
all 21577
imp 21578 21475
imp 21579 95
imp 21580 95
imp 21559 21581
imp 21582 95
spec 21542 8 2665
mp 21559 2665 2665
= 728 2145
imp 21586 95
all 21587
imp 21588 95
= 10 447
imp 21590 95
all 21591
imp 21592 95
* 0 447
+ 21594 8
= 575 21595
imp 21596 95
all 21597
imp 21598 95
imp 21599 95
imp 21593 21600
imp 21601 95
s 362
* 21603 258
s 21604
= 1035 21605
imp 21606 95
all 21607
imp 21608 95
* 0 21605
+ 21610 1033
= 575 21611
imp 21612 95
all 21613
imp 21614 95
imp 21615 95
imp 21609 21616
imp 21617 95
imp 21602 21618
imp 21589 21619
* 262 575
s 21621
= 12576 21622
imp 21623 95
all 21624
imp 21625 95
* 0 21622
+ 21627 12574
= 582 21628
imp 21629 95
all 21630
imp 21631 95
imp 21632 95
imp 21626 21633
imp 21634 95
imp 591 21635
imp 13731 21636
all 21637
spec 21638 8 2665
spec 21620 0 21639
= 8907 1286
imp 21641 95
all 21642
imp 21643 95
imp 19809 11708
imp 11325 21645
= 625 20
imp 21647 95
all 21648
imp 21649 95
imp 114 11490
imp 21650 21651
all 21652
spec 131 9 2665
spec 21653 575 21654
spec 21646 852 21655
mp 974 21656 2665
spec 108 575 2665
mp 21644 21657 21658
mp 12895 21640 21659
mp 810 21660 2665
intro 21661
intro 21662
gen 21663
gen 21664
mp 21578 2665 21665
mp 21474 21666 2665
intro 21667
mp 21580 21585 21668
intro 21669
mp 21583 21584 21670
intro 21671
mp 21544 21545 21672
intro 21673
mp 13650 2665 21674
* 12899 20
s 21676
= 902 21677
imp 21678 95
all 21679
imp 21680 95
* 0 21677
+ 21682 900
= 118 21683
imp 21684 95
all 21685
imp 21686 95
imp 21687 95
imp 21681 21688
imp 21689 95
= 625 21677
imp 21691 95
all 21692
imp 21693 95
+ 21682 133
= 118 21695
imp 21696 95
all 21697
imp 21698 95
imp 21699 95
imp 21694 21700
imp 21701 95
* 13612 118
s 21703
= 1213 21704
imp 21705 95
all 21706
imp 21707 95
* 0 21704
+ 21709 258
= 133 21710
imp 21711 95
all 21712
imp 21713 95
imp 21714 95
imp 21708 21715
imp 21716 95
= 10 21704
imp 21718 95
all 21719
imp 21720 95
+ 21709 8
= 133 21722
imp 21723 95
all 21724
imp 21725 95
imp 21726 95
imp 21721 21727
imp 21728 95
imp 21729 13809
imp 21717 21730
* 13735 133
s 21732
= 175 21733
imp 21734 95
all 21735
imp 21736 95
* 0 21733
+ 21738 20
= 258 21739
imp 21740 95
all 21741
imp 21742 95
imp 21743 95
imp 21737 21744
imp 21745 95
= 10 21733
imp 21747 95
all 21748
imp 21749 95
+ 21738 8
= 258 21751
imp 21752 95
all 21753
imp 21754 95
imp 21755 95
imp 21750 21756
imp 21757 95
imp 21758 110
imp 21746 21759
all 21760
= 175 447
imp 21762 95
all 21763
imp 21764 95
+ 21594 20
= 575 21766
imp 21767 95
all 21768
imp 21769 95
imp 21770 95
imp 21765 21771
imp 21772 95
imp 21602 110
imp 21773 21774
all 21775
all 21776
= 582 525
imp 21778 95
all 21779
imp 21780 95
imp 21781 95
imp 523 21782
imp 21783 95
= 582 680
imp 21785 95
all 21786
imp 21787 95
imp 21788 95
imp 679 21789
imp 21790 95
imp 21791 110
imp 21784 21792
all 21793
all 21794
all 21795
spec 693 20 2665
spec 21796 8 21797
spec 21777 624 21798
spec 21761 118 21799
spec 21731 10026 21800
mp 21702 21801 2665
= 1213 626
imp 21803 95
all 21804
imp 21805 95
= 2025 852
imp 21807 95
all 21808
imp 21809 95
* 852 118
s 21811
= 10 21812
imp 21813 95
all 21814
imp 21815 95
* 0 21812
+ 21817 8
= 133 21818
imp 21819 95
all 21820
imp 21821 95
imp 21822 95
imp 21816 21823
imp 21824 95
= 823 21704
imp 21826 95
all 21827
imp 21828 95
+ 21709 821
= 133 21830
imp 21831 95
all 21832
imp 21833 95
imp 21834 95
imp 21829 21835
imp 21836 95
imp 21825 21837
imp 21810 21838
imp 12895 21575
all 21840
spec 21841 133 2665
spec 21839 0 21842
spec 98 624 2665
mp 21806 21843 21844
mp 21474 21845 2665
mp 21690 21802 21846
mp 21453 21675 21847
intro 21848
mp 21456 21498 21849
intro 21850
mp 21497 2665 21851
intro 21852
gen 21853
mp 21476 21490 21854
intro 21855
dne 21856
intro 21857
mp 958 2665 2665
intro 21859
intro 21860
mp 960 2665 21861
intro 21862
dne 21863
mp 958 21858 21864
intro 21865
mp 859 2665 2665
intro 21867
intro 21868
mp 960 2665 21869
intro 21870
dne 21871
mp 859 21866 21872
intro 21873
mp 961 2665 2665
intro 21875
intro 21876
mp 963 2665 21877
intro 21878
dne 21879
mp 961 21874 21880
intro 21881
mp 238 2665 2665
intro 21883
intro 21884
mp 963 2665 21885
intro 21886
dne 21887
mp 238 21882 21888
intro 21889
mp 964 21890 2665
mp 21459 2665 21891
intro 21892
gen 21893
mp 966 2665 21894
intro 21895
dne 21896
mp 21452 2665 21897
intro 21898
gen 21899
mp 969 2665 21900
intro 21901
dne 21902
intro 21903
gen 21904
gen 21905
gen 21906
mp 1032 21451 21907
intro 21908
= 8 57
= 20 57
= 625 21546
imp 21912 95
all 21913
imp 21914 95
+ 21551 133
= 118 21916
imp 21917 95
all 21918
imp 21919 95
imp 21920 95
imp 21915 21921
imp 21922 95
= 10 21546
imp 21924 95
all 21925
imp 21926 95
+ 21551 8
= 118 21928
imp 21929 95
all 21930
imp 21931 95
imp 21932 95
imp 21927 21933
imp 21934 95
imp 21935 11266
imp 21923 21936
s 19011
= 175 21938
imp 21939 95
all 21940
imp 21941 95
* 0 21938
+ 21943 20
= 133 21944
imp 21945 95
all 21946
imp 21947 95
imp 21948 95
imp 21942 21949
imp 21950 95
= 10 21938
imp 21952 95
all 21953
imp 21954 95
+ 21943 8
= 133 21956
imp 21957 95
all 21958
imp 21959 95
imp 21960 95
imp 21955 21961
imp 21962 95
imp 21963 110
imp 21951 21964
all 21965
= 575 525
imp 21967 95
all 21968
imp 21969 95
imp 21970 95
imp 523 21971
imp 21972 95
= 575 680
imp 21974 95
all 21975
imp 21976 95
imp 21977 95
imp 679 21978
imp 21979 95
imp 21980 110
imp 21973 21981
all 21982
all 21983
all 21984
spec 693 8 2665
spec 21985 0 21986
spec 691 1 21987
spec 21966 20 21988
spec 21937 57 21989
mp 930 21990 2665
mp 238 21991 2665
intro 21992
mp 930 2665 2665
intro 21994
intro 21995
mp 932 2665 21996
intro 21997
dne 21998
mp 930 21993 21999
intro 22000
mp 918 2665 2665
intro 22002
intro 22003
mp 932 2665 22004
intro 22005
dne 22006
mp 918 22001 22007
intro 22008
mp 933 2665 2665
intro 22010
intro 22011
mp 935 2665 22012
intro 22013
dne 22014
mp 933 22009 22015
intro 22016
mp 935 2665 21885
intro 22018
dne 22019
mp 238 22017 22020
intro 22021
mp 936 22022 2665
mp 21911 2665 22023
intro 22024
gen 22025
mp 938 2665 22026
intro 22027
dne 22028
mp 21910 2665 22029
intro 22030
gen 22031
mp 941 2665 22032
intro 22033
dne 22034
intro 22035
gen 22036
gen 22037
mp 946 21909 22038
intro 22039
imp 970 95
all 22041
imp 22042 95
imp 897 22043
all 22044
imp 942 95
all 22046
imp 22047 95
ind 897
spec 22046 57 2665
spec 293 0 2665
mp 293 22050 22051
intro 22052
mp 22048 22049 22053
imp 12926 95
all 22055
imp 22056 95
spec 22055 9041 2665
= 9477 12901
imp 22059 95
all 22060
imp 22061 95
+ 12906 9475
= 20 22063
imp 22064 95
all 22065
imp 22066 95
imp 22067 95
imp 22062 22068
imp 22069 95
imp 22070 95
imp 12898 22071
imp 22072 95
imp 22073 95
imp 238 22074
imp 22075 95
imp 22076 95
all 22077
imp 22078 95
imp 22079 95
all 22080
imp 22081 95
imp 1020 22082
* 118 582
s 22084
+ 22085 0
= 22086 865
imp 22087 95
all 22088
imp 22089 95
+ 870 22084
= 20 22091
imp 22092 95
all 22093
imp 22094 95
imp 22095 95
imp 22090 22096
imp 22097 95
imp 22098 95
imp 12948 22099
imp 22100 95
imp 22101 95
imp 238 22102
imp 22103 95
imp 22104 95
all 22105
imp 22106 95
imp 22107 95
all 22108
imp 22109 95
imp 1062 22110
all 22111
spec 893 20 2665
spec 22112 8 22113
spec 22083 0 22114
mp 851 22115 2665
mp 890 22058 22116
intro 22117
mp 22057 2665 22118
intro 22119
gen 22120
mp 896 2665 22121
intro 22122
dne 22123
intro 22124
gen 22125
mp 22045 22054 22126
gen 22127
mp 899 22040 22128
intro 22129
* 133 575
s 22131
+ 22132 0
= 22133 12901
imp 22134 95
all 22135
imp 22136 95
+ 12906 22131
= 20 22138
imp 22139 95
all 22140
imp 22141 95
imp 22142 95
imp 22137 22143
imp 22144 95
imp 22145 95
imp 12898 22146
imp 22147 95
imp 22148 95
imp 238 22149
imp 22150 95
imp 22151 95
all 22152
imp 22153 95
imp 22154 95
all 22155
imp 22156 95
+ 19434 0
= 22158 13614
imp 22159 95
all 22160
imp 22161 95
+ 13619 19433
= 20 22163
imp 22164 95
all 22165
imp 22166 95
imp 22167 95
imp 22162 22168
imp 22169 95
imp 22170 95
imp 13611 22171
imp 22172 95
imp 22173 95
imp 238 22174
imp 22175 95
imp 22176 95
all 22177
imp 22178 95
imp 22179 95
all 22180
imp 22181 95
= 10 444
imp 22183 95
all 22184
imp 22185 95
* 0 444
+ 22187 8
= 575 22188
imp 22189 95
all 22190
imp 22191 95
imp 22192 95
imp 22186 22193
imp 22194 95
imp 22195 257
imp 13608 22196
all 22197
all 22198
imp 22199 95
imp 22170 22200
imp 22201 95
imp 22202 95
all 22203
imp 22204 95
imp 22205 95
all 22206
imp 591 257
imp 13731 22208
all 22209
all 22210
imp 22211 95
imp 13750 22212
imp 22213 95
imp 22214 95
all 22215
imp 22216 95
imp 22217 95
all 22218
imp 22219 95
= 786 755
imp 22221 95
all 22222
imp 22223 95
imp 22224 95
imp 752 22225
imp 22226 95
imp 22227 257
imp 746 22228
all 22229
all 22230
imp 22231 95
imp 742 22232
imp 22233 95
imp 22234 95
all 22235
imp 22236 95
imp 22237 95
all 22238
imp 22239 95
all 22240
all 22241
spec 778 8 2665
spec 22242 0 22243
spec 776 362 22244
spec 22220 12048 22245
+ 19471 0
= 22247 13737
imp 22248 95
all 22249
imp 22250 95
+ 13742 19470
= 20 22252
imp 22253 95
all 22254
imp 22255 95
imp 22256 95
imp 22251 22257
imp 22258 95
imp 22259 95
imp 13734 22260
imp 22261 95
imp 22262 95
imp 238 22263
imp 22264 95
imp 22265 95
all 22266
imp 22267 95
imp 22268 95
all 22269
imp 22270 95
= 175 2062
imp 22272 95
all 22273
imp 22274 95
imp 22275 12653
all 22276
all 22277
s 19425
+ 22279 0
s 2145
* 22281 8
s 22282
= 22280 22283
imp 22284 95
all 22285
imp 22286 95
* 0 22283
+ 22288 19425
= 20 22289
imp 22290 95
all 22291
imp 22292 95
imp 22293 95
imp 22287 22294
imp 22295 95
imp 22296 95
imp 22278 22297
imp 22298 95
imp 22299 95
imp 238 22300
imp 22301 95
imp 22302 95
all 22303
imp 22304 95
imp 22305 95
all 22306
imp 22307 95
= 118 231
imp 22309 95
all 22310
imp 22311 95
imp 22312 95
imp 229 22313
imp 22314 95
= 258 12581
imp 22316 95
all 22317
imp 22318 95
imp 22319 95
imp 12580 22320
imp 22321 95
imp 21483 22322
imp 13731 22323
all 22324
all 22325
= 118 22252
imp 22327 95
all 22328
imp 22329 95
imp 22330 95
imp 22251 22331
imp 22332 95
imp 22333 95
imp 22326 22334
imp 22335 95
imp 22336 95
imp 22315 22337
imp 22338 95
imp 22339 95
all 22340
imp 22341 95
spec 22306 8 2665
spec 22340 0 2665
= 223 21938
imp 22345 95
all 22346
imp 22347 95
+ 21943 57
= 133 22349
imp 22350 95
all 22351
imp 22352 95
imp 22353 95
imp 22348 22354
imp 22355 95
= 295 852
imp 22357 95
all 22358
imp 22359 95
= 295 1286
imp 22361 95
all 22362
imp 22363 95
s 9943
= 10 22365
imp 22366 95
all 22367
imp 22368 95
* 0 22365
+ 22370 8
= 258 22371
imp 22372 95
all 22373
imp 22374 95
imp 22375 95
imp 22369 22376
imp 22377 95
imp 22378 21935
imp 22364 22379
spec 22198 1 2665
spec 22380 57 22381
spec 299 258 2665
mp 22360 22382 22383
mp 22356 22384 2665
mp 238 2665 22385
= 8 582
imp 22387 95
* 262 258
s 22389
= 1035 22390
imp 22391 95
all 22392
imp 22393 95
* 0 22390
+ 22395 1033
= 575 22396
imp 22397 95
all 22398
imp 22399 95
imp 22400 95
imp 22394 22401
imp 22402 95
+ 262 0
= 22404 2145
imp 22405 95
all 22406
imp 22407 95
+ 21603 0
= 22409 1277
imp 22410 95
all 22411
imp 22412 95
* 21603 575
s 22414
= 10 22415
imp 22416 95
all 22417
imp 22418 95
* 0 22415
+ 22420 8
= 582 22421
imp 22422 95
all 22423
imp 22424 95
imp 22425 95
imp 22419 22426
imp 22427 95
* 21603 133
s 22429
= 10 22430
imp 22431 95
all 22432
imp 22433 95
* 0 22430
+ 22435 8
= 258 22436
imp 22437 95
all 22438
imp 22439 95
imp 22440 95
imp 22434 22441
imp 22442 95
imp 22428 22443
imp 22413 22444
imp 762 22195
imp 22275 22446
all 22447
spec 22448 9 2665
spec 22445 10578 22449
= 22409 9
imp 22451 95
all 22452
imp 22453 95
imp 11708 22454
spec 181 9 2665
spec 22455 582 22456
mp 1192 22457 2665
mp 22408 22450 22458
* 362 575
s 22460
= 10 22461
imp 22462 95
all 22463
imp 22464 95
* 0 22461
+ 22466 8
= 582 22467
imp 22468 95
all 22469
imp 22470 95
imp 22471 95
imp 22465 22472
imp 22473 95
= 12576 22415
imp 22475 95
all 22476
imp 22477 95
+ 22420 12574
= 582 22479
imp 22480 95
all 22481
imp 22482 95
imp 22483 95
imp 22478 22484
imp 22485 95
imp 22474 22486
imp 11351 22487
* 262 582
s 22489
= 12640 22490
imp 22491 95
all 22492
imp 22493 95
* 0 22490
+ 22495 12638
= 753 22496
imp 22497 95
all 22498
imp 22499 95
imp 22500 95
imp 22494 22501
imp 22502 95
imp 762 22503
imp 2275 22504
all 22505
spec 22506 8 2665
spec 22488 0 22507
mp 1192 22508 2665
all 22448
= 175 2354
imp 22511 95
all 22512
imp 22513 95
imp 22514 796
all 22515
all 22516
= 728 1277
imp 22518 95
all 22519
imp 22520 95
imp 687 22474
imp 22521 22522
imp 22517 22523
= 175 2464
imp 22525 95
all 22526
imp 22527 95
* 174 786
s 22529
= 10 22530
imp 22531 95
all 22532
imp 22533 95
* 0 22530
+ 22535 8
= 2061 22536
imp 22537 95
all 22538
imp 22539 95
imp 22540 95
imp 22534 22541
imp 22542 95
imp 22543 762
imp 22528 22544
all 22545
all 22546
imp 22195 762
imp 22275 22548
imp 22547 22549
all 22550
* 174 2061
s 22552
= 10 22553
imp 22554 95
all 22555
imp 22556 95
* 0 22553
+ 22558 8
= 2276 22559
imp 22560 95
all 22561
imp 22562 95
imp 22563 95
imp 22557 22564
imp 22565 95
imp 22566 795
imp 574 22567
all 22568
all 22569
imp 591 795
imp 803 22571
imp 22570 22572
all 22573
all 22574
* 174 2276
s 22576
= 10 22577
imp 22578 95
all 22579
imp 22580 95
* 0 22577
+ 22582 8
= 2053 22583
imp 22584 95
all 22585
imp 22586 95
imp 22587 95
imp 22581 22588
imp 22589 95
= 2061 584
imp 22591 95
all 22592
imp 22593 95
imp 22594 95
imp 581 22595
imp 22596 95
imp 22590 22597
imp 574 22598
all 22599
all 22600
= 753 706
imp 22602 95
all 22603
imp 22604 95
imp 22605 95
imp 704 22606
imp 22607 95
imp 22608 22543
imp 803 22609
imp 22601 22610
all 22611
all 22612
all 22613
* 174 2053
s 22615
= 10 22616
imp 22617 95
all 22618
imp 22619 95
* 0 22616
+ 22621 8
= 2518 22622
imp 22623 95
all 22624
imp 22625 95
imp 22626 95
imp 22620 22627
imp 22628 95
imp 22629 591
imp 574 22630
all 22631
all 22632
imp 810 22566
imp 803 22634
imp 22633 22635
all 22636
all 22637
all 22638
all 22639
= 2610 788
imp 22641 95
all 22642
imp 22643 95
imp 22644 95
imp 785 22645
imp 22646 95
imp 22647 591
imp 574 22648
all 22649
all 22650
= 2053 584
imp 22652 95
all 22653
imp 22654 95
imp 22655 95
imp 581 22656
imp 22657 95
imp 810 22658
imp 803 22659
imp 22651 22660
all 22661
all 22662
all 22663
all 22664
all 22665
spec 819 258 2665
spec 22666 133 22667
spec 22640 118 22668
spec 22614 20 22669
spec 22575 1286 22670
spec 22551 8 22671
spec 22524 0 22672
mp 22510 22673 2665
mp 13608 22674 2665
mp 257 22675 2665
mp 22195 22509 22676
mp 22403 22459 22677
intro 22678
= 28 753
imp 22680 95
all 22681
imp 22682 95
imp 1926 11708
imp 127 22684
spec 216 8 2665
spec 22685 582 22686
= 728 9
imp 22688 95
all 22689
imp 22690 95
imp 22691 127
spec 331 8 2665
spec 22692 582 22693
mp 13608 22694 2665
mp 22683 22687 22695
mp 22388 22696 2665
mp 1192 22679 22697
mp 1047 2665 22698
intro 22699
* 20 2061
s 22701
+ 22702 0
s 9
* 22704 133
s 22705
= 22703 22706
imp 22707 95
all 22708
imp 22709 95
* 0 22706
+ 22711 22701
= 258 22712
imp 22713 95
all 22714
imp 22715 95
imp 22716 95
imp 22710 22717
imp 22718 95
subst 1885 8 582 2665 11829
s 1277
* 22721 133
s 22722
= 12576 22723
imp 22724 95
all 22725
imp 22726 95
* 0 22723
+ 22728 12574
= 258 22729
imp 22730 95
all 22731
imp 22732 95
imp 22733 95
imp 22727 22734
imp 22735 95
* 2145 118
s 22737
= 10 22738
imp 22739 95
all 22740
imp 22741 95
* 0 22738
+ 22743 8
= 133 22744
imp 22745 95
all 22746
imp 22747 95
imp 22748 95
imp 22742 22749
imp 22750 95
= 2431 22738
imp 22752 95
all 22753
imp 22754 95
+ 22743 582
= 133 22756
imp 22757 95
all 22758
imp 22759 95
imp 22760 95
imp 22755 22761
imp 22762 95
* 1277 133
s 22764
= 5180 22765
imp 22766 95
all 22767
imp 22768 95
* 0 22765
+ 22770 753
= 258 22771
imp 22772 95
all 22773
imp 22774 95
imp 22775 95
imp 22769 22776
imp 22777 95
= 10 22765
imp 22779 95
all 22780
imp 22781 95
+ 22770 8
= 258 22783
imp 22784 95
all 22785
imp 22786 95
imp 22787 95
imp 22782 22788
imp 22789 95
imp 22790 11673
imp 22778 22791
* 2062 258
s 22793
= 175 22794
imp 22795 95
all 22796
imp 22797 95
* 0 22794
+ 22799 20
= 575 22800
imp 22801 95
all 22802
imp 22803 95
imp 22804 95
imp 22798 22805
imp 22806 95
= 10 22794
imp 22808 95
all 22809
imp 22810 95
+ 22799 8
= 575 22812
imp 22813 95
all 22814
imp 22815 95
imp 22816 95
imp 22811 22817
imp 22818 95
imp 22819 110
imp 22807 22820
all 22821
= 175 22461
imp 22823 95
all 22824
imp 22825 95
+ 22466 20
= 582 22827
imp 22828 95
all 22829
imp 22830 95
imp 22831 95
imp 22826 22832
imp 22833 95
imp 22474 110
imp 22834 22835
all 22836
all 22837
= 753 525
imp 22839 95
all 22840
imp 22841 95
imp 22842 95
imp 523 22843
imp 22844 95
= 753 680
imp 22846 95
all 22847
imp 22848 95
imp 22849 95
imp 679 22850
imp 22851 95
imp 22852 110
imp 22845 22853
all 22854
all 22855
all 22856
spec 693 118 2665
spec 22857 20 22858
spec 22838 582 22859
spec 22822 575 22860
spec 22792 0 22861
* 2145 258
s 22863
= 2431 22864
imp 22865 95
all 22866
imp 22867 95
* 0 22864
+ 22869 582
= 575 22870
imp 22871 95
all 22872
imp 22873 95
imp 22874 95
imp 22868 22875
imp 22876 95
= 5180 2145
imp 22878 95
all 22879
imp 22880 95
+ 1277 0
= 22882 1277
imp 22883 95
all 22884
imp 22885 95
* 1277 575
s 22887
= 10 22888
imp 22889 95
all 22890
imp 22891 95
* 0 22888
+ 22893 8
= 582 22894
imp 22895 95
all 22896
imp 22897 95
imp 22898 95
imp 22892 22899
imp 22900 95
imp 22901 22790
imp 22886 22902
spec 22448 582 2665
spec 22903 575 22904
spec 98 1286 2665
mp 22881 22905 22906
mp 22877 22907 2665
mp 22763 22862 22908
= 175 488
imp 22910 95
all 22911
imp 22912 95
* 0 488
+ 22914 20
= 258 22915
imp 22916 95
all 22917
imp 22918 95
imp 22919 95
imp 22913 22920
imp 22921 95
subst 22922 8 582 2665 2665
mp 22751 22909 22923
subst 22736 575 0 22924 2665
subst 22719 582 8 22720 22925
mp 1047 2665 22926
intro 22927
mp 22388 22700 22928
intro 22929
dne 22930
intro 22931
intro 22932
gen 22933
gen 22934
mp 13611 2665 22935
mp 22170 22936 2665
intro 22937
mp 22173 22386 22938
intro 22939
mp 22176 22344 22940
intro 22941
mp 22342 22343 22942
intro 22943
intro 22944
mp 22199 2665 2665
intro 22946
intro 22947
mp 22201 2665 22948
intro 22949
dne 22950
mp 22199 22945 22951
intro 22952
mp 22170 2665 2665
intro 22954
intro 22955
mp 22201 2665 22956
intro 22957
dne 22958
mp 22170 22953 22959
intro 22960
mp 22202 22961 2665
mp 22308 2665 22962
intro 22963
gen 22964
mp 22204 2665 22965
intro 22966
dne 22967
mp 22271 2665 22968
intro 22969
gen 22970
mp 22207 22246 22971
intro 22972
dne 22973
intro 22974
mp 742 2665 2665
intro 22976
intro 22977
mp 841 2665 22978
intro 22979
dne 22980
mp 742 22975 22981
intro 22982
mp 839 2665 2665
intro 22984
intro 22985
mp 841 2665 22986
intro 22987
dne 22988
mp 839 22983 22989
intro 22990
mp 842 2665 2665
intro 22992
intro 22993
mp 844 2665 22994
intro 22995
dne 22996
mp 842 22991 22997
intro 22998
mp 844 2665 21885
intro 23000
dne 23001
mp 238 22999 23002
intro 23003
mp 845 23004 2665
mp 22182 2665 23005
intro 23006
gen 23007
mp 847 2665 23008
intro 23009
dne 23010
mp 22157 2665 23011
intro 23012
gen 23013
mp 850 2665 23014
intro 23015
dne 23016
intro 23017
gen 23018
gen 23019
gen 23020
mp 894 22130 23021
intro 23022
* 362 582
s 23024
= 10 23025
imp 23026 95
all 23027
imp 23028 95
* 0 23025
+ 23030 8
= 753 23031
imp 23032 95
all 23033
imp 23034 95
imp 23035 95
imp 23029 23036
imp 23037 95
imp 23038 95
all 23039
imp 795 95
all 23041
imp 23042 95
= 2061 250
imp 23044 95
all 23045
imp 23046 95
imp 23047 95
imp 248 23048
imp 23049 95
imp 23050 95
all 23051
imp 23052 95
all 23053
spec 399 575 2665
spec 23054 258 23055
spec 23043 8 23056
= 175 23025
imp 23058 95
all 23059
imp 23060 95
+ 23030 20
= 753 23062
imp 23063 95
all 23064
imp 23065 95
imp 23066 95
imp 23061 23067
imp 23068 95
* 624 753
s 23070
= 10 23071
imp 23072 95
all 23073
imp 23074 95
* 0 23071
+ 23076 8
= 786 23077
imp 23078 95
all 23079
imp 23080 95
imp 23081 95
imp 23075 23082
imp 23083 95
* 624 575
s 23085
= 175 23086
imp 23087 95
all 23088
imp 23089 95
* 0 23086
+ 23091 20
= 582 23092
imp 23093 95
all 23094
imp 23095 95
imp 23096 95
imp 23090 23097
imp 23098 95
= 10 23086
imp 23100 95
all 23101
imp 23102 95
+ 23091 8
= 582 23104
imp 23105 95
all 23106
imp 23107 95
imp 23108 95
imp 23103 23109
imp 23110 95
imp 23111 110
imp 23099 23112
* 626 582
s 23114
= 175 23115
imp 23116 95
all 23117
imp 23118 95
* 0 23115
+ 23120 20
= 753 23121
imp 23122 95
all 23123
imp 23124 95
imp 23125 95
imp 23119 23126
imp 23127 95
= 10 23115
imp 23129 95
all 23130
imp 23131 95
+ 23120 8
= 753 23133
imp 23134 95
all 23135
imp 23136 95
imp 23137 95
imp 23132 23138
imp 23139 95
imp 23140 110
imp 23128 23141
all 23142
* 362 753
s 23144
= 175 23145
imp 23146 95
all 23147
imp 23148 95
* 0 23145
+ 23150 20
= 786 23151
imp 23152 95
all 23153
imp 23154 95
imp 23155 95
imp 23149 23156
imp 23157 95
= 10 23145
imp 23159 95
all 23160
imp 23161 95
+ 23150 8
= 786 23163
imp 23164 95
all 23165
imp 23166 95
imp 23167 95
imp 23162 23168
imp 23169 95
imp 23170 110
imp 23158 23171
all 23172
all 23173
= 2061 525
imp 23175 95
all 23176
imp 23177 95
imp 23178 95
imp 523 23179
imp 23180 95
= 2061 680
imp 23182 95
all 23183
imp 23184 95
imp 23185 95
imp 679 23186
imp 23187 95
imp 23188 110
imp 23181 23189
all 23190
all 23191
all 23192
spec 693 258 2665
spec 23193 133 23194
spec 23174 20 23195
spec 23143 0 23196
spec 23113 8 23197
= 625 258
imp 23199 95
all 23200
imp 23201 95
imp 23084 23111
imp 23202 23203
imp 746 22544
all 23205
spec 23206 20 2665
spec 23204 0 23207
mp 12097 23208 2665
mp 23038 23209 2665
mp 21602 23198 23210
mp 21773 23211 2665
subst 23084 0 8 23212 2665
mp 23069 2665 23213
intro 23214
gen 23215
mp 23040 23057 23216
intro 23217
dne 23218
intro 23219
intro 23220
intro 23221
gen 23222
gen 23223
gen 23224
gen 23225
gen 23226
gen 23227
gen 23228
mp 820 23023 23229
intro 23230
imp 427 347
imp 308 23232
all 23233
+ 258 20
+ 23235 0
= 23236 8
imp 23237 95
all 23238
imp 23239 95
imp 23240 95
imp 23234 23241
imp 23242 95
imp 23243 95
imp 308 23244
imp 23245 95
imp 23246 95
all 23247
+ 575 118
+ 23249 0
= 23250 8
imp 23251 95
all 23252
imp 23253 95
imp 23254 95
imp 350 23255
imp 23256 95
imp 23257 95
imp 308 23258
imp 23259 95
imp 23260 95
all 23261
imp 23262 95
spec 360 119 2665
spec 23263 8 23264
imp 795 257
imp 974 23266
all 23267
all 23268
imp 23269 95
imp 1168 23270
imp 23271 95
imp 23272 95
all 23273
imp 23274 95
imp 23275 95
all 23276
imp 23277 95
imp 762 713
imp 746 23279
all 23280
all 23281
imp 23282 95
all 23283
= 11 258
imp 23285 95
all 23286
imp 23287 95
imp 23288 347
imp 308 23289
all 23290
imp 795 713
imp 974 23292
all 23293
all 23294
imp 23295 95
all 23296
imp 23297 95
imp 11542 23298
imp 23291 23299
imp 308 23300
imp 22543 713
imp 574 23302
all 23303
all 23304
imp 23305 95
all 23306
imp 23307 95
imp 8911 23308
imp 350 23309
imp 308 23310
all 23311
= 2276 584
imp 23313 95
all 23314
imp 23315 95
imp 23316 95
imp 581 23317
imp 23318 95
imp 23319 713
imp 574 23320
all 23321
all 23322
imp 23323 95
all 23324
imp 23325 95
imp 19809 23326
imp 350 23327
imp 308 23328
all 23329
all 23330
spec 726 133 2665
spec 23331 118 23332
spec 23312 20 23333
spec 23301 0 23334
mp 308 23335 2665
mp 23234 23336 2665
= 9383 23235
imp 23338 95
all 23339
imp 23340 95
= 6414 23249
imp 23342 95
all 23343
imp 23344 95
imp 23254 11542
imp 23345 23346
= 8907 20
imp 23348 95
all 23349
imp 23350 95
imp 114 8911
imp 23351 23352
all 23353
spec 131 133 2665
spec 23354 18948 23355
spec 23347 0 23356
= 18948 18948
spec 23339 8 2665
refl 18948
law 23360
mp 23358 23359 23361
intro 23362
mp 23341 23357 23363
mp 23240 23364 2665
mp 9387 23337 23365
imp 22543 257
imp 1192 23367
all 23368
all 23369
imp 23370 95
imp 1228 23371
imp 23372 95
imp 23373 95
all 23374
imp 23375 95
imp 23376 95
all 23377
imp 23378 95
s 12221
= 625 23380
imp 23381 95
all 23382
imp 23383 95
* 0 23380
+ 23385 133
= 8 23386
imp 23387 95
all 23388
imp 23389 95
imp 23390 95
imp 23384 23391
imp 23392 95
= 133 22188
imp 23394 95
all 23395
imp 23396 95
imp 23397 95
imp 22186 23398
imp 23399 95
= 118 22188
imp 23401 95
all 23402
imp 23403 95
imp 23404 95
imp 22186 23405
imp 23406 95
imp 23400 23407
imp 974 23408
all 23409
all 23410
imp 23411 95
imp 23393 23412
imp 23413 95
imp 23414 95
all 23415
imp 23288 479
imp 308 23417
all 23418
imp 11546 560
imp 308 23420
all 23421
* 852 133
s 23423
= 175 23424
imp 23425 95
all 23426
imp 23427 95
* 0 23424
+ 23429 20
= 8 23430
imp 23431 95
all 23432
imp 23433 95
imp 23434 95
imp 23428 23435
imp 23436 95
= 258 584
imp 23438 95
all 23439
imp 23440 95
imp 23441 95
imp 581 23442
imp 23443 95
imp 23444 598
imp 1192 23445
all 23446
all 23447
imp 23448 95
imp 23437 23449
imp 23450 95
imp 23451 95
all 23452
imp 23453 95
imp 343 23454
imp 23422 23455
imp 556 23456
imp 343 431
imp 308 23458
all 23459
= 8 21766
imp 23461 95
all 23462
imp 23463 95
imp 23464 95
imp 21765 23465
imp 23466 95
= 575 755
imp 23468 95
all 23469
imp 23470 95
imp 23471 95
imp 752 23472
imp 23473 95
= 118 755
imp 23475 95
all 23476
imp 23477 95
imp 23478 95
imp 752 23479
imp 23480 95
imp 23474 23481
imp 574 23482
all 23483
all 23484
imp 23485 95
imp 23467 23486
imp 23487 95
imp 23488 95
all 23489
imp 23490 95
imp 427 23491
imp 23460 23492
imp 423 23493
all 23494
spec 614 0 2665
spec 613 8 23496
spec 23495 118 23497
spec 23457 20 23498
mp 304 23499 2665
mp 23419 23500 2665
= 23250 20
imp 23502 95
all 23503
imp 23504 95
= 119 23249
imp 23506 95
all 23507
imp 23508 95
= 134 10746
imp 23510 95
all 23511
imp 23512 95
+ 10746 0
= 23514 8
imp 23515 95
all 23516
imp 23517 95
imp 23518 698
imp 23513 23519
spec 13945 23235 13946
spec 23520 8 23521
+ 20 258
= 23523 23235
spec 23507 258 2665
spec 19152 258 19153
mp 23524 23525 23526
intro 23527
mp 23509 23522 23528
mp 23505 23529 2665
mp 123 23501 23530
imp 22566 257
imp 2005 23532
all 23533
all 23534
imp 23535 95
imp 2040 23536
imp 23537 95
imp 23538 95
all 23539
imp 23540 95
imp 23541 95
all 23542
imp 23543 95
spec 23542 0 2665
imp 795 23407
imp 974 23546
all 23547
all 23548
imp 23549 95
imp 23393 23550
imp 23551 95
spec 23374 20 2665
mp 23393 2665 2665
= 258 22467
imp 23555 95
all 23556
imp 23557 95
imp 23558 95
imp 22465 23559
imp 23560 95
= 133 22467
imp 23562 95
all 23563
imp 23564 95
imp 23565 95
imp 22465 23566
imp 23567 95
imp 23561 23568
imp 11325 23569
= 258 755
imp 23571 95
all 23572
imp 23573 95
imp 23574 95
imp 752 23575
imp 23576 95
imp 23474 23577
imp 2005 23578
all 23579
spec 23580 8 2665
spec 23570 0 23581
mp 974 23582 2665
* 362 786
s 23584
= 10 23585
imp 23586 95
all 23587
imp 23588 95
* 0 23585
+ 23590 8
= 2061 23591
imp 23592 95
all 23593
imp 23594 95
imp 23595 95
imp 23589 23596
imp 23597 95
imp 23598 23561
imp 11325 23599
imp 22566 23474
imp 2005 23601
all 23602
spec 23603 8 2665
spec 23600 0 23604
mp 974 23605 2665
mp 795 23606 2665
mp 23400 23583 23607
intro 23608
intro 23609
gen 23610
gen 23611
mp 23549 23554 23612
intro 23613
mp 23552 23553 23614
intro 23615
mp 23376 23545 23616
intro 23617
intro 23618
mp 23411 2665 2665
intro 23620
intro 23621
mp 23413 2665 23622
intro 23623
dne 23624
mp 23411 23619 23625
intro 23626
intro 23554
intro 23628
mp 23413 2665 23629
intro 23630
dne 23631
mp 23393 23627 23632
intro 23633
mp 23414 23634 2665
mp 23544 2665 23635
intro 23636
gen 23637
mp 23416 23531 23638
intro 23639
dne 23640
mp 23379 2665 23641
intro 23642
gen 23643
mp 23284 23366 23644
intro 23645
dne 23646
intro 23647
mp 23240 2665 2665
intro 23649
intro 23650
mp 23242 2665 23651
intro 23652
dne 23653
mp 23240 23648 23654
intro 23655
mp 23234 2665 2665
intro 23657
intro 23658
mp 23242 2665 23659
intro 23660
dne 23661
mp 23234 23656 23662
intro 23663
mp 23243 2665 2665
intro 23665
intro 23666
mp 23245 2665 23667
intro 23668
dne 23669
mp 23243 23664 23670
intro 23671
mp 308 2665 2665
intro 23673
intro 23674
mp 23245 2665 23675
intro 23676
dne 23677
mp 308 23672 23678
intro 23679
mp 23246 23680 2665
mp 23278 2665 23681
intro 23682
gen 23683
mp 23248 23265 23684
intro 23685
dne 23686
gen 23687
gen 23688
gen 23689
gen 23690
mp 779 23231 23691
intro 23692
imp 762 23407
imp 11245 23694
all 23695
all 23696
imp 23697 95
all 23698
imp 23699 95
imp 343 23700
all 23701
= 28 20
imp 23703 95
all 23704
imp 23705 95
spec 23701 8 2665
spec 98 8 2665
mp 23706 23707 23708
intro 23709
= 175 624
imp 23711 95
all 23712
imp 23713 95
imp 23714 23694
all 23715
all 23716
imp 23717 95
all 23718
imp 23719 95
imp 486 23720
imp 23701 23721
all 23722
= 5 20
imp 23724 95
all 23725
imp 23726 95
imp 242 714
all 23728
all 23729
imp 23730 95
all 23731
imp 23732 95
imp 23727 23733
ind 23701
= 1 250
imp 23736 95
all 23737
imp 23738 95
imp 23739 95
imp 248 23740
imp 23741 95
imp 22195 23742
imp 242 23743
all 23744
all 23745
spec 23731 1 2665
= 175 20
imp 23748 95
all 23749
imp 23750 95
spec 187 8 2665
= 728 1
imp 23753 95
all 23754
imp 23755 95
imp 103 11708
imp 23756 23757
spec 21653 1 21654
spec 23758 8 23759
mp 242 23760 2665
spec 103 8 2665
mp 23727 23761 23762
mp 23751 23752 23763
intro 23764
dne 23765
intro 23766
intro 23767
gen 23768
gen 23769
mp 23746 23747 23770
intro 23771
intro 23772
mp 23734 23735 23773
mp 343 2665 2665
= 175 626
imp 23776 95
all 23777
imp 23778 95
imp 795 598
imp 23779 23780
all 23781
all 23782
imp 23783 95
all 23784
imp 23785 95
imp 22474 95
all 23787
imp 762 95
all 23789
imp 23790 95
= 786 250
imp 23792 95
all 23793
imp 23794 95
imp 23795 95
imp 248 23796
imp 23797 95
imp 23798 95
all 23799
imp 23800 95
all 23801
spec 399 258 2665
spec 23802 133 23803
spec 23791 8 23804
imp 22543 23481
imp 856 23806
all 23807
all 23808
imp 23809 95
all 23810
imp 23811 95
* 624 258
s 23813
= 175 23814
imp 23815 95
all 23816
imp 23817 95
* 0 23814
+ 23819 20
= 8 23820
imp 23821 95
all 23822
imp 23823 95
imp 23824 95
imp 23818 23825
imp 23826 95
imp 23577 23481
imp 746 23828
all 23829
all 23830
imp 23831 95
imp 23827 23832
imp 23833 95
imp 23834 95
all 23835
= 65 575
imp 23837 95
all 23838
imp 23839 95
imp 23288 23840
imp 308 23841
all 23842
* 626 575
s 23844
= 175 23845
imp 23846 95
all 23847
imp 23848 95
* 0 23845
+ 23850 20
= 8 23851
imp 23852 95
all 23853
imp 23854 95
imp 23855 95
imp 23849 23856
imp 23857 95
= 575 788
imp 23859 95
all 23860
imp 23861 95
imp 23862 95
imp 785 23863
imp 23864 95
= 118 788
imp 23866 95
all 23867
imp 23868 95
imp 23869 95
imp 785 23870
imp 23871 95
imp 23865 23872
imp 974 23873
all 23874
all 23875
imp 23876 95
imp 23858 23877
imp 23878 95
imp 23879 95
all 23880
imp 23881 95
imp 23288 23882
imp 23843 23883
imp 1809 23884
= 295 575
imp 23886 95
all 23887
imp 23888 95
= 65 582
imp 23890 95
all 23891
imp 23892 95
imp 343 23893
imp 308 23894
all 23895
= 8 23062
imp 23897 95
all 23898
imp 23899 95
imp 23900 95
imp 23061 23901
imp 23902 95
= 582 22536
imp 23904 95
all 23905
imp 23906 95
imp 23907 95
imp 22534 23908
imp 23909 95
= 118 22536
imp 23911 95
all 23912
imp 23913 95
imp 23914 95
imp 22534 23915
imp 23916 95
imp 23910 23917
imp 574 23918
all 23919
all 23920
imp 23921 95
imp 23903 23922
imp 23923 95
imp 23924 95
all 23925
imp 23926 95
imp 11546 23927
imp 23896 23928
imp 23889 23929
all 23930
= 753 584
imp 23932 95
all 23933
imp 23934 95
imp 23935 95
imp 581 23936
imp 23937 95
imp 23938 598
imp 574 23939
all 23940
all 23941
imp 23942 95
imp 570 23943
imp 23944 95
imp 23945 95
all 23946
imp 23947 95
imp 343 23948
imp 563 23949
imp 556 23950
all 23951
all 23952
spec 614 8 2665
spec 23953 118 23954
spec 23931 20 23955
spec 23885 0 23956
mp 423 23957 2665
= 11 582
imp 23959 95
all 23960
imp 23961 95
imp 23962 23840
imp 308 23963
spec 23964 0 2665
mp 308 23965 2665
= 134 575
imp 23967 95
all 23968
imp 23969 95
= 28 258
imp 23971 95
all 23972
imp 23973 95
imp 9387 114
imp 23974 23975
spec 131 0 2665
spec 130 118 23977
spec 23976 258 23978
mp 427 23979 2665
mp 23970 23980 2665
mp 11546 23966 23981
intro 23982
intro 23983
gen 23984
mp 434 23958 23985
= 8907 133
imp 23987 95
all 23988
imp 23989 95
imp 19809 114
imp 22683 23991
spec 130 575 23977
spec 23992 118 23993
* 624 582
s 23995
= 10 23996
imp 23997 95
all 23998
imp 23999 95
* 0 23996
+ 24001 8
= 753 24002
imp 24003 95
all 24004
imp 24005 95
imp 24006 95
imp 24000 24007
imp 24008 95
= 11 753
imp 24010 95
all 24011
imp 24012 95
imp 24009 24013
= 11 786
imp 24015 95
all 24016
imp 24017 95
imp 795 24018
all 24019
= 11 2061
imp 24021 95
all 24022
imp 24023 95
imp 23050 24024
all 24025
all 24026
spec 619 575 2665
spec 24027 258 24028
spec 24020 20 24029
spec 24014 0 24030
mp 22474 24031 2665
mp 23962 23994 24032
mp 23990 24033 2665
mp 427 23986 24034
imp 22566 23872
imp 12895 24036
all 24037
all 24038
imp 24039 95
all 24040
imp 24041 95
spec 24040 0 2665
= 8 258
imp 24044 95
= 728 582
imp 24046 95
all 24047
imp 24048 95
= 575 23163
imp 24050 95
all 24051
imp 24052 95
imp 24053 95
imp 23162 24054
imp 24055 95
= 133 23163
imp 24057 95
all 24058
imp 24059 95
imp 24060 95
imp 23162 24061
imp 24062 95
imp 24056 24063
imp 24049 24064
= 258 22536
imp 24066 95
all 24067
imp 24068 95
imp 24069 95
imp 22534 24070
imp 24071 95
imp 23910 24072
imp 1192 24073
all 24074
spec 24075 8 2665
spec 24065 0 24076
mp 746 24077 2665
* 362 2061
s 24079
= 10 24080
imp 24081 95
all 24082
imp 24083 95
* 0 24080
+ 24085 8
= 2276 24086
imp 24087 95
all 24088
imp 24089 95
imp 24090 95
imp 24084 24091
imp 24092 95
imp 24093 24056
imp 24049 24094
imp 22590 23910
imp 1192 24096
all 24097
spec 24098 8 2665
spec 24095 0 24099
mp 746 24100 2665
mp 22543 24101 2665
mp 23577 24078 24102
intro 24103
= 28 575
imp 24105 95
all 24106
imp 24107 95
spec 22685 258 22686
spec 22692 258 22693
mp 856 24110 2665
mp 24108 24109 24111
mp 24045 24112 2665
mp 746 24104 24113
mp 23481 2665 24114
intro 24115
* 9 753
s 24117
= 175 24118
imp 24119 95
all 24120
imp 24121 95
* 0 24118
+ 24123 20
= 133 24124
imp 24125 95
all 24126
imp 24127 95
imp 24128 95
imp 24122 24129
imp 24130 95
subst 1885 8 258 2665 11829
* 852 786
s 24133
= 10 24134
imp 24135 95
all 24136
imp 24137 95
* 0 24134
+ 24139 8
= 2061 24140
imp 24141 95
all 24142
imp 24143 95
imp 24144 95
imp 24138 24145
imp 24146 95
* 1286 753
s 24148
= 10 24149
imp 24150 95
all 24151
imp 24152 95
* 0 24149
+ 24154 8
= 133 24155
imp 24156 95
all 24157
imp 24158 95
imp 24159 95
imp 24153 24160
imp 24161 95
= 625 24134
imp 24163 95
all 24164
imp 24165 95
+ 24139 133
= 2061 24167
imp 24168 95
all 24169
imp 24170 95
imp 24171 95
imp 24166 24172
imp 24173 95
* 1286 2061
s 24175
= 1213 24176
imp 24177 95
all 24178
imp 24179 95
* 0 24176
+ 24181 258
= 2276 24182
imp 24183 95
all 24184
imp 24185 95
imp 24186 95
imp 24180 24187
imp 24188 95
= 10 24176
imp 24190 95
all 24191
imp 24192 95
+ 24181 8
= 2276 24194
imp 24195 95
all 24196
imp 24197 95
imp 24198 95
imp 24193 24199
imp 24200 95
imp 24201 13809
imp 24189 24202
* 2145 2276
s 24204
= 175 24205
imp 24206 95
all 24207
imp 24208 95
* 0 24205
+ 24210 20
= 2053 24211
imp 24212 95
all 24213
imp 24214 95
imp 24215 95
imp 24209 24216
imp 24217 95
= 10 24205
imp 24219 95
all 24220
imp 24221 95
+ 24210 8
= 2053 24223
imp 24224 95
all 24225
imp 24226 95
imp 24227 95
imp 24222 24228
imp 24229 95
imp 24230 110
imp 24218 24231
all 24232
* 362 2053
s 24234
= 175 24235
imp 24236 95
all 24237
imp 24238 95
* 0 24235
+ 24240 20
= 2518 24241
imp 24242 95
all 24243
imp 24244 95
imp 24245 95
imp 24239 24246
imp 24247 95
= 10 24235
imp 24249 95
all 24250
imp 24251 95
+ 24240 8
= 2518 24253
imp 24254 95
all 24255
imp 24256 95
imp 24257 95
imp 24252 24258
imp 24259 95
imp 24260 110
imp 24248 24261
all 24262
all 24263
= 2610 525
imp 24265 95
all 24266
imp 24267 95
imp 24268 95
imp 523 24269
imp 24270 95
= 2610 680
imp 24272 95
all 24273
imp 24274 95
imp 24275 95
imp 679 24276
imp 24277 95
imp 24278 110
imp 24271 24279
all 24280
all 24281
all 24282
spec 693 786 2665
spec 24283 753 24284
spec 24264 258 24285
spec 24233 118 24286
spec 24203 0 24287
mp 24174 24288 2665
mp 24147 24289 2665
subst 24162 118 0 24290 2665
intro 24291
* 9 2061
s 24293
= 175 24294
imp 24295 95
all 24296
imp 24297 95
* 0 24294
+ 24299 20
= 2276 24300
imp 24301 95
all 24302
imp 24303 95
imp 24304 95
imp 24298 24305
imp 24306 95
refl 258
law 24308
subst 11112 258 8 24132 24309
subst 24307 8 258 24310 2665
mp 24147 24292 24311
subst 24131 258 8 24132 24312
mp 23481 2665 24313
intro 24314
mp 24045 24116 24315
intro 24316
dne 24317
intro 24318
intro 24319
gen 24320
gen 24321
mp 23809 24043 24322
intro 24323
intro 24324
mp 23831 2665 2665
intro 24326
intro 24327
mp 23833 2665 24328
intro 24329
dne 24330
mp 23831 24325 24331
intro 24332
mp 23827 2665 2665
intro 24334
intro 24335
mp 23833 2665 24336
intro 24337
dne 24338
mp 23827 24333 24339
intro 24340
mp 23834 24341 2665
mp 24042 2665 24342
intro 24343
gen 24344
mp 23836 24035 24345
intro 24346
dne 24347
mp 23812 2665 24348
intro 24349
gen 24350
mp 23788 23805 24351
intro 24352
dne 24353
mp 23786 2665 24354
intro 24355
gen 24356
mp 23699 23775 24357
intro 24358
dne 24359
intro 24360
= 28 174
imp 24362 95
all 24363
imp 24364 95
imp 192 114
imp 24365 24366
spec 130 199 23977
spec 24367 20 24368
spec 108 0 2665
mp 108 24369 24370
mp 486 24371 2665
mp 343 24361 24372
intro 24373
intro 24374
gen 24375
mp 23723 23774 24376
mp 23702 23710 24377
intro 24378
intro 24379
intro 24380
gen 24381
gen 24382
gen 24383
gen 24384
mp 727 23693 24385
intro 24386
+ 533 8
= 24388 258
imp 24389 95
all 24390
imp 24391 95
imp 24392 95
imp 679 24393
imp 24394 95
+ 533 20
= 24396 258
imp 24397 95
all 24398
imp 24399 95
imp 24400 95
imp 523 24401
imp 24402 95
= 728 23814
imp 24404 95
all 24405
imp 24406 95
* 23814 0
+ 24408 118
= 24409 575
imp 24410 95
all 24411
imp 24412 95
imp 24413 95
imp 24407 24414
imp 24415 95
= 10 23814
imp 24417 95
all 24418
imp 24419 95
+ 24408 8
= 24421 575
imp 24422 95
all 24423
imp 24424 95
imp 24425 95
imp 24420 24426
imp 24427 95
imp 24428 1925
imp 24416 24429
* 23845 0
+ 24431 20
= 24432 582
imp 24433 95
all 24434
imp 24435 95
imp 24436 95
imp 23849 24437
imp 24438 95
= 10 23845
imp 24440 95
all 24441
imp 24442 95
+ 24431 8
= 24444 582
imp 24445 95
all 24446
imp 24447 95
imp 24448 95
imp 24443 24449
imp 24450 95
imp 24451 110
imp 24439 24452
all 24453
= 650 753
imp 24455 95
all 24456
imp 24457 95
imp 24458 95
imp 649 24459
imp 24460 95
= 368 753
imp 24462 95
all 24463
imp 24464 95
imp 24465 95
imp 366 24466
imp 24467 95
imp 24468 110
imp 24461 24469
all 24470
all 24471
spec 669 133 2665
spec 24472 243 24473
spec 24454 8 24474
spec 24430 0 24475
+ 23819 8
= 575 24477
imp 24478 95
all 24479
imp 24480 95
imp 24481 95
imp 24420 24482
imp 24483 95
imp 24484 24428
* 577 0
+ 24486 8
= 24487 582
imp 24488 95
all 24489
imp 24490 95
imp 24491 95
imp 581 24492
imp 24493 95
imp 591 24494
all 24495
= 753 250
imp 24497 95
all 24498
imp 24499 95
imp 24500 95
imp 248 24501
imp 24502 95
= 382 753
imp 24504 95
all 24505
imp 24506 95
imp 24507 95
imp 248 24508
imp 24509 95
imp 24503 24510
all 24511
all 24512
spec 674 133 2665
spec 24513 118 24514
spec 24496 20 24515
spec 24485 8 24516
mp 532 24517 2665
mp 24403 24476 24518
spec 24485 0 24516
mp 687 24520 2665
mp 24395 24519 24521
intro 24522
intro 24523
gen 24524
gen 24525
gen 24526
gen 24527
gen 24528
mp 694 24387 24529
intro 24530
mp 248 2665 2665
intro 24532
intro 24533
mp 256 2665 24534
intro 24535
dne 24536
mp 248 2665 24537
mp 254 2665 2665
intro 24539
intro 24540
mp 256 2665 24541
intro 24542
dne 24543
spec 24398 0 2665
* 491 8
+ 24546 20
= 24547 0
subst 11083 133 250 2665 11676
= 24547 45
= 533 524
spec 72 244 2665
spec 24551 0 24552
refl 382
law 24554
subst 24550 381 249 24553 24555
subst 24548 250 133 24549 24556
mp 383 24545 24557
intro 24558
mp 24400 2665 24559
intro 24560
gen 24561
mp 253 24544 24562
intro 24563
dne 24564
mp 386 24538 24565
intro 24566
intro 24567
gen 24568
gen 24569
gen 24570
gen 24571
mp 675 24531 24572
intro 24573
imp 636 95
all 24575
+ 631 20
= 632 24577
= 11662 19151
= 133 118
imp 24579 24580
spec 11668 20 11669
spec 24581 631 24582
+ 21460 133
= 24584 0
= 575 0
* 626 0
+ 24587 118
+ 21460 118
= 24588 24589
imp 343 1925
imp 127 24591
spec 220 8 2665
spec 24592 0 24593
= 728 626
imp 24595 95
all 24596
imp 24597 95
= 625 852
imp 24599 95
all 24600
imp 24601 95
+ 994 118
= 24603 575
+ 24587 133
= 24605 575
imp 24606 210
imp 24604 24607
imp 24602 24608
= 1213 1286
imp 24610 95
all 24611
imp 24612 95
+ 1214 133
= 24614 582
* 852 0
+ 24616 258
= 24617 582
imp 24618 210
imp 24615 24619
imp 24613 24620
all 24621
= 2025 2145
imp 24623 95
all 24624
imp 24625 95
+ 2026 258
= 24627 753
* 1286 0
+ 24629 20
= 24630 753
imp 24631 210
imp 24628 24632
imp 24626 24633
all 24634
all 24635
= 625 1277
imp 24637 95
all 24638
imp 24639 95
+ 2297 118
= 24641 786
* 2145 0
+ 24643 20
= 24644 786
imp 24645 210
imp 24642 24646
imp 24640 24647
all 24648
all 24649
all 24650
all 11597
spec 644 258 2665
spec 24652 133 24653
spec 24651 20 24654
spec 24636 118 24655
spec 24622 0 24656
spec 24609 8 24657
mp 24598 24658 2665
mp 636 24659 2665
mp 633 24660 2665
mp 114 24594 24661
= 1213 852
imp 24663 95
all 24664
imp 24665 95
= 24584 575
= 24588 575
imp 24668 343
imp 24667 24669
imp 24666 24670
= 2025 1286
imp 24672 95
all 24673
imp 24674 95
+ 1214 258
= 24676 582
+ 24616 133
= 24678 582
imp 24679 210
imp 24677 24680
imp 24675 24681
all 24682
= 2431 2145
imp 24684 95
all 24685
imp 24686 95
+ 2026 575
= 24688 753
imp 24689 24632
imp 24687 24690
all 24691
all 24692
spec 24651 118 24654
spec 24693 20 24694
spec 24683 8 24695
spec 24671 0 24696
mp 630 24697 2665
mp 633 24698 2665
mp 636 24699 2665
mp 210 24662 24700
subst 1885 8 0 24701 11829
subst 11836 0 8 24702 11838
refl 24577
law 24704
subst 24590 8 0 24703 24705
= 0 24603
refl 635
law 24708
subst 24707 635 258 2665 24709
subst 24586 635 24577 24706 24710
subst 24585 258 24577 24711 2665
mp 24578 24583 24712
mp 13808 2665 24713
intro 24714
gen 24715
mp 24576 2665 24716
intro 24717
dne 24718
mp 40 2665 24719
intro 24720
gen 24721
mp 653 2665 24722
intro 24723
dne 24724
intro 24725
mp 661 2665 2665
intro 24727
intro 24728
mp 663 2665 24729
intro 24730
dne 24731
mp 661 24726 24732
intro 24733
mp 366 2665 2665
intro 24735
intro 24736
mp 663 2665 24737
intro 24738
dne 24739
mp 366 24734 24740
intro 24741
mp 664 24742 2665
intro 24743
mp 654 2665 2665
intro 24745
intro 24746
mp 656 2665 24747
intro 24748
dne 24749
mp 654 24744 24750
intro 24751
intro 11978
intro 24753
mp 656 2665 24754
intro 24755
dne 24756
mp 649 24752 24757
intro 24758
mp 657 24759 2665
intro 24760
intro 24761
gen 24762
gen 24763
gen 24764
gen 24765
mp 670 24574 24766
intro 24767
s 24584
+ 24769 0
= 24770 24584
imp 24771 95
all 24772
imp 24773 95
spec 187 632 2665
+ 24603 0
= 24776 24584
imp 24777 95
all 24778
imp 24779 95
= 24770 24603
imp 24781 95
all 24782
imp 24783 95
+ 21811 258
s 24785
+ 24786 0
+ 12513 133
= 24787 24788
imp 24789 95
all 24790
imp 24791 95
+ 24788 0
= 24793 8
imp 24794 95
all 24795
imp 24796 95
= 24787 8
imp 24798 95
all 24799
imp 24800 95
imp 24797 24801
imp 24792 24802
* 1286 133
+ 24804 575
s 24805
+ 24806 0
= 24807 20
imp 24808 95
all 24809
imp 24810 95
= 24807 8
imp 24812 95
all 24813
imp 24814 95
imp 114 24815
imp 24811 24816
all 24817
s 632
spec 131 24819 2665
spec 24818 635 24820
spec 24803 632 24821
+ 21460 626
+ 24823 0
= 24824 24603
imp 24825 95
all 24826
imp 24827 95
= 24770 24823
imp 24829 95
all 24830
imp 24831 95
+ 21811 852
= 24787 24833
imp 24834 95
all 24835
imp 24836 95
+ 24833 0
= 24838 8
imp 24839 95
all 24840
imp 24841 95
imp 24842 24801
imp 24837 24843
+ 631 624
spec 24818 24845 24820
spec 24844 635 24846
+ 21460 624
+ 24848 0
= 24849 24823
imp 24850 95
all 24851
imp 24852 95
= 24770 24848
imp 24854 95
all 24855
imp 24856 95
+ 21811 626
= 24787 24858
imp 24859 95
all 24860
imp 24861 95
+ 24858 0
= 24863 8
imp 24864 95
all 24865
imp 24866 95
imp 24867 24801
imp 24862 24868
+ 631 362
spec 24818 24870 24820
spec 24869 24845 24871
= 24819 24870
= 24769 0
imp 24874 24801
spec 116 24819 2665
spec 24875 24870 24876
= 0 24848
addS 631 118
law 24879
refl 24870
law 24881
subst 24878 24870 24819 24880 24882
mp 24873 24877 24883
mp 24857 24872 24884
+ 21460 0
= 24886 21460
imp 24887 95
all 24888
imp 24889 95
+ 21811 0
= 24891 21811
imp 24892 95
all 24893
imp 24894 95
+ 21811 8
= 24863 24896
imp 24897 95
all 24898
imp 24899 95
imp 11736 24900
imp 24895 24901
+ 24804 0
= 24903 24804
imp 24904 95
all 24905
imp 24906 95
+ 24804 20
+ 24908 0
+ 24804 8
= 24909 24910
imp 24911 95
all 24912
imp 24913 95
imp 114 24914
imp 24907 24915
all 24916
+ 22863 0
= 24918 118
imp 24919 95
all 24920
imp 24921 95
+ 22863 20
+ 24923 0
= 24924 141
imp 24925 95
all 24926
imp 24927 95
imp 114 24928
imp 24922 24929
all 24930
all 24931
spec 150 631 2665
spec 24932 631 24933
spec 24917 362 24934
spec 24902 624 24935
spec 98 631 2665
mp 24890 24936 24937
mp 630 24938 2665
mp 24853 24885 24939
mp 24832 24847 24940
+ 994 0
= 24942 24603
imp 24943 95
all 24944
imp 24945 95
= 24824 994
imp 24947 95
all 24948
imp 24949 95
= 24838 12513
imp 24951 95
all 24952
imp 24953 95
= 12514 8
imp 24955 95
all 24956
imp 24957 95
imp 24958 24842
imp 24954 24959
+ 24804 1286
+ 24961 0
= 24962 20
imp 24963 95
all 24964
imp 24965 95
= 24962 8
imp 24967 95
all 24968
imp 24969 95
imp 114 24970
imp 24966 24971
all 24972
spec 131 24845 2665
spec 24973 634 24974
spec 24960 635 24975
* 626 174
+ 24977 0
= 24978 994
imp 24979 95
all 24980
imp 24981 95
= 24824 24977
imp 24983 95
all 24984
imp 24985 95
* 852 362
= 24838 24987
imp 24988 95
all 24989
imp 24990 95
+ 24987 0
= 24992 8
imp 24993 95
all 24994
imp 24995 95
imp 24996 24842
imp 24991 24997
* 624 9
spec 24973 24999 24974
spec 24998 634 25000
= 24845 24999
= 24823 0
imp 25003 24842
spec 116 24845 2665
spec 25004 24999 25005
= 0 24977
mulS 624 8
law 25008
refl 24999
law 25010
subst 25007 24999 24845 25009 25011
mp 25002 25006 25012
mp 24986 25001 25013
= 24992 1214
imp 25015 95
all 25016
imp 25017 95
imp 11708 25018
imp 21810 25019
= 2431 1286
imp 25021 95
all 25022
imp 25023 95
= 5172 2026
imp 25025 95
all 25026
imp 25027 95
imp 114 25028
imp 25024 25029
all 25030
spec 5194 624 5195
spec 25031 9 25032
spec 25020 0 25033
mp 21806 25034 21844
mp 192 25035 2665
mp 24982 25014 25036
mp 24950 24976 25037
= 635 635
spec 24944 20 2665
mp 25039 25040 24709
intro 25041
mp 24946 25038 25042
mp 24828 24941 25043
mp 24784 24822 25044
= 635 632
= 24603 0
imp 25047 24797
spec 116 635 2665
spec 25048 632 25049
= 0 24584
refl 632
law 25052
subst 25051 632 258 2665 25053
subst 25047 258 632 25054 2665
mp 25046 25050 25055
mp 24780 25045 25056
mp 24774 24775 25057
intro 25058
mp 192 25059 12553
intro 25060
dne 25061
intro 25062
intro 25063
intro 25064
gen 25065
gen 25066
gen 25067
gen 25068
gen 25069
gen 25070
mp 645 24768 25071
intro 25072
imp 11836 95
spec 216 0 2665
spec 215 8 25075
imp 351 343
spec 212 8 2665
spec 25077 0 25078
mp 206 25079 2665
mp 210 25076 25080
subst 11836 0 8 2665 11838
mp 110 19999 25082
mp 114 2665 25083
intro 25084
mp 25074 25081 25085
intro 25086
gen 25087
gen 25088
mp 623 25073 25089
intro 25090
+ 8 249
= 25092 133
spec 23972 249 2665
* 8 491
+ 20 25095
= 25096 0
spec 9053 249 9054
subst 25097 250 133 24549 25098
mp 25093 25094 25099
intro 25100
mp 23974 2665 25101
intro 25102
gen 25103
mp 253 24544 25104
intro 25105
dne 25106
intro 25107
gen 25108
gen 25109
gen 25110
gen 25111
mp 620 25091 25112
intro 25113
s 11621
* 25115 0
* 23814 20
s 25117
= 25116 25118
imp 25119 95
all 25120
imp 25121 95
imp 1941 25122
all 25123
imp 25124 95
all 25125
imp 210 431
imp 308 25127
all 25128
* 9 575
s 25130
* 25131 0
* 22461 20
s 25133
= 25132 25134
imp 25135 95
all 25136
imp 25137 95
imp 486 25138
all 25139
imp 25140 95
all 25141
imp 25142 95
imp 25129 25143
imp 423 25144
spec 505 20 2665
spec 25145 8 25146
mp 556 25147 2665
mp 563 25148 2665
+ 23819 118
= 8 25150
imp 25151 95
all 25152
imp 25153 95
imp 25154 95
imp 24407 25155
imp 25156 95
imp 762 23481
imp 746 25158
all 25159
all 25160
imp 25161 95
imp 25157 25162
imp 25163 95
imp 25164 95
all 25165
imp 25166 95
s 24546
* 490 258
+ 25169 20
* 25168 25170
+ 258 25171
= 25172 525
imp 25173 95
all 25174
imp 25175 95
imp 25176 95
imp 523 25177
imp 25178 95
* 23845 118
s 25180
* 23844 582
+ 25182 133
* 25181 25183
+ 582 25184
= 25185 584
imp 25186 95
all 25187
imp 25188 95
imp 25189 95
imp 581 25190
imp 25191 95
imp 591 25192
imp 574 25193
all 25194
all 25195
imp 25196 95
imp 25179 25197
imp 25198 95
s 381
* 243 133
+ 25201 8
* 25200 25202
+ 133 25203
spec 25165 25204 2665
= 28 490
imp 25206 95
all 25207
imp 25208 95
imp 127 22691
spec 181 8 2665
spec 25210 243 25211
= 134 490
imp 25213 95
all 25214
imp 25215 95
= 28 133
imp 25217 95
all 25218
imp 25219 95
imp 9387 127
imp 11534 25221
= 134 20
imp 25223 95
all 25224
imp 25225 95
imp 114 698
imp 25226 25227
all 25228
spec 131 8 2665
spec 25229 118 25230
spec 25222 243 25231
mp 25220 25232 2665
+ 9943 0
= 25234 490
imp 25235 95
all 25236
imp 25237 95
= 134 9943
imp 25239 95
all 25240
imp 25241 95
= 9383 6405
imp 25243 95
all 25244
imp 25245 95
+ 6405 0
= 25247 8
imp 25248 95
all 25249
imp 25250 95
imp 25251 9387
imp 25246 25252
spec 20078 19011 20079
spec 25253 243 25254
= 118 19011
spec 20083 19011 20084
= 0 9943
refl 19011
law 25259
subst 25258 19011 118 19018 25260
mp 25256 25257 25261
mp 25242 25255 25262
= 25247 631
imp 25264 95
all 25265
imp 25266 95
imp 9387 25267
imp 11486 25268
= 295 626
imp 25270 95
all 25271
imp 25272 95
+ 10053 0
= 25274 994
imp 25275 95
all 25276
imp 25277 95
imp 114 25278
imp 25273 25279
all 25280
= 25274 154
imp 25282 95
all 25283
imp 25284 95
imp 114 25285
imp 556 25286
all 25287
all 25288
spec 163 57 2665
spec 25289 174 25290
spec 25281 118 25291
spec 25269 118 25292
spec 299 20 2665
mp 11482 25293 25294
mp 9377 25295 9429
mp 25238 25263 25296
mp 25216 25233 25297
mp 25209 25212 25298
mp 523 2665 25299
* 0 25202
+ 25301 133
* 25302 244
+ 25303 8
= 25204 25304
spec 25174 25302 2665
s 533
* 25307 25170
+ 258 25308
* 0 25170
+ 25310 258
* 25311 491
+ 25312 20
= 25309 25313
s 24408
* 23813 575
+ 25316 8
* 25315 25317
+ 575 25318
* 0 25317
+ 25320 575
* 25321 23814
+ 25322 8
= 25319 25323
all 25324
s 24431
* 23844 20
+ 25327 8
* 25326 25328
+ 20 25329
* 0 25328
+ 25331 20
* 25332 23845
+ 25333 8
= 25330 25334
all 25335
all 25336
spec 518 243 2665
spec 25337 133 25338
spec 25325 8 25339
spec 25314 0 25340
mp 25305 25306 25341
intro 25342
mp 25176 25300 25343
intro 25344
mp 25179 2665 25345
= 24486 25184
imp 25347 95
all 25348
imp 25349 95
* 23025 0
= 25351 8
imp 25352 95
all 25353
imp 25354 95
+ 753 8
= 25356 23062
imp 25357 95
all 25358
imp 25359 95
imp 25360 95
imp 23061 25361
imp 25362 95
imp 25355 25363
imp 23069 25364
+ 25316 118
* 25118 25366
= 175 23071
imp 25368 95
all 25369
imp 25370 95
+ 23076 20
= 786 25372
imp 25373 95
all 25374
imp 25375 95
imp 25376 95
imp 25371 25377
imp 25378 95
* 23071 0
= 25380 8
imp 25381 95
all 25382
imp 25383 95
= 10493 25372
imp 25385 95
all 25386
imp 25387 95
imp 25388 95
imp 25371 25389
imp 25390 95
imp 25384 25391
imp 25379 25392
all 25393
= 175 23585
imp 25395 95
all 25396
imp 25397 95
+ 23590 20
= 2061 25399
imp 25400 95
all 25401
imp 25402 95
imp 25403 95
imp 25398 25404
imp 25405 95
* 23585 0
= 25407 8
imp 25408 95
all 25409
imp 25410 95
+ 2061 8
= 25412 25399
imp 25413 95
all 25414
imp 25415 95
imp 25416 95
imp 25398 25417
imp 25418 95
imp 25411 25419
imp 25406 25420
all 25421
all 25422
= 2276 525
imp 25424 95
all 25425
imp 25426 95
imp 25427 95
imp 523 25428
imp 25429 95
+ 2276 8
= 25431 525
imp 25432 95
all 25433
imp 25434 95
imp 25435 95
imp 523 25436
imp 25437 95
imp 537 25438
imp 25430 25439
all 25440
all 25441
all 25442
spec 551 575 2665
spec 25443 258 25444
spec 25423 8 25445
spec 25394 0 25446
spec 25365 25367 25447
mp 591 25448 2665
= 24486 25181
imp 25450 95
all 25451
imp 25452 95
* 852 582
s 25454
* 25455 133
s 25456
= 25351 25457
imp 25458 95
all 25459
imp 25460 95
* 25457 8
= 25351 25462
imp 25463 95
all 25464
imp 25465 95
imp 25461 25466
= 25380 20
imp 25468 95
all 25469
imp 25470 95
= 25380 75
imp 25472 95
all 25473
imp 25474 95
imp 25471 25475
all 25476
spec 328 25115 2665
spec 25477 25118 25478
spec 25467 25366 25479
* 9 582
s 25481
* 25482 0
= 25483 25457
imp 25484 95
all 25485
imp 25486 95
imp 11069 25487
spec 25488 8 2665
mp 574 25489 2665
mp 25453 25480 25490
mp 25350 25449 25491
intro 25492
intro 25493
gen 25494
gen 25495
mp 25196 25346 25496
intro 25497
mp 25199 25205 25498
intro 25499
mp 25167 2665 25500
intro 25501
gen 25502
mp 25126 25149 25503
intro 25504
dne 25505
intro 25506
intro 25507
intro 25508
gen 25509
gen 25510
gen 25511
gen 25512
mp 615 25114 25513
intro 25514
mp 523 2665 2665
intro 25516
intro 25517
mp 531 2665 25518
intro 25519
dne 25520
mp 523 2665 25521
mp 529 2665 2665
intro 25523
intro 25524
mp 531 2665 25525
intro 25526
dne 25527
+ 575 20
= 25529 25150
imp 25530 95
all 25531
imp 25532 95
= 24408 20
imp 25534 95
all 25535
+ 582 118
+ 23850 133
= 25537 25538
imp 25539 95
all 25540
imp 25541 95
* 11 23814
+ 25543 118
= 25529 25544
spec 25540 11 2665
* 21 23845
+ 25547 133
= 19151 25548
* 8 23814
+ 25550 118
= 0 582
refl 575
law 25553
subst 25552 575 25551 2665 25554
* 20 23845
+ 25556 133
+ 25557 0
= 25558 25548
* 23845 8
= 0 25560
refl 24408
law 25562
subst 25561 24408 20 2665 25563
subst 1865 20 24408 25564 11878
+ 25557 25560
= 25566 0
* 0 12135
* 8 12135
+ 259 118
+ 25569 25570
+ 8 25571
+ 10026 25572
+ 25568 25573
+ 0 25574
= 0 25548
= 25548 0
+ 25569 259
+ 8 25578
+ 10026 25579
+ 25568 25580
+ 0 25581
+ 25582 118
* 258 575
* 8 25584
* 20 25584
+ 25586 13810
+ 20 25587
+ 900 25588
+ 25585 25589
+ 8 25590
+ 25591 133
= 25592 0
+ 25581 118
+ 0 25594
+ 25590 133
+ 8 25596
= 25597 11
= 25596 0
+ 25580 118
+ 25568 25600
+ 25589 133
+ 25585 25602
+ 25585 0
= 25603 25604
= 25602 0
+ 25579 118
+ 10026 25607
+ 25588 133
+ 900 25609
= 25610 20088
= 25609 0
+ 25578 118
+ 8 25613
+ 25587 133
+ 20 25615
= 25616 28
+ 25587 0
+ 13810 0
+ 25586 25619
= 25618 25620
* 575 582
* 118 25622
+ 25623 8
+ 25624 0
+ 25623 11
= 25625 25626
all 25627
spec 26 25569 2665
spec 25628 259 25629
spec 25621 118 25630
refl 25614
law 25632
subst 25617 25613 25571 25631 25633
+ 25588 0
+ 20 25618
= 25635 25636
spec 9886 25578 9887
spec 25637 118 25638
subst 25612 25614 25572 25634 25639
refl 25608
law 25641
subst 25611 25607 25572 25640 25642
+ 25589 0
+ 900 25635
= 25644 25645
+ 20054 8
+ 25647 0
+ 20054 11
= 25648 25649
all 25650
spec 26 10026 2665
spec 25651 25579 25652
spec 25646 118 25653
subst 25606 25608 25573 25643 25654
refl 25601
law 25656
subst 25605 25600 25573 25655 25657
+ 25590 0
+ 25585 25644
= 25659 25660
* 20 25622
+ 25662 8
+ 25663 0
+ 25662 11
= 25664 25665
all 25666
spec 26 25568 2665
spec 25667 25580 25668
spec 25661 118 25669
subst 25599 25601 25574 25658 25670
refl 25595
law 25672
subst 25598 25594 25574 25671 25673
+ 25591 0
+ 8 25659
= 25675 25676
spec 25 25581 18766
spec 25677 118 25678
subst 25593 25595 25575 25674 25679
= 25548 11662
= 25547 0
+ 12135 258
+ 57 25683
* 16 25684
+ 25584 575
+ 57 25686
* 18824 25687
= 25688 0
+ 25568 10026
+ 0 25690
+ 25691 25579
+ 25585 900
+ 8 25693
+ 25694 25588
= 25695 0
+ 25690 25579
+ 0 25697
+ 25693 25588
+ 8 25699
= 25700 11
+ 25693 0
+ 25585 20088
= 25702 25703
spec 25667 10026 25668
spec 25704 25579 25705
refl 25698
law 25707
subst 25701 25697 25581 25706 25708
+ 25694 0
+ 8 25702
= 25710 25711
spec 25 25690 18766
spec 25712 25579 25713
subst 25696 25698 25582 25709 25714
* 0 25684
* 8 25684
+ 25716 25717
* 8 25687
* 20 25687
+ 25719 25720
= 25721 0
+ 25691 25717
+ 25694 25720
= 25724 25710
= 25720 0
* 8 25683
+ 9056 25727
* 20 25686
+ 9058 25729
= 25730 0
+ 8 25727
+ 20 25729
= 25733 28
+ 25584 0
* 20 25735
+ 25586 76
= 25736 25737
spec 9080 12135 9081
spec 25738 258 25739
refl 25732
law 25741
subst 25734 25727 25578 25740 25742
+ 0 25729
= 25730 25744
refl 25728
law 25746
subst 25745 9056 8 9069 25747
subst 25731 25732 25579 25743 25748
spec 9076 25683 9082
subst 25726 25728 25579 25749 25750
refl 25723
law 25752
subst 25725 25717 25579 25751 25753
+ 0 25720
= 25721 25755
= 25719 0
* 0 25683
+ 58 25758
* 8 25686
+ 9056 25760
= 25761 0
+ 0 25758
+ 8 25760
= 25764 11
* 8 25735
+ 25585 65
= 25766 25767
spec 80 0 2665
spec 79 12135 25769
spec 25768 258 25770
refl 25763
law 25772
subst 25765 25758 25690 25771 25773
+ 0 25760
= 25761 25775
spec 59 0 2665
refl 25759
law 25778
subst 25776 58 0 25777 25779
subst 25762 25763 25691 25774 25780
= 9049 9057
spec 79 57 25769
spec 25782 25683 25783
subst 25757 25759 25691 25781 25784
refl 25718
law 25786
subst 25756 25716 25691 25785 25787
subst 25722 25723 25692 25754 25788
* 18824 0
+ 65 76
= 25790 25791
spec 86 0 2665
spec 85 8 25793
spec 25792 25684 25794
subst 25689 25718 25692 25789 25795
subst 25689 25692 25582 25715 25796
* 16 23814
* 18824 23845
= 25799 25790
= 23845 0
+ 25683 57
+ 25686 57
= 25803 0
+ 12135 19379
+ 25584 295
+ 57 25735
= 25806 25807
+ 25622 11
+ 25622 0
+ 8 25810
= 25809 25811
all 25812
spec 37 12135 2665
spec 25813 57 25814
spec 25808 258 25815
+ 12135 19402
+ 575 57
+ 25584 25818
= 25819 25735
= 6414 8882
spec 18 258 2665
spec 25821 57 25822
refl 25817
law 25824
subst 25820 19402 19379 25823 25825
+ 25686 0
+ 25584 6414
= 25827 25828
+ 25622 8
+ 25830 0
= 25831 25809
all 25832
spec 26 12135 2665
spec 25833 258 25834
spec 25829 57 25835
subst 25804 25817 25805 25826 25836
subst 25804 25805 25684 25816 25837
s 25683
= 0 25803
+ 25683 1
s 25841
+ 25686 1
s 25843
= 25844 199
add0 25683
law 25846
refl 25842
law 25848
subst 25845 25841 25683 25847 25849
addS 25683 1
law 25851
subst 25804 25842 25839 25850 25852
refl 25802
law 25854
subst 25840 25802 25839 25853 25855
= 23845 199
= 23844 0
* 12432 258
* 19379 575
= 25860 0
+ 258 12135
spec 25821 12135 25822
+ 6405 12135
+ 6408 25584
+ 0 25584
= 25865 25866
refl 25864
law 25868
subst 25867 6405 258 6702 25869
* 19379 0
+ 61 11085
= 25871 25872
spec 6719 133 6720
spec 25873 258 25874
subst 25861 25864 25862 25870 25875
subst 25861 25862 25683 25863 25876
= 23844 7204
refl 23813
law 25879
subst 25878 624 12432 19419 25880
subst 25858 25859 25683 25877 25881
refl 23814
law 25883
subst 25857 23813 25683 25882 25884
subst 25801 25839 25802 25856 25885
subst 25801 25802 25684 25838 25886
refl 25798
law 25888
subst 25800 23814 25684 25887 25889
= 25547 23850
refl 25543
law 25892
subst 25891 11 16 18541 25893
subst 25682 25798 25685 25890 25894
subst 25682 25685 25582 25797 25895
refl 25544
law 25897
subst 25681 25543 25582 25896 25898
subst 25577 25583 25575 25680 25899
subst 25576 25544 25575 25900 25898
+ 25572 25691
+ 13810 133
+ 25586 25903
+ 20 25904
+ 25905 25694
= 25906 0
+ 10026 25571
+ 25568 25908
+ 0 25909
+ 8 25910
+ 900 25904
+ 25585 25912
+ 8 25913
+ 20 25914
= 25915 0
+ 8 25909
+ 0 25917
+ 20 25913
+ 8 25919
= 25920 11
= 25919 0
+ 8 25908
+ 25568 25923
+ 20 25912
+ 25585 25925
= 25926 25604
+ 20 20088
+ 900 28
= 25928 25929
spec 18534 10026 18535
spec 25930 25571 25931
refl 25924
law 25933
subst 25927 25923 25573 25932 25934
+ 20 25604
+ 25585 28
= 25936 25937
spec 18534 25568 18535
spec 25938 25908 25939
subst 25922 25924 25574 25935 25940
refl 25918
law 25942
subst 25921 25917 25574 25941 25943
spec 35 25909 18536
subst 25916 25918 25575 25944 25945
+ 25571 25691
+ 8 25947
+ 25904 25694
+ 20 25949
= 25950 28
= 25949 0
+ 10026 25570
+ 25568 25953
+ 0 25954
+ 25569 25955
+ 900 25903
+ 25585 25957
+ 8 25958
+ 25586 25959
= 25960 0
+ 25569 25954
+ 0 25962
+ 25586 25958
+ 8 25964
= 25965 11
= 25964 0
+ 25569 25953
+ 25568 25968
+ 25586 25957
+ 25585 25970
= 25971 25604
+ 25586 20088
+ 25586 0
+ 900 25974
= 25973 25975
+ 25623 0
+ 8 25977
= 25626 25978
all 25979
spec 37 25569 2665
spec 25980 10026 25981
spec 25976 25570 25982
refl 25969
law 25984
subst 25972 25968 25908 25983 25985
+ 25586 25604
+ 25585 25974
= 25987 25988
spec 25980 25568 25981
spec 25989 25953 25990
subst 25967 25969 25909 25986 25991
refl 25963
law 25993
subst 25966 25962 25909 25992 25994
+ 25586 11
+ 8 25974
= 25996 25997
spec 25980 0 25981
spec 25998 25954 25999
subst 25961 25963 25910 25995 26000
+ 25570 25691
+ 25569 26002
+ 25903 25694
+ 25586 26004
= 26005 25974
= 26004 0
+ 10026 118
+ 25568 26008
+ 0 26009
+ 259 26010
+ 900 133
+ 25585 26012
+ 8 26013
+ 13810 26014
= 26015 0
+ 259 26009
+ 0 26017
+ 13810 26013
+ 8 26019
= 26020 11
= 26019 0
+ 259 26008
+ 25568 26023
+ 13810 26012
+ 25585 26025
= 26026 25604
+ 13810 20088
+ 900 25619
= 26028 26029
+ 22084 11
+ 22084 0
+ 8 26032
= 26031 26033
all 26034
spec 37 259 2665
spec 26035 10026 26036
spec 26030 118 26037
refl 26024
law 26039
subst 26027 26023 25953 26038 26040
+ 13810 25604
+ 25585 25619
= 26042 26043
spec 26035 25568 26036
spec 26044 26008 26045
subst 26022 26024 25954 26041 26046
refl 26018
law 26048
subst 26021 26017 25954 26047 26049
+ 13810 11
+ 8 25619
= 26051 26052
spec 26035 0 26036
spec 26053 26009 26054
subst 26016 26018 25955 26050 26055
+ 118 25691
+ 259 26057
+ 133 25694
+ 13810 26059
= 26060 25619
= 26059 0
+ 118 25690
+ 0 26063
+ 133 25693
+ 8 26065
= 26066 11
= 26065 0
+ 118 10026
+ 25568 26069
+ 133 900
+ 25585 26071
= 26072 25604
spec 12459 10026 12460
refl 26070
law 26075
subst 26073 26069 26008 26074 26076
+ 133 25604
+ 25585 134
= 26078 26079
spec 18903 25568 18904
spec 26080 10026 26081
subst 26068 26070 26009 26077 26082
refl 26064
law 26084
subst 26067 26063 26009 26083 26085
spec 18844 25690 18910
subst 26062 26064 26010 26086 26087
refl 26058
law 26089
subst 26061 26057 26010 26088 26090
+ 25903 0
+ 13810 134
= 26092 26093
+ 22084 8
+ 26095 0
= 26096 26031
all 26097
spec 26 259 2665
spec 26098 118 26099
spec 26094 25691 26100
subst 26007 26058 26011 26091 26101
subst 26007 26011 25955 26056 26102
refl 26003
law 26104
subst 26006 26002 25955 26103 26105
+ 25904 0
+ 25586 26092
= 26107 26108
spec 25628 25570 25629
spec 26109 25691 26110
subst 25952 26003 25956 26106 26111
subst 25952 25956 25910 26001 26112
refl 25948
law 26114
subst 25951 25947 25910 26113 26115
+ 25905 0
+ 20 26107
= 26117 26118
spec 9886 25571 9887
spec 26119 25691 26120
subst 25907 25948 25911 26116 26121
subst 25907 25911 25575 25946 26122
+ 25572 24408
+ 25905 25560
= 26125 26117
= 25560 0
* 25684 0
* 25687 8
= 26129 0
* 25683 0
+ 61 26131
* 25686 8
+ 224 26133
= 26134 0
+ 0 26131
+ 8 26133
= 26137 11
= 26133 0
* 12135 0
+ 26140 11085
* 25584 8
+ 26142 11309
= 26143 0
+ 25568 11085
+ 25585 11309
= 26146 25604
= 20528 7204
spec 72 258 2665
spec 26148 0 26149
refl 26145
law 26151
subst 26147 11085 10026 26150 26152
+ 0 11309
= 26143 26154
= 26142 0
* 133 10026
* 258 900
= 26158 0
* 12293 258
* 259 0
* 8 11085
= 26161 26162
spec 91 133 21107
spec 26163 258 26164
* 11050 258
* 11284 575
= 26167 7204
spec 20511 0 20512
refl 26166
law 26170
subst 26168 11050 12293 26169 26171
= 0 26167
* 11309 0
* 575 65
= 26174 26175
all 26176
spec 92 133 2665
spec 26177 0 26178
spec 21121 258 26179
subst 26173 26166 26157 26180 26171
subst 26159 26166 26160 26172 26181
subst 26159 26160 25568 26165 26182
* 133 11085
* 258 11309
= 26185 11085
refl 26184
law 26187
subst 26186 11085 10026 26150 26188
* 25584 0
* 258 20528
= 26190 26191
spec 26177 258 26178
spec 26192 0 26193
subst 26156 26184 26157 26189 26194
subst 26156 26157 25568 26183 26195
refl 26141
law 26197
subst 26155 26140 25568 26196 26198
subst 26144 26145 25690 26153 26199
* 25686 0
+ 26190 20528
= 26201 26202
* 25830 0
* 25622 0
+ 26205 65
= 26204 26206
all 26207
spec 86 12135 2665
spec 26208 258 26209
spec 26203 0 26210
subst 26139 26141 25690 26200 26211
refl 26136
law 26213
subst 26138 26131 25690 26212 26214
+ 0 26133
= 26134 26216
refl 26132
law 26218
subst 26217 61 0 18695 26219
subst 26135 26136 25691 26215 26220
* 25687 0
+ 61 26201
= 26222 26223
spec 6719 25683 6720
spec 26224 0 26225
subst 26130 26132 25691 26221 26226
= 25560 70
subst 26228 23814 25684 25887 25563
subst 26127 26128 25691 26227 26229
refl 26124
law 26231
subst 26126 24408 25691 26230 26232
+ 0 25560
= 25566 26234
= 25557 0
= 25557 11662
= 25556 0
= 25556 76
refl 25550
law 26240
subst 26239 23814 25684 25887 26241
subst 26238 25717 25579 25751 26242
refl 25551
law 26244
subst 26237 25550 25579 26243 26245
subst 26236 25607 25572 25640 26246
+ 25551 24408
refl 26248
law 26249
subst 26235 25551 25572 26247 26250
subst 25567 26124 25902 26233 26251
subst 25567 25902 25575 26123 26252
subst 25567 25575 25544 25901 26253
subst 25559 24408 20 25565 26254
subst 25549 25551 575 25555 26255
mp 25545 25546 26256
intro 26257
mp 25542 2665 26258
intro 26259
gen 26260
mp 25536 2665 26261
intro 26262
dne 26263
mp 25533 2665 26264
intro 26265
gen 26266
mp 528 25528 26267
intro 26268
dne 26269
mp 542 25522 26270
intro 26271
intro 26272
intro 26273
gen 26274
gen 26275
gen 26276
gen 26277
gen 26278
mp 552 25515 26279
intro 26280
* 729 1909
+ 118 26282
= 26283 0
* 0 12030
* 0 12038
* 118 118
* 20 26287
* 0 26288
+ 20 12038
+ 8 26290
+ 26289 26291
+ 26286 26292
+ 26285 26293
+ 70 26294
* 8 1909
+ 26296 118
* 26297 624
+ 26298 20
= 0 26299
= 26299 0
+ 26289 26290
+ 26286 26302
+ 26285 26303
+ 70 26304
+ 26305 8
* 8 12048
* 8 12051
* 133 133
* 118 26309
* 8 26310
+ 118 12051
+ 26311 26312
+ 26308 26313
+ 26307 26314
+ 12078 26315
+ 26316 20
= 26317 0
+ 26304 8
+ 70 26319
+ 26315 20
+ 12078 26321
+ 12078 0
= 26322 26323
= 26321 0
+ 26303 8
+ 26285 26326
+ 26314 20
+ 26307 26328
+ 26307 0
= 26329 26330
= 26328 0
+ 26302 8
+ 26286 26333
+ 26313 20
+ 26308 26335
+ 26308 0
= 26336 26337
= 26335 0
+ 26290 8
+ 26289 26340
+ 26312 20
+ 26311 26342
+ 26311 0
= 26343 26344
= 26342 0
+ 8 12038
+ 20 26347
spec 18841 12038 18847
+ 12038 8
+ 20 26350
+ 12051 20
+ 118 26352
= 26353 119
+ 0 12051
= 12056 26355
spec 18 12038 2665
spec 26356 8 26357
refl 26351
law 26359
subst 26354 26350 26347 26358 26360
+ 26312 0
+ 118 12056
= 26362 26363
spec 18951 12038 18952
spec 26364 8 26365
subst 26346 26351 26348 26361 26366
subst 26346 26348 26291 26349 26367
refl 26341
law 26369
subst 26345 26340 26291 26368 26370
+ 26313 0
+ 26311 26362
= 26372 26373
* 133 5123
* 20 26375
+ 26376 8
+ 26377 0
+ 26376 11
= 26378 26379
all 26380
spec 26 26289 2665
spec 26381 26290 26382
spec 26374 8 26383
subst 26339 26341 26292 26371 26384
refl 26334
law 26386
subst 26338 26333 26292 26385 26387
+ 26314 0
+ 26308 26372
= 26389 26390
* 20 12135
+ 26392 8
+ 26393 0
+ 26392 11
= 26394 26395
all 26396
spec 26 26286 2665
spec 26397 26302 26398
spec 26391 8 26399
subst 26332 26334 26293 26388 26400
refl 26327
law 26402
subst 26331 26326 26293 26401 26403
+ 26315 0
+ 26307 26389
= 26405 26406
* 20 860
+ 26408 8
+ 26409 0
+ 26408 11
= 26410 26411
all 26412
spec 26 26285 2665
spec 26413 26303 26414
spec 26407 8 26415
subst 26325 26327 26294 26404 26416
refl 26320
law 26418
subst 26324 26319 26294 26417 26419
+ 26316 0
+ 12078 26405
= 26421 26422
+ 26350 0
+ 12038 11
= 26424 26425
all 26426
spec 26 70 2665
spec 26427 26304 26428
spec 26423 8 26429
subst 26318 26320 26295 26420 26430
= 26299 45
= 26298 0
+ 26286 20
+ 70 26434
* 26435 12430
+ 26308 118
+ 12078 26437
* 26438 12432
= 26439 0
+ 70 26285
+ 26441 26303
+ 12078 26307
+ 26443 0
+ 12078 26330
= 26444 26445
spec 26427 26285 26428
spec 26446 26303 26447
* 70 12430
* 26434 12430
+ 26449 26450
* 12078 12432
* 26437 12432
+ 26452 26453
= 26454 0
+ 26441 26450
+ 26443 26453
= 26457 26444
= 26453 0
+ 26286 26289
+ 26460 26290
+ 26308 26311
+ 26462 0
+ 26308 26344
= 26463 26464
spec 26397 26289 26398
spec 26465 26290 26466
* 26286 12430
* 20 12430
+ 26468 26469
* 26308 12432
* 118 12432
+ 26471 26472
= 26473 0
+ 26460 26469
+ 26462 26472
= 26476 26463
= 26472 0
+ 9058 12038
+ 19383 12051
= 26480 26355
refl 26479
law 26482
subst 26481 9058 20 19387 26483
spec 19393 118 19394
subst 26478 26479 26290 26484 26485
refl 26475
law 26487
subst 26477 26469 26290 26486 26488
+ 0 26472
= 26473 26490
= 26471 0
* 26286 57
* 26286 118
+ 26493 26494
* 26308 57
* 26308 133
+ 26496 26497
= 26498 0
+ 26286 26494
+ 26308 26497
= 26501 26337
= 26497 0
* 12038 118
* 0 26504
* 12051 133
* 8 26506
= 26507 65
* 12051 0
* 118 11050
= 26509 26510
all 21118
spec 92 20 2665
spec 26512 118 26513
spec 26511 118 26514
refl 26505
law 26516
subst 26508 26504 26288 26515 26517
* 26308 0
* 8 26509
= 26519 26520
spec 91 12038 21107
spec 26521 118 26522
subst 26503 26505 26289 26518 26523
refl 26500
law 26525
subst 26502 26494 26289 26524 26526
+ 0 26497
= 26498 26528
spec 59 26286 2665
refl 26495
law 26531
subst 26529 26493 26286 26530 26532
subst 26499 26500 26460 26527 26533
* 26308 295
+ 26496 26519
= 26535 26536
* 26392 11
* 26392 8
* 26392 0
+ 26539 26540
= 26538 26541
all 26542
spec 80 26286 2665
spec 26543 57 26544
spec 26537 118 26545
subst 26492 26495 26460 26534 26546
refl 26470
law 26548
subst 26491 26468 26460 26547 26549
subst 26474 26475 26461 26489 26550
* 26437 0
+ 26519 317
= 26552 26553
* 26393 0
+ 26540 65
= 26555 26556
all 26557
spec 86 26286 2665
spec 26558 20 26559
spec 26554 12430 26560
subst 26459 26470 26461 26551 26561
subst 26459 26461 26303 26467 26562
refl 26456
law 26564
subst 26458 26450 26303 26563 26565
+ 0 26453
= 26454 26567
= 26452 0
* 70 57
* 70 118
+ 26570 26571
* 12078 57
* 12078 133
+ 26573 26574
= 26575 0
+ 70 26571
+ 12078 26574
= 26578 26323
* 12078 0
* 8 76
= 26580 26581
spec 91 8 21107
spec 26582 118 26583
refl 26577
law 26585
subst 26579 26571 26285 26584 26586
+ 0 26574
= 26575 26588
spec 59 70 2665
refl 26572
law 26591
subst 26589 26570 70 26590 26592
subst 26576 26577 26441 26587 26593
* 12078 295
+ 26573 26580
= 26595 26596
* 12038 11
* 12038 8
* 12038 0
+ 26599 26600
= 26598 26601
all 26602
spec 80 70 2665
spec 26603 57 26604
spec 26597 118 26605
subst 26569 26572 26441 26594 26606
refl 26451
law 26608
subst 26568 26449 26441 26607 26609
subst 26455 26456 26442 26566 26610
* 26438 0
+ 26580 26552
= 26612 26613
* 26350 0
+ 26600 65
= 26615 26616
all 26617
spec 86 70 2665
spec 26618 26434 26619
spec 26614 12430 26620
subst 26440 26451 26442 26611 26621
subst 26440 26442 26305 26448 26622
* 26435 362
* 26438 624
= 26625 26612
refl 26624
law 26627
subst 26626 362 12430 12481 26628
* 0 624
= 26298 26630
= 26297 0
+ 70 26286
+ 26633 20
+ 12078 26308
+ 26635 0
+ 12078 26337
= 26636 26637
spec 26427 26286 26428
spec 26638 20 26639
= 26297 19151
= 26296 0
* 0 26347
* 8 28
+ 12078 65
= 26644 26645
spec 79 8 25769
spec 26646 12038 26647
= 26296 65
= 1909 0
= 1909 45
spec 12294 20 12295
refl 508
law 26653
subst 26651 412 12038 26652 26654
subst 26650 26350 26347 26358 26655
refl 511
law 26657
subst 26649 508 26347 26656 26658
subst 26642 26643 26633 26648 26659
refl 512
law 26661
subst 26641 511 26633 26660 26662
subst 26632 26634 26435 26640 26663
refl 513
law 26665
subst 26631 512 26435 26664 26666
subst 26433 26624 26436 26629 26667
subst 26433 26436 26305 26623 26668
refl 514
law 26670
subst 26432 513 26305 26669 26671
subst 26301 26306 26295 26431 26672
subst 26300 514 26295 26673 26671
+ 26289 26347
+ 26286 26675
+ 26285 26676
+ 70 26677
+ 20 26678
+ 20 12051
+ 26311 26680
+ 26308 26681
+ 26307 26682
+ 12078 26683
+ 118 26684
= 26685 0
+ 20 26677
+ 70 26687
+ 118 26683
+ 12078 26689
= 26690 26323
= 26689 0
+ 20 26676
+ 26285 26693
+ 118 26682
+ 26307 26695
= 26696 26330
= 26695 0
+ 20 26675
+ 26286 26699
+ 118 26681
+ 26308 26701
= 26702 26337
= 26701 0
+ 26289 26348
+ 118 26680
+ 26311 26706
= 26707 26344
refl 26705
law 26709
subst 26708 26348 26291 26349 26710
+ 118 26344
+ 26311 119
= 26712 26713
spec 18845 26289 18846
spec 26714 26347 26715
subst 26704 26705 26292 26711 26716
refl 26700
law 26718
subst 26703 26699 26292 26717 26719
+ 118 26337
+ 26308 119
= 26721 26722
spec 18845 26286 18846
spec 26723 26675 26724
subst 26698 26700 26293 26720 26725
refl 26694
law 26727
subst 26697 26693 26293 26726 26728
+ 118 26330
+ 26307 119
= 26730 26731
spec 18845 26285 18846
spec 26732 26676 26733
subst 26692 26694 26294 26729 26734
refl 26688
law 26736
subst 26691 26687 26294 26735 26737
+ 118 26323
+ 12078 119
= 26739 26740
spec 18845 70 18846
spec 26741 26677 26742
subst 26686 26688 26295 26738 26743
= 26283 119
= 26282 0
+ 0 1021
+ 57 26747
* 26748 26347
+ 8 9326
+ 57 26750
* 26751 26680
= 26752 0
+ 26285 26460
+ 70 26754
+ 26347 26755
+ 26307 26462
+ 12078 26757
+ 26680 26758
= 26759 0
+ 26289 12038
+ 26286 26761
+ 26285 26762
+ 70 26763
+ 8 26764
+ 26311 12051
+ 26308 26766
+ 26307 26767
+ 12078 26768
+ 20 26769
= 26770 0
+ 8 26763
+ 70 26772
+ 20 26768
+ 12078 26774
= 26775 26323
= 26774 0
+ 8 26762
+ 26285 26778
+ 20 26767
+ 26307 26780
= 26781 26330
= 26780 0
+ 8 26761
+ 26286 26784
+ 20 26766
+ 26308 26786
= 26787 26337
+ 20 26344
+ 26311 28
= 26789 26790
spec 18534 26289 18535
spec 26791 12038 26792
refl 26785
law 26794
subst 26788 26784 26675 26793 26795
+ 20 26337
+ 26308 28
= 26797 26798
spec 18534 26286 18535
spec 26799 26761 26800
subst 26783 26785 26676 26796 26801
refl 26779
law 26803
subst 26782 26778 26676 26802 26804
+ 20 26330
+ 26307 28
= 26806 26807
spec 18534 26285 18535
spec 26808 26762 26809
subst 26777 26779 26677 26805 26810
refl 26773
law 26812
subst 26776 26772 26677 26811 26813
+ 20 26323
+ 12078 28
= 26815 26816
spec 18534 70 18535
spec 26817 26763 26818
subst 26771 26773 26678 26814 26819
+ 12038 26755
+ 8 26821
+ 12051 26758
+ 20 26823
= 26824 28
= 26823 0
+ 12038 26754
+ 70 26827
+ 12051 26757
+ 12078 26829
= 26830 26323
= 26829 0
+ 12038 26460
+ 26285 26833
+ 12051 26462
+ 26307 26835
= 26836 26330
= 26835 0
+ 12038 26289
+ 26286 26839
+ 12051 26311
+ 26308 26841
= 26842 26337
spec 26356 26289 26357
refl 26840
law 26845
subst 26843 26839 26761 26844 26846
+ 12051 26337
+ 26308 12056
= 26848 26849
+ 12135 11
+ 8 12136
= 26851 26852
all 26853
spec 37 12038 2665
spec 26854 26286 26855
spec 26850 26289 26856
subst 26838 26840 26762 26847 26857
refl 26834
law 26859
subst 26837 26833 26762 26858 26860
+ 12051 26330
+ 26307 12056
= 26862 26863
spec 26854 26285 26855
spec 26864 26460 26865
subst 26832 26834 26763 26861 26866
refl 26828
law 26868
subst 26831 26827 26763 26867 26869
+ 12051 26323
+ 12078 12056
= 26871 26872
spec 26854 70 26855
spec 26873 26754 26874
subst 26826 26828 26764 26870 26875
refl 26822
law 26877
subst 26825 26821 26764 26876 26878
+ 26680 0
+ 20 12056
= 26880 26881
spec 9886 12038 9887
spec 26882 26755 26883
subst 26760 26822 26765 26879 26884
subst 26760 26765 26678 26820 26885
* 57 26347
* 26747 26347
+ 26887 26888
* 57 26680
* 26750 26680
+ 26890 26891
= 26892 0
+ 26347 26888
+ 26680 26891
= 26895 26880
= 26891 0
+ 26285 26289
+ 26633 26898
+ 26307 26311
+ 26635 26900
= 26901 0
+ 26286 26898
+ 70 26903
+ 26308 26900
+ 12078 26905
= 26906 26323
+ 26308 26330
+ 26307 26337
= 26908 26909
+ 26392 0
+ 8 26911
= 26395 26912
all 26913
spec 37 26286 2665
spec 26914 26285 26915
spec 26910 26289 26916
refl 26904
law 26918
subst 26907 26903 26754 26917 26919
spec 26638 26898 26639
subst 26902 26904 26755 26920 26921
* 1021 26347
+ 26643 26923
* 8 26680
* 9326 26680
+ 26925 26926
= 26927 0
+ 26633 26923
+ 26635 26926
= 26930 26636
= 26926 0
* 1021 8
* 1021 12038
+ 26933 26934
* 9326 20
* 9326 12051
+ 26936 26937
= 26938 0
+ 26285 26934
+ 26307 26937
= 26941 26330
= 26937 0
* 118 12038
* 0 26944
* 133 12051
* 8 26946
= 26947 65
= 26946 0
* 412 118
* 1908 133
= 26951 12293
refl 26950
law 26953
subst 26952 412 12038 26652 26954
= 0 26951
* 1908 0
* 133 317
= 26957 26958
spec 21122 20 21123
spec 26959 118 26960
subst 26956 26950 26944 26961 26954
subst 26949 26950 26504 26955 26962
subst 26949 26504 26288 26515 26963
refl 26945
law 26965
subst 26948 26944 26288 26964 26966
spec 21106 12038 21108
subst 26943 26945 26289 26967 26968
refl 26940
law 26970
subst 26942 26934 26289 26969 26971
+ 0 26937
= 26938 26973
= 26936 0
* 0 154
* 8 152
= 26977 65
refl 26976
law 26979
subst 26978 154 12030 12296 26980
spec 21106 8 21108
subst 26975 26976 26285 26981 26982
refl 26935
law 26984
subst 26974 26933 26285 26983 26985
subst 26939 26940 26898 26972 26986
* 9326 28
+ 26936 21104
= 26988 26989
* 9339 11
* 9339 8
* 9339 0
+ 26992 26993
= 26991 26994
all 26995
spec 80 1021 2665
spec 26996 8 26997
spec 26990 12038 26998
subst 26932 26935 26898 26987 26999
refl 26929
law 27001
subst 26931 26923 26898 27000 27002
+ 0 26926
= 26927 27004
refl 26924
law 27006
subst 27005 26643 26633 26648 27007
subst 26928 26929 26899 27003 27008
* 26750 0
+ 65 21104
= 27010 27011
spec 85 1021 25793
spec 27012 26347 27013
subst 26897 26924 26899 27009 27014
subst 26897 26899 26755 26922 27015
refl 26894
law 27017
subst 26896 26888 26755 27016 27018
+ 0 26891
= 26892 27020
= 26890 0
+ 224 18437
* 57 12051
+ 10053 27024
= 27025 0
+ 8 18437
+ 20 27024
= 27028 28
spec 62 12038 2665
refl 27027
law 27031
subst 27029 18437 12038 27030 27032
+ 0 27024
= 27025 27034
refl 27023
law 27036
subst 27035 224 8 10067 27037
subst 27026 27027 26347 27033 27038
spec 10240 12038 10241
subst 27022 27023 26347 27039 27040
refl 26889
law 27042
subst 27021 26887 26347 27041 27043
subst 26893 26894 26756 27019 27044
* 26751 0
+ 61 27010
= 27046 27047
spec 6719 26747 6720
spec 27048 26347 27049
subst 26753 26889 26756 27045 27050
subst 26753 26756 26678 26886 27051
* 26748 508
* 26751 1909
= 27054 27046
refl 27053
law 27056
subst 27055 508 26347 26656 27057
* 0 1909
= 26282 27059
= 729 0
+ 26747 57
+ 26750 57
= 27063 0
+ 57 1021
+ 0 27065
spec 18670 1021 18672
+ 1021 57
+ 0 27068
+ 9326 57
+ 8 27070
= 27071 11
+ 0 9326
= 9327 27073
spec 18 1021 2665
spec 27074 57 27075
refl 27069
law 27077
subst 27072 27068 27065 27076 27078
+ 26750 0
+ 8 9327
= 27080 27081
spec 25 1021 18766
spec 27082 57 27083
subst 27064 27069 27066 27079 27084
subst 27064 27066 26748 27067 27085
s 26747
= 0 27063
+ 26747 1
s 27089
+ 26750 1
s 27091
= 27092 199
add0 26747
law 27094
refl 27090
law 27096
subst 27093 27089 26747 27095 27097
addS 26747 1
law 27099
subst 27064 27090 27087 27098 27100
refl 27062
law 27102
subst 27088 27062 27087 27101 27103
= 729 199
= 631 0
* 12430 0
* 12432 8
= 27108 0
+ 61 317
+ 224 1918
= 27111 0
+ 0 317
+ 8 1918
= 27114 11
refl 27113
law 27116
subst 27115 317 1021 21111 27117
+ 0 1918
= 27111 27119
refl 27110
law 27121
subst 27120 61 0 18695 27122
subst 27112 27113 26747 27118 27123
spec 12452 0 12453
subst 27109 27110 26747 27124 27125
= 631 70
refl 367
law 27128
subst 27127 362 12430 12481 27129
subst 27106 27107 26747 27126 27130
refl 507
law 27132
subst 27105 367 26747 27131 27133
subst 27061 27087 27062 27104 27134
subst 27061 27062 26748 27086 27135
refl 509
law 27137
subst 27060 507 26748 27136 27138
subst 26746 27053 26749 27058 27139
subst 26746 26749 26678 27052 27140
refl 510
law 27142
subst 26745 509 26678 27141 27143
subst 26284 26679 26295 26744 27144
subst 26284 26295 514 26674 27145
gen 27146
gen 27147
gen 27148
gen 27149
mp 519 26281 27150
intro 27151
imp 486 25122
all 27153
imp 27154 95
all 27155
imp 27156 95
imp 210 27157
all 27158
spec 27158 0 2665
spec 98 0 2665
mp 98 27160 27161
intro 27162
imp 366 25122
all 27164
imp 27165 95
all 27166
imp 27167 95
imp 442 27168
imp 27158 27169
all 27170
= 10 1
imp 27172 95
all 27173
imp 27174 95
imp 27175 497
all 27176
imp 27177 95
all 27178
imp 27179 95
imp 103 27180
ind 27158
s 11556
* 27183 0
* 244 1
s 27185
= 27184 27186
imp 27187 95
all 27188
imp 27189 95
imp 27175 27190
all 27191
spec 27178 1 2665
spec 187 0 2665
imp 103 192
imp 242 27195
= 728 20
imp 27197 95
all 27198
imp 27199 95
imp 114 11708
imp 27200 27201
all 27202
spec 131 199 2665
spec 27203 1 27204
spec 27196 0 27205
mp 27175 27206 2665
mp 103 27207 11774
mp 186 27194 27208
intro 27209
dne 27210
intro 27211
gen 27212
mp 27192 27193 27213
intro 27214
intro 27215
mp 27181 27182 27216
spec 24367 8 24368
mp 108 27218 24370
mp 442 27219 2665
mp 210 2665 27220
* 23845 20
s 27222
= 25132 27223
imp 27224 95
all 27225
imp 27226 95
imp 11947 27227
all 27228
imp 27229 95
all 27230
imp 27231 95
* 447 8
= 27233 25315
imp 27234 95
all 27235
imp 27236 95
imp 27237 95
all 27238
* 577 8
= 27240 25326
imp 27241 95
all 27242
imp 27243 95
imp 27244 95
all 27245
imp 27246 95
imp 1941 27247
imp 9377 27248
imp 23843 27249
imp 1809 27250
imp 11546 23893
imp 308 27252
all 27253
* 748 8
s 25351
= 27255 27256
imp 27257 95
all 27258
imp 27259 95
imp 27260 95
all 27261
imp 27262 95
imp 442 27263
imp 23974 27264
imp 27254 27265
imp 23889 27266
all 27267
= 295 582
imp 27269 95
all 27270
imp 27271 95
= 65 753
imp 27273 95
all 27274
imp 27275 95
imp 427 27276
imp 308 27277
all 27278
* 781 8
* 23145 0
s 27281
= 27280 27282
imp 27283 95
all 27284
imp 27285 95
imp 27286 95
all 27287
imp 27288 95
imp 442 27289
imp 438 27290
imp 27279 27291
imp 27272 27292
all 27293
all 27294
spec 463 118 2665
spec 27295 20 27296
spec 27268 20 27297
spec 27251 8 27298
mp 423 27299 2665
mp 434 27300 2665
mp 12086 27301 12114
mp 803 27302 2665
* 25455 20
s 27304
= 25483 27305
imp 27306 95
all 27307
imp 27308 95
imp 11962 27309
all 27310
imp 27311 95
all 27312
imp 27313 95
= 10 852
imp 27315 95
all 27316
imp 27317 95
* 24118 0
* 24149 20
s 27320
= 27319 27321
imp 27322 95
all 27323
imp 27324 95
imp 27318 27325
all 27326
imp 27327 95
all 27328
imp 27329 95
* 133 27305
+ 27331 20
* 25455 27332
s 27333
= 25483 27334
imp 27335 95
all 27336
imp 27337 95
imp 11962 27338
all 27339
* 20 25315
+ 27341 0
spec 27328 27342 2665
* 781 0
= 27344 8
imp 27345 95
all 27346
imp 27347 95
s 25560
* 25181 27349
* 118 27349
+ 27351 8
* 23845 27352
s 27353
= 0 27334
* 25455 0
s 27356
* 133 27357
+ 27358 0
* 25455 27359
s 27360
* 25457 27357
= 27361 27362
* 24149 0
s 27364
* 8 27365
+ 27366 0
* 24149 27367
s 27368
* 24149 8
s 27370
* 27371 27365
= 27369 27372
all 27373
spec 474 23845 2665
spec 27374 118 27375
spec 27363 8 27376
refl 27354
law 27378
subst 27355 27354 27350 27377 27379
imp 11014 95
* 25457 27305
= 25483 27382
imp 27383 95
all 27384
imp 27385 95
* 24149 258
s 27387
= 27344 27388
imp 27389 95
all 27390
imp 27391 95
* 27388 8
= 27344 27393
imp 27394 95
all 27395
imp 27396 95
imp 27392 27397
= 25407 20
imp 27399 95
all 27400
imp 27401 95
= 25407 75
imp 27403 95
all 27404
imp 27405 95
imp 27402 27406
all 27407
* 199 575
s 27409
spec 328 27410 2665
spec 27408 25181 27411
spec 27398 27349 27412
= 27319 27388
imp 27414 95
all 27415
imp 27416 95
imp 11069 27417
spec 27418 0 2665
spec 215 133 25075
spec 331 0 2665
spec 330 133 27421
mp 11962 27422 2665
mp 23288 27420 27423
mp 27381 27424 2665
mp 1917 27419 27425
mp 25487 27413 27426
mp 27386 2665 27427
intro 27428
* 24149 118
s 27430
* 27388 27431
= 27319 27432
imp 27433 95
all 27434
imp 27435 95
subst 11836 0 133 2665 11838
* 852 753
s 27438
* 27439 0
= 27440 8
imp 27441 95
all 27442
imp 27443 95
* 27349 25181
= 0 27382
* 25457 0
* 0 25457
= 27447 27448
spec 72 25181 2665
spec 27449 27349 27450
refl 27350
law 27452
subst 27446 27350 27445 27451 27453
* 23115 0
= 27455 27305
imp 27456 95
all 27457
imp 27458 95
= 27440 27431
imp 27460 95
all 27461
imp 27462 95
* 27431 8
= 27440 27464
imp 27465 95
all 27466
imp 27467 95
imp 27463 27468
* 1286 786
s 27470
* 27471 0
= 27472 20
imp 27473 95
all 27474
imp 27475 95
= 27472 75
imp 27477 95
all 27478
imp 27479 95
imp 27476 27480
all 27481
spec 328 23086 2665
spec 27482 27349 27483
spec 27469 25181 27484
* 23086 20
= 27486 27349
spec 27457 20 2665
mp 27487 27488 2665
intro 27489
mp 27459 27485 27490
subst 27444 27445 27350 27454 27491
subst 27436 133 0 27437 27492
mp 27386 2665 27493
intro 27494
mp 27381 27429 27495
intro 27496
dne 27497
subst 27348 27350 27354 27380 27498
intro 27499
gen 27500
mp 27340 27343 27501
intro 27502
mp 27330 2665 27503
intro 27504
gen 27505
mp 27236 2665 27506
intro 27507
dne 27508
mp 27314 2665 27509
intro 27510
gen 27511
mp 27239 27303 27512
intro 27513
dne 27514
mp 27232 2665 27515
intro 27516
gen 27517
mp 27156 27221 27518
intro 27519
dne 27520
intro 27521
intro 27522
gen 27523
mp 27171 27217 27524
mp 27159 27163 27525
intro 27526
intro 27527
gen 27528
gen 27529
mp 506 27152 27530
intro 27531
* 20 12249
+ 27533 8
* 118 27534
s 27535
= 27536 0
* 20 20
* 8 27538
* 0 27539
+ 27540 18386
+ 57 27541
* 12098 12249
= 0 27543
= 27543 0
+ 57 12078
+ 57 9041
* 27546 27547
+ 57 12038
* 27549 12283
= 27550 0
+ 27540 12078
+ 27547 27552
* 8 26288
+ 27554 12038
+ 12283 27555
= 27556 0
+ 9041 27552
+ 57 27558
+ 12030 27555
+ 57 27560
= 27561 295
+ 27554 0
+ 12030 27563
+ 27554 18388
= 27564 27565
+ 12048 11
+ 8 12287
= 27567 27568
all 27569
spec 37 9041 2665
spec 27570 27540 27571
spec 27566 12078 27572
refl 27559
law 27574
subst 27562 27558 27541 27573 27575
+ 12283 0
+ 57 18388
= 27577 27578
spec 7338 9041 7339
spec 27579 27552 27580
subst 27557 27559 27542 27576 27581
* 57 27547
* 12078 27547
+ 27583 27584
* 57 12283
* 12038 12283
+ 27586 27587
= 27588 0
+ 27547 27584
+ 12283 27587
= 27591 27577
= 27587 0
+ 12078 27540
spec 18405 27540 18406
* 12078 9041
+ 26573 27596
* 12038 57
* 12038 12030
+ 27598 27599
= 27600 0
+ 12078 27596
+ 12038 27599
= 27603 12039
= 27599 0
* 0 27538
* 8 27606
* 8 26287
* 20 27608
= 27609 0
* 70 27538
spec 26582 27538 26583
* 65 27538
* 75 26287
* 0 26287
= 27614 27615
refl 27613
law 27617
subst 27616 65 70 9044 27618
= 0 27614
* 154 0
* 118 65
= 27621 27622
all 27623
spec 92 8 2665
spec 27624 0 27625
spec 90 27538 27626
subst 27620 27613 27607 27627 27618
subst 27610 27613 27611 27619 27628
subst 27610 27611 27540 27612 27629
* 20 9041
* 8 27631
* 118 12030
* 20 27633
= 27634 76
= 27633 0
* 9041 20
* 12030 0
* 8 317
= 27638 27639
spec 91 20 21107
spec 27640 20 27641
* 76 20
* 154 118
= 27644 1021
refl 27643
law 27646
subst 27645 76 9041 12196 27647
= 0 27644
spec 26512 0 26513
spec 27623 20 27650
subst 27649 27643 27631 27651 27647
subst 27636 27643 27637 27648 27652
subst 27636 27637 27606 27642 27653
refl 27632
law 27655
subst 27635 27631 27606 27654 27656
* 20 317
= 26600 27658
spec 27624 20 27625
spec 27659 9041 27660
subst 27605 27632 27607 27657 27661
subst 27605 27607 27540 27630 27662
refl 27602
law 27664
subst 27604 27596 27540 27663 27665
+ 0 27599
= 27600 27667
spec 59 12078 2665
refl 27597
law 27670
subst 27668 26573 12078 27669 27671
subst 27601 27602 27594 27666 27672
* 12038 295
+ 27598 26600
= 27674 27675
* 12051 11
* 12051 8
+ 27678 26509
= 27677 27679
all 27680
spec 80 12078 2665
spec 27681 57 27682
spec 27676 9041 27683
subst 27593 27597 27594 27673 27684
subst 27593 27594 27552 27595 27685
refl 27590
law 27687
subst 27592 27584 27552 27686 27688
+ 0 27587
= 27588 27690
= 27586 0
* 57 9041
+ 17026 27693
* 57 12030
+ 17026 27695
= 27696 0
+ 57 27693
+ 57 27695
= 27699 295
spec 62 9041 2665
refl 27698
law 27702
subst 27700 27693 9041 27701 27703
+ 0 27695
= 27696 27705
refl 27694
law 27707
subst 27706 17026 57 18701 27708
subst 27697 27698 27547 27704 27709
spec 18706 9041 18707
subst 27692 27694 27547 27710 27711
refl 27585
law 27713
subst 27691 27583 27547 27712 27714
subst 27589 27590 27553 27689 27715
* 27549 0
+ 61 26600
= 27717 27718
spec 6719 12078 6720
spec 27719 27547 27720
subst 27551 27585 27553 27716 27721
subst 27551 27553 27542 27582 27722
* 27546 465
* 27549 12249
= 27725 27717
= 12249 0
+ 9041 57
+ 0 12030
= 18388 27729
spec 18 9041 2665
spec 27730 57 27731
= 0 12286
= 12286 0
+ 9041 1
s 27735
= 12306 199
add0 9041
law 27738
refl 27736
law 27740
subst 27737 27735 9041 27739 27741
addS 9041 1
law 27743
subst 27734 27736 12079 27742 27744
refl 27728
law 27746
subst 27733 27728 12079 27745 27747
= 12249 199
refl 465
law 27750
subst 27749 76 9041 12196 27751
subst 27727 12079 27728 27748 27752
subst 27727 27728 27547 27732 27753
refl 27724
law 27755
subst 27726 465 27547 27754 27756
* 0 12249
= 27543 27758
= 12098 0
+ 12078 57
spec 18405 57 18406
s 12078
+ 12038 57
= 0 27764
= 27764 0
+ 12078 1
s 27767
+ 12038 1
s 27769
= 27770 199
add0 12078
law 27772
refl 27768
law 27774
subst 27771 27767 12078 27773 27775
addS 12078 1
law 27777
subst 27766 27768 27763 27776 27778
refl 27761
law 27780
subst 27765 27761 27763 27779 27781
= 12098 199
refl 470
law 27784
subst 27783 75 12078 12159 27785
subst 27760 27763 27761 27782 27786
subst 27760 27761 27546 27762 27787
refl 471
law 27789
subst 27759 470 27546 27788 27790
subst 27545 27724 27548 27757 27791
subst 27545 27548 27542 27723 27792
subst 27544 471 27542 27793 27790
+ 27541 57
+ 12030 12038
+ 27554 27796
+ 27797 57
= 27798 0
+ 57 18386
+ 27540 27800
+ 27554 295
+ 57 27563
= 27802 27803
* 20 26310
+ 27805 11
+ 27805 0
+ 8 27807
= 27806 27808
all 27809
spec 37 27540 2665
spec 27810 57 27811
spec 27804 18386 27812
+ 18386 57
+ 27540 27814
+ 27796 57
+ 27554 27816
= 27817 27563
= 27816 0
+ 9041 27546
+ 12030 295
= 27821 27578
spec 27570 57 27571
spec 27822 12078 27823
+ 9041 27761
+ 12030 27764
= 27826 18388
refl 27825
law 27828
subst 27827 27761 27546 27762 27829
+ 27796 0
= 27831 18390
+ 12048 8
+ 27833 0
= 27834 27567
all 27835
spec 26 9041 2665
spec 27836 12078 27837
spec 27832 57 27838
subst 27819 27825 27820 27830 27839
subst 27819 27820 27800 27824 27840
refl 27815
law 27842
subst 27818 27814 27800 27841 27843
+ 27797 0
+ 27554 27831
= 27845 27846
+ 27805 8
+ 27848 0
= 27849 27806
all 27850
spec 26 27540 2665
spec 27851 18386 27852
spec 27847 57 27853
subst 27799 27815 27801 27844 27854
subst 27799 27801 27542 27813 27855
s 27541
= 0 27798
+ 27541 1
s 27859
+ 27797 1
s 27861
= 27862 199
add0 27541
law 27864
refl 27860
law 27866
subst 27863 27859 27541 27865 27867
addS 27541 1
law 27869
subst 27799 27860 27857 27868 27870
refl 27795
law 27872
subst 27858 27795 27857 27871 27873
= 27536 199
= 27535 0
* 0 12078
+ 27877 8
+ 0 27878
* 20 27879
* 8 12038
+ 27881 20
+ 8 27882
* 118 27883
= 27884 0
* 20 27878
+ 76 27886
* 118 27882
+ 154 27888
= 27889 0
+ 9041 27886
+ 12030 27888
= 27892 18388
= 27888 0
* 20 27877
+ 27895 75
* 118 27881
+ 27897 412
= 27898 0
+ 27540 75
+ 27554 412
= 27901 27563
refl 27900
law 27903
subst 27902 75 12078 12159 27904
= 27898 18497
= 27897 0
* 20 12078
* 0 27908
* 8 26944
= 27910 65
= 26944 0
* 12078 20
spec 27659 20 27660
* 75 20
= 26950 1021
refl 27915
law 27917
subst 27916 75 12078 12159 27918
= 0 26950
* 412 0
* 118 76
= 27921 27922
spec 26512 8 26513
spec 27923 20 27924
subst 27920 27915 27908 27925 27918
subst 27912 27915 27913 27919 27926
subst 27912 27913 27539 27914 27927
refl 27909
law 27929
subst 27911 27908 27539 27928 27930
* 9041 12078
spec 27640 12078 27641
* 76 12078
* 154 12038
= 27935 26286
refl 27934
law 27937
subst 27936 76 9041 12196 27938
= 0 27935
spec 27623 12078 27650
subst 27940 27934 27895 27941 27938
subst 27907 27934 27932 27939 27942
subst 27907 27932 27909 27933 27943
subst 27907 27909 27540 27931 27944
refl 27896
law 27946
subst 27906 27895 27540 27945 27947
subst 27899 27900 27552 27905 27948
+ 27881 0
* 118 27950
+ 27897 317
= 27951 27952
spec 18509 27877 18510
spec 27953 8 27954
subst 27894 27896 27552 27949 27955
refl 27891
law 27957
subst 27893 27886 27552 27956 27958
+ 0 27888
= 27889 27960
refl 27887
law 27962
subst 27961 76 9041 12196 27963
subst 27890 27891 27558 27959 27964
spec 9079 27878 18523
subst 27885 27887 27558 27965 27966
subst 27885 27558 27541 27573 27967
= 27535 317
= 27534 0
+ 27878 0
+ 27882 8
= 27972 0
+ 27877 16
+ 27881 11
+ 8 27950
= 27975 27976
* 20 12051
+ 27978 11
+ 27978 0
+ 8 27980
= 27979 27981
all 27982
spec 37 27877 2665
spec 27983 0 27984
spec 27977 8 27985
+ 27877 11
+ 27881 21
= 27988 27950
refl 27987
law 27990
subst 27989 11 16 18541 27991
+ 27882 0
+ 27881 28
= 27993 27994
+ 27978 8
+ 27996 0
= 27997 27979
all 27998
spec 26 27877 2665
spec 27999 8 28000
spec 27995 0 28001
subst 27973 27987 27974 27992 28002
subst 27973 27974 27879 27986 28003
= 27534 16
= 27533 0
* 8 27547
* 20 12283
= 28008 0
+ 8 27877
spec 9053 27877 9054
* 8 9041
+ 9056 28012
* 20 12030
+ 9058 28014
= 28015 0
+ 8 28012
+ 20 28014
= 28018 28
= 28014 0
* 70 20
spec 26582 20 26583
* 65 20
* 75 118
= 28024 1021
refl 28023
law 28026
subst 28025 65 70 9044 28027
= 0 28024
spec 90 20 27626
subst 28029 28023 28012 28030 28027
subst 28020 28023 28021 28028 28031
subst 28020 28021 27877 28022 28032
refl 28017
law 28034
subst 28019 28012 27877 28033 28035
+ 0 28014
= 28015 28037
refl 28013
law 28039
subst 28038 9056 8 9069 28040
subst 28016 28017 28010 28036 28041
spec 9076 9041 9082
subst 28009 28013 28010 28042 28043
subst 28009 28010 27878 28011 28044
= 27533 76
refl 466
law 28047
subst 28046 465 27547 27754 28048
subst 28006 28007 27878 28045 28049
refl 467
law 28051
subst 28005 466 27878 28050 28052
subst 27970 27971 27879 28004 28053
refl 468
law 28055
subst 27969 467 27879 28054 28056
subst 27876 27880 27541 27968 28057
refl 469
law 28059
subst 27875 468 27541 28058 28060
subst 27537 27857 27795 27874 28061
subst 27537 27795 27542 27856 28062
subst 27537 27542 471 27794 28063
gen 28064
gen 28065
gen 28066
mp 475 27532 28067
intro 28068
* 22461 8
* 23086 0
s 28071
= 28070 28072
imp 28073 95
all 28074
imp 28075 95
imp 28076 95
all 28077
imp 28078 95
= 64 258
imp 28080 95
all 28081
spec 23842 199 2665
spec 299 0 2665
mp 299 28083 28084
= 119 133
imp 28086 95
all 28087
imp 28088 95
imp 698 192
imp 11245 28090
spec 27203 20 27204
spec 28091 118 28092
+ 199 8
= 28094 20
spec 484 8 2665
+ 9 20
= 28097 0
+ 57 16
+ 174 8
= 0 28100
= 28100 0
+ 17911 8
= 28103 0
+ 57 21
= 28105 295
refl 7336
law 28107
subst 28106 11 16 18541 28108
+ 17911 0
+ 57 28
= 28110 28111
spec 7338 8 7339
spec 28112 0 28113
subst 28104 7336 28099 28109 28114
= 28100 16
= 174 0
spec 9053 57 9054
= 0 20539
= 20539 0
= 20544 199
add0 8
law 28122
refl 9095
law 28124
subst 28121 9094 8 28123 28125
addS 8 1
law 28127
subst 28120 9095 9 28126 28128
refl 9090
law 28130
subst 28119 9090 9 28129 28131
subst 28117 9090 6715 28118 28132
refl 10
law 28134
subst 28116 9 6715 28133 28135
subst 28102 7335 28099 28115 28136
subst 28101 10 28099 28137 28135
+ 295 8
spec 7337 8 18677
= 28097 45
refl 28094
law 28142
subst 28141 199 295 9108 28143
subst 28098 28139 28099 28140 28144
subst 28098 28099 10 28138 28145
subst 28098 10 20 2665 28146
mp 28095 28096 28147
intro 28148
mp 486 28093 28149
mp 28089 28150 2665
mp 1941 28085 28151
* 23996 8
s 27455
= 28153 28154
imp 28155 95
all 28156
imp 28157 95
imp 28158 95
all 28159
imp 28160 95
* 22461 0
* 22460 22460
* 22460 28163
s 28164
= 28162 28165
imp 28166 95
all 28167
= 295 22460
imp 28169 95
all 28170
imp 28171 95
spec 410 443 2665
= 295 631
imp 28174 95
all 28175
imp 28176 95
imp 308 28177
imp 11486 28178
spec 315 174 2665
spec 28179 258 28180
mp 11482 28181 25294
mp 23889 28182 2665
mp 28172 28173 28183
* 626 753
s 28185
* 28186 8
s 27440
= 28187 28188
imp 28189 95
all 28190
imp 28191 95
imp 28192 95
all 28193
imp 28194 95
* 624 23995
* 12211 28196
+ 28197 8
* 23996 28198
= 28199 28154
imp 28200 95
all 28201
imp 28202 95
* 362 22460
* 2970 28204
+ 28205 0
spec 28193 28206 2665
* 22461 28206
* 23086 28205
s 28209
= 28208 28210
spec 28201 28205 2665
= 28199 0
* 22461 28205
+ 28214 28162
* 23996 28197
+ 28216 28153
= 28217 0
+ 28214 28165
* 23995 23995
* 23995 28220
s 28221
+ 28216 28222
= 28223 0
* 576 28205
s 28225
+ 28214 28226
* 23024 28197
s 28228
+ 28216 28229
= 28230 0
+ 22461 576
* 28232 28205
s 28233
+ 23996 23024
* 28235 28197
s 28236
* 0 28197
s 28238
= 28237 28239
= 0 23115
= 23115 0
+ 362 174
* 28243 575
s 28244
+ 624 362
* 28246 582
s 28247
= 28248 0
+ 22460 576
s 28250
= 0 28235
+ 23996 0
+ 23995 0
s 28254
= 28253 28255
spec 14 22460 2665
spec 28256 576 28257
refl 28232
law 28259
subst 28252 28232 28251 28258 28260
= 28248 199
* 28246 0
+ 634 367
= 28263 28264
+ 626 8
* 28266 0
+ 24587 65
= 28267 28268
all 28269
spec 86 362 2665
spec 28270 174 28271
spec 28265 575 28272
refl 28245
law 28274
subst 28262 28244 28250 28273 28275
subst 28249 28251 28232 28261 28276
s 13794
= 23115 28278
+ 362 20
s 28280
= 0 28246
addS 362 20
law 28283
refl 28243
law 28285
subst 28282 28243 28281 28284 28286
= 626 199
+ 624 118
= 0 28289
refl 28280
law 28291
subst 28290 28280 133 2665 28292
refl 624
law 28294
subst 28288 133 28280 28293 28295
subst 19398 28281 28243 28287 28296
refl 23086
law 28298
subst 28279 624 28243 28297 28299
subst 28242 28245 28232 28277 28300
subst 28241 23086 28232 28301 28299
refl 28234
law 28303
subst 28240 28232 23086 28302 28304
+ 28214 28225
s 28306
+ 28216 28228
s 28308
= 28309 199
= 0 28236
* 28235 0
* 23996 0
* 23024 0
+ 28313 28314
= 28312 28315
+ 28186 8
* 28317 0
* 28186 0
+ 28319 65
= 28318 28320
all 28321
spec 86 22461 2665
spec 28322 576 28323
spec 28316 28205 28324
refl 28233
law 28326
subst 28311 28233 28306 28325 28327
refl 28307
law 28329
subst 28310 28306 28233 28328 28330
addS 28214 28225
law 28332
subst 28231 28307 28234 28331 28333
subst 28231 28234 28210 28305 28334
+ 28216 199
= 28223 28336
= 0 28228
= 28228 0
* 174 2970
* 575 28204
* 28340 28341
* 582 28196
* 0 28343
= 28344 28221
* 362 12211
= 0 28346
= 28346 0
* 362 11568
* 362 20
* 624 28350
= 28351 634
refl 28349
law 28353
subst 28352 11568 575 2665 28354
+ 27881 12030
+ 12078 28356
+ 8 28357
= 0 28351
= 28351 0
+ 8 12078
* 12430 28361
* 12432 26290
= 28363 0
+ 28361 28356
+ 26290 0
+ 20 12039
= 28366 28367
spec 9886 12078 9887
spec 28368 28356 28369
* 57 28361
* 118 28361
+ 28371 28372
* 57 26290
* 133 26290
+ 28374 28375
= 28376 0
+ 28361 28372
+ 26290 28375
= 28379 28366
= 28375 0
+ 12030 27881
spec 12289 27881 12290
* 118 12078
+ 154 28384
* 133 12038
+ 152 28386
= 28387 0
+ 12030 28384
+ 12048 28386
= 28390 12287
= 28386 0
* 8 412
* 20 1908
= 28394 76
refl 28393
law 28396
subst 28395 412 12038 26652 28397
* 12030 20
* 12048 0
* 20 11050
= 28400 28401
spec 27624 118 27625
spec 28402 20 28403
* 154 20
* 152 118
= 28406 1021
refl 28405
law 28408
subst 28407 154 12030 12296 28409
= 0 28406
* 152 0
* 133 76
= 28412 28413
spec 21122 8 21123
spec 28414 20 28415
subst 28411 28405 28384 28416 28409
subst 28392 28405 28399 28410 28417
subst 28392 28399 28393 28404 28418
subst 28392 28393 27881 28398 28419
refl 28389
law 28421
subst 28391 28384 27881 28420 28422
+ 0 28386
= 28387 28424
refl 28385
law 28426
subst 28425 154 12030 12296 28427
subst 28388 28389 28382 28423 28428
* 133 28
+ 152 11050
= 28430 28431
* 258 11
+ 11284 11085
= 28433 28434
all 28435
spec 80 118 2665
spec 28436 8 28437
spec 28432 12078 28438
subst 28381 28385 28382 28429 28439
subst 28381 28382 28356 28383 28440
refl 28378
law 28442
subst 28380 28372 28356 28441 28443
+ 0 28375
= 28376 28445
= 28374 0
+ 224 18435
+ 10053 18437
= 28449 0
+ 8 18435
+ 20 18437
= 28452 28
refl 28451
law 28454
subst 28453 18435 12078 18443 28455
= 28449 18447
refl 28448
law 28458
subst 28457 224 8 10067 28459
subst 28450 28451 28361 28456 28460
spec 10240 12078 10241
subst 28447 28448 28361 28461 28462
refl 28373
law 28464
subst 28446 28371 28361 28463 28465
subst 28377 28378 28365 28444 28466
spec 12452 28361 12453
subst 28364 28373 28365 28467 28468
subst 28364 28365 28358 28370 28469
* 12430 11568
* 12432 28350
= 28472 12450
= 28350 0
* 17911 8
* 12430 20
= 28476 0
+ 224 75
+ 10053 412
= 28479 0
+ 8 75
+ 20 412
= 28482 28
refl 28481
law 28484
subst 28483 75 12078 12159 28485
= 28479 18497
refl 28478
law 28488
subst 28487 224 8 10067 28489
subst 28480 28481 28361 28486 28490
= 27107 27110
spec 6719 20 6720
spec 28492 8 28493
subst 28477 28478 28361 28491 28494
= 28350 9041
refl 11568
law 28497
subst 28496 174 17911 20557 28498
subst 28474 28475 28361 28495 28499
refl 28471
law 28501
subst 28473 11568 28361 28500 28502
* 0 28350
= 28351 28504
subst 28505 362 12430 12481 28354
subst 28360 28471 28362 28503 28506
subst 28360 28362 28358 28470 28507
subst 28359 28349 28358 28508 28354
* 17911 12427
* 12430 19373
= 28511 0
+ 12078 27881
+ 12427 28513
+ 12038 27978
+ 19373 28515
= 28516 0
+ 12030 28513
+ 8 28518
+ 12048 28515
+ 20 28520
= 28521 28
= 28520 0
+ 12078 28382
+ 12048 27978
+ 12038 28525
= 28526 12039
refl 28524
law 28528
subst 28527 28382 28356 28383 28529
+ 12048 12039
+ 12038 12287
= 28531 28532
+ 860 11
+ 860 0
+ 8 28535
= 28534 28536
all 28537
spec 37 12030 2665
spec 28538 12078 28539
spec 28533 27881 28540
subst 28523 28524 28357 28530 28541
refl 28519
law 28543
subst 28522 28518 28357 28542 28544
+ 19373 0
+ 20 12287
= 28546 28547
spec 9886 12030 9887
spec 28548 28513 28549
subst 28517 28519 28358 28545 28550
* 57 12427
* 20 12427
+ 28552 28553
* 57 19373
* 118 19373
+ 28555 28556
= 28557 0
+ 12427 28553
+ 19373 28556
= 28560 28546
= 28556 0
+ 75 28014
* 118 12048
+ 412 28564
= 28565 0
+ 12078 28014
+ 12038 28564
= 28568 12039
= 28564 0
* 12078 118
spec 27659 118 27660
* 412 133
= 28573 12293
refl 28024
law 28575
subst 28574 75 12078 12159 28576
= 0 28573
spec 27923 118 27924
subst 28578 28024 28014 28579 28576
subst 28570 28024 28571 28577 28580
subst 28570 28571 27881 28572 28581
refl 28567
law 28583
subst 28569 28014 27881 28582 28584
+ 0 28564
= 28565 28586
refl 28563
law 28588
subst 28587 75 12078 12159 28589
subst 28566 28567 28513 28585 28590
spec 18505 12030 18511
subst 28562 28563 28513 28591 28592
refl 28559
law 28594
subst 28561 28553 28513 28593 28595
+ 0 28556
= 28557 28597
= 28555 0
+ 224 27695
* 57 12048
+ 10053 28601
= 28602 0
+ 8 27695
+ 20 28601
= 28605 28
spec 62 12030 2665
refl 28604
law 28608
subst 28606 27695 12030 28607 28609
+ 0 28601
= 28602 28611
refl 28600
law 28613
subst 28612 224 8 10067 28614
subst 28603 28604 12427 28610 28615
spec 10240 12030 10241
subst 28599 28600 12427 28616 28617
refl 28554
law 28619
subst 28598 28552 12427 28618 28620
subst 28558 28559 28514 28596 28621
spec 28492 12427 28493
subst 28512 28554 28514 28622 28623
subst 28512 28514 28358 28551 28624
* 17911 2970
* 12430 12211
= 28627 27107
refl 28626
law 28629
subst 28628 2970 12427 12485 28630
* 0 12211
= 28346 28632
refl 28340
law 28634
subst 28633 174 17911 20557 28635
subst 28348 28626 28510 28631 28636
subst 28348 28510 28358 28625 28637
subst 28348 28358 28349 28509 28638
subst 28348 28349 22460 28355 28639
subst 28347 28340 22460 28640 28635
* 23995 0
= 28642 28221
= 0 28343
= 28343 0
* 575 362
* 28646 22460
* 582 624
* 28648 23995
* 0 23995
= 28649 28650
* 582 0
= 28652 13794
spec 72 575 2665
spec 28653 362 28654
refl 28647
law 28656
subst 28651 28646 22460 28655 28657
= 0 28649
* 28648 0
* 582 634
= 28660 28661
* 8925 0
* 753 65
= 28663 28664
all 28665
spec 92 575 2665
spec 28666 362 28667
spec 28662 22460 28668
subst 28659 28647 28341 28669 28657
subst 28645 28647 28163 28658 28670
refl 28341
law 28672
subst 28644 28341 28163 28671 28673
refl 28164
law 28675
subst 28643 28163 28341 28674 28676
subst 28345 22460 28340 28641 28677
* 12211 0
* 23024 28679
* 28346 28652
= 28680 28681
* 23070 65
* 753 0
* 631 28684
= 28683 28685
all 28686
* 21460 65
* 994 76
= 28688 28689
all 28690
all 28691
spec 418 174 2665
spec 28692 575 28693
spec 28687 2970 28694
spec 28682 28204 28695
subst 28339 28342 28164 28678 28696
refl 28225
law 28698
subst 28338 28225 28164 28697 28699
refl 28219
law 28701
subst 28337 28164 28225 28700 28702
subst 28224 28227 28210 28335 28703
+ 28216 0
= 28217 28705
refl 28215
law 28707
subst 28706 28162 28165 2665 28708
subst 28218 28219 28210 28704 28709
+ 28197 0
* 23996 28711
+ 28216 28313
= 28712 28713
* 28186 11
+ 28187 28319
= 28715 28716
all 28717
spec 80 22461 2665
spec 28718 28205 28719
spec 28714 0 28720
subst 28213 28215 28210 28710 28721
mp 28211 28212 28722
intro 28723
mp 28203 28207 28724
intro 28725
mp 28195 2665 28726
intro 28727
gen 28728
mp 28168 28184 28729
intro 28730
dne 28731
mp 28161 2665 28732
intro 28733
gen 28734
mp 28082 28152 28735
intro 28736
dne 28737
mp 28079 2665 28738
intro 28739
gen 28740
mp 441 2665 28741
intro 28742
dne 28743
intro 28744
intro 28745
intro 28746
intro 28747
gen 28748
gen 28749
gen 28750
gen 28751
mp 464 28069 28752
intro 28753
* 1908 75
= 28755 0
* 118 89
* 118 75
* 133 28758
= 28759 0
* 118 26581
* 152 154
= 0 28762
spec 28414 76 28415
refl 414
law 28765
subst 28763 414 28761 28764 28766
= 28759 11050
= 28758 0
* 20 154
= 0 28770
= 28770 0
= 28770 76
refl 26581
law 28774
subst 28773 76 9041 12196 28775
subst 28772 28012 27877 28033 28776
subst 28771 26581 27877 28777 28775
* 20 70
= 28384 0
* 0 75
= 28393 65
refl 28781
law 28783
subst 28782 75 12078 12159 28784
* 9041 8
spec 27640 8 27641
* 76 8
= 28405 9041
refl 28788
law 28790
subst 28789 76 9041 12196 28791
= 0 28405
spec 27623 8 27650
subst 28793 28788 28779 28794 28791
subst 28780 28788 28786 28792 28795
subst 28780 28786 28781 28787 28796
subst 28780 28781 27877 28785 28797
= 28758 317
refl 89
law 28800
subst 28799 65 70 9044 28801
subst 28769 28779 27877 28798 28802
subst 28769 27877 26581 28778 28803
refl 28757
law 28805
subst 28768 89 26581 28804 28806
subst 28760 28761 414 28767 28807
spec 26959 65 26960
subst 28756 28757 414 28808 28809
gen 28810
gen 28811
gen 28812
gen 28813
mp 419 28754 28814
intro 28815
* 20 27538
s 28817
= 11571 28818
imp 28819 95
all 28820
imp 28821 95
s 65
* 9 28823
= 28824 405
spec 28820 28823 2665
s 70
* 199 28827
* 0 0
* 0 28829
s 28830
= 28828 28831
* 9 8
s 28833
* 22704 28834
= 28835 0
+ 28829 28830
+ 28829 28837
+ 28829 28838
+ 0 28839
+ 0 28840
+ 0 28841
+ 57 28842
+ 57 28843
* 199 199
* 199 28845
s 28846
* 9 1489
s 28848
= 0 28849
= 28849 0
+ 28843 57
+ 403 404
+ 403 28853
+ 403 28854
+ 8 28855
+ 8 28856
+ 8 28857
+ 57 28858
+ 28859 57
= 28860 0
+ 28842 57
+ 57 28862
+ 28858 57
+ 57 28864
= 28865 295
= 28864 0
+ 57 28841
+ 0 28868
spec 18670 28841 18672
+ 28841 57
+ 0 28871
+ 28857 57
+ 8 28873
= 28874 11
= 28873 0
+ 57 28840
+ 0 28877
spec 18670 28840 18672
+ 28840 57
+ 0 28880
+ 28856 57
+ 8 28882
= 28883 11
= 28882 0
+ 57 28839
+ 0 28886
spec 18670 28839 18672
+ 28839 57
+ 0 28889
+ 28855 57
+ 8 28891
= 28892 11
= 28891 0
+ 57 28838
+ 28829 28895
+ 403 295
+ 57 1484
= 28897 28898
+ 27538 11
+ 27538 0
+ 8 28901
= 28900 28902
all 28903
spec 37 28829 2665
spec 28904 57 28905
spec 28899 28838 28906
+ 28838 57
+ 28829 28908
+ 28854 57
+ 403 28910
= 28911 1484
= 28910 0
+ 57 28837
+ 28829 28914
spec 28899 28837 28906
+ 28837 57
+ 28829 28917
+ 28853 57
+ 403 28919
= 28920 1484
= 28919 0
+ 57 28830
+ 28829 28923
spec 28899 28830 28906
+ 28830 57
+ 28829 28926
+ 404 57
+ 403 28928
= 28929 1484
+ 404 0
+ 0 404
= 28931 28932
spec 18 28830 2665
spec 28933 57 28934
refl 28927
law 28936
subst 28930 28926 28923 28935 28937
+ 28853 0
+ 403 28931
= 28939 28940
+ 27538 8
+ 28942 0
= 28943 28900
all 28944
spec 26 28829 2665
spec 28945 28830 28946
spec 28941 57 28947
subst 28922 28927 28924 28938 28948
subst 28922 28924 28914 28925 28949
refl 28918
law 28951
subst 28921 28917 28914 28950 28952
+ 28854 0
+ 403 28939
= 28954 28955
spec 28945 28837 28946
spec 28956 57 28957
subst 28913 28918 28915 28953 28958
subst 28913 28915 28895 28916 28959
refl 28909
law 28961
subst 28912 28908 28895 28960 28962
+ 28855 0
+ 403 28954
= 28964 28965
spec 28945 28838 28946
spec 28966 57 28967
subst 28894 28909 28896 28963 28968
subst 28894 28896 28886 28907 28969
refl 28890
law 28971
subst 28893 28889 28886 28970 28972
+ 28856 0
+ 8 28964
= 28974 28975
spec 25 28839 18766
spec 28976 57 28977
subst 28885 28890 28887 28973 28978
subst 28885 28887 28877 28888 28979
refl 28881
law 28981
subst 28884 28880 28877 28980 28982
+ 28857 0
+ 8 28974
= 28984 28985
spec 25 28840 18766
spec 28986 57 28987
subst 28876 28881 28878 28983 28988
subst 28876 28878 28868 28879 28989
refl 28872
law 28991
subst 28875 28871 28868 28990 28992
+ 28858 0
+ 8 28984
= 28994 28995
spec 25 28841 18766
spec 28996 57 28997
subst 28867 28872 28869 28993 28998
subst 28867 28869 28843 28870 28999
refl 28863
law 29001
subst 28866 28862 28843 29000 29002
+ 28859 0
+ 57 28994
= 29004 29005
spec 7338 28842 7339
spec 29006 57 29007
subst 28861 28863 28844 29003 29008
s 28843
= 0 28860
+ 28843 1
s 29012
+ 28859 1
s 29014
= 29015 199
add0 28843
law 29017
refl 29013
law 29019
subst 29016 29012 28843 29018 29020
addS 28843 1
law 29022
subst 28861 29013 29010 29021 29023
refl 28852
law 29025
subst 29011 28852 29010 29024 29026
= 28849 199
= 28848 0
+ 0 28829
+ 0 29030
+ 57 29031
* 295 29032
+ 8 403
+ 8 29034
+ 57 29035
* 6715 29036
= 29037 0
+ 0 28838
+ 29032 29039
+ 8 28854
+ 29036 29041
= 29042 0
+ 29031 29039
+ 57 29044
+ 29035 29041
+ 57 29046
= 29047 295
= 29046 0
+ 29030 29039
+ 0 29050
+ 29034 29041
+ 8 29052
= 29053 11
= 29052 0
+ 28829 29039
+ 0 29056
+ 403 29041
+ 8 29058
= 29059 11
+ 403 11
+ 8 1484
= 29061 29062
spec 28904 0 28905
spec 29063 28838 29064
refl 29057
law 29066
subst 29060 29056 28840 29065 29067
+ 29034 0
= 29069 29062
spec 25 28829 18766
spec 29070 29039 29071
subst 29055 29057 28841 29068 29072
refl 29051
law 29074
subst 29054 29050 28841 29073 29075
+ 29035 0
+ 8 29069
= 29077 29078
spec 25 29030 18766
spec 29079 29039 29080
subst 29049 29051 28842 29076 29081
refl 29045
law 29083
subst 29048 29044 28842 29082 29084
+ 29036 0
+ 57 29077
= 29086 29087
spec 7338 29031 7339
spec 29088 29039 29089
subst 29043 29045 28843 29085 29090
* 57 29032
* 0 29032
+ 29092 29093
* 57 29036
* 8 29036
+ 29095 29096
= 29097 0
+ 29032 29093
+ 29036 29096
= 29100 29086
= 29096 0
* 0 29031
+ 58 29103
* 8 29035
+ 9056 29105
= 29106 0
+ 0 29103
+ 8 29105
= 29109 11
= 29105 0
* 0 29030
+ 28829 29112
* 8 29034
+ 403 29114
= 29115 1484
* 8 11
+ 403 65
= 29117 29118
spec 79 0 25769
spec 29119 28829 29120
refl 29113
law 29122
subst 29116 29112 28837 29121 29123
spec 29119 29030 29120
subst 29111 29113 28838 29124 29125
refl 29108
law 29127
subst 29110 29103 28838 29126 29128
+ 0 29105
= 29106 29130
refl 29104
law 29132
subst 29131 58 0 25777 29133
subst 29107 29108 29039 29129 29134
spec 25782 29031 25783
subst 29102 29104 29039 29135 29136
refl 29099
law 29138
subst 29101 29093 29039 29137 29139
+ 0 29096
= 29097 29141
= 29095 0
* 57 29031
+ 17026 29144
* 57 29035
+ 17026 29146
= 29147 0
+ 57 29144
+ 57 29146
= 29150 295
= 29146 0
* 57 29030
+ 61 29153
* 57 29034
+ 224 29155
= 29156 0
+ 0 29153
+ 8 29155
= 29159 11
= 29155 0
* 57 28829
+ 61 29162
* 57 403
+ 224 29164
= 29165 0
+ 0 29162
+ 8 29164
= 29168 11
spec 62 28829 2665
refl 29167
law 29171
subst 29169 29162 28829 29170 29172
+ 0 29164
= 29165 29174
refl 29163
law 29176
subst 29175 61 0 18695 29177
subst 29166 29167 29030 29173 29178
spec 9973 0 9974
spec 9972 28829 29180
subst 29161 29163 29030 29179 29181
refl 29158
law 29183
subst 29160 29153 29030 29182 29184
+ 0 29155
= 29156 29186
refl 29154
law 29188
subst 29187 61 0 18695 29189
subst 29157 29158 29031 29185 29190
spec 9972 29030 29180
subst 29152 29154 29031 29191 29192
refl 29149
law 29194
subst 29151 29144 29031 29193 29195
+ 0 29146
= 29147 29197
refl 29145
law 29199
subst 29198 17026 57 18701 29200
subst 29148 29149 29032 29196 29201
spec 18706 29031 18707
subst 29143 29145 29032 29202 29203
refl 29094
law 29205
subst 29142 29092 29032 29204 29206
subst 29098 29099 29040 29140 29207
spec 6719 0 6720
spec 6718 29032 29209
subst 29038 29094 29040 29208 29210
subst 29038 29040 28843 29091 29211
* 295 28845
* 6715 1489
= 29214 6716
= 1489 0
* 295 295
* 6715 6715
= 29218 0
+ 295 29030
spec 7337 29030 18677
* 0 295
+ 18680 29222
* 8 6715
+ 18682 29224
= 29225 0
+ 295 29222
+ 6715 29224
= 29228 7335
= 29224 0
+ 58 28829
+ 9056 403
+ 0 403
= 29232 29233
refl 29231
law 29235
subst 29234 58 0 25777 29236
spec 25782 0 25783
subst 29230 29231 29030 29237 29238
refl 29227
law 29240
subst 29229 29222 29030 29239 29241
+ 0 29224
= 29225 29243
refl 29223
law 29245
subst 29244 18680 295 18709 29246
subst 29226 29227 29220 29242 29247
spec 6718 295 29209
subst 29219 29223 29220 29248 29249
subst 29219 29220 29032 29221 29250
* 295 199
* 6715 9
= 29253 6716
refl 29252
law 29255
subst 29254 199 295 9108 29256
* 0 9
= 1489 29258
refl 28845
law 29260
subst 29259 199 295 9108 29261
subst 29216 29252 29217 29257 29262
subst 29216 29217 29032 29251 29263
refl 29213
law 29265
subst 29215 28845 29032 29264 29266
* 0 1489
= 28848 29268
refl 28846
law 29270
subst 29269 199 295 9108 29271
subst 29029 29213 29033 29267 29272
subst 29029 29033 28843 29212 29273
refl 28847
law 29275
subst 29028 28846 28843 29274 29276
subst 28851 29010 28852 29027 29277
subst 28851 28852 28844 29009 29278
subst 28850 28847 28844 29279 29276
+ 57 29030
* 7333 29281
+ 57 29034
* 18744 29283
= 29284 0
+ 0 29039
+ 57 29286
+ 29281 29287
+ 8 29041
+ 57 29289
+ 29283 29290
= 29291 0
+ 29030 29287
+ 57 29293
+ 29034 29290
+ 57 29295
= 29296 295
= 29295 0
+ 28829 29287
+ 0 29299
+ 403 29290
+ 8 29301
= 29302 11
= 29301 0
+ 28829 29286
+ 57 29305
+ 403 29289
+ 57 29307
= 29308 295
= 29307 0
spec 29063 29039 29064
subst 29310 29057 28841 29068 29311
refl 29306
law 29313
subst 29309 29305 28841 29312 29314
spec 28899 29286 28906
subst 29304 29306 28868 29315 29316
refl 29300
law 29318
subst 29303 29299 28868 29317 29319
spec 29070 29287 29071
subst 29298 29300 28869 29320 29321
subst 29298 28869 28843 28870 29322
refl 29294
law 29324
subst 29297 29293 28843 29323 29325
+ 29283 0
+ 57 29069
= 29327 29328
spec 7338 29030 7339
spec 29329 29287 29330
subst 29292 29294 28844 29326 29331
* 57 29281
* 295 29281
+ 29333 29334
* 57 29283
* 6715 29283
+ 29336 29337
= 29338 0
+ 29281 29334
+ 29283 29337
= 29341 29327
= 29337 0
+ 0 28837
+ 29281 29344
+ 8 28853
+ 29283 29346
= 29347 0
+ 29030 29344
+ 57 29349
+ 29034 29346
+ 57 29351
= 29352 295
= 29351 0
+ 28829 29344
+ 0 29355
+ 403 29346
+ 8 29357
= 29358 11
spec 29063 28837 29064
refl 29356
law 29361
subst 29359 29355 29039 29360 29362
spec 29070 29344 29071
subst 29354 29356 29286 29363 29364
refl 29350
law 29366
subst 29353 29349 29286 29365 29367
spec 29329 29344 29330
subst 29348 29350 29287 29368 29369
* 0 29281
+ 29333 29371
* 8 29283
+ 29336 29373
= 29374 0
+ 29281 29371
+ 29283 29373
= 29377 29327
= 29373 0
+ 58 29112
+ 9056 29114
= 29381 0
+ 0 29112
+ 8 29114
= 29384 11
refl 29383
law 29386
subst 29385 29112 28837 29121 29387
+ 0 29114
= 29381 29389
refl 29380
law 29391
subst 29390 58 0 25777 29392
subst 29382 29383 29344 29388 29393
spec 25782 29030 25783
subst 29379 29380 29344 29394 29395
refl 29376
law 29397
subst 29378 29371 29344 29396 29398
+ 0 29373
= 29374 29400
= 29336 0
+ 17026 29153
+ 17026 29155
= 29404 0
+ 57 29153
+ 57 29155
= 29407 295
refl 29406
law 29409
subst 29408 29153 29030 29182 29410
= 29404 29186
refl 29403
law 29413
subst 29412 17026 57 18701 29414
subst 29405 29406 29281 29411 29415
spec 18706 29030 18707
subst 29402 29403 29281 29416 29417
refl 29372
law 29419
subst 29401 29333 29281 29418 29420
subst 29375 29376 29345 29399 29421
spec 6718 29281 29209
subst 29343 29372 29345 29422 29423
subst 29343 29345 29287 29370 29424
refl 29340
law 29426
subst 29342 29334 29287 29425 29427
+ 0 29337
= 29338 29429
refl 29335
law 29431
subst 29430 29333 29281 29418 29432
subst 29339 29340 29288 29428 29433
* 18744 0
+ 61 6716
= 29435 29436
spec 6719 295 6720
spec 29437 29281 29438
subst 29285 29335 29288 29434 29439
subst 29285 29288 28844 29332 29440
* 199 0
s 29442
* 7333 29443
* 18744 28834
= 29445 29435
= 28834 0
+ 29030 57
+ 29034 57
= 29449 0
+ 57 28829
+ 0 29451
spec 18670 28829 18672
+ 28829 57
+ 0 29454
+ 403 57
+ 8 29456
= 29457 11
= 1484 29233
spec 18 28829 2665
spec 29459 57 29460
refl 29455
law 29462
subst 29458 29454 29451 29461 29463
spec 29070 57 29071
subst 29450 29455 29452 29464 29465
subst 29450 29452 29281 29453 29466
s 29030
= 0 29449
+ 29030 1
s 29470
+ 29034 1
s 29472
= 29473 199
add0 29030
law 29475
refl 29471
law 29477
subst 29474 29470 29030 29476 29478
addS 29030 1
law 29480
subst 29450 29471 29468 29479 29481
refl 29448
law 29483
subst 29469 29448 29468 29482 29484
= 28834 199
= 28833 0
* 295 0
* 6715 8
= 29489 0
+ 61 28829
+ 224 403
= 29492 29233
refl 29491
law 29494
subst 29493 61 0 18695 29495
spec 6718 0 29209
subst 29490 29491 29030 29496 29497
= 28833 70
refl 29442
law 29500
subst 29499 199 295 9108 29501
subst 29487 29488 29030 29498 29502
refl 29443
law 29504
subst 29486 29442 29030 29503 29505
subst 29447 29468 29448 29485 29506
subst 29447 29448 29281 29467 29507
refl 29444
law 29509
subst 29446 29443 29281 29508 29510
* 0 28834
= 28835 29512
s 199
= 22704 0
+ 295 57
+ 6715 57
= 29517 0
spec 7337 57 18677
subst 29518 18754 7333 18759 29519
s 295
= 0 29517
+ 295 1
s 29523
+ 6715 1
s 29525
= 29526 199
add0 295
law 29528
refl 29524
law 29530
subst 29527 29523 295 29529 29531
addS 295 1
law 29533
subst 29518 29524 29521 29532 29534
refl 29516
law 29536
subst 29522 29516 29521 29535 29537
= 22704 199
refl 29514
law 29540
subst 29539 199 295 9108 29541
subst 29515 29521 29516 29538 29542
subst 29515 29516 7333 29520 29543
* 29514 29443
refl 29545
law 29546
subst 29513 29514 7333 29544 29547
subst 28836 29444 29282 29511 29548
subst 28836 29282 28844 29441 29549
subst 28836 28844 28847 29280 29550
subst 28832 199 8 11927 29551
mp 28825 28826 29552
intro 29553
mp 28822 2665 29554
intro 29555
gen 29556
mp 202 11905 29557
intro 29558
dne 29559
intro 29560
gen 29561
mp 411 28816 29562
intro 29563
spec 204 0 2665
mp 198 29565 11841
intro 29566
gen 29567
mp 402 29564 29568
intro 29569
imp 389 95
all 29571
= 24388 20
imp 29573 95
all 29574
imp 29575 95
imp 29576 95
imp 679 29577
imp 29578 95
imp 29579 95
all 29580
imp 29581 95
* 199 8
spec 379 29583 2665
spec 29582 20 29584
imp 687 95
all 29586
imp 29587 95
spec 29586 0 2665
imp 24395 687
* 444 0
+ 29591 8
= 29592 575
imp 29593 95
all 29594
imp 29595 95
imp 29596 95
imp 22186 29597
imp 29598 95
imp 29599 22195
all 29600
= 382 582
imp 29602 95
all 29603
imp 29604 95
imp 29605 95
imp 248 29606
imp 29607 95
= 582 250
imp 29609 95
all 29610
imp 29611 95
imp 29612 95
imp 248 29613
imp 29614 95
imp 29608 29615
all 29616
all 29617
spec 393 118 2665
spec 29618 20 29619
spec 29601 8 29620
spec 29590 0 29621
mp 389 29622 2665
mp 257 29589 29623
intro 29624
mp 29588 2665 29625
intro 29626
gen 29627
mp 29572 29585 29628
intro 29629
dne 29630
gen 29631
gen 29632
gen 29633
mp 400 29570 29634
intro 29635
mp 388 2665 24534
intro 29637
dne 29638
mp 248 2665 29639
mp 386 2665 2665
intro 29641
intro 29642
mp 388 2665 29643
intro 29644
dne 29645
spec 527 0 2665
= 0 24547
subst 29648 382 133 2665 24555
subst 11547 382 250 24556 29649
mp 251 29647 29650
intro 29651
mp 529 2665 29652
intro 29653
gen 29654
mp 385 29646 29655
intro 29656
dne 29657
mp 254 29640 29658
intro 29659
intro 29660
gen 29661
gen 29662
gen 29663
gen 29664
mp 394 29636 29665
intro 29666
= 368 174
imp 29668 95
all 29669
imp 29670 95
imp 29671 95
imp 366 29672
imp 29673 95
imp 29674 95
all 29675
imp 29676 95
imp 378 29677
all 29678
= 11932 1
imp 29680 95
all 29681
imp 29682 95
imp 29683 95
imp 11931 29684
imp 29685 95
imp 29686 95
all 29687
imp 29688 95
ind 378
+ 64 1
= 29691 1
imp 29692 95
all 29693
imp 29694 95
imp 29695 95
imp 299 29696
imp 29697 95
spec 29687 1 2665
mp 299 2665 28084
* 199 1
+ 29701 1
= 29702 1
spec 29693 1 2665
* 9 1
+ 29705 1
= 29706 0
mul0 199
law 29708
add0 29701
law 29710
subst 29707 29701 1 29709 29711
mp 29703 29704 29712
intro 29713
mp 29695 29700 29714
intro 29715
mp 29698 29699 29716
intro 29717
mp 29689 29690 29718
+ 634 8
= 29720 362
imp 29721 95
all 29722
imp 29723 95
imp 29724 95
imp 11947 29725
imp 29726 95
imp 29727 95
all 29728
imp 29729 95
mp 372 2665 2665
intro 29731
intro 29732
mp 374 2665 29733
intro 29734
dne 29735
+ 24587 8
= 29737 624
imp 29738 95
all 29739
imp 29740 95
imp 29741 95
imp 11962 29742
imp 29743 95
imp 29744 95
all 29745
imp 29746 95
= 9 362
imp 29748 95
= 22404 624
imp 29750 95
all 29751
imp 29752 95
+ 634 174
= 29754 362
imp 29755 95
all 29756
imp 29757 95
imp 29758 95
imp 29753 29759
imp 29760 95
spec 29745 9 2665
imp 28117 95
= 22409 8
imp 29764 95
all 29765
imp 29766 95
imp 29763 29767
imp 11708 29768
spec 216 9 2665
spec 29769 362 29770
mp 23714 29771 2665
mp 29749 29772 2665
mp 29753 2665 29773
+ 367 9
= 29775 174
spec 29756 0 2665
+ 631 174
= 29778 0
s 368
s 24577
= 29781 199
refl 29780
law 29783
subst 29782 368 20 2665 29784
addS 367 8
law 29786
subst 29779 29780 174 29785 29787
mp 29776 29777 29788
intro 29789
mp 29758 29774 29790
intro 29791
mp 29761 29762 29792
intro 29793
mp 29747 2665 29794
intro 29795
+ 634 1
= 29797 362
imp 29798 95
all 29799
imp 29800 95
imp 29801 95
imp 11486 29802
imp 29803 95
spec 29745 1 2665
spec 299 118 2665
mp 11486 2665 29806
* 362 199
+ 29808 1
= 29809 174
spec 29799 199 2665
+ 24999 1
= 29812 0
+ 367 362
= 24845 0
+ 70 0
+ 70 174
= 29816 29817
= 0 624
= 0 174
refl 9
law 29821
subst 29820 9 362 2665 29822
refl 362
law 29824
subst 29819 362 9 29823 29825
+ 64 9
refl 29827
law 29828
subst 29818 9 362 29826 29829
subst 29815 29775 174 29788 29830
mulS 362 0
law 29832
add0 29808
law 29834
subst 29813 29808 29814 29833 29835
subst 29813 29814 174 29831 29836
mp 29810 29811 29837
intro 29838
mp 29801 29807 29839
intro 29840
mp 29804 29805 29841
intro 29842
mp 29747 2665 29843
intro 29844
mp 29749 29796 29845
intro 29846
dne 29847
mp 29747 2665 29848
intro 29849
gen 29850
mp 371 29736 29851
intro 29852
dne 29853
intro 29854
mp 374 2665 24737
intro 29856
dne 29857
mp 366 29855 29858
mp 29730 2665 29859
intro 29860
gen 29861
mp 377 2665 29862
intro 29863
dne 29864
intro 29865
gen 29866
mp 29679 29719 29867
gen 29868
mp 380 29667 29869
intro 29870
= 11 362
imp 29872 95
all 29873
imp 29874 95
imp 29875 347
imp 308 29876
all 29877
imp 29878 351
imp 29879 95
imp 29880 95
imp 308 29881
imp 29882 95
imp 29883 95
all 29884
imp 29885 95
imp 359 29886
all 29887
= 11 1
imp 29889 95
all 29890
imp 29891 95
imp 29892 347
imp 308 29893
all 29894
imp 29895 206
imp 29896 95
imp 29897 95
imp 308 29898
imp 29899 95
imp 29900 95
all 29901
imp 29902 95
ind 359
= 65 174
imp 29905 95
all 29906
imp 29907 95
imp 29892 29908
imp 308 29909
all 29910
imp 108 95
imp 29911 29912
imp 29913 95
imp 29914 95
imp 299 29915
imp 29916 95
spec 29901 199 2665
= 295 1
imp 29919 95
all 29920
imp 29921 95
spec 187 1 2665
spec 11495 0 11496
spec 11494 1 29924
mp 308 29925 2665
mp 29892 29926 2665
mp 29922 29923 29927
intro 29928
dne 29929
intro 29930
intro 29931
gen 29932
mp 29911 2665 29933
mp 108 29934 24370
intro 29935
mp 29914 29700 29936
intro 29937
mp 29917 29918 29938
intro 29939
mp 29903 29904 29940
= 11 624
imp 29942 95
all 29943
imp 29944 95
imp 29945 347
imp 308 29946
all 29947
imp 698 95
imp 29948 29949
imp 29950 95
imp 29951 95
imp 308 29952
imp 29953 95
imp 29954 95
all 29955
imp 29956 95
* 8 174
= 295 29958
imp 29959 95
all 29960
imp 29961 95
* 20 362
= 65 29963
imp 29964 95
all 29965
imp 29966 95
imp 29875 29967
imp 308 29968
all 29969
= 119 29958
imp 29971 95
all 29972
imp 29973 95
imp 29974 95
imp 29970 29975
imp 29976 95
imp 29977 95
imp 29962 29978
imp 29979 95
spec 29955 29258 2665
spec 314 9 12994
mp 308 29982 2665
spec 299 8 2665
mp 11861 29983 29984
mp 29962 2665 29985
imp 29820 95
= 76 118
imp 29988 95
all 29989
imp 29990 95
= 76 154
imp 29992 95
all 29993
imp 29994 95
imp 29991 29995
spec 328 0 2665
spec 327 8 29997
spec 29996 174 29998
imp 427 479
imp 308 30000
spec 30001 0 2665
mp 308 30002 2665
spec 330 20 27421
spec 215 174 25075
mp 29875 30005 2665
mp 29987 30006 2665
mp 366 30004 30007
mp 343 30003 30008
mp 347 29999 30009
mp 29967 2665 30010
intro 30011
= 70 29958
spec 29965 8 2665
= 9041 29963
subst 11836 0 174 2665 11838
* 0 362
= 367 30017
spec 72 174 2665
spec 30018 8 30019
subst 30015 174 0 30016 30020
mp 30013 30014 30021
intro 30022
mp 29967 2665 30023
intro 30024
mp 29987 30012 30025
intro 30026
dne 30027
intro 30028
intro 30029
gen 30030
mp 29970 2665 30031
= 11 29958
imp 30033 95
all 30034
imp 30035 95
spec 13945 0 13946
spec 25228 29258 30037
mp 127 30038 2665
spec 338 0 2665
spec 337 9 30040
mp 11861 30041 29984
mp 30036 30039 30042
mp 29974 30032 30043
intro 30044
mp 29977 29986 30045
intro 30046
mp 29980 29981 30047
intro 30048
intro 30049
mp 127 2665 2665
intro 30051
intro 30052
mp 352 2665 30053
intro 30054
dne 30055
mp 127 30050 30056
intro 30057
mp 350 2665 2665
intro 30059
intro 30060
mp 352 2665 30061
intro 30062
dne 30063
mp 350 30058 30064
intro 30065
mp 353 2665 2665
intro 30067
intro 30068
mp 355 2665 30069
intro 30070
dne 30071
mp 353 30066 30072
intro 30073
mp 355 2665 23675
intro 30075
dne 30076
mp 308 30074 30077
intro 30078
mp 356 30079 2665
mp 29957 2665 30080
intro 30081
gen 30082
mp 358 2665 30083
intro 30084
dne 30085
intro 30086
gen 30087
mp 29888 29941 30088
gen 30089
mp 361 29871 30090
intro 30091
+ 9058 0
= 30093 75
imp 30094 95
all 30095
imp 30096 95
= 28 9058
imp 30098 95
all 30099
imp 30100 95
= 119 19383
imp 30102 95
all 30103
imp 30104 95
+ 19383 0
= 30106 8
imp 30107 95
all 30108
imp 30109 95
imp 30110 127
imp 30105 30111
spec 25229 9056 25230
spec 30112 65 30113
= 8 9056
spec 19997 9056 19998
= 0 9058
refl 9056
law 30118
subst 30117 9056 8 9069 30119
mp 30115 30116 30120
mp 30101 30114 30121
= 30106 154
imp 30123 95
all 30124
imp 30125 95
imp 308 30126
imp 12086 30127
= 153 1918
imp 30129 95
all 30130
imp 30131 95
imp 114 30132
imp 9377 30133
all 30134
spec 20140 8 20141
spec 30135 57 30136
spec 30128 0 30137
mp 23706 30138 23708
mp 308 30139 2665
mp 30097 30122 30140
intro 30141
gen 30142
gen 30143
mp 339 30092 30144
intro 30145
+ 20539 0
= 30147 9090
imp 30148 95
all 30149
imp 30150 95
= 18949 21
imp 30152 95
all 30153
imp 30154 95
imp 30155 25226
all 30156
spec 172 8 2665
spec 30157 0 30158
spec 170 57 30159
= 175 9090
imp 30161 95
all 30162
imp 30163 95
= 30147 174
imp 30165 95
all 30166
imp 30167 95
+ 12458 0
= 30169 362
imp 30170 95
all 30171
imp 30172 95
= 30169 8
imp 30174 95
all 30175
imp 30176 95
imp 11708 30177
imp 30173 30178
+ 12462 0
= 30180 20
imp 30181 95
all 30182
imp 30183 95
= 30180 8
imp 30185 95
all 30186
imp 30187 95
imp 114 30188
imp 30184 30189
all 30190
spec 131 9090 2665
spec 30191 9 30192
spec 30179 1335 30193
= 9090 9
imp 28120 30177
spec 116 9090 2665
spec 30196 9 30197
subst 29820 9 6715 28133 29822
subst 28120 6715 9 30199 28118
mp 30195 30198 30200
mp 30168 30194 30201
= 10 9090
imp 30203 95
all 30204
imp 30205 95
imp 192 11708
imp 11555 30207
spec 21653 199 21654
spec 30208 1335 30209
mp 179 30210 2665
imp 9087 192
spec 116 199 2665
spec 30212 1335 30213
mp 1336 30214 19246
mp 30206 30211 30215
mp 30164 30202 30216
mp 30151 30160 30217
intro 30218
gen 30219
gen 30220
mp 332 30146 30221
intro 30222
= 11050 412
imp 30224 95
all 30225
imp 30226 95
* 118 70
= 30228 75
spec 30225 70 2665
* 133 12078
= 30231 0
* 317 8
* 1918 20
= 30234 9041
refl 30233
law 30236
subst 30235 317 20 2665 30237
= 0 30234
spec 21118 8 21124
subst 30239 30233 30228 30240 30237
subst 30232 30233 75 30238 30241
mp 30229 30230 30242
intro 30243
mp 30227 2665 30244
intro 30245
gen 30246
mp 320 2665 30247
intro 30248
dne 30249
intro 30250
gen 30251
gen 30252
gen 30253
mp 329 30223 30254
intro 30255
+ 17026 0
= 30257 75
imp 30258 95
all 30259
imp 30260 95
= 295 17026
imp 30262 95
all 30263
imp 30264 95
= 30257 8
imp 30266 95
all 30267
imp 30268 95
imp 30269 308
imp 30265 30270
spec 11495 17026 11496
spec 30271 65 30272
= 57 17026
imp 4917 308
spec 116 57 2665
spec 30275 17026 30276
= 0 17026
refl 17026
law 30279
subst 30278 17026 57 18701 30280
mp 30274 30277 30281
mp 30265 30273 30282
= 30257 154
imp 30284 95
all 30285
imp 30286 95
imp 308 30287
imp 556 30288
= 25274 1918
imp 30290 95
all 30291
imp 30292 95
imp 114 30293
imp 423 30294
all 30295
spec 25289 8 25290
spec 30296 57 30297
spec 30289 0 30298
mp 304 30299 2665
mp 308 30300 2665
mp 30261 30283 30301
intro 30302
intro 30303
gen 30304
gen 30305
mp 316 30256 30306
intro 30307
gen 11867
mp 300 30308 30309
intro 30310
= 57 231
imp 30312 95
all 30313
imp 30314 95
imp 30315 95
imp 229 30316
imp 30317 95
= 57 250
imp 30319 95
all 30320
imp 30321 95
imp 30322 95
imp 248 30323
imp 30324 95
s 9326
+ 30326 0
= 30327 264
imp 30328 95
all 30329
imp 30330 95
+ 269 9326
= 57 30332
imp 30333 95
all 30334
imp 30335 95
imp 30336 95
imp 30331 30337
imp 30338 95
imp 30325 30339
imp 242 30340
all 30341
all 30342
imp 30318 95
imp 30343 30344
imp 30345 95
imp 30346 95
imp 30318 30347
imp 30348 95
imp 30349 95
all 30350
imp 30351 95
spec 291 57 2665
s 17026
= 223 30354
imp 30355 95
all 30356
imp 30357 95
* 0 30354
+ 30359 57
= 57 30360
imp 30361 95
all 30362
imp 30363 95
imp 30364 95
imp 30358 30365
imp 30366 95
* 174 57
s 30368
= 10 30369
imp 30370 95
all 30371
imp 30372 95
* 0 30369
+ 30374 8
= 57 30375
imp 30376 95
all 30377
imp 30378 95
imp 30379 95
imp 30373 30380
imp 30381 95
* 262 57
s 30383
= 12032 30384
imp 30385 95
all 30386
imp 30387 95
* 0 30384
+ 30389 12030
= 57 30390
imp 30391 95
all 30392
imp 30393 95
imp 30394 95
imp 30388 30395
imp 30396 95
imp 30382 30397
imp 242 30398
all 30399
all 30400
imp 30367 95
imp 30401 30402
imp 30403 95
imp 30404 95
imp 30367 30405
imp 30406 95
spec 30350 57 2665
+ 222 1
= 30409 30354
spec 30356 1 2665
= 30409 0
= 0 30354
= 30354 0
= 30354 199
refl 30354
law 30416
subst 30415 17026 57 18701 30417
subst 30414 222 1357 8212 30418
subst 30413 30354 1357 30419 30417
= 30409 2
refl 30409
law 30422
subst 30421 222 1357 8212 30423
subst 30412 8182 1357 8186 30424
subst 30412 1357 30354 30420 30425
mp 30410 30411 30426
intro 30427
mp 30358 2665 30428
* 1 30354
+ 30430 57
= 57 30431
spec 30362 1 2665
= 0 30431
= 30431 0
= 30431 1335
= 30430 0
* 1 1357
spec 55 1357 2665
= 30430 54
refl 30430
law 30441
subst 30440 30354 1357 30419 30442
subst 30437 30438 1 30439 30443
refl 30431
law 30445
subst 30436 30430 1 30444 30446
subst 30435 4919 57 4920 30447
subst 30434 30431 57 30448 30446
mp 30432 30433 30449
intro 30450
mp 30364 30429 30451
intro 30452
mp 30367 2665 30453
mp 30401 2665 23770
mp 30367 30455 30453
intro 30456
mp 30404 30454 30457
intro 30458
mp 30407 30408 30459
intro 30460
mp 30352 30353 30461
intro 30462
gen 30463
mp 294 30311 30464
intro 30465
spec 21653 0 21654
spec 27202 8 30467
spec 22685 0 22686
mp 114 30469 2665
mp 193 30470 2665
mp 192 30468 30471
mp 210 30472 2665
mp 23751 23752 30473
intro 30474
dne 30475
intro 30476
intro 30477
gen 30478
gen 30479
mp 221 30466 30480
intro 30481
mp 198 29565 2665
spec 1824 0 2665
+ 624 8
= 30485 0
= 0 139
refl 141
law 30488
subst 30487 141 20 2665 30489
subst 1865 20 141 30490 11878
= 30485 134
+ 57 19151
+ 118 199
+ 133 9
= 0 30495
= 30495 0
+ 133 6715
= 30498 0
+ 57 18948
= 30500 295
spec 12459 0 12460
refl 21197
law 30503
subst 30501 119 19151 30502 30504
+ 133 295
+ 57 134
= 30506 30507
spec 18903 57 18904
spec 30508 0 30509
subst 30499 21197 30493 30505 30510
= 30495 134
refl 30494
law 30513
subst 30512 199 295 9108 30514
subst 30497 21196 30493 30511 30515
subst 30496 30494 30493 30516 30514
+ 12430 0
+ 12432 8
= 30519 0
+ 12432 0
= 30521 30507
spec 7338 118 7339
spec 30522 0 30523
subst 30520 21197 30493 30505 30524
= 30485 16
refl 728
law 30527
subst 30526 362 12430 12481 30528
subst 30486 30518 30493 30525 30529
subst 30486 30493 30494 30517 30530
subst 30492 199 8 11927 30531
subst 30486 141 20 30491 30532
mp 27197 30484 30533
intro 30534
mp 1826 2665 30535
intro 30536
gen 30537
mp 202 30483 30538
intro 30539
dne 30540
mp 27200 2665 30541
intro 30542
= 118 119
subst 30544 1 0 11839 20974
subst 11266 28 8 2665 30545
mp 40 2665 30546
intro 30547
dne 30548
mp 27200 2665 30549
intro 30550
mp 198 30543 30551
intro 30552
dne 30553
mp 27200 2665 30554
intro 30555
gen 30556
mp 113 2665 30557
intro 30558
dne 30559
intro 30560
intro 30561
gen 30562
gen 30563
mp 217 30482 30564
intro 30565
= 11 174
imp 30567 95
all 30568
imp 30569 95
imp 1819 30570
all 30571
imp 212 30572
all 30573
imp 103 95
imp 30575 29892
all 30576
ind 212
mp 103 2665 11774
intro 30579
dne 30580
intro 30581
gen 30582
mp 30577 30578 30583
= 28 362
imp 30585 95
all 30586
imp 30587 95
spec 181 0 2665
spec 180 20 30589
imp 29949 427
spec 30591 0 2665
imp 698 11518
spec 181 20 2665
spec 30593 0 30594
mp 127 30595 2665
subst 11490 199 8 11927 30596
mp 27200 2665 30597
intro 30598
mp 351 30592 30599
mp 343 30590 30600
subst 29945 199 8 11927 30601
mp 30588 2665 30602
intro 30603
gen 30604
mp 202 30483 30605
intro 30606
dne 30607
mp 30570 2665 30608
intro 30609
spec 103 9 2665
subst 29875 1 0 11839 30611
mp 30570 2665 30612
intro 30613
mp 198 30610 30614
intro 30615
dne 30616
intro 30617
gen 30618
intro 30619
gen 30620
mp 30574 30584 30621
mp 213 30566 30622
intro 30623
= 199 1
imp 30625 95
= 9 199
imp 30627 95
all 30628
imp 30629 95
imp 30626 30630
imp 204 30631
all 30632
= 1 1
imp 30634 95
= 1 199
imp 30636 95
all 30637
imp 30638 95
imp 30635 30639
ind 204
mp 30634 2665 2679
intro 30642
dne 30643
intro 30644
mp 30640 30641 30645
= 199 199
spec 30628 0 2665
refl 199
law 30649
mp 30647 30648 30650
intro 30651
intro 30652
intro 30653
gen 30654
mp 30633 30646 30655
mp 205 30624 30656
intro 30657
mp 192 30468 2665
spec 116 0 2665
spec 115 8 30660
subst 1885 8 0 2665 11829
mp 11836 30661 30662
mp 210 30659 30663
mp 23751 23752 30664
intro 30665
intro 30666
gen 30667
gen 30668
mp 196 30658 30669
intro 30670
nz 0
law 30672
+ 8 199
= 30674 9094
+ 0 9
= 30676 2
= 9 1
imp 30677 30678
+ 0 174
= 30680 16
= 174 8
imp 30681 30682
all 30683
spec 49 199 2665
spec 30684 1 30685
spec 30679 8 30686
+ 20 9
= 30688 0
= 0 20543
refl 9094
law 30691
subst 30690 9094 8 28123 30692
subst 28102 8 9094 30693 2665
+ 20 6715
= 30695 0
+ 20 295
= 30697 28111
spec 18534 57 18535
spec 30698 0 30699
subst 30696 7336 28099 28109 30700
= 30688 28
refl 30674
law 30703
subst 30702 199 295 9108 30704
subst 30689 18669 28099 30701 30705
subst 30689 28099 10 28138 30706
subst 30689 10 9094 30694 30707
mp 30675 30687 30708
mp 30625 30673 30709
mp 95 2665 30710
intro 30711
gen 30712
mp 185 2665 30713
intro 30714
dne 30715
intro 30716
gen 30717
mp 188 30671 30718
intro 30719
spec 11553 0 2665
+ 362 8
= 30722 199
= 0 141
refl 28
law 30725
subst 30724 28 8 2665 30726
subst 1885 8 28 30727 11829
= 30722 0
+ 57 45
s 28
s 141
= 0 30732
= 30732 0
+ 45 57
+ 18885 57
= 30736 0
+ 0 17911
spec 18670 20 18672
+ 0 20539
+ 8 12458
= 30741 11
refl 30740
law 30743
subst 30742 20539 17911 20540 30744
+ 18885 0
= 30746 18532
spec 25 20 18766
spec 30747 57 30748
subst 30737 30740 30738 30745 30749
subst 30737 30738 30730 30739 30750
s 45
= 0 30736
+ 45 1
s 30754
+ 18885 1
s 30756
= 30757 199
add0 45
law 30759
refl 30755
law 30761
subst 30758 30754 45 30760 30762
addS 45 1
law 30764
subst 30737 30755 30752 30763 30765
refl 30735
law 30767
subst 30753 30735 30752 30766 30768
= 30732 199
refl 30731
law 30771
subst 30770 28 45 19154 30772
subst 30734 30752 30735 30769 30773
subst 30734 30735 30730 30751 30774
subst 30733 30731 30730 30775 30772
+ 12430 8
= 30777 0
+ 57 141
= 30779 295
refl 28111
law 30781
subst 30780 28 45 19154 30782
= 30518 21197
spec 7338 20 7339
spec 30784 0 30785
subst 30778 28111 30730 30783 30786
= 30722 16
refl 175
law 30789
subst 30788 174 17911 20557 30790
subst 30729 28110 30730 30787 30791
subst 30729 30730 30731 30776 30792
subst 30723 28 8 30728 30793
mp 176 30721 30794
intro 30795
mp 11555 2665 30796
intro 30797
gen 30798
mp 113 2665 30799
intro 30800
dne 30801
intro 30802
gen 30803
gen 30804
mp 182 30720 30805
intro 30806
spec 136 0 2665
+ 119 8
= 30809 21
= 18949 119
= 18948 118
imp 30811 30812
= 23236 11
= 23235 8
imp 30814 30815
all 30816
spec 43 119 2665
spec 30817 20 30818
spec 30813 8 30819
+ 18948 20
= 30821 0
+ 139 8
= 0 30823
= 30823 0
+ 18888 8
= 30826 0
+ 8 19151
spec 35 118 18536
+ 20 18948
= 30830 28
refl 18532
law 30832
subst 30831 119 19151 30502 30833
+ 18888 0
= 30835 18898
spec 9886 118 9887
spec 30836 0 30837
subst 30827 18532 30828 30834 30838
subst 30827 30828 18886 30829 30839
= 30823 16
refl 165
law 30842
subst 30841 141 18885 18922 30843
subst 30825 30746 18886 30840 30844
subst 30824 165 18886 30845 30843
+ 19151 8
+ 8 133
+ 30848 20
= 30849 0
+ 30848 0
= 30851 18843
spec 25 118 18766
spec 30852 8 30853
subst 30850 18919 18886 18925 30854
= 30821 45
refl 30809
law 30857
subst 30856 119 19151 30502 30858
subst 30822 30847 18886 30855 30859
subst 30822 18886 165 30846 30860
subst 30822 165 21 2665 30861
mp 30810 30820 30862
mp 120 30808 30863
intro 30864
mp 138 2665 30865
intro 30866
gen 30867
mp 168 2665 30868
intro 30869
dne 30870
intro 30871
gen 30872
gen 30873
gen 30874
mp 173 30807 30875
intro 30876
= 12373 152
imp 30878 95
all 30879
imp 30880 95
= 1316 1071
imp 30882 95
all 30883
imp 30884 95
+ 12030 11050
+ 1071 30886
= 30887 152
spec 30883 30886 2665
+ 12048 70
+ 1118 30890
= 30891 1021
= 0 25529
refl 538
law 30894
subst 30893 538 133 2665 30895
subst 11083 133 538 30896 11676
* 25529 8
+ 12048 30898
+ 1118 30899
* 25529 0
= 30900 30901
= 0 18948
refl 119
law 30904
subst 30903 119 20 2665 30905
subst 1865 20 119 30906 11878
= 30900 0
+ 12030 860
+ 10026 30909
+ 70 30910
* 538 119
* 25529 18948
= 0 30913
= 30913 0
+ 8 258
* 30916 19151
+ 20 575
* 30918 30848
= 30919 0
+ 70 12030
+ 10026 860
+ 30921 30922
+ 12078 12048
+ 900 22131
+ 30924 30925
= 30926 0
+ 12030 30922
+ 70 30928
+ 12048 30925
+ 12078 30930
= 30931 26323
+ 12048 20088
+ 900 12287
= 30933 30934
spec 28538 10026 28539
spec 30935 860 30936
refl 30929
law 30938
subst 30932 30928 30910 30937 30939
+ 30924 0
+ 12078 12287
= 30941 30942
spec 26427 12030 26428
spec 30943 30922 30944
subst 30927 30929 30911 30940 30945
* 8 19151
* 258 19151
+ 30947 30948
* 20 30848
* 575 30848
+ 30950 30951
= 30952 0
+ 30921 30948
+ 30924 30951
= 30955 30941
= 30951 0
+ 11085 1071
+ 11309 1118
= 30959 0
+ 10026 1071
+ 900 1118
= 30962 20088
spec 26148 118 26149
refl 30961
law 30965
subst 30963 1071 860 30964 30966
+ 0 1118
= 30959 30968
refl 30958
law 30970
subst 30969 11085 10026 26150 30971
subst 30960 30961 30922 30967 30972
* 582 11
+ 8912 28652
= 30974 30975
all 30976
spec 80 258 2665
spec 30977 0 30978
spec 20530 118 30979
subst 30957 30958 30922 30973 30980
refl 30954
law 30982
subst 30956 30948 30922 30981 30983
+ 0 30951
= 30952 30985
= 30950 0
+ 65 12030
+ 75 12048
= 30989 12288
refl 30988
law 30991
subst 30990 65 70 9044 30992
spec 9080 0 9081
spec 78 118 30994
subst 30987 30988 30921 30993 30995
refl 30949
law 30997
subst 30986 30947 30921 30996 30998
subst 30953 30954 30923 30984 30999
* 30918 0
+ 76 20528
= 31001 31002
* 141 0
+ 317 65
= 31004 31005
all 31006
spec 86 8 2665
spec 31007 258 31008
spec 31003 19151 31009
subst 30920 30949 30923 31000 31010
subst 30920 30923 30911 30946 31011
* 30916 119
* 30918 18948
= 31014 31001
refl 31013
law 31016
subst 31015 119 19151 30502 31017
* 0 18948
= 30913 31019
spec 25821 8 25822
refl 30912
law 31022
subst 31020 538 30916 31021 31023
subst 30915 31013 30917 31018 31024
subst 30915 30917 30911 31012 31025
subst 30914 30912 30911 31026 31023
+ 10026 12030
+ 70 31028
+ 860 31029
+ 900 12048
+ 12078 31031
+ 22131 31032
= 31033 0
+ 860 31028
+ 70 31035
+ 22131 31031
+ 12078 31037
= 31038 26323
= 31037 0
+ 860 12030
+ 10026 31041
+ 22131 12048
+ 900 31043
= 31044 20088
+ 22131 0
+ 0 22131
= 31046 31047
spec 18 860 2665
spec 31048 12030 31049
refl 31042
law 31051
subst 31045 31041 30909 31050 31052
+ 22131 20088
+ 900 31046
= 31054 31055
+ 19433 11
+ 19433 0
+ 8 31058
= 31057 31059
all 31060
spec 37 860 2665
spec 31061 10026 31062
spec 31056 12030 31063
subst 31040 31042 30910 31053 31064
refl 31036
law 31066
subst 31039 31035 30910 31065 31067
+ 22131 26323
+ 12078 31046
= 31069 31070
spec 31061 70 31062
spec 31071 31028 31072
subst 31034 31036 30911 31068 31073
* 538 0
+ 12030 31075
+ 860 31076
+ 22131 30899
= 31078 31046
= 30899 0
+ 70 10026
+ 12030 31081
+ 12078 900
+ 12048 31083
= 31084 0
+ 12030 10026
+ 70 31086
+ 12048 900
+ 12078 31088
= 31089 26323
spec 12289 10026 12290
refl 31087
law 31092
subst 31090 31086 31028 31091 31093
+ 12048 26323
= 31095 30942
spec 28538 70 28539
spec 31096 10026 31097
subst 31085 31087 31029 31094 31098
= 30899 12287
= 30898 0
* 30916 0
* 30918 8
= 31103 0
+ 65 11085
+ 75 11309
= 31106 0
+ 70 11085
+ 12078 11309
= 31109 26323
refl 31108
law 31111
subst 31110 11085 10026 26150 31112
= 31106 26154
refl 31105
law 31115
subst 31114 65 70 9044 31116
subst 31107 31108 31081 31113 31117
spec 31003 0 31009
subst 31104 31105 31081 31118 31119
= 30898 70
refl 31075
law 31122
subst 31121 538 30916 31021 31123
subst 31101 31102 31081 31120 31124
refl 31076
law 31126
subst 31100 31075 31081 31125 31127
subst 31080 31082 31029 31099 31128
refl 31077
law 31130
subst 31079 31076 31029 31129 31131
+ 0 30899
= 30900 31133
+ 1071 31076
refl 31135
law 31136
subst 31134 1071 860 30964 31137
subst 30908 31077 31030 31132 31138
subst 30908 31030 30911 31074 31139
subst 30908 30911 30912 31027 31140
subst 30902 119 20 30907 31141
subst 30892 538 133 30897 31142
mp 30888 30889 31143
intro 31144
mp 30885 2665 31145
intro 31146
gen 31147
mp 122 2665 31148
intro 31149
dne 31150
mp 30881 2665 31151
intro 31152
gen 31153
mp 137 2665 31154
intro 31155
dne 31156
intro 31157
intro 31158
gen 31159
gen 31160
gen 31161
gen 31162
mp 164 30877 31163
intro 31164
+ 21162 0
= 31166 139
imp 31167 95
all 31168
imp 31169 95
+ 1074 0
= 31171 21162
imp 31172 95
all 31173
imp 31174 95
+ 21162 11
= 31176 139
spec 31173 11 2665
+ 1074 21
= 31179 19151
+ 25529 0
= 31179 31181
= 31179 0
+ 8 21192
+ 0 31184
+ 538 119
+ 25529 18948
= 0 31187
= 31187 0
+ 30916 19151
+ 30918 30848
= 31191 0
+ 0 21192
+ 8 31193
spec 35 21192 18536
+ 258 19151
+ 8 31196
+ 575 30848
+ 20 31198
= 31199 28
= 31198 0
+ 0 21162
+ 8 1074
= 31203 11
spec 25821 118 25822
refl 31202
law 31206
subst 31204 21162 21192 31205 31207
+ 8 8907
= 8597 31209
all 31210
spec 37 258 2665
spec 31211 0 31212
spec 10135 118 31213
subst 31201 31202 31193 31208 31214
refl 31197
law 31216
subst 31200 31196 31193 31215 31217
+ 30918 0
+ 20 6414
= 31219 31220
spec 9886 258 9887
spec 31221 19151 31222
subst 31192 31197 31194 31218 31223
subst 31192 31194 31185 31195 31224
+ 30916 119
+ 30918 18948
= 31227 31219
refl 31226
law 31229
subst 31228 119 19151 30502 31230
+ 0 18948
= 31187 31232
refl 31186
law 31234
subst 31233 538 30916 31021 31235
subst 31189 31226 31190 31231 31236
subst 31189 31190 31185 31225 31237
subst 31188 31186 31185 31238 31235
+ 21192 16
+ 133 575
+ 31241 18824
= 31242 0
+ 0 30916
+ 118 31244
+ 8 30918
+ 133 31246
= 31247 0
+ 118 30916
+ 0 31249
+ 133 30918
+ 8 31251
= 31252 11
spec 18899 258 18905
refl 31250
law 31255
subst 31253 31249 31184 31254 31256
spec 18844 30916 18910
subst 31248 31250 31185 31257 31258
+ 258 16
+ 118 31260
+ 575 18824
+ 133 31262
= 31263 134
= 31262 0
+ 0 538
+ 8 25529
= 31267 11
refl 31266
law 31269
subst 31268 538 30916 31021 31270
spec 10135 8 31213
subst 31265 31266 31244 31271 31272
refl 31261
law 31274
subst 31264 31260 31244 31273 31275
+ 31241 0
+ 133 6414
= 31277 31278
spec 18936 258 18937
spec 31279 16 31280
subst 31243 31261 31245 31276 31281
subst 31243 31245 31185 31259 31282
+ 21192 11
+ 31241 21
= 31285 31277
refl 31284
law 31287
subst 31286 11 16 18541 31288
= 31179 18973
refl 31176
law 31291
subst 31290 21162 21192 31205 31292
subst 31183 31284 31240 31289 31293
subst 31183 31240 31185 31283 31294
subst 31183 31185 31186 31239 31295
subst 31182 119 20 30907 31296
subst 31180 538 133 30897 31297
mp 31177 31178 31298
intro 31299
mp 31175 2665 31300
intro 31301
gen 31302
mp 122 2665 31303
intro 31304
dne 31305
mp 31170 2665 31306
intro 31307
gen 31308
mp 137 2665 31309
intro 31310
dne 31311
intro 31312
intro 31313
gen 31314
gen 31315
gen 31316
gen 31317
mp 151 31165 31318
intro 31319
= 18842 20
spec 11536 11 2665
+ 258 21
= 31323 0
= 31323 16
= 0 23235
subst 31326 18948 118 2665 23361
refl 118
law 31328
subst 11014 118 18948 31327 31329
+ 0 30848
+ 23235 8
= 0 31332
= 31332 0
+ 23523 8
= 31335 0
+ 8 11662
spec 35 133 18536
+ 20 538
= 31339 28
spec 19399 0 19400
refl 18843
law 31342
subst 31340 134 11662 31341 31343
+ 23523 0
= 31345 10132
spec 9886 133 9887
spec 31346 0 31347
subst 31336 18843 31337 31344 31348
subst 31336 31337 31331 31338 31349
= 31332 16
spec 19399 8 19400
refl 18949
law 31353
subst 31351 18948 30848 31352 31354
subst 31334 30851 31331 31350 31355
subst 31333 18949 31331 31356 31354
+ 133 16
+ 258 18824
= 31359 0
+ 8 23235
= 31361 11
refl 31232
law 31363
subst 31362 18948 30848 31352 31364
spec 10136 0 10137
spec 18902 8 31366
subst 31360 31232 31331 31365 31367
= 31323 9383
refl 18842
law 31370
subst 31369 11 16 18541 31371
subst 31324 31358 31331 31368 31372
subst 31324 31331 18949 31357 31373
subst 31325 18948 118 31330 31374
subst 31324 119 20 30907 31375
mp 31321 31322 31376
intro 31377
mp 11538 2665 31378
intro 31379
gen 31380
mp 122 2665 31381
intro 31382
dne 31383
mp 25226 2665 31384
intro 31385
gen 31386
mp 122 2665 31387
intro 31388
dne 31389
intro 31390
intro 31391
gen 31392
gen 31393
gen 31394
mp 132 31320 31395
intro 31396
= 9094 0
spec 112 1 2665
= 20543 0
subst 31400 8 0 2665 28123
mp 31398 31399 31401
intro 31402
intro 31403
gen 31404
gen 31405
mp 117 31397 31406
intro 31407
= 1335 199
spec 106 57 2665
= 0 9
subst 31411 199 295 9108 30650
subst 9092 295 199 31412 9089
mp 31409 31410 31413
intro 31414
gen 31415
mp 109 31408 31416
intro 31417
spec 101 0 2665
mp 6 31419 11207
intro 31420
gen 31421
mp 104 31418 31422
intro 31423
spec 96 1 2665
mp 3 31425 9098
intro 31426
gen 31427
mp 99 31424 31428
intro 31429
* 75 199
* 20 2129
= 31431 31432
imp 90 31433
all 31434
* 65 1
* 8 51
= 31436 31437
ind 90
* 75 1
= 31440 0
* 8 1
= 13962 76
= 0 31442
mul0 0
law 31445
refl 51
law 31447
subst 31444 51 1 31446 31448
refl 31442
law 31450
subst 31443 1 51 31449 31451
= 0 13962
mul0 8
law 31454
subst 31453 31442 1 31455 31451
subst 11176 31442 31437 31452 31456
mul0 65
law 31458
subst 31441 1 31437 31457 31459
mp 31438 31439 31460
* 412 9
= 31462 0
+ 88 75
* 412 8
+ 31465 412
= 31466 0
+ 89 75
+ 28758 412
= 31469 0
* 20 2130
* 118 9038
= 31472 317
= 0 9035
mulS 8 0
law 31475
subst 31474 2129 2130 31476 9110
refl 31471
law 31478
subst 31473 2130 2129 31477 31479
= 0 31472
* 118 1850
+ 28758 317
= 31482 31483
spec 18509 65 18510
spec 31484 8 31485
subst 31481 31471 31468 31486 31479
subst 31470 31471 31432 31480 31487
= 31466 18497
refl 31464
law 31490
subst 31489 88 89 2665 31491
subst 31467 31468 31432 31488 31492
mulS 75 0
law 31494
subst 31463 31464 31432 31493 31495
intro 31496
gen 31497
mp 31435 31461 31498
gen 31499
gen 31500
mp 93 31430 31501
intro 31502
* 1343 8
= 31504 0
* 0 21
* 8 1343
= 31507 0
+ 9041 70
+ 12030 12078
= 31510 0
+ 76 70
+ 154 12078
= 31513 11906
spec 72 0 2665
spec 71 8 31515
refl 31512
law 31517
subst 31514 70 65 31516 31518
+ 0 12078
= 31510 31520
spec 71 20 31515
refl 31509
law 31523
subst 31521 9041 76 31522 31524
subst 31511 31512 83 31519 31525
* 8 119
+ 12030 65
= 31527 31528
spec 79 20 25769
spec 31529 8 31530
subst 31508 31509 83 31526 31531
* 1343 0
* 0 1343
= 31533 31534
spec 72 21 2665
spec 31535 0 31536
subst 31505 31506 83 31532 31537
gen 31538
gen 31539
gen 31540
mp 87 31503 31541
intro 31542
* 20 30674
* 20 199
+ 75 31545
= 31544 31546
imp 78 31547
all 31548
* 8 2
+ 65 31442
= 31550 31551
ind 78
* 20 9094
= 31554 0
= 75 0
+ 65 1
+ 75 1
= 31558 1850
refl 31557
law 31560
subst 31559 1 31442 31456 31561
= 0 31558
add0 65
law 31564
subst 31563 31557 65 31565 31561
subst 31556 31557 31551 31562 31566
= 31554 76
refl 31550
law 31569
subst 31568 2 0 9098 31570
subst 31555 65 31551 31567 31571
mp 31552 31553 31572
* 118 30688
= 31574 0
* 20 12
s 21
* 118 31577
= 31578 0
+ 74 20
* 118 21
+ 31581 118
= 31582 0
+ 77 20
+ 412 154
+ 31585 118
= 31586 0
+ 76 20
+ 75 31588
+ 154 118
+ 412 31590
= 31591 1840
* 118 9
= 0 31593
mulS 20 0
law 31595
refl 31545
law 31597
subst 31594 31545 31588 31596 31598
refl 31589
law 31600
subst 31592 31588 31545 31599 31601
+ 31585 0
+ 412 11906
= 31603 31604
+ 11270 0
+ 1908 11
= 31606 31607
all 31608
spec 26 75 2665
spec 31609 76 31610
spec 31605 20 31611
subst 31587 31589 31546 31602 31612
= 31582 19151
refl 31580
law 31615
subst 31614 74 77 2665 31616
subst 31583 31584 31546 31613 31617
mulS 20 11
law 31619
subst 31579 31580 31546 31618 31620
= 31574 317
addS 8 0
law 31623
refl 31544
law 31625
subst 31622 30674 12 31624 31626
subst 31575 31576 31546 31621 31627
intro 31628
gen 31629
mp 31549 31573 31630
gen 31631
gen 31632
mp 81 31543 31633
intro 31634
= 2129 29583
imp 71 31636
all 31637
= 51 54
ind 71
= 31442 0
= 0 11210
spec 55 0 2665
refl 54
law 31644
subst 31642 54 1 31643 31645
subst 31641 1 54 31646 31446
mp 31639 31640 31647
= 9038 0
* 9 20
= 0 31650
spec 68 0 2665
spec 67 8 31652
refl 29583
law 31654
subst 31651 29583 9037 31653 31655
subst 9040 65 70 2665 9046
subst 31649 9037 29583 31656 31657
subst 9036 2130 29583 31658 31476
intro 31659
gen 31660
mp 31638 31648 31661
gen 31662
mp 73 31635 31663
intro 31664
* 9 199
+ 2129 199
= 31666 31667
imp 67 31668
all 31669
+ 51 1
= 29701 31671
ind 67
= 29705 0
+ 31442 1
= 0 31675
add0 51
law 31677
refl 31671
law 31679
subst 31676 31671 51 31678 31680
subst 11176 51 31671 31681 31449
subst 31674 1 31671 31682 29709
mp 31672 31673 31683
* 174 9
= 31685 0
+ 11568 174
= 31687 0
+ 66 9
+ 75 8
+ 31690 174
= 31691 0
+ 66 8
s 31693
+ 31690 20
s 31695
= 31696 0
+ 2130 0
s 31698
+ 9038 8
s 31700
= 31701 0
+ 2130 199
+ 9038 9
= 31704 30676
refl 31703
law 31706
subst 31705 2130 2129 31477 31707
= 0 31704
addS 2130 0
law 31710
subst 31709 31703 31699 31711 31707
subst 31702 31703 31667 31708 31712
= 31696 199
+ 31690 0
+ 1850 8
= 31715 31716
+ 508 0
+ 1840 8
= 31718 31719
all 31720
spec 32 65 2665
spec 31721 0 31722
spec 31717 8 31723
refl 31694
law 31725
subst 31714 31693 31698 31724 31726
subst 31697 31699 31667 31713 31727
addS 66 8
law 31729
subst 31692 31694 31667 31728 31730
= 31687 30680
subst 31732 64 66 2665 29829
subst 31688 31689 31667 31731 31733
mulS 9 0
law 31735
subst 31686 29827 31667 31734 31736
intro 31737
gen 31738
mp 31670 31684 31739
gen 31740
mp 69 31665 31741
intro 31742
* 57 199
= 31744 199
imp 62 31745
all 31746
= 17028 1
ind 62
mul0 57
law 31750
mp 31748 31749 31751
* 57 9
= 31753 0
+ 61 57
+ 224 57
= 31756 0
+ 61 1
s 31758
+ 224 1
s 31760
= 31761 0
s 61
= 225 199
refl 31763
law 31765
subst 31764 61 0 2665 31766
= 31761 199
add0 61
law 31769
refl 31759
law 31771
subst 31768 31758 61 31770 31772
subst 31762 31763 199 31767 31773
addS 61 1
law 31775
subst 31757 31759 199 31774 31776
mulS 57 0
law 31778
subst 31754 31755 199 31777 31779
intro 31780
gen 31781
mp 31747 31752 31782
mp 63 31743 31783
intro 31784
= 9056 0
+ 51 0
+ 31442 8
= 31788 0
= 31788 16
refl 31787
law 31791
subst 31790 51 1 31446 31792
subst 31789 5 0 11207 31793
mulS 0 1
law 31795
subst 31786 31787 0 31794 31796
gen 31797
mp 60 31785 31798
intro 31799
* 1 199
= 31801 1
imp 55 31802
all 31803
* 1 1
= 31805 1
ind 55
mul0 1
law 31808
mp 31806 31807 31809
* 1 9
= 31811 0
+ 54 1
+ 11210 1
= 31814 0
add0 54
law 31816
subst 31815 54 1 2665 31817
mulS 1 0
law 31819
subst 31812 31813 1 31818 31820
intro 31821
gen 31822
mp 31804 31810 31823
mp 56 31800 31824
intro 31825
gen 31446
mp 53 31826 31827
intro 31828
= 119 28
imp 31830 13808
= 134 11
imp 31832 11290
all 31833
spec 43 20 2665
spec 31834 8 31835
spec 31831 0 31836
= 141 0
= 18885 0
spec 17 8 9088
subst 31839 16 11 31840 2665
subst 31838 45 11 31841 19154
mp 39 31837 31842
intro 31843
gen 31844
gen 31845
gen 31846
mp 50 31829 31847
intro 31848
+ 20 199
= 31850 30674
imp 31851 40
imp 41 31852
all 31853
= 9094 2
imp 31855 110
ind 41
subst 31400 2 0 9098 2665
subst 1925 9094 0 31858 30693
intro 31859
mp 31856 31857 31860
= 30731 12
inj 28 11
law 31863
+ 118 9
= 31865 0
subst 31866 30674 12 31624 2665
= 0 31865
addS 20 0
law 31869
refl 31850
law 31871
subst 31868 31850 30731 31870 31872
subst 30734 31850 12 31867 31873
mp 31862 31864 31874
mp 39 2665 31875
intro 31876
intro 31877
gen 31878
mp 31854 31861 31879
gen 31880
gen 31881
mp 44 31849 31882
intro 31883
+ 118 21
= 31885 0
+ 1343 8
= 31887 0
+ 18824 0
+ 18976 0
= 31890 18840
spec 9886 20 9887
spec 31891 0 31892
= 31887 16
spec 19152 8 19153
refl 22
law 31896
subst 31894 21 18824 31895 31897
subst 31888 31889 34 31893 31898
= 0 31887
+ 1343 0
= 31901 18839
spec 18951 8 18952
spec 31902 0 31903
subst 31900 22 23 31904 31897
subst 31886 22 34 31899 31905
gen 31906
gen 31907
gen 31908
mp 38 31884 31909
intro 31910
+ 20 16
+ 141 20
= 0 31913
spec 18951 0 18952
spec 9885 8 31915
refl 29
law 31917
subst 31914 29 31912 31916 31918
= 31885 119
refl 23
law 31921
subst 31920 11 16 18541 31922
subst 31886 31912 29 31919 31923
subst 31888 23 29 31924 31904
gen 31925
gen 31926
gen 31927
mp 33 31911 31928
intro 31929
+ 21 199
+ 20 30674
= 31931 31932
imp 24 31933
all 31934
+ 11 1
+ 8 2
= 31936 31937
ind 24
+ 21 1
= 31940 0
= 21 28
= 0 9094
refl 2
law 31944
subst 31943 2 0 9098 31945
refl 11
law 31947
subst 31942 0 2 31946 31948
add0 11
law 31950
subst 31941 11 31937 31949 31951
mp 31938 31939 31952
+ 1343 9
= 31954 0
s 22
s 31887
= 31957 0
s 23
s 31885
= 31960 0
+ 20 12
+ 118 31577
= 31963 119
= 0 30688
subst 31965 30674 12 31624 30704
refl 31962
law 31967
subst 31964 12 30674 31966 31968
= 0 31963
addS 20 11
law 31971
subst 31970 31962 31959 31972 31968
subst 31961 31962 31932 31969 31973
= 31957 199
refl 31956
law 31976
subst 31975 22 23 2665 31977
subst 31958 31959 31932 31974 31978
addS 21 0
law 31980
subst 31955 31956 31932 31979 31981
intro 31982
gen 31983
mp 31935 31953 31984
gen 31985
gen 31986
mp 27 31930 31987
intro 31988
= 30674 28094
imp 17 31990
all 31991
= 2 5
ind 17
+ 1 8
= 0 31995
refl 5
law 31997
subst 31996 5 0 11207 31998
subst 31398 0 5 31999 9098
mp 31993 31994 32000
= 31577 0
s 16
= 0 28097
spec 14 0 2665
spec 13 8 32005
subst 32004 28094 32003 32006 28143
= 31577 199
refl 12
law 32009
subst 32008 11 16 2665 32010
subst 32002 32003 28094 32007 32011
subst 30689 12 28094 32012 31624
intro 32013
gen 32014
mp 31992 32001 32015
gen 32016
mp 19 31989 32017
intro 32018
+ 9 199
s 30674
= 32020 32021
imp 13 32022
all 32023
+ 199 1
= 32025 9093
ind 13
+ 9 1
= 32028 0
subst 30627 0 2 31946 30650
add0 199
law 32031
subst 32029 199 9093 32030 32032
mp 32026 32027 32033
+ 174 9
= 32035 0
s 10
s 28100
= 32038 0
s 12
s 31577
= 32041 199
refl 32040
law 32043
subst 32042 12 30674 31966 32044
= 32038 199
refl 32037
law 32047
subst 32046 10 12 2665 32048
subst 32039 32040 32021 32045 32049
addS 9 0
law 32051
subst 32036 32037 32021 32050 32052
intro 32053
gen 32054
mp 32024 32034 32055
gen 32056
mp 15 32019 32057
intro 32058
+ 1 199
= 32060 199
imp 6 32061
all 32062
= 13990 1
ind 6
mp 32064 32065 13998
+ 1 9
= 32067 0
s 5
s 31995
= 32070 199
refl 32069
law 32072
subst 32071 5 0 2665 32073
addS 1 0
law 32075
subst 32068 32069 199 32074 32076
intro 32077
gen 32078
mp 32063 32066 32079
mp 7 32059 32080
intro 32081
gen 9098
mp 4 32082 32083"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))))))))))) → False)) → False) → ((∀ n6 : Nat, (((((n0 * n3) * n4) + n6) = n5) → False)) → False))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0)) → (((∃ n6 : Nat, (((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))) → (∃ n6 : Nat, ((((n0 * n3) * n4) + n6) = n5)))))))))))))))) :=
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
