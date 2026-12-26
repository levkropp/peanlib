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
= 65 292
* 23 50
* 294 86
+ 295 21
= 296 58
imp 297 25
all 298
imp 299 25
imp 293 300
imp 264 301
imp 227 302
imp 172 303
imp 78 304
imp 47 305
imp 28 306
all 307
all 308
all 309
all 310
all 311
all 312
s 292
= 65 314
imp 315 300
imp 264 316
imp 227 317
imp 172 318
imp 78 319
imp 47 320
imp 28 321
all 322
all 323
all 324
all 325
all 326
all 327
s 314
+ 329 21
= 330 29
imp 331 25
all 332
imp 333 25
s 329
s 335
s 336
s 337
s 338
s 339
= 143 340
imp 341 25
all 342
imp 343 25
imp 344 300
imp 334 345
imp 264 346
imp 227 347
imp 172 348
imp 78 349
imp 47 350
imp 28 351
all 352
all 353
all 354
all 355
all 356
all 357
+ 340 21
= 359 29
imp 360 25
all 361
imp 362 25
imp 363 300
imp 264 364
imp 227 365
imp 172 366
imp 78 367
imp 47 368
imp 28 369
all 370
all 371
all 372
all 373
all 374
all 375
imp 264 300
imp 227 377
imp 172 378
imp 78 379
imp 47 380
imp 28 381
all 382
all 383
all 384
all 385
all 386
all 387
imp 376 388
imp 358 389
imp 328 390
imp 313 391"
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
= 11 8
bot
imp 88 89
all 90
imp 91 89
all 92
= 5 8
imp 94 89
all 95
imp 96 89
all 97
= 8 0
= 28 8
imp 100 89
all 101
imp 102 89
imp 99 103
all 104
all 105
v n3
+ 107 0
= 108 20
imp 109 89
all 110
imp 111 89
= 108 8
imp 113 89
all 114
imp 115 89
imp 103 116
imp 112 117
all 118
all 119
all 120
v n4
+ 122 0
= 123 107
imp 124 89
all 125
imp 126 89
* 122 20
+ 128 0
* 107 8
= 129 130
imp 131 89
all 132
imp 133 89
imp 103 134
imp 127 135
all 136
all 137
all 138
all 139
s 20
+ 141 0
= 142 9
imp 143 89
all 144
imp 145 89
imp 103 146
all 147
all 148
= 10 8
imp 150 89
all 151
imp 152 89
imp 153 89
all 154
= 0 1
imp 156 89
s 0
= 8 158
imp 159 89
all 160
imp 161 89
imp 157 162
all 163
imp 103 89
= 11 20
imp 166 89
all 167
imp 168 89
imp 165 169
all 170
all 171
imp 99 89
= 142 8
imp 174 89
all 175
imp 176 89
imp 173 177
imp 103 178
all 179
all 180
= 10 20
imp 182 89
all 183
imp 184 89
imp 165 185
all 186
all 187
imp 177 89
imp 189 169
all 190
all 191
* 20 20
+ 193 0
= 194 107
imp 195 89
all 196
imp 197 89
* 8 8
+ 199 0
= 200 107
imp 201 89
all 202
imp 203 89
s 107
+ 205 0
* 9 9
= 206 207
imp 208 89
all 209
imp 210 89
imp 211 89
imp 204 212
imp 213 89
imp 214 103
imp 198 215
all 216
all 217
all 218
+ 0 57
= 158 220
all 221
s 57
* 223 107
+ 224 8
* 223 20
+ 226 0
+ 225 227
+ 107 20
* 223 229
+ 230 11
= 228 231
all 232
all 233
all 234
all 235
* 223 0
+ 237 223
* 223 220
+ 239 1
= 238 240
all 241
+ 57 57
* 223 57
+ 244 1
= 243 245
= 223 245
+ 245 57
+ 244 57
= 248 249
s 223
= 251 249
+ 249 57
* 223 245
+ 254 1
= 253 255
s 251
= 257 255
+ 255 57
+ 254 57
= 259 260
s 257
= 262 260
+ 260 57
* 223 249
+ 265 1
= 264 266
s 262
= 268 266
+ 266 57
+ 265 57
= 270 271
s 268
= 273 271
+ 271 57
* 223 255
+ 276 1
= 275 277
s 273
= 279 277
+ 277 57
+ 276 57
= 281 282
s 279
= 284 282
+ 282 57
* 223 260
+ 287 1
= 286 288
s 284
= 290 288
+ 288 57
+ 287 57
= 292 293
s 290
= 295 293
+ 293 57
* 223 266
+ 298 1
= 297 299
s 295
= 301 299
+ 299 57
+ 298 57
= 303 304
s 301
= 306 304
+ 304 57
* 223 271
+ 309 1
= 308 310
s 306
= 312 310
+ 310 57
+ 309 57
= 314 315
s 312
= 317 315
+ 315 57
* 223 277
+ 320 1
= 319 321
s 317
= 323 321
+ 321 57
+ 320 57
= 325 326
s 323
= 328 326
+ 326 57
* 223 282
+ 331 1
= 330 332
s 328
= 334 332
+ 332 57
+ 331 57
= 336 337
s 334
= 339 337
+ 337 57
* 223 288
+ 342 1
= 341 343
s 339
= 345 343
+ 343 57
+ 342 57
= 347 348
s 345
= 350 348
+ 348 57
* 223 293
+ 353 1
= 352 354
s 350
= 356 354
+ 354 57
+ 353 57
= 358 359
s 356
= 361 359
+ 359 57
* 223 299
+ 364 1
= 363 365
s 361
= 367 365
+ 365 57
+ 364 57
= 369 370
s 367
= 372 370
+ 370 57
* 223 304
+ 375 1
= 374 376
s 372
= 378 376
+ 376 57
+ 375 57
= 380 381
s 378
= 383 381
+ 381 57
* 223 310
+ 386 1
= 385 387
s 383
= 389 387
+ 387 57
+ 386 57
= 391 392
s 389
= 394 392
+ 392 57
* 223 315
+ 397 1
= 396 398
s 394
= 400 398
+ 398 57
+ 397 57
= 402 403
s 400
= 405 403
+ 403 57
* 223 321
+ 408 1
= 407 409
s 405
= 411 409
* 223 8
+ 413 0
* 20 414
* 223 75
+ 416 76
= 415 417
all 418
all 419
all 420
* 409 245
* 223 409
+ 423 1
= 422 424
* 409 255
* 223 424
+ 427 1
= 426 428
* 409 277
* 223 428
+ 431 1
= 430 432
* 409 321
* 223 432
+ 435 1
= 434 436
* 409 409
* 223 436
+ 439 1
= 438 440
* 245 245
= 442 255
* 245 255
= 444 277
* 245 277
= 446 321
* 245 321
= 448 409
* 245 409
= 450 424
* 245 424
= 452 428
* 245 428
= 454 432
* 245 432
= 456 436
* 245 436
= 458 440
+ 436 0
= 460 20
imp 461 89
all 462
imp 463 89
= 200 226
imp 465 89
all 466
imp 467 89
s 226
+ 469 0
= 470 207
imp 471 89
all 472
imp 473 89
imp 474 89
imp 468 475
imp 476 89
+ 411 0
= 478 8
imp 479 89
all 480
imp 481 89
imp 477 482
imp 464 483
all 484
all 485
= 122 411
imp 487 89
v n6
* 489 107
* 490 20
+ 491 0
= 492 8
imp 493 89
all 494
imp 495 89
hyp
s 411
+ 498 0
v n5
= 499 500
imp 501 89
all 502
imp 503 89
= 122 498
imp 505 89
s 498
+ 507 0
= 508 500
imp 509 89
all 510
imp 511 89
s 500
+ 513 0
s 507
s 515
s 516
s 517
s 518
s 519
= 514 520
imp 521 89
all 522
imp 523 89
imp 524 89
+ 520 0
= 526 500
imp 527 89
all 528
imp 529 89
+ 223 0
* 57 8
s 532
= 531 533
imp 534 89
all 535
imp 536 89
* 0 533
+ 538 57
= 20 539
imp 540 89
all 541
imp 542 89
imp 543 89
imp 537 544
imp 545 89
v n10
= 142 547
imp 548 89
all 549
imp 550 89
* 141 107
s 552
= 10 553
imp 554 89
all 555
imp 556 89
* 0 553
+ 558 8
= 122 559
imp 560 89
all 561
imp 562 89
imp 563 89
imp 557 564
imp 565 89
* 8 257
s 567
+ 568 0
s 141
* 570 107
s 571
= 569 572
imp 573 89
all 574
imp 575 89
* 0 572
+ 577 567
= 122 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 576 583
imp 584 89
imp 566 585
imp 551 586
all 587
all 588
v n8
s 590
* 591 8
s 592
= 206 593
imp 594 89
all 595
imp 596 89
* 0 593
+ 598 107
= 20 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 597 604
imp 605 89
imp 606 89
imp 589 607
imp 608 89
imp 609 89
imp 546 610
imp 611 89
imp 612 89
all 613
imp 614 89
imp 615 89
all 616
imp 617 89
= 142 590
imp 619 89
all 620
imp 621 89
imp 622 586
all 623
all 624
s 122
+ 626 0
s 489
* 628 8
s 629
= 627 630
imp 631 89
all 632
imp 633 89
* 0 630
+ 635 122
= 20 636
imp 637 89
all 638
imp 639 89
imp 640 89
imp 634 641
imp 642 89
imp 643 89
imp 625 644
imp 645 89
imp 646 89
imp 546 647
imp 648 89
imp 649 89
all 650
imp 651 89
imp 652 89
all 653
imp 654 89
v n9
= 142 656
imp 657 89
all 658
imp 659 89
* 223 547
* 8 661
s 662
+ 663 0
= 664 572
imp 665 89
all 666
imp 667 89
+ 577 662
= 122 669
imp 670 89
all 671
imp 672 89
imp 673 89
imp 668 674
imp 675 89
imp 566 676
imp 660 677
all 678
all 679
v n7
s 681
* 682 8
s 683
= 514 684
imp 685 89
all 686
imp 687 89
* 0 684
+ 689 500
= 20 690
imp 691 89
all 692
imp 693 89
imp 694 89
imp 688 695
imp 696 89
imp 697 89
imp 680 698
imp 699 89
imp 700 89
imp 546 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 89
all 707
imp 708 89
= 251 1
= 107 1
imp 710 711
+ 57 0
= 713 251
imp 714 89
all 715
imp 716 89
= 10 251
imp 718 89
all 719
imp 720 89
* 251 122
+ 722 0
* 223 489
= 723 724
imp 725 89
imp 721 726
imp 727 89
imp 728 89
all 729
imp 730 89
imp 717 731
imp 732 89
imp 712 733
imp 734 89
* 500 500
+ 736 0
= 737 724
imp 738 89
all 739
imp 740 89
s 724
+ 742 0
* 513 513
= 743 744
imp 745 89
all 746
imp 747 89
imp 748 89
imp 741 749
imp 750 89
= 460 489
imp 752 89
all 753
imp 754 89
= 460 681
imp 756 89
all 757
imp 758 89
* 489 489
+ 760 0
* 223 681
= 761 762
imp 763 89
all 764
imp 765 89
s 762
+ 767 0
* 628 628
= 768 769
imp 770 89
all 771
imp 772 89
imp 773 89
imp 766 774
imp 775 89
= 122 1
imp 710 777
* 251 500
+ 779 0
= 780 762
imp 781 89
imp 721 782
imp 783 89
imp 784 89
all 785
imp 786 89
imp 717 787
imp 788 89
imp 778 789
imp 790 89
v n11
* 223 792
* 8 793
s 794
+ 795 0
= 796 572
imp 797 89
all 798
imp 799 89
+ 577 794
= 122 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 800 806
imp 807 89
imp 566 808
imp 551 809
all 810
all 811
+ 628 0
= 813 593
imp 814 89
all 815
imp 816 89
+ 598 489
= 20 818
imp 819 89
all 820
imp 821 89
imp 822 89
imp 817 823
imp 824 89
imp 825 89
imp 812 826
imp 827 89
imp 828 89
imp 546 829
imp 830 89
imp 831 89
all 832
imp 833 89
imp 834 89
all 835
imp 836 89
imp 660 586
all 838
all 839
imp 840 698
imp 841 89
imp 842 89
imp 546 843
imp 844 89
imp 845 89
all 846
imp 847 89
imp 848 89
all 849
imp 850 89
= 142 792
imp 852 89
all 853
imp 854 89
imp 855 586
all 856
all 857
s 656
* 859 8
s 860
= 206 861
imp 862 89
all 863
imp 864 89
* 0 861
+ 866 107
= 20 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 858 875
imp 876 89
imp 877 89
imp 546 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
= 526 489
imp 887 89
all 888
imp 889 89
* 681 122
* 891 107
+ 892 0
= 893 8
imp 894 89
all 895
imp 896 89
imp 890 897
imp 886 898
imp 851 899
imp 837 900
imp 791 901
imp 776 902
imp 759 903
= 460 590
imp 905 89
all 906
imp 907 89
* 681 681
+ 909 0
* 223 590
= 910 911
imp 912 89
all 913
imp 914 89
s 911
+ 916 0
* 682 682
= 917 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 915 923
imp 924 89
= 500 1
imp 710 926
* 251 489
+ 928 0
= 929 911
imp 930 89
imp 721 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 717 936
imp 937 89
imp 927 938
imp 939 89
v n12
* 223 941
* 8 942
s 943
+ 944 0
= 945 572
imp 946 89
all 947
imp 948 89
+ 577 943
= 122 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 949 955
imp 956 89
imp 566 957
imp 855 958
all 959
all 960
+ 682 0
= 962 861
imp 963 89
all 964
imp 965 89
+ 866 681
= 20 967
imp 968 89
all 969
imp 970 89
imp 971 89
imp 966 972
imp 973 89
imp 974 89
imp 961 975
imp 976 89
imp 977 89
imp 546 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 983 89
all 984
imp 985 89
= 627 593
imp 987 89
all 988
imp 989 89
+ 598 122
= 20 991
imp 992 89
all 993
imp 994 89
imp 995 89
imp 990 996
imp 997 89
imp 998 89
imp 589 999
imp 1000 89
imp 1001 89
imp 546 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
= 142 941
imp 1011 89
all 1012
imp 1013 89
imp 1014 586
all 1015
all 1016
s 547
* 1018 8
s 1019
= 206 1020
imp 1021 89
all 1022
imp 1023 89
* 0 1020
+ 1025 107
= 20 1026
imp 1027 89
all 1028
imp 1029 89
imp 1030 89
imp 1024 1031
imp 1032 89
imp 1033 89
imp 1017 1034
imp 1035 89
imp 1036 89
imp 546 1037
imp 1038 89
imp 1039 89
all 1040
imp 1041 89
imp 1042 89
all 1043
imp 1044 89
= 526 681
imp 1046 89
all 1047
imp 1048 89
* 590 500
* 1050 20
+ 1051 0
= 1052 8
imp 1053 89
all 1054
imp 1055 89
imp 1049 1056
imp 1045 1057
imp 1010 1058
imp 986 1059
imp 940 1060
imp 925 1061
imp 908 1062
all 1063
= 460 656
imp 1065 89
all 1066
imp 1067 89
* 590 590
+ 1069 0
* 223 656
= 1070 1071
imp 1072 89
all 1073
imp 1074 89
s 1071
+ 1076 0
* 591 591
= 1077 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1075 1083
imp 1084 89
= 489 1
imp 710 1086
* 251 681
+ 1088 0
= 1089 1071
imp 1090 89
imp 721 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 717 1096
imp 1097 89
imp 1087 1098
imp 1099 89
v n13
* 223 1101
* 8 1102
s 1103
+ 1104 0
= 1105 572
imp 1106 89
all 1107
imp 1108 89
+ 577 1103
= 122 1110
imp 1111 89
all 1112
imp 1113 89
imp 1114 89
imp 1109 1115
imp 1116 89
imp 566 1117
imp 1014 1118
all 1119
all 1120
= 514 1020
imp 1122 89
all 1123
imp 1124 89
+ 1025 500
= 20 1126
imp 1127 89
all 1128
imp 1129 89
imp 1130 89
imp 1125 1131
imp 1132 89
imp 1133 89
imp 1121 1134
imp 1135 89
imp 1136 89
imp 546 1137
imp 1138 89
imp 1139 89
all 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
= 627 861
imp 1146 89
all 1147
imp 1148 89
+ 866 122
= 20 1150
imp 1151 89
all 1152
imp 1153 89
imp 1154 89
imp 1149 1155
imp 1156 89
imp 1157 89
imp 858 1158
imp 1159 89
imp 1160 89
imp 546 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
= 142 1101
imp 1170 89
all 1171
imp 1172 89
imp 1173 586
all 1174
all 1175
s 792
* 1177 8
s 1178
= 206 1179
imp 1180 89
all 1181
imp 1182 89
* 0 1179
+ 1184 107
= 20 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1183 1190
imp 1191 89
imp 1192 89
imp 1176 1193
imp 1194 89
imp 1195 89
imp 546 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
= 526 590
imp 1205 89
all 1206
imp 1207 89
* 656 107
* 1209 20
+ 1210 0
= 1211 8
imp 1212 89
all 1213
imp 1214 89
imp 1208 1215
imp 1204 1216
imp 1169 1217
imp 1145 1218
imp 1100 1219
imp 1085 1220
imp 1068 1221
all 1222
all 1223
= 460 547
imp 1225 89
all 1226
imp 1227 89
* 656 656
+ 1229 0
= 1230 661
imp 1231 89
all 1232
imp 1233 89
s 661
+ 1235 0
* 859 859
= 1236 1237
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
imp 1234 1242
imp 1243 89
= 723 661
imp 1245 89
imp 721 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 717 1251
imp 1252 89
imp 712 1253
imp 1254 89
v n14
* 223 1256
* 8 1257
s 1258
+ 1259 0
= 1260 572
imp 1261 89
all 1262
imp 1263 89
+ 577 1258
= 122 1265
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1264 1270
imp 1271 89
imp 566 1272
imp 1173 1273
all 1274
all 1275
= 514 1179
imp 1277 89
all 1278
imp 1279 89
+ 1184 500
= 20 1281
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
imp 1280 1286
imp 1287 89
imp 1288 89
imp 1276 1289
imp 1290 89
imp 1291 89
imp 546 1292
imp 1293 89
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
= 142 1256
imp 1301 89
all 1302
imp 1303 89
imp 1304 586
all 1305
all 1306
s 941
* 1308 8
s 1309
= 206 1310
imp 1311 89
all 1312
imp 1313 89
* 0 1310
+ 1315 107
= 20 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1314 1321
imp 1322 89
imp 1323 89
imp 1307 1324
imp 1325 89
imp 1326 89
imp 546 1327
imp 1328 89
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
all 1333
imp 1334 89
= 526 656
imp 1336 89
all 1337
imp 1338 89
* 547 107
* 1340 20
+ 1341 0
= 1342 8
imp 1343 89
all 1344
imp 1345 89
imp 1339 1346
imp 1335 1347
imp 655 1348
imp 1300 1349
imp 1255 1350
imp 1244 1351
imp 1228 1352
all 1353
all 1354
all 1355
= 460 792
imp 1357 89
all 1358
imp 1359 89
= 737 793
imp 1361 89
all 1362
imp 1363 89
s 793
+ 1365 0
= 1366 744
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1364 1371
imp 1372 89
= 723 793
imp 1374 89
imp 721 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 717 1380
imp 1381 89
imp 712 1382
imp 1383 89
v n15
* 223 1385
* 8 1386
s 1387
+ 1388 0
= 1389 572
imp 1390 89
all 1391
imp 1392 89
+ 577 1387
= 122 1394
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 1393 1399
imp 1400 89
imp 566 1401
imp 660 1402
all 1403
all 1404
imp 1405 698
imp 1406 89
imp 1407 89
imp 546 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
= 142 1385
imp 1417 89
all 1418
imp 1419 89
imp 1420 586
all 1421
all 1422
s 1101
* 1424 8
s 1425
= 206 1426
imp 1427 89
all 1428
imp 1429 89
* 0 1426
+ 1431 107
= 20 1432
imp 1433 89
all 1434
imp 1435 89
imp 1436 89
imp 1430 1437
imp 1438 89
imp 1439 89
imp 1423 1440
imp 1441 89
imp 1442 89
imp 546 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
* 792 107
* 1452 20
+ 1453 0
= 1454 8
imp 1455 89
all 1456
imp 1457 89
imp 530 1458
imp 1451 1459
imp 655 1460
imp 1416 1461
imp 1384 1462
imp 1373 1463
imp 1360 1464
all 1465
all 1466
all 1467
all 1468
imp 530 496
imp 618 1470
imp 655 1471
imp 709 1472
imp 735 1473
imp 751 1474
imp 755 1475
all 1476
all 1477
all 1478
all 1479
all 1480
spec 1481 500 497
spec 1469 122 1482
spec 1356 107 1483
spec 1224 20 1484
spec 1064 8 1485
spec 904 0 1486
mp 755 1487 497
mp 751 1488 497
mp 735 1489 497
mp 709 1490 497
mp 655 1491 497
mp 618 1492 497
mp 530 1493 497
intro 1494
= 813 8
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
= 11 489
imp 1501 89
all 1502
imp 1503 89
imp 1500 1504
spec 191 122 497
spec 1505 520 1506
mp 525 1507 497
mp 530 1495 1508
mp 496 497 1509
intro 1510
= 508 489
imp 1512 89
all 1513
imp 1514 89
= 813 520
imp 1516 89
all 1517
imp 1518 89
imp 1519 897
imp 1515 1520
imp 886 1521
imp 851 1522
imp 837 1523
imp 791 1524
imp 776 1525
imp 759 1526
= 508 681
imp 1528 89
all 1529
imp 1530 89
= 962 520
imp 1532 89
all 1533
imp 1534 89
imp 1535 1056
imp 1531 1536
imp 1045 1537
imp 1010 1538
imp 986 1539
imp 940 1540
imp 925 1541
imp 908 1542
all 1543
= 508 590
imp 1545 89
all 1546
imp 1547 89
+ 591 0
= 1549 520
imp 1550 89
all 1551
imp 1552 89
imp 1553 1215
imp 1548 1554
imp 1204 1555
imp 1169 1556
imp 1145 1557
imp 1100 1558
imp 1085 1559
imp 1068 1560
all 1561
all 1562
= 508 656
imp 1564 89
all 1565
imp 1566 89
+ 859 0
= 1568 520
imp 1569 89
all 1570
imp 1571 89
imp 1572 1346
imp 1567 1573
imp 1335 1574
imp 655 1575
imp 1300 1576
imp 1255 1577
imp 1244 1578
imp 1228 1579
all 1580
all 1581
all 1582
imp 524 1458
imp 512 1584
imp 1451 1585
imp 655 1586
imp 1416 1587
imp 1384 1588
imp 1373 1589
imp 1360 1590
all 1591
all 1592
all 1593
all 1594
imp 524 496
imp 512 1596
imp 618 1597
imp 655 1598
imp 709 1599
imp 735 1600
imp 751 1601
imp 755 1602
all 1603
all 1604
all 1605
all 1606
all 1607
spec 1608 500 497
spec 1595 122 1609
spec 1583 107 1610
spec 1563 20 1611
spec 1544 8 1612
spec 1527 0 1613
mp 755 1614 497
mp 751 1615 497
mp 735 1616 497
mp 709 1617 497
mp 655 1618 497
mp 618 1619 497
mp 512 1620 497
mp 524 1621 497
mp 496 497 1622
intro 1623
mp 525 1511 1624
intro 1625
dne 1626
intro 1627
= 498 122
imp 1629 89
= 499 8
imp 1631 89
all 1632
imp 1633 89
= 498 0
imp 1635 89
= 508 8
imp 1637 89
all 1638
imp 1639 89
imp 1636 1640
imp 1634 1641
spec 180 498 497
spec 1642 122 1643
mp 504 1644 497
= 0 498
refl 498
law 1647
subst 1646 498 122 497 1648
mp 505 497 1649
intro 1650
mp 1630 1645 1651
mp 512 1628 1652
mp 496 497 1653
intro 1654
= 500 498
imp 1656 897
imp 886 1657
imp 851 1658
imp 837 1659
imp 791 1660
imp 776 1661
imp 759 1662
= 489 498
imp 1664 1056
imp 1045 1665
imp 1010 1666
imp 986 1667
imp 940 1668
imp 925 1669
imp 908 1670
all 1671
= 681 498
imp 1673 1215
imp 1204 1674
imp 1169 1675
imp 1145 1676
imp 1100 1677
imp 1085 1678
imp 1068 1679
all 1680
all 1681
= 590 498
imp 1683 1346
imp 1335 1684
imp 655 1685
imp 1300 1686
imp 1255 1687
imp 1244 1688
imp 1228 1689
all 1690
all 1691
all 1692
imp 505 1458
imp 1451 1694
imp 655 1695
imp 1416 1696
imp 1384 1697
imp 1373 1698
imp 1360 1699
all 1700
all 1701
all 1702
all 1703
imp 505 496
imp 618 1705
imp 655 1706
imp 709 1707
imp 735 1708
imp 751 1709
imp 755 1710
all 1711
all 1712
all 1713
all 1714
all 1715
spec 1716 500 497
spec 1704 122 1717
spec 1693 107 1718
spec 1682 20 1719
spec 1672 8 1720
spec 1663 0 1721
mp 755 1722 497
mp 751 1723 497
mp 735 1724 497
mp 709 1725 497
mp 655 1726 497
mp 618 1727 497
mp 505 1728 497
mp 496 497 1729
intro 1730
mp 506 1655 1731
intro 1732
dne 1733
intro 1734
= 411 122
imp 1736 89
= 478 500
imp 1738 89
all 1739
imp 1740 89
= 411 0
imp 1742 89
imp 1743 1634
imp 482 1744
spec 180 411 497
spec 1745 122 1746
= 200 762
imp 1748 89
all 1749
imp 1750 89
= 768 207
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1751 1756
imp 1757 89
imp 1758 482
imp 759 1759
spec 485 500 497
spec 1760 122 1761
mp 755 1762 497
mp 751 1763 497
mp 1741 1747 1764
= 0 411
refl 411
law 1767
subst 1766 411 122 497 1768
mp 487 497 1769
intro 1770
mp 1737 1765 1771
mp 504 1735 1772
mp 496 497 1773
intro 1774
= 500 411
imp 1776 897
imp 886 1777
imp 851 1778
imp 837 1779
imp 791 1780
imp 776 1781
imp 759 1782
= 489 411
imp 1784 1056
imp 1045 1785
imp 1010 1786
imp 986 1787
imp 940 1788
imp 925 1789
imp 908 1790
all 1791
= 681 411
imp 1793 1215
imp 1204 1794
imp 1169 1795
imp 1145 1796
imp 1100 1797
imp 1085 1798
imp 1068 1799
all 1800
all 1801
= 590 411
imp 1803 1346
imp 1335 1804
imp 655 1805
imp 1300 1806
imp 1255 1807
imp 1244 1808
imp 1228 1809
all 1810
all 1811
all 1812
imp 487 1458
imp 1451 1814
imp 655 1815
imp 1416 1816
imp 1384 1817
imp 1373 1818
imp 1360 1819
all 1820
all 1821
all 1822
all 1823
imp 487 496
imp 618 1825
imp 655 1826
imp 709 1827
imp 735 1828
imp 751 1829
imp 755 1830
all 1831
all 1832
all 1833
all 1834
all 1835
spec 1836 500 497
spec 1824 122 1837
spec 1813 107 1838
spec 1802 20 1839
spec 1792 8 1840
spec 1783 0 1841
mp 755 1842 497
mp 751 1843 497
mp 735 1844 497
mp 709 1845 497
mp 655 1846 497
mp 618 1847 497
mp 487 1848 497
mp 496 497 1849
intro 1850
mp 488 1775 1851
intro 1852
dne 1853
intro 1854
intro 1855
intro 1856
intro 1857
intro 1858
intro 1859
gen 1860
gen 1861
gen 1862
gen 1863
gen 1864
gen 1865
intro 1866
intro 1867
intro 1868
intro 1869
intro 1870
* 411 411
+ 1872 0
= 1873 226
imp 1874 89
all 1875
imp 1876 89
= 1873 224
imp 1878 89
all 1879
imp 1880 89
= 200 224
imp 1882 89
all 1883
imp 1884 89
s 224
+ 1886 0
= 1887 207
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
imp 1885 1892
imp 1893 89
imp 1894 482
imp 1881 1895
* 223 122
= 194 1897
imp 1898 89
all 1899
imp 1900 89
= 200 1897
imp 1902 89
all 1903
imp 1904 89
s 1897
+ 1906 0
= 1907 207
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
imp 1905 1912
imp 1913 89
imp 1914 103
imp 1901 1915
all 1916
spec 218 413 497
spec 1917 411 1918
spec 1896 0 1919
+ 439 0
= 1921 226
imp 1922 89
all 1923
imp 1924 89
= 1873 439
imp 1926 89
all 1927
imp 1928 89
= 1921 8
imp 1930 89
all 1931
imp 1932 89
= 1873 8
imp 1934 89
all 1935
imp 1936 89
imp 1933 1937
imp 1929 1938
= 1873 20
imp 1940 89
all 1941
imp 1942 89
imp 103 1937
imp 1943 1944
all 1945
spec 120 1872 497
spec 1946 439 1947
spec 1939 413 1948
= 1872 439
= 1872 0
imp 1951 1937
spec 105 1872 497
spec 1952 439 1953
= 0 439
= 439 0
* 245 0
= 458 1957
= 436 0
+ 436 1
spec 3 436 497
= 1960 460
refl 1
law 1963
refl 1960
law 1965
subst 1962 1 1 1964 1966
= 436 2
= 435 0
= 456 1957
= 432 0
+ 432 1
spec 3 432 497
+ 432 0
= 1972 1974
refl 1972
law 1976
subst 1975 1 1 1964 1977
= 432 2
= 431 0
= 454 1957
= 428 0
+ 428 1
spec 3 428 497
+ 428 0
= 1983 1985
refl 1983
law 1987
subst 1986 1 1 1964 1988
= 428 2
= 427 0
= 452 1957
= 424 0
+ 424 1
spec 3 424 497
+ 424 0
= 1994 1996
refl 1994
law 1998
subst 1997 1 1 1964 1999
= 424 2
= 423 0
= 450 1957
= 409 0
+ 409 1
spec 3 409 497
+ 409 0
= 2005 2007
refl 2005
law 2009
subst 2008 1 1 1964 2010
= 409 2
= 408 0
= 448 1957
= 321 0
+ 321 1
spec 3 321 497
+ 321 0
= 2016 2018
refl 2016
law 2020
subst 2019 1 1 1964 2021
= 321 2
= 320 0
= 446 1957
= 277 0
+ 277 1
spec 3 277 497
+ 277 0
= 2027 2029
refl 2027
law 2031
subst 2030 1 1 1964 2032
= 277 2
= 276 0
= 444 1957
= 255 0
+ 255 1
spec 3 255 497
+ 255 0
= 2038 2040
refl 2038
law 2042
subst 2041 1 1 1964 2043
= 255 2
= 254 0
= 442 1957
= 245 0
+ 245 1
spec 3 245 497
+ 245 0
= 2049 2051
refl 2049
law 2053
subst 2052 1 1 1964 2054
= 245 2
= 244 0
* 245 57
spec 59 245 497
= 2058 1957
refl 57
law 2061
refl 2058
law 2063
subst 2060 57 57 2062 2064
= 244 58
refl 244
law 2067
subst 2066 223 245 497 2068
subst 2057 2058 2058 2065 2069
subst 2057 2058 245 2059 2070
refl 245
law 2072
subst 2056 244 245 2071 2073
subst 2048 2049 2049 2055 2074
subst 2048 2049 245 2050 2075
refl 442
law 2077
subst 2047 245 245 2076 2078
* 0 245
= 254 2080
refl 254
law 2082
subst 2081 223 245 497 2083
subst 2046 442 442 2079 2084
subst 2046 442 255 497 2085
refl 255
law 2087
subst 2045 254 255 2086 2088
subst 2037 2038 2038 2044 2089
subst 2037 2038 255 2039 2090
refl 444
law 2092
subst 2036 255 255 2091 2093
* 0 255
= 276 2095
refl 276
law 2097
subst 2096 223 245 497 2098
subst 2035 444 444 2094 2099
subst 2035 444 277 497 2100
refl 277
law 2102
subst 2034 276 277 2101 2103
subst 2026 2027 2027 2033 2104
subst 2026 2027 277 2028 2105
refl 446
law 2107
subst 2025 277 277 2106 2108
* 0 277
= 320 2110
refl 320
law 2112
subst 2111 223 245 497 2113
subst 2024 446 446 2109 2114
subst 2024 446 321 497 2115
refl 321
law 2117
subst 2023 320 321 2116 2118
subst 2015 2016 2016 2022 2119
subst 2015 2016 321 2017 2120
refl 448
law 2122
subst 2014 321 321 2121 2123
* 0 321
= 408 2125
refl 408
law 2127
subst 2126 223 245 497 2128
subst 2013 448 448 2124 2129
subst 2013 448 409 497 2130
refl 409
law 2132
subst 2012 408 409 2131 2133
subst 2004 2005 2005 2011 2134
subst 2004 2005 409 2006 2135
refl 450
law 2137
subst 2003 409 409 2136 2138
* 0 409
= 423 2140
refl 423
law 2142
subst 2141 223 245 497 2143
subst 2002 450 450 2139 2144
subst 2002 450 424 497 2145
refl 424
law 2147
subst 2001 423 424 2146 2148
subst 1993 1994 1994 2000 2149
subst 1993 1994 424 1995 2150
refl 452
law 2152
subst 1992 424 424 2151 2153
* 0 424
= 427 2155
refl 427
law 2157
subst 2156 223 245 497 2158
subst 1991 452 452 2154 2159
subst 1991 452 428 497 2160
refl 428
law 2162
subst 1990 427 428 2161 2163
subst 1982 1983 1983 1989 2164
subst 1982 1983 428 1984 2165
refl 454
law 2167
subst 1981 428 428 2166 2168
* 0 428
= 431 2170
refl 431
law 2172
subst 2171 223 245 497 2173
subst 1980 454 454 2169 2174
subst 1980 454 432 497 2175
refl 432
law 2177
subst 1979 431 432 2176 2178
subst 1971 1972 1972 1978 2179
subst 1971 1972 432 1973 2180
refl 456
law 2182
subst 1970 432 432 2181 2183
* 0 432
= 435 2185
refl 435
law 2187
subst 2186 223 245 497 2188
subst 1969 456 456 2184 2189
subst 1969 456 436 497 2190
refl 436
law 2192
subst 1968 435 436 2191 2193
subst 1959 1960 1960 1967 2194
subst 1959 1960 436 1961 2195
refl 458
law 2197
subst 1958 436 436 2196 2198
* 0 436
= 439 2200
refl 439
law 2202
subst 2201 223 245 497 2203
subst 1956 458 458 2199 2204
subst 1956 458 440 497 2205
subst 1955 439 440 2206 2203
* 409 411
* 409 0
= 2208 2209
refl 2208
law 2211
subst 2210 411 409 497 2212
* 0 411
= 1872 2214
refl 1872
law 2216
subst 2215 411 409 497 2217
subst 1951 2208 438 2213 2218
subst 1951 438 440 497 2219
subst 1951 440 439 2207 2220
mp 1950 1954 2221
mp 1929 1949 2222
= 531 223
imp 2224 89
all 2225
imp 2226 89
= 460 8
imp 2228 89
all 2229
imp 2230 89
= 1921 413
imp 2232 89
all 2233
imp 2234 89
imp 2231 2235
imp 2227 2236
= 227 413
imp 2238 89
all 2239
imp 2240 89
imp 103 2241
imp 2227 2242
all 2243
= 531 107
imp 2245 89
all 2246
imp 2247 89
= 227 130
imp 2249 89
all 2250
imp 2251 89
imp 103 2252
imp 2248 2253
all 2254
all 2255
spec 139 223 497
spec 2256 223 2257
spec 2244 436 2258
spec 2237 8 2259
spec 92 223 497
mp 2227 2260 2261
mp 464 2262 497
mp 1925 2223 2263
mp 1877 1920 2264
mp 477 2265 497
intro 2266
intro 2267
gen 2268
gen 2269
mp 486 1871 2270
intro 2271
= 458 0
* 223 456
* 245 1
+ 2274 2275
= 2276 0
= 440 0
+ 440 1
spec 3 440 497
+ 440 0
= 2279 2281
refl 2279
law 2283
subst 2282 1 1 1964 2284
= 440 2
= 0 440
spec 3 439 497
refl 440
law 2289
subst 2287 440 439 2288 2290
subst 2286 439 440 2291 2290
subst 2278 2279 2279 2285 2292
subst 2278 2279 440 2280 2293
+ 439 2275
= 2295 1921
spec 52 245 497
refl 2295
law 2298
subst 2296 2275 1 2297 2299
+ 0 2275
= 2276 2301
= 2274 237
refl 2274
law 2304
subst 2303 456 436 497 2305
refl 2276
law 2307
subst 2302 2274 439 2306 2308
subst 2277 2295 440 2300 2309
subst 2277 440 440 2294 2310
+ 435 0
* 245 2312
+ 2274 1957
= 2313 2314
* 245 414
* 245 8
* 223 2317
+ 2318 1957
= 2316 2319
all 2320
spec 420 245 497
spec 2321 432 2322
spec 2315 1 2323
subst 2273 2276 440 2311 2324
subst 1958 436 436 2193 2198
subst 2273 458 440 2325 2326
mp 459 2272 2327
intro 2328
= 456 0
* 223 454
+ 2331 2275
= 2332 0
= 0 436
spec 3 435 497
subst 2334 436 435 2335 2193
subst 1968 435 436 2336 2193
subst 1959 1960 1960 1967 2337
subst 1959 1960 436 1961 2338
+ 435 2275
= 2340 2312
refl 2340
law 2342
subst 2341 2275 1 2297 2343
= 2332 2301
= 2331 237
refl 2331
law 2347
subst 2346 454 432 497 2348
refl 2332
law 2350
subst 2345 2331 435 2349 2351
subst 2333 2340 436 2344 2352
subst 2333 436 436 2339 2353
+ 431 0
* 245 2355
+ 2331 1957
= 2356 2357
spec 2321 428 2322
spec 2358 1 2359
subst 2330 2332 436 2354 2360
subst 1970 432 432 2178 2183
subst 2330 456 436 2361 2362
mp 457 2329 2363
intro 2364
= 454 0
* 223 452
+ 2367 2275
= 2368 0
= 0 432
spec 3 431 497
subst 2370 432 431 2371 2178
subst 1979 431 432 2372 2178
subst 1971 1972 1972 1978 2373
subst 1971 1972 432 1973 2374
+ 431 2275
= 2376 2355
refl 2376
law 2378
subst 2377 2275 1 2297 2379
= 2368 2301
= 2367 237
refl 2367
law 2383
subst 2382 452 428 497 2384
refl 2368
law 2386
subst 2381 2367 431 2385 2387
subst 2369 2376 432 2380 2388
subst 2369 432 432 2375 2389
+ 427 0
* 245 2391
+ 2367 1957
= 2392 2393
spec 2321 424 2322
spec 2394 1 2395
subst 2366 2368 432 2390 2396
subst 1981 428 428 2163 2168
subst 2366 454 432 2397 2398
mp 455 2365 2399
intro 2400
= 452 0
* 223 450
+ 2403 2275
= 2404 0
= 0 428
spec 3 427 497
subst 2406 428 427 2407 2163
subst 1990 427 428 2408 2163
subst 1982 1983 1983 1989 2409
subst 1982 1983 428 1984 2410
+ 427 2275
= 2412 2391
refl 2412
law 2414
subst 2413 2275 1 2297 2415
= 2404 2301
= 2403 237
refl 2403
law 2419
subst 2418 450 424 497 2420
refl 2404
law 2422
subst 2417 2403 427 2421 2423
subst 2405 2412 428 2416 2424
subst 2405 428 428 2411 2425
+ 423 0
* 245 2427
+ 2403 1957
= 2428 2429
spec 2321 409 2322
spec 2430 1 2431
subst 2402 2404 428 2426 2432
subst 1992 424 424 2148 2153
subst 2402 452 428 2433 2434
mp 453 2401 2435
intro 2436
= 450 0
* 223 448
+ 2439 2275
= 2440 0
= 0 424
spec 3 423 497
subst 2442 424 423 2443 2148
subst 2001 423 424 2444 2148
subst 1993 1994 1994 2000 2445
subst 1993 1994 424 1995 2446
+ 423 2275
= 2448 2427
refl 2448
law 2450
subst 2449 2275 1 2297 2451
= 2440 2301
= 2439 237
refl 2439
law 2455
subst 2454 448 409 497 2456
refl 2440
law 2458
subst 2453 2439 423 2457 2459
subst 2441 2448 424 2452 2460
subst 2441 424 424 2447 2461
+ 408 0
* 245 2463
+ 2439 1957
= 2464 2465
spec 2321 321 2322
spec 2466 1 2467
subst 2438 2440 424 2462 2468
subst 2003 409 409 2133 2138
subst 2438 450 424 2469 2470
mp 451 2437 2471
intro 2472
= 448 0
* 223 446
+ 2475 2275
= 2476 0
= 0 409
spec 3 408 497
subst 2478 409 408 2479 2133
subst 2012 408 409 2480 2133
subst 2004 2005 2005 2011 2481
subst 2004 2005 409 2006 2482
+ 408 2275
= 2484 2463
refl 2484
law 2486
subst 2485 2275 1 2297 2487
= 2476 2301
= 2475 237
refl 2475
law 2491
subst 2490 446 321 497 2492
refl 2476
law 2494
subst 2489 2475 408 2493 2495
subst 2477 2484 409 2488 2496
subst 2477 409 409 2483 2497
+ 320 0
* 245 2499
+ 2475 1957
= 2500 2501
spec 2321 277 2322
spec 2502 1 2503
subst 2474 2476 409 2498 2504
subst 2014 321 321 2118 2123
subst 2474 448 409 2505 2506
mp 449 2473 2507
intro 2508
= 446 0
* 223 444
+ 2511 2275
= 2512 0
= 0 321
spec 3 320 497
subst 2514 321 320 2515 2118
subst 2023 320 321 2516 2118
subst 2015 2016 2016 2022 2517
subst 2015 2016 321 2017 2518
+ 320 2275
= 2520 2499
refl 2520
law 2522
subst 2521 2275 1 2297 2523
= 2512 2301
= 2511 237
refl 2511
law 2527
subst 2526 444 277 497 2528
refl 2512
law 2530
subst 2525 2511 320 2529 2531
subst 2513 2520 321 2524 2532
subst 2513 321 321 2519 2533
+ 276 0
* 245 2535
+ 2511 1957
= 2536 2537
spec 2321 255 2322
spec 2538 1 2539
subst 2510 2512 321 2534 2540
subst 2025 277 277 2103 2108
subst 2510 446 321 2541 2542
mp 447 2509 2543
intro 2544
= 444 0
* 223 442
+ 2547 2275
= 2548 0
= 0 277
spec 3 276 497
subst 2550 277 276 2551 2103
subst 2034 276 277 2552 2103
subst 2026 2027 2027 2033 2553
subst 2026 2027 277 2028 2554
+ 276 2275
= 2556 2535
refl 2556
law 2558
subst 2557 2275 1 2297 2559
= 2548 2301
= 2547 237
refl 2547
law 2563
subst 2562 442 255 497 2564
refl 2548
law 2566
subst 2561 2547 276 2565 2567
subst 2549 2556 277 2560 2568
subst 2549 277 277 2555 2569
+ 254 0
* 245 2571
+ 2547 1957
= 2572 2573
spec 2321 245 2322
spec 2574 1 2575
subst 2546 2548 277 2570 2576
subst 2036 255 255 2088 2093
subst 2546 444 277 2577 2578
mp 445 2545 2579
intro 2580
= 442 0
* 223 2058
+ 2583 2275
= 2584 0
= 0 255
spec 3 254 497
subst 2586 255 254 2587 2088
subst 2045 254 255 2588 2088
subst 2037 2038 2038 2044 2589
subst 2037 2038 255 2039 2590
+ 254 2275
= 2592 2571
refl 2592
law 2594
subst 2593 2275 1 2297 2595
= 2584 2301
= 2583 237
refl 2583
law 2599
subst 2598 2058 245 2059 2600
refl 2584
law 2602
subst 2597 2583 254 2601 2603
subst 2585 2592 255 2596 2604
subst 2585 255 255 2591 2605
+ 244 0
* 245 2607
+ 2583 1957
= 2608 2609
spec 2321 57 2322
spec 2610 1 2611
subst 2582 2584 255 2606 2612
subst 2047 245 245 2073 2078
subst 2582 442 255 2613 2614
mp 443 2581 2615
intro 2616
= 438 0
* 223 434
* 409 1
+ 2619 2620
= 2621 0
+ 439 2620
= 2623 1921
spec 52 409 497
refl 2623
law 2626
subst 2624 2620 1 2625 2627
+ 0 2620
= 2621 2629
= 2619 237
refl 2619
law 2632
subst 2631 434 436 497 2633
refl 2621
law 2635
subst 2630 2619 439 2634 2636
subst 2622 2623 440 2628 2637
subst 2622 440 440 2294 2638
* 409 2463
+ 2619 2209
= 2640 2641
* 409 414
* 409 8
* 223 2644
+ 2645 2209
= 2643 2646
all 2647
spec 420 409 497
spec 2648 321 2649
spec 2642 1 2650
subst 2618 2621 440 2639 2651
= 438 2209
refl 438
law 2654
subst 2653 409 409 2133 2655
subst 2618 438 440 2652 2656
mp 441 2617 2657
intro 2658
= 434 0
* 223 430
+ 2661 2620
= 2662 0
+ 435 2620
= 2664 2312
refl 2664
law 2666
subst 2665 2620 1 2625 2667
= 2662 2629
= 2661 237
refl 2661
law 2671
subst 2670 430 432 497 2672
refl 2662
law 2674
subst 2669 2661 435 2673 2675
subst 2663 2664 436 2668 2676
subst 2663 436 436 2339 2677
* 409 2499
+ 2661 2209
= 2679 2680
spec 2648 277 2649
spec 2681 1 2682
subst 2660 2662 436 2678 2683
= 434 2209
refl 434
law 2686
subst 2685 321 321 2118 2687
subst 2660 434 436 2684 2688
mp 437 2659 2689
intro 2690
= 430 0
* 223 426
+ 2693 2620
= 2694 0
+ 431 2620
= 2696 2355
refl 2696
law 2698
subst 2697 2620 1 2625 2699
= 2694 2629
= 2693 237
refl 2693
law 2703
subst 2702 426 428 497 2704
refl 2694
law 2706
subst 2701 2693 431 2705 2707
subst 2695 2696 432 2700 2708
subst 2695 432 432 2375 2709
* 409 2535
+ 2693 2209
= 2711 2712
spec 2648 255 2649
spec 2713 1 2714
subst 2692 2694 432 2710 2715
= 430 2209
refl 430
law 2718
subst 2717 277 277 2103 2719
subst 2692 430 432 2716 2720
mp 433 2691 2721
intro 2722
= 426 0
* 223 422
+ 2725 2620
= 2726 0
+ 427 2620
= 2728 2391
refl 2728
law 2730
subst 2729 2620 1 2625 2731
= 2726 2629
= 2725 237
refl 2725
law 2735
subst 2734 422 424 497 2736
refl 2726
law 2738
subst 2733 2725 427 2737 2739
subst 2727 2728 428 2732 2740
subst 2727 428 428 2411 2741
* 409 2571
+ 2725 2209
= 2743 2744
spec 2648 245 2649
spec 2745 1 2746
subst 2724 2726 428 2742 2747
= 426 2209
refl 426
law 2750
subst 2749 255 255 2088 2751
subst 2724 426 428 2748 2752
mp 429 2723 2753
intro 2754
= 422 0
* 409 57
* 223 2757
+ 2758 2620
= 2759 0
+ 423 2620
= 2761 2427
refl 2761
law 2763
subst 2762 2620 1 2625 2764
= 2759 2629
= 2758 237
spec 59 409 497
refl 2758
law 2769
subst 2767 2757 409 2768 2770
refl 2759
law 2772
subst 2766 2758 423 2771 2773
subst 2760 2761 424 2765 2774
subst 2760 424 424 2447 2775
* 409 2607
+ 2758 2209
= 2777 2778
spec 2648 57 2649
spec 2779 1 2780
subst 2756 2759 424 2776 2781
= 422 2209
refl 422
law 2784
subst 2783 245 245 2073 2785
subst 2756 422 424 2782 2786
mp 425 2755 2787
intro 2788
+ 226 8
* 107 2790
= 2791 0
* 0 20
* 8 20
+ 2794 2794
+ 2793 2795
* 107 20
* 223 2797
+ 2798 130
= 0 2799
= 2799 0
+ 2795 2793
* 20 107
+ 2803 2803
* 8 107
+ 2804 2805
= 2806 0
+ 2793 2794
+ 2794 2808
+ 2805 0
+ 2803 2810
+ 2803 0
+ 2805 2812
= 2811 2813
* 107 122
+ 2815 11
+ 2815 0
+ 8 2817
= 2816 2818
all 2819
spec 37 2794 497
spec 2820 2793 2821
spec 2814 2794 2822
+ 2794 2793
+ 2794 2824
+ 2803 2805
+ 2803 2826
= 2827 2812
+ 0 2803
= 2812 2829
spec 18 2794 497
spec 2830 2793 2831
refl 2825
law 2833
subst 2828 2824 2808 2832 2834
+ 2804 0
+ 2803 2812
= 2836 2837
+ 2815 8
+ 2839 0
= 2840 2816
all 2841
spec 26 2794 497
spec 2842 2794 2843
spec 2838 2793 2844
subst 2807 2825 2809 2835 2845
subst 2807 2809 2796 2823 2846
+ 2795 76
+ 2804 130
= 2849 2836
* 107 0
* 0 107
= 2851 2852
spec 72 20 497
spec 2853 0 2854
refl 2848
law 2856
subst 2850 76 2793 2855 2857
+ 0 130
= 2799 2859
= 2798 0
* 243 2794
* 243 2803
= 2863 0
* 57 2794
+ 2865 2865
* 57 2803
+ 2867 2867
= 2868 0
+ 2794 2865
+ 2803 2867
= 2871 2812
spec 62 2794 497
refl 2870
law 2874
subst 2872 2865 2794 2873 2875
+ 0 2867
= 2868 2877
refl 2866
law 2879
subst 2878 2865 2794 2873 2880
subst 2869 2870 2795 2876 2881
* 243 0
+ 61 61
= 2883 2884
+ 57 8
* 2886 0
+ 61 65
= 2887 2888
all 2889
spec 86 57 497
spec 2890 57 2891
spec 2885 2794 2892
subst 2864 2866 2795 2882 2893
* 243 75
* 243 2797
= 2896 2883
spec 2853 8 2854
refl 2895
law 2899
subst 2897 75 2794 2898 2900
* 0 2797
= 2798 2902
= 0 243
= 243 0
+ 57 1
s 2906
= 2907 158
add0 57
law 2909
refl 2907
law 2911
subst 2908 2906 57 2910 2912
addS 57 1
law 2914
subst 2905 2907 223 2913 2915
refl 243
law 2917
subst 2904 243 223 2916 2918
refl 416
law 2920
subst 2903 223 243 2919 2921
subst 2861 2895 2862 2901 2922
subst 2861 2862 2795 2894 2923
refl 417
law 2925
subst 2860 416 2795 2924 2926
subst 2801 2848 2802 2858 2927
subst 2801 2802 2796 2847 2928
subst 2800 417 2796 2929 2926
+ 8 8
+ 0 2931
* 20 2932
+ 20 20
+ 8 2934
* 107 2935
= 2936 0
* 20 2931
+ 76 2938
* 107 2934
+ 130 2940
= 2941 0
+ 2793 2938
+ 2805 2940
= 2944 2810
= 2940 0
+ 75 75
+ 2797 2797
= 2948 0
+ 2794 75
+ 2803 2797
= 2951 2812
refl 2950
law 2953
subst 2952 75 2794 2898 2954
+ 0 2797
= 2948 2956
refl 2947
law 2958
subst 2957 75 2794 2898 2959
subst 2949 2950 2795 2955 2960
* 107 28
+ 2797 2851
= 2962 2963
* 122 11
* 122 8
* 122 0
+ 2966 2967
= 2965 2968
all 2969
spec 80 20 497
spec 2970 8 2971
spec 2964 8 2972
subst 2946 2947 2795 2961 2973
refl 2943
law 2975
subst 2945 2938 2795 2974 2976
+ 0 2940
= 2941 2978
refl 2939
law 2980
subst 2979 76 2793 2855 2981
subst 2942 2943 2796 2977 2982
* 107 11
+ 130 2851
= 2984 2985
spec 2970 0 2971
spec 2986 2931 2987
subst 2937 2939 2796 2983 2988
= 2791 2851
= 2790 0
+ 2931 0
+ 2934 8
= 2993 0
+ 8 16
+ 107 11
+ 8 108
= 2996 2997
all 2998
spec 37 8 497
spec 2999 0 3000
spec 35 8 3001
+ 8 11
+ 20 21
= 3004 28
= 28 45
spec 18 8 497
spec 3006 0 3007
refl 3003
law 3009
subst 3005 11 16 3008 3010
+ 2934 0
+ 20 28
= 3012 3013
+ 107 8
+ 3015 0
= 3016 2996
all 3017
spec 26 8 497
spec 3018 8 3019
spec 3014 0 3020
subst 2994 3003 2995 3011 3021
subst 2994 2995 2932 3002 3022
= 2790 16
= 226 0
* 243 8
* 243 20
= 3027 0
+ 532 532
* 57 20
+ 3030 3030
= 3031 0
+ 8 532
+ 20 3030
= 3034 28
spec 62 8 497
refl 3033
law 3037
subst 3035 532 8 3036 3038
+ 0 3030
= 3031 3040
refl 3029
law 3042
subst 3041 532 8 3036 3043
subst 3032 3033 2931 3039 3044
spec 2885 8 2892
subst 3028 3029 2931 3045 3046
= 226 2793
refl 413
law 3049
subst 3048 223 243 2919 3050
subst 3025 3026 2931 3047 3051
refl 414
law 3053
subst 3024 413 2931 3052 3054
subst 2991 2992 2932 3023 3055
refl 415
law 3057
subst 2990 414 2932 3056 3058
subst 2792 2933 2796 2989 3059
subst 2792 2796 417 2930 3060
gen 3061
gen 3062
gen 3063
mp 421 2789 3064
intro 3065
s 403
= 3067 0
spec 221 403 497
subst 3068 407 409 497 3069
= 411 158
subst 3071 405 403 497 1768
subst 1742 3067 409 3070 3072
mp 412 3066 3073
intro 3074
= 407 0
* 223 1
+ 3077 57
+ 403 3078
= 3079 0
+ 315 1
* 223 3081
+ 3082 243
= 3083 0
+ 397 223
= 3085 0
* 223 319
+ 3087 1
= 3088 0
subst 2478 409 409 2133 2133
= 409 2463
subst 3091 1 1 1964 2133
= 3088 2
= 3087 237
refl 3087
law 3095
subst 3094 319 321 497 3096
refl 3088
law 3098
subst 3093 3087 408 3097 3099
subst 3089 409 409 3092 3100
subst 3089 409 409 3090 3101
spec 241 315 497
subst 3086 3088 409 3102 3103
+ 397 243
+ 397 0
= 3105 3106
= 0 223
refl 223
law 3109
subst 3108 223 243 2919 3110
refl 3105
law 3112
subst 3107 243 223 3111 3113
+ 0 243
= 3083 3115
= 3082 237
spec 3 315 497
refl 3082
law 3119
subst 3117 3081 315 3118 3120
refl 3083
law 3122
subst 3116 3082 397 3121 3123
subst 3084 3105 3085 3114 3124
subst 3084 3085 409 3104 3125
+ 3077 0
+ 403 3127
+ 3082 713
= 3128 3129
+ 397 8
+ 3131 3127
+ 3082 11
= 3132 3133
all 3134
+ 3131 227
+ 315 20
* 223 3137
+ 3138 11
= 3136 3139
all 3140
all 3141
spec 235 315 497
spec 3142 1 3143
spec 3135 57 3144
spec 3130 57 3145
subst 3080 3083 409 3126 3146
+ 403 0
= 407 3148
= 0 3078
= 3078 0
+ 1 57
spec 6 57 497
= 3078 220
= 3077 0
* 243 1
mul0 243
law 3157
= 3077 51
refl 3077
law 3160
subst 3159 223 243 2919 3161
subst 3155 3156 1 3158 3162
refl 3078
law 3164
subst 3154 3077 1 3163 3165
subst 3151 3152 57 3153 3166
subst 3150 3078 57 3167 3165
refl 407
law 3169
subst 3149 57 3078 3168 3170
= 407 220
refl 403
law 3173
subst 3172 403 403 3174 3170
subst 3076 407 3079 3171 3175
subst 3076 3079 409 3147 3176
mp 410 3075 3177
intro 3178
= 405 0
s 398
= 3181 0
spec 221 398 497
subst 3182 402 403 497 3183
= 405 158
refl 405
law 3186
subst 3185 400 398 497 3187
subst 3180 3181 403 3184 3188
mp 406 3179 3189
intro 3190
= 402 0
+ 398 3078
= 3193 0
+ 3082 3152
= 3195 0
= 0 403
subst 3197 403 403 3174 3174
+ 397 3152
= 3199 3106
refl 3199
law 3201
subst 3200 3152 57 3153 3202
+ 0 3152
= 3195 3204
refl 3195
law 3206
subst 3205 3082 397 3121 3207
subst 3196 3199 403 3203 3208
subst 3196 403 403 3198 3209
+ 398 3127
+ 3082 5
= 3211 3212
spec 3135 1 3144
spec 3213 57 3214
subst 3194 3195 403 3210 3215
+ 398 0
= 402 3217
refl 402
law 3219
subst 3218 57 3078 3168 3220
= 402 220
refl 398
law 3223
subst 3222 398 398 3224 3220
subst 3192 402 3193 3221 3225
subst 3192 3193 403 3216 3226
mp 404 3191 3227
intro 3228
= 400 0
s 392
= 3231 0
spec 221 392 497
subst 3232 396 398 497 3233
= 400 158
refl 400
law 3236
subst 3235 394 392 497 3237
subst 3230 3231 398 3234 3238
mp 401 3229 3239
intro 3240
= 396 0
+ 392 3078
= 3243 0
+ 310 1
* 223 3245
+ 3246 243
= 3247 0
+ 386 223
= 3249 0
* 223 314
+ 3251 1
= 3252 0
= 0 398
subst 3254 398 398 3224 3224
= 398 3106
subst 3256 1 1 1964 3224
= 3252 2
= 3251 237
refl 3251
law 3260
subst 3259 314 315 497 3261
refl 3252
law 3263
subst 3258 3251 397 3262 3264
subst 3253 398 398 3257 3265
subst 3253 398 398 3255 3266
spec 241 310 497
subst 3250 3252 398 3267 3268
+ 386 243
+ 386 0
= 3270 3271
refl 3270
law 3273
subst 3272 243 223 3111 3274
= 3247 3115
= 3246 237
spec 3 310 497
refl 3246
law 3279
subst 3277 3245 310 3278 3280
refl 3247
law 3282
subst 3276 3246 386 3281 3283
subst 3248 3270 3249 3275 3284
subst 3248 3249 398 3269 3285
+ 392 3127
+ 3246 713
= 3287 3288
+ 386 8
+ 3290 3127
+ 3246 11
= 3291 3292
all 3293
+ 3290 227
+ 310 20
* 223 3296
+ 3297 11
= 3295 3298
all 3299
all 3300
spec 235 310 497
spec 3301 1 3302
spec 3294 57 3303
spec 3289 57 3304
subst 3244 3247 398 3286 3305
+ 392 0
= 396 3307
refl 396
law 3309
subst 3308 57 3078 3168 3310
= 396 220
refl 392
law 3313
subst 3312 392 392 3314 3310
subst 3242 396 3243 3311 3315
subst 3242 3243 398 3306 3316
mp 399 3241 3317
intro 3318
= 394 0
s 387
= 3321 0
spec 221 387 497
subst 3322 391 392 497 3323
= 394 158
refl 394
law 3326
subst 3325 389 387 497 3327
subst 3320 3321 392 3324 3328
mp 395 3319 3329
intro 3330
= 391 0
+ 387 3078
= 3333 0
+ 3246 3152
= 3335 0
= 0 392
subst 3337 392 392 3314 3314
+ 386 3152
= 3339 3271
refl 3339
law 3341
subst 3340 3152 57 3153 3342
= 3335 3204
refl 3335
law 3345
subst 3344 3246 386 3281 3346
subst 3336 3339 392 3343 3347
subst 3336 392 392 3338 3348
+ 387 3127
+ 3246 5
= 3350 3351
spec 3294 1 3303
spec 3352 57 3353
subst 3334 3335 392 3349 3354
+ 387 0
= 391 3356
refl 391
law 3358
subst 3357 57 3078 3168 3359
= 391 220
refl 387
law 3362
subst 3361 387 387 3363 3359
subst 3332 391 3333 3360 3364
subst 3332 3333 392 3355 3365
mp 393 3331 3366
intro 3367
= 389 0
s 381
= 3370 0
spec 221 381 497
subst 3371 385 387 497 3372
= 389 158
refl 389
law 3375
subst 3374 383 381 497 3376
subst 3369 3370 387 3373 3377
mp 390 3368 3378
intro 3379
= 385 0
+ 381 3078
= 3382 0
+ 304 1
* 223 3384
+ 3385 243
= 3386 0
+ 375 223
= 3388 0
* 223 308
+ 3390 1
= 3391 0
= 0 387
subst 3393 387 387 3363 3363
= 387 3271
subst 3395 1 1 1964 3363
= 3391 2
= 3390 237
refl 3390
law 3399
subst 3398 308 310 497 3400
refl 3391
law 3402
subst 3397 3390 386 3401 3403
subst 3392 387 387 3396 3404
subst 3392 387 387 3394 3405
spec 241 304 497
subst 3389 3391 387 3406 3407
+ 375 243
+ 375 0
= 3409 3410
refl 3409
law 3412
subst 3411 243 223 3111 3413
= 3386 3115
= 3385 237
spec 3 304 497
refl 3385
law 3418
subst 3416 3384 304 3417 3419
refl 3386
law 3421
subst 3415 3385 375 3420 3422
subst 3387 3409 3388 3414 3423
subst 3387 3388 387 3408 3424
+ 381 3127
+ 3385 713
= 3426 3427
+ 375 8
+ 3429 3127
+ 3385 11
= 3430 3431
all 3432
+ 3429 227
+ 304 20
* 223 3435
+ 3436 11
= 3434 3437
all 3438
all 3439
spec 235 304 497
spec 3440 1 3441
spec 3433 57 3442
spec 3428 57 3443
subst 3383 3386 387 3425 3444
+ 381 0
= 385 3446
refl 385
law 3448
subst 3447 57 3078 3168 3449
= 385 220
refl 381
law 3452
subst 3451 381 381 3453 3449
subst 3381 385 3382 3450 3454
subst 3381 3382 387 3445 3455
mp 388 3380 3456
intro 3457
= 383 0
s 376
= 3460 0
spec 221 376 497
subst 3461 380 381 497 3462
= 383 158
refl 383
law 3465
subst 3464 378 376 497 3466
subst 3459 3460 381 3463 3467
mp 384 3458 3468
intro 3469
= 380 0
+ 376 3078
= 3472 0
+ 3385 3152
= 3474 0
= 0 381
subst 3476 381 381 3453 3453
+ 375 3152
= 3478 3410
refl 3478
law 3480
subst 3479 3152 57 3153 3481
= 3474 3204
refl 3474
law 3484
subst 3483 3385 375 3420 3485
subst 3475 3478 381 3482 3486
subst 3475 381 381 3477 3487
+ 376 3127
+ 3385 5
= 3489 3490
spec 3433 1 3442
spec 3491 57 3492
subst 3473 3474 381 3488 3493
+ 376 0
= 380 3495
refl 380
law 3497
subst 3496 57 3078 3168 3498
= 380 220
refl 376
law 3501
subst 3500 376 376 3502 3498
subst 3471 380 3472 3499 3503
subst 3471 3472 381 3494 3504
mp 382 3470 3505
intro 3506
= 378 0
s 370
= 3509 0
spec 221 370 497
subst 3510 374 376 497 3511
= 378 158
refl 378
law 3514
subst 3513 372 370 497 3515
subst 3508 3509 376 3512 3516
mp 379 3507 3517
intro 3518
= 374 0
+ 370 3078
= 3521 0
+ 299 1
* 223 3523
+ 3524 243
= 3525 0
+ 364 223
= 3527 0
* 223 303
+ 3529 1
= 3530 0
= 0 376
subst 3532 376 376 3502 3502
= 376 3410
subst 3534 1 1 1964 3502
= 3530 2
= 3529 237
refl 3529
law 3538
subst 3537 303 304 497 3539
refl 3530
law 3541
subst 3536 3529 375 3540 3542
subst 3531 376 376 3535 3543
subst 3531 376 376 3533 3544
spec 241 299 497
subst 3528 3530 376 3545 3546
+ 364 243
+ 364 0
= 3548 3549
refl 3548
law 3551
subst 3550 243 223 3111 3552
= 3525 3115
= 3524 237
spec 3 299 497
refl 3524
law 3557
subst 3555 3523 299 3556 3558
refl 3525
law 3560
subst 3554 3524 364 3559 3561
subst 3526 3548 3527 3553 3562
subst 3526 3527 376 3547 3563
+ 370 3127
+ 3524 713
= 3565 3566
+ 364 8
+ 3568 3127
+ 3524 11
= 3569 3570
all 3571
+ 3568 227
+ 299 20
* 223 3574
+ 3575 11
= 3573 3576
all 3577
all 3578
spec 235 299 497
spec 3579 1 3580
spec 3572 57 3581
spec 3567 57 3582
subst 3522 3525 376 3564 3583
+ 370 0
= 374 3585
refl 374
law 3587
subst 3586 57 3078 3168 3588
= 374 220
refl 370
law 3591
subst 3590 370 370 3592 3588
subst 3520 374 3521 3589 3593
subst 3520 3521 376 3584 3594
mp 377 3519 3595
intro 3596
= 372 0
s 365
= 3599 0
spec 221 365 497
subst 3600 369 370 497 3601
= 372 158
refl 372
law 3604
subst 3603 367 365 497 3605
subst 3598 3599 370 3602 3606
mp 373 3597 3607
intro 3608
= 369 0
+ 365 3078
= 3611 0
+ 3524 3152
= 3613 0
= 0 370
subst 3615 370 370 3592 3592
+ 364 3152
= 3617 3549
refl 3617
law 3619
subst 3618 3152 57 3153 3620
= 3613 3204
refl 3613
law 3623
subst 3622 3524 364 3559 3624
subst 3614 3617 370 3621 3625
subst 3614 370 370 3616 3626
+ 365 3127
+ 3524 5
= 3628 3629
spec 3572 1 3581
spec 3630 57 3631
subst 3612 3613 370 3627 3632
+ 365 0
= 369 3634
refl 369
law 3636
subst 3635 57 3078 3168 3637
= 369 220
refl 365
law 3640
subst 3639 365 365 3641 3637
subst 3610 369 3611 3638 3642
subst 3610 3611 370 3633 3643
mp 371 3609 3644
intro 3645
= 367 0
s 359
= 3648 0
spec 221 359 497
subst 3649 363 365 497 3650
= 367 158
refl 367
law 3653
subst 3652 361 359 497 3654
subst 3647 3648 365 3651 3655
mp 368 3646 3656
intro 3657
= 363 0
+ 359 3078
= 3660 0
+ 293 1
* 223 3662
+ 3663 243
= 3664 0
+ 353 223
= 3666 0
* 223 297
+ 3668 1
= 3669 0
= 0 365
subst 3671 365 365 3641 3641
= 365 3549
subst 3673 1 1 1964 3641
= 3669 2
= 3668 237
refl 3668
law 3677
subst 3676 297 299 497 3678
refl 3669
law 3680
subst 3675 3668 364 3679 3681
subst 3670 365 365 3674 3682
subst 3670 365 365 3672 3683
spec 241 293 497
subst 3667 3669 365 3684 3685
+ 353 243
+ 353 0
= 3687 3688
refl 3687
law 3690
subst 3689 243 223 3111 3691
= 3664 3115
= 3663 237
spec 3 293 497
refl 3663
law 3696
subst 3694 3662 293 3695 3697
refl 3664
law 3699
subst 3693 3663 353 3698 3700
subst 3665 3687 3666 3692 3701
subst 3665 3666 365 3686 3702
+ 359 3127
+ 3663 713
= 3704 3705
+ 353 8
+ 3707 3127
+ 3663 11
= 3708 3709
all 3710
+ 3707 227
+ 293 20
* 223 3713
+ 3714 11
= 3712 3715
all 3716
all 3717
spec 235 293 497
spec 3718 1 3719
spec 3711 57 3720
spec 3706 57 3721
subst 3661 3664 365 3703 3722
+ 359 0
= 363 3724
refl 363
law 3726
subst 3725 57 3078 3168 3727
= 363 220
refl 359
law 3730
subst 3729 359 359 3731 3727
subst 3659 363 3660 3728 3732
subst 3659 3660 365 3723 3733
mp 366 3658 3734
intro 3735
= 361 0
s 354
= 3738 0
spec 221 354 497
subst 3739 358 359 497 3740
= 361 158
refl 361
law 3743
subst 3742 356 354 497 3744
subst 3737 3738 359 3741 3745
mp 362 3736 3746
intro 3747
= 358 0
+ 354 3078
= 3750 0
+ 3663 3152
= 3752 0
= 0 359
subst 3754 359 359 3731 3731
+ 353 3152
= 3756 3688
refl 3756
law 3758
subst 3757 3152 57 3153 3759
= 3752 3204
refl 3752
law 3762
subst 3761 3663 353 3698 3763
subst 3753 3756 359 3760 3764
subst 3753 359 359 3755 3765
+ 354 3127
+ 3663 5
= 3767 3768
spec 3711 1 3720
spec 3769 57 3770
subst 3751 3752 359 3766 3771
+ 354 0
= 358 3773
refl 358
law 3775
subst 3774 57 3078 3168 3776
= 358 220
refl 354
law 3779
subst 3778 354 354 3780 3776
subst 3749 358 3750 3777 3781
subst 3749 3750 359 3772 3782
mp 360 3748 3783
intro 3784
= 356 0
s 348
= 3787 0
spec 221 348 497
subst 3788 352 354 497 3789
= 356 158
refl 356
law 3792
subst 3791 350 348 497 3793
subst 3786 3787 354 3790 3794
mp 357 3785 3795
intro 3796
= 352 0
+ 348 3078
= 3799 0
+ 288 1
* 223 3801
+ 3802 243
= 3803 0
+ 342 223
= 3805 0
* 223 292
+ 3807 1
= 3808 0
= 0 354
subst 3810 354 354 3780 3780
= 354 3688
subst 3812 1 1 1964 3780
= 3808 2
= 3807 237
refl 3807
law 3816
subst 3815 292 293 497 3817
refl 3808
law 3819
subst 3814 3807 353 3818 3820
subst 3809 354 354 3813 3821
subst 3809 354 354 3811 3822
spec 241 288 497
subst 3806 3808 354 3823 3824
+ 342 243
+ 342 0
= 3826 3827
refl 3826
law 3829
subst 3828 243 223 3111 3830
= 3803 3115
= 3802 237
spec 3 288 497
refl 3802
law 3835
subst 3833 3801 288 3834 3836
refl 3803
law 3838
subst 3832 3802 342 3837 3839
subst 3804 3826 3805 3831 3840
subst 3804 3805 354 3825 3841
+ 348 3127
+ 3802 713
= 3843 3844
+ 342 8
+ 3846 3127
+ 3802 11
= 3847 3848
all 3849
+ 3846 227
+ 288 20
* 223 3852
+ 3853 11
= 3851 3854
all 3855
all 3856
spec 235 288 497
spec 3857 1 3858
spec 3850 57 3859
spec 3845 57 3860
subst 3800 3803 354 3842 3861
+ 348 0
= 352 3863
refl 352
law 3865
subst 3864 57 3078 3168 3866
= 352 220
refl 348
law 3869
subst 3868 348 348 3870 3866
subst 3798 352 3799 3867 3871
subst 3798 3799 354 3862 3872
mp 355 3797 3873
intro 3874
= 350 0
s 343
= 3877 0
spec 221 343 497
subst 3878 347 348 497 3879
= 350 158
refl 350
law 3882
subst 3881 345 343 497 3883
subst 3876 3877 348 3880 3884
mp 351 3875 3885
intro 3886
= 347 0
+ 343 3078
= 3889 0
+ 3802 3152
= 3891 0
= 0 348
subst 3893 348 348 3870 3870
+ 342 3152
= 3895 3827
refl 3895
law 3897
subst 3896 3152 57 3153 3898
= 3891 3204
refl 3891
law 3901
subst 3900 3802 342 3837 3902
subst 3892 3895 348 3899 3903
subst 3892 348 348 3894 3904
+ 343 3127
+ 3802 5
= 3906 3907
spec 3850 1 3859
spec 3908 57 3909
subst 3890 3891 348 3905 3910
+ 343 0
= 347 3912
refl 347
law 3914
subst 3913 57 3078 3168 3915
= 347 220
refl 343
law 3918
subst 3917 343 343 3919 3915
subst 3888 347 3889 3916 3920
subst 3888 3889 348 3911 3921
mp 349 3887 3922
intro 3923
= 345 0
s 337
= 3926 0
spec 221 337 497
subst 3927 341 343 497 3928
= 345 158
refl 345
law 3931
subst 3930 339 337 497 3932
subst 3925 3926 343 3929 3933
mp 346 3924 3934
intro 3935
= 341 0
+ 337 3078
= 3938 0
+ 282 1
* 223 3940
+ 3941 243
= 3942 0
+ 331 223
= 3944 0
* 223 286
+ 3946 1
= 3947 0
= 0 343
subst 3949 343 343 3919 3919
= 343 3827
subst 3951 1 1 1964 3919
= 3947 2
= 3946 237
refl 3946
law 3955
subst 3954 286 288 497 3956
refl 3947
law 3958
subst 3953 3946 342 3957 3959
subst 3948 343 343 3952 3960
subst 3948 343 343 3950 3961
spec 241 282 497
subst 3945 3947 343 3962 3963
+ 331 243
+ 331 0
= 3965 3966
refl 3965
law 3968
subst 3967 243 223 3111 3969
= 3942 3115
= 3941 237
spec 3 282 497
refl 3941
law 3974
subst 3972 3940 282 3973 3975
refl 3942
law 3977
subst 3971 3941 331 3976 3978
subst 3943 3965 3944 3970 3979
subst 3943 3944 343 3964 3980
+ 337 3127
+ 3941 713
= 3982 3983
+ 331 8
+ 3985 3127
+ 3941 11
= 3986 3987
all 3988
+ 3985 227
+ 282 20
* 223 3991
+ 3992 11
= 3990 3993
all 3994
all 3995
spec 235 282 497
spec 3996 1 3997
spec 3989 57 3998
spec 3984 57 3999
subst 3939 3942 343 3981 4000
+ 337 0
= 341 4002
refl 341
law 4004
subst 4003 57 3078 3168 4005
= 341 220
refl 337
law 4008
subst 4007 337 337 4009 4005
subst 3937 341 3938 4006 4010
subst 3937 3938 343 4001 4011
mp 344 3936 4012
intro 4013
= 339 0
s 332
= 4016 0
spec 221 332 497
subst 4017 336 337 497 4018
= 339 158
refl 339
law 4021
subst 4020 334 332 497 4022
subst 4015 4016 337 4019 4023
mp 340 4014 4024
intro 4025
= 336 0
+ 332 3078
= 4028 0
+ 3941 3152
= 4030 0
= 0 337
subst 4032 337 337 4009 4009
+ 331 3152
= 4034 3966
refl 4034
law 4036
subst 4035 3152 57 3153 4037
= 4030 3204
refl 4030
law 4040
subst 4039 3941 331 3976 4041
subst 4031 4034 337 4038 4042
subst 4031 337 337 4033 4043
+ 332 3127
+ 3941 5
= 4045 4046
spec 3989 1 3998
spec 4047 57 4048
subst 4029 4030 337 4044 4049
+ 332 0
= 336 4051
refl 336
law 4053
subst 4052 57 3078 3168 4054
= 336 220
refl 332
law 4057
subst 4056 332 332 4058 4054
subst 4027 336 4028 4055 4059
subst 4027 4028 337 4050 4060
mp 338 4026 4061
intro 4062
= 334 0
s 326
= 4065 0
spec 221 326 497
subst 4066 330 332 497 4067
= 334 158
refl 334
law 4070
subst 4069 328 326 497 4071
subst 4064 4065 332 4068 4072
mp 335 4063 4073
intro 4074
= 330 0
+ 326 3078
= 4077 0
* 223 2027
+ 4079 243
= 4080 0
+ 320 223
= 4082 0
* 223 281
+ 4084 1
= 4085 0
= 0 332
subst 4087 332 332 4058 4058
= 332 3966
subst 4089 1 1 1964 4058
= 4085 2
= 4084 237
refl 4084
law 4093
subst 4092 281 282 497 4094
refl 4085
law 4096
subst 4091 4084 331 4095 4097
subst 4086 332 332 4090 4098
subst 4086 332 332 4088 4099
spec 241 277 497
subst 4083 4085 332 4100 4101
+ 320 243
= 4103 2499
refl 4103
law 4105
subst 4104 243 223 3111 4106
= 4080 3115
= 4079 237
refl 4079
law 4110
subst 4109 2027 277 2028 4111
refl 4080
law 4113
subst 4108 4079 320 4112 4114
subst 4081 4103 4082 4107 4115
subst 4081 4082 332 4102 4116
+ 326 3127
+ 4079 713
= 4118 4119
+ 320 8
+ 4121 3127
+ 4079 11
= 4122 4123
all 4124
+ 4121 227
+ 277 20
* 223 4127
+ 4128 11
= 4126 4129
all 4130
all 4131
spec 235 277 497
spec 4132 1 4133
spec 4125 57 4134
spec 4120 57 4135
subst 4078 4080 332 4117 4136
+ 326 0
= 330 4138
refl 330
law 4140
subst 4139 57 3078 3168 4141
= 330 220
refl 326
law 4144
subst 4143 326 326 4145 4141
subst 4076 330 4077 4142 4146
subst 4076 4077 332 4137 4147
mp 333 4075 4148
intro 4149
= 328 0
s 321
= 4152 0
spec 221 321 497
subst 4153 325 326 497 4154
= 328 158
refl 328
law 4157
subst 4156 323 321 497 4158
subst 4151 4152 326 4155 4159
mp 329 4150 4160
intro 4161
= 325 0
+ 321 3078
= 4164 0
+ 4079 3152
= 4166 0
= 0 326
subst 4168 326 326 4145 4145
+ 320 3152
= 4170 2499
refl 4170
law 4172
subst 4171 3152 57 3153 4173
= 4166 3204
refl 4166
law 4176
subst 4175 4079 320 4112 4177
subst 4167 4170 326 4174 4178
subst 4167 326 326 4169 4179
+ 321 3127
+ 4079 5
= 4181 4182
spec 4125 1 4134
spec 4183 57 4184
subst 4165 4166 326 4180 4185
= 325 2018
refl 325
law 4188
subst 4187 57 3078 3168 4189
= 325 220
subst 4191 321 321 2118 4189
subst 4163 325 4164 4190 4192
subst 4163 4164 326 4186 4193
mp 327 4162 4194
intro 4195
= 323 0
s 315
= 4198 0
spec 221 315 497
subst 4199 319 321 497 4200
= 323 158
refl 323
law 4203
subst 4202 317 315 497 4204
subst 4197 4198 321 4201 4205
mp 324 4196 4206
intro 4207
= 319 0
+ 315 3078
= 4210 0
+ 271 1
* 223 4212
+ 4213 243
= 4214 0
+ 309 223
= 4216 0
* 223 275
+ 4218 1
= 4219 0
subst 2514 321 321 2118 2118
= 321 2499
subst 4222 1 1 1964 2118
= 4219 2
= 4218 237
refl 4218
law 4226
subst 4225 275 277 497 4227
refl 4219
law 4229
subst 4224 4218 320 4228 4230
subst 4220 321 321 4223 4231
subst 4220 321 321 4221 4232
spec 241 271 497
subst 4217 4219 321 4233 4234
+ 309 243
+ 309 0
= 4236 4237
refl 4236
law 4239
subst 4238 243 223 3111 4240
= 4214 3115
= 4213 237
spec 3 271 497
refl 4213
law 4245
subst 4243 4212 271 4244 4246
refl 4214
law 4248
subst 4242 4213 309 4247 4249
subst 4215 4236 4216 4241 4250
subst 4215 4216 321 4235 4251
+ 315 3127
+ 4213 713
= 4253 4254
+ 309 8
+ 4256 3127
+ 4213 11
= 4257 4258
all 4259
+ 4256 227
+ 271 20
* 223 4262
+ 4263 11
= 4261 4264
all 4265
all 4266
spec 235 271 497
spec 4267 1 4268
spec 4260 57 4269
spec 4255 57 4270
subst 4211 4214 321 4252 4271
+ 315 0
= 319 4273
refl 319
law 4275
subst 4274 57 3078 3168 4276
= 319 220
refl 315
law 4279
subst 4278 315 315 4280 4276
subst 4209 319 4210 4277 4281
subst 4209 4210 321 4272 4282
mp 322 4208 4283
intro 4284
= 317 0
s 310
= 4287 0
spec 221 310 497
subst 4288 314 315 497 4289
= 317 158
refl 317
law 4292
subst 4291 312 310 497 4293
subst 4286 4287 315 4290 4294
mp 318 4285 4295
intro 4296
= 314 0
+ 310 3078
= 4299 0
+ 4213 3152
= 4301 0
= 0 315
subst 4303 315 315 4280 4280
+ 309 3152
= 4305 4237
refl 4305
law 4307
subst 4306 3152 57 3153 4308
= 4301 3204
refl 4301
law 4311
subst 4310 4213 309 4247 4312
subst 4302 4305 315 4309 4313
subst 4302 315 315 4304 4314
+ 310 3127
+ 4213 5
= 4316 4317
spec 4260 1 4269
spec 4318 57 4319
subst 4300 4301 315 4315 4320
+ 310 0
= 314 4322
refl 314
law 4324
subst 4323 57 3078 3168 4325
= 314 220
refl 310
law 4328
subst 4327 310 310 4329 4325
subst 4298 314 4299 4326 4330
subst 4298 4299 315 4321 4331
mp 316 4297 4332
intro 4333
= 312 0
s 304
= 4336 0
spec 221 304 497
subst 4337 308 310 497 4338
= 312 158
refl 312
law 4341
subst 4340 306 304 497 4342
subst 4335 4336 310 4339 4343
mp 313 4334 4344
intro 4345
= 308 0
+ 304 3078
= 4348 0
+ 266 1
* 223 4350
+ 4351 243
= 4352 0
+ 298 223
= 4354 0
* 223 270
+ 4356 1
= 4357 0
= 0 310
subst 4359 310 310 4329 4329
= 310 4237
subst 4361 1 1 1964 4329
= 4357 2
= 4356 237
refl 4356
law 4365
subst 4364 270 271 497 4366
refl 4357
law 4368
subst 4363 4356 309 4367 4369
subst 4358 310 310 4362 4370
subst 4358 310 310 4360 4371
spec 241 266 497
subst 4355 4357 310 4372 4373
+ 298 243
+ 298 0
= 4375 4376
refl 4375
law 4378
subst 4377 243 223 3111 4379
= 4352 3115
= 4351 237
spec 3 266 497
refl 4351
law 4384
subst 4382 4350 266 4383 4385
refl 4352
law 4387
subst 4381 4351 298 4386 4388
subst 4353 4375 4354 4380 4389
subst 4353 4354 310 4374 4390
+ 304 3127
+ 4351 713
= 4392 4393
+ 298 8
+ 4395 3127
+ 4351 11
= 4396 4397
all 4398
+ 4395 227
+ 266 20
* 223 4401
+ 4402 11
= 4400 4403
all 4404
all 4405
spec 235 266 497
spec 4406 1 4407
spec 4399 57 4408
spec 4394 57 4409
subst 4349 4352 310 4391 4410
+ 304 0
= 308 4412
refl 308
law 4414
subst 4413 57 3078 3168 4415
= 308 220
refl 304
law 4418
subst 4417 304 304 4419 4415
subst 4347 308 4348 4416 4420
subst 4347 4348 310 4411 4421
mp 311 4346 4422
intro 4423
= 306 0
s 299
= 4426 0
spec 221 299 497
subst 4427 303 304 497 4428
= 306 158
refl 306
law 4431
subst 4430 301 299 497 4432
subst 4425 4426 304 4429 4433
mp 307 4424 4434
intro 4435
= 303 0
+ 299 3078
= 4438 0
+ 4351 3152
= 4440 0
= 0 304
subst 4442 304 304 4419 4419
+ 298 3152
= 4444 4376
refl 4444
law 4446
subst 4445 3152 57 3153 4447
= 4440 3204
refl 4440
law 4450
subst 4449 4351 298 4386 4451
subst 4441 4444 304 4448 4452
subst 4441 304 304 4443 4453
+ 299 3127
+ 4351 5
= 4455 4456
spec 4399 1 4408
spec 4457 57 4458
subst 4439 4440 304 4454 4459
+ 299 0
= 303 4461
refl 303
law 4463
subst 4462 57 3078 3168 4464
= 303 220
refl 299
law 4467
subst 4466 299 299 4468 4464
subst 4437 303 4438 4465 4469
subst 4437 4438 304 4460 4470
mp 305 4436 4471
intro 4472
= 301 0
s 293
= 4475 0
spec 221 293 497
subst 4476 297 299 497 4477
= 301 158
refl 301
law 4480
subst 4479 295 293 497 4481
subst 4474 4475 299 4478 4482
mp 302 4473 4483
intro 4484
= 297 0
+ 293 3078
= 4487 0
+ 260 1
* 223 4489
+ 4490 243
= 4491 0
+ 287 223
= 4493 0
* 223 264
+ 4495 1
= 4496 0
= 0 299
subst 4498 299 299 4468 4468
= 299 4376
subst 4500 1 1 1964 4468
= 4496 2
= 4495 237
refl 4495
law 4504
subst 4503 264 266 497 4505
refl 4496
law 4507
subst 4502 4495 298 4506 4508
subst 4497 299 299 4501 4509
subst 4497 299 299 4499 4510
spec 241 260 497
subst 4494 4496 299 4511 4512
+ 287 243
+ 287 0
= 4514 4515
refl 4514
law 4517
subst 4516 243 223 3111 4518
= 4491 3115
= 4490 237
spec 3 260 497
refl 4490
law 4523
subst 4521 4489 260 4522 4524
refl 4491
law 4526
subst 4520 4490 287 4525 4527
subst 4492 4514 4493 4519 4528
subst 4492 4493 299 4513 4529
+ 293 3127
+ 4490 713
= 4531 4532
+ 287 8
+ 4534 3127
+ 4490 11
= 4535 4536
all 4537
+ 4534 227
+ 260 20
* 223 4540
+ 4541 11
= 4539 4542
all 4543
all 4544
spec 235 260 497
spec 4545 1 4546
spec 4538 57 4547
spec 4533 57 4548
subst 4488 4491 299 4530 4549
+ 293 0
= 297 4551
refl 297
law 4553
subst 4552 57 3078 3168 4554
= 297 220
refl 293
law 4557
subst 4556 293 293 4558 4554
subst 4486 297 4487 4555 4559
subst 4486 4487 299 4550 4560
mp 300 4485 4561
intro 4562
= 295 0
s 288
= 4565 0
spec 221 288 497
subst 4566 292 293 497 4567
= 295 158
refl 295
law 4570
subst 4569 290 288 497 4571
subst 4564 4565 293 4568 4572
mp 296 4563 4573
intro 4574
= 292 0
+ 288 3078
= 4577 0
+ 4490 3152
= 4579 0
= 0 293
subst 4581 293 293 4558 4558
+ 287 3152
= 4583 4515
refl 4583
law 4585
subst 4584 3152 57 3153 4586
= 4579 3204
refl 4579
law 4589
subst 4588 4490 287 4525 4590
subst 4580 4583 293 4587 4591
subst 4580 293 293 4582 4592
+ 288 3127
+ 4490 5
= 4594 4595
spec 4538 1 4547
spec 4596 57 4597
subst 4578 4579 293 4593 4598
+ 288 0
= 292 4600
refl 292
law 4602
subst 4601 57 3078 3168 4603
= 292 220
refl 288
law 4606
subst 4605 288 288 4607 4603
subst 4576 292 4577 4604 4608
subst 4576 4577 293 4599 4609
mp 294 4575 4610
intro 4611
= 290 0
s 282
= 4614 0
spec 221 282 497
subst 4615 286 288 497 4616
= 290 158
refl 290
law 4619
subst 4618 284 282 497 4620
subst 4613 4614 288 4617 4621
mp 291 4612 4622
intro 4623
= 286 0
+ 282 3078
= 4626 0
* 223 2038
+ 4628 243
= 4629 0
+ 276 223
= 4631 0
* 223 259
+ 4633 1
= 4634 0
= 0 288
subst 4636 288 288 4607 4607
= 288 4515
subst 4638 1 1 1964 4607
= 4634 2
= 4633 237
refl 4633
law 4642
subst 4641 259 260 497 4643
refl 4634
law 4645
subst 4640 4633 287 4644 4646
subst 4635 288 288 4639 4647
subst 4635 288 288 4637 4648
spec 241 255 497
subst 4632 4634 288 4649 4650
+ 276 243
= 4652 2535
refl 4652
law 4654
subst 4653 243 223 3111 4655
= 4629 3115
= 4628 237
refl 4628
law 4659
subst 4658 2038 255 2039 4660
refl 4629
law 4662
subst 4657 4628 276 4661 4663
subst 4630 4652 4631 4656 4664
subst 4630 4631 288 4651 4665
+ 282 3127
+ 4628 713
= 4667 4668
+ 276 8
+ 4670 3127
+ 4628 11
= 4671 4672
all 4673
+ 4670 227
+ 255 20
* 223 4676
+ 4677 11
= 4675 4678
all 4679
all 4680
spec 235 255 497
spec 4681 1 4682
spec 4674 57 4683
spec 4669 57 4684
subst 4627 4629 288 4666 4685
+ 282 0
= 286 4687
refl 286
law 4689
subst 4688 57 3078 3168 4690
= 286 220
refl 282
law 4693
subst 4692 282 282 4694 4690
subst 4625 286 4626 4691 4695
subst 4625 4626 288 4686 4696
mp 289 4624 4697
intro 4698
= 284 0
s 277
= 4701 0
spec 221 277 497
subst 4702 281 282 497 4703
= 284 158
refl 284
law 4706
subst 4705 279 277 497 4707
subst 4700 4701 282 4704 4708
mp 285 4699 4709
intro 4710
= 281 0
+ 277 3078
= 4713 0
+ 4628 3152
= 4715 0
= 0 282
subst 4717 282 282 4694 4694
+ 276 3152
= 4719 2535
refl 4719
law 4721
subst 4720 3152 57 3153 4722
= 4715 3204
refl 4715
law 4725
subst 4724 4628 276 4661 4726
subst 4716 4719 282 4723 4727
subst 4716 282 282 4718 4728
+ 277 3127
+ 4628 5
= 4730 4731
spec 4674 1 4683
spec 4732 57 4733
subst 4714 4715 282 4729 4734
= 281 2029
refl 281
law 4737
subst 4736 57 3078 3168 4738
= 281 220
subst 4740 277 277 2103 4738
subst 4712 281 4713 4739 4741
subst 4712 4713 282 4735 4742
mp 283 4711 4743
intro 4744
= 279 0
s 271
= 4747 0
spec 221 271 497
subst 4748 275 277 497 4749
= 279 158
refl 279
law 4752
subst 4751 273 271 497 4753
subst 4746 4747 277 4750 4754
mp 280 4745 4755
intro 4756
= 275 0
+ 271 3078
= 4759 0
+ 249 1
* 223 4761
+ 4762 243
= 4763 0
+ 265 223
= 4765 0
* 223 253
+ 4767 1
= 4768 0
subst 2550 277 277 2103 2103
= 277 2535
subst 4771 1 1 1964 2103
= 4768 2
= 4767 237
refl 4767
law 4775
subst 4774 253 255 497 4776
refl 4768
law 4778
subst 4773 4767 276 4777 4779
subst 4769 277 277 4772 4780
subst 4769 277 277 4770 4781
spec 241 249 497
subst 4766 4768 277 4782 4783
+ 265 243
+ 265 0
= 4785 4786
refl 4785
law 4788
subst 4787 243 223 3111 4789
= 4763 3115
= 4762 237
spec 3 249 497
refl 4762
law 4794
subst 4792 4761 249 4793 4795
refl 4763
law 4797
subst 4791 4762 265 4796 4798
subst 4764 4785 4765 4790 4799
subst 4764 4765 277 4784 4800
+ 271 3127
+ 4762 713
= 4802 4803
+ 265 8
+ 4805 3127
+ 4762 11
= 4806 4807
all 4808
+ 4805 227
+ 249 20
* 223 4811
+ 4812 11
= 4810 4813
all 4814
all 4815
spec 235 249 497
spec 4816 1 4817
spec 4809 57 4818
spec 4804 57 4819
subst 4760 4763 277 4801 4820
+ 271 0
= 275 4822
refl 275
law 4824
subst 4823 57 3078 3168 4825
= 275 220
refl 271
law 4828
subst 4827 271 271 4829 4825
subst 4758 275 4759 4826 4830
subst 4758 4759 277 4821 4831
mp 278 4757 4832
intro 4833
= 273 0
s 266
= 4836 0
spec 221 266 497
subst 4837 270 271 497 4838
= 273 158
refl 273
law 4841
subst 4840 268 266 497 4842
subst 4835 4836 271 4839 4843
mp 274 4834 4844
intro 4845
= 270 0
+ 266 3078
= 4848 0
+ 4762 3152
= 4850 0
= 0 271
subst 4852 271 271 4829 4829
+ 265 3152
= 4854 4786
refl 4854
law 4856
subst 4855 3152 57 3153 4857
= 4850 3204
refl 4850
law 4860
subst 4859 4762 265 4796 4861
subst 4851 4854 271 4858 4862
subst 4851 271 271 4853 4863
+ 266 3127
+ 4762 5
= 4865 4866
spec 4809 1 4818
spec 4867 57 4868
subst 4849 4850 271 4864 4869
+ 266 0
= 270 4871
refl 270
law 4873
subst 4872 57 3078 3168 4874
= 270 220
refl 266
law 4877
subst 4876 266 266 4878 4874
subst 4847 270 4848 4875 4879
subst 4847 4848 271 4870 4880
mp 272 4846 4881
intro 4882
= 268 0
s 260
= 4885 0
spec 221 260 497
subst 4886 264 266 497 4887
= 268 158
refl 268
law 4890
subst 4889 262 260 497 4891
subst 4884 4885 266 4888 4892
mp 269 4883 4893
intro 4894
= 264 0
+ 260 3078
= 4897 0
* 223 2049
+ 4899 243
= 4900 0
+ 254 223
= 4902 0
* 223 248
+ 4904 1
= 4905 0
= 0 266
subst 4907 266 266 4878 4878
= 266 4786
subst 4909 1 1 1964 4878
= 4905 2
= 4904 237
refl 4904
law 4913
subst 4912 248 249 497 4914
refl 4905
law 4916
subst 4911 4904 265 4915 4917
subst 4906 266 266 4910 4918
subst 4906 266 266 4908 4919
spec 241 245 497
subst 4903 4905 266 4920 4921
+ 254 243
= 4923 2571
refl 4923
law 4925
subst 4924 243 223 3111 4926
= 4900 3115
= 4899 237
refl 4899
law 4930
subst 4929 2049 245 2050 4931
refl 4900
law 4933
subst 4928 4899 254 4932 4934
subst 4901 4923 4902 4927 4935
subst 4901 4902 266 4922 4936
+ 260 3127
+ 4899 713
= 4938 4939
+ 254 8
+ 4941 3127
+ 4899 11
= 4942 4943
all 4944
+ 4941 227
+ 245 20
* 223 4947
+ 4948 11
= 4946 4949
all 4950
all 4951
spec 235 245 497
spec 4952 1 4953
spec 4945 57 4954
spec 4940 57 4955
subst 4898 4900 266 4937 4956
+ 260 0
= 264 4958
refl 264
law 4960
subst 4959 57 3078 3168 4961
= 264 220
refl 260
law 4964
subst 4963 260 260 4965 4961
subst 4896 264 4897 4962 4966
subst 4896 4897 266 4957 4967
mp 267 4895 4968
intro 4969
= 262 0
s 255
= 4972 0
spec 221 255 497
subst 4973 259 260 497 4974
= 262 158
refl 262
law 4977
subst 4976 257 255 497 4978
subst 4971 4972 260 4975 4979
mp 263 4970 4980
intro 4981
= 259 0
+ 255 3078
= 4984 0
+ 4899 3152
= 4986 0
= 0 260
subst 4988 260 260 4965 4965
+ 254 3152
= 4990 2571
refl 4990
law 4992
subst 4991 3152 57 3153 4993
= 4986 3204
refl 4986
law 4996
subst 4995 4899 254 4932 4997
subst 4987 4990 260 4994 4998
subst 4987 260 260 4989 4999
+ 255 3127
+ 4899 5
= 5001 5002
spec 4945 1 4954
spec 5003 57 5004
subst 4985 4986 260 5000 5005
= 259 2040
refl 259
law 5008
subst 5007 57 3078 3168 5009
= 259 220
subst 5011 255 255 2088 5009
subst 4983 259 4984 5010 5012
subst 4983 4984 260 5006 5013
mp 261 4982 5014
intro 5015
= 257 0
s 249
= 5018 0
spec 221 249 497
subst 5019 253 255 497 5020
= 257 158
refl 257
law 5023
subst 5022 251 249 497 5024
subst 5017 5018 255 5021 5025
mp 258 5016 5026
intro 5027
= 253 0
+ 249 3078
= 5030 0
* 223 2906
+ 5032 243
= 5033 0
+ 244 223
= 5035 0
* 223 243
+ 5037 1
= 5038 0
subst 2586 255 255 2088 2088
= 255 2571
subst 5041 1 1 1964 2088
= 5038 2
= 5037 237
refl 5037
law 5045
subst 5044 243 245 497 5046
refl 5038
law 5048
subst 5043 5037 254 5047 5049
subst 5039 255 255 5042 5050
subst 5039 255 255 5040 5051
spec 241 57 497
subst 5036 5038 255 5052 5053
+ 244 243
= 5055 2607
refl 5055
law 5057
subst 5056 243 223 3111 5058
= 5033 3115
= 5032 237
spec 3 57 497
refl 5032
law 5063
subst 5061 2906 57 5062 5064
refl 5033
law 5066
subst 5060 5032 244 5065 5067
subst 5034 5055 5035 5059 5068
subst 5034 5035 255 5054 5069
+ 249 3127
+ 5032 713
= 5071 5072
+ 244 8
+ 5074 3127
+ 5032 11
= 5075 5076
all 5077
+ 5074 227
+ 57 20
* 223 5080
+ 5081 11
= 5079 5082
all 5083
all 5084
spec 235 57 497
spec 5085 1 5086
spec 5078 57 5087
spec 5073 57 5088
subst 5031 5033 255 5070 5089
+ 249 0
= 253 5091
refl 253
law 5093
subst 5092 57 3078 3168 5094
= 253 220
refl 249
law 5097
subst 5096 249 249 5098 5094
subst 5029 253 5030 5095 5099
subst 5029 5030 255 5090 5100
mp 256 5028 5101
intro 5102
= 251 0
s 245
= 5105 0
spec 221 245 497
subst 5106 248 249 497 5107
= 251 158
refl 251
law 5110
subst 5109 223 245 497 5111
subst 5104 5105 249 5108 5112
mp 252 5103 5113
intro 5114
= 248 0
+ 245 3078
= 5117 0
+ 5032 3152
= 5119 0
= 0 249
subst 5121 249 249 5098 5098
+ 244 3152
= 5123 2607
refl 5123
law 5125
subst 5124 3152 57 3153 5126
= 5119 3204
refl 5119
law 5129
subst 5128 5032 244 5065 5130
subst 5120 5123 249 5127 5131
subst 5120 249 249 5122 5132
+ 245 3127
+ 5032 5
= 5134 5135
spec 5078 1 5087
spec 5136 57 5137
subst 5118 5119 249 5133 5138
= 248 2051
refl 248
law 5141
subst 5140 57 3078 3168 5142
= 248 220
subst 5144 245 245 2073 5142
subst 5116 248 5117 5143 5145
subst 5116 5117 249 5139 5146
mp 250 5115 5147
intro 5148
= 223 0
spec 221 57 497
subst 5150 243 245 497 5151
= 223 158
subst 5153 57 57 2062 3110
subst 5150 223 245 5152 5154
mp 247 5149 5155
intro 5156
+ 3078 3078
= 5158 0
+ 1 1
* 223 5160
+ 5161 243
= 5162 0
+ 3077 223
= 5164 0
* 223 3152
+ 5166 1
= 5167 0
= 0 245
subst 5169 245 245 2073 2073
= 245 2607
subst 5171 1 1 1964 2073
= 5167 2
= 5166 237
refl 5166
law 5175
subst 5174 3152 57 3153 5176
refl 5167
law 5178
subst 5173 5166 244 5177 5179
subst 5168 245 245 5172 5180
subst 5168 245 245 5170 5181
spec 241 1 497
subst 5165 5167 245 5182 5183
+ 3077 243
= 5185 3127
refl 5185
law 5187
subst 5186 243 223 3111 5188
= 5162 3115
= 5161 237
spec 6 1 497
refl 5161
law 5193
subst 5191 5160 1 5192 5194
refl 5162
law 5196
subst 5190 5161 3077 5195 5197
subst 5163 5185 5164 5189 5198
subst 5163 5164 245 5184 5199
+ 3078 3127
+ 5161 713
= 5201 5202
+ 3077 8
+ 5204 3127
+ 5161 11
= 5205 5206
all 5207
+ 5204 227
+ 1 20
* 223 5210
+ 5211 11
= 5209 5212
all 5213
all 5214
spec 235 1 497
spec 5215 1 5216
spec 5208 57 5217
spec 5203 57 5218
subst 5159 5162 245 5200 5219
+ 3078 57
+ 3078 0
= 5221 5222
refl 5221
law 5224
subst 5223 57 3078 3168 5225
= 243 220
subst 5227 57 3078 3168 2918
subst 2905 5221 5158 5226 5228
subst 2905 5158 245 5220 5229
mp 246 5157 5230
intro 5231
+ 413 223
= 5233 0
+ 0 0
+ 57 5235
+ 57 5236
+ 8 57
* 223 5238
+ 5239 1
= 0 5240
= 5240 0
+ 5237 1
add0 5237
law 5244
= 5240 2
= 5239 0
* 243 713
* 243 2886
= 5249 0
+ 713 713
+ 2886 2886
= 5252 0
+ 0 713
+ 57 5254
+ 8 2886
+ 57 5256
= 5257 713
+ 8 713
+ 57 11
= 5259 5260
spec 37 0 497
spec 36 57 5262
spec 5261 0 5263
refl 5255
law 5265
subst 5258 5254 5236 5264 5266
+ 2886 0
= 5268 5260
all 5269
spec 26 57 497
spec 5270 0 5271
spec 5269 713 5272
subst 5253 5255 5237 5267 5273
* 57 713
+ 5275 5275
* 57 2886
+ 5277 5277
= 5278 0
+ 713 5275
+ 2886 5277
= 5281 5268
= 5277 0
* 57 57
+ 5284 61
+ 5284 532
= 5286 0
+ 57 61
+ 57 532
= 5289 713
spec 62 0 497
refl 5288
law 5292
subst 5290 61 0 5291 5293
+ 0 532
= 5286 5295
spec 62 57 497
refl 5285
law 5298
subst 5296 5284 57 5297 5299
subst 5287 5288 713 5294 5300
= 5275 5285
* 57 11
+ 532 61
= 5303 5304
all 5305
spec 80 57 497
spec 5306 57 5307
spec 5302 0 5308
subst 5283 5285 713 5301 5309
refl 5280
law 5311
subst 5282 5275 713 5310 5312
+ 0 5277
= 5278 5314
refl 5276
law 5316
subst 5315 5275 713 5310 5317
subst 5279 5280 5251 5313 5318
spec 2885 713 2892
subst 5250 5276 5251 5319 5320
subst 5250 5251 5237 5274 5321
* 243 220
* 243 5238
= 5324 2883
spec 18 0 497
spec 17 57 5326
refl 5323
law 5328
subst 5325 220 713 5327 5329
* 0 5238
= 5239 5331
refl 239
law 5333
subst 5332 223 243 2919 5334
subst 5247 5323 5248 5330 5335
subst 5247 5248 5237 5322 5336
refl 240
law 5338
subst 5246 239 5237 5337 5339
subst 5242 5243 5237 5245 5340
subst 5241 240 5237 5341 5339
+ 5235 243
+ 2931 243
= 5344 0
+ 57 713
+ 0 5346
+ 57 2886
+ 8 5348
= 5349 0
spec 5261 713 5263
subst 5350 5255 5237 5267 5351
+ 0 3115
+ 8 243
+ 8 5354
= 5355 11
= 5354 0
+ 57 220
+ 57 5238
= 5359 713
refl 5358
law 5361
subst 5360 220 713 5327 5362
spec 5261 57 5263
subst 5357 5358 5346 5363 5364
refl 5353
law 5366
subst 5356 3115 5346 5365 5367
= 2992 3003
spec 26 0 497
spec 25 0 5370
spec 5369 243 5371
subst 5345 5353 5347 5368 5372
subst 5345 5347 5237 5352 5373
+ 5235 223
+ 2931 223
= 5376 2992
refl 5375
law 5378
subst 5377 223 243 2919 5379
+ 0 223
= 5233 5381
= 413 0
= 3026 0
= 3029 0
+ 0 61
= 3033 11
refl 5386
law 5388
subst 5387 61 0 5291 5389
= 3029 5295
refl 2884
law 5392
subst 5391 61 0 5291 5393
subst 5385 5386 5235 5390 5394
spec 2885 0 2892
subst 5384 2884 5235 5395 5396
= 413 70
refl 237
law 5399
subst 5398 223 243 2919 5400
subst 5383 2883 5235 5397 5401
refl 238
law 5403
subst 5382 237 5235 5402 5404
subst 5234 5375 5343 5380 5405
subst 5234 5343 5237 5374 5406
subst 5234 5237 240 5342 5407
gen 5408
mp 242 5232 5409
intro 5410
+ 1897 20
+ 5412 225
= 5413 0
+ 107 107
+ 20 5415
+ 20 5416
+ 8 5417
+ 0 5418
+ 122 107
* 223 5420
+ 5421 21
= 0 5422
= 5422 0
+ 5417 16
+ 122 122
+ 107 5426
+ 107 5427
+ 8 20
+ 5428 5429
= 5430 0
+ 8 5416
+ 0 5432
+ 20 5433
+ 20 5427
+ 8 5435
+ 107 5436
= 5437 0
+ 20 5432
+ 0 5439
+ 107 5435
+ 8 5441
= 5442 11
+ 107 28
+ 20 108
= 5444 5445
+ 122 11
+ 8 123
= 5447 5448
all 5449
spec 37 20 497
spec 5450 8 5451
spec 5446 5416 5452
refl 5440
law 5454
subst 5443 5439 5418 5453 5455
spec 5450 0 5451
spec 2998 5432 5457
subst 5438 5440 5419 5456 5458
+ 5416 16
+ 20 5460
+ 5427 5429
+ 107 5462
= 5463 108
= 5462 0
+ 8 5415
+ 0 5466
+ 20 5467
+ 20 5426
+ 8 5469
+ 107 5470
= 5471 0
+ 20 5466
+ 0 5473
+ 107 5469
+ 8 5475
= 5476 11
spec 5446 5415 5452
refl 5474
law 5479
subst 5477 5473 5432 5478 5480
spec 2998 5466 5457
subst 5472 5474 5433 5481 5482
+ 5415 16
+ 20 5484
+ 5426 5429
+ 107 5486
= 5487 108
= 5486 0
+ 8 107
+ 0 5490
+ 107 5491
+ 20 122
+ 8 5493
+ 122 5494
= 5495 0
+ 107 5490
+ 0 5497
+ 122 5493
+ 8 5499
= 5500 11
+ 122 28
+ 20 123
= 5502 5503
+ 500 11
+ 500 0
+ 8 5506
= 5505 5507
all 5508
spec 37 107 497
spec 5509 8 5510
spec 5504 107 5511
refl 5498
law 5513
subst 5501 5497 5466 5512 5514
spec 5509 0 5510
spec 5449 5490 5516
subst 5496 5498 5467 5515 5517
+ 107 16
+ 107 5519
+ 122 5429
+ 122 5521
= 5522 123
= 5521 0
+ 0 3015
+ 122 20
+ 8 5526
= 5527 11
+ 0 122
= 123 5529
spec 18 107 497
spec 5530 8 5531
refl 5525
law 5533
subst 5528 3015 5490 5532 5534
spec 5449 8 5516
subst 5524 5525 5491 5535 5536
refl 5520
law 5538
subst 5523 5519 5491 5537 5539
+ 5426 0
+ 122 123
= 5541 5542
+ 500 8
+ 5544 0
= 5545 5505
all 5546
spec 26 107 497
spec 5547 107 5548
spec 5543 16 5549
subst 5489 5520 5492 5540 5550
subst 5489 5492 5467 5518 5551
refl 5485
law 5553
subst 5488 5484 5467 5552 5554
+ 5427 0
+ 107 5541
= 5556 5557
+ 122 8
+ 5559 0
= 5560 5447
all 5561
spec 26 20 497
spec 5562 5415 5563
spec 5558 16 5564
subst 5465 5485 5468 5555 5565
subst 5465 5468 5433 5483 5566
refl 5461
law 5568
subst 5464 5460 5433 5567 5569
+ 5428 0
+ 107 5556
= 5571 5572
spec 5562 5416 5563
spec 5573 16 5574
subst 5431 5461 5434 5570 5575
subst 5431 5434 5419 5459 5576
+ 5417 11
+ 5428 21
= 5579 5571
refl 5578
law 5581
subst 5580 11 16 3008 5582
+ 0 21
= 5422 5584
= 5421 0
+ 20 107
* 243 5587
+ 107 122
* 243 5589
= 5590 0
+ 5587 5587
+ 5589 5589
= 5593 0
+ 107 5587
+ 20 5595
+ 122 5589
+ 107 5597
= 5598 108
+ 122 108
+ 107 123
= 5600 5601
spec 5509 20 5510
spec 5602 107 5603
refl 5596
law 5605
subst 5599 5595 5416 5604 5606
+ 5589 0
= 5608 5601
spec 5562 107 5563
spec 5609 5587 5610
subst 5594 5596 5417 5607 5611
* 57 5587
+ 5613 5613
* 57 5589
+ 5615 5615
= 5616 0
+ 5587 5613
+ 5589 5615
= 5619 5608
= 5615 0
* 57 107
+ 3030 5622
* 57 122
+ 5622 5624
= 5625 0
+ 20 5622
+ 107 5624
= 5628 108
spec 62 107 497
refl 5627
law 5631
subst 5629 5622 107 5630 5632
+ 0 5624
= 5625 5634
spec 62 20 497
refl 5623
law 5637
subst 5635 3030 20 5636 5638
subst 5626 5627 5587 5633 5639
* 57 108
+ 5622 61
= 5641 5642
spec 5306 20 5307
spec 5643 107 5644
subst 5621 5623 5587 5640 5645
refl 5618
law 5647
subst 5620 5613 5587 5646 5648
+ 0 5615
= 5616 5650
refl 5614
law 5652
subst 5651 5613 5587 5646 5653
subst 5617 5618 5592 5649 5654
spec 2885 5587 2892
subst 5591 5614 5592 5655 5656
subst 5591 5592 5417 5612 5657
* 243 229
* 243 5420
= 5660 2883
spec 5530 20 5531
refl 5659
law 5663
subst 5661 229 5587 5662 5664
* 0 5420
= 5421 5666
refl 230
law 5668
subst 5667 223 243 2919 5669
subst 5586 5659 5588 5665 5670
subst 5586 5588 5417 5658 5671
refl 231
law 5673
subst 5585 230 5417 5672 5674
subst 5424 5578 5425 5583 5675
subst 5424 5425 5419 5577 5676
subst 5423 231 5419 5677 5674
+ 0 2934
+ 5466 5679
+ 5469 5466
= 5681 0
+ 0 5417
+ 8 5683
spec 35 5417 3001
+ 5415 5679
+ 8 5686
+ 5426 5466
+ 20 5688
= 5689 28
= 5688 0
+ 20 5587
+ 0 5692
+ 107 5693
+ 107 5589
+ 8 5695
+ 122 5696
= 5697 0
+ 107 5692
+ 0 5699
+ 122 5695
+ 8 5701
= 5702 11
= 5701 0
spec 5602 5587 5603
subst 5704 5596 5417 5607 5705
refl 5700
law 5707
subst 5703 5699 5417 5706 5708
spec 5449 5692 5516
subst 5698 5700 5683 5709 5710
+ 107 5679
+ 107 5712
+ 122 5466
+ 122 5714
= 5715 123
= 5714 0
+ 107 2934
+ 0 5718
+ 122 5415
+ 8 5720
= 5721 11
= 5720 0
+ 20 229
+ 107 5420
= 5725 108
refl 5724
law 5727
subst 5726 229 5587 5662 5728
spec 5602 20 5603
subst 5723 5724 5692 5729 5730
refl 5719
law 5732
subst 5722 5718 5692 5731 5733
spec 5449 2934 5516
subst 5717 5719 5693 5734 5735
refl 5713
law 5737
subst 5716 5712 5693 5736 5738
spec 5543 5679 5549
subst 5691 5713 5694 5739 5740
subst 5691 5694 5683 5711 5741
refl 5687
law 5743
subst 5690 5686 5683 5742 5744
+ 5469 0
+ 20 5541
= 5746 5747
spec 3018 5415 3019
spec 5748 5679 5749
subst 5682 5687 5684 5745 5750
subst 5682 5684 5419 5685 5751
+ 5466 227
+ 5469 225
= 5754 5746
= 225 0
+ 5415 8
= 5757 0
+ 20 45
spec 2998 20 5457
+ 107 3015
= 5761 108
+ 0 107
= 108 5763
spec 18 20 497
spec 5764 0 5765
refl 3013
law 5767
subst 5762 28 45 5766 5768
+ 5415 0
+ 107 108
= 5770 5771
spec 5562 20 5563
spec 5772 0 5773
subst 5758 3013 5759 5769 5774
subst 5758 5759 5679 5760 5775
= 225 16
= 224 0
* 243 107
= 5779 0
+ 5622 5622
= 5781 0
+ 107 5622
= 5783 108
refl 3034
law 5785
subst 5784 3030 20 5636 5786
+ 0 5622
= 5781 5788
refl 3031
law 5790
subst 5789 3030 20 5636 5791
subst 5782 3034 2934 5787 5792
spec 2885 20 2892
subst 5780 3031 2934 5793 5794
= 224 2852
refl 226
law 5797
subst 5796 223 243 2919 5798
subst 5778 3027 2934 5795 5799
refl 227
law 5801
subst 5777 226 2934 5800 5802
subst 5756 3012 5679 5776 5803
refl 5753
law 5805
subst 5755 227 5679 5804 5806
+ 0 225
= 5413 5808
= 5412 0
+ 5426 20
= 5811 0
+ 122 5526
= 5813 123
refl 5761
law 5815
subst 5814 3015 5490 5532 5816
spec 5543 8 5549
subst 5812 5761 5497 5817 5818
subst 5812 5497 5466 5512 5819
= 5412 45
= 1897 0
* 243 122
= 5823 0
+ 5624 5624
= 5825 0
+ 122 5624
= 5827 123
refl 5783
law 5829
subst 5828 5622 107 5630 5830
= 5825 5634
refl 5781
law 5833
subst 5832 5622 107 5630 5834
subst 5826 5783 5415 5831 5835
spec 2885 107 2892
subst 5824 5781 5415 5836 5837
* 0 122
= 1897 5839
refl 224
law 5841
subst 5840 223 243 2919 5842
subst 5822 5779 5415 5838 5843
refl 225
law 5845
subst 5821 224 5415 5844 5846
subst 5810 5757 5466 5820 5847
refl 228
law 5849
subst 5809 225 5466 5848 5850
subst 5414 5753 5680 5807 5851
subst 5414 5680 5419 5752 5852
subst 5414 5419 231 5678 5853
gen 5854
gen 5855
gen 5856
gen 5857
mp 236 5411 5858
intro 5859
= 9 0
= 0 5238
refl 220
law 5863
subst 5862 220 713 5327 5864
= 5238 0
s 2
+ 8 1
s 5868
= 5869 158
add0 0
law 5871
refl 5867
law 5873
subst 5870 2 0 5872 5874
addS 0 1
law 5876
subst 5866 5867 158 5875 5877
subst 5862 220 158 5878 5864
subst 5861 220 713 5327 5879
subst 5861 713 220 5865 5880
gen 5881
mp 222 5860 5882
intro 5883
imp 185 89
spec 191 0 497
spec 190 8 5886
= 206 107
imp 5888 89
all 5889
imp 5890 89
spec 154 20 497
+ 207 0
= 5893 107
imp 5894 89
all 5895
imp 5896 89
* 141 141
= 627 5898
imp 5899 89
all 5900
imp 5901 89
+ 5898 0
= 5903 8
imp 5904 89
all 5905
imp 5906 89
= 627 8
imp 5908 89
all 5909
imp 5910 89
imp 5907 5911
imp 5902 5912
= 514 20
imp 5914 89
all 5915
imp 5916 89
= 514 8
imp 5918 89
all 5919
imp 5920 89
imp 103 5921
imp 5917 5922
all 5923
* 158 158
spec 120 141 497
spec 5924 5925 5926
spec 5913 20 5927
mp 211 497 497
intro 5929
intro 5930
mp 213 497 5931
intro 5932
dne 5933
mp 211 5928 5934
= 5893 193
imp 5936 89
all 5937
imp 5938 89
* 107 107
= 5903 5940
imp 5941 89
all 5942
imp 5943 89
+ 5940 0
= 5945 8
imp 5946 89
all 5947
imp 5948 89
imp 5949 5907
imp 5944 5950
* 205 205
+ 5952 0
= 5953 20
imp 5954 89
all 5955
imp 5956 89
= 5953 8
imp 5958 89
all 5959
imp 5960 89
imp 103 5961
imp 5957 5962
all 5963
spec 120 5925 497
spec 5964 199 5965
spec 5951 20 5966
= 142 107
imp 5968 89
all 5969
imp 5970 89
= 5903 130
imp 5972 89
all 5973
imp 5974 89
imp 177 5975
imp 5971 5976
= 206 122
imp 5978 89
all 5979
imp 5980 89
* 205 20
+ 5982 0
= 5983 2966
imp 5984 89
all 5985
imp 5986 89
imp 103 5987
imp 5981 5988
all 5989
= 627 107
imp 5991 89
all 5992
imp 5993 89
* 626 20
+ 5995 0
= 5996 130
imp 5997 89
all 5998
imp 5999 89
imp 103 6000
imp 5994 6001
all 6002
all 6003
spec 139 158 497
spec 6004 8 6005
spec 5990 158 6006
spec 5977 8 6007
mp 185 6008 497
mp 185 6009 497
mp 5939 5967 6010
mp 198 6011 497
mp 5897 5935 6012
mp 5891 5892 6013
intro 6014
mp 5885 5887 6015
intro 6016
intro 6017
gen 6018
gen 6019
gen 6020
mp 219 5884 6021
intro 6022
imp 169 89
spec 187 0 497
spec 186 8 6025
mp 6024 6026 497
mp 177 497 6027
intro 6028
dne 6029
intro 6030
gen 6031
gen 6032
mp 192 6023 6033
intro 6034
= 0 8
imp 6036 89
spec 180 0 497
spec 179 8 6038
imp 116 89
= 11 107
imp 6041 89
all 6042
imp 6043 89
imp 6040 6044
spec 171 8 497
spec 6045 0 6046
mp 165 6047 497
mp 169 6039 6048
= 20 0
imp 6050 116
spec 105 8 497
spec 6051 0 6052
refl 0
law 6054
subst 6036 0 8 497 6055
mp 99 6053 6056
mp 103 497 6057
intro 6058
mp 6037 6049 6059
intro 6060
gen 6061
gen 6062
mp 188 6035 6063
intro 6064
= 206 20
imp 6066 89
all 6067
imp 6068 89
spec 163 0 497
mp 157 6070 497
spec 5992 0 497
+ 626 8
= 6073 0
= 0 107
= 0 5526
refl 3015
law 6077
subst 6076 3015 20 497 6078
refl 20
law 6080
subst 6075 20 3015 6079 6081
= 6073 123
= 0 20
refl 8
law 6085
subst 6084 8 158 497 6086
+ 57 5763
+ 107 158
+ 122 9
= 0 6090
= 6090 0
+ 107 713
+ 122 2886
= 6094 0
+ 57 108
+ 57 5559
= 6097 713
spec 5530 0 5531
refl 6096
law 6100
subst 6098 108 5763 6099 6101
+ 122 713
+ 57 123
= 6103 6104
spec 5509 57 5510
spec 6105 0 6106
subst 6095 6096 6088 6102 6107
= 6090 123
refl 6089
law 6110
subst 6109 158 713 5880 6111
subst 6092 6093 6088 6108 6112
subst 6091 6089 6088 6113 6111
+ 57 107
+ 6115 0
+ 57 122
+ 6117 8
= 6118 0
+ 6117 0
= 6120 6104
spec 5270 107 5271
spec 6121 0 6122
subst 6119 6096 6088 6102 6123
= 6073 16
= 626 0
+ 107 57
spec 5530 57 5531
+ 122 57
= 0 6129
= 6129 0
+ 107 1
s 6132
+ 122 1
s 6134
= 6135 158
add0 107
law 6137
refl 6133
law 6139
subst 6136 6132 107 6138 6140
addS 107 1
law 6142
subst 6131 6133 205 6141 6143
refl 6127
law 6145
subst 6130 6127 205 6144 6146
subst 6126 6127 6115 6128 6147
refl 206
law 6149
subst 6125 205 6115 6148 6150
subst 6074 6116 6088 6124 6151
subst 6074 6088 6089 6114 6152
subst 6083 158 8 6087 6153
subst 6074 3015 20 6082 6154
mp 6066 6072 6155
intro 6156
mp 5994 497 6157
intro 6158
gen 6159
mp 161 6071 6160
intro 6161
dne 6162
mp 6069 497 6163
intro 6164
= 107 0
= 107 108
subst 6036 0 1 497 6055
= 0 6132
+ 20 1
add0 20
law 6171
refl 6170
law 6173
subst 6169 6170 20 6172 6174
subst 6167 1 0 6168 6175
subst 6166 28 8 497 6176
mp 40 497 6177
intro 6178
dne 6179
mp 6069 497 6180
intro 6181
mp 157 6165 6182
intro 6183
dne 6184
mp 6069 497 6185
intro 6186
gen 6187
mp 102 497 6188
intro 6189
dne 6190
intro 6191
intro 6192
gen 6193
gen 6194
mp 181 6065 6195
intro 6196
= 11 141
imp 6198 89
all 6199
imp 6200 89
imp 189 6201
all 6202
imp 171 6203
all 6204
imp 97 89
= 11 1
imp 6207 89
all 6208
imp 6209 89
imp 6206 6210
all 6211
ind 171
spec 97 0 497
mp 97 497 6214
intro 6215
dne 6216
intro 6217
gen 6218
mp 6212 6213 6219
= 28 205
imp 6221 89
all 6222
imp 6223 89
= 11 626
imp 6225 89
all 6226
imp 6227 89
spec 148 0 497
spec 147 20 6229
= 123 8
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
= 11 122
imp 6236 89
all 6237
imp 6238 89
imp 6235 6239
spec 6240 0 497
= 627 9
imp 6242 89
all 6243
imp 6244 89
imp 6234 6245
spec 148 20 497
spec 6246 0 6247
mp 116 6248 497
subst 5911 158 8 6087 6249
mp 6069 497 6250
intro 6251
mp 6040 6241 6252
mp 6044 6230 6253
subst 6228 158 8 6087 6254
mp 6224 497 6255
intro 6256
gen 6257
mp 161 6071 6258
intro 6259
dne 6260
mp 6201 497 6261
intro 6262
= 11 205
imp 6264 89
all 6265
imp 6266 89
spec 97 9 497
subst 6267 1 0 6168 6268
mp 6201 497 6269
intro 6270
mp 157 6263 6271
intro 6272
dne 6273
intro 6274
gen 6275
intro 6276
gen 6277
mp 6205 6220 6278
mp 172 6197 6279
intro 6280
= 158 1
imp 6282 89
= 9 158
imp 6284 89
all 6285
imp 6286 89
imp 6283 6287
imp 163 6288
all 6289
= 1 1
imp 6291 89
= 1 158
imp 6293 89
all 6294
imp 6295 89
imp 6292 6296
ind 163
mp 6291 497 1964
intro 6299
dne 6300
intro 6301
mp 6297 6298 6302
= 158 158
spec 6285 0 497
refl 158
law 6306
mp 6304 6305 6307
intro 6308
intro 6309
intro 6310
gen 6311
mp 6290 6303 6312
mp 164 6281 6313
intro 6314
nz 0
law 6316
+ 8 158
= 6318 5868
+ 0 9
= 6320 2
= 9 1
imp 6321 6322
+ 0 141
= 6324 16
= 141 8
imp 6325 6326
all 6327
spec 49 158 497
spec 6328 1 6329
spec 6323 8 6330
+ 20 9
= 6332 0
+ 141 8
= 6334 0
= 0 6170
add0 8
law 6337
refl 5868
law 6339
subst 6336 5868 8 6338 6340
subst 6335 8 5868 6341 497
+ 57 16
= 0 6334
+ 5080 8
= 6345 0
+ 57 21
= 6347 713
refl 5260
law 6349
subst 6348 11 16 3008 6350
+ 5080 0
+ 57 28
= 6352 6353
spec 5270 8 5271
spec 6354 0 6355
subst 6346 5260 6343 6351 6356
= 6334 16
= 141 0
spec 3006 57 3007
+ 20 57
= 0 6361
= 6361 0
s 6170
= 6364 158
refl 5869
law 6366
subst 6365 5868 8 6338 6367
addS 8 1
law 6369
subst 6363 5869 9 6368 6370
refl 5238
law 6372
subst 6362 5238 9 6371 6373
subst 6359 5238 2886 6360 6374
refl 10
law 6376
subst 6358 9 2886 6375 6377
subst 6335 5268 6343 6357 6378
subst 6344 10 6343 6379 6377
+ 20 2886
= 6381 0
+ 20 713
= 6383 6353
spec 2999 57 3000
spec 6384 0 6385
subst 6382 5260 6343 6351 6386
= 6332 28
refl 6318
law 6389
subst 6388 158 713 5880 6390
subst 6333 5259 6343 6387 6391
subst 6333 6343 10 6380 6392
subst 6333 10 5868 6342 6393
mp 6319 6331 6394
mp 6282 6317 6395
mp 89 497 6396
intro 6397
gen 6398
mp 152 497 6399
intro 6400
dne 6401
intro 6402
gen 6403
mp 155 6315 6404
intro 6405
= 206 141
imp 6407 89
all 6408
imp 6409 89
spec 6408 0 497
+ 205 8
= 6412 158
= 0 3015
refl 28
law 6415
subst 6414 28 8 497 6416
subst 6084 8 28 6417 6086
= 6412 0
+ 57 45
s 28
s 3015
= 0 6422
= 6422 0
+ 45 57
+ 5490 57
= 6426 0
+ 0 5080
spec 5261 20 5263
+ 0 6361
+ 8 6127
= 6431 11
spec 5764 57 5765
refl 6430
law 6434
subst 6432 6361 5080 6433 6435
+ 5490 0
= 6437 2997
spec 25 20 5370
spec 6438 57 6439
subst 6427 6430 6428 6436 6440
subst 6427 6428 6420 6429 6441
s 45
= 0 6426
+ 45 1
s 6445
+ 5490 1
s 6447
= 6448 158
add0 45
law 6450
refl 6446
law 6452
subst 6449 6445 45 6451 6453
addS 45 1
law 6455
subst 6427 6446 6443 6454 6456
refl 6425
law 6458
subst 6444 6425 6443 6457 6459
= 6422 158
refl 6421
law 6462
subst 6461 28 45 5766 6463
subst 6424 6443 6425 6460 6464
subst 6424 6425 6420 6442 6465
subst 6423 6421 6420 6466 6463
+ 6115 8
= 6468 0
+ 57 3015
= 6470 713
refl 6353
law 6472
subst 6471 28 45 5766 6473
= 6116 6096
spec 5270 20 5271
spec 6475 0 6476
subst 6469 6353 6420 6474 6477
= 6412 16
= 205 0
= 0 6127
= 6127 0
= 6133 158
refl 6364
law 6484
subst 6483 6170 20 6172 6485
addS 20 1
law 6487
subst 6482 6364 141 6486 6488
refl 6361
law 6490
subst 6481 6361 141 6489 6491
subst 6480 6361 5080 6433 6492
refl 142
law 6494
subst 6479 141 5080 6493 6495
subst 6419 6352 6420 6478 6496
subst 6419 6420 6421 6467 6497
subst 6413 28 8 6418 6498
mp 143 6411 6499
intro 6500
mp 6410 497 6501
intro 6502
gen 6503
mp 102 497 6504
intro 6505
dne 6506
intro 6507
gen 6508
gen 6509
mp 149 6406 6510
intro 6511
* 500 107
+ 6513 0
= 6514 128
imp 6515 89
all 6516
imp 6517 89
* 489 122
+ 6519 0
= 6520 6513
imp 6521 89
all 6522
imp 6523 89
+ 2805 2967
+ 6513 6525
= 6526 128
spec 6522 6525 497
* 20 122
+ 6529 70
+ 6519 6530
= 6531 2852
= 0 500
+ 489 20
= 0 6534
refl 5544
law 6536
subst 6535 5544 122 497 6537
refl 122
law 6539
subst 6533 122 5544 6538 6540
* 6534 8
+ 6529 6542
+ 6519 6543
* 6534 0
= 6544 6545
= 0 5559
refl 108
law 6548
subst 6547 108 20 497 6549
subst 6075 20 108 6550 6081
= 6544 0
* 0 500
* 107 500
+ 2805 6554
+ 6553 6555
+ 70 6556
* 5544 108
* 6534 5559
= 0 6559
= 6559 0
+ 8 500
* 6562 5763
+ 20 489
+ 8 122
* 6564 6565
= 6566 0
+ 70 2805
+ 6553 6554
+ 6568 6569
+ 2794 6529
* 8 489
* 122 489
+ 6572 6573
+ 6571 6574
= 6575 0
+ 2805 6569
+ 70 6577
+ 6529 6574
+ 2794 6579
+ 2794 0
= 6580 6581
+ 6572 0
+ 6529 6583
+ 6529 0
+ 6572 6585
= 6584 6586
+ 6554 11
+ 6554 0
+ 8 6589
= 6588 6590
all 6591
spec 37 2805 497
spec 6592 6553 6593
spec 6587 6554 6594
refl 6578
law 6596
subst 6582 6577 6556 6595 6597
+ 6571 0
+ 2794 6585
= 6599 6600
+ 2803 8
+ 6602 0
+ 2803 11
= 6603 6604
all 6605
spec 26 70 497
spec 6606 2805 6607
spec 6601 6569 6608
subst 6576 6578 6557 6598 6609
* 8 5763
* 500 5763
+ 6611 6612
* 20 6565
* 489 6565
+ 6614 6615
= 6616 0
+ 6568 6612
+ 6571 6615
= 6619 6599
= 6615 0
* 500 0
+ 6622 6513
* 489 8
+ 6624 6519
= 6625 0
+ 6553 6513
+ 6572 6519
= 6628 6583
* 489 0
* 0 489
= 6630 6631
spec 72 500 497
spec 6632 107 6633
refl 6627
law 6635
subst 6629 6513 6554 6634 6636
+ 0 6519
= 6625 6638
spec 6632 0 6633
refl 6623
law 6641
subst 6639 6622 6553 6640 6642
subst 6626 6627 6569 6637 6643
* 489 11
+ 6624 6630
= 6645 6646
* 681 11
* 681 8
* 681 0
+ 6649 6650
= 6648 6651
all 6652
spec 80 500 497
spec 6653 0 6654
spec 6647 107 6655
subst 6621 6623 6569 6644 6656
refl 6618
law 6658
subst 6620 6612 6569 6657 6659
+ 0 6615
= 6616 6661
= 6614 0
+ 65 2805
+ 75 6529
+ 0 6529
= 6665 6666
= 76 2793
spec 72 8 497
spec 6668 0 6669
refl 6664
law 6671
subst 6667 65 70 6670 6672
all 2986
spec 80 8 497
spec 6674 0 6675
spec 78 107 6676
subst 6663 6664 6568 6673 6677
refl 6613
law 6679
subst 6662 6611 6568 6678 6680
subst 6617 6618 6570 6660 6681
* 6564 0
+ 76 6630
= 6683 6684
* 3015 0
+ 2851 65
= 6686 6687
all 6688
spec 86 8 497
spec 6689 500 6690
spec 6685 5763 6691
subst 6567 6613 6570 6682 6692
subst 6567 6570 6557 6610 6693
* 6562 108
* 6564 5559
= 6696 6683
refl 6695
law 6698
subst 6697 108 5763 6099 6699
* 0 5559
= 6559 6701
+ 489 0
+ 0 489
= 6703 6704
spec 18 500 497
spec 6705 8 6706
refl 6558
law 6708
subst 6702 5544 6562 6707 6709
subst 6561 6695 6563 6700 6710
subst 6561 6563 6557 6694 6711
subst 6560 6558 6557 6712 6709
+ 6553 2805
+ 70 6714
+ 6554 6715
+ 6572 6529
+ 2794 6717
+ 6573 6718
= 6719 0
+ 6554 6714
+ 70 6721
+ 6573 6717
+ 2794 6723
= 6724 6581
= 6723 0
+ 6554 2805
+ 6553 6727
+ 6573 6529
+ 6572 6729
= 6730 6583
+ 6573 0
+ 0 6573
= 6732 6733
spec 18 6554 497
spec 6734 2805 6735
refl 6728
law 6737
subst 6731 6727 6555 6736 6738
+ 6573 6583
+ 6572 6732
= 6740 6741
* 500 681
+ 6743 11
+ 6743 0
+ 8 6745
= 6744 6746
all 6747
spec 37 6554 497
spec 6748 6553 6749
spec 6742 2805 6750
subst 6726 6728 6556 6739 6751
refl 6722
law 6753
subst 6725 6721 6556 6752 6754
+ 6573 6581
+ 2794 6732
= 6756 6757
spec 6748 70 6749
spec 6758 6714 6759
subst 6720 6722 6557 6755 6760
* 5544 0
+ 2805 6762
+ 6554 6763
+ 6573 6543
= 6765 6732
= 6543 0
+ 70 6553
+ 2805 6768
+ 2794 6572
+ 6529 6770
= 6771 0
+ 2805 6553
+ 70 6773
+ 6529 6572
+ 2794 6775
= 6776 6581
= 6585 6666
spec 18 2805 497
spec 6778 6553 6779
refl 6774
law 6781
subst 6777 6773 6714 6780 6782
+ 6529 6581
= 6784 6600
spec 6592 70 6593
spec 6785 6553 6786
subst 6772 6774 6715 6783 6787
= 6543 6585
= 6542 0
* 6562 0
* 6564 8
= 6792 0
+ 65 6622
+ 75 6624
= 6795 0
+ 70 6622
+ 2794 6624
= 6798 6581
refl 6797
law 6800
subst 6799 6622 6553 6640 6801
+ 0 6624
= 6795 6803
refl 6794
law 6805
subst 6804 65 70 6670 6806
subst 6796 6797 6768 6802 6807
spec 6685 0 6691
subst 6793 6794 6768 6808 6809
= 6542 70
refl 6762
law 6812
subst 6811 5544 6562 6707 6813
subst 6790 6791 6768 6810 6814
refl 6763
law 6816
subst 6789 6762 6768 6815 6817
subst 6767 6769 6715 6788 6818
refl 6764
law 6820
subst 6766 6763 6715 6819 6821
+ 0 6543
= 6544 6823
+ 6513 6763
refl 6825
law 6826
subst 6824 6513 6554 6634 6827
subst 6552 6764 6716 6822 6828
subst 6552 6716 6557 6761 6829
subst 6552 6557 6558 6713 6830
subst 6546 108 20 6551 6831
subst 6532 5544 122 6541 6832
mp 6527 6528 6833
intro 6834
mp 6524 497 6835
intro 6836
gen 6837
mp 111 497 6838
intro 6839
dne 6840
mp 6518 497 6841
intro 6842
gen 6843
mp 126 497 6844
intro 6845
dne 6846
intro 6847
intro 6848
gen 6849
gen 6850
gen 6851
gen 6852
mp 140 6512 6853
intro 6854
= 123 20
imp 6856 89
all 6857
imp 6858 89
= 5506 107
imp 6860 89
all 6861
imp 6862 89
= 5447 20
spec 6861 11 497
+ 500 21
= 6866 0
= 6866 16
= 0 122
+ 500 20
= 0 6870
refl 5559
law 6872
subst 6871 5559 107 497 6873
refl 107
law 6875
subst 6869 107 5559 6874 6876
+ 0 6565
+ 6870 8
= 0 6879
= 6879 0
+ 6565 0
+ 20 500
+ 6883 8
= 6884 0
+ 8 5529
spec 35 122 3001
+ 20 5544
= 6888 28
+ 0 500
= 5506 6890
spec 18 122 497
spec 6891 0 6892
refl 5448
law 6894
subst 6889 123 5529 6893 6895
+ 6883 0
+ 20 5506
= 6897 6898
spec 3018 122 3019
spec 6899 0 6900
subst 6885 5448 6886 6896 6901
subst 6885 6886 6878 6887 6902
= 6879 16
spec 6891 8 6892
refl 5560
law 6906
subst 6904 5559 6565 6905 6907
subst 6881 6882 6878 6903 6908
subst 6880 5560 6878 6909 6907
+ 122 16
+ 500 5429
= 6912 0
+ 0 5559
+ 8 6870
= 6915 11
refl 6914
law 6917
subst 6916 5559 6565 6905 6918
+ 489 11
+ 8 6703
= 6920 6921
all 6922
spec 37 122 497
spec 6923 0 6924
spec 5508 8 6925
subst 6913 6914 6878 6919 6926
= 6866 5506
refl 5447
law 6929
subst 6928 11 16 3008 6930
subst 6867 6911 6878 6927 6931
subst 6867 6878 5560 6910 6932
subst 6868 5559 107 6877 6933
subst 6867 108 20 6551 6934
mp 6864 6865 6935
intro 6936
mp 6863 497 6937
intro 6938
gen 6939
mp 111 497 6940
intro 6941
dne 6942
mp 6859 497 6943
intro 6944
gen 6945
mp 111 497 6946
intro 6947
dne 6948
intro 6949
intro 6950
gen 6951
gen 6952
gen 6953
mp 121 6855 6954
intro 6955
= 5868 0
spec 101 1 497
= 6170 0
subst 6959 8 0 497 6338
mp 6957 6958 6960
intro 6961
intro 6962
gen 6963
gen 6964
mp 106 6956 6965
intro 6966
spec 95 0 497
spec 6 0 497
mp 6 6968 6969
intro 6970
gen 6971
mp 98 6967 6972
intro 6973
spec 90 1 497
mp 3 6975 5872
intro 6976
gen 6977
mp 93 6974 6978
intro 6979
* 229 8
= 6981 0
* 0 21
* 8 229
= 6984 0
+ 2793 70
+ 2805 2794
= 6987 0
+ 76 70
+ 130 2794
+ 130 0
= 6990 6991
spec 72 0 497
spec 71 8 6993
refl 6989
law 6995
subst 6992 70 65 6994 6996
+ 0 2794
= 6987 6998
spec 71 20 6993
refl 6986
law 7001
subst 6999 2793 76 7000 7002
subst 6988 6989 83 6997 7003
* 8 108
+ 2805 65
= 7005 7006
spec 80 0 497
spec 79 20 7008
spec 7007 8 7009
subst 6985 6986 83 7004 7010
* 229 0
* 0 229
= 7012 7013
spec 72 21 497
spec 7014 0 7015
subst 6982 6983 83 7011 7016
gen 7017
gen 7018
gen 7019
mp 87 6980 7020
intro 7021
* 20 6318
* 20 158
+ 75 7024
= 7023 7025
imp 78 7026
all 7027
* 8 2
* 8 1
+ 65 7030
= 7029 7031
ind 78
* 20 5868
= 7034 0
= 75 0
+ 65 1
+ 75 1
+ 75 0
= 7038 7039
* 20 1
= 0 7041
mul0 8
law 7043
refl 7030
law 7045
subst 7042 7030 1 7044 7046
refl 7037
law 7048
subst 7040 1 7030 7047 7049
= 0 7038
add0 65
law 7052
subst 7051 7037 65 7053 7049
subst 7036 7037 7031 7050 7054
= 7034 76
refl 7029
law 7057
subst 7056 2 0 5872 7058
subst 7035 65 7031 7055 7059
mp 7032 7033 7060
* 107 6332
= 7062 0
* 20 12
s 21
* 107 7065
= 7066 0
+ 74 20
* 107 21
+ 7069 107
= 7070 0
+ 77 20
+ 2797 130
+ 7073 107
= 7074 0
+ 76 20
+ 75 7076
+ 130 107
+ 2797 7078
+ 2797 0
= 7079 7080
* 107 9
= 0 7082
mulS 20 0
law 7084
refl 7024
law 7086
subst 7083 7024 7076 7085 7087
refl 7077
law 7089
subst 7081 7076 7024 7088 7090
+ 7073 0
+ 2797 6991
= 7092 7093
* 122 107
+ 7095 8
+ 7096 0
+ 7095 11
= 7097 7098
all 7099
spec 26 75 497
spec 7100 76 7101
spec 7094 20 7102
subst 7075 7077 7025 7091 7103
= 7070 5763
refl 7068
law 7106
subst 7105 74 77 497 7107
subst 7071 7072 7025 7104 7108
mulS 20 11
law 7110
subst 7067 7068 7025 7109 7111
= 7062 2851
addS 8 0
law 7114
refl 7023
law 7116
subst 7113 6318 12 7115 7117
subst 7063 7064 7025 7112 7118
intro 7119
gen 7120
mp 7028 7061 7121
gen 7122
gen 7123
mp 81 7022 7124
intro 7125
* 8 158
* 158 8
= 7127 7128
imp 71 7129
all 7130
= 51 54
ind 71
= 7030 0
* 1 8
= 0 7135
spec 55 0 497
refl 54
law 7138
subst 7136 54 1 7137 7139
mul0 0
law 7141
subst 7134 1 54 7140 7142
mp 7132 7133 7143
* 20 9
= 7145 0
+ 65 8
+ 75 20
= 7148 0
+ 70 8
* 9 20
= 0 7151
spec 68 0 497
spec 67 8 7153
refl 7128
law 7155
subst 7152 7128 7150 7154 7156
= 7148 45
refl 7147
law 7159
subst 7158 65 70 497 7160
subst 7149 7150 7128 7157 7161
mulS 8 0
law 7163
subst 7146 7147 7128 7162 7164
intro 7165
gen 7166
mp 7131 7144 7167
gen 7168
mp 73 7126 7169
intro 7170
* 9 158
+ 7127 158
= 7172 7173
imp 67 7174
all 7175
* 158 1
+ 51 1
= 7177 7178
ind 67
* 9 1
= 7181 0
= 1 0
+ 7030 1
= 0 7184
add0 51
law 7186
refl 7178
law 7188
subst 7185 7178 51 7187 7189
= 0 7030
refl 51
law 7192
subst 7191 51 1 7142 7193
subst 7183 51 7178 7190 7194
mul0 158
law 7196
subst 7182 1 7178 7195 7197
mp 7179 7180 7198
* 141 9
= 7200 0
+ 64 9
* 141 8
+ 7203 141
= 7204 0
+ 66 9
+ 75 8
+ 7207 141
= 7208 0
+ 66 8
s 7210
+ 7207 20
s 7212
= 7213 0
+ 7147 0
s 7215
+ 7148 8
s 7217
= 7218 0
+ 7147 158
+ 7148 9
= 7221 6320
= 0 7145
refl 7127
law 7224
subst 7223 7127 7147 7164 7225
refl 7220
law 7227
subst 7222 7147 7127 7226 7228
= 0 7221
addS 7147 0
law 7231
subst 7230 7220 7216 7232 7228
subst 7219 7220 7173 7229 7233
= 7213 158
+ 7207 0
+ 7039 8
= 7236 7237
+ 2797 8
+ 7239 0
+ 7080 8
= 7240 7241
all 7242
spec 32 65 497
spec 7243 0 7244
spec 7238 8 7245
refl 7211
law 7247
subst 7235 7210 7215 7246 7248
subst 7214 7216 7173 7234 7249
addS 66 8
law 7251
subst 7209 7211 7173 7250 7252
= 7204 6324
refl 7202
law 7255
subst 7254 64 66 497 7256
subst 7205 7206 7173 7253 7257
mulS 9 0
law 7259
subst 7201 7202 7173 7258 7260
intro 7261
gen 7262
mp 7176 7199 7263
gen 7264
mp 69 7171 7265
intro 7266
* 57 158
= 7268 158
imp 62 7269
all 7270
* 57 1
= 7272 1
ind 62
mul0 57
law 7275
mp 7273 7274 7276
* 57 9
= 7278 0
+ 61 57
+ 532 57
= 7281 0
+ 61 1
s 7283
+ 532 1
s 7285
= 7286 0
s 61
= 533 158
refl 7288
law 7290
subst 7289 61 0 497 7291
= 7286 158
add0 61
law 7294
refl 7284
law 7296
subst 7293 7283 61 7295 7297
subst 7287 7288 158 7292 7298
addS 61 1
law 7300
subst 7282 7284 158 7299 7301
mulS 57 0
law 7303
subst 7279 7280 158 7302 7304
intro 7305
gen 7306
mp 7271 7277 7307
mp 63 7267 7308
intro 7309
* 8 57
= 7311 0
+ 51 0
+ 7030 8
= 7314 0
= 7314 16
refl 7313
law 7317
subst 7316 51 1 7142 7318
subst 7315 5 0 6969 7319
mulS 0 1
law 7321
subst 7312 7313 0 7320 7322
gen 7323
mp 60 7310 7324
intro 7325
* 1 158
= 7327 1
imp 55 7328
all 7329
* 1 1
= 7331 1
ind 55
mul0 1
law 7334
mp 7332 7333 7335
* 1 9
= 7337 0
+ 54 1
+ 7135 1
= 7340 0
add0 54
law 7342
subst 7341 54 1 497 7343
mulS 1 0
law 7345
subst 7338 7339 1 7344 7346
intro 7347
gen 7348
mp 7330 7336 7349
mp 56 7326 7350
intro 7351
gen 7142
mp 53 7352 7353
intro 7354
= 108 28
= 107 20
imp 7356 7357
= 123 11
= 122 8
imp 7359 7360
all 7361
spec 43 20 497
spec 7362 8 7363
spec 7358 0 7364
= 3015 0
= 5490 0
spec 17 8 5326
subst 7367 16 11 7368 497
subst 7366 45 11 7369 5766
mp 39 7365 7370
intro 7371
gen 7372
gen 7373
gen 7374
mp 50 7355 7375
intro 7376
+ 20 158
= 7378 6318
imp 7379 40
imp 41 7380
all 7381
= 5868 2
imp 7383 99
ind 41
subst 6959 2 0 5872 497
subst 6050 5868 0 7386 6341
intro 7387
mp 7384 7385 7388
= 6421 12
inj 28 11
law 7391
+ 107 9
= 7393 0
subst 7394 6318 12 7115 497
= 0 7393
addS 20 0
law 7397
refl 7378
law 7399
subst 7396 7378 6421 7398 7400
subst 6424 7378 12 7395 7401
mp 7390 7392 7402
mp 39 497 7403
intro 7404
intro 7405
gen 7406
mp 7382 7389 7407
gen 7408
gen 7409
mp 44 7377 7410
intro 7411
+ 107 21
= 7413 0
+ 229 8
= 7415 0
+ 5429 0
+ 5587 0
= 7418 5445
spec 3018 20 3019
spec 7419 0 7420
= 7415 16
spec 5764 8 5765
refl 22
law 7424
subst 7422 21 5429 7423 7425
subst 7416 7417 34 7421 7426
= 0 7415
+ 229 0
= 7429 5444
spec 5562 8 5563
spec 7430 0 7431
subst 7428 22 23 7432 7425
subst 7414 22 34 7427 7433
gen 7434
gen 7435
gen 7436
mp 38 7412 7437
intro 7438
+ 20 16
+ 3015 20
= 0 7441
spec 5562 0 5563
spec 3017 8 7443
refl 29
law 7445
subst 7442 29 7440 7444 7446
= 7413 108
refl 23
law 7449
subst 7448 11 16 3008 7450
subst 7414 7440 29 7447 7451
subst 7416 23 29 7452 7432
gen 7453
gen 7454
gen 7455
mp 33 7439 7456
intro 7457
+ 21 158
+ 20 6318
= 7459 7460
imp 24 7461
all 7462
+ 11 1
+ 8 2
= 7464 7465
ind 24
+ 21 1
= 7468 0
= 21 28
= 0 5868
refl 2
law 7472
subst 7471 2 0 5872 7473
refl 11
law 7475
subst 7470 0 2 7474 7476
add0 11
law 7478
subst 7469 11 7465 7477 7479
mp 7466 7467 7480
+ 229 9
= 7482 0
s 22
s 7415
= 7485 0
s 23
s 7413
= 7488 0
+ 20 12
+ 107 7065
= 7491 108
= 0 6332
subst 7493 6318 12 7115 6390
refl 7490
law 7495
subst 7492 12 6318 7494 7496
= 0 7491
addS 20 11
law 7499
subst 7498 7490 7487 7500 7496
subst 7489 7490 7460 7497 7501
= 7485 158
refl 7484
law 7504
subst 7503 22 23 497 7505
subst 7486 7487 7460 7502 7506
addS 21 0
law 7508
subst 7483 7484 7460 7507 7509
intro 7510
gen 7511
mp 7463 7481 7512
gen 7513
gen 7514
mp 27 7458 7515
intro 7516
+ 158 8
= 6318 7518
imp 17 7519
all 7520
= 2 5
ind 17
+ 1 8
= 0 7524
refl 5
law 7526
subst 7525 5 0 6969 7527
subst 6957 0 5 7528 5872
mp 7522 7523 7529
= 7065 0
s 16
+ 9 20
= 0 7533
spec 14 0 497
spec 13 8 7535
refl 7518
law 7537
subst 7534 7518 7532 7536 7538
= 7065 158
refl 12
law 7541
subst 7540 11 16 497 7542
subst 7531 7532 7518 7539 7543
subst 6333 12 7518 7544 7115
intro 7545
gen 7546
mp 7521 7530 7547
gen 7548
mp 19 7517 7549
intro 7550
+ 9 158
s 6318
= 7552 7553
imp 13 7554
all 7555
+ 158 1
= 7557 5867
ind 13
+ 9 1
= 7560 0
subst 6284 0 2 7474 6307
add0 158
law 7563
subst 7561 158 5867 7562 7564
mp 7558 7559 7565
+ 141 9
= 7567 0
s 10
s 6334
= 7570 0
s 12
s 7065
= 7573 158
refl 7572
law 7575
subst 7574 12 6318 7494 7576
= 7570 158
refl 7569
law 7579
subst 7578 10 12 497 7580
subst 7571 7572 7553 7577 7581
addS 9 0
law 7583
subst 7568 7569 7553 7582 7584
intro 7585
gen 7586
mp 7556 7566 7587
gen 7588
mp 15 7551 7589
intro 7590
+ 1 158
= 7592 158
imp 6 7593
all 7594
= 5160 1
ind 6
add0 1
law 7598
mp 7596 7597 7599
+ 1 9
= 7601 0
s 5
s 7524
= 7604 158
refl 7603
law 7606
subst 7605 5 0 497 7607
addS 1 0
law 7609
subst 7602 7603 158 7608 7610
intro 7611
gen 7612
mp 7595 7600 7613
mp 7 7591 7614
intro 7615
gen 5872
mp 4 7616 7617"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))) → ((∀ n6 : Nat, (((((n0 * n3) * n4) + n6) = n5) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))) → ((∀ n6 : Nat, (((((n0 * n3) * n4) + n6) = n5) → False)) → False)))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))))))))))) → False)) → False) → ((∀ n6 : Nat, (((((n0 * n3) * n4) + n6) = n5) → False)) → False))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((((n0 * n3) * n4) + n6) = n5) → False)) → False)))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0)))) → False)) → False) → (((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((((n0 * n3) * n4) + n6) = n5) → False)) → False))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0)) → (((∃ n6 : Nat, (((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → ((n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))))))))))))))))) → (∃ n6 : Nat, ((((n0 * n3) * n4) + n6) = n5))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0)) → (((∃ n6 : Nat, (((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → ((n1 = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))) → (∃ n6 : Nat, ((((n0 * n3) * n4) + n6) = n5))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0)) → (((∃ n6 : Nat, (((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))))) → (∃ n6 : Nat, ((((n0 * n3) * n4) + n6) = n5)))))))))))))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0)) → (((∃ n6 : Nat, (((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))))))))))))))))) + n6) = n1)) → (∃ n6 : Nat, ((((n0 * n3) * n4) + n6) = n5))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (((Nat.succ (Nat.succ 0)) * (Nat.succ 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0)) + 0) + n6) = n0)) → (((∃ n6 : Nat, (((n1 * n1) + n6) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n6 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n6) = ((Nat.succ n1) * (Nat.succ n1))))) → (((((Nat.succ (Nat.succ (Nat.succ 0))) = 0) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ (Nat.succ (Nat.succ 0))))) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = (Nat.succ (Nat.succ (Nat.succ 0))))) ∧ ((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) + n6) = ((Nat.succ (Nat.succ 0)) * n0)))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * ((Nat.succ (Nat.succ 0)) * n0))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n3)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n4)))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n5)))))))) → (∃ n6 : Nat, ((((n0 * n3) * n4) + n6) = n5)))))))))))))))))) :=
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
