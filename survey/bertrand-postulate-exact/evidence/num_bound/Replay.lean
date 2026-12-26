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
all 175"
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
s 133
+ 229 0
v n5
s 231
= 230 232
imp 233 95
all 234
imp 235 95
* 229 8
+ 237 118
= 238 231
* 229 0
+ 240 20
= 241 231
imp 242 210
imp 239 243
imp 236 244
all 245
all 246
all 247
all 248
all 249
all 250
s 118
= 175 252
imp 253 95
all 254
imp 255 95
* 252 0
+ 257 20
= 258 133
imp 259 95
all 260
imp 261 95
imp 262 95
imp 256 263
imp 264 95
= 10 252
imp 266 95
all 267
imp 268 95
+ 257 8
= 270 133
imp 271 95
all 272
imp 273 95
imp 274 95
imp 269 275
imp 276 95
imp 277 110
imp 265 278
all 279
all 280
all 281
all 282
* 174 118
s 284
= 10 285
imp 286 95
all 287
imp 288 95
* 0 285
+ 290 8
= 133 291
imp 292 95
all 293
imp 294 95
imp 295 95
imp 289 296
imp 297 95
* 285 0
+ 299 8
= 300 133
imp 301 95
all 302
imp 303 95
imp 304 95
imp 289 305
imp 306 95
imp 298 307
all 308
all 309
all 310
all 311
* 252 133
s 313
= 175 314
imp 315 95
all 316
imp 317 95
* 0 314
+ 319 20
= 231 320
imp 321 95
all 322
imp 323 95
imp 324 95
imp 318 325
imp 326 95
= 10 314
imp 328 95
all 329
imp 330 95
+ 319 8
= 231 332
imp 333 95
all 334
imp 335 95
imp 336 95
imp 331 337
imp 338 95
imp 339 110
imp 327 340
all 341
all 342
all 343
all 344
all 345
s 57
+ 347 0
* 57 8
s 349
= 348 350
imp 351 95
all 352
imp 353 95
* 0 350
+ 355 57
= 20 356
imp 357 95
all 358
imp 359 95
imp 360 95
imp 354 361
imp 362 95
= 175 1
imp 364 95
all 365
imp 366 95
v n6
* 8 368
s 369
+ 370 0
s 174
* 372 118
s 373
= 371 374
imp 375 95
all 376
imp 377 95
* 0 374
+ 379 369
= 133 380
imp 381 95
all 382
imp 383 95
imp 384 95
imp 378 385
imp 386 95
imp 298 387
imp 367 388
all 389
all 390
+ 252 0
= 392 350
imp 393 95
all 394
imp 395 95
+ 355 118
= 20 397
imp 398 95
all 399
imp 400 95
imp 401 95
imp 396 402
imp 403 95
imp 404 95
imp 391 405
imp 406 95
imp 407 95
imp 363 408
imp 409 95
imp 410 95
all 411
imp 412 95
imp 413 95
all 414
imp 415 95
= 0 57
imp 416 417
all 418
all 419
+ 57 0
= 421 9
imp 422 95
all 423
imp 424 95
all 425
= 270 20
imp 427 95
all 428
imp 429 95
imp 430 95
imp 269 431
imp 432 95
imp 433 95
all 434
imp 435 95
all 436
all 437
imp 307 298
all 439
all 440
all 441
all 442
imp 298 95
all 444
imp 445 95
all 446
all 447
all 448
s 368
= 175 450
imp 451 95
all 452
imp 453 95
v n7
* 8 455
s 456
+ 457 0
= 458 374
imp 459 95
all 460
imp 461 95
+ 379 456
= 133 463
imp 464 95
all 465
imp 466 95
imp 467 95
imp 462 468
imp 469 95
imp 298 470
imp 454 471
all 472
all 473
s 229
* 475 8
s 476
= 392 477
imp 478 95
all 479
imp 480 95
* 0 477
+ 482 118
= 20 483
imp 484 95
all 485
imp 486 95
imp 487 95
imp 481 488
imp 489 95
imp 490 95
imp 474 491
imp 492 95
imp 493 95
imp 363 494
imp 495 95
imp 496 95
all 497
imp 498 95
imp 499 95
all 500
imp 501 95
= 175 455
imp 503 95
all 504
imp 505 95
v n8
* 8 507
s 508
+ 509 0
= 510 374
imp 511 95
all 512
imp 513 95
+ 379 508
= 133 515
imp 516 95
all 517
imp 518 95
imp 519 95
imp 514 520
imp 521 95
imp 298 522
imp 506 523
all 524
all 525
* 232 8
s 527
= 392 528
imp 529 95
all 530
imp 531 95
* 0 528
+ 533 118
= 20 534
imp 535 95
all 536
imp 537 95
imp 538 95
imp 532 539
imp 540 95
imp 541 95
imp 526 542
imp 543 95
imp 544 95
imp 363 545
imp 546 95
imp 547 95
all 548
imp 549 95
imp 550 95
all 551
imp 552 95
* 0 118
= 8 554
imp 555 95
imp 553 556
imp 557 95
imp 558 95
all 559
imp 560 95
imp 502 561
all 562
all 563
all 564
= 230 528
imp 566 95
all 567
imp 568 95
+ 533 133
= 20 570
imp 571 95
all 572
imp 573 95
imp 574 95
imp 569 575
imp 576 95
imp 577 95
imp 526 578
imp 579 95
imp 580 95
imp 363 581
imp 582 95
imp 583 95
all 584
imp 585 95
imp 586 95
all 587
imp 588 95
imp 553 110
imp 589 590
all 591
all 592
all 593
all 594
+ 0 57
= 199 596
all 597
* 347 118
+ 599 8
* 347 20
+ 601 0
+ 600 602
+ 118 20
* 347 604
+ 605 11
= 603 606
all 607
all 608
all 609
all 610
* 347 0
+ 612 347
* 347 596
+ 614 1
= 613 615
all 616
+ 57 57
* 347 57
+ 619 1
= 618 620
= 347 620
* 347 8
+ 623 0
* 20 624
* 347 75
+ 626 76
= 625 627
all 628
all 629
all 630
* 620 620
* 347 620
+ 633 1
= 632 634
+ 620 57
+ 619 57
= 636 637
s 347
= 639 637
+ 637 57
= 641 634
s 639
= 643 634
* 8 231
s 645
+ 646 0
= 647 374
imp 648 95
all 649
imp 650 95
+ 379 645
= 133 652
imp 653 95
all 654
imp 655 95
imp 656 95
imp 651 657
imp 658 95
imp 298 659
imp 367 660
all 661
all 662
imp 363 95
imp 663 664
imp 665 95
imp 666 95
imp 363 667
imp 668 95
imp 669 95
all 670
imp 671 95
imp 672 95
all 673
imp 674 95
all 675
= 421 20
imp 677 95
all 678
imp 679 95
= 421 8
imp 681 95
all 682
imp 683 95
= 421 75
imp 685 95
all 686
imp 687 95
imp 684 688
imp 680 689
all 690
all 691
* 118 0
= 693 20
imp 694 95
all 695
imp 696 95
= 693 75
imp 698 95
all 699
imp 700 95
imp 697 701
all 702
all 703
all 704
imp 179 114
all 706
all 707
= 28 75
imp 709 95
all 710
imp 711 95
imp 684 712
all 713
all 714
= 11 118
imp 716 95
all 717
imp 718 95
= 65 20
imp 720 95
all 721
imp 722 95
imp 719 723
imp 684 724
all 725
imp 127 95
imp 726 727
imp 728 95
imp 729 95
imp 684 730
imp 731 95
imp 732 95
all 733
imp 734 95
all 735
all 736
imp 684 203
all 738
* 8 8
* 8 740
s 741
= 64 742
imp 743 95
all 744
imp 745 95
imp 684 746
all 747
* 118 20
* 749 65
* 154 76
= 750 751
all 752
all 753
all 754
all 755
= 421 133
imp 757 95
all 758
imp 759 95
= 11 133
imp 761 95
all 762
imp 763 95
= 65 231
imp 765 95
all 766
imp 767 95
imp 764 768
imp 684 769
all 770
= 28 118
imp 772 95
all 773
imp 774 95
* 174 231
s 776
* 777 8
* 252 231
s 779
* 780 0
s 781
= 778 782
imp 783 95
all 784
imp 785 95
imp 786 95
all 787
imp 788 95
imp 225 789
imp 775 790
imp 771 791
imp 760 792
all 793
all 794
all 795
all 796
s 76
* 8 798
+ 799 0
* 20 800
s 801
s 75
* 803 798
= 802 804
all 805
all 806
all 807
= 65 118
imp 809 95
all 810
imp 811 95
imp 210 812
imp 684 813
all 814
= 10 118
imp 816 95
all 817
imp 818 95
* 9 133
s 820
* 821 0
* 314 20
s 823
= 822 824
imp 825 95
all 826
imp 827 95
imp 819 828
all 829
imp 830 95
all 831
imp 832 95
imp 815 833
imp 680 834
all 835
all 836
s 257
+ 749 8
* 838 839
+ 20 840
* 0 839
+ 842 20
* 843 252
+ 844 8
= 841 845
all 846
all 847
all 848
all 849
* 314 0
= 851 8
imp 852 95
all 853
imp 854 95
+ 231 8
= 856 320
imp 857 95
all 858
imp 859 95
imp 860 95
imp 318 861
imp 862 95
imp 855 863
imp 327 864
all 865
all 866
all 867
all 868
all 869
= 421 118
imp 871 95
all 872
imp 873 95
= 65 133
imp 875 95
all 876
imp 877 95
imp 719 878
imp 684 879
all 880
= 8 320
imp 882 95
all 883
imp 884 95
imp 885 95
imp 318 886
imp 887 95
= 175 231
imp 889 95
all 890
imp 891 95
* 174 368
s 893
= 10 894
imp 895 95
all 896
imp 897 95
* 0 894
+ 899 8
= 455 900
imp 901 95
all 902
imp 903 95
imp 904 95
imp 898 905
imp 906 95
= 118 900
imp 908 95
all 909
imp 910 95
imp 911 95
imp 898 912
imp 913 95
imp 907 914
imp 892 915
all 916
all 917
imp 918 95
imp 888 919
imp 920 95
imp 921 95
all 922
imp 923 95
imp 719 924
imp 881 925
imp 874 926
all 927
all 928
all 929
all 930
imp 298 764
all 932
all 933
all 934
all 935
= 134 8
imp 937 95
all 938
imp 939 95
* 174 133
s 941
= 10 942
imp 943 95
all 944
imp 945 95
* 0 942
+ 947 8
= 118 948
imp 949 95
all 950
imp 951 95
imp 952 95
imp 946 953
imp 954 95
imp 907 955
imp 892 956
all 957
all 958
imp 959 95
all 960
imp 961 95
imp 940 962
imp 726 963
imp 684 964
all 965
all 966
all 967
all 968
s 237
= 392 970
imp 971 95
all 972
imp 973 95
* 0 970
+ 975 118
= 20 976
imp 977 95
all 978
imp 979 95
imp 980 95
imp 974 981
imp 982 95
= 175 368
imp 984 95
all 985
imp 986 95
* 174 455
s 988
= 10 989
imp 990 95
all 991
imp 992 95
* 0 989
+ 994 8
= 507 995
imp 996 95
all 997
imp 998 95
imp 999 95
imp 993 1000
imp 1001 95
imp 1002 298
imp 987 1003
all 1004
all 1005
imp 1006 95
imp 983 1007
imp 1008 95
imp 1009 95
all 1010
imp 1011 95
imp 1012 95
all 1013
imp 1014 95
all 1015
all 1016
all 1017
all 1018
* 174 507
s 1020
= 10 1021
imp 1022 95
all 1023
imp 1024 95
v n9
* 0 1021
+ 1027 8
= 1026 1028
imp 1029 95
all 1030
imp 1031 95
imp 1032 95
imp 1025 1033
imp 1034 95
imp 1035 907
imp 892 1036
all 1037
all 1038
= 175 118
imp 1040 95
all 1041
imp 1042 95
= 231 948
imp 1044 95
all 1045
imp 1046 95
imp 1047 95
imp 946 1048
imp 1049 95
imp 1050 907
imp 1043 1051
imp 1039 1052
all 1053
all 1054
all 1055
all 1056
all 1057
all 1058
all 1059
imp 987 471
all 1061
all 1062
imp 983 95
imp 1063 1064
imp 1065 95
imp 1066 95
imp 363 1067
imp 1068 95
imp 1069 95
all 1070
imp 1071 95
imp 1072 95
all 1073
imp 1074 95
* 118 231
s 1076
+ 1077 0
= 1078 477
imp 1079 95
all 1080
imp 1081 95
+ 482 1076
= 20 1083
imp 1084 95
all 1085
imp 1086 95
imp 1087 95
imp 1082 1088
imp 1089 95
imp 1090 95
imp 474 1091
imp 1092 95
imp 1093 95
imp 363 1094
imp 1095 95
imp 1096 95
all 1097
imp 1098 95
imp 1099 95
all 1100
imp 1101 95
imp 1075 1102
all 1103
all 1104
all 1105
* 8 1026
s 1107
+ 1108 0
= 1109 374
imp 1110 95
all 1111
imp 1112 95
+ 379 1107
= 133 1114
imp 1115 95
all 1116
imp 1117 95
imp 1118 95
imp 1113 1119
imp 1120 95
imp 298 1121
imp 987 1122
all 1123
all 1124
imp 1125 1064
imp 1126 95
imp 1127 95
imp 363 1128
imp 1129 95
imp 1130 95
all 1131
imp 1132 95
imp 1133 95
all 1134
imp 1135 95
+ 507 368
= 175 1137
imp 1138 95
all 1139
imp 1140 95
imp 1141 1122
all 1142
all 1143
* 231 118
s 1145
+ 1146 0
+ 368 133
s 1148
* 1149 8
s 1150
= 1147 1151
imp 1152 95
all 1153
imp 1154 95
* 0 1151
+ 1156 1145
= 20 1157
imp 1158 95
all 1159
imp 1160 95
imp 1161 95
imp 1155 1162
imp 1163 95
imp 1164 95
imp 1144 1165
imp 1166 95
imp 1167 95
imp 363 1168
imp 1169 95
imp 1170 95
all 1171
imp 1172 95
imp 1173 95
all 1174
imp 1175 95
imp 1136 1176
all 1177
all 1178
imp 1075 1179
all 1180
all 1181
all 1182
* 507 368
= 175 1184
imp 1185 95
all 1186
imp 1187 95
imp 1188 1122
all 1189
all 1190
* 368 133
s 1192
* 1193 8
s 1194
= 392 1195
imp 1196 95
all 1197
imp 1198 95
* 0 1195
+ 1200 118
= 20 1201
imp 1202 95
all 1203
imp 1204 95
imp 1205 95
imp 1199 1206
imp 1207 95
imp 1208 95
imp 1191 1209
imp 1210 95
imp 1211 95
imp 363 1212
imp 1213 95
imp 1214 95
all 1215
imp 1216 95
imp 1217 95
all 1218
imp 1219 95
imp 1075 1220
all 1221
all 1222
imp 1075 1223
all 1224
all 1225
all 1226
* 620 634
* 347 634
+ 1229 1
= 1228 1230
+ 1230 57
+ 1229 57
= 1232 1233
* 347 1230
+ 1235 1
+ 1236 620
* 347 1233
+ 1238 1
= 1237 1239
* 620 1233
= 1241 1239
* 620 1239
* 347 1239
+ 1244 1
= 1243 1245
* 620 1245
* 347 1245
+ 1248 1
= 1247 1249
* 620 1249
* 347 1249
+ 1252 1
= 1251 1253
* 620 1253
* 347 1253
+ 1256 1
= 1255 1257
+ 1257 57
+ 1256 57
= 1259 1260
* 620 1230
= 1262 1236
+ 1236 57
+ 1235 57
= 1264 1265
+ 634 57
+ 633 57
= 1267 1268
s 643
= 1270 1268
+ 1268 57
* 347 637
+ 1273 1
= 1272 1274
s 1270
= 1276 1274
+ 1274 57
+ 1273 57
= 1278 1279
s 1276
= 1281 1279
+ 1279 57
= 1283 1230
s 1281
= 1285 1230
s 1285
= 1287 1233
+ 1233 57
* 347 1268
+ 1290 1
= 1289 1291
s 1287
= 1293 1291
+ 1291 57
+ 1290 57
= 1295 1296
s 1293
= 1298 1296
+ 1296 57
* 347 1274
+ 1301 1
= 1300 1302
s 1298
= 1304 1302
+ 1302 57
+ 1301 57
= 1306 1307
s 1304
= 1309 1307
+ 1307 57
* 347 1279
+ 1312 1
= 1311 1313
s 1309
= 1315 1313
+ 1313 57
+ 1312 57
= 1317 1318
s 1315
= 1320 1318
+ 1318 57
= 1322 1236
s 1320
= 1324 1236
s 1324
= 1326 1265
* 1265 620
* 347 1265
+ 1329 1
= 1328 1330
* 1265 634
* 347 1330
+ 1333 1
= 1332 1334
* 1265 1230
* 347 1334
+ 1337 1
= 1336 1338
+ 1265 57
= 1340 1239
+ 1330 620
= 1342 1245
+ 1334 634
= 1344 1249
+ 1338 1230
= 1346 1253
* 347 1338
+ 1348 1
+ 1349 1265
= 1350 1260
* 1265 1265
= 1352 1260
* 57 620
= 1354 620
* 57 634
= 1356 634
* 57 1230
= 1358 1230
* 57 1265
= 1360 1265
= 175 57
imp 1362 95
all 1363
imp 1364 95
imp 1365 660
all 1366
all 1367
s 623
= 392 1369
imp 1370 95
all 1371
imp 1372 95
* 0 1369
+ 1374 118
= 20 1375
imp 1376 95
all 1377
imp 1378 95
imp 1379 95
imp 1373 1380
imp 1381 95
imp 1382 95
imp 1368 1383
imp 1384 95
imp 1385 95
imp 363 1386
imp 1387 95
imp 1388 95
all 1389
imp 1390 95
imp 1391 95
all 1392
imp 1393 95
all 1394
+ 634 620
= 1396 1274
* 620 637
= 1398 1274
+ 1302 620
= 1400 1313
* 620 1279
= 1402 1313
* 347 1313
+ 1404 1
+ 1405 620
* 347 1318
+ 1407 1
= 1406 1408
* 620 1318
= 1410 1408
+ 1408 57
+ 1407 57
= 1412 1413
+ 1239 57
+ 1238 57
= 1415 1416
+ 1245 637
* 347 1416
+ 1419 57
= 1418 1420
+ 1249 1279
* 347 1420
+ 1423 57
= 1422 1424
+ 1253 1318
* 347 1424
+ 1427 57
= 1426 1428
+ 1416 57
* 347 1291
+ 1431 1
= 1430 1432
+ 1420 57
* 347 1432
+ 1435 1
= 1434 1436
+ 1424 57
* 347 1436
+ 1439 1
= 1438 1440
+ 1428 57
* 347 1440
+ 1443 1
= 1442 1444
+ 1260 1413
* 347 1444
+ 1447 1
= 1446 1448
* 620 1236
* 347 1236
+ 1451 1
= 1450 1452
* 620 1452
* 347 1452
+ 1455 1
= 1454 1456
* 1268 620
= 1458 1291
* 1268 634
= 1460 1432
* 1268 1230
= 1462 1436
* 1268 1236
= 1464 1440
* 1268 1452
= 1466 1444
* 1268 1456
= 1468 1448
* 65 65
* 0 0
* 740 1471
= 1470 1472
all 1473
all 1474
+ 1291 620
= 1476 1302
+ 1432 1268
* 347 1302
+ 1479 57
= 1478 1480
* 1268 1268
= 1482 1480
+ 1302 637
= 1484 1318
+ 1480 1279
= 1486 1452
s 1326
= 1488 1239
s 1488
= 1490 1416
s 1490
= 1492 1432
+ 1432 57
+ 1431 57
= 1494 1495
s 1492
= 1497 1495
+ 1495 57
* 347 1296
+ 1500 1
= 1499 1501
s 1497
= 1503 1501
+ 1501 57
+ 1500 57
= 1505 1506
s 1503
= 1508 1506
+ 1506 57
+ 1479 1
= 1510 1511
s 1508
= 1513 1511
+ 1511 57
= 1515 1480
s 1513
= 1517 1480
+ 1480 57
* 347 1307
+ 1520 1
= 1519 1521
s 1517
= 1523 1521
+ 1521 57
+ 1520 57
= 1525 1526
s 1523
= 1528 1526
+ 1526 57
= 1530 1405
s 1528
= 1532 1405
+ 1405 57
+ 1404 57
= 1534 1535
s 1532
= 1537 1535
+ 1535 57
= 1539 1408
s 1537
= 1541 1408
s 1541
= 1543 1413
+ 1413 57
= 1545 1452
s 1543
= 1547 1452
* 1274 620
= 1549 1302
+ 57 637
= 1551 634
+ 620 1274
= 1553 1230
+ 1268 1302
= 1555 1265
* 1236 620
= 1557 1452
* 1230 620
= 1559 1236
* 634 620
= 1561 1230
* 1452 620
= 1563 1456
* 1260 1260
+ 1565 0
= 1566 8
imp 1567 95
all 1568
imp 1569 95
= 28 1565
imp 1571 95
all 1572
imp 1573 95
= 119 1565
imp 1575 95
all 1576
imp 1577 95
imp 1570 127
imp 1578 1579
= 134 20
imp 1581 95
all 1582
imp 1583 95
imp 114 940
imp 1584 1585
all 1586
hyp
spec 131 8 1588
spec 1587 1565 1589
spec 1580 0 1590
= 8 1565
= 20 0
imp 1593 127
spec 116 8 1588
spec 1594 1565 1595
= 175 643
imp 1597 95
all 1598
imp 1599 95
* 8 1326
s 1601
+ 1602 0
= 1603 374
imp 1604 95
all 1605
imp 1606 95
+ 379 1601
= 133 1608
imp 1609 95
all 1610
imp 1611 95
imp 1612 95
imp 1607 1613
imp 1614 95
imp 298 1615
imp 1600 1616
all 1617
all 1618
s 1565
+ 1620 0
* 1270 8
s 1622
= 1621 1623
imp 1624 95
all 1625
imp 1626 95
* 0 1623
+ 1628 1565
= 20 1629
imp 1630 95
all 1631
imp 1632 95
imp 1633 95
imp 1627 1634
imp 1635 95
imp 1636 95
imp 1619 1637
imp 1638 95
imp 1639 95
imp 363 1640
imp 1641 95
imp 1642 95
all 1643
imp 1644 95
imp 1645 95
all 1646
imp 1647 95
= 230 1623
imp 1649 95
all 1650
imp 1651 95
+ 1628 133
= 20 1653
imp 1654 95
all 1655
imp 1656 95
imp 1657 95
imp 1652 1658
imp 1659 95
imp 1660 95
imp 1619 1661
imp 1662 95
imp 1663 95
imp 363 1664
imp 1665 95
imp 1666 95
all 1667
imp 1668 95
imp 1669 95
all 1670
imp 1671 95
+ 232 0
= 1673 1623
imp 1674 95
all 1675
imp 1676 95
+ 1628 231
= 20 1678
imp 1679 95
all 1680
imp 1681 95
imp 1682 95
imp 1677 1683
imp 1684 95
imp 1685 95
imp 1619 1686
imp 1687 95
imp 1688 95
imp 363 1689
imp 1690 95
imp 1691 95
all 1692
imp 1693 95
imp 1694 95
all 1695
imp 1696 95
= 392 1623
imp 1698 95
all 1699
imp 1700 95
+ 1628 118
= 20 1702
imp 1703 95
all 1704
imp 1705 95
imp 1706 95
imp 1701 1707
imp 1708 95
imp 1709 95
imp 1619 1710
imp 1711 95
imp 1712 95
imp 363 1713
imp 1714 95
imp 1715 95
all 1716
imp 1717 95
imp 1718 95
all 1719
imp 1720 95
imp 1721 1593
imp 1697 1722
imp 1721 110
imp 1672 1724
all 1725
imp 506 1616
all 1727
all 1728
imp 1729 578
imp 1730 95
imp 1731 95
imp 363 1732
imp 1733 95
imp 1734 95
all 1735
imp 1736 95
imp 1737 95
all 1738
imp 1739 95
imp 1729 542
imp 1741 95
imp 1742 95
imp 363 1743
imp 1744 95
imp 1745 95
all 1746
imp 1747 95
imp 1748 95
all 1749
imp 1750 95
imp 1751 110
imp 1740 1752
all 1753
all 1754
spec 594 1326 1588
spec 1755 643 1756
spec 1726 8 1757
spec 1723 1565 1758
mp 1672 1759 1588
imp 892 1616
all 1761
all 1762
* 252 8
s 1764
= 1621 1765
imp 1766 95
all 1767
imp 1768 95
* 0 1765
+ 1770 1565
= 20 1771
imp 1772 95
all 1773
imp 1774 95
imp 1775 95
imp 1769 1776
imp 1777 95
imp 1778 95
imp 1763 1779
imp 1780 95
imp 1781 95
imp 363 1782
imp 1783 95
imp 1784 95
all 1785
imp 1786 95
imp 1787 95
all 1788
imp 1789 95
* 347 347
= 1791 0
= 0 643
refl 643
law 1794
subst 1793 643 634 1588 1795
* 620 347
* 620 0
= 1797 1798
refl 1797
law 1800
subst 1799 347 620 1588 1801
* 0 347
= 1791 1803
refl 1791
law 1805
subst 1804 347 620 1588 1806
subst 1792 1797 632 1802 1807
subst 1792 632 634 1588 1808
subst 1792 634 643 1796 1809
= 175 347
imp 1811 95
all 1812
imp 1813 95
* 8 1260
s 1815
+ 1816 0
= 1817 374
imp 1818 95
all 1819
imp 1820 95
+ 379 1815
= 133 1822
imp 1823 95
all 1824
imp 1825 95
imp 1826 95
imp 1821 1827
imp 1828 95
imp 298 1829
imp 1814 1830
all 1831
all 1832
* 639 8
s 1834
= 1621 1835
imp 1836 95
all 1837
imp 1838 95
* 0 1835
+ 1840 1565
= 20 1841
imp 1842 95
all 1843
imp 1844 95
imp 1845 95
imp 1839 1846
imp 1847 95
imp 1848 95
imp 1833 1849
imp 1850 95
imp 1851 95
imp 363 1852
imp 1853 95
imp 1854 95
all 1855
imp 1856 95
imp 1857 95
all 1858
imp 1859 95
= 392 1835
imp 1861 95
all 1862
imp 1863 95
+ 1840 118
= 20 1865
imp 1866 95
all 1867
imp 1868 95
imp 1869 95
imp 1864 1870
imp 1871 95
imp 1872 95
imp 1833 1873
imp 1874 95
imp 1875 95
imp 363 1876
imp 1877 95
imp 1878 95
all 1879
imp 1880 95
imp 1881 95
all 1882
imp 1883 95
= 175 1791
imp 1885 95
all 1886
imp 1887 95
imp 1888 1616
all 1889
all 1890
s 1791
* 1892 8
s 1893
= 392 1894
imp 1895 95
all 1896
imp 1897 95
* 0 1894
+ 1899 118
= 20 1900
imp 1901 95
all 1902
imp 1903 95
imp 1904 95
imp 1898 1905
imp 1906 95
imp 1907 95
imp 1891 1908
imp 1909 95
imp 1910 95
imp 363 1911
imp 1912 95
imp 1913 95
all 1914
imp 1915 95
imp 1916 95
all 1917
imp 1918 95
imp 1884 1919
imp 987 1830
all 1921
all 1922
imp 1923 1064
imp 1924 95
imp 1925 95
imp 363 1926
imp 1927 95
imp 1928 95
all 1929
imp 1930 95
imp 1931 95
all 1932
imp 1933 95
* 347 368
= 175 1935
imp 1936 95
all 1937
imp 1938 95
imp 1939 1616
all 1940
all 1941
* 347 133
s 1943
* 1944 8
s 1945
= 392 1946
imp 1947 95
all 1948
imp 1949 95
* 0 1946
+ 1951 118
= 20 1952
imp 1953 95
all 1954
imp 1955 95
imp 1956 95
imp 1950 1957
imp 1958 95
imp 1959 95
imp 1942 1960
imp 1961 95
imp 1962 95
imp 363 1963
imp 1964 95
imp 1965 95
all 1966
imp 1967 95
imp 1968 95
all 1969
imp 1970 95
imp 1934 1971
all 1972
imp 1814 1616
all 1974
all 1975
s 1260
+ 1977 0
= 1978 1835
imp 1979 95
all 1980
imp 1981 95
+ 1840 1260
= 20 1983
imp 1984 95
all 1985
imp 1986 95
imp 1987 95
imp 1982 1988
imp 1989 95
imp 1990 95
imp 1976 1991
imp 1992 95
imp 1993 95
imp 363 1994
imp 1995 95
imp 1996 95
all 1997
imp 1998 95
imp 1999 95
all 2000
imp 2001 95
imp 1976 1873
imp 2003 95
imp 2004 95
imp 363 2005
imp 2006 95
imp 2007 95
all 2008
imp 2009 95
imp 2010 95
all 2011
imp 2012 95
imp 1075 1971
all 2014
all 2015
imp 2013 2016
imp 987 1616
all 2018
all 2019
imp 2020 1064
imp 2021 95
imp 2022 95
imp 363 2023
imp 2024 95
imp 2025 95
all 2026
imp 2027 95
imp 2028 95
all 2029
imp 2030 95
imp 1188 1616
all 2032
all 2033
imp 2034 1209
imp 2035 95
imp 2036 95
imp 363 2037
imp 2038 95
imp 2039 95
all 2040
imp 2041 95
imp 2042 95
all 2043
imp 2044 95
imp 1075 2045
all 2046
all 2047
imp 2031 2048
all 2049
spec 1226 1326 1588
spec 2050 347 2051
spec 2017 1260 2052
= 1260 0
= 0 1260
+ 1257 0
= 1259 2056
refl 57
law 2058
refl 1259
law 2060
subst 2057 57 57 2059 2061
= 1260 596
= 1256 0
= 1255 1798
= 1253 0
+ 1253 1
spec 3 1253 1588
+ 1253 0
= 2067 2069
refl 1
law 2071
refl 2067
law 2073
subst 2070 1 1 2072 2074
= 1253 2
= 1252 0
= 1251 1798
= 1249 0
+ 1249 1
spec 3 1249 1588
+ 1249 0
= 2080 2082
refl 2080
law 2084
subst 2083 1 1 2072 2085
= 1249 2
= 1248 0
= 1247 1798
= 1245 0
+ 1245 1
spec 3 1245 1588
+ 1245 0
= 2091 2093
refl 2091
law 2095
subst 2094 1 1 2072 2096
= 1245 2
= 1244 0
= 1243 1798
= 1239 0
+ 1239 1
spec 3 1239 1588
+ 1239 0
= 2102 2104
refl 2102
law 2106
subst 2105 1 1 2072 2107
= 1239 2
= 1238 0
= 1241 1798
= 1233 0
+ 1230 0
= 1232 2113
refl 1232
law 2115
subst 2114 57 57 2059 2116
= 1233 596
= 1229 0
= 1228 1798
= 634 0
+ 634 1
spec 3 634 1588
+ 634 0
= 2122 2124
refl 2122
law 2126
subst 2125 1 1 2072 2127
= 634 2
= 633 0
= 632 1798
= 620 0
+ 620 1
spec 3 620 1588
+ 620 0
= 2133 2135
refl 2133
law 2137
subst 2136 1 1 2072 2138
= 620 2
= 619 0
* 620 57
spec 59 620 1588
= 2142 1798
refl 2142
law 2145
subst 2144 57 57 2059 2146
= 619 58
refl 619
law 2149
subst 2148 347 620 1588 2150
subst 2141 2142 2142 2147 2151
subst 2141 2142 620 2143 2152
refl 620
law 2154
subst 2140 619 620 2153 2155
subst 2132 2133 2133 2139 2156
subst 2132 2133 620 2134 2157
refl 632
law 2159
subst 2131 620 620 2158 2160
* 0 620
= 633 2162
refl 633
law 2164
subst 2163 347 620 1588 2165
subst 2130 632 632 2161 2166
subst 2130 632 634 1588 2167
refl 634
law 2169
subst 2129 633 634 2168 2170
subst 2121 2122 2122 2128 2171
subst 2121 2122 634 2123 2172
refl 1228
law 2174
subst 2120 634 634 2173 2175
* 0 634
= 1229 2177
refl 1229
law 2179
subst 2178 347 620 1588 2180
subst 2119 1228 1228 2176 2181
subst 2119 1228 1230 1588 2182
refl 1233
law 2184
subst 2118 1229 1230 2183 2185
subst 2112 1232 1232 2117 2186
subst 2112 1232 1233 1588 2187
refl 1241
law 2189
subst 2111 1233 1233 2188 2190
* 0 1233
= 1238 2192
refl 1238
law 2194
subst 2193 347 620 1588 2195
subst 2110 1241 1241 2191 2196
subst 2110 1241 1239 1588 2197
refl 1239
law 2199
subst 2109 1238 1239 2198 2200
subst 2101 2102 2102 2108 2201
subst 2101 2102 1239 2103 2202
refl 1243
law 2204
subst 2100 1239 1239 2203 2205
* 0 1239
= 1244 2207
refl 1244
law 2209
subst 2208 347 620 1588 2210
subst 2099 1243 1243 2206 2211
subst 2099 1243 1245 1588 2212
refl 1245
law 2214
subst 2098 1244 1245 2213 2215
subst 2090 2091 2091 2097 2216
subst 2090 2091 1245 2092 2217
refl 1247
law 2219
subst 2089 1245 1245 2218 2220
* 0 1245
= 1248 2222
refl 1248
law 2224
subst 2223 347 620 1588 2225
subst 2088 1247 1247 2221 2226
subst 2088 1247 1249 1588 2227
refl 1249
law 2229
subst 2087 1248 1249 2228 2230
subst 2079 2080 2080 2086 2231
subst 2079 2080 1249 2081 2232
refl 1251
law 2234
subst 2078 1249 1249 2233 2235
* 0 1249
= 1252 2237
refl 1252
law 2239
subst 2238 347 620 1588 2240
subst 2077 1251 1251 2236 2241
subst 2077 1251 1253 1588 2242
refl 1253
law 2244
subst 2076 1252 1253 2243 2245
subst 2066 2067 2067 2075 2246
subst 2066 2067 1253 2068 2247
refl 1255
law 2249
subst 2065 1253 1253 2248 2250
* 0 1253
= 1256 2252
refl 1256
law 2254
subst 2253 347 620 1588 2255
subst 2064 1255 1255 2251 2256
subst 2064 1255 1257 1588 2257
refl 1260
law 2259
subst 2063 1256 1257 2258 2260
subst 2054 1259 1259 2062 2261
subst 2054 1259 1260 1588 2262
subst 2055 1260 1260 2263 2260
subst 2054 1260 1260 2264 2263
= 1978 1765
imp 2266 95
all 2267
imp 2268 95
+ 1770 1260
= 20 2270
imp 2271 95
all 2272
imp 2273 95
imp 2274 95
imp 2269 2275
imp 2276 95
imp 2277 95
imp 1763 2278
imp 2279 95
imp 2280 95
imp 363 2281
imp 2282 95
imp 2283 95
all 2284
imp 2285 95
imp 2286 95
all 2287
imp 2288 95
= 0 347
refl 347
law 2291
subst 2290 347 620 1588 2292
subst 2132 620 347 2293 2158
= 175 620
imp 2295 95
all 2296
imp 2297 95
imp 2298 660
all 2299
all 2300
s 620
* 2302 8
s 2303
= 1978 2304
imp 2305 95
all 2306
imp 2307 95
* 0 2304
+ 2309 1260
= 20 2310
imp 2311 95
all 2312
imp 2313 95
imp 2314 95
imp 2308 2315
imp 2316 95
imp 2317 95
imp 2301 2318
imp 2319 95
imp 2320 95
imp 363 2321
imp 2322 95
imp 2323 95
all 2324
imp 2325 95
imp 2326 95
all 2327
imp 2328 95
= 1265 0
= 0 1326
refl 1326
law 2332
subst 2331 1326 1265 1588 2333
+ 1236 0
= 1264 2335
refl 1264
law 2337
subst 2336 57 57 2059 2338
= 1265 596
= 1235 0
= 1262 1798
= 1230 0
+ 1230 1
spec 3 1230 1588
= 2344 2113
refl 2344
law 2347
subst 2346 1 1 2072 2348
= 1230 2
refl 1230
law 2351
subst 2350 1229 1230 2183 2352
subst 2343 2344 2344 2349 2353
subst 2343 2344 1230 2345 2354
refl 1262
law 2356
subst 2342 1230 1230 2355 2357
* 0 1230
= 1235 2359
refl 1235
law 2361
subst 2360 347 620 1588 2362
subst 2341 1262 1262 2358 2363
subst 2341 1262 1236 1588 2364
refl 1265
law 2366
subst 2340 1235 1236 2365 2367
subst 2330 1264 1264 2339 2368
subst 2330 1264 1265 1588 2369
subst 2330 1265 1326 2334 2370
* 8 1265
s 2372
+ 2373 0
= 2374 374
imp 2375 95
all 2376
imp 2377 95
+ 379 2372
= 133 2379
imp 2380 95
all 2381
imp 2382 95
imp 2383 95
imp 2378 2384
imp 2385 95
imp 298 2386
imp 892 2387
all 2388
all 2389
imp 2390 2278
imp 2391 95
imp 2392 95
imp 363 2393
imp 2394 95
imp 2395 95
all 2396
imp 2397 95
imp 2398 95
all 2399
imp 2400 95
= 347 0
= 0 620
subst 2403 620 620 2158 2155
spec 597 57 1588
subst 2402 618 620 1588 2405
= 347 199
subst 2407 57 57 2059 2292
subst 2402 347 620 2406 2408
subst 2402 620 620 2404 2409
imp 1814 2387
all 2411
all 2412
imp 2413 1873
imp 2414 95
imp 2415 95
imp 363 2416
imp 2417 95
imp 2418 95
all 2419
imp 2420 95
imp 2421 95
all 2422
imp 2423 95
= 1352 0
* 1265 0
= 1352 2426
refl 1352
law 2428
subst 2427 1265 1265 2370 2429
* 0 1265
= 1352 2431
subst 2432 1265 1265 2370 2429
subst 2425 1352 1352 2430 2433
subst 2425 1352 1260 1588 2434
subst 2425 1260 1260 2264 2435
imp 1365 2387
all 2437
all 2438
s 1265
+ 2440 0
= 2441 1369
imp 2442 95
all 2443
imp 2444 95
+ 1374 1265
= 20 2446
imp 2447 95
all 2448
imp 2449 95
imp 2450 95
imp 2445 2451
imp 2452 95
imp 2453 95
imp 2439 2454
imp 2455 95
imp 2456 95
imp 363 2457
imp 2458 95
imp 2459 95
all 2460
imp 2461 95
imp 2462 95
all 2463
imp 2464 95
imp 2439 1383
imp 2466 95
imp 2467 95
imp 363 2468
imp 2469 95
imp 2470 95
all 2471
imp 2472 95
imp 2473 95
all 2474
imp 2475 95
* 118 1265
s 2477
+ 2478 0
= 2479 1835
imp 2480 95
all 2481
imp 2482 95
+ 1840 2477
= 20 2484
imp 2485 95
all 2486
imp 2487 95
imp 2488 95
imp 2483 2489
imp 2490 95
imp 2491 95
imp 2413 2492
imp 2493 95
imp 2494 95
imp 363 2495
imp 2496 95
imp 2497 95
all 2498
imp 2499 95
imp 2500 95
all 2501
imp 2502 95
imp 2476 2503
imp 987 2387
all 2505
all 2506
imp 2507 1064
imp 2508 95
imp 2509 95
imp 363 2510
imp 2511 95
imp 2512 95
all 2513
imp 2514 95
imp 2515 95
all 2516
imp 2517 95
imp 454 2387
all 2519
all 2520
= 2479 477
imp 2522 95
all 2523
imp 2524 95
+ 482 2477
= 20 2526
imp 2527 95
all 2528
imp 2529 95
imp 2530 95
imp 2525 2531
imp 2532 95
imp 2533 95
imp 2521 2534
imp 2535 95
imp 2536 95
imp 363 2537
imp 2538 95
imp 2539 95
all 2540
imp 2541 95
imp 2542 95
all 2543
imp 2544 95
imp 2518 2545
all 2546
spec 1105 1265 1588
spec 2547 57 2548
spec 2504 1265 2549
= 2441 1765
imp 2551 95
all 2552
imp 2553 95
+ 1770 1265
= 20 2555
imp 2556 95
all 2557
imp 2558 95
imp 2559 95
imp 2554 2560
imp 2561 95
imp 2562 95
imp 2390 2563
imp 2564 95
imp 2565 95
imp 363 2566
imp 2567 95
imp 2568 95
all 2569
imp 2570 95
imp 2571 95
all 2572
imp 2573 95
= 57 0
subst 417 57 57 2059 2059
+ 1 57
spec 6 57 1588
spec 597 1 1588
subst 2575 2577 57 2578 2579
= 57 199
subst 2581 1 1 2072 2059
subst 2575 57 57 2580 2582
subst 2575 57 57 2576 2583
= 1360 0
= 0 1265
subst 2586 1265 1265 2370 2367
= 1360 61
refl 1360
law 2589
subst 2588 1265 1265 2370 2590
= 1360 2431
subst 2592 57 57 2059 2590
subst 2585 1360 1360 2591 2593
subst 2585 1360 1265 1588 2594
subst 2585 1265 1265 2587 2595
imp 367 2387
all 2597
all 2598
imp 2599 664
imp 2600 95
imp 2601 95
imp 363 2602
imp 2603 95
imp 2604 95
all 2605
imp 2606 95
imp 2607 95
all 2608
imp 2609 95
imp 2599 405
imp 2611 95
imp 2612 95
imp 363 2613
imp 2614 95
imp 2615 95
all 2616
imp 2617 95
imp 2618 95
all 2619
imp 2620 95
= 2479 1369
imp 2622 95
all 2623
imp 2624 95
+ 1374 2477
= 20 2626
imp 2627 95
all 2628
imp 2629 95
imp 2630 95
imp 2625 2631
imp 2632 95
imp 2633 95
imp 2439 2634
imp 2635 95
imp 2636 95
imp 363 2637
imp 2638 95
imp 2639 95
all 2640
imp 2641 95
imp 2642 95
all 2643
imp 2644 95
imp 2621 2645
spec 2547 1 2548
spec 2646 57 2647
spec 675 1265 1588
mp 2610 2648 2649
subst 2476 1360 1265 2596 2650
subst 2574 57 57 2584 2651
mp 2465 2550 2652
subst 2424 1352 1260 2436 2653
subst 2401 347 620 2410 2654
subst 2329 1265 1326 2371 2655
subst 2289 620 347 2294 2656
subst 2013 1260 1260 2265 2657
mp 2002 2053 2658
spec 1973 347 2659
spec 1920 1565 2660
imp 1365 1830
all 2662
all 2663
= 1978 1369
imp 2665 95
all 2666
imp 2667 95
+ 1374 1260
= 20 2669
imp 2670 95
all 2671
imp 2672 95
imp 2673 95
imp 2668 2674
imp 2675 95
imp 2676 95
imp 2664 2677
imp 2678 95
imp 2679 95
imp 363 2680
imp 2681 95
imp 2682 95
all 2683
imp 2684 95
imp 2685 95
all 2686
imp 2687 95
imp 2664 1383
imp 2689 95
imp 2690 95
imp 363 2691
imp 2692 95
imp 2693 95
all 2694
imp 2695 95
imp 2696 95
all 2697
imp 2698 95
* 118 1260
s 2700
+ 2701 0
= 2702 1835
imp 2703 95
all 2704
imp 2705 95
+ 1840 2700
= 20 2707
imp 2708 95
all 2709
imp 2710 95
imp 2711 95
imp 2706 2712
imp 2713 95
imp 2714 95
imp 1833 2715
imp 2716 95
imp 2717 95
imp 363 2718
imp 2719 95
imp 2720 95
all 2721
imp 2722 95
imp 2723 95
all 2724
imp 2725 95
imp 2699 2726
imp 454 1830
all 2728
all 2729
= 2702 477
imp 2731 95
all 2732
imp 2733 95
+ 482 2700
= 20 2735
imp 2736 95
all 2737
imp 2738 95
imp 2739 95
imp 2734 2740
imp 2741 95
imp 2742 95
imp 2730 2743
imp 2744 95
imp 2745 95
imp 363 2746
imp 2747 95
imp 2748 95
all 2749
imp 2750 95
imp 2751 95
all 2752
imp 2753 95
imp 1934 2754
all 2755
spec 1105 1260 1588
spec 2756 57 2757
spec 2727 1260 2758
spec 1394 1260 1588
mp 2688 2759 2760
mp 1860 2661 2761
subst 1790 1791 643 1810 2762
mp 1648 1760 2763
mp 1592 1596 2764
mp 1574 1591 2765
* 1456 1456
* 1547 2767
+ 2768 0
= 2769 8
imp 2770 95
all 2771
imp 2772 95
= 1566 2768
imp 2774 95
all 2775
imp 2776 95
imp 2773 1570
imp 2777 2778
= 1566 20
imp 2780 95
all 2781
imp 2782 95
imp 114 1570
imp 2783 2784
all 2785
spec 131 1565 1588
spec 2786 2768 2787
spec 2779 0 2788
* 1270 1456
* 2790 2790
+ 2791 0
= 2792 2768
imp 2793 95
all 2794
imp 2795 95
= 1566 2791
imp 2797 95
all 2798
imp 2799 95
= 2792 8
imp 2801 95
all 2802
imp 2803 95
imp 2804 1570
imp 2800 2805
spec 2786 2791 2787
spec 2806 2768 2807
+ 1260 0
= 2809 2790
imp 2810 95
all 2811
imp 2812 95
= 2809 8
imp 2814 95
all 2815
imp 2816 95
* 2790 8
= 1566 2818
imp 2819 95
all 2820
imp 2821 95
imp 2817 2822
imp 2813 2823
* 1260 20
+ 2825 0
= 2826 2818
imp 2827 95
all 2828
imp 2829 95
imp 114 2830
imp 2813 2831
all 2832
= 2809 118
imp 2834 95
all 2835
imp 2836 95
= 2826 154
imp 2838 95
all 2839
imp 2840 95
imp 114 2841
imp 2837 2842
all 2843
all 2844
spec 163 1260 1588
spec 2845 2790 2846
spec 2833 1260 2847
spec 2824 2790 2848
= 1446 2790
spec 2811 1413 1588
= 1446 0
= 0 2790
= 2790 0
* 1268 0
= 1468 2855
= 1456 0
+ 1456 1
spec 3 1456 1588
+ 1456 0
= 2858 2860
refl 2858
law 2862
subst 2861 1 1 2072 2863
= 1456 2
= 1455 0
= 1454 1798
= 1452 0
+ 1452 1
spec 3 1452 1588
+ 1452 0
= 2869 2871
refl 2869
law 2873
subst 2872 1 1 2072 2874
= 1452 2
= 1451 0
= 1450 1798
= 1236 0
+ 1236 1
spec 3 1236 1588
= 2880 2335
refl 2880
law 2883
subst 2882 1 1 2072 2884
= 1236 2
refl 1236
law 2887
subst 2886 1235 1236 2365 2888
subst 2879 2880 2880 2885 2889
subst 2879 2880 1236 2881 2890
refl 1450
law 2892
subst 2878 1236 1236 2891 2893
* 0 1236
= 1451 2895
refl 1451
law 2897
subst 2896 347 620 1588 2898
subst 2877 1450 1450 2894 2899
subst 2877 1450 1452 1588 2900
refl 1452
law 2902
subst 2876 1451 1452 2901 2903
subst 2868 2869 2869 2875 2904
subst 2868 2869 1452 2870 2905
refl 1454
law 2907
subst 2867 1452 1452 2906 2908
* 0 1452
= 1455 2910
refl 1455
law 2912
subst 2911 347 620 1588 2913
subst 2866 1454 1454 2909 2914
subst 2866 1454 1456 1588 2915
refl 1456
law 2917
subst 2865 1455 1456 2916 2918
subst 2857 2858 2858 2864 2919
subst 2857 2858 1456 2859 2920
refl 1468
law 2922
subst 2856 1456 1456 2921 2923
* 0 1456
= 2790 2925
refl 2790
law 2927
subst 2926 1270 1268 1588 2928
subst 2854 1468 1468 2924 2929
subst 2854 1468 1448 1588 2930
subst 2853 2790 1448 2931 2928
= 1446 2809
= 1413 0
+ 1408 0
= 1412 2935
refl 1412
law 2937
subst 2936 57 57 2059 2938
= 1413 596
= 1407 0
= 1410 1798
= 1318 0
+ 1313 0
= 1317 2944
refl 1317
law 2946
subst 2945 57 57 2059 2947
= 1318 596
= 1312 0
= 1402 1798
= 1279 0
+ 1274 0
= 1278 2953
refl 1278
law 2955
subst 2954 57 57 2059 2956
= 1279 596
= 1273 0
= 1398 1798
= 637 0
= 636 2135
refl 636
law 2963
subst 2962 57 57 2059 2964
= 637 596
refl 637
law 2967
subst 2966 619 620 2153 2968
subst 2961 636 636 2965 2969
subst 2961 636 637 1588 2970
refl 1398
law 2972
subst 2960 637 637 2971 2973
* 0 637
= 1273 2975
refl 1273
law 2977
subst 2976 347 620 1588 2978
subst 2959 1398 1398 2974 2979
subst 2959 1398 1274 1588 2980
refl 1279
law 2982
subst 2958 1273 1274 2981 2983
subst 2952 1278 1278 2957 2984
subst 2952 1278 1279 1588 2985
refl 1402
law 2987
subst 2951 1279 1279 2986 2988
* 0 1279
= 1312 2990
refl 1312
law 2992
subst 2991 347 620 1588 2993
subst 2950 1402 1402 2989 2994
subst 2950 1402 1313 1588 2995
refl 1318
law 2997
subst 2949 1312 1313 2996 2998
subst 2943 1317 1317 2948 2999
subst 2943 1317 1318 1588 3000
refl 1410
law 3002
subst 2942 1318 1318 3001 3003
* 0 1318
= 1407 3005
refl 1407
law 3007
subst 3006 347 620 1588 3008
subst 2941 1410 1410 3004 3009
subst 2941 1410 1408 1588 3010
refl 1413
law 3012
subst 2940 1407 1408 3011 3013
subst 2934 1412 1412 2939 3014
subst 2934 1412 1413 1588 3015
refl 1446
law 3017
subst 2933 1413 1413 3016 3018
+ 0 1413
= 1446 3020
subst 3021 1260 1260 2263 3018
subst 2852 1446 1446 3019 3022
subst 2852 1446 1448 1588 3023
subst 2852 1448 2790 2932 3024
mp 2850 2851 3025
intro 3026
mp 2813 2849 3027
mp 2813 3028 3027
mp 2800 2808 3029
* 1270 1270
* 3031 2767
+ 3032 0
= 3033 2768
imp 3034 95
all 3035
imp 3036 95
= 2792 3032
imp 3038 95
all 3039
imp 3040 95
= 3033 8
imp 3042 95
all 3043
imp 3044 95
imp 3045 2804
imp 3041 3046
= 2792 20
imp 3048 95
all 3049
imp 3050 95
imp 114 2804
imp 3051 3052
all 3053
spec 131 2791 1588
spec 3054 3032 3055
spec 3047 2768 3056
= 2791 3032
= 2791 0
imp 3059 2804
spec 116 2791 1588
spec 3060 3032 3061
* 1270 0
* 3063 3063
* 3031 1471
= 3064 3065
spec 1474 1270 1588
spec 3066 1456 3067
mp 3058 3062 3068
mp 3041 3057 3069
= 2769 2768
imp 3071 95
all 3072
imp 3073 95
imp 2773 3045
imp 3037 3075
= 3033 20
imp 3077 95
all 3078
imp 3079 95
imp 114 3045
imp 3080 3081
all 3082
spec 131 3032 1588
spec 3083 2768 3084
spec 3076 2768 3085
+ 2767 0
= 3087 2767
imp 3088 95
all 3089
imp 3090 95
+ 3031 0
= 3092 1547
imp 3093 95
all 3094
imp 3095 95
= 3087 8
imp 3097 95
all 3098
imp 3099 95
* 1547 8
= 3033 3101
imp 3102 95
all 3103
imp 3104 95
imp 3100 3105
imp 3096 3106
* 3031 20
+ 3108 0
= 3109 3101
imp 3110 95
all 3111
imp 3112 95
imp 114 3113
imp 3096 3114
all 3115
= 3092 118
imp 3117 95
all 3118
imp 3119 95
= 3109 154
imp 3121 95
all 3122
imp 3123 95
imp 114 3124
imp 3120 3125
all 3126
all 3127
spec 163 3031 1588
spec 3128 1547 3129
spec 3116 2767 3130
spec 3107 2767 3131
+ 3031 1279
= 3133 1547
spec 3094 1279 1588
= 3133 0
= 0 1547
refl 1547
law 3138
subst 3137 1547 1452 1588 3139
+ 1480 0
= 1486 3141
refl 1486
law 3143
subst 3142 1279 1279 2986 3144
+ 0 1279
= 3133 3146
= 3031 0
* 1268 1270
= 3149 2855
refl 3149
law 3151
subst 3150 1270 1268 1588 3152
* 0 1270
= 3031 3154
refl 3031
law 3156
subst 3155 1270 1268 1588 3157
subst 3148 3149 1482 3153 3158
subst 3148 1482 1480 1588 3159
refl 3133
law 3161
subst 3147 3031 1480 3160 3162
subst 3136 1486 1486 3145 3163
subst 3136 1486 1452 1588 3164
subst 3136 1452 1547 3140 3165
mp 3134 3135 3166
intro 3167
mp 3096 3132 3168
spec 98 2767 1588
mp 3091 3169 3170
mp 3037 3086 3171
= 2768 2768
= 2768 0
imp 3174 2773
spec 116 2768 1588
spec 3175 2768 3176
refl 2768
law 3178
mp 3173 3177 3179
mp 3074 3172 3180
mp 3037 3070 3181
mp 2796 3030 3182
mp 2777 2789 3183
spec 3175 0 3176
= 175 1326
imp 3186 95
all 3187
imp 3188 95
* 8 347
s 3190
+ 3191 0
= 3192 374
imp 3193 95
all 3194
imp 3195 95
+ 379 3190
= 133 3197
imp 3198 95
all 3199
imp 3200 95
imp 3201 95
imp 3196 3202
imp 3203 95
imp 298 3204
imp 3189 3205
all 3206
all 3207
* 1488 8
s 3209
= 392 3210
imp 3211 95
all 3212
imp 3213 95
* 0 3210
+ 3215 118
= 20 3216
imp 3217 95
all 3218
imp 3219 95
imp 3220 95
imp 3214 3221
imp 3222 95
imp 3223 95
imp 3208 3224
imp 3225 95
imp 3226 95
imp 363 3227
imp 3228 95
imp 3229 95
all 3230
imp 3231 95
imp 3232 95
all 3233
imp 3234 95
s 2768
+ 3236 0
= 3237 3210
imp 3238 95
all 3239
imp 3240 95
+ 3215 2768
= 20 3242
imp 3243 95
all 3244
imp 3245 95
imp 3246 95
imp 3241 3247
imp 3248 95
imp 3249 95
imp 3208 3250
imp 3251 95
imp 3252 95
imp 363 3253
imp 3254 95
imp 3255 95
all 3256
imp 3257 95
imp 3258 95
all 3259
imp 3260 95
imp 3235 3174
imp 3261 3262
= 230 3210
imp 3264 95
all 3265
imp 3266 95
+ 3215 133
= 20 3268
imp 3269 95
all 3270
imp 3271 95
imp 3272 95
imp 3267 3273
imp 3274 95
imp 3275 95
imp 3208 3276
imp 3277 95
imp 3278 95
imp 363 3279
imp 3280 95
imp 3281 95
all 3282
imp 3283 95
imp 3284 95
all 3285
imp 3286 95
imp 3235 110
imp 3287 3288
all 3289
imp 506 3205
all 3291
all 3292
imp 3293 578
imp 3294 95
imp 3295 95
imp 363 3296
imp 3297 95
imp 3298 95
all 3299
imp 3300 95
imp 3301 95
all 3302
imp 3303 95
imp 3293 542
imp 3305 95
imp 3306 95
imp 363 3307
imp 3308 95
imp 3309 95
all 3310
imp 3311 95
imp 3312 95
all 3313
imp 3314 95
imp 3315 110
imp 3304 3316
all 3317
all 3318
spec 594 347 1588
spec 3319 1326 3320
spec 3290 2768 3321
spec 3263 0 3322
imp 892 3205
all 3324
all 3325
= 3237 1765
imp 3327 95
all 3328
imp 3329 95
+ 1770 2768
= 20 3331
imp 3332 95
all 3333
imp 3334 95
imp 3335 95
imp 3330 3336
imp 3337 95
imp 3338 95
imp 3326 3339
imp 3340 95
imp 3341 95
imp 363 3342
imp 3343 95
imp 3344 95
all 3345
imp 3346 95
imp 3347 95
all 3348
imp 3349 95
* 1276 347
+ 1270 3351
= 3352 0
+ 1268 3351
+ 1268 0
= 3354 3355
= 3351 0
* 1274 347
* 1274 0
= 3358 3359
refl 3358
law 3361
subst 3360 347 620 1588 3362
= 3351 1803
refl 3351
law 3365
subst 3364 1276 1274 1588 3366
subst 3357 3358 1549 3363 3367
subst 3357 1549 1302 1588 3368
refl 3354
law 3370
subst 3356 3351 1302 3369 3371
+ 0 3351
= 3352 3373
refl 3352
law 3375
subst 3374 1270 1268 1588 3376
subst 3353 3354 1555 3372 3377
subst 3353 1555 1265 1588 3378
subst 3353 1265 1326 2334 3379
= 175 3351
imp 3381 95
all 3382
imp 3383 95
imp 3384 3205
all 3385
all 3386
s 2767
+ 3388 0
s 3351
* 3390 8
s 3391
= 3389 3392
imp 3393 95
all 3394
imp 3395 95
* 0 3392
+ 3397 2767
= 20 3398
imp 3399 95
all 3400
imp 3401 95
imp 3402 95
imp 3396 3403
imp 3404 95
imp 3405 95
imp 3387 3406
imp 3407 95
imp 3408 95
imp 363 3409
imp 3410 95
imp 3411 95
all 3412
imp 3413 95
imp 3414 95
all 3415
imp 3416 95
= 392 3392
imp 3418 95
all 3419
imp 3420 95
+ 3397 118
= 20 3422
imp 3423 95
all 3424
imp 3425 95
imp 3426 95
imp 3421 3427
imp 3428 95
imp 3429 95
imp 3387 3430
imp 3431 95
imp 3432 95
imp 363 3433
imp 3434 95
imp 3435 95
all 3436
imp 3437 95
imp 3438 95
all 3439
imp 3440 95
= 175 3352
imp 3442 95
all 3443
imp 3444 95
imp 3445 3205
all 3446
all 3447
* 1547 118
s 3449
+ 3450 0
s 3352
* 3452 8
s 3453
= 3451 3454
imp 3455 95
all 3456
imp 3457 95
* 0 3454
+ 3459 3449
= 20 3460
imp 3461 95
all 3462
imp 3463 95
imp 3464 95
imp 3458 3465
imp 3466 95
imp 3467 95
imp 3448 3468
imp 3469 95
imp 3470 95
imp 363 3471
imp 3472 95
imp 3473 95
all 3474
imp 3475 95
imp 3476 95
all 3477
imp 3478 95
imp 3441 3479
imp 987 3205
all 3481
all 3482
imp 3483 1064
imp 3484 95
imp 3485 95
imp 363 3486
imp 3487 95
imp 3488 95
all 3489
imp 3490 95
imp 3491 95
all 3492
imp 3493 95
+ 1270 368
= 175 3495
imp 3496 95
all 3497
imp 3498 95
imp 3499 3205
all 3500
all 3501
+ 1270 133
s 3503
* 3504 8
s 3505
= 3451 3506
imp 3507 95
all 3508
imp 3509 95
* 0 3506
+ 3511 3449
= 20 3512
imp 3513 95
all 3514
imp 3515 95
imp 3516 95
imp 3510 3517
imp 3518 95
imp 3519 95
imp 3502 3520
imp 3521 95
imp 3522 95
imp 363 3523
imp 3524 95
imp 3525 95
all 3526
imp 3527 95
imp 3528 95
all 3529
imp 3530 95
imp 3494 3531
all 3532
= 175 1270
imp 3534 95
all 3535
imp 3536 95
imp 3537 3205
all 3538
all 3539
s 1547
+ 3541 0
* 1276 8
s 3543
= 3542 3544
imp 3545 95
all 3546
imp 3547 95
* 0 3544
+ 3549 1547
= 20 3550
imp 3551 95
all 3552
imp 3553 95
imp 3554 95
imp 3548 3555
imp 3556 95
imp 3557 95
imp 3540 3558
imp 3559 95
imp 3560 95
imp 363 3561
imp 3562 95
imp 3563 95
all 3564
imp 3565 95
imp 3566 95
all 3567
imp 3568 95
= 392 3544
imp 3570 95
all 3571
imp 3572 95
+ 3549 118
= 20 3574
imp 3575 95
all 3576
imp 3577 95
imp 3578 95
imp 3573 3579
imp 3580 95
imp 3581 95
imp 3540 3582
imp 3583 95
imp 3584 95
imp 363 3585
imp 3586 95
imp 3587 95
all 3588
imp 3589 95
imp 3590 95
all 3591
imp 3592 95
= 1147 3506
imp 3594 95
all 3595
imp 3596 95
+ 3511 1145
= 20 3598
imp 3599 95
all 3600
imp 3601 95
imp 3602 95
imp 3597 3603
imp 3604 95
imp 3605 95
imp 3502 3606
imp 3607 95
imp 3608 95
imp 363 3609
imp 3610 95
imp 3611 95
all 3612
imp 3613 95
imp 3614 95
all 3615
imp 3616 95
imp 3494 3617
all 3618
all 3619
imp 3593 3620
imp 1141 3205
all 3622
all 3623
imp 3624 1165
imp 3625 95
imp 3626 95
imp 363 3627
imp 3628 95
imp 3629 95
all 3630
imp 3631 95
imp 3632 95
all 3633
imp 3634 95
imp 3494 3635
all 3636
all 3637
imp 3494 3638
all 3639
spec 1182 347 1588
spec 3640 1270 3641
spec 3621 1547 3642
subst 2868 1452 1547 3140 2906
s 1452
+ 3645 0
= 3646 1765
imp 3647 95
all 3648
imp 3649 95
+ 1770 1452
= 20 3651
imp 3652 95
all 3653
imp 3654 95
imp 3655 95
imp 3650 3656
imp 3657 95
imp 3658 95
imp 3326 3659
imp 3660 95
imp 3661 95
imp 363 3662
imp 3663 95
imp 3664 95
all 3665
imp 3666 95
imp 3667 95
all 3668
imp 3669 95
= 1268 0
= 0 1270
refl 1270
law 3673
subst 3672 1270 1268 1588 3674
= 1267 2124
refl 1267
law 3677
subst 3676 57 57 2059 3678
= 1268 596
refl 1268
law 3681
subst 3680 633 634 2168 3682
subst 3671 1267 1267 3679 3683
subst 3671 1267 1268 1588 3684
subst 3671 1268 1270 3675 3685
= 175 1268
imp 3687 95
all 3688
imp 3689 95
imp 3690 660
all 3691
all 3692
s 1268
* 3694 8
s 3695
= 3646 3696
imp 3697 95
all 3698
imp 3699 95
* 0 3696
+ 3701 1452
= 20 3702
imp 3703 95
all 3704
imp 3705 95
imp 3706 95
imp 3700 3707
imp 3708 95
imp 3709 95
imp 3693 3710
imp 3711 95
imp 3712 95
imp 363 3713
imp 3714 95
imp 3715 95
all 3716
imp 3717 95
imp 3718 95
all 3719
imp 3720 95
* 8 620
s 3722
+ 3723 0
= 3724 374
imp 3725 95
all 3726
imp 3727 95
+ 379 3722
= 133 3729
imp 3730 95
all 3731
imp 3732 95
imp 3733 95
imp 3728 3734
imp 3735 95
imp 298 3736
imp 892 3737
all 3738
all 3739
imp 3740 3659
imp 3741 95
imp 3742 95
imp 363 3743
imp 3744 95
imp 3745 95
all 3746
imp 3747 95
imp 3748 95
all 3749
imp 3750 95
s 634
= 3752 0
= 0 1268
subst 3754 1268 1268 3685 3682
spec 597 634 1588
subst 3753 1267 1268 1588 3756
= 3752 199
refl 3752
law 3759
subst 3758 634 634 2173 3760
subst 3753 3752 1268 3757 3761
subst 3753 1268 1268 3755 3762
= 175 3752
imp 3764 95
all 3765
imp 3766 95
imp 3767 3737
all 3768
all 3769
s 3752
* 3771 8
s 3772
= 392 3773
imp 3774 95
all 3775
imp 3776 95
* 0 3773
+ 3778 118
= 20 3779
imp 3780 95
all 3781
imp 3782 95
imp 3783 95
imp 3777 3784
imp 3785 95
imp 3786 95
imp 3770 3787
imp 3788 95
imp 3789 95
imp 363 3790
imp 3791 95
imp 3792 95
all 3793
imp 3794 95
imp 3795 95
all 3796
imp 3797 95
= 1557 0
= 0 1452
subst 3800 1452 1452 2906 2903
* 1236 0
= 1557 3802
refl 1557
law 3804
subst 3803 620 620 2158 3805
= 1557 2162
subst 3807 1236 1236 2891 3805
subst 3799 1557 1557 3806 3808
subst 3799 1557 1452 1588 3809
subst 3799 1452 1452 3801 3810
= 175 634
imp 3812 95
all 3813
imp 3814 95
imp 3815 3737
all 3816
all 3817
s 1236
+ 3819 0
* 3752 8
s 3821
= 3820 3822
imp 3823 95
all 3824
imp 3825 95
* 0 3822
+ 3827 1236
= 20 3828
imp 3829 95
all 3830
imp 3831 95
imp 3832 95
imp 3826 3833
imp 3834 95
imp 3835 95
imp 3818 3836
imp 3837 95
imp 3838 95
imp 363 3839
imp 3840 95
imp 3841 95
all 3842
imp 3843 95
imp 3844 95
all 3845
imp 3846 95
= 392 3822
imp 3848 95
all 3849
imp 3850 95
+ 3827 118
= 20 3852
imp 3853 95
all 3854
imp 3855 95
imp 3856 95
imp 3851 3857
imp 3858 95
imp 3859 95
imp 3818 3860
imp 3861 95
imp 3862 95
imp 363 3863
imp 3864 95
imp 3865 95
all 3866
imp 3867 95
imp 3868 95
all 3869
imp 3870 95
* 118 620
s 3872
+ 3873 0
= 3874 3773
imp 3875 95
all 3876
imp 3877 95
+ 3778 3872
= 20 3879
imp 3880 95
all 3881
imp 3882 95
imp 3883 95
imp 3878 3884
imp 3885 95
imp 3886 95
imp 3770 3887
imp 3888 95
imp 3889 95
imp 363 3890
imp 3891 95
imp 3892 95
all 3893
imp 3894 95
imp 3895 95
all 3896
imp 3897 95
imp 3871 3898
imp 987 3737
all 3900
all 3901
imp 3902 1064
imp 3903 95
imp 3904 95
imp 363 3905
imp 3906 95
imp 3907 95
all 3908
imp 3909 95
imp 3910 95
all 3911
imp 3912 95
imp 454 3737
all 3914
all 3915
= 3874 477
imp 3917 95
all 3918
imp 3919 95
+ 482 3872
= 20 3921
imp 3922 95
all 3923
imp 3924 95
imp 3925 95
imp 3920 3926
imp 3927 95
imp 3928 95
imp 3916 3929
imp 3930 95
imp 3931 95
imp 363 3932
imp 3933 95
imp 3934 95
all 3935
imp 3936 95
imp 3937 95
all 3938
imp 3939 95
imp 3913 3940
all 3941
spec 1105 620 1588
spec 3942 634 3943
spec 3899 1236 3944
= 3820 1765
imp 3946 95
all 3947
imp 3948 95
+ 1770 1236
= 20 3950
imp 3951 95
all 3952
imp 3953 95
imp 3954 95
imp 3949 3955
imp 3956 95
imp 3957 95
imp 3740 3958
imp 3959 95
imp 3960 95
imp 363 3961
imp 3962 95
imp 3963 95
all 3964
imp 3965 95
imp 3966 95
all 3967
imp 3968 95
s 637
= 3970 0
= 0 634
subst 3972 634 634 2173 2170
spec 597 637 1588
subst 3971 641 634 1588 3974
= 3970 199
refl 3970
law 3977
subst 3976 637 637 2971 3978
subst 3971 3970 634 3975 3979
subst 3971 634 634 3973 3980
= 175 3970
imp 3982 95
all 3983
imp 3984 95
imp 3985 3737
all 3986
all 3987
s 3970
* 3989 8
s 3990
= 392 3991
imp 3992 95
all 3993
imp 3994 95
* 0 3991
+ 3996 118
= 20 3997
imp 3998 95
all 3999
imp 4000 95
imp 4001 95
imp 3995 4002
imp 4003 95
imp 4004 95
imp 3988 4005
imp 4006 95
imp 4007 95
imp 363 4008
imp 4009 95
imp 4010 95
all 4011
imp 4012 95
imp 4013 95
all 4014
imp 4015 95
= 1559 0
= 0 1236
subst 4018 1236 1236 2891 2888
* 1230 0
= 1559 4020
refl 1559
law 4022
subst 4021 620 620 2158 4023
= 1559 2162
subst 4025 1230 1230 2355 4023
subst 4017 1559 1559 4024 4026
subst 4017 1559 1236 1588 4027
subst 4017 1236 1236 4019 4028
= 175 637
imp 4030 95
all 4031
imp 4032 95
imp 4033 3737
all 4034
all 4035
s 1230
+ 4037 0
* 3970 8
s 4039
= 4038 4040
imp 4041 95
all 4042
imp 4043 95
* 0 4040
+ 4045 1230
= 20 4046
imp 4047 95
all 4048
imp 4049 95
imp 4050 95
imp 4044 4051
imp 4052 95
imp 4053 95
imp 4036 4054
imp 4055 95
imp 4056 95
imp 363 4057
imp 4058 95
imp 4059 95
all 4060
imp 4061 95
imp 4062 95
all 4063
imp 4064 95
= 392 4040
imp 4066 95
all 4067
imp 4068 95
+ 4045 118
= 20 4070
imp 4071 95
all 4072
imp 4073 95
imp 4074 95
imp 4069 4075
imp 4076 95
imp 4077 95
imp 4036 4078
imp 4079 95
imp 4080 95
imp 363 4081
imp 4082 95
imp 4083 95
all 4084
imp 4085 95
imp 4086 95
all 4087
imp 4088 95
= 3874 3991
imp 4090 95
all 4091
imp 4092 95
+ 3996 3872
= 20 4094
imp 4095 95
all 4096
imp 4097 95
imp 4098 95
imp 4093 4099
imp 4100 95
imp 4101 95
imp 3988 4102
imp 4103 95
imp 4104 95
imp 363 4105
imp 4106 95
imp 4107 95
all 4108
imp 4109 95
imp 4110 95
all 4111
imp 4112 95
imp 4089 4113
spec 3942 637 3943
spec 4114 1230 4115
= 4038 1765
imp 4117 95
all 4118
imp 4119 95
+ 1770 1230
= 20 4121
imp 4122 95
all 4123
imp 4124 95
imp 4125 95
imp 4120 4126
imp 4127 95
imp 4128 95
imp 3740 4129
imp 4130 95
imp 4131 95
imp 363 4132
imp 4133 95
imp 4134 95
all 4135
imp 4136 95
imp 4137 95
all 4138
imp 4139 95
= 2302 0
= 0 637
subst 4142 637 637 2971 2968
spec 597 620 1588
subst 4141 636 637 1588 4144
= 2302 199
refl 2302
law 4147
subst 4146 620 620 2158 4148
subst 4141 2302 637 4145 4149
subst 4141 637 637 4143 4150
= 175 2302
imp 4152 95
all 4153
imp 4154 95
imp 4155 3737
all 4156
all 4157
s 2302
* 4159 8
s 4160
= 392 4161
imp 4162 95
all 4163
imp 4164 95
* 0 4161
+ 4166 118
= 20 4167
imp 4168 95
all 4169
imp 4170 95
imp 4171 95
imp 4165 4172
imp 4173 95
imp 4174 95
imp 4158 4175
imp 4176 95
imp 4177 95
imp 363 4178
imp 4179 95
imp 4180 95
all 4181
imp 4182 95
imp 4183 95
all 4184
imp 4185 95
= 1561 0
= 0 1230
subst 4188 1230 1230 2355 2352
* 634 0
= 1561 4190
refl 1561
law 4192
subst 4191 620 620 2158 4193
= 1561 2162
subst 4195 634 634 2173 4193
subst 4187 1561 1561 4194 4196
subst 4187 1561 1230 1588 4197
subst 4187 1230 1230 4189 4198
imp 2298 3737
all 4200
all 4201
+ 3752 0
= 4203 2304
imp 4204 95
all 4205
imp 4206 95
+ 2309 634
= 20 4208
imp 4209 95
all 4210
imp 4211 95
imp 4212 95
imp 4207 4213
imp 4214 95
imp 4215 95
imp 4202 4216
imp 4217 95
imp 4218 95
imp 363 4219
imp 4220 95
imp 4221 95
all 4222
imp 4223 95
imp 4224 95
all 4225
imp 4226 95
= 392 2304
imp 4228 95
all 4229
imp 4230 95
+ 2309 118
= 20 4232
imp 4233 95
all 4234
imp 4235 95
imp 4236 95
imp 4231 4237
imp 4238 95
imp 4239 95
imp 4202 4240
imp 4241 95
imp 4242 95
imp 363 4243
imp 4244 95
imp 4245 95
all 4246
imp 4247 95
imp 4248 95
all 4249
imp 4250 95
= 3874 4161
imp 4252 95
all 4253
imp 4254 95
+ 4166 3872
= 20 4256
imp 4257 95
all 4258
imp 4259 95
imp 4260 95
imp 4255 4261
imp 4262 95
imp 4263 95
imp 4158 4264
imp 4265 95
imp 4266 95
imp 363 4267
imp 4268 95
imp 4269 95
all 4270
imp 4271 95
imp 4272 95
all 4273
imp 4274 95
imp 4251 4275
spec 3942 620 3943
spec 4276 634 4277
= 4203 1765
imp 4279 95
all 4280
imp 4281 95
+ 1770 634
= 20 4283
imp 4284 95
all 4285
imp 4286 95
imp 4287 95
imp 4282 4288
imp 4289 95
imp 4290 95
imp 3740 4291
imp 4292 95
imp 4293 95
imp 363 4294
imp 4295 95
imp 4296 95
all 4297
imp 4298 95
imp 4299 95
all 4300
imp 4301 95
imp 1814 3737
all 4303
all 4304
imp 4305 1873
imp 4306 95
imp 4307 95
imp 363 4308
imp 4309 95
imp 4310 95
all 4311
imp 4312 95
imp 4313 95
all 4314
imp 4315 95
= 632 0
= 632 2162
subst 4318 620 620 2158 2160
subst 4317 632 632 2161 4319
subst 4317 632 634 1588 4320
subst 4317 634 634 3973 4321
imp 1365 3737
all 4323
all 4324
+ 2302 0
= 4326 1369
imp 4327 95
all 4328
imp 4329 95
+ 1374 620
= 20 4331
imp 4332 95
all 4333
imp 4334 95
imp 4335 95
imp 4330 4336
imp 4337 95
imp 4338 95
imp 4325 4339
imp 4340 95
imp 4341 95
imp 363 4342
imp 4343 95
imp 4344 95
all 4345
imp 4346 95
imp 4347 95
all 4348
imp 4349 95
imp 4325 1383
imp 4351 95
imp 4352 95
imp 363 4353
imp 4354 95
imp 4355 95
all 4356
imp 4357 95
imp 4358 95
all 4359
imp 4360 95
= 3874 1835
imp 4362 95
all 4363
imp 4364 95
+ 1840 3872
= 20 4366
imp 4367 95
all 4368
imp 4369 95
imp 4370 95
imp 4365 4371
imp 4372 95
imp 4373 95
imp 4305 4374
imp 4375 95
imp 4376 95
imp 363 4377
imp 4378 95
imp 4379 95
all 4380
imp 4381 95
imp 4382 95
all 4383
imp 4384 95
imp 4361 4385
spec 3942 57 3943
spec 4386 620 4387
= 4326 1765
imp 4389 95
all 4390
imp 4391 95
+ 1770 620
= 20 4393
imp 4394 95
all 4395
imp 4396 95
imp 4397 95
imp 4392 4398
imp 4399 95
imp 4400 95
imp 3740 4401
imp 4402 95
imp 4403 95
imp 363 4404
imp 4405 95
imp 4406 95
all 4407
imp 4408 95
imp 4409 95
all 4410
imp 4411 95
= 1354 0
= 1354 61
refl 1354
law 4415
subst 4414 620 620 2158 4416
= 1354 2162
subst 4418 57 57 2059 4416
subst 4413 1354 1354 4417 4419
subst 4413 1354 620 1588 4420
subst 4413 620 620 2404 4421
imp 367 3737
all 4423
all 4424
imp 4425 664
imp 4426 95
imp 4427 95
imp 363 4428
imp 4429 95
imp 4430 95
all 4431
imp 4432 95
imp 4433 95
all 4434
imp 4435 95
imp 4425 405
imp 4437 95
imp 4438 95
imp 363 4439
imp 4440 95
imp 4441 95
all 4442
imp 4443 95
imp 4444 95
all 4445
imp 4446 95
= 3874 1369
imp 4448 95
all 4449
imp 4450 95
+ 1374 3872
= 20 4452
imp 4453 95
all 4454
imp 4455 95
imp 4456 95
imp 4451 4457
imp 4458 95
imp 4459 95
imp 4325 4460
imp 4461 95
imp 4462 95
imp 363 4463
imp 4464 95
imp 4465 95
all 4466
imp 4467 95
imp 4468 95
all 4469
imp 4470 95
imp 4447 4471
spec 3942 1 3943
spec 4472 57 4473
spec 675 620 1588
mp 4436 4474 4475
subst 4361 1354 620 4422 4476
subst 4412 57 57 2584 4477
mp 4350 4388 4478
subst 4316 632 634 4322 4479
subst 4302 347 620 2410 4480
mp 4227 4278 4481
subst 4186 1561 1230 4199 4482
subst 4140 2302 637 4151 4483
mp 4065 4116 4484
subst 4016 1559 1236 4029 4485
subst 3969 3970 634 3981 4486
mp 3847 3945 4487
subst 3798 1557 1452 3811 4488
subst 3751 3752 1268 3763 4489
subst 3721 620 347 2294 4490
subst 3670 1268 1270 3686 4491
subst 3593 1452 1547 3644 4492
mp 3569 3643 4493
spec 3533 3351 4494
spec 3480 2767 4495
* 8 1456
s 4497
+ 4498 0
= 4499 374
imp 4500 95
all 4501
imp 4502 95
+ 379 4497
= 133 4504
imp 4505 95
all 4506
imp 4507 95
imp 4508 95
imp 4503 4509
imp 4510 95
imp 298 4511
imp 1814 4512
all 4513
all 4514
= 3389 1835
imp 4516 95
all 4517
imp 4518 95
+ 1840 2767
= 20 4520
imp 4521 95
all 4522
imp 4523 95
imp 4524 95
imp 4519 4525
imp 4526 95
imp 4527 95
imp 4515 4528
imp 4529 95
imp 4530 95
imp 363 4531
imp 4532 95
imp 4533 95
all 4534
imp 4535 95
imp 4536 95
all 4537
imp 4538 95
imp 4515 1873
imp 4540 95
imp 4541 95
imp 363 4542
imp 4543 95
imp 4544 95
all 4545
imp 4546 95
imp 4547 95
all 4548
imp 4549 95
imp 4550 3441
imp 987 4512
all 4552
all 4553
imp 4554 1064
imp 4555 95
imp 4556 95
imp 363 4557
imp 4558 95
imp 4559 95
all 4560
imp 4561 95
imp 4562 95
all 4563
imp 4564 95
* 1276 368
= 175 4566
imp 4567 95
all 4568
imp 4569 95
imp 4570 3205
all 4571
all 4572
* 1276 133
s 4574
* 4575 8
s 4576
= 392 4577
imp 4578 95
all 4579
imp 4580 95
* 0 4577
+ 4582 118
= 20 4583
imp 4584 95
all 4585
imp 4586 95
imp 4587 95
imp 4581 4588
imp 4589 95
imp 4590 95
imp 4573 4591
imp 4592 95
imp 4593 95
imp 363 4594
imp 4595 95
imp 4596 95
all 4597
imp 4598 95
imp 4599 95
all 4600
imp 4601 95
imp 4565 4602
all 4603
= 175 1276
imp 4605 95
all 4606
imp 4607 95
imp 4608 3205
all 4609
all 4610
s 1456
+ 4612 0
* 1281 8
s 4614
= 4613 4615
imp 4616 95
all 4617
imp 4618 95
* 0 4615
+ 4620 1456
= 20 4621
imp 4622 95
all 4623
imp 4624 95
imp 4625 95
imp 4619 4626
imp 4627 95
imp 4628 95
imp 4611 4629
imp 4630 95
imp 4631 95
imp 363 4632
imp 4633 95
imp 4634 95
all 4635
imp 4636 95
imp 4637 95
all 4638
imp 4639 95
= 392 4615
imp 4641 95
all 4642
imp 4643 95
+ 4620 118
= 20 4645
imp 4646 95
all 4647
imp 4648 95
imp 4649 95
imp 4644 4650
imp 4651 95
imp 4652 95
imp 4611 4653
imp 4654 95
imp 4655 95
imp 363 4656
imp 4657 95
imp 4658 95
all 4659
imp 4660 95
imp 4661 95
all 4662
imp 4663 95
imp 1075 4602
all 4665
all 4666
imp 4664 4667
imp 1188 3205
all 4669
all 4670
imp 4671 1209
imp 4672 95
imp 4673 95
imp 363 4674
imp 4675 95
imp 4676 95
all 4677
imp 4678 95
imp 4679 95
all 4680
imp 4681 95
imp 1075 4682
all 4683
all 4684
imp 3494 4685
all 4686
spec 1226 347 1588
spec 4687 1276 4688
spec 4668 1456 4689
= 0 1456
subst 4691 1456 1456 2921 2918
subst 2857 1456 1456 4692 2921
= 4613 1765
imp 4694 95
all 4695
imp 4696 95
+ 1770 1456
= 20 4698
imp 4699 95
all 4700
imp 4701 95
imp 4702 95
imp 4697 4703
imp 4704 95
imp 4705 95
imp 3326 4706
imp 4707 95
imp 4708 95
imp 363 4709
imp 4710 95
imp 4711 95
all 4712
imp 4713 95
imp 4714 95
all 4715
imp 4716 95
= 1274 0
= 0 1276
refl 1276
law 4720
subst 4719 1276 1274 1588 4721
+ 1274 1
spec 3 1274 1588
= 4723 2953
refl 4723
law 4726
subst 4725 1 1 2072 4727
= 1274 2
refl 1274
law 4730
subst 4729 1273 1274 2981 4731
subst 4718 4723 4723 4728 4732
subst 4718 4723 1274 4724 4733
subst 4718 1274 1276 4722 4734
= 175 1274
imp 4736 95
all 4737
imp 4738 95
imp 4739 660
all 4740
all 4741
s 1274
* 4743 8
s 4744
= 4613 4745
imp 4746 95
all 4747
imp 4748 95
* 0 4745
+ 4750 1456
= 20 4751
imp 4752 95
all 4753
imp 4754 95
imp 4755 95
imp 4749 4756
imp 4757 95
imp 4758 95
imp 4742 4759
imp 4760 95
imp 4761 95
imp 363 4762
imp 4763 95
imp 4764 95
all 4765
imp 4766 95
imp 4767 95
all 4768
imp 4769 95
imp 3740 4706
imp 4771 95
imp 4772 95
imp 363 4773
imp 4774 95
imp 4775 95
all 4776
imp 4777 95
imp 4778 95
all 4779
imp 4780 95
= 3694 0
= 0 1274
subst 4783 1274 1274 4734 4731
spec 597 1268 1588
subst 4782 1272 1274 1588 4785
= 3694 199
refl 3694
law 4788
subst 4787 1268 1268 3685 4789
subst 4782 3694 1274 4786 4790
subst 4782 1274 1274 4784 4791
= 175 3694
imp 4793 95
all 4794
imp 4795 95
imp 4796 3737
all 4797
all 4798
s 3694
* 4800 8
s 4801
= 392 4802
imp 4803 95
all 4804
imp 4805 95
* 0 4802
+ 4807 118
= 20 4808
imp 4809 95
all 4810
imp 4811 95
imp 4812 95
imp 4806 4813
imp 4814 95
imp 4815 95
imp 4799 4816
imp 4817 95
imp 4818 95
imp 363 4819
imp 4820 95
imp 4821 95
all 4822
imp 4823 95
imp 4824 95
all 4825
imp 4826 95
= 1563 0
* 1452 0
= 1563 4829
refl 1563
law 4831
subst 4830 620 620 2158 4832
= 1563 2162
subst 4834 1452 1452 2906 4832
subst 4828 1563 1563 4833 4835
subst 4828 1563 1456 1588 4836
subst 4828 1456 1456 4692 4837
imp 3690 3737
all 4839
all 4840
imp 4841 3710
imp 4842 95
imp 4843 95
imp 363 4844
imp 4845 95
imp 4846 95
all 4847
imp 4848 95
imp 4849 95
all 4850
imp 4851 95
= 392 3696
imp 4853 95
all 4854
imp 4855 95
+ 3701 118
= 20 4857
imp 4858 95
all 4859
imp 4860 95
imp 4861 95
imp 4856 4862
imp 4863 95
imp 4864 95
imp 4841 4865
imp 4866 95
imp 4867 95
imp 363 4868
imp 4869 95
imp 4870 95
all 4871
imp 4872 95
imp 4873 95
all 4874
imp 4875 95
= 3874 4802
imp 4877 95
all 4878
imp 4879 95
+ 4807 3872
= 20 4881
imp 4882 95
all 4883
imp 4884 95
imp 4885 95
imp 4880 4886
imp 4887 95
imp 4888 95
imp 4799 4889
imp 4890 95
imp 4891 95
imp 363 4892
imp 4893 95
imp 4894 95
all 4895
imp 4896 95
imp 4897 95
all 4898
imp 4899 95
imp 4876 4900
spec 3942 1268 3943
spec 4901 1452 4902
mp 4852 4903 4490
subst 4827 1563 1456 4838 4904
subst 4781 3694 1274 4792 4905
subst 4770 620 347 2294 4906
subst 4717 1274 1276 4735 4907
subst 4664 1456 1456 4693 4908
mp 4640 4690 4909
spec 4604 347 4910
spec 4551 2767 4911
imp 1365 4512
all 4913
all 4914
= 4613 1369
imp 4916 95
all 4917
imp 4918 95
+ 1374 1456
= 20 4920
imp 4921 95
all 4922
imp 4923 95
imp 4924 95
imp 4919 4925
imp 4926 95
imp 4927 95
imp 4915 4928
imp 4929 95
imp 4930 95
imp 363 4931
imp 4932 95
imp 4933 95
all 4934
imp 4935 95
imp 4936 95
all 4937
imp 4938 95
imp 4915 1383
imp 4940 95
imp 4941 95
imp 363 4942
imp 4943 95
imp 4944 95
all 4945
imp 4946 95
imp 4947 95
all 4948
imp 4949 95
* 118 1456
s 4951
+ 4952 0
= 4953 1835
imp 4954 95
all 4955
imp 4956 95
+ 1840 4951
= 20 4958
imp 4959 95
all 4960
imp 4961 95
imp 4962 95
imp 4957 4963
imp 4964 95
imp 4965 95
imp 4515 4966
imp 4967 95
imp 4968 95
imp 363 4969
imp 4970 95
imp 4971 95
all 4972
imp 4973 95
imp 4974 95
all 4975
imp 4976 95
imp 4950 4977
imp 454 4512
all 4979
all 4980
= 4953 477
imp 4982 95
all 4983
imp 4984 95
+ 482 4951
= 20 4986
imp 4987 95
all 4988
imp 4989 95
imp 4990 95
imp 4985 4991
imp 4992 95
imp 4993 95
imp 4981 4994
imp 4995 95
imp 4996 95
imp 363 4997
imp 4998 95
imp 4999 95
all 5000
imp 5001 95
imp 5002 95
all 5003
imp 5004 95
imp 4565 5005
all 5006
spec 1105 1456 1588
spec 5007 57 5008
spec 4978 1456 5009
spec 1394 1456 1588
mp 4939 5010 5011
mp 4539 4912 5012
mp 3417 4496 5013
subst 3350 3352 1326 3380 5014
mp 3261 3323 5015
mp 3235 5016 1588
mp 3174 3185 5017
mp 2773 3184 5018
mp 1570 2766 5019
intro 5020
intro 5021
gen 5022
gen 5023
intro 5024
* 1452 57
* 347 5026
* 1452 1
+ 5027 5028
= 5029 0
spec 3 1455 1588
subst 4691 1456 1455 5031 2918
subst 2865 1455 1456 5032 2918
subst 2857 2858 2858 2864 5033
subst 2857 2858 1456 2859 5034
+ 1455 5028
+ 1455 0
= 5036 5037
spec 52 1452 1588
refl 5036
law 5040
subst 5038 5028 1 5039 5041
+ 0 5028
= 5029 5043
= 5027 612
spec 59 1452 1588
refl 5027
law 5047
subst 5045 5026 1452 5046 5048
refl 5029
law 5050
subst 5044 5027 1455 5049 5051
subst 5030 5036 1456 5042 5052
subst 5030 1456 1456 5035 5053
+ 619 0
* 1452 5055
+ 5027 4829
= 5056 5057
* 1452 624
* 1452 8
* 347 5060
+ 5061 4829
= 5059 5062
all 5063
spec 630 1452 1588
spec 5064 57 5065
spec 5058 1 5066
subst 4828 5029 1456 5054 5067
subst 4830 620 620 2155 4832
subst 4828 1563 1456 5068 5069
mp 1564 5025 5070
intro 5071
* 634 57
* 347 5073
* 634 1
+ 5074 5075
= 5076 0
spec 3 1229 1588
subst 4188 1230 1229 5078 2352
subst 2350 1229 1230 5079 2352
subst 2343 2344 2344 2349 5080
subst 2343 2344 1230 2345 5081
+ 1229 5075
+ 1229 0
= 5083 5084
spec 52 634 1588
refl 5083
law 5087
subst 5085 5075 1 5086 5088
+ 0 5075
= 5076 5090
= 5074 612
spec 59 634 1588
refl 5074
law 5094
subst 5092 5073 634 5093 5095
refl 5076
law 5097
subst 5091 5074 1229 5096 5098
subst 5077 5083 1230 5089 5099
subst 5077 1230 1230 5082 5100
* 634 5055
+ 5074 4190
= 5102 5103
* 634 624
* 634 8
* 347 5106
+ 5107 4190
= 5105 5108
all 5109
spec 630 634 1588
spec 5110 57 5111
spec 5104 1 5112
subst 4187 5076 1230 5101 5113
subst 4191 620 620 2155 4193
subst 4187 1561 1230 5114 5115
mp 1562 5072 5116
intro 5117
* 1230 57
* 347 5119
* 1230 1
+ 5120 5121
= 5122 0
spec 3 1235 1588
subst 4018 1236 1235 5124 2888
subst 2886 1235 1236 5125 2888
subst 2879 2880 2880 2885 5126
subst 2879 2880 1236 2881 5127
+ 1235 5121
+ 1235 0
= 5129 5130
spec 52 1230 1588
refl 5129
law 5133
subst 5131 5121 1 5132 5134
+ 0 5121
= 5122 5136
= 5120 612
spec 59 1230 1588
refl 5120
law 5140
subst 5138 5119 1230 5139 5141
refl 5122
law 5143
subst 5137 5120 1235 5142 5144
subst 5123 5129 1236 5135 5145
subst 5123 1236 1236 5128 5146
* 1230 5055
+ 5120 4020
= 5148 5149
* 1230 624
* 1230 8
* 347 5152
+ 5153 4020
= 5151 5154
all 5155
spec 630 1230 1588
spec 5156 57 5157
spec 5150 1 5158
subst 4017 5122 1236 5147 5159
subst 4021 620 620 2155 4023
subst 4017 1559 1236 5160 5161
mp 1560 5118 5162
intro 5163
* 1236 57
* 347 5165
* 1236 1
+ 5166 5167
= 5168 0
spec 3 1451 1588
subst 3800 1452 1451 5170 2903
subst 2876 1451 1452 5171 2903
subst 2868 2869 2869 2875 5172
subst 2868 2869 1452 2870 5173
+ 1451 5167
+ 1451 0
= 5175 5176
spec 52 1236 1588
refl 5175
law 5179
subst 5177 5167 1 5178 5180
+ 0 5167
= 5168 5182
= 5166 612
spec 59 1236 1588
refl 5166
law 5186
subst 5184 5165 1236 5185 5187
refl 5168
law 5189
subst 5183 5166 1451 5188 5190
subst 5169 5175 1452 5181 5191
subst 5169 1452 1452 5174 5192
* 1236 5055
+ 5166 3802
= 5194 5195
* 1236 624
* 1236 8
* 347 5198
+ 5199 3802
= 5197 5200
all 5201
spec 630 1236 1588
spec 5202 57 5203
spec 5196 1 5204
subst 3799 5168 1452 5193 5205
subst 3803 620 620 2155 3805
subst 3799 1557 1452 5206 5207
mp 1558 5164 5208
intro 5209
= 1555 0
* 347 1553
+ 57 1
+ 5212 5213
= 5214 0
subst 2586 1265 1265 2367 2367
+ 1235 5213
= 5217 5130
add0 57
law 5219
refl 5217
law 5221
subst 5218 5213 57 5220 5222
+ 0 5213
= 5214 5224
= 5212 612
refl 5212
law 5227
subst 5226 1553 1230 1588 5228
refl 5214
law 5230
subst 5225 5212 1235 5229 5231
subst 5215 5217 1265 5223 5232
subst 5215 1265 1265 5216 5233
+ 1301 0
+ 1268 5235
+ 5212 421
= 5236 5237
+ 633 8
+ 5239 5235
+ 5212 11
= 5240 5241
all 5242
+ 5239 602
+ 620 20
* 347 5245
+ 5246 11
= 5244 5247
all 5248
all 5249
spec 610 620 1588
spec 5250 1274 5251
spec 5243 57 5252
spec 5238 1 5253
subst 5211 5214 1265 5234 5254
= 1555 3355
refl 1302
law 5257
refl 1555
law 5259
subst 5256 1302 1302 5258 5260
+ 0 1302
= 1555 5262
subst 5263 1268 1268 3682 5260
subst 5211 1555 1555 5261 5264
subst 5211 1555 1265 5255 5265
mp 1556 5210 5266
intro 5267
= 1553 0
* 347 1551
+ 1 1
+ 5270 5271
= 5272 0
subst 4188 1230 1230 2352 2352
+ 1229 5271
= 5275 5084
add0 1
law 5277
refl 5275
law 5279
subst 5276 5271 1 5278 5280
+ 0 5271
= 5272 5282
= 5270 612
refl 5270
law 5285
subst 5284 1551 634 1588 5286
refl 5272
law 5288
subst 5283 5270 1229 5287 5289
subst 5273 5275 1230 5281 5290
subst 5273 1230 1230 5274 5291
+ 1273 0
+ 620 5293
+ 5270 5
= 5294 5295
+ 619 8
+ 5297 5293
+ 5270 11
= 5298 5299
all 5300
+ 5297 602
+ 57 20
* 347 5303
+ 5304 11
= 5302 5305
all 5306
all 5307
spec 610 57 1588
spec 5308 637 5309
spec 5301 1 5310
spec 5296 1 5311
subst 5269 5272 1230 5292 5312
= 1553 2135
refl 1553
law 5315
subst 5314 1274 1274 4731 5316
+ 0 1274
= 1553 5318
subst 5319 620 620 2155 5316
subst 5269 1553 1553 5317 5320
subst 5269 1553 1230 5313 5321
mp 1554 5268 5322
intro 5323
= 1551 0
* 347 1
+ 5326 57
+ 5327 637
= 5328 0
* 347 2577
+ 5330 618
= 5331 0
+ 619 347
= 5333 0
* 347 618
+ 5335 1
= 5336 0
subst 3972 634 634 2170 2170
+ 633 0
= 634 5339
subst 5340 1 1 2072 2170
= 5336 2
= 5335 612
refl 5335
law 5344
subst 5343 618 620 1588 5345
refl 5336
law 5347
subst 5342 5335 633 5346 5348
subst 5337 634 634 5341 5349
subst 5337 634 634 5338 5350
spec 616 57 1588
subst 5334 5336 634 5351 5352
+ 619 618
= 5354 5055
= 0 618
= 618 0
s 5213
= 5358 199
refl 5358
law 5360
subst 5359 5213 57 5220 5361
addS 57 1
law 5363
subst 5357 5358 347 5362 5364
refl 618
law 5366
subst 5356 618 347 5365 5367
subst 2290 347 618 5368 2292
refl 5354
law 5370
subst 5355 618 347 5369 5371
+ 0 618
= 5331 5373
= 5330 612
refl 5330
law 5376
subst 5375 2577 57 2578 5377
refl 5331
law 5379
subst 5374 5330 619 5378 5380
subst 5332 5354 5333 5372 5381
subst 5332 5333 634 5353 5382
+ 5327 5055
+ 5330 421
= 5384 5385
+ 5326 8
+ 5387 5055
+ 5330 11
= 5388 5389
all 5390
+ 5387 602
+ 1 20
* 347 5393
+ 5394 11
= 5392 5395
all 5396
all 5397
spec 610 1 1588
spec 5398 57 5399
spec 5391 57 5400
spec 5386 57 5401
subst 5329 5331 634 5383 5402
+ 5327 0
= 5328 5404
refl 5328
law 5406
subst 5405 637 637 2968 5407
+ 0 637
= 1551 5409
= 0 5327
= 5327 0
= 5327 596
= 5326 0
* 618 1
mul0 618
law 5416
= 5326 51
refl 5326
law 5419
subst 5418 347 618 5368 5420
subst 5414 5415 1 5417 5421
refl 5327
law 5423
subst 5413 5326 1 5422 5424
subst 5412 2577 57 2578 5425
subst 5411 5327 57 5426 5424
refl 1551
law 5428
subst 5410 57 5327 5427 5429
subst 5325 5328 5328 5408 5430
subst 5325 5328 634 5403 5431
mp 1552 5324 5432
intro 5433
= 1549 0
* 1274 57
* 347 5436
* 1274 1
+ 5437 5438
= 5439 0
= 1302 0
+ 1302 1
spec 3 1302 1588
+ 1302 0
= 5442 5444
refl 5442
law 5446
subst 5445 1 1 2072 5447
= 1302 2
= 0 1302
spec 3 1301 1588
subst 5450 1302 1301 5451 5258
subst 5449 1301 1302 5452 5258
subst 5441 5442 5442 5448 5453
subst 5441 5442 1302 5443 5454
+ 1301 5438
= 5456 5235
spec 52 1274 1588
refl 5456
law 5459
subst 5457 5438 1 5458 5460
+ 0 5438
= 5439 5462
= 5437 612
spec 59 1274 1588
refl 5437
law 5466
subst 5464 5436 1274 5465 5467
refl 5439
law 5469
subst 5463 5437 1301 5468 5470
subst 5440 5456 1302 5461 5471
subst 5440 1302 1302 5455 5472
* 1274 5055
+ 5437 3359
= 5474 5475
* 1274 624
* 1274 8
* 347 5478
+ 5479 3359
= 5477 5480
all 5481
spec 630 1274 1588
spec 5482 57 5483
spec 5476 1 5484
subst 5435 5439 1302 5473 5485
= 1549 3359
refl 1549
law 5488
subst 5487 620 620 2155 5489
subst 5435 1549 1302 5486 5490
mp 1550 5434 5491
intro 5492
= 1547 0
s 1413
= 5495 0
spec 597 1413 1588
subst 5496 1545 1452 1588 5497
= 1547 199
subst 5499 1543 1413 1588 3139
subst 5494 5495 1452 5498 5500
mp 1548 5493 5501
intro 5502
= 1545 0
+ 1413 5327
= 5505 0
+ 1318 1
* 347 5507
+ 5508 618
= 5509 0
+ 1407 347
= 5511 0
* 347 1322
+ 5513 1
= 5514 0
subst 3800 1452 1452 2903 2903
= 1452 5176
subst 5517 1 1 2072 2903
= 5514 2
= 5513 612
refl 5513
law 5521
subst 5520 1322 1236 1588 5522
refl 5514
law 5524
subst 5519 5513 1451 5523 5525
subst 5515 1452 1452 5518 5526
subst 5515 1452 1452 5516 5527
spec 616 1318 1588
subst 5512 5514 1452 5528 5529
+ 1407 618
+ 1407 0
= 5531 5532
refl 5531
law 5534
subst 5533 618 347 5369 5535
= 5509 5373
= 5508 612
spec 3 1318 1588
refl 5508
law 5540
subst 5538 5507 1318 5539 5541
refl 5509
law 5543
subst 5537 5508 1407 5542 5544
subst 5510 5531 5511 5536 5545
subst 5510 5511 1452 5530 5546
+ 5326 0
+ 1413 5548
+ 5508 421
= 5549 5550
+ 1407 8
+ 5552 5548
+ 5508 11
= 5553 5554
all 5555
+ 5552 602
+ 1318 20
* 347 5558
+ 5559 11
= 5557 5560
all 5561
all 5562
spec 610 1318 1588
spec 5563 1 5564
spec 5556 57 5565
spec 5551 57 5566
subst 5506 5509 1452 5547 5567
+ 1413 0
= 1545 5569
refl 1545
law 5571
subst 5570 57 5327 5427 5572
= 1545 596
subst 5574 1413 1413 3013 5572
subst 5504 1545 5505 5573 5575
subst 5504 5505 1452 5568 5576
mp 1546 5503 5577
intro 5578
= 1543 0
s 1408
= 5581 0
spec 597 1408 1588
subst 5582 1412 1413 1588 5583
= 1543 199
refl 1543
law 5586
subst 5585 1541 1408 1588 5587
subst 5580 5581 1413 5584 5588
mp 1544 5579 5589
intro 5590
= 1541 0
s 1535
= 5593 0
spec 597 1535 1588
subst 5594 1539 1408 1588 5595
= 1541 199
refl 1541
law 5598
subst 5597 1537 1535 1588 5599
subst 5592 5593 1408 5596 5600
mp 1542 5591 5601
intro 5602
= 1539 0
+ 1535 5327
= 5605 0
+ 1313 1
* 347 5607
+ 5608 618
= 5609 0
+ 1404 347
= 5611 0
* 347 1317
+ 5613 1
= 5614 0
= 0 1408
refl 1408
law 5617
subst 5616 1408 1408 5618 5618
= 1408 5532
subst 5620 1 1 2072 5618
= 5614 2
= 5613 612
refl 5613
law 5624
subst 5623 1317 1318 1588 5625
refl 5614
law 5627
subst 5622 5613 1407 5626 5628
subst 5615 1408 1408 5621 5629
subst 5615 1408 1408 5619 5630
spec 616 1313 1588
subst 5612 5614 1408 5631 5632
+ 1404 618
+ 1404 0
= 5634 5635
refl 5634
law 5637
subst 5636 618 347 5369 5638
= 5609 5373
= 5608 612
spec 3 1313 1588
refl 5608
law 5643
subst 5641 5607 1313 5642 5644
refl 5609
law 5646
subst 5640 5608 1404 5645 5647
subst 5610 5634 5611 5639 5648
subst 5610 5611 1408 5633 5649
+ 1535 5548
+ 5608 421
= 5651 5652
+ 1404 8
+ 5654 5548
+ 5608 11
= 5655 5656
all 5657
+ 5654 602
+ 1313 20
* 347 5660
+ 5661 11
= 5659 5662
all 5663
all 5664
spec 610 1313 1588
spec 5665 1 5666
spec 5658 57 5667
spec 5653 57 5668
subst 5606 5609 1408 5650 5669
+ 1535 0
= 1539 5671
refl 1539
law 5673
subst 5672 57 5327 5427 5674
= 1539 596
refl 1535
law 5677
subst 5676 1535 1535 5678 5674
subst 5604 1539 5605 5675 5679
subst 5604 5605 1408 5670 5680
mp 1540 5603 5681
intro 5682
= 1537 0
s 1405
= 5685 0
spec 597 1405 1588
subst 5686 1534 1535 1588 5687
= 1537 199
refl 1537
law 5690
subst 5689 1532 1405 1588 5691
subst 5684 5685 1535 5688 5692
mp 1538 5683 5693
intro 5694
= 1534 0
+ 1405 5327
= 5697 0
+ 5608 2577
= 5699 0
= 0 1535
subst 5701 1535 1535 5678 5678
+ 1404 2577
= 5703 5635
refl 5703
law 5705
subst 5704 2577 57 2578 5706
+ 0 2577
= 5699 5708
refl 5699
law 5710
subst 5709 5608 1404 5645 5711
subst 5700 5703 1535 5707 5712
subst 5700 1535 1535 5702 5713
+ 1405 5548
+ 5608 5
= 5715 5716
spec 5658 1 5667
spec 5717 57 5718
subst 5698 5699 1535 5714 5719
+ 1405 0
= 1534 5721
refl 1534
law 5723
subst 5722 57 5327 5427 5724
= 1534 596
refl 1405
law 5727
subst 5726 1405 1405 5728 5724
subst 5696 1534 5697 5725 5729
subst 5696 5697 1535 5720 5730
mp 1536 5695 5731
intro 5732
= 1532 0
s 1526
= 5735 0
spec 597 1526 1588
subst 5736 1530 1405 1588 5737
= 1532 199
refl 1532
law 5740
subst 5739 1528 1526 1588 5741
subst 5734 5735 1405 5738 5742
mp 1533 5733 5743
intro 5744
= 1530 0
+ 1526 5327
= 5747 0
+ 1307 1
* 347 5749
+ 5750 618
= 5751 0
+ 1520 347
= 5753 0
* 347 1311
+ 5755 1
= 5756 0
= 0 1405
subst 5758 1405 1405 5728 5728
= 1405 5635
subst 5760 1 1 2072 5728
= 5756 2
= 5755 612
refl 5755
law 5764
subst 5763 1311 1313 1588 5765
refl 5756
law 5767
subst 5762 5755 1404 5766 5768
subst 5757 1405 1405 5761 5769
subst 5757 1405 1405 5759 5770
spec 616 1307 1588
subst 5754 5756 1405 5771 5772
+ 1520 618
+ 1520 0
= 5774 5775
refl 5774
law 5777
subst 5776 618 347 5369 5778
= 5751 5373
= 5750 612
spec 3 1307 1588
refl 5750
law 5783
subst 5781 5749 1307 5782 5784
refl 5751
law 5786
subst 5780 5750 1520 5785 5787
subst 5752 5774 5753 5779 5788
subst 5752 5753 1405 5773 5789
+ 1526 5548
+ 5750 421
= 5791 5792
+ 1520 8
+ 5794 5548
+ 5750 11
= 5795 5796
all 5797
+ 5794 602
+ 1307 20
* 347 5800
+ 5801 11
= 5799 5802
all 5803
all 5804
spec 610 1307 1588
spec 5805 1 5806
spec 5798 57 5807
spec 5793 57 5808
subst 5748 5751 1405 5790 5809
+ 1526 0
= 1530 5811
refl 1530
law 5813
subst 5812 57 5327 5427 5814
= 1530 596
refl 1526
law 5817
subst 5816 1526 1526 5818 5814
subst 5746 1530 5747 5815 5819
subst 5746 5747 1405 5810 5820
mp 1531 5745 5821
intro 5822
= 1528 0
s 1521
= 5825 0
spec 597 1521 1588
subst 5826 1525 1526 1588 5827
= 1528 199
refl 1528
law 5830
subst 5829 1523 1521 1588 5831
subst 5824 5825 1526 5828 5832
mp 1529 5823 5833
intro 5834
= 1525 0
+ 1521 5327
= 5837 0
+ 5750 2577
= 5839 0
= 0 1526
subst 5841 1526 1526 5818 5818
+ 1520 2577
= 5843 5775
refl 5843
law 5845
subst 5844 2577 57 2578 5846
= 5839 5708
refl 5839
law 5849
subst 5848 5750 1520 5785 5850
subst 5840 5843 1526 5847 5851
subst 5840 1526 1526 5842 5852
+ 1521 5548
+ 5750 5
= 5854 5855
spec 5798 1 5807
spec 5856 57 5857
subst 5838 5839 1526 5853 5858
+ 1521 0
= 1525 5860
refl 1525
law 5862
subst 5861 57 5327 5427 5863
= 1525 596
refl 1521
law 5866
subst 5865 1521 1521 5867 5863
subst 5836 1525 5837 5864 5868
subst 5836 5837 1526 5859 5869
mp 1527 5835 5870
intro 5871
= 1523 0
s 1480
= 5874 0
spec 597 1480 1588
subst 5875 1519 1521 1588 5876
= 1523 199
refl 1523
law 5879
subst 5878 1517 1480 1588 5880
subst 5873 5874 1521 5877 5881
mp 1524 5872 5882
intro 5883
= 1519 0
+ 1480 5327
= 5886 0
* 347 5442
+ 5888 618
= 5889 0
+ 1479 347
= 5891 0
* 347 1306
+ 5893 1
= 5894 0
= 0 1521
subst 5896 1521 1521 5867 5867
= 1521 5775
subst 5898 1 1 2072 5867
= 5894 2
= 5893 612
refl 5893
law 5902
subst 5901 1306 1307 1588 5903
refl 5894
law 5905
subst 5900 5893 1520 5904 5906
subst 5895 1521 1521 5899 5907
subst 5895 1521 1521 5897 5908
spec 616 1302 1588
subst 5892 5894 1521 5909 5910
+ 1479 618
+ 1479 0
= 5912 5913
refl 5912
law 5915
subst 5914 618 347 5369 5916
= 5889 5373
= 5888 612
refl 5888
law 5920
subst 5919 5442 1302 5443 5921
refl 5889
law 5923
subst 5918 5888 1479 5922 5924
subst 5890 5912 5891 5917 5925
subst 5890 5891 1521 5911 5926
+ 1480 5548
+ 5888 421
= 5928 5929
+ 1479 8
+ 5931 5548
+ 5888 11
= 5932 5933
all 5934
+ 5931 602
+ 1302 20
* 347 5937
+ 5938 11
= 5936 5939
all 5940
all 5941
spec 610 1302 1588
spec 5942 1 5943
spec 5935 57 5944
spec 5930 57 5945
subst 5887 5889 1521 5927 5946
= 1519 3141
refl 1519
law 5949
subst 5948 57 5327 5427 5950
= 1519 596
refl 1480
law 5953
subst 5952 1480 1480 5954 5950
subst 5885 1519 5886 5951 5955
subst 5885 5886 1521 5947 5956
mp 1522 5884 5957
intro 5958
= 1517 0
s 1511
= 5961 0
spec 597 1511 1588
subst 5962 1515 1480 1588 5963
= 1517 199
refl 1517
law 5966
subst 5965 1513 1511 1588 5967
subst 5960 5961 1480 5964 5968
mp 1518 5959 5969
intro 5970
= 1515 0
+ 1511 5327
= 5973 0
+ 5888 2577
= 5975 0
= 0 1480
subst 5977 1480 1480 5954 5954
+ 1479 2577
= 5979 5913
refl 5979
law 5981
subst 5980 2577 57 2578 5982
= 5975 5708
refl 5975
law 5985
subst 5984 5888 1479 5922 5986
subst 5976 5979 1480 5983 5987
subst 5976 1480 1480 5978 5988
+ 1511 5548
+ 5888 5
= 5990 5991
spec 5935 1 5944
spec 5992 57 5993
subst 5974 5975 1480 5989 5994
+ 1511 0
= 1515 5996
refl 1515
law 5998
subst 5997 57 5327 5427 5999
= 1515 596
refl 1511
law 6002
subst 6001 1511 1511 6003 5999
subst 5972 1515 5973 6000 6004
subst 5972 5973 1480 5995 6005
mp 1516 5971 6006
intro 6007
= 1513 0
s 1506
= 6010 0
spec 597 1506 1588
subst 6011 1510 1511 1588 6012
= 1513 199
refl 1513
law 6015
subst 6014 1508 1506 1588 6016
subst 6009 6010 1511 6013 6017
mp 1514 6008 6018
intro 6019
= 1510 0
+ 1506 5327
= 6022 0
+ 1296 1
* 347 6024
+ 6025 618
= 6026 0
+ 1500 347
= 6028 0
* 347 1300
+ 6030 1
= 6031 0
= 0 1511
subst 6033 1511 1511 6003 6003
= 1511 5913
subst 6035 1 1 2072 6003
= 6031 2
= 6030 612
refl 6030
law 6039
subst 6038 1300 1302 1588 6040
refl 6031
law 6042
subst 6037 6030 1479 6041 6043
subst 6032 1511 1511 6036 6044
subst 6032 1511 1511 6034 6045
spec 616 1296 1588
subst 6029 6031 1511 6046 6047
+ 1500 618
+ 1500 0
= 6049 6050
refl 6049
law 6052
subst 6051 618 347 5369 6053
= 6026 5373
= 6025 612
spec 3 1296 1588
refl 6025
law 6058
subst 6056 6024 1296 6057 6059
refl 6026
law 6061
subst 6055 6025 1500 6060 6062
subst 6027 6049 6028 6054 6063
subst 6027 6028 1511 6048 6064
+ 1506 5548
+ 6025 421
= 6066 6067
+ 1500 8
+ 6069 5548
+ 6025 11
= 6070 6071
all 6072
+ 6069 602
+ 1296 20
* 347 6075
+ 6076 11
= 6074 6077
all 6078
all 6079
spec 610 1296 1588
spec 6080 1 6081
spec 6073 57 6082
spec 6068 57 6083
subst 6023 6026 1511 6065 6084
+ 1506 0
= 1510 6086
refl 1510
law 6088
subst 6087 57 5327 5427 6089
= 1510 596
refl 1506
law 6092
subst 6091 1506 1506 6093 6089
subst 6021 1510 6022 6090 6094
subst 6021 6022 1511 6085 6095
mp 1512 6020 6096
intro 6097
= 1508 0
s 1501
= 6100 0
spec 597 1501 1588
subst 6101 1505 1506 1588 6102
= 1508 199
refl 1508
law 6105
subst 6104 1503 1501 1588 6106
subst 6099 6100 1506 6103 6107
mp 1509 6098 6108
intro 6109
= 1505 0
+ 1501 5327
= 6112 0
+ 6025 2577
= 6114 0
= 0 1506
subst 6116 1506 1506 6093 6093
+ 1500 2577
= 6118 6050
refl 6118
law 6120
subst 6119 2577 57 2578 6121
= 6114 5708
refl 6114
law 6124
subst 6123 6025 1500 6060 6125
subst 6115 6118 1506 6122 6126
subst 6115 1506 1506 6117 6127
+ 1501 5548
+ 6025 5
= 6129 6130
spec 6073 1 6082
spec 6131 57 6132
subst 6113 6114 1506 6128 6133
+ 1501 0
= 1505 6135
refl 1505
law 6137
subst 6136 57 5327 5427 6138
= 1505 596
refl 1501
law 6141
subst 6140 1501 1501 6142 6138
subst 6111 1505 6112 6139 6143
subst 6111 6112 1506 6134 6144
mp 1507 6110 6145
intro 6146
= 1503 0
s 1495
= 6149 0
spec 597 1495 1588
subst 6150 1499 1501 1588 6151
= 1503 199
refl 1503
law 6154
subst 6153 1497 1495 1588 6155
subst 6148 6149 1501 6152 6156
mp 1504 6147 6157
intro 6158
= 1499 0
+ 1495 5327
= 6161 0
+ 1291 1
* 347 6163
+ 6164 618
= 6165 0
+ 1431 347
= 6167 0
* 347 1295
+ 6169 1
= 6170 0
= 0 1501
subst 6172 1501 1501 6142 6142
= 1501 6050
subst 6174 1 1 2072 6142
= 6170 2
= 6169 612
refl 6169
law 6178
subst 6177 1295 1296 1588 6179
refl 6170
law 6181
subst 6176 6169 1500 6180 6182
subst 6171 1501 1501 6175 6183
subst 6171 1501 1501 6173 6184
spec 616 1291 1588
subst 6168 6170 1501 6185 6186
+ 1431 618
+ 1431 0
= 6188 6189
refl 6188
law 6191
subst 6190 618 347 5369 6192
= 6165 5373
= 6164 612
spec 3 1291 1588
refl 6164
law 6197
subst 6195 6163 1291 6196 6198
refl 6165
law 6200
subst 6194 6164 1431 6199 6201
subst 6166 6188 6167 6193 6202
subst 6166 6167 1501 6187 6203
+ 1495 5548
+ 6164 421
= 6205 6206
+ 1431 8
+ 6208 5548
+ 6164 11
= 6209 6210
all 6211
+ 6208 602
+ 1291 20
* 347 6214
+ 6215 11
= 6213 6216
all 6217
all 6218
spec 610 1291 1588
spec 6219 1 6220
spec 6212 57 6221
spec 6207 57 6222
subst 6162 6165 1501 6204 6223
+ 1495 0
= 1499 6225
refl 1499
law 6227
subst 6226 57 5327 5427 6228
= 1499 596
refl 1495
law 6231
subst 6230 1495 1495 6232 6228
subst 6160 1499 6161 6229 6233
subst 6160 6161 1501 6224 6234
mp 1502 6159 6235
intro 6236
= 1497 0
s 1432
= 6239 0
spec 597 1432 1588
subst 6240 1494 1495 1588 6241
= 1497 199
refl 1497
law 6244
subst 6243 1492 1432 1588 6245
subst 6238 6239 1495 6242 6246
mp 1498 6237 6247
intro 6248
= 1494 0
+ 1432 5327
= 6251 0
+ 6164 2577
= 6253 0
= 0 1495
subst 6255 1495 1495 6232 6232
+ 1431 2577
= 6257 6189
refl 6257
law 6259
subst 6258 2577 57 2578 6260
= 6253 5708
refl 6253
law 6263
subst 6262 6164 1431 6199 6264
subst 6254 6257 1495 6261 6265
subst 6254 1495 1495 6256 6266
+ 1432 5548
+ 6164 5
= 6268 6269
spec 6212 1 6221
spec 6270 57 6271
subst 6252 6253 1495 6267 6272
+ 1432 0
= 1494 6274
refl 1494
law 6276
subst 6275 57 5327 5427 6277
= 1494 596
refl 1432
law 6280
subst 6279 1432 1432 6281 6277
subst 6250 1494 6251 6278 6282
subst 6250 6251 1495 6273 6283
mp 1496 6249 6284
intro 6285
= 1492 0
s 1416
= 6288 0
spec 597 1416 1588
subst 6289 1430 1432 1588 6290
= 1492 199
refl 1492
law 6293
subst 6292 1490 1416 1588 6294
subst 6287 6288 1432 6291 6295
mp 1493 6286 6296
intro 6297
= 1490 0
s 1239
= 6300 0
spec 597 1239 1588
subst 6301 1415 1416 1588 6302
= 1490 199
refl 1490
law 6305
subst 6304 1488 1239 1588 6306
subst 6299 6300 1416 6303 6307
mp 1491 6298 6308
intro 6309
= 1488 0
= 2440 0
spec 597 1265 1588
subst 6312 1340 1239 1588 6313
= 1488 199
refl 1488
law 6316
subst 6315 1326 1265 1588 6317
subst 6311 2440 1239 6314 6318
mp 1489 6310 6319
intro 6320
= 1486 0
* 347 1484
+ 6323 618
= 6324 0
= 6324 5373
= 6323 612
refl 6323
law 6328
subst 6327 1484 1318 1588 6329
refl 6324
law 6331
subst 6326 6323 1407 6330 6332
subst 6325 5531 5511 5536 6333
subst 6325 5511 1452 5530 6334
+ 1480 5293
+ 6323 421
= 6336 6337
+ 5931 5293
+ 6323 11
= 6339 6340
all 6341
spec 5942 637 5943
spec 6342 57 6343
spec 6338 57 6344
subst 6322 6324 1452 6335 6345
subst 3142 1279 1279 2983 3144
= 1486 3146
subst 6348 1480 1480 5954 3144
subst 6322 1486 1486 6347 6349
subst 6322 1486 1452 6346 6350
mp 1487 6321 6351
intro 6352
= 1484 0
* 347 1278
+ 6355 2577
= 6356 0
= 0 1318
subst 6358 1318 1318 2998 2998
+ 1312 2577
+ 1312 0
= 6360 6361
refl 6360
law 6363
subst 6362 2577 57 2578 6364
= 6356 5708
= 6355 612
refl 6355
law 6368
subst 6367 1278 1279 1588 6369
refl 6356
law 6371
subst 6366 6355 1312 6370 6372
subst 6357 6360 1318 6365 6373
subst 6357 1318 1318 6359 6374
+ 1302 5055
+ 6355 5
= 6376 6377
+ 1301 8
+ 6379 5055
+ 6355 11
= 6380 6381
all 6382
+ 6379 602
+ 1274 20
* 347 6385
+ 6386 11
= 6384 6387
all 6388
all 6389
spec 610 1274 1588
spec 6390 57 6391
spec 6383 1 6392
spec 6378 57 6393
subst 6354 6356 1318 6375 6394
= 1484 5444
refl 1484
law 6397
subst 6396 637 637 2968 6398
= 1484 5409
subst 6400 1302 1302 5258 6398
subst 6354 1484 1484 6399 6401
subst 6354 1484 1318 6395 6402
mp 1485 6353 6403
intro 6404
= 1482 0
* 347 1458
* 1268 57
+ 6407 6408
= 6409 0
+ 1431 1268
= 6411 0
= 1478 6274
refl 1478
law 6414
subst 6413 1268 1268 3682 6415
+ 0 1268
= 6411 6417
= 0 1432
spec 3 1431 1588
subst 6419 1432 1431 6420 6281
refl 6411
law 6422
subst 6418 1431 1432 6421 6423
subst 6412 1478 1478 6416 6424
subst 6412 1478 1480 1588 6425
+ 1431 6408
= 6427 6189
spec 59 1268 1588
refl 6427
law 6430
subst 6428 6408 1268 6429 6431
+ 0 6408
= 6409 6433
= 6407 612
refl 6407
law 6436
subst 6435 1458 1291 1588 6437
refl 6409
law 6439
subst 6434 6407 1431 6438 6440
subst 6410 6427 6411 6432 6441
subst 6410 6411 1480 6426 6442
* 1268 5339
+ 6407 2855
= 6444 6445
* 1268 624
* 1268 8
* 347 6448
+ 6449 2855
= 6447 6450
all 6451
spec 630 1268 1588
spec 6452 620 6453
spec 6446 57 6454
subst 6406 6409 1480 6443 6455
= 1482 2855
refl 1482
law 6458
subst 6457 1268 1268 3682 6459
subst 6406 1482 1480 6456 6460
mp 1483 6405 6461
intro 6462
= 1478 0
* 347 1476
+ 6465 2577
= 6466 0
= 6466 5708
= 6465 612
refl 6465
law 6470
subst 6469 1476 1302 1588 6471
refl 6466
law 6473
subst 6468 6465 1479 6472 6474
subst 6467 5979 1480 5983 6475
subst 6467 1480 1480 5978 6476
+ 1432 5339
+ 6465 5
= 6478 6479
+ 6208 5339
+ 6465 11
= 6481 6482
all 6483
spec 6219 620 6220
spec 6484 1 6485
spec 6480 57 6486
subst 6464 6466 1480 6477 6487
= 1478 6417
subst 6489 1432 1432 6281 6415
subst 6464 1478 1478 6416 6490
subst 6464 1478 1480 6488 6491
mp 1481 6463 6492
intro 6493
= 1476 0
* 347 1272
+ 6496 5271
= 6497 0
subst 5450 1302 1302 5258 5258
+ 1301 5271
= 6500 5235
refl 6500
law 6502
subst 6501 5271 1 5278 6503
= 6497 5282
= 6496 612
refl 6496
law 6507
subst 6506 1272 1274 1588 6508
refl 6497
law 6510
subst 6505 6496 1301 6509 6511
subst 6498 6500 1302 6504 6512
subst 6498 1302 1302 6499 6513
+ 1291 5055
+ 6496 5
= 6515 6516
+ 1290 8
+ 6518 5055
+ 6496 11
= 6519 6520
all 6521
+ 6518 602
+ 1268 20
* 347 6524
+ 6525 11
= 6523 6526
all 6527
all 6528
spec 610 1268 1588
spec 6529 57 6530
spec 6522 1 6531
spec 6517 1 6532
subst 6495 6497 1302 6514 6533
+ 1291 0
= 1476 6535
refl 1476
law 6537
subst 6536 620 620 2155 6538
+ 0 620
= 1476 6540
refl 1291
law 6542
subst 6541 1291 1291 6543 6538
subst 6495 1476 1476 6539 6544
subst 6495 1476 1302 6534 6545
mp 1477 6494 6546
intro 6547
* 75 75
= 6549 0
* 0 740
* 0 6551
* 20 20
* 6553 740
= 0 6554
= 6554 0
* 0 70
* 8 6557
* 8 20
* 8 6559
* 20 6560
= 6561 0
* 8 70
* 0 6563
* 20 6559
* 8 6565
= 6566 65
= 6565 0
* 70 8
* 6559 0
* 8 76
= 6570 6571
spec 92 0 1588
spec 91 8 6573
spec 6572 8 6574
* 65 8
* 75 20
* 0 20
= 6577 6578
= 76 6578
spec 72 8 1588
spec 6580 0 6581
refl 6576
law 6583
subst 6579 65 70 6582 6584
= 0 6577
* 154 0
* 118 65
= 6587 6588
all 6589
spec 92 8 1588
spec 6590 0 6591
spec 90 8 6592
subst 6586 6576 6563 6593 6584
subst 6568 6576 6569 6585 6594
subst 6568 6569 6551 6575 6595
refl 6564
law 6597
subst 6567 6563 6551 6596 6598
* 70 70
spec 6572 70 6574
* 65 70
* 75 6559
* 0 6559
= 6603 6604
refl 6602
law 6606
subst 6605 65 70 6582 6607
= 0 6603
spec 90 70 6592
subst 6609 6602 6558 6610 6607
subst 6562 6602 6600 6608 6611
subst 6562 6600 6564 6601 6612
subst 6562 6564 6552 6599 6613
* 8 1471
* 8 6615
* 20 740
* 20 6617
= 6618 76
= 6617 0
* 0 65
* 8 75
= 6622 65
refl 6621
law 6624
subst 6623 65 70 6582 6625
* 70 0
spec 6572 0 6574
* 65 0
* 75 8
= 6630 70
refl 6629
law 6632
subst 6631 65 70 6582 6633
= 0 6630
spec 90 0 6592
subst 6635 6629 6615 6636 6633
subst 6620 6629 6627 6634 6637
subst 6620 6627 6621 6628 6638
subst 6620 6621 6557 6626 6639
refl 6616
law 6641
subst 6619 6615 6557 6640 6642
* 6553 0
* 20 76
= 6644 6645
spec 6590 8 6591
spec 6646 1471 6647
subst 6556 6616 6558 6643 6648
subst 6556 6558 6552 6614 6649
refl 1472
law 6651
subst 6555 1472 6552 6650 6652
* 6559 6559
= 6654 0
subst 6655 6564 6552 6599 6601
* 70 65
* 6559 75
= 6658 6570
refl 6657
law 6660
subst 6659 65 70 6582 6661
* 0 75
= 6549 6663
refl 1470
law 6665
subst 6664 65 70 6582 6666
subst 6550 6657 6600 6662 6667
subst 6550 6600 6552 6656 6668
subst 6550 6552 1472 6653 6669
gen 6670
gen 6671
mp 1475 6548 6672
intro 6673
= 1468 0
* 347 1466
* 1268 1
+ 6676 6677
= 6678 0
= 1448 0
+ 1448 1
spec 3 1448 1588
+ 1448 0
= 6681 6683
refl 6681
law 6685
subst 6684 1 1 2072 6686
= 1448 2
= 0 1448
spec 3 1447 1588
refl 1448
law 6691
subst 6689 1448 1447 6690 6692
subst 6688 1447 1448 6693 6692
subst 6680 6681 6681 6687 6694
subst 6680 6681 1448 6682 6695
+ 1447 6677
+ 1447 0
= 6697 6698
spec 52 1268 1588
refl 6697
law 6701
subst 6699 6677 1 6700 6702
+ 0 6677
= 6678 6704
= 6676 612
refl 6676
law 6707
subst 6706 1466 1444 1588 6708
refl 6678
law 6710
subst 6705 6676 1447 6709 6711
subst 6679 6697 1448 6703 6712
subst 6679 1448 1448 6696 6713
* 1268 5037
+ 6676 2855
= 6715 6716
spec 6452 1452 6453
spec 6717 1 6718
subst 6675 6678 1448 6714 6719
subst 2856 1456 1456 2918 2923
subst 6675 1468 1448 6720 6721
mp 1469 6674 6722
intro 6723
= 1466 0
* 347 1464
+ 6726 6677
= 6727 0
= 1444 0
+ 1444 1
spec 3 1444 1588
+ 1444 0
= 6730 6732
refl 6730
law 6734
subst 6733 1 1 2072 6735
= 1444 2
= 0 1444
spec 3 1443 1588
refl 1444
law 6740
subst 6738 1444 1443 6739 6741
subst 6737 1443 1444 6742 6741
subst 6729 6730 6730 6736 6743
subst 6729 6730 1444 6731 6744
+ 1443 6677
+ 1443 0
= 6746 6747
refl 6746
law 6749
subst 6748 6677 1 6700 6750
= 6727 6704
= 6726 612
refl 6726
law 6754
subst 6753 1464 1440 1588 6755
refl 6727
law 6757
subst 6752 6726 1443 6756 6758
subst 6728 6746 1444 6751 6759
subst 6728 1444 1444 6745 6760
* 1268 5176
+ 6726 2855
= 6762 6763
spec 6452 1236 6453
spec 6764 1 6765
subst 6725 6727 1444 6761 6766
= 1466 2855
refl 1466
law 6769
subst 6768 1452 1452 2903 6770
subst 6725 1466 1444 6767 6771
mp 1467 6724 6772
intro 6773
= 1464 0
* 347 1462
+ 6776 6677
= 6777 0
= 1440 0
+ 1440 1
spec 3 1440 1588
+ 1440 0
= 6780 6782
refl 6780
law 6784
subst 6783 1 1 2072 6785
= 1440 2
= 0 1440
spec 3 1439 1588
refl 1440
law 6790
subst 6788 1440 1439 6789 6791
subst 6787 1439 1440 6792 6791
subst 6779 6780 6780 6786 6793
subst 6779 6780 1440 6781 6794
+ 1439 6677
+ 1439 0
= 6796 6797
refl 6796
law 6799
subst 6798 6677 1 6700 6800
= 6777 6704
= 6776 612
refl 6776
law 6804
subst 6803 1462 1436 1588 6805
refl 6777
law 6807
subst 6802 6776 1439 6806 6808
subst 6778 6796 1440 6801 6809
subst 6778 1440 1440 6795 6810
* 1268 5130
+ 6776 2855
= 6812 6813
spec 6452 1230 6453
spec 6814 1 6815
subst 6775 6777 1440 6811 6816
= 1464 2855
refl 1464
law 6819
subst 6818 1236 1236 2888 6820
subst 6775 1464 1440 6817 6821
mp 1465 6774 6822
intro 6823
= 1462 0
* 347 1460
+ 6826 6677
= 6827 0
= 1436 0
+ 1436 1
spec 3 1436 1588
+ 1436 0
= 6830 6832
refl 6830
law 6834
subst 6833 1 1 2072 6835
= 1436 2
= 0 1436
spec 3 1435 1588
refl 1436
law 6840
subst 6838 1436 1435 6839 6841
subst 6837 1435 1436 6842 6841
subst 6829 6830 6830 6836 6843
subst 6829 6830 1436 6831 6844
+ 1435 6677
+ 1435 0
= 6846 6847
refl 6846
law 6849
subst 6848 6677 1 6700 6850
= 6827 6704
= 6826 612
refl 6826
law 6854
subst 6853 1460 1432 1588 6855
refl 6827
law 6857
subst 6852 6826 1435 6856 6858
subst 6828 6846 1436 6851 6859
subst 6828 1436 1436 6845 6860
* 1268 5084
+ 6826 2855
= 6862 6863
spec 6452 634 6453
spec 6864 1 6865
subst 6825 6827 1436 6861 6866
= 1462 2855
refl 1462
law 6869
subst 6868 1230 1230 2352 6870
subst 6825 1462 1436 6867 6871
mp 1463 6824 6872
intro 6873
= 1460 0
+ 6407 6677
= 6876 0
= 1432 0
+ 1432 1
spec 3 1432 1588
= 6879 6274
refl 6879
law 6882
subst 6881 1 1 2072 6883
= 1432 2
subst 6885 1431 1432 6421 6281
subst 6878 6879 6879 6884 6886
subst 6878 6879 1432 6880 6887
+ 1431 6677
= 6889 6189
refl 6889
law 6891
subst 6890 6677 1 6700 6892
= 6876 6704
refl 6876
law 6895
subst 6894 6407 1431 6438 6896
subst 6877 6889 1432 6893 6897
subst 6877 1432 1432 6888 6898
spec 6446 1 6454
subst 6875 6876 1432 6899 6900
= 1460 2855
refl 1460
law 6903
subst 6902 634 634 2170 6904
subst 6875 1460 1432 6901 6905
mp 1461 6874 6906
intro 6907
= 1458 0
* 347 6408
+ 6910 6677
= 6911 0
= 1291 0
= 6163 6535
refl 6163
law 6915
subst 6914 1 1 2072 6916
= 1291 2
= 0 1291
spec 3 1290 1588
subst 6919 1291 1290 6920 6543
subst 6918 1290 1291 6921 6543
subst 6913 6163 6163 6917 6922
subst 6913 6163 1291 6196 6923
+ 1290 6677
+ 1290 0
= 6925 6926
refl 6925
law 6928
subst 6927 6677 1 6700 6929
= 6911 6704
= 6910 612
refl 6910
law 6933
subst 6932 6408 1268 6429 6934
refl 6911
law 6936
subst 6931 6910 1290 6935 6937
subst 6912 6925 1291 6930 6938
subst 6912 1291 1291 6924 6939
* 1268 5055
+ 6910 2855
= 6941 6942
spec 6452 57 6453
spec 6943 1 6944
subst 6909 6911 1291 6940 6945
= 1458 2855
refl 1458
law 6948
subst 6947 620 620 2155 6949
subst 6909 1458 1291 6946 6950
mp 1459 6908 6951
intro 6952
= 1454 0
* 347 1450
* 620 1
+ 6955 6956
= 6957 0
+ 1455 6956
= 6959 5037
spec 52 620 1588
refl 6959
law 6962
subst 6960 6956 1 6961 6963
+ 0 6956
= 6957 6965
= 6955 612
refl 6955
law 6968
subst 6967 1450 1452 1588 6969
refl 6957
law 6971
subst 6966 6955 1455 6970 6972
subst 6958 6959 1456 6964 6973
subst 6958 1456 1456 5035 6974
* 620 5176
+ 6955 1798
= 6976 6977
* 620 624
* 620 8
* 347 6980
+ 6981 1798
= 6979 6982
all 6983
spec 630 620 1588
spec 6984 1236 6985
spec 6978 1 6986
subst 6954 6957 1456 6975 6987
subst 2867 1452 1452 2903 2908
subst 6954 1454 1456 6988 6989
mp 1457 6953 6990
intro 6991
= 1450 0
* 347 1262
+ 6994 6956
= 6995 0
+ 1451 6956
= 6997 5176
refl 6997
law 6999
subst 6998 6956 1 6961 7000
= 6995 6965
= 6994 612
refl 6994
law 7004
subst 7003 1262 1236 1588 7005
refl 6995
law 7007
subst 7002 6994 1451 7006 7008
subst 6996 6997 1452 7001 7009
subst 6996 1452 1452 5174 7010
* 620 5130
+ 6994 1798
= 7012 7013
spec 6984 1230 6985
spec 7014 1 7015
subst 6993 6995 1452 7011 7016
subst 2878 1236 1236 2888 2893
subst 6993 1450 1452 7017 7018
mp 1453 6992 7019
intro 7020
* 347 1426
+ 7022 618
= 7023 0
* 347 1428
+ 7025 347
= 7026 0
* 347 1442
+ 7028 1
= 7029 0
subst 6689 1448 1448 6692 6692
= 1448 6698
subst 7032 1 1 2072 6692
= 7029 2
= 7028 612
refl 7028
law 7036
subst 7035 1442 1444 1588 7037
refl 7029
law 7039
subst 7034 7028 1447 7038 7040
subst 7030 1448 1448 7033 7041
subst 7030 1448 1448 7031 7042
spec 616 1428 1588
subst 7027 7029 1448 7043 7044
+ 7025 618
+ 7025 0
= 7046 7047
refl 7046
law 7049
subst 7048 618 347 5369 7050
= 7023 5373
= 7022 612
refl 7022
law 7054
subst 7053 1426 1428 1588 7055
refl 7023
law 7057
subst 7052 7022 7025 7056 7058
subst 7024 7046 7026 7051 7059
subst 7024 7026 1448 7045 7060
+ 1260 5532
+ 7022 421
= 7062 7063
+ 1256 8
+ 7065 5532
+ 7022 11
= 7066 7067
all 7068
+ 7065 602
+ 1253 20
* 347 7071
+ 7072 11
= 7070 7073
all 7074
all 7075
spec 610 1253 1588
spec 7076 1318 7077
spec 7069 57 7078
spec 7064 57 7079
subst 2852 7023 1448 7061 7080
subst 2933 1413 1413 3013 3018
subst 3021 1260 1260 2260 3018
subst 2852 1446 1446 7082 7083
subst 2852 1446 1448 7081 7084
mp 1449 7021 7085
intro 7086
= 1442 0
+ 1428 5327
= 7089 0
+ 1424 1
* 347 7091
+ 7092 618
= 7093 0
+ 1427 347
= 7095 0
* 347 1438
+ 7097 1
= 7098 0
subst 6738 1444 1444 6741 6741
= 1444 6747
subst 7101 1 1 2072 6741
= 7098 2
= 7097 612
refl 7097
law 7105
subst 7104 1438 1440 1588 7106
refl 7098
law 7108
subst 7103 7097 1443 7107 7109
subst 7099 1444 1444 7102 7110
subst 7099 1444 1444 7100 7111
spec 616 1424 1588
subst 7096 7098 1444 7112 7113
+ 1427 618
+ 1427 0
= 7115 7116
refl 7115
law 7118
subst 7117 618 347 5369 7119
= 7093 5373
= 7092 612
spec 3 1424 1588
refl 7092
law 7124
subst 7122 7091 1424 7123 7125
refl 7093
law 7127
subst 7121 7092 1427 7126 7128
subst 7094 7115 7095 7120 7129
subst 7094 7095 1444 7114 7130
+ 1428 5548
+ 7092 421
= 7132 7133
+ 1427 8
+ 7135 5548
+ 7092 11
= 7136 7137
all 7138
+ 7135 602
+ 1424 20
* 347 7141
+ 7142 11
= 7140 7143
all 7144
all 7145
spec 610 1424 1588
spec 7146 1 7147
spec 7139 57 7148
spec 7134 57 7149
subst 7090 7093 1444 7131 7150
+ 1428 0
= 1442 7152
refl 1442
law 7154
subst 7153 57 5327 5427 7155
= 1442 596
refl 1428
law 7158
subst 7157 1428 1428 7159 7155
subst 7088 1442 7089 7156 7160
subst 7088 7089 1444 7151 7161
mp 1445 7087 7162
intro 7163
= 1438 0
+ 1424 5327
= 7166 0
+ 1420 1
* 347 7168
+ 7169 618
= 7170 0
+ 1423 347
= 7172 0
* 347 1434
+ 7174 1
= 7175 0
subst 6788 1440 1440 6791 6791
= 1440 6797
subst 7178 1 1 2072 6791
= 7175 2
= 7174 612
refl 7174
law 7182
subst 7181 1434 1436 1588 7183
refl 7175
law 7185
subst 7180 7174 1439 7184 7186
subst 7176 1440 1440 7179 7187
subst 7176 1440 1440 7177 7188
spec 616 1420 1588
subst 7173 7175 1440 7189 7190
+ 1423 618
+ 1423 0
= 7192 7193
refl 7192
law 7195
subst 7194 618 347 5369 7196
= 7170 5373
= 7169 612
spec 3 1420 1588
refl 7169
law 7201
subst 7199 7168 1420 7200 7202
refl 7170
law 7204
subst 7198 7169 1423 7203 7205
subst 7171 7192 7172 7197 7206
subst 7171 7172 1440 7191 7207
+ 1424 5548
+ 7169 421
= 7209 7210
+ 1423 8
+ 7212 5548
+ 7169 11
= 7213 7214
all 7215
+ 7212 602
+ 1420 20
* 347 7218
+ 7219 11
= 7217 7220
all 7221
all 7222
spec 610 1420 1588
spec 7223 1 7224
spec 7216 57 7225
spec 7211 57 7226
subst 7167 7170 1440 7208 7227
+ 1424 0
= 1438 7229
refl 1438
law 7231
subst 7230 57 5327 5427 7232
= 1438 596
refl 1424
law 7235
subst 7234 1424 1424 7236 7232
subst 7165 1438 7166 7233 7237
subst 7165 7166 1440 7228 7238
mp 1441 7164 7239
intro 7240
= 1434 0
+ 1420 5327
= 7243 0
+ 1416 1
* 347 7245
+ 7246 618
= 7247 0
+ 1419 347
= 7249 0
* 347 1430
+ 7251 1
= 7252 0
subst 6838 1436 1436 6841 6841
= 1436 6847
subst 7255 1 1 2072 6841
= 7252 2
= 7251 612
refl 7251
law 7259
subst 7258 1430 1432 1588 7260
refl 7252
law 7262
subst 7257 7251 1435 7261 7263
subst 7253 1436 1436 7256 7264
subst 7253 1436 1436 7254 7265
spec 616 1416 1588
subst 7250 7252 1436 7266 7267
+ 1419 618
+ 1419 0
= 7269 7270
refl 7269
law 7272
subst 7271 618 347 5369 7273
= 7247 5373
= 7246 612
spec 3 1416 1588
refl 7246
law 7278
subst 7276 7245 1416 7277 7279
refl 7247
law 7281
subst 7275 7246 1419 7280 7282
subst 7248 7269 7249 7274 7283
subst 7248 7249 1436 7268 7284
+ 1420 5548
+ 7246 421
= 7286 7287
+ 1419 8
+ 7289 5548
+ 7246 11
= 7290 7291
all 7292
+ 7289 602
+ 1416 20
* 347 7295
+ 7296 11
= 7294 7297
all 7298
all 7299
spec 610 1416 1588
spec 7300 1 7301
spec 7293 57 7302
spec 7288 57 7303
subst 7244 7247 1436 7285 7304
+ 1420 0
= 1434 7306
refl 1434
law 7308
subst 7307 57 5327 5427 7309
= 1434 596
refl 1420
law 7312
subst 7311 1420 1420 7313 7309
subst 7242 1434 7243 7310 7314
subst 7242 7243 1436 7305 7315
mp 1437 7241 7316
intro 7317
= 1430 0
+ 1416 5327
= 7320 0
+ 1233 1
* 347 7322
+ 7323 618
= 7324 0
+ 1238 347
= 7326 0
* 347 1289
+ 7328 1
= 7329 0
subst 6419 1432 1432 6281 6281
= 1432 6189
subst 7332 1 1 2072 6281
= 7329 2
= 7328 612
refl 7328
law 7336
subst 7335 1289 1291 1588 7337
refl 7329
law 7339
subst 7334 7328 1431 7338 7340
subst 7330 1432 1432 7333 7341
subst 7330 1432 1432 7331 7342
spec 616 1233 1588
subst 7327 7329 1432 7343 7344
+ 1238 618
+ 1238 0
= 7346 7347
refl 7346
law 7349
subst 7348 618 347 5369 7350
= 7324 5373
= 7323 612
spec 3 1233 1588
refl 7323
law 7355
subst 7353 7322 1233 7354 7356
refl 7324
law 7358
subst 7352 7323 1238 7357 7359
subst 7325 7346 7326 7351 7360
subst 7325 7326 1432 7345 7361
+ 1416 5548
+ 7323 421
= 7363 7364
+ 1238 8
+ 7366 5548
+ 7323 11
= 7367 7368
all 7369
+ 7366 602
+ 1233 20
* 347 7372
+ 7373 11
= 7371 7374
all 7375
all 7376
spec 610 1233 1588
spec 7377 1 7378
spec 7370 57 7379
spec 7365 57 7380
subst 7321 7324 1432 7362 7381
+ 1416 0
= 1430 7383
refl 1430
law 7385
subst 7384 57 5327 5427 7386
= 1430 596
refl 1416
law 7389
subst 7388 1416 1416 7390 7386
subst 7319 1430 7320 7387 7391
subst 7319 7320 1432 7382 7392
mp 1433 7318 7393
intro 7394
= 1426 0
* 347 1422
+ 7397 2577
= 7398 0
= 0 1428
subst 7400 1428 1428 7159 7159
+ 1427 2577
= 7402 7116
refl 7402
law 7404
subst 7403 2577 57 2578 7405
= 7398 5708
= 7397 612
refl 7397
law 7409
subst 7408 1422 1424 1588 7410
refl 7398
law 7412
subst 7407 7397 1427 7411 7413
subst 7399 7402 1428 7406 7414
subst 7399 1428 1428 7401 7415
+ 1253 6361
+ 7397 5
= 7417 7418
+ 1252 8
+ 7420 6361
+ 7397 11
= 7421 7422
all 7423
+ 7420 602
+ 1249 20
* 347 7426
+ 7427 11
= 7425 7428
all 7429
all 7430
spec 610 1249 1588
spec 7431 1279 7432
spec 7424 1 7433
spec 7419 57 7434
subst 7396 7398 1428 7416 7435
= 1426 2069
refl 1426
law 7438
subst 7437 1318 1318 2998 7439
+ 0 1318
= 1426 7441
subst 7442 1253 1253 2245 7439
subst 7396 1426 1426 7440 7443
subst 7396 1426 1428 7436 7444
mp 1429 7395 7445
intro 7446
= 1422 0
* 347 1418
+ 7449 2577
= 7450 0
= 0 1424
subst 7452 1424 1424 7236 7236
+ 1423 2577
= 7454 7193
refl 7454
law 7456
subst 7455 2577 57 2578 7457
= 7450 5708
= 7449 612
refl 7449
law 7461
subst 7460 1418 1420 1588 7462
refl 7450
law 7464
subst 7459 7449 1423 7463 7465
subst 7451 7454 1424 7458 7466
subst 7451 1424 1424 7453 7467
+ 1249 5293
+ 7449 5
= 7469 7470
+ 1248 8
+ 7472 5293
+ 7449 11
= 7473 7474
all 7475
+ 7472 602
+ 1245 20
* 347 7478
+ 7479 11
= 7477 7480
all 7481
all 7482
spec 610 1245 1588
spec 7483 637 7484
spec 7476 1 7485
spec 7471 57 7486
subst 7448 7450 1424 7468 7487
= 1422 2082
refl 1422
law 7490
subst 7489 1279 1279 2983 7491
= 1422 3146
subst 7493 1249 1249 2230 7491
subst 7448 1422 1422 7492 7494
subst 7448 1422 1424 7488 7495
mp 1425 7447 7496
intro 7497
= 1418 0
* 347 1415
+ 7500 2577
= 7501 0
= 0 1420
subst 7503 1420 1420 7313 7313
+ 1419 2577
= 7505 7270
refl 7505
law 7507
subst 7506 2577 57 2578 7508
= 7501 5708
= 7500 612
refl 7500
law 7512
subst 7511 1415 1416 1588 7513
refl 7501
law 7515
subst 7510 7500 1419 7514 7516
subst 7502 7505 1420 7509 7517
subst 7502 1420 1420 7504 7518
+ 1245 5055
+ 7500 5
= 7520 7521
+ 1244 8
+ 7523 5055
+ 7500 11
= 7524 7525
all 7526
+ 7523 602
+ 1239 20
* 347 7529
+ 7530 11
= 7528 7531
all 7532
all 7533
spec 610 1239 1588
spec 7534 57 7535
spec 7527 1 7536
spec 7522 57 7537
subst 7499 7501 1420 7519 7538
= 1418 2093
refl 1418
law 7541
subst 7540 637 637 2968 7542
= 1418 5409
subst 7544 1245 1245 2215 7542
subst 7499 1418 1418 7543 7545
subst 7499 1418 1420 7539 7546
mp 1421 7498 7547
intro 7548
= 1415 0
+ 1239 5327
= 7551 0
+ 7323 2577
= 7553 0
= 0 1416
subst 7555 1416 1416 7390 7390
+ 1238 2577
= 7557 7347
refl 7557
law 7559
subst 7558 2577 57 2578 7560
= 7553 5708
refl 7553
law 7563
subst 7562 7323 1238 7357 7564
subst 7554 7557 1416 7561 7565
subst 7554 1416 1416 7556 7566
+ 1239 5548
+ 7323 5
= 7568 7569
spec 7370 1 7379
spec 7570 57 7571
subst 7552 7553 1416 7567 7572
= 1415 2104
refl 1415
law 7575
subst 7574 57 5327 5427 7576
= 1415 596
subst 7578 1239 1239 2200 7576
subst 7550 1415 7551 7577 7579
subst 7550 7551 1416 7573 7580
mp 1417 7549 7581
intro 7582
= 1412 0
+ 1408 5327
= 7585 0
+ 5508 2577
= 7587 0
= 0 1413
subst 7589 1413 1413 3013 3013
+ 1407 2577
= 7591 5532
refl 7591
law 7593
subst 7592 2577 57 2578 7594
= 7587 5708
refl 7587
law 7597
subst 7596 5508 1407 5542 7598
subst 7588 7591 1413 7595 7599
subst 7588 1413 1413 7590 7600
+ 1408 5548
+ 5508 5
= 7602 7603
spec 5556 1 5565
spec 7604 57 7605
subst 7586 7587 1413 7601 7606
subst 2936 57 5327 5427 2938
= 1412 596
subst 7609 1408 1408 5618 2938
subst 7584 1412 7585 7608 7610
subst 7584 7585 1413 7607 7611
mp 1414 7583 7612
intro 7613
= 1410 0
* 347 1402
+ 7616 2142
= 7617 0
+ 1404 620
= 7619 0
= 1406 5721
refl 1406
law 7622
subst 7621 620 620 2155 7623
= 7619 6540
spec 3 1404 1588
subst 5758 1405 1404 7626 5728
refl 7619
law 7628
subst 7625 1404 1405 7627 7629
subst 7620 1406 1406 7624 7630
subst 7620 1406 1408 1588 7631
+ 1404 2142
= 7633 5635
refl 7633
law 7635
subst 7634 2142 620 2143 7636
+ 0 2142
= 7617 7638
= 7616 612
refl 7616
law 7641
subst 7640 1402 1313 1588 7642
refl 7617
law 7644
subst 7639 7616 1404 7643 7645
subst 7618 7633 7619 7637 7646
subst 7618 7619 1408 7632 7647
* 620 6361
+ 7616 1798
= 7649 7650
spec 6984 1279 6985
spec 7651 57 7652
subst 7615 7617 1408 7648 7653
subst 2942 1318 1318 2998 3003
subst 7615 1410 1408 7654 7655
mp 1411 7614 7656
intro 7657
= 1406 0
+ 5613 5271
= 7660 0
+ 1407 5271
= 7662 5532
refl 7662
law 7664
subst 7663 5271 1 5278 7665
= 7660 5282
refl 7660
law 7668
subst 7667 5613 1407 5626 7669
subst 7661 7662 1408 7666 7670
subst 7661 1408 1408 5619 7671
+ 1405 5055
+ 5613 5
= 7673 7674
+ 5654 5055
+ 5613 11
= 7676 7677
all 7678
spec 5665 57 5666
spec 7679 1 7680
spec 7675 1 7681
subst 7659 7660 1408 7672 7682
= 1406 6540
subst 7684 1405 1405 5728 7623
subst 7659 1406 1406 7624 7685
subst 7659 1406 1408 7683 7686
mp 1409 7658 7687
intro 7688
= 1402 0
* 347 1398
+ 7691 2142
= 7692 0
+ 1301 620
= 7694 0
= 1400 5444
refl 1400
law 7697
subst 7696 620 620 2155 7698
= 7694 6540
refl 7694
law 7701
subst 7700 1301 1302 5452 7702
subst 7695 1400 1400 7699 7703
subst 7695 1400 1313 1588 7704
+ 1301 2142
= 7706 5235
refl 7706
law 7708
subst 7707 2142 620 2143 7709
= 7692 7638
= 7691 612
refl 7691
law 7713
subst 7712 1398 1274 1588 7714
refl 7692
law 7716
subst 7711 7691 1301 7715 7717
subst 7693 7706 7694 7710 7718
subst 7693 7694 1313 7705 7719
* 620 5293
+ 7691 1798
= 7721 7722
spec 6984 637 6985
spec 7723 57 7724
subst 7690 7692 1313 7720 7725
subst 2951 1279 1279 2983 2988
subst 7690 1402 1313 7726 7727
mp 1403 7689 7728
intro 7729
= 1400 0
+ 6355 5271
= 7732 0
= 0 1313
refl 1313
law 7735
subst 7734 1313 1313 7736 7736
+ 1312 5271
= 7738 6361
refl 7738
law 7740
subst 7739 5271 1 5278 7741
= 7732 5282
refl 7732
law 7744
subst 7743 6355 1312 6370 7745
subst 7733 7738 1313 7742 7746
subst 7733 1313 1313 7737 7747
spec 6378 1 6393
subst 7731 7732 1313 7748 7749
= 1400 6540
subst 7751 1302 1302 5258 7698
subst 7731 1400 1400 7699 7752
subst 7731 1400 1313 7750 7753
mp 1401 7730 7754
intro 7755
= 1398 0
* 347 2142
+ 7758 2142
= 7759 0
+ 633 620
= 7761 0
= 1396 2124
refl 1396
law 7764
subst 7763 620 620 2155 7765
= 7761 6540
spec 3 633 1588
subst 3972 634 633 7768 2170
refl 7761
law 7770
subst 7767 633 634 7769 7771
subst 7762 1396 1396 7766 7772
subst 7762 1396 1274 1588 7773
+ 633 2142
= 7775 5339
refl 7775
law 7777
subst 7776 2142 620 2143 7778
= 7759 7638
= 7758 612
refl 7758
law 7782
subst 7781 2142 620 2143 7783
refl 7759
law 7785
subst 7780 7758 633 7784 7786
subst 7760 7775 7761 7779 7787
subst 7760 7761 1274 7774 7788
* 620 5055
+ 7758 1798
= 7790 7791
spec 6984 57 6985
spec 7792 57 7793
subst 7757 7759 1274 7789 7794
subst 2960 637 637 2968 2973
subst 7757 1398 1274 7795 7796
mp 1399 7756 7797
intro 7798
= 1396 0
* 347 636
+ 7801 5271
= 7802 0
subst 4783 1274 1274 4731 4731
+ 1273 5271
= 7805 5293
refl 7805
law 7807
subst 7806 5271 1 5278 7808
= 7802 5282
= 7801 612
refl 7801
law 7812
subst 7811 636 637 1588 7813
refl 7802
law 7815
subst 7810 7801 1273 7814 7816
subst 7803 7805 1274 7809 7817
subst 7803 1274 1274 7804 7818
+ 634 5055
+ 7801 5
= 7820 7821
+ 5239 5055
+ 7801 11
= 7823 7824
all 7825
spec 5250 57 5251
spec 7826 1 7827
spec 7822 1 7828
subst 7800 7802 1274 7819 7829
= 1396 6540
subst 7831 634 634 2170 7765
subst 7800 1396 1396 7766 7832
subst 7800 1396 1274 7830 7833
mp 1397 7799 7834
intro 7835
imp 1365 388
all 7837
all 7838
imp 7839 1383
imp 7840 95
imp 7841 95
imp 363 7842
imp 7843 95
imp 7844 95
all 7845
imp 7846 95
imp 7847 95
all 7848
imp 7849 95
spec 62 0 1588
* 118 133
s 7852
+ 7853 0
= 7854 1369
imp 7855 95
all 7856
imp 7857 95
+ 1374 7852
= 20 7859
imp 7860 95
all 7861
imp 7862 95
imp 7863 95
imp 7858 7864
imp 7865 95
imp 7866 95
imp 7839 7867
imp 7868 95
imp 7869 95
imp 363 7870
imp 7871 95
imp 7872 95
all 7873
imp 7874 95
imp 7875 95
all 7876
imp 7877 95
imp 416 7878
spec 1105 0 1588
spec 1104 1 7880
spec 7879 57 7881
spec 675 0 1588
mp 675 7882 7883
subst 7850 61 0 7851 7884
gen 7885
mp 1395 7836 7886
intro 7887
* 347 1358
* 57 57
+ 7889 7890
= 7891 0
subst 2340 1235 1236 5125 2367
subst 2330 1264 1264 2339 7893
subst 2330 1264 1265 1588 7894
+ 1235 7890
= 7896 5130
spec 59 57 1588
refl 7896
law 7899
subst 7897 7890 57 7898 7900
+ 0 7890
= 7891 7902
= 7889 612
refl 7889
law 7905
subst 7904 1358 1230 1588 7906
refl 7891
law 7908
subst 7903 7889 1235 7907 7909
subst 7892 7896 1265 7901 7910
subst 7892 1265 1265 7895 7911
* 57 5130
+ 7889 61
= 7913 7914
* 57 624
* 347 349
+ 7917 61
= 7916 7918
all 7919
spec 630 57 1588
spec 7920 1230 7921
spec 7915 57 7922
subst 2585 7891 1265 7912 7923
subst 2588 1265 1265 2367 2590
subst 2585 1360 1265 7924 7925
mp 1361 7888 7926
intro 7927
= 1358 0
* 347 1356
* 57 1
+ 7930 7931
= 7932 0
+ 1229 7931
= 7934 5084
spec 52 57 1588
refl 7934
law 7937
subst 7935 7931 1 7936 7938
+ 0 7931
= 7932 7940
= 7930 612
refl 7930
law 7943
subst 7942 1356 634 1588 7944
refl 7932
law 7946
subst 7941 7930 1229 7945 7947
subst 7933 7934 1230 7939 7948
subst 7933 1230 1230 5082 7949
* 57 5084
+ 7930 61
= 7951 7952
spec 7920 634 7921
spec 7953 1 7954
subst 7929 7932 1230 7950 7955
= 1358 61
refl 1358
law 7958
subst 7957 1230 1230 2352 7959
subst 7929 1358 1230 7956 7960
mp 1359 7928 7961
intro 7962
= 1356 0
* 347 1354
+ 7965 7931
= 7966 0
subst 2129 633 634 7769 2170
subst 2121 2122 2122 2128 7968
subst 2121 2122 634 2123 7969
+ 633 7931
= 7971 5339
refl 7971
law 7973
subst 7972 7931 1 7936 7974
= 7966 7940
= 7965 612
refl 7965
law 7978
subst 7977 1354 620 1588 7979
refl 7966
law 7981
subst 7976 7965 633 7980 7982
subst 7967 7971 634 7975 7983
subst 7967 634 634 7970 7984
* 57 5339
+ 7965 61
= 7986 7987
spec 7920 620 7921
spec 7988 1 7989
subst 7964 7966 634 7985 7990
= 1356 61
refl 1356
law 7993
subst 7992 634 634 2170 7994
subst 7964 1356 634 7991 7995
mp 1357 7963 7996
intro 7997
* 347 7890
+ 7999 7931
= 8000 0
spec 3 619 1588
subst 2403 620 619 8002 2155
subst 2140 619 620 8003 2155
subst 2132 2133 2133 2139 8004
subst 2132 2133 620 2134 8005
+ 619 7931
= 8007 5055
refl 8007
law 8009
subst 8008 7931 1 7936 8010
= 8000 7940
= 7999 612
refl 7999
law 8014
subst 8013 7890 57 7898 8015
refl 8000
law 8017
subst 8012 7999 619 8016 8018
subst 8001 8007 620 8011 8019
subst 8001 620 620 8006 8020
* 57 5055
+ 7999 61
= 8022 8023
spec 7920 57 7921
spec 8024 1 8025
subst 4413 8000 620 8021 8026
subst 4414 620 620 2155 4416
subst 4413 1354 620 8027 8028
mp 1355 7998 8029
intro 8030
* 347 1336
* 1265 57
+ 8032 8033
= 8034 0
+ 1348 1265
= 8036 0
+ 1349 0
= 1350 8038
refl 1350
law 8040
subst 8039 1265 1265 2367 8041
+ 0 1265
= 8036 8043
= 0 1349
spec 3 1348 1588
refl 1349
law 8047
subst 8045 1349 1348 8046 8048
refl 8036
law 8050
subst 8044 1348 1349 8049 8051
subst 8037 1350 1350 8042 8052
subst 8037 1350 1260 1588 8053
+ 1348 8033
+ 1348 0
= 8055 8056
spec 59 1265 1588
refl 8055
law 8059
subst 8057 8033 1265 8058 8060
+ 0 8033
= 8034 8062
= 8032 612
refl 8032
law 8065
subst 8064 1336 1338 1588 8066
refl 8034
law 8068
subst 8063 8032 1348 8067 8069
subst 8035 8055 8036 8061 8070
subst 8035 8036 1260 8054 8071
* 1265 5130
+ 8032 2426
= 8073 8074
* 1265 624
* 1265 8
* 347 8077
+ 8078 2426
= 8076 8079
all 8080
spec 630 1265 1588
spec 8081 1230 8082
spec 8075 57 8083
subst 2425 8034 1260 8072 8084
subst 2427 1265 1265 2367 2429
subst 2425 1352 1260 8085 8086
mp 1353 8031 8087
intro 8088
= 1350 0
* 347 1346
+ 8091 2577
= 8092 0
subst 2055 1260 1260 2260 2260
+ 1256 2577
+ 1256 0
= 8095 8096
refl 8095
law 8098
subst 8097 2577 57 2578 8099
= 8092 5708
= 8091 612
refl 8091
law 8103
subst 8102 1346 1253 1588 8104
refl 8092
law 8106
subst 8101 8091 1256 8105 8107
subst 8093 8095 1260 8100 8108
subst 8093 1260 1260 8094 8109
+ 1349 5130
+ 8091 5
= 8111 8112
+ 1348 8
+ 8114 5130
+ 8091 11
= 8115 8116
all 8117
+ 8114 602
+ 1338 20
* 347 8120
+ 8121 11
= 8119 8122
all 8123
all 8124
spec 610 1338 1588
spec 8125 1230 8126
spec 8118 1 8127
spec 8113 57 8128
subst 8090 8092 1260 8110 8129
= 1350 8043
subst 8131 1349 1349 8048 8041
subst 8090 1350 1350 8042 8132
subst 8090 1350 1260 8130 8133
mp 1351 8089 8134
intro 8135
= 1346 0
* 347 1344
+ 8138 5271
= 8139 0
= 0 1253
subst 8141 1253 1253 2245 2245
+ 1252 5271
+ 1252 0
= 8143 8144
refl 8143
law 8146
subst 8145 5271 1 5278 8147
= 8139 5282
= 8138 612
refl 8138
law 8151
subst 8150 1344 1249 1588 8152
refl 8139
law 8154
subst 8149 8138 1252 8153 8155
subst 8140 8143 1253 8148 8156
subst 8140 1253 1253 8142 8157
+ 1338 5084
+ 8138 5
= 8159 8160
+ 1337 8
+ 8162 5084
+ 8138 11
= 8163 8164
all 8165
+ 8162 602
+ 1334 20
* 347 8168
+ 8169 11
= 8167 8170
all 8171
all 8172
spec 610 1334 1588
spec 8173 634 8174
spec 8166 1 8175
spec 8161 1 8176
subst 8137 8139 1253 8158 8177
+ 1338 0
= 1346 8179
refl 1346
law 8181
subst 8180 1230 1230 2352 8182
+ 0 1230
= 1346 8184
refl 1338
law 8186
subst 8185 1338 1338 8187 8182
subst 8137 1346 1346 8183 8188
subst 8137 1346 1253 8178 8189
mp 1347 8136 8190
intro 8191
= 1344 0
* 347 1342
+ 8194 5271
= 8195 0
= 0 1249
subst 8197 1249 1249 2230 2230
+ 1248 5271
+ 1248 0
= 8199 8200
refl 8199
law 8202
subst 8201 5271 1 5278 8203
= 8195 5282
= 8194 612
refl 8194
law 8207
subst 8206 1342 1245 1588 8208
refl 8195
law 8210
subst 8205 8194 1248 8209 8211
subst 8196 8199 1249 8204 8212
subst 8196 1249 1249 8198 8213
+ 1334 5339
+ 8194 5
= 8215 8216
+ 1333 8
+ 8218 5339
+ 8194 11
= 8219 8220
all 8221
+ 8218 602
+ 1330 20
* 347 8224
+ 8225 11
= 8223 8226
all 8227
all 8228
spec 610 1330 1588
spec 8229 620 8230
spec 8222 1 8231
spec 8217 1 8232
subst 8193 8195 1249 8214 8233
+ 1334 0
= 1344 8235
refl 1344
law 8237
subst 8236 634 634 2170 8238
+ 0 634
= 1344 8240
refl 1334
law 8242
subst 8241 1334 1334 8243 8238
subst 8193 1344 1344 8239 8244
subst 8193 1344 1249 8234 8245
mp 1345 8192 8246
intro 8247
= 1342 0
* 347 1340
+ 8250 5271
= 8251 0
= 0 1245
subst 8253 1245 1245 2215 2215
+ 1244 5271
+ 1244 0
= 8255 8256
refl 8255
law 8258
subst 8257 5271 1 5278 8259
= 8251 5282
= 8250 612
refl 8250
law 8263
subst 8262 1340 1239 1588 8264
refl 8251
law 8266
subst 8261 8250 1244 8265 8267
subst 8252 8255 1245 8260 8268
subst 8252 1245 1245 8254 8269
+ 1330 5055
+ 8250 5
= 8271 8272
+ 1329 8
+ 8274 5055
+ 8250 11
= 8275 8276
all 8277
+ 8274 602
+ 1265 20
* 347 8280
+ 8281 11
= 8279 8282
all 8283
all 8284
spec 610 1265 1588
spec 8285 57 8286
spec 8278 1 8287
spec 8273 1 8288
subst 8249 8251 1245 8270 8289
+ 1330 0
= 1342 8291
refl 1342
law 8293
subst 8292 620 620 2155 8294
= 1342 6540
refl 1330
law 8297
subst 8296 1330 1330 8298 8294
subst 8249 1342 1342 8295 8299
subst 8249 1342 1245 8290 8300
mp 1343 8248 8301
intro 8302
= 1340 0
+ 1265 5327
= 8305 0
* 347 2344
+ 8307 618
= 8308 0
+ 1235 347
= 8310 0
* 347 1232
+ 8312 1
= 8313 0
= 0 1239
subst 8315 1239 1239 2200 2200
= 1239 7347
subst 8317 1 1 2072 2200
= 8313 2
= 8312 612
refl 8312
law 8321
subst 8320 1232 1233 1588 8322
refl 8313
law 8324
subst 8319 8312 1238 8323 8325
subst 8314 1239 1239 8318 8326
subst 8314 1239 1239 8316 8327
spec 616 1230 1588
subst 8311 8313 1239 8328 8329
+ 1235 618
= 8331 5130
refl 8331
law 8333
subst 8332 618 347 5369 8334
= 8308 5373
= 8307 612
refl 8307
law 8338
subst 8337 2344 1230 2345 8339
refl 8308
law 8341
subst 8336 8307 1235 8340 8342
subst 8309 8331 8310 8335 8343
subst 8309 8310 1239 8330 8344
+ 1265 5548
+ 8307 421
= 8346 8347
+ 1235 8
+ 8349 5548
+ 8307 11
= 8350 8351
all 8352
+ 8349 602
+ 1230 20
* 347 8355
+ 8356 11
= 8354 8357
all 8358
all 8359
spec 610 1230 1588
spec 8360 1 8361
spec 8353 57 8362
spec 8348 57 8363
subst 8306 8308 1239 8345 8364
+ 1265 0
= 1340 8366
refl 1340
law 8368
subst 8367 57 5327 5427 8369
= 1340 596
subst 8371 1265 1265 2367 8369
subst 8304 1340 8305 8370 8372
subst 8304 8305 1239 8365 8373
mp 1341 8303 8374
intro 8375
= 1336 0
* 347 1332
* 1265 1
+ 8378 8379
= 8380 0
= 1338 0
+ 1338 1
spec 3 1338 1588
= 8383 8179
refl 8383
law 8386
subst 8385 1 1 2072 8387
= 1338 2
= 0 1338
spec 3 1337 1588
subst 8390 1338 1337 8391 8187
subst 8389 1337 1338 8392 8187
subst 8382 8383 8383 8388 8393
subst 8382 8383 1338 8384 8394
+ 1337 8379
+ 1337 0
= 8396 8397
spec 52 1265 1588
refl 8396
law 8400
subst 8398 8379 1 8399 8401
+ 0 8379
= 8380 8403
= 8378 612
refl 8378
law 8406
subst 8405 1332 1334 1588 8407
refl 8380
law 8409
subst 8404 8378 1337 8408 8410
subst 8381 8396 1338 8402 8411
subst 8381 1338 1338 8395 8412
* 1265 5084
+ 8378 2426
= 8414 8415
spec 8081 634 8082
spec 8416 1 8417
subst 8377 8380 1338 8413 8418
= 1336 2426
refl 1336
law 8421
subst 8420 1230 1230 2352 8422
subst 8377 1336 1338 8419 8423
mp 1339 8376 8424
intro 8425
= 1332 0
* 347 1328
+ 8428 8379
= 8429 0
= 1334 0
+ 1334 1
spec 3 1334 1588
= 8432 8235
refl 8432
law 8435
subst 8434 1 1 2072 8436
= 1334 2
= 0 1334
spec 3 1333 1588
subst 8439 1334 1333 8440 8243
subst 8438 1333 1334 8441 8243
subst 8431 8432 8432 8437 8442
subst 8431 8432 1334 8433 8443
+ 1333 8379
+ 1333 0
= 8445 8446
refl 8445
law 8448
subst 8447 8379 1 8399 8449
= 8429 8403
= 8428 612
refl 8428
law 8453
subst 8452 1328 1330 1588 8454
refl 8429
law 8456
subst 8451 8428 1333 8455 8457
subst 8430 8445 1334 8450 8458
subst 8430 1334 1334 8444 8459
* 1265 5339
+ 8428 2426
= 8461 8462
spec 8081 620 8082
spec 8463 1 8464
subst 8427 8429 1334 8460 8465
= 1332 2426
refl 1332
law 8468
subst 8467 634 634 2170 8469
subst 8427 1332 1334 8466 8470
mp 1335 8426 8471
intro 8472
= 1328 0
* 347 8033
+ 8475 8379
= 8476 0
= 1330 0
+ 1330 1
spec 3 1330 1588
= 8479 8291
refl 8479
law 8482
subst 8481 1 1 2072 8483
= 1330 2
= 0 1330
spec 3 1329 1588
subst 8486 1330 1329 8487 8298
subst 8485 1329 1330 8488 8298
subst 8478 8479 8479 8484 8489
subst 8478 8479 1330 8480 8490
+ 1329 8379
+ 1329 0
= 8492 8493
refl 8492
law 8495
subst 8494 8379 1 8399 8496
= 8476 8403
= 8475 612
refl 8475
law 8500
subst 8499 8033 1265 8058 8501
refl 8476
law 8503
subst 8498 8475 1329 8502 8504
subst 8477 8492 1330 8497 8505
subst 8477 1330 1330 8491 8506
* 1265 5055
+ 8475 2426
= 8508 8509
spec 8081 57 8082
spec 8510 1 8511
subst 8474 8476 1330 8507 8512
= 1328 2426
refl 1328
law 8515
subst 8514 620 620 2155 8516
subst 8474 1328 1330 8513 8517
mp 1331 8473 8518
intro 8519
= 1326 0
= 3819 0
spec 597 1236 1588
subst 8522 1264 1265 1588 8523
= 1326 199
subst 8525 1324 1236 1588 2333
subst 8521 3819 1265 8524 8526
mp 1327 8520 8527
intro 8528
= 1324 0
s 1318
= 8531 0
spec 597 1318 1588
subst 8532 1322 1236 1588 8533
= 1324 199
refl 1324
law 8536
subst 8535 1320 1318 1588 8537
subst 8530 8531 1236 8534 8538
mp 1325 8529 8539
intro 8540
= 1322 0
+ 1318 5327
= 8543 0
+ 1279 1
* 347 8545
+ 8546 618
= 8547 0
+ 1312 347
= 8549 0
* 347 1283
+ 8551 1
= 8552 0
subst 4018 1236 1236 2888 2888
= 1236 5130
subst 8555 1 1 2072 2888
= 8552 2
= 8551 612
refl 8551
law 8559
subst 8558 1283 1230 1588 8560
refl 8552
law 8562
subst 8557 8551 1235 8561 8563
subst 8553 1236 1236 8556 8564
subst 8553 1236 1236 8554 8565
spec 616 1279 1588
subst 8550 8552 1236 8566 8567
+ 1312 618
= 8569 6361
refl 8569
law 8571
subst 8570 618 347 5369 8572
= 8547 5373
= 8546 612
spec 3 1279 1588
refl 8546
law 8577
subst 8575 8545 1279 8576 8578
refl 8547
law 8580
subst 8574 8546 1312 8579 8581
subst 8548 8569 8549 8573 8582
subst 8548 8549 1236 8568 8583
+ 1318 5548
+ 8546 421
= 8585 8586
+ 1312 8
+ 8588 5548
+ 8546 11
= 8589 8590
all 8591
+ 8588 602
+ 1279 20
* 347 8594
+ 8595 11
= 8593 8596
all 8597
all 8598
spec 610 1279 1588
spec 8599 1 8600
spec 8592 57 8601
spec 8587 57 8602
subst 8544 8547 1236 8584 8603
+ 1318 0
= 1322 8605
refl 1322
law 8607
subst 8606 57 5327 5427 8608
= 1322 596
subst 8610 1318 1318 2998 8608
subst 8542 1322 8543 8609 8611
subst 8542 8543 1236 8604 8612
mp 1323 8541 8613
intro 8614
= 1320 0
s 1313
= 8617 0
spec 597 1313 1588
subst 8618 1317 1318 1588 8619
= 1320 199
refl 1320
law 8622
subst 8621 1315 1313 1588 8623
subst 8616 8617 1318 8620 8624
mp 1321 8615 8625
intro 8626
= 1317 0
+ 1313 5327
= 8629 0
+ 8546 2577
= 8631 0
= 8631 5708
refl 8631
law 8634
subst 8633 8546 1312 8579 8635
subst 8632 6360 1318 6365 8636
subst 8632 1318 1318 6359 8637
+ 1313 5548
+ 8546 5
= 8639 8640
spec 8592 1 8601
spec 8641 57 8642
subst 8630 8631 1318 8638 8643
subst 2945 57 5327 5427 2947
= 1317 596
subst 8646 1313 1313 7736 2947
subst 8628 1317 8629 8645 8647
subst 8628 8629 1318 8644 8648
mp 1319 8627 8649
intro 8650
= 1315 0
s 1307
= 8653 0
spec 597 1307 1588
subst 8654 1311 1313 1588 8655
= 1315 199
refl 1315
law 8658
subst 8657 1309 1307 1588 8659
subst 8652 8653 1313 8656 8660
mp 1316 8651 8661
intro 8662
= 1311 0
+ 1307 5327
= 8665 0
* 347 4723
+ 8667 618
= 8668 0
+ 1301 347
= 8670 0
+ 6355 1
= 8672 0
= 1313 6361
subst 8674 1 1 2072 7736
= 8672 2
refl 8672
law 8677
subst 8676 6355 1312 6370 8678
subst 8673 1313 1313 8675 8679
subst 8673 1313 1313 7737 8680
spec 616 1274 1588
subst 8671 8672 1313 8681 8682
+ 1301 618
= 8684 5235
refl 8684
law 8686
subst 8685 618 347 5369 8687
= 8668 5373
= 8667 612
refl 8667
law 8691
subst 8690 4723 1274 4724 8692
refl 8668
law 8694
subst 8689 8667 1301 8693 8695
subst 8669 8684 8670 8688 8696
subst 8669 8670 1313 8683 8697
+ 1307 5548
+ 8667 421
= 8699 8700
+ 6379 5548
+ 8667 11
= 8702 8703
all 8704
spec 6390 1 6391
spec 8705 57 8706
spec 8701 57 8707
subst 8666 8668 1313 8698 8708
+ 1307 0
= 1311 8710
refl 1311
law 8712
subst 8711 57 5327 5427 8713
= 1311 596
refl 1307
law 8716
subst 8715 1307 1307 8717 8713
subst 8664 1311 8665 8714 8718
subst 8664 8665 1313 8709 8719
mp 1314 8663 8720
intro 8721
= 1309 0
s 1302
= 8724 0
spec 597 1302 1588
subst 8725 1306 1307 1588 8726
= 1309 199
refl 1309
law 8729
subst 8728 1304 1302 1588 8730
subst 8723 8724 1307 8727 8731
mp 1310 8722 8732
intro 8733
= 1306 0
+ 1302 5327
= 8736 0
+ 8667 2577
= 8738 0
= 0 1307
subst 8740 1307 1307 8717 8717
+ 1301 2577
= 8742 5235
refl 8742
law 8744
subst 8743 2577 57 2578 8745
= 8738 5708
refl 8738
law 8748
subst 8747 8667 1301 8693 8749
subst 8739 8742 1307 8746 8750
subst 8739 1307 1307 8741 8751
+ 1302 5548
+ 8667 5
= 8753 8754
spec 8705 1 8706
spec 8755 57 8756
subst 8737 8738 1307 8752 8757
= 1306 5444
refl 1306
law 8760
subst 8759 57 5327 5427 8761
= 1306 596
subst 8763 1302 1302 5258 8761
subst 8735 1306 8736 8762 8764
subst 8735 8736 1307 8758 8765
mp 1308 8734 8766
intro 8767
= 1304 0
s 1296
= 8770 0
spec 597 1296 1588
subst 8771 1300 1302 1588 8772
= 1304 199
refl 1304
law 8775
subst 8774 1298 1296 1588 8776
subst 8769 8770 1302 8773 8777
mp 1305 8768 8778
intro 8779
= 1300 0
+ 1296 5327
= 8782 0
+ 1268 1
* 347 8784
+ 8785 618
= 8786 0
+ 1290 347
= 8788 0
+ 6496 1
= 8790 0
= 1302 5235
subst 8792 1 1 2072 5258
= 8790 2
refl 8790
law 8795
subst 8794 6496 1301 6509 8796
subst 8791 1302 1302 8793 8797
subst 8791 1302 1302 6499 8798
spec 616 1268 1588
subst 8789 8790 1302 8799 8800
+ 1290 618
= 8802 6926
refl 8802
law 8804
subst 8803 618 347 5369 8805
= 8786 5373
= 8785 612
spec 3 1268 1588
refl 8785
law 8810
subst 8808 8784 1268 8809 8811
refl 8786
law 8813
subst 8807 8785 1290 8812 8814
subst 8787 8802 8788 8806 8815
subst 8787 8788 1302 8801 8816
+ 1296 5548
+ 8785 421
= 8818 8819
+ 6518 5548
+ 8785 11
= 8821 8822
all 8823
spec 6529 1 6530
spec 8824 57 8825
spec 8820 57 8826
subst 8783 8786 1302 8817 8827
+ 1296 0
= 1300 8829
refl 1300
law 8831
subst 8830 57 5327 5427 8832
= 1300 596
refl 1296
law 8835
subst 8834 1296 1296 8836 8832
subst 8781 1300 8782 8833 8837
subst 8781 8782 1302 8828 8838
mp 1303 8780 8839
intro 8840
= 1298 0
s 1291
= 8843 0
spec 597 1291 1588
subst 8844 1295 1296 1588 8845
= 1298 199
refl 1298
law 8848
subst 8847 1293 1291 1588 8849
subst 8842 8843 1296 8846 8850
mp 1299 8841 8851
intro 8852
= 1295 0
+ 1291 5327
= 8855 0
+ 8785 2577
= 8857 0
= 0 1296
subst 8859 1296 1296 8836 8836
+ 1290 2577
= 8861 6926
refl 8861
law 8863
subst 8862 2577 57 2578 8864
= 8857 5708
refl 8857
law 8867
subst 8866 8785 1290 8812 8868
subst 8858 8861 1296 8865 8869
subst 8858 1296 1296 8860 8870
+ 1291 5548
+ 8785 5
= 8872 8873
spec 8824 1 8825
spec 8874 57 8875
subst 8856 8857 1296 8871 8876
= 1295 6535
refl 1295
law 8879
subst 8878 57 5327 5427 8880
= 1295 596
subst 8882 1291 1291 6543 8880
subst 8854 1295 8855 8881 8883
subst 8854 8855 1296 8877 8884
mp 1297 8853 8885
intro 8886
= 1293 0
s 1233
= 8889 0
spec 597 1233 1588
subst 8890 1289 1291 1588 8891
= 1293 199
refl 1293
law 8894
subst 8893 1287 1233 1588 8895
subst 8888 8889 1291 8892 8896
mp 1294 8887 8897
intro 8898
= 1289 0
+ 1233 5327
= 8901 0
* 347 2122
+ 8903 618
= 8904 0
+ 1229 347
= 8906 0
* 347 1267
+ 8908 1
= 8909 0
subst 6919 1291 1291 6543 6543
= 1291 6926
subst 8912 1 1 2072 6543
= 8909 2
= 8908 612
refl 8908
law 8916
subst 8915 1267 1268 1588 8917
refl 8909
law 8919
subst 8914 8908 1290 8918 8920
subst 8910 1291 1291 8913 8921
subst 8910 1291 1291 8911 8922
spec 616 634 1588
subst 8907 8909 1291 8923 8924
+ 1229 618
= 8926 5084
refl 8926
law 8928
subst 8927 618 347 5369 8929
= 8904 5373
= 8903 612
refl 8903
law 8933
subst 8932 2122 634 2123 8934
refl 8904
law 8936
subst 8931 8903 1229 8935 8937
subst 8905 8926 8906 8930 8938
subst 8905 8906 1291 8925 8939
+ 1233 5548
+ 8903 421
= 8941 8942
+ 1229 8
+ 8944 5548
+ 8903 11
= 8945 8946
all 8947
+ 8944 602
+ 634 20
* 347 8950
+ 8951 11
= 8949 8952
all 8953
all 8954
spec 610 634 1588
spec 8955 1 8956
spec 8948 57 8957
spec 8943 57 8958
subst 8902 8904 1291 8940 8959
+ 1233 0
= 1289 8961
refl 1289
law 8963
subst 8962 57 5327 5427 8964
= 1289 596
subst 8966 1233 1233 2185 8964
subst 8900 1289 8901 8965 8967
subst 8900 8901 1291 8960 8968
mp 1292 8899 8969
intro 8970
= 1287 0
= 4037 0
spec 597 1230 1588
subst 8973 1232 1233 1588 8974
= 1287 199
refl 1287
law 8977
subst 8976 1285 1230 1588 8978
subst 8972 4037 1233 8975 8979
mp 1288 8971 8980
intro 8981
= 1285 0
s 1279
= 8984 0
spec 597 1279 1588
subst 8985 1283 1230 1588 8986
= 1285 199
refl 1285
law 8989
subst 8988 1281 1279 1588 8990
subst 8983 8984 1230 8987 8991
mp 1286 8982 8992
intro 8993
= 1283 0
+ 1279 5327
= 8996 0
+ 637 1
* 347 8998
+ 8999 618
= 9000 0
+ 1273 347
= 9002 0
* 347 641
+ 9004 1
= 9005 0
= 1230 5084
subst 9007 1 1 2072 2352
= 9005 2
= 9004 612
refl 9004
law 9011
subst 9010 641 634 1588 9012
refl 9005
law 9014
subst 9009 9004 1229 9013 9015
subst 9006 1230 1230 9008 9016
subst 9006 1230 1230 5274 9017
spec 616 637 1588
subst 9003 9005 1230 9018 9019
+ 1273 618
= 9021 5293
refl 9021
law 9023
subst 9022 618 347 5369 9024
= 9000 5373
= 8999 612
spec 3 637 1588
refl 8999
law 9029
subst 9027 8998 637 9028 9030
refl 9000
law 9032
subst 9026 8999 1273 9031 9033
subst 9001 9021 9002 9025 9034
subst 9001 9002 1230 9020 9035
+ 1279 5548
+ 8999 421
= 9037 9038
+ 1273 8
+ 9040 5548
+ 8999 11
= 9041 9042
all 9043
+ 9040 602
+ 637 20
* 347 9046
+ 9047 11
= 9045 9048
all 9049
all 9050
spec 610 637 1588
spec 9051 1 9052
spec 9044 57 9053
spec 9039 57 9054
subst 8997 9000 1230 9036 9055
+ 1279 0
= 1283 9057
refl 1283
law 9059
subst 9058 57 5327 5427 9060
= 1283 596
subst 9062 1279 1279 2983 9060
subst 8995 1283 8996 9061 9063
subst 8995 8996 1230 9056 9064
mp 1284 8994 9065
intro 9066
= 1281 0
= 4743 0
spec 597 1274 1588
subst 9069 1278 1279 1588 9070
= 1281 199
refl 1281
law 9073
subst 9072 1276 1274 1588 9074
subst 9068 4743 1279 9071 9075
mp 1282 9067 9076
intro 9077
= 1278 0
+ 1274 5327
= 9080 0
+ 8999 2577
= 9082 0
= 0 1279
subst 9084 1279 1279 2983 2983
+ 1273 2577
= 9086 5293
refl 9086
law 9088
subst 9087 2577 57 2578 9089
= 9082 5708
refl 9082
law 9092
subst 9091 8999 1273 9031 9093
subst 9083 9086 1279 9090 9094
subst 9083 1279 1279 9085 9095
+ 1274 5548
+ 8999 5
= 9097 9098
spec 9044 1 9053
spec 9099 57 9100
subst 9081 9082 1279 9096 9101
subst 2954 57 5327 5427 2956
= 1278 596
subst 9104 1274 1274 4731 2956
subst 9079 1278 9080 9103 9105
subst 9079 9080 1279 9102 9106
mp 1280 9078 9107
intro 9108
= 1276 0
= 1276 199
subst 9111 1270 1268 1588 4721
subst 9110 3694 1274 4786 9112
mp 1277 9109 9113
intro 9114
= 1272 0
+ 1268 5327
= 9117 0
* 347 2133
+ 9119 618
= 9120 0
+ 633 347
= 9122 0
+ 7801 1
= 9124 0
= 1274 5293
subst 9126 1 1 2072 4731
= 9124 2
refl 9124
law 9129
subst 9128 7801 1273 7814 9130
subst 9125 1274 1274 9127 9131
subst 9125 1274 1274 7804 9132
spec 616 620 1588
subst 9123 9124 1274 9133 9134
+ 633 618
= 9136 5339
refl 9136
law 9138
subst 9137 618 347 5369 9139
= 9120 5373
= 9119 612
refl 9119
law 9143
subst 9142 2133 620 2134 9144
refl 9120
law 9146
subst 9141 9119 633 9145 9147
subst 9121 9136 9122 9140 9148
subst 9121 9122 1274 9135 9149
+ 1268 5548
+ 9119 421
= 9151 9152
+ 5239 5548
+ 9119 11
= 9154 9155
all 9156
spec 5250 1 5251
spec 9157 57 9158
spec 9153 57 9159
subst 9118 9120 1274 9150 9160
= 1272 3355
refl 1272
law 9163
subst 9162 57 5327 5427 9164
= 1272 596
subst 9166 1268 1268 3682 9164
subst 9116 1272 9117 9165 9167
subst 9116 9117 1274 9161 9168
mp 1275 9115 9169
intro 9170
= 1270 0
= 1270 199
subst 9173 643 634 1588 3674
subst 9172 3752 1268 3757 9174
mp 1271 9171 9175
intro 9176
= 1267 0
+ 634 5327
= 9179 0
+ 9119 2577
= 9181 0
subst 3754 1268 1268 3682 3682
+ 633 2577
= 9184 5339
refl 9184
law 9186
subst 9185 2577 57 2578 9187
= 9181 5708
refl 9181
law 9190
subst 9189 9119 633 9145 9191
subst 9182 9184 1268 9188 9192
subst 9182 1268 1268 9183 9193
+ 634 5548
+ 9119 5
= 9195 9196
spec 9157 1 9158
spec 9197 57 9198
subst 9180 9181 1268 9194 9199
subst 3676 57 5327 5427 3678
= 1267 596
subst 9202 634 634 2170 3678
subst 9178 1267 9179 9201 9203
subst 9178 9179 1268 9200 9204
mp 1269 9177 9205
intro 9206
= 1264 0
+ 1236 5327
= 9209 0
+ 8307 2577
= 9211 0
+ 1235 2577
= 9213 5130
refl 9213
law 9215
subst 9214 2577 57 2578 9216
= 9211 5708
refl 9211
law 9219
subst 9218 8307 1235 8340 9220
subst 9212 9213 1265 9217 9221
subst 9212 1265 1265 5216 9222
+ 1236 5548
+ 8307 5
= 9224 9225
spec 8353 1 8362
spec 9226 57 9227
subst 9210 9211 1265 9223 9228
subst 2336 57 5327 5427 2338
= 1264 596
subst 9231 1236 1236 2888 2338
subst 9208 1264 9209 9230 9232
subst 9208 9209 1265 9229 9233
mp 1266 9207 9234
intro 9235
= 1262 0
* 347 1228
+ 9238 6956
= 9239 0
+ 1235 6956
= 9241 5130
refl 9241
law 9243
subst 9242 6956 1 6961 9244
= 9239 6965
= 9238 612
refl 9238
law 9248
subst 9247 1228 1230 1588 9249
refl 9239
law 9251
subst 9246 9238 1235 9250 9252
subst 9240 9241 1236 9245 9253
subst 9240 1236 1236 5128 9254
* 620 5084
+ 9238 1798
= 9256 9257
spec 6984 634 6985
spec 9258 1 9259
subst 9237 9239 1236 9255 9260
subst 2342 1230 1230 2352 2357
subst 9237 1262 1236 9261 9262
mp 1263 9236 9263
intro 9264
= 1259 0
+ 1257 5327
= 9267 0
* 347 2067
+ 9269 2577
= 9270 0
= 9270 5708
= 9269 612
refl 9269
law 9274
subst 9273 2067 1253 2068 9275
refl 9270
law 9277
subst 9272 9269 1256 9276 9278
subst 9271 8095 1260 8100 9279
subst 9271 1260 1260 8094 9280
+ 1257 5548
+ 9269 5
= 9282 9283
+ 7065 5548
+ 9269 11
= 9285 9286
all 9287
spec 7076 1 7077
spec 9288 1 9289
spec 9284 57 9290
subst 9268 9270 1260 9281 9291
subst 2057 57 5327 5427 2061
= 1259 596
refl 1257
law 9295
subst 9294 1257 1257 9296 2061
subst 9266 1259 9267 9293 9297
subst 9266 9267 1260 9292 9298
mp 1261 9265 9299
intro 9300
= 1255 0
* 347 1251
+ 9303 6956
= 9304 0
= 1257 0
+ 1257 1
spec 3 1257 1588
= 9307 2056
refl 9307
law 9310
subst 9309 1 1 2072 9311
= 1257 2
= 0 1257
spec 3 1256 1588
subst 9314 1257 1256 9315 9296
subst 9313 1256 1257 9316 9296
subst 9306 9307 9307 9312 9317
subst 9306 9307 1257 9308 9318
+ 1256 6956
= 9320 8096
refl 9320
law 9322
subst 9321 6956 1 6961 9323
= 9304 6965
= 9303 612
refl 9303
law 9327
subst 9326 1251 1253 1588 9328
refl 9304
law 9330
subst 9325 9303 1256 9329 9331
subst 9305 9320 1257 9324 9332
subst 9305 1257 1257 9319 9333
* 620 8144
+ 9303 1798
= 9335 9336
spec 6984 1249 6985
spec 9337 1 9338
subst 9302 9304 1257 9334 9339
subst 2065 1253 1253 2245 2250
subst 9302 1255 1257 9340 9341
mp 1258 9301 9342
intro 9343
= 1251 0
* 347 1247
+ 9346 6956
= 9347 0
spec 3 1252 1588
subst 8141 1253 1252 9349 2245
subst 2076 1252 1253 9350 2245
subst 2066 2067 2067 2075 9351
subst 2066 2067 1253 2068 9352
+ 1252 6956
= 9354 8144
refl 9354
law 9356
subst 9355 6956 1 6961 9357
= 9347 6965
= 9346 612
refl 9346
law 9361
subst 9360 1247 1249 1588 9362
refl 9347
law 9364
subst 9359 9346 1252 9363 9365
subst 9348 9354 1253 9358 9366
subst 9348 1253 1253 9353 9367
* 620 8200
+ 9346 1798
= 9369 9370
spec 6984 1245 6985
spec 9371 1 9372
subst 9345 9347 1253 9368 9373
subst 2078 1249 1249 2230 2235
subst 9345 1251 1253 9374 9375
mp 1254 9344 9376
intro 9377
= 1247 0
* 347 1243
+ 9380 6956
= 9381 0
spec 3 1248 1588
subst 8197 1249 1248 9383 2230
subst 2087 1248 1249 9384 2230
subst 2079 2080 2080 2086 9385
subst 2079 2080 1249 2081 9386
+ 1248 6956
= 9388 8200
refl 9388
law 9390
subst 9389 6956 1 6961 9391
= 9381 6965
= 9380 612
refl 9380
law 9395
subst 9394 1243 1245 1588 9396
refl 9381
law 9398
subst 9393 9380 1248 9397 9399
subst 9382 9388 1249 9392 9400
subst 9382 1249 1249 9387 9401
* 620 8256
+ 9380 1798
= 9403 9404
spec 6984 1239 6985
spec 9405 1 9406
subst 9379 9381 1249 9402 9407
subst 2089 1245 1245 2215 2220
subst 9379 1247 1249 9408 9409
mp 1250 9378 9410
intro 9411
= 1243 0
* 347 1241
+ 9414 6956
= 9415 0
spec 3 1244 1588
subst 8253 1245 1244 9417 2215
subst 2098 1244 1245 9418 2215
subst 2090 2091 2091 2097 9419
subst 2090 2091 1245 2092 9420
+ 1244 6956
= 9422 8256
refl 9422
law 9424
subst 9423 6956 1 6961 9425
= 9415 6965
= 9414 612
refl 9414
law 9429
subst 9428 1241 1239 1588 9430
refl 9415
law 9432
subst 9427 9414 1244 9431 9433
subst 9416 9422 1245 9426 9434
subst 9416 1245 1245 9421 9435
* 620 7347
+ 9414 1798
= 9437 9438
spec 6984 1233 6985
spec 9439 1 9440
subst 9413 9415 1245 9436 9441
subst 2100 1239 1239 2200 2205
subst 9413 1243 1245 9442 9443
mp 1246 9412 9444
intro 9445
= 1241 0
+ 9238 2142
= 9448 0
+ 1235 620
= 9450 0
= 1237 2335
refl 1237
law 9453
subst 9452 620 620 2155 9454
= 9450 6540
refl 9450
law 9457
subst 9456 1235 1236 5125 9458
subst 9451 1237 1237 9455 9459
subst 9451 1237 1239 1588 9460
+ 1235 2142
= 9462 5130
refl 9462
law 9464
subst 9463 2142 620 2143 9465
= 9448 7638
refl 9448
law 9468
subst 9467 9238 1235 9250 9469
subst 9449 9462 9450 9466 9470
subst 9449 9450 1239 9461 9471
spec 9258 57 9259
subst 9447 9448 1239 9472 9473
subst 2111 1233 1233 2185 2190
subst 9447 1241 1239 9474 9475
mp 1242 9446 9476
intro 9477
= 1237 0
+ 8312 5271
= 9480 0
+ 1238 5271
= 9482 7347
refl 9482
law 9484
subst 9483 5271 1 5278 9485
= 9480 5282
refl 9480
law 9488
subst 9487 8312 1238 8323 9489
subst 9481 9482 1239 9486 9490
subst 9481 1239 1239 8316 9491
+ 1236 5055
+ 8312 5
= 9493 9494
+ 8349 5055
+ 8312 11
= 9496 9497
all 9498
spec 8360 57 8361
spec 9499 1 9500
spec 9495 1 9501
subst 9479 9480 1239 9492 9502
= 1237 6540
subst 9504 1236 1236 2888 9454
subst 9479 1237 1237 9455 9505
subst 9479 1237 1239 9503 9506
mp 1240 9478 9507
intro 9508
= 1232 0
+ 1230 5327
= 9511 0
+ 8903 2577
= 9513 0
= 0 1233
subst 9515 1233 1233 2185 2185
+ 1229 2577
= 9517 5084
refl 9517
law 9519
subst 9518 2577 57 2578 9520
= 9513 5708
refl 9513
law 9523
subst 9522 8903 1229 8935 9524
subst 9514 9517 1233 9521 9525
subst 9514 1233 1233 9516 9526
+ 1230 5548
+ 8903 5
= 9528 9529
spec 8948 1 8957
spec 9530 57 9531
subst 9512 9513 1233 9527 9532
subst 2114 57 5327 5427 2116
= 1232 596
subst 9535 1230 1230 2352 2116
subst 9510 1232 9511 9534 9536
subst 9510 9511 1233 9533 9537
mp 1234 9509 9538
intro 9539
= 1228 0
* 347 632
+ 9542 6956
= 9543 0
+ 1229 6956
= 9545 5084
refl 9545
law 9547
subst 9546 6956 1 6961 9548
= 9543 6965
= 9542 612
refl 9542
law 9552
subst 9551 632 634 1588 9553
refl 9543
law 9555
subst 9550 9542 1229 9554 9556
subst 9544 9545 1230 9549 9557
subst 9544 1230 1230 5082 9558
* 620 5339
+ 9542 1798
= 9560 9561
spec 6984 620 6985
spec 9562 1 9563
subst 9541 9543 1230 9559 9564
subst 2120 634 634 2170 2175
subst 9541 1228 1230 9565 9566
mp 1231 9540 9567
intro 9568
* 507 450
= 175 9570
imp 9571 95
all 9572
imp 9573 95
imp 9574 1122
all 9575
all 9576
* 368 229
s 9578
* 9579 8
s 9580
= 392 9581
imp 9582 95
all 9583
imp 9584 95
* 0 9581
+ 9586 118
= 20 9587
imp 9588 95
all 9589
imp 9590 95
imp 9591 95
imp 9585 9592
imp 9593 95
imp 9594 95
imp 9577 9595
imp 9596 95
imp 9597 95
imp 363 9598
imp 9599 95
imp 9600 95
all 9601
imp 9602 95
imp 9603 95
all 9604
imp 9605 95
imp 502 9606
all 9607
imp 1222 9608
all 9609
* 455 1
= 175 9611
imp 9612 95
all 9613
imp 9614 95
imp 9615 523
all 9616
all 9617
* 231 1
s 9619
* 9620 8
s 9621
= 392 9622
imp 9623 95
all 9624
imp 9625 95
* 0 9622
+ 9627 118
= 20 9628
imp 9629 95
all 9630
imp 9631 95
imp 9632 95
imp 9626 9633
imp 9634 95
imp 9635 95
imp 9618 9636
imp 9637 95
imp 9638 95
imp 363 9639
imp 9640 95
imp 9641 95
all 9642
imp 9643 95
imp 9644 95
all 9645
imp 9646 95
imp 416 9647
all 9648
ind 1222
* 507 1
= 175 9651
imp 9652 95
all 9653
imp 9654 95
imp 9655 1122
all 9656
all 9657
* 368 1
s 9659
* 9660 8
s 9661
= 392 9662
imp 9663 95
all 9664
imp 9665 95
* 0 9662
+ 9667 118
= 20 9668
imp 9669 95
all 9670
imp 9671 95
imp 9672 95
imp 9666 9673
imp 9674 95
imp 9675 95
imp 9658 9676
imp 9677 95
imp 9678 95
imp 363 9679
imp 9680 95
imp 9681 95
all 9682
imp 9683 95
imp 9684 95
all 9685
imp 9686 95
= 0 8
imp 367 471
all 9689
all 9690
imp 9691 405
imp 9692 95
imp 9693 95
imp 363 9694
imp 9695 95
imp 9696 95
all 9697
imp 9698 95
imp 9699 95
all 9700
imp 9701 95
imp 9702 417
spec 419 8 1588
spec 9703 0 9704
mp 416 9705 1588
refl 0
law 9707
subst 9688 0 57 9706 9708
imp 892 1122
all 9710
all 9711
= 348 1765
imp 9713 95
all 9714
imp 9715 95
+ 1770 57
= 20 9717
imp 9718 95
all 9719
imp 9720 95
imp 9721 95
imp 9716 9722
imp 9723 95
imp 9724 95
imp 9712 9725
imp 9726 95
imp 9727 95
imp 363 9728
imp 9729 95
imp 9730 95
all 9731
imp 9732 95
imp 9733 95
all 9734
imp 9735 95
* 20 1
* 118 1
= 0 9738
mul0 20
law 9740
refl 9737
law 9742
subst 9739 9737 1 9741 9743
spec 675 118 1588
subst 9736 1 9737 9744 9745
subst 9687 57 0 9709 9746
intro 9747
gen 9748
mp 9649 9650 9749
s 455
= 175 9751
imp 9752 95
all 9753
imp 9754 95
imp 9755 523
all 9756
all 9757
s 232
* 9759 8
s 9760
= 392 9761
imp 9762 95
all 9763
imp 9764 95
* 0 9761
+ 9766 118
= 20 9767
imp 9768 95
all 9769
imp 9770 95
imp 9771 95
imp 9765 9772
imp 9773 95
imp 9774 95
imp 9758 9775
imp 9776 95
imp 9777 95
imp 363 9778
imp 9779 95
imp 9780 95
all 9781
imp 9782 95
imp 9783 95
all 9784
imp 9785 95
= 175 507
imp 9787 95
all 9788
imp 9789 95
imp 9790 1122
all 9791
all 9792
* 450 8
s 9794
= 392 9795
imp 9796 95
all 9797
imp 9798 95
* 0 9795
+ 9800 118
= 20 9801
imp 9802 95
all 9803
imp 9804 95
imp 9805 95
imp 9799 9806
imp 9807 95
imp 9808 95
imp 9793 9809
imp 9810 95
imp 9811 95
imp 363 9812
imp 9813 95
imp 9814 95
all 9815
imp 9816 95
imp 9817 95
all 9818
imp 9819 95
* 0 133
= 8 9821
imp 9822 95
imp 9820 9823
imp 9824 95
imp 9825 95
all 9826
imp 9827 95
imp 9786 9828
imp 454 1122
all 9830
all 9831
imp 9832 491
imp 9833 95
imp 9834 95
imp 363 9835
imp 9836 95
imp 9837 95
all 9838
imp 9839 95
imp 9840 95
all 9841
imp 9842 95
v n10
* 8 9844
s 9845
+ 9846 0
= 9847 374
imp 9848 95
all 9849
imp 9850 95
+ 379 9845
= 133 9852
imp 9853 95
all 9854
imp 9855 95
imp 9856 95
imp 9851 9857
imp 9858 95
imp 298 9859
imp 506 9860
all 9861
all 9862
imp 9863 542
imp 9864 95
imp 9865 95
imp 363 9866
imp 9867 95
imp 9868 95
all 9869
imp 9870 95
imp 9871 95
all 9872
imp 9873 95
* 0 231
= 8 9875
imp 9876 95
imp 9874 9877
imp 9878 95
imp 9879 95
all 9880
imp 9881 95
imp 9843 9882
all 9883
spec 564 20 1588
spec 9884 8 9885
spec 9829 0 9886
mp 502 9887 1588
* 1026 9751
= 175 9889
imp 9890 95
all 9891
imp 9892 95
imp 9893 9860
all 9894
all 9895
* 455 232
s 9897
* 9898 8
s 9899
= 230 9900
imp 9901 95
all 9902
imp 9903 95
* 0 9900
+ 9905 133
= 20 9906
imp 9907 95
all 9908
imp 9909 95
imp 9910 95
imp 9904 9911
imp 9912 95
imp 9913 95
imp 9896 9914
imp 9915 95
imp 9916 95
imp 363 9917
imp 9918 95
imp 9919 95
all 9920
imp 9921 95
imp 9922 95
all 9923
imp 9924 95
s 507
* 9844 9926
= 175 9927
imp 9928 95
all 9929
imp 9930 95
v n11
* 8 9932
s 9933
+ 9934 0
= 9935 374
imp 9936 95
all 9937
imp 9938 95
+ 379 9933
= 133 9940
imp 9941 95
all 9942
imp 9943 95
imp 9944 95
imp 9939 9945
imp 9946 95
imp 298 9947
imp 9931 9948
all 9949
all 9950
s 9570
* 9952 8
s 9953
= 392 9954
imp 9955 95
all 9956
imp 9957 95
* 0 9954
+ 9959 118
= 20 9960
imp 9961 95
all 9962
imp 9963 95
imp 9964 95
imp 9958 9965
imp 9966 95
imp 9967 95
imp 9951 9968
imp 9969 95
imp 9970 95
imp 363 9971
imp 9972 95
imp 9973 95
all 9974
imp 9975 95
imp 9976 95
all 9977
imp 9978 95
= 0 20
refl 8
law 9981
subst 9980 8 554 1588 9982
imp 892 9948
all 9984
all 9985
* 133 455
s 9987
+ 9988 0
= 9989 1765
imp 9990 95
all 9991
imp 9992 95
+ 1770 9987
= 20 9994
imp 9995 95
all 9996
imp 9997 95
imp 9998 95
imp 9993 9999
imp 10000 95
imp 10001 95
imp 9986 10002
imp 10003 95
imp 10004 95
imp 363 10005
imp 10006 95
imp 10007 95
all 10008
imp 10009 95
imp 10010 95
all 10011
imp 10012 95
+ 152 133
* 133 174
+ 1145 231
= 10016 0
* 20 133
+ 10018 133
* 231 252
= 0 10020
= 10020 0
* 133 5303
+ 57 118
* 231 10024
= 10025 0
+ 133 10018
+ 231 0
+ 0 231
= 10028 10029
spec 18 133 1588
spec 10030 10018 10031
* 133 57
+ 10033 152
* 231 57
+ 10035 1145
= 10036 0
+ 133 152
+ 231 1145
= 10039 10028
* 231 0
= 10041 9875
spec 72 133 1588
spec 10042 20 10043
refl 10038
law 10045
subst 10040 152 10018 10044 10046
+ 0 1145
= 10036 10048
spec 59 133 1588
refl 10034
law 10051
subst 10049 10033 133 10050 10052
subst 10037 10038 10027 10047 10053
* 231 421
+ 10035 10041
= 10055 10056
* 368 11
* 368 8
* 368 0
+ 10059 10060
= 10058 10061
all 10062
spec 80 133 1588
spec 10063 57 10064
spec 10057 20 10065
subst 10026 10034 10027 10054 10066
subst 10026 10027 10019 10032 10067
= 10020 10041
= 252 0
+ 20 57
+ 0 118
= 119 10072
spec 18 20 1588
spec 10073 57 10074
+ 118 57
= 0 10076
= 10076 0
+ 20 1
s 10079
+ 118 1
s 10081
= 10082 199
add0 20
law 10084
refl 10080
law 10086
subst 10083 10079 20 10085 10087
addS 20 1
law 10089
subst 10078 10080 174 10088 10090
refl 10071
law 10092
subst 10077 10071 174 10091 10093
subst 10070 10071 5303 10075 10094
refl 10015
law 10096
subst 10069 174 5303 10095 10097
subst 10022 10023 10019 10068 10098
subst 10021 10015 10019 10099 10097
= 10016 10029
refl 10014
law 10102
subst 10101 152 10018 10044 10103
subst 10017 10019 10015 10100 10104
= 175 1026
imp 10106 95
all 10107
imp 10108 95
imp 10109 9860
all 10110
all 10111
+ 450 0
* 9751 8
s 10114
= 10113 10115
imp 10116 95
all 10117
imp 10118 95
* 0 10115
+ 10120 368
= 20 10121
imp 10122 95
all 10123
imp 10124 95
imp 10125 95
imp 10119 10126
imp 10127 95
imp 10128 95
imp 10112 10129
imp 10130 95
imp 10131 95
imp 363 10132
imp 10133 95
imp 10134 95
all 10135
imp 10136 95
imp 10137 95
all 10138
imp 10139 95
= 175 9844
imp 10141 95
all 10142
imp 10143 95
imp 10144 9948
all 10145
all 10146
* 9926 8
s 10148
= 392 10149
imp 10150 95
all 10151
imp 10152 95
* 0 10149
+ 10154 118
= 20 10155
imp 10156 95
all 10157
imp 10158 95
imp 10159 95
imp 10153 10160
imp 10161 95
imp 10162 95
imp 10147 10163
imp 10164 95
imp 10165 95
imp 363 10166
imp 10167 95
imp 10168 95
all 10169
imp 10170 95
imp 10171 95
all 10172
imp 10173 95
* 9844 507
+ 10175 9844
= 175 10176
imp 10177 95
all 10178
imp 10179 95
imp 10180 9948
all 10181
all 10182
* 133 118
s 10184
+ 10185 0
+ 1184 507
s 10187
* 10188 8
s 10189
= 10186 10190
imp 10191 95
all 10192
imp 10193 95
* 0 10190
+ 10195 10184
= 20 10196
imp 10197 95
all 10198
imp 10199 95
imp 10200 95
imp 10194 10201
imp 10202 95
imp 10203 95
imp 10183 10204
imp 10205 95
imp 10206 95
imp 363 10207
imp 10208 95
imp 10209 95
all 10210
imp 10211 95
imp 10212 95
all 10213
imp 10214 95
imp 10174 10215
v n12
* 8 10217
s 10218
+ 10219 0
= 10220 374
imp 10221 95
all 10222
imp 10223 95
+ 379 10218
= 133 10225
imp 10226 95
all 10227
imp 10228 95
imp 10229 95
imp 10224 10230
imp 10231 95
imp 298 10232
imp 987 10233
all 10234
all 10235
imp 10236 1064
imp 10237 95
imp 10238 95
imp 363 10239
imp 10240 95
imp 10241 95
all 10242
imp 10243 95
imp 10244 95
all 10245
imp 10246 95
* 9932 1026
+ 10248 368
= 175 10249
imp 10250 95
all 10251
imp 10252 95
imp 10253 10233
all 10254
all 10255
* 1026 455
+ 10257 133
s 10258
* 10259 8
s 10260
= 1147 10261
imp 10262 95
all 10263
imp 10264 95
* 0 10261
+ 10266 1145
= 20 10267
imp 10268 95
all 10269
imp 10270 95
imp 10271 95
imp 10265 10272
imp 10273 95
imp 10274 95
imp 10256 10275
imp 10276 95
imp 10277 95
imp 363 10278
imp 10279 95
imp 10280 95
all 10281
imp 10282 95
imp 10283 95
all 10284
imp 10285 95
imp 10247 10286
all 10287
= 175 10257
imp 10289 95
all 10290
imp 10291 95
imp 10292 9860
all 10293
all 10294
* 455 231
s 10296
* 10297 8
s 10298
= 392 10299
imp 10300 95
all 10301
imp 10302 95
* 0 10299
+ 10304 118
= 20 10305
imp 10306 95
all 10307
imp 10308 95
imp 10309 95
imp 10303 10310
imp 10311 95
imp 10312 95
imp 10295 10313
imp 10314 95
imp 10315 95
imp 363 10316
imp 10317 95
imp 10318 95
all 10319
imp 10320 95
imp 10321 95
all 10322
imp 10323 95
= 175 10175
imp 10325 95
all 10326
imp 10327 95
imp 10328 9948
all 10329
all 10330
s 1184
* 10332 8
s 10333
= 392 10334
imp 10335 95
all 10336
imp 10337 95
* 0 10334
+ 10339 118
= 20 10340
imp 10341 95
all 10342
imp 10343 95
imp 10344 95
imp 10338 10345
imp 10346 95
imp 10347 95
imp 10331 10348
imp 10349 95
imp 10350 95
imp 363 10351
imp 10352 95
imp 10353 95
all 10354
imp 10355 95
imp 10356 95
all 10357
imp 10358 95
v n13
* 8 10360
s 10361
+ 10362 0
= 10363 374
imp 10364 95
all 10365
imp 10366 95
+ 379 10361
= 133 10368
imp 10369 95
all 10370
imp 10371 95
imp 10372 95
imp 10367 10373
imp 10374 95
imp 298 10375
imp 987 10376
all 10377
all 10378
imp 10379 1064
imp 10380 95
imp 10381 95
imp 363 10382
imp 10383 95
imp 10384 95
all 10385
imp 10386 95
imp 10387 95
all 10388
imp 10389 95
* 10217 9844
+ 10391 368
= 175 10392
imp 10393 95
all 10394
imp 10395 95
imp 10396 10376
all 10397
all 10398
+ 10175 133
s 10400
* 10401 8
s 10402
= 1147 10403
imp 10404 95
all 10405
imp 10406 95
* 0 10403
+ 10408 1145
= 20 10409
imp 10410 95
all 10411
imp 10412 95
imp 10413 95
imp 10407 10414
imp 10415 95
imp 10416 95
imp 10399 10417
imp 10418 95
imp 10419 95
imp 363 10420
imp 10421 95
imp 10422 95
all 10423
imp 10424 95
imp 10425 95
all 10426
imp 10427 95
imp 10390 10428
all 10429
all 10430
imp 10359 10431
v n14
* 8 10433
s 10434
+ 10435 0
= 10436 374
imp 10437 95
all 10438
imp 10439 95
+ 379 10434
= 133 10441
imp 10442 95
all 10443
imp 10444 95
imp 10445 95
imp 10440 10446
imp 10447 95
imp 298 10448
imp 987 10449
all 10450
all 10451
imp 10452 1064
imp 10453 95
imp 10454 95
imp 363 10455
imp 10456 95
imp 10457 95
all 10458
imp 10459 95
imp 10460 95
all 10461
imp 10462 95
imp 1141 10449
all 10464
all 10465
imp 10466 1165
imp 10467 95
imp 10468 95
imp 363 10469
imp 10470 95
imp 10471 95
all 10472
imp 10473 95
imp 10474 95
all 10475
imp 10476 95
imp 10463 10477
all 10478
all 10479
imp 10247 10480
all 10481
spec 1182 231 1588
spec 10482 152 10483
spec 10432 0 10484
imp 9820 10359
spec 10486 0 1588
mp 553 10487 1588
mp 10324 10485 10488
spec 10288 133 10489
spec 10216 118 10490
mp 10140 10491 1588
subst 10013 10014 10015 10105 10492
subst 9979 554 8 9983 10493
intro 10494
mp 555 1588 1588
intro 10496
intro 10497
mp 557 1588 10498
intro 10499
dne 10500
mp 555 10495 10501
intro 10502
mp 553 1588 1588
intro 10504
intro 10505
mp 557 1588 10506
intro 10507
dne 10508
mp 553 10503 10509
intro 10510
mp 558 10511 1588
mp 9925 1588 10512
intro 10513
gen 10514
mp 560 9888 10515
intro 10516
dne 10517
intro 10518
gen 10519
intro 10520
gen 10521
mp 9610 9750 10522
intro 10523
gen 10524
gen 10525
gen 10526
mp 1227 9569 10527
intro 10528
+ 507 450
= 175 10530
imp 10531 95
all 10532
imp 10533 95
imp 10534 1122
all 10535
all 10536
+ 368 229
s 10538
* 10539 8
s 10540
= 1147 10541
imp 10542 95
all 10543
imp 10544 95
* 0 10541
+ 10546 1145
= 20 10547
imp 10548 95
all 10549
imp 10550 95
imp 10551 95
imp 10545 10552
imp 10553 95
imp 10554 95
imp 10537 10555
imp 10556 95
imp 10557 95
imp 363 10558
imp 10559 95
imp 10560 95
all 10561
imp 10562 95
imp 10563 95
all 10564
imp 10565 95
imp 9843 10566
all 10567
imp 1178 10568
all 10569
imp 367 523
all 10571
all 10572
imp 10573 405
imp 10574 95
imp 10575 95
imp 363 10576
imp 10577 95
imp 10578 95
all 10579
imp 10580 95
imp 10581 95
all 10582
imp 10583 95
+ 455 1
= 175 10585
imp 10586 95
all 10587
imp 10588 95
imp 10589 523
all 10590
all 10591
+ 231 1
s 10593
* 10594 8
s 10595
= 10186 10596
imp 10597 95
all 10598
imp 10599 95
* 0 10596
+ 10601 10184
= 20 10602
imp 10603 95
all 10604
imp 10605 95
imp 10606 95
imp 10600 10607
imp 10608 95
imp 10609 95
imp 10592 10610
imp 10611 95
imp 10612 95
imp 363 10613
imp 10614 95
imp 10615 95
all 10616
imp 10617 95
imp 10618 95
all 10619
imp 10620 95
imp 10584 10621
all 10622
ind 1178
+ 507 1
= 175 10625
imp 10626 95
all 10627
imp 10628 95
imp 10629 1122
all 10630
all 10631
+ 368 1
s 10633
* 10634 8
s 10635
= 392 10636
imp 10637 95
all 10638
imp 10639 95
* 0 10636
+ 10641 118
= 20 10642
imp 10643 95
all 10644
imp 10645 95
imp 10646 95
imp 10640 10647
imp 10648 95
imp 10649 95
imp 10632 10650
imp 10651 95
imp 10652 95
imp 363 10653
imp 10654 95
imp 10655 95
all 10656
imp 10657 95
imp 10658 95
all 10659
imp 10660 95
= 0 75
= 76 20
imp 367 1122
all 10664
all 10665
imp 10666 405
imp 10667 95
imp 10668 95
imp 363 10669
imp 10670 95
imp 10671 95
all 10672
imp 10673 95
imp 10674 95
all 10675
imp 10676 95
imp 10677 417
spec 419 118 1588
spec 10678 0 10679
mp 10584 10680 1588
subst 9688 0 57 10681 9708
spec 59 8 1588
subst 10663 57 0 10682 10683
refl 65
law 10685
subst 10662 65 8 10684 10686
= 1673 1765
imp 10688 95
all 10689
imp 10690 95
+ 1770 231
= 20 10692
imp 10693 95
all 10694
imp 10695 95
imp 10696 95
imp 10691 10697
imp 10698 95
imp 10699 95
imp 9712 10700
imp 10701 95
imp 10702 95
imp 363 10703
imp 10704 95
imp 10705 95
all 10706
imp 10707 95
imp 10708 95
all 10709
imp 10710 95
= 0 10081
refl 10079
law 10713
subst 10712 10079 20 10085 10714
subst 10711 20 10079 10715 1588
subst 10661 8 65 10687 10716
intro 10717
gen 10718
mp 10623 10624 10719
imp 9755 9860
all 10721
all 10722
imp 10723 9775
imp 10724 95
imp 10725 95
imp 363 10726
imp 10727 95
imp 10728 95
all 10729
imp 10730 95
imp 10731 95
all 10732
imp 10733 95
imp 9790 9948
all 10735
all 10736
imp 10737 9809
imp 10738 95
imp 10739 95
imp 363 10740
imp 10741 95
imp 10742 95
all 10743
imp 10744 95
imp 10745 95
all 10746
imp 10747 95
* 0 368
= 8 10749
imp 10750 95
imp 10748 10751
imp 10752 95
imp 10753 95
all 10754
imp 10755 95
imp 10734 10756
imp 454 9948
all 10758
all 10759
imp 10760 491
imp 10761 95
imp 10762 95
imp 363 10763
imp 10764 95
imp 10765 95
all 10766
imp 10767 95
imp 10768 95
all 10769
imp 10770 95
imp 506 10233
all 10772
all 10773
imp 10774 542
imp 10775 95
imp 10776 95
imp 363 10777
imp 10778 95
imp 10779 95
all 10780
imp 10781 95
imp 10782 95
all 10783
imp 10784 95
* 0 455
= 8 10786
imp 10787 95
imp 10785 10788
imp 10789 95
imp 10790 95
all 10791
imp 10792 95
imp 10771 10793
all 10794
spec 564 133 1588
spec 10795 8 10796
spec 10757 0 10797
mp 9843 10798 1588
+ 1026 9751
= 175 10800
imp 10801 95
all 10802
imp 10803 95
imp 10804 9860
all 10805
all 10806
+ 1193 0
+ 455 232
s 10809
* 10810 8
s 10811
= 10808 10812
imp 10813 95
all 10814
imp 10815 95
* 0 10812
+ 10817 1192
= 20 10818
imp 10819 95
all 10820
imp 10821 95
imp 10822 95
imp 10816 10823
imp 10824 95
imp 10825 95
imp 10807 10826
imp 10827 95
imp 10828 95
imp 363 10829
imp 10830 95
imp 10831 95
all 10832
imp 10833 95
imp 10834 95
all 10835
imp 10836 95
+ 9844 9926
= 175 10838
imp 10839 95
all 10840
imp 10841 95
imp 10842 9948
all 10843
all 10844
s 10530
* 10846 8
s 10847
= 392 10848
imp 10849 95
all 10850
imp 10851 95
* 0 10848
+ 10853 118
= 20 10854
imp 10855 95
all 10856
imp 10857 95
imp 10858 95
imp 10852 10859
imp 10860 95
imp 10861 95
imp 10845 10862
imp 10863 95
imp 10864 95
imp 363 10865
imp 10866 95
imp 10867 95
all 10868
imp 10869 95
imp 10870 95
all 10871
imp 10872 95
* 693 231
* 133 8
* 10875 368
= 10876 0
* 118 9875
* 133 369
* 133 0
= 10879 10880
subst 9980 8 9875 1588 9982
refl 10878
law 10883
subst 10881 9875 8 10882 10884
* 0 1076
= 0 10879
= 10879 0
* 554 231
* 8 133
* 10890 0
* 8 10880
= 10891 10892
spec 91 118 6573
spec 10893 231 10894
= 10876 10749
= 10880 9821
spec 72 118 1588
spec 10897 0 10898
refl 10874
law 10900
subst 10896 693 554 10899 10901
= 0 10876
* 10875 0
* 133 65
= 10904 10905
* 231 8
* 10907 0
* 231 65
= 10908 10909
all 10910
spec 92 118 1588
spec 10911 0 10912
spec 10906 231 10913
subst 10903 10874 10878 10914 10901
subst 10888 10874 10889 10902 10915
subst 10888 10889 10886 10895 10916
subst 10887 10878 10886 10917 10884
subst 10877 10889 10886 10895 10902
subst 10877 10886 10878 10918 10919
subst 10877 10878 154 10885 10920
* 455 133
* 10922 1026
s 10923
+ 10924 0
= 10925 1765
imp 10926 95
all 10927
imp 10928 95
+ 1770 10923
= 20 10930
imp 10931 95
all 10932
imp 10933 95
imp 10934 95
imp 10929 10935
imp 10936 95
imp 10937 95
imp 9986 10938
imp 10939 95
imp 10940 95
imp 363 10941
imp 10942 95
imp 10943 95
all 10944
imp 10945 95
imp 10946 95
all 10947
imp 10948 95
s 139
+ 133 174
+ 231 118
s 10952
= 10953 0
+ 20 133
+ 57 10955
+ 231 252
= 0 10957
= 10957 0
+ 133 5303
+ 231 10024
= 10961 0
+ 57 139
+ 57 10952
= 10964 421
spec 10030 20 10031
refl 10963
law 10967
subst 10965 139 10955 10966 10968
+ 231 421
+ 57 10028
= 10970 10971
+ 368 11
+ 368 0
+ 8 10974
= 10973 10975
all 10976
spec 37 133 1588
spec 10977 57 10978
spec 10972 20 10979
subst 10962 10963 10956 10969 10980
= 10957 10028
refl 10951
law 10983
subst 10982 174 5303 10095 10984
subst 10959 10960 10956 10981 10985
subst 10958 10951 10956 10986 10984
+ 10955 57
+ 118 231
+ 10989 57
= 10990 0
+ 57 133
+ 20 10992
+ 118 421
+ 57 119
= 10994 10995
+ 133 11
+ 8 134
= 10997 10998
all 10999
spec 37 20 1588
spec 11000 57 11001
spec 10996 133 11002
+ 133 57
+ 20 11004
+ 231 57
+ 118 11006
= 11007 119
spec 10030 57 10031
refl 11005
law 11010
subst 11008 11004 10992 11009 11011
+ 10989 0
+ 118 10028
= 11013 11014
+ 133 8
+ 11016 0
= 11017 10997
all 11018
spec 26 20 1588
spec 11019 133 11020
spec 11015 57 11021
subst 10991 11005 10993 11012 11022
subst 10991 10993 10956 11003 11023
s 10955
= 0 10990
+ 10955 1
s 11027
+ 10989 1
s 11029
= 11030 199
add0 10955
law 11032
refl 11028
law 11034
subst 11031 11027 10955 11033 11035
addS 10955 1
law 11037
subst 10991 11028 11025 11036 11038
refl 10988
law 11040
subst 11026 10988 11025 11039 11041
= 10953 199
refl 10950
law 11044
subst 11043 139 10955 10966 11045
subst 10954 11025 10988 11042 11046
subst 10954 10988 10956 11024 11047
subst 10954 10956 10951 10987 11048
+ 1026 455
= 175 11050
imp 11051 95
all 11052
imp 11053 95
imp 11054 9860
all 11055
all 11056
* 368 118
s 11058
+ 11059 0
+ 455 231
s 11061
* 11062 8
s 11063
= 11060 11064
imp 11065 95
all 11066
imp 11067 95
* 0 11064
+ 11069 11058
= 20 11070
imp 11071 95
all 11072
imp 11073 95
imp 11074 95
imp 11068 11075
imp 11076 95
imp 11077 95
imp 11057 11078
imp 11079 95
imp 11080 95
imp 363 11081
imp 11082 95
imp 11083 95
all 11084
imp 11085 95
imp 11086 95
all 11087
imp 11088 95
+ 9844 507
= 175 11090
imp 11091 95
all 11092
imp 11093 95
imp 11094 9948
all 11095
all 11096
s 1137
* 11098 8
s 11099
= 392 11100
imp 11101 95
all 11102
imp 11103 95
* 0 11100
+ 11105 118
= 20 11106
imp 11107 95
all 11108
imp 11109 95
imp 11110 95
imp 11104 11111
imp 11112 95
imp 11113 95
imp 11097 11114
imp 11115 95
imp 11116 95
imp 363 11117
imp 11118 95
imp 11119 95
all 11120
imp 11121 95
imp 11122 95
all 11123
imp 11124 95
s 11090
= 175 11126
imp 11127 95
all 11128
imp 11129 95
imp 11130 9948
all 11131
all 11132
* 118 1026
s 11134
+ 11135 0
s 11098
* 11137 8
s 11138
= 11136 11139
imp 11140 95
all 11141
imp 11142 95
* 0 11139
+ 11144 11134
= 20 11145
imp 11146 95
all 11147
imp 11148 95
imp 11149 95
imp 11143 11150
imp 11151 95
imp 11152 95
imp 11133 11153
imp 11154 95
imp 11155 95
imp 363 11156
imp 11157 95
imp 11158 95
all 11159
imp 11160 95
imp 11161 95
all 11162
imp 11163 95
imp 11125 11164
imp 454 10233
all 11166
all 11167
* 118 9844
s 11169
+ 11170 0
= 11171 477
imp 11172 95
all 11173
imp 11174 95
+ 482 11169
= 20 11176
imp 11177 95
all 11178
imp 11179 95
imp 11180 95
imp 11175 11181
imp 11182 95
imp 11183 95
imp 11168 11184
imp 11185 95
imp 11186 95
imp 363 11187
imp 11188 95
imp 11189 95
all 11190
imp 11191 95
imp 11192 95
all 11193
imp 11194 95
imp 10247 11195
all 11196
spec 1105 231 1588
spec 11197 139 11198
spec 11165 693 11199
* 455 118
s 11201
+ 11202 0
= 11203 11100
imp 11204 95
all 11205
imp 11206 95
+ 11105 11201
= 20 11208
imp 11209 95
all 11210
imp 11211 95
imp 11212 95
imp 11207 11213
imp 11214 95
imp 11215 95
imp 11097 11216
imp 11217 95
imp 11218 95
imp 363 11219
imp 11220 95
imp 11221 95
all 11222
imp 11223 95
imp 11224 95
all 11225
imp 11226 95
imp 10748 11227
spec 11228 0 1588
mp 9874 11229 1588
mp 11089 11200 11230
subst 10949 10950 10951 11049 11231
subst 10873 10874 154 10921 11232
intro 11233
mp 9876 1588 1588
intro 11235
intro 11236
mp 9878 1588 11237
intro 11238
dne 11239
mp 9876 11234 11240
intro 11241
mp 9874 1588 1588
intro 11243
intro 11244
mp 9878 1588 11245
intro 11246
dne 11247
mp 9874 11242 11248
intro 11249
mp 9879 11250 1588
mp 10837 1588 11251
intro 11252
gen 11253
mp 9881 10799 11254
intro 11255
dne 11256
intro 11257
gen 11258
intro 11259
gen 11260
mp 10570 10720 11261
intro 11262
gen 11263
gen 11264
gen 11265
mp 1183 10529 11266
intro 11267
* 133 368
s 11269
+ 11270 0
= 11271 9761
imp 11272 95
all 11273
imp 11274 95
+ 9766 11269
= 20 11276
imp 11277 95
all 11278
imp 11279 95
imp 11280 95
imp 11275 11281
imp 11282 95
imp 11283 95
imp 9758 11284
imp 11285 95
imp 11286 95
imp 363 11287
imp 11288 95
imp 11289 95
all 11290
imp 11291 95
imp 11292 95
all 11293
imp 11294 95
= 175 9926
imp 11296 95
all 11297
imp 11298 95
imp 11299 1122
all 11300
all 11301
* 231 455
s 11303
+ 11304 0
s 450
* 11306 8
s 11307
= 11305 11308
imp 11309 95
all 11310
imp 11311 95
* 0 11308
+ 11313 11303
= 20 11314
imp 11315 95
all 11316
imp 11317 95
imp 11318 95
imp 11312 11319
imp 11320 95
imp 11321 95
imp 11302 11322
imp 11323 95
imp 11324 95
imp 363 11325
imp 11326 95
imp 11327 95
all 11328
imp 11329 95
imp 11330 95
all 11331
imp 11332 95
= 10 777
imp 11334 95
all 11335
imp 11336 95
* 0 777
+ 11338 8
= 368 11339
imp 11340 95
all 11341
imp 11342 95
imp 11343 95
imp 11337 11344
imp 11345 95
imp 11346 298
imp 11299 11347
all 11348
all 11349
imp 11350 95
imp 11321 11351
imp 11352 95
imp 11353 95
all 11354
imp 11355 95
imp 11356 95
all 11357
s 9751
* 11359 8
s 11360
= 392 11361
imp 11362 95
all 11363
imp 11364 95
* 0 11361
+ 11366 118
= 20 11367
imp 11368 95
all 11369
imp 11370 95
imp 11371 95
imp 11365 11372
imp 11373 95
s 1026
= 175 11375
imp 11376 95
all 11377
imp 11378 95
imp 907 298
imp 11379 11380
all 11381
all 11382
imp 11383 95
imp 11374 11384
imp 11385 95
imp 11386 95
all 11387
imp 11388 95
imp 11389 95
all 11390
imp 11391 95
= 1026 995
imp 11393 95
all 11394
imp 11395 95
imp 11396 95
imp 993 11397
imp 11398 95
imp 11399 298
imp 987 11400
all 11401
all 11402
imp 11403 95
imp 983 11404
imp 11405 95
imp 11406 95
all 11407
imp 11408 95
imp 11409 95
all 11410
imp 11411 95
all 11412
all 11413
spec 1018 8 1588
spec 11414 0 11415
spec 1016 252 11416
spec 11392 10018 11417
imp 11379 9860
all 11419
all 11420
* 368 507
s 11422
+ 11423 0
= 11424 11361
imp 11425 95
all 11426
imp 11427 95
+ 11366 11422
= 20 11429
imp 11430 95
all 11431
imp 11432 95
imp 11433 95
imp 11428 11434
imp 11435 95
imp 11436 95
imp 11421 11437
imp 11438 95
imp 11439 95
imp 363 11440
imp 11441 95
imp 11442 95
all 11443
imp 11444 95
imp 11445 95
all 11446
imp 11447 95
s 9844
= 175 11449
imp 11450 95
all 11451
imp 11452 95
imp 11453 9948
all 11454
all 11455
* 455 1026
s 11457
+ 11458 0
s 9926
* 11460 8
s 11461
= 11459 11462
imp 11463 95
all 11464
imp 11465 95
* 0 11462
+ 11467 11457
= 20 11468
imp 11469 95
all 11470
imp 11471 95
imp 11472 95
imp 11466 11473
imp 11474 95
imp 11475 95
imp 11456 11476
imp 11477 95
imp 11478 95
imp 363 11479
imp 11480 95
imp 11481 95
all 11482
imp 11483 95
imp 11484 95
all 11485
imp 11486 95
= 118 356
imp 11488 95
all 11489
imp 11490 95
imp 11491 95
imp 354 11492
imp 11493 95
= 231 291
imp 11495 95
all 11496
imp 11497 95
imp 11498 95
imp 289 11499
imp 11500 95
= 231 9852
imp 11502 95
all 11503
imp 11504 95
imp 11505 95
imp 9851 11506
imp 11507 95
imp 11501 11508
imp 11379 11509
all 11510
all 11511
= 118 11429
imp 11513 95
all 11514
imp 11515 95
imp 11516 95
imp 11428 11517
imp 11518 95
imp 11519 95
imp 11512 11520
imp 11521 95
imp 11522 95
imp 11494 11523
imp 11524 95
imp 11525 95
all 11526
imp 11527 95
spec 11485 8 1588
spec 11526 0 1588
* 57 118
s 11531
= 348 11532
imp 11533 95
all 11534
imp 11535 95
* 0 11532
+ 11537 57
= 133 11538
imp 11539 95
all 11540
imp 11541 95
imp 11542 95
imp 11536 11543
imp 11544 95
= 421 450
imp 11546 95
all 11547
imp 11548 95
= 421 9751
imp 11550 95
all 11551
imp 11552 95
* 57 133
s 11554
= 10 11555
imp 11556 95
all 11557
imp 11558 95
* 0 11555
+ 11560 8
= 231 11561
imp 11562 95
all 11563
imp 11564 95
imp 11565 95
imp 11559 11566
imp 11567 95
* 57 20
s 11569
= 10 11570
imp 11571 95
all 11572
imp 11573 95
* 0 11570
+ 11575 8
= 118 11576
imp 11577 95
all 11578
imp 11579 95
imp 11580 95
imp 11574 11581
imp 11582 95
imp 11568 11583
imp 11553 11584
spec 11349 1 1588
spec 11585 57 11586
spec 425 231 1588
mp 11549 11587 11588
mp 11545 11589 1588
mp 363 1588 11590
= 8 455
imp 11592 95
* 372 231
s 11594
= 1109 11595
imp 11596 95
all 11597
imp 11598 95
* 0 11595
+ 11600 1107
= 368 11601
imp 11602 95
all 11603
imp 11604 95
imp 11605 95
imp 11599 11606
imp 11607 95
+ 372 0
= 11609 9926
imp 11610 95
all 11611
imp 11612 95
s 252
+ 11614 0
= 11615 11375
imp 11616 95
all 11617
imp 11618 95
* 11614 368
s 11620
= 10 11621
imp 11622 95
all 11623
imp 11624 95
* 0 11621
+ 11626 8
= 455 11627
imp 11628 95
all 11629
imp 11630 95
imp 11631 95
imp 11625 11632
imp 11633 95
* 11614 133
s 11635
= 10 11636
imp 11637 95
all 11638
imp 11639 95
* 0 11636
+ 11641 8
= 231 11642
imp 11643 95
all 11644
imp 11645 95
imp 11646 95
imp 11640 11647
imp 11648 95
imp 11634 11649
imp 11619 11650
* 0 507
imp 1002 11346
imp 11453 11653
all 11654
spec 11655 9 1588
spec 11651 11652 11656
= 392 8
imp 11658 95
all 11659
imp 11660 95
= 11615 9
imp 11662 95
all 11663
imp 11664 95
imp 11661 11665
spec 181 9 1588
spec 11666 455 11667
mp 9790 11668 1588
mp 11613 11657 11669
= 392 1026
imp 11671 95
all 11672
imp 11673 95
* 252 368
s 11675
= 10 11676
imp 11677 95
all 11678
imp 11679 95
* 0 11676
+ 11681 8
= 455 11682
imp 11683 95
all 11684
imp 11685 95
imp 11686 95
imp 11680 11687
imp 11688 95
= 9847 11621
imp 11690 95
all 11691
imp 11692 95
+ 11626 9845
= 455 11694
imp 11695 95
all 11696
imp 11697 95
imp 11698 95
imp 11693 11699
imp 11700 95
imp 11689 11701
imp 11674 11702
* 372 455
s 11704
= 9935 11705
imp 11706 95
all 11707
imp 11708 95
* 0 11705
+ 11710 9933
= 507 11711
imp 11712 95
all 11713
imp 11714 95
imp 11715 95
imp 11709 11716
imp 11717 95
imp 1002 11718
imp 10144 11719
all 11720
spec 11721 8 1588
spec 11703 0 11722
mp 9790 11723 1588
all 11655
s 9932
= 175 11726
imp 11727 95
all 11728
imp 11729 95
imp 11730 1036
all 11731
all 11732
= 392 11375
imp 11734 95
all 11735
imp 11736 95
imp 339 11689
imp 11737 11738
imp 11733 11739
s 10217
= 175 11741
imp 11742 95
all 11743
imp 11744 95
* 174 1026
s 11746
= 10 11747
imp 11748 95
all 11749
imp 11750 95
* 0 11747
+ 11752 8
= 9844 11753
imp 11754 95
all 11755
imp 11756 95
imp 11757 95
imp 11751 11758
imp 11759 95
imp 11760 1002
imp 11745 11761
all 11762
all 11763
imp 11346 1002
imp 11453 11765
imp 11764 11766
all 11767
* 174 9844
s 11769
= 10 11770
imp 11771 95
all 11772
imp 11773 95
* 0 11770
+ 11775 8
= 9932 11776
imp 11777 95
all 11778
imp 11779 95
imp 11780 95
imp 11774 11781
imp 11782 95
imp 11783 1035
imp 892 11784
all 11785
all 11786
imp 907 1035
imp 1043 11788
imp 11787 11789
all 11790
all 11791
* 174 9932
s 11793
= 10 11794
imp 11795 95
all 11796
imp 11797 95
* 0 11794
+ 11799 8
= 10217 11800
imp 11801 95
all 11802
imp 11803 95
imp 11804 95
imp 11798 11805
imp 11806 95
= 9844 900
imp 11808 95
all 11809
imp 11810 95
imp 11811 95
imp 898 11812
imp 11813 95
imp 11807 11814
imp 892 11815
all 11816
all 11817
= 507 948
imp 11819 95
all 11820
imp 11821 95
imp 11822 95
imp 946 11823
imp 11824 95
imp 11825 11760
imp 1043 11826
imp 11818 11827
all 11828
all 11829
all 11830
* 174 10217
s 11832
= 10 11833
imp 11834 95
all 11835
imp 11836 95
* 0 11833
+ 11838 8
= 10360 11839
imp 11840 95
all 11841
imp 11842 95
imp 11843 95
imp 11837 11844
imp 11845 95
imp 11846 907
imp 892 11847
all 11848
all 11849
imp 1050 11783
imp 1043 11851
imp 11850 11852
all 11853
all 11854
all 11855
all 11856
= 10433 1028
imp 11858 95
all 11859
imp 11860 95
imp 11861 95
imp 1025 11862
imp 11863 95
imp 11864 907
imp 892 11865
all 11866
all 11867
= 10217 900
imp 11869 95
all 11870
imp 11871 95
imp 11872 95
imp 898 11873
imp 11874 95
imp 1050 11875
imp 1043 11876
imp 11868 11877
all 11878
all 11879
all 11880
all 11881
all 11882
spec 1059 231 1588
spec 11883 133 11884
spec 11857 118 11885
spec 11831 20 11886
spec 11792 9751 11887
spec 11768 8 11888
spec 11740 0 11889
mp 11725 11890 1588
mp 11299 11891 1588
mp 298 11892 1588
mp 11346 11724 11893
mp 11608 11670 11894
intro 11895
= 28 507
imp 11897 95
all 11898
imp 11899 95
imp 1593 95
imp 11901 11661
imp 127 11902
spec 216 8 1588
spec 11903 455 11904
= 392 9
imp 11906 95
all 11907
imp 11908 95
imp 11909 127
spec 707 8 1588
spec 11910 455 11911
mp 11299 11912 1588
mp 11900 11905 11913
mp 11593 11914 1588
mp 9790 11896 11915
mp 1121 1588 11916
intro 11917
* 20 9844
s 11919
+ 11920 0
s 9
* 11922 133
s 11923
= 11921 11924
imp 11925 95
all 11926
imp 11927 95
* 0 11924
+ 11929 11919
= 231 11930
imp 11931 95
all 11932
imp 11933 95
imp 11934 95
imp 11928 11935
imp 11936 95
subst 9980 8 455 1588 9982
s 11375
* 11939 133
s 11940
= 9847 11941
imp 11942 95
all 11943
imp 11944 95
* 0 11941
+ 11946 9845
= 231 11947
imp 11948 95
all 11949
imp 11950 95
imp 11951 95
imp 11945 11952
imp 11953 95
* 9926 118
s 11955
= 10 11956
imp 11957 95
all 11958
imp 11959 95
* 0 11956
+ 11961 8
= 133 11962
imp 11963 95
all 11964
imp 11965 95
imp 11966 95
imp 11960 11967
imp 11968 95
+ 9751 0
= 11970 11956
imp 11971 95
all 11972
imp 11973 95
+ 11961 455
= 133 11975
imp 11976 95
all 11977
imp 11978 95
imp 11979 95
imp 11974 11980
imp 11981 95
+ 9926 0
* 11375 133
s 11984
= 11983 11985
imp 11986 95
all 11987
imp 11988 95
* 0 11985
+ 11990 507
= 231 11991
imp 11992 95
all 11993
imp 11994 95
imp 11995 95
imp 11989 11996
imp 11997 95
= 10 11985
imp 11999 95
all 12000
imp 12001 95
+ 11990 8
= 231 12003
imp 12004 95
all 12005
imp 12006 95
imp 12007 95
imp 12002 12008
imp 12009 95
= 455 0
imp 12010 12011
imp 11998 12012
* 11449 231
s 12014
= 175 12015
imp 12016 95
all 12017
imp 12018 95
* 0 12015
+ 12020 20
= 368 12021
imp 12022 95
all 12023
imp 12024 95
imp 12025 95
imp 12019 12026
imp 12027 95
= 10 12015
imp 12029 95
all 12030
imp 12031 95
+ 12020 8
= 368 12033
imp 12034 95
all 12035
imp 12036 95
imp 12037 95
imp 12032 12038
imp 12039 95
imp 12040 110
imp 12028 12041
all 12042
= 175 11676
imp 12044 95
all 12045
imp 12046 95
+ 11681 20
= 455 12048
imp 12049 95
all 12050
imp 12051 95
imp 12052 95
imp 12047 12053
imp 12054 95
imp 11689 110
imp 12055 12056
all 12057
all 12058
= 507 320
imp 12060 95
all 12061
imp 12062 95
imp 12063 95
imp 318 12064
imp 12065 95
= 507 332
imp 12067 95
all 12068
imp 12069 95
imp 12070 95
imp 331 12071
imp 12072 95
imp 12073 110
imp 12066 12074
all 12075
all 12076
all 12077
spec 345 118 1588
spec 12078 20 12079
spec 12059 455 12080
spec 12043 368 12081
spec 12013 0 12082
* 9926 231
s 12084
= 11970 12085
imp 12086 95
all 12087
imp 12088 95
* 0 12085
+ 12090 455
= 368 12091
imp 12092 95
all 12093
imp 12094 95
imp 12095 95
imp 12089 12096
imp 12097 95
= 11983 9926
imp 12099 95
all 12100
imp 12101 95
+ 11375 0
= 12103 11375
imp 12104 95
all 12105
imp 12106 95
* 11375 368
s 12108
= 10 12109
imp 12110 95
all 12111
imp 12112 95
* 0 12109
+ 12114 8
= 455 12115
imp 12116 95
all 12117
imp 12118 95
imp 12119 95
imp 12113 12120
imp 12121 95
imp 12122 12010
imp 12107 12123
spec 11655 455 1588
spec 12124 368 12125
spec 98 9751 1588
mp 12102 12126 12127
mp 12098 12128 1588
mp 11982 12083 12129
= 175 821
imp 12131 95
all 12132
imp 12133 95
* 0 821
+ 12135 20
= 231 12136
imp 12137 95
all 12138
imp 12139 95
imp 12140 95
imp 12134 12141
imp 12142 95
subst 12143 8 455 1588 1588
mp 11969 12130 12144
subst 11954 368 0 12145 1588
subst 11937 455 8 11938 12146
mp 1121 1588 12147
intro 12148
mp 11593 11918 12149
intro 12150
dne 12151
intro 12152
intro 12153
gen 12154
gen 12155
mp 11302 1588 12156
mp 11321 12157 1588
intro 12158
mp 11324 11591 12159
intro 12160
mp 11327 11530 12161
intro 12162
mp 11528 11529 12163
intro 12164
intro 12165
mp 11350 1588 1588
intro 12167
intro 12168
mp 11352 1588 12169
intro 12170
dne 12171
mp 11350 12166 12172
intro 12173
mp 11321 1588 1588
intro 12175
intro 12176
mp 11352 1588 12177
intro 12178
dne 12179
mp 11321 12174 12180
intro 12181
mp 11353 12182 1588
mp 11487 1588 12183
intro 12184
gen 12185
mp 11355 1588 12186
intro 12187
dne 12188
mp 11448 1588 12189
intro 12190
gen 12191
mp 11358 11418 12192
intro 12193
dne 12194
intro 12195
mp 983 1588 1588
intro 12197
intro 12198
mp 1065 1588 12199
intro 12200
dne 12201
mp 983 12196 12202
intro 12203
mp 1063 1588 1588
intro 12205
intro 12206
mp 1065 1588 12207
intro 12208
dne 12209
mp 1063 12204 12210
intro 12211
mp 1066 1588 1588
intro 12213
intro 12214
mp 1068 1588 12215
intro 12216
dne 12217
mp 1066 12212 12218
intro 12219
mp 363 1588 1588
intro 12221
intro 12222
mp 1068 1588 12223
intro 12224
dne 12225
mp 363 12220 12226
intro 12227
mp 1069 12228 1588
mp 11333 1588 12229
intro 12230
gen 12231
mp 1071 1588 12232
intro 12233
dne 12234
mp 11295 1588 12235
intro 12236
gen 12237
mp 1074 1588 12238
intro 12239
dne 12240
intro 12241
gen 12242
gen 12243
gen 12244
mp 1106 11268 12245
intro 12246
* 252 455
s 12248
= 10 12249
imp 12250 95
all 12251
imp 12252 95
* 0 12249
+ 12254 8
= 507 12255
imp 12256 95
all 12257
imp 12258 95
imp 12259 95
imp 12253 12260
imp 12261 95
imp 12262 95
all 12263
imp 1035 95
all 12265
imp 12266 95
= 9844 291
imp 12268 95
all 12269
imp 12270 95
imp 12271 95
imp 289 12272
imp 12273 95
imp 12274 95
all 12275
imp 12276 95
all 12277
spec 448 368 1588
spec 12278 231 12279
spec 12267 8 12280
= 175 12249
imp 12282 95
all 12283
imp 12284 95
+ 12254 20
= 507 12286
imp 12287 95
all 12288
imp 12289 95
imp 12290 95
imp 12285 12291
imp 12292 95
* 229 507
s 12294
= 10 12295
imp 12296 95
all 12297
imp 12298 95
* 0 12295
+ 12300 8
= 1026 12301
imp 12302 95
all 12303
imp 12304 95
imp 12305 95
imp 12299 12306
imp 12307 95
= 175 780
imp 12309 95
all 12310
imp 12311 95
* 0 780
+ 12313 20
= 368 12314
imp 12315 95
all 12316
imp 12317 95
imp 12318 95
imp 12312 12319
imp 12320 95
= 10 780
imp 12322 95
all 12323
imp 12324 95
+ 12313 8
= 368 12326
imp 12327 95
all 12328
imp 12329 95
imp 12330 95
imp 12325 12331
imp 12332 95
* 229 368
s 12334
= 175 12335
imp 12336 95
all 12337
imp 12338 95
* 0 12335
+ 12340 20
= 455 12341
imp 12342 95
all 12343
imp 12344 95
imp 12345 95
imp 12339 12346
imp 12347 95
= 10 12335
imp 12349 95
all 12350
imp 12351 95
+ 12340 8
= 455 12353
imp 12354 95
all 12355
imp 12356 95
imp 12357 95
imp 12352 12358
imp 12359 95
imp 12360 110
imp 12348 12361
* 232 455
s 12363
= 175 12364
imp 12365 95
all 12366
imp 12367 95
* 0 12364
+ 12369 20
= 507 12370
imp 12371 95
all 12372
imp 12373 95
imp 12374 95
imp 12368 12375
imp 12376 95
= 10 12364
imp 12378 95
all 12379
imp 12380 95
+ 12369 8
= 507 12382
imp 12383 95
all 12384
imp 12385 95
imp 12386 95
imp 12381 12387
imp 12388 95
imp 12389 110
imp 12377 12390
all 12391
* 252 507
s 12393
= 175 12394
imp 12395 95
all 12396
imp 12397 95
* 0 12394
+ 12399 20
= 1026 12400
imp 12401 95
all 12402
imp 12403 95
imp 12404 95
imp 12398 12405
imp 12406 95
= 10 12394
imp 12408 95
all 12409
imp 12410 95
+ 12399 8
= 1026 12412
imp 12413 95
all 12414
imp 12415 95
imp 12416 95
imp 12411 12417
imp 12418 95
imp 12419 110
imp 12407 12420
all 12421
all 12422
= 9844 320
imp 12424 95
all 12425
imp 12426 95
imp 12427 95
imp 318 12428
imp 12429 95
= 9844 332
imp 12431 95
all 12432
imp 12433 95
imp 12434 95
imp 331 12435
imp 12436 95
imp 12437 110
imp 12430 12438
all 12439
all 12440
all 12441
spec 345 231 1588
spec 12442 133 12443
spec 12423 20 12444
spec 12392 0 12445
spec 12362 8 12446
= 392 133
imp 12448 95
all 12449
imp 12450 95
= 230 231
imp 12452 95
all 12453
imp 12454 95
imp 12308 12360
imp 12455 12456
imp 987 11761
all 12458
spec 12459 20 1588
spec 12457 0 12460
mp 12451 12461 1588
mp 12262 12462 1588
mp 12333 12447 12463
mp 12321 12464 1588
subst 12308 0 8 12465 1588
mp 12293 1588 12466
intro 12467
gen 12468
mp 12264 12281 12469
intro 12470
dne 12471
intro 12472
intro 12473
intro 12474
gen 12475
gen 12476
gen 12477
gen 12478
gen 12479
gen 12480
gen 12481
mp 1060 12247 12482
intro 12483
imp 764 723
imp 684 12485
all 12486
+ 231 20
+ 12488 0
= 12489 8
imp 12490 95
all 12491
imp 12492 95
imp 12493 95
imp 12487 12494
imp 12495 95
imp 12496 95
imp 684 12497
imp 12498 95
imp 12499 95
all 12500
+ 368 118
+ 12502 0
= 12503 8
imp 12504 95
all 12505
imp 12506 95
imp 12507 95
imp 726 12508
imp 12509 95
imp 12510 95
imp 684 12511
imp 12512 95
imp 12513 95
all 12514
imp 12515 95
spec 736 119 1588
spec 12516 8 12517
imp 1035 298
imp 506 12519
all 12520
all 12521
imp 12522 95
imp 577 12523
imp 12524 95
imp 12525 95
all 12526
imp 12527 95
imp 12528 95
all 12529
imp 12530 95
imp 1002 955
imp 987 12532
all 12533
all 12534
imp 12535 95
all 12536
= 10028 8
imp 12538 95
all 12539
imp 12540 95
= 11 231
imp 12542 95
all 12543
imp 12544 95
imp 12545 723
imp 684 12546
all 12547
= 10974 8
imp 12549 95
all 12550
imp 12551 95
imp 1035 955
imp 506 12553
all 12554
all 12555
imp 12556 95
all 12557
imp 12558 95
imp 12552 12559
imp 12548 12560
imp 684 12561
+ 455 0
= 12563 8
imp 12564 95
all 12565
imp 12566 95
imp 11760 955
imp 892 12568
all 12569
all 12570
imp 12571 95
all 12572
imp 12573 95
imp 12567 12574
imp 726 12575
imp 684 12576
all 12577
+ 507 0
= 12579 8
imp 12580 95
all 12581
imp 12582 95
= 9932 900
imp 12584 95
all 12585
imp 12586 95
imp 12587 95
imp 898 12588
imp 12589 95
imp 12590 955
imp 892 12591
all 12592
all 12593
imp 12594 95
all 12595
imp 12596 95
imp 12583 12597
imp 726 12598
imp 684 12599
all 12600
all 12601
spec 968 133 1588
spec 12602 118 12603
spec 12578 20 12604
spec 12562 0 12605
mp 684 12606 1588
mp 12487 12607 1588
= 10028 12488
imp 12609 95
all 12610
imp 12611 95
= 10974 12502
imp 12613 95
all 12614
imp 12615 95
imp 12507 12552
imp 12616 12617
= 12563 20
imp 12619 95
all 12620
imp 12621 95
imp 114 12567
imp 12622 12623
all 12624
spec 131 133 1588
spec 12625 11016 12626
spec 12618 0 12627
= 11016 11016
spec 12610 8 1588
refl 11016
law 12631
mp 12629 12630 12632
intro 12633
mp 12612 12628 12634
mp 12493 12635 1588
mp 12541 12608 12636
= 1673 9795
imp 12638 95
all 12639
imp 12640 95
+ 9800 231
= 20 12642
imp 12643 95
all 12644
imp 12645 95
imp 12646 95
imp 12641 12647
imp 12648 95
imp 11760 298
imp 9790 12650
all 12651
all 12652
imp 12653 95
imp 12649 12654
imp 12655 95
imp 12656 95
all 12657
imp 12658 95
imp 12659 95
all 12660
imp 12661 95
* 232 118
s 12663
= 230 12664
imp 12665 95
all 12666
imp 12667 95
* 0 12664
+ 12669 133
= 8 12670
imp 12671 95
all 12672
imp 12673 95
imp 12674 95
imp 12668 12675
imp 12676 95
= 133 11339
imp 12678 95
all 12679
imp 12680 95
imp 12681 95
imp 11337 12682
imp 12683 95
= 118 11339
imp 12685 95
all 12686
imp 12687 95
imp 12688 95
imp 11337 12689
imp 12690 95
imp 12684 12691
imp 506 12692
all 12693
all 12694
imp 12695 95
imp 12677 12696
imp 12697 95
imp 12698 95
all 12699
imp 12545 812
imp 684 12701
all 12702
= 11 368
imp 12704 95
all 12705
imp 12706 95
imp 12707 878
imp 684 12708
all 12709
* 450 133
s 12711
= 175 12712
imp 12713 95
all 12714
imp 12715 95
* 0 12712
+ 12717 20
= 8 12718
imp 12719 95
all 12720
imp 12721 95
imp 12722 95
imp 12716 12723
imp 12724 95
= 231 900
imp 12726 95
all 12727
imp 12728 95
imp 12729 95
imp 898 12730
imp 12731 95
imp 12732 914
imp 9790 12733
all 12734
all 12735
imp 12736 95
imp 12725 12737
imp 12738 95
imp 12739 95
all 12740
imp 12741 95
imp 719 12742
imp 12710 12743
imp 874 12744
imp 719 768
imp 684 12746
all 12747
= 8 12314
imp 12749 95
all 12750
imp 12751 95
imp 12752 95
imp 12312 12753
imp 12754 95
= 368 995
imp 12756 95
all 12757
imp 12758 95
imp 12759 95
imp 993 12760
imp 12761 95
= 118 995
imp 12763 95
all 12764
imp 12765 95
imp 12766 95
imp 993 12767
imp 12768 95
imp 12762 12769
imp 892 12770
all 12771
all 12772
imp 12773 95
imp 12755 12774
imp 12775 95
imp 12776 95
all 12777
imp 12778 95
imp 764 12779
imp 12748 12780
imp 760 12781
all 12782
spec 930 0 1588
spec 929 8 12784
spec 12783 118 12785
spec 12745 20 12786
mp 680 12787 1588
mp 12703 12788 1588
= 12503 20
imp 12790 95
all 12791
imp 12792 95
= 119 12502
imp 12794 95
all 12795
imp 12796 95
+ 455 133
= 134 12798
imp 12799 95
all 12800
imp 12801 95
+ 12798 0
= 12803 8
imp 12804 95
all 12805
imp 12806 95
imp 12807 940
imp 12802 12808
= 10028 20
imp 12810 95
all 12811
imp 12812 95
imp 114 12541
imp 12813 12814
all 12815
spec 131 20 1588
spec 12816 12488 12817
spec 12809 8 12818
+ 20 231
= 12820 12488
spec 12795 231 1588
spec 10073 231 10074
mp 12821 12822 12823
intro 12824
mp 12797 12819 12825
mp 12793 12826 1588
mp 123 12789 12827
imp 11783 298
imp 10109 12829
all 12830
all 12831
imp 12832 95
imp 10128 12833
imp 12834 95
imp 12835 95
all 12836
imp 12837 95
imp 12838 95
all 12839
imp 12840 95
spec 12839 0 1588
imp 1035 12691
imp 506 12843
all 12844
all 12845
imp 12846 95
imp 12677 12847
imp 12848 95
spec 12657 20 1588
mp 12677 1588 1588
= 392 507
imp 12852 95
all 12853
imp 12854 95
= 231 11682
imp 12856 95
all 12857
imp 12858 95
imp 12859 95
imp 11680 12860
imp 12861 95
= 133 11682
imp 12863 95
all 12864
imp 12865 95
imp 12866 95
imp 11680 12867
imp 12868 95
imp 12862 12869
imp 12855 12870
= 231 995
imp 12872 95
all 12873
imp 12874 95
imp 12875 95
imp 993 12876
imp 12877 95
imp 12762 12878
imp 10109 12879
all 12880
spec 12881 8 1588
spec 12871 0 12882
mp 506 12883 1588
* 252 1026
s 12885
= 10 12886
imp 12887 95
all 12888
imp 12889 95
* 0 12886
+ 12891 8
= 9844 12892
imp 12893 95
all 12894
imp 12895 95
imp 12896 95
imp 12890 12897
imp 12898 95
imp 12899 12862
imp 12855 12900
imp 11783 12762
imp 10109 12902
all 12903
spec 12904 8 1588
spec 12901 0 12905
mp 506 12906 1588
mp 1035 12907 1588
mp 12684 12884 12908
intro 12909
intro 12910
gen 12911
gen 12912
mp 12846 12851 12913
intro 12914
mp 12849 12850 12915
intro 12916
mp 12659 12842 12917
intro 12918
intro 12919
mp 12695 1588 1588
intro 12921
intro 12922
mp 12697 1588 12923
intro 12924
dne 12925
mp 12695 12920 12926
intro 12927
intro 12851
intro 12929
mp 12697 1588 12930
intro 12931
dne 12932
mp 12677 12928 12933
intro 12934
mp 12698 12935 1588
mp 12841 1588 12936
intro 12937
gen 12938
mp 12700 12828 12939
intro 12940
dne 12941
mp 12662 1588 12942
intro 12943
gen 12944
mp 12537 12637 12945
intro 12946
dne 12947
intro 12948
mp 12493 1588 1588
intro 12950
intro 12951
mp 12495 1588 12952
intro 12953
dne 12954
mp 12493 12949 12955
intro 12956
mp 12487 1588 1588
intro 12958
intro 12959
mp 12495 1588 12960
intro 12961
dne 12962
mp 12487 12957 12963
intro 12964
mp 12496 1588 1588
intro 12966
intro 12967
mp 12498 1588 12968
intro 12969
dne 12970
mp 12496 12965 12971
intro 12972
mp 684 1588 1588
intro 12974
intro 12975
mp 12498 1588 12976
intro 12977
dne 12978
mp 684 12973 12979
intro 12980
mp 12499 12981 1588
mp 12531 1588 12982
intro 12983
gen 12984
mp 12501 12518 12985
intro 12986
dne 12987
gen 12988
gen 12989
gen 12990
gen 12991
mp 1019 12484 12992
intro 12993
= 175 133
imp 12995 95
all 12996
imp 12997 95
imp 1002 12691
imp 12998 12999
all 13000
all 13001
imp 13002 95
all 13003
imp 13004 95
imp 719 13005
all 13006
= 28 20
imp 13008 95
all 13009
imp 13010 95
spec 13006 8 1588
spec 98 8 1588
mp 13011 13012 13013
intro 13014
= 175 229
imp 13016 95
all 13017
imp 13018 95
imp 13019 12999
all 13020
all 13021
imp 13022 95
all 13023
imp 13024 95
imp 819 13025
imp 13006 13026
all 13027
= 5 20
imp 13029 95
all 13030
imp 13031 95
imp 367 956
all 13033
all 13034
imp 13035 95
all 13036
imp 13037 95
imp 13032 13038
ind 13006
= 1 291
imp 13041 95
all 13042
imp 13043 95
imp 13044 95
imp 289 13045
imp 13046 95
imp 11346 13047
imp 367 13048
all 13049
all 13050
spec 13036 1 1588
= 175 20
imp 13053 95
all 13054
imp 13055 95
spec 187 8 1588
= 392 1
imp 13058 95
all 13059
imp 13060 95
imp 103 11661
imp 13061 13062
= 230 20
imp 13064 95
all 13065
imp 13066 95
= 230 8
imp 13068 95
all 13069
imp 13070 95
imp 114 13071
imp 13067 13072
all 13073
spec 131 9 1588
spec 13074 1 13075
spec 13063 8 13076
mp 367 13077 1588
spec 103 8 1588
mp 13032 13078 13079
mp 13056 13057 13080
intro 13081
dne 13082
intro 13083
intro 13084
gen 13085
gen 13086
mp 13051 13052 13087
intro 13088
intro 13089
mp 13039 13040 13090
mp 719 1588 1588
= 175 232
imp 13093 95
all 13094
imp 13095 95
imp 1035 914
imp 13096 13097
all 13098
all 13099
imp 13100 95
all 13101
imp 13102 95
imp 11689 95
all 13104
imp 1002 95
all 13106
imp 13107 95
= 1026 291
imp 13109 95
all 13110
imp 13111 95
imp 13112 95
imp 289 13113
imp 13114 95
imp 13115 95
all 13116
imp 13117 95
all 13118
spec 448 231 1588
spec 13119 133 13120
spec 13108 8 13121
imp 11760 12769
imp 454 13123
all 13124
all 13125
imp 13126 95
all 13127
imp 13128 95
* 229 231
s 13130
= 175 13131
imp 13132 95
all 13133
imp 13134 95
* 0 13131
+ 13136 20
= 8 13137
imp 13138 95
all 13139
imp 13140 95
imp 13141 95
imp 13135 13142
imp 13143 95
imp 12878 12769
imp 987 13145
all 13146
all 13147
imp 13148 95
imp 13144 13149
imp 13150 95
imp 13151 95
all 13152
= 421 231
imp 13154 95
all 13155
imp 13156 95
= 65 368
imp 13158 95
all 13159
imp 13160 95
imp 12545 13161
imp 684 13162
all 13163
* 232 368
s 13165
= 175 13166
imp 13167 95
all 13168
imp 13169 95
* 0 13166
+ 13171 20
= 8 13172
imp 13173 95
all 13174
imp 13175 95
imp 13176 95
imp 13170 13177
imp 13178 95
= 368 1028
imp 13180 95
all 13181
imp 13182 95
imp 13183 95
imp 1025 13184
imp 13185 95
= 118 1028
imp 13187 95
all 13188
imp 13189 95
imp 13190 95
imp 1025 13191
imp 13192 95
imp 13186 13193
imp 506 13194
all 13195
all 13196
imp 13197 95
imp 13179 13198
imp 13199 95
imp 13200 95
all 13201
imp 13202 95
imp 12545 13203
imp 13164 13204
imp 13157 13205
= 421 368
imp 13207 95
all 13208
imp 13209 95
= 65 455
imp 13211 95
all 13212
imp 13213 95
imp 719 13214
imp 684 13215
all 13216
= 8 12286
imp 13218 95
all 13219
imp 13220 95
imp 13221 95
imp 12285 13222
imp 13223 95
= 455 11753
imp 13225 95
all 13226
imp 13227 95
imp 13228 95
imp 11751 13229
imp 13230 95
= 118 11753
imp 13232 95
all 13233
imp 13234 95
imp 13235 95
imp 11751 13236
imp 13237 95
imp 13231 13238
imp 892 13239
all 13240
all 13241
imp 13242 95
imp 13224 13243
imp 13244 95
imp 13245 95
all 13246
imp 13247 95
imp 12707 13248
imp 13217 13249
imp 13210 13250
all 13251
= 507 900
imp 13253 95
all 13254
imp 13255 95
imp 13256 95
imp 898 13257
imp 13258 95
imp 13259 914
imp 892 13260
all 13261
all 13262
imp 13263 95
imp 888 13264
imp 13265 95
imp 13266 95
all 13267
imp 13268 95
imp 719 13269
imp 881 13270
imp 874 13271
all 13272
all 13273
spec 930 8 1588
spec 13274 118 13275
spec 13252 20 13276
spec 13206 0 13277
mp 760 13278 1588
= 11 455
imp 13280 95
all 13281
imp 13282 95
imp 13283 13161
imp 684 13284
spec 13285 0 1588
mp 684 13286 1588
= 134 368
imp 13288 95
all 13289
imp 13290 95
= 28 231
imp 13292 95
all 13293
imp 13294 95
imp 12541 114
imp 13295 13296
spec 131 0 1588
spec 130 118 13298
spec 13297 231 13299
mp 764 13300 1588
mp 13291 13301 1588
mp 12707 13287 13302
intro 13303
intro 13304
gen 13305
mp 771 13279 13306
= 12563 133
imp 13308 95
all 13309
imp 13310 95
imp 12583 114
imp 11900 13312
spec 130 368 13298
spec 13313 118 13314
* 229 455
s 13316
= 10 13317
imp 13318 95
all 13319
imp 13320 95
* 0 13317
+ 13322 8
= 507 13323
imp 13324 95
all 13325
imp 13326 95
imp 13327 95
imp 13321 13328
imp 13329 95
= 11 507
imp 13331 95
all 13332
imp 13333 95
imp 13330 13334
= 11 1026
imp 13336 95
all 13337
imp 13338 95
imp 1035 13339
all 13340
= 11 9844
imp 13342 95
all 13343
imp 13344 95
imp 12274 13345
all 13346
all 13347
spec 935 368 1588
spec 13348 231 13349
spec 13341 20 13350
spec 13335 0 13351
mp 11689 13352 1588
mp 13283 13315 13353
mp 13311 13354 1588
mp 764 13307 13355
imp 11783 13193
imp 9755 13357
all 13358
all 13359
imp 13360 95
all 13361
imp 13362 95
spec 13361 0 1588
= 8 231
imp 13365 95
= 392 455
imp 13367 95
all 13368
imp 13369 95
= 368 12412
imp 13371 95
all 13372
imp 13373 95
imp 13374 95
imp 12411 13375
imp 13376 95
= 133 12412
imp 13378 95
all 13379
imp 13380 95
imp 13381 95
imp 12411 13382
imp 13383 95
imp 13377 13384
imp 13370 13385
= 231 11753
imp 13387 95
all 13388
imp 13389 95
imp 13390 95
imp 11751 13391
imp 13392 95
imp 13231 13393
imp 9790 13394
all 13395
spec 13396 8 1588
spec 13386 0 13397
mp 987 13398 1588
* 252 9844
s 13400
= 10 13401
imp 13402 95
all 13403
imp 13404 95
* 0 13401
+ 13406 8
= 9932 13407
imp 13408 95
all 13409
imp 13410 95
imp 13411 95
imp 13405 13412
imp 13413 95
imp 13414 13377
imp 13370 13415
imp 11807 13231
imp 9790 13417
all 13418
spec 13419 8 1588
spec 13416 0 13420
mp 987 13421 1588
mp 11760 13422 1588
mp 12878 13399 13423
intro 13424
= 28 368
imp 13426 95
all 13427
imp 13428 95
spec 11903 231 11904
spec 11910 231 11911
mp 454 13431 1588
mp 13429 13430 13432
mp 13366 13433 1588
mp 987 13425 13434
mp 12769 1588 13435
intro 13436
* 9 507
s 13438
= 175 13439
imp 13440 95
all 13441
imp 13442 95
* 0 13439
+ 13444 20
= 133 13445
imp 13446 95
all 13447
imp 13448 95
imp 13449 95
imp 13443 13450
imp 13451 95
subst 9980 8 231 1588 9982
* 450 1026
s 13454
= 10 13455
imp 13456 95
all 13457
imp 13458 95
* 0 13455
+ 13460 8
= 9844 13461
imp 13462 95
all 13463
imp 13464 95
imp 13465 95
imp 13459 13466
imp 13467 95
* 9751 507
s 13469
= 10 13470
imp 13471 95
all 13472
imp 13473 95
* 0 13470
+ 13475 8
= 133 13476
imp 13477 95
all 13478
imp 13479 95
imp 13480 95
imp 13474 13481
imp 13482 95
= 230 13455
imp 13484 95
all 13485
imp 13486 95
+ 13460 133
= 9844 13488
imp 13489 95
all 13490
imp 13491 95
imp 13492 95
imp 13487 13493
imp 13494 95
* 9751 9844
s 13496
= 1673 13497
imp 13498 95
all 13499
imp 13500 95
* 0 13497
+ 13502 231
= 9932 13503
imp 13504 95
all 13505
imp 13506 95
imp 13507 95
imp 13501 13508
imp 13509 95
= 10 13497
imp 13511 95
all 13512
imp 13513 95
+ 13502 8
= 9932 13515
imp 13516 95
all 13517
imp 13518 95
imp 13519 95
imp 13514 13520
imp 13521 95
= 133 0
imp 13522 13523
imp 13510 13524
* 9926 9932
s 13526
= 175 13527
imp 13528 95
all 13529
imp 13530 95
* 0 13527
+ 13532 20
= 10217 13533
imp 13534 95
all 13535
imp 13536 95
imp 13537 95
imp 13531 13538
imp 13539 95
= 10 13527
imp 13541 95
all 13542
imp 13543 95
+ 13532 8
= 10217 13545
imp 13546 95
all 13547
imp 13548 95
imp 13549 95
imp 13544 13550
imp 13551 95
imp 13552 110
imp 13540 13553
all 13554
* 252 10217
s 13556
= 175 13557
imp 13558 95
all 13559
imp 13560 95
* 0 13557
+ 13562 20
= 10360 13563
imp 13564 95
all 13565
imp 13566 95
imp 13567 95
imp 13561 13568
imp 13569 95
= 10 13557
imp 13571 95
all 13572
imp 13573 95
+ 13562 8
= 10360 13575
imp 13576 95
all 13577
imp 13578 95
imp 13579 95
imp 13574 13580
imp 13581 95
imp 13582 110
imp 13570 13583
all 13584
all 13585
= 10433 320
imp 13587 95
all 13588
imp 13589 95
imp 13590 95
imp 318 13591
imp 13592 95
= 10433 332
imp 13594 95
all 13595
imp 13596 95
imp 13597 95
imp 331 13598
imp 13599 95
imp 13600 110
imp 13593 13601
all 13602
all 13603
all 13604
spec 345 1026 1588
spec 13605 507 13606
spec 13586 231 13607
spec 13555 118 13608
spec 13525 0 13609
mp 13495 13610 1588
mp 13468 13611 1588
subst 13483 118 0 13612 1588
intro 13613
* 9 9844
s 13615
= 175 13616
imp 13617 95
all 13618
imp 13619 95
* 0 13616
+ 13621 20
= 9932 13622
imp 13623 95
all 13624
imp 13625 95
imp 13626 95
imp 13620 13627
imp 13628 95
= 0 368
refl 231
law 13631
subst 13630 231 8 13453 13632
subst 13629 8 231 13633 1588
mp 13468 13614 13634
subst 13452 231 8 13453 13635
mp 12769 1588 13636
intro 13637
mp 13366 13437 13638
intro 13639
dne 13640
intro 13641
intro 13642
gen 13643
gen 13644
mp 13126 13364 13645
intro 13646
intro 13647
mp 13148 1588 1588
intro 13649
intro 13650
mp 13150 1588 13651
intro 13652
dne 13653
mp 13148 13648 13654
intro 13655
mp 13144 1588 1588
intro 13657
intro 13658
mp 13150 1588 13659
intro 13660
dne 13661
mp 13144 13656 13662
intro 13663
mp 13151 13664 1588
mp 13363 1588 13665
intro 13666
gen 13667
mp 13153 13356 13668
intro 13669
dne 13670
mp 13129 1588 13671
intro 13672
gen 13673
mp 13105 13122 13674
intro 13675
dne 13676
mp 13103 1588 13677
intro 13678
gen 13679
mp 13004 13092 13680
intro 13681
dne 13682
intro 13683
= 28 174
imp 13685 95
all 13686
imp 13687 95
imp 192 114
imp 13688 13689
spec 130 199 13298
spec 13690 20 13691
spec 108 0 1588
mp 108 13692 13693
mp 819 13694 1588
mp 719 13684 13695
intro 13696
intro 13697
gen 13698
mp 13028 13091 13699
mp 13007 13015 13700
intro 13701
intro 13702
intro 13703
gen 13704
gen 13705
gen 13706
gen 13707
mp 969 12994 13708
intro 13709
mp 295 1588 1588
intro 13711
intro 13712
mp 297 1588 13713
intro 13714
dne 13715
+ 8 290
= 13717 133
spec 13293 290 1588
* 8 314
+ 20 13720
= 13721 0
= 0 231
refl 133
law 13724
subst 13723 133 291 1588 13725
= 28 45
spec 18 8 1588
spec 13727 290 13728
subst 13722 291 133 13726 13729
mp 13718 13719 13730
intro 13731
mp 13295 1588 13732
intro 13733
gen 13734
mp 294 13716 13735
intro 13736
dne 13737
intro 13738
gen 13739
gen 13740
gen 13741
gen 13742
mp 936 13710 13743
intro 13744
= 10 133
imp 13746 95
all 13747
imp 13748 95
* 9 231
s 13750
* 13751 0
* 13131 20
s 13753
= 13752 13754
imp 13755 95
all 13756
imp 13757 95
imp 13749 13758
all 13759
imp 13760 95
all 13761
imp 210 768
imp 684 13763
all 13764
* 9 368
s 13766
* 13767 0
* 11676 20
s 13769
= 13768 13770
imp 13771 95
all 13772
imp 13773 95
imp 819 13774
all 13775
imp 13776 95
all 13777
imp 13778 95
imp 13765 13779
imp 760 13780
spec 836 20 1588
spec 13781 8 13782
mp 874 13783 1588
mp 881 13784 1588
= 392 13131
imp 13786 95
all 13787
imp 13788 95
+ 13136 118
= 8 13790
imp 13791 95
all 13792
imp 13793 95
imp 13794 95
imp 13789 13795
imp 13796 95
imp 1002 12769
imp 987 13798
all 13799
all 13800
imp 13801 95
imp 13797 13802
imp 13803 95
imp 13804 95
all 13805
imp 13806 95
* 314 8
s 13808
* 313 231
+ 13810 20
* 13809 13811
+ 231 13812
= 13813 320
imp 13814 95
all 13815
imp 13816 95
imp 13817 95
imp 318 13818
imp 13819 95
* 13166 118
s 13821
* 13165 455
+ 13823 133
* 13822 13824
+ 455 13825
= 13826 900
imp 13827 95
all 13828
imp 13829 95
imp 13830 95
imp 898 13831
imp 13832 95
imp 907 13833
imp 892 13834
all 13835
all 13836
imp 13837 95
imp 13820 13838
imp 13839 95
s 299
* 284 133
+ 13842 8
* 13841 13843
+ 133 13844
spec 13805 13845 1588
= 28 313
imp 13847 95
all 13848
imp 13849 95
imp 127 11909
spec 181 8 1588
spec 13851 284 13852
= 134 313
imp 13854 95
all 13855
imp 13856 95
= 28 133
imp 13858 95
all 13859
imp 13860 95
= 119 231
imp 13862 95
all 13863
imp 13864 95
imp 12541 127
imp 13865 13866
spec 1587 118 1589
spec 13867 284 13868
mp 13861 13869 1588
+ 11554 0
= 13871 313
imp 13872 95
all 13873
imp 13874 95
= 134 11554
imp 13876 95
all 13877
imp 13878 95
* 57 231
= 10028 13880
imp 13881 95
all 13882
imp 13883 95
+ 13880 0
= 13885 8
imp 13886 95
all 13887
imp 13888 95
imp 13889 12541
imp 13884 13890
= 10974 20
imp 13892 95
all 13893
imp 13894 95
imp 114 12552
imp 13895 13896
all 13897
spec 131 118 1588
spec 13898 11531 13899
spec 13891 284 13900
= 118 11531
imp 13523 12541
spec 116 118 1588
spec 13903 11531 13904
= 0 11554
spec 62 118 1588
refl 11531
law 13908
subst 13906 11531 118 13907 13909
mp 13902 13905 13910
mp 13879 13901 13911
= 134 133
imp 13913 95
all 13914
imp 13915 95
= 421 252
imp 13917 95
all 13918
imp 13919 95
= 421 229
imp 13921 95
all 13922
imp 13923 95
= 13885 237
imp 13925 95
all 13926
imp 13927 95
imp 12541 13928
imp 13924 13929
= 421 232
imp 13931 95
all 13932
imp 13933 95
+ 11569 0
= 13935 527
imp 13936 95
all 13937
imp 13938 95
imp 114 13939
imp 13934 13940
all 13941
= 13935 154
imp 13943 95
all 13944
imp 13945 95
imp 114 13946
imp 874 13947
all 13948
all 13949
spec 163 57 1588
spec 13950 174 13951
spec 13942 118 13952
spec 13930 118 13953
spec 425 20 1588
mp 13920 13954 13955
spec 98 118 1588
mp 13916 13956 13957
mp 13875 13912 13958
mp 13857 13870 13959
mp 13850 13853 13960
mp 318 1588 13961
* 0 13843
+ 13963 133
* 13964 285
+ 13965 8
= 13845 13966
spec 13815 13964 1588
s 851
* 13969 13811
+ 231 13970
* 0 13811
+ 13972 231
* 13973 314
+ 13974 20
= 13971 13975
* 13131 0
s 13977
* 13130 368
+ 13979 8
* 13978 13980
+ 368 13981
* 0 13980
+ 13983 368
* 13984 13131
+ 13985 8
= 13982 13986
all 13987
* 13166 0
s 13989
* 13165 20
+ 13991 8
* 13990 13992
+ 20 13993
* 0 13992
+ 13995 20
* 13996 13166
+ 13997 8
= 13994 13998
all 13999
all 14000
spec 849 284 1588
spec 14001 133 14002
spec 13988 8 14003
spec 13976 0 14004
mp 13967 13968 14005
intro 14006
mp 13817 13962 14007
intro 14008
mp 13820 1588 14009
* 894 0
= 14011 13825
imp 14012 95
all 14013
imp 14014 95
* 12249 0
= 14016 8
imp 14017 95
all 14018
imp 14019 95
+ 507 8
= 14021 12286
imp 14022 95
all 14023
imp 14024 95
imp 14025 95
imp 12285 14026
imp 14027 95
imp 14020 14028
imp 12293 14029
+ 13979 118
* 13754 14031
= 175 12295
imp 14033 95
all 14034
imp 14035 95
+ 12300 20
= 1026 14037
imp 14038 95
all 14039
imp 14040 95
imp 14041 95
imp 14036 14042
imp 14043 95
* 12295 0
= 14045 8
imp 14046 95
all 14047
imp 14048 95
+ 1026 8
= 14050 14037
imp 14051 95
all 14052
imp 14053 95
imp 14054 95
imp 14036 14055
imp 14056 95
imp 14049 14057
imp 14044 14058
all 14059
= 175 12886
imp 14061 95
all 14062
imp 14063 95
+ 12891 20
= 9844 14065
imp 14066 95
all 14067
imp 14068 95
imp 14069 95
imp 14064 14070
imp 14071 95
* 12886 0
= 14073 8
imp 14074 95
all 14075
imp 14076 95
+ 9844 8
= 14078 14065
imp 14079 95
all 14080
imp 14081 95
imp 14082 95
imp 14064 14083
imp 14084 95
imp 14077 14085
imp 14072 14086
all 14087
all 14088
= 9932 320
imp 14090 95
all 14091
imp 14092 95
imp 14093 95
imp 318 14094
imp 14095 95
+ 9932 8
= 14097 320
imp 14098 95
all 14099
imp 14100 95
imp 14101 95
imp 318 14102
imp 14103 95
imp 855 14104
imp 14096 14105
all 14106
all 14107
all 14108
spec 869 368 1588
spec 14109 231 14110
spec 14089 8 14111
spec 14060 0 14112
spec 14030 14032 14113
mp 907 14114 1588
= 14011 13822
imp 14116 95
all 14117
imp 14118 95
* 450 455
s 14120
* 14121 133
s 14122
= 14016 14123
imp 14124 95
all 14125
imp 14126 95
* 14123 8
= 14016 14128
imp 14129 95
all 14130
imp 14131 95
imp 14127 14132
= 14045 20
imp 14134 95
all 14135
imp 14136 95
= 14045 75
imp 14138 95
all 14139
imp 14140 95
imp 14137 14141
all 14142
spec 704 13751 1588
spec 14143 13754 14144
spec 14133 14031 14145
= 10 368
imp 14147 95
all 14148
imp 14149 95
* 9 455
s 14151
* 14152 0
= 14153 14123
imp 14154 95
all 14155
imp 14156 95
imp 14150 14157
spec 14158 8 1588
mp 892 14159 1588
mp 14119 14146 14160
mp 14015 14115 14161
intro 14162
intro 14163
gen 14164
gen 14165
mp 13837 14010 14166
intro 14167
mp 13840 13846 14168
intro 14169
mp 13807 1588 14170
intro 14171
gen 14172
mp 13762 13785 14173
intro 14174
dne 14175
intro 14176
intro 14177
intro 14178
gen 14179
gen 14180
gen 14181
gen 14182
mp 931 13745 14183
intro 14184
mp 318 1588 1588
intro 14186
intro 14187
mp 326 1588 14188
intro 14189
dne 14190
mp 318 1588 14191
mp 324 1588 1588
intro 14193
intro 14194
mp 326 1588 14195
intro 14196
dne 14197
+ 368 20
= 14199 13790
imp 14200 95
all 14201
imp 14202 95
= 13977 20
imp 14204 95
all 14205
+ 455 118
+ 13171 133
= 14207 14208
imp 14209 95
all 14210
imp 14211 95
* 11 13131
+ 14213 118
= 14199 14214
spec 14210 11 1588
* 21 13166
+ 14217 133
= 10072 14218
* 8 13131
+ 14220 118
= 0 455
refl 368
law 14223
subst 14222 368 14221 1588 14224
* 20 13166
+ 14226 133
+ 14227 0
= 14228 14218
= 0 118
* 13166 8
= 0 14231
refl 13977
law 14233
subst 14232 13977 20 1588 14234
refl 20
law 14236
subst 14230 20 13977 14235 14237
+ 14227 14231
= 14239 0
* 133 231
* 0 14241
* 8 14241
+ 645 118
+ 14243 14244
+ 8 14245
+ 9875 14246
+ 14242 14247
+ 0 14248
= 0 14218
= 14218 0
+ 14243 645
+ 8 14252
+ 9875 14253
+ 14242 14254
+ 0 14255
+ 14256 118
* 231 368
* 8 14258
* 20 14258
* 20 368
+ 14260 14261
+ 20 14262
+ 369 14263
+ 14259 14264
+ 8 14265
+ 14266 133
= 14267 0
+ 14255 118
+ 0 14269
+ 14265 133
+ 8 14271
= 14272 11
= 14271 0
+ 14254 118
+ 14242 14275
+ 14264 133
+ 14259 14277
+ 14259 0
= 14278 14279
= 14277 0
+ 14253 118
+ 9875 14282
+ 14263 133
+ 369 14284
+ 369 0
= 14285 14286
= 14284 0
+ 14252 118
+ 8 14289
+ 14262 133
+ 20 14291
= 14292 28
+ 14262 0
+ 14261 0
+ 14260 14295
= 14294 14296
* 368 455
* 118 14298
+ 14299 8
+ 14300 0
+ 14299 11
= 14301 14302
all 14303
spec 26 14243 1588
spec 14304 645 14305
spec 14297 118 14306
refl 14290
law 14308
subst 14293 14289 14245 14307 14309
+ 14263 0
+ 20 14294
= 14311 14312
+ 118 11
= 165 14314
all 14315
spec 26 8 1588
spec 14316 14252 14317
spec 14313 118 14318
subst 14288 14290 14246 14310 14319
refl 14283
law 14321
subst 14287 14282 14246 14320 14322
+ 14264 0
+ 369 14311
= 14324 14325
* 20 455
+ 14327 8
+ 14328 0
+ 14327 11
= 14329 14330
all 14331
spec 26 9875 1588
spec 14332 14253 14333
spec 14326 118 14334
subst 14281 14283 14247 14323 14335
refl 14276
law 14337
subst 14280 14275 14247 14336 14338
+ 14265 0
+ 14259 14324
= 14340 14341
* 20 14298
+ 14343 8
+ 14344 0
+ 14343 11
= 14345 14346
all 14347
spec 26 14242 1588
spec 14348 14254 14349
spec 14342 118 14350
subst 14274 14276 14248 14339 14351
refl 14270
law 14353
subst 14273 14269 14248 14352 14354
+ 14266 0
+ 8 14340
= 14356 14357
spec 26 0 1588
spec 25 14255 14359
spec 14358 118 14360
subst 14268 14270 14249 14355 14361
+ 0 133
= 14218 14363
= 14217 0
+ 14241 231
+ 57 14366
* 16 14367
+ 8 20
+ 14258 368
+ 57 14370
* 14369 14371
= 14372 0
+ 14242 9875
+ 0 14374
+ 14375 14253
+ 14259 369
+ 8 14377
+ 14378 14263
= 14379 0
+ 14374 14253
+ 0 14381
+ 14377 14263
+ 8 14383
= 14384 11
+ 14377 0
+ 14259 14286
= 14386 14387
spec 14348 9875 14349
spec 14388 14253 14389
refl 14382
law 14391
subst 14385 14381 14255 14390 14392
+ 14378 0
+ 8 14386
= 14394 14395
spec 25 14374 14359
spec 14396 14253 14397
subst 14380 14382 14256 14393 14398
* 0 14367
* 8 14367
+ 14400 14401
* 8 14371
* 20 14371
+ 14403 14404
= 14405 0
+ 14375 14401
+ 14378 14404
= 14408 14394
= 14404 0
* 8 57
* 8 14366
+ 14411 14412
* 20 57
* 20 14370
+ 14414 14415
= 14416 0
+ 8 14412
+ 20 14415
= 14419 28
+ 14258 0
* 20 14421
+ 14260 76
= 14422 14423
* 118 11
+ 154 693
= 14425 14426
all 14427
spec 80 8 1588
spec 14428 14241 14429
spec 14424 231 14430
refl 14418
law 14432
subst 14420 14412 14252 14431 14433
+ 0 14415
= 14416 14435
refl 14413
law 14437
subst 14436 14411 8 10683 14438
subst 14417 14418 14253 14434 14439
* 20 421
+ 14414 76
= 14441 14442
spec 14428 57 14429
spec 14443 14366 14444
subst 14410 14413 14253 14440 14445
refl 14407
law 14447
subst 14409 14401 14253 14446 14448
+ 0 14404
= 14405 14450
= 14403 0
* 0 14366
+ 58 14453
* 8 14370
+ 14411 14455
= 14456 0
+ 0 14453
+ 8 14455
= 14459 11
* 8 14421
+ 14259 65
= 14461 14462
spec 80 0 1588
spec 79 14241 14464
spec 14463 231 14465
refl 14458
law 14467
subst 14460 14453 14374 14466 14468
+ 0 14455
= 14456 14470
spec 59 0 1588
refl 14454
law 14473
subst 14471 58 0 14472 14474
subst 14457 14458 14375 14469 14475
* 8 421
+ 14411 65
= 14477 14478
spec 79 57 14464
spec 14479 14366 14480
subst 14452 14454 14375 14476 14481
refl 14402
law 14483
subst 14451 14400 14375 14482 14484
subst 14406 14407 14376 14449 14485
* 14369 0
+ 65 76
= 14487 14488
spec 86 0 1588
spec 85 8 14490
spec 14489 14367 14491
subst 14373 14402 14376 14486 14492
subst 14373 14376 14256 14399 14493
* 16 13131
* 14369 13166
= 14496 14487
= 13166 0
+ 14366 57
+ 14370 57
= 14500 0
+ 57 231
+ 14241 14502
+ 14258 421
+ 57 14421
= 14504 14505
+ 14298 11
+ 14298 0
+ 8 14508
= 14507 14509
all 14510
spec 37 14241 1588
spec 14511 57 14512
spec 14506 231 14513
+ 14241 11006
+ 368 57
+ 14258 14516
= 14517 14421
+ 0 368
= 10974 14519
spec 18 231 1588
spec 14520 57 14521
refl 14515
law 14523
subst 14518 11006 14502 14522 14524
+ 14370 0
+ 14258 10974
= 14526 14527
+ 14298 8
+ 14529 0
= 14530 14507
all 14531
spec 26 14241 1588
spec 14532 231 14533
spec 14528 57 14534
subst 14501 14515 14503 14525 14535
subst 14501 14503 14367 14514 14536
s 14366
= 0 14500
+ 14366 1
s 14540
+ 14370 1
s 14542
= 14543 199
add0 14366
law 14545
refl 14541
law 14547
subst 14544 14540 14366 14546 14548
addS 14366 1
law 14550
subst 14501 14541 14538 14549 14551
refl 14499
law 14553
subst 14539 14499 14538 14552 14554
= 13166 199
= 13165 0
* 10992 231
* 14502 368
= 14559 0
+ 231 14241
spec 14520 14241 14521
+ 13880 14241
* 57 368
+ 14564 14258
+ 0 14258
= 14565 14566
spec 62 231 1588
refl 14563
law 14569
subst 14567 13880 231 14568 14570
* 14502 0
+ 61 10041
= 14572 14573
+ 57 8
* 14575 0
+ 61 65
= 14576 14577
all 14578
spec 86 57 1588
spec 14579 133 14580
spec 14574 231 14581
subst 14560 14563 14561 14571 14582
subst 14560 14561 14366 14562 14583
= 13165 10749
= 232 0
= 0 11006
= 11006 0
+ 133 1
s 14589
= 10594 199
add0 133
law 14592
refl 14590
law 14594
subst 14591 14589 133 14593 14595
addS 133 1
law 14597
subst 14588 14590 229 14596 14598
refl 11004
law 14600
subst 14587 11004 229 14599 14601
subst 14586 11004 10992 11009 14602
refl 13130
law 14604
subst 14585 229 10992 14603 14605
subst 14557 14558 14366 14584 14606
refl 13131
law 14608
subst 14556 13130 14366 14607 14609
subst 14498 14538 14499 14555 14610
subst 14498 14499 14367 14537 14611
refl 14495
law 14613
subst 14497 13131 14367 14612 14614
= 14217 13171
spec 13727 0 13728
refl 14213
law 14618
subst 14616 11 16 14617 14619
subst 14365 14495 14368 14615 14620
subst 14365 14368 14256 14494 14621
refl 14214
law 14623
subst 14364 14213 14256 14622 14624
subst 14251 14257 14249 14362 14625
subst 14250 14214 14249 14626 14624
+ 14246 14375
+ 14261 133
+ 14260 14629
+ 20 14630
+ 14631 14378
= 14632 0
+ 9875 14245
+ 14242 14634
+ 0 14635
+ 8 14636
+ 369 14630
+ 14259 14638
+ 8 14639
+ 20 14640
= 14641 0
+ 8 14635
+ 0 14643
+ 20 14639
+ 8 14645
= 14646 11
= 14645 0
+ 8 14634
+ 14242 14649
+ 20 14638
+ 14259 14651
= 14652 14279
+ 20 14286
+ 369 28
= 14654 14655
+ 8 119
= 14314 14657
all 14658
spec 37 8 1588
spec 14659 9875 14660
spec 14656 14245 14661
refl 14650
law 14663
subst 14653 14649 14247 14662 14664
+ 20 14279
+ 14259 28
= 14666 14667
spec 14659 14242 14660
spec 14668 14634 14669
subst 14648 14650 14248 14665 14670
refl 14644
law 14672
subst 14647 14643 14248 14671 14673
spec 14659 0 14660
spec 35 14635 14675
subst 14642 14644 14249 14674 14676
+ 14245 14375
+ 8 14678
+ 14630 14378
+ 20 14680
= 14681 28
= 14680 0
+ 9875 14244
+ 14242 14684
+ 0 14685
+ 14243 14686
+ 369 14629
+ 14259 14688
+ 8 14689
+ 14260 14690
= 14691 0
+ 14243 14685
+ 0 14693
+ 14260 14689
+ 8 14695
= 14696 11
= 14695 0
+ 14243 14684
+ 14242 14699
+ 14260 14688
+ 14259 14701
= 14702 14279
+ 14260 14286
+ 14260 0
+ 369 14705
= 14704 14706
+ 14299 0
+ 8 14708
= 14302 14709
all 14710
spec 37 14243 1588
spec 14711 9875 14712
spec 14707 14244 14713
refl 14700
law 14715
subst 14703 14699 14634 14714 14716
+ 14260 14279
+ 14259 14705
= 14718 14719
spec 14711 14242 14712
spec 14720 14684 14721
subst 14698 14700 14635 14717 14722
refl 14694
law 14724
subst 14697 14693 14635 14723 14725
+ 14260 11
+ 8 14705
= 14727 14728
spec 14711 0 14712
spec 14729 14685 14730
subst 14692 14694 14636 14726 14731
+ 14244 14375
+ 14243 14733
+ 14629 14378
+ 14260 14735
= 14736 14705
= 14735 0
+ 9875 118
+ 14242 14739
+ 0 14740
+ 645 14741
+ 369 133
+ 14259 14743
+ 8 14744
+ 14261 14745
= 14746 0
+ 645 14740
+ 0 14748
+ 14261 14744
+ 8 14750
= 14751 11
= 14750 0
+ 645 14739
+ 14242 14754
+ 14261 14743
+ 14259 14756
= 14757 14279
+ 14261 14286
+ 369 14295
= 14759 14760
* 118 455
+ 14762 11
+ 14762 0
+ 8 14764
= 14763 14765
all 14766
spec 37 645 1588
spec 14767 9875 14768
spec 14761 118 14769
refl 14755
law 14771
subst 14758 14754 14684 14770 14772
+ 14261 14279
+ 14259 14295
= 14774 14775
spec 14767 14242 14768
spec 14776 14739 14777
subst 14753 14755 14685 14773 14778
refl 14749
law 14780
subst 14752 14748 14685 14779 14781
+ 14261 11
+ 8 14295
= 14783 14784
spec 14767 0 14768
spec 14785 14740 14786
subst 14747 14749 14686 14782 14787
+ 118 14375
+ 645 14789
+ 133 14378
+ 14261 14791
= 14792 14295
= 14791 0
+ 118 14374
+ 0 14795
+ 133 14377
+ 8 14797
= 14798 11
= 14797 0
+ 118 9875
+ 14242 14801
+ 133 369
+ 14259 14803
= 14804 14279
= 134 14363
spec 18 118 1588
spec 14806 9875 14807
refl 14802
law 14809
subst 14805 14801 14739 14808 14810
+ 133 14279
+ 14259 134
= 14812 14813
+ 231 11
+ 8 10028
= 14815 14816
all 14817
spec 37 118 1588
spec 14818 14242 14819
spec 14814 9875 14820
subst 14800 14802 14740 14811 14821
refl 14796
law 14823
subst 14799 14795 14740 14822 14824
spec 14818 0 14819
spec 10999 14374 14826
subst 14794 14796 14741 14825 14827
refl 14790
law 14829
subst 14793 14789 14741 14828 14830
+ 14629 0
+ 14261 134
= 14832 14833
+ 14762 8
+ 14835 0
= 14836 14763
all 14837
spec 26 645 1588
spec 14838 118 14839
spec 14834 14375 14840
subst 14738 14790 14742 14831 14841
subst 14738 14742 14686 14788 14842
refl 14734
law 14844
subst 14737 14733 14686 14843 14845
+ 14630 0
+ 14260 14832
= 14847 14848
spec 14304 14244 14305
spec 14849 14375 14850
subst 14683 14734 14687 14846 14851
subst 14683 14687 14636 14732 14852
refl 14679
law 14854
subst 14682 14678 14636 14853 14855
+ 14631 0
+ 20 14847
= 14857 14858
spec 14316 14245 14317
spec 14859 14375 14860
subst 14633 14679 14637 14856 14861
subst 14633 14637 14249 14677 14862
+ 14246 13977
+ 14631 14231
= 14865 14857
= 14231 0
* 14367 0
* 14371 8
= 14869 0
* 14366 0
+ 61 14871
* 14370 8
+ 349 14873
= 14874 0
+ 0 14871
+ 8 14873
= 14877 11
= 14873 0
* 14241 0
+ 14880 10041
* 14258 8
+ 14882 10059
= 14883 0
+ 14242 10041
+ 14259 10059
= 14886 14279
= 10060 10749
spec 72 231 1588
spec 14888 0 14889
refl 14885
law 14891
subst 14887 10041 9875 14890 14892
+ 0 10059
= 14883 14894
= 14882 0
* 133 9875
* 231 369
= 14898 0
* 9821 231
* 645 0
* 8 10041
= 14901 14902
spec 91 133 6573
spec 14903 231 14904
* 10880 231
* 10907 368
= 14907 10749
spec 10042 0 10043
refl 14906
law 14910
subst 14908 10880 9821 14909 14911
= 0 14907
* 10059 0
* 368 65
= 14914 14915
all 14916
spec 92 133 1588
spec 14917 0 14918
spec 10910 231 14919
subst 14913 14906 14897 14920 14911
subst 14899 14906 14900 14912 14921
subst 14899 14900 14242 14905 14922
* 133 10041
* 231 10059
= 14925 10041
refl 14924
law 14927
subst 14926 10041 9875 14890 14928
* 14258 0
* 231 10060
= 14930 14931
spec 14917 231 14918
spec 14932 0 14933
subst 14896 14924 14897 14929 14934
subst 14896 14897 14242 14923 14935
refl 14881
law 14937
subst 14895 14880 14242 14936 14938
subst 14884 14885 14374 14893 14939
* 14370 0
+ 14930 10060
= 14941 14942
* 14529 0
* 14298 0
+ 14945 65
= 14944 14946
all 14947
spec 86 14241 1588
spec 14948 231 14949
spec 14943 0 14950
subst 14879 14881 14374 14940 14951
refl 14876
law 14953
subst 14878 14871 14374 14952 14954
+ 0 14873
= 14874 14956
refl 14872
law 14958
subst 14957 61 0 7851 14959
subst 14875 14876 14375 14955 14960
* 14371 0
+ 61 14941
= 14962 14963
spec 14579 14366 14580
spec 14964 0 14965
subst 14870 14872 14375 14961 14966
= 14231 70
subst 14968 13131 14367 14612 14234
subst 14867 14868 14375 14967 14969
refl 14864
law 14971
subst 14866 13977 14375 14970 14972
+ 0 14231
= 14239 14974
= 14227 0
= 14227 14363
= 14226 0
= 14226 76
refl 14220
law 14980
subst 14979 13131 14367 14612 14981
subst 14978 14401 14253 14446 14982
refl 14221
law 14984
subst 14977 14220 14253 14983 14985
subst 14976 14282 14246 14320 14986
+ 14221 13977
refl 14988
law 14989
subst 14975 14221 14246 14987 14990
subst 14240 14864 14628 14973 14991
subst 14240 14628 14249 14863 14992
subst 14240 14249 14214 14627 14993
subst 14229 13977 20 14238 14994
subst 14219 14221 368 14225 14995
mp 14215 14216 14996
intro 14997
mp 14212 1588 14998
intro 14999
gen 15000
mp 14206 1588 15001
intro 15002
dne 15003
mp 14203 1588 15004
intro 15005
gen 15006
mp 323 14198 15007
intro 15008
dne 15009
mp 860 14192 15010
intro 15011
intro 15012
intro 15013
gen 15014
gen 15015
gen 15016
gen 15017
gen 15018
mp 870 14185 15019
intro 15020
+ 10184 20
* 970 15022
+ 118 15023
= 15024 0
* 8 118
* 0 15026
* 20 118
* 0 15028
* 118 118
* 20 15030
* 0 15031
+ 20 15028
+ 8 15033
+ 15032 15034
+ 15029 15035
+ 15027 15036
+ 70 15037
* 8 15022
+ 15039 118
* 15040 229
+ 15041 20
= 0 15042
= 15042 0
+ 15032 15033
+ 15029 15045
+ 15027 15046
+ 70 15047
+ 15048 8
* 8 10018
* 8 7852
* 133 133
* 118 15052
* 8 15053
+ 118 7852
+ 15054 15055
+ 15051 15056
+ 15050 15057
+ 6559 15058
+ 15059 20
= 15060 0
+ 15047 8
+ 70 15062
+ 15058 20
+ 6559 15064
+ 6559 0
= 15065 15066
= 15064 0
+ 15046 8
+ 15027 15069
+ 15057 20
+ 15050 15071
+ 15050 0
= 15072 15073
= 15071 0
+ 15045 8
+ 15029 15076
+ 15056 20
+ 15051 15078
+ 15051 0
= 15079 15080
= 15078 0
+ 15033 8
+ 15032 15083
+ 15055 20
+ 15054 15085
+ 15054 0
= 15086 15087
= 15085 0
+ 8 15028
+ 20 15090
+ 118 28
+ 20 119
= 15092 15093
spec 11000 8 11001
spec 15094 15028 15095
+ 15028 8
+ 20 15097
+ 7852 20
+ 118 15099
= 15100 119
+ 7852 0
+ 0 7852
= 15102 15103
spec 18 15028 1588
spec 15104 8 15105
refl 15098
law 15107
subst 15101 15097 15090 15106 15108
+ 15055 0
+ 118 15102
= 15110 15111
spec 11019 15028 11020
spec 15112 8 15113
subst 15089 15098 15091 15109 15114
subst 15089 15091 15034 15096 15115
refl 15084
law 15117
subst 15088 15083 15034 15116 15118
+ 15056 0
+ 15054 15110
= 15120 15121
* 231 231
* 133 15123
* 20 15124
+ 15125 8
+ 15126 0
+ 15125 11
= 15127 15128
all 15129
spec 26 15032 1588
spec 15130 15033 15131
spec 15122 8 15132
subst 15082 15084 15035 15119 15133
refl 15077
law 15135
subst 15081 15076 15035 15134 15136
+ 15057 0
+ 15051 15120
= 15138 15139
* 20 14241
+ 15141 8
+ 15142 0
+ 15141 11
= 15143 15144
all 15145
spec 26 15029 1588
spec 15146 15045 15147
spec 15140 8 15148
subst 15075 15077 15036 15137 15149
refl 15070
law 15151
subst 15074 15069 15036 15150 15152
+ 15058 0
+ 15050 15138
= 15154 15155
* 20 1076
+ 15157 8
+ 15158 0
+ 15157 11
= 15159 15160
all 15161
spec 26 15027 1588
spec 15162 15046 15163
spec 15156 8 15164
subst 15068 15070 15037 15153 15165
refl 15063
law 15167
subst 15067 15062 15037 15166 15168
+ 15059 0
+ 6559 15154
= 15170 15171
+ 15097 0
+ 15028 11
= 15173 15174
all 15175
spec 26 70 1588
spec 15176 15047 15177
spec 15172 8 15178
subst 15061 15063 15038 15169 15179
= 15042 45
= 15041 0
+ 15029 20
+ 70 15183
* 15184 10024
+ 15051 118
+ 6559 15186
* 15187 10992
= 15188 0
+ 70 15027
+ 15190 15046
+ 6559 15050
+ 15192 0
+ 6559 15073
= 15193 15194
spec 15176 15027 15177
spec 15195 15046 15196
* 70 10024
* 15183 10024
+ 15198 15199
* 6559 10992
* 15186 10992
+ 15201 15202
= 15203 0
+ 15190 15199
+ 15192 15202
= 15206 15193
= 15202 0
+ 15029 15032
+ 15209 15033
+ 15051 15054
+ 15211 0
+ 15051 15087
= 15212 15213
spec 15146 15032 15147
spec 15214 15033 15215
* 15029 10024
* 20 10024
+ 15217 15218
* 15051 10992
* 118 10992
+ 15220 15221
= 15222 0
+ 15209 15218
+ 15211 15221
= 15225 15212
= 15221 0
+ 14414 15028
* 118 57
+ 15229 7852
= 15230 15103
spec 59 20 1588
refl 15228
law 15233
subst 15231 14414 20 15232 15234
* 118 421
+ 15229 693
= 15236 15237
* 133 11
+ 10875 10880
= 15239 15240
all 15241
spec 80 20 1588
spec 15242 57 15243
spec 15238 118 15244
subst 15227 15228 15033 15235 15245
refl 15224
law 15247
subst 15226 15218 15033 15246 15248
+ 0 15221
= 15222 15250
= 15220 0
* 15029 57
* 15029 118
+ 15253 15254
* 15051 57
* 15051 133
+ 15256 15257
= 15258 0
+ 15029 15254
+ 15051 15257
= 15261 15080
= 15257 0
* 15028 118
* 0 15264
* 7852 133
* 8 15266
= 15267 65
* 7852 0
* 118 10880
= 15269 15270
all 10906
spec 92 20 1588
spec 15272 118 15273
spec 15271 118 15274
refl 15265
law 15276
subst 15268 15264 15031 15275 15277
* 15051 0
* 8 15269
= 15279 15280
spec 91 15028 6573
spec 15281 118 15282
subst 15263 15265 15032 15278 15283
refl 15260
law 15285
subst 15262 15254 15032 15284 15286
+ 0 15257
= 15258 15288
spec 59 15029 1588
refl 15255
law 15291
subst 15289 15253 15029 15290 15292
subst 15259 15260 15209 15287 15293
* 15051 421
+ 15256 15279
= 15295 15296
* 15141 11
* 15141 8
* 15141 0
+ 15299 15300
= 15298 15301
all 15302
spec 80 15029 1588
spec 15303 57 15304
spec 15297 118 15305
subst 15252 15255 15209 15294 15306
refl 15219
law 15308
subst 15251 15217 15209 15307 15309
subst 15223 15224 15210 15249 15310
* 15186 0
+ 15279 693
= 15312 15313
* 15142 0
+ 15300 65
= 15315 15316
all 15317
spec 86 15029 1588
spec 15318 20 15319
spec 15314 10024 15320
subst 15208 15219 15210 15311 15321
subst 15208 15210 15046 15216 15322
refl 15205
law 15324
subst 15207 15199 15046 15323 15325
+ 0 15202
= 15203 15327
= 15201 0
* 70 57
* 70 118
+ 15330 15331
* 6559 57
* 6559 133
+ 15333 15334
= 15335 0
+ 70 15331
+ 6559 15334
= 15338 15066
spec 6572 118 6574
refl 15337
law 15341
subst 15339 15331 15027 15340 15342
+ 0 15334
= 15335 15344
spec 59 70 1588
refl 15332
law 15347
subst 15345 15330 70 15346 15348
subst 15336 15337 15190 15343 15349
* 6559 421
+ 15333 6570
= 15351 15352
* 15028 11
* 15028 8
* 15028 0
+ 15355 15356
= 15354 15357
all 15358
spec 80 70 1588
spec 15359 57 15360
spec 15353 118 15361
subst 15329 15332 15190 15350 15362
refl 15200
law 15364
subst 15328 15198 15190 15363 15365
subst 15204 15205 15191 15326 15366
* 15187 0
+ 6570 15312
= 15368 15369
* 15097 0
+ 15356 65
= 15371 15372
all 15373
spec 86 70 1588
spec 15374 15183 15375
spec 15370 10024 15376
subst 15189 15200 15191 15367 15377
subst 15189 15191 15048 15197 15378
* 15184 252
* 15187 229
= 15381 15368
= 229 0
spec 14806 57 14807
= 0 11004
= 11004 0
= 14590 199
add0 118
law 15388
refl 10082
law 15390
subst 15387 10081 118 15389 15391
addS 118 1
law 15393
subst 15386 10082 252 15392 15394
refl 10076
law 15396
subst 15385 10076 252 15395 15397
subst 15383 10076 10024 15384 15398
refl 15380
law 15400
subst 15382 252 10024 15399 15401
* 0 229
= 15041 15403
= 15040 0
+ 70 15029
+ 15406 20
+ 6559 15051
+ 15408 0
+ 6559 15080
= 15409 15410
spec 15176 15029 15177
spec 15411 20 15412
= 15040 10072
= 15039 0
* 0 15090
* 8 28
+ 6559 65
= 15417 15418
spec 79 8 14464
spec 15419 15028 15420
= 15039 65
= 15022 0
= 15022 45
spec 10897 20 10898
refl 839
law 15426
subst 15424 749 15028 15425 15427
subst 15423 15097 15090 15106 15428
refl 842
law 15430
subst 15422 839 15090 15429 15431
subst 15415 15416 15406 15421 15432
refl 843
law 15434
subst 15414 842 15406 15433 15435
subst 15405 15407 15184 15413 15436
refl 844
law 15438
subst 15404 843 15184 15437 15439
subst 15182 15380 15185 15402 15440
subst 15182 15185 15048 15379 15441
refl 845
law 15443
subst 15181 844 15048 15442 15444
subst 15044 15049 15038 15180 15445
subst 15043 845 15038 15446 15444
+ 15032 15090
+ 15029 15448
+ 15027 15449
+ 70 15450
+ 20 15451
+ 20 7852
+ 15054 15453
+ 15051 15454
+ 15050 15455
+ 6559 15456
+ 118 15457
= 15458 0
+ 20 15450
+ 70 15460
+ 118 15456
+ 6559 15462
= 15463 15066
= 15462 0
+ 20 15449
+ 15027 15466
+ 118 15455
+ 15050 15468
= 15469 15073
= 15468 0
+ 20 15448
+ 15029 15472
+ 118 15454
+ 15051 15474
= 15475 15080
= 15474 0
+ 15032 15091
+ 118 15453
+ 15054 15479
= 15480 15087
refl 15478
law 15482
subst 15481 15091 15034 15096 15483
+ 118 15087
+ 15054 119
= 15485 15486
spec 11000 15032 11001
spec 15487 15090 15488
subst 15477 15478 15035 15484 15489
refl 15473
law 15491
subst 15476 15472 15035 15490 15492
+ 118 15080
+ 15051 119
= 15494 15495
spec 11000 15029 11001
spec 15496 15448 15497
subst 15471 15473 15036 15493 15498
refl 15467
law 15500
subst 15470 15466 15036 15499 15501
+ 118 15073
+ 15050 119
= 15503 15504
spec 11000 15027 11001
spec 15505 15449 15506
subst 15465 15467 15037 15502 15507
refl 15461
law 15509
subst 15464 15460 15037 15508 15510
+ 118 15066
+ 6559 119
= 15512 15513
spec 11000 70 11001
spec 15514 15450 15515
subst 15459 15461 15038 15511 15516
= 15024 119
= 15023 0
+ 0 554
+ 57 15520
* 15521 15090
+ 8 10890
+ 57 15523
* 15524 15453
= 15525 0
+ 15027 15209
+ 70 15527
+ 15090 15528
+ 15050 15211
+ 6559 15530
+ 15453 15531
= 15532 0
+ 15032 15028
+ 15029 15534
+ 15027 15535
+ 70 15536
+ 8 15537
+ 15054 7852
+ 15051 15539
+ 15050 15540
+ 6559 15541
+ 20 15542
= 15543 0
+ 8 15536
+ 70 15545
+ 20 15541
+ 6559 15547
= 15548 15066
= 15547 0
+ 8 15535
+ 15027 15551
+ 20 15540
+ 15050 15553
= 15554 15073
= 15553 0
+ 8 15534
+ 15029 15557
+ 20 15539
+ 15051 15559
= 15560 15080
+ 20 15087
+ 15054 28
= 15562 15563
spec 14659 15032 14660
spec 15564 15028 15565
refl 15558
law 15567
subst 15561 15557 15448 15566 15568
+ 20 15080
+ 15051 28
= 15570 15571
spec 14659 15029 14660
spec 15572 15534 15573
subst 15556 15558 15449 15569 15574
refl 15552
law 15576
subst 15555 15551 15449 15575 15577
+ 20 15073
+ 15050 28
= 15579 15580
spec 14659 15027 14660
spec 15581 15535 15582
subst 15550 15552 15450 15578 15583
refl 15546
law 15585
subst 15549 15545 15450 15584 15586
+ 20 15066
+ 6559 28
= 15588 15589
spec 14659 70 14660
spec 15590 15536 15591
subst 15544 15546 15451 15587 15592
+ 15028 15528
+ 8 15594
+ 7852 15531
+ 20 15596
= 15597 28
= 15596 0
+ 15028 15527
+ 70 15600
+ 7852 15530
+ 6559 15602
= 15603 15066
= 15602 0
+ 15028 15209
+ 15027 15606
+ 7852 15211
+ 15050 15608
= 15609 15073
= 15608 0
+ 15028 15032
+ 15029 15612
+ 7852 15054
+ 15051 15614
= 15615 15080
spec 15104 15032 15105
refl 15613
law 15618
subst 15616 15612 15534 15617 15619
+ 7852 15080
+ 15051 15102
= 15621 15622
+ 14241 11
+ 14241 0
+ 8 15625
= 15624 15626
all 15627
spec 37 15028 1588
spec 15628 15029 15629
spec 15623 15032 15630
subst 15611 15613 15535 15620 15631
refl 15607
law 15633
subst 15610 15606 15535 15632 15634
+ 7852 15073
+ 15050 15102
= 15636 15637
spec 15628 15027 15629
spec 15638 15209 15639
subst 15605 15607 15536 15635 15640
refl 15601
law 15642
subst 15604 15600 15536 15641 15643
+ 7852 15066
+ 6559 15102
= 15645 15646
spec 15628 70 15629
spec 15647 15527 15648
subst 15599 15601 15537 15644 15649
refl 15595
law 15651
subst 15598 15594 15537 15650 15652
+ 15453 0
+ 20 15102
= 15654 15655
spec 14316 15028 14317
spec 15656 15528 15657
subst 15533 15595 15538 15653 15658
subst 15533 15538 15451 15593 15659
* 57 15090
* 15520 15090
+ 15661 15662
* 57 15453
* 15523 15453
+ 15664 15665
= 15666 0
+ 15090 15662
+ 15453 15665
= 15669 15654
= 15665 0
+ 15027 15032
+ 15406 15672
+ 15050 15054
+ 15408 15674
= 15675 0
+ 15029 15672
+ 70 15677
+ 15051 15674
+ 6559 15679
= 15680 15066
+ 15051 15073
+ 15050 15080
= 15682 15683
+ 15141 0
+ 8 15685
= 15144 15686
all 15687
spec 37 15029 1588
spec 15688 15027 15689
spec 15684 15032 15690
refl 15678
law 15692
subst 15681 15677 15527 15691 15693
spec 15411 15672 15412
subst 15676 15678 15528 15694 15695
* 554 15090
+ 15416 15697
* 8 15453
* 10890 15453
+ 15699 15700
= 15701 0
+ 15406 15697
+ 15408 15700
= 15704 15409
= 15700 0
* 554 8
* 554 15028
+ 15707 15708
* 10890 20
* 10890 7852
+ 15710 15711
= 15712 0
+ 15027 15708
+ 15050 15711
= 15715 15073
= 15711 0
* 118 15028
* 0 15718
* 133 7852
* 8 15720
= 15721 65
= 15720 0
* 749 118
* 10184 133
= 15725 9821
refl 15724
law 15727
subst 15726 749 15028 15425 15728
= 0 15725
* 10184 0
* 133 693
= 15731 15732
spec 10911 20 10912
spec 15733 118 15734
subst 15730 15724 15718 15735 15728
subst 15723 15724 15264 15729 15736
subst 15723 15264 15031 15275 15737
refl 15719
law 15739
subst 15722 15718 15031 15738 15740
spec 10893 15028 10894
subst 15717 15719 15032 15741 15742
refl 15714
law 15744
subst 15716 15708 15032 15743 15745
+ 0 15711
= 15712 15747
= 15710 0
* 0 154
* 8 152
= 15751 65
spec 10897 8 10898
refl 15750
law 15754
subst 15752 154 15026 15753 15755
spec 10893 8 10894
subst 15749 15750 15027 15756 15757
refl 15709
law 15759
subst 15748 15707 15027 15758 15760
subst 15713 15714 15672 15746 15761
* 10890 28
+ 15710 10891
= 15763 15764
* 20 231
* 15766 11
* 15766 8
* 15766 0
+ 15768 15769
= 15767 15770
all 15771
spec 80 554 1588
spec 15772 8 15773
spec 15765 15028 15774
subst 15706 15709 15672 15762 15775
refl 15703
law 15777
subst 15705 15697 15672 15776 15778
+ 0 15700
= 15701 15780
refl 15698
law 15782
subst 15781 15416 15406 15421 15783
subst 15702 15703 15673 15779 15784
* 15523 0
+ 65 10891
= 15786 15787
spec 85 554 14490
spec 15788 15090 15789
subst 15671 15698 15673 15785 15790
subst 15671 15673 15528 15696 15791
refl 15668
law 15793
subst 15670 15662 15528 15792 15794
+ 0 15665
= 15666 15796
= 15664 0
* 57 15028
+ 349 15799
* 57 7852
+ 11569 15801
= 15802 0
+ 8 15799
+ 20 15801
= 15805 28
spec 62 15028 1588
refl 15804
law 15808
subst 15806 15799 15028 15807 15809
+ 0 15801
= 15802 15811
spec 62 8 1588
refl 15800
law 15814
subst 15812 349 8 15813 15815
subst 15803 15804 15090 15810 15816
* 57 28
+ 11569 61
= 15818 15819
* 57 11
+ 349 61
= 15821 15822
all 15823
spec 80 57 1588
spec 15824 8 15825
spec 15820 15028 15826
subst 15798 15800 15090 15817 15827
refl 15663
law 15829
subst 15797 15661 15090 15828 15830
subst 15667 15668 15529 15795 15831
* 15524 0
+ 61 15786
= 15833 15834
spec 14579 15520 14580
spec 15835 15090 15836
subst 15526 15663 15529 15832 15837
subst 15526 15529 15451 15660 15838
* 15521 839
* 15524 15022
= 15841 15833
refl 15840
law 15843
subst 15842 839 15090 15429 15844
* 0 15022
= 15023 15846
= 970 0
+ 15520 57
+ 15523 57
= 15850 0
+ 57 554
+ 0 15852
+ 8 421
+ 57 11
= 15854 15855
spec 37 0 1588
spec 36 57 15857
spec 15856 554 15858
+ 554 57
+ 0 15860
+ 10890 57
+ 8 15862
= 15863 11
+ 10890 0
+ 0 10890
= 15865 15866
spec 18 554 1588
spec 15867 57 15868
refl 15861
law 15870
subst 15864 15860 15852 15869 15871
+ 15523 0
+ 8 15865
= 15873 15874
spec 25 554 14359
spec 15875 57 15876
subst 15851 15861 15853 15872 15877
subst 15851 15853 15521 15859 15878
s 15520
= 0 15850
+ 15520 1
s 15882
+ 15523 1
s 15884
= 15885 199
add0 15520
law 15887
refl 15883
law 15889
subst 15886 15882 15520 15888 15890
addS 15520 1
law 15892
subst 15851 15883 15880 15891 15893
refl 15849
law 15895
subst 15881 15849 15880 15894 15896
= 970 199
= 237 0
* 10024 0
* 10992 8
= 15901 0
+ 61 693
+ 349 10875
= 15904 0
+ 0 693
+ 8 10875
= 15907 11
refl 15906
law 15909
subst 15908 693 554 10899 15910
+ 0 10875
= 15904 15912
refl 15903
law 15914
subst 15913 61 0 7851 15915
subst 15905 15906 15520 15911 15916
* 10992 0
+ 61 10880
= 15918 15919
spec 14579 118 14580
spec 15920 0 15921
subst 15902 15903 15520 15917 15922
= 237 70
refl 257
law 15925
subst 15924 252 10024 15399 15926
subst 15899 15900 15520 15923 15927
refl 838
law 15929
subst 15898 257 15520 15928 15930
subst 15848 15880 15849 15897 15931
subst 15848 15849 15521 15879 15932
refl 840
law 15934
subst 15847 838 15521 15933 15935
subst 15519 15840 15522 15845 15936
subst 15519 15522 15451 15839 15937
refl 841
law 15939
subst 15518 840 15451 15938 15940
subst 15025 15452 15038 15517 15941
subst 15025 15038 845 15447 15942
gen 15943
gen 15944
gen 15945
gen 15946
mp 850 15021 15947
intro 15948
imp 819 13758
all 15950
imp 15951 95
all 15952
imp 15953 95
imp 210 15954
all 15955
spec 15955 0 1588
spec 98 0 1588
mp 98 15957 15958
intro 15959
imp 269 13758
all 15961
imp 15962 95
all 15963
imp 15964 95
imp 225 15965
imp 15955 15966
all 15967
= 10 1
imp 15969 95
all 15970
imp 15971 95
imp 15972 828
all 15973
imp 15974 95
all 15975
imp 15976 95
imp 103 15977
ind 15955
* 9 118
s 15980
* 15981 0
* 285 1
s 15983
= 15982 15984
imp 15985 95
all 15986
imp 15987 95
imp 15972 15988
all 15989
spec 15975 1 1588
spec 187 0 1588
imp 103 192
imp 367 15993
= 392 20
imp 15995 95
all 15996
imp 15997 95
imp 114 11661
imp 15998 15999
all 16000
spec 131 199 1588
spec 16001 1 16002
spec 15994 0 16003
mp 15972 16004 1588
spec 103 0 1588
mp 103 16005 16006
mp 186 15992 16007
intro 16008
dne 16009
intro 16010
gen 16011
mp 15990 15991 16012
intro 16013
intro 16014
mp 15978 15979 16015
spec 13690 8 13691
mp 108 16017 13693
mp 225 16018 1588
mp 210 1588 16019
= 10 229
imp 16021 95
all 16022
imp 16023 95
* 13166 20
s 16025
= 13768 16026
imp 16027 95
all 16028
imp 16029 95
imp 16024 16030
all 16031
imp 16032 95
all 16033
imp 16034 95
* 780 8
= 16036 13978
imp 16037 95
all 16038
imp 16039 95
imp 16040 95
all 16041
= 119 118
imp 16043 95
all 16044
imp 16045 95
* 894 8
= 16047 13990
imp 16048 95
all 16049
imp 16050 95
imp 16051 95
all 16052
imp 16053 95
imp 13749 16054
imp 13916 16055
imp 13164 16056
imp 13157 16057
imp 12707 13214
imp 684 16059
all 16060
* 989 8
s 14016
= 16062 16063
imp 16064 95
all 16065
imp 16066 95
imp 16067 95
all 16068
imp 16069 95
imp 225 16070
imp 13295 16071
imp 16061 16072
imp 13210 16073
all 16074
= 421 455
imp 16076 95
all 16077
imp 16078 95
= 65 507
imp 16080 95
all 16081
imp 16082 95
imp 764 16083
imp 684 16084
all 16085
* 1021 8
* 12394 0
s 16088
= 16087 16089
imp 16090 95
all 16091
imp 16092 95
imp 16093 95
all 16094
imp 16095 95
imp 225 16096
imp 775 16097
imp 16086 16098
imp 16079 16099
all 16100
all 16101
spec 796 118 1588
spec 16102 20 16103
spec 16075 20 16104
spec 16058 8 16105
mp 760 16106 1588
mp 771 16107 1588
spec 98 20 1588
mp 16046 16108 16109
mp 1043 16110 1588
= 10 232
imp 16112 95
all 16113
imp 16114 95
* 14121 20
s 16116
= 14153 16117
imp 16118 95
all 16119
imp 16120 95
imp 16115 16121
all 16122
imp 16123 95
all 16124
imp 16125 95
= 10 450
imp 16127 95
all 16128
imp 16129 95
* 13439 0
* 13470 20
s 16132
= 16131 16133
imp 16134 95
all 16135
imp 16136 95
imp 16130 16137
all 16138
imp 16139 95
all 16140
imp 16141 95
* 133 16117
+ 16143 20
* 14121 16144
s 16145
= 14153 16146
imp 16147 95
all 16148
imp 16149 95
imp 16115 16150
all 16151
* 20 13978
+ 16153 0
spec 16140 16154 1588
* 1021 0
= 16156 8
imp 16157 95
all 16158
imp 16159 95
s 14231
* 13822 16161
* 118 16161
+ 16163 8
* 13166 16164
s 16165
= 0 16146
* 14121 0
s 16168
* 133 16169
+ 16170 0
* 14121 16171
s 16172
* 14123 16169
= 16173 16174
* 13470 0
s 16176
* 8 16177
+ 16178 0
* 13470 16179
s 16180
* 13470 8
s 16182
* 16183 16177
= 16181 16184
all 16185
spec 807 13166 1588
spec 16186 118 16187
spec 16175 8 16188
refl 16166
law 16190
subst 16167 16166 16162 16189 16191
= 0 133
imp 16193 95
* 14123 16117
= 14153 16195
imp 16196 95
all 16197
imp 16198 95
* 13470 231
s 16200
= 16156 16201
imp 16202 95
all 16203
imp 16204 95
* 16201 8
= 16156 16206
imp 16207 95
all 16208
imp 16209 95
imp 16205 16210
= 14073 20
imp 16212 95
all 16213
imp 16214 95
= 14073 75
imp 16216 95
all 16217
imp 16218 95
imp 16215 16219
all 16220
* 199 368
s 16222
spec 704 16223 1588
spec 16221 13822 16224
spec 16211 16161 16225
= 10 231
imp 16227 95
all 16228
imp 16229 95
= 16131 16201
imp 16231 95
all 16232
imp 16233 95
imp 14150 16234
spec 16235 0 1588
spec 216 0 1588
spec 215 133 16237
spec 707 0 1588
spec 706 133 16239
mp 16115 16240 1588
mp 12545 16238 16241
mp 16194 16242 1588
mp 16230 16236 16243
mp 14157 16226 16244
mp 16199 1588 16245
intro 16246
* 13470 118
s 16248
* 16201 16249
= 16131 16250
imp 16251 95
all 16252
imp 16253 95
subst 9688 0 133 1588 9708
* 450 507
s 16256
* 16257 0
= 16258 8
imp 16259 95
all 16260
imp 16261 95
* 16161 13822
= 0 16195
* 14123 0
* 0 14123
= 16265 16266
spec 72 13822 1588
spec 16267 16161 16268
refl 16162
law 16270
subst 16264 16162 16263 16269 16271
* 12364 0
= 16273 16117
imp 16274 95
all 16275
imp 16276 95
= 16258 16249
imp 16278 95
all 16279
imp 16280 95
* 16249 8
= 16258 16282
imp 16283 95
all 16284
imp 16285 95
imp 16281 16286
* 9751 1026
s 16288
* 16289 0
= 16290 20
imp 16291 95
all 16292
imp 16293 95
= 16290 75
imp 16295 95
all 16296
imp 16297 95
imp 16294 16298
all 16299
spec 704 12335 1588
spec 16300 16161 16301
spec 16287 13822 16302
* 12335 20
= 16304 16161
spec 16275 20 1588
mp 16305 16306 1588
intro 16307
mp 16277 16303 16308
subst 16262 16263 16162 16272 16309
subst 16254 133 0 16255 16310
mp 16199 1588 16311
intro 16312
mp 16194 16247 16313
intro 16314
dne 16315
subst 16160 16162 16166 16192 16316
intro 16317
gen 16318
mp 16152 16155 16319
intro 16320
mp 16142 1588 16321
intro 16322
gen 16323
mp 16039 1588 16324
intro 16325
dne 16326
mp 16126 1588 16327
intro 16328
gen 16329
mp 16042 16111 16330
intro 16331
dne 16332
mp 16035 1588 16333
intro 16334
gen 16335
mp 15953 16020 16336
intro 16337
dne 16338
intro 16339
intro 16340
gen 16341
mp 15968 16016 16342
mp 15956 15960 16343
intro 16344
intro 16345
gen 16346
gen 16347
mp 837 15949 16348
intro 16349
s 154
* 20 16351
+ 16352 8
* 118 16353
s 16354
= 16355 0
* 8 6553
* 0 16357
+ 6578 6559
+ 16358 16359
+ 57 16360
s 749
* 16362 16351
= 0 16363
= 16363 0
+ 57 6559
+ 57 6578
* 16366 16367
+ 57 15028
+ 57 15026
* 16369 16370
= 16371 0
+ 16358 6559
+ 16367 16373
* 8 15031
+ 16375 15028
+ 16370 16376
= 16377 0
+ 6578 16373
+ 57 16379
+ 15026 16376
+ 57 16381
= 16382 421
+ 16375 0
+ 15026 16384
+ 15026 0
+ 16375 16386
= 16385 16387
+ 10018 11
+ 10018 0
+ 8 16390
= 16389 16391
all 16392
spec 37 6578 1588
spec 16393 16358 16394
spec 16388 6559 16395
refl 16380
law 16397
subst 16383 16379 16360 16396 16398
+ 16370 0
+ 57 16386
= 16400 16401
+ 14575 0
= 16403 15855
all 16404
spec 26 57 1588
spec 16405 6578 16406
spec 16402 16373 16407
subst 16378 16380 16361 16399 16408
* 57 16367
* 6559 16367
+ 16410 16411
* 57 16370
* 15028 16370
+ 16413 16414
= 16415 0
+ 16367 16411
+ 16370 16414
= 16418 16400
= 16414 0
+ 6559 16358
+ 15028 0
+ 0 15028
= 16422 16423
spec 18 6559 1588
spec 16424 16358 16425
* 6559 6578
+ 15333 16427
* 15028 57
* 15028 15026
+ 16429 16430
= 16431 0
+ 6559 16427
+ 15028 16430
= 16434 16422
= 16430 0
* 0 6553
* 8 16437
* 8 15030
* 20 16439
= 16440 0
* 70 6553
spec 6572 6553 6574
* 65 6553
* 75 15030
* 0 15030
= 16445 16446
refl 16444
law 16448
subst 16447 65 70 6582 16449
= 0 16445
spec 90 6553 6592
subst 16451 16444 16438 16452 16449
subst 16441 16444 16442 16450 16453
subst 16441 16442 16358 16443 16454
* 20 6578
* 8 16456
* 118 15026
* 20 16458
= 16459 76
= 16458 0
* 6578 20
* 15026 0
* 8 693
= 16463 16464
spec 91 20 6573
spec 16465 20 16466
* 76 20
* 154 118
= 16469 554
= 693 554
spec 72 20 1588
spec 16471 0 16472
refl 16468
law 16474
subst 16470 76 6578 16473 16475
= 0 16469
spec 15272 0 15273
spec 6589 20 16478
subst 16477 16468 16456 16479 16475
subst 16461 16468 16462 16476 16480
subst 16461 16462 16437 16467 16481
refl 16457
law 16483
subst 16460 16456 16437 16482 16484
* 20 693
= 15356 16486
spec 6590 20 6591
spec 16487 6578 16488
subst 16436 16457 16438 16485 16489
subst 16436 16438 16358 16455 16490
refl 16433
law 16492
subst 16435 16427 16358 16491 16493
+ 0 16430
= 16431 16495
spec 59 6559 1588
refl 16428
law 16498
subst 16496 15333 6559 16497 16499
subst 16432 16433 16421 16494 16500
* 15028 421
+ 16429 15356
= 16502 16503
* 7852 11
* 7852 8
+ 16506 15269
= 16505 16507
all 16508
spec 80 6559 1588
spec 16509 57 16510
spec 16504 6578 16511
subst 16420 16428 16421 16501 16512
subst 16420 16421 16373 16426 16513
refl 16417
law 16515
subst 16419 16411 16373 16514 16516
+ 0 16414
= 16415 16518
= 16413 0
* 57 6578
+ 7890 16521
* 57 15026
+ 7890 16523
= 16524 0
+ 57 16521
+ 57 16523
= 16527 421
spec 62 6578 1588
refl 16526
law 16530
subst 16528 16521 6578 16529 16531
+ 0 16523
= 16524 16533
spec 62 57 1588
refl 16522
law 16536
subst 16534 7890 57 16535 16537
subst 16525 16526 16367 16532 16538
* 57 421
+ 7890 61
= 16540 16541
spec 15824 57 15825
spec 16542 6578 16543
subst 16520 16522 16367 16539 16544
refl 16412
law 16546
subst 16519 16410 16367 16545 16547
subst 16416 16417 16374 16517 16548
* 16369 0
+ 61 15356
= 16550 16551
spec 14579 6559 14580
spec 16552 16367 16553
subst 16372 16412 16374 16549 16554
subst 16372 16374 16361 16409 16555
* 16366 798
* 16369 16351
= 16558 16550
= 16351 0
+ 6578 57
+ 0 15026
= 16386 16562
spec 18 6578 1588
spec 16563 57 16564
s 6578
+ 15026 57
= 0 16567
= 16567 0
+ 6578 1
s 16570
+ 15026 1
s 16572
= 16573 199
add0 6578
law 16575
refl 16571
law 16577
subst 16574 16570 6578 16576 16578
addS 6578 1
law 16580
subst 16569 16571 16566 16579 16581
refl 16561
law 16583
subst 16568 16561 16566 16582 16584
= 16351 199
refl 798
law 16587
subst 16586 76 6578 16473 16588
subst 16560 16566 16561 16585 16589
subst 16560 16561 16367 16565 16590
refl 16557
law 16592
subst 16559 798 16367 16591 16593
* 0 16351
= 16363 16595
= 16362 0
+ 6559 57
spec 16424 57 16425
s 6559
+ 15028 57
= 0 16601
= 16601 0
+ 6559 1
s 16604
+ 15028 1
s 16606
= 16607 199
add0 6559
law 16609
refl 16605
law 16611
subst 16608 16604 6559 16610 16612
addS 6559 1
law 16614
subst 16603 16605 16600 16613 16615
refl 16598
law 16617
subst 16602 16598 16600 16616 16618
= 16362 199
spec 16471 8 16472
refl 803
law 16622
subst 16620 75 6559 16621 16623
subst 16597 16600 16598 16619 16624
subst 16597 16598 16366 16599 16625
refl 804
law 16627
subst 16596 803 16366 16626 16628
subst 16365 16557 16368 16594 16629
subst 16365 16368 16361 16556 16630
subst 16364 804 16361 16631 16628
+ 16360 57
+ 15026 15028
+ 16375 16634
+ 16635 57
= 16636 0
+ 57 16359
+ 16358 16638
+ 16375 421
+ 57 16384
= 16640 16641
* 20 15053
+ 16643 11
+ 16643 0
+ 8 16645
= 16644 16646
all 16647
spec 37 16358 1588
spec 16648 57 16649
spec 16642 16359 16650
+ 16359 57
+ 16358 16652
+ 16634 57
+ 16375 16654
= 16655 16384
= 16654 0
+ 6578 16366
+ 15026 421
= 16659 16401
spec 16393 57 16394
spec 16660 6559 16661
+ 6578 16598
+ 15026 16601
= 16664 16386
refl 16663
law 16666
subst 16665 16598 16366 16599 16667
+ 16634 0
+ 15026 16422
= 16669 16670
+ 10018 8
+ 16672 0
= 16673 16389
all 16674
spec 26 6578 1588
spec 16675 6559 16676
spec 16671 57 16677
subst 16657 16663 16658 16668 16678
subst 16657 16658 16638 16662 16679
refl 16653
law 16681
subst 16656 16652 16638 16680 16682
+ 16635 0
+ 16375 16669
= 16684 16685
+ 16643 8
+ 16687 0
= 16688 16644
all 16689
spec 26 16358 1588
spec 16690 16359 16691
spec 16686 57 16692
subst 16637 16653 16639 16683 16693
subst 16637 16639 16361 16651 16694
s 16360
= 0 16636
+ 16360 1
s 16698
+ 16635 1
s 16700
= 16701 199
add0 16360
law 16703
refl 16699
law 16705
subst 16702 16698 16360 16704 16706
addS 16360 1
law 16708
subst 16637 16699 16696 16707 16709
refl 16633
law 16711
subst 16697 16633 16696 16710 16712
= 16355 199
= 16354 0
+ 6604 8
+ 0 16716
* 20 16717
* 8 15028
+ 16719 20
+ 8 16720
* 118 16721
= 16722 0
* 20 16716
+ 76 16724
* 118 16720
+ 154 16726
= 16727 0
+ 6578 16724
+ 15026 16726
= 16730 16386
= 16726 0
* 20 6604
+ 16733 75
* 118 16719
+ 16735 749
= 16736 0
+ 16358 75
+ 16375 749
= 16739 16384
refl 16738
law 16741
subst 16740 75 6559 16621 16742
+ 0 749
= 16736 16744
= 16735 0
* 0 6565
* 8 15718
= 16748 65
= 15718 0
* 6559 20
spec 16487 20 16488
= 15724 554
refl 6577
law 16754
subst 16753 75 6559 16621 16755
= 0 15724
* 749 0
* 118 76
= 16758 16759
spec 15272 8 15273
spec 16760 20 16761
subst 16757 6577 6565 16762 16755
subst 16750 6577 16751 16756 16763
subst 16750 16751 16357 16752 16764
refl 16747
law 16766
subst 16749 6565 16357 16765 16767
* 6578 6559
spec 16465 6559 16466
* 76 6559
* 154 15028
= 16772 15029
refl 16771
law 16774
subst 16773 76 6578 16473 16775
= 0 16772
spec 6589 6559 16478
subst 16777 16771 16733 16778 16775
subst 16746 16771 16769 16776 16779
subst 16746 16769 16747 16770 16780
subst 16746 16747 16358 16768 16781
refl 16734
law 16783
subst 16745 16733 16358 16782 16784
subst 16737 16738 16373 16743 16785
+ 16719 0
* 118 16787
+ 16735 693
= 16788 16789
spec 15242 6604 15243
spec 16790 8 16791
subst 16732 16734 16373 16786 16792
refl 16729
law 16794
subst 16731 16724 16373 16793 16795
+ 0 16726
= 16727 16797
refl 16725
law 16799
subst 16798 76 6578 16473 16800
subst 16728 16729 16379 16796 16801
spec 15242 0 15243
spec 14427 16716 16803
subst 16723 16725 16379 16802 16804
subst 16723 16379 16360 16396 16805
= 16354 693
= 16353 0
+ 16716 0
+ 16720 8
= 16810 0
+ 6604 16
+ 16719 11
+ 8 16787
= 16813 16814
* 20 7852
+ 16816 11
+ 16816 0
+ 8 16818
= 16817 16819
all 16820
spec 37 6604 1588
spec 16821 0 16822
spec 16815 8 16823
+ 6604 11
+ 16719 21
= 16826 16787
refl 16825
law 16828
subst 16827 11 16 14617 16829
+ 16720 0
+ 16719 28
= 16831 16832
+ 16816 8
+ 16834 0
= 16835 16817
all 16836
spec 26 6604 1588
spec 16837 8 16838
spec 16833 0 16839
subst 16811 16825 16812 16830 16840
subst 16811 16812 16717 16824 16841
= 16353 16
= 16352 0
* 8 16367
* 20 16370
= 16846 0
+ 8 6604
spec 13727 6604 13728
* 8 6578
+ 14411 16850
* 20 15026
+ 14414 16852
= 16853 0
+ 8 16850
+ 20 16852
= 16856 28
= 16852 0
* 70 20
spec 6572 20 6574
* 65 20
* 75 118
= 16862 554
refl 16861
law 16864
subst 16863 65 70 6582 16865
= 0 16862
spec 90 20 6592
subst 16867 16861 16850 16868 16865
subst 16858 16861 16859 16866 16869
subst 16858 16859 6604 16860 16870
refl 16855
law 16872
subst 16857 16850 6604 16871 16873
+ 0 16852
= 16853 16875
refl 16851
law 16877
subst 16876 14411 8 10683 16878
subst 16854 16855 16848 16874 16879
spec 14443 6578 14444
subst 16847 16851 16848 16880 16881
subst 16847 16848 16716 16849 16882
= 16352 76
refl 799
law 16885
subst 16884 798 16367 16591 16886
subst 16844 16845 16716 16883 16887
refl 800
law 16889
subst 16843 799 16716 16888 16890
subst 16808 16809 16717 16842 16891
refl 801
law 16893
subst 16807 800 16717 16892 16894
subst 16715 16718 16360 16806 16895
refl 802
law 16897
subst 16714 801 16360 16896 16898
subst 16356 16696 16633 16713 16899
subst 16356 16633 16361 16695 16900
subst 16356 16361 804 16632 16901
gen 16902
gen 16903
gen 16904
mp 808 16350 16905
intro 16906
* 11676 8
* 12335 0
s 16909
= 16908 16910
imp 16911 95
all 16912
imp 16913 95
imp 16914 95
all 16915
imp 16916 95
= 64 231
imp 16918 95
all 16919
spec 13163 199 1588
spec 425 0 1588
mp 425 16921 16922
= 119 133
imp 16924 95
all 16925
imp 16926 95
imp 940 192
imp 12998 16928
spec 16001 20 16002
spec 16929 118 16930
+ 199 8
= 16932 20
spec 817 8 1588
+ 9 20
= 16935 0
+ 57 16
+ 174 8
= 0 16938
= 16938 0
+ 5303 8
= 16941 0
+ 57 21
= 16943 421
refl 15855
law 16945
subst 16944 11 16 14617 16946
+ 5303 0
+ 57 28
= 16948 16949
spec 16405 8 16406
spec 16950 0 16951
subst 16942 15855 16937 16947 16952
= 16938 16
= 174 0
+ 8 57
spec 13727 57 13728
= 0 10071
= 10071 0
+ 8 1
s 16960
= 10080 199
add0 8
law 16963
refl 16961
law 16965
subst 16962 16960 8 16964 16966
addS 8 1
law 16968
subst 16959 16961 9 16967 16969
refl 16956
law 16971
subst 16958 16956 9 16970 16972
subst 16955 16956 14575 16957 16973
refl 10
law 16975
subst 16954 9 14575 16974 16976
subst 16940 16403 16937 16953 16977
subst 16939 10 16937 16978 16976
+ 421 8
spec 16405 0 16406
spec 16404 8 16981
= 16935 45
= 9 0
spec 18 0 1588
spec 17 57 16985
= 0 16956
= 16956 0
s 2
= 16961 199
add0 0
law 16991
refl 16989
law 16993
subst 16990 2 0 16992 16994
addS 0 1
law 16996
subst 16988 16989 199 16995 16997
refl 596
law 16999
subst 16987 596 199 16998 17000
subst 16984 596 421 16986 17001
refl 16932
law 17003
subst 16983 199 421 17002 17004
subst 16936 16980 16937 16982 17005
subst 16936 16937 10 16979 17006
subst 16936 10 20 1588 17007
mp 16933 16934 17008
intro 17009
mp 819 16931 17010
mp 16927 17011 1588
mp 13749 16923 17012
* 13317 8
s 16273
= 17014 17015
imp 17016 95
all 17017
imp 17018 95
imp 17019 95
all 17020
imp 17021 95
* 11676 0
* 11675 11675
* 11675 17024
s 17025
= 17023 17026
imp 17027 95
all 17028
= 421 11675
imp 17030 95
all 17031
imp 17032 95
spec 747 776 1588
= 421 237
imp 17035 95
all 17036
imp 17037 95
imp 684 17038
imp 13924 17039
spec 691 174 1588
spec 17040 231 17041
mp 13920 17042 13955
mp 13210 17043 1588
mp 17033 17034 17044
* 232 507
s 17046
* 17047 8
s 16258
= 17048 17049
imp 17050 95
all 17051
imp 17052 95
imp 17053 95
all 17054
imp 17055 95
* 229 20
* 229 13316
* 17057 17058
+ 17059 8
* 13317 17060
= 17061 17015
imp 17062 95
all 17063
imp 17064 95
* 252 11675
* 1764 17066
+ 17067 0
spec 17054 17068 1588
* 11676 17068
* 12335 17067
s 17071
= 17070 17072
spec 17063 17067 1588
= 17061 0
* 11676 17067
+ 17076 17023
* 13317 17059
+ 17078 17014
= 17079 0
+ 17076 17026
* 13316 13316
* 13316 17082
s 17083
+ 17078 17084
= 17085 0
* 893 17067
s 17087
+ 17076 17088
* 12248 17059
s 17090
+ 17078 17091
= 17092 0
+ 11676 893
* 17094 17067
s 17095
+ 13317 12248
* 17097 17059
s 17098
* 0 17059
s 17100
= 17099 17101
= 0 12364
= 12364 0
+ 252 174
* 17105 368
s 17106
+ 229 252
* 17108 455
s 17109
= 17110 0
+ 11675 893
s 17112
= 0 17097
+ 13317 0
+ 13316 0
s 17116
= 17115 17117
spec 14 11675 1588
spec 17118 893 17119
refl 17094
law 17121
subst 17114 17094 17113 17120 17122
= 17110 199
* 17108 0
+ 240 257
= 17125 17126
+ 232 8
* 17128 0
* 232 0
+ 17130 65
= 17129 17131
all 17132
spec 86 252 1588
spec 17133 174 17134
spec 17127 368 17135
refl 17107
law 17137
subst 17124 17106 17112 17136 17138
subst 17111 17113 17094 17123 17139
s 10786
= 12364 17141
+ 252 20
s 17143
= 0 17108
addS 252 20
law 17146
refl 17105
law 17148
subst 17145 17105 17144 17147 17149
= 232 199
+ 229 118
= 0 17152
refl 17143
law 17154
subst 17153 17143 133 1588 17155
refl 229
law 17157
subst 17151 133 17143 17156 17158
subst 14586 17144 17105 17150 17159
refl 12335
law 17161
subst 17142 229 17105 17160 17162
subst 17104 17107 17094 17140 17163
subst 17103 12335 17094 17164 17162
refl 17096
law 17166
subst 17102 17094 12335 17165 17167
+ 17076 17087
s 17169
+ 17078 17090
s 17171
= 17172 199
= 0 17098
* 17097 0
* 13317 0
* 12248 0
+ 17176 17177
= 17175 17178
+ 17047 8
* 17180 0
* 17047 0
+ 17182 65
= 17181 17183
all 17184
spec 86 11676 1588
spec 17185 893 17186
spec 17179 17067 17187
refl 17095
law 17189
subst 17174 17095 17169 17188 17190
refl 17170
law 17192
subst 17173 17169 17095 17191 17193
addS 17076 17087
law 17195
subst 17093 17170 17096 17194 17196
subst 17093 17096 17072 17168 17197
+ 17078 199
= 17085 17199
= 0 17090
= 17090 0
* 174 1764
* 368 17066
* 17203 17204
* 455 17058
* 0 17206
= 17207 17083
* 252 17057
= 0 17209
= 17209 0
* 174 8
* 252 17212
* 252 20
* 229 17214
= 17215 240
refl 17213
law 17217
subst 17216 17212 368 1588 17218
+ 16719 15026
+ 6559 17220
+ 8 17221
= 0 17215
= 17215 0
+ 8 6559
* 10024 17225
* 10992 15033
= 17227 0
+ 17225 17220
+ 15033 0
+ 20 16422
= 17230 17231
spec 14316 6559 14317
spec 17232 17220 17233
* 57 17225
* 118 17225
+ 17235 17236
* 57 15033
* 133 15033
+ 17238 17239
= 17240 0
+ 17225 17236
+ 15033 17239
= 17243 17230
= 17239 0
+ 15026 16719
+ 0 10018
= 16390 17247
spec 18 15026 1588
spec 17248 16719 17249
* 118 6559
+ 154 17251
* 133 15028
+ 152 17253
= 17254 0
+ 15026 17251
+ 10018 17253
= 17257 16390
= 17253 0
* 8 749
* 20 10184
= 17261 76
refl 17260
law 17263
subst 17262 749 15028 15425 17264
* 15026 20
* 10018 0
* 20 10880
= 17267 17268
spec 6590 118 6591
spec 17269 20 17270
* 154 20
* 152 118
= 17273 554
refl 17272
law 17275
subst 17274 154 15026 15753 17276
= 0 17273
* 152 0
* 133 76
= 17279 17280
spec 10911 8 10912
spec 17281 20 17282
subst 17278 17272 17251 17283 17276
subst 17259 17272 17266 17277 17284
subst 17259 17266 17260 17271 17285
subst 17259 17260 16719 17265 17286
refl 17256
law 17288
subst 17258 17251 16719 17287 17289
+ 0 17253
= 17254 17291
refl 17252
law 17293
subst 17292 154 15026 15753 17294
subst 17255 17256 17246 17290 17295
* 133 28
+ 152 10880
= 17297 17298
* 231 11
+ 10907 10041
= 17300 17301
all 17302
spec 80 118 1588
spec 17303 8 17304
spec 17299 6559 17305
subst 17245 17252 17246 17296 17306
subst 17245 17246 17220 17250 17307
refl 17242
law 17309
subst 17244 17236 17220 17308 17310
+ 0 17239
= 17240 17312
= 17238 0
* 57 6559
+ 349 17315
+ 11569 15799
= 17317 0
+ 8 17315
+ 20 15799
= 17320 28
spec 62 6559 1588
refl 17319
law 17323
subst 17321 17315 6559 17322 17324
+ 0 15799
= 17317 17326
refl 17316
law 17328
subst 17327 349 8 15813 17329
subst 17318 17319 17225 17325 17330
spec 15820 6559 15826
subst 17314 17316 17225 17331 17332
refl 17237
law 17334
subst 17313 17235 17225 17333 17335
subst 17241 17242 17229 17311 17336
spec 15920 17225 15921
subst 17228 17237 17229 17337 17338
subst 17228 17229 17222 17234 17339
* 10024 17212
* 10992 17214
= 17342 15918
= 17214 0
* 5303 8
* 10024 20
= 17346 0
+ 349 75
+ 11569 749
= 17349 0
+ 8 75
+ 20 749
= 17352 28
refl 17351
law 17354
subst 17353 75 6559 16621 17355
= 17349 16744
refl 17348
law 17358
subst 17357 349 8 15813 17359
subst 17350 17351 17225 17356 17360
= 15900 15903
spec 14579 20 14580
spec 17362 8 17363
subst 17347 17348 17225 17361 17364
= 17214 6578
refl 17212
law 17367
subst 17366 174 5303 10095 17368
subst 17344 17345 17225 17365 17369
refl 17341
law 17371
subst 17343 17212 17225 17370 17372
* 0 17214
= 17215 17374
subst 17375 252 10024 15399 17218
subst 17224 17341 17226 17373 17376
subst 17224 17226 17222 17340 17377
subst 17223 17213 17222 17378 17218
+ 8 15026
* 5303 17380
+ 20 10018
* 10024 17382
= 17383 0
+ 6559 16719
+ 17380 17385
+ 15028 16816
+ 17382 17387
= 17388 0
+ 15026 17385
+ 8 17390
+ 10018 17387
+ 20 17392
= 17393 28
= 17392 0
+ 6559 17246
+ 10018 16816
+ 15028 17397
= 17398 16422
refl 17396
law 17400
subst 17399 17246 17220 17250 17401
+ 10018 16422
+ 15028 16390
= 17403 17404
+ 1076 11
+ 1076 0
+ 8 17407
= 17406 17408
all 17409
spec 37 15026 1588
spec 17410 6559 17411
spec 17405 16719 17412
subst 17395 17396 17221 17402 17413
refl 17391
law 17415
subst 17394 17390 17221 17414 17416
+ 17382 0
+ 20 16390
= 17418 17419
spec 14316 15026 14317
spec 17420 17385 17421
subst 17389 17391 17222 17417 17422
* 57 17380
* 20 17380
+ 17424 17425
* 57 17382
* 118 17382
+ 17427 17428
= 17429 0
+ 17380 17425
+ 17382 17428
= 17432 17418
= 17428 0
+ 75 16852
* 118 10018
+ 749 17436
= 17437 0
+ 6559 16852
+ 15028 17436
= 17440 16422
= 17436 0
* 6559 118
spec 16487 118 16488
* 749 133
= 17445 9821
refl 16862
law 17447
subst 17446 75 6559 16621 17448
= 0 17445
spec 16760 118 16761
subst 17450 16862 16852 17451 17448
subst 17442 16862 17443 17449 17452
subst 17442 17443 16719 17444 17453
refl 17439
law 17455
subst 17441 16852 16719 17454 17456
+ 0 17436
= 17437 17458
refl 17435
law 17460
subst 17459 75 6559 16621 17461
subst 17438 17439 17385 17457 17462
* 118 28
+ 749 693
= 17464 17465
spec 15242 8 15243
spec 17466 15026 17467
subst 17434 17435 17385 17463 17468
refl 17431
law 17470
subst 17433 17425 17385 17469 17471
+ 0 17428
= 17429 17473
= 17427 0
+ 349 16523
* 57 10018
+ 11569 17477
= 17478 0
+ 8 16523
+ 20 17477
= 17481 28
spec 62 15026 1588
refl 17480
law 17484
subst 17482 16523 15026 17483 17485
+ 0 17477
= 17478 17487
refl 17476
law 17489
subst 17488 349 8 15813 17490
subst 17479 17480 17380 17486 17491
spec 15820 15026 15826
subst 17475 17476 17380 17492 17493
refl 17426
law 17495
subst 17474 17424 17380 17494 17496
subst 17430 17431 17386 17472 17497
spec 17362 17380 17363
subst 17384 17426 17386 17498 17499
subst 17384 17386 17222 17423 17500
* 5303 1764
* 10024 17057
= 17503 15900
= 17057 0
* 10024 8
* 10992 20
= 17507 0
+ 349 154
+ 11569 152
= 17510 0
+ 8 154
+ 20 152
= 17513 28
refl 17512
law 17515
subst 17514 154 15026 15753 17516
+ 0 152
= 17510 17518
refl 17509
law 17520
subst 17519 349 8 15813 17521
subst 17511 17512 17380 17517 17522
spec 15920 8 15921
subst 17508 17509 17380 17523 17524
= 17057 6578
refl 1764
law 17527
subst 17526 252 10024 15399 17528
subst 17505 17506 17380 17525 17529
refl 17502
law 17531
subst 17504 1764 17380 17530 17532
* 0 17057
= 17209 17534
refl 17203
law 17536
subst 17535 174 5303 10095 17537
subst 17211 17502 17381 17533 17538
subst 17211 17381 17222 17501 17539
subst 17211 17222 17213 17379 17540
subst 17211 17213 11675 17219 17541
subst 17210 17203 11675 17542 17537
* 13316 0
= 17544 17083
= 0 17206
= 17206 0
* 368 252
* 17548 11675
* 455 229
* 17550 13316
* 0 13316
= 17551 17552
* 455 0
= 17554 10786
spec 72 368 1588
spec 17555 252 17556
refl 17549
law 17558
subst 17553 17548 11675 17557 17559
= 0 17551
* 17550 0
* 455 240
= 17562 17563
* 507 8
* 17565 0
* 507 65
= 17566 17567
all 17568
spec 92 368 1588
spec 17569 252 17570
spec 17564 11675 17571
subst 17561 17549 17204 17572 17559
subst 17547 17549 17024 17560 17573
refl 17204
law 17575
subst 17546 17204 17024 17574 17576
refl 17025
law 17578
subst 17545 17024 17204 17577 17579
subst 17208 11675 17203 17543 17580
* 17057 0
* 12248 17582
* 17209 17554
= 17583 17584
* 12294 65
* 507 0
* 237 17587
= 17586 17588
all 17589
* 232 20
* 17591 65
* 527 76
= 17592 17593
all 17594
all 17595
spec 755 174 1588
spec 17596 368 17597
spec 17590 1764 17598
spec 17585 17066 17599
subst 17202 17205 17025 17581 17600
refl 17087
law 17602
subst 17201 17087 17025 17601 17603
refl 17081
law 17605
subst 17200 17025 17087 17604 17606
subst 17086 17089 17072 17198 17607
+ 17078 0
= 17079 17609
refl 17077
law 17611
subst 17610 17023 17026 1588 17612
subst 17080 17081 17072 17608 17613
+ 17059 0
* 13317 17615
+ 17078 17176
= 17616 17617
* 17047 11
+ 17048 17182
= 17619 17620
all 17621
spec 80 11676 1588
spec 17622 17067 17623
spec 17618 0 17624
subst 17075 17077 17072 17614 17625
mp 17073 17074 17626
intro 17627
mp 17065 17069 17628
intro 17629
mp 17056 1588 17630
intro 17631
gen 17632
mp 17029 17045 17633
intro 17634
dne 17635
mp 17022 1588 17636
intro 17637
gen 17638
mp 16920 17013 17639
intro 17640
dne 17641
mp 16917 1588 17642
intro 17643
gen 17644
mp 224 1588 17645
intro 17646
dne 17647
intro 17648
intro 17649
intro 17650
intro 17651
gen 17652
gen 17653
gen 17654
gen 17655
mp 797 16907 17656
intro 17657
* 10184 75
= 17659 0
* 118 89
* 118 75
* 133 17662
= 17663 0
* 118 6571
* 152 154
= 0 17666
spec 17281 76 17282
refl 751
law 17669
subst 17667 751 17665 17668 17670
= 17663 10880
= 17662 0
* 20 154
= 0 17674
= 17674 0
= 17674 76
refl 6571
law 17678
subst 17677 76 6578 16473 17679
subst 17676 16850 6604 16871 17680
subst 17675 6571 6604 17681 17679
* 20 70
= 17251 0
= 17260 65
refl 6663
law 17686
subst 17685 75 6559 16621 17687
* 6578 8
spec 16465 8 16466
* 76 8
= 17272 6578
refl 17691
law 17693
subst 17692 76 6578 16473 17694
= 0 17272
spec 6589 8 16478
subst 17696 17691 17683 17697 17694
subst 17684 17691 17689 17695 17698
subst 17684 17689 6663 17690 17699
subst 17684 6663 6604 17688 17700
= 17662 693
refl 89
law 17703
subst 17702 65 70 6582 17704
subst 17673 17683 6604 17701 17705
subst 17673 6604 6571 17682 17706
refl 17661
law 17708
subst 17672 89 6571 17707 17709
subst 17664 17665 751 17671 17710
spec 15733 65 15734
subst 17660 17661 751 17711 17712
gen 17713
gen 17714
gen 17715
gen 17716
mp 756 17658 17717
intro 17718
spec 738 0 1588
mp 684 17720 1588
* 174 0
* 20 6553
s 17723
= 17722 17724
imp 17725 95
all 17726
imp 17727 95
s 65
* 9 17729
= 17730 742
spec 17726 17729 1588
s 70
* 199 17733
* 0 1471
s 17735
= 17734 17736
subst 9980 8 199 1588 9982
* 9 8
s 17739
* 11922 17740
= 17741 0
+ 1471 17735
+ 1471 17743
+ 1471 17744
+ 0 17745
+ 0 17746
+ 0 17747
+ 57 17748
+ 57 17749
* 199 199
* 199 17751
s 17752
* 9 9
* 9 17754
s 17755
= 0 17756
= 17756 0
+ 17749 57
+ 740 741
+ 740 17760
+ 740 17761
+ 8 17762
+ 8 17763
+ 8 17764
+ 57 17765
+ 17766 57
= 17767 0
+ 17748 57
+ 57 17769
+ 17765 57
+ 57 17771
= 17772 421
= 17771 0
+ 57 17747
+ 0 17775
spec 15856 17747 15858
+ 17747 57
+ 0 17778
+ 17764 57
+ 8 17780
= 17781 11
= 17780 0
+ 57 17746
+ 0 17784
spec 15856 17746 15858
+ 17746 57
+ 0 17787
+ 17763 57
+ 8 17789
= 17790 11
= 17789 0
+ 57 17745
+ 0 17793
spec 15856 17745 15858
+ 17745 57
+ 0 17796
+ 17762 57
+ 8 17798
= 17799 11
= 17798 0
+ 57 17744
+ 1471 17802
+ 740 421
+ 740 0
+ 57 17805
= 17804 17806
+ 6553 11
+ 6553 0
+ 8 17809
= 17808 17810
all 17811
spec 37 1471 1588
spec 17812 57 17813
spec 17807 17744 17814
+ 17744 57
+ 1471 17816
+ 17761 57
+ 740 17818
= 17819 17805
= 17818 0
+ 57 17743
+ 1471 17822
spec 17807 17743 17814
+ 17743 57
+ 1471 17825
+ 17760 57
+ 740 17827
= 17828 17805
= 17827 0
+ 57 17735
+ 1471 17831
spec 17807 17735 17814
+ 17735 57
+ 1471 17834
+ 741 57
+ 740 17836
= 17837 17805
+ 741 0
+ 0 741
= 17839 17840
spec 18 17735 1588
spec 17841 57 17842
refl 17835
law 17844
subst 17838 17834 17831 17843 17845
+ 17760 0
+ 740 17839
= 17847 17848
+ 6553 8
+ 17850 0
= 17851 17808
all 17852
spec 26 1471 1588
spec 17853 17735 17854
spec 17849 57 17855
subst 17830 17835 17832 17846 17856
subst 17830 17832 17822 17833 17857
refl 17826
law 17859
subst 17829 17825 17822 17858 17860
+ 17761 0
+ 740 17847
= 17862 17863
spec 17853 17743 17854
spec 17864 57 17865
subst 17821 17826 17823 17861 17866
subst 17821 17823 17802 17824 17867
refl 17817
law 17869
subst 17820 17816 17802 17868 17870
+ 17762 0
+ 740 17862
= 17872 17873
spec 17853 17744 17854
spec 17874 57 17875
subst 17801 17817 17803 17871 17876
subst 17801 17803 17793 17815 17877
refl 17797
law 17879
subst 17800 17796 17793 17878 17880
+ 17763 0
+ 8 17872
= 17882 17883
spec 25 17745 14359
spec 17884 57 17885
subst 17792 17797 17794 17881 17886
subst 17792 17794 17784 17795 17887
refl 17788
law 17889
subst 17791 17787 17784 17888 17890
+ 17764 0
+ 8 17882
= 17892 17893
spec 25 17746 14359
spec 17894 57 17895
subst 17783 17788 17785 17891 17896
subst 17783 17785 17775 17786 17897
refl 17779
law 17899
subst 17782 17778 17775 17898 17900
+ 17765 0
+ 8 17892
= 17902 17903
spec 25 17747 14359
spec 17904 57 17905
subst 17774 17779 17776 17901 17906
subst 17774 17776 17749 17777 17907
refl 17770
law 17909
subst 17773 17769 17749 17908 17910
+ 17766 0
+ 57 17902
= 17912 17913
spec 16405 17748 16406
spec 17914 57 17915
subst 17768 17770 17750 17911 17916
s 17749
= 0 17767
+ 17749 1
s 17920
+ 17766 1
s 17922
= 17923 199
add0 17749
law 17925
refl 17921
law 17927
subst 17924 17920 17749 17926 17928
addS 17749 1
law 17930
subst 17768 17921 17918 17929 17931
refl 17759
law 17933
subst 17919 17759 17918 17932 17934
= 17756 199
= 17755 0
+ 0 1471
+ 0 17938
+ 57 17939
* 421 17940
+ 8 740
+ 8 17942
+ 57 17943
* 14575 17944
= 17945 0
+ 0 17744
+ 17940 17947
+ 8 17761
+ 17944 17949
= 17950 0
+ 17939 17947
+ 57 17952
+ 17943 17949
+ 57 17954
= 17955 421
= 17954 0
+ 17938 17947
+ 0 17958
+ 17942 17949
+ 8 17960
= 17961 11
= 17960 0
+ 1471 17947
+ 0 17964
+ 740 17949
+ 8 17966
= 17967 11
+ 740 11
+ 8 17805
= 17969 17970
spec 17812 0 17813
spec 17971 17744 17972
refl 17965
law 17974
subst 17968 17964 17746 17973 17975
+ 17942 0
= 17977 17970
spec 25 1471 14359
spec 17978 17947 17979
subst 17963 17965 17747 17976 17980
refl 17959
law 17982
subst 17962 17958 17747 17981 17983
+ 17943 0
+ 8 17977
= 17985 17986
spec 25 17938 14359
spec 17987 17947 17988
subst 17957 17959 17748 17984 17989
refl 17953
law 17991
subst 17956 17952 17748 17990 17992
+ 17944 0
+ 57 17985
= 17994 17995
spec 16405 17939 16406
spec 17996 17947 17997
subst 17951 17953 17749 17993 17998
* 57 17940
* 0 17940
+ 18000 18001
* 57 17944
* 8 17944
+ 18003 18004
= 18005 0
+ 17940 18001
+ 17944 18004
= 18008 17994
= 18004 0
* 0 17939
+ 58 18011
* 8 17943
+ 14411 18013
= 18014 0
+ 0 18011
+ 8 18013
= 18017 11
= 18013 0
* 0 17938
+ 1471 18020
* 8 17942
+ 740 18022
= 18023 17805
* 8 11
+ 740 65
= 18025 18026
spec 79 0 14464
spec 18027 1471 18028
refl 18021
law 18030
subst 18024 18020 17743 18029 18031
spec 18027 17938 18028
subst 18019 18021 17744 18032 18033
refl 18016
law 18035
subst 18018 18011 17744 18034 18036
+ 0 18013
= 18014 18038
refl 18012
law 18040
subst 18039 58 0 14472 18041
subst 18015 18016 17947 18037 18042
spec 14479 17939 14480
subst 18010 18012 17947 18043 18044
refl 18007
law 18046
subst 18009 18001 17947 18045 18047
+ 0 18004
= 18005 18049
= 18003 0
* 57 17939
+ 7890 18052
* 57 17943
+ 7890 18054
= 18055 0
+ 57 18052
+ 57 18054
= 18058 421
= 18054 0
* 57 17938
+ 61 18061
* 57 17942
+ 349 18063
= 18064 0
+ 0 18061
+ 8 18063
= 18067 11
= 18063 0
* 57 1471
+ 61 18070
* 57 740
+ 349 18072
= 18073 0
+ 0 18070
+ 8 18072
= 18076 11
spec 62 1471 1588
refl 18075
law 18079
subst 18077 18070 1471 18078 18080
+ 0 18072
= 18073 18082
refl 18071
law 18084
subst 18083 61 0 7851 18085
subst 18074 18075 17938 18081 18086
spec 15824 0 15825
spec 15823 1471 18088
subst 18069 18071 17938 18087 18089
refl 18066
law 18091
subst 18068 18061 17938 18090 18092
+ 0 18063
= 18064 18094
refl 18062
law 18096
subst 18095 61 0 7851 18097
subst 18065 18066 17939 18093 18098
spec 15823 17938 18088
subst 18060 18062 17939 18099 18100
refl 18057
law 18102
subst 18059 18052 17939 18101 18103
+ 0 18054
= 18055 18105
refl 18053
law 18107
subst 18106 7890 57 16535 18108
subst 18056 18057 17940 18104 18109
spec 16542 17939 16543
subst 18051 18053 17940 18110 18111
refl 18002
law 18113
subst 18050 18000 17940 18112 18114
subst 18006 18007 17948 18048 18115
spec 14579 0 14580
spec 14578 17940 18117
subst 17946 18002 17948 18116 18118
subst 17946 17948 17749 17999 18119
* 421 17751
* 14575 17754
= 18122 14576
= 17754 0
* 421 421
* 14575 14575
= 18126 0
+ 421 17938
spec 16404 17938 16981
* 0 421
+ 16540 18130
* 57 14575
* 8 14575
+ 18132 18133
= 18134 0
+ 421 18130
+ 14575 18133
= 18137 16403
= 18133 0
+ 58 1471
+ 14411 740
+ 0 740
= 18141 18142
refl 18140
law 18144
subst 18143 58 0 14472 18145
spec 14479 0 14480
subst 18139 18140 17938 18146 18147
refl 18136
law 18149
subst 18138 18130 17938 18148 18150
+ 0 18133
= 18134 18152
= 18132 0
+ 7890 349
= 18155 0
+ 57 61
+ 57 349
= 18158 421
refl 18157
law 18160
subst 18159 61 0 7851 18161
+ 0 349
= 18155 18163
refl 16541
law 18165
subst 18164 7890 57 16535 18166
subst 18156 18157 421 18162 18167
spec 16542 0 16543
subst 18154 16541 421 18168 18169
refl 18131
law 18171
subst 18153 16540 421 18170 18172
subst 18135 18136 18128 18151 18173
spec 14578 421 18117
subst 18127 18131 18128 18174 18175
subst 18127 18128 17940 18129 18176
* 421 199
* 14575 9
= 18179 14576
refl 18178
law 18181
subst 18180 199 421 17002 18182
* 0 9
= 17754 18184
refl 17751
law 18186
subst 18185 199 421 17002 18187
subst 18124 18178 18125 18183 18188
subst 18124 18125 17940 18177 18189
refl 18121
law 18191
subst 18123 17751 17940 18190 18192
* 0 17754
= 17755 18194
refl 17752
law 18196
subst 18195 199 421 17002 18197
subst 17937 18121 17941 18193 18198
subst 17937 17941 17749 18120 18199
refl 17753
law 18201
subst 17936 17752 17749 18200 18202
subst 17758 17918 17759 17935 18203
subst 17758 17759 17750 17917 18204
subst 17757 17753 17750 18205 18202
+ 57 421
+ 57 17938
* 18207 18208
+ 57 14575
+ 57 17942
* 18210 18211
= 18212 0
+ 0 17947
+ 57 18214
+ 18208 18215
+ 8 17949
+ 57 18217
+ 18211 18218
= 18219 0
+ 17938 18215
+ 57 18221
+ 17942 18218
+ 57 18223
= 18224 421
= 18223 0
+ 1471 18215
+ 0 18227
+ 740 18218
+ 8 18229
= 18230 11
= 18229 0
+ 1471 18214
+ 57 18233
+ 740 18217
+ 57 18235
= 18236 421
= 18235 0
spec 17971 17947 17972
subst 18238 17965 17747 17976 18239
refl 18234
law 18241
subst 18237 18233 17747 18240 18242
spec 17807 18214 17814
subst 18232 18234 17775 18243 18244
refl 18228
law 18246
subst 18231 18227 17775 18245 18247
spec 17978 18215 17979
subst 18226 18228 17776 18248 18249
subst 18226 17776 17749 17777 18250
refl 18222
law 18252
subst 18225 18221 17749 18251 18253
+ 18211 0
+ 57 17977
= 18255 18256
spec 16405 17938 16406
spec 18257 18215 18258
subst 18220 18222 17750 18254 18259
* 57 18208
* 421 18208
+ 18261 18262
* 57 18211
* 14575 18211
+ 18264 18265
= 18266 0
+ 18208 18262
+ 18211 18265
= 18269 18255
= 18265 0
+ 0 17743
+ 18208 18272
+ 8 17760
+ 18211 18274
= 18275 0
+ 17938 18272
+ 57 18277
+ 17942 18274
+ 57 18279
= 18280 421
= 18279 0
+ 1471 18272
+ 0 18283
+ 740 18274
+ 8 18285
= 18286 11
spec 17971 17743 17972
refl 18284
law 18289
subst 18287 18283 17947 18288 18290
spec 17978 18272 17979
subst 18282 18284 18214 18291 18292
refl 18278
law 18294
subst 18281 18277 18214 18293 18295
spec 18257 18272 18258
subst 18276 18278 18215 18296 18297
* 0 18208
+ 18261 18299
* 8 18211
+ 18264 18301
= 18302 0
+ 18208 18299
+ 18211 18301
= 18305 18255
= 18301 0
+ 58 18020
+ 14411 18022
= 18309 0
+ 0 18020
+ 8 18022
= 18312 11
refl 18311
law 18314
subst 18313 18020 17743 18029 18315
+ 0 18022
= 18309 18317
refl 18308
law 18319
subst 18318 58 0 14472 18320
subst 18310 18311 18272 18316 18321
spec 14479 17938 14480
subst 18307 18308 18272 18322 18323
refl 18304
law 18325
subst 18306 18299 18272 18324 18326
+ 0 18301
= 18302 18328
= 18264 0
+ 7890 18061
+ 7890 18063
= 18332 0
+ 57 18061
+ 57 18063
= 18335 421
refl 18334
law 18337
subst 18336 18061 17938 18090 18338
= 18332 18094
refl 18331
law 18341
subst 18340 7890 57 16535 18342
subst 18333 18334 18208 18339 18343
spec 16542 17938 16543
subst 18330 18331 18208 18344 18345
refl 18300
law 18347
subst 18329 18261 18208 18346 18348
subst 18303 18304 18273 18327 18349
spec 14578 18208 18117
subst 18271 18300 18273 18350 18351
subst 18271 18273 18215 18298 18352
refl 18268
law 18354
subst 18270 18262 18215 18353 18355
+ 0 18265
= 18266 18357
refl 18263
law 18359
subst 18358 18261 18208 18346 18360
subst 18267 18268 18216 18356 18361
* 18210 0
+ 61 14576
= 18363 18364
spec 14579 421 14580
spec 18365 18208 18366
subst 18213 18263 18216 18362 18367
subst 18213 18216 17750 18260 18368
* 199 0
s 18370
* 18207 18371
* 18210 17740
= 18373 18363
= 17740 0
+ 17938 57
+ 17942 57
= 18377 0
+ 57 1471
+ 0 18379
spec 15856 1471 15858
+ 1471 57
+ 0 18382
+ 740 57
+ 8 18384
= 18385 11
= 17805 18142
spec 18 1471 1588
spec 18387 57 18388
refl 18383
law 18390
subst 18386 18382 18379 18389 18391
spec 17978 57 17979
subst 18378 18383 18380 18392 18393
subst 18378 18380 18208 18381 18394
s 17938
= 0 18377
+ 17938 1
s 18398
+ 17942 1
s 18400
= 18401 199
add0 17938
law 18403
refl 18399
law 18405
subst 18402 18398 17938 18404 18406
addS 17938 1
law 18408
subst 18378 18399 18396 18407 18409
refl 18376
law 18411
subst 18397 18376 18396 18410 18412
= 17740 199
= 17739 0
* 421 0
* 14575 8
= 18417 0
+ 61 1471
+ 349 740
= 18420 18142
refl 18419
law 18422
subst 18421 61 0 7851 18423
spec 14578 0 18117
subst 18418 18419 17938 18424 18425
= 17739 70
refl 18370
law 18428
subst 18427 199 421 17002 18429
subst 18415 18416 17938 18426 18430
refl 18371
law 18432
subst 18414 18370 17938 18431 18433
subst 18375 18396 18376 18413 18434
subst 18375 18376 18208 18395 18435
refl 18372
law 18437
subst 18374 18371 18208 18436 18438
* 0 17740
= 17741 18440
s 199
= 11922 0
+ 421 57
+ 14575 57
= 18445 0
+ 57 596
+ 57 16956
= 18448 421
refl 18447
law 18450
subst 18449 596 421 16986 18451
spec 16404 57 16981
subst 18446 18447 18207 18452 18453
s 421
= 0 18445
+ 421 1
s 18457
+ 14575 1
s 18459
= 18460 199
add0 421
law 18462
refl 18458
law 18464
subst 18461 18457 421 18463 18465
addS 421 1
law 18467
subst 18446 18458 18455 18466 18468
refl 18444
law 18470
subst 18456 18444 18455 18469 18471
= 11922 199
refl 18442
law 18474
subst 18473 199 421 17002 18475
subst 18443 18455 18444 18472 18476
subst 18443 18444 18207 18454 18477
* 18442 18371
refl 18479
law 18480
subst 18441 18442 18207 18478 18481
subst 17742 18372 18209 18439 18482
subst 17742 18209 17750 18369 18483
subst 17742 17750 17753 18206 18484
subst 17737 199 8 17738 18485
mp 17731 17732 18486
intro 18487
mp 17728 1588 18488
intro 18489
gen 18490
mp 202 17721 18491
intro 18492
dne 18493
intro 18494
gen 18495
mp 748 17719 18496
intro 18497
spec 204 0 1588
= 1 0
imp 18500 95
imp 684 18501
spec 195 1 1588
spec 18502 0 18503
mp 684 18504 1588
subst 9688 0 1 1588 9708
mp 18500 18505 18506
intro 18507
mp 198 18499 18508
intro 18509
gen 18510
mp 739 18498 18511
intro 18512
= 11 252
imp 18514 95
all 18515
imp 18516 95
imp 18517 723
imp 684 18518
all 18519
imp 18520 727
imp 18521 95
imp 18522 95
imp 684 18523
imp 18524 95
imp 18525 95
all 18526
imp 18527 95
imp 735 18528
all 18529
= 11 1
imp 18531 95
all 18532
imp 18533 95
imp 18534 723
imp 684 18535
all 18536
imp 18537 206
imp 18538 95
imp 18539 95
imp 684 18540
imp 18541 95
imp 18542 95
all 18543
imp 18544 95
ind 735
= 65 174
imp 18547 95
all 18548
imp 18549 95
imp 18534 18550
imp 684 18551
all 18552
imp 108 95
imp 18553 18554
imp 18555 95
imp 18556 95
imp 425 18557
imp 18558 95
spec 18543 199 1588
mp 425 1588 16922
= 421 1
imp 18562 95
all 18563
imp 18564 95
spec 187 1 1588
imp 114 684
imp 680 18567
all 18568
spec 131 57 1588
spec 18569 0 18570
spec 18568 1 18571
mp 684 18572 1588
mp 18534 18573 1588
mp 18565 18566 18574
intro 18575
dne 18576
intro 18577
intro 18578
gen 18579
mp 18553 1588 18580
mp 108 18581 13693
intro 18582
mp 18556 18561 18583
intro 18584
mp 18559 18560 18585
intro 18586
mp 18545 18546 18587
= 11 229
imp 18589 95
all 18590
imp 18591 95
imp 18592 723
imp 684 18593
all 18594
imp 940 95
imp 18595 18596
imp 18597 95
imp 18598 95
imp 684 18599
imp 18600 95
imp 18601 95
all 18602
imp 18603 95
* 8 174
= 421 18605
imp 18606 95
all 18607
imp 18608 95
* 20 252
= 65 18610
imp 18611 95
all 18612
imp 18613 95
imp 18517 18614
imp 684 18615
all 18616
= 119 18605
imp 18618 95
all 18619
imp 18620 95
imp 18621 95
imp 18617 18622
imp 18623 95
imp 18624 95
imp 18609 18625
imp 18626 95
spec 18602 18184 1588
= 421 174
imp 18629 95
all 18630
imp 18631 95
spec 691 0 1588
spec 690 9 18633
mp 684 18634 1588
spec 425 8 1588
mp 18632 18635 18636
mp 18609 1588 18637
= 0 174
imp 18639 95
= 76 118
imp 18641 95
all 18642
imp 18643 95
= 76 154
imp 18645 95
all 18646
imp 18647 95
imp 18644 18648
spec 704 0 1588
spec 703 8 18650
spec 18649 174 18651
imp 764 812
imp 684 18653
spec 18654 0 1588
mp 684 18655 1588
spec 706 20 16239
spec 215 174 16237
mp 18517 18658 1588
mp 18640 18659 1588
mp 269 18657 18660
mp 719 18656 18661
mp 723 18652 18662
mp 18614 1588 18663
intro 18664
= 70 18605
spec 18612 8 1588
= 6578 18610
subst 9688 0 174 1588 9708
* 0 252
= 257 18670
spec 72 174 1588
spec 18671 8 18672
subst 18668 174 0 18669 18673
mp 18666 18667 18674
intro 18675
mp 18614 1588 18676
intro 18677
mp 18640 18665 18678
intro 18679
dne 18680
intro 18681
intro 18682
gen 18683
mp 18617 1588 18684
= 11 18605
imp 18686 95
all 18687
imp 18688 95
spec 12816 0 12817
spec 1586 18184 18690
mp 127 18691 1588
spec 714 0 1588
spec 713 9 18693
mp 18632 18694 18636
mp 18689 18692 18695
mp 18621 18685 18696
intro 18697
mp 18624 18638 18698
intro 18699
mp 18627 18628 18700
intro 18701
intro 18702
mp 127 1588 1588
intro 18704
intro 18705
mp 728 1588 18706
intro 18707
dne 18708
mp 127 18703 18709
intro 18710
mp 726 1588 1588
intro 18712
intro 18713
mp 728 1588 18714
intro 18715
dne 18716
mp 726 18711 18717
intro 18718
mp 729 1588 1588
intro 18720
intro 18721
mp 731 1588 18722
intro 18723
dne 18724
mp 729 18719 18725
intro 18726
mp 731 1588 12976
intro 18728
dne 18729
mp 684 18727 18730
intro 18731
mp 732 18732 1588
mp 18604 1588 18733
intro 18734
gen 18735
mp 734 1588 18736
intro 18737
dne 18738
intro 18739
gen 18740
mp 18530 18588 18741
gen 18742
mp 737 18513 18743
intro 18744
+ 14414 0
= 18746 75
imp 18747 95
all 18748
imp 18749 95
= 28 14414
imp 18751 95
all 18752
imp 18753 95
= 119 15229
imp 18755 95
all 18756
imp 18757 95
+ 15229 0
= 18759 8
imp 18760 95
all 18761
imp 18762 95
imp 18763 127
imp 18758 18764
spec 1587 14411 1589
spec 18765 65 18766
= 8 14411
spec 1594 14411 1595
= 0 14414
refl 14411
law 18771
subst 18770 14411 8 10683 18772
mp 18768 18769 18773
mp 18754 18767 18774
= 18759 154
imp 18776 95
all 18777
imp 18778 95
imp 684 18779
imp 16046 18780
= 153 10875
imp 18782 95
all 18783
imp 18784 95
imp 114 18785
imp 13916 18786
all 18787
= 10028 118
imp 18789 95
all 18790
imp 18791 95
* 231 20
+ 18793 0
= 18794 154
imp 18795 95
all 18796
imp 18797 95
imp 114 18798
imp 18792 18799
all 18800
all 18801
spec 163 8 1588
spec 18802 8 18803
spec 18788 57 18804
spec 18781 0 18805
mp 13011 18806 13013
mp 684 18807 1588
mp 18750 18775 18808
intro 18809
gen 18810
gen 18811
mp 715 18745 18812
intro 18813
+ 10071 0
= 18815 16956
imp 18816 95
all 18817
imp 18818 95
= 11017 21
imp 18820 95
all 18821
imp 18822 95
imp 18823 1584
all 18824
spec 172 8 1588
spec 18825 0 18826
spec 170 57 18827
= 175 16956
imp 18829 95
all 18830
imp 18831 95
= 18815 174
imp 18833 95
all 18834
imp 18835 95
+ 10076 0
= 18837 252
imp 18838 95
all 18839
imp 18840 95
= 18837 8
imp 18842 95
all 18843
imp 18844 95
imp 11661 18845
imp 18841 18846
+ 11004 0
= 18848 20
imp 18849 95
all 18850
imp 18851 95
= 18848 8
imp 18853 95
all 18854
imp 18855 95
imp 114 18856
imp 18852 18857
all 18858
spec 131 16956 1588
spec 18859 9 18860
spec 18847 596 18861
= 16956 9
imp 16959 18845
spec 116 16956 1588
spec 18864 9 18865
refl 9
law 18867
subst 18639 9 14575 16974 18868
subst 16959 14575 9 18869 16957
mp 18863 18866 18870
mp 18836 18862 18871
= 10 16956
imp 18873 95
all 18874
imp 18875 95
= 392 174
imp 18877 95
all 18878
imp 18879 95
imp 192 11661
imp 18880 18881
spec 13074 199 13075
spec 18882 596 18883
mp 179 18884 1588
imp 16984 192
spec 116 199 1588
spec 18886 596 18887
subst 16987 596 421 16986 17000
subst 16984 421 596 18889 17002
mp 597 18888 18890
mp 18876 18885 18891
mp 18832 18872 18892
mp 18819 18828 18893
intro 18894
gen 18895
gen 18896
mp 708 18814 18897
intro 18898
= 10880 749
imp 18900 95
all 18901
imp 18902 95
* 118 70
= 18904 75
spec 18901 70 1588
* 133 6559
= 18907 0
* 693 8
* 10875 20
= 18910 6578
refl 18909
law 18912
subst 18911 693 20 1588 18913
= 0 18910
spec 10906 8 10913
subst 18915 18909 18904 18916 18913
subst 18908 18909 75 18914 18917
mp 18905 18906 18918
intro 18919
mp 18903 1588 18920
intro 18921
gen 18922
mp 696 1588 18923
intro 18924
dne 18925
intro 18926
gen 18927
gen 18928
gen 18929
mp 705 18899 18930
intro 18931
+ 7890 0
= 18933 75
imp 18934 95
all 18935
imp 18936 95
= 421 7890
imp 18938 95
all 18939
imp 18940 95
= 18933 8
imp 18942 95
all 18943
imp 18944 95
imp 18945 684
imp 18941 18946
spec 18569 7890 18570
spec 18947 65 18948
= 57 7890
imp 2575 684
spec 116 57 1588
spec 18951 7890 18952
= 0 7890
refl 7890
law 18955
subst 18954 7890 57 16535 18956
mp 18950 18953 18957
mp 18941 18949 18958
= 18933 154
imp 18960 95
all 18961
imp 18962 95
imp 684 18963
imp 874 18964
= 13935 10875
imp 18966 95
all 18967
imp 18968 95
imp 114 18969
imp 760 18970
all 18971
spec 13950 8 13951
spec 18972 57 18973
spec 18965 0 18974
mp 680 18975 1588
mp 684 18976 1588
mp 18937 18959 18977
intro 18978
intro 18979
gen 18980
gen 18981
mp 692 18932 18982
intro 18983
= 57 356
imp 18985 95
all 18986
imp 18987 95
imp 18988 95
imp 354 18989
imp 18990 95
= 57 291
imp 18992 95
all 18993
imp 18994 95
imp 18995 95
imp 289 18996
imp 18997 95
s 10890
+ 18999 0
= 19000 374
imp 19001 95
all 19002
imp 19003 95
+ 379 10890
= 57 19005
imp 19006 95
all 19007
imp 19008 95
imp 19009 95
imp 19004 19010
imp 19011 95
imp 18998 19012
imp 367 19013
all 19014
all 19015
imp 18991 95
imp 19016 19017
imp 19018 95
imp 19019 95
imp 18991 19020
imp 19021 95
imp 19022 95
all 19023
imp 19024 95
spec 673 57 1588
s 7890
= 348 19027
imp 19028 95
all 19029
imp 19030 95
* 0 19027
+ 19032 57
= 57 19033
imp 19034 95
all 19035
imp 19036 95
imp 19037 95
imp 19031 19038
imp 19039 95
* 174 57
s 19041
= 10 19042
imp 19043 95
all 19044
imp 19045 95
* 0 19042
+ 19047 8
= 57 19048
imp 19049 95
all 19050
imp 19051 95
imp 19052 95
imp 19046 19053
imp 19054 95
s 15026
+ 19056 0
* 372 57
s 19058
= 19057 19059
imp 19060 95
all 19061
imp 19062 95
* 0 19059
+ 19064 15026
= 57 19065
imp 19066 95
all 19067
imp 19068 95
imp 19069 95
imp 19063 19070
imp 19071 95
imp 19055 19072
imp 367 19073
all 19074
all 19075
imp 19040 95
imp 19076 19077
imp 19078 95
imp 19079 95
imp 19040 19080
imp 19081 95
spec 19023 57 1588
+ 347 1
= 19084 19027
spec 19029 1 1588
= 19084 0
= 0 19027
= 19027 0
= 19027 199
refl 19027
law 19091
subst 19090 7890 57 16535 19092
subst 19089 347 618 5368 19093
subst 19088 19027 618 19094 19092
+ 618 1
add0 618
law 19097
= 19084 2
refl 19084
law 19100
subst 19099 347 618 5368 19101
subst 19087 19096 618 19098 19102
subst 19087 618 19027 19095 19103
mp 19085 19086 19104
intro 19105
mp 19031 1588 19106
* 1 19027
+ 19108 57
= 57 19109
spec 19035 1 1588
= 0 19109
= 19109 0
= 19109 596
= 19108 0
* 1 618
spec 55 618 1588
= 19108 54
refl 19108
law 19119
subst 19118 19027 618 19094 19120
subst 19115 19116 1 19117 19121
refl 19109
law 19123
subst 19114 19108 1 19122 19124
subst 19113 2577 57 2578 19125
subst 19112 19109 57 19126 19124
mp 19110 19111 19127
intro 19128
mp 19037 19107 19129
intro 19130
mp 19040 1588 19131
mp 19076 1588 13087
mp 19040 19133 19131
intro 19134
mp 19079 19132 19135
intro 19136
mp 19082 19083 19137
intro 19138
mp 19025 19026 19139
intro 19140
gen 19141
mp 676 18984 19142
intro 19143
= 643 0
= 643 199
subst 19146 639 637 1588 1795
subst 19145 3970 634 3975 19147
mp 644 19144 19148
intro 19149
= 641 0
+ 637 5327
= 19152 0
* 347 5213
+ 19154 618
= 19155 0
= 19155 5373
= 19154 612
spec 3 57 1588
refl 19154
law 19160
subst 19158 5213 57 19159 19161
refl 19155
law 19163
subst 19157 19154 619 19162 19164
subst 19156 5354 5333 5372 19165
subst 19156 5333 634 5353 19166
+ 637 5548
+ 19154 421
= 19168 19169
+ 5297 5548
+ 19154 11
= 19171 19172
all 19173
spec 5308 1 5309
spec 19174 57 19175
spec 19170 57 19176
subst 19153 19155 634 19167 19177
+ 637 0
= 641 19179
refl 641
law 19181
subst 19180 57 5327 5427 19182
= 641 596
subst 19184 637 637 2968 19182
subst 19151 641 19152 19183 19185
subst 19151 19152 634 19178 19186
mp 642 19150 19187
intro 19188
= 639 0
= 639 199
refl 639
law 19192
subst 19191 347 620 1588 19193
subst 19190 2302 637 4145 19194
mp 640 19189 19195
intro 19196
= 636 0
+ 620 5327
= 19199 0
+ 19154 2577
= 19201 0
subst 4142 637 637 2968 2968
+ 619 2577
= 19204 5055
refl 19204
law 19206
subst 19205 2577 57 2578 19207
= 19201 5708
refl 19201
law 19210
subst 19209 19154 619 19162 19211
subst 19202 19204 637 19208 19212
subst 19202 637 637 19203 19213
+ 620 5548
+ 19154 5
= 19215 19216
spec 19174 1 19175
spec 19217 57 19218
subst 19200 19201 637 19214 19219
subst 2962 57 5327 5427 2964
= 636 596
subst 19222 620 620 2155 2964
subst 19198 636 19199 19221 19223
subst 19198 19199 637 19220 19224
mp 638 19197 19225
intro 19226
+ 7758 6956
= 19228 0
+ 633 6956
= 19230 5339
refl 19230
law 19232
subst 19231 6956 1 6961 19233
= 19228 6965
refl 19228
law 19236
subst 19235 7758 633 7784 19237
subst 19229 19230 634 19234 19238
subst 19229 634 634 7970 19239
spec 7792 1 7793
subst 4317 19228 634 19240 19241
subst 2131 620 620 2155 2160
subst 4317 632 634 19242 19243
mp 635 19227 19244
intro 19245
+ 601 8
* 118 19247
= 19248 0
+ 6559 6559
+ 6578 19250
* 347 749
+ 19252 154
= 0 19253
= 19253 0
+ 19250 6578
+ 15028 15028
+ 19257 15026
= 19258 0
+ 6559 16359
+ 15028 16386
= 19261 16670
+ 7852 11
+ 8 15102
= 19263 19264
all 19265
spec 37 6559 1588
spec 19266 6578 19267
spec 19262 6559 19268
+ 6559 6578
+ 6559 19270
+ 15028 15026
+ 15028 19272
= 19273 16422
spec 16424 6578 16425
refl 19271
law 19276
subst 19274 19270 16359 19275 19277
+ 19257 0
+ 15028 16422
= 19279 19280
+ 7852 8
+ 19282 0
= 19283 19263
all 19284
spec 26 6559 1588
spec 19285 6559 19286
spec 19281 6578 19287
subst 19259 19271 19260 19278 19288
subst 19259 19260 19251 19269 19289
+ 19250 76
+ 19257 154
= 19292 19279
refl 19291
law 19294
subst 19293 76 6578 16473 19295
+ 0 154
= 19253 19297
= 19252 0
* 618 6559
* 618 15028
= 19301 0
+ 17315 17315
+ 15799 15799
= 19304 0
+ 6559 17315
+ 15028 15799
= 19307 16422
refl 19306
law 19309
subst 19308 17315 6559 17322 19310
= 19304 17326
refl 19303
law 19313
subst 19312 17315 6559 17322 19314
subst 19305 19306 19250 19311 19315
* 618 0
+ 61 61
= 19317 19318
spec 14579 57 14580
spec 19319 6559 19320
subst 19302 19303 19250 19316 19321
* 618 75
* 618 749
= 19324 19317
refl 19323
law 19326
subst 19325 75 6559 16621 19327
* 0 749
= 19252 19329
refl 626
law 19331
subst 19330 347 618 5368 19332
subst 19299 19323 19300 19328 19333
subst 19299 19300 19250 19322 19334
refl 627
law 19336
subst 19298 626 19250 19335 19337
subst 19255 19291 19256 19296 19338
subst 19255 19256 19251 19290 19339
subst 19254 627 19251 19340 19337
+ 8 8
+ 0 19342
* 20 19343
+ 20 20
+ 8 19345
* 118 19346
= 19347 0
* 20 19342
+ 76 19349
* 118 19345
+ 154 19351
= 19352 0
+ 6578 19349
+ 15026 19351
= 19355 16386
= 19351 0
+ 75 75
+ 749 749
= 19359 0
+ 6559 75
+ 15028 749
= 19362 16422
refl 19361
law 19364
subst 19363 75 6559 16621 19365
= 19359 16744
refl 19358
law 19368
subst 19367 75 6559 16621 19369
subst 19360 19361 19250 19366 19370
spec 17466 8 17467
subst 19357 19358 19250 19371 19372
refl 19354
law 19374
subst 19356 19349 19250 19373 19375
+ 0 19351
= 19352 19377
refl 19350
law 19379
subst 19378 76 6578 16473 19380
subst 19353 19354 19251 19376 19381
spec 14427 19342 16803
subst 19348 19350 19251 19382 19383
= 19248 693
= 19247 0
+ 19342 0
+ 19345 8
= 19388 0
+ 8 16
spec 35 8 14675
+ 8 11
+ 20 21
= 19393 28
refl 19392
law 19395
subst 19394 11 16 14617 19396
+ 19345 0
+ 20 28
= 19398 19399
spec 14316 8 14317
spec 19400 0 19401
subst 19389 19392 19390 19397 19402
subst 19389 19390 19343 19391 19403
= 19247 16
= 601 0
* 618 8
* 618 20
= 19408 0
+ 349 349
+ 11569 11569
= 19411 0
+ 8 349
+ 20 11569
= 19414 28
refl 19413
law 19416
subst 19415 349 8 15813 19417
+ 0 11569
= 19411 19419
refl 19410
law 19421
subst 19420 349 8 15813 19422
subst 19412 19413 19342 19418 19423
spec 19319 8 19320
subst 19409 19410 19342 19424 19425
= 601 6578
refl 623
law 19428
subst 19427 347 618 5368 19429
subst 19406 19407 19342 19426 19430
refl 624
law 19432
subst 19405 623 19342 19431 19433
subst 19386 19387 19343 19404 19434
refl 625
law 19436
subst 19385 624 19343 19435 19437
subst 19249 19344 19251 19384 19438
subst 19249 19251 627 19341 19439
gen 19440
gen 19441
gen 19442
mp 631 19246 19443
intro 19444
mp 622 19445 2409
intro 19446
+ 5327 5327
= 19448 0
* 347 5271
+ 19450 618
= 19451 0
+ 5326 347
= 19453 0
+ 5330 1
= 19455 0
subst 2403 620 620 2155 2155
= 620 5055
subst 19458 1 1 2072 2155
= 19455 2
refl 19455
law 19461
subst 19460 5330 619 5378 19462
subst 19456 620 620 19459 19463
subst 19456 620 620 19457 19464
spec 616 1 1588
subst 19454 19455 620 19465 19466
+ 5326 618
= 19468 5548
refl 19468
law 19470
subst 19469 618 347 5369 19471
= 19451 5373
= 19450 612
spec 6 1 1588
refl 19450
law 19476
subst 19474 5271 1 19475 19477
refl 19451
law 19479
subst 19473 19450 5326 19478 19480
subst 19452 19468 19453 19472 19481
subst 19452 19453 620 19467 19482
+ 5327 5548
+ 19450 421
= 19484 19485
+ 5387 5548
+ 19450 11
= 19487 19488
all 19489
spec 5398 1 5399
spec 19490 57 19491
spec 19486 57 19492
subst 19449 19451 620 19483 19493
+ 5327 57
= 19495 5404
refl 19495
law 19497
subst 19496 57 5327 5427 19498
= 618 596
subst 19500 57 5327 5427 5367
subst 5357 19495 19448 19499 19501
subst 5357 19448 620 19494 19502
mp 621 19447 19503
intro 19504
+ 623 347
= 19506 0
+ 0 0
+ 57 19508
+ 57 19509
* 347 16956
+ 19511 1
= 0 19512
= 19512 0
+ 19510 1
add0 19510
law 19516
= 19512 2
= 19511 0
* 618 421
* 618 14575
= 19521 0
+ 421 421
+ 14575 14575
= 19524 0
+ 0 421
+ 57 19526
+ 8 14575
+ 57 19528
= 19529 421
spec 15856 0 15858
refl 19527
law 19532
subst 19530 19526 19509 19531 19533
spec 16404 421 16981
subst 19525 19527 19510 19534 19535
+ 16540 16540
+ 18132 18132
= 19538 0
+ 421 16540
+ 14575 18132
= 19541 16403
refl 19540
law 19543
subst 19542 16540 421 18170 19544
+ 0 18132
= 19538 19546
refl 19537
law 19548
subst 19547 16540 421 18170 19549
subst 19539 19540 19523 19545 19550
spec 19319 421 19320
subst 19522 19537 19523 19551 19552
subst 19522 19523 19510 19536 19553
* 618 596
* 618 16956
= 19556 19317
refl 19555
law 19558
subst 19557 596 421 16986 19559
* 0 16956
= 19511 19561
refl 614
law 19563
subst 19562 347 618 5368 19564
subst 19519 19555 19520 19560 19565
subst 19519 19520 19510 19554 19566
refl 615
law 19568
subst 19518 614 19510 19567 19569
subst 19514 19515 19510 19517 19570
subst 19513 615 19510 19571 19569
+ 19508 618
+ 19342 618
= 19574 0
+ 0 18207
+ 8 18210
= 19577 0
spec 15856 421 15858
subst 19578 19527 19510 19534 19579
+ 0 5373
+ 8 618
+ 8 19582
= 19583 11
= 19582 0
spec 15856 57 15858
subst 19585 18447 18207 18452 19586
refl 19581
law 19588
subst 19584 5373 18207 19587 19589
= 19387 19392
spec 25 0 14359
spec 19591 618 19592
subst 19575 19581 19576 19590 19593
subst 19575 19576 19510 19580 19594
+ 19508 347
+ 19342 347
= 19597 19387
refl 19596
law 19599
subst 19598 347 618 5368 19600
+ 0 347
= 19506 19602
= 623 0
= 19407 0
= 19410 0
+ 0 61
= 19413 11
refl 19607
law 19609
subst 19608 61 0 7851 19610
= 19410 18163
refl 19318
law 19613
subst 19612 61 0 7851 19614
subst 19606 19607 19508 19611 19615
spec 19319 0 19320
subst 19605 19318 19508 19616 19617
= 623 70
refl 612
law 19620
subst 19619 347 618 5368 19621
subst 19604 19317 19508 19618 19622
refl 613
law 19624
subst 19603 612 19508 19623 19625
subst 19507 19596 19573 19601 19626
subst 19507 19573 19510 19595 19627
subst 19507 19510 615 19572 19628
gen 19629
mp 617 19505 19630
intro 19631
+ 1943 20
+ 19633 600
= 19634 0
+ 118 118
+ 20 19636
+ 20 19637
+ 8 19638
+ 0 19639
+ 133 118
* 347 19641
+ 19642 21
= 0 19643
= 19643 0
+ 19638 16
+ 133 133
+ 118 19647
+ 118 19648
+ 19649 14369
= 19650 0
+ 8 19637
+ 0 19652
+ 20 19653
+ 20 19648
+ 8 19655
+ 118 19656
= 19657 0
+ 20 19652
+ 0 19659
+ 118 19655
+ 8 19661
= 19662 11
spec 15094 19637 15095
refl 19660
law 19665
subst 19663 19659 19639 19664 19666
spec 11000 0 11001
spec 14658 19652 19668
subst 19658 19660 19640 19667 19669
+ 19637 16
+ 20 19671
+ 19648 14369
+ 118 19673
= 19674 119
= 19673 0
+ 8 19636
+ 0 19677
+ 20 19678
+ 20 19647
+ 8 19680
+ 118 19681
= 19682 0
+ 20 19677
+ 0 19684
+ 118 19680
+ 8 19686
= 19687 11
spec 15094 19636 15095
refl 19685
law 19690
subst 19688 19684 19652 19689 19691
spec 14658 19677 19668
subst 19683 19685 19653 19692 19693
+ 19636 16
+ 20 19695
+ 19647 14369
+ 118 19697
= 19698 119
= 19697 0
+ 8 118
+ 0 19701
+ 118 19702
+ 8 10955
+ 133 19704
= 19705 0
+ 118 19701
+ 0 19707
+ 133 10955
+ 8 19709
= 19710 11
+ 133 28
+ 20 134
= 19712 19713
spec 14818 8 14819
spec 19714 118 19715
refl 19708
law 19717
subst 19711 19707 19677 19716 19718
spec 10999 19701 14826
subst 19706 19708 19678 19719 19720
+ 118 16
+ 118 19722
+ 133 14369
+ 133 19724
= 19725 134
= 19724 0
+ 0 141
+ 8 139
= 19729 11
spec 14806 8 14807
refl 19728
law 19732
subst 19730 141 19701 19731 19733
spec 10999 8 14826
subst 19727 19728 19702 19734 19735
refl 19723
law 19737
subst 19726 19722 19702 19736 19738
+ 19647 0
+ 133 134
= 19740 19741
+ 856 0
= 19743 14815
all 19744
spec 26 118 1588
spec 19745 118 19746
spec 19742 16 19747
subst 19700 19723 19703 19739 19748
subst 19700 19703 19678 19721 19749
refl 19696
law 19751
subst 19699 19695 19678 19750 19752
+ 19648 0
+ 118 19740
= 19754 19755
spec 11019 19636 11020
spec 19756 16 19757
subst 19676 19696 19679 19753 19758
subst 19676 19679 19653 19694 19759
refl 19672
law 19761
subst 19675 19671 19653 19760 19762
+ 19649 0
+ 118 19754
= 19764 19765
spec 11019 19637 11020
spec 19766 16 19767
subst 19651 19672 19654 19763 19768
subst 19651 19654 19640 19670 19769
+ 19638 11
+ 19649 21
= 19772 19764
refl 19771
law 19774
subst 19773 11 16 14617 19775
+ 0 21
= 19643 19777
= 19642 0
+ 20 118
* 618 19780
+ 118 133
* 618 19782
= 19783 0
+ 19780 19780
+ 19782 19782
= 19786 0
+ 118 19780
+ 20 19788
+ 133 19782
+ 118 19790
= 19791 119
+ 133 119
+ 118 134
= 19793 19794
spec 14818 20 14819
spec 19795 118 19796
refl 19789
law 19798
subst 19792 19788 19637 19797 19799
+ 19782 0
= 19801 19794
spec 11019 118 11020
spec 19802 19780 19803
subst 19787 19789 19638 19800 19804
* 57 19780
+ 19806 19806
* 57 19782
+ 19808 19808
= 19809 0
+ 19780 19806
+ 19782 19808
= 19812 19801
= 19808 0
+ 11569 11531
+ 11531 11554
= 19816 0
+ 20 11531
+ 118 11554
= 19819 119
refl 19818
law 19821
subst 19820 11531 118 13907 19822
+ 0 11554
= 19816 19824
spec 62 20 1588
refl 19815
law 19827
subst 19825 11569 20 19826 19828
subst 19817 19818 19780 19823 19829
* 57 119
+ 11531 61
= 19831 19832
spec 15824 20 15825
spec 19833 118 19834
subst 19814 19815 19780 19830 19835
refl 19811
law 19837
subst 19813 19806 19780 19836 19838
+ 0 19808
= 19809 19840
refl 19807
law 19842
subst 19841 19806 19780 19836 19843
subst 19810 19811 19785 19839 19844
spec 19319 19780 19320
subst 19784 19807 19785 19845 19846
subst 19784 19785 19638 19805 19847
* 618 604
* 618 19641
= 19850 19317
spec 14806 20 14807
refl 19849
law 19853
subst 19851 604 19780 19852 19854
* 0 19641
= 19642 19856
refl 605
law 19858
subst 19857 347 618 5368 19859
subst 19779 19849 19781 19855 19860
subst 19779 19781 19638 19848 19861
refl 606
law 19863
subst 19778 605 19638 19862 19864
subst 19645 19771 19646 19776 19865
subst 19645 19646 19640 19770 19866
subst 19644 606 19640 19867 19864
+ 0 19345
+ 19677 19869
+ 19680 19677
= 19871 0
+ 0 19638
+ 8 19873
spec 35 19638 14675
+ 19636 19869
+ 8 19876
+ 19647 19677
+ 20 19878
= 19879 28
= 19878 0
+ 20 19780
+ 0 19882
+ 118 19883
+ 118 19782
+ 8 19885
+ 133 19886
= 19887 0
+ 118 19882
+ 0 19889
+ 133 19885
+ 8 19891
= 19892 11
= 19891 0
spec 19795 19780 19796
subst 19894 19789 19638 19800 19895
refl 19890
law 19897
subst 19893 19889 19638 19896 19898
spec 10999 19882 14826
subst 19888 19890 19873 19899 19900
+ 118 19869
+ 118 19902
+ 133 19677
+ 133 19904
= 19905 134
= 19904 0
+ 118 19345
+ 0 19908
+ 133 19636
+ 8 19910
= 19911 11
= 19910 0
+ 20 604
+ 118 19641
= 19915 119
refl 19914
law 19917
subst 19916 604 19780 19852 19918
spec 19795 20 19796
subst 19913 19914 19882 19919 19920
refl 19909
law 19922
subst 19912 19908 19882 19921 19923
spec 10999 19345 14826
subst 19907 19909 19883 19924 19925
refl 19903
law 19927
subst 19906 19902 19883 19926 19928
spec 19742 19869 19747
subst 19881 19903 19884 19929 19930
subst 19881 19884 19873 19901 19931
refl 19877
law 19933
subst 19880 19876 19873 19932 19934
+ 19680 0
+ 20 19740
= 19936 19937
spec 14316 19636 14317
spec 19938 19869 19939
subst 19872 19877 19874 19935 19940
subst 19872 19874 19640 19875 19941
+ 19677 602
+ 19680 600
= 19944 19936
= 600 0
+ 19636 8
= 19947 0
+ 20 45
spec 14658 20 19668
+ 118 141
= 19951 119
spec 10073 0 10074
refl 19399
law 19954
subst 19952 28 45 19953 19955
+ 19636 0
+ 118 119
= 19957 19958
spec 11019 20 11020
spec 19959 0 19960
subst 19948 19399 19949 19956 19961
subst 19948 19949 19869 19950 19962
= 600 16
= 599 0
* 618 118
= 19966 0
+ 11531 11531
= 19968 0
+ 118 11531
= 19970 119
refl 19414
law 19972
subst 19971 11569 20 19826 19973
+ 0 11531
= 19968 19975
refl 19411
law 19977
subst 19976 11569 20 19826 19978
subst 19969 19414 19345 19974 19979
spec 19319 20 19320
subst 19967 19411 19345 19980 19981
= 599 554
refl 601
law 19984
subst 19983 347 618 5368 19985
subst 19965 19408 19345 19982 19986
refl 602
law 19988
subst 19964 601 19345 19987 19989
subst 19946 19398 19869 19963 19990
refl 19943
law 19992
subst 19945 602 19869 19991 19993
+ 0 600
= 19634 19995
= 19633 0
+ 19647 20
= 19998 0
+ 133 139
= 20000 134
refl 19951
law 20002
subst 20001 141 19701 19731 20003
spec 19742 8 19747
subst 19999 19951 19707 20004 20005
subst 19999 19707 19677 19716 20006
= 19633 45
= 1943 0
* 618 133
= 20010 0
+ 11554 11554
= 20012 0
+ 133 11554
= 20014 134
refl 19970
law 20016
subst 20015 11531 118 13907 20017
= 20012 19824
refl 19968
law 20020
subst 20019 11531 118 13907 20021
subst 20013 19970 19636 20018 20022
spec 19319 118 19320
subst 20011 19968 19636 20023 20024
= 1943 9821
refl 599
law 20027
subst 20026 347 618 5368 20028
subst 20009 19966 19636 20025 20029
refl 600
law 20031
subst 20008 599 19636 20030 20032
subst 19997 19947 19677 20007 20033
refl 603
law 20035
subst 19996 600 19677 20034 20036
subst 19635 19943 19870 19994 20037
subst 19635 19870 19640 19942 20038
subst 19635 19640 606 19868 20039
gen 20040
gen 20041
gen 20042
gen 20043
mp 611 19632 20044
intro 20045
gen 18890
mp 598 20046 20047
intro 20048
= 230 9761
imp 20050 95
all 20051
imp 20052 95
+ 9766 133
= 20 20054
imp 20055 95
all 20056
imp 20057 95
imp 20058 95
imp 20053 20059
imp 20060 95
imp 20061 95
imp 9758 20062
imp 20063 95
imp 20064 95
imp 363 20065
imp 20066 95
imp 20067 95
all 20068
imp 20069 95
imp 20070 95
all 20071
imp 20072 95
imp 9786 110
imp 20073 20074
all 20075
all 20076
imp 593 20077
all 20078
= 230 350
imp 20080 95
all 20081
imp 20082 95
+ 355 133
= 20 20084
imp 20085 95
all 20086
imp 20087 95
imp 20088 95
imp 20083 20089
imp 20090 95
imp 20091 95
imp 9691 20092
imp 20093 95
imp 20094 95
imp 363 20095
imp 20096 95
imp 20097 95
all 20098
imp 20099 95
imp 20100 95
all 20101
imp 20102 95
imp 9702 110
imp 20103 20104
all 20105
all 20106
ind 593
imp 10584 417
spec 419 20 1588
spec 20109 0 20110
mp 9702 20111 1588
subst 9688 0 57 20112 9708
spec 20109 8 20110
mp 20103 20114 1588
subst 1593 57 0 20113 20115
intro 20116
intro 20117
gen 20118
gen 20119
mp 20107 20108 20120
= 20 9821
imp 20122 95
imp 9820 20123
imp 20124 95
imp 20125 95
all 20126
= 392 11308
imp 20128 95
all 20129
imp 20130 95
+ 11313 118
= 20 20132
imp 20133 95
all 20134
imp 20135 95
imp 20136 95
imp 20131 20137
imp 20138 95
imp 20139 95
imp 11302 20140
imp 20141 95
imp 20142 95
imp 363 20143
imp 20144 95
imp 20145 95
all 20146
imp 20147 95
imp 20148 95
all 20149
imp 20150 95
= 392 10115
imp 20152 95
all 20153
imp 20154 95
+ 10120 118
= 20 20156
imp 20157 95
all 20158
imp 20159 95
imp 20160 95
imp 20155 20161
imp 20162 95
imp 20163 95
imp 10112 20164
imp 20165 95
imp 20166 95
imp 363 20167
imp 20168 95
imp 20169 95
all 20170
imp 20171 95
imp 20172 95
all 20173
imp 20174 95
imp 20175 9877
imp 20176 95
imp 20177 95
all 20178
imp 20179 95
imp 20151 20180
imp 454 9860
all 20182
all 20183
imp 20184 491
imp 20185 95
imp 20186 95
imp 363 20187
imp 20188 95
imp 20189 95
all 20190
imp 20191 95
imp 20192 95
all 20193
imp 20194 95
imp 506 9948
all 20196
all 20197
imp 20198 542
imp 20199 95
imp 20200 95
imp 363 20201
imp 20202 95
imp 20203 95
all 20204
imp 20205 95
imp 20206 95
all 20207
imp 20208 95
imp 20209 10751
imp 20210 95
imp 20211 95
all 20212
imp 20213 95
imp 20195 20214
all 20215
spec 564 118 1588
spec 20216 20 20217
spec 20181 8 20218
mp 20073 20219 1588
= 20 9875
imp 20221 95
imp 20175 20222
imp 20223 95
imp 20224 95
all 20225
= 230 11308
imp 20227 95
all 20228
imp 20229 95
+ 11313 133
= 20 20231
imp 20232 95
all 20233
imp 20234 95
imp 20235 95
imp 20230 20236
imp 20237 95
imp 20238 95
imp 11302 20239
imp 20240 95
imp 20241 95
imp 363 20242
imp 20243 95
imp 20244 95
all 20245
imp 20246 95
imp 20247 95
all 20248
imp 20249 95
imp 11374 95
imp 11421 20251
imp 20252 95
imp 20253 95
imp 363 20254
imp 20255 95
imp 20256 95
all 20257
imp 20258 95
imp 20259 95
all 20260
imp 20261 95
imp 10174 10751
imp 20263 95
imp 20264 95
all 20265
imp 20266 95
imp 20262 20267
spec 10795 118 10796
spec 20268 8 20269
mp 20250 20270 1588
= 118 20
= 14261 0
mp 20221 1588 1588
intro 20274
intro 20275
mp 20223 1588 20276
intro 20277
dne 20278
subst 14230 20 9875 20279 14237
= 14261 10749
= 230 10115
imp 20282 95
all 20283
imp 20284 95
+ 10120 133
= 20 20286
imp 20287 95
all 20288
imp 20289 95
imp 20290 95
imp 20285 20291
imp 20292 95
imp 20293 95
imp 10112 20294
imp 20295 95
imp 20296 95
imp 363 20297
imp 20298 95
imp 20299 95
all 20300
imp 20301 95
imp 20302 95
all 20303
imp 20304 95
= 1673 10149
imp 20306 95
all 20307
imp 20308 95
+ 10154 231
= 20 20310
imp 20311 95
all 20312
imp 20313 95
imp 20314 95
imp 20309 20315
imp 20316 95
imp 20317 95
imp 10147 20318
imp 20319 95
imp 20320 95
imp 363 20321
imp 20322 95
imp 20323 95
all 20324
imp 20325 95
imp 20326 95
all 20327
imp 20328 95
imp 10174 1593
imp 20329 20330
= 175 9932
imp 20332 95
all 20333
imp 20334 95
imp 20335 10233
all 20336
all 20337
* 11375 8
s 20339
= 230 20340
imp 20341 95
all 20342
imp 20343 95
* 0 20340
+ 20345 133
= 20 20346
imp 20347 95
all 20348
imp 20349 95
imp 20350 95
imp 20344 20351
imp 20352 95
imp 20353 95
imp 20338 20354
imp 20355 95
imp 20356 95
imp 363 20357
imp 20358 95
imp 20359 95
all 20360
imp 20361 95
imp 20362 95
all 20363
imp 20364 95
= 392 20340
imp 20366 95
all 20367
imp 20368 95
+ 20345 118
= 20 20370
imp 20371 95
all 20372
imp 20373 95
imp 20374 95
imp 20369 20375
imp 20376 95
imp 20377 95
imp 20338 20378
imp 20379 95
imp 20380 95
imp 363 20381
imp 20382 95
imp 20383 95
all 20384
imp 20385 95
imp 20386 95
all 20387
imp 20388 95
imp 20389 110
imp 20365 20390
all 20391
spec 20392 8 1588
spec 20331 0 20393
= 118 645
imp 20395 95
imp 20305 20396
mp 20305 1588 1588
intro 20398
intro 20399
mp 20397 1588 20400
intro 20401
dne 20402
mp 20305 20394 20403
mp 20175 1588 1588
intro 20405
intro 20406
mp 20223 1588 20407
intro 20408
dne 20409
mp 20175 20404 20410
refl 645
law 20412
subst 20281 8 0 20411 20413
subst 20273 9875 20 20280 20414
mp 20395 1588 1588
intro 20416
intro 20417
mp 20397 1588 20418
intro 20419
dne 20420
subst 13523 645 20 20415 20421
mp 20272 1588 20422
intro 20423
gen 20424
mp 20226 20271 20425
intro 20426
dne 20427
mp 40 1588 20428
intro 20429
gen 20430
mp 20127 20220 20431
intro 20432
dne 20433
intro 20434
intro 20435
gen 20436
gen 20437
intro 20438
gen 20439
mp 20079 20121 20440
gen 20441
mp 595 20049 20442
intro 20443
imp 20127 95
= 118 9875
imp 20446 95
imp 20175 20447
imp 20448 95
imp 20449 95
all 20450
imp 20451 95
s 17591
= 10 20453
imp 20454 95
all 20455
imp 20456 95
* 0 20453
+ 20458 8
= 118 20459
imp 20460 95
all 20461
imp 20462 95
imp 20463 95
imp 20457 20464
imp 20465 95
imp 20466 95
all 20467
imp 11501 95
all 20469
imp 20470 95
all 20471
spec 448 8 1588
spec 20472 0 20473
spec 446 118 20474
= 133 10749
imp 20476 95
imp 10174 20477
imp 20478 95
imp 20479 95
all 20480
imp 20481 95
spec 20480 0 1588
= 133 356
imp 20484 95
all 20485
imp 20486 95
imp 20487 95
imp 354 20488
imp 20489 95
= 368 291
imp 20491 95
all 20492
imp 20493 95
imp 20494 95
imp 289 20495
imp 20496 95
= 368 1114
imp 20498 95
all 20499
imp 20500 95
imp 20501 95
imp 1113 20502
imp 20503 95
imp 20497 20504
imp 9790 20505
all 20506
all 20507
= 175 9795
imp 20509 95
all 20510
imp 20511 95
+ 9800 20
= 133 20513
imp 20514 95
all 20515
imp 20516 95
imp 20517 95
imp 20512 20518
imp 20519 95
imp 20520 95
imp 20508 20521
imp 20522 95
imp 20523 95
imp 20490 20524
imp 20525 95
imp 20526 95
all 20527
imp 20528 95
spec 20173 20 1588
= 348 11570
imp 20531 95
all 20532
imp 20533 95
+ 11575 57
= 118 20535
imp 20536 95
all 20537
imp 20538 95
imp 20539 95
imp 20534 20540
imp 20541 95
* 372 133
s 20543
= 510 20544
imp 20545 95
all 20546
imp 20547 95
* 0 20544
+ 20549 508
= 231 20550
imp 20551 95
all 20552
imp 20553 95
imp 20554 95
imp 20548 20555
imp 20556 95
imp 1050 20557
imp 506 20558
all 20559
all 20560
imp 20561 20467
imp 20562 95
imp 20563 95
imp 20542 20564
imp 20565 95
spec 20527 8 1588
mp 20542 1588 1588
= 392 9926
imp 20569 95
all 20570
imp 20571 95
* 11614 231
s 20573
= 1109 20574
imp 20575 95
all 20576
imp 20577 95
* 0 20574
+ 20579 1107
= 368 20580
imp 20581 95
all 20582
imp 20583 95
imp 20584 95
imp 20578 20585
imp 20586 95
imp 12333 20587
imp 20572 20588
* 372 368
s 20590
= 9847 20591
imp 20592 95
all 20593
imp 20594 95
* 0 20591
+ 20596 9845
= 455 20597
imp 20598 95
all 20599
imp 20600 95
imp 20601 95
imp 20595 20602
imp 20603 95
imp 907 20604
imp 11379 20605
all 20606
spec 20607 8 1588
spec 20589 0 20608
= 12563 9751
imp 20610 95
all 20611
imp 20612 95
imp 12583 11661
imp 12855 20614
spec 13074 368 13075
spec 20615 450 20616
mp 506 20617 1588
spec 108 368 1588
mp 20613 20618 20619
mp 9755 20609 20620
mp 1050 20621 1588
intro 20622
intro 20623
gen 20624
gen 20625
mp 20561 1588 20626
mp 20466 20627 1588
intro 20628
mp 20563 20568 20629
intro 20630
mp 20566 20567 20631
intro 20632
mp 20529 20530 20633
intro 20634
mp 20175 1588 20635
* 9759 20
s 20637
= 371 20638
imp 20639 95
all 20640
imp 20641 95
* 0 20638
+ 20643 369
= 118 20644
imp 20645 95
all 20646
imp 20647 95
imp 20648 95
imp 20642 20649
imp 20650 95
= 230 20638
imp 20652 95
all 20653
imp 20654 95
+ 20643 133
= 118 20656
imp 20657 95
all 20658
imp 20659 95
imp 20660 95
imp 20655 20661
imp 20662 95
* 11306 118
s 20664
= 1673 20665
imp 20666 95
all 20667
imp 20668 95
* 0 20665
+ 20670 231
= 133 20671
imp 20672 95
all 20673
imp 20674 95
imp 20675 95
imp 20669 20676
imp 20677 95
= 10 20665
imp 20679 95
all 20680
imp 20681 95
+ 20670 8
= 133 20683
imp 20684 95
all 20685
imp 20686 95
imp 20687 95
imp 20682 20688
imp 20689 95
imp 20690 13523
imp 20678 20691
* 11359 133
s 20693
= 175 20694
imp 20695 95
all 20696
imp 20697 95
* 0 20694
+ 20699 20
= 231 20700
imp 20701 95
all 20702
imp 20703 95
imp 20704 95
imp 20698 20705
imp 20706 95
= 10 20694
imp 20708 95
all 20709
imp 20710 95
+ 20699 8
= 231 20712
imp 20713 95
all 20714
imp 20715 95
imp 20716 95
imp 20711 20717
imp 20718 95
imp 20719 110
imp 20707 20720
all 20721
imp 12333 110
imp 12321 20723
all 20724
all 20725
= 455 320
imp 20727 95
all 20728
imp 20729 95
imp 20730 95
imp 318 20731
imp 20732 95
= 455 332
imp 20734 95
all 20735
imp 20736 95
imp 20737 95
imp 331 20738
imp 20739 95
imp 20740 110
imp 20733 20741
all 20742
all 20743
all 20744
spec 345 20 1588
spec 20745 8 20746
spec 20726 229 20747
spec 20722 118 20748
spec 20692 9875 20749
mp 20663 20750 1588
= 1673 232
imp 20752 95
all 20753
imp 20754 95
= 10113 450
imp 20756 95
all 20757
imp 20758 95
* 450 118
s 20760
= 10 20761
imp 20762 95
all 20763
imp 20764 95
* 0 20761
+ 20766 8
= 133 20767
imp 20768 95
all 20769
imp 20770 95
imp 20771 95
imp 20765 20772
imp 20773 95
= 458 20665
imp 20775 95
all 20776
imp 20777 95
+ 20670 456
= 133 20779
imp 20780 95
all 20781
imp 20782 95
imp 20783 95
imp 20778 20784
imp 20785 95
imp 20774 20786
imp 20759 20787
imp 9755 20558
all 20789
spec 20790 133 1588
spec 20788 0 20791
spec 98 229 1588
mp 20755 20792 20793
mp 20466 20794 1588
mp 20651 20751 20795
mp 20446 20636 20796
intro 20797
mp 20449 20483 20798
intro 20799
mp 20482 1588 20800
intro 20801
gen 20802
mp 20468 20475 20803
intro 20804
dne 20805
intro 20806
mp 490 1588 1588
intro 20808
intro 20809
mp 492 1588 20810
intro 20811
dne 20812
mp 490 20807 20813
intro 20814
mp 474 1588 1588
intro 20816
intro 20817
mp 492 1588 20818
intro 20819
dne 20820
mp 474 20815 20821
intro 20822
mp 493 1588 1588
intro 20824
intro 20825
mp 495 1588 20826
intro 20827
dne 20828
mp 493 20823 20829
intro 20830
mp 495 1588 12223
intro 20832
dne 20833
mp 363 20831 20834
intro 20835
mp 496 20836 1588
mp 20452 1588 20837
intro 20838
gen 20839
mp 498 1588 20840
intro 20841
dne 20842
mp 20445 1588 20843
intro 20844
gen 20845
mp 501 1588 20846
intro 20847
dne 20848
intro 20849
gen 20850
gen 20851
gen 20852
mp 565 20444 20853
intro 20854
imp 307 95
all 20856
+ 851 8
= 20858 20
imp 20859 95
all 20860
imp 20861 95
imp 20862 95
imp 331 20863
imp 20864 95
imp 20865 95
all 20866
imp 20867 95
* 199 8
spec 437 20869 1588
spec 20868 20 20870
imp 339 95
all 20872
imp 20873 95
spec 20872 0 1588
= 20858 231
imp 20876 95
all 20877
imp 20878 95
imp 20879 95
imp 331 20880
imp 20881 95
imp 20882 339
* 777 0
+ 20884 8
= 20885 368
imp 20886 95
all 20887
imp 20888 95
imp 20889 95
imp 11337 20890
imp 20891 95
imp 20892 11346
all 20893
= 300 455
imp 20895 95
all 20896
imp 20897 95
imp 20898 95
imp 289 20899
imp 20900 95
= 455 291
imp 20902 95
all 20903
imp 20904 95
imp 20905 95
imp 289 20906
imp 20907 95
imp 20901 20908
all 20909
all 20910
spec 442 118 1588
spec 20911 20 20912
spec 20894 8 20913
spec 20883 0 20914
mp 307 20915 1588
mp 298 20875 20916
intro 20917
mp 20874 1588 20918
intro 20919
gen 20920
mp 20857 20871 20921
intro 20922
dne 20923
gen 20924
gen 20925
gen 20926
mp 449 20855 20927
intro 20928
mp 289 1588 1588
intro 20930
intro 20931
mp 306 1588 20932
intro 20933
dne 20934
mp 289 1588 20935
mp 304 1588 1588
intro 20937
intro 20938
mp 306 1588 20939
intro 20940
dne 20941
spec 322 0 1588
= 231 0
+ 13808 20
= 20945 45
= 851 319
spec 72 285 1588
spec 20947 0 20948
refl 300
law 20950
subst 20946 299 290 20949 20951
= 0 20945
subst 20953 300 133 1588 20951
subst 20944 300 291 20952 20954
mp 292 20943 20955
intro 20956
mp 324 1588 20957
intro 20958
gen 20959
mp 303 20942 20960
intro 20961
dne 20962
mp 295 20936 20963
intro 20964
intro 20965
gen 20966
gen 20967
gen 20968
gen 20969
mp 443 20929 20970
intro 20971
= 270 174
imp 20973 95
all 20974
imp 20975 95
imp 20976 95
imp 269 20977
imp 20978 95
imp 20979 95
all 20980
imp 20981 95
imp 436 20982
all 20983
= 10 174
imp 20985 95
all 20986
imp 20987 95
+ 17722 8
= 20989 1
imp 20990 95
all 20991
imp 20992 95
imp 20993 95
imp 20988 20994
imp 20995 95
imp 20996 95
all 20997
imp 20998 95
ind 436
+ 64 1
= 21001 1
imp 21002 95
all 21003
imp 21004 95
imp 21005 95
imp 425 21006
imp 21007 95
spec 20997 1 1588
* 199 1
+ 21010 1
= 21011 1
spec 21003 1 1588
* 9 1
+ 21014 1
= 21015 0
mul0 199
law 21017
add0 21010
law 21019
subst 21016 21010 1 21018 21020
mp 21012 21013 21021
intro 21022
mp 21005 18561 21023
intro 21024
mp 21008 21009 21025
intro 21026
mp 20999 21000 21027
+ 240 8
= 21029 252
imp 21030 95
all 21031
imp 21032 95
imp 21033 95
imp 16024 21034
imp 21035 95
imp 21036 95
all 21037
imp 21038 95
mp 430 1588 1588
intro 21040
intro 21041
mp 432 1588 21042
intro 21043
dne 21044
+ 17130 8
= 21046 229
imp 21047 95
all 21048
imp 21049 95
imp 21050 95
imp 16115 21051
imp 21052 95
imp 21053 95
all 21054
imp 21055 95
= 9 252
imp 21057 95
= 11609 229
imp 21059 95
all 21060
imp 21061 95
+ 240 174
= 21063 252
imp 21064 95
all 21065
imp 21066 95
imp 21067 95
imp 21062 21068
imp 21069 95
spec 21054 9 1588
imp 16955 95
= 11615 8
imp 21073 95
all 21074
imp 21075 95
imp 21072 21076
imp 11661 21077
spec 216 9 1588
spec 21078 252 21079
mp 13019 21080 1588
mp 21058 21081 1588
mp 21062 1588 21082
+ 257 9
= 21084 174
spec 21065 0 1588
+ 237 174
= 21087 0
s 270
+ 237 20
s 21090
= 21091 199
refl 21089
law 21093
subst 21092 270 20 1588 21094
addS 257 8
law 21096
subst 21088 21089 174 21095 21097
mp 21085 21086 21098
intro 21099
mp 21067 21083 21100
intro 21101
mp 21070 21071 21102
intro 21103
mp 21056 1588 21104
intro 21105
+ 240 1
= 21107 252
imp 21108 95
all 21109
imp 21110 95
imp 21111 95
imp 13924 21112
imp 21113 95
spec 21054 1 1588
spec 425 118 1588
mp 13924 1588 21116
* 252 199
+ 21118 1
= 21119 174
spec 21109 199 1588
* 229 9
+ 21122 1
= 21123 0
+ 257 252
+ 237 229
= 21126 0
+ 70 0
+ 70 174
= 21128 21129
= 0 229
subst 18639 9 252 1588 18868
refl 252
law 21133
subst 21131 252 9 21132 21134
+ 64 9
refl 21136
law 21137
subst 21130 9 252 21135 21138
subst 21127 21084 174 21098 21139
mulS 252 0
law 21141
add0 21118
law 21143
subst 21124 21118 21125 21142 21144
subst 21124 21125 174 21140 21145
mp 21120 21121 21146
intro 21147
mp 21111 21117 21148
intro 21149
mp 21114 21115 21150
intro 21151
mp 21056 1588 21152
intro 21153
mp 21058 21106 21154
intro 21155
dne 21156
mp 21056 1588 21157
intro 21158
gen 21159
mp 429 21045 21160
intro 21161
dne 21162
intro 21163
mp 269 1588 1588
intro 21165
intro 21166
mp 432 1588 21167
intro 21168
dne 21169
mp 269 21164 21170
mp 21039 1588 21171
intro 21172
gen 21173
mp 435 1588 21174
intro 21175
dne 21176
intro 21177
gen 21178
mp 20984 21028 21179
gen 21180
mp 438 20972 21181
intro 21182
imp 103 425
spec 181 1 1588
spec 21184 0 21185
mp 103 21186 16006
gen 21187
mp 426 21183 21188
intro 21189
= 8 57
= 20 57
= 230 11570
imp 21193 95
all 21194
imp 21195 95
+ 11575 133
= 118 21197
imp 21198 95
all 21199
imp 21200 95
imp 21201 95
imp 21196 21202
imp 21203 95
= 118 0
imp 11583 21205
imp 21204 21206
= 175 11532
imp 21208 95
all 21209
imp 21210 95
+ 11537 20
= 133 21212
imp 21213 95
all 21214
imp 21215 95
imp 21216 95
imp 21211 21217
imp 21218 95
= 10 11532
imp 21220 95
all 21221
imp 21222 95
+ 11537 8
= 133 21224
imp 21225 95
all 21226
imp 21227 95
imp 21228 95
imp 21223 21229
imp 21230 95
imp 21231 110
imp 21219 21232
all 21233
= 368 320
imp 21235 95
all 21236
imp 21237 95
imp 21238 95
imp 318 21239
imp 21240 95
= 368 332
imp 21242 95
all 21243
imp 21244 95
imp 21245 95
imp 331 21246
imp 21247 95
imp 21248 110
imp 21241 21249
all 21250
all 21251
all 21252
spec 345 8 1588
spec 21253 0 21254
spec 343 1 21255
spec 21234 20 21256
spec 21207 57 21257
mp 404 21258 1588
mp 363 21259 1588
intro 21260
mp 404 1588 1588
intro 21262
intro 21263
mp 406 1588 21264
intro 21265
dne 21266
mp 404 21261 21267
intro 21268
mp 391 1588 1588
intro 21270
intro 21271
mp 406 1588 21272
intro 21273
dne 21274
mp 391 21269 21275
intro 21276
mp 407 1588 1588
intro 21278
intro 21279
mp 409 1588 21280
intro 21281
dne 21282
mp 407 21277 21283
intro 21284
mp 409 1588 12223
intro 21286
dne 21287
mp 363 21285 21288
intro 21289
mp 410 21290 1588
mp 21192 1588 21291
intro 21292
gen 21293
mp 412 1588 21294
intro 21295
dne 21296
mp 21191 1588 21297
intro 21298
gen 21299
mp 415 1588 21300
intro 21301
dne 21302
intro 21303
gen 21304
gen 21305
mp 420 21190 21306
intro 21307
+ 851 20
= 21309 231
imp 21310 95
all 21311
imp 21312 95
imp 21313 95
imp 318 21314
imp 21315 95
+ 13977 118
= 21317 368
imp 21318 95
all 21319
imp 21320 95
imp 21321 95
imp 13789 21322
imp 21323 95
= 10 13131
imp 21325 95
all 21326
imp 21327 95
+ 13977 8
= 21329 368
imp 21330 95
all 21331
imp 21332 95
imp 21333 95
imp 21328 21334
imp 21335 95
imp 21336 1593
imp 21324 21337
+ 13989 20
= 21339 455
imp 21340 95
all 21341
imp 21342 95
imp 21343 95
imp 13170 21344
imp 21345 95
= 10 13166
imp 21347 95
all 21348
imp 21349 95
+ 13989 8
= 21351 455
imp 21352 95
all 21353
imp 21354 95
imp 21355 95
imp 21350 21356
imp 21357 95
imp 21358 110
imp 21346 21359
all 21360
= 258 507
imp 21362 95
all 21363
imp 21364 95
imp 21365 95
imp 256 21366
imp 21367 95
= 270 507
imp 21369 95
all 21370
imp 21371 95
imp 21372 95
imp 269 21373
imp 21374 95
imp 21375 110
imp 21368 21376
all 21377
all 21378
spec 282 133 1588
spec 21379 284 21380
spec 21361 8 21381
spec 21338 0 21382
+ 13136 8
= 368 21384
imp 21385 95
all 21386
imp 21387 95
imp 21388 95
imp 21328 21389
imp 21390 95
imp 21391 21336
+ 14011 8
= 21393 455
imp 21394 95
all 21395
imp 21396 95
imp 21397 95
imp 898 21398
imp 21399 95
imp 907 21400
all 21401
= 507 291
imp 21403 95
all 21404
imp 21405 95
imp 21406 95
imp 289 21407
imp 21408 95
= 300 507
imp 21410 95
all 21411
imp 21412 95
imp 21413 95
imp 289 21414
imp 21415 95
imp 21409 21416
all 21417
all 21418
spec 311 133 1588
spec 21419 118 21420
spec 21402 20 21421
spec 21392 8 21422
mp 327 21423 1588
mp 21316 21383 21424
spec 21392 0 21422
mp 339 21426 1588
mp 20882 21425 21427
intro 21428
intro 21429
gen 21430
gen 21431
gen 21432
gen 21433
gen 21434
mp 346 21308 21435
intro 21436
mp 297 1588 20932
intro 21438
dne 21439
mp 289 1588 21440
spec 21311 0 1588
= 20945 0
subst 21443 291 133 13726 20952
mp 301 21442 21444
intro 21445
mp 21313 1588 21446
intro 21447
gen 21448
mp 294 13716 21449
intro 21450
dne 21451
mp 304 21441 21452
intro 21453
intro 21454
gen 21455
gen 21456
gen 21457
gen 21458
mp 312 21437 21459
intro 21460
imp 242 95
all 21462
= 238 21090
= 14363 10072
= 133 118
imp 21465 21466
= 10029 16
= 231 8
imp 21468 21469
all 21470
spec 49 118 1588
spec 21471 20 21472
spec 21467 237 21473
+ 17591 133
= 21475 0
= 368 0
+ 17130 118
+ 17591 118
= 21478 21479
imp 719 1593
imp 127 21481
spec 220 8 1588
spec 21482 0 21483
= 392 232
imp 21485 95
all 21486
imp 21487 95
= 230 450
imp 21489 95
all 21490
imp 21491 95
+ 527 118
= 21493 368
+ 17130 133
= 21495 368
imp 21496 210
imp 21494 21497
imp 21492 21498
= 1673 9751
imp 21500 95
all 21501
imp 21502 95
+ 9794 133
= 21504 455
* 450 0
+ 21506 231
= 21507 455
imp 21508 210
imp 21505 21509
imp 21503 21510
all 21511
= 10113 9926
imp 21513 95
all 21514
imp 21515 95
+ 10114 231
= 21517 507
* 9751 0
+ 21519 20
= 21520 507
imp 21521 210
imp 21518 21522
imp 21516 21523
all 21524
all 21525
= 230 11375
imp 21527 95
all 21528
imp 21529 95
+ 10148 118
= 21531 1026
* 9926 0
+ 21533 20
= 21534 1026
imp 21535 210
imp 21532 21536
imp 21530 21537
all 21538
all 21539
all 21540
= 238 9844
= 241 9844
imp 21543 210
imp 21542 21544
imp 236 21545
all 21546
all 21547
all 21548
all 21549
spec 250 231 1588
spec 21550 133 21551
spec 21541 20 21552
spec 21526 118 21553
spec 21512 0 21554
spec 21499 8 21555
mp 21488 21556 1588
mp 242 21557 1588
mp 239 21558 1588
mp 114 21484 21559
= 1673 450
imp 21561 95
all 21562
imp 21563 95
= 21475 368
= 21478 368
imp 21566 719
imp 21565 21567
imp 21564 21568
= 10113 9751
imp 21570 95
all 21571
imp 21572 95
+ 9794 231
= 21574 455
+ 21506 133
= 21576 455
imp 21577 210
imp 21575 21578
imp 21573 21579
all 21580
= 11970 9926
imp 21582 95
all 21583
imp 21584 95
+ 10114 368
= 21586 507
imp 21587 21522
imp 21585 21588
all 21589
all 21590
spec 21541 118 21552
spec 21591 20 21592
spec 21581 8 21593
spec 21569 0 21594
mp 236 21595 1588
mp 239 21596 1588
mp 242 21597 1588
mp 210 21560 21598
subst 9980 8 0 21599 9982
subst 9688 0 8 21600 9708
refl 21090
law 21602
subst 21480 8 0 21601 21603
= 0 21493
refl 241
law 21606
subst 21605 241 231 1588 21607
subst 21477 241 21090 21604 21608
subst 21476 231 21090 21609 1588
mp 21464 21474 21610
mp 20272 1588 21611
intro 21612
gen 21613
mp 21463 1588 21614
intro 21615
dne 21616
mp 40 1588 21617
intro 21618
gen 21619
mp 261 1588 21620
intro 21621
dne 21622
intro 21623
mp 274 1588 1588
intro 21625
intro 21626
mp 276 1588 21627
intro 21628
dne 21629
mp 274 21624 21630
intro 21631
mp 276 1588 21167
intro 21633
dne 21634
mp 269 21632 21635
intro 21636
mp 277 21637 1588
intro 21638
mp 262 1588 1588
intro 21640
intro 21641
mp 264 1588 21642
intro 21643
dne 21644
mp 262 21639 21645
intro 21646
mp 256 1588 1588
intro 21648
intro 21649
mp 264 1588 21650
intro 21651
dne 21652
mp 256 21647 21653
intro 21654
mp 265 21655 1588
intro 21656
intro 21657
gen 21658
gen 21659
gen 21660
gen 21661
mp 283 21461 21662
intro 21663
s 21475
+ 21665 0
= 21666 21475
imp 21667 95
all 21668
imp 21669 95
spec 187 238 1588
+ 21493 0
= 21672 21475
imp 21673 95
all 21674
imp 21675 95
= 21666 21493
imp 21677 95
all 21678
imp 21679 95
+ 20760 231
s 21681
+ 21682 0
* 450 20
+ 21684 133
= 21683 21685
imp 21686 95
all 21687
imp 21688 95
+ 21685 0
= 21690 8
imp 21691 95
all 21692
imp 21693 95
= 21683 8
imp 21695 95
all 21696
imp 21697 95
imp 21694 21698
imp 21689 21699
* 9751 133
+ 21701 368
s 21702
+ 21703 0
= 21704 20
imp 21705 95
all 21706
imp 21707 95
= 21704 8
imp 21709 95
all 21710
imp 21711 95
imp 114 21712
imp 21708 21713
all 21714
s 238
spec 131 21716 1588
spec 21715 241 21717
spec 21700 238 21718
+ 17591 232
+ 21720 0
= 21721 21493
imp 21722 95
all 21723
imp 21724 95
= 21666 21720
imp 21726 95
all 21727
imp 21728 95
+ 20760 450
= 21683 21730
imp 21731 95
all 21732
imp 21733 95
+ 21730 0
= 21735 8
imp 21736 95
all 21737
imp 21738 95
imp 21739 21698
imp 21734 21740
spec 21715 21126 21717
spec 21741 241 21742
+ 17591 229
+ 21744 0
= 21745 21720
imp 21746 95
all 21747
imp 21748 95
= 21666 21744
imp 21750 95
all 21751
imp 21752 95
+ 20760 232
= 21683 21754
imp 21755 95
all 21756
imp 21757 95
+ 21754 0
= 21759 8
imp 21760 95
all 21761
imp 21762 95
imp 21763 21698
imp 21758 21764
+ 237 252
spec 21715 21766 21717
spec 21765 21126 21767
= 21716 21766
= 21665 0
imp 21770 21698
spec 116 21716 1588
spec 21771 21766 21772
= 0 21744
addS 237 118
law 21775
refl 21766
law 21777
subst 21774 21766 21716 21776 21778
mp 21769 21773 21779
mp 21753 21768 21780
+ 17591 0
= 21782 17591
imp 21783 95
all 21784
imp 21785 95
+ 20760 0
= 21787 20760
imp 21788 95
all 21789
imp 21790 95
= 1673 8
imp 21792 95
all 21793
imp 21794 95
+ 20760 8
= 21759 21796
imp 21797 95
all 21798
imp 21799 95
imp 21795 21800
imp 21791 21801
+ 21701 0
= 21803 21701
imp 21804 95
all 21805
imp 21806 95
+ 21701 20
+ 21808 0
+ 21701 8
= 21809 21810
imp 21811 95
all 21812
imp 21813 95
imp 114 21814
imp 21807 21815
all 21816
+ 12084 0
= 21818 118
imp 21819 95
all 21820
imp 21821 95
+ 12084 20
+ 21823 0
= 21824 141
imp 21825 95
all 21826
imp 21827 95
imp 114 21828
imp 21822 21829
all 21830
all 21831
spec 150 237 1588
spec 21832 237 21833
spec 21817 252 21834
spec 21802 229 21835
spec 98 237 1588
mp 21786 21836 21837
mp 236 21838 1588
mp 21749 21781 21839
mp 21729 21743 21840
+ 527 0
= 21842 21493
imp 21843 95
all 21844
imp 21845 95
= 21721 527
imp 21847 95
all 21848
imp 21849 95
= 21735 21684
imp 21851 95
all 21852
imp 21853 95
+ 21684 0
= 21855 8
imp 21856 95
all 21857
imp 21858 95
imp 21859 21739
imp 21854 21860
+ 21701 9751
+ 21862 0
= 21863 20
imp 21864 95
all 21865
imp 21866 95
= 21863 8
imp 21868 95
all 21869
imp 21870 95
imp 114 21871
imp 21867 21872
all 21873
spec 131 21126 1588
spec 21874 240 21875
spec 21861 241 21876
* 232 174
+ 21878 0
= 21879 527
imp 21880 95
all 21881
imp 21882 95
= 21721 21878
imp 21884 95
all 21885
imp 21886 95
* 450 252
= 21735 21888
imp 21889 95
all 21890
imp 21891 95
+ 21888 0
= 21893 8
imp 21894 95
all 21895
imp 21896 95
imp 21897 21739
imp 21892 21898
spec 21874 21122 21875
spec 21899 240 21900
= 21126 21122
= 21720 0
imp 21903 21739
spec 116 21126 1588
spec 21904 21122 21905
= 0 21878
mulS 229 8
law 21908
refl 21122
law 21910
subst 21907 21122 21126 21909 21911
mp 21902 21906 21912
mp 21887 21901 21913
= 21893 9794
imp 21915 95
all 21916
imp 21917 95
imp 11661 21918
imp 20759 21919
= 11970 9751
imp 21921 95
all 21922
imp 21923 95
* 9751 20
+ 21925 0
= 21926 10114
imp 21927 95
all 21928
imp 21929 95
imp 114 21930
imp 21924 21931
all 21932
= 11983 118
imp 21934 95
all 21935
imp 21936 95
* 9926 20
+ 21938 0
= 21939 154
imp 21940 95
all 21941
imp 21942 95
imp 114 21943
imp 21937 21944
all 21945
all 21946
spec 163 229 1588
spec 21947 229 21948
spec 21933 9 21949
spec 21920 0 21950
mp 20755 21951 20793
mp 192 21952 1588
mp 21883 21914 21953
mp 21850 21877 21954
= 241 241
spec 21844 20 1588
mp 21956 21957 21607
intro 21958
mp 21846 21955 21959
mp 21725 21841 21960
mp 21680 21719 21961
= 241 238
= 21493 0
imp 21964 21694
spec 116 241 1588
spec 21965 238 21966
= 0 21475
refl 238
law 21969
subst 21968 238 231 1588 21970
subst 21964 231 238 21971 1588
mp 21963 21967 21972
mp 21676 21962 21973
mp 21670 21671 21974
intro 21975
imp 210 95
spec 227 0 1588
spec 226 8 21978
mp 21977 21979 1588
mp 192 21976 21980
intro 21981
dne 21982
intro 21983
intro 21984
intro 21985
gen 21986
gen 21987
gen 21988
gen 21989
gen 21990
gen 21991
mp 251 21664 21992
intro 21993
imp 9688 95
spec 215 8 16237
imp 727 719
spec 212 8 1588
spec 21997 0 21998
mp 206 21999 1588
mp 210 21996 22000
spec 1594 0 1595
subst 9688 0 8 1588 9708
mp 110 22002 22003
mp 114 1588 22004
intro 22005
mp 21995 22001 22006
intro 22007
gen 22008
gen 22009
mp 228 21994 22010
intro 22011
spec 13074 0 13075
spec 16000 8 22013
spec 11903 0 11904
mp 114 22015 1588
mp 193 22016 1588
mp 192 22014 22017
mp 210 22018 1588
mp 13056 13057 22019
intro 22020
dne 22021
intro 22022
intro 22023
gen 22024
gen 22025
mp 221 22012 22026
intro 22027
mp 198 18499 1588
= 230 118
imp 22030 95
all 22031
imp 22032 95
spec 22031 0 1588
+ 229 8
= 22035 0
= 0 139
refl 141
law 22038
subst 22037 141 20 1588 22039
subst 14230 20 141 22040 14237
= 22035 134
+ 57 10072
+ 118 199
+ 133 9
= 0 22045
= 22045 0
+ 133 14575
= 22048 0
+ 57 11016
= 22050 421
spec 14806 0 14807
refl 10995
law 22053
subst 22051 119 10072 22052 22054
+ 133 421
+ 57 134
= 22056 22057
spec 14818 57 14819
spec 22058 0 22059
subst 22049 10995 22043 22055 22060
= 22045 134
refl 22044
law 22063
subst 22062 199 421 17002 22064
subst 22047 10994 22043 22061 22065
subst 22046 22044 22043 22066 22064
+ 10024 0
+ 10992 8
= 22069 0
+ 10992 0
= 22071 22057
spec 16405 118 16406
spec 22072 0 22073
subst 22070 10995 22043 22055 22074
= 22035 16
refl 392
law 22077
subst 22076 252 10024 15399 22078
subst 22036 22068 22043 22075 22079
subst 22036 22043 22044 22067 22080
subst 22042 199 8 17738 22081
subst 22036 141 20 22041 22082
mp 15995 22034 22083
intro 22084
mp 22033 1588 22085
intro 22086
gen 22087
mp 202 22029 22088
intro 22089
dne 22090
mp 15998 1588 22091
intro 22092
= 118 119
subst 22094 1 0 18506 10715
subst 21205 28 8 1588 22095
mp 40 1588 22096
intro 22097
dne 22098
mp 15998 1588 22099
intro 22100
mp 198 22093 22101
intro 22102
dne 22103
mp 15998 1588 22104
intro 22105
gen 22106
mp 113 1588 22107
intro 22108
dne 22109
intro 22110
intro 22111
gen 22112
gen 22113
mp 217 22028 22114
intro 22115
imp 192 95
= 11 174
imp 22118 95
all 22119
imp 22120 95
imp 22117 22121
all 22122
imp 212 22123
all 22124
imp 103 95
imp 22126 18534
all 22127
ind 212
mp 103 1588 16006
intro 22130
dne 22131
intro 22132
gen 22133
mp 22128 22129 22134
= 28 252
imp 22136 95
all 22137
imp 22138 95
spec 181 0 1588
spec 180 20 22140
imp 18596 764
spec 22142 0 1588
= 230 9
imp 22144 95
all 22145
imp 22146 95
imp 940 22147
spec 181 20 1588
spec 22148 0 22149
mp 127 22150 1588
subst 13071 199 8 17738 22151
mp 15998 1588 22152
intro 22153
mp 727 22143 22154
mp 719 22141 22155
subst 18592 199 8 17738 22156
mp 22139 1588 22157
intro 22158
gen 22159
mp 202 22029 22160
intro 22161
dne 22162
mp 22121 1588 22163
intro 22164
spec 103 9 1588
subst 18517 1 0 18506 22166
mp 22121 1588 22167
intro 22168
mp 198 22165 22169
intro 22170
dne 22171
intro 22172
gen 22173
intro 22174
gen 22175
mp 22125 22135 22176
mp 213 22116 22177
intro 22178
= 199 1
imp 22180 95
= 9 199
imp 22182 95
all 22183
imp 22184 95
imp 22181 22185
imp 204 22186
all 22187
= 1 1
imp 22189 95
= 1 199
imp 22191 95
all 22192
imp 22193 95
imp 22190 22194
ind 204
mp 22189 1588 2072
intro 22197
dne 22198
intro 22199
mp 22195 22196 22200
= 199 199
spec 22183 0 1588
refl 199
law 22204
mp 22202 22203 22205
intro 22206
intro 22207
intro 22208
gen 22209
mp 22188 22201 22210
mp 205 22179 22211
intro 22212
mp 192 22014 1588
spec 116 0 1588
spec 115 8 22215
subst 9980 8 0 1588 9982
mp 9688 22216 22217
mp 210 22214 22218
mp 13056 13057 22219
intro 22220
intro 22221
gen 22222
gen 22223
mp 196 22213 22224
intro 22225
nz 0
law 22227
+ 8 199
= 22229 16960
+ 0 9
= 22231 2
= 9 1
imp 22232 22233
+ 0 174
= 22235 16
= 174 8
imp 22236 22237
all 22238
spec 49 199 1588
spec 22239 1 22240
spec 22234 8 22241
+ 20 9
= 22243 0
= 0 10079
refl 16960
law 22246
subst 22245 16960 8 16964 22247
subst 16940 8 16960 22248 1588
+ 20 14575
= 22250 0
+ 20 421
= 22252 16949
spec 14659 57 14660
spec 22253 0 22254
subst 22251 15855 16937 16947 22255
= 22243 28
refl 22229
law 22258
subst 22257 199 421 17002 22259
subst 22244 15854 16937 22256 22260
subst 22244 16937 10 16979 22261
subst 22244 10 16960 22249 22262
mp 22230 22242 22263
mp 22180 22228 22264
mp 95 1588 22265
intro 22266
gen 22267
mp 185 1588 22268
intro 22269
dne 22270
intro 22271
gen 22272
mp 188 22226 22273
intro 22274
spec 18878 0 1588
+ 252 8
= 22277 199
= 0 141
refl 28
law 22280
subst 22279 28 8 1588 22281
subst 9980 8 28 22282 9982
= 22277 0
+ 57 45
s 28
s 141
= 0 22287
= 22287 0
+ 45 57
+ 19701 57
= 22291 0
+ 0 5303
spec 15856 20 15858
+ 0 10071
+ 8 10076
= 22296 11
refl 22295
law 22298
subst 22297 10071 5303 10075 22299
+ 19701 0
= 22301 14657
spec 25 20 14359
spec 22302 57 22303
subst 22292 22295 22293 22300 22304
subst 22292 22293 22285 22294 22305
s 45
= 0 22291
+ 45 1
s 22309
+ 19701 1
s 22311
= 22312 199
add0 45
law 22314
refl 22310
law 22316
subst 22313 22309 45 22315 22317
addS 45 1
law 22319
subst 22292 22310 22307 22318 22320
refl 22290
law 22322
subst 22308 22290 22307 22321 22323
= 22287 199
refl 22286
law 22326
subst 22325 28 45 19953 22327
subst 22289 22307 22290 22324 22328
subst 22289 22290 22285 22306 22329
subst 22288 22286 22285 22330 22327
+ 10024 8
= 22332 0
+ 57 141
= 22334 421
refl 16949
law 22336
subst 22335 28 45 19953 22337
= 22068 10995
spec 16405 20 16406
spec 22339 0 22340
subst 22333 16949 22285 22338 22341
= 22277 16
refl 175
law 22344
subst 22343 174 5303 10095 22345
subst 22284 16948 22285 22342 22346
subst 22284 22285 22286 22331 22347
subst 22278 28 8 22283 22348
mp 176 22276 22349
intro 22350
mp 18880 1588 22351
intro 22352
gen 22353
mp 113 1588 22354
intro 22355
dne 22356
intro 22357
gen 22358
gen 22359
mp 182 22275 22360
intro 22361
spec 136 0 1588
+ 119 8
= 22364 21
= 11017 119
= 11016 118
imp 22366 22367
= 12489 11
= 12488 8
imp 22369 22370
all 22371
spec 43 119 1588
spec 22372 20 22373
spec 22368 8 22374
+ 11016 20
= 22376 0
+ 139 8
= 0 22378
= 22378 0
+ 10955 8
= 22381 0
+ 8 10072
spec 35 118 14675
+ 20 11016
= 22385 28
refl 14657
law 22387
subst 22386 119 10072 22052 22388
+ 10955 0
= 22390 19713
spec 14316 118 14317
spec 22391 0 22392
subst 22382 14657 22383 22389 22393
subst 22382 22383 19702 22384 22394
= 22378 16
refl 165
law 22397
subst 22396 141 19701 19731 22398
subst 22380 22301 19702 22395 22399
subst 22379 165 19702 22400 22398
+ 10072 8
+ 8 133
+ 22403 20
= 22404 0
+ 22403 0
= 22406 10998
spec 25 118 14359
spec 22407 8 22408
subst 22405 19728 19702 19734 22409
= 22376 45
refl 22364
law 22412
subst 22411 119 10072 22052 22413
subst 22377 22402 19702 22410 22414
subst 22377 19702 165 22401 22415
subst 22377 165 21 1588 22416
mp 22365 22375 22417
mp 120 22363 22418
intro 22419
mp 138 1588 22420
intro 22421
gen 22422
mp 168 1588 22423
intro 22424
dne 22425
intro 22426
gen 22427
gen 22428
gen 22429
mp 173 22362 22430
intro 22431
+ 1145 0
= 22433 152
imp 22434 95
all 22435
imp 22436 95
+ 1192 0
= 22438 1145
imp 22439 95
all 22440
imp 22441 95
+ 15026 10880
+ 1145 22443
= 22444 152
spec 22440 22443 1588
+ 10018 70
+ 1192 22447
= 22448 554
= 0 14199
refl 856
law 22451
subst 22450 856 133 1588 22452
subst 13723 133 856 22453 13725
* 14199 8
+ 10018 22455
+ 1192 22456
* 14199 0
= 22457 22458
= 0 11016
refl 119
law 22461
subst 22460 119 20 1588 22462
subst 14230 20 119 22463 14237
= 22457 0
+ 15026 1076
+ 9875 22466
+ 70 22467
* 856 119
* 14199 11016
= 0 22470
= 22470 0
+ 8 231
* 22473 10072
+ 20 368
* 22475 22403
= 22476 0
+ 70 15026
+ 9875 1076
+ 22478 22479
+ 6559 10018
+ 369 11269
+ 22481 22482
= 22483 0
+ 15026 22479
+ 70 22485
+ 10018 22482
+ 6559 22487
= 22488 15066
+ 10018 14286
+ 369 16390
= 22490 22491
spec 17410 9875 17411
spec 22492 1076 22493
refl 22486
law 22495
subst 22489 22485 22467 22494 22496
+ 22481 0
+ 6559 16390
= 22498 22499
spec 15176 15026 15177
spec 22500 22479 22501
subst 22484 22486 22468 22497 22502
* 8 10072
* 231 10072
+ 22504 22505
* 20 22403
* 368 22403
+ 22507 22508
= 22509 0
+ 22478 22505
+ 22481 22508
= 22512 22498
= 22508 0
+ 10041 1145
+ 10059 1192
= 22516 0
+ 9875 1145
+ 369 1192
= 22519 14286
spec 14888 118 14889
refl 22518
law 22522
subst 22520 1145 1076 22521 22523
+ 0 1192
= 22516 22525
refl 22515
law 22527
subst 22526 10041 9875 14890 22528
subst 22517 22518 22479 22524 22529
* 455 11
* 455 8
+ 22532 17554
= 22531 22533
all 22534
spec 80 231 1588
spec 22535 0 22536
spec 10062 118 22537
subst 22514 22515 22479 22530 22538
refl 22511
law 22540
subst 22513 22505 22479 22539 22541
+ 0 22508
= 22509 22543
= 22507 0
+ 65 15026
+ 75 10018
= 22547 17247
refl 22546
law 22549
subst 22548 65 70 6582 22550
spec 14428 0 14429
spec 78 118 22552
subst 22545 22546 22478 22551 22553
refl 22506
law 22555
subst 22544 22504 22478 22554 22556
subst 22510 22511 22480 22542 22557
* 22475 0
+ 76 10060
= 22559 22560
* 141 0
+ 693 65
= 22562 22563
all 22564
spec 86 8 1588
spec 22565 231 22566
spec 22561 10072 22567
subst 22477 22506 22480 22558 22568
subst 22477 22480 22468 22503 22569
* 22473 119
* 22475 11016
= 22572 22559
refl 22571
law 22574
subst 22573 119 10072 22052 22575
* 0 11016
= 22470 22577
spec 14520 8 14521
refl 22469
law 22580
subst 22578 856 22473 22579 22581
subst 22472 22571 22474 22576 22582
subst 22472 22474 22468 22570 22583
subst 22471 22469 22468 22584 22581
+ 9875 15026
+ 70 22586
+ 1076 22587
+ 369 10018
+ 6559 22589
+ 11269 22590
= 22591 0
+ 1076 22586
+ 70 22593
+ 11269 22589
+ 6559 22595
= 22596 15066
= 22595 0
+ 1076 15026
+ 9875 22599
+ 11269 10018
+ 369 22601
= 22602 14286
+ 11269 0
+ 0 11269
= 22604 22605
spec 18 1076 1588
spec 22606 15026 22607
refl 22600
law 22609
subst 22603 22599 22466 22608 22610
+ 11269 14286
+ 369 22604
= 22612 22613
+ 11303 11
+ 11303 0
+ 8 22616
= 22615 22617
all 22618
spec 37 1076 1588
spec 22619 9875 22620
spec 22614 15026 22621
subst 22598 22600 22467 22611 22622
refl 22594
law 22624
subst 22597 22593 22467 22623 22625
+ 11269 15066
+ 6559 22604
= 22627 22628
spec 22619 70 22620
spec 22629 22586 22630
subst 22592 22594 22468 22626 22631
* 856 0
+ 15026 22633
+ 1076 22634
+ 11269 22456
= 22636 22604
= 22456 0
+ 70 9875
+ 15026 22639
+ 6559 369
+ 10018 22641
= 22642 0
+ 15026 9875
+ 70 22644
+ 10018 369
+ 6559 22646
= 22647 15066
spec 17248 9875 17249
refl 22645
law 22650
subst 22648 22644 22586 22649 22651
+ 10018 15066
= 22653 22499
spec 17410 70 17411
spec 22654 9875 22655
subst 22643 22645 22587 22652 22656
= 22456 16390
= 22455 0
* 22473 0
* 22475 8
= 22661 0
+ 65 10041
+ 75 10059
= 22664 0
+ 70 10041
+ 6559 10059
= 22667 15066
refl 22666
law 22669
subst 22668 10041 9875 14890 22670
= 22664 14894
refl 22663
law 22673
subst 22672 65 70 6582 22674
subst 22665 22666 22639 22671 22675
spec 22561 0 22567
subst 22662 22663 22639 22676 22677
= 22455 70
refl 22633
law 22680
subst 22679 856 22473 22579 22681
subst 22659 22660 22639 22678 22682
refl 22634
law 22684
subst 22658 22633 22639 22683 22685
subst 22638 22640 22587 22657 22686
refl 22635
law 22688
subst 22637 22634 22587 22687 22689
+ 0 22456
= 22457 22691
+ 1145 22634
refl 22693
law 22694
subst 22692 1145 1076 22521 22695
subst 22465 22635 22588 22690 22696
subst 22465 22588 22468 22632 22697
subst 22465 22468 22469 22585 22698
subst 22459 119 20 22464 22699
subst 22449 856 133 22454 22700
mp 22445 22446 22701
intro 22702
mp 22442 1588 22703
intro 22704
gen 22705
mp 122 1588 22706
intro 22707
dne 22708
mp 22437 1588 22709
intro 22710
gen 22711
mp 137 1588 22712
intro 22713
dne 22714
intro 22715
intro 22716
gen 22717
gen 22718
gen 22719
gen 22720
mp 164 22432 22721
intro 22722
+ 10952 0
= 22724 139
imp 22725 95
all 22726
imp 22727 95
+ 1148 0
= 22729 10952
imp 22730 95
all 22731
imp 22732 95
+ 10952 11
= 22734 139
spec 22731 11 1588
+ 1148 21
= 22737 10072
+ 14199 0
= 22737 22739
= 22737 0
+ 8 10989
+ 0 22742
+ 856 119
+ 14199 11016
= 0 22745
= 22745 0
+ 22473 10072
+ 22475 22403
= 22749 0
+ 0 10989
+ 8 22751
spec 35 10989 14675
+ 231 10072
+ 8 22754
+ 368 22403
+ 20 22756
= 22757 28
= 22756 0
+ 0 10952
+ 8 1148
= 22761 11
spec 14520 118 14521
refl 22760
law 22764
subst 22762 10952 10989 22763 22765
+ 455 11
+ 8 12563
= 22767 22768
all 22769
spec 37 231 1588
spec 22770 0 22771
spec 10976 118 22772
subst 22759 22760 22751 22766 22773
refl 22755
law 22775
subst 22758 22754 22751 22774 22776
+ 22475 0
+ 20 10974
= 22778 22779
spec 14316 231 14317
spec 22780 10072 22781
subst 22750 22755 22752 22777 22782
subst 22750 22752 22743 22753 22783
+ 22473 119
+ 22475 11016
= 22786 22778
refl 22785
law 22788
subst 22787 119 10072 22052 22789
+ 0 11016
= 22745 22791
refl 22744
law 22793
subst 22792 856 22473 22579 22794
subst 22747 22785 22748 22790 22795
subst 22747 22748 22743 22784 22796
subst 22746 22744 22743 22797 22794
+ 10989 16
+ 133 368
+ 22800 14369
= 22801 0
+ 0 22473
+ 118 22803
+ 8 22475
+ 133 22805
= 22806 0
+ 118 22473
+ 0 22808
+ 133 22475
+ 8 22810
= 22811 11
spec 19714 231 19715
refl 22809
law 22814
subst 22812 22808 22742 22813 22815
spec 10999 22473 14826
subst 22807 22809 22743 22816 22817
+ 231 16
+ 118 22819
+ 368 14369
+ 133 22821
= 22822 134
= 22821 0
+ 0 856
+ 8 14199
= 22826 11
refl 22825
law 22828
subst 22827 856 22473 22579 22829
spec 10976 8 22772
subst 22824 22825 22803 22830 22831
refl 22820
law 22833
subst 22823 22819 22803 22832 22834
+ 22800 0
+ 133 10974
= 22836 22837
spec 19745 231 19746
spec 22838 16 22839
subst 22802 22820 22804 22835 22840
subst 22802 22804 22743 22818 22841
+ 10989 11
+ 22800 21
= 22844 22836
refl 22843
law 22846
subst 22845 11 16 14617 22847
= 22737 19777
refl 22734
law 22850
subst 22849 10952 10989 22763 22851
subst 22741 22843 22799 22848 22852
subst 22741 22799 22743 22842 22853
subst 22741 22743 22744 22798 22854
subst 22740 119 20 22464 22855
subst 22738 856 133 22454 22856
mp 22735 22736 22857
intro 22858
mp 22733 1588 22859
intro 22860
gen 22861
mp 122 1588 22862
intro 22863
dne 22864
mp 22728 1588 22865
intro 22866
gen 22867
mp 137 1588 22868
intro 22869
dne 22870
intro 22871
intro 22872
gen 22873
gen 22874
gen 22875
gen 22876
mp 151 22723 22877
intro 22878
= 10997 20
spec 18790 11 1588
+ 231 21
= 22882 0
= 22882 16
= 0 12488
subst 22885 11016 118 1588 12632
refl 118
law 22887
subst 16193 118 11016 22886 22888
+ 0 22403
+ 12488 8
= 0 22891
= 22891 0
+ 12820 8
= 22894 0
+ 8 14363
spec 35 133 14675
+ 20 856
= 22898 28
spec 10030 0 10031
refl 10998
law 22901
subst 22899 134 14363 22900 22902
+ 12820 0
+ 20 10028
= 22904 22905
spec 14316 133 14317
spec 22906 0 22907
subst 22895 10998 22896 22903 22908
subst 22895 22896 22890 22897 22909
= 22891 16
spec 10030 8 10031
refl 11017
law 22913
subst 22911 11016 22403 22912 22914
subst 22893 22406 22890 22910 22915
subst 22892 11017 22890 22916 22914
+ 133 16
+ 231 14369
= 22919 0
+ 8 12488
= 22921 11
refl 22791
law 22923
subst 22922 11016 22403 22912 22924
spec 10977 0 10978
spec 14817 8 22926
subst 22920 22791 22890 22925 22927
= 22882 10028
refl 10997
law 22930
subst 22929 11 16 14617 22931
subst 22883 22918 22890 22928 22932
subst 22883 22890 11017 22917 22933
subst 22884 11016 118 22889 22934
subst 22883 119 20 22464 22935
mp 22880 22881 22936
intro 22937
mp 18792 1588 22938
intro 22939
gen 22940
mp 122 1588 22941
intro 22942
dne 22943
mp 1584 1588 22944
intro 22945
gen 22946
mp 122 1588 22947
intro 22948
dne 22949
intro 22950
intro 22951
gen 22952
gen 22953
gen 22954
mp 132 22879 22955
intro 22956
= 16960 0
spec 112 1 1588
= 10079 0
subst 22960 8 0 1588 16964
mp 22958 22959 22961
intro 22962
intro 22963
gen 22964
gen 22965
mp 117 22957 22966
intro 22967
= 596 199
spec 106 57 1588
= 0 9
subst 22971 199 421 17002 22205
subst 16988 421 199 22972 16986
mp 22969 22970 22973
intro 22974
gen 22975
mp 109 22968 22976
intro 22977
spec 101 0 1588
spec 6 0 1588
mp 6 22979 22980
intro 22981
gen 22982
mp 104 22978 22983
intro 22984
spec 96 1 1588
mp 3 22986 16992
intro 22987
gen 22988
mp 99 22985 22989
intro 22990
* 75 199
* 8 199
* 20 22993
= 22992 22994
imp 90 22995
all 22996
* 65 1
* 8 51
= 22998 22999
ind 90
* 75 1
= 23002 0
* 8 1
= 9737 76
= 0 23004
mul0 0
law 23007
refl 51
law 23009
subst 23006 51 1 23008 23010
refl 23004
law 23012
subst 23005 1 51 23011 23013
= 0 9737
mul0 8
law 23016
subst 23015 23004 1 23017 23013
subst 18500 23004 22999 23014 23018
mul0 65
law 23020
subst 23003 1 22999 23019 23021
mp 23000 23001 23022
* 749 9
= 23024 0
+ 88 75
* 749 8
+ 23027 749
= 23028 0
+ 89 75
+ 17662 749
= 23031 0
+ 65 8
* 20 23033
+ 75 20
* 118 23035
= 23036 693
* 20 9
= 0 23038
mulS 8 0
law 23040
refl 22993
law 23042
subst 23039 22993 23033 23041 23043
refl 23034
law 23045
subst 23037 23033 22993 23044 23046
= 0 23036
+ 75 0
* 118 23049
+ 17662 693
= 23050 23051
spec 15242 65 15243
spec 23052 8 23053
subst 23048 23034 23030 23054 23046
subst 23032 23034 22994 23047 23055
= 23028 16744
refl 23026
law 23058
subst 23057 88 89 1588 23059
subst 23029 23030 22994 23056 23060
mulS 75 0
law 23062
subst 23025 23026 22994 23061 23063
intro 23064
gen 23065
mp 22997 23023 23066
gen 23067
gen 23068
mp 93 22991 23069
intro 23070
* 604 8
= 23072 0
* 0 21
* 8 604
= 23075 0
+ 6578 70
+ 15026 6559
= 23078 0
+ 76 70
+ 154 6559
+ 154 0
= 23081 23082
spec 72 0 1588
spec 71 8 23084
refl 23080
law 23086
subst 23083 70 65 23085 23087
+ 0 6559
= 23078 23089
spec 71 20 23084
refl 23077
law 23092
subst 23090 6578 76 23091 23093
subst 23079 23080 83 23088 23094
* 8 119
+ 15026 65
= 23096 23097
spec 79 20 14464
spec 23098 8 23099
subst 23076 23077 83 23095 23100
* 604 0
* 0 604
= 23102 23103
spec 72 21 1588
spec 23104 0 23105
subst 23073 23074 83 23101 23106
gen 23107
gen 23108
gen 23109
mp 87 23071 23110
intro 23111
* 20 22229
* 20 199
+ 75 23114
= 23113 23115
imp 78 23116
all 23117
* 8 2
+ 65 23004
= 23119 23120
ind 78
* 20 16960
= 23123 0
= 75 0
+ 65 1
+ 75 1
= 23127 23049
refl 23126
law 23129
subst 23128 1 23004 23018 23130
= 0 23127
add0 65
law 23133
subst 23132 23126 65 23134 23130
subst 23125 23126 23120 23131 23135
= 23123 76
refl 23119
law 23138
subst 23137 2 0 16992 23139
subst 23124 65 23120 23136 23140
mp 23121 23122 23141
* 118 22243
= 23143 0
* 20 12
s 21
* 118 23146
= 23147 0
+ 74 20
* 118 21
+ 23150 118
= 23151 0
+ 77 20
+ 749 154
+ 23154 118
= 23155 0
+ 76 20
+ 75 23157
+ 154 118
+ 749 23159
+ 749 0
= 23160 23161
* 118 9
= 0 23163
mulS 20 0
law 23165
refl 23114
law 23167
subst 23164 23114 23157 23166 23168
refl 23158
law 23170
subst 23162 23157 23114 23169 23171
+ 23154 0
+ 749 23082
= 23173 23174
+ 10184 8
+ 23176 0
+ 10184 11
= 23177 23178
all 23179
spec 26 75 1588
spec 23180 76 23181
spec 23175 20 23182
subst 23156 23158 23115 23172 23183
= 23151 10072
refl 23149
law 23186
subst 23185 74 77 1588 23187
subst 23152 23153 23115 23184 23188
mulS 20 11
law 23190
subst 23148 23149 23115 23189 23191
= 23143 693
addS 8 0
law 23194
refl 23113
law 23196
subst 23193 22229 12 23195 23197
subst 23144 23145 23115 23192 23198
intro 23199
gen 23200
mp 23118 23142 23201
gen 23202
gen 23203
mp 81 23112 23204
intro 23205
= 22993 20869
imp 71 23207
all 23208
= 51 54
ind 71
= 23004 0
* 1 8
= 0 23213
spec 55 0 1588
refl 54
law 23216
subst 23214 54 1 23215 23217
subst 23212 1 54 23218 23008
mp 23210 23211 23219
= 23038 0
= 23035 0
+ 70 8
* 9 20
= 0 23224
spec 68 0 1588
spec 67 8 23226
refl 20869
law 23228
subst 23225 20869 23223 23227 23229
= 23035 45
refl 23033
law 23232
subst 23231 65 70 1588 23233
subst 23222 23223 20869 23230 23234
subst 23221 23033 20869 23235 23041
intro 23236
gen 23237
mp 23209 23220 23238
gen 23239
mp 73 23206 23240
intro 23241
* 9 199
+ 22993 199
= 23243 23244
imp 67 23245
all 23246
+ 51 1
= 21010 23248
ind 67
= 21014 0
+ 23004 1
= 0 23252
add0 51
law 23254
refl 23248
law 23256
subst 23253 23248 51 23255 23257
subst 18500 51 23248 23258 23011
subst 23251 1 23248 23259 21018
mp 23249 23250 23260
* 174 9
= 23262 0
+ 17212 174
= 23264 0
+ 66 9
+ 75 8
+ 23267 174
= 23268 0
+ 66 8
s 23270
+ 23267 20
s 23272
= 23273 0
+ 23033 0
s 23275
+ 23035 8
s 23277
= 23278 0
+ 23033 199
+ 23035 9
= 23281 22231
refl 23280
law 23283
subst 23282 23033 22993 23044 23284
= 0 23281
addS 23033 0
law 23287
subst 23286 23280 23276 23288 23284
subst 23279 23280 23244 23285 23289
= 23273 199
+ 23267 0
+ 23049 8
= 23292 23293
+ 839 0
+ 23161 8
= 23295 23296
all 23297
spec 32 65 1588
spec 23298 0 23299
spec 23294 8 23300
refl 23271
law 23302
subst 23291 23270 23275 23301 23303
subst 23274 23276 23244 23290 23304
addS 66 8
law 23306
subst 23269 23271 23244 23305 23307
= 23264 22235
subst 23309 64 66 1588 21138
subst 23265 23266 23244 23308 23310
mulS 9 0
law 23312
subst 23263 21136 23244 23311 23313
intro 23314
gen 23315
mp 23247 23261 23316
gen 23317
mp 69 23242 23318
intro 23319
* 57 199
= 23321 199
imp 62 23322
all 23323
= 7931 1
ind 62
mul0 57
law 23327
mp 23325 23326 23328
* 57 9
= 23330 0
+ 61 57
+ 349 57
= 23333 0
+ 61 1
s 23335
+ 349 1
s 23337
= 23338 0
s 61
= 350 199
refl 23340
law 23342
subst 23341 61 0 1588 23343
= 23338 199
add0 61
law 23346
refl 23336
law 23348
subst 23345 23335 61 23347 23349
subst 23339 23340 199 23344 23350
addS 61 1
law 23352
subst 23334 23336 199 23351 23353
mulS 57 0
law 23355
subst 23331 23332 199 23354 23356
intro 23357
gen 23358
mp 23324 23329 23359
mp 63 23320 23360
intro 23361
= 14411 0
+ 51 0
+ 23004 8
= 23365 0
= 23365 16
refl 23364
law 23368
subst 23367 51 1 23008 23369
subst 23366 5 0 22980 23370
mulS 0 1
law 23372
subst 23363 23364 0 23371 23373
gen 23374
mp 60 23362 23375
intro 23376
* 1 199
= 23378 1
imp 55 23379
all 23380
* 1 1
= 23382 1
ind 55
mul0 1
law 23385
mp 23383 23384 23386
* 1 9
= 23388 0
+ 54 1
+ 23213 1
= 23391 0
add0 54
law 23393
subst 23392 54 1 1588 23394
mulS 1 0
law 23396
subst 23389 23390 1 23395 23397
intro 23398
gen 23399
mp 23381 23387 23400
mp 56 23377 23401
intro 23402
gen 23008
mp 53 23403 23404
intro 23405
= 119 28
imp 23407 20272
= 134 11
= 133 8
imp 23409 23410
all 23411
spec 43 20 1588
spec 23412 8 23413
spec 23408 0 23414
= 141 0
= 19701 0
spec 17 8 16985
subst 23417 16 11 23418 1588
subst 23416 45 11 23419 19953
mp 39 23415 23420
intro 23421
gen 23422
gen 23423
gen 23424
mp 50 23406 23425
intro 23426
+ 20 199
= 23428 22229
imp 23429 40
imp 41 23430
all 23431
= 16960 2
imp 23433 110
ind 41
subst 22960 2 0 16992 1588
subst 1593 16960 0 23436 22248
intro 23437
mp 23434 23435 23438
= 22286 12
inj 28 11
law 23441
+ 118 9
= 23443 0
subst 23444 22229 12 23195 1588
= 0 23443
addS 20 0
law 23447
refl 23428
law 23449
subst 23446 23428 22286 23448 23450
subst 22289 23428 12 23445 23451
mp 23440 23442 23452
mp 39 1588 23453
intro 23454
intro 23455
gen 23456
mp 23432 23439 23457
gen 23458
gen 23459
mp 44 23427 23460
intro 23461
+ 118 21
= 23463 0
+ 604 8
= 23465 0
+ 14369 0
+ 19780 0
= 23468 15093
spec 14316 20 14317
spec 23469 0 23470
= 23465 16
spec 10073 8 10074
refl 22
law 23474
subst 23472 21 14369 23473 23475
subst 23466 23467 34 23471 23476
= 0 23465
+ 604 0
= 23479 15092
spec 11019 8 11020
spec 23480 0 23481
subst 23478 22 23 23482 23475
subst 23464 22 34 23477 23483
gen 23484
gen 23485
gen 23486
mp 38 23462 23487
intro 23488
+ 20 16
+ 141 20
= 0 23491
spec 11019 0 11020
spec 14315 8 23493
refl 29
law 23495
subst 23492 29 23490 23494 23496
= 23463 119
refl 23
law 23499
subst 23498 11 16 14617 23500
subst 23464 23490 29 23497 23501
subst 23466 23 29 23502 23482
gen 23503
gen 23504
gen 23505
mp 33 23489 23506
intro 23507
+ 21 199
+ 20 22229
= 23509 23510
imp 24 23511
all 23512
+ 11 1
+ 8 2
= 23514 23515
ind 24
+ 21 1
= 23518 0
= 21 28
= 0 16960
refl 2
law 23522
subst 23521 2 0 16992 23523
refl 11
law 23525
subst 23520 0 2 23524 23526
add0 11
law 23528
subst 23519 11 23515 23527 23529
mp 23516 23517 23530
+ 604 9
= 23532 0
s 22
s 23465
= 23535 0
s 23
s 23463
= 23538 0
+ 20 12
+ 118 23146
= 23541 119
= 0 22243
subst 23543 22229 12 23195 22259
refl 23540
law 23545
subst 23542 12 22229 23544 23546
= 0 23541
addS 20 11
law 23549
subst 23548 23540 23537 23550 23546
subst 23539 23540 23510 23547 23551
= 23535 199
refl 23534
law 23554
subst 23553 22 23 1588 23555
subst 23536 23537 23510 23552 23556
addS 21 0
law 23558
subst 23533 23534 23510 23557 23559
intro 23560
gen 23561
mp 23513 23531 23562
gen 23563
gen 23564
mp 27 23508 23565
intro 23566
= 22229 16932
imp 17 23568
all 23569
= 2 5
ind 17
+ 1 8
= 0 23573
refl 5
law 23575
subst 23574 5 0 22980 23576
subst 22958 0 5 23577 16992
mp 23571 23572 23578
= 23146 0
s 16
= 0 16935
spec 14 0 1588
spec 13 8 23583
subst 23582 16932 23581 23584 17004
= 23146 199
refl 12
law 23587
subst 23586 11 16 1588 23588
subst 23580 23581 16932 23585 23589
subst 22244 12 16932 23590 23195
intro 23591
gen 23592
mp 23570 23579 23593
gen 23594
mp 19 23567 23595
intro 23596
+ 9 199
s 22229
= 23598 23599
imp 13 23600
all 23601
+ 199 1
= 23603 16989
ind 13
+ 9 1
= 23606 0
subst 22182 0 2 23524 22205
add0 199
law 23609
subst 23607 199 16989 23608 23610
mp 23604 23605 23611
+ 174 9
= 23613 0
s 10
s 16938
= 23616 0
s 12
s 23146
= 23619 199
refl 23618
law 23621
subst 23620 12 22229 23544 23622
= 23616 199
refl 23615
law 23625
subst 23624 10 12 1588 23626
subst 23617 23618 23599 23623 23627
addS 9 0
law 23629
subst 23614 23615 23599 23628 23630
intro 23631
gen 23632
mp 23602 23612 23633
gen 23634
mp 15 23597 23635
intro 23636
+ 1 199
= 23638 199
imp 6 23639
all 23640
= 5271 1
ind 6
mp 23642 23643 5278
+ 1 9
= 23645 0
s 5
s 23573
= 23648 199
refl 23647
law 23650
subst 23649 5 0 1588 23651
addS 1 0
law 23653
subst 23646 23647 199 23652 23654
intro 23655
gen 23656
mp 23641 23644 23657
mp 7 23637 23658
intro 23659
gen 16992
mp 4 23660 23661"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3))) + n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) → False)) → False) → (((∀ n6 : Nat, ((n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))) → False)) → False) → False)) → False))))) → (((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) * n3))) → False)) → False) → (((∀ n4 : Nat, ((n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) * n3))) + n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n2 : Nat, (((n0 + n2) = n1) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) * n3))) + n0)))))))) → ((∃ n2 : Nat, (∃ n3 : Nat, (((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (Nat.succ ((Nat.succ 0) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ 0) * n3))) + (Nat.succ 0))))) ∧ ((∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))))))))))))) → (((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ ((Nat.succ n4) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ n4) * n3))) + n5)))) → ((∃ n6 : Nat, (((Nat.succ (n5 * (Nat.succ (Nat.succ 0)))) + n6) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n3)))) ∧ (∃ n6 : Nat, (n2 = ((n6 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n3))) + (n5 * (Nat.succ (Nat.succ 0))))))))))) ∧ ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) * n3)))) ∧ (∃ n4 : Nat, (n2 = ((n4 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))))))))))))) * n3))) + n1)))))))) → (∃ n2 : Nat, ((n0 + n2) = n1)))))) :=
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
