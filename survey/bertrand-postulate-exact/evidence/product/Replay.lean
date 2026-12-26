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
v n0
+ 1 2
v n11
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n10
* 10 10
+ 11 2
s 1
* 13 4
= 12 14
imp 15 6
all 16
imp 17 6
s 14
+ 19 2
s 10
* 21 21
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 18 27
imp 28 6
= 20 4
imp 30 6
all 31
imp 32 6
v n7
= 34 0
imp 33 35
+ 4 2
= 37 14
imp 38 6
all 39
imp 40 6
v n14
v n3
+ 42 43
* 13 42
= 44 45
+ 13 2
v n1
* 1 48
s 49
= 47 50
imp 51 6
all 52
imp 53 6
v n2
* 2 50
+ 56 1
= 55 57
imp 58 6
all 59
imp 60 6
imp 61 6
imp 54 62
imp 63 6
s 55
+ 65 2
v n19
* 13 67
= 66 68
imp 69 6
all 70
imp 71 6
s 48
+ 73 2
* 65 43
s 75
= 74 76
imp 77 6
all 78
imp 79 6
v n4
* 2 76
+ 82 48
= 81 83
imp 84 6
all 85
imp 86 6
imp 87 6
imp 80 88
imp 89 6
* 65 48
s 91
+ 92 2
s 65
* 94 43
s 95
= 93 96
imp 97 6
all 98
imp 99 6
* 2 96
+ 101 91
= 81 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 90 109
imp 72 110
all 111
all 112
v n5
s 114
+ 115 2
v n17
* 13 117
s 118
* 119 48
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 114
= 55 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 113 135
imp 136 6
imp 137 6
imp 64 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
= 66 67
imp 147 6
all 148
imp 149 6
imp 150 110
all 151
all 152
s 81
+ 154 2
s 117
* 156 48
s 157
= 155 158
imp 159 6
all 160
imp 161 6
* 2 158
+ 163 81
= 55 164
imp 165 6
all 166
imp 167 6
imp 168 6
imp 162 169
imp 170 6
imp 171 6
imp 153 172
imp 173 6
imp 174 6
imp 64 175
imp 176 6
imp 177 6
all 178
imp 179 6
imp 180 6
all 181
imp 182 6
v n8
= 66 184
imp 185 6
all 186
imp 187 6
imp 188 110
all 189
all 190
s 43
+ 192 2
v n6
s 194
* 195 48
s 196
= 193 197
imp 198 6
all 199
imp 200 6
* 2 197
+ 202 43
= 55 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 201 208
imp 209 6
imp 210 6
imp 191 211
imp 212 6
imp 213 6
imp 64 214
imp 215 6
imp 216 6
all 217
imp 218 6
imp 219 6
all 220
imp 221 6
* 48 2
* 223 4
= 224 55
imp 225 6
imp 222 226
imp 227 6
imp 228 6
imp 183 229
imp 230 6
imp 231 6
imp 146 232
imp 233 6
imp 234 6
imp 46 235
imp 236 6
imp 237 6
all 238
imp 239 6
imp 240 6
all 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
imp 41 249
imp 250 6
imp 36 251
imp 252 6
= 66 42
imp 254 6
all 255
imp 256 6
v n15
* 13 258
* 48 259
s 260
+ 261 2
= 262 96
imp 263 6
all 264
imp 265 6
+ 101 260
= 81 267
imp 268 6
all 269
imp 270 6
imp 271 6
imp 266 272
imp 273 6
imp 90 274
imp 257 275
all 276
all 277
v n9
s 279
+ 280 2
v n12
s 282
* 283 48
s 284
= 281 285
imp 286 6
all 287
imp 288 6
* 2 285
+ 290 279
= 55 291
imp 292 6
all 293
imp 294 6
imp 295 6
imp 289 296
imp 297 6
imp 298 6
imp 278 299
imp 300 6
imp 301 6
imp 64 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 307 6
all 308
imp 309 6
* 1 114
s 311
= 47 312
imp 313 6
all 314
imp 315 6
* 2 312
+ 317 1
= 194 318
imp 319 6
all 320
imp 321 6
imp 322 6
imp 316 323
imp 324 6
s 280
* 326 114
s 327
= 155 328
imp 329 6
all 330
imp 331 6
* 2 328
+ 333 81
= 194 334
imp 335 6
all 336
imp 337 6
imp 338 6
imp 332 339
imp 340 6
s 4
= 66 342
imp 343 6
all 344
imp 345 6
* 65 34
s 347
= 74 348
imp 349 6
all 350
imp 351 6
* 2 348
+ 353 48
= 184 354
imp 355 6
all 356
imp 357 6
imp 358 6
imp 352 359
imp 360 6
= 47 81
imp 362 6
all 363
imp 364 6
= 223 114
imp 366 6
all 367
imp 368 6
= 2 1
imp 370 6
= 2 81
imp 371 372
imp 369 373
all 374
imp 375 6
imp 365 376
imp 377 6
+ 114 2
= 379 1
imp 380 6
all 381
imp 382 6
= 55 0
imp 383 384
= 282 0
imp 386 384
* 48 10
s 388
+ 389 2
= 390 96
imp 391 6
all 392
imp 393 6
+ 101 388
= 81 395
imp 396 6
all 397
imp 398 6
imp 399 6
imp 394 400
imp 401 6
imp 90 402
imp 188 403
all 404
all 405
imp 406 211
imp 407 6
imp 408 6
imp 64 409
imp 410 6
imp 411 6
all 412
imp 413 6
imp 414 6
all 415
imp 416 6
* 2 48
v n13
= 418 419
imp 420 6
imp 417 421
imp 422 6
imp 423 6
all 424
imp 425 6
= 47 114
imp 427 6
all 428
imp 429 6
imp 386 6
* 114 2
= 432 48
imp 433 6
all 434
imp 435 6
imp 436 6
imp 431 437
imp 430 438
imp 439 6
imp 426 440
imp 441 6
imp 442 6
imp 387 443
imp 444 6
imp 445 6
imp 385 446
imp 447 6
imp 448 6
all 449
imp 450 6
imp 378 451
imp 378 6
= 48 0
imp 453 454
imp 455 6
imp 452 456
imp 457 6
= 66 194
imp 459 6
all 460
imp 461 6
* 48 184
s 463
+ 464 2
= 465 96
imp 466 6
all 467
imp 468 6
+ 101 463
= 81 470
imp 471 6
all 472
imp 473 6
imp 474 6
imp 469 475
imp 476 6
imp 90 477
imp 462 478
all 479
all 480
* 154 48
s 482
= 193 483
imp 484 6
all 485
imp 486 6
* 2 483
+ 488 43
= 55 489
imp 490 6
all 491
imp 492 6
imp 493 6
imp 487 494
imp 495 6
imp 496 6
imp 481 497
imp 498 6
imp 499 6
imp 64 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
* 43 48
s 509
+ 510 2
s 154
* 512 279
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 10 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 458 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 361 539
imp 346 540
all 541
all 542
* 1 55
s 544
= 47 545
imp 546 6
all 547
imp 548 6
* 2 545
+ 550 1
= 43 551
imp 552 6
all 553
imp 554 6
imp 555 6
imp 549 556
imp 557 6
* 280 55
s 559
= 74 560
imp 561 6
all 562
imp 563 6
* 2 560
+ 565 48
= 43 566
imp 567 6
all 568
imp 569 6
imp 570 6
imp 564 571
imp 572 6
= 193 282
imp 574 6
all 575
imp 576 6
* 192 114
s 578
= 66 579
imp 580 6
all 581
imp 582 6
* 2 579
+ 584 55
= 194 585
imp 586 6
all 587
imp 588 6
imp 589 6
imp 583 590
imp 591 6
s 192
* 593 114
s 594
= 74 595
imp 596 6
all 597
imp 598 6
* 2 595
+ 600 48
= 194 601
imp 602 6
all 603
imp 604 6
imp 605 6
imp 599 606
imp 607 6
= 47 192
imp 609 6
all 610
imp 611 6
= 223 154
imp 613 6
all 614
imp 615 6
= 2 192
imp 371 617
imp 616 618
all 619
imp 620 6
imp 612 621
imp 622 6
* 48 65
= 2 624
imp 623 625
imp 623 6
= 2 48
imp 627 628
imp 629 6
imp 626 630
imp 631 6
imp 608 632
imp 592 633
imp 577 634
all 635
all 636
all 637
+ 81 2
* 34 48
= 639 640
imp 641 6
all 642
imp 643 6
imp 638 644
imp 573 645
imp 558 646
imp 543 647
imp 341 648
imp 325 649
imp 310 650
imp 253 651
imp 29 652
imp 9 653
all 654
all 655
all 656
all 657
all 658
all 659
all 660
all 661
all 662
all 663
all 664"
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
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
+ 51 1
= 246 6
imp 247 89
all 248
imp 249 89
all 250
= 7 17
imp 252 89
all 253
imp 254 89
imp 215 255
all 256
all 257
s 142
+ 259 1
v n5
s 261
= 260 262
imp 263 89
all 264
imp 265 89
* 259 5
+ 267 127
= 268 261
* 259 1
+ 270 17
= 271 261
imp 272 219
imp 269 273
imp 266 274
all 275
all 276
all 277
all 278
all 279
all 280
s 127
= 184 282
imp 283 89
all 284
imp 285 89
* 282 1
+ 287 17
= 288 142
imp 289 89
all 290
imp 291 89
imp 292 89
imp 286 293
imp 294 89
= 7 282
imp 296 89
all 297
imp 298 89
+ 287 5
= 300 142
imp 301 89
all 302
imp 303 89
imp 304 89
imp 299 305
imp 306 89
imp 307 119
imp 295 308
all 309
all 310
all 311
all 312
* 183 127
s 314
= 7 315
imp 316 89
all 317
imp 318 89
* 1 315
+ 320 5
= 142 321
imp 322 89
all 323
imp 324 89
imp 325 89
imp 319 326
imp 327 89
* 315 1
+ 329 5
= 330 142
imp 331 89
all 332
imp 333 89
imp 334 89
imp 319 335
imp 336 89
imp 328 337
all 338
all 339
all 340
all 341
* 282 142
s 343
= 184 344
imp 345 89
all 346
imp 347 89
* 1 344
+ 349 17
= 261 350
imp 351 89
all 352
imp 353 89
imp 354 89
imp 348 355
imp 356 89
= 7 344
imp 358 89
all 359
imp 360 89
+ 349 5
= 261 362
imp 363 89
all 364
imp 365 89
imp 366 89
imp 361 367
imp 368 89
imp 369 119
imp 357 370
all 371
all 372
all 373
all 374
all 375
s 51
+ 377 1
* 51 5
s 379
= 378 380
imp 381 89
all 382
imp 383 89
* 1 380
+ 385 51
= 17 386
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
= 184 0
imp 394 89
all 395
imp 396 89
v n6
* 5 398
s 399
+ 400 1
s 183
* 402 127
s 403
= 401 404
imp 405 89
all 406
imp 407 89
* 1 404
+ 409 399
= 142 410
imp 411 89
all 412
imp 413 89
imp 414 89
imp 408 415
imp 416 89
imp 328 417
imp 397 418
all 419
all 420
+ 282 1
= 422 380
imp 423 89
all 424
imp 425 89
+ 385 127
= 17 427
imp 428 89
all 429
imp 430 89
imp 431 89
imp 426 432
imp 433 89
imp 434 89
imp 421 435
imp 436 89
imp 437 89
imp 393 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
= 1 51
imp 446 447
all 448
all 449
= 378 5
imp 451 89
all 452
imp 453 89
= 59 17
imp 455 89
all 456
imp 457 89
imp 447 89
= 1 5
imp 459 460
imp 458 461
all 462
imp 463 89
imp 454 464
imp 465 89
imp 466 89
= 378 17
imp 468 89
all 469
imp 470 89
= 59 127
imp 472 89
all 473
imp 474 89
= 1 17
imp 459 476
imp 475 477
all 478
imp 479 89
imp 471 480
imp 481 89
= 128 51
imp 483 89
all 484
imp 485 89
= 5 0
imp 486 487
= 127 0
imp 489 487
v n7
= 184 491
imp 492 89
all 493
imp 494 89
v n8
* 5 496
s 497
+ 498 1
= 499 404
imp 500 89
all 501
imp 502 89
+ 409 497
= 142 504
imp 505 89
all 506
imp 507 89
imp 508 89
imp 503 509
imp 510 89
imp 328 511
imp 495 512
all 513
all 514
* 262 5
s 516
= 422 517
imp 518 89
all 519
imp 520 89
* 1 517
+ 522 127
= 17 523
imp 524 89
all 525
imp 526 89
imp 527 89
imp 521 528
imp 529 89
imp 530 89
imp 515 531
imp 532 89
imp 533 89
imp 393 534
imp 535 89
imp 536 89
all 537
imp 538 89
imp 539 89
all 540
imp 541 89
= 64 142
imp 543 89
imp 542 544
imp 545 89
imp 546 89
all 547
imp 548 89
= 378 127
imp 550 89
all 551
imp 552 89
imp 489 89
* 127 1
= 555 5
imp 556 89
all 557
imp 558 89
imp 559 89
imp 554 560
imp 553 561
imp 562 89
imp 549 563
imp 564 89
imp 565 89
imp 490 566
imp 567 89
imp 568 89
imp 488 569
imp 570 89
imp 571 89
all 572
imp 573 89
imp 482 574
imp 482 89
imp 576 206
imp 577 89
imp 575 578
imp 579 89
imp 580 206
all 581
imp 467 582
all 583
all 584
= 378 0
imp 586 89
all 587
imp 588 89
imp 459 206
imp 102 590
all 591
imp 592 89
imp 589 593
imp 594 89
imp 595 89
= 300 17
imp 597 89
all 598
imp 599 89
imp 600 89
imp 299 601
imp 602 89
imp 603 89
all 604
imp 605 89
all 606
all 607
imp 337 328
all 609
all 610
all 611
all 612
imp 328 89
all 614
imp 615 89
all 616
all 617
all 618
* 5 261
s 620
+ 621 1
= 622 404
imp 623 89
all 624
imp 625 89
+ 409 620
= 142 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 626 632
imp 633 89
imp 328 634
imp 397 635
all 636
all 637
imp 393 89
imp 638 639
imp 640 89
imp 641 89
imp 393 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 647 89
all 648
imp 649 89
all 650
= 246 17
imp 652 89
all 653
imp 654 89
= 246 5
imp 656 89
all 657
imp 658 89
= 246 69
imp 660 89
all 661
imp 662 89
imp 659 663
imp 655 664
all 665
all 666
= 555 17
imp 668 89
all 669
imp 670 89
= 555 69
imp 672 89
all 673
imp 674 89
imp 671 675
all 676
all 677
all 678
imp 188 123
all 680
all 681
= 25 69
imp 683 89
all 684
imp 685 89
imp 659 686
all 687
all 688
= 8 127
imp 690 89
all 691
imp 692 89
imp 693 458
imp 659 694
all 695
imp 136 89
imp 696 697
imp 698 89
imp 699 89
imp 659 700
imp 701 89
imp 702 89
all 703
imp 704 89
all 705
all 706
imp 659 212
all 708
* 5 5
* 5 710
s 711
= 58 712
imp 713 89
all 714
imp 715 89
imp 659 716
all 717
* 127 17
* 719 59
* 163 70
= 720 721
all 722
all 723
all 724
all 725
= 246 142
imp 727 89
all 728
imp 729 89
= 8 142
imp 731 89
all 732
imp 733 89
= 59 261
imp 735 89
all 736
imp 737 89
imp 734 738
imp 659 739
all 740
= 25 127
imp 742 89
all 743
imp 744 89
* 183 261
s 746
* 747 5
* 282 261
s 749
* 750 1
s 751
= 748 752
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 255 759
imp 745 760
imp 741 761
imp 730 762
all 763
all 764
all 765
all 766
s 70
* 5 768
+ 769 1
* 17 770
s 771
s 69
* 773 768
= 772 774
all 775
all 776
all 777
imp 219 475
imp 659 779
all 780
= 7 127
imp 782 89
all 783
imp 784 89
* 6 142
s 786
* 787 1
* 344 17
s 789
= 788 790
imp 791 89
all 792
imp 793 89
imp 785 794
all 795
imp 796 89
all 797
imp 798 89
imp 781 799
imp 655 800
all 801
all 802
s 287
+ 719 5
* 804 805
+ 17 806
* 1 805
+ 808 17
* 809 282
+ 810 5
= 807 811
all 812
all 813
all 814
all 815
* 344 1
= 817 5
imp 818 89
all 819
imp 820 89
+ 261 5
= 822 350
imp 823 89
all 824
imp 825 89
imp 826 89
imp 348 827
imp 828 89
imp 821 829
imp 357 830
all 831
all 832
all 833
all 834
all 835
= 246 127
imp 837 89
all 838
imp 839 89
= 59 142
imp 841 89
all 842
imp 843 89
imp 693 844
imp 659 845
all 846
= 5 350
imp 848 89
all 849
imp 850 89
imp 851 89
imp 348 852
imp 853 89
= 184 261
imp 855 89
all 856
imp 857 89
* 183 398
s 859
= 7 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 5
= 491 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
= 127 866
imp 874 89
all 875
imp 876 89
imp 877 89
imp 864 878
imp 879 89
imp 873 880
imp 858 881
all 882
all 883
imp 884 89
imp 854 885
imp 886 89
imp 887 89
all 888
imp 889 89
imp 693 890
imp 847 891
imp 840 892
all 893
all 894
all 895
all 896
imp 328 734
all 898
all 899
all 900
all 901
= 143 5
imp 903 89
all 904
imp 905 89
* 183 142
s 907
= 7 908
imp 909 89
all 910
imp 911 89
* 1 908
+ 913 5
= 127 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 912 919
imp 920 89
imp 873 921
imp 858 922
all 923
all 924
imp 925 89
all 926
imp 927 89
imp 906 928
imp 696 929
imp 659 930
all 931
all 932
all 933
all 934
s 267
= 422 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 127
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
= 184 398
imp 950 89
all 951
imp 952 89
* 183 491
s 954
= 7 955
imp 956 89
all 957
imp 958 89
* 1 955
+ 960 5
= 496 961
imp 962 89
all 963
imp 964 89
imp 965 89
imp 959 966
imp 967 89
imp 968 328
imp 953 969
all 970
all 971
imp 972 89
imp 949 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 978 89
all 979
imp 980 89
all 981
all 982
all 983
all 984
* 183 496
s 986
= 7 987
imp 988 89
all 989
imp 990 89
v n9
* 1 987
+ 993 5
= 992 994
imp 995 89
all 996
imp 997 89
imp 998 89
imp 991 999
imp 1000 89
imp 1001 873
imp 858 1002
all 1003
all 1004
= 184 127
imp 1006 89
all 1007
imp 1008 89
= 261 914
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
imp 912 1014
imp 1015 89
imp 1016 873
imp 1009 1017
imp 1005 1018
all 1019
all 1020
all 1021
all 1022
all 1023
all 1024
all 1025
* 5 491
s 1027
+ 1028 1
= 1029 404
imp 1030 89
all 1031
imp 1032 89
+ 409 1027
= 142 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1033 1039
imp 1040 89
imp 328 1041
imp 953 1042
all 1043
all 1044
imp 949 89
imp 1045 1046
imp 1047 89
imp 1048 89
imp 393 1049
imp 1050 89
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
all 1055
imp 1056 89
s 398
= 184 1058
imp 1059 89
all 1060
imp 1061 89
imp 1062 1042
all 1063
all 1064
* 127 261
s 1066
+ 1067 1
s 259
* 1069 5
s 1070
= 1068 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 1066
= 17 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
imp 1084 89
imp 1065 1085
imp 1086 89
imp 1087 89
imp 393 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1057 1096
all 1097
all 1098
all 1099
imp 1057 89
all 1101
imp 1102 89
all 1103
all 1104
= 25 51
imp 1106 89
all 1107
imp 1108 89
= 0 0
imp 1109 1110
imp 206 1110
imp 397 1042
all 1113
all 1114
imp 1115 435
imp 1116 89
imp 1117 89
imp 393 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
* 5 127
= 184 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 219 1132
imp 1133 89
imp 1134 89
imp 1126 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
imp 659 1140
imp 471 1141
imp 1142 89
imp 1112 1143
imp 1144 89
imp 1145 89
imp 1111 1146
imp 1147 89
imp 255 1148
all 1149
all 1150
imp 486 206
imp 487 206
imp 953 512
all 1154
all 1155
imp 1156 1046
imp 1157 89
imp 1158 89
imp 393 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
* 5 142
= 422 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 693 1173
imp 1174 89
imp 1175 89
imp 1167 1176
imp 1177 89
imp 1178 89
all 1179
imp 1180 89
imp 655 1181
imp 553 1182
imp 1183 89
imp 1153 1184
imp 1185 89
imp 1186 89
imp 1152 1187
imp 1188 89
imp 1189 1181
imp 655 1190
imp 553 1191
all 1192
all 1193
all 1194
imp 201 89
imp 1196 219
all 1197
all 1198
= 378 142
imp 1200 89
all 1201
imp 1202 89
= 143 51
imp 1204 89
all 1205
imp 1206 89
imp 1207 487
= 17 0
imp 1209 487
* 5 992
s 1211
+ 1212 1
= 1213 404
imp 1214 89
all 1215
imp 1216 89
+ 409 1211
= 142 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1217 1223
imp 1224 89
imp 328 1225
imp 495 1226
all 1227
all 1228
imp 1229 531
imp 1230 89
imp 1231 89
imp 393 1232
imp 1233 89
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
all 1238
imp 1239 89
= 260 620
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 734 1245
imp 1246 89
imp 1247 89
imp 1240 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 840 1253
imp 1203 1254
imp 1255 89
imp 1210 1256
imp 1257 89
imp 1258 89
imp 1208 1259
imp 1260 89
imp 1172 1261
imp 693 1262
imp 1167 1263
imp 840 1264
imp 1203 1265
all 1266
all 1267
all 1268
all 1269
= 422 1071
imp 1271 89
all 1272
imp 1273 89
+ 1076 127
= 17 1275
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
imp 1274 1280
imp 1281 89
imp 1282 89
imp 1065 1283
imp 1284 89
imp 1285 89
imp 393 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
* 1 127
= 5 1295
imp 1296 89
imp 542 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 1294 1302
all 1303
all 1304
all 1305
imp 1057 659
all 1307
all 1308
imp 659 1309
all 1310
= 260 127
imp 1312 89
all 1313
imp 1314 89
s 161
+ 1316 1
= 1317 163
imp 1318 89
all 1319
imp 1320 89
imp 123 1321
imp 655 1322
imp 1315 1323
all 1324
all 1325
all 1326
all 1327
imp 206 487
= 184 1168
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 219 1334
imp 1335 89
imp 1336 89
imp 542 1337
imp 1338 89
imp 1339 89
all 1340
imp 1341 89
imp 659 1342
imp 553 1343
imp 1344 89
imp 1329 1345
imp 1346 89
imp 1347 89
imp 488 1348
imp 1349 89
imp 1057 1350
imp 553 1351
all 1352
all 1353
all 1354
= 6 0
imp 1356 206
= 246 183
imp 1358 89
all 1359
imp 1360 89
= 8 282
imp 1362 89
all 1363
imp 1364 89
s 282
+ 1366 1
= 1367 1168
imp 1368 89
all 1369
imp 1370 89
imp 1371 89
imp 1365 1372
imp 1373 89
imp 1374 89
imp 1167 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1361 1380
imp 553 1381
imp 1382 89
imp 1357 1383
imp 1384 89
imp 1385 89
imp 1152 1386
imp 1387 89
imp 1388 89
all 1389
imp 1390 89
all 1391
imp 454 1392
all 1393
= 8 51
imp 1395 89
all 1396
imp 1397 89
imp 1398 1110
imp 1110 1110
= 246 0
imp 1401 89
all 1402
imp 1403 89
imp 231 89
all 1405
imp 1406 89
* 5 17
= 246 1408
imp 1409 89
all 1410
imp 1411 89
imp 1412 89
imp 1407 1413
imp 1414 89
imp 1415 89
imp 446 1416
imp 1417 89
imp 1418 89
all 1419
imp 1420 89
imp 1404 1421
imp 454 1422
imp 1423 89
imp 1400 1424
imp 1425 89
imp 1426 89
imp 1399 1427
imp 1428 89
all 1429
imp 1109 1148
all 1431
all 1432
imp 1189 89
all 1434
imp 1435 89
all 1436
all 1437
= 70 5
imp 1439 89
all 1440
imp 1441 89
imp 207 123
imp 1442 1443
all 1444
all 1445
= 260 517
imp 1447 89
all 1448
imp 1449 89
+ 522 142
= 17 1451
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 1450 1456
imp 1457 89
imp 1458 89
imp 515 1459
imp 1460 89
imp 1461 89
imp 393 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 542 119
imp 1470 1471
all 1472
all 1473
all 1474
all 1475
imp 953 1226
all 1477
all 1478
imp 1479 1046
imp 1480 89
imp 1481 89
imp 393 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
+ 496 398
= 184 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 1226
all 1496
all 1497
* 261 127
s 1499
+ 1500 1
+ 398 142
s 1502
* 1503 5
s 1504
= 1501 1505
imp 1506 89
all 1507
imp 1508 89
* 1 1505
+ 1510 1499
= 17 1511
imp 1512 89
all 1513
imp 1514 89
imp 1515 89
imp 1509 1516
imp 1517 89
imp 1518 89
imp 1498 1519
imp 1520 89
imp 1521 89
imp 393 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1490 1530
all 1531
all 1532
imp 1057 1533
all 1534
all 1535
all 1536
= 184 496
imp 1538 89
all 1539
imp 1540 89
imp 1541 1226
all 1542
all 1543
* 1058 5
s 1545
= 260 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 142
= 17 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
imp 1559 89
imp 1544 1560
imp 1561 89
imp 1562 89
imp 393 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1240 1442
imp 1571 1572
imp 147 1573
all 1574
all 1575
all 1576
all 1577
all 1578
= 246 261
imp 1580 89
all 1581
imp 1582 89
imp 1240 123
imp 1571 1584
imp 147 1585
imp 1583 1586
all 1587
all 1588
all 1589
all 1590
all 1591
= 378 261
imp 1593 89
all 1594
imp 1595 89
+ 261 1
= 1597 51
imp 1598 89
all 1599
imp 1600 89
imp 1601 1209
imp 489 1209
v n10
* 5 1604
s 1605
+ 1606 1
= 1607 404
imp 1608 89
all 1609
imp 1610 89
+ 409 1605
= 142 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1611 1617
imp 1618 89
imp 328 1619
imp 1541 1620
all 1621
all 1622
= 422 1546
imp 1624 89
all 1625
imp 1626 89
+ 1551 127
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1627 1633
imp 1634 89
imp 1635 89
imp 1623 1636
imp 1637 89
imp 1638 89
imp 393 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
= 8 261
imp 1648 89
all 1649
imp 1650 89
+ 262 1
= 1652 399
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1651 1657
imp 1658 89
imp 1659 89
imp 1647 1660
imp 1661 89
imp 1662 89
all 1663
imp 1664 89
imp 730 1665
imp 1596 1666
imp 1667 89
imp 1603 1668
imp 1669 89
imp 1670 89
imp 1602 1671
imp 1672 89
imp 1490 734
imp 745 1674
imp 1673 1675
imp 730 1676
imp 1596 1677
all 1678
all 1679
all 1680
all 1681
all 1682
imp 1407 206
all 1684
imp 1189 206
imp 486 1686
all 1687
all 1688
all 1689
all 1677
all 1691
all 1692
all 1693
all 1694
imp 1110 487
= 64 0
imp 1697 89
imp 542 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1110 89
imp 1704 560
imp 553 1705
imp 1706 89
imp 1703 1707
imp 1708 89
imp 1709 89
imp 1696 1710
imp 1711 89
imp 1712 89
imp 488 1713
imp 1714 89
imp 1715 487
all 1716
all 1717
all 1718
imp 1715 89
all 1720
imp 1721 89
imp 1722 206
all 1723
all 1724
imp 482 1722
imp 1726 578
imp 1727 89
imp 1728 206
all 1729
all 1730
= 422 17
imp 1732 89
all 1733
imp 1734 89
imp 1735 206
+ 261 127
= 1737 398
v n11
= 184 1739
imp 1740 89
all 1741
imp 1742 89
* 183 5
s 1744
+ 1745 1
= 1746 404
imp 1747 89
all 1748
imp 1749 89
+ 409 1744
= 142 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1750 1756
imp 1757 89
imp 328 1758
imp 1743 1759
all 1760
all 1761
s 992
* 1763 5
s 1764
= 1652 1765
imp 1766 89
all 1767
imp 1768 89
* 1 1765
+ 1770 261
= 17 1771
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
imp 1769 1776
imp 1777 89
imp 1778 89
imp 1762 1779
imp 1780 89
imp 1781 89
imp 393 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
= 184 1604
imp 1791 89
all 1792
imp 1793 89
imp 1794 1759
all 1795
all 1796
s 496
* 1798 5
s 1799
= 260 1800
imp 1801 89
all 1802
imp 1803 89
* 1 1800
+ 1805 142
= 17 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1804 1811
imp 1812 89
imp 1813 89
imp 1797 1814
imp 1815 89
imp 1816 89
imp 393 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1541 1759
all 1826
all 1827
imp 1828 1636
imp 1829 89
imp 1830 89
imp 393 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
* 59 142
= 1840 17
imp 1841 89
imp 1839 1842
imp 1843 89
imp 1844 89
imp 1825 1845
imp 1846 89
imp 1847 89
imp 1790 1848
imp 1849 89
imp 1850 89
imp 1738 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 745 1865
imp 1866 89
imp 1736 1867
imp 1868 89
imp 1869 206
imp 1735 1870
all 1871
all 1872
all 1873
all 1870
imp 201 1875
all 1876
all 1877
imp 397 1759
all 1879
all 1880
imp 1881 639
imp 1882 89
imp 1883 89
imp 393 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 953 1759
all 1893
all 1894
imp 1895 1046
imp 1896 89
imp 1897 89
imp 393 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1062 1759
all 1907
all 1908
* 259 127
s 1910
+ 1911 1
= 1912 1071
imp 1913 89
all 1914
imp 1915 89
+ 1076 1910
= 17 1917
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
imp 1916 1922
imp 1923 89
imp 1924 89
imp 1909 1925
imp 1926 89
imp 1927 89
imp 393 1928
imp 1929 89
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1906 1936
all 1937
all 1938
imp 1906 89
all 1940
imp 1941 89
all 1942
= 64 127
imp 1944 89
imp 1240 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1209 89
* 142 1
= 1952 5
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
imp 1951 1957
imp 1203 1958
imp 1959 89
imp 1950 1960
imp 1961 89
imp 1962 89
imp 1210 1963
imp 1964 89
imp 1965 89
imp 1208 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
all 1974
all 1975
imp 580 89
all 1977
imp 1978 89
all 1979
all 1980
imp 1442 559
imp 671 1982
all 1983
all 1984
all 1985
* 719 1
= 1987 163
imp 1988 89
all 1989
imp 1990 89
imp 1991 1442
imp 1951 1992
all 1993
all 1994
all 1995
imp 495 1620
all 1997
all 1998
imp 1999 531
imp 2000 89
imp 2001 89
imp 393 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 1944
all 2011
* 261 1
= 2013 5
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
= 184 992
imp 2019 89
all 2020
imp 2021 89
imp 2022 1620
all 2023
all 2024
s 491
* 2026 5
s 2027
= 422 2028
imp 2029 89
all 2030
imp 2031 89
* 1 2028
+ 2033 127
= 17 2034
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
imp 2032 2039
imp 2040 89
imp 2041 89
imp 2025 2042
imp 2043 89
imp 2044 89
imp 393 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 844
all 2054
= 143 17
imp 2056 89
all 2057
imp 2058 89
imp 2055 2059
imp 2059 2055
imp 2061 89
imp 2060 2062
imp 2063 89
imp 2018 2064
imp 2012 2065
imp 1951 2066
imp 1596 2067
all 2068
all 2069
all 2070
all 2071
all 2072
* 1 17
= 2074 142
imp 2075 89
imp 1647 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
= 2013 17
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
imp 554 2086
imp 1596 2087
imp 2088 89
imp 2081 2089
imp 2090 89
imp 2091 89
imp 1603 2092
imp 2093 89
imp 2094 89
imp 1602 2095
imp 2096 89
imp 1240 1944
imp 2097 2098
all 2099
all 2100
all 2101
all 2102
all 2103
all 2098
imp 1968 2105
all 2106
all 2107
all 2108
all 2109
imp 1968 1959
all 2111
all 2112
all 2113
all 2114
imp 1240 844
all 2116
imp 1968 2117
all 2118
all 2119
all 2120
all 2121
imp 1968 1208
all 2123
all 2124
all 2125
all 2126
+ 398 1
= 2128 51
imp 2129 89
all 2130
imp 2131 89
imp 2132 489
= 142 0
imp 2134 489
* 5 1739
s 2136
+ 2137 1
= 2138 404
imp 2139 89
all 2140
imp 2141 89
+ 409 2136
= 142 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2142 2148
imp 2149 89
imp 328 2150
imp 2022 2151
all 2152
all 2153
imp 2154 2042
imp 2155 89
imp 2156 89
imp 393 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
= 1295 261
imp 2166 89
imp 2165 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
= 378 398
imp 2173 89
all 2174
imp 2175 89
imp 2134 89
* 398 1
= 2178 127
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 2177 2183
imp 2176 2184
imp 2185 89
imp 2172 2186
imp 2187 89
imp 2188 89
imp 2135 2189
imp 2190 89
imp 2191 89
imp 2133 2192
imp 2193 89
imp 2132 487
imp 2134 487
imp 495 2151
all 2197
all 2198
imp 2199 531
imp 2200 89
imp 2201 89
imp 393 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
= 64 261
imp 2211 89
imp 2210 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
= 2178 5
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2177 2222
imp 2176 2223
imp 2224 89
imp 2217 2225
imp 2226 89
imp 2227 89
imp 2196 2228
imp 2229 89
imp 2230 89
imp 2195 2231
imp 2232 89
= 127 5
imp 2233 2234
imp 2194 2235
all 2236
all 2237
all 2238
all 2239
all 2240
all 2241
imp 2233 89
all 2243
imp 2244 89
imp 2245 476
all 2246
imp 1968 2247
all 2248
all 2249
all 2250
all 2251
imp 458 458
imp 102 2253
all 2254
imp 2255 89
imp 92 2256
imp 2257 89
imp 2258 89
imp 102 2259
imp 2260 89
all 2261
+ 69 1
= 2263 127
imp 2264 89
imp 785 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 659 2273
all 2274
all 2275
= 1 127
imp 1209 2277
+ 555 5
= 2279 142
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 785 2284
imp 2285 89
imp 840 2286
imp 2287 89
imp 2278 2288
imp 2289 89
imp 2267 2290
all 2291
all 2292
all 2293
all 2294
imp 487 476
+ 70 5
= 2297 127
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
imp 255 2302
imp 2303 89
imp 655 2304
imp 2305 89
imp 2296 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
all 2311
all 2312
imp 475 458
imp 844 2314
all 2315
imp 2316 89
imp 458 2317
imp 2318 89
imp 2319 89
imp 475 2320
imp 2321 89
imp 844 458
imp 475 2323
all 2324
imp 2325 89
imp 475 2326
imp 2327 89
imp 2328 89
imp 458 2329
imp 2330 89
imp 2322 2331
all 2332
all 2333
all 2334
= 555 18
imp 2336 89
all 2337
imp 2338 89
imp 2339 559
imp 671 2340
all 2341
all 2342
all 2343
imp 2339 671
imp 559 2345
all 2346
all 2347
all 2348
+ 17 163
+ 0 555
= 2350 2351
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 1442
all 2359
all 2360
* 261 5
+ 142 2362
+ 127 2013
= 2363 2364
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
+ 127 2362
+ 17 2013
= 2372 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
= 2363 2373
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2380 2387
imp 2371 2388
all 2389
all 2390
all 2391
all 2392
* 142 5
+ 127 2394
+ 17 1952
= 2395 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
+ 17 2394
+ 127 1952
= 2404 2405
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2403 2412
all 2413
all 2414
all 2415
= 1952 127
imp 2417 89
all 2418
imp 2419 89
imp 2403 2380
imp 2420 2421
all 2422
all 2423
all 2424
all 2425
imp 1442 2358
all 2427
all 2428
imp 738 458
imp 844 2430
all 2431
imp 2432 89
imp 844 2433
imp 2434 89
imp 2435 89
imp 475 2436
imp 2437 89
imp 475 2430
all 2439
imp 2440 89
imp 844 2441
imp 2442 89
imp 2443 89
imp 458 2444
imp 2445 89
imp 2438 2446
imp 2371 2447
all 2448
all 2449
all 2450
all 2451
= 7 142
imp 2453 89
all 2454
imp 2455 89
+ 719 1
= 2457 142
imp 2458 89
imp 2456 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 840 2464
imp 2465 89
imp 1210 2466
imp 2467 89
imp 2267 2468
all 2469
all 2470
all 2471
all 2472
imp 655 2270
imp 2474 89
imp 1153 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
all 2480
all 2481
= 422 261
imp 2483 89
all 2484
imp 2485 89
* 142 127
+ 2487 17
= 2488 261
imp 2489 89
imp 2486 2490
imp 2491 89
= 7 261
imp 2493 89
all 2494
imp 2495 89
+ 2394 1
= 2497 261
imp 2498 89
imp 2496 2499
imp 2500 89
= 17 1
imp 2502 89
imp 2234 2503
imp 2504 89
imp 2501 2505
imp 2492 2506
all 2507
all 2508
all 2509
all 2510
all 2511
all 2512
imp 2290 2267
imp 2468 2514
imp 840 2515
all 2516
all 2517
all 2518
all 2519
imp 2290 2264
imp 2468 2521
all 2522
all 2523
all 2524
all 2525
+ 142 555
= 2350 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2308 2534
all 2535
all 2536
all 2537
= 5 17
imp 489 2539
= 184 142
imp 2541 89
all 2542
imp 2543 89
+ 1952 17
= 2545 127
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2544 2550
imp 2551 89
imp 730 2552
imp 2553 89
imp 2540 2554
imp 2555 89
imp 738 2323
all 2557
imp 2558 89
imp 475 2559
imp 2560 89
imp 2561 89
imp 844 2562
imp 2563 89
imp 2446 2564
imp 2556 2565
all 2566
all 2567
all 2568
all 2569
imp 2322 89
all 2571
imp 2572 89
imp 745 2573
all 2574
all 2575
all 2576
all 2573
all 2578
imp 1442 1991
all 2580
all 2581
all 2582
= 555 261
imp 2584 89
all 2585
imp 2586 89
= 555 142
imp 2588 89
all 2589
imp 2590 89
= 59 398
imp 2592 89
all 2593
imp 2594 89
imp 738 844
imp 2595 2596
all 2597
imp 2598 89
imp 2591 2599
imp 2600 89
imp 2601 89
imp 2587 2602
imp 2603 89
* 17 261
= 59 2605
imp 2606 89
all 2607
imp 2608 89
* 17 142
= 59 2610
imp 2611 89
all 2612
imp 2613 89
* 17 127
= 59 2615
imp 2616 89
all 2617
imp 2618 89
imp 2614 2619
imp 2609 2620
imp 2604 2621
all 2622
all 2623
all 2624
all 2625
all 2626
imp 119 1442
all 2628
all 2629
imp 458 447
imp 475 2631
all 2632
= 55 17
imp 2634 89
all 2635
imp 2636 89
= 59 51
imp 2638 89
all 2639
imp 2640 89
imp 458 2641
imp 475 2642
all 2643
imp 2644 89
imp 97 2645
imp 2646 89
imp 2647 89
imp 2637 2648
imp 2649 89
imp 2633 2650
all 2651
all 2652
imp 475 447
imp 458 2654
all 2655
= 59 719
imp 2657 89
all 2658
imp 2659 89
imp 2660 475
imp 475 2660
imp 2662 89
imp 2661 2663
imp 2664 89
imp 2656 2665
all 2666
all 2667
all 2668
imp 844 447
imp 458 2670
all 2671
imp 2660 458
imp 458 2660
imp 2674 89
imp 2673 2675
imp 2676 89
imp 2672 2677
all 2678
all 2679
all 2680
imp 459 2277
imp 844 2682
all 2683
imp 2684 89
imp 553 2685
imp 2686 89
imp 671 89
imp 675 89
imp 560 2689
imp 2688 2690
imp 2687 2691
all 2692
all 2693
all 2694
= 378 491
imp 2696 89
all 2697
imp 2698 89
= 59 496
imp 2700 89
all 2701
imp 2702 89
= 1 491
imp 459 2704
imp 2703 2705
all 2706
imp 2707 89
imp 2699 2708
imp 2709 89
= 261 0
imp 2711 89
+ 491 1
= 2713 51
imp 2714 89
all 2715
imp 2716 89
imp 2717 489
imp 2711 489
v n12
* 5 2720
s 2721
+ 2722 1
= 2723 404
imp 2724 89
all 2725
imp 2726 89
+ 409 2721
= 142 2728
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
imp 2727 2733
imp 2734 89
imp 328 2735
imp 2022 2736
all 2737
all 2738
imp 2739 2042
imp 2740 89
imp 2741 89
imp 393 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
= 2074 398
imp 2751 89
imp 2750 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
* 491 1
= 2758 17
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2712 2763
imp 2699 2764
imp 2765 89
imp 2757 2766
imp 2767 89
imp 2768 89
imp 2719 2769
imp 2770 89
imp 2771 89
imp 2718 2772
imp 2773 89
imp 2717 1209
imp 2134 1209
imp 1541 2736
all 2777
all 2778
imp 2779 1636
imp 2780 89
imp 2781 89
imp 393 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
imp 2790 2212
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
= 2758 5
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2177 2800
imp 2699 2801
imp 2802 89
imp 2795 2803
imp 2804 89
imp 2805 89
imp 2776 2806
imp 2807 89
imp 2808 89
imp 2775 2809
imp 2810 89
+ 127 17
= 2812 0
imp 2717 2813
* 261 142
= 2815 0
imp 2816 2813
+ 992 496
= 184 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 2736
all 2823
all 2824
+ 491 398
s 2826
* 2827 5
s 2828
= 422 2829
imp 2830 89
all 2831
imp 2832 89
* 1 2829
+ 2834 127
= 17 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2833 2840
imp 2841 89
imp 2842 89
imp 2825 2843
imp 2844 89
imp 2845 89
imp 393 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
* 1 69
* 398 261
= 2855 2856
imp 2857 89
imp 2854 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2816 89
= 2758 69
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
imp 2864 2869
imp 2699 2870
imp 2871 89
imp 2863 2872
imp 2873 89
imp 2874 89
imp 2817 2875
imp 2876 89
imp 2877 89
imp 2814 2878
imp 2879 89
imp 2811 2880
imp 2774 2881
imp 2177 2882
imp 2712 2883
imp 2710 2884
all 2885
all 2886
all 2887
all 2888
all 2889
all 2890
all 2891
imp 487 89
imp 2816 489
= 64 2856
imp 2895 89
imp 2750 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2864 2800
imp 2699 2902
imp 2903 89
imp 2901 2904
imp 2905 89
imp 2906 89
imp 2894 2907
imp 2908 89
imp 2909 89
imp 2718 2910
imp 2911 89
imp 2912 89
all 2913
imp 2914 89
imp 2711 1209
= 64 398
imp 2917 89
imp 2790 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2712 2800
imp 2699 2924
imp 2925 89
imp 2923 2926
imp 2927 89
imp 2928 89
imp 2916 2929
imp 2930 89
imp 2931 89
imp 2775 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2717 487
imp 495 2736
all 2939
all 2940
imp 2941 531
imp 2942 89
imp 2943 89
imp 393 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 2212
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 2803
imp 2958 89
imp 2959 89
imp 2196 2960
imp 2961 89
imp 2962 89
imp 2938 2963
imp 2964 89
imp 2965 89
all 2966
imp 2967 89
= 17 8
imp 2968 2969
imp 2937 2970
imp 2915 2971
all 2972
all 2973
all 2974
imp 207 2975
imp 2893 2976
imp 2687 2977
all 2978
all 2979
all 2980
= 59 491
imp 2982 89
all 2983
imp 2984 89
= 1 398
imp 459 2986
imp 2985 2987
all 2988
imp 2989 89
imp 2176 2990
imp 2991 89
imp 2992 2915
imp 2992 89
imp 2994 1209
imp 2995 89
imp 2993 2996
imp 2997 89
imp 2992 2937
imp 2994 487
imp 3000 89
imp 2999 3001
imp 3002 89
imp 2992 2968
imp 2994 206
imp 3005 89
imp 3004 3006
imp 3007 89
imp 3008 2969
imp 3003 3009
imp 2998 3010
all 3011
all 3012
all 3013
imp 207 3014
imp 2893 3015
all 3016
all 3017
all 3018
imp 1881 435
imp 3020 89
imp 3021 89
imp 393 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 447
all 3031
imp 1909 1283
imp 3033 89
imp 3034 89
imp 393 3035
imp 3036 89
imp 3037 89
all 3038
imp 3039 89
imp 3040 89
all 3041
imp 3042 89
imp 495 1759
all 3044
all 3045
imp 3046 531
imp 3047 89
imp 3048 89
imp 393 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
* 183 1
= 5 3058
imp 3059 89
imp 3057 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3043 3065
all 3066
all 3067
imp 1906 659
all 3069
all 3070
imp 3046 1459
imp 3072 89
imp 3073 89
imp 393 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3057 119
imp 3082 3083
all 3084
all 3085
all 3086
+ 2026 1
= 3088 398
imp 3089 89
all 3090
imp 3091 89
imp 3092 2134
= 2128 491
imp 3094 89
all 3095
imp 3096 89
+ 992 127
= 3098 1604
v n15
= 184 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 1759
all 3105
all 3106
v n13
s 3108
* 3109 5
s 3110
= 1652 3111
imp 3112 89
all 3113
imp 3114 89
* 1 3111
+ 3116 261
= 17 3117
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
imp 3115 3122
imp 3123 89
imp 3124 89
imp 3107 3125
imp 3126 89
imp 3127 89
imp 393 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
v n14
= 184 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 1759
all 3142
all 3143
s 2720
* 3145 5
s 3146
= 260 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 142
= 17 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
imp 3160 89
imp 3144 3161
imp 3162 89
imp 3163 89
imp 393 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
* 59 496
= 3173 17
imp 3174 89
imp 1839 3175
imp 3176 89
imp 3177 89
imp 3172 3178
imp 3179 89
imp 3180 89
imp 3136 3181
imp 3182 89
imp 3183 89
imp 3099 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 3097 3198
imp 3199 89
imp 3093 3200
imp 3201 89
imp 1839 1841
imp 1825 3203
imp 1790 3204
imp 1738 3205
imp 3202 3206
all 3207
all 3208
all 3209
all 3210
all 3211
all 3212
all 3213
imp 1869 659
imp 745 3215
all 3216
all 3217
all 3218
+ 398 261
s 3220
+ 3221 1
= 3222 261
imp 3223 89
all 3224
imp 3225 89
imp 3226 489
= 1597 3220
imp 3228 89
all 3229
imp 3230 89
+ 496 127
= 3232 2818
+ 3137 3108
= 184 3234
imp 3235 89
all 3236
imp 3237 89
imp 3238 1759
all 3239
all 3240
+ 2720 1739
s 3242
* 3243 5
s 3244
= 1652 3245
imp 3246 89
all 3247
imp 3248 89
* 1 3245
+ 3250 261
= 17 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
imp 3258 89
imp 3241 3259
imp 3260 89
imp 3261 89
imp 393 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
= 184 3108
imp 3271 89
all 3272
imp 3273 89
imp 3274 1759
all 3275
all 3276
s 1739
* 3278 5
s 3279
= 260 3280
imp 3281 89
all 3282
imp 3283 89
* 1 3280
+ 3285 142
= 17 3286
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
imp 3284 3291
imp 3292 89
imp 3293 89
imp 3277 3294
imp 3295 89
imp 3296 89
imp 393 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
* 59 491
= 3306 17
imp 3307 89
imp 1839 3308
imp 3309 89
imp 3310 89
imp 3305 3311
imp 3312 89
imp 3313 89
imp 3270 3314
imp 3315 89
imp 3316 89
imp 3233 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 3328 89
all 3329
imp 3330 89
imp 3231 3331
imp 3332 89
imp 3227 3333
imp 3334 89
= 1652 1800
imp 3336 89
all 3337
imp 3338 89
+ 1805 261
= 17 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3339 3345
imp 3346 89
imp 3347 89
imp 1797 3348
imp 3349 89
imp 3350 89
imp 393 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 2022 1759
all 3360
all 3361
= 260 2028
imp 3363 89
all 3364
imp 3365 89
+ 2033 142
= 17 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3366 3372
imp 3373 89
imp 3374 89
imp 3362 3375
imp 3376 89
imp 3377 89
imp 393 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
+ 1604 992
= 184 3387
imp 3388 89
all 3389
imp 3390 89
imp 3391 1759
all 3392
all 3393
+ 496 491
s 3395
* 3396 5
s 3397
= 422 3398
imp 3399 89
all 3400
imp 3401 89
* 1 3398
+ 3403 127
= 17 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3402 3409
imp 3410 89
imp 3411 89
imp 3394 3412
imp 3413 89
imp 3414 89
imp 393 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
* 719 5
= 3424 1
imp 3423 3425
imp 3386 3426
imp 3359 3427
imp 3335 3428
all 3429
all 3430
all 3431
all 3432
all 3433
all 3434
imp 1207 1209
imp 487 1209
imp 1544 1636
imp 3438 89
imp 3439 89
imp 393 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
= 64 17
imp 3449 89
imp 3448 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 2893 1957
imp 1203 3456
imp 3457 89
imp 3455 3458
imp 3459 89
imp 3460 89
imp 3437 3461
imp 3462 89
imp 3463 89
imp 3436 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 2687 3469
imp 2687 89
imp 3471 487
imp 3472 89
imp 3470 3473
imp 3474 89
imp 3475 89
imp 1839 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
all 3484
all 3485
imp 1647 544
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 554 2018
imp 1596 3492
imp 3493 89
imp 3491 3494
imp 3495 89
imp 3496 89
imp 1603 3497
imp 3498 89
imp 3499 89
imp 1602 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 1601 487
imp 2010 544
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 3494
imp 3512 89
imp 3513 89
imp 490 3514
imp 3515 89
imp 3516 89
imp 3506 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 119
imp 3505 3523
all 3524
all 3525
all 3526
all 3527
imp 3448 2212
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 2177 1957
imp 1203 3534
imp 3535 89
imp 3533 3536
imp 3537 89
imp 3538 89
imp 2776 3539
imp 3540 89
imp 3541 89
imp 3436 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 2687 3547
imp 3548 3473
imp 3549 89
imp 1240 2212
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 3536
imp 3556 89
imp 3557 89
imp 2196 3558
imp 3559 89
imp 3560 89
imp 1208 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 2687 3566
imp 3471 206
imp 3568 89
imp 3567 3569
imp 3570 89
imp 3571 119
imp 3550 3572
all 3573
all 3574
all 3575
all 3576
imp 3362 2042
imp 3578 89
imp 3579 89
imp 393 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
= 1 142
imp 459 3589
imp 738 3590
all 3591
imp 3592 89
imp 1203 3593
imp 3594 89
imp 1601 489
imp 487 489
imp 2053 3450
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 2893 2018
imp 1596 3603
imp 3604 89
imp 3602 3605
imp 3606 89
imp 3607 89
imp 3597 3608
imp 3609 89
imp 3610 89
imp 3596 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3595 3616
imp 3595 89
imp 3618 1209
imp 3619 89
imp 3617 3620
imp 3621 89
imp 3622 89
imp 3588 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 1647 3450
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 3605
imp 3634 89
imp 3635 89
imp 3437 3636
imp 3637 89
imp 3638 89
imp 1602 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3595 3644
imp 3618 487
imp 3646 89
imp 3645 3647
imp 3648 89
imp 3649 89
imp 3588 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 119
imp 3628 3656
all 3657
all 3658
all 3659
all 3660
= 422 1800
imp 3662 89
all 3663
imp 3664 89
+ 1805 127
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3665 3671
imp 3672 89
imp 3673 89
imp 1797 3674
imp 3675 89
imp 3676 89
imp 393 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
= 1 261
imp 459 3686
imp 2595 3687
all 3688
imp 3689 89
imp 1596 3690
imp 3691 89
imp 2132 2134
imp 487 2134
imp 1794 2151
all 3695
all 3696
imp 3697 3674
imp 3698 89
imp 3699 89
imp 393 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 3450
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 2893 2222
imp 2176 3714
imp 3715 89
imp 3713 3716
imp 3717 89
imp 3718 89
imp 3694 3719
imp 3720 89
imp 3721 89
imp 3693 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3692 3727
imp 3692 89
imp 3729 489
imp 3730 89
imp 3728 3731
imp 3732 89
imp 3733 89
imp 3685 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
s 1604
= 184 3740
imp 3741 89
all 3742
imp 3743 89
imp 3744 1759
all 3745
all 3746
s 1798
* 3748 5
s 3749
= 422 3750
imp 3751 89
all 3752
imp 3753 89
* 1 3750
+ 3755 127
= 17 3756
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
imp 3754 3761
imp 3762 89
imp 3763 89
imp 3747 3764
imp 3765 89
imp 3766 89
imp 393 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 2165 3450
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 3716
imp 3781 89
imp 3782 89
imp 3597 3783
imp 3784 89
imp 3785 89
imp 2133 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3692 3791
imp 3729 1209
imp 3793 89
imp 3792 3794
imp 3795 89
imp 3796 89
imp 3775 3797
imp 3798 89
imp 3799 89
all 3800
imp 3801 89
= 262 0
imp 3803 487
= 64 1058
imp 3805 89
imp 2010 3806
imp 3807 89
imp 3808 89
all 3809
imp 3810 89
imp 3803 89
imp 3812 2018
imp 1596 3813
imp 3814 89
imp 3811 3815
imp 3816 89
imp 3817 89
imp 3804 3818
imp 3819 89
imp 3820 89
imp 3506 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3595 3826
imp 3618 206
imp 3828 89
imp 3827 3829
imp 3830 89
= 5 25
imp 3831 3832
imp 3802 3833
imp 3739 3834
all 3835
all 3836
all 3837
all 3838
all 3839
imp 1442 89
imp 1971 206
all 3842
imp 3841 3843
all 3844
all 3845
imp 458 89
imp 3847 582
all 3848
all 3849
= 2488 0
imp 3851 487
+ 2815 127
= 64 3853
imp 3854 89
imp 2010 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3851 89
imp 3861 2018
imp 1596 3862
imp 3863 89
imp 3860 3864
imp 3865 89
imp 3866 89
imp 3852 3867
imp 3868 89
imp 3869 89
imp 3506 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3595 3875
imp 3876 3829
imp 3877 89
imp 3878 206
all 3879
imp 785 3880
imp 659 3881
all 3882
all 3883
all 3884
* 1604 992
+ 3886 496
= 184 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 1759
all 3892
all 3893
* 496 491
+ 3895 398
s 3896
* 3897 5
s 3898
= 422 3899
imp 3900 89
all 3901
imp 3902 89
* 1 3899
+ 3904 127
= 17 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
imp 3903 3910
imp 3911 89
imp 3912 89
imp 3894 3913
imp 3914 89
imp 3915 89
imp 393 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 2750 3450
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 2893 2800
imp 2699 3930
imp 3931 89
imp 3929 3932
imp 3933 89
imp 3934 89
imp 3597 3935
imp 3936 89
imp 3937 89
imp 2718 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 2992 3943
imp 3944 2996
imp 3945 89
imp 3946 89
imp 3924 3947
imp 3948 89
imp 3949 89
all 3950
imp 3951 89
= 184 3886
imp 3953 89
all 3954
imp 3955 89
imp 3956 1759
all 3957
all 3958
s 3895
* 3960 5
s 3961
= 422 3962
imp 3963 89
all 3964
imp 3965 89
* 1 3962
+ 3967 127
= 17 3968
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3966 3973
imp 3974 89
imp 3975 89
imp 3959 3976
imp 3977 89
imp 3978 89
imp 393 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 2790 3450
imp 3988 89
imp 3989 89
all 3990
imp 3991 89
imp 3992 3932
imp 3993 89
imp 3994 89
imp 3437 3995
imp 3996 89
imp 3997 89
imp 2775 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 2992 4003
imp 4004 3001
imp 4005 89
imp 4006 89
imp 3987 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 119
imp 3952 4013
all 4014
all 4015
imp 785 4016
all 4017
all 4018
all 4019
imp 953 1620
all 4021
all 4022
imp 4023 1046
imp 4024 89
imp 4025 89
imp 393 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
= 150 0
imp 2132 4035
* 1 142
= 4037 0
imp 4038 4035
+ 992 491
= 184 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 2151
all 4045
all 4046
+ 491 261
s 4048
* 4049 5
s 4050
= 422 4051
imp 4052 89
all 4053
imp 4054 89
* 1 4051
+ 4056 127
= 17 4057
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
imp 4055 4062
imp 4063 89
imp 4064 89
imp 4047 4065
imp 4066 89
imp 4067 89
imp 393 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
= 1295 620
imp 4077 89
imp 4076 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4038 89
imp 4084 2183
imp 2176 4085
imp 4086 89
imp 4083 4087
imp 4088 89
imp 4089 89
imp 4039 4090
imp 4091 89
imp 4092 89
imp 4036 4093
imp 4094 89
imp 4034 4095
imp 2194 4096
imp 2177 4097
imp 2176 4098
all 4099
all 4100
all 4101
all 4102
all 4103
all 4104
= 1652 1546
imp 4106 89
all 4107
imp 4108 89
+ 1551 261
= 17 4110
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
imp 4109 4115
imp 4116 89
imp 4117 89
imp 1623 4118
imp 4119 89
imp 4120 89
imp 393 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
= 1066 0
imp 4130 1209
* 142 398
= 64 4132
imp 4133 89
imp 2790 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4130 89
imp 4140 2800
imp 2699 4141
imp 4142 89
imp 4139 4143
imp 4144 89
imp 4145 89
imp 4131 4146
imp 4147 89
imp 4148 89
imp 2775 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 2711 487
imp 2952 2918
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 2926
imp 4161 89
imp 4162 89
imp 4155 4163
imp 4164 89
imp 4165 89
imp 2938 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
+ 1 127
= 5 4172
imp 4171 4173
imp 4154 4174
imp 4129 4175
all 4176
all 4177
all 4178
imp 2893 4179
imp 553 4180
all 4181
all 4182
all 4183
= 184 51
imp 4185 89
all 4186
imp 4187 89
imp 4188 635
all 4189
all 4190
* 377 5
s 4192
= 422 4193
imp 4194 89
all 4195
imp 4196 89
* 1 4193
+ 4198 127
= 17 4199
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
imp 4197 4204
imp 4205 89
imp 4206 89
imp 4191 4207
imp 4208 89
imp 4209 89
imp 393 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
all 4218
= 2487 0
imp 4220 1209
= 64 2815
imp 4222 89
imp 1647 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4220 89
imp 4229 2018
imp 1596 4230
imp 4231 89
imp 4228 4232
imp 4233 89
imp 4234 89
imp 4221 4235
imp 4236 89
imp 4237 89
imp 1602 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
+ 1 51
= 5 4244
imp 3522 4245
imp 4243 4246
all 4247
all 4248
imp 207 4249
imp 471 4250
all 4251
all 4252
* 1604 1763
= 184 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 1759
all 4259
all 4260
* 496 2026
s 4262
* 4263 5
s 4264
= 422 4265
imp 4266 89
all 4267
imp 4268 89
* 1 4265
+ 4270 127
= 17 4271
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
imp 4269 4276
imp 4277 89
imp 4278 89
imp 4261 4279
imp 4280 89
imp 4281 89
imp 393 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 2717 2134
imp 1794 2736
all 4292
all 4293
imp 4294 3674
imp 4295 89
imp 4296 89
imp 393 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 3450
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 3932
imp 4311 89
imp 4312 89
imp 3694 4313
imp 4314 89
imp 4315 89
imp 4291 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 2992 4321
imp 2994 489
imp 4323 89
imp 4322 4324
imp 4325 89
imp 4326 89
imp 4290 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 3987 3947
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
= 259 0
imp 4338 487
= 64 262
imp 4340 89
imp 2210 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4338 89
imp 4347 2222
imp 2176 4348
imp 4349 89
imp 4346 4350
imp 4351 89
imp 4352 89
imp 4339 4353
imp 4354 89
imp 4355 89
imp 2195 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 3692 4361
imp 3729 206
imp 4363 89
imp 4362 4364
imp 4365 89
+ 8 51
= 17 4367
imp 4366 4368
imp 4337 4369
imp 4332 4370
all 4371
all 4372
all 4373
imp 482 4374
all 4375
all 4376
* 992 496
= 184 4378
imp 4379 89
all 4380
imp 4381 89
imp 4382 1759
all 4383
all 4384
* 491 398
s 4386
* 4387 5
s 4388
= 422 4389
imp 4390 89
all 4391
imp 4392 89
* 1 4389
+ 4394 127
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4393 4400
imp 4401 89
imp 4402 89
imp 4385 4403
imp 4404 89
imp 4405 89
imp 393 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 3797
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 2132 1209
imp 1541 2151
all 4421
all 4422
imp 4423 1636
imp 4424 89
imp 4425 89
imp 393 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 3450
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 3716
imp 4440 89
imp 4441 89
imp 3437 4442
imp 4443 89
imp 4444 89
imp 4420 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 3692 4450
imp 3729 487
imp 4452 89
imp 4451 4453
imp 4454 89
imp 4455 89
imp 1839 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
= 5 42
imp 4461 4462
imp 4419 4463
all 4464
all 4465
all 4466
imp 466 4467
all 4468
imp 1209 206
+ 163 1
= 4471 17
imp 4472 89
imp 2456 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 840 4478
imp 4479 89
imp 4470 4480
imp 4481 89
imp 3588 3947
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 1839 4007
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 4462
imp 4487 4493
all 4494
all 4495
imp 4482 4496
imp 2687 4497
all 4498
all 4499
all 4500
all 2265
imp 4502 89
imp 2477 4503
all 4504
all 4505
all 4506
s 148
+ 4508 1
= 4509 150
imp 4510 89
all 4511
imp 4512 89
imp 123 4513
imp 1315 4514
all 4515
all 4516
all 4517
all 4518
* 17 6
= 422 4520
imp 4521 89
all 4522
imp 4523 89
imp 2477 4524
imp 655 4525
all 4526
all 4527
all 4528
= 4471 142
imp 4530 89
all 4531
imp 4532 89
imp 219 4533
imp 4533 219
imp 4535 89
imp 4534 4536
imp 4537 89
imp 2468 4538
imp 840 4539
all 4540
all 4541
all 4542
all 4543
= 246 491
imp 4545 89
all 4546
imp 4547 89
+ 261 142
s 4549
= 2128 4550
imp 4551 89
all 4552
imp 4553 89
= 398 0
imp 4555 1209
= 7 496
imp 4557 89
all 4558
imp 4559 89
* 491 127
+ 4561 1
= 4562 261
imp 4563 89
imp 4560 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
imp 4548 4569
imp 4570 89
imp 4556 4571
imp 4572 89
imp 4555 487
* 491 17
+ 4575 1
= 4576 142
imp 4577 89
imp 4560 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4548 4583
imp 4584 89
imp 4574 4585
imp 4586 89
imp 4555 206
* 491 5
+ 4589 1
= 4590 398
imp 4591 89
imp 4560 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4548 4597
imp 4598 89
imp 4588 4599
imp 4600 89
s 2812
= 8 4602
imp 4603 89
all 4604
imp 4605 89
imp 4601 4606
imp 4587 4607
imp 4573 4608
imp 4554 4609
imp 4548 4610
all 4611
all 4612
all 4613
all 4614
all 4615
all 4616
all 4617
imp 745 216
imp 132 206
imp 4620 89
imp 4619 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
all 4626
all 4627
= 260 5
imp 4629 89
all 4630
imp 4631 89
imp 1490 4632
imp 1735 4633
imp 1673 4634
imp 730 4635
imp 1596 4636
all 4637
all 4638
all 4639
all 4640
all 4641
imp 1189 659
imp 132 4643
imp 553 4644
all 4645
all 4646
all 4647
= 128 142
imp 4649 89
all 4650
imp 4651 89
= 18 127
imp 4652 4653
imp 147 487
imp 4655 89
imp 4654 4656
imp 4657 89
= 174 142
imp 4659 89
all 4660
imp 4661 89
imp 4662 219
imp 4658 4663
all 4664
all 4665
all 4666
all 4667
imp 734 745
imp 1490 4669
imp 1673 4670
imp 1596 4671
all 4672
all 4673
all 4674
all 4675
all 4676
imp 1109 206
imp 1110 206
= 246 1127
imp 4680 89
all 4681
imp 4682 89
imp 4683 89
imp 1407 4684
imp 4685 89
imp 4686 89
imp 1057 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 1404 4692
imp 471 4693
imp 4694 89
imp 4679 4695
imp 4696 89
imp 4697 89
imp 4678 4698
imp 4699 89
imp 4700 206
all 4701
all 4702
imp 2456 4531
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 840 4708
imp 4709 89
imp 4470 4710
imp 4711 89
imp 4712 119
imp 2468 4713
all 4714
all 4715
all 4716
all 4717
= 2263 0
imp 4719 89
imp 785 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 655 4725
imp 4726 89
imp 1153 4727
imp 4728 89
imp 4729 206
all 4730
all 4731
= 3088 1800
imp 4733 89
all 4734
imp 4735 89
+ 1805 491
= 17 4737
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 4736 4742
imp 4743 89
imp 4744 89
imp 4294 4745
imp 4746 89
imp 4747 89
imp 393 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
= 7 398
imp 4757 89
all 4758
imp 4759 89
+ 2815 1
= 4761 491
imp 4762 89
imp 4760 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 1583 4768
imp 4769 89
imp 2135 4770
imp 4771 89
+ 496 1
= 4773 51
imp 4774 89
all 4775
imp 4776 89
imp 4777 1209
= 378 496
imp 4779 89
all 4780
imp 4781 89
* 5 3108
s 4783
+ 4784 1
= 4785 404
imp 4786 89
all 4787
imp 4788 89
+ 409 4783
= 142 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4789 4795
imp 4796 89
imp 328 4797
imp 1541 4798
all 4799
all 4800
imp 4801 1636
imp 4802 89
imp 4803 89
imp 393 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
= 1652 1211
imp 4813 89
all 4814
imp 4815 89
imp 4816 89
imp 1651 4817
imp 4818 89
imp 4819 89
imp 4812 4820
imp 4821 89
imp 4822 89
all 4823
imp 4824 89
imp 730 4825
imp 4782 4826
imp 4827 89
imp 1603 4828
imp 4829 89
imp 4830 89
imp 4778 4831
imp 4832 89
imp 4777 487
imp 495 4798
all 4835
all 4836
imp 4837 531
imp 4838 89
imp 4839 89
imp 393 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
= 8 496
imp 4849 89
all 4850
imp 4851 89
+ 1798 1
= 4853 1211
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4852 4858
imp 4859 89
imp 4860 89
imp 4848 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4548 4866
imp 4782 4867
imp 4868 89
imp 4574 4869
imp 4870 89
imp 4871 89
imp 4834 4872
imp 4873 89
= 2128 17
imp 4875 89
all 4876
imp 4877 89
= 1597 5
imp 4878 4879
= 25 398
imp 4881 89
all 4882
imp 4883 89
imp 4884 206
imp 4885 89
imp 4880 4886
imp 4887 89
imp 4888 2502
imp 4874 4889
imp 4833 4890
imp 4772 4891
imp 4756 4892
all 4893
all 4894
all 4895
all 4896
all 4897
all 4898
all 4899
all 4900
= 246 398
imp 4902 89
all 4903
imp 4904 89
= 7 491
imp 4906 89
all 4907
imp 4908 89
* 398 142
+ 4910 1
= 4911 261
imp 4912 89
imp 4909 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4905 4918
imp 4919 89
imp 2719 4920
imp 4921 89
= 1652 1027
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 1651 4927
imp 4928 89
imp 4929 89
imp 4434 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
imp 730 4935
imp 2176 4936
imp 4937 89
imp 1603 4938
imp 4939 89
imp 4940 89
imp 4420 4941
imp 4942 89
= 8 398
imp 4944 89
all 4945
imp 4946 89
+ 1058 1
= 4948 1027
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
imp 4947 4953
imp 4954 89
imp 4955 89
imp 2210 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 1583 4961
imp 2176 4962
imp 4963 89
imp 2196 4964
imp 4965 89
imp 4966 89
imp 2195 4967
imp 4968 89
imp 655 656
imp 4678 89
imp 4970 4971
imp 4972 89
imp 4973 2502
imp 4969 4974
imp 4943 4975
imp 4922 4976
all 4977
all 4978
all 4979
all 4980
all 4981
all 4982
= 1597 142
imp 4984 89
all 4985
imp 4986 89
+ 1499 1
= 4988 142
imp 4989 89
imp 4760 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 1583 4995
imp 4996 89
imp 2776 4997
imp 4998 89
imp 2010 1660
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 730 5004
imp 1596 5005
imp 5006 89
imp 490 5007
imp 5008 89
imp 5009 89
imp 3506 5010
imp 5011 89
imp 1601 206
= 260 399
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 734 5018
imp 5019 89
imp 5020 89
imp 4034 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 840 5026
imp 1596 5027
imp 5028 89
imp 4470 5029
imp 5030 89
imp 5031 89
imp 5013 5032
imp 5033 89
imp 5034 4245
imp 5012 5035
imp 4999 5036
imp 4987 5037
imp 1596 5038
all 5039
all 5040
all 5041
all 5042
all 5043
= 48 5
imp 5045 89
all 5046
imp 5047 89
imp 5048 206
all 5049
imp 458 119
imp 1442 5051
all 5052
all 5053
imp 2641 447
all 5055
imp 1109 3843
all 5057
all 5058
= 51 0
imp 5060 487
= 64 51
imp 5062 89
imp 542 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 5060 89
imp 5069 560
imp 553 5070
imp 5071 89
imp 5068 5072
imp 5073 89
imp 5074 89
imp 5061 5075
imp 5076 89
imp 5077 89
imp 488 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 206
all 5084
all 5085
imp 482 5083
imp 5087 578
imp 5088 89
imp 5089 206
all 5090
all 5091
imp 3030 3476
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 206
all 5098
all 5099
= 2713 3221
imp 5101 89
all 5102
imp 5103 89
= 184 2720
imp 5105 89
all 5106
imp 5107 89
imp 5108 1759
all 5109
all 5110
* 3740 5
s 5112
= 422 5113
imp 5114 89
all 5115
imp 5116 89
* 1 5113
+ 5118 127
= 17 5119
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
imp 5117 5124
imp 5125 89
imp 5126 89
imp 5111 5127
imp 5128 89
imp 5129 89
imp 393 5130
imp 5131 89
imp 5132 89
all 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
= 378 992
imp 5139 89
all 5140
imp 5141 89
= 59 1604
imp 5143 89
all 5144
imp 5145 89
= 1 992
imp 459 5147
imp 5146 5148
all 5149
imp 5150 89
imp 5142 5151
imp 5152 89
+ 1604 1
= 5154 51
imp 5155 89
all 5156
imp 5157 89
imp 5158 2711
imp 487 2711
* 5 3100
s 5161
+ 5162 1
= 5163 404
imp 5164 89
all 5165
imp 5166 89
+ 409 5161
= 142 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5167 5173
imp 5174 89
imp 328 5175
imp 1743 5176
all 5177
all 5178
= 422 1765
imp 5180 89
all 5181
imp 5182 89
+ 1770 127
= 17 5184
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
imp 5183 5189
imp 5190 89
imp 5191 89
imp 5179 5192
imp 5193 89
imp 5194 89
imp 393 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 3450
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
= 378 1604
imp 5209 89
all 5210
imp 5211 89
* 1604 1
= 5213 5
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 2893 5218
imp 5212 5219
imp 5220 89
imp 5208 5221
imp 5222 89
imp 5223 89
imp 5160 5224
imp 5225 89
imp 5226 89
imp 5159 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5153 5232
imp 5153 89
imp 5234 2134
imp 5235 89
imp 5233 5236
imp 5237 89
imp 5238 89
imp 5138 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 1762 5192
imp 5245 89
imp 5246 89
imp 393 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5158 2134
imp 1794 5176
all 5257
all 5258
imp 5259 3674
imp 5260 89
imp 5261 89
imp 393 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 3450
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 5221
imp 5276 89
imp 5277 89
imp 3694 5278
imp 5279 89
imp 5280 89
imp 5256 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5153 5286
imp 5234 489
imp 5288 89
imp 5287 5289
imp 5290 89
imp 5291 89
imp 5255 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5158 489
imp 2022 5176
all 5299
all 5300
imp 5301 2042
imp 5302 89
imp 5303 89
imp 393 5304
imp 5305 89
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 3450
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 5221
imp 5318 89
imp 5319 89
imp 3597 5320
imp 5321 89
imp 5322 89
imp 5298 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5153 5328
imp 5234 1209
imp 5330 89
imp 5329 5331
imp 5332 89
imp 5333 89
imp 3685 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 4777 206
imp 953 4798
all 5341
all 5342
imp 5343 1046
imp 5344 89
imp 5345 89
imp 393 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 4861
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 4548 5359
imp 4782 5360
imp 5361 89
imp 4588 5362
imp 5363 89
imp 5364 89
imp 5340 5365
imp 5366 89
+ 2812 5
= 143 5368
imp 5369 89
all 5370
imp 5371 89
imp 5367 5372
imp 5339 5373
imp 5297 5374
imp 5244 5375
imp 5104 5376
all 5377
all 5378
all 5379
all 5380
all 5381
all 5382
all 5383
imp 466 5384
all 5385
= 1652 142
imp 5387 89
all 5388
imp 5389 89
imp 5390 1209
= 143 261
imp 5392 89
all 5393
imp 5394 89
+ 491 127
= 5396 496
= 1652 3280
imp 5398 89
all 5399
imp 5400 89
+ 3285 261
= 17 5402
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
imp 5401 5407
imp 5408 89
imp 5409 89
imp 3277 5410
imp 5411 89
imp 5412 89
imp 393 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
= 260 5113
imp 5422 89
all 5423
imp 5424 89
+ 5118 142
= 17 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
imp 5433 89
imp 5111 5434
imp 5435 89
imp 5436 89
imp 393 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
* 59 398
= 5446 17
imp 5447 89
imp 1839 5448
imp 5449 89
imp 5450 89
imp 5445 5451
imp 5452 89
imp 5453 89
imp 5421 5454
imp 5455 89
imp 5456 89
imp 5397 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5395 5471
imp 5472 89
imp 5391 5473
imp 5474 89
imp 2790 544
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 554 2800
imp 2699 5481
imp 5482 89
imp 5480 5483
imp 5484 89
imp 5485 89
imp 1603 5486
imp 5487 89
imp 5488 89
imp 2775 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 2992 5494
imp 5495 3001
imp 5496 89
imp 2132 206
imp 2134 206
imp 953 2151
all 5500
all 5501
imp 5502 1046
imp 5503 89
imp 5504 89
imp 393 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 4956
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 1583 5518
imp 2176 5519
imp 5520 89
imp 5499 5521
imp 5522 89
imp 5523 89
imp 5498 5524
imp 5525 89
imp 5526 123
imp 5497 5527
imp 5475 5528
all 5529
all 5530
all 5531
all 5532
all 5533
all 5534
imp 4034 1651
imp 5497 5536
imp 5475 5537
all 5538
all 5539
all 5540
imp 655 5541
all 5542
all 5543
all 5544
* 377 261
s 5546
+ 5547 1
= 5548 261
imp 5549 89
all 5550
imp 5551 89
imp 5552 1209
= 1597 5546
imp 5554 89
all 5555
imp 5556 89
* 377 496
= 3232 5558
* 377 3108
= 184 5560
imp 5561 89
all 5562
imp 5563 89
imp 5564 1759
all 5565
all 5566
* 377 1739
s 5568
* 5569 5
s 5570
= 1652 5571
imp 5572 89
all 5573
imp 5574 89
* 1 5571
+ 5576 261
= 17 5577
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 5575 5582
imp 5583 89
imp 5584 89
imp 5567 5585
imp 5586 89
imp 5587 89
imp 393 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 3305 5451
imp 5597 89
imp 5598 89
imp 5596 5599
imp 5600 89
imp 5601 89
imp 5559 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5557 5616
imp 5617 89
imp 5553 5618
imp 5619 89
imp 3595 3505
imp 5621 3647
imp 5622 89
= 8 5546
imp 5624 89
all 5625
imp 5626 89
imp 1167 5627
imp 5623 5628
imp 5620 5629
imp 1583 5630
all 5631
all 5632
all 5633
all 5634
all 5635
= 378 282
imp 5637 89
all 5638
imp 5639 89
= 59 259
imp 5641 89
all 5642
imp 5643 89
= 1 282
imp 459 5645
imp 5644 5646
all 5647
imp 5648 89
imp 5640 5649
imp 5650 89
* 5 183
= 1 5652
imp 5651 5653
imp 5651 89
imp 5655 460
imp 5656 89
imp 5654 5657
imp 5658 89
imp 5659 123
all 5660
all 5661
all 5662
imp 4632 1735
imp 1490 5664
imp 1673 5665
imp 730 5666
all 5667
all 5668
all 5669
all 5670
all 5671
= 184 377
imp 5673 89
all 5674
imp 5675 89
imp 5676 512
all 5677
all 5678
s 377
* 5680 5
s 5681
= 422 5682
imp 5683 89
all 5684
imp 5685 89
* 1 5682
+ 5687 127
= 17 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5686 5693
imp 5694 89
imp 5695 89
imp 5679 5696
imp 5697 89
imp 5698 89
imp 393 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
= 422 5
imp 5708 89
all 5709
imp 5710 89
imp 5390 487
* 59 261
= 5713 17
imp 5714 89
imp 1839 5715
imp 5716 89
imp 5717 89
imp 5445 5718
imp 5719 89
imp 5720 89
imp 5421 5721
imp 5722 89
imp 5723 89
imp 5397 5724
imp 5725 89
imp 5726 89
all 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5395 5738
imp 5739 89
imp 5712 5740
imp 5741 89
imp 2952 1945
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 1951 2800
imp 2699 5748
imp 5749 89
imp 5747 5750
imp 5751 89
imp 5752 89
imp 1210 5753
imp 5754 89
imp 5755 89
imp 2938 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 2992 5761
imp 5762 3006
imp 5763 89
imp 5764 1398
imp 5742 5765
all 5766
all 5767
imp 5711 5768
imp 5707 5769
all 5770
all 5771
all 5772
all 5773
imp 5707 5711
all 5775
imp 1315 487
+ 398 127
= 5778 491
= 1652 5113
imp 5780 89
all 5781
imp 5782 89
+ 5118 261
= 17 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5783 5789
imp 5790 89
imp 5791 89
imp 5111 5792
imp 5793 89
imp 5794 89
imp 393 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
= 260 1765
imp 5804 89
all 5805
imp 5806 89
+ 1770 142
= 17 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5807 5813
imp 5814 89
imp 5815 89
imp 1762 5816
imp 5817 89
imp 5818 89
imp 393 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 5718
imp 5828 89
imp 5829 89
imp 5803 5830
imp 5831 89
imp 5832 89
imp 5779 5833
imp 5834 89
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
all 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 4652 5847
imp 5848 89
imp 5777 5849
imp 5850 89
imp 2210 1945
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 1951 2222
imp 2176 5857
imp 5858 89
imp 5856 5859
imp 5860 89
imp 5861 89
imp 1210 5862
imp 5863 89
imp 5864 89
imp 2195 5865
imp 5866 89
imp 5867 89
all 5868
imp 5869 89
imp 3692 5870
imp 5871 4364
imp 5872 89
imp 5873 1398
imp 5851 5874
all 5875
all 5876
imp 5776 5877
all 5878
all 5879
all 5880
+ 710 1
= 5882 17
imp 5883 89
all 5884
imp 5885 89
* 6 6
= 184 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5886 5892
imp 5893 89
imp 5894 5891
all 5895
all 5896
* 261 261
+ 5898 1
* 377 398
= 5899 5900
imp 5901 89
all 5902
imp 5903 89
s 5900
+ 5905 1
* 262 262
= 5906 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5904 5912
imp 5913 89
= 5906 398
imp 5915 89
all 5916
imp 5917 89
imp 5918 1209
= 2128 5900
imp 5920 89
all 5921
imp 5922 89
* 377 992
= 3098 5924
* 377 3137
= 184 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 1759
all 5931
all 5932
* 377 2720
s 5934
* 5935 5
s 5936
= 1652 5937
imp 5938 89
all 5939
imp 5940 89
* 1 5937
+ 5942 261
= 17 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5941 5948
imp 5949 89
imp 5950 89
imp 5933 5951
imp 5952 89
imp 5953 89
imp 393 5954
imp 5955 89
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 3172 5451
imp 5963 89
imp 5964 89
imp 5962 5965
imp 5966 89
imp 5967 89
imp 5925 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5923 5982
imp 5983 89
imp 5919 5984
imp 5985 89
imp 3595 734
imp 1167 5987
imp 5623 5988
imp 5986 5989
imp 5390 5990
imp 5914 5991
all 5992
all 5993
all 5994
all 5995
all 5996
all 5997
v n16
* 377 5999
* 5 6000
s 6001
+ 6002 1
= 6003 404
imp 6004 89
all 6005
imp 6006 89
+ 409 6001
= 142 6008
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 6007 6013
imp 6014 89
imp 328 6015
imp 3141 6016
all 6017
all 6018
= 422 3147
imp 6020 89
all 6021
imp 6022 89
+ 3152 127
= 17 6024
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
imp 6023 6029
imp 6030 89
imp 6031 89
imp 6019 6032
imp 6033 89
imp 6034 89
imp 393 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
= 1597 1408
imp 6044 89
all 6045
imp 6046 89
imp 6043 6047
all 6048
= 5154 992
imp 6050 89
all 6051
imp 6052 89
= 143 4589
imp 6054 89
all 6055
imp 6056 89
imp 6053 6057
imp 6058 89
imp 6049 6059
imp 6060 89
imp 6053 89
hyp
imp 6043 89
all 6064
v n17
* 377 6066
* 5 6067
s 6068
+ 6069 1
= 6070 404
imp 6071 89
all 6072
imp 6073 89
+ 409 6068
= 142 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6074 6080
imp 6081 89
imp 328 6082
imp 953 6083
all 6084
all 6085
imp 6086 1046
imp 6087 89
imp 6088 89
imp 393 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
* 377 1604
spec 1104 6101 6063
spec 6100 496 6102
* 496 17
= 1597 6104
imp 6105 89
all 6106
imp 6107 89
+ 1408 1
= 6109 6104
imp 6110 89
all 6111
imp 6112 89
= 2128 2615
imp 6114 89
all 6115
imp 6116 89
+ 2615 1
= 6118 5
imp 6119 89
all 6120
imp 6121 89
= 2128 5
imp 6123 89
all 6124
imp 6125 89
imp 6122 6126
imp 6117 6127
= 2713 17
imp 6129 89
all 6130
imp 6131 89
= 2713 5
imp 6133 89
all 6134
imp 6135 89
imp 123 6136
imp 6132 6137
all 6138
spec 140 142 6063
spec 6139 64 6140
spec 6128 4589 6141
imp 3104 6083
all 6143
all 6144
= 422 3111
imp 6146 89
all 6147
imp 6148 89
+ 3116 127
= 17 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6149 6155
imp 6156 89
imp 6157 89
imp 6145 6158
imp 6159 89
imp 6160 89
imp 393 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
= 2128 1127
imp 6170 89
all 6171
imp 6172 89
imp 6169 6173
spec 6174 1 6063
mp 6043 6175 6063
mp 6047 6142 6176
= 25 17
imp 6178 89
all 6179
imp 6180 89
= 25 992
imp 6182 89
all 6183
imp 6184 89
* 992 5
= 6118 6186
imp 6187 89
all 6188
imp 6189 89
imp 136 6190
imp 6185 6191
= 128 1604
imp 6193 89
all 6194
imp 6195 89
* 1604 5
= 2457 6197
imp 6198 89
all 6199
imp 6200 89
imp 123 6201
imp 6196 6202
all 6203
spec 172 1 6063
spec 171 491 6205
spec 6204 5 6206
spec 6192 5 6207
imp 3104 6016
all 6209
all 6210
+ 3740 1
= 6212 3111
imp 6213 89
all 6214
imp 6215 89
+ 3116 1604
= 17 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6216 6222
imp 6223 89
imp 6224 89
imp 6211 6225
imp 6226 89
imp 6227 89
imp 393 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
= 5154 1739
imp 6237 89
all 6238
imp 6239 89
= 246 5934
imp 6241 89
all 6242
imp 6243 89
= 246 5560
imp 6245 89
all 6246
imp 6247 89
+ 1739 1
= 6249 2720
imp 6250 89
all 6251
imp 6252 89
= 260 3111
imp 6254 89
all 6255
imp 6256 89
+ 3116 142
= 17 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6257 6263
imp 6264 89
imp 6265 89
imp 6145 6266
imp 6267 89
imp 6268 89
imp 393 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
= 184 5999
imp 6278 89
all 6279
imp 6280 89
imp 6281 6083
all 6282
all 6283
s 3137
* 6285 5
s 6286
= 422 6287
imp 6288 89
all 6289
imp 6290 89
* 1 6287
+ 6292 127
= 17 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6291 6298
imp 6299 89
imp 6300 89
imp 6284 6301
imp 6302 89
imp 6303 89
imp 393 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 123
imp 6277 6313
imp 6253 6314
imp 6248 6315
= 246 5926
imp 6317 89
all 6318
imp 6319 89
+ 2720 1
= 6321 3108
imp 6322 89
all 6323
imp 6324 89
v n18
* 377 6326
* 5 6327
s 6328
+ 6329 1
= 6330 404
imp 6331 89
all 6332
imp 6333 89
+ 409 6328
= 142 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6334 6340
imp 6341 89
imp 328 6342
imp 6281 6343
all 6344
all 6345
= 260 6287
imp 6347 89
all 6348
imp 6349 89
+ 6292 142
= 17 6351
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
imp 6350 6356
imp 6357 89
imp 6358 89
imp 6346 6359
imp 6360 89
imp 6361 89
imp 393 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
= 184 6066
imp 6371 89
all 6372
imp 6373 89
imp 6374 6343
all 6375
all 6376
s 3100
* 6378 5
s 6379
= 422 6380
imp 6381 89
all 6382
imp 6383 89
* 1 6380
+ 6385 127
= 17 6386
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
imp 6384 6391
imp 6392 89
imp 6393 89
imp 6377 6394
imp 6395 89
imp 6396 89
imp 393 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 123
imp 6370 6406
imp 6325 6407
imp 6320 6408
all 6409
* 377 3100
= 246 6411
imp 6412 89
all 6413
imp 6414 89
+ 3108 1
= 6416 127
imp 6417 89
all 6418
imp 6419 89
v n19
* 377 6421
* 5 6422
s 6423
+ 6424 1
= 6425 404
imp 6426 89
all 6427
imp 6428 89
+ 409 6423
= 142 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6429 6435
imp 6436 89
imp 328 6437
imp 6374 6438
all 6439
all 6440
= 260 6380
imp 6442 89
all 6443
imp 6444 89
+ 6385 142
= 17 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6445 6451
imp 6452 89
imp 6453 89
imp 6441 6454
imp 6455 89
imp 6456 89
imp 393 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 495 6438
all 6466
all 6467
imp 6468 531
imp 6469 89
imp 6470 89
imp 393 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
all 6477
imp 6478 89
imp 6479 123
imp 6465 6480
imp 6420 6481
imp 6415 6482
all 6483
all 6484
= 246 6000
imp 6486 89
all 6487
imp 6488 89
v n20
* 377 6490
* 5 6491
s 6492
+ 6493 1
= 6494 404
imp 6495 89
all 6496
imp 6497 89
+ 409 6492
= 142 6499
imp 6500 89
all 6501
imp 6502 89
imp 6503 89
imp 6498 6504
imp 6505 89
imp 328 6506
imp 1541 6507
all 6508
all 6509
imp 6510 1560
imp 6511 89
imp 6512 89
imp 393 6513
imp 6514 89
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
all 6519
imp 6520 89
imp 495 6507
all 6522
all 6523
imp 6524 531
imp 6525 89
imp 6526 89
imp 393 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 123
imp 6521 6536
imp 147 6537
imp 6489 6538
all 6539
all 6540
all 6541
spec 1591 5568 6063
spec 6542 992 6543
spec 6485 1604 6544
spec 6410 1 6545
spec 6316 491 6546
= 246 2720
imp 6548 89
all 6549
imp 6550 89
= 246 377
imp 6552 89
all 6553
imp 6554 89
= 246 4192
imp 6556 89
all 6557
imp 6558 89
imp 659 6559
imp 6555 6560
spec 666 377 6063
spec 6561 1739 6562
spec 250 51 6063
mp 6555 6563 6564
mp 6551 6565 6063
mp 6244 6547 6566
= 6212 1739
imp 6568 89
all 6569
imp 6570 89
= 5154 3740
imp 6572 89
all 6573
imp 6574 89
= 6249 3278
imp 6576 89
all 6577
imp 6578 89
+ 3278 1
= 6580 5
imp 6581 89
all 6582
imp 6583 89
= 6249 5
imp 6585 89
all 6586
imp 6587 89
imp 6584 6588
imp 6579 6589
= 6321 17
imp 6591 89
all 6592
imp 6593 89
= 6321 5
imp 6595 89
all 6596
imp 6597 89
imp 123 6598
imp 6594 6599
all 6600
spec 140 992 6063
spec 6601 1763 6602
spec 6590 1604 6603
spec 117 992 6063
mp 6575 6604 6605
= 6249 1604
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6598 89
= 7 2720
imp 6613 89
all 6614
imp 6615 89
imp 6612 6616
spec 257 1604 6063
spec 6617 992 6618
mp 6611 6619 6063
mp 6571 6606 6620
mp 6240 6567 6621
mp 6043 6622 6063
mp 6236 6623 6063
mp 4852 6208 6624
spec 107 5 6063
mp 6181 6625 6626
mp 6113 6177 6627
mp 6108 6063 6628
intro 6629
gen 6630
mp 6065 6103 6631
intro 6632
dne 6633
mp 6057 6063 6634
intro 6635
mp 6053 6063 6063
mp 6057 6063 6637
intro 6638
mp 6062 6636 6639
intro 6640
dne 6641
intro 6642
mp 6058 6063 6063
intro 6644
intro 6645
mp 6060 6063 6646
intro 6647
dne 6648
mp 6058 6643 6649
intro 6650
mp 6049 6063 6063
intro 6652
intro 6653
mp 6060 6063 6654
intro 6655
dne 6656
mp 6049 6651 6657
intro 6658
* 1763 17
s 6660
= 7 6661
imp 6662 89
all 6663
imp 6664 89
* 1 6661
+ 6666 5
= 127 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
imp 6665 6672
imp 6673 89
s 1763
* 6675 261
s 6676
= 260 6677
imp 6678 89
all 6679
imp 6680 89
* 1 6677
+ 6682 142
= 398 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6681 6688
imp 6689 89
+ 992 1
= 6691 992
imp 6692 89
all 6693
imp 6694 89
= 5154 1604
imp 6696 89
all 6697
imp 6698 89
s 3740
* 6700 398
s 6701
= 1652 6702
imp 6703 89
all 6704
imp 6705 89
* 1 6702
+ 6707 261
= 491 6708
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 6706 6713
imp 6714 89
* 3740 127
s 6716
= 7 6717
imp 6718 89
all 6719
imp 6720 89
* 1 6717
+ 6722 5
= 142 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6721 6728
imp 6729 89
= 2128 1408
imp 6731 89
all 6732
imp 6733 89
imp 6169 6734
all 6735
* 496 5
= 1597 6737
imp 6738 89
all 6739
imp 6740 89
imp 6610 6741
imp 6742 89
imp 6736 6743
imp 6744 89
imp 6730 6745
imp 6715 6746
imp 6699 6747
= 6249 1739
imp 6749 89
all 6750
imp 6751 89
s 3278
* 6753 491
s 6754
= 184 6755
imp 6756 89
all 6757
imp 6758 89
* 1 6755
+ 6760 17
= 496 6761
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 6759 6766
imp 6767 89
* 3278 142
s 6769
= 7 6770
imp 6771 89
all 6772
imp 6773 89
* 1 6770
+ 6775 5
= 261 6776
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 6774 6781
imp 6782 89
imp 6346 6301
imp 6784 89
imp 6785 89
imp 393 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
= 128 1408
imp 6795 89
all 6796
imp 6797 89
imp 6794 6798
all 6799
= 6321 1739
imp 6801 89
all 6802
imp 6803 89
= 25 6186
imp 6805 89
all 6806
imp 6807 89
imp 6804 6808
imp 6809 89
imp 6800 6810
imp 6811 89
imp 6783 6812
imp 6768 6813
imp 6752 6814
all 6815
= 128 2720
imp 6817 89
all 6818
imp 6819 89
* 1366 496
s 6821
= 184 6822
imp 6823 89
all 6824
imp 6825 89
* 1 6822
+ 6827 17
= 992 6828
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
imp 6826 6833
imp 6834 89
= 7 750
imp 6836 89
all 6837
imp 6838 89
* 1 750
+ 6840 5
= 398 6841
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
imp 6839 6846
imp 6847 89
imp 1541 6438
all 6849
all 6850
imp 6851 1636
imp 6852 89
imp 6853 89
imp 393 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 6798
all 6863
= 25 6197
imp 6865 89
all 6866
imp 6867 89
imp 6420 6868
imp 6869 89
imp 6864 6870
imp 6871 89
imp 6848 6872
imp 6835 6873
imp 6820 6874
all 6875
all 6876
= 422 2720
imp 6878 89
all 6879
imp 6880 89
s 1366
* 6882 496
s 6883
= 184 6884
imp 6885 89
all 6886
imp 6887 89
* 1 6884
+ 6889 17
= 992 6890
imp 6891 89
all 6892
imp 6893 89
imp 6894 89
imp 6888 6895
imp 6896 89
* 1366 261
s 6898
= 7 6899
imp 6900 89
all 6901
imp 6902 89
* 1 6899
+ 6904 5
= 398 6905
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
imp 6903 6910
imp 6911 89
= 184 1798
imp 6913 89
all 6914
imp 6915 89
imp 6916 6438
all 6917
all 6918
s 1058
* 6920 5
s 6921
= 422 6922
imp 6923 89
all 6924
imp 6925 89
* 1 6922
+ 6927 127
= 17 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6926 6933
imp 6934 89
imp 6935 89
imp 6919 6936
imp 6937 89
imp 6938 89
imp 393 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
imp 6947 6798
all 6948
= 6416 282
imp 6950 89
all 6951
imp 6952 89
imp 6953 6868
imp 6954 89
imp 6949 6955
imp 6956 89
imp 6912 6957
imp 6897 6958
imp 6881 6959
all 6960
all 6961
imp 6877 6962
all 6963
= 2 1739
imp 6965 89
all 6966
imp 6967 89
* 377 491
s 6969
= 184 6970
imp 6971 89
all 6972
imp 6973 89
* 1 6970
+ 6975 17
= 496 6976
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 6974 6981
imp 6982 89
* 51 142
s 6984
= 7 6985
imp 6986 89
all 6987
imp 6988 89
* 1 6985
+ 6990 5
= 261 6991
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
imp 6989 6996
imp 6997 89
imp 397 6343
all 6999
all 7000
imp 7001 435
imp 7002 89
imp 7003 89
imp 393 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 6798
all 7013
= 6321 0
imp 7015 89
all 7016
imp 7017 89
imp 7018 6808
imp 7019 89
imp 7014 7020
imp 7021 89
imp 6998 7022
imp 6983 7023
imp 6968 7024
all 7025
all 7026
ind 6877
= 2 51
imp 7029 89
all 7030
imp 7031 89
imp 7032 1209
= 2720 0
imp 7034 1209
* 5 0
s 7036
+ 7037 1
= 7038 404
imp 7039 89
all 7040
imp 7041 89
+ 409 7036
= 142 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7042 7048
imp 7049 89
imp 328 7050
imp 1541 7051
all 7052
all 7053
imp 7054 1636
imp 7055 89
imp 7056 89
imp 393 7057
imp 7058 89
imp 7059 89
all 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
= 64 3108
imp 7066 89
imp 7065 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7034 89
imp 5048 89
imp 7073 7074
imp 589 7075
imp 7076 89
imp 7072 7077
imp 7078 89
imp 7079 89
imp 7035 7080
imp 7081 89
imp 7082 89
imp 7033 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 595 7088
imp 596 487
imp 7090 89
imp 7089 7091
imp 7092 89
imp 953 7051
all 7094
all 7095
imp 7096 1046
imp 7097 89
imp 7098 89
imp 393 7099
imp 7100 89
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
+ 380 1
s 5924
= 7108 7109
imp 7110 89
all 7111
imp 7112 89
* 1 7109
+ 7114 379
= 1604 7115
imp 7116 89
all 7117
imp 7118 89
imp 7119 89
imp 7113 7120
imp 7121 89
imp 7122 89
imp 7107 7123
imp 7124 89
imp 7125 89
imp 7093 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
* 51 491
s 7134
= 378 7135
imp 7136 89
all 7137
imp 7138 89
* 1 7135
+ 7140 51
= 496 7141
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
imp 7139 7146
imp 7147 89
= 246 3278
imp 7149 89
all 7150
imp 7151 89
= 246 3145
imp 7153 89
all 7154
imp 7155 89
* 51 496
s 7157
= 7 7158
imp 7159 89
all 7160
imp 7161 89
* 1 7158
+ 7163 5
= 992 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 89
imp 7162 7169
imp 7170 89
= 3108 0
imp 7172 1209
= 64 3137
imp 7174 89
imp 7065 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7172 89
imp 7181 7074
imp 589 7182
imp 7183 89
imp 7180 7184
imp 7185 89
imp 7186 89
imp 7173 7187
imp 7188 89
imp 7189 89
imp 7033 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 595 7195
imp 7196 7091
imp 7197 89
s 163
+ 7199 1
s 6101
= 7200 7201
imp 7202 89
all 7203
imp 7204 89
* 1 7201
+ 7206 163
= 1739 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7205 7212
imp 7213 89
imp 7214 89
imp 7107 7215
imp 7216 89
imp 7217 89
imp 7198 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7171 7226
imp 7156 7227
= 184 3109
imp 7229 89
all 7230
imp 7231 89
* 183 992
s 7233
= 7 7234
imp 7235 89
all 7236
imp 7237 89
* 1 7234
+ 7239 5
= 1604 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7238 7245
imp 7246 89
= 3137 0
imp 7248 1209
= 64 3100
imp 7250 89
imp 1647 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7248 89
imp 7257 2018
imp 1596 7258
imp 7259 89
imp 7256 7260
imp 7261 89
imp 7262 89
imp 7249 7263
imp 7264 89
imp 7265 89
imp 1602 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
imp 3595 7271
imp 7272 3647
imp 7273 89
* 1069 1739
s 7275
= 7200 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 163
= 2720 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
imp 7289 89
imp 1167 7290
imp 7291 89
imp 7292 89
imp 7274 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7247 7301
imp 7232 7302
all 7303
spec 7304 0 6063
spec 7228 51 7305
spec 250 1604 6063
mp 7152 7306 7307
mp 7148 7308 6063
imp 397 6438
all 7310
all 7311
imp 7312 435
imp 7313 89
imp 7314 89
imp 393 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
= 143 1127
imp 7324 89
all 7325
imp 7326 89
imp 7323 7327
all 7328
= 6416 0
imp 7330 89
all 7331
imp 7332 89
* 1604 17
= 128 7334
imp 7335 89
all 7336
imp 7337 89
imp 7333 7338
imp 7339 89
imp 7329 7340
imp 7341 89
imp 397 6507
all 7343
all 7344
imp 7345 435
imp 7346 89
imp 7347 89
imp 393 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
= 1597 1168
imp 7357 89
all 7358
imp 7359 89
imp 7356 7360
all 7361
+ 3137 1
= 7363 0
imp 7364 89
all 7365
imp 7366 89
* 1739 127
= 143 7368
imp 7369 89
all 7370
imp 7371 89
imp 7367 7372
imp 7373 89
imp 7362 7374
imp 7375 89
= 142 1295
= 261 1
imp 7378 6126
spec 125 142 6063
spec 7379 1295 7380
= 51 1
* 5 51
= 7383 59
= 260 7135
imp 7385 89
all 7386
imp 7387 89
+ 7140 142
= 496 7389
imp 7390 89
all 7391
imp 7392 89
imp 7393 89
imp 7388 7394
imp 7395 89
= 1652 7158
imp 7397 89
all 7398
imp 7399 89
+ 7163 261
= 992 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7400 7406
imp 7407 89
= 142 1
imp 7171 7409
imp 7408 7410
* 51 992
s 7412
= 184 7413
imp 7414 89
all 7415
imp 7416 89
* 1 7413
+ 7418 17
= 1604 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 7417 7424
imp 7425 89
= 7 7413
imp 7427 89
all 7428
imp 7429 89
+ 7418 5
= 1604 7431
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
imp 7430 7436
imp 7437 89
imp 7438 119
imp 7426 7439
all 7440
* 282 1604
s 7442
= 184 7443
imp 7444 89
all 7445
imp 7446 89
* 1 7443
+ 7448 17
= 1739 7449
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 7447 7454
imp 7455 89
= 7 7443
imp 7457 89
all 7458
imp 7459 89
+ 7448 5
= 1739 7461
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
imp 7460 7466
imp 7467 89
imp 7468 119
imp 7456 7469
all 7470
all 7471
= 2720 350
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
imp 348 7477
imp 7478 89
= 2720 362
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
imp 361 7484
imp 7485 89
imp 7486 119
imp 7479 7487
all 7488
all 7489
all 7490
spec 375 491 6063
spec 7491 398 7492
spec 7472 0 7493
spec 7441 127 7494
spec 7411 51 7495
mp 7396 7496 6063
mp 7148 7497 6063
refl 127
law 7499
subst 3589 127 51 7498 7500
refl 52
law 7502
subst 7384 51 127 7501 7503
= 1 7383
spec 53 1 6063
subst 7505 52 1 7506 7503
subst 119 52 1295 7504 7507
v n21
* 377 7509
* 5 7510
s 7511
+ 7512 1
= 7513 404
imp 7514 89
all 7515
imp 7516 89
+ 409 7511
= 142 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7517 7523
imp 7524 89
imp 328 7525
imp 397 7526
all 7527
all 7528
imp 7529 435
imp 7530 89
imp 7531 89
imp 393 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 447
spec 449 6411 6063
spec 7541 1 7542
mp 7356 7543 6063
refl 1
law 7545
subst 460 1 51 7544 7546
subst 7382 1 1295 7508 7547
* 51 17
= 7549 1
imp 397 7051
all 7551
all 7552
= 260 380
imp 7554 89
all 7555
imp 7556 89
+ 385 142
= 17 7558
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 7557 7563
imp 7564 89
imp 7565 89
imp 7553 7566
imp 7567 89
imp 7568 89
imp 393 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 7574 89
all 7575
imp 7576 89
imp 7553 435
imp 7578 89
imp 7579 89
imp 393 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
imp 7588 447
spec 449 0 6063
spec 7589 5 7590
imp 858 7051
all 7592
all 7593
* 282 5
s 7595
= 1652 7596
imp 7597 89
all 7598
imp 7599 89
* 1 7596
+ 7601 261
= 17 7602
imp 7603 89
all 7604
imp 7605 89
imp 7606 89
imp 7600 7607
imp 7608 89
imp 7609 89
imp 7594 7610
imp 7611 89
imp 7612 89
imp 393 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7032 489
imp 7172 489
imp 2022 7051
all 7624
all 7625
imp 7626 2042
imp 7627 89
imp 7628 89
imp 393 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7637 7175
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
imp 7642 7184
imp 7643 89
imp 7644 89
imp 7623 7645
imp 7646 89
imp 7647 89
imp 7622 7648
imp 7649 89
imp 7650 89
all 7651
imp 7652 89
imp 595 7653
imp 596 1209
imp 7655 89
imp 7654 7656
imp 7657 89
imp 7032 487
imp 7248 487
imp 495 7051
all 7661
all 7662
imp 7663 531
imp 7664 89
imp 7665 89
imp 393 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 7251
imp 7675 89
imp 7676 89
all 7677
imp 7678 89
imp 7257 7074
imp 589 7680
imp 7681 89
imp 7679 7682
imp 7683 89
imp 7684 89
imp 7660 7685
imp 7686 89
imp 7687 89
imp 7659 7688
imp 7689 89
imp 7690 89
all 7691
imp 7692 89
imp 595 7693
imp 596 206
imp 7695 89
imp 7694 7696
imp 7697 89
imp 7698 206
= 3100 0
imp 7700 487
= 64 5999
imp 7702 89
imp 542 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
imp 7700 89
imp 7709 560
imp 553 7710
imp 7711 89
imp 7708 7712
imp 7713 89
imp 7714 89
imp 7701 7715
imp 7716 89
imp 7717 89
imp 488 7718
imp 7719 89
imp 7720 89
all 7721
imp 7722 89
imp 482 7723
imp 7724 578
imp 7725 89
imp 7726 206
all 7727
imp 467 7728
spec 584 2720 6063
spec 7729 0 7730
mp 596 7731 6063
spec 7699 17 7732
mp 7658 7733 6063
subst 7621 17 0 7734 6063
mp 7577 7591 7735
spec 56 5 6063
subst 7550 5 51 7736 7737
s 7549
+ 7739 1
= 7740 7201
imp 7741 89
all 7742
imp 7743 89
+ 7206 7549
= 1739 7745
imp 7746 89
all 7747
imp 7748 89
imp 7749 89
imp 7744 7750
imp 7751 89
= 1652 7201
imp 7753 89
all 7754
imp 7755 89
+ 7206 261
= 1739 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7756 7762
imp 7763 89
= 4948 5569
imp 7765 89
all 7766
imp 7767 89
* 1 5569
+ 7769 398
= 2720 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7768 7775
imp 7776 89
= 7 5569
imp 7778 89
all 7779
imp 7780 89
+ 7769 5
= 2720 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7781 7787
imp 7788 89
imp 7789 7378
imp 7777 7790
= 184 5935
imp 7792 89
all 7793
imp 7794 89
* 1 5935
+ 7796 17
= 3108 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 7795 7802
imp 7803 89
= 7 5935
imp 7805 89
all 7806
imp 7807 89
+ 7796 5
= 3108 7809
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 7808 7814
imp 7815 89
imp 7816 119
imp 7804 7817
all 7818
* 282 3108
s 7820
= 184 7821
imp 7822 89
all 7823
imp 7824 89
* 1 7821
+ 7826 17
= 3137 7827
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 7825 7832
imp 7833 89
= 7 7821
imp 7835 89
all 7836
imp 7837 89
+ 7826 5
= 3137 7839
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
imp 7838 7844
imp 7845 89
imp 7846 119
imp 7834 7847
all 7848
all 7849
= 3100 350
imp 7851 89
all 7852
imp 7853 89
imp 7854 89
imp 348 7855
imp 7856 89
= 3100 362
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 361 7862
imp 7863 89
imp 7864 119
imp 7857 7865
all 7866
all 7867
all 7868
spec 375 1604 6063
spec 7869 992 7870
spec 7850 51 7871
spec 7819 142 7872
spec 7791 379 7873
mp 7764 7874 6063
mp 7752 7875 6063
subst 7378 379 51 7738 7876
subst 7378 51 1295 7548 7877
mp 7377 7381 7878
intro 7879
gen 7880
mp 7362 6063 7881
= 127 7334
imp 4879 89
all 7884
imp 7885 89
imp 7409 7886
spec 125 127 6063
spec 7887 7334 7888
= 1739 1
* 1604 51
* 1739 51
* 1739 1
= 7892 7893
* 51 398
s 7895
= 378 7896
imp 7897 89
all 7898
imp 7899 89
* 1 7896
+ 7901 51
= 491 7902
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 7900 7907
imp 7908 89
= 422 7896
imp 7910 89
all 7911
imp 7912 89
+ 7901 127
= 491 7914
imp 7915 89
all 7916
imp 7917 89
imp 7918 89
imp 7913 7919
imp 7920 89
= 7 7135
imp 7922 89
all 7923
imp 7924 89
+ 7140 5
= 496 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7925 7931
imp 7932 89
= 127 1
imp 7933 7934
imp 7396 7935
= 184 7158
imp 7937 89
all 7938
imp 7939 89
+ 7163 17
= 992 7941
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 7940 7946
imp 7947 89
imp 7171 119
imp 7948 7949
all 7950
* 282 992
s 7952
= 184 7953
imp 7954 89
all 7955
imp 7956 89
* 1 7953
+ 7958 17
= 1604 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7957 7964
imp 7965 89
= 7 7953
imp 7967 89
all 7968
imp 7969 89
+ 7958 5
= 1604 7971
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 7970 7976
imp 7977 89
imp 7978 119
imp 7966 7979
all 7980
all 7981
= 1739 350
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 348 7987
imp 7988 89
= 1739 362
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 361 7994
imp 7995 89
imp 7996 119
imp 7989 7997
all 7998
all 7999
all 8000
spec 375 398 6063
spec 8001 261 8002
spec 7982 0 8003
spec 7951 17 8004
spec 7936 51 8005
mp 7921 8006 6063
mp 7909 8007 6063
refl 17
law 8009
subst 2277 17 51 8008 8010
refl 7891
law 8012
subst 7894 51 17 8011 8013
= 1 7892
spec 53 1604 6063
subst 8015 7891 1604 8016 8013
subst 7890 7891 7334 8014 8017
= 1 1739
+ 3109 1
= 8020 380
imp 8021 89
all 8022
imp 8023 89
+ 385 3108
= 17 8025
imp 8026 89
all 8027
imp 8028 89
imp 8029 89
imp 8024 8030
imp 8031 89
imp 8032 89
imp 7312 8033
imp 8034 89
imp 8035 89
imp 393 8036
imp 8037 89
imp 8038 89
all 8039
imp 8040 89
imp 8041 89
all 8042
imp 8043 89
imp 7356 447
spec 449 5926 6063
spec 8045 1604 8046
imp 858 6507
all 8048
all 8049
+ 6285 1
= 8051 7596
imp 8052 89
all 8053
imp 8054 89
+ 7601 3137
= 17 8056
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
imp 8055 8061
imp 8062 89
imp 8063 89
imp 8050 8064
imp 8065 89
imp 8066 89
imp 393 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
subst 8075 3108 0 6063 6063
mp 8044 8047 8076
refl 1604
law 8078
subst 8019 1604 51 8077 8079
subst 7382 1604 7334 8018 8080
= 379 1
spec 7589 1 7590
= 260 7596
imp 8084 89
all 8085
imp 8086 89
+ 7601 142
= 17 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8087 8093
imp 8094 89
imp 8095 89
imp 7594 8096
imp 8097 89
imp 8098 89
imp 393 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 7172 487
imp 7674 7175
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 7184
imp 8114 89
imp 8115 89
imp 8108 8116
imp 8117 89
imp 8118 89
imp 7659 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 595 8124
imp 8125 7696
imp 8126 89
imp 8127 206
imp 542 7251
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 7257 560
imp 553 8134
imp 8135 89
imp 8133 8136
imp 8137 89
imp 8138 89
imp 7660 8139
imp 8140 89
imp 8141 89
imp 488 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 482 8147
imp 8148 578
imp 8149 89
imp 8150 206
all 8151
imp 467 8152
spec 584 1739 6063
spec 8153 0 8154
mp 596 8155 6063
spec 8128 5 8156
mp 7093 8157 6063
subst 8107 5 0 8158 6063
mp 7588 8083 8159
spec 56 1 6063
subst 8082 1 51 8160 8161
= 260 7109
imp 8163 89
all 8164
imp 8165 89
+ 7114 142
= 1604 8167
imp 8168 89
all 8169
imp 8170 89
imp 8171 89
imp 8166 8172
imp 8173 89
= 7 7201
imp 8175 89
all 8176
imp 8177 89
+ 7206 5
= 1739 8179
imp 8180 89
all 8181
imp 8182 89
imp 8183 89
imp 8178 8184
imp 8185 89
imp 8186 7409
imp 7764 8187
= 184 5569
imp 8189 89
all 8190
imp 8191 89
+ 7769 17
= 2720 8193
imp 8194 89
all 8195
imp 8196 89
imp 8197 89
imp 8192 8198
imp 8199 89
imp 7789 119
imp 8200 8201
all 8202
* 282 2720
s 8204
= 184 8205
imp 8206 89
all 8207
imp 8208 89
* 1 8205
+ 8210 17
= 3108 8211
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
imp 8209 8216
imp 8217 89
= 7 8205
imp 8219 89
all 8220
imp 8221 89
+ 8210 5
= 3108 8223
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 8222 8228
imp 8229 89
imp 8230 119
imp 8218 8231
all 8232
all 8233
= 3137 350
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 348 8239
imp 8240 89
= 3137 362
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
imp 361 8246
imp 8247 89
imp 8248 119
imp 8241 8249
all 8250
all 8251
all 8252
spec 375 992 6063
spec 8253 496 8254
spec 8234 51 8255
spec 8203 127 8256
spec 8188 55 8257
mp 8174 8258 6063
mp 7122 8259 6063
subst 7409 55 51 8162 8260
subst 7409 51 7334 8081 8261
mp 7883 7889 8262
intro 8263
= 2 3137
imp 8265 89
all 8266
imp 8267 89
+ 3100 1
= 8269 5
imp 8270 89
all 8271
imp 8272 89
= 8 3100
imp 8274 89
all 8275
imp 8276 89
= 3137 1
imp 8277 8278
imp 8273 8279
spec 229 3108 6063
spec 8280 0 8281
mp 7367 8282 6063
spec 112 3108 6063
mp 8268 8283 8284
mp 7172 8264 8285
intro 8286
mp 7373 7882 8287
intro 8288
intro 8289
mp 7122 6063 6063
intro 8291
intro 8292
mp 7124 6063 8293
intro 8294
dne 8295
mp 7122 8290 8296
intro 8297
mp 7107 6063 6063
intro 8299
intro 8300
mp 7124 6063 8301
intro 8302
dne 8303
mp 7107 8298 8304
intro 8305
mp 7125 6063 6063
intro 8307
intro 8308
mp 7127 6063 8309
intro 8310
dne 8311
mp 7125 8306 8312
intro 8313
mp 7093 6063 6063
intro 8315
intro 8316
mp 7127 6063 8317
intro 8318
dne 8319
mp 7093 8314 8320
intro 8321
mp 7128 8322 6063
mp 7376 6063 8323
intro 8324
gen 8325
mp 7130 6063 8326
intro 8327
dne 8328
mp 7342 6063 8329
intro 8330
gen 8331
mp 7133 7309 8332
intro 8333
dne 8334
intro 8335
intro 8336
intro 8337
gen 8338
gen 8339
mp 7027 7028 8340
* 1069 992
s 8342
= 7 8343
imp 8344 89
all 8345
imp 8346 89
* 1 8343
+ 8348 5
= 1604 8349
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
imp 8347 8354
imp 8355 89
imp 8356 89
all 8357
* 183 1604
s 8359
= 7 8360
imp 8361 89
all 8362
imp 8363 89
* 1 8360
+ 8365 5
= 1739 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8364 8371
imp 8372 89
imp 8373 89
all 8374
imp 8375 89
= 2720 321
imp 8377 89
all 8378
imp 8379 89
imp 8380 89
imp 319 8381
imp 8382 89
imp 8383 89
all 8384
imp 8385 89
all 8386
spec 618 496 6063
spec 8387 491 8388
spec 8376 183 8389
= 184 1763
imp 8391 89
all 8392
imp 8393 89
imp 8394 6507
all 8395
all 8396
s 2026
* 8398 5
s 8399
= 422 8400
imp 8401 89
all 8402
imp 8403 89
* 1 8400
+ 8405 127
= 17 8406
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
imp 8404 8411
imp 8412 89
imp 8413 89
imp 8397 8414
imp 8415 89
imp 8416 89
imp 393 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 7327
all 8426
= 7363 259
imp 8428 89
all 8429
imp 8430 89
* 1739 17
= 128 8432
imp 8433 89
all 8434
imp 8435 89
imp 8431 8436
imp 8437 89
imp 8427 8438
imp 8439 89
* 262 491
s 8441
= 7 8442
imp 8443 89
all 8444
imp 8445 89
* 1 8442
+ 8447 5
= 496 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8446 8453
imp 8454 89
imp 8455 89
all 8456
imp 1001 89
all 8458
imp 8459 89
= 1604 321
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 319 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
all 8470
spec 618 398 6063
spec 8471 261 8472
spec 8460 127 8473
imp 3744 7526
all 8475
all 8476
imp 8477 3764
imp 8478 89
imp 8479 89
imp 393 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 7360
all 8489
= 8269 262
imp 8491 89
all 8492
imp 8493 89
* 2720 127
= 143 8495
imp 8496 89
all 8497
imp 8498 89
imp 8494 8499
imp 8500 89
imp 8490 8501
imp 8502 89
imp 1794 7526
all 8504
all 8505
imp 8506 3674
imp 8507 89
imp 8508 89
imp 393 8509
imp 8510 89
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8517 6798
all 8518
= 8269 261
imp 8520 89
all 8521
imp 8522 89
* 2720 5
= 25 8524
imp 8525 89
all 8526
imp 8527 89
imp 8523 8528
imp 8529 89
imp 8519 8530
imp 8531 89
= 378 262
imp 8533 89
all 8534
imp 8535 89
= 59 1058
imp 8537 89
all 8538
imp 8539 89
= 1 262
imp 459 8541
imp 8540 8542
all 8543
imp 8544 89
imp 8536 8545
imp 8546 89
* 1 259
= 17 8548
imp 8547 8549
imp 8547 89
imp 8551 2502
imp 8552 89
imp 8550 8553
imp 8554 89
= 378 2026
imp 8556 89
all 8557
imp 8558 89
= 59 1798
imp 8560 89
all 8561
imp 8562 89
= 1 2026
imp 459 8564
imp 8563 8565
all 8566
imp 8567 89
imp 8559 8568
imp 8569 89
= 4853 51
imp 8571 89
all 8572
imp 8573 89
imp 8574 1209
imp 7700 1209
* 5 3109
s 8577
+ 8578 1
= 8579 404
imp 8580 89
all 8581
imp 8582 89
+ 409 8577
= 142 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8583 8589
imp 8590 89
imp 328 8591
imp 1541 8592
all 8593
all 8594
imp 8595 1636
imp 8596 89
imp 8597 89
imp 393 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 7703
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
= 378 1798
imp 8612 89
all 8613
imp 8614 89
* 1798 1
= 8616 5
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 7709 8621
imp 8615 8622
imp 8623 89
imp 8611 8624
imp 8625 89
imp 8626 89
imp 8576 8627
imp 8628 89
imp 8629 89
imp 8575 8630
imp 8631 89
imp 8632 89
all 8633
imp 8634 89
imp 8570 8635
imp 8570 89
imp 8637 487
imp 8638 89
imp 8636 8639
imp 8640 89
* 5 3278
s 8642
+ 8643 1
= 8644 404
imp 8645 89
all 8646
imp 8647 89
+ 409 8642
= 142 8649
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
imp 8648 8654
imp 8655 89
imp 328 8656
imp 953 8657
all 8658
all 8659
imp 8660 1046
imp 8661 89
imp 8662 89
imp 393 8663
imp 8664 89
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
all 8669
imp 8670 89
s 2394
+ 8672 1
s 8398
* 8674 2720
s 8675
= 8673 8676
imp 8677 89
all 8678
imp 8679 89
* 1 8676
+ 8681 2394
= 3108 8682
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
imp 8680 8687
imp 8688 89
imp 8689 89
imp 8671 8690
imp 8691 89
imp 8692 89
imp 8641 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
all 8699
s 262
* 8701 1604
s 8702
= 184 8703
imp 8704 89
all 8705
imp 8706 89
* 1 8703
+ 8708 17
= 1739 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8707 8714
imp 8715 89
+ 8701 1
= 8717 6285
imp 8718 89
all 8719
imp 8720 89
+ 6920 1
= 8722 6378
imp 8723 89
all 8724
imp 8725 89
* 6920 1739
s 8727
= 7 8728
imp 8729 89
all 8730
imp 8731 89
* 1 8728
+ 8733 5
= 2720 8734
imp 8735 89
all 8736
imp 8737 89
imp 8738 89
imp 8732 8739
imp 8740 89
= 59 1763
imp 8742 89
all 8743
imp 8744 89
= 1 1798
imp 459 8746
imp 8745 8747
all 8748
imp 8749 89
imp 8615 8750
imp 8751 89
+ 1763 1
= 8753 51
imp 8754 89
all 8755
imp 8756 89
imp 8757 1209
= 5999 0
imp 8759 1209
* 5 6285
s 8761
+ 8762 1
= 8763 404
imp 8764 89
all 8765
imp 8766 89
+ 409 8761
= 142 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8767 8773
imp 8774 89
imp 328 8775
imp 1541 8776
all 8777
all 8778
imp 8779 1636
imp 8780 89
imp 8781 89
imp 393 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
= 64 6066
imp 8791 89
imp 8790 8792
imp 8793 89
imp 8794 89
all 8795
imp 8796 89
= 378 1763
imp 8798 89
all 8799
imp 8800 89
imp 8759 89
* 1763 1
= 8803 5
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 8802 8808
imp 8801 8809
imp 8810 89
imp 8797 8811
imp 8812 89
imp 8813 89
imp 8760 8814
imp 8815 89
imp 8816 89
imp 8758 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 8752 8822
imp 8752 89
imp 8824 487
imp 8825 89
imp 8823 8826
imp 8827 89
* 5 3145
s 8829
+ 8830 1
= 8831 404
imp 8832 89
all 8833
imp 8834 89
+ 409 8829
= 142 8836
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 8835 8841
imp 8842 89
imp 328 8843
imp 953 8844
all 8845
all 8846
imp 8847 1046
imp 8848 89
imp 8849 89
imp 393 8850
imp 8851 89
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
all 8856
imp 8857 89
s 3748
* 8859 3108
s 8860
= 7200 8861
imp 8862 89
all 8863
imp 8864 89
* 1 8861
+ 8866 163
= 3137 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 8865 8872
imp 8873 89
imp 8874 89
imp 8858 8875
imp 8876 89
imp 8877 89
imp 8828 8878
imp 8879 89
imp 8880 89
all 8881
imp 8882 89
imp 8883 89
all 8884
imp 8885 89
imp 8741 8886
imp 8726 8887
s 5999
= 184 8889
imp 8890 89
all 8891
imp 8892 89
* 183 2720
s 8894
= 7 8895
imp 8896 89
all 8897
imp 8898 89
* 1 8895
+ 8900 5
= 3108 8901
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 8899 8906
imp 8907 89
= 6066 0
imp 8909 1209
= 64 6326
imp 8911 89
imp 1647 8912
imp 8913 89
imp 8914 89
all 8915
imp 8916 89
imp 8909 89
imp 8918 2018
imp 1596 8919
imp 8920 89
imp 8917 8921
imp 8922 89
imp 8923 89
imp 8910 8924
imp 8925 89
imp 8926 89
imp 1602 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 3595 8932
imp 8933 3647
imp 8934 89
* 1069 3137
s 8936
= 7200 8937
imp 8938 89
all 8939
imp 8940 89
* 1 8937
+ 8942 163
= 3100 8943
imp 8944 89
all 8945
imp 8946 89
imp 8947 89
imp 8941 8948
imp 8949 89
imp 8950 89
imp 1167 8951
imp 8952 89
imp 8953 89
imp 8935 8954
imp 8955 89
imp 8956 89
all 8957
imp 8958 89
imp 8959 89
all 8960
imp 8961 89
imp 8908 8962
imp 8893 8963
all 8964
spec 8965 259 6063
spec 8888 5 8966
= 1652 3137
imp 8968 89
all 8969
imp 8970 89
= 4948 5
imp 8972 89
all 8973
imp 8974 89
= 8722 6
imp 8976 89
all 8977
imp 8978 89
imp 8975 8979
spec 190 259 6063
spec 8980 3108 8981
mp 8971 8982 6063
mp 8721 8967 8983
mp 8716 8984 6063
= 184 3278
imp 8986 89
all 8987
imp 8988 89
v n22
* 377 8990
* 5 8991
s 8992
+ 8993 1
= 8994 404
imp 8995 89
all 8996
imp 8997 89
+ 409 8992
= 142 8999
imp 9000 89
all 9001
imp 9002 89
imp 9003 89
imp 8998 9004
imp 9005 89
imp 328 9006
imp 8989 9007
all 9008
all 9009
* 6675 5
s 9011
= 422 9012
imp 9013 89
all 9014
imp 9015 89
* 1 9012
+ 9017 127
= 17 9018
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 9016 9023
imp 9024 89
imp 9025 89
imp 9010 9026
imp 9027 89
imp 9028 89
imp 393 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
= 2128 620
imp 9038 89
all 9039
imp 9040 89
imp 9037 9041
all 9042
+ 5999 1
= 9044 1058
imp 9045 89
all 9046
imp 9047 89
* 3108 142
= 1597 9049
imp 9050 89
all 9051
imp 9052 89
imp 9048 9053
imp 9054 89
imp 9043 9055
imp 9056 89
= 184 3145
imp 9058 89
all 9059
imp 9060 89
v n23
* 377 9062
* 5 9063
s 9064
+ 9065 1
= 9066 404
imp 9067 89
all 9068
imp 9069 89
+ 409 9064
= 142 9071
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 9070 9076
imp 9077 89
imp 328 9078
imp 9061 9079
all 9080
all 9081
* 6700 5
s 9083
= 422 9084
imp 9085 89
all 9086
imp 9087 89
* 1 9084
+ 9089 127
= 17 9090
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
imp 9088 9095
imp 9096 89
imp 9097 89
imp 9082 9098
imp 9099 89
imp 9100 89
imp 393 9101
imp 9102 89
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
= 2713 399
imp 9110 89
all 9111
imp 9112 89
imp 9109 9113
all 9114
+ 6066 1
= 9116 2026
imp 9117 89
all 9118
imp 9119 89
* 3137 261
= 2128 9121
imp 9122 89
all 9123
imp 9124 89
imp 9120 9125
imp 9126 89
imp 9115 9127
imp 9128 89
v n24
* 377 9130
* 5 9131
s 9132
+ 9133 1
= 9134 404
imp 9135 89
all 9136
imp 9137 89
+ 409 9132
= 142 9139
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 9138 9144
imp 9145 89
imp 328 9146
imp 3274 9147
all 9148
all 9149
= 422 3280
imp 9151 89
all 9152
imp 9153 89
+ 3285 127
= 17 9155
imp 9156 89
all 9157
imp 9158 89
imp 9159 89
imp 9154 9160
imp 9161 89
imp 9162 89
imp 9150 9163
imp 9164 89
imp 9165 89
imp 393 9166
imp 9167 89
imp 9168 89
all 9169
imp 9170 89
imp 9171 89
all 9172
imp 9173 89
imp 9174 89
all 9175
v n25
* 377 9177
* 5 9178
s 9179
+ 9180 1
= 9181 404
imp 9182 89
all 9183
imp 9184 89
+ 409 9179
= 142 9186
imp 9187 89
all 9188
imp 9189 89
imp 9190 89
imp 9185 9191
imp 9192 89
imp 328 9193
imp 953 9194
all 9195
all 9196
imp 9197 1046
imp 9198 89
imp 9199 89
imp 393 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
spec 1104 6327 6063
spec 9211 491 9212
* 17 491
= 4773 9214
imp 9215 89
all 9216
imp 9217 89
* 398 127
+ 9219 1
= 9220 9214
imp 9221 89
all 9222
imp 9223 89
= 4773 9219
imp 9225 89
all 9226
imp 9227 89
* 491 142
= 6691 9229
imp 9230 89
all 9231
imp 9232 89
+ 9229 1
= 9234 5
imp 9235 89
all 9236
imp 9237 89
= 6691 5
imp 9239 89
all 9240
imp 9241 89
imp 9238 9242
imp 9233 9243
= 5154 17
imp 9245 89
all 9246
imp 9247 89
= 5154 5
imp 9249 89
all 9250
imp 9251 89
imp 123 9252
imp 9248 9253
all 9254
* 261 17
spec 140 491 6063
spec 9255 9256 9257
spec 9244 399 9258
= 491 9256
= 496 1
imp 9261 9242
spec 125 491 6063
spec 9262 9256 9263
s 9219
+ 9265 1
s 6675
* 9267 3137
s 9268
= 9266 9269
imp 9270 89
all 9271
imp 9272 89
* 1 9269
+ 9274 9219
= 3100 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9273 9280
imp 9281 89
= 4853 9269
imp 9283 89
all 9284
imp 9285 89
+ 9274 496
= 3100 9287
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
imp 9286 9292
imp 9293 89
s 6700
* 9295 3100
s 9296
= 8753 9297
imp 9298 89
all 9299
imp 9300 89
* 1 9297
+ 9302 992
= 5999 9303
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
imp 9301 9308
imp 9309 89
= 7 9297
imp 9311 89
all 9312
imp 9313 89
+ 9302 5
= 5999 9315
imp 9316 89
all 9317
imp 9318 89
imp 9319 89
imp 9314 9320
imp 9321 89
imp 9322 9261
imp 9310 9323
s 6753
* 9325 5999
s 9326
= 184 9327
imp 9328 89
all 9329
imp 9330 89
* 1 9327
+ 9332 17
= 6066 9333
imp 9334 89
all 9335
imp 9336 89
imp 9337 89
imp 9331 9338
imp 9339 89
= 7 9327
imp 9341 89
all 9342
imp 9343 89
+ 9332 5
= 6066 9345
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9344 9350
imp 9351 89
imp 9352 119
imp 9340 9353
all 9354
* 282 6066
s 9356
= 184 9357
imp 9358 89
all 9359
imp 9360 89
* 1 9357
+ 9362 17
= 6326 9363
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 9361 9368
imp 9369 89
= 7 9357
imp 9371 89
all 9372
imp 9373 89
+ 9362 5
= 6326 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9374 9380
imp 9381 89
imp 9382 119
imp 9370 9383
all 9384
all 9385
= 6421 350
imp 9387 89
all 9388
imp 9389 89
imp 9390 89
imp 348 9391
imp 9392 89
= 6421 362
imp 9394 89
all 9395
imp 9396 89
imp 9397 89
imp 361 9398
imp 9399 89
imp 9400 119
imp 9393 9401
all 9402
all 9403
all 9404
spec 375 3137 6063
spec 9405 3108 9406
spec 9386 3748 9407
spec 9355 491 9408
spec 9324 9256 9409
mp 9294 9410 6063
mp 9282 9411 6063
mp 9260 9264 9412
mp 9228 9259 9413
+ 9214 1
= 9415 9214
imp 9416 89
all 9417
imp 9418 89
* 127 496
= 9234 9420
imp 9421 89
all 9422
imp 9423 89
+ 9420 1
= 9425 5
imp 9426 89
all 9427
imp 9428 89
imp 9429 9238
imp 9424 9430
* 496 261
+ 9432 1
= 9433 17
imp 9434 89
all 9435
imp 9436 89
= 9433 5
imp 9438 89
all 9439
imp 9440 89
imp 123 9441
imp 9437 9442
all 9443
spec 140 9256 6063
spec 9444 399 9445
spec 9431 399 9446
* 620 6491
+ 9448 1
= 9449 9214
imp 9450 89
all 9451
imp 9452 89
= 9220 9448
imp 9454 89
all 9455
imp 9456 89
* 17 398
* 9458 7510
= 9234 9459
imp 9460 89
all 9461
imp 9462 89
+ 9459 1
= 9464 5
imp 9465 89
all 9466
imp 9467 89
imp 9468 9238
imp 9463 9469
* 4037 6422
spec 9444 9471 9445
spec 9470 399 9472
= 128 6491
imp 9474 89
all 9475
imp 9476 89
= 2713 9458
imp 9478 89
all 9479
imp 9480 89
* 9458 5
= 9234 9482
imp 9483 89
all 9484
imp 9485 89
imp 906 9486
imp 9481 9487
* 127 491
= 4773 9489
imp 9490 89
all 9491
imp 9492 89
+ 6104 1
* 9489 5
= 9494 9495
imp 9496 89
all 9497
imp 9498 89
imp 123 9499
imp 9493 9500
all 9501
= 6691 127
imp 9503 89
all 9504
imp 9505 89
* 992 17
+ 9507 1
= 9508 163
imp 9509 89
all 9510
imp 9511 89
imp 123 9512
imp 9506 9513
all 9514
all 9515
spec 172 261 6063
spec 9516 4037 9517
spec 9502 17 9518
spec 9488 6422 9519
imp 3141 9194
all 9521
all 9522
imp 9523 6032
imp 9524 89
imp 9525 89
imp 393 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
imp 9534 9113
all 9535
+ 6421 1
= 9537 992
imp 9538 89
all 9539
imp 9540 89
* 5999 261
= 2128 9542
imp 9543 89
all 9544
imp 9545 89
imp 9541 9546
imp 9547 89
imp 9536 9548
mp 9536 6063 6063
intro 9550
intro 9551
mp 9549 6063 9552
intro 9553
dne 9554
spec 9535 1 9555
mp 9174 9556 6063
mp 9041 9520 9557
imp 8595 4118
imp 9559 89
imp 9560 89
imp 393 9561
imp 9562 89
imp 9563 89
all 9564
imp 9565 89
imp 9566 89
all 9567
imp 9568 89
= 59 3740
imp 9570 89
all 9571
imp 9572 89
= 1 1763
imp 459 9574
imp 9573 9575
all 9576
imp 9577 89
imp 8801 9578
imp 9579 89
= 6212 51
imp 9581 89
all 9582
imp 9583 89
imp 9584 2134
imp 8909 2134
* 5 6378
s 9587
+ 9588 1
= 9589 404
imp 9590 89
all 9591
imp 9592 89
+ 409 9587
= 142 9594
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 9593 9599
imp 9600 89
imp 328 9601
imp 1794 9602
all 9603
all 9604
imp 9605 3674
imp 9606 89
imp 9607 89
imp 393 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 8912
imp 9617 89
imp 9618 89
all 9619
imp 9620 89
= 378 3740
imp 9622 89
all 9623
imp 9624 89
* 3740 1
= 9626 5
imp 9627 89
all 9628
imp 9629 89
imp 9630 89
imp 8918 9631
imp 9625 9632
imp 9633 89
imp 9621 9634
imp 9635 89
imp 9636 89
imp 9586 9637
imp 9638 89
imp 9639 89
imp 9585 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 9580 9645
imp 9580 89
imp 9647 489
imp 9648 89
imp 9646 9649
imp 9650 89
s 6491
+ 9652 1
= 9653 6490
imp 9654 89
all 9655
imp 9656 89
imp 9657 8759
+ 6490 1
= 9659 6491
imp 9660 89
all 9661
imp 9662 89
+ 9062 127
= 9664 9063
v n28
* 377 9666
= 184 9667
imp 9668 89
all 9669
imp 9670 89
imp 9671 1759
all 9672
all 9673
v n26
* 377 9675
s 9676
* 9677 5
s 9678
= 1652 9679
imp 9680 89
all 9681
imp 9682 89
* 1 9679
+ 9684 261
= 17 9685
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 9683 9690
imp 9691 89
imp 9692 89
imp 9674 9693
imp 9694 89
imp 9695 89
imp 393 9696
imp 9697 89
imp 9698 89
all 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
= 184 9666
imp 9705 89
all 9706
imp 9707 89
imp 9708 1759
all 9709
all 9710
s 9675
* 9712 5
s 9713
= 260 9714
imp 9715 89
all 9716
imp 9717 89
* 1 9714
+ 9719 142
= 17 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9718 9725
imp 9726 89
imp 9727 89
imp 9711 9728
imp 9729 89
imp 9730 89
imp 393 9731
imp 9732 89
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
all 9737
imp 9738 89
* 59 6490
= 9740 17
imp 9741 89
imp 1839 9742
imp 9743 89
imp 9744 89
imp 9739 9745
imp 9746 89
imp 9747 89
imp 9704 9748
imp 9749 89
imp 9750 89
imp 9665 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9663 9765
imp 9766 89
imp 9658 9767
imp 9768 89
= 246 6490
imp 9770 89
all 9771
imp 9772 89
= 246 7509
imp 9774 89
all 9775
imp 9776 89
s 7510
+ 9778 1
= 9779 7509
imp 9780 89
all 9781
imp 9782 89
imp 9783 8909
+ 7509 1
= 9785 7510
imp 9786 89
all 9787
imp 9788 89
+ 9130 127
= 9790 9131
v n29
* 377 9792
= 184 9793
imp 9794 89
all 9795
imp 9796 89
imp 9797 1759
all 9798
all 9799
v n27
* 377 9801
s 9802
* 9803 5
s 9804
= 1652 9805
imp 9806 89
all 9807
imp 9808 89
* 1 9805
+ 9810 261
= 17 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9809 9816
imp 9817 89
imp 9818 89
imp 9800 9819
imp 9820 89
imp 9821 89
imp 393 9822
imp 9823 89
imp 9824 89
all 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
= 184 9792
imp 9831 89
all 9832
imp 9833 89
imp 9834 1759
all 9835
all 9836
s 9801
* 9838 5
s 9839
= 260 9840
imp 9841 89
all 9842
imp 9843 89
* 1 9840
+ 9845 142
= 17 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9844 9851
imp 9852 89
imp 9853 89
imp 9837 9854
imp 9855 89
imp 9856 89
imp 393 9857
imp 9858 89
imp 9859 89
all 9860
imp 9861 89
imp 9862 89
all 9863
imp 9864 89
* 59 7509
= 9866 17
imp 9867 89
imp 1839 9868
imp 9869 89
imp 9870 89
imp 9865 9871
imp 9872 89
imp 9873 89
imp 9830 9874
imp 9875 89
imp 9876 89
imp 9791 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
all 9889
imp 9890 89
imp 9789 9891
imp 9892 89
imp 9784 9893
imp 9894 89
= 59 3278
imp 9896 89
all 9897
imp 9898 89
= 1 3740
imp 459 9900
imp 9899 9901
all 9902
imp 9903 89
imp 9625 9904
imp 9905 89
= 6580 51
imp 9907 89
all 9908
imp 9909 89
imp 9910 2711
= 6326 0
imp 9912 2711
* 5 8889
s 9914
+ 9915 1
= 9916 404
imp 9917 89
all 9918
imp 9919 89
+ 409 9914
= 142 9921
imp 9922 89
all 9923
imp 9924 89
imp 9925 89
imp 9920 9926
imp 9927 89
imp 328 9928
imp 1743 9929
all 9930
all 9931
imp 9932 5192
imp 9933 89
imp 9934 89
imp 393 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
= 64 6421
imp 9944 89
imp 9943 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
= 378 3278
imp 9951 89
all 9952
imp 9953 89
imp 9912 89
* 3278 1
= 9956 5
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 9955 9961
imp 9954 9962
imp 9963 89
imp 9950 9964
imp 9965 89
imp 9966 89
imp 9913 9967
imp 9968 89
imp 9969 89
imp 9911 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9906 9975
imp 9906 89
imp 9977 2134
imp 9978 89
imp 9976 9979
imp 9980 89
imp 2022 8776
all 9982
all 9983
imp 9984 2042
imp 9985 89
imp 9986 89
imp 393 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
= 8 7510
imp 9996 89
all 9997
imp 9998 89
imp 9995 9999
imp 9981 10000
imp 9895 10001
imp 9777 10002
= 246 8990
imp 10004 89
all 10005
imp 10006 89
s 8991
+ 10008 1
= 10009 8990
imp 10010 89
all 10011
imp 10012 89
imp 10013 9912
+ 8990 1
= 10015 8991
imp 10016 89
all 10017
imp 10018 89
+ 9177 127
= 10020 9178
v n30
* 377 10022
= 184 10023
imp 10024 89
all 10025
imp 10026 89
imp 10027 1759
all 10028
all 10029
s 9667
* 10031 5
s 10032
= 1652 10033
imp 10034 89
all 10035
imp 10036 89
* 1 10033
+ 10038 261
= 17 10039
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 10037 10044
imp 10045 89
imp 10046 89
imp 10030 10047
imp 10048 89
imp 10049 89
imp 393 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
= 184 10022
imp 10059 89
all 10060
imp 10061 89
imp 10062 1759
all 10063
all 10064
s 9666
* 10066 5
s 10067
= 260 10068
imp 10069 89
all 10070
imp 10071 89
* 1 10068
+ 10073 142
= 17 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10072 10079
imp 10080 89
imp 10081 89
imp 10065 10082
imp 10083 89
imp 10084 89
imp 393 10085
imp 10086 89
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
all 10091
imp 10092 89
* 59 8990
= 10094 17
imp 10095 89
imp 1839 10096
imp 10097 89
imp 10098 89
imp 10093 10099
imp 10100 89
imp 10101 89
imp 10058 10102
imp 10103 89
imp 10104 89
imp 10021 10105
imp 10106 89
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
all 10111
imp 10112 89
imp 10113 89
all 10114
imp 10115 89
imp 10116 89
all 10117
imp 10118 89
imp 10019 10119
imp 10120 89
imp 10014 10121
imp 10122 89
= 59 3145
imp 10124 89
all 10125
imp 10126 89
= 1 3278
imp 459 10128
imp 10127 10129
all 10130
imp 10131 89
imp 9954 10132
imp 10133 89
+ 3145 1
= 10135 51
imp 10136 89
all 10137
imp 10138 89
imp 10139 1209
= 6421 0
imp 10141 1209
s 6066
* 5 10143
s 10144
+ 10145 1
= 10146 404
imp 10147 89
all 10148
imp 10149 89
+ 409 10144
= 142 10151
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 10150 10156
imp 10157 89
imp 328 10158
imp 1541 10159
all 10160
all 10161
imp 10162 1636
imp 10163 89
imp 10164 89
imp 393 10165
imp 10166 89
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
= 64 6490
imp 10174 89
imp 10173 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
= 378 3145
imp 10181 89
all 10182
imp 10183 89
imp 10141 89
* 3145 1
= 10186 5
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
imp 10185 10191
imp 10184 10192
imp 10193 89
imp 10180 10194
imp 10195 89
imp 10196 89
imp 10142 10197
imp 10198 89
imp 10199 89
imp 10140 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
imp 10134 10205
imp 10134 89
imp 10207 487
imp 10208 89
imp 10206 10209
imp 10210 89
imp 953 9602
all 10212
all 10213
imp 10214 1046
imp 10215 89
imp 10216 89
imp 393 10217
imp 10218 89
imp 10219 89
all 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
= 8 8991
imp 10226 89
all 10227
imp 10228 89
imp 10225 10229
imp 10211 10230
imp 10123 10231
imp 10007 10232
all 10233
= 246 9062
imp 10235 89
all 10236
imp 10237 89
s 9063
+ 10239 1
= 10240 9062
imp 10241 89
all 10242
imp 10243 89
imp 10244 1209
+ 9062 1
= 10246 9063
imp 10247 89
all 10248
imp 10249 89
+ 9675 127
= 10251 9676
v n31
* 377 10253
= 184 10254
imp 10255 89
all 10256
imp 10257 89
imp 10258 1759
all 10259
all 10260
s 9793
* 10262 5
s 10263
= 1652 10264
imp 10265 89
all 10266
imp 10267 89
* 1 10264
+ 10269 261
= 17 10270
imp 10271 89
all 10272
imp 10273 89
imp 10274 89
imp 10268 10275
imp 10276 89
imp 10277 89
imp 10261 10278
imp 10279 89
imp 10280 89
imp 393 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
= 184 10253
imp 10290 89
all 10291
imp 10292 89
imp 10293 1759
all 10294
all 10295
s 9792
* 10297 5
s 10298
= 260 10299
imp 10300 89
all 10301
imp 10302 89
* 1 10299
+ 10304 142
= 17 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 10303 10310
imp 10311 89
imp 10312 89
imp 10296 10313
imp 10314 89
imp 10315 89
imp 393 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
imp 10321 89
all 10322
imp 10323 89
imp 10324 5451
imp 10325 89
imp 10326 89
imp 10289 10327
imp 10328 89
imp 10329 89
imp 10252 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
all 10339
imp 10340 89
imp 10341 89
all 10342
imp 10343 89
imp 10250 10344
imp 10345 89
imp 10245 10346
imp 10347 89
= 59 3109
imp 10349 89
all 10350
imp 10351 89
= 1 3145
imp 459 10353
imp 10352 10354
all 10355
imp 10356 89
imp 10184 10357
imp 10358 89
= 8020 51
imp 10360 89
all 10361
imp 10362 89
imp 10363 1209
s 6326
* 5 10365
s 10366
+ 10367 1
= 10368 404
imp 10369 89
all 10370
imp 10371 89
+ 409 10366
= 142 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10372 10378
imp 10379 89
imp 328 10380
imp 1541 10381
all 10382
all 10383
imp 10384 1636
imp 10385 89
imp 10386 89
imp 393 10387
imp 10388 89
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
all 10393
imp 10394 89
imp 10395 544
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
= 378 3109
imp 10401 89
all 10402
imp 10403 89
* 3109 1
= 10405 5
imp 10406 89
all 10407
imp 10408 89
imp 10409 89
imp 554 10410
imp 10404 10411
imp 10412 89
imp 10400 10413
imp 10414 89
imp 10415 89
imp 1603 10416
imp 10417 89
imp 10418 89
imp 10364 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10359 10424
imp 10359 89
imp 10426 487
imp 10427 89
imp 10425 10428
imp 10429 89
imp 953 9929
all 10431
all 10432
imp 10433 1046
imp 10434 89
imp 10435 89
imp 393 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
all 10442
imp 10443 89
= 8 9063
imp 10445 89
all 10446
imp 10447 89
imp 10444 10448
imp 10430 10449
imp 10348 10450
imp 10238 10451
all 10452
all 10453
= 246 9130
imp 10455 89
all 10456
imp 10457 89
s 9131
+ 10459 1
= 10460 9130
imp 10461 89
all 10462
imp 10463 89
imp 10464 1209
+ 9130 1
= 10466 9131
imp 10467 89
all 10468
imp 10469 89
+ 9801 127
= 10471 9802
v n32
* 377 10473
= 184 10474
imp 10475 89
all 10476
imp 10477 89
imp 10478 1759
all 10479
all 10480
s 10023
* 10482 5
s 10483
= 1652 10484
imp 10485 89
all 10486
imp 10487 89
* 1 10484
+ 10489 261
= 17 10490
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
imp 10488 10495
imp 10496 89
imp 10497 89
imp 10481 10498
imp 10499 89
imp 10500 89
imp 393 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
imp 10506 89
all 10507
imp 10508 89
= 184 10473
imp 10510 89
all 10511
imp 10512 89
imp 10513 1759
all 10514
all 10515
s 10022
* 10517 5
s 10518
= 260 10519
imp 10520 89
all 10521
imp 10522 89
* 1 10519
+ 10524 142
= 17 10525
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
imp 10523 10530
imp 10531 89
imp 10532 89
imp 10516 10533
imp 10534 89
imp 10535 89
imp 393 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 10544 5451
imp 10545 89
imp 10546 89
imp 10509 10547
imp 10548 89
imp 10549 89
imp 10472 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10470 10564
imp 10565 89
imp 10465 10566
imp 10567 89
= 8 9131
imp 10569 89
all 10570
imp 10571 89
imp 1167 10572
imp 5623 10573
imp 10568 10574
imp 10458 10575
all 10576
all 10577
all 10578
spec 5635 6421 6063
spec 10579 1798 10580
spec 10454 5999 10581
spec 10234 127 10582
spec 10003 17 10583
mp 9773 10584 6063
mp 9769 10585 6063
mp 9651 10586 6063
mp 9569 10587 6063
mp 9477 9558 10588
mp 9457 9473 10589
* 6492 261
+ 10591 1
= 10592 9214
imp 10593 89
all 10594
imp 10595 89
= 9449 10591
imp 10597 89
all 10598
imp 10599 89
* 17 7510
* 10601 398
= 9464 10602
imp 10603 89
all 10604
imp 10605 89
+ 10602 1
= 10607 5
imp 10608 89
all 10609
imp 10610 89
imp 10611 9468
imp 10606 10612
* 9489 8991
+ 10614 1
= 10615 17
imp 10616 89
all 10617
imp 10618 89
= 10615 5
imp 10620 89
all 10621
imp 10622 89
imp 123 10623
imp 10619 10624
all 10625
* 1 6422
* 10627 142
spec 140 9471 6063
spec 10626 10628 10629
spec 10613 399 10630
= 9471 10628
= 9448 1
imp 10633 9468
spec 125 9471 6063
spec 10634 10628 10635
* 142 6421
* 1 10637
+ 10638 10638
= 1 10591
= 10591 1
* 1 6421
+ 10642 10642
* 10643 142
* 5 6490
+ 10645 10645
* 10646 261
= 10647 1
* 10642 142
+ 10649 10649
* 10645 261
+ 10651 10651
= 10652 1
+ 10638 10649
* 261 6490
* 5 10655
+ 10656 10651
+ 10656 1
= 10657 10658
= 10651 1
* 6421 142
* 1 10661
* 6490 261
* 5 10663
= 10664 59
* 6490 1
* 1 6490
= 10666 10667
spec 66 6421 6063
spec 10668 142 10669
refl 10662
law 10671
subst 10665 10661 10637 10670 10672
* 10645 1
* 5 10666
= 10674 10675
spec 86 1 6063
spec 85 6421 10677
spec 10676 142 10678
subst 10660 10662 10638 10673 10679
refl 10654
law 10681
subst 10659 10649 10638 10680 10682
+ 1 10651
= 10652 10684
refl 10650
law 10686
subst 10685 10649 10638 10680 10687
subst 10653 10654 10639 10683 10688
* 10646 1
+ 10674 10674
= 10690 10691
* 17 7509
+ 10693 5
* 10694 1
* 10693 1
+ 10696 59
= 10695 10697
all 10698
spec 80 10642 6063
spec 10699 10642 10700
spec 10692 142 10701
subst 10648 10650 10639 10689 10702
* 1 261
= 10591 10704
= 6492 1
+ 6421 6421
* 1 10707
* 5 9659
+ 10645 59
= 10709 10710
spec 74 1 6063
spec 73 6421 10712
spec 10711 6421 10713
= 6492 59
= 6491 1
+ 51 51
* 10717 6421
* 10717 6490
= 10719 1
* 51 6421
+ 10721 10721
* 51 6490
+ 10723 10723
= 10724 1
+ 6421 10721
+ 6490 10723
= 10727 9659
spec 56 6421 6063
refl 10726
law 10730
subst 10728 10721 6421 10729 10731
+ 1 10723
= 10724 10733
refl 10722
law 10735
subst 10734 10721 6421 10729 10736
subst 10725 10726 10707 10732 10737
* 10717 1
+ 55 55
= 10739 10740
+ 51 5
* 10742 1
+ 55 59
= 10743 10744
all 10745
spec 80 51 6063
spec 10746 51 10747
spec 10741 6421 10748
subst 10720 10722 10707 10738 10749
= 6491 10667
= 1 10717
= 10717 1
+ 51 0
s 10754
= 10755 208
add0 51
law 10757
refl 10755
law 10759
subst 10756 10754 51 10758 10760
addS 51 0
law 10762
subst 10753 10755 377 10761 10763
refl 10717
law 10765
subst 10752 10717 377 10764 10766
refl 6422
law 10768
subst 10751 377 10717 10767 10769
subst 10716 10718 10707 10750 10770
refl 10627
law 10772
subst 10715 6422 10707 10771 10773
subst 10706 10708 10643 10714 10774
refl 10628
law 10776
subst 10705 10627 10643 10775 10777
subst 10641 10644 10639 10703 10778
subst 10640 10628 10639 10779 10777
* 4037 10707
+ 6490 6490
* 620 10782
= 10783 1
* 4037 6421
+ 10785 10785
* 620 6490
+ 10787 10787
= 10788 1
+ 10638 10785
+ 10656 10787
= 10791 10658
* 620 1
* 5 2013
= 10793 10794
spec 85 142 10677
spec 10795 6421 10796
refl 10790
law 10798
subst 10792 10785 10638 10797 10799
+ 1 10787
= 10788 10801
refl 10786
law 10803
subst 10802 10785 10638 10797 10804
subst 10789 10790 10639 10800 10805
* 620 9659
+ 10787 10793
= 10807 10808
* 9458 8
* 9458 1
+ 9482 10811
= 10810 10812
all 10813
spec 74 4037 6063
spec 10814 6421 10815
spec 10809 6421 10816
subst 10784 10786 10639 10806 10817
= 9448 10793
refl 9471
law 10820
subst 10819 6422 10707 10771 10821
subst 10633 10781 10639 10818 10822
subst 10633 10639 10628 10780 10823
mp 10632 10636 10824
mp 10600 10631 10825
= 10607 9420
imp 10827 89
all 10828
imp 10829 89
imp 9429 10611
imp 10830 10831
* 127 8991
* 10833 491
+ 10834 1
= 10835 17
imp 10836 89
all 10837
imp 10838 89
= 10835 5
imp 10840 89
all 10841
imp 10842 89
imp 123 10843
imp 10839 10844
all 10845
spec 140 10628 6063
spec 10846 399 10847
spec 10832 399 10848
= 1597 491
imp 10850 89
all 10851
imp 10852 89
+ 6492 1
= 10854 17
imp 10855 89
all 10856
imp 10857 89
+ 10601 1
= 10859 127
imp 10860 89
all 10861
imp 10862 89
= 10607 163
imp 10864 89
all 10865
imp 10866 89
imp 6126 10867
imp 10863 10868
+ 10833 1
= 10870 142
imp 10871 89
all 10872
imp 10873 89
* 10833 17
+ 10875 1
= 10876 2394
imp 10877 89
all 10878
imp 10879 89
imp 123 10880
imp 10874 10881
all 10882
* 142 9063
+ 10884 1
= 10885 127
imp 10886 89
all 10887
imp 10888 89
* 10884 17
+ 10890 1
= 10891 163
imp 10892 89
all 10893
imp 10894 89
imp 123 10895
imp 10889 10896
all 10897
all 10898
spec 172 10627 6063
spec 10899 5 10900
spec 10883 142 10901
spec 10869 398 10902
= 10627 5
= 10859 5
imp 10905 89
all 10906
imp 10907 89
imp 10706 10908
spec 125 10627 6063
spec 10909 5 10910
imp 7232 9147
all 10912
all 10913
* 6753 5
s 10915
= 260 10916
imp 10917 89
all 10918
imp 10919 89
* 1 10916
+ 10921 142
= 17 10922
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
imp 10920 10927
imp 10928 89
imp 10929 89
imp 10914 10930
imp 10931 89
imp 10932 89
imp 393 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
all 10939
imp 10940 89
s 10833
+ 10942 1
= 10943 10916
imp 10944 89
all 10945
imp 10946 89
+ 10921 10833
= 17 10948
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 10947 10953
imp 10954 89
imp 10955 89
imp 10914 10956
imp 10957 89
imp 10958 89
imp 393 10959
imp 10960 89
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
all 10965
imp 10966 89
= 184 6285
imp 10968 89
all 10969
imp 10970 89
imp 10971 9194
all 10972
all 10973
s 10884
+ 10975 1
s 3145
* 10977 5
s 10978
= 10976 10979
imp 10980 89
all 10981
imp 10982 89
* 1 10979
+ 10984 10884
= 17 10985
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 10983 10990
imp 10991 89
imp 10992 89
imp 10974 10993
imp 10994 89
imp 10995 89
imp 393 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
all 11002
imp 11003 89
= 422 10979
imp 11005 89
all 11006
imp 11007 89
+ 10984 127
= 17 11009
imp 11010 89
all 11011
imp 11012 89
imp 11013 89
imp 11008 11014
imp 11015 89
imp 11016 89
imp 10974 11017
imp 11018 89
imp 11019 89
imp 393 11020
imp 11021 89
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
all 11026
imp 11027 89
imp 11028 10706
imp 11004 11029
= 184 6378
imp 11031 89
all 11032
imp 11033 89
* 5 9676
s 11035
+ 11036 1
= 11037 404
imp 11038 89
all 11039
imp 11040 89
+ 409 11035
= 142 11042
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
imp 11041 11047
imp 11048 89
imp 328 11049
imp 11034 11050
all 11051
all 11052
s 3109
* 11054 5
s 11055
= 260 11056
imp 11057 89
all 11058
imp 11059 89
* 1 11056
+ 11061 142
= 17 11062
imp 11063 89
all 11064
imp 11065 89
imp 11066 89
imp 11060 11067
imp 11068 89
imp 11069 89
imp 11053 11070
imp 11071 89
imp 11072 89
imp 393 11073
imp 11074 89
imp 11075 89
all 11076
imp 11077 89
imp 11078 89
all 11079
imp 11080 89
= 422 11056
imp 11082 89
all 11083
imp 11084 89
+ 11061 127
= 17 11086
imp 11087 89
all 11088
imp 11089 89
imp 11090 89
imp 11085 11091
imp 11092 89
imp 11093 89
imp 11053 11094
imp 11095 89
imp 11096 89
imp 393 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
imp 11105 119
imp 11081 11106
all 11107
* 5 9802
s 11109
+ 11110 1
= 11111 404
imp 11112 89
all 11113
imp 11114 89
+ 409 11109
= 142 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11115 11121
imp 11122 89
imp 328 11123
imp 495 11124
all 11125
all 11126
imp 11127 1459
imp 11128 89
imp 11129 89
imp 393 11130
imp 11131 89
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11127 531
imp 11139 89
imp 11140 89
imp 393 11141
imp 11142 89
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 119
imp 11138 11150
all 11151
all 11152
spec 1475 6422 6063
spec 11153 1798 11154
spec 11108 10627 11155
spec 11030 5 11156
* 127 9063
s 11158
+ 11159 1
= 11160 10979
imp 11161 89
all 11162
imp 11163 89
+ 10984 11158
= 17 11165
imp 11166 89
all 11167
imp 11168 89
imp 11169 89
imp 11164 11170
imp 11171 89
imp 11172 89
imp 10974 11173
imp 11174 89
imp 11175 89
imp 393 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
imp 9534 11184
imp 953 11050
all 11186
all 11187
imp 11188 1046
imp 11189 89
imp 11190 89
imp 393 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
imp 11196 89
all 11197
imp 11198 89
imp 1062 11050
all 11200
all 11201
* 127 9131
s 11203
+ 11204 1
= 11205 1071
imp 11206 89
all 11207
imp 11208 89
+ 1076 11203
= 17 11210
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 11209 11215
imp 11216 89
imp 11217 89
imp 11202 11218
imp 11219 89
imp 11220 89
imp 393 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
imp 11199 11229
all 11230
spec 1099 6422 6063
spec 11231 496 11232
spec 11185 1 11233
mp 9174 11234 6063
mp 10967 11157 11235
mp 10941 11236 6063
mp 10904 10911 11237
mp 10858 10903 11238
* 142 1798
= 398 11240
imp 9580 11241
= 398 142
imp 9647 11243
imp 11244 89
imp 11242 11245
imp 11246 89
* 261 1763
= 1 11248
imp 9906 11249
imp 9977 3686
imp 11251 89
imp 11250 11252
imp 11253 89
imp 11254 6126
* 5 3740
= 1 11256
imp 10134 11257
imp 10207 460
imp 11259 89
imp 11258 11260
imp 11261 89
imp 11262 123
all 11263
spec 5662 496 6063
spec 11264 142 11265
spec 11255 398 11266
mp 11247 11267 6063
mp 10853 11239 11268
mp 10596 10849 11269
= 399 399
= 9214 1
imp 11272 9429
spec 125 399 6063
spec 11273 399 11274
refl 399
law 11276
mp 11271 11275 11277
mp 9419 11270 11278
mp 10596 10826 11279
mp 9453 10590 11280
mp 9224 9447 11281
mp 9419 11282 11278
mp 9224 9414 11283
mp 9218 6063 11284
intro 11285
gen 11286
mp 9176 9213 11287
intro 11288
dne 11289
intro 11290
gen 11291
mp 9115 6063 11292
= 9116 491
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
= 5999 1058
+ 8889 1
= 11300 9012
imp 11301 89
all 11302
imp 11303 89
+ 9017 5999
= 17 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11304 11310
imp 11311 89
imp 11312 89
imp 9010 11313
imp 11314 89
imp 11315 89
imp 393 11316
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
all 11322
imp 11323 89
imp 5108 9079
all 11325
all 11326
imp 11327 5127
imp 11328 89
imp 11329 89
imp 393 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
all 11336
imp 11337 89
imp 11338 89
all 11339
imp 953 9147
all 11341
all 11342
imp 11343 1046
imp 11344 89
imp 11345 89
imp 393 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
all 11355
imp 11356 89
spec 1104 6067 6063
spec 11357 398 11358
* 3100 398
= 2713 11360
imp 11361 89
all 11362
imp 11363 89
+ 9256 1
= 11365 11360
imp 11366 89
all 11367
imp 11368 89
= 2713 9256
imp 11370 89
all 11371
imp 11372 89
= 9220 5
imp 11374 89
all 11375
imp 11376 89
= 4773 5
imp 11378 89
all 11379
imp 11380 89
imp 11377 11381
imp 9228 11382
= 6691 17
imp 11384 89
all 11385
imp 11386 89
imp 123 9242
imp 11387 11388
all 11389
spec 140 398 6063
spec 11390 2394 11391
spec 11383 9121 11392
= 398 2394
= 491 1
imp 11395 11381
spec 125 398 6063
spec 11396 2394 11397
s 9256
+ 11399 1
= 11400 8861
imp 11401 89
all 11402
imp 11403 89
+ 8866 9256
= 3137 11405
imp 11406 89
all 11407
imp 11408 89
imp 11409 89
imp 11404 11410
imp 11411 89
= 3088 8861
imp 11413 89
all 11414
imp 11415 89
+ 8866 491
= 3137 11417
imp 11418 89
all 11419
imp 11420 89
imp 11421 89
imp 11416 11422
imp 11423 89
= 7 9269
imp 11425 89
all 11426
imp 11427 89
+ 9274 5
= 3100 11429
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
imp 11428 11434
imp 11435 89
imp 11436 11395
imp 9294 11437
= 184 9297
imp 11439 89
all 11440
imp 11441 89
+ 9302 17
= 5999 11443
imp 11444 89
all 11445
imp 11446 89
imp 11447 89
imp 11442 11448
imp 11449 89
imp 9322 119
imp 11450 11451
all 11452
* 282 5999
s 11454
= 184 11455
imp 11456 89
all 11457
imp 11458 89
* 1 11455
+ 11460 17
= 6066 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
imp 11459 11466
imp 11467 89
= 7 11455
imp 11469 89
all 11470
imp 11471 89
+ 11460 5
= 6066 11473
imp 11474 89
all 11475
imp 11476 89
imp 11477 89
imp 11472 11478
imp 11479 89
imp 11480 119
imp 11468 11481
all 11482
all 11483
= 6326 350
imp 11485 89
all 11486
imp 11487 89
imp 11488 89
imp 348 11489
imp 11490 89
= 6326 362
imp 11492 89
all 11493
imp 11494 89
imp 11495 89
imp 361 11496
imp 11497 89
imp 11498 119
imp 11491 11499
all 11500
all 11501
all 11502
spec 375 3108 6063
spec 11503 2720 11504
spec 11484 8398 11505
spec 11453 398 11506
spec 11438 2394 11507
mp 11424 11508 6063
mp 11412 11509 6063
mp 11394 11398 11510
mp 11373 11393 11511
+ 11360 1
= 11513 11360
imp 11514 89
all 11515
imp 11516 89
* 5999 491
= 9220 11518
imp 11519 89
all 11520
imp 11521 89
+ 11518 1
= 11523 5
imp 11524 89
all 11525
imp 11526 89
imp 11527 11377
imp 11522 11528
= 9234 17
imp 11530 89
all 11531
imp 11532 89
imp 123 9238
imp 11533 11534
all 11535
spec 140 2394 6063
spec 11536 9121 11537
spec 11529 9121 11538
* 1168 6422
+ 11540 1
= 11541 11360
imp 11542 89
all 11543
imp 11544 89
= 11365 11540
imp 11546 89
all 11547
imp 11548 89
* 2605 6491
= 9220 11550
imp 11551 89
all 11552
imp 11553 89
+ 11550 1
= 11555 5
imp 11556 89
all 11557
imp 11558 89
imp 11559 11377
imp 11554 11560
* 1295 6327
spec 11536 11562 11537
spec 11561 9121 11563
= 25 6422
imp 11565 89
all 11566
imp 11567 89
= 2128 2605
imp 11569 89
all 11570
imp 11571 89
* 2605 5
= 9220 11573
imp 11574 89
all 11575
imp 11576 89
imp 136 11577
imp 11572 11578
* 127 398
= 2713 11580
imp 11581 89
all 11582
imp 11583 89
* 11580 5
= 4576 11585
imp 11586 89
all 11587
imp 11588 89
imp 123 11589
imp 11584 11590
all 11591
= 4773 127
imp 11593 89
all 11594
imp 11595 89
= 9494 163
imp 11597 89
all 11598
imp 11599 89
imp 123 11600
imp 11596 11601
all 11602
all 11603
spec 172 142 6063
spec 11604 1295 11605
spec 11592 5 11606
spec 11579 6327 11607
imp 9174 9041
all 11609
+ 6326 1
= 11611 496
imp 11612 89
all 11613
imp 11614 89
* 3100 142
= 1597 11616
imp 11617 89
all 11618
imp 11619 89
imp 11615 11620
imp 11621 89
imp 11610 11622
mp 11610 6063 6063
intro 11624
intro 11625
mp 11623 6063 11626
intro 11627
dne 11628
spec 11609 1 11629
mp 11338 11630 6063
mp 7360 11608 11631
imp 495 8844
all 11633
all 11634
imp 11635 1459
imp 11636 89
imp 11637 89
imp 393 11638
imp 11639 89
imp 11640 89
all 11641
imp 11642 89
imp 11643 89
all 11644
imp 11645 89
imp 8757 489
imp 8759 489
imp 9995 8792
imp 11649 89
imp 11650 89
all 11651
imp 11652 89
imp 11653 8811
imp 11654 89
imp 11655 89
imp 11648 11656
imp 11657 89
imp 11658 89
imp 11647 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
imp 8752 11664
imp 8824 1209
imp 11666 89
imp 11665 11667
imp 11668 89
s 6422
+ 11670 1
= 11671 6421
imp 11672 89
all 11673
imp 11674 89
imp 11675 7700
= 9537 6422
imp 11677 89
all 11678
imp 11679 89
+ 8990 127
= 11681 8991
= 184 9802
imp 11683 89
all 11684
imp 11685 89
imp 11686 1759
all 11687
all 11688
s 9178
* 11690 5
s 11691
= 1652 11692
imp 11693 89
all 11694
imp 11695 89
* 1 11692
+ 11697 261
= 17 11698
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 11696 11703
imp 11704 89
imp 11705 89
imp 11689 11706
imp 11707 89
imp 11708 89
imp 393 11709
imp 11710 89
imp 11711 89
all 11712
imp 11713 89
imp 11714 89
all 11715
imp 11716 89
= 184 9801
imp 11718 89
all 11719
imp 11720 89
imp 11721 1759
all 11722
all 11723
s 9177
* 11725 5
s 11726
= 260 11727
imp 11728 89
all 11729
imp 11730 89
* 1 11727
+ 11732 142
= 17 11733
imp 11734 89
all 11735
imp 11736 89
imp 11737 89
imp 11731 11738
imp 11739 89
imp 11740 89
imp 11724 11741
imp 11742 89
imp 11743 89
imp 393 11744
imp 11745 89
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
* 59 6421
= 11753 17
imp 11754 89
imp 1839 11755
imp 11756 89
imp 11757 89
imp 11752 11758
imp 11759 89
imp 11760 89
imp 11717 11761
imp 11762 89
imp 11763 89
imp 11682 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
all 11770
imp 11771 89
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
all 11776
imp 11777 89
imp 11680 11778
imp 11779 89
imp 11676 11780
imp 11781 89
= 246 6421
imp 11783 89
all 11784
imp 11785 89
= 8 6491
imp 11787 89
all 11788
imp 11789 89
imp 8606 11790
imp 9651 11791
imp 9769 11792
imp 9773 11793
imp 9910 1209
imp 9912 1209
imp 1541 9929
all 11797
all 11798
imp 11799 1636
imp 11800 89
imp 11801 89
imp 393 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11810 9945
imp 11811 89
imp 11812 89
all 11813
imp 11814 89
imp 11815 9964
imp 11816 89
imp 11817 89
imp 11796 11818
imp 11819 89
imp 11820 89
imp 11795 11821
imp 11822 89
imp 11823 89
all 11824
imp 11825 89
imp 9906 11826
imp 9977 487
imp 11828 89
imp 11827 11829
imp 11830 89
imp 953 8776
all 11832
all 11833
imp 11834 1046
imp 11835 89
imp 11836 89
imp 393 11837
imp 11838 89
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 9999
imp 11831 11846
imp 9895 11847
imp 9777 11848
all 11849
imp 10013 1209
imp 10093 5451
imp 11852 89
imp 11853 89
imp 10058 11854
imp 11855 89
imp 11856 89
imp 10021 11857
imp 11858 89
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
all 11863
imp 11864 89
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
all 11869
imp 11870 89
imp 10019 11871
imp 11872 89
imp 11851 11873
imp 11874 89
imp 10173 544
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 554 10191
imp 10184 11881
imp 11882 89
imp 11880 11883
imp 11884 89
imp 11885 89
imp 1603 11886
imp 11887 89
imp 11888 89
imp 10140 11889
imp 11890 89
imp 11891 89
all 11892
imp 11893 89
imp 10134 11894
imp 11895 10209
imp 11896 89
imp 11897 10230
imp 11875 11898
imp 10007 11899
all 11900
all 11901
imp 1167 10448
imp 5623 11903
imp 10348 11904
imp 10238 11905
all 11906
all 11907
all 11908
spec 5635 6326 6063
spec 11909 2026 11910
spec 11902 3100 11911
spec 11850 17 11912
spec 11794 5 11913
mp 11786 11914 6063
mp 11782 11915 6063
mp 11669 11916 6063
mp 11646 11917 6063
mp 11568 11632 11918
mp 11549 11564 11919
* 6423 142
+ 11921 1
= 11922 11360
imp 11923 89
all 11924
imp 11925 89
= 11541 11921
imp 11927 89
all 11928
imp 11929 89
* 17 6491
* 11931 261
= 11555 11932
imp 11933 89
all 11934
imp 11935 89
+ 11932 1
= 11937 5
imp 11938 89
all 11939
imp 11940 89
imp 11941 11559
imp 11936 11942
* 11580 7510
+ 11944 1
= 11945 17
imp 11946 89
all 11947
imp 11948 89
= 11945 5
imp 11950 89
all 11951
imp 11952 89
imp 123 11953
imp 11949 11954
all 11955
* 1 6327
* 11957 127
spec 140 11562 6063
spec 11956 11958 11959
spec 11943 9121 11960
= 11562 11958
= 11540 1
imp 11963 11559
spec 125 11562 6063
spec 11964 11958 11965
* 127 6326
* 1 11967
+ 11968 11968
= 1 11921
= 11921 1
* 1 6326
+ 11972 11972
* 11973 127
* 5 6421
+ 11975 11975
* 11976 142
= 11977 1
* 11972 127
+ 11979 11979
* 11975 142
+ 11981 11981
= 11982 1
+ 11968 11979
* 5 10637
+ 11985 11981
+ 11985 1
= 11986 11987
= 11981 1
* 6326 127
* 1 11990
* 5 10661
= 11992 59
* 6421 1
= 11994 10642
spec 66 6326 6063
spec 11995 127 11996
refl 11991
law 11998
subst 11993 11990 11967 11997 11999
* 11975 1
* 5 11994
= 12001 12002
spec 85 6326 10677
spec 12003 127 12004
subst 11989 11991 11968 12000 12005
refl 11984
law 12007
subst 11988 11979 11968 12006 12008
+ 1 11981
= 11982 12010
refl 11980
law 12012
subst 12011 11979 11968 12006 12013
subst 11983 11984 11969 12009 12014
* 11976 1
+ 12001 12001
= 12016 12017
* 17 6490
+ 12019 5
* 12020 1
* 12019 1
+ 12022 59
= 12021 12023
all 12024
spec 80 11972 6063
spec 12025 11972 12026
spec 12018 127 12027
subst 11978 11980 11969 12015 12028
= 11921 4037
= 6423 1
+ 6326 6326
* 1 12032
* 5 9537
+ 11975 59
= 12034 12035
spec 73 6326 10712
spec 12036 6326 12037
= 6423 59
= 6422 1
* 10717 6326
= 10718 1
* 51 6326
+ 12043 12043
= 10722 1
+ 6326 12043
= 10726 9537
spec 56 6326 6063
refl 12046
law 12049
subst 12047 12043 6326 12048 12050
+ 1 10721
= 10722 12052
refl 12044
law 12054
subst 12053 12043 6326 12048 12055
subst 12045 12046 12032 12051 12056
spec 10741 6326 10748
subst 12042 12044 12032 12057 12058
= 6422 10642
refl 6327
law 12061
subst 12060 377 10717 10767 12062
subst 12040 12041 12032 12059 12063
refl 11957
law 12065
subst 12039 6327 12032 12064 12066
subst 12031 12033 11973 12038 12067
refl 11958
law 12069
subst 12030 11957 11973 12068 12070
subst 11971 11974 11969 12029 12071
subst 11970 11958 11969 12072 12070
* 1295 12032
* 1168 10707
= 12075 1
* 1295 6326
+ 12077 12077
* 1168 6421
+ 12079 12079
= 12080 1
+ 11968 12077
+ 11985 12079
= 12083 11987
* 1168 1
* 5 1952
= 12085 12086
spec 85 127 10677
spec 12087 6326 12088
refl 12082
law 12090
subst 12084 12077 11968 12089 12091
+ 1 12079
= 12080 12093
refl 12078
law 12095
subst 12094 12077 11968 12089 12096
subst 12081 12082 11969 12092 12097
* 1168 9537
+ 12079 12085
= 12099 12100
* 2605 8
* 2605 1
+ 11573 12103
= 12102 12104
all 12105
spec 74 1295 6063
spec 12106 6326 12107
spec 12101 6326 12108
subst 12076 12078 11969 12098 12109
= 11540 12085
refl 11562
law 12112
subst 12111 6327 12032 12064 12113
subst 11963 12074 11969 12110 12114
subst 11963 11969 11958 12073 12115
mp 11962 11966 12116
mp 11930 11961 12117
= 11937 11518
imp 12119 89
all 12120
imp 12121 89
imp 11527 11941
imp 12122 12123
* 127 7510
* 12125 398
+ 12126 1
= 12127 17
imp 12128 89
all 12129
imp 12130 89
= 12127 5
imp 12132 89
all 12133
imp 12134 89
imp 123 12135
imp 12131 12136
all 12137
spec 140 11958 6063
spec 12138 9121 12139
spec 12124 9121 12140
= 143 398
imp 12142 89
all 12143
imp 12144 89
+ 6423 1
= 12146 3100
imp 12147 89
all 12148
imp 12149 89
+ 11931 1
= 12151 5999
imp 12152 89
all 12153
imp 12154 89
* 5999 5
= 11937 12156
imp 12157 89
all 12158
imp 12159 89
imp 7886 12160
imp 12155 12161
+ 12125 1
= 12163 6066
imp 12164 89
all 12165
imp 12166 89
* 12125 17
+ 12168 1
* 6066 5
= 12169 12170
imp 12171 89
all 12172
imp 12173 89
imp 123 12174
imp 12167 12175
all 12176
* 142 8991
+ 12178 1
= 12179 127
imp 12180 89
all 12181
imp 12182 89
* 12178 17
+ 12184 1
= 12185 163
imp 12186 89
all 12187
imp 12188 89
imp 123 12189
imp 12183 12190
all 12191
all 12192
spec 172 11957 6063
spec 12193 3137 12194
spec 12177 127 12195
spec 12162 261 12196
= 11957 3137
= 12151 5
imp 12199 89
all 12200
imp 12201 89
imp 12031 12202
spec 125 11957 6063
spec 12203 3137 12204
+ 10143 1
= 12206 9084
imp 12207 89
all 12208
imp 12209 89
+ 9089 6066
= 17 12211
imp 12212 89
all 12213
imp 12214 89
imp 12215 89
imp 12210 12216
imp 12217 89
imp 12218 89
imp 9082 12219
imp 12220 89
imp 12221 89
imp 393 12222
imp 12223 89
imp 12224 89
all 12225
imp 12226 89
imp 12227 89
all 12228
imp 12229 89
s 12125
+ 12231 1
= 12232 9084
imp 12233 89
all 12234
imp 12235 89
+ 9089 12125
= 17 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 12236 12242
imp 12243 89
imp 12244 89
imp 9082 12245
imp 12246 89
imp 12247 89
imp 393 12248
imp 12249 89
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
all 12254
imp 12255 89
s 12178
+ 12257 1
= 12258 10916
imp 12259 89
all 12260
imp 12261 89
+ 10921 12178
= 17 12263
imp 12264 89
all 12265
imp 12266 89
imp 12267 89
imp 12262 12268
imp 12269 89
imp 12270 89
imp 10914 12271
imp 12272 89
imp 12273 89
imp 393 12274
imp 12275 89
imp 12276 89
all 12277
imp 12278 89
imp 12279 89
all 12280
imp 12281 89
= 422 10916
imp 12283 89
all 12284
imp 12285 89
+ 10921 127
= 17 12287
imp 12288 89
all 12289
imp 12290 89
imp 12291 89
imp 12286 12292
imp 12293 89
imp 12294 89
imp 10914 12295
imp 12296 89
imp 12297 89
imp 393 12298
imp 12299 89
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
all 12304
imp 12305 89
imp 12306 12031
imp 12282 12307
= 260 10979
imp 12309 89
all 12310
imp 12311 89
+ 10984 142
= 17 12313
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
imp 12312 12318
imp 12319 89
imp 12320 89
imp 10974 12321
imp 12322 89
imp 12323 89
imp 393 12324
imp 12325 89
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
imp 11028 119
imp 12332 12333
all 12334
imp 495 11050
all 12336
all 12337
imp 12338 1459
imp 12339 89
imp 12340 89
imp 393 12341
imp 12342 89
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
all 12347
imp 12348 89
imp 12338 531
imp 12350 89
imp 12351 89
imp 393 12352
imp 12353 89
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
all 12358
imp 12359 89
imp 12360 119
imp 12349 12361
all 12362
all 12363
spec 1475 6327 6063
spec 12364 2026 12365
spec 12335 11957 12366
spec 12308 3137 12367
imp 9174 10967
imp 1062 9194
all 12370
all 12371
= 11160 1071
imp 12373 89
all 12374
imp 12375 89
+ 1076 11158
= 17 12377
imp 12378 89
all 12379
imp 12380 89
imp 12381 89
imp 12376 12382
imp 12383 89
imp 12384 89
imp 12372 12385
imp 12386 89
imp 12387 89
imp 393 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
imp 9208 12396
all 12397
spec 1099 6327 6063
spec 12398 491 12399
spec 12369 1 12400
mp 11338 12401 6063
mp 12256 12368 12402
mp 12230 12403 6063
mp 12198 12205 12404
mp 12150 12197 12405
* 127 2026
= 261 12407
imp 8752 12408
= 261 127
imp 8824 12410
imp 12411 89
imp 12409 12412
imp 12413 89
= 1 11240
imp 9580 12415
imp 9647 3589
imp 12417 89
imp 12416 12418
imp 12419 89
imp 12420 7886
* 5 1763
= 1 12422
imp 9906 12423
imp 9977 460
imp 12425 89
imp 12424 12426
imp 12427 89
imp 12428 123
all 12429
spec 5662 491 6063
spec 12430 127 12431
spec 12421 261 12432
mp 12414 12433 6063
mp 12145 12406 12434
mp 11926 12141 12435
= 9121 9121
= 11360 1
imp 12438 11527
spec 125 9121 6063
spec 12439 9121 12440
refl 9121
law 12442
mp 12437 12441 12443
mp 11517 12436 12444
mp 11926 12118 12445
mp 11545 11920 12446
mp 11369 11539 12447
mp 11517 12448 12444
mp 11369 11512 12449
mp 11364 6063 12450
intro 12451
gen 12452
mp 11340 11359 12453
intro 12454
dne 12455
intro 12456
imp 858 9079
all 12458
all 12459
= 12206 7596
imp 12461 89
all 12462
imp 12463 89
+ 7601 6066
= 17 12465
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
imp 12464 12470
imp 12471 89
imp 12472 89
imp 12460 12473
imp 12474 89
imp 12475 89
imp 393 12476
imp 12477 89
imp 12478 89
all 12479
imp 12480 89
imp 12481 89
all 12482
imp 12483 89
subst 12484 5999 1058 6063 6063
mp 11324 12457 12485
intro 12486
= 3088 6066
imp 12488 89
all 12489
imp 12490 89
= 11611 5
imp 12492 89
all 12493
imp 12494 89
= 8 6326
imp 12496 89
all 12497
imp 12498 89
= 6066 1
imp 12499 12500
imp 12495 12501
spec 229 5999 6063
spec 12502 1058 12503
mp 9120 12504 6063
imp 12495 89
= 7 6326
imp 12507 89
all 12508
imp 12509 89
imp 12506 12510
spec 257 5999 6063
spec 12511 398 12512
mp 11298 12513 6063
mp 12491 12505 12514
mp 11299 12487 12515
mp 9125 6063 12516
intro 12517
= 143 9121
imp 12519 89
all 12520
imp 12521 89
= 2128 142
imp 12523 89
all 12524
imp 12525 89
= 2713 261
imp 12527 89
all 12528
imp 12529 89
imp 7886 6136
imp 12530 12531
= 4773 17
imp 12533 89
all 12534
imp 12535 89
imp 123 11381
imp 12536 12537
all 12538
spec 140 261 6063
spec 12539 127 12540
spec 12532 9049 12541
= 398 1
imp 12543 6136
spec 125 261 6063
spec 12544 127 12545
= 2394 1
* 127 51
spec 53 127 6063
= 2394 1952
imp 397 8657
all 12551
all 12552
imp 12553 435
imp 12554 89
imp 12555 89
imp 393 12556
imp 12557 89
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
all 12562
imp 12563 89
imp 397 8844
all 12565
all 12566
imp 12567 435
imp 12568 89
imp 12569 89
imp 393 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 12578 447
spec 449 1058 6063
spec 12579 1 12580
imp 858 8844
all 12582
all 12583
imp 12584 8096
imp 12585 89
imp 12586 89
imp 393 12587
imp 12588 89
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 8757 487
imp 8759 487
imp 495 8776
all 12598
all 12599
imp 12600 531
imp 12601 89
imp 12602 89
imp 393 12603
imp 12604 89
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
all 12609
imp 12610 89
imp 12611 8792
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 12616 8811
imp 12617 89
imp 12618 89
imp 12597 12619
imp 12620 89
imp 12621 89
imp 12596 12622
imp 12623 89
imp 12624 89
all 12625
imp 12626 89
imp 8752 12627
imp 8824 206
imp 12629 89
imp 12628 12630
imp 12631 89
imp 12632 206
imp 8909 487
imp 542 8912
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 8918 560
imp 553 12640
imp 12641 89
imp 12639 12642
imp 12643 89
imp 12644 89
imp 12634 12645
imp 12646 89
imp 12647 89
imp 488 12648
imp 12649 89
imp 12650 89
all 12651
imp 12652 89
imp 482 12653
imp 12654 578
imp 12655 89
imp 12656 206
all 12657
imp 467 12658
spec 584 3137 6063
spec 12659 1058 12660
mp 8637 12661 6063
spec 12633 5 12662
mp 8641 12663 6063
subst 12595 5 0 12664 6063
mp 12564 12581 12665
refl 555
law 12667
subst 12550 1 51 12666 12668
subst 12547 12548 127 12549 12669
= 4948 8676
imp 12671 89
all 12672
imp 12673 89
+ 8681 398
= 3108 12675
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
imp 12674 12680
imp 12681 89
= 7 8861
imp 12683 89
all 12684
imp 12685 89
+ 8866 5
= 3137 12687
imp 12688 89
all 12689
imp 12690 89
imp 12691 89
imp 12686 12692
imp 12693 89
imp 12694 12543
imp 11424 12695
= 184 9269
imp 12697 89
all 12698
imp 12699 89
+ 9274 17
= 3100 12701
imp 12702 89
all 12703
imp 12704 89
imp 12705 89
imp 12700 12706
imp 12707 89
imp 11436 119
imp 12708 12709
all 12710
* 282 3100
s 12712
= 184 12713
imp 12714 89
all 12715
imp 12716 89
* 1 12713
+ 12718 17
= 5999 12719
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 12717 12724
imp 12725 89
= 7 12713
imp 12727 89
all 12728
imp 12729 89
+ 12718 5
= 5999 12731
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
imp 12730 12736
imp 12737 89
imp 12738 119
imp 12726 12739
all 12740
all 12741
= 6066 350
imp 12743 89
all 12744
imp 12745 89
imp 12746 89
imp 348 12747
imp 12748 89
= 6066 362
imp 12750 89
all 12751
imp 12752 89
imp 12753 89
imp 361 12754
imp 12755 89
imp 12756 119
imp 12749 12757
all 12758
all 12759
all 12760
spec 375 2720 6063
spec 12761 1739 12762
spec 12742 6920 12763
spec 12711 261 12764
spec 12696 555 12765
mp 12682 12766 6063
mp 8689 12767 6063
subst 12543 555 127 12670 12768
mp 12410 12546 12769
mp 12526 12542 12770
* 3137 127
+ 12772 1
= 12773 9121
imp 12774 89
all 12775
imp 12776 89
= 143 12772
imp 12778 89
all 12779
imp 12780 89
+ 11616 1
= 12782 5
imp 12783 89
all 12784
imp 12785 89
imp 12786 7886
imp 11620 12787
imp 123 6126
imp 4878 12789
all 12790
* 3108 17
spec 140 127 6063
spec 12791 12792 12793
spec 12788 9049 12794
imp 11338 7360
all 12796
imp 11297 12781
imp 12798 89
imp 12797 12799
mp 12798 6063 6063
intro 12801
intro 12802
mp 12800 6063 12803
intro 12804
dne 12805
mp 11297 12806 6063
mp 12781 12795 12807
= 12792 9049
= 12772 1
imp 12810 12786
spec 125 12792 6063
spec 12811 9049 12812
* 3137 1
= 12772 12814
* 17 1058
= 142 12816
imp 8570 12817
= 142 17
imp 8637 12819
imp 12820 89
imp 12818 12821
mp 12820 6063 6063
intro 12823
intro 12824
mp 12822 6063 12825
intro 12826
dne 12827
mp 8637 12828 6063
refl 142
law 12830
subst 3686 142 17 12829 12831
refl 12792
law 12833
subst 12815 17 142 12832 12834
mp 12809 12813 12835
mp 12777 12808 12836
mp 12522 12771 12837
mp 9125 6063 12838
intro 12839
= 2497 9121
imp 12841 89
all 12842
imp 12843 89
= 2128 2394
imp 12845 89
all 12846
imp 12847 89
= 11365 5
imp 12849 89
all 12850
imp 12851 89
imp 12852 6136
imp 11373 12853
spec 12539 555 12540
spec 12854 9049 12855
= 261 555
spec 12544 555 12545
mp 12857 12858 12768
mp 12848 12856 12859
* 12772 2026
+ 12861 1
= 12862 9121
imp 12863 89
all 12864
imp 12865 89
= 2497 12861
imp 12867 89
all 12868
imp 12869 89
* 11616 1798
= 11365 12871
imp 12872 89
all 12873
imp 12874 89
+ 12871 1
= 12876 5
imp 12877 89
all 12878
imp 12879 89
imp 12880 12852
imp 12875 12881
= 9220 17
imp 12883 89
all 12884
imp 12885 89
imp 123 11377
imp 12886 12887
all 12888
* 12792 1058
spec 140 555 6063
spec 12889 12890 12891
spec 12882 9049 12892
= 8 2026
imp 12894 89
all 12895
imp 12896 89
* 11616 5
= 11365 12898
imp 12899 89
all 12900
imp 12901 89
imp 123 12902
imp 11620 12903
* 398 17
+ 12905 1
* 9542 5
= 12906 12907
imp 12908 89
all 12909
imp 12910 89
imp 123 12911
imp 9546 12912
all 12913
= 2713 127
imp 12915 89
all 12916
imp 12917 89
= 4576 163
imp 12919 89
all 12920
imp 12921 89
imp 123 12922
imp 12918 12923
all 12924
all 12925
spec 172 127 6063
spec 12926 12792 12927
spec 12914 1 12928
spec 12904 1058 12929
mp 12781 12930 12807
s 6327
+ 12932 1
= 12933 6326
imp 12934 89
all 12935
imp 12936 89
imp 12937 7248
= 11611 6327
imp 12939 89
all 12940
imp 12941 89
+ 7509 127
= 12943 7510
= 184 9676
imp 12945 89
all 12946
imp 12947 89
imp 12948 1759
all 12949
all 12950
* 10459 5
s 12952
= 1652 12953
imp 12954 89
all 12955
imp 12956 89
* 1 12953
+ 12958 261
= 17 12959
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 12957 12964
imp 12965 89
imp 12966 89
imp 12951 12967
imp 12968 89
imp 12969 89
imp 393 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
= 184 9675
imp 12979 89
all 12980
imp 12981 89
imp 12982 1759
all 12983
all 12984
s 9130
* 12986 5
s 12987
= 260 12988
imp 12989 89
all 12990
imp 12991 89
* 1 12988
+ 12993 142
= 17 12994
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 12992 12999
imp 13000 89
imp 13001 89
imp 12985 13002
imp 13003 89
imp 13004 89
imp 393 13005
imp 13006 89
imp 13007 89
all 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
* 59 6326
= 13014 17
imp 13015 89
imp 1839 13016
imp 13017 89
imp 13018 89
imp 13013 13019
imp 13020 89
imp 13021 89
imp 12978 13022
imp 13023 89
imp 13024 89
imp 12944 13025
imp 13026 89
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
all 13037
imp 13038 89
imp 12942 13039
imp 13040 89
imp 12938 13041
imp 13042 89
= 12206 2026
imp 13044 89
all 13045
imp 13046 89
* 6066 6066
+ 13048 1
= 13049 6327
imp 13050 89
all 13051
imp 13052 89
* 10143 10143
= 12933 13054
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 13053 13059
imp 13060 89
* 6326 6326
+ 13062 1
= 13063 6422
imp 13064 89
all 13065
imp 13066 89
* 10365 10365
= 11671 13068
imp 13069 89
all 13070
imp 13071 89
imp 13072 89
imp 13067 13073
imp 13074 89
+ 10365 1
= 13076 1798
imp 13077 89
all 13078
imp 13079 89
imp 11635 531
imp 13081 89
imp 13082 89
imp 393 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
all 13089
imp 13090 89
= 8 1798
imp 13092 89
all 13093
imp 13094 89
imp 8752 13095
imp 13091 13096
imp 11669 13097
imp 11782 13098
imp 13080 13099
imp 13075 13100
* 6421 6421
+ 13102 1
= 13103 6491
imp 13104 89
all 13105
imp 13106 89
s 6421
* 13108 13108
= 9653 13109
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 13107 13114
imp 13115 89
+ 13108 1
= 13117 1763
imp 13118 89
all 13119
imp 13120 89
imp 9584 1209
imp 1541 9602
all 13123
all 13124
imp 13125 1636
imp 13126 89
imp 13127 89
imp 393 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 13136 8912
imp 13137 89
imp 13138 89
all 13139
imp 13140 89
imp 13141 9634
imp 13142 89
imp 13143 89
imp 8910 13144
imp 13145 89
imp 13146 89
imp 13122 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
imp 9580 13152
imp 9647 487
imp 13154 89
imp 13153 13155
imp 13156 89
imp 953 8592
all 13158
all 13159
imp 13160 1046
imp 13161 89
imp 13162 89
imp 393 13163
imp 13164 89
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
all 13169
imp 13170 89
= 8 1763
imp 13172 89
all 13173
imp 13174 89
imp 9580 13175
imp 13171 13176
imp 13157 13177
imp 9769 13178
imp 13121 13179
imp 13116 13180
all 13181
* 6490 6490
+ 13183 1
= 13184 7510
imp 13185 89
all 13186
imp 13187 89
s 6490
* 13189 13189
= 9779 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13188 13195
imp 13196 89
+ 13189 1
= 13198 3740
imp 13199 89
all 13200
imp 13201 89
imp 9783 1209
imp 9865 5451
imp 13204 89
imp 13205 89
imp 9830 13206
imp 13207 89
imp 13208 89
imp 9791 13209
imp 13210 89
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
all 13221
imp 13222 89
imp 9789 13223
imp 13224 89
imp 13203 13225
imp 13226 89
imp 11810 544
imp 13228 89
imp 13229 89
all 13230
imp 13231 89
imp 554 9961
imp 9954 13233
imp 13234 89
imp 13232 13235
imp 13236 89
imp 13237 89
imp 1603 13238
imp 13239 89
imp 13240 89
imp 11795 13241
imp 13242 89
imp 13243 89
all 13244
imp 13245 89
imp 9906 13246
imp 13247 11829
imp 13248 89
= 8 3740
imp 13250 89
all 13251
imp 13252 89
imp 9906 13253
imp 11845 13254
imp 13249 13255
imp 13227 13256
imp 13202 13257
imp 13197 13258
all 13259
all 13260
* 7509 7509
+ 13262 1
= 13263 8991
imp 13264 89
all 13265
imp 13266 89
s 7509
* 13268 13268
= 10009 13269
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 13267 13274
imp 13275 89
+ 13268 1
= 13277 142
imp 13278 89
all 13279
imp 13280 89
imp 11875 5989
imp 13281 13282
imp 13276 13283
all 13284
all 13285
all 13286
= 5899 9063
imp 13288 89
all 13289
imp 13290 89
= 10240 5907
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 13291 13296
imp 13297 89
imp 10348 5989
imp 5390 13299
imp 13298 13300
all 13301
all 13302
all 13303
all 13304
spec 5997 6066 6063
spec 13305 5999 13306
spec 13287 1058 13307
spec 13261 3137 13308
spec 13182 5 13309
spec 13101 1 13310
mp 13061 13311 6063
= 3088 2026
imp 13313 89
all 13314
imp 13315 89
= 4853 5
imp 13317 89
all 13318
imp 13319 89
= 13076 5
imp 13321 89
all 13322
imp 13323 89
imp 13320 13324
imp 13080 13325
= 13117 17
imp 13327 89
all 13328
imp 13329 89
= 13117 5
imp 13331 89
all 13332
imp 13333 89
imp 123 13334
imp 13330 13335
all 13336
spec 140 8889 6063
spec 13337 1058 13338
spec 13326 1058 13339
= 13076 6
imp 13341 89
all 13342
imp 13343 89
imp 12495 13344
spec 190 5999 6063
spec 13345 398 13346
mp 11297 13347 6063
mp 13047 13340 13348
spec 107 1058 6063
mp 13316 13349 13350
mp 13047 13312 13351
mp 13043 13352 6063
mp 8641 13353 6063
mp 8671 13354 6063
mp 8570 13355 6063
mp 12897 12931 13356
mp 12870 12893 13357
= 12890 9049
= 12861 1
imp 13360 12880
spec 125 12890 6063
spec 13361 9049 13362
* 3108 12816
* 3137 12407
= 13365 12814
mp 12818 6063 6063
intro 13367
intro 13368
mp 12822 6063 13369
intro 13370
dne 13371
mp 8570 13372 6063
subst 3686 142 12816 13373 12831
refl 13364
law 13375
subst 13366 12816 142 13374 13376
* 398 3108
* 17 13378
* 17 3108
+ 13379 13380
= 1 13365
= 13365 1
+ 17 9458
* 3108 13384
+ 127 9489
* 3137 13386
= 13387 1
+ 13380 13379
* 127 3137
+ 13390 1
+ 1 13390
= 13391 13392
spec 15 13380 6063
spec 13393 13379 13394
* 3108 9458
+ 12792 13396
* 3137 9489
+ 12772 13398
= 13399 1
+ 13380 13396
+ 13390 13398
= 13402 13391
= 13398 1
* 3108 398
* 17 13405
* 3137 491
* 127 13407
= 13408 555
* 1 3137
= 12814 13410
spec 66 3108 6063
spec 13411 398 13412
refl 13406
law 13414
subst 13409 13405 13378 13413 13415
* 13380 398
* 13390 1
* 127 12814
= 13418 13419
* 2394 1
* 142 59
= 13421 13422
all 13423
spec 86 17 6063
spec 13424 3108 13425
spec 13420 398 13426
* 12792 398
* 12772 491
* 1 491
= 13429 13430
spec 13411 17 13412
refl 13428
law 13433
subst 13431 12792 13380 13432 13434
= 1 13429
* 12772 1
* 3137 555
= 13437 13438
* 3100 5
* 13440 1
* 3100 59
= 13441 13442
all 13443
spec 86 3108 6063
spec 13444 17 13445
spec 13439 398 13446
subst 13436 13428 13396 13447 13434
subst 13404 13428 13417 13435 13448
subst 13404 13417 13406 13427 13449
subst 13404 13406 13379 13416 13450
refl 13401
law 13452
subst 13403 13396 13379 13451 13453
+ 1 13398
= 13399 13455
refl 13397
law 13457
subst 13456 12792 13380 13432 13458
subst 13400 13401 13389 13454 13459
* 3137 128
+ 12772 12814
= 13461 13462
* 3100 8
* 3100 1
+ 13440 13465
= 13464 13466
all 13467
spec 74 3108 6063
spec 13468 17 13469
spec 13463 9458 13470
subst 13388 13397 13389 13460 13471
subst 13388 13389 13381 13395 13472
= 12407 1
+ 51 398
* 17 13475
+ 51 491
* 127 13477
= 13478 1
* 17 51
+ 13480 9458
+ 12548 9489
+ 1 9489
= 13482 13483
spec 53 17 6063
refl 13481
law 13486
subst 13484 13480 17 13485 13487
* 127 246
+ 12548 555
= 13489 13490
* 142 8
+ 2394 1952
= 13492 13493
all 13494
spec 74 17 6063
spec 13495 51 13496
spec 13491 398 13497
subst 13479 13481 13384 13488 13498
= 12407 555
= 2026 1
+ 398 51
+ 1 491
= 2713 13503
spec 15 398 6063
spec 13504 51 13505
+ 491 51
= 1 13507
= 13507 1
+ 398 0
s 13510
+ 491 0
s 13512
= 13513 208
add0 398
law 13515
refl 13511
law 13517
subst 13514 13510 398 13516 13518
addS 398 0
law 13520
subst 13509 13511 1058 13519 13521
refl 13502
law 13523
subst 13508 13502 1058 13522 13524
subst 13501 13502 13475 13506 13525
refl 12816
law 13527
subst 13500 1058 13475 13526 13528
subst 13474 13476 13384 13499 13529
subst 13366 12816 13384 13530 13376
subst 13383 13385 13381 13473 13531
subst 13382 13364 13381 13532 13376
* 13380 13475
* 13390 13477
= 13535 1
* 13380 51
+ 13537 13417
* 13390 51
* 13390 491
+ 13539 13540
= 13541 1
+ 13380 13417
+ 13390 13540
= 13544 13391
= 13540 1
subst 13546 13406 13379 13416 13427
refl 13543
law 13548
subst 13545 13417 13379 13547 13549
+ 1 13540
= 13541 13551
spec 53 13380 6063
refl 13538
law 13554
subst 13552 13537 13380 13553 13555
subst 13542 13543 13389 13550 13556
* 13390 246
+ 13539 13418
= 13558 13559
* 142 3100
* 13561 8
* 13561 5
* 13561 1
+ 13563 13564
= 13562 13565
all 13566
spec 74 13380 6063
spec 13567 51 13568
spec 13560 398 13569
subst 13536 13538 13389 13557 13570
subst 13536 13389 13381 13395 13571
* 13380 1058
* 13390 2026
= 13574 13418
refl 13573
law 13576
subst 13575 1058 13475 13526 13577
* 1 2026
= 12861 13579
refl 12890
law 13581
subst 13580 12792 13380 13432 13582
subst 13360 13573 13534 13578 13583
subst 13360 13534 13381 13572 13584
subst 13360 13381 13364 13533 13585
subst 13360 13364 9049 13377 13586
mp 13359 13363 13587
mp 12866 13358 13588
mp 12844 12860 13589
mp 9125 6063 13590
intro 13591
mp 8637 12840 13592
intro 13593
dne 13594
mp 9125 6063 13595
intro 13596
mp 11298 12518 13597
intro 13598
dne 13599
intro 13600
mp 9126 11293 13601
intro 13602
intro 13603
mp 8689 6063 6063
intro 13605
intro 13606
mp 8691 6063 13607
intro 13608
dne 13609
mp 8689 13604 13610
intro 13611
mp 8671 6063 6063
intro 13613
intro 13614
mp 8691 6063 13615
intro 13616
dne 13617
mp 8671 13612 13618
intro 13619
mp 8692 6063 6063
intro 13621
intro 13622
mp 8694 6063 13623
intro 13624
dne 13625
mp 8692 13620 13626
intro 13627
mp 8641 6063 6063
intro 13629
intro 13630
mp 8694 6063 13631
intro 13632
dne 13633
mp 8641 13628 13634
intro 13635
mp 8695 13636 6063
mp 9129 6063 13637
intro 13638
gen 13639
mp 8697 6063 13640
intro 13641
dne 13642
mp 9057 6063 13643
intro 13644
gen 13645
mp 8700 8985 13646
intro 13647
dne 13648
intro 13649
* 8701 491
s 13651
= 422 13652
imp 13653 89
all 13654
imp 13655 89
* 1 13652
+ 13657 127
= 496 13658
imp 13659 89
all 13660
imp 13661 89
imp 13662 89
imp 13656 13663
imp 13664 89
= 4948 3100
imp 13666 89
all 13667
imp 13668 89
* 1058 496
s 13670
= 184 13671
imp 13672 89
all 13673
imp 13674 89
* 1 13671
+ 13676 17
= 992 13677
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13675 13682
imp 13683 89
* 6920 496
s 13685
= 7 13686
imp 13687 89
all 13688
imp 13689 89
* 1 13686
+ 13691 5
= 992 13692
imp 13693 89
all 13694
imp 13695 89
imp 13696 89
imp 13690 13697
imp 13698 89
= 378 1058
imp 13700 89
all 13701
imp 13702 89
= 59 2026
imp 13704 89
all 13705
imp 13706 89
= 1 1058
imp 459 13708
imp 13707 13709
all 13710
imp 13711 89
imp 13703 13712
imp 13713 89
* 5 262
= 1 13715
imp 13714 13716
imp 13714 89
imp 13718 460
imp 13719 89
imp 13717 13720
imp 13721 89
imp 13699 13722
imp 13684 13723
imp 13669 13724
= 3088 5999
imp 13726 89
all 13727
imp 13728 89
* 2026 992
s 13730
= 184 13731
imp 13732 89
all 13733
imp 13734 89
* 1 13731
+ 13736 17
= 1604 13737
imp 13738 89
all 13739
imp 13740 89
imp 13741 89
imp 13735 13742
imp 13743 89
* 8398 992
s 13745
= 7 13746
imp 13747 89
all 13748
imp 13749 89
* 1 13746
+ 13751 5
= 1604 13752
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 13750 13757
imp 13758 89
* 5 1058
= 1 13760
imp 8570 13761
imp 8637 460
imp 13763 89
imp 13762 13764
imp 13765 89
imp 13759 13766
imp 13744 13767
imp 13729 13768
all 13769
= 422 6066
imp 13771 89
all 13772
imp 13773 89
* 1366 1604
s 13775
= 7 13776
imp 13777 89
all 13778
imp 13779 89
* 1 13776
+ 13781 5
= 1739 13782
imp 13783 89
all 13784
imp 13785 89
imp 13786 89
imp 13780 13787
imp 13788 89
imp 13789 5659
imp 7456 13790
imp 13774 13791
all 13792
all 13793
spec 13794 142 6063
spec 13770 1 13795
spec 13725 17 13796
mp 8971 13797 6063
mp 8455 13798 6063
mp 13665 13799 6063
mp 8555 13650 13800
intro 13801
= 1597 3137
imp 13803 89
all 13804
imp 13805 89
= 2128 3100
imp 13807 89
all 13808
imp 13809 89
= 422 8728
imp 13811 89
all 13812
imp 13813 89
+ 8733 127
= 2720 13815
imp 13816 89
all 13817
imp 13818 89
imp 13819 89
imp 13814 13820
imp 13821 89
= 7 13671
imp 13823 89
all 13824
imp 13825 89
+ 13676 5
= 992 13827
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
imp 13826 13832
imp 13833 89
imp 1743 9007
all 13835
all 13836
imp 13837 5192
imp 13838 89
imp 13839 89
imp 393 13840
imp 13841 89
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
all 13846
imp 13847 89
= 143 1408
imp 13849 89
all 13850
imp 13851 89
imp 13848 13852
all 13853
= 9044 398
imp 13855 89
all 13856
imp 13857 89
* 3108 5
= 128 13859
imp 13860 89
all 13861
imp 13862 89
imp 13858 13863
imp 13864 89
imp 13854 13865
imp 13866 89
imp 13834 13867
imp 13822 13868
imp 13810 13869
= 2713 5999
imp 13871 89
all 13872
imp 13873 89
* 8398 2720
s 13875
= 184 13876
imp 13877 89
all 13878
imp 13879 89
* 1 13876
+ 13881 17
= 3108 13882
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
imp 13880 13887
imp 13888 89
= 7 13731
imp 13890 89
all 13891
imp 13892 89
+ 13736 5
= 1604 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
imp 11338 6798
all 13902
* 3137 5
= 25 13904
imp 13905 89
all 13906
imp 13907 89
imp 11297 13908
imp 13909 89
imp 13903 13910
imp 13911 89
imp 13901 13912
imp 13889 13913
imp 13874 13914
all 13915
spec 13916 5 6063
spec 13870 1 13917
= 1597 262
imp 13919 89
all 13920
imp 13921 89
= 2128 1058
imp 13923 89
all 13924
imp 13925 89
imp 8975 6126
imp 13926 13927
spec 6139 259 6140
spec 13928 3108 13929
spec 117 142 6063
mp 13922 13930 13931
mp 8971 13932 6063
mp 13806 13918 13933
mp 8716 13934 6063
mp 8455 13935 6063
mp 8532 13802 13936
mp 8503 6063 13937
intro 13938
gen 13939
mp 8457 8474 13940
intro 13941
dne 13942
mp 8440 6063 13943
intro 13944
gen 13945
mp 8358 8390 13946
intro 13947
dne 13948
intro 13949
intro 13950
intro 13951
gen 13952
gen 13953
intro 13954
gen 13955
mp 6964 8341 13956
spec 6877 496 13957
spec 6816 127 13958
spec 6748 1 13959
spec 107 496 6063
mp 6695 13960 13961
mp 6690 13962 6063
mp 6674 13963 6063
mp 6061 6659 13964
intro 13965
intro 13966
intro 13967
intro 13968
intro 13969
intro 13970
intro 13971
intro 13972
intro 13973
intro 13974
gen 13975
gen 13976
gen 13977
gen 13978
gen 13979
gen 13980
gen 13981
gen 13982
gen 13983
gen 13984
gen 13985
intro 13986
imp 4188 512
all 13988
all 13989
= 4948 4193
imp 13991 89
all 13992
imp 13993 89
+ 4198 398
= 17 13995
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
imp 13994 14000
imp 14001 89
imp 14002 89
imp 13990 14003
imp 14004 89
imp 14005 89
imp 393 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
imp 1229 1459
imp 14015 89
imp 14016 89
imp 393 14017
imp 14018 89
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
imp 4188 1226
all 14026
all 14027
imp 14028 4207
imp 14029 89
imp 14030 89
imp 393 14031
imp 14032 89
imp 14033 89
all 14034
imp 14035 89
imp 14036 89
all 14037
imp 14038 89
imp 14039 123
imp 14025 14040
imp 486 14041
imp 1583 14042
imp 1623 1560
imp 14044 89
imp 14045 89
imp 393 14046
imp 14047 89
imp 14048 89
all 14049
imp 14050 89
imp 14051 89
all 14052
imp 14053 89
imp 4188 1620
all 14055
all 14056
imp 14057 4207
imp 14058 89
imp 14059 89
imp 393 14060
imp 14061 89
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
all 14066
imp 14067 89
imp 14068 123
imp 14054 14069
imp 1207 14070
imp 4905 14071
all 14072
= 1597 127
imp 14074 89
all 14075
imp 14076 89
imp 2154 3375
imp 14078 89
imp 14079 89
imp 393 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
imp 2210 123
imp 14088 14089
imp 14077 14090
imp 4548 14091
all 14092
all 14093
= 246 496
imp 14095 89
all 14096
imp 14097 89
imp 2779 1560
imp 14099 89
imp 14100 89
imp 393 14101
imp 14102 89
imp 14103 89
all 14104
imp 14105 89
imp 14106 89
all 14107
imp 14108 89
imp 2952 123
imp 14109 14110
imp 147 14111
imp 14098 14112
all 14113
all 14114
all 14115
spec 1591 127 6063
spec 14116 5 14117
spec 14094 51 14118
spec 14073 1 14119
spec 14043 127 14120
imp 454 659
imp 6555 14122
imp 123 659
imp 655 14124
all 14125
spec 140 51 6063
spec 14126 377 14127
spec 14123 127 14128
spec 117 51 6063
mp 6555 14129 14130
mp 1203 6063 6063
intro 14132
intro 14133
mp 3594 6063 14134
intro 14135
dne 14136
mp 1203 14131 14137
mp 730 14121 14138
+ 6970 1
= 14140 491
imp 14141 89
all 14142
imp 14143 89
imp 14144 489
= 2713 6969
imp 14146 89
all 14147
imp 14148 89
+ 1604 127
= 14150 6101
= 184 6411
imp 14152 89
all 14153
imp 14154 89
imp 14155 1759
all 14156
all 14157
s 5560
* 14159 5
s 14160
= 1652 14161
imp 14162 89
all 14163
imp 14164 89
* 1 14161
+ 14166 261
= 17 14167
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
imp 14165 14172
imp 14173 89
imp 14174 89
imp 14158 14175
imp 14176 89
imp 14177 89
imp 393 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
imp 3107 6266
imp 14187 89
imp 14188 89
imp 393 14189
imp 14190 89
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
all 14195
imp 14196 89
imp 14197 3311
imp 14198 89
imp 14199 89
imp 14186 14200
imp 14201 89
imp 14202 89
imp 14151 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 14208 89
all 14209
imp 14210 89
imp 14211 89
all 14212
imp 14213 89
imp 14214 89
all 14215
imp 14216 89
imp 14149 14217
imp 14218 89
imp 14145 14219
imp 14220 89
imp 3692 2245
imp 14222 4364
imp 14223 89
imp 14224 1398
imp 14221 14225
s 5558
+ 14227 1
= 14228 496
imp 14229 89
all 14230
imp 14231 89
imp 14232 487
= 4773 5558
imp 14234 89
all 14235
imp 14236 89
+ 1739 127
= 14238 5568
= 184 6000
imp 14240 89
all 14241
imp 14242 89
imp 14243 1759
all 14244
all 14245
s 5926
* 14247 5
s 14248
= 1652 14249
imp 14250 89
all 14251
imp 14252 89
* 1 14249
+ 14254 261
= 17 14255
imp 14256 89
all 14257
imp 14258 89
imp 14259 89
imp 14253 14260
imp 14261 89
imp 14262 89
imp 14246 14263
imp 14264 89
imp 14265 89
imp 393 14266
imp 14267 89
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
all 14272
imp 14273 89
imp 6281 1759
all 14275
all 14276
imp 14277 6359
imp 14278 89
imp 14279 89
imp 393 14280
imp 14281 89
imp 14282 89
all 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 5718
imp 14289 89
imp 14290 89
imp 14274 14291
imp 14292 89
imp 14293 89
imp 14239 14294
imp 14295 89
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
all 14303
imp 14304 89
imp 14305 89
all 14306
imp 14307 89
imp 14237 14308
imp 14309 89
imp 14233 14310
imp 14311 89
imp 14312 5765
all 14313
imp 5676 1226
all 14315
all 14316
imp 14317 5696
imp 14318 89
imp 14319 89
imp 393 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
imp 14325 89
all 14326
imp 14327 89
= 14140 5
imp 14329 89
all 14330
imp 14331 89
imp 14328 14332
all 14333
imp 5676 1620
all 14335
all 14336
imp 14337 5696
imp 14338 89
imp 14339 89
imp 393 14340
imp 14341 89
imp 14342 89
all 14343
imp 14344 89
imp 14345 89
all 14346
imp 14347 89
= 14228 5
imp 14349 89
all 14350
imp 14351 89
imp 14348 14352
all 14353
+ 7109 1
= 14355 127
imp 14356 89
all 14357
imp 14358 89
imp 14359 487
= 128 5924
imp 14361 89
all 14362
imp 14363 89
= 5778 5934
= 184 6067
imp 14366 89
all 14367
imp 14368 89
imp 14369 1759
all 14370
all 14371
s 6411
* 14373 5
s 14374
= 1652 14375
imp 14376 89
all 14377
imp 14378 89
* 1 14375
+ 14380 261
= 17 14381
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 14379 14386
imp 14387 89
imp 14388 89
imp 14372 14389
imp 14390 89
imp 14391 89
imp 393 14392
imp 14393 89
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
all 14398
imp 14399 89
imp 14400 5830
imp 14401 89
imp 14402 89
imp 14365 14403
imp 14404 89
imp 14405 89
all 14406
imp 14407 89
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
all 14415
imp 14416 89
imp 14364 14417
imp 14418 89
imp 14360 14419
imp 14420 89
imp 4848 1945
imp 14422 89
imp 14423 89
all 14424
imp 14425 89
* 496 1
= 14427 5
imp 14428 89
all 14429
imp 14430 89
imp 14431 89
imp 1951 14432
imp 4782 14433
imp 14434 89
imp 14426 14435
imp 14436 89
imp 14437 89
imp 1210 14438
imp 14439 89
imp 14440 89
imp 4834 14441
imp 14442 89
imp 14443 89
all 14444
imp 14445 89
imp 2710 14446
imp 2710 89
imp 14448 206
imp 14449 89
imp 14447 14450
imp 14451 89
imp 14452 1398
imp 14421 14453
all 14454
all 14455
imp 14354 14456
imp 5676 2151
all 14458
all 14459
imp 14460 5696
imp 14461 89
imp 14462 89
imp 393 14463
imp 14464 89
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 14471 5711
all 14472
= 59 992
imp 14474 89
all 14475
imp 14476 89
= 1 496
imp 459 14478
imp 14477 14479
all 14480
imp 14481 89
imp 4782 14482
imp 14483 89
= 6691 51
imp 14485 89
all 14486
imp 14487 89
imp 14488 487
* 5 3137
s 14490
+ 14491 1
= 14492 404
imp 14493 89
all 14494
imp 14495 89
+ 409 14490
= 142 14497
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 14496 14502
imp 14503 89
imp 328 14504
imp 495 14505
all 14506
all 14507
imp 14508 531
imp 14509 89
imp 14510 89
imp 393 14511
imp 14512 89
imp 14513 89
all 14514
imp 14515 89
imp 14516 89
all 14517
imp 14518 89
imp 14519 1945
imp 14520 89
imp 14521 89
all 14522
imp 14523 89
* 992 1
= 14525 5
imp 14526 89
all 14527
imp 14528 89
imp 14529 89
imp 1951 14530
imp 5142 14531
imp 14532 89
imp 14524 14533
imp 14534 89
imp 14535 89
imp 1210 14536
imp 14537 89
imp 14538 89
imp 14489 14539
imp 14540 89
imp 14541 89
all 14542
imp 14543 89
imp 14484 14544
imp 14484 89
imp 14546 206
imp 14547 89
imp 14545 14548
imp 14549 89
imp 14550 1398
imp 5851 14551
all 14552
all 14553
imp 14473 14554
all 14555
spec 5880 127 6063
spec 14556 5546 14557
spec 14457 261 14558
* 142 142
* 491 491
s 14561
+ 14562 1
= 14563 5682
imp 14564 89
all 14565
imp 14566 89
+ 5687 14561
= 17 14568
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 14567 14573
imp 14574 89
imp 14575 89
imp 14317 14576
imp 14577 89
imp 14578 89
imp 393 14579
imp 14580 89
imp 14581 89
all 14582
imp 14583 89
imp 14584 89
all 14585
imp 14586 89
= 260 5682
imp 14588 89
all 14589
imp 14590 89
+ 5687 142
= 17 14592
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
imp 14591 14597
imp 14598 89
imp 14599 89
imp 14337 14600
imp 14601 89
imp 14602 89
imp 393 14603
imp 14604 89
imp 14605 89
all 14606
imp 14607 89
imp 14608 89
all 14609
imp 14610 89
imp 14348 119
imp 14611 14612
imp 14460 14600
imp 14614 89
imp 14615 89
imp 393 14616
imp 14617 89
imp 14618 89
all 14619
imp 14620 89
imp 14621 89
all 14622
imp 14623 89
imp 14471 119
imp 14624 14625
all 14626
imp 2941 1459
imp 14628 89
imp 14629 89
imp 393 14630
imp 14631 89
imp 14632 89
all 14633
imp 14634 89
imp 14635 89
all 14636
imp 14637 89
imp 2952 119
imp 14638 14639
all 14640
all 14641
spec 1475 142 6063
spec 14642 377 14643
spec 14627 1 14644
spec 14613 14560 14645
mp 14328 14646 6063
= 3088 4193
imp 14648 89
all 14649
imp 14650 89
+ 4198 491
= 17 14652
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 14651 14657
imp 14658 89
imp 14659 89
imp 14028 14660
imp 14661 89
imp 14662 89
imp 393 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
all 14669
imp 14670 89
s 9420
+ 14672 1
= 14673 5682
imp 14674 89
all 14675
imp 14676 89
+ 5687 9420
= 17 14678
imp 14679 89
all 14680
imp 14681 89
imp 14682 89
imp 14677 14683
imp 14684 89
imp 14685 89
imp 14337 14686
imp 14687 89
imp 14688 89
imp 393 14689
imp 14690 89
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
all 14695
imp 14696 89
imp 14068 14697
imp 1062 2151
all 14699
all 14700
* 127 992
s 14702
+ 14703 1
= 14704 1071
imp 14705 89
all 14706
imp 14707 89
+ 1076 14702
= 17 14709
imp 14710 89
all 14711
imp 14712 89
imp 14713 89
imp 14708 14714
imp 14715 89
imp 14716 89
imp 14701 14717
imp 14718 89
imp 14719 89
imp 393 14720
imp 14721 89
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
all 14726
imp 14727 89
imp 5513 14728
all 14729
spec 1099 142 6063
spec 14730 51 14731
spec 14698 142 14732
spec 4218 142 6063
mp 14671 14733 14734
mp 14587 14647 14735
subst 460 1 14560 14736 7546
* 1058 1058
+ 14738 1
= 14739 5898
imp 14740 89
all 14741
imp 14742 89
= 14140 14738
imp 14744 89
all 14745
imp 14746 89
* 2026 2026
= 14228 14748
imp 14749 89
all 14750
imp 14751 89
+ 14748 1
= 14753 5
imp 14754 89
all 14755
imp 14756 89
imp 14757 14352
imp 14752 14758
= 14355 17
imp 14760 89
all 14761
imp 14762 89
= 14355 5
imp 14764 89
all 14765
imp 14766 89
imp 123 14767
imp 14763 14768
all 14769
spec 140 5905 6063
spec 14770 5907 14771
spec 14759 14560 14772
* 398 398
+ 14774 1
= 14775 6969
imp 14776 89
all 14777
imp 14778 89
imp 14747 89
imp 14779 14780
imp 14781 89
= 5882 5558
imp 14783 89
all 14784
imp 14785 89
= 14228 5887
imp 14787 89
all 14788
imp 14789 89
imp 14790 89
imp 14786 14791
imp 14792 89
imp 14793 14790
spec 5896 5900 6063
spec 14794 261 14795
mp 14782 14796 6063
mp 14747 14773 14797
= 4948 261
imp 14799 89
all 14800
imp 14801 89
= 3088 5
imp 14803 89
all 14804
imp 14805 89
* 398 5
= 14753 14807
imp 14808 89
all 14809
imp 14810 89
imp 14806 14811
imp 3092 14812
= 4853 491
imp 14814 89
all 14815
imp 14816 89
* 1798 17
+ 14818 1
= 14819 4589
imp 14820 89
all 14821
imp 14822 89
imp 123 14823
imp 14817 14824
all 14825
= 8753 127
imp 14827 89
all 14828
imp 14829 89
+ 6660 1
= 14831 163
imp 14832 89
all 14833
imp 14834 89
imp 123 14835
imp 14830 14836
all 14837
all 14838
spec 172 262 6063
spec 14839 142 14840
spec 14826 262 14841
spec 14813 142 14842
mp 14802 14843 6063
mp 14802 14844 6063
mp 14743 14798 14845
subst 14352 14560 1 14737 14846
intro 14847
gen 14848
mp 14334 14559 14849
spec 14314 17 14850
spec 14226 5 14851
mp 5986 14852 6063
mp 5623 14853 6063
mp 1109 14139 14854
mp 1167 14855 6063
spec 4218 127 6063
mp 14014 14856 14857
intro 14858
intro 14859
intro 14860
intro 14861
intro 14862
intro 14863
gen 14864
gen 14865
gen 14866
gen 14867
gen 14868
gen 14869
mp 5998 13987 14870
intro 14871
mp 5891 6063 6063
intro 14873
intro 14874
mp 5893 6063 14875
intro 14876
dne 14877
intro 14878
gen 14879
gen 14880
mp 5897 14872 14881
intro 14882
imp 14348 89
all 14884
imp 5513 89
all 14886
imp 14887 89
spec 1104 142 6063
spec 14888 377 14889
imp 14802 489
= 1597 398
imp 14892 89
all 14893
imp 14894 89
= 3232 992
= 1652 3147
imp 14897 89
all 14898
imp 14899 89
+ 3152 261
= 17 14901
imp 14902 89
all 14903
imp 14904 89
imp 14905 89
imp 14900 14906
imp 14907 89
imp 14908 89
imp 3144 14909
imp 14910 89
imp 14911 89
imp 393 14912
imp 14913 89
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
all 14918
imp 14919 89
imp 14920 3314
imp 14921 89
imp 14922 89
imp 14896 14923
imp 14924 89
imp 14925 89
all 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
all 14935
imp 14936 89
imp 14895 14937
imp 14938 89
imp 14891 14939
imp 14940 89
imp 4848 2212
imp 14942 89
imp 14943 89
all 14944
imp 14945 89
imp 2177 14432
imp 4782 14947
imp 14948 89
imp 14946 14949
imp 14950 89
imp 14951 89
imp 2196 14952
imp 14953 89
imp 14954 89
imp 4834 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 2710 14960
imp 14961 14450
imp 14962 89
imp 14963 1398
imp 14941 14964
imp 3092 487
imp 3172 5718
imp 14967 89
imp 14968 89
imp 3136 14969
imp 14970 89
imp 14971 89
imp 3099 14972
imp 14973 89
imp 14974 89
all 14975
imp 14976 89
imp 14977 89
all 14978
imp 14979 89
imp 14980 89
all 14981
imp 14982 89
imp 14983 89
all 14984
imp 14985 89
imp 3097 14986
imp 14987 89
imp 14966 14988
imp 14989 89
imp 14990 14551
all 14991
= 1652 5
imp 14993 89
all 14994
imp 14995 89
imp 14817 487
= 2713 496
imp 14998 89
all 14999
imp 15000 89
= 14150 1739
= 1652 6287
imp 15003 89
all 15004
imp 15005 89
+ 6292 261
= 17 15007
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 15006 15012
imp 15013 89
imp 15014 89
imp 14277 15015
imp 15016 89
imp 15017 89
imp 393 15018
imp 15019 89
imp 15020 89
all 15021
imp 15022 89
imp 15023 89
all 15024
imp 15025 89
imp 14197 5718
imp 15027 89
imp 15028 89
imp 15026 15029
imp 15030 89
imp 15031 89
imp 15002 15032
imp 15033 89
imp 15034 89
all 15035
imp 15036 89
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
all 15041
imp 15042 89
imp 15043 89
all 15044
imp 15045 89
imp 15001 15046
imp 15047 89
imp 14997 15048
imp 15049 89
imp 5158 487
imp 495 5176
all 15052
all 15053
imp 15054 531
imp 15055 89
imp 15056 89
imp 393 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
imp 15062 89
all 15063
imp 15064 89
imp 15065 1945
imp 15066 89
imp 15067 89
all 15068
imp 15069 89
imp 1951 5218
imp 5212 15071
imp 15072 89
imp 15070 15073
imp 15074 89
imp 15075 89
imp 1210 15076
imp 15077 89
imp 15078 89
imp 15051 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
imp 5153 15084
imp 5234 206
imp 15086 89
imp 15085 15087
imp 15088 89
imp 15089 1398
imp 15050 15090
all 15091
all 15092
imp 8975 15093
imp 14471 15094
imp 5676 2736
all 15096
all 15097
imp 15098 5696
imp 15099 89
imp 15100 89
imp 393 15101
imp 15102 89
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
all 15107
imp 15108 89
= 8753 142
imp 15110 89
all 15111
imp 15112 89
imp 15113 487
= 143 992
imp 15115 89
all 15116
imp 15117 89
= 5396 2720
imp 6374 1759
all 15120
all 15121
= 1652 6380
imp 15123 89
all 15124
imp 15125 89
+ 6385 261
= 17 15127
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
imp 15126 15132
imp 15133 89
imp 15134 89
imp 15122 15135
imp 15136 89
imp 15137 89
imp 393 15138
imp 15139 89
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
all 15144
imp 15145 89
imp 15146 5721
imp 15147 89
imp 15148 89
imp 15119 15149
imp 15150 89
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
all 15155
imp 15156 89
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
all 15161
imp 15162 89
imp 15118 15163
imp 15164 89
imp 15114 15165
imp 15166 89
= 59 1739
imp 15168 89
all 15169
imp 15170 89
= 1 1604
imp 459 15172
imp 15171 15173
all 15174
imp 15175 89
imp 5212 15176
imp 15177 89
= 6249 51
imp 15179 89
all 15180
imp 15181 89
imp 15182 487
* 5 5999
s 15184
+ 15185 1
= 15186 404
imp 15187 89
all 15188
imp 15189 89
+ 409 15184
= 142 15191
imp 15192 89
all 15193
imp 15194 89
imp 15195 89
imp 15190 15196
imp 15197 89
imp 328 15198
imp 495 15199
all 15200
all 15201
imp 15202 531
imp 15203 89
imp 15204 89
imp 393 15205
imp 15206 89
imp 15207 89
all 15208
imp 15209 89
imp 15210 89
all 15211
imp 15212 89
imp 15213 1945
imp 15214 89
imp 15215 89
all 15216
imp 15217 89
= 378 1739
imp 15219 89
all 15220
imp 15221 89
= 7893 5
imp 15223 89
all 15224
imp 15225 89
imp 15226 89
imp 1951 15227
imp 15222 15228
imp 15229 89
imp 15218 15230
imp 15231 89
imp 15232 89
imp 1210 15233
imp 15234 89
imp 15235 89
imp 15183 15236
imp 15237 89
imp 15238 89
all 15239
imp 15240 89
imp 15178 15241
imp 15178 89
imp 15243 206
imp 15244 89
imp 15242 15245
imp 15246 89
imp 15247 1398
imp 15167 15248
all 15249
all 15250
imp 14806 15251
imp 15109 15252
all 15253
imp 5676 4798
all 15255
all 15256
imp 15257 5696
imp 15258 89
imp 15259 89
imp 393 15260
imp 15261 89
imp 15262 89
all 15263
imp 15264 89
imp 15265 89
all 15266
imp 15267 89
= 59 2720
imp 15269 89
all 15270
imp 15271 89
imp 459 8019
imp 15272 15273
all 15274
imp 15275 89
imp 15222 15276
imp 15277 89
= 6321 51
imp 15279 89
all 15280
imp 15281 89
imp 15282 487
* 5 6066
s 15284
+ 15285 1
= 15286 404
imp 15287 89
all 15288
imp 15289 89
+ 409 15284
= 142 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15290 15296
imp 15297 89
imp 328 15298
imp 495 15299
all 15300
all 15301
imp 15302 531
imp 15303 89
imp 15304 89
imp 393 15305
imp 15306 89
imp 15307 89
all 15308
imp 15309 89
imp 15310 89
all 15311
imp 15312 89
imp 15313 1945
imp 15314 89
imp 15315 89
all 15316
imp 15317 89
= 378 2720
imp 15319 89
all 15320
imp 15321 89
* 2720 1
= 15323 5
imp 15324 89
all 15325
imp 15326 89
imp 15327 89
imp 1951 15328
imp 15322 15329
imp 15330 89
imp 15318 15331
imp 15332 89
imp 15333 89
imp 1210 15334
imp 15335 89
imp 15336 89
imp 15283 15337
imp 15338 89
imp 15339 89
all 15340
imp 15341 89
imp 15278 15342
imp 15278 89
imp 15344 206
imp 15345 89
imp 15343 15346
imp 15347 89
imp 15348 1398
imp 5742 15349
all 15350
all 15351
imp 5711 15352
imp 15268 15353
all 15354
all 15355
spec 5773 261 6063
spec 15356 142 15357
spec 15254 127 15358
spec 15095 1 15359
mp 14348 15360 6063
imp 14471 8975
spec 15362 1 6063
mp 14348 15363 6063
mp 14996 15361 15364
spec 14992 17 15365
spec 14965 5 15366
mp 5475 15367 6063
mp 5497 15368 6063
mp 1109 6063 15369
intro 15370
gen 15371
mp 14885 14890 15372
intro 15373
dne 15374
intro 15375
intro 15376
gen 15377
gen 15378
intro 15379
gen 15380
gen 15381
gen 15382
mp 5881 14883 15383
intro 15384
imp 2717 206
imp 2711 206
imp 953 2736
all 15388
all 15389
imp 15390 1046
imp 15391 89
imp 15392 89
imp 393 15393
imp 15394 89
imp 15395 89
all 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
= 8 491
imp 15402 89
all 15403
imp 15404 89
= 3088 497
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
imp 15405 15410
imp 15411 89
imp 15412 89
imp 15401 15413
imp 15414 89
imp 15415 89
all 15416
imp 15417 89
imp 4905 15418
imp 2699 15419
imp 15420 89
imp 15387 15421
imp 15422 89
imp 15423 89
imp 15386 15424
imp 15425 89
imp 15426 89
all 15427
= 422 1211
imp 15429 89
all 15430
imp 15431 89
imp 15432 89
imp 693 15433
imp 15434 89
imp 15435 89
imp 5354 15436
imp 15437 89
imp 15438 89
all 15439
imp 15440 89
imp 655 15441
imp 4782 15442
imp 15443 89
imp 1153 15444
imp 15445 89
imp 15446 89
imp 5340 15447
imp 15448 89
imp 15449 89
all 15450
imp 15451 89
spec 1437 261 6063
spec 15452 142 15453
imp 123 906
imp 2059 15455
all 15456
spec 140 5 6063
spec 15457 1 15458
spec 138 51 15459
imp 4812 544
imp 15461 89
imp 15462 89
all 15463
imp 15464 89
imp 554 14432
imp 4782 15466
imp 15467 89
imp 15465 15468
imp 15469 89
imp 15470 89
imp 1603 15471
imp 15472 89
imp 15473 89
imp 4778 15474
imp 15475 89
imp 15476 89
all 15477
imp 15478 89
imp 2710 15479
imp 14448 487
imp 15481 89
imp 15480 15482
imp 15483 89
imp 14802 1209
imp 14920 5599
imp 15486 89
imp 15487 89
imp 14896 15488
imp 15489 89
imp 15490 89
all 15491
imp 15492 89
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
all 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
imp 14895 15502
imp 15503 89
imp 15485 15504
imp 15505 89
imp 3092 489
imp 3172 3311
imp 15508 89
imp 15509 89
imp 3136 15510
imp 15511 89
imp 15512 89
imp 3099 15513
imp 15514 89
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
all 15522
imp 15523 89
imp 15524 89
all 15525
imp 15526 89
imp 3097 15527
imp 15528 89
imp 15507 15529
imp 15530 89
imp 14488 489
imp 2022 14505
all 15533
all 15534
imp 15535 2042
imp 15536 89
imp 15537 89
imp 393 15538
imp 15539 89
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
all 15544
imp 15545 89
imp 15546 2212
imp 15547 89
imp 15548 89
all 15549
imp 15550 89
imp 2177 14530
imp 5142 15552
imp 15553 89
imp 15551 15554
imp 15555 89
imp 15556 89
imp 2135 15557
imp 15558 89
imp 15559 89
imp 15532 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 14484 15565
imp 14546 1209
imp 15567 89
imp 15566 15568
imp 15569 89
imp 5367 136
imp 15570 15571
imp 15531 15572
imp 14817 2134
imp 14197 3178
imp 15575 89
imp 15576 89
imp 15026 15577
imp 15578 89
imp 15579 89
imp 15002 15580
imp 15581 89
imp 15582 89
all 15583
imp 15584 89
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
all 15589
imp 15590 89
imp 15591 89
all 15592
imp 15593 89
imp 15001 15594
imp 15595 89
imp 15574 15596
imp 15597 89
imp 5158 1209
imp 1541 5176
all 15600
all 15601
imp 15602 1636
imp 15603 89
imp 15604 89
imp 393 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
imp 15610 89
all 15611
imp 15612 89
imp 15613 2918
imp 15614 89
imp 15615 89
all 15616
imp 15617 89
imp 2712 5218
imp 5212 15619
imp 15620 89
imp 15618 15621
imp 15622 89
imp 15623 89
imp 2916 15624
imp 15625 89
imp 15626 89
imp 15599 15627
imp 15628 89
imp 15629 89
all 15630
imp 15631 89
imp 5153 15632
imp 5234 487
imp 15634 89
imp 15633 15635
imp 15636 89
imp 14488 206
= 491 0
imp 15639 206
imp 953 14505
all 15641
all 15642
imp 15643 1046
imp 15644 89
imp 15645 89
imp 393 15646
imp 15647 89
imp 15648 89
all 15649
imp 15650 89
imp 15651 89
all 15652
imp 15653 89
= 8 992
imp 15655 89
all 15656
imp 15657 89
= 8753 1605
imp 15659 89
all 15660
imp 15661 89
imp 15662 89
imp 15658 15663
imp 15664 89
imp 15665 89
imp 15654 15666
imp 15667 89
imp 15668 89
all 15669
imp 15670 89
imp 14098 15671
imp 5142 15672
imp 15673 89
imp 15640 15674
imp 15675 89
imp 15676 89
imp 15638 15677
imp 15678 89
imp 15679 123
imp 15637 15680
imp 15598 15681
all 15682
= 8753 496
imp 15684 89
all 15685
imp 15686 89
imp 15687 1209
= 4773 992
imp 15689 89
all 15690
imp 15691 89
= 14238 2720
imp 14288 5451
imp 15694 89
imp 15695 89
imp 15146 15696
imp 15697 89
imp 15698 89
imp 15693 15699
imp 15700 89
imp 15701 89
all 15702
imp 15703 89
imp 15704 89
all 15705
imp 15706 89
imp 15707 89
all 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 15692 15713
imp 15714 89
imp 15688 15715
imp 15716 89
imp 15182 1209
imp 1541 15199
all 15719
all 15720
imp 15721 1636
imp 15722 89
imp 15723 89
imp 393 15724
imp 15725 89
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
all 15730
imp 15731 89
imp 15732 544
imp 15733 89
imp 15734 89
all 15735
imp 15736 89
imp 554 15227
imp 15222 15738
imp 15739 89
imp 15737 15740
imp 15741 89
imp 15742 89
imp 1603 15743
imp 15744 89
imp 15745 89
imp 15718 15746
imp 15747 89
imp 15748 89
all 15749
imp 15750 89
imp 15178 15751
imp 15243 487
imp 15753 89
imp 15752 15754
imp 15755 89
imp 5158 206
= 496 0
imp 15758 206
= 246 992
imp 15760 89
all 15761
imp 15762 89
imp 953 5176
all 15764
all 15765
imp 15766 1046
imp 15767 89
imp 15768 89
imp 393 15769
imp 15770 89
imp 15771 89
all 15772
imp 15773 89
imp 15774 89
all 15775
imp 15776 89
= 8 1604
imp 15778 89
all 15779
imp 15780 89
= 6212 2136
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
imp 15781 15786
imp 15787 89
imp 15788 89
imp 15777 15789
imp 15790 89
imp 15791 89
all 15792
imp 15793 89
imp 15763 15794
imp 5212 15795
imp 15796 89
imp 15759 15797
imp 15798 89
imp 15799 89
imp 15757 15800
imp 15801 89
imp 15802 123
imp 15756 15803
imp 15717 15804
all 15805
all 15806
= 6212 142
imp 15808 89
all 15809
imp 15810 89
imp 15811 1209
= 143 1604
imp 15813 89
all 15814
imp 15815 89
= 5396 3108
= 184 6326
imp 15818 89
all 15819
imp 15820 89
imp 15821 1759
all 15822
all 15823
* 8889 5
s 15825
= 1652 15826
imp 15827 89
all 15828
imp 15829 89
* 1 15826
+ 15831 261
= 17 15832
imp 15833 89
all 15834
imp 15835 89
imp 15836 89
imp 15830 15837
imp 15838 89
imp 15839 89
imp 15824 15840
imp 15841 89
imp 15842 89
imp 393 15843
imp 15844 89
imp 15845 89
all 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 15851 5454
imp 15852 89
imp 15853 89
imp 15817 15854
imp 15855 89
imp 15856 89
all 15857
imp 15858 89
imp 15859 89
all 15860
imp 15861 89
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
all 15866
imp 15867 89
imp 15816 15868
imp 15869 89
imp 15812 15870
imp 15871 89
imp 15282 1209
imp 1541 15299
all 15874
all 15875
imp 15876 1636
imp 15877 89
imp 15878 89
imp 393 15879
imp 15880 89
imp 15881 89
all 15882
imp 15883 89
imp 15884 89
all 15885
imp 15886 89
imp 15887 544
imp 15888 89
imp 15889 89
all 15890
imp 15891 89
imp 554 15328
imp 15322 15893
imp 15894 89
imp 15892 15895
imp 15896 89
imp 15897 89
imp 1603 15898
imp 15899 89
imp 15900 89
imp 15873 15901
imp 15902 89
imp 15903 89
all 15904
imp 15905 89
imp 15278 15906
imp 15344 487
imp 15908 89
imp 15907 15909
imp 15910 89
imp 15182 206
= 992 0
imp 15913 206
= 246 1604
imp 15915 89
all 15916
imp 15917 89
imp 953 15199
all 15919
all 15920
imp 15921 1046
imp 15922 89
imp 15923 89
imp 393 15924
imp 15925 89
imp 15926 89
all 15927
imp 15928 89
imp 15929 89
all 15930
imp 15931 89
= 8 1739
imp 15933 89
all 15934
imp 15935 89
= 6580 2721
imp 15937 89
all 15938
imp 15939 89
imp 15940 89
imp 15936 15941
imp 15942 89
imp 15943 89
imp 15932 15944
imp 15945 89
imp 15946 89
all 15947
imp 15948 89
imp 15918 15949
imp 15222 15950
imp 15951 89
imp 15914 15952
imp 15953 89
imp 15954 89
imp 15912 15955
imp 15956 89
imp 15957 123
imp 15911 15958
imp 15872 15959
all 15960
all 15961
all 15962
= 59 3108
imp 15964 89
all 15965
imp 15966 89
= 1 2720
imp 459 15968
imp 15967 15969
all 15970
imp 15971 89
imp 15322 15972
imp 15973 89
= 6416 51
imp 15975 89
all 15976
imp 15977 89
imp 15978 1209
* 5 6326
s 15980
+ 15981 1
= 15982 404
imp 15983 89
all 15984
imp 15985 89
+ 409 15980
= 142 15987
imp 15988 89
all 15989
imp 15990 89
imp 15991 89
imp 15986 15992
imp 15993 89
imp 328 15994
imp 1541 15995
all 15996
all 15997
imp 15998 1636
imp 15999 89
imp 16000 89
imp 393 16001
imp 16002 89
imp 16003 89
all 16004
imp 16005 89
imp 16006 89
all 16007
imp 16008 89
imp 16009 544
imp 16010 89
imp 16011 89
all 16012
imp 16013 89
= 378 3108
imp 16015 89
all 16016
imp 16017 89
* 3108 1
= 16019 5
imp 16020 89
all 16021
imp 16022 89
imp 16023 89
imp 554 16024
imp 16018 16025
imp 16026 89
imp 16014 16027
imp 16028 89
imp 16029 89
imp 1603 16030
imp 16031 89
imp 16032 89
imp 15979 16033
imp 16034 89
imp 16035 89
all 16036
imp 16037 89
imp 15974 16038
imp 15974 89
imp 16040 487
imp 16041 89
imp 16039 16042
imp 16043 89
imp 15282 206
imp 953 15299
all 16046
all 16047
imp 16048 1046
imp 16049 89
imp 16050 89
imp 393 16051
imp 16052 89
imp 16053 89
all 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
= 4948 4783
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 4947 16064
imp 16065 89
imp 16066 89
imp 16059 16067
imp 16068 89
imp 16069 89
all 16070
imp 16071 89
imp 1583 16072
imp 15322 16073
imp 16074 89
imp 5499 16075
imp 16076 89
imp 16077 89
imp 16045 16078
imp 16079 89
imp 16080 123
imp 16044 16081
imp 5475 16082
all 16083
all 16084
all 16085
all 16086
spec 5534 398 6063
spec 16087 261 16088
spec 15963 142 16089
spec 15807 17 16090
spec 15683 5 16091
spec 15573 1 16092
mp 15506 16093 6063
mp 15484 16094 6063
mp 15426 16095 6063
mp 123 15460 16096
= 7 377
imp 16098 89
all 16099
imp 16100 89
spec 681 1 6063
spec 680 51 16102
= 4948 142
imp 16104 89
all 16105
imp 16106 89
= 4948 5682
imp 16108 89
all 16109
imp 16110 89
+ 5687 398
= 17 16112
imp 16113 89
all 16114
imp 16115 89
imp 16116 89
imp 16111 16117
imp 16118 89
imp 16119 89
imp 14460 16120
imp 16121 89
imp 16122 89
imp 393 16123
imp 16124 89
imp 16125 89
all 16126
imp 16127 89
imp 16128 89
all 16129
imp 16130 89
imp 14806 5676
imp 15109 16132
imp 4874 16133
imp 4548 16134
imp 14488 1209
imp 15639 1209
imp 1541 14505
all 16138
all 16139
imp 16140 1636
imp 16141 89
imp 16142 89
imp 393 16143
imp 16144 89
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
all 16149
imp 16150 89
imp 16151 15666
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 14098 16156
imp 5142 16157
imp 16158 89
imp 16137 16159
imp 16160 89
imp 16161 89
imp 16136 16162
imp 16163 89
imp 13320 1735
imp 5354 16165
imp 16164 16166
imp 14098 16167
all 16168
imp 15758 1209
imp 15613 15789
imp 16171 89
imp 16172 89
all 16173
imp 16174 89
imp 15763 16175
imp 5212 16176
imp 16177 89
imp 16170 16178
imp 16179 89
imp 16180 89
imp 15599 16181
imp 16182 89
= 8753 5
imp 16184 89
all 16185
imp 16186 89
imp 16187 1735
imp 15654 16188
imp 16183 16189
imp 15763 16190
all 16191
all 16192
= 1652 2721
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 1651 16198
imp 16199 89
imp 16200 89
imp 15732 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
imp 730 16206
imp 15222 16207
imp 16208 89
imp 1603 16209
imp 16210 89
imp 16211 89
imp 15718 16212
imp 16213 89
imp 15777 5664
imp 16214 16215
imp 730 16216
all 16217
all 16218
all 16219
spec 5671 398 6063
spec 16220 261 16221
spec 16193 1 16222
spec 16169 377 16223
spec 16135 127 16224
= 0 261
imp 16226 89
= 2 398
imp 16228 89
all 16229
imp 16230 89
= 0 1
imp 16232 89
imp 16233 659
imp 112 16234
spec 225 0 6063
spec 16235 261 16236
spec 112 261 6063
mp 16231 16237 16238
refl 0
law 16240
subst 206 0 261 6063 16241
mp 2711 6063 16242
intro 16243
mp 16227 16239 16244
mp 4905 16225 16245
mp 15426 16246 6063
mp 16131 16247 6063
mp 16107 16248 6063
mp 16101 16103 16249
mp 1398 16097 16250
mp 1109 6063 16251
intro 16252
= 246 497
imp 16254 89
all 16255
imp 16256 89
imp 16257 89
imp 1407 16258
imp 16259 89
imp 16260 89
imp 15401 16261
imp 16262 89
imp 16263 89
all 16264
imp 16265 89
imp 1404 16266
imp 2699 16267
imp 16268 89
imp 4679 16269
imp 16270 89
imp 16271 89
imp 15386 16272
imp 16273 89
= 246 1211
imp 16275 89
all 16276
imp 16277 89
imp 16278 89
imp 1407 16279
imp 16280 89
imp 16281 89
imp 5354 16282
imp 16283 89
imp 16284 89
all 16285
imp 16286 89
imp 1404 16287
imp 4782 16288
imp 16289 89
imp 4679 16290
imp 16291 89
imp 16292 89
imp 5340 16293
imp 16294 89
imp 16295 206
spec 4702 398 6063
spec 16296 1 16297
= 184 1211
imp 16299 89
all 16300
imp 16301 89
imp 16302 89
imp 219 16303
imp 16304 89
imp 16305 89
imp 4848 16306
imp 16307 89
imp 16308 89
all 16309
imp 16310 89
imp 659 16311
imp 4782 16312
imp 16313 89
imp 1329 16314
imp 16315 89
imp 16316 89
imp 4834 16317
imp 16318 89
subst 16319 261 0 6063 6063
mp 16274 16298 16320
subst 460 1 0 16321 7546
spec 112 51 6063
subst 1398 0 1 16322 16323
mp 1398 16097 16324
mp 1109 6063 16325
intro 16326
mp 2712 16253 16327
intro 16328
dne 16329
mp 1109 6063 16330
intro 16331
gen 16332
mp 15428 15454 16333
intro 16334
dne 16335
intro 16336
intro 16337
gen 16338
gen 16339
intro 16340
intro 16341
gen 16342
gen 16343
gen 16344
gen 16345
mp 5774 15385 16346
intro 16347
imp 745 89
imp 697 785
spec 257 5 6063
spec 16350 17 16351
= 260 142
imp 16353 89
all 16354
imp 16355 89
spec 196 127 6063
= 1652 17
imp 16358 89
all 16359
imp 16360 89
imp 123 14996
imp 16361 16362
= 4948 17
imp 16364 89
all 16365
imp 16366 89
imp 123 8975
imp 16367 16368
all 16369
spec 140 282 6063
spec 16370 1 16371
spec 16363 127 16372
mp 4632 16373 6063
imp 2165 4956
imp 16375 89
imp 16376 89
all 16377
imp 16378 89
imp 1583 16379
imp 2176 16380
imp 16381 89
imp 2135 16382
imp 16383 89
imp 16384 89
imp 2133 16385
imp 16386 89
imp 2010 1651
imp 4652 16388
imp 16387 16389
imp 1583 16390
imp 2711 2134
imp 4305 15413
imp 16393 89
imp 16394 89
all 16395
imp 16396 89
imp 4905 16397
imp 2699 16398
imp 16399 89
imp 16392 16400
imp 16401 89
imp 16402 89
imp 4291 16403
imp 16404 89
= 25 261
imp 16406 89
all 16407
imp 16408 89
imp 5513 4947
imp 16409 16410
imp 16405 16411
imp 4905 16412
all 16413
imp 4812 4861
imp 16415 89
imp 16416 89
all 16417
imp 16418 89
imp 4548 16419
imp 4782 16420
imp 16421 89
imp 4556 16422
imp 16423 89
imp 16424 89
imp 4778 16425
imp 16426 89
imp 15401 15405
imp 745 16428
imp 16427 16429
imp 4548 16430
all 16431
all 16432
= 1652 1605
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
imp 1651 16438
imp 16439 89
imp 16440 89
imp 16151 16441
imp 16442 89
imp 16443 89
all 16444
imp 16445 89
imp 730 16446
imp 5142 16447
imp 16448 89
imp 1603 16449
imp 16450 89
imp 16451 89
imp 16136 16452
imp 16453 89
imp 5354 734
imp 745 16455
imp 16454 16456
imp 730 16457
all 16458
all 16459
all 16460
spec 1694 142 6063
spec 16461 127 16462
spec 16433 17 16463
spec 16414 5 16464
spec 16391 1 16465
mp 730 16466 6063
mp 1673 16467 6063
mp 745 16468 6063
mp 1490 16469 6063
mp 734 16374 16470
mp 16356 16357 16471
intro 16472
mp 16349 16352 16473
intro 16474
intro 16475
intro 16476
intro 16477
gen 16478
gen 16479
gen 16480
gen 16481
gen 16482
mp 5672 16348 16483
intro 16484
imp 2502 136
spec 125 5 6063
spec 16486 1 16487
mp 5656 6063 6063
intro 16489
intro 16490
mp 5658 6063 16491
intro 16492
dne 16493
mp 5655 16494 6063
subst 460 1 5 16495 7546
mp 119 16488 16496
mp 123 6063 16497
intro 16498
+ 13480 1
= 16500 5
imp 16501 89
all 16502
imp 16503 89
= 25 13480
imp 16505 89
all 16506
imp 16507 89
= 128 12548
imp 16509 89
all 16510
imp 16511 89
+ 12548 1
= 16513 5
imp 16514 89
all 16515
imp 16516 89
imp 16517 136
imp 16512 16518
spec 15457 7383 15458
spec 16519 1 16520
= 5 7383
spec 16486 7383 16487
= 1 13480
spec 53 5 6063
refl 7383
law 16526
subst 16524 7383 5 16525 16527
mp 16522 16523 16528
mp 16508 16521 16529
* 17 282
+ 16531 1
= 16532 5
imp 16533 89
all 16534
imp 16535 89
= 16500 16531
imp 16537 89
all 16538
imp 16539 89
* 127 259
= 16513 16541
imp 16542 89
all 16543
imp 16544 89
+ 16541 1
= 16546 5
imp 16547 89
all 16548
imp 16549 89
imp 16550 16517
imp 16545 16551
* 142 51
+ 16553 1
= 16554 17
imp 16555 89
all 16556
imp 16557 89
= 16554 5
imp 16559 89
all 16560
imp 16561 89
imp 123 16562
imp 16558 16563
all 16564
spec 140 7383 6063
spec 16565 5652 16566
spec 16552 1 16567
= 246 282
imp 16569 89
all 16570
imp 16571 89
= 128 127
imp 16573 89
all 16574
imp 16575 89
= 16513 163
imp 16577 89
all 16578
imp 16579 89
imp 659 16580
imp 16576 16581
= 143 142
imp 16583 89
all 16584
imp 16585 89
= 162 2394
imp 16587 89
all 16588
imp 16589 89
imp 123 16590
imp 16586 16591
all 16592
= 11365 163
imp 16594 89
all 16595
imp 16596 89
imp 123 16597
imp 14077 16598
all 16599
all 16600
spec 172 5 6063
spec 16601 5 16602
spec 16593 51 16603
spec 16582 183 16604
mp 6181 16605 6626
spec 250 17 6063
mp 16572 16606 16607
mp 16540 16568 16608
= 5652 1
= 16531 1
imp 16611 16550
spec 125 5652 6063
spec 16612 1 16613
mp 5654 6063 6063
intro 16615
intro 16616
mp 5658 6063 16617
intro 16618
dne 16619
mp 5651 16620 6063
subst 460 1 5652 16621 7546
mp 16610 16614 16622
mp 16536 16609 16623
mp 16504 16530 16624
mp 123 6063 16625
intro 16626
mp 5655 16499 16627
intro 16628
dne 16629
intro 16630
gen 16631
gen 16632
gen 16633
mp 5663 16485 16634
intro 16635
imp 5918 489
imp 5962 15510
imp 16638 89
imp 16639 89
imp 5925 16640
imp 16641 89
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
all 16646
imp 16647 89
imp 16648 89
all 16649
imp 16650 89
imp 16651 89
all 16652
imp 16653 89
imp 5923 16654
imp 16655 89
imp 16637 16656
imp 16657 89
imp 2165 2212
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
imp 16663 2225
imp 16664 89
imp 16665 89
imp 2135 16666
imp 16667 89
imp 16668 89
imp 2133 16669
imp 16670 89
imp 16671 89
all 16672
imp 16673 89
imp 3692 16674
imp 16675 3794
imp 16676 89
= 8 5900
imp 16678 89
all 16679
imp 16680 89
imp 1240 16681
imp 16677 16682
imp 16658 16683
imp 14144 2134
imp 14186 15577
imp 16686 89
imp 16687 89
imp 14151 16688
imp 16689 89
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
all 16700
imp 16701 89
imp 14149 16702
imp 16703 89
imp 16685 16704
imp 16705 89
= 8 6969
imp 16707 89
all 16708
imp 16709 89
imp 4034 16710
imp 3003 16711
imp 16706 16712
all 16713
imp 14232 1209
imp 14274 15696
imp 16716 89
imp 16717 89
imp 14239 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16729 89
all 16730
imp 16731 89
imp 14237 16732
imp 16733 89
imp 16715 16734
imp 16735 89
= 8 5558
imp 16737 89
all 16738
imp 16739 89
imp 5513 16740
imp 15484 16741
imp 16736 16742
all 16743
all 16744
= 246 5546
imp 16746 89
all 16747
imp 16748 89
= 246 5900
imp 16750 89
all 16751
imp 16752 89
= 14355 142
imp 16754 89
all 16755
imp 16756 89
imp 16757 1209
= 143 5924
imp 16759 89
all 16760
imp 16761 89
= 5396 5934
imp 14400 5454
imp 16764 89
imp 16765 89
imp 16763 16766
imp 16767 89
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
all 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
imp 16762 16780
imp 16781 89
imp 16758 16782
imp 16783 89
imp 16151 544
imp 16785 89
imp 16786 89
all 16787
imp 16788 89
imp 554 14530
imp 5142 16790
imp 16791 89
imp 16789 16792
imp 16793 89
imp 16794 89
imp 1603 16795
imp 16796 89
imp 16797 89
imp 16136 16798
imp 16799 89
imp 16800 89
all 16801
imp 16802 89
imp 14484 16803
imp 14546 487
imp 16805 89
imp 16804 16806
imp 16807 89
= 8 5924
imp 16809 89
all 16810
imp 16811 89
imp 15401 16812
imp 16808 16813
imp 16784 16814
all 16815
all 16816
all 16817
imp 16753 16818
imp 15613 544
imp 16820 89
imp 16821 89
all 16822
imp 16823 89
imp 554 5218
imp 5212 16825
imp 16826 89
imp 16824 16827
imp 16828 89
imp 16829 89
imp 1603 16830
imp 16831 89
imp 16832 89
imp 15599 16833
imp 16834 89
imp 16835 89
all 16836
imp 16837 89
imp 5153 16838
imp 16839 15635
imp 16840 89
imp 5354 1651
imp 16841 16842
imp 5475 16843
all 16844
all 16845
all 16846
imp 655 16847
all 16848
* 377 142
spec 5544 127 6063
spec 16849 16850 16851
spec 16819 142 16852
spec 6561 142 6562
mp 6555 16854 6564
mp 1583 16855 6063
mp 16749 16853 16856
spec 16745 17 16857
spec 16714 5 16858
spec 16684 1 16859
mp 5620 16860 6063
mp 5623 16861 6063
mp 1167 16862 6063
intro 16863
intro 16864
intro 16865
intro 16866
gen 16867
gen 16868
gen 16869
gen 16870
gen 16871
mp 5636 16636 16872
intro 16873
imp 2199 1459
imp 16875 89
imp 16876 89
imp 393 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
imp 16882 89
all 16883
imp 16884 89
imp 2790 15405
imp 2059 16886
imp 4874 16887
imp 4548 16888
imp 5354 4852
imp 745 16890
imp 16164 16891
imp 14098 16892
all 16893
imp 15654 15658
imp 745 16895
imp 16183 16896
imp 15763 16897
all 16898
all 16899
imp 15777 734
imp 745 16901
imp 16214 16902
imp 730 16903
all 16904
all 16905
all 16906
spec 1694 398 6063
spec 16907 261 16908
spec 16900 1 16909
spec 16894 17 16910
spec 16889 5 16911
mp 4905 16912 6063
mp 15426 16913 6063
imp 4777 489
imp 2022 4798
all 16916
all 16917
imp 16918 2042
imp 16919 89
imp 16920 89
imp 393 16921
imp 16922 89
imp 16923 89
all 16924
imp 16925 89
imp 16926 89
all 16927
imp 16928 89
imp 16929 2212
imp 16930 89
imp 16931 89
all 16932
imp 16933 89
imp 16934 14949
imp 16935 89
imp 16936 89
imp 2135 16937
imp 16938 89
imp 16939 89
imp 16915 16940
imp 16941 89
imp 16942 89
all 16943
imp 16944 89
imp 2710 16945
imp 14448 1209
imp 16947 89
imp 16946 16948
imp 16949 89
imp 14488 2134
imp 1794 14505
all 16952
all 16953
imp 16954 3674
imp 16955 89
imp 16956 89
imp 393 16957
imp 16958 89
imp 16959 89
all 16960
imp 16961 89
imp 16962 89
all 16963
imp 16964 89
imp 16965 2918
imp 16966 89
imp 16967 89
all 16968
imp 16969 89
imp 2712 14530
imp 5142 16971
imp 16972 89
imp 16970 16973
imp 16974 89
imp 16975 89
imp 16392 16976
imp 16977 89
imp 16978 89
imp 16951 16979
imp 16980 89
imp 16981 89
all 16982
imp 16983 89
imp 14484 16984
imp 14546 489
imp 16986 89
imp 16985 16987
imp 16988 89
imp 5367 906
imp 16989 16990
imp 3202 16991
imp 14817 2711
* 59 992
= 16994 17
imp 16995 89
imp 1839 16996
imp 16997 89
imp 16998 89
imp 14197 16999
imp 17000 89
imp 17001 89
imp 15026 17002
imp 17003 89
imp 17004 89
imp 15002 17005
imp 17006 89
imp 17007 89
all 17008
imp 17009 89
imp 17010 89
all 17011
imp 17012 89
imp 17013 89
all 17014
imp 17015 89
imp 17016 89
all 17017
imp 17018 89
imp 15001 17019
imp 17020 89
imp 16993 17021
imp 17022 89
= 64 491
imp 17024 89
imp 15613 17025
imp 17026 89
imp 17027 89
all 17028
imp 17029 89
imp 4555 89
imp 17031 5218
imp 5212 17032
imp 17033 89
imp 17030 17034
imp 17035 89
imp 17036 89
imp 4556 17037
imp 17038 89
imp 17039 89
imp 15599 17040
imp 17041 89
imp 17042 89
all 17043
imp 17044 89
imp 5153 17045
imp 17046 15635
imp 17047 89
imp 17048 15680
imp 17023 17049
all 17050
spec 15807 127 16090
spec 17051 17 17052
spec 16992 1 17053
mp 14941 17054 6063
mp 16950 17055 6063
mp 15426 17056 6063
mp 136 16914 17057
mp 16885 17058 6063
mp 4884 6063 17059
intro 17060
gen 17061
mp 15428 15454 17062
intro 17063
dne 17064
intro 17065
intro 17066
intro 17067
gen 17068
gen 17069
gen 17070
intro 17071
gen 17072
gen 17073
gen 17074
mp 5545 16874 17075
intro 17076
imp 14963 206
imp 542 2918
imp 17079 89
imp 17080 89
all 17081
imp 17082 89
imp 2712 560
imp 553 17084
imp 17085 89
imp 17083 17086
imp 17087 89
imp 17088 89
imp 4155 17089
imp 17090 89
imp 17091 89
imp 488 17092
imp 17093 89
imp 17094 89
all 17095
imp 17096 89
imp 482 17097
imp 17098 578
imp 17099 89
imp 17100 206
all 17101
imp 467 17102
spec 584 17 6063
spec 17103 261 17104
mp 2994 17105 6063
spec 17078 5 17106
mp 5497 17107 6063
refl 5
law 17109
subst 476 5 0 17108 17110
spec 112 1 6063
subst 219 0 5 17111 17112
mp 123 6063 17113
intro 17114
imp 5395 89
imp 1110 1209
imp 2790 1698
imp 17118 89
imp 17119 89
all 17120
imp 17121 89
imp 1704 2800
imp 2699 17123
imp 17124 89
imp 17122 17125
imp 17126 89
imp 17127 89
imp 17117 17128
imp 17129 89
imp 17130 89
imp 2775 17131
imp 17132 89
imp 17133 89
all 17134
imp 17135 89
imp 2992 17136
imp 17137 3001
imp 17138 89
imp 4848 1698
imp 17140 89
imp 17141 89
all 17142
imp 17143 89
imp 1704 14432
imp 4782 17145
imp 17146 89
imp 17144 17147
imp 17148 89
imp 17149 89
imp 1696 17150
imp 17151 89
imp 17152 89
imp 4834 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
imp 2710 17158
imp 17159 14450
imp 17160 89
imp 17161 206
spec 1730 261 6063
spec 17162 5 17163
imp 16929 3450
imp 17165 89
imp 17166 89
all 17167
imp 17168 89
imp 2893 14432
imp 4782 17170
imp 17171 89
imp 17169 17172
imp 17173 89
imp 17174 89
imp 3597 17175
imp 17176 89
imp 17177 89
imp 16915 17178
imp 17179 89
imp 17180 89
all 17181
imp 17182 89
imp 2710 17183
imp 17184 16948
imp 17185 89
imp 14802 206
imp 3305 1845
imp 17188 89
imp 17189 89
imp 14920 17190
imp 17191 89
imp 17192 89
imp 14896 17193
imp 17194 89
imp 17195 89
all 17196
imp 17197 89
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
all 17205
imp 17206 89
imp 14895 17207
imp 17208 89
imp 17187 17209
imp 17210 89
imp 17211 206
= 3088 17
imp 17213 89
all 17214
imp 17215 89
imp 17216 206
= 25 491
imp 17218 89
all 17219
imp 17220 89
= 1737 1604
imp 3136 1848
imp 17223 89
imp 17224 89
imp 17222 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 17233 89
all 17234
imp 17235 89
imp 17236 89
all 17237
imp 17238 89
imp 17221 17239
imp 17240 89
imp 17217 17241
imp 17242 89
imp 17243 206
all 17244
imp 8975 17245
spec 1877 142 6063
spec 17246 127 17247
mp 5390 17248 6063
spec 17212 17 17249
mp 5475 17250 6063
subst 17186 17 0 17251 6063
mp 17139 17164 17252
subst 476 5 0 17253 17110
subst 219 0 5 17254 17112
intro 17255
imp 7886 89
imp 17257 2496
spec 257 127 6063
spec 17258 142 17259
mp 17116 17260 6063
mp 5390 17256 17261
mp 123 6063 17262
intro 17263
imp 5255 89
all 17265
spec 1942 261 6063
imp 1839 89
all 17268
spec 1942 17 6063
= 2128 261
imp 17271 89
all 17272
imp 17273 89
imp 15313 2212
imp 17275 89
imp 17276 89
all 17277
imp 17278 89
imp 2177 15328
imp 15322 17280
imp 17281 89
imp 17279 17282
imp 17283 89
imp 17284 89
imp 2196 17285
imp 17286 89
imp 17287 89
imp 15283 17288
imp 17289 89
imp 17290 89
all 17291
imp 17292 89
imp 15278 17293
imp 17294 15346
imp 17295 89
imp 17296 89
all 17297
imp 17100 89
all 17299
imp 17300 89
spec 1980 17 6063
spec 17301 992 17302
= 2713 398
imp 17304 89
all 17305
imp 17306 89
imp 15978 487
imp 495 15995
all 17309
all 17310
imp 17311 531
imp 17312 89
imp 17313 89
imp 393 17314
imp 17315 89
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
all 17320
imp 17321 89
imp 17322 2212
imp 17323 89
imp 17324 89
all 17325
imp 17326 89
imp 2177 16024
imp 16018 17328
imp 17329 89
imp 17327 17330
imp 17331 89
imp 17332 89
imp 2196 17333
imp 17334 89
imp 17335 89
imp 17308 17336
imp 17337 89
imp 17338 89
all 17339
imp 17340 89
imp 15974 17341
imp 16040 206
imp 17343 89
imp 17342 17344
imp 17345 89
imp 17346 89
all 17347
spec 17301 1604 17302
= 4773 491
imp 17350 89
all 17351
imp 17352 89
= 59 3137
imp 17354 89
all 17355
imp 17356 89
= 1 3108
imp 459 17358
imp 17357 17359
all 17360
imp 17361 89
imp 16018 17362
imp 17363 89
= 7363 51
imp 17365 89
all 17366
imp 17367 89
imp 17368 487
s 11975
+ 17370 1
= 17371 404
imp 17372 89
all 17373
imp 17374 89
+ 409 11975
= 142 17376
imp 17377 89
all 17378
imp 17379 89
imp 17380 89
imp 17375 17381
imp 17382 89
imp 328 17383
imp 495 17384
all 17385
all 17386
imp 17387 531
imp 17388 89
imp 17389 89
imp 393 17390
imp 17391 89
imp 17392 89
all 17393
imp 17394 89
imp 17395 89
all 17396
imp 17397 89
imp 17398 2212
imp 17399 89
imp 17400 89
all 17401
imp 17402 89
= 378 3137
imp 17404 89
all 17405
imp 17406 89
= 12814 5
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
imp 2177 17412
imp 17407 17413
imp 17414 89
imp 17403 17415
imp 17416 89
imp 17417 89
imp 2196 17418
imp 17419 89
imp 17420 89
imp 17369 17421
imp 17422 89
imp 17423 89
all 17424
imp 17425 89
imp 17364 17426
imp 17364 89
imp 17428 206
imp 17429 89
imp 17427 17430
imp 17431 89
imp 17432 89
all 17433
spec 17301 1739 17302
= 6691 496
imp 17436 89
all 17437
imp 17438 89
= 59 3100
imp 17440 89
all 17441
imp 17442 89
= 1 3137
imp 459 17444
imp 17443 17445
all 17446
imp 17447 89
imp 17407 17448
imp 17449 89
= 8269 51
imp 17451 89
all 17452
imp 17453 89
imp 17454 487
* 1739 261
= 17456 0
imp 17457 487
s 10645
+ 17459 1
= 17460 404
imp 17461 89
all 17462
imp 17463 89
+ 409 10645
= 142 17465
imp 17466 89
all 17467
imp 17468 89
imp 17469 89
imp 17464 17470
imp 17471 89
imp 328 17472
imp 495 17473
all 17474
all 17475
imp 17476 531
imp 17477 89
imp 17478 89
imp 393 17479
imp 17480 89
imp 17481 89
all 17482
imp 17483 89
imp 17484 89
all 17485
imp 17486 89
* 2720 398
= 64 17488
imp 17489 89
imp 17487 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
= 378 3100
imp 17496 89
all 17497
imp 17498 89
imp 17457 89
= 13465 5
imp 17501 89
all 17502
imp 17503 89
imp 17504 89
imp 17500 17505
imp 17499 17506
imp 17507 89
imp 17495 17508
imp 17509 89
imp 17510 89
imp 17458 17511
imp 17512 89
imp 17513 89
imp 17455 17514
imp 17515 89
imp 17516 89
all 17517
imp 17518 89
imp 17450 17519
imp 17450 89
imp 17521 206
imp 17522 89
imp 17520 17523
imp 17524 89
imp 17525 89
all 17526
= 17488 0
imp 17528 487
* 3108 491
= 64 17530
imp 17531 89
imp 542 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
imp 17528 89
imp 17538 560
imp 553 17539
imp 17540 89
imp 17537 17541
imp 17542 89
imp 17543 89
imp 17529 17544
imp 17545 89
imp 17546 89
imp 488 17547
imp 17548 89
imp 17549 89
all 17550
imp 17551 89
imp 482 17552
imp 17553 578
imp 17554 89
imp 17555 89
all 17556
imp 17557 89
* 992 127
spec 1980 17559 6063
spec 17558 2720 17560
+ 1604 2812
+ 17562 1
+ 992 2812
= 17563 17564
imp 17565 89
all 17566
imp 17567 89
+ 1739 5
+ 17569 1
+ 1604 5
= 17570 17571
imp 17572 89
all 17573
imp 17574 89
imp 17575 6610
+ 2720 5
+ 17577 1
= 17578 18
imp 17579 89
all 17580
imp 17581 89
imp 17582 6594
all 17583
spec 181 992 6063
spec 17584 496 17585
spec 17576 18 17586
= 143 17564
imp 17588 89
all 17589
imp 17590 89
= 17563 142
imp 17592 89
all 17593
imp 17594 89
+ 142 127
+ 1739 17596
+ 17597 1
= 17598 261
imp 17599 89
all 17600
imp 17601 89
= 17598 5
imp 17603 89
all 17604
imp 17605 89
imp 7886 17606
imp 17602 17607
+ 496 18
+ 2720 4549
+ 17610 1
= 17611 17
imp 17612 89
all 17613
imp 17614 89
= 17611 5
imp 17616 89
all 17617
imp 17618 89
imp 123 17619
imp 17615 17620
all 17621
+ 992 18
spec 140 17623 6063
spec 17622 127 17624
spec 17608 17609 17625
= 17623 127
= 17562 1
imp 17628 17606
spec 125 17623 6063
spec 17629 127 17630
+ 5 127
= 17632 1
+ 992 5
+ 17634 17
+ 1604 17
+ 17636 127
= 17637 1
+ 17 992
+ 5 17639
= 1 17562
+ 5 17
+ 992 17642
+ 17 127
+ 1604 17644
= 17645 1
+ 992 17
+ 5 17647
+ 17 14150
= 17649 25
+ 1 1604
= 5154 17651
spec 15 992 6063
spec 17652 17 17653
refl 17648
law 17655
subst 17650 17647 17639 17654 17656
+ 1604 25
+ 17 5154
= 17658 17659
+ 1739 8
+ 5 6249
= 17661 17662
all 17663
spec 34 992 6063
spec 17664 5 17665
spec 17660 17 17666
subst 17646 17648 17640 17657 17667
= 17562 5154
= 128 4172
spec 15 17 6063
spec 17670 5 17671
refl 17623
law 17673
subst 17669 18 17642 17672 17674
subst 17628 17643 17640 17668 17675
subst 17641 17623 17640 17676 17674
+ 5 992
+ 17678 17
+ 17 1604
+ 17680 127
= 17681 1
+ 17680 1
= 17683 17659
+ 127 8
= 174 17685
all 17686
spec 23 5 6063
spec 17687 992 17688
spec 17684 17 17689
subst 17682 17648 17640 17657 17690
= 17637 4172
spec 17652 5 17653
refl 17635
law 17694
subst 17692 17634 17678 17693 17695
subst 17638 17679 17640 17691 17696
subst 17638 17640 17623 17677 17697
= 17632 4172
imp 17454 1209
imp 1541 17473
all 17701
all 17702
imp 17703 1636
imp 17704 89
imp 17705 89
imp 393 17706
imp 17707 89
imp 17708 89
all 17709
imp 17710 89
imp 17711 89
all 17712
imp 17713 89
imp 17714 2918
imp 17715 89
imp 17716 89
all 17717
imp 17718 89
imp 2712 17505
imp 17499 17720
imp 17721 89
imp 17719 17722
imp 17723 89
imp 17724 89
imp 2916 17725
imp 17726 89
imp 17727 89
imp 17700 17728
imp 17729 89
imp 17730 89
all 17731
imp 17732 89
imp 17450 17733
imp 17521 487
imp 17735 89
imp 17734 17736
imp 17737 89
= 1604 0
imp 17454 17739
= 1739 0
imp 17741 17739
imp 6281 17473
all 17743
all 17744
imp 17745 6301
imp 17746 89
imp 17747 89
imp 393 17748
imp 17749 89
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
all 17754
imp 17755 89
= 64 2720
imp 17757 89
imp 17756 17758
imp 17759 89
imp 17760 89
all 17761
imp 17762 89
imp 17741 89
imp 17764 17505
imp 17499 17765
imp 17766 89
imp 17763 17767
imp 17768 89
imp 17769 89
imp 17742 17770
imp 17771 89
imp 17772 89
imp 17740 17773
imp 17774 89
imp 17775 89
all 17776
imp 17777 89
imp 17450 17778
imp 17521 15913
imp 17780 89
imp 17779 17781
imp 17782 89
= 59 5999
imp 17784 89
all 17785
imp 17786 89
= 1 3100
imp 459 17788
imp 17787 17789
all 17790
imp 17791 89
imp 17499 17792
imp 17793 89
= 9044 51
imp 17795 89
all 17796
imp 17797 89
imp 17798 1209
imp 17528 1209
* 5 7509
s 17801
+ 17802 1
= 17803 404
imp 17804 89
all 17805
imp 17806 89
+ 409 17801
= 142 17808
imp 17809 89
all 17810
imp 17811 89
imp 17812 89
imp 17807 17813
imp 17814 89
imp 328 17815
imp 1541 17816
all 17817
all 17818
imp 17819 1636
imp 17820 89
imp 17821 89
imp 393 17822
imp 17823 89
imp 17824 89
all 17825
imp 17826 89
imp 17827 89
all 17828
imp 17829 89
imp 17830 17532
imp 17831 89
imp 17832 89
all 17833
imp 17834 89
= 378 5999
imp 17836 89
all 17837
imp 17838 89
* 5999 1
= 17840 5
imp 17841 89
all 17842
imp 17843 89
imp 17844 89
imp 17538 17845
imp 17839 17846
imp 17847 89
imp 17835 17848
imp 17849 89
imp 17850 89
imp 17800 17851
imp 17852 89
imp 17853 89
imp 17799 17854
imp 17855 89
imp 17856 89
all 17857
imp 17858 89
imp 17794 17859
imp 17794 89
imp 17861 487
imp 17862 89
imp 17860 17863
imp 17864 89
imp 17798 17741
imp 7034 17741
imp 6374 17816
all 17868
all 17869
imp 17870 6394
imp 17871 89
imp 17872 89
imp 393 17873
imp 17874 89
imp 17875 89
all 17876
imp 17877 89
imp 17878 89
all 17879
imp 17880 89
imp 17881 7067
imp 17882 89
imp 17883 89
all 17884
imp 17885 89
imp 7073 17845
imp 17839 17887
imp 17888 89
imp 17886 17889
imp 17890 89
imp 17891 89
imp 17867 17892
imp 17893 89
imp 17894 89
imp 17866 17895
imp 17896 89
imp 17897 89
all 17898
imp 17899 89
imp 17794 17900
imp 17861 17739
imp 17902 89
imp 17901 17903
imp 17904 89
imp 17798 487
imp 495 17816
all 17907
all 17908
imp 17909 531
imp 17910 89
imp 17911 89
imp 393 17912
imp 17913 89
imp 17914 89
all 17915
imp 17916 89
imp 17917 89
all 17918
imp 17919 89
imp 17920 17025
imp 17921 89
imp 17922 89
all 17923
imp 17924 89
imp 17031 17845
imp 17839 17926
imp 17927 89
imp 17925 17928
imp 17929 89
imp 17930 89
imp 4574 17931
imp 17932 89
imp 17933 89
imp 17906 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17794 17939
imp 17861 206
imp 17941 89
imp 17940 17942
imp 17943 89
= 5 5154
imp 17944 17945
imp 17905 17946
imp 17865 17947
= 59 6066
imp 17949 89
all 17950
imp 17951 89
= 1 5999
imp 459 17953
imp 17952 17954
all 17955
imp 17956 89
imp 17839 17957
imp 17958 89
= 9116 51
imp 17960 89
all 17961
imp 17962 89
imp 17963 489
= 17530 0
imp 17965 489
* 5 8990
s 17967
+ 17968 1
= 17969 404
imp 17970 89
all 17971
imp 17972 89
+ 409 17967
= 142 17974
imp 17975 89
all 17976
imp 17977 89
imp 17978 89
imp 17973 17979
imp 17980 89
imp 328 17981
imp 2022 17982
all 17983
all 17984
imp 17985 2042
imp 17986 89
imp 17987 89
imp 393 17988
imp 17989 89
imp 17990 89
all 17991
imp 17992 89
imp 17993 89
all 17994
imp 17995 89
* 3137 496
= 64 17997
imp 17998 89
imp 17996 17999
imp 18000 89
imp 18001 89
all 18002
imp 18003 89
= 378 6066
imp 18005 89
all 18006
imp 18007 89
imp 17965 89
* 6066 1
= 18010 5
imp 18011 89
all 18012
imp 18013 89
imp 18014 89
imp 18009 18015
imp 18008 18016
imp 18017 89
imp 18004 18018
imp 18019 89
imp 18020 89
imp 17966 18021
imp 18022 89
imp 18023 89
imp 17964 18024
imp 18025 89
imp 18026 89
all 18027
imp 18028 89
imp 17959 18029
imp 17959 89
imp 18031 1209
imp 18032 89
imp 18030 18033
imp 18034 89
imp 17963 1209
imp 1541 17982
all 18037
all 18038
imp 18039 1636
imp 18040 89
imp 18041 89
imp 393 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 18050 7175
imp 18051 89
imp 18052 89
all 18053
imp 18054 89
imp 7181 18015
imp 18008 18056
imp 18057 89
imp 18055 18058
imp 18059 89
imp 18060 89
imp 7173 18061
imp 18062 89
imp 18063 89
imp 18036 18064
imp 18065 89
imp 18066 89
all 18067
imp 18068 89
imp 17959 18069
imp 18031 487
imp 18071 89
imp 18070 18072
imp 18073 89
imp 17963 487
imp 15639 487
imp 495 17982
all 18077
all 18078
imp 18079 531
imp 18080 89
imp 18081 89
imp 393 18082
imp 18083 89
imp 18084 89
all 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
= 64 496
imp 18091 89
imp 18090 18092
imp 18093 89
imp 18094 89
all 18095
imp 18096 89
imp 15639 89
imp 18098 18015
imp 18008 18099
imp 18100 89
imp 18097 18101
imp 18102 89
imp 18103 89
imp 18076 18104
imp 18105 89
imp 18106 89
imp 18075 18107
imp 18108 89
imp 18109 89
all 18110
imp 18111 89
imp 17959 18112
imp 18031 206
imp 18114 89
imp 18113 18115
imp 18116 89
imp 18117 2969
imp 18074 18118
imp 18035 18119
all 18120
= 59 6326
imp 18122 89
all 18123
imp 18124 89
= 1 6066
imp 459 18126
imp 18125 18127
all 18128
imp 18129 89
imp 18008 18130
imp 18131 89
= 11611 51
imp 18133 89
all 18134
imp 18135 89
imp 18136 489
= 17997 0
imp 18138 489
* 5 9062
s 18140
+ 18141 1
= 18142 404
imp 18143 89
all 18144
imp 18145 89
+ 409 18140
= 142 18147
imp 18148 89
all 18149
imp 18150 89
imp 18151 89
imp 18146 18152
imp 18153 89
imp 328 18154
imp 2022 18155
all 18156
all 18157
imp 18158 2042
imp 18159 89
imp 18160 89
imp 393 18161
imp 18162 89
imp 18163 89
all 18164
imp 18165 89
imp 18166 89
all 18167
imp 18168 89
* 3100 992
= 64 18170
imp 18171 89
imp 18169 18172
imp 18173 89
imp 18174 89
all 18175
imp 18176 89
= 378 6326
imp 18178 89
all 18179
imp 18180 89
imp 18138 89
* 6326 1
= 18183 5
imp 18184 89
all 18185
imp 18186 89
imp 18187 89
imp 18182 18188
imp 18181 18189
imp 18190 89
imp 18177 18191
imp 18192 89
imp 18193 89
imp 18139 18194
imp 18195 89
imp 18196 89
imp 18137 18197
imp 18198 89
imp 18199 89
all 18200
imp 18201 89
imp 18132 18202
imp 18132 89
imp 18204 1209
imp 18205 89
imp 18203 18206
imp 18207 89
imp 18136 1209
imp 1541 18155
all 18210
all 18211
imp 18212 1636
imp 18213 89
imp 18214 89
imp 393 18215
imp 18216 89
imp 18217 89
all 18218
imp 18219 89
imp 18220 89
all 18221
imp 18222 89
imp 18223 7251
imp 18224 89
imp 18225 89
all 18226
imp 18227 89
imp 7257 18188
imp 18181 18229
imp 18230 89
imp 18228 18231
imp 18232 89
imp 18233 89
imp 7249 18234
imp 18235 89
imp 18236 89
imp 18209 18237
imp 18238 89
imp 18239 89
all 18240
imp 18241 89
imp 18132 18242
imp 18204 487
imp 18244 89
imp 18243 18245
imp 18246 89
imp 18136 487
imp 15758 487
imp 495 18155
all 18250
all 18251
imp 18252 531
imp 18253 89
imp 18254 89
imp 393 18255
imp 18256 89
imp 18257 89
all 18258
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
= 64 992
imp 18264 89
imp 18263 18265
imp 18266 89
imp 18267 89
all 18268
imp 18269 89
imp 15758 89
imp 18271 18188
imp 18181 18272
imp 18273 89
imp 18270 18274
imp 18275 89
imp 18276 89
imp 18249 18277
imp 18278 89
imp 18279 89
imp 18248 18280
imp 18281 89
imp 18282 89
all 18283
imp 18284 89
imp 18132 18285
imp 18204 206
imp 18287 89
imp 18286 18288
imp 18289 89
imp 18290 2969
imp 18247 18291
imp 18208 18292
all 18293
all 18294
imp 17739 89
= 59 6421
imp 18297 89
all 18298
imp 18299 89
= 1 6326
imp 459 18301
imp 18300 18302
all 18303
imp 18304 89
imp 18181 18305
imp 18306 89
= 9537 51
imp 18308 89
all 18309
imp 18310 89
imp 18311 489
= 11616 0
imp 18313 489
* 5 9130
s 18315
+ 18316 1
= 18317 404
imp 18318 89
all 18319
imp 18320 89
+ 409 18315
= 142 18322
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
imp 18321 18327
imp 18328 89
imp 328 18329
imp 2022 18330
all 18331
all 18332
imp 18333 2042
imp 18334 89
imp 18335 89
imp 393 18336
imp 18337 89
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
all 18342
imp 18343 89
= 64 9542
imp 18345 89
imp 18344 18346
imp 18347 89
imp 18348 89
all 18349
imp 18350 89
= 378 6421
imp 18352 89
all 18353
imp 18354 89
imp 18313 89
= 11994 5
imp 18357 89
all 18358
imp 18359 89
imp 18360 89
imp 18356 18361
imp 18355 18362
imp 18363 89
imp 18351 18364
imp 18365 89
imp 18366 89
imp 18314 18367
imp 18368 89
imp 18369 89
imp 18312 18370
imp 18371 89
imp 18372 89
all 18373
imp 18374 89
imp 18307 18375
imp 18307 89
imp 18377 1209
imp 18378 89
imp 18376 18379
imp 18380 89
imp 18311 1209
imp 1541 18330
all 18383
all 18384
imp 18385 1636
imp 18386 89
imp 18387 89
imp 393 18388
imp 18389 89
imp 18390 89
all 18391
imp 18392 89
imp 18393 89
all 18394
imp 18395 89
imp 18396 7703
imp 18397 89
imp 18398 89
all 18399
imp 18400 89
imp 7709 18361
imp 18355 18402
imp 18403 89
imp 18401 18404
imp 18405 89
imp 18406 89
imp 8576 18407
imp 18408 89
imp 18409 89
imp 18382 18410
imp 18411 89
imp 18412 89
all 18413
imp 18414 89
imp 18307 18415
imp 18377 487
imp 18417 89
imp 18416 18418
imp 18419 89
imp 18311 487
imp 495 18330
all 18422
all 18423
imp 18424 531
imp 18425 89
imp 18426 89
imp 393 18427
imp 18428 89
imp 18429 89
all 18430
imp 18431 89
imp 18432 89
all 18433
imp 18434 89
imp 18435 2212
imp 18436 89
imp 18437 89
all 18438
imp 18439 89
imp 2177 18361
imp 18355 18441
imp 18442 89
imp 18440 18443
imp 18444 89
imp 18445 89
imp 2196 18446
imp 18447 89
imp 18448 89
imp 18421 18449
imp 18450 89
imp 18451 89
all 18452
imp 18453 89
imp 18307 18454
imp 18377 206
imp 18456 89
imp 18455 18457
imp 18458 89
imp 18459 2969
imp 18420 18460
imp 18381 18461
all 18462
all 18463
all 18464
imp 207 18465
imp 17764 18466
= 59 6490
imp 18468 89
all 18469
imp 18470 89
= 1 6421
imp 459 18472
imp 18471 18473
all 18474
imp 18475 89
imp 18355 18476
imp 18477 89
= 9659 51
imp 18479 89
all 18480
imp 18481 89
imp 18482 489
* 5 9177
s 18484
+ 18485 1
= 18486 404
imp 18487 89
all 18488
imp 18489 89
+ 409 18484
= 142 18491
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
imp 18490 18496
imp 18497 89
imp 328 18498
imp 2022 18499
all 18500
all 18501
imp 18502 2042
imp 18503 89
imp 18504 89
imp 393 18505
imp 18506 89
imp 18507 89
all 18508
imp 18509 89
imp 18510 89
all 18511
imp 18512 89
imp 18513 2896
imp 18514 89
imp 18515 89
all 18516
imp 18517 89
= 378 6490
imp 18519 89
all 18520
imp 18521 89
= 10666 5
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
imp 2864 18527
imp 18522 18528
imp 18529 89
imp 18518 18530
imp 18531 89
imp 18532 89
imp 2894 18533
imp 18534 89
imp 18535 89
imp 18483 18536
imp 18537 89
imp 18538 89
all 18539
imp 18540 89
imp 18478 18541
imp 18478 89
imp 18543 1209
imp 18544 89
imp 18542 18545
imp 18546 89
imp 18482 1209
imp 1541 18499
all 18549
all 18550
imp 18551 1636
imp 18552 89
imp 18553 89
imp 393 18554
imp 18555 89
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
all 18560
imp 18561 89
imp 18562 2918
imp 18563 89
imp 18564 89
all 18565
imp 18566 89
imp 2712 18527
imp 18522 18568
imp 18569 89
imp 18567 18570
imp 18571 89
imp 18572 89
imp 2916 18573
imp 18574 89
imp 18575 89
imp 18548 18576
imp 18577 89
imp 18578 89
all 18579
imp 18580 89
imp 18478 18581
imp 18543 487
imp 18583 89
imp 18582 18584
imp 18585 89
imp 18482 487
imp 495 18499
all 18588
all 18589
imp 18590 531
imp 18591 89
imp 18592 89
imp 393 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 18601 2212
imp 18602 89
imp 18603 89
all 18604
imp 18605 89
imp 2177 18527
imp 18522 18607
imp 18608 89
imp 18606 18609
imp 18610 89
imp 18611 89
imp 2196 18612
imp 18613 89
imp 18614 89
imp 18587 18615
imp 18616 89
imp 18617 89
all 18618
imp 18619 89
imp 18478 18620
imp 18543 206
imp 18622 89
imp 18621 18623
imp 18624 89
imp 18625 2969
imp 18586 18626
imp 18547 18627
all 18628
all 18629
all 18630
imp 207 18631
imp 2893 18632
all 18633
spec 3018 3108 6063
spec 18634 1604 18635
spec 18467 142 18636
= 0 1604
= 246 1739
imp 18639 89
all 18640
imp 18641 89
imp 659 16233
spec 204 0 6063
spec 18643 1604 18644
= 8020 2720
imp 18646 89
all 18647
imp 18648 89
imp 18649 17739
+ 3100 127
= 18651 5999
= 184 7509
imp 18653 89
all 18654
imp 18655 89
imp 18656 1759
all 18657
all 18658
* 13108 5
s 18660
= 1652 18661
imp 18662 89
all 18663
imp 18664 89
* 1 18661
+ 18666 261
= 17 18667
imp 18668 89
all 18669
imp 18670 89
imp 18671 89
imp 18665 18672
imp 18673 89
imp 18674 89
imp 18659 18675
imp 18676 89
imp 18677 89
imp 393 18678
imp 18679 89
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
all 18684
imp 18685 89
= 184 6490
imp 18687 89
all 18688
imp 18689 89
imp 18690 1759
all 18691
all 18692
* 10365 5
s 18694
= 260 18695
imp 18696 89
all 18697
imp 18698 89
* 1 18695
+ 18700 142
= 17 18701
imp 18702 89
all 18703
imp 18704 89
imp 18705 89
imp 18699 18706
imp 18707 89
imp 18708 89
imp 18693 18709
imp 18710 89
imp 18711 89
imp 393 18712
imp 18713 89
imp 18714 89
all 18715
imp 18716 89
imp 18717 89
all 18718
imp 18719 89
* 59 3137
= 18721 17
imp 18722 89
imp 1839 18723
imp 18724 89
imp 18725 89
imp 18720 18726
imp 18727 89
imp 18728 89
imp 18686 18729
imp 18730 89
imp 18731 89
imp 18652 18732
imp 18733 89
imp 18734 89
all 18735
imp 18736 89
imp 18737 89
all 18738
imp 18739 89
imp 18740 89
all 18741
imp 18742 89
imp 18743 89
all 18744
imp 18745 89
imp 6325 18746
imp 18747 89
imp 18650 18748
imp 18749 89
= 6416 3137
imp 18751 89
all 18752
imp 18753 89
= 8051 3108
imp 18755 89
all 18756
imp 18757 89
imp 18758 206
+ 5999 127
= 18760 6066
= 184 8990
imp 18762 89
all 18763
imp 18764 89
imp 18765 1759
all 18766
all 18767
* 13189 5
s 18769
= 1652 18770
imp 18771 89
all 18772
imp 18773 89
* 1 18770
+ 18775 261
= 17 18776
imp 18777 89
all 18778
imp 18779 89
imp 18780 89
imp 18774 18781
imp 18782 89
imp 18783 89
imp 18768 18784
imp 18785 89
imp 18786 89
imp 393 18787
imp 18788 89
imp 18789 89
all 18790
imp 18791 89
imp 18792 89
all 18793
imp 18794 89
= 260 18661
imp 18796 89
all 18797
imp 18798 89
+ 18666 142
= 17 18800
imp 18801 89
all 18802
imp 18803 89
imp 18804 89
imp 18799 18805
imp 18806 89
imp 18807 89
imp 18659 18808
imp 18809 89
imp 18810 89
imp 393 18811
imp 18812 89
imp 18813 89
all 18814
imp 18815 89
imp 18816 89
all 18817
imp 18818 89
imp 18819 1845
imp 18820 89
imp 18821 89
imp 18795 18822
imp 18823 89
imp 18824 89
imp 18761 18825
imp 18826 89
imp 18827 89
all 18828
imp 18829 89
imp 18830 89
all 18831
imp 18832 89
imp 18833 89
all 18834
imp 18835 89
imp 18836 89
all 18837
imp 18838 89
imp 18754 18839
imp 18840 89
imp 18759 18841
imp 18842 89
imp 18843 659
imp 18754 18844
= 25 3100
imp 18846 89
all 18847
imp 18848 89
+ 6378 1
= 18850 17
imp 18851 89
all 18852
imp 18853 89
imp 18854 206
= 1737 6326
= 184 9062
imp 18857 89
all 18858
imp 18859 89
imp 18860 1759
all 18861
all 18862
* 13268 5
s 18864
= 1652 18865
imp 18866 89
all 18867
imp 18868 89
* 1 18865
+ 18870 261
= 17 18871
imp 18872 89
all 18873
imp 18874 89
imp 18875 89
imp 18869 18876
imp 18877 89
imp 18878 89
imp 18863 18879
imp 18880 89
imp 18881 89
imp 393 18882
imp 18883 89
imp 18884 89
all 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 18890 1848
imp 18891 89
imp 18892 89
imp 18856 18893
imp 18894 89
imp 18895 89
all 18896
imp 18897 89
imp 18898 89
all 18899
imp 18900 89
imp 18901 89
all 18902
imp 18903 89
imp 18904 89
all 18905
imp 18906 89
imp 18849 18907
imp 18908 89
imp 18855 18909
imp 18910 89
imp 18911 659
imp 18849 18912
all 18913
spec 3218 2720 6063
spec 18914 1739 18915
spec 18845 1604 18916
mp 6325 18917 6063
mp 18750 18918 6063
mp 18642 18645 18919
subst 8019 1604 0 6063 8079
mp 18638 18920 18921
intro 18922
mp 18296 18637 18923
= 0 142
spec 18643 142 18644
= 3088 5113
imp 18927 89
all 18928
imp 18929 89
+ 5118 491
= 17 18931
imp 18932 89
all 18933
imp 18934 89
imp 18935 89
imp 18930 18936
imp 18937 89
imp 18938 89
imp 5111 18939
imp 18940 89
imp 18941 89
imp 393 18942
imp 18943 89
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
all 18948
imp 18949 89
imp 3277 9163
imp 18951 89
imp 18952 89
imp 393 18953
imp 18954 89
imp 18955 89
all 18956
imp 18957 89
imp 18958 89
all 18959
imp 18960 89
imp 18961 659
spec 3070 491 6063
spec 18962 142 18963
mp 18950 18964 6063
mp 1583 18926 18965
subst 3686 142 0 6063 12831
mp 18925 18966 18967
intro 18968
mp 2177 18924 18969
spec 18295 1 18970
spec 18121 992 18971
spec 17948 5 18972
mp 17525 18973 6063
mp 17783 18974 6063
mp 17738 18975 6063
refl 42
law 18977
subst 17699 1 17634 18976 18978
subst 17633 17635 17623 17698 18979
imp 17454 489
imp 4555 489
imp 2022 17473
all 18983
all 18984
imp 18985 2042
imp 18986 89
imp 18987 89
imp 393 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
imp 18993 89
all 18994
imp 18995 89
imp 18996 17025
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 17031 17505
imp 17499 19002
imp 19003 89
imp 19001 19004
imp 19005 89
imp 19006 89
imp 18982 19007
imp 19008 89
imp 19009 89
imp 18981 19010
imp 19011 89
imp 19012 89
all 19013
imp 19014 89
imp 17450 19015
imp 17521 1209
imp 19017 89
imp 19016 19018
imp 19019 89
imp 17454 2134
* 17456 398
= 19022 0
imp 19023 2134
imp 1794 17473
all 19025
all 19026
imp 19027 3674
imp 19028 89
imp 19029 89
imp 393 19030
imp 19031 89
imp 19032 89
all 19033
imp 19034 89
imp 19035 89
all 19036
imp 19037 89
* 17488 491
= 64 19039
imp 19040 89
imp 19038 19041
imp 19042 89
imp 19043 89
all 19044
imp 19045 89
imp 19023 89
imp 19047 17505
imp 17499 19048
imp 19049 89
imp 19046 19050
imp 19051 89
imp 19052 89
imp 19024 19053
imp 19054 89
imp 19055 89
imp 19021 19056
imp 19057 89
imp 19058 89
all 19059
imp 19060 89
imp 17450 19061
imp 17521 489
imp 19063 89
imp 19062 19064
imp 19065 89
imp 17798 2711
= 19039 0
imp 19068 2711
imp 1743 17816
all 19070
all 19071
imp 19072 5192
imp 19073 89
imp 19074 89
imp 393 19075
imp 19076 89
imp 19077 89
all 19078
imp 19079 89
imp 19080 89
all 19081
imp 19082 89
* 17530 496
= 64 19084
imp 19085 89
imp 19083 19086
imp 19087 89
imp 19088 89
all 19089
imp 19090 89
imp 19068 89
imp 19092 17845
imp 17839 19093
imp 19094 89
imp 19091 19095
imp 19096 89
imp 19097 89
imp 19069 19098
imp 19099 89
imp 19100 89
imp 19067 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 17794 19106
imp 17861 2134
imp 19108 89
imp 19107 19109
imp 19110 89
imp 17920 18092
imp 19112 89
imp 19113 89
all 19114
imp 19115 89
imp 18098 17845
imp 17839 19117
imp 19118 89
imp 19116 19119
imp 19120 89
imp 19121 89
imp 18076 19122
imp 19123 89
imp 19124 89
imp 17906 19125
imp 19126 89
imp 19127 89
all 19128
imp 19129 89
imp 17794 19130
imp 19131 17942
imp 19132 89
= 142 8
imp 19133 19134
imp 17865 19135
imp 19111 19136
imp 17963 4555
= 19084 0
imp 19139 4555
imp 5108 17982
all 19141
all 19142
imp 19143 5127
imp 19144 89
imp 19145 89
imp 393 19146
imp 19147 89
imp 19148 89
all 19149
imp 19150 89
imp 19151 89
all 19152
imp 19153 89
* 17997 992
= 64 19155
imp 19156 89
imp 19154 19157
imp 19158 89
imp 19159 89
all 19160
imp 19161 89
imp 19139 89
imp 19163 18015
imp 18008 19164
imp 19165 89
imp 19162 19166
imp 19167 89
imp 19168 89
imp 19140 19169
imp 19170 89
imp 19171 89
imp 19138 19172
imp 19173 89
imp 19174 89
all 19175
imp 19176 89
imp 17959 19177
imp 18031 2711
imp 19179 89
imp 19178 19180
imp 19181 89
imp 17965 1209
imp 18050 17999
imp 19184 89
imp 19185 89
all 19186
imp 19187 89
imp 19188 18018
imp 19189 89
imp 19190 89
imp 19183 19191
imp 19192 89
imp 19193 89
imp 18036 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
imp 17959 19199
imp 19200 18072
imp 19201 89
imp 18090 18265
imp 19203 89
imp 19204 89
all 19205
imp 19206 89
imp 18271 18015
imp 18008 19208
imp 19209 89
imp 19207 19210
imp 19211 89
imp 19212 89
imp 18249 19213
imp 19214 89
imp 19215 89
imp 18075 19216
imp 19217 89
imp 19218 89
all 19219
imp 19220 89
imp 17959 19221
imp 19222 18115
imp 19223 89
= 261 8
imp 19224 19225
imp 19202 19226
imp 19182 19227
all 19228
= 19155 0
imp 19230 489
* 18170 1604
= 64 19232
imp 19233 89
imp 18169 19234
imp 19235 89
imp 19236 89
all 19237
imp 19238 89
imp 19230 89
imp 19240 18188
imp 18181 19241
imp 19242 89
imp 19239 19243
imp 19244 89
imp 19245 89
imp 19231 19246
imp 19247 89
imp 19248 89
imp 18137 19249
imp 19250 89
imp 19251 89
all 19252
imp 19253 89
imp 18132 19254
imp 19255 18206
imp 19256 89
imp 18138 1209
imp 18223 18172
imp 19259 89
imp 19260 89
all 19261
imp 19262 89
imp 19263 18191
imp 19264 89
imp 19265 89
imp 19258 19266
imp 19267 89
imp 19268 89
imp 18209 19269
imp 19270 89
imp 19271 89
all 19272
imp 19273 89
imp 18132 19274
imp 19275 18245
imp 19276 89
imp 15913 487
= 64 1604
imp 19279 89
imp 18263 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 15913 89
imp 19286 18188
imp 18181 19287
imp 19288 89
imp 19285 19289
imp 19290 89
imp 19291 89
imp 19278 19292
imp 19293 89
imp 19294 89
imp 18248 19295
imp 19296 89
imp 19297 89
all 19298
imp 19299 89
imp 18132 19300
imp 19301 18288
imp 19302 89
imp 19303 2969
imp 19277 19304
imp 19257 19305
all 19306
all 19307
* 1604 142
= 19309 0
imp 19310 89
* 18170 142
= 19312 0
imp 19313 489
* 5999 1604
* 19315 261
= 64 19316
imp 19317 89
imp 18344 19318
imp 19319 89
imp 19320 89
all 19321
imp 19322 89
imp 19313 89
imp 19324 18361
imp 18355 19325
imp 19326 89
imp 19323 19327
imp 19328 89
imp 19329 89
imp 19314 19330
imp 19331 89
imp 19332 89
imp 18312 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 18307 19338
imp 19339 18379
imp 19340 89
= 18170 0
imp 19342 1209
= 64 19315
imp 19344 89
imp 18396 19345
imp 19346 89
imp 19347 89
all 19348
imp 19349 89
imp 19342 89
imp 19351 18361
imp 18355 19352
imp 19353 89
imp 19350 19354
imp 19355 89
imp 19356 89
imp 19343 19357
imp 19358 89
imp 19359 89
imp 18382 19360
imp 19361 89
imp 19362 89
all 19363
imp 19364 89
imp 18307 19365
imp 19366 18418
imp 19367 89
imp 19368 18460
imp 19341 19369
all 19370
all 19371
all 19372
imp 207 19373
imp 17500 19374
spec 18634 19309 18635
spec 19375 261 19376
= 0 19309
= 246 17456
imp 19379 89
all 19380
imp 19381 89
spec 18643 19309 18644
= 246 8524
imp 19384 89
all 19385
imp 19386 89
imp 659 19387
imp 6551 19388
spec 666 1604 6063
spec 19389 142 19390
mp 18642 19391 18919
mp 1583 19392 18965
mp 19382 19383 19393
= 1 17456
refl 19309
law 19396
subst 19395 19309 0 6063 19397
mp 19378 19394 19398
intro 19399
mp 19311 19377 19400
spec 18643 261 18644
= 4853 6287
imp 19403 89
all 19404
imp 19405 89
+ 6292 496
= 17 19407
imp 19408 89
all 19409
imp 19410 89
imp 19411 89
imp 19406 19412
imp 19413 89
imp 19414 89
imp 14277 19415
imp 19416 89
imp 19417 89
imp 393 19418
imp 19419 89
imp 19420 89
all 19421
imp 19422 89
imp 19423 89
all 19424
imp 19425 89
imp 15122 6394
imp 19427 89
imp 19428 89
imp 393 19429
imp 19430 89
imp 19431 89
all 19432
imp 19433 89
imp 19434 89
all 19435
imp 19436 89
imp 19437 659
spec 3070 1739 6063
spec 19438 261 19439
mp 19426 19440 6063
mp 4905 19402 19441
refl 261
law 19443
subst 2986 261 0 6063 19444
mp 16226 19442 19445
intro 19446
mp 2712 19401 19447
spec 19308 127 19448
spec 19229 1 19449
spec 19137 17 19450
imp 19083 3450
imp 19452 89
imp 19453 89
all 19454
imp 19455 89
imp 2893 17845
imp 17839 19457
imp 19458 89
imp 19456 19459
imp 19460 89
imp 19461 89
imp 5160 19462
imp 19463 89
imp 19464 89
imp 19067 19465
imp 19466 89
imp 19467 89
all 19468
imp 19469 89
imp 17794 19470
imp 19471 19109
imp 19472 89
* 19309 261
= 1 19022
+ 2720 5999
= 184 19476
imp 19477 89
all 19478
imp 19479 89
imp 19480 1759
all 19481
all 19482
+ 1604 3137
s 19484
* 19485 5
s 19486
= 8753 19487
imp 19488 89
all 19489
imp 19490 89
* 1 19487
+ 19492 992
= 17 19493
imp 19494 89
all 19495
imp 19496 89
imp 19497 89
imp 19491 19498
imp 19499 89
imp 19500 89
imp 19483 19501
imp 19502 89
imp 19503 89
imp 393 19504
imp 19505 89
imp 19506 89
all 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
+ 496 2720
s 19513
+ 19514 1
= 19515 2720
imp 19516 89
all 19517
imp 19518 89
imp 19519 17739
= 6321 19513
imp 19521 89
all 19522
imp 19523 89
+ 1739 3100
= 18651 19525
+ 5999 6490
= 184 19527
imp 19528 89
all 19529
imp 19530 89
imp 19531 1759
all 19532
all 19533
+ 3137 6326
s 19535
* 19536 5
s 19537
= 1652 19538
imp 19539 89
all 19540
imp 19541 89
* 1 19538
+ 19543 261
= 17 19544
imp 19545 89
all 19546
imp 19547 89
imp 19548 89
imp 19542 19549
imp 19550 89
imp 19551 89
imp 19534 19552
imp 19553 89
imp 19554 89
imp 393 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19560 89
all 19561
imp 19562 89
imp 19563 18729
imp 19564 89
imp 19565 89
imp 19526 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
imp 19574 89
all 19575
imp 19576 89
imp 19577 89
all 19578
imp 19579 89
imp 19524 19580
imp 19581 89
imp 19520 19582
imp 19583 89
+ 992 3108
s 19585
+ 19586 1
= 19587 3108
imp 19588 89
all 19589
imp 19590 89
imp 19591 17741
= 6416 19585
imp 19593 89
all 19594
imp 19595 89
= 18760 19476
+ 6066 7509
= 184 19598
imp 19599 89
all 19600
imp 19601 89
imp 19602 1759
all 19603
all 19604
+ 3100 6421
s 19606
* 19607 5
s 19608
= 1652 19609
imp 19610 89
all 19611
imp 19612 89
* 1 19609
+ 19614 261
= 17 19615
imp 19616 89
all 19617
imp 19618 89
imp 19619 89
imp 19613 19620
imp 19621 89
imp 19622 89
imp 19605 19623
imp 19624 89
imp 19625 89
imp 393 19626
imp 19627 89
imp 19628 89
all 19629
imp 19630 89
imp 19631 89
all 19632
imp 19633 89
* 59 3100
= 19635 17
imp 19636 89
imp 1839 19637
imp 19638 89
imp 19639 89
imp 18819 19640
imp 19641 89
imp 19642 89
imp 19634 19643
imp 19644 89
imp 19645 89
imp 19597 19646
imp 19647 89
imp 19648 89
all 19649
imp 19650 89
imp 19651 89
all 19652
imp 19653 89
imp 19654 89
all 19655
imp 19656 89
imp 19657 89
all 19658
imp 19659 89
imp 19596 19660
imp 19661 89
imp 19592 19662
imp 19663 89
= 4853 3280
imp 19665 89
all 19666
imp 19667 89
+ 3285 496
= 17 19669
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
imp 19668 19674
imp 19675 89
imp 19676 89
imp 3277 19677
imp 19678 89
imp 19679 89
imp 393 19680
imp 19681 89
imp 19682 89
all 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
= 8753 6380
imp 19689 89
all 19690
imp 19691 89
+ 6385 992
= 17 19693
imp 19694 89
all 19695
imp 19696 89
imp 19697 89
imp 19692 19698
imp 19699 89
imp 19700 89
imp 15122 19701
imp 19702 89
imp 19703 89
imp 393 19704
imp 19705 89
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
all 19710
imp 19711 89
+ 3108 6066
= 184 19713
imp 19714 89
all 19715
imp 19716 89
imp 19717 1759
all 19718
all 19719
s 19525
* 19721 5
s 19722
= 422 19723
imp 19724 89
all 19725
imp 19726 89
* 1 19723
+ 19728 127
= 17 19729
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
imp 19727 19734
imp 19735 89
imp 19736 89
imp 19720 19737
imp 19738 89
imp 19739 89
imp 393 19740
imp 19741 89
imp 19742 89
all 19743
imp 19744 89
imp 19745 89
all 19746
imp 19747 89
= 19022 1
imp 19748 19749
imp 19712 19750
imp 19688 19751
imp 19664 19752
+ 19485 1
= 19754 3137
imp 19755 89
all 19756
imp 19757 89
imp 19758 7034
= 7363 19484
imp 19760 89
all 19761
imp 19762 89
+ 6066 127
= 19764 19713
+ 6326 8990
= 184 19766
imp 19767 89
all 19768
imp 19769 89
imp 19770 1759
all 19771
all 19772
s 19527
* 19774 5
s 19775
= 1652 19776
imp 19777 89
all 19778
imp 19779 89
* 1 19776
+ 19781 261
= 17 19782
imp 19783 89
all 19784
imp 19785 89
imp 19786 89
imp 19780 19787
imp 19788 89
imp 19789 89
imp 19773 19790
imp 19791 89
imp 19792 89
imp 393 19793
imp 19794 89
imp 19795 89
all 19796
imp 19797 89
imp 19798 89
all 19799
imp 19800 89
= 260 18770
imp 19802 89
all 19803
imp 19804 89
+ 18775 142
= 17 19806
imp 19807 89
all 19808
imp 19809 89
imp 19810 89
imp 19805 19811
imp 19812 89
imp 19813 89
imp 18768 19814
imp 19815 89
imp 19816 89
imp 393 19817
imp 19818 89
imp 19819 89
all 19820
imp 19821 89
imp 19822 89
all 19823
imp 19824 89
* 59 5999
= 19826 17
imp 19827 89
imp 1839 19828
imp 19829 89
imp 19830 89
imp 19825 19831
imp 19832 89
imp 19833 89
imp 19801 19834
imp 19835 89
imp 19836 89
imp 19765 19837
imp 19838 89
imp 19839 89
all 19840
imp 19841 89
imp 19842 89
all 19843
imp 19844 89
imp 19845 89
all 19846
imp 19847 89
imp 19848 89
all 19849
imp 19850 89
imp 19763 19851
imp 19852 89
imp 19759 19853
imp 19854 89
= 8753 3147
imp 19856 89
all 19857
imp 19858 89
+ 3152 992
= 17 19860
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
imp 19859 19865
imp 19866 89
imp 19867 89
imp 3144 19868
imp 19869 89
imp 19870 89
imp 393 19871
imp 19872 89
imp 19873 89
all 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
= 260 15826
imp 19880 89
all 19881
imp 19882 89
+ 15831 142
= 17 19884
imp 19885 89
all 19886
imp 19887 89
imp 19888 89
imp 19883 19889
imp 19890 89
imp 19891 89
imp 15824 19892
imp 19893 89
imp 19894 89
imp 393 19895
imp 19896 89
imp 19897 89
all 19898
imp 19899 89
imp 19900 89
all 19901
imp 19902 89
= 184 19535
imp 19904 89
all 19905
imp 19906 89
imp 19907 1759
all 19908
all 19909
s 19476
* 19911 5
s 19912
= 422 19913
imp 19914 89
all 19915
imp 19916 89
* 1 19913
+ 19918 127
= 17 19919
imp 19920 89
all 19921
imp 19922 89
imp 19923 89
imp 19917 19924
imp 19925 89
imp 19926 89
imp 19910 19927
imp 19928 89
imp 19929 89
imp 393 19930
imp 19931 89
imp 19932 89
all 19933
imp 19934 89
imp 19935 89
all 19936
imp 19937 89
* 17488 5
= 19939 1
imp 19938 19940
imp 19903 19941
imp 19879 19942
imp 19855 19943
all 19944
+ 19721 1
= 19946 3100
imp 19947 89
all 19948
imp 19949 89
imp 19950 7172
= 8269 19525
imp 19952 89
all 19953
imp 19954 89
+ 6326 127
= 19956 19535
+ 6421 9062
= 184 19958
imp 19959 89
all 19960
imp 19961 89
imp 19962 1759
all 19963
all 19964
s 19598
* 19966 5
s 19967
= 1652 19968
imp 19969 89
all 19970
imp 19971 89
* 1 19968
+ 19973 261
= 17 19974
imp 19975 89
all 19976
imp 19977 89
imp 19978 89
imp 19972 19979
imp 19980 89
imp 19981 89
imp 19965 19982
imp 19983 89
imp 19984 89
imp 393 19985
imp 19986 89
imp 19987 89
all 19988
imp 19989 89
imp 19990 89
all 19991
imp 19992 89
= 260 18865
imp 19994 89
all 19995
imp 19996 89
+ 18870 142
= 17 19998
imp 19999 89
all 20000
imp 20001 89
imp 20002 89
imp 19997 20003
imp 20004 89
imp 20005 89
imp 18863 20006
imp 20007 89
imp 20008 89
imp 393 20009
imp 20010 89
imp 20011 89
all 20012
imp 20013 89
imp 20014 89
all 20015
imp 20016 89
* 59 6066
= 20018 17
imp 20019 89
imp 1839 20020
imp 20021 89
imp 20022 89
imp 20017 20023
imp 20024 89
imp 20025 89
imp 19993 20026
imp 20027 89
imp 20028 89
imp 19957 20029
imp 20030 89
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
all 20038
imp 20039 89
imp 20040 89
all 20041
imp 20042 89
imp 19955 20043
imp 20044 89
imp 19951 20045
imp 20046 89
= 184 6421
imp 20048 89
all 20049
imp 20050 89
imp 20051 1759
all 20052
all 20053
* 10143 5
s 20055
= 260 20056
imp 20057 89
all 20058
imp 20059 89
* 1 20056
+ 20061 142
= 17 20062
imp 20063 89
all 20064
imp 20065 89
imp 20066 89
imp 20060 20067
imp 20068 89
imp 20069 89
imp 20054 20070
imp 20071 89
imp 20072 89
imp 393 20073
imp 20074 89
imp 20075 89
all 20076
imp 20077 89
imp 20078 89
all 20079
imp 20080 89
= 184 19606
imp 20082 89
all 20083
imp 20084 89
imp 20085 1759
all 20086
all 20087
s 19713
* 20089 5
s 20090
= 422 20091
imp 20092 89
all 20093
imp 20094 89
* 1 20091
+ 20096 127
= 17 20097
imp 20098 89
all 20099
imp 20100 89
imp 20101 89
imp 20095 20102
imp 20103 89
imp 20104 89
imp 20088 20105
imp 20106 89
imp 20107 89
imp 393 20108
imp 20109 89
imp 20110 89
all 20111
imp 20112 89
imp 20113 89
all 20114
imp 20115 89
* 12792 5
= 20117 1
imp 20116 20118
imp 20081 20119
imp 3136 20120
imp 20047 20121
all 20122
all 20123
+ 19911 1
= 20125 5999
imp 20126 89
all 20127
imp 20128 89
imp 20129 489
= 9044 19476
imp 20131 89
all 20132
imp 20133 89
+ 6421 127
= 20135 19606
+ 6490 9130
= 184 20137
imp 20138 89
all 20139
imp 20140 89
imp 20141 1759
all 20142
all 20143
s 19766
* 20145 5
s 20146
= 1652 20147
imp 20148 89
all 20149
imp 20150 89
* 1 20147
+ 20152 261
= 17 20153
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
imp 20151 20158
imp 20159 89
imp 20160 89
imp 20144 20161
imp 20162 89
imp 20163 89
imp 393 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
imp 20169 89
all 20170
imp 20171 89
= 184 9130
imp 20173 89
all 20174
imp 20175 89
imp 20176 1759
all 20177
all 20178
s 8990
* 20180 5
s 20181
= 260 20182
imp 20183 89
all 20184
imp 20185 89
* 1 20182
+ 20187 142
= 17 20188
imp 20189 89
all 20190
imp 20191 89
imp 20192 89
imp 20186 20193
imp 20194 89
imp 20195 89
imp 20179 20196
imp 20197 89
imp 20198 89
imp 393 20199
imp 20200 89
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
all 20205
imp 20206 89
imp 20207 3311
imp 20208 89
imp 20209 89
imp 20172 20210
imp 20211 89
imp 20212 89
imp 20136 20213
imp 20214 89
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
imp 20221 89
all 20222
imp 20223 89
imp 20224 89
all 20225
imp 20226 89
imp 20134 20227
imp 20228 89
imp 20130 20229
imp 20230 89
= 422 19538
imp 20232 89
all 20233
imp 20234 89
+ 19543 127
= 17 20236
imp 20237 89
all 20238
imp 20239 89
imp 20240 89
imp 20235 20241
imp 20242 89
imp 20243 89
imp 19534 20244
imp 20245 89
imp 20246 89
imp 393 20247
imp 20248 89
imp 20249 89
all 20250
imp 20251 89
imp 20252 89
all 20253
imp 20254 89
imp 20255 3425
imp 18720 20256
imp 15026 20257
imp 20231 20258
all 20259
all 20260
all 20261
+ 3108 261
s 20263
+ 20264 1
= 20265 261
imp 20266 89
all 20267
imp 20268 89
imp 20269 489
= 1597 20263
imp 20271 89
all 20272
imp 20273 89
+ 5999 496
= 3232 20275
+ 7509 3108
= 184 20277
imp 20278 89
all 20279
imp 20280 89
imp 20281 1759
all 20282
all 20283
+ 6421 1739
s 20285
* 20286 5
s 20287
= 1652 20288
imp 20289 89
all 20290
imp 20291 89
* 1 20288
+ 20293 261
= 17 20294
imp 20295 89
all 20296
imp 20297 89
imp 20298 89
imp 20292 20299
imp 20300 89
imp 20301 89
imp 20284 20302
imp 20303 89
imp 20304 89
imp 393 20305
imp 20306 89
imp 20307 89
all 20308
imp 20309 89
imp 20310 89
all 20311
imp 20312 89
imp 20313 3314
imp 20314 89
imp 20315 89
imp 20276 20316
imp 20317 89
imp 20318 89
all 20319
imp 20320 89
imp 20321 89
all 20322
imp 20323 89
imp 20324 89
all 20325
imp 20326 89
imp 20327 89
all 20328
imp 20329 89
imp 20274 20330
imp 20331 89
imp 20270 20332
imp 20333 89
+ 6066 992
= 184 20335
imp 20336 89
all 20337
imp 20338 89
imp 20339 1759
all 20340
all 20341
+ 3100 491
s 20343
* 20344 5
s 20345
= 422 20346
imp 20347 89
all 20348
imp 20349 89
* 1 20346
+ 20351 127
= 17 20352
imp 20353 89
all 20354
imp 20355 89
imp 20356 89
imp 20350 20357
imp 20358 89
imp 20359 89
imp 20342 20360
imp 20361 89
imp 20362 89
imp 393 20363
imp 20364 89
imp 20365 89
all 20366
imp 20367 89
imp 20368 89
all 20369
imp 20370 89
imp 20371 3425
imp 3386 20372
imp 15146 20373
imp 20334 20374
all 20375
all 20376
all 20377
all 20378
spec 3434 491 6063
spec 20379 1739 20380
spec 20262 1604 20381
spec 20124 142 20382
spec 19945 261 20383
spec 19753 398 20384
= 7 3108
imp 20386 89
all 20387
imp 20388 89
imp 20389 17741
= 6416 5
imp 20391 89
all 20392
imp 20393 89
= 18760 142
= 1652 2028
imp 20396 89
all 20397
imp 20398 89
+ 2033 261
= 17 20400
imp 20401 89
all 20402
imp 20403 89
imp 20404 89
imp 20399 20405
imp 20406 89
imp 20407 89
imp 3362 20408
imp 20409 89
imp 20410 89
imp 393 20411
imp 20412 89
imp 20413 89
all 20414
imp 20415 89
imp 20416 89
all 20417
imp 20418 89
imp 20419 19643
imp 20420 89
imp 20421 89
imp 20395 20422
imp 20423 89
imp 20424 89
all 20425
imp 20426 89
imp 20427 89
all 20428
imp 20429 89
imp 20430 89
all 20431
imp 20432 89
imp 20433 89
all 20434
imp 20435 89
imp 20394 20436
imp 20437 89
imp 20390 20438
imp 20439 89
+ 491 1739
= 3108 1
+ 1739 491
+ 1 2720
= 6321 20444
spec 15 1739 6063
spec 20445 491 20446
+ 2720 496
= 1 20448
refl 20443
law 20450
subst 20449 20443 2720 6063 20451
subst 20442 20443 20441 20447 20452
subst 20440 2720 20441 20453 6063
mp 19584 20385 20454
mp 18950 20455 6063
mp 19426 20456 6063
imp 858 1759
all 20458
all 20459
= 6212 7596
imp 20461 89
all 20462
imp 20463 89
+ 7601 1604
= 17 20465
imp 20466 89
all 20467
imp 20468 89
imp 20469 89
imp 20464 20470
imp 20471 89
imp 20472 89
imp 20460 20473
imp 20474 89
imp 20475 89
imp 393 20476
imp 20477 89
imp 20478 89
all 20479
imp 20480 89
imp 20481 89
all 20482
imp 20483 89
subst 20484 2720 20441 20453 6063
mp 19512 20457 20485
refl 19474
law 20487
subst 19475 19474 398 20486 20488
subst 19473 398 19474 20489 6063
mp 19066 19451 20490
mp 17525 20491 6063
mp 19020 20492 6063
subst 7409 42 17623 18980 20493
subst 3589 127 17623 20494 7500
mp 17627 17631 20495
mp 17595 17626 20496
+ 2812 992
+ 20498 1
= 20499 17564
imp 20500 89
all 20501
imp 20502 89
= 143 20498
imp 20504 89
all 20505
imp 20506 89
+ 17596 1604
= 1597 20508
imp 20509 89
all 20510
imp 20511 89
+ 20508 1
= 20513 5
imp 20514 89
all 20515
imp 20516 89
imp 20517 7886
imp 20512 20518
+ 18 496
spec 12791 20520 12793
spec 20519 17609 20521
imp 17368 15758
imp 7034 15758
= 246 3108
imp 20525 89
all 20526
imp 20527 89
imp 3141 17384
all 20529
all 20530
imp 20531 6032
imp 20532 89
imp 20533 89
imp 393 20534
imp 20535 89
imp 20536 89
all 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
= 8 3137
imp 20543 89
all 20544
imp 20545 89
= 8051 5161
imp 20547 89
all 20548
imp 20549 89
imp 20550 89
imp 20546 20551
imp 20552 89
imp 20553 89
imp 20542 20554
imp 20555 89
imp 20556 89
all 20557
imp 20558 89
imp 20528 20559
imp 17407 20560
imp 20561 89
imp 20524 20562
imp 20563 89
imp 20564 89
imp 20523 20565
imp 20566 89
imp 17798 489
imp 2022 17816
all 20569
all 20570
imp 20571 2042
imp 20572 89
imp 20573 89
imp 393 20574
imp 20575 89
imp 20576 89
all 20577
imp 20578 89
imp 20579 89
all 20580
imp 20581 89
imp 20582 3450
imp 20583 89
imp 20584 89
all 20585
imp 20586 89
imp 20587 19459
imp 20588 89
imp 20589 89
imp 3597 20590
imp 20591 89
imp 20592 89
imp 20568 20593
imp 20594 89
imp 20595 89
all 20596
imp 20597 89
imp 17794 20598
imp 17861 1209
imp 20600 89
imp 20599 20601
imp 20602 89
imp 20603 89
imp 18961 20604
imp 20605 89
imp 20606 89
all 20607
imp 20608 89
imp 17798 2134
imp 1794 17816
all 20611
all 20612
imp 20613 3674
imp 20614 89
imp 20615 89
imp 393 20616
imp 20617 89
imp 20618 89
all 20619
imp 20620 89
imp 20621 89
all 20622
imp 20623 89
imp 20624 3450
imp 20625 89
imp 20626 89
all 20627
imp 20628 89
imp 20629 19459
imp 20630 89
imp 20631 89
imp 3694 20632
imp 20633 89
imp 20634 89
imp 20610 20635
imp 20636 89
imp 20637 89
all 20638
imp 20639 89
imp 17794 20640
imp 17861 489
imp 20642 89
imp 20641 20643
imp 20644 89
imp 20645 89
imp 19437 20646
imp 20647 89
imp 20648 89
all 20649
imp 20650 89
= 422 15826
imp 20652 89
all 20653
imp 20654 89
+ 15831 127
= 17 20656
imp 20657 89
all 20658
imp 20659 89
imp 20660 89
imp 20655 20661
imp 20662 89
imp 20663 89
imp 15824 20664
imp 20665 89
imp 20666 89
imp 393 20667
imp 20668 89
imp 20669 89
all 20670
imp 20671 89
imp 20672 89
all 20673
imp 20674 89
imp 19473 89
imp 20675 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
s 20448
= 6416 20682
imp 20683 89
all 20684
imp 20685 89
+ 3108 992
s 20687
= 7363 20688
imp 20689 89
all 20690
imp 20691 89
= 422 20056
imp 20693 89
all 20694
imp 20695 89
+ 20061 127
= 17 20697
imp 20698 89
all 20699
imp 20700 89
imp 20701 89
imp 20696 20702
imp 20703 89
imp 20704 89
imp 20054 20705
imp 20706 89
imp 20707 89
imp 393 20708
imp 20709 89
imp 20710 89
all 20711
imp 20712 89
imp 20713 89
all 20714
imp 20715 89
imp 487 4555
imp 19154 3450
imp 20718 89
imp 20719 89
all 20720
imp 20721 89
imp 2893 18015
imp 18008 20723
imp 20724 89
imp 20722 20725
imp 20726 89
imp 20727 89
imp 20717 20728
imp 20729 89
imp 20730 89
imp 19138 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
imp 17959 20736
imp 20737 19180
imp 20738 89
imp 20739 89
imp 20716 20740
imp 20741 89
imp 20742 89
all 20743
imp 20744 89
imp 17963 2711
imp 1743 17982
all 20747
all 20748
imp 20749 5192
imp 20750 89
imp 20751 89
imp 393 20752
imp 20753 89
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
all 20758
imp 20759 89
imp 20760 3450
imp 20761 89
imp 20762 89
all 20763
imp 20764 89
imp 20765 20725
imp 20766 89
imp 20767 89
imp 5160 20768
imp 20769 89
imp 20770 89
imp 20746 20771
imp 20772 89
imp 20773 89
all 20774
imp 20775 89
imp 17959 20776
imp 18031 2134
imp 20778 89
imp 20777 20779
imp 20780 89
imp 20781 89
imp 20675 20782
imp 20783 89
imp 20784 89
all 20785
imp 20786 89
imp 3144 6032
imp 20788 89
imp 20789 89
imp 393 20790
imp 20791 89
imp 20792 89
all 20793
imp 20794 89
imp 20795 89
all 20796
imp 20797 89
imp 17963 2134
imp 1794 17982
all 20800
all 20801
imp 20802 3674
imp 20803 89
imp 20804 89
imp 393 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 20810 89
all 20811
imp 20812 89
imp 20813 3450
imp 20814 89
imp 20815 89
all 20816
imp 20817 89
imp 20818 20725
imp 20819 89
imp 20820 89
imp 3694 20821
imp 20822 89
imp 20823 89
imp 20799 20824
imp 20825 89
imp 20826 89
all 20827
imp 20828 89
imp 17959 20829
imp 18031 489
imp 20831 89
imp 20830 20832
imp 20833 89
imp 20834 89
imp 20798 20835
imp 20836 89
imp 20837 89
all 20838
imp 20839 89
imp 17454 206
imp 7172 206
= 246 3137
imp 20843 89
all 20844
imp 20845 89
imp 953 17473
all 20847
all 20848
imp 20849 1046
imp 20850 89
imp 20851 89
imp 393 20852
imp 20853 89
imp 20854 89
all 20855
imp 20856 89
imp 20857 89
all 20858
imp 20859 89
= 18850 15184
imp 20861 89
all 20862
imp 20863 89
imp 20864 89
imp 8277 20865
imp 20866 89
imp 20867 89
imp 20860 20868
imp 20869 89
imp 20870 89
all 20871
imp 20872 89
imp 20846 20873
imp 17499 20874
imp 20875 89
imp 20842 20876
imp 20877 89
imp 20878 89
imp 20841 20879
imp 20880 89
+ 17596 5
= 1597 20882
imp 20883 89
all 20884
imp 20885 89
imp 20881 20886
imp 20840 20887
imp 20787 20888
imp 20745 20889
imp 20692 20890
+ 3137 1604
s 20892
= 8269 20893
imp 20894 89
all 20895
imp 20896 89
= 422 18695
imp 20898 89
all 20899
imp 20900 89
+ 18700 127
= 17 20902
imp 20903 89
all 20904
imp 20905 89
imp 20906 89
imp 20901 20907
imp 20908 89
imp 20909 89
imp 18693 20910
imp 20911 89
imp 20912 89
imp 393 20913
imp 20914 89
imp 20915 89
all 20916
imp 20917 89
imp 20918 89
all 20919
imp 20920 89
imp 18136 15639
imp 487 15639
imp 3274 18155
all 20924
all 20925
imp 20926 9163
imp 20927 89
imp 20928 89
imp 393 20929
imp 20930 89
imp 20931 89
all 20932
imp 20933 89
imp 20934 89
all 20935
imp 20936 89
imp 20937 3450
imp 20938 89
imp 20939 89
all 20940
imp 20941 89
imp 2893 18188
imp 18181 20943
imp 20944 89
imp 20942 20945
imp 20946 89
imp 20947 89
imp 20923 20948
imp 20949 89
imp 20950 89
imp 20922 20951
imp 20952 89
imp 20953 89
all 20954
imp 20955 89
imp 18132 20956
imp 18204 4555
imp 20958 89
imp 20957 20959
imp 20960 89
imp 20961 89
imp 20921 20962
imp 20963 89
imp 20964 89
all 20965
imp 20966 89
imp 18136 4555
imp 5108 18155
all 20969
all 20970
imp 20971 5127
imp 20972 89
imp 20973 89
imp 393 20974
imp 20975 89
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
imp 20982 3450
imp 20983 89
imp 20984 89
all 20985
imp 20986 89
imp 20987 20945
imp 20988 89
imp 20989 89
imp 20717 20990
imp 20991 89
imp 20992 89
imp 20968 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
imp 18132 20998
imp 18204 2711
imp 21000 89
imp 20999 21001
imp 21002 89
imp 21003 89
imp 20716 21004
imp 21005 89
imp 21006 89
all 21007
imp 21008 89
imp 3107 6158
imp 21010 89
imp 21011 89
imp 393 21012
imp 21013 89
imp 21014 89
all 21015
imp 21016 89
imp 21017 89
all 21018
imp 21019 89
imp 18169 3450
imp 21021 89
imp 21022 89
all 21023
imp 21024 89
imp 21025 20945
imp 21026 89
imp 21027 89
imp 3597 21028
imp 21029 89
imp 21030 89
imp 18137 21031
imp 21032 89
imp 21033 89
all 21034
imp 21035 89
imp 18132 21036
imp 21037 18206
imp 21038 89
imp 21039 89
imp 21020 21040
imp 21041 89
imp 21042 89
all 21043
imp 21044 89
imp 17798 206
imp 7248 206
= 246 3100
imp 21048 89
all 21049
imp 21050 89
imp 953 17816
all 21052
all 21053
imp 21054 1046
imp 21055 89
imp 21056 89
imp 393 21057
imp 21058 89
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
all 21063
imp 21064 89
= 8 5999
imp 21066 89
all 21067
imp 21068 89
= 11300 15284
imp 21070 89
all 21071
imp 21072 89
imp 21073 89
imp 21069 21074
imp 21075 89
imp 21076 89
imp 21065 21077
imp 21078 89
imp 21079 89
all 21080
imp 21081 89
imp 21051 21082
imp 17839 21083
imp 21084 89
imp 21047 21085
imp 21086 89
imp 21087 89
imp 21046 21088
imp 21089 89
+ 261 17
+ 21091 5
= 2128 21092
imp 21093 89
all 21094
imp 21095 89
imp 21090 21096
imp 21045 21097
imp 21009 21098
imp 20967 21099
imp 20897 21100
all 21101
+ 3100 1739
s 21103
= 9044 21104
imp 21105 89
all 21106
imp 21107 89
= 422 18661
imp 21109 89
all 21110
imp 21111 89
+ 18666 127
= 17 21113
imp 21114 89
all 21115
imp 21116 89
imp 21117 89
imp 21112 21118
imp 21119 89
imp 21120 89
imp 18659 21121
imp 21122 89
imp 21123 89
imp 393 21124
imp 21125 89
imp 21126 89
all 21127
imp 21128 89
imp 21129 89
all 21130
imp 21131 89
imp 18311 15758
imp 487 15758
imp 3141 18330
all 21135
all 21136
imp 21137 6032
imp 21138 89
imp 21139 89
imp 393 21140
imp 21141 89
imp 21142 89
all 21143
imp 21144 89
imp 21145 89
all 21146
imp 21147 89
imp 21148 3450
imp 21149 89
imp 21150 89
all 21151
imp 21152 89
imp 2893 18361
imp 18355 21154
imp 21155 89
imp 21153 21156
imp 21157 89
imp 21158 89
imp 21134 21159
imp 21160 89
imp 21161 89
imp 21133 21162
imp 21163 89
imp 21164 89
all 21165
imp 21166 89
imp 18307 21167
imp 18377 15639
imp 21169 89
imp 21168 21170
imp 21171 89
imp 21172 89
imp 21132 21173
imp 21174 89
imp 21175 89
all 21176
imp 21177 89
imp 18311 2134
imp 1794 18330
all 21180
all 21181
imp 21182 3674
imp 21183 89
imp 21184 89
imp 393 21185
imp 21186 89
imp 21187 89
all 21188
imp 21189 89
imp 21190 89
all 21191
imp 21192 89
imp 21193 3450
imp 21194 89
imp 21195 89
all 21196
imp 21197 89
imp 21198 21156
imp 21199 89
imp 21200 89
imp 3694 21201
imp 21202 89
imp 21203 89
imp 21179 21204
imp 21205 89
imp 21206 89
all 21207
imp 21208 89
imp 18307 21209
imp 18377 489
imp 21211 89
imp 21210 21212
imp 21213 89
imp 21214 89
imp 20921 21215
imp 21216 89
imp 21217 89
all 21218
imp 21219 89
imp 14277 6301
imp 21221 89
imp 21222 89
imp 393 21223
imp 21224 89
imp 21225 89
all 21226
imp 21227 89
imp 21228 89
all 21229
imp 21230 89
imp 18344 3450
imp 21232 89
imp 21233 89
all 21234
imp 21235 89
imp 21236 21156
imp 21237 89
imp 21238 89
imp 3597 21239
imp 21240 89
imp 21241 89
imp 18312 21242
imp 21243 89
imp 21244 89
all 21245
imp 21246 89
imp 18307 21247
imp 21248 18379
imp 21249 89
imp 21250 89
imp 21231 21251
imp 21252 89
imp 21253 89
all 21254
imp 21255 89
imp 17963 206
imp 7700 206
= 246 5999
imp 21259 89
all 21260
imp 21261 89
imp 953 17982
all 21263
all 21264
imp 21265 1046
imp 21266 89
imp 21267 89
imp 393 21268
imp 21269 89
imp 21270 89
all 21271
imp 21272 89
imp 21273 89
all 21274
imp 21275 89
= 8 6066
imp 21277 89
all 21278
imp 21279 89
= 12206 15980
imp 21281 89
all 21282
imp 21283 89
imp 21284 89
imp 21280 21285
imp 21286 89
imp 21287 89
imp 21276 21288
imp 21289 89
imp 21290 89
all 21291
imp 21292 89
imp 21262 21293
imp 18008 21294
imp 21295 89
imp 21258 21296
imp 21297 89
imp 21298 89
imp 21257 21299
imp 21300 89
= 2713 5368
imp 21302 89
all 21303
imp 21304 89
imp 21301 21305
imp 21256 21306
imp 21220 21307
imp 21178 21308
imp 21108 21309
all 21310
all 21311
+ 5999 2720
s 21313
= 9116 21314
imp 21315 89
all 21316
imp 21317 89
= 422 18770
imp 21319 89
all 21320
imp 21321 89
+ 18775 127
= 17 21323
imp 21324 89
all 21325
imp 21326 89
imp 21327 89
imp 21322 21328
imp 21329 89
imp 21330 89
imp 18768 21331
imp 21332 89
imp 21333 89
imp 393 21334
imp 21335 89
imp 21336 89
all 21337
imp 21338 89
imp 21339 89
all 21340
imp 21341 89
imp 18482 2711
imp 1743 18499
all 21344
all 21345
imp 21346 5192
imp 21347 89
imp 21348 89
imp 393 21349
imp 21350 89
imp 21351 89
all 21352
imp 21353 89
imp 21354 89
all 21355
imp 21356 89
imp 21357 3450
imp 21358 89
imp 21359 89
all 21360
imp 21361 89
imp 2893 18527
imp 18522 21363
imp 21364 89
imp 21362 21365
imp 21366 89
imp 21367 89
imp 5160 21368
imp 21369 89
imp 21370 89
imp 21343 21371
imp 21372 89
imp 21373 89
all 21374
imp 21375 89
imp 18478 21376
imp 18543 2134
imp 21378 89
imp 21377 21379
imp 21380 89
imp 21381 89
imp 21342 21382
imp 21383 89
imp 21384 89
all 21385
imp 21386 89
imp 18482 2134
imp 1794 18499
all 21389
all 21390
imp 21391 3674
imp 21392 89
imp 21393 89
imp 393 21394
imp 21395 89
imp 21396 89
all 21397
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
imp 21402 3450
imp 21403 89
imp 21404 89
all 21405
imp 21406 89
imp 21407 21365
imp 21408 89
imp 21409 89
imp 3694 21410
imp 21411 89
imp 21412 89
imp 21388 21413
imp 21414 89
imp 21415 89
all 21416
imp 21417 89
imp 18478 21418
imp 18543 489
imp 21420 89
imp 21419 21421
imp 21422 89
imp 21423 89
imp 21132 21424
imp 21425 89
imp 21426 89
all 21427
imp 21428 89
imp 18513 3450
imp 21430 89
imp 21431 89
all 21432
imp 21433 89
imp 21434 21365
imp 21435 89
imp 21436 89
imp 3597 21437
imp 21438 89
imp 21439 89
imp 18483 21440
imp 21441 89
imp 21442 89
all 21443
imp 21444 89
imp 18478 21445
imp 21446 18545
imp 21447 89
imp 21448 89
imp 19437 21449
imp 21450 89
imp 21451 89
all 21452
imp 21453 89
imp 18136 206
imp 8759 206
= 246 6066
imp 21457 89
all 21458
imp 21459 89
imp 953 18155
all 21461
all 21462
imp 21463 1046
imp 21464 89
imp 21465 89
imp 393 21466
imp 21467 89
imp 21468 89
all 21469
imp 21470 89
imp 21471 89
all 21472
imp 21473 89
= 13076 11975
imp 21475 89
all 21476
imp 21477 89
imp 21478 89
imp 12499 21479
imp 21480 89
imp 21481 89
imp 21474 21482
imp 21483 89
imp 21484 89
all 21485
imp 21486 89
imp 21460 21487
imp 18181 21488
imp 21489 89
imp 21456 21490
imp 21491 89
imp 21492 89
imp 21455 21493
imp 21494 89
imp 21495 5372
imp 21454 21496
imp 21429 21497
imp 21387 21498
imp 21318 21499
all 21500
all 21501
all 21502
+ 6066 261
s 21504
= 11611 21505
imp 21506 89
all 21507
imp 21508 89
= 422 18865
imp 21510 89
all 21511
imp 21512 89
+ 18870 127
= 17 21514
imp 21515 89
all 21516
imp 21517 89
imp 21518 89
imp 21513 21519
imp 21520 89
imp 21521 89
imp 18863 21522
imp 21523 89
imp 21524 89
imp 393 21525
imp 21526 89
imp 21527 89
all 21528
imp 21529 89
imp 21530 89
all 21531
imp 21532 89
= 59 7509
imp 21534 89
all 21535
imp 21536 89
= 1 6490
imp 459 21538
imp 21537 21539
all 21540
imp 21541 89
imp 18522 21542
imp 21543 89
= 9785 51
imp 21545 89
all 21546
imp 21547 89
imp 21548 2711
* 5 9675
s 21550
+ 21551 1
= 21552 404
imp 21553 89
all 21554
imp 21555 89
+ 409 21550
= 142 21557
imp 21558 89
all 21559
imp 21560 89
imp 21561 89
imp 21556 21562
imp 21563 89
imp 328 21564
imp 1743 21565
all 21566
all 21567
imp 21568 5192
imp 21569 89
imp 21570 89
imp 393 21571
imp 21572 89
imp 21573 89
all 21574
imp 21575 89
imp 21576 89
all 21577
imp 21578 89
imp 21579 3450
imp 21580 89
imp 21581 89
all 21582
imp 21583 89
= 378 7509
imp 21585 89
all 21586
imp 21587 89
* 7509 1
= 21589 5
imp 21590 89
all 21591
imp 21592 89
imp 21593 89
imp 2893 21594
imp 21588 21595
imp 21596 89
imp 21584 21597
imp 21598 89
imp 21599 89
imp 5160 21600
imp 21601 89
imp 21602 89
imp 21549 21603
imp 21604 89
imp 21605 89
all 21606
imp 21607 89
imp 21544 21608
imp 21544 89
imp 21610 2134
imp 21611 89
imp 21609 21612
imp 21613 89
imp 21614 89
imp 21533 21615
imp 21616 89
imp 21617 89
all 21618
imp 21619 89
imp 21548 2134
imp 1794 21565
all 21622
all 21623
imp 21624 3674
imp 21625 89
imp 21626 89
imp 393 21627
imp 21628 89
imp 21629 89
all 21630
imp 21631 89
imp 21632 89
all 21633
imp 21634 89
imp 21635 3450
imp 21636 89
imp 21637 89
all 21638
imp 21639 89
imp 21640 21597
imp 21641 89
imp 21642 89
imp 3694 21643
imp 21644 89
imp 21645 89
imp 21621 21646
imp 21647 89
imp 21648 89
all 21649
imp 21650 89
imp 21544 21651
imp 21610 489
imp 21653 89
imp 21652 21654
imp 21655 89
imp 21656 89
imp 21342 21657
imp 21658 89
imp 21659 89
all 21660
imp 21661 89
imp 21548 489
imp 2022 21565
all 21664
all 21665
imp 21666 2042
imp 21667 89
imp 21668 89
imp 393 21669
imp 21670 89
imp 21671 89
all 21672
imp 21673 89
imp 21674 89
all 21675
imp 21676 89
imp 21677 3450
imp 21678 89
imp 21679 89
all 21680
imp 21681 89
imp 21682 21597
imp 21683 89
imp 21684 89
imp 3597 21685
imp 21686 89
imp 21687 89
imp 21663 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
imp 21544 21693
imp 21610 1209
imp 21695 89
imp 21694 21696
imp 21697 89
imp 21698 89
imp 3685 21699
imp 21700 89
imp 21701 89
all 21702
imp 21703 89
imp 18311 206
imp 8909 206
= 246 6326
imp 21707 89
all 21708
imp 21709 89
imp 953 18330
all 21711
all 21712
imp 21713 1046
imp 21714 89
imp 21715 89
imp 393 21716
imp 21717 89
imp 21718 89
all 21719
imp 21720 89
imp 21721 89
all 21722
imp 21723 89
= 8 6421
imp 21725 89
all 21726
imp 21727 89
= 13117 10645
imp 21729 89
all 21730
imp 21731 89
imp 21732 89
imp 21728 21733
imp 21734 89
imp 21735 89
imp 21724 21736
imp 21737 89
imp 21738 89
all 21739
imp 21740 89
imp 21710 21741
imp 18355 21742
imp 21743 89
imp 21706 21744
imp 21745 89
imp 21746 89
imp 21705 21747
imp 21748 89
imp 21749 5372
imp 21704 21750
imp 21662 21751
imp 21620 21752
imp 21509 21753
all 21754
all 21755
all 21756
all 21757
= 9537 3221
imp 21759 89
all 21760
imp 21761 89
= 422 20182
imp 21763 89
all 21764
imp 21765 89
+ 20187 127
= 17 21767
imp 21768 89
all 21769
imp 21770 89
imp 21771 89
imp 21766 21772
imp 21773 89
imp 21774 89
imp 20179 21775
imp 21776 89
imp 21777 89
imp 393 21778
imp 21779 89
imp 21780 89
all 21781
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
= 59 8990
imp 21787 89
all 21788
imp 21789 89
= 1 7509
imp 459 21791
imp 21790 21792
all 21793
imp 21794 89
imp 21588 21795
imp 21796 89
= 10015 51
imp 21798 89
all 21799
imp 21800 89
imp 21801 2711
* 5 9801
s 21803
+ 21804 1
= 21805 404
imp 21806 89
all 21807
imp 21808 89
+ 409 21803
= 142 21810
imp 21811 89
all 21812
imp 21813 89
imp 21814 89
imp 21809 21815
imp 21816 89
imp 328 21817
imp 1743 21818
all 21819
all 21820
imp 21821 5192
imp 21822 89
imp 21823 89
imp 393 21824
imp 21825 89
imp 21826 89
all 21827
imp 21828 89
imp 21829 89
all 21830
imp 21831 89
imp 21832 3450
imp 21833 89
imp 21834 89
all 21835
imp 21836 89
= 378 8990
imp 21838 89
all 21839
imp 21840 89
* 8990 1
= 21842 5
imp 21843 89
all 21844
imp 21845 89
imp 21846 89
imp 2893 21847
imp 21841 21848
imp 21849 89
imp 21837 21850
imp 21851 89
imp 21852 89
imp 5160 21853
imp 21854 89
imp 21855 89
imp 21802 21856
imp 21857 89
imp 21858 89
all 21859
imp 21860 89
imp 21797 21861
imp 21797 89
imp 21863 2134
imp 21864 89
imp 21862 21865
imp 21866 89
imp 21867 89
imp 21786 21868
imp 21869 89
imp 21870 89
all 21871
imp 21872 89
imp 21801 2134
imp 1794 21818
all 21875
all 21876
imp 21877 3674
imp 21878 89
imp 21879 89
imp 393 21880
imp 21881 89
imp 21882 89
all 21883
imp 21884 89
imp 21885 89
all 21886
imp 21887 89
imp 21888 3450
imp 21889 89
imp 21890 89
all 21891
imp 21892 89
imp 21893 21850
imp 21894 89
imp 21895 89
imp 3694 21896
imp 21897 89
imp 21898 89
imp 21874 21899
imp 21900 89
imp 21901 89
all 21902
imp 21903 89
imp 21797 21904
imp 21863 489
imp 21906 89
imp 21905 21907
imp 21908 89
imp 21909 89
imp 5255 21910
imp 21911 89
imp 21912 89
all 21913
imp 21914 89
imp 21801 489
imp 2022 21818
all 21917
all 21918
imp 21919 2042
imp 21920 89
imp 21921 89
imp 393 21922
imp 21923 89
imp 21924 89
all 21925
imp 21926 89
imp 21927 89
all 21928
imp 21929 89
imp 21930 3450
imp 21931 89
imp 21932 89
all 21933
imp 21934 89
imp 21935 21850
imp 21936 89
imp 21937 89
imp 3597 21938
imp 21939 89
imp 21940 89
imp 21916 21941
imp 21942 89
imp 21943 89
all 21944
imp 21945 89
imp 21797 21946
imp 21863 1209
imp 21948 89
imp 21947 21949
imp 21950 89
imp 21951 89
imp 3685 21952
imp 21953 89
imp 21954 89
all 21955
imp 21956 89
imp 18482 206
imp 9912 206
imp 953 18499
all 21960
all 21961
imp 21962 1046
imp 21963 89
imp 21964 89
imp 393 21965
imp 21966 89
imp 21967 89
all 21968
imp 21969 89
imp 21970 89
all 21971
imp 21972 89
= 8 6490
imp 21974 89
all 21975
imp 21976 89
= 13198 17801
imp 21978 89
all 21979
imp 21980 89
imp 21981 89
imp 21977 21982
imp 21983 89
imp 21984 89
imp 21973 21985
imp 21986 89
imp 21987 89
all 21988
imp 21989 89
imp 11786 21990
imp 18522 21991
imp 21992 89
imp 21959 21993
imp 21994 89
imp 21995 89
imp 21958 21996
imp 21997 89
imp 21998 5372
imp 21957 21999
imp 21915 22000
imp 21873 22001
imp 21762 22002
all 22003
all 22004
all 22005
all 22006
all 22007
= 59 9062
imp 22009 89
all 22010
imp 22011 89
= 1 8990
imp 459 22013
imp 22012 22014
all 22015
imp 22016 89
imp 21841 22017
imp 22018 89
= 10246 51
imp 22020 89
all 22021
imp 22022 89
imp 22023 2711
* 5 9666
s 22025
+ 22026 1
= 22027 404
imp 22028 89
all 22029
imp 22030 89
+ 409 22025
= 142 22032
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
imp 22031 22037
imp 22038 89
imp 328 22039
imp 1743 22040
all 22041
all 22042
imp 22043 5192
imp 22044 89
imp 22045 89
imp 393 22046
imp 22047 89
imp 22048 89
all 22049
imp 22050 89
imp 22051 89
all 22052
imp 22053 89
imp 22054 3450
imp 22055 89
imp 22056 89
all 22057
imp 22058 89
= 378 9062
imp 22060 89
all 22061
imp 22062 89
* 9062 1
= 22064 5
imp 22065 89
all 22066
imp 22067 89
imp 22068 89
imp 2893 22069
imp 22063 22070
imp 22071 89
imp 22059 22072
imp 22073 89
imp 22074 89
imp 5160 22075
imp 22076 89
imp 22077 89
imp 22024 22078
imp 22079 89
imp 22080 89
all 22081
imp 22082 89
imp 22019 22083
imp 22019 89
imp 22085 2134
imp 22086 89
imp 22084 22087
imp 22088 89
imp 22089 89
imp 5138 22090
imp 22091 89
imp 22092 89
all 22093
imp 22094 89
imp 22023 2134
imp 1794 22040
all 22097
all 22098
imp 22099 3674
imp 22100 89
imp 22101 89
imp 393 22102
imp 22103 89
imp 22104 89
all 22105
imp 22106 89
imp 22107 89
all 22108
imp 22109 89
imp 22110 3450
imp 22111 89
imp 22112 89
all 22113
imp 22114 89
imp 22115 22072
imp 22116 89
imp 22117 89
imp 3694 22118
imp 22119 89
imp 22120 89
imp 22096 22121
imp 22122 89
imp 22123 89
all 22124
imp 22125 89
imp 22019 22126
imp 22085 489
imp 22128 89
imp 22127 22129
imp 22130 89
imp 22131 89
imp 5255 22132
imp 22133 89
imp 22134 89
all 22135
imp 22136 89
imp 22023 489
imp 2022 22040
all 22139
all 22140
imp 22141 2042
imp 22142 89
imp 22143 89
imp 393 22144
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 22149 89
all 22150
imp 22151 89
imp 22152 3450
imp 22153 89
imp 22154 89
all 22155
imp 22156 89
imp 22157 22072
imp 22158 89
imp 22159 89
imp 3597 22160
imp 22161 89
imp 22162 89
imp 22138 22163
imp 22164 89
imp 22165 89
all 22166
imp 22167 89
imp 22019 22168
imp 22085 1209
imp 22170 89
imp 22169 22171
imp 22172 89
imp 22173 89
imp 3685 22174
imp 22175 89
imp 22176 89
all 22177
imp 22178 89
imp 21548 206
imp 953 21565
all 22181
all 22182
imp 22183 1046
imp 22184 89
imp 22185 89
imp 393 22186
imp 22187 89
imp 22188 89
all 22189
imp 22190 89
imp 22191 89
all 22192
imp 22193 89
= 4853 17967
imp 22195 89
all 22196
imp 22197 89
imp 22198 89
imp 4852 22199
imp 22200 89
imp 22201 89
imp 22194 22202
imp 22203 89
imp 22204 89
all 22205
imp 22206 89
imp 4548 22207
imp 21588 22208
imp 22209 89
imp 4588 22210
imp 22211 89
imp 22212 89
imp 22180 22213
imp 22214 89
imp 22215 5372
imp 22179 22216
imp 22137 22217
imp 22095 22218
imp 5104 22219
all 22220
all 22221
all 22222
all 22223
all 22224
all 22225
spec 5385 3108 6063
mp 17450 22227 6063
spec 22226 2720 22228
spec 22008 1739 22229
spec 21758 491 22230
spec 21503 127 22231
spec 21312 17 22232
spec 21102 5 22233
spec 20891 496 22234
= 8 20688
imp 22236 89
all 22237
imp 22238 89
spec 117 20443 6063
subst 22239 20443 2720 6063 22240
mp 20686 22235 22241
imp 15639 2134
imp 19038 18092
imp 22244 89
imp 22245 89
all 22246
imp 22247 89
imp 18098 17505
imp 17499 22249
imp 22250 89
imp 22248 22251
imp 22252 89
imp 22253 89
imp 22243 22254
imp 22255 89
imp 22256 89
imp 19021 22257
imp 22258 89
imp 22259 89
all 22260
imp 22261 89
imp 17450 22262
imp 22263 19064
imp 22264 89
imp 22265 89
imp 19712 22266
imp 22267 89
spec 20679 398 6063
mp 19712 6063 6063
mp 22265 22270 6063
intro 22271
mp 22268 22269 22272
intro 22273
mp 20681 22242 22274
imp 19020 89
imp 19426 22276
imp 22277 89
spec 20649 261 6063
mp 19426 6063 6063
mp 19020 22280 6063
intro 22281
mp 22278 22279 22282
intro 22283
mp 20651 22275 22284
imp 17738 89
imp 18950 22286
imp 22287 89
spec 20607 142 6063
mp 18950 6063 6063
mp 17738 22290 6063
intro 22291
mp 22288 22289 22292
intro 22293
mp 20609 22285 22294
mp 20567 22295 6063
mp 20507 20522 22296
= 20520 17609
= 20498 1
imp 22299 20517
spec 125 20520 6063
spec 22300 17609 22301
+ 17 496
+ 5 22303
= 1 17564
= 17564 1
+ 496 17642
+ 992 17644
= 22308 1
+ 496 17
+ 5 22310
+ 17 3098
= 22312 25
+ 1 992
= 6691 22314
spec 15 496 6063
spec 22315 17 22316
refl 22311
law 22318
subst 22313 22310 22303 22317 22319
+ 992 25
+ 17 6691
= 22321 22322
+ 1604 8
+ 5 5154
= 22324 22325
all 22326
spec 34 496 6063
spec 22327 5 22328
spec 22323 17 22329
subst 22309 22311 22304 22320 22330
= 17564 6691
refl 17609
law 22333
subst 22332 18 17642 17672 22334
subst 22306 22307 22304 22331 22335
subst 22305 17609 22304 22336 22334
+ 17642 496
+ 17644 1
+ 17 128
= 22339 22340
spec 17687 17 17688
spec 22341 496 22342
= 20498 22314
refl 20520
law 22345
subst 22344 18 17642 17672 22346
subst 22299 22338 22304 22343 22347
subst 22299 22304 17609 22337 22348
mp 22298 22302 22349
mp 20503 22297 22350
mp 17591 20497 22351
mp 17568 17587 22352
mp 6053 6063 22353
intro 22354
gen 22355
mp 17527 17561 22356
intro 22357
dne 22358
mp 17439 6063 22359
intro 22360
gen 22361
mp 17434 17435 22362
intro 22363
dne 22364
mp 17353 6063 22365
intro 22366
gen 22367
mp 17348 17349 22368
intro 22369
dne 22370
mp 17307 6063 22371
intro 22372
gen 22373
mp 17298 17303 22374
intro 22375
dne 22376
mp 17274 6063 22377
intro 22378
gen 22379
mp 17269 17270 22380
intro 22381
dne 22382
mp 4987 6063 22383
intro 22384
gen 22385
mp 17266 17267 22386
intro 22387
dne 22388
mp 147 6063 22389
intro 22390
gen 22391
mp 17266 17267 22392
intro 22393
dne 22394
mp 132 6063 22395
intro 22396
gen 22397
mp 5394 6063 22398
intro 22399
dne 22400
mp 123 6063 22401
intro 22402
mp 17116 17264 22403
intro 22404
dne 22405
mp 123 6063 22406
intro 22407
mp 2994 17115 22408
intro 22409
dne 22410
intro 22411
intro 22412
intro 22413
gen 22414
gen 22415
gen 22416
gen 22417
gen 22418
gen 22419
mp 5535 17077 22420
intro 22421
imp 15182 2711
imp 1743 15199
all 22424
all 22425
imp 22426 5192
imp 22427 89
imp 22428 89
imp 393 22429
imp 22430 89
imp 22431 89
all 22432
imp 22433 89
imp 22434 89
all 22435
imp 22436 89
imp 22437 3450
imp 22438 89
imp 22439 89
all 22440
imp 22441 89
imp 2893 15227
imp 15222 22443
imp 22444 89
imp 22442 22445
imp 22446 89
imp 22447 89
imp 5160 22448
imp 22449 89
imp 22450 89
imp 22423 22451
imp 22452 89
imp 22453 89
all 22454
imp 22455 89
imp 15178 22456
imp 15243 2134
imp 22458 89
imp 22457 22459
imp 22460 89
imp 22461 89
imp 5138 22462
imp 22463 89
imp 22464 89
all 22465
imp 22466 89
imp 15182 2134
imp 1794 15199
all 22469
all 22470
imp 22471 3674
imp 22472 89
imp 22473 89
imp 393 22474
imp 22475 89
imp 22476 89
all 22477
imp 22478 89
imp 22479 89
all 22480
imp 22481 89
imp 22482 3450
imp 22483 89
imp 22484 89
all 22485
imp 22486 89
imp 22487 22445
imp 22488 89
imp 22489 89
imp 3694 22490
imp 22491 89
imp 22492 89
imp 22468 22493
imp 22494 89
imp 22495 89
all 22496
imp 22497 89
imp 15178 22498
imp 15243 489
imp 22500 89
imp 22499 22501
imp 22502 89
imp 22503 89
imp 5255 22504
imp 22505 89
imp 22506 89
all 22507
imp 22508 89
imp 15182 489
imp 2022 15199
all 22511
all 22512
imp 22513 2042
imp 22514 89
imp 22515 89
imp 393 22516
imp 22517 89
imp 22518 89
all 22519
imp 22520 89
imp 22521 89
all 22522
imp 22523 89
imp 22524 3450
imp 22525 89
imp 22526 89
all 22527
imp 22528 89
imp 22529 22445
imp 22530 89
imp 22531 89
imp 3597 22532
imp 22533 89
imp 22534 89
imp 22510 22535
imp 22536 89
imp 22537 89
all 22538
imp 22539 89
imp 15178 22540
imp 15243 1209
imp 22542 89
imp 22541 22543
imp 22544 89
imp 22545 89
imp 3685 22546
imp 22547 89
imp 22548 89
all 22549
imp 22550 89
= 4853 1605
imp 22552 89
all 22553
imp 22554 89
imp 22555 89
imp 4852 22556
imp 22557 89
imp 22558 89
imp 15654 22559
imp 22560 89
imp 22561 89
all 22562
imp 22563 89
imp 4548 22564
imp 5142 22565
imp 22566 89
imp 4588 22567
imp 22568 89
imp 22569 89
imp 15638 22570
imp 22571 89
imp 22572 5372
imp 22551 22573
imp 22509 22574
imp 22467 22575
imp 5104 22576
all 22577
all 22578
all 22579
all 22580
all 22581
all 22582
imp 255 22583
all 22584
all 22585
= 7 6
imp 22587 89
all 22588
imp 22589 89
= 7 183
imp 22591 89
all 22592
imp 22593 89
imp 22594 22583
imp 15282 2711
imp 1743 15299
all 22597
all 22598
imp 22599 5192
imp 22600 89
imp 22601 89
imp 393 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
imp 22610 3450
imp 22611 89
imp 22612 89
all 22613
imp 22614 89
imp 2893 15328
imp 15322 22616
imp 22617 89
imp 22615 22618
imp 22619 89
imp 22620 89
imp 5160 22621
imp 22622 89
imp 22623 89
imp 22596 22624
imp 22625 89
imp 22626 89
all 22627
imp 22628 89
imp 15278 22629
imp 15344 2134
imp 22631 89
imp 22630 22632
imp 22633 89
imp 22634 89
imp 5138 22635
imp 22636 89
imp 22637 89
all 22638
imp 22639 89
imp 15282 2134
imp 1794 15299
all 22642
all 22643
imp 22644 3674
imp 22645 89
imp 22646 89
imp 393 22647
imp 22648 89
imp 22649 89
all 22650
imp 22651 89
imp 22652 89
all 22653
imp 22654 89
imp 22655 3450
imp 22656 89
imp 22657 89
all 22658
imp 22659 89
imp 22660 22618
imp 22661 89
imp 22662 89
imp 3694 22663
imp 22664 89
imp 22665 89
imp 22641 22666
imp 22667 89
imp 22668 89
all 22669
imp 22670 89
imp 15278 22671
imp 15344 489
imp 22673 89
imp 22672 22674
imp 22675 89
imp 22676 89
imp 5255 22677
imp 22678 89
imp 22679 89
all 22680
imp 22681 89
imp 15282 489
imp 2022 15299
all 22684
all 22685
imp 22686 2042
imp 22687 89
imp 22688 89
imp 393 22689
imp 22690 89
imp 22691 89
all 22692
imp 22693 89
imp 22694 89
all 22695
imp 22696 89
imp 22697 3450
imp 22698 89
imp 22699 89
all 22700
imp 22701 89
imp 22702 22618
imp 22703 89
imp 22704 89
imp 3597 22705
imp 22706 89
imp 22707 89
imp 22683 22708
imp 22709 89
imp 22710 89
all 22711
imp 22712 89
imp 15278 22713
imp 15344 1209
imp 22715 89
imp 22714 22716
imp 22717 89
imp 22718 89
imp 3685 22719
imp 22720 89
imp 22721 89
all 22722
imp 22723 89
= 4853 2136
imp 22725 89
all 22726
imp 22727 89
imp 22728 89
imp 4852 22729
imp 22730 89
imp 22731 89
imp 15777 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 4548 22737
imp 5212 22738
imp 22739 89
imp 4588 22740
imp 22741 89
imp 22742 89
imp 15757 22743
imp 22744 89
imp 22745 5372
imp 22724 22746
imp 22682 22747
imp 22640 22748
imp 5104 22749
all 22750
all 22751
all 22752
all 22753
all 22754
all 22755
imp 255 22756
all 22757
spec 22758 208 6063
spec 22595 1 22759
spec 107 208 6063
mp 22590 22760 22761
gen 22762
intro 22763
all 22595
imp 22585 22765
all 22766
= 7 0
imp 22768 89
all 22769
imp 22770 89
imp 22771 5383
all 22772
ind 22585
spec 196 1 6063
imp 112 201
imp 397 22776
imp 123 5711
imp 1735 22778
all 22779
spec 140 208 6063
spec 22780 0 22781
spec 22777 1 22782
mp 22771 22783 6063
mp 112 22784 17112
mp 195 22775 22785
intro 22786
dne 22787
intro 22788
gen 22789
mp 22773 22774 22790
= 7 1739
imp 22792 89
all 22793
imp 22794 89
+ 6197 1
= 22796 496
imp 22797 89
imp 22795 22798
imp 22799 89
imp 22800 89
all 22801
imp 22802 89
imp 15918 22803
imp 22804 89
imp 15914 22805
imp 22806 89
imp 22807 89
all 22808
= 2263 992
imp 22810 89
imp 785 22811
imp 22812 89
imp 22813 89
all 22814
imp 22815 89
imp 655 22816
imp 22817 89
imp 1153 22818
imp 22819 89
imp 22820 89
all 22821
imp 22822 89
spec 2481 398 6063
spec 22823 496 22824
+ 17596 17
= 1597 22826
imp 22827 89
all 22828
imp 22829 89
imp 16009 3450
imp 22831 89
imp 22832 89
all 22833
imp 22834 89
imp 2893 16024
imp 16018 22836
imp 22837 89
imp 22835 22838
imp 22839 89
imp 22840 89
imp 3437 22841
imp 22842 89
imp 22843 89
imp 15979 22844
imp 22845 89
imp 22846 89
all 22847
imp 22848 89
imp 15974 22849
imp 22850 16042
imp 22851 89
imp 22852 89
imp 3057 22853
imp 22854 89
imp 22855 89
all 22856
imp 22857 89
imp 22858 89
all 22859
spec 3485 1 6063
spec 3484 992 22861
+ 4549 127
= 2128 22863
imp 22864 89
all 22865
imp 22866 89
= 8753 1739
imp 22868 89
all 22869
imp 22870 89
imp 22871 89
= 6249 992
imp 22873 89
all 22874
imp 22875 89
imp 17741 206
+ 8524 1
= 22878 992
imp 22879 89
imp 20389 22880
imp 22881 89
imp 22882 89
all 22883
imp 22884 89
imp 6551 22885
imp 22886 89
imp 22877 22887
imp 22888 89
imp 22889 89
all 22890
= 2263 1604
imp 22892 89
imp 785 22893
imp 22894 89
imp 22895 89
all 22896
imp 22897 89
imp 655 22898
imp 22899 89
imp 1153 22900
imp 22901 89
imp 22902 89
all 22903
imp 22904 89
spec 2481 491 6063
spec 22905 1604 22906
+ 3220 142
= 2713 22908
imp 22909 89
all 22910
imp 22911 89
imp 7034 206
= 7 3137
imp 22914 89
all 22915
imp 22916 89
+ 13859 1
= 22918 992
imp 22919 89
imp 22917 22920
imp 22921 89
imp 22922 89
all 22923
imp 22924 89
imp 20528 22925
imp 22926 89
imp 22913 22927
imp 22928 89
imp 22929 89
all 22930
spec 22905 1739 22906
+ 2826 261
= 4773 22933
imp 22934 89
all 22935
imp 22936 89
imp 17830 3450
imp 22938 89
imp 22939 89
all 22940
imp 22941 89
imp 22942 19459
imp 22943 89
imp 22944 89
imp 3437 22945
imp 22946 89
imp 22947 89
imp 17799 22948
imp 22949 89
imp 22950 89
all 22951
imp 22952 89
imp 17794 22953
imp 22954 17863
imp 22955 89
imp 22956 89
imp 1839 22957
imp 22958 89
imp 22959 89
all 22960
imp 22961 89
imp 22962 89
all 22963
imp 3588 3476
imp 22965 89
imp 22966 89
all 22967
imp 22968 89
imp 22969 89
all 22970
imp 22971 89
spec 3485 5 6063
spec 22972 2720 22973
+ 3395 398
= 6691 22975
imp 22976 89
all 22977
imp 22978 89
imp 18050 3450
imp 22980 89
imp 22981 89
all 22982
imp 22983 89
imp 22984 20725
imp 22985 89
imp 22986 89
imp 3437 22987
imp 22988 89
imp 22989 89
imp 18036 22990
imp 22991 89
imp 22992 89
all 22993
imp 22994 89
imp 17959 22995
imp 22996 18072
imp 22997 89
imp 22998 89
imp 1839 22999
imp 23000 89
imp 23001 89
all 23002
imp 23003 89
imp 23004 89
all 23005
spec 22972 3108 22973
+ 2818 491
= 5154 23008
imp 23009 89
all 23010
imp 23011 89
= 4853 15284
imp 23013 89
all 23014
imp 23015 89
imp 23016 89
imp 4852 23017
imp 23018 89
imp 23019 89
imp 21065 23020
imp 23021 89
imp 23022 89
all 23023
imp 23024 89
imp 4548 23025
imp 17839 23026
imp 23027 89
imp 4588 23028
imp 23029 89
imp 23030 89
imp 21046 23031
imp 23032 89
imp 23033 89
all 23034
= 422 15980
imp 23036 89
all 23037
imp 23038 89
imp 23039 89
imp 693 23040
imp 23041 89
imp 23042 89
imp 21276 23043
imp 23044 89
imp 23045 89
all 23046
imp 23047 89
imp 655 23048
imp 18008 23049
imp 23050 89
imp 1153 23051
imp 23052 89
imp 23053 89
imp 21257 23054
imp 23055 89
imp 23056 89
all 23057
imp 23058 89
spec 1437 3137 6063
spec 23059 261 23060
+ 3387 496
= 6249 23062
imp 23063 89
all 23064
imp 23065 89
+ 398 491
+ 23067 1
= 23068 23062
imp 23069 89
all 23070
imp 23071 89
= 6249 23067
imp 23073 89
all 23074
imp 23075 89
+ 491 496
= 6321 23077
imp 23078 89
all 23079
imp 23080 89
+ 23077 1
= 23082 5
imp 23083 89
all 23084
imp 23085 89
imp 23086 6598
imp 23081 23087
= 6416 17
imp 23089 89
all 23090
imp 23091 89
imp 123 20394
imp 23092 23093
all 23094
+ 261 398
spec 140 1604 6063
spec 23095 23096 23097
spec 23088 23008 23098
= 1604 23096
imp 7890 6598
spec 125 1604 6063
spec 23101 23096 23102
imp 5138 20962
imp 23104 89
imp 23105 89
all 23106
imp 23107 89
imp 18136 7034
imp 487 7034
imp 15821 18155
all 23111
all 23112
imp 23113 20664
imp 23114 89
imp 23115 89
imp 393 23116
imp 23117 89
imp 23118 89
all 23119
imp 23120 89
imp 23121 89
all 23122
imp 23123 89
imp 23124 3450
imp 23125 89
imp 23126 89
all 23127
imp 23128 89
imp 23129 20945
imp 23130 89
imp 23131 89
imp 23110 23132
imp 23133 89
imp 23134 89
imp 23109 23135
imp 23136 89
imp 23137 89
all 23138
imp 23139 89
imp 18132 23140
imp 18204 17741
imp 23142 89
imp 23141 23143
imp 23144 89
imp 23145 89
imp 20716 23146
imp 23147 89
imp 23148 89
all 23149
imp 23150 89
imp 18311 7172
imp 487 7172
imp 20051 18330
all 23154
all 23155
imp 23156 20705
imp 23157 89
imp 23158 89
imp 393 23159
imp 23160 89
imp 23161 89
all 23162
imp 23163 89
imp 23164 89
all 23165
imp 23166 89
imp 23167 3450
imp 23168 89
imp 23169 89
all 23170
imp 23171 89
imp 23172 21156
imp 23173 89
imp 23174 89
imp 23153 23175
imp 23176 89
imp 23177 89
imp 23152 23178
imp 23179 89
imp 23180 89
all 23181
imp 23182 89
imp 18307 23183
imp 18377 7034
imp 23185 89
imp 23184 23186
imp 23187 89
imp 23188 89
imp 20921 23189
imp 23190 89
imp 23191 89
all 23192
imp 23193 89
imp 18396 3450
imp 23195 89
imp 23196 89
all 23197
imp 23198 89
imp 23199 21156
imp 23200 89
imp 23201 89
imp 3437 23202
imp 23203 89
imp 23204 89
imp 18382 23205
imp 23206 89
imp 23207 89
all 23208
imp 23209 89
imp 18307 23210
imp 23211 18418
imp 23212 89
imp 23213 89
imp 18961 23214
imp 23215 89
imp 23216 89
all 23217
imp 23218 89
= 1739 13503
imp 23219 23220
imp 23194 23221
imp 21132 21449
imp 23223 89
imp 23224 89
all 23225
imp 23226 89
imp 18562 3450
imp 23228 89
imp 23229 89
all 23230
imp 23231 89
imp 23232 21365
imp 23233 89
imp 23234 89
imp 3437 23235
imp 23236 89
imp 23237 89
imp 18548 23238
imp 23239 89
imp 23240 89
all 23241
imp 23242 89
imp 18478 23243
imp 23244 18584
imp 23245 89
imp 23246 89
imp 20798 23247
imp 23248 89
imp 23249 89
all 23250
imp 23251 89
+ 1 496
= 5 23253
imp 23252 23254
imp 23227 23255
all 23256
imp 7700 4555
= 7 6066
imp 23259 89
all 23260
imp 23261 89
= 11523 3137
imp 23263 89
imp 23262 23264
imp 23265 89
imp 23266 89
all 23267
imp 23268 89
imp 21262 23269
imp 23270 89
imp 23258 23271
imp 23272 89
+ 12170 1
= 23274 3100
imp 23275 89
imp 12510 23276
imp 23277 89
imp 23278 89
all 23279
imp 23280 89
imp 21460 23281
imp 23282 89
imp 21456 23283
imp 23284 89
imp 21342 21699
imp 23286 89
imp 23287 89
all 23288
imp 23289 89
imp 21548 1209
imp 1541 21565
all 23292
all 23293
imp 23294 1636
imp 23295 89
imp 23296 89
imp 393 23297
imp 23298 89
imp 23299 89
all 23300
imp 23301 89
imp 23302 89
all 23303
imp 23304 89
imp 23305 3450
imp 23306 89
imp 23307 89
all 23308
imp 23309 89
imp 23310 21597
imp 23311 89
imp 23312 89
imp 3437 23313
imp 23314 89
imp 23315 89
imp 23291 23316
imp 23317 89
imp 23318 89
all 23319
imp 23320 89
imp 21544 23321
imp 21610 487
imp 23323 89
imp 23322 23324
imp 23325 89
imp 23326 89
imp 1839 23327
imp 23328 89
imp 23329 89
all 23330
imp 23331 89
imp 23332 4462
imp 23290 23333
all 23334
all 23335
imp 23285 23336
imp 18132 23337
= 7 6421
imp 23339 89
all 23340
imp 23341 89
* 6326 5
+ 23343 1
= 23344 17
imp 23345 89
imp 23342 23346
imp 23347 89
imp 23348 89
all 23349
imp 23350 89
imp 21710 23351
imp 23352 89
imp 21706 23353
imp 23354 89
imp 3588 21952
imp 23356 89
imp 23357 89
all 23358
imp 23359 89
imp 21801 1209
imp 1541 21818
all 23362
all 23363
imp 23364 1636
imp 23365 89
imp 23366 89
imp 393 23367
imp 23368 89
imp 23369 89
all 23370
imp 23371 89
imp 23372 89
all 23373
imp 23374 89
imp 23375 3450
imp 23376 89
imp 23377 89
all 23378
imp 23379 89
imp 23380 21850
imp 23381 89
imp 23382 89
imp 3437 23383
imp 23384 89
imp 23385 89
imp 23361 23386
imp 23387 89
imp 23388 89
all 23389
imp 23390 89
imp 21797 23391
imp 21863 487
imp 23393 89
imp 23392 23394
imp 23395 89
imp 23396 89
imp 1839 23397
imp 23398 89
imp 23399 89
all 23400
imp 23401 89
imp 23402 4462
imp 23360 23403
all 23404
all 23405
imp 23355 23406
imp 18307 23407
all 23408
spec 4500 3100 6063
spec 23409 3108 23410
spec 23338 398 23411
mp 17959 23412 6063
mp 23273 23413 6063
spec 23257 1604 23414
spec 23222 261 23415
mp 23151 23416 6063
mp 23108 23417 6063
mp 23100 23103 23418
mp 23076 23099 23419
+ 5368 4550
+ 23421 1
= 23422 23062
imp 23423 89
all 23424
imp 23425 89
= 23068 23421
imp 23427 89
all 23428
imp 23429 89
+ 22826 3221
= 23082 23431
imp 23432 89
all 23433
imp 23434 89
+ 23431 1
= 23436 5
imp 23437 89
all 23438
imp 23439 89
imp 23440 23086
imp 23435 23441
+ 496 992
+ 23443 1
= 23444 17
imp 23445 89
all 23446
imp 23447 89
= 23444 5
imp 23449 89
all 23450
imp 23451 89
imp 123 23452
imp 23448 23453
all 23454
s 17596
+ 19 23456
spec 140 23096 6063
spec 23455 23457 23458
spec 23442 23008 23459
= 2713 4550
imp 23461 89
all 23462
imp 23463 89
= 2128 5368
imp 23465 89
all 23466
imp 23467 89
= 2713 22826
imp 23469 89
all 23470
imp 23471 89
+ 22826 5
= 23082 23473
imp 23474 89
all 23475
imp 23476 89
imp 11381 23477
imp 23472 23478
= 4773 22863
imp 23480 89
all 23481
imp 23482 89
+ 22310 1
+ 22863 5
= 23484 23485
imp 23486 89
all 23487
imp 23488 89
imp 123 23489
imp 23483 23490
all 23491
+ 17647 1
= 23493 150
imp 23494 89
all 23495
imp 23496 89
imp 123 23497
imp 9506 23498
all 23499
all 23500
spec 159 261 6063
spec 23501 19 23502
spec 23492 398 23503
spec 23479 23456 23504
imp 3588 21040
imp 23506 89
imp 23507 89
all 23508
imp 23509 89
imp 18136 2134
imp 1794 18155
all 23512
all 23513
imp 23514 3674
imp 23515 89
imp 23516 89
imp 393 23517
imp 23518 89
imp 23519 89
all 23520
imp 23521 89
imp 23522 89
all 23523
imp 23524 89
imp 23525 3450
imp 23526 89
imp 23527 89
all 23528
imp 23529 89
imp 23530 20945
imp 23531 89
imp 23532 89
imp 3694 23533
imp 23534 89
imp 23535 89
imp 23511 23536
imp 23537 89
imp 23538 89
all 23539
imp 23540 89
imp 18132 23541
imp 18204 489
imp 23543 89
imp 23542 23544
imp 23545 89
imp 23546 89
imp 3685 23547
imp 23548 89
imp 23549 89
all 23550
imp 23551 89
= 4773 3221
imp 23553 89
all 23554
imp 23555 89
imp 18961 21173
imp 23557 89
imp 23558 89
all 23559
imp 23560 89
imp 18311 2711
imp 1743 18330
all 23563
all 23564
imp 23565 5192
imp 23566 89
imp 23567 89
imp 393 23568
imp 23569 89
imp 23570 89
all 23571
imp 23572 89
imp 23573 89
all 23574
imp 23575 89
imp 23576 3450
imp 23577 89
imp 23578 89
all 23579
imp 23580 89
imp 23581 21156
imp 23582 89
imp 23583 89
imp 5160 23584
imp 23585 89
imp 23586 89
imp 23562 23587
imp 23588 89
imp 23589 89
all 23590
imp 23591 89
imp 18307 23592
imp 18377 2134
imp 23594 89
imp 23593 23595
imp 23596 89
imp 23597 89
imp 5255 23598
imp 23599 89
imp 23600 89
all 23601
imp 23602 89
imp 3685 21215
imp 23604 89
imp 23605 89
all 23606
imp 23607 89
= 8753 15980
imp 23609 89
all 23610
imp 23611 89
imp 23612 89
imp 15658 23613
imp 23614 89
imp 23615 89
imp 21276 23616
imp 23617 89
imp 23618 89
all 23619
imp 23620 89
imp 14098 23621
imp 18008 23622
imp 23623 89
imp 15640 23624
imp 23625 89
imp 23626 89
imp 21257 23627
imp 23628 89
= 2713 20882
imp 23630 89
all 23631
imp 23632 89
imp 23629 23633
imp 23608 23634
imp 23603 23635
imp 23561 23636
imp 23556 23637
= 6691 2827
imp 23639 89
all 23640
imp 23641 89
imp 18482 15913
imp 487 15913
imp 3104 18499
all 23645
all 23646
imp 23647 6158
imp 23648 89
imp 23649 89
imp 393 23650
imp 23651 89
imp 23652 89
all 23653
imp 23654 89
imp 23655 89
all 23656
imp 23657 89
imp 23658 3450
imp 23659 89
imp 23660 89
all 23661
imp 23662 89
imp 23663 21365
imp 23664 89
imp 23665 89
imp 23644 23666
imp 23667 89
imp 23668 89
imp 23643 23669
imp 23670 89
imp 23671 89
all 23672
imp 23673 89
imp 18478 23674
imp 18543 15758
imp 23676 89
imp 23675 23677
imp 23678 89
imp 23679 89
imp 20798 23680
imp 23681 89
imp 23682 89
all 23683
imp 23684 89
imp 18482 4555
imp 5108 18499
all 23687
all 23688
imp 23689 5127
imp 23690 89
imp 23691 89
imp 393 23692
imp 23693 89
imp 23694 89
all 23695
imp 23696 89
imp 23697 89
all 23698
imp 23699 89
imp 23700 3450
imp 23701 89
imp 23702 89
all 23703
imp 23704 89
imp 23705 21365
imp 23706 89
imp 23707 89
imp 20717 23708
imp 23709 89
imp 23710 89
imp 23686 23711
imp 23712 89
imp 23713 89
all 23714
imp 23715 89
imp 18478 23716
imp 18543 2711
imp 23718 89
imp 23717 23719
imp 23720 89
imp 23721 89
imp 5138 23722
imp 23723 89
imp 23724 89
all 23725
imp 23726 89
imp 5255 21449
imp 23728 89
imp 23729 89
all 23730
imp 23731 89
= 6212 11975
imp 23733 89
all 23734
imp 23735 89
imp 23736 89
imp 15781 23737
imp 23738 89
imp 23739 89
imp 21474 23740
imp 23741 89
imp 23742 89
all 23743
imp 23744 89
imp 15763 23745
imp 18181 23746
imp 23747 89
imp 15759 23748
imp 23749 89
imp 23750 89
imp 21455 23751
imp 23752 89
= 4773 21092
imp 23754 89
all 23755
imp 23756 89
imp 23753 23757
imp 23732 23758
imp 23727 23759
imp 23685 23760
imp 23642 23761
all 23762
= 5154 3396
imp 23764 89
all 23765
imp 23766 89
imp 21548 17739
imp 487 17739
imp 6281 21565
all 23770
all 23771
imp 23772 6301
imp 23773 89
imp 23774 89
imp 393 23775
imp 23776 89
imp 23777 89
all 23778
imp 23779 89
imp 23780 89
all 23781
imp 23782 89
imp 23783 3450
imp 23784 89
imp 23785 89
all 23786
imp 23787 89
imp 23788 21597
imp 23789 89
imp 23790 89
imp 23769 23791
imp 23792 89
imp 23793 89
imp 23768 23794
imp 23795 89
imp 23796 89
all 23797
imp 23798 89
imp 21544 23799
imp 21610 15913
imp 23801 89
imp 23800 23802
imp 23803 89
imp 23804 89
imp 21020 23805
imp 23806 89
imp 23807 89
all 23808
imp 23809 89
imp 18961 21657
imp 23811 89
imp 23812 89
all 23813
imp 23814 89
imp 5138 21699
imp 23816 89
imp 23817 89
all 23818
imp 23819 89
= 6580 10645
imp 23821 89
all 23822
imp 23823 89
imp 23824 89
imp 15936 23825
imp 23826 89
imp 23827 89
imp 21724 23828
imp 23829 89
imp 23830 89
all 23831
imp 23832 89
imp 15918 23833
imp 18355 23834
imp 23835 89
imp 15914 23836
imp 23837 89
imp 23838 89
imp 21705 23839
imp 23840 89
= 6691 5368
imp 23842 89
all 23843
imp 23844 89
imp 23841 23845
imp 23820 23846
imp 23815 23847
imp 23810 23848
imp 23767 23849
all 23850
all 23851
s 2818
= 6249 23853
imp 23854 89
all 23855
imp 23856 89
imp 21231 21868
imp 23858 89
imp 23859 89
all 23860
imp 23861 89
imp 20798 21910
imp 23863 89
imp 23864 89
all 23865
imp 23866 89
imp 18961 21952
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
imp 17739 206
= 8 2720
imp 23874 89
all 23875
imp 23876 89
= 10135 17801
imp 23878 89
all 23879
imp 23880 89
imp 23881 89
imp 23877 23882
imp 23883 89
imp 23884 89
imp 21973 23885
imp 23886 89
imp 23887 89
all 23888
imp 23889 89
imp 18642 23890
imp 18522 23891
imp 23892 89
imp 23873 23893
imp 23894 89
imp 23895 89
imp 21958 23896
imp 23897 89
imp 23898 5372
imp 23872 23899
imp 23867 23900
imp 23862 23901
imp 23857 23902
all 23903
all 23904
all 23905
+ 1604 261
s 23907
= 6321 23908
imp 23909 89
all 23910
imp 23911 89
imp 19437 22090
imp 23913 89
imp 23914 89
all 23915
imp 23916 89
imp 21020 22132
imp 23918 89
imp 23919 89
all 23920
imp 23921 89
= 8 3108
imp 23923 89
all 23924
imp 23925 89
= 8020 17967
imp 23927 89
all 23928
imp 23929 89
imp 23930 89
imp 23926 23931
imp 23932 89
imp 23933 89
imp 22194 23934
imp 23935 89
imp 23936 89
all 23937
imp 23938 89
imp 6551 23939
imp 21588 23940
imp 23941 89
imp 22877 23942
imp 23943 89
imp 23944 89
imp 22180 23945
imp 23946 89
imp 23947 5372
imp 22179 23948
imp 23922 23949
imp 23917 23950
imp 23912 23951
all 23952
all 23953
all 23954
all 23955
= 6416 3221
imp 23957 89
all 23958
imp 23959 89
= 59 9130
imp 23961 89
all 23962
imp 23963 89
= 1 9062
imp 459 23965
imp 23964 23966
all 23967
imp 23968 89
imp 22063 23969
imp 23970 89
= 10466 51
imp 23972 89
all 23973
imp 23974 89
imp 23975 2711
* 5 9792
s 23977
+ 23978 1
= 23979 404
imp 23980 89
all 23981
imp 23982 89
+ 409 23977
= 142 23984
imp 23985 89
all 23986
imp 23987 89
imp 23988 89
imp 23983 23989
imp 23990 89
imp 328 23991
imp 1743 23992
all 23993
all 23994
imp 23995 5192
imp 23996 89
imp 23997 89
imp 393 23998
imp 23999 89
imp 24000 89
all 24001
imp 24002 89
imp 24003 89
all 24004
imp 24005 89
imp 24006 3450
imp 24007 89
imp 24008 89
all 24009
imp 24010 89
= 378 9130
imp 24012 89
all 24013
imp 24014 89
* 9130 1
= 24016 5
imp 24017 89
all 24018
imp 24019 89
imp 24020 89
imp 2893 24021
imp 24015 24022
imp 24023 89
imp 24011 24024
imp 24025 89
imp 24026 89
imp 5160 24027
imp 24028 89
imp 24029 89
imp 23976 24030
imp 24031 89
imp 24032 89
all 24033
imp 24034 89
imp 23971 24035
imp 23971 89
imp 24037 2134
imp 24038 89
imp 24036 24039
imp 24040 89
imp 24041 89
imp 20675 24042
imp 24043 89
imp 24044 89
all 24045
imp 24046 89
imp 23975 2134
imp 1794 23992
all 24049
all 24050
imp 24051 3674
imp 24052 89
imp 24053 89
imp 393 24054
imp 24055 89
imp 24056 89
all 24057
imp 24058 89
imp 24059 89
all 24060
imp 24061 89
imp 24062 3450
imp 24063 89
imp 24064 89
all 24065
imp 24066 89
imp 24067 24024
imp 24068 89
imp 24069 89
imp 3694 24070
imp 24071 89
imp 24072 89
imp 24048 24073
imp 24074 89
imp 24075 89
all 24076
imp 24077 89
imp 23971 24078
imp 24037 489
imp 24080 89
imp 24079 24081
imp 24082 89
imp 24083 89
imp 5255 24084
imp 24085 89
imp 24086 89
all 24087
imp 24088 89
imp 23975 489
imp 2022 23992
all 24091
all 24092
imp 24093 2042
imp 24094 89
imp 24095 89
imp 393 24096
imp 24097 89
imp 24098 89
all 24099
imp 24100 89
imp 24101 89
all 24102
imp 24103 89
imp 24104 3450
imp 24105 89
imp 24106 89
all 24107
imp 24108 89
imp 24109 24024
imp 24110 89
imp 24111 89
imp 3597 24112
imp 24113 89
imp 24114 89
imp 24090 24115
imp 24116 89
imp 24117 89
all 24118
imp 24119 89
imp 23971 24120
imp 24037 1209
imp 24122 89
imp 24121 24123
imp 24124 89
imp 24125 89
imp 3685 24126
imp 24127 89
imp 24128 89
all 24129
imp 24130 89
imp 21801 206
imp 953 21818
all 24133
all 24134
imp 24135 1046
imp 24136 89
imp 24137 89
imp 393 24138
imp 24139 89
imp 24140 89
all 24141
imp 24142 89
imp 24143 89
all 24144
imp 24145 89
= 8051 18140
imp 24147 89
all 24148
imp 24149 89
imp 24150 89
imp 20546 24151
imp 24152 89
imp 24153 89
imp 24146 24154
imp 24155 89
imp 24156 89
all 24157
imp 24158 89
imp 20528 24159
imp 21841 24160
imp 24161 89
imp 22913 24162
imp 24163 89
imp 24164 89
imp 24132 24165
imp 24166 89
imp 24167 5372
imp 24131 24168
imp 24089 24169
imp 24047 24170
imp 23960 24171
all 24172
all 24173
all 24174
all 24175
all 24176
= 3088 3137
imp 24178 89
all 24179
imp 24180 89
= 7 3100
imp 24182 89
all 24183
imp 24184 89
= 59 9177
imp 24186 89
all 24187
imp 24188 89
= 1 9130
imp 459 24190
imp 24189 24191
all 24192
imp 24193 89
imp 24015 24194
imp 24195 89
+ 9177 1
= 24197 51
imp 24198 89
all 24199
imp 24200 89
imp 24201 2711
* 5 10022
s 24203
+ 24204 1
= 24205 404
imp 24206 89
all 24207
imp 24208 89
+ 409 24203
= 142 24210
imp 24211 89
all 24212
imp 24213 89
imp 24214 89
imp 24209 24215
imp 24216 89
imp 328 24217
imp 1743 24218
all 24219
all 24220
imp 24221 5192
imp 24222 89
imp 24223 89
imp 393 24224
imp 24225 89
imp 24226 89
all 24227
imp 24228 89
imp 24229 89
all 24230
imp 24231 89
imp 24232 3450
imp 24233 89
imp 24234 89
all 24235
imp 24236 89
= 378 9177
imp 24238 89
all 24239
imp 24240 89
* 9177 1
= 24242 5
imp 24243 89
all 24244
imp 24245 89
imp 24246 89
imp 2893 24247
imp 24241 24248
imp 24249 89
imp 24237 24250
imp 24251 89
imp 24252 89
imp 5160 24253
imp 24254 89
imp 24255 89
imp 24202 24256
imp 24257 89
imp 24258 89
all 24259
imp 24260 89
imp 24196 24261
imp 24196 89
imp 24263 2134
imp 24264 89
imp 24262 24265
imp 24266 89
imp 24267 89
imp 5138 24268
imp 24269 89
imp 24270 89
all 24271
imp 24272 89
imp 24201 2134
imp 1794 24218
all 24275
all 24276
imp 24277 3674
imp 24278 89
imp 24279 89
imp 393 24280
imp 24281 89
imp 24282 89
all 24283
imp 24284 89
imp 24285 89
all 24286
imp 24287 89
imp 24288 3450
imp 24289 89
imp 24290 89
all 24291
imp 24292 89
imp 24293 24250
imp 24294 89
imp 24295 89
imp 3694 24296
imp 24297 89
imp 24298 89
imp 24274 24299
imp 24300 89
imp 24301 89
all 24302
imp 24303 89
imp 24196 24304
imp 24263 489
imp 24306 89
imp 24305 24307
imp 24308 89
imp 24309 89
imp 5255 24310
imp 24311 89
imp 24312 89
all 24313
imp 24314 89
imp 24201 489
imp 2022 24218
all 24317
all 24318
imp 24319 2042
imp 24320 89
imp 24321 89
imp 393 24322
imp 24323 89
imp 24324 89
all 24325
imp 24326 89
imp 24327 89
all 24328
imp 24329 89
imp 24330 3450
imp 24331 89
imp 24332 89
all 24333
imp 24334 89
imp 24335 24250
imp 24336 89
imp 24337 89
imp 3597 24338
imp 24339 89
imp 24340 89
imp 24316 24341
imp 24342 89
imp 24343 89
all 24344
imp 24345 89
imp 24196 24346
imp 24263 1209
imp 24348 89
imp 24347 24349
imp 24350 89
imp 24351 89
imp 3685 24352
imp 24353 89
imp 24354 89
all 24355
imp 24356 89
imp 22023 206
imp 953 22040
all 24359
all 24360
imp 24361 1046
imp 24362 89
imp 24363 89
imp 393 24364
imp 24365 89
imp 24366 89
all 24367
imp 24368 89
imp 24369 89
all 24370
imp 24371 89
= 4853 18315
imp 24373 89
all 24374
imp 24375 89
imp 24376 89
imp 4852 24377
imp 24378 89
imp 24379 89
imp 24372 24380
imp 24381 89
imp 24382 89
all 24383
imp 24384 89
imp 4548 24385
imp 22063 24386
imp 24387 89
imp 4588 24388
imp 24389 89
imp 24390 89
imp 24358 24391
imp 24392 89
imp 24393 5372
imp 24357 24394
imp 24315 24395
imp 24273 24396
imp 5104 24397
all 24398
all 24399
all 24400
all 24401
all 24402
all 24403
imp 24185 24404
spec 24405 398 6063
all 23264
imp 24407 89
= 3088 11518
imp 24409 89
all 24410
imp 24411 89
* 6066 496
= 4853 24413
imp 24414 89
all 24415
imp 24416 89
+ 24413 1
= 24418 5
imp 24419 89
all 24420
imp 24421 89
imp 24422 13320
imp 24417 24423
= 8753 17
imp 24425 89
all 24426
imp 24427 89
imp 123 16187
imp 24428 24429
all 24430
spec 140 1058 6063
spec 24431 11360 24432
spec 24424 3108 24433
+ 7135 1
= 24435 11518
imp 24436 89
all 24437
imp 24438 89
= 3088 7135
imp 24440 89
all 24441
imp 24442 89
= 4853 7158
imp 24444 89
all 24445
imp 24446 89
+ 7158 1
= 24448 5
imp 24449 89
all 24450
imp 24451 89
imp 24452 13320
imp 24447 24453
spec 24431 7896 24432
spec 24454 11360 24455
= 1058 7896
imp 13501 13320
spec 125 1058 6063
spec 24458 7896 24459
= 1 7135
= 7135 1
= 7135 208
spec 56 398 6063
refl 7896
law 24465
subst 24463 7895 398 24464 24466
subst 24462 1058 13502 13525 24467
subst 24462 13502 13475 13506 24468
subst 24461 7896 13475 24469 24466
subst 13501 13475 7896 24470 13526
mp 24457 24460 24471
mp 24443 24456 24472
= 11523 11518
imp 24474 89
all 24475
imp 24476 89
= 24448 24413
imp 24478 89
all 24479
imp 24480 89
imp 24422 24452
imp 24481 24482
+ 7413 1
= 24484 17
imp 24485 89
all 24486
imp 24487 89
= 24484 5
imp 24489 89
all 24490
imp 24491 89
imp 123 24492
imp 24488 24493
all 24494
spec 140 7896 6063
spec 24495 11360 24496
spec 24483 11360 24497
= 2713 491
imp 24499 89
all 24500
imp 24501 89
= 24448 12170
imp 24503 89
all 24504
imp 24505 89
imp 11381 24506
imp 14098 24507
imp 18008 24508
= 7740 23343
imp 24510 89
all 24511
imp 24512 89
imp 123 24513
imp 655 24514
imp 18181 24515
all 24516
= 7740 163
imp 24518 89
all 24519
imp 24520 89
imp 123 24521
imp 655 24522
imp 553 24523
all 24524
all 24525
spec 1327 51 6063
spec 24526 3100 24527
spec 24517 398 24528
spec 24509 398 24529
mp 17839 6063 6063
intro 24531
intro 24532
mp 17958 6063 24533
intro 24534
dne 24535
mp 17839 24530 24536
= 0 398
imp 24538 89
= 2 491
imp 24540 89
all 24541
imp 24542 89
spec 16235 398 16236
spec 112 398 6063
mp 24543 24544 24545
subst 206 0 398 6063 16241
mp 4555 6063 24547
intro 24548
mp 24539 24546 24549
mp 4548 24537 24550
spec 107 398 6063
mp 24502 24551 24552
mp 24439 24498 24553
= 11360 11360
= 11518 1
imp 24556 24422
spec 125 11360 6063
spec 24557 11360 24558
refl 11360
law 24560
mp 24555 24559 24561
mp 24477 24554 24562
mp 24439 24473 24563
mp 24412 24434 24564
all 23276
imp 24566 89
imp 23285 24567
= 2263 5999
imp 24569 89
imp 785 24570
imp 24571 89
imp 24572 89
all 24573
imp 24574 89
imp 655 24575
imp 24576 89
imp 1153 24577
imp 24578 89
all 24570
imp 24580 89
imp 24579 24581
all 24582
spec 4506 3108 6063
spec 24583 3100 24584
spec 24568 398 24585
mp 23273 24586 6063
mp 24408 24565 24587
mp 24181 6063 24588
intro 24589
refl 398
law 24591
subst 2704 398 0 6063 24592
= 9044 3137
imp 24594 89
all 24595
imp 24596 89
= 9116 5
imp 24598 89
all 24599
imp 24600 89
imp 24601 659
imp 21460 24602
spec 14126 3100 14127
spec 24603 3108 24604
spec 14123 3100 14128
imp 112 250
spec 190 0 6063
spec 24607 51 24608
mp 7032 24609 16323
mp 6555 24606 24610
mp 17839 24611 24536
mp 21262 24605 24612
mp 24597 24613 6063
subst 24185 0 398 24593 24614
mp 24181 6063 24615
intro 24616
mp 17031 24590 24617
intro 24618
dne 24619
mp 24181 24406 24620
spec 24177 142 24621
spec 23956 127 24622
spec 23906 261 24623
spec 23852 17 24624
spec 23763 5 24625
spec 23638 1 24626
imp 7700 489
* 5999 142
+ 24629 1
= 24630 2720
imp 24631 89
imp 23262 24632
imp 24633 89
imp 24634 89
all 24635
imp 24636 89
imp 21262 24637
imp 24638 89
imp 24628 24639
imp 24640 89
imp 7700 2134
+ 9542 1
= 24643 3108
imp 24644 89
imp 23262 24645
imp 24646 89
imp 24647 89
all 24648
imp 24649 89
imp 21262 24650
imp 24651 89
imp 24642 24652
imp 24653 89
+ 3108 2720
s 24655
= 7363 24656
imp 24657 89
all 24658
imp 24659 89
s 3234
= 8269 24661
imp 24662 89
all 24663
imp 24664 89
imp 8759 2711
* 6066 398
+ 24667 1
= 24668 3137
imp 24669 89
imp 12510 24670
imp 24671 89
imp 24672 89
all 24673
imp 24674 89
imp 21460 24675
imp 24676 89
imp 24666 24677
imp 24678 89
imp 8759 2134
* 6066 261
+ 24681 1
= 24682 3108
imp 24683 89
imp 12510 24684
imp 24685 89
imp 24686 89
all 24687
imp 24688 89
imp 21460 24689
imp 24690 89
imp 24680 24691
imp 24692 89
= 8 3221
imp 24694 89
all 24695
imp 24696 89
imp 23285 24697
imp 24693 24698
imp 24679 24699
imp 24665 24700
imp 21460 24701
+ 3100 3137
s 24703
= 9044 24704
imp 24705 89
all 24706
imp 24707 89
imp 8909 4555
* 6326 491
+ 24710 1
= 24711 3100
imp 24712 89
imp 23342 24713
imp 24714 89
imp 24715 89
all 24716
imp 24717 89
imp 21710 24718
imp 24719 89
imp 24709 24720
imp 24721 89
* 6326 17
+ 24723 1
= 24724 3137
imp 24725 89
imp 23342 24726
imp 24727 89
imp 24728 89
all 24729
imp 24730 89
imp 21710 24731
imp 24732 89
imp 12634 24733
imp 24734 89
= 23344 5999
imp 24736 89
imp 23342 24737
imp 24738 89
imp 24739 89
all 24740
imp 24741 89
imp 21710 24742
imp 24743 89
imp 21706 24744
imp 24745 89
+ 491 17
s 24747
= 8 24748
imp 24749 89
all 24750
imp 24751 89
imp 24746 24752
imp 24735 24753
imp 24722 24754
imp 24708 24755
imp 21710 24756
all 24757
+ 5999 3100
s 24759
= 9116 24760
imp 24761 89
all 24762
imp 24763 89
= 7 6490
imp 24765 89
all 24766
imp 24767 89
* 6421 127
+ 24769 1
= 24770 5999
imp 24771 89
imp 24768 24772
imp 24773 89
imp 24774 89
all 24775
imp 24776 89
imp 11786 24777
imp 24778 89
imp 11796 24779
imp 24780 89
imp 9912 487
* 6421 17
+ 24783 1
= 24784 3100
imp 24785 89
imp 24768 24786
imp 24787 89
imp 24788 89
all 24789
imp 24790 89
imp 11786 24791
imp 24792 89
imp 24782 24793
imp 24794 89
* 6421 5
+ 24796 1
= 24797 6066
imp 24798 89
imp 24768 24799
imp 24800 89
imp 24801 89
all 24802
imp 24803 89
imp 11786 24804
imp 24805 89
imp 21959 24806
imp 24807 89
imp 24808 4606
imp 24795 24809
imp 24781 24810
imp 24764 24811
imp 11786 24812
all 24813
all 24814
+ 6066 142
s 24816
= 11611 24817
imp 24818 89
all 24819
imp 24820 89
= 7 7509
imp 24822 89
all 24823
imp 24824 89
* 6490 127
+ 24826 1
= 24827 6066
imp 24828 89
imp 24825 24829
imp 24830 89
imp 24831 89
all 24832
imp 24833 89
imp 9773 24834
imp 24835 89
imp 10142 24836
imp 24837 89
imp 10141 487
* 6490 17
+ 24840 1
= 24841 142
imp 24842 89
imp 24825 24843
imp 24844 89
imp 24845 89
all 24846
imp 24847 89
imp 9773 24848
imp 24849 89
imp 24839 24850
imp 24851 89
imp 10141 206
* 6490 5
+ 24854 1
= 24855 6326
imp 24856 89
imp 24825 24857
imp 24858 89
imp 24859 89
all 24860
imp 24861 89
imp 9773 24862
imp 24863 89
imp 24853 24864
imp 24865 89
imp 24866 4606
imp 24852 24867
imp 24838 24868
imp 24821 24869
imp 9773 24870
all 24871
all 24872
all 24873
= 9537 4550
imp 24875 89
all 24876
imp 24877 89
= 6490 0
imp 24879 1209
= 7 8990
imp 24881 89
all 24882
imp 24883 89
* 7509 127
+ 24885 1
= 24886 261
imp 24887 89
imp 24884 24888
imp 24889 89
imp 24890 89
all 24891
imp 24892 89
imp 9777 24893
imp 24894 89
imp 24880 24895
imp 24896 89
imp 24879 487
* 7509 17
+ 24899 1
= 24900 142
imp 24901 89
imp 24884 24902
imp 24903 89
imp 24904 89
all 24905
imp 24906 89
imp 9777 24907
imp 24908 89
imp 24898 24909
imp 24910 89
imp 24879 206
* 7509 5
+ 24913 1
= 24914 6421
imp 24915 89
imp 24884 24916
imp 24917 89
imp 24918 89
all 24919
imp 24920 89
imp 9777 24921
imp 24922 89
imp 24912 24923
imp 24924 89
imp 24925 4606
imp 24911 24926
imp 24897 24927
imp 24878 24928
imp 9777 24929
all 24930
all 24931
all 24932
all 24933
= 7509 0
imp 24935 1209
= 7 9062
imp 24937 89
all 24938
imp 24939 89
* 8990 127
+ 24941 1
= 24942 261
imp 24943 89
imp 24940 24944
imp 24945 89
imp 24946 89
all 24947
imp 24948 89
imp 10007 24949
imp 24950 89
imp 24936 24951
imp 24952 89
imp 24935 487
* 8990 17
+ 24955 1
= 24956 142
imp 24957 89
imp 24940 24958
imp 24959 89
imp 24960 89
all 24961
imp 24962 89
imp 10007 24963
imp 24964 89
imp 24954 24965
imp 24966 89
imp 24935 206
* 8990 5
+ 24969 1
= 24970 398
imp 24971 89
imp 24940 24972
imp 24973 89
imp 24974 89
all 24975
imp 24976 89
imp 10007 24977
imp 24978 89
imp 24968 24979
imp 24980 89
imp 24981 4606
imp 24967 24982
imp 24953 24983
imp 4554 24984
imp 10007 24985
all 24986
all 24987
all 24988
all 24989
all 24990
spec 4617 3100 6063
spec 24991 3108 24992
spec 24934 2720 24993
spec 24874 1739 24994
spec 24815 142 24995
spec 24758 127 24996
spec 24702 398 24997
mp 21262 24998 24612
mp 24660 24999 6063
mp 24654 25000 6063
mp 24641 25001 6063
mp 23273 25002 6063
mp 23464 24627 25003
mp 23108 25004 6063
mp 23552 25005 6063
mp 23510 25006 6063
mp 23033 25007 6063
mp 23468 23505 25008
mp 23464 25009 25003
mp 23430 23460 25010
= 23457 23008
= 23421 1
imp 25013 23440
spec 125 23457 6063
spec 25014 23008 25015
+ 22314 496
= 23421 25017
+ 17 142
imp 18136 17741
imp 487 17741
imp 6374 18155
all 25022
all 25023
imp 25024 6394
imp 25025 89
imp 25026 89
imp 393 25027
imp 25028 89
imp 25029 89
all 25030
imp 25031 89
imp 25032 89
all 25033
imp 25034 89
imp 25035 3450
imp 25036 89
imp 25037 89
all 25038
imp 25039 89
imp 25040 20945
imp 25041 89
imp 25042 89
imp 25021 25043
imp 25044 89
imp 25045 89
imp 25020 25046
imp 25047 89
imp 25048 89
all 25049
imp 25050 89
imp 18132 25051
imp 18204 17739
imp 25053 89
imp 25052 25054
imp 25055 89
imp 25056 89
imp 20675 25057
imp 25058 89
imp 25059 89
all 25060
imp 25061 89
imp 18311 7034
imp 15821 18330
all 25064
all 25065
imp 25066 20664
imp 25067 89
imp 25068 89
imp 393 25069
imp 25070 89
imp 25071 89
all 25072
imp 25073 89
imp 25074 89
all 25075
imp 25076 89
imp 25077 3450
imp 25078 89
imp 25079 89
all 25080
imp 25081 89
imp 25082 21156
imp 25083 89
imp 25084 89
imp 23110 25085
imp 25086 89
imp 25087 89
imp 25063 25088
imp 25089 89
imp 25090 89
all 25091
imp 25092 89
imp 18307 25093
imp 18377 17741
imp 25095 89
imp 25094 25096
imp 25097 89
imp 25098 89
imp 20716 25099
imp 25100 89
imp 25101 89
all 25102
imp 25103 89
imp 5255 23214
imp 25105 89
imp 25106 89
all 25107
imp 25108 89
+ 1 261
= 1604 25110
imp 25109 25111
imp 25104 25112
imp 20921 21449
imp 25114 89
imp 25115 89
all 25116
imp 25117 89
imp 5138 23247
imp 25119 89
imp 25120 89
all 25121
imp 25122 89
+ 1 398
= 5 25124
imp 25123 25125
imp 25118 25126
all 25127
= 23274 3137
imp 25129 89
imp 12510 25130
imp 25131 89
imp 25132 89
all 25133
imp 25134 89
imp 21460 25135
imp 25136 89
imp 21456 25137
imp 25138 89
imp 21132 21699
imp 25140 89
imp 25141 89
all 25142
imp 25143 89
imp 25144 23333
all 25145
all 25146
imp 25139 25147
imp 18132 25148
spec 23409 2720 23410
spec 25149 142 25150
mp 17959 25151 6063
mp 24654 25152 6063
spec 25128 992 25153
spec 25113 17 25154
mp 25062 25155 6063
mp 23552 25156 6063
refl 992
law 25158
subst 15172 992 25019 25157 25159
+ 127 261
+ 25161 1
+ 25162 496
= 23421 25163
imp 18136 17739
imp 6281 18155
all 25166
all 25167
imp 25168 6301
imp 25169 89
imp 25170 89
imp 393 25171
imp 25172 89
imp 25173 89
all 25174
imp 25175 89
imp 25176 89
all 25177
imp 25178 89
imp 25179 3450
imp 25180 89
imp 25181 89
all 25182
imp 25183 89
imp 25184 20945
imp 25185 89
imp 25186 89
imp 23769 25187
imp 25188 89
imp 25189 89
imp 25165 25190
imp 25191 89
imp 25192 89
all 25193
imp 25194 89
imp 18132 25195
imp 18204 15913
imp 25197 89
imp 25196 25198
imp 25199 89
imp 25200 89
imp 19437 25201
imp 25202 89
imp 25203 89
all 25204
imp 25205 89
imp 18311 17741
imp 6374 18330
all 25208
all 25209
imp 25210 6394
imp 25211 89
imp 25212 89
imp 393 25213
imp 25214 89
imp 25215 89
all 25216
imp 25217 89
imp 25218 89
all 25219
imp 25220 89
imp 25221 3450
imp 25222 89
imp 25223 89
all 25224
imp 25225 89
imp 25226 21156
imp 25227 89
imp 25228 89
imp 25021 25229
imp 25230 89
imp 25231 89
imp 25207 25232
imp 25233 89
imp 25234 89
all 25235
imp 25236 89
imp 18307 25237
imp 18377 17739
imp 25239 89
imp 25238 25240
imp 25241 89
imp 25242 89
imp 20675 25243
imp 25244 89
imp 25245 89
all 25246
imp 25247 89
imp 3685 23214
imp 25249 89
imp 25250 89
all 25251
imp 25252 89
+ 1 142
= 992 25254
imp 25253 25255
imp 25248 25256
imp 20716 21449
imp 25258 89
imp 25259 89
all 25260
imp 25261 89
imp 5255 23247
imp 25263 89
imp 25264 89
all 25265
imp 25266 89
= 5 25110
imp 25267 25268
imp 25262 25269
all 25270
= 23274 3108
imp 25272 89
imp 12510 25273
imp 25274 89
imp 25275 89
all 25276
imp 25277 89
imp 21460 25278
imp 25279 89
imp 21456 25280
imp 25281 89
imp 20921 21699
imp 25283 89
imp 25284 89
all 25285
imp 25286 89
imp 25287 23333
all 25288
all 25289
imp 25282 25290
imp 18132 25291
spec 23409 1739 23410
spec 25292 127 25293
mp 17959 25294 6063
mp 24641 25295 6063
spec 25271 496 25296
spec 25257 5 25297
mp 25206 25298 6063
mp 23510 25299 6063
refl 496
law 25301
subst 5147 496 17632 25300 25302
+ 25161 25019
+ 25304 1
= 23421 25305
imp 17798 15639
imp 7172 15639
imp 3274 17816
all 25309
all 25310
imp 25311 9163
imp 25312 89
imp 25313 89
imp 393 25314
imp 25315 89
imp 25316 89
all 25317
imp 25318 89
imp 25319 89
all 25320
imp 25321 89
= 18850 15284
imp 25323 89
all 25324
imp 25325 89
imp 25326 89
imp 8277 25327
imp 25328 89
imp 25329 89
imp 25322 25330
imp 25331 89
imp 25332 89
all 25333
imp 25334 89
imp 20846 25335
imp 17839 25336
imp 25337 89
imp 25308 25338
imp 25339 89
imp 25340 89
imp 25307 25341
imp 25342 89
= 9116 3100
imp 25344 89
all 25345
imp 25346 89
imp 8759 15639
= 24418 3100
imp 25349 89
imp 12510 25350
imp 25351 89
imp 25352 89
all 25353
imp 25354 89
imp 21460 25355
imp 25356 89
imp 25348 25357
imp 25358 89
imp 17963 15758
imp 7248 15758
imp 3141 17982
all 25362
all 25363
imp 25364 6032
imp 25365 89
imp 25366 89
imp 393 25367
imp 25368 89
imp 25369 89
all 25370
imp 25371 89
imp 25372 89
all 25373
imp 25374 89
= 11300 15980
imp 25376 89
all 25377
imp 25378 89
imp 25379 89
imp 21069 25380
imp 25381 89
imp 25382 89
imp 25375 25383
imp 25384 89
imp 25385 89
all 25386
imp 25387 89
imp 21051 25388
imp 18008 25389
imp 25390 89
imp 25361 25391
imp 25392 89
imp 25393 89
imp 25360 25394
imp 25395 89
= 496 4244
imp 23629 25397
imp 25396 25398
imp 25359 25399
imp 25347 25400
imp 18008 25401
= 11611 5999
imp 25403 89
all 25404
imp 25405 89
imp 8909 15758
* 6326 992
+ 25408 1
= 25409 5999
imp 25410 89
imp 23342 25411
imp 25412 89
imp 25413 89
all 25414
imp 25415 89
imp 21710 25416
imp 25417 89
imp 25407 25418
imp 25419 89
= 12206 11975
imp 25421 89
all 25422
imp 25423 89
imp 25424 89
imp 21280 25425
imp 25426 89
imp 25427 89
imp 18263 25428
imp 25429 89
imp 25430 89
all 25431
imp 25432 89
imp 21262 25433
imp 18181 25434
imp 25435 89
imp 7701 25436
imp 25437 89
imp 25438 89
imp 18248 25439
imp 25440 89
imp 23753 4245
imp 25441 25442
imp 25420 25443
imp 25406 25444
imp 18181 25445
all 25446
= 9537 6066
imp 25448 89
all 25449
imp 25450 89
= 24770 6066
imp 25452 89
imp 24768 25453
imp 25454 89
imp 25455 89
all 25456
imp 25457 89
imp 11786 25458
imp 25459 89
imp 11796 25460
imp 25461 89
= 13076 10645
imp 25463 89
all 25464
imp 25465 89
imp 25466 89
imp 12499 25467
imp 25468 89
imp 25469 89
imp 18435 25470
imp 25471 89
imp 25472 89
all 25473
imp 25474 89
imp 21460 25475
imp 18355 25476
imp 25477 89
imp 12597 25478
imp 25479 89
imp 25480 89
imp 18421 25481
imp 25482 89
= 260 10645
imp 25484 89
all 25485
imp 25486 89
imp 25487 89
imp 734 25488
imp 25489 89
imp 25490 89
imp 21724 25491
imp 25492 89
imp 25493 89
all 25494
imp 25495 89
imp 840 25496
imp 18355 25497
imp 25498 89
imp 4470 25499
imp 25500 89
imp 25501 89
imp 21705 25502
imp 25503 89
imp 25504 4245
imp 25483 25505
imp 25462 25506
imp 25451 25507
imp 18355 25508
all 25509
all 25510
= 9659 142
imp 25512 89
all 25513
imp 25514 89
= 24827 142
imp 25516 89
imp 24825 25517
imp 25518 89
imp 25519 89
all 25520
imp 25521 89
imp 9773 25522
imp 25523 89
imp 10142 25524
imp 25525 89
= 1652 17801
imp 25527 89
all 25528
imp 25529 89
imp 25530 89
imp 1651 25531
imp 25532 89
imp 25533 89
imp 18601 25534
imp 25535 89
imp 25536 89
all 25537
imp 25538 89
imp 730 25539
imp 18522 25540
imp 25541 89
imp 490 25542
imp 25543 89
imp 25544 89
imp 18587 25545
imp 25546 89
= 260 17801
imp 25548 89
all 25549
imp 25550 89
imp 25551 89
imp 734 25552
imp 25553 89
imp 25554 89
imp 21973 25555
imp 25556 89
imp 25557 89
all 25558
imp 25559 89
imp 840 25560
imp 18522 25561
imp 25562 89
imp 4470 25563
imp 25564 89
imp 25565 89
imp 21958 25566
imp 25567 89
imp 25568 4245
imp 25547 25569
imp 25526 25570
imp 25515 25571
imp 18522 25572
all 25573
all 25574
all 25575
spec 5043 3100 6063
spec 25576 3108 25577
spec 25511 398 25578
spec 25447 491 25579
spec 25402 1 25580
mp 17839 25581 24536
mp 24597 25582 6063
mp 23273 25583 6063
mp 25343 25584 6063
mp 23033 25585 6063
refl 491
law 25587
subst 14478 491 4244 25586 25588
+ 127 142
+ 17 25590
+ 5 25591
+ 1 25592
+ 51 25593
+ 25019 17632
+ 25595 4244
+ 5 51
+ 25304 25597
= 1 25598
= 25598 1
+ 25592 246
+ 142 261
+ 127 25602
+ 17 25603
+ 25604 10742
= 25605 1
+ 1 25591
+ 51 25607
+ 5 25608
+ 5 25603
+ 51 25610
+ 17 25611
= 25612 1
+ 5 25607
+ 51 25614
+ 17 25610
+ 51 25616
= 25617 246
+ 5 128
= 17685 25619
all 25620
spec 34 5 6063
spec 25621 1 25622
spec 32 25591 25623
refl 25615
law 25625
subst 25618 25614 25593 25624 25626
+ 17 246
+ 51 25
= 25628 25629
spec 25621 51 25622
spec 25630 25607 25631
subst 25613 25615 25594 25627 25632
+ 25591 246
+ 5 25634
+ 25603 10742
+ 17 25636
= 25637 25
= 25636 1
+ 1 25590
+ 51 25640
+ 17 25641
+ 5 25602
+ 51 25643
+ 127 25644
= 25645 1
+ 17 25640
+ 51 25647
+ 127 25643
+ 51 25649
= 25650 246
+ 142 8
+ 5 143
= 25652 25653
all 25654
spec 34 17 6063
spec 25655 1 25656
spec 25620 25590 25657
refl 25648
law 25659
subst 25651 25647 25607 25658 25660
+ 127 246
+ 51 128
= 25662 25663
spec 25655 51 25656
spec 25664 25640 25665
subst 25646 25648 25608 25661 25666
+ 25590 246
+ 17 25668
+ 25602 10742
+ 127 25670
= 25671 128
= 25670 1
+ 51 25254
+ 127 25674
+ 5 261
+ 51 25676
+ 142 25677
= 25678 1
+ 127 25254
+ 51 25680
+ 142 25676
+ 51 25682
= 25683 246
+ 261 8
+ 5 1597
= 25685 25686
all 25687
spec 34 127 6063
spec 25688 1 25689
spec 25654 142 25690
refl 25681
law 25692
subst 25684 25680 25640 25691 25693
+ 142 246
+ 51 143
= 25695 25696
spec 25688 51 25689
spec 25697 25254 25698
subst 25679 25681 25641 25694 25699
+ 127 25695
+ 261 10742
+ 142 25702
= 25703 143
= 25702 1
+ 51 822
= 25706 246
= 1597 25110
spec 15 142 6063
spec 25708 1 25709
refl 25696
law 25711
subst 25707 143 25254 25710 25712
+ 261 246
+ 51 1597
= 25714 25715
+ 398 8
+ 5 2128
= 25717 25718
all 25719
spec 34 142 6063
spec 25720 51 25721
spec 25716 1 25722
subst 25705 25696 25674 25713 25723
refl 25701
law 25725
subst 25704 25695 25674 25724 25726
+ 25602 1
+ 142 1597
= 25728 25729
+ 822 1
= 25731 25685
all 25732
spec 23 127 6063
spec 25733 142 25734
spec 25730 246 25735
subst 25673 25701 25675 25727 25736
subst 25673 25675 25641 25700 25737
refl 25669
law 25739
subst 25672 25668 25641 25738 25740
+ 25603 1
+ 127 25728
= 25742 25743
+ 142 5
+ 25745 1
= 25746 25652
all 25747
spec 23 17 6063
spec 25748 25590 25749
spec 25744 246 25750
subst 25639 25669 25642 25741 25751
subst 25639 25642 25608 25667 25752
refl 25635
law 25754
subst 25638 25634 25608 25753 25755
+ 25604 1
+ 17 25742
= 25757 25758
spec 17687 25591 17688
spec 25759 246 25760
subst 25606 25635 25609 25756 25761
subst 25606 25609 25594 25633 25762
+ 25592 4244
+ 25604 25597
= 25765 25757
spec 15 1 6063
spec 14 51 25767
refl 25764
law 25769
subst 25766 4244 246 25768 25770
+ 1 25597
= 25598 25772
= 25304 1
+ 5 25590
+ 17 25775
+ 127 25
= 25777 22340
spec 25655 5 25656
spec 25778 25590 25779
+ 142 17632
+ 17 25781
+ 261 25019
+ 127 25783
= 25784 128
= 25783 1
+ 5 17596
+ 17 4549
= 25788 25
spec 25708 127 25709
refl 25787
law 25791
subst 25789 17596 25590 25790 25792
+ 261 25
+ 17 1597
= 25794 25795
spec 25720 5 25721
spec 25796 127 25797
subst 25786 25787 25775 25793 25798
refl 25782
law 25800
subst 25785 25781 25775 25799 25801
+ 127 1597
= 25162 25803
spec 25748 142 25749
spec 25804 17632 25805
subst 25774 25782 25776 25802 25806
subst 25774 25776 25592 25780 25807
refl 25596
law 25809
subst 25773 25595 25592 25808 25810
subst 25600 25764 25601 25771 25811
subst 25600 25601 25594 25763 25812
subst 25599 25596 25594 25813 25810
+ 1 17642
+ 51 25590
+ 25815 25816
+ 5 17644
+ 51 25602
+ 25818 25819
= 25820 1
+ 51 25592
+ 1 25822
+ 5 246
+ 51 8
= 25824 25825
spec 34 1 6063
spec 33 51 25827
spec 25826 25592 25828
+ 17642 25816
+ 1 25830
+ 17644 25819
+ 5 25832
= 25833 8
= 25832 1
+ 51 25591
+ 5 25836
spec 25630 25591 25631
+ 17 25816
+ 5 25839
+ 127 25819
+ 17 25841
= 25842 25
spec 25664 25590 25665
refl 25840
law 25845
subst 25843 25839 25836 25844 25846
spec 22341 25816 22342
subst 25835 25840 25837 25847 25848
subst 25835 25837 25822 25838 25849
refl 25831
law 25851
subst 25834 25830 25822 25850 25852
+ 25818 1
+ 5 22339
= 25854 25855
spec 23 1 6063
spec 22 17642 25857
spec 25856 25816 25858
subst 25821 25831 25823 25853 25859
subst 25821 25823 25594 25829 25860
+ 25815 23456
+ 25818 4550
= 25863 25854
= 4550 1
+ 25590 51
+ 25602 51
= 25867 1
+ 51 142
+ 127 25869
spec 25697 142 25698
+ 142 51
+ 127 25872
+ 261 51
+ 142 25874
= 25875 143
spec 25708 51 25709
refl 25873
law 25878
subst 25876 25872 25869 25877 25879
spec 25730 51 25735
subst 25868 25873 25870 25880 25881
subst 25868 25870 25816 25871 25882
s 25590
= 1 25867
+ 25590 0
s 25886
+ 25602 0
s 25888
= 25889 208
add0 25590
law 25891
refl 25887
law 25893
subst 25890 25886 25590 25892 25894
addS 25590 0
law 25896
subst 25868 25887 25884 25895 25897
refl 25866
law 25899
subst 25885 25866 25884 25898 25900
= 4550 208
refl 23456
law 25903
subst 25902 17596 25590 25790 25904
subst 25865 25884 25866 25901 25905
subst 25865 25866 25816 25883 25906
refl 25862
law 25908
subst 25864 23456 25816 25907 25909
+ 1 4550
= 23421 25911
= 5368 1
+ 17642 1
+ 17644 5
= 25915 1
+ 5 42
spec 32 17 25623
+ 17 150
= 25919 25
spec 17670 1 17671
refl 31
law 25922
subst 25920 25 42 25921 25923
spec 22341 1 22342
subst 25916 31 25917 25924 25925
subst 25916 25917 25815 25918 25926
= 5368 13
refl 19
law 25929
subst 25928 18 17642 17672 25930
subst 25913 25914 25815 25927 25931
refl 23457
law 25933
subst 25912 19 25815 25932 25934
subst 25013 25862 25817 25910 25935
subst 25013 25817 25594 25861 25936
subst 25013 25594 25596 25814 25937
subst 25306 4244 491 25589 25938
subst 25164 17632 496 25303 25939
subst 25018 25019 992 25160 25940
mp 25012 25016 25941
mp 23426 25011 25942
mp 23072 23420 25943
mp 23066 6063 25944
intro 25945
gen 25946
mp 23035 23061 25947
intro 25948
dne 25949
mp 23012 6063 25950
intro 25951
gen 25952
mp 23006 23007 25953
intro 25954
dne 25955
mp 22979 6063 25956
intro 25957
gen 25958
mp 22964 22974 25959
intro 25960
dne 25961
mp 22937 6063 25962
intro 25963
gen 25964
mp 22931 22932 25965
intro 25966
dne 25967
mp 22912 6063 25968
intro 25969
gen 25970
mp 22891 22907 25971
intro 25972
dne 25973
intro 25974
= 6212 5
imp 25976 89
all 25977
imp 25978 89
imp 25979 89
imp 25980 15781
spec 1198 496 6063
spec 25981 1604 25982
mp 22872 25983 6063
mp 22876 25975 25984
mp 22867 6063 25985
intro 25986
= 8 22908
imp 25988 89
all 25989
imp 25990 89
= 42 0
imp 3030 22853
imp 25993 89
imp 25994 89
all 25995
imp 25996 89
imp 17368 1209
imp 1541 17384
all 25999
all 26000
imp 26001 1636
imp 26002 89
imp 26003 89
imp 393 26004
imp 26005 89
imp 26006 89
all 26007
imp 26008 89
imp 26009 89
all 26010
imp 26011 89
imp 26012 3450
imp 26013 89
imp 26014 89
all 26015
imp 26016 89
imp 2893 17412
imp 17407 26018
imp 26019 89
imp 26017 26020
imp 26021 89
imp 26022 89
imp 3437 26023
imp 26024 89
imp 26025 89
imp 25998 26026
imp 26027 89
imp 26028 89
all 26029
imp 26030 89
imp 17364 26031
imp 17428 487
imp 26033 89
imp 26032 26034
imp 26035 89
imp 26036 89
imp 3030 26037
imp 26038 89
imp 26039 89
all 26040
imp 26041 89
imp 26042 206
spec 5099 1604 6063
spec 26043 1 26044
imp 17368 489
imp 2022 17384
all 26047
all 26048
imp 26049 2042
imp 26050 89
imp 26051 89
imp 393 26052
imp 26053 89
imp 26054 89
all 26055
imp 26056 89
imp 26057 89
all 26058
imp 26059 89
imp 26060 3450
imp 26061 89
imp 26062 89
all 26063
imp 26064 89
imp 26065 26020
imp 26066 89
imp 26067 89
imp 3597 26068
imp 26069 89
imp 26070 89
imp 26046 26071
imp 26072 89
imp 26073 89
all 26074
imp 26075 89
imp 17364 26076
imp 17428 1209
imp 26078 89
imp 26077 26079
imp 26080 89
imp 26081 89
imp 1906 26082
imp 26083 89
imp 26084 89
all 26085
imp 26086 89
imp 17739 1110
* 1739 0
+ 26089 1
= 26090 992
imp 26091 89
imp 6616 26092
imp 26093 89
imp 26094 89
all 26095
imp 26096 89
imp 18642 26097
imp 26098 89
imp 26088 26099
imp 26100 89
imp 17739 487
+ 8432 1
= 26103 992
imp 26104 89
imp 6616 26105
imp 26106 89
imp 26107 89
all 26108
imp 26109 89
imp 18642 26110
imp 26111 89
imp 26102 26112
imp 26113 89
imp 17741 1209
+ 8495 1
= 26116 1604
imp 26117 89
imp 20389 26118
imp 26119 89
imp 26120 89
all 26121
imp 26122 89
imp 6551 26123
imp 26124 89
imp 26115 26125
imp 26126 89
= 22878 1604
imp 26128 89
imp 20389 26129
imp 26130 89
imp 26131 89
all 26132
imp 26133 89
imp 6551 26134
imp 26135 89
imp 22877 26136
imp 26137 89
imp 26138 2502
imp 26127 26139
imp 7034 487
+ 12792 1
= 26142 1739
imp 26143 89
imp 22917 26144
imp 26145 89
imp 26146 89
all 26147
imp 26148 89
imp 20528 26149
imp 26150 89
imp 26141 26151
imp 26152 89
= 22918 1739
imp 26154 89
imp 22917 26155
imp 26156 89
imp 26157 89
all 26158
imp 26159 89
imp 20528 26160
imp 26161 89
imp 22913 26162
imp 26163 89
imp 26164 119
imp 26153 26165
all 26166
= 2457 2720
imp 26168 89
imp 2456 26169
imp 26170 89
imp 26171 89
all 26172
imp 26173 89
imp 840 26174
imp 26175 89
imp 1210 26176
imp 26177 89
= 4471 2720
imp 26179 89
imp 2456 26180
imp 26181 89
imp 26182 89
all 26183
imp 26184 89
imp 840 26185
imp 26186 89
imp 4470 26187
imp 26188 89
imp 26189 119
imp 26178 26190
all 26191
all 26192
spec 4717 496 6063
spec 26193 1604 26194
spec 26167 5 26195
spec 26140 0 26196
mp 26114 26197 6063
* 1604 0
+ 26199 496
= 26200 496
imp 26201 89
imp 22871 26202
imp 26203 89
imp 17741 1110
* 2720 0
+ 26206 1
= 26207 1604
imp 26208 89
imp 20389 26209
imp 26210 89
imp 26211 89
all 26212
imp 26213 89
imp 6551 26214
imp 26215 89
imp 26205 26216
imp 26217 89
imp 26094 26218
imp 26131 26153
all 26220
= 2263 1739
imp 26222 89
imp 785 26223
imp 26224 89
imp 26225 26178
all 26226
all 26227
spec 2472 496 6063
spec 26228 1604 26229
spec 26221 0 26230
spec 26219 496 26231
mp 22871 6063 6063
+ 26089 992
= 26234 1
+ 0 496
spec 3 496 6063
= 26234 22314
mul0 1604
law 26239
refl 26200
law 26241
subst 26238 26199 0 26240 26242
subst 26235 26236 496 26237 26243
mp 26201 26233 26244
intro 26245
mp 26204 26232 26246
mp 26101 26198 26247
subst 26087 5 0 26248 6063
mp 25997 26045 26249
subst 460 1 0 26250 7546
= 2 0
subst 476 5 0 26248 17110
add0 0
law 26254
subst 26252 0 5 26253 26255
subst 25992 0 1 26251 26256
imp 15978 15639
imp 3274 15995
all 26259
all 26260
imp 26261 9163
imp 26262 89
imp 26263 89
imp 393 26264
imp 26265 89
imp 26266 89
all 26267
imp 26268 89
imp 26269 89
all 26270
imp 26271 89
imp 26272 3450
imp 26273 89
imp 26274 89
all 26275
imp 26276 89
imp 26277 22838
imp 26278 89
imp 26279 89
imp 20923 26280
imp 26281 89
imp 26282 89
imp 26258 26283
imp 26284 89
imp 26285 89
all 26286
imp 26287 89
imp 15974 26288
imp 16040 4555
imp 26290 89
imp 26289 26291
imp 26292 89
imp 26293 89
imp 20798 26294
imp 26295 89
imp 26296 89
all 26297
imp 26298 89
imp 20542 3450
imp 26300 89
imp 26301 89
all 26302
imp 26303 89
imp 26304 26020
imp 26305 89
imp 26306 89
imp 21134 26307
imp 26308 89
imp 26309 89
imp 20523 26310
imp 26311 89
imp 26312 89
all 26313
imp 26314 89
imp 17364 26315
imp 17428 15639
imp 26317 89
imp 26316 26318
imp 26319 89
imp 26320 89
imp 21020 26321
imp 26322 89
imp 26323 89
all 26324
imp 26325 89
imp 1839 26037
imp 26327 89
imp 26328 89
all 26329
imp 26330 89
= 398 42
imp 26331 26332
imp 26326 26333
imp 18996 3450
imp 26335 89
imp 26336 89
all 26337
imp 26338 89
imp 2893 17505
imp 17499 26340
imp 26341 89
imp 26339 26342
imp 26343 89
imp 26344 89
imp 3597 26345
imp 26346 89
imp 26347 89
imp 18981 26348
imp 26349 89
imp 26350 89
all 26351
imp 26352 89
imp 17450 26353
imp 26354 19018
imp 26355 89
imp 26356 89
imp 21231 26357
imp 26358 89
imp 26359 89
all 26360
imp 26361 89
imp 17714 3450
imp 26363 89
imp 26364 89
all 26365
imp 26366 89
imp 26367 26342
imp 26368 89
imp 26369 89
imp 3437 26370
imp 26371 89
imp 26372 89
imp 17700 26373
imp 26374 89
imp 26375 89
all 26376
imp 26377 89
imp 17450 26378
imp 26379 17736
imp 26380 89
imp 26381 89
imp 3588 26382
imp 26383 89
imp 26384 89
all 26385
imp 26386 89
imp 26387 4173
imp 26362 26388
all 26389
imp 19437 20604
imp 26391 89
imp 26392 89
all 26393
imp 26394 89
imp 22962 4462
imp 26395 26396
all 26397
all 26398
imp 26138 26399
imp 15974 26400
= 22918 17
imp 26402 89
imp 22917 26403
imp 26404 89
imp 26405 89
all 26406
imp 26407 89
imp 20528 26408
imp 26409 89
imp 22913 26410
imp 26411 89
imp 17996 3450
imp 26413 89
imp 26414 89
all 26415
imp 26416 89
imp 26417 20725
imp 26418 89
imp 26419 89
imp 3597 26420
imp 26421 89
imp 26422 89
imp 17964 26423
imp 26424 89
imp 26425 89
all 26426
imp 26427 89
imp 17959 26428
imp 26429 18033
imp 26430 89
imp 26431 89
imp 3588 26432
imp 26433 89
imp 26434 89
all 26435
imp 26436 89
imp 23004 4462
imp 26437 26438
all 26439
all 26440
imp 26412 26441
imp 17364 26442
all 26443
spec 4500 1604 6063
spec 26444 496 26445
spec 26401 5 26446
mp 15278 26447 6063
mp 26114 26448 6063
spec 26390 261 26449
spec 26334 1 26450
mp 26299 26451 6063
mp 22858 26452 6063
subst 12543 13 0 26257 26453
subst 2986 261 0 26454 19444
spec 112 22826 6063
subst 25991 0 261 26455 26456
mp 22867 6063 26457
intro 26458
mp 22872 25987 26459
intro 26460
dne 26461
mp 22867 6063 26462
intro 26463
gen 26464
mp 22860 22862 26465
intro 26466
dne 26467
mp 22830 6063 26468
intro 26469
gen 26470
mp 22809 22825 26471
intro 26472
dne 26473
intro 26474
intro 26475
intro 26476
intro 26477
intro 26478
gen 26479
gen 26480
gen 26481
gen 26482
gen 26483
gen 26484
intro 26485
imp 15978 2711
imp 1743 15995
all 26488
all 26489
imp 26490 5192
imp 26491 89
imp 26492 89
imp 393 26493
imp 26494 89
imp 26495 89
all 26496
imp 26497 89
imp 26498 89
all 26499
imp 26500 89
imp 26501 3450
imp 26502 89
imp 26503 89
all 26504
imp 26505 89
imp 26506 22838
imp 26507 89
imp 26508 89
imp 5160 26509
imp 26510 89
imp 26511 89
imp 26487 26512
imp 26513 89
imp 26514 89
all 26515
imp 26516 89
imp 15974 26517
imp 16040 2134
imp 26519 89
imp 26518 26520
imp 26521 89
imp 26522 89
imp 5138 26523
imp 26524 89
imp 26525 89
all 26526
imp 26527 89
imp 15978 2134
imp 1794 15995
all 26530
all 26531
imp 26532 3674
imp 26533 89
imp 26534 89
imp 393 26535
imp 26536 89
imp 26537 89
all 26538
imp 26539 89
imp 26540 89
all 26541
imp 26542 89
imp 26543 3450
imp 26544 89
imp 26545 89
all 26546
imp 26547 89
imp 26548 22838
imp 26549 89
imp 26550 89
imp 3694 26551
imp 26552 89
imp 26553 89
imp 26529 26554
imp 26555 89
imp 26556 89
all 26557
imp 26558 89
imp 15974 26559
imp 16040 489
imp 26561 89
imp 26560 26562
imp 26563 89
imp 26564 89
imp 5255 26565
imp 26566 89
imp 26567 89
all 26568
imp 26569 89
imp 15978 489
imp 2022 15995
all 26572
all 26573
imp 26574 2042
imp 26575 89
imp 26576 89
imp 393 26577
imp 26578 89
imp 26579 89
all 26580
imp 26581 89
imp 26582 89
all 26583
imp 26584 89
imp 26585 3450
imp 26586 89
imp 26587 89
all 26588
imp 26589 89
imp 26590 22838
imp 26591 89
imp 26592 89
imp 3597 26593
imp 26594 89
imp 26595 89
imp 26571 26596
imp 26597 89
imp 26598 89
all 26599
imp 26600 89
imp 15974 26601
imp 16040 1209
imp 26603 89
imp 26602 26604
imp 26605 89
imp 26606 89
imp 3685 26607
imp 26608 89
imp 26609 89
all 26610
imp 26611 89
= 4853 2721
imp 26613 89
all 26614
imp 26615 89
imp 26616 89
imp 4852 26617
imp 26618 89
imp 26619 89
imp 15932 26620
imp 26621 89
imp 26622 89
all 26623
imp 26624 89
imp 4548 26625
imp 15222 26626
imp 26627 89
imp 4588 26628
imp 26629 89
imp 26630 89
imp 15912 26631
imp 26632 89
imp 26633 5372
imp 26612 26634
imp 26570 26635
imp 26528 26636
imp 5104 26637
all 26638
all 26639
all 26640
all 26641
all 26642
all 26643
imp 2456 26644
spec 26645 1 6063
imp 136 201
imp 1009 26647
spec 22780 5 22781
spec 26648 17 26649
mp 255 26650 6063
= 422 6
imp 26652 89
all 26653
imp 26654 89
imp 26655 136
spec 681 5 6063
spec 26656 17 26657
mp 286 26658 6063
mp 745 26651 26659
mp 785 26646 26660
intro 26661
gen 26662
mp 22758 26486 26663
intro 26664
gen 26665
intro 26666
gen 26667
mp 22767 22791 26668
mp 22586 22764 26669
intro 26670
gen 26671
mp 5386 22422 26672
intro 26673
imp 5060 1209
imp 3448 5063
imp 26676 89
imp 26677 89
all 26678
imp 26679 89
imp 5069 1957
imp 1203 26681
imp 26682 89
imp 26680 26683
imp 26684 89
imp 26685 89
imp 26675 26686
imp 26687 89
imp 26688 89
imp 3436 26689
imp 26690 89
imp 26691 89
all 26692
imp 26693 89
imp 2687 26694
imp 26695 3473
imp 26696 89
imp 2010 5063
imp 26698 89
imp 26699 89
all 26700
imp 26701 89
imp 5069 2018
imp 1596 26703
imp 26704 89
imp 26702 26705
imp 26706 89
imp 26707 89
imp 5061 26708
imp 26709 89
imp 26710 89
imp 3506 26711
imp 26712 89
imp 26713 89
all 26714
imp 26715 89
imp 3595 26716
imp 26717 3829
imp 26718 89
imp 26719 206
spec 5091 17 6063
spec 26720 5 26721
imp 1881 7566
imp 26723 89
imp 26724 89
imp 393 26725
imp 26726 89
imp 26727 89
all 26728
imp 26729 89
imp 26730 89
all 26731
imp 26732 89
imp 3030 119
imp 26733 26734
all 26735
spec 3086 0 6063
spec 26736 1 26737
spec 26735 51 26738
mp 3030 26739 6063
mp 1892 26740 6063
subst 3622 1 51 26741 6063
mp 26697 26722 26742
intro 26743
mp 3475 6063 6063
intro 26745
intro 26746
mp 5093 6063 26747
intro 26748
dne 26749
mp 3475 26744 26750
intro 26751
mp 3030 6063 6063
intro 26753
intro 26754
mp 5093 6063 26755
intro 26756
dne 26757
mp 3030 26752 26758
intro 26759
mp 5094 26760 6063
mp 487 6063 26761
intro 26762
gen 26763
mp 5096 6063 26764
intro 26765
dne 26766
intro 26767
gen 26768
gen 26769
mp 5100 26674 26770
intro 26771
mp 577 6063 6063
intro 26773
intro 26774
mp 5088 6063 26775
intro 26776
dne 26777
mp 576 26778 6063
mp 206 6063 26779
intro 26780
imp 1240 5063
imp 26782 89
imp 26783 89
all 26784
imp 26785 89
imp 26786 26683
imp 26787 89
imp 26788 89
imp 5061 26789
imp 26790 89
imp 26791 89
imp 1208 26792
imp 26793 89
imp 26794 89
all 26795
imp 26796 89
imp 26797 206
spec 5085 5 6063
spec 26798 1 26799
mp 5087 6063 6063
intro 26801
intro 26802
mp 5088 6063 26803
intro 26804
dne 26805
mp 482 26806 6063
mp 5083 26800 26807
mp 206 6063 26808
intro 26809
mp 576 26781 26810
intro 26811
dne 26812
intro 26813
gen 26814
gen 26815
mp 5092 26772 26816
intro 26817
imp 1398 89
imp 2641 89
spec 3845 1 6063
spec 3844 51 26821
spec 125 1 6063
spec 124 51 26823
spec 5055 1 6063
mp 2641 26825 6063
mp 447 26824 26826
mp 1398 6063 26827
intro 26828
mp 26820 26822 26829
mp 5085 6063 26830
intro 26831
spec 5058 1 6063
spec 5057 51 26833
mp 1398 26834 6063
mp 5085 6063 26835
intro 26836
mp 26819 26832 26837
intro 26838
dne 26839
gen 26840
mp 5086 26818 26841
intro 26842
imp 3502 1602
imp 2233 2195
all 26845
imp 5758 2938
all 26847
all 26848
spec 2126 127 6063
spec 26849 17 26850
spec 26846 5 26851
spec 26844 1 26852
mp 1968 26853 6063
mp 1207 26854 6063
mp 487 6063 26855
intro 26856
gen 26857
mp 1970 6063 26858
intro 26859
dne 26860
intro 26861
gen 26862
intro 26863
gen 26864
gen 26865
mp 5059 26843 26866
intro 26867
spec 5053 1 6063
spec 5052 51 26869
mp 2641 26870 6063
spec 97 1 6063
mp 97 26871 26872
intro 26873
gen 26874
mp 5056 26868 26875
intro 26876
imp 693 2502
imp 136 26878
spec 229 5 6063
spec 26879 1 26880
imp 207 136
imp 559 26882
spec 1445 5 6063
spec 26883 1 26884
mp 1442 26885 6063
mp 207 26886 6063
mp 123 26881 26887
spec 1445 1 6063
spec 1444 5 26889
mp 458 26890 6063
mp 2893 26891 6063
mp 219 26888 26892
mp 119 6063 26893
intro 26894
subst 476 5 0 6063 17110
subst 119 0 5 26896 6063
intro 26897
= 48 17
imp 26899 89
all 26900
imp 26901 89
spec 5049 5 6063
subst 475 1 0 6063 6063
mp 26902 26903 26904
mp 487 26898 26905
subst 460 1 5 26906 7546
mp 119 6063 26907
intro 26908
mp 207 26895 26909
intro 26910
dne 26911
mp 119 6063 26912
intro 26913
subst 460 1 0 6063 7546
subst 2502 0 1 26915 6063
intro 26916
spec 5049 1 6063
subst 458 5 0 6063 6063
mp 5048 26918 26919
mp 206 26917 26920
mp 119 6063 26921
intro 26922
mp 2893 26914 26923
intro 26924
dne 26925
intro 26926
intro 26927
gen 26928
gen 26929
mp 5054 26877 26930
intro 26931
spec 49 1 6063
* 0 5
= 1 26934
refl 48
law 26936
subst 26935 48 5 6063 26937
subst 2502 48 0 26933 26938
mp 487 6063 26939
intro 26940
gen 26941
mp 5047 6063 26942
intro 26943
dne 26944
intro 26945
gen 26946
mp 5050 26932 26947
intro 26948
imp 840 652
imp 1152 89
imp 26950 26951
imp 26952 89
imp 26953 89
all 26954
= 25 142
imp 26956 89
all 26957
imp 26958 89
imp 26959 690
imp 2059 206
imp 26961 89
imp 26960 26962
imp 26963 89
imp 26964 89
all 26965
imp 26966 89
spec 4627 5 6063
spec 26967 51 26968
= 17 25597
= 10742 1
+ 17 51
= 1 26972
= 25 42
spec 15 5 6063
spec 26974 51 26975
refl 25597
law 26977
subst 26973 25597 10742 26976 26978
= 10742 246
imp 4434 4956
imp 26981 89
imp 26982 89
all 26983
imp 26984 89
imp 1583 26985
imp 2176 26986
imp 26987 89
imp 2776 26988
imp 26989 89
imp 26990 89
imp 4420 26991
imp 26992 89
imp 2210 4930
imp 26994 89
imp 26995 89
all 26996
imp 26997 89
imp 730 26998
imp 2176 26999
imp 27000 89
imp 490 27001
imp 27002 89
imp 27003 89
imp 2195 27004
imp 27005 89
imp 4555 2134
* 491 261
+ 27008 1
= 27009 398
imp 27010 89
imp 4560 27011
imp 27012 89
imp 27013 89
all 27014
imp 27015 89
imp 4548 27016
imp 27017 89
imp 27007 27018
imp 27019 89
= 4948 497
imp 27021 89
all 27022
imp 27023 89
imp 27024 89
imp 4947 27025
imp 27026 89
imp 27027 89
imp 2790 27028
imp 27029 89
imp 27030 89
all 27031
imp 27032 89
imp 1583 27033
imp 2699 27034
imp 27035 89
imp 2776 27036
imp 27037 89
imp 27038 89
imp 2775 27039
imp 27040 89
imp 2750 15413
imp 27042 89
imp 27043 89
all 27044
imp 27045 89
imp 4905 27046
imp 2699 27047
imp 27048 89
imp 2719 27049
imp 27050 89
imp 27051 89
imp 2718 27052
imp 27053 89
imp 730 837
imp 1207 206
imp 27056 89
imp 27055 27057
imp 27058 89
imp 27059 2502
imp 27054 27060
imp 27041 27061
imp 27020 27062
imp 15639 2711
= 7 992
imp 27065 89
all 27066
imp 27067 89
* 496 398
+ 27069 1
= 27070 491
imp 27071 89
imp 27068 27072
imp 27073 89
imp 27074 89
all 27075
imp 27076 89
imp 14098 27077
imp 27078 89
imp 27064 27079
imp 27080 89
= 3088 1211
imp 27082 89
all 27083
imp 27084 89
imp 27085 89
imp 15405 27086
imp 27087 89
imp 27088 89
imp 16929 27089
imp 27090 89
imp 27091 89
all 27092
imp 27093 89
imp 4905 27094
imp 4782 27095
imp 27096 89
imp 2719 27097
imp 27098 89
imp 27099 89
imp 16915 27100
imp 27101 89
imp 4973 7934
imp 4874 27103
imp 27102 27104
imp 27081 27105
all 27106
imp 15758 4555
= 7 1604
imp 27109 89
all 27110
imp 27111 89
* 992 491
+ 27113 1
= 27114 496
imp 27115 89
imp 27112 27116
imp 27117 89
imp 27118 89
all 27119
imp 27120 89
imp 15763 27121
imp 27122 89
imp 27108 27123
imp 27124 89
imp 16151 22559
imp 27126 89
imp 27127 89
all 27128
imp 27129 89
imp 4548 27130
imp 5142 27131
imp 27132 89
imp 4556 27133
imp 27134 89
imp 27135 89
imp 16136 27136
imp 27137 89
imp 14519 15666
imp 27139 89
imp 27140 89
all 27141
imp 27142 89
imp 14098 27143
imp 5142 27144
imp 27145 89
imp 18076 27146
imp 27147 89
imp 27148 89
imp 14489 27149
imp 27150 89
imp 27151 4974
imp 27138 27152
imp 27125 27153
all 27154
all 27155
imp 15913 489
+ 19309 1
= 27158 992
imp 27159 89
imp 22795 27160
imp 27161 89
imp 27162 89
all 27163
imp 27164 89
imp 15918 27165
imp 27166 89
imp 27157 27167
imp 27168 89
= 1652 2136
imp 27170 89
all 27171
imp 27172 89
imp 27173 89
imp 1651 27174
imp 27175 89
imp 27176 89
imp 15613 27177
imp 27178 89
imp 27179 89
all 27180
imp 27181 89
imp 730 27182
imp 5212 27183
imp 27184 89
imp 1603 27185
imp 27186 89
imp 27187 89
imp 15599 27188
imp 27189 89
imp 15065 15789
imp 27191 89
imp 27192 89
all 27193
imp 27194 89
imp 15763 27195
imp 5212 27196
imp 27197 89
imp 18249 27198
imp 27199 89
imp 27200 89
imp 15051 27201
imp 27202 89
imp 27203 4974
imp 27190 27204
imp 27169 27205
all 27206
all 27207
all 27208
imp 17739 489
* 1739 142
+ 27211 1
= 27212 261
imp 27213 89
imp 6616 27214
imp 27215 89
imp 27216 89
all 27217
imp 27218 89
imp 18642 27219
imp 27220 89
imp 27210 27221
imp 27222 89
= 4948 2721
imp 27224 89
all 27225
imp 27226 89
imp 27227 89
imp 4947 27228
imp 27229 89
imp 27230 89
imp 15213 27231
imp 27232 89
imp 27233 89
all 27234
imp 27235 89
imp 1583 27236
imp 15222 27237
imp 27238 89
imp 2196 27239
imp 27240 89
imp 27241 89
imp 15183 27242
imp 27243 89
imp 27244 4974
imp 16214 27245
imp 27223 27246
all 27247
all 27248
all 27249
all 27250
spec 4982 261 6063
spec 27251 142 27252
spec 27209 127 27253
spec 27156 5 27254
spec 27107 17 27255
spec 27063 1 27256
mp 4922 27257 6063
mp 27006 27258 6063
mp 26993 27259 6063
mp 26953 27260 6063
subst 476 5 1 27261 17110
refl 246
law 27263
subst 26980 1 5 27262 27264
subst 26971 10742 25597 26979 27265
= 1 10742
mp 26950 6063 6063
intro 27268
intro 27269
mp 26952 6063 27270
intro 27271
dne 27272
imp 15426 659
imp 17307 27274
imp 2699 27275
imp 15449 659
imp 12536 27277
imp 4782 27278
all 27279
spec 4647 261 6063
spec 27280 142 27281
spec 27276 17 27282
mp 2176 27283 6063
mp 17274 27284 6063
mp 26993 27285 6063
mp 840 27273 27286
subst 27267 246 17 27287 27264
subst 7934 246 25597 27266 27288
mp 26970 6063 27289
intro 27290
gen 27291
mp 26955 26969 27292
intro 27293
dne 27294
intro 27295
intro 27296
intro 27297
intro 27298
intro 27299
gen 27300
gen 27301
gen 27302
gen 27303
gen 27304
mp 5044 26949 27305
intro 27306
= 4853 4193
imp 27308 89
all 27309
imp 27310 89
+ 4198 496
= 17 27312
imp 27313 89
all 27314
imp 27315 89
imp 27316 89
imp 27311 27317
imp 27318 89
imp 27319 89
imp 14057 27320
imp 27321 89
imp 27322 89
imp 393 27323
imp 27324 89
imp 27325 89
all 27326
imp 27327 89
imp 27328 89
all 27329
imp 27330 89
imp 4188 2151
all 27332
all 27333
= 8753 4193
imp 27335 89
all 27336
imp 27337 89
+ 4198 992
= 17 27339
imp 27340 89
all 27341
imp 27342 89
imp 27343 89
imp 27338 27344
imp 27345 89
imp 27346 89
imp 27334 27347
imp 27348 89
imp 27349 89
imp 393 27350
imp 27351 89
imp 27352 89
all 27353
imp 27354 89
imp 27355 89
all 27356
imp 27357 89
imp 2750 27028
imp 27359 89
imp 27360 89
all 27361
imp 27362 89
imp 1583 27363
imp 2699 27364
imp 27365 89
imp 2135 27366
imp 27367 89
imp 27368 89
imp 2718 27369
imp 27370 89
imp 2790 15413
imp 27372 89
imp 27373 89
all 27374
imp 27375 89
imp 4905 27376
imp 2699 27377
imp 27378 89
imp 2916 27379
imp 27380 89
imp 27381 89
imp 2775 27382
imp 27383 89
imp 26953 7934
imp 27384 27385
imp 27371 27386
imp 27020 27387
imp 27358 27388
imp 4188 2736
all 27390
all 27391
= 6212 4193
imp 27393 89
all 27394
imp 27395 89
+ 4198 1604
= 17 27397
imp 27398 89
all 27399
imp 27400 89
imp 27401 89
imp 27396 27402
imp 27403 89
imp 27404 89
imp 27392 27405
imp 27406 89
imp 27407 89
imp 393 27408
imp 27409 89
imp 27410 89
all 27411
imp 27412 89
imp 27413 89
all 27414
imp 27415 89
imp 4777 2134
imp 1794 4798
all 27418
all 27419
imp 27420 3674
imp 27421 89
imp 27422 89
imp 393 27423
imp 27424 89
imp 27425 89
all 27426
imp 27427 89
imp 27428 89
all 27429
imp 27430 89
imp 27431 27089
imp 27432 89
imp 27433 89
all 27434
imp 27435 89
imp 4905 27436
imp 4782 27437
imp 27438 89
imp 16392 27439
imp 27440 89
imp 27441 89
imp 27417 27442
imp 27443 89
imp 4973 7409
imp 4874 27445
imp 27444 27446
imp 27081 27447
imp 27416 27448
all 27449
imp 4188 4798
all 27451
all 27452
= 6580 4193
imp 27454 89
all 27455
imp 27456 89
+ 4198 1739
= 17 27458
imp 27459 89
all 27460
imp 27461 89
imp 27462 89
imp 27457 27463
imp 27464 89
imp 27465 89
imp 27453 27466
imp 27467 89
imp 27468 89
imp 393 27469
imp 27470 89
imp 27471 89
all 27472
imp 27473 89
imp 27474 89
all 27475
imp 27476 89
imp 27477 27154
all 27478
all 27479
imp 4188 14505
all 27481
all 27482
= 10135 4193
imp 27484 89
all 27485
imp 27486 89
+ 4198 2720
= 17 27488
imp 27489 89
all 27490
imp 27491 89
imp 27492 89
imp 27487 27493
imp 27494 89
imp 27495 89
imp 27483 27496
imp 27497 89
imp 27498 89
imp 393 27499
imp 27500 89
imp 27501 89
all 27502
imp 27503 89
imp 27504 89
all 27505
imp 27506 89
imp 27507 27206
all 27508
all 27509
all 27510
imp 4188 5176
all 27512
all 27513
imp 27514 14660
imp 27515 89
imp 27516 89
imp 393 27517
imp 27518 89
imp 27519 89
all 27520
imp 27521 89
imp 27522 89
all 27523
imp 27524 89
= 4761 1604
imp 27526 89
imp 4760 27527
imp 27528 89
imp 27529 89
all 27530
imp 27531 89
imp 1583 27532
imp 27533 89
imp 2135 27534
imp 27535 89
imp 15213 15944
imp 27537 89
imp 27538 89
all 27539
imp 27540 89
imp 15918 27541
imp 15222 27542
imp 27543 89
imp 19278 27544
imp 27545 89
imp 27546 89
imp 15183 27547
imp 27548 89
imp 27549 4974
imp 16214 27550
imp 27536 27551
imp 27525 27552
all 27553
all 27554
all 27555
all 27556
imp 22471 4745
imp 27558 89
imp 27559 89
imp 393 27560
imp 27561 89
imp 27562 89
all 27563
imp 27564 89
imp 27565 89
all 27566
imp 27567 89
= 4761 1739
imp 27569 89
imp 4760 27570
imp 27571 89
imp 27572 89
all 27573
imp 27574 89
imp 1583 27575
imp 27576 89
imp 2135 27577
imp 27578 89
= 1652 4783
imp 27580 89
all 27581
imp 27582 89
imp 27583 89
imp 1651 27584
imp 27585 89
imp 27586 89
imp 15887 27587
imp 27588 89
imp 27589 89
all 27590
imp 27591 89
imp 730 27592
imp 15322 27593
imp 27594 89
imp 1603 27595
imp 27596 89
imp 27597 89
imp 15873 27598
imp 27599 89
= 10135 4783
imp 27601 89
all 27602
imp 27603 89
imp 27604 89
imp 23877 27605
imp 27606 89
imp 27607 89
imp 15313 27608
imp 27609 89
imp 27610 89
all 27611
imp 27612 89
imp 18642 27613
imp 15322 27614
imp 27615 89
imp 26102 27616
imp 27617 89
imp 27618 89
imp 15283 27619
imp 27620 89
imp 27621 4889
imp 27600 27622
imp 27579 27623
imp 27568 27624
all 27625
all 27626
all 27627
all 27628
all 27629
imp 22644 4745
imp 27631 89
imp 27632 89
imp 393 27633
imp 27634 89
imp 27635 89
all 27636
imp 27637 89
imp 27638 89
all 27639
imp 27640 89
= 1652 14490
imp 27642 89
all 27643
imp 27644 89
imp 27645 89
imp 1651 27646
imp 27647 89
imp 27648 89
imp 16009 27649
imp 27650 89
imp 27651 89
all 27652
imp 27653 89
imp 730 27654
imp 16018 27655
imp 27656 89
imp 1603 27657
imp 27658 89
imp 27659 89
imp 15979 27660
imp 27661 89
= 4853 14490
imp 27663 89
all 27664
imp 27665 89
imp 27666 89
imp 4852 27667
imp 27668 89
imp 27669 89
imp 17322 27670
imp 27671 89
imp 27672 89
all 27673
imp 27674 89
imp 4548 27675
imp 16018 27676
imp 27677 89
imp 4574 27678
imp 27679 89
imp 27680 89
imp 17308 27681
imp 27682 89
imp 27683 4889
imp 27662 27684
imp 4772 27685
imp 27641 27686
all 27687
all 27688
all 27689
all 27690
all 27691
all 27692
spec 4900 261 6063
spec 27693 142 27694
spec 27630 51 27695
spec 27557 261 27696
spec 27511 127 27697
spec 27480 17 27698
spec 27450 5 27699
spec 27389 1 27700
spec 4218 261 6063
mp 27331 27701 27702
mp 4922 27703 6063
mp 4943 27704 6063
mp 4969 27705 6063
mp 4973 27706 6063
intro 27707
intro 27708
intro 27709
intro 27710
gen 27711
gen 27712
gen 27713
gen 27714
gen 27715
gen 27716
mp 4983 27307 27717
intro 27718
imp 4777 89
imp 734 7934
imp 906 27721
spec 229 17 6063
spec 27722 1 27723
imp 4812 89
all 27725
imp 15654 89
all 27727
imp 27728 89
spec 1104 491 6063
spec 27729 17 27730
+ 491 142
+ 27732 1
= 27733 127
imp 27734 89
all 27735
imp 27736 89
+ 398 5
= 27738 17
imp 12918 27739
= 128 491
imp 27741 89
all 27742
imp 27743 89
imp 27744 487
imp 27745 89
imp 27740 27746
imp 27747 89
= 4773 142
imp 27749 89
all 27750
imp 27751 89
= 24747 127
imp 27752 27753
= 143 496
imp 27755 89
all 27756
imp 27757 89
imp 27758 1209
imp 27759 89
imp 27754 27760
imp 27761 89
+ 496 5
+ 27763 1
= 27764 142
imp 27765 89
all 27766
imp 27767 89
imp 27768 693
imp 27762 27769
= 6691 261
imp 27771 89
all 27772
imp 27773 89
= 27763 142
imp 27774 27775
= 1597 992
imp 27777 89
all 27778
imp 27779 89
imp 27780 487
imp 27781 89
imp 27776 27782
imp 27783 89
+ 17634 1
= 27785 261
imp 27786 89
all 27787
imp 27788 89
imp 27789 219
imp 27784 27790
all 27791
= 128 398
imp 27793 89
all 27794
imp 27795 89
= 18 261
imp 27796 27797
= 2128 127
imp 27799 89
all 27800
imp 27801 89
imp 27802 487
imp 27803 89
imp 27798 27804
imp 27805 89
= 174 398
imp 27807 89
all 27808
imp 27809 89
imp 27810 219
imp 27806 27811
all 27812
all 27813
spec 4667 17 6063
spec 27814 398 27815
spec 27792 5 27816
spec 27770 127 27817
mp 27748 27818 6063
+ 14807 1
= 27820 496
imp 27821 89
all 27822
imp 27823 89
+ 1739 496
= 184 27825
imp 27826 89
all 27827
imp 27828 89
imp 27829 4798
all 27830
all 27831
* 496 127
s 27833
+ 27834 1
+ 992 398
s 27836
* 27837 5
s 27838
= 27835 27839
imp 27840 89
all 27841
imp 27842 89
* 1 27839
+ 27844 27833
= 17 27845
imp 27846 89
all 27847
imp 27848 89
imp 27849 89
imp 27843 27850
imp 27851 89
imp 27852 89
imp 27832 27853
imp 27854 89
imp 27855 89
imp 393 27856
imp 27857 89
imp 27858 89
all 27859
imp 27860 89
imp 27861 89
all 27862
imp 27863 89
imp 15758 489
imp 5312 15789
imp 27866 89
imp 27867 89
all 27868
imp 27869 89
imp 15763 27870
imp 5212 27871
imp 27872 89
imp 27865 27873
imp 27874 89
imp 27875 89
imp 5298 27876
imp 27877 89
+ 2720 992
= 184 27879
imp 27880 89
all 27881
imp 27882 89
imp 27883 14505
all 27884
all 27885
+ 1604 491
s 27887
* 27888 5
s 27889
= 422 27890
imp 27891 89
all 27892
imp 27893 89
* 1 27890
+ 27895 127
= 17 27896
imp 27897 89
all 27898
imp 27899 89
imp 27900 89
imp 27894 27901
imp 27902 89
imp 27903 89
imp 27886 27904
imp 27905 89
imp 27906 89
imp 393 27907
imp 27908 89
imp 27909 89
all 27910
imp 27911 89
imp 27912 89
all 27913
imp 27914 89
+ 496 261
+ 27916 1
= 27917 142
imp 27918 89
all 27919
imp 27920 89
imp 15658 27921
imp 27915 27922
imp 27878 27923
imp 5212 27924
imp 15913 2134
imp 22482 15944
imp 27927 89
imp 27928 89
all 27929
imp 27930 89
imp 15918 27931
imp 15222 27932
imp 27933 89
imp 27926 27934
imp 27935 89
imp 27936 89
imp 22468 27937
imp 27938 89
imp 15781 16409
imp 15777 27940
imp 27939 27941
imp 15222 27942
all 27943
imp 17739 1209
imp 15887 27608
imp 27946 89
imp 27947 89
all 27948
imp 27949 89
imp 18642 27950
imp 15322 27951
imp 27952 89
imp 27945 27953
imp 27954 89
imp 27955 89
imp 15873 27956
imp 27957 89
imp 15936 745
imp 15932 27959
imp 27958 27960
imp 15322 27961
all 27962
all 27963
imp 16059 4669
imp 27662 27965
imp 16018 27966
all 27967
all 27968
all 27969
spec 4676 496 6063
spec 27970 491 27971
spec 27964 17 27972
spec 27944 5778 27973
spec 27925 2013 27974
mp 5142 27975 6063
mp 16164 27976 6063
s 17559
+ 27978 1
= 27979 27890
imp 27980 89
all 27981
imp 27982 89
+ 27895 17559
= 17 27984
imp 27985 89
all 27986
imp 27987 89
imp 27988 89
imp 27983 27989
imp 27990 89
imp 27991 89
imp 27886 27992
imp 27993 89
imp 27994 89
imp 393 27995
imp 27996 89
imp 27997 89
all 27998
imp 27999 89
imp 28000 89
all 28001
imp 28002 89
imp 15546 28003
+ 3108 398
= 184 28005
imp 28006 89
all 28007
imp 28008 89
imp 28009 5176
all 28010
all 28011
* 1604 127
s 28013
+ 28014 1
+ 1739 142
s 28016
* 28017 5
s 28018
= 28015 28019
imp 28020 89
all 28021
imp 28022 89
* 1 28019
+ 28024 28013
= 17 28025
imp 28026 89
all 28027
imp 28028 89
imp 28029 89
imp 28023 28030
imp 28031 89
imp 28032 89
imp 28012 28033
imp 28034 89
imp 28035 89
imp 393 28036
imp 28037 89
imp 28038 89
all 28039
imp 28040 89
imp 28041 89
all 28042
imp 28043 89
imp 15777 28044
all 28045
imp 1743 4798
all 28047
all 28048
= 4853 1765
imp 28050 89
all 28051
imp 28052 89
+ 1770 496
= 17 28054
imp 28055 89
all 28056
imp 28057 89
imp 28058 89
imp 28053 28059
imp 28060 89
imp 28061 89
imp 28049 28062
imp 28063 89
imp 28064 89
imp 393 28065
imp 28066 89
imp 28067 89
all 28068
imp 28069 89
imp 28070 89
all 28071
imp 28072 89
imp 5108 14505
all 28074
all 28075
imp 28076 5127
imp 28077 89
imp 28078 89
imp 393 28079
imp 28080 89
imp 28081 89
all 28082
imp 28083 89
imp 28084 89
all 28085
imp 28086 89
+ 3137 398
= 184 28088
imp 28089 89
all 28090
imp 28091 89
imp 28092 15199
all 28093
all 28094
+ 2720 142
s 28096
* 28097 5
s 28098
= 1501 28099
imp 28100 89
all 28101
imp 28102 89
* 1 28099
+ 28104 1499
= 17 28105
imp 28106 89
all 28107
imp 28108 89
imp 28109 89
imp 28103 28110
imp 28111 89
imp 28112 89
imp 28095 28113
imp 28114 89
imp 28115 89
imp 393 28116
imp 28117 89
imp 28118 89
all 28119
imp 28120 89
imp 28121 89
all 28122
imp 28123 89
imp 15932 28124
all 28125
all 28126
imp 28087 28127
imp 1495 15299
all 28129
all 28130
imp 28131 1519
imp 28132 89
imp 28133 89
imp 393 28134
imp 28135 89
imp 28136 89
all 28137
imp 28138 89
imp 28139 89
all 28140
imp 28141 89
imp 16059 28142
all 28143
all 28144
imp 15777 28145
all 28146
spec 1536 496 6063
spec 28147 398 28148
spec 28128 261 28149
mp 28073 28150 6063
spec 28046 127 28151
spec 28004 1 28152
mp 4812 28153 6063
mp 27864 27977 28154
imp 1651 27824
imp 27824 1651
imp 28157 89
imp 28156 28158
+ 2856 1
= 28160 496
imp 28161 89
imp 4909 28162
imp 28163 89
imp 28164 89
all 28165
imp 28166 89
imp 4905 28167
imp 28168 89
imp 16392 28169
imp 28170 89
imp 4555 2711
+ 4386 1
= 28173 992
imp 28174 89
imp 4560 28175
imp 28176 89
imp 28177 89
all 28178
imp 28179 89
imp 4548 28180
imp 28181 89
imp 28172 28182
imp 28183 89
= 4590 992
imp 28185 89
all 28186
imp 28187 89
imp 4947 28188
imp 28188 4947
imp 28190 89
imp 28189 28191
imp 28192 89
imp 28184 28193
imp 4548 28194
= 9494 1604
imp 28196 89
imp 27068 28197
imp 28198 89
imp 28199 89
all 28200
imp 28201 89
imp 14098 28202
imp 28203 89
imp 18076 28204
imp 28205 89
+ 6737 1
= 28207 1604
imp 28208 89
all 28209
imp 28210 89
imp 219 28211
imp 28211 219
imp 28213 89
imp 28212 28214
imp 28215 89
imp 28206 28216
imp 14098 28217
all 28218
= 2457 1739
imp 28220 89
imp 2456 28221
imp 28222 89
imp 28223 89
all 28224
imp 28225 89
imp 840 28226
imp 28227 89
imp 1210 28228
imp 28229 89
= 4471 1739
imp 28231 89
all 28232
imp 28233 89
imp 219 28234
imp 28234 219
imp 28236 89
imp 28235 28237
imp 28238 89
imp 28230 28239
imp 840 28240
all 28241
all 28242
spec 4543 491 6063
spec 28243 261 28244
spec 28219 142 28245
spec 28195 1 28246
imp 28087 659
imp 15777 659
all 28249
spec 1310 496 6063
spec 14123 496 14128
mp 6555 28252 14130
mp 5142 28253 6063
mp 15763 28251 28254
spec 28250 398 28255
spec 28248 261 28256
mp 28073 28257 6063
mp 4905 28247 28258
mp 28171 28259 6063
mp 28156 6063 6063
intro 28261
intro 28262
mp 28159 28260 28263
intro 28264
dne 28265
= 4948 1605
imp 28267 89
all 28268
imp 28269 89
imp 28270 89
imp 4947 28271
imp 28272 89
imp 28273 89
imp 15546 28274
imp 28275 89
imp 28276 89
all 28277
imp 28278 89
imp 1583 28279
imp 5142 28280
imp 28281 89
imp 2135 28282
imp 28283 89
imp 28284 89
imp 15532 28285
imp 28286 89
= 3088 2136
imp 28288 89
all 28289
imp 28290 89
imp 28291 89
imp 15405 28292
imp 28293 89
imp 28294 89
imp 5270 28295
imp 28296 89
imp 28297 89
all 28298
imp 28299 89
imp 4905 28300
imp 5212 28301
imp 28302 89
imp 16392 28303
imp 28304 89
imp 28305 89
imp 5256 28306
imp 28307 89
= 1597 261
imp 28309 89
all 28310
imp 28311 89
imp 15546 4947
imp 28312 28313
imp 28308 28314
imp 4905 28315
imp 22437 26620
imp 28317 89
imp 28318 89
all 28319
imp 28320 89
imp 4548 28321
imp 15222 28322
imp 28323 89
imp 28172 28324
imp 28325 89
imp 28326 89
imp 22423 28327
imp 28328 89
imp 15777 15405
imp 4884 28330
imp 28329 28331
imp 4548 28332
all 28333
= 8753 4783
imp 28335 89
all 28336
imp 28337 89
imp 28338 89
imp 15658 28339
imp 28340 89
imp 28341 89
imp 15887 28342
imp 28343 89
imp 28344 89
all 28345
imp 28346 89
imp 14098 28347
imp 15322 28348
imp 28349 89
imp 16137 28350
imp 28351 89
imp 28352 89
imp 15873 28353
imp 28354 89
imp 15932 4852
imp 745 28356
imp 28355 28357
imp 14098 28358
all 28359
all 28360
imp 16059 734
imp 745 28362
imp 27662 28363
imp 730 28364
all 28365
all 28366
all 28367
spec 1694 496 6063
spec 28368 142 28369
spec 28361 127 28370
spec 28334 127 28371
spec 28316 1 28372
imp 18925 89
= 2 261
imp 28375 89
all 28376
imp 28377 89
spec 16235 142 16236
spec 112 142 6063
mp 28378 28379 28380
imp 1110 489
= 246 1605
imp 28383 89
all 28384
imp 28385 89
imp 28386 89
imp 1407 28387
imp 28388 89
imp 28389 89
imp 15546 28390
imp 28391 89
imp 28392 89
all 28393
imp 28394 89
imp 1404 28395
imp 5142 28396
imp 28397 89
imp 28382 28398
imp 28399 89
imp 28400 89
imp 15532 28401
imp 28402 89
= 246 2136
imp 28404 89
all 28405
imp 28406 89
imp 28407 89
imp 1407 28408
imp 28409 89
imp 28410 89
imp 15777 28411
imp 28412 89
imp 28413 89
all 28414
imp 28415 89
imp 1404 28416
imp 5212 28417
imp 28418 89
imp 4679 28419
imp 28420 89
imp 28421 89
imp 15757 28422
imp 28423 89
imp 28424 206
spec 4702 496 6063
spec 28425 127 28426
imp 206 2134
= 184 2136
imp 28429 89
all 28430
imp 28431 89
imp 28432 89
imp 219 28433
imp 28434 89
imp 28435 89
imp 5270 28436
imp 28437 89
imp 28438 89
all 28439
imp 28440 89
imp 659 28441
imp 5212 28442
imp 28443 89
imp 28428 28444
imp 28445 89
imp 28446 89
imp 5256 28447
imp 28448 89
subst 28449 142 0 6063 6063
mp 28403 28427 28450
mp 489 6063 28451
intro 28452
subst 206 0 142 6063 16241
mp 2134 28453 28454
intro 28455
mp 28374 28381 28456
mp 1583 28373 28457
mp 28287 28458 6063
spec 107 127 6063
mp 16586 28459 28460
mp 4812 28461 6063
mp 1651 28266 28462
mp 27824 28155 28463
mp 27737 27819 28464
mp 2059 6063 28465
intro 28466
gen 28467
mp 27726 27731 28468
intro 28469
dne 28470
mp 136 6063 28471
intro 28472
subst 2277 17 0 6063 8010
subst 219 0 17 28474 17112
mp 136 6063 28475
intro 28476
mp 1951 28473 28477
intro 28478
dne 28479
mp 136 27724 28480
imp 5354 89
all 28482
spec 27729 1 27730
= 128 261
imp 28485 89
all 28486
imp 28487 89
imp 4947 28488
imp 14519 28489
imp 28308 28490
imp 5212 28491
imp 15405 4884
imp 15777 28493
imp 28329 28494
imp 15222 28495
all 28496
imp 4852 745
imp 15932 28498
imp 28355 28499
imp 15322 28500
all 28501
all 28502
spec 27970 142 27971
spec 28503 127 28504
spec 28497 5 28505
spec 28492 1 28506
mp 5142 28507 6063
mp 28287 28508 6063
mp 5354 28509 6063
mp 28157 6063 6063
intro 28511
intro 28512
mp 28159 28260 28513
intro 28514
dne 28515
= 27835 517
imp 28517 89
all 28518
imp 28519 89
+ 522 27833
= 17 28521
imp 28522 89
all 28523
imp 28524 89
imp 28525 89
imp 28520 28526
imp 28527 89
imp 28528 89
imp 4837 28529
imp 28530 89
imp 28531 89
imp 393 28532
imp 28533 89
imp 28534 89
all 28535
imp 28536 89
imp 28537 89
all 28538
imp 28539 89
imp 16151 15658
imp 16586 28541
imp 27878 28542
imp 15763 28543
imp 15777 15781
imp 16409 28545
imp 27939 28546
imp 15918 28547
all 28548
imp 15932 15936
imp 745 28550
imp 27958 28551
imp 18642 28552
all 28553
all 28554
spec 28368 491 28369
spec 28555 17 28556
spec 28549 17 28557
spec 28544 2013 28558
= 0 491
imp 28560 89
= 2 496
imp 28562 89
all 28563
imp 28564 89
spec 16235 491 16236
spec 112 491 6063
mp 28565 28566 28567
subst 206 0 491 6063 16241
mp 15639 6063 28569
intro 28570
mp 28561 28568 28571
mp 14098 28559 28572
mp 16164 28573 6063
spec 107 17 6063
mp 16576 28574 28575
imp 858 14505
all 28577
all 28578
* 992 142
s 28580
+ 28581 1
= 28582 7596
imp 28583 89
all 28584
imp 28585 89
+ 7601 28580
= 17 28587
imp 28588 89
all 28589
imp 28590 89
imp 28591 89
imp 28586 28592
imp 28593 89
imp 28594 89
imp 28579 28595
imp 28596 89
imp 28597 89
imp 393 28598
imp 28599 89
imp 28600 89
all 28601
imp 28602 89
imp 28603 89
all 28604
imp 28605 89
mp 27740 6063 6063
intro 28607
intro 28608
mp 27747 6063 28609
intro 28610
dne 28611
imp 27744 89
imp 906 89
imp 28614 734
spec 221 17 6063
spec 28615 398 28616
mp 27745 6063 6063
intro 28618
intro 28619
mp 27747 6063 28620
intro 28621
dne 28622
mp 27744 28623 6063
mp 487 6063 28624
intro 28625
mp 28613 28617 28626
mp 12918 28612 28627
+ 2720 491
= 184 28629
imp 28630 89
all 28631
imp 28632 89
imp 28633 14505
all 28634
all 28635
* 23908 5
s 28637
= 27979 28638
imp 28639 89
all 28640
imp 28641 89
* 1 28638
+ 28643 17559
= 17 28644
imp 28645 89
all 28646
imp 28647 89
imp 28648 89
imp 28642 28649
imp 28650 89
imp 28651 89
imp 28636 28652
imp 28653 89
imp 28654 89
imp 393 28655
imp 28656 89
imp 28657 89
all 28658
imp 28659 89
imp 28660 89
all 28661
imp 28662 89
imp 14519 28663
spec 28046 5 28151
spec 28664 1 28665
mp 5354 28666 6063
subst 28606 27738 17 28628 28667
mp 28540 28576 28668
mp 27824 28516 28669
mp 1651 28510 28670
mp 26959 6063 28671
intro 28672
gen 28673
mp 28483 28484 28674
intro 28675
dne 28676
mp 693 6063 28677
intro 28678
spec 112 17 6063
subst 734 0 1 26915 28680
mp 693 6063 28681
intro 28682
mp 207 28679 28683
intro 28684
dne 28685
mp 693 28481 28686
intro 28687
imp 9242 89
imp 28689 27068
spec 257 491 6063
spec 28690 51 28691
mp 27720 28692 6063
mp 4782 28688 28693
mp 2502 6063 28694
intro 28695
mp 4885 6063 6063
intro 28697
intro 28698
mp 4887 6063 28699
intro 28700
dne 28701
imp 4848 16282
imp 28703 89
imp 28704 89
all 28705
imp 28706 89
imp 1404 28707
imp 4782 28708
imp 28709 89
imp 1696 28710
imp 28711 89
imp 28712 89
imp 4834 28713
imp 28714 89
imp 15654 28390
imp 28716 89
imp 28717 89
all 28718
imp 28719 89
imp 1404 28720
imp 5142 28721
imp 28722 89
imp 4679 28723
imp 28724 89
imp 28725 89
imp 15638 28726
imp 28727 89
imp 28728 206
spec 4702 491 6063
spec 28729 5 28730
imp 206 1209
= 184 1605
imp 28733 89
all 28734
imp 28735 89
imp 28736 89
imp 219 28737
imp 28738 89
imp 28739 89
imp 16151 28740
imp 28741 89
imp 28742 89
all 28743
imp 28744 89
imp 659 28745
imp 5142 28746
imp 28747 89
imp 28732 28748
imp 28749 89
imp 28750 89
imp 16136 28751
imp 28752 89
subst 28753 398 0 6063 6063
mp 28715 28731 28754
subst 476 5 0 28755 17110
subst 15405 0 5 28756 16238
mp 4884 28702 28757
subst 460 1 0 28758 7546
imp 4812 16282
imp 28760 89
imp 28761 89
all 28762
imp 28763 89
imp 1404 28764
imp 4782 28765
imp 28766 89
imp 17117 28767
imp 28768 89
imp 28769 89
imp 4778 28770
imp 28771 89
spec 28729 17 28730
imp 206 489
imp 15546 28740
imp 28775 89
imp 28776 89
all 28777
imp 28778 89
imp 659 28779
imp 5142 28780
imp 28781 89
imp 28774 28782
imp 28783 89
imp 28784 89
imp 15532 28785
imp 28786 89
= 4761 0
imp 28788 89
imp 4760 28789
imp 28790 89
imp 28791 89
all 28792
imp 28793 89
imp 1583 28794
imp 28795 89
imp 2135 28796
imp 28797 89
= 27820 0
imp 28799 89
imp 4909 28800
imp 28801 89
imp 28802 89
all 28803
imp 28804 89
imp 4905 28805
imp 28806 89
imp 15387 28807
imp 28808 89
imp 28809 206
spec 4731 142 6063
spec 28810 127 28811
= 28160 5
imp 28813 89
imp 4909 28814
imp 28815 89
imp 28816 89
all 28817
imp 28818 89
imp 4905 28819
imp 28820 89
imp 16392 28821
imp 28822 89
subst 28823 398 0 6063 6063
mp 28798 28812 28824
subst 28787 127 0 28825 6063
mp 28772 28773 28826
subst 7934 0 1 28759 28827
mp 2502 6063 28828
intro 28829
mp 17031 28696 28830
intro 28831
dne 28832
mp 2502 6063 28833
intro 28834
imp 15679 206
imp 14488 28836
= 422 2136
imp 28838 89
all 28839
imp 28840 89
imp 28841 89
imp 693 28842
imp 28843 89
imp 28844 89
imp 15777 28845
imp 28846 89
imp 28847 89
all 28848
imp 28849 89
imp 655 28850
imp 5212 28851
imp 28852 89
imp 1153 28853
imp 28854 89
imp 28855 89
imp 15757 28856
imp 28857 89
imp 28858 206
imp 5158 28859
all 28860
spec 1689 491 6063
spec 28861 398 28862
spec 28837 5 28863
mp 4777 28864 6063
mp 4874 28865 6063
subst 476 5 0 28866 17110
subst 15405 0 5 28867 16238
mp 4884 28702 28868
subst 460 1 0 28869 7546
imp 15654 28274
imp 28871 89
imp 28872 89
all 28873
imp 28874 89
imp 1583 28875
imp 5142 28876
imp 28877 89
imp 5499 28878
imp 28879 89
imp 28880 89
imp 15638 28881
imp 28882 89
imp 28883 206
imp 14488 28884
spec 28861 127 28862
spec 28885 17 28886
mp 4777 28887 6063
mp 4833 28888 6063
subst 7934 0 1 28870 28889
mp 2502 6063 28890
intro 28891
mp 27720 28835 28892
intro 28893
dne 28894
intro 28895
intro 28896
intro 28897
intro 28898
intro 28899
gen 28900
gen 28901
gen 28902
gen 28903
gen 28904
gen 28905
gen 28906
gen 28907
mp 4901 27719 28908
intro 28909
imp 487 1110
* 17 0
+ 28912 1
= 28913 0
imp 28914 89
imp 785 28915
imp 28916 89
imp 28917 89
all 28918
imp 28919 89
imp 655 28920
imp 28921 89
imp 28911 28922
imp 28923 89
= 2457 0
imp 28925 89
imp 2456 28926
imp 28927 89
imp 28928 89
all 28929
imp 28930 89
imp 840 28931
imp 28932 89
imp 1210 28933
imp 28934 89
= 4471 0
imp 28936 89
imp 2456 28937
imp 28938 89
imp 28939 89
all 28940
imp 28941 89
imp 840 28942
imp 28943 89
imp 4470 28944
imp 28945 89
imp 28946 119
imp 28935 28947
= 162 0
imp 28949 89
imp 2496 28950
imp 28951 89
imp 28952 89
all 28953
imp 28954 89
imp 730 28955
imp 28956 89
imp 490 28957
imp 28958 89
imp 489 206
= 2497 0
imp 28961 89
imp 2496 28962
imp 28963 89
imp 28964 89
all 28965
imp 28966 89
imp 730 28967
imp 28968 89
imp 28960 28969
imp 28970 89
imp 28971 119
imp 28959 28972
all 28973
all 28948
all 28975
spec 4717 0 6063
spec 28976 5 28977
spec 28974 1 28978
spec 28948 0 28979
mp 4729 28980 6063
intro 16241
mp 28911 6063 28982
+ 7036 0
= 28984 0
imp 28985 89
imp 655 28986
imp 28987 89
spec 28918 0 6063
mp 655 6063 6063
+ 28912 0
= 28991 1
+ 0 0
+ 1 0
= 28991 28994
mul0 5
law 28996
refl 28984
law 28998
subst 28995 7036 0 28997 28999
subst 28992 28993 0 26255 29000
mp 28985 28990 29001
intro 29002
mp 28988 28989 29003
intro 29004
intro 29005
mp 28921 28983 29006
intro 29007
mp 28924 28981 29008
intro 29009
gen 29010
gen 29011
mp 4732 28910 29012
intro 29013
mp 2465 6063 6063
intro 29015
intro 29016
mp 2467 6063 29017
intro 29018
dne 29019
= 0 17
imp 29021 89
= 2 127
imp 29023 89
all 29024
imp 29025 89
spec 16235 17 16236
mp 29026 29027 28680
subst 206 0 17 6063 16241
mp 1209 6063 29029
intro 29030
mp 29022 29028 29031
mp 840 29020 29032
= 162 261
imp 29034 89
imp 2496 29035
imp 29036 89
imp 29037 89
all 29038
imp 29039 89
imp 730 29040
imp 29041 89
imp 490 29042
mp 29041 6063 6063
intro 29044
intro 29045
mp 29043 6063 29046
intro 29047
dne 29048
= 0 127
imp 29050 89
= 2 142
imp 29052 89
all 29053
imp 29054 89
spec 16235 127 16236
spec 112 127 6063
mp 29055 29056 29057
subst 206 0 127 6063 16241
mp 489 6063 29059
intro 29060
mp 29051 29058 29061
mp 730 29049 29062
= 127 17
imp 29064 202
+ 2487 5
= 29066 261
imp 29067 89
imp 858 29068
imp 29069 89
= 422 398
imp 29071 89
all 29072
imp 29073 89
+ 2815 17
= 29075 398
imp 29076 89
imp 29074 29077
imp 29078 89
= 4988 398
imp 29080 89
imp 4760 29081
imp 29082 89
= 142 127
imp 29084 2503
imp 29085 89
imp 29083 29086
imp 29079 29087
= 260 491
imp 29089 89
all 29090
imp 29091 89
+ 2856 127
= 29093 491
imp 29094 89
imp 29092 29095
imp 29096 89
= 27820 491
imp 29098 89
imp 4909 29099
imp 29100 89
= 261 5
imp 7934 89
imp 29102 29103
imp 29104 89
imp 29101 29105
imp 29097 29106
all 29107
= 422 496
imp 29109 89
all 29110
imp 29111 89
+ 4386 17
= 29113 496
imp 29114 89
imp 29112 29115
imp 29116 89
= 4590 496
imp 29118 89
imp 4560 29119
imp 29120 89
= 398 5
imp 29122 2503
imp 29123 89
imp 29121 29124
imp 29117 29125
all 29126
all 29127
= 422 992
imp 29129 89
all 29130
imp 29131 89
+ 27833 17
= 29133 992
imp 29134 89
imp 29132 29135
imp 29136 89
= 28207 992
imp 29138 89
imp 27068 29139
imp 29140 89
imp 29141 2505
imp 29137 29142
all 29143
all 29144
all 29145
= 2488 1604
imp 29147 89
imp 2486 29148
imp 29149 89
= 2497 1604
imp 29151 89
imp 2496 29152
imp 29153 89
imp 29154 2505
imp 29150 29155
all 29156
all 29157
all 29158
all 29159
spec 2512 261 6063
spec 29160 142 29161
spec 29146 127 29162
spec 29128 5 29163
spec 29108 17 29164
spec 29088 1 29165
mp 29070 29166 6063
mp 29037 29167 6063
mp 29064 6063 6063
intro 29169
intro 29170
mp 29065 29168 29171
intro 29172
dne 29173
intro 29174
mp 29034 6063 6063
intro 29176
intro 29177
mp 29036 6063 29178
intro 29179
dne 29180
mp 29034 29175 29181
intro 29182
mp 2496 6063 6063
intro 29184
intro 29185
mp 29036 6063 29186
intro 29187
dne 29188
mp 2496 29183 29189
intro 29190
mp 29037 29191 6063
mp 29064 6063 29192
intro 29193
gen 29194
mp 29039 29063 29195
intro 29196
dne 29197
intro 29198
mp 2458 6063 6063
intro 29200
intro 29201
mp 2460 6063 29202
intro 29203
dne 29204
mp 2458 29199 29205
intro 29206
mp 2456 6063 6063
intro 29208
intro 29209
mp 2460 6063 29210
intro 29211
dne 29212
mp 2456 29207 29213
intro 29214
mp 2461 29215 6063
mp 37 6063 29216
intro 29217
gen 29218
mp 2463 29033 29219
intro 29220
dne 29221
mp 119 6063 29222
intro 29223
mp 4470 6063 6063
intro 29225
intro 29226
mp 4711 6063 29227
intro 29228
dne 29229
mp 1209 29230 6063
subst 460 1 0 29231 7546
mp 1210 6063 6063
intro 29233
intro 29234
mp 2467 6063 29235
intro 29236
dne 29237
mp 1209 29238 6063
subst 2502 0 1 29232 29239
mp 119 6063 29240
intro 29241
mp 1951 29224 29242
intro 29243
dne 29244
intro 29245
intro 29246
gen 29247
gen 29248
gen 29249
gen 29250
mp 4718 29014 29251
intro 29252
mp 4697 6063 6063
intro 29254
intro 29255
mp 4699 6063 29256
intro 29257
dne 29258
mp 4679 6063 6063
intro 29260
intro 29261
mp 4696 29259 29262
intro 29263
dne 29264
mp 1110 29265 16241
intro 29266
gen 29267
gen 29268
mp 4703 29253 29269
intro 29270
imp 1735 89
imp 4632 89
imp 29273 734
spec 1198 17 6063
spec 29274 5 29275
imp 2010 14996
imp 1315 29277
imp 16387 29278
imp 1583 29279
imp 2176 29280
imp 5513 8975
imp 16361 29282
imp 16405 29283
imp 4905 29284
imp 2699 29285
all 29286
imp 15401 14806
imp 1735 29288
imp 16427 29289
imp 4548 29290
imp 4782 29291
all 29292
all 29293
imp 5354 4632
imp 1735 29295
imp 16454 29296
imp 730 29297
imp 5142 29298
all 29299
all 29300
all 29301
spec 4641 142 6063
spec 29302 127 29303
spec 29294 17 29304
spec 29287 5 29305
spec 29281 1 29306
mp 1596 29307 6063
spec 14126 1 14127
spec 14125 127 29309
imp 2010 659
imp 5513 659
all 29312
spec 1310 142 6063
spec 14123 142 14128
mp 6555 29315 14130
mp 1596 29316 6063
mp 1583 29314 29317
spec 29313 5 29318
spec 29311 1 29319
mp 1490 29320 6063
mp 659 29310 29321
mp 734 29322 6063
mp 730 29308 29323
mp 1673 29324 6063
mp 1735 29325 6063
mp 1490 29326 6063
mp 4632 16373 29327
mp 734 29328 6063
mp 16356 16357 29329
intro 29330
mp 29272 29276 29331
intro 29332
intro 29333
intro 29334
intro 29335
gen 29336
gen 29337
gen 29338
gen 29339
gen 29340
mp 4677 29271 29341
intro 29342
+ 17632 1
= 29344 17644
imp 29345 89
all 29346
imp 29347 89
= 19 150
imp 29349 89
all 29350
imp 29351 89
imp 29352 745
spec 181 1 6063
spec 180 5 29354
spec 29353 17 29355
= 174 17644
imp 29357 89
all 29358
imp 29359 89
= 29344 150
imp 29361 89
all 29362
imp 29363 89
+ 25019 1
= 29365 148
imp 29366 89
all 29367
imp 29368 89
= 149 5
imp 29370 89
all 29371
imp 29372 89
= 29365 5
imp 29374 89
all 29375
imp 29376 89
imp 29373 29377
imp 29369 29378
= 25162 17
imp 29380 89
all 29381
imp 29382 89
= 25162 5
imp 29384 89
all 29385
imp 29386 89
imp 123 29387
imp 29383 29388
all 29389
spec 140 42 6063
spec 29390 25 29391
spec 29379 17642 29392
= 42 25
imp 17633 29377
spec 125 42 6063
spec 29395 25 29396
= 1 150
refl 25
law 29399
subst 29398 25 42 25921 29400
mp 29394 29397 29401
mp 29364 29393 29402
= 143 17644
imp 29404 89
all 29405
imp 29406 89
= 149 261
imp 29408 89
all 29409
imp 29410 89
imp 7886 29373
imp 29411 29412
+ 1737 1
= 29414 17
imp 29415 89
all 29416
imp 29417 89
= 29414 5
imp 29419 89
all 29420
imp 29421 89
imp 123 29422
imp 29418 29423
all 29424
spec 140 25 6063
spec 29425 127 29426
spec 29413 17642 29427
mp 4662 29428 6063
= 127 17642
spec 7887 17642 7888
= 1 2812
mp 4654 6063 6063
intro 29433
intro 29434
mp 4657 6063 29435
intro 29436
dne 29437
= 128 150
imp 29439 89
all 29440
imp 29441 89
= 143 148
imp 29443 89
all 29444
imp 29445 89
imp 29373 906
imp 29446 29447
= 1597 17
imp 29449 89
all 29450
imp 29451 89
imp 123 7886
imp 29452 29453
all 29454
spec 140 17 6063
spec 29455 25 29456
spec 29448 127 29457
= 25 25
spec 29440 1 6063
mp 29459 29460 29400
intro 29461
mp 29442 29458 29462
mp 4662 29463 6063
mp 4652 29438 29464
refl 18
law 29466
subst 29432 18 127 29465 29467
subst 7409 18 17642 17672 29468
mp 29430 29431 29469
mp 29407 29429 29470
mp 29360 29403 29471
mp 29348 29356 29472
intro 29473
intro 29474
gen 29475
gen 29476
gen 29477
gen 29478
mp 4668 29343 29479
intro 29480
imp 1407 89
spec 257 1 6063
spec 256 0 29483
= 184 17
imp 29485 89
all 29486
imp 29487 89
spec 196 5 6063
= 422 142
imp 29490 89
all 29491
imp 29492 89
imp 906 5711
imp 29493 29494
= 260 17
imp 29496 89
all 29497
imp 29498 89
imp 123 4632
imp 29499 29500
all 29501
spec 140 6 6063
spec 29502 17 29503
spec 29495 5 29504
imp 4188 1042
all 29506
all 29507
= 1652 4193
imp 29509 89
all 29510
imp 29511 89
+ 4198 261
= 17 29513
imp 29514 89
all 29515
imp 29516 89
imp 29517 89
imp 29512 29518
imp 29519 89
imp 29520 89
imp 29508 29521
imp 29522 89
imp 29523 89
imp 393 29524
imp 29525 89
imp 29526 89
all 29527
imp 29528 89
imp 29529 89
all 29530
imp 29531 89
= 7 51
imp 29533 89
all 29534
imp 29535 89
imp 13990 4207
imp 29537 89
imp 29538 89
imp 393 29539
imp 29540 89
imp 29541 89
all 29542
imp 29543 89
imp 29544 89
all 29545
imp 29546 89
imp 29547 5711
imp 4188 29548
imp 1261 29549
imp 840 29550
imp 1203 29551
imp 4034 14996
imp 1735 29553
imp 26993 29554
imp 1583 29555
imp 2176 29556
all 29557
all 29558
= 1652 497
imp 29560 89
all 29561
imp 29562 89
imp 29563 89
imp 1651 29564
imp 29565 89
imp 29566 89
imp 2790 29567
imp 29568 89
imp 29569 89
all 29570
imp 29571 89
imp 730 29572
imp 2699 29573
imp 29574 89
imp 1603 29575
imp 29576 89
imp 29577 89
imp 2775 29578
imp 29579 89
imp 5513 4632
imp 1735 29581
imp 29580 29582
imp 730 29583
imp 2699 29584
all 29585
all 29586
all 29587
spec 4641 17 6063
spec 29588 5 29589
spec 29559 1 29590
spec 4638 51 29591
spec 29552 17 29592
mp 553 29593 6063
imp 906 659
imp 730 29595
spec 14126 17 14127
spec 29596 5 29597
spec 14123 17 14128
mp 6555 29599 14130
mp 553 29600 6063
mp 840 29598 29601
mp 132 29602 6063
mp 655 29594 29603
mp 1189 29604 6063
spec 190 1 6063
spec 189 0 29606
mp 1407 29607 6063
mp 29536 29605 29608
spec 4218 17 6063
mp 29532 29609 29610
mp 1009 29505 29611
mp 132 29612 6063
mp 29488 29489 29613
intro 29614
mp 29482 29484 29615
intro 29616
intro 29617
intro 29618
gen 29619
gen 29620
gen 29621
mp 4648 29481 29622
intro 29623
imp 5526 5518
imp 1583 29625
imp 2176 29626
= 422 497
imp 29628 89
all 29629
imp 29630 89
imp 29631 89
imp 693 29632
imp 29633 89
imp 29634 89
imp 15401 29635
imp 29636 89
imp 29637 89
all 29638
imp 29639 89
imp 655 29640
imp 2699 29641
imp 29642 89
imp 1153 29643
imp 29644 89
imp 29645 89
imp 15386 29646
imp 29647 89
imp 29648 29640
imp 655 29649
imp 2699 29650
all 29651
spec 1194 142 6063
spec 29652 127 29653
spec 29627 17 29654
mp 1596 29655 6063
mp 730 29656 6063
mp 1673 29657 6063
+ 399 1
= 29659 17
imp 29660 89
all 29661
imp 29662 89
= 4948 9214
imp 29664 89
all 29665
imp 29666 89
= 9415 5
imp 29668 89
all 29669
imp 29670 89
imp 29671 8975
imp 29667 29672
imp 123 14806
imp 17216 29674
all 29675
spec 140 259 6063
spec 29676 10704 29677
spec 29673 5 29678
mp 1656 29679 6063
imp 1999 1459
imp 29681 89
imp 29682 89
imp 393 29683
imp 29684 89
imp 29685 89
all 29686
imp 29687 89
imp 29688 89
all 29689
imp 29690 89
imp 6916 1620
all 29692
all 29693
= 14673 6922
imp 29695 89
all 29696
imp 29697 89
+ 6927 9420
= 17 29699
imp 29700 89
all 29701
imp 29702 89
imp 29703 89
imp 29698 29704
imp 29705 89
imp 29706 89
imp 29694 29707
imp 29708 89
imp 29709 89
imp 393 29710
imp 29711 89
imp 29712 89
all 29713
imp 29714 89
imp 29715 89
all 29716
imp 29717 89
imp 8394 2151
all 29719
all 29720
* 142 992
s 29722
+ 29723 1
= 29724 8400
imp 29725 89
all 29726
imp 29727 89
+ 8405 29722
= 17 29729
imp 29730 89
all 29731
imp 29732 89
imp 29733 89
imp 29728 29734
imp 29735 89
imp 29736 89
imp 29721 29737
imp 29738 89
imp 29739 89
imp 393 29740
imp 29741 89
imp 29742 89
all 29743
imp 29744 89
imp 29745 89
all 29746
imp 29747 89
imp 4434 29671
imp 29748 29749
imp 5390 29750
imp 4548 29751
imp 3744 2736
all 29753
all 29754
= 260 3750
imp 29756 89
all 29757
imp 29758 89
+ 3755 142
= 17 29760
imp 29761 89
all 29762
imp 29763 89
imp 29764 89
imp 29759 29765
imp 29766 89
imp 29767 89
imp 29755 29768
imp 29769 89
imp 29770 89
imp 393 29771
imp 29772 89
imp 29773 89
all 29774
imp 29775 89
imp 29776 89
all 29777
imp 29778 89
imp 2750 123
imp 29779 29780
imp 14802 29781
imp 14098 29782
all 29783
= 3088 127
imp 29785 89
all 29786
imp 29787 89
imp 8989 4798
all 29789
all 29790
= 260 9012
imp 29792 89
all 29793
imp 29794 89
+ 9017 142
= 17 29796
imp 29797 89
all 29798
imp 29799 89
imp 29800 89
imp 29795 29801
imp 29802 89
imp 29803 89
imp 29791 29804
imp 29805 89
imp 29806 89
imp 393 29807
imp 29808 89
imp 29809 89
all 29810
imp 29811 89
imp 29812 89
all 29813
imp 29814 89
imp 4848 123
imp 29815 29816
imp 29788 29817
imp 15763 29818
all 29819
all 29820
imp 16140 1560
imp 29822 89
imp 29823 89
imp 393 29824
imp 29825 89
imp 29826 89
all 29827
imp 29828 89
imp 29829 89
all 29830
imp 29831 89
imp 14519 123
imp 29832 29833
imp 147 29834
imp 15918 29835
all 29836
all 29837
all 29838
spec 1591 261 6063
spec 29839 282 29840
spec 29821 17 29841
spec 29784 10704 29842
spec 29752 5 29843
spec 14123 261 14128
mp 6555 29845 14130
mp 2176 29846 6063
mp 4905 29844 29847
mp 1315 29848 6063
= 14704 8400
imp 29850 89
all 29851
imp 29852 89
+ 8405 14702
= 17 29854
imp 29855 89
all 29856
imp 29857 89
imp 29858 89
imp 29853 29859
imp 29860 89
imp 29861 89
imp 29721 29862
imp 29863 89
imp 29864 89
imp 393 29865
imp 29866 89
imp 29867 89
all 29868
imp 29869 89
imp 29870 89
all 29871
imp 29872 89
imp 2165 29873
imp 1062 2736
all 29875
all 29876
* 127 1604
s 29878
+ 29879 1
= 29880 1071
imp 29881 89
all 29882
imp 29883 89
+ 1076 29878
= 17 29885
imp 29886 89
all 29887
imp 29888 89
imp 29889 89
imp 29884 29890
imp 29891 89
imp 29892 89
imp 29877 29893
imp 29894 89
imp 29895 89
imp 393 29896
imp 29897 89
imp 29898 89
all 29899
imp 29900 89
imp 29901 89
all 29902
imp 29903 89
imp 15401 29904
all 29905
spec 1099 261 6063
spec 29906 127 29907
spec 29874 1 29908
mp 1647 29909 6063
mp 29718 29849 29910
mp 29691 29911 6063
mp 29663 29680 29912
intro 29913
mp 1656 6063 6063
intro 29915
intro 29916
mp 1658 6063 29917
intro 29918
dne 29919
mp 1656 29914 29920
intro 29921
mp 1651 6063 6063
intro 29923
intro 29924
mp 1658 6063 29925
intro 29926
dne 29927
mp 1651 29922 29928
intro 29929
mp 1659 6063 6063
intro 29931
intro 29932
mp 1661 6063 29933
intro 29934
dne 29935
mp 1659 29930 29936
intro 29937
mp 1647 6063 6063
intro 29939
intro 29940
mp 1661 6063 29941
intro 29942
dne 29943
mp 1647 29938 29944
intro 29945
mp 1662 29946 6063
mp 16361 6063 29947
intro 29948
gen 29949
mp 1664 29658 29950
intro 29951
dne 29952
intro 29953
intro 29954
intro 29955
intro 29956
intro 29957
gen 29958
gen 29959
gen 29960
gen 29961
gen 29962
mp 4642 29624 29963
intro 29964
imp 697 693
spec 221 5 6063
spec 29966 1 29967
mp 215 29968 6063
imp 4652 742
imp 147 206
imp 29971 89
imp 29970 29972
imp 29973 89
imp 29974 89
all 29975
imp 29976 89
spec 29975 1 6063
intro 6063
mp 4619 6063 29979
mp 132 6063 6063
intro 29981
dne 29982
intro 29983
mp 4620 29980 29984
intro 29985
mp 4623 29978 29986
intro 29987
mp 29977 6063 29988
intro 29989
gen 29990
mp 218 29969 29991
intro 29992
dne 29993
mp 4626 6063 29994
intro 29995
= 28994 5
imp 219 29997
imp 123 1110
imp 29999 89
imp 29998 30000
imp 30001 89
spec 4624 0 6063
+ 5 0
= 30004 1
spec 229 1 6063
spec 228 5 30006
mp 219 30007 6063
mp 123 30008 6063
add0 1
law 30010
subst 30005 1 5 30009 30011
intro 30012
mp 29998 6063 30013
mp 29999 30014 28982
intro 30015
mp 30002 30003 30016
intro 30017
mp 4626 6063 30018
intro 30019
mp 215 29996 30020
intro 30021
dne 30022
gen 30023
gen 30024
mp 4628 29965 30025
intro 30026
s 4602
+ 30028 1
= 30029 5
imp 30030 89
all 30031
imp 30032 89
imp 30033 89
s 23456
+ 30035 1
= 30036 5
imp 30037 89
all 30038
imp 30039 89
imp 30040 89
= 8 23456
imp 30042 89
all 30043
imp 30044 89
imp 30041 30045
s 18
spec 1198 30047 6063
spec 30046 1 30048
= 4948 398
imp 30050 89
all 30051
imp 30052 89
spec 196 261 6063
* 491 30028
+ 30055 1
= 30056 398
imp 30057 89
all 30058
imp 30059 89
= 4948 30055
imp 30061 89
all 30062
imp 30063 89
* 496 30035
= 3088 30065
imp 30066 89
all 30067
imp 30068 89
+ 30065 1
= 30070 5
imp 30071 89
all 30072
imp 30073 89
imp 30074 14806
imp 30069 30075
= 4853 17
imp 30077 89
all 30078
imp 30079 89
imp 123 13320
imp 30080 30081
all 30082
s 30047
* 398 30084
spec 140 262 6063
spec 30083 30085 30086
spec 30076 261 30087
s 4550
+ 30089 1
= 30090 30055
imp 30091 89
all 30092
imp 30093 89
= 4948 30089
imp 30095 89
all 30096
imp 30097 89
s 3221
= 3088 30099
imp 30100 89
all 30101
imp 30102 89
+ 30099 1
= 30104 5
imp 30105 89
all 30106
imp 30107 89
imp 30108 14806
imp 30103 30109
spec 30083 30035 30086
spec 30110 30085 30111
= 3088 6
imp 30113 89
all 30114
imp 30115 89
imp 6136 30116
spec 190 261 6063
spec 30117 23456 30118
mp 4554 30119 6063
mp 30098 30112 30120
+ 262 259
+ 30122 1
= 30123 30055
imp 30124 89
all 30125
imp 30126 89
= 30090 30122
imp 30128 89
all 30129
imp 30130 89
+ 1058 262
= 30104 30132
imp 30133 89
all 30134
imp 30135 89
+ 30132 1
= 30137 5
imp 30138 89
all 30139
imp 30140 89
imp 30141 30108
imp 30136 30142
s 2827
+ 30144 1
= 30145 17
imp 30146 89
all 30147
imp 30148 89
= 30145 5
imp 30150 89
all 30151
imp 30152 89
imp 123 30153
imp 30149 30154
all 30155
+ 259 282
spec 140 30035 6063
spec 30156 30157 30158
spec 30143 30085 30159
= 30035 30157
= 30089 1
imp 30162 30108
spec 125 30035 6063
spec 30163 30157 30164
+ 51 25816
= 1 30122
= 30122 1
+ 51 127
+ 25869 30169
+ 51 261
+ 30171 25869
= 30172 1
+ 142 30169
+ 51 30174
+ 261 25869
+ 51 30176
= 30177 246
= 30176 1
+ 51 17596
+ 51 4549
= 30181 246
refl 30180
law 30183
subst 30182 17596 25590 25790 30184
spec 25716 127 25722
subst 30179 30180 25816 30185 30186
refl 30175
law 30188
subst 30178 30174 25816 30187 30189
+ 30171 1
= 30191 25715
+ 10742 1
= 30193 25825
all 30194
spec 23 51 6063
spec 30195 142 30196
spec 30192 30169 30197
subst 30173 30175 30166 30190 30198
+ 25869 282
+ 30171 259
= 30201 30191
= 259 1
+ 127 51
= 143 25254
spec 15 127 6063
spec 30205 51 30206
= 1 25872
= 25872 1
+ 127 0
s 30210
+ 142 0
s 30212
= 30213 208
add0 127
law 30215
refl 30211
law 30217
subst 30214 30210 127 30216 30218
addS 127 0
law 30220
subst 30209 30211 282 30219 30221
refl 30204
law 30223
subst 30208 30204 282 30222 30224
subst 30203 30204 30169 30207 30225
refl 30200
law 30227
subst 30202 282 30169 30226 30228
+ 1 259
= 30122 30230
= 262 1
= 1 25874
= 25874 1
+ 261 0
s 30235
= 30236 208
add0 142
law 30238
refl 30213
law 30240
subst 30237 30212 142 30239 30241
addS 142 0
law 30243
subst 30234 30213 259 30242 30244
refl 25872
law 30246
subst 30233 25872 259 30245 30247
subst 30232 25872 25869 25877 30248
refl 30157
law 30250
subst 30231 259 25869 30249 30251
subst 30168 30200 30170 30229 30252
subst 30168 30170 30166 30199 30253
subst 30167 30157 30166 30254 30251
+ 25816 51
+ 25819 51
= 30257 1
+ 51 25866
+ 51 25867
= 30260 246
refl 30259
law 30262
subst 30261 25866 25816 25883 30263
+ 25819 1
+ 51 25728
= 30265 30266
spec 30195 25590 30196
spec 30267 51 30268
subst 30258 30259 30166 30264 30269
s 25816
= 1 30257
+ 25816 0
s 30273
+ 25819 0
s 30275
= 30276 208
add0 25816
law 30278
refl 30274
law 30280
subst 30277 30273 25816 30279 30281
addS 25816 0
law 30283
subst 30258 30274 30271 30282 30284
refl 30256
law 30286
subst 30272 30256 30271 30285 30287
= 30089 208
refl 30035
law 30290
subst 30289 23456 25816 25907 30291
subst 30162 30271 30256 30288 30292
subst 30162 30256 30166 30270 30293
subst 30162 30166 30157 30255 30294
mp 30161 30165 30295
mp 30131 30160 30296
* 491 282
* 491 183
+ 30298 30299
+ 30300 1
= 30301 30055
imp 30302 89
all 30303
imp 30304 89
= 30123 30300
imp 30306 89
all 30307
imp 30308 89
* 496 259
* 496 282
+ 30310 30311
= 30137 30312
imp 30313 89
all 30314
imp 30315 89
+ 30312 1
= 30317 5
imp 30318 89
all 30319
imp 30320 89
imp 30321 30141
imp 30316 30322
+ 2026 1058
+ 30324 1
= 30325 17
imp 30326 89
all 30327
imp 30328 89
= 30325 5
imp 30330 89
all 30331
imp 30332 89
imp 123 30333
imp 30329 30334
all 30335
* 398 183
* 398 6
+ 30337 30338
spec 140 30157 6063
spec 30336 30339 30340
spec 30323 30085 30341
= 260 30299
imp 30343 89
all 30344
imp 30345 89
= 1652 30298
imp 30347 89
all 30348
imp 30349 89
= 4948 30310
imp 30351 89
all 30352
imp 30353 89
+ 30310 5
= 30137 30355
imp 30356 89
all 30357
imp 30358 89
imp 14996 30359
imp 30354 30360
* 992 262
= 3088 30362
imp 30363 89
all 30364
imp 30365 89
+ 2026 17
+ 30367 1
+ 30362 5
= 30368 30369
imp 30370 89
all 30371
imp 30372 89
imp 123 30373
imp 30366 30374
all 30375
= 4853 127
imp 30377 89
all 30378
imp 30379 89
+ 1798 17
+ 30381 1
= 30382 150
imp 30383 89
all 30384
imp 30385 89
imp 123 30386
imp 30380 30387
all 30388
all 30389
spec 159 259 6063
spec 30390 30337 30391
spec 30376 282 30392
spec 30361 30338 30393
= 28207 398
imp 30395 89
imp 27068 30396
imp 30397 89
imp 30398 89
all 30399
imp 30400 89
imp 14098 30401
imp 30402 89
imp 15640 30403
imp 30404 89
* 496 6
= 4948 30406
imp 30407 89
all 30408
imp 30409 89
imp 30405 30410
imp 14098 30411
= 2263 491
imp 30413 89
imp 785 30414
imp 30415 89
imp 30416 89
all 30417
imp 30418 89
imp 655 30419
imp 30420 89
imp 1153 30421
imp 30422 89
= 3088 4520
imp 30424 89
all 30425
imp 30426 89
imp 30423 30427
imp 655 30428
all 30429
spec 4528 142 6063
spec 30430 398 30431
spec 30412 17 30432
mp 4548 30433 6063
mp 4573 30434 6063
mp 30350 30394 30435
= 28207 261
imp 30437 89
imp 27068 30438
imp 30439 89
imp 30440 89
all 30441
imp 30442 89
imp 14098 30443
imp 30444 89
imp 15640 30445
imp 30446 89
= 1652 30406
imp 30448 89
all 30449
imp 30450 89
imp 30447 30451
imp 14098 30452
= 2263 398
imp 30454 89
imp 785 30455
imp 30456 89
imp 30457 89
all 30458
imp 30459 89
imp 655 30460
imp 30461 89
imp 1153 30462
imp 30463 89
= 4948 4520
imp 30465 89
all 30466
imp 30467 89
imp 30464 30468
imp 655 30469
all 30470
spec 4528 127 6063
spec 30471 398 30472
spec 30453 5 30473
mp 4548 30474 6063
mp 4587 30475 6063
mp 30346 30436 30476
mp 30309 30342 30477
= 30339 30085
= 30300 1
imp 30480 30321
spec 125 30339 6063
spec 30481 30085 30482
+ 398 398
+ 9458 30484
+ 399 30485
= 1 30055
= 30055 1
+ 51 17642
+ 51 30489
* 398 30490
+ 51 17644
+ 51 30492
* 491 30493
= 30494 1
+ 9458 398
+ 399 30496
+ 398 30497
+ 9489 491
+ 9214 30499
+ 491 30500
= 30501 1
+ 398 30496
+ 399 30503
+ 491 30499
+ 9214 30505
= 30506 9415
+ 9489 1
+ 491 30508
+ 9489 2713
= 30509 30510
+ 496 8
+ 5 4773
= 30512 30513
all 30514
spec 34 398 6063
spec 30515 9458 30516
spec 30511 398 30517
refl 30504
law 30519
subst 30507 30503 30485 30518 30520
+ 491 9415
+ 9214 2713
= 30522 30523
spec 30515 399 30516
spec 30524 30496 30525
subst 30502 30504 30486 30521 30526
* 398 51
* 398 30489
+ 30528 30529
* 491 51
* 491 30492
+ 30531 30532
= 30533 1
+ 398 30529
+ 491 30532
= 30536 2713
= 30532 1
+ 399 9458
+ 398 30539
+ 9214 9489
+ 491 30541
= 30542 1
+ 398 9458
+ 399 30544
+ 491 9489
+ 9214 30546
= 30547 9415
spec 13504 9458 13505
refl 30545
law 30550
subst 30548 30544 30496 30549 30551
spec 30524 9458 30525
subst 30543 30545 30497 30552 30553
* 398 17642
+ 30528 30555
* 491 17644
+ 30531 30557
= 30558 1
+ 398 30555
+ 491 30557
= 30561 2713
= 30557 1
+ 14807 12905
+ 4575 4561
= 30565 1
+ 399 12905
+ 9214 4561
= 30568 9415
= 2758 13430
spec 66 398 6063
spec 30570 17 30571
refl 30567
law 30573
subst 30569 12905 9458 30572 30574
+ 1 4561
= 30565 30576
spec 30570 5 30571
refl 30564
law 30579
subst 30577 14807 399 30578 30580
subst 30566 30567 30539 30575 30581
* 491 25
+ 4575 2758
= 30583 30584
* 496 8
+ 6737 14427
= 30586 30587
all 30588
spec 74 398 6063
spec 30589 5 30590
spec 30585 17 30591
subst 30563 30564 30539 30582 30592
refl 30560
law 30594
subst 30562 30555 30539 30593 30595
+ 1 30557
= 30558 30597
spec 53 398 6063
refl 30556
law 30600
subst 30598 30528 398 30599 30601
subst 30559 30560 30540 30596 30602
* 491 246
+ 30531 2758
= 30604 30605
spec 30589 51 30590
spec 30606 17642 30607
subst 30538 30556 30540 30603 30608
subst 30538 30540 30497 30554 30609
refl 30535
law 30611
subst 30537 30529 30497 30610 30612
+ 1 30532
= 30533 30614
refl 30530
law 30616
subst 30615 30528 398 30599 30617
subst 30534 30535 30498 30613 30618
spec 30606 30489 30607
subst 30495 30530 30498 30619 30620
subst 30495 30498 30486 30527 30621
= 30055 2758
= 30028 1
+ 30489 51
+ 30492 51
= 30626 1
+ 17642 51
+ 51 30628
+ 17644 51
+ 51 30630
= 30631 246
= 30630 1
+ 51 17
+ 5 30634
spec 25630 17 25631
+ 5 26972
+ 17 30204
= 30638 25
spec 17670 51 17671
refl 30637
law 30641
subst 30639 26972 30634 30640 30642
spec 22341 51 22342
subst 30633 30637 30635 30643 30644
subst 30633 30635 30489 30636 30645
refl 30629
law 30647
subst 30632 30628 30489 30646 30648
+ 30492 1
+ 51 22339
= 30650 30651
spec 30195 17642 30196
spec 30652 51 30653
subst 30627 30629 30490 30649 30654
s 30489
= 1 30626
+ 30489 0
s 30658
+ 30492 0
s 30660
= 30661 208
add0 30489
law 30663
refl 30659
law 30665
subst 30662 30658 30489 30664 30666
addS 30489 0
law 30668
subst 30627 30659 30656 30667 30669
refl 30625
law 30671
subst 30657 30625 30656 30670 30672
= 30028 208
= 4602 1
s 17642
= 1 30630
+ 17642 0
s 30678
+ 17644 0
s 30680
= 30681 208
add0 17642
law 30683
refl 30679
law 30685
subst 30682 30678 17642 30684 30686
addS 17642 0
law 30688
subst 30633 30679 30676 30687 30689
refl 30628
law 30691
subst 30677 30628 30676 30690 30692
= 4602 208
refl 30047
law 30695
subst 30694 18 17642 17672 30696
subst 30675 30676 30628 30693 30697
subst 30675 30628 30489 30646 30698
refl 30084
law 30700
subst 30674 30047 30489 30699 30701
subst 30624 30656 30625 30673 30702
subst 30624 30625 30490 30655 30703
refl 30085
law 30705
subst 30623 30084 30490 30704 30706
subst 30488 30491 30486 30622 30707
subst 30487 30085 30486 30708 30706
+ 399 398
+ 30496 30710
+ 9214 491
+ 30499 30712
= 30713 1
+ 399 30484
+ 9458 30715
+ 9489 9415
+ 9214 30508
= 30717 30718
* 142 496
+ 30720 8
+ 30720 1
+ 5 30722
= 30721 30723
all 30724
spec 34 9458 6063
spec 30725 399 30726
spec 30719 30484 30727
+ 398 30710
+ 9458 30729
+ 491 30712
+ 9489 30731
= 30732 30508
spec 30524 398 30525
refl 30730
law 30735
subst 30733 30729 30715 30734 30736
+ 30499 1
= 30738 30510
+ 30720 5
+ 30740 1
= 30741 30721
all 30742
spec 23 9458 6063
spec 30743 398 30744
spec 30739 30710 30745
subst 30714 30730 30716 30737 30746
subst 30714 30716 30486 30728 30747
+ 30496 30338
+ 30499 30299
= 30750 30738
= 30299 1
* 398 10742
* 491 30634
= 30754 1
+ 398 399
spec 13504 399 13505
+ 30528 14807
+ 30531 4575
= 30759 1
+ 398 14807
+ 491 4575
= 30762 2713
refl 30761
law 30764
subst 30763 14807 399 30578 30765
+ 1 4575
= 30759 30767
refl 30758
law 30769
subst 30768 30528 398 30599 30770
subst 30760 30761 30756 30766 30771
spec 30606 5 30607
subst 30755 30758 30756 30772 30773
subst 30755 30756 30710 30757 30774
= 30299 2758
= 183 1
= 26972 1
s 30004
+ 17 0
s 30780
= 30781 208
add0 5
law 30783
refl 30779
law 30785
subst 30782 30004 5 30784 30786
addS 5 0
law 30788
subst 30778 30779 6 30787 30789
subst 26973 25597 6 30790 26978
subst 30777 25597 10742 26976 30791
refl 30338
law 30793
subst 30776 6 10742 30792 30794
subst 30752 30753 30710 30775 30795
refl 30749
law 30797
subst 30751 30338 30710 30796 30798
+ 1 30299
= 30300 30800
= 30298 1
* 398 30634
* 491 30169
= 30804 1
+ 30528 12905
+ 30531 4561
= 30807 1
+ 398 12905
+ 491 4561
= 30810 2713
refl 30809
law 30812
subst 30811 12905 9458 30572 30813
= 30807 30576
refl 30806
law 30816
subst 30815 30528 398 30599 30817
subst 30808 30809 30544 30814 30818
spec 30606 17 30607
subst 30805 30806 30544 30819 30820
subst 30805 30544 30496 30549 30821
= 30298 2758
= 282 1
= 1 30204
= 30204 1
= 30211 208
add0 17
law 30828
refl 30781
law 30830
subst 30827 30780 17 30829 30831
addS 17 0
law 30833
subst 30826 30781 183 30832 30834
refl 26972
law 30836
subst 30825 26972 183 30835 30837
subst 30824 26972 30634 30640 30838
refl 30337
law 30840
subst 30823 183 30634 30839 30841
subst 30802 30803 30496 30822 30842
refl 30339
law 30844
subst 30801 30337 30496 30843 30845
subst 30480 30749 30711 30799 30846
subst 30480 30711 30486 30748 30847
subst 30480 30486 30085 30709 30848
mp 30479 30483 30849
mp 30305 30478 30850
mp 30127 30297 30851
mp 30094 30121 30852
mp 30064 30088 30853
imp 30033 30060
imp 30060 30033
imp 30856 89
imp 30855 30857
= 9494 491
imp 30859 89
imp 27068 30860
imp 30861 89
imp 30862 89
all 30863
imp 30864 89
imp 14098 30865
imp 30866 89
imp 18076 30867
imp 30868 89
= 28207 491
imp 30870 89
all 30871
imp 30872 89
imp 219 30873
imp 30873 219
imp 30875 89
imp 30874 30876
imp 30877 89
imp 30869 30878
imp 14098 30879
= 9508 496
imp 30881 89
imp 27112 30882
imp 30883 89
imp 30884 89
all 30885
imp 30886 89
imp 15763 30887
imp 30888 89
imp 18249 30889
imp 30890 89
+ 6186 1
= 30892 496
imp 30893 89
all 30894
imp 30895 89
imp 219 30896
imp 30896 219
imp 30898 89
imp 30897 30899
imp 30900 89
imp 30891 30901
imp 15763 30902
all 30903
= 2457 992
imp 30905 89
imp 2456 30906
imp 30907 89
imp 30908 89
all 30909
imp 30910 89
imp 840 30911
imp 30912 89
imp 1210 30913
imp 30914 89
= 4471 992
imp 30916 89
all 30917
imp 30918 89
imp 219 30919
imp 30919 219
imp 30921 89
imp 30920 30922
imp 30923 89
imp 30915 30924
imp 840 30925
all 30926
all 30927
spec 4543 261 6063
spec 30928 398 30929
spec 30904 1 30930
spec 30880 30084 30931
mp 4548 30932 6063
mp 4601 30933 6063
mp 30855 6063 6063
intro 30935
intro 30936
mp 30858 30934 30937
intro 30938
dne 30939
mp 30033 30940 6063
mp 30060 30854 30941
mp 30053 30054 30942
intro 30943
mp 30034 30049 30944
intro 30945
intro 30946
intro 30947
intro 30948
intro 30949
gen 30950
gen 30951
gen 30952
gen 30953
gen 30954
gen 30955
gen 30956
mp 4618 30027 30957
intro 30958
all 2459
imp 30960 89
= 4471 719
imp 30962 89
all 30963
imp 30964 89
= 162 2487
imp 30966 89
all 30967
imp 30968 89
+ 2487 1
= 30970 5
imp 30971 89
all 30972
imp 30973 89
= 162 5
imp 30975 89
all 30976
imp 30977 89
imp 30974 30978
imp 30969 30979
= 4988 17
imp 30981 89
all 30982
imp 30983 89
= 4988 5
imp 30985 89
all 30986
imp 30987 89
imp 123 30988
imp 30984 30989
all 30990
spec 140 70 6063
spec 30991 69 30992
spec 30980 127 30993
= 11365 2362
imp 30995 89
all 30996
imp 30997 89
imp 123 30998
imp 28312 30999
all 31000
= 12906 163
imp 31002 89
all 31003
imp 31004 89
imp 123 31005
imp 27802 31006
all 31007
all 31008
spec 172 17 6063
spec 31009 17 31010
spec 31001 1 31011
spec 16592 5 31012
mp 16576 31013 28575
mp 219 31014 6063
mp 30965 30994 31015
imp 2501 89
all 31017
imp 31018 89
imp 730 31019
imp 31020 89
imp 28960 31021
imp 31022 89
all 2499
imp 31024 89
imp 31023 31025
all 30455
imp 31027 89
imp 30464 31028
all 31029
spec 4506 127 6063
spec 31030 17 31031
spec 31026 5 31032
mp 2468 31033 6063
mp 30961 31016 31034
intro 31035
mp 4534 6063 31036
= 260 163
imp 31038 89
all 31039
imp 31040 89
= 1652 161
imp 31042 89
all 31043
imp 31044 89
imp 30978 14996
imp 31045 31046
spec 16370 70 16371
spec 31047 127 31048
* 127 183
+ 31050 1
= 31051 163
imp 31052 89
all 31053
imp 31054 89
= 260 31050
imp 31056 89
all 31057
imp 31058 89
* 142 282
= 1652 31060
imp 31061 89
all 31062
imp 31063 89
+ 31060 1
= 31065 5
imp 31066 89
all 31067
imp 31068 89
imp 31069 14996
imp 31064 31070
spec 16370 4520 16371
spec 31071 70 31072
* 142 6
= 1652 31074
imp 31075 89
all 31076
imp 31077 89
imp 31023 31078
imp 730 31079
spec 30471 17 30472
spec 31080 5 31081
mp 840 31082 6063
mp 2468 31083 6063
mp 31059 31073 31084
= 31065 2394
imp 31086 89
all 31087
imp 31088 89
imp 5711 31089
imp 16586 31090
spec 31001 6 31011
spec 31091 1 31092
mp 16576 31093 28575
imp 219 89
spec 256 5 29483
mp 31095 31096 6063
mp 201 31094 31097
mp 31055 31085 31098
mp 31041 31049 31099
mp 4533 31100 6063
mp 16356 16357 31101
intro 31102
dne 31103
intro 31104
mp 4535 31037 31105
intro 31106
intro 31107
intro 31108
gen 31109
gen 31110
gen 31111
gen 31112
mp 4544 30959 31113
intro 31114
mp 2474 6063 6063
intro 31116
intro 31117
mp 2476 6063 31118
intro 31119
dne 31120
mp 655 31121 6063
+ 5 719
s 31123
+ 31124 1
= 31125 31050
imp 31126 89
all 31127
imp 31128 89
= 260 31124
imp 31130 89
all 31131
imp 31132 89
+ 17 2487
s 31134
= 1652 31135
imp 31136 89
all 31137
imp 31138 89
+ 31135 1
= 31140 5
imp 31141 89
all 31142
imp 31143 89
imp 31144 14996
imp 31139 31145
+ 1 69
s 31147
spec 16370 31148 16371
spec 31146 4520 31149
= 282 31148
imp 30203 14996
spec 125 282 6063
spec 31152 31148 31153
= 259 208
= 805 1
+ 1 1408
= 1 31123
= 31123 8
= 555 1295
spec 66 17 6063
spec 31160 5 31161
refl 31147
law 31163
subst 31159 69 1408 31162 31164
subst 31158 31147 31157 31165 31164
+ 1 2615
= 6118 31167
spec 15 1408 6063
spec 31168 1 31169
= 805 13
refl 2263
law 31172
subst 31171 69 1408 31162 31173
subst 31156 6109 31157 31170 31174
subst 31156 31157 31147 31166 31175
= 1 805
subst 31177 2263 127 6063 31173
subst 7409 2263 31147 31176 31178
refl 282
law 31180
subst 31155 127 31147 31179 31181
mp 31151 31154 31182
mp 31133 31150 31183
+ 127 719
+ 31185 1
= 31186 31050
imp 31187 89
all 31188
imp 31189 89
= 31125 31185
imp 31191 89
all 31192
imp 31193 89
+ 142 2487
= 31140 31195
imp 31196 89
all 31197
imp 31198 89
+ 31195 1
= 31200 5
imp 31201 89
all 31202
imp 31203 89
imp 31204 31144
imp 31199 31205
+ 127 2815
s 31207
+ 31208 1
= 31209 17
imp 31210 89
all 31211
imp 31212 89
= 31209 5
imp 31214 89
all 31215
imp 31216 89
imp 123 31217
imp 31213 31218
all 31219
+ 17 69
spec 140 31148 6063
spec 31220 31221 31222
spec 31206 4520 31223
= 2457 719
imp 31225 89
all 31226
imp 31227 89
= 31140 25745
imp 31229 89
all 31230
imp 31231 89
imp 30974 31232
imp 2544 31233
+ 4602 1
= 31235 822
imp 31236 89
all 31237
imp 31238 89
imp 123 31239
imp 2486 31240
all 31241
spec 4518 1 6063
spec 4517 17 31243
spec 31242 69 31244
spec 31234 69 31245
mp 785 31246 6063
spec 107 69 6063
mp 31228 31247 31248
mp 31194 31224 31249
= 31221 4520
= 31185 1
imp 31252 31204
spec 125 31221 6063
spec 31253 4520 31254
+ 1408 17
= 1 31050
= 31050 1
* 17 10742
* 127 30634
= 31260 1
+ 17 1408
spec 17670 1408 17671
+ 13480 69
+ 12548 719
= 31265 1
= 31185 128
refl 31221
law 31268
subst 31267 69 1408 31162 31269
+ 1 719
= 31265 31271
refl 31264
law 31273
subst 31272 13480 17 13485 31274
subst 31266 31221 31262 31270 31275
spec 13491 5 13497
subst 31261 31264 31262 31276 31277
subst 31261 31262 31256 31263 31278
= 31050 555
refl 4520
law 31281
subst 31280 6 10742 30792 31282
subst 31258 31259 31256 31279 31283
subst 31257 4520 31256 31284 31282
subst 31252 31262 31256 31263 31270
subst 31252 31256 4520 31285 31286
mp 31251 31255 31287
mp 31190 31250 31288
mp 31129 31184 31289
intro 31290
mp 2264 6063 6063
intro 31292
intro 31293
mp 2266 6063 31294
intro 31295
dne 31296
mp 2264 31291 31297
intro 31298
mp 785 6063 6063
intro 31300
intro 31301
mp 2266 6063 31302
intro 31303
dne 31304
mp 785 31299 31305
intro 31306
mp 2267 31307 6063
mp 31059 6063 31308
intro 31309
gen 31310
mp 2269 31122 31311
intro 31312
dne 31313
intro 31314
intro 31315
gen 31316
gen 31317
gen 31318
mp 4529 31115 31319
intro 31320
+ 259 17
+ 31322 1
= 31323 150
imp 31324 89
all 31325
imp 31326 89
= 4509 31322
imp 31328 89
all 31329
imp 31330 89
s 1737
+ 31332 1
+ 262 127
= 31333 31334
imp 31335 89
all 31336
imp 31337 89
+ 31334 1
= 31339 5
imp 31340 89
all 31341
imp 31342 89
= 31333 5
imp 31344 89
all 31345
imp 31346 89
imp 31343 31347
imp 31338 31348
+ 1503 1
= 31350 17
imp 31351 89
all 31352
imp 31353 89
= 31350 5
imp 31355 89
all 31356
imp 31357 89
imp 123 31358
imp 31354 31359
all 31360
+ 282 5
s 150
spec 140 31363 6063
spec 31361 31362 31364
spec 31349 25 31365
= 31363 31362
= 4508 1
imp 31368 31347
spec 125 31363 6063
spec 31369 31362 31370
= 1 31322
s 143
= 260 31373
spec 11 127 6063
spec 31374 5 31375
refl 31362
law 31377
subst 31372 31362 31363 31376 31378
mp 31367 31371 31379
mp 31331 31366 31380
= 31339 25745
imp 31382 89
all 31383
imp 31384 89
imp 136 31385
imp 5390 31386
+ 1058 17
+ 31388 1
= 31389 822
imp 31390 89
all 31391
imp 31392 89
imp 123 31393
imp 14802 31394
all 31395
= 30368 150
imp 31397 89
all 31398
imp 31399 89
imp 123 31400
imp 29788 31401
all 31402
all 31403
spec 159 282 6063
spec 31404 17 31405
spec 31396 5 31406
spec 31387 1 31407
mp 1315 31408 6063
mp 123 31409 6063
mp 31327 31381 31410
intro 31411
intro 31412
gen 31413
gen 31414
gen 31415
gen 31416
mp 4519 31321 31417
intro 31418
imp 2290 89
all 31420
imp 487 3589
= 2297 261
imp 31423 89
all 31424
imp 31425 89
imp 31426 89
imp 255 31427
imp 31428 89
imp 655 31429
imp 31430 89
imp 31422 31431
imp 31432 89
imp 31433 89
all 31434
imp 31435 89
spec 2312 17 6063
spec 31436 5 31437
spec 2459 1 6063
= 30970 261
imp 31440 89
imp 2496 31441
imp 31442 89
imp 31443 89
all 31444
imp 31445 89
imp 730 31446
imp 31447 89
imp 1603 31448
imp 31449 89
imp 489 3589
+ 1952 5
= 31452 261
imp 31453 89
all 31454
imp 31455 89
imp 31456 89
imp 2456 31457
imp 31458 89
imp 730 31459
imp 31460 89
imp 31451 31461
imp 31462 89
imp 31463 2458
imp 31450 31464
= 11365 398
imp 31466 89
imp 4760 31467
imp 31468 89
imp 31469 89
all 31470
imp 31471 89
imp 1583 31472
imp 31473 89
imp 2196 31474
imp 31475 89
imp 2134 3686
+ 2013 5
= 31478 398
imp 31479 89
all 31480
imp 31481 89
imp 31482 89
imp 2496 31483
imp 31484 89
imp 1583 31485
imp 31486 89
imp 31477 31487
imp 31488 89
imp 31489 2498
imp 31476 31490
all 31491
= 2457 491
imp 31493 89
imp 2456 31494
imp 31495 89
imp 31496 89
all 31497
imp 31498 89
imp 840 31499
imp 31500 89
imp 1210 31501
imp 31502 89
imp 1209 2986
= 2279 491
imp 31505 89
all 31506
imp 31507 89
imp 31508 89
imp 785 31509
imp 31510 89
imp 840 31511
imp 31512 89
imp 31504 31513
imp 31514 89
imp 31515 30454
imp 31503 31516
all 31517
all 31518
spec 2525 127 6063
spec 31519 17 31520
spec 31492 5 31521
spec 31465 1 31522
mp 2468 31523 6063
mp 2290 31524 6063
mp 2264 31439 31525
intro 31526
mp 30961 6063 31527
intro 31528
gen 31529
mp 31421 31438 31530
intro 31531
dne 31532
intro 31533
gen 31534
gen 31535
gen 31536
mp 4507 31419 31537
intro 31538
imp 2711 3589
+ 2178 5
= 31541 261
imp 31542 89
all 31543
imp 31544 89
imp 31545 89
imp 4760 31546
imp 31547 89
imp 4905 31548
imp 31549 89
imp 31540 31550
imp 31551 89
imp 31552 89
all 31553
imp 487 3686
= 2297 398
imp 31556 89
all 31557
imp 31558 89
imp 31559 89
imp 255 31560
imp 31561 89
imp 655 31562
imp 31563 89
imp 31555 31564
imp 31565 89
imp 31566 89
all 31567
imp 31568 89
spec 2312 127 6063
spec 31569 142 31570
= 17 17632
* 2720 1604
= 184 31573
imp 31574 89
all 31575
imp 31576 89
imp 31577 1759
all 31578
all 31579
* 1604 496
s 31581
* 31582 5
s 31583
= 422 31584
imp 31585 89
all 31586
imp 31587 89
* 1 31584
+ 31589 127
= 17 31590
imp 31591 89
all 31592
imp 31593 89
imp 31594 89
imp 31588 31595
imp 31596 89
imp 31597 89
imp 31580 31598
imp 31599 89
imp 31600 89
imp 393 31601
imp 31602 89
imp 31603 89
all 31604
imp 31605 89
imp 31606 89
all 31607
imp 31608 89
imp 16151 3450
imp 31610 89
imp 31611 89
all 31612
imp 31613 89
imp 2893 14530
imp 5142 31615
imp 31616 89
imp 31614 31617
imp 31618 89
imp 31619 89
imp 3437 31620
imp 31621 89
imp 31622 89
imp 16136 31623
imp 31624 89
imp 31625 89
all 31626
imp 31627 89
imp 14484 31628
imp 31629 16806
imp 31630 89
imp 31631 89
imp 31609 31632
imp 31633 89
imp 31634 89
all 31635
imp 31636 89
imp 31637 89
all 31638
* 3108 1739
= 184 31640
imp 31641 89
all 31642
imp 31643 89
imp 31644 1759
all 31645
all 31646
* 1739 992
s 31648
* 31649 5
s 31650
= 422 31651
imp 31652 89
all 31653
imp 31654 89
* 1 31651
+ 31656 127
= 17 31657
imp 31658 89
all 31659
imp 31660 89
imp 31661 89
imp 31655 31662
imp 31663 89
imp 31664 89
imp 31647 31665
imp 31666 89
imp 31667 89
imp 393 31668
imp 31669 89
imp 31670 89
all 31671
imp 31672 89
imp 31673 89
all 31674
imp 31675 89
imp 31676 3476
imp 31677 89
imp 31678 89
all 31679
imp 31680 89
imp 31681 89
all 31682
imp 31683 89
spec 3485 1499 6063
spec 31684 261 31685
= 127 25019
imp 16965 3450
imp 31688 89
imp 31689 89
all 31690
imp 31691 89
imp 31692 31617
imp 31693 89
imp 31694 89
imp 3694 31695
imp 31696 89
imp 31697 89
imp 16951 31698
imp 31699 89
imp 31700 89
all 31701
imp 31702 89
imp 14484 31703
imp 31704 16987
imp 31705 89
imp 31706 89
imp 3685 31707
imp 31708 89
imp 31709 89
all 31710
imp 31711 89
imp 31676 5334
imp 31713 89
imp 31714 89
all 31715
imp 31716 89
imp 15613 3450
imp 31718 89
imp 31719 89
all 31720
imp 31721 89
imp 31722 5221
imp 31723 89
imp 31724 89
imp 3437 31725
imp 31726 89
imp 31727 89
imp 15599 31728
imp 31729 89
imp 31730 89
all 31731
imp 31732 89
imp 5153 31733
imp 31734 15635
imp 31735 89
imp 31736 89
imp 5255 31737
imp 31738 89
imp 31739 89
all 31740
imp 31741 89
imp 31742 25268
imp 31717 31743
* 3137 2720
= 184 31745
imp 31746 89
all 31747
imp 31748 89
imp 31749 1759
all 31750
all 31751
s 31573
* 31753 5
s 31754
= 422 31755
imp 31756 89
all 31757
imp 31758 89
* 1 31755
+ 31760 127
= 17 31761
imp 31762 89
all 31763
imp 31764 89
imp 31765 89
imp 31759 31766
imp 31767 89
imp 31768 89
imp 31752 31769
imp 31770 89
imp 31771 89
imp 393 31772
imp 31773 89
imp 31774 89
all 31775
imp 31776 89
imp 31777 89
all 31778
imp 31779 89
imp 31780 22546
imp 31781 89
imp 31782 89
all 31783
imp 31784 89
imp 15732 3450
imp 31786 89
imp 31787 89
all 31788
imp 31789 89
imp 31790 22445
imp 31791 89
imp 31792 89
imp 3437 31793
imp 31794 89
imp 31795 89
imp 15718 31796
imp 31797 89
imp 31798 89
all 31799
imp 31800 89
imp 15178 31801
imp 31802 15754
imp 31803 89
imp 31804 89
imp 5138 31805
imp 31806 89
imp 31807 89
all 31808
imp 31809 89
imp 31810 25125
imp 31785 31811
all 31812
* 3100 496
= 184 31814
imp 31815 89
all 31816
imp 31817 89
imp 31818 1759
all 31819
all 31820
s 13405
* 31822 5
s 31823
= 422 31824
imp 31825 89
all 31826
imp 31827 89
* 1 31824
+ 31829 127
= 17 31830
imp 31831 89
all 31832
imp 31833 89
imp 31834 89
imp 31828 31835
imp 31836 89
imp 31837 89
imp 31821 31838
imp 31839 89
imp 31840 89
imp 393 31841
imp 31842 89
imp 31843 89
all 31844
imp 31845 89
imp 31846 89
all 31847
imp 31848 89
imp 31849 22719
imp 31850 89
imp 31851 89
all 31852
imp 31853 89
imp 15887 3450
imp 31855 89
imp 31856 89
all 31857
imp 31858 89
imp 31859 22618
imp 31860 89
imp 31861 89
imp 3437 31862
imp 31863 89
imp 31864 89
imp 15873 31865
imp 31866 89
imp 31867 89
all 31868
imp 31869 89
imp 15278 31870
imp 31871 15909
imp 31872 89
imp 31873 89
imp 1839 31874
imp 31875 89
imp 31876 89
all 31877
imp 31878 89
imp 31879 4462
imp 31854 31880
all 31881
all 31882
spec 4468 398 6063
mp 2710 31884 6063
spec 31883 142 31885
spec 31813 1 31886
spec 31744 17 31887
mp 31637 31888 6063
mp 31712 31889 6063
+ 31573 491
= 184 31891
imp 31892 89
all 31893
imp 31894 89
imp 31895 1759
all 31896
all 31897
+ 31581 261
s 31899
* 31900 5
s 31901
= 422 31902
imp 31903 89
all 31904
imp 31905 89
* 1 31902
+ 31907 127
= 17 31908
imp 31909 89
all 31910
imp 31911 89
imp 31912 89
imp 31906 31913
imp 31914 89
imp 31915 89
imp 31898 31916
imp 31917 89
imp 31918 89
imp 393 31919
imp 31920 89
imp 31921 89
all 31922
imp 31923 89
imp 31924 89
all 31925
imp 31926 89
imp 14488 2711
imp 1743 14505
all 31929
all 31930
imp 31931 5192
imp 31932 89
imp 31933 89
imp 393 31934
imp 31935 89
imp 31936 89
all 31937
imp 31938 89
imp 31939 89
all 31940
imp 31941 89
imp 31942 3450
imp 31943 89
imp 31944 89
all 31945
imp 31946 89
imp 31947 31617
imp 31948 89
imp 31949 89
imp 5160 31950
imp 31951 89
imp 31952 89
imp 31928 31953
imp 31954 89
imp 31955 89
all 31956
imp 31957 89
imp 14484 31958
imp 14546 2134
imp 31960 89
imp 31959 31961
imp 31962 89
imp 31963 89
imp 31927 31964
imp 31965 89
imp 31966 89
all 31967
imp 31968 89
+ 31640 496
= 184 31970
imp 31971 89
all 31972
imp 31973 89
imp 31974 1759
all 31975
all 31976
+ 31648 398
s 31978
* 31979 5
s 31980
= 422 31981
imp 31982 89
all 31983
imp 31984 89
* 1 31981
+ 31986 127
= 17 31987
imp 31988 89
all 31989
imp 31990 89
imp 31991 89
imp 31985 31992
imp 31993 89
imp 31994 89
imp 31977 31995
imp 31996 89
imp 31997 89
imp 393 31998
imp 31999 89
imp 32000 89
all 32001
imp 32002 89
imp 32003 89
all 32004
imp 32005 89
imp 5158 4555
imp 5108 5176
all 32008
all 32009
imp 32010 5127
imp 32011 89
imp 32012 89
imp 393 32013
imp 32014 89
imp 32015 89
all 32016
imp 32017 89
imp 32018 89
all 32019
imp 32020 89
imp 32021 3450
imp 32022 89
imp 32023 89
all 32024
imp 32025 89
imp 32026 5221
imp 32027 89
imp 32028 89
imp 20717 32029
imp 32030 89
imp 32031 89
imp 32007 32032
imp 32033 89
imp 32034 89
all 32035
imp 32036 89
imp 5153 32037
imp 5234 2711
imp 32039 89
imp 32038 32040
imp 32041 89
imp 32042 89
imp 32006 32043
imp 32044 89
imp 32045 89
all 32046
imp 32047 89
imp 31676 31737
imp 32049 89
imp 32050 89
all 32051
imp 32052 89
imp 32053 7409
imp 32048 32054
+ 31745 992
= 184 32056
imp 32057 89
all 32058
imp 32059 89
imp 32060 1759
all 32061
all 32062
s 31891
* 32064 5
s 32065
= 422 32066
imp 32067 89
all 32068
imp 32069 89
* 1 32066
+ 32071 127
= 17 32072
imp 32073 89
all 32074
imp 32075 89
imp 32076 89
imp 32070 32077
imp 32078 89
imp 32079 89
imp 32063 32080
imp 32081 89
imp 32082 89
imp 393 32083
imp 32084 89
imp 32085 89
all 32086
imp 32087 89
imp 32088 89
all 32089
imp 32090 89
imp 32091 22546
imp 32092 89
imp 32093 89
all 32094
imp 32095 89
imp 31780 31805
imp 32097 89
imp 32098 89
all 32099
imp 32100 89
imp 32101 119
imp 32096 32102
all 32103
* 3100 3108
+ 32105 496
= 184 32106
imp 32107 89
all 32108
imp 32109 89
imp 32110 1759
all 32111
all 32112
+ 31640 398
s 32114
* 32115 5
s 32116
= 422 32117
imp 32118 89
all 32119
imp 32120 89
* 1 32117
+ 32122 127
= 17 32123
imp 32124 89
all 32125
imp 32126 89
imp 32127 89
imp 32121 32128
imp 32129 89
imp 32130 89
imp 32113 32131
imp 32132 89
imp 32133 89
imp 393 32134
imp 32135 89
imp 32136 89
all 32137
imp 32138 89
imp 32139 89
all 32140
imp 32141 89
imp 32142 22719
imp 32143 89
imp 32144 89
all 32145
imp 32146 89
= 184 32105
imp 32148 89
all 32149
imp 32150 89
imp 32151 1759
all 32152
all 32153
s 31640
* 32155 5
s 32156
= 422 32157
imp 32158 89
all 32159
imp 32160 89
* 1 32157
+ 32162 127
= 17 32163
imp 32164 89
all 32165
imp 32166 89
imp 32167 89
imp 32161 32168
imp 32169 89
imp 32170 89
imp 32154 32171
imp 32172 89
imp 32173 89
imp 393 32174
imp 32175 89
imp 32176 89
all 32177
imp 32178 89
imp 32179 89
all 32180
imp 32181 89
imp 32182 31874
imp 32183 89
imp 32184 89
all 32185
imp 32186 89
imp 32187 119
imp 32147 32188
all 32189
all 32190
imp 4560 32191
* 5999 992
+ 32193 496
= 184 32194
imp 32195 89
all 32196
imp 32197 89
imp 32198 1759
all 32199
all 32200
+ 13407 398
s 32202
* 32203 5
s 32204
= 422 32205
imp 32206 89
all 32207
imp 32208 89
* 1 32205
+ 32210 127
= 17 32211
imp 32212 89
all 32213
imp 32214 89
imp 32215 89
imp 32209 32216
imp 32217 89
imp 32218 89
imp 32201 32219
imp 32220 89
imp 32221 89
imp 393 32222
imp 32223 89
imp 32224 89
all 32225
imp 32226 89
imp 32227 89
all 32228
imp 32229 89
imp 32230 26607
imp 32231 89
imp 32232 89
all 32233
imp 32234 89
= 184 32193
imp 32236 89
all 32237
imp 32238 89
imp 32239 1759
all 32240
all 32241
s 13407
* 32243 5
s 32244
= 422 32245
imp 32246 89
all 32247
imp 32248 89
* 1 32245
+ 32250 127
= 17 32251
imp 32252 89
all 32253
imp 32254 89
imp 32255 89
imp 32249 32256
imp 32257 89
imp 32258 89
imp 32242 32259
imp 32260 89
imp 32261 89
imp 393 32262
imp 32263 89
imp 32264 89
all 32265
imp 32266 89
imp 32267 89
all 32268
imp 32269 89
imp 32270 22853
imp 32271 89
imp 32272 89
all 32273
imp 32274 89
imp 32275 119
imp 32235 32276
all 32277
all 32278
imp 27068 32279
all 32280
spec 4019 398 6063
spec 32281 142 32282
spec 32192 5 32283
+ 2758 17
= 32285 398
imp 32286 89
all 32287
imp 32288 89
imp 32289 89
imp 495 32290
= 5 261
imp 4555 32292
imp 32291 89
imp 4548 32294
imp 32295 89
imp 32293 32296
mp 32295 6063 6063
intro 32298
intro 32299
mp 32297 6063 32300
intro 32301
dne 32302
spec 14123 398 14128
mp 6555 32304 14130
mp 2699 6063 6063
intro 32306
intro 32307
mp 2709 6063 32308
intro 32309
dne 32310
mp 2699 32305 32311
mp 4548 32303 32312
mp 495 6063 6063
intro 32314
intro 32315
mp 32291 32313 32316
intro 32317
dne 32318
mp 495 32284 32319
spec 32104 127 32320
spec 32055 1 32321
imp 1906 32043
imp 32323 89
imp 32324 89
all 32325
imp 32326 89
+ 4910 5
+ 27008 17
= 1 32329
imp 32297 89
imp 15639 2986
+ 14427 5
= 32333 491
imp 32334 89
all 32335
imp 32336 89
imp 32337 89
imp 4560 32338
imp 32339 89
imp 14098 32340
imp 32341 89
imp 32332 32342
imp 32343 89
imp 32344 27010
imp 27081 32345
imp 15758 2704
+ 14525 5
= 32348 496
imp 32349 89
all 32350
imp 32351 89
imp 32352 89
imp 27068 32353
imp 32354 89
imp 15763 32355
imp 32356 89
imp 32347 32357
imp 32358 89
imp 32359 30870
imp 30891 32360
all 32361
imp 1209 14478
= 2279 992
imp 32364 89
all 32365
imp 32366 89
imp 32367 89
imp 785 32368
imp 32369 89
imp 840 32370
imp 32371 89
imp 32363 32372
imp 32373 89
= 2263 496
imp 32374 32375
imp 30915 32376
all 32377
all 32378
spec 2525 261 6063
spec 32379 398 32380
spec 32362 142 32381
spec 32346 5 32382
mp 27020 32383 6063
mp 32331 32384 6063
refl 32328
law 32386
subst 32330 32328 261 32385 32387
subst 32327 261 32328 32388 6063
mp 31969 32322 32389
mp 31637 32390 6063
subst 7409 1 25019 31890 32391
mp 31687 6063 32392
intro 32393
gen 32394
mp 31639 31686 32395
intro 32396
dne 32397
mp 31572 6063 32398
intro 32399
gen 32400
mp 31554 31571 32401
intro 32402
dne 32403
intro 32404
intro 32405
gen 32406
gen 32407
intro 32408
intro 32409
gen 32410
gen 32411
gen 32412
mp 4501 31539 32413
intro 32414
* 992 1798
= 184 32416
imp 32417 89
all 32418
imp 32419 89
imp 32420 1759
all 32421
all 32422
* 491 1058
s 32424
* 32425 5
s 32426
= 422 32427
imp 32428 89
all 32429
imp 32430 89
* 1 32427
+ 32432 127
= 17 32433
imp 32434 89
all 32435
imp 32436 89
imp 32437 89
imp 32431 32438
imp 32439 89
imp 32440 89
imp 32423 32441
imp 32442 89
imp 32443 89
imp 393 32444
imp 32445 89
imp 32446 89
all 32447
imp 32448 89
imp 32449 89
all 32450
imp 32451 89
imp 32452 3797
imp 32453 89
imp 32454 89
all 32455
imp 32456 89
imp 6916 1759
all 32458
all 32459
imp 32460 6936
imp 32461 89
imp 32462 89
imp 393 32463
imp 32464 89
imp 32465 89
all 32466
imp 32467 89
imp 32468 89
all 32469
imp 32470 89
imp 32471 4456
imp 32472 89
imp 32473 89
all 32474
imp 32475 89
+ 1 183
= 5 32477
imp 32476 32478
imp 32457 32479
all 32480
all 32481
imp 4466 32482
all 32483
* 496 0
= 184 32485
imp 32486 89
all 32487
imp 32488 89
imp 32489 1759
all 32490
all 32491
* 398 0
s 32493
* 32494 5
s 32495
= 422 32496
imp 32497 89
all 32498
imp 32499 89
* 1 32496
+ 32501 127
= 17 32502
imp 32503 89
all 32504
imp 32505 89
imp 32506 89
imp 32500 32507
imp 32508 89
imp 32509 89
imp 32492 32510
imp 32511 89
imp 32512 89
imp 393 32513
imp 32514 89
imp 32515 89
all 32516
imp 32517 89
imp 32518 89
all 32519
imp 32520 89
imp 32521 3623
imp 32522 89
imp 32523 89
all 32524
imp 32525 89
imp 3030 3650
imp 32527 89
imp 32528 89
all 32529
imp 32530 89
= 5 28994
imp 32531 32532
imp 32526 32533
all 32534
all 32535
ind 4466
= 1 30004
refl 28994
law 32539
subst 32538 28994 1 30011 32540
imp 3030 3623
imp 32542 89
imp 32543 89
all 32544
imp 32545 89
imp 3030 3734
imp 32547 89
imp 32548 89
all 32549
imp 32550 89
imp 3030 4456
imp 32552 89
imp 32553 89
all 32554
imp 32555 89
imp 32556 2502
imp 32551 32557
imp 3030 3947
imp 32559 89
imp 32560 89
all 32561
imp 32562 89
imp 3030 4007
imp 32564 89
imp 32565 89
all 32566
imp 32567 89
imp 32568 119
imp 32563 32569
all 32570
imp 32531 119
imp 32546 32572
all 32573
all 32574
spec 3660 0 6063
spec 32575 17 32576
spec 32571 5 32577
spec 32558 1 32578
imp 1906 3734
imp 32580 89
imp 32581 89
all 32582
imp 32583 89
mul0 17
law 32585
subst 32584 28912 0 32586 6063
mp 32546 32579 32587
mp 32531 32588 6063
subst 2502 1 28994 32541 32589
intro 32590
intro 32591
gen 32592
gen 32593
mp 32536 32537 32594
imp 4012 89
all 32596
* 1739 1604
= 184 32598
imp 32599 89
all 32600
imp 32601 89
imp 32602 1759
all 32603
all 32604
s 4378
* 32606 5
s 32607
= 422 32608
imp 32609 89
all 32610
imp 32611 89
* 1 32608
+ 32613 127
= 17 32614
imp 32615 89
all 32616
imp 32617 89
imp 32618 89
imp 32612 32619
imp 32620 89
imp 32621 89
imp 32605 32622
imp 32623 89
imp 32624 89
imp 393 32625
imp 32626 89
imp 32627 89
all 32628
imp 32629 89
imp 32630 89
all 32631
imp 32632 89
imp 32633 3476
imp 32634 89
imp 32635 89
all 32636
imp 32637 89
imp 32638 89
all 32639
imp 32640 89
spec 3485 719 6063
spec 32641 127 32642
+ 5 282
= 17 32644
imp 4812 3450
imp 32646 89
imp 32647 89
all 32648
imp 32649 89
imp 32650 17172
imp 32651 89
imp 32652 89
imp 3437 32653
imp 32654 89
imp 32655 89
imp 4778 32656
imp 32657 89
imp 32658 89
all 32659
imp 32660 89
imp 2710 32661
imp 32662 15482
imp 32663 89
imp 32664 89
imp 3685 32665
imp 32666 89
imp 32667 89
all 32668
imp 32669 89
imp 32670 89
all 32671
imp 5255 3476
imp 32673 89
imp 32674 89
all 32675
imp 32676 89
imp 32677 89
all 32678
imp 32679 89
spec 3485 127 6063
spec 32680 142 32681
+ 17 259
= 127 32683
= 1058 0
imp 32685 487
= 64 2026
imp 32687 89
imp 4848 32688
imp 32689 89
imp 32690 89
all 32691
imp 32692 89
imp 32685 89
imp 32694 14432
imp 4782 32695
imp 32696 89
imp 32693 32697
imp 32698 89
imp 32699 89
imp 32686 32700
imp 32701 89
imp 32702 89
imp 4834 32703
imp 32704 89
imp 32705 89
all 32706
imp 32707 89
imp 2710 32708
imp 32709 14450
imp 32710 89
imp 32711 89
all 32712
= 2026 0
imp 32714 487
= 64 1798
imp 32716 89
imp 542 32717
imp 32718 89
imp 32719 89
all 32720
imp 32721 89
imp 32714 89
imp 32723 560
imp 553 32724
imp 32725 89
imp 32722 32726
imp 32727 89
imp 32728 89
imp 32715 32729
imp 32730 89
imp 32731 89
imp 488 32732
imp 32733 89
imp 32734 89
all 32735
imp 32736 89
imp 482 32737
imp 32738 578
imp 32739 89
imp 32740 89
all 32741
imp 32742 89
spec 1980 259 6063
spec 32743 261 32744
+ 127 262
= 142 32746
+ 25 51
+ 13 51
+ 142 1058
= 32749 32750
imp 15546 3450
imp 32752 89
imp 32753 89
all 32754
imp 32755 89
imp 32756 31617
imp 32757 89
imp 32758 89
imp 3597 32759
imp 32760 89
imp 32761 89
imp 15532 32762
imp 32763 89
imp 32764 89
all 32765
imp 32766 89
imp 14484 32767
imp 32768 15568
imp 32769 89
imp 32770 89
imp 5255 32771
imp 32772 89
imp 32773 89
all 32774
imp 32775 89
* 2720 1739
= 184 32777
imp 32778 89
all 32779
imp 32780 89
imp 32781 1759
all 32782
all 32783
s 3886
* 32785 5
s 32786
= 422 32787
imp 32788 89
all 32789
imp 32790 89
* 1 32787
+ 32792 127
= 17 32793
imp 32794 89
all 32795
imp 32796 89
imp 32797 89
imp 32791 32798
imp 32799 89
imp 32800 89
imp 32784 32801
imp 32802 89
imp 32803 89
imp 393 32804
imp 32805 89
imp 32806 89
all 32807
imp 32808 89
imp 32809 89
all 32810
imp 32811 89
imp 32812 31707
imp 32813 89
imp 32814 89
all 32815
imp 32816 89
* 3108 2720
= 184 32818
imp 32819 89
all 32820
imp 32821 89
imp 32822 1759
all 32823
all 32824
s 32598
* 32826 5
s 32827
= 422 32828
imp 32829 89
all 32830
imp 32831 89
* 1 32828
+ 32833 127
= 17 32834
imp 32835 89
all 32836
imp 32837 89
imp 32838 89
imp 32832 32839
imp 32840 89
imp 32841 89
imp 32825 32842
imp 32843 89
imp 32844 89
imp 393 32845
imp 32846 89
imp 32847 89
all 32848
imp 32849 89
imp 32850 89
all 32851
imp 32852 89
imp 32853 5239
imp 32854 89
imp 32855 89
all 32856
imp 32857 89
imp 5138 31737
imp 32859 89
imp 32860 89
all 32861
imp 32862 89
= 127 25124
imp 32863 32864
imp 32858 32865
* 3137 3108
= 184 32867
imp 32868 89
all 32869
imp 32870 89
imp 32871 1759
all 32872
all 32873
s 32777
* 32875 5
s 32876
= 422 32877
imp 32878 89
all 32879
imp 32880 89
* 1 32877
+ 32882 127
= 17 32883
imp 32884 89
all 32885
imp 32886 89
imp 32887 89
imp 32881 32888
imp 32889 89
imp 32890 89
imp 32874 32891
imp 32892 89
imp 32893 89
imp 393 32894
imp 32895 89
imp 32896 89
all 32897
imp 32898 89
imp 32899 89
all 32900
imp 32901 89
imp 32902 22546
imp 32903 89
imp 32904 89
all 32905
imp 32906 89
imp 18961 31805
imp 32908 89
imp 32909 89
all 32910
imp 32911 89
= 5 13503
imp 32912 32913
imp 32907 32914
all 32915
spec 32916 17 6063
spec 32866 5 32917
mp 32817 32918 6063
mp 32776 32919 6063
subst 2277 17 25676 32920 8010
+ 17 398
+ 32922 5
+ 32923 51
+ 1 1058
= 32924 32925
imp 8989 1759
all 32927
all 32928
imp 32929 9026
imp 32930 89
imp 32931 89
imp 393 32932
imp 32933 89
imp 32934 89
all 32935
imp 32936 89
imp 32937 89
all 32938
imp 32939 89
imp 32940 31964
imp 32941 89
imp 32942 89
all 32943
imp 32944 89
imp 5138 5292
imp 32946 89
imp 32947 89
all 32948
imp 32949 89
imp 9061 1759
all 32951
all 32952
imp 32953 9098
imp 32954 89
imp 32955 89
imp 393 32956
imp 32957 89
imp 32958 89
all 32959
imp 32960 89
imp 32961 89
all 32962
imp 32963 89
imp 32964 32043
imp 32965 89
imp 32966 89
all 32967
imp 32968 89
imp 14519 32717
imp 32970 89
imp 32971 89
all 32972
imp 32973 89
imp 32723 14530
imp 5142 32975
imp 32976 89
imp 32974 32977
imp 32978 89
imp 32979 89
imp 32715 32980
imp 32981 89
imp 32982 89
imp 14489 32983
imp 32984 89
imp 32985 89
all 32986
imp 32987 89
imp 14484 32988
imp 32989 14548
imp 32990 89
= 142 25
imp 32991 32992
imp 32969 32993
imp 32950 32994
imp 18961 22462
imp 32996 89
imp 32997 89
all 32998
imp 32999 89
imp 7232 1759
all 33001
all 33002
imp 33003 12295
imp 33004 89
imp 33005 89
imp 393 33006
imp 33007 89
imp 33008 89
all 33009
imp 33010 89
imp 33011 89
all 33012
imp 33013 89
imp 33014 22546
imp 33015 89
imp 33016 89
all 33017
imp 33018 89
= 1798 0
imp 33020 487
= 64 1763
imp 33022 89
imp 15065 33023
imp 33024 89
imp 33025 89
all 33026
imp 33027 89
imp 33020 89
imp 33029 5218
imp 5212 33030
imp 33031 89
imp 33028 33032
imp 33033 89
imp 33034 89
imp 33021 33035
imp 33036 89
imp 33037 89
imp 15051 33038
imp 33039 89
imp 33040 89
all 33041
imp 33042 89
imp 5153 33043
imp 33044 15087
imp 33045 89
= 5 128
imp 33046 33047
imp 33019 33048
imp 33000 33049
all 33050
imp 20798 22677
imp 33052 89
imp 33053 89
all 33054
imp 33055 89
imp 10971 1759
all 33057
all 33058
imp 33059 11017
imp 33060 89
imp 33061 89
imp 393 33062
imp 33063 89
imp 33064 89
all 33065
imp 33066 89
imp 33067 89
all 33068
imp 33069 89
imp 33070 22719
imp 33071 89
imp 33072 89
all 33073
imp 33074 89
= 1763 0
imp 33076 487
= 64 3740
imp 33078 89
imp 15213 33079
imp 33080 89
imp 33081 89
all 33082
imp 33083 89
imp 33076 89
imp 33085 15227
imp 15222 33086
imp 33087 89
imp 33084 33088
imp 33089 89
imp 33090 89
imp 33077 33091
imp 33092 89
imp 33093 89
imp 15183 33094
imp 33095 89
imp 33096 89
all 33097
imp 33098 89
imp 15178 33099
imp 33100 15245
imp 33101 89
imp 33102 3832
imp 33075 33103
imp 33056 33104
all 33105
all 33106
imp 21020 3734
imp 33108 89
imp 33109 89
all 33110
imp 33111 89
imp 11034 1759
all 33113
all 33114
imp 33115 11094
imp 33116 89
imp 33117 89
imp 393 33118
imp 33119 89
imp 33120 89
all 33121
imp 33122 89
imp 33123 89
all 33124
imp 33125 89
imp 33126 3797
imp 33127 89
imp 33128 89
all 33129
imp 33130 89
= 3740 0
imp 33132 487
= 64 3278
imp 33134 89
imp 2010 33135
imp 33136 89
imp 33137 89
all 33138
imp 33139 89
imp 33132 89
imp 33141 2018
imp 1596 33142
imp 33143 89
imp 33140 33144
imp 33145 89
imp 33146 89
imp 33133 33147
imp 33148 89
imp 33149 89
imp 3506 33150
imp 33151 89
imp 33152 89
all 33153
imp 33154 89
imp 3595 33155
imp 33156 3829
imp 33157 89
imp 33158 3832
imp 33131 33159
imp 33112 33160
all 33161
all 33162
all 33163
spec 3839 261 6063
spec 33164 398 33165
spec 33107 5 33166
spec 33051 127 33167
spec 32995 1 33168
mp 32776 33169 6063
mp 32945 33170 6063
mp 32711 33171 6063
subst 3589 127 8 33172 7500
= 32924 1
+ 1 25676
+ 51 33175
+ 8 262
+ 18 1058
= 1 33178
= 33178 1
+ 13 30171
+ 17642 13475
= 33182 1
+ 1 25677
spec 25826 25676 25828
+ 5 30171
+ 1 33186
+ 17 13475
+ 5 33188
= 33189 8
spec 25630 261 25631
refl 33187
law 33192
subst 33190 33186 25677 33191 33193
= 25914 31
spec 22 5 25857
spec 33195 30171 33196
subst 33183 33187 33184 33194 33197
subst 33183 33184 33176 33185 33198
+ 13 262
+ 17642 1058
= 33201 25914
= 1058 1
= 2128 25124
spec 15 261 6063
spec 33204 51 33205
= 1 13502
= 13502 1
= 13511 208
add0 261
law 33210
refl 30236
law 33212
subst 33209 30235 261 33211 33213
addS 261 0
law 33215
subst 33208 30236 262 33214 33216
refl 25874
law 33218
subst 33207 25874 262 33217 33219
subst 33203 25874 30171 33206 33220
refl 33200
law 33222
subst 33202 262 30171 33221 33223
= 33178 32925
spec 26974 1 26975
refl 33177
law 33227
subst 33225 8 13 33226 33228
subst 33180 33200 33181 33224 33229
subst 33180 33181 33176 33199 33230
subst 33179 33177 33176 33231 33228
+ 33175 51
+ 5 32922
+ 33234 51
= 33235 1
+ 25676 51
+ 1 33237
+ 32922 51
+ 5 33239
= 33240 8
= 33239 1
+ 5 25874
+ 17 13502
= 33244 25
refl 33243
law 33246
subst 33245 25874 30171 33206 33247
+ 32922 1
+ 17 2128
= 33249 33250
spec 17687 261 17688
spec 33251 51 33252
subst 33242 33243 33186 33248 33253
subst 33242 33186 25677 33191 33254
refl 33238
law 33256
subst 33241 33237 25677 33255 33257
+ 33234 1
+ 5 33249
= 33259 33260
spec 22 25676 25857
spec 33261 51 33262
subst 33236 33238 33184 33258 33263
subst 33236 33184 33176 33185 33264
= 32924 4244
+ 25676 1
= 32923 1
+ 5 25110
spec 32 261 25623
+ 17 27738
= 33271 25
spec 33204 1 33205
refl 25686
law 33274
subst 33272 1597 25110 33273 33275
spec 33251 1 33252
subst 33268 25686 33269 33276 33277
subst 33268 33269 33175 33270 33278
+ 33267 51
refl 33280
law 33281
subst 33266 33267 33175 33279 33282
subst 33174 33233 33176 33265 33283
subst 33174 33176 33177 33232 33284
subst 32926 8 127 33173 33285
subst 32751 25676 17 32921 33286
* 2720 3278
= 184 33288
imp 33289 89
all 33290
imp 33291 89
imp 33292 1759
all 33293
all 33294
s 4254
* 33296 5
s 33297
= 422 33298
imp 33299 89
all 33300
imp 33301 89
* 1 33298
+ 33303 127
= 17 33304
imp 33305 89
all 33306
imp 33307 89
imp 33308 89
imp 33302 33309
imp 33310 89
imp 33311 89
imp 33295 33312
imp 33313 89
imp 33314 89
imp 393 33315
imp 33316 89
imp 33317 89
all 33318
imp 33319 89
imp 33320 89
all 33321
imp 33322 89
imp 14488 4555
imp 28087 3450
imp 33325 89
imp 33326 89
all 33327
imp 33328 89
imp 33329 31617
imp 33330 89
imp 33331 89
imp 20717 33332
imp 33333 89
imp 33334 89
imp 33324 33335
imp 33336 89
imp 33337 89
all 33338
imp 33339 89
imp 14484 33340
imp 14546 2711
imp 33342 89
imp 33341 33343
imp 33344 89
imp 33345 89
imp 33323 33346
imp 33347 89
imp 33348 89
all 33349
imp 33350 89
* 3108 3145
= 184 33352
imp 33353 89
all 33354
imp 33355 89
imp 33356 1759
all 33357
all 33358
* 1739 3740
s 33360
* 33361 5
s 33362
= 422 33363
imp 33364 89
all 33365
imp 33366 89
* 1 33363
+ 33368 127
= 17 33369
imp 33370 89
all 33371
imp 33372 89
imp 33373 89
imp 33367 33374
imp 33375 89
imp 33376 89
imp 33359 33377
imp 33378 89
imp 33379 89
imp 393 33380
imp 33381 89
imp 33382 89
all 33383
imp 33384 89
imp 33385 89
all 33386
imp 33387 89
imp 5158 15639
imp 3274 5176
all 33390
all 33391
imp 33392 9163
imp 33393 89
imp 33394 89
imp 393 33395
imp 33396 89
imp 33397 89
all 33398
imp 33399 89
imp 33400 89
all 33401
imp 33402 89
imp 33403 3450
imp 33404 89
imp 33405 89
all 33406
imp 33407 89
imp 33408 5221
imp 33409 89
imp 33410 89
imp 20923 33411
imp 33412 89
imp 33413 89
imp 33389 33414
imp 33415 89
imp 33416 89
all 33417
imp 33418 89
imp 5153 33419
imp 5234 4555
imp 33421 89
imp 33420 33422
imp 33423 89
imp 33424 89
imp 33388 33425
imp 33426 89
imp 33427 89
all 33428
imp 33429 89
+ 128 51
= 261 33431
imp 32991 33432
imp 32858 33433
imp 33430 33434
* 3137 3109
= 184 33436
imp 33437 89
all 33438
imp 33439 89
imp 33440 1759
all 33441
all 33442
s 33288
* 33444 5
s 33445
= 422 33446
imp 33447 89
all 33448
imp 33449 89
* 1 33446
+ 33451 127
= 17 33452
imp 33453 89
all 33454
imp 33455 89
imp 33456 89
imp 33450 33457
imp 33458 89
imp 33459 89
imp 33443 33460
imp 33461 89
imp 33462 89
imp 393 33463
imp 33464 89
imp 33465 89
all 33466
imp 33467 89
imp 33468 89
all 33469
imp 33470 89
imp 15182 15758
imp 3141 15199
all 33473
all 33474
imp 33475 6032
imp 33476 89
imp 33477 89
imp 393 33478
imp 33479 89
imp 33480 89
all 33481
imp 33482 89
imp 33483 89
all 33484
imp 33485 89
imp 33486 3450
imp 33487 89
imp 33488 89
all 33489
imp 33490 89
imp 33491 22445
imp 33492 89
imp 33493 89
imp 21134 33494
imp 33495 89
imp 33496 89
imp 33472 33497
imp 33498 89
imp 33499 89
all 33500
imp 33501 89
imp 15178 33502
imp 15243 15639
imp 33504 89
imp 33503 33505
imp 33506 89
imp 33507 89
imp 33471 33508
imp 33509 89
imp 33510 89
all 33511
imp 33512 89
= 398 4367
imp 33046 33514
imp 32907 33515
imp 33513 33516
all 33517
* 3100 6285
= 184 33519
imp 33520 89
all 33521
imp 33522 89
imp 33523 1759
all 33524
all 33525
s 33352
* 33527 5
s 33528
= 422 33529
imp 33530 89
all 33531
imp 33532 89
* 1 33529
+ 33534 127
= 17 33535
imp 33536 89
all 33537
imp 33538 89
imp 33539 89
imp 33533 33540
imp 33541 89
imp 33542 89
imp 33526 33543
imp 33544 89
imp 33545 89
imp 393 33546
imp 33547 89
imp 33548 89
all 33549
imp 33550 89
imp 33551 89
all 33552
imp 33553 89
imp 33554 22677
imp 33555 89
imp 33556 89
all 33557
imp 33558 89
* 3100 3137
= 184 33560
imp 33561 89
all 33562
imp 33563 89
imp 33564 1759
all 33565
all 33566
s 32818
* 33568 5
s 33569
= 422 33570
imp 33571 89
all 33572
imp 33573 89
* 1 33570
+ 33575 127
= 17 33576
imp 33577 89
all 33578
imp 33579 89
imp 33580 89
imp 33574 33581
imp 33582 89
imp 33583 89
imp 33567 33584
imp 33585 89
imp 33586 89
imp 393 33587
imp 33588 89
imp 33589 89
all 33590
imp 33591 89
imp 33592 89
all 33593
imp 33594 89
imp 33595 22719
imp 33596 89
imp 33597 89
all 33598
imp 33599 89
imp 33102 4368
imp 33600 33601
imp 33559 33602
all 33603
all 33604
* 5999 1763
= 184 33606
imp 33607 89
all 33608
imp 33609 89
imp 33610 1759
all 33611
all 33612
* 3137 2026
s 33614
* 33615 5
s 33616
= 422 33617
imp 33618 89
all 33619
imp 33620 89
* 1 33617
+ 33622 127
= 17 33623
imp 33624 89
all 33625
imp 33626 89
imp 33627 89
imp 33621 33628
imp 33629 89
imp 33630 89
imp 33613 33631
imp 33632 89
imp 33633 89
imp 393 33634
imp 33635 89
imp 33636 89
all 33637
imp 33638 89
imp 33639 89
all 33640
imp 33641 89
imp 33642 26565
imp 33643 89
imp 33644 89
all 33645
imp 33646 89
imp 32270 26607
imp 33648 89
imp 33649 89
all 33650
imp 33651 89
imp 15313 4341
imp 33653 89
imp 33654 89
all 33655
imp 33656 89
imp 4347 15328
imp 15322 33658
imp 33659 89
imp 33657 33660
imp 33661 89
imp 33662 89
imp 4339 33663
imp 33664 89
imp 33665 89
imp 15283 33666
imp 33667 89
imp 33668 89
all 33669
imp 33670 89
imp 15278 33671
imp 33672 15346
imp 33673 89
imp 33674 4368
imp 33652 33675
imp 33647 33676
all 33677
all 33678
all 33679
imp 14484 33680
spec 4376 398 6063
spec 33681 261 33682
mp 2710 33683 6063
spec 33605 142 33684
spec 33518 17 33685
spec 33435 1 33686
mp 33351 33687 6063
mp 32817 33688 6063
mp 32711 33689 6063
subst 7378 32748 32746 33287 33690
mp 32747 6063 33691
intro 33692
gen 33693
mp 32713 32745 33694
intro 33695
dne 33696
mp 32684 6063 33697
intro 33698
gen 33699
mp 32672 32682 33700
intro 33701
dne 33702
mp 32645 6063 33703
intro 33704
gen 33705
mp 32597 32643 33706
intro 33707
dne 33708
intro 33709
intro 33710
gen 33711
gen 33712
intro 33713
gen 33714
mp 32484 32595 33715
intro 33716
gen 33717
mp 4469 32415 33718
intro 33719
= 261 208
imp 33721 89
all 33722
spec 708 142 6063
mp 1596 6063 6063
intro 33725
intro 33726
mp 3691 6063 33727
intro 33728
dne 33729
mp 1596 29316 33730
mp 1583 33724 33731
+ 18 51
= 127 33733
+ 32777 491
= 184 33735
imp 33736 89
all 33737
imp 33738 89
imp 33739 1759
all 33740
all 33741
+ 3886 261
s 33743
* 33744 5
s 33745
= 422 33746
imp 33747 89
all 33748
imp 33749 89
* 1 33746
+ 33751 127
= 17 33752
imp 33753 89
all 33754
imp 33755 89
imp 33756 89
imp 33750 33757
imp 33758 89
imp 33759 89
imp 33742 33760
imp 33761 89
imp 33762 89
imp 393 33763
imp 33764 89
imp 33765 89
all 33766
imp 33767 89
imp 33768 89
all 33769
imp 33770 89
imp 33771 31632
imp 33772 89
imp 33773 89
all 33774
imp 33775 89
imp 33776 89
all 33777
+ 32818 496
= 184 33779
imp 33780 89
all 33781
imp 33782 89
imp 33783 1759
all 33784
all 33785
+ 32598 398
s 33787
* 33788 5
s 33789
= 422 33790
imp 33791 89
all 33792
imp 33793 89
* 1 33790
+ 33795 127
= 17 33796
imp 33797 89
all 33798
imp 33799 89
imp 33800 89
imp 33794 33801
imp 33802 89
imp 33803 89
imp 33786 33804
imp 33805 89
imp 33806 89
imp 393 33807
imp 33808 89
imp 33809 89
all 33810
imp 33811 89
imp 33812 89
all 33813
imp 33814 89
imp 33815 3476
imp 33816 89
imp 33817 89
all 33818
imp 33819 89
imp 33820 89
all 33821
imp 33822 89
spec 3485 4761 6063
spec 33823 261 33824
+ 2812 51
= 142 33826
= 4262 0
imp 33828 487
= 64 32416
imp 33830 89
imp 14519 33831
imp 33832 89
imp 33833 89
all 33834
imp 33835 89
imp 33828 89
imp 33837 14530
imp 5142 33838
imp 33839 89
imp 33836 33840
imp 33841 89
imp 33842 89
imp 33829 33843
imp 33844 89
imp 33845 89
imp 14489 33846
imp 33847 89
imp 33848 89
all 33849
imp 33850 89
imp 14484 33851
imp 33852 14548
imp 33853 89
imp 33854 89
all 33855
= 32416 0
imp 33857 487
= 64 4254
imp 33859 89
imp 542 33860
imp 33861 89
imp 33862 89
all 33863
imp 33864 89
imp 33857 89
imp 33866 560
imp 553 33867
imp 33868 89
imp 33865 33869
imp 33870 89
imp 33871 89
imp 33858 33872
imp 33873 89
imp 33874 89
imp 488 33875
imp 33876 89
imp 33877 89
all 33878
imp 33879 89
imp 482 33880
imp 33881 578
imp 33882 89
imp 33883 89
all 33884
imp 33885 89
* 398 262
spec 1980 33887 6063
spec 33886 398 33888
+ 17596 51
= 261 33890
+ 4549 51
= 13 33892
imp 32853 32043
imp 33894 89
imp 33895 89
all 33896
imp 33897 89
imp 33815 5334
imp 33899 89
imp 33900 89
all 33901
imp 33902 89
+ 32867 992
= 184 33904
imp 33905 89
all 33906
imp 33907 89
imp 33908 1759
all 33909
all 33910
s 33735
* 33912 5
s 33913
= 422 33914
imp 33915 89
all 33916
imp 33917 89
* 1 33914
+ 33919 127
= 17 33920
imp 33921 89
all 33922
imp 33923 89
imp 33924 89
imp 33918 33925
imp 33926 89
imp 33927 89
imp 33911 33928
imp 33929 89
imp 33930 89
imp 393 33931
imp 33932 89
imp 33933 89
all 33934
imp 33935 89
imp 33936 89
all 33937
imp 33938 89
imp 33939 22504
imp 33940 89
imp 33941 89
all 33942
imp 33943 89
imp 32902 31805
imp 33945 89
imp 33946 89
all 33947
imp 33948 89
imp 33949 2502
imp 33944 33950
+ 33560 1604
= 184 33952
imp 33953 89
all 33954
imp 33955 89
imp 33956 1759
all 33957
all 33958
s 33779
* 33960 5
s 33961
= 422 33962
imp 33963 89
all 33964
imp 33965 89
* 1 33962
+ 33967 127
= 17 33968
imp 33969 89
all 33970
imp 33971 89
imp 33972 89
imp 33966 33973
imp 33974 89
imp 33975 89
imp 33959 33976
imp 33977 89
imp 33978 89
imp 393 33979
imp 33980 89
imp 33981 89
all 33982
imp 33983 89
imp 33984 89
all 33985
imp 33986 89
imp 33987 22719
imp 33988 89
imp 33989 89
all 33990
imp 33991 89
imp 33595 31874
imp 33993 89
imp 33994 89
all 33995
imp 33996 89
imp 33997 119
imp 33992 33998
all 33999
* 5999 3100
+ 34001 496
= 184 34002
imp 34003 89
all 34004
imp 34005 89
imp 34006 1759
all 34007
all 34008
+ 32867 398
s 34010
* 34011 5
s 34012
= 422 34013
imp 34014 89
all 34015
imp 34016 89
* 1 34013
+ 34018 127
= 17 34019
imp 34020 89
all 34021
imp 34022 89
imp 34023 89
imp 34017 34024
imp 34025 89
imp 34026 89
imp 34009 34027
imp 34028 89
imp 34029 89
imp 393 34030
imp 34031 89
imp 34032 89
all 34033
imp 34034 89
imp 34035 89
all 34036
imp 34037 89
imp 34038 26607
imp 34039 89
imp 34040 89
all 34041
imp 34042 89
= 184 34001
imp 34044 89
all 34045
imp 34046 89
imp 34047 1759
all 34048
all 34049
s 32867
* 34051 5
s 34052
= 422 34053
imp 34054 89
all 34055
imp 34056 89
* 1 34053
+ 34058 127
= 17 34059
imp 34060 89
all 34061
imp 34062 89
imp 34063 89
imp 34057 34064
imp 34065 89
imp 34066 89
imp 34050 34067
imp 34068 89
imp 34069 89
imp 393 34070
imp 34071 89
imp 34072 89
all 34073
imp 34074 89
imp 34075 89
all 34076
imp 34077 89
imp 34078 22853
imp 34079 89
imp 34080 89
all 34081
imp 34082 89
imp 34083 119
imp 34043 34084
all 34085
all 34086
imp 27068 34087
* 6066 992
+ 34089 496
= 184 34090
imp 34091 89
all 34092
imp 34093 89
imp 34094 1759
all 34095
all 34096
* 3100 491
+ 34098 398
s 34099
* 34100 5
s 34101
= 422 34102
imp 34103 89
all 34104
imp 34105 89
* 1 34102
+ 34107 127
= 17 34108
imp 34109 89
all 34110
imp 34111 89
imp 34112 89
imp 34106 34113
imp 34114 89
imp 34115 89
imp 34097 34116
imp 34117 89
imp 34118 89
imp 393 34119
imp 34120 89
imp 34121 89
all 34122
imp 34123 89
imp 34124 89
all 34125
imp 34126 89
imp 34127 26082
imp 34128 89
imp 34129 89
all 34130
imp 34131 89
= 184 34089
imp 34133 89
all 34134
imp 34135 89
imp 34136 1759
all 34137
all 34138
s 34098
* 34140 5
s 34141
= 422 34142
imp 34143 89
all 34144
imp 34145 89
* 1 34142
+ 34147 127
= 17 34148
imp 34149 89
all 34150
imp 34151 89
imp 34152 89
imp 34146 34153
imp 34154 89
imp 34155 89
imp 34139 34156
imp 34157 89
imp 34158 89
imp 393 34159
imp 34160 89
imp 34161 89
all 34162
imp 34163 89
imp 34164 89
all 34165
imp 34166 89
imp 34167 26037
imp 34168 89
imp 34169 89
all 34170
imp 34171 89
imp 34172 119
imp 34132 34173
all 34174
all 34175
imp 27112 34176
all 34177
spec 4019 491 6063
spec 34178 398 34179
spec 34088 17 34180
subst 14478 491 183 6063 25588
spec 107 183 6063
subst 4632 183 491 34182 34183
mp 29112 34181 34184
spec 34000 5 34185
spec 33951 142 34186
mp 33903 34187 6063
mp 33898 34188 6063
subst 476 5 142 34189 17110
= 1597 33892
imp 32714 2134
imp 16965 32717
imp 34193 89
imp 34194 89
all 34195
imp 34196 89
imp 34197 32977
imp 34198 89
imp 34199 89
imp 34192 34200
imp 34201 89
imp 34202 89
imp 16951 34203
imp 34204 89
imp 34205 89
all 34206
imp 34207 89
imp 33857 1209
imp 15613 33860
imp 34210 89
imp 34211 89
all 34212
imp 34213 89
imp 33866 5218
imp 5212 34215
imp 34216 89
imp 34214 34217
imp 34218 89
imp 34219 89
imp 34209 34220
imp 34221 89
imp 34222 89
imp 15599 34223
imp 34224 89
imp 34225 89
all 34226
imp 34227 89
imp 33043 4245
imp 34228 34229
= 4254 0
imp 34231 1209
= 64 33360
imp 34233 89
imp 15732 34234
imp 34235 89
imp 34236 89
all 34237
imp 34238 89
imp 34231 89
imp 34240 15227
imp 15222 34241
imp 34242 89
imp 34239 34243
imp 34244 89
imp 34245 89
imp 34232 34246
imp 34247 89
imp 34248 89
imp 15718 34249
imp 34250 89
imp 34251 89
all 34252
imp 34253 89
imp 33099 4245
imp 34254 34255
all 34256
= 7368 0
imp 34258 1209
* 2720 142
= 64 34260
imp 34261 89
imp 15887 34262
imp 34263 89
imp 34264 89
all 34265
imp 34266 89
imp 34258 89
imp 34268 15328
imp 15322 34269
imp 34270 89
imp 34267 34271
imp 34272 89
imp 34273 89
imp 34259 34274
imp 34275 89
imp 34276 89
imp 15873 34277
imp 34278 89
imp 34279 89
all 34280
imp 34281 89
imp 15313 544
imp 34283 89
imp 34284 89
all 34285
imp 34286 89
imp 34287 15895
imp 34288 89
imp 34289 89
imp 490 34290
imp 34291 89
imp 34292 89
imp 15283 34293
imp 34294 89
imp 34295 89
all 34296
imp 34297 89
imp 34298 4245
imp 34282 34299
all 34300
all 34301
imp 207 34302
imp 5142 34303
spec 4252 491 6063
spec 34304 1058 34305
mp 4782 6063 6063
intro 34307
intro 34308
mp 14483 6063 34309
intro 34310
dne 34311
mp 4782 34306 34312
= 0 1058
= 246 2026
imp 34315 89
all 34316
imp 34317 89
spec 18643 1058 18644
spec 250 398 6063
mp 34318 34319 34320
refl 1058
law 34322
subst 8564 1058 0 6063 34323
mp 34314 34321 34324
intro 34325
mp 32694 34313 34326
spec 34257 1 34327
spec 34230 127 34328
mp 33852 6063 6063
intro 34330
intro 34331
mp 33853 6063 34332
intro 34333
dne 34334
mp 14484 34335 6063
mp 33851 34329 34336
imp 14484 34208
imp 34338 16987
mp 34338 6063 6063
intro 34340
intro 34341
mp 34339 6063 34342
intro 34343
dne 34344
mp 14484 34345 6063
mp 34208 34337 34346
subst 460 1 30204 34347 7546
+ 261 25872
= 34349 1
= 1 33892
= 33892 1
= 33892 4244
refl 33890
law 34354
subst 34353 17596 25590 25790 34355
subst 34352 25866 25816 25883 34356
subst 34351 33890 25816 34357 34355
= 34349 1597
+ 142 30204
refl 34360
law 34361
subst 34359 30204 30169 30207 34362
subst 34350 30174 25816 30187 34363
subst 34350 25816 33890 34358 34364
subst 34191 30204 1 34348 34365
subst 33893 142 5 34190 34366
+ 3895 127
s 34368
= 34369 0
imp 34370 487
+ 4378 142
s 34372
= 64 34373
imp 34374 89
imp 14519 34375
imp 34376 89
imp 34377 89
all 34378
imp 34379 89
imp 34370 89
imp 34381 14530
imp 5142 34382
imp 34383 89
imp 34380 34384
imp 34385 89
imp 34386 89
imp 34371 34387
imp 34388 89
imp 34389 89
imp 14489 34390
imp 34391 89
imp 34392 89
all 34393
imp 34394 89
imp 14484 34395
imp 34396 14548
imp 34397 89
= 184 33960
imp 34399 89
all 34400
imp 34401 89
imp 34402 1759
all 34403
all 34404
s 33788
* 34406 5
s 34407
= 422 34408
imp 34409 89
all 34410
imp 34411 89
* 1 34408
+ 34413 127
= 17 34414
imp 34415 89
all 34416
imp 34417 89
imp 34418 89
imp 34412 34419
imp 34420 89
imp 34421 89
imp 34405 34422
imp 34423 89
imp 34424 89
imp 393 34425
imp 34426 89
imp 34427 89
all 34428
imp 34429 89
imp 34430 89
all 34431
imp 34432 89
imp 34433 33425
imp 34434 89
imp 34435 89
all 34436
imp 34437 89
s 33904
= 184 34439
imp 34440 89
all 34441
imp 34442 89
imp 34443 1759
all 34444
all 34445
s 33912
* 34447 5
s 34448
= 422 34449
imp 34450 89
all 34451
imp 34452 89
* 1 34449
+ 34454 127
= 17 34455
imp 34456 89
all 34457
imp 34458 89
imp 34459 89
imp 34453 34460
imp 34461 89
imp 34462 89
imp 34446 34463
imp 34464 89
imp 34465 89
imp 393 34466
imp 34467 89
imp 34468 89
all 34469
imp 34470 89
imp 34471 89
all 34472
imp 34473 89
imp 34474 33508
imp 34475 89
imp 34476 89
all 34477
imp 34478 89
= 34373 0
imp 34480 487
= 64 33744
imp 34482 89
imp 15065 34483
imp 34484 89
imp 34485 89
all 34486
imp 34487 89
imp 34480 89
imp 34489 5218
imp 5212 34490
imp 34491 89
imp 34488 34492
imp 34493 89
imp 34494 89
imp 34481 34495
imp 34496 89
imp 34497 89
imp 15051 34498
imp 34499 89
imp 34500 89
all 34501
imp 34502 89
imp 5153 34503
imp 34504 15087
imp 34505 89
= 398 25
imp 34506 34507
imp 34479 34508
imp 33944 34509
imp 33987 22635
imp 34511 89
imp 34512 89
all 34513
imp 34514 89
s 33952
= 184 34516
imp 34517 89
all 34518
imp 34519 89
imp 34520 1759
all 34521
all 34522
s 33960
* 34524 5
s 34525
= 422 34526
imp 34527 89
all 34528
imp 34529 89
* 1 34526
+ 34531 127
= 17 34532
imp 34533 89
all 34534
imp 34535 89
imp 34536 89
imp 34530 34537
imp 34538 89
imp 34539 89
imp 34523 34540
imp 34541 89
imp 34542 89
imp 393 34543
imp 34544 89
imp 34545 89
all 34546
imp 34547 89
imp 34548 89
all 34549
imp 34550 89
imp 34551 22719
imp 34552 89
imp 34553 89
all 34554
imp 34555 89
= 33744 0
imp 34557 487
= 64 33788
imp 34559 89
imp 15213 34560
imp 34561 89
imp 34562 89
all 34563
imp 34564 89
imp 34557 89
imp 34566 15227
imp 15222 34567
imp 34568 89
imp 34565 34569
imp 34570 89
imp 34571 89
imp 34558 34572
imp 34573 89
imp 34574 89
imp 15183 34575
imp 34576 89
imp 34577 89
all 34578
imp 34579 89
imp 15178 34580
imp 34581 15245
imp 34582 89
imp 34583 33047
imp 34556 34584
imp 34515 34585
all 34586
+ 34001 1739
= 184 34588
imp 34589 89
all 34590
imp 34591 89
imp 34592 1759
all 34593
all 34594
* 34439 5
s 34596
= 422 34597
imp 34598 89
all 34599
imp 34600 89
* 1 34597
+ 34602 127
= 17 34603
imp 34604 89
all 34605
imp 34606 89
imp 34607 89
imp 34601 34608
imp 34609 89
imp 34610 89
imp 34595 34611
imp 34612 89
imp 34613 89
imp 393 34614
imp 34615 89
imp 34616 89
all 34617
imp 34618 89
imp 34619 89
all 34620
imp 34621 89
imp 34622 26565
imp 34623 89
imp 34624 89
all 34625
imp 34626 89
s 34588
= 184 34628
imp 34629 89
all 34630
imp 34631 89
imp 34632 1759
all 34633
all 34634
s 34439
* 34636 5
s 34637
= 422 34638
imp 34639 89
all 34640
imp 34641 89
* 1 34638
+ 34643 127
= 17 34644
imp 34645 89
all 34646
imp 34647 89
imp 34648 89
imp 34642 34649
imp 34650 89
imp 34651 89
imp 34635 34652
imp 34653 89
imp 34654 89
imp 393 34655
imp 34656 89
imp 34657 89
all 34658
imp 34659 89
imp 34660 89
all 34661
imp 34662 89
imp 34663 26607
imp 34664 89
imp 34665 89
all 34666
imp 34667 89
= 33788 0
imp 34669 487
= 64 33912
imp 34671 89
imp 15313 34672
imp 34673 89
imp 34674 89
all 34675
imp 34676 89
imp 34669 89
imp 34678 15328
imp 15322 34679
imp 34680 89
imp 34677 34681
imp 34682 89
imp 34683 89
imp 34670 34684
imp 34685 89
imp 34686 89
imp 15283 34687
imp 34688 89
imp 34689 89
all 34690
imp 34691 89
imp 15278 34692
imp 34693 15346
imp 34694 89
imp 34695 3832
imp 34668 34696
imp 34627 34697
all 34698
all 34699
* 6066 5999
+ 34701 2720
= 184 34702
imp 34703 89
all 34704
imp 34705 89
imp 34706 1759
all 34707
all 34708
* 34516 5
s 34710
= 422 34711
imp 34712 89
all 34713
imp 34714 89
* 1 34711
+ 34716 127
= 17 34717
imp 34718 89
all 34719
imp 34720 89
imp 34721 89
imp 34715 34722
imp 34723 89
imp 34724 89
imp 34709 34725
imp 34726 89
imp 34727 89
imp 393 34728
imp 34729 89
imp 34730 89
all 34731
imp 34732 89
imp 34733 89
all 34734
imp 34735 89
imp 34736 3734
imp 34737 89
imp 34738 89
all 34739
imp 34740 89
s 34702
= 184 34742
imp 34743 89
all 34744
imp 34745 89
imp 34746 1759
all 34747
all 34748
s 34516
* 34750 5
s 34751
= 422 34752
imp 34753 89
all 34754
imp 34755 89
* 1 34752
+ 34757 127
= 17 34758
imp 34759 89
all 34760
imp 34761 89
imp 34762 89
imp 34756 34763
imp 34764 89
imp 34765 89
imp 34749 34766
imp 34767 89
imp 34768 89
imp 393 34769
imp 34770 89
imp 34771 89
all 34772
imp 34773 89
imp 34774 89
all 34775
imp 34776 89
imp 34777 3797
imp 34778 89
imp 34779 89
all 34780
imp 34781 89
= 33912 0
imp 34783 487
= 64 33960
imp 34785 89
imp 2010 34786
imp 34787 89
imp 34788 89
all 34789
imp 34790 89
imp 34783 89
imp 34792 2018
imp 1596 34793
imp 34794 89
imp 34791 34795
imp 34796 89
imp 34797 89
imp 34784 34798
imp 34799 89
imp 34800 89
imp 3506 34801
imp 34802 89
imp 34803 89
all 34804
imp 34805 89
imp 3595 34806
imp 34807 3829
imp 34808 89
imp 34809 3832
imp 34782 34810
imp 34741 34811
all 34812
all 34813
all 34814
spec 3839 29113 6063
spec 34815 491 34816
spec 34700 5 34817
spec 34587 261 34818
spec 34510 1 34819
mp 33903 34820 6063
imp 1906 33508
imp 34822 89
imp 34823 89
all 34824
imp 34825 89
s 29113
= 1 34369
+ 13430 127
s 34829
= 34830 13579
* 282 491
+ 34832 127
s 34833
= 34834 1
+ 17 30496
+ 51 34836
* 183 1058
* 282 2026
= 1 34839
= 34839 1
* 30634 13475
* 30169 13477
= 34843 1
+ 13475 13384
+ 13477 13386
= 34846 1
+ 398 13384
+ 51 34848
+ 491 13386
+ 51 34850
= 34851 246
= 34850 1
+ 17 30544
+ 127 30546
= 34855 128
refl 34854
law 34857
subst 34856 30544 30496 30549 34858
+ 491 128
+ 127 2713
= 34860 34861
spec 30515 17 30516
spec 34862 9458 34863
subst 34853 34854 34836 34859 34864
refl 34849
law 34866
subst 34852 34848 34836 34865 34867
+ 13477 1
+ 51 2713
= 34869 34870
spec 30195 398 30196
spec 34871 13384 34872
subst 34847 34849 34837 34868 34873
* 51 13475
+ 34875 13476
* 51 13477
+ 34877 13478
= 34878 1
+ 13475 13476
+ 13477 13478
= 34881 34869
refl 34880
law 34883
subst 34882 13476 13384 13499 34884
+ 1 13478
= 34878 34886
= 34877 1
* 51 51
+ 34889 7895
+ 34889 7134
= 34891 1
+ 51 7895
+ 51 7134
= 34894 246
refl 34893
law 34896
subst 34895 7895 398 24464 34897
+ 1 7134
= 34891 34899
spec 56 51 6063
refl 34890
law 34902
subst 34900 34889 51 34901 34903
subst 34892 34893 13475 34898 34904
* 51 246
+ 34889 55
= 34906 34907
* 51 8
+ 379 55
= 34909 34910
all 34911
spec 74 51 6063
spec 34912 51 34913
spec 34908 398 34914
subst 34888 34890 13475 34905 34915
refl 34876
law 34917
subst 34887 34875 13475 34916 34918
subst 34879 34880 34845 34885 34919
* 30169 1
+ 55 555
= 34921 34922
spec 10746 17 10747
spec 34923 13475 34924
subst 34844 34876 34845 34920 34925
subst 34844 34845 34837 34874 34926
* 30634 1058
* 30169 2026
= 34929 34921
refl 34928
law 34931
subst 34930 1058 13475 13526 34932
= 34839 13579
refl 34838
law 34935
subst 34934 183 30634 30839 34936
subst 34841 34928 34842 34933 34937
subst 34841 34842 34837 34927 34938
subst 34840 34838 34837 34939 34936
+ 34836 51
+ 127 30499
+ 34942 51
= 34943 1
+ 51 30496
+ 17 34945
spec 25664 30496 25665
+ 30496 51
+ 17 34948
+ 30499 51
+ 127 34950
= 34951 128
= 34950 1
+ 9458 13475
+ 9489 246
+ 51 30508
= 34955 34956
spec 30725 51 30726
spec 34957 398 34958
+ 9458 13502
+ 9489 13507
= 34961 30508
refl 34960
law 34963
subst 34962 13502 13475 13506 34964
spec 30739 51 30745
subst 34953 34960 34954 34965 34966
subst 34953 34954 34945 34959 34967
refl 34949
law 34969
subst 34952 34948 34945 34968 34970
+ 34942 1
+ 127 30738
= 34972 34973
spec 25748 30496 25749
spec 34974 51 34975
subst 34944 34949 34946 34971 34976
subst 34944 34946 34837 34947 34977
s 34836
= 1 34943
+ 34836 0
s 34981
+ 34942 0
s 34983
= 34984 208
add0 34836
law 34986
refl 34982
law 34988
subst 34985 34981 34836 34987 34989
addS 34836 0
law 34991
subst 34944 34982 34979 34990 34992
refl 34941
law 34994
subst 34980 34941 34979 34993 34995
= 34834 208
+ 859 17
= 34833 1
+ 30496 17
+ 30499 127
= 35001 1
+ 9458 32922
+ 9489 128
+ 127 30508
= 35004 35005
spec 30725 17 30726
spec 35006 398 35007
+ 398 17
+ 9458 35009
+ 9489 5396
= 35011 30508
spec 13504 17 13505
refl 35010
law 35014
subst 35012 35009 32922 35013 35015
spec 30739 17 30745
subst 35002 35010 35003 35016 35017
subst 35002 35003 34836 35008 35018
= 34833 4172
= 34832 1
* 30634 398
* 30169 491
= 35023 1
+ 7895 9458
+ 7134 9489
= 35026 13483
refl 35025
law 35028
subst 35027 7895 398 24464 35029
spec 34923 398 34924
subst 35024 35025 30544 35030 35031
subst 35024 30544 30496 30549 35032
= 34832 13430
refl 859
law 35035
subst 35034 183 30634 30839 35036
subst 35021 35022 30496 35033 35037
refl 34998
law 35039
subst 35020 859 30496 35038 35040
subst 34999 35000 34836 35019 35041
s 34998
refl 35043
law 35044
subst 34997 34998 34836 35042 35045
subst 34835 34979 34941 34996 35046
subst 34835 34941 34837 34978 35047
subst 34835 34837 34838 34940 35048
subst 34831 183 491 34182 35049
refl 34827
law 35051
subst 34828 34827 32424 35050 35052
subst 34826 32424 34827 35053 6063
mp 34438 34821 35054
subst 31736 32424 34827 35053 6063
mp 34398 35055 35056
subst 12543 8 33890 34367 35057
mp 33891 6063 35058
intro 35059
gen 35060
mp 33856 33889 35061
intro 35062
dne 35063
mp 33827 6063 35064
intro 35065
gen 35066
mp 33778 33825 35067
intro 35068
dne 35069
mp 33734 6063 35070
intro 35071
gen 35072
mp 33723 33732 35073
intro 35074
dne 35075
intro 35076
intro 35077
intro 35078
gen 35079
gen 35080
gen 35081
intro 35082
gen 35083
gen 35084
mp 4377 33720 35085
intro 35086
imp 2165 2896
imp 35088 89
imp 35089 89
all 35090
imp 35091 89
imp 2864 2222
imp 2176 35093
imp 35094 89
imp 35092 35095
imp 35096 89
imp 35097 89
imp 2894 35098
imp 35099 89
imp 35100 89
imp 2133 35101
imp 35102 89
imp 35103 89
all 35104
imp 35105 89
= 17 4244
imp 2245 35107
imp 35106 35108
imp 14671 35109
= 2856 0
imp 35111 1209
= 64 4386
imp 35113 89
imp 2790 35114
imp 35115 89
imp 35116 89
all 35117
imp 35118 89
imp 35111 89
imp 35120 2800
imp 2699 35121
imp 35122 89
imp 35119 35123
imp 35124 89
imp 35125 89
imp 35112 35126
imp 35127 89
imp 35128 89
imp 2775 35129
imp 35130 89
imp 35131 89
all 35132
imp 35133 89
imp 4171 4245
imp 35134 35135
imp 27331 35136
all 35137
imp 27334 29521
imp 35139 89
imp 35140 89
imp 393 35141
imp 35142 89
imp 35143 89
all 35144
imp 35145 89
imp 35146 89
all 35147
imp 35148 89
= 11580 0
imp 35150 1209
* 142 491
= 64 35152
imp 35153 89
imp 4812 35154
imp 35155 89
imp 35156 89
all 35157
imp 35158 89
imp 35150 89
imp 35160 14432
imp 4782 35161
imp 35162 89
imp 35159 35163
imp 35164 89
imp 35165 89
imp 35151 35166
imp 35167 89
imp 35168 89
imp 4778 35169
imp 35170 89
imp 35171 89
all 35172
imp 35173 89
imp 4848 17025
imp 35175 89
imp 35176 89
all 35177
imp 35178 89
imp 17031 14432
imp 4782 35180
imp 35181 89
imp 35179 35182
imp 35183 89
imp 35184 89
imp 4574 35185
imp 35186 89
imp 35187 89
imp 4834 35188
imp 35189 89
imp 35190 89
all 35191
imp 35192 89
imp 35193 4245
imp 35174 35194
imp 35149 35195
all 35196
all 35197
imp 2779 4118
imp 35199 89
imp 35200 89
imp 393 35201
imp 35202 89
imp 35203 89
all 35204
imp 35205 89
imp 35206 89
all 35207
imp 35208 89
= 9489 0
imp 35210 1209
= 64 30720
imp 35212 89
imp 16151 35213
imp 35214 89
imp 35215 89
all 35216
imp 35217 89
imp 35210 89
imp 35219 14530
imp 5142 35220
imp 35221 89
imp 35218 35222
imp 35223 89
imp 35224 89
imp 35211 35225
imp 35226 89
imp 35227 89
imp 16136 35228
imp 35229 89
imp 35230 89
all 35231
imp 35232 89
imp 14519 18092
imp 35234 89
imp 35235 89
all 35236
imp 35237 89
imp 18098 14530
imp 5142 35239
imp 35240 89
imp 35238 35241
imp 35242 89
imp 35243 89
imp 18076 35244
imp 35245 89
imp 35246 89
imp 14489 35247
imp 35248 89
imp 35249 89
all 35250
imp 35251 89
imp 35252 4173
imp 35233 35253
imp 35209 35254
all 35255
all 35256
all 35257
imp 554 35258
imp 1596 35259
imp 4801 4118
imp 35261 89
imp 35262 89
imp 393 35263
imp 35264 89
imp 35265 89
all 35266
imp 35267 89
imp 35268 89
all 35269
imp 35270 89
imp 15613 4134
imp 35272 89
imp 35273 89
all 35274
imp 35275 89
imp 4140 5218
imp 5212 35277
imp 35278 89
imp 35276 35279
imp 35280 89
imp 35281 89
imp 4131 35282
imp 35283 89
imp 35284 89
imp 15599 35285
imp 35286 89
imp 35287 89
all 35288
imp 35289 89
imp 15065 2918
imp 35291 89
imp 35292 89
all 35293
imp 35294 89
imp 35295 15621
imp 35296 89
imp 35297 89
imp 4155 35298
imp 35299 89
imp 35300 89
imp 15051 35301
imp 35302 89
imp 35303 89
all 35304
imp 35305 89
imp 35306 4173
imp 35290 35307
imp 35271 35308
all 35309
all 35310
all 35311
imp 2893 35312
imp 2176 35313
all 35314
spec 4183 127 6063
spec 35315 17 35316
spec 35260 51 35317
mp 1203 35318 6063
mp 1951 35319 6063
spec 35198 127 35320
spec 35138 5 35321
spec 35110 1 35322
mp 14014 35323 14857
mp 4243 35324 6063
mp 3522 35325 6063
intro 35326
intro 35327
gen 35328
gen 35329
intro 35330
intro 35331
gen 35332
gen 35333
mp 4253 35087 35334
intro 35335
imp 4188 418
all 35337
all 35338
imp 35339 4207
imp 35340 89
imp 35341 89
imp 393 35342
imp 35343 89
imp 35344 89
all 35345
imp 35346 89
imp 35347 89
all 35348
imp 35349 89
* 127 142
s 35351
+ 35352 1
= 35353 4193
imp 35354 89
all 35355
imp 35356 89
+ 4198 35351
= 17 35358
imp 35359 89
all 35360
imp 35361 89
imp 35362 89
imp 35357 35363
imp 35364 89
imp 35365 89
imp 35339 35366
imp 35367 89
imp 35368 89
imp 393 35369
imp 35370 89
imp 35371 89
all 35372
imp 35373 89
imp 35374 89
all 35375
imp 35376 89
imp 446 35377
spec 1099 1 6063
spec 1098 0 35379
spec 35378 51 35380
spec 650 1 6063
mp 650 35381 35382
subst 35350 55 1 8161 35383
gen 35384
mp 4219 35336 35385
intro 35386
+ 5 142
= 17 35388
= 4132 0
imp 35390 489
* 261 491
= 64 35392
imp 35393 89
imp 16929 35394
imp 35395 89
imp 35396 89
all 35397
imp 35398 89
imp 35390 89
imp 35400 14432
imp 4782 35401
imp 35402 89
imp 35399 35403
imp 35404 89
imp 35405 89
imp 35391 35406
imp 35407 89
imp 35408 89
imp 16915 35409
imp 35410 89
imp 35411 89
all 35412
imp 35413 89
= 35392 0
imp 35415 487
* 398 496
= 64 35417
imp 35418 89
imp 14519 35419
imp 35420 89
imp 35421 89
all 35422
imp 35423 89
imp 35415 89
imp 35425 14530
imp 5142 35426
imp 35427 89
imp 35424 35428
imp 35429 89
imp 35430 89
imp 35416 35431
imp 35432 89
imp 35433 89
imp 14489 35434
imp 35435 89
imp 35436 89
all 35437
imp 35438 89
+ 17 261
= 1 35440
imp 35439 35441
= 35388 0
imp 2717 35443
imp 4130 35443
+ 491 1604
= 184 35446
imp 35447 89
all 35448
imp 35449 89
imp 35450 2736
all 35451
all 35452
+ 261 496
s 35454
* 35455 5
s 35456
= 422 35457
imp 35458 89
all 35459
imp 35460 89
* 1 35457
+ 35462 127
= 17 35463
imp 35464 89
all 35465
imp 35466 89
imp 35467 89
imp 35461 35468
imp 35469 89
imp 35470 89
imp 35453 35471
imp 35472 89
imp 35473 89
imp 393 35474
imp 35475 89
imp 35476 89
all 35477
imp 35478 89
imp 35479 89
all 35480
imp 35481 89
imp 35482 4134
imp 35483 89
imp 35484 89
all 35485
imp 35486 89
imp 35487 4143
imp 35488 89
imp 35489 89
imp 35445 35490
imp 35491 89
imp 35492 89
imp 35444 35493
imp 35494 89
= 35440 0
imp 4777 35496
imp 35390 35496
+ 496 1739
= 184 35499
imp 35500 89
all 35501
imp 35502 89
imp 35503 4798
all 35504
all 35505
+ 398 992
s 35507
* 35508 5
s 35509
= 422 35510
imp 35511 89
all 35512
imp 35513 89
* 1 35510
+ 35515 127
= 17 35516
imp 35517 89
all 35518
imp 35519 89
imp 35520 89
imp 35514 35521
imp 35522 89
imp 35523 89
imp 35506 35524
imp 35525 89
imp 35526 89
imp 393 35527
imp 35528 89
imp 35529 89
all 35530
imp 35531 89
imp 35532 89
all 35533
imp 35534 89
imp 35535 35394
imp 35536 89
imp 35537 89
all 35538
imp 35539 89
imp 35540 35403
imp 35541 89
imp 35542 89
imp 35498 35543
imp 35544 89
imp 35545 89
imp 35497 35546
imp 35547 89
= 35417 0
imp 35549 487
* 491 992
= 64 35551
imp 35552 89
imp 15065 35553
imp 35554 89
imp 35555 89
all 35556
imp 35557 89
imp 35549 89
imp 35559 5218
imp 5212 35560
imp 35561 89
imp 35558 35562
imp 35563 89
imp 35564 89
imp 35550 35565
imp 35566 89
imp 35567 89
imp 15051 35568
imp 35569 89
imp 35570 89
all 35571
imp 35572 89
+ 127 398
= 1 35574
imp 35573 35575
all 35576
imp 35548 35577
= 35551 0
imp 35579 487
* 496 1604
= 64 35581
imp 35582 89
imp 15213 35583
imp 35584 89
imp 35585 89
all 35586
imp 35587 89
imp 35579 89
imp 35589 15227
imp 15222 35590
imp 35591 89
imp 35588 35592
imp 35593 89
imp 35594 89
imp 35580 35595
imp 35596 89
imp 35597 89
imp 15183 35598
imp 35599 89
imp 35600 89
all 35601
imp 35602 89
imp 35603 476
all 35604
imp 35436 35605
all 35606
imp 17293 476
all 35608
imp 15081 35609
all 35610
all 35611
spec 2251 398 6063
spec 35612 1066 35613
spec 35607 35388 35614
spec 35578 1 35615
= 4948 2028
imp 35617 89
all 35618
imp 35619 89
+ 2033 398
= 17 35621
imp 35622 89
all 35623
imp 35624 89
imp 35625 89
imp 35620 35626
imp 35627 89
imp 35628 89
imp 2154 35629
imp 35630 89
imp 35631 89
imp 393 35632
imp 35633 89
imp 35634 89
all 35635
imp 35636 89
imp 35637 89
all 35638
imp 35639 89
= 2074 491
imp 35641 89
imp 4812 35642
imp 35643 89
imp 35644 89
all 35645
imp 35646 89
= 14427 17
imp 35648 89
all 35649
imp 35650 89
imp 35651 89
imp 17031 35652
imp 4782 35653
imp 35654 89
imp 35647 35655
imp 35656 89
imp 35657 89
imp 4556 35658
imp 35659 89
imp 35660 89
imp 4778 35661
imp 35662 89
* 1 398
= 35664 0
imp 35665 35496
= 2074 1027
imp 35667 89
imp 35535 35668
imp 35669 89
imp 35670 89
all 35671
imp 35672 89
imp 35665 89
imp 35674 35652
imp 4782 35675
imp 35676 89
imp 35673 35677
imp 35678 89
imp 35679 89
imp 35666 35680
imp 35681 89
imp 35682 89
imp 35497 35683
imp 35684 89
imp 4305 35685
imp 35663 35686
imp 17031 35687
imp 4782 35688
imp 15639 489
= 1295 496
imp 35691 89
imp 15546 35692
imp 35693 89
imp 35694 89
all 35695
imp 35696 89
= 14525 127
imp 35698 89
all 35699
imp 35700 89
imp 35701 89
imp 18098 35702
imp 5142 35703
imp 35704 89
imp 35697 35705
imp 35706 89
imp 35707 89
imp 35690 35708
imp 35709 89
imp 35710 89
imp 15532 35711
imp 35712 89
imp 14488 4035
= 13430 0
imp 35715 4035
imp 4044 14505
all 35717
all 35718
imp 35719 4065
imp 35720 89
imp 35721 89
imp 393 35722
imp 35723 89
imp 35724 89
all 35725
imp 35726 89
imp 35727 89
all 35728
imp 35729 89
= 1295 497
imp 35731 89
imp 35730 35732
imp 35733 89
imp 35734 89
all 35735
imp 35736 89
imp 35715 89
imp 35738 35702
imp 5142 35739
imp 35740 89
imp 35737 35741
imp 35742 89
imp 35743 89
imp 35716 35744
imp 35745 89
imp 35746 89
imp 35714 35747
imp 35748 89
imp 5354 35749
imp 35713 35750
imp 18098 35751
imp 5142 35752
all 35753
imp 15758 2134
= 1295 992
imp 35756 89
imp 5270 35757
imp 35758 89
imp 35759 89
all 35760
imp 35761 89
= 5213 127
imp 35763 89
all 35764
imp 35765 89
imp 35766 89
imp 18271 35767
imp 5212 35768
imp 35769 89
imp 35762 35770
imp 35771 89
imp 35772 89
imp 35755 35773
imp 35774 89
imp 35775 89
imp 5256 35776
imp 35777 89
= 25745 0
imp 5158 35779
* 1 496
= 35781 0
imp 35782 35779
= 184 27887
imp 35784 89
all 35785
imp 35786 89
imp 35787 5176
all 35788
all 35789
s 27916
* 35791 5
s 35792
= 422 35793
imp 35794 89
all 35795
imp 35796 89
* 1 35793
+ 35798 127
= 17 35799
imp 35800 89
all 35801
imp 35802 89
imp 35803 89
imp 35797 35804
imp 35805 89
imp 35806 89
imp 35790 35807
imp 35808 89
imp 35809 89
imp 393 35810
imp 35811 89
imp 35812 89
all 35813
imp 35814 89
imp 35815 89
all 35816
imp 35817 89
= 1295 1211
imp 35819 89
imp 35818 35820
imp 35821 89
imp 35822 89
all 35823
imp 35824 89
imp 35782 89
imp 35826 35767
imp 5212 35827
imp 35828 89
imp 35825 35829
imp 35830 89
imp 35831 89
imp 35783 35832
imp 35833 89
imp 35834 89
imp 35780 35835
imp 35836 89
imp 15654 35837
imp 35778 35838
imp 18271 35839
imp 5212 35840
all 35841
all 35842
= 1295 1604
imp 35844 89
imp 22524 35845
imp 35846 89
imp 35847 89
all 35848
imp 35849 89
= 7893 127
imp 35851 89
all 35852
imp 35853 89
imp 35854 89
imp 19286 35855
imp 15222 35856
imp 35857 89
imp 35850 35858
imp 35859 89
imp 35860 89
imp 27157 35861
imp 35862 89
imp 35863 89
imp 22510 35864
imp 35865 89
imp 15182 4035
* 1 992
= 35868 0
imp 35869 4035
imp 4044 15199
all 35871
all 35872
imp 35873 4065
imp 35874 89
imp 35875 89
imp 393 35876
imp 35877 89
imp 35878 89
all 35879
imp 35880 89
imp 35881 89
all 35882
imp 35883 89
= 1295 1605
imp 35885 89
imp 35884 35886
imp 35887 89
imp 35888 89
all 35889
imp 35890 89
imp 35869 89
imp 35892 35855
imp 15222 35893
imp 35894 89
imp 35891 35895
imp 35896 89
imp 35897 89
imp 35870 35898
imp 35899 89
imp 35900 89
imp 35867 35901
imp 35902 89
imp 15777 35903
imp 35866 35904
imp 19286 35905
imp 15222 35906
all 35907
all 35908
all 35909
imp 22697 2167
imp 35911 89
imp 35912 89
all 35913
imp 35914 89
= 15323 127
imp 35916 89
all 35917
imp 35918 89
imp 35919 89
imp 2177 35920
imp 15322 35921
imp 35922 89
imp 35915 35923
imp 35924 89
imp 35925 89
imp 2135 35926
imp 35927 89
imp 35928 89
imp 22683 35929
imp 35930 89
imp 15282 4035
imp 4044 15299
all 35933
all 35934
imp 35935 4065
imp 35936 89
imp 35937 89
imp 393 35938
imp 35939 89
imp 35940 89
all 35941
imp 35942 89
imp 35943 89
all 35944
imp 35945 89
imp 35946 4078
imp 35947 89
imp 35948 89
all 35949
imp 35950 89
imp 4084 35920
imp 15322 35952
imp 35953 89
imp 35951 35954
imp 35955 89
imp 35956 89
imp 4039 35957
imp 35958 89
imp 35959 89
imp 35932 35960
imp 35961 89
imp 15932 35962
imp 35931 35963
imp 2177 35964
imp 15322 35965
all 35966
all 35967
all 35968
all 35969
spec 4104 398 6063
spec 35970 261 35971
spec 35910 5 35972
spec 35843 1 35973
spec 35754 142 35974
spec 35689 127 35975
mp 2699 35976 6063
mp 2712 35977 6063
mp 4168 35978 6063
mp 35640 35979 6063
mp 35495 35616 35980
spec 35442 17 35981
mp 35414 35982 6063
mp 35389 6063 35983
intro 35984
gen 35985
mp 4170 6063 35986
intro 35987
dne 35988
intro 35989
intro 35990
intro 35991
gen 35992
gen 35993
gen 35994
intro 35995
intro 35996
gen 35997
gen 35998
gen 35999
mp 4184 35387 36000
intro 36001
= 148 0
imp 2717 36003
= 620 0
imp 36005 36003
+ 1604 496
= 184 36007
imp 36008 89
all 36009
imp 36010 89
imp 36011 2736
all 36012
all 36013
s 1491
* 36015 5
s 36016
= 422 36017
imp 36018 89
all 36019
imp 36020 89
* 1 36017
+ 36022 127
= 17 36023
imp 36024 89
all 36025
imp 36026 89
imp 36027 89
imp 36021 36028
imp 36029 89
imp 36030 89
imp 36014 36031
imp 36032 89
imp 36033 89
imp 393 36034
imp 36035 89
imp 36036 89
all 36037
imp 36038 89
imp 36039 89
all 36040
imp 36041 89
= 4037 9458
imp 36043 89
imp 36042 36044
imp 36045 89
imp 36046 89
all 36047
imp 36048 89
imp 36005 89
= 2758 142
imp 36051 89
all 36052
imp 36053 89
imp 36054 89
imp 36050 36055
imp 2699 36056
imp 36057 89
imp 36049 36058
imp 36059 89
imp 36060 89
imp 36006 36061
imp 36062 89
imp 36063 89
imp 36004 36064
imp 36065 89
= 378 51
imp 36067 89
all 36068
imp 36069 89
spec 196 51 6063
imp 11381 454
imp 4782 36072
imp 123 454
imp 471 36074
all 36075
spec 140 377 6063
spec 36076 398 36077
spec 36073 51 36078
mp 2699 36079 6063
mp 2717 36080 6063
mp 36070 36071 36081
intro 36082
dne 36083
intro 36084
mp 36004 6063 36085
= 0 620
= 246 9458
imp 36088 89
all 36089
imp 36090 89
spec 18643 620 18644
= 246 163
imp 36093 89
all 36094
imp 36095 89
imp 659 36096
imp 840 36097
spec 666 5 6063
spec 36098 261 36099
imp 2790 659
imp 5354 659
all 36102
spec 1310 398 6063
mp 2699 32305 6063
mp 4548 36104 36105
spec 36103 17 36106
spec 36101 5 36107
mp 16885 36108 6063
mp 655 36100 36109
mp 4905 36110 16245
mp 36091 36092 36111
= 1 9458
refl 620
law 36114
subst 36113 620 0 6063 36115
mp 36087 36112 36116
intro 36117
mp 36005 36118 6063
intro 36119
dne 36120
intro 36121
mp 36006 6063 36122
= 35353 4051
imp 36124 89
all 36125
imp 36126 89
+ 4056 35351
= 17 36128
imp 36129 89
all 36130
imp 36131 89
imp 36132 89
imp 36127 36133
imp 36134 89
imp 36135 89
imp 4047 36136
imp 36137 89
imp 36138 89
imp 393 36139
imp 36140 89
imp 36141 89
all 36142
imp 36143 89
imp 36144 89
all 36145
imp 36146 89
* 64 127
= 36148 620
imp 36149 89
imp 36147 36150
imp 36151 89
spec 36047 64 6063
s 2487
+ 36154 1
= 36155 36017
imp 36156 89
all 36157
imp 36158 89
+ 36022 2487
= 17 36160
imp 36161 89
all 36162
imp 36163 89
imp 36164 89
imp 36159 36165
imp 36166 89
imp 36167 89
imp 36014 36168
imp 36169 89
imp 36170 89
imp 393 36171
imp 36172 89
imp 36173 89
all 36174
imp 36175 89
imp 36176 89
all 36177
imp 36178 89
imp 2790 36179
+ 1739 398
= 184 36181
imp 36182 89
all 36183
imp 36184 89
imp 36185 4798
all 36186
all 36187
+ 992 142
s 36189
* 36190 5
s 36191
= 1501 36192
imp 36193 89
all 36194
imp 36195 89
* 1 36192
+ 36197 1499
= 17 36198
imp 36199 89
all 36200
imp 36201 89
imp 36202 89
imp 36196 36203
imp 36204 89
imp 36205 89
imp 36188 36206
imp 36207 89
imp 36208 89
imp 393 36209
imp 36210 89
imp 36211 89
all 36212
imp 36213 89
imp 36214 89
all 36215
imp 36216 89
imp 5354 36217
all 36218
+ 2720 398
= 184 36220
imp 36221 89
all 36222
imp 36223 89
imp 36224 14505
all 36225
all 36226
+ 1604 142
s 36228
* 36229 5
s 36230
= 1501 36231
imp 36232 89
all 36233
imp 36234 89
* 1 36231
+ 36236 1499
= 17 36237
imp 36238 89
all 36239
imp 36240 89
imp 36241 89
imp 36235 36242
imp 36243 89
imp 36244 89
imp 36227 36245
imp 36246 89
imp 36247 89
imp 393 36248
imp 36249 89
imp 36250 89
all 36251
imp 36252 89
imp 36253 89
all 36254
imp 36255 89
imp 15654 36256
all 36257
all 36258
imp 4305 36259
imp 1495 5176
all 36261
all 36262
imp 36263 1519
imp 36264 89
imp 36265 89
imp 393 36266
imp 36267 89
imp 36268 89
all 36269
imp 36270 89
imp 36271 89
all 36272
imp 36273 89
imp 15777 36274
all 36275
all 36276
imp 5354 36277
all 36278
spec 1536 398 6063
spec 36279 142 36280
spec 36260 1 36281
mp 2165 36282 6063
spec 36219 17 36283
spec 36180 5 36284
mp 16885 36285 6063
mp 36147 6063 36286
* 1408 142
= 36288 1
* 5 1295
* 17 1168
= 36291 70
refl 36290
law 36293
subst 36292 1295 261 6063 36294
* 1 1127
= 1 36291
= 36291 1
* 1408 1
* 5 70
= 36299 36300
spec 85 5 10677
spec 36301 127 36302
* 59 127
* 69 142
= 36305 4037
= 70 2074
spec 66 5 6063
spec 36307 1 36308
refl 36304
law 36310
subst 36306 59 64 36309 36311
= 1 36305
* 163 1
* 127 59
= 36314 36315
all 36316
spec 86 5 6063
spec 36317 1 36318
spec 84 127 36319
subst 36313 36304 36290 36320 36311
subst 36298 36304 36148 36312 36321
subst 36298 36148 36296 36303 36322
subst 36297 36290 36296 36323 36294
subst 36289 36296 36290 36324 36303
subst 36289 36290 620 36295 36325
mp 36149 36287 36326
intro 36327
mp 36152 36153 36328
intro 36329
mp 36049 6063 36330
= 4037 398
imp 36332 89
imp 4305 36333
imp 36334 89
imp 36335 89
all 36336
imp 36337 89
imp 2712 36055
imp 2699 36339
imp 36340 89
imp 36338 36341
imp 36342 89
imp 36343 89
imp 16392 36344
imp 36345 89
imp 36346 89
imp 4291 36347
imp 36348 89
imp 4777 2711
imp 28049 5192
imp 36351 89
imp 36352 89
imp 393 36353
imp 36354 89
imp 36355 89
all 36356
imp 36357 89
imp 36358 89
all 36359
imp 36360 89
imp 36361 17025
imp 36362 89
imp 36363 89
all 36364
imp 36365 89
imp 36366 35182
imp 36367 89
imp 36368 89
imp 28172 36369
imp 36370 89
imp 36371 89
imp 36350 36372
imp 36373 89
imp 36374 35181
imp 35249 35240
all 36376
imp 15081 15072
all 36378
all 36379
spec 2114 398 6063
spec 36380 261 36381
spec 36377 142 36382
spec 36375 127 36383
mp 36349 36384 6063
mp 2699 36385 6063
mp 2712 36386 6063
intro 36387
intro 36388
mp 36057 36331 36389
intro 36390
mp 36060 36123 36391
intro 36392
mp 36063 36086 36393
intro 36394
intro 36395
mp 2166 6063 6063
intro 36397
intro 36398
mp 2168 6063 36399
intro 36400
dne 36401
mp 2166 36396 36402
intro 36403
mp 2165 6063 6063
intro 36405
intro 36406
mp 2168 6063 36407
intro 36408
dne 36409
mp 2165 36404 36410
intro 36411
mp 2169 36412 6063
mp 36066 6063 36413
intro 36414
gen 36415
mp 2171 6063 36416
intro 36417
dne 36418
intro 36419
mp 2185 6063 6063
intro 36421
intro 36422
mp 2187 6063 36423
intro 36424
dne 36425
mp 2185 36420 36426
intro 36427
mp 2172 6063 6063
intro 36429
intro 36430
mp 2187 6063 36431
intro 36432
dne 36433
mp 2172 36428 36434
intro 36435
mp 2188 6063 6063
intro 36437
intro 36438
mp 2190 6063 36439
intro 36440
dne 36441
mp 2188 36436 36442
intro 36443
mp 2135 6063 6063
intro 36445
intro 36446
mp 2190 6063 36447
intro 36448
dne 36449
mp 2135 36444 36450
intro 36451
mp 2191 6063 6063
intro 36453
intro 36454
mp 2193 6063 36455
intro 36456
dne 36457
mp 2191 36452 36458
intro 36459
mp 2133 6063 6063
intro 36461
intro 36462
mp 2193 6063 36463
intro 36464
dne 36465
mp 2133 36460 36466
intro 36467
mp 2194 36468 6063
intro 36469
intro 36470
intro 36471
intro 36472
gen 36473
gen 36474
gen 36475
gen 36476
gen 36477
gen 36478
mp 4105 36002 36479
intro 36480
s 6
+ 36482 1
= 36483 127
imp 36484 89
all 36485
imp 36486 89
+ 3886 1798
= 184 36488
imp 36489 89
all 36490
imp 36491 89
imp 36492 1759
all 36493
all 36494
+ 3895 1058
s 36496
* 36497 5
s 36498
= 422 36499
imp 36500 89
all 36501
imp 36502 89
* 1 36499
+ 36504 127
= 17 36505
imp 36506 89
all 36507
imp 36508 89
imp 36509 89
imp 36503 36510
imp 36511 89
imp 36512 89
imp 36495 36513
imp 36514 89
imp 36515 89
imp 393 36516
imp 36517 89
imp 36518 89
all 36519
imp 36520 89
imp 36521 89
all 36522
imp 36523 89
imp 36524 3947
imp 36525 89
imp 36526 89
all 36527
imp 36528 89
imp 36529 4013
all 36530
all 36531
imp 36487 36532
imp 4017 36533
all 36534
+ 4378 0
= 184 36536
imp 36537 89
all 36538
imp 36539 89
imp 36540 1759
all 36541
all 36542
+ 4386 0
s 36544
* 36545 5
s 36546
= 422 36547
imp 36548 89
all 36549
imp 36550 89
* 1 36547
+ 36552 127
= 17 36553
imp 36554 89
all 36555
imp 36556 89
imp 36557 89
imp 36551 36558
imp 36559 89
imp 36560 89
imp 36543 36561
imp 36562 89
imp 36563 89
imp 393 36564
imp 36565 89
imp 36566 89
all 36567
imp 36568 89
imp 36569 89
all 36570
imp 36571 89
imp 36572 3797
imp 36573 89
imp 36574 89
all 36575
imp 36576 89
imp 4414 4456
imp 36578 89
imp 36579 89
all 36580
imp 36581 89
imp 36582 119
imp 36577 36583
all 36584
all 36585
imp 655 36586
ind 4017
imp 3987 4327
imp 36589 89
imp 36590 89
all 36591
imp 36592 89
imp 4012 2502
imp 36593 36594
imp 17186 89
imp 32633 36596
imp 36597 89
imp 36598 89
all 36599
imp 36600 89
imp 32633 32665
imp 36602 89
imp 36603 89
all 36604
imp 36605 89
imp 36606 119
imp 36601 36607
all 36608
imp 32812 3623
imp 36610 89
imp 36611 89
all 36612
imp 36613 89
imp 32812 3650
imp 36615 89
imp 36616 89
all 36617
imp 36618 89
imp 36619 119
imp 36614 36620
all 36621
all 36622
spec 3660 719 6063
spec 36623 127 36624
spec 36609 5 36625
spec 36595 1 36626
imp 1906 4327
imp 36628 89
imp 36629 89
all 36630
imp 36631 89
+ 719 0
+ 2487 0
= 36634 1
= 1 2487
= 1952 4037
spec 66 127 6063
spec 36637 17 36638
refl 719
law 36640
subst 36636 719 2615 36639 36641
+ 2615 0
add0 2615
law 36644
= 36634 28994
refl 36633
law 36647
subst 36646 719 2615 36639 36648
subst 36635 36643 2615 36645 36649
subst 36635 2615 719 36642 36650
subst 36632 36633 719 36651 6063
mp 4419 36627 36652
mp 36582 36653 6063
intro 36654
intro 36655
gen 36656
gen 36657
intro 36658
mp 36587 36588 36659
+ 32598 992
= 184 36661
imp 36662 89
all 36663
imp 36664 89
imp 36665 1759
all 36666
all 36667
+ 4378 491
s 36669
* 36670 5
s 36671
= 422 36672
imp 36673 89
all 36674
imp 36675 89
* 1 36672
+ 36677 127
= 17 36678
imp 36679 89
all 36680
imp 36681 89
imp 36682 89
imp 36676 36683
imp 36684 89
imp 36685 89
imp 36668 36686
imp 36687 89
imp 36688 89
imp 393 36689
imp 36690 89
imp 36691 89
all 36692
imp 36693 89
imp 36694 89
all 36695
imp 36696 89
imp 36697 32665
imp 36698 89
imp 36699 89
all 36700
imp 36701 89
imp 36702 89
all 36703
+ 32777 1604
= 184 36705
imp 36706 89
all 36707
imp 36708 89
imp 36709 1759
all 36710
all 36711
s 3887
* 36713 5
s 36714
= 422 36715
imp 36716 89
all 36717
imp 36718 89
* 1 36715
+ 36720 127
= 17 36721
imp 36722 89
all 36723
imp 36724 89
imp 36725 89
imp 36719 36726
imp 36727 89
imp 36728 89
imp 36712 36729
imp 36730 89
imp 36731 89
imp 393 36732
imp 36733 89
imp 36734 89
all 36735
imp 36736 89
imp 36737 89
all 36738
imp 36739 89
imp 36740 3476
imp 36741 89
imp 36742 89
all 36743
imp 36744 89
imp 36745 89
all 36746
imp 36747 89
spec 3485 2488 6063
spec 36748 142 36749
+ 4386 262
= 36751 0
imp 36752 487
= 64 36496
imp 36754 89
imp 4848 36755
imp 36756 89
imp 36757 89
all 36758
imp 36759 89
imp 36752 89
imp 36761 14432
imp 4782 36762
imp 36763 89
imp 36760 36764
imp 36765 89
imp 36766 89
imp 36753 36767
imp 36768 89
imp 36769 89
imp 4834 36770
imp 36771 89
imp 36772 89
all 36773
imp 36774 89
imp 2710 36775
imp 36776 14450
imp 36777 89
imp 36778 89
all 36779
= 36496 0
imp 36781 487
+ 4378 2026
= 64 36783
imp 36784 89
imp 542 36785
imp 36786 89
imp 36787 89
all 36788
imp 36789 89
imp 36781 89
imp 36791 560
imp 553 36792
imp 36793 89
imp 36790 36794
imp 36795 89
imp 36796 89
imp 36782 36797
imp 36798 89
imp 36799 89
imp 488 36800
imp 36801 89
imp 36802 89
all 36803
imp 36804 89
imp 482 36805
imp 36806 578
imp 36807 89
imp 36808 89
all 36809
imp 36810 89
+ 2815 282
spec 1980 36812 6063
spec 36811 261 36813
= 13 127
imp 36740 32771
imp 36816 89
imp 36817 89
all 36818
imp 36819 89
+ 32818 1739
= 184 36821
imp 36822 89
all 36823
imp 36824 89
imp 36825 1759
all 36826
all 36827
s 36661
* 36829 5
s 36830
= 422 36831
imp 36832 89
all 36833
imp 36834 89
* 1 36831
+ 36836 127
= 17 36837
imp 36838 89
all 36839
imp 36840 89
imp 36841 89
imp 36835 36842
imp 36843 89
imp 36844 89
imp 36828 36845
imp 36846 89
imp 36847 89
imp 393 36848
imp 36849 89
imp 36850 89
all 36851
imp 36852 89
imp 36853 89
all 36854
imp 36855 89
imp 36856 5292
imp 36857 89
imp 36858 89
all 36859
imp 36860 89
imp 32853 31737
imp 36862 89
imp 36863 89
all 36864
imp 36865 89
imp 36866 2502
imp 36861 36867
+ 32867 2720
= 184 36869
imp 36870 89
all 36871
imp 36872 89
imp 36873 1759
all 36874
all 36875
s 36705
* 36877 5
s 36878
= 422 36879
imp 36880 89
all 36881
imp 36882 89
* 1 36879
+ 36884 127
= 17 36885
imp 36886 89
all 36887
imp 36888 89
imp 36889 89
imp 36883 36890
imp 36891 89
imp 36892 89
imp 36876 36893
imp 36894 89
imp 36895 89
imp 393 36896
imp 36897 89
imp 36898 89
all 36899
imp 36900 89
imp 36901 89
all 36902
imp 36903 89
imp 36904 22546
imp 36905 89
imp 36906 89
all 36907
imp 36908 89
imp 33949 119
imp 36909 36910
all 36911
= 1652 491
imp 36913 89
all 36914
imp 36915 89
= 1652 262
imp 36917 89
all 36918
imp 36919 89
= 4948 1058
imp 36921 89
all 36922
imp 36923 89
imp 8975 8975
imp 36924 36925
spec 29676 259 29677
spec 36926 398 36927
spec 107 259 6063
mp 36920 36928 36929
= 8717 491
imp 36931 89
all 36932
imp 36933 89
= 1652 8701
imp 36935 89
all 36936
imp 36937 89
= 4948 6920
imp 36939 89
all 36940
imp 36941 89
= 8722 5
imp 36943 89
all 36944
imp 36945 89
imp 36946 8975
imp 36942 36947
spec 29676 1069 29677
spec 36948 398 36949
spec 117 259 6063
mp 36938 36950 36951
mp 36934 36952 6063
mp 36916 36930 36953
mp 36916 6063 36954
spec 36912 5 36955
spec 36868 17 36956
mp 36820 36957 6063
mp 32817 36958 6063
subst 476 5 17 36959 17110
imp 14519 36785
imp 36961 89
imp 36962 89
all 36963
imp 36964 89
imp 36791 14530
imp 5142 36966
imp 36967 89
imp 36965 36968
imp 36969 89
imp 36970 89
imp 36782 36971
imp 36972 89
imp 36973 89
imp 14489 36974
imp 36975 89
imp 36976 89
all 36977
imp 36978 89
imp 14484 36979
imp 36980 14548
imp 36981 89
imp 36982 206
= 246 262
imp 36984 89
all 36985
imp 36986 89
+ 4378 17
= 36988 0
imp 36989 487
+ 3886 127
= 64 36991
imp 36992 89
imp 15065 36993
imp 36994 89
imp 36995 89
all 36996
imp 36997 89
imp 36989 89
imp 36999 5218
imp 5212 37000
imp 37001 89
imp 36998 37002
imp 37003 89
imp 37004 89
imp 36990 37005
imp 37006 89
imp 37007 89
imp 15051 37008
imp 37009 89
imp 37010 89
all 37011
imp 37012 89
imp 5153 37013
imp 37014 15087
imp 37015 89
imp 37016 206
all 37017
imp 4560 37018
imp 659 37019
+ 28013 17
= 37021 0
imp 37022 487
+ 27211 127
= 64 37024
imp 37025 89
imp 15213 37026
imp 37027 89
imp 37028 89
all 37029
imp 37030 89
imp 37022 89
imp 37032 15227
imp 15222 37033
imp 37034 89
imp 37031 37035
imp 37036 89
imp 37037 89
imp 37023 37038
imp 37039 89
imp 37040 89
imp 15183 37041
imp 37042 89
imp 37043 89
all 37044
imp 37045 89
imp 15178 37046
imp 37047 15245
imp 37048 89
imp 37049 206
all 37050
imp 27068 37051
imp 659 37052
all 37053
spec 3884 398 6063
spec 37054 261 37055
spec 37020 259 37056
spec 250 142 6063
mp 36987 37057 37058
mp 36934 37059 6063
spec 36983 1 37060
mp 36778 37061 6063
subst 460 1 0 37062 7546
subst 16573 0 1 37063 30829
subst 36815 17 5 36960 37064
+ 4386 261
s 37066
= 37067 0
imp 37068 487
= 64 3897
imp 37070 89
imp 4848 37071
imp 37072 89
imp 37073 89
all 37074
imp 37075 89
imp 37068 89
imp 37077 14432
imp 4782 37078
imp 37079 89
imp 37076 37080
imp 37081 89
imp 37082 89
imp 37069 37083
imp 37084 89
imp 37085 89
imp 4834 37086
imp 37087 89
imp 37088 89
all 37089
imp 37090 89
imp 2710 37091
imp 37092 14450
imp 37093 89
= 184 36877
imp 37095 89
all 37096
imp 37097 89
imp 37098 1759
all 37099
all 37100
s 36713
* 37102 5
s 37103
= 422 37104
imp 37105 89
all 37106
imp 37107 89
* 1 37104
+ 37109 127
= 17 37110
imp 37111 89
all 37112
imp 37113 89
imp 37114 89
imp 37108 37115
imp 37116 89
imp 37117 89
imp 37101 37118
imp 37119 89
imp 37120 89
imp 393 37121
imp 37122 89
imp 37123 89
all 37124
imp 37125 89
imp 37126 89
all 37127
imp 37128 89
imp 37129 31964
imp 37130 89
imp 37131 89
all 37132
imp 37133 89
s 36821
= 184 37135
imp 37136 89
all 37137
imp 37138 89
imp 37139 1759
all 37140
all 37141
s 36829
* 37143 5
s 37144
= 422 37145
imp 37146 89
all 37147
imp 37148 89
* 1 37145
+ 37150 127
= 17 37151
imp 37152 89
all 37153
imp 37154 89
imp 37155 89
imp 37149 37156
imp 37157 89
imp 37158 89
imp 37142 37159
imp 37160 89
imp 37161 89
imp 393 37162
imp 37163 89
imp 37164 89
all 37165
imp 37166 89
imp 37167 89
all 37168
imp 37169 89
imp 37170 32043
imp 37171 89
imp 37172 89
all 37173
imp 37174 89
= 3897 0
imp 37176 487
= 64 36670
imp 37178 89
imp 14519 37179
imp 37180 89
imp 37181 89
all 37182
imp 37183 89
imp 37176 89
imp 37185 14530
imp 5142 37186
imp 37187 89
imp 37184 37188
imp 37189 89
imp 37190 89
imp 37177 37191
imp 37192 89
imp 37193 89
imp 14489 37194
imp 37195 89
imp 37196 89
all 37197
imp 37198 89
imp 14484 37199
imp 37200 14548
imp 37201 89
imp 37202 32992
imp 37175 37203
imp 36861 37204
imp 36904 22462
imp 37206 89
imp 37207 89
all 37208
imp 37209 89
s 36869
= 184 37211
imp 37212 89
all 37213
imp 37214 89
imp 37215 1759
all 37216
all 37217
s 36877
* 37219 5
s 37220
= 422 37221
imp 37222 89
all 37223
imp 37224 89
* 1 37221
+ 37226 127
= 17 37227
imp 37228 89
all 37229
imp 37230 89
imp 37231 89
imp 37225 37232
imp 37233 89
imp 37234 89
imp 37218 37235
imp 37236 89
imp 37237 89
imp 393 37238
imp 37239 89
imp 37240 89
all 37241
imp 37242 89
imp 37243 89
all 37244
imp 37245 89
imp 37246 22546
imp 37247 89
imp 37248 89
all 37249
imp 37250 89
= 36670 0
imp 37252 487
= 64 36713
imp 37254 89
imp 15065 37255
imp 37256 89
imp 37257 89
all 37258
imp 37259 89
imp 37252 89
imp 37261 5218
imp 5212 37262
imp 37263 89
imp 37260 37264
imp 37265 89
imp 37266 89
imp 37253 37267
imp 37268 89
imp 37269 89
imp 15051 37270
imp 37271 89
imp 37272 89
all 37273
imp 37274 89
imp 5153 37275
imp 37276 15087
imp 37277 89
imp 37278 33047
imp 37251 37279
imp 37210 37280
all 37281
+ 33560 3108
= 184 37283
imp 37284 89
all 37285
imp 37286 89
imp 37287 1759
all 37288
all 37289
* 37135 5
s 37291
= 422 37292
imp 37293 89
all 37294
imp 37295 89
* 1 37292
+ 37297 127
= 17 37298
imp 37299 89
all 37300
imp 37301 89
imp 37302 89
imp 37296 37303
imp 37304 89
imp 37305 89
imp 37290 37306
imp 37307 89
imp 37308 89
imp 393 37309
imp 37310 89
imp 37311 89
all 37312
imp 37313 89
imp 37314 89
all 37315
imp 37316 89
imp 37317 22677
imp 37318 89
imp 37319 89
all 37320
imp 37321 89
s 37283
= 184 37323
imp 37324 89
all 37325
imp 37326 89
imp 37327 1759
all 37328
all 37329
s 37135
* 37331 5
s 37332
= 422 37333
imp 37334 89
all 37335
imp 37336 89
* 1 37333
+ 37338 127
= 17 37339
imp 37340 89
all 37341
imp 37342 89
imp 37343 89
imp 37337 37344
imp 37345 89
imp 37346 89
imp 37330 37347
imp 37348 89
imp 37349 89
imp 393 37350
imp 37351 89
imp 37352 89
all 37353
imp 37354 89
imp 37355 89
all 37356
imp 37357 89
imp 37358 22719
imp 37359 89
imp 37360 89
all 37361
imp 37362 89
= 36713 0
imp 37364 487
= 64 36829
imp 37366 89
imp 15213 37367
imp 37368 89
imp 37369 89
all 37370
imp 37371 89
imp 37364 89
imp 37373 15227
imp 15222 37374
imp 37375 89
imp 37372 37376
imp 37377 89
imp 37378 89
imp 37365 37379
imp 37380 89
imp 37381 89
imp 15183 37382
imp 37383 89
imp 37384 89
all 37385
imp 37386 89
imp 15178 37387
imp 37388 15245
imp 37389 89
imp 37390 3832
imp 37363 37391
imp 37322 37392
all 37393
all 37394
+ 34001 3137
= 184 37396
imp 37397 89
all 37398
imp 37399 89
imp 37400 1759
all 37401
all 37402
* 37211 5
s 37404
= 422 37405
imp 37406 89
all 37407
imp 37408 89
* 1 37405
+ 37410 127
= 17 37411
imp 37412 89
all 37413
imp 37414 89
imp 37415 89
imp 37409 37416
imp 37417 89
imp 37418 89
imp 37403 37419
imp 37420 89
imp 37421 89
imp 393 37422
imp 37423 89
imp 37424 89
all 37425
imp 37426 89
imp 37427 89
all 37428
imp 37429 89
imp 37430 3734
imp 37431 89
imp 37432 89
all 37433
imp 37434 89
s 37396
= 184 37436
imp 37437 89
all 37438
imp 37439 89
imp 37440 1759
all 37441
all 37442
s 37211
* 37444 5
s 37445
= 422 37446
imp 37447 89
all 37448
imp 37449 89
* 1 37446
+ 37451 127
= 17 37452
imp 37453 89
all 37454
imp 37455 89
imp 37456 89
imp 37450 37457
imp 37458 89
imp 37459 89
imp 37443 37460
imp 37461 89
imp 37462 89
imp 393 37463
imp 37464 89
imp 37465 89
all 37466
imp 37467 89
imp 37468 89
all 37469
imp 37470 89
imp 37471 3797
imp 37472 89
imp 37473 89
all 37474
imp 37475 89
= 36829 0
imp 37477 487
= 64 36877
imp 37479 89
imp 2010 37480
imp 37481 89
imp 37482 89
all 37483
imp 37484 89
imp 37477 89
imp 37486 2018
imp 1596 37487
imp 37488 89
imp 37485 37489
imp 37490 89
imp 37491 89
imp 37478 37492
imp 37493 89
imp 37494 89
imp 3506 37495
imp 37496 89
imp 37497 89
all 37498
imp 37499 89
imp 3595 37500
imp 37501 3829
imp 37502 89
imp 37503 3832
imp 37476 37504
imp 37435 37505
all 37506
all 37507
all 37508
+ 2856 142
spec 3839 37510 6063
spec 37509 398 37511
spec 37395 5 37512
spec 37282 127 37513
spec 37205 1 37514
mp 36820 37515 6063
+ 2856 259
s 37510
= 36751 1
* 261 398
+ 142 37520
+ 51 37521
= 1 37067
= 37067 1
+ 37521 51
* 398 491
+ 261 37526
+ 37527 51
= 37528 1
+ 51 37520
+ 142 37530
spec 25716 37520 25722
+ 37520 51
+ 142 37533
+ 37526 51
+ 261 37535
= 37536 1597
+ 37526 1
+ 1 37526
= 37538 37539
spec 15 37520 6063
spec 37540 51 37541
refl 37534
law 37543
subst 37537 37533 37530 37542 37544
+ 37527 1
+ 261 37538
= 37546 37547
+ 27738 1
= 37549 25717
all 37550
spec 23 142 6063
spec 37551 37520 37552
spec 37548 51 37553
subst 37529 37534 37531 37545 37554
subst 37529 37531 37522 37532 37555
s 37521
= 1 37528
+ 37521 0
s 37559
+ 37527 0
s 37561
= 37562 208
add0 37521
law 37564
refl 37560
law 37566
subst 37563 37559 37521 37565 37567
addS 37521 0
law 37569
subst 37529 37560 37557 37568 37570
refl 37525
law 37572
subst 37558 37525 37557 37571 37573
= 37067 208
= 37066 1
+ 37520 142
spec 37540 142 37541
= 37066 25110
spec 30570 261 30571
refl 37510
law 37581
subst 37579 2856 37520 37580 37582
subst 37576 37577 37521 37578 37583
refl 37518
law 37585
subst 37575 37510 37521 37584 37586
subst 37524 37557 37525 37574 37587
subst 37524 37525 37522 37556 37588
subst 37523 37518 37522 37589 37586
+ 37520 25869
+ 37526 30171
= 37592 1
+ 51 37577
+ 37526 261
+ 51 37595
= 37596 246
refl 37594
law 37598
subst 37597 37577 37521 37578 37599
+ 37526 246
+ 51 37538
= 37601 37602
* 491 496
+ 37604 8
+ 37604 1
+ 5 37606
= 37605 37607
all 37608
spec 34 37520 6063
spec 37609 51 37610
spec 37603 142 37611
subst 37593 37594 37522 37600 37612
+ 37520 259
+ 37526 262
= 37615 37538
refl 37614
law 37617
subst 37616 259 25869 30249 37618
+ 1 262
= 36751 37620
refl 37517
law 37622
subst 37621 2856 37520 37580 37623
subst 37519 37614 37591 37619 37624
subst 37519 37591 37522 37613 37625
subst 37519 37522 37518 37590 37626
subst 32327 37517 37518 37627 6063
mp 37134 37516 37628
subst 31631 37517 37518 37627 6063
mp 37094 37629 37630
subst 7409 8 17 37065 37631
mp 29064 6063 37632
intro 37633
gen 37634
mp 36780 36814 37635
intro 37636
dne 37637
mp 37 6063 37638
intro 37639
gen 37640
mp 36704 36750 37641
intro 37642
dne 37643
intro 37644
intro 37645
gen 37646
gen 37647
intro 37648
intro 37649
gen 37650
mp 36535 36660 37651
gen 37652
gen 37653
mp 4020 36481 37654
intro 37655
= 555 805
imp 37657 89
all 37658
imp 37659 89
imp 37660 89
= 59 2488
imp 37662 89
all 37663
imp 37664 89
imp 37665 89
= 3853 0
imp 37667 487
= 64 37510
imp 37669 89
imp 542 37670
imp 37671 89
imp 37672 89
all 37673
imp 37674 89
imp 37667 89
imp 37676 560
imp 553 37677
imp 37678 89
imp 37675 37679
imp 37680 89
imp 37681 89
imp 37668 37682
imp 37683 89
imp 37684 89
imp 488 37685
imp 37686 89
imp 37687 89
all 37688
imp 37689 89
imp 482 37690
imp 37691 578
imp 37692 89
imp 37693 206
all 37694
imp 37666 37695
spec 3849 2263 6063
spec 37696 17 37697
imp 906 201
imp 2544 37699
spec 22780 17 22781
spec 37700 1 37701
mp 785 37702 6063
imp 207 906
imp 1956 37704
spec 1445 17 6063
spec 37705 1 37706
= 555 719
imp 37708 89
all 37709
imp 37710 89
= 1952 2487
imp 37712 89
all 37713
imp 37714 89
= 1952 29066
imp 37716 89
all 37717
imp 37718 89
imp 37719 1956
imp 37715 37720
= 2013 18
imp 37722 89
all 37723
imp 37724 89
imp 37725 2017
imp 2085 37726
all 37727
spec 2343 17 6063
spec 37728 69 37729
spec 37721 1 37730
= 69 69
spec 37709 5 6063
refl 69
law 37734
mp 37732 37733 37735
intro 37736
mp 37711 37731 37737
mp 37660 37738 6063
mp 559 37707 37739
spec 18643 1 18644
mp 659 37741 6063
mp 16232 37742 26915
intro 37743
mp 207 37740 37744
mp 136 37703 37745
mp 195 22775 37746
intro 37747
mp 37661 37698 37748
intro 37749
intro 37750
gen 37751
gen 37752
gen 37753
mp 3885 37656 37754
intro 37755
mp 579 6063 26775
intro 37757
dne 37758
mp 576 37759 6063
mp 206 6063 37760
intro 37761
imp 3566 206
= 70 127
imp 37764 89
all 37765
imp 37766 89
imp 37767 89
imp 2010 1945
imp 37769 89
imp 37770 89
all 37771
imp 37772 89
imp 1951 2018
imp 1596 37774
imp 37775 89
imp 37773 37776
imp 37777 89
imp 37778 89
imp 1210 37779
imp 37780 89
imp 37781 89
imp 3506 37782
imp 37783 89
imp 37784 89
all 37785
imp 37786 89
imp 37787 206
all 37788
imp 560 37789
spec 3845 5 6063
spec 37790 17 37791
mp 37768 37792 6063
spec 37763 1 37793
mp 575 6063 6063
intro 37795
intro 37796
mp 579 6063 37797
intro 37798
dne 37799
mp 482 37800 6063
mp 574 37794 37801
mp 206 6063 37802
intro 37803
mp 576 37762 37804
intro 37805
dne 37806
intro 37807
gen 37808
intro 37809
gen 37810
gen 37811
mp 3850 37756 37812
intro 37813
imp 1207 1110
imp 1209 1110
imp 397 1226
all 37817
all 37818
imp 37819 435
imp 37820 89
imp 37821 89
imp 393 37822
imp 37823 89
imp 37824 89
all 37825
imp 37826 89
imp 37827 89
all 37828
imp 37829 89
= 1295 127
imp 37831 89
imp 37830 37832
imp 37833 89
imp 37834 89
all 37835
imp 37836 89
imp 2420 89
imp 1951 37838
imp 1203 37839
imp 37840 89
imp 37837 37841
imp 37842 89
imp 37843 89
imp 37816 37844
imp 37845 89
imp 37846 89
imp 37815 37847
imp 37848 89
imp 1601 1110
imp 489 1110
imp 397 1620
all 37852
all 37853
imp 37854 435
imp 37855 89
imp 37856 89
imp 393 37857
imp 37858 89
imp 37859 89
all 37860
imp 37861 89
imp 37862 89
all 37863
imp 37864 89
imp 37865 544
imp 37866 89
imp 37867 89
all 37868
imp 37869 89
imp 37870 3494
imp 37871 89
imp 37872 89
imp 37851 37873
imp 37874 89
imp 37875 89
imp 37850 37876
imp 37877 89
imp 37878 1209
imp 2097 37879
= 1295 398
imp 37881 89
imp 4305 37882
imp 37883 89
imp 37884 89
all 37885
imp 37886 89
= 2758 127
imp 37888 89
all 37889
imp 37890 89
imp 37891 89
imp 2712 37892
imp 2699 37893
imp 37894 89
imp 37887 37895
imp 37896 89
imp 37897 89
imp 16392 37898
imp 37899 89
imp 37900 89
imp 4291 37901
imp 37902 89
= 142 5
imp 4168 37904
imp 37903 37905
all 37906
all 37907
= 1295 491
imp 37909 89
imp 16929 37910
imp 37911 89
imp 37912 89
all 37913
imp 37914 89
= 14427 127
imp 37916 89
all 37917
imp 37918 89
imp 37919 89
imp 17031 37920
imp 4782 37921
imp 37922 89
imp 37915 37923
imp 37924 89
imp 37925 89
imp 18982 37926
imp 37927 89
imp 37928 89
imp 16915 37929
imp 37930 89
imp 35190 2234
imp 37931 37932
all 37933
all 37934
all 37935
imp 15546 2167
imp 37937 89
imp 37938 89
all 37939
imp 37940 89
imp 2177 35702
imp 5142 37942
imp 37943 89
imp 37941 37944
imp 37945 89
imp 37946 89
imp 2135 37947
imp 37948 89
imp 37949 89
imp 15532 37950
imp 37951 89
imp 14519 2212
imp 37953 89
imp 37954 89
all 37955
imp 37956 89
imp 37957 15554
imp 37958 89
imp 37959 89
imp 2196 37960
imp 37961 89
imp 37962 89
imp 14489 37963
imp 37964 89
imp 37965 2234
imp 37952 37966
all 37967
all 37968
all 37969
all 37970
spec 2241 127 6063
spec 37971 17 37972
spec 37936 5 37973
spec 37908 1 37974
spec 2237 0 37975
spec 37880 17 37976
mp 1968 37977 6063
mp 37815 6063 28982
mp 37816 6063 28982
imp 397 512
all 37981
all 37982
imp 37983 639
imp 37984 89
imp 37985 89
imp 393 37986
imp 37987 89
imp 37988 89
all 37989
imp 37990 89
imp 37991 89
all 37992
imp 37993 89
= 7549 17
imp 37995 89
imp 37994 37996
imp 37997 89
spec 37835 51 6063
spec 650 127 6063
mp 37994 6063 38000
spec 56 17 6063
mp 37995 38001 38002
intro 38003
mp 37998 37999 38004
intro 38005
mp 37837 6063 38006
intro 29979
mp 37840 38007 38008
intro 38009
mp 37843 37980 38010
intro 38011
mp 37846 37979 38012
intro 38013
mp 37849 37978 38014
mp 487 6063 38015
intro 38016
gen 38017
mp 1970 6063 38018
intro 38019
dne 38020
intro 38021
gen 38022
intro 38023
gen 38024
gen 38025
mp 3846 37814 38026
intro 38027
= 17 150
imp 32940 4327
imp 38030 89
imp 38031 89
all 38032
= 127 148
= 1 1737
spec 25708 17 25709
refl 148
law 38037
subst 38035 148 25019 38036 38038
imp 2717 2711
imp 1209 2711
imp 1743 2736
all 38042
all 38043
imp 38044 5192
imp 38045 89
imp 38046 89
imp 393 38047
imp 38048 89
imp 38049 89
all 38050
imp 38051 89
imp 38052 89
all 38053
imp 38054 89
imp 38055 1945
imp 38056 89
imp 38057 89
all 38058
imp 38059 89
imp 38060 5750
imp 38061 89
imp 38062 89
imp 38041 38063
imp 38064 89
imp 38065 89
imp 38040 38066
imp 38067 89
imp 38068 89
all 38069
imp 38070 89
imp 2992 38071
imp 2994 2134
imp 38073 89
imp 38072 38074
imp 38075 89
imp 32714 489
imp 2750 32717
imp 38078 89
imp 38079 89
all 38080
imp 38081 89
imp 32723 2800
imp 2699 38083
imp 38084 89
imp 38082 38085
imp 38086 89
imp 38087 89
imp 38077 38088
imp 38089 89
imp 38090 89
imp 2718 38091
imp 38092 89
imp 38093 89
all 38094
imp 38095 89
imp 2992 38096
imp 38097 2996
imp 38098 89
* 2026 17
= 38100 0
imp 38101 2134
* 1798 127
= 64 38103
imp 38104 89
imp 4305 38105
imp 38106 89
imp 38107 89
all 38108
imp 38109 89
imp 38101 89
imp 38111 2800
imp 2699 38112
imp 38113 89
imp 38110 38114
imp 38115 89
imp 38116 89
imp 38102 38117
imp 38118 89
imp 38119 89
imp 4291 38120
imp 38121 89
imp 38122 89
all 38123
imp 38124 89
imp 2992 38125
imp 38126 4324
imp 38127 89
= 38103 0
imp 38129 2711
* 1763 142
= 64 38131
imp 38132 89
imp 36361 38133
imp 38134 89
imp 38135 89
all 38136
imp 38137 89
imp 38129 89
imp 38139 14432
imp 4782 38140
imp 38141 89
imp 38138 38142
imp 38143 89
imp 38144 89
imp 38130 38145
imp 38146 89
imp 38147 89
imp 36350 38148
imp 38149 89
imp 38150 89
all 38151
imp 38152 89
imp 2710 38153
imp 14448 2134
imp 38155 89
imp 38154 38156
imp 38157 89
imp 33020 2134
imp 27431 33023
imp 38160 89
imp 38161 89
all 38162
imp 38163 89
imp 33029 14432
imp 4782 38165
imp 38166 89
imp 38164 38167
imp 38168 89
imp 38169 89
imp 38159 38170
imp 38171 89
imp 38172 89
imp 27417 38173
imp 38174 89
imp 38175 89
all 38176
imp 38177 89
imp 2710 38178
imp 14448 489
imp 38180 89
imp 38179 38181
imp 38182 89
imp 4848 544
imp 38184 89
imp 38185 89
all 38186
imp 38187 89
imp 38188 15468
imp 38189 89
imp 38190 89
imp 490 38191
imp 38192 89
imp 38193 89
imp 4834 38194
imp 38195 89
imp 38196 89
all 38197
imp 38198 89
imp 2710 38199
imp 38200 14450
imp 38201 89
= 142 128
imp 38202 38203
imp 38183 38204
imp 38158 38205
= 38131 0
imp 38207 4555
* 3740 261
= 64 38209
imp 38210 89
imp 28087 38211
imp 38212 89
imp 38213 89
all 38214
imp 38215 89
imp 38207 89
imp 38217 14530
imp 5142 38218
imp 38219 89
imp 38216 38220
imp 38221 89
imp 38222 89
imp 38208 38223
imp 38224 89
imp 38225 89
imp 33324 38226
imp 38227 89
imp 38228 89
all 38229
imp 38230 89
imp 14484 38231
imp 38232 33343
imp 38233 89
imp 33076 1209
imp 16151 33079
imp 38236 89
imp 38237 89
all 38238
imp 38239 89
imp 33085 14530
imp 5142 38241
imp 38242 89
imp 38240 38243
imp 38244 89
imp 38245 89
imp 38235 38246
imp 38247 89
imp 38248 89
imp 16136 38249
imp 38250 89
imp 38251 89
all 38252
imp 38253 89
imp 14484 38254
imp 38255 16806
imp 38256 89
imp 37965 89
all 38258
imp 38259 89
imp 14484 38260
imp 38261 14548
imp 38262 89
imp 38263 19225
imp 38257 38264
imp 38234 38265
all 38266
= 38209 0
imp 38268 489
* 3278 398
= 64 38270
imp 38271 89
imp 5312 38272
imp 38273 89
imp 38274 89
all 38275
imp 38276 89
imp 38268 89
imp 38278 5218
imp 5212 38279
imp 38280 89
imp 38277 38281
imp 38282 89
imp 38283 89
imp 38269 38284
imp 38285 89
imp 38286 89
imp 5298 38287
imp 38288 89
imp 38289 89
all 38290
imp 38291 89
imp 5153 38292
imp 38293 5331
imp 38294 89
imp 33132 1209
imp 15613 33135
imp 38297 89
imp 38298 89
all 38299
imp 38300 89
imp 33141 5218
imp 5212 38302
imp 38303 89
imp 38301 38304
imp 38305 89
imp 38306 89
imp 38296 38307
imp 38308 89
imp 38309 89
imp 15599 38310
imp 38311 89
imp 38312 89
all 38313
imp 38314 89
imp 5153 38315
imp 38316 15635
imp 38317 89
imp 5153 35306
imp 38319 15087
imp 38320 89
imp 38321 2969
imp 38318 38322
imp 38295 38323
all 38324
all 38325
= 6769 0
imp 38327 489
* 3145 261
= 64 38329
imp 38330 89
imp 22524 38331
imp 38332 89
imp 38333 89
all 38334
imp 38335 89
imp 38327 89
imp 38337 15227
imp 15222 38338
imp 38339 89
imp 38336 38340
imp 38341 89
imp 38342 89
imp 38328 38343
imp 38344 89
imp 38345 89
imp 22510 38346
imp 38347 89
imp 38348 89
all 38349
imp 38350 89
imp 15178 38351
imp 38352 22543
imp 38353 89
= 3278 0
imp 38355 1209
= 64 3145
imp 38357 89
imp 15732 38358
imp 38359 89
imp 38360 89
all 38361
imp 38362 89
imp 38355 89
imp 38364 15227
imp 15222 38365
imp 38366 89
imp 38363 38367
imp 38368 89
imp 38369 89
imp 38356 38370
imp 38371 89
imp 38372 89
imp 15718 38373
imp 38374 89
imp 38375 89
all 38376
imp 38377 89
imp 15178 38378
imp 38379 15754
imp 38380 89
imp 15213 2212
imp 38382 89
imp 38383 89
all 38384
imp 38385 89
imp 2177 15227
imp 15222 38387
imp 38388 89
imp 38386 38389
imp 38390 89
imp 38391 89
imp 2196 38392
imp 38393 89
imp 38394 89
imp 15183 38395
imp 38396 89
imp 38397 89
all 38398
imp 38399 89
imp 15178 38400
imp 38401 15245
imp 38402 89
imp 38403 2969
imp 38381 38404
imp 38354 38405
all 38406
all 38407
all 38408
imp 207 38409
imp 32723 38410
imp 22697 2896
imp 38412 89
imp 38413 89
all 38414
imp 38415 89
imp 2864 15328
imp 15322 38417
imp 38418 89
imp 38416 38419
imp 38420 89
imp 38421 89
imp 2894 38422
imp 38423 89
imp 38424 89
imp 22683 38425
imp 38426 89
imp 38427 89
all 38428
imp 38429 89
imp 15278 38430
imp 38431 22716
imp 38432 89
imp 15887 2918
imp 38434 89
imp 38435 89
all 38436
imp 38437 89
imp 2712 15328
imp 15322 38439
imp 38440 89
imp 38438 38441
imp 38442 89
imp 38443 89
imp 2916 38444
imp 38445 89
imp 38446 89
imp 15873 38447
imp 38448 89
imp 38449 89
all 38450
imp 38451 89
imp 15278 38452
imp 38453 15909
imp 38454 89
imp 17296 2969
imp 38455 38456
imp 38433 38457
all 38458
all 38459
all 38460
imp 207 38461
imp 2893 38462
all 38463
spec 3018 261 6063
spec 38464 1058 38465
spec 38411 5 38466
mp 32694 38467 34326
= 0 5
spec 18643 5 18644
imp 5138 659
spec 3070 398 6063
spec 38471 5 38472
mp 5827 38473 6063
mp 655 38470 38474
mp 38469 38475 26896
intro 38476
mp 2893 38468 38477
spec 38326 127 38478
spec 38267 17 38479
spec 38206 142 38480
imp 36361 3450
imp 38482 89
imp 38483 89
all 38484
imp 38485 89
imp 38486 17172
imp 38487 89
imp 38488 89
imp 5160 38489
imp 38490 89
imp 38491 89
imp 36350 38492
imp 38493 89
imp 38494 89
all 38495
imp 38496 89
imp 2710 38497
imp 38498 38156
imp 38499 89
s 38131
+ 38501 1
= 38502 9012
imp 38503 89
all 38504
imp 38505 89
+ 9017 38131
= 17 38507
imp 38508 89
all 38509
imp 38510 89
imp 38511 89
imp 38506 38512
imp 38513 89
imp 38514 89
imp 32929 38515
imp 38516 89
imp 38517 89
imp 393 38518
imp 38519 89
imp 38520 89
all 38521
imp 38522 89
imp 38523 89
all 38524
imp 38525 89
= 260 9084
imp 38527 89
all 38528
imp 38529 89
+ 9089 142
= 17 38531
imp 38532 89
all 38533
imp 38534 89
imp 38535 89
imp 38530 38536
imp 38537 89
imp 38538 89
imp 32953 38539
imp 38540 89
imp 38541 89
imp 393 38542
imp 38543 89
imp 38544 89
all 38545
imp 38546 89
imp 38547 89
all 38548
imp 38549 89
imp 32964 119
imp 38550 38551
imp 33003 10930
imp 38553 89
imp 38554 89
imp 393 38555
imp 38556 89
imp 38557 89
all 38558
imp 38559 89
imp 38560 89
all 38561
imp 38562 89
imp 33014 119
imp 38563 38564
all 38565
spec 3086 1058 6063
spec 38566 1 38567
spec 38552 1545 38568
mp 32940 38569 6063
+ 6717 1
= 38571 9084
imp 38572 89
all 38573
imp 38574 89
+ 9089 6716
= 17 38576
imp 38577 89
all 38578
imp 38579 89
imp 38580 89
imp 38575 38581
imp 38582 89
imp 38583 89
imp 32953 38584
imp 38585 89
imp 38586 89
imp 393 38587
imp 38588 89
imp 38589 89
all 38590
imp 38591 89
imp 38592 89
all 38593
imp 38594 89
imp 5138 38595
spec 1938 398 6063
spec 38596 5 38597
mp 5827 38598 6063
mp 38526 38570 38599
subst 38500 1 1545 38600 6063
mp 38128 38481 38601
mp 38099 38602 6063
mp 38076 38603 6063
subst 7409 25019 148 38039 38604
intro 38605
mp 4326 6063 6063
intro 38607
intro 38608
mp 38030 6063 38609
intro 38610
dne 38611
mp 4326 38606 38612
intro 38613
mp 32940 6063 6063
intro 38615
intro 38616
mp 38030 6063 38617
intro 38618
dne 38619
mp 32940 38614 38620
intro 38621
mp 38031 38622 6063
mp 38034 6063 38623
intro 38624
gen 38625
mp 38033 6063 38626
intro 38627
dne 38628
intro 38629
mp 3733 6063 6063
intro 38631
intro 38632
mp 3735 6063 38633
intro 38634
dne 38635
mp 3733 38630 38636
intro 38637
mp 3685 6063 6063
intro 38639
intro 38640
mp 3735 6063 38641
intro 38642
dne 38643
mp 3685 38638 38644
intro 38645
mp 3736 38646 6063
mp 38029 6063 38647
intro 38648
gen 38649
mp 3738 6063 38650
intro 38651
dne 38652
intro 38653
intro 38654
intro 38655
gen 38656
gen 38657
gen 38658
gen 38659
gen 38660
mp 3840 38028 38661
intro 38662
imp 3685 3797
imp 38664 89
imp 38665 89
all 38666
imp 5764 7409
imp 38076 38668
imp 38202 119
imp 15484 38670
all 38671
spec 3576 1 6063
spec 3575 142 38673
spec 38672 127 38674
spec 38669 17 38675
imp 38055 3450
imp 38677 89
imp 38678 89
all 38679
imp 38680 89
imp 38681 3932
imp 38682 89
imp 38683 89
imp 5160 38684
imp 38685 89
imp 38686 89
imp 38040 38687
imp 38688 89
imp 38689 89
all 38690
imp 38691 89
imp 2992 38692
imp 38693 38074
imp 38694 89
imp 5255 2502
imp 1790 38696
imp 5138 119
imp 5445 38698
all 38699
spec 3086 261 6063
spec 38700 5 38701
spec 38697 1 38702
mp 1825 38703 6063
mp 3685 38704 6063
subst 38695 5 1 38705 6063
mp 3733 38676 38706
mp 3796 38707 6063
intro 38708
mp 3796 6063 6063
intro 38710
intro 38711
mp 38664 6063 38712
intro 38713
dne 38714
mp 3796 38709 38715
intro 38716
mp 38664 6063 38641
intro 38718
dne 38719
mp 3685 38717 38720
intro 38721
mp 38665 38722 6063
mp 29064 6063 38723
intro 38724
gen 38725
mp 38667 6063 38726
intro 38727
dne 38728
intro 38729
mp 3622 6063 6063
intro 38731
intro 38732
mp 3624 6063 38733
intro 38734
dne 38735
mp 3622 38730 38736
intro 38737
mp 3588 6063 6063
intro 38739
intro 38740
mp 3624 6063 38741
intro 38742
dne 38743
mp 3588 38738 38744
intro 38745
mp 3625 38746 6063
mp 37 6063 38747
intro 38748
gen 38749
mp 3627 6063 38750
intro 38751
dne 38752
intro 38753
intro 38754
gen 38755
gen 38756
gen 38757
gen 38758
mp 3661 38663 38759
intro 38760
mp 3568 6063 6063
intro 38762
intro 38763
mp 3570 6063 38764
intro 38765
dne 38766
mp 3471 38767 6063
subst 460 1 0 38768 7546
mp 3472 6063 6063
intro 38770
intro 38771
mp 3549 6063 38772
intro 38773
dne 38774
mp 3471 38775 6063
subst 2502 0 1 38769 38776
mp 119 6063 38777
intro 38778
imp 2053 2918
imp 38780 89
imp 38781 89
all 38782
imp 38783 89
imp 2712 2018
imp 1596 38785
imp 38786 89
imp 38784 38787
imp 38788 89
imp 38789 89
imp 2719 38790
imp 38791 89
imp 38792 89
imp 3596 38793
imp 38794 89
imp 38795 89
all 38796
imp 38797 89
imp 2010 2918
imp 38799 89
imp 38800 89
all 38801
imp 38802 89
imp 38803 38787
imp 38804 89
imp 38805 89
imp 4155 38806
imp 38807 89
imp 38808 89
imp 3506 38809
imp 38810 89
imp 38811 89
all 38812
imp 38813 89
imp 38814 2502
imp 38798 38815
imp 4434 17025
imp 38817 89
imp 38818 89
all 38819
imp 38820 89
imp 17031 2222
imp 2176 38822
imp 38823 89
imp 38821 38824
imp 38825 89
imp 38826 89
imp 4556 38827
imp 38828 89
imp 38829 89
imp 4420 38830
imp 38831 89
imp 38832 89
all 38833
imp 38834 89
imp 2210 17025
imp 38836 89
imp 38837 89
all 38838
imp 38839 89
imp 38840 38824
imp 38841 89
imp 38842 89
imp 4574 38843
imp 38844 89
imp 38845 89
imp 2195 38846
imp 38847 89
imp 38848 89
all 38849
imp 38850 89
imp 38851 119
imp 38835 38852
all 38853
imp 2952 544
imp 38855 89
imp 38856 89
all 38857
imp 38858 89
imp 38859 5483
imp 38860 89
imp 38861 89
imp 490 38862
imp 38863 89
imp 38864 89
imp 2938 38865
imp 38866 89
imp 38867 89
all 38868
imp 38869 89
imp 38870 119
imp 5494 38871
all 38872
all 38873
spec 3527 17 6063
spec 38874 127 38875
spec 38854 5 38876
spec 38816 1 38877
mp 3548 6063 6063
intro 38879
intro 38880
mp 3549 6063 38881
intro 38882
dne 38883
mp 2687 38884 6063
mp 3547 38878 38885
mp 3567 6063 6063
intro 38887
intro 38888
mp 3570 6063 38889
intro 38890
dne 38891
mp 2687 38892 6063
mp 3566 38886 38893
mp 119 6063 38894
intro 38895
mp 3471 38779 38896
intro 38897
dne 38898
intro 38899
intro 38900
gen 38901
gen 38902
gen 38903
gen 38904
mp 3577 38761 38905
intro 38906
imp 4434 2212
imp 38908 89
imp 38909 89
all 38910
imp 38911 89
imp 38912 2225
imp 38913 89
imp 38914 89
imp 2776 38915
imp 38916 89
imp 38917 89
imp 4420 38918
imp 38919 89
imp 38920 89
all 38921
= 2074 261
imp 38923 89
imp 2165 38924
imp 38925 89
imp 38926 89
all 38927
imp 38928 89
= 2178 17
imp 38930 89
all 38931
imp 38932 89
imp 38933 89
imp 2177 38934
imp 2176 38935
imp 38936 89
imp 38929 38937
imp 38938 89
imp 38939 89
imp 2135 38940
imp 38941 89
imp 38942 89
imp 2133 38943
imp 38944 89
imp 2750 2918
imp 38946 89
imp 38947 89
all 38948
imp 38949 89
imp 38950 2926
imp 38951 89
imp 38952 89
imp 2719 38953
imp 38954 89
imp 38955 89
imp 2718 38956
imp 38957 89
imp 38958 29084
imp 37903 38959
= 4037 491
imp 38961 89
imp 36361 38962
imp 38963 89
imp 38964 89
all 38965
imp 38966 89
= 14427 142
imp 38968 89
all 38969
imp 38970 89
imp 38971 89
imp 17031 38972
imp 4782 38973
imp 38974 89
imp 38967 38975
imp 38976 89
imp 38977 89
imp 28172 38978
imp 38979 89
imp 38980 89
imp 36350 38981
imp 38982 89
imp 35190 29102
imp 38983 38984
all 38985
imp 15639 4555
imp 28087 35692
imp 38988 89
imp 38989 89
all 38990
imp 38991 89
imp 38992 35705
imp 38993 89
imp 38994 89
imp 38987 38995
imp 38996 89
imp 38997 89
imp 33324 38998
imp 38999 89
imp 35249 29122
imp 39000 39001
all 39002
all 39003
imp 5312 35757
imp 39005 89
imp 39006 89
all 39007
imp 39008 89
imp 39009 35770
imp 39010 89
imp 39011 89
imp 27865 39012
imp 39013 89
imp 39014 89
imp 5298 39015
imp 39016 89
imp 15065 18265
imp 39018 89
imp 39019 89
all 39020
imp 39021 89
imp 18271 5218
imp 5212 39023
imp 39024 89
imp 39022 39025
imp 39026 89
imp 39027 89
imp 18249 39028
imp 39029 89
imp 39030 89
imp 15051 39031
imp 39032 89
imp 39033 2234
imp 39017 39034
all 39035
all 39036
all 39037
imp 22524 2167
imp 39039 89
imp 39040 89
all 39041
imp 39042 89
imp 2177 35855
imp 15222 39044
imp 39045 89
imp 39043 39046
imp 39047 89
imp 39048 89
imp 2135 39049
imp 39050 89
imp 39051 89
imp 22510 39052
imp 39053 89
imp 38397 2234
imp 39054 39055
all 39056
all 39057
all 39058
all 39059
spec 2241 261 6063
spec 39060 142 39061
spec 39038 127 39062
spec 39004 5 39063
spec 38986 17 39064
spec 38960 1 39065
mp 38945 39066 6063
mp 38920 39067 6063
mp 29064 6063 39068
intro 39069
gen 39070
mp 38922 6063 39071
intro 39072
dne 39073
mp 37 6063 39074
intro 39075
gen 39076
mp 3504 6063 39077
intro 39078
dne 39079
intro 39080
intro 39081
gen 39082
gen 39083
gen 39084
gen 39085
mp 3528 38907 39086
intro 39087
imp 3057 89
all 39089
spec 1942 5 6063
imp 3655 89
all 39092
imp 39093 89
imp 2687 1971
imp 39095 3569
imp 39096 89
imp 39097 89
all 39098
spec 1980 1 6063
spec 1979 5 39100
imp 3685 4456
imp 39102 89
imp 39103 89
all 39104
imp 39105 89
imp 39106 89
all 39107
imp 39108 89
spec 39107 1 6063
imp 1828 1560
imp 39111 89
imp 39112 89
imp 393 39113
imp 39114 89
imp 39115 89
all 39116
imp 39117 89
imp 39118 89
all 39119
imp 39120 89
imp 39121 39098
imp 39122 89
spec 3653 5 6063
mp 39121 6063 6063
mp 39097 39125 6063
intro 39126
mp 39123 39124 39127
intro 39128
mp 3655 39110 39129
intro 39130
mp 39109 6063 39131
intro 39132
gen 39133
mp 39099 39101 39134
intro 39135
dne 39136
mp 39094 6063 39137
intro 39138
gen 39139
mp 39090 39091 39140
intro 39141
dne 39142
gen 39143
gen 39144
mp 3486 39088 39145
intro 39146
* 2487 17
= 39148 1
* 69 127
* 719 142
= 39151 1
* 1408 127
= 25602 4549
+ 2827 1
= 39155 398
imp 39156 89
all 39157
imp 39158 89
imp 39159 2134
= 2128 2826
imp 39161 89
all 39162
imp 39163 89
= 3098 3387
= 184 24703
imp 39166 89
all 39167
imp 39168 89
imp 39169 1759
all 39170
all 39171
* 24656 5
s 39173
= 1652 39174
imp 39175 89
all 39176
imp 39177 89
* 1 39174
+ 39179 261
= 17 39180
imp 39181 89
all 39182
imp 39183 89
imp 39184 89
imp 39178 39185
imp 39186 89
imp 39187 89
imp 39172 39188
imp 39189 89
imp 39190 89
imp 393 39191
imp 39192 89
imp 39193 89
all 39194
imp 39195 89
imp 39196 89
all 39197
imp 39198 89
imp 39199 3181
imp 39200 89
imp 39201 89
imp 39165 39202
imp 39203 89
imp 39204 89
all 39205
imp 39206 89
imp 39207 89
all 39208
imp 39209 89
imp 39210 89
all 39211
imp 39212 89
imp 39213 89
all 39214
imp 39215 89
imp 39164 39216
imp 39217 89
imp 39160 39218
imp 39219 89
= 23096 3220
+ 1739 1604
= 184 39222
imp 39223 89
all 39224
imp 39225 89
imp 39226 1759
all 39227
all 39228
* 23853 5
s 39230
= 260 39231
imp 39232 89
all 39233
imp 39234 89
* 1 39231
+ 39236 142
= 17 39237
imp 39238 89
all 39239
imp 39240 89
imp 39241 89
imp 39235 39242
imp 39243 89
imp 39244 89
imp 39229 39245
imp 39246 89
imp 39247 89
imp 393 39248
imp 39249 89
imp 39250 89
all 39251
imp 39252 89
imp 39253 89
all 39254
imp 39255 89
* 70 142
= 39257 5
imp 5255 39258
imp 3359 39259
imp 39256 39260
imp 39221 39261
imp 39220 39262
+ 3396 1
= 39264 491
imp 39265 89
all 39266
imp 39267 89
imp 39268 2711
= 2713 3395
imp 39270 89
all 39271
imp 39272 89
= 14150 39222
= 184 24759
imp 39275 89
all 39276
imp 39277 89
imp 39278 1759
all 39279
all 39280
* 24661 5
s 39282
= 1652 39283
imp 39284 89
all 39285
imp 39286 89
* 1 39283
+ 39288 261
= 17 39289
imp 39290 89
all 39291
imp 39292 89
imp 39293 89
imp 39287 39294
imp 39295 89
imp 39296 89
imp 39281 39297
imp 39298 89
imp 39299 89
imp 393 39300
imp 39301 89
imp 39302 89
all 39303
imp 39304 89
imp 39305 89
all 39306
imp 39307 89
imp 39308 17002
imp 39309 89
imp 39310 89
imp 39274 39311
imp 39312 89
imp 39313 89
all 39314
imp 39315 89
imp 39316 89
all 39317
imp 39318 89
imp 39319 89
all 39320
imp 39321 89
imp 39322 89
all 39323
imp 39324 89
imp 39273 39325
imp 39326 89
imp 39269 39327
imp 39328 89
= 23067 2826
= 184 3242
imp 39331 89
all 39332
imp 39333 89
imp 39334 1759
all 39335
all 39336
s 3387
* 39338 5
s 39339
= 1652 39340
imp 39341 89
all 39342
imp 39343 89
* 1 39340
+ 39345 261
= 17 39346
imp 39347 89
all 39348
imp 39349 89
imp 39350 89
imp 39344 39351
imp 39352 89
imp 39353 89
imp 39337 39354
imp 39355 89
imp 39356 89
imp 393 39357
imp 39358 89
imp 39359 89
all 39360
imp 39361 89
imp 39362 89
all 39363
imp 39364 89
imp 5138 5714
imp 5827 39366
imp 39365 39367
imp 39330 39368
imp 39329 39369
all 39370
+ 23853 1
= 39372 496
imp 39373 89
all 39374
imp 39375 89
imp 39376 4555
= 4773 2818
imp 39378 89
all 39379
imp 39380 89
= 14238 3242
+ 6066 5999
= 184 39383
imp 39384 89
all 39385
imp 39386 89
imp 39387 1759
all 39388
all 39389
* 24704 5
s 39391
= 1652 39392
imp 39393 89
all 39394
imp 39395 89
* 1 39392
+ 39397 261
= 17 39398
imp 39399 89
all 39400
imp 39401 89
imp 39402 89
imp 39396 39403
imp 39404 89
imp 39405 89
imp 39390 39406
imp 39407 89
imp 39408 89
imp 393 39409
imp 39410 89
imp 39411 89
all 39412
imp 39413 89
imp 39414 89
all 39415
imp 39416 89
* 59 1604
= 39418 17
imp 39419 89
imp 1839 39420
imp 39421 89
imp 39422 89
imp 14288 39423
imp 39424 89
imp 39425 89
imp 39417 39426
imp 39427 89
imp 39428 89
imp 39382 39429
imp 39430 89
imp 39431 89
all 39432
imp 39433 89
imp 39434 89
all 39435
imp 39436 89
imp 39437 89
all 39438
imp 39439 89
imp 39440 89
all 39441
imp 39442 89
imp 39381 39443
imp 39444 89
imp 39377 39445
imp 39446 89
= 23077 3395
= 184 24655
imp 39449 89
all 39450
imp 39451 89
imp 39452 1759
all 39453
all 39454
s 39222
* 39456 5
s 39457
= 1652 39458
imp 39459 89
all 39460
imp 39461 89
* 1 39458
+ 39463 261
= 17 39464
imp 39465 89
all 39466
imp 39467 89
imp 39468 89
imp 39462 39469
imp 39470 89
imp 39471 89
imp 39455 39472
imp 39473 89
imp 39474 89
imp 393 39475
imp 39476 89
imp 39477 89
all 39478
imp 39479 89
imp 39480 89
all 39481
imp 39482 89
imp 18961 5447
imp 5445 39484
imp 39483 39485
imp 39448 39486
imp 39447 39487
all 39488
all 39489
+ 39338 1
= 39491 992
imp 39492 89
all 39493
imp 39494 89
imp 39495 15639
= 6691 3387
imp 39497 89
all 39498
imp 39499 89
+ 2720 127
= 39501 24655
+ 6326 6066
= 184 39503
imp 39504 89
all 39505
imp 39506 89
imp 39507 1759
all 39508
all 39509
* 24760 5
s 39511
= 1652 39512
imp 39513 89
all 39514
imp 39515 89
* 1 39512
+ 39517 261
= 17 39518
imp 39519 89
all 39520
imp 39521 89
imp 39522 89
imp 39516 39523
imp 39524 89
imp 39525 89
imp 39510 39526
imp 39527 89
imp 39528 89
imp 393 39529
imp 39530 89
imp 39531 89
all 39532
imp 39533 89
imp 39534 89
all 39535
imp 39536 89
imp 15122 6454
imp 39538 89
imp 39539 89
imp 393 39540
imp 39541 89
imp 39542 89
all 39543
imp 39544 89
imp 39545 89
all 39546
imp 39547 89
* 59 1739
= 39549 17
imp 39550 89
imp 1839 39551
imp 39552 89
imp 39553 89
imp 39548 39554
imp 39555 89
imp 39556 89
imp 39537 39557
imp 39558 89
imp 39559 89
imp 39502 39560
imp 39561 89
imp 39562 89
all 39563
imp 39564 89
imp 39565 89
all 39566
imp 39567 89
imp 39568 89
all 39569
imp 39570 89
imp 39571 89
all 39572
imp 39573 89
imp 39500 39574
imp 39575 89
imp 39496 39576
imp 39577 89
imp 1839 3307
imp 3305 39579
imp 3270 39580
imp 3233 39581
imp 39578 39582
all 39583
all 39584
all 39585
+ 39456 1
= 39587 1604
imp 39588 89
all 39589
imp 39590 89
imp 39591 2134
= 5154 39222
imp 39593 89
all 39594
imp 39595 89
+ 3108 127
= 39597 3234
+ 6421 6326
= 184 39599
imp 39600 89
all 39601
imp 39602 89
imp 39603 1759
all 39604
all 39605
s 39383
* 39607 5
s 39608
= 1652 39609
imp 39610 89
all 39611
imp 39612 89
* 1 39609
+ 39614 261
= 17 39615
imp 39616 89
all 39617
imp 39618 89
imp 39619 89
imp 39613 39620
imp 39621 89
imp 39622 89
imp 39606 39623
imp 39624 89
imp 39625 89
imp 393 39626
imp 39627 89
imp 39628 89
all 39629
imp 39630 89
imp 39631 89
all 39632
imp 39633 89
imp 19903 3178
imp 39635 89
imp 39636 89
imp 39634 39637
imp 39638 89
imp 39639 89
imp 39598 39640
imp 39641 89
imp 39642 89
all 39643
imp 39644 89
imp 39645 89
all 39646
imp 39647 89
imp 39648 89
all 39649
imp 39650 89
imp 39651 89
all 39652
imp 39653 89
imp 39596 39654
imp 39655 89
imp 39592 39656
imp 39657 89
imp 3172 3203
imp 39199 39659
imp 39165 39660
imp 39658 39661
all 39662
all 39663
all 39664
all 39665
+ 3243 1
= 39667 398
imp 39668 89
all 39669
imp 39670 89
imp 39671 2134
= 2128 3242
imp 39673 89
all 39674
imp 39675 89
= 3098 24703
+ 6490 6421
= 184 39678
imp 39679 89
all 39680
imp 39681 89
imp 39682 1759
all 39683
all 39684
s 39503
* 39686 5
s 39687
= 1652 39688
imp 39689 89
all 39690
imp 39691 89
* 1 39688
+ 39693 261
= 17 39694
imp 39695 89
all 39696
imp 39697 89
imp 39698 89
imp 39692 39699
imp 39700 89
imp 39701 89
imp 39685 39702
imp 39703 89
imp 39704 89
imp 393 39705
imp 39706 89
imp 39707 89
all 39708
imp 39709 89
imp 39710 89
all 39711
imp 39712 89
imp 39713 3181
imp 39714 89
imp 39715 89
imp 39677 39716
imp 39717 89
imp 39718 89
all 39719
imp 39720 89
imp 39721 89
all 39722
imp 39723 89
imp 39724 89
all 39725
imp 39726 89
imp 39727 89
all 39728
imp 39729 89
imp 39676 39730
imp 39731 89
imp 39672 39732
imp 39733 89
= 1737 39222
imp 39308 3204
imp 39735 39736
imp 39734 39737
all 39738
all 39739
all 39740
all 39741
all 39742
spec 3213 4549 6063
spec 39743 142 39744
spec 39666 127 39745
spec 39586 261 39746
spec 39490 1 39747
spec 39371 5 39748
spec 39263 17 39749
mp 3335 39750 6063
= 1 3220
spec 33204 142 33205
refl 4549
law 39754
subst 39752 4549 25602 39753 39755
mp 39154 39751 39756
mp 3423 39757 6063
mp 3386 39758 6063
mp 3359 39759 6063
* 5 2615
* 2615 142
= 1 39762
* 2615 1
* 17 555
= 39764 39765
spec 36317 17 36318
spec 39766 127 39767
refl 39153
law 39769
subst 39763 39153 39761 39768 39770
= 39151 4037
refl 39150
law 39773
subst 39772 69 1408 31162 39774
subst 39152 39153 39761 39768 39775
subst 39152 39761 39153 39771 39776
subst 39152 39153 1 39760 39777
= 1 39151
subst 39779 39150 39761 39776 39774
* 2615 5
* 35351 17
= 39782 1
* 17 1127
* 127 2610
= 39785 1
* 127 70
= 1987 39787
spec 13424 5 13425
spec 39788 127 39789
subst 39779 39150 39784 39790 39774
subst 39786 39150 39153 39775 39791
subst 39786 39153 39761 39768 39792
* 17 163
* 127 161
= 39795 555
spec 36637 5 36638
refl 39794
law 39798
subst 39796 163 1127 39797 39799
* 35351 1
* 127 1952
= 39801 39802
spec 13424 127 13425
spec 39803 5 39804
subst 39783 39794 39784 39800 39805
subst 39783 39784 39761 39793 39806
= 39148 2074
refl 3424
law 39809
subst 39808 719 2615 36639 39810
subst 39149 39781 39761 39807 39811
subst 39149 39761 39150 39780 39812
subst 39149 39150 1 39778 39813
intro 39814
intro 39815
intro 39816
intro 39817
gen 39818
gen 39819
gen 39820
gen 39821
gen 39822
gen 39823
mp 3435 39147 39824
intro 39825
imp 3588 89
all 39827
spec 1942 127 6063
spec 18643 17 18644
spec 38471 17 38472
mp 1790 39831 6063
mp 840 39830 39832
mp 29021 39833 28474
intro 39834
= 82 0
* 69 0
= 39837 1
* 64 0
mul0 64
law 39840
* 1 0
= 39837 39842
* 59 0
refl 39844
law 39845
subst 39843 59 64 36309 39846
subst 39838 39839 0 39841 39847
subst 39836 0 142 18967 39848
* 69 261
= 1 39850
= 1502 491
= 4948 5113
imp 39853 89
all 39854
imp 39855 89
+ 5118 398
= 17 39857
imp 39858 89
all 39859
imp 39860 89
imp 39861 89
imp 39856 39862
imp 39863 89
imp 39864 89
imp 5111 39865
imp 39866 89
imp 39867 89
imp 393 39868
imp 39869 89
imp 39870 89
all 39871
imp 39872 89
imp 39873 89
all 39874
imp 39875 89
* 70 261
= 39877 127
imp 3588 39878
imp 1790 39879
imp 39876 39880
imp 39852 39881
imp 17023 39882
imp 15687 4555
imp 15146 39426
imp 39885 89
imp 39886 89
imp 15693 39887
imp 39888 89
imp 39889 89
all 39890
imp 39891 89
imp 39892 89
all 39893
imp 39894 89
imp 39895 89
all 39896
imp 39897 89
imp 39898 89
all 39899
imp 39900 89
imp 15692 39901
imp 39902 89
imp 39884 39903
imp 39904 89
= 4048 496
= 3088 3280
imp 39907 89
all 39908
imp 39909 89
+ 3285 491
= 17 39911
imp 39912 89
all 39913
imp 39914 89
imp 39915 89
imp 39910 39916
imp 39917 89
imp 39918 89
imp 3277 39919
imp 39920 89
imp 39921 89
imp 393 39922
imp 39923 89
imp 39924 89
all 39925
imp 39926 89
imp 39927 89
all 39928
imp 39929 89
= 5446 142
imp 3685 39931
imp 5445 39932
imp 39930 39933
imp 39906 39934
imp 39905 39935
all 39936
= 6212 992
imp 39938 89
all 39939
imp 39940 89
imp 39941 15639
= 6691 1604
imp 39943 89
all 39944
imp 39945 89
= 39501 3108
imp 15851 39557
imp 39948 89
imp 39949 89
imp 39947 39950
imp 39951 89
imp 39952 89
all 39953
imp 39954 89
imp 39955 89
all 39956
imp 39957 89
imp 39958 89
all 39959
imp 39960 89
imp 39961 89
all 39962
imp 39963 89
imp 39946 39964
imp 39965 89
imp 39942 39966
imp 39967 89
= 1491 992
imp 5255 3307
imp 3305 39970
imp 14920 39971
imp 39969 39972
imp 39968 39973
all 39974
all 39975
= 6580 1604
imp 39977 89
all 39978
imp 39979 89
imp 39980 15758
= 39597 3137
= 1652 20056
imp 39983 89
all 39984
imp 39985 89
+ 20061 261
= 17 39987
imp 39988 89
all 39989
imp 39990 89
imp 39991 89
imp 39986 39992
imp 39993 89
imp 39994 89
imp 20054 39995
imp 39996 89
imp 39997 89
imp 393 39998
imp 39999 89
imp 40000 89
all 40001
imp 40002 89
imp 40003 89
all 40004
imp 40005 89
* 59 2720
= 40007 17
imp 40008 89
imp 1839 40009
imp 40010 89
imp 40011 89
imp 19903 40012
imp 40013 89
imp 40014 89
imp 40006 40015
imp 40016 89
imp 40017 89
imp 39982 40018
imp 40019 89
imp 40020 89
all 40021
imp 40022 89
imp 40023 89
all 40024
imp 40025 89
imp 40026 89
all 40027
imp 40028 89
imp 40029 89
all 40030
imp 40031 89
imp 6240 40032
imp 40033 89
imp 39981 40034
imp 40035 89
imp 1839 3174
imp 3172 40037
imp 3136 40038
imp 3099 40039
imp 40036 40040
all 40041
all 40042
all 40043
= 10135 1739
imp 40045 89
all 40046
imp 40047 89
imp 40048 2134
+ 3137 127
= 40050 3100
= 1652 18695
imp 40052 89
all 40053
imp 40054 89
+ 18700 261
= 17 40056
imp 40057 89
all 40058
imp 40059 89
imp 40060 89
imp 40055 40061
imp 40062 89
imp 40063 89
imp 18693 40064
imp 40065 89
imp 40066 89
imp 393 40067
imp 40068 89
imp 40069 89
all 40070
imp 40071 89
imp 40072 89
all 40073
imp 40074 89
imp 20081 3178
imp 40076 89
imp 40077 89
imp 40075 40078
imp 40079 89
imp 40080 89
imp 40051 40081
imp 40082 89
imp 40083 89
all 40084
imp 40085 89
imp 40086 89
all 40087
imp 40088 89
imp 40089 89
all 40090
imp 40091 89
imp 40092 89
all 40093
imp 40094 89
imp 6253 40095
imp 40096 89
imp 40049 40097
imp 40098 89
imp 14197 3203
imp 15026 40100
imp 15002 40101
imp 40099 40102
all 40103
all 40104
all 40105
all 40106
= 8020 398
imp 40108 89
all 40109
imp 40110 89
imp 40111 2134
= 2128 3108
imp 40113 89
all 40114
imp 40115 89
= 3098 5999
imp 18686 3181
imp 40118 89
imp 40119 89
imp 40117 40120
imp 40121 89
imp 40122 89
all 40123
imp 40124 89
imp 40125 89
all 40126
imp 40127 89
imp 40128 89
all 40129
imp 40130 89
imp 40131 89
all 40132
imp 40133 89
imp 40116 40134
imp 40135 89
imp 40112 40136
imp 40137 89
= 1737 2720
imp 15146 3204
imp 40139 40140
imp 40138 40141
all 40142
all 40143
all 40144
all 40145
all 40146
spec 3213 398 6063
spec 40147 261 40148
spec 40107 142 40149
spec 40044 127 40150
spec 39976 17 40151
spec 39937 5 40152
spec 39883 1 40153
mp 3202 40154 6063
mp 1738 40155 6063
mp 1790 40156 6063
mp 1825 40157 6063
mp 1839 40158 6063
refl 1840
law 40160
subst 39851 1840 17 40159 40161
subst 7934 1840 0 39849 40162
mp 1209 39835 40163
intro 40164
mp 2134 40165 28454
intro 40166
mp 28374 28381 40167
mp 1583 6063 40168
intro 40169
gen 40170
mp 17269 17270 40171
intro 40172
dne 40173
mp 730 6063 40174
intro 40175
gen 40176
mp 39828 39829 40177
intro 40178
dne 40179
mp 840 6063 40180
intro 40181
gen 40182
mp 39828 39829 40183
intro 40184
dne 40185
mp 655 6063 40186
intro 40187
gen 40188
mp 744 6063 40189
intro 40190
dne 40191
intro 40192
intro 40193
gen 40194
gen 40195
gen 40196
mp 3219 39826 40197
intro 40198
mp 3199 6063 6063
intro 40200
intro 40201
mp 3201 6063 40202
intro 40203
dne 40204
spec 3095 127 6063
mp 1738 40206 6063
intro 40207
mp 3097 40205 40208
= 39850 127
* 719 398
= 40211 142
* 2487 491
= 40213 261
* 2815 496
= 40215 398
* 2856 992
= 40217 1
= 8753 3111
imp 40219 89
all 40220
imp 40221 89
+ 3116 992
= 17 40223
imp 40224 89
all 40225
imp 40226 89
imp 40227 89
imp 40222 40228
imp 40229 89
imp 40230 89
imp 3107 40231
imp 40232 89
imp 40233 89
imp 393 40234
imp 40235 89
imp 40236 89
all 40237
imp 40238 89
imp 40239 89
all 40240
imp 40241 89
= 6212 6287
imp 40243 89
all 40244
imp 40245 89
+ 6292 1604
= 17 40247
imp 40248 89
all 40249
imp 40250 89
imp 40251 89
imp 40246 40252
imp 40253 89
imp 40254 89
imp 14277 40255
imp 40256 89
imp 40257 89
imp 393 40258
imp 40259 89
imp 40260 89
all 40261
imp 40262 89
imp 40263 89
all 40264
imp 40265 89
imp 21231 11395
imp 40266 40267
imp 19437 119
imp 39548 40269
all 40270
spec 3086 1604 6063
spec 40271 398 40272
spec 40268 17 40273
mp 40242 40274 6063
mp 3136 40275 6063
subst 2704 398 17 40276 24592
* 10704 992
= 40278 127
= 4853 3147
imp 40280 89
all 40281
imp 40282 89
+ 3152 496
= 17 40284
imp 40285 89
all 40286
imp 40287 89
imp 40288 89
imp 40283 40289
imp 40290 89
imp 40291 89
imp 3144 40292
imp 40293 89
imp 40294 89
imp 393 40295
imp 40296 89
imp 40297 89
all 40298
imp 40299 89
imp 40300 89
all 40301
imp 40302 89
imp 21020 12543
imp 40242 40304
imp 21231 119
imp 14288 40306
all 40307
spec 3086 992 6063
spec 40308 261 40309
spec 40305 5 40310
mp 40303 40311 6063
mp 3172 40312 6063
subst 2986 261 5 40313 19444
* 70 992
= 40315 127
imp 18961 7378
imp 19688 40317
imp 20798 119
imp 3172 40319
all 40320
spec 3086 491 6063
spec 40321 142 40322
spec 40318 1 40323
mp 18950 40324 6063
imp 20460 8096
imp 40326 89
imp 40327 89
imp 393 40328
imp 40329 89
imp 40330 89
all 40331
imp 40332 89
imp 40333 89
all 40334
imp 40335 89
= 3098 4040
= 25254 23253
= 142 496
imp 40338 40339
= 25110 13
imp 40341 29102
all 40342
spec 46 127 6063
spec 40343 491 40344
spec 40340 992 40345
= 36228 1
= 1 36007
refl 4040
law 40349
subst 40348 4040 1604 6063 40350
subst 40347 1604 4040 40351 6063
mp 40337 40346 40352
subst 40336 127 491 40353 6063
mp 5138 40325 40354
subst 3686 142 1 40355 12831
subst 40316 1 142 40356 6063
subst 40279 5 261 40314 40357
subst 40218 17 398 40277 40358
intro 40359
mp 3174 6063 6063
intro 40361
intro 40362
mp 3176 6063 40363
intro 40364
dne 40365
mp 3174 40360 40366
intro 40367
mp 1839 6063 6063
intro 40369
intro 40370
mp 3176 6063 40371
intro 40372
dne 40373
mp 1839 40368 40374
intro 40375
mp 3177 6063 6063
intro 40377
intro 40378
mp 3179 6063 40379
intro 40380
dne 40381
mp 3177 40376 40382
intro 40383
mp 3172 6063 6063
intro 40385
intro 40386
mp 3179 6063 40387
intro 40388
dne 40389
mp 3172 40384 40390
intro 40391
mp 3180 6063 6063
intro 40393
intro 40394
mp 3182 6063 40395
intro 40396
dne 40397
mp 3180 40392 40398
intro 40399
mp 3136 6063 6063
intro 40401
intro 40402
mp 3182 6063 40403
intro 40404
dne 40405
mp 3136 40400 40406
intro 40407
mp 3183 6063 6063
intro 40409
intro 40410
mp 3185 6063 40411
intro 40412
dne 40413
mp 3183 40408 40414
intro 40415
mp 3099 6063 6063
intro 40417
intro 40418
mp 3185 6063 40419
intro 40420
dne 40421
mp 3099 40416 40422
intro 40423
mp 3186 40424 6063
mp 40216 6063 40425
intro 40426
gen 40427
mp 3188 6063 40428
intro 40429
dne 40430
mp 40214 6063 40431
intro 40432
gen 40433
mp 3191 6063 40434
intro 40435
dne 40436
mp 40212 6063 40437
intro 40438
gen 40439
mp 3194 6063 40440
intro 40441
dne 40442
mp 40210 6063 40443
intro 40444
gen 40445
mp 3197 40209 40446
intro 40447
dne 40448
intro 40449
intro 40450
intro 40451
intro 40452
intro 40453
gen 40454
gen 40455
gen 40456
gen 40457
gen 40458
gen 40459
gen 40460
mp 3214 40199 40461
intro 40462
= 184 2026
imp 40464 89
all 40465
imp 40466 89
imp 40467 1759
all 40468
all 40469
* 8701 5
s 40471
= 260 40472
imp 40473 89
all 40474
imp 40475 89
* 1 40472
+ 40477 142
= 17 40478
imp 40479 89
all 40480
imp 40481 89
imp 40482 89
imp 40476 40483
imp 40484 89
imp 40485 89
imp 40470 40486
imp 40487 89
imp 40488 89
imp 393 40489
imp 40490 89
imp 40491 89
all 40492
imp 40493 89
imp 40494 89
all 40495
imp 40496 89
= 422 40472
imp 40498 89
all 40499
imp 40500 89
+ 40477 127
= 17 40502
imp 40503 89
all 40504
imp 40505 89
imp 40506 89
imp 40501 40507
imp 40508 89
imp 40509 89
imp 40470 40510
imp 40511 89
imp 40512 89
imp 393 40513
imp 40514 89
imp 40515 89
all 40516
imp 40517 89
imp 40518 89
all 40519
imp 40520 89
imp 40521 119
imp 40497 40522
all 40523
all 40524
imp 3086 40525
all 40526
all 26736
ind 3086
spec 3031 1 6063
mp 3030 40530 6063
subst 460 1 51 40531 7546
spec 3031 5 6063
mp 26733 40533 6063
subst 2502 51 1 40532 40534
intro 40535
intro 40536
gen 40537
gen 40538
mp 40528 40529 40539
= 17 287
imp 40541 89
imp 1839 40542
imp 40543 89
imp 40544 89
all 40545
= 5 270
imp 40547 89
imp 3588 40548
imp 40549 89
imp 40550 89
all 40551
imp 40552 89
imp 32471 40553
spec 3067 17 6063
spec 40554 5 40555
mp 40497 40556 6063
= 17 270
imp 40558 89
imp 3588 40559
imp 40560 89
imp 40561 89
all 40562
= 260 6922
imp 40564 89
all 40565
imp 40566 89
+ 6927 142
= 17 40568
imp 40569 89
all 40570
imp 40571 89
imp 40572 89
imp 40567 40573
imp 40574 89
imp 40575 89
imp 32460 40576
imp 40577 89
imp 40578 89
imp 393 40579
imp 40580 89
imp 40581 89
all 40582
imp 40583 89
imp 40584 89
all 40585
imp 40586 89
imp 8394 1759
all 40588
all 40589
imp 40590 8414
imp 40591 89
imp 40592 89
imp 393 40593
imp 40594 89
imp 40595 89
all 40596
imp 40597 89
imp 40598 89
all 40599
imp 40600 89
* 262 1
= 5 40602
imp 40603 89
imp 3685 40604
imp 40605 89
imp 40606 89
all 40607
imp 40608 89
imp 40601 40609
spec 3067 127 6063
spec 40610 5 40611
mp 40587 40612 6063
* 262 17
= 40614 1
mp 40558 6063 6063
intro 40616
intro 40617
mp 40560 6063 40618
intro 40619
dne 40620
subst 2277 17 270 40621 8010
= 40614 40602
imp 3685 2502
imp 3359 40624
imp 5255 119
imp 5827 40626
all 40627
spec 40628 5 6063
spec 40625 1 40629
= 127 267
imp 40631 89
imp 3386 40632
mp 3386 6063 6063
intro 40634
intro 40635
mp 40633 6063 40636
intro 40637
dne 40638
mp 3386 40630 40639
mp 40560 6063 38741
intro 40641
dne 40642
mp 3588 40640 40643
refl 267
law 40645
subst 40623 5 1 40644 40646
subst 40615 270 17 40622 40647
mp 40631 6063 6063
intro 40649
intro 40650
mp 40633 6063 40651
intro 40652
dne 40653
subst 7409 267 17 40648 40654
mp 29064 6063 40655
intro 40656
gen 40657
mp 40563 40613 40658
intro 40659
dne 40660
mp 37 6063 40661
intro 40662
gen 40663
mp 40546 40557 40664
intro 40665
dne 40666
intro 40667
intro 40668
gen 40669
gen 40670
intro 40671
gen 40672
mp 40527 40540 40673
mp 3087 40463 40674
intro 40675
imp 3043 659
all 40677
imp 3070 40678
all 40679
imp 3030 659
all 40681
ind 3070
spec 250 0 6063
subst 659 51 1 40532 40684
intro 40685
gen 40686
mp 40682 40683 40687
= 5 287
imp 40689 89
imp 1839 40690
imp 40691 89
imp 40692 89
all 40693
imp 40694 89
imp 40521 40695
spec 3067 5 6063
spec 40696 1 40697
mp 3043 40698 6063
subst 476 5 3058 6063 17110
= 246 259
imp 40701 89
all 40702
imp 40703 89
= 246 267
imp 40705 89
all 40706
imp 40707 89
imp 659 40708
imp 40704 40709
spec 666 183 6063
spec 40710 1 40711
mp 16572 40712 16607
imp 1839 659
spec 40714 1 6063
mp 3057 40715 6063
mp 659 40713 40716
subst 659 3058 5 40700 40717
intro 40718
mp 3059 6063 6063
intro 40720
intro 40721
mp 3061 6063 40722
intro 40723
dne 40724
mp 3059 40719 40725
intro 40726
mp 3057 6063 6063
intro 40728
intro 40729
mp 3061 6063 40730
intro 40731
dne 40732
mp 3057 40727 40733
intro 40734
mp 3062 40735 6063
mp 655 6063 40736
intro 40737
gen 40738
mp 3064 40699 40739
intro 40740
dne 40741
intro 40742
gen 40743
intro 40744
gen 40745
mp 40680 40688 40746
mp 3071 40676 40747
intro 40748
imp 40546 89
= 127 270
imp 40751 89
imp 3588 40752
imp 40753 89
imp 40754 89
all 40755
imp 40756 89
s 40614
= 7 40758
imp 40759 89
all 40760
imp 40761 89
* 1 40758
+ 40763 5
= 127 40764
imp 40765 89
all 40766
imp 40767 89
imp 40768 89
imp 40762 40769
imp 40770 89
imp 40771 89
all 40772
= 261 321
imp 40774 89
all 40775
imp 40776 89
imp 40777 89
imp 319 40778
imp 40779 89
imp 40780 89
all 40781
imp 40782 89
all 40783
spec 618 5 6063
spec 40784 1 40785
spec 616 127 40786
= 142 40602
imp 40788 89
imp 3685 40789
imp 40790 89
imp 40791 89
all 40792
imp 40793 89
spec 40792 1 6063
= 142 386
imp 40796 89
all 40797
imp 40798 89
imp 40799 89
imp 384 40800
imp 40801 89
= 398 321
imp 40803 89
all 40804
imp 40805 89
imp 40806 89
imp 319 40807
imp 40808 89
= 398 1751
imp 40810 89
all 40811
imp 40812 89
imp 40813 89
imp 1750 40814
imp 40815 89
imp 40809 40816
imp 1541 40817
all 40818
all 40819
= 184 1546
imp 40821 89
all 40822
imp 40823 89
+ 1551 17
= 142 40825
imp 40826 89
all 40827
imp 40828 89
imp 40829 89
imp 40824 40830
imp 40831 89
imp 40832 89
imp 40820 40833
imp 40834 89
imp 40835 89
imp 40802 40836
imp 40837 89
imp 40838 89
all 40839
imp 40840 89
spec 3586 17 6063
= 378 7739
imp 40843 89
all 40844
imp 40845 89
* 1 7739
+ 40847 51
= 127 40848
imp 40849 89
all 40850
imp 40851 89
imp 40852 89
imp 40846 40853
imp 40854 89
* 402 142
s 40856
= 1746 40857
imp 40858 89
all 40859
imp 40860 89
* 1 40857
+ 40862 1744
= 261 40863
imp 40864 89
all 40865
imp 40866 89
imp 40867 89
imp 40861 40868
imp 40869 89
imp 1016 40870
imp 495 40871
all 40872
all 40873
imp 40874 40772
imp 40875 89
imp 40876 89
imp 40855 40877
imp 40878 89
spec 40839 5 6063
mp 40855 6063 6063
= 422 1798
imp 40882 89
all 40883
imp 40884 89
+ 7596 1
= 40886 6899
imp 40887 89
all 40888
imp 40889 89
+ 6904 7595
= 398 40891
imp 40892 89
all 40893
imp 40894 89
imp 40895 89
imp 40890 40896
imp 40897 89
imp 6848 40898
imp 40885 40899
* 402 398
s 40901
= 1746 40902
imp 40903 89
all 40904
imp 40905 89
* 1 40902
+ 40907 1744
= 491 40908
imp 40909 89
all 40910
imp 40911 89
imp 40912 89
imp 40906 40913
imp 40914 89
imp 873 40915
imp 8394 40916
all 40917
spec 40918 5 6063
spec 40900 1 40919
= 2713 2026
imp 40921 89
all 40922
imp 40923 89
imp 11381 5711
imp 29112 40925
spec 29502 398 29503
spec 40926 1058 40927
mp 495 40928 6063
spec 117 398 6063
mp 40924 40929 40930
mp 40467 40920 40931
mp 1016 40932 6063
intro 40933
intro 40934
gen 40935
gen 40936
mp 40874 6063 40937
mp 40771 40938 6063
intro 40939
mp 40876 40881 40940
intro 40941
mp 40879 40880 40942
intro 40943
mp 40841 40842 40944
intro 40945
mp 3588 6063 40946
+ 517 1
* 8701 17
s 40949
= 40948 40950
imp 40951 89
all 40952
imp 40953 89
* 1 40950
+ 40955 516
= 127 40956
imp 40957 89
all 40958
imp 40959 89
imp 40960 89
imp 40954 40961
imp 40962 89
= 260 40950
imp 40964 89
all 40965
imp 40966 89
+ 40955 142
= 127 40968
imp 40969 89
all 40970
imp 40971 89
imp 40972 89
imp 40967 40973
imp 40974 89
* 6920 127
s 40976
= 1652 40977
imp 40978 89
all 40979
imp 40980 89
* 1 40977
+ 40982 261
= 142 40983
imp 40984 89
all 40985
imp 40986 89
imp 40987 89
imp 40981 40988
imp 40989 89
= 7 40977
imp 40991 89
all 40992
imp 40993 89
+ 40982 5
= 142 40995
imp 40996 89
all 40997
imp 40998 89
imp 40999 89
imp 40994 41000
imp 41001 89
imp 41002 7409
imp 40990 41003
* 8398 142
s 41005
= 184 41006
imp 41007 89
all 41008
imp 41009 89
* 1 41006
+ 41011 17
= 261 41012
imp 41013 89
all 41014
imp 41015 89
imp 41016 89
imp 41010 41017
imp 41018 89
= 7 41006
imp 41020 89
all 41021
imp 41022 89
+ 41011 5
= 261 41024
imp 41025 89
all 41026
imp 41027 89
imp 41028 89
imp 41023 41029
imp 41030 89
imp 41031 119
imp 41019 41032
all 41033
= 184 750
imp 41035 89
all 41036
imp 41037 89
+ 6840 17
= 398 41039
imp 41040 89
all 41041
imp 41042 89
imp 41043 89
imp 41038 41044
imp 41045 89
imp 6848 119
imp 41046 41047
all 41048
all 41049
= 491 350
imp 41051 89
all 41052
imp 41053 89
imp 41054 89
imp 348 41055
imp 41056 89
= 491 362
imp 41058 89
all 41059
imp 41060 89
imp 41061 89
imp 361 41062
imp 41063 89
imp 41064 119
imp 41057 41065
all 41066
all 41067
all 41068
spec 375 17 6063
spec 41069 5 41070
spec 41050 259 41071
spec 41034 127 41072
spec 41004 270 41073
mp 40975 41074 6063
* 1058 127
s 41076
= 7 41077
imp 41078 89
all 41079
imp 41080 89
* 1 41077
+ 41082 5
= 142 41083
imp 41084 89
all 41085
imp 41086 89
imp 41087 89
imp 41081 41088
imp 41089 89
+ 1546 1
= 41091 40977
imp 41092 89
all 41093
imp 41094 89
+ 40982 1545
= 142 41096
imp 41097 89
all 41098
imp 41099 89
imp 41100 89
imp 41095 41101
imp 41102 89
imp 41090 41103
imp 36924 41104
imp 40467 40871
all 41106
spec 41107 142 6063
spec 41105 1 41108
mp 36920 41109 36929
mp 40771 41110 6063
mp 40963 41075 41111
mp 40751 40947 41112
intro 41113
mp 40754 40795 41114
intro 41115
mp 40794 6063 41116
intro 41117
gen 41118
mp 40773 40787 41119
intro 41120
dne 41121
intro 41122
mp 1282 6063 6063
intro 41124
intro 41125
mp 3033 6063 41126
intro 41127
dne 41128
mp 1282 41123 41129
intro 41130
mp 1909 6063 6063
intro 41132
intro 41133
mp 3033 6063 41134
intro 41135
dne 41136
mp 1909 41131 41137
intro 41138
mp 3034 6063 6063
intro 41140
intro 41141
mp 3036 6063 41142
intro 41143
dne 41144
mp 3034 41139 41145
intro 41146
mp 393 6063 6063
intro 41148
intro 41149
mp 3036 6063 41150
intro 41151
dne 41152
mp 393 41147 41153
intro 41154
mp 3037 41155 6063
mp 40757 6063 41156
intro 41157
gen 41158
mp 3039 6063 41159
intro 41160
dne 41161
mp 40750 6063 41162
intro 41163
gen 41164
mp 3042 6063 41165
intro 41166
dne 41167
intro 41168
gen 41169
gen 41170
mp 3068 40749 41171
intro 41172
= 5 51
= 17 51
= 260 7739
imp 41176 89
all 41177
imp 41178 89
+ 40847 142
= 127 41180
imp 41181 89
all 41182
imp 41183 89
imp 41184 89
imp 41179 41185
imp 41186 89
= 7 7739
imp 41188 89
all 41189
imp 41190 89
+ 40847 5
= 127 41192
imp 41193 89
all 41194
imp 41195 89
imp 41196 89
imp 41191 41197
imp 41198 89
imp 41199 7934
imp 41187 41200
* 51 127
s 41202
= 184 41203
imp 41204 89
all 41205
imp 41206 89
* 1 41203
+ 41208 17
= 142 41209
imp 41210 89
all 41211
imp 41212 89
imp 41213 89
imp 41207 41214
imp 41215 89
= 7 41203
imp 41217 89
all 41218
imp 41219 89
+ 41208 5
= 142 41221
imp 41222 89
all 41223
imp 41224 89
imp 41225 89
imp 41220 41226
imp 41227 89
imp 41228 119
imp 41216 41229
all 41230
= 398 350
imp 41232 89
all 41233
imp 41234 89
imp 41235 89
imp 348 41236
imp 41237 89
= 398 362
imp 41239 89
all 41240
imp 41241 89
imp 41242 89
imp 361 41243
imp 41244 89
imp 41245 119
imp 41238 41246
all 41247
all 41248
all 41249
spec 375 5 6063
spec 41250 1 41251
spec 373 0 41252
spec 41231 17 41253
spec 41201 51 41254
mp 434 41255 6063
mp 393 41256 6063
intro 41257
mp 434 6063 6063
intro 41259
intro 41260
mp 3020 6063 41261
intro 41262
dne 41263
mp 434 41258 41264
intro 41265
mp 1881 6063 6063
intro 41267
intro 41268
mp 3020 6063 41269
intro 41270
dne 41271
mp 1881 41266 41272
intro 41273
mp 3021 6063 6063
intro 41275
intro 41276
mp 3023 6063 41277
intro 41278
dne 41279
mp 3021 41274 41280
intro 41281
mp 3023 6063 41150
intro 41283
dne 41284
mp 393 41282 41285
intro 41286
mp 3024 41287 6063
mp 41175 6063 41288
intro 41289
gen 41290
mp 3026 6063 41291
intro 41292
dne 41293
mp 41174 6063 41294
intro 41295
gen 41296
mp 3029 6063 41297
intro 41298
dne 41299
intro 41300
gen 41301
mp 3032 41173 41302
intro 41303
= 1 18
= 13 0
mp 3000 6063 6063
intro 41307
intro 41308
mp 3002 6063 41309
intro 41310
dne 41311
mp 2994 41312 6063
subst 476 5 0 41313 17110
mp 3005 6063 6063
intro 41315
intro 41316
mp 3007 6063 41317
intro 41318
dne 41319
mp 2994 41320 6063
subst 460 1 0 41321 7546
subst 26252 0 1 41322 26255
subst 41306 0 5 41314 41323
refl 8
law 41325
subst 41305 8 0 41324 41326
mp 2995 6063 6063
intro 41328
intro 41329
mp 2997 6063 41330
intro 41331
dne 41332
mp 2994 41333 6063
subst 7934 0 8 41327 41334
mp 2969 6063 41335
intro 41336
imp 35111 2134
imp 27431 35114
imp 41339 89
imp 41340 89
all 41341
imp 41342 89
imp 35120 14432
imp 4782 41344
imp 41345 89
imp 41343 41346
imp 41347 89
imp 41348 89
imp 41338 41349
imp 41350 89
imp 41351 89
imp 27417 41352
imp 41353 89
imp 41354 89
all 41355
imp 41356 89
imp 16929 17025
imp 41358 89
imp 41359 89
all 41360
imp 41361 89
imp 41362 35182
imp 41363 89
imp 41364 89
imp 18982 41365
imp 41366 89
imp 41367 89
imp 16915 41368
imp 41369 89
imp 41370 89
all 41371
imp 41372 89
imp 4848 2918
imp 41374 89
imp 41375 89
all 41376
imp 41377 89
imp 2712 14432
imp 4782 41379
imp 41380 89
imp 41378 41381
imp 41382 89
imp 41383 89
imp 4155 41384
imp 41385 89
imp 41386 89
imp 4834 41387
imp 41388 89
imp 41389 89
all 41390
imp 41391 89
= 127 25
imp 41392 41393
imp 41373 41394
imp 41357 41395
= 4386 0
imp 41397 2711
= 64 3895
imp 41399 89
imp 31942 41400
imp 41401 89
imp 41402 89
all 41403
imp 41404 89
imp 41397 89
imp 41406 14530
imp 5142 41407
imp 41408 89
imp 41405 41409
imp 41410 89
imp 41411 89
imp 41398 41412
imp 41413 89
imp 41414 89
imp 31928 41415
imp 41416 89
imp 41417 89
all 41418
imp 41419 89
imp 16151 18092
imp 41421 89
imp 41422 89
all 41423
imp 41424 89
imp 41425 35241
imp 41426 89
imp 41427 89
imp 16137 41428
imp 41429 89
imp 41430 89
imp 16136 41431
imp 41432 89
imp 41433 89
all 41434
imp 41435 89
imp 14519 17025
imp 41437 89
imp 41438 89
all 41439
imp 41440 89
imp 17031 14530
imp 5142 41442
imp 41443 89
imp 41441 41444
imp 41445 89
imp 41446 89
imp 4574 41447
imp 41448 89
imp 41449 89
imp 14489 41450
imp 41451 89
imp 41452 89
all 41453
imp 41454 89
imp 41455 19134
imp 41436 41456
imp 41420 41457
all 41458
= 3895 0
imp 41460 489
= 64 4378
imp 41462 89
imp 5312 41463
imp 41464 89
imp 41465 89
all 41466
imp 41467 89
imp 41460 89
imp 41469 5218
imp 5212 41470
imp 41471 89
imp 41468 41472
imp 41473 89
imp 41474 89
imp 41461 41475
imp 41476 89
imp 41477 89
imp 5298 41478
imp 41479 89
imp 41480 89
all 41481
imp 41482 89
imp 15613 18265
imp 41484 89
imp 41485 89
all 41486
imp 41487 89
imp 41488 39025
imp 41489 89
imp 41490 89
imp 16170 41491
imp 41492 89
imp 41493 89
imp 15599 41494
imp 41495 89
imp 41496 89
all 41497
imp 41498 89
imp 15065 18092
imp 41500 89
imp 41501 89
all 41502
imp 41503 89
imp 18098 5218
imp 5212 41505
imp 41506 89
imp 41504 41507
imp 41508 89
imp 41509 89
imp 18076 41510
imp 41511 89
imp 41512 89
imp 15051 41513
imp 41514 89
imp 41515 89
all 41516
imp 41517 89
imp 41518 2969
imp 41499 41519
imp 41483 41520
all 41521
all 41522
= 28580 0
imp 41524 489
* 1604 261
= 64 41526
imp 41527 89
imp 22524 41528
imp 41529 89
imp 41530 89
all 41531
imp 41532 89
imp 41524 89
imp 41534 15227
imp 15222 41535
imp 41536 89
imp 41533 41537
imp 41538 89
imp 41539 89
imp 41525 41540
imp 41541 89
imp 41542 89
imp 22510 41543
imp 41544 89
imp 41545 89
all 41546
imp 41547 89
imp 15913 1209
imp 15732 19280
imp 41550 89
imp 41551 89
all 41552
imp 41553 89
imp 19286 15227
imp 15222 41555
imp 41556 89
imp 41554 41557
imp 41558 89
imp 41559 89
imp 41549 41560
imp 41561 89
imp 41562 89
imp 15718 41563
imp 41564 89
imp 41565 89
all 41566
imp 41567 89
imp 38400 2969
imp 41568 41569
imp 41548 41570
all 41571
all 41572
all 41573
imp 207 41574
imp 2712 41575
imp 2710 41576
imp 17293 2969
imp 38452 41578
imp 38430 41579
all 41580
all 41581
all 41582
imp 207 41583
imp 2893 41584
imp 14484 41585
all 41586
spec 2980 261 6063
spec 41587 142 41588
spec 41577 127 41589
mp 2992 41590 6063
mp 2177 41591 6063
mp 554 41592 6063
spec 41523 17 41593
spec 41459 5 41594
spec 41396 1 41595
mp 2993 6063 6063
intro 41597
intro 41598
mp 2997 6063 41599
intro 41600
dne 41601
mp 2992 41602 6063
mp 2915 41596 41603
mp 2999 6063 6063
intro 41605
intro 41606
mp 3002 6063 41607
intro 41608
dne 41609
mp 2992 41610 6063
mp 2937 41604 41611
mp 3004 6063 6063
intro 41613
intro 41614
mp 3007 6063 41615
intro 41616
dne 41617
mp 2992 41618 6063
mp 2968 41612 41619
mp 2969 6063 41620
intro 41621
mp 2994 41337 41622
intro 41623
dne 41624
intro 41625
intro 41626
intro 41627
gen 41628
gen 41629
gen 41630
intro 41631
intro 41632
gen 41633
gen 41634
gen 41635
mp 3019 41304 41636
intro 41637
= 127 18
imp 4812 2918
imp 41640 89
imp 41641 89
all 41642
imp 41643 89
imp 41644 41381
imp 41645 89
imp 41646 89
imp 2916 41647
imp 41648 89
imp 41649 89
imp 4778 41650
imp 41651 89
imp 41652 89
all 41653
= 142 2812
imp 41460 487
imp 15065 41463
imp 41657 89
imp 41658 89
all 41659
imp 41660 89
imp 41661 41472
imp 41662 89
imp 41663 89
imp 41656 41664
imp 41665 89
imp 41666 89
imp 15051 41667
imp 41668 89
imp 41669 89
all 41670
imp 41671 89
= 1 17596
imp 41672 41673
imp 4777 2813
imp 35111 2813
imp 2822 4798
all 41677
all 41678
imp 41679 2843
imp 41680 89
imp 41681 89
imp 393 41682
imp 41683 89
imp 41684 89
all 41685
imp 41686 89
imp 41687 89
all 41688
imp 41689 89
= 2855 4386
imp 41691 89
imp 41690 41692
imp 41693 89
imp 41694 89
all 41695
imp 41696 89
= 14427 69
imp 41698 89
all 41699
imp 41700 89
imp 41701 89
imp 35120 41702
imp 4782 41703
imp 41704 89
imp 41697 41705
imp 41706 89
imp 41707 89
imp 41676 41708
imp 41709 89
imp 41710 89
imp 41675 41711
imp 41712 89
= 17596 0
imp 14488 41714
imp 41397 41714
imp 3391 14505
all 41717
all 41718
imp 41719 3412
imp 41720 89
imp 41721 89
imp 393 41722
imp 41723 89
imp 41724 89
all 41725
imp 41726 89
imp 41727 89
all 41728
imp 41729 89
imp 41730 41400
imp 41731 89
imp 41732 89
all 41733
imp 41734 89
imp 41735 41409
imp 41736 89
imp 41737 89
imp 41716 41738
imp 41739 89
imp 41740 89
imp 41715 41741
imp 41742 89
= 4378 0
imp 41744 487
= 64 3886
imp 41746 89
imp 15213 41747
imp 41748 89
imp 41749 89
all 41750
imp 41751 89
imp 41744 89
imp 41753 15227
imp 15222 41754
imp 41755 89
imp 41752 41756
imp 41757 89
imp 41758 89
imp 41745 41759
imp 41760 89
imp 41761 89
imp 15183 41762
imp 41763 89
imp 41764 89
all 41765
imp 41766 89
= 1 4549
imp 41767 41768
all 41769
imp 41743 41770
= 3886 0
imp 41772 487
= 64 32598
imp 41774 89
imp 15313 41775
imp 41776 89
imp 41777 89
all 41778
imp 41779 89
imp 41772 89
imp 41781 15328
imp 15322 41782
imp 41783 89
imp 41780 41784
imp 41785 89
imp 41786 89
imp 41773 41787
imp 41788 89
imp 41789 89
imp 15283 41790
imp 41791 89
imp 41792 89
all 41793
imp 41794 89
imp 41795 476
all 41796
imp 41669 41797
all 41798
imp 17341 476
all 41800
imp 15238 41801
all 41802
all 41803
spec 2251 491 6063
spec 41804 2856 41805
spec 41799 2812 41806
spec 41771 59 41807
imp 16929 35642
imp 41809 89
imp 41810 89
all 41811
imp 41812 89
imp 41813 35655
imp 41814 89
imp 41815 89
imp 18982 41816
imp 41817 89
imp 41818 89
imp 16915 41819
imp 41820 89
imp 16965 35692
imp 41822 89
imp 41823 89
all 41824
imp 41825 89
imp 41826 35705
imp 41827 89
imp 41828 89
imp 22243 41829
imp 41830 89
imp 41831 89
imp 16951 41832
imp 41833 89
imp 15546 17025
imp 41835 89
imp 41836 89
all 41837
imp 41838 89
imp 41839 41444
imp 41840 89
imp 41841 89
imp 18982 41842
imp 41843 89
imp 41844 89
imp 15532 41845
imp 41846 89
* 1 163
= 41848 3895
imp 41849 89
imp 41730 41850
imp 41851 89
imp 41852 89
all 41853
imp 41854 89
= 14525 163
imp 41856 89
all 41857
imp 41858 89
imp 41859 89
imp 41406 41860
imp 5142 41861
imp 41862 89
imp 41855 41863
imp 41864 89
imp 41865 89
imp 41716 41866
imp 41867 89
imp 41868 89
imp 41715 41869
imp 41870 89
imp 41847 41871
imp 41834 41872
imp 17031 41873
imp 18098 41874
imp 5153 41875
imp 15758 2711
= 2074 992
imp 41878 89
imp 5203 41879
imp 41880 89
imp 41881 89
all 41882
imp 41883 89
= 5213 17
imp 41885 89
all 41886
imp 41887 89
imp 41888 89
imp 18271 41889
imp 5212 41890
imp 41891 89
imp 41884 41892
imp 41893 89
imp 41894 89
imp 41877 41895
imp 41896 89
imp 41897 89
imp 5159 41898
imp 41899 89
imp 5270 18092
imp 41901 89
imp 41902 89
all 41903
imp 41904 89
imp 41905 41507
imp 41906 89
imp 41907 89
imp 22243 41908
imp 41909 89
imp 41910 89
imp 5256 41911
imp 41912 89
= 4549 0
imp 5158 41914
imp 41460 41914
imp 39226 5176
all 41917
all 41918
= 422 39231
imp 41920 89
all 41921
imp 41922 89
+ 39236 127
= 17 41924
imp 41925 89
all 41926
imp 41927 89
imp 41928 89
imp 41923 41929
imp 41930 89
imp 41931 89
imp 41919 41932
imp 41933 89
imp 41934 89
imp 393 41935
imp 41936 89
imp 41937 89
all 41938
imp 41939 89
imp 41940 89
all 41941
imp 41942 89
= 2855 4378
imp 41944 89
imp 41943 41945
imp 41946 89
imp 41947 89
all 41948
imp 41949 89
= 5213 69
imp 41951 89
all 41952
imp 41953 89
imp 41954 89
imp 41469 41955
imp 5212 41956
imp 41957 89
imp 41950 41958
imp 41959 89
imp 41960 89
imp 41916 41961
imp 41962 89
imp 41963 89
imp 41915 41964
imp 41965 89
imp 41913 41966
imp 41900 41967
imp 18098 41968
imp 18271 41969
imp 15178 41970
all 41971
imp 15182 4555
imp 15913 4555
imp 5108 15199
all 41975
all 41976
imp 41977 5127
imp 41978 89
imp 41979 89
imp 393 41980
imp 41981 89
imp 41982 89
all 41983
imp 41984 89
imp 41985 89
all 41986
imp 41987 89
= 2074 1604
imp 41989 89
imp 41988 41990
imp 41991 89
imp 41992 89
all 41993
imp 41994 89
= 7893 17
imp 41996 89
all 41997
imp 41998 89
imp 41999 89
imp 19286 42000
imp 15222 42001
imp 42002 89
imp 41995 42003
imp 42004 89
imp 42005 89
imp 41974 42006
imp 42007 89
imp 42008 89
imp 41973 42009
imp 42010 89
imp 15732 18265
imp 42012 89
imp 42013 89
all 42014
imp 42015 89
imp 18271 15227
imp 15222 42017
imp 42018 89
imp 42016 42019
imp 42020 89
imp 42021 89
imp 16170 42022
imp 42023 89
imp 42024 89
imp 15718 42025
imp 42026 89
= 35009 0
imp 15182 42028
imp 41744 42028
= 184 20448
imp 42031 89
all 42032
imp 42033 89
imp 42034 15199
all 42035
all 42036
+ 1604 398
s 42038
* 42039 5
s 42040
= 422 42041
imp 42042 89
all 42043
imp 42044 89
* 1 42041
+ 42046 127
= 17 42047
imp 42048 89
all 42049
imp 42050 89
imp 42051 89
imp 42045 42052
imp 42053 89
imp 42054 89
imp 42037 42055
imp 42056 89
imp 42057 89
imp 393 42058
imp 42059 89
imp 42060 89
all 42061
imp 42062 89
imp 42063 89
all 42064
imp 42065 89
= 2855 3886
imp 42067 89
imp 42066 42068
imp 42069 89
imp 42070 89
all 42071
imp 42072 89
= 7893 69
imp 42074 89
all 42075
imp 42076 89
imp 42077 89
imp 41753 42078
imp 15222 42079
imp 42080 89
imp 42073 42081
imp 42082 89
imp 42083 89
imp 42030 42084
imp 42085 89
imp 42086 89
imp 42029 42087
imp 42088 89
imp 42027 42089
imp 42011 42090
imp 18271 42091
imp 19286 42092
imp 15278 42093
all 42094
all 42095
= 2074 1739
imp 42097 89
imp 22697 42098
imp 42099 89
imp 42100 89
all 42101
imp 42102 89
= 15323 17
imp 42104 89
all 42105
imp 42106 89
imp 42107 89
imp 18296 42108
imp 15322 42109
imp 42110 89
imp 42103 42111
imp 42112 89
imp 42113 89
imp 27210 42114
imp 42115 89
imp 42116 89
imp 22683 42117
imp 42118 89
imp 15887 19280
imp 42120 89
imp 42121 89
all 42122
imp 42123 89
imp 19286 15328
imp 15322 42125
imp 42126 89
imp 42124 42127
imp 42128 89
imp 42129 89
imp 41549 42130
imp 42131 89
imp 42132 89
imp 15873 42133
imp 42134 89
imp 15282 2813
imp 41772 2813
imp 2822 15299
all 42138
all 42139
imp 42140 2843
imp 42141 89
imp 42142 89
imp 393 42143
imp 42144 89
imp 42145 89
all 42146
imp 42147 89
imp 42148 89
all 42149
imp 42150 89
= 2855 32598
imp 42152 89
imp 42151 42153
imp 42154 89
imp 42155 89
all 42156
imp 42157 89
= 15323 69
imp 42159 89
all 42160
imp 42161 89
imp 42162 89
imp 41781 42163
imp 15322 42164
imp 42165 89
imp 42158 42166
imp 42167 89
imp 42168 89
imp 42137 42169
imp 42170 89
imp 42171 89
imp 42136 42172
imp 42173 89
imp 42135 42174
imp 42119 42175
imp 19286 42176
imp 18296 42177
imp 15974 42178
all 42179
all 42180
all 42181
imp 17741 489
= 2074 2720
imp 42184 89
imp 26585 42185
imp 42186 89
imp 42187 89
all 42188
imp 42189 89
= 16019 17
imp 42191 89
all 42192
imp 42193 89
imp 42194 89
imp 17764 42195
imp 16018 42196
imp 42197 89
imp 42190 42198
imp 42199 89
imp 42200 89
imp 42183 42201
imp 42202 89
imp 42203 89
imp 26571 42204
imp 42205 89
imp 16009 2212
imp 42207 89
imp 42208 89
all 42209
imp 42210 89
imp 42211 17330
imp 42212 89
imp 42213 89
imp 2776 42214
imp 42215 89
imp 42216 89
imp 15979 42217
imp 42218 89
imp 15978 2813
= 27211 0
imp 42221 2813
imp 2822 15995
all 42223
all 42224
imp 42225 2843
imp 42226 89
imp 42227 89
imp 393 42228
imp 42229 89
imp 42230 89
all 42231
imp 42232 89
imp 42233 89
all 42234
imp 42235 89
* 2720 261
= 2855 42237
imp 42238 89
imp 42236 42239
imp 42240 89
imp 42241 89
all 42242
imp 42243 89
imp 42221 89
= 16019 69
imp 42246 89
all 42247
imp 42248 89
imp 42249 89
imp 42245 42250
imp 16018 42251
imp 42252 89
imp 42244 42253
imp 42254 89
imp 42255 89
imp 42222 42256
imp 42257 89
imp 42258 89
imp 42220 42259
imp 42260 89
imp 42219 42261
imp 42206 42262
imp 2177 42263
imp 17764 42264
imp 17364 42265
all 42266
all 42267
all 42268
all 42269
imp 26060 2752
imp 42271 89
imp 42272 89
all 42273
imp 42274 89
= 12814 17
imp 42276 89
all 42277
imp 42278 89
imp 42279 89
imp 2712 42280
imp 17407 42281
imp 42282 89
imp 42275 42283
imp 42284 89
imp 42285 89
imp 2719 42286
imp 42287 89
imp 42288 89
imp 26046 42289
imp 42290 89
imp 26012 2212
imp 42292 89
imp 42293 89
all 42294
imp 42295 89
imp 42296 17415
imp 42297 89
imp 42298 89
imp 2776 42299
imp 42300 89
imp 42301 89
imp 25998 42302
imp 42303 89
imp 17368 2813
imp 2822 17384
all 42306
all 42307
imp 42308 2843
imp 42309 89
imp 42310 89
imp 393 42311
imp 42312 89
imp 42313 89
all 42314
imp 42315 89
imp 42316 89
all 42317
imp 42318 89
imp 42319 2858
imp 42320 89
imp 42321 89
all 42322
imp 42323 89
= 12814 69
imp 42325 89
all 42326
imp 42327 89
imp 42328 89
imp 2864 42329
imp 17407 42330
imp 42331 89
imp 42324 42332
imp 42333 89
imp 42334 89
imp 2817 42335
imp 42336 89
imp 42337 89
imp 42305 42338
imp 42339 89
imp 42304 42340
imp 42291 42341
imp 2177 42342
imp 2712 42343
imp 17450 42344
all 42345
all 42346
all 42347
all 42348
all 42349
spec 2891 491 6063
spec 42350 398 42351
spec 42270 261 42352
spec 42182 127 42353
spec 42096 17 42354
spec 41972 5 42355
spec 41876 1 42356
mp 14484 42357 6063
mp 17031 42358 6063
mp 2712 42359 6063
mp 41821 42360 6063
mp 41652 42361 6063
mp 41713 41808 42362
spec 41674 142 42363
mp 41420 42364 6063
mp 41655 6063 42365
intro 42366
gen 42367
mp 41654 6063 42368
intro 42369
dne 42370
mp 41639 6063 42371
intro 42372
gen 42373
mp 2936 6063 42374
intro 42375
dne 42376
intro 42377
intro 42378
intro 42379
gen 42380
gen 42381
gen 42382
intro 42383
intro 42384
intro 42385
gen 42386
gen 42387
gen 42388
mp 2981 41638 42389
intro 42390
imp 4777 41714
imp 35111 41714
imp 3391 4798
all 42394
all 42395
imp 42396 3412
imp 42397 89
imp 42398 89
imp 393 42399
imp 42400 89
imp 42401 89
all 42402
imp 42403 89
imp 42404 89
all 42405
imp 42406 89
* 1 719
= 42408 4386
imp 42409 89
imp 42407 42410
imp 42411 89
imp 42412 89
all 42413
imp 42414 89
= 14427 719
imp 42416 89
all 42417
imp 42418 89
imp 42419 89
imp 35120 42420
imp 4782 42421
imp 42422 89
imp 42415 42423
imp 42424 89
imp 42425 89
imp 42393 42426
imp 42427 89
imp 42428 89
imp 42392 42429
imp 42430 89
imp 16929 2752
imp 42432 89
imp 42433 89
all 42434
imp 42435 89
imp 2712 35652
imp 4782 42437
imp 42438 89
imp 42436 42439
imp 42440 89
imp 42441 89
imp 2719 42442
imp 42443 89
imp 42444 89
imp 16915 42445
imp 42446 89
imp 14488 41914
imp 41397 41914
imp 39226 14505
all 42450
all 42451
imp 42452 41932
imp 42453 89
imp 42454 89
imp 393 42455
imp 42456 89
imp 42457 89
all 42458
imp 42459 89
imp 42460 89
all 42461
imp 42462 89
* 1 2487
= 42464 3895
imp 42465 89
imp 42463 42466
imp 42467 89
imp 42468 89
all 42469
imp 42470 89
= 14525 2487
imp 42472 89
all 42473
imp 42474 89
imp 42475 89
imp 41406 42476
imp 5142 42477
imp 42478 89
imp 42471 42479
imp 42480 89
imp 42481 89
imp 42449 42482
imp 42483 89
imp 42484 89
imp 42448 42485
imp 42486 89
imp 9252 454
imp 5212 42488
spec 36076 496 36077
spec 42489 51 42490
mp 5142 6063 6063
intro 42492
intro 42493
mp 5152 6063 42494
intro 42495
dne 42496
mp 5142 42491 42497
mp 14488 42498 6063
mp 36070 36071 42499
intro 42500
dne 42501
intro 42502
mp 42448 6063 42503
= 0 4386
= 246 3895
imp 42506 89
all 42507
imp 42508 89
spec 18643 4386 18644
= 246 6186
imp 42511 89
all 42512
imp 42513 89
imp 659 42514
imp 15763 42515
spec 666 491 6063
spec 42516 398 42517
mp 14098 42518 28572
mp 4548 42519 24550
mp 42509 42510 42520
= 1 3895
refl 4386
law 42523
subst 42522 4386 0 6063 42524
mp 42505 42521 42525
intro 42526
mp 41397 42527 6063
intro 42528
dne 42529
intro 42530
mp 42449 6063 42531
= 36155 3398
imp 42533 89
all 42534
imp 42535 89
+ 3403 2487
= 17 42537
imp 42538 89
all 42539
imp 42540 89
imp 42541 89
imp 42536 42542
imp 42543 89
imp 42544 89
imp 42396 42545
imp 42546 89
imp 42547 89
imp 393 42548
imp 42549 89
imp 42550 89
all 42551
imp 42552 89
imp 42553 89
all 42554
imp 42555 89
* 59 719
= 42557 4386
imp 42558 89
imp 42556 42559
imp 42560 89
spec 42469 59 6063
= 1501 39231
imp 42563 89
all 42564
imp 42565 89
+ 39236 1499
= 17 42567
imp 42568 89
all 42569
imp 42570 89
imp 42571 89
imp 42566 42572
imp 42573 89
imp 42574 89
imp 42452 42575
imp 42576 89
imp 42577 89
imp 393 42578
imp 42579 89
imp 42580 89
all 42581
imp 42582 89
imp 42583 89
all 42584
imp 42585 89
imp 16965 42586
imp 36224 5176
all 42588
all 42589
= 9266 36231
imp 42591 89
all 42592
imp 42593 89
+ 36236 9219
= 17 42595
imp 42596 89
all 42597
imp 42598 89
imp 42599 89
imp 42594 42600
imp 42601 89
imp 42602 89
imp 42590 42603
imp 42604 89
imp 42605 89
imp 393 42606
imp 42607 89
imp 42608 89
all 42609
imp 42610 89
imp 42611 89
all 42612
imp 42613 89
imp 15777 42614
all 42615
imp 27420 1814
imp 42617 89
imp 42618 89
imp 393 42619
imp 42620 89
imp 42621 89
all 42622
imp 42623 89
imp 42624 89
all 42625
imp 42626 89
imp 28009 15199
all 42628
all 42629
= 1501 28019
imp 42631 89
all 42632
imp 42633 89
+ 28024 1499
= 17 42635
imp 42636 89
all 42637
imp 42638 89
imp 42639 89
imp 42634 42640
imp 42641 89
imp 42642 89
imp 42630 42643
imp 42644 89
imp 42645 89
imp 393 42646
imp 42647 89
imp 42648 89
all 42649
imp 42650 89
imp 42651 89
all 42652
imp 42653 89
imp 15932 42654
all 42655
all 42656
imp 31942 42657
spec 28147 261 28148
spec 42658 5 42659
mp 42627 42660 6063
spec 42616 142 42661
spec 42587 1 42662
mp 16929 42663 6063
mp 42556 6063 42664
* 69 2487
= 42666 1
* 1127 2074
* 2610 1127
= 42669 1
* 491 2074
* 496 1127
= 42672 14427
refl 42671
law 42674
subst 42673 2074 398 6063 42675
= 42669 36296
refl 42668
law 42678
subst 42677 1127 491 6063 42679
subst 42670 42671 4386 42676 42680
* 1 39761
= 1 42669
* 1 2615
* 5 42684
* 5 35351
* 17 42686
= 42687 1
* 64 2615
spec 36301 2615 36302
* 59 2615
* 69 35351
* 1 35351
= 42692 42693
refl 42691
law 42695
subst 42694 59 64 36309 42696
= 1 42692
spec 84 2615 36319
subst 42698 42691 42685 42699 42696
subst 42688 42691 42689 42697 42700
subst 42688 42689 42682 42690 42701
* 127 2074
* 5 42703
* 142 1127
* 17 42705
= 42706 70
= 42705 1
* 5 2487
= 42709 59
refl 42408
law 42711
subst 42710 719 2615 36639 42712
* 1295 17
spec 12087 17 12088
* 555 17
* 2394 127
= 42717 1295
spec 36637 1 36638
refl 42716
law 42720
subst 42718 555 1295 42719 42721
= 1 42717
* 2362 1
* 261 59
= 42724 42725
all 42726
spec 86 127 6063
spec 42727 1 42728
spec 13423 17 42729
subst 42723 42716 42703 42730 42721
subst 42708 42716 42714 42722 42731
subst 42708 42714 42408 42715 42732
subst 42708 42408 42684 42713 42733
refl 42704
law 42735
subst 42707 42703 42684 42734 42736
* 2610 1
* 17 1952
= 42738 42739
spec 36317 127 36318
spec 42740 2074 42741
subst 42670 42704 42685 42737 42742
subst 42670 42685 42682 42702 42743
subst 42683 42668 42682 42744 42679
* 64 719
* 1408 2487
= 42747 36299
refl 42746
law 42749
subst 42748 719 2615 36639 42750
= 42666 42464
refl 42557
law 42753
subst 42752 59 64 36309 42754
subst 42667 42746 42689 42751 42755
subst 42667 42689 42682 42690 42756
subst 42667 42682 42668 42745 42757
subst 42667 42668 4386 42681 42758
mp 42558 42665 42759
intro 42760
mp 42561 42562 42761
intro 42762
mp 42471 6063 42763
= 14525 142
imp 42765 89
all 42766
imp 42767 89
imp 42768 89
= 5213 261
imp 42770 89
all 42771
imp 42772 89
imp 42773 89
= 5213 2362
imp 42775 89
all 42776
imp 42777 89
imp 42778 89
imp 5218 42779
imp 42774 42780
imp 15178 42781
imp 15227 42078
imp 42000 42783
imp 15278 42784
all 42785
spec 2694 496 6063
spec 42786 127 42787
spec 42782 17 42788
mp 5153 42789 6063
= 4037 496
imp 42791 89
imp 31942 42792
imp 42793 89
imp 42794 89
all 42795
imp 42796 89
imp 18098 42769
imp 5142 42798
imp 42799 89
imp 42797 42800
imp 42801 89
imp 42802 89
imp 27064 42803
imp 42804 89
imp 42805 89
imp 31928 42806
imp 42807 89
imp 32021 18265
imp 42809 89
imp 42810 89
all 42811
imp 42812 89
imp 42813 39025
imp 42814 89
imp 42815 89
imp 27108 42816
imp 42817 89
imp 42818 89
imp 32007 42819
imp 42820 89
imp 42821 39024
imp 15213 19280
imp 42823 89
imp 42824 89
all 42825
imp 42826 89
imp 42827 41557
imp 42828 89
imp 42829 89
imp 19278 42830
imp 42831 89
imp 42832 89
imp 15183 42833
imp 42834 89
imp 42835 41556
all 42836
imp 15339 15330
all 42838
all 42839
spec 2114 496 6063
spec 42840 491 42841
spec 42837 261 42842
spec 42822 127 42843
mp 42808 42844 6063
mp 5142 42845 42497
mp 18098 42846 6063
mp 42769 42790 42847
imp 16965 37910
imp 42849 89
imp 42850 89
all 42851
imp 42852 89
imp 17031 35702
imp 5142 42854
imp 42855 89
imp 42853 42856
imp 42857 89
imp 42858 89
imp 27007 42859
imp 42860 89
imp 42861 89
imp 16951 42862
imp 42863 89
imp 5203 18092
imp 42865 89
imp 42866 89
all 42867
imp 42868 89
imp 42869 41507
imp 42870 89
imp 42871 89
imp 27064 42872
imp 42873 89
imp 42874 89
imp 5159 42875
imp 42876 89
imp 42877 41506
imp 15213 18265
imp 42879 89
imp 42880 89
all 42881
imp 42882 89
imp 42883 42019
imp 42884 89
imp 42885 89
imp 18249 42886
imp 42887 89
imp 42888 89
imp 15183 42889
imp 42890 89
imp 42891 42018
all 42892
spec 42840 398 42841
spec 42893 142 42894
spec 42878 17 42895
mp 42864 42896 6063
mp 5142 42897 42497
mp 17031 42898 6063
mp 35702 42848 42899
intro 42900
intro 42901
mp 42478 42764 42902
intro 42903
mp 42481 42532 42904
intro 42905
mp 42484 42504 42906
intro 42907
intro 42908
mp 2751 6063 6063
intro 42910
intro 42911
mp 42432 6063 42912
intro 42913
dne 42914
mp 2751 42909 42915
intro 42916
mp 16929 6063 6063
intro 42918
intro 42919
mp 42432 6063 42920
intro 42921
dne 42922
mp 16929 42917 42923
intro 42924
mp 42433 42925 6063
mp 42487 6063 42926
intro 42927
gen 42928
mp 42435 6063 42929
intro 42930
dne 42931
intro 42932
mp 42438 6063 6063
intro 42934
intro 42935
mp 42440 6063 42936
intro 42937
dne 42938
mp 42438 42933 42939
intro 42940
mp 42436 6063 6063
intro 42942
intro 42943
mp 42440 6063 42944
intro 42945
dne 42946
mp 42436 42941 42947
intro 42948
mp 42441 6063 6063
intro 42950
intro 42951
mp 42443 6063 42952
intro 42953
dne 42954
mp 42441 42949 42955
intro 42956
mp 2719 6063 6063
intro 42958
intro 42959
mp 42443 6063 42960
intro 42961
dne 42962
mp 2719 42957 42963
intro 42964
mp 42444 6063 6063
intro 42966
intro 42967
mp 42446 6063 42968
intro 42969
dne 42970
mp 42444 42965 42971
intro 42972
mp 16915 6063 6063
intro 42974
intro 42975
mp 42446 6063 42976
intro 42977
dne 42978
mp 16915 42973 42979
intro 42980
mp 42447 42981 6063
intro 42982
mp 2753 6063 42912
intro 42984
dne 42985
mp 2751 42983 42986
intro 42987
mp 2750 6063 6063
intro 42989
intro 42990
mp 2753 6063 42991
intro 42992
dne 42993
mp 2750 42988 42994
intro 42995
mp 2754 42996 6063
mp 42431 6063 42997
intro 42998
gen 42999
mp 2756 6063 43000
intro 43001
dne 43002
intro 43003
mp 2765 6063 6063
intro 43005
intro 43006
mp 2767 6063 43007
intro 43008
dne 43009
mp 2765 43004 43010
intro 43011
mp 2757 6063 6063
intro 43013
intro 43014
mp 2767 6063 43015
intro 43016
dne 43017
mp 2757 43012 43018
intro 43019
mp 2768 6063 6063
intro 43021
intro 43022
mp 2770 6063 43023
intro 43024
dne 43025
mp 2768 43020 43026
intro 43027
mp 2770 6063 42960
intro 43029
dne 43030
mp 2719 43028 43031
intro 43032
mp 2771 6063 6063
intro 43034
intro 43035
mp 2773 6063 43036
intro 43037
dne 43038
mp 2771 43033 43039
intro 43040
mp 2718 6063 6063
intro 43042
intro 43043
mp 2773 6063 43044
intro 43045
dne 43046
mp 2718 43041 43047
intro 43048
mp 2774 43049 6063
intro 43050
intro 43051
intro 43052
intro 43053
intro 43054
gen 43055
gen 43056
gen 43057
gen 43058
gen 43059
gen 43060
gen 43061
mp 2892 42391 43062
intro 43063
imp 675 559
imp 559 675
imp 43066 89
imp 43065 43067
imp 844 2654
all 43069
imp 738 447
imp 458 43071
all 43072
= 59 161
imp 43074 89
all 43075
imp 43076 89
imp 43077 458
imp 458 43077
imp 43079 89
imp 43078 43080
imp 43081 89
imp 43073 43082
all 43083
spec 2680 5 6063
spec 43084 1 43085
spec 2678 17 43086
mp 3592 6063 6063
intro 43088
intro 43089
mp 3594 6063 43090
intro 43091
dne 43092
spec 3591 1 43093
mp 844 43094 6063
mp 459 43095 6063
subst 844 1 127 43096 6063
mp 2420 6063 43097
intro 43098
dne 43099
intro 43100
intro 43101
gen 43102
mp 43070 43087 43103
mp 43065 6063 6063
intro 43105
intro 43106
mp 43068 43104 43107
intro 43108
dne 43109
mp 675 43110 6063
mp 559 6063 43111
intro 43112
intro 43113
intro 43114
intro 43115
gen 43116
gen 43117
gen 43118
mp 2695 43064 43119
intro 43120
imp 2619 458
imp 458 2619
imp 43123 89
imp 43122 43124
= 59 35351
imp 43126 89
all 43127
imp 43128 89
imp 43129 475
imp 475 43129
imp 43131 89
imp 43130 43132
imp 43133 89
imp 43073 43134
imp 43077 844
imp 844 43077
imp 43137 89
imp 43136 43138
imp 43139 89
imp 2656 43140
all 43141
spec 2668 5 6063
spec 43142 17 43143
spec 43135 1 43144
mp 2672 43145 6063
mp 43122 6063 6063
intro 43147
intro 43148
mp 43125 43146 43149
intro 43150
dne 43151
subst 1442 69 1408 31162 6063
mp 2619 43152 43153
intro 43154
mp 2673 6063 43155
= 1 719
subst 43157 69 1408 31162 37735
= 70 163
imp 43159 89
all 43160
imp 43161 89
imp 37767 43162
spec 678 1 6063
spec 677 5 43164
spec 43163 17 43165
mp 458 43166 6063
subst 1442 1408 69 43158 43167
intro 43168
mp 2674 43156 43169
intro 43170
intro 43171
gen 43172
gen 43173
gen 43174
mp 2681 43121 43175
intro 43176
= 59 163
imp 43178 89
all 43179
imp 43180 89
imp 475 2641
imp 458 43182
all 43183
imp 43184 89
imp 2637 43185
imp 43186 89
imp 43187 89
imp 97 43188
imp 43189 89
= 55 127
imp 43191 89
all 43192
imp 43193 89
imp 844 2641
imp 475 43195
all 43196
imp 43197 89
imp 43194 43198
imp 43199 89
imp 43200 89
imp 2637 43201
imp 43202 89
= 59 2487
imp 43204 89
all 43205
imp 43206 89
= 59 16553
imp 43208 89
all 43209
imp 43210 89
imp 43207 43211
imp 43077 43212
imp 43203 43213
= 55 142
imp 43215 89
all 43216
imp 43217 89
imp 738 2641
imp 844 43219
all 43220
imp 43221 89
imp 43218 43222
imp 43223 89
imp 43224 89
imp 43194 43225
imp 43226 89
= 59 13480
imp 43228 89
all 43229
imp 43230 89
imp 2614 43231
imp 2619 43232
imp 43227 43233
all 43234
imp 2595 844
imp 738 43236
all 43237
imp 43238 89
imp 2587 43239
imp 43240 89
imp 43241 89
imp 2591 43242
imp 43243 89
imp 2609 2619
imp 2614 43245
imp 43244 43246
all 43247
all 43248
spec 2626 1 6063
spec 2625 5 43250
spec 43249 51 43251
spec 43235 17 43252
spec 43214 1 43253
spec 2652 1 6063
spec 2651 5 43255
mp 2656 43256 6063
mp 43190 43254 43257
= 2074 70
spec 43179 17 6063
= 1 163
spec 31160 1 31161
refl 70
law 43263
subst 43261 70 2074 43262 43264
mp 43259 43260 43265
intro 43266
mp 43181 43258 43267
mp 2660 43268 6063
subst 1442 13480 17 13485 43269
intro 43270
mp 2661 6063 43271
= 70 142
imp 43273 89
all 43274
imp 43275 89
= 70 2394
imp 43277 89
all 43278
imp 43279 89
imp 43276 43280
spec 677 17 43164
spec 43281 5 43282
mp 475 43283 6063
intro 43284
mp 2662 43272 43285
intro 43286
intro 43287
gen 43288
gen 43289
gen 43290
mp 2669 43177 43291
intro 43292
spec 97 5 6063
mp 2637 6063 43294
mp 97 6063 26872
spec 2629 1 6063
spec 2628 51 43297
spec 43069 1 6063
mp 475 43299 6063
mp 458 43300 6063
mp 447 43298 43301
intro 43302
intro 43303
gen 43304
mp 2644 43296 43305
intro 43306
mp 2647 43295 43307
intro 43308
intro 43309
gen 43310
gen 43311
mp 2653 43293 43312
intro 43313
spec 92 5 6063
subst 559 5 1 6063 43315
intro 43316
gen 43317
gen 43318
mp 2630 43314 43319
intro 43320
= 59 11580
imp 43322 89
all 43323
imp 43324 89
= 59 1066
imp 43326 89
all 43327
imp 43328 89
= 59 35152
imp 43330 89
all 43331
imp 43332 89
= 59 4132
imp 43334 89
all 43335
imp 43336 89
imp 43337 458
imp 43333 43338
all 43339
imp 43340 89
imp 43329 43341
imp 43342 89
imp 43343 89
imp 43325 43344
imp 43345 89
imp 43346 89
all 43347
* 261 496
= 59 43349
imp 43350 89
all 43351
imp 43352 89
imp 43353 2314
all 43354
imp 43355 89
imp 458 43356
imp 43357 89
imp 43358 89
imp 43333 43359
imp 43360 89
imp 43361 89
all 43362
imp 43363 89
spec 2578 1168 6063
spec 43364 1127 43365
= 70 35351
imp 43367 89
all 43368
imp 43369 89
= 555 1066
imp 43371 89
all 43372
imp 43373 89
= 555 11580
imp 43375 89
all 43376
imp 43377 89
mp 43343 6063 6063
intro 43379
intro 43380
mp 43345 6063 43381
intro 43382
dne 43383
mp 43340 6063 6063
intro 43385
intro 43386
mp 43342 43384 43387
intro 43388
dne 43389
spec 43339 17 43390
= 2605 2605
spec 43376 261 6063
refl 2605
law 43394
mp 43392 43393 43395
intro 43396
mp 43378 43391 43397
= 2610 2610
spec 43372 142 6063
refl 2610
law 43401
mp 43399 43400 43402
intro 43403
mp 43374 43398 43404
* 142 261
= 555 43406
imp 43407 89
all 43408
imp 43409 89
= 70 43406
imp 43411 89
all 43412
imp 43413 89
imp 559 1956
imp 2420 43415
imp 1442 2017
imp 2085 43417
all 43418
spec 1985 17 6063
spec 43419 5 43420
spec 43416 35351 43421
= 555 4132
imp 43423 89
all 43424
imp 43425 89
= 555 35152
imp 43427 89
all 43428
imp 43429 89
= 59 35392
imp 43431 89
all 43432
imp 43433 89
imp 43434 475
imp 43353 43435
= 70 4132
imp 43437 89
all 43438
imp 43439 89
all 43436
imp 43441 89
imp 43440 43442
= 70 35152
imp 43444 89
all 43445
imp 43446 89
imp 43443 89
imp 43448 89
imp 43447 43449
mp 43448 6063 6063
intro 43451
intro 43452
mp 43450 6063 43453
intro 43454
dne 43455
mp 43441 6063 6063
intro 43457
intro 43458
mp 43443 43456 43459
intro 43460
dne 43461
spec 43436 17 43462
mp 43430 43463 6063
mp 43426 43464 6063
mp 671 43422 43465
= 59 37520
imp 43467 89
all 43468
imp 43469 89
* 9256 1
= 43471 2362
imp 43472 89
all 43473
imp 43474 89
imp 1442 43475
* 12905 1
= 43477 14807
imp 43478 89
all 43479
imp 43480 89
imp 1442 43481
all 43482
spec 2582 127 6063
spec 43483 1 43484
spec 43476 142 43485
imp 2985 2595
imp 2703 43487
= 2013 398
imp 43489 89
all 43490
imp 43491 89
all 43488
imp 43493 89
imp 43492 43494
= 2013 491
imp 43496 89
all 43497
imp 43498 89
imp 43495 89
imp 43500 89
imp 43499 43501
mp 43500 6063 6063
intro 43503
intro 43504
mp 43502 6063 43505
intro 43506
dne 43507
mp 43493 6063 6063
intro 43509
intro 43510
mp 43495 43508 43511
intro 43512
dne 43513
spec 43488 1 43514
= 13421 35152
imp 43516 89
all 43517
imp 43518 89
imp 43475 1442
imp 2177 43520
imp 43481 1442
imp 2712 43522
all 43523
spec 1995 127 6063
spec 43524 1 43525
spec 43521 398 43526
mp 554 43527 6063
= 1 2394
subst 43529 555 5 6063 12668
mp 43447 6063 6063
intro 43531
intro 43532
mp 43450 6063 43533
intro 43534
dne 43535
subst 43353 5 555 43530 43536
mp 43519 43528 43537
mp 2985 43515 43538
= 13421 4132
imp 43540 89
all 43541
imp 43542 89
spec 43521 261 43526
mp 554 43544 6063
mp 43440 6063 6063
intro 43546
intro 43547
mp 43443 43456 43548
intro 43549
dne 43550
subst 43434 5 555 43530 43551
mp 43543 43545 43552
mp 2595 43539 43553
mp 738 43486 43554
subst 43470 555 5 6063 43555
mp 43414 43466 43556
mp 43410 6063 43557
intro 43558
gen 43559
mp 558 43405 43560
intro 43561
dne 43562
mp 43370 6063 43563
intro 43564
gen 43565
mp 43348 43366 43566
intro 43567
dne 43568
mp 2619 6063 43569
intro 43570
= 1 2615
= 1295 0
spec 49 17 6063
subst 43573 0 5 26896 43574
refl 1408
law 43576
subst 43572 1408 0 43575 43577
spec 102 1 6063
subst 1442 0 1408 43578 43579
mp 2619 6063 43580
intro 43581
mp 2893 43571 43582
intro 43583
dne 43584
intro 43585
intro 43586
intro 43587
gen 43588
gen 43589
gen 43590
gen 43591
gen 43592
mp 2627 43321 43593
intro 43594
* 2487 1
= 43596 161
imp 43597 89
all 43598
imp 43599 89
spec 43598 1 6063
* 2487 5
= 43602 1
* 142 163
= 43604 1952
refl 39787
law 43606
subst 43605 70 5 6063 43607
= 1 43604
= 43604 1
subst 43605 70 2074 43262 43607
subst 43610 42703 42684 42734 43611
subst 43609 39787 42684 43612 43607
* 35351 5
= 43614 1
* 17 1295
* 127 1168
= 43617 1
* 2074 127
* 1127 1
* 5 555
= 43620 43621
spec 85 17 10677
spec 43622 127 43623
* 70 127
* 163 142
= 43626 4037
refl 43625
law 43628
subst 43627 70 2074 43262 43629
= 1 43626
spec 13424 1 13425
spec 36316 127 43632
subst 43631 43625 43616 43633 43629
subst 43618 43625 43619 43630 43634
subst 43618 43619 42684 43624 43635
* 127 2394
= 43637 555
refl 39765
law 43639
subst 43638 555 1295 42719 43640
spec 39803 1 39804
subst 43615 39765 43616 43641 43642
subst 43615 43616 42684 43636 43643
= 43602 64
refl 1987
law 43646
subst 43645 719 2615 36639 43647
subst 43603 39764 42684 43644 43648
subst 43603 42684 39787 43613 43649
subst 43603 39787 163 43608 43650
mp 1988 43601 43651
intro 43652
mp 43600 6063 43653
intro 43654
gen 43655
mp 1441 6063 43656
intro 43657
dne 43658
intro 43659
gen 43660
gen 43661
gen 43662
mp 2583 43595 43663
intro 43664
imp 738 2314
all 43666
imp 43667 89
imp 458 43668
imp 43669 89
imp 43670 89
imp 844 43671
imp 43672 89
imp 43673 89
all 43674
imp 43675 89
imp 16576 43676
imp 26959 2573
all 43678
spec 2576 5 6063
spec 43679 5 43680
spec 43677 1 43681
mp 6181 43682 6626
gen 43683
gen 43684
mp 2579 43665 43685
intro 43686
= 25 282
imp 43688 89
all 43689
imp 43690 89
imp 43691 2573
all 43692
all 43693
imp 2576 43694
all 43695
= 25 0
imp 43697 89
all 43698
imp 43699 89
imp 43700 2573
all 43701
all 43702
ind 2576
imp 475 2253
all 43705
imp 43706 89
imp 92 43707
imp 43708 89
imp 43709 89
imp 458 43710
imp 43711 89
spec 2571 1 6063
= 70 17
imp 43714 89
all 43715
imp 43716 89
imp 475 475
imp 458 43718
all 43719
imp 43720 89
imp 43717 43721
imp 43722 89
imp 43723 89
imp 1442 43724
imp 43725 89
spec 1684 5 6063
mp 43700 43727 6063
subst 476 5 0 43728 17110
spec 2261 1 6063
subst 43726 0 5 43729 43730
mp 43712 43713 43731
intro 43732
intro 43733
gen 43734
gen 43735
mp 43703 43704 43736
imp 1209 460
= 2279 17
imp 43739 89
all 43740
imp 43741 89
imp 43742 89
imp 785 43743
imp 43744 89
imp 840 43745
imp 43746 89
imp 43738 43747
imp 43748 89
imp 43749 89
all 43750
spec 2312 1 6063
spec 2311 5 43752
imp 2564 89
all 43754
imp 43755 89
imp 2446 89
all 43757
imp 16409 2573
imp 4884 2573
all 43760
spec 43761 1 6063
spec 43759 17 43762
= 7 259
imp 43764 89
all 43765
imp 43766 89
spec 680 127 16102
= 128 259
imp 43769 89
all 43770
imp 43771 89
spec 37700 282 37701
mp 43746 6063 6063
intro 43774
intro 43775
mp 43748 6063 43776
intro 43777
dne 43778
mp 840 43779 29032
mp 43744 43780 31302
intro 43781
dne 43782
mp 785 43773 43783
mp 43772 43784 6063
mp 43767 43768 43785
mp 734 43763 43786
imp 2595 2430
all 43788
imp 43789 89
imp 844 43790
imp 43791 89
imp 43792 89
imp 738 43793
imp 43794 89
imp 43795 89
all 43796
imp 43797 89
spec 43796 1 6063
= 17 127
imp 2134 43800
+ 2013 127
= 43802 142
imp 43803 89
all 43804
imp 43805 89
imp 43806 89
imp 2486 43807
imp 43808 89
imp 1583 43809
imp 43810 89
imp 43801 43811
imp 43812 89
imp 2595 458
imp 844 43814
all 43815
imp 43816 89
imp 738 43817
imp 43818 89
imp 43819 89
imp 475 43820
imp 43821 89
imp 43822 43795
imp 43813 43823
= 5 142
imp 2711 43825
+ 2178 17
= 43827 261
imp 43828 89
all 43829
imp 43830 89
imp 43831 89
imp 953 43832
imp 43833 89
imp 4905 43834
imp 43835 89
imp 43826 43836
imp 43837 89
imp 2985 458
imp 475 43839
all 43840
imp 43841 89
imp 2595 43842
imp 43843 89
imp 43844 89
imp 458 43845
imp 43846 89
imp 2985 43814
all 43848
imp 43849 89
imp 738 43850
imp 43851 89
imp 43852 89
imp 2595 43853
imp 43854 89
imp 43847 43855
imp 43838 43856
all 43857
imp 4555 2539
= 32285 127
imp 43860 89
all 43861
imp 43862 89
imp 43863 89
imp 495 43864
imp 43865 89
imp 4548 43866
imp 43867 89
imp 43859 43868
imp 43869 89
imp 2703 458
imp 475 43871
all 43872
imp 43873 89
imp 2985 43874
imp 43875 89
imp 43876 89
imp 458 43877
imp 43878 89
imp 2703 2323
all 43880
imp 43881 89
imp 475 43882
imp 43883 89
imp 43884 89
imp 2985 43885
imp 43886 89
imp 43879 43887
imp 43870 43888
all 43889
all 43890
spec 2569 127 6063
spec 43891 17 43892
spec 43858 5 43893
spec 43824 1 43894
mp 2556 43895 6063
mp 2446 43896 6063
mp 2564 43799 43897
intro 43898
mp 43798 6063 43899
intro 43900
gen 43901
mp 43758 43787 43902
intro 43903
dne 43904
mp 43756 6063 43905
intro 43906
gen 43907
mp 43751 43753 43908
intro 43909
dne 43910
mp 2573 6063 43911
intro 43912
subst 43726 0 5 26896 43730
mp 43712 43713 43914
intro 43915
mp 2573 6063 43916
intro 43917
mp 2893 43913 43918
intro 43919
dne 43920
intro 43921
gen 43922
gen 43923
intro 43924
gen 43925
mp 43696 43737 43926
mp 2577 43687 43927
intro 43928
imp 738 43814
all 43930
imp 43931 89
imp 738 43932
imp 43933 89
imp 43934 89
imp 844 43935
imp 43936 89
imp 43937 43795
imp 2595 2314
all 43939
imp 43940 89
imp 458 43941
imp 43942 89
imp 43943 89
imp 738 43944
imp 43945 89
imp 475 43814
all 43947
imp 43948 89
imp 738 43949
imp 43950 89
imp 43951 89
imp 458 43952
imp 43953 89
imp 43946 43954
all 43955
spec 2334 17 6063
spec 43956 127 43957
spec 43938 1 43958
+ 142 2013
= 2372 43960
imp 43961 89
all 43962
imp 43963 89
imp 43964 89
all 43965
imp 43966 89
+ 142 14807
+ 261 2178
= 43968 43969
imp 43970 89
all 43971
imp 43972 89
imp 43973 89
all 43974
imp 43975 89
imp 43822 43937
imp 43976 43977
+ 261 4589
+ 127 2758
= 43979 43980
imp 43981 89
all 43982
imp 43983 89
imp 43984 89
all 43985
imp 43986 89
imp 738 43839
all 43988
imp 43989 89
imp 2595 43990
imp 43991 89
imp 43992 89
imp 844 43993
imp 43994 89
imp 43995 43847
imp 43987 43996
all 43997
+ 142 6737
+ 127 14427
= 43999 44000
imp 44001 89
all 44002
imp 44003 89
imp 44004 89
all 44005
imp 44006 89
imp 844 43871
all 44008
imp 44009 89
imp 2985 44010
imp 44011 89
imp 44012 89
imp 475 44013
imp 44014 89
imp 44015 43879
imp 44007 44016
all 44017
all 44018
spec 2451 127 6063
spec 44019 5 44020
spec 43998 17 44021
spec 43978 1 44022
imp 2134 2277
= 31478 142
imp 44025 89
all 44026
imp 44027 89
imp 44028 89
imp 2496 44029
imp 44030 89
imp 1583 44031
imp 44032 89
imp 44024 44033
imp 44034 89
+ 17 14807
= 44036 43969
imp 44037 89
all 44038
imp 44039 89
imp 44040 89
all 44041
imp 44042 89
imp 44035 44043
+ 398 555
= 2350 44045
imp 44046 89
all 44047
imp 44048 89
imp 44049 89
all 44050
imp 44051 89
imp 31433 44052
all 44053
spec 2537 17 6063
spec 44054 127 44055
spec 44044 5 44056
mp 2556 44057 6063
mp 43967 44023 44058
mp 2446 44059 6063
mp 2438 43959 44060
intro 44061
intro 44062
gen 44063
gen 44064
gen 44065
gen 44066
mp 2570 43929 44067
intro 44068
imp 4712 89
all 44070
= 2263 261
imp 44072 89
imp 785 44073
imp 44074 89
imp 44075 89
all 44076
imp 44077 89
imp 655 44078
imp 44079 89
imp 1153 44080
imp 44081 89
imp 44082 89
all 44083
imp 44084 89
spec 2481 17 6063
spec 44085 5 44086
+ 261 1952
= 2395 44088
imp 44089 89
all 44090
imp 44091 89
imp 44092 89
all 44093
imp 44094 89
spec 44093 1 6063
+ 5 70
+ 127 28912
= 44097 44098
spec 2529 0 6063
= 2350 1
+ 163 17
= 44102 1
* 127 0
+ 142 44104
= 1 44105
= 44105 1
= 44105 143
refl 44098
law 44109
subst 44108 28912 0 32586 44110
subst 44107 30210 127 30216 44111
subst 44106 44098 127 44112 44110
= 5 127
imp 1209 44114
+ 555 17
= 44116 142
imp 44117 89
all 44118
imp 44119 89
imp 44120 89
imp 1009 44121
imp 44122 89
imp 840 44123
imp 44124 89
imp 44115 44125
imp 44126 89
imp 29043 89
imp 31463 4530
imp 44128 44129
spec 31492 1 31521
spec 44130 5 44131
mp 4712 44132 6063
mp 44127 44133 6063
subst 44103 127 44098 44113 44134
+ 2074 5
= 1 44102
= 44102 42
refl 2297
law 44139
subst 44138 70 2074 43262 44140
subst 44137 2297 44136 44141 44140
+ 5 2074
spec 26974 2074 26975
= 2350 25
refl 44097
law 44146
subst 44145 70 2074 43262 44147
subst 44101 44143 44136 44144 44148
subst 44101 44136 2297 44142 44149
subst 44101 2297 44098 44135 44150
mp 44099 44100 44151
intro 44152
mp 2531 44096 44153
intro 44154
mp 44095 6063 44155
intro 44156
gen 44157
mp 44071 44087 44158
intro 44159
dne 44160
intro 44161
gen 44162
gen 44163
gen 44164
mp 2538 44069 44165
intro 44166
imp 31463 2461
imp 31450 44168
imp 730 44169
imp 31489 2501
imp 31476 44171
imp 1583 44172
all 44173
imp 31515 30457
imp 31503 44175
imp 840 44176
all 44177
all 44178
spec 2519 127 6063
spec 44179 17 44180
spec 44174 5 44181
spec 44170 1 44182
mp 840 44183 29032
mp 2468 44184 6063
mp 2290 44185 6063
mp 2266 44186 31294
intro 44187
dne 44188
mp 2264 6063 44189
intro 44190
mp 2278 6063 6063
intro 44192
intro 44193
mp 2289 6063 44194
intro 44195
dne 44196
mp 1209 44197 6063
spec 3 1 6063
= 719 1
spec 49 5 6063
= 719 2074
subst 44202 17 0 6063 37735
subst 44200 26934 0 44201 44203
subst 31171 69 0 44204 31173
subst 31156 2 1 44199 44205
subst 31156 1 127 44198 44206
mp 2264 6063 44207
intro 44208
mp 1951 44191 44209
intro 44210
dne 44211
intro 44212
intro 44213
gen 44214
gen 44215
gen 44216
gen 44217
mp 2526 44167 44218
intro 44219
mp 840 29020 6063
= 805 142
imp 44222 89
imp 2544 44223
imp 44224 89
= 2545 261
imp 44226 89
all 44227
imp 44228 89
imp 44229 89
imp 2544 44230
imp 44231 89
imp 2486 44227
imp 44233 89
= 4761 398
imp 44235 89
imp 4760 44236
imp 44237 89
imp 2539 89
imp 7934 44239
+ 2362 1
= 44241 398
imp 44242 89
imp 4760 44243
imp 44244 89
imp 37904 2503
imp 44246 89
imp 44245 44247
imp 29079 44248
spec 29108 1 29164
spec 44249 17 44250
mp 29070 44251 6063
mp 44234 44252 6063
mp 2539 6063 6063
intro 44254
intro 44255
mp 44240 44253 44256
intro 44257
dne 44258
subst 44238 5 17 44259 6063
intro 44260
mp 2486 6063 6063
mp 44226 44262 6063
intro 44263
mp 44234 44261 44264
mp 2492 6063 44265
intro 44266
gen 44267
mp 44228 6063 44268
intro 44269
dne 44270
intro 44271
mp 44229 6063 6063
intro 44273
intro 44274
mp 44231 6063 44275
intro 44276
dne 44277
mp 44229 44272 44278
intro 44279
mp 2544 6063 6063
intro 44281
intro 44282
mp 44231 6063 44283
intro 44284
dne 44285
mp 2544 44280 44286
intro 44287
imp 489 43825
imp 730 44232
imp 44290 89
imp 44289 44291
mp 44290 6063 6063
intro 44293
intro 44294
mp 44292 6063 44295
intro 44296
dne 44297
mp 730 44298 6063
mp 44232 44288 44299
intro 44300
mp 2458 44301 29205
intro 44302
mp 2456 44303 29213
intro 44304
mp 2461 44305 6063
mp 44225 6063 44306
intro 44307
gen 44308
mp 2463 44221 44309
intro 44310
dne 44311
intro 44312
intro 44313
intro 44314
gen 44315
gen 44316
gen 44317
gen 44318
mp 2520 44220 44319
intro 44320
imp 4632 659
imp 40704 44322
spec 14126 183 14127
spec 44323 142 44324
spec 24607 17 24608
mp 29026 44326 28680
mp 16572 44325 44327
intro 44262
intro 44329
mp 2491 6063 44330
intro 44331
dne 44332
mp 2486 44328 44333
mp 1583 33724 44334
imp 2234 89
imp 12819 44336
imp 44337 89
= 260 6
imp 44339 89
all 44340
imp 44341 89
* 208 142
+ 44343 127
= 44344 398
imp 44345 89
imp 44342 44346
imp 44347 89
* 208 17
+ 44349 5
= 44350 398
imp 44351 89
imp 188 44352
imp 44353 89
imp 4947 7378
imp 6126 44355
spec 229 142 6063
spec 44356 17 44357
= 422 183
imp 44359 89
all 44360
imp 44361 89
* 6 127
+ 44363 17
= 44364 491
+ 58 142
= 44366 491
imp 44367 734
imp 44365 44368
imp 44362 44369
= 260 282
imp 44371 89
all 44372
imp 44373 89
+ 1744 127
= 44375 496
+ 3058 261
= 44377 496
imp 44378 219
imp 44376 44379
imp 44374 44380
all 44381
= 1652 259
imp 44383 89
all 44384
imp 44385 89
+ 7595 142
= 44387 992
= 288 992
imp 44389 219
imp 44388 44390
imp 44386 44391
all 44392
all 44393
= 268 1604
= 271 1604
imp 44396 219
imp 44395 44397
imp 266 44398
all 44399
all 44400
all 44401
= 268 1739
= 271 1739
imp 44404 219
imp 44403 44405
imp 266 44406
all 44407
all 44408
all 44409
all 44410
spec 280 398 6063
spec 44411 1 44412
spec 44402 5 44413
spec 44394 127 44414
spec 44382 17 44415
spec 44370 142 44416
mp 188 44417 6063
mp 44351 44418 6063
mp 44345 44419 6063
mp 14077 44358 44420
= 1652 183
imp 44422 89
all 44423
imp 44424 89
* 6 261
+ 44426 142
= 44427 491
+ 58 17
= 44429 491
imp 44430 4947
imp 44428 44431
imp 44425 44432
= 4948 282
imp 44434 89
all 44435
imp 44436 89
+ 1744 261
= 44438 496
+ 3058 127
= 44440 496
imp 44441 219
imp 44439 44442
imp 44437 44443
all 44444
= 3088 259
imp 44446 89
all 44447
imp 44448 89
+ 7595 398
= 44450 992
imp 44451 44390
imp 44449 44452
all 44453
all 44454
spec 44402 127 44413
spec 44455 5 44456
spec 44445 142 44457
spec 44433 17 44458
mp 44342 44459 6063
mp 44345 44460 6063
mp 44351 44461 6063
mp 28488 44421 44462
mp 12819 6063 44463
+ 44343 5
= 44344 44465
= 25254 42
imp 44467 12819
spec 40343 5 40344
spec 44468 44343 44469
= 44427 1
= 44364 44429
subst 3686 142 17 44463 12831
refl 44350
law 44474
subst 44472 17 142 44473 44475
= 1 44364
subst 44477 44350 398 6063 44475
subst 11395 44350 44465 44476 44478
subst 44471 398 44465 44479 6063
mp 44466 44470 44480
mp 2234 44464 44481
intro 44482
intro 44483
mp 44351 6063 6063
intro 44485
intro 44486
mp 44353 6063 44487
intro 44488
dne 44489
mp 44351 44484 44490
intro 44491
mp 188 6063 6063
intro 44493
intro 44494
mp 44353 6063 44495
intro 44496
dne 44497
mp 188 44492 44498
intro 44499
+ 1295 17
= 44501 491
imp 44502 89
imp 5711 44503
imp 44504 89
subst 44505 261 208 6063 6063
mp 44354 44500 44506
intro 44507
mp 44345 6063 6063
intro 44509
intro 44510
mp 44347 6063 44511
intro 44512
dne 44513
mp 44345 44508 44514
intro 44515
mp 44342 6063 6063
intro 44517
intro 44518
mp 44347 6063 44519
intro 44520
dne 44521
mp 44342 44516 44522
intro 44523
+ 10704 142
= 44525 491
imp 44526 89
imp 14996 44527
imp 44528 89
subst 44529 261 208 6063 6063
mp 44348 44524 44530
mp 44338 6063 44531
intro 44532
gen 44533
mp 33723 44335 44534
intro 44535
dne 44536
intro 44537
intro 44538
gen 44539
gen 44540
gen 44541
gen 44542
gen 44543
gen 44544
mp 2513 44321 44545
intro 44546
= 2263 142
imp 44548 89
imp 785 44549
imp 44550 89
imp 44551 89
all 44552
imp 44553 89
imp 44554 89
all 44555
imp 44556 89
imp 659 44557
spec 2275 5 6063
spec 44558 1 44559
spec 16235 1 16236
mp 112 44561 17112
subst 206 0 1 6063 16241
mp 206 6063 44563
intro 44564
mp 16233 44562 44565
mp 659 44560 44566
imp 44071 89
imp 31023 89
all 44569
imp 44570 89
spec 44569 5 6063
imp 2461 31450
imp 2501 31476
all 44574
imp 30457 31503
all 44576
all 44577
spec 2472 127 6063
spec 44578 17 44579
spec 44575 5 44580
spec 44573 1 44581
mp 2267 44582 6063
mp 2468 44572 44583
intro 44584
mp 44571 6063 44585
intro 44586
gen 44587
mp 2269 6063 44588
intro 44589
dne 44590
mp 44568 6063 44591
intro 44592
gen 44593
mp 2272 44567 44594
intro 44595
dne 44596
mp 2480 6063 44597
intro 44598
+ 7036 1
= 44600 17
imp 44601 89
imp 255 44602
imp 44603 89
imp 44604 89
all 44605
imp 44606 89
imp 659 44607
imp 44608 89
imp 1112 44609
imp 44610 89
spec 2478 0 6063
mp 1112 6063 28982
dne 37744
intro 44614
mp 44608 44613 44615
intro 44616
mp 44611 44612 44617
intro 44618
mp 2480 6063 44619
intro 44620
mp 207 44599 44621
intro 44622
dne 44623
gen 44624
gen 44625
mp 2482 44547 44626
intro 44627
imp 201 659
imp 1361 44629
spec 14126 208 14127
spec 44630 17 44631
spec 24607 1 24608
mp 112 44633 17112
mp 250 44632 44634
mp 785 44635 31305
mp 840 39830 44636
mp 29021 44637 28474
intro 44638
dne 44639
intro 44640
mp 1210 6063 44641
spec 2462 1 6063
mp 2267 44643 6063
intro 44644
intro 44645
mp 2465 44642 44646
intro 44647
intro 44648
gen 44649
gen 44650
gen 44651
gen 44652
mp 2473 44628 44653
intro 44654
+ 127 69
+ 0 70
= 44656 44657
imp 44658 89
all 44659
imp 44660 89
imp 44661 89
all 44662
imp 44663 89
spec 2360 1 6063
spec 2359 5 44665
+ 142 69
= 44667 44657
imp 44668 89
all 44669
imp 44670 89
imp 44671 89
all 44672
imp 44673 89
+ 142 70
= 44656 44675
imp 44676 89
all 44677
imp 44678 89
imp 44679 89
all 44680
imp 44681 89
+ 142 163
+ 261 555
= 44683 44684
imp 44685 89
all 44686
imp 44687 89
imp 44688 89
all 44689
imp 44690 89
+ 261 163
+ 17 555
= 44692 44693
imp 44694 89
all 44695
imp 44696 89
imp 44697 89
all 44698
imp 44699 89
= 44683 44693
imp 44701 89
all 44702
imp 44703 89
imp 44704 89
all 44705
imp 44706 89
imp 44700 44707
imp 44691 44708
+ 261 2394
= 44710 2405
imp 44711 89
all 44712
imp 44713 89
imp 44714 89
all 44715
imp 44716 89
= 44710 2396
imp 44718 89
all 44719
imp 44720 89
imp 44721 89
all 44722
imp 44723 89
imp 2403 44724
imp 44717 44725
all 44726
spec 2392 1 6063
spec 2391 5 44728
spec 44727 17 44729
spec 44709 0 44730
+ 127 70
= 44667 44732
imp 44733 89
all 44734
imp 44735 89
imp 44736 89
all 44737
imp 44738 89
= 2350 44684
imp 44740 89
all 44741
imp 44742 89
imp 44743 89
all 44744
imp 44745 89
imp 44700 44746
spec 2415 1 6063
spec 2414 17 44748
spec 44747 5 44749
= 70 261
imp 44751 89
all 44752
imp 44753 89
+ 261 14807
+ 17 2178
= 44755 44756
imp 44757 89
all 44758
imp 44759 89
imp 44760 89
all 44761
imp 44762 89
imp 44763 44700
imp 44754 44764
= 555 398
imp 44766 89
all 44767
imp 44768 89
+ 127 4589
+ 17 2758
= 44770 44771
imp 44772 89
all 44773
imp 44774 89
imp 44775 89
all 44776
imp 44777 89
imp 44778 2403
imp 44769 44779
all 44780
spec 2425 1 6063
spec 2424 127 44782
spec 44781 17 44783
spec 44765 5 44784
mp 2435 6063 6063
intro 44786
intro 44787
mp 2437 6063 44788
intro 44789
dne 44790
mp 844 6063 6063
intro 44792
intro 44793
mp 2434 44791 44794
intro 44795
dne 44796
mp 844 44785 44797
mp 2371 44798 6063
mp 44739 44750 44799
mp 44682 44731 44800
spec 2428 1 6063
spec 2427 17 44802
mp 475 6063 6063
intro 44804
intro 44805
mp 2437 6063 44806
intro 44807
dne 44808
mp 475 44803 44809
mp 44674 44801 44810
mp 44664 44666 44811
mp 458 6063 44812
mp 844 6063 44797
imp 2595 475
imp 738 44815
all 44816
imp 44817 89
imp 44754 44818
imp 44819 89
imp 44820 89
imp 43276 44821
mp 44820 6063 6063
intro 44823
intro 44824
mp 44822 6063 44825
intro 44826
dne 44827
mp 44817 6063 6063
intro 44829
intro 44830
mp 44819 44828 44831
intro 44832
dne 44833
spec 44816 1 44834
+ 261 69
= 44836 44657
imp 44837 89
all 44838
imp 44839 89
imp 44840 89
all 44841
imp 44842 89
spec 2359 127 44665
= 44836 44675
imp 44845 89
all 44846
imp 44847 89
imp 44848 89
all 44849
imp 44850 89
+ 398 163
= 44852 44684
imp 44853 89
all 44854
imp 44855 89
imp 44856 89
all 44857
imp 44858 89
= 44852 44693
imp 44860 89
all 44861
imp 44862 89
imp 44863 89
all 44864
imp 44865 89
imp 44700 44866
imp 44859 44867
+ 491 2394
= 44869 2405
imp 44870 89
all 44871
imp 44872 89
imp 44873 89
all 44874
imp 44875 89
= 44869 2396
imp 44877 89
all 44878
imp 44879 89
imp 44880 89
all 44881
imp 44882 89
imp 2403 44883
imp 44876 44884
all 44885
spec 2391 127 44728
spec 44886 17 44887
spec 44868 0 44888
+ 261 70
= 44667 44890
imp 44891 89
all 44892
imp 44893 89
imp 44894 89
all 44895
imp 44896 89
spec 44747 127 44749
= 70 398
imp 44899 89
all 44900
imp 44901 89
= 43979 44771
imp 44903 89
all 44904
imp 44905 89
imp 44906 89
all 44907
imp 44908 89
imp 44909 44700
imp 44902 44910
= 555 491
imp 44912 89
all 44913
imp 44914 89
+ 127 6737
+ 17 14427
= 44916 44917
imp 44918 89
all 44919
imp 44920 89
imp 44921 89
all 44922
imp 44923 89
imp 44924 2403
imp 44915 44925
all 44926
spec 2424 142 44782
spec 44927 17 44928
spec 44911 127 44929
mp 738 44930 6063
+ 142 2178
= 44755 44932
imp 44933 89
all 44934
imp 44935 89
imp 44936 89
all 44937
imp 44938 89
+ 398 4589
= 44940 44771
imp 44941 89
all 44942
imp 44943 89
imp 44944 89
all 44945
imp 44946 89
+ 17 4589
+ 398 2758
= 44948 44949
imp 44950 89
all 44951
imp 44952 89
imp 44953 89
all 44954
imp 44955 89
imp 44947 44956
+ 17 6737
= 44958 44000
imp 44959 89
all 44960
imp 44961 89
imp 44962 89
all 44963
imp 44964 89
imp 44924 44965
all 44966
spec 2415 142 6063
spec 44967 127 44968
spec 44957 17 44969
mp 44939 44970 6063
mp 43976 44931 44971
mp 44897 44898 44972
mp 44851 44889 44973
mp 475 44803 6063
mp 44674 44974 44975
mp 44843 44844 44976
mp 844 44835 44977
mp 738 44978 6063
intro 44979
intro 44980
gen 44981
mp 2440 44814 44982
intro 44983
mp 2443 44813 44984
intro 44985
intro 44986
intro 44987
gen 44988
gen 44989
gen 44990
gen 44991
mp 2452 44655 44992
intro 44993
+ 0 1952
= 2395 44995
imp 44996 89
all 44997
imp 44998 89
imp 44999 89
all 45000
imp 45001 89
+ 17 44104
= 45003 2351
imp 45004 89
all 45005
imp 45006 89
spec 45000 0 6063
+ 5 28912
= 45009 44657
spec 45005 1 6063
= 45003 1
= 163 1
+ 0 163
= 1 45014
= 45014 1
+ 0 2074
spec 3 2074 6063
= 45014 2
refl 44657
law 45020
subst 45019 70 2074 43262 45021
subst 45016 45017 2074 45018 45022
subst 45015 44657 2074 45023 45021
subst 45013 2074 44657 45024 43262
subst 43261 70 5 6063 43264
subst 2502 70 44657 45025 45026
= 45003 25
refl 45009
law 45029
subst 45028 28912 0 32586 45030
subst 45012 30004 5 30784 45031
subst 45012 5 44657 45027 45032
mp 45010 45011 45033
intro 45034
mp 45007 45008 45035
intro 45036
mp 45002 6063 45037
intro 45038
gen 45039
mp 1441 6063 45040
intro 45041
dne 45042
intro 45043
gen 45044
gen 45045
mp 2429 44994 45046
intro 45047
+ 127 2178
= 43968 45049
imp 45050 89
all 45051
imp 45052 89
imp 45053 89
all 45054
imp 45055 89
+ 142 2758
= 43979 45057
imp 45058 89
all 45059
imp 45060 89
imp 45061 89
all 45062
imp 45063 89
+ 398 6737
+ 261 14427
= 45065 45066
imp 45067 89
all 45068
imp 45069 89
imp 45070 89
all 45071
imp 45072 89
* 491 719
+ 261 45074
= 45075 45057
imp 45076 89
all 45077
imp 45078 89
spec 45071 69 6063
* 398 69
+ 142 45081
* 398 70
+ 127 45083
= 45082 45084
spec 45077 70 6063
= 45075 1
* 12905 5
+ 142 45088
* 4561 17
+ 261 45090
= 45091 1
+ 261 12905
= 45093 1
= 43968 1
+ 127 43477
* 4561 5
+ 142 45097
= 45098 1
* 1 9458
+ 45100 127
* 491 163
+ 142 45102
= 1 45103
= 45103 1
+ 127 45100
spec 30205 45100 30206
= 45103 143
= 45102 1
* 398 2074
* 491 1127
= 45111 1
* 1 12905
* 5 4561
= 45114 59
refl 45113
law 45116
subst 45115 12905 9458 30572 45117
* 35664 17
* 1027 1
* 5 2758
= 45120 45121
spec 85 398 10677
spec 45122 17 45123
* 2178 17
* 4589 127
= 45126 1295
spec 30570 1 30571
refl 45125
law 45129
subst 45127 2178 35664 45128 45130
= 1 45126
* 4589 1
* 491 59
= 45133 45134
* 6737 1
* 496 59
= 45136 45137
all 45138
spec 86 398 6063
spec 45139 1 45140
spec 45135 17 45141
subst 45132 45125 45110 45142 45130
subst 45112 45125 45119 45131 45143
subst 45112 45119 45113 45124 45144
subst 45112 45113 45100 45118 45145
= 45102 2758
refl 45083
law 45148
subst 45147 70 2074 43262 45149
subst 45109 45110 45100 45146 45150
refl 45084
law 45152
subst 45108 45083 45100 45151 45153
subst 45105 45106 45101 45107 45154
subst 45104 45084 45101 45155 45153
= 45098 143
= 45097 1
= 9495 1
* 17 35664
* 127 1027
= 45161 1
* 2074 398
spec 43622 398 43623
* 70 398
* 163 491
= 45166 13430
refl 45165
law 45168
subst 45167 70 2074 43262 45169
= 1 45166
spec 36316 398 43632
subst 45171 45165 45160 45172 45169
subst 45162 45165 45163 45170 45173
subst 45162 45163 45100 45164 45174
* 17 2178
* 127 4589
= 45177 555
refl 45176
law 45179
subst 45178 2178 35664 45128 45180
* 9489 1
* 127 2758
= 45182 45183
spec 13424 398 13425
spec 45184 1 45185
subst 45159 45176 45160 45181 45186
subst 45159 45160 45100 45175 45187
= 45097 64
refl 43477
law 45190
subst 45189 12905 9458 30572 45191
subst 45158 10811 45100 45188 45192
refl 45096
law 45194
subst 45157 43477 45100 45193 45195
subst 45099 45106 45101 45107 45196
subst 45099 45101 45084 45156 45197
+ 142 64
= 43968 45199
= 1 4561
refl 12905
law 45202
subst 45201 12905 261 6063 45203
refl 2364
law 45205
subst 45200 261 12905 45204 45206
subst 45095 45096 45084 45198 45207
subst 45094 2364 45084 45208 6063
+ 261 2074
= 45091 45210
refl 45089
law 45212
subst 45211 12905 261 6063 45213
subst 45092 2363 45084 45209 45214
* 5 9458
+ 45216 142
= 1 45091
+ 142 45216
spec 25708 45216 25709
= 45091 1597
= 45090 1
* 9489 17
= 45223 1
* 17 399
* 127 9214
= 45226 1
* 1408 398
spec 39766 398 39767
* 69 398
* 719 491
= 45231 13430
refl 45230
law 45233
subst 45232 69 1408 31162 45234
= 1 45231
spec 39788 398 39789
subst 45236 45230 45225 45237 45234
subst 45227 45230 45228 45235 45238
subst 45227 45228 45216 45229 45239
* 17 14807
* 127 4575
= 45242 555
refl 45241
law 45244
subst 45243 14807 399 30578 45245
spec 45184 5 45185
subst 45224 45241 45225 45246 45247
subst 45224 45225 45216 45240 45248
= 45090 2074
refl 45088
law 45251
subst 45250 12905 9458 30572 45252
subst 45222 9482 45216 45249 45253
subst 45221 45088 45216 45254 45213
subst 45092 45219 45217 45220 45255
subst 45218 45089 45217 45256 45213
= 45075 1597
= 45074 1
* 398 1408
* 491 2615
= 45261 1
* 5 12905
* 17 4561
= 45264 70
refl 45263
law 45266
subst 45265 12905 9458 30572 45267
* 399 17
* 9214 1
* 17 2758
= 45270 45271
spec 36317 398 36318
spec 45272 17 45273
* 14807 17
* 4575 127
= 45276 1295
refl 45275
law 45278
subst 45277 14807 399 30578 45279
= 1 45276
* 4575 1
* 491 70
= 45282 45283
spec 45139 5 45140
spec 45284 17 45285
subst 45281 45275 45260 45286 45279
subst 45262 45275 45269 45280 45287
subst 45262 45269 45263 45274 45288
subst 45262 45263 45216 45268 45289
= 45074 2758
refl 45081
law 45292
subst 45291 69 1408 31162 45293
subst 45259 45260 45216 45290 45294
refl 45082
law 45296
subst 45258 45081 45216 45295 45297
subst 45087 45219 45217 45220 45298
subst 45087 45217 45089 45257 45299
subst 45087 45089 45084 45215 45300
mp 45085 45086 45301
intro 45302
mp 45079 45080 45303
intro 45304
mp 45073 6063 45305
intro 45306
gen 45307
mp 2367 6063 45308
intro 45309
dne 45310
mp 45064 6063 45311
intro 45312
gen 45313
mp 2370 6063 45314
intro 45315
dne 45316
mp 45056 6063 45317
intro 45318
gen 45319
mp 2419 6063 45320
intro 45321
dne 45322
intro 45323
intro 45324
gen 45325
gen 45326
gen 45327
gen 45328
mp 2426 45048 45329
intro 45330
spec 43974 1 6063
= 2396 2395
spec 43962 5 6063
+ 142 9256
= 1 45335
refl 2395
law 45337
subst 45336 2395 2396 6063 45338
mp 45333 45334 45339
intro 45340
mp 43964 45332 45341
intro 45342
mp 43976 6063 45343
intro 45344
gen 45345
mp 2399 6063 45346
intro 45347
dne 45348
mp 43967 6063 45349
intro 45350
gen 45351
mp 2402 6063 45352
intro 45353
dne 45354
intro 45355
gen 45356
gen 45357
gen 45358
mp 2416 45331 45359
intro 45360
= 44755 45049
imp 45362 89
all 45363
imp 45364 89
imp 45365 89
all 45366
imp 45367 89
= 44940 45057
imp 45369 89
all 45370
imp 45371 89
imp 45372 89
all 45373
imp 45374 89
+ 491 6737
= 45376 45066
imp 45377 89
all 45378
imp 45379 89
imp 45380 89
all 45381
imp 45382 89
+ 496 6186
+ 398 14525
= 45384 45385
imp 45386 89
all 45387
imp 45388 89
imp 45389 89
all 45390
imp 45391 89
* 496 148
+ 491 45393
= 45394 45066
imp 45395 89
all 45396
imp 45397 89
spec 45390 150 6063
* 491 150
+ 398 45400
+ 142 30583
= 45401 45402
spec 45396 25 6063
= 45394 1
+ 398 4561
+ 45406 4589
* 496 142
+ 491 45408
+ 45409 6104
= 45410 1
+ 261 4575
+ 45412 4589
+ 398 27833
+ 45414 6104
= 45415 1
+ 43979 4575
+ 398 6104
+ 45418 27833
= 45419 1
+ 45057 4575
+ 261 6737
+ 45422 27833
= 45423 1
+ 9214 142
+ 13430 45425
* 496 150
+ 261 45427
= 1 45428
= 45428 1
+ 13430 9214
+ 142 45431
+ 497 9420
+ 261 45433
= 45434 1
+ 142 9214
+ 13430 45436
+ 261 9420
+ 497 45438
+ 497 1
= 45439 45440
spec 25708 9214 25709
refl 45437
law 45443
subst 45441 45436 45425 45442 45444
+ 261 45440
+ 497 1597
= 45446 45447
spec 25720 13430 25721
spec 45448 9214 45449
subst 45435 45437 45426 45445 45450
= 45428 1597
= 45427 1
* 491 42
* 496 17632
= 45455 1
+ 2758 4575
+ 6737 27833
= 45458 1
+ 13430 4575
+ 497 27833
= 45461 45440
= 14427 35781
spec 66 491 6063
spec 45463 17 45464
refl 45460
law 45466
subst 45462 4575 9214 45465 45467
+ 1 27833
= 45458 45469
spec 45463 1 45464
refl 45457
law 45472
subst 45470 2758 13430 45471 45473
subst 45459 45460 45431 45468 45474
* 992 8
+ 6186 14525
= 45476 45477
all 45478
spec 74 491 6063
spec 45479 1 45480
spec 30588 17 45481
subst 45456 45457 45431 45475 45482
= 45427 14427
refl 30583
law 45485
subst 45484 25 42 25921 45486
subst 45453 45454 45431 45483 45487
refl 45402
law 45489
subst 45452 30583 45431 45488 45490
subst 45430 45432 45426 45451 45491
subst 45429 45402 45426 45492 45490
+ 13430 142
+ 45494 9214
+ 497 261
+ 45496 9420
= 45497 1
+ 45496 1
= 45499 45447
* 17 992
+ 45501 5
+ 45502 1
+ 45501 8
= 45503 45504
all 45505
spec 23 13430 6063
spec 45506 142 45507
spec 45500 9214 45508
subst 45498 45437 45426 45445 45509
+ 45494 4575
+ 45496 27833
= 45512 45499
refl 45511
law 45514
subst 45513 4575 9214 45465 45515
= 45423 45469
= 45422 1
+ 142 13430
spec 25708 13430 25709
= 45422 1597
refl 45057
law 45522
subst 45521 2758 13430 45471 45523
subst 45518 45519 45494 45520 45524
refl 45421
law 45526
subst 45517 45057 45494 45525 45527
subst 45424 45511 45495 45516 45528
subst 45424 45495 45426 45510 45529
subst 45424 45426 45402 45493 45530
= 45419 45469
refl 45417
law 45533
subst 45532 43979 45057 6063 45534
subst 45420 45421 45402 45531 45535
+ 9214 261
+ 1027 45537
= 1 45419
+ 1027 261
+ 45540 9214
* 17 496
+ 45542 398
+ 45543 9420
= 45544 1
+ 261 9214
+ 1027 45546
+ 398 9420
+ 45542 45548
+ 45542 1
= 45549 45550
spec 33204 9214 33205
refl 45547
law 45553
subst 45551 45546 45537 45552 45554
+ 45543 1
+ 45542 2128
= 45556 45557
+ 14702 5
+ 45559 1
+ 14702 8
= 45560 45561
all 45562
spec 23 1027 6063
spec 45563 261 45564
spec 45558 9214 45565
subst 45545 45547 45538 45555 45566
+ 45540 4575
+ 45543 27833
= 45569 45556
refl 45568
law 45571
subst 45570 4575 9214 45465 45572
= 45418 1
+ 261 1027
spec 33204 1027 33205
= 45418 2128
spec 45463 5 45464
refl 43979
law 45579
subst 45577 4589 1027 45578 45580
subst 45574 45575 45540 45576 45581
subst 45532 43979 45540 45582 45534
subst 45420 45568 45541 45573 45583
subst 45420 45541 45538 45567 45584
subst 45539 45417 45538 45585 45534
+ 45537 1027
+ 9420 398
+ 45588 45542
= 45589 1
+ 9214 45540
+ 9420 45550
+ 45542 9425
= 45592 45593
+ 29722 8
+ 29722 1
+ 5 45596
= 45595 45597
all 45598
spec 34 9214 6063
spec 45599 1027 45600
spec 45594 261 45601
+ 9214 45575
+ 398 45542
+ 9420 45604
= 45605 9425
refl 45603
law 45607
subst 45606 45575 45540 45576 45608
+ 45588 1
+ 9420 2128
= 45610 45611
+ 29722 5
+ 45613 1
= 45614 45595
all 45615
spec 23 9214 6063
spec 45616 261 45617
spec 45612 1027 45618
subst 45590 45603 45591 45609 45619
subst 45590 45591 45538 45602 45620
+ 45537 4589
+ 45588 6104
= 45623 45610
refl 45622
law 45625
subst 45624 4589 1027 45578 45626
+ 1 6104
= 45415 45628
= 45414 1
= 45414 2128
refl 45412
law 45632
subst 45631 4575 9214 45465 45633
subst 45630 45546 45537 45552 45634
refl 45413
law 45636
subst 45629 45412 45537 45635 45637
subst 45416 45622 45587 45627 45638
subst 45416 45587 45538 45621 45639
subst 45416 45538 45417 45586 45640
subst 45416 45417 45402 45536 45641
= 45410 45628
refl 45407
law 45644
subst 45643 45406 45412 6063 45645
subst 45411 45413 45402 45642 45646
+ 9489 398
+ 1027 45648
= 1 45410
+ 45648 1027
+ 30720 491
+ 45652 45542
= 45653 1
+ 1027 398
+ 9489 45655
+ 30720 45550
+ 45542 30722
= 45657 45658
* 261 992
+ 45660 8
+ 45660 1
+ 5 45662
= 45661 45663
all 45664
spec 34 9489 6063
spec 45665 1027 45666
spec 45659 398 45667
+ 398 1027
+ 9489 45669
+ 491 45542
+ 30720 45671
= 45672 30722
spec 13504 1027 13505
refl 45670
law 45675
subst 45673 45669 45655 45674 45676
+ 45652 1
+ 30720 2713
= 45678 45679
+ 45660 5
+ 45681 1
= 45682 45661
all 45683
spec 23 9489 6063
spec 45684 398 45685
spec 45680 1027 45686
subst 45654 45670 45656 45677 45687
subst 45654 45656 45649 45668 45688
+ 45648 4589
+ 45652 6104
= 45691 45678
refl 45690
law 45693
subst 45692 4589 1027 45578 45694
= 45409 1
+ 398 9489
spec 13504 9489 13505
= 45409 2713
spec 45463 127 45464
refl 45406
law 45701
subst 45699 4561 9489 45700 45702
subst 45696 45697 45648 45698 45703
subst 45643 45406 45648 45704 45645
subst 45411 45690 45651 45695 45705
subst 45411 45651 45649 45689 45706
subst 45650 45407 45649 45707 45645
+ 1027 9489
+ 398 45709
+ 45542 30720
+ 491 45711
= 45712 1
+ 1027 45697
+ 491 30720
+ 45542 45715
= 45716 45550
refl 45714
law 45718
subst 45717 45697 45648 45698 45719
+ 491 45550
+ 45542 2713
= 45721 45722
spec 30515 1027 30516
spec 45723 9489 45724
subst 45713 45714 45649 45720 45725
= 45394 2713
= 45393 1
* 491 17632
* 496 25019
= 45730 1
+ 4589 4561
+ 6104 45408
= 45733 1
+ 1027 4561
+ 45542 45408
= 45736 45550
refl 45735
law 45738
subst 45737 4561 9489 45700 45739
+ 1 45408
= 45733 45741
refl 45732
law 45743
subst 45742 4589 1027 45578 45744
subst 45734 45735 45709 45740 45745
* 496 25
+ 6104 14427
= 45747 45748
spec 45479 5 45480
spec 45749 127 45750
subst 45731 45732 45709 45746 45751
= 45393 14427
spec 30205 5 30206
refl 45400
law 45755
subst 45753 150 17632 45754 45756
subst 45728 45729 45709 45752 45757
refl 45401
law 45759
subst 45727 45400 45709 45758 45760
subst 45405 45710 45649 45726 45761
subst 45405 45649 45407 45708 45762
subst 45405 45407 45402 45647 45763
mp 45403 45404 45764
intro 45765
mp 45398 45399 45766
intro 45767
mp 45392 6063 45768
intro 45769
gen 45770
mp 45060 6063 45771
intro 45772
dne 45773
mp 45383 6063 45774
intro 45775
gen 45776
mp 45063 6063 45777
intro 45778
dne 45779
mp 45375 6063 45780
intro 45781
gen 45782
mp 2367 6063 45783
intro 45784
dne 45785
mp 45368 6063 45786
intro 45787
gen 45788
mp 2370 6063 45789
intro 45790
dne 45791
intro 45792
intro 45793
gen 45794
gen 45795
gen 45796
gen 45797
mp 2393 45361 45798
intro 45799
+ 127 161
= 1952 45801
imp 45802 89
all 45803
imp 45804 89
= 1952 161
imp 45806 89
all 45807
imp 45808 89
= 2013 25745
imp 45810 89
all 45811
imp 45812 89
= 2013 142
imp 45814 89
all 45815
imp 45816 89
imp 45813 45817
imp 2017 45818
= 2178 18
imp 45820 89
all 45821
imp 45822 89
imp 45823 38933
imp 2221 45824
all 45825
spec 2348 127 6063
spec 45826 17 45827
spec 45819 163 45828
= 163 163
spec 45807 5 6063
refl 163
law 45832
mp 45830 45831 45833
intro 45834
mp 45809 45829 45835
= 555 2350
spec 45803 1 6063
= 1 45801
refl 2350
law 45840
subst 45839 2350 2351 6063 45841
+ 0 2394
= 1 45843
= 45843 1
+ 0 1295
spec 3 1295 6063
= 45843 2
refl 2351
law 45849
subst 45848 555 1295 42719 45850
subst 45845 45846 1295 45847 45851
subst 45844 2351 1295 45852 45850
subst 12547 1295 2351 45853 42719
subst 12547 2351 2350 45842 45854
mp 45837 45838 45855
intro 45856
mp 45805 45836 45857
mp 2420 6063 45858
intro 45859
gen 45860
mp 2354 6063 45861
intro 45862
dne 45863
mp 671 6063 45864
intro 45865
gen 45866
mp 2357 6063 45867
intro 45868
dne 45869
intro 45870
gen 45871
gen 45872
mp 2361 45800 45873
intro 45874
= 555 17642
imp 45876 89
all 45877
imp 45878 89
= 1952 17
imp 45880 89
all 45881
imp 45882 89
= 1952 18
imp 45884 89
all 45885
imp 45886 89
imp 45887 1956
imp 45883 45888
spec 37728 1 37729
spec 45889 5 45890
mp 559 45891 6063
subst 1956 8 13 33226 6063
mp 45879 45892 45893
intro 45894
intro 45895
gen 45896
gen 45897
gen 45898
mp 2349 45875 45899
intro 45900
= 1952 2812
imp 45902 89
all 45903
= 2013 127
imp 45905 89
all 45906
imp 45907 89
+ 17596 1
= 45909 142
imp 45910 89
all 45911
imp 45912 89
spec 102 142 6063
subst 2221 0 17 28474 45914
intro 45915
= 128 0
imp 45917 89
all 45918
imp 45919 89
spec 1684 17 6063
+ 25590 1
+ 0 142
= 45922 45923
imp 45924 89
all 45925
imp 45926 89
+ 0 5
= 25746 45928
imp 45929 89
all 45930
imp 45931 89
= 143 0
imp 45933 89
all 45934
imp 45935 89
imp 45932 45936
= 25731 18
imp 45938 89
all 45939
imp 45940 89
imp 45941 29452
all 45942
spec 181 17 6063
spec 45943 0 45944
spec 45937 127 45945
= 45909 45923
imp 45947 89
all 45948
imp 45949 89
= 45922 17596
imp 45951 89
all 45952
imp 45953 89
= 25728 4549
imp 45955 89
all 45956
imp 45957 89
+ 4549 1
= 45959 5
imp 45960 89
all 45961
imp 45962 89
= 25728 5
imp 45964 89
all 45965
imp 45966 89
imp 45963 45967
imp 45958 45968
+ 0 127
+ 23096 1
= 45971 17
imp 45972 89
all 45973
imp 45974 89
= 45971 5
imp 45976 89
all 45977
imp 45978 89
imp 123 45979
imp 45975 45980
all 45981
spec 140 17644 6063
spec 45982 2812 45983
spec 45969 45970 45984
= 17644 2812
= 25590 1
imp 45987 45967
spec 125 17644 6063
spec 45988 2812 45989
spec 30205 17 30206
refl 2812
law 45992
subst 41673 2812 17644 45991 45993
mp 45986 45990 45994
mp 45954 45985 45995
= 143 45923
imp 45997 89
all 45998
imp 45999 89
= 45959 261
imp 46001 89
all 46002
imp 46003 89
imp 7886 45963
imp 46004 46005
+ 3220 1
= 46007 17
imp 46008 89
all 46009
imp 46010 89
= 46007 5
imp 46012 89
all 46013
imp 46014 89
imp 123 46015
imp 46011 46016
all 46017
spec 140 2812 6063
spec 46018 127 46019
spec 46006 45970 46020
mp 45913 46021 6063
= 127 45970
spec 7887 45970 7888
= 1 45923
spec 3 127 6063
refl 45970
law 46027
subst 46025 45970 127 46026 46028
mp 46023 46024 46029
mp 46000 46022 46030
mp 45950 45996 46031
mp 45927 45946 46032
mp 45920 45921 46033
mp 1209 45916 46034
intro 46035
= 44241 142
imp 46037 89
all 46038
imp 46039 89
= 45909 2362
imp 46041 89
all 46042
imp 46043 89
= 45959 12905
imp 46045 89
all 46046
imp 46047 89
= 12906 5
imp 46049 89
all 46050
imp 46051 89
imp 46052 45963
imp 46048 46053
spec 46018 1952 46019
spec 46054 127 46055
= 2812 1952
= 17596 1
imp 46058 45963
spec 125 2812 6063
spec 46059 1952 46060
= 1 2362
refl 1952
law 46063
subst 46062 1952 2812 6063 46064
mp 46057 46061 46065
mp 46044 46056 46066
= 11365 142
imp 46068 89
all 46069
imp 46070 89
= 44241 9256
imp 46072 89
all 46073
imp 46074 89
= 12906 9219
imp 46076 89
all 46077
imp 46078 89
imp 11377 46052
imp 46079 46080
= 4562 17
imp 46082 89
all 46083
imp 46084 89
= 4562 5
imp 46086 89
all 46087
imp 46088 89
imp 123 46089
imp 46085 46090
all 46091
spec 140 1952 6063
spec 46092 2394 46093
spec 46081 127 46094
= 2128 398
imp 46096 89
all 46097
imp 46098 89
= 12906 14807
imp 46100 89
all 46101
imp 46102 89
imp 123 46103
imp 46099 46104
= 4576 4589
imp 46106 89
all 46107
imp 46108 89
imp 123 46109
imp 24502 46110
all 46111
spec 11604 142 11605
spec 46112 1 46113
spec 46105 5 46114
spec 107 142 6063
mp 28312 46115 46116
mp 219 46117 29969
mp 46075 46095 46118
= 2394 127
= 9256 1
imp 46121 11377
spec 125 2394 6063
spec 46122 127 46123
mp 46120 46124 6063
mp 46071 46119 46125
mp 46040 46067 46126
mp 45913 46036 46127
mp 45908 6063 46128
intro 46129
= 2178 142
imp 46131 89
all 46132
imp 46133 89
spec 46132 1 6063
= 43960 17596
+ 1 14807
= 46137 25254
= 14807 142
imp 46138 46139
= 30767 13
= 4575 5
imp 46141 46142
all 46143
spec 46 2013 6063
spec 46144 127 46145
spec 46140 142 46146
= 44755 1
+ 9256 2013
+ 9219 14807
= 46150 1
* 261 25
* 398 150
= 46153 1
= 46153 2178
refl 46152
law 46156
subst 46155 25 5 6063 46157
subst 46154 2362 17596 6063 46158
= 1 46153
* 398 128
+ 9219 2178
= 46161 46162
* 491 8
+ 4589 2758
= 46164 46165
all 46166
spec 74 261 6063
spec 46167 17 46168
spec 46163 1 46169
subst 46160 46152 46149 46170 46157
subst 46151 46152 17596 46159 46171
= 44755 46137
= 1 9219
refl 9256
law 46175
subst 46174 9256 142 6063 46176
refl 43960
law 46178
subst 46173 142 9256 46177 46179
subst 46148 46149 17596 46172 46180
mp 46136 46147 46181
mp 45905 46135 46182
intro 46183
mp 46134 6063 46184
intro 46185
gen 46186
mp 122 6063 46187
intro 46188
dne 46189
mp 45908 6063 46190
intro 46191
mp 215 46130 46192
intro 46193
dne 46194
mp 45908 6063 46195
intro 46196
gen 46197
mp 45904 6063 46198
intro 46199
dne 46200
mp 45883 6063 46201
intro 46202
gen 46203
mp 670 6063 46204
intro 46205
dne 46206
intro 46207
intro 46208
gen 46209
gen 46210
gen 46211
mp 2344 45901 46212
intro 46213
mp 2319 6063 6063
intro 46215
intro 46216
mp 2321 6063 46217
intro 46218
dne 46219
mp 458 6063 6063
intro 46221
intro 46222
mp 2318 46220 46223
intro 46224
dne 46225
mp 458 6063 46226
mp 2321 6063 44806
intro 46228
dne 46229
mp 475 6063 46230
imp 844 475
imp 738 46232
all 46233
imp 46234 89
imp 37767 46235
imp 46236 89
imp 46237 89
imp 43276 46238
mp 46237 6063 6063
intro 46240
intro 46241
mp 46239 6063 46242
intro 46243
dne 46244
mp 46234 6063 6063
intro 46246
intro 46247
mp 46236 46245 46248
intro 46249
dne 46250
spec 46233 1 46251
mp 844 46252 6063
mp 475 46253 6063
intro 46254
intro 46255
gen 46256
mp 2325 46231 46257
intro 46258
mp 2328 46227 46259
intro 46260
intro 46261
gen 46262
gen 46263
gen 46264
mp 2335 46214 46265
intro 46266
imp 31421 89
imp 31463 89
all 46269
imp 46270 89
spec 46269 1 6063
imp 2461 31463
imp 2501 31489
all 46274
imp 30457 31515
all 46276
all 46277
spec 2294 127 6063
spec 46278 17 46279
spec 46275 5 46280
spec 46273 1 46281
mp 2267 46282 6063
mp 2290 46272 46283
intro 46284
mp 46271 6063 46285
intro 46286
gen 46287
mp 2269 6063 46288
intro 46289
dne 46290
mp 46268 6063 46291
intro 46292
gen 46293
mp 2272 44567 46294
intro 46295
dne 46296
mp 2311 6063 46297
intro 46298
= 5 5
imp 206 46300
+ 59 17
= 46302 17
imp 46303 89
all 46304
imp 46305 89
imp 46306 89
imp 201 46307
imp 46308 89
imp 659 46309
imp 46310 89
imp 46301 46311
imp 46312 89
spec 2309 5 6063
intro 17110
mp 46301 6063 46315
mp 46310 46316 44615
intro 46317
mp 46313 46314 46318
intro 46319
mp 2311 6063 46320
intro 46321
mp 207 46299 46322
intro 46323
dne 46324
gen 46325
gen 46326
mp 2313 46267 46327
intro 46328
mp 2278 6063 44641
mp 785 6063 31305
spec 2281 5 6063
mp 2264 46332 31297
intro 46333
mp 2283 46331 46334
intro 46335
intro 46336
mp 2287 46330 46337
intro 46338
intro 46339
gen 46340
gen 46341
gen 46342
gen 46343
mp 2295 46329 46344
intro 46345
spec 708 1 6063
mp 659 46347 6063
imp 4708 89
all 46349
imp 46350 89
imp 44078 89
all 46352
imp 46353 89
subst 476 5 208 6063 17110
+ 3058 5
= 46356 142
imp 46357 89
all 46358
imp 46359 89
imp 46360 89
imp 22594 46361
imp 46362 89
imp 46363 89
all 46364
spec 607 1 6063
spec 606 17 46366
+ 7595 1
= 46368 261
imp 46369 89
imp 43767 46370
imp 46371 89
imp 46372 89
all 46373
imp 46374 89
imp 46375 89
all 46376
imp 46377 89
= 7 262
imp 46379 89
all 46380
imp 46381 89
+ 267 1
= 46383 398
imp 46384 89
imp 46382 46385
imp 46386 89
imp 46387 89
all 46388
imp 46389 89
imp 46390 89
all 46391
imp 46392 89
spec 46391 1 6063
imp 286 46358
imp 46395 89
spec 46373 5 6063
mp 286 6063 6063
mp 46357 46398 6063
intro 46399
mp 46396 46397 46400
intro 46401
mp 46375 46394 46402
intro 46403
mp 46393 6063 46404
intro 46405
gen 46406
mp 46359 6063 46407
intro 46408
dne 46409
intro 46410
mp 46360 6063 6063
intro 46412
intro 46413
mp 46362 6063 46414
intro 46415
dne 46416
mp 46360 46411 46417
intro 46418
mp 22594 6063 6063
intro 46420
intro 46421
mp 46362 6063 46422
intro 46423
dne 46424
mp 22594 46419 46425
intro 46426
mp 46363 46427 6063
mp 46378 6063 46428
intro 46429
gen 46430
mp 46365 46367 46431
intro 46432
dne 46433
subst 46354 208 5 46355 46434
mp 46351 6063 46435
intro 46436
gen 46437
mp 211 46348 46438
intro 46439
dne 46440
intro 46441
gen 46442
gen 46443
mp 2276 46346 46444
intro 46445
mp 102 6063 43579
spec 92 1 6063
mp 92 6063 46448
gen 38008
mp 2255 46449 46450
intro 46451
mp 2258 46447 46452
intro 46453
gen 46454
mp 2262 46446 46455
intro 46456
imp 2790 2752
imp 46458 89
imp 46459 89
all 46460
imp 46461 89
imp 46462 2766
imp 46463 89
imp 46464 89
imp 2916 46465
imp 46466 89
imp 46467 89
imp 2775 46468
imp 46469 89
imp 4305 2918
imp 46471 89
imp 46472 89
all 46473
imp 46474 89
imp 46475 2926
imp 46476 89
imp 46477 89
imp 16392 46478
imp 46479 89
imp 46480 89
imp 4291 46481
imp 46482 89
= 17 142
imp 46483 46484
imp 46470 46485
imp 35249 37904
imp 41834 46487
all 46488
all 46489
spec 39038 5 39062
spec 46490 1 46491
spec 37934 127 46492
spec 46486 17 46493
mp 2233 46494 6063
mp 2194 46495 6063
mp 44114 6063 46496
intro 46497
gen 46498
mp 2244 6063 46499
intro 46500
dne 46501
intro 46502
gen 46503
intro 46504
gen 46505
gen 46506
gen 46507
gen 46508
mp 2252 46457 46509
intro 46510
imp 2132 89
imp 1651 7409
imp 7886 46513
spec 229 127 6063
spec 46514 5 46515
imp 2165 2595
all 46517
imp 46518 2059
imp 2059 46518
imp 46520 89
imp 46519 46521
imp 2210 2211
all 46523
imp 2790 2917
all 46525
imp 4305 2985
all 46527
imp 46528 14077
imp 14077 46528
imp 46530 89
imp 46529 46531
imp 46532 89
imp 2800 46533
imp 46526 46534
imp 2712 46535
imp 2699 46536
imp 4848 17024
all 46538
imp 36361 2703
all 46540
imp 46541 4878
imp 4878 46541
imp 46543 89
imp 46542 46544
imp 46545 89
imp 14432 46546
imp 46539 46547
imp 17031 46548
imp 4782 46549
all 46550
imp 14519 1944
all 46552
imp 28087 844
all 46554
imp 46555 6132
imp 6132 46555
imp 46557 89
imp 46556 46558
imp 46559 89
imp 14530 46560
imp 46553 46561
imp 1951 46562
imp 5142 46563
all 46564
all 46565
imp 15065 1944
all 46567
imp 5312 844
all 46569
imp 46570 2059
imp 2059 46570
imp 46572 89
imp 46571 46573
imp 46574 89
imp 5218 46575
imp 46568 46576
imp 1951 46577
imp 5212 46578
all 46579
all 46580
all 46581
spec 2072 261 6063
spec 46582 127 46583
spec 46566 142 46584
spec 46551 5 46585
spec 46537 1 46586
imp 6136 89
imp 46588 4909
spec 257 261 6063
spec 46589 51 46590
mp 46512 46591 6063
mp 2176 46587 46592
mp 2177 46593 6063
imp 2934 46526
imp 35190 46539
all 46596
imp 14541 46553
all 46598
all 46599
spec 2109 261 6063
spec 46600 142 46601
spec 46597 5 46602
spec 46595 1 46603
mp 2233 46604 6063
mp 46524 46594 46605
imp 2934 2925
imp 35190 35181
all 46608
imp 14541 14532
all 46610
all 46611
spec 2114 261 6063
spec 46612 142 46613
spec 46609 5 46614
spec 46607 1 46615
mp 2233 46616 6063
mp 2176 46617 46592
mp 2177 46618 6063
mp 2222 46606 46619
mp 46519 6063 6063
intro 46621
intro 46622
mp 46522 46620 46623
intro 46624
dne 46625
imp 46483 46528
imp 4848 2703
all 46628
imp 35190 46629
all 46630
imp 14519 844
all 46632
imp 14541 46633
all 46634
all 46635
spec 2121 261 6063
spec 46636 142 46637
spec 46631 127 46638
spec 46627 17 46639
mp 2194 46640 6063
mp 46518 46626 46641
mp 2059 46516 46642
imp 2210 2595
all 46644
imp 46645 26959
imp 26959 46645
imp 46647 89
imp 46646 46648
imp 2165 2166
all 46650
imp 4305 2917
all 46652
imp 2790 2985
all 46654
imp 46655 28488
imp 28488 46655
imp 46657 89
imp 46656 46658
imp 46659 89
imp 2800 46660
imp 46653 46661
imp 2712 46662
imp 2699 46663
imp 16929 2703
all 46665
imp 46666 2059
imp 2059 46666
imp 46668 89
imp 46667 46669
imp 46670 89
imp 14432 46671
imp 46539 46672
imp 17031 46673
imp 4782 46674
all 46675
imp 16965 844
all 46677
imp 46678 29452
imp 29452 46678
imp 46680 89
imp 46679 46681
imp 46682 89
imp 14530 46683
imp 46553 46684
imp 1951 46685
imp 5142 46686
all 46687
all 46688
spec 46582 5 46583
spec 46689 142 46690
spec 46676 127 46691
spec 46664 17 46692
mp 2176 46693 46592
mp 2177 46694 6063
imp 46483 46653
spec 46597 127 46602
spec 46696 17 46697
mp 2194 46698 6063
mp 46651 46695 46699
imp 46483 2925
spec 46609 127 46614
spec 46701 17 46702
mp 2194 46703 6063
mp 2176 46704 46592
mp 2177 46705 6063
mp 2183 46700 46706
mp 46646 6063 6063
intro 46708
intro 46709
mp 46649 46707 46710
intro 46711
dne 46712
imp 2934 46655
spec 46631 5 46638
spec 46714 1 46715
mp 2233 46716 6063
mp 46645 46713 46717
mp 26959 46643 46718
mp 2234 6063 46719
intro 46720
imp 2210 1698
imp 46722 89
imp 46723 89
all 46724
imp 46725 89
imp 1704 2222
imp 2176 46727
imp 46728 89
imp 46726 46729
imp 46730 89
imp 46731 89
imp 1696 46732
imp 46733 89
imp 46734 89
imp 2195 46735
imp 46736 89
imp 17133 1209
imp 17155 487
all 46739
spec 1718 261 6063
spec 46740 5 46741
spec 46738 1 46742
= 2074 5
imp 46744 89
imp 2790 46745
imp 46746 89
imp 46747 89
all 46748
imp 46749 89
imp 207 2763
imp 2699 46751
imp 46752 89
imp 46750 46753
imp 46754 89
imp 46755 89
imp 28732 46756
imp 46757 89
imp 46758 89
imp 2775 46759
imp 46760 89
subst 46761 142 0 6063 6063
mp 46737 46743 46762
subst 476 5 0 46763 17110
imp 43573 89
imp 2165 46765
imp 46766 89
imp 46767 89
all 46768
imp 46769 89
imp 1704 2183
imp 2176 46771
imp 46772 89
imp 46770 46773
imp 46774 89
imp 46775 89
imp 28382 46776
imp 46777 89
imp 46778 89
imp 2133 46779
imp 46780 89
imp 1110 2134
imp 4305 1698
imp 46783 89
imp 46784 89
all 46785
imp 46786 89
imp 46787 17125
imp 46788 89
imp 46789 89
imp 46782 46790
imp 46791 89
imp 46792 89
imp 4291 46793
imp 46794 89
imp 46795 2134
spec 46740 127 46741
spec 46796 17 46797
= 4037 5
imp 46799 89
imp 4305 46800
imp 46801 89
imp 46802 89
all 46803
imp 46804 89
imp 207 36055
imp 2699 46806
imp 46807 89
imp 46805 46808
imp 46809 89
imp 46810 89
imp 28428 46811
imp 46812 89
imp 46813 89
imp 4291 46814
imp 46815 89
subst 46816 142 0 6063 6063
mp 46781 46798 46817
subst 7409 0 5 46764 46818
mp 2234 6063 46819
intro 46820
mp 2177 46721 46821
intro 46822
dne 46823
mp 2234 6063 46824
intro 46825
imp 2934 2775
imp 35190 4834
all 46828
imp 14541 14489
all 46830
all 46831
spec 2126 261 6063
spec 46832 142 46833
spec 46829 5 46834
spec 46827 1 46835
mp 2233 46836 6063
mp 2132 46837 6063
subst 476 5 0 46838 17110
imp 46483 4291
spec 46829 127 46834
spec 46840 17 46841
mp 2194 46842 6063
mp 2132 46843 6063
subst 7409 0 5 46839 46844
mp 2234 6063 46845
intro 46846
mp 46512 46826 46847
intro 46848
dne 46849
intro 46850
intro 46851
gen 46852
gen 46853
gen 46854
gen 46855
gen 46856
gen 46857
mp 2242 46511 46858
intro 46859
mp 1207 6063 6063
intro 46861
mp 1959 6063 6063
intro 46863
intro 46864
mp 1961 6063 46865
intro 46866
dne 46867
mp 1959 46862 46868
intro 46869
mp 1950 6063 6063
intro 46871
intro 46872
mp 1961 6063 46873
intro 46874
dne 46875
mp 1950 46870 46876
intro 46877
mp 1962 6063 6063
intro 46879
intro 46880
mp 1964 6063 46881
intro 46882
dne 46883
mp 1962 46878 46884
intro 46885
mp 1964 6063 29235
intro 46887
dne 46888
mp 1210 46886 46889
intro 46890
mp 1965 6063 6063
intro 46892
intro 46893
mp 1967 6063 46894
intro 46895
dne 46896
mp 1965 46891 46897
intro 46898
mp 1208 6063 6063
intro 46900
intro 46901
mp 1967 6063 46902
intro 46903
dne 46904
mp 1208 46899 46905
intro 46906
mp 1968 46907 6063
intro 46908
intro 46909
gen 46910
gen 46911
gen 46912
gen 46913
mp 2127 46860 46914
intro 46915
spec 842 5 6063
imp 1647 2075
imp 2194 46918
imp 4305 2752
imp 46920 89
imp 46921 89
all 46922
imp 46923 89
imp 46924 2766
imp 46925 89
imp 46926 89
imp 16392 46927
imp 46928 89
imp 46929 89
imp 4291 46930
imp 46931 89
imp 2165 2211
imp 46932 46933
all 46934
imp 2952 2917
imp 35663 46936
all 46937
all 46938
imp 16151 2076
imp 46940 89
imp 46941 89
all 46942
imp 46943 89
= 14525 17
imp 46945 89
all 46946
imp 46947 89
imp 46948 89
imp 554 46949
imp 5142 46950
imp 46951 89
imp 46944 46952
imp 46953 89
imp 46954 89
imp 1603 46955
imp 46956 89
imp 46957 89
imp 16136 46958
imp 46959 89
imp 4848 1944
imp 46960 46961
all 46962
all 46963
all 46964
spec 2103 142 6063
spec 46965 127 46966
spec 46939 17 46967
spec 46935 5 46968
spec 46919 1 46969
mp 2097 46970 6063
mp 1240 46971 6063
mp 1944 46917 46972
intro 46973
intro 46974
gen 46975
intro 46976
gen 46977
gen 46978
gen 46979
gen 46980
mp 2122 46916 46981
intro 46982
mp 1951 14132 6063
intro 46984
mp 1959 46985 46868
intro 46986
mp 1950 46987 46876
intro 46988
mp 1962 46989 46884
intro 46990
mp 1210 46991 46889
intro 46992
mp 1965 46993 46897
intro 46994
mp 1208 46995 46905
intro 46996
mp 1968 46997 6063
intro 46998
intro 46999
intro 47000
gen 47001
gen 47002
gen 47003
gen 47004
mp 2115 46983 47005
intro 47006
intro 46972
gen 47008
intro 47009
gen 47010
gen 47011
gen 47012
gen 47013
mp 2110 47007 47014
intro 47015
= 1408 142
imp 2165 119
imp 14088 47018
imp 4294 1814
imp 47020 89
imp 47021 89
imp 393 47022
imp 47023 89
imp 47024 89
all 47025
imp 47026 89
imp 47027 89
all 47028
imp 47029 89
imp 4305 119
imp 47030 47031
all 47032
imp 4837 1459
imp 47034 89
imp 47035 89
imp 393 47036
imp 47037 89
imp 47038 89
all 47039
imp 47040 89
imp 47041 89
all 47042
imp 47043 89
imp 4848 119
imp 47044 47045
all 47046
all 47047
spec 1475 261 6063
spec 47048 127 47049
spec 47033 1 47050
spec 47019 5 47051
mp 1647 47052 6063
mp 14054 47053 6063
subst 2166 1 5 47054 6063
intro 47055
mp 2075 6063 6063
intro 47057
intro 47058
mp 2077 6063 47059
intro 47060
dne 47061
mp 2075 47056 47062
intro 47063
mp 2077 6063 29941
intro 47065
dne 47066
mp 1647 47064 47067
intro 47068
mp 2078 47069 6063
mp 47017 6063 47070
intro 47071
gen 47072
mp 2080 6063 47073
intro 47074
dne 47075
intro 47076
mp 2088 6063 6063
intro 47078
intro 47079
mp 2090 6063 47080
intro 47081
dne 47082
mp 2088 47077 47083
intro 47084
mp 2081 6063 6063
intro 47086
intro 47087
mp 2090 6063 47088
intro 47089
dne 47090
mp 2081 47085 47091
intro 47092
mp 2091 6063 6063
intro 47094
intro 47095
mp 2093 6063 47096
intro 47097
dne 47098
mp 2091 47093 47099
intro 47100
mp 1603 6063 6063
intro 47102
intro 47103
mp 2093 6063 47104
intro 47105
dne 47106
mp 1603 47101 47107
intro 47108
mp 2094 6063 6063
intro 47110
intro 47111
mp 2096 6063 47112
intro 47113
dne 47114
mp 2094 47109 47115
intro 47116
mp 1602 6063 6063
intro 47118
intro 47119
mp 2096 6063 47120
intro 47121
dne 47122
mp 1602 47117 47123
intro 47124
mp 2097 47125 6063
intro 47126
intro 47127
gen 47128
gen 47129
gen 47130
gen 47131
gen 47132
mp 2104 47016 47133
intro 47134
imp 2010 89
all 47136
spec 14888 5 14889
imp 3708 89
all 47139
imp 15401 89
all 47141
imp 47142 89
spec 1104 261 6063
spec 47143 142 47144
= 45270 261
imp 47146 89
all 47147
imp 47148 89
= 45270 2615
imp 47150 89
all 47151
imp 47152 89
* 9420 1
= 47154 163
imp 47155 89
all 47156
imp 47157 89
imp 47158 14431
imp 1951 47159
* 161 1
= 47161 2394
imp 47162 89
all 47163
imp 47164 89
imp 47165 1442
imp 554 47166
all 47167
spec 1995 5 6063
spec 47168 398 47169
spec 47160 17 47170
subst 43572 1408 142 6063 43577
subst 7378 1408 0 43575 47172
mp 2134 6063 47173
intro 47174
mp 2893 47171 47175
= 47154 5
imp 47177 89
all 47178
imp 47179 89
subst 47180 142 1408 47172 6063
mp 47153 47176 47181
mp 37891 6063 47182
intro 47183
= 45270 5
imp 47185 89
all 47186
imp 47187 89
= 47154 17
imp 47189 89
all 47190
imp 47191 89
imp 1442 47180
imp 47192 47193
* 29722 1
= 47195 17
imp 47196 89
all 47197
imp 47198 89
= 47195 5
imp 47200 89
all 47201
imp 47202 89
imp 1442 47203
imp 47199 47204
all 47205
spec 1985 399 6063
spec 47206 1 47207
spec 47194 142 47208
imp 6916 2151
all 47210
all 47211
= 29724 6922
imp 47213 89
all 47214
imp 47215 89
+ 6927 29722
= 17 47217
imp 47218 89
all 47219
imp 47220 89
imp 47221 89
imp 47216 47222
imp 47223 89
imp 47224 89
imp 47212 47225
imp 47226 89
imp 47227 89
imp 393 47228
imp 47229 89
imp 47230 89
all 47231
imp 47232 89
imp 47233 89
all 47234
imp 47235 89
= 260 398
imp 47237 89
all 47238
imp 47239 89
imp 8394 2736
all 47241
all 47242
* 261 1604
s 47244
+ 47245 1
= 47246 8400
imp 47247 89
all 47248
imp 47249 89
+ 8405 47244
= 17 47251
imp 47252 89
all 47253
imp 47254 89
imp 47255 89
imp 47250 47256
imp 47257 89
imp 47258 89
imp 47243 47259
imp 47260 89
imp 47261 89
imp 393 47262
imp 47263 89
imp 47264 89
all 47265
imp 47266 89
imp 47267 89
all 47268
imp 47269 89
imp 38055 47180
imp 47270 47271
imp 36916 47272
= 4948 496
imp 47274 89
all 47275
imp 47276 89
imp 3744 4798
all 47278
all 47279
imp 47280 29768
imp 47281 89
imp 47282 89
imp 393 47283
imp 47284 89
imp 47285 89
all 47286
imp 47287 89
imp 47288 89
all 47289
imp 47290 89
imp 5108 4798
all 47292
all 47293
imp 47294 5127
imp 47295 89
imp 47296 89
imp 393 47297
imp 47298 89
imp 47299 89
all 47300
imp 47301 89
imp 47302 89
all 47303
imp 47304 89
imp 47305 1442
imp 47291 47306
imp 47277 47307
all 47308
imp 8989 14505
all 47310
all 47311
imp 47312 29804
imp 47313 89
imp 47314 89
imp 393 47315
imp 47316 89
imp 47317 89
all 47318
imp 47319 89
imp 47320 89
all 47321
imp 47322 89
imp 14519 1442
imp 47323 47324
imp 29788 47325
all 47326
all 47327
imp 15602 1560
imp 47329 89
imp 47330 89
imp 393 47331
imp 47332 89
imp 47333 89
all 47334
imp 47335 89
imp 47336 89
all 47337
imp 47338 89
imp 15065 1442
imp 47339 47340
imp 147 47341
all 47342
all 47343
all 47344
spec 1578 398 6063
spec 47345 282 47346
spec 47328 261 47347
spec 47309 399 47348
spec 47273 1 47349
imp 12526 89
spec 46589 127 46590
mp 47351 47352 6063
mp 47240 47350 47353
imp 4423 1560
imp 47355 89
imp 47356 89
imp 393 47357
imp 47358 89
imp 47359 89
all 47360
imp 47361 89
imp 47362 89
all 47363
imp 47364 89
= 29880 8400
imp 47366 89
all 47367
imp 47368 89
+ 8405 29878
= 17 47370
imp 47371 89
all 47372
imp 47373 89
imp 47374 89
imp 47369 47375
imp 47376 89
imp 47377 89
imp 47243 47378
imp 47379 89
imp 47380 89
imp 393 47381
imp 47382 89
imp 47383 89
all 47384
imp 47385 89
imp 47386 89
all 47387
imp 47388 89
imp 2750 47389
imp 1062 4798
all 47391
all 47392
* 127 1739
s 47394
+ 47395 1
= 47396 1071
imp 47397 89
all 47398
imp 47399 89
+ 1076 47394
= 17 47401
imp 47402 89
all 47403
imp 47404 89
imp 47405 89
imp 47400 47406
imp 47407 89
imp 47408 89
imp 47393 47409
imp 47410 89
imp 47411 89
imp 393 47412
imp 47413 89
imp 47414 89
all 47415
imp 47416 89
imp 47417 89
all 47418
imp 47419 89
imp 5354 47420
all 47421
spec 1099 398 6063
spec 47422 127 47423
spec 47390 5 47424
mp 47365 47425 6063
mp 47236 47354 47426
mp 3708 47427 6063
mp 47188 47209 47428
imp 38055 2595
spec 47430 1 6063
mp 3708 47431 6063
mp 738 47429 47432
mp 47149 47184 47433
intro 47434
imp 2750 2166
spec 47436 5 6063
mp 47365 47437 6063
mp 47017 47435 47438
mp 89 6063 47439
intro 47440
gen 47441
mp 47140 47145 47442
intro 47443
dne 47444
mp 89 6063 47445
intro 47446
gen 47447
mp 47137 47138 47448
intro 47449
dne 47450
intro 47451
dne 47452
intro 47453
mp 2060 6063 47454
imp 4434 89
all 47456
spec 47143 17 47144
imp 1442 1956
imp 45883 47459
all 47460
spec 1985 5 6063
spec 47461 1 47462
spec 1983 142 47463
imp 3697 1814
imp 47465 89
imp 47466 89
imp 393 47467
imp 47468 89
imp 47469 89
all 47470
imp 47471 89
imp 47472 89
all 47473
imp 47474 89
imp 38044 1779
imp 47476 89
imp 47477 89
imp 393 47478
imp 47479 89
imp 47480 89
all 47481
imp 47482 89
imp 47483 89
all 47484
imp 47485 89
imp 2750 559
imp 47486 47487
imp 12530 47488
= 4773 398
imp 47490 89
all 47491
imp 47492 89
imp 47294 5434
imp 47494 89
imp 47495 89
imp 393 47496
imp 47497 89
imp 47498 89
all 47499
imp 47500 89
imp 47501 89
all 47502
imp 47503 89
imp 27431 1442
imp 47504 47505
imp 47493 47506
all 47507
imp 3274 14505
all 47509
all 47510
imp 47511 3294
imp 47512 89
imp 47513 89
imp 393 47514
imp 47515 89
imp 47516 89
all 47517
imp 47518 89
imp 47519 89
all 47520
imp 47521 89
imp 47522 47324
imp 9506 47523
all 47524
all 47525
spec 47345 261 47346
spec 47526 127 47527
spec 47508 5 47528
spec 47489 1 47529
mp 12526 47530 6063
mp 47475 47531 6063
mp 4434 47532 6063
mp 1442 47464 47533
spec 736 17 6063
spec 47436 1 6063
mp 4434 47536 6063
mp 2075 47535 47537
intro 47538
mp 738 47534 47539
mp 44754 6063 47540
intro 47541
gen 47542
mp 47457 47458 47543
intro 47544
dne 47545
intro 47546
gen 47547
intro 47548
mp 2061 47455 47549
intro 47550
intro 47551
intro 47552
intro 47553
intro 47554
gen 47555
gen 47556
gen 47557
gen 47558
gen 47559
mp 2073 47135 47560
intro 47561
spec 669 1 6063
= 142 208
imp 47564 89
all 47565
spec 213 127 6063
mp 554 47567 6063
= 163 17
* 163 208
= 47570 235
* 161 208
* 127 208
= 47572 47573
= 161 127
imp 47574 47575
* 1499 208
= 47577 236
= 1499 5
imp 47578 47579
all 47580
spec 244 163 6063
spec 47581 17 47582
spec 47576 1 47583
= 47161 555
* 161 261
= 47586 1
* 2815 17
= 47588 1
= 2013 10704
spec 66 142 6063
spec 47590 17 47591
subst 47589 161 2610 47592 6063
= 1 47588
* 43406 17
= 47595 1
* 142 2605
= 47597 1
* 1127 142
spec 42740 142 42741
= 47586 10704
refl 43626
law 47602
subst 47601 163 1127 39797 47603
= 1 47586
* 142 70
= 47161 47606
spec 42727 5 42728
spec 47607 142 47608
subst 47605 43626 43617 47609 47603
subst 47598 43626 47599 47604 47610
subst 47598 47599 42686 47600 47611
* 142 9256
= 47613 1952
spec 47590 5 47591
refl 43637
law 47616
subst 47614 2394 1168 47615 47617
* 43406 1
* 142 2013
= 47619 47620
spec 42727 142 42728
spec 47621 5 47622
subst 47596 43637 43617 47618 47623
subst 47596 43617 42686 47612 47624
= 47588 2074
spec 47590 127 47591
refl 43602
law 47628
subst 47626 2487 35351 47627 47629
subst 47589 43614 42686 47625 47630
subst 47594 43602 42686 47631 47629
subst 47587 47599 42686 47600 47604
subst 47587 42686 43602 47632 47633
subst 47587 43602 2610 47593 47634
subst 47585 142 208 6063 47635
mp 47571 47584 47636
mp 47569 6063 47637
intro 47638
gen 47639
mp 47566 47568 47640
intro 47641
dne 47642
mp 1439 47563 47643
intro 47644
mp 671 6063 47645
intro 47646
gen 47647
mp 1990 6063 47648
intro 47649
dne 47650
intro 47651
intro 47652
gen 47653
gen 47654
gen 47655
mp 1996 47562 47656
intro 47657
= 13422 17
spec 45906 59 6063
* 261 69
= 47661 1
* 9256 5
= 47663 1
= 47663 64
refl 13421
law 47666
subst 47665 2394 127 6063 47667
subst 47664 555 17 6063 47668
= 1 47663
* 261 70
= 43471 47671
* 14807 1
* 398 59
= 47673 47674
all 47675
spec 86 142 6063
spec 47676 5 47677
spec 47672 1 47678
subst 47670 13421 13422 47679 47667
subst 47662 13421 17 47669 47680
mp 47659 47660 47681
intro 47682
mp 45908 6063 47683
intro 47684
gen 47685
mp 670 6063 47686
intro 47687
dne 47688
mp 45883 6063 47689
intro 47690
gen 47691
mp 670 6063 47692
intro 47693
dne 47694
intro 47695
intro 47696
gen 47697
gen 47698
gen 47699
mp 1986 47658 47700
intro 47701
imp 1126 1945
imp 47703 89
imp 47704 89
all 47705
imp 47706 89
imp 1951 3841
imp 471 47708
imp 47709 89
imp 47707 47710
imp 47711 89
imp 47712 89
imp 37816 47713
imp 47714 89
imp 47715 89
imp 1111 47716
imp 47717 89
imp 47718 89
all 47719
imp 47720 89
imp 466 47721
imp 467 1110
imp 47723 89
imp 47722 47724
imp 47725 89
spec 1977 0 6063
mp 466 6063 6063
intro 47728
dne 47729
intro 47730
mp 47722 6063 47731
mp 47723 47732 28982
intro 47733
mp 47726 47727 47734
intro 47735
mp 1979 6063 47736
intro 47737
imp 574 89
all 47739
spec 1975 1 6063
spec 1974 5 47741
imp 3571 89
all 47743
imp 47744 89
spec 47743 1 6063
mp 575 6063 29979
mp 482 6063 6063
intro 47748
dne 47749
intro 47750
mp 577 47747 47751
intro 47752
mp 580 47746 47753
intro 47754
mp 47745 6063 47755
intro 47756
gen 47757
mp 47740 47742 47758
intro 47759
dne 47760
mp 1979 6063 47761
intro 47762
mp 467 47738 47763
intro 47764
dne 47765
gen 47766
gen 47767
mp 1981 47702 47768
intro 47769
imp 37787 89
all 47771
imp 47772 89
spec 1975 5 6063
spec 47773 1 47774
imp 3522 89
all 47776
imp 47777 89
imp 2245 89
all 47779
imp 47780 89
spec 47779 5 6063
spec 3503 1 6063
mp 1968 47783 6063
intro 47784
mp 3505 47782 47785
intro 47786
mp 47781 6063 47787
intro 47788
gen 47789
mp 1970 6063 47790
intro 47791
dne 47792
mp 47778 6063 47793
intro 47794
gen 47795
mp 1973 47775 47796
intro 47797
dne 47798
gen 47799
gen 47800
mp 1976 47770 47801
intro 47802
imp 255 47773
all 47804
all 47805
imp 22594 47773
imp 5870 89
all 47808
imp 47809 89
imp 255 47810
all 47811
spec 47812 208 6063
spec 47807 1 47813
mp 22590 47814 22761
gen 47815
intro 47816
all 47807
imp 47805 47818
all 47819
imp 22771 1974
all 47821
ind 47805
mp 47822 47823 22790
imp 486 89
imp 37830 3450
imp 47826 89
imp 47827 89
all 47828
imp 47829 89
imp 47830 3458
imp 47831 89
imp 47832 89
imp 28911 47833
imp 47834 89
imp 47835 89
imp 37815 47836
imp 47837 89
imp 47838 89
all 47839
imp 47840 89
spec 47771 0 6063
imp 486 1110
imp 37983 435
imp 47844 89
imp 47845 89
imp 393 47846
imp 47847 89
imp 47848 89
all 47849
imp 47850 89
imp 47851 89
all 47852
imp 47853 89
= 64 5
imp 47855 89
imp 47854 47856
imp 47857 89
imp 47858 89
all 47859
imp 47860 89
imp 207 560
imp 553 47862
imp 47863 89
imp 47861 47864
imp 47865 89
imp 47866 89
imp 1112 47867
imp 47868 89
imp 47869 89
imp 47843 47870
imp 47871 89
spec 47839 1 6063
mp 47843 6063 28982
imp 1115 639
imp 47875 89
imp 47876 89
imp 393 47877
imp 47878 89
imp 47879 89
all 47880
imp 47881 89
imp 47882 89
all 47883
imp 47884 89
imp 56 89
imp 47885 47886
imp 47887 89
spec 47859 51 6063
spec 650 17 6063
mp 47885 6063 47890
mp 56 47891 8161
intro 47892
mp 47888 47889 47893
intro 47894
mp 47861 6063 47895
mp 47863 47896 38008
intro 47897
mp 47866 44613 47898
intro 47899
mp 47869 47874 47900
intro 47901
mp 47872 47873 47902
intro 47903
mp 47841 47842 47904
intro 47905
mp 47773 6063 47906
intro 47907
imp 2210 544
imp 47909 89
imp 47910 89
all 47911
imp 47912 89
imp 554 2222
imp 2176 47914
imp 47915 89
imp 47913 47916
imp 47917 89
imp 47918 89
imp 490 47919
imp 47920 89
imp 47921 89
imp 2195 47922
imp 47923 89
imp 47924 89
all 47925
imp 47926 89
imp 47927 89
all 47928
imp 47929 89
imp 5761 89
all 47931
imp 47932 89
imp 785 47933
spec 47934 1 6063
= 7108 17
imp 47936 89
all 47937
imp 47938 89
= 7 380
imp 47940 89
all 47941
imp 47942 89
= 184 7739
imp 47944 89
all 47945
imp 47946 89
= 7740 5
imp 47948 89
all 47949
imp 47950 89
imp 47951 201
imp 47947 47952
s 55
spec 22780 47954 22781
spec 47953 5 47955
= 208 47954
= 6 1
imp 47958 201
spec 125 208 6063
spec 47959 47954 47960
= 1 380
= 380 1
= 1 25597
= 25597 1
s 28994
= 30779 208
refl 47966
law 47968
subst 47967 28994 1 30011 47969
addS 1 0
law 47971
subst 47965 47966 208 47970 47972
refl 4244
law 47974
subst 47964 4244 208 47973 47975
= 380 208
refl 47954
law 47978
subst 47977 55 1 8161 47979
subst 47963 208 4244 47976 47980
subst 47963 4244 246 25768 47981
subst 47962 47954 246 47982 47979
subst 47958 4244 246 25768 47976
subst 47958 246 47954 47983 47984
mp 47957 47961 47985
mp 47943 47956 47986
= 2497 17
imp 47988 89
all 47989
imp 47990 89
= 7108 2394
imp 47992 89
all 47993
imp 47994 89
= 7740 9256
imp 47996 89
all 47997
imp 47998 89
imp 12852 47951
imp 47999 48000
+ 41203 1
= 48002 17
imp 48003 89
all 48004
imp 48005 89
= 48002 5
imp 48007 89
all 48008
imp 48009 89
imp 123 48010
imp 48006 48011
all 48012
spec 140 47954 6063
spec 48013 555 48014
spec 48001 5 48015
= 7740 2362
imp 48017 89
all 48018
imp 48019 89
imp 123 48020
imp 655 48021
imp 1596 48022
= 7740 14807
imp 48024 89
all 48025
imp 48026 89
imp 123 48027
imp 655 48028
imp 2176 48029
all 48030
spec 24526 127 24527
spec 48031 1 48032
spec 48023 1 48033
imp 1207 89
spec 17258 51 17259
mp 48035 48036 6063
mp 1203 48034 48037
= 1952 0
mul0 127
law 48040
subst 48039 0 1 26915 48041
subst 2502 555 0 48042 43530
mp 487 6063 48043
intro 48044
mp 206 48045 44563
intro 48046
mp 16233 44562 48047
mp 659 48038 48048
spec 107 1 6063
mp 107 48049 48050
mp 47995 48016 48051
imp 12547 12852
spec 125 555 6063
spec 48053 5 48054
mp 556 48055 6063
mp 47991 48052 48056
mp 47939 47987 48057
mp 255 47935 48058
imp 2968 89
all 48060
imp 48061 89
imp 41392 89
all 48063
imp 48064 89
imp 41455 89
all 48066
imp 48067 89
= 282 0
imp 4777 48069
imp 2711 48069
imp 8394 4798
all 48072
all 48073
imp 48074 8414
imp 48075 89
imp 48076 89
imp 393 48077
imp 48078 89
imp 48079 89
all 48080
imp 48081 89
imp 48082 89
all 48083
imp 48084 89
imp 48085 2918
imp 48086 89
imp 48087 89
all 48088
imp 48089 89
imp 48090 41381
imp 48091 89
imp 48092 89
imp 48071 48093
imp 48094 89
imp 48095 89
imp 48070 48096
imp 48097 89
imp 48098 89
all 48099
imp 48100 89
spec 48066 183 6063
= 183 0
imp 2717 48103
imp 2134 48103
imp 6916 2736
all 48106
all 48107
imp 48108 6936
imp 48109 89
imp 48110 89
imp 393 48111
imp 48112 89
imp 48113 89
all 48114
imp 48115 89
imp 48116 89
all 48117
imp 48118 89
imp 48119 38924
imp 48120 89
imp 48121 89
all 48122
imp 48123 89
imp 2177 2763
imp 2699 48125
imp 48126 89
imp 48124 48127
imp 48128 89
imp 48129 89
imp 48105 48130
imp 48131 89
imp 48132 89
imp 48104 48133
imp 48134 89
spec 48099 5 6063
mp 2717 6063 6063
intro 48137
dne 48138
intro 48139
mp 48104 6063 48140
mp 2134 6063 6063
intro 48142
dne 48143
intro 48144
mp 48105 6063 48145
imp 40467 2151
all 48147
all 48148
= 14704 40472
imp 48150 89
all 48151
imp 48152 89
+ 40477 14702
= 17 48154
imp 48155 89
all 48156
imp 48157 89
imp 48158 89
imp 48153 48159
imp 48160 89
imp 48161 89
imp 48149 48162
imp 48163 89
imp 48164 89
imp 393 48165
imp 48166 89
imp 48167 89
all 48168
imp 48169 89
imp 48170 89
all 48171
imp 48172 89
* 35664 5
= 48174 142
imp 48175 89
imp 48173 48176
imp 48177 89
spec 48122 35664 6063
= 29880 6922
imp 48180 89
all 48181
imp 48182 89
+ 6927 29878
= 17 48184
imp 48185 89
all 48186
imp 48187 89
imp 48188 89
imp 48183 48189
imp 48190 89
imp 48191 89
imp 48108 48192
imp 48193 89
imp 48194 89
imp 393 48195
imp 48196 89
imp 48197 89
all 48198
imp 48199 89
imp 48200 89
all 48201
imp 48202 89
imp 2790 48203
spec 47422 17 47423
spec 48204 1 48205
mp 2210 48206 6063
mp 48173 6063 48207
* 1027 17
= 48209 1
* 398 64
* 491 1408
= 48212 1
= 48212 2758
refl 48211
law 48215
subst 48214 64 127 6063 48216
subst 48213 9219 142 6063 48217
* 1 399
= 1 48212
* 1 14807
* 5 4575
= 48222 59
refl 48221
law 48224
subst 48223 14807 399 30578 48225
spec 45122 5 45123
* 2178 5
* 4589 17
= 48229 2074
refl 48228
law 48231
subst 48230 2178 35664 45128 48232
= 1 48229
spec 45135 5 45141
subst 48234 48228 48211 48235 48232
subst 48213 48228 48174 48233 48236
subst 48213 48174 48221 48227 48237
subst 48213 48221 48219 48226 48238
subst 48220 48211 48219 48239 48216
subst 48210 48221 48219 48226 48227
subst 48210 48219 48211 48240 48241
subst 48210 48211 142 48218 48242
mp 48175 48208 48243
intro 48244
mp 48178 48179 48245
intro 48246
mp 48124 6063 48247
= 2758 0
subst 3589 127 0 6063 7500
mul0 398
law 48251
subst 48249 0 127 48250 48252
= 1 9229
refl 9219
law 48255
subst 48254 9219 142 6063 48256
subst 7378 9219 0 48253 48257
mp 2134 6063 48258
intro 48259
mp 554 32306 48260
intro 48261
intro 48262
mp 48126 48248 48263
intro 48264
mp 48129 48146 48265
intro 48266
mp 48132 48141 48267
intro 48268
mp 48135 48136 48269
intro 48270
mp 48101 48102 48271
intro 48272
intro 48273
mp 1944 6063 6063
intro 48275
intro 48276
mp 5852 6063 48277
intro 48278
dne 48279
mp 1944 48274 48280
intro 48281
mp 2210 6063 6063
intro 48283
intro 48284
mp 5852 6063 48285
intro 48286
dne 48287
mp 2210 48282 48288
intro 48289
mp 5853 48290 6063
mp 48068 6063 48291
intro 48292
gen 48293
mp 5855 6063 48294
intro 48295
dne 48296
intro 48297
mp 5858 6063 6063
intro 48299
intro 48300
mp 5860 6063 48301
intro 48302
dne 48303
mp 5858 48298 48304
intro 48305
mp 5856 6063 6063
intro 48307
intro 48308
mp 5860 6063 48309
intro 48310
dne 48311
mp 5856 48306 48312
intro 48313
mp 5861 6063 6063
intro 48315
intro 48316
mp 5863 6063 48317
intro 48318
dne 48319
mp 5861 48314 48320
intro 48321
mp 5863 6063 29235
intro 48323
dne 48324
mp 1210 48322 48325
intro 48326
mp 5864 6063 6063
intro 48328
intro 48329
mp 5866 6063 48330
intro 48331
dne 48332
mp 5864 48327 48333
intro 48334
mp 2195 6063 6063
intro 48336
intro 48337
mp 5866 6063 48338
intro 48339
dne 48340
mp 2195 48335 48341
intro 48342
mp 5867 48343 6063
mp 48065 6063 48344
intro 48345
gen 48346
mp 5869 6063 48347
intro 48348
dne 48349
mp 48062 6063 48350
intro 48351
gen 48352
mp 47809 48059 48353
intro 48354
dne 48355
mp 47930 6063 48356
intro 48357
gen 48358
mp 558 6063 48359
intro 48360
dne 48361
mp 47773 6063 48362
intro 48363
mp 560 47908 48364
intro 48365
dne 48366
mp 47773 6063 48367
intro 48368
mp 206 6063 6063
intro 48370
dne 48371
intro 48372
intro 48373
mp 47863 47896 48374
intro 48375
mp 47866 44613 48376
intro 48377
mp 47869 47874 48378
intro 48379
mp 47872 47873 48380
intro 48381
mp 47841 47842 48382
intro 48383
mp 47773 6063 48384
intro 48385
mp 207 48369 48386
intro 48387
dne 48388
mp 47773 6063 48389
intro 48390
imp 906 454
imp 1203 48392
spec 36076 17 36077
spec 48393 51 48394
mp 553 48395 6063
mp 486 48396 6063
mp 36070 36071 48397
intro 48398
dne 48399
intro 48400
intro 48401
mp 47863 47896 48402
intro 48403
mp 47866 44613 48404
intro 48405
mp 47869 47874 48406
intro 48407
mp 47872 47873 48408
intro 48409
mp 47841 47842 48410
intro 48411
mp 47773 6063 48412
intro 48413
mp 47825 48391 48414
intro 48415
dne 48416
intro 48417
imp 2456 47933
spec 48419 1 6063
mp 785 48420 26660
intro 48421
gen 48422
mp 47812 48418 48423
intro 48424
gen 48425
intro 48426
gen 48427
mp 47820 47824 48428
mp 47806 47817 48429
gen 48430
mp 1976 47803 48431
intro 48432
imp 3043 89
all 48434
imp 48435 89
imp 1942 48436
all 48437
imp 3030 89
all 48439
imp 48440 89
ind 1942
spec 48439 51 6063
mp 1892 48443 6063
intro 48444
mp 48441 48442 48445
imp 40521 89
all 48447
imp 48448 89
spec 48447 58 6063
* 262 127
s 48451
+ 48452 1
= 48453 40472
imp 48454 89
all 48455
imp 48456 89
+ 40477 48451
= 17 48458
imp 48459 89
all 48460
imp 48461 89
imp 48462 89
imp 48457 48463
imp 48464 89
imp 48465 89
imp 40470 48466
imp 48467 89
imp 48468 89
imp 393 48469
imp 48470 89
imp 48471 89
all 48472
imp 48473 89
imp 48474 89
all 48475
imp 48476 89
imp 3057 48477
spec 1938 5 6063
spec 48478 1 48479
mp 1906 48480 6063
mp 1936 48450 48481
intro 48482
mp 48449 6063 48483
intro 48484
gen 48485
mp 1941 6063 48486
intro 48487
dne 48488
intro 48489
gen 48490
mp 48438 48446 48491
mp 1943 48433 48492
intro 48493
* 262 142
s 48495
+ 48496 1
= 48497 40472
imp 48498 89
all 48499
imp 48500 89
+ 40477 48495
= 17 48502
imp 48503 89
all 48504
imp 48505 89
imp 48506 89
imp 48501 48507
imp 48508 89
imp 48509 89
imp 40470 48510
imp 48511 89
imp 48512 89
imp 393 48513
imp 48514 89
imp 48515 89
all 48516
imp 48517 89
imp 48518 89
all 48519
imp 48520 89
* 1058 261
s 48522
+ 48523 1
= 48524 6922
imp 48525 89
all 48526
imp 48527 89
+ 6927 48522
= 17 48529
imp 48530 89
all 48531
imp 48532 89
imp 48533 89
imp 48528 48534
imp 48535 89
imp 48536 89
imp 32460 48537
imp 48538 89
imp 48539 89
imp 393 48540
imp 48541 89
imp 48542 89
all 48543
imp 48544 89
imp 48545 89
all 48546
imp 48547 89
= 7 747
imp 48549 89
all 48550
imp 48551 89
* 1 747
+ 48553 5
= 398 48554
imp 48555 89
all 48556
imp 48557 89
imp 48558 89
imp 48552 48559
imp 48560 89
imp 48561 328
imp 6916 48562
all 48563
all 48564
imp 48565 89
imp 48536 48566
imp 48567 89
imp 48568 89
all 48569
imp 48570 89
imp 48571 89
all 48572
imp 873 328
imp 8394 48574
all 48575
all 48576
imp 48577 89
imp 8413 48578
imp 48579 89
imp 48580 89
all 48581
imp 48582 89
imp 48583 89
all 48584
imp 48585 89
* 282 17
= 992 961
imp 48588 89
all 48589
imp 48590 89
imp 48591 89
imp 959 48592
imp 48593 89
imp 48594 328
imp 953 48595
all 48596
all 48597
imp 48598 89
imp 949 48599
imp 48600 89
imp 48601 89
all 48602
imp 48603 89
imp 48604 89
all 48605
imp 48606 89
all 48607
all 48608
spec 984 5 6063
spec 48609 1 48610
spec 982 282 48611
spec 48586 48587 48612
* 2026 398
s 48614
+ 48615 1
= 48616 8400
imp 48617 89
all 48618
imp 48619 89
+ 8405 48614
= 17 48621
imp 48622 89
all 48623
imp 48624 89
imp 48625 89
imp 48620 48626
imp 48627 89
imp 48628 89
imp 40590 48629
imp 48630 89
imp 48631 89
imp 393 48632
imp 48633 89
imp 48634 89
all 48635
imp 48636 89
imp 48637 89
all 48638
imp 48639 89
* 1798 491
s 48641
+ 48642 1
= 48643 3750
imp 48644 89
all 48645
imp 48646 89
+ 3755 48641
= 17 48648
imp 48649 89
all 48650
imp 48651 89
imp 48652 89
imp 48647 48653
imp 48654 89
imp 48655 89
imp 3747 48656
imp 48657 89
imp 48658 89
imp 393 48659
imp 48660 89
imp 48661 89
all 48662
imp 48663 89
imp 48664 89
all 48665
imp 48666 89
= 127 386
imp 48668 89
all 48669
imp 48670 89
imp 48671 89
imp 384 48672
imp 48673 89
= 261 1751
imp 48675 89
all 48676
imp 48677 89
imp 48678 89
imp 1750 48679
imp 48680 89
imp 40780 48681
imp 8394 48682
all 48683
all 48684
= 127 48621
imp 48686 89
all 48687
imp 48688 89
imp 48689 89
imp 48620 48690
imp 48691 89
imp 48692 89
imp 48685 48693
imp 48694 89
imp 48695 89
imp 48674 48696
imp 48697 89
imp 48698 89
all 48699
imp 48700 89
spec 48665 5 6063
spec 48699 1 6063
= 378 41203
imp 48704 89
all 48705
imp 48706 89
+ 41208 51
= 142 48708
imp 48709 89
all 48710
imp 48711 89
imp 48712 89
imp 48707 48713
imp 48714 89
= 246 1058
imp 48716 89
all 48717
imp 48718 89
imp 6998 41199
imp 34318 48720
spec 48564 0 6063
spec 48721 51 48722
spec 250 261 6063
mp 48719 48723 48724
mp 48715 48725 6063
mp 393 6063 48726
= 5 491
imp 48728 89
* 402 261
s 48730
= 1746 48731
imp 48732 89
all 48733
imp 48734 89
* 1 48731
+ 48736 1744
= 398 48737
imp 48738 89
all 48739
imp 48740 89
imp 48741 89
imp 48735 48742
imp 48743 89
+ 402 1
= 48745 1798
imp 48746 89
all 48747
imp 48748 89
= 1367 1763
imp 48750 89
all 48751
imp 48752 89
* 1366 398
s 48754
= 7 48755
imp 48756 89
all 48757
imp 48758 89
* 1 48755
+ 48760 5
= 491 48761
imp 48762 89
all 48763
imp 48764 89
imp 48765 89
imp 48759 48766
imp 48767 89
* 1366 142
s 48769
= 7 48770
imp 48771 89
all 48772
imp 48773 89
* 1 48770
+ 48775 5
= 261 48776
imp 48777 89
all 48778
imp 48779 89
imp 48780 89
imp 48774 48781
imp 48782 89
imp 48768 48783
imp 48753 48784
imp 968 48561
imp 3744 48786
all 48787
spec 48788 6 6063
spec 48785 58 48789
= 1367 6
imp 48791 89
all 48792
imp 48793 89
imp 5711 48794
spec 190 6 6063
spec 48795 491 48796
mp 1541 48797 6063
mp 48749 48790 48798
* 282 398
s 48800
= 7 48801
imp 48802 89
all 48803
imp 48804 89
* 1 48801
+ 48806 5
= 491 48807
imp 48808 89
all 48809
imp 48810 89
imp 48811 89
imp 48805 48812
imp 48813 89
= 40886 48755
imp 48815 89
all 48816
imp 48817 89
+ 48760 7595
= 491 48819
imp 48820 89
all 48821
imp 48822 89
imp 48823 89
imp 48818 48824
imp 48825 89
imp 48814 48826
imp 29132 48827
* 402 491
s 48829
= 1746 48830
imp 48831 89
all 48832
imp 48833 89
* 1 48830
+ 48835 1744
= 496 48836
imp 48837 89
all 48838
imp 48839 89
imp 48840 89
imp 48834 48841
imp 48842 89
imp 968 48843
imp 1794 48844
all 48845
spec 48846 5 6063
spec 48828 1 48847
mp 1541 48848 6063
all 48788
imp 8989 1002
all 48851
all 48852
= 422 1763
imp 48854 89
all 48855
imp 48856 89
imp 369 48814
imp 48857 48858
imp 48853 48859
imp 7247 968
imp 9061 48861
all 48862
all 48863
imp 48561 968
imp 3744 48865
imp 48864 48866
all 48867
imp 8373 1001
imp 858 48869
all 48870
all 48871
imp 873 1001
imp 1009 48873
imp 48872 48874
all 48875
all 48876
* 183 1739
s 48878
= 7 48879
imp 48880 89
all 48881
imp 48882 89
* 1 48879
+ 48884 5
= 2720 48885
imp 48886 89
all 48887
imp 48888 89
imp 48889 89
imp 48883 48890
imp 48891 89
= 1604 866
imp 48893 89
all 48894
imp 48895 89
imp 48896 89
imp 864 48897
imp 48898 89
imp 48892 48899
imp 858 48900
all 48901
all 48902
= 496 914
imp 48904 89
all 48905
imp 48906 89
imp 48907 89
imp 912 48908
imp 48909 89
imp 48910 7247
imp 1009 48911
imp 48903 48912
all 48913
all 48914
all 48915
imp 8908 873
imp 858 48917
all 48918
all 48919
imp 1016 8373
imp 1009 48921
imp 48920 48922
all 48923
all 48924
all 48925
all 48926
= 3137 994
imp 48928 89
all 48929
imp 48930 89
imp 48931 89
imp 991 48932
imp 48933 89
imp 48934 873
imp 858 48935
all 48936
all 48937
= 2720 866
imp 48939 89
all 48940
imp 48941 89
imp 48942 89
imp 864 48943
imp 48944 89
imp 1016 48945
imp 1009 48946
imp 48938 48947
all 48948
all 48949
all 48950
all 48951
all 48952
spec 1025 261 6063
spec 48953 142 48954
spec 48927 127 48955
spec 48916 17 48956
spec 48877 2026 48957
spec 48868 5 48958
spec 48860 1 48959
mp 48850 48960 6063
mp 6916 48961 6063
mp 328 48962 6063
mp 48561 48849 48963
mp 48744 48799 48964
intro 48965
= 25 496
imp 48967 89
all 48968
imp 48969 89
imp 2503 5711
imp 136 48971
spec 225 5 6063
spec 48972 491 48973
spec 26656 491 26657
mp 6916 48975 6063
mp 48970 48974 48976
mp 48729 48977 6063
mp 1541 48966 48978
mp 1758 6063 48979
intro 48980
* 6 17
s 48982
+ 48983 1
* 36482 142
s 48985
= 48984 48986
imp 48987 89
all 48988
imp 48989 89
* 1 48986
+ 48991 48982
= 261 48992
imp 48993 89
all 48994
imp 48995 89
imp 48996 89
imp 48990 48997
imp 48998 89
subst 476 5 491 6063 17110
+ 1765 1
* 6675 142
s 49002
= 49001 49003
imp 49004 89
all 49005
imp 49006 89
* 1 49003
+ 49008 1764
= 261 49009
imp 49010 89
all 49011
imp 49012 89
imp 49013 89
imp 49007 49014
imp 49015 89
s 38103
= 7 49017
imp 49018 89
all 49019
imp 49020 89
* 1 49017
+ 49022 5
= 142 49023
imp 49024 89
all 49025
imp 49026 89
imp 49027 89
imp 49021 49028
imp 49029 89
= 3088 49017
imp 49031 89
all 49032
imp 49033 89
+ 49022 491
= 142 49035
imp 49036 89
all 49037
imp 49038 89
imp 49039 89
imp 49034 49040
imp 49041 89
= 4853 38501
imp 49043 89
all 49044
imp 49045 89
* 1 38501
+ 49047 496
= 261 49048
imp 49049 89
all 49050
imp 49051 89
imp 49052 89
imp 49046 49053
imp 49054 89
= 7 38501
imp 49056 89
all 49057
imp 49058 89
+ 49047 5
= 261 49060
imp 49061 89
all 49062
imp 49063 89
imp 49064 89
imp 49059 49065
imp 49066 89
imp 49067 11395
imp 49055 49068
s 38209
= 184 49070
imp 49071 89
all 49072
imp 49073 89
* 1 49070
+ 49075 17
= 398 49076
imp 49077 89
all 49078
imp 49079 89
imp 49080 89
imp 49074 49081
imp 49082 89
= 7 49070
imp 49084 89
all 49085
imp 49086 89
+ 49075 5
= 398 49088
imp 49089 89
all 49090
imp 49091 89
imp 49092 89
imp 49087 49093
imp 49094 89
imp 49095 119
imp 49083 49096
all 49097
= 184 48801
imp 49099 89
all 49100
imp 49101 89
+ 48806 17
= 491 49103
imp 49104 89
all 49105
imp 49106 89
imp 49107 89
imp 49102 49108
imp 49109 89
imp 48814 119
imp 49110 49111
all 49112
all 49113
= 496 350
imp 49115 89
all 49116
imp 49117 89
imp 49118 89
imp 348 49119
imp 49120 89
= 496 362
imp 49122 89
all 49123
imp 49124 89
imp 49125 89
imp 361 49126
imp 49127 89
imp 49128 119
imp 49121 49129
all 49130
all 49131
all 49132
spec 375 127 6063
spec 49133 17 49134
spec 49114 491 49135
spec 49098 398 49136
spec 49069 1 49137
* 1798 261
s 49139
= 3088 49140
imp 49141 89
all 49142
imp 49143 89
* 1 49140
+ 49145 491
= 398 49146
imp 49147 89
all 49148
imp 49149 89
imp 49150 89
imp 49144 49151
imp 49152 89
= 4853 1798
imp 49154 89
all 49155
imp 49156 89
= 8753 1763
imp 49158 89
all 49159
imp 49160 89
* 1763 398
s 49162
= 7 49163
imp 49164 89
all 49165
imp 49166 89
* 1 49163
+ 49168 5
= 491 49169
imp 49170 89
all 49171
imp 49172 89
imp 49173 89
imp 49167 49174
imp 49175 89
imp 49176 49067
imp 49161 49177
spec 48788 491 6063
spec 49178 398 49179
spec 107 2026 6063
mp 49157 49180 49181
mp 49153 49182 6063
mp 49042 49138 49183
= 184 787
imp 49185 89
all 49186
imp 49187 89
* 1 787
+ 49189 17
= 261 49190
imp 49191 89
all 49192
imp 49193 89
imp 49194 89
imp 49188 49195
imp 49196 89
subst 49197 5 491 6063 6063
mp 49030 49184 49198
subst 49016 398 1 49199 6063
subst 48999 491 5 49000 49200
mp 1758 6063 49201
intro 49202
mp 48729 48981 49203
intro 49204
dne 49205
intro 49206
intro 49207
gen 49208
gen 49209
mp 32460 6063 49210
mp 48536 49211 6063
intro 49212
mp 48539 48727 49213
intro 49214
mp 48542 48703 49215
intro 49216
mp 48701 48702 49217
intro 49218
intro 49219
mp 48565 6063 6063
intro 49221
intro 49222
mp 48567 6063 49223
intro 49224
dne 49225
mp 48565 49220 49226
intro 49227
mp 48536 6063 6063
intro 49229
intro 49230
mp 48567 6063 49231
intro 49232
dne 49233
mp 48536 49228 49234
intro 49235
mp 48568 49236 6063
mp 48667 6063 49237
intro 49238
gen 49239
mp 48570 6063 49240
intro 49241
dne 49242
mp 48640 6063 49243
intro 49244
gen 49245
mp 48573 48613 49246
intro 49247
dne 49248
intro 49249
mp 949 6063 6063
intro 49251
intro 49252
mp 1896 6063 49253
intro 49254
dne 49255
mp 949 49250 49256
intro 49257
mp 1895 6063 6063
intro 49259
intro 49260
mp 1896 6063 49261
intro 49262
dne 49263
mp 1895 49258 49264
intro 49265
mp 1897 6063 6063
intro 49267
intro 49268
mp 1899 6063 49269
intro 49270
dne 49271
mp 1897 49266 49272
intro 49273
mp 1899 6063 41150
intro 49275
dne 49276
mp 393 49274 49277
intro 49278
mp 1900 49279 6063
mp 48548 6063 49280
intro 49281
gen 49282
mp 1902 6063 49283
intro 49284
dne 49285
mp 48521 6063 49286
intro 49287
gen 49288
mp 1905 6063 49289
intro 49290
dne 49291
intro 49292
gen 49293
gen 49294
mp 1939 48494 49295
intro 49296
= 51 386
imp 49298 89
all 49299
imp 49300 89
imp 49301 89
imp 384 49302
imp 49303 89
= 51 321
imp 49305 89
all 49306
imp 49307 89
imp 49308 89
imp 319 49309
imp 49310 89
= 51 1751
imp 49312 89
all 49313
imp 49314 89
imp 49315 89
imp 1750 49316
imp 49317 89
imp 49311 49318
imp 397 49319
all 49320
all 49321
imp 49304 89
imp 49322 49323
imp 49324 89
imp 49325 89
imp 49304 49326
imp 49327 89
imp 49328 89
all 49329
imp 49330 89
spec 1890 51 6063
s 34889
= 378 49333
imp 49334 89
all 49335
imp 49336 89
* 1 49333
+ 49338 51
= 51 49339
imp 49340 89
all 49341
imp 49342 89
imp 49343 89
imp 49337 49344
imp 49345 89
* 183 51
s 49347
= 7 49348
imp 49349 89
all 49350
imp 49351 89
* 1 49348
+ 49353 5
= 51 49354
imp 49355 89
all 49356
imp 49357 89
imp 49358 89
imp 49352 49359
imp 49360 89
* 402 51
s 49362
= 1746 49363
imp 49364 89
all 49365
imp 49366 89
* 1 49363
+ 49368 1744
= 51 49369
imp 49370 89
all 49371
imp 49372 89
imp 49373 89
imp 49367 49374
imp 49375 89
imp 49361 49376
imp 397 49377
all 49378
all 49379
imp 49346 89
imp 49380 49381
imp 49382 89
imp 49383 89
imp 49346 49384
imp 49385 89
spec 49329 51 6063
+ 377 0
= 49388 49333
spec 49335 0 6063
= 49388 1
= 1 49333
= 49333 1
= 49333 208
refl 49333
law 49395
subst 49394 34889 51 34901 49396
subst 49393 377 10717 10767 49397
subst 49392 49333 10717 49398 49396
+ 10717 0
add0 10717
law 49401
= 49388 28994
refl 49388
law 49404
subst 49403 377 10717 10767 49405
subst 49391 49400 10717 49402 49406
subst 49391 10717 49333 49399 49407
mp 49389 49390 49408
intro 49409
mp 49337 6063 49410
* 0 49333
+ 49412 51
= 51 49413
spec 49341 0 6063
= 1 49413
= 49413 1
+ 0 51
spec 3 51 6063
= 49413 4244
= 49412 1
* 0 10717
spec 49 10717 6063
= 49412 48
refl 49412
law 49425
subst 49424 49333 10717 49398 49426
subst 49421 49422 0 49423 49427
refl 49413
law 49429
subst 49420 49412 0 49428 49430
subst 49417 49418 51 49419 49431
subst 49416 49413 51 49432 49430
mp 49414 49415 49433
intro 49434
mp 49343 49411 49435
intro 49436
mp 49346 6063 49437
= 2 17
imp 49439 89
all 49440
imp 49441 89
= 422 0
imp 49443 89
all 49444
imp 49445 89
imp 112 5711
imp 49446 49447
spec 29502 0 29503
spec 49448 5 49449
mp 397 49450 6063
spec 112 5 6063
mp 49442 49451 49452
mp 29488 29489 49453
intro 49454
dne 49455
intro 49456
intro 49457
gen 49458
gen 49459
mp 49380 6063 49460
mp 49346 49461 49437
intro 49462
mp 49383 49438 49463
intro 49464
mp 49386 49387 49465
intro 49466
mp 49331 49332 49467
intro 49468
mp 1892 49297 49469
intro 49470
imp 1315 206
imp 5827 1845
imp 49473 89
imp 49474 89
imp 5803 49475
imp 49476 89
imp 49477 89
imp 5779 49478
imp 49479 89
imp 49480 89
all 49481
imp 49482 89
imp 49483 89
all 49484
imp 49485 89
imp 49486 89
all 49487
imp 49488 89
imp 49489 89
all 49490
imp 49491 89
imp 4652 49492
imp 49493 89
imp 49472 49494
imp 49495 89
imp 49496 206
imp 1315 49497
imp 16361 206
= 1737 496
imp 5421 1848
imp 49501 89
imp 49502 89
imp 49500 49503
imp 49504 89
imp 49505 89
all 49506
imp 49507 89
imp 49508 89
all 49509
imp 49510 89
imp 49511 89
all 49512
imp 49513 89
imp 49514 89
all 49515
imp 49516 89
imp 16409 49517
imp 49518 89
imp 49499 49519
imp 49520 89
imp 49521 206
imp 16361 49522
all 49523
spec 1873 17 6063
spec 49524 5 49525
spec 49498 1 49526
mp 1735 49527 6063
mp 1869 49528 6063
intro 49529
gen 49530
intro 49531
gen 49532
gen 49533
mp 1878 49471 49534
intro 49535
mp 1736 6063 6063
intro 49537
intro 49538
mp 1868 6063 49539
intro 49540
dne 49541
mp 1735 49542 6063
intro 49543
intro 49544
gen 49545
gen 49546
gen 49547
mp 1874 49536 49548
intro 49549
mp 1727 6063 26775
intro 49551
dne 49552
mp 576 49553 6063
mp 206 6063 49554
intro 49555
imp 1240 1698
imp 49557 89
imp 49558 89
all 49559
imp 49560 89
imp 1704 1957
imp 1203 49562
imp 49563 89
imp 49561 49564
imp 49565 89
imp 49566 89
imp 1696 49567
imp 49568 89
imp 49569 89
imp 1208 49570
imp 49571 89
imp 49572 89
all 49573
imp 49574 89
imp 49575 206
spec 1724 5 6063
spec 49576 1 49577
mp 1726 6063 6063
intro 49579
intro 49580
mp 1727 6063 49581
intro 49582
dne 49583
mp 482 49584 6063
mp 1722 49578 49585
mp 206 6063 49586
intro 49587
mp 576 49556 49588
intro 49589
dne 49590
intro 49591
gen 49592
gen 49593
mp 1731 49550 49594
intro 49595
imp 3448 1698
imp 49597 89
imp 49598 89
all 49599
imp 49600 89
imp 49601 49564
imp 49602 89
imp 49603 89
imp 17117 49604
imp 49605 89
imp 49606 89
imp 3436 49607
imp 49608 89
imp 49609 1209
imp 2010 1698
imp 49611 89
imp 49612 89
all 49613
imp 49614 89
imp 1704 2018
imp 1596 49616
imp 49617 89
imp 49615 49618
imp 49619 89
imp 49620 89
imp 1696 49621
imp 49622 89
imp 49623 89
imp 3506 49624
imp 49625 89
imp 49626 487
all 49627
spec 1718 17 6063
spec 49628 5 49629
spec 49610 1 49630
mp 1715 49631 6063
mp 487 6063 49632
intro 49633
gen 49634
mp 1721 6063 49635
intro 49636
dne 49637
intro 49638
gen 49639
gen 49640
mp 1725 49596 49641
intro 49642
mp 1110 6063 16241
intro 49644
mp 1706 6063 6063
intro 49646
intro 49647
mp 1708 6063 49648
intro 49649
dne 49650
mp 1706 49645 49651
intro 49652
mp 1703 6063 6063
intro 49654
intro 49655
mp 1708 6063 49656
intro 49657
dne 49658
mp 1703 49653 49659
intro 49660
mp 1709 6063 6063
intro 49662
intro 49663
mp 1711 6063 49664
intro 49665
dne 49666
mp 1709 49661 49667
intro 49668
mp 1696 6063 6063
intro 49670
intro 49671
mp 1711 6063 49672
intro 49673
dne 49674
mp 1696 49669 49675
intro 49676
mp 1712 6063 6063
intro 49678
intro 49679
mp 1714 6063 49680
intro 49681
dne 49682
mp 1712 49677 49683
intro 49684
mp 488 6063 6063
intro 49686
intro 49687
mp 1714 6063 49688
intro 49689
dne 49690
mp 488 49685 49691
intro 49692
mp 1715 49693 6063
intro 49694
gen 49695
gen 49696
gen 49697
mp 1719 49643 49698
intro 49699
imp 1601 89
imp 2176 16391
imp 2699 16413
all 49703
imp 4782 16431
all 49705
all 49706
imp 5142 16458
all 49708
all 49709
all 49710
spec 1682 142 6063
spec 49711 127 49712
spec 49707 17 49713
spec 49704 5 49714
spec 49702 1 49715
imp 6126 89
imp 49717 4760
spec 257 142 6063
spec 49718 51 49719
mp 49701 49720 6063
mp 1596 49716 49721
mp 730 49722 6063
mp 1673 49723 6063
mp 745 49724 6063
mp 1490 49725 6063
mp 734 6063 49726
intro 49727
imp 37865 447
spec 449 142 6063
spec 49729 1 49730
imp 858 1620
all 49732
all 49733
imp 49734 8096
imp 49735 89
imp 49736 89
imp 393 49737
imp 49738 89
imp 49739 89
all 49740
imp 49741 89
imp 49742 89
all 49743
imp 49744 89
imp 5526 206
imp 2132 49746
imp 29648 206
imp 2717 49748
all 49749
spec 1689 142 6063
spec 49750 127 49751
spec 49747 17 49752
mp 1601 49753 6063
mp 1673 49754 6063
subst 136 17 0 49755 6063
mp 43700 43727 49756
subst 49745 5 0 49757 6063
mp 37830 49731 49758
subst 460 1 51 49759 7546
subst 1651 51 1 49760 6063
mp 734 6063 49761
intro 49762
mp 49701 49728 49763
intro 49764
dne 49765
intro 49766
intro 49767
intro 49768
intro 49769
gen 49770
gen 49771
gen 49772
gen 49773
gen 49774
mp 1695 49700 49775
intro 49776
mp 1152 6063 6063
intro 49778
intro 49779
mp 1188 6063 49780
intro 49781
dne 49782
mp 486 49783 6063
intro 49784
intro 49785
gen 49786
gen 49787
gen 49788
mp 1690 49777 49789
intro 49790
spec 228 0 30006
mp 1407 49792 6063
mp 112 49793 17112
intro 49794
gen 49795
mp 1685 49791 49796
intro 49797
spec 138 142 15459
imp 4423 4118
imp 49800 89
imp 49801 89
imp 393 49802
imp 49803 89
imp 49804 89
all 49805
imp 49806 89
imp 49807 89
all 49808
imp 49809 89
imp 2165 136
imp 49810 49811
imp 5395 49812
imp 4548 49813
imp 2739 3375
imp 49815 89
imp 49816 89
imp 393 49817
imp 49818 89
imp 49819 89
all 49820
imp 49821 89
imp 49822 89
all 49823
imp 49824 89
imp 4305 123
imp 49825 49826
imp 14895 49827
imp 14098 49828
all 49829
imp 42627 29816
imp 27802 49831
imp 15763 49832
all 49833
all 49834
spec 29839 17 29840
spec 49835 127 49836
spec 49830 5 49837
spec 49814 1 49838
mp 4905 49839 29847
mp 4652 49840 6063
mp 29691 49841 6063
mp 1647 49842 6063
mp 123 49799 49843
mp 1651 49844 6063
intro 49845
mp 1656 49846 29920
intro 49847
mp 1651 49848 29928
intro 49849
mp 1659 49850 29936
intro 49851
mp 1647 49852 29944
intro 49853
mp 1662 49854 6063
mp 16409 6063 49855
intro 49856
gen 49857
mp 1664 29658 49858
intro 49859
dne 49860
intro 49861
intro 49862
intro 49863
intro 49864
intro 49865
gen 49866
gen 49867
gen 49868
gen 49869
gen 49870
mp 1683 49798 49871
intro 49872
imp 2025 20408
imp 49874 89
imp 49875 89
imp 393 49876
imp 49877 89
imp 49878 89
all 49879
imp 49880 89
imp 49881 89
all 49882
imp 49883 89
imp 1647 559
imp 49884 49885
imp 4987 49886
imp 2165 1442
imp 47475 49888
imp 17274 49889
all 49890
imp 38044 5816
imp 49892 89
imp 49893 89
imp 393 49894
imp 49895 89
imp 49896 89
all 49897
imp 49898 89
imp 49899 89
all 49900
imp 49901 89
imp 2952 1442
imp 49902 49903
imp 12918 49904
all 49905
all 49906
imp 4801 1560
imp 49908 89
imp 49909 89
imp 393 49910
imp 49911 89
imp 49912 89
all 49913
imp 49914 89
imp 49915 89
all 49916
imp 49917 89
imp 4848 1442
imp 49918 49919
imp 147 49920
all 49921
all 49922
all 49923
spec 1578 142 6063
spec 49924 127 49925
spec 49907 17 49926
spec 49891 5 49927
spec 49887 1 49928
mp 147 49929 6063
mp 1571 49930 6063
mp 1240 49931 6063
mp 1442 26885 49932
imp 1647 659
mp 1583 29314 6063
spec 29313 17 49935
spec 49934 1 49936
mp 1240 49937 6063
mp 659 37741 49938
mp 16232 49939 26915
intro 49940
mp 207 49933 49941
intro 49942
intro 49943
intro 49944
intro 49945
gen 49946
gen 49947
gen 49948
gen 49949
gen 49950
mp 1592 49873 49951
intro 49952
spec 47143 1 47144
imp 2154 20408
imp 49955 89
imp 49956 89
imp 393 49957
imp 49958 89
imp 49959 89
all 49960
imp 49961 89
imp 49962 89
all 49963
imp 49964 89
= 9266 2028
imp 49966 89
all 49967
imp 49968 89
+ 2033 9219
= 17 49970
imp 49971 89
all 49972
imp 49973 89
imp 49974 89
imp 49969 49975
imp 49976 89
imp 49977 89
imp 2154 49978
imp 49979 89
imp 49980 89
imp 393 49981
imp 49982 89
imp 49983 89
all 49984
imp 49985 89
imp 49986 89
all 49987
imp 49988 89
s 9229
+ 49990 1
= 49991 1800
imp 49992 89
all 49993
imp 49994 89
+ 1805 9229
= 17 49996
imp 49997 89
all 49998
imp 49999 89
imp 50000 89
imp 49995 50001
imp 50002 89
imp 50003 89
imp 4294 50004
imp 50005 89
imp 50006 89
imp 393 50007
imp 50008 89
imp 50009 89
all 50010
imp 50011 89
imp 50012 89
all 50013
imp 50014 89
imp 4305 12547
imp 50015 50016
imp 28049 5816
imp 50018 89
imp 50019 89
imp 393 50020
imp 50021 89
imp 50022 89
all 50023
imp 50024 89
imp 50025 89
all 50026
imp 50027 89
imp 36361 119
imp 50028 50029
all 50030
imp 14508 1459
imp 50032 89
imp 50033 89
imp 393 50034
imp 50035 89
imp 50036 89
all 50037
imp 50038 89
imp 50039 89
all 50040
imp 50041 89
imp 14519 119
imp 50042 50043
all 50044
all 50045
spec 1475 398 6063
spec 50046 142 50047
spec 50031 555 50048
spec 50017 17 50049
imp 858 2736
all 50051
all 50052
= 49991 7596
imp 50054 89
all 50055
imp 50056 89
+ 7601 9229
= 17 50058
imp 50059 89
all 50060
imp 50061 89
imp 50062 89
imp 50057 50063
imp 50064 89
imp 50065 89
imp 50053 50066
imp 50067 89
imp 50068 89
imp 393 50069
imp 50070 89
imp 50071 89
all 50072
imp 50073 89
imp 50074 89
all 50075
imp 50076 89
= 184 20443
imp 50078 89
all 50079
imp 50080 89
imp 50081 2736
all 50082
all 50083
s 4561
+ 50085 1
+ 992 261
s 50087
* 50088 5
s 50089
= 50086 50090
imp 50091 89
all 50092
imp 50093 89
* 1 50090
+ 50095 4561
= 17 50096
imp 50097 89
all 50098
imp 50099 89
imp 50100 89
imp 50094 50101
imp 50102 89
imp 50103 89
imp 50084 50104
imp 50105 89
imp 50106 89
imp 393 50107
imp 50108 89
imp 50109 89
all 50110
imp 50111 89
imp 50112 89
all 50113
imp 50114 89
imp 2952 50115
imp 36224 4798
all 50117
all 50118
= 27835 36231
imp 50120 89
all 50121
imp 50122 89
+ 36236 27833
= 17 50124
imp 50125 89
all 50126
imp 50127 89
imp 50128 89
imp 50123 50129
imp 50130 89
imp 50131 89
imp 50119 50132
imp 50133 89
imp 50134 89
imp 393 50135
imp 50136 89
imp 50137 89
all 50138
imp 50139 89
imp 50140 89
all 50141
imp 50142 89
imp 5354 50143
all 50144
= 4948 1800
imp 50146 89
all 50147
imp 50148 89
+ 1805 398
= 17 50150
imp 50151 89
all 50152
imp 50153 89
imp 50154 89
imp 50149 50155
imp 50156 89
imp 50157 89
imp 3697 50158
imp 50159 89
imp 50160 89
imp 393 50161
imp 50162 89
imp 50163 89
all 50164
imp 50165 89
imp 50166 89
all 50167
imp 50168 89
imp 28009 14505
all 50170
all 50171
imp 50172 42643
imp 50173 89
imp 50174 89
imp 393 50175
imp 50176 89
imp 50177 89
all 50178
imp 50179 89
imp 50180 89
all 50181
imp 50182 89
imp 15654 50183
all 50184
all 50185
imp 38055 50186
spec 36279 261 36280
spec 50187 127 50188
mp 50169 50189 6063
spec 50145 5 50190
spec 50116 1 50191
mp 5513 50192 6063
subst 50077 822 142 6063 50193
mp 49989 50050 50194
mp 49965 50195 6063
= 555 555
= 1952 2394
imp 50198 89
spec 50199 1 6063
mp 50197 50200 12668
intro 50201
subst 2017 555 17 50196 50202
mp 2420 6063 50203
intro 50204
gen 50205
mp 14887 49954 50206
intro 50207
dne 50208
mp 671 6063 50209
intro 50210
gen 50211
mp 146 6063 50212
intro 50213
dne 50214
intro 50215
intro 50216
intro 50217
gen 50218
gen 50219
gen 50220
gen 50221
gen 50222
mp 1579 49953 50223
intro 50224
imp 1062 1226
all 50226
all 50227
imp 50228 1283
imp 50229 89
imp 50230 89
imp 393 50231
imp 50232 89
imp 50233 89
all 50234
imp 50235 89
imp 50236 89
all 50237
imp 50238 89
+ 496 1058
= 184 50240
imp 50241 89
all 50242
imp 50243 89
imp 50244 1226
all 50245
all 50246
+ 398 259
s 50248
* 50249 5
s 50250
= 1501 50251
imp 50252 89
all 50253
imp 50254 89
* 1 50251
+ 50256 1499
= 17 50257
imp 50258 89
all 50259
imp 50260 89
imp 50261 89
imp 50255 50262
imp 50263 89
imp 50264 89
imp 50247 50265
imp 50266 89
imp 50267 89
imp 393 50268
imp 50269 89
imp 50270 89
all 50271
imp 50272 89
imp 50273 89
all 50274
imp 50275 89
imp 50239 50276
all 50277
imp 1532 50278
all 50279
= 184 13512
imp 50281 89
all 50282
imp 50283 89
imp 50284 512
all 50285
all 50286
* 30236 5
s 50288
= 36155 50289
imp 50290 89
all 50291
imp 50292 89
* 1 50289
+ 50294 2487
= 17 50295
imp 50296 89
all 50297
imp 50298 89
imp 50299 89
imp 50293 50300
imp 50301 89
imp 50302 89
imp 50287 50303
imp 50304 89
imp 50305 89
imp 393 50306
imp 50307 89
imp 50308 89
all 50309
imp 50310 89
imp 50311 89
all 50312
imp 50313 89
imp 47854 50314
all 50315
ind 1532
+ 496 0
= 184 50318
imp 50319 89
all 50320
imp 50321 89
imp 50322 1226
all 50323
all 50324
* 13511 5
s 50326
= 422 50327
imp 50328 89
all 50329
imp 50330 89
* 1 50327
+ 50332 127
= 17 50333
imp 50334 89
all 50335
imp 50336 89
imp 50337 89
imp 50331 50338
imp 50339 89
imp 50340 89
imp 50325 50341
imp 50342 89
imp 50343 89
imp 393 50344
imp 50345 89
imp 50346 89
all 50347
imp 50348 89
imp 50349 89
all 50350
imp 50351 89
= 1 69
imp 37830 447
spec 449 127 6063
spec 50354 1 50355
mp 47854 50356 6063
subst 460 1 51 50357 7546
subst 43714 51 1 50358 16525
refl 59
law 50360
subst 50353 59 5 50359 50361
imp 858 1226
all 50363
all 50364
imp 50365 7610
imp 50366 89
imp 50367 89
imp 393 50368
imp 50369 89
imp 50370 89
all 50371
imp 50372 89
imp 50373 89
all 50374
imp 50375 89
= 1 30210
refl 30780
law 50378
subst 50377 30780 17 30829 50379
subst 50376 17 30780 50380 6063
subst 50352 5 59 50362 50381
intro 50382
gen 50383
mp 50316 50317 50384
= 5 10704
imp 50386 89
imp 2010 50387
imp 50388 89
imp 50389 89
all 50390
imp 40467 1620
all 50392
all 50393
imp 50394 40510
imp 50395 89
imp 50396 89
imp 393 50397
imp 50398 89
imp 50399 89
all 50400
imp 50401 89
imp 50402 89
all 50403
imp 50404 89
= 5 35664
imp 50406 89
imp 4434 50407
imp 50408 89
imp 50409 89
all 50410
imp 50411 89
imp 50405 50412
imp 14701 1283
imp 50414 89
imp 50415 89
imp 393 50416
imp 50417 89
imp 50418 89
all 50419
imp 50420 89
imp 50421 89
all 50422
imp 50423 89
= 5 13430
imp 50425 89
imp 2952 50426
imp 50427 89
imp 50428 89
all 50429
imp 50430 89
imp 50424 50431
all 50432
spec 1305 142 6063
spec 50433 5 50434
spec 50413 1 50435
mp 50239 50436 6063
+ 992 2026
= 184 50438
imp 50439 89
all 50440
imp 50441 89
imp 50442 1620
all 50443
all 50444
s 4910
+ 50446 1
+ 491 262
s 50448
* 50449 5
s 50450
= 50447 50451
imp 50452 89
all 50453
imp 50454 89
* 1 50451
+ 50456 4910
= 17 50457
imp 50458 89
all 50459
imp 50460 89
imp 50461 89
imp 50455 50462
imp 50463 89
imp 50464 89
imp 50445 50465
imp 50466 89
imp 50467 89
imp 393 50468
imp 50469 89
imp 50470 89
all 50471
imp 50472 89
imp 50473 89
all 50474
imp 50475 89
+ 1604 1798
= 184 50477
imp 50478 89
all 50479
imp 50480 89
imp 50481 2151
all 50482
all 50483
s 50240
* 50485 5
s 50486
= 422 50487
imp 50488 89
all 50489
imp 50490 89
* 1 50487
+ 50492 127
= 17 50493
imp 50494 89
all 50495
imp 50496 89
imp 50497 89
imp 50491 50498
imp 50499 89
imp 50500 89
imp 50484 50501
imp 50502 89
imp 50503 89
imp 393 50504
imp 50505 89
imp 50506 89
all 50507
imp 50508 89
imp 50509 89
all 50510
imp 50511 89
* 555 261
* 2394 398
= 50514 1
* 127 10704
* 142 399
= 50517 1952
subst 476 5 10704 6063 17110
refl 50516
law 50520
subst 50518 10704 5 50519 50521
* 1 1066
= 1 50517
= 50517 1
* 1295 261
spec 12087 261 12088
= 50514 35664
refl 50513
law 50529
subst 50528 555 1295 42719 50530
= 1 50514
spec 13423 261 42729
subst 50532 50513 50516 50533 50530
subst 50525 50513 50526 50531 50534
subst 50525 50526 50523 50527 50535
subst 50524 50516 50523 50536 50521
subst 50515 50526 50523 50527 50531
subst 50515 50523 50516 50537 50538
subst 50515 50516 163 50522 50539
imp 858 2151
all 50541
all 50542
* 9229 992
s 50544
+ 50545 1
= 50546 7596
imp 50547 89
all 50548
imp 50549 89
+ 7601 50544
= 17 50551
imp 50552 89
all 50553
imp 50554 89
imp 50555 89
imp 50550 50556
imp 50557 89
imp 50558 89
imp 50543 50559
imp 50560 89
imp 50561 89
imp 393 50562
imp 50563 89
imp 50564 89
all 50565
imp 50566 89
imp 50567 89
all 50568
imp 50569 89
+ 142 183
= 31332 1
+ 51 25019
+ 261 282
= 1 50574
= 50574 1
+ 142 30634
+ 261 30169
= 50578 1
+ 51 148
+ 51 1737
= 50581 246
refl 50580
law 50583
subst 50582 148 25019 38036 50584
spec 25716 17 25722
subst 50579 50580 50573 50585 50586
= 50574 1597
refl 50571
law 50589
subst 50588 183 30634 30839 50590
subst 50576 50577 50573 50587 50591
subst 50575 50571 50573 50592 50590
+ 25019 51
+ 25161 51
= 50595 1
+ 17 25869
spec 25664 142 25665
+ 17 25872
+ 127 25874
= 50600 128
refl 50599
law 50602
subst 50601 25872 25869 25877 50603
spec 25804 51 25805
subst 50596 50599 50597 50604 50605
subst 50596 50597 50573 50598 50606
s 25019
= 1 50595
+ 25019 0
s 50610
+ 25161 0
s 50612
= 50613 208
add0 25019
law 50615
refl 50611
law 50617
subst 50614 50610 25019 50616 50618
addS 25019 0
law 50620
subst 50596 50611 50608 50619 50621
refl 50594
law 50623
subst 50609 50594 50608 50622 50624
= 31332 208
refl 4508
law 50627
subst 50626 148 25019 38036 50628
subst 50572 50608 50594 50625 50629
subst 50572 50594 50573 50607 50630
subst 50572 50573 50571 50593 50631
imp 4044 1620
all 50633
all 50634
= 9266 4051
imp 50636 89
all 50637
imp 50638 89
+ 4056 9219
= 17 50640
imp 50641 89
all 50642
imp 50643 89
imp 50644 89
imp 50639 50645
imp 50646 89
imp 50647 89
imp 50635 50648
imp 50649 89
imp 50650 89
imp 393 50651
imp 50652 89
imp 50653 89
all 50654
imp 50655 89
imp 50656 89
all 50657
imp 50658 89
imp 36011 2151
all 50660
all 50661
imp 50662 36031
imp 50663 89
imp 50664 89
imp 393 50665
imp 50666 89
imp 50667 89
all 50668
imp 50669 89
imp 50670 89
all 50671
imp 50672 89
s 36007
= 184 50674
imp 50675 89
all 50676
imp 50677 89
imp 50678 2151
all 50679
all 50680
s 36015
* 50682 5
s 50683
= 14704 50684
imp 50685 89
all 50686
imp 50687 89
* 1 50684
+ 50689 14702
= 17 50690
imp 50691 89
all 50692
imp 50693 89
imp 50694 89
imp 50688 50695
imp 50696 89
imp 50697 89
imp 50681 50698
imp 50699 89
imp 50700 89
imp 393 50701
imp 50702 89
imp 50703 89
all 50704
imp 50705 89
imp 50706 89
all 50707
imp 50708 89
imp 50673 50709
spec 29906 148 29907
spec 50710 555 50711
= 50086 36017
imp 50713 89
all 50714
imp 50715 89
+ 36022 4561
= 17 50717
imp 50718 89
all 50719
imp 50720 89
imp 50721 89
imp 50716 50722
imp 50723 89
imp 50724 89
imp 50662 50725
imp 50726 89
imp 50727 89
imp 393 50728
imp 50729 89
imp 50730 89
all 50731
imp 50732 89
imp 50733 89
all 50734
imp 50735 89
imp 4434 50736
spec 50737 1 6063
mp 2010 50738 6063
mp 50659 50712 50739
subst 50570 4508 50571 50632 50740
subst 50512 50513 163 50540 50741
intro 50742
mp 50386 6063 6063
intro 50744
intro 50745
mp 50388 6063 50746
intro 50747
dne 50748
mp 50386 50743 50749
intro 50750
mp 2010 6063 6063
intro 50752
intro 50753
mp 50388 6063 50754
intro 50755
dne 50756
mp 2010 50751 50757
intro 50758
mp 50389 50759 6063
mp 50476 6063 50760
intro 50761
gen 50762
mp 50391 50437 50763
intro 50764
dne 50765
intro 50766
gen 50767
intro 50768
gen 50769
mp 50280 50385 50770
intro 50771
gen 50772
gen 50773
gen 50774
mp 1537 50225 50775
intro 50776
imp 40467 512
all 50778
all 50779
imp 50780 40486
imp 50781 89
imp 50782 89
imp 393 50783
imp 50784 89
imp 50785 89
all 50786
imp 50787 89
imp 50788 89
all 50789
imp 50790 89
imp 50780 40510
imp 50792 89
imp 50793 89
imp 393 50794
imp 50795 89
imp 50796 89
all 50797
imp 50798 89
imp 50799 89
all 50800
imp 50801 89
imp 50802 119
imp 50791 50803
all 50804
all 50805
imp 1474 50806
all 50807
imp 1115 7566
imp 50809 89
imp 50810 89
imp 393 50811
imp 50812 89
imp 50813 89
all 50814
imp 50815 89
imp 50816 89
all 50817
imp 50818 89
imp 1126 119
imp 50819 50820
all 50821
all 50822
ind 1474
imp 47854 447
spec 449 17 6063
spec 50825 1 50826
mp 1126 50827 6063
subst 460 1 51 50828 7546
spec 50825 5 50826
mp 50819 50830 6063
subst 2502 51 1 50829 50831
intro 50832
intro 50833
gen 50834
gen 50835
mp 50823 50824 50836
= 17 4037
imp 50838 89
imp 3448 50839
imp 50840 89
imp 50841 89
all 50842
imp 6916 1226
all 50844
all 50845
imp 50846 6936
imp 50847 89
imp 50848 89
imp 393 50849
imp 50850 89
imp 50851 89
all 50852
imp 50853 89
imp 50854 89
all 50855
imp 50856 89
imp 2053 50387
imp 50858 89
imp 50859 89
all 50860
imp 50861 89
imp 50857 50862
imp 1062 1620
all 50864
all 50865
imp 50866 1283
imp 50867 89
imp 50868 89
imp 393 50869
imp 50870 89
imp 50871 89
all 50872
imp 50873 89
imp 50874 89
all 50875
imp 50876 89
imp 2210 50407
imp 50878 89
imp 50879 89
all 50880
imp 50881 89
imp 50877 50882
all 50883
spec 1305 127 6063
spec 50884 17 50885
spec 50863 5 50886
mp 50791 50887 6063
= 17 10704
imp 50889 89
imp 2053 50890
imp 50891 89
imp 50892 89
all 50893
imp 50846 40576
imp 50895 89
imp 50896 89
imp 393 50897
imp 50898 89
imp 50899 89
all 50900
imp 50901 89
imp 50902 89
all 50903
imp 50904 89
imp 8394 1620
all 50906
all 50907
imp 50908 8414
imp 50909 89
imp 50910 89
imp 393 50911
imp 50912 89
imp 50913 89
all 50914
imp 50915 89
imp 50916 89
all 50917
imp 50918 89
imp 3708 50407
imp 50920 89
imp 50921 89
all 50922
imp 50923 89
imp 50919 50924
spec 50433 127 50434
spec 50925 5 50926
mp 50905 50927 6063
= 9458 1
mp 50889 6063 6063
intro 50930
intro 50931
mp 50891 6063 50932
intro 50933
dne 50934
subst 2277 17 10704 50935 8010
= 9458 35664
imp 2025 3375
imp 50938 89
imp 50939 89
imp 393 50940
imp 50941 89
imp 50942 89
all 50943
imp 50944 89
imp 50945 89
all 50946
imp 50947 89
imp 3697 3348
imp 50949 89
imp 50950 89
imp 393 50951
imp 50952 89
imp 50953 89
all 50954
imp 50955 89
imp 50956 89
all 50957
imp 50958 89
imp 3708 2502
imp 50959 50960
imp 38055 119
imp 49902 50962
all 50963
spec 50964 5 6063
spec 50961 1 50965
= 127 620
imp 50967 89
imp 50948 50968
mp 50948 6063 6063
intro 50970
intro 50971
mp 50969 6063 50972
intro 50973
dne 50974
mp 50948 50966 50975
mp 2053 6063 6063
intro 50977
intro 50978
mp 50891 6063 50979
intro 50980
dne 50981
mp 2053 50976 50982
subst 50937 5 1 50983 36115
subst 50929 10704 17 50936 50984
mp 50967 6063 6063
intro 50986
intro 50987
mp 50969 6063 50988
intro 50989
dne 50990
subst 7409 620 17 50985 50991
mp 29064 6063 50992
intro 50993
gen 50994
mp 50894 50928 50995
intro 50996
dne 50997
mp 37 6063 50998
intro 50999
gen 51000
mp 50843 50888 51001
intro 51002
dne 51003
intro 51004
intro 51005
gen 51006
gen 51007
intro 51008
gen 51009
mp 50808 50837 51010
gen 51011
mp 1476 50777 51012
intro 51013
all 4473
imp 51015 89
= 128 163
imp 51017 89
all 51018
imp 51019 89
= 143 161
imp 51021 89
all 51022
imp 51023 89
imp 30978 906
imp 51024 51025
spec 29455 70 29456
spec 51026 5 51027
= 143 2394
imp 51029 89
all 51030
imp 51031 89
imp 659 51032
spec 688 17 6063
spec 51033 1 51034
mp 659 51035 44566
mp 51020 51028 51036
imp 45013 30978
spec 125 70 6063
spec 51038 5 51039
mp 1439 51040 6063
mp 51016 51037 51041
intro 51042
= 163 555
subst 51044 1 0 6063 43264
subst 45013 28912 0 32586 51045
subst 2502 70 0 51046 45026
mp 487 6063 51047
intro 51048
mp 207 51043 51049
mp 132 6063 51050
intro 51051
gen 51052
mp 1441 6063 51053
intro 51054
dne 51055
intro 51056
intro 51057
gen 51058
gen 51059
mp 1446 51014 51060
intro 51061
imp 1109 89
spec 213 1 6063
mp 207 51064 6063
imp 1490 1248
imp 51066 89
imp 51067 89
all 51068
imp 51069 89
imp 840 51070
imp 1203 51071
imp 51072 89
imp 4470 51073
imp 51074 89
imp 51075 89
imp 27056 51076
imp 51077 89
imp 51078 89
all 51079
imp 51080 89
= 422 399
imp 51082 89
all 51083
imp 51084 89
imp 51085 89
imp 693 51086
imp 51087 89
imp 51088 89
imp 4034 51089
imp 51090 89
imp 51091 89
all 51092
imp 51093 89
imp 655 51094
imp 1596 51095
imp 51096 89
imp 1153 51097
imp 51098 89
imp 51099 89
imp 5013 51100
imp 51101 89
imp 51102 89
all 51103
imp 51104 89
= 1367 399
imp 51106 89
all 51107
imp 51108 89
imp 51109 89
imp 1365 51110
imp 51111 89
imp 51112 89
imp 4034 51113
imp 51114 89
imp 51115 89
all 51116
imp 51117 89
imp 1361 51118
imp 1596 51119
imp 51120 89
imp 1357 51121
imp 51122 89
imp 51123 89
imp 5013 51124
imp 51125 89
imp 51126 89
all 51127
imp 51128 89
spec 1393 17 6063
imp 28614 2456
spec 257 17 6063
spec 51131 51 51132
mp 47825 51133 6063
mp 553 51130 51134
spec 51129 1 51135
subst 51105 208 5 46355 51136
mp 51081 6063 51137
intro 51138
gen 51139
mp 211 51065 51140
intro 51141
dne 51142
mp 1436 6063 51143
intro 51144
spec 1434 0 6063
imp 47854 1337
imp 51147 89
imp 51148 89
all 51149
imp 51150 89
imp 659 51151
imp 553 51152
imp 51153 89
imp 1112 51154
imp 51155 89
imp 51156 89
imp 47843 51157
imp 51158 89
spec 1429 5 6063
subst 51159 0 1 26915 51160
mp 1148 51146 51161
intro 51162
mp 1436 6063 51163
intro 51164
mp 207 51145 51165
intro 51166
dne 51167
mp 1436 6063 51168
intro 51169
imp 486 51159
spec 1432 5 6063
spec 51171 1 51172
mp 1109 51173 6063
mp 1148 51146 51174
intro 51175
mp 1436 6063 51176
intro 51177
mp 51063 51170 51178
intro 51179
dne 51180
gen 51181
gen 51182
mp 1438 51062 51183
intro 51184
mp 1111 6063 28982
imp 136 454
imp 553 51187
spec 36076 5 36077
spec 51188 51 51189
mp 471 51190 6063
mp 1109 51191 6063
mp 36070 36071 51192
intro 51193
dne 51194
intro 51195
intro 51196
mp 1142 44613 51197
intro 51198
mp 1145 51186 51199
intro 51200
intro 51201
gen 51202
gen 51203
mp 1433 51185 51204
intro 51205
mp 1399 6063 28982
mp 1400 6063 28982
spec 196 0 6063
imp 26252 89
all 51210
imp 51211 89
imp 112 659
imp 1404 51213
spec 14126 0 14127
spec 51214 0 51215
mp 1404 51216 6063
spec 107 0 6063
mp 51212 51217 51218
mp 1404 51209 51219
intro 51220
dne 51221
intro 51222
intro 51223
mp 1423 51208 51224
intro 51225
mp 1426 51207 51226
intro 51227
gen 51228
mp 1430 51206 51229
intro 51230
= 36482 0
imp 51232 206
= 246 402
imp 51234 89
all 51235
imp 51236 89
= 8 1366
imp 51238 89
all 51239
imp 51240 89
+ 6882 1
= 51242 1168
imp 51243 89
all 51244
imp 51245 89
imp 51246 89
imp 51241 51247
imp 51248 89
imp 51249 89
imp 1167 51250
imp 51251 89
imp 51252 89
all 51253
imp 51254 89
imp 51237 51255
imp 553 51256
imp 51257 89
imp 51233 51258
imp 51259 89
imp 51260 89
imp 1152 51261
imp 51262 89
imp 51263 89
all 51264
imp 51265 89
imp 1391 51266
all 51267
imp 5060 206
= 246 51
imp 51270 89
all 51271
imp 51272 89
= 378 1127
imp 51274 89
all 51275
imp 51276 89
imp 51277 89
imp 1398 51278
imp 51279 89
imp 51280 89
imp 1057 51281
imp 51282 89
imp 51283 89
all 51284
imp 51285 89
imp 51273 51286
imp 471 51287
imp 51288 89
imp 51269 51289
imp 51290 89
imp 51291 89
imp 4678 51292
imp 51293 89
imp 51294 89
all 51295
imp 51296 89
ind 1391
imp 5060 1110
= 378 1408
imp 51300 89
all 51301
imp 51302 89
imp 51303 89
imp 1398 51304
imp 51305 89
imp 51306 89
imp 446 51307
imp 51308 89
imp 51309 89
all 51310
imp 51311 89
imp 51273 51312
imp 454 51313
imp 51314 89
imp 51299 51315
imp 51316 89
imp 51317 89
imp 1399 51318
imp 51319 89
spec 51295 0 6063
spec 1150 1 6063
spec 1149 51 51322
mp 454 51323 6063
mp 51320 51321 51324
intro 51325
mp 51297 51298 51326
= 402 0
imp 51328 206
= 246 1366
imp 51330 89
all 51331
imp 51332 89
= 8 1069
imp 51334 89
all 51335
imp 51336 89
s 1069
+ 51338 1
= 51339 620
imp 51340 89
all 51341
imp 51342 89
imp 51343 89
imp 51337 51344
imp 51345 89
imp 51346 89
imp 1490 51347
imp 51348 89
imp 51349 89
all 51350
imp 51351 89
imp 51333 51352
imp 1203 51353
imp 51354 89
imp 51329 51355
imp 51356 89
imp 51357 89
imp 27056 51358
imp 51359 89
imp 51360 89
all 51361
imp 51362 89
imp 48103 206
= 8 259
imp 51365 89
all 51366
imp 51367 89
+ 1069 1
= 51369 620
imp 51370 89
all 51371
imp 51372 89
imp 51373 89
imp 51368 51374
imp 51375 89
imp 51376 89
imp 1490 51377
imp 51378 89
imp 51379 89
all 51380
imp 51381 89
imp 16572 51382
imp 1203 51383
imp 51384 89
imp 51364 51385
imp 51386 89
imp 51387 89
imp 27056 51388
imp 51389 89
imp 51390 51382
imp 16572 51391
imp 1203 51392
imp 51102 51094
imp 655 51394
imp 1596 51395
all 51396
spec 1194 17 6063
spec 51397 6 51398
spec 51393 1 51399
mp 553 51400 6063
spec 250 5 6063
mp 1361 51401 51402
mp 1388 51403 6063
= 1366 0
imp 51405 206
= 246 1069
imp 51407 89
all 51408
imp 51409 89
= 8 8701
imp 51411 89
all 51412
imp 51413 89
s 8701
+ 51415 1
= 51416 399
imp 51417 89
all 51418
imp 51419 89
imp 51420 89
imp 51414 51421
imp 51422 89
imp 51423 89
imp 4034 51424
imp 51425 89
imp 51426 89
all 51427
imp 51428 89
imp 51410 51429
imp 1596 51430
imp 51431 89
imp 51406 51432
imp 51433 89
imp 51434 89
imp 5013 51435
imp 51436 89
imp 51437 89
all 51438
imp 51439 89
imp 1207 1356
imp 51328 1356
imp 40467 1226
all 51443
all 51444
imp 51445 40510
imp 51446 89
imp 51447 89
imp 393 51448
imp 51449 89
imp 51450 89
all 51451
imp 51452 89
imp 51453 89
all 51454
imp 51455 89
imp 51456 51347
imp 51457 89
imp 51458 89
all 51459
imp 51460 89
imp 51333 51461
imp 1203 51462
imp 51463 89
imp 51442 51464
imp 51465 89
imp 51466 89
imp 51441 51467
imp 51468 89
spec 51438 6 6063
imp 1601 48103
imp 206 48103
imp 29694 6936
imp 51473 89
imp 51474 89
imp 393 51475
imp 51476 89
imp 51477 89
all 51478
imp 51479 89
imp 51480 89
all 51481
imp 51482 89
= 184 399
imp 51484 89
all 51485
imp 51486 89
imp 51487 89
imp 219 51488
imp 51489 89
imp 51490 89
imp 51483 51491
imp 51492 89
imp 51493 89
all 51494
imp 51495 89
imp 659 51496
imp 1596 51497
imp 51498 89
imp 51472 51499
imp 51500 89
imp 51501 89
imp 51471 51502
imp 51503 89
+ 1168 1
= 51505 1366
imp 51506 89
all 51507
imp 51508 89
+ 2605 1
= 51510 5
imp 51511 89
all 51512
imp 51513 89
= 8 2605
imp 51515 89
all 51516
imp 51517 89
= 1168 1
imp 51518 51519
imp 51514 51520
spec 229 1295 6063
spec 51521 402 51522
= 51339 5
imp 51524 89
all 51525
imp 51526 89
imp 51527 89
imp 51528 51337
spec 1198 402 6063
spec 51529 1295 51530
mp 51247 51531 6063
mp 51509 51523 51532
mp 1371 51533 6063
imp 1062 512
all 51535
all 51536
s 11580
+ 51538 1
= 51539 1071
imp 51540 89
all 51541
imp 51542 89
+ 1076 11580
= 17 51544
imp 51545 89
all 51546
imp 51547 89
imp 51548 89
imp 51543 51549
imp 51550 89
imp 51551 89
imp 51537 51552
imp 51553 89
imp 51554 89
imp 393 51555
imp 51556 89
imp 51557 89
all 51558
imp 51559 89
imp 51560 89
all 51561
imp 51562 89
imp 51456 51504
imp 1596 51564
= 184 1027
imp 51566 89
all 51567
imp 51568 89
imp 51569 89
imp 219 51570
imp 51571 89
imp 51572 89
imp 2210 51573
imp 51574 89
imp 51575 89
all 51576
imp 51577 89
imp 659 51578
imp 2176 51579
imp 51580 89
imp 1329 51581
imp 51582 89
imp 51583 89
imp 2195 51584
imp 51585 89
imp 4034 51586
imp 2176 51587
all 51588
spec 1354 127 6063
spec 51589 6 51590
spec 51565 1295 51591
mp 1203 51592 6063
s 9489
+ 51594 1
= 51595 40472
imp 51596 89
all 51597
imp 51598 89
+ 40477 9489
= 17 51600
imp 51601 89
all 51602
imp 51603 89
imp 51604 89
imp 51599 51605
imp 51606 89
imp 51607 89
imp 51445 51608
imp 51609 89
imp 51610 89
imp 393 51611
imp 51612 89
imp 51613 89
all 51614
imp 51615 89
imp 51616 89
all 51617
imp 51618 89
imp 1240 51619
= 14673 1071
imp 51621 89
all 51622
imp 51623 89
+ 1076 9420
= 17 51625
imp 51626 89
all 51627
imp 51628 89
imp 51629 89
imp 51624 51630
imp 51631 89
imp 51632 89
imp 50866 51633
imp 51634 89
imp 51635 89
imp 393 51636
imp 51637 89
imp 51638 89
all 51639
imp 51640 89
imp 51641 89
all 51642
imp 51643 89
imp 4034 51644
all 51645
spec 1099 127 6063
spec 51646 5 51647
spec 51620 1 51648
mp 1167 51649 6063
mp 51563 51593 51650
subst 51504 1295 402 51534 51651
mp 51469 51470 51652
intro 51653
mp 51440 6063 51654
intro 51655
imp 51328 487
imp 1240 51347
imp 51658 89
imp 51659 89
all 51660
imp 51661 89
imp 51333 51662
imp 1203 51663
imp 51664 89
imp 51657 51665
imp 51666 89
imp 51667 89
imp 1208 51668
imp 51669 89
spec 51438 5 6063
imp 51405 1209
imp 1647 51424
imp 51673 89
imp 51674 89
all 51675
imp 51676 89
imp 51410 51677
imp 1596 51678
imp 51679 89
imp 51672 51680
imp 51681 89
imp 51682 89
imp 1602 51683
imp 51684 89
imp 51343 51685
imp 51337 51686
imp 1240 51687
imp 51410 51688
imp 1596 51689
= 246 8701
imp 51691 89
all 51692
imp 51693 89
= 1069 0
imp 51695 487
= 8 6920
imp 51697 89
all 51698
imp 51699 89
s 6920
+ 51701 1
= 51702 1027
imp 51703 89
all 51704
imp 51705 89
imp 51706 89
imp 51700 51707
imp 51708 89
imp 51709 89
imp 2210 51710
imp 51711 89
imp 51712 89
all 51713
imp 51714 89
imp 51694 51715
imp 2176 51716
imp 51717 89
imp 51696 51718
imp 51719 89
imp 51720 89
imp 2195 51721
imp 51722 89
imp 51420 51723
imp 51414 51724
imp 4034 51725
imp 51694 51726
imp 2176 51727
all 51728
= 422 1027
imp 51730 89
all 51731
imp 51732 89
= 260 497
imp 51734 89
all 51735
imp 51736 89
imp 51737 89
imp 734 51738
imp 51739 89
imp 51740 89
imp 2952 51741
imp 51742 89
imp 51743 89
all 51744
imp 51745 89
imp 840 51746
imp 2699 51747
imp 51748 89
imp 1210 51749
imp 51750 89
imp 51751 89
imp 2938 51752
imp 51753 89
imp 51733 51754
imp 693 51755
imp 5513 51756
imp 840 51757
imp 2699 51758
all 51759
all 51760
spec 1269 127 6063
spec 51761 402 51762
spec 51729 5 51763
spec 51690 1 51764
mp 1203 51765 6063
spec 250 183 6063
mp 51333 51766 51767
mp 1167 51768 6063
= 422 1366
imp 51770 89
all 51771
imp 51772 89
= 25 259
imp 51774 89
all 51775
imp 51776 89
imp 4632 123
imp 51777 51778
spec 140 1 6063
spec 139 183 51780
spec 51779 402 51781
mp 1365 51782 6063
spec 117 183 6063
mp 51773 51783 51784
mp 51241 51769 51785
mp 51246 51786 6063
mp 51670 51671 51787
intro 51788
mp 51440 6063 51789
intro 51790
mp 51247 51656 51791
intro 51792
dne 51793
intro 51794
mp 1371 6063 6063
intro 51796
intro 51797
mp 1373 6063 51798
intro 51799
dne 51800
mp 1371 51795 51801
intro 51802
mp 1365 6063 6063
intro 51804
intro 51805
mp 1373 6063 51806
intro 51807
dne 51808
mp 1365 51803 51809
intro 51810
mp 1374 6063 6063
intro 51812
intro 51813
mp 1376 6063 51814
intro 51815
dne 51816
mp 1374 51811 51817
intro 51818
mp 1167 6063 6063
intro 51820
intro 51821
mp 1376 6063 51822
intro 51823
dne 51824
mp 1167 51819 51825
intro 51826
mp 1377 51827 6063
mp 51440 6063 51828
intro 51829
gen 51830
mp 1379 51404 51831
intro 51832
dne 51833
mp 51363 6063 51834
intro 51835
gen 51836
mp 1390 6063 51837
intro 51838
dne 51839
intro 51840
gen 51841
mp 51268 51327 51842
intro 51843
gen 51844
mp 1394 51231 51845
intro 51846
= 7 1127
imp 51848 89
all 51849
imp 51850 89
= 422 620
imp 51852 89
all 51853
imp 51854 89
imp 51855 89
imp 693 51856
imp 51857 89
imp 51858 89
imp 3448 51859
imp 51860 89
imp 51861 89
all 51862
imp 51863 89
imp 655 51864
imp 1203 51865
imp 51866 89
imp 3437 51867
imp 51868 89
imp 51869 89
imp 3436 51870
imp 51871 89
imp 1333 51872
imp 219 51873
imp 542 51874
imp 655 51875
imp 1203 51876
imp 2010 5021
imp 51878 89
imp 51879 89
all 51880
imp 51881 89
imp 840 51882
imp 1596 51883
imp 51884 89
imp 1210 51885
imp 51886 89
imp 51887 89
imp 3506 51888
imp 51889 89
imp 51855 51890
imp 693 51891
imp 1490 51892
imp 840 51893
imp 1596 51894
all 51895
= 260 1027
imp 51897 89
all 51898
imp 51899 89
imp 51900 89
imp 734 51901
imp 51902 89
imp 51903 89
imp 2210 51904
imp 51905 89
imp 51906 89
all 51907
imp 51908 89
imp 840 51909
imp 2176 51910
imp 51911 89
imp 1210 51912
imp 51913 89
imp 51914 89
imp 2195 51915
imp 51916 89
imp 51085 51917
imp 693 51918
imp 4034 51919
imp 840 51920
imp 2176 51921
all 51922
all 51923
spec 1269 17 6063
spec 51924 1 51925
spec 51896 5 51926
spec 51877 1 51927
mp 553 51928 6063
imp 542 659
imp 1490 659
all 51931
spec 1310 17 6063
mp 840 51933 29601
spec 51932 5 51934
spec 51930 1 51935
mp 1057 51936 6063
mp 659 51929 51937
mp 1057 51938 6063
mp 107 51939 48050
= 7108 1127
imp 51941 89
all 51942
imp 51943 89
spec 47953 2074 47955
mp 47943 51945 47986
= 4471 1127
imp 51947 89
all 51948
imp 51949 89
= 7108 163
imp 51951 89
all 51952
imp 51953 89
= 7740 161
imp 51955 89
all 51956
imp 51957 89
imp 30978 47951
imp 51958 51959
spec 48013 70 48014
spec 51960 2074 51961
= 7740 2394
imp 51963 89
all 51964
imp 51965 89
imp 123 51966
imp 655 51967
imp 1203 51968
all 48023
spec 24526 17 24527
spec 51970 1 51971
spec 51969 1 51972
mp 553 51973 6063
mp 659 51974 51937
mp 107 51975 48050
mp 51954 51962 51976
spec 51038 2074 51039
mp 36307 51978 43262
mp 51950 51977 51979
mp 51944 51946 51980
mp 51851 51940 51981
intro 51982
intro 51983
gen 51984
gen 51985
gen 51986
mp 1355 51847 51987
intro 51988
* 259 17
+ 51990 1
= 51991 163
imp 51992 89
all 51993
imp 51994 89
= 1317 51990
imp 51996 89
all 51997
imp 51998 89
= 1501 48451
imp 52000 89
all 52001
imp 52002 89
+ 48451 1
= 52004 5
imp 52005 89
all 52006
imp 52007 89
= 1501 5
imp 52009 89
all 52010
imp 52011 89
imp 52008 52012
imp 52003 52013
= 50447 17
imp 52015 89
all 52016
imp 52017 89
= 50447 5
imp 52019 89
all 52020
imp 52021 89
imp 123 52022
imp 52018 52023
all 52024
spec 140 7199 6063
spec 52025 7595 52026
spec 52014 70 52027
+ 161 51
+ 52029 1
= 52030 51990
imp 52031 89
all 52032
imp 52033 89
= 1317 52029
imp 52035 89
all 52036
imp 52037 89
+ 1499 51
= 1501 52039
imp 52040 89
all 52041
imp 52042 89
+ 52039 1
= 52044 5
imp 52045 89
all 52046
imp 52047 89
imp 52048 52012
imp 52043 52049
+ 163 51
spec 52025 52051 52026
spec 52050 7595 52052
= 7199 52051
= 1316 1
imp 52055 52012
spec 125 7199 6063
spec 52056 52051 52057
+ 51 1127
= 1 52029
= 52029 1
+ 1127 51
+ 2610 1
+ 1 2610
= 52063 52064
spec 15 1127 6063
spec 52065 51 52066
= 52029 4244
refl 52051
law 52069
subst 52068 163 1127 39797 52070
subst 52061 52062 52059 52067 52071
subst 52060 52051 52059 52072 52070
s 1127
+ 2610 51
= 1 52075
= 52075 1
+ 1127 0
s 52078
+ 2610 0
s 52080
= 52081 208
add0 1127
law 52083
refl 52079
law 52085
subst 52082 52078 1127 52084 52086
addS 1127 0
law 52088
subst 52077 52079 52074 52087 52089
refl 52062
law 52091
subst 52076 52062 52074 52090 52092
= 1316 208
refl 7199
law 52095
subst 52094 163 1127 39797 52096
subst 52055 52074 52062 52093 52097
subst 52055 52062 52059 52067 52098
subst 52055 52059 52051 52073 52099
mp 52054 52058 52100
mp 52038 52053 52101
+ 161 17
+ 52103 1
= 52104 51990
imp 52105 89
all 52106
imp 52107 89
= 52030 52103
imp 52109 89
all 52110
imp 52111 89
+ 1499 127
= 52044 52113
imp 52114 89
all 52115
imp 52116 89
+ 52113 1
= 52118 5
imp 52119 89
all 52120
imp 52121 89
imp 52122 52048
imp 52117 52123
+ 4910 51
+ 52125 1
= 52126 17
imp 52127 89
all 52128
imp 52129 89
= 52126 5
imp 52131 89
all 52132
imp 52133 89
imp 123 52134
imp 52130 52135
all 52136
+ 163 5
spec 140 52051 6063
spec 52137 52138 52139
spec 52124 7595 52140
= 162 161
imp 52142 89
all 52143
imp 52144 89
= 4988 1499
imp 52146 89
all 52147
imp 52148 89
+ 1499 5
= 52044 52150
imp 52151 89
all 52152
imp 52153 89
imp 659 52154
imp 52149 52155
= 4911 4910
imp 52157 89
all 52158
imp 52159 89
+ 4910 17
+ 52161 1
= 52162 32328
imp 52163 89
all 52164
imp 52165 89
imp 123 52166
imp 52160 52167
all 52168
= 27009 127
imp 52170 89
all 52171
imp 52172 89
+ 32329 1
= 52174 150
imp 52175 89
all 52176
imp 52177 89
imp 123 52178
imp 52173 52179
all 52180
all 52181
spec 159 163 6063
spec 52182 163 52183
spec 52169 51 52184
spec 52156 5 52185
spec 107 163 6063
mp 52145 52186 52187
mp 655 52188 6063
mp 52112 52141 52189
= 52138 7595
= 52103 1
imp 52192 52122
spec 125 52138 6063
spec 52193 7595 52194
+ 5 1127
= 1 51990
= 51990 1
* 30169 5
* 25869 17
= 52200 1
+ 379 163
+ 7549 161
= 52203 1
+ 5 163
+ 17 161
= 52206 25
refl 52205
law 52208
subst 52207 163 1127 39797 52209
+ 1 161
= 52203 52211
refl 52202
law 52213
subst 52212 379 5 7737 52214
subst 52204 52205 52196 52210 52215
* 25869 1
+ 55 1952
= 52217 52218
spec 10746 127 10747
spec 52219 5 52220
subst 52201 52202 52196 52216 52221
= 51990 2074
refl 7595
law 52224
subst 52223 282 30169 30226 52225
subst 52198 52199 52196 52222 52226
subst 52197 7595 52196 52227 52225
+ 1127 5
spec 52065 5 52066
= 52103 42
refl 52138
law 52232
subst 52231 163 1127 39797 52233
subst 52192 52229 52196 52230 52234
subst 52192 52196 7595 52228 52235
mp 52191 52195 52236
mp 52108 52190 52237
mp 52034 52102 52238
mp 51999 52028 52239
= 52004 2394
imp 52241 89
all 52242
imp 52243 89
imp 136 52244
imp 5390 52245
* 1058 17
+ 52247 1
= 52248 2362
imp 52249 89
all 52250
imp 52251 89
imp 123 52252
imp 14802 52253
all 52254
+ 38100 1
= 52256 163
imp 52257 89
all 52258
imp 52259 89
imp 123 52260
imp 29788 52261
all 52262
all 52263
spec 172 282 6063
spec 52264 17 52265
spec 52255 5 52266
spec 52246 1 52267
mp 1315 52268 6063
mp 123 52269 6063
mp 51995 52240 52270
intro 52271
intro 52272
intro 52273
gen 52274
gen 52275
gen 52276
gen 52277
mp 1328 51989 52278
intro 52279
imp 1294 659
all 52281
imp 1308 52282
all 52283
imp 446 659
all 52285
ind 1308
imp 1126 447
spec 449 5 6063
spec 52288 1 52289
mp 446 52290 6063
subst 460 1 51 52291 7546
spec 107 51 6063
subst 659 51 1 52292 52293
intro 52294
gen 52295
mp 52286 52287 52296
= 5 4037
imp 52298 89
imp 3448 52299
imp 52300 89
imp 52301 89
all 52302
imp 52303 89
imp 50802 52304
imp 50391 89
imp 50239 52306
all 52307
spec 1305 17 6063
spec 52308 5 52309
spec 52305 1 52310
mp 1294 52311 6063
mp 1296 6063 6063
intro 52313
intro 52314
mp 1298 6063 52315
intro 52316
dne 52317
subst 476 5 1295 52318 17110
spec 666 1 6063
spec 665 127 52320
imp 3448 659
spec 52322 1 6063
mp 542 6063 6063
intro 52324
intro 52325
mp 1298 6063 52326
intro 52327
dne 52328
mp 542 52323 52329
mp 659 52321 52330
mp 730 52331 6063
subst 659 1295 5 52319 52332
mp 655 6063 52333
intro 52334
gen 52335
mp 1301 52312 52336
intro 52337
dne 52338
intro 52339
gen 52340
intro 52341
gen 52342
mp 52284 52297 52343
intro 52344
gen 52345
mp 1311 52280 52346
intro 52347
imp 50843 89
= 127 10704
imp 52350 89
imp 2053 52351
imp 52352 89
imp 52353 89
all 52354
imp 52355 89
= 142 35664
imp 52357 89
imp 3708 52358
imp 52359 89
imp 52360 89
all 52361
imp 52362 89
spec 52361 1 6063
= 398 1218
imp 52365 89
all 52366
imp 52367 89
imp 52368 89
imp 1217 52369
imp 52370 89
imp 40809 52371
imp 1541 52372
all 52373
all 52374
imp 52375 40833
imp 52376 89
imp 52377 89
imp 40802 52378
imp 52379 89
imp 52380 89
all 52381
imp 52382 89
spec 2051 17 6063
= 499 40857
imp 52385 89
all 52386
imp 52387 89
+ 40862 497
= 261 52389
imp 52390 89
all 52391
imp 52392 89
imp 52393 89
imp 52388 52394
imp 52395 89
imp 1016 52396
imp 495 52397
all 52398
all 52399
imp 52400 40772
imp 52401 89
imp 52402 89
imp 40855 52403
imp 52404 89
spec 52381 5 6063
= 1213 6899
imp 52407 89
all 52408
imp 52409 89
+ 6904 1211
= 398 52411
imp 52412 89
all 52413
imp 52414 89
imp 52415 89
imp 52410 52416
imp 52417 89
imp 6848 52418
imp 40885 52419
= 1607 40902
imp 52421 89
all 52422
imp 52423 89
+ 40907 1605
= 491 52425
imp 52426 89
all 52427
imp 52428 89
imp 52429 89
imp 52424 52430
imp 52431 89
imp 873 52432
imp 8394 52433
all 52434
spec 52435 5 6063
spec 52420 1 52436
mp 40467 52437 40931
mp 1016 52438 6063
intro 52439
intro 52440
gen 52441
gen 52442
mp 52400 6063 52443
mp 40771 52444 6063
intro 52445
mp 52402 40881 52446
intro 52447
mp 52405 52406 52448
intro 52449
mp 52383 52384 52450
intro 52451
mp 2053 6063 52452
= 401 40950
imp 52454 89
all 52455
imp 52456 89
+ 40955 399
= 127 52458
imp 52459 89
all 52460
imp 52461 89
imp 52462 89
imp 52457 52463
imp 52464 89
spec 41004 10704 41073
mp 40975 52466 6063
= 1029 40977
imp 52468 89
all 52469
imp 52470 89
+ 40982 1027
= 142 52472
imp 52473 89
all 52474
imp 52475 89
imp 52476 89
imp 52471 52477
imp 52478 89
imp 41090 52479
imp 36924 52480
imp 40467 52397
all 52482
spec 52483 142 6063
spec 52481 1 52484
mp 36920 52485 36929
mp 40771 52486 6063
mp 52465 52467 52487
mp 52350 52453 52488
intro 52489
mp 52353 52364 52490
intro 52491
mp 52363 6063 52492
intro 52493
gen 52494
mp 40773 40787 52495
intro 52496
dne 52497
intro 52498
mp 1284 6063 41126
intro 52500
dne 52501
mp 1282 52499 52502
intro 52503
mp 1065 6063 6063
intro 52505
intro 52506
mp 1284 6063 52507
intro 52508
dne 52509
mp 1065 52504 52510
intro 52511
mp 1285 6063 6063
intro 52513
intro 52514
mp 1287 6063 52515
intro 52516
dne 52517
mp 1285 52512 52518
intro 52519
mp 1287 6063 41150
intro 52521
dne 52522
mp 393 52520 52523
intro 52524
mp 1288 52525 6063
mp 52356 6063 52526
intro 52527
gen 52528
mp 1290 6063 52529
intro 52530
dne 52531
mp 52349 6063 52532
intro 52533
gen 52534
mp 1293 6063 52535
intro 52536
dne 52537
intro 52538
gen 52539
gen 52540
gen 52541
mp 1306 52348 52542
intro 52543
imp 7886 454
imp 1596 52545
spec 36076 127 36077
spec 52546 51 52547
mp 1203 52548 6063
mp 1207 52549 6063
mp 36070 36071 52550
intro 52551
dne 52552
intro 52553
mp 1208 6063 52554
spec 29596 0 29597
mp 840 52556 6063
imp 7934 906
spec 125 17 6063
spec 52558 0 52559
mp 1209 52560 6063
mp 45920 52557 52561
mp 1404 51209 52562
intro 52563
dne 52564
intro 52565
mp 1210 6063 52566
spec 1251 1 6063
mp 693 6063 6063
mp 1172 52569 6063
intro 52570
mp 1175 51820 52571
intro 52572
mp 1178 52568 52573
intro 52574
intro 52575
intro 52576
mp 1255 52567 52577
intro 52578
mp 1258 52555 52579
intro 52580
intro 52581
intro 52582
intro 52583
intro 52584
intro 52585
gen 52586
gen 52587
gen 52588
gen 52589
mp 1270 52544 52590
intro 52591
mp 201 6063 31097
intro 52593
dne 52594
intro 52595
gen 52596
gen 52597
mp 1199 52592 52598
intro 52599
mp 1186 6063 6063
intro 52601
intro 52602
mp 1188 6063 52603
intro 52604
dne 52605
mp 1183 6063 6063
intro 52607
intro 52608
mp 1185 52606 52609
intro 52610
dne 52611
mp 553 52612 6063
mp 655 52613 6063
intro 52614
intro 52615
intro 52616
gen 52617
gen 52618
gen 52619
mp 1195 52600 52620
intro 52621
imp 421 639
imp 52623 89
imp 52624 89
imp 393 52625
imp 52626 89
imp 52627 89
all 52628
imp 52629 89
imp 52630 89
all 52631
imp 52632 89
= 7 7549
imp 52634 89
all 52635
imp 52636 89
imp 52637 89
imp 659 52638
imp 52639 89
imp 52640 89
imp 52633 52641
imp 52642 89
spec 1138 51 6063
spec 650 5 6063
mp 52633 6063 52645
mp 659 6063 6063
= 1 7549
refl 379
law 52649
subst 52648 379 5 7737 52650
subst 201 5 379 52651 6063
mp 52637 52647 52652
intro 52653
mp 52640 52646 52654
intro 52655
mp 52643 52644 52656
intro 52657
intro 52658
intro 52659
mp 1142 44613 52660
intro 52661
mp 1145 51186 52662
intro 52663
intro 52664
gen 52665
gen 52666
mp 1151 52622 52667
intro 52668
imp 1294 89
all 52670
imp 52671 89
imp 1103 52672
all 52673
imp 446 89
all 52675
imp 52676 89
ind 1103
spec 52675 51 6063
mp 650 52679 35382
intro 52680
mp 52677 52678 52681
imp 50802 89
all 52683
imp 52684 89
spec 52683 2074 6063
= 51539 40472
imp 52687 89
all 52688
imp 52689 89
+ 40477 11580
= 17 52691
imp 52692 89
all 52693
imp 52694 89
imp 52695 89
imp 52690 52696
imp 52697 89
imp 52698 89
imp 50780 52699
imp 52700 89
imp 52701 89
imp 393 52702
imp 52703 89
imp 52704 89
all 52705
imp 52706 89
imp 52707 89
all 52708
imp 52709 89
imp 542 52710
= 51595 1071
imp 52712 89
all 52713
imp 52714 89
+ 1076 9489
= 17 52716
imp 52717 89
all 52718
imp 52719 89
imp 52720 89
imp 52715 52721
imp 52722 89
imp 52723 89
imp 50228 52724
imp 52725 89
imp 52726 89
imp 393 52727
imp 52728 89
imp 52729 89
all 52730
imp 52731 89
imp 52732 89
all 52733
imp 52734 89
imp 1490 52735
all 52736
spec 1099 17 6063
spec 52737 5 52738
spec 52711 1 52739
mp 1057 52740 6063
mp 1096 52686 52741
intro 52742
mp 52685 6063 52743
intro 52744
gen 52745
mp 1102 6063 52746
intro 52747
dne 52748
intro 52749
gen 52750
mp 52674 52682 52751
gen 52752
mp 1105 52669 52753
intro 52754
s 4132
+ 52756 1
= 52757 40472
imp 52758 89
all 52759
imp 52760 89
+ 40477 4132
= 17 52762
imp 52763 89
all 52764
imp 52765 89
imp 52766 89
imp 52761 52767
imp 52768 89
imp 52769 89
imp 50780 52770
imp 52771 89
imp 52772 89
imp 393 52773
imp 52774 89
imp 52775 89
all 52776
imp 52777 89
imp 52778 89
all 52779
imp 52780 89
s 35392
+ 52782 1
= 52783 6922
imp 52784 89
all 52785
imp 52786 89
+ 6927 35392
= 17 52788
imp 52789 89
all 52790
imp 52791 89
imp 52792 89
imp 52787 52793
imp 52794 89
imp 52795 89
imp 50846 52796
imp 52797 89
imp 52798 89
imp 393 52799
imp 52800 89
imp 52801 89
all 52802
imp 52803 89
imp 52804 89
all 52805
imp 52806 89
imp 52795 48566
imp 52808 89
imp 52809 89
all 52810
imp 52811 89
imp 52812 89
all 52813
spec 48586 2610 48612
s 35417
+ 52816 1
= 52817 8400
imp 52818 89
all 52819
imp 52820 89
+ 8405 35417
= 17 52822
imp 52823 89
all 52824
imp 52825 89
imp 52826 89
imp 52821 52827
imp 52828 89
imp 52829 89
imp 50908 52830
imp 52831 89
imp 52832 89
imp 393 52833
imp 52834 89
imp 52835 89
all 52836
imp 52837 89
imp 52838 89
all 52839
imp 52840 89
imp 3744 2151
all 52842
all 52843
s 35551
+ 52845 1
= 52846 3750
imp 52847 89
all 52848
imp 52849 89
+ 3755 35551
= 17 52851
imp 52852 89
all 52853
imp 52854 89
imp 52855 89
imp 52850 52856
imp 52857 89
imp 52858 89
imp 52844 52859
imp 52860 89
imp 52861 89
imp 393 52862
imp 52863 89
imp 52864 89
all 52865
imp 52866 89
imp 52867 89
all 52868
imp 52869 89
= 261 1612
imp 52871 89
all 52872
imp 52873 89
imp 52874 89
imp 1611 52875
imp 52876 89
imp 40780 52877
imp 8394 52878
all 52879
all 52880
= 127 52822
imp 52882 89
all 52883
imp 52884 89
imp 52885 89
imp 52821 52886
imp 52887 89
imp 52888 89
imp 52881 52889
imp 52890 89
imp 52891 89
imp 48674 52892
imp 52893 89
imp 52894 89
all 52895
imp 52896 89
spec 52868 5 6063
spec 52895 1 6063
= 1213 48731
imp 52900 89
all 52901
imp 52902 89
+ 48736 1211
= 398 52904
imp 52905 89
all 52906
imp 52907 89
imp 52908 89
imp 52903 52909
imp 52910 89
spec 48785 35781 48789
mp 48749 52912 48798
= 1607 48755
imp 52914 89
all 52915
imp 52916 89
+ 48760 1605
= 491 52918
imp 52919 89
all 52920
imp 52921 89
imp 52922 89
imp 52917 52923
imp 52924 89
imp 48814 52925
imp 29132 52926
= 2138 48830
imp 52928 89
all 52929
imp 52930 89
+ 48835 2136
= 496 52932
imp 52933 89
all 52934
imp 52935 89
imp 52936 89
imp 52931 52937
imp 52938 89
imp 968 52939
imp 1794 52940
all 52941
spec 52942 5 6063
spec 52927 1 52943
mp 1541 52944 6063
mp 48561 52945 48963
mp 52911 52913 52946
intro 52947
mp 1541 52948 48978
mp 1225 6063 52949
intro 52950
* 17 1604
s 52952
+ 52953 1
= 52954 48986
imp 52955 89
all 52956
imp 52957 89
+ 48991 52952
= 261 52959
imp 52960 89
all 52961
imp 52962 89
imp 52963 89
imp 52958 52964
imp 52965 89
= 1607 49003
imp 52967 89
all 52968
imp 52969 89
+ 49008 1605
= 261 52971
imp 52972 89
all 52973
imp 52974 89
imp 52975 89
imp 52970 52976
imp 52977 89
subst 52978 398 1 49199 6063
subst 52966 491 5 49000 52979
mp 1225 6063 52980
intro 52981
mp 48729 52951 52982
intro 52983
dne 52984
intro 52985
intro 52986
gen 52987
gen 52988
mp 50846 6063 52989
mp 52795 52990 6063
intro 52991
mp 52798 48727 52992
intro 52993
mp 52801 52899 52994
intro 52995
mp 52897 52898 52996
intro 52997
intro 52998
mp 52808 6063 49223
intro 53000
dne 53001
mp 48565 52999 53002
intro 53003
mp 52795 6063 6063
intro 53005
intro 53006
mp 52808 6063 53007
intro 53008
dne 53009
mp 52795 53004 53010
intro 53011
mp 52809 53012 6063
mp 52870 6063 53013
intro 53014
gen 53015
mp 52811 6063 53016
intro 53017
dne 53018
mp 52841 6063 53019
intro 53020
gen 53021
mp 52814 52815 53022
intro 53023
dne 53024
intro 53025
mp 1047 6063 49253
intro 53027
dne 53028
mp 949 53026 53029
intro 53030
mp 1045 6063 6063
intro 53032
intro 53033
mp 1047 6063 53034
intro 53035
dne 53036
mp 1045 53031 53037
intro 53038
mp 1048 6063 6063
intro 53040
intro 53041
mp 1050 6063 53042
intro 53043
dne 53044
mp 1048 53039 53045
intro 53046
mp 1050 6063 41150
intro 53048
dne 53049
mp 393 53047 53050
intro 53051
mp 1051 53052 6063
mp 52807 6063 53053
intro 53054
gen 53055
mp 1053 6063 53056
intro 53057
dne 53058
mp 52781 6063 53059
intro 53060
gen 53061
mp 1056 6063 53062
intro 53063
dne 53064
intro 53065
gen 53066
gen 53067
gen 53068
mp 1100 52755 53069
intro 53070
s 34832
= 7 53072
imp 53073 89
all 53074
imp 53075 89
* 1 53072
+ 53077 5
= 496 53078
imp 53079 89
all 53080
imp 53081 89
imp 53082 89
imp 53076 53083
imp 53084 89
imp 53085 89
all 53086
spec 8460 5 8473
= 184 53072
imp 53089 89
all 53090
imp 53091 89
+ 53077 17
= 496 53093
imp 53094 89
all 53095
imp 53096 89
imp 53097 89
imp 53092 53098
imp 53099 89
* 259 496
s 53101
= 7 53102
imp 53103 89
all 53104
imp 53105 89
* 1 53102
+ 53107 5
= 992 53108
imp 53109 89
all 53110
imp 53111 89
imp 53112 89
imp 53106 53113
imp 53114 89
* 259 398
s 53116
= 184 53117
imp 53118 89
all 53119
imp 53120 89
* 1 53117
+ 53122 17
= 491 53123
imp 53124 89
all 53125
imp 53126 89
imp 53127 89
imp 53121 53128
imp 53129 89
= 7 53117
imp 53131 89
all 53132
imp 53133 89
+ 53122 5
= 491 53135
imp 53136 89
all 53137
imp 53138 89
imp 53139 89
imp 53134 53140
imp 53141 89
imp 53142 119
imp 53130 53143
= 184 8442
imp 53145 89
all 53146
imp 53147 89
+ 8447 17
= 496 53149
imp 53150 89
all 53151
imp 53152 89
imp 53153 89
imp 53148 53154
imp 53155 89
imp 8455 119
imp 53156 53157
all 53158
* 282 496
s 53160
= 184 53161
imp 53162 89
all 53163
imp 53164 89
* 1 53161
+ 53166 17
= 992 53167
imp 53168 89
all 53169
imp 53170 89
imp 53171 89
imp 53165 53172
imp 53173 89
= 7 53161
imp 53175 89
all 53176
imp 53177 89
+ 53166 5
= 992 53179
imp 53180 89
all 53181
imp 53182 89
imp 53183 89
imp 53178 53184
imp 53185 89
imp 53186 119
imp 53174 53187
all 53188
all 53189
= 1604 350
imp 53191 89
all 53192
imp 53193 89
imp 53194 89
imp 348 53195
imp 53196 89
= 1604 362
imp 53198 89
all 53199
imp 53200 89
imp 53201 89
imp 361 53202
imp 53203 89
imp 53204 119
imp 53197 53205
all 53206
all 53207
all 53208
spec 375 261 6063
spec 53209 142 53210
spec 53190 17 53211
spec 53159 1 53212
spec 53144 5 53213
= 260 261
imp 53215 89
all 53216
imp 53217 89
imp 53115 53142
imp 53218 53219
imp 953 48861
all 53221
spec 53222 17 6063
spec 53220 1 53223
mp 29493 53224 6063
mp 53085 53225 6063
mp 6848 53214 53226
mp 41046 53227 6063
subst 53115 1 5 53228 6063
mp 53100 6063 53229
intro 53230
gen 53231
mp 53087 53088 53232
intro 53233
dne 53234
intro 53235
intro 53236
intro 53237
gen 53238
gen 53239
gen 53240
gen 53241
gen 53242
gen 53243
gen 53244
mp 1026 53071 53245
intro 53246
imp 734 458
imp 659 53248
all 53249
+ 21091 1
= 53251 5
imp 53252 89
all 53253
imp 53254 89
imp 53255 89
imp 53250 53256
imp 53257 89
imp 53258 89
imp 659 53259
imp 53260 89
imp 53261 89
all 53262
+ 5778 1
= 53264 5
imp 53265 89
all 53266
imp 53267 89
imp 53268 89
imp 696 53269
imp 53270 89
imp 53271 89
imp 659 53272
imp 53273 89
imp 53274 89
all 53275
imp 53276 89
spec 706 128 6063
spec 53277 5 53278
imp 1001 328
imp 495 53280
all 53281
all 53282
imp 53283 89
imp 1458 53284
imp 53285 89
imp 53286 89
all 53287
imp 53288 89
imp 53289 89
all 53290
imp 53291 89
imp 968 921
imp 953 53293
all 53294
all 53295
imp 53296 89
all 53297
imp 1651 458
imp 659 53299
all 53300
imp 1001 921
imp 495 53302
all 53303
all 53304
imp 53305 89
all 53306
imp 53307 89
imp 6126 53308
imp 53301 53309
imp 659 53310
imp 7247 921
imp 858 53312
all 53313
all 53314
imp 53315 89
all 53316
imp 53317 89
imp 6136 53318
imp 696 53319
imp 659 53320
all 53321
= 1739 866
imp 53323 89
all 53324
imp 53325 89
imp 53326 89
imp 864 53327
imp 53328 89
imp 53329 921
imp 858 53330
all 53331
all 53332
imp 53333 89
all 53334
imp 53335 89
imp 11381 53336
imp 696 53337
imp 659 53338
all 53339
all 53340
spec 934 142 6063
spec 53341 127 53342
spec 53322 17 53343
spec 53311 1 53344
mp 659 53345 6063
mp 53250 53346 6063
= 1597 21091
imp 53348 89
all 53349
imp 53350 89
= 2128 5778
imp 53352 89
all 53353
imp 53354 89
imp 53268 6126
imp 53355 53356
spec 6139 25745 6140
spec 53357 1 53358
= 25745 25745
spec 53349 5 6063
refl 25745
law 53362
mp 53360 53361 53363
intro 53364
mp 53351 53359 53365
mp 53255 53366 6063
mp 7886 53347 53367
imp 7247 328
imp 1541 53369
all 53370
all 53371
imp 53372 89
imp 4117 53373
imp 53374 89
imp 53375 89
all 53376
imp 53377 89
imp 53378 89
all 53379
imp 53380 89
= 260 48452
imp 53382 89
all 53383
imp 53384 89
* 1 48452
+ 53386 142
= 5 53387
imp 53388 89
all 53389
imp 53390 89
imp 53391 89
imp 53385 53392
imp 53393 89
= 142 48554
imp 53395 89
all 53396
imp 53397 89
imp 53398 89
imp 48552 53399
imp 53400 89
= 127 48554
imp 53402 89
all 53403
imp 53404 89
imp 53405 89
imp 48552 53406
imp 53407 89
imp 53401 53408
imp 495 53409
all 53410
all 53411
imp 53412 89
imp 53394 53413
imp 53414 89
imp 53415 89
all 53416
imp 1651 475
imp 659 53418
all 53419
imp 4947 844
imp 659 53421
all 53422
* 1058 142
s 53424
= 184 53425
imp 53426 89
all 53427
imp 53428 89
* 1 53425
+ 53430 17
= 5 53431
imp 53432 89
all 53433
imp 53434 89
imp 53435 89
imp 53429 53436
imp 53437 89
= 261 866
imp 53439 89
all 53440
imp 53441 89
imp 53442 89
imp 864 53443
imp 53444 89
imp 53445 880
imp 1541 53446
all 53447
all 53448
imp 53449 89
imp 53438 53450
imp 53451 89
imp 53452 89
all 53453
imp 53454 89
imp 693 53455
imp 53423 53456
imp 840 53457
imp 693 738
imp 659 53459
all 53460
= 5 41039
imp 53462 89
all 53463
imp 53464 89
imp 53465 89
imp 41038 53466
imp 53467 89
= 398 961
imp 53469 89
all 53470
imp 53471 89
imp 53472 89
imp 959 53473
imp 53474 89
= 127 961
imp 53476 89
all 53477
imp 53478 89
imp 53479 89
imp 959 53480
imp 53481 89
imp 53475 53482
imp 858 53483
all 53484
all 53485
imp 53486 89
imp 53468 53487
imp 53488 89
imp 53489 89
all 53490
imp 53491 89
imp 734 53492
imp 53461 53493
imp 730 53494
all 53495
spec 896 1 6063
spec 895 5 53497
spec 53496 127 53498
spec 53458 17 53499
mp 655 53500 6063
mp 53420 53501 6063
= 53264 17
imp 53503 89
all 53504
imp 53505 89
= 128 5778
imp 53507 89
all 53508
imp 53509 89
= 143 27732
imp 53511 89
all 53512
imp 53513 89
= 27733 5
imp 53515 89
all 53516
imp 53517 89
imp 53518 906
imp 53514 53519
spec 29455 21091 29456
spec 53520 5 53521
= 35440 21091
spec 53508 261 6063
spec 17670 261 17671
mp 53523 53524 53525
intro 53526
mp 53510 53522 53527
mp 53506 53528 6063
mp 132 53502 53529
imp 8373 328
imp 2022 53531
all 53532
all 53533
imp 53534 89
imp 35628 53535
imp 53536 89
imp 53537 89
all 53538
imp 53539 89
imp 53540 89
all 53541
imp 53542 89
spec 53541 1 6063
imp 1001 53408
imp 495 53545
all 53546
all 53547
imp 53548 89
imp 53394 53549
imp 53550 89
spec 53376 17 6063
mp 53394 6063 6063
= 261 48807
imp 53554 89
all 53555
imp 53556 89
imp 53557 89
imp 48805 53558
imp 53559 89
= 142 48807
imp 53561 89
all 53562
imp 53563 89
imp 53564 89
imp 48805 53565
imp 53566 89
imp 53560 53567
imp 29112 53568
= 261 961
imp 53570 89
all 53571
imp 53572 89
imp 53573 89
imp 959 53574
imp 53575 89
imp 53475 53576
imp 2022 53577
all 53578
spec 53579 5 6063
spec 53569 1 53580
mp 495 53581 6063
imp 7978 53560
imp 29112 53583
imp 8373 53475
imp 2022 53585
all 53586
spec 53587 5 6063
spec 53584 1 53588
mp 495 53589 6063
mp 1001 53590 6063
mp 53401 53582 53591
intro 53592
intro 53593
gen 53594
gen 53595
mp 53548 53553 53596
intro 53597
mp 53551 53552 53598
intro 53599
mp 53378 53544 53600
intro 53601
intro 53602
mp 53412 6063 6063
intro 53604
intro 53605
mp 53414 6063 53606
intro 53607
dne 53608
mp 53412 53603 53609
intro 53610
intro 53553
intro 53612
mp 53414 6063 53613
intro 53614
dne 53615
mp 53394 53611 53616
intro 53617
mp 53415 53618 6063
mp 53543 6063 53619
intro 53620
gen 53621
mp 53417 53530 53622
intro 53623
dne 53624
mp 53381 6063 53625
intro 53626
gen 53627
mp 53298 53368 53628
intro 53629
dne 53630
intro 53631
mp 53255 6063 6063
intro 53633
intro 53634
mp 53257 6063 53635
intro 53636
dne 53637
mp 53255 53632 53638
intro 53639
mp 53250 6063 6063
intro 53641
intro 53642
mp 53257 6063 53643
intro 53644
dne 53645
mp 53250 53640 53646
intro 53647
mp 53258 6063 6063
intro 53649
intro 53650
mp 53260 6063 53651
intro 53652
dne 53653
mp 53258 53648 53654
intro 53655
intro 52647
intro 53657
mp 53260 6063 53658
intro 53659
dne 53660
mp 659 53656 53661
intro 53662
mp 53261 53663 6063
mp 53292 6063 53664
intro 53665
gen 53666
mp 53263 53279 53667
intro 53668
dne 53669
gen 53670
gen 53671
gen 53672
gen 53673
mp 985 53247 53674
intro 53675
imp 968 53408
imp 2544 53677
all 53678
all 53679
imp 53680 89
all 53681
imp 53682 89
imp 693 53683
all 53684
spec 53684 5 6063
mp 6181 53686 6626
intro 53687
= 184 259
imp 53689 89
all 53690
imp 53691 89
imp 53692 53677
all 53693
all 53694
imp 53695 89
all 53696
imp 53697 89
imp 785 53698
imp 53684 53699
all 53700
imp 397 922
all 53702
all 53703
imp 53704 89
all 53705
imp 53706 89
imp 49442 53707
ind 53684
= 0 321
imp 53710 89
all 53711
imp 53712 89
imp 53713 89
imp 319 53714
imp 53715 89
imp 48561 53716
imp 397 53717
all 53718
all 53719
spec 53705 0 6063
mp 53720 53721 49460
intro 53722
intro 53723
mp 53708 53709 53724
= 184 262
imp 53726 89
all 53727
imp 53728 89
imp 1001 880
imp 53729 53730
all 53731
all 53732
imp 53733 89
all 53734
imp 53735 89
imp 48814 89
all 53737
imp 968 89
all 53739
imp 53740 89
= 992 321
imp 53742 89
all 53743
imp 53744 89
imp 53745 89
imp 319 53746
imp 53747 89
imp 53748 89
all 53749
imp 53750 89
all 53751
spec 618 261 6063
spec 53752 142 53753
spec 53741 5 53754
imp 7247 53482
imp 1062 53756
all 53757
all 53758
imp 53759 89
all 53760
imp 53761 89
* 259 261
s 53763
= 184 53764
imp 53765 89
all 53766
imp 53767 89
* 1 53764
+ 53769 17
= 5 53770
imp 53771 89
all 53772
imp 53773 89
imp 53774 89
imp 53768 53775
imp 53776 89
imp 53576 53482
imp 953 53778
all 53779
all 53780
imp 53781 89
imp 53777 53782
imp 53783 89
imp 53784 89
all 53785
imp 1651 2595
imp 659 53787
all 53788
* 262 398
s 53790
= 184 53791
imp 53792 89
all 53793
imp 53794 89
* 1 53791
+ 53796 17
= 5 53797
imp 53798 89
all 53799
imp 53800 89
imp 53801 89
imp 53795 53802
imp 53803 89
= 398 994
imp 53805 89
all 53806
imp 53807 89
imp 53808 89
imp 991 53809
imp 53810 89
= 127 994
imp 53812 89
all 53813
imp 53814 89
imp 53815 89
imp 991 53816
imp 53817 89
imp 53811 53818
imp 495 53819
all 53820
all 53821
imp 53822 89
imp 53804 53823
imp 53824 89
imp 53825 89
all 53826
imp 53827 89
imp 1651 53828
imp 53789 53829
imp 1583 53830
imp 693 2985
imp 659 53832
all 53833
= 5 53093
imp 53835 89
all 53836
imp 53837 89
imp 53838 89
imp 53092 53839
imp 53840 89
= 491 7240
imp 53842 89
all 53843
imp 53844 89
imp 53845 89
imp 7238 53846
imp 53847 89
= 127 7240
imp 53849 89
all 53850
imp 53851 89
imp 53852 89
imp 7238 53853
imp 53854 89
imp 53848 53855
imp 858 53856
all 53857
all 53858
imp 53859 89
imp 53841 53860
imp 53861 89
imp 53862 89
all 53863
imp 53864 89
imp 4947 53865
imp 53834 53866
imp 4905 53867
all 53868
= 496 866
imp 53870 89
all 53871
imp 53872 89
imp 53873 89
imp 864 53874
imp 53875 89
imp 53876 880
imp 858 53877
all 53878
all 53879
imp 53880 89
imp 854 53881
imp 53882 89
imp 53883 89
all 53884
imp 53885 89
imp 693 53886
imp 847 53887
imp 840 53888
all 53889
all 53890
spec 896 5 6063
spec 53891 127 53892
spec 53869 17 53893
spec 53831 1 53894
mp 730 53895 6063
imp 15405 2595
imp 659 53897
spec 53898 1 6063
mp 659 53899 6063
imp 7886 123
imp 16409 53901
spec 139 127 51780
spec 53902 261 53903
mp 734 53904 6063
mp 12145 53905 6063
mp 4947 53900 53906
intro 53907
intro 53908
gen 53909
mp 741 53896 53910
= 2713 142
imp 53912 89
all 53913
imp 53914 89
imp 11381 123
imp 48970 53916
spec 139 398 51780
spec 53917 127 53918
* 259 491
s 53920
= 7 53921
imp 53922 89
all 53923
imp 53924 89
* 1 53921
+ 53926 5
= 496 53927
imp 53928 89
all 53929
imp 53930 89
imp 53931 89
imp 53925 53932
imp 53933 89
imp 53934 4852
imp 1001 15658
all 53936
imp 8467 15781
all 53938
all 53939
spec 901 398 6063
spec 53940 261 53941
spec 53937 17 53942
spec 53935 1 53943
mp 48814 53944 6063
mp 15405 53919 53945
mp 53915 53946 6063
mp 734 53911 53947
imp 8373 53818
imp 40467 53949
all 53950
all 53951
imp 53952 89
all 53953
imp 53954 89
spec 53953 1 6063
imp 32292 89
= 422 491
imp 53958 89
all 53959
imp 53960 89
= 398 53179
imp 53962 89
all 53963
imp 53964 89
imp 53965 89
imp 53178 53966
imp 53967 89
= 142 53179
imp 53969 89
all 53970
imp 53971 89
imp 53972 89
imp 53178 53973
imp 53974 89
imp 53968 53975
imp 53961 53976
= 261 7240
imp 53978 89
all 53979
imp 53980 89
imp 53981 89
imp 7238 53982
imp 53983 89
imp 53848 53984
imp 1541 53985
all 53986
spec 53987 5 6063
spec 53977 1 53988
mp 953 53989 6063
imp 7468 53968
imp 53961 53991
imp 48892 53848
imp 1541 53993
all 53994
spec 53995 5 6063
spec 53992 1 53996
mp 953 53997 6063
mp 7247 53998 6063
mp 53576 53990 53999
intro 54000
spec 48972 261 48973
spec 26656 261 26657
mp 1062 54003 6063
mp 4884 54002 54004
mp 53957 54005 6063
mp 953 54001 54006
mp 53482 6063 54007
intro 54008
* 6 496
s 54010
= 184 54011
imp 54012 89
all 54013
imp 54014 89
* 1 54011
+ 54016 17
= 142 54017
imp 54018 89
all 54019
imp 54020 89
imp 54021 89
imp 54015 54022
imp 54023 89
subst 476 5 261 6063 17110
* 1058 992
s 54026
= 7 54027
imp 54028 89
all 54029
imp 54030 89
* 1 54027
+ 54032 5
= 1604 54033
imp 54034 89
all 54035
imp 54036 89
imp 54037 89
imp 54031 54038
imp 54039 89
* 2026 496
s 54041
= 7 54042
imp 54043 89
all 54044
imp 54045 89
* 1 54042
+ 54047 5
= 142 54048
imp 54049 89
all 54050
imp 54051 89
imp 54052 89
imp 54046 54053
imp 54054 89
= 260 54027
imp 54056 89
all 54057
imp 54058 89
+ 54032 142
= 1604 54060
imp 54061 89
all 54062
imp 54063 89
imp 54064 89
imp 54059 54065
imp 54066 89
* 2026 1604
s 54068
= 1652 54069
imp 54070 89
all 54071
imp 54072 89
* 1 54069
+ 54074 261
= 1739 54075
imp 54076 89
all 54077
imp 54078 89
imp 54079 89
imp 54073 54080
imp 54081 89
= 7 54069
imp 54083 89
all 54084
imp 54085 89
+ 54074 5
= 1739 54087
imp 54088 89
all 54089
imp 54090 89
imp 54091 89
imp 54086 54092
imp 54093 89
imp 54094 7409
imp 54082 54095
* 1798 1739
s 54097
= 184 54098
imp 54099 89
all 54100
imp 54101 89
* 1 54098
+ 54103 17
= 2720 54104
imp 54105 89
all 54106
imp 54107 89
imp 54108 89
imp 54102 54109
imp 54110 89
= 7 54098
imp 54112 89
all 54113
imp 54114 89
+ 54103 5
= 2720 54116
imp 54117 89
all 54118
imp 54119 89
imp 54120 89
imp 54115 54121
imp 54122 89
imp 54123 119
imp 54111 54124
all 54125
spec 8234 261 8255
spec 54126 127 54127
spec 54096 1 54128
mp 54067 54129 6063
mp 54040 54130 6063
subst 54055 127 1 54131 6063
intro 54132
* 6 1604
s 54134
= 184 54135
imp 54136 89
all 54137
imp 54138 89
* 1 54135
+ 54140 17
= 1739 54141
imp 54142 89
all 54143
imp 54144 89
imp 54145 89
imp 54139 54146
imp 54147 89
subst 2986 261 5 54025 19444
subst 54148 5 261 54149 6063
mp 54040 54133 54150
subst 54024 261 5 54025 54151
mp 53482 6063 54152
intro 54153
mp 53957 54009 54154
intro 54155
dne 54156
intro 54157
intro 54158
gen 54159
gen 54160
mp 53759 53956 54161
intro 54162
intro 54163
mp 53781 6063 6063
intro 54165
intro 54166
mp 53783 6063 54167
intro 54168
dne 54169
mp 53781 54164 54170
intro 54171
mp 53777 6063 6063
intro 54173
intro 54174
mp 53783 6063 54175
intro 54176
dne 54177
mp 53777 54172 54178
intro 54179
mp 53784 54180 6063
mp 53955 6063 54181
intro 54182
gen 54183
mp 53786 53948 54184
intro 54185
dne 54186
mp 53762 6063 54187
intro 54188
gen 54189
mp 53738 53755 54190
intro 54191
dne 54192
mp 53736 6063 54193
intro 54194
gen 54195
mp 53682 52569 54196
intro 54197
dne 54198
intro 54199
= 25 183
imp 54201 89
all 54202
imp 54203 89
imp 201 123
imp 54204 54205
spec 139 208 51780
spec 54206 17 54207
spec 117 1 6063
mp 117 54208 54209
mp 785 54210 6063
mp 693 54200 54211
intro 54212
intro 54213
gen 54214
mp 53701 53725 54215
mp 53685 53688 54216
intro 54217
intro 54218
intro 54219
gen 54220
gen 54221
gen 54222
gen 54223
mp 935 53676 54224
intro 54225
mp 325 6063 6063
intro 54227
intro 54228
mp 327 6063 54229
intro 54230
dne 54231
+ 5 320
= 54233 142
spec 16407 320 6063
* 5 344
+ 17 54236
= 54237 1
subst 3686 142 321 6063 12831
spec 26974 320 26975
subst 54238 321 142 54239 54240
mp 54234 54235 54241
intro 54242
mp 16409 6063 54243
intro 54244
gen 54245
mp 324 54232 54246
intro 54247
dne 54248
intro 54249
gen 54250
gen 54251
gen 54252
gen 54253
mp 902 54226 54254
intro 54255
s 44426
* 54257 1
* 53764 17
s 54259
= 54258 54260
imp 54261 89
all 54262
imp 54263 89
imp 2456 54264
all 54265
imp 54266 89
all 54267
imp 219 738
imp 659 54269
all 54270
* 6 398
s 54272
* 54273 1
* 48801 17
s 54275
= 54274 54276
imp 54277 89
all 54278
imp 54279 89
imp 785 54280
all 54281
imp 54282 89
all 54283
imp 54284 89
imp 54271 54285
imp 730 54286
spec 802 17 6063
spec 54287 5 54288
mp 840 54289 6063
mp 847 54290 6063
= 422 53764
imp 54292 89
all 54293
imp 54294 89
+ 53769 127
= 5 54296
imp 54297 89
all 54298
imp 54299 89
imp 54300 89
imp 54295 54301
imp 54302 89
imp 968 53482
imp 953 54304
all 54305
all 54306
imp 54307 89
imp 54303 54308
imp 54309 89
imp 54310 89
all 54311
imp 54312 89
* 344 5
s 54314
* 343 261
+ 54316 17
* 54315 54317
+ 261 54318
= 54319 350
imp 54320 89
all 54321
imp 54322 89
imp 54323 89
imp 348 54324
imp 54325 89
* 53791 127
s 54327
* 53790 491
+ 54329 142
* 54328 54330
+ 491 54331
= 54332 866
imp 54333 89
all 54334
imp 54335 89
imp 54336 89
imp 864 54337
imp 54338 89
imp 873 54339
imp 858 54340
all 54341
all 54342
imp 54343 89
imp 54326 54344
imp 54345 89
s 329
* 314 142
+ 54348 5
* 54347 54349
+ 142 54350
spec 54311 54351 6063
= 25 343
imp 54353 89
all 54354
imp 54355 89
imp 136 26655
spec 190 5 6063
spec 54357 314 54358
= 143 343
imp 54360 89
all 54361
imp 54362 89
imp 7886 136
imp 28488 54364
spec 15457 127 15458
spec 54365 314 54366
mp 26959 54367 6063
+ 6984 1
= 54369 343
imp 54370 89
all 54371
imp 54372 89
= 143 6984
imp 54374 89
all 54375
imp 54376 89
* 51 261
= 1597 54378
imp 54379 89
all 54380
imp 54381 89
+ 54378 1
= 54383 5
imp 54384 89
all 54385
imp 54386 89
imp 54387 7886
imp 54382 54388
spec 12791 41202 12793
spec 54389 314 54390
= 127 41202
spec 7887 41202 7888
= 1 6984
spec 56 127 6063
refl 41202
law 54396
subst 54394 41202 127 54395 54397
mp 54392 54393 54398
mp 54377 54391 54399
= 54383 267
imp 54401 89
all 54402
imp 54403 89
imp 7886 54404
imp 40704 54405
+ 7549 1
= 54407 516
imp 54408 89
all 54409
imp 54410 89
imp 123 54411
imp 36987 54412
all 54413
= 54407 163
imp 54415 89
all 54416
imp 54417 89
imp 123 54418
imp 840 54419
all 54420
all 54421
spec 172 51 6063
spec 54422 183 54423
spec 54414 127 54424
spec 54406 127 54425
mp 16572 54426 16607
mp 16586 54427 28460
mp 54373 54400 54428
mp 54363 54368 54429
mp 54356 54359 54430
mp 348 6063 54431
* 1 54349
+ 54433 142
* 54434 315
+ 54435 5
= 54351 54436
spec 54321 54434 6063
s 817
* 54439 54317
+ 261 54440
* 1 54317
+ 54442 261
* 54443 344
+ 54444 17
= 54441 54445
* 53764 1
s 54447
* 53763 398
+ 54449 5
* 54448 54450
+ 398 54451
* 1 54450
+ 54453 398
* 54454 53764
+ 54455 5
= 54452 54456
all 54457
* 53791 1
s 54459
* 53790 17
+ 54461 5
* 54460 54462
+ 17 54463
* 1 54462
+ 54465 17
* 54466 53791
+ 54467 5
= 54464 54468
all 54469
all 54470
spec 815 314 6063
spec 54471 142 54472
spec 54458 5 54473
spec 54446 1 54474
mp 54437 54438 54475
intro 54476
mp 54323 54432 54477
intro 54478
mp 54326 6063 54479
* 860 1
= 54481 54331
imp 54482 89
all 54483
imp 54484 89
* 53072 1
= 54486 5
imp 54487 89
all 54488
imp 54489 89
= 27763 53093
imp 54491 89
all 54492
imp 54493 89
imp 54494 89
imp 53092 54495
imp 54496 89
imp 54490 54497
imp 53100 54498
+ 54449 127
* 54260 54500
= 184 53102
imp 54502 89
all 54503
imp 54504 89
+ 53107 17
= 992 54506
imp 54507 89
all 54508
imp 54509 89
imp 54510 89
imp 54505 54511
imp 54512 89
* 53102 1
= 54514 5
imp 54515 89
all 54516
imp 54517 89
= 17634 54506
imp 54519 89
all 54520
imp 54521 89
imp 54522 89
imp 54505 54523
imp 54524 89
imp 54518 54525
imp 54513 54526
all 54527
* 7953 1
= 54529 5
imp 54530 89
all 54531
imp 54532 89
= 17571 7959
imp 54534 89
all 54535
imp 54536 89
imp 54537 89
imp 7957 54538
imp 54539 89
imp 54533 54540
imp 7966 54541
all 54542
all 54543
= 17569 350
imp 54545 89
all 54546
imp 54547 89
imp 54548 89
imp 348 54549
imp 54550 89
imp 821 54551
imp 7989 54552
all 54553
all 54554
all 54555
spec 835 398 6063
spec 54556 261 54557
spec 54544 5 54558
spec 54528 1 54559
spec 54499 54501 54560
mp 873 54561 6063
= 54481 54328
imp 54563 89
all 54564
imp 54565 89
* 1058 491
s 54567
* 54568 142
s 54569
= 54486 54570
imp 54571 89
all 54572
imp 54573 89
* 54570 5
= 54486 54575
imp 54576 89
all 54577
imp 54578 89
imp 54574 54579
= 54514 17
imp 54581 89
all 54582
imp 54583 89
= 54514 69
imp 54585 89
all 54586
imp 54587 89
imp 54584 54588
all 54589
spec 678 54257 6063
spec 54590 54260 54591
spec 54580 54500 54592
* 6 491
s 54594
* 54595 1
= 54596 54570
imp 54597 89
all 54598
imp 54599 89
imp 4760 54600
spec 54601 5 6063
mp 858 54602 6063
mp 54566 54593 54603
mp 54485 54562 54604
intro 54605
intro 54606
gen 54607
gen 54608
mp 54343 54480 54609
intro 54610
mp 54346 54352 54611
intro 54612
mp 54313 6063 54613
intro 54614
gen 54615
mp 54268 54291 54616
intro 54617
dne 54618
intro 54619
intro 54620
intro 54621
gen 54622
gen 54623
gen 54624
gen 54625
mp 897 54256 54626
intro 54627
mp 348 6063 6063
intro 54629
intro 54630
mp 356 6063 54631
intro 54632
dne 54633
mp 348 6063 54634
mp 354 6063 6063
intro 54636
intro 54637
mp 356 6063 54638
intro 54639
dne 54640
= 35009 54296
imp 54642 89
all 54643
imp 54644 89
= 54447 17
imp 54646 89
all 54647
+ 53796 142
= 5396 54649
imp 54650 89
all 54651
imp 54652 89
* 8 53764
+ 54654 127
= 35009 54655
spec 54651 8 6063
* 18 53791
+ 54658 142
= 4172 54659
* 5 53764
+ 54661 127
subst 2704 398 54662 6063 24592
* 17 53791
+ 54664 142
+ 54665 1
= 54666 54659
* 53791 5
= 1 54668
refl 54447
law 54670
subst 54669 54447 17 6063 54671
subst 2277 17 54447 54672 8010
+ 54665 54668
= 54674 1
* 1 43406
* 5 43406
+ 620 127
+ 54677 54678
+ 5 54679
+ 10704 54680
+ 54676 54681
+ 1 54682
= 1 54659
= 54659 1
+ 54677 620
+ 5 54686
+ 10704 54687
+ 54676 54688
+ 1 54689
+ 54690 127
* 5 37520
* 17 37520
+ 54693 9458
+ 17 54694
+ 399 54695
+ 54692 54696
+ 5 54697
+ 54698 142
= 54699 1
+ 54689 127
+ 1 54701
+ 54697 142
+ 5 54703
= 54704 8
= 54703 1
+ 54688 127
+ 54676 54707
+ 54696 142
+ 54692 54709
+ 54692 1
= 54710 54711
= 54709 1
+ 54687 127
+ 10704 54714
+ 54695 142
+ 399 54716
= 54717 29659
= 54716 1
+ 54686 127
+ 5 54720
+ 54694 142
+ 17 54722
= 54723 25
+ 54694 1
+ 9458 1
+ 54693 54726
= 54725 54727
* 127 37526
+ 54729 5
+ 54730 1
+ 54729 8
= 54731 54732
all 54733
spec 23 54677 6063
spec 54734 620 54735
spec 54728 127 54736
refl 54721
law 54738
subst 54724 54720 54679 54737 54739
+ 54695 1
+ 17 54725
= 54741 54742
spec 17687 54686 17688
spec 54743 127 54744
subst 54719 54721 54680 54740 54745
refl 54715
law 54747
subst 54718 54714 54680 54746 54748
+ 54696 1
+ 399 54741
= 54750 54751
+ 9214 5
+ 54753 1
+ 9214 8
= 54754 54755
all 54756
spec 23 10704 6063
spec 54757 54687 54758
spec 54752 127 54759
subst 54713 54715 54681 54749 54760
refl 54708
law 54762
subst 54712 54707 54681 54761 54763
+ 54697 1
+ 54692 54750
= 54765 54766
* 17 37526
+ 54768 5
+ 54769 1
+ 54768 8
= 54770 54771
all 54772
spec 23 54676 6063
spec 54773 54688 54774
spec 54767 127 54775
subst 54706 54708 54682 54764 54776
refl 54702
law 54778
subst 54705 54701 54682 54777 54779
+ 54698 1
+ 5 54765
= 54781 54782
spec 22 54689 25857
spec 54783 127 54784
subst 54700 54702 54683 54780 54785
= 54659 25254
= 54658 1
+ 43406 261
+ 51 54789
* 13 54790
+ 37520 398
+ 51 54792
* 17642 54793
= 54794 1
+ 54676 10704
+ 1 54796
+ 54797 54687
+ 54692 399
+ 5 54799
+ 54800 54695
= 54801 1
+ 54796 54687
+ 1 54803
+ 54799 54695
+ 5 54805
= 54806 8
+ 54799 1
+ 54692 29659
= 54808 54809
spec 54773 10704 54774
spec 54810 54687 54811
refl 54804
law 54813
subst 54807 54803 54689 54812 54814
+ 54800 1
+ 5 54808
= 54816 54817
spec 22 54796 25857
spec 54818 54687 54819
subst 54802 54804 54690 54815 54820
* 1 54790
* 5 54790
+ 54822 54823
* 5 54793
* 17 54793
+ 54825 54826
= 54827 1
+ 54797 54823
+ 54800 54826
= 54830 54816
= 54826 1
* 5 54789
+ 7383 54833
* 17 54792
+ 13480 54835
= 54836 1
+ 5 54833
+ 17 54835
= 54839 25
+ 37520 1
* 17 54841
+ 54693 70
= 54842 54843
* 127 8
+ 163 555
= 54845 54846
all 54847
spec 74 5 6063
spec 54848 43406 54849
spec 54844 261 54850
refl 54838
law 54852
subst 54840 54833 54686 54851 54853
+ 1 54835
= 54836 54855
refl 54834
law 54857
subst 54856 7383 5 16525 54858
subst 54837 54838 54687 54854 54859
* 17 246
+ 13480 70
= 54861 54862
spec 54848 51 54849
spec 54863 54789 54864
subst 54832 54834 54687 54860 54865
refl 54829
law 54867
subst 54831 54823 54687 54866 54868
+ 1 54826
= 54827 54870
= 54825 1
* 1 54789
+ 52 54873
* 5 54792
+ 7383 54875
= 54876 1
+ 1 54873
+ 5 54875
= 54879 8
* 5 54841
+ 54692 59
= 54881 54882
spec 73 43406 10712
spec 54883 261 54884
refl 54878
law 54886
subst 54880 54873 54796 54885 54887
+ 1 54875
= 54876 54889
refl 54874
law 54891
subst 54890 52 1 7506 54892
subst 54877 54878 54797 54888 54893
* 5 246
+ 7383 59
= 54895 54896
spec 73 51 10712
spec 54897 54789 54898
subst 54872 54874 54797 54894 54899
refl 54824
law 54901
subst 54871 54822 54797 54900 54902
subst 54828 54829 54798 54869 54903
* 17642 1
+ 59 70
= 54905 54906
spec 80 1 6063
spec 79 5 54908
spec 54907 54790 54909
subst 54795 54824 54798 54904 54910
subst 54795 54798 54690 54821 54911
* 13 53764
* 17642 53791
= 54914 54905
= 53791 1
+ 54789 51
+ 54792 51
= 54918 1
+ 43406 30171
+ 37520 246
+ 51 54841
= 54921 54922
+ 37526 8
+ 5 37538
= 54924 54925
all 54926
spec 34 43406 6063
spec 54927 51 54928
spec 54923 261 54929
+ 43406 25874
+ 37520 13502
= 54932 54841
refl 54931
law 54934
subst 54933 25874 30171 33206 54935
+ 54792 1
+ 37520 2128
= 54937 54938
+ 37526 5
+ 54940 1
= 54941 54924
all 54942
spec 23 43406 6063
spec 54943 261 54944
spec 54939 51 54945
subst 54919 54931 54920 54936 54946
subst 54919 54920 54790 54930 54947
s 54789
= 1 54918
+ 54789 0
s 54951
+ 54792 0
s 54953
= 54954 208
add0 54789
law 54956
refl 54952
law 54958
subst 54955 54951 54789 54957 54959
addS 54789 0
law 54961
subst 54919 54952 54949 54960 54962
refl 54917
law 54964
subst 54950 54917 54949 54963 54965
= 53791 208
= 53790 1
* 25869 261
* 30171 398
= 54970 1
+ 261 43406
spec 33204 43406 33205
+ 54378 43406
+ 7895 37520
+ 1 37520
= 54975 54976
spec 56 261 6063
refl 54974
law 54979
subst 54977 54378 261 54978 54980
* 30171 1
+ 55 2013
= 54982 54983
spec 10746 142 10747
spec 54984 261 54985
subst 54971 54974 54972 54981 54986
subst 54971 54972 54789 54973 54987
= 53790 35664
refl 53763
law 54990
subst 54989 259 25869 30249 54991
subst 54968 54969 54789 54988 54992
refl 53764
law 54994
subst 54967 53763 54789 54993 54995
subst 54916 54949 54917 54966 54996
subst 54916 54917 54790 54948 54997
refl 54913
law 54999
subst 54915 53764 54790 54998 55000
= 54658 53796
refl 54654
law 55003
subst 55002 8 13 33226 55004
subst 54788 54913 54791 55001 55005
subst 54788 54791 54690 54912 55006
refl 54655
law 55008
subst 54787 54654 54690 55007 55009
subst 54685 54691 54683 54786 55010
subst 54684 54655 54683 55011 55009
+ 54680 54797
+ 9458 142
+ 54693 55014
+ 17 55015
+ 55016 54800
= 55017 1
+ 10704 54679
+ 54676 55019
+ 1 55020
+ 5 55021
+ 399 55015
+ 54692 55023
+ 5 55024
+ 17 55025
= 55026 1
+ 5 55020
+ 1 55028
+ 17 55024
+ 5 55030
= 55031 8
= 55030 1
+ 5 55019
+ 54676 55034
+ 17 55023
+ 54692 55036
= 55037 54711
+ 17 29659
+ 399 25
= 55039 55040
spec 25621 10704 25622
spec 55041 54679 55042
refl 55035
law 55044
subst 55038 55034 54681 55043 55045
+ 17 54711
+ 54692 25
= 55047 55048
spec 25621 54676 25622
spec 55049 55019 55050
subst 55033 55035 54682 55046 55051
refl 55029
law 55053
subst 55032 55028 54682 55052 55054
spec 32 55020 25623
subst 55027 55029 54683 55055 55056
+ 54679 54797
+ 5 55058
+ 55015 54800
+ 17 55060
= 55061 25
= 55060 1
+ 10704 54678
+ 54676 55064
+ 1 55065
+ 54677 55066
+ 399 55014
+ 54692 55068
+ 5 55069
+ 54693 55070
= 55071 1
+ 54677 55065
+ 1 55073
+ 54693 55069
+ 5 55075
= 55076 8
= 55075 1
+ 54677 55064
+ 54676 55079
+ 54693 55068
+ 54692 55081
= 55082 54711
+ 54693 29659
+ 54693 1
+ 399 55085
= 55084 55086
+ 54729 1
+ 5 55088
= 54732 55089
all 55090
spec 34 54677 6063
spec 55091 10704 55092
spec 55087 54678 55093
refl 55080
law 55095
subst 55083 55079 55019 55094 55096
+ 54693 54711
+ 54692 55085
= 55098 55099
spec 55091 54676 55092
spec 55100 55064 55101
subst 55078 55080 55020 55097 55102
refl 55074
law 55104
subst 55077 55073 55020 55103 55105
+ 54693 8
+ 5 55085
= 55107 55108
spec 55091 1 55092
spec 55109 55065 55110
subst 55072 55074 55021 55106 55111
+ 54678 54797
+ 54677 55113
+ 55014 54800
+ 54693 55115
= 55116 55085
= 55115 1
+ 10704 127
+ 54676 55119
+ 1 55120
+ 620 55121
+ 399 142
+ 54692 55123
+ 5 55124
+ 9458 55125
= 55126 1
+ 620 55120
+ 1 55128
+ 9458 55124
+ 5 55130
= 55131 8
= 55130 1
+ 620 55119
+ 54676 55134
+ 9458 55123
+ 54692 55136
= 55137 54711
+ 9458 29659
+ 399 54726
= 55139 55140
+ 9489 8
+ 5 30508
= 55142 55143
all 55144
spec 34 620 6063
spec 55145 10704 55146
spec 55141 127 55147
refl 55135
law 55149
subst 55138 55134 55064 55148 55150
+ 9458 54711
+ 54692 54726
= 55152 55153
spec 55145 54676 55146
spec 55154 55119 55155
subst 55133 55135 55065 55151 55156
refl 55129
law 55158
subst 55132 55128 55065 55157 55159
+ 9458 8
+ 5 54726
= 55161 55162
spec 55145 1 55146
spec 55163 55120 55164
subst 55127 55129 55066 55160 55165
+ 127 54797
+ 620 55167
+ 142 54800
+ 9458 55169
= 55170 54726
= 55169 1
+ 127 54796
+ 1 55173
+ 142 54799
+ 5 55175
= 55176 8
= 55175 1
+ 127 10704
+ 54676 55179
+ 142 399
+ 54692 55181
= 55182 54711
spec 30205 10704 30206
refl 55180
law 55185
subst 55183 55179 55119 55184 55186
+ 142 54711
+ 54692 143
= 55188 55189
spec 25688 54676 25689
spec 55190 10704 55191
subst 55178 55180 55120 55187 55192
refl 55174
law 55194
subst 55177 55173 55120 55193 55195
spec 25654 54796 25690
subst 55172 55174 55121 55196 55197
refl 55168
law 55199
subst 55171 55167 55121 55198 55200
+ 55014 1
+ 9458 143
= 55202 55203
+ 9489 5
+ 55205 1
= 55206 55142
all 55207
spec 23 620 6063
spec 55208 127 55209
spec 55204 54797 55210
subst 55118 55168 55122 55201 55211
subst 55118 55122 55066 55166 55212
refl 55114
law 55214
subst 55117 55113 55066 55213 55215
+ 55015 1
+ 54693 55202
= 55217 55218
spec 54734 54678 54735
spec 55219 54797 55220
subst 55063 55114 55067 55216 55221
subst 55063 55067 55021 55112 55222
refl 55059
law 55224
subst 55062 55058 55021 55223 55225
+ 55016 1
+ 17 55217
= 55227 55228
spec 17687 54679 17688
spec 55229 54797 55230
subst 55018 55059 55022 55226 55231
subst 55018 55022 54683 55057 55232
+ 54680 54447
+ 55016 54668
= 55235 55227
= 54668 1
* 54790 1
* 54793 5
= 55239 1
* 54789 1
+ 55 55241
* 54792 5
+ 379 55243
= 55244 1
+ 1 55241
+ 5 55243
= 55247 8
= 55243 1
+ 47619 2013
* 37520 5
+ 55251 14807
= 55252 1
+ 54676 2013
+ 54692 14807
= 55255 54711
= 2178 35664
spec 66 261 6063
spec 55257 1 55258
refl 55254
law 55260
subst 55256 2013 10704 55259 55261
= 55252 46137
= 55251 1
* 142 10704
* 261 399
= 55266 1
* 4037 261
spec 10795 261 10796
* 1952 261
* 2362 398
= 55271 35664
spec 47590 1 47591
refl 55270
law 55274
subst 55272 1952 4037 55273 55275
= 1 55271
spec 47676 1 47677
spec 42726 261 55278
subst 55277 55270 55265 55279 55275
subst 55267 55270 55268 55276 55280
subst 55267 55268 54676 55269 55281
* 261 14807
= 55283 2013
refl 47620
law 55285
subst 55284 2013 10704 55259 55286
* 37520 1
* 261 2178
= 55288 55289
spec 47676 261 47677
spec 55290 1 55291
subst 55264 47620 55265 55287 55292
subst 55264 55265 54676 55282 55293
refl 55250
law 55295
subst 55263 47619 54676 55294 55296
subst 55253 55254 54796 55262 55297
* 54792 1
+ 55288 2178
= 55299 55300
* 54940 1
* 37526 1
+ 55303 59
= 55302 55304
all 55305
spec 80 43406 6063
spec 55306 261 55307
spec 55301 1 55308
subst 55249 55250 54796 55298 55309
refl 55246
law 55311
subst 55248 55241 54796 55310 55312
+ 1 55243
= 55244 55314
refl 55242
law 55316
subst 55315 55 1 8161 55317
subst 55245 55246 54797 55313 55318
* 54793 1
+ 55 55299
= 55320 55321
spec 10746 54789 10747
spec 55322 1 55323
subst 55240 55242 54797 55319 55324
= 54668 64
subst 55326 53764 54790 54998 54671
subst 55237 55238 54797 55325 55327
refl 55234
law 55329
subst 55236 54447 54797 55328 55330
+ 1 54668
= 54674 55332
= 54665 1
= 54665 25254
= 54664 1
= 54664 70
refl 54661
law 55338
subst 55337 53764 54790 54998 55339
subst 55336 54823 54687 54866 55340
refl 54662
law 55342
subst 55335 54661 54687 55341 55343
subst 55334 54714 54680 54746 55344
+ 54662 54447
refl 55346
law 55347
subst 55333 54662 54680 55345 55348
subst 54675 55234 55013 55331 55349
subst 54675 55013 54683 55233 55350
subst 54675 54683 54655 55012 55351
subst 54667 54447 17 54673 55352
subst 54660 54662 398 54663 55353
mp 54656 54657 55354
intro 55355
mp 54653 6063 55356
intro 55357
gen 55358
mp 54648 6063 55359
intro 55360
dne 55361
mp 54645 6063 55362
intro 55363
gen 55364
mp 353 54641 55365
intro 55366
dne 55367
mp 826 54635 55368
intro 55369
intro 55370
intro 55371
gen 55372
gen 55373
gen 55374
gen 55375
gen 55376
mp 836 54628 55377
intro 55378
* 936 2488
+ 127 55380
= 55381 1
* 127 127
* 17 55383
* 1 55384
+ 17 2615
+ 5 55386
+ 55385 55387
+ 42684 55388
+ 36296 55389
+ 64 55390
* 5 2488
+ 55392 127
* 55393 259
+ 55394 17
= 1 55395
= 55395 1
+ 55385 55386
+ 42684 55398
+ 36296 55399
+ 64 55400
+ 55401 5
* 5 2610
* 127 14560
* 5 55404
+ 127 35351
+ 55405 55406
+ 42686 55407
+ 55403 55408
+ 1408 55409
+ 55410 17
= 55411 1
+ 55400 5
+ 64 55413
+ 55409 17
+ 1408 55415
= 55416 6109
= 55415 1
+ 55399 5
+ 36296 55419
+ 55408 17
+ 55403 55421
+ 55403 1
= 55422 55423
= 55421 1
+ 55398 5
+ 42684 55426
+ 55407 17
+ 42686 55428
+ 42686 1
= 55429 55430
= 55428 1
+ 55386 5
+ 55385 55433
+ 55406 17
+ 55405 55435
+ 55405 1
= 55436 55437
= 55435 1
+ 5 2615
+ 17 55440
spec 25778 2615 25779
+ 2615 5
+ 17 55443
+ 35351 17
+ 127 55445
= 55446 128
+ 35351 1
+ 1 35351
= 55448 55449
spec 15 2615 6063
spec 55450 5 55451
refl 55444
law 55453
subst 55447 55443 55440 55452 55454
+ 55406 1
+ 127 55448
= 55456 55457
spec 25748 2615 25749
spec 55458 5 55459
subst 55439 55444 55441 55455 55460
subst 55439 55441 55387 55442 55461
refl 55434
law 55463
subst 55438 55433 55387 55462 55464
+ 55407 1
+ 55405 55456
= 55466 55467
* 142 5898
* 17 55469
+ 55470 5
+ 55471 1
+ 55470 8
= 55472 55473
all 55474
spec 23 55385 6063
spec 55475 55386 55476
spec 55468 5 55477
subst 55432 55434 55388 55465 55478
refl 55427
law 55480
subst 55431 55426 55388 55479 55481
+ 55408 1
+ 42686 55466
= 55483 55484
* 17 43406
+ 55486 5
+ 55487 1
+ 55486 8
= 55488 55489
all 55490
spec 23 42684 6063
spec 55491 55398 55492
spec 55485 5 55493
subst 55425 55427 55389 55482 55494
refl 55420
law 55496
subst 55424 55419 55389 55495 55497
+ 55409 1
+ 55403 55483
= 55499 55500
* 17 1066
+ 55502 5
+ 55503 1
+ 55502 8
= 55504 55505
all 55506
spec 23 36296 6063
spec 55507 55399 55508
spec 55501 5 55509
subst 55418 55420 55390 55498 55510
refl 55414
law 55512
subst 55417 55413 55390 55511 55513
+ 55410 1
+ 1408 55499
= 55515 55516
+ 55443 1
+ 2615 8
= 55518 55519
all 55520
spec 23 64 6063
spec 55521 55400 55522
spec 55517 5 55523
subst 55412 55414 55391 55514 55524
= 55395 42
= 55394 1
+ 42684 17
+ 64 55528
* 55529 30169
+ 42686 127
+ 1408 55531
* 55532 25869
= 55533 1
+ 64 36296
+ 55535 55399
+ 1408 55403
+ 55537 1
+ 1408 55423
= 55538 55539
spec 55521 36296 55522
spec 55540 55399 55541
* 64 30169
* 55528 30169
+ 55543 55544
* 1408 25869
* 55531 25869
+ 55546 55547
= 55548 1
+ 55535 55544
+ 55537 55547
= 55551 55538
= 55547 1
+ 42684 55385
+ 55554 55386
+ 42686 55405
+ 55556 1
+ 42686 55437
= 55557 55558
spec 55491 55385 55492
spec 55559 55386 55560
* 42684 30169
* 17 30169
+ 55562 55563
* 42686 25869
* 127 25869
+ 55565 55566
= 55567 1
+ 55554 55563
+ 55556 55566
= 55570 55557
= 55566 1
+ 13480 2615
+ 12548 35351
= 55574 55449
refl 55573
law 55576
subst 55575 13480 17 13485 55577
spec 13491 127 13497
subst 55572 55573 55386 55578 55579
refl 55569
law 55581
subst 55571 55563 55386 55580 55582
+ 1 55566
= 55567 55584
= 55565 1
* 42684 51
* 42684 127
+ 55587 55588
* 42686 51
* 42686 142
+ 55590 55591
= 55592 1
+ 42684 55588
+ 42686 55591
= 55595 55430
= 55591 1
* 2615 127
* 1 55598
* 35351 142
* 5 55600
= 55601 59
spec 39803 127 39804
refl 55599
law 55604
subst 55602 55598 55384 55603 55605
* 42686 1
* 5 39801
= 55607 55608
spec 85 2615 10677
spec 55609 127 55610
subst 55597 55599 55385 55606 55611
refl 55594
law 55613
subst 55596 55588 55385 55612 55614
+ 1 55591
= 55592 55616
spec 53 42684 6063
refl 55589
law 55619
subst 55617 55587 42684 55618 55620
subst 55593 55594 55554 55615 55621
* 42686 246
+ 55590 55607
= 55623 55624
* 55486 8
* 55486 5
* 55486 1
+ 55627 55628
= 55626 55629
all 55630
spec 74 42684 6063
spec 55631 51 55632
spec 55625 127 55633
subst 55586 55589 55554 55622 55634
refl 55564
law 55636
subst 55585 55562 55554 55635 55637
subst 55568 55569 55555 55583 55638
* 55531 1
+ 55607 555
= 55640 55641
* 55487 1
+ 55628 59
= 55643 55644
all 55645
spec 80 42684 6063
spec 55646 17 55647
spec 55642 30169 55648
subst 55553 55564 55555 55639 55649
subst 55553 55555 55399 55561 55650
refl 55550
law 55652
subst 55552 55544 55399 55651 55653
+ 1 55547
= 55548 55655
= 55546 1
* 64 51
+ 55658 36148
* 1408 51
+ 55660 36288
= 55661 1
+ 64 36148
+ 1408 36288
= 55664 6109
refl 55663
law 55666
subst 55665 36148 36296 36303 55667
+ 1 36288
= 55661 55669
spec 53 64 6063
refl 55659
law 55672
subst 55670 55658 64 55671 55673
subst 55662 55663 55535 55668 55674
* 1408 246
+ 55660 36299
= 55676 55677
* 2615 8
+ 39781 39764
= 55679 55680
all 55681
spec 74 64 6063
spec 55682 51 55683
spec 55678 127 55684
subst 55657 55659 55535 55675 55685
refl 55545
law 55687
subst 55656 55543 55535 55686 55688
subst 55549 55550 55536 55654 55689
* 55532 1
+ 36299 55640
= 55691 55692
* 55443 1
+ 39764 59
= 55694 55695
all 55696
spec 80 64 6063
spec 55697 55528 55698
spec 55693 30169 55699
subst 55534 55545 55536 55690 55700
subst 55534 55536 55401 55542 55701
* 55529 282
* 55532 259
= 55704 55691
refl 55703
law 55706
subst 55705 282 30169 30226 55707
= 55394 8548
= 55393 1
+ 64 42684
+ 55711 17
+ 1408 42686
+ 55713 1
+ 1408 55430
= 55714 55715
spec 55521 42684 55522
spec 55716 17 55717
= 55393 4172
= 55392 1
* 1 55440
* 5 25
+ 1408 59
= 55722 55723
spec 73 5 10712
spec 55724 2615 55725
= 55392 59
= 2488 1
= 2488 42
refl 805
law 55730
subst 55729 719 2615 36639 55731
subst 55728 55443 55440 55452 55732
refl 808
law 55734
subst 55727 805 55440 55733 55735
subst 55720 55721 55711 55726 55736
refl 809
law 55738
subst 55719 808 55711 55737 55739
subst 55710 55712 55529 55718 55740
refl 810
law 55742
subst 55709 809 55529 55741 55743
subst 55527 55703 55530 55708 55744
subst 55527 55530 55401 55702 55745
refl 811
law 55747
subst 55526 810 55401 55746 55748
subst 55397 55402 55391 55525 55749
subst 55396 811 55391 55750 55748
+ 55385 55440
+ 42684 55752
+ 36296 55753
+ 64 55754
+ 17 55755
+ 17 35351
+ 55405 55757
+ 42686 55758
+ 55403 55759
+ 1408 55760
+ 127 55761
= 55762 1
+ 17 55754
+ 64 55764
+ 127 55760
+ 1408 55766
= 55767 6109
= 55766 1
+ 17 55753
+ 36296 55770
+ 127 55759
+ 55403 55772
= 55773 55423
= 55772 1
+ 17 55752
+ 42684 55776
+ 127 55758
+ 42686 55778
= 55779 55430
= 55778 1
+ 55385 55441
+ 127 55757
+ 55405 55783
= 55784 55437
refl 55782
law 55786
subst 55785 55441 55387 55442 55787
+ 127 55437
+ 55405 128
= 55789 55790
spec 25655 55385 25656
spec 55791 55440 55792
subst 55781 55782 55388 55788 55793
refl 55777
law 55795
subst 55780 55776 55388 55794 55796
+ 127 55430
+ 42686 128
= 55798 55799
spec 25655 42684 25656
spec 55800 55752 55801
subst 55775 55777 55389 55797 55802
refl 55771
law 55804
subst 55774 55770 55389 55803 55805
+ 127 55423
+ 55403 128
= 55807 55808
spec 25655 36296 25656
spec 55809 55753 55810
subst 55769 55771 55390 55806 55811
refl 55765
law 55813
subst 55768 55764 55390 55812 55814
+ 127 6109
+ 1408 128
= 55816 55817
spec 25655 64 25656
spec 55818 55754 55819
subst 55763 55765 55391 55815 55820
= 55381 128
= 55380 1
+ 1 1295
+ 51 55824
* 55825 55440
+ 5 1168
+ 51 55827
* 55828 55757
= 55829 1
+ 36296 55554
+ 64 55831
+ 55440 55832
+ 55403 55556
+ 1408 55834
+ 55757 55835
= 55836 1
+ 55385 2615
+ 42684 55838
+ 36296 55839
+ 64 55840
+ 5 55841
+ 55405 35351
+ 42686 55843
+ 55403 55844
+ 1408 55845
+ 17 55846
= 55847 1
+ 5 55840
+ 64 55849
+ 17 55845
+ 1408 55851
= 55852 6109
= 55851 1
+ 5 55839
+ 36296 55855
+ 17 55844
+ 55403 55857
= 55858 55423
= 55857 1
+ 5 55838
+ 42684 55861
+ 17 55843
+ 42686 55863
= 55864 55430
+ 17 55437
+ 55405 25
= 55866 55867
spec 25621 55385 25622
spec 55868 2615 55869
refl 55862
law 55871
subst 55865 55861 55752 55870 55872
+ 17 55430
+ 42686 25
= 55874 55875
spec 25621 42684 25622
spec 55876 55838 55877
subst 55860 55862 55753 55873 55878
refl 55856
law 55880
subst 55859 55855 55753 55879 55881
+ 17 55423
+ 55403 25
= 55883 55884
spec 25621 36296 25622
spec 55885 55839 55886
subst 55854 55856 55754 55882 55887
refl 55850
law 55889
subst 55853 55849 55754 55888 55890
+ 17 6109
+ 1408 25
= 55892 55893
spec 25621 64 25622
spec 55894 55840 55895
subst 55848 55850 55755 55891 55896
+ 2615 55832
+ 5 55898
+ 35351 55835
+ 17 55900
= 55901 25
= 55900 1
+ 2615 55831
+ 64 55904
+ 35351 55834
+ 1408 55906
= 55907 6109
= 55906 1
+ 2615 55554
+ 36296 55910
+ 35351 55556
+ 55403 55912
= 55913 55423
= 55912 1
+ 2615 55385
+ 42684 55916
+ 35351 55405
+ 42686 55918
= 55919 55430
spec 55450 55385 55451
refl 55917
law 55922
subst 55920 55916 55838 55921 55923
+ 35351 55430
+ 42686 55448
= 55925 55926
+ 43406 8
+ 43406 1
+ 5 55929
= 55928 55930
all 55931
spec 34 2615 6063
spec 55932 42684 55933
spec 55927 55385 55934
subst 55915 55917 55839 55924 55935
refl 55911
law 55937
subst 55914 55910 55839 55936 55938
+ 35351 55423
+ 55403 55448
= 55940 55941
spec 55932 36296 55933
spec 55942 55554 55943
subst 55909 55911 55840 55939 55944
refl 55905
law 55946
subst 55908 55904 55840 55945 55947
+ 35351 6109
+ 1408 55448
= 55949 55950
spec 55932 64 55933
spec 55951 55831 55952
subst 55903 55905 55841 55948 55953
refl 55899
law 55955
subst 55902 55898 55841 55954 55956
+ 55757 1
+ 17 55448
= 55958 55959
spec 17687 2615 17688
spec 55960 55832 55961
subst 55837 55899 55842 55957 55962
subst 55837 55842 55755 55897 55963
* 51 55440
* 55824 55440
+ 55965 55966
* 51 55757
* 55827 55757
+ 55968 55969
= 55970 1
+ 55440 55966
+ 55757 55969
= 55973 55958
= 55969 1
+ 36296 55385
+ 55711 55976
+ 55403 55405
+ 55713 55978
= 55979 1
+ 42684 55976
+ 64 55981
+ 42686 55978
+ 1408 55983
= 55984 6109
+ 42686 55423
+ 55403 55430
= 55986 55987
+ 55486 1
+ 5 55989
= 55489 55990
all 55991
spec 34 42684 6063
spec 55992 36296 55993
spec 55988 55385 55994
refl 55982
law 55996
subst 55985 55981 55831 55995 55997
spec 55716 55976 55717
subst 55980 55982 55832 55998 55999
* 1295 55440
+ 55721 56001
* 5 55757
* 1168 55757
+ 56003 56004
= 56005 1
+ 55711 56001
+ 55713 56004
= 56008 55714
= 56004 1
* 1295 5
* 1295 2615
+ 56011 56012
* 1168 17
* 1168 35351
+ 56014 56015
= 56016 1
+ 36296 56012
+ 55403 56015
= 56019 55423
= 56015 1
* 127 2615
* 1 56022
* 142 35351
* 5 56024
= 56025 59
= 56024 1
* 719 127
* 2487 142
= 56029 4037
refl 56028
law 56031
subst 56030 719 2615 36639 56032
= 1 56029
* 142 555
= 43596 56035
spec 42727 17 42728
spec 56036 127 56037
subst 56034 56028 56022 56038 56032
subst 56027 56028 55598 56033 56039
subst 56027 55598 55384 55603 56040
refl 56023
law 56042
subst 56026 56022 55384 56041 56043
spec 12087 2615 12088
subst 56021 56023 55385 56044 56045
refl 56018
law 56047
subst 56020 56012 55385 56046 56048
+ 1 56015
= 56016 56050
= 56014 1
* 5 161
= 56053 59
refl 41848
law 56055
subst 56054 163 1127 39797 56056
spec 12087 5 12088
subst 56052 41848 36296 56057 56058
refl 56013
law 56060
subst 56051 56011 36296 56059 56061
subst 56017 56018 55976 56049 56062
* 1168 25
+ 56014 12085
= 56064 56065
spec 12106 5 12107
spec 56066 2615 56067
subst 56010 56013 55976 56063 56068
refl 56007
law 56070
subst 56009 56001 55976 56069 56071
+ 1 56004
= 56005 56073
refl 56002
law 56075
subst 56074 55721 55711 55726 56076
subst 56006 56007 55977 56072 56077
* 55827 1
+ 59 12085
= 56079 56080
spec 79 1295 54908
spec 56081 55440 56082
subst 55975 56002 55977 56078 56083
subst 55975 55977 55832 56000 56084
refl 55972
law 56086
subst 55974 55966 55832 56085 56087
+ 1 55969
= 55970 56089
= 55968 1
* 51 2615
+ 379 56092
* 51 35351
+ 7549 56094
= 56095 1
+ 5 56092
+ 17 56094
= 56098 25
spec 56 2615 6063
refl 56097
law 56101
subst 56099 56092 2615 56100 56102
+ 1 56094
= 56095 56104
refl 56093
law 56106
subst 56105 379 5 7737 56107
subst 56096 56097 55440 56103 56108
* 51 25
+ 7549 55
= 56110 56111
spec 34912 5 34913
spec 56112 2615 56113
subst 56091 56093 55440 56109 56114
refl 55967
law 56116
subst 56090 55965 55440 56115 56117
subst 55971 55972 55833 56088 56118
* 55828 1
+ 55 56079
= 56120 56121
spec 10746 55824 10747
spec 56122 55440 56123
subst 55830 55967 55833 56119 56124
subst 55830 55833 55755 55964 56125
* 55825 805
* 55828 2488
= 56128 56120
refl 56127
law 56130
subst 56129 805 55440 55733 56131
* 1 2488
= 55380 56133
= 936 1
+ 55824 51
+ 55827 51
= 56137 1
+ 51 1295
+ 1 56139
spec 25826 1295 25828
+ 1295 51
+ 1 56142
+ 1168 51
+ 5 56144
= 56145 8
+ 1 1168
= 51505 56147
spec 15 1295 6063
spec 56148 51 56149
refl 56143
law 56151
subst 56146 56142 56139 56150 56152
+ 55827 1
+ 5 51505
= 56154 56155
spec 22 1295 25857
spec 56156 51 56157
subst 56138 56143 56140 56153 56158
subst 56138 56140 55825 56141 56159
s 55824
= 1 56137
+ 55824 0
s 56163
+ 55827 0
s 56165
= 56166 208
add0 55824
law 56168
refl 56164
law 56170
subst 56167 56163 55824 56169 56171
addS 55824 0
law 56173
subst 56138 56164 56161 56172 56174
refl 56136
law 56176
subst 56162 56136 56161 56175 56177
= 936 208
= 267 1
* 25869 5
= 56181 1
+ 379 2394
= 56183 1
+ 1 555
+ 5 2394
= 56186 8
refl 56185
law 56188
subst 56187 555 1295 42719 56189
+ 1 2394
= 56183 56191
refl 34922
law 56193
subst 56192 55 1 8161 56194
subst 56184 56185 55824 56190 56195
spec 52219 1 52220
subst 56182 34922 55824 56196 56197
= 267 64
refl 287
law 56200
subst 56199 282 30169 30226 56201
subst 56180 34921 55824 56198 56202
refl 804
law 56204
subst 56179 287 55824 56203 56205
subst 56135 56161 56136 56178 56206
subst 56135 56136 55825 56160 56207
refl 806
law 56209
subst 56134 804 55825 56208 56210
subst 55823 56127 55826 56132 56211
subst 55823 55826 55755 56126 56212
refl 807
law 56214
subst 55822 806 55755 56213 56215
subst 55382 55756 55391 55821 56216
subst 55382 55391 811 55751 56217
gen 56218
gen 56219
gen 56220
gen 56221
mp 816 55379 56222
intro 56223
imp 785 54264
all 56225
imp 56226 89
all 56227
imp 56228 89
imp 219 56229
all 56230
spec 56230 1 6063
mp 107 56232 48050
intro 56233
imp 299 54264
all 56235
imp 56236 89
all 56237
imp 56238 89
imp 255 56239
imp 56230 56240
all 56241
imp 22771 794
all 56243
imp 56244 89
all 56245
imp 56246 89
imp 112 56247
ind 56230
s 44363
* 56250 1
* 315 0
s 56252
= 56251 56253
imp 56254 89
all 56255
imp 56256 89
imp 22771 56257
all 56258
spec 56245 0 6063
mp 56259 56260 22790
intro 56261
intro 56262
mp 56248 56249 56263
spec 54206 5 54207
mp 117 56265 54209
mp 255 56266 6063
mp 219 6063 56267
* 53791 17
s 56269
= 54274 56270
imp 56271 89
all 56272
imp 56273 89
imp 43767 56274
all 56275
imp 56276 89
all 56277
imp 56278 89
* 750 5
= 56280 54448
imp 56281 89
all 56282
imp 56283 89
imp 56284 89
all 56285
* 860 5
= 56287 54460
imp 56288 89
all 56289
imp 56290 89
imp 56291 89
all 56292
imp 56293 89
imp 2456 56294
imp 16586 56295
imp 53789 56296
imp 1583 56297
imp 4947 2985
imp 659 56299
all 56300
* 955 5
s 54486
= 56302 56303
imp 56304 89
all 56305
imp 56306 89
imp 56307 89
all 56308
imp 56309 89
imp 255 56310
imp 16409 56311
imp 56301 56312
imp 4905 56313
all 56314
imp 734 2703
imp 659 56316
all 56317
* 987 5
* 53161 1
s 56320
= 56319 56321
imp 56322 89
all 56323
imp 56324 89
imp 56325 89
all 56326
imp 56327 89
imp 255 56328
imp 745 56329
imp 56318 56330
imp 4548 56331
all 56332
all 56333
spec 766 127 6063
spec 56334 17 56335
spec 56315 17 56336
spec 56298 5 56337
mp 730 56338 6063
mp 741 56339 6063
mp 16576 56340 28575
mp 1009 56341 6063
* 54568 17
s 56343
= 54596 56344
imp 56345 89
all 56346
imp 56347 89
imp 46382 56348
all 56349
imp 56350 89
all 56351
imp 56352 89
= 7 1058
imp 56354 89
all 56355
imp 56356 89
* 54011 1
* 54042 17
s 56359
= 56358 56360
imp 56361 89
all 56362
imp 56363 89
imp 56357 56364
all 56365
imp 56366 89
all 56367
imp 56368 89
* 142 56344
+ 56370 17
* 54568 56371
s 56372
= 54596 56373
imp 56374 89
all 56375
imp 56376 89
imp 46382 56377
all 56378
* 17 54448
+ 56380 1
spec 56367 56381 6063
* 987 1
= 56383 5
imp 56384 89
all 56385
imp 56386 89
s 54668
* 54328 56388
* 127 56388
+ 56390 5
* 53791 56391
s 56392
= 1 56373
* 54568 1
s 56395
* 142 56396
+ 56397 1
* 54568 56398
s 56399
* 54570 56396
= 56400 56401
* 54042 1
s 56403
* 5 56404
+ 56405 1
* 54042 56406
s 56407
* 54042 5
s 56409
* 56410 56404
= 56408 56411
all 56412
spec 777 53791 6063
spec 56413 127 56414
spec 56402 5 56415
refl 56393
law 56417
subst 56394 56393 56389 56416 56418
imp 3589 89
* 54570 56344
= 54596 56421
imp 56422 89
all 56423
imp 56424 89
* 54042 261
s 56426
= 56383 56427
imp 56428 89
all 56429
imp 56430 89
* 56427 5
= 56383 56432
imp 56433 89
all 56434
imp 56435 89
imp 56431 56436
= 54529 17
imp 56438 89
all 56439
imp 56440 89
= 54529 69
imp 56442 89
all 56443
imp 56444 89
imp 56441 56445
all 56446
* 208 398
s 56448
spec 678 56449 6063
spec 56447 54328 56450
spec 56437 56388 56451
= 56358 56427
imp 56453 89
all 56454
imp 56455 89
imp 4760 56456
spec 56457 1 6063
spec 225 1 6063
spec 224 142 56459
spec 680 142 16102
mp 46382 56461 6063
mp 1651 56460 56462
mp 56420 56463 6063
mp 2496 56458 56464
mp 54600 56452 56465
mp 56425 6063 56466
intro 56467
* 54042 127
s 56469
* 56427 56470
= 56358 56471
imp 56472 89
all 56473
imp 56474 89
subst 460 1 142 6063 7546
* 13671 1
= 56477 5
imp 56478 89
all 56479
imp 56480 89
* 56388 54328
= 1 56421
* 54570 1
* 1 54570
= 56484 56485
spec 66 54328 6063
spec 56486 56388 56487
refl 56389
law 56489
subst 56483 56389 56482 56488 56490
* 8442 1
= 56492 56344
imp 56493 89
all 56494
imp 56495 89
= 56477 56470
imp 56497 89
all 56498
imp 56499 89
* 56470 5
= 56477 56501
imp 56502 89
all 56503
imp 56504 89
imp 56500 56505
* 13731 1
= 56507 17
imp 56508 89
all 56509
imp 56510 89
= 56507 69
imp 56512 89
all 56513
imp 56514 89
imp 56511 56515
all 56516
spec 678 53117 6063
spec 56517 56388 56518
spec 56506 54328 56519
* 53117 17
= 56521 56388
spec 56494 17 6063
mp 56522 56523 6063
intro 56524
mp 56496 56520 56525
subst 56481 56482 56389 56491 56526
subst 56475 142 1 56476 56527
mp 56425 6063 56528
intro 56529
mp 56420 56468 56530
intro 56531
dne 56532
subst 56387 56389 56393 56419 56533
intro 56534
gen 56535
mp 56379 56382 56536
intro 56537
mp 56369 6063 56538
intro 56539
gen 56540
mp 56283 6063 56541
intro 56542
dne 56543
mp 56353 6063 56544
intro 56545
gen 56546
mp 56286 56342 56547
intro 56548
dne 56549
mp 56279 6063 56550
intro 56551
gen 56552
mp 56228 56268 56553
intro 56554
dne 56555
intro 56556
intro 56557
gen 56558
mp 56242 56264 56559
mp 56231 56234 56560
intro 56561
intro 56562
gen 56563
gen 56564
mp 803 56224 56565
intro 56566
* 17 7199
+ 56568 5
* 127 56569
s 56570
= 56571 1
* 17 17
* 5 56573
* 1 56574
+ 2074 1408
+ 56575 56576
+ 51 56577
s 719
* 56579 7199
= 1 56580
= 56580 1
+ 51 1408
+ 51 2074
* 56583 56584
+ 51 2615
* 56586 52059
= 56587 1
+ 56575 1408
+ 56584 56589
* 5 55384
+ 56591 2615
+ 52059 56592
= 56593 1
+ 2074 56589
+ 51 56595
+ 1127 56592
+ 51 56597
= 56598 246
+ 56591 1
+ 1127 56600
+ 1127 1
+ 56591 56602
= 56601 56603
+ 2610 8
+ 5 52063
= 56605 56606
all 56607
spec 34 2074 6063
spec 56608 56575 56609
spec 56604 1408 56610
refl 56596
law 56612
subst 56599 56595 56577 56611 56613
+ 52059 1
+ 51 56602
= 56615 56616
spec 30195 2074 30196
spec 56617 56589 56618
subst 56594 56596 56578 56614 56619
* 51 56584
* 1408 56584
+ 56621 56622
* 51 52059
* 2615 52059
+ 56624 56625
= 56626 1
+ 56584 56622
+ 52059 56625
= 56629 56615
= 56625 1
+ 1408 56575
spec 31168 56575 31169
* 1408 2074
+ 55660 56634
* 2615 51
* 2615 1127
+ 56636 56637
= 56638 1
+ 1408 56634
+ 2615 56637
= 56641 6118
= 56637 1
* 1 56573
* 5 56644
* 5 55383
* 17 56646
= 56647 1
* 64 56573
spec 36301 56573 36302
* 59 56573
* 69 55383
* 1 55383
= 56652 56653
refl 56651
law 56655
subst 56654 59 64 36309 56656
= 1 56652
spec 84 56573 36319
subst 56658 56651 56645 56659 56656
subst 56648 56651 56649 56657 56660
subst 56648 56649 56575 56650 56661
* 17 2074
* 5 56663
* 127 1127
* 17 56665
= 56666 70
= 56665 1
* 2074 17
spec 43622 17 43623
* 70 17
* 163 127
= 56672 1295
refl 56671
law 56674
subst 56673 70 2074 43262 56675
= 1 56672
spec 36316 17 43632
subst 56677 56671 56663 56678 56675
subst 56668 56671 56669 56676 56679
subst 56668 56669 56644 56670 56680
refl 56664
law 56682
subst 56667 56663 56644 56681 56683
spec 39766 2074 39767
subst 56643 56664 56645 56684 56685
subst 56643 56645 56575 56662 56686
refl 56640
law 56688
subst 56642 56634 56575 56687 56689
+ 1 56637
= 56638 56691
spec 53 1408 6063
refl 56635
law 56694
subst 56692 55660 1408 56693 56695
subst 56639 56640 56632 56690 56696
* 2615 246
+ 56636 39764
= 56698 56699
* 35351 8
+ 43614 39801
= 56701 56702
all 56703
spec 74 1408 6063
spec 56704 51 56705
spec 56700 2074 56706
subst 56631 56635 56632 56697 56707
subst 56631 56632 56589 56633 56708
refl 56628
law 56710
subst 56630 56622 56589 56709 56711
+ 1 56625
= 56626 56713
= 56624 1
* 51 2074
+ 34889 56716
* 51 1127
+ 34889 56718
= 56719 1
+ 51 56716
+ 51 56718
= 56722 246
spec 56 2074 6063
refl 56721
law 56725
subst 56723 56716 2074 56724 56726
+ 1 56718
= 56719 56728
refl 56717
law 56730
subst 56729 34889 51 34901 56731
subst 56720 56721 56584 56727 56732
spec 34908 2074 34914
subst 56715 56717 56584 56733 56734
refl 56623
law 56736
subst 56714 56621 56584 56735 56737
subst 56627 56628 56590 56712 56738
* 56586 1
+ 55 39764
= 56740 56741
spec 10746 1408 10747
spec 56742 56584 56743
subst 56588 56623 56590 56739 56744
subst 56588 56590 56578 56620 56745
* 56583 768
* 56586 7199
= 56748 56740
= 7199 1
+ 2074 51
+ 1 1127
= 56602 56752
spec 15 2074 6063
spec 56753 51 56754
s 2074
= 1 52062
= 52062 1
+ 2074 0
s 56759
= 52079 208
add0 2074
law 56762
refl 56760
law 56764
subst 56761 56759 2074 56763 56765
addS 2074 0
law 56767
subst 56758 56760 56756 56766 56768
refl 56751
law 56770
subst 56757 56751 56756 56769 56771
= 7199 208
refl 768
law 56774
subst 56773 70 2074 43262 56775
subst 56750 56756 56751 56772 56776
subst 56750 56751 56584 56755 56777
refl 56747
law 56779
subst 56749 768 56584 56778 56780
* 1 7199
= 56580 56782
= 56579 1
+ 1408 51
spec 31168 51 31169
s 1408
+ 2615 51
= 1 56788
= 56788 1
+ 1408 0
s 56791
s 36643
= 56793 208
add0 1408
law 56795
refl 56792
law 56797
subst 56794 56791 1408 56796 56798
addS 1408 0
law 56800
subst 56790 56792 56787 56799 56801
refl 56785
law 56803
subst 56789 56785 56787 56802 56804
= 56579 208
refl 773
law 56807
subst 56806 69 1408 31162 56808
subst 56784 56787 56785 56805 56809
subst 56784 56785 56583 56786 56810
refl 774
law 56812
subst 56783 773 56583 56811 56813
subst 56582 56747 56585 56781 56814
subst 56582 56585 56578 56746 56815
subst 56581 774 56578 56816 56813
+ 56577 51
+ 1127 2615
+ 56591 56819
+ 56820 51
= 56821 1
+ 51 56576
+ 56575 56823
+ 56591 246
+ 51 56600
= 56825 56826
* 17 55404
+ 56828 8
+ 56828 1
+ 5 56830
= 56829 56831
all 56832
spec 34 56575 6063
spec 56833 51 56834
spec 56827 56576 56835
+ 56576 51
+ 56575 56837
+ 56819 51
+ 56591 56839
= 56840 56600
= 56839 1
+ 2074 56583
+ 1127 246
= 56844 56616
spec 56608 51 56609
spec 56845 1408 56846
+ 2074 56785
+ 1127 56788
= 56849 56602
refl 56848
law 56851
subst 56850 56785 56583 56786 56852
+ 56819 1
+ 1127 6118
= 56854 56855
+ 2610 5
+ 56857 1
= 56858 56605
all 56859
spec 23 2074 6063
spec 56860 1408 56861
spec 56856 51 56862
subst 56842 56848 56843 56853 56863
subst 56842 56843 56823 56847 56864
refl 56838
law 56866
subst 56841 56837 56823 56865 56867
+ 56820 1
+ 56591 56854
= 56869 56870
+ 56828 5
+ 56872 1
= 56873 56829
all 56874
spec 23 56575 6063
spec 56875 56576 56876
spec 56871 51 56877
subst 56822 56838 56824 56868 56878
subst 56822 56824 56578 56836 56879
s 56577
= 1 56821
+ 56577 0
s 56883
+ 56820 0
s 56885
= 56886 208
add0 56577
law 56888
refl 56884
law 56890
subst 56887 56883 56577 56889 56891
addS 56577 0
law 56893
subst 56822 56884 56881 56892 56894
refl 56818
law 56896
subst 56882 56818 56881 56895 56897
= 56571 208
= 56570 1
* 1 1408
+ 56901 5
+ 1 56902
* 17 56903
+ 39761 17
+ 5 56905
* 127 56906
= 56907 1
* 17 56902
+ 70 56909
* 127 56905
+ 163 56911
= 56912 1
+ 2074 56909
+ 1127 56911
= 56915 56602
= 56911 1
* 17 56901
+ 56918 69
* 127 39761
+ 56920 719
= 56921 1
+ 56575 69
+ 56591 719
= 56924 56600
refl 56923
law 56926
subst 56925 69 1408 31162 56927
= 56921 31271
= 56920 1
* 17 1408
* 1 56931
* 5 56022
= 56933 59
= 56022 1
* 1408 17
spec 39766 17 39767
* 69 17
= 56028 1295
refl 56938
law 56940
subst 56939 69 1408 31162 56941
= 1 56028
spec 39788 17 39789
subst 56943 56938 56931 56944 56941
subst 56935 56938 56936 56942 56945
subst 56935 56936 56574 56937 56946
refl 56932
law 56948
subst 56934 56931 56574 56947 56949
* 2074 1408
spec 43622 1408 43623
* 70 1408
* 163 2615
= 56954 42684
refl 56953
law 56956
subst 56955 70 2074 43262 56957
= 1 56954
spec 36316 1408 43632
subst 56959 56953 56918 56960 56957
subst 56930 56953 56951 56958 56961
subst 56930 56951 56932 56952 56962
subst 56930 56932 56575 56950 56963
refl 56919
law 56965
subst 56929 56918 56575 56964 56966
subst 56922 56923 56589 56928 56967
+ 39761 1
* 127 56969
+ 56920 555
= 56970 56971
spec 13495 56901 13496
spec 56972 5 56973
subst 56917 56919 56589 56968 56974
refl 56914
law 56976
subst 56916 56909 56589 56975 56977
+ 1 56911
= 56912 56979
refl 56910
law 56981
subst 56980 70 2074 43262 56982
subst 56913 56914 56595 56978 56983
spec 13495 1 13496
spec 54847 56902 56985
subst 56908 56910 56595 56984 56986
subst 56908 56595 56577 56611 56987
= 56570 555
= 56569 1
+ 56902 1
+ 56905 5
= 56992 1
+ 56901 13
+ 39761 8
+ 5 56969
= 56995 56996
* 17 35351
+ 56998 8
+ 56998 1
+ 5 57000
= 56999 57001
all 57002
spec 34 56901 6063
spec 57003 1 57004
spec 56997 5 57005
+ 56901 8
+ 39761 18
= 57008 56969
refl 57007
law 57010
subst 57009 8 13 33226 57011
+ 56905 1
+ 39761 25
= 57013 57014
+ 56998 5
+ 57016 1
= 57017 56999
all 57018
spec 23 56901 6063
spec 57019 5 57020
spec 57015 1 57021
subst 56993 57007 56994 57012 57022
subst 56993 56994 56903 57006 57023
= 56569 13
= 56568 1
* 5 56584
* 17 52059
= 57028 1
+ 5 56901
spec 26974 56901 26975
* 5 2074
+ 7383 57032
+ 13480 39784
= 57034 1
+ 5 57032
+ 17 39784
= 57037 25
= 39784 1
* 64 17
spec 36301 17 36302
* 59 17
= 39150 1295
refl 57042
law 57044
subst 57043 59 64 36309 57045
= 1 39150
spec 84 17 36319
subst 57047 57042 57032 57048 57045
subst 57039 57042 57040 57046 57049
subst 57039 57040 56901 57041 57050
refl 57036
law 57052
subst 57038 57032 56901 57051 57053
+ 1 39784
= 57034 57055
refl 57033
law 57057
subst 57056 7383 5 16525 57058
subst 57035 57036 57030 57054 57059
spec 54863 2074 54864
subst 57029 57033 57030 57060 57061
subst 57029 57030 56902 57031 57062
= 56568 70
refl 769
law 57065
subst 57064 768 56584 56778 57066
subst 57026 57027 56902 57063 57067
refl 770
law 57069
subst 57025 769 56902 57068 57070
subst 56990 56991 56903 57024 57071
refl 771
law 57073
subst 56989 770 56903 57072 57074
subst 56900 56904 56577 56988 57075
refl 772
law 57077
subst 56899 771 56577 57076 57078
subst 56572 56881 56818 56898 57079
subst 56572 56818 56578 56880 57080
subst 56572 56578 774 56817 57081
gen 57082
gen 57083
gen 57084
mp 778 56567 57085
intro 57086
* 48801 5
* 53117 1
s 57089
= 57088 57090
imp 57091 89
all 57092
imp 57093 89
imp 57094 89
all 57095
imp 57096 89
= 58 261
imp 57098 89
all 57099
spec 53788 208 6063
spec 250 1 6063
mp 250 57101 57102
spec 37700 127 37701
+ 208 5
= 57105 17
spec 783 5 6063
+ 6 17
= 57108 1
+ 51 13
+ 183 5
= 1 57111
= 57111 1
+ 30634 5
= 57114 1
+ 51 18
= 57116 246
refl 25825
law 57118
subst 57117 8 13 33226 57119
+ 30634 1
= 57121 25629
spec 30195 5 30196
spec 57122 1 57123
subst 57115 25825 57110 57120 57124
= 57111 13
refl 7
law 57127
subst 57126 6 10742 30792 57128
subst 57113 30193 57110 57125 57129
subst 57112 7 57110 57130 57128
+ 246 5
spec 30195 1 30196
spec 30194 5 57133
= 57108 42
refl 57105
law 57136
subst 57135 208 246 47984 57137
subst 57109 57132 57110 57134 57138
subst 57109 57110 7 57131 57139
subst 57109 7 17 6063 57140
mp 57106 57107 57141
intro 57142
mp 785 57104 57143
mp 4652 57144 6063
mp 2456 57103 57145
* 53921 5
s 56492
= 57147 57148
imp 57149 89
all 57150
imp 57151 89
imp 57152 89
all 57153
imp 57154 89
* 48801 1
* 48800 48800
* 48800 57157
s 57158
= 57156 57159
imp 57160 89
all 57161
= 246 48800
imp 57163 89
all 57164
imp 57165 89
spec 717 746 6063
spec 40710 261 40711
mp 16572 57168 16607
mp 4905 57169 6063
mp 57166 57167 57170
* 262 496
s 57172
* 57173 5
s 56477
= 57174 57175
imp 57176 89
all 57177
imp 57178 89
imp 57179 89
all 57180
imp 57181 89
* 259 53920
* 51990 57183
+ 57184 5
* 53921 57185
= 57186 57148
imp 57187 89
all 57188
imp 57189 89
* 282 48800
* 7595 57191
+ 57192 1
spec 57180 57193 6063
* 48801 57193
* 53117 57192
s 57196
= 57195 57197
spec 57188 57192 6063
= 57186 1
* 48801 57192
+ 57201 57156
* 53921 57184
+ 57203 57147
= 57204 1
+ 57201 57159
* 53920 53920
* 53920 57207
s 57208
+ 57203 57209
= 57210 1
* 859 57192
s 57212
+ 57201 57213
* 34832 57184
s 57215
+ 57203 57216
= 57217 1
+ 48801 859
* 57219 57192
s 57220
+ 53921 34832
* 57222 57184
s 57223
* 1 57184
s 57225
= 57224 57226
= 1 8442
= 8442 1
+ 282 183
* 57230 398
s 57231
* 30157 491
s 57233
= 57234 1
+ 48800 859
s 57236
= 1 57222
+ 53921 1
+ 53920 1
s 57240
= 57239 57241
spec 11 48800 6063
spec 57242 859 57243
refl 57219
law 57245
subst 57238 57219 57237 57244 57246
= 57234 208
* 30157 1
+ 270 287
= 57249 57250
+ 262 5
* 57252 1
+ 40602 59
= 57253 57254
all 57255
spec 80 282 6063
spec 57256 183 57257
spec 57251 398 57258
refl 57232
law 57260
subst 57248 57231 57236 57259 57261
subst 57235 57237 57219 57247 57262
s 13430
= 8442 57264
+ 282 17
s 57266
= 1 30157
addS 282 17
law 57269
refl 57230
law 57271
subst 57268 57230 57267 57270 57272
= 262 208
+ 259 127
= 1 57275
refl 57266
law 57277
subst 57276 57266 142 6063 57278
refl 259
law 57280
subst 57274 142 57266 57279 57281
subst 30232 57267 57230 57273 57282
refl 53117
law 57284
subst 57265 259 57230 57283 57285
subst 57229 57232 57219 57263 57286
subst 57228 53117 57219 57287 57285
refl 57221
law 57289
subst 57227 57219 53117 57288 57290
+ 57201 57212
s 57292
+ 57203 57215
s 57294
= 57295 208
= 1 57223
* 57222 1
* 53921 1
* 34832 1
+ 57299 57300
= 57298 57301
+ 57173 5
* 57303 1
* 57173 1
+ 57305 59
= 57304 57306
all 57307
spec 80 48801 6063
spec 57308 859 57309
spec 57302 57192 57310
refl 57220
law 57312
subst 57297 57220 57292 57311 57313
refl 57293
law 57315
subst 57296 57292 57220 57314 57316
addS 57201 57212
law 57318
subst 57218 57293 57221 57317 57319
subst 57218 57221 57197 57291 57320
+ 57203 208
= 57210 57322
= 1 57215
= 57215 1
* 183 7595
* 398 57191
* 57326 57327
* 491 57183
* 1 57329
= 57330 57208
* 282 51990
= 1 57332
= 57332 1
* 282 1744
* 259 48587
= 57336 270
refl 57335
law 57338
subst 57337 1744 398 6063 57339
+ 39761 1127
+ 1408 57341
+ 5 57342
= 1 57336
= 57336 1
+ 5 1408
* 30169 57346
* 25869 55386
= 57348 1
+ 57346 57341
+ 55386 1
+ 17 6118
= 57351 57352
spec 17687 1408 17688
spec 57353 57341 57354
* 51 57346
* 127 57346
+ 57356 57357
* 51 55386
* 142 55386
+ 57359 57360
= 57361 1
+ 57346 57357
+ 55386 57360
= 57364 57351
= 57360 1
+ 1127 39761
spec 52065 39761 52066
* 127 1408
+ 163 57369
* 142 2615
+ 161 57371
= 57372 1
+ 1127 57369
+ 2610 57371
= 57375 52063
= 57371 1
* 5 719
* 17 2487
= 57379 70
refl 57378
law 57381
subst 57380 719 2615 36639 57382
* 1127 17
spec 42740 17 42741
* 163 17
* 161 127
= 57387 1295
refl 57386
law 57389
subst 57388 163 1127 39797 57390
= 1 57387
spec 47607 17 47608
subst 57392 57386 57369 57393 57390
subst 57377 57386 57384 57391 57394
subst 57377 57384 57378 57385 57395
subst 57377 57378 39761 57383 57396
refl 57374
law 57398
subst 57376 57369 39761 57397 57399
+ 1 57371
= 57372 57401
refl 57370
law 57403
subst 57402 163 1127 39797 57404
subst 57373 57374 57367 57400 57405
* 142 25
+ 161 1952
= 57407 57408
* 261 8
+ 2362 2013
= 57410 57411
all 57412
spec 74 127 6063
spec 57413 5 57414
spec 57409 1408 57415
subst 57366 57370 57367 57406 57416
subst 57366 57367 57341 57368 57417
refl 57363
law 57419
subst 57365 57357 57341 57418 57420
+ 1 57360
= 57361 57422
= 57359 1
* 51 1408
+ 379 57425
+ 7549 56092
= 57427 1
+ 5 57425
+ 17 56092
= 57430 25
spec 56 1408 6063
refl 57429
law 57433
subst 57431 57425 1408 57432 57434
+ 1 56092
= 57427 57436
refl 57426
law 57438
subst 57437 379 5 7737 57439
subst 57428 57429 57346 57435 57440
spec 56112 1408 56113
subst 57424 57426 57346 57441 57442
refl 57358
law 57444
subst 57423 57356 57346 57443 57445
subst 57362 57363 57350 57421 57446
spec 52219 57346 52220
subst 57349 57358 57350 57447 57448
subst 57349 57350 57343 57355 57449
* 30169 1744
* 25869 48587
= 57452 52217
= 48587 1
* 30634 5
* 30169 17
= 57456 1
+ 379 69
+ 7549 719
= 57459 1
+ 5 69
+ 17 719
= 57462 25
refl 57461
law 57464
subst 57463 69 1408 31162 57465
= 57459 31271
refl 57458
law 57468
subst 57467 379 5 7737 57469
subst 57460 57461 57346 57466 57470
spec 34923 5 34924
subst 57457 57458 57346 57471 57472
= 48587 2074
refl 1744
law 57475
subst 57474 183 30634 30839 57476
subst 57454 57455 57346 57473 57477
refl 57451
law 57479
subst 57453 1744 57346 57478 57480
* 1 48587
= 57336 57482
subst 57483 282 30169 30226 57339
subst 57345 57451 57347 57481 57484
subst 57345 57347 57343 57450 57485
subst 57344 57335 57343 57486 57339
* 30634 52196
+ 17 2610
* 30169 57489
= 57490 1
+ 1408 39761
+ 52196 57492
+ 2615 56998
+ 57489 57494
= 57495 1
+ 1127 57492
+ 5 57497
+ 2610 57494
+ 17 57499
= 57500 25
= 57499 1
+ 1408 57367
+ 2610 56998
+ 2615 57504
= 57505 6118
refl 57503
law 57507
subst 57506 57367 57341 57368 57508
+ 2610 6118
+ 2615 52063
= 57510 57511
+ 1066 8
+ 1066 1
+ 5 57514
= 57513 57515
all 57516
spec 34 1127 6063
spec 57517 1408 57518
spec 57512 39761 57519
subst 57502 57503 57342 57509 57520
refl 57498
law 57522
subst 57501 57497 57342 57521 57523
+ 57489 1
+ 17 52063
= 57525 57526
spec 17687 1127 17688
spec 57527 57492 57528
subst 57496 57498 57343 57524 57529
* 51 52196
* 17 52196
+ 57531 57532
* 51 57489
* 127 57489
+ 57534 57535
= 57536 1
+ 52196 57532
+ 57489 57535
= 57539 57525
= 57535 1
+ 69 39784
+ 719 39785
= 57543 1
+ 1408 39784
+ 2615 39785
= 57546 6118
refl 57545
law 57548
subst 57547 39784 39761 39793 57549
+ 1 39785
= 57543 57551
refl 57542
law 57553
subst 57552 69 1408 31162 57554
subst 57544 57545 57492 57550 57555
* 127 25
+ 719 555
= 57557 57558
spec 13495 5 13496
spec 57559 1127 57560
subst 57541 57542 57492 57556 57561
refl 57538
law 57563
subst 57540 57532 57492 57562 57564
+ 1 57535
= 57536 57566
= 57534 1
+ 379 56718
* 51 2610
+ 7549 57570
= 57571 1
+ 5 56718
+ 17 57570
= 57574 25
spec 56 1127 6063
refl 57573
law 57577
subst 57575 56718 1127 57576 57578
+ 1 57570
= 57571 57580
refl 57569
law 57582
subst 57581 379 5 7737 57583
subst 57572 57573 52196 57579 57584
spec 56112 1127 56113
subst 57568 57569 52196 57585 57586
refl 57533
law 57588
subst 57567 57531 52196 57587 57589
subst 57537 57538 57493 57565 57590
spec 34923 52196 34924
subst 57491 57533 57493 57591 57592
subst 57491 57493 57343 57530 57593
* 30634 7595
* 30169 51990
= 57596 34921
refl 57595
law 57598
subst 57597 7595 52196 52227 57599
* 1 51990
= 57332 57601
refl 57326
law 57603
subst 57602 183 30634 30839 57604
subst 57334 57595 57488 57600 57605
subst 57334 57488 57343 57594 57606
subst 57334 57343 57335 57487 57607
subst 57334 57335 48800 57340 57608
subst 57333 57326 48800 57609 57604
* 53920 1
= 57611 57208
= 1 57329
= 57329 1
* 398 282
* 57615 48800
* 491 259
* 57617 53920
* 1 53920
= 57618 57619
spec 30570 282 30571
refl 57616
law 57622
subst 57620 57615 48800 57621 57623
= 1 57618
* 57617 1
* 491 270
= 57626 57627
spec 45139 282 45140
spec 57628 48800 57629
subst 57625 57616 57327 57630 57623
subst 57614 57616 57157 57624 57631
refl 57327
law 57633
subst 57613 57327 57157 57632 57634
refl 57158
law 57636
subst 57612 57157 57327 57635 57637
subst 57331 48800 57326 57610 57638
* 51990 1
* 34832 57640
* 57332 2758
= 57641 57642
* 53101 59
* 267 14427
= 57644 57645
all 57646
* 40614 59
* 516 70
= 57648 57649
all 57650
all 57651
spec 725 183 6063
spec 57652 398 57653
spec 57647 7595 57654
spec 57643 57191 57655
subst 57325 57328 57158 57639 57656
refl 57212
law 57658
subst 57324 57212 57158 57657 57659
refl 57206
law 57661
subst 57323 57158 57212 57660 57662
subst 57211 57214 57197 57321 57663
+ 57203 1
= 57204 57665
refl 57202
law 57667
subst 57666 57156 57159 6063 57668
subst 57205 57206 57197 57664 57669
+ 57184 1
* 53921 57671
+ 57203 57299
= 57672 57673
* 57173 8
+ 57174 57305
= 57675 57676
all 57677
spec 74 48801 6063
spec 57678 57192 57679
spec 57674 1 57680
subst 57200 57202 57197 57670 57681
mp 57198 57199 57682
intro 57683
mp 57190 57194 57684
intro 57685
mp 57182 6063 57686
intro 57687
gen 57688
mp 57162 57171 57689
intro 57690
dne 57691
mp 57155 6063 57692
intro 57693
gen 57694
mp 57100 57146 57695
intro 57696
dne 57697
mp 57097 6063 57698
intro 57699
gen 57700
mp 254 6063 57701
intro 57702
dne 57703
intro 57704
intro 57705
intro 57706
intro 57707
gen 57708
gen 57709
gen 57710
gen 57711
mp 767 57087 57712
intro 57713
* 2487 69
= 57715 1
* 127 83
* 127 69
* 142 57718
= 57719 1
* 127 36300
* 161 163
= 1 57722
spec 47607 70 47608
refl 721
law 57725
subst 57723 721 57721 57724 57726
= 57719 1952
= 57718 1
= 1 39794
= 39794 1
= 39794 70
refl 36300
law 57733
subst 57732 70 2074 43262 57734
subst 57731 57032 56901 57051 57735
subst 57730 36300 56901 57736 57734
* 17 64
= 57369 1
= 57378 59
refl 2855
law 57741
subst 57740 69 1408 31162 57742
* 2074 5
spec 43622 5 43623
* 70 5
= 57386 2074
refl 57746
law 57748
subst 57747 70 2074 43262 57749
= 1 57386
spec 36316 5 43632
subst 57751 57746 57738 57752 57749
subst 57739 57746 57744 57750 57753
subst 57739 57744 2855 57745 57754
subst 57739 2855 56901 57743 57755
= 57718 555
refl 83
law 57758
subst 57757 59 64 36309 57759
subst 57729 57738 56901 57756 57760
subst 57729 56901 36300 57737 57761
refl 57717
law 57763
subst 57728 83 36300 57762 57764
subst 57720 57721 721 57727 57765
spec 56036 59 56037
subst 57716 57717 721 57766 57767
gen 57768
gen 57769
gen 57770
gen 57771
mp 726 57714 57772
intro 57773
* 17 56573
s 57775
= 3058 57776
imp 57777 89
all 57778
imp 57779 89
s 59
* 6 57781
= 57782 712
spec 57778 57781 6063
s 64
* 208 57785
* 1 1
* 1 57787
s 57788
= 57786 57789
* 6 5
s 57791
* 36482 57792
= 57793 1
+ 57787 57788
+ 57787 57795
+ 57787 57796
+ 1 57797
+ 1 57798
+ 1 57799
+ 51 57800
+ 51 57801
* 208 208
* 208 57803
s 57804
* 6 5887
s 57806
= 1 57807
= 57807 1
+ 57801 51
+ 710 711
+ 710 57811
+ 710 57812
+ 5 57813
+ 5 57814
+ 5 57815
+ 51 57816
+ 57817 51
= 57818 1
+ 57800 51
+ 51 57820
+ 57816 51
+ 51 57822
= 57823 246
= 57822 1
+ 51 57799
+ 1 57826
spec 25826 57799 25828
+ 57799 51
+ 1 57829
+ 57815 51
+ 5 57831
= 57832 8
= 57831 1
+ 51 57798
+ 1 57835
spec 25826 57798 25828
+ 57798 51
+ 1 57838
+ 57814 51
+ 5 57840
= 57841 8
= 57840 1
+ 51 57797
+ 1 57844
spec 25826 57797 25828
+ 57797 51
+ 1 57847
+ 57813 51
+ 5 57849
= 57850 8
= 57849 1
+ 51 57796
+ 57787 57853
+ 710 246
+ 51 5882
= 57855 57856
+ 56573 8
+ 56573 1
+ 5 57859
= 57858 57860
all 57861
spec 34 57787 6063
spec 57862 51 57863
spec 57857 57796 57864
+ 57796 51
+ 57787 57866
+ 57812 51
+ 710 57868
= 57869 5882
= 57868 1
+ 51 57795
+ 57787 57872
spec 57857 57795 57864
+ 57795 51
+ 57787 57875
+ 57811 51
+ 710 57877
= 57878 5882
= 57877 1
+ 51 57788
+ 57787 57881
spec 57857 57788 57864
+ 57788 51
+ 57787 57884
+ 711 51
+ 710 57886
= 57887 5882
+ 711 1
+ 1 711
= 57889 57890
spec 15 57788 6063
spec 57891 51 57892
refl 57885
law 57894
subst 57888 57884 57881 57893 57895
+ 57811 1
+ 710 57889
= 57897 57898
+ 56573 5
+ 57900 1
= 57901 57858
all 57902
spec 23 57787 6063
spec 57903 57788 57904
spec 57899 51 57905
subst 57880 57885 57882 57896 57906
subst 57880 57882 57872 57883 57907
refl 57876
law 57909
subst 57879 57875 57872 57908 57910
+ 57812 1
+ 710 57897
= 57912 57913
spec 57903 57795 57904
spec 57914 51 57915
subst 57871 57876 57873 57911 57916
subst 57871 57873 57853 57874 57917
refl 57867
law 57919
subst 57870 57866 57853 57918 57920
+ 57813 1
+ 710 57912
= 57922 57923
spec 57903 57796 57904
spec 57924 51 57925
subst 57852 57867 57854 57921 57926
subst 57852 57854 57844 57865 57927
refl 57848
law 57929
subst 57851 57847 57844 57928 57930
+ 57814 1
+ 5 57922
= 57932 57933
spec 22 57797 25857
spec 57934 51 57935
subst 57843 57848 57845 57931 57936
subst 57843 57845 57835 57846 57937
refl 57839
law 57939
subst 57842 57838 57835 57938 57940
+ 57815 1
+ 5 57932
= 57942 57943
spec 22 57798 25857
spec 57944 51 57945
subst 57834 57839 57836 57941 57946
subst 57834 57836 57826 57837 57947
refl 57830
law 57949
subst 57833 57829 57826 57948 57950
+ 57816 1
+ 5 57942
= 57952 57953
spec 22 57799 25857
spec 57954 51 57955
subst 57825 57830 57827 57951 57956
subst 57825 57827 57801 57828 57957
refl 57821
law 57959
subst 57824 57820 57801 57958 57960
+ 57817 1
+ 51 57952
= 57962 57963
spec 30195 57800 30196
spec 57964 51 57965
subst 57819 57821 57802 57961 57966
s 57801
= 1 57818
+ 57801 0
s 57970
+ 57817 0
s 57972
= 57973 208
add0 57801
law 57975
refl 57971
law 57977
subst 57974 57970 57801 57976 57978
addS 57801 0
law 57980
subst 57819 57971 57968 57979 57981
refl 57810
law 57983
subst 57969 57810 57968 57982 57984
= 57807 208
= 57806 1
+ 1 57787
+ 1 57988
+ 51 57989
* 246 57990
+ 5 710
+ 5 57992
+ 51 57993
* 10742 57994
= 57995 1
+ 1 57796
+ 57990 57997
+ 5 57812
+ 57994 57999
= 58000 1
+ 57989 57997
+ 51 58002
+ 57993 57999
+ 51 58004
= 58005 246
= 58004 1
+ 57988 57997
+ 1 58008
+ 57992 57999
+ 5 58010
= 58011 8
= 58010 1
+ 57787 57997
+ 1 58014
+ 710 57999
+ 5 58016
= 58017 8
+ 710 8
+ 5 5882
= 58019 58020
spec 57862 1 57863
spec 58021 57796 58022
refl 58015
law 58024
subst 58018 58014 57798 58023 58025
+ 57992 1
= 58027 58020
spec 22 57787 25857
spec 58028 57997 58029
subst 58013 58015 57799 58026 58030
refl 58009
law 58032
subst 58012 58008 57799 58031 58033
+ 57993 1
+ 5 58027
= 58035 58036
spec 22 57988 25857
spec 58037 57997 58038
subst 58007 58009 57800 58034 58039
refl 58003
law 58041
subst 58006 58002 57800 58040 58042
+ 57994 1
+ 51 58035
= 58044 58045
spec 30195 57989 30196
spec 58046 57997 58047
subst 58001 58003 57801 58043 58048
* 51 57990
* 1 57990
+ 58050 58051
* 51 57994
* 5 57994
+ 58053 58054
= 58055 1
+ 57990 58051
+ 57994 58054
= 58058 58044
= 58054 1
* 1 57989
+ 52 58061
* 5 57993
+ 7383 58063
= 58064 1
+ 1 58061
+ 5 58063
= 58067 8
= 58063 1
* 1 57988
+ 57787 58070
* 5 57992
+ 710 58072
= 58073 5882
* 5 8
+ 710 59
= 58075 58076
spec 73 1 10712
spec 58077 57787 58078
refl 58071
law 58080
subst 58074 58070 57795 58079 58081
spec 58077 57988 58078
subst 58069 58071 57796 58082 58083
refl 58066
law 58085
subst 58068 58061 57796 58084 58086
+ 1 58063
= 58064 58088
refl 58062
law 58090
subst 58089 52 1 7506 58091
subst 58065 58066 57997 58087 58092
spec 54897 57989 54898
subst 58060 58062 57997 58093 58094
refl 58057
law 58096
subst 58059 58051 57997 58095 58097
+ 1 58054
= 58055 58099
= 58053 1
* 51 57989
+ 34889 58102
* 51 57993
+ 34889 58104
= 58105 1
+ 51 58102
+ 51 58104
= 58108 246
= 58104 1
* 51 57988
+ 55 58111
* 51 57992
+ 379 58113
= 58114 1
+ 1 58111
+ 5 58113
= 58117 8
= 58113 1
* 51 57787
+ 55 58120
* 51 710
+ 379 58122
= 58123 1
+ 1 58120
+ 5 58122
= 58126 8
spec 56 57787 6063
refl 58125
law 58129
subst 58127 58120 57787 58128 58130
+ 1 58122
= 58123 58132
refl 58121
law 58134
subst 58133 55 1 8161 58135
subst 58124 58125 57988 58131 58136
spec 34912 1 34913
spec 34911 57787 58138
subst 58119 58121 57988 58137 58139
refl 58116
law 58141
subst 58118 58111 57988 58140 58142
+ 1 58113
= 58114 58144
refl 58112
law 58146
subst 58145 55 1 8161 58147
subst 58115 58116 57989 58143 58148
spec 34911 57988 58138
subst 58110 58112 57989 58149 58150
refl 58107
law 58152
subst 58109 58102 57989 58151 58153
+ 1 58104
= 58105 58155
refl 58103
law 58157
subst 58156 34889 51 34901 58158
subst 58106 58107 57990 58154 58159
spec 34908 57989 34914
subst 58101 58103 57990 58160 58161
refl 58052
law 58163
subst 58100 58050 57990 58162 58164
subst 58056 58057 57998 58098 58165
spec 10746 1 10747
spec 10745 57990 58167
subst 57996 58052 57998 58166 58168
subst 57996 57998 57801 58049 58169
* 246 57803
* 10742 5887
= 58172 10743
= 5887 1
* 246 246
* 10742 10742
= 58176 1
+ 246 57988
spec 30194 57988 57133
* 1 246
+ 34906 58180
* 51 10742
* 5 10742
+ 58182 58183
= 58184 1
+ 246 58180
+ 10742 58183
= 58187 30193
= 58183 1
+ 52 57787
+ 7383 710
+ 1 710
= 58191 58192
refl 58190
law 58194
subst 58193 52 1 7506 58195
spec 54897 1 54898
subst 58189 58190 57988 58196 58197
refl 58186
law 58199
subst 58188 58180 57988 58198 58200
+ 1 58183
= 58184 58202
= 58182 1
+ 34889 379
= 58205 1
+ 51 55
+ 51 379
= 58208 246
refl 58207
law 58210
subst 58209 55 1 8161 58211
+ 1 379
= 58205 58213
refl 34907
law 58215
subst 58214 34889 51 34901 58216
subst 58206 58207 246 58212 58217
spec 34908 1 34914
subst 58204 34907 246 58218 58219
refl 58181
law 58221
subst 58203 34906 246 58220 58222
subst 58185 58186 58178 58201 58223
spec 10745 246 58167
subst 58177 58181 58178 58224 58225
subst 58177 58178 57990 58179 58226
* 246 208
* 10742 6
= 58229 10743
refl 58228
law 58231
subst 58230 208 246 47984 58232
* 1 6
= 5887 58234
refl 57803
law 58236
subst 58235 208 246 47984 58237
subst 58174 58228 58175 58233 58238
subst 58174 58175 57990 58227 58239
refl 58171
law 58241
subst 58173 57803 57990 58240 58242
* 1 5887
= 57806 58244
refl 57804
law 58246
subst 58245 208 246 47984 58247
subst 57987 58171 57991 58243 58248
subst 57987 57991 57801 58170 58249
refl 57805
law 58251
subst 57986 57804 57801 58250 58252
subst 57809 57968 57810 57985 58253
subst 57809 57810 57802 57967 58254
subst 57808 57805 57802 58255 58252
+ 51 246
+ 51 57988
* 58257 58258
+ 51 10742
+ 51 57992
* 58260 58261
= 58262 1
+ 1 57997
+ 51 58264
+ 58258 58265
+ 5 57999
+ 51 58267
+ 58261 58268
= 58269 1
+ 57988 58265
+ 51 58271
+ 57992 58268
+ 51 58273
= 58274 246
= 58273 1
+ 57787 58265
+ 1 58277
+ 710 58268
+ 5 58279
= 58280 8
= 58279 1
+ 57787 58264
+ 51 58283
+ 710 58267
+ 51 58285
= 58286 246
= 58285 1
spec 58021 57997 58022
subst 58288 58015 57799 58026 58289
refl 58284
law 58291
subst 58287 58283 57799 58290 58292
spec 57857 58264 57864
subst 58282 58284 57826 58293 58294
refl 58278
law 58296
subst 58281 58277 57826 58295 58297
spec 58028 58265 58029
subst 58276 58278 57827 58298 58299
subst 58276 57827 57801 57828 58300
refl 58272
law 58302
subst 58275 58271 57801 58301 58303
+ 58261 1
+ 51 58027
= 58305 58306
spec 30195 57988 30196
spec 58307 58265 58308
subst 58270 58272 57802 58304 58309
* 51 58258
* 246 58258
+ 58311 58312
* 51 58261
* 10742 58261
+ 58314 58315
= 58316 1
+ 58258 58312
+ 58261 58315
= 58319 58305
= 58315 1
+ 1 57795
+ 58258 58322
+ 5 57811
+ 58261 58324
= 58325 1
+ 57988 58322
+ 51 58327
+ 57992 58324
+ 51 58329
= 58330 246
= 58329 1
+ 57787 58322
+ 1 58333
+ 710 58324
+ 5 58335
= 58336 8
spec 58021 57795 58022
refl 58334
law 58339
subst 58337 58333 57997 58338 58340
spec 58028 58322 58029
subst 58332 58334 58264 58341 58342
refl 58328
law 58344
subst 58331 58327 58264 58343 58345
spec 58307 58322 58308
subst 58326 58328 58265 58346 58347
* 1 58258
+ 58311 58349
* 5 58261
+ 58314 58351
= 58352 1
+ 58258 58349
+ 58261 58351
= 58355 58305
= 58351 1
+ 52 58070
+ 7383 58072
= 58359 1
+ 1 58070
+ 5 58072
= 58362 8
refl 58361
law 58364
subst 58363 58070 57795 58079 58365
+ 1 58072
= 58359 58367
refl 58358
law 58369
subst 58368 52 1 7506 58370
subst 58360 58361 58322 58366 58371
spec 54897 57988 54898
subst 58357 58358 58322 58372 58373
refl 58354
law 58375
subst 58356 58349 58322 58374 58376
+ 1 58351
= 58352 58378
= 58314 1
+ 34889 58111
+ 34889 58113
= 58382 1
+ 51 58111
+ 51 58113
= 58385 246
refl 58384
law 58387
subst 58386 58111 57988 58140 58388
= 58382 58144
refl 58381
law 58391
subst 58390 34889 51 34901 58392
subst 58383 58384 58258 58389 58393
spec 34908 57988 34914
subst 58380 58381 58258 58394 58395
refl 58350
law 58397
subst 58379 58311 58258 58396 58398
subst 58353 58354 58323 58377 58399
spec 10745 58258 58167
subst 58321 58350 58323 58400 58401
subst 58321 58323 58265 58348 58402
refl 58318
law 58404
subst 58320 58312 58265 58403 58405
+ 1 58315
= 58316 58407
refl 58313
law 58409
subst 58408 58311 58258 58396 58410
subst 58317 58318 58266 58406 58411
* 58260 1
+ 55 10743
= 58413 58414
spec 10746 246 10747
spec 58415 58258 58416
subst 58263 58313 58266 58412 58417
subst 58263 58266 57802 58310 58418
* 208 1
s 58420
* 58257 58421
* 58260 57792
= 58423 58413
= 57792 1
+ 57988 51
+ 57992 51
= 58427 1
+ 51 57787
+ 1 58429
spec 25826 57787 25828
+ 57787 51
+ 1 58432
+ 710 51
+ 5 58434
= 58435 8
= 5882 58192
spec 15 57787 6063
spec 58437 51 58438
refl 58433
law 58440
subst 58436 58432 58429 58439 58441
spec 58028 51 58029
subst 58428 58433 58430 58442 58443
subst 58428 58430 58258 58431 58444
s 57988
= 1 58427
+ 57988 0
s 58448
+ 57992 0
s 58450
= 58451 208
add0 57988
law 58453
refl 58449
law 58455
subst 58452 58448 57988 58454 58456
addS 57988 0
law 58458
subst 58428 58449 58446 58457 58459
refl 58426
law 58461
subst 58447 58426 58446 58460 58462
= 57792 208
= 57791 1
* 246 1
* 10742 5
= 58467 1
+ 55 57787
+ 379 710
= 58470 58192
refl 58469
law 58472
subst 58471 55 1 8161 58473
spec 10745 1 58167
subst 58468 58469 57988 58474 58475
= 57791 64
refl 58420
law 58478
subst 58477 208 246 47984 58479
subst 58465 58466 57988 58476 58480
refl 58421
law 58482
subst 58464 58420 57988 58481 58483
subst 58425 58446 58426 58463 58484
subst 58425 58426 58258 58445 58485
refl 58422
law 58487
subst 58424 58421 58258 58486 58488
* 1 57792
= 57793 58490
s 208
= 36482 1
+ 246 51
+ 10742 51
= 58495 1
+ 51 4244
+ 51 25597
= 58498 246
refl 58497
law 58500
subst 58499 4244 246 25768 58501
spec 30194 51 57133
subst 58496 58497 58257 58502 58503
s 246
= 1 58495
+ 246 0
s 58507
+ 10742 0
s 58509
= 58510 208
add0 246
law 58512
refl 58508
law 58514
subst 58511 58507 246 58513 58515
addS 246 0
law 58517
subst 58496 58508 58505 58516 58518
refl 58494
law 58520
subst 58506 58494 58505 58519 58521
= 36482 208
refl 58492
law 58524
subst 58523 208 246 47984 58525
subst 58493 58505 58494 58522 58526
subst 58493 58494 58257 58504 58527
* 58492 58421
refl 58529
law 58530
subst 58491 58492 58257 58528 58531
subst 57794 58422 58259 58489 58532
subst 57794 58259 57802 58419 58533
subst 57794 57802 57805 58256 58534
subst 57790 208 5 46355 58535
mp 57783 57784 58536
intro 58537
mp 57780 6063 58538
intro 58539
gen 58540
mp 211 46348 58541
intro 58542
dne 58543
intro 58544
gen 58545
mp 718 57774 58546
intro 58547
mp 207 51064 37744
intro 58549
gen 58550
mp 709 58548 58551
intro 58552
imp 1365 458
imp 659 58554
all 58555
imp 58556 697
imp 58557 89
imp 58558 89
imp 659 58559
imp 58560 89
imp 58561 89
all 58562
imp 58563 89
imp 705 58564
all 58565
imp 1407 458
imp 659 58567
all 58568
imp 58569 215
imp 58570 89
imp 58571 89
imp 659 58572
imp 58573 89
imp 58574 89
all 58575
imp 58576 89
ind 705
= 59 183
imp 58579 89
all 58580
imp 58581 89
imp 1407 58582
imp 659 58583
all 58584
imp 117 89
imp 58585 58586
imp 58587 89
imp 58588 89
imp 250 58589
imp 58590 89
spec 58575 208 6063
mp 250 6063 57102
spec 14125 0 29309
mp 659 58594 6063
mp 1407 58595 6063
mp 1404 51209 58596
intro 58597
dne 58598
intro 58599
intro 58600
gen 58601
mp 58585 6063 58602
mp 117 58603 54209
intro 58604
mp 58588 58593 58605
intro 58606
mp 58591 58592 58607
intro 58608
mp 58577 58578 58609
imp 51368 458
imp 659 58611
all 58612
imp 58613 28614
imp 58614 89
imp 58615 89
imp 659 58616
imp 58617 89
imp 58618 89
all 58619
imp 58620 89
= 246 5652
imp 58622 89
all 58623
imp 58624 89
= 59 16531
imp 58626 89
all 58627
imp 58628 89
imp 1365 58629
imp 659 58630
all 58631
= 128 5652
imp 58633 89
all 58634
imp 58635 89
imp 58636 89
imp 58632 58637
imp 58638 89
imp 58639 89
imp 58625 58640
imp 58641 89
spec 58619 58234 6063
spec 665 6 52320
mp 659 58644 6063
mp 1361 58645 51402
mp 58625 6063 58646
= 1 183
imp 58648 89
spec 43163 183 43165
imp 734 475
imp 659 58651
spec 58652 1 6063
mp 659 58653 6063
spec 680 17 16102
spec 224 183 56459
mp 1365 58656 6063
mp 58649 58657 6063
mp 299 58655 58658
mp 693 58654 58659
mp 458 58650 58660
mp 58629 6063 58661
intro 58662
= 64 5652
spec 58627 5 6063
= 2074 16531
subst 460 1 183 6063 7546
* 1 282
= 287 58668
spec 66 183 6063
spec 58669 5 58670
subst 58666 183 1 58667 58671
mp 58664 58665 58672
intro 58673
mp 58629 6063 58674
intro 58675
mp 58649 58663 58676
intro 58677
dne 58678
intro 58679
intro 58680
gen 58681
mp 58632 6063 58682
= 8 5652
imp 58684 89
all 58685
imp 58686 89
spec 29455 1 29456
spec 15456 58234 58688
mp 136 58689 6063
spec 688 1 6063
spec 687 6 58691
mp 1361 58692 51402
mp 58687 58690 58693
mp 58636 58683 58694
intro 58695
mp 58639 58647 58696
intro 58697
mp 58642 58643 58698
intro 58699
intro 58700
mp 136 6063 6063
intro 58702
intro 58703
mp 698 6063 58704
intro 58705
dne 58706
mp 136 58701 58707
intro 58708
mp 696 6063 6063
intro 58710
intro 58711
mp 698 6063 58712
intro 58713
dne 58714
mp 696 58709 58715
intro 58716
mp 699 6063 6063
intro 58718
intro 58719
mp 701 6063 58720
intro 58721
dne 58722
mp 699 58717 58723
intro 58724
mp 701 6063 53658
intro 58726
dne 58727
mp 659 58725 58728
intro 58729
mp 702 58730 6063
mp 58621 6063 58731
intro 58732
gen 58733
mp 704 6063 58734
intro 58735
dne 58736
intro 58737
gen 58738
mp 58566 58610 58739
gen 58740
mp 707 58553 58741
intro 58742
= 16500 69
imp 58744 89
all 58745
imp 58746 89
spec 16519 59 16520
mp 16508 58748 16529
spec 16582 1 16604
mp 6181 58750 6626
mp 659 58751 6063
mp 58747 58749 58752
intro 58753
gen 58754
gen 58755
mp 689 58743 58756
intro 58757
+ 26972 1
= 58759 25597
imp 58760 89
all 58761
imp 58762 89
= 25746 18
imp 58764 89
all 58765
imp 58766 89
imp 58767 2059
all 58768
spec 181 5 6063
spec 58769 1 58770
spec 179 51 58771
= 184 25597
imp 58773 89
all 58774
imp 58775 89
= 58759 183
imp 58777 89
all 58778
imp 58779 89
+ 30204 1
= 58781 282
imp 58782 89
all 58783
imp 58784 89
= 58781 5
imp 58786 89
all 58787
imp 58788 89
imp 5711 58789
imp 58785 58790
+ 25872 1
= 58792 17
imp 58793 89
all 58794
imp 58795 89
= 58792 5
imp 58797 89
all 58798
imp 58799 89
imp 123 58800
imp 58796 58801
all 58802
spec 140 25597 6063
spec 58803 6 58804
spec 58791 4244 58805
= 25597 6
imp 30778 58789
spec 125 25597 6063
spec 58808 6 58809
refl 6
law 58811
subst 58648 6 10742 30792 58812
subst 30778 10742 6 58813 26976
mp 58807 58810 58814
mp 58780 58806 58815
= 7 25597
imp 58817 89
all 58818
imp 58819 89
imp 201 5711
imp 44362 58821
spec 29502 208 29503
spec 58822 4244 58823
mp 188 58824 6063
= 208 4244
spec 47959 4244 47960
subst 47964 4244 246 25768 47975
subst 47958 246 4244 58828 47984
mp 58826 58827 58829
mp 58820 58825 58830
mp 58776 58816 58831
mp 58763 58772 58832
intro 58833
gen 58834
gen 58835
mp 682 58758 58836
intro 58837
= 1952 719
imp 58839 89
all 58840
imp 58841 89
* 127 64
= 58843 69
spec 58840 64 6063
* 142 1408
= 58846 1
* 555 5
* 2394 17
= 58849 2074
refl 58848
law 58851
subst 58850 555 17 6063 58852
= 1 58849
spec 13423 5 42729
subst 58854 58848 58843 58855 58852
subst 58847 58848 69 58853 58856
mp 58844 58845 58857
intro 58858
mp 58842 6063 58859
intro 58860
gen 58861
mp 670 6063 58862
intro 58863
dne 58864
intro 58865
gen 58866
gen 58867
gen 58868
mp 679 58838 58869
intro 58870
+ 34889 1
= 58872 69
imp 58873 89
all 58874
imp 58875 89
= 246 34889
imp 58877 89
all 58878
imp 58879 89
= 58872 5
imp 58881 89
all 58882
imp 58883 89
imp 58884 659
imp 58880 58885
spec 14126 34889 14127
spec 58886 59 58887
= 51 34889
imp 7382 659
spec 125 51 6063
spec 58890 34889 58891
= 1 34889
refl 34889
law 58894
subst 58893 34889 51 34901 58895
mp 58889 58892 58896
mp 58880 58888 58897
= 58872 163
imp 58899 89
all 58900
imp 58901 89
imp 659 58902
imp 840 58903
= 54407 2394
imp 58905 89
all 58906
imp 58907 89
imp 123 58908
imp 730 58909
all 58910
spec 54422 5 54423
spec 58911 51 58912
spec 58904 1 58913
mp 655 58914 6063
mp 659 58915 6063
mp 58876 58898 58916
intro 58917
intro 58918
gen 58919
gen 58920
mp 667 58871 58921
intro 58922
s 1168
+ 58924 1
= 58925 404
imp 58926 89
all 58927
imp 58928 89
+ 409 1168
= 51 58930
imp 58931 89
all 58932
imp 58933 89
imp 58934 89
imp 58929 58935
imp 58936 89
imp 49311 58937
imp 397 58938
all 58939
all 58940
imp 58941 49323
imp 58942 89
imp 58943 89
imp 49304 58944
imp 58945 89
imp 58946 89
all 58947
imp 58948 89
spec 648 51 6063
+ 52074 1
= 58951 49363
imp 58952 89
all 58953
imp 58954 89
+ 49368 1127
= 51 58956
imp 58957 89
all 58958
imp 58959 89
imp 58960 89
imp 58955 58961
imp 58962 89
imp 49361 58963
imp 397 58964
all 58965
all 58966
imp 58967 49381
imp 58968 89
imp 58969 89
imp 49346 58970
imp 58971 89
spec 58947 51 6063
mp 58967 6063 49460
mp 49346 58974 49437
intro 58975
mp 58969 49438 58976
intro 58977
mp 58972 58973 58978
intro 58979
mp 58949 58950 58980
intro 58981
gen 58982
mp 651 58923 58983
intro 58984
imp 337 89
all 58986
+ 817 5
= 58988 17
imp 58989 89
all 58990
imp 58991 89
imp 58992 89
imp 361 58993
imp 58994 89
imp 58995 89
all 58996
imp 58997 89
* 208 5
spec 607 58999 6063
spec 58998 17 59000
imp 369 89
all 59002
imp 59003 89
spec 59002 1 6063
= 58988 261
imp 59006 89
all 59007
imp 59008 89
imp 59009 89
imp 361 59010
imp 59011 89
imp 59012 369
* 747 1
+ 59014 5
= 59015 398
imp 59016 89
all 59017
imp 59018 89
imp 59019 89
imp 48552 59020
imp 59021 89
imp 59022 48561
all 59023
= 330 491
imp 59025 89
all 59026
imp 59027 89
imp 59028 89
imp 319 59029
imp 59030 89
= 491 321
imp 59032 89
all 59033
imp 59034 89
imp 59035 89
imp 319 59036
imp 59037 89
imp 59031 59038
all 59039
all 59040
spec 612 127 6063
spec 59041 17 59042
spec 59024 5 59043
spec 59013 1 59044
mp 337 59045 6063
mp 328 59005 59046
intro 59047
mp 59004 6063 59048
intro 59049
gen 59050
mp 58987 59001 59051
intro 59052
dne 59053
gen 59054
gen 59055
gen 59056
mp 619 58985 59057
intro 59058
mp 319 6063 6063
intro 59060
intro 59061
mp 336 6063 59062
intro 59063
dne 59064
mp 319 6063 59065
mp 334 6063 6063
intro 59067
intro 59068
mp 336 6063 59069
intro 59070
dne 59071
spec 352 1 6063
+ 54314 17
= 59074 42
= 817 349
spec 66 315 6063
spec 59076 1 59077
refl 330
law 59079
subst 59075 329 320 59078 59080
= 1 59074
subst 59082 330 142 6063 59080
subst 7378 330 321 59081 59083
mp 322 59073 59084
intro 59085
mp 354 6063 59086
intro 59087
gen 59088
mp 333 59072 59089
intro 59090
dne 59091
mp 325 59066 59092
intro 59093
intro 59094
gen 59095
gen 59096
gen 59097
gen 59098
mp 613 59059 59099
intro 59100
= 300 183
imp 59102 89
all 59103
imp 59104 89
imp 59105 89
imp 299 59106
imp 59107 89
imp 59108 89
all 59109
imp 59110 89
imp 606 59111
all 59112
= 46356 0
imp 59114 89
all 59115
imp 59116 89
imp 59117 89
imp 22594 59118
imp 59119 89
imp 59120 89
all 59121
imp 59122 89
ind 606
+ 58 0
= 59125 0
imp 59126 89
all 59127
imp 59128 89
imp 59129 89
imp 250 59130
imp 59131 89
spec 59121 0 6063
* 208 0
+ 59134 0
= 59135 0
spec 59127 0 6063
* 6 0
+ 59138 0
= 59139 1
mul0 208
law 59141
add0 59134
law 59143
subst 59140 59134 0 59142 59144
mp 59136 59137 59145
intro 59146
mp 59129 58593 59147
intro 59148
mp 59132 59133 59149
intro 59150
mp 59123 59124 59151
+ 270 5
= 59153 282
imp 59154 89
all 59155
imp 59156 89
imp 59157 89
imp 43767 59158
imp 59159 89
imp 59160 89
all 59161
imp 59162 89
mp 600 6063 6063
intro 59164
intro 59165
mp 602 6063 59166
intro 59167
dne 59168
+ 40602 5
= 59170 259
imp 59171 89
all 59172
imp 59173 89
imp 59174 89
imp 46382 59175
imp 59176 89
imp 59177 89
all 59178
imp 59179 89
= 6 282
imp 59181 89
= 48745 259
imp 59183 89
all 59184
imp 59185 89
+ 270 183
= 59187 282
imp 59188 89
all 59189
imp 59190 89
imp 59191 89
imp 59186 59192
imp 59193 89
spec 59178 6 6063
imp 30777 89
= 1367 5
imp 59197 89
all 59198
imp 59199 89
imp 59196 59200
imp 5711 59201
spec 225 6 6063
spec 59202 282 59203
mp 53692 59204 6063
mp 59182 59205 6063
mp 59186 6063 59206
+ 287 6
= 59208 183
spec 59189 1 6063
+ 267 183
= 59211 1
s 300
+ 267 17
s 59214
= 59215 208
refl 59213
law 59217
subst 59216 300 17 6063 59218
addS 287 5
law 59220
subst 59212 59213 183 59219 59221
mp 59209 59210 59222
intro 59223
mp 59191 59207 59224
intro 59225
mp 59194 59195 59226
intro 59227
mp 59180 6063 59228
intro 59229
+ 270 0
= 59231 282
imp 59232 89
all 59233
imp 59234 89
imp 59235 89
imp 40704 59236
imp 59237 89
spec 59178 0 6063
spec 250 127 6063
mp 40704 6063 59240
* 282 208
+ 59242 0
= 59243 183
spec 59233 208 6063
* 259 6
+ 59246 0
= 59247 1
+ 287 282
+ 267 259
= 59250 1
+ 64 1
+ 64 183
= 59252 59253
= 1 259
subst 58648 6 282 6063 58812
subst 59255 282 6 59256 31181
+ 58 6
refl 59258
law 59259
subst 59254 6 282 59257 59260
subst 59251 59208 183 59222 59261
mulS 282 1
law 59263
add0 59242
law 59265
subst 59248 59242 59249 59264 59266
subst 59248 59249 183 59262 59267
mp 59244 59245 59268
intro 59269
mp 59235 59241 59270
intro 59271
mp 59238 59239 59272
intro 59273
mp 59180 6063 59274
intro 59275
mp 59182 59230 59276
intro 59277
dne 59278
mp 59180 6063 59279
intro 59280
gen 59281
mp 599 59169 59282
intro 59283
dne 59284
intro 59285
mp 299 6063 6063
intro 59287
intro 59288
mp 602 6063 59289
intro 59290
dne 59291
mp 299 59286 59292
mp 59163 6063 59293
intro 59294
gen 59295
mp 605 6063 59296
intro 59297
dne 59298
intro 59299
gen 59300
mp 59113 59152 59301
gen 59302
mp 608 59101 59303
intro 59304
imp 112 454
imp 589 59306
spec 36076 0 36077
spec 59307 51 59308
mp 589 6063 6063
intro 59310
intro 59311
mp 594 6063 59312
intro 59313
dne 59314
mp 589 59309 59315
mp 7032 59316 16323
mp 36070 36071 59317
intro 59318
mp 596 59305 59319
intro 59320
intro 37760
gen 59322
intro 59323
gen 59324
gen 59325
mp 585 59321 59326
intro 59327
mp 436 6063 41261
intro 59329
dne 59330
mp 434 41258 59331
intro 59332
mp 421 6063 6063
intro 59334
intro 59335
mp 436 6063 59336
intro 59337
dne 59338
mp 421 59333 59339
intro 59340
mp 437 6063 6063
intro 59342
intro 59343
mp 439 6063 59344
intro 59345
dne 59346
mp 437 59341 59347
intro 59348
mp 439 6063 41150
intro 59350
dne 59351
mp 393 59349 59352
intro 59353
mp 440 59354 6063
mp 41175 6063 59355
intro 59356
gen 59357
mp 442 6063 59358
intro 59359
dne 59360
mp 41174 6063 59361
intro 59362
gen 59363
mp 445 6063 59364
intro 59365
dne 59366
intro 59367
gen 59368
gen 59369
mp 450 59328 59370
intro 59371
+ 817 17
= 59373 261
imp 59374 89
all 59375
imp 59376 89
imp 59377 89
imp 348 59378
imp 59379 89
+ 54447 127
= 59381 398
imp 59382 89
all 59383
imp 59384 89
imp 59385 89
imp 54295 59386
imp 59387 89
= 7 53764
imp 59389 89
all 59390
imp 59391 89
+ 54447 5
= 59393 398
imp 59394 89
all 59395
imp 59396 89
imp 59397 89
imp 59392 59398
imp 59399 89
imp 59400 2502
imp 59388 59401
+ 54459 17
= 59403 491
imp 59404 89
all 59405
imp 59406 89
imp 59407 89
imp 53795 59408
imp 59409 89
= 7 53791
imp 59411 89
all 59412
imp 59413 89
+ 54459 5
= 59415 491
imp 59416 89
all 59417
imp 59418 89
imp 59419 89
imp 59414 59420
imp 59421 89
imp 59422 119
imp 59410 59423
all 59424
= 288 496
imp 59426 89
all 59427
imp 59428 89
imp 59429 89
imp 286 59430
imp 59431 89
= 300 496
imp 59433 89
all 59434
imp 59435 89
imp 59436 89
imp 299 59437
imp 59438 89
imp 59439 119
imp 59432 59440
all 59441
all 59442
spec 312 142 6063
spec 59443 314 59444
spec 59425 5 59445
spec 59402 1 59446
+ 53769 5
= 398 59448
imp 59449 89
all 59450
imp 59451 89
imp 59452 89
imp 59392 59453
imp 59454 89
imp 59455 59400
+ 54481 5
= 59457 491
imp 59458 89
all 59459
imp 59460 89
imp 59461 89
imp 864 59462
imp 59463 89
imp 873 59464
all 59465
= 496 321
imp 59467 89
all 59468
imp 59469 89
imp 59470 89
imp 319 59471
imp 59472 89
= 330 496
imp 59474 89
all 59475
imp 59476 89
imp 59477 89
imp 319 59478
imp 59479 89
imp 59473 59480
all 59481
all 59482
spec 341 142 6063
spec 59483 127 59484
spec 59466 17 59485
spec 59456 5 59486
mp 357 59487 6063
mp 59380 59447 59488
spec 59456 1 59486
mp 369 59490 6063
mp 59012 59489 59491
intro 59492
intro 59493
gen 59494
gen 59495
gen 59496
gen 59497
gen 59498
mp 376 59372 59499
intro 59500
mp 327 6063 59062
intro 59502
dne 59503
mp 319 6063 59504
spec 59375 1 6063
= 59074 1
subst 59507 321 142 54239 59081
mp 331 59506 59508
intro 59509
mp 59377 6063 59510
intro 59511
gen 59512
mp 324 54232 59513
intro 59514
dne 59515
mp 334 59505 59516
intro 59517
intro 59518
gen 59519
gen 59520
gen 59521
gen 59522
mp 342 59501 59523
intro 59524
imp 272 89
all 59526
= 268 59214
= 25254 4172
imp 59529 29084
spec 40343 17 40344
spec 59530 267 59531
+ 40614 142
= 59533 1
+ 40602 127
+ 40614 127
= 59535 59536
= 422 262
imp 59538 89
all 59539
imp 59540 89
= 260 1058
imp 59542 89
all 59543
imp 59544 89
+ 516 127
= 59546 398
+ 40602 142
= 59548 398
imp 59549 219
imp 59547 59550
imp 59545 59551
= 1652 2026
imp 59553 89
all 59554
imp 59555 89
+ 1545 142
= 59557 491
* 1058 1
+ 59559 261
= 59560 491
imp 59561 219
imp 59558 59562
imp 59556 59563
all 59564
= 4948 1798
imp 59566 89
all 59567
imp 59568 89
+ 2027 261
= 59570 496
* 2026 1
+ 59572 17
= 59573 496
imp 59574 219
imp 59571 59575
imp 59569 59576
all 59577
all 59578
= 260 1763
imp 59580 89
all 59581
imp 59582 89
+ 1799 127
= 59584 992
+ 8616 17
= 59586 992
imp 59587 219
imp 59585 59588
imp 59583 59589
all 59590
all 59591
all 59592
all 44402
spec 280 261 6063
spec 59594 142 59595
spec 59593 17 59596
spec 59579 127 59597
spec 59565 1 59598
spec 59552 5 59599
mp 59541 59600 6063
mp 272 59601 6063
mp 269 59602 6063
mp 123 26881 59603
= 1652 1058
imp 59605 89
all 59606
imp 59607 89
= 59533 398
= 59535 398
imp 59610 693
imp 59609 59611
imp 59608 59612
= 4948 2026
imp 59614 89
all 59615
imp 59616 89
+ 1545 261
= 59618 491
+ 59559 142
= 59620 491
imp 59621 219
imp 59619 59622
imp 59617 59623
all 59624
= 3088 1798
imp 59626 89
all 59627
imp 59628 89
+ 2027 398
= 59630 496
imp 59631 59575
imp 59629 59632
all 59633
all 59634
spec 59593 127 59596
spec 59635 17 59636
spec 59625 5 59637
spec 59613 1 59638
mp 266 59639 6063
mp 269 59640 6063
mp 272 59641 6063
mp 219 59604 59642
subst 476 5 1 59643 17110
subst 460 1 5 59644 7546
refl 59214
law 59646
subst 59537 5 1 59645 59647
= 1 59546
refl 271
law 59650
subst 59649 271 261 6063 59651
subst 12543 271 59214 59648 59652
subst 59534 261 59214 59653 6063
mp 59528 59532 59654
mp 29064 6063 59655
intro 59656
gen 59657
mp 59527 6063 59658
intro 59659
dne 59660
mp 37 6063 59661
intro 59662
gen 59663
mp 291 6063 59664
intro 59665
dne 59666
intro 59667
mp 304 6063 6063
intro 59669
intro 59670
mp 306 6063 59671
intro 59672
dne 59673
mp 304 59668 59674
intro 59675
mp 306 6063 59289
intro 59677
dne 59678
mp 299 59676 59679
intro 59680
mp 307 59681 6063
intro 59682
mp 292 6063 6063
intro 59684
intro 59685
mp 294 6063 59686
intro 59687
dne 59688
mp 292 59683 59689
intro 59690
intro 46398
intro 59692
mp 294 6063 59693
intro 59694
dne 59695
mp 286 59691 59696
intro 59697
mp 295 59698 6063
intro 59699
intro 59700
gen 59701
gen 59702
gen 59703
gen 59704
mp 313 59525 59705
intro 59706
s 59533
+ 59708 1
= 59709 59533
imp 59710 89
all 59711
imp 59712 89
spec 196 268 6063
+ 59546 1
= 59715 59533
imp 59716 89
all 59717
imp 59718 89
= 59709 59546
imp 59720 89
all 59721
imp 59722 89
+ 41076 261
s 59724
+ 59725 1
+ 52247 142
= 59726 59727
imp 59728 89
all 59729
imp 59730 89
+ 59727 1
= 59732 5
imp 59733 89
all 59734
imp 59735 89
= 59726 5
imp 59737 89
all 59738
imp 59739 89
imp 59736 59740
imp 59731 59741
* 2026 142
+ 59743 398
s 59744
+ 59745 1
= 59746 17
imp 59747 89
all 59748
imp 59749 89
= 59746 5
imp 59751 89
all 59752
imp 59753 89
imp 123 59754
imp 59750 59755
all 59756
s 268
spec 140 59758 6063
spec 59757 271 59759
spec 59742 268 59760
+ 40614 262
+ 59762 1
= 59763 59546
imp 59764 89
all 59765
imp 59766 89
= 59709 59762
imp 59768 89
all 59769
imp 59770 89
+ 41076 1058
= 59726 59772
imp 59773 89
all 59774
imp 59775 89
+ 59772 1
= 59777 5
imp 59778 89
all 59779
imp 59780 89
imp 59781 59740
imp 59776 59782
spec 59757 59250 59759
spec 59783 271 59784
+ 40614 259
+ 59786 1
= 59787 59762
imp 59788 89
all 59789
imp 59790 89
= 59709 59786
imp 59792 89
all 59793
imp 59794 89
+ 41076 262
= 59726 59796
imp 59797 89
all 59798
imp 59799 89
+ 59796 1
= 59801 5
imp 59802 89
all 59803
imp 59804 89
imp 59805 59740
imp 59800 59806
+ 267 282
spec 59757 59808 59759
spec 59807 59250 59809
= 59758 59808
= 59708 1
imp 59812 59740
spec 125 59758 6063
spec 59813 59808 59814
= 1 59786
addS 267 127
law 59817
refl 59808
law 59819
subst 59816 59808 59758 59818 59820
mp 59811 59815 59821
mp 59795 59810 59822
+ 40614 1
= 59824 40614
imp 59825 89
all 59826
imp 59827 89
+ 41076 1
= 59829 41076
imp 59830 89
all 59831
imp 59832 89
+ 41076 5
= 59801 59834
imp 59835 89
all 59836
imp 59837 89
imp 14996 59838
imp 59833 59839
+ 59743 1
= 59841 59743
imp 59842 89
all 59843
imp 59844 89
+ 59743 17
+ 59846 1
+ 59743 5
= 59847 59848
imp 59849 89
all 59850
imp 59851 89
imp 123 59852
imp 59845 59853
all 59854
+ 49139 1
= 59856 127
imp 59857 89
all 59858
imp 59859 89
+ 49139 17
+ 59861 1
= 59862 150
imp 59863 89
all 59864
imp 59865 89
imp 123 59866
imp 59860 59867
all 59868
all 59869
spec 159 267 6063
spec 59870 267 59871
spec 59855 282 59872
spec 59840 259 59873
spec 107 267 6063
mp 59828 59874 59875
mp 266 59876 6063
mp 59791 59823 59877
mp 59771 59785 59878
+ 516 1
= 59880 59546
imp 59881 89
all 59882
imp 59883 89
= 59763 516
imp 59885 89
all 59886
imp 59887 89
= 59777 52247
imp 59889 89
all 59890
imp 59891 89
= 52248 5
imp 59893 89
all 59894
imp 59895 89
imp 59896 59781
imp 59892 59897
+ 59743 2026
+ 59899 1
= 59900 17
imp 59901 89
all 59902
imp 59903 89
= 59900 5
imp 59905 89
all 59906
imp 59907 89
imp 123 59908
imp 59904 59909
all 59910
spec 140 59250 6063
spec 59911 270 59912
spec 59898 271 59913
* 262 183
+ 59915 1
= 59916 516
imp 59917 89
all 59918
imp 59919 89
= 59763 59915
imp 59921 89
all 59922
imp 59923 89
* 1058 282
= 59777 59925
imp 59926 89
all 59927
imp 59928 89
+ 59925 1
= 59930 5
imp 59931 89
all 59932
imp 59933 89
imp 59934 59781
imp 59929 59935
spec 59911 59246 59912
spec 59936 270 59937
= 59250 59246
= 59762 1
imp 59940 59781
spec 125 59250 6063
spec 59941 59246 59942
= 1 59915
mulS 259 5
law 59945
refl 59246
law 59947
subst 59944 59246 59250 59946 59948
mp 59939 59943 59949
mp 59924 59938 59950
= 59930 1545
imp 59952 89
all 59953
imp 59954 89
imp 5711 59955
imp 36924 59956
= 52256 2027
imp 59958 89
all 59959
imp 59960 89
imp 123 59961
imp 13316 59962
all 59963
= 14819 163
imp 59965 89
all 59966
imp 59967 89
imp 123 59968
imp 30380 59969
all 59970
all 59971
spec 172 259 6063
spec 59972 259 59973
spec 59964 6 59974
spec 59957 1 59975
mp 36920 59976 36929
mp 201 59977 6063
mp 59920 59951 59978
mp 59888 59914 59979
= 271 271
spec 59882 17 6063
mp 59981 59982 59651
intro 59983
mp 59884 59980 59984
mp 59767 59879 59985
mp 59723 59761 59986
= 271 268
= 59546 1
imp 59989 59736
spec 125 271 6063
spec 59990 268 59991
= 1 59533
refl 268
law 59994
subst 59993 268 261 6063 59995
subst 59989 261 268 59996 6063
mp 59988 59992 59997
mp 59719 59987 59998
mp 59713 59714 59999
intro 60000
mp 201 60001 31097
intro 60002
dne 60003
intro 60004
intro 60005
intro 60006
gen 60007
gen 60008
gen 60009
gen 60010
gen 60011
gen 60012
mp 281 59707 60013
intro 60014
imp 460 89
spec 224 5 56459
mp 219 60017 29969
subst 460 1 5 6063 7546
mp 119 16488 60019
mp 123 6063 60020
intro 60021
mp 60016 60018 60022
intro 60023
gen 60024
gen 60025
mp 258 60015 60026
intro 60027
gen 44634
mp 251 60028 60029
intro 60030
imp 132 89
= 236 235
= 235 47573
imp 60034 43800
imp 4652 60035
= 47573 236
imp 60037 2234
imp 2059 60038
all 60039
spec 241 5 6063
spec 60040 17 60041
spec 60036 1 60042
spec 28615 5 28616
mp 60032 60044 6063
mp 745 60043 60045
* 127 6
= 1 60047
refl 235
law 60049
subst 60048 235 236 6063 60050
mp 60033 60046 60051
subst 476 5 17 60052 17110
mp 37 6063 60053
intro 60054
= 47573 235
imp 60056 29064
imp 147 60057
* 142 208
= 60059 236
imp 60060 37904
imp 29452 60061
all 60062
spec 241 17 6063
spec 60063 5 60064
spec 60058 1 60065
mp 132 60066 6063
mp 237 60067 6063
mp 37 6063 60068
intro 60069
mp 60032 60055 60070
intro 60071
dne 60072
intro 60073
gen 60074
gen 60075
gen 60076
mp 245 60031 60077
intro 60078
= 58234 0
= 142 143
= 1 30212
refl 30210
law 60083
subst 60082 30210 127 30216 60084
subst 60081 0 1 26915 60085
subst 7409 128 17 6063 60086
intro 60087
= 59252 0
= 6109 0
imp 60090 206
spec 233 64 6063
spec 60091 1 60092
+ 1408 5
= 60094 1
mulS 1 5
law 60096
refl 58234
law 60098
subst 5653 58234 59252 60097 60099
subst 60095 58234 0 6063 60100
mp 60089 60093 60101
mp 206 60088 60102
intro 60103
+ 60047 58234
+ 60047 0
= 60105 60106
+ 1 5652
= 60108 28994
= 5652 0
imp 60109 60110
+ 1 16531
= 60112 13
= 16531 5
imp 60113 60114
all 60115
spec 46 58234 6063
spec 60116 0 60117
spec 60111 60047 60118
* 142 183
+ 60120 5652
= 60121 1
* 128 6
* 25745 183
= 60124 1
+ 60120 0
= 1 60126
add0 60047
law 60128
refl 60106
law 60130
subst 60127 60106 60047 60129 60131
= 1 60120
refl 60047
law 60134
subst 60133 60047 4520 6063 60135
subst 31258 60047 60106 60132 60136
* 1 183
= 60124 60138
refl 60123
law 60140
subst 60139 128 17 6063 60141
subst 60125 4520 60106 60137 60142
+ 1127 127
+ 64 60144
+ 1 60145
= 1 60124
* 4172 10742
* 35388 30634
= 60149 1
+ 1 64
+ 60151 60144
+ 57346 1
+ 5 6109
= 60153 60154
spec 22 64 25857
spec 60155 60144 60156
* 1 10742
* 127 10742
+ 60158 60159
* 5 30634
* 142 30634
+ 60161 60162
= 60163 1
+ 60151 60159
+ 57346 60162
= 60166 60153
= 60162 1
+ 127 1127
spec 30205 1127 30206
+ 12548 163
+ 16553 161
= 60172 1
+ 127 163
+ 142 161
= 60175 143
refl 60174
law 60177
subst 60176 163 1127 39797 60178
= 60172 52211
refl 60171
law 60181
subst 60180 12548 127 12549 60182
subst 60173 60174 60169 60179 60183
* 142 246
+ 16553 1952
= 60185 60186
spec 57413 51 57414
spec 60187 5 60188
subst 60168 60171 60169 60184 60189
subst 60168 60169 60144 60170 60190
refl 60165
law 60192
subst 60167 60159 60144 60191 60193
+ 1 60162
= 60163 60195
= 60161 1
+ 52 64
+ 7383 1408
= 60199 31157
refl 60198
law 60201
subst 60200 52 1 7506 60202
spec 54897 5 54898
subst 60197 60198 60151 60203 60204
refl 60160
law 60206
subst 60196 60158 60151 60205 60207
subst 60164 60165 60152 60194 60208
* 35388 1
+ 59 1952
= 60210 60211
spec 79 127 54908
spec 60212 10742 60213
subst 60150 60160 60152 60209 60214
subst 60150 60152 60146 60157 60215
* 4172 6
* 35388 183
= 60218 60210
refl 60217
law 60220
subst 60219 6 10742 30792 60221
spec 30205 1 30206
subst 60139 128 4172 60223 60141
subst 60125 60217 60148 60222 60224
subst 60125 60148 60146 60216 60225
subst 60147 60123 60146 60226 60141
+ 60144 60151
+ 2610 142
+ 60229 57346
= 60230 1
+ 64 127
+ 1 60232
+ 1127 60233
+ 1408 142
+ 5 60235
+ 2610 60236
= 60237 1
+ 1127 60232
+ 1 60239
+ 2610 60235
+ 5 60241
= 60242 8
+ 2610 6109
+ 1408 52063
= 60244 60245
spec 57517 64 57518
spec 60246 127 60247
refl 60240
law 60249
subst 60243 60239 60145 60248 60250
spec 57517 1 57518
spec 56607 60232 60252
subst 60238 60240 60146 60251 60253
+ 127 60151
+ 1127 60255
+ 142 57346
+ 2610 60257
= 60258 52063
= 60257 1
+ 127 64
+ 1 60261
+ 142 1408
+ 5 60263
= 60264 8
spec 30205 64 30206
refl 60262
law 60267
subst 60265 60261 60232 60266 60268
spec 25654 64 25690
subst 60260 60262 60233 60269 60270
refl 60256
law 60272
subst 60259 60255 60233 60271 60273
+ 60229 1
+ 2610 143
= 60275 60276
+ 1066 5
+ 60278 1
= 60279 57513
all 60280
spec 23 1127 6063
spec 60281 127 60282
spec 60277 60151 60283
subst 60231 60256 60234 60274 60284
subst 60231 60234 60146 60254 60285
+ 60144 58234
+ 60229 5652
= 60288 60275
= 5652 59
subst 60290 6 10742 30792 60099
subst 16610 60158 60151 60205 60291
refl 60287
law 60293
subst 60289 58234 60151 60292 60294
= 60121 60108
= 60120 1
= 60120 1952
subst 60298 6 10742 30792 60135
subst 60297 60159 60144 60191 60299
refl 60105
law 60301
subst 60296 60047 60144 60300 60302
subst 60122 60287 60228 60295 60303
subst 60122 60228 60146 60286 60304
subst 60122 60146 60123 60227 60305
subst 60122 60123 60106 60143 60306
mp 60107 60119 60307
mp 60080 60104 60308
mp 29064 6063 60309
intro 60310
gen 60311
mp 131 6063 60312
intro 60313
dne 60314
intro 60315
intro 60316
gen 60317
gen 60318
gen 60319
mp 242 60079 60320
intro 60321
+ 5 208
= 60323 0
= 208 0
imp 60324 60325
imp 232 60326
all 60327
= 28994 0
imp 60329 1110
ind 232
mp 60330 60331 28982
= 9 0
nz 8
law 60334
= 30047 1
+ 17 6
= 1 60337
addS 5 1
law 60339
refl 60323
law 60341
subst 60338 60323 9 60340 60342
subst 60336 60323 0 6063 60343
mp 60333 60335 60344
intro 60345
dne 60346
intro 60347
intro 60348
gen 60349
mp 60328 60332 60350
gen 60351
mp 234 60322 60352
intro 60353
spec 29502 1 29503
spec 22779 5 60355
spec 48972 1 48973
mp 123 60357 6063
mp 202 60358 6063
mp 201 60356 60359
mp 219 60360 6063
mp 29488 29489 60361
intro 60362
dne 60363
intro 60364
intro 60365
gen 60366
gen 60367
mp 230 60354 60368
intro 60369
spec 1313 1 6063
+ 259 5
= 60372 1
= 1 148
refl 150
law 60375
subst 60374 150 17 6063 60376
subst 2277 17 150 60377 8010
= 60372 143
+ 51 4172
+ 127 208
+ 142 6
= 1 60382
= 60382 1
+ 142 10742
= 60385 1
+ 51 25745
= 60387 246
refl 25663
law 60389
subst 60388 128 4172 60223 60390
spec 25697 1 25698
subst 60386 25663 60380 60391 60392
= 60382 143
refl 60381
law 60395
subst 60394 208 246 47984 60396
subst 60384 25662 60380 60393 60397
subst 60383 60381 60380 60398 60396
+ 30169 1
+ 25869 5
= 60401 1
+ 25869 1
= 60403 25696
spec 30195 127 30196
spec 60404 1 60405
subst 60402 25663 60380 60391 60406
= 60372 13
refl 422
law 60409
subst 60408 282 30169 30226 60410
subst 60373 60400 60380 60407 60411
subst 60373 60380 60381 60399 60412
subst 60379 208 5 46355 60413
subst 60373 150 17 60378 60414
mp 1732 60371 60415
intro 60416
mp 1315 6063 60417
intro 60418
gen 60419
mp 211 51065 60420
intro 60421
dne 60422
mp 1735 6063 60423
intro 60424
= 127 128
subst 60426 0 1 26915 50380
subst 7934 25 5 6063 60427
mp 37 6063 60428
intro 60429
dne 60430
mp 1735 6063 60431
intro 60432
mp 207 60425 60433
intro 60434
dne 60435
mp 1735 6063 60436
intro 60437
gen 60438
mp 122 6063 60439
intro 60440
dne 60441
intro 60442
intro 60443
gen 60444
gen 60445
mp 226 60370 60446
intro 60447
= 8 183
imp 60449 89
all 60450
imp 60451 89
imp 1196 60452
all 60453
imp 221 60454
all 60455
imp 112 89
imp 60457 1407
all 60458
ind 221
mp 112 6063 17112
intro 60461
dne 60462
intro 60463
gen 60464
mp 60459 60460 60465
spec 189 17 29606
spec 28615 1 6063
imp 906 44342
spec 190 17 6063
spec 60469 1 60470
mp 136 60471 6063
subst 4632 208 5 46355 60472
mp 1735 6063 60473
intro 60474
mp 697 60468 60475
mp 693 60467 60476
subst 51368 208 5 46355 60477
mp 43691 6063 60478
intro 60479
gen 60480
mp 211 51065 60481
intro 60482
dne 60483
mp 60452 6063 60484
intro 60485
spec 112 6 6063
subst 1365 0 1 26915 60487
mp 60452 6063 60488
intro 60489
mp 207 60486 60490
intro 60491
dne 60492
intro 60493
gen 60494
intro 60495
gen 60496
mp 60456 60466 60497
mp 222 60448 60498
intro 60499
imp 60325 89
= 6 208
imp 60502 89
all 60503
imp 60504 89
imp 60501 60505
imp 213 60506
all 60507
= 0 208
imp 60509 89
all 60510
imp 60511 89
imp 1704 60512
ind 213
dne 49645
intro 60515
mp 60513 60514 60516
= 208 208
spec 60503 1 6063
refl 208
law 60520
mp 60518 60519 60521
intro 60522
intro 60523
intro 60524
gen 60525
mp 60508 60517 60526
mp 214 60500 60527
intro 60528
mp 201 60356 6063
spec 124 5 26823
subst 476 5 1 6063 17110
mp 460 60531 60532
mp 219 60530 60533
mp 29488 29489 60534
intro 60535
intro 60536
gen 60537
gen 60538
mp 205 60529 60539
intro 60540
nz 1
law 60542
= 60323 30004
+ 1 6
= 60545 28994
imp 60546 1356
= 32477 13
= 183 5
imp 60548 60549
all 60550
spec 46 208 6063
spec 60551 0 60552
spec 60547 5 60553
= 60337 1
= 1 30780
refl 30004
law 60557
subst 60556 30004 5 30784 60558
subst 57113 5 30004 60559 6063
+ 17 10742
= 60561 1
spec 25630 1 25631
subst 60562 25825 57110 57120 60563
= 60337 25
subst 60565 208 246 47984 60342
subst 60555 25824 57110 60564 60566
subst 60555 57110 7 57131 60567
subst 60555 7 30004 60560 60568
mp 60544 60554 60569
mp 60325 60543 60570
mp 89 6063 60571
intro 60572
gen 60573
mp 194 6063 60574
intro 60575
dne 60576
intro 60577
gen 60578
mp 197 60541 60579
intro 60580
spec 44360 1 6063
= 31362 208
subst 29398 25 5 6063 29400
subst 476 5 25 60584 17110
= 31362 1
+ 51 42
s 25
= 1 31363
= 31363 1
+ 42 51
+ 17632 51
= 60592 1
+ 1 30634
spec 25826 17 25828
+ 1 26972
+ 5 30204
= 60597 8
refl 60596
law 60599
subst 60598 26972 30634 30640 60600
= 29344 25619
spec 22 17 25857
spec 60602 51 60603
subst 60593 60596 60594 60601 60604
subst 60593 60594 60587 60595 60605
s 42
= 1 60592
+ 42 0
s 60609
+ 17632 0
s 60611
= 60612 208
add0 42
law 60614
refl 60610
law 60616
subst 60613 60609 42 60615 60617
addS 42 0
law 60619
subst 60593 60610 60607 60618 60620
refl 60591
law 60622
subst 60608 60591 60607 60621 60623
= 31363 208
refl 60588
law 60626
subst 60625 25 42 25921 60627
subst 60590 60607 60591 60624 60628
subst 60590 60591 60587 60606 60629
subst 60589 60588 60587 60630 60627
+ 30169 5
= 60632 1
+ 51 150
= 60634 246
refl 25629
law 60636
subst 60635 25 42 25921 60637
= 60400 25663
spec 30195 17 30196
spec 60639 1 60640
subst 60633 25629 60587 60638 60641
= 31362 13
refl 184
law 60644
subst 60643 183 30634 30839 60645
subst 60586 57121 60587 60642 60646
subst 60586 60587 60588 60631 60647
subst 60583 25 5 60585 60648
mp 185 60582 60649
intro 60650
mp 44362 6063 60651
intro 60652
gen 60653
mp 122 6063 60654
intro 60655
dne 60656
intro 60657
gen 60658
gen 60659
mp 191 60581 60660
intro 60661
spec 145 1 6063
+ 128 5
= 60664 18
= 25746 128
= 25745 127
imp 60666 60667
= 53251 8
= 21091 5
imp 60669 60670
all 60671
spec 40 128 6063
spec 60672 17 60673
spec 60668 5 60674
+ 25745 17
= 60676 1
+ 1 17632
+ 148 5
= 1 60679
= 60679 1
+ 25019 5
= 60682 1
+ 5 4172
spec 32 127 25623
+ 17 25745
= 60686 25
refl 25619
law 60688
subst 60687 128 4172 60223 60689
+ 17 143
= 29365 60691
spec 17687 127 17688
spec 60692 1 60693
subst 60683 25619 60684 60690 60694
subst 60683 60684 60678 60685 60695
= 60679 13
refl 174
law 60698
subst 60697 150 17632 45754 60699
subst 60681 29344 60678 60696 60700
subst 60680 174 60678 60701 60699
+ 4172 5
+ 35388 17
= 60704 1
+ 1 150
+ 5 148
= 60707 8
refl 60706
law 60709
subst 60708 150 17632 45754 60710
+ 35388 1
= 60712 25653
spec 22 127 25857
spec 60713 5 60714
subst 60705 60706 60678 60711 60715
= 60676 42
refl 60664
law 60718
subst 60717 128 4172 60223 60719
subst 60677 60703 60678 60716 60720
subst 60677 60678 174 60702 60721
subst 60677 174 18 6063 60722
mp 60665 60675 60723
mp 129 60663 60724
intro 60725
mp 147 6063 60726
intro 60727
gen 60728
mp 177 6063 60729
intro 60730
dne 60731
intro 60732
gen 60733
gen 60734
gen 60735
mp 182 60662 60736
intro 60737
= 4988 161
imp 60739 89
all 60740
imp 60741 89
= 4911 1499
imp 60743 89
all 60744
imp 60745 89
+ 1127 1952
+ 1499 60747
= 60748 161
spec 60744 60747 6063
+ 2610 64
+ 4910 60751
= 60752 1295
= 1 35009
refl 822
law 60755
subst 60754 822 142 6063 60756
subst 3686 142 822 60757 12831
* 35009 5
+ 2610 60759
+ 4910 60760
* 35009 1
= 60761 60762
= 1 25745
refl 128
law 60765
subst 60764 128 17 6063 60766
subst 2277 17 128 60767 8010
= 60761 1
+ 1127 1066
+ 10704 60770
+ 64 60771
* 822 128
* 35009 25745
= 1 60774
= 60774 1
* 25676 4172
* 32922 35388
= 60778 1
+ 64 1127
+ 10704 1066
+ 60780 60781
+ 1408 2610
+ 399 4132
+ 60783 60784
= 60785 1
+ 1127 60781
+ 64 60787
+ 2610 60784
+ 1408 60789
= 60790 6109
+ 2610 29659
+ 399 52063
= 60792 60793
spec 57517 10704 57518
spec 60794 1066 60795
refl 60788
law 60797
subst 60791 60787 60771 60796 60798
+ 60783 1
= 60800 60245
spec 55521 1127 55522
spec 60801 60781 60802
subst 60786 60788 60772 60799 60803
* 5 4172
* 261 4172
+ 60805 60806
* 17 35388
* 398 35388
+ 60808 60809
= 60810 1
+ 60780 60806
+ 60783 60809
= 60813 60800
= 60809 1
+ 2013 1499
+ 14807 4910
= 60817 1
+ 10704 1499
+ 399 4910
= 60820 29659
spec 55257 127 55258
refl 60819
law 60823
subst 60821 1499 1066 60822 60824
+ 1 4910
= 60817 60826
refl 60816
law 60828
subst 60827 2013 10704 55259 60829
subst 60818 60819 60781 60825 60830
* 398 8
+ 14807 2178
= 60832 60833
spec 46167 1 46168
spec 60834 127 60835
subst 60815 60816 60781 60831 60836
refl 60812
law 60838
subst 60814 60806 60781 60837 60839
+ 1 60809
= 60810 60841
= 60808 1
+ 59 1127
+ 69 2610
= 60845 52064
refl 60844
law 60847
subst 60846 59 64 36309 60848
spec 54848 1 54849
spec 72 127 60850
subst 60843 60844 60780 60849 60851
refl 60807
law 60853
subst 60842 60805 60780 60852 60854
subst 60811 60812 60782 60840 60855
* 32922 1
+ 70 2178
= 60857 60858
* 150 1
+ 555 59
= 60860 60861
all 60862
spec 80 5 6063
spec 60863 261 60864
spec 60859 4172 60865
subst 60779 60807 60782 60856 60866
subst 60779 60782 60772 60804 60867
* 25676 128
* 32922 25745
= 60870 60857
refl 60869
law 60872
subst 60871 128 4172 60223 60873
* 1 25745
= 60774 60875
spec 33204 5 33205
refl 60773
law 60878
subst 60876 822 25676 60877 60879
subst 60776 60869 60777 60874 60880
subst 60776 60777 60772 60868 60881
subst 60775 60773 60772 60882 60879
+ 10704 1127
+ 64 60884
+ 1066 60885
+ 399 2610
+ 1408 60887
+ 4132 60888
= 60889 1
+ 1066 60884
+ 64 60891
+ 4132 60887
+ 1408 60893
= 60894 6109
= 60893 1
+ 1066 1127
+ 10704 60897
+ 4132 2610
+ 399 60899
= 60900 29659
+ 4132 1
+ 1 4132
= 60902 60903
spec 15 1066 6063
spec 60904 1127 60905
refl 60898
law 60907
subst 60901 60897 60770 60906 60908
+ 4132 29659
+ 399 60902
= 60910 60911
+ 35392 8
+ 35392 1
+ 5 60914
= 60913 60915
all 60916
spec 34 1066 6063
spec 60917 10704 60918
spec 60912 1127 60919
subst 60896 60898 60771 60909 60920
refl 60892
law 60922
subst 60895 60891 60771 60921 60923
+ 4132 6109
+ 1408 60902
= 60925 60926
spec 60917 64 60918
spec 60927 60884 60928
subst 60890 60892 60772 60924 60929
* 822 1
+ 1127 60931
+ 1066 60932
+ 4132 60760
= 60934 60902
= 60760 1
+ 64 10704
+ 1127 60937
+ 1408 399
+ 2610 60939
= 60940 1
+ 1127 10704
+ 64 60942
+ 2610 399
+ 1408 60944
= 60945 6109
spec 52065 10704 52066
refl 60943
law 60948
subst 60946 60942 60884 60947 60949
spec 60246 10704 60247
subst 60941 60943 60885 60950 60951
= 60760 52063
= 60759 1
* 25676 1
* 32922 5
= 60956 1
+ 59 2013
+ 69 14807
= 60959 1
+ 64 2013
+ 1408 14807
= 60962 6109
refl 60961
law 60964
subst 60963 2013 10704 55259 60965
= 60959 46137
refl 60958
law 60968
subst 60967 59 64 36309 60969
subst 60960 60961 60937 60966 60970
spec 60859 1 60865
subst 60957 60958 60937 60971 60972
= 60759 64
refl 60931
law 60975
subst 60974 822 25676 60877 60976
subst 60954 60955 60937 60973 60977
refl 60932
law 60979
subst 60953 60931 60937 60978 60980
subst 60936 60938 60885 60952 60981
refl 60933
law 60983
subst 60935 60932 60885 60982 60984
+ 1 60760
= 60761 60986
+ 1499 60932
refl 60988
law 60989
subst 60987 1499 1066 60822 60990
subst 60769 60933 60886 60985 60991
subst 60769 60886 60772 60930 60992
subst 60769 60772 60773 60883 60993
subst 60763 128 17 60768 60994
subst 60753 822 142 60758 60995
mp 60749 60750 60996
intro 60997
mp 60746 6063 60998
intro 60999
gen 61000
mp 131 6063 61001
intro 61002
dne 61003
mp 60742 6063 61004
intro 61005
gen 61006
mp 146 6063 61007
intro 61008
dne 61009
intro 61010
intro 61011
gen 61012
gen 61013
gen 61014
gen 61015
mp 173 60738 61016
intro 61017
= 29414 148
imp 61019 89
all 61020
imp 61021 89
+ 1502 1
= 61023 1737
imp 61024 89
all 61025
imp 61026 89
+ 1737 8
= 61028 148
spec 61025 8 6063
+ 1502 18
= 61031 4172
+ 35009 1
= 61031 61033
= 61031 1
+ 5 25161
+ 1 61036
+ 822 128
+ 35009 25745
= 1 61039
= 61039 1
+ 25676 4172
+ 32922 35388
= 61043 1
+ 1 25161
+ 5 61045
spec 32 25161 25623
+ 261 4172
+ 5 61048
+ 398 35388
+ 17 61050
= 61051 25
= 61050 1
+ 1 1737
+ 5 1502
= 61055 8
spec 33204 127 33205
refl 61054
law 61058
subst 61056 1737 25161 61057 61059
+ 491 8
+ 5 2713
= 61061 61062
all 61063
spec 34 261 6063
spec 61064 1 61065
spec 25719 127 61066
subst 61053 61054 61045 61060 61067
refl 61049
law 61069
subst 61052 61048 61045 61068 61070
spec 33251 4172 33252
subst 61044 61049 61046 61071 61072
subst 61044 61046 61037 61047 61073
+ 25676 128
+ 32922 25745
= 61076 33249
refl 61075
law 61078
subst 61077 128 4172 60223 61079
+ 1 25745
= 61039 61081
refl 61038
law 61083
subst 61082 822 25676 60877 61084
subst 61041 61075 61042 61080 61085
subst 61041 61042 61037 61074 61086
subst 61040 61038 61037 61087 61084
+ 25161 13
+ 142 398
+ 61090 17642
= 61091 1
+ 127 33175
+ 142 33234
= 61094 1
+ 127 25676
+ 1 61096
+ 142 32922
+ 5 61098
= 61099 8
+ 142 25
= 61101 60691
spec 25688 5 25689
spec 61102 261 61103
refl 61097
law 61105
subst 61100 61096 61036 61104 61106
spec 25654 25676 25690
subst 61095 61097 61037 61107 61108
+ 261 13
+ 127 61110
+ 398 17642
+ 142 61112
= 61113 143
= 61112 1
+ 1 822
+ 5 35009
= 61117 8
refl 61116
law 61119
subst 61118 822 25676 60877 61120
spec 25719 5 61066
subst 61115 61116 33175 61121 61122
refl 61111
law 61124
subst 61114 61110 33175 61123 61125
+ 61090 1
+ 142 2128
= 61127 61128
spec 25733 261 25734
spec 61129 13 61130
subst 61092 61111 61093 61126 61131
subst 61092 61093 61037 61109 61132
+ 25161 8
+ 61090 18
= 61135 61127
refl 61134
law 61137
subst 61136 8 13 33226 61138
+ 1 18
= 61031 61140
refl 61028
law 61142
subst 61141 1737 25161 61057 61143
subst 61035 61134 61089 61139 61144
subst 61035 61089 61037 61133 61145
subst 61035 61037 61038 61088 61146
subst 61034 128 17 60768 61147
subst 61032 822 142 60758 61148
mp 61029 61030 61149
intro 61150
mp 61027 6063 61151
intro 61152
gen 61153
mp 131 6063 61154
intro 61155
dne 61156
mp 61022 6063 61157
intro 61158
gen 61159
mp 146 6063 61160
intro 61161
dne 61162
intro 61163
intro 61164
gen 61165
gen 61166
gen 61167
gen 61168
mp 160 61018 61169
intro 61170
= 25652 17
spec 14075 8 6063
+ 261 18
= 61174 1
= 61174 13
= 1 21091
subst 61177 25745 127 6063 53363
subst 3589 127 25745 61178 7500
+ 1 35388
= 1 21092
= 21092 1
+ 35440 5
= 61183 1
+ 5 25254
spec 32 142 25623
+ 17 822
= 61187 25
refl 25653
law 61189
subst 61188 143 25254 25710 61190
+ 35440 1
= 61192 25795
spec 17687 142 17688
spec 61193 1 61194
subst 61184 25653 61185 61191 61195
subst 61184 61185 61180 61186 61196
= 21092 13
spec 25708 5 25709
refl 25746
law 61200
subst 61198 25745 35388 61199 61201
subst 61182 60712 61180 61197 61202
subst 61181 25746 61180 61203 61201
+ 142 13
+ 261 17642
= 61206 1
+ 5 21091
= 61208 8
refl 61081
law 61210
subst 61209 25745 35388 61199 61211
spec 25720 1 25721
spec 25687 5 61213
subst 61207 61081 61180 61212 61214
= 61174 1597
refl 25652
law 61217
subst 61216 8 13 33226 61218
subst 61175 61205 61180 61215 61219
subst 61175 61180 25746 61204 61220
subst 61176 25745 127 61179 61221
subst 61175 128 17 60768 61222
mp 61172 61173 61223
intro 61224
mp 14077 6063 61225
intro 61226
gen 61227
mp 131 6063 61228
intro 61229
dne 61230
mp 2059 6063 61231
intro 61232
gen 61233
mp 131 6063 61234
intro 61235
dne 61236
intro 61237
intro 61238
gen 61239
gen 61240
gen 61241
mp 141 61171 61242
intro 61243
spec 121 0 6063
= 30780 1
subst 61246 5 1 6063 30784
mp 30005 61245 61247
intro 61248
intro 61249
gen 61250
gen 61251
mp 126 61244 61252
intro 61253
= 4244 208
spec 115 51 6063
= 1 6
subst 61257 208 246 47984 60521
subst 47965 246 208 61258 25768
mp 61255 61256 61259
intro 61260
gen 61261
mp 118 61254 61262
intro 61263
spec 110 1 6063
mp 3 61265 44199
intro 61266
gen 61267
mp 113 61264 61268
intro 61269
= 28994 1
spec 105 0 6063
mp 61271 61272 30011
intro 61273
gen 61274
mp 108 61270 61275
intro 61276
= 39842 0
spec 100 0 6063
mul0 1
law 61280
mp 61278 61279 61281
intro 61282
gen 61283
mp 103 61277 61284
intro 61285
spec 95 1 6063
mp 56 61287 8161
intro 61288
gen 61289
mp 98 61286 61290
intro 61291
spec 90 51 6063
mp 53 61293 7506
intro 61294
gen 61295
mp 93 61292 61296
intro 61297
* 69 208
* 17 236
= 61299 61300
imp 84 61301
all 61302
* 5 39842
= 39844 61304
ind 84
= 28912 70
= 1 7036
refl 39842
law 61309
subst 61308 39842 0 61281 61310
refl 7036
law 61312
subst 61307 0 39842 61311 61313
= 1 28912
subst 61315 7036 0 28997 61313
subst 16232 7036 61304 61314 61316
mul0 59
law 61318
subst 39838 0 61304 61317 61319
mp 61305 61306 61320
* 719 6
= 61322 1
+ 82 69
+ 3424 719
= 61325 1
+ 83 69
+ 57718 719
= 61328 1
+ 59 5
* 17 61330
+ 69 17
* 127 61332
= 61333 555
= 1 4520
mulS 5 1
law 61336
refl 236
law 61338
subst 61335 236 61330 61337 61339
refl 61331
law 61341
subst 61334 61330 236 61340 61342
= 1 61333
* 127 2263
+ 57718 555
= 61345 61346
spec 13495 59 13496
spec 61347 5 61348
subst 61344 61331 61327 61349 61342
subst 61329 61331 61300 61343 61350
= 61325 31271
refl 61324
law 61353
subst 61352 82 83 6063 61354
subst 61326 61327 61300 61351 61355
mulS 69 1
law 61357
subst 61323 61324 61300 61356 61358
intro 61359
gen 61360
mp 61303 61321 61361
gen 61362
gen 61363
mp 87 61298 61364
intro 61365
* 2812 5
= 61367 1
* 1 18
* 5 2812
= 61370 1
+ 2074 64
+ 1127 1408
= 61373 1
+ 70 64
+ 163 1408
= 61376 4471
spec 66 1 6063
spec 65 5 61378
refl 61375
law 61380
subst 61377 64 59 61379 61381
= 61373 31157
spec 65 17 61378
refl 61372
law 61385
subst 61383 2074 70 61384 61386
subst 61374 61375 77 61382 61387
* 5 128
+ 1127 59
= 61389 61390
spec 73 17 10712
spec 61391 5 61392
subst 61371 61372 77 61388 61393
* 2812 1
* 1 2812
= 61395 61396
spec 66 18 6063
spec 61397 1 61398
subst 61368 61369 77 61394 61399
gen 61400
gen 61401
gen 61402
mp 81 61366 61403
intro 61404
* 17 60323
+ 69 235
= 61406 61407
imp 72 61408
all 61409
* 5 28994
+ 59 7036
= 61411 61412
ind 72
* 17 30004
= 61415 1
= 69 1
+ 59 0
+ 69 0
= 61419 2263
refl 61418
law 61421
subst 61420 0 7036 61316 61422
= 1 61419
add0 59
law 61425
subst 61424 61418 59 61426 61422
subst 61417 61418 61412 61423 61427
= 61415 70
refl 61411
law 61430
subst 61429 28994 1 30011 61431
subst 61416 59 61412 61428 61432
mp 61413 61414 61433
* 127 60337
= 61435 1
* 17 9
* 127 30047
= 61438 1
+ 68 17
* 127 18
+ 61441 127
= 61442 1
+ 71 17
+ 719 163
+ 61445 127
= 61446 1
+ 70 17
+ 69 61448
+ 163 127
+ 719 61450
= 61451 2457
mulS 17 1
law 61453
subst 60048 235 61448 61454 60050
refl 61449
law 61456
subst 61452 61448 235 61455 61457
+ 61445 1
+ 719 4471
= 61459 61460
+ 29066 1
+ 2487 8
= 61462 61463
all 61464
spec 23 69 6063
spec 61465 70 61466
spec 61461 17 61467
subst 61447 61449 61407 61458 61468
= 61442 4172
refl 61440
law 61471
subst 61470 68 71 6063 61472
subst 61443 61444 61407 61469 61473
mulS 17 8
law 61475
subst 61439 61440 61407 61474 61476
= 61435 555
refl 61406
law 61479
subst 61478 60323 9 60340 61480
subst 61436 61437 61407 61477 61481
intro 61482
gen 61483
mp 61410 61434 61484
gen 61485
gen 61486
mp 75 61405 61487
intro 61488
= 236 58999
imp 65 61490
all 61491
= 39842 48
ind 65
= 7036 1
subst 26935 48 0 26933 26937
subst 61495 0 48 61496 61281
mp 61493 61494 61497
= 4520 1
= 61332 1
+ 64 5
= 1 48982
spec 62 1 6063
spec 61 5 61503
refl 58999
law 61505
subst 61502 58999 61501 61504 61506
= 61332 42
refl 61330
law 61509
subst 61508 59 64 6063 61510
subst 61500 61501 58999 61507 61511
subst 61499 61330 58999 61512 61337
intro 61513
gen 61514
mp 61492 61498 61515
gen 61516
mp 67 61489 61517
intro 61518
* 6 208
+ 236 208
= 61520 61521
imp 61 61522
all 61523
+ 39842 0
= 59134 61525
ind 61
= 59138 1
= 1 28984
add0 39842
law 61530
refl 61525
law 61532
subst 61529 61525 39842 61531 61533
subst 16232 39842 61525 61534 61311
subst 61528 0 61525 61535 59142
mp 61526 61527 61536
* 183 6
= 61538 1
+ 1744 183
= 61540 1
+ 60 6
+ 69 5
+ 61543 183
= 61544 1
+ 60 5
s 61546
+ 61543 17
s 61548
= 61549 1
+ 61330 1
s 61551
+ 61332 5
s 61553
= 61554 1
+ 61330 208
+ 61332 6
= 61557 60545
refl 61556
law 61559
subst 61558 61330 236 61340 61560
= 1 61557
addS 61330 1
law 61563
subst 61562 61556 61552 61564 61560
subst 61555 61556 61521 61561 61565
= 61549 208
+ 61543 1
+ 2263 5
= 61568 61569
+ 805 1
+ 2457 5
= 61571 61572
all 61573
spec 29 59 6063
spec 61574 1 61575
spec 61570 5 61576
refl 61547
law 61578
subst 61567 61546 61551 61577 61579
subst 61550 61552 61521 61566 61580
addS 60 5
law 61582
subst 61545 61547 61521 61581 61583
= 61540 32477
subst 61585 58 60 6063 59260
subst 61541 61542 61521 61584 61586
mulS 6 1
law 61588
subst 61539 59258 61521 61587 61589
intro 61590
gen 61591
mp 61524 61537 61592
gen 61593
mp 63 61519 61594
intro 61595
* 51 208
= 61597 208
imp 56 61598
all 61599
* 51 0
= 61601 0
ind 56
mul0 51
law 61604
mp 61602 61603 61605
* 51 6
= 61607 1
+ 55 51
+ 379 51
= 61610 1
+ 55 0
s 61612
+ 379 0
s 61614
= 61615 1
subst 47977 55 1 6063 47979
= 61615 208
add0 55
law 61619
refl 61613
law 61621
subst 61618 61612 55 61620 61622
subst 61616 47954 208 61617 61623
addS 55 0
law 61625
subst 61611 61613 208 61624 61626
mulS 51 1
law 61628
subst 61608 61609 208 61627 61629
intro 61630
gen 61631
mp 61600 61606 61632
mp 57 61596 61633
intro 61634
= 7383 1
+ 39842 1
+ 7036 5
= 61638 1
= 61638 13
refl 61637
law 61641
subst 61640 39842 0 61281 61642
subst 61639 2 1 44199 61643
mulS 1 0
law 61645
subst 61636 61637 1 61644 61646
gen 61647
mp 54 61635 61648
intro 61649
* 0 208
= 61651 0
imp 49 61652
all 61653
* 0 0
= 61655 0
ind 49
mul0 0
law 61658
mp 61656 61657 61659
* 0 6
= 61661 1
+ 48 0
+ 26934 0
= 61664 1
add0 48
law 61666
subst 61665 48 0 6063 61667
mulS 0 1
law 61669
subst 61662 61663 0 61668 61670
intro 61671
gen 61672
mp 61654 61660 61673
mp 50 61650 61674
intro 61675
= 128 25
imp 61677 29064
= 143 8
imp 61679 37904
all 61680
spec 40 17 6063
spec 61681 5 61682
spec 61678 1 61683
= 150 1
spec 14 5 25767
subst 17633 13 8 61686 6063
subst 61685 42 8 61687 25921
mp 36 61684 61688
intro 61689
gen 61690
gen 61691
gen 61692
mp 47 61676 61693
intro 61694
+ 17 208
= 61696 60323
imp 61697 37
imp 38 61698
all 61699
= 30004 28994
imp 61701 119
ind 38
subst 61246 28994 1 30011 6063
subst 2502 30004 1 61704 60559
intro 61705
mp 61702 61703 61706
= 60588 9
inj 25 8
law 61709
+ 127 6
= 61711 1
subst 61712 60323 9 60340 6063
= 1 61711
addS 17 1
law 61715
refl 61696
law 61717
subst 61714 61696 60588 61716 61718
subst 60590 61696 9 61713 61719
mp 61708 61710 61720
mp 36 6063 61721
intro 61722
intro 61723
gen 61724
mp 61700 61707 61725
gen 61726
gen 61727
mp 41 61695 61728
intro 61729
+ 127 18
= 61731 1
subst 25913 25914 31 25925 25931
= 1 5368
+ 2812 1
= 61735 25777
spec 25748 5 25749
spec 61736 1 61737
subst 61734 19 20 61738 25930
subst 61732 19 31 61733 61739
gen 61740
gen 61741
gen 61742
mp 35 61730 61743
intro 61744
+ 17 13
+ 150 17
= 1 61747
spec 25748 1 25749
spec 17686 5 61749
refl 26
law 61751
subst 61748 26 61746 61750 61752
= 61731 128
refl 20
law 61755
subst 61754 8 13 33226 61756
subst 61732 61746 26 61753 61757
subst 25913 20 26 61758 61738
gen 61759
gen 61760
gen 61761
mp 30 61745 61762
intro 61763
+ 18 208
+ 17 60323
= 61765 61766
imp 21 61767
all 61768
+ 8 0
+ 5 28994
= 61770 61771
ind 21
+ 18 0
= 61774 1
= 18 25
subst 61776 1 28994 32541 41326
add0 8
law 61778
subst 61775 8 61771 61777 61779
mp 61772 61773 61780
+ 2812 6
= 61782 1
s 19
s 5368
= 61785 1
s 20
s 61731
= 61788 1
+ 17 9
+ 127 30047
= 61791 128
refl 61790
law 61793
subst 61792 9 60323 60343 61794
= 1 61791
addS 17 8
law 61797
subst 61796 61790 61787 61798 61794
subst 61789 61790 61766 61795 61799
= 61785 208
refl 61784
law 61802
subst 61801 19 20 6063 61803
subst 61786 61787 61766 61800 61804
addS 18 1
law 61806
subst 61783 61784 61766 61805 61807
intro 61808
gen 61809
mp 61769 61781 61810
gen 61811
gen 61812
mp 24 61764 61813
intro 61814
= 60323 57105
imp 14 61816
all 61817
= 28994 2
ind 14
= 1 45928
refl 2
law 61822
subst 61821 2 1 44199 61823
subst 30005 1 2 61824 30011
mp 61819 61820 61825
s 13
= 1 57108
spec 11 1 6063
spec 10 5 61829
subst 61828 57105 61827 61830 57137
= 30047 208
refl 9
law 61833
subst 61832 8 13 6063 61834
subst 60336 61827 57105 61831 61835
subst 60555 9 57105 61836 60340
intro 61837
gen 61838
mp 61818 61826 61839
gen 61840
mp 16 61815 61841
intro 61842
+ 6 208
s 60323
= 61844 61845
imp 10 61846
all 61847
+ 208 0
= 61849 47966
ind 10
+ 6 0
= 61852 1
subst 60502 1 28994 32541 60521
add0 208
law 61855
subst 61853 208 47966 61854 61856
mp 61850 61851 61857
+ 183 6
= 61859 1
s 7
s 57111
= 61862 1
s 9
= 30084 208
refl 61864
law 61866
subst 61865 9 60323 60343 61867
= 61862 208
refl 61861
law 61870
subst 61869 7 9 6063 61871
subst 61863 61864 61845 61868 61872
addS 6 1
law 61874
subst 61860 61861 61845 61873 61875
intro 61876
gen 61877
mp 61848 61858 61878
gen 61879
mp 12 61843 61880
intro 61881
+ 0 208
= 61883 208
imp 3 61884
all 61885
= 28993 0
ind 3
mp 61887 61888 26255
+ 0 6
= 61890 1
s 2
s 45928
= 61893 208
refl 61892
law 61895
subst 61894 2 1 6063 61896
addS 0 1
law 61898
subst 61891 61892 208 61897 61899
intro 61900
gen 61901
mp 61886 61889 61902
mp 4 61882 61903"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ 0) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((n1 * n1) + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((∀ n11 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = ((Nat.succ n1) * (Nat.succ n1))) → False)) → False) → False)) → False) → ((((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = n0) → False)) → False) → (n3 = 0)) → ((((∀ n11 : Nat, (((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n3) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ (n14 * ((Nat.succ (Nat.succ 0)) * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * ((Nat.succ (Nat.succ 0)) * n0)))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n11 : Nat, ((n5 = ((n11 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n11 : Nat, ((n5 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n7)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n2)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n6))) → False)) → False) → (((∀ n13 : Nat, ((n5 = ((n13 * (Nat.succ ((Nat.succ n11) * n6))) + n12)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n11) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11)))) → False)) → False) → ((∀ n15 : Nat, ((((((∀ n16 : Nat, (((n11 + n16) = (Nat.succ 0)) → False)) → False) → (n13 = 0)) → (((((n3 = 0) → (n13 = 0)) → (((((∀ n16 : Nat, (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ (n20 * n11)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n11))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n16 * n15) = n3) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = n11) → False)) → False) → (((n3 = 0) → False) → (((∀ n16 : Nat, (((n11 * n16) = n15) → False)) → False) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((n15 * n16) = n11) → False)) → False) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11)))) → False)) → False) → False) → (n13 = 0)) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n13) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ (n18 * n11)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n11))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n13) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n13) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ (n12 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n6))) → False)) → False) → (((∀ n15 : Nat, ((n5 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n6))) + (n12 * n14))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n11 : Nat, ((n8 = ((n11 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n11 : Nat, ((n8 = ((n11 * (Nat.succ ((Nat.succ n2) * n9))) + n10)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n11) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n9))) → False)) → False) → (((∀ n14 : Nat, ((n8 = ((n14 * (Nat.succ ((Nat.succ n11) * n9))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) → False)) → False) → (((∀ n14 : Nat, ((n8 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) + n13)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = (Nat.succ n11)) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11))))) → False)) → False) → (n13 = (n12 * (Nat.succ n11)))) → (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11)) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = (Nat.succ n11)) → False)) → False) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11))))) → False)) → False) → False) → (n13 = n12)) → False)) → False))))))) → ((∀ n11 : Nat, (((n7 + n11) = (n4 * n10)) → False)) → False)))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ 0) + n11) = n0)) → (((∃ n11 : Nat, (((n1 * n1) + n11) = ((Nat.succ (Nat.succ 0)) * n0))) ∧ (∃ n11 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = ((Nat.succ n1) * (Nat.succ n1))))) → ((((∃ n11 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n11) = n0)) → (n3 = 0)) ∧ ((∃ n11 : Nat, ((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n0 + n11) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n3) = n12))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ (n14 * ((Nat.succ (Nat.succ 0)) * n0))) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 * ((Nat.succ (Nat.succ 0)) * n0)))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n4) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n4)))))))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n11 : Nat, (n5 = ((n11 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n11 : Nat, (n5 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + n7)))) → ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n2))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n6)))) ∧ (∃ n13 : Nat, (n5 = ((n13 * (Nat.succ ((Nat.succ n11) * n6))) + n12)))) → (∃ n13 : Nat, (∃ n14 : Nat, (((((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n11)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n11)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11))))) → (∃ n15 : Nat, (((∃ n16 : Nat, ((n11 + n16) = (Nat.succ 0))) → (n13 = 0)) ∧ (((n3 = 0) → (n13 = 0)) ∧ ((∃ n16 : Nat, ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ (n20 * n11)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 * n11))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ ((n16 * n15) = n3))) ∧ ((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = n11)) → (((n3 = 0) → False) → ((∃ n16 : Nat, ((n11 * n16) = n15)) → False)))))))) ∧ ((((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = n11)) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, ((n15 * n16) = n11)) → (((n15 = (Nat.succ 0)) → False) → (n15 = n11))))) → False) → (n13 = 0))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n13)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ (n18 * n11)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + (n18 * n11))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n13) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n13) * n16))) + n14)))))))) ∧ ((∃ n15 : Nat, (((Nat.succ (n12 * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n6)))) ∧ (∃ n15 : Nat, (n5 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n6))) + (n12 * n14))))))))))))) → (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n11 : Nat, (n8 = ((n11 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n11 : Nat, (n8 = ((n11 * (Nat.succ ((Nat.succ n2) * n9))) + n10)))) → ((∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n11) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n9)))) ∧ (∃ n14 : Nat, (n8 = ((n14 * (Nat.succ ((Nat.succ n11) * n9))) + n12)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n9)))) ∧ (∃ n14 : Nat, (n8 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n9))) + n13)))) → ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = (Nat.succ n11))) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11)))))) → (n13 = (n12 * (Nat.succ n11)))) ∧ ((((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ n11))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = (Nat.succ n11))) → (((n14 = (Nat.succ 0)) → False) → (n14 = (Nat.succ n11)))))) → False) → (n13 = n12))))))))) → (∃ n11 : Nat, ((n7 + n11) = (n4 * n10)))))))))))))))))))))))) :=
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
